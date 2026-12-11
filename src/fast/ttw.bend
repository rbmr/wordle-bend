# Witness copies for the transposition table.
#
# A cache keyed by hashes alone cannot be certified: two different candidate
# sets can share a key pair, and the stored value belongs to only one of them.
# So every cached entry names an immutable copy of the set that produced it,
# and a hit is accepted only after comparing the node's set with that copy cell
# by cell. The copy lives in a circular arena (`off_wit`): offsets are handed
# out in order and never reused within a round. When the arena is full the
# table is cleared and the cursor restarts at 0, so a long search keeps a
# working cache instead of refusing every later store.
#
# Cells used here (all in the qgen block): 614 the arena cursor, 615 the copy
# result (offset + 1), 616 the compare flag, 747 the number of arena wraps.
import Base
import ./geo.bend as G
import ./arith.bend as A

def wcurcell(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 614)

def wrescell(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 615)

def wflagcell(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 616)

def wwrapcell(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 747)

# Zero the whole transposition table. Every stored entry names an arena copy,
# so once the arena is reused from its first cell no entry may survive.
def tclr_go(+fuel: Nat, +i: U32, a: Array<U32>) -> Array<U32>:
  match fuel:
    case 0n:
      a
    case 1n+f:
      tclr_go(f, U32.inc(i), Array.set(U32, a, i, 0))

def tclear(a: Array<U32>, +c: U32, +gg: U32) -> Array<U32>:
  tclr_go(U32.to_nat(G.tt_size(c)), G.off_tt(c, gg), a)

# --------------------------------------------------------------- copy n cells --
#
# ph 0 read the cursor and decide; 1 copy one cell and advance; 2 arena full;
# 8 clear the table and restart the arena; 3 bump the cursor and store the
# result; 4/5 return.
def wcp_go(+fuel: Nat, +ph: U32, +i: U32, +src: U32, +dst: U32, +n: U32,
           +cur: U32, +hint: U32, +c: U32, +gg: U32,
           r: Array<U32> & U32) -> Array<U32>:
  match fuel:
    case 0n:
      (a2, _) = r
      a2
    case 1n+f:
      match ph:
        case 0:
          (a2, +v) = r
          # One extra cell after the n set ids holds the best-guess hint.
          +room = U32.sub(1, A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))))
          +d = A.sel(room, U32.add(G.off_wit(c, gg), v), 0)
          wcp_go(f, A.sel(room, 1, 2), 0, src, d, n, v, hint, c, gg,
                 Array.get(U32, a2, A.sel(room, src, 0)))
        case 1:
          (a2, +v) = r
          a3 = Array.set(U32, a2, U32.add(dst, i), v)
          +i2 = U32.inc(i)
          +done = A.ge01(i2, n)
          +idx = A.sel(done, wcurcell(c, gg), U32.add(src, i2))
          wcp_go(f, A.sel(done, 3, 1), i2, src, dst, n, cur, hint, c, gg,
                 Array.get(U32, a3, idx))
        case 3:
          # The cursor read arrives here; cur + n + 1 is the new cursor and the
          # result is dst - off_wit + 1.
          (a2, +v) = r
          a3 = Array.set(U32, a2, wcurcell(c, gg), U32.add(U32.add(v, n), 1))
          a4 = Array.set(U32, a3, U32.add(dst, n), hint)
          a5 = Array.set(U32, a4, wrescell(c, gg),
                         U32.inc(U32.sub(dst, G.off_wit(c, gg))))
          wcp_go(f, 4, i, src, dst, n, cur, hint, c, gg,
                 Array.get(U32, a5, 0))
        case 2:
          # The arena is full: clear the table and reuse the arena from its
          # first cell. The copy is retried at cursor 0.
          (a2, _) = r
          wcp_go(f, 8, i, src, dst, n, cur, hint, c, gg,
                 Array.get(U32, a2, wwrapcell(c, gg)))
        case 8:
          (a2, +v) = r
          a3 = tclear(a2, c, gg)
          a4 = Array.set(U32, a3, wcurcell(c, gg), 0)
          a5 = Array.set(U32, a4, wwrapcell(c, gg), U32.inc(v))
          wcp_go(f, 0, i, src, dst, n, 0, hint, c, gg,
                 Array.get(U32, a5, wcurcell(c, gg)))
        case 4:
          (a2, _) = r
          wcp_go(f, 5, i, src, dst, n, cur, hint, c, gg,
                 Array.get(U32, a2, 0))
        case _:
          (a2, _) = r
          a2

def wcopy(a: Array<U32>, +src: U32, +n: U32, +hint: U32, +c: U32,
          +gg: U32) -> Array<U32>:
  # Two passes at most (a full arena restarts the copy once at cursor 0).
  # The result starts at 0 (no witness: lookups ignore the slot), so only a
  # finished copy can name a run; a copy cut short by fuel cannot leave an
  # earlier run's offset behind.
  +fuel = Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n)
  a0 = Array.set(U32, a, wrescell(c, gg), 0)
  wcp_go(fuel, 0, 0, src, 0, n, 0, hint, c, gg,
         Array.get(U32, a0, wcurcell(c, gg)))

# ------------------------------------------------------- compare n cells ------
#
# wflagcell becomes 1 when a[from..from+n) equals a[to..to+n) cell by cell,
# else 0. ph 0 read from[i]; 1 read to[i] and fold; 2 write the flag; 3 return.
def wcm_go(+fuel: Nat, +ph: U32, +i: U32, +from: U32, +to: U32, +n: U32,
           +ok: U32, +v0: U32, +c: U32, +gg: U32,
           r: Array<U32> & U32) -> Array<U32>:
  match fuel:
    case 0n:
      (a2, _) = r
      a2
    case 1n+f:
      match ph:
        case 0:
          (a2, +v) = r
          wcm_go(f, 1, i, from, to, n, ok, v, c, gg,
                 Array.get(U32, a2, U32.add(to, i)))
        case 1:
          (a2, +v) = r
          +same = A.eq01(v0, v)
          +ok2 = U32.mul(ok, same)
          +i2 = U32.inc(i)
          +done = A.ge01(i2, n)
          +idx = A.sel(done, 0, U32.add(from, i2))
          wcm_go(f, A.sel(done, 2, 0), i2, from, to, n, ok2, v0, c, gg,
                 Array.get(U32, a2, idx))
        case 2:
          (a2, _) = r
          a3 = Array.set(U32, a2, wflagcell(c, gg), ok)
          wcm_go(f, 3, i, from, to, n, ok, v0, c, gg, Array.get(U32, a3, 0))
        case _:
          (a2, _) = r
          a2

def wcmp(a: Array<U32>, +from: U32, +to: U32, +n: U32, +c: U32,
         +gg: U32) -> Array<U32>:
  # The flag starts at 0, so only a finished comparison can set it: if the
  # fuel ran out first, a flag left over from an earlier call cannot pass.
  +fuel = Nat.add(Nat.mul(U32.to_nat(n), 8n), 24n)
  a0 = Array.set(U32, a, wflagcell(c, gg), 0)
  wcm_go(fuel, 0, 0, from, to, n, 1, 0, c, gg, Array.get(U32, a0, from))
