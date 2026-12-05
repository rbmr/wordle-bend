# Capacity table, greedy upper bound, small-set (quick) evaluation.
#
# Every array read is one call, so each loop here is one phase machine that
# receives the read pair as its last argument and issues the next read as its
# own recursive argument.
import Base
import ./geo.bend as G
import ./arith.bend as A
import ./bounds.bend as B
import ./tab.bend as T
import ./sec.bend as S

# ------------------------------------------------------------ capacity table ---
#
# cap2d[k][n] = capacity_bound(n, k), for k = 2..maxk and n = 0..c. Writes only.
def cap_n(+fuel: Nat, +k: U32, +n: U32, +maxk: U32, +c: U32, +gg: U32,
          a: Array<U32>) -> Array<U32>:
  match fuel:
    case 0n:
      a
    case 1n+p:
      +v = U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k)))
      +base = U32.add(G.off_cap(c, gg), U32.mul(k, U32.inc(c)))
      a[U32.add(base, n)] <- v
      +nd = A.eq01(n, c)
      +k2 = A.sel(nd, U32.inc(k), k)
      cap_n(p, A.sel(A.eq01(k2, U32.inc(maxk)), k, k2),
            A.sel(nd, 0, U32.inc(n)), maxk, c, gg, a)

def cap_fill(+maxk: U32, +c: U32, +gg: U32, a: Array<U32>) -> Array<U32>:
  +rows = Nat.sub(U32.to_nat(U32.max(maxk, 2)), 1n)
  cap_n(Nat.mul(rows, U32.to_nat(U32.inc(c))), 2, 0, maxk, c, gg, a)

# --------------------------------------------------------------- quick eval ---
#
# Exact for at most 15 candidates: take each in-set guess in turn and count how
# many of its responses to the bucket collide. No collision gives 2n-1 (every
# non-win bucket a singleton), exactly one gives 2n; the lowest value over the
# in-set guesses is exact when some guess has at most one collision. Packed as
# 2*value + exact.
#
# Count cells are stamped: cell = (gen << 10) | count, with the gen taken from
# the global quick counter so a stale cell reads as 0 without a reset pass.
# Only the low 22 bits of the gen survive the shift, so the counter must stay
# below 2^22: when it gets close, the whole 256-cell region is cleared once and
# the counter restarts at 0. Without that clear the stamps wrap and a count cell
# from a much older call reads as fresh (wrong quick values at large N).
#
# Phase 6: v = the quick gen counter (start); 7: wrap clear and restart.
# 3: v = set[sb+i] for a new guess.  4: v = its guess index.
# Phase 0: v = set[sb+m].  1: v = its feedback.  2: v = its count cell.
# Phase 5: stop.
def qcount(+cell: U32, +genb: U32) -> U32:
  U32.mul(U32.and(cell, 1023), A.eq01(U32.shrn(cell, 10n), genb))

def qstamp(+genb: U32, +cnt: U32) -> U32:
  U32.or(U32.shln(genb, 10n), cnt)

def qresult(+a0: U32, +a1: U32, +n: U32) -> U32:
  +val = A.sel(a0, U32.sub(U32.mul(2, n), 1), U32.mul(2, n))
  U32.add(U32.mul(2, val), U32.max(a0, a1))

# Largest safe next-gen value: 2^22 minus the largest `n` a quick call can have
# (15), so every stamp written before the clear has gen < 2^22.
def qgen_limit() -> U32:
  4194288

# The guess the quick eval used, so a rebuild can split on it (the quick value
# carries no tuple guess otherwise). 4294967295 when the quick value was not
# exact. Sits right after the packed quick result cell.
def qguesscell(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 605)

# Clear the 256 quick count cells (off_qcnt) after a wrap.
def qclr(+fuel: Nat, +i: U32, +c: U32, +gg: U32, a: Array<U32>) -> Array<U32>:
  match fuel:
    case 0n:
      a
    case 1n+p:
      a[U32.add(G.off_qcnt(c, gg), i)] <- 0
      qclr(p, U32.inc(i), c, gg, a)

def quick(+fuel: Nat, +ph: U32, +i: U32, +m: U32, +si: U32, +coll: U32,
          +a0: U32, +a1: U32, +genb: U32, +row: U32, +sb: U32, +n: U32,
          +c: U32, +gg: U32, +out: U32, +qg: U32,
          r: Array<U32> & U32) -> Array<U32>:
  match fuel:
    case 0n:
      (a2, _) = r
      a3 = Array.set(U32, a2, out, qresult(a0, a1, n))
      Array.set(U32, a3, qguesscell(c, gg), qg)
    case 1n+p:
      match ph:
        case 6:
          # pick a fresh gen for this call: n consecutive rows from one counter.
          # When the counter approaches 2^22, clear the region and restart so a
          # wrapped stamp can never match a stale cell.
          (a2, +x) = r
          +wrap = A.ge01(x, qgen_limit())
          +g0 = U32.inc(x)
          a3 = Array.set(U32, a2, S.quickgencell(c, gg), U32.add(x, n))
          quick(p, A.sel(wrap, 7, 3), 0, 0, 0, 0, 0, 0, g0, 0, sb, n, c, gg, out,
                4294967295, Array.get(U32, a3, A.sel(wrap, 0, U32.add(sb, 0))))
        case 7:
          (a2, _) = r
          a3 = qclr(256n, 0, c, gg, a2)
          a4 = Array.set(U32, a3, S.quickgencell(c, gg), 0)
          quick(p, 6, 0, 0, 0, 0, 0, 0, 0, 0, sb, n, c, gg, out, 4294967295,
                Array.get(U32, a4, S.quickgencell(c, gg)))
        case 3:
          (a2, +x) = r
          quick(p, 4, i, 0, x, 0, a0, a1, genb, row, sb, n, c, gg, out, qg,
                Array.get(U32, a2, U32.add(G.off_c2g(c, gg), x)))
        case 4:
          (a2, +x) = r
          quick(p, 0, i, 0, 0, 0, a0, a1, genb, U32.mul(x, c), sb, n, c, gg, out,
                qg, Array.get(U32, a2, U32.add(sb, 0)))
        case 0:
          (a2, +x) = r
          +fi = U32.add(row, x)
          quick(p, 1, i, m, U32.and(fi, 3), coll, a0, a1, genb, row,
                sb, n, c, gg, out, qg, Array.get(U32, a2, U32.shrn(fi, 2n)))
        case 1:
          # `si` carries the byte position here, `coll` must not be touched:
          # it is the running collision count of the current guess.
          (a2, +w) = r
          +hi = U32.sub(1, U32.shrn(U32.sub(si, 2), 31n))
          +t1 = U32.add(w, U32.mul(hi, U32.sub(U32.shrn(w, 16n), w)))
          +t2 = U32.add(t1, U32.mul(U32.and(si, 1),
                                    U32.sub(U32.shrn(t1, 8n), t1)))
          +x2 = U32.and(t2, 255)
          quick(p, 2, i, m, x2, coll, a0, a1, genb, row, sb, n, c, gg, out, qg,
                Array.get(U32, a2, U32.add(G.off_qcnt(c, gg), x2)))

        case 2:
          (a2, +x) = r
          +cnt = qcount(x, genb)
          a3 = Array.set(U32, a2, U32.add(G.off_qcnt(c, gg), si),
                         qstamp(genb, U32.inc(cnt)))
          +coll2 = U32.add(coll, A.nz(cnt))
          +m2 = U32.inc(m)
          +gend = A.eq01(m2, n)
          +a0b = U32.add(a0, U32.mul(gend, U32.mul(U32.sub(1, a0),
                                                   A.eq01(coll2, 0))))
          +a1b = U32.add(a1, U32.mul(gend, U32.mul(U32.sub(1, a1),
                                                   A.eq01(coll2, 1))))
          +i2 = U32.add(i, gend)
          +stop = U32.mul(gend, U32.max(a0b, A.eq01(i2, n)))
          # Record the guess that establishes the quick value. All responses
          # distinct (a0) beats one pair (a1); each transition happens once, so
          # only a strictly better guess replaces the recorded one.
          +rec0 = U32.mul(gend, U32.mul(U32.sub(1, a0), A.eq01(coll2, 0)))
          +rec1 = U32.mul(gend, U32.mul(U32.sub(1, a0),
                          U32.mul(A.eq01(coll2, 1), U32.sub(1, a1))))
          +rec = U32.max(rec0, rec1)
          +qg2 = A.sel(rec, U32.div(row, c), qg)
          +nxt = A.sel(stop, 0, A.sel(gend, U32.add(sb, i2),
                                      U32.add(sb, m2)))
          quick(p, A.sel(stop, 5, A.sel(gend, 3, 0)), i2,
                A.sel(gend, 0, m2), si, A.sel(gend, 0, coll2), a0b, a1b,
                U32.add(genb, gend), row, sb, n, c, gg, out, qg2,
                Array.get(U32, a3, nxt))
        case _:
          (a2, _) = r
          a3 = Array.set(U32, a2, out, qresult(a0, a1, n))
          Array.set(U32, a3, qguesscell(c, gg), qg)

# ------------------------------------------------------------- test helpers ---
def fill_set(+fuel: Nat, +i: U32, +n: U32, +k: U32, +base: U32,
             a: Array<U32>) -> Array<U32>:
  match fuel:
    case 0n:
      a
    case 1n+p:
      a[U32.add(base, i)] <- U32.add(k, i)
      fill_set(p, U32.inc(i), n, k, base, a)

# Quick-evaluate candidates k..k+n-1, which must be copied into the depth-0 set
# region first. The packed result is written to cell `out`.
def quick_at(a: Array<U32>, +sb: U32, +n: U32, +c: U32, +gg: U32,
             +out: U32) -> Array<U32>:
  +fuel = Nat.add(Nat.mul(U32.to_nat(n), Nat.mul(U32.to_nat(n), 8n)), 68n)
  quick(fuel, 6, 0, 0, 0, 0, 0, 0, 0, 0, sb, n, c, gg, out, 4294967295,
        Array.get(U32, a, S.quickgencell(c, gg)))

def run_quick(a: Array<U32>, +k: U32, +n: U32, +c: U32, +gg: U32) -> Array<U32>:
  +sb = G.off_sets(c, gg)
  +out = U32.add(G.off_qcnt(c, gg), 200)
  quick_at(fill_set(U32.to_nat(n), 0, n, k, sb, a), sb, n, c, gg, out)
