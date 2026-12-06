# The active-guess filter (Rust's `get_or_compute_active_guesses`).
#
# For one state set, starting from the parent's active bitset (row `dep`), keep a
# guess when
#   1. its response column over the set has at least two distinct values, and
#   2. no earlier kept guess has exactly the same column.
# The first kept guess in increasing guess order is the representative.
#
# Identity is a 32-bit polynomial hash of the (candidate, response) cells in set
# order. All guesses of one state see the same set order, so equal columns hash
# equally. A hash match is then checked cell by cell, so a hash collision never
# drops a guess: on a mismatch the probe continues to the next table slot. The
# table holds (hash, representative+1) in two cells per slot, is open-addressed,
# and the slots inserted during this computation are cleared at the end from an
# insertion list (so no per-state table clear pass).
#
# The result is written to row `dep+1`; the outer walk covers every guess, so
# it also writes every word of that row (there is no separate clear pass).
#
# Counter: qgen+748 += gg - kept, Rust's pruned_by_equivalence formula.
#
# Phases: 0 outer head, 1 load parent word, 10 advance, 20/21 column hash,
# 22 decide split, 30/31 probe, 40/41/42 exact compare, 89..92 finish.
import Base
import ./geo.bend as G
import ./arith.bend as A

def skipcell(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 748)

def mix(+h: U32, +cand: U32, +r: U32) -> U32:
  # Polynomial hash over (candidate id, response) in set order; only equality
  # of whole columns matters, and the exact compare below is the real test.
  U32.add(U32.mul(h, 1000003), U32.add(U32.mul(cand, 251), r))

# Byte extract of the packed feedback word `w` at byte index `j & 3`, the same
# sequence as sec.cnt uses (constant shifts only).
def fbyte(+w: U32, +j: U32) -> U32:
  +hi = U32.sub(1, U32.shrn(U32.sub(j, 2), 31n))
  +t1 = U32.add(w, U32.mul(hi, U32.sub(U32.shrn(w, 16n), w)))
  +t2 = U32.add(t1, U32.mul(U32.and(j, 1), U32.sub(U32.shrn(t1, 8n), t1)))
  U32.and(t2, 255)

def go(+fuel: Nat, +ph: U32, +g: U32, +pw: U32, +bitv: U32, +oacc: U32,
       +i: U32, +cand: U32, +h: U32, +r0: U32, +sp: U32, +idx: U32,
       +rep: U32, +j: U32, +ins: U32, +kept: U32, +rg: U32, +wb: U32,
       +ss: U32, +n: U32, +dep: U32, +c: U32, +gg: U32,
       +obase: U32, +wbase: U32, +tbase: U32, +lbase: U32, +mask: U32,
       p: Array<U32> & U32) -> Array<U32>:
  match fuel:
    case 0n:
      (a2, _) = p
      a2
    case 1n+f:
      match ph:
        case 0:
          # Outer head: over -> finish; bit 0 of pw -> column; else advance.
          (a2, _) = p
          +over = A.ge01(g, gg)
          +on = U32.and(pw, 1)
          +idxr = A.sel(on, ss, 0)
          go(f, A.sel(over, 89, A.sel(on, 20, 10)), g, pw, bitv, oacc, 0, 0, 0,
             0, 0, 0, 0, 0, ins, kept, 0, 0, ss, n, dep, c, gg, obase, wbase,
             tbase, lbase, mask, Array.get(U32, a2, idxr))
        case 1:
          # p holds the parent-row word for the block that starts at g.
          (a2, +v) = p
          go(f, 0, g, v, 1, oacc, i, cand, h, r0, sp, idx, rep, j, ins, kept,
             rg, wb, ss, n, dep, c, gg, obase, wbase, tbase, lbase, mask,
             Array.get(U32, a2, 0))
        case 10:
          # Advance one guess: write the (possibly partial) own word, shift the
          # parent word and the bit mask, reset the accumulator at a block edge.
          (a2, _) = p
          +g2 = U32.inc(g)
          +pw2 = U32.shr(pw)
          +newblk = A.eq01(U32.and(g2, 31), 0)
          +bitv2 = A.sel(newblk, 1, U32.shl(bitv))
          +oacc2 = A.sel(newblk, 0, oacc)
          +over = A.ge01(g2, gg)
          a3 = Array.set(U32, a2, U32.add(obase, U32.shrn(g, 5n)), oacc)
          +next = A.sel(over, 87, A.sel(newblk, 1, 0))
          +idxr = A.sel(over, skipcell(c, gg),
                        U32.add(wbase, U32.shrn(g2, 5n)))
          go(f, next, g2, pw2, bitv2, oacc2, i, cand, h, r0, sp, idx, rep, j,
             ins, kept, rg, wb, ss, n, dep, c, gg, obase, wbase, tbase, lbase,
             mask, Array.get(U32, a3, idxr))
        case 20:
          # p holds set[ss+i]; read the packed feedback word of (g, cand).
          (a2, +v) = p
          +fi = U32.add(U32.mul(g, c), v)
          go(f, 21, g, pw, bitv, oacc, i, v, h, r0, sp, idx, rep, j, ins,
             kept, U32.and(fi, 3), 0, ss, n, dep, c, gg, obase, wbase, tbase,
             lbase, mask, Array.get(U32, a2, U32.shrn(fi, 2n)))
        case 21:
          (a2, +w) = p
          +r = fbyte(w, rg)
          +first = A.eq01(i, 0)
          +sp2 = U32.max(sp, U32.mul(U32.sub(1, first), A.ne01(r, r0)))
          +r02 = A.sel(first, r, r0)
          +h2 = mix(h, cand, r)
          +i2 = U32.inc(i)
          +more = A.lt01(i2, n)
          +idxr = A.sel(more, U32.add(ss, i2), 0)
          go(f, A.sel(more, 20, 22), g, pw, bitv, oacc, i2, cand, h2, r02,
             sp2, idx, rep, j, ins, kept, 0, 0, ss, n, dep, c, gg, obase,
             wbase, tbase, lbase, mask, Array.get(U32, a2, idxr))
        case 22:
          # Column complete: a non-splitting guess is dropped; else probe.
          (a2, _) = p
          +h1 = U32.max(h, 1)
          +idx2 = U32.and(h1, mask)
          +idxr = A.sel(sp, U32.add(tbase, U32.mul(idx2, 2)), skipcell(c, gg))
          go(f, A.sel(sp, 30, 10), g, pw, bitv, oacc, i, cand, h1, r0, sp,
             idx2, rep, j, ins, kept, rg, wb, ss, n, dep, c, gg, obase, wbase,
             tbase, lbase, mask, Array.get(U32, a2, idxr))
        case 30:
          # p holds the slot hash. Empty -> keep; equal -> exact compare;
          # other -> linear probe.
          (a2, +hv) = p
          +empty = A.eq01(hv, 0)
          +same = A.eq01(hv, h)
          +idx2 = U32.and(U32.add(idx, 1), mask)
          +slot = U32.add(tbase, U32.mul(idx, 2))
          +next = A.sel(empty, 33, A.sel(same, 31, 30))
          +idxr = A.sel(empty, skipcell(c, gg),
                        A.sel(same, U32.inc(slot), U32.add(tbase, U32.mul(idx2, 2))))
          # On a hash match `idx` stays at the matching slot; a failed exact
          # compare (phase 42) moves on from there.
          go(f, next, g, pw, bitv, oacc, i, cand, h, r0, sp,
             A.sel(U32.max(empty, same), idx, idx2), rep, j, ins, kept, rg, wb, ss, n, dep,
             c, gg, obase, wbase, tbase, lbase, mask, Array.get(U32, a2, idxr))
        case 33:
          # Keep this guess: write the slot and the insertion-list entry.
          (a2, _) = p
          +slot = U32.add(tbase, U32.mul(idx, 2))
          a3 = Array.set(U32, a2, slot, h)
          a4 = Array.set(U32, a3, U32.inc(slot), U32.inc(g))
          a5 = Array.set(U32, a4, U32.add(lbase, ins), idx)
          go(f, 10, g, pw, bitv, U32.or(oacc, bitv), i, cand, h, r0, sp, idx,
             rep, j, U32.inc(ins), U32.inc(kept), rg, wb, ss, n, dep, c, gg,
             obase, wbase, tbase, lbase, mask, Array.get(U32, a5, skipcell(c, gg)))
        case 31:
          # p holds the stored representative+1.
          (a2, +v) = p
          go(f, 40, g, pw, bitv, oacc, 0, cand, h, r0, sp, idx, U32.sub(v, 1),
             j, ins, kept, rg, wb, ss, n, dep, c, gg, obase, wbase, tbase,
             lbase, mask, Array.get(U32, a2, ss))
        case 40:
          (a2, +v) = p
          +fi = U32.add(U32.mul(g, c), v)
          go(f, 41, g, pw, bitv, oacc, i, v, h, r0, sp, idx, rep, j, ins,
             kept, U32.and(fi, 3), 0, ss, n, dep, c, gg, obase, wbase, tbase,
             lbase, mask, Array.get(U32, a2, U32.shrn(fi, 2n)))
        case 41:
          (a2, +w) = p
          +fg = fbyte(w, rg)
          +fi = U32.add(U32.mul(rep, c), cand)
          go(f, 42, g, pw, bitv, oacc, i, cand, h, r0, sp, idx, rep, j, ins,
             kept, fg, U32.and(fi, 3), ss, n, dep, c, gg, obase, wbase, tbase,
             lbase, mask, Array.get(U32, a2, U32.shrn(fi, 2n)))
        case 42:
          (a2, +w) = p
          +fr = fbyte(w, wb)
          +neq = A.ne01(rg, fr)
          +i2 = U32.inc(i)
          +more = A.lt01(i2, n)
          +idx2 = U32.and(U32.add(idx, 1), mask)
          +next = A.sel(neq, 30, A.sel(more, 40, 10))
          +idxr = A.sel(neq, U32.add(tbase, U32.mul(idx2, 2)),
                        A.sel(more, U32.add(ss, i2), skipcell(c, gg)))
          go(f, next, g, pw, bitv, oacc, i2, cand, h, r0, sp,
             A.sel(neq, idx2, idx), rep, j, ins, kept, rg, wb, ss, n, dep, c,
             gg, obase, wbase, tbase, lbase, mask, Array.get(U32, a2, idxr))
        case 87:
          # Debug counter: number of full active-set computations (cell 749).
          (a2, +oldn) = p
          a3 = Array.set(U32, a2, U32.add(G.off_qgen(c, gg), 749),
                         U32.inc(oldn))
          go(f, 89, g, pw, bitv, oacc, i, cand, h, r0, sp, idx, rep, j, ins,
             kept, rg, wb, ss, n, dep, c, gg, obase, wbase, tbase, lbase, mask,
             Array.get(U32, a3, skipcell(c, gg)))
        case 89:
          # p holds the old skip counter; add gg - kept, then clear the table.
          (a2, +old) = p
          a3 = Array.set(U32, a2, skipcell(c, gg),
                         U32.add(old, U32.sub(gg, kept)))
          go(f, 90, g, pw, bitv, oacc, i, cand, h, r0, sp, idx, rep, 0, ins,
             kept, rg, wb, ss, n, dep, c, gg, obase, wbase, tbase, lbase, mask,
             Array.get(U32, a3, lbase))
        case 90:
          # p holds list[j]; carry the slot in rg for the clear phase.
          (a2, +v) = p
          +done = A.ge01(j, ins)
          go(f, A.sel(done, 92, 91), g, pw, bitv, oacc, i, cand, h, r0, sp,
             idx, rep, j, ins, kept, v, wb, ss, n, dep, c, gg, obase, wbase,
             tbase, lbase, mask, Array.get(U32, a2, 0))
        case 91:
          (a2, _) = p
          a3 = Array.set(U32, a2, U32.add(tbase, U32.mul(rg, 2)), 0)
          +j2 = U32.inc(j)
          +done = A.ge01(j2, ins)
          +idxr = A.sel(done, 0, U32.add(lbase, j2))
          go(f, A.sel(done, 92, 90), g, pw, bitv, oacc, i, cand, h, r0, sp,
             idx, rep, j2, ins, kept, rg, wb, ss, n, dep, c, gg, obase, wbase,
             tbase, lbase, mask, Array.get(U32, a3, idxr))
        case 92:
          (a2, _) = p
          a2
        case _:
          (a2, _) = p
          a2

# Copy the parent row into the own row (large-set inheritance).
def cp_go(+fuel: Nat, +i: U32, +w: U32, +wb: U32, +ob: U32,
          p: Array<U32> & U32) -> Array<U32>:
  match fuel:
    case 0n:
      (a2, _) = p
      a2
    case 1n+f:
      (a2, +v) = p
      a3 = Array.set(U32, a2, U32.add(ob, i), v)
      +i2 = U32.inc(i)
      +done = A.ge01(i2, w)
      cp_go(f, i2, w, wb, ob,
            Array.get(U32, a3, A.sel(done, 0, U32.add(wb, i2))))

def comp2(a: Array<U32>, +ss: U32, +n: U32, +dep: U32, +c: U32,
          +gg: U32, +small: U32, +brow: U32) -> Array<U32>:
  match small:
    case 0:
      # Large sets inherit the parent's set (Rust does this for c_len >= 40):
      # every guess it already dropped is certainly redundant on a subset, so
      # this only weakens the filter. Copy the row so children read this depth.
      +wbase = G.act_at(brow, c, gg)
      +obase = G.act_at(U32.inc(dep), c, gg)
      +w = G.act_words(gg)
      cp_go(U32.to_nat(w), 0, w, wbase, obase, Array.get(U32, a, wbase))
    case _:
      # Per guess: 2n hash cells plus up to 3n exact-compare cells and probes.
      +wbase = G.act_at(brow, c, gg)
      +obase = G.act_at(U32.inc(dep), c, gg)
      +per = Nat.add(Nat.mul(U32.to_nat(n), 8n), 1024n)
      +fuel = Nat.add(Nat.mul(U32.to_nat(gg), per), 4096n)
      go(fuel, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ss, n, dep,
         c, gg, obase, wbase, G.ah_tab(c, gg), G.ah_lst(c, gg),
         U32.sub(G.ah_slots(gg), 1), Array.get(U32, a, wbase))

def comp1(p: Array<U32> & U32, +ss: U32, +n: U32, +dep: U32, +c: U32,
          +gg: U32) -> Array<U32>:
  (a, +brow) = p
  a2 = comp2(a, ss, n, dep, c, gg, A.lt01(n, 40), brow)
  Array.set(U32, a2, G.aeff(U32.inc(dep), c, gg), U32.inc(dep))

# Full computation, run just before the phase-2 scan (the only scan that uses
# the state's own row); the base is the effective row of the parent.
def compute(a: Array<U32>, +ss: U32, +n: U32, +dep: U32, +c: U32,
            +gg: U32) -> Array<U32>:
  comp1(Array.get(U32, a, G.aeff(dep, c, gg)), ss, n, dep, c, gg)

def mark1(p: Array<U32> & U32, +dep: U32, +c: U32, +gg: U32) -> Array<U32>:
  (a, +r) = p
  Array.set(U32, a, G.aeff(U32.inc(dep), c, gg), r)

# Every state at entry to its guess work: until it computes its own row, its
# children use the parent's effective row (Rust computes the set lazily too).
def mark(a: Array<U32>, +dep: U32, +c: U32, +gg: U32) -> Array<U32>:
  mark1(Array.get(U32, a, G.aeff(dep, c, gg)), dep, c, gg)

