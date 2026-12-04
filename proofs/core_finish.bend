# The fuel induction of the flat count machine, and the final theorem.
#
# `proofs/core_run.bend` proves the state equality of every phase reduction,
# `proofs/core_loop.bend` the phase-3/5/6 invariant steps.  This file threads
# them through one induction on the machine's fuel.
#
# The measure is a proof-only recursive function of the phase and the two loop
# cursors; it is defined so that every machine step decreases it by exactly one
# (definitionally), which keeps the induction free of arithmetic.  The only
# arithmetic left is the clear pass's bound `2*t+2 <= 488` (t <= 243 codes).
#
# The conclusion names the machine's own term `dc_go(f, state)`.  The final
# ghost list is existential because the nested `Array.set` chain of a symbolic
# number of writes cannot be named; nothing else is existential.
import Base
import ../src/core/dcount.bend as DCount
import ./array.bend as Arr
import ./core_list.bend as CS
import ./core_region.bend as CR
import ./core_distinct.bend as DD
import ./core_machine.bend as CMm
import ./core_run.bend as CRun
import ./core_loop.bend as LP
import ./core_store.bend as CM
import ./core_write.bend as CWrite
import ./core_bound.bend as BD
import ./core_dcount.bend as DC
import ./fast_tbl.bend as FT
import ./nat.bend as NatProof
import ./logic.bend as Logic

# --------------------------------------------------------------- the measure ---
#
# Steps left from each phase.  `rem` is the machine's remaining-candidates
# measure (the current candidate plus `rem` more), `crem` the clear cursor's
# remaining codes.  Every transition of `dc_go` decreases `W` by one; the
# phase-3 `rem = 0` jump into the clear pass uses `243` (the code space) as the
# worst case, and the bound `2*243+2 = 488` is the only arithmetic the induction
# needs.
def FN.w4(+crem: Nat) -> Nat:
  match crem:
    case 0n:
      2n
    case 1n+cr:
      Nat.add(2n, FN.w4(cr))

def FN.w5(+crem: Nat) -> Nat:
  Nat.add(1n, FN.w4(crem))

def FN.W(+ph: U32, +rem: Nat, +crem: Nat) -> Nat:
  match ph:
    case 0:
      Nat.add(Nat.mul(rem, 4n), 492n)
    case 1:
      Nat.add(Nat.mul(rem, 4n), 491n)
    case 2:
      Nat.add(Nat.mul(rem, 4n), 490n)
    case 3:
      Nat.add(Nat.mul(rem, 4n), 489n)
    case 4:
      FN.w4(crem)
    case 5:
      FN.w5(crem)
    case 6:
      1n
    case _:
      0n

# One step of the measure in phases 0..2: `add(X, 1+c) <= 1+f` gives
# `add(X, c) <= f` (`add` is stuck on a symbolic first argument, so the
# successor has to be moved out with `add_succ`).
def FN.w_pred(+X: Nat, +c: Nat, +f: Nat,
    +h: {Nat.is_le(Nat.add(X, Nat.add(1n, c)), Nat.add(1n, f))
         == True{} : Bool}) ->
  {Nat.is_le(Nat.add(X, c), f) == True{} : Bool}:
  +e : {Nat.add(X, Nat.add(1n, c)) == Nat.add(1n, Nat.add(X, c)) : Nat} =
    NatProof.NatPrf.add_succ(X, c)
  +h2 : {Nat.is_le(Nat.add(1n, Nat.add(X, c)), Nat.add(1n, f))
         == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(1n, f),
      Nat.add(X, Nat.add(1n, c)), Nat.add(1n, Nat.add(X, c)), e, h)
  NatProof.Nat.is_le_succ_inv(Nat.add(X, c), f, h2)

# The phase-3 to phase-0 step: after four machine steps the remaining work is
# `W(0, rm)`.
def FN.w_back(+X: Nat, +f: Nat,
    +h: {Nat.is_le(Nat.add(Nat.add(4n, X), 489n), Nat.add(1n, f))
         == True{} : Bool}) ->
  {Nat.is_le(Nat.add(X, 492n), f) == True{} : Bool}:
  +e1 : {Nat.add(Nat.add(4n, X), 489n)
         == Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(X, 489n)))))
         : Nat} = {==}
  +e2 : {Nat.add(X, 492n)
         == Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(X, 489n)))) : Nat} =
    Equal.trans(Nat, Nat.add(X, 492n), Nat.add(1n, Nat.add(X, 491n)),
      Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(X, 489n)))),
      NatProof.NatPrf.add_succ(X, 491n),
      Equal.trans(Nat, Nat.add(1n, Nat.add(X, 491n)),
        Nat.add(1n, Nat.add(1n, Nat.add(X, 490n))),
        Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(X, 489n)))),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(X, 491n),
          Nat.add(1n, Nat.add(X, 490n)), NatProof.NatPrf.add_succ(X, 490n)),
        Equal.trans(Nat, Nat.add(1n, Nat.add(1n, Nat.add(X, 490n))),
          Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(X, 489n)))),
          Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(X, 489n)))),
          Equal.cong(Nat, Nat, z => Nat.add(1n, z),
            Nat.add(1n, Nat.add(X, 490n)),
            Nat.add(1n, Nat.add(1n, Nat.add(X, 489n))),
            Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(X, 490n),
              Nat.add(1n, Nat.add(X, 489n)),
              NatProof.NatPrf.add_succ(X, 489n))),
          {==})))
  +e : {Nat.add(Nat.add(4n, X), 489n)
        == Nat.add(1n, Nat.add(X, 492n)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(4n, X), 489n),
      Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(X, 489n))))),
      Nat.add(1n, Nat.add(X, 492n)), e1,
      Equal.sym(Nat, Nat.add(1n, Nat.add(X, 492n)),
        Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(X, 489n))))),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(X, 492n),
          Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(X, 489n)))), e2)))
  +h2 : {Nat.is_le(Nat.add(1n, Nat.add(X, 492n)), Nat.add(1n, f))
         == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(1n, f), Nat.add(Nat.add(4n, X), 489n),
      Nat.add(1n, Nat.add(X, 492n)), e, h)
  NatProof.Nat.is_le_succ_inv(Nat.add(X, 492n), f, h2)

# `w4` is monotone: `a <= b` gives `w4 a <= w4 b`.
def FN.w4_le(a: Nat, b: Nat,
    +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(FN.w4(a), FN.w4(b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      NatProof.Nat.is_le_refl(2n)
    case 0n 1n+bp:
      NatProof.Nat.is_le_zero_l(FN.w4(bp))
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(FN.w4(1n+ap), FN.w4(0n)) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n++ap 1n++bp:
      +hab : {Nat.is_le(ap, bp) == True{} : Bool} =
        NatProof.Nat.is_le_succ_inv(ap, bp, h)
      +ih : {Nat.is_le(FN.w4(ap), FN.w4(bp)) == True{} : Bool} =
        FN.w4_le(ap, bp, hab)
      +i1 : {Nat.is_le(Nat.add(1n, FN.w4(ap)), Nat.add(1n, FN.w4(bp)))
             == True{} : Bool} =
        NatProof.Nat.is_le_succ(FN.w4(ap), FN.w4(bp), ih)
      NatProof.Nat.is_le_succ(Nat.add(1n, FN.w4(ap)),
        Nat.add(1n, FN.w4(bp)), i1)

# ------------------------------------------------------- the final predicate ---
#
# What the run must produce: the array model, the cleared count region, the
# touched list being the first-occurrence pass over the candidate codes, its
# length read from the result cell, and everything from 768 on unchanged.
def FN.Final(+d: Nat, a: Array<U32>, +xs1: +List<U32>, +lt: +List<Nat>,
    +xs0: +List<U32>, +selN: +List<Nat>) -> Type:
  CM.CM.Store(d, 0n, a, xs1)
  & (CR.CR.Count(0n, 256n, xs1, Nil{})
     & (CR.CR.Touch(0n, xs1, lt)
        & ({DD.DD.distinctB(lt) == True{} : Bool}
           & (CR.CR.Agree(xs1, xs0)
              & ({lt == DD.DD.passL(selN, Nil{}) : +List<Nat>}
                 & {Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a, 512))
                    == U32.from_nat(CR.CR.nlen(lt)) : U32})))))

# The run's conclusion: the machine's own term satisfies `Final` for some final
# ghost list and touched list.
def FN.POut(+d: Nat, a: Array<U32>, +xs0: +List<U32>,
    +selN: +List<Nat>) -> Type:
  Exists(+List<U32>, xs1 => Exists(+List<Nat>, lt =>
    FN.Final(d, a, xs1, lt, xs0, selN)))

# Transport `Final` along a propositionally equal array (the phase reduction
# changes the machine term only propositionally).
def FN.final_transport(+d: Nat, -a1: Array<U32>, -a2: Array<U32>,
    +e: {a1 == a2 : Array<U32>}, +xs1: +List<U32>, +lt: +List<Nat>,
    +xs0: +List<U32>, +selN: +List<Nat>,
    h: FN.Final(d, a1, xs1, lt, xs0, selN)) ->
  FN.Final(d, a2, xs1, lt, xs0, selN):
  (hs, (hc, (ht, (hd, (ha, (hp, hg)))))) = h
  +hs2 : CM.CM.Store(d, 0n, a2, xs1) =
    CM.CM.store_transport(d, 0n, a1, a2, xs1, e, hs)
  +eg : {Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a1, 512))
         == Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a2, 512)) : U32} =
    Equal.cong(Array<U32> & U32, U32,
      p => Arr.Arr.snd(Array<U32>, U32, p), Array.get(U32, a1, 512),
      Array.get(U32, a2, 512),
      Equal.cong(Array<U32>, Array<U32> & U32,
        z => Array.get(U32, z, 512), a1, a2, e))
  +hg2 : {Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a2, 512))
          == U32.from_nat(CR.CR.nlen(lt)) : U32} =
    Equal.trans(U32, Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a2, 512)),
      Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a1, 512)),
      U32.from_nat(CR.CR.nlen(lt)),
      Equal.sym(U32, Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a1, 512)),
        Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a2, 512)), eg), hg)
  (hs2, (hc, (ht, (hd, (ha, (hp, hg2))))))

# Transport the run's conclusion along a propositionally equal machine term.
def FN.pout_transport(+d: Nat, -a1: Array<U32>, -a2: Array<U32>,
    +e: {a1 == a2 : Array<U32>}, +xs0: +List<U32>, +selN: +List<Nat>,
    r: FN.POut(d, a1, xs0, selN)) -> FN.POut(d, a2, xs0, selN):
  (+xs1, (+lt, h)) = r
  Tuple{xs1, Tuple{lt,
    FN.final_transport(d, a1, a2, e, xs1, lt, xs0, selN, h)}}

# The phase-indexed loop invariant.  Phases 0-3 are the candidate pass
# (`CInv`); phases 4-6 are the clear pass, where the ghost relation is
#
#   phase 4: `nlen tl == cj + crem`   (cj codes already cleared)
#   phase 5: `nlen tl == cj + (1+crem)` (the cursor's code is in flight)
#   phase 6: `nlen tl == cj`          (crem = 0)
#
# because the machine decrements `crem` on the read and increments `cj` on the
# write.  `cjU` is the machine's `U32` cursor and `cj` its `Nat` shadow.
def FN.F5(+d: Nat, a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +selN: +List<Nat>, +cj: Nat, +crem: Nat, +cjU: U32, +t: U32) -> Type:
  CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs)
  & ({cl == CR.CR.ndrop(cj, tl) : +List<Nat>}
     & ({tl == DD.DD.passL(selN, Nil{}) : +List<Nat>}
        & ({t == U32.from_nat(CR.CR.nlen(tl)) : U32}
           & ({cjU == U32.from_nat(cj) : U32}
              & {CR.CR.nlen(tl) == Nat.add(cj, Nat.add(1n, crem)) : Nat}))))

def FN.SInv(+ph: U32, +d: Nat, a: Array<U32>, +xs: +List<U32>,
    +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat,
    +idxs: +List<Nat>, +selN: +List<Nat>, +ni: Nat, +rem: Nat, +crem: Nat,
    +cj: Nat, +cjU: U32, +t: U32, +i: U32) -> Type:
  match ph:
    case 0:
      LP.LP.CInv(d, a, xs, xs0, cl, tl, o, k, idxs, selN, ni, rem, t, i)
    case 1:
      LP.LP.CInv(d, a, xs, xs0, cl, tl, o, k, idxs, selN, ni, rem, t, i)
    case 2:
      LP.LP.CInv(d, a, xs, xs0, cl, tl, o, k, idxs, selN, ni, rem, t, i)
    case 3:
      LP.LP.CInv(d, a, xs, xs0, cl, tl, o, k, idxs, selN, ni, rem, t, i)
    case 4:
      LP.LP.FInv(d, a, xs, xs0, cl, tl, o, k, idxs, selN, cj, crem, t)
      & {cjU == U32.from_nat(cj) : U32}
    case 5:
      FN.F5(d, a, xs, xs0, cl, tl, o, k, idxs, selN, cj, crem, cjU, t)
    case 6:
      LP.LP.FInv(d, a, xs, xs0, cl, tl, o, k, idxs, selN, cj, crem, t)
      & {cjU == U32.from_nat(cj) : U32}
    case _:
      Unit

