# Meaning of a transposition-table lookup hit in `src/fast/engine.bend`
# (phases 90-99 and 124-127).
#
# A hit is only a candidate: the phases compare the two key words, then check
# that the stored packed value names the current set size (`okw`, phase 124)
# and that the stored run of ids equals the current set cell by cell
# (`W.wcmp`, phases 125/126). This module proves that such a hit yields the
# stored value as a lower bound for the current set, which is what lets the
# search reuse a cached bound.
#
# The layers are: `EL.pk_n_of_shr` and `EL.okw_split` decode the packed size
# and open the phase-124 test; `EL.pe_cell`/`EL.eqfrom_go`/`EL.wcmp_eq` turn
# the comparison flag into the cell equality `EP.EqFrom` the hit needs, on the
# view the table claim is stated on; `EL.hit_lb` combines that with the slot
# claim through `EP.slot_hit`; and `EL.probe_*`/`EL.lookup_ok` name the cells
# that phase 92 computes and phases 93-99 read.
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_u32.bend as FU
import ./fast_arith.bend as FA
import ./fast_tbl.bend as FT
import ./fast_ep.bend as EP
import ./fast_glue.bend as FG
import ./fast_geo.bend as GL
import ./fast_view.bend as EV
import ./fast_ttw.bend as TW
import ./fast_ins.bend as EI
import ../src/fast/ttw.bend as W
import ../src/fast/geo.bend as Geo
import ../src/fast/arith.bend as A
import ../src/fast/engine.bend as E

# ---------------------------------------------------------------------------
# The packed value reads back the size and the value
# ---------------------------------------------------------------------------

# `EP.pk_n` is the shift the code performs (phase 124), so a packed value
# whose size field is `n` has size `U32.to_nat(n)`.
def EL.pk_n_of_shr(+v: U32, +n: U32,
    +h: {U32.shrn(v, 19n) == n : U32}) ->
  {EP.EP.pk_n(v) == U32.to_nat(n) : Nat}:
  Equal.cong(U32, Nat, x => U32.to_nat(x), U32.shrn(v, 19n), n, h)

# `EP.pk_val` is the mask phase 127 performs.
def EL.pk_val_of_and(+v: U32) ->
  {EP.EP.pk_val(v) == U32.to_nat(U32.and(v, 262143)) : Nat}:
  {==}

# ---------------------------------------------------------------------------
# The phase 124 test
# ---------------------------------------------------------------------------
#
# `okw = mul(eq01(shrn(v, 19), n), nz(w))` is a product of two 0/1 values, so
# a nonzero product makes both factors 1.

# `not b` is true only when `b` is false.
def EL.not_true(b: Bool, +h: {Bool.not(b) == True{} : Bool}) ->
  {b == False{} : Bool}:
  match b:
    case True{}:
      +e : {Bool.not(True{}) == True{} : Bool} = h
      Empty.absurd({True{} == False{} : Bool},
        Logic.Proof.true_ne_false(
          Equal.trans(Bool, True{}, Bool.not(True{}), False{},
            Equal.sym(Bool, Bool.not(True{}), True{}, e), {==})))
    case False{}:
      {==}

# A 0/1 value times zero is zero.
def EL.mul_zero_r01(b: Bool) -> {U32.mul(FA.FA.b01(b), 0) == 0 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# A nonzero product of two 0/1 values has a true first factor.
def EL.mul01_l(b1: Bool, +y: U32,
    +h: {U32.is_eq(U32.mul(FA.FA.b01(b1), y), 0) == False{} : Bool}) ->
  {b1 == True{} : Bool}:
  match b1:
    case True{}:
      {==}
    case False{}:
      +e0 : {U32.mul(FA.FA.b01(False{}), y) == 0 : U32} = TW.TW.mul_zero_l(y)
      +e1 : {U32.is_eq(U32.mul(FA.FA.b01(False{}), y), 0) == True{} : Bool} =
        Equal.trans(Bool, U32.is_eq(U32.mul(FA.FA.b01(False{}), y), 0),
          U32.is_eq(0, 0), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
            U32.mul(FA.FA.b01(False{}), y), 0, e0),
          Arr.Arr.u32_is_eq_refl(0))
      Empty.absurd({False{} == True{} : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{},
            U32.is_eq(U32.mul(FA.FA.b01(False{}), y), 0), True{},
            Equal.sym(Bool,
              U32.is_eq(U32.mul(FA.FA.b01(False{}), y), 0), False{}, h), e1)))

# A nonzero product of two 0/1 values has a true second factor.
def EL.mul01_r(x: Bool, b2: Bool,
    +h: {U32.is_eq(U32.mul(FA.FA.b01(x), FA.FA.b01(b2)), 0) == False{}
         : Bool}) ->
  {b2 == True{} : Bool}:
  match b2:
    case True{}:
      {==}
    case False{}:
      +e0 : {U32.mul(FA.FA.b01(x), FA.FA.b01(False{})) == 0 : U32} =
        EL.mul_zero_r01(x)
      +e1 : {U32.is_eq(U32.mul(FA.FA.b01(x), FA.FA.b01(False{})), 0) == True{}
             : Bool} =
        Equal.trans(Bool,
          U32.is_eq(U32.mul(FA.FA.b01(x), FA.FA.b01(False{})), 0),
          U32.is_eq(0, 0), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
            U32.mul(FA.FA.b01(x), FA.FA.b01(False{})), 0, e0),
          Arr.Arr.u32_is_eq_refl(0))
      Empty.absurd({False{} == True{} : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{},
            U32.is_eq(U32.mul(FA.FA.b01(x), FA.FA.b01(False{})), 0), True{},
            Equal.sym(Bool,
              U32.is_eq(U32.mul(FA.FA.b01(x), FA.FA.b01(False{})), 0), False{},
              h), e1)))

# The two facts phase 124 tests when it goes on to phase 125: the packed size
# field is the current set size and the witness word is nonzero.
def EL.okw_split(+v: U32, +n: U32, +w: U32,
    +h: {U32.is_eq(U32.mul(A.eq01(U32.shrn(v, 19n), n), A.nz(w)), 0)
         == False{} : Bool}) ->
  Arr.Arr.DPair<{U32.shrn(v, 19n) == n : U32},
    {U32.is_eq(w, 0) == False{} : Bool}>:
  +h1 : {A.eq01(U32.shrn(v, 19n), n)
         == FA.FA.b01(U32.is_eq(U32.shrn(v, 19n), n)) : U32} =
    FA.FA.eq01_eq(U32.shrn(v, 19n), n)
  +h2 : {U32.is_eq(U32.mul(FA.FA.b01(U32.is_eq(U32.shrn(v, 19n), n)),
                           A.nz(w)), 0) == False{} : Bool} =
    %h1 : {U32.is_eq(U32.mul(_, A.nz(w)), 0) == False{} : Bool}
    h
  +hb1 : {U32.is_eq(U32.shrn(v, 19n), n) == True{} : Bool} =
    EL.mul01_l(U32.is_eq(U32.shrn(v, 19n), n), A.nz(w), h2)
  +hnz : {A.nz(w) == FA.FA.b01(Bool.not(U32.is_eq(w, 0))) : U32} =
    FA.FA.nz_eq(w)
  +h3 : {U32.is_eq(U32.mul(FA.FA.b01(U32.is_eq(U32.shrn(v, 19n), n)),
                           FA.FA.b01(Bool.not(U32.is_eq(w, 0)))), 0)
         == False{} : Bool} =
    %hnz : {U32.is_eq(U32.mul(FA.FA.b01(U32.is_eq(U32.shrn(v, 19n), n)), _),
                       0) == False{} : Bool}
    h2
  +hb2 : {Bool.not(U32.is_eq(w, 0)) == True{} : Bool} =
    EL.mul01_r(U32.is_eq(U32.shrn(v, 19n), n), Bool.not(U32.is_eq(w, 0)), h3)
  Arr.DPair{Arr.Arr.u32_is_eq_true(U32.shrn(v, 19n), n, hb1),
    EL.not_true(U32.is_eq(w, 0), hb2)}
