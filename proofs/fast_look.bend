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
#
# The comparison runs on the whole array, so the lemmas that read the flag
# take the two compared ranges as lying inside the array and away from the
# flag cell. Those are the region-order facts of the layout: the set range is
# below the flag cell (`hssN`), the run range is above it (`hrunN`), and both
# ranges end below `2^d` (`hssd`, `hrund`). They are parameters because the
# base of the set region is a property of the caller's state, not of this
# module; `GL.order_*` supplies the offset part of them.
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

# ---------------------------------------------------------------------------
# From the comparison flag to cell equality
# ---------------------------------------------------------------------------
#
# `W.wcmp` clears the flag cell and then compares `ss + j` with `run + j` for
# `j = 0 .. n-1`; `TW.Fin` reads the flag-1 case as the cell agreement
# `TW.pe` on the view with the flag cleared. A cell of the set or of the run
# is not the flag cell (the flag sits between the two regions), so the
# agreement holds on the view the table claim is stated on.

# One compared cell agrees on the claim's view. The index `j` is bounded by
# the region size (`zi`, `zj` put it inside the array) and by `N`.
def EL.pe_cell(+t: EV.EV.Tr, +flag: U32, +d: Nat,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hzf: {Arr.Arr.u32_zero_from(d, flag) == True{} : Bool},
    +from: U32, +to: U32, +N: Nat, +j: Nat,
    +hpe: {TW.TW.pe(EV.EV.vset(t, flag, 0), from, to, N) == True{} : Bool},
    +hj: {Nat.is_lt(j, N) == True{} : Bool},
    +zi: {Arr.Arr.u32_zero_from(d, U32.add(from, U32.from_nat(j))) == True{}
          : Bool},
    +zj: {Arr.Arr.u32_zero_from(d, U32.add(to, U32.from_nat(j))) == True{}
          : Bool},
    +nei: {U32.is_eq(flag, U32.add(from, U32.from_nat(j))) == False{} : Bool},
    +nej: {U32.is_eq(flag, U32.add(to, U32.from_nat(j))) == False{} : Bool}) ->
  {EV.EV.vget(t, U32.add(from, U32.from_nat(j)))
   == EV.EV.vget(t, U32.add(to, U32.from_nat(j))) : U32}:
  +ev : {EV.EV.vget(EV.EV.vset(t, flag, 0), U32.add(from, U32.from_nat(j)))
         == EV.EV.vget(EV.EV.vset(t, flag, 0), U32.add(to, U32.from_nat(j)))
         : U32} =
    TW.TW.pe_true(EV.EV.vset(t, flag, 0), from, to, N, j, hpe, hj)
  +ei : {EV.EV.vget(EV.EV.vset(t, flag, 0), U32.add(from, U32.from_nat(j)))
         == EV.EV.vget(t, U32.add(from, U32.from_nat(j))) : U32} =
    EV.EV.vget_vset_diff(d, t, flag, U32.add(from, U32.from_nat(j)), 0, hd,
      hlt, hzf, zi, nei)
  +ej : {EV.EV.vget(EV.EV.vset(t, flag, 0), U32.add(to, U32.from_nat(j)))
         == EV.EV.vget(t, U32.add(to, U32.from_nat(j))) : U32} =
    EV.EV.vget_vset_diff(d, t, flag, U32.add(to, U32.from_nat(j)), 0, hd,
      hlt, hzf, zj, nej)
  Equal.trans(U32, EV.EV.vget(t, U32.add(from, U32.from_nat(j))),
    EV.EV.vget(EV.EV.vset(t, flag, 0), U32.add(from, U32.from_nat(j))),
    EV.EV.vget(t, U32.add(to, U32.from_nat(j))),
    Equal.sym(U32, EV.EV.vget(EV.EV.vset(t, flag, 0), U32.add(from, U32.from_nat(j))),
      EV.EV.vget(t, U32.add(from, U32.from_nat(j))), ei),
    Equal.trans(U32,
      EV.EV.vget(EV.EV.vset(t, flag, 0), U32.add(from, U32.from_nat(j))),
      EV.EV.vget(EV.EV.vset(t, flag, 0), U32.add(to, U32.from_nat(j))),
      EV.EV.vget(t, U32.add(to, U32.from_nat(j))), ev, ej))

# Every compared cell agrees on the claim's view, so the cells `ss + j` and
# `run + j` agree for `j = 0 .. N-1`. The flag cell lies above the set range
# (`hssN`) and below the run range (`hrunN`), and both ranges lie inside the
# array of depth `d` (`hssd`, `hrund`).
def EL.eqfrom_go(+t: EV.EV.Tr, +flag: U32, +d: Nat,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +ss: U32, +run: U32, +N: Nat,
    +hpe: {TW.TW.pe(EV.EV.vset(t, flag, 0), ss, run, N) == True{} : Bool},
    +hss: {Nat.is_lt(U32.to_nat(ss), FT.FT.pow2(d)) == True{} : Bool},
    +hrun: {Nat.is_lt(U32.to_nat(run), FT.FT.pow2(d)) == True{} : Bool},
    +hssd: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), FT.FT.pow2(d)) == True{}
            : Bool},
    +hrund: {Nat.is_lt(Nat.add(U32.to_nat(run), N), FT.FT.pow2(d)) == True{}
             : Bool},
    +hssN: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), U32.to_nat(flag)) == True{}
            : Bool},
    +hflagd: {Nat.is_lt(U32.to_nat(flag), FT.FT.pow2(d)) == True{} : Bool},
    +hrunN: {Nat.is_lt(U32.to_nat(flag), U32.to_nat(run)) == True{} : Bool},
    +k: Nat, +j: Nat, +heq: {Nat.add(j, k) == N : Nat}) ->
  EP.EP.EqFrom(t, ss, run, j, k):
  match k:
    case 0n:
      Unit{}
    case 1n+kp:
      +hzf : {Arr.Arr.u32_zero_from(d, flag) == True{} : Bool} =
        FT.FT.u32_zero_from_of_to_nat_lt(d, flag, hflagd)
      +hsucc : {Nat.add(j, 1n+kp) == 1n+Nat.add(j, kp) : Nat} =
        NatProof.NatPrf.add_succ(j, kp)
      +hjs : {Nat.is_lt(j, 1n+Nat.add(j, kp)) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(j, Nat.add(j, kp),
          FT.FT.nat_le_add_l(j, kp))
      +hjN : {Nat.is_lt(j, N) == True{} : Bool} =
        %heq : {Nat.is_lt(j, _) == True{} : Bool}
        %Equal.sym(Nat, Nat.add(j, 1n+kp), 1n+Nat.add(j, kp), hsucc)
          : {Nat.is_lt(j, _) == True{} : Bool}
        hjs
      +hsuccN : {1n+Nat.add(j, kp) == N : Nat} =
        Equal.trans(Nat, 1n+Nat.add(j, kp), Nat.add(j, 1n+kp), N,
          Equal.sym(Nat, Nat.add(j, 1n+kp), 1n+Nat.add(j, kp), hsucc), heq)
      +hNle : {Nat.is_le(N, FT.FT.pow2(d)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(N, Nat.add(U32.to_nat(ss), N),
          FT.FT.pow2(d), FT.FT.nat_le_add_r(U32.to_nat(ss), N),
          NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(ss), N),
            FT.FT.pow2(d), hssd))
      +hj2d : {Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(j, N, FT.FT.pow2(d), hjN, hNle)
      +eass : {U32.to_nat(U32.add(ss, U32.from_nat(j)))
               == Nat.add(U32.to_nat(ss), j) : Nat} =
        EI.EI.at_nat(d, ss, j, hd30, hlt, hss, hj2d)
      +earn : {U32.to_nat(U32.add(run, U32.from_nat(j)))
               == Nat.add(U32.to_nat(run), j) : Nat} =
        EI.EI.at_nat(d, run, j, hd30, hlt, hrun, hj2d)
      +hleJ : {Nat.is_le(j, N) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(j, N, hjN)
      +hssJ : {Nat.is_le(Nat.add(U32.to_nat(ss), j),
                         Nat.add(U32.to_nat(ss), N)) == True{} : Bool} =
        NatProof.Nat.is_le_add_l(j, N, U32.to_nat(ss), hleJ)
      +hrunJ : {Nat.is_le(Nat.add(U32.to_nat(run), j),
                          Nat.add(U32.to_nat(run), N)) == True{} : Bool} =
        NatProof.Nat.is_le_add_l(j, N, U32.to_nat(run), hleJ)
      +hssjD : {Nat.is_lt(Nat.add(U32.to_nat(ss), j), FT.FT.pow2(d))
                == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(ss), j),
          Nat.add(U32.to_nat(ss), N), FT.FT.pow2(d), hssJ, hssd)
      +hrunjD : {Nat.is_lt(Nat.add(U32.to_nat(run), j), FT.FT.pow2(d))
                 == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(run), j),
          Nat.add(U32.to_nat(run), N), FT.FT.pow2(d), hrunJ, hrund)
      +hssj_flag : {Nat.is_lt(Nat.add(U32.to_nat(ss), j), U32.to_nat(flag))
                    == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(ss), j),
          Nat.add(U32.to_nat(ss), N), U32.to_nat(flag), hssJ, hssN)
      +hflag_runj : {Nat.is_lt(U32.to_nat(flag), Nat.add(U32.to_nat(run), j))
                     == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(U32.to_nat(flag), U32.to_nat(run),
          Nat.add(U32.to_nat(run), j), hrunN,
          FT.FT.nat_le_add_l(U32.to_nat(run), j))
      +sf : {Nat.add(U32.to_nat(ss), j)
             == U32.to_nat(U32.add(ss, U32.from_nat(j))) : Nat} =
        Equal.sym(Nat, U32.to_nat(U32.add(ss, U32.from_nat(j))),
          Nat.add(U32.to_nat(ss), j), eass)
      +sr : {Nat.add(U32.to_nat(run), j)
             == U32.to_nat(U32.add(run, U32.from_nat(j))) : Nat} =
        Equal.sym(Nat, U32.to_nat(U32.add(run, U32.from_nat(j))),
          Nat.add(U32.to_nat(run), j), earn)
      +zss : {Arr.Arr.u32_zero_from(d, U32.add(ss, U32.from_nat(j))) == True{}
             : Bool} =
        FT.FT.u32_zero_from_of_to_nat_lt(d, U32.add(ss, U32.from_nat(j)),
          %sf : {Nat.is_lt(_, FT.FT.pow2(d)) == True{} : Bool}
          hssjD)
      +zrun : {Arr.Arr.u32_zero_from(d, U32.add(run, U32.from_nat(j)))
               == True{} : Bool} =
        FT.FT.u32_zero_from_of_to_nat_lt(d, U32.add(run, U32.from_nat(j)),
          %sr : {Nat.is_lt(_, FT.FT.pow2(d)) == True{} : Bool}
          hrunjD)
      +nei : {U32.is_eq(flag, U32.add(ss, U32.from_nat(j))) == False{} : Bool} =
        GL.GL.ne_idx_sym(flag, U32.add(ss, U32.from_nat(j)),
          %sf : {Nat.is_lt(_, U32.to_nat(flag)) == True{} : Bool}
          hssj_flag)
      +nej : {U32.is_eq(flag, U32.add(run, U32.from_nat(j))) == False{} : Bool} =
        GL.GL.ne_idx(flag, U32.add(run, U32.from_nat(j)),
          %sr : {Nat.is_lt(U32.to_nat(flag), _) == True{} : Bool}
          hflag_runj)
      (EL.pe_cell(t, flag, d, hd, hlt, hzf, ss, run, N, j, hpe, hjN, zss,
         zrun, nei, nej),
       EL.eqfrom_go(t, flag, d, hd, hlt, hd30, ss, run, N, hpe, hss, hrun,
         hssd, hrund, hssN, hflagd, hrunN, kp, 1n+j,
         Equal.trans(Nat, Nat.add(1n+j, kp), 1n+Nat.add(j, kp), N, {==},
           hsuccN)))

# The flag test of phases 125/126 read as cell equality on the claim's view:
# `W.wcmp(a, ss, run, n, c, gg)` set the flag to 1 only if the `n` cells at
# `ss` and at `run` agree, and `a`'s view is the claim's view `m`.
def EL.wcmp_eq(a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +ss: U32, +run: U32, +n: U32, +c: U32, +gg: U32, +N: Nat,
    +en: {n == U32.from_nat(N) : U32},
    +eN: {U32.to_nat(n) == N : Nat},
    +hn: {U32.is_lt(n, 2147483648) == True{} : Bool},
    +hflag: {TW.TW.rd(W.wcmp(a, ss, run, n, c, gg), W.wflagcell(c, gg)) == 1
             : U32},
    +m: EV.EV.Tr, +em: {EV.EV.view(a) == m : EV.EV.Tr},
    +hdv: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hss: {Nat.is_lt(U32.to_nat(ss), FT.FT.pow2(d)) == True{} : Bool},
    +hrun: {Nat.is_lt(U32.to_nat(run), FT.FT.pow2(d)) == True{} : Bool},
    +hssd: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), FT.FT.pow2(d)) == True{}
            : Bool},
    +hrund: {Nat.is_lt(Nat.add(U32.to_nat(run), N), FT.FT.pow2(d)) == True{}
             : Bool},
    +hssN: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), U32.to_nat(W.wflagcell(c, gg)))
            == True{} : Bool},
    +hflagd: {Nat.is_lt(U32.to_nat(W.wflagcell(c, gg)), FT.FT.pow2(d)) == True{}
              : Bool},
    +hrunN: {Nat.is_lt(U32.to_nat(W.wflagcell(c, gg)), U32.to_nat(run))
             == True{} : Bool}) ->
  EP.EP.EqFrom(m, ss, run, 0n, N):
  fin : TW.TW.Fin(a, ss, run, c, gg, N) =
    TW.TW.wcmp_sound(a, d, hd, ss, run, n, c, gg, N, en, eN, hn, hflag)
  +hp : {TW.TW.pe(EV.EV.vset(m, W.wflagcell(c, gg), 0), ss, run, N)
         == True{} : Bool} =
    %Equal.cong(EV.EV.Tr, EV.EV.Tr,
      z => EV.EV.vset(z, W.wflagcell(c, gg), 0), EV.EV.view(a), m, em)
      : {TW.TW.pe(_, ss, run, N) == True{} : Bool}
    fin
  EL.eqfrom_go(m, W.wflagcell(c, gg), d, hdv, hlt, hd30, ss, run, N, hp, hss,
    hrun, hssd, hrund, hssN, hflagd, hrunN, N, 0n, {==})

# ---------------------------------------------------------------------------
# A lookup hit gives a lower bound
# ---------------------------------------------------------------------------
#
# The slot `s` of the bucket holds a run of the current set's ids: its packed
# size is `|S|` and its value is a lower bound for the run's words. The
# comparison flag says the run equals the current set cell by cell, so the
# value is a lower bound for `S` as well.

# `s` is a slot of the table, its packed cell and witness cell are read into
# `v` and `w`, and the comparison flag of `W.wcmp` at `run` reads 1.
def EL.hit_lb_go(+m: EV.EV.Tr, +s: U32, +woff: U32, +ss: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    -S: +List<+List<Nat>>, +ids: +List<U32>, +n: U32, +N: Nat,
    +c: U32, +gg: U32,
    sl: EP.EP.SlotOk(m, s, woff, G, C),
    hs: EP.EP.CellsFrom(m, ss, 0n, ids),
    +hlen: {List.length(&2, U32, ids) == U32.to_nat(n) : Nat},
    +hds: {EP.EP.decode(C, ids) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    +v: U32, +w: U32, +run: U32,
    +hv: {v == EP.EP.rd(m, U32.add(s, 2)) : U32},
    +hw: {w == EP.EP.rd(m, U32.add(s, 3)) : U32},
    +hshrn: {U32.shrn(v, 19n) == n : U32},
    +hw0: {U32.is_eq(w, 0) == False{} : Bool},
    +hrun: {EP.EP.run_off(woff, w) == run : U32},
    a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +em: {EV.EV.view(a) == m : EV.EV.Tr},
    +hdv: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +en: {n == U32.from_nat(N) : U32},
    +eN: {U32.to_nat(n) == N : Nat},
    +hn: {U32.is_lt(n, 2147483648) == True{} : Bool},
    +hflag: {TW.TW.rd(W.wcmp(a, ss, run, n, c, gg), W.wflagcell(c, gg)) == 1
             : U32},
    +hss: {Nat.is_lt(U32.to_nat(ss), FT.FT.pow2(d)) == True{} : Bool},
    +hrunD: {Nat.is_lt(U32.to_nat(run), FT.FT.pow2(d)) == True{} : Bool},
    +hssd: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), FT.FT.pow2(d)) == True{}
            : Bool},
    +hrund: {Nat.is_lt(Nat.add(U32.to_nat(run), N), FT.FT.pow2(d)) == True{}
             : Bool},
    +hssN: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), U32.to_nat(W.wflagcell(c, gg)))
            == True{} : Bool},
    +hflagd: {Nat.is_lt(U32.to_nat(W.wflagcell(c, gg)), FT.FT.pow2(d)) == True{}
              : Bool},
    +hrunN: {Nat.is_lt(U32.to_nat(W.wflagcell(c, gg)), U32.to_nat(run))
             == True{} : Bool}) ->
  FG.FG.LB(G, S, U32.to_nat(U32.and(v, 262143))):
  +hpn : {EP.EP.pk_n(v) == U32.to_nat(n) : Nat} = EL.pk_n_of_shr(v, n, hshrn)
  +hpn2 : {EP.EP.pk_n(EP.EP.rd(m, U32.add(s, 2))) == U32.to_nat(n) : Nat} =
    %hv : {EP.EP.pk_n(_) == U32.to_nat(n) : Nat}
    hpn
  +hls : {List.length(&2, U32, ids) == EP.EP.pk_n(EP.EP.rd(m, U32.add(s, 2)))
          : Nat} =
    Equal.trans(Nat, List.length(&2, U32, ids), U32.to_nat(n),
      EP.EP.pk_n(EP.EP.rd(m, U32.add(s, 2))), hlen,
      Equal.sym(Nat, EP.EP.pk_n(EP.EP.rd(m, U32.add(s, 2))), U32.to_nat(n),
        hpn2))
  +hwsl : {U32.is_eq(EP.EP.rd(m, U32.add(s, 3)), 0) == False{} : Bool} =
    Equal.trans(Bool, U32.is_eq(EP.EP.rd(m, U32.add(s, 3)), 0),
      U32.is_eq(w, 0), False{},
      Equal.cong(U32, Bool, z => U32.is_eq(z, 0), EP.EP.rd(m, U32.add(s, 3)), w,
        Equal.sym(U32, w, EP.EP.rd(m, U32.add(s, 3)), hw)),
      hw0)
  +epk : {EP.EP.pk_n(EP.EP.rd(m, U32.add(s, 2))) == N : Nat} =
    Equal.trans(Nat, EP.EP.pk_n(EP.EP.rd(m, U32.add(s, 2))), U32.to_nat(n), N,
      hpn2, eN)
  +erun : {EP.EP.run_off(woff, EP.EP.rd(m, U32.add(s, 3))) == run : U32} =
    Equal.trans(U32, EP.EP.run_off(woff, EP.EP.rd(m, U32.add(s, 3))),
      EP.EP.run_off(woff, w), run,
      Equal.cong(U32, U32, z => EP.EP.run_off(woff, z),
        EP.EP.rd(m, U32.add(s, 3)), w,
        Equal.sym(U32, w, EP.EP.rd(m, U32.add(s, 3)), hw)),
      hrun)
  eqf : EP.EP.EqFrom(m, ss, run, 0n, N) =
    EL.wcmp_eq(a, d, hd, ss, run, n, c, gg, N, en, eN, hn, hflag, m, em, hdv,
      hlt, hd30, hss, hrunD, hssd, hrund, hssN, hflagd, hrunN)
  heA : EP.EP.EqFrom(m, ss, run, 0n, EP.EP.pk_n(EP.EP.rd(m, U32.add(s, 2)))) =
    %Equal.sym(Nat, EP.EP.pk_n(EP.EP.rd(m, U32.add(s, 2))), N, epk)
      : EP.EP.EqFrom(m, ss, run, 0n, _)
    eqf
  heB : EP.EP.EqFrom(m, ss, EP.EP.run_off(woff, EP.EP.rd(m, U32.add(s, 3))),
           0n, EP.EP.pk_n(EP.EP.rd(m, U32.add(s, 2)))) =
    %Equal.sym(U32, EP.EP.run_off(woff, EP.EP.rd(m, U32.add(s, 3))), run, erun)
      : EP.EP.EqFrom(m, ss, _, 0n,
          EP.EP.pk_n(EP.EP.rd(m, U32.add(s, 2))))
    heA
  +ev : {EP.EP.pk_val(EP.EP.rd(m, U32.add(s, 2)))
         == U32.to_nat(U32.and(v, 262143)) : Nat} =
    Equal.trans(Nat, EP.EP.pk_val(EP.EP.rd(m, U32.add(s, 2))),
      EP.EP.pk_val(v), U32.to_nat(U32.and(v, 262143)),
      Equal.cong(U32, Nat, z => EP.EP.pk_val(z), EP.EP.rd(m, U32.add(s, 2)), v,
        Equal.sym(U32, v, EP.EP.rd(m, U32.add(s, 2)), hv)),
      EL.pk_val_of_and(v))
  %ev : FG.FG.LB(G, S, _)
  EP.EP.slot_hit(m, s, woff, ss, G, C, S, ids, sl, hwsl, hs, hls, hds, heB)

def EL.hit_lb(+m: EV.EV.Tr, +s: U32, +woff: U32, +ss: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    -S: +List<+List<Nat>>, +ids: +List<U32>, +n: U32, +N: Nat,
    +c: U32, +gg: U32,
    sl: EP.EP.SlotOk(m, s, woff, G, C),
    hs: EP.EP.CellsFrom(m, ss, 0n, ids),
    +hlen: {List.length(&2, U32, ids) == U32.to_nat(n) : Nat},
    +hds: {EP.EP.decode(C, ids) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    +v: U32, +w: U32, +run: U32,
    +hv: {v == EP.EP.rd(m, U32.add(s, 2)) : U32},
    +hw: {w == EP.EP.rd(m, U32.add(s, 3)) : U32},
    +hokw: {U32.is_eq(U32.mul(A.eq01(U32.shrn(v, 19n), n), A.nz(w)), 0)
            == False{} : Bool},
    +hrun: {EP.EP.run_off(woff, w) == run : U32},
    a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +em: {EV.EV.view(a) == m : EV.EV.Tr},
    +hdv: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +en: {n == U32.from_nat(N) : U32},
    +eN: {U32.to_nat(n) == N : Nat},
    +hn: {U32.is_lt(n, 2147483648) == True{} : Bool},
    +hflag: {TW.TW.rd(W.wcmp(a, ss, run, n, c, gg), W.wflagcell(c, gg)) == 1
             : U32},
    +hss: {Nat.is_lt(U32.to_nat(ss), FT.FT.pow2(d)) == True{} : Bool},
    +hrunD: {Nat.is_lt(U32.to_nat(run), FT.FT.pow2(d)) == True{} : Bool},
    +hssd: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), FT.FT.pow2(d)) == True{}
            : Bool},
    +hrund: {Nat.is_lt(Nat.add(U32.to_nat(run), N), FT.FT.pow2(d)) == True{}
             : Bool},
    +hssN: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), U32.to_nat(W.wflagcell(c, gg)))
            == True{} : Bool},
    +hflagd: {Nat.is_lt(U32.to_nat(W.wflagcell(c, gg)), FT.FT.pow2(d)) == True{}
              : Bool},
    +hrunN: {Nat.is_lt(U32.to_nat(W.wflagcell(c, gg)), U32.to_nat(run))
             == True{} : Bool}) ->
  FG.FG.LB(G, S, U32.to_nat(U32.and(v, 262143))):
  +hshrn : {U32.shrn(v, 19n) == n : U32} =
    Arr.Arr.dpair_l({U32.shrn(v, 19n) == n : U32},
      {U32.is_eq(w, 0) == False{} : Bool}, EL.okw_split(v, n, w, hokw))
  +hw0 : {U32.is_eq(w, 0) == False{} : Bool} =
    Arr.Arr.dpair_r({U32.shrn(v, 19n) == n : U32},
      {U32.is_eq(w, 0) == False{} : Bool}, EL.okw_split(v, n, w, hokw))

  EL.hit_lb_go(m, s, woff, ss, G, C, S, ids, n, N, c, gg, sl, hs, hlen, hds,
    v, w, run, hv, hw, hshrn, hw0, hrun, a, d, hd, em, hdv, hlt, hd30, en,
    eN, hn, hflag, hss, hrunD, hssd, hrund, hssN, hflagd, hrunN)


# ---------------------------------------------------------------------------
# The cells phase 92 computes
# ---------------------------------------------------------------------------
#
# Phase 92 reads the two hash words, masks one into a bucket number `b` and
# computes `base = off_tt + b * 8`, the bucket's first cell. The bucket number
# is below the bucket count, so `base` is the bucket `EP.bucket` names. The
# four cells of the upper slot are `base + 4 .. base + 7` and those of the
# lower slot are `base .. base + 3`.

def EL.probe_slot(+c: U32, +gg: U32, +bcur: U32,
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {U32.is_lt(U32.and(bcur, E.ttmask(c)), Geo.ttb(c)) == True{} : Bool},
    {U32.add(Geo.off_tt(c, gg),
       U32.mul(U32.and(bcur, E.ttmask(c)), 8))
     == EP.EP.bucket(c, gg, U32.and(bcur, E.ttmask(c))) : U32}>:
  EI.EI.bucket_mask0(c, gg, bcur, hc)

# `a + (h + k) == (a + h) + k` when the inner sum does not wrap.
def EL.add_shift(+a: U32, +h: U32, +k: U32,
    +ha: {U32.is_lt(a, 1073741824) == True{} : Bool},
    +hh: {U32.is_lt(h, 1073741824) == True{} : Bool},
    +hk: {U32.is_lt(k, 1073741824) == True{} : Bool},
    +hhk: {U32.is_lt(U32.add(h, k), 1073741824) == True{} : Bool},
    +hah: {U32.is_lt(U32.add(a, h), 1073741824) == True{} : Bool}) ->
  {U32.add(U32.add(a, h), k) == U32.add(a, U32.add(h, k)) : U32}:
  +e1 : {U32.to_nat(U32.add(U32.add(a, h), k))
         == Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(h)), U32.to_nat(k))
         : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(U32.add(a, h), k)),
      Nat.add(U32.to_nat(U32.add(a, h)), U32.to_nat(k)),
      Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(h)), U32.to_nat(k)),
      GL.GL.add_nat(U32.add(a, h), k, hah, hk),
      Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(k)),
        U32.to_nat(U32.add(a, h)),
        Nat.add(U32.to_nat(a), U32.to_nat(h)),
        GL.GL.add_nat(a, h, ha, hh)))
  +e2 : {U32.to_nat(U32.add(a, U32.add(h, k)))
         == Nat.add(U32.to_nat(a), Nat.add(U32.to_nat(h), U32.to_nat(k)))
         : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(a, U32.add(h, k))),
      Nat.add(U32.to_nat(a), U32.to_nat(U32.add(h, k))),
      Nat.add(U32.to_nat(a), Nat.add(U32.to_nat(h), U32.to_nat(k))),
      GL.GL.add_nat(a, U32.add(h, k), ha, hhk),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(a), z),
        U32.to_nat(U32.add(h, k)),
        Nat.add(U32.to_nat(h), U32.to_nat(k)),
        GL.GL.add_nat(h, k, hh, hk)))
  EI.EI.u32_eq_of_nat_eq(U32.add(U32.add(a, h), k),
    U32.add(a, U32.add(h, k)),
    Equal.trans(Nat, U32.to_nat(U32.add(U32.add(a, h), k)),
      Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(h)), U32.to_nat(k)),
      U32.to_nat(U32.add(a, U32.add(h, k))), e1,
      Equal.trans(Nat,
        Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(h)), U32.to_nat(k)),
        Nat.add(U32.to_nat(a), Nat.add(U32.to_nat(h), U32.to_nat(k))),
        U32.to_nat(U32.add(a, U32.add(h, k))),
        NatProof.NatPrf.add_assoc(U32.to_nat(a), U32.to_nat(h),
          U32.to_nat(k)),
        Equal.sym(Nat, U32.to_nat(U32.add(a, U32.add(h, k))),
          Nat.add(U32.to_nat(a), Nat.add(U32.to_nat(h), U32.to_nat(k))),
          e2))))

# Read a cell whose index is a different spelling of the same one.
def EL.rd_cong(+m: EV.EV.Tr, +i: U32, +j: U32, +v: U32,
    +hv: {v == EP.EP.rd(m, i) : U32}, +e: {i == j : U32}) ->
  {v == EP.EP.rd(m, j) : U32}:
  Equal.trans(U32, v, EP.EP.rd(m, i), EP.EP.rd(m, j), hv,
    Equal.cong(U32, U32, z => EP.EP.rd(m, z), i, j, e))

# The lower slot's four cells, read as `base + 0 .. base + 3`.
def EL.lo_cell(+base: U32, +k: U32) ->
  {U32.add(U32.add(base, 0), k) == U32.add(base, k) : U32}:
  EI.EI.add0_l(base, k)

# The upper slot's four cells, read as `base + 4 .. base + 7`.
def EL.hi_cell(+base: U32, +k: U32,
    +ha: {U32.is_lt(base, 1073741824) == True{} : Bool},
    +hk: {U32.is_lt(k, 1073741824) == True{} : Bool},
    +hhk: {U32.is_lt(U32.add(4, k), 1073741824) == True{} : Bool},
    +hah: {U32.is_lt(U32.add(base, 4), 1073741824) == True{} : Bool}) ->
  {U32.add(U32.add(base, 4), k) == U32.add(base, U32.add(4, k)) : U32}:
  EL.add_shift(base, 4, k, ha, {==}, hk, hhk, hah)

# ---------------------------------------------------------------------------
# The lookup at the phase-92 base
# ---------------------------------------------------------------------------
#
# `v` and `w` are the packed value and the witness word of the slot the lookup
# settled on, read as phases 96/99 read them: the lower slot's cells 2 and 3 at
# `base + 2` and `base + 3`, the upper slot's at `base + 6` and `base + 7`.

def EL.lookup_lo(+m: EV.EV.Tr, +c: U32, +gg: U32, +b: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    -S: +List<+List<Nat>>, +ids: +List<U32>, +n: U32, +N: Nat,
    ok: EP.EP.TTOk(m, c, gg, G, C),
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +base: U32, +hene: {base == EP.EP.bucket(c, gg, b) : U32},
    +ss: U32, +v: U32, +w: U32, +run: U32,
    +hv: {v == EP.EP.rd(m, U32.add(base, 2)) : U32},
    +hw: {w == EP.EP.rd(m, U32.add(base, 3)) : U32},
    +hokw: {U32.is_eq(U32.mul(A.eq01(U32.shrn(v, 19n), n), A.nz(w)), 0)
            == False{} : Bool},
    +hrun: {EP.EP.run_off(Geo.off_wit(c, gg), w) == run : U32},
    hs: EP.EP.CellsFrom(m, ss, 0n, ids),
    +hlen: {List.length(&2, U32, ids) == U32.to_nat(n) : Nat},
    +hds: {EP.EP.decode(C, ids) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +em: {EV.EV.view(a) == m : EV.EV.Tr},
    +hdv: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +en: {n == U32.from_nat(N) : U32},
    +eN: {U32.to_nat(n) == N : Nat},
    +hn: {U32.is_lt(n, 2147483648) == True{} : Bool},
    +hflag: {TW.TW.rd(W.wcmp(a, ss, run, n, c, gg), W.wflagcell(c, gg)) == 1
             : U32},
    +hss: {Nat.is_lt(U32.to_nat(ss), FT.FT.pow2(d)) == True{} : Bool},
    +hrunD: {Nat.is_lt(U32.to_nat(run), FT.FT.pow2(d)) == True{} : Bool},
    +hssd: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), FT.FT.pow2(d)) == True{}
            : Bool},
    +hrund: {Nat.is_lt(Nat.add(U32.to_nat(run), N), FT.FT.pow2(d)) == True{}
             : Bool},
    +hssN: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), U32.to_nat(W.wflagcell(c, gg)))
            == True{} : Bool},
    +hflagd: {Nat.is_lt(U32.to_nat(W.wflagcell(c, gg)), FT.FT.pow2(d)) == True{}
              : Bool},
    +hrunN: {Nat.is_lt(U32.to_nat(W.wflagcell(c, gg)), U32.to_nat(run))
             == True{} : Bool}) ->
  FG.FG.LB(G, S, U32.to_nat(U32.and(v, 262143))):
  sl0 : EP.EP.SlotOk(m, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg), G, C) =
    EI.EI.pair_fst(EP.EP.SlotOk(m, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg),
        G, C),
      EP.EP.SlotOk(m, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg),
        G, C),
      ok(b, hb), x => y => x)
  sl : EP.EP.SlotOk(m, base, Geo.off_wit(c, gg), G, C) =
    %Equal.sym(U32, base, EP.EP.bucket(c, gg, b), hene)
      : EP.EP.SlotOk(m, _, Geo.off_wit(c, gg), G, C)
    sl0
  EL.hit_lb(m, base, Geo.off_wit(c, gg), ss, G, C, S, ids, n, N, c, gg, sl, hs,
    hlen, hds, v, w, run, hv, hw, hokw, hrun, a, d, hd, em, hdv, hlt, hd30, en,
    eN, hn, hflag, hss, hrunD, hssd, hrund, hssN, hflagd, hrunN)

def EL.lookup_hi(+m: EV.EV.Tr, +c: U32, +gg: U32, +b: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    -S: +List<+List<Nat>>, +ids: +List<U32>, +n: U32, +N: Nat,
    ok: EP.EP.TTOk(m, c, gg, G, C),
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +base: U32, +hene: {base == EP.EP.bucket(c, gg, b) : U32},
    +ss: U32, +v: U32, +w: U32, +run: U32,
    +hbase: {U32.is_lt(base, 1073741824) == True{} : Bool},
    +hb4: {U32.is_lt(U32.add(base, 4), 1073741824) == True{} : Bool},
    +hv: {v == EP.EP.rd(m, U32.add(base, U32.add(4, 2))) : U32},
    +hw: {w == EP.EP.rd(m, U32.add(base, U32.add(4, 3))) : U32},
    +hokw: {U32.is_eq(U32.mul(A.eq01(U32.shrn(v, 19n), n), A.nz(w)), 0)
            == False{} : Bool},
    +hrun: {EP.EP.run_off(Geo.off_wit(c, gg), w) == run : U32},
    hs: EP.EP.CellsFrom(m, ss, 0n, ids),
    +hlen: {List.length(&2, U32, ids) == U32.to_nat(n) : Nat},
    +hds: {EP.EP.decode(C, ids) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +em: {EV.EV.view(a) == m : EV.EV.Tr},
    +hdv: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +en: {n == U32.from_nat(N) : U32},
    +eN: {U32.to_nat(n) == N : Nat},
    +hn: {U32.is_lt(n, 2147483648) == True{} : Bool},
    +hflag: {TW.TW.rd(W.wcmp(a, ss, run, n, c, gg), W.wflagcell(c, gg)) == 1
             : U32},
    +hss: {Nat.is_lt(U32.to_nat(ss), FT.FT.pow2(d)) == True{} : Bool},
    +hrunD: {Nat.is_lt(U32.to_nat(run), FT.FT.pow2(d)) == True{} : Bool},
    +hssd: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), FT.FT.pow2(d)) == True{}
            : Bool},
    +hrund: {Nat.is_lt(Nat.add(U32.to_nat(run), N), FT.FT.pow2(d)) == True{}
             : Bool},
    +hssN: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), U32.to_nat(W.wflagcell(c, gg)))
            == True{} : Bool},
    +hflagd: {Nat.is_lt(U32.to_nat(W.wflagcell(c, gg)), FT.FT.pow2(d)) == True{}
              : Bool},
    +hrunN: {Nat.is_lt(U32.to_nat(W.wflagcell(c, gg)), U32.to_nat(run))
             == True{} : Bool}) ->
  FG.FG.LB(G, S, U32.to_nat(U32.and(v, 262143))):
  sl0 : EP.EP.SlotOk(m, U32.add(EP.EP.bucket(c, gg, b), 4),
      Geo.off_wit(c, gg), G, C) =
    EI.EI.pair_snd(EP.EP.SlotOk(m, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg),
        G, C),
      EP.EP.SlotOk(m, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg),
        G, C),
      ok(b, hb), x => y => y)
  sl : EP.EP.SlotOk(m, U32.add(base, 4), Geo.off_wit(c, gg), G, C) =
    %Equal.sym(U32, U32.add(base, 4), U32.add(EP.EP.bucket(c, gg, b), 4), 
        Equal.cong(U32, U32, z => U32.add(z, 4), base,
          EP.EP.bucket(c, gg, b), hene))
      : EP.EP.SlotOk(m, _, Geo.off_wit(c, gg), G, C)
    sl0
  +ek2 : {U32.add(U32.add(base, 4), 2) == U32.add(base, U32.add(4, 2)) : U32} =
    EL.hi_cell(base, 2, hbase, {==}, {==}, hb4)
  +ek3 : {U32.add(U32.add(base, 4), 3) == U32.add(base, U32.add(4, 3)) : U32} =
    EL.hi_cell(base, 3, hbase, {==}, {==}, hb4)
  +hv2 : {v == EP.EP.rd(m, U32.add(U32.add(base, 4), 2)) : U32} =
    EL.rd_cong(m, U32.add(base, U32.add(4, 2)), U32.add(U32.add(base, 4), 2),
      v, hv, Equal.sym(U32, U32.add(U32.add(base, 4), 2),
        U32.add(base, U32.add(4, 2)), ek2))
  +hw2 : {w == EP.EP.rd(m, U32.add(U32.add(base, 4), 3)) : U32} =
    EL.rd_cong(m, U32.add(base, U32.add(4, 3)), U32.add(U32.add(base, 4), 3),
      w, hw, Equal.sym(U32, U32.add(U32.add(base, 4), 3),
        U32.add(base, U32.add(4, 3)), ek3))
  EL.hit_lb(m, U32.add(base, 4), Geo.off_wit(c, gg), ss, G, C, S, ids, n, N, c,
    gg, sl, hs, hlen, hds, v, w, run, hv2, hw2, hokw, hrun, a, d, hd, em, hdv,
    hlt, hd30, en, eN, hn, hflag, hss, hrunD, hssd, hrund, hssN, hflagd, hrunN)

# The hit test at the probe: `hi` says which slot the keys put the lookup on.
# The packed value and the witness word are read as the phases read them:
# `base + 4 * hi + 2` and `base + 4 * hi + 3` (`0/1` times 4).
def EL.lookup_ok(+hi: Bool, +m: EV.EV.Tr, +c: U32, +gg: U32, +b: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    -S: +List<+List<Nat>>, +ids: +List<U32>, +n: U32, +N: Nat,
    ok: EP.EP.TTOk(m, c, gg, G, C),
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +base: U32, +hene: {base == EP.EP.bucket(c, gg, b) : U32},
    +ss: U32, +v: U32, +w: U32, +run: U32,
    +hbase: {U32.is_lt(base, 1073741824) == True{} : Bool},
    +hb4: {U32.is_lt(U32.add(base, 4), 1073741824) == True{} : Bool},
    +hv: {v == EP.EP.rd(m, U32.add(base,
            U32.add(U32.mul(FA.FA.b01(hi), 4), 2))) : U32},
    +hw: {w == EP.EP.rd(m, U32.add(base,
            U32.add(U32.mul(FA.FA.b01(hi), 4), 3))) : U32},
    +hokw: {U32.is_eq(U32.mul(A.eq01(U32.shrn(v, 19n), n), A.nz(w)), 0)
            == False{} : Bool},
    +hrun: {EP.EP.run_off(Geo.off_wit(c, gg), w) == run : U32},
    hs: EP.EP.CellsFrom(m, ss, 0n, ids),
    +hlen: {List.length(&2, U32, ids) == U32.to_nat(n) : Nat},
    +hds: {EP.EP.decode(C, ids) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +em: {EV.EV.view(a) == m : EV.EV.Tr},
    +hdv: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +en: {n == U32.from_nat(N) : U32},
    +eN: {U32.to_nat(n) == N : Nat},
    +hn: {U32.is_lt(n, 2147483648) == True{} : Bool},
    +hflag: {TW.TW.rd(W.wcmp(a, ss, run, n, c, gg), W.wflagcell(c, gg)) == 1
             : U32},
    +hss: {Nat.is_lt(U32.to_nat(ss), FT.FT.pow2(d)) == True{} : Bool},
    +hrunD: {Nat.is_lt(U32.to_nat(run), FT.FT.pow2(d)) == True{} : Bool},
    +hssd: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), FT.FT.pow2(d)) == True{}
            : Bool},
    +hrund: {Nat.is_lt(Nat.add(U32.to_nat(run), N), FT.FT.pow2(d)) == True{}
             : Bool},
    +hssN: {Nat.is_lt(Nat.add(U32.to_nat(ss), N), U32.to_nat(W.wflagcell(c, gg)))
            == True{} : Bool},
    +hflagd: {Nat.is_lt(U32.to_nat(W.wflagcell(c, gg)), FT.FT.pow2(d)) == True{}
              : Bool},
    +hrunN: {Nat.is_lt(U32.to_nat(W.wflagcell(c, gg)), U32.to_nat(run))
             == True{} : Bool}) ->
  FG.FG.LB(G, S, U32.to_nat(U32.and(v, 262143))):
  match hi:
    case True{}:
      EL.lookup_hi(m, c, gg, b, G, C, S, ids, n, N, ok, hb, base, hene, ss, v,
        w, run, hbase, hb4, hv, hw, hokw, hrun, hs, hlen, hds, a, d, hd, em,
        hdv, hlt, hd30, en, eN, hn, hflag, hss, hrunD, hssd, hrund, hssN,
        hflagd, hrunN)
    case False{}:
      EL.lookup_lo(m, c, gg, b, G, C, S, ids, n, N, ok, hb, base, hene, ss, v,
        w, run, hv, hw, hokw, hrun, hs, hlen, hds, a, d, hd, em, hdv, hlt,
        hd30, en, eN, hn, hflag, hss, hrunD, hssd, hrund, hssN, hflagd, hrunN)
