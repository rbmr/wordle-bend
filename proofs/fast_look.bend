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
