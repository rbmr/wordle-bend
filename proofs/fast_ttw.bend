# Soundness of the cell comparison `W.wcmp` (`src/fast/ttw.bend`).
#
# `W.wcmp(a, from, to, n, c, gg)` clears the flag cell, then compares
# `a[from + j]` with `a[to + j]` for `j = 0 .. n-1` and writes 1 to the flag
# cell iff every pair agrees. The soundness statement is: if the flag cell
# reads 1 afterwards, then the cells agree (`TW.pe`).
#
# This module proves the ingredients of that argument: the specification on
# the array view, the counter and cell-step lemmas, the read/write
# continuations that thread a linear array exactly like the code, and the
# phase transition `TW.p1_use`. The `TW.Goal` type family states a loop goal
# with the phase and fuel as indices, so two goals compare without unfolding
# the recursive `W.wcm_go` application.
#
# Bounds are U32 comparisons (`U32.is_lt(n, 2147483648)`), never Nat literals
# of 2^31; the only Nat fact about the counter is `k == U32.to_nat(i)`, which
# is carried through `FT.u32_inc_to_nat`.
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_u32.bend as FU
import ./fast_arith.bend as FA
import ./fast_tbl.bend as FT
import ./fast_view.bend as EV
import ../src/fast/ttw.bend as W
import ../src/fast/arith.bend as A

# Cell `i` of `a` (only used inside specifications).
def TW.rd(a: Array<U32>, +i: U32) -> U32:
  Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a, i))

# ---------------------------------------------------------------------------
# The specification on the array view
# ---------------------------------------------------------------------------

# The first `k` cells at `from` and at `to` agree, cell by cell. A Bool-valued
# specification, so it can be used any number of times.
def TW.pe(+t: EV.EV.Tr, +from: U32, +to: U32, k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++j:
      Bool.and(TW.pe(t, from, to, j),
        U32.is_eq(EV.EV.vget(t, U32.add(from, U32.from_nat(j))),
                  EV.EV.vget(t, U32.add(to, U32.from_nat(j)))))

# A true prefix gives every shorter prefix.
# `a < b` from `a + 1 <= b`.
def TW.lt_of_succ_le(+a: Nat, +b: Nat,
    +h: {Nat.is_le(1n+a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_lt(1n+ap, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      TW.lt_of_succ_le(ap, bp, h)

# `j < k + 1` and not `j < k` give `j == k`.
def TW.lt_succ_eq(+j: Nat, +k: Nat,
    +h1: {Nat.is_lt(j, 1n+k) == True{} : Bool},
    +h2: {Nat.is_lt(j, k) == False{} : Bool}) -> {j == k : Nat}:
  match j k:
    case 0n 0n:
      {==}
    case 0n 1n+kp:
      Empty.absurd({0n == 1n+kp : Nat}, Logic.Proof.false_ne_true(
        Equal.sym(Bool, True{}, False{}, h2)))
    case 1n+jp 0n:
      Empty.absurd({1n+jp == 0n : Nat}, Logic.Proof.false_ne_true(
        Equal.trans(Bool, False{}, Nat.is_lt(jp, 0n), True{},
          Equal.sym(Bool, Nat.is_lt(jp, 0n), False{}, FT.FT.nat_lt_zero_false(jp)),
          h1)))
    case 1n+jp 1n+kp:
      Equal.cong(Nat, Nat, x => 1n+x, jp, kp, TW.lt_succ_eq(jp, kp, h1, h2))

# The corollary: every compared cell agrees on its own.
def TW.pe_true_split(+t: EV.EV.Tr, +from: U32, +to: U32, +Np: Nat, +j: Nat,
    +b: Bool, +eb: {b == Nat.is_lt(j, Np) : Bool},
    +hp: {TW.pe(t, from, to, Np) == True{} : Bool},
    +hc: {U32.is_eq(EV.EV.vget(t, U32.add(from, U32.from_nat(Np))),
                    EV.EV.vget(t, U32.add(to, U32.from_nat(Np)))) == True{} : Bool},
    +hj: {Nat.is_lt(j, 1n+Np) == True{} : Bool},
    ih: {Nat.is_lt(j, Np) == True{} : Bool} ->
        {EV.EV.vget(t, U32.add(from, U32.from_nat(j)))
         == EV.EV.vget(t, U32.add(to, U32.from_nat(j))) : U32}) ->
  {EV.EV.vget(t, U32.add(from, U32.from_nat(j)))
   == EV.EV.vget(t, U32.add(to, U32.from_nat(j))) : U32}:
  match b:
    case True{}:
      ih(Equal.sym(Bool, True{}, Nat.is_lt(j, Np), eb))
    case False{}:
      +ej : {j == Np : Nat} =
        TW.lt_succ_eq(j, Np, hj, Equal.sym(Bool, False{}, Nat.is_lt(j, Np), eb))
      +evv : {EV.EV.vget(t, U32.add(from, U32.from_nat(Np)))
              == EV.EV.vget(t, U32.add(to, U32.from_nat(Np))) : U32} =
        Arr.Arr.u32_is_eq_true(
          EV.EV.vget(t, U32.add(from, U32.from_nat(Np))),
          EV.EV.vget(t, U32.add(to, U32.from_nat(Np))), hc)
      %Equal.sym(Nat, j, Np, ej) :
        {EV.EV.vget(t, U32.add(from, U32.from_nat(_)))
         == EV.EV.vget(t, U32.add(to, U32.from_nat(_))) : U32}
      evv

def TW.pe_true(+t: EV.EV.Tr, +from: U32, +to: U32, +N: Nat, +j: Nat,
    +p: {TW.pe(t, from, to, N) == True{} : Bool},
    +hj: {Nat.is_lt(j, N) == True{} : Bool}) ->
  {EV.EV.vget(t, U32.add(from, U32.from_nat(j)))
   == EV.EV.vget(t, U32.add(to, U32.from_nat(j))) : U32}:
  match N:
    case 0n:
      Empty.absurd(
        {EV.EV.vget(t, U32.add(from, U32.from_nat(j)))
         == EV.EV.vget(t, U32.add(to, U32.from_nat(j))) : U32},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Nat.is_lt(j, 0n),
          True{}, Equal.sym(Bool, Nat.is_lt(j, 0n), False{},
            FT.FT.nat_lt_zero_false(j)), hj)))
    case 1n++Np:
      +hp : {TW.pe(t, from, to, Np) == True{} : Bool} =
        Logic.Proof.and_true_l(
          TW.pe(t, from, to, Np),
          U32.is_eq(EV.EV.vget(t, U32.add(from, U32.from_nat(Np))),
                    EV.EV.vget(t, U32.add(to, U32.from_nat(Np)))), p)
      +hc : {U32.is_eq(EV.EV.vget(t, U32.add(from, U32.from_nat(Np))),
                       EV.EV.vget(t, U32.add(to, U32.from_nat(Np)))) == True{} : Bool} =
        Logic.Proof.and_true_r(
          TW.pe(t, from, to, Np),
          U32.is_eq(EV.EV.vget(t, U32.add(from, U32.from_nat(Np))),
                    EV.EV.vget(t, U32.add(to, U32.from_nat(Np)))), p)
      TW.pe_true_split(t, from, to, Np, j, Nat.is_lt(j, Np), {==}, hp, hc, hj,
        hlt => TW.pe_true(t, from, to, Np, j,
          Logic.Proof.and_true_l(
            TW.pe(t, from, to, Np),
            U32.is_eq(EV.EV.vget(t, U32.add(from, U32.from_nat(Np))),
                      EV.EV.vget(t, U32.add(to, U32.from_nat(Np)))), p),
          hlt))

# A true prefix gives every shorter prefix.
def TW.pe_mono(+t: EV.EV.Tr, +from: U32, +to: U32, +N: Nat, +k: Nat,
    +hle: {Nat.is_le(N, k) == True{} : Bool},
    +p: {TW.pe(t, from, to, k) == True{} : Bool}) ->
  {TW.pe(t, from, to, N) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n++Np:
      +hle_p : {Nat.is_le(Np, k) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Np, 1n+Np, k,
          NatProof.Nat.is_le_of_lt(Np, 1n+Np, NatProof.Nat.is_lt_succ_self(Np)),
          hle)
      +hp : {TW.pe(t, from, to, Np) == True{} : Bool} =
        TW.pe_mono(t, from, to, Np, k, hle_p, p)
      +vn_from : U32 = EV.EV.vget(t, U32.add(from, U32.from_nat(Np)))
      +vn_to : U32 = EV.EV.vget(t, U32.add(to, U32.from_nat(Np)))
      +evv : {vn_from == vn_to : U32} =
        TW.pe_true(t, from, to, k, Np, p, TW.lt_of_succ_le(Np, k, hle))
      +hcell : {U32.is_eq(vn_from, vn_to) == True{} : Bool} =
        Equal.trans(Bool, U32.is_eq(vn_from, vn_to), U32.is_eq(vn_to, vn_to), True{},
          Equal.cong(U32, Bool, x => U32.is_eq(x, vn_to), vn_from, vn_to, evv),
          Arr.Arr.u32_is_eq_refl(vn_to))
      Logic.Proof.and_intro(TW.pe(t, from, to, Np), U32.is_eq(vn_from, vn_to),
        hp, hcell)


# ---------------------------------------------------------------------------
# A statement guarded by a 0/1 value
# ---------------------------------------------------------------------------

# `Sound(x, P)` is the claim "if x is 1 then P", with the two cases as
# constructors so that the flag never has to be normalised.
type TW.Sound<-x: U32, P: Data> is Data:
  STrue{e: {x == 1 : U32}, p: P}
  SFalse{e: {U32.is_eq(x, 1) == False{} : Bool}}

# `ok` is 0, or `ok` is 1 and `P` holds.
type TW.OkSp<-ok: U32, P: Data> is Data:
  OkZ{e: {ok == 0 : U32}}
  OkO{e: {ok == 1 : U32}, p: P}

def TW.sound_zero(-x: U32, P: Data, +e: {x == 0 : U32}) -> TW.Sound<x, P>:
  +ef : {U32.is_eq(x, 1) == U32.is_eq(0, 1) : Bool} =
    Equal.cong(U32, Bool, y => U32.is_eq(y, 1), x, 0, e)
  SFalse{Equal.trans(Bool, U32.is_eq(x, 1), U32.is_eq(0, 1), False{}, ef, {==})}

def TW.sound_ok(-x: U32, -ok: U32, P: Data, +ex: {x == ok : U32},
    sp: TW.OkSp<ok, P>) -> TW.Sound<x, P>:
  match sp:
    case OkZ{e}:
      TW.sound_zero(x, P, Equal.trans(U32, x, ok, 0, ex, e))
    case OkO{e, p}:
      STrue{Equal.trans(U32, x, ok, 1, ex, e), p}

def TW.sound_apply(-x: U32, P: Data, s: TW.Sound<x, P>, +e: {x == 1 : U32}) -> P:
  match s:
    case STrue{et, p}:
      p
    case SFalse{ef}:
      +et : {U32.is_eq(x, 1) == True{} : Bool} =
        Equal.trans(Bool, U32.is_eq(x, 1), U32.is_eq(1, 1), True{},
          Equal.cong(U32, Bool, y => U32.is_eq(y, 1), x, 1, e),
          Arr.Arr.u32_is_eq_refl(1))
      Empty.absurd(P, Logic.Proof.false_ne_true(
        Equal.trans(Bool, False{}, U32.is_eq(x, 1), True{},
          Equal.sym(Bool, U32.is_eq(x, 1), False{}, ef), et)))

# ---------------------------------------------------------------------------
# The goal of the loop, packed so the checker does not unfold `W.wcm_go`
# ---------------------------------------------------------------------------

# The loop's contract: the `Sound` statement about the flag the code returns.
# The phase and fuel are indices of a Data type, so two goals are compared
# without normalising the recursive `W.wcm_go` application.
type TW.Goal<-r: Array<U32> & U32, +fuel: Nat, +ph: U32, +i: U32,
    +from: U32, +to: U32, +n: U32, +ok: U32, +v0: U32, +c: U32, +gg: U32,
    +fl: U32, P: Data> is Data:
  MkG{s: TW.Sound<TW.rd(W.wcm_go(fuel, ph, i, from, to, n, ok, v0, c, gg, r),
                       fl), P>}

def TW.goal_mk(-r: Array<U32> & U32, +fuel: Nat, +ph: U32, +i: U32,
    +from: U32, +to: U32, +n: U32, +ok: U32, +v0: U32, +c: U32, +gg: U32,
    +fl: U32, P: Data,
    s: TW.Sound<TW.rd(W.wcm_go(fuel, ph, i, from, to, n, ok, v0, c, gg, r),
                      fl), P>) ->
  TW.Goal<r, fuel, ph, i, from, to, n, ok, v0, c, gg, fl, P>:
  MkG{s}

def TW.goal_un(-r: Array<U32> & U32, +fuel: Nat, +ph: U32, +i: U32,
    +from: U32, +to: U32, +n: U32, +ok: U32, +v0: U32, +c: U32, +gg: U32,
    +fl: U32, P: Data,
    g: TW.Goal<r, fuel, ph, i, from, to, n, ok, v0, c, gg, fl, P>) ->
  TW.Sound<TW.rd(W.wcm_go(fuel, ph, i, from, to, n, ok, v0, c, gg, r),
                 fl), P>:
  match g:
    case MkG{s}:
      s

# Rewrite the phase of a goal.
def TW.goal_ph(-r: Array<U32> & U32, +fuel: Nat, +ph1: U32, +ph2: U32,
    +i: U32, +from: U32, +to: U32, +n: U32, +ok: U32, +v0: U32, +c: U32,
    +gg: U32, +fl: U32, P: Data, +e: {ph1 == ph2 : U32},
    g: TW.Goal<r, fuel, ph1, i, from, to, n, ok, v0, c, gg, fl, P>) ->
  TW.Goal<r, fuel, ph2, i, from, to, n, ok, v0, c, gg, fl, P>:
  %e : TW.Goal<r, fuel, _, i, from, to, n, ok, v0, c, gg, fl, P>
  g

# ---------------------------------------------------------------------------
# The loop statement
# ---------------------------------------------------------------------------
#
# The loop returns a `Sound` statement about the flag cell of the array it
# returns, and every recursive step is stated in the same shape, so the
# checker never has to normalise the whole recursive `W.wcm_go` term.

# ---------------------------------------------------------------------------
# Small arithmetic lemmas for the loop counter
# ---------------------------------------------------------------------------

def TW.mul_zero_l(+x: U32) -> {U32.mul(0, x) == 0 : U32}:
  match x:
    case U32{+w}:
      {==}

def TW.mul_one_l(+x: U32) -> {U32.mul(1, x) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, y => U32{y},
        Word.mul(32n, Arr.Arr.u32_word(1), w), w, FA.FA.mul_one(w))

# `a < b` on Nats gives `a + 1 <= b`.
def TW.succ_le_of_lt(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_le(1n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      NatProof.Nat.is_le_zero_l(bp)
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(1n+(1n+ap), 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      TW.succ_le_of_lt(ap, bp, h)

# `a >= b` is `b <= a`.
def TW.ge_le(+a: Nat, +b: Nat) -> {Nat.is_ge(a, b) == Nat.is_le(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      TW.ge_le(ap, bp)

# Not `a >= b` gives `a < b`.
def TW.not_ge_lt_nat(+a: Nat, +b: Nat,
    +h: {Nat.is_ge(a, b) == False{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        Logic.Proof.true_ne_false(h))
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_lt(1n+ap, 0n) == True{} : Bool},
        Logic.Proof.true_ne_false(h))
    case 1n+ap 1n+bp:
      TW.not_ge_lt_nat(ap, bp, h)

def TW.u32_not_ge_lt(+a: U32, +b: U32,
    +h: {U32.is_ge(a, b) == False{} : Bool}) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(a, b),
    Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), True{},
    FU.FU.u32_is_lt_nat(a, b),
    TW.not_ge_lt_nat(U32.to_nat(a), U32.to_nat(b),
      Equal.trans(Bool, Nat.is_ge(U32.to_nat(a), U32.to_nat(b)), U32.is_ge(a, b),
        False{}, Equal.sym(Bool, U32.is_ge(a, b),
          Nat.is_ge(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_ge_nat(a, b)), h)))

# `<` on U32 is transitive.
def TW.u32_lt_trans(+a: U32, +b: U32, +c: U32,
    +hab: {U32.is_lt(a, b) == True{} : Bool},
    +hbc: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  +h1 : {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b),
      True{}, Equal.sym(Bool, U32.is_lt(a, b),
        Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_lt_nat(a, b)), hab)
  +h2 : {Nat.is_lt(U32.to_nat(b), U32.to_nat(c)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), U32.to_nat(c)), U32.is_lt(b, c),
      True{}, Equal.sym(Bool, U32.is_lt(b, c),
        Nat.is_lt(U32.to_nat(b), U32.to_nat(c)), FU.FU.u32_is_lt_nat(b, c)), hbc)
  Equal.trans(Bool, U32.is_lt(a, c),
    Nat.is_lt(U32.to_nat(a), U32.to_nat(c)), True{},
    FU.FU.u32_is_lt_nat(a, c),
    NatProof.Nat.is_lt_le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), h1,
      NatProof.Nat.is_le_of_lt(U32.to_nat(b), U32.to_nat(c), h2)))

# All 32 bits zero: the trivial `u32_zero_from 32`.
def TW.wzf_full(+m: Nat, +w: Word(m)) ->
  {Arr.Arr.word_zero_from(m, m, w) == True{} : Bool}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n++mp WCon{+b, +t}:
      TW.wzf_full(mp, t)

def TW.zf_full(+u: U32) -> {Arr.Arr.u32_zero_from(32n, u) == True{} : Bool}:
  match u:
    case U32{+w}:
      TW.wzf_full(32n, w)

# A U32 below 2^31 has bits 31 and above zero.
def TW.zf_of_lt(+u: U32,
    +h: {U32.is_lt(u, 2147483648) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(31n, u) == True{} : Bool}:
  +hp : {Arr.Arr.pow2_u32(31n) == 2147483648 : U32} = {==}
  +hlt : {U32.is_lt(u, Arr.Arr.pow2_u32(31n)) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(u, Arr.Arr.pow2_u32(31n)), U32.is_lt(u, 2147483648),
      True{}, Equal.cong(U32, Bool, x => U32.is_lt(u, x),
        Arr.Arr.pow2_u32(31n), 2147483648, hp), h)
  Arr.Arr.u32_zero_from_lt(31n, u, TW.zf_full(u), {==}, hlt)

# ---------------------------------------------------------------------------
# One compared cell
# ---------------------------------------------------------------------------

# One more compared cell: `ok * (v0 == v)`.
def TW.oksp_step_b(+t: EV.EV.Tr, +from: U32, +to: U32, +k: Nat, +ok: U32,
    +v0: U32, +v: U32, +b: Bool, +eb: {b == U32.is_eq(v0, v) : Bool},
    +ev0: {v0 == EV.EV.vget(t, U32.add(from, U32.from_nat(k))) : U32},
    +ev: {v == EV.EV.vget(t, U32.add(to, U32.from_nat(k))) : U32},
    +em: {U32.mul(ok, A.eq01(v0, v)) == A.eq01(v0, v) : U32},
    +eq: {A.eq01(v0, v) == FA.FA.b01(U32.is_eq(v0, v)) : U32},
    +hp0: {TW.pe(t, from, to, k) == True{} : Bool}) ->
  TW.OkSp<U32.mul(ok, A.eq01(v0, v)),
    {TW.pe(t, from, to, 1n+k) == True{} : Bool}>:
  match b:
    case True{}:
      +eT : {U32.is_eq(v0, v) == True{} : Bool} =
        Equal.sym(Bool, True{}, U32.is_eq(v0, v), eb)
      +e1 : {U32.mul(ok, A.eq01(v0, v)) == 1 : U32} =
        Equal.trans(U32, U32.mul(ok, A.eq01(v0, v)), A.eq01(v0, v), 1, em,
          Equal.trans(U32, A.eq01(v0, v), FA.FA.b01(U32.is_eq(v0, v)), 1, eq,
            Equal.cong(Bool, U32, x => FA.FA.b01(x), U32.is_eq(v0, v), True{}, eT)))
      +evv : {v0 == v : U32} = Arr.Arr.u32_is_eq_true(v0, v, eT)
      +vf : U32 = EV.EV.vget(t, U32.add(from, U32.from_nat(k)))
      +vt : U32 = EV.EV.vget(t, U32.add(to, U32.from_nat(k)))
      +evfvt : {vf == vt : U32} =
        Equal.trans(U32, vf, v0, vt, Equal.sym(U32, v0, vf, ev0),
          Equal.trans(U32, v0, v, vt, evv, ev))
      +hcell : {U32.is_eq(vf, vt) == True{} : Bool} =
        Equal.trans(Bool, U32.is_eq(vf, vt), U32.is_eq(vt, vt), True{},
          Equal.cong(U32, Bool, x => U32.is_eq(x, vt), vf, vt, evfvt),
          Arr.Arr.u32_is_eq_refl(vt))
      OkO{e1, Logic.Proof.and_intro(TW.pe(t, from, to, k), U32.is_eq(vf, vt),
        hp0, hcell)}
    case False{}:
      +eF : {U32.is_eq(v0, v) == False{} : Bool} =
        Equal.sym(Bool, False{}, U32.is_eq(v0, v), eb)
      OkZ{Equal.trans(U32, U32.mul(ok, A.eq01(v0, v)), A.eq01(v0, v), 0, em,
        Equal.trans(U32, A.eq01(v0, v), FA.FA.b01(U32.is_eq(v0, v)), 0, eq,
          Equal.cong(Bool, U32, x => FA.FA.b01(x), U32.is_eq(v0, v), False{}, eF)))}

def TW.oksp_step(+t: EV.EV.Tr, +from: U32, +to: U32, +k: Nat, +ok: U32,
    +v0: U32, +v: U32,
    +ev0: {v0 == EV.EV.vget(t, U32.add(from, U32.from_nat(k))) : U32},
    +ev: {v == EV.EV.vget(t, U32.add(to, U32.from_nat(k))) : U32},
    sp: TW.OkSp<ok, {TW.pe(t, from, to, k) == True{} : Bool}>) ->
  TW.OkSp<U32.mul(ok, A.eq01(v0, v)),
    {TW.pe(t, from, to, 1n+k) == True{} : Bool}>:
  match sp:
    case OkZ{e}:
      OkZ{Equal.trans(U32, U32.mul(ok, A.eq01(v0, v)),
        U32.mul(0, A.eq01(v0, v)), 0,
        Equal.cong(U32, U32, x => U32.mul(x, A.eq01(v0, v)), ok, 0, e),
        TW.mul_zero_l(A.eq01(v0, v)))}
    case OkO{e, p}:
      TW.oksp_step_b(t, from, to, k, ok, v0, v, U32.is_eq(v0, v), {==},
        ev0, ev,
        Equal.trans(U32, U32.mul(ok, A.eq01(v0, v)),
          U32.mul(1, A.eq01(v0, v)), A.eq01(v0, v),
          Equal.cong(U32, U32, x => U32.mul(x, A.eq01(v0, v)), ok, 1, e),
          TW.mul_one_l(A.eq01(v0, v))),
        FA.FA.eq01_eq(v0, v), p)

# ---------------------------------------------------------------------------
# ---------------------------------------------------------------------------
# Reformulating the flag under an equality
# ---------------------------------------------------------------------------

def TW.sound_pull(-x1: U32, -x2: U32, P: Data, +e: {x1 == x2 : U32},
    s: TW.Sound<x1, P>) -> TW.Sound<x2, P>:
  %e : TW.Sound<_, P>
  s

# The running `ok` invariant, moved to the final target length.
def TW.oksp_mono(+t: EV.EV.Tr, +from: U32, +to: U32, +N: Nat, +k: Nat,
    +ok: U32, +hle: {Nat.is_le(N, k) == True{} : Bool},
    sp: TW.OkSp<ok, {TW.pe(t, from, to, k) == True{} : Bool}>) ->
  TW.OkSp<ok, {TW.pe(t, from, to, N) == True{} : Bool}>:
  match sp:
    case OkZ{e}:
      OkZ{e}
    case OkO{e, p}:
      OkO{e, TW.pe_mono(t, from, to, N, k, hle, p)}

# ---------------------------------------------------------------------------
# Reads and writes in terms of the view
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# Phase invariants of `W.wcm_go`
# If `a < b` and `b < 2^31`, then `a + 1 < 2^31`.
def TW.inc_lt31(+a: U32, +b: U32,
    +hN: {U32.is_lt(b, 2147483648) == True{} : Bool},
    +hzi: {Arr.Arr.u32_zero_from(31n, a) == True{} : Bool},
    +hab: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_lt(U32.inc(a), 2147483648) == True{} : Bool}:
  +h1 : {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b),
      True{}, Equal.sym(Bool, U32.is_lt(a, b),
        Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_lt_nat(a, b)), hab)
  +h2 : {Nat.is_le(1n+U32.to_nat(a), U32.to_nat(b)) == True{} : Bool} =
    TW.succ_le_of_lt(U32.to_nat(a), U32.to_nat(b), h1)
  +h3 : {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat} =
    FT.FT.u32_inc_to_nat(31n, a, {==}, hzi)
  +h4 : {Nat.is_le(U32.to_nat(U32.inc(a)), U32.to_nat(b)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(U32.to_nat(U32.inc(a)), U32.to_nat(b)),
      Nat.is_le(1n+U32.to_nat(a), U32.to_nat(b)), True{},
      Equal.cong(Nat, Bool, x => Nat.is_le(x, U32.to_nat(b)),
        U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), h3), h2)
  +h5 : {Nat.is_lt(U32.to_nat(b), U32.to_nat(2147483648)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), U32.to_nat(2147483648)),
      U32.is_lt(b, 2147483648), True{},
      Equal.sym(Bool, U32.is_lt(b, 2147483648),
        Nat.is_lt(U32.to_nat(b), U32.to_nat(2147483648)),
        FU.FU.u32_is_lt_nat(b, 2147483648)), hN)
  Equal.trans(Bool, U32.is_lt(U32.inc(a), 2147483648),
    Nat.is_lt(U32.to_nat(U32.inc(a)), U32.to_nat(2147483648)), True{},
    FU.FU.u32_is_lt_nat(U32.inc(a), 2147483648),
    NatProof.Nat.is_le_lt_trans(U32.to_nat(U32.inc(a)), U32.to_nat(b),
      U32.to_nat(2147483648), h4, h5))

# ---------------------------------------------------------------------------
#
# ph 0: `v` is cell `from + i`; ph 1: `v0` is that cell and `v` is cell
# `to + i`; ph 2: all `k` compared cells agree, and `k` already covers `n`;
# any other phase: the goal itself (that phase returns immediately).
def TW.cinv(ph: U32, -r: Array<U32> & U32, +fuel: Nat, +i: U32,
    +from: U32, +to: U32, +n: U32, +ok: U32, +v0: U32, +c: U32, +gg: U32,
    +fl: U32, +k: Nat, +m: EV.EV.Tr, P: Data) -> Data:
  match ph:
    case 0:
      Arr.Arr.DPair<TW.OkSp<ok, {TW.pe(m, from, to, k) == True{} : Bool}>,
        Arr.Arr.DPair<{Arr.Arr.snd(Array<U32>, U32, r) == EV.EV.vget(m, U32.add(from, i)) : U32},
          Arr.Arr.DPair<{EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == m : EV.EV.Tr},
            Arr.Arr.DPair<{Arr.Arr.u32_zero_from(31n, i) == True{} : Bool},
              Arr.Arr.DPair<{U32.is_lt(U32.inc(i), 2147483648) == True{} : Bool},
                Arr.Arr.DPair<{i == U32.from_nat(k) : U32},
                  {k == U32.to_nat(i) : Nat}>>>>>>
    case 1:
      Arr.Arr.DPair<TW.OkSp<ok, {TW.pe(m, from, to, k) == True{} : Bool}>,
        Arr.Arr.DPair<{v0 == EV.EV.vget(m, U32.add(from, i)) : U32},
          Arr.Arr.DPair<{Arr.Arr.snd(Array<U32>, U32, r) == EV.EV.vget(m, U32.add(to, i)) : U32},
            Arr.Arr.DPair<{EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == m : EV.EV.Tr},
              Arr.Arr.DPair<{Arr.Arr.u32_zero_from(31n, i) == True{} : Bool},
                Arr.Arr.DPair<{U32.is_lt(U32.inc(i), 2147483648) == True{} : Bool},
                  Arr.Arr.DPair<{i == U32.from_nat(k) : U32},
                    {k == U32.to_nat(i) : Nat}>>>>>>>
    case 2:
      Arr.Arr.DPair<TW.OkSp<ok, {TW.pe(m, from, to, k) == True{} : Bool}>,
        Arr.Arr.DPair<{Nat.is_le(U32.to_nat(n), k) == True{} : Bool},
          {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == m : EV.EV.Tr}>>
    case _:
      TW.Sound<TW.rd(W.wcm_go(fuel, ph, i, from, to, n, ok, v0, c, gg, r),
        fl), P>

# Move two read facts from the pre-read view to another view, in one rewrite.
def TW.read_pull(-a: Array<U32>, -a3: Array<U32>, +m: EV.EV.Tr, +w: U32, +i: U32,
    +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    d: Arr.Arr.DPair<{EV.EV.view(a3) == EV.EV.view(a) : EV.EV.Tr},
                      {w == EV.EV.vget(EV.EV.view(a), i) : U32}>) ->
  Arr.Arr.DPair<{EV.EV.view(a3) == m : EV.EV.Tr},
                {w == EV.EV.vget(m, i) : U32}>:
  %evm : Arr.Arr.DPair<{EV.EV.view(a3) == _ : EV.EV.Tr},
                       {w == EV.EV.vget(_, i) : U32}>
  d

# Read cell `i`, hand the continuation the real read and its meaning.
def TW.read_go(-R: (Array<U32> & U32) -> Data, -a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @a3: Array<U32> -> @w: U32 ->
       {(a3, w) == Array.get(U32, a, i) : Array<U32> & U32} ->
       Arr.Arr.DPair<{EV.EV.view(a3) == m : EV.EV.Tr},
                     {w == EV.EV.vget(m, i) : U32}> ->
       R((a3, w)),
    r: Array<U32> & U32, +e0: {r == Array.get(U32, a, i) : Array<U32> & U32},
    +e1: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == EV.EV.view(a) : EV.EV.Tr},
    +e2: {Arr.Arr.snd(Array<U32>, U32, r) == EV.EV.vget(EV.EV.view(a), i) : U32}) ->
  R(Array.get(U32, a, i)):
  (a3, +w) = r
  +d0 : Arr.Arr.DPair<{EV.EV.view(a3) == EV.EV.view(a) : EV.EV.Tr},
                      {w == EV.EV.vget(EV.EV.view(a), i) : U32}> =
    Arr.DPair{e1, e2}
  +d2 : Arr.Arr.DPair<{EV.EV.view(a3) == m : EV.EV.Tr},
                      {w == EV.EV.vget(m, i) : U32}> =
    TW.read_pull(a, a3, m, w, i, evm, d0)
  +kr : R((a3, w)) = k(a3, w, e0, d2)
  %e0 : R(_)
  kr

def TW.read_use3(-R: (Array<U32> & U32) -> Data, -a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @a3: Array<U32> -> @w: U32 ->
       {(a3, w) == Array.get(U32, a, i) : Array<U32> & U32} ->
       Arr.Arr.DPair<{EV.EV.view(a3) == m : EV.EV.Tr},
                     {w == EV.EV.vget(m, i) : U32}> ->
       R((a3, w)),
    s: Sigma<&1, &1, Array<U32> & U32, r => EV.EV.GetOk(a, i, r)>) ->
  R(Array.get(U32, a, i)):
  (r, facts) = s
  (e0, f12) = facts
  (e1, e2) = f12
  TW.read_go(R, a, i, m, evm, k, r, e0, e1, e2)

def TW.read_use(-R: (Array<U32> & U32) -> Data, a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @a3: Array<U32> -> @w: U32 ->
       {(a3, w) == Array.get(U32, a, i) : Array<U32> & U32} ->
       Arr.Arr.DPair<{EV.EV.view(a3) == m : EV.EV.Tr},
                     {w == EV.EV.vget(m, i) : U32}> ->
       R((a3, w))) ->
  R(Array.get(U32, a, i)):
  TW.read_use3(R, a, i, m, evm, k, EV.EV.get_ok(a, i))

# Write cell `i`, hand the continuation the real write and its meaning.
def TW.set_go(-R: Array<U32> -> Data, -a: Array<U32>, +i: U32, +v: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> {b == Array.set(U32, a, i, v) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} -> R(b),
    b: Array<U32>, +e0: {b == Array.set(U32, a, i, v) : Array<U32>},
    +e1: {EV.EV.view(b) == EV.EV.vset(EV.EV.view(a), i, v) : EV.EV.Tr}) ->
  R(Array.set(U32, a, i, v)):
  +e1m : {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(b), EV.EV.vset(EV.EV.view(a), i, v),
      EV.EV.vset(m, i, v), e1,
      Equal.cong(EV.EV.Tr, EV.EV.Tr, x => EV.EV.vset(x, i, v), EV.EV.view(a), m, evm))
  +kr : R(b) = k(b, e0, e1m)
  %e0 : R(_)
  kr

def TW.set_use3(-R: Array<U32> -> Data, -a: Array<U32>, +i: U32, +v: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> {b == Array.set(U32, a, i, v) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} -> R(b),
    s: Sigma<&1, &1, Array<U32>, b => EV.EV.SetOk(a, i, v, b)>) ->
  R(Array.set(U32, a, i, v)):
  (b, facts) = s
  (e0, e1) = facts
  TW.set_go(R, a, i, v, m, evm, k, b, e0, e1)

def TW.set_use(-R: Array<U32> -> Data, a: Array<U32>, +i: U32, +v: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> {b == Array.set(U32, a, i, v) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} -> R(b)) ->
  R(Array.set(U32, a, i, v)):
  TW.set_use3(R, a, i, v, m, evm, k, EV.EV.set_ok(a, i, v))

def TW.p1_use(+fuel: Nat, +i2: U32, +from: U32, +to: U32, +n: U32,
    +ok: U32, +v0: U32, +c: U32, +gg: U32, +fl: U32, +k2: Nat, +m: EV.EV.Tr,
    P: Data,
    b: Bool, +eb: {b == U32.is_ge(i2, n) : Bool},
    +hN: {U32.is_lt(n, 2147483648) == True{} : Bool},
    +hib: {U32.is_lt(i2, 2147483648) == True{} : Bool},
    +ek2: {k2 == U32.to_nat(i2) : Nat},
    +ei2: {i2 == U32.from_nat(k2) : U32},
    sp: TW.OkSp<ok, {TW.pe(m, from, to, k2) == True{} : Bool}>,
    r3: Array<U32> & U32,
    +evm3: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r3)) == m : EV.EV.Tr},
    +evw0: {Arr.Arr.snd(Array<U32>, U32, r3)
            == EV.EV.vget(m, A.sel(A.ge01(i2, n), 0, U32.add(from, i2))) : U32},
    k: @ph: U32 -> {A.sel(A.ge01(i2, n), 2, 0) == ph : U32} ->
       TW.cinv(ph, r3, fuel, i2, from, to, n, ok, v0, c, gg, fl, k2, m, P) ->
       TW.Sound<TW.rd(W.wcm_go(fuel, A.sel(A.ge01(i2, n), 2, 0), i2, from, to, n, ok, v0, c, gg, r3),
                      fl), P>) ->
  TW.Sound<TW.rd(W.wcm_go(fuel, A.sel(A.ge01(i2, n), 2, 0), i2, from, to, n, ok, v0, c, gg, r3), fl),
            P>:
  match b:
    case True{}:
      +hge : {U32.is_ge(i2, n) == True{} : Bool} =
        Equal.sym(Bool, True{}, U32.is_ge(i2, n), eb)
      +le2 : {Nat.is_le(U32.to_nat(n), k2) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(U32.to_nat(n), k2),
          Nat.is_ge(k2, U32.to_nat(n)), True{},
          Equal.sym(Bool, Nat.is_ge(k2, U32.to_nat(n)),
            Nat.is_le(U32.to_nat(n), k2), TW.ge_le(k2, U32.to_nat(n))),
          Equal.trans(Bool, Nat.is_ge(k2, U32.to_nat(n)),
            Nat.is_ge(U32.to_nat(i2), U32.to_nat(n)), True{},
            Equal.cong(Nat, Bool, x => Nat.is_ge(x, U32.to_nat(n)),
              k2, U32.to_nat(i2), ek2),
            Equal.trans(Bool, Nat.is_ge(U32.to_nat(i2), U32.to_nat(n)),
              U32.is_ge(i2, n), True{},
              Equal.sym(Bool, U32.is_ge(i2, n),
                Nat.is_ge(U32.to_nat(i2), U32.to_nat(n)),
                FU.FU.u32_is_ge_nat(i2, n)), hge)))
      +ed : {A.ge01(i2, n) == 1 : U32} =
        Equal.trans(U32, A.ge01(i2, n), FA.FA.b01(U32.is_ge(i2, n)), 1,
          FA.FA.ge01_eq(i2, n, hib, hN),
          Equal.cong(Bool, U32, x => FA.FA.b01(x), U32.is_ge(i2, n), True{}, hge))
      +eph : {A.sel(A.ge01(i2, n), 2, 0) == 2 : U32} =
        Equal.trans(U32, A.sel(A.ge01(i2, n), 2, 0), A.sel(1, 2, 0), 2,
          Equal.cong(U32, U32, x => A.sel(x, 2, 0), A.ge01(i2, n), 1, ed),
          FA.FA.sel_true(2, 0))
      k(2, eph, Arr.DPair{sp, Arr.DPair{le2, evm3}})
    case False{}:
      +hge : {U32.is_ge(i2, n) == False{} : Bool} =
        Equal.sym(Bool, False{}, U32.is_ge(i2, n), eb)
      +hlt : {U32.is_lt(i2, n) == True{} : Bool} = TW.u32_not_ge_lt(i2, n, hge)
      +hlt31 : {U32.is_lt(i2, 2147483648) == True{} : Bool} =
        TW.u32_lt_trans(i2, n, 2147483648, hlt, hN)
      +hzi2 : {Arr.Arr.u32_zero_from(31n, i2) == True{} : Bool} =
        TW.zf_of_lt(i2, hlt31)
      +hib2 : {U32.is_lt(U32.inc(i2), 2147483648) == True{} : Bool} =
        TW.inc_lt31(i2, n, hN, hzi2, hlt)
      +ed : {A.ge01(i2, n) == 0 : U32} =
        Equal.trans(U32, A.ge01(i2, n), FA.FA.b01(U32.is_ge(i2, n)), 0,
          FA.FA.ge01_eq(i2, n, hib, hN),
          Equal.cong(Bool, U32, x => FA.FA.b01(x), U32.is_ge(i2, n), False{}, hge))
      +eph : {A.sel(A.ge01(i2, n), 2, 0) == 0 : U32} =
        Equal.trans(U32, A.sel(A.ge01(i2, n), 2, 0), A.sel(0, 2, 0), 0,
          Equal.cong(U32, U32, x => A.sel(x, 2, 0), A.ge01(i2, n), 0, ed),
          FA.FA.sel_false(2, 0))
      +eidx : {A.sel(A.ge01(i2, n), 0, U32.add(from, i2))
               == U32.add(from, i2) : U32} =
        Equal.trans(U32, A.sel(A.ge01(i2, n), 0, U32.add(from, i2)),
          A.sel(0, 0, U32.add(from, i2)), U32.add(from, i2),
          Equal.cong(U32, U32, x => A.sel(x, 0, U32.add(from, i2)),
            A.ge01(i2, n), 0, ed),
          FA.FA.sel_false(0, U32.add(from, i2)))
      +ev3 : {Arr.Arr.snd(Array<U32>, U32, r3)
              == EV.EV.vget(m, U32.add(from, i2)) : U32} =
        Equal.trans(U32, Arr.Arr.snd(Array<U32>, U32, r3),
          EV.EV.vget(m, A.sel(A.ge01(i2, n), 0, U32.add(from, i2))),
          EV.EV.vget(m, U32.add(from, i2)), evw0,
          Equal.cong(U32, U32, x => EV.EV.vget(m, x),
            A.sel(A.ge01(i2, n), 0, U32.add(from, i2)),
            U32.add(from, i2), eidx))
      k(0, eph, Arr.DPair{sp, Arr.DPair{ev3,
        Arr.DPair{evm3, Arr.DPair{hzi2, Arr.DPair{hib2, Arr.DPair{ei2, ek2}}}}}})

# ---------------------------------------------------------------------------
# Two helpers for the loop's first and last step
# ---------------------------------------------------------------------------

# `a + 0 == a` on U32.
def TW.u32_add_zero_r(+a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.adc(32n, w, Word.zero(32n), False{}, False{}), w,
        FA.FA.add_zero_r(32n, w))

# Phase 3 returns its array without touching it.
def TW.wcm_go_stop(-a: Array<U32>, -v: U32, +fuel: Nat, +i: U32, +from: U32,
    +to: U32, +n: U32, +ok: U32, +v0: U32, +c: U32, +gg: U32) ->
  {W.wcm_go(fuel, 3, i, from, to, n, ok, v0, c, gg, (a, v)) == a : Array<U32>}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      {==}

# The Nat value of the counter length.
def TW.to_nat_of_eq(+n: U32, +N: Nat, +en: {n == U32.from_nat(N) : U32},
    +hN: {Nat.is_lt(N, FT.FT.pow2(31n)) == True{} : Bool}) ->
  {U32.to_nat(n) == N : Nat}:
  Equal.trans(Nat, U32.to_nat(n), U32.to_nat(U32.from_nat(N)), N,
    Equal.cong(U32, Nat, U32.to_nat, n, U32.from_nat(N), en),
    FT.FT.u32_to_nat_from_nat(31n, N, {==}, hN))

# Move the `ok` invariant to another prefix length.
def TW.oksp_len(+t: EV.EV.Tr, +from: U32, +to: U32, +k1: Nat, +k2: Nat,
    +ok: U32, +e: {k1 == k2 : Nat},
    sp: TW.OkSp<ok, {TW.pe(t, from, to, k1) == True{} : Bool}>) ->
  TW.OkSp<ok, {TW.pe(t, from, to, k2) == True{} : Bool}>:
  %e : TW.OkSp<ok, {TW.pe(t, from, to, _) == True{} : Bool}>
  sp

# A failed read of the flag proves the `Sound` statement: the flag reads 0.
def TW.stop_zero(a: Array<U32>, +fl: U32, +m: EV.EV.Tr,
    +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +hz0: {EV.EV.vget(m, fl) == 0 : U32}, P: Data) ->
  TW.Sound<TW.rd(a, fl), P>:
  TW.read_use(
    q => TW.Sound<Arr.Arr.snd(Array<U32>, U32, q), P>,
    a, fl, m, evm,
    a3 => +w => +e0 => d2 =>
      TW.sound_zero(w, P,
        Equal.trans(U32, w, EV.EV.vget(m, fl), 0,
          Arr.Arr.dpair_r(
            {EV.EV.view(a3) == m : EV.EV.Tr},
            {w == EV.EV.vget(m, fl) : U32}, d2),
          hz0)))

# Move a `Sound` statement to an equal phase.
def TW.sound_phase(+fuel: Nat, +ph1: U32, +ph2: U32, +i: U32, +from: U32,
    +to: U32, +n: U32, +ok: U32, +v0: U32, +c: U32, +gg: U32, +fl: U32,
    -r: Array<U32> & U32, P: Data, +e: {ph1 == ph2 : U32},
    s: TW.Sound<TW.rd(W.wcm_go(fuel, ph1, i, from, to, n, ok, v0, c, gg, r),
                      fl), P>) ->
  TW.Sound<TW.rd(W.wcm_go(fuel, ph2, i, from, to, n, ok, v0, c, gg, r), fl), P>:
  +ew : {W.wcm_go(fuel, ph1, i, from, to, n, ok, v0, c, gg, r)
         == W.wcm_go(fuel, ph2, i, from, to, n, ok, v0, c, gg, r)
         : Array<U32>} =
    Equal.cong(U32, Array<U32>,
      q => W.wcm_go(fuel, q, i, from, to, n, ok, v0, c, gg, r), ph1, ph2, e)
  +erd : {TW.rd(W.wcm_go(fuel, ph1, i, from, to, n, ok, v0, c, gg, r), fl)
          == TW.rd(W.wcm_go(fuel, ph2, i, from, to, n, ok, v0, c, gg, r), fl)
          : U32} =
    Equal.cong(Array<U32>, U32, x => TW.rd(x, fl),
      W.wcm_go(fuel, ph1, i, from, to, n, ok, v0, c, gg, r),
      W.wcm_go(fuel, ph2, i, from, to, n, ok, v0, c, gg, r), ew)
  TW.sound_pull(
    TW.rd(W.wcm_go(fuel, ph1, i, from, to, n, ok, v0, c, gg, r), fl),
    TW.rd(W.wcm_go(fuel, ph2, i, from, to, n, ok, v0, c, gg, r), fl), P, erd, s)

# ---------------------------------------------------------------------------
# The loop
# ---------------------------------------------------------------------------

