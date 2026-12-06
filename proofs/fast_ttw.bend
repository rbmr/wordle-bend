# Soundness of the cell comparison `W.wcmp` (`src/fast/ttw.bend`).
#
# `W.wcmp(a, from, to, n, c, gg)` clears the flag cell, then compares
# `a[from + j]` with `a[to + j]` for `j = 0 .. n-1` and writes 1 to the flag
# cell iff every pair agrees. `TW.wcmp_sound` shows: if the flag cell reads 1
# afterwards, then the cells agree, stated with `TW.pe`.
#
# The state machine is mirrored by induction on the fuel. All array reads and
# the one write go through the Data view of `proofs/fast_view.bend`: the
# invariant is stated on the view `m = EV.view(a0)` of the array after the
# flag is cleared, which can be used any number of times, while the live array
# is threaded exactly once per read like the code does. The loop's result
# property is packed in the `TW.Goal` type family, which keeps the recursive
# `W.wcm_go` term out of the checker's normalisation.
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

# The loop's result contract: the `Sound` statement about the flag the code
# returns. It is a dedicated Data type so that comparing two goals never asks
# the checker to normalise a recursive `W.wcm_go` application.
type TW.Goal<-a2: Array<U32>, +v: U32, +fuel: Nat, +ph: U32, +i: U32,
    +from: U32, +to: U32, +n: U32, +ok: U32, +v0: U32, +c: U32, +gg: U32,
    P: Data> is Data:
  MkG{s: TW.Sound<TW.rd(W.wcm_go(fuel, ph, i, from, to, n, ok, v0, c, gg, (a2, v)), W.wflagcell(c, gg)), P>}

def TW.goal_mk(-a2: Array<U32>, +v: U32, +fuel: Nat, +ph: U32, +i: U32,
    +from: U32, +to: U32, +n: U32, +ok: U32, +v0: U32, +c: U32, +gg: U32,
    P: Data,
    s: TW.Sound<TW.rd(W.wcm_go(fuel, ph, i, from, to, n, ok, v0, c, gg, (a2, v)), W.wflagcell(c, gg)), P>) ->
  TW.Goal<a2, v, fuel, ph, i, from, to, n, ok, v0, c, gg, P>:
  MkG{s}

def TW.goal_un(-a2: Array<U32>, +v: U32, +fuel: Nat, +ph: U32, +i: U32,
    +from: U32, +to: U32, +n: U32, +ok: U32, +v0: U32, +c: U32, +gg: U32,
    P: Data,
    g: TW.Goal<a2, v, fuel, ph, i, from, to, n, ok, v0, c, gg, P>) ->
  TW.Sound<TW.rd(W.wcm_go(fuel, ph, i, from, to, n, ok, v0, c, gg, (a2, v)), W.wflagcell(c, gg)), P>:
  match g:
    case MkG{s}:
      s

# Rewrite the phase of a goal.
def TW.goal_ph(-a2: Array<U32>, +v: U32, +fuel: Nat, +ph1: U32, +ph2: U32,
    +i: U32, +from: U32, +to: U32, +n: U32, +ok: U32, +v0: U32, +c: U32,
    +gg: U32, P: Data, +e: {ph1 == ph2 : U32},
    g: TW.Goal<a2, v, fuel, ph1, i, from, to, n, ok, v0, c, gg, P>) ->
  TW.Goal<a2, v, fuel, ph2, i, from, to, n, ok, v0, c, gg, P>:
  %e : TW.Goal<a2, v, fuel, _, i, from, to, n, ok, v0, c, gg, P>
  g

# Rewrite the carried array of a goal.
def TW.goal_a(-a1: Array<U32>, -a2: Array<U32>, +v: U32,
    +fuel: Nat, +ph: U32, +i: U32, +from: U32, +to: U32, +n: U32,
    +ok: U32, +v0: U32, +c: U32, +gg: U32, P: Data,
    +e: {a1 == a2 : Array<U32>},
    g: TW.Goal<a1, v, fuel, ph, i, from, to, n, ok, v0, c, gg, P>) ->
  TW.Goal<a2, v, fuel, ph, i, from, to, n, ok, v0, c, gg, P>:
  %e : TW.Goal<_, v, fuel, ph, i, from, to, n, ok, v0, c, gg, P>
  g

# Rewrite the carried value of a goal.
def TW.goal_v(-a2: Array<U32>, +v1: U32, +v2: U32,
    +fuel: Nat, +ph: U32, +i: U32, +from: U32, +to: U32, +n: U32,
    +ok: U32, +v0: U32, +c: U32, +gg: U32, P: Data,
    +e: {v1 == v2 : U32},
    g: TW.Goal<a2, v1, fuel, ph, i, from, to, n, ok, v0, c, gg, P>) ->
  TW.Goal<a2, v2, fuel, ph, i, from, to, n, ok, v0, c, gg, P>:
  %e : TW.Goal<a2, _, fuel, ph, i, from, to, n, ok, v0, c, gg, P>
  g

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
# ---------------------------------------------------------------------------
#
# ph 0: `v` is cell `from + i`; ph 1: `v0` is that cell and `v` is cell
# `to + i`; ph 2: all `k` compared cells agree, and `k` already covers `n`;
# any other phase: the goal itself (that phase returns immediately).
def TW.cinv(ph: U32, -a2: Array<U32>, +v: U32, +fuel: Nat, +i: U32,
    +from: U32, +to: U32, +n: U32, +ok: U32, +v0: U32, +c: U32, +gg: U32,
    +k: Nat, +m: EV.EV.Tr, P: Data) -> Data:
  match ph:
    case 0:
      Arr.Arr.DPair<TW.OkSp<ok, {TW.pe(m, from, to, k) == True{} : Bool}>,
        Arr.Arr.DPair<{v == EV.EV.vget(m, U32.add(from, i)) : U32},
          Arr.Arr.DPair<{EV.EV.view(a2) == m : EV.EV.Tr},
            Arr.Arr.DPair<{Arr.Arr.u32_zero_from(31n, i) == True{} : Bool},
              Arr.Arr.DPair<{U32.is_lt(U32.inc(i), 2147483648) == True{} : Bool},
                Arr.Arr.DPair<{i == U32.from_nat(k) : U32},
                  {k == U32.to_nat(i) : Nat}>>>>>>
    case 1:
      Arr.Arr.DPair<TW.OkSp<ok, {TW.pe(m, from, to, k) == True{} : Bool}>,
        Arr.Arr.DPair<{v0 == EV.EV.vget(m, U32.add(from, i)) : U32},
          Arr.Arr.DPair<{v == EV.EV.vget(m, U32.add(to, i)) : U32},
            Arr.Arr.DPair<{EV.EV.view(a2) == m : EV.EV.Tr},
              Arr.Arr.DPair<{Arr.Arr.u32_zero_from(31n, i) == True{} : Bool},
                Arr.Arr.DPair<{U32.is_lt(U32.inc(i), 2147483648) == True{} : Bool},
                  Arr.Arr.DPair<{i == U32.from_nat(k) : U32},
                    {k == U32.to_nat(i) : Nat}>>>>>>>
    case 2:
      Arr.Arr.DPair<TW.OkSp<ok, {TW.pe(m, from, to, k) == True{} : Bool}>,
        Arr.Arr.DPair<{Nat.is_le(U32.to_nat(n), k) == True{} : Bool},
          {EV.EV.view(a2) == m : EV.EV.Tr}>>
    case _:
      TW.Goal<a2, v, fuel, ph, i, from, to, n, ok, v0, c, gg, P>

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
    k: @r: Array<U32> & U32 -> {r == Array.get(U32, a, i) : Array<U32> & U32} ->
       Arr.Arr.DPair<{EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == m : EV.EV.Tr},
                     {Arr.Arr.snd(Array<U32>, U32, r) == EV.EV.vget(m, i) : U32}> ->
       R(r),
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
  +kr : R((a3, w)) = k((a3, w), e0, d2)
  %e0 : R(_)
  kr

def TW.read_use3(-R: (Array<U32> & U32) -> Data, -a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @r: Array<U32> & U32 -> {r == Array.get(U32, a, i) : Array<U32> & U32} ->
       Arr.Arr.DPair<{EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == m : EV.EV.Tr},
                     {Arr.Arr.snd(Array<U32>, U32, r) == EV.EV.vget(m, i) : U32}> ->
       R(r),
    s: Sigma<&1, &1, Array<U32> & U32, r => EV.EV.GetOk(a, i, r)>) ->
  R(Array.get(U32, a, i)):
  (r, facts) = s
  (e0, f12) = facts
  (e1, e2) = f12
  TW.read_go(R, a, i, m, evm, k, r, e0, e1, e2)

def TW.read_use(-R: (Array<U32> & U32) -> Data, a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @r: Array<U32> & U32 -> {r == Array.get(U32, a, i) : Array<U32> & U32} ->
       Arr.Arr.DPair<{EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == m : EV.EV.Tr},
                     {Arr.Arr.snd(Array<U32>, U32, r) == EV.EV.vget(m, i) : U32}> ->
       R(r)) ->
  R(Array.get(U32, a, i)):
  TW.read_use3(R, a, i, m, evm, k, EV.EV.get_ok(a, i))
