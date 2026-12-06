# Soundness of the cell comparison `W.wcmp` (`src/fast/ttw.bend`).
#
# `W.wcmp(a, from, to, n, c, gg)` clears the flag cell, then compares
# `a[from + j]` with `a[to + j]` for `j = 0 .. n-1` and writes 1 to the flag
# cell iff every pair agrees. The soundness statement is: if the flag cell
# reads 1 afterwards, then the cells agree (`TW.pe`).
#
# The work is in three layers. `TW.pe` states the specification on the array
# view and is monotone in the compared length, which turns a finished run into
# the cell corollary `TW.pe_true`. `TW.loop` mirrors `W.wcm_go` by induction on
# its fuel, one phase per code path, with a phase invariant that carries the
# running `ok`, the counter, and the still-zero flag. Finally `TW.wcmp_sound`
# clears the flag, reads the first cell and hands the result to the loop.
#
# Two things make the mirror checkable. `W.wcm_go` selects its next phase
# arithmetically, so the loop proof threads the phase as the enumeration
# `TW.Ph`: a known constructor lets `W.wcm_go` reduce, and the computed phase
# of the code is recovered with the `{==}` step lemmas and `FA.sel_true` /
# `FA.sel_false`. A linear array, and any pair that holds one, can only be
# opened when it is a parameter, so every read and write goes through a
# continuation (`TW.read_use`, `TW.set_use`) that hands the result and its
# meaning in the view to the step.
#
# Bounds are U32 comparisons (`U32.is_lt(n, 2147483648)`). No statement
# mentions 2^31 (or any other large number) as a `Nat`: the checker expands
# such literals in unary, and a `Nat` comparison against one overflows the
# stack. So the main theorem takes the counter equation at the `Nat` level
# (`U32.to_nat(n) == N`) rather than a bound on `N`.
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
# The counter stays below 2^31
# ---------------------------------------------------------------------------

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

# `a + 0 == a` on U32.
def TW.u32_add_zero_r(+a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.adc(32n, w, Word.zero(32n), False{}, False{}), w,
        FA.FA.add_zero_r(32n, w))

# ---------------------------------------------------------------------------
# Read and write continuations
# ---------------------------------------------------------------------------
#
# An `Array<U32>` is affine, and a pair that holds one can only be opened when
# it is a parameter, so the primitives of `fast_view.bend` hand their result to
# a continuation instead of returning it.
def TW.read_go(-R: (Array<U32> & U32) -> Type, -a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @a3: Array<U32> -> @w: U32 ->
       {(a3, w) == Array.get(U32, a, i) : Array<U32> & U32} ->
       {EV.EV.view(a3) == m : EV.EV.Tr} ->
       {w == EV.EV.vget(m, i) : U32} ->
       R((a3, w)),
    r: Array<U32> & U32, +e0: {r == Array.get(U32, a, i) : Array<U32> & U32},
    +e1: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == EV.EV.view(a)
          : EV.EV.Tr},
    +e2: {Arr.Arr.snd(Array<U32>, U32, r) == EV.EV.vget(EV.EV.view(a), i)
          : U32}) ->
  R(Array.get(U32, a, i)):
  (a3, +w) = r
  +evw : {EV.EV.view(a3) == m : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(a3), EV.EV.view(a), m, e1, evm)
  +ew : {w == EV.EV.vget(m, i) : U32} =
    Equal.trans(U32, w, EV.EV.vget(EV.EV.view(a), i), EV.EV.vget(m, i), e2,
      Equal.cong(EV.EV.Tr, U32, x => EV.EV.vget(x, i), EV.EV.view(a), m, evm))
  kkk = k(a3, w, e0, evw, ew)
  %e0 : R(_)
  kkk

def TW.read_use3(-R: (Array<U32> & U32) -> Type, -a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @a3: Array<U32> -> @w: U32 ->
       {(a3, w) == Array.get(U32, a, i) : Array<U32> & U32} ->
       {EV.EV.view(a3) == m : EV.EV.Tr} ->
       {w == EV.EV.vget(m, i) : U32} ->
       R((a3, w)),
    s: Sigma<&1, &1, Array<U32> & U32, r => EV.EV.GetOk(a, i, r)>) ->
  R(Array.get(U32, a, i)):
  (r, facts) = s
  (e0, f12) = facts
  (e1, e2) = f12
  TW.read_go(R, a, i, m, evm, k, r, e0, e1, e2)

def TW.read_use(-R: (Array<U32> & U32) -> Type, a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @a3: Array<U32> -> @w: U32 ->
       {(a3, w) == Array.get(U32, a, i) : Array<U32> & U32} ->
       {EV.EV.view(a3) == m : EV.EV.Tr} ->
       {w == EV.EV.vget(m, i) : U32} ->
       R((a3, w))) ->
  R(Array.get(U32, a, i)):
  TW.read_use3(R, a, i, m, evm, k, EV.EV.get_ok(a, i))

def TW.set_go(-R: Array<U32> -> Type, -a: Array<U32>, +i: U32, +v: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> {b == Array.set(U32, a, i, v) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} -> R(b),
    b: Array<U32>, +e0: {b == Array.set(U32, a, i, v) : Array<U32>},
    +e1: {EV.EV.view(b) == EV.EV.vset(EV.EV.view(a), i, v) : EV.EV.Tr}) ->
  R(Array.set(U32, a, i, v)):
  +e1m : {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(b), EV.EV.vset(EV.EV.view(a), i, v),
      EV.EV.vset(m, i, v), e1,
      Equal.cong(EV.EV.Tr, EV.EV.Tr, x => EV.EV.vset(x, i, v),
        EV.EV.view(a), m, evm))
  kkk = k(b, e0, e1m)
  %e0 : R(_)
  kkk

def TW.set_use3(-R: Array<U32> -> Type, -a: Array<U32>, +i: U32, +v: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> {b == Array.set(U32, a, i, v) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} -> R(b),
    s: Sigma<&1, &1, Array<U32>, b => EV.EV.SetOk(a, i, v, b)>) ->
  R(Array.set(U32, a, i, v)):
  (b, facts) = s
  (e0, e1) = facts
  TW.set_go(R, a, i, v, m, evm, k, b, e0, e1)

def TW.set_use(-R: Array<U32> -> Type, a: Array<U32>, +i: U32, +v: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> {b == Array.set(U32, a, i, v) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} -> R(b)) ->
  R(Array.set(U32, a, i, v)):
  TW.set_use3(R, a, i, v, m, evm, k, EV.EV.set_ok(a, i, v))

# ---------------------------------------------------------------------------
# The phase of the loop, as an index
# ---------------------------------------------------------------------------
#
# `W.wcm_go` picks its next phase arithmetically, so at a call site the phase
# is an arbitrary `U32` term and the checker cannot open the recursion. The
# proofs thread the phase as a small enumeration instead; `TW.ph` is the `U32`
# the code would pass, and a known constructor lets `W.wcm_go` reduce.

type TW.Ph is Data:
  P0{}
  P1{}
  P2{}
  P3{}

def TW.ph(p: TW.Ph) -> U32:
  match p:
    case P0{}:
      0
    case P1{}:
      1
    case P2{}:
      2
    case P3{}:
      3

# One run of the loop: the array it returns, the equation that ties it to the
# code's call, and the soundness statement about its flag.
def TW.G(+fuel: Nat, +ph: U32, +i: U32, +from: U32, +to: U32, +n: U32,
    +ok: U32, +v0: U32, +c: U32, +gg: U32, -rp: Array<U32> & U32,
    r: Array<U32>, +m: EV.EV.Tr) -> Type:
  {r == W.wcm_go(fuel, ph, i, from, to, n, ok, v0, c, gg, rp)
   : Array<U32>} &
  TW.Sound<EV.EV.vget(EV.EV.view(r), W.wflagcell(c, gg)),
    {TW.pe(m, from, to, U32.to_nat(n)) == True{} : Bool}>

def TW.LRes(+fuel: Nat, +p: TW.Ph, +i: U32, +from: U32, +to: U32, +n: U32,
    +ok: U32, +v0: U32, +c: U32, +gg: U32, -a2: Array<U32>, +v: U32,
    r: Array<U32>, +m: EV.EV.Tr) -> Type:
  TW.G(fuel, TW.ph(p), i, from, to, n, ok, v0, c, gg, (a2, v), r, m)

# The invariant of each phase. Phase 0 has just read cell `from + i` and still
# has to read `to + i`; phase 1 holds both values and folds them; phase 2 writes
# the flag; phase 3 hands the array back. Until phase 2 the flag cell is still
# the 0 `W.wcmp` wrote, and the counter `i` equals the compared length `k`.
def TW.inv(p: TW.Ph, +i: U32, +from: U32, +to: U32, +n: U32, +ok: U32,
    +v0: U32, +c: U32, +gg: U32, +k: Nat, +m: EV.EV.Tr,
    -a2: Array<U32>, +v: U32) -> Data:
  match p:
    case P0{}:
      Arr.Arr.DPair<TW.OkSp<ok, {TW.pe(m, from, to, k) == True{} : Bool}>,
        Arr.Arr.DPair<{v == EV.EV.vget(m, U32.add(from, i)) : U32},
          Arr.Arr.DPair<{EV.EV.view(a2) == m : EV.EV.Tr},
            Arr.Arr.DPair<{EV.EV.vget(m, W.wflagcell(c, gg)) == 0 : U32},
              Arr.Arr.DPair<{Arr.Arr.u32_zero_from(31n, i) == True{} : Bool},
                Arr.Arr.DPair<{U32.is_lt(U32.inc(i), 2147483648) == True{}
                               : Bool},
                  Arr.Arr.DPair<{i == U32.from_nat(k) : U32},
                    {k == U32.to_nat(i) : Nat}>>>>>>>
    case P1{}:
      Arr.Arr.DPair<TW.OkSp<ok, {TW.pe(m, from, to, k) == True{} : Bool}>,
        Arr.Arr.DPair<{v0 == EV.EV.vget(m, U32.add(from, i)) : U32},
          Arr.Arr.DPair<{v == EV.EV.vget(m, U32.add(to, i)) : U32},
            Arr.Arr.DPair<{EV.EV.view(a2) == m : EV.EV.Tr},
              Arr.Arr.DPair<{EV.EV.vget(m, W.wflagcell(c, gg)) == 0 : U32},
                Arr.Arr.DPair<{Arr.Arr.u32_zero_from(31n, i) == True{} : Bool},
                  Arr.Arr.DPair<{U32.is_lt(U32.inc(i), 2147483648) == True{}
                                 : Bool},
                    Arr.Arr.DPair<{i == U32.from_nat(k) : U32},
                      {k == U32.to_nat(i) : Nat}>>>>>>>>
    case P2{}:
      Arr.Arr.DPair<TW.OkSp<ok, {TW.pe(m, from, to, k) == True{} : Bool}>,
        Arr.Arr.DPair<{Nat.is_le(U32.to_nat(n), k) == True{} : Bool},
          Arr.Arr.DPair<{EV.EV.view(a2) == m : EV.EV.Tr},
            {EV.EV.vget(m, W.wflagcell(c, gg)) == 0 : U32}>>>
    case P3{}:
      Arr.Arr.DPair<{EV.EV.view(a2) == EV.EV.vset(m, W.wflagcell(c, gg), ok)
                     : EV.EV.Tr},
        TW.Sound<EV.EV.vget(EV.EV.vset(m, W.wflagcell(c, gg), ok),
            W.wflagcell(c, gg)),
          {TW.pe(m, from, to, U32.to_nat(n)) == True{} : Bool}>>

# A running `ok` gives the `Sound` statement about the flag holding it.
def TW.oksp_sound(-ok: U32, P: Data, sp: TW.OkSp<ok, P>) ->
  TW.Sound<ok, P>:
  match sp:
    case OkZ{e}:
      TW.sound_zero(ok, P, e)
    case OkO{e, p}:
      STrue{e, p}

# `vget` after the flag write.
def TW.vget_set_flag(+d: Nat, +m: EV.EV.Tr, +ok: U32, +c: U32, +gg: U32,
    +hdm: EV.EV.TDepth(d, m)) ->
  {EV.EV.vget(EV.EV.vset(m, W.wflagcell(c, gg), ok), W.wflagcell(c, gg)) == ok
   : U32}:
  EV.EV.vget_vset_same(d, m, W.wflagcell(c, gg), ok, hdm)

# ---------------------------------------------------------------------------
# The step of the code, per phase
# ---------------------------------------------------------------------------

# Phase 3 hands the array back untouched.
def TW.step3(+fuel: Nat, +i: U32, +from: U32, +to: U32, +n: U32, +ok: U32,
    +v0: U32, +c: U32, +gg: U32, -a2: Array<U32>, +v: U32) ->
  {W.wcm_go(fuel, 3, i, from, to, n, ok, v0, c, gg, (a2, v)) == a2
   : Array<U32>}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      {==}

# ---------------------------------------------------------------------------
# Stopping: the flag is still the 0 `W.wcmp` wrote
# ---------------------------------------------------------------------------

def TW.halt0(+p: TW.Ph, +i: U32, +from: U32, +to: U32, +n: U32, +ok: U32,
    +v0: U32, +c: U32, +gg: U32, a2: Array<U32>, +v: U32, +m: EV.EV.Tr,
    +evm: {EV.EV.view(a2) == m : EV.EV.Tr},
    +hz: {EV.EV.vget(m, W.wflagcell(c, gg)) == 0 : U32}) ->
  Sigma<&1, &1, Array<U32>, r =>
    TW.LRes(0n, p, i, from, to, n, ok, v0, c, gg, a2, v, r, m)>:
  +ez : {EV.EV.vget(EV.EV.view(a2), W.wflagcell(c, gg)) == 0 : U32} =
    Equal.trans(U32, EV.EV.vget(EV.EV.view(a2), W.wflagcell(c, gg)),
      EV.EV.vget(m, W.wflagcell(c, gg)), 0,
      Equal.cong(EV.EV.Tr, U32, x => EV.EV.vget(x, W.wflagcell(c, gg)),
        EV.EV.view(a2), m, evm), hz)
  (a2, ({==},
    TW.sound_zero(EV.EV.vget(EV.EV.view(a2), W.wflagcell(c, gg)),
      {TW.pe(m, from, to, U32.to_nat(n)) == True{} : Bool}, ez)))

# Stopping after the flag write.
def TW.halt3(+p: TW.Ph, +i: U32, +from: U32, +to: U32, +n: U32, +ok: U32,
    +v0: U32, +c: U32, +gg: U32, a2: Array<U32>, +v: U32, +m: EV.EV.Tr,
    +evm: {EV.EV.view(a2) == EV.EV.vset(m, W.wflagcell(c, gg), ok) : EV.EV.Tr},
    s3: TW.Sound<EV.EV.vget(EV.EV.vset(m, W.wflagcell(c, gg), ok),
        W.wflagcell(c, gg)),
      {TW.pe(m, from, to, U32.to_nat(n)) == True{} : Bool}>) ->
  Sigma<&1, &1, Array<U32>, r =>
    TW.LRes(0n, p, i, from, to, n, ok, v0, c, gg, a2, v, r, m)>:
  +ev : {EV.EV.vget(EV.EV.view(a2), W.wflagcell(c, gg))
         == EV.EV.vget(EV.EV.vset(m, W.wflagcell(c, gg), ok),
                      W.wflagcell(c, gg)) : U32} =
    Equal.cong(EV.EV.Tr, U32, x => EV.EV.vget(x, W.wflagcell(c, gg)),
      EV.EV.view(a2), EV.EV.vset(m, W.wflagcell(c, gg), ok), evm)
  (a2, ({==},
    TW.sound_pull(EV.EV.vget(EV.EV.vset(m, W.wflagcell(c, gg), ok),
        W.wflagcell(c, gg)),
      EV.EV.vget(EV.EV.view(a2), W.wflagcell(c, gg)),
      {TW.pe(m, from, to, U32.to_nat(n)) == True{} : Bool}, Equal.sym(U32,
        EV.EV.vget(EV.EV.view(a2), W.wflagcell(c, gg)),
        EV.EV.vget(EV.EV.vset(m, W.wflagcell(c, gg), ok),
          W.wflagcell(c, gg)), ev), s3)))

# `W.wcm_go` mirrored by fuel induction; each phase does one step of the code.
def TW.loop(+fuel: Nat, +p: TW.Ph, +i: U32, +from: U32, +to: U32, +n: U32,
    +ok: U32, +v0: U32, +c: U32, +gg: U32, +k: Nat, +d: Nat,
    +m: EV.EV.Tr, +hdm: EV.EV.TDepth(d, m),
    +hn: {U32.is_lt(n, 2147483648) == True{} : Bool},
    a2: Array<U32>, +v: U32,
    b: Bool, +eb: {b == U32.is_ge(U32.inc(i), n) : Bool},
    inv: TW.inv(p, i, from, to, n, ok, v0, c, gg, k, m, a2, v)) ->
  Sigma<&1, &1, Array<U32>, r =>
    TW.LRes(fuel, p, i, from, to, n, ok, v0, c, gg, a2, v, r, m)>:
  match fuel:
    case 0n:
      match p:
        case P0{}:
          Arr.DPair{+sp, +r1} = inv
          Arr.DPair{+evp, +r2} = r1
          Arr.DPair{+evm, +r3} = r2
          Arr.DPair{+hz0, +r4} = r3
          Arr.DPair{+hzi, +r5} = r4
          Arr.DPair{+hib, +r6} = r5
          Arr.DPair{+ei, +ek} = r6
          TW.halt0(P0{}, i, from, to, n, ok, v0, c, gg, a2, v, m, evm, hz0)
        case P1{}:
          Arr.DPair{+sp, +r1} = inv
          Arr.DPair{+ev0, +r2} = r1
          Arr.DPair{+ev, +r3} = r2
          Arr.DPair{+evm, +r4} = r3
          Arr.DPair{+hz0, +r5} = r4
          Arr.DPair{+hzi, +r6} = r5
          Arr.DPair{+hib, +r7} = r6
          Arr.DPair{+ei, +ek} = r7
          TW.halt0(P1{}, i, from, to, n, ok, v0, c, gg, a2, v, m, evm, hz0)
        case P2{}:
          Arr.DPair{+sp, +r1} = inv
          Arr.DPair{+hle, +r2} = r1
          Arr.DPair{+evm, +hz0} = r2
          TW.halt0(P2{}, i, from, to, n, ok, v0, c, gg, a2, v, m, evm, hz0)
        case P3{}:
          Arr.DPair{+evm, +s3} = inv
          TW.halt3(P3{}, i, from, to, n, ok, v0, c, gg, a2, v, m, evm, s3)
    case 1n+f:
      match p:
        case P0{}:
          Arr.DPair{+sp, +r1} = inv
          Arr.DPair{+evp, +r2} = r1
          Arr.DPair{+evm, +r3} = r2
          Arr.DPair{+hz0, +r4} = r3
          Arr.DPair{+hzi, +r5} = r4
          Arr.DPair{+hib, +r6} = r5
          Arr.DPair{+ei, +ek} = r6
          TW.read_use(
            q => Sigma<&1, &1, Array<U32>, r =>
              TW.G(f, 1, i, from, to, n, ok, v, c, gg, q, r, m)>,
            a2, U32.add(to, i), m, evm,
            a3 => w => e0 => evw => ew =>
              +inv1 : TW.inv(P1{}, i, from, to, n, ok, v, c, gg, k, m, a3, w) =
                Arr.DPair{sp, Arr.DPair{evp, Arr.DPair{ew,
                Arr.DPair{evw, Arr.DPair{hz0, Arr.DPair{hzi, Arr.DPair{hib,
                  Arr.DPair{ei, ek}}}}}}}}
              TW.loop(f, P1{}, i, from, to, n, ok, v, c, gg, k, d, m, hdm,
                hn, a3, w, b, eb, inv1))
        case P1{}:
          match b:
            case True{}:
              Arr.DPair{+sp, +r1} = inv
              Arr.DPair{+ev0, +r2} = r1
              Arr.DPair{+ev, +r3} = r2
              Arr.DPair{+evm, +r4} = r3
              Arr.DPair{+hz0, +r5} = r4
              Arr.DPair{+hzi, +r6} = r5
              Arr.DPair{+hib, +r7} = r6
              Arr.DPair{+ei, +ek} = r7
              +hinc : {U32.to_nat(U32.inc(i)) == Nat.add(1n, U32.to_nat(i))
                       : Nat} =
                FT.FT.u32_inc_to_nat(31n, i, {==}, hzi)
              +ev0k : {v0 == EV.EV.vget(m, U32.add(from, U32.from_nat(k)))
                       : U32} =
                Equal.trans(U32, v0, EV.EV.vget(m, U32.add(from, i)),
                  EV.EV.vget(m, U32.add(from, U32.from_nat(k))), ev0,
                  Equal.cong(U32, U32, x => EV.EV.vget(m, U32.add(from, x)),
                    i, U32.from_nat(k), ei))
              +evk : {v == EV.EV.vget(m, U32.add(to, U32.from_nat(k))) : U32} =
                Equal.trans(U32, v, EV.EV.vget(m, U32.add(to, i)),
                  EV.EV.vget(m, U32.add(to, U32.from_nat(k))), ev,
                  Equal.cong(U32, U32, x => EV.EV.vget(m, U32.add(to, x)),
                    i, U32.from_nat(k), ei))
              +sp2 : TW.OkSp<U32.mul(ok, A.eq01(v0, v)),
                    {TW.pe(m, from, to, 1n+k) == True{} : Bool}> =
                TW.oksp_step(m, from, to, k, ok, v0, v, ev0k, evk, sp)
              +hge : {U32.is_ge(U32.inc(i), n) == True{} : Bool} =
                Equal.sym(Bool, True{}, U32.is_ge(U32.inc(i), n), eb)
              +ed : {A.ge01(U32.inc(i), n) == 1 : U32} =
                Equal.trans(U32, A.ge01(U32.inc(i), n),
                  FA.FA.b01(U32.is_ge(U32.inc(i), n)), 1,
                  FA.FA.ge01_eq(U32.inc(i), n, hib, hn),
                  Equal.cong(Bool, U32, x => FA.FA.b01(x),
                    U32.is_ge(U32.inc(i), n), True{}, hge))
              +hgeN : {Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n))
                       == True{} : Bool} =
                Equal.trans(Bool,
                  Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)),
                  U32.is_ge(U32.inc(i), n), True{},
                  Equal.sym(Bool, U32.is_ge(U32.inc(i), n),
                    Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)),
                    FU.FU.u32_is_ge_nat(U32.inc(i), n)), hge)
              +hleN : {Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i)))
                       == True{} : Bool} =
                Equal.trans(Bool,
                  Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i))),
                  Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)), True{},
                  Equal.sym(Bool,
                    Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)),
                    Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i))),
                    TW.ge_le(U32.to_nat(U32.inc(i)), U32.to_nat(n))), hgeN)
              +eiK : {U32.to_nat(U32.inc(i)) == 1n+k : Nat} =
                Equal.trans(Nat, U32.to_nat(U32.inc(i)),
                  Nat.add(1n, U32.to_nat(i)), 1n+k, hinc,
                  Equal.cong(Nat, Nat, x => Nat.add(1n, x),
                    U32.to_nat(i), k, Equal.sym(Nat, k, U32.to_nat(i), ek)))
              +hle : {Nat.is_le(U32.to_nat(n), 1n+k) == True{} : Bool} =
                Equal.trans(Bool, Nat.is_le(U32.to_nat(n), 1n+k),
                  Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i))), True{},
                  Equal.cong(Nat, Bool, x => Nat.is_le(U32.to_nat(n), x),
                    1n+k, U32.to_nat(U32.inc(i)),
                    Equal.sym(Nat, U32.to_nat(U32.inc(i)), 1n+k, eiK)), hleN)
              +eph : {2 == A.sel(A.ge01(U32.inc(i), n), 2, 0) : U32} =
                Equal.sym(U32, A.sel(A.ge01(U32.inc(i), n), 2, 0), 2,
                  Equal.trans(U32, A.sel(A.ge01(U32.inc(i), n), 2, 0),
                    A.sel(1, 2, 0), 2,
                    Equal.cong(U32, U32, x => A.sel(x, 2, 0),
                      A.ge01(U32.inc(i), n), 1, ed),
                    FA.FA.sel_true(2, 0)))
              %eph : Sigma<&1, &1, Array<U32>, r =>
                       TW.G(f, _, U32.inc(i), from, to, n,
                         U32.mul(ok, A.eq01(v0, v)), v0, c, gg,
                         Array.get(U32, a2,
                           A.sel(A.ge01(U32.inc(i), n), 0,
                             U32.add(from, U32.inc(i)))), r, m)>
              TW.read_use(
                q => Sigma<&1, &1, Array<U32>, r =>
                  TW.G(f, 2, U32.inc(i), from, to, n,
                    U32.mul(ok, A.eq01(v0, v)), v0, c, gg, q, r, m)>,
                a2,
                A.sel(A.ge01(U32.inc(i), n), 0, U32.add(from, U32.inc(i))),
                m, evm,
                a3 => w => e0 => evw => ew =>
                  +inv2 : TW.inv(P2{}, U32.inc(i), from, to, n,
                      U32.mul(ok, A.eq01(v0, v)), v0, c, gg, 1n+k, m, a3, w) =
                    Arr.DPair{sp2, Arr.DPair{hle, Arr.DPair{evw, hz0}}}
                  TW.loop(f, P2{}, U32.inc(i), from, to, n,
                    U32.mul(ok, A.eq01(v0, v)), v0, c, gg, 1n+k, d, m, hdm,
                    hn, a3, w, U32.is_ge(U32.inc(U32.inc(i)), n), {==}, inv2))
            case False{}:
              Arr.DPair{+sp, +r1} = inv
              Arr.DPair{+ev0, +r2} = r1
              Arr.DPair{+ev, +r3} = r2
              Arr.DPair{+evm, +r4} = r3
              Arr.DPair{+hz0, +r5} = r4
              Arr.DPair{+hzi, +r6} = r5
              Arr.DPair{+hib, +r7} = r6
              Arr.DPair{+ei, +ek} = r7
              +hinc : {U32.to_nat(U32.inc(i)) == Nat.add(1n, U32.to_nat(i))
                       : Nat} =
                FT.FT.u32_inc_to_nat(31n, i, {==}, hzi)
              +ev0k : {v0 == EV.EV.vget(m, U32.add(from, U32.from_nat(k)))
                       : U32} =
                Equal.trans(U32, v0, EV.EV.vget(m, U32.add(from, i)),
                  EV.EV.vget(m, U32.add(from, U32.from_nat(k))), ev0,
                  Equal.cong(U32, U32, x => EV.EV.vget(m, U32.add(from, x)),
                    i, U32.from_nat(k), ei))
              +evk : {v == EV.EV.vget(m, U32.add(to, U32.from_nat(k))) : U32} =
                Equal.trans(U32, v, EV.EV.vget(m, U32.add(to, i)),
                  EV.EV.vget(m, U32.add(to, U32.from_nat(k))), ev,
                  Equal.cong(U32, U32, x => EV.EV.vget(m, U32.add(to, x)),
                    i, U32.from_nat(k), ei))
              +sp2 : TW.OkSp<U32.mul(ok, A.eq01(v0, v)),
                    {TW.pe(m, from, to, 1n+k) == True{} : Bool}> =
                TW.oksp_step(m, from, to, k, ok, v0, v, ev0k, evk, sp)
              +eiK : {U32.to_nat(U32.inc(i)) == 1n+k : Nat} =
                Equal.trans(Nat, U32.to_nat(U32.inc(i)),
                  Nat.add(1n, U32.to_nat(i)), 1n+k, hinc,
                  Equal.cong(Nat, Nat, x => Nat.add(1n, x),
                    U32.to_nat(i), k, Equal.sym(Nat, k, U32.to_nat(i), ek)))
              +hge : {U32.is_ge(U32.inc(i), n) == False{} : Bool} =
                Equal.sym(Bool, False{}, U32.is_ge(U32.inc(i), n), eb)
              +ed0 : {A.ge01(U32.inc(i), n) == 0 : U32} =
                Equal.trans(U32, A.ge01(U32.inc(i), n),
                  FA.FA.b01(U32.is_ge(U32.inc(i), n)), 0,
                  FA.FA.ge01_eq(U32.inc(i), n, hib, hn),
                  Equal.cong(Bool, U32, x => FA.FA.b01(x),
                    U32.is_ge(U32.inc(i), n), False{}, hge))
              +hltN : {U32.is_lt(U32.inc(i), n) == True{} : Bool} =
                TW.u32_not_ge_lt(U32.inc(i), n, hge)
              +hzi2 : {Arr.Arr.u32_zero_from(31n, U32.inc(i)) == True{}
                       : Bool} =
                TW.zf_of_lt(U32.inc(i), hib)
              +hib2 : {U32.is_lt(U32.inc(U32.inc(i)), 2147483648) == True{}
                       : Bool} =
                TW.inc_lt31(U32.inc(i), n, hn, hzi2, hltN)
              +ei2 : {U32.inc(i) == U32.from_nat(1n+k) : U32} =
                Equal.cong(U32, U32, x => U32.inc(x), i, U32.from_nat(k), ei)
              +eidx : {A.sel(A.ge01(U32.inc(i), n), 0,
                           U32.add(from, U32.inc(i)))
                       == U32.add(from, U32.inc(i)) : U32} =
                Equal.trans(U32,
                  A.sel(A.ge01(U32.inc(i), n), 0, U32.add(from, U32.inc(i))),
                  A.sel(0, 0, U32.add(from, U32.inc(i))),
                  U32.add(from, U32.inc(i)),
                  Equal.cong(U32, U32,
                    x => A.sel(x, 0, U32.add(from, U32.inc(i))),
                    A.ge01(U32.inc(i), n), 0, ed0),
                  FA.FA.sel_false(0, U32.add(from, U32.inc(i))))
              +eph : {0 == A.sel(A.ge01(U32.inc(i), n), 2, 0) : U32} =
                Equal.sym(U32, A.sel(A.ge01(U32.inc(i), n), 2, 0), 0,
                  Equal.trans(U32, A.sel(A.ge01(U32.inc(i), n), 2, 0),
                    A.sel(0, 2, 0), 0,
                    Equal.cong(U32, U32, x => A.sel(x, 2, 0),
                      A.ge01(U32.inc(i), n), 0, ed0),
                    FA.FA.sel_false(2, 0)))
              %eph : Sigma<&1, &1, Array<U32>, r =>
                       TW.G(f, _, U32.inc(i), from, to, n,
                         U32.mul(ok, A.eq01(v0, v)), v0, c, gg,
                         Array.get(U32, a2,
                           A.sel(A.ge01(U32.inc(i), n), 0,
                             U32.add(from, U32.inc(i)))), r, m)>
              TW.read_use(
                q => Sigma<&1, &1, Array<U32>, r =>
                  TW.G(f, 0, U32.inc(i), from, to, n,
                    U32.mul(ok, A.eq01(v0, v)), v0, c, gg, q, r, m)>,
                a2,
                A.sel(A.ge01(U32.inc(i), n), 0, U32.add(from, U32.inc(i))),
                m, evm,
                a3 => w => e0 => evw => ew =>
                  +ewm : {w == EV.EV.vget(m, U32.add(from, U32.inc(i)))
                          : U32} =
                    Equal.trans(U32, w,
                      EV.EV.vget(m,
                        A.sel(A.ge01(U32.inc(i), n), 0,
                          U32.add(from, U32.inc(i)))),
                      EV.EV.vget(m, U32.add(from, U32.inc(i))), ew,
                      Equal.cong(U32, U32, x => EV.EV.vget(m, x),
                        A.sel(A.ge01(U32.inc(i), n), 0,
                          U32.add(from, U32.inc(i))),
                        U32.add(from, U32.inc(i)), eidx))
                  +inv0 : TW.inv(P0{}, U32.inc(i), from, to, n,
                      U32.mul(ok, A.eq01(v0, v)), v0, c, gg, 1n+k, m, a3, w) =
                    Arr.DPair{sp2, Arr.DPair{ewm, Arr.DPair{evw,
                      Arr.DPair{hz0, Arr.DPair{hzi2, Arr.DPair{hib2,
                        Arr.DPair{ei2,
                          Equal.sym(Nat, U32.to_nat(U32.inc(i)), 1n+k,
                            eiK)}}}}}}}
                  TW.loop(f, P0{}, U32.inc(i), from, to, n,
                    U32.mul(ok, A.eq01(v0, v)), v0, c, gg, 1n+k, d, m, hdm,
                    hn, a3, w, U32.is_ge(U32.inc(U32.inc(i)), n), {==}, inv0))
        case P2{}:
          Arr.DPair{+sp, +r1} = inv
          Arr.DPair{+hle, +r2} = r1
          Arr.DPair{+evm, +hz0} = r2
          +spN : TW.OkSp<ok, {TW.pe(m, from, to, U32.to_nat(n)) == True{}
                             : Bool}> =
            TW.oksp_mono(m, from, to, U32.to_nat(n), k, ok, hle, sp)
          +snd3 : TW.Sound<EV.EV.vget(EV.EV.vset(m, W.wflagcell(c, gg), ok),
                          W.wflagcell(c, gg)),
                        {TW.pe(m, from, to, U32.to_nat(n)) == True{}
                         : Bool}> =
            TW.sound_pull(ok,
              EV.EV.vget(EV.EV.vset(m, W.wflagcell(c, gg), ok),
                W.wflagcell(c, gg)),
              {TW.pe(m, from, to, U32.to_nat(n)) == True{} : Bool},
              Equal.sym(U32,
                EV.EV.vget(EV.EV.vset(m, W.wflagcell(c, gg), ok),
                  W.wflagcell(c, gg)), ok,
                TW.vget_set_flag(d, m, ok, c, gg, hdm)),
              TW.oksp_sound(ok,
                {TW.pe(m, from, to, U32.to_nat(n)) == True{} : Bool}, spN))
          TW.set_use(
            q => Sigma<&1, &1, Array<U32>, r =>
              TW.G(f, 3, i, from, to, n, ok, v0, c, gg,
                Array.get(U32, q, 0), r, m)>,
            a2, W.wflagcell(c, gg), ok, m, evm,
            b3 => eset => eview =>
              TW.read_use(
                q => Sigma<&1, &1, Array<U32>, r =>
                  TW.G(f, 3, i, from, to, n, ok, v0, c, gg, q, r, m)>,
                b3, 0, EV.EV.vset(m, W.wflagcell(c, gg), ok), eview,
                b4 => w => e0 => evw => ew =>
                  +inv3 : TW.inv(P3{}, i, from, to, n, ok, v0, c, gg, k, m,
                      b4, w) =
                    Arr.DPair{evw, snd3}
                  TW.loop(f, P3{}, i, from, to, n, ok, v0, c, gg, k, d, m, hdm,
                    hn, b4, w, b, eb, inv3)))
        case P3{}:
          Arr.DPair{+evm, +s3} = inv
          +ev : {EV.EV.vget(EV.EV.vset(m, W.wflagcell(c, gg), ok),
                           W.wflagcell(c, gg))
                 == EV.EV.vget(EV.EV.view(a2), W.wflagcell(c, gg)) : U32} =
            Equal.sym(U32,
              EV.EV.vget(EV.EV.view(a2), W.wflagcell(c, gg)),
              EV.EV.vget(EV.EV.vset(m, W.wflagcell(c, gg), ok),
                W.wflagcell(c, gg)),
              Equal.cong(EV.EV.Tr, U32,
                x => EV.EV.vget(x, W.wflagcell(c, gg)),
                EV.EV.view(a2), EV.EV.vset(m, W.wflagcell(c, gg), ok), evm))
          +s4 : TW.Sound<EV.EV.vget(EV.EV.view(a2), W.wflagcell(c, gg)),
                        {TW.pe(m, from, to, U32.to_nat(n)) == True{}
                         : Bool}> =
            TW.sound_pull(EV.EV.vget(EV.EV.vset(m, W.wflagcell(c, gg), ok),
                W.wflagcell(c, gg)),
              EV.EV.vget(EV.EV.view(a2), W.wflagcell(c, gg)),
              {TW.pe(m, from, to, U32.to_nat(n)) == True{} : Bool}, ev, s3)
          (a2, (Equal.sym(Array<U32>, a2,
            W.wcm_go(1n+f, 3, i, from, to, n, ok, v0, c, gg, (a2, v)),
            TW.step3(1n+f, i, from, to, n, ok, v0, c, gg, a2, v)), s4))

# The goal of `wcmp` soundness, on the view of the array with the flag cleared.
def TW.Fin(-a: Array<U32>, +from: U32, +to: U32, +c: U32, +gg: U32,
    +N: Nat) -> Type:
  {TW.pe(EV.EV.vset(EV.EV.view(a), W.wflagcell(c, gg), 0), from, to, N)
   == True{} : Bool}

# After the loop: the flag of the result reads 1 only if every compared cell
# agrees, and the result is the `W.wcm_go` call of `W.wcmp`.
def TW.wcmp_fin(-a: Array<U32>, +from: U32, +to: U32, +n: U32, +c: U32,
    +gg: U32, +N: Nat, +eN: {U32.to_nat(n) == N : Nat},
    +t: EV.EV.Tr, +et: {t == EV.EV.view(a) : EV.EV.Tr},
    +hflag: {TW.rd(W.wcmp(a, from, to, n, c, gg), W.wflagcell(c, gg)) == 1
             : U32},
    -a1: Array<U32>, +w: U32, -b: Array<U32>, -a2: Array<U32>,
    +e2: {a2 == a : Array<U32>},
    +eset: {b == Array.set(U32, a2, W.wflagcell(c, gg), 0) : Array<U32>},
    +e0: {(a1, w) == Array.get(U32, b, from) : Array<U32> & U32},
    rec: Sigma<&1, &1, Array<U32>, r =>
      TW.LRes(Nat.add(Nat.mul(U32.to_nat(n), 8n), 24n), P0{}, 0, from, to, n,
        1, 0, c, gg, a1, w, r,
        EV.EV.vset(t, W.wflagcell(c, gg), 0))>) ->
  TW.Fin(a, from, to, c, gg, N):
  (r, rf) = rec
  (eqr, snd2) = rf
  # `W.wcmp a` is the recursive call on the flag-cleared array.
  +epair : {(a1, w)
            == Array.get(U32,
                 Array.set(U32, a, W.wflagcell(c, gg), 0), from)
            : Array<U32> & U32} =
    %e2 : {(a1, w)
           == Array.get(U32, Array.set(U32, _, W.wflagcell(c, gg), 0), from)
           : Array<U32> & U32}
    %eset : {(a1, w) == Array.get(U32, _, from) : Array<U32> & U32}
    e0
  +er : {W.wcmp(a, from, to, n, c, gg) == r : Array<U32>} =
    %epair : {W.wcm_go(Nat.add(Nat.mul(U32.to_nat(n), 8n), 24n), 0, 0, from,
                 to, n, 1, 0, c, gg, _) == r : Array<U32>}
    Equal.sym(Array<U32>, r,
      W.wcm_go(Nat.add(Nat.mul(U32.to_nat(n), 8n), 24n), 0, 0, from, to, n,
        1, 0, c, gg, (a1, w)), eqr)
  +hrd : {TW.rd(r, W.wflagcell(c, gg)) == 1 : U32} =
    %er : {TW.rd(_, W.wflagcell(c, gg)) == 1 : U32}
    hflag
  +hv : {EV.EV.vget(EV.EV.view(r), W.wflagcell(c, gg))
         == TW.rd(r, W.wflagcell(c, gg)) : U32} =
    EV.EV.vget_view(r, W.wflagcell(c, gg))
  +hone : {EV.EV.vget(EV.EV.view(r), W.wflagcell(c, gg)) == 1 : U32} =
    %hrd : {EV.EV.vget(EV.EV.view(r), W.wflagcell(c, gg)) == _ : U32}
    hv
  +hp : {TW.pe(EV.EV.vset(t, W.wflagcell(c, gg), 0), from, to,
              U32.to_nat(n)) == True{} : Bool} =
    TW.sound_apply(EV.EV.vget(EV.EV.view(r), W.wflagcell(c, gg)),
      {TW.pe(EV.EV.vset(t, W.wflagcell(c, gg), 0), from, to,
         U32.to_nat(n)) == True{} : Bool}, snd2, hone)
  +hlen : {TW.pe(EV.EV.vset(t, W.wflagcell(c, gg), 0), from, to,
              U32.to_nat(n))
           == TW.pe(EV.EV.vset(t, W.wflagcell(c, gg), 0), from, to, N) : Bool} =
    Equal.cong(Nat, Bool,
      x => TW.pe(EV.EV.vset(t, W.wflagcell(c, gg), 0), from, to, x),
      U32.to_nat(n), N, eN)
  +hpN : {TW.pe(EV.EV.vset(t, W.wflagcell(c, gg), 0), from, to, N)
          == True{} : Bool} =
    %hlen : {_ == True{} : Bool}
    hp
  %et : {TW.pe(EV.EV.vset(_, W.wflagcell(c, gg), 0), from, to, N)
         == True{} : Bool}
  hpN

# Clear the flag, read the first cell, and run the loop.
def TW.wcmp_ops(-a: Array<U32>, +d: Nat, +from: U32, +to: U32, +n: U32,
    +c: U32, +gg: U32, +N: Nat, +en: {n == U32.from_nat(N) : U32},
    +eN: {U32.to_nat(n) == N : Nat},
    +hn: {U32.is_lt(n, 2147483648) == True{} : Bool},
    +hflag: {TW.rd(W.wcmp(a, from, to, n, c, gg), W.wflagcell(c, gg)) == 1
             : U32},
    +t: EV.EV.Tr, +et: {t == EV.EV.view(a) : EV.EV.Tr},
    +hdt: EV.EV.TDepth(d, t), b2: Array<U32>, +e2: {b2 == a : Array<U32>}) ->
  TW.Fin(a, from, to, c, gg, N):
  +m1 : EV.EV.Tr = EV.EV.vset(t, W.wflagcell(c, gg), 0)
  +hdm : EV.EV.TDepth(d, m1) =
    EV.EV.tdepth_vset(d, t, W.wflagcell(c, gg), 0, hdt)
  +wz : {EV.EV.vget(m1, W.wflagcell(c, gg)) == 0 : U32} =
    EV.EV.vget_vset_same(d, t, W.wflagcell(c, gg), 0, hdt)
  +evb : {EV.EV.view(b2) == EV.EV.view(a) : EV.EV.Tr} =
    %e2 : {EV.EV.view(b2) == EV.EV.view(_) : EV.EV.Tr}
    {==}
  +evm0 : {EV.EV.view(b2) == t : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(b2), EV.EV.view(a), t, evb,
      Equal.sym(EV.EV.Tr, t, EV.EV.view(a), et))
  TW.set_use(
    q => TW.Fin(a, from, to, c, gg, N),
    b2, W.wflagcell(c, gg), 0, t, evm0,
    b => eset => eview =>
      TW.read_use(
        q => TW.Fin(a, from, to, c, gg, N),
        b, from, m1, eview,
        a1 => +w => e0 => ev1 => ew1 =>
          +ewm : {w == EV.EV.vget(m1, U32.add(from, 0)) : U32} =
            Equal.trans(U32, w, EV.EV.vget(m1, from),
              EV.EV.vget(m1, U32.add(from, 0)), ew1,
              Equal.cong(U32, U32, x => EV.EV.vget(m1, x), from,
                U32.add(from, 0),
                Equal.sym(U32, U32.add(from, 0), from,
                  TW.u32_add_zero_r(from))))
          +hzi : {Arr.Arr.u32_zero_from(31n, 0) == True{} : Bool} = {==}
          +hib : {U32.is_lt(U32.inc(0), 2147483648) == True{} : Bool} = {==}
          +inv0 : TW.inv(P0{}, 0, from, to, n, 1, 0, c, gg, 0n, m1, a1, w) =
            Arr.DPair{OkO{{==}, {==}},
              Arr.DPair{ewm, Arr.DPair{ev1, Arr.DPair{wz,
                Arr.DPair{hzi, Arr.DPair{hib, Arr.DPair{{==}, {==}}}}}}}}
          TW.wcmp_fin(a, from, to, n, c, gg, N, eN, t, et, hflag, a1, w, b,
            b2, e2, eset, e0,
            TW.loop(Nat.add(Nat.mul(U32.to_nat(n), 8n), 24n), P0{}, 0, from, to,
              n, 1, 0, c, gg, 0n, d, m1, hdm, hn, a1, w,
              U32.is_ge(U32.inc(0), n), {==}, inv0))))

# Take the view and its depth from one duplicate of the array.
def TW.wcmp_td(-a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +from: U32, +to: U32, +n: U32,
    +c: U32, +gg: U32, +N: Nat, +en: {n == U32.from_nat(N) : U32},
    +eN: {U32.to_nat(n) == N : Nat},
    +hn: {U32.is_lt(n, 2147483648) == True{} : Bool},
    +hflag: {TW.rd(W.wcmp(a, from, to, n, c, gg), W.wflagcell(c, gg)) == 1
             : U32},
    +t: EV.EV.Tr, +et: {t == EV.EV.view(a) : EV.EV.Tr}, -a2: Array<U32>,
    +e2: {a2 == a : Array<U32>},
    dp: &b1: Array<U32> -> &b2: Array<U32> ->
        {b1 == a2 : Array<U32>} & {b2 == b1 : Array<U32>}) ->
  TW.Fin(a, from, to, c, gg, N):
  (b1, dpb) = dp
  (b2, pe) = dpb
  (+eb1, +eb2) = pe
  +hdb1 : Arr.Arr.Depth(U32, d, b1) =
    Arr.Arr.depth_transport(U32, d, a2, b1, Equal.sym(Array<U32>, b1, a2, eb1),
      Arr.Arr.depth_transport(U32, d, a, a2, Equal.sym(Array<U32>, a2, a, e2), hd))
  +evba : {EV.EV.view(b1) == EV.EV.view(a) : EV.EV.Tr} =
    %(Equal.trans(Array<U32>, b1, a2, a, eb1, e2)) :
      {EV.EV.view(b1) == EV.EV.view(_) : EV.EV.Tr}
    {==}
  +evt : {EV.EV.view(b1) == t : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(b1), EV.EV.view(a), t, evba,
      Equal.sym(EV.EV.Tr, t, EV.EV.view(a), et))
  +hdt : EV.EV.TDepth(d, t) =
    %evt : EV.EV.TDepth(d, _)
    EV.EV.tdepth_view(d, b1, hdb1)
  +eb2a : {b2 == a : Array<U32>} =
    Equal.trans(Array<U32>, b2, b1, a, eb2, Equal.trans(Array<U32>, b1, a2, a,
      eb1, e2))
  TW.wcmp_ops(a, d, from, to, n, c, gg, N, en, eN, hn, hflag, t, et, hdt, b2,
    eb2a)

# Split off the view value, then the depth, then the operations.
def TW.wcmp_split(-a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +from: U32, +to: U32, +n: U32, +c: U32, +gg: U32, +N: Nat,
    +en: {n == U32.from_nat(N) : U32},
    +eN: {U32.to_nat(n) == N : Nat},
    +hn: {U32.is_lt(n, 2147483648) == True{} : Bool},
    +hflag: {TW.rd(W.wcmp(a, from, to, n, c, gg), W.wflagcell(c, gg)) == 1
             : U32},
    dp: &a1: Array<U32> -> &a2: Array<U32> ->
        {a1 == a : Array<U32>} & {a2 == a1 : Array<U32>}) ->
  TW.Fin(a, from, to, c, gg, N):
  (a1, dpb) = dp
  (a2, pe) = dpb
  (+ea1, +ea2) = pe
  +t : EV.EV.Tr = EV.EV.view(a1)
  +et : {t == EV.EV.view(a) : EV.EV.Tr} =
    %ea1 : {t == EV.EV.view(_) : EV.EV.Tr}
    {==}
  TW.wcmp_td(a, d, hd, from, to, n, c, gg, N, en, eN, hn, hflag, t, et, a2,
    Equal.trans(Array<U32>, a2, a1, a, ea2, ea1), Arr.Arr.dup(U32, a2))

def TW.wcmp_sound(a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +from: U32, +to: U32, +n: U32, +c: U32, +gg: U32, +N: Nat,
    +en: {n == U32.from_nat(N) : U32},
    +eN: {U32.to_nat(n) == N : Nat},
    +hn: {U32.is_lt(n, 2147483648) == True{} : Bool},
    +hflag: {TW.rd(W.wcmp(a, from, to, n, c, gg), W.wflagcell(c, gg)) == 1
             : U32}) ->
  TW.Fin(a, from, to, c, gg, N):
  TW.wcmp_split(a, d, hd, from, to, n, c, gg, N, en, eN, hn, hflag,
    Arr.Arr.dup(U32, a))
