# Correctness of the response-partition primitives in `src/fast/sec.bend`:
# `S.cnt`, `S.offsets`, and `S.scatter`, plus their engine-order composition.
#
# All statements are on the reusable Data view `EV.view` (`proofs/fast_view.bend`).
# Each phase-machine loop in `src/fast/sec.bend` is first mirrored to a pure
# function on `EV.Tr` (separating array linearity from the invariants), and then
# its specification and frame are proved on the view.
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./classbound_nat.bend as CB
import ./array.bend as Arr
import ./fast_u32.bend as FU
import ./fast_mul.bend as FM
import ./fast_arith.bend as FA
import ./fast_tbl.bend as FT
import ./fast_geo.bend as GL
import ./fast_view.bend as EV
import ./fast_ep.bend as EP
import ../src/fast/geo.bend as G
import ../src/fast/arith.bend as A
import ../src/fast/sec.bend as S

# ---------------------------------------------------------------------------
# Basic Nat / Bool / U32 helpers
# ---------------------------------------------------------------------------

def SP.noskip() -> U32:
  4294967295

def SP.nat_lt_of_u32(+a: U32, +b: U32,
    +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b),
    True{}, Equal.sym(Bool, U32.is_lt(a, b),
      Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_lt_nat(a, b)), h)

def SP.nat_le_of_u32(+a: U32, +b: U32,
    +h: {U32.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(U32.to_nat(a), U32.to_nat(b)), U32.is_le(a, b),
    True{}, Equal.sym(Bool, U32.is_le(a, b),
      Nat.is_le(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_le_nat(a, b)), h)

def SP.u32_lt_of_nat(+a: U32, +b: U32,
    +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)),
    True{}, FU.FU.u32_is_lt_nat(a, b), h)

def SP.u32_le_of_nat(+a: U32, +b: U32,
    +h: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_le(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)),
    True{}, FU.FU.u32_is_le_nat(a, b), h)

def SP.u32_eq_of_to_nat_eq(+a: U32, +b: U32,
    +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  +he : {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)),
      Nat.is_eq(U32.to_nat(b), U32.to_nat(b)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_eq(z, U32.to_nat(b)),
        U32.to_nat(a), U32.to_nat(b), e),
      NatProof.NatPrf.is_eq_refl(U32.to_nat(b)))
  Arr.Arr.u32_is_eq_true(a, b,
    Equal.trans(Bool, U32.is_eq(a, b),
      Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), True{},
      FU.FU.u32_is_eq_nat(a, b), he))

def SP.nat_lt_trans(+a: Nat, +b: Nat, +c: Nat,
    +hab: {Nat.is_lt(a, b) == True{} : Bool},
    +hbc: {Nat.is_lt(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  NatProof.Nat.is_lt_le_trans(a, b, c, hab, NatProof.Nat.is_le_of_lt(b, c, hbc))

def SP.nat_is_eq_comm(+a: Nat, +b: Nat) ->
  {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      SP.nat_is_eq_comm(ap, bp)

def SP.nat_is_eq_add_l(+c: Nat, +a: Nat, +b: Nat) ->
  {Nat.is_eq(Nat.add(c, a), Nat.add(c, b)) == Nat.is_eq(a, b) : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+cp:
      SP.nat_is_eq_add_l(cp, a, b)

def SP.u32_lt_trans(+a: U32, +b: U32, +c: U32,
    +hab: {U32.is_lt(a, b) == True{} : Bool},
    +hbc: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  SP.u32_lt_of_nat(a, c,
    SP.nat_lt_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
      SP.nat_lt_of_u32(a, b, hab), SP.nat_lt_of_u32(b, c, hbc)))

def SP.u32_le_lt_trans(+a: U32, +b: U32, +c: U32,
    +hab: {U32.is_le(a, b) == True{} : Bool},
    +hbc: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  SP.u32_lt_of_nat(a, c,
    NatProof.Nat.is_le_lt_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
      SP.nat_le_of_u32(a, b, hab), SP.nat_lt_of_u32(b, c, hbc)))

def SP.nat_lt_of_succ_le(+a: Nat, +b: Nat,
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
      SP.nat_lt_of_succ_le(ap, bp, h)

def SP.nat_succ_le_of_lt(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_le(1n+a, b) == True{} : Bool}:
  FT.FT.nat_le_succ_of_lt(a, b, h)

def SP.nat_le_add_r(+a: Nat, +b: Nat, +c: Nat,
    +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(c, a), Nat.add(c, b)) == True{} : Bool}:
  match c:
    case 0n:
      h
    case 1n+cp:
      SP.nat_le_add_r(a, b, cp, h)

def SP.nat_le_add2(+a1: Nat, +b1: Nat, +a2: Nat, +b2: Nat,
    +h1: {Nat.is_le(a1, b1) == True{} : Bool},
    +h2: {Nat.is_le(a2, b2) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a1, a2), Nat.add(b1, b2)) == True{} : Bool}:
  NatProof.Nat.is_le_trans(Nat.add(a1, a2), Nat.add(b1, a2), Nat.add(b1, b2),
    NatProof.Nat.is_le_add_r(a1, b1, a2, h1), SP.nat_le_add_r(a2, b2, b1, h2))

def SP.nat_lt_add_r(+a: Nat, +b: Nat, +c: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_lt(c, c) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      +e1 : {Nat.add(1n+bp, c) == 1n+Nat.add(bp, c) : Nat} = {==}
      +h1 : {Nat.is_le(c, Nat.add(bp, c)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(c, Nat.add(c, bp), Nat.add(bp, c),
          NatProof.NatPrf.add_comm(c, bp), FT.FT.nat_le_add_l(c, bp))
      NatProof.Nat.is_lt_succ_of_le(c, Nat.add(bp, c), h1)
    case 1n+ap 0n:
      Empty.absurd({Nat.is_lt(1n+Nat.add(ap, c), c) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      SP.nat_lt_add_r(ap, bp, c, h)

def SP.nat_lt_eq_l(+a1: Nat, +a2: Nat, +b: Nat,
    +e: {a1 == a2 : Nat}, +h: {Nat.is_lt(a1, b) == True{} : Bool}) ->
  {Nat.is_lt(a2, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a2, b), Nat.is_lt(a1, b), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, b), a2, a1,
      Equal.sym(Nat, a1, a2, e)), h)

def SP.nat_lt_eq_r(+a: Nat, +b1: Nat, +b2: Nat,
    +e: {b1 == b2 : Nat}, +h: {Nat.is_lt(a, b1) == True{} : Bool}) ->
  {Nat.is_lt(a, b2) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, b2), Nat.is_lt(a, b1), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(a, z), b2, b1,
      Equal.sym(Nat, b1, b2, e)), h)

def SP.u32_is_eq_sym(+a: U32, +b: U32,
    +h: {U32.is_eq(a, b) == False{} : Bool}) ->
  {U32.is_eq(b, a) == False{} : Bool}:
  +e1 : {U32.is_eq(b, a) == Nat.is_eq(U32.to_nat(b), U32.to_nat(a)) : Bool} =
    FU.FU.u32_is_eq_nat(b, a)
  +e2 : {Nat.is_eq(U32.to_nat(b), U32.to_nat(a))
         == Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) : Bool} =
    SP.nat_is_eq_comm(U32.to_nat(b), U32.to_nat(a))
  +e3 : {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), U32.is_eq(a, b),
      False{}, Equal.sym(Bool, U32.is_eq(a, b),
        Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_eq_nat(a, b)), h)
  Equal.trans(Bool, U32.is_eq(b, a), Nat.is_eq(U32.to_nat(b), U32.to_nat(a)),
    False{}, e1, Equal.trans(Bool, Nat.is_eq(U32.to_nat(b), U32.to_nat(a)),
      Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), False{}, e2, e3))

# ---------------------------------------------------------------------------
# Bit bounds from U32 `< 2^k` comparisons
# ---------------------------------------------------------------------------

def SP.word_not_lt_zero(+m: Nat, +w: Word(m),
    +h: {Cmp.is_lt(Word.cmp(m, w, Word.zero(m))) == True{} : Bool}) -> Empty:
  +e1 : {Word.cmp(m, w, Word.zero(m))
         == Nat.cmp(Word.to_nat(m, w), Word.to_nat(m, Word.zero(m))) : Cmp} =
    FU.FU.word_cmp_nat(m, w, Word.zero(m))
  +e2 : {Nat.cmp(Word.to_nat(m, w), Word.to_nat(m, Word.zero(m)))
         == Nat.cmp(Word.to_nat(m, w), 0n) : Cmp} =
    Equal.cong(Nat, Cmp, z => Nat.cmp(Word.to_nat(m, w), z),
      Word.to_nat(m, Word.zero(m)), 0n, FT.FT.word_to_nat_zero(m))
  +hlt : {Nat.is_lt(Word.to_nat(m, w), 0n) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(Word.to_nat(m, w), 0n),
      Cmp.is_lt(Word.cmp(m, w, Word.zero(m))), True{},
      Equal.sym(Bool, Cmp.is_lt(Word.cmp(m, w, Word.zero(m))),
        Nat.is_lt(Word.to_nat(m, w), 0n),
        Equal.cong(Cmp, Bool, z => Cmp.is_lt(z),
          Word.cmp(m, w, Word.zero(m)), Nat.cmp(Word.to_nat(m, w), 0n),
          Equal.trans(Cmp, Word.cmp(m, w, Word.zero(m)),
            Nat.cmp(Word.to_nat(m, w), Word.to_nat(m, Word.zero(m))),
            Nat.cmp(Word.to_nat(m, w), 0n), e1, e2))),
      h)
  NatProof.Nat.not_lt_zero(Word.to_nat(m, w), hlt)

def SP.word_eq_zero_zf(+m: Nat, +w: Word(m),
    +h: {Word.cmp(m, w, Word.zero(m)) == EQ{} : Cmp}) ->
  {Arr.Arr.word_zero_from(0n, m, w) == True{} : Bool}:
  +e1 : {w == Word.zero(m) : Word(m)} =
    Arr.Arr.word_cmp_eq_true(m, w, Word.zero(m),
      Equal.cong(Cmp, Bool, z => Cmp.is_eq(z),
        Word.cmp(m, w, Word.zero(m)), EQ{}, h))
  %Equal.sym(Word(m), w, Word.zero(m), e1) :
    {Arr.Arr.word_zero_from(0n, m, _) == True{} : Bool}
  Arr.Arr.word_zero_from_zero(m)

def SP.word_zf0_step(+mp: Nat, +b: Bool, +t: Word(mp), c: Cmp,
    +ec: {c == Word.cmp(mp, t, Word.zero(mp)) : Cmp},
    +hlt: {Cmp.is_lt(Word.cmp.fin(b, True{}, c)) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(0n, 1n+mp, WCon{b, t}) == True{} : Bool}:
  match b c:
    case _ LT{}:
      Empty.absurd(
        {Arr.Arr.word_zero_from(0n, 1n+mp, WCon{b, t}) == True{} : Bool},
        SP.word_not_lt_zero(mp, t,
          Equal.cong(Cmp, Bool, z => Cmp.is_lt(z),
            Word.cmp(mp, t, Word.zero(mp)), LT{},
            Equal.sym(Cmp, LT{}, Word.cmp(mp, t, Word.zero(mp)), ec))))
    case False{} EQ{}:
      SP.word_eq_zero_zf(mp, t,
        Equal.sym(Cmp, EQ{}, Word.cmp(mp, t, Word.zero(mp)), ec))
    case True{} EQ{}:
      Empty.absurd(
        {Arr.Arr.word_zero_from(0n, 1n+mp, WCon{True{}, t}) == True{} : Bool},
        Logic.Proof.false_ne_true(hlt))
    case _ GT{}:
      Empty.absurd(
        {Arr.Arr.word_zero_from(0n, 1n+mp, WCon{b, t}) == True{} : Bool},
        Logic.Proof.false_ne_true(hlt))

def SP.word_lt_tail(+b: Bool, c: Cmp,
    +hlt: {Cmp.is_lt(Word.cmp.fin(b, False{}, c)) == True{} : Bool}) ->
  {Cmp.is_lt(c) == True{} : Bool}:
  match b c:
    case _ LT{}:
      {==}
    case False{} EQ{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hlt))
    case True{} EQ{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hlt))
    case _ GT{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hlt))

def SP.word_zero_from_of_lt_pow2(+k: Nat, +m: Nat, +w: Word(m),
    +hk: {Nat.is_lt(k, m) == True{} : Bool},
    +hlt: {Cmp.is_lt(Word.cmp(m, w, Arr.Arr.pow2_word(k, m))) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(k, m, w) == True{} : Bool}:
  match k m:
    case 0n 0n:
      Empty.absurd({Arr.Arr.word_zero_from(0n, 0n, w) == True{} : Bool},
        Logic.Proof.false_ne_true(hk))
    case 0n 1n+mp:
      match w:
        case WCon{+b, +t}:
          SP.word_zf0_step(mp, b, t, Word.cmp(mp, t, Word.zero(mp)), {==}, hlt)
    case 1n+kp 0n:
      Empty.absurd({Arr.Arr.word_zero_from(1n+kp, 0n, w) == True{} : Bool},
        Logic.Proof.false_ne_true(hk))
    case 1n+kp 1n+mp:
      match w:
        case WCon{+b, +t}:
          SP.word_zero_from_of_lt_pow2(kp, mp, t, hk,
            SP.word_lt_tail(b, Word.cmp(mp, t, Arr.Arr.pow2_word(kp, mp)), hlt))

def SP.u32_zero_from_of_lt_pow2(+k: Nat, +u: U32,
    +hk: {Nat.is_lt(k, 32n) == True{} : Bool},
    +hlt: {U32.is_lt(u, Arr.Arr.pow2_u32(k)) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(k, u) == True{} : Bool}:
  match u:
    case U32{+w}:
      SP.word_zero_from_of_lt_pow2(k, 32n, w, hk, hlt)

def SP.u32_zf_of_le(+k: Nat, +u: U32, +v: U32,
    +hle: {U32.is_le(u, v) == True{} : Bool},
    +hzv: {Arr.Arr.u32_zero_from(k, v) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(k, u) == True{} : Bool}:
  FT.FT.u32_zero_from_of_to_nat_lt(k, u,
    NatProof.Nat.is_le_lt_trans(U32.to_nat(u), U32.to_nat(v), FT.FT.pow2(k),
      SP.nat_le_of_u32(u, v, hle), FT.FT.u32_to_nat_zero_from(k, v, hzv)))

def SP.u32_zf_of_lt_nat(+k: Nat, +u: U32, +v: U32,
    +hlt: {Nat.is_lt(U32.to_nat(u), U32.to_nat(v)) == True{} : Bool},
    +hzv: {Arr.Arr.u32_zero_from(k, v) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(k, u) == True{} : Bool}:
  FT.FT.u32_zero_from_of_to_nat_lt(k, u,
    SP.nat_lt_trans(U32.to_nat(u), U32.to_nat(v), FT.FT.pow2(k),
      hlt, FT.FT.u32_to_nat_zero_from(k, v, hzv)))

def SP.u32_inc_nat_of_lt30(+u: U32,
    +h: {U32.is_lt(u, 1073741824) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(u)) == Nat.add(1n, U32.to_nat(u)) : Nat}:
  FT.FT.u32_inc_to_nat(30n, u, {==}, SP.u32_zero_from_of_lt_pow2(30n, u, {==}, h))

def SP.two31_nat() ->
  {U32.to_nat(2147483648)
   == Nat.add(U32.to_nat(1073741824), U32.to_nat(1073741824)) : Nat}:
  +e : {2147483648 == U32.add(1073741824, 1073741824) : U32} = {==}
  Equal.trans(Nat, U32.to_nat(2147483648),
    U32.to_nat(U32.add(1073741824, 1073741824)),
    Nat.add(U32.to_nat(1073741824), U32.to_nat(1073741824)),
    Equal.cong(U32, Nat, x => U32.to_nat(x), 2147483648,
      U32.add(1073741824, 1073741824), e),
    FU.FU.u32_add_nat(1073741824, 1073741824, {==}, {==}))

def SP.add_lt31_of_lt30(+a: U32, +b: U32,
    +ha: {U32.is_lt(a, 1073741824) == True{} : Bool},
    +hb: {U32.is_lt(b, 1073741824) == True{} : Bool}) ->
  {U32.is_lt(U32.add(a, b), 2147483648) == True{} : Bool}:
  +hadd : {U32.to_nat(U32.add(a, b))
           == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat} =
    GL.GL.add_nat(a, b, ha, hb)
  +h1 : {Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)),
            Nat.add(U32.to_nat(1073741824), U32.to_nat(b))) == True{} : Bool} =
    SP.nat_lt_add_r(U32.to_nat(a), U32.to_nat(1073741824), U32.to_nat(b),
      SP.nat_lt_of_u32(a, 1073741824, ha))
  +h2 : {Nat.is_lt(Nat.add(U32.to_nat(1073741824), U32.to_nat(b)),
            Nat.add(U32.to_nat(1073741824), U32.to_nat(1073741824))) == True{} : Bool} =
    FT.FT.nat_lt_add_l(U32.to_nat(b), U32.to_nat(1073741824),
      U32.to_nat(1073741824), SP.nat_lt_of_u32(b, 1073741824, hb))
  +hsum : {Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)),
              U32.to_nat(2147483648)) == True{} : Bool} =
    SP.nat_lt_eq_r(Nat.add(U32.to_nat(a), U32.to_nat(b)),
      Nat.add(U32.to_nat(1073741824), U32.to_nat(1073741824)),
      U32.to_nat(2147483648),
      Equal.sym(Nat, U32.to_nat(2147483648),
        Nat.add(U32.to_nat(1073741824), U32.to_nat(1073741824)), SP.two31_nat()),
      SP.nat_lt_trans(
        Nat.add(U32.to_nat(a), U32.to_nat(b)),
        Nat.add(U32.to_nat(1073741824), U32.to_nat(b)),
        Nat.add(U32.to_nat(1073741824), U32.to_nat(1073741824)), h1, h2))
  SP.u32_lt_of_nat(U32.add(a, b), 2147483648,
    SP.nat_lt_eq_l(Nat.add(U32.to_nat(a), U32.to_nat(b)),
      U32.to_nat(U32.add(a, b)), U32.to_nat(2147483648),
      Equal.sym(Nat, U32.to_nat(U32.add(a, b)),
        Nat.add(U32.to_nat(a), U32.to_nat(b)), hadd), hsum))

def SP.u32_from_nat_to_nat(+m: Nat, +k: Nat, +b: U32,
    +hm: {Nat.is_lt(m, 32n) == True{} : Bool},
    +hlt: {Nat.is_lt(k, U32.to_nat(b)) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(m, b) == True{} : Bool}) ->
  {U32.to_nat(U32.from_nat(k)) == k : Nat}:
  +hkp : {Nat.is_lt(k, FT.FT.pow2(m)) == True{} : Bool} =
    SP.nat_lt_trans(k, U32.to_nat(b), FT.FT.pow2(m), hlt,
      FT.FT.u32_to_nat_zero_from(m, b, hzb))
  FT.FT.u32_to_nat_from_nat(m, k, hm, hkp)

def SP.from_nat_to_nat_256(+k: Nat,
    +hlt: {Nat.is_lt(k, U32.to_nat(256)) == True{} : Bool}) ->
  {U32.to_nat(U32.from_nat(k)) == k : Nat}:
  SP.u32_from_nat_to_nat(9n, k, 256, {==}, hlt, {==})

def SP.from_nat_lt_u32(+m: Nat, +k: Nat, +b: U32,
    +hm: {Nat.is_lt(m, 32n) == True{} : Bool},
    +hlt: {Nat.is_lt(k, U32.to_nat(b)) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(m, b) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(k), b) == True{} : Bool}:
  +eq : {U32.to_nat(U32.from_nat(k)) == k : Nat} =
    SP.u32_from_nat_to_nat(m, k, b, hm, hlt, hzb)
  SP.u32_lt_of_nat(U32.from_nat(k), b,
    SP.nat_lt_eq_l(k, U32.to_nat(U32.from_nat(k)), U32.to_nat(b),
      Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, eq), hlt))

def SP.from_nat_of_u32(+m: Nat, +u: U32,
    +hm: {Nat.is_lt(m, 32n) == True{} : Bool},
    +hz: {Arr.Arr.u32_zero_from(m, u) == True{} : Bool}) ->
  {U32.from_nat(U32.to_nat(u)) == u : U32}:
  +hkp : {Nat.is_lt(U32.to_nat(u), FT.FT.pow2(m)) == True{} : Bool} =
    FT.FT.u32_to_nat_zero_from(m, u, hz)
  SP.u32_eq_of_to_nat_eq(U32.from_nat(U32.to_nat(u)), u,
    FT.FT.u32_to_nat_from_nat(m, U32.to_nat(u), hm, hkp))

# ---------------------------------------------------------------------------
# Layout geometry for the partition regions
# ---------------------------------------------------------------------------

# Regions in order:
#   fb [0, off_z1) ... sets [off_sets, off_cnt)
#   cnt [off_cnt, off_off)
#   off [off_off, off_h1)
#   cur [off_h1, off_h2)
#   ne  [off_h2, off_ent)
#   ent [off_ent, off_plb)
#   ... qgen [off_qgen, off_prof) ... total_size

def SP.off_ent_le_qgen(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_plb(c, gg)),
             U32.to_nat(G.off_qgen(c, gg))) == True{} : Bool}:
  +h1 : {Nat.is_le(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_cmk(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_plb(c, gg), U32.mul(G.depths(), G.entn()), G.off_cmk(c, gg), GL.GL.off_plb_nat(c, gg, hlay))
  +h2 : {Nat.is_le(U32.to_nat(G.off_cmk(c, gg)), U32.to_nat(G.off_flg(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_cmk(c, gg), U32.mul(G.depths(), G.entn()), G.off_flg(c, gg), GL.GL.off_cmk_nat(c, gg, hlay))
  +h3 : {Nat.is_le(U32.to_nat(G.off_flg(c, gg)), U32.to_nat(G.off_p1t(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_flg(c, gg), U32.mul(G.depths(), G.entn()), G.off_p1t(c, gg), GL.GL.off_flg_nat(c, gg, hlay))
  +h4 : {Nat.is_le(U32.to_nat(G.off_p1t(c, gg)), U32.to_nat(G.off_p2t(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_p1t(c, gg), U32.mul(G.depths(), U32.mul(c, 3)), G.off_p2t(c, gg), GL.GL.off_p1t_nat(c, gg, hlay))
  +h5 : {Nat.is_le(U32.to_nat(G.off_p2t(c, gg)), U32.to_nat(G.off_sset(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_p2t(c, gg), U32.mul(G.depths(), U32.mul(gg, 3)), G.off_sset(c, gg), GL.GL.off_p2t_nat(c, gg, hlay))
  +h6 : {Nat.is_le(U32.to_nat(G.off_sset(c, gg)), U32.to_nat(G.off_gset(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_sset(c, gg), U32.mul(G.depths(), gg), G.off_gset(c, gg), GL.GL.off_sset_nat(c, gg, hlay))
  +h7 : {Nat.is_le(U32.to_nat(G.off_gset(c, gg)), U32.to_nat(G.off_gstk(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_gset(c, gg), G.gset_size(c), G.off_gstk(c, gg), GL.GL.off_gset_nat(c, gg, hlay))
  +h8 : {Nat.is_le(U32.to_nat(G.off_gstk(c, gg)), U32.to_nat(G.off_qcnt(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_gstk(c, gg), G.gstk_size(), G.off_qcnt(c, gg), GL.GL.off_gstk_nat(c, gg, hlay))
  +h9 : {Nat.is_le(U32.to_nat(G.off_qcnt(c, gg)), U32.to_nat(G.off_qgen(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_qcnt(c, gg), 256, G.off_qgen(c, gg), GL.GL.off_qcnt_nat(c, gg, hlay))
  +a1 : {Nat.is_le(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_flg(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_cmk(c, gg)), U32.to_nat(G.off_flg(c, gg)), h1, h2)
  +a2 : {Nat.is_le(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_p1t(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_flg(c, gg)), U32.to_nat(G.off_p1t(c, gg)), a1, h3)
  +a3 : {Nat.is_le(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_p2t(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_p1t(c, gg)), U32.to_nat(G.off_p2t(c, gg)), a2, h4)
  +a4 : {Nat.is_le(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_sset(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_p2t(c, gg)), U32.to_nat(G.off_sset(c, gg)), a3, h5)
  +a5 : {Nat.is_le(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_gset(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_sset(c, gg)), U32.to_nat(G.off_gset(c, gg)), a4, h6)
  +a6 : {Nat.is_le(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_gstk(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_gset(c, gg)), U32.to_nat(G.off_gstk(c, gg)), a5, h7)
  +a7 : {Nat.is_le(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_qcnt(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_gstk(c, gg)), U32.to_nat(G.off_qcnt(c, gg)), a6, h8)
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_qcnt(c, gg)), U32.to_nat(G.off_qgen(c, gg)), a7, h9)

def SP.off_prof_le_total(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_prof(c, gg)),
             U32.to_nat(G.total_size(c, gg))) == True{} : Bool}:
  +h1 : {Nat.is_le(U32.to_nat(G.off_prof(c, gg)), U32.to_nat(G.off_mtab(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_prof(c, gg), G.prof_size(), G.off_mtab(c, gg), GL.GL.off_prof_nat(c, gg, hlay))
  +h2 : {Nat.is_le(U32.to_nat(G.off_mtab(c, gg)), U32.to_nat(G.off_greedy(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_mtab(c, gg), G.mtab_size(), G.off_greedy(c, gg), GL.GL.off_mtab_nat(c, gg, hlay))
  +h3 : {Nat.is_le(U32.to_nat(G.off_greedy(c, gg)), U32.to_nat(G.off_wit(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_greedy(c, gg), G.greedy_size(c), G.off_wit(c, gg), GL.GL.off_greedy_nat(c, gg, hlay))
  +h4 : {Nat.is_le(U32.to_nat(G.off_wit(c, gg)), U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_wit(c, gg), G.wit_size(c), G.total_size(c, gg), GL.GL.off_wit_nat(c, gg, hlay))
  +a1 : {Nat.is_le(U32.to_nat(G.off_prof(c, gg)), U32.to_nat(G.off_greedy(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_prof(c, gg)), U32.to_nat(G.off_mtab(c, gg)), U32.to_nat(G.off_greedy(c, gg)), h1, h2)
  +a2 : {Nat.is_le(U32.to_nat(G.off_prof(c, gg)), U32.to_nat(G.off_wit(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_prof(c, gg)), U32.to_nat(G.off_greedy(c, gg)), U32.to_nat(G.off_wit(c, gg)), a1, h3)
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_prof(c, gg)), U32.to_nat(G.off_wit(c, gg)), U32.to_nat(G.total_size(c, gg)), a2, h4)

def SP.off_plb_le_total(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_plb(c, gg)),
             U32.to_nat(G.total_size(c, gg))) == True{} : Bool}:
  +h1 : {Nat.is_le(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_qgen(c, gg))) == True{} : Bool} =
    SP.off_ent_le_qgen(c, gg, hlay)
  +h2 : {Nat.is_le(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(G.off_prof(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_qgen(c, gg), 768, G.off_prof(c, gg), GL.GL.off_qgen_nat(c, gg, hlay))
  +h3 : {Nat.is_le(U32.to_nat(G.off_prof(c, gg)), U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
    SP.off_prof_le_total(c, gg, hlay)
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_prof(c, gg)),
    U32.to_nat(G.total_size(c, gg)),
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_qgen(c, gg)),
      U32.to_nat(G.off_prof(c, gg)), h1, h2),
    h3)

# Generic block-of-256 arithmetic: for `dep < 128`, `k < 256`,
# `off + dep * 256` and `(off + dep * 256) + k` do not wrap and stay inside
# `[off, off + depths * 256)`.
def SP.dep256_nat(+dep: U32,
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool}) ->
  {U32.to_nat(U32.mul(dep, 256))
   == Nat.mul(U32.to_nat(dep), U32.to_nat(256)) : Nat}:
  +hz : {Arr.Arr.u32_zero_from(7n, dep) == True{} : Bool} =
    SP.u32_zero_from_of_lt_pow2(7n, dep, {==}, hdep)
  FM.FM.u32_mul_nat(dep, 256, 7n, 9n, hz, {==}, {==})

def SP.dep256_lt(+dep: U32,
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool}) ->
  {U32.is_lt(U32.mul(dep, 256), U32.mul(G.depths(), 256)) == True{} : Bool}:
  +e1 : {U32.to_nat(U32.mul(dep, 256))
         == Nat.mul(U32.to_nat(dep), U32.to_nat(256)) : Nat} =
    SP.dep256_nat(dep, hdep)
  +e2 : {U32.to_nat(U32.mul(G.depths(), 256))
         == Nat.mul(U32.to_nat(G.depths()), U32.to_nat(256)) : Nat} =
    FM.FM.u32_mul_nat(G.depths(), 256, 8n, 9n, {==}, {==}, {==})
  +h1 : {Nat.is_le(Nat.mul(1n+U32.to_nat(dep), U32.to_nat(256)),
                   Nat.mul(U32.to_nat(G.depths()), U32.to_nat(256))) == True{} : Bool} =
    CB.CB.is_le_mul_l(1n+U32.to_nat(dep), U32.to_nat(G.depths()), U32.to_nat(256),
      SP.nat_succ_le_of_lt(U32.to_nat(dep), U32.to_nat(G.depths()),
        SP.nat_lt_of_u32(dep, G.depths(), hdep)))
  +h0 : {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), 0n),
                   Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(256))) == True{} : Bool} =
    FT.FT.nat_lt_add_l(0n, U32.to_nat(256), Nat.mul(U32.to_nat(dep), U32.to_nat(256)), {==})
  +h0a : {Nat.is_lt(Nat.mul(U32.to_nat(dep), U32.to_nat(256)),
                    Nat.mul(1n+U32.to_nat(dep), U32.to_nat(256))) == True{} : Bool} =
    SP.nat_lt_eq_r(Nat.mul(U32.to_nat(dep), U32.to_nat(256)),
      Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(256)),
      Nat.mul(1n+U32.to_nat(dep), U32.to_nat(256)),
      NatProof.NatPrf.add_comm(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(256)),
      SP.nat_lt_eq_l(Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), 0n),
        Nat.mul(U32.to_nat(dep), U32.to_nat(256)),
        Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(256)),
        NatProof.NatPrf.add_zero(Nat.mul(U32.to_nat(dep), U32.to_nat(256))), h0))
  +hlt : {Nat.is_lt(Nat.mul(U32.to_nat(dep), U32.to_nat(256)),
                    Nat.mul(U32.to_nat(G.depths()), U32.to_nat(256))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(
      Nat.mul(U32.to_nat(dep), U32.to_nat(256)),
      Nat.mul(1n+U32.to_nat(dep), U32.to_nat(256)),
      Nat.mul(U32.to_nat(G.depths()), U32.to_nat(256)), h0a, h1)
  SP.u32_lt_of_nat(U32.mul(dep, 256), U32.mul(G.depths(), 256),
    SP.nat_lt_eq_r(U32.to_nat(U32.mul(dep, 256)),
      Nat.mul(U32.to_nat(G.depths()), U32.to_nat(256)),
      U32.to_nat(U32.mul(G.depths(), 256)),
      Equal.sym(Nat, U32.to_nat(U32.mul(G.depths(), 256)),
        Nat.mul(U32.to_nat(G.depths()), U32.to_nat(256)), e2),
      SP.nat_lt_eq_l(Nat.mul(U32.to_nat(dep), U32.to_nat(256)),
        U32.to_nat(U32.mul(dep, 256)),
        Nat.mul(U32.to_nat(G.depths()), U32.to_nat(256)),
        Equal.sym(Nat, U32.to_nat(U32.mul(dep, 256)),
          Nat.mul(U32.to_nat(dep), U32.to_nat(256)), e1), hlt)))

def SP.dep256_add_k_lt(+dep: U32, +k: U32,
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(U32.to_nat(U32.mul(dep, 256)), U32.to_nat(k)),
             U32.to_nat(U32.mul(G.depths(), 256))) == True{} : Bool}:
  +e1 : {U32.to_nat(U32.mul(dep, 256))
         == Nat.mul(U32.to_nat(dep), U32.to_nat(256)) : Nat} =
    SP.dep256_nat(dep, hdep)
  +e2 : {U32.to_nat(U32.mul(G.depths(), 256))
         == Nat.mul(U32.to_nat(G.depths()), U32.to_nat(256)) : Nat} =
    FM.FM.u32_mul_nat(G.depths(), 256, 8n, 9n, {==}, {==}, {==})
  +h1 : {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(k)),
                   Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(256))) == True{} : Bool} =
    FT.FT.nat_lt_add_l(U32.to_nat(k), U32.to_nat(256),
      Nat.mul(U32.to_nat(dep), U32.to_nat(256)), SP.nat_lt_of_u32(k, 256, hk))
  +h2 : {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(k)),
                   Nat.mul(1n+U32.to_nat(dep), U32.to_nat(256))) == True{} : Bool} =
    SP.nat_lt_eq_r(Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(k)),
      Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(256)),
      Nat.mul(1n+U32.to_nat(dep), U32.to_nat(256)),
      NatProof.NatPrf.add_comm(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(256)), h1)
  +h3 : {Nat.is_le(Nat.mul(1n+U32.to_nat(dep), U32.to_nat(256)),
                   Nat.mul(U32.to_nat(G.depths()), U32.to_nat(256))) == True{} : Bool} =
    CB.CB.is_le_mul_l(1n+U32.to_nat(dep), U32.to_nat(G.depths()), U32.to_nat(256),
      SP.nat_succ_le_of_lt(U32.to_nat(dep), U32.to_nat(G.depths()),
        SP.nat_lt_of_u32(dep, G.depths(), hdep)))
  +h4 : {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(k)),
                   U32.to_nat(U32.mul(G.depths(), 256))) == True{} : Bool} =
    SP.nat_lt_eq_r(Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(k)),
      Nat.mul(U32.to_nat(G.depths()), U32.to_nat(256)),
      U32.to_nat(U32.mul(G.depths(), 256)),
      Equal.sym(Nat, U32.to_nat(U32.mul(G.depths(), 256)),
        Nat.mul(U32.to_nat(G.depths()), U32.to_nat(256)), e2),
      NatProof.Nat.is_lt_le_trans(
        Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(k)),
        Nat.mul(1n+U32.to_nat(dep), U32.to_nat(256)),
        Nat.mul(U32.to_nat(G.depths()), U32.to_nat(256)), h2, h3))
  SP.nat_lt_eq_l(Nat.add(Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(k)),
    Nat.add(U32.to_nat(U32.mul(dep, 256)), U32.to_nat(k)),
    U32.to_nat(U32.mul(G.depths(), 256)),
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(k)),
      Nat.mul(U32.to_nat(dep), U32.to_nat(256)), U32.to_nat(U32.mul(dep, 256)),
      Equal.sym(Nat, U32.to_nat(U32.mul(dep, 256)),
        Nat.mul(U32.to_nat(dep), U32.to_nat(256)), e1)), h4)

# Generic cell inside a 256-stride per-depth region `[off, next_off)` where
# `to_nat(next_off) == to_nat(off) + to_nat(size)` and `depths * 256 <= size`.
def SP.cell256_add_nat(+off: U32, +dep: U32, +k: U32,
    +hoff: {U32.is_lt(off, 1073741824) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  {U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k))
   == Nat.add(U32.to_nat(U32.add(off, U32.mul(dep, 256))), U32.to_nat(k)) : Nat}:
  +hdlt : {U32.is_lt(U32.mul(dep, 256), 1073741824) == True{} : Bool} =
    SP.u32_lt_trans(U32.mul(dep, 256), U32.mul(G.depths(), 256), 1073741824,
      SP.dep256_lt(dep, hdep), {==})
  +hbase : {U32.is_lt(U32.add(off, U32.mul(dep, 256)), 2147483648) == True{} : Bool} =
    SP.add_lt31_of_lt30(off, U32.mul(dep, 256), hoff, hdlt)
  +hk31 : {U32.is_lt(k, 2147483648) == True{} : Bool} =
    SP.u32_lt_trans(k, 256, 2147483648, hk, {==})
  FU.FU.u32_add_nat(U32.add(off, U32.mul(dep, 256)), k, hbase, hk31)

def SP.cell256_bounds(+off: U32, +size: U32, +next_off: U32, +dep: U32, +k: U32,
    +hoff: {U32.is_lt(off, 1073741824) == True{} : Bool},
    +hnext: {U32.to_nat(next_off) == Nat.add(U32.to_nat(off), U32.to_nat(size)) : Nat},
    +hsz: {Nat.is_le(U32.to_nat(U32.mul(G.depths(), 256)), U32.to_nat(size)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {Nat.is_le(U32.to_nat(off), U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k)), U32.to_nat(next_off)) == True{} : Bool}>:
  +hdlt : {U32.is_lt(U32.mul(dep, 256), 1073741824) == True{} : Bool} =
    SP.u32_lt_trans(U32.mul(dep, 256), U32.mul(G.depths(), 256), 1073741824,
      SP.dep256_lt(dep, hdep), {==})
  +e1 : {U32.to_nat(U32.add(off, U32.mul(dep, 256)))
         == Nat.add(U32.to_nat(off), U32.to_nat(U32.mul(dep, 256))) : Nat} =
    GL.GL.add_nat(off, U32.mul(dep, 256), hoff, hdlt)
  +e2 : {U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k))
         == Nat.add(U32.to_nat(U32.add(off, U32.mul(dep, 256))), U32.to_nat(k)) : Nat} =
    SP.cell256_add_nat(off, dep, k, hoff, hdep, hk)
  +efull : {U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k))
            == Nat.add(U32.to_nat(off), Nat.add(U32.to_nat(U32.mul(dep, 256)), U32.to_nat(k))) : Nat} =
    Equal.trans(Nat,
      U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k)),
      Nat.add(Nat.add(U32.to_nat(off), U32.to_nat(U32.mul(dep, 256))), U32.to_nat(k)),
      Nat.add(U32.to_nat(off), Nat.add(U32.to_nat(U32.mul(dep, 256)), U32.to_nat(k))),
      Equal.trans(Nat,
        U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k)),
        Nat.add(U32.to_nat(U32.add(off, U32.mul(dep, 256))), U32.to_nat(k)),
        Nat.add(Nat.add(U32.to_nat(off), U32.to_nat(U32.mul(dep, 256))), U32.to_nat(k)),
        e2,
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(k)),
          U32.to_nat(U32.add(off, U32.mul(dep, 256))),
          Nat.add(U32.to_nat(off), U32.to_nat(U32.mul(dep, 256))), e1)),
      NatProof.NatPrf.add_assoc(U32.to_nat(off), U32.to_nat(U32.mul(dep, 256)), U32.to_nat(k)))
  +hlo : {Nat.is_le(U32.to_nat(off), U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(U32.to_nat(off),
      Nat.add(U32.to_nat(off), Nat.add(U32.to_nat(U32.mul(dep, 256)), U32.to_nat(k))),
      U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k)),
      Equal.sym(Nat, U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k)),
        Nat.add(U32.to_nat(off), Nat.add(U32.to_nat(U32.mul(dep, 256)), U32.to_nat(k))), efull),
      FT.FT.nat_le_add_l(U32.to_nat(off), Nat.add(U32.to_nat(U32.mul(dep, 256)), U32.to_nat(k))))
  +hlt_in : {Nat.is_lt(Nat.add(U32.to_nat(U32.mul(dep, 256)), U32.to_nat(k)),
                       U32.to_nat(size)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(
      Nat.add(U32.to_nat(U32.mul(dep, 256)), U32.to_nat(k)),
      U32.to_nat(U32.mul(G.depths(), 256)),
      U32.to_nat(size),
      SP.dep256_add_k_lt(dep, k, hdep, hk), hsz)
  +hhi : {Nat.is_lt(U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k)),
                    U32.to_nat(next_off)) == True{} : Bool} =
    SP.nat_lt_eq_r(U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k)),
      Nat.add(U32.to_nat(off), U32.to_nat(size)), U32.to_nat(next_off),
      Equal.sym(Nat, U32.to_nat(next_off), Nat.add(U32.to_nat(off), U32.to_nat(size)), hnext),
      SP.nat_lt_eq_l(
        Nat.add(U32.to_nat(off), Nat.add(U32.to_nat(U32.mul(dep, 256)), U32.to_nat(k))),
        U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k)),
        Nat.add(U32.to_nat(off), U32.to_nat(size)),
        Equal.sym(Nat, U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), k)),
          Nat.add(U32.to_nat(off), Nat.add(U32.to_nat(U32.mul(dep, 256)), U32.to_nat(k))), efull),
        FT.FT.nat_lt_add_l(Nat.add(U32.to_nat(U32.mul(dep, 256)), U32.to_nat(k)),
          U32.to_nat(size), U32.to_nat(off), hlt_in)))
  Arr.DPair{hlo, hhi}

# Specific instantiations for cnt, off, cur, ne, ent.
def SP.cnt_bounds(+dep: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool}>:
  SP.cell256_bounds(G.off_cnt(c, gg), U32.mul(G.depths(), 256), G.off_off(c, gg), dep, k,
    GL.GL.off_cnt_lt(c, gg, hlay), GL.GL.off_cnt_nat(c, gg, hlay),
    NatProof.Nat.is_le_refl(U32.to_nat(U32.mul(G.depths(), 256))), hdep, hk)

def SP.off_bounds(+dep: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {Nat.is_le(U32.to_nat(G.off_off(c, gg)), U32.to_nat(U32.add(S.off_at(dep, c, gg), k))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.off_at(dep, c, gg), k)), U32.to_nat(G.off_h1(c, gg))) == True{} : Bool}>:
  SP.cell256_bounds(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), dep, k,
    GL.GL.off_off_lt(c, gg, hlay), GL.GL.off_off_nat(c, gg, hlay),
    NatProof.Nat.is_le_refl(U32.to_nat(U32.mul(G.depths(), 256))), hdep, hk)

def SP.cur_bounds(+dep: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {Nat.is_le(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), k))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), k)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool}>:
  SP.cell256_bounds(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), dep, k,
    GL.GL.off_h1_lt(c, gg, hlay), GL.GL.off_h1_nat(c, gg, hlay),
    NatProof.Nat.is_le_refl(U32.to_nat(U32.mul(G.depths(), 256))), hdep, hk)

def SP.ne_bounds(+dep: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(U32.add(S.ne_at(dep, c, gg), k))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.ne_at(dep, c, gg), k)), U32.to_nat(G.off_ent(c, gg))) == True{} : Bool}>:
  SP.cell256_bounds(G.off_h2(c, gg), U32.mul(G.depths(), 256), G.off_ent(c, gg), dep, k,
    GL.GL.off_h2_lt(c, gg, hlay), GL.GL.off_h2_nat(c, gg, hlay),
    NatProof.Nat.is_le_refl(U32.to_nat(U32.mul(G.depths(), 256))), hdep, hk)

def SP.depths_256_le_entn() ->
  {Nat.is_le(U32.to_nat(U32.mul(G.depths(), 256)),
             U32.to_nat(U32.mul(G.depths(), G.entn()))) == True{} : Bool}:
  SP.nat_le_of_u32(U32.mul(G.depths(), 256), U32.mul(G.depths(), G.entn()), {==})

def SP.ent_bounds(+dep: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {Nat.is_le(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(U32.add(S.ent_at(dep, c, gg), k))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.ent_at(dep, c, gg), k)), U32.to_nat(G.off_plb(c, gg))) == True{} : Bool}>:
  SP.cell256_bounds(G.off_ent(c, gg), U32.mul(G.depths(), G.entn()), G.off_plb(c, gg), dep, k,
    GL.GL.off_ent_lt(c, gg, hlay), GL.GL.off_ent_nat(c, gg, hlay),
    SP.depths_256_le_entn(), hdep, hk)

# Every region offset up to `off_plb` is `<= total_size`.
def SP.off_ent_le_total(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(G.total_size(c, gg))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(G.off_plb(c, gg)),
    U32.to_nat(G.total_size(c, gg)),
    GL.GL.le_next(G.off_ent(c, gg), U32.mul(G.depths(), G.entn()), G.off_plb(c, gg), GL.GL.off_ent_nat(c, gg, hlay)),
    SP.off_plb_le_total(c, gg, hlay))

def SP.off_h2_le_total(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(G.total_size(c, gg))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(G.off_ent(c, gg)),
    U32.to_nat(G.total_size(c, gg)),
    GL.GL.le_next(G.off_h2(c, gg), U32.mul(G.depths(), 256), G.off_ent(c, gg), GL.GL.off_h2_nat(c, gg, hlay)),
    SP.off_ent_le_total(c, gg, hlay))

def SP.off_h1_le_total(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(G.total_size(c, gg))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(G.off_h2(c, gg)),
    U32.to_nat(G.total_size(c, gg)),
    GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay)),
    SP.off_h2_le_total(c, gg, hlay))

def SP.off_off_le_total(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.total_size(c, gg))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h1(c, gg)),
    U32.to_nat(G.total_size(c, gg)),
    GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay)),
    SP.off_h1_le_total(c, gg, hlay))

def SP.zf_of_lt_total(+d: Nat, +c: U32, +gg: U32, +idx: U32,
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hlt: {Nat.is_lt(U32.to_nat(idx), U32.to_nat(G.total_size(c, gg))) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool}:
  SP.u32_zf_of_lt_nat(d, idx, G.total_size(c, gg), hlt,
    SP.u32_zero_from_of_lt_pow2(d, G.total_size(c, gg), hdlt, hfit))

def SP.dfst(-A: Data, -B: Data, +p: Arr.Arr.DPair<A, B>) -> A:
  match p:
    case Arr.DPair{+a, _}:
      a

def SP.dsnd(-A: Data, -B: Data, +p: Arr.Arr.DPair<A, B>) -> B:
  match p:
    case Arr.DPair{_, +b}:
      b

def SP.cnt_zf(+d: Nat, +dep: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, U32.add(S.cnt_at(dep, c, gg), k)) == True{} : Bool}:
  +hhi = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
    SP.cnt_bounds(dep, c, gg, k, hlay, hdep, hk))
  SP.zf_of_lt_total(d, c, gg, U32.add(S.cnt_at(dep, c, gg), k), hdlt, hfit,
    NatProof.Nat.is_lt_le_trans(
      U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k)), U32.to_nat(G.off_off(c, gg)),
      U32.to_nat(G.total_size(c, gg)), hhi, SP.off_off_le_total(c, gg, hlay)))

def SP.off_zf(+d: Nat, +dep: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, U32.add(S.off_at(dep, c, gg), k)) == True{} : Bool}:
  +hhi = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_off(c, gg)), U32.to_nat(U32.add(S.off_at(dep, c, gg), k))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.off_at(dep, c, gg), k)), U32.to_nat(G.off_h1(c, gg))) == True{} : Bool},
    SP.off_bounds(dep, c, gg, k, hlay, hdep, hk))
  SP.zf_of_lt_total(d, c, gg, U32.add(S.off_at(dep, c, gg), k), hdlt, hfit,
    NatProof.Nat.is_lt_le_trans(
      U32.to_nat(U32.add(S.off_at(dep, c, gg), k)), U32.to_nat(G.off_h1(c, gg)),
      U32.to_nat(G.total_size(c, gg)), hhi, SP.off_h1_le_total(c, gg, hlay)))

def SP.cur_zf(+d: Nat, +dep: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, U32.add(S.cur_at(dep, c, gg), k)) == True{} : Bool}:
  +hhi = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), k))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), k)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool},
    SP.cur_bounds(dep, c, gg, k, hlay, hdep, hk))
  SP.zf_of_lt_total(d, c, gg, U32.add(S.cur_at(dep, c, gg), k), hdlt, hfit,
    NatProof.Nat.is_lt_le_trans(
      U32.to_nat(U32.add(S.cur_at(dep, c, gg), k)), U32.to_nat(G.off_h2(c, gg)),
      U32.to_nat(G.total_size(c, gg)), hhi, SP.off_h2_le_total(c, gg, hlay)))

def SP.ent_zf(+d: Nat, +dep: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, U32.add(S.ent_at(dep, c, gg), k)) == True{} : Bool}:
  +hhi = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(U32.add(S.ent_at(dep, c, gg), k))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.ent_at(dep, c, gg), k)), U32.to_nat(G.off_plb(c, gg))) == True{} : Bool},
    SP.ent_bounds(dep, c, gg, k, hlay, hdep, hk))
  SP.zf_of_lt_total(d, c, gg, U32.add(S.ent_at(dep, c, gg), k), hdlt, hfit,
    NatProof.Nat.is_lt_le_trans(
      U32.to_nat(U32.add(S.ent_at(dep, c, gg), k)), U32.to_nat(G.off_plb(c, gg)),
      U32.to_nat(G.total_size(c, gg)), hhi, SP.off_plb_le_total(c, gg, hlay)))

# Same-block distinctness: `off + dep*256 + k1 != off + dep*256 + k2` when `k1 != k2`.
def SP.cell256_ne_of_ne(+off: U32, +dep: U32, +k1: U32, +k2: U32,
    +hoff: {U32.is_lt(off, 1073741824) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk1: {U32.is_lt(k1, 256) == True{} : Bool},
    +hk2: {U32.is_lt(k2, 256) == True{} : Bool},
    +hne: {U32.is_eq(k1, k2) == False{} : Bool}) ->
  {U32.is_eq(U32.add(U32.add(off, U32.mul(dep, 256)), k1),
             U32.add(U32.add(off, U32.mul(dep, 256)), k2)) == False{} : Bool}:
  +base = U32.add(off, U32.mul(dep, 256))
  +e1 : {U32.to_nat(U32.add(base, k1)) == Nat.add(U32.to_nat(base), U32.to_nat(k1)) : Nat} =
    SP.cell256_add_nat(off, dep, k1, hoff, hdep, hk1)
  +e2 : {U32.to_nat(U32.add(base, k2)) == Nat.add(U32.to_nat(base), U32.to_nat(k2)) : Nat} =
    SP.cell256_add_nat(off, dep, k2, hoff, hdep, hk2)
  +h1 : {Nat.is_eq(Nat.add(U32.to_nat(base), U32.to_nat(k1)),
                   Nat.add(U32.to_nat(base), U32.to_nat(k2)))
         == Nat.is_eq(U32.to_nat(k1), U32.to_nat(k2)) : Bool} =
    SP.nat_is_eq_add_l(U32.to_nat(base), U32.to_nat(k1), U32.to_nat(k2))
  +h2 : {Nat.is_eq(U32.to_nat(k1), U32.to_nat(k2)) == False{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(k1), U32.to_nat(k2)), U32.is_eq(k1, k2),
      False{}, Equal.sym(Bool, U32.is_eq(k1, k2),
        Nat.is_eq(U32.to_nat(k1), U32.to_nat(k2)), FU.FU.u32_is_eq_nat(k1, k2)), hne)
  Equal.trans(Bool,
    U32.is_eq(U32.add(base, k1), U32.add(base, k2)),
    Nat.is_eq(U32.to_nat(U32.add(base, k1)), U32.to_nat(U32.add(base, k2))),
    False{},
    FU.FU.u32_is_eq_nat(U32.add(base, k1), U32.add(base, k2)),
    Equal.trans(Bool,
      Nat.is_eq(U32.to_nat(U32.add(base, k1)), U32.to_nat(U32.add(base, k2))),
      Nat.is_eq(Nat.add(U32.to_nat(base), U32.to_nat(k1)),
                Nat.add(U32.to_nat(base), U32.to_nat(k2))),
      False{},
      Equal.trans(Bool,
        Nat.is_eq(U32.to_nat(U32.add(base, k1)), U32.to_nat(U32.add(base, k2))),
        Nat.is_eq(Nat.add(U32.to_nat(base), U32.to_nat(k1)), U32.to_nat(U32.add(base, k2))),
        Nat.is_eq(Nat.add(U32.to_nat(base), U32.to_nat(k1)),
                  Nat.add(U32.to_nat(base), U32.to_nat(k2))),
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, U32.to_nat(U32.add(base, k2))),
          U32.to_nat(U32.add(base, k1)), Nat.add(U32.to_nat(base), U32.to_nat(k1)), e1),
        Equal.cong(Nat, Bool, z => Nat.is_eq(Nat.add(U32.to_nat(base), U32.to_nat(k1)), z),
          U32.to_nat(U32.add(base, k2)), Nat.add(U32.to_nat(base), U32.to_nat(k2)), e2)),
      Equal.trans(Bool,
        Nat.is_eq(Nat.add(U32.to_nat(base), U32.to_nat(k1)),
                  Nat.add(U32.to_nat(base), U32.to_nat(k2))),
        Nat.is_eq(U32.to_nat(k1), U32.to_nat(k2)), False{}, h1, h2)))

# Disjointness from strict region order: `i < mid <= j` gives `i != j`.
def SP.ne_of_lt_le(+i: U32, +mid: Nat, +j: U32,
    +h1: {Nat.is_lt(U32.to_nat(i), mid) == True{} : Bool},
    +h2: {Nat.is_le(mid, U32.to_nat(j)) == True{} : Bool}) ->
  {U32.is_eq(i, j) == False{} : Bool}:
  GL.GL.ne_idx(i, j, NatProof.Nat.is_lt_le_trans(U32.to_nat(i), mid, U32.to_nat(j), h1, h2))

def SP.ne_of_le_gt(+i: U32, +mid: Nat, +j: U32,
    +h1: {Nat.is_lt(U32.to_nat(j), mid) == True{} : Bool},
    +h2: {Nat.is_le(mid, U32.to_nat(i)) == True{} : Bool}) ->
  {U32.is_eq(i, j) == False{} : Bool}:
  GL.GL.ne_idx_sym(i, j, NatProof.Nat.is_lt_le_trans(U32.to_nat(j), mid, U32.to_nat(i), h1, h2))

# ---------------------------------------------------------------------------
# Array read/write continuation combinators
# ---------------------------------------------------------------------------

def SP.read_use_go(-R: (Array<U32> & U32) -> Type, -a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    sub: Sigma<&1, &1, Array<U32> & U32, r => EV.EV.GetOk(a, i, r)>,
    k: @r: Array<U32> & U32 -> {r == Array.get(U32, a, i) : Array<U32> & U32} ->
       {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == m : EV.EV.Tr} ->
       {Arr.Arr.snd(Array<U32>, U32, r) == EV.EV.vget(m, i) : U32} -> R(r)) ->
  R(Array.get(U32, a, i)):
  (r, facts) = sub
  (+e0, f12) = facts
  (e1, e2) = f12
  +ev : {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == m : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r)),
      EV.EV.view(a), m, e1, evm)
  +eg : {Arr.Arr.snd(Array<U32>, U32, r) == EV.EV.vget(m, i) : U32} =
    Equal.trans(U32, Arr.Arr.snd(Array<U32>, U32, r),
      EV.EV.vget(EV.EV.view(a), i), EV.EV.vget(m, i), e2,
      Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, i), EV.EV.view(a), m, evm))
  %e0 : R(_)
  k(r, e0, ev, eg)

def SP.read_use(-R: (Array<U32> & U32) -> Type, a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @r: Array<U32> & U32 -> {r == Array.get(U32, a, i) : Array<U32> & U32} ->
       {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == m : EV.EV.Tr} ->
       {Arr.Arr.snd(Array<U32>, U32, r) == EV.EV.vget(m, i) : U32} -> R(r)) ->
  R(Array.get(U32, a, i)):
  SP.read_use_go(R, a, i, m, evm, EV.EV.get_ok(a, i), k)

def SP.set_use_go(-R: Array<U32> -> Type, -a: Array<U32>, +i: U32, +v: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    sub: Sigma<&1, &1, Array<U32>, b => EV.EV.SetOk(a, i, v, b)>,
    k: @b: Array<U32> -> {b == Array.set(U32, a, i, v) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} -> R(b)) ->
  R(Array.set(U32, a, i, v)):
  (b, facts) = sub
  (+eset, eview) = facts
  +eview2 : {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(b), EV.EV.vset(EV.EV.view(a), i, v),
      EV.EV.vset(m, i, v), eview,
      Equal.cong(EV.EV.Tr, EV.EV.Tr, z => EV.EV.vset(z, i, v),
        EV.EV.view(a), m, evm))
  %eset : R(_)
  k(b, eset, eview2)

def SP.set_use(-R: Array<U32> -> Type, a: Array<U32>, +i: U32, +v: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> {b == Array.set(U32, a, i, v) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} -> R(b)) ->
  R(Array.set(U32, a, i, v)):
  SP.set_use_go(R, a, i, v, m, evm, EV.EV.set_ok(a, i, v), k)

# ---------------------------------------------------------------------------
# List reader on the view
# ---------------------------------------------------------------------------

def SP.cells_from(+m: EV.EV.Tr, +base: U32, k: Nat, +j: Nat) -> +List<U32>:
  match k:
    case 0n:
      Nil{}
    case 1n+kp:
      EV.EV.vget(m, EP.EP.at(base, j)) <> SP.cells_from(m, base, kp, 1n+j)

def SP.cells(+m: EV.EV.Tr, +base: U32, +k: Nat) -> +List<U32>:
  SP.cells_from(m, base, k, 0n)

def SP.cells_from_ok(+m: EV.EV.Tr, +base: U32, k: Nat, +j: Nat) ->
  EP.EP.CellsFrom(m, base, j, SP.cells_from(m, base, k, j)):
  match k:
    case 0n:
      Unit{}
    case 1n+kp:
      ({==}, SP.cells_from_ok(m, base, kp, 1n+j))

def SP.cells_from_len(+m: EV.EV.Tr, +base: U32, k: Nat, +j: Nat) ->
  {List.length(&2, U32, SP.cells_from(m, base, k, j)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, U32, SP.cells_from(m, base, kp, 1n+j)), kp,
        SP.cells_from_len(m, base, kp, 1n+j))

# ---------------------------------------------------------------------------
# Part 2: `S.offsets` view mirror, prefix sums, postconditions and frame
# ---------------------------------------------------------------------------

# Pure view mirror of `S.offs_go`.
def SP.offsv(+fuel: Nat, +ph: U32, +j: U32, +t: U32, +dep: U32, +dst: U32,
    +cur: U32, +c: U32, +gg: U32, +gen: U32, +r: U32, +m: EV.EV.Tr,
    +v: U32) -> EV.EV.Tr:
  match fuel:
    case 0n:
      m
    case 1n+p2:
      match ph:
        case 8:
          +nb = S.ne_at(dep, c, gg)
          SP.offsv(p2, 0, j, t, dep, dst, cur, c, gg, v, r, m,
            EV.EV.vget(m, U32.add(nb, j)))
        case 0:
          +cb = S.cnt_at(dep, c, gg)
          SP.offsv(p2, 1, j, t, dep, dst, cur, c, gg, gen, v, m,
            EV.EV.vget(m, U32.add(cb, v)))
        case 1:
          +cb = S.cnt_at(dep, c, gg)
          +m2a = EV.EV.vset(m, U32.add(cb, r), 0)
          +ob = S.off_at(dep, c, gg)
          +ub = S.cur_at(dep, c, gg)
          +zb = S.ent_at(dep, c, gg)
          +m3 = EV.EV.vset(m2a, U32.add(ob, j), cur)
          +m4 = EV.EV.vset(m3, U32.add(zb, j), v)
          +m5 = EV.EV.vset(m4, U32.add(ub, r), cur)
          +j2 = U32.inc(j)
          +last = A.eq01(j2, t)
          +nb = S.ne_at(dep, c, gg)
          SP.offsv(p2, A.sel(last, 2, 0), j2, t, dep, U32.add(dst, v),
            U32.add(cur, v), c, gg, gen, r, m5,
            EV.EV.vget(m5, U32.add(nb, A.sel(last, 0, j2))))
        case _:
          m

def SP.offs_fuel(+t: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(t), 8n), 68n)

def SP.offsv_run(+t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +m: EV.EV.Tr) -> EV.EV.Tr:
  SP.offsv(SP.offs_fuel(t), 8, 0, t, dep, dst, dst, c, gg, 0, 0, m,
    EV.EV.vget(m, S.dirty(dep, c, gg)))

type SP.OffsPh is Data:
  OP8{}
  OP0{}
  OP1{}
  OP2{}

def SP.offs_ph_u32(ph: SP.OffsPh) -> U32:
  match ph:
    case OP8{}:
      8
    case OP0{}:
      0
    case OP1{}:
      1
    case OP2{}:
      2

def SP.offs_next_ph(eq: Bool) -> SP.OffsPh:
  match eq:
    case True{}:
      OP2{}
    case False{}:
      OP0{}

def SP.offs_sel_b01(eq: Bool) ->
  {A.sel(FA.FA.b01(eq), 2, 0) == SP.offs_ph_u32(SP.offs_next_ph(eq)) : U32}:
  match eq:
    case True{}:
      FA.FA.sel_true(2, 0)
    case False{}:
      FA.FA.sel_false(2, 0)

def SP.offs_sel_ph_eq(+j2: U32, +t: U32, eq: Bool,
    +eeq: {eq == U32.is_eq(j2, t) : Bool}) ->
  {A.sel(A.eq01(j2, t), 2, 0) == SP.offs_ph_u32(SP.offs_next_ph(eq)) : U32}:
  +e1 : {A.eq01(j2, t) == FA.FA.b01(eq) : U32} =
    Equal.trans(U32, A.eq01(j2, t), FA.FA.b01(U32.is_eq(j2, t)), FA.FA.b01(eq),
      FA.FA.eq01_eq(j2, t),
      Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_eq(j2, t), eq,
        Equal.sym(Bool, eq, U32.is_eq(j2, t), eeq)))
  Equal.trans(U32, A.sel(A.eq01(j2, t), 2, 0), A.sel(FA.FA.b01(eq), 2, 0),
    SP.offs_ph_u32(SP.offs_next_ph(eq)),
    Equal.cong(U32, U32, z => A.sel(z, 2, 0), A.eq01(j2, t), FA.FA.b01(eq), e1),
    SP.offs_sel_b01(eq))

def SP.offs_go_view(+fuel: Nat, +ph: SP.OffsPh, +j: U32, +t: U32, +dep: U32,
    +dst: U32, +cur: U32, +c: U32, +gg: U32, +gen: U32, +r: U32,
    p: Array<U32> & U32, +m: EV.EV.Tr, +v: U32,
    +evm: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, p)) == m : EV.EV.Tr},
    +evv: {Arr.Arr.snd(Array<U32>, U32, p) == v : U32}) ->
  {EV.EV.view(S.offs_go(fuel, SP.offs_ph_u32(ph), j, t, dep, dst, cur, c, gg, gen, r, p))
   == SP.offsv(fuel, SP.offs_ph_u32(ph), j, t, dep, dst, cur, c, gg, gen, r, m, v) : EV.EV.Tr}:
  match fuel:
    case 0n:
      (a2, _) = p
      evm
    case 1n+p2:
      match ph:
        case OP8{}:
          (a2, +val) = p
          +nb = S.ne_at(dep, c, gg)
          %evv :
            {EV.EV.view(S.offs_go(p2, 0, j, t, dep, dst, cur, c, gg, val, r,
               Array.get(U32, a2, U32.add(nb, j))))
             == SP.offsv(p2, 0, j, t, dep, dst, cur, c, gg, _, r, m,
                  EV.EV.vget(m, U32.add(nb, j))) : EV.EV.Tr}
          SP.read_use(
            q => {EV.EV.view(S.offs_go(p2, 0, j, t, dep, dst, cur, c, gg, val, r, q))
                  == SP.offsv(p2, 0, j, t, dep, dst, cur, c, gg, val, r, m,
                       EV.EV.vget(m, U32.add(nb, j))) : EV.EV.Tr},
            a2, U32.add(nb, j), m, evm,
            q => eq => ev => eg =>
              SP.offs_go_view(p2, OP0{}, j, t, dep, dst, cur, c, gg, val, r, q, m,
                EV.EV.vget(m, U32.add(nb, j)), ev, eg))
        case OP0{}:
          (a2, +val) = p
          +cb = S.cnt_at(dep, c, gg)
          %evv :
            {EV.EV.view(S.offs_go(p2, 1, j, t, dep, dst, cur, c, gg, gen, val,
               Array.get(U32, a2, U32.add(cb, val))))
             == SP.offsv(p2, 1, j, t, dep, dst, cur, c, gg, gen, _, m,
                  EV.EV.vget(m, U32.add(cb, _))) : EV.EV.Tr}
          SP.read_use(
            q => {EV.EV.view(S.offs_go(p2, 1, j, t, dep, dst, cur, c, gg, gen, val, q))
                  == SP.offsv(p2, 1, j, t, dep, dst, cur, c, gg, gen, val, m,
                       EV.EV.vget(m, U32.add(cb, val))) : EV.EV.Tr},
            a2, U32.add(cb, val), m, evm,
            q => eq => ev => eg =>
              SP.offs_go_view(p2, OP1{}, j, t, dep, dst, cur, c, gg, gen, val, q, m,
                EV.EV.vget(m, U32.add(cb, val)), ev, eg))
        case OP1{}:
          (a2, +k) = p
          +cb = S.cnt_at(dep, c, gg)
          +ob = S.off_at(dep, c, gg)
          +ub = S.cur_at(dep, c, gg)
          +zb = S.ent_at(dep, c, gg)
          +nb = S.ne_at(dep, c, gg)
          +j2 = U32.inc(j)
          +last = A.eq01(j2, t)
          +m2a = EV.EV.vset(m, U32.add(cb, r), 0)
          +m3 = EV.EV.vset(m2a, U32.add(ob, j), cur)
          +m4 = EV.EV.vset(m3, U32.add(zb, j), k)
          +m5 = EV.EV.vset(m4, U32.add(ub, r), cur)
          +np = SP.offs_next_ph(U32.is_eq(j2, t))
          +ep = SP.offs_sel_ph_eq(j2, t, U32.is_eq(j2, t), {==})
          %evv :
            {EV.EV.view(S.offs_go(p2, A.sel(last, 2, 0), j2, t, dep,
               U32.add(dst, k), U32.add(cur, k), c, gg, gen, r,
               Array.get(U32,
                 Array.set(U32,
                   Array.set(U32,
                     Array.set(U32,
                       Array.set(U32, a2, U32.add(cb, r), 0),
                       U32.add(ob, j), cur),
                     U32.add(zb, j), k),
                   U32.add(ub, r), cur),
                 U32.add(nb, A.sel(last, 0, j2)))))
             == SP.offsv(p2, A.sel(last, 2, 0), j2, t, dep,
                  U32.add(dst, _), U32.add(cur, _), c, gg, gen, r,
                  EV.EV.vset(EV.EV.vset(m3, U32.add(zb, j), _), U32.add(ub, r), cur),
                  EV.EV.vget(
                    EV.EV.vset(EV.EV.vset(m3, U32.add(zb, j), _), U32.add(ub, r), cur),
                    U32.add(nb, A.sel(last, 0, j2)))) : EV.EV.Tr}
          %Equal.sym(U32, A.sel(last, 2, 0), SP.offs_ph_u32(np), ep) :
            {EV.EV.view(S.offs_go(p2, _, j2, t, dep,
               U32.add(dst, k), U32.add(cur, k), c, gg, gen, r,
               Array.get(U32,
                 Array.set(U32,
                   Array.set(U32,
                     Array.set(U32,
                       Array.set(U32, a2, U32.add(cb, r), 0),
                       U32.add(ob, j), cur),
                     U32.add(zb, j), k),
                   U32.add(ub, r), cur),
                 U32.add(nb, A.sel(last, 0, j2)))))
             == SP.offsv(p2, _, j2, t, dep,
                  U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
                  EV.EV.vget(m5, U32.add(nb, A.sel(last, 0, j2)))) : EV.EV.Tr}
          SP.set_use(
            b1 => {EV.EV.view(S.offs_go(p2, SP.offs_ph_u32(np), j2, t, dep,
                     U32.add(dst, k), U32.add(cur, k), c, gg, gen, r,
                     Array.get(U32,
                       Array.set(U32,
                         Array.set(U32,
                           Array.set(U32, b1, U32.add(ob, j), cur),
                           U32.add(zb, j), k),
                         U32.add(ub, r), cur),
                       U32.add(nb, A.sel(last, 0, j2)))))
                   == SP.offsv(p2, SP.offs_ph_u32(np), j2, t, dep,
                        U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
                        EV.EV.vget(m5, U32.add(nb, A.sel(last, 0, j2)))) : EV.EV.Tr},
            a2, U32.add(cb, r), 0, m, evm,
            b1 => eb1 => ev1 =>
              SP.set_use(
                b2 => {EV.EV.view(S.offs_go(p2, SP.offs_ph_u32(np), j2, t, dep,
                         U32.add(dst, k), U32.add(cur, k), c, gg, gen, r,
                         Array.get(U32,
                           Array.set(U32,
                             Array.set(U32, b2, U32.add(zb, j), k),
                             U32.add(ub, r), cur),
                           U32.add(nb, A.sel(last, 0, j2)))))
                       == SP.offsv(p2, SP.offs_ph_u32(np), j2, t, dep,
                            U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
                            EV.EV.vget(m5, U32.add(nb, A.sel(last, 0, j2)))) : EV.EV.Tr},
                b1, U32.add(ob, j), cur, m2a, ev1,
                b2 => eb2 => ev2 =>
                  SP.set_use(
                    b3 => {EV.EV.view(S.offs_go(p2, SP.offs_ph_u32(np), j2, t, dep,
                             U32.add(dst, k), U32.add(cur, k), c, gg, gen, r,
                             Array.get(U32,
                               Array.set(U32, b3, U32.add(ub, r), cur),
                               U32.add(nb, A.sel(last, 0, j2)))))
                           == SP.offsv(p2, SP.offs_ph_u32(np), j2, t, dep,
                                U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
                                EV.EV.vget(m5, U32.add(nb, A.sel(last, 0, j2)))) : EV.EV.Tr},
                    b2, U32.add(zb, j), k, m3, ev2,
                    b3 => eb3 => ev3 =>
                      SP.set_use(
                        b4 => {EV.EV.view(S.offs_go(p2, SP.offs_ph_u32(np), j2, t, dep,
                                 U32.add(dst, k), U32.add(cur, k), c, gg, gen, r,
                                 Array.get(U32, b4, U32.add(nb, A.sel(last, 0, j2)))))
                               == SP.offsv(p2, SP.offs_ph_u32(np), j2, t, dep,
                                    U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
                                    EV.EV.vget(m5, U32.add(nb, A.sel(last, 0, j2)))) : EV.EV.Tr},
                        b3, U32.add(ub, r), cur, m4, ev3,
                        b4 => eb4 => ev4 =>
                          SP.read_use(
                            q => {EV.EV.view(S.offs_go(p2, SP.offs_ph_u32(np), j2, t, dep,
                                    U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, q))
                                  == SP.offsv(p2, SP.offs_ph_u32(np), j2, t, dep,
                                       U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
                                       EV.EV.vget(m5, U32.add(nb, A.sel(last, 0, j2)))) : EV.EV.Tr},
                            b4, U32.add(nb, A.sel(last, 0, j2)), m5, ev4,
                            q => eq => ev5 => eg5 =>
                              SP.offs_go_view(p2, np, j2, t, dep,
                                U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, q, m5,
                                EV.EV.vget(m5, U32.add(nb, A.sel(last, 0, j2))), ev5, eg5))))))
        case OP2{}:
          (a2, _) = p
          evm

def SP.offsets_view(+t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr}) ->
  {EV.EV.view(S.offsets(t, dep, dst, c, gg, a))
   == SP.offsv_run(t, dep, dst, c, gg, m) : EV.EV.Tr}:
  SP.read_use(
    q => {EV.EV.view(S.offs_go(SP.offs_fuel(t), 8, 0, t, dep, dst, dst, c, gg, 0, 0, q))
          == SP.offsv_run(t, dep, dst, c, gg, m) : EV.EV.Tr},
    a, S.dirty(dep, c, gg), m, evm,
    q => eq => ev => eg =>
      SP.offs_go_view(SP.offs_fuel(t), OP8{}, 0, t, dep, dst, dst, c, gg, 0, 0,
        q, m, EV.EV.vget(m, S.dirty(dep, c, gg)), ev, eg))

def SP.offsv_depth(+d: Nat, +fuel: Nat, +ph: SP.OffsPh, +j: U32, +t: U32, +dep: U32,
    +dst: U32, +cur: U32, +c: U32, +gg: U32, +gen: U32, +r: U32, +m: EV.EV.Tr,
    +v: U32, +hd: EV.EV.TDepth(d, m)) ->
  EV.EV.TDepth(d, SP.offsv(fuel, SP.offs_ph_u32(ph), j, t, dep, dst, cur, c, gg, gen, r, m, v)):
  match fuel:
    case 0n:
      hd
    case 1n+p2:
      match ph:
        case OP8{}:
          +nb = S.ne_at(dep, c, gg)
          SP.offsv_depth(d, p2, OP0{}, j, t, dep, dst, cur, c, gg, v, r, m,
            EV.EV.vget(m, U32.add(nb, j)), hd)
        case OP0{}:
          +cb = S.cnt_at(dep, c, gg)
          SP.offsv_depth(d, p2, OP1{}, j, t, dep, dst, cur, c, gg, gen, v, m,
            EV.EV.vget(m, U32.add(cb, v)), hd)
        case OP1{}:
          +cb = S.cnt_at(dep, c, gg)
          +ob = S.off_at(dep, c, gg)
          +ub = S.cur_at(dep, c, gg)
          +zb = S.ent_at(dep, c, gg)
          +nb = S.ne_at(dep, c, gg)
          +m2a = EV.EV.vset(m, U32.add(cb, r), 0)
          +m3 = EV.EV.vset(m2a, U32.add(ob, j), cur)
          +m4 = EV.EV.vset(m3, U32.add(zb, j), v)
          +m5 = EV.EV.vset(m4, U32.add(ub, r), cur)
          +j2 = U32.inc(j)
          +last = A.eq01(j2, t)
          +np = SP.offs_next_ph(U32.is_eq(j2, t))
          +ep = SP.offs_sel_ph_eq(j2, t, U32.is_eq(j2, t), {==})
          +hd1 = EV.EV.tdepth_vset(d, m, U32.add(cb, r), 0, hd)
          +hd2 = EV.EV.tdepth_vset(d, m2a, U32.add(ob, j), cur, hd1)
          +hd3 = EV.EV.tdepth_vset(d, m3, U32.add(zb, j), v, hd2)
          +hd4 = EV.EV.tdepth_vset(d, m4, U32.add(ub, r), cur, hd3)
          %Equal.sym(U32, A.sel(last, 2, 0), SP.offs_ph_u32(np), ep) :
            EV.EV.TDepth(d, SP.offsv(p2, _, j2, t, dep, U32.add(dst, v),
              U32.add(cur, v), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(nb, A.sel(last, 0, j2)))))
          SP.offsv_depth(d, p2, np, j2, t, dep, U32.add(dst, v),
            U32.add(cur, v), c, gg, gen, r, m5,
            EV.EV.vget(m5, U32.add(nb, A.sel(last, 0, j2))), hd4)
        case OP2{}:
          hd

def SP.offsv_run_depth(+d: Nat, +t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +m: EV.EV.Tr, +hd: EV.EV.TDepth(d, m)) ->
  EV.EV.TDepth(d, SP.offsv_run(t, dep, dst, c, gg, m)):
  SP.offsv_depth(d, SP.offs_fuel(t), OP8{}, 0, t, dep, dst, dst, c, gg, 0, 0, m,
    EV.EV.vget(m, S.dirty(dep, c, gg)), hd)

# ---------------------------------------------------------------------------
# Prefix sums and ne-array predicates for `offsets`
# ---------------------------------------------------------------------------

def SP.cnt_of(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +j: Nat) -> U32:
  +r = EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j))
  EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))

def SP.psum(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n++kp:
      Nat.add(SP.psum(m, dep, c, gg, kp), U32.to_nat(SP.cnt_of(m, dep, c, gg, kp)))

def SP.psum_mono_step_aux(+a: Nat, +bp: Nat,
    +hle: {Nat.is_le(a, 1n+bp) == True{} : Bool},
    +hne: {Nat.is_eq(a, 1n+bp) == False{} : Bool}) ->
  {Nat.is_le(a, bp) == True{} : Bool}:
  match a bp:
    case 0n _:
      NatProof.Nat.is_le_zero_l(bp)
    case 1n++ap 0n:
      +e1 : {ap == 0n : Nat} = NatProof.Nat.eq_zero_of_le_zero(ap, hle)
      +eq : {Nat.is_eq(1n+ap, 1n) == True{} : Bool} =
        Equal.cong(Nat, Bool, z => Nat.is_eq(1n+z, 1n), ap, 0n, e1)
      Empty.absurd({Nat.is_le(1n+ap, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{},
          Nat.is_eq(1n+ap, 1n), True{},
          Equal.sym(Bool, Nat.is_eq(1n+ap, 1n), False{}, hne), eq)))
    case 1n++ap 1n++bpp:
      SP.psum_mono_step_aux(ap, bpp, hle, hne)

def SP.psum_mono_step(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +a: Nat, +bp: Nat, eq: Bool, +eeq: {eq == Nat.is_eq(a, 1n+bp) : Bool},
    +hle: {Nat.is_le(a, 1n+bp) == True{} : Bool},
    ih: {Nat.is_le(a, bp) == True{} : Bool} ->
        {Nat.is_le(SP.psum(m, dep, c, gg, a), SP.psum(m, dep, c, gg, bp)) == True{} : Bool}) ->
  {Nat.is_le(SP.psum(m, dep, c, gg, a), SP.psum(m, dep, c, gg, 1n+bp)) == True{} : Bool}:
  match eq:
    case True{}:
      +ea : {a == 1n+bp : Nat} =
        NatProof.NatPrf.is_eq_true(a, 1n+bp,
          Equal.sym(Bool, True{}, Nat.is_eq(a, 1n+bp), eeq))
      %Equal.sym(Nat, a, 1n+bp, ea) :
        {Nat.is_le(SP.psum(m, dep, c, gg, _), SP.psum(m, dep, c, gg, 1n+bp)) == True{} : Bool}
      NatProof.Nat.is_le_refl(SP.psum(m, dep, c, gg, 1n+bp))
    case False{}:
      +hle2 : {Nat.is_le(a, bp) == True{} : Bool} =
        SP.psum_mono_step_aux(a, bp, hle,
          Equal.sym(Bool, False{}, Nat.is_eq(a, 1n+bp), eeq))
      NatProof.Nat.is_le_trans(
        SP.psum(m, dep, c, gg, a),
        SP.psum(m, dep, c, gg, bp),
        Nat.add(SP.psum(m, dep, c, gg, bp), U32.to_nat(SP.cnt_of(m, dep, c, gg, bp))),
        ih(hle2),
        FT.FT.nat_le_add_l(SP.psum(m, dep, c, gg, bp), U32.to_nat(SP.cnt_of(m, dep, c, gg, bp))))

def SP.psum_mono(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +a: Nat, +b: Nat,
    +hle: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(SP.psum(m, dep, c, gg, a), SP.psum(m, dep, c, gg, b)) == True{} : Bool}:
  match b:
    case 0n:
      +ea : {a == 0n : Nat} = NatProof.Nat.eq_zero_of_le_zero(a, hle)
      %Equal.sym(Nat, a, 0n, ea) :
        {Nat.is_le(SP.psum(m, dep, c, gg, _), 0n) == True{} : Bool}
      {==}
    case 1n++bp:
      SP.psum_mono_step(m, dep, c, gg, a, bp, Nat.is_eq(a, 1n+bp), {==}, hle,
        h => SP.psum_mono(m, dep, c, gg, a, bp, h))

# Every `ne[dep][j]` for `j < k` is `< 255`.
def SP.ne_lt_255(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++kp:
      Bool.and(SP.ne_lt_255(m, dep, c, gg, kp),
        U32.is_lt(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), 255))

def SP.ne_lt_255_at_step(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +kp: Nat, +j: Nat, eq: Bool, +eeq: {eq == Nat.is_eq(j, kp) : Bool},
    +hl: {SP.ne_lt_255(m, dep, c, gg, kp) == True{} : Bool},
    +hr: {U32.is_lt(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), 255) == True{} : Bool},
    +hj: {Nat.is_lt(j, 1n+kp) == True{} : Bool},
    ih: {Nat.is_lt(j, kp) == True{} : Bool} ->
        {U32.is_lt(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)), 255) == True{} : Bool}) ->
  {U32.is_lt(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)), 255) == True{} : Bool}:
  match eq:
    case True{}:
      +ej : {j == kp : Nat} =
        NatProof.NatPrf.is_eq_true(j, kp,
          Equal.sym(Bool, True{}, Nat.is_eq(j, kp), eeq))
      %Equal.sym(Nat, j, kp, ej) :
        {U32.is_lt(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), _)), 255) == True{} : Bool}
      hr
    case False{}:
      +hle : {Nat.is_le(j, kp) == True{} : Bool} = NatProof.Nat.is_le_of_lt_succ(j, kp, hj)
      +hlt : {Nat.is_lt(j, kp) == True{} : Bool} =
        SP.nat_lt_of_succ_le(j, kp,
          SP.psum_mono_step_aux(1n+j, kp, SP.nat_succ_le_of_lt(j, 1n+kp, hj),
            Equal.cong(Bool, Bool, x => x,
              Nat.is_eq(j, kp), False{},
              Equal.sym(Bool, False{}, Nat.is_eq(j, kp), eeq))))
      ih(hlt)

def SP.ne_lt_255_at(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +k: Nat, +j: Nat,
    +h: {SP.ne_lt_255(m, dep, c, gg, k) == True{} : Bool},
    +hj: {Nat.is_lt(j, k) == True{} : Bool}) ->
  {U32.is_lt(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)), 255) == True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {U32.is_lt(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)), 255) == True{} : Bool},
        NatProof.Nat.not_lt_zero(j, hj))
    case 1n++kp:
      +hl : {SP.ne_lt_255(m, dep, c, gg, kp) == True{} : Bool} =
        Logic.Proof.and_true_l(SP.ne_lt_255(m, dep, c, gg, kp),
          U32.is_lt(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), 255), h)
      +hr : {U32.is_lt(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), 255) == True{} : Bool} =
        Logic.Proof.and_true_r(SP.ne_lt_255(m, dep, c, gg, kp),
          U32.is_lt(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), 255), h)
      SP.ne_lt_255_at_step(m, dep, c, gg, kp, j, Nat.is_eq(j, kp), {==}, hl, hr, hj,
        hlt => SP.ne_lt_255_at(m, dep, c, gg, kp, j, hl, hlt))

# Pairwise distinctness of `ne[dep][0..k)`.
def SP.ne_not_in(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +r: U32, +k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++kp:
      Bool.and(SP.ne_not_in(m, dep, c, gg, r, kp),
        Bool.not(U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), r)))

def SP.ne_nodup(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++kp:
      Bool.and(SP.ne_nodup(m, dep, c, gg, kp),
        SP.ne_not_in(m, dep, c, gg, EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), kp))

def SP.not_true_false(b: Bool, +h: {Bool.not(b) == True{} : Bool}) ->
  {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Logic.Proof.false_ne_true(h))
    case False{}:
      {==}

def SP.not_of_false(b: Bool, +h: {b == False{} : Bool}) ->
  {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.true_ne_false(h))
    case False{}:
      {==}

def SP.ne_not_in_at_step(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +r: U32, +kp: Nat, +q: Nat, eq: Bool, +eeq: {eq == Nat.is_eq(q, kp) : Bool},
    +hr: {Bool.not(U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), r)) == True{} : Bool},
    +hq: {Nat.is_lt(q, 1n+kp) == True{} : Bool},
    ih: {Nat.is_lt(q, kp) == True{} : Bool} ->
        {U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), q)), r) == False{} : Bool}) ->
  {U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), q)), r) == False{} : Bool}:
  match eq:
    case True{}:
      +eqq : {q == kp : Nat} =
        NatProof.NatPrf.is_eq_true(q, kp, Equal.sym(Bool, True{}, Nat.is_eq(q, kp), eeq))
      %Equal.sym(Nat, q, kp, eqq) :
        {U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), _)), r) == False{} : Bool}
      SP.not_true_false(U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), r), hr)
    case False{}:
      +hlt : {Nat.is_lt(q, kp) == True{} : Bool} =
        SP.nat_lt_of_succ_le(q, kp,
          SP.psum_mono_step_aux(1n+q, kp, SP.nat_succ_le_of_lt(q, 1n+kp, hq),
            Equal.sym(Bool, False{}, Nat.is_eq(q, kp), eeq)))
      ih(hlt)

def SP.ne_not_in_at(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +r: U32, +k: Nat, +q: Nat,
    +h: {SP.ne_not_in(m, dep, c, gg, r, k) == True{} : Bool},
    +hq: {Nat.is_lt(q, k) == True{} : Bool}) ->
  {U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), q)), r) == False{} : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), q)), r) == False{} : Bool},
        NatProof.Nat.not_lt_zero(q, hq))
    case 1n++kp:
      +hl : {SP.ne_not_in(m, dep, c, gg, r, kp) == True{} : Bool} =
        Logic.Proof.and_true_l(SP.ne_not_in(m, dep, c, gg, r, kp),
          Bool.not(U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), r)), h)
      +hr : {Bool.not(U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), r)) == True{} : Bool} =
        Logic.Proof.and_true_r(SP.ne_not_in(m, dep, c, gg, r, kp),
          Bool.not(U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), r)), h)
      SP.ne_not_in_at_step(m, dep, c, gg, r, kp, q, Nat.is_eq(q, kp), {==}, hr, hq,
        hlt => SP.ne_not_in_at(m, dep, c, gg, r, kp, q, hl, hlt))

def SP.ne_nodup_ne_step(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +kp: Nat, +i: Nat, +j: Nat, eq: Bool, +eeq: {eq == Nat.is_eq(j, kp) : Bool},
    +hr: {SP.ne_not_in(m, dep, c, gg, EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), kp) == True{} : Bool},
    +hij: {Nat.is_lt(i, j) == True{} : Bool},
    +hj: {Nat.is_lt(j, 1n+kp) == True{} : Bool},
    ih: {Nat.is_lt(j, kp) == True{} : Bool} ->
        {U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), i)),
                   EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j))) == False{} : Bool}) ->
  {U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), i)),
             EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j))) == False{} : Bool}:
  match eq:
    case True{}:
      +ej : {j == kp : Nat} =
        NatProof.NatPrf.is_eq_true(j, kp, Equal.sym(Bool, True{}, Nat.is_eq(j, kp), eeq))
      +hi : {Nat.is_lt(i, kp) == True{} : Bool} =
        SP.nat_lt_eq_r(i, j, kp, ej, hij)
      %Equal.sym(Nat, j, kp, ej) :
        {U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), i)),
                   EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), _))) == False{} : Bool}
      SP.ne_not_in_at(m, dep, c, gg, EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), kp, i, hr, hi)
    case False{}:
      +hlt : {Nat.is_lt(j, kp) == True{} : Bool} =
        SP.nat_lt_of_succ_le(j, kp,
          SP.psum_mono_step_aux(1n+j, kp, SP.nat_succ_le_of_lt(j, 1n+kp, hj),
            Equal.sym(Bool, False{}, Nat.is_eq(j, kp), eeq)))
      ih(hlt)

def SP.ne_nodup_ne(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +k: Nat, +i: Nat, +j: Nat,
    +h: {SP.ne_nodup(m, dep, c, gg, k) == True{} : Bool},
    +hij: {Nat.is_lt(i, j) == True{} : Bool},
    +hj: {Nat.is_lt(j, k) == True{} : Bool}) ->
  {U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), i)),
             EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j))) == False{} : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), i)),
                   EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j))) == False{} : Bool},
        NatProof.Nat.not_lt_zero(j, hj))
    case 1n++kp:
      +hl : {SP.ne_nodup(m, dep, c, gg, kp) == True{} : Bool} =
        Logic.Proof.and_true_l(SP.ne_nodup(m, dep, c, gg, kp),
          SP.ne_not_in(m, dep, c, gg, EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), kp), h)
      +hr : {SP.ne_not_in(m, dep, c, gg, EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), kp) == True{} : Bool} =
        Logic.Proof.and_true_r(SP.ne_nodup(m, dep, c, gg, kp),
          SP.ne_not_in(m, dep, c, gg, EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), kp), h)
      SP.ne_nodup_ne_step(m, dep, c, gg, kp, i, j, Nat.is_eq(j, kp), {==}, hr, hij, hj,
        hlt => SP.ne_nodup_ne(m, dep, c, gg, kp, i, j, hl, hij, hlt))

# ---------------------------------------------------------------------------
# Single-iteration 4-write step of `offsets`
# ---------------------------------------------------------------------------

def SP.offs_step(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: U32, +cur: U32, +r: U32, +k: U32) -> EV.EV.Tr:
  +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r), 0)
  +m2 = EV.EV.vset(m1, U32.add(S.off_at(dep, c, gg), j), cur)
  +m3 = EV.EV.vset(m2, U32.add(S.ent_at(dep, c, gg), j), k)
  EV.EV.vset(m3, U32.add(S.cur_at(dep, c, gg), r), cur)

def SP.offs_step_depth(+d: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: U32, +cur: U32, +r: U32, +k: U32, +hd: EV.EV.TDepth(d, m)) ->
  EV.EV.TDepth(d, SP.offs_step(m, dep, c, gg, j, cur, r, k)):
  +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r), 0)
  +m2 = EV.EV.vset(m1, U32.add(S.off_at(dep, c, gg), j), cur)
  +m3 = EV.EV.vset(m2, U32.add(S.ent_at(dep, c, gg), j), k)
  +hd1 = EV.EV.tdepth_vset(d, m, U32.add(S.cnt_at(dep, c, gg), r), 0, hd)
  +hd2 = EV.EV.tdepth_vset(d, m1, U32.add(S.off_at(dep, c, gg), j), cur, hd1)
  +hd3 = EV.EV.tdepth_vset(d, m2, U32.add(S.ent_at(dep, c, gg), j), k, hd2)
  EV.EV.tdepth_vset(d, m3, U32.add(S.cur_at(dep, c, gg), r), cur, hd3)

# Cross-region distinctness helpers between cnt, off, cur, ne, ent.
def SP.cnt_ne_off(+dep: U32, +c: U32, +gg: U32, +r: U32, +j: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hj: {U32.is_lt(j, 256) == True{} : Bool}) ->
  {U32.is_eq(U32.add(S.cnt_at(dep, c, gg), r), U32.add(S.off_at(dep, c, gg), j)) == False{} : Bool}:
  +h1 = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
    SP.cnt_bounds(dep, c, gg, r, hlay, hdep, hr))
  +h2 = SP.dfst(
    {Nat.is_le(U32.to_nat(G.off_off(c, gg)), U32.to_nat(U32.add(S.off_at(dep, c, gg), j))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.off_at(dep, c, gg), j)), U32.to_nat(G.off_h1(c, gg))) == True{} : Bool},
    SP.off_bounds(dep, c, gg, j, hlay, hdep, hj))
  SP.ne_of_lt_le(U32.add(S.cnt_at(dep, c, gg), r), U32.to_nat(G.off_off(c, gg)),
    U32.add(S.off_at(dep, c, gg), j), h1, h2)

def SP.cnt_ne_cur(+dep: U32, +c: U32, +gg: U32, +r1: U32, +r2: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hr1: {U32.is_lt(r1, 256) == True{} : Bool},
    +hr2: {U32.is_lt(r2, 256) == True{} : Bool}) ->
  {U32.is_eq(U32.add(S.cnt_at(dep, c, gg), r1), U32.add(S.cur_at(dep, c, gg), r2)) == False{} : Bool}:
  +h1 = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r1))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r1)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
    SP.cnt_bounds(dep, c, gg, r1, hlay, hdep, hr1))
  +h2 = SP.dfst(
    {Nat.is_le(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), r2))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), r2)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool},
    SP.cur_bounds(dep, c, gg, r2, hlay, hdep, hr2))
  +hmid = GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))
  SP.ne_of_lt_le(U32.add(S.cnt_at(dep, c, gg), r1), U32.to_nat(G.off_h1(c, gg)),
    U32.add(S.cur_at(dep, c, gg), r2),
    NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r1)),
      U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h1(c, gg)), h1, hmid), h2)

def SP.cnt_ne_ne(+dep: U32, +c: U32, +gg: U32, +r: U32, +q: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hq: {U32.is_lt(q, 256) == True{} : Bool}) ->
  {U32.is_eq(U32.add(S.cnt_at(dep, c, gg), r), U32.add(S.ne_at(dep, c, gg), q)) == False{} : Bool}:
  +h1 = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
    SP.cnt_bounds(dep, c, gg, r, hlay, hdep, hr))
  +h2 = SP.dfst(
    {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(U32.add(S.ne_at(dep, c, gg), q))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.ne_at(dep, c, gg), q)), U32.to_nat(G.off_ent(c, gg))) == True{} : Bool},
    SP.ne_bounds(dep, c, gg, q, hlay, hdep, hq))
  +m1 = GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))
  +m2 = GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay))
  +hmid = NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h1(c, gg)), U32.to_nat(G.off_h2(c, gg)), m1, m2)
  SP.ne_of_lt_le(U32.add(S.cnt_at(dep, c, gg), r), U32.to_nat(G.off_h2(c, gg)),
    U32.add(S.ne_at(dep, c, gg), q),
    NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r)),
      U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h2(c, gg)), h1, hmid), h2)

def SP.cnt_ne_ent(+dep: U32, +c: U32, +gg: U32, +r: U32, +j: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hj: {U32.is_lt(j, 256) == True{} : Bool}) ->
  {U32.is_eq(U32.add(S.cnt_at(dep, c, gg), r), U32.add(S.ent_at(dep, c, gg), j)) == False{} : Bool}:
  +h1 = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
    SP.cnt_bounds(dep, c, gg, r, hlay, hdep, hr))
  +h2 = SP.dfst(
    {Nat.is_le(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(U32.add(S.ent_at(dep, c, gg), j))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.ent_at(dep, c, gg), j)), U32.to_nat(G.off_plb(c, gg))) == True{} : Bool},
    SP.ent_bounds(dep, c, gg, j, hlay, hdep, hj))
  +m1 = GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))
  +m2 = GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay))
  +m3 = GL.GL.le_next(G.off_h2(c, gg), U32.mul(G.depths(), 256), G.off_ent(c, gg), GL.GL.off_h2_nat(c, gg, hlay))
  +hmid = NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h2(c, gg)), U32.to_nat(G.off_ent(c, gg)),
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h1(c, gg)), U32.to_nat(G.off_h2(c, gg)), m1, m2), m3)
  SP.ne_of_lt_le(U32.add(S.cnt_at(dep, c, gg), r), U32.to_nat(G.off_ent(c, gg)),
    U32.add(S.ent_at(dep, c, gg), j),
    NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r)),
      U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_ent(c, gg)), h1, hmid), h2)

def SP.off_ne_cur(+dep: U32, +c: U32, +gg: U32, +j: U32, +r: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hj: {U32.is_lt(j, 256) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool}) ->
  {U32.is_eq(U32.add(S.off_at(dep, c, gg), j), U32.add(S.cur_at(dep, c, gg), r)) == False{} : Bool}:
  +h1 = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_off(c, gg)), U32.to_nat(U32.add(S.off_at(dep, c, gg), j))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.off_at(dep, c, gg), j)), U32.to_nat(G.off_h1(c, gg))) == True{} : Bool},
    SP.off_bounds(dep, c, gg, j, hlay, hdep, hj))
  +h2 = SP.dfst(
    {Nat.is_le(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), r))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), r)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool},
    SP.cur_bounds(dep, c, gg, r, hlay, hdep, hr))
  SP.ne_of_lt_le(U32.add(S.off_at(dep, c, gg), j), U32.to_nat(G.off_h1(c, gg)),
    U32.add(S.cur_at(dep, c, gg), r), h1, h2)

def SP.off_ne_ne(+dep: U32, +c: U32, +gg: U32, +j: U32, +q: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hj: {U32.is_lt(j, 256) == True{} : Bool},
    +hq: {U32.is_lt(q, 256) == True{} : Bool}) ->
  {U32.is_eq(U32.add(S.off_at(dep, c, gg), j), U32.add(S.ne_at(dep, c, gg), q)) == False{} : Bool}:
  +h1 = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_off(c, gg)), U32.to_nat(U32.add(S.off_at(dep, c, gg), j))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.off_at(dep, c, gg), j)), U32.to_nat(G.off_h1(c, gg))) == True{} : Bool},
    SP.off_bounds(dep, c, gg, j, hlay, hdep, hj))
  +h2 = SP.dfst(
    {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(U32.add(S.ne_at(dep, c, gg), q))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.ne_at(dep, c, gg), q)), U32.to_nat(G.off_ent(c, gg))) == True{} : Bool},
    SP.ne_bounds(dep, c, gg, q, hlay, hdep, hq))
  +m1 = GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay))
  SP.ne_of_lt_le(U32.add(S.off_at(dep, c, gg), j), U32.to_nat(G.off_h2(c, gg)),
    U32.add(S.ne_at(dep, c, gg), q),
    NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.off_at(dep, c, gg), j)),
      U32.to_nat(G.off_h1(c, gg)), U32.to_nat(G.off_h2(c, gg)), h1, m1), h2)

def SP.off_ne_ent(+dep: U32, +c: U32, +gg: U32, +j1: U32, +j2: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hj1: {U32.is_lt(j1, 256) == True{} : Bool},
    +hj2: {U32.is_lt(j2, 256) == True{} : Bool}) ->
  {U32.is_eq(U32.add(S.off_at(dep, c, gg), j1), U32.add(S.ent_at(dep, c, gg), j2)) == False{} : Bool}:
  +h1 = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_off(c, gg)), U32.to_nat(U32.add(S.off_at(dep, c, gg), j1))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.off_at(dep, c, gg), j1)), U32.to_nat(G.off_h1(c, gg))) == True{} : Bool},
    SP.off_bounds(dep, c, gg, j1, hlay, hdep, hj1))
  +h2 = SP.dfst(
    {Nat.is_le(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(U32.add(S.ent_at(dep, c, gg), j2))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.ent_at(dep, c, gg), j2)), U32.to_nat(G.off_plb(c, gg))) == True{} : Bool},
    SP.ent_bounds(dep, c, gg, j2, hlay, hdep, hj2))
  +m1 = GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay))
  +m2 = GL.GL.le_next(G.off_h2(c, gg), U32.mul(G.depths(), 256), G.off_ent(c, gg), GL.GL.off_h2_nat(c, gg, hlay))
  +hmid = NatProof.Nat.is_le_trans(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(G.off_h2(c, gg)), U32.to_nat(G.off_ent(c, gg)), m1, m2)
  SP.ne_of_lt_le(U32.add(S.off_at(dep, c, gg), j1), U32.to_nat(G.off_ent(c, gg)),
    U32.add(S.ent_at(dep, c, gg), j2),
    NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.off_at(dep, c, gg), j1)),
      U32.to_nat(G.off_h1(c, gg)), U32.to_nat(G.off_ent(c, gg)), h1, hmid), h2)

def SP.cur_ne_ne(+dep: U32, +c: U32, +gg: U32, +r: U32, +q: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hq: {U32.is_lt(q, 256) == True{} : Bool}) ->
  {U32.is_eq(U32.add(S.cur_at(dep, c, gg), r), U32.add(S.ne_at(dep, c, gg), q)) == False{} : Bool}:
  +h1 = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), r))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), r)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool},
    SP.cur_bounds(dep, c, gg, r, hlay, hdep, hr))
  +h2 = SP.dfst(
    {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(U32.add(S.ne_at(dep, c, gg), q))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.ne_at(dep, c, gg), q)), U32.to_nat(G.off_ent(c, gg))) == True{} : Bool},
    SP.ne_bounds(dep, c, gg, q, hlay, hdep, hq))
  SP.ne_of_lt_le(U32.add(S.cur_at(dep, c, gg), r), U32.to_nat(G.off_h2(c, gg)),
    U32.add(S.ne_at(dep, c, gg), q), h1, h2)

def SP.cur_ne_ent(+dep: U32, +c: U32, +gg: U32, +r: U32, +j: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hj: {U32.is_lt(j, 256) == True{} : Bool}) ->
  {U32.is_eq(U32.add(S.cur_at(dep, c, gg), r), U32.add(S.ent_at(dep, c, gg), j)) == False{} : Bool}:
  +h1 = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), r))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), r)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool},
    SP.cur_bounds(dep, c, gg, r, hlay, hdep, hr))
  +h2 = SP.dfst(
    {Nat.is_le(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(U32.add(S.ent_at(dep, c, gg), j))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.ent_at(dep, c, gg), j)), U32.to_nat(G.off_plb(c, gg))) == True{} : Bool},
    SP.ent_bounds(dep, c, gg, j, hlay, hdep, hj))
  +m1 = GL.GL.le_next(G.off_h2(c, gg), U32.mul(G.depths(), 256), G.off_ent(c, gg), GL.GL.off_h2_nat(c, gg, hlay))
  SP.ne_of_lt_le(U32.add(S.cur_at(dep, c, gg), r), U32.to_nat(G.off_ent(c, gg)),
    U32.add(S.ent_at(dep, c, gg), j),
    NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.cur_at(dep, c, gg), r)),
      U32.to_nat(G.off_h2(c, gg)), U32.to_nat(G.off_ent(c, gg)), h1, m1), h2)

def SP.ne_ne_ent(+dep: U32, +c: U32, +gg: U32, +q: U32, +j: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hq: {U32.is_lt(q, 256) == True{} : Bool},
    +hj: {U32.is_lt(j, 256) == True{} : Bool}) ->
  {U32.is_eq(U32.add(S.ne_at(dep, c, gg), q), U32.add(S.ent_at(dep, c, gg), j)) == False{} : Bool}:
  +h1 = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(U32.add(S.ne_at(dep, c, gg), q))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.ne_at(dep, c, gg), q)), U32.to_nat(G.off_ent(c, gg))) == True{} : Bool},
    SP.ne_bounds(dep, c, gg, q, hlay, hdep, hq))
  +h2 = SP.dfst(
    {Nat.is_le(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(U32.add(S.ent_at(dep, c, gg), j))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.ent_at(dep, c, gg), j)), U32.to_nat(G.off_plb(c, gg))) == True{} : Bool},
    SP.ent_bounds(dep, c, gg, j, hlay, hdep, hj))
  SP.ne_of_lt_le(U32.add(S.ne_at(dep, c, gg), q), U32.to_nat(G.off_ent(c, gg)),
    U32.add(S.ent_at(dep, c, gg), j), h1, h2)

def SP.ne_zf(+d: Nat, +dep: U32, +c: U32, +gg: U32, +q: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hq: {U32.is_lt(q, 256) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, U32.add(S.ne_at(dep, c, gg), q)) == True{} : Bool}:
  +hhi = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(U32.add(S.ne_at(dep, c, gg), q))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(S.ne_at(dep, c, gg), q)), U32.to_nat(G.off_ent(c, gg))) == True{} : Bool},
    SP.ne_bounds(dep, c, gg, q, hlay, hdep, hq))
  SP.zf_of_lt_total(d, c, gg, U32.add(S.ne_at(dep, c, gg), q), hdlt, hfit,
    NatProof.Nat.is_lt_le_trans(
      U32.to_nat(U32.add(S.ne_at(dep, c, gg), q)), U32.to_nat(G.off_ent(c, gg)),
      U32.to_nat(G.total_size(c, gg)), hhi, SP.off_ent_le_total(c, gg, hlay)))

# Frame and read-back lemmas for `SP.offs_step`.
def SP.offs_step_frame(+d: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: U32, +cur: U32, +r: U32, +k: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hj: {U32.is_lt(j, 256) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +n1: {U32.is_eq(U32.add(S.cnt_at(dep, c, gg), r), idx) == False{} : Bool},
    +n2: {U32.is_eq(U32.add(S.off_at(dep, c, gg), j), idx) == False{} : Bool},
    +n3: {U32.is_eq(U32.add(S.ent_at(dep, c, gg), j), idx) == False{} : Bool},
    +n4: {U32.is_eq(U32.add(S.cur_at(dep, c, gg), r), idx) == False{} : Bool}) ->
  {EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k), idx)
   == EV.EV.vget(m, idx) : U32}:
  +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r), 0)
  +m2 = EV.EV.vset(m1, U32.add(S.off_at(dep, c, gg), j), cur)
  +m3 = EV.EV.vset(m2, U32.add(S.ent_at(dep, c, gg), j), k)
  +hd1 = EV.EV.tdepth_vset(d, m, U32.add(S.cnt_at(dep, c, gg), r), 0, hd)
  +hd2 = EV.EV.tdepth_vset(d, m1, U32.add(S.off_at(dep, c, gg), j), cur, hd1)
  +hd3 = EV.EV.tdepth_vset(d, m2, U32.add(S.ent_at(dep, c, gg), j), k, hd2)
  +e4 = EV.EV.vget_vset_diff(d, m3, U32.add(S.cur_at(dep, c, gg), r), idx, cur,
          hd3, hdlt, SP.cur_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr), hzi, n4)
  +e3 = EV.EV.vget_vset_diff(d, m2, U32.add(S.ent_at(dep, c, gg), j), idx, k,
          hd2, hdlt, SP.ent_zf(d, dep, c, gg, j, hlay, hdlt, hfit, hdep, hj), hzi, n3)
  +e2 = EV.EV.vget_vset_diff(d, m1, U32.add(S.off_at(dep, c, gg), j), idx, cur,
          hd1, hdlt, SP.off_zf(d, dep, c, gg, j, hlay, hdlt, hfit, hdep, hj), hzi, n2)
  +e1 = EV.EV.vget_vset_diff(d, m, U32.add(S.cnt_at(dep, c, gg), r), idx, 0,
          hd, hdlt, SP.cnt_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr), hzi, n1)
  Equal.trans(U32,
    EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k), idx),
    EV.EV.vget(m3, idx), EV.EV.vget(m, idx), e4,
    Equal.trans(U32, EV.EV.vget(m3, idx), EV.EV.vget(m2, idx), EV.EV.vget(m, idx), e3,
      Equal.trans(U32, EV.EV.vget(m2, idx), EV.EV.vget(m1, idx), EV.EV.vget(m, idx), e2, e1)))

def SP.offs_step_cnt(+d: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: U32, +cur: U32, +r: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hj: {U32.is_lt(j, 256) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m)) ->
  {EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k),
              U32.add(S.cnt_at(dep, c, gg), r)) == 0 : U32}:
  +idx = U32.add(S.cnt_at(dep, c, gg), r)
  +m1 = EV.EV.vset(m, idx, 0)
  +m2 = EV.EV.vset(m1, U32.add(S.off_at(dep, c, gg), j), cur)
  +m3 = EV.EV.vset(m2, U32.add(S.ent_at(dep, c, gg), j), k)
  +hd1 = EV.EV.tdepth_vset(d, m, idx, 0, hd)
  +hd2 = EV.EV.tdepth_vset(d, m1, U32.add(S.off_at(dep, c, gg), j), cur, hd1)
  +hd3 = EV.EV.tdepth_vset(d, m2, U32.add(S.ent_at(dep, c, gg), j), k, hd2)
  +hzi = SP.cnt_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr)
  +e4 = EV.EV.vget_vset_diff(d, m3, U32.add(S.cur_at(dep, c, gg), r), idx, cur,
          hd3, hdlt, SP.cur_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr), hzi,
          SP.u32_is_eq_sym(idx, U32.add(S.cur_at(dep, c, gg), r), SP.cnt_ne_cur(dep, c, gg, r, r, hlay, hdep, hr, hr)))
  +e3 = EV.EV.vget_vset_diff(d, m2, U32.add(S.ent_at(dep, c, gg), j), idx, k,
          hd2, hdlt, SP.ent_zf(d, dep, c, gg, j, hlay, hdlt, hfit, hdep, hj), hzi,
          SP.u32_is_eq_sym(idx, U32.add(S.ent_at(dep, c, gg), j), SP.cnt_ne_ent(dep, c, gg, r, j, hlay, hdep, hr, hj)))
  +e2 = EV.EV.vget_vset_diff(d, m1, U32.add(S.off_at(dep, c, gg), j), idx, cur,
          hd1, hdlt, SP.off_zf(d, dep, c, gg, j, hlay, hdlt, hfit, hdep, hj), hzi,
          SP.u32_is_eq_sym(idx, U32.add(S.off_at(dep, c, gg), j), SP.cnt_ne_off(dep, c, gg, r, j, hlay, hdep, hr, hj)))
  +e1 = EV.EV.vget_vset_same(d, m, idx, 0, hd)
  Equal.trans(U32,
    EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k), idx),
    EV.EV.vget(m3, idx), 0, e4,
    Equal.trans(U32, EV.EV.vget(m3, idx), EV.EV.vget(m2, idx), 0, e3,
      Equal.trans(U32, EV.EV.vget(m2, idx), EV.EV.vget(m1, idx), 0, e2, e1)))

def SP.offs_step_off(+d: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: U32, +cur: U32, +r: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hj: {U32.is_lt(j, 256) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m)) ->
  {EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k),
              U32.add(S.off_at(dep, c, gg), j)) == cur : U32}:
  +idx = U32.add(S.off_at(dep, c, gg), j)
  +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r), 0)
  +m2 = EV.EV.vset(m1, idx, cur)
  +m3 = EV.EV.vset(m2, U32.add(S.ent_at(dep, c, gg), j), k)
  +hd1 = EV.EV.tdepth_vset(d, m, U32.add(S.cnt_at(dep, c, gg), r), 0, hd)
  +hd2 = EV.EV.tdepth_vset(d, m1, idx, cur, hd1)
  +hd3 = EV.EV.tdepth_vset(d, m2, U32.add(S.ent_at(dep, c, gg), j), k, hd2)
  +hzi = SP.off_zf(d, dep, c, gg, j, hlay, hdlt, hfit, hdep, hj)
  +e4 = EV.EV.vget_vset_diff(d, m3, U32.add(S.cur_at(dep, c, gg), r), idx, cur,
          hd3, hdlt, SP.cur_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr), hzi,
          SP.u32_is_eq_sym(idx, U32.add(S.cur_at(dep, c, gg), r), SP.off_ne_cur(dep, c, gg, j, r, hlay, hdep, hj, hr)))
  +e3 = EV.EV.vget_vset_diff(d, m2, U32.add(S.ent_at(dep, c, gg), j), idx, k,
          hd2, hdlt, SP.ent_zf(d, dep, c, gg, j, hlay, hdlt, hfit, hdep, hj), hzi,
          SP.u32_is_eq_sym(idx, U32.add(S.ent_at(dep, c, gg), j), SP.off_ne_ent(dep, c, gg, j, j, hlay, hdep, hj, hj)))
  +e2 = EV.EV.vget_vset_same(d, m1, idx, cur, hd1)
  Equal.trans(U32,
    EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k), idx),
    EV.EV.vget(m3, idx), cur, e4,
    Equal.trans(U32, EV.EV.vget(m3, idx), EV.EV.vget(m2, idx), cur, e3, e2))

def SP.offs_step_ent(+d: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: U32, +cur: U32, +r: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hj: {U32.is_lt(j, 256) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m)) ->
  {EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k),
              U32.add(S.ent_at(dep, c, gg), j)) == k : U32}:
  +idx = U32.add(S.ent_at(dep, c, gg), j)
  +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r), 0)
  +m2 = EV.EV.vset(m1, U32.add(S.off_at(dep, c, gg), j), cur)
  +m3 = EV.EV.vset(m2, idx, k)
  +hd1 = EV.EV.tdepth_vset(d, m, U32.add(S.cnt_at(dep, c, gg), r), 0, hd)
  +hd2 = EV.EV.tdepth_vset(d, m1, U32.add(S.off_at(dep, c, gg), j), cur, hd1)
  +hd3 = EV.EV.tdepth_vset(d, m2, idx, k, hd2)
  +hzi = SP.ent_zf(d, dep, c, gg, j, hlay, hdlt, hfit, hdep, hj)
  +e4 = EV.EV.vget_vset_diff(d, m3, U32.add(S.cur_at(dep, c, gg), r), idx, cur,
          hd3, hdlt, SP.cur_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr), hzi,
          SP.cur_ne_ent(dep, c, gg, r, j, hlay, hdep, hr, hj))
  +e3 = EV.EV.vget_vset_same(d, m2, idx, k, hd2)
  Equal.trans(U32,
    EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k), idx),
    EV.EV.vget(m3, idx), k, e4, e3)

def SP.offs_step_cur(+d: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: U32, +cur: U32, +r: U32, +k: U32,
    +hd: EV.EV.TDepth(d, m)) ->
  {EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k),
              U32.add(S.cur_at(dep, c, gg), r)) == cur : U32}:
  +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r), 0)
  +m2 = EV.EV.vset(m1, U32.add(S.off_at(dep, c, gg), j), cur)
  +m3 = EV.EV.vset(m2, U32.add(S.ent_at(dep, c, gg), j), k)
  +hd1 = EV.EV.tdepth_vset(d, m, U32.add(S.cnt_at(dep, c, gg), r), 0, hd)
  +hd2 = EV.EV.tdepth_vset(d, m1, U32.add(S.off_at(dep, c, gg), j), cur, hd1)
  +hd3 = EV.EV.tdepth_vset(d, m2, U32.add(S.ent_at(dep, c, gg), j), k, hd2)
  EV.EV.vget_vset_same(d, m3, U32.add(S.cur_at(dep, c, gg), r), cur, hd3)

def SP.offs_step_ne(+d: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: U32, +cur: U32, +r: U32, +k: U32, +q: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hj: {U32.is_lt(j, 256) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hq: {U32.is_lt(q, 256) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m)) ->
  {EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k),
              U32.add(S.ne_at(dep, c, gg), q))
   == EV.EV.vget(m, U32.add(S.ne_at(dep, c, gg), q)) : U32}:
  SP.offs_step_frame(d, m, dep, c, gg, j, cur, r, k,
    U32.add(S.ne_at(dep, c, gg), q), hlay, hdlt, hfit, hdep, hj, hr, hd,
    SP.ne_zf(d, dep, c, gg, q, hlay, hdlt, hfit, hdep, hq),
    SP.cnt_ne_ne(dep, c, gg, r, q, hlay, hdep, hr, hq),
    SP.off_ne_ne(dep, c, gg, j, q, hlay, hdep, hj, hq),
    SP.u32_is_eq_sym(U32.add(S.ne_at(dep, c, gg), q), U32.add(S.ent_at(dep, c, gg), j),
      SP.ne_ne_ent(dep, c, gg, q, j, hlay, hdep, hq, hj)),
    SP.cur_ne_ne(dep, c, gg, r, q, hlay, hdep, hr, hq))

# ---------------------------------------------------------------------------
# Agreement and disjointness predicates for `SP.offsv`
# ---------------------------------------------------------------------------

def SP.offs_agrees_ne(+m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++kp:
      Bool.and(SP.offs_agrees_ne(m0, m, dep, c, gg, kp),
        U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)),
                  EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))))

def SP.offs_agrees_ne_refl(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    k: Nat) ->
  {SP.offs_agrees_ne(m0, m0, dep, c, gg, k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      Logic.Proof.and_intro(
        SP.offs_agrees_ne(m0, m0, dep, c, gg, kp),
        U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)),
                  EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))),
        SP.offs_agrees_ne_refl(m0, dep, c, gg, kp),
        Arr.Arr.u32_is_eq_refl(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))))

def SP.offs_agrees_ne_at_step(+m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +kp: Nat, +q: Nat, eq: Bool, +eeq: {eq == Nat.is_eq(q, kp) : Bool},
    +hr: {U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)),
                    EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))) == True{} : Bool},
    +hq: {Nat.is_lt(q, 1n+kp) == True{} : Bool},
    ih: {Nat.is_lt(q, kp) == True{} : Bool} ->
        {EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), q))
         == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)) : U32}) ->
  {EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), q))
   == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)) : U32}:
  match eq:
    case True{}:
      +eqq : {q == kp : Nat} =
        NatProof.NatPrf.is_eq_true(q, kp, Equal.sym(Bool, True{}, Nat.is_eq(q, kp), eeq))
      %Equal.sym(Nat, q, kp, eqq) :
        {EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), _))
         == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), _)) : U32}
      Arr.Arr.u32_is_eq_true(
        EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)),
        EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)), hr)
    case False{}:
      +hlt : {Nat.is_lt(q, kp) == True{} : Bool} =
        SP.nat_lt_of_succ_le(q, kp,
          SP.psum_mono_step_aux(1n+q, kp, SP.nat_succ_le_of_lt(q, 1n+kp, hq),
            Equal.sym(Bool, False{}, Nat.is_eq(q, kp), eeq)))
      ih(hlt)

def SP.offs_agrees_ne_at(+m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +k: Nat, +q: Nat,
    +h: {SP.offs_agrees_ne(m0, m, dep, c, gg, k) == True{} : Bool},
    +hq: {Nat.is_lt(q, k) == True{} : Bool}) ->
  {EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), q))
   == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)) : U32}:
  match k:
    case 0n:
      Empty.absurd(
        {EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), q))
         == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)) : U32},
        NatProof.Nat.not_lt_zero(q, hq))
    case 1n++kp:
      +hl = Logic.Proof.and_true_l(SP.offs_agrees_ne(m0, m, dep, c, gg, kp),
        U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)),
                  EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))), h)
      +hr = Logic.Proof.and_true_r(SP.offs_agrees_ne(m0, m, dep, c, gg, kp),
        U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)),
                  EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))), h)
      SP.offs_agrees_ne_at_step(m0, m, dep, c, gg, kp, q, Nat.is_eq(q, kp), {==}, hr, hq,
        hlt => SP.offs_agrees_ne_at(m0, m, dep, c, gg, kp, q, hl, hlt))

def SP.offs_agrees_ne_step(+d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +dep: U32, +c: U32, +gg: U32, +j: U32, +cur: U32, +r: U32, +k: U32,
    +len: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hj: {U32.is_lt(j, 256) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hlen: {Nat.is_le(len, U32.to_nat(256)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +ha: {SP.offs_agrees_ne(m0, m, dep, c, gg, len) == True{} : Bool}) ->
  {SP.offs_agrees_ne(m0, SP.offs_step(m, dep, c, gg, j, cur, r, k), dep, c, gg, len) == True{} : Bool}:
  match len:
    case 0n:
      {==}
    case 1n++lp:
      +hl = Logic.Proof.and_true_l(SP.offs_agrees_ne(m0, m, dep, c, gg, lp),
        U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), lp)),
                  EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))), ha)
      +hrr = Logic.Proof.and_true_r(SP.offs_agrees_ne(m0, m, dep, c, gg, lp),
        U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), lp)),
                  EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))), ha)
      +hlp_lt : {Nat.is_lt(lp, U32.to_nat(256)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(lp, U32.to_nat(256), hlen)
      +hlp_le : {Nat.is_le(lp, U32.to_nat(256)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(lp, U32.to_nat(256), hlp_lt)
      +hql : {U32.is_lt(U32.from_nat(lp), 256) == True{} : Bool} =
        SP.from_nat_lt_u32(9n, lp, 256, {==}, hlp_lt, {==})
      +em : {EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k),
                        EP.EP.at(S.ne_at(dep, c, gg), lp))
             == EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), lp)) : U32} =
        SP.offs_step_ne(d, m, dep, c, gg, j, cur, r, k, U32.from_nat(lp),
          hlay, hdlt, hfit, hdep, hj, hr, hql, hd)
      +eeq : {U32.is_eq(EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k),
                          EP.EP.at(S.ne_at(dep, c, gg), lp)),
                        EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))) == True{} : Bool} =
        Equal.trans(Bool,
          U32.is_eq(EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k),
                      EP.EP.at(S.ne_at(dep, c, gg), lp)),
                    EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))),
          U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), lp)),
                    EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))),
          True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))),
            EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k),
              EP.EP.at(S.ne_at(dep, c, gg), lp)),
            EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), lp)), em),
          hrr)
      Logic.Proof.and_intro(
        SP.offs_agrees_ne(m0, SP.offs_step(m, dep, c, gg, j, cur, r, k), dep, c, gg, lp),
        U32.is_eq(EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, r, k),
                    EP.EP.at(S.ne_at(dep, c, gg), lp)),
                  EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))),
        SP.offs_agrees_ne_step(d, m0, m, dep, c, gg, j, cur, r, k, lp,
          hlay, hdlt, hfit, hdep, hj, hr, hlp_le, hd, hl),
        eeq)

def SP.offs_agrees_cnt(+m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    rem: Nat, +j: Nat) -> Bool:
  match rem:
    case 0n:
      True{}
    case 1n++rp:
      +r = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j))
      Bool.and(
        U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)),
                  EV.EV.vget(m0, U32.add(S.cnt_at(dep, c, gg), r))),
        SP.offs_agrees_cnt(m0, m, dep, c, gg, rp, 1n+j))

def SP.offs_agrees_cnt_refl(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    rem: Nat, +j: Nat) ->
  {SP.offs_agrees_cnt(m0, m0, dep, c, gg, rem, j) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +r = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j))
      Logic.Proof.and_intro(
        U32.is_eq(EV.EV.vget(m0, U32.add(S.cnt_at(dep, c, gg), r)),
                  EV.EV.vget(m0, U32.add(S.cnt_at(dep, c, gg), r))),
        SP.offs_agrees_cnt(m0, m0, dep, c, gg, rp, 1n+j),
        Arr.Arr.u32_is_eq_refl(EV.EV.vget(m0, U32.add(S.cnt_at(dep, c, gg), r))),
        SP.offs_agrees_cnt_refl(m0, dep, c, gg, rp, 1n+j))

def SP.succ_le_add_succ(+q: Nat, +rp: Nat) ->
  {Nat.is_le(1n+q, Nat.add(q, 1n+rp)) == True{} : Bool}:
  +e1 : {Nat.add(q, 1n+rp) == 1n+Nat.add(q, rp) : Nat} =
    NatProof.NatPrf.add_succ(q, rp)
  NatProof.Nat.is_le_eq_r(1n+q, 1n+Nat.add(q, rp), Nat.add(q, 1n+rp),
    Equal.sym(Nat, Nat.add(q, 1n+rp), 1n+Nat.add(q, rp), e1),
    FT.FT.nat_le_add_l(q, rp))

def SP.add_succ_shift(+q: Nat, +rp: Nat) ->
  {Nat.add(1n+q, rp) == Nat.add(q, 1n+rp) : Nat}:
  Equal.sym(Nat, Nat.add(q, 1n+rp), 1n+Nat.add(q, rp),
    NatProof.NatPrf.add_succ(q, rp))

def SP.offs_agrees_cnt_step(+d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +dep: U32, +c: U32, +gg: U32, +j: U32, +J: Nat, +cur: U32, +k: U32,
    +T: Nat, +rem: Nat, +q: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hj256: {U32.is_lt(j, 256) == True{} : Bool},
    +hJlt: {Nat.is_lt(J, T) == True{} : Bool},
    +hJq: {Nat.is_lt(J, q) == True{} : Bool},
    +hqrem: {Nat.is_le(Nat.add(q, rem), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, T) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +ha: {SP.offs_agrees_cnt(m0, m, dep, c, gg, rem, q) == True{} : Bool}) ->
  {SP.offs_agrees_cnt(m0,
     SP.offs_step(m, dep, c, gg, j, cur,
       EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J)), k),
     dep, c, gg, rem, q) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +rJ = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J))
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))
      +h1 = Logic.Proof.and_true_l(
        U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), rq)),
                  EV.EV.vget(m0, U32.add(S.cnt_at(dep, c, gg), rq))),
        SP.offs_agrees_cnt(m0, m, dep, c, gg, rp, 1n+q), ha)
      +h2 = Logic.Proof.and_true_r(
        U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), rq)),
                  EV.EV.vget(m0, U32.add(S.cnt_at(dep, c, gg), rq))),
        SP.offs_agrees_cnt(m0, m, dep, c, gg, rp, 1n+q), ha)
      +hqlt : {Nat.is_lt(q, T) == True{} : Bool} =
        SP.nat_lt_of_succ_le(q, T,
          NatProof.Nat.is_le_trans(1n+q, Nat.add(q, 1n+rp), T,
            SP.succ_le_add_succ(q, rp), hqrem))
      +hrJ256 : {U32.is_lt(rJ, 256) == True{} : Bool} =
        SP.u32_lt_trans(rJ, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, J, hlt255, hJlt), {==})
      +hrq256 : {U32.is_lt(rq, 256) == True{} : Bool} =
        SP.u32_lt_trans(rq, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, q, hlt255, hqlt), {==})
      +hne_r : {U32.is_eq(rJ, rq) == False{} : Bool} =
        SP.ne_nodup_ne(m0, dep, c, gg, T, J, q, hnd, hJq, hqlt)
      +idx = U32.add(S.cnt_at(dep, c, gg), rq)
      +n1 = SP.cell256_ne_of_ne(G.off_cnt(c, gg), dep, rJ, rq,
              GL.GL.off_cnt_lt(c, gg, hlay), hdep, hrJ256, hrq256, hne_r)
      +n2 = SP.u32_is_eq_sym(idx, U32.add(S.off_at(dep, c, gg), j),
              SP.cnt_ne_off(dep, c, gg, rq, j, hlay, hdep, hrq256, hj256))
      +n3 = SP.u32_is_eq_sym(idx, U32.add(S.ent_at(dep, c, gg), j),
              SP.cnt_ne_ent(dep, c, gg, rq, j, hlay, hdep, hrq256, hj256))
      +n4 = SP.u32_is_eq_sym(idx, U32.add(S.cur_at(dep, c, gg), rJ),
              SP.cnt_ne_cur(dep, c, gg, rq, rJ, hlay, hdep, hrq256, hrJ256))
      +em = SP.offs_step_frame(d, m, dep, c, gg, j, cur, rJ, k, idx,
              hlay, hdlt, hfit, hdep, hj256, hrJ256, hd,
              SP.cnt_zf(d, dep, c, gg, rq, hlay, hdlt, hfit, hdep, hrq256),
              n1, n2, n3, n4)
      +eeq : {U32.is_eq(EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, rJ, k), idx),
                        EV.EV.vget(m0, idx)) == True{} : Bool} =
        Equal.trans(Bool,
          U32.is_eq(EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, rJ, k), idx),
                    EV.EV.vget(m0, idx)),
          U32.is_eq(EV.EV.vget(m, idx), EV.EV.vget(m0, idx)), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, EV.EV.vget(m0, idx)),
            EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, rJ, k), idx),
            EV.EV.vget(m, idx), em), h1)
      +hqrem2 : {Nat.is_le(Nat.add(1n+q, rp), T) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(T, Nat.add(q, 1n+rp), Nat.add(1n+q, rp),
          Equal.sym(Nat, Nat.add(1n+q, rp), Nat.add(q, 1n+rp), SP.add_succ_shift(q, rp)), hqrem)
      +hJq2 : {Nat.is_lt(J, 1n+q) == True{} : Bool} =
        SP.nat_lt_trans(J, q, 1n+q, hJq, NatProof.Nat.is_lt_succ_self(q))
      Logic.Proof.and_intro(
        U32.is_eq(EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur, rJ, k), idx),
                  EV.EV.vget(m0, idx)),
        SP.offs_agrees_cnt(m0, SP.offs_step(m, dep, c, gg, j, cur, rJ, k), dep, c, gg, rp, 1n+q),
        eeq,
        SP.offs_agrees_cnt_step(d, m0, m, dep, c, gg, j, J, cur, k, T, rp, 1n+q,
          hlay, hdlt, hfit, hdep, hj256, hJlt, hJq2, hqrem2, hlt255, hnd, hd, h2))

# Sharp disjointness of a cell `idx` from all writes of `offsets` in iterations `j .. j+rem-1`.
def SP.offs_disj_one(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +idx: U32, +q: Nat) -> Bool:
  +r = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))
  +jq = U32.from_nat(q)
  Bool.and(
    Bool.not(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), r), idx)),
    Bool.and(
      Bool.not(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx)),
      Bool.and(
        Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx)),
        Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), r), idx)))))

def SP.offs_disj(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +idx: U32, rem: Nat, +j: Nat) -> Bool:
  match rem:
    case 0n:
      True{}
    case 1n++rp:
      Bool.and(SP.offs_disj_one(m0, dep, c, gg, idx, j),
        SP.offs_disj(m0, dep, c, gg, idx, rp, 1n+j))

def SP.offs_step_frame_disj(+d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +dep: U32, +c: U32, +gg: U32, +j: U32, +J: Nat, +cur: U32, +k: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hj256: {U32.is_lt(j, 256) == True{} : Bool},
    +hej: {j == U32.from_nat(J) : U32},
    +hr: {U32.is_lt(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J)), 256) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdisj: {SP.offs_disj_one(m0, dep, c, gg, idx, J) == True{} : Bool}) ->
  {EV.EV.vget(SP.offs_step(m, dep, c, gg, j, cur,
     EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J)), k), idx)
   == EV.EV.vget(m, idx) : U32}:
  +r = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J))
  +jq = U32.from_nat(J)
  +b1 = Bool.not(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), r), idx))
  +b2 = Bool.not(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx))
  +b3 = Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx))
  +b4 = Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), r), idx))
  +h1 = Logic.Proof.and_true_l(b1, Bool.and(b2, Bool.and(b3, b4)), hdisj)
  +h234 = Logic.Proof.and_true_r(b1, Bool.and(b2, Bool.and(b3, b4)), hdisj)
  +h2 = Logic.Proof.and_true_l(b2, Bool.and(b3, b4), h234)
  +h34 = Logic.Proof.and_true_r(b2, Bool.and(b3, b4), h234)
  +h3 = Logic.Proof.and_true_l(b3, b4, h34)
  +h4 = Logic.Proof.and_true_r(b3, b4, h34)
  +n1 = SP.not_true_false(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), r), idx), h1)
  +n2q = SP.not_true_false(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx), h2)
  +n3q = SP.not_true_false(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx), h3)
  +n4 = SP.not_true_false(U32.is_eq(U32.add(S.cur_at(dep, c, gg), r), idx), h4)
  +n2 : {U32.is_eq(U32.add(S.off_at(dep, c, gg), j), idx) == False{} : Bool} =
    Equal.trans(Bool, U32.is_eq(U32.add(S.off_at(dep, c, gg), j), idx),
      U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx), False{},
      Equal.cong(U32, Bool, z => U32.is_eq(U32.add(S.off_at(dep, c, gg), z), idx),
        j, jq, hej), n2q)
  +n3 : {U32.is_eq(U32.add(S.ent_at(dep, c, gg), j), idx) == False{} : Bool} =
    Equal.trans(Bool, U32.is_eq(U32.add(S.ent_at(dep, c, gg), j), idx),
      U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx), False{},
      Equal.cong(U32, Bool, z => U32.is_eq(U32.add(S.ent_at(dep, c, gg), z), idx),
        j, jq, hej), n3q)
  SP.offs_step_frame(d, m, dep, c, gg, j, cur, r, k, idx,
    hlay, hdlt, hfit, hdep, hj256, hr, hd, hzi, n1, n2, n3, n4)

# Fuel arithmetic for `SP.offsv`.
def SP.offs_fuel_ge(+t: U32) ->
  {Nat.is_le(Nat.add(Nat.mul(2n, U32.to_nat(t)), 2n), SP.offs_fuel(t)) == True{} : Bool}:
  +T = U32.to_nat(t)
  +h1 : {Nat.is_le(Nat.mul(2n, T), Nat.mul(T, 8n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.mul(2n, T), Nat.mul(8n, T), Nat.mul(T, 8n),
      CB.CB.mul_comm(8n, T),
      CB.CB.is_le_mul_l(2n, 8n, T, {==}))
  SP.nat_le_add2(Nat.mul(2n, T), Nat.mul(T, 8n), 2n, 68n, h1, {==})

def SP.offs_two_step(+fuel: Nat, +j: U32, +t: U32, +dep: U32, +dst: U32,
    +cur: U32, +c: U32, +gg: U32, +gen: U32, +r_old: U32, +m: EV.EV.Tr, +r: U32) ->
  {SP.offsv(2n+fuel, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, r)
   == SP.offsv(fuel, A.sel(A.eq01(U32.inc(j), t), 2, 0), U32.inc(j), t, dep,
        U32.add(dst, EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
        U32.add(cur, EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
        c, gg, gen, r,
        SP.offs_step(m, dep, c, gg, j, cur, r, EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
        EV.EV.vget(
          SP.offs_step(m, dep, c, gg, j, cur, r, EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
          U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(U32.inc(j), t), 0, U32.inc(j)))))
   : EV.EV.Tr}:
  {==}

def SP.offsv_stop(+fuel: Nat, +j: U32, +t: U32, +dep: U32, +dst: U32,
    +cur: U32, +c: U32, +gg: U32, +gen: U32, +r: U32, +m: EV.EV.Tr, +v: U32) ->
  {SP.offsv(fuel, 2, j, t, dep, dst, cur, c, gg, gen, r, m, v) == m : EV.EV.Tr}:
  match fuel:
    case 0n:
      {==}
    case 1n++p:
      {==}

def SP.eq01_true(+a: U32, +b: U32, +e: {a == b : U32}) ->
  {A.eq01(a, b) == 1 : U32}:
  Equal.trans(U32, A.eq01(a, b), FA.FA.b01(U32.is_eq(a, b)), 1,
    FA.FA.eq01_eq(a, b),
    Equal.trans(U32, FA.FA.b01(U32.is_eq(a, b)), FA.FA.b01(U32.is_eq(b, b)), 1,
      Equal.cong(U32, U32, z => FA.FA.b01(U32.is_eq(z, b)), a, b, e),
      Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_eq(b, b), True{},
        Arr.Arr.u32_is_eq_refl(b))))

def SP.eq01_false(+a: U32, +b: U32, +hne: {U32.is_eq(a, b) == False{} : Bool}) ->
  {A.eq01(a, b) == 0 : U32}:
  Equal.trans(U32, A.eq01(a, b), FA.FA.b01(U32.is_eq(a, b)), 0,
    FA.FA.eq01_eq(a, b),
    Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_eq(a, b), False{}, hne))

def SP.nat_2mul_succ(+rp: Nat) ->
  {Nat.mul(2n, 1n+rp) == 2n+Nat.mul(2n, rp) : Nat}:
  +e1 : {Nat.add(1n+rp, Nat.add(1n+rp, 0n)) == Nat.add(1n+rp, 1n+rp) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(1n+rp, z),
      Nat.add(1n+rp, 0n), 1n+rp, NatProof.NatPrf.add_zero(1n+rp))
  +e2 : {Nat.add(1n+rp, 1n+rp) == 2n+Nat.add(rp, rp) : Nat} =
    Equal.cong(Nat, Nat, z => 1n+z,
      Nat.add(rp, 1n+rp), 1n+Nat.add(rp, rp), NatProof.NatPrf.add_succ(rp, rp))
  +e3 : {Nat.add(rp, rp) == Nat.mul(2n, rp) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(rp, z),
      rp, Nat.add(rp, 0n), Equal.sym(Nat, Nat.add(rp, 0n), rp, NatProof.NatPrf.add_zero(rp)))
  Equal.trans(Nat, Nat.mul(2n, 1n+rp), Nat.add(1n+rp, 1n+rp), 2n+Nat.mul(2n, rp),
    e1,
    Equal.trans(Nat, Nat.add(1n+rp, 1n+rp), 2n+Nat.add(rp, rp), 2n+Nat.mul(2n, rp),
      e2, Equal.cong(Nat, Nat, z => 2n+z, Nat.add(rp, rp), Nat.mul(2n, rp), e3)))

# Sharp frame of `SP.offsv` starting at phase 0 with `rem >= 1` iterations left.
def SP.offsv_frame(+rem: Nat, +d: Nat, +fuel: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +dep: U32, +c: U32, +gg: U32, +t: U32, +j: U32, +J: Nat,
    +dst: U32, +cur: U32, +gen: U32, +r_old: U32, +v: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hrem_pos: {Nat.is_lt(0n, rem) == True{} : Bool},
    +hJrem: {Nat.add(J, rem) == U32.to_nat(t) : Nat},
    +hj_nat: {U32.to_nat(j) == J : Nat},
    +hfuel: {Nat.is_le(Nat.mul(2n, rem), fuel) == True{} : Bool},
    +hv: {v == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J)) : U32},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hne: {SP.offs_agrees_ne(m0, m, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hcnt: {SP.offs_agrees_cnt(m0, m, dep, c, gg, rem, J) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdisj: {SP.offs_disj(m0, dep, c, gg, idx, rem, J) == True{} : Bool}) ->
  {EV.EV.vget(SP.offsv(fuel, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v), idx)
   == EV.EV.vget(m, idx) : U32}:
  match rem fuel:
    case 0n _:
      Empty.absurd(
        {EV.EV.vget(SP.offsv(fuel, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v), idx)
         == EV.EV.vget(m, idx) : U32},
        NatProof.Nat.not_lt_zero(0n, hrem_pos))
    case 1n 0n:
      Empty.absurd(
        {EV.EV.vget(SP.offsv(0n, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v), idx)
         == EV.EV.vget(m, idx) : U32},
        Logic.Proof.false_ne_true(hfuel))
    case 1n 1n:
      Empty.absurd(
        {EV.EV.vget(SP.offsv(1n, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v), idx)
         == EV.EV.vget(m, idx) : U32},
        Logic.Proof.false_ne_true(hfuel))
    case 2n++rpp 0n:
      +h2 = NatProof.Nat.is_le_eq_l(0n, Nat.mul(2n, 2n+rpp), 2n+Nat.mul(2n, 1n+rpp),
              SP.nat_2mul_succ(1n+rpp), hfuel)
      Empty.absurd(
        {EV.EV.vget(SP.offsv(0n, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v), idx)
         == EV.EV.vget(m, idx) : U32},
        Logic.Proof.false_ne_true(h2))
    case 2n++rpp 1n:
      +h2 = NatProof.Nat.is_le_eq_l(1n, Nat.mul(2n, 2n+rpp), 2n+Nat.mul(2n, 1n+rpp),
              SP.nat_2mul_succ(1n+rpp), hfuel)
      Empty.absurd(
        {EV.EV.vget(SP.offsv(1n, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v), idx)
         == EV.EV.vget(m, idx) : U32},
        Logic.Proof.false_ne_true(h2))
    case 1n 2n++f2:
      +T = U32.to_nat(t)
      +hJlt : {Nat.is_lt(J, T) == True{} : Bool} =
        SP.nat_lt_of_succ_le(J, T,
          NatProof.Nat.is_le_eq_r(1n+J, Nat.add(J, 1n), T, hJrem,
            SP.succ_le_add_succ(J, 0n)))
      +hJ256 : {Nat.is_lt(J, U32.to_nat(256)) == True{} : Bool} =
        SP.nat_lt_trans(J, T, U32.to_nat(256), hJlt, SP.nat_lt_of_u32(t, 256, ht256))
      +hj256 : {U32.is_lt(j, 256) == True{} : Bool} =
        SP.u32_lt_of_nat(j, 256,
          SP.nat_lt_eq_l(J, U32.to_nat(j), U32.to_nat(256),
            Equal.sym(Nat, U32.to_nat(j), J, hj_nat), hJ256))
      +hej : {j == U32.from_nat(J) : U32} =
        SP.u32_eq_of_to_nat_eq(j, U32.from_nat(J),
          Equal.trans(Nat, U32.to_nat(j), J, U32.to_nat(U32.from_nat(J)),
            hj_nat, Equal.sym(Nat, U32.to_nat(U32.from_nat(J)), J,
              SP.from_nat_to_nat_256(J, hJ256))))
      +r = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J))
      +hr256 : {U32.is_lt(r, 256) == True{} : Bool} =
        SP.u32_lt_trans(r, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, J, hlt255, hJlt), {==})
      +k = EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))
      +m5 = SP.offs_step(m, dep, c, gg, j, cur, r, k)
      +j2 = U32.inc(j)
      +hj2_nat : {U32.to_nat(j2) == 1n+J : Nat} =
        Equal.trans(Nat, U32.to_nat(j2), 1n+U32.to_nat(j), 1n+J,
          SP.u32_inc_nat_of_lt30(j, SP.u32_lt_trans(j, 256, 1073741824, hj256, {==})),
          Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(j), J, hj_nat))
      +hdisj1 = Logic.Proof.and_true_l(
        SP.offs_disj_one(m0, dep, c, gg, idx, J),
        SP.offs_disj(m0, dep, c, gg, idx, 0n, 1n+J), hdisj)
      +ef_step : {EV.EV.vget(m5, idx) == EV.EV.vget(m, idx) : U32} =
        SP.offs_step_frame_disj(d, m0, m, dep, c, gg, j, J, cur, k, idx,
          hlay, hdlt, hfit, hdep, hj256, hej, hr256, hd, hzi, hdisj1)
      +ew_v : {SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v)
               == SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, r) : EV.EV.Tr} =
        Equal.cong(U32, EV.EV.Tr,
          z => SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, z), v, r, hv)
      +ej2t : {j2 == t : U32} =
        SP.u32_eq_of_to_nat_eq(j2, t,
          Equal.trans(Nat, U32.to_nat(j2), 1n+J, T, hj2_nat,
            Equal.trans(Nat, 1n+J, Nat.add(J, 1n), T,
              Equal.sym(Nat, Nat.add(J, 1n), 1n+J,
                Equal.trans(Nat, Nat.add(J, 1n), 1n+Nat.add(J, 0n), 1n+J,
                  NatProof.NatPrf.add_succ(J, 0n),
                  Equal.cong(Nat, Nat, z => 1n+z, Nat.add(J, 0n), J, NatProof.NatPrf.add_zero(J)))),
              hJrem)))
      +elast : {A.eq01(j2, t) == 1 : U32} = SP.eq01_true(j2, t, ej2t)
      +eph : {A.sel(A.eq01(j2, t), 2, 0) == 2 : U32} =
        Equal.trans(U32, A.sel(A.eq01(j2, t), 2, 0), A.sel(1, 2, 0), 2,
          Equal.cong(U32, U32, z => A.sel(z, 2, 0), A.eq01(j2, t), 1, elast),
          FA.FA.sel_true(2, 0))
      +em_end : {SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v)
                 == m5 : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr,
          SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v),
          SP.offsv(f2, A.sel(A.eq01(j2, t), 2, 0), j2, t, dep,
            U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
            EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
          m5,
          Equal.trans(EV.EV.Tr,
            SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v),
            SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, r),
            SP.offsv(f2, A.sel(A.eq01(j2, t), 2, 0), j2, t, dep,
              U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
            ew_v, SP.offs_two_step(f2, j, t, dep, dst, cur, c, gg, gen, r_old, m, r)),
          Equal.trans(EV.EV.Tr,
            SP.offsv(f2, A.sel(A.eq01(j2, t), 2, 0), j2, t, dep,
              U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
            SP.offsv(f2, 2, j2, t, dep,
              U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
            m5,
            Equal.cong(U32, EV.EV.Tr,
              z => SP.offsv(f2, z, j2, t, dep, U32.add(dst, k), U32.add(cur, k),
                     c, gg, gen, r, m5,
                     EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
              A.sel(A.eq01(j2, t), 2, 0), 2, eph),
            SP.offsv_stop(f2, j2, t, dep, U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2))))))
      Equal.trans(U32,
        EV.EV.vget(SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v), idx),
        EV.EV.vget(m5, idx), EV.EV.vget(m, idx),
        Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, idx),
          SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v), m5, em_end),
        ef_step)
    case 2n++rpp 2n++f2:
      +T = U32.to_nat(t)
      +hJlt : {Nat.is_lt(J, T) == True{} : Bool} =
        SP.nat_lt_of_succ_le(J, T,
          NatProof.Nat.is_le_eq_r(1n+J, Nat.add(J, 2n+rpp), T, hJrem,
            SP.succ_le_add_succ(J, 1n+rpp)))
      +hJ256 : {Nat.is_lt(J, U32.to_nat(256)) == True{} : Bool} =
        SP.nat_lt_trans(J, T, U32.to_nat(256), hJlt, SP.nat_lt_of_u32(t, 256, ht256))
      +hj256 : {U32.is_lt(j, 256) == True{} : Bool} =
        SP.u32_lt_of_nat(j, 256,
          SP.nat_lt_eq_l(J, U32.to_nat(j), U32.to_nat(256),
            Equal.sym(Nat, U32.to_nat(j), J, hj_nat), hJ256))
      +hej : {j == U32.from_nat(J) : U32} =
        SP.u32_eq_of_to_nat_eq(j, U32.from_nat(J),
          Equal.trans(Nat, U32.to_nat(j), J, U32.to_nat(U32.from_nat(J)),
            hj_nat, Equal.sym(Nat, U32.to_nat(U32.from_nat(J)), J,
              SP.from_nat_to_nat_256(J, hJ256))))
      +r = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J))
      +hr256 : {U32.is_lt(r, 256) == True{} : Bool} =
        SP.u32_lt_trans(r, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, J, hlt255, hJlt), {==})
      +k = EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))
      +m5 = SP.offs_step(m, dep, c, gg, j, cur, r, k)
      +hd5 = SP.offs_step_depth(d, m, dep, c, gg, j, cur, r, k, hd)
      +j2 = U32.inc(j)
      +hj2_nat : {U32.to_nat(j2) == 1n+J : Nat} =
        Equal.trans(Nat, U32.to_nat(j2), 1n+U32.to_nat(j), 1n+J,
          SP.u32_inc_nat_of_lt30(j, SP.u32_lt_trans(j, 256, 1073741824, hj256, {==})),
          Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(j), J, hj_nat))
      +hdisj1 = Logic.Proof.and_true_l(
        SP.offs_disj_one(m0, dep, c, gg, idx, J),
        SP.offs_disj(m0, dep, c, gg, idx, 1n+rpp, 1n+J), hdisj)
      +hdisj_r = Logic.Proof.and_true_r(
        SP.offs_disj_one(m0, dep, c, gg, idx, J),
        SP.offs_disj(m0, dep, c, gg, idx, 1n+rpp, 1n+J), hdisj)
      +ef_step : {EV.EV.vget(m5, idx) == EV.EV.vget(m, idx) : U32} =
        SP.offs_step_frame_disj(d, m0, m, dep, c, gg, j, J, cur, k, idx,
          hlay, hdlt, hfit, hdep, hj256, hej, hr256, hd, hzi, hdisj1)
      +hf2 : {Nat.is_le(Nat.mul(2n, 1n+rpp), f2) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(2n+f2, Nat.mul(2n, 2n+rpp), 2n+Nat.mul(2n, 1n+rpp),
          SP.nat_2mul_succ(1n+rpp), hfuel)
      +ew_v : {SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v)
               == SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, r) : EV.EV.Tr} =
        Equal.cong(U32, EV.EV.Tr,
          z => SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, z), v, r, hv)
      +hJrem2 : {Nat.add(1n+J, 1n+rpp) == T : Nat} =
        Equal.trans(Nat, Nat.add(1n+J, 1n+rpp), Nat.add(J, 1n+(1n+rpp)), T,
          SP.add_succ_shift(J, 1n+rpp), hJrem)
      +hJ2lt : {Nat.is_lt(1n+J, T) == True{} : Bool} =
        SP.nat_lt_of_succ_le(1n+J, T,
          NatProof.Nat.is_le_eq_r(1n+(1n+J), Nat.add(1n+J, 1n+rpp), T, hJrem2,
            SP.succ_le_add_succ(1n+J, rpp)))
      +hj2_lt_t : {Nat.is_lt(U32.to_nat(j2), T) == True{} : Bool} =
        SP.nat_lt_eq_l(1n+J, U32.to_nat(j2), T,
          Equal.sym(Nat, U32.to_nat(j2), 1n+J, hj2_nat), hJ2lt)
      +elast : {A.eq01(j2, t) == 0 : U32} =
        SP.eq01_false(j2, t, GL.GL.ne_idx(j2, t, hj2_lt_t))
      +eph : {A.sel(A.eq01(j2, t), 2, 0) == 0 : U32} =
        Equal.trans(U32, A.sel(A.eq01(j2, t), 2, 0), A.sel(0, 2, 0), 0,
          Equal.cong(U32, U32, z => A.sel(z, 2, 0), A.eq01(j2, t), 0, elast),
          FA.FA.sel_false(2, 0))
      +enx : {A.sel(A.eq01(j2, t), 0, j2) == j2 : U32} =
        Equal.trans(U32, A.sel(A.eq01(j2, t), 0, j2), A.sel(0, 0, j2), j2,
          Equal.cong(U32, U32, z => A.sel(z, 0, j2), A.eq01(j2, t), 0, elast),
          FA.FA.sel_false(0, j2))
      +hTle256 : {Nat.is_le(T, U32.to_nat(256)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(T, U32.to_nat(256), SP.nat_lt_of_u32(t, 256, ht256))
      +hne5 = SP.offs_agrees_ne_step(d, m0, m, dep, c, gg, j, cur, r, k, T,
                hlay, hdlt, hfit, hdep, hj256, hr256, hTle256, hd, hne)
      +hcnt_tail = Logic.Proof.and_true_r(
        U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)),
                  EV.EV.vget(m0, U32.add(S.cnt_at(dep, c, gg), r))),
        SP.offs_agrees_cnt(m0, m, dep, c, gg, 1n+rpp, 1n+J), hcnt)
      +hcnt5 = SP.offs_agrees_cnt_step(d, m0, m, dep, c, gg, j, J, cur, k, T, 1n+rpp, 1n+J,
                 hlay, hdlt, hfit, hdep, hj256, hJlt, NatProof.Nat.is_lt_succ_self(J),
                 NatProof.Nat.is_le_eq_l(T, T, Nat.add(1n+J, 1n+rpp),
                   Equal.sym(Nat, Nat.add(1n+J, 1n+rpp), T, hJrem2), NatProof.Nat.is_le_refl(T)),
                 hlt255, hnd, hd, hcnt_tail)
      +hJ2_256 : {Nat.is_lt(1n+J, U32.to_nat(256)) == True{} : Bool} =
        SP.nat_lt_trans(1n+J, T, U32.to_nat(256), hJ2lt, SP.nat_lt_of_u32(t, 256, ht256))
      +ej2_fn : {j2 == U32.from_nat(1n+J) : U32} =
        SP.u32_eq_of_to_nat_eq(j2, U32.from_nat(1n+J),
          Equal.trans(Nat, U32.to_nat(j2), 1n+J, U32.to_nat(U32.from_nat(1n+J)),
            hj2_nat, Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+J)), 1n+J,
              SP.from_nat_to_nat_256(1n+J, hJ2_256))))
      +hv2 : {EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), j2))
              == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), 1n+J)) : U32} =
        Equal.trans(U32,
          EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), j2)),
          EV.EV.vget(m5, EP.EP.at(S.ne_at(dep, c, gg), 1n+J)),
          EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), 1n+J)),
          Equal.cong(U32, U32, z => EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), z)),
            j2, U32.from_nat(1n+J), ej2_fn),
          SP.offs_agrees_ne_at(m0, m5, dep, c, gg, T, 1n+J, hne5, hJ2lt))
      +estep : {SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v)
                == SP.offsv(f2, 0, j2, t, dep, U32.add(dst, k), U32.add(cur, k),
                     c, gg, gen, r, m5, EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), j2))) : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr,
          SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v),
          SP.offsv(f2, A.sel(A.eq01(j2, t), 2, 0), j2, t, dep,
            U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
            EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
          SP.offsv(f2, 0, j2, t, dep, U32.add(dst, k), U32.add(cur, k),
            c, gg, gen, r, m5, EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), j2))),
          Equal.trans(EV.EV.Tr,
            SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v),
            SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, r),
            SP.offsv(f2, A.sel(A.eq01(j2, t), 2, 0), j2, t, dep,
              U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
            ew_v, SP.offs_two_step(f2, j, t, dep, dst, cur, c, gg, gen, r_old, m, r)),
          Equal.trans(EV.EV.Tr,
            SP.offsv(f2, A.sel(A.eq01(j2, t), 2, 0), j2, t, dep,
              U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
            SP.offsv(f2, 0, j2, t, dep,
              U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
            SP.offsv(f2, 0, j2, t, dep,
              U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), j2))),
            Equal.cong(U32, EV.EV.Tr,
              z => SP.offsv(f2, z, j2, t, dep, U32.add(dst, k), U32.add(cur, k),
                     c, gg, gen, r, m5,
                     EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
              A.sel(A.eq01(j2, t), 2, 0), 0, eph),
            Equal.cong(U32, EV.EV.Tr,
              z => SP.offsv(f2, 0, j2, t, dep, U32.add(dst, k), U32.add(cur, k),
                     c, gg, gen, r, m5, EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), z))),
              A.sel(A.eq01(j2, t), 0, j2), j2, enx)))
      +ih : {EV.EV.vget(
               SP.offsv(f2, 0, j2, t, dep, U32.add(dst, k), U32.add(cur, k),
                 c, gg, gen, r, m5, EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), j2))), idx)
             == EV.EV.vget(m5, idx) : U32} =
        SP.offsv_frame(1n+rpp, d, f2, m0, m5, dep, c, gg, t, j2, 1n+J,
          U32.add(dst, k), U32.add(cur, k), gen, r,
          EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), j2)), idx,
          hlay, hdlt, hfit, hdep, ht256, {==}, hJrem2, hj2_nat, hf2, hv2,
          hlt255, hnd, hne5, hcnt5, hd5, hzi, hdisj_r)
      Equal.trans(U32,
        EV.EV.vget(SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v), idx),
        EV.EV.vget(m5, idx), EV.EV.vget(m, idx),
        Equal.trans(U32,
          EV.EV.vget(SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v), idx),
          EV.EV.vget(SP.offsv(f2, 0, j2, t, dep, U32.add(dst, k), U32.add(cur, k),
            c, gg, gen, r, m5, EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), j2))), idx),
          EV.EV.vget(m5, idx),
          Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, idx),
            SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v),
            SP.offsv(f2, 0, j2, t, dep, U32.add(dst, k), U32.add(cur, k),
              c, gg, gen, r, m5, EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), j2))), estep),
          ih),
        ef_step)

# Disjointness builders for the 4 cells written at iteration `J` against future iterations `q > J`.
def SP.offs_disj_mk(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +idx: U32, +q: Nat,
    +n1: {U32.is_eq(U32.add(S.cnt_at(dep, c, gg), EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))), idx) == False{} : Bool},
    +n2: {U32.is_eq(U32.add(S.off_at(dep, c, gg), U32.from_nat(q)), idx) == False{} : Bool},
    +n3: {U32.is_eq(U32.add(S.ent_at(dep, c, gg), U32.from_nat(q)), idx) == False{} : Bool},
    +n4: {U32.is_eq(U32.add(S.cur_at(dep, c, gg), EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))), idx) == False{} : Bool}) ->
  {SP.offs_disj_one(m0, dep, c, gg, idx, q) == True{} : Bool}:
  +r = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))
  +jq = U32.from_nat(q)
  +b1 = Bool.not(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), r), idx))
  +b2 = Bool.not(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx))
  +b3 = Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx))
  +b4 = Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), r), idx))
  Logic.Proof.and_intro(b1, Bool.and(b2, Bool.and(b3, b4)),
    SP.not_of_false(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), r), idx), n1),
    Logic.Proof.and_intro(b2, Bool.and(b3, b4),
      SP.not_of_false(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx), n2),
      Logic.Proof.and_intro(b3, b4,
        SP.not_of_false(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx), n3),
        SP.not_of_false(U32.is_eq(U32.add(S.cur_at(dep, c, gg), r), idx), n4))))

def SP.offs_disj_off(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +J: Nat, +T: Nat, +rem: Nat, +q: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hT256: {Nat.is_le(T, U32.to_nat(256)) == True{} : Bool},
    +hJlt: {Nat.is_lt(J, T) == True{} : Bool},
    +hJq: {Nat.is_lt(J, q) == True{} : Bool},
    +hqrem: {Nat.is_le(Nat.add(q, rem), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool}) ->
  {SP.offs_disj(m0, dep, c, gg, EP.EP.at(S.off_at(dep, c, gg), J), rem, q) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +hqlt = SP.nat_lt_of_succ_le(q, T,
                NatProof.Nat.is_le_trans(1n+q, Nat.add(q, 1n+rp), T, SP.succ_le_add_succ(q, rp), hqrem))
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))
      +hrq = SP.u32_lt_trans(rq, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, q, hlt255, hqlt), {==})
      +hJ256 = NatProof.Nat.is_lt_le_trans(J, T, U32.to_nat(256), hJlt, hT256)
      +hq256 = NatProof.Nat.is_lt_le_trans(q, T, U32.to_nat(256), hqlt, hT256)
      +jJ = U32.from_nat(J)
      +jq = U32.from_nat(q)
      +hjJ = SP.from_nat_lt_u32(9n, J, 256, {==}, hJ256, {==})
      +hjq = SP.from_nat_lt_u32(9n, q, 256, {==}, hq256, {==})
      +idx = U32.add(S.off_at(dep, c, gg), jJ)
      +n1 = SP.cnt_ne_off(dep, c, gg, rq, jJ, hlay, hdep, hrq, hjJ)
      +hneJq : {U32.is_eq(jq, jJ) == False{} : Bool} =
        GL.GL.ne_idx_sym(jq, jJ,
          SP.nat_lt_eq_r(U32.to_nat(jJ), q, U32.to_nat(jq),
            Equal.sym(Nat, U32.to_nat(jq), q, SP.from_nat_to_nat_256(q, hq256)),
            SP.nat_lt_eq_l(J, U32.to_nat(jJ), q,
              Equal.sym(Nat, U32.to_nat(jJ), J, SP.from_nat_to_nat_256(J, hJ256)), hJq)))
      +n2 = SP.cell256_ne_of_ne(G.off_off(c, gg), dep, jq, jJ,
              GL.GL.off_off_lt(c, gg, hlay), hdep, hjq, hjJ, hneJq)
      +n3 = SP.u32_is_eq_sym(idx, U32.add(S.ent_at(dep, c, gg), jq),
              SP.off_ne_ent(dep, c, gg, jJ, jq, hlay, hdep, hjJ, hjq))
      +n4 = SP.u32_is_eq_sym(idx, U32.add(S.cur_at(dep, c, gg), rq),
              SP.off_ne_cur(dep, c, gg, jJ, rq, hlay, hdep, hjJ, hrq))
      +hqrem2 = NatProof.Nat.is_le_eq_l(T, Nat.add(q, 1n+rp), Nat.add(1n+q, rp),
                  Equal.sym(Nat, Nat.add(1n+q, rp), Nat.add(q, 1n+rp), SP.add_succ_shift(q, rp)), hqrem)
      +hJq2 = SP.nat_lt_trans(J, q, 1n+q, hJq, NatProof.Nat.is_lt_succ_self(q))
      Logic.Proof.and_intro(
        SP.offs_disj_one(m0, dep, c, gg, idx, q),
        SP.offs_disj(m0, dep, c, gg, idx, rp, 1n+q),
        SP.offs_disj_mk(m0, dep, c, gg, idx, q, n1, n2, n3, n4),
        SP.offs_disj_off(m0, dep, c, gg, J, T, rp, 1n+q, hlay, hdep, hT256, hJlt, hJq2, hqrem2, hlt255))

def SP.offs_disj_ent(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +J: Nat, +T: Nat, +rem: Nat, +q: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hT256: {Nat.is_le(T, U32.to_nat(256)) == True{} : Bool},
    +hJlt: {Nat.is_lt(J, T) == True{} : Bool},
    +hJq: {Nat.is_lt(J, q) == True{} : Bool},
    +hqrem: {Nat.is_le(Nat.add(q, rem), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool}) ->
  {SP.offs_disj(m0, dep, c, gg, EP.EP.at(S.ent_at(dep, c, gg), J), rem, q) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +hqlt = SP.nat_lt_of_succ_le(q, T,
                NatProof.Nat.is_le_trans(1n+q, Nat.add(q, 1n+rp), T, SP.succ_le_add_succ(q, rp), hqrem))
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))
      +hrq = SP.u32_lt_trans(rq, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, q, hlt255, hqlt), {==})
      +hJ256 = NatProof.Nat.is_lt_le_trans(J, T, U32.to_nat(256), hJlt, hT256)
      +hq256 = NatProof.Nat.is_lt_le_trans(q, T, U32.to_nat(256), hqlt, hT256)
      +jJ = U32.from_nat(J)
      +jq = U32.from_nat(q)
      +hjJ = SP.from_nat_lt_u32(9n, J, 256, {==}, hJ256, {==})
      +hjq = SP.from_nat_lt_u32(9n, q, 256, {==}, hq256, {==})
      +idx = U32.add(S.ent_at(dep, c, gg), jJ)
      +n1 = SP.cnt_ne_ent(dep, c, gg, rq, jJ, hlay, hdep, hrq, hjJ)
      +n2 = SP.off_ne_ent(dep, c, gg, jq, jJ, hlay, hdep, hjq, hjJ)
      +hneJq : {U32.is_eq(jq, jJ) == False{} : Bool} =
        GL.GL.ne_idx_sym(jq, jJ,
          SP.nat_lt_eq_r(U32.to_nat(jJ), q, U32.to_nat(jq),
            Equal.sym(Nat, U32.to_nat(jq), q, SP.from_nat_to_nat_256(q, hq256)),
            SP.nat_lt_eq_l(J, U32.to_nat(jJ), q,
              Equal.sym(Nat, U32.to_nat(jJ), J, SP.from_nat_to_nat_256(J, hJ256)), hJq)))
      +n3 = SP.cell256_ne_of_ne(G.off_ent(c, gg), dep, jq, jJ,
              GL.GL.off_ent_lt(c, gg, hlay), hdep, hjq, hjJ, hneJq)
      +n4 = SP.cur_ne_ent(dep, c, gg, rq, jJ, hlay, hdep, hrq, hjJ)
      +hqrem2 = NatProof.Nat.is_le_eq_l(T, Nat.add(q, 1n+rp), Nat.add(1n+q, rp),
                  Equal.sym(Nat, Nat.add(1n+q, rp), Nat.add(q, 1n+rp), SP.add_succ_shift(q, rp)), hqrem)
      +hJq2 = SP.nat_lt_trans(J, q, 1n+q, hJq, NatProof.Nat.is_lt_succ_self(q))
      Logic.Proof.and_intro(
        SP.offs_disj_one(m0, dep, c, gg, idx, q),
        SP.offs_disj(m0, dep, c, gg, idx, rp, 1n+q),
        SP.offs_disj_mk(m0, dep, c, gg, idx, q, n1, n2, n3, n4),
        SP.offs_disj_ent(m0, dep, c, gg, J, T, rp, 1n+q, hlay, hdep, hT256, hJlt, hJq2, hqrem2, hlt255))

def SP.offs_disj_cur(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +J: Nat, +T: Nat, +rem: Nat, +q: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hT256: {Nat.is_le(T, U32.to_nat(256)) == True{} : Bool},
    +hJlt: {Nat.is_lt(J, T) == True{} : Bool},
    +hJq: {Nat.is_lt(J, q) == True{} : Bool},
    +hqrem: {Nat.is_le(Nat.add(q, rem), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, T) == True{} : Bool}) ->
  {SP.offs_disj(m0, dep, c, gg,
     U32.add(S.cur_at(dep, c, gg), EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J))),
     rem, q) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +hqlt = SP.nat_lt_of_succ_le(q, T,
                NatProof.Nat.is_le_trans(1n+q, Nat.add(q, 1n+rp), T, SP.succ_le_add_succ(q, rp), hqrem))
      +rJ = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J))
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))
      +hrJ = SP.u32_lt_trans(rJ, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, J, hlt255, hJlt), {==})
      +hrq = SP.u32_lt_trans(rq, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, q, hlt255, hqlt), {==})
      +hq256 = NatProof.Nat.is_lt_le_trans(q, T, U32.to_nat(256), hqlt, hT256)
      +jq = U32.from_nat(q)
      +hjq = SP.from_nat_lt_u32(9n, q, 256, {==}, hq256, {==})
      +idx = U32.add(S.cur_at(dep, c, gg), rJ)
      +n1 = SP.cnt_ne_cur(dep, c, gg, rq, rJ, hlay, hdep, hrq, hrJ)
      +n2 = SP.off_ne_cur(dep, c, gg, jq, rJ, hlay, hdep, hjq, hrJ)
      +n3 = SP.u32_is_eq_sym(idx, U32.add(S.ent_at(dep, c, gg), jq),
              SP.cur_ne_ent(dep, c, gg, rJ, jq, hlay, hdep, hrJ, hjq))
      +n4 = SP.cell256_ne_of_ne(G.off_h1(c, gg), dep, rq, rJ,
              GL.GL.off_h1_lt(c, gg, hlay), hdep, hrq, hrJ,
              SP.u32_is_eq_sym(rJ, rq, SP.ne_nodup_ne(m0, dep, c, gg, T, J, q, hnd, hJq, hqlt)))
      +hqrem2 = NatProof.Nat.is_le_eq_l(T, Nat.add(q, 1n+rp), Nat.add(1n+q, rp),
                  Equal.sym(Nat, Nat.add(1n+q, rp), Nat.add(q, 1n+rp), SP.add_succ_shift(q, rp)), hqrem)
      +hJq2 = SP.nat_lt_trans(J, q, 1n+q, hJq, NatProof.Nat.is_lt_succ_self(q))
      Logic.Proof.and_intro(
        SP.offs_disj_one(m0, dep, c, gg, idx, q),
        SP.offs_disj(m0, dep, c, gg, idx, rp, 1n+q),
        SP.offs_disj_mk(m0, dep, c, gg, idx, q, n1, n2, n3, n4),
        SP.offs_disj_cur(m0, dep, c, gg, J, T, rp, 1n+q, hlay, hdep, hT256, hJlt, hJq2, hqrem2, hlt255, hnd))

def SP.offs_disj_cnt(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +J: Nat, +T: Nat, +rem: Nat, +q: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hT256: {Nat.is_le(T, U32.to_nat(256)) == True{} : Bool},
    +hJlt: {Nat.is_lt(J, T) == True{} : Bool},
    +hJq: {Nat.is_lt(J, q) == True{} : Bool},
    +hqrem: {Nat.is_le(Nat.add(q, rem), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, T) == True{} : Bool}) ->
  {SP.offs_disj(m0, dep, c, gg,
     U32.add(S.cnt_at(dep, c, gg), EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J))),
     rem, q) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +hqlt = SP.nat_lt_of_succ_le(q, T,
                NatProof.Nat.is_le_trans(1n+q, Nat.add(q, 1n+rp), T, SP.succ_le_add_succ(q, rp), hqrem))
      +rJ = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J))
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))
      +hrJ = SP.u32_lt_trans(rJ, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, J, hlt255, hJlt), {==})
      +hrq = SP.u32_lt_trans(rq, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, q, hlt255, hqlt), {==})
      +hq256 = NatProof.Nat.is_lt_le_trans(q, T, U32.to_nat(256), hqlt, hT256)
      +jq = U32.from_nat(q)
      +hjq = SP.from_nat_lt_u32(9n, q, 256, {==}, hq256, {==})
      +idx = U32.add(S.cnt_at(dep, c, gg), rJ)
      +n1 = SP.cell256_ne_of_ne(G.off_cnt(c, gg), dep, rq, rJ,
              GL.GL.off_cnt_lt(c, gg, hlay), hdep, hrq, hrJ,
              SP.u32_is_eq_sym(rJ, rq, SP.ne_nodup_ne(m0, dep, c, gg, T, J, q, hnd, hJq, hqlt)))
      +n2 = SP.u32_is_eq_sym(idx, U32.add(S.off_at(dep, c, gg), jq),
              SP.cnt_ne_off(dep, c, gg, rJ, jq, hlay, hdep, hrJ, hjq))
      +n3 = SP.u32_is_eq_sym(idx, U32.add(S.ent_at(dep, c, gg), jq),
              SP.cnt_ne_ent(dep, c, gg, rJ, jq, hlay, hdep, hrJ, hjq))
      +n4 = SP.u32_is_eq_sym(idx, U32.add(S.cur_at(dep, c, gg), rq),
              SP.cnt_ne_cur(dep, c, gg, rJ, rq, hlay, hdep, hrJ, hrq))
      +hqrem2 = NatProof.Nat.is_le_eq_l(T, Nat.add(q, 1n+rp), Nat.add(1n+q, rp),
                  Equal.sym(Nat, Nat.add(1n+q, rp), Nat.add(q, 1n+rp), SP.add_succ_shift(q, rp)), hqrem)
      +hJq2 = SP.nat_lt_trans(J, q, 1n+q, hJq, NatProof.Nat.is_lt_succ_self(q))
      Logic.Proof.and_intro(
        SP.offs_disj_one(m0, dep, c, gg, idx, q),
        SP.offs_disj(m0, dep, c, gg, idx, rp, 1n+q),
        SP.offs_disj_mk(m0, dep, c, gg, idx, q, n1, n2, n3, n4),
        SP.offs_disj_cnt(m0, dep, c, gg, J, T, rp, 1n+q, hlay, hdep, hT256, hJlt, hJq2, hqrem2, hlt255, hnd))

# Postcondition record for index `q` after `offsets`:
#   off[dep][q] == cur_q, cur[dep][ne[q]] == cur_q, ent[dep][q] == cnt[ne[q]],
#   cnt[dep][ne[q]] == 0, where to_nat(cur_q) == to_nat(dst0) + psum(q).
def SP.OffsCell(+m0: EV.EV.Tr, +m_end: EV.EV.Tr, +dep: U32, +dst0: U32,
    +c: U32, +gg: U32, +q: Nat) -> Data:
  +r = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))
  +k = EV.EV.vget(m0, U32.add(S.cnt_at(dep, c, gg), r))
  +o = EV.EV.vget(m_end, EP.EP.at(S.off_at(dep, c, gg), q))
  Arr.Arr.DPair<
    {U32.to_nat(o) == Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, q)) : Nat},
    Arr.Arr.DPair<
      {EV.EV.vget(m_end, U32.add(S.cur_at(dep, c, gg), r)) == o : U32},
      Arr.Arr.DPair<
        {EV.EV.vget(m_end, EP.EP.at(S.ent_at(dep, c, gg), q)) == k : U32},
        {EV.EV.vget(m_end, U32.add(S.cnt_at(dep, c, gg), r)) == 0 : U32}>>>

def SP.nat_lt_of_le_ne(+a: Nat, +b: Nat,
    +hle: {Nat.is_le(a, b) == True{} : Bool},
    +hne: {Nat.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        Logic.Proof.true_ne_false(hne))
    case 0n 1n++bp:
      {==}
    case 1n++ap 0n:
      Empty.absurd({Nat.is_lt(1n+ap, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(hle))
    case 1n++ap 1n++bp:
      SP.nat_lt_of_le_ne(ap, bp, hle, hne)

def SP.nat_le_of_lt_or_eq_split(-T: Type, +J: Nat, +q: Nat, eq: Bool,
    +eeq: {eq == Nat.is_eq(J, q) : Bool},
    +hle: {Nat.is_le(J, q) == True{} : Bool},
    keq: {J == q : Nat} -> T,
    klt: {Nat.is_le(1n+J, q) == True{} : Bool} -> T) -> T:
  match eq:
    case True{}:
      keq(NatProof.NatPrf.is_eq_true(J, q, Equal.sym(Bool, True{}, Nat.is_eq(J, q), eeq)))
    case False{}:
      +hne = Equal.sym(Bool, False{}, Nat.is_eq(J, q), eeq)
      klt(SP.nat_succ_le_of_lt(J, q,
            SP.nat_lt_of_le_ne(J, q, hle, hne)))

# Main loop specification of `SP.offsv` for any target `q` with `J <= q < t`.
def SP.offsv_at(+rem: Nat, +d: Nat, +fuel: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +dep: U32, +dst0: U32, +c: U32, +gg: U32, +t: U32, +j: U32, +J: Nat,
    +dst: U32, +cur: U32, +gen: U32, +r_old: U32, +v: U32, +q: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hsum: {Nat.is_le(Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, U32.to_nat(t))),
                      U32.to_nat(G.total_size(c, gg))) == True{} : Bool},
    +hrem_pos: {Nat.is_lt(0n, rem) == True{} : Bool},
    +hJrem: {Nat.add(J, rem) == U32.to_nat(t) : Nat},
    +hj_nat: {U32.to_nat(j) == J : Nat},
    +hcur: {U32.to_nat(cur) == Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, J)) : Nat},
    +hfuel: {Nat.is_le(Nat.mul(2n, rem), fuel) == True{} : Bool},
    +hv: {v == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J)) : U32},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hne: {SP.offs_agrees_ne(m0, m, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hcnt: {SP.offs_agrees_cnt(m0, m, dep, c, gg, rem, J) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hqlo: {Nat.is_le(J, q) == True{} : Bool},
    +hqhi: {Nat.is_lt(q, U32.to_nat(t)) == True{} : Bool}) ->
  SP.OffsCell(m0, SP.offsv(fuel, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v),
    dep, dst0, c, gg, q):
  match rem fuel:
    case 0n _:
      Empty.absurd(
        SP.OffsCell(m0, SP.offsv(fuel, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v),
          dep, dst0, c, gg, q),
        NatProof.Nat.not_lt_zero(0n, hrem_pos))
    case 1n 0n:
      Empty.absurd(
        SP.OffsCell(m0, SP.offsv(0n, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v),
          dep, dst0, c, gg, q),
        Logic.Proof.false_ne_true(hfuel))
    case 1n 1n:
      Empty.absurd(
        SP.OffsCell(m0, SP.offsv(1n, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v),
          dep, dst0, c, gg, q),
        Logic.Proof.false_ne_true(hfuel))
    case 2n++rpp 0n:
      +h2 = NatProof.Nat.is_le_eq_l(0n, Nat.mul(2n, 2n+rpp), 2n+Nat.mul(2n, 1n+rpp),
              SP.nat_2mul_succ(1n+rpp), hfuel)
      Empty.absurd(
        SP.OffsCell(m0, SP.offsv(0n, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v),
          dep, dst0, c, gg, q),
        Logic.Proof.false_ne_true(h2))
    case 2n++rpp 1n:
      +h2 = NatProof.Nat.is_le_eq_l(1n, Nat.mul(2n, 2n+rpp), 2n+Nat.mul(2n, 1n+rpp),
              SP.nat_2mul_succ(1n+rpp), hfuel)
      Empty.absurd(
        SP.OffsCell(m0, SP.offsv(1n, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v),
          dep, dst0, c, gg, q),
        Logic.Proof.false_ne_true(h2))
    case 1n 2n++f2:
      +T = U32.to_nat(t)
      +hJlt : {Nat.is_lt(J, T) == True{} : Bool} =
        SP.nat_lt_of_succ_le(J, T,
          NatProof.Nat.is_le_eq_r(1n+J, Nat.add(J, 1n), T, hJrem,
            SP.succ_le_add_succ(J, 0n)))
      +hJ256 : {Nat.is_lt(J, U32.to_nat(256)) == True{} : Bool} =
        SP.nat_lt_trans(J, T, U32.to_nat(256), hJlt, SP.nat_lt_of_u32(t, 256, ht256))
      +hj256 : {U32.is_lt(j, 256) == True{} : Bool} =
        SP.u32_lt_of_nat(j, 256,
          SP.nat_lt_eq_l(J, U32.to_nat(j), U32.to_nat(256),
            Equal.sym(Nat, U32.to_nat(j), J, hj_nat), hJ256))
      +hej : {j == U32.from_nat(J) : U32} =
        SP.u32_eq_of_to_nat_eq(j, U32.from_nat(J),
          Equal.trans(Nat, U32.to_nat(j), J, U32.to_nat(U32.from_nat(J)),
            hj_nat, Equal.sym(Nat, U32.to_nat(U32.from_nat(J)), J,
              SP.from_nat_to_nat_256(J, hJ256))))
      +r = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J))
      +hr256 : {U32.is_lt(r, 256) == True{} : Bool} =
        SP.u32_lt_trans(r, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, J, hlt255, hJlt), {==})
      +k0 = EV.EV.vget(m0, U32.add(S.cnt_at(dep, c, gg), r))
      +k = EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))
      +hk_eq : {k == k0 : U32} =
        Arr.Arr.u32_is_eq_true(k, k0,
          Logic.Proof.and_true_l(U32.is_eq(k, k0),
            SP.offs_agrees_cnt(m0, m, dep, c, gg, 0n, 1n+J), hcnt))
      +m5 = SP.offs_step(m, dep, c, gg, j, cur, r, k)
      +j2 = U32.inc(j)
      +hj2_nat : {U32.to_nat(j2) == 1n+J : Nat} =
        Equal.trans(Nat, U32.to_nat(j2), 1n+U32.to_nat(j), 1n+J,
          SP.u32_inc_nat_of_lt30(j, SP.u32_lt_trans(j, 256, 1073741824, hj256, {==})),
          Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(j), J, hj_nat))
      +ew_v : {SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v)
               == SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, r) : EV.EV.Tr} =
        Equal.cong(U32, EV.EV.Tr,
          z => SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, z), v, r, hv)
      +m_end = SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v)
      +eo5 : {EV.EV.vget(m5, EP.EP.at(S.off_at(dep, c, gg), J)) == cur : U32} =
        Equal.trans(U32,
          EV.EV.vget(m5, EP.EP.at(S.off_at(dep, c, gg), J)),
          EV.EV.vget(m5, U32.add(S.off_at(dep, c, gg), j)), cur,
          Equal.cong(U32, U32, z => EV.EV.vget(m5, U32.add(S.off_at(dep, c, gg), z)),
            U32.from_nat(J), j, Equal.sym(U32, j, U32.from_nat(J), hej)),
          SP.offs_step_off(d, m, dep, c, gg, j, cur, r, k, hlay, hdlt, hfit, hdep, hj256, hr256, hd))
      +eu5 : {EV.EV.vget(m5, U32.add(S.cur_at(dep, c, gg), r)) == cur : U32} =
        SP.offs_step_cur(d, m, dep, c, gg, j, cur, r, k, hd)
      +ee5 : {EV.EV.vget(m5, EP.EP.at(S.ent_at(dep, c, gg), J)) == k0 : U32} =
        Equal.trans(U32,
          EV.EV.vget(m5, EP.EP.at(S.ent_at(dep, c, gg), J)), k, k0,
          Equal.trans(U32,
            EV.EV.vget(m5, EP.EP.at(S.ent_at(dep, c, gg), J)),
            EV.EV.vget(m5, U32.add(S.ent_at(dep, c, gg), j)), k,
            Equal.cong(U32, U32, z => EV.EV.vget(m5, U32.add(S.ent_at(dep, c, gg), z)),
              U32.from_nat(J), j, Equal.sym(U32, j, U32.from_nat(J), hej)),
            SP.offs_step_ent(d, m, dep, c, gg, j, cur, r, k, hlay, hdlt, hfit, hdep, hj256, hr256, hd)),
          hk_eq)
      +ec5 : {EV.EV.vget(m5, U32.add(S.cnt_at(dep, c, gg), r)) == 0 : U32} =
        SP.offs_step_cnt(d, m, dep, c, gg, j, cur, r, k, hlay, hdlt, hfit, hdep, hj256, hr256, hd)
      +ej2t : {j2 == t : U32} =
        SP.u32_eq_of_to_nat_eq(j2, t,
          Equal.trans(Nat, U32.to_nat(j2), 1n+J, T, hj2_nat,
            Equal.trans(Nat, 1n+J, Nat.add(J, 1n), T,
              Equal.sym(Nat, Nat.add(J, 1n), 1n+J,
                Equal.trans(Nat, Nat.add(J, 1n), 1n+Nat.add(J, 0n), 1n+J,
                  NatProof.NatPrf.add_succ(J, 0n),
                  Equal.cong(Nat, Nat, z => 1n+z, Nat.add(J, 0n), J, NatProof.NatPrf.add_zero(J)))),
              hJrem)))
      +elast : {A.eq01(j2, t) == 1 : U32} = SP.eq01_true(j2, t, ej2t)
      +eph : {A.sel(A.eq01(j2, t), 2, 0) == 2 : U32} =
        Equal.trans(U32, A.sel(A.eq01(j2, t), 2, 0), A.sel(1, 2, 0), 2,
          Equal.cong(U32, U32, z => A.sel(z, 2, 0), A.eq01(j2, t), 1, elast),
          FA.FA.sel_true(2, 0))
      +em_end : {m_end == m5 : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr, m_end,
          SP.offsv(f2, A.sel(A.eq01(j2, t), 2, 0), j2, t, dep,
            U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
            EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
          m5,
          Equal.trans(EV.EV.Tr, m_end,
            SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, r),
            SP.offsv(f2, A.sel(A.eq01(j2, t), 2, 0), j2, t, dep,
              U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
            ew_v, SP.offs_two_step(f2, j, t, dep, dst, cur, c, gg, gen, r_old, m, r)),
          Equal.trans(EV.EV.Tr,
            SP.offsv(f2, A.sel(A.eq01(j2, t), 2, 0), j2, t, dep,
              U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
            SP.offsv(f2, 2, j2, t, dep,
              U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
            m5,
            Equal.cong(U32, EV.EV.Tr,
              z => SP.offsv(f2, z, j2, t, dep, U32.add(dst, k), U32.add(cur, k),
                     c, gg, gen, r, m5,
                     EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
              A.sel(A.eq01(j2, t), 2, 0), 2, eph),
            SP.offsv_stop(f2, j2, t, dep, U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2))))))
      +hqlt1 : {Nat.is_lt(q, 1n+J) == True{} : Bool} =
        SP.nat_lt_eq_r(q, T, 1n+J,
          Equal.sym(Nat, 1n+J, T,
            Equal.trans(Nat, 1n+J, Nat.add(J, 1n), T,
              Equal.sym(Nat, Nat.add(J, 1n), 1n+J,
                Equal.trans(Nat, Nat.add(J, 1n), 1n+Nat.add(J, 0n), 1n+J,
                  NatProof.NatPrf.add_succ(J, 0n),
                  Equal.cong(Nat, Nat, z => 1n+z, Nat.add(J, 0n), J, NatProof.NatPrf.add_zero(J)))),
              hJrem)), hqhi)
      +hJq_le : {Nat.is_le(q, J) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt_succ(q, J, hqlt1)
      +eJq : {J == q : Nat} =
        SP.nat_le_of_lt_or_eq_split({J == q : Nat}, J, q, Nat.is_eq(J, q), {==}, hqlo,
          e => e,
          hlt => Empty.absurd({J == q : Nat},
                   NatProof.Nat.not_lt_self(J,
                     SP.nat_lt_of_succ_le(J, J,
                       NatProof.Nat.is_le_trans(1n+J, q, J, hlt, hJq_le)))))
      %Equal.sym(EV.EV.Tr, m_end, m5, em_end) :
        SP.OffsCell(m0, _, dep, dst0, c, gg, q)
      %eJq : SP.OffsCell(m0, m5, dep, dst0, c, gg, _)
      +g1 : {U32.to_nat(EV.EV.vget(m5, EP.EP.at(S.off_at(dep, c, gg), J)))
             == Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, J)) : Nat} =
        Equal.trans(Nat,
          U32.to_nat(EV.EV.vget(m5, EP.EP.at(S.off_at(dep, c, gg), J))),
          U32.to_nat(cur),
          Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, J)),
          Equal.cong(U32, Nat, z => U32.to_nat(z),
            EV.EV.vget(m5, EP.EP.at(S.off_at(dep, c, gg), J)), cur, eo5),
          hcur)
      +g2 : {EV.EV.vget(m5, U32.add(S.cur_at(dep, c, gg), r))
             == EV.EV.vget(m5, EP.EP.at(S.off_at(dep, c, gg), J)) : U32} =
        Equal.trans(U32, EV.EV.vget(m5, U32.add(S.cur_at(dep, c, gg), r)),
          cur, EV.EV.vget(m5, EP.EP.at(S.off_at(dep, c, gg), J)),
          eu5, Equal.sym(U32, EV.EV.vget(m5, EP.EP.at(S.off_at(dep, c, gg), J)), cur, eo5))
      Arr.DPair{g1, Arr.DPair{g2, Arr.DPair{ee5, ec5}}}
    case 2n++rpp 2n++f2:
      +T = U32.to_nat(t)
      +hJlt : {Nat.is_lt(J, T) == True{} : Bool} =
        SP.nat_lt_of_succ_le(J, T,
          NatProof.Nat.is_le_eq_r(1n+J, Nat.add(J, 2n+rpp), T, hJrem,
            SP.succ_le_add_succ(J, 1n+rpp)))
      +hJ256 : {Nat.is_lt(J, U32.to_nat(256)) == True{} : Bool} =
        SP.nat_lt_trans(J, T, U32.to_nat(256), hJlt, SP.nat_lt_of_u32(t, 256, ht256))
      +hj256 : {U32.is_lt(j, 256) == True{} : Bool} =
        SP.u32_lt_of_nat(j, 256,
          SP.nat_lt_eq_l(J, U32.to_nat(j), U32.to_nat(256),
            Equal.sym(Nat, U32.to_nat(j), J, hj_nat), hJ256))
      +hej : {j == U32.from_nat(J) : U32} =
        SP.u32_eq_of_to_nat_eq(j, U32.from_nat(J),
          Equal.trans(Nat, U32.to_nat(j), J, U32.to_nat(U32.from_nat(J)),
            hj_nat, Equal.sym(Nat, U32.to_nat(U32.from_nat(J)), J,
              SP.from_nat_to_nat_256(J, hJ256))))
      +r = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J))
      +hr256 : {U32.is_lt(r, 256) == True{} : Bool} =
        SP.u32_lt_trans(r, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, J, hlt255, hJlt), {==})
      +k0 = EV.EV.vget(m0, U32.add(S.cnt_at(dep, c, gg), r))
      +k = EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))
      +hk_eq : {k == k0 : U32} =
        Arr.Arr.u32_is_eq_true(k, k0,
          Logic.Proof.and_true_l(U32.is_eq(k, k0),
            SP.offs_agrees_cnt(m0, m, dep, c, gg, 1n+rpp, 1n+J), hcnt))
      +m5 = SP.offs_step(m, dep, c, gg, j, cur, r, k)
      +hd5 = SP.offs_step_depth(d, m, dep, c, gg, j, cur, r, k, hd)
      +j2 = U32.inc(j)
      +hj2_nat : {U32.to_nat(j2) == 1n+J : Nat} =
        Equal.trans(Nat, U32.to_nat(j2), 1n+U32.to_nat(j), 1n+J,
          SP.u32_inc_nat_of_lt30(j, SP.u32_lt_trans(j, 256, 1073741824, hj256, {==})),
          Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(j), J, hj_nat))
      +hf2 : {Nat.is_le(Nat.mul(2n, 1n+rpp), f2) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(2n+f2, Nat.mul(2n, 2n+rpp), 2n+Nat.mul(2n, 1n+rpp),
          SP.nat_2mul_succ(1n+rpp), hfuel)
      +ew_v : {SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v)
               == SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, r) : EV.EV.Tr} =
        Equal.cong(U32, EV.EV.Tr,
          z => SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, z), v, r, hv)
      +m_end = SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, v)
      +eo5 : {EV.EV.vget(m5, EP.EP.at(S.off_at(dep, c, gg), J)) == cur : U32} =
        Equal.trans(U32,
          EV.EV.vget(m5, EP.EP.at(S.off_at(dep, c, gg), J)),
          EV.EV.vget(m5, U32.add(S.off_at(dep, c, gg), j)), cur,
          Equal.cong(U32, U32, z => EV.EV.vget(m5, U32.add(S.off_at(dep, c, gg), z)),
            U32.from_nat(J), j, Equal.sym(U32, j, U32.from_nat(J), hej)),
          SP.offs_step_off(d, m, dep, c, gg, j, cur, r, k, hlay, hdlt, hfit, hdep, hj256, hr256, hd))
      +eu5 : {EV.EV.vget(m5, U32.add(S.cur_at(dep, c, gg), r)) == cur : U32} =
        SP.offs_step_cur(d, m, dep, c, gg, j, cur, r, k, hd)
      +ee5 : {EV.EV.vget(m5, EP.EP.at(S.ent_at(dep, c, gg), J)) == k0 : U32} =
        Equal.trans(U32,
          EV.EV.vget(m5, EP.EP.at(S.ent_at(dep, c, gg), J)), k, k0,
          Equal.trans(U32,
            EV.EV.vget(m5, EP.EP.at(S.ent_at(dep, c, gg), J)),
            EV.EV.vget(m5, U32.add(S.ent_at(dep, c, gg), j)), k,
            Equal.cong(U32, U32, z => EV.EV.vget(m5, U32.add(S.ent_at(dep, c, gg), z)),
              U32.from_nat(J), j, Equal.sym(U32, j, U32.from_nat(J), hej)),
            SP.offs_step_ent(d, m, dep, c, gg, j, cur, r, k, hlay, hdlt, hfit, hdep, hj256, hr256, hd)),
          hk_eq)
      +ec5 : {EV.EV.vget(m5, U32.add(S.cnt_at(dep, c, gg), r)) == 0 : U32} =
        SP.offs_step_cnt(d, m, dep, c, gg, j, cur, r, k, hlay, hdlt, hfit, hdep, hj256, hr256, hd)
      +hJrem2 : {Nat.add(1n+J, 1n+rpp) == T : Nat} =
        Equal.trans(Nat, Nat.add(1n+J, 1n+rpp), Nat.add(J, 1n+(1n+rpp)), T,
          SP.add_succ_shift(J, 1n+rpp), hJrem)
      +hJ2lt : {Nat.is_lt(1n+J, T) == True{} : Bool} =
        SP.nat_lt_of_succ_le(1n+J, T,
          NatProof.Nat.is_le_eq_r(1n+(1n+J), Nat.add(1n+J, 1n+rpp), T, hJrem2,
            SP.succ_le_add_succ(1n+J, rpp)))
      +hj2_lt_t : {Nat.is_lt(U32.to_nat(j2), T) == True{} : Bool} =
        SP.nat_lt_eq_l(1n+J, U32.to_nat(j2), T,
          Equal.sym(Nat, U32.to_nat(j2), 1n+J, hj2_nat), hJ2lt)
      +elast : {A.eq01(j2, t) == 0 : U32} =
        SP.eq01_false(j2, t, GL.GL.ne_idx(j2, t, hj2_lt_t))
      +eph : {A.sel(A.eq01(j2, t), 2, 0) == 0 : U32} =
        Equal.trans(U32, A.sel(A.eq01(j2, t), 2, 0), A.sel(0, 2, 0), 0,
          Equal.cong(U32, U32, z => A.sel(z, 2, 0), A.eq01(j2, t), 0, elast),
          FA.FA.sel_false(2, 0))
      +enx : {A.sel(A.eq01(j2, t), 0, j2) == j2 : U32} =
        Equal.trans(U32, A.sel(A.eq01(j2, t), 0, j2), A.sel(0, 0, j2), j2,
          Equal.cong(U32, U32, z => A.sel(z, 0, j2), A.eq01(j2, t), 0, elast),
          FA.FA.sel_false(0, j2))
      +hTle256 : {Nat.is_le(T, U32.to_nat(256)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(T, U32.to_nat(256), SP.nat_lt_of_u32(t, 256, ht256))
      +hne5 = SP.offs_agrees_ne_step(d, m0, m, dep, c, gg, j, cur, r, k, T,
                hlay, hdlt, hfit, hdep, hj256, hr256, hTle256, hd, hne)
      +hcnt_tail = Logic.Proof.and_true_r(U32.is_eq(k, k0),
        SP.offs_agrees_cnt(m0, m, dep, c, gg, 1n+rpp, 1n+J), hcnt)
      +hcnt5 = SP.offs_agrees_cnt_step(d, m0, m, dep, c, gg, j, J, cur, k, T, 1n+rpp, 1n+J,
                 hlay, hdlt, hfit, hdep, hj256, hJlt, NatProof.Nat.is_lt_succ_self(J),
                 NatProof.Nat.is_le_eq_l(T, T, Nat.add(1n+J, 1n+rpp),
                   Equal.sym(Nat, Nat.add(1n+J, 1n+rpp), T, hJrem2), NatProof.Nat.is_le_refl(T)),
                 hlt255, hnd, hd, hcnt_tail)
      +hJ2_256 : {Nat.is_lt(1n+J, U32.to_nat(256)) == True{} : Bool} =
        SP.nat_lt_trans(1n+J, T, U32.to_nat(256), hJ2lt, SP.nat_lt_of_u32(t, 256, ht256))
      +ej2_fn : {j2 == U32.from_nat(1n+J) : U32} =
        SP.u32_eq_of_to_nat_eq(j2, U32.from_nat(1n+J),
          Equal.trans(Nat, U32.to_nat(j2), 1n+J, U32.to_nat(U32.from_nat(1n+J)),
            hj2_nat, Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+J)), 1n+J,
              SP.from_nat_to_nat_256(1n+J, hJ2_256))))
      +v2 = EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), j2))
      +hv2 : {v2 == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), 1n+J)) : U32} =
        Equal.trans(U32, v2,
          EV.EV.vget(m5, EP.EP.at(S.ne_at(dep, c, gg), 1n+J)),
          EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), 1n+J)),
          Equal.cong(U32, U32, z => EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), z)),
            j2, U32.from_nat(1n+J), ej2_fn),
          SP.offs_agrees_ne_at(m0, m5, dep, c, gg, T, 1n+J, hne5, hJ2lt))
      +m_next = SP.offsv(f2, 0, j2, t, dep, U32.add(dst, k), U32.add(cur, k),
                  c, gg, gen, r, m5, v2)
      +estep : {m_end == m_next : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr, m_end,
          SP.offsv(f2, A.sel(A.eq01(j2, t), 2, 0), j2, t, dep,
            U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
            EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
          m_next,
          Equal.trans(EV.EV.Tr, m_end,
            SP.offsv(2n+f2, 0, j, t, dep, dst, cur, c, gg, gen, r_old, m, r),
            SP.offsv(f2, A.sel(A.eq01(j2, t), 2, 0), j2, t, dep,
              U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
            ew_v, SP.offs_two_step(f2, j, t, dep, dst, cur, c, gg, gen, r_old, m, r)),
          Equal.trans(EV.EV.Tr,
            SP.offsv(f2, A.sel(A.eq01(j2, t), 2, 0), j2, t, dep,
              U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
            SP.offsv(f2, 0, j2, t, dep,
              U32.add(dst, k), U32.add(cur, k), c, gg, gen, r, m5,
              EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
            m_next,
            Equal.cong(U32, EV.EV.Tr,
              z => SP.offsv(f2, z, j2, t, dep, U32.add(dst, k), U32.add(cur, k),
                     c, gg, gen, r, m5,
                     EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), A.sel(A.eq01(j2, t), 0, j2)))),
              A.sel(A.eq01(j2, t), 2, 0), 0, eph),
            Equal.cong(U32, EV.EV.Tr,
              z => SP.offsv(f2, 0, j2, t, dep, U32.add(dst, k), U32.add(cur, k),
                     c, gg, gen, r, m5, EV.EV.vget(m5, U32.add(S.ne_at(dep, c, gg), z))),
              A.sel(A.eq01(j2, t), 0, j2), j2, enx)))
      %Equal.sym(EV.EV.Tr, m_end, m_next, estep) :
        SP.OffsCell(m0, _, dep, dst0, c, gg, q)
      SP.nat_le_of_lt_or_eq_split(
        SP.OffsCell(m0, m_next, dep, dst0, c, gg, q),
        J, q, Nat.is_eq(J, q), {==}, hqlo,
        eJq =>
          %eJq : SP.OffsCell(m0, m_next, dep, dst0, c, gg, _)
          +hJ2_le : {Nat.is_le(Nat.add(1n+J, 1n+rpp), T) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(T, T, Nat.add(1n+J, 1n+rpp),
              Equal.sym(Nat, Nat.add(1n+J, 1n+rpp), T, hJrem2), NatProof.Nat.is_le_refl(T))
          +jJ = U32.from_nat(J)
          +hjJ256 = SP.from_nat_lt_u32(9n, J, 256, {==}, hJ256, {==})
          +fo = SP.offsv_frame(1n+rpp, d, f2, m0, m5, dep, c, gg, t, j2, 1n+J,
                  U32.add(dst, k), U32.add(cur, k), gen, r, v2,
                  EP.EP.at(S.off_at(dep, c, gg), J),
                  hlay, hdlt, hfit, hdep, ht256, {==}, hJrem2, hj2_nat, hf2, hv2,
                  hlt255, hnd, hne5, hcnt5, hd5,
                  SP.off_zf(d, dep, c, gg, jJ, hlay, hdlt, hfit, hdep, hjJ256),
                  SP.offs_disj_off(m0, dep, c, gg, J, T, 1n+rpp, 1n+J,
                    hlay, hdep, hTle256, hJlt, NatProof.Nat.is_lt_succ_self(J), hJ2_le, hlt255))
          +fu = SP.offsv_frame(1n+rpp, d, f2, m0, m5, dep, c, gg, t, j2, 1n+J,
                  U32.add(dst, k), U32.add(cur, k), gen, r, v2,
                  U32.add(S.cur_at(dep, c, gg), r),
                  hlay, hdlt, hfit, hdep, ht256, {==}, hJrem2, hj2_nat, hf2, hv2,
                  hlt255, hnd, hne5, hcnt5, hd5,
                  SP.cur_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr256),
                  SP.offs_disj_cur(m0, dep, c, gg, J, T, 1n+rpp, 1n+J,
                    hlay, hdep, hTle256, hJlt, NatProof.Nat.is_lt_succ_self(J), hJ2_le, hlt255, hnd))
          +fe = SP.offsv_frame(1n+rpp, d, f2, m0, m5, dep, c, gg, t, j2, 1n+J,
                  U32.add(dst, k), U32.add(cur, k), gen, r, v2,
                  EP.EP.at(S.ent_at(dep, c, gg), J),
                  hlay, hdlt, hfit, hdep, ht256, {==}, hJrem2, hj2_nat, hf2, hv2,
                  hlt255, hnd, hne5, hcnt5, hd5,
                  SP.ent_zf(d, dep, c, gg, jJ, hlay, hdlt, hfit, hdep, hjJ256),
                  SP.offs_disj_ent(m0, dep, c, gg, J, T, 1n+rpp, 1n+J,
                    hlay, hdep, hTle256, hJlt, NatProof.Nat.is_lt_succ_self(J), hJ2_le, hlt255))
          +fc = SP.offsv_frame(1n+rpp, d, f2, m0, m5, dep, c, gg, t, j2, 1n+J,
                  U32.add(dst, k), U32.add(cur, k), gen, r, v2,
                  U32.add(S.cnt_at(dep, c, gg), r),
                  hlay, hdlt, hfit, hdep, ht256, {==}, hJrem2, hj2_nat, hf2, hv2,
                  hlt255, hnd, hne5, hcnt5, hd5,
                  SP.cnt_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr256),
                  SP.offs_disj_cnt(m0, dep, c, gg, J, T, 1n+rpp, 1n+J,
                    hlay, hdep, hTle256, hJlt, NatProof.Nat.is_lt_succ_self(J), hJ2_le, hlt255, hnd))
          +eo_fin : {EV.EV.vget(m_next, EP.EP.at(S.off_at(dep, c, gg), J)) == cur : U32} =
            Equal.trans(U32, EV.EV.vget(m_next, EP.EP.at(S.off_at(dep, c, gg), J)),
              EV.EV.vget(m5, EP.EP.at(S.off_at(dep, c, gg), J)), cur, fo, eo5)
          +g1 : {U32.to_nat(EV.EV.vget(m_next, EP.EP.at(S.off_at(dep, c, gg), J)))
                 == Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, J)) : Nat} =
            Equal.trans(Nat,
              U32.to_nat(EV.EV.vget(m_next, EP.EP.at(S.off_at(dep, c, gg), J))),
              U32.to_nat(cur),
              Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, J)),
              Equal.cong(U32, Nat, z => U32.to_nat(z),
                EV.EV.vget(m_next, EP.EP.at(S.off_at(dep, c, gg), J)), cur, eo_fin),
              hcur)
          +g2 : {EV.EV.vget(m_next, U32.add(S.cur_at(dep, c, gg), r))
                 == EV.EV.vget(m_next, EP.EP.at(S.off_at(dep, c, gg), J)) : U32} =
            Equal.trans(U32,
              EV.EV.vget(m_next, U32.add(S.cur_at(dep, c, gg), r)), cur,
              EV.EV.vget(m_next, EP.EP.at(S.off_at(dep, c, gg), J)),
              Equal.trans(U32, EV.EV.vget(m_next, U32.add(S.cur_at(dep, c, gg), r)),
                EV.EV.vget(m5, U32.add(S.cur_at(dep, c, gg), r)), cur, fu, eu5),
              Equal.sym(U32, EV.EV.vget(m_next, EP.EP.at(S.off_at(dep, c, gg), J)), cur, eo_fin))
          +g3 : {EV.EV.vget(m_next, EP.EP.at(S.ent_at(dep, c, gg), J)) == k0 : U32} =
            Equal.trans(U32, EV.EV.vget(m_next, EP.EP.at(S.ent_at(dep, c, gg), J)),
              EV.EV.vget(m5, EP.EP.at(S.ent_at(dep, c, gg), J)), k0, fe, ee5)
          +g4 : {EV.EV.vget(m_next, U32.add(S.cnt_at(dep, c, gg), r)) == 0 : U32} =
            Equal.trans(U32, EV.EV.vget(m_next, U32.add(S.cnt_at(dep, c, gg), r)),
              EV.EV.vget(m5, U32.add(S.cnt_at(dep, c, gg), r)), 0, fc, ec5)
          Arr.DPair{g1, Arr.DPair{g2, Arr.DPair{g3, g4}}},
        hq2lo =>
          +htot30 = GL.GL.total_size_lt(c, gg, hlay)
          +hpm1 : {Nat.is_le(SP.psum(m0, dep, c, gg, 1n+J), SP.psum(m0, dep, c, gg, T)) == True{} : Bool} =
            SP.psum_mono(m0, dep, c, gg, 1n+J, T, NatProof.Nat.is_le_of_lt(1n+J, T, hJ2lt))
          +hsum1 : {Nat.is_le(Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, 1n+J)),
                              U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
            NatProof.Nat.is_le_trans(
              Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, 1n+J)),
              Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, T)),
              U32.to_nat(G.total_size(c, gg)),
              SP.nat_le_add_r(SP.psum(m0, dep, c, gg, 1n+J), SP.psum(m0, dep, c, gg, T), U32.to_nat(dst0), hpm1),
              hsum)
          +hcur_le : {Nat.is_le(U32.to_nat(cur), U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
            NatProof.Nat.is_le_trans(U32.to_nat(cur),
              Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, 1n+J)),
              U32.to_nat(G.total_size(c, gg)),
              NatProof.Nat.is_le_eq_l(Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, 1n+J)),
                Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, J)), U32.to_nat(cur),
                Equal.sym(Nat, U32.to_nat(cur), Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, J)), hcur),
                SP.nat_le_add_r(SP.psum(m0, dep, c, gg, J), SP.psum(m0, dep, c, gg, 1n+J), U32.to_nat(dst0),
                  FT.FT.nat_le_add_l(SP.psum(m0, dep, c, gg, J), U32.to_nat(k0)))),
              hsum1)
          +hk0_le : {Nat.is_le(U32.to_nat(k0), U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
            NatProof.Nat.is_le_trans(U32.to_nat(k0),
              Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, 1n+J)),
              U32.to_nat(G.total_size(c, gg)),
              NatProof.Nat.is_le_trans(U32.to_nat(k0), SP.psum(m0, dep, c, gg, 1n+J),
                Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, 1n+J)),
                NatProof.Nat.is_le_add_self_l(SP.psum(m0, dep, c, gg, J), U32.to_nat(k0)),
                NatProof.Nat.is_le_add_self_l(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, 1n+J))),
              hsum1)
          +hcur30 : {U32.is_lt(cur, 1073741824) == True{} : Bool} =
            SP.u32_le_lt_trans(cur, G.total_size(c, gg), 1073741824,
              SP.u32_le_of_nat(cur, G.total_size(c, gg), hcur_le), htot30)
          +hk30 : {U32.is_lt(k, 1073741824) == True{} : Bool} =
            SP.u32_le_lt_trans(k, G.total_size(c, gg), 1073741824,
              SP.u32_le_of_nat(k, G.total_size(c, gg),
                NatProof.Nat.is_le_eq_l(U32.to_nat(G.total_size(c, gg)),
                  U32.to_nat(k0), U32.to_nat(k),
                  Equal.sym(Nat, U32.to_nat(k), U32.to_nat(k0),
                    Equal.cong(U32, Nat, z => U32.to_nat(z), k, k0, hk_eq)),
                  hk0_le)),
              htot30)
          +hcur2 : {U32.to_nat(U32.add(cur, k))
                    == Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, 1n+J)) : Nat} =
            Equal.trans(Nat, U32.to_nat(U32.add(cur, k)),
              Nat.add(U32.to_nat(cur), U32.to_nat(k)),
              Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, 1n+J)),
              GL.GL.add_nat(cur, k, hcur30, hk30),
              Equal.trans(Nat,
                Nat.add(U32.to_nat(cur), U32.to_nat(k)),
                Nat.add(Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, J)), U32.to_nat(k0)),
                Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, 1n+J)),
                Equal.trans(Nat,
                  Nat.add(U32.to_nat(cur), U32.to_nat(k)),
                  Nat.add(Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, J)), U32.to_nat(k)),
                  Nat.add(Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, J)), U32.to_nat(k0)),
                  Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(k)),
                    U32.to_nat(cur), Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, J)), hcur),
                  Equal.cong(Nat, Nat,
                    z => Nat.add(Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, J)), z),
                    U32.to_nat(k), U32.to_nat(k0), Equal.cong(U32, Nat, z => U32.to_nat(z), k, k0, hk_eq))),
                NatProof.NatPrf.add_assoc(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, J), U32.to_nat(k0))))
          SP.offsv_at(1n+rpp, d, f2, m0, m5, dep, dst0, c, gg, t, j2, 1n+J,
            U32.add(dst, k), U32.add(cur, k), gen, r, v2, q,
            hlay, hdlt, hfit, hdep, ht256, hsum, {==}, hJrem2, hj2_nat, hcur2, hf2, hv2,
            hlt255, hnd, hne5, hcnt5, hd5, hq2lo, hqhi))

# Step phase 8 of `SP.offsv_run` to phase 0 with fuel `2*t + 1 <= 8*t + 67`.
def SP.offs_fuel_p8(+t: U32) ->
  {Nat.is_le(Nat.mul(2n, U32.to_nat(t)),
             Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n)) == True{} : Bool}:
  +T = U32.to_nat(t)
  +h1 : {Nat.is_le(Nat.mul(2n, T), Nat.mul(T, 8n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.mul(2n, T), Nat.mul(8n, T), Nat.mul(T, 8n),
      CB.CB.mul_comm(8n, T), CB.CB.is_le_mul_l(2n, 8n, T, {==}))
  NatProof.Nat.is_le_trans(Nat.mul(2n, T), Nat.mul(T, 8n),
    Nat.add(Nat.mul(T, 8n), 67n), h1, FT.FT.nat_le_add_l(Nat.mul(T, 8n), 67n))

def SP.offsv_run_eq(+t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +m: EV.EV.Tr) ->
  {SP.offsv_run(t, dep, dst, c, gg, m)
   == SP.offsv(Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), 0, 0, t, dep, dst, dst,
        c, gg, EV.EV.vget(m, S.dirty(dep, c, gg)), 0, m,
        EV.EV.vget(m, U32.add(S.ne_at(dep, c, gg), 0))) : EV.EV.Tr}:
  +e1 : {SP.offs_fuel(t) == 1n+Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n) : Nat} =
    NatProof.NatPrf.add_succ(Nat.mul(U32.to_nat(t), 8n), 67n)
  Equal.cong(Nat, EV.EV.Tr,
    f => SP.offsv(f, 8, 0, t, dep, dst, dst, c, gg, 0, 0, m, EV.EV.vget(m, S.dirty(dep, c, gg))),
    SP.offs_fuel(t), 1n+Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), e1)

# Top-level Part 2 theorems on `EV.view(S.offsets(...))`!

# 2a. Postcondition of `S.offsets` at every `q < to_nat(t)`:
#     - `to_nat(off[dep][q]) == to_nat(dst) + psum(m0, dep, c, gg, q)`
#     - `cur[dep][ne[dep][q]] == off[dep][q]`
#     - `ent[dep][q] == cnt[dep][ne[dep][q]]`
#     - `cnt[dep][ne[dep][q]] == 0`
def SP.offsets_ok(+d: Nat, +t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m0: EV.EV.Tr, +q: Nat,
    +evm: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hsum: {Nat.is_le(Nat.add(U32.to_nat(dst), SP.psum(m0, dep, c, gg, U32.to_nat(t))),
                      U32.to_nat(G.total_size(c, gg))) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hq: {Nat.is_lt(q, U32.to_nat(t)) == True{} : Bool}) ->
  SP.OffsCell(m0, EV.EV.view(S.offsets(t, dep, dst, c, gg, a)), dep, dst, c, gg, q):
  +ev = SP.offsets_view(t, dep, dst, c, gg, a, m0, evm)
  +er = SP.offsv_run_eq(t, dep, dst, c, gg, m0)
  %Equal.sym(EV.EV.Tr, EV.EV.view(S.offsets(t, dep, dst, c, gg, a)),
    SP.offsv(Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), 0, 0, t, dep, dst, dst,
      c, gg, EV.EV.vget(m0, S.dirty(dep, c, gg)), 0, m0,
      EV.EV.vget(m0, U32.add(S.ne_at(dep, c, gg), 0))),
    Equal.trans(EV.EV.Tr, EV.EV.view(S.offsets(t, dep, dst, c, gg, a)),
      SP.offsv_run(t, dep, dst, c, gg, m0),
      SP.offsv(Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), 0, 0, t, dep, dst, dst,
        c, gg, EV.EV.vget(m0, S.dirty(dep, c, gg)), 0, m0,
        EV.EV.vget(m0, U32.add(S.ne_at(dep, c, gg), 0))), ev, er)) :
    SP.OffsCell(m0, _, dep, dst, c, gg, q)
  SP.offsv_at(U32.to_nat(t), d, Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), m0, m0,
    dep, dst, c, gg, t, 0, 0n, dst, dst, EV.EV.vget(m0, S.dirty(dep, c, gg)), 0,
    EV.EV.vget(m0, U32.add(S.ne_at(dep, c, gg), 0)), q,
    hlay, hdlt, hfit, hdep, ht256, hsum, SP.nat_lt_of_u32(0, t, htpos),
    {==}, {==},
    Equal.sym(Nat, Nat.add(U32.to_nat(dst), 0n), U32.to_nat(dst),
      NatProof.NatPrf.add_zero(U32.to_nat(dst))),
    SP.offs_fuel_p8(t), {==}, hlt255, hnd,
    SP.offs_agrees_ne_refl(m0, dep, c, gg, U32.to_nat(t)),
    SP.offs_agrees_cnt_refl(m0, dep, c, gg, U32.to_nat(t), 0n),
    hd, NatProof.Nat.is_le_zero_l(q), hq)

# 2b. Sharp frame of `S.offsets`: any in-range cell `idx` disjoint from
#     `{cnt[ne[q]], off[q], ent[q], cur[ne[q]] | q < t}` keeps its value.
def SP.offsets_frame(+d: Nat, +t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m0: EV.EV.Tr, +idx: U32,
    +evm: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdisj: {SP.offs_disj(m0, dep, c, gg, idx, U32.to_nat(t), 0n) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(S.offsets(t, dep, dst, c, gg, a)), idx)
   == EV.EV.vget(m0, idx) : U32}:
  +ev = SP.offsets_view(t, dep, dst, c, gg, a, m0, evm)
  +er = SP.offsv_run_eq(t, dep, dst, c, gg, m0)
  Equal.trans(U32,
    EV.EV.vget(EV.EV.view(S.offsets(t, dep, dst, c, gg, a)), idx),
    EV.EV.vget(
      SP.offsv(Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), 0, 0, t, dep, dst, dst,
        c, gg, EV.EV.vget(m0, S.dirty(dep, c, gg)), 0, m0,
        EV.EV.vget(m0, U32.add(S.ne_at(dep, c, gg), 0))), idx),
    EV.EV.vget(m0, idx),
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, idx),
      EV.EV.view(S.offsets(t, dep, dst, c, gg, a)),
      SP.offsv(Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), 0, 0, t, dep, dst, dst,
        c, gg, EV.EV.vget(m0, S.dirty(dep, c, gg)), 0, m0,
        EV.EV.vget(m0, U32.add(S.ne_at(dep, c, gg), 0))),
      Equal.trans(EV.EV.Tr, EV.EV.view(S.offsets(t, dep, dst, c, gg, a)),
        SP.offsv_run(t, dep, dst, c, gg, m0),
        SP.offsv(Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), 0, 0, t, dep, dst, dst,
          c, gg, EV.EV.vget(m0, S.dirty(dep, c, gg)), 0, m0,
          EV.EV.vget(m0, U32.add(S.ne_at(dep, c, gg), 0))), ev, er)),
    SP.offsv_frame(U32.to_nat(t), d, Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), m0, m0,
      dep, c, gg, t, 0, 0n, dst, dst, EV.EV.vget(m0, S.dirty(dep, c, gg)), 0,
      EV.EV.vget(m0, U32.add(S.ne_at(dep, c, gg), 0)), idx,
      hlay, hdlt, hfit, hdep, ht256, SP.nat_lt_of_u32(0, t, htpos),
      {==}, {==}, SP.offs_fuel_p8(t), {==}, hlt255, hnd,
      SP.offs_agrees_ne_refl(m0, dep, c, gg, U32.to_nat(t)),
      SP.offs_agrees_cnt_refl(m0, dep, c, gg, U32.to_nat(t), 0n),
      hd, hzi, hdisj))

# Pure-view versions of `offsets_ok` and `offsets_frame` (reusable in the combined lemma).
def SP.offsv_run_ok(+d: Nat, +t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +m0: EV.EV.Tr, +q: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hsum: {Nat.is_le(Nat.add(U32.to_nat(dst), SP.psum(m0, dep, c, gg, U32.to_nat(t))),
                      U32.to_nat(G.total_size(c, gg))) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hq: {Nat.is_lt(q, U32.to_nat(t)) == True{} : Bool}) ->
  SP.OffsCell(m0, SP.offsv_run(t, dep, dst, c, gg, m0), dep, dst, c, gg, q):
  +er = SP.offsv_run_eq(t, dep, dst, c, gg, m0)
  %Equal.sym(EV.EV.Tr, SP.offsv_run(t, dep, dst, c, gg, m0),
    SP.offsv(Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), 0, 0, t, dep, dst, dst,
      c, gg, EV.EV.vget(m0, S.dirty(dep, c, gg)), 0, m0,
      EV.EV.vget(m0, U32.add(S.ne_at(dep, c, gg), 0))), er) :
    SP.OffsCell(m0, _, dep, dst, c, gg, q)
  SP.offsv_at(U32.to_nat(t), d, Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), m0, m0,
    dep, dst, c, gg, t, 0, 0n, dst, dst, EV.EV.vget(m0, S.dirty(dep, c, gg)), 0,
    EV.EV.vget(m0, U32.add(S.ne_at(dep, c, gg), 0)), q,
    hlay, hdlt, hfit, hdep, ht256, hsum, SP.nat_lt_of_u32(0, t, htpos),
    {==}, {==},
    Equal.sym(Nat, Nat.add(U32.to_nat(dst), 0n), U32.to_nat(dst),
      NatProof.NatPrf.add_zero(U32.to_nat(dst))),
    SP.offs_fuel_p8(t), {==}, hlt255, hnd,
    SP.offs_agrees_ne_refl(m0, dep, c, gg, U32.to_nat(t)),
    SP.offs_agrees_cnt_refl(m0, dep, c, gg, U32.to_nat(t), 0n),
    hd, NatProof.Nat.is_le_zero_l(q), hq)

def SP.offsv_run_frame(+d: Nat, +t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +m0: EV.EV.Tr, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdisj: {SP.offs_disj(m0, dep, c, gg, idx, U32.to_nat(t), 0n) == True{} : Bool}) ->
  {EV.EV.vget(SP.offsv_run(t, dep, dst, c, gg, m0), idx)
   == EV.EV.vget(m0, idx) : U32}:
  +er = SP.offsv_run_eq(t, dep, dst, c, gg, m0)
  Equal.trans(U32,
    EV.EV.vget(SP.offsv_run(t, dep, dst, c, gg, m0), idx),
    EV.EV.vget(
      SP.offsv(Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), 0, 0, t, dep, dst, dst,
        c, gg, EV.EV.vget(m0, S.dirty(dep, c, gg)), 0, m0,
        EV.EV.vget(m0, U32.add(S.ne_at(dep, c, gg), 0))), idx),
    EV.EV.vget(m0, idx),
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, idx),
      SP.offsv_run(t, dep, dst, c, gg, m0),
      SP.offsv(Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), 0, 0, t, dep, dst, dst,
        c, gg, EV.EV.vget(m0, S.dirty(dep, c, gg)), 0, m0,
        EV.EV.vget(m0, U32.add(S.ne_at(dep, c, gg), 0))), er),
    SP.offsv_frame(U32.to_nat(t), d, Nat.add(Nat.mul(U32.to_nat(t), 8n), 67n), m0, m0,
      dep, c, gg, t, 0, 0n, dst, dst, EV.EV.vget(m0, S.dirty(dep, c, gg)), 0,
      EV.EV.vget(m0, U32.add(S.ne_at(dep, c, gg), 0)), idx,
      hlay, hdlt, hfit, hdep, ht256, SP.nat_lt_of_u32(0, t, htpos),
      {==}, {==}, SP.offs_fuel_p8(t), {==}, hlt255, hnd,
      SP.offs_agrees_ne_refl(m0, dep, c, gg, U32.to_nat(t)),
      SP.offs_agrees_cnt_refl(m0, dep, c, gg, U32.to_nat(t), 0n),
      hd, hzi, hdisj))



# ===========================================================================
# Part 1: `S.cnt` — word helpers, list specs, view mirror, invariant & proof
# ===========================================================================

# ---------------------------------------------------------------------------
# Word-level helpers: `shrn2_le`, `sk == 0` for `noskip`, `pk & 4095 == t`
# ---------------------------------------------------------------------------

def SP.word_shr_le_b(b: Bool, +m: Nat, +t: Word(m),
    +h1: {Nat.is_le(Word.to_nat(m, t), Nat.double(Word.to_nat(m, t))) == True{} : Bool}) ->
  {Nat.is_le(Word.to_nat(m, t), Word.to_nat(1n+m, WCon{b, t})) == True{} : Bool}:
  match b:
    case False{}:
      h1
    case True{}:
      NatProof.Nat.is_le_trans(Word.to_nat(m, t), Nat.double(Word.to_nat(m, t)),
        1n+Nat.double(Word.to_nat(m, t)), h1,
        NatProof.Nat.is_le_of_lt(Nat.double(Word.to_nat(m, t)), 1n+Nat.double(Word.to_nat(m, t)),
          NatProof.Nat.is_lt_succ_self(Nat.double(Word.to_nat(m, t)))))

def SP.word_to_nat_shr_pad(+m: Nat, +w: Word(m)) ->
  {Word.to_nat(1n+m, Word.shr.pad(m, w)) == Word.to_nat(m, w) : Nat}:
  match m:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{False{}, +t}:
          Equal.cong(Nat, Nat, z => Nat.double(z),
            Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t),
            SP.word_to_nat_shr_pad(p, t))
        case WCon{True{}, +t}:
          Equal.cong(Nat, Nat, z => 1n+Nat.double(z),
            Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t),
            SP.word_to_nat_shr_pad(p, t))

def SP.nat_le_double(+n: Nat) ->
  {Nat.is_le(n, Nat.double(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      NatProof.Nat.is_le_trans(p, Nat.double(p), 1n+Nat.double(p),
        SP.nat_le_double(p),
        NatProof.Nat.is_le_of_lt(Nat.double(p), 1n+Nat.double(p),
          NatProof.Nat.is_lt_succ_self(Nat.double(p))))

def SP.word_shr_le(+m: Nat, +w: Word(1n+m)) ->
  {Nat.is_le(Word.to_nat(1n+m, Word.shr(1n+m, w)), Word.to_nat(1n+m, w)) == True{} : Bool}:
  match w:
    case WCon{+b, +t}:
      +e1 : {Word.to_nat(1n+m, Word.shr(1n+m, WCon{b, t}))
             == Word.to_nat(m, t) : Nat} =
        SP.word_to_nat_shr_pad(m, t)
      +h1 : {Nat.is_le(Word.to_nat(m, t), Nat.double(Word.to_nat(m, t))) == True{} : Bool} =
        SP.nat_le_double(Word.to_nat(m, t))
      +h2 : {Nat.is_le(Word.to_nat(m, t), Word.to_nat(1n+m, WCon{b, t})) == True{} : Bool} =
        SP.word_shr_le_b(b, m, t, h1)
      NatProof.Nat.is_le_eq_l(Word.to_nat(1n+m, WCon{b, t}),
        Word.to_nat(m, t), Word.to_nat(1n+m, Word.shr(1n+m, WCon{b, t})),
        Equal.sym(Nat, Word.to_nat(1n+m, Word.shr(1n+m, WCon{b, t})),
          Word.to_nat(m, t), e1), h2)

def SP.u32_shr_le(+u: U32) ->
  {Nat.is_le(U32.to_nat(U32.shr(u)), U32.to_nat(u)) == True{} : Bool}:
  match u:
    case U32{+w}:
      SP.word_shr_le(31n, w)

def SP.u32_shrn2_le(+u: U32) ->
  {Nat.is_le(U32.to_nat(U32.shrn(u, 2n)), U32.to_nat(u)) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(U32.shr(U32.shr(u))),
    U32.to_nat(U32.shr(u)), U32.to_nat(u),
    SP.u32_shr_le(U32.shr(u)), SP.u32_shr_le(u))

# `0/1` characterization of `U32.shrn(u, 31n)`.
def SP.shr31_b01(+u: U32) ->
  {U32.shrn(u, 31n) == FA.FA.b01(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u))) : U32}:
  match u:
    case U32{+w}:
      Equal.trans(U32, U32.shrn(U32{w}, 31n),
        U32{WCon{FA.FA.msb(32n, False{}, w), Word.zero(31n)}},
        FA.FA.b01(FA.FA.msb(32n, False{}, w)),
        FA.FA.shr31(w),
        FA.FA.bit01(FA.FA.msb(32n, False{}, w)))

# `sk == 0` when `skip == noskip()` (0xFFFFFFFF) and `i < 2^31`.
def SP.word_ones(+m: Nat) -> Word(m):
  match m:
    case 0n:
      WNil{}
    case 1n++p:
      WCon{True{}, SP.word_ones(p)}

def SP.msb_sub_ones(+m: Nat, +d1: Bool, +d2: Bool, +w: Word(m),
    +hd: {d1 == Bool.not(d2) : Bool}) ->
  {FA.FA.msb(m, d1, Word.adc(m, SP.word_ones(m), w, True{}, True{}))
   == Bool.not(FA.FA.msb(m, d2, w)) : Bool}:
  match m:
    case 0n:
      match w:
        case WNil{}:
          hd
    case 1n++p:
      match w:
        case WCon{False{}, +wt}:
          SP.msb_sub_ones(p, True{}, False{}, wt, {==})
        case WCon{True{}, +wt}:
          SP.msb_sub_ones(p, False{}, True{}, wt, {==})

def SP.or_b01_one(b: Bool) -> {U32.or(FA.FA.b01(b), 1) == 1 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def SP.msb_ignore_d(+p: Nat, +d1: Bool, +d2: Bool, +w: Word(1n+p)) ->
  {FA.FA.msb(1n+p, d1, w) == FA.FA.msb(1n+p, d2, w) : Bool}:
  match w:
    case WCon{+bh, +bt}:
      {==}

def SP.sk_noskip_zero(+i: U32,
    +hi: {U32.is_lt(i, 2147483648) == True{} : Bool}) ->
  {U32.sub(1, U32.or(U32.shrn(U32.sub(i, SP.noskip()), 31n),
                     U32.shrn(U32.sub(SP.noskip(), i), 31n))) == 0 : U32}:
  match i:
    case U32{+wi}:
      +hm : {FA.FA.msb(32n, False{}, wi) == False{} : Bool} = FA.FA.lt_hyp(wi, hi)
      +hsub : {FA.FA.msb(32n, False{}, Word.adc(32n, SP.word_ones(32n), wi, True{}, True{}))
               == True{} : Bool} =
        Equal.trans(Bool,
          FA.FA.msb(32n, False{}, Word.adc(32n, SP.word_ones(32n), wi, True{}, True{})),
          Bool.not(FA.FA.msb(32n, True{}, wi)),
          True{},
          SP.msb_sub_ones(32n, False{}, True{}, wi, {==}),
          Equal.cong(Bool, Bool, z => Bool.not(z),
            FA.FA.msb(32n, True{}, wi), False{},
            Equal.trans(Bool, FA.FA.msb(32n, True{}, wi), FA.FA.msb(32n, False{}, wi), False{},
              SP.msb_ignore_d(31n, True{}, False{}, wi), hm)))
      +e2 : {U32.shrn(U32.sub(SP.noskip(), U32{wi}), 31n) == 1 : U32} =
        Equal.trans(U32,
          U32.shrn(U32.sub(SP.noskip(), U32{wi}), 31n),
          FA.FA.b01(FA.FA.msb(32n, False{}, Word.adc(32n, SP.word_ones(32n), wi, True{}, True{}))),
          1,
          SP.shr31_b01(U32.sub(SP.noskip(), U32{wi})),
          Equal.cong(Bool, U32, z => FA.FA.b01(z),
            FA.FA.msb(32n, False{}, Word.adc(32n, SP.word_ones(32n), wi, True{}, True{})),
            True{}, hsub))
      +b1 = FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(U32{wi}, SP.noskip())))
      +e1 : {U32.shrn(U32.sub(U32{wi}, SP.noskip()), 31n) == FA.FA.b01(b1) : U32} =
        SP.shr31_b01(U32.sub(U32{wi}, SP.noskip()))
      +eor : {U32.or(U32.shrn(U32.sub(U32{wi}, SP.noskip()), 31n),
                     U32.shrn(U32.sub(SP.noskip(), U32{wi}), 31n)) == 1 : U32} =
        Equal.trans(U32,
          U32.or(U32.shrn(U32.sub(U32{wi}, SP.noskip()), 31n),
                 U32.shrn(U32.sub(SP.noskip(), U32{wi}), 31n)),
          U32.or(FA.FA.b01(b1), 1), 1,
          Equal.trans(U32,
            U32.or(U32.shrn(U32.sub(U32{wi}, SP.noskip()), 31n),
                   U32.shrn(U32.sub(SP.noskip(), U32{wi}), 31n)),
            U32.or(FA.FA.b01(b1), U32.shrn(U32.sub(SP.noskip(), U32{wi}), 31n)),
            U32.or(FA.FA.b01(b1), 1),
            Equal.cong(U32, U32, z => U32.or(z, U32.shrn(U32.sub(SP.noskip(), U32{wi}), 31n)),
              U32.shrn(U32.sub(U32{wi}, SP.noskip()), 31n), FA.FA.b01(b1), e1),
            Equal.cong(U32, U32, z => U32.or(FA.FA.b01(b1), z),
              U32.shrn(U32.sub(SP.noskip(), U32{wi}), 31n), 1, e2)),
          SP.or_b01_one(b1))
      Equal.cong(U32, U32, z => U32.sub(1, z),
        U32.or(U32.shrn(U32.sub(U32{wi}, SP.noskip()), 31n),
               U32.shrn(U32.sub(SP.noskip(), U32{wi}), 31n)),
        1, eor)

# Low-k-bits-zero word predicate for proving `U32.and(pk, 4095) == t`.
def SP.wlow0(+k: Nat, +m: Nat, +w: Word(m)) -> Bool:
  match k m:
    case 0n _:
      True{}
    case 1n++kp 0n:
      True{}
    case 1n++kp 1n++mp:
      match w:
        case WCon{False{}, +wt}:
          SP.wlow0(kp, mp, wt)
        case WCon{True{}, _}:
          False{}

def SP.wlow0_zero(+k: Nat, +m: Nat) ->
  {SP.wlow0(k, m, Word.zero(m)) == True{} : Bool}:
  match k m:
    case 0n _:
      {==}
    case 1n++kp 0n:
      {==}
    case 1n++kp 1n++mp:
      SP.wlow0_zero(kp, mp)

def SP.wlow0_weaken(+k: Nat, +m: Nat, +w: Word(m),
    +h: {SP.wlow0(1n+k, m, w) == True{} : Bool}) ->
  {SP.wlow0(k, m, w) == True{} : Bool}:
  match k m:
    case 0n _:
      {==}
    case 1n++kp 0n:
      {==}
    case 1n++kp 1n++mp:
      match w:
        case WCon{False{}, +wt}:
          SP.wlow0_weaken(kp, mp, wt, h)
        case WCon{True{}, +wt}:
          Empty.absurd({SP.wlow0(1n+kp, 1n+mp, WCon{True{}, wt}) == True{} : Bool},
            Logic.Proof.false_ne_true(h))

def SP.wlow0_shl_put(+k: Nat, +m: Nat, +w: Word(m),
    +h: {SP.wlow0(k, m, w) == True{} : Bool}) ->
  {SP.wlow0(1n+k, m, Word.shl.put(m, False{}, w)) == True{} : Bool}:
  match k m:
    case 0n 0n:
      {==}
    case 0n 1n++mp:
      match w:
        case WCon{_, _}:
          {==}
    case 1n++kp 0n:
      {==}
    case 1n++kp 1n++mp:
      match w:
        case WCon{False{}, +wt}:
          SP.wlow0_shl_put(kp, mp, wt, h)
        case WCon{True{}, +wt}:
          Empty.absurd({SP.wlow0(2n+kp, 1n+mp, Word.shl.put(1n+mp, False{}, WCon{True{}, wt})) == True{} : Bool},
            Logic.Proof.false_ne_true(h))

def SP.wlow0_shl(+k: Nat, +m: Nat, +w: Word(m),
    +h: {SP.wlow0(k, m, w) == True{} : Bool}) ->
  {SP.wlow0(k, m, Word.shl(m, w)) == True{} : Bool}:
  match k m:
    case 0n _:
      {==}
    case 1n++kp 0n:
      {==}
    case 1n++kp 1n++mp:
      match w:
        case WCon{False{}, +wt}:
          SP.wlow0_weaken(kp, mp, Word.shl.put(mp, False{}, wt),
            SP.wlow0_shl_put(kp, mp, wt, h))
        case WCon{True{}, +wt}:
          Empty.absurd({SP.wlow0(1n+kp, 1n+mp, Word.shl(1n+mp, WCon{True{}, wt})) == True{} : Bool},
            Logic.Proof.false_ne_true(h))

def SP.wlow0_add(+k: Nat, +m: Nat, +a: Word(m), +b: Word(m),
    +ha: {SP.wlow0(k, m, a) == True{} : Bool},
    +hb: {SP.wlow0(k, m, b) == True{} : Bool}) ->
  {SP.wlow0(k, m, Word.adc(m, a, b, False{}, False{})) == True{} : Bool}:
  match k m:
    case 0n _:
      {==}
    case 1n++kp 0n:
      {==}
    case 1n++kp 1n++mp:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          SP.wlow0_add(kp, mp, at, bt, ha, hb)
        case WCon{True{}, +at} _:
          Empty.absurd({SP.wlow0(1n+kp, 1n+mp, Word.adc(1n+mp, WCon{True{}, at}, b, False{}, False{})) == True{} : Bool},
            Logic.Proof.false_ne_true(ha))
        case WCon{False{}, +at} WCon{True{}, +bt}:
          Empty.absurd({SP.wlow0(1n+kp, 1n+mp, Word.adc(1n+mp, WCon{False{}, at}, WCon{True{}, bt}, False{}, False{})) == True{} : Bool},
            Logic.Proof.false_ne_true(hb))

def SP.wlow0_mul_go(+k: Nat, +n: Nat, +m: Nat, +a: Word(m), +b: Word(n), +acc: Word(n),
    +hb: {SP.wlow0(k, n, b) == True{} : Bool},
    +hacc: {SP.wlow0(k, n, acc) == True{} : Bool}) ->
  {SP.wlow0(k, n, Word.mul.go(n, m, a, b, acc)) == True{} : Bool}:
  match m:
    case 0n:
      match a:
        case WNil{}:
          hacc
    case 1n++mp:
      match a:
        case WCon{False{}, +at}:
          SP.wlow0_mul_go(k, n, mp, at, Word.shl(n, b), acc,
            SP.wlow0_shl(k, n, b, hb), hacc)
        case WCon{True{}, +at}:
          SP.wlow0_mul_go(k, n, mp, at, Word.shl(n, b),
            Word.adc(n, acc, b, False{}, False{}),
            SP.wlow0_shl(k, n, b, hb), SP.wlow0_add(k, n, acc, b, hacc, hb))

def SP.wmask_low(+k: Nat, +m: Nat) -> Word(m):
  match k m:
    case _ 0n:
      WNil{}
    case 0n 1n++mp:
      Word.zero(1n+mp)
    case 1n++kp 1n++mp:
      WCon{True{}, SP.wmask_low(kp, mp)}

def SP.wand_zero(+m: Nat, +w: Word(m)) ->
  {Word.and(m, w, Word.zero(m)) == Word.zero(m) : Word(m)}:
  match m:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++mp:
      match w:
        case WCon{False{}, +wt}:
          Equal.cong(Word(mp), Word(1n+mp), z => WCon{False{}, z},
            Word.and(mp, wt, Word.zero(mp)), Word.zero(mp), SP.wand_zero(mp, wt))
        case WCon{True{}, +wt}:
          Equal.cong(Word(mp), Word(1n+mp), z => WCon{False{}, z},
            Word.and(mp, wt, Word.zero(mp)), Word.zero(mp), SP.wand_zero(mp, wt))

def SP.wand_add_low0(+k: Nat, +m: Nat, +a: Word(m), +b: Word(m),
    +hb: {SP.wlow0(k, m, b) == True{} : Bool}) ->
  {Word.and(m, Word.adc(m, a, b, False{}, False{}), SP.wmask_low(k, m))
   == Word.and(m, a, SP.wmask_low(k, m)) : Word(m)}:
  match k m:
    case 0n 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 0n 1n++mp:
      Equal.trans(Word(1n+mp),
        Word.and(1n+mp, Word.adc(1n+mp, a, b, False{}, False{}), Word.zero(1n+mp)),
        Word.zero(1n+mp),
        Word.and(1n+mp, a, Word.zero(1n+mp)),
        SP.wand_zero(1n+mp, Word.adc(1n+mp, a, b, False{}, False{})),
        Equal.sym(Word(1n+mp), Word.and(1n+mp, a, Word.zero(1n+mp)), Word.zero(1n+mp),
          SP.wand_zero(1n+mp, a)))
    case 1n++kp 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++kp 1n++mp:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          Equal.cong(Word(mp), Word(1n+mp), z => WCon{False{}, z},
            Word.and(mp, Word.adc(mp, at, bt, False{}, False{}), SP.wmask_low(kp, mp)),
            Word.and(mp, at, SP.wmask_low(kp, mp)),
            SP.wand_add_low0(kp, mp, at, bt, hb))
        case WCon{True{}, +at} WCon{False{}, +bt}:
          Equal.cong(Word(mp), Word(1n+mp), z => WCon{True{}, z},
            Word.and(mp, Word.adc(mp, at, bt, False{}, False{}), SP.wmask_low(kp, mp)),
            Word.and(mp, at, SP.wmask_low(kp, mp)),
            SP.wand_add_low0(kp, mp, at, bt, hb))
        case _ WCon{True{}, +bt}:
          Empty.absurd(
            {Word.and(1n+mp, Word.adc(1n+mp, a, WCon{True{}, bt}, False{}, False{}),
               SP.wmask_low(1n+kp, 1n+mp))
             == Word.and(1n+mp, a, SP.wmask_low(1n+kp, 1n+mp)) : Word(1n+mp)},
            Logic.Proof.false_ne_true(hb))

def SP.word_zf0_eq_zero(+m: Nat, +w: Word(m),
    +hz: {Arr.Arr.word_zero_from(0n, m, w) == True{} : Bool}) ->
  {w == Word.zero(m) : Word(m)}:
  match m:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++mp:
      match w:
        case WCon{False{}, +wt}:
          Equal.cong(Word(mp), Word(1n+mp), z => WCon{False{}, z},
            wt, Word.zero(mp), SP.word_zf0_eq_zero(mp, wt, hz))
        case WCon{True{}, +wt}:
          Empty.absurd({WCon{True{}, wt} == Word.zero(1n+mp) : Word(1n+mp)},
            Logic.Proof.false_ne_true(hz))

def SP.wand_zf_eq(+k: Nat, +m: Nat, +w: Word(m),
    +hz: {Arr.Arr.word_zero_from(k, m, w) == True{} : Bool}) ->
  {Word.and(m, w, SP.wmask_low(k, m)) == w : Word(m)}:
  match k m:
    case 0n 0n:
      match w:
        case WNil{}:
          {==}
    case 0n 1n++mp:
      match w:
        case WCon{False{}, +wt}:
          Equal.cong(Word(mp), Word(1n+mp), z => WCon{False{}, z},
            Word.and(mp, wt, Word.zero(mp)), wt,
            Equal.trans(Word(mp), Word.and(mp, wt, Word.zero(mp)), Word.zero(mp), wt,
              SP.wand_zero(mp, wt),
              Equal.sym(Word(mp), wt, Word.zero(mp), SP.word_zf0_eq_zero(mp, wt, hz))))
        case WCon{True{}, +wt}:
          Empty.absurd({Word.and(1n+mp, WCon{True{}, wt}, Word.zero(1n+mp)) == WCon{True{}, wt} : Word(1n+mp)},
            Logic.Proof.false_ne_true(hz))
    case 1n++kp 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++kp 1n++mp:
      match w:
        case WCon{False{}, +wt}:
          Equal.cong(Word(mp), Word(1n+mp), z => WCon{False{}, z},
            Word.and(mp, wt, SP.wmask_low(kp, mp)), wt,
            SP.wand_zf_eq(kp, mp, wt, hz))
        case WCon{True{}, +wt}:
          Equal.cong(Word(mp), Word(1n+mp), z => WCon{True{}, z},
            Word.and(mp, wt, SP.wmask_low(kp, mp)), wt,
            SP.wand_zf_eq(kp, mp, wt, hz))

def SP.pk_and_4095_go(+wt: Word(32n), +wd: Word(32n), +wh: Word(32n),
    +hzt: {Arr.Arr.word_zero_from(12n, 32n, wt) == True{} : Bool}) ->
  {U32.and(U32.add(U32.add(U32{wt}, U32.mul(U32{wd}, 4096)), U32.mul(U32{wh}, 16777216)), 4095)
   == U32{wt} : U32}:
  +w1 = Word.mul(32n, wd, Arr.Arr.u32_word(4096))
  +w2 = Word.mul(32n, wh, Arr.Arr.u32_word(16777216))
  +hl1 : {SP.wlow0(12n, 32n, w1) == True{} : Bool} =
    SP.wlow0_mul_go(12n, 32n, 32n, wd, Arr.Arr.u32_word(4096), Word.zero(32n), {==}, {==})
  +hl2 : {SP.wlow0(12n, 32n, w2) == True{} : Bool} =
    SP.wlow0_mul_go(12n, 32n, 32n, wh, Arr.Arr.u32_word(16777216), Word.zero(32n), {==}, {==})
  +wt1 = Word.adc(32n, wt, w1, False{}, False{})
  +e1 = SP.wand_add_low0(12n, 32n, wt1, w2, hl2)
  +e2 = SP.wand_add_low0(12n, 32n, wt, w1, hl1)
  +e3 = SP.wand_zf_eq(12n, 32n, wt, hzt)
  Equal.cong(Word(32n), U32, z => U32{z},
    Word.and(32n, Word.adc(32n, wt1, w2, False{}, False{}), SP.wmask_low(12n, 32n)),
    wt,
    Equal.trans(Word(32n),
      Word.and(32n, Word.adc(32n, wt1, w2, False{}, False{}), SP.wmask_low(12n, 32n)),
      Word.and(32n, wt1, SP.wmask_low(12n, 32n)), wt, e1,
      Equal.trans(Word(32n),
        Word.and(32n, wt1, SP.wmask_low(12n, 32n)),
        Word.and(32n, wt, SP.wmask_low(12n, 32n)), wt, e2, e3)))

def SP.pk_and_4095(+t: U32, +dup: U32, +hw: U32,
    +ht: {U32.is_lt(t, 4096) == True{} : Bool}) ->
  {U32.and(U32.add(U32.add(t, U32.mul(dup, 4096)), U32.mul(hw, 16777216)), 4095)
   == t : U32}:
  match t dup hw:
    case U32{+wt} U32{+wd} U32{+wh}:
      SP.pk_and_4095_go(wt, wd, wh,
        SP.u32_zero_from_of_lt_pow2(12n, U32{wt}, {==}, ht))

# ---------------------------------------------------------------------------
# Feedback table reader and geometry for fb / sets / qgen
# ---------------------------------------------------------------------------

def SP.fb_byte(+w: U32, +lane: U32) -> U32:
  +hi = U32.sub(1, U32.shrn(U32.sub(lane, 2), 31n))
  +t1 = U32.add(w, U32.mul(hi, U32.sub(U32.shrn(w, 16n), w)))
  +t2 = U32.add(t1, U32.mul(U32.and(lane, 1), U32.sub(U32.shrn(t1, 8n), t1)))
  U32.and(t2, 255)

def SP.fb_at(+m: EV.EV.Tr, +c: U32, +g: U32, +x: U32) -> U32:
  +fi = U32.add(U32.mul(g, c), x)
  SP.fb_byte(EV.EV.vget(m, U32.shrn(fi, 2n)), U32.and(fi, 3))

def SP.off_z1_le_sets(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_sets(c, gg))) == True{} : Bool}:
  +h1 = GL.GL.le_next(G.off_z1(c, gg), c, G.off_z2(c, gg), GL.GL.off_z1_nat(c, gg, hlay))
  +h2 = GL.GL.le_next(G.off_z2(c, gg), c, G.off_cmask(c, gg), GL.GL.off_z2_nat(c, gg, hlay))
  +h3 = GL.GL.le_next(G.off_cmask(c, gg), c, G.off_cat(c, gg), GL.GL.off_cmask_nat(c, gg, hlay))
  +h4 = GL.GL.le_next(G.off_cat(c, gg), U32.mul(5, c), G.off_cdup(c, gg), GL.GL.off_cat_nat(c, gg, hlay))
  +h5 = GL.GL.le_next(G.off_cdup(c, gg), c, G.off_c2g(c, gg), GL.GL.off_cdup_nat(c, gg, hlay))
  +h6 = GL.GL.le_next(G.off_c2g(c, gg), c, G.off_gmask(c, gg), GL.GL.off_c2g_nat(c, gg, hlay))
  +h7 = GL.GL.le_next(G.off_gmask(c, gg), gg, G.off_gpack(c, gg), GL.GL.off_gmask_nat(c, gg, hlay))
  +h8 = GL.GL.le_next(G.off_gpack(c, gg), gg, G.off_cpack(c, gg), GL.GL.off_gpack_nat(c, gg, hlay))
  +h9 = GL.GL.le_next(G.off_cpack(c, gg), c, G.off_gcls(c, gg), GL.GL.off_cpack_nat(c, gg, hlay))
  +h10 = GL.GL.le_next(G.off_gcls(c, gg), gg, G.off_hh(c, gg), GL.GL.off_gcls_nat(c, gg, hlay))
  +h11 = GL.GL.le_next(G.off_hh(c, gg), G.hh_size(), G.off_cap(c, gg), GL.GL.off_hh_nat(c, gg, hlay))
  +h12 = GL.GL.le_next(G.off_cap(c, gg), G.cap_size(c), G.off_tt(c, gg), GL.GL.off_cap_nat(c, gg, hlay))
  +h13 = GL.GL.le_next(G.off_tt(c, gg), G.tt_size(c), G.off_sets(c, gg), GL.GL.off_tt_nat(c, gg, hlay))
  +a1 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_z2(c, gg)), U32.to_nat(G.off_cmask(c, gg)), h1, h2)
  +a2 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_cmask(c, gg)), U32.to_nat(G.off_cat(c, gg)), a1, h3)
  +a3 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_cat(c, gg)), U32.to_nat(G.off_cdup(c, gg)), a2, h4)
  +a4 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_cdup(c, gg)), U32.to_nat(G.off_c2g(c, gg)), a3, h5)
  +a5 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_c2g(c, gg)), U32.to_nat(G.off_gmask(c, gg)), a4, h6)
  +a6 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_gmask(c, gg)), U32.to_nat(G.off_gpack(c, gg)), a5, h7)
  +a7 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(G.off_cpack(c, gg)), a6, h8)
  +a8 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(G.off_gcls(c, gg)), a7, h9)
  +a9 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_gcls(c, gg)), U32.to_nat(G.off_hh(c, gg)), a8, h10)
  +a10 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_hh(c, gg)), U32.to_nat(G.off_cap(c, gg)), a9, h11)
  +a11 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_cap(c, gg)), U32.to_nat(G.off_tt(c, gg)), a10, h12)
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_tt(c, gg)), U32.to_nat(G.off_sets(c, gg)), a11, h13)

def SP.off_sets_le_cnt(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_sets(c, gg)), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool}:
  GL.GL.le_next(G.off_sets(c, gg), U32.mul(G.depths(), c), G.off_cnt(c, gg), GL.GL.off_sets_nat(c, gg, hlay))

def SP.off_cnt_le_total(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.total_size(c, gg))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_off(c, gg)),
    U32.to_nat(G.total_size(c, gg)),
    GL.GL.le_next(G.off_cnt(c, gg), U32.mul(G.depths(), 256), G.off_off(c, gg), GL.GL.off_cnt_nat(c, gg, hlay)),
    SP.off_off_le_total(c, gg, hlay))

# `wid = (g*c + x) >> 2 < off_z1(c, gg)` when `g < gg < 32768` and `x < c < 65536`.
def SP.fb_wid_lt_z1(+c: U32, +gg: U32, +g: U32, +x: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hx: {U32.is_lt(x, c) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(U32.shrn(U32.add(U32.mul(g, c), x), 2n)),
             U32.to_nat(G.off_z1(c, gg))) == True{} : Bool}:
  +hzc = SP.u32_zero_from_of_lt_pow2(16n, c, {==}, hc)
  +hzgg = SP.u32_zero_from_of_lt_pow2(15n, gg, {==}, hgg)
  +hg32k = SP.u32_lt_trans(g, gg, 32768, hg, hgg)
  +hzg = SP.u32_zero_from_of_lt_pow2(15n, g, {==}, hg32k)
  +em_gg : {U32.to_nat(G.off_z1(c, gg)) == Nat.mul(U32.to_nat(gg), U32.to_nat(c)) : Nat} =
    FM.FM.u32_mul_nat(gg, c, 15n, 16n, hzgg, hzc, {==})
  +em_g : {U32.to_nat(U32.mul(g, c)) == Nat.mul(U32.to_nat(g), U32.to_nat(c)) : Nat} =
    FM.FM.u32_mul_nat(g, c, 15n, 16n, hzg, hzc, {==})
  +h1 : {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(x)),
                   Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(c))) == True{} : Bool} =
    FT.FT.nat_lt_add_l(U32.to_nat(x), U32.to_nat(c),
      Nat.mul(U32.to_nat(g), U32.to_nat(c)), SP.nat_lt_of_u32(x, c, hx))
  +h2 : {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(x)),
                   Nat.mul(1n+U32.to_nat(g), U32.to_nat(c))) == True{} : Bool} =
    SP.nat_lt_eq_r(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(x)),
      Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(c)),
      Nat.mul(1n+U32.to_nat(g), U32.to_nat(c)),
      NatProof.NatPrf.add_comm(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(c)), h1)
  +h3 : {Nat.is_le(Nat.mul(1n+U32.to_nat(g), U32.to_nat(c)),
                   Nat.mul(U32.to_nat(gg), U32.to_nat(c))) == True{} : Bool} =
    CB.CB.is_le_mul_l(1n+U32.to_nat(g), U32.to_nat(gg), U32.to_nat(c),
      SP.nat_succ_le_of_lt(U32.to_nat(g), U32.to_nat(gg), SP.nat_lt_of_u32(g, gg, hg)))
  +hlt_z1 : {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(x)),
                       U32.to_nat(G.off_z1(c, gg))) == True{} : Bool} =
    SP.nat_lt_eq_r(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(x)),
      Nat.mul(U32.to_nat(gg), U32.to_nat(c)), U32.to_nat(G.off_z1(c, gg)),
      Equal.sym(Nat, U32.to_nat(G.off_z1(c, gg)), Nat.mul(U32.to_nat(gg), U32.to_nat(c)), em_gg),
      NatProof.Nat.is_lt_le_trans(
        Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(x)),
        Nat.mul(1n+U32.to_nat(g), U32.to_nat(c)),
        Nat.mul(U32.to_nat(gg), U32.to_nat(c)), h2, h3))
  +hgc_le : {Nat.is_le(U32.to_nat(U32.mul(g, c)), U32.to_nat(G.off_z1(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(U32.to_nat(U32.mul(g, c)), U32.to_nat(G.off_z1(c, gg)),
      NatProof.Nat.is_le_lt_trans(U32.to_nat(U32.mul(g, c)),
        Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(x)),
        U32.to_nat(G.off_z1(c, gg)),
        NatProof.Nat.is_le_eq_l(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(x)),
          Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(U32.mul(g, c)),
          Equal.sym(Nat, U32.to_nat(U32.mul(g, c)), Nat.mul(U32.to_nat(g), U32.to_nat(c)), em_g),
          FT.FT.nat_le_add_l(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(x))),
        hlt_z1))
  +hgc30 : {U32.is_lt(U32.mul(g, c), 1073741824) == True{} : Bool} =
    SP.u32_le_lt_trans(U32.mul(g, c), G.off_z1(c, gg), 1073741824,
      SP.u32_le_of_nat(U32.mul(g, c), G.off_z1(c, gg), hgc_le),
      GL.GL.off_z1_lt(c, gg, hlay))
  +hx30 : {U32.is_lt(x, 1073741824) == True{} : Bool} =
    SP.u32_lt_trans(x, c, 1073741824, hx, SP.u32_lt_trans(c, 65536, 1073741824, hc, {==}))
  +efi : {U32.to_nat(U32.add(U32.mul(g, c), x))
          == Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(x)) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(U32.mul(g, c), x)),
      Nat.add(U32.to_nat(U32.mul(g, c)), U32.to_nat(x)),
      Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(x)),
      GL.GL.add_nat(U32.mul(g, c), x, hgc30, hx30),
      Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(x)),
        U32.to_nat(U32.mul(g, c)), Nat.mul(U32.to_nat(g), U32.to_nat(c)), em_g))
  +hfi_lt : {Nat.is_lt(U32.to_nat(U32.add(U32.mul(g, c), x)),
                       U32.to_nat(G.off_z1(c, gg))) == True{} : Bool} =
    SP.nat_lt_eq_l(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(x)),
      U32.to_nat(U32.add(U32.mul(g, c), x)), U32.to_nat(G.off_z1(c, gg)),
      Equal.sym(Nat, U32.to_nat(U32.add(U32.mul(g, c), x)),
        Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(x)), efi), hlt_z1)
  NatProof.Nat.is_le_lt_trans(
    U32.to_nat(U32.shrn(U32.add(U32.mul(g, c), x), 2n)),
    U32.to_nat(U32.add(U32.mul(g, c), x)),
    U32.to_nat(G.off_z1(c, gg)),
    SP.u32_shrn2_le(U32.add(U32.mul(g, c), x)), hfi_lt)

# `qgen` result cells (`pkcell`, `n3cell`, `sqcell`): bounds and distinctness.
def SP.qgen600_add_nat(+c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hk: {U32.is_lt(k, 168) == True{} : Bool}) ->
  {U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k))
   == Nat.add(U32.to_nat(G.off_qgen(c, gg)), Nat.add(U32.to_nat(600), U32.to_nat(k))) : Nat}:
  +hq30 = GL.GL.off_qgen_lt(c, gg, hlay)
  +e1 : {U32.to_nat(U32.add(G.off_qgen(c, gg), 600))
         == Nat.add(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(600)) : Nat} =
    GL.GL.add_nat(G.off_qgen(c, gg), 600, hq30, {==})
  +hb31 = SP.add_lt31_of_lt30(G.off_qgen(c, gg), 600, hq30, {==})
  +hk31 = SP.u32_lt_trans(k, 168, 2147483648, hk, {==})
  +e2 : {U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k))
         == Nat.add(U32.to_nat(U32.add(G.off_qgen(c, gg), 600)), U32.to_nat(k)) : Nat} =
    FU.FU.u32_add_nat(U32.add(G.off_qgen(c, gg), 600), k, hb31, hk31)
  Equal.trans(Nat,
    U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k)),
    Nat.add(Nat.add(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(600)), U32.to_nat(k)),
    Nat.add(U32.to_nat(G.off_qgen(c, gg)), Nat.add(U32.to_nat(600), U32.to_nat(k))),
    Equal.trans(Nat,
      U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k)),
      Nat.add(U32.to_nat(U32.add(G.off_qgen(c, gg), 600)), U32.to_nat(k)),
      Nat.add(Nat.add(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(600)), U32.to_nat(k)),
      e2,
      Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(k)),
        U32.to_nat(U32.add(G.off_qgen(c, gg), 600)),
        Nat.add(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(600)), e1)),
    NatProof.NatPrf.add_assoc(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(600), U32.to_nat(k)))

def SP.qgen600_bounds(+c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hk: {U32.is_lt(k, 168) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {Nat.is_le(U32.to_nat(G.off_qgen(c, gg)),
               U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k)),
               U32.to_nat(G.off_prof(c, gg))) == True{} : Bool}>:
  +ef = SP.qgen600_add_nat(c, gg, k, hlay, hk)
  +hlo = NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_qgen(c, gg)),
           Nat.add(U32.to_nat(G.off_qgen(c, gg)), Nat.add(U32.to_nat(600), U32.to_nat(k))),
           U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k)),
           Equal.sym(Nat, U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k)),
             Nat.add(U32.to_nat(G.off_qgen(c, gg)), Nat.add(U32.to_nat(600), U32.to_nat(k))), ef),
           FT.FT.nat_le_add_l(U32.to_nat(G.off_qgen(c, gg)), Nat.add(U32.to_nat(600), U32.to_nat(k))))
  +hk_lt = FT.FT.nat_lt_add_l(U32.to_nat(k), U32.to_nat(168), U32.to_nat(600),
             SP.nat_lt_of_u32(k, 168, hk))
  +hsum768 : {Nat.is_lt(Nat.add(U32.to_nat(600), U32.to_nat(k)), U32.to_nat(768)) == True{} : Bool} =
    SP.nat_lt_eq_r(Nat.add(U32.to_nat(600), U32.to_nat(k)),
      Nat.add(U32.to_nat(600), U32.to_nat(168)), U32.to_nat(768),
      Equal.sym(Nat, U32.to_nat(768), Nat.add(U32.to_nat(600), U32.to_nat(168)),
        GL.GL.add_nat(600, 168, {==}, {==})), hk_lt)
  +hhi = SP.nat_lt_eq_r(U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k)),
           Nat.add(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(768)),
           U32.to_nat(G.off_prof(c, gg)),
           Equal.sym(Nat, U32.to_nat(G.off_prof(c, gg)),
             Nat.add(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(768)), GL.GL.off_qgen_nat(c, gg, hlay)),
           SP.nat_lt_eq_l(
             Nat.add(U32.to_nat(G.off_qgen(c, gg)), Nat.add(U32.to_nat(600), U32.to_nat(k))),
             U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k)),
             Nat.add(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(768)),
             Equal.sym(Nat, U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k)),
               Nat.add(U32.to_nat(G.off_qgen(c, gg)), Nat.add(U32.to_nat(600), U32.to_nat(k))), ef),
             FT.FT.nat_lt_add_l(Nat.add(U32.to_nat(600), U32.to_nat(k)),
               U32.to_nat(768), U32.to_nat(G.off_qgen(c, gg)), hsum768)))
  Arr.DPair{hlo, hhi}

def SP.qgen600_zf(+d: Nat, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hk: {U32.is_lt(k, 168) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, U32.add(U32.add(G.off_qgen(c, gg), 600), k)) == True{} : Bool}:
  +hhi = SP.dsnd(
    {Nat.is_le(U32.to_nat(G.off_qgen(c, gg)),
               U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k))) == True{} : Bool},
    {Nat.is_lt(U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k)),
               U32.to_nat(G.off_prof(c, gg))) == True{} : Bool},
    SP.qgen600_bounds(c, gg, k, hlay, hk))
  SP.zf_of_lt_total(d, c, gg, U32.add(U32.add(G.off_qgen(c, gg), 600), k), hdlt, hfit,
    NatProof.Nat.is_lt_le_trans(
      U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k)),
      U32.to_nat(G.off_prof(c, gg)), U32.to_nat(G.total_size(c, gg)),
      hhi, SP.off_prof_le_total(c, gg, hlay)))

def SP.qgen600_ne(+c: U32, +gg: U32, +k1: U32, +k2: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hk1: {U32.is_lt(k1, 168) == True{} : Bool},
    +hk2: {U32.is_lt(k2, 168) == True{} : Bool},
    +hne: {U32.is_eq(k1, k2) == False{} : Bool}) ->
  {U32.is_eq(U32.add(U32.add(G.off_qgen(c, gg), 600), k1),
             U32.add(U32.add(G.off_qgen(c, gg), 600), k2)) == False{} : Bool}:
  +b = U32.add(G.off_qgen(c, gg), 600)
  +hb31 = SP.add_lt31_of_lt30(G.off_qgen(c, gg), 600, GL.GL.off_qgen_lt(c, gg, hlay), {==})
  +e1 = FU.FU.u32_add_nat(b, k1, hb31, SP.u32_lt_trans(k1, 168, 2147483648, hk1, {==}))
  +e2 = FU.FU.u32_add_nat(b, k2, hb31, SP.u32_lt_trans(k2, 168, 2147483648, hk2, {==}))
  +h2 : {Nat.is_eq(U32.to_nat(k1), U32.to_nat(k2)) == False{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(k1), U32.to_nat(k2)), U32.is_eq(k1, k2), False{},
      Equal.sym(Bool, U32.is_eq(k1, k2), Nat.is_eq(U32.to_nat(k1), U32.to_nat(k2)),
        FU.FU.u32_is_eq_nat(k1, k2)), hne)
  Equal.trans(Bool, U32.is_eq(U32.add(b, k1), U32.add(b, k2)),
    Nat.is_eq(U32.to_nat(U32.add(b, k1)), U32.to_nat(U32.add(b, k2))), False{},
    FU.FU.u32_is_eq_nat(U32.add(b, k1), U32.add(b, k2)),
    Equal.trans(Bool,
      Nat.is_eq(U32.to_nat(U32.add(b, k1)), U32.to_nat(U32.add(b, k2))),
      Nat.is_eq(Nat.add(U32.to_nat(b), U32.to_nat(k1)), Nat.add(U32.to_nat(b), U32.to_nat(k2))),
      False{},
      Equal.trans(Bool,
        Nat.is_eq(U32.to_nat(U32.add(b, k1)), U32.to_nat(U32.add(b, k2))),
        Nat.is_eq(Nat.add(U32.to_nat(b), U32.to_nat(k1)), U32.to_nat(U32.add(b, k2))),
        Nat.is_eq(Nat.add(U32.to_nat(b), U32.to_nat(k1)), Nat.add(U32.to_nat(b), U32.to_nat(k2))),
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, U32.to_nat(U32.add(b, k2))),
          U32.to_nat(U32.add(b, k1)), Nat.add(U32.to_nat(b), U32.to_nat(k1)), e1),
        Equal.cong(Nat, Bool, z => Nat.is_eq(Nat.add(U32.to_nat(b), U32.to_nat(k1)), z),
          U32.to_nat(U32.add(b, k2)), Nat.add(U32.to_nat(b), U32.to_nat(k2)), e2)),
      Equal.trans(Bool,
        Nat.is_eq(Nat.add(U32.to_nat(b), U32.to_nat(k1)), Nat.add(U32.to_nat(b), U32.to_nat(k2))),
        Nat.is_eq(U32.to_nat(k1), U32.to_nat(k2)), False{},
        SP.nat_is_eq_add_l(U32.to_nat(b), U32.to_nat(k1), U32.to_nat(k2)), h2)))

# ---------------------------------------------------------------------------
# Pure list specifications for `cnt` and `scatter`
# ---------------------------------------------------------------------------

def SP.cons_if(b: Bool, +x: U32, +xs: +List<U32>) -> +List<U32>:
  match b:
    case True{}:
      x <> xs
    case False{}:
      xs

def SP.inc_if(b: Bool, +n: Nat) -> Nat:
  match b:
    case True{}:
      1n+n
    case False{}:
      n

def SP.map_fb(+m: EV.EV.Tr, +c: U32, +g: U32, +xs: +List<U32>) -> +List<U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, +t}:
      SP.fb_at(m, c, g, x) <> SP.map_fb(m, c, g, t)

def SP.filter_fb(+m: EV.EV.Tr, +c: U32, +g: U32, +r: U32, +xs: +List<U32>) -> +List<U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, +t}:
      SP.cons_if(U32.is_eq(SP.fb_at(m, c, g, x), r), x, SP.filter_fb(m, c, g, r, t))

def SP.mem_u32(+r: U32, +xs: +List<U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+h, +t}:
      Bool.or(U32.is_eq(h, r), SP.mem_u32(r, t))

def SP.snoc_u32(+xs: +List<U32>, +x: U32) -> +List<U32>:
  List.append(&2, U32, xs, x <> Nil{})

def SP.snoc_if_new(+acc: +List<U32>, +r: U32, seen: Bool) -> +List<U32>:
  match seen:
    case True{}:
      acc
    case False{}:
      SP.snoc_u32(acc, r)

def SP.dedup_go(+xs: +List<U32>, +acc: +List<U32>) -> +List<U32>:
  match xs:
    case Nil{}:
      acc
    case Con{+r, +t}:
      SP.dedup_go(t, SP.snoc_if_new(acc, r, SP.mem_u32(r, acc)))

# Distinct values of `xs` in first-seen order.
def SP.dedup_first(+xs: +List<U32>) -> +List<U32>:
  SP.dedup_go(xs, Nil{})

def SP.count_u32(+r: U32, +xs: +List<U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+h, +t}:
      SP.inc_if(U32.is_eq(h, r), SP.count_u32(r, t))

def SP.list_nodup(+xs: +List<U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(Bool.not(SP.mem_u32(h, t)), SP.list_nodup(t))

def SP.list_all_lt(+u: U32, +xs: +List<U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(U32.is_lt(h, u), SP.list_all_lt(u, t))

# Basic list lemmas.
def SP.len_snoc(+xs: +List<U32>, +x: U32) ->
  {List.length(&2, U32, SP.snoc_u32(xs, x)) == 1n+List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, U32, SP.snoc_u32(t, x)), 1n+List.length(&2, U32, t),
        SP.len_snoc(t, x))

def SP.cells_from_snoc(+m: EV.EV.Tr, +base: U32, +k: Nat, +j: Nat) ->
  {SP.cells_from(m, base, Nat.add(k, 1n), j)
   == SP.snoc_u32(SP.cells_from(m, base, k, j),
        EV.EV.vget(m, EP.EP.at(base, Nat.add(j, k)))) : +List<U32>}:
  match k:
    case 0n:
      Equal.cong(Nat, +List<U32>, z => EV.EV.vget(m, EP.EP.at(base, z)) <> Nil{},
        j, Nat.add(j, 0n), Equal.sym(Nat, Nat.add(j, 0n), j, NatProof.NatPrf.add_zero(j)))
    case 1n++kp:
      +ih = SP.cells_from_snoc(m, base, kp, 1n+j)
      +e1 : {Nat.add(1n+j, kp) == Nat.add(j, 1n+kp) : Nat} = SP.add_succ_shift(j, kp)
      Equal.cong(+List<U32>, +List<U32>, z => EV.EV.vget(m, EP.EP.at(base, j)) <> z,
        SP.cells_from(m, base, Nat.add(kp, 1n), 1n+j),
        SP.snoc_u32(SP.cells_from(m, base, kp, 1n+j), EV.EV.vget(m, EP.EP.at(base, Nat.add(j, 1n+kp)))),
        Equal.trans(+List<U32>,
          SP.cells_from(m, base, Nat.add(kp, 1n), 1n+j),
          SP.snoc_u32(SP.cells_from(m, base, kp, 1n+j), EV.EV.vget(m, EP.EP.at(base, Nat.add(1n+j, kp)))),
          SP.snoc_u32(SP.cells_from(m, base, kp, 1n+j), EV.EV.vget(m, EP.EP.at(base, Nat.add(j, 1n+kp)))),
          ih,
          Equal.cong(Nat, +List<U32>,
            z => SP.snoc_u32(SP.cells_from(m, base, kp, 1n+j), EV.EV.vget(m, EP.EP.at(base, z))),
            Nat.add(1n+j, kp), Nat.add(j, 1n+kp), e1)))

def SP.cells_snoc(+m: EV.EV.Tr, +base: U32, +k: Nat) ->
  {SP.cells(m, base, 1n+k)
   == SP.snoc_u32(SP.cells(m, base, k), EV.EV.vget(m, EP.EP.at(base, k))) : +List<U32>}:
  +e1 : {1n+k == Nat.add(k, 1n) : Nat} =
    Equal.sym(Nat, Nat.add(k, 1n), 1n+k,
      Equal.trans(Nat, Nat.add(k, 1n), 1n+Nat.add(k, 0n), 1n+k,
        NatProof.NatPrf.add_succ(k, 0n),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(k, 0n), k, NatProof.NatPrf.add_zero(k))))
  Equal.trans(+List<U32>, SP.cells(m, base, 1n+k), SP.cells(m, base, Nat.add(k, 1n)),
    SP.snoc_u32(SP.cells(m, base, k), EV.EV.vget(m, EP.EP.at(base, k))),
    Equal.cong(Nat, +List<U32>, z => SP.cells(m, base, z), 1n+k, Nat.add(k, 1n), e1),
    SP.cells_from_snoc(m, base, k, 0n))

def SP.map_fb_snoc(+m: EV.EV.Tr, +c: U32, +g: U32, +xs: +List<U32>, +x: U32) ->
  {SP.map_fb(m, c, g, SP.snoc_u32(xs, x))
   == SP.snoc_u32(SP.map_fb(m, c, g, xs), SP.fb_at(m, c, g, x)) : +List<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(+List<U32>, +List<U32>, z => SP.fb_at(m, c, g, h) <> z,
        SP.map_fb(m, c, g, SP.snoc_u32(t, x)),
        SP.snoc_u32(SP.map_fb(m, c, g, t), SP.fb_at(m, c, g, x)),
        SP.map_fb_snoc(m, c, g, t, x))

def SP.filter_fb_snoc_b(b: Bool, +h: U32, +ys: +List<U32>, +x: U32,
    +zs: +List<U32>, +eq: Bool) ->
  {SP.cons_if(b, h, SP.snoc_if_new(ys, x, Bool.not(eq)))
   == SP.snoc_if_new(SP.cons_if(b, h, ys), x, Bool.not(eq)) : +List<U32>}:
  match b eq:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def SP.filter_fb_snoc_nil(b: Bool, +x: U32) ->
  {SP.cons_if(b, x, Nil{}) == SP.snoc_if_new(Nil{}, x, Bool.not(b)) : +List<U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def SP.filter_fb_snoc(+m: EV.EV.Tr, +c: U32, +g: U32, +r: U32,
    +xs: +List<U32>, +x: U32) ->
  {SP.filter_fb(m, c, g, r, SP.snoc_u32(xs, x))
   == SP.snoc_if_new(SP.filter_fb(m, c, g, r, xs), x,
        Bool.not(U32.is_eq(SP.fb_at(m, c, g, x), r))) : +List<U32>}:
  match xs:
    case Nil{}:
      SP.filter_fb_snoc_nil(U32.is_eq(SP.fb_at(m, c, g, x), r), x)
    case Con{+h, +t}:
      +ih = SP.filter_fb_snoc(m, c, g, r, t, x)
      +e1 = Equal.cong(+List<U32>, +List<U32>,
              z => SP.cons_if(U32.is_eq(SP.fb_at(m, c, g, h), r), h, z),
              SP.filter_fb(m, c, g, r, SP.snoc_u32(t, x)),
              SP.snoc_if_new(SP.filter_fb(m, c, g, r, t), x,
                Bool.not(U32.is_eq(SP.fb_at(m, c, g, x), r))), ih)
      Equal.trans(+List<U32>,
        SP.filter_fb(m, c, g, r, SP.snoc_u32(h <> t, x)),
        SP.cons_if(U32.is_eq(SP.fb_at(m, c, g, h), r), h,
          SP.snoc_if_new(SP.filter_fb(m, c, g, r, t), x,
            Bool.not(U32.is_eq(SP.fb_at(m, c, g, x), r)))),
        SP.snoc_if_new(SP.filter_fb(m, c, g, r, h <> t), x,
          Bool.not(U32.is_eq(SP.fb_at(m, c, g, x), r))),
        e1,
        SP.filter_fb_snoc_b(U32.is_eq(SP.fb_at(m, c, g, h), r), h,
          SP.filter_fb(m, c, g, r, t), x, Nil{}, U32.is_eq(SP.fb_at(m, c, g, x), r)))

def SP.len_cons_if(b: Bool, +x: U32, +xs: +List<U32>) ->
  {List.length(&2, U32, SP.cons_if(b, x, xs))
   == SP.inc_if(b, List.length(&2, U32, xs)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def SP.count_map_eq_len_filter(+m: EV.EV.Tr, +c: U32, +g: U32, +r: U32,
    +xs: +List<U32>) ->
  {SP.count_u32(r, SP.map_fb(m, c, g, xs))
   == List.length(&2, U32, SP.filter_fb(m, c, g, r, xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +b = U32.is_eq(SP.fb_at(m, c, g, x), r)
      +ih = SP.count_map_eq_len_filter(m, c, g, r, t)
      Equal.trans(Nat,
        SP.inc_if(b, SP.count_u32(r, SP.map_fb(m, c, g, t))),
        SP.inc_if(b, List.length(&2, U32, SP.filter_fb(m, c, g, r, t))),
        List.length(&2, U32, SP.cons_if(b, x, SP.filter_fb(m, c, g, r, t))),
        Equal.cong(Nat, Nat, z => SP.inc_if(b, z),
          SP.count_u32(r, SP.map_fb(m, c, g, t)),
          List.length(&2, U32, SP.filter_fb(m, c, g, r, t)), ih),
        Equal.sym(Nat,
          List.length(&2, U32, SP.cons_if(b, x, SP.filter_fb(m, c, g, r, t))),
          SP.inc_if(b, List.length(&2, U32, SP.filter_fb(m, c, g, r, t))),
          SP.len_cons_if(b, x, SP.filter_fb(m, c, g, r, t))))

def SP.inc_if_swap(b1: Bool, b2: Bool, +n: Nat) ->
  {SP.inc_if(b1, SP.inc_if(b2, n)) == SP.inc_if(b2, SP.inc_if(b1, n)) : Nat}:
  match b1 b2:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def SP.count_snoc(+r: U32, +xs: +List<U32>, +r0: U32) ->
  {SP.count_u32(r, SP.snoc_u32(xs, r0))
   == SP.inc_if(U32.is_eq(r0, r), SP.count_u32(r, xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +ih = SP.count_snoc(r, t, r0)
      Equal.trans(Nat,
        SP.inc_if(U32.is_eq(h, r), SP.count_u32(r, SP.snoc_u32(t, r0))),
        SP.inc_if(U32.is_eq(h, r), SP.inc_if(U32.is_eq(r0, r), SP.count_u32(r, t))),
        SP.inc_if(U32.is_eq(r0, r), SP.inc_if(U32.is_eq(h, r), SP.count_u32(r, t))),
        Equal.cong(Nat, Nat, z => SP.inc_if(U32.is_eq(h, r), z),
          SP.count_u32(r, SP.snoc_u32(t, r0)),
          SP.inc_if(U32.is_eq(r0, r), SP.count_u32(r, t)), ih),
        SP.inc_if_swap(U32.is_eq(h, r), U32.is_eq(r0, r), SP.count_u32(r, t)))

def SP.count_le_len_step(b: Bool, +a: Nat, +c: Nat,
    +h: {Nat.is_le(a, c) == True{} : Bool}) ->
  {Nat.is_le(SP.inc_if(b, a), 1n+c) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      NatProof.Nat.is_le_trans(a, c, 1n+c, h,
        NatProof.Nat.is_le_of_lt(c, 1n+c, NatProof.Nat.is_lt_succ_self(c)))

def SP.count_le_len(+r: U32, +xs: +List<U32>) ->
  {Nat.is_le(SP.count_u32(r, xs), List.length(&2, U32, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      SP.count_le_len_step(U32.is_eq(h, r), SP.count_u32(r, t),
        List.length(&2, U32, t), SP.count_le_len(r, t))

def SP.dedup_go_snoc(+xs: +List<U32>, +acc: +List<U32>, +r0: U32) ->
  {SP.dedup_go(SP.snoc_u32(xs, r0), acc)
   == SP.snoc_if_new(SP.dedup_go(xs, acc), r0, SP.mem_u32(r0, SP.dedup_go(xs, acc))) : +List<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      SP.dedup_go_snoc(t, SP.snoc_if_new(acc, h, SP.mem_u32(h, acc)), r0)

def SP.dedup_snoc(+xs: +List<U32>, +r0: U32) ->
  {SP.dedup_first(SP.snoc_u32(xs, r0))
   == SP.snoc_if_new(SP.dedup_first(xs), r0, SP.mem_u32(r0, SP.dedup_first(xs))) : +List<U32>}:
  SP.dedup_go_snoc(xs, Nil{}, r0)

def SP.or_assoc(a: Bool, b: Bool, c: Bool) ->
  {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def SP.or_false_r(a: Bool) -> {Bool.or(a, False{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def SP.mem_snoc(+r: U32, +xs: +List<U32>, +x: U32) ->
  {SP.mem_u32(r, SP.snoc_u32(xs, x)) == Bool.or(SP.mem_u32(r, xs), U32.is_eq(x, r)) : Bool}:
  match xs:
    case Nil{}:
      SP.or_false_r(U32.is_eq(x, r))
    case Con{+h, +t}:
      +ih = SP.mem_snoc(r, t, x)
      +e1 = Equal.cong(Bool, Bool, z => Bool.or(U32.is_eq(h, r), z),
              SP.mem_u32(r, SP.snoc_u32(t, x)),
              Bool.or(SP.mem_u32(r, t), U32.is_eq(x, r)), ih)
      Equal.trans(Bool,
        Bool.or(U32.is_eq(h, r), SP.mem_u32(r, SP.snoc_u32(t, x))),
        Bool.or(U32.is_eq(h, r), Bool.or(SP.mem_u32(r, t), U32.is_eq(x, r))),
        Bool.or(Bool.or(U32.is_eq(h, r), SP.mem_u32(r, t)), U32.is_eq(x, r)),
        e1,
        SP.or_assoc(U32.is_eq(h, r), SP.mem_u32(r, t), U32.is_eq(x, r)))

def SP.u32_eq_comm(+a: U32, +b: U32) -> {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}:
  Equal.trans(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), U32.is_eq(b, a),
    FU.FU.u32_is_eq_nat(a, b),
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)),
      Nat.is_eq(U32.to_nat(b), U32.to_nat(a)), U32.is_eq(b, a),
      SP.nat_is_eq_comm(U32.to_nat(a), U32.to_nat(b)),
      Equal.sym(Bool, U32.is_eq(b, a), Nat.is_eq(U32.to_nat(b), U32.to_nat(a)),
        FU.FU.u32_is_eq_nat(b, a))))

def SP.mem_snoc_if_new_go(+r: U32, +acc: +List<U32>, +h: U32, seen: Bool,
    +eseen: {seen == SP.mem_u32(h, acc) : Bool},
    eq: Bool, +eeq: {eq == U32.is_eq(h, r) : Bool}) ->
  {SP.mem_u32(r, SP.snoc_if_new(acc, h, seen))
   == Bool.or(SP.mem_u32(r, acc), U32.is_eq(h, r)) : Bool}:
  match seen eq:
    case True{} True{}:
      +eh : {h == r : U32} =
        Arr.Arr.u32_is_eq_true(h, r, Equal.sym(Bool, True{}, U32.is_eq(h, r), eeq))
      +hm : {SP.mem_u32(r, acc) == True{} : Bool} =
        Equal.trans(Bool, SP.mem_u32(r, acc), SP.mem_u32(h, acc), True{},
          Equal.cong(U32, Bool, z => SP.mem_u32(z, acc), r, h, Equal.sym(U32, h, r, eh)),
          Equal.sym(Bool, True{}, SP.mem_u32(h, acc), eseen))
      Equal.trans(Bool, SP.mem_u32(r, acc), True{}, Bool.or(SP.mem_u32(r, acc), U32.is_eq(h, r)),
        hm,
        Equal.sym(Bool, Bool.or(SP.mem_u32(r, acc), U32.is_eq(h, r)), True{},
          Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_eq(h, r)),
            SP.mem_u32(r, acc), True{}, hm)))
    case True{} False{}:
      Equal.trans(Bool, SP.mem_u32(r, acc), Bool.or(SP.mem_u32(r, acc), False{}),
        Bool.or(SP.mem_u32(r, acc), U32.is_eq(h, r)),
        Equal.sym(Bool, Bool.or(SP.mem_u32(r, acc), False{}), SP.mem_u32(r, acc),
          SP.or_false_r(SP.mem_u32(r, acc))),
        Equal.cong(Bool, Bool, z => Bool.or(SP.mem_u32(r, acc), z),
          False{}, U32.is_eq(h, r), eeq))
    case False{} _:
      SP.mem_snoc(r, acc, h)

def SP.mem_dedup_go(+r: U32, +xs: +List<U32>, +acc: +List<U32>) ->
  {SP.mem_u32(r, SP.dedup_go(xs, acc)) == Bool.or(SP.mem_u32(r, acc), SP.mem_u32(r, xs)) : Bool}:
  match xs:
    case Nil{}:
      Equal.sym(Bool, Bool.or(SP.mem_u32(r, acc), False{}), SP.mem_u32(r, acc),
        SP.or_false_r(SP.mem_u32(r, acc)))
    case Con{+h, +t}:
      +acc1 = SP.snoc_if_new(acc, h, SP.mem_u32(h, acc))
      +ih = SP.mem_dedup_go(r, t, acc1)
      +em = SP.mem_snoc_if_new_go(r, acc, h, SP.mem_u32(h, acc), {==}, U32.is_eq(h, r), {==})
      Equal.trans(Bool,
        SP.mem_u32(r, SP.dedup_go(t, acc1)),
        Bool.or(Bool.or(SP.mem_u32(r, acc), U32.is_eq(h, r)), SP.mem_u32(r, t)),
        Bool.or(SP.mem_u32(r, acc), Bool.or(U32.is_eq(h, r), SP.mem_u32(r, t))),
        Equal.trans(Bool,
          SP.mem_u32(r, SP.dedup_go(t, acc1)),
          Bool.or(SP.mem_u32(r, acc1), SP.mem_u32(r, t)),
          Bool.or(Bool.or(SP.mem_u32(r, acc), U32.is_eq(h, r)), SP.mem_u32(r, t)),
          ih,
          Equal.cong(Bool, Bool, z => Bool.or(z, SP.mem_u32(r, t)),
            SP.mem_u32(r, acc1), Bool.or(SP.mem_u32(r, acc), U32.is_eq(h, r)), em)),
        Equal.sym(Bool,
          Bool.or(SP.mem_u32(r, acc), Bool.or(U32.is_eq(h, r), SP.mem_u32(r, t))),
          Bool.or(Bool.or(SP.mem_u32(r, acc), U32.is_eq(h, r)), SP.mem_u32(r, t)),
          SP.or_assoc(SP.mem_u32(r, acc), U32.is_eq(h, r), SP.mem_u32(r, t))))

def SP.mem_dedup(+r: U32, +xs: +List<U32>) ->
  {SP.mem_u32(r, SP.dedup_first(xs)) == SP.mem_u32(r, xs) : Bool}:
  SP.mem_dedup_go(r, xs, Nil{})

# `Nat.is_eq(count_u32(r, xs), 0n) == Bool.not(mem_u32(r, xs))`.
def SP.count_zero_step(b: Bool, +n: Nat, +m: Bool,
    +ih: {Nat.is_eq(n, 0n) == Bool.not(m) : Bool}) ->
  {Nat.is_eq(SP.inc_if(b, n), 0n) == Bool.not(Bool.or(b, m)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      ih

def SP.count_zero_iff(+r: U32, +xs: +List<U32>) ->
  {Nat.is_eq(SP.count_u32(r, xs), 0n) == Bool.not(SP.mem_u32(r, xs)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      SP.count_zero_step(U32.is_eq(h, r), SP.count_u32(r, t), SP.mem_u32(r, t),
        SP.count_zero_iff(r, t))

def SP.or_false_l(a: Bool, b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) ->
  {a == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Logic.Proof.true_ne_false(h))
    case False{}:
      {==}

def SP.or_false_rr(a: Bool, b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) ->
  {b == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({b == False{} : Bool}, Logic.Proof.true_ne_false(h))
    case False{}:
      h

# `list_nodup` preservation under `snoc_if_new`, and `SP.dedup_nodup`.
def SP.nodup_snoc(+xs: +List<U32>, +x: U32,
    +hnd: {SP.list_nodup(xs) == True{} : Bool},
    +hnm: {SP.mem_u32(x, xs) == False{} : Bool}) ->
  {SP.list_nodup(SP.snoc_u32(xs, x)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +h1 = Logic.Proof.and_true_l(Bool.not(SP.mem_u32(h, t)), SP.list_nodup(t), hnd)
      +h2 = Logic.Proof.and_true_r(Bool.not(SP.mem_u32(h, t)), SP.list_nodup(t), hnd)
      +hhx : {U32.is_eq(h, x) == False{} : Bool} =
        SP.or_false_l(U32.is_eq(h, x), SP.mem_u32(x, t), hnm)
      +hxt : {SP.mem_u32(x, t) == False{} : Bool} =
        SP.or_false_rr(U32.is_eq(h, x), SP.mem_u32(x, t), hnm)
      +hht : {SP.mem_u32(h, t) == False{} : Bool} = SP.not_true_false(SP.mem_u32(h, t), h1)
      +hxh : {U32.is_eq(x, h) == False{} : Bool} = SP.u32_is_eq_sym(h, x, hhx)
      +em : {SP.mem_u32(h, SP.snoc_u32(t, x)) == False{} : Bool} =
        Equal.trans(Bool, SP.mem_u32(h, SP.snoc_u32(t, x)),
          Bool.or(SP.mem_u32(h, t), U32.is_eq(x, h)), False{},
          SP.mem_snoc(h, t, x),
          Equal.trans(Bool, Bool.or(SP.mem_u32(h, t), U32.is_eq(x, h)),
            Bool.or(False{}, U32.is_eq(x, h)), False{},
            Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_eq(x, h)),
              SP.mem_u32(h, t), False{}, hht), hxh))
      Logic.Proof.and_intro(
        Bool.not(SP.mem_u32(h, SP.snoc_u32(t, x))),
        SP.list_nodup(SP.snoc_u32(t, x)),
        SP.not_of_false(SP.mem_u32(h, SP.snoc_u32(t, x)), em),
        SP.nodup_snoc(t, x, h2, hxt))

def SP.nodup_snoc_if_new(+acc: +List<U32>, +x: U32, seen: Bool,
    +eseen: {seen == SP.mem_u32(x, acc) : Bool},
    +hnd: {SP.list_nodup(acc) == True{} : Bool}) ->
  {SP.list_nodup(SP.snoc_if_new(acc, x, seen)) == True{} : Bool}:
  match seen:
    case True{}:
      hnd
    case False{}:
      SP.nodup_snoc(acc, x, hnd, Equal.sym(Bool, False{}, SP.mem_u32(x, acc), eseen))

def SP.dedup_go_nodup(+xs: +List<U32>, +acc: +List<U32>,
    +hnd: {SP.list_nodup(acc) == True{} : Bool}) ->
  {SP.list_nodup(SP.dedup_go(xs, acc)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hnd
    case Con{+h, +t}:
      SP.dedup_go_nodup(t, SP.snoc_if_new(acc, h, SP.mem_u32(h, acc)),
        SP.nodup_snoc_if_new(acc, h, SP.mem_u32(h, acc), {==}, hnd))

def SP.dedup_nodup(+xs: +List<U32>) ->
  {SP.list_nodup(SP.dedup_first(xs)) == True{} : Bool}:
  SP.dedup_go_nodup(xs, Nil{}, {==})

# `list_all_lt` preservation under `dedup_first`.
def SP.all_lt_snoc(+u: U32, +xs: +List<U32>, +x: U32,
    +hxs: {SP.list_all_lt(u, xs) == True{} : Bool},
    +hx: {U32.is_lt(x, u) == True{} : Bool}) ->
  {SP.list_all_lt(u, SP.snoc_u32(xs, x)) == True{} : Bool}:
  match xs:
    case Nil{}:
      Logic.Proof.and_intro(U32.is_lt(x, u), True{}, hx, {==})
    case Con{+h, +t}:
      +h1 = Logic.Proof.and_true_l(U32.is_lt(h, u), SP.list_all_lt(u, t), hxs)
      +h2 = Logic.Proof.and_true_r(U32.is_lt(h, u), SP.list_all_lt(u, t), hxs)
      Logic.Proof.and_intro(U32.is_lt(h, u), SP.list_all_lt(u, SP.snoc_u32(t, x)),
        h1, SP.all_lt_snoc(u, t, x, h2, hx))

def SP.all_lt_snoc_if_new(+u: U32, +acc: +List<U32>, +x: U32, seen: Bool,
    +hacc: {SP.list_all_lt(u, acc) == True{} : Bool},
    +hx: {U32.is_lt(x, u) == True{} : Bool}) ->
  {SP.list_all_lt(u, SP.snoc_if_new(acc, x, seen)) == True{} : Bool}:
  match seen:
    case True{}:
      hacc
    case False{}:
      SP.all_lt_snoc(u, acc, x, hacc, hx)

def SP.dedup_go_all_lt(+u: U32, +xs: +List<U32>, +acc: +List<U32>,
    +hacc: {SP.list_all_lt(u, acc) == True{} : Bool},
    +hxs: {SP.list_all_lt(u, xs) == True{} : Bool}) ->
  {SP.list_all_lt(u, SP.dedup_go(xs, acc)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hacc
    case Con{+h, +t}:
      +h1 = Logic.Proof.and_true_l(U32.is_lt(h, u), SP.list_all_lt(u, t), hxs)
      +h2 = Logic.Proof.and_true_r(U32.is_lt(h, u), SP.list_all_lt(u, t), hxs)
      SP.dedup_go_all_lt(u, t, SP.snoc_if_new(acc, h, SP.mem_u32(h, acc)),
        SP.all_lt_snoc_if_new(u, acc, h, SP.mem_u32(h, acc), hacc, h1), h2)

def SP.dedup_all_lt(+u: U32, +xs: +List<U32>,
    +hxs: {SP.list_all_lt(u, xs) == True{} : Bool}) ->
  {SP.list_all_lt(u, SP.dedup_first(xs)) == True{} : Bool}:
  SP.dedup_go_all_lt(u, xs, Nil{}, {==}, hxs)

# Pigeonhole bound: a duplicate-free list with all elements `< k` (in Nat)
# has length `<= k`. Used for `length(dedup_first(R)) <= 243`.
def SP.list_all_lt_nat(+k: Nat, +xs: +List<U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(Nat.is_lt(U32.to_nat(h), k), SP.list_all_lt_nat(k, t))

def SP.all_lt_to_nat(+u: U32, +xs: +List<U32>,
    +h: {SP.list_all_lt(u, xs) == True{} : Bool}) ->
  {SP.list_all_lt_nat(U32.to_nat(u), xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h1 = Logic.Proof.and_true_l(U32.is_lt(x, u), SP.list_all_lt(u, t), h)
      +h2 = Logic.Proof.and_true_r(U32.is_lt(x, u), SP.list_all_lt(u, t), h)
      Logic.Proof.and_intro(
        Nat.is_lt(U32.to_nat(x), U32.to_nat(u)),
        SP.list_all_lt_nat(U32.to_nat(u), t),
        SP.nat_lt_of_u32(x, u, h1), SP.all_lt_to_nat(u, t, h2))

def SP.rm_nat(+k: Nat, +xs: +List<U32>) -> +List<U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, +t}:
      SP.cons_if(Bool.not(Nat.is_eq(U32.to_nat(h), k)), h, SP.rm_nat(k, t))

def SP.mem_rm_nat_step(eq: Bool, +h: U32, +k: Nat, +r: U32, +t: +List<U32>,
    +ih: {SP.mem_u32(r, SP.rm_nat(k, t)) == False{} : Bool},
    +hnm: {SP.mem_u32(r, h <> t) == False{} : Bool}) ->
  {SP.mem_u32(r, SP.cons_if(Bool.not(eq), h, SP.rm_nat(k, t))) == False{} : Bool}:
  match eq:
    case True{}:
      ih
    case False{}:
      +hhr = SP.or_false_l(U32.is_eq(h, r), SP.mem_u32(r, t), hnm)
      Equal.trans(Bool, Bool.or(U32.is_eq(h, r), SP.mem_u32(r, SP.rm_nat(k, t))),
        Bool.or(False{}, SP.mem_u32(r, SP.rm_nat(k, t))), False{},
        Equal.cong(Bool, Bool, z => Bool.or(z, SP.mem_u32(r, SP.rm_nat(k, t))),
          U32.is_eq(h, r), False{}, hhr), ih)

def SP.mem_rm_nat_false(+k: Nat, +r: U32, +xs: +List<U32>,
    +hnm: {SP.mem_u32(r, xs) == False{} : Bool}) ->
  {SP.mem_u32(r, SP.rm_nat(k, xs)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +ht = SP.or_false_rr(U32.is_eq(h, r), SP.mem_u32(r, t), hnm)
      SP.mem_rm_nat_step(Nat.is_eq(U32.to_nat(h), k), h, k, r, t,
        SP.mem_rm_nat_false(k, r, t, ht), hnm)

def SP.nodup_rm_nat_step(eq: Bool, +h: U32, +k: Nat, +t: +List<U32>,
    +h1: {SP.mem_u32(h, t) == False{} : Bool},
    +ih: {SP.list_nodup(SP.rm_nat(k, t)) == True{} : Bool}) ->
  {SP.list_nodup(SP.cons_if(Bool.not(eq), h, SP.rm_nat(k, t))) == True{} : Bool}:
  match eq:
    case True{}:
      ih
    case False{}:
      Logic.Proof.and_intro(
        Bool.not(SP.mem_u32(h, SP.rm_nat(k, t))),
        SP.list_nodup(SP.rm_nat(k, t)),
        SP.not_of_false(SP.mem_u32(h, SP.rm_nat(k, t)),
          SP.mem_rm_nat_false(k, h, t, h1)), ih)

def SP.nodup_rm_nat(+k: Nat, +xs: +List<U32>,
    +hnd: {SP.list_nodup(xs) == True{} : Bool}) ->
  {SP.list_nodup(SP.rm_nat(k, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +h1 = Logic.Proof.and_true_l(Bool.not(SP.mem_u32(h, t)), SP.list_nodup(t), hnd)
      +h2 = Logic.Proof.and_true_r(Bool.not(SP.mem_u32(h, t)), SP.list_nodup(t), hnd)
      SP.nodup_rm_nat_step(Nat.is_eq(U32.to_nat(h), k), h, k, t,
        SP.not_true_false(SP.mem_u32(h, t), h1), SP.nodup_rm_nat(k, t, h2))

def SP.all_lt_rm_nat_step(+h: U32, +kp: Nat, +t: +List<U32>,
    eq: Bool, +eeq: {eq == Nat.is_eq(U32.to_nat(h), kp) : Bool},
    +hh: {Nat.is_lt(U32.to_nat(h), 1n+kp) == True{} : Bool},
    +ih: {SP.list_all_lt_nat(kp, SP.rm_nat(kp, t)) == True{} : Bool}) ->
  {SP.list_all_lt_nat(kp, SP.cons_if(Bool.not(eq), h, SP.rm_nat(kp, t))) == True{} : Bool}:
  match eq:
    case True{}:
      ih
    case False{}:
      +hlt : {Nat.is_lt(U32.to_nat(h), kp) == True{} : Bool} =
        SP.nat_lt_of_le_ne(U32.to_nat(h), kp,
          NatProof.Nat.is_le_of_lt_succ(U32.to_nat(h), kp, hh),
          Equal.sym(Bool, False{}, Nat.is_eq(U32.to_nat(h), kp), eeq))
      Logic.Proof.and_intro(Nat.is_lt(U32.to_nat(h), kp),
        SP.list_all_lt_nat(kp, SP.rm_nat(kp, t)), hlt, ih)

def SP.all_lt_rm_nat(+kp: Nat, +xs: +List<U32>,
    +hlt: {SP.list_all_lt_nat(1n+kp, xs) == True{} : Bool}) ->
  {SP.list_all_lt_nat(kp, SP.rm_nat(kp, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +h1 = Logic.Proof.and_true_l(Nat.is_lt(U32.to_nat(h), 1n+kp), SP.list_all_lt_nat(1n+kp, t), hlt)
      +h2 = Logic.Proof.and_true_r(Nat.is_lt(U32.to_nat(h), 1n+kp), SP.list_all_lt_nat(1n+kp, t), hlt)
      SP.all_lt_rm_nat_step(h, kp, t, Nat.is_eq(U32.to_nat(h), kp), {==}, h1,
        SP.all_lt_rm_nat(kp, t, h2))

def SP.rm_nat_absent_step(+h: U32, +r: U32, +k: Nat, +t: +List<U32>,
    eq: Bool, +eeq: {eq == Nat.is_eq(U32.to_nat(h), k) : Bool},
    +er: {U32.to_nat(r) == k : Nat},
    +hnm: {SP.mem_u32(r, h <> t) == False{} : Bool},
    +ih: {SP.rm_nat(k, t) == t : +List<U32>}) ->
  {SP.cons_if(Bool.not(eq), h, SP.rm_nat(k, t)) == h <> t : +List<U32>}:
  match eq:
    case True{}:
      +eh : {U32.to_nat(h) == U32.to_nat(r) : Nat} =
        Equal.trans(Nat, U32.to_nat(h), k, U32.to_nat(r),
          NatProof.NatPrf.is_eq_true(U32.to_nat(h), k, Equal.sym(Bool, True{}, Nat.is_eq(U32.to_nat(h), k), eeq)),
          Equal.sym(Nat, U32.to_nat(r), k, er))
      +eu : {h == r : U32} = SP.u32_eq_of_to_nat_eq(h, r, eh)
      +hf : {U32.is_eq(h, r) == False{} : Bool} =
        SP.or_false_l(U32.is_eq(h, r), SP.mem_u32(r, t), hnm)
      +ht : {U32.is_eq(h, r) == True{} : Bool} =
        Equal.trans(Bool, U32.is_eq(h, r), U32.is_eq(r, r), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, r), h, r, eu), Arr.Arr.u32_is_eq_refl(r))
      Empty.absurd({SP.cons_if(Bool.not(True{}), h, SP.rm_nat(k, t)) == h <> t : +List<U32>},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, U32.is_eq(h, r), True{},
          Equal.sym(Bool, U32.is_eq(h, r), False{}, hf), ht)))
    case False{}:
      Equal.cong(+List<U32>, +List<U32>, z => h <> z, SP.rm_nat(k, t), t, ih)

def SP.rm_nat_absent(+k: Nat, +r: U32, +xs: +List<U32>,
    +er: {U32.to_nat(r) == k : Nat},
    +hnm: {SP.mem_u32(r, xs) == False{} : Bool}) ->
  {SP.rm_nat(k, xs) == xs : +List<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +ht = SP.or_false_rr(U32.is_eq(h, r), SP.mem_u32(r, t), hnm)
      SP.rm_nat_absent_step(h, r, k, t, Nat.is_eq(U32.to_nat(h), k), {==}, er, hnm,
        SP.rm_nat_absent(k, r, t, er, ht))

def SP.len_le_rm_nat_step(+h: U32, +k: Nat, +t: +List<U32>,
    eq: Bool, +eeq: {eq == Nat.is_eq(U32.to_nat(h), k) : Bool},
    +h1: {SP.mem_u32(h, t) == False{} : Bool},
    +ih: {Nat.is_le(List.length(&2, U32, t), 1n+List.length(&2, U32, SP.rm_nat(k, t))) == True{} : Bool}) ->
  {Nat.is_le(1n+List.length(&2, U32, t),
             1n+List.length(&2, U32, SP.cons_if(Bool.not(eq), h, SP.rm_nat(k, t)))) == True{} : Bool}:
  match eq:
    case True{}:
      +eh : {U32.to_nat(h) == k : Nat} =
        NatProof.NatPrf.is_eq_true(U32.to_nat(h), k, Equal.sym(Bool, True{}, Nat.is_eq(U32.to_nat(h), k), eeq))
      +erm : {SP.rm_nat(k, t) == t : +List<U32>} = SP.rm_nat_absent(k, h, t, eh, h1)
      NatProof.Nat.is_le_eq_r(List.length(&2, U32, t), List.length(&2, U32, t),
        List.length(&2, U32, SP.rm_nat(k, t)),
        Equal.cong(+List<U32>, Nat, z => List.length(&2, U32, z), t, SP.rm_nat(k, t),
          Equal.sym(+List<U32>, SP.rm_nat(k, t), t, erm)),
        NatProof.Nat.is_le_refl(List.length(&2, U32, t)))
    case False{}:
      ih

def SP.len_le_succ_rm_nat(+k: Nat, +xs: +List<U32>,
    +hnd: {SP.list_nodup(xs) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, U32, xs), 1n+List.length(&2, U32, SP.rm_nat(k, xs))) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +h1 = Logic.Proof.and_true_l(Bool.not(SP.mem_u32(h, t)), SP.list_nodup(t), hnd)
      +h2 = Logic.Proof.and_true_r(Bool.not(SP.mem_u32(h, t)), SP.list_nodup(t), hnd)
      SP.len_le_rm_nat_step(h, k, t, Nat.is_eq(U32.to_nat(h), k), {==},
        SP.not_true_false(SP.mem_u32(h, t), h1), SP.len_le_succ_rm_nat(k, t, h2))

def SP.nodup_len_le_k(+k: Nat, +xs: +List<U32>,
    +hnd: {SP.list_nodup(xs) == True{} : Bool},
    +hlt: {SP.list_all_lt_nat(k, xs) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, U32, xs), k) == True{} : Bool}:
  match k:
    case 0n:
      match xs:
        case Nil{}:
          {==}
        case Con{+h, +t}:
          +h1 = Logic.Proof.and_true_l(Nat.is_lt(U32.to_nat(h), 0n), SP.list_all_lt_nat(0n, t), hlt)
          Empty.absurd({Nat.is_le(1n+List.length(&2, U32, t), 0n) == True{} : Bool},
            NatProof.Nat.not_lt_zero(U32.to_nat(h), h1))
    case 1n++kp:
      +h1 = SP.len_le_succ_rm_nat(kp, xs, hnd)
      +h2 = SP.nodup_len_le_k(kp, SP.rm_nat(kp, xs),
              SP.nodup_rm_nat(kp, xs, hnd), SP.all_lt_rm_nat(kp, xs, hlt))
      NatProof.Nat.is_le_trans(List.length(&2, U32, xs),
        1n+List.length(&2, U32, SP.rm_nat(kp, xs)), 1n+kp, h1, h2)

def SP.dedup_len_le_243(+xs: +List<U32>,
    +h: {SP.list_all_lt(243, xs) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, U32, SP.dedup_first(xs)), U32.to_nat(243)) == True{} : Bool}:
  SP.nodup_len_le_k(U32.to_nat(243), SP.dedup_first(xs),
    SP.dedup_nodup(xs), SP.all_lt_to_nat(243, SP.dedup_first(xs), SP.dedup_all_lt(243, xs, h)))

# Sum of counts over `dedup_first(xs)` equals `List.length(xs)`.
def SP.sum_counts(+xs: +List<U32>, +ds: +List<U32>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{+r, +t}:
      Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))

def SP.sum_counts_snoc_ds(+xs: +List<U32>, +ds: +List<U32>, +r0: U32) ->
  {SP.sum_counts(xs, SP.snoc_u32(ds, r0))
   == Nat.add(SP.sum_counts(xs, ds), SP.count_u32(r0, xs)) : Nat}:
  match ds:
    case Nil{}:
      NatProof.NatPrf.add_zero(SP.count_u32(r0, xs))
    case Con{+r, +t}:
      +ih = SP.sum_counts_snoc_ds(xs, t, r0)
      Equal.trans(Nat,
        Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, SP.snoc_u32(t, r0))),
        Nat.add(SP.count_u32(r, xs), Nat.add(SP.sum_counts(xs, t), SP.count_u32(r0, xs))),
        Nat.add(Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t)), SP.count_u32(r0, xs)),
        Equal.cong(Nat, Nat, z => Nat.add(SP.count_u32(r, xs), z),
          SP.sum_counts(xs, SP.snoc_u32(t, r0)),
          Nat.add(SP.sum_counts(xs, t), SP.count_u32(r0, xs)), ih),
        Equal.sym(Nat,
          Nat.add(Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t)), SP.count_u32(r0, xs)),
          Nat.add(SP.count_u32(r, xs), Nat.add(SP.sum_counts(xs, t), SP.count_u32(r0, xs))),
          NatProof.NatPrf.add_assoc(SP.count_u32(r, xs), SP.sum_counts(xs, t), SP.count_u32(r0, xs))))

def SP.add_inc_if_r(b: Bool, +a: Nat, +c: Nat) ->
  {Nat.add(a, SP.inc_if(b, c)) == SP.inc_if(b, Nat.add(a, c)) : Nat}:
  match b:
    case True{}:
      NatProof.NatPrf.add_succ(a, c)
    case False{}:
      {==}

def SP.sum_counts_snoc_xs_b(+r: U32, +r0: U32, +xs: +List<U32>, +t: +List<U32>,
    eq: Bool, +eeq: {eq == U32.is_eq(r0, r) : Bool},
    +h1: {SP.mem_u32(r, t) == False{} : Bool},
    +ih: {SP.sum_counts(SP.snoc_u32(xs, r0), t)
          == SP.inc_if(SP.mem_u32(r0, t), SP.sum_counts(xs, t)) : Nat}) ->
  {Nat.add(SP.inc_if(eq, SP.count_u32(r, xs)), SP.sum_counts(SP.snoc_u32(xs, r0), t))
   == SP.inc_if(Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)),
        Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))) : Nat}:
  match eq:
    case True{}:
      +er : {r0 == r : U32} =
        Arr.Arr.u32_is_eq_true(r0, r, Equal.sym(Bool, True{}, U32.is_eq(r0, r), eeq))
      +hnm : {SP.mem_u32(r0, t) == False{} : Bool} =
        Equal.trans(Bool, SP.mem_u32(r0, t), SP.mem_u32(r, t), False{},
          Equal.cong(U32, Bool, z => SP.mem_u32(z, t), r0, r, er), h1)
      +err : {U32.is_eq(r, r0) == True{} : Bool} =
        Equal.trans(Bool, U32.is_eq(r, r0), U32.is_eq(r0, r), True{},
          SP.u32_eq_comm(r, r0), Equal.sym(Bool, True{}, U32.is_eq(r0, r), eeq))
      +e_t : {SP.sum_counts(SP.snoc_u32(xs, r0), t) == SP.sum_counts(xs, t) : Nat} =
        Equal.trans(Nat, SP.sum_counts(SP.snoc_u32(xs, r0), t),
          SP.inc_if(SP.mem_u32(r0, t), SP.sum_counts(xs, t)), SP.sum_counts(xs, t),
          ih, Equal.cong(Bool, Nat, z => SP.inc_if(z, SP.sum_counts(xs, t)),
                SP.mem_u32(r0, t), False{}, hnm))
      +e_or : {Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)) == True{} : Bool} =
        Equal.cong(Bool, Bool, z => Bool.or(z, SP.mem_u32(r0, t)), U32.is_eq(r, r0), True{}, err)
      Equal.trans(Nat,
        1n+Nat.add(SP.count_u32(r, xs), SP.sum_counts(SP.snoc_u32(xs, r0), t)),
        1n+Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t)),
        SP.inc_if(Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)),
          Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))),
        Equal.cong(Nat, Nat, z => 1n+Nat.add(SP.count_u32(r, xs), z),
          SP.sum_counts(SP.snoc_u32(xs, r0), t), SP.sum_counts(xs, t), e_t),
        Equal.cong(Bool, Nat,
          z => SP.inc_if(z, Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))),
          True{}, Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)),
          Equal.sym(Bool, Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)), True{}, e_or)))
    case False{}:
      +err : {U32.is_eq(r, r0) == False{} : Bool} =
        Equal.trans(Bool, U32.is_eq(r, r0), U32.is_eq(r0, r), False{},
          SP.u32_eq_comm(r, r0), Equal.sym(Bool, False{}, U32.is_eq(r0, r), eeq))
      +e_or : {Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)) == SP.mem_u32(r0, t) : Bool} =
        Equal.cong(Bool, Bool, z => Bool.or(z, SP.mem_u32(r0, t)), U32.is_eq(r, r0), False{}, err)
      Equal.trans(Nat,
        Nat.add(SP.count_u32(r, xs), SP.sum_counts(SP.snoc_u32(xs, r0), t)),
        Nat.add(SP.count_u32(r, xs), SP.inc_if(SP.mem_u32(r0, t), SP.sum_counts(xs, t))),
        SP.inc_if(Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)),
          Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))),
        Equal.cong(Nat, Nat, z => Nat.add(SP.count_u32(r, xs), z),
          SP.sum_counts(SP.snoc_u32(xs, r0), t),
          SP.inc_if(SP.mem_u32(r0, t), SP.sum_counts(xs, t)), ih),
        Equal.trans(Nat,
          Nat.add(SP.count_u32(r, xs), SP.inc_if(SP.mem_u32(r0, t), SP.sum_counts(xs, t))),
          SP.inc_if(SP.mem_u32(r0, t), Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))),
          SP.inc_if(Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)),
            Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))),
          SP.add_inc_if_r(SP.mem_u32(r0, t), SP.count_u32(r, xs), SP.sum_counts(xs, t)),
          Equal.cong(Bool, Nat,
            z => SP.inc_if(z, Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))),
            SP.mem_u32(r0, t), Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)),
            Equal.sym(Bool, Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)), SP.mem_u32(r0, t), e_or))))

def SP.sum_counts_snoc_xs(+xs: +List<U32>, +r0: U32, +ds: +List<U32>,
    +hnd: {SP.list_nodup(ds) == True{} : Bool}) ->
  {SP.sum_counts(SP.snoc_u32(xs, r0), ds)
   == SP.inc_if(SP.mem_u32(r0, ds), SP.sum_counts(xs, ds)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+r, +t}:
      +h1 = SP.not_true_false(SP.mem_u32(r, t),
              Logic.Proof.and_true_l(Bool.not(SP.mem_u32(r, t)), SP.list_nodup(t), hnd))
      +h2 = Logic.Proof.and_true_r(Bool.not(SP.mem_u32(r, t)), SP.list_nodup(t), hnd)
      +ih = SP.sum_counts_snoc_xs(xs, r0, t, h2)
      +ec = SP.count_snoc(r, xs, r0)
      Equal.trans(Nat,
        Nat.add(SP.count_u32(r, SP.snoc_u32(xs, r0)), SP.sum_counts(SP.snoc_u32(xs, r0), t)),
        Nat.add(SP.inc_if(U32.is_eq(r0, r), SP.count_u32(r, xs)), SP.sum_counts(SP.snoc_u32(xs, r0), t)),
        SP.inc_if(Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)),
          Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))),
        Equal.cong(Nat, Nat, z => Nat.add(z, SP.sum_counts(SP.snoc_u32(xs, r0), t)),
          SP.count_u32(r, SP.snoc_u32(xs, r0)),
          SP.inc_if(U32.is_eq(r0, r), SP.count_u32(r, xs)), ec),
        SP.sum_counts_snoc_xs_b(r, r0, xs, t, U32.is_eq(r0, r), {==}, h1, ih))

def SP.sum_counts_cons_xs_b(+r: U32, +r0: U32, +xs: +List<U32>, +t: +List<U32>,
    eq: Bool, +eeq: {eq == U32.is_eq(r0, r) : Bool},
    +h1: {SP.mem_u32(r, t) == False{} : Bool},
    +ih: {SP.sum_counts(r0 <> xs, t) == SP.inc_if(SP.mem_u32(r0, t), SP.sum_counts(xs, t)) : Nat}) ->
  {Nat.add(SP.inc_if(eq, SP.count_u32(r, xs)), SP.sum_counts(r0 <> xs, t))
   == SP.inc_if(Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)),
        Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))) : Nat}:
  match eq:
    case True{}:
      +er : {r0 == r : U32} =
        Arr.Arr.u32_is_eq_true(r0, r, Equal.sym(Bool, True{}, U32.is_eq(r0, r), eeq))
      +hnm : {SP.mem_u32(r0, t) == False{} : Bool} =
        Equal.trans(Bool, SP.mem_u32(r0, t), SP.mem_u32(r, t), False{},
          Equal.cong(U32, Bool, z => SP.mem_u32(z, t), r0, r, er), h1)
      +err : {U32.is_eq(r, r0) == True{} : Bool} =
        Equal.trans(Bool, U32.is_eq(r, r0), U32.is_eq(r0, r), True{},
          SP.u32_eq_comm(r, r0), Equal.sym(Bool, True{}, U32.is_eq(r0, r), eeq))
      +e_t : {SP.sum_counts(r0 <> xs, t) == SP.sum_counts(xs, t) : Nat} =
        Equal.trans(Nat, SP.sum_counts(r0 <> xs, t),
          SP.inc_if(SP.mem_u32(r0, t), SP.sum_counts(xs, t)), SP.sum_counts(xs, t),
          ih, Equal.cong(Bool, Nat, z => SP.inc_if(z, SP.sum_counts(xs, t)),
                SP.mem_u32(r0, t), False{}, hnm))
      +e_or : {Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)) == True{} : Bool} =
        Equal.cong(Bool, Bool, z => Bool.or(z, SP.mem_u32(r0, t)), U32.is_eq(r, r0), True{}, err)
      Equal.trans(Nat,
        1n+Nat.add(SP.count_u32(r, xs), SP.sum_counts(r0 <> xs, t)),
        1n+Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t)),
        SP.inc_if(Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)),
          Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))),
        Equal.cong(Nat, Nat, z => 1n+Nat.add(SP.count_u32(r, xs), z),
          SP.sum_counts(r0 <> xs, t), SP.sum_counts(xs, t), e_t),
        Equal.cong(Bool, Nat,
          z => SP.inc_if(z, Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))),
          True{}, Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)),
          Equal.sym(Bool, Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)), True{}, e_or)))
    case False{}:
      +err : {U32.is_eq(r, r0) == False{} : Bool} =
        Equal.trans(Bool, U32.is_eq(r, r0), U32.is_eq(r0, r), False{},
          SP.u32_eq_comm(r, r0), Equal.sym(Bool, False{}, U32.is_eq(r0, r), eeq))
      +e_or : {Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)) == SP.mem_u32(r0, t) : Bool} =
        Equal.cong(Bool, Bool, z => Bool.or(z, SP.mem_u32(r0, t)), U32.is_eq(r, r0), False{}, err)
      Equal.trans(Nat,
        Nat.add(SP.count_u32(r, xs), SP.sum_counts(r0 <> xs, t)),
        Nat.add(SP.count_u32(r, xs), SP.inc_if(SP.mem_u32(r0, t), SP.sum_counts(xs, t))),
        SP.inc_if(Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)),
          Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))),
        Equal.cong(Nat, Nat, z => Nat.add(SP.count_u32(r, xs), z),
          SP.sum_counts(r0 <> xs, t),
          SP.inc_if(SP.mem_u32(r0, t), SP.sum_counts(xs, t)), ih),
        Equal.trans(Nat,
          Nat.add(SP.count_u32(r, xs), SP.inc_if(SP.mem_u32(r0, t), SP.sum_counts(xs, t))),
          SP.inc_if(SP.mem_u32(r0, t), Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))),
          SP.inc_if(Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)),
            Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))),
          SP.add_inc_if_r(SP.mem_u32(r0, t), SP.count_u32(r, xs), SP.sum_counts(xs, t)),
          Equal.cong(Bool, Nat,
            z => SP.inc_if(z, Nat.add(SP.count_u32(r, xs), SP.sum_counts(xs, t))),
            SP.mem_u32(r0, t), Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)),
            Equal.sym(Bool, Bool.or(U32.is_eq(r, r0), SP.mem_u32(r0, t)), SP.mem_u32(r0, t), e_or))))

def SP.sum_counts_cons_xs(+r0: U32, +xs: +List<U32>, +ds: +List<U32>,
    +hnd: {SP.list_nodup(ds) == True{} : Bool}) ->
  {SP.sum_counts(r0 <> xs, ds)
   == SP.inc_if(SP.mem_u32(r0, ds), SP.sum_counts(xs, ds)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+r, +t}:
      +h1 = SP.not_true_false(SP.mem_u32(r, t),
              Logic.Proof.and_true_l(Bool.not(SP.mem_u32(r, t)), SP.list_nodup(t), hnd))
      +h2 = Logic.Proof.and_true_r(Bool.not(SP.mem_u32(r, t)), SP.list_nodup(t), hnd)
      +ih = SP.sum_counts_cons_xs(r0, xs, t, h2)
      SP.sum_counts_cons_xs_b(r, r0, xs, t, U32.is_eq(r0, r), {==}, h1, ih)

# If `ds` is nodup and contains every element of `xs`, `sum_counts(xs, ds) == length(xs)`.
def SP.list_subset(+xs: +List<U32>, +ds: +List<U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(SP.mem_u32(h, ds), SP.list_subset(t, ds))

def SP.sum_counts_nil(+ds: +List<U32>) -> {SP.sum_counts(Nil{}, ds) == 0n : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+r, +t}:
      SP.sum_counts_nil(t)

def SP.sum_counts_cover(+xs: +List<U32>, +ds: +List<U32>,
    +hnd: {SP.list_nodup(ds) == True{} : Bool},
    +hsub: {SP.list_subset(xs, ds) == True{} : Bool}) ->
  {SP.sum_counts(xs, ds) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      SP.sum_counts_nil(ds)
    case Con{+h, +t}:
      +hm = Logic.Proof.and_true_l(SP.mem_u32(h, ds), SP.list_subset(t, ds), hsub)
      +ht = Logic.Proof.and_true_r(SP.mem_u32(h, ds), SP.list_subset(t, ds), hsub)
      +ec = SP.sum_counts_cons_xs(h, t, ds, hnd)
      +ih = SP.sum_counts_cover(t, ds, hnd, ht)
      Equal.trans(Nat, SP.sum_counts(h <> t, ds),
        SP.inc_if(SP.mem_u32(h, ds), SP.sum_counts(t, ds)),
        1n+List.length(&2, U32, t), ec,
        Equal.trans(Nat, SP.inc_if(SP.mem_u32(h, ds), SP.sum_counts(t, ds)),
          1n+SP.sum_counts(t, ds), 1n+List.length(&2, U32, t),
          Equal.cong(Bool, Nat, z => SP.inc_if(z, SP.sum_counts(t, ds)),
            SP.mem_u32(h, ds), True{}, hm),
          Equal.cong(Nat, Nat, z => 1n+z, SP.sum_counts(t, ds), List.length(&2, U32, t), ih)))

# ---------------------------------------------------------------------------
# View mirror of `S.cnt_go` and `S.cnt`
# ---------------------------------------------------------------------------

def SP.cntv(+fuel: Nat, +ph: U32, +j: U32, +lim: U32, +g: U32, +i: U32,
    +n: U32, +sb: U32, +skip: U32, +dep: U32, +c: U32, +gg: U32,
    +t: U32, +dup: U32, +hw: U32, +n3: U32, +sq: U32, +x: U32,
    +r: U32, +m: EV.EV.Tr, +v: U32) -> EV.EV.Tr:
  match fuel:
    case 0n:
      m
    case 1n++p2:
      match ph:
        case 9:
          +m3 = EV.EV.vset(m, S.dirty(dep, c, gg), 0)
          +nb0 = S.ne_at(dep, c, gg)
          +z = U32.shrn(U32.sub(v, 1), 31n)
          +idx9 = U32.add(nb0, U32.mul(z, U32.sub(sb, nb0)))
          SP.cntv(p2, U32.mul(U32.sub(1, z), 7), 0, v, g, 0, n, sb, skip, dep,
            c, gg, 0, 0, 0, 0, 0, 0, 0, m3, EV.EV.vget(m3, idx9))
        case 7:
          +m3 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), v), 0)
          +j2 = U32.inc(j)
          +last = U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n))
          +nb = S.ne_at(dep, c, gg)
          +tb = U32.add(nb, j2)
          +idx7 = U32.add(tb, U32.mul(last, U32.sub(sb, tb)))
          SP.cntv(p2, U32.mul(U32.sub(1, last), 7), j2, lim, g, 0, n, sb, skip,
            dep, c, gg, 0, 0, 0, 0, 0, 0, 0, m3, EV.EV.vget(m3, idx7))
        case 0:
          +i2 = U32.inc(i)
          +last = U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))
          +sk = U32.sub(1, U32.or(U32.shrn(U32.sub(i, skip), 31n),
                                  U32.shrn(U32.sub(skip, i), 31n)))
          +ti = U32.mul(U32.sub(1, last), U32.add(sb, i2))
          +fi = U32.add(U32.mul(g, c), v)
          +wid = U32.shrn(fi, 2n)
          +idx = U32.add(wid, U32.mul(sk, U32.sub(ti, wid)))
          SP.cntv(p2, U32.add(U32.sub(1, sk), U32.mul(sk, U32.mul(last, 3))),
            U32.and(fi, 3), lim, g, U32.add(i, sk), n, sb, skip, dep, c,
            gg, t, dup, hw, n3, sq, U32.mul(U32.sub(1, sk), v), r,
            m, EV.EV.vget(m, idx))
        case 1:
          +hi = U32.sub(1, U32.shrn(U32.sub(j, 2), 31n))
          +t1 = U32.add(v, U32.mul(hi, U32.sub(U32.shrn(v, 16n), v)))
          +t2 = U32.add(t1, U32.mul(U32.and(j, 1), U32.sub(U32.shrn(t1, 8n), t1)))
          +fb = U32.and(t2, 255)
          +cb = S.cnt_at(dep, c, gg)
          SP.cntv(p2, 2, 0, lim, g, i, n, sb, skip, dep, c, gg, t, dup, hw, n3,
            sq, x, fb, m, EV.EV.vget(m, U32.add(cb, fb)))
        case 2:
          +new = U32.shrn(U32.sub(v, 1), 31n)
          +cb = S.cnt_at(dep, c, gg)
          +nb = S.ne_at(dep, c, gg)
          +tb = U32.add(nb, t)
          +neidx = U32.add(U32.add(nb, 255),
                           U32.mul(new, U32.sub(tb, U32.add(nb, 255))))
          +m3 = EV.EV.vset(m, U32.add(cb, r), U32.inc(v))
          +m4 = EV.EV.vset(m3, neidx, r)
          +i2 = U32.inc(i)
          +last = U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))
          +idx2 = U32.mul(U32.sub(1, last), U32.add(sb, i2))
          +eqw = U32.sub(1, U32.or(U32.shrn(U32.sub(r, 121), 31n),
                                   U32.shrn(U32.sub(121, r), 31n)))
          +eq2 = U32.sub(1, U32.or(U32.shrn(U32.sub(v, 2), 31n),
                                   U32.shrn(U32.sub(2, v), 31n)))
          SP.cntv(p2, U32.mul(last, 3), j, lim, g, i2, n, sb, skip, dep, c, gg,
            U32.add(t, new), U32.add(dup, U32.sub(1, new)),
            U32.or(hw, eqw), U32.add(n3, eq2),
            U32.add(sq, U32.add(U32.mul(v, 2), 1)), 0, 0,
            m4, EV.EV.vget(m4, idx2))
        case _:
          +m5 = EV.EV.vset(m, S.pkcell(c, gg),
                  U32.add(U32.add(t, U32.mul(dup, 4096)), U32.mul(hw, 16777216)))
          +m6 = EV.EV.vset(m5, S.n3cell(c, gg), n3)
          +m7 = EV.EV.vset(m6, S.sqcell(c, gg), sq)
          EV.EV.vset(m7, S.dirty(dep, c, gg), t)

def SP.cnt_fuel(+n: U32) -> Nat:
  Nat.add(Nat.add(Nat.add(Nat.mul(U32.to_nat(n), 8n), 68n),
                  Nat.mul(U32.to_nat(n), 4n)), 243n)

def SP.cntv_run(+g: U32, +sb: U32, +n: U32, +skip: U32, +dep: U32,
    +c: U32, +gg: U32, +m: EV.EV.Tr) -> EV.EV.Tr:
  SP.cntv(SP.cnt_fuel(n), 9, 0, 0, g, 0, n, sb, skip, dep, c, gg,
    0, 0, 0, 0, 0, 0, 0, m, EV.EV.vget(m, S.dirty(dep, c, gg)))

type SP.CntPh is Data:
  CP9{}
  CP7{}
  CP0{}
  CP1{}
  CP2{}
  CP3{}

def SP.cnt_ph_u32(ph: SP.CntPh) -> U32:
  match ph:
    case CP9{}:
      9
    case CP7{}:
      7
    case CP0{}:
      0
    case CP1{}:
      1
    case CP2{}:
      2
    case CP3{}:
      3

def SP.cnt_ph_70(b: Bool) -> SP.CntPh:
  match b:
    case True{}:
      CP0{}
    case False{}:
      CP7{}

def SP.cnt_ph_30(b: Bool) -> SP.CntPh:
  match b:
    case True{}:
      CP3{}
    case False{}:
      CP0{}

def SP.cnt_ph_p0(sk_b: Bool, last_b: Bool) -> SP.CntPh:
  match sk_b last_b:
    case True{} True{}:
      CP3{}
    case True{} False{}:
      CP0{}
    case False{} _:
      CP1{}

def SP.cnt_ph_70_b(b: Bool) ->
  {U32.mul(U32.sub(1, FA.FA.b01(b)), 7) == SP.cnt_ph_u32(SP.cnt_ph_70(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def SP.cnt_ph_70_shr(+u: U32) ->
  {U32.mul(U32.sub(1, U32.shrn(u, 31n)), 7)
   == SP.cnt_ph_u32(SP.cnt_ph_70(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u)))) : U32}:
  +b = FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u))
  +e1 = SP.shr31_b01(u)
  Equal.trans(U32,
    U32.mul(U32.sub(1, U32.shrn(u, 31n)), 7),
    U32.mul(U32.sub(1, FA.FA.b01(b)), 7),
    SP.cnt_ph_u32(SP.cnt_ph_70(b)),
    Equal.cong(U32, U32, z => U32.mul(U32.sub(1, z), 7), U32.shrn(u, 31n), FA.FA.b01(b), e1),
    SP.cnt_ph_70_b(b))






def SP.cnt_ph_70_inv_b(b: Bool) ->
  {U32.mul(U32.sub(1, U32.sub(1, FA.FA.b01(b))), 7)
   == SP.cnt_ph_u32(SP.cnt_ph_70(Bool.not(b))) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def SP.cnt_ph_70_inv_shr(+u: U32) ->
  {U32.mul(U32.sub(1, U32.sub(1, U32.shrn(u, 31n))), 7)
   == SP.cnt_ph_u32(SP.cnt_ph_70(Bool.not(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u))))) : U32}:
  +b = FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u))
  +e1 = SP.shr31_b01(u)
  Equal.trans(U32,
    U32.mul(U32.sub(1, U32.sub(1, U32.shrn(u, 31n))), 7),
    U32.mul(U32.sub(1, U32.sub(1, FA.FA.b01(b))), 7),
    SP.cnt_ph_u32(SP.cnt_ph_70(Bool.not(b))),
    Equal.cong(U32, U32, z => U32.mul(U32.sub(1, U32.sub(1, z)), 7),
      U32.shrn(u, 31n), FA.FA.b01(b), e1),
    SP.cnt_ph_70_inv_b(b))

def SP.cnt_ph_30_b(b: Bool) ->
  {U32.mul(U32.sub(1, FA.FA.b01(b)), 3)
   == SP.cnt_ph_u32(SP.cnt_ph_30(Bool.not(b))) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def SP.cnt_ph_30_shr(+u: U32) ->
  {U32.mul(U32.sub(1, U32.shrn(u, 31n)), 3)
   == SP.cnt_ph_u32(SP.cnt_ph_30(Bool.not(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u))))) : U32}:
  +b = FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u))
  +e1 = SP.shr31_b01(u)
  Equal.trans(U32,
    U32.mul(U32.sub(1, U32.shrn(u, 31n)), 3),
    U32.mul(U32.sub(1, FA.FA.b01(b)), 3),
    SP.cnt_ph_u32(SP.cnt_ph_30(Bool.not(b))),
    Equal.cong(U32, U32, z => U32.mul(U32.sub(1, z), 3),
      U32.shrn(u, 31n), FA.FA.b01(b), e1),
    SP.cnt_ph_30_b(b))

def SP.cnt_ph_p0_b(b1: Bool, b2: Bool, b3: Bool) ->
  {U32.add(U32.sub(1, U32.sub(1, U32.or(FA.FA.b01(b1), FA.FA.b01(b2)))),
           U32.mul(U32.sub(1, U32.or(FA.FA.b01(b1), FA.FA.b01(b2))),
                   U32.mul(U32.sub(1, FA.FA.b01(b3)), 3)))
   == SP.cnt_ph_u32(SP.cnt_ph_p0(Bool.not(Bool.or(b1, b2)), Bool.not(b3))) : U32}:
  match b1 b2 b3:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def SP.cnt_ph_p0_f(+x1: U32, +x2: U32, +x3: U32) -> U32:
  U32.add(U32.sub(1, U32.sub(1, U32.or(x1, x2))),
          U32.mul(U32.sub(1, U32.or(x1, x2)), U32.mul(U32.sub(1, x3), 3)))

def SP.cnt_ph_p0_shr(+u1: U32, +u2: U32, +u3: U32) ->
  {U32.add(U32.sub(1, U32.sub(1, U32.or(U32.shrn(u1, 31n), U32.shrn(u2, 31n)))),
           U32.mul(U32.sub(1, U32.or(U32.shrn(u1, 31n), U32.shrn(u2, 31n))),
                   U32.mul(U32.sub(1, U32.shrn(u3, 31n)), 3)))
   == SP.cnt_ph_u32(SP.cnt_ph_p0(
        Bool.not(Bool.or(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u1)),
                         FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u2)))),
        Bool.not(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u3))))) : U32}:
  +b1 = FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u1))
  +b2 = FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u2))
  +b3 = FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u3))
  +e1 = SP.shr31_b01(u1)
  +e2 = SP.shr31_b01(u2)
  +e3 = SP.shr31_b01(u3)
  +s1 = Equal.cong(U32, U32, z => SP.cnt_ph_p0_f(z, U32.shrn(u2, 31n), U32.shrn(u3, 31n)),
          U32.shrn(u1, 31n), FA.FA.b01(b1), e1)
  +s2 = Equal.cong(U32, U32, z => SP.cnt_ph_p0_f(FA.FA.b01(b1), z, U32.shrn(u3, 31n)),
          U32.shrn(u2, 31n), FA.FA.b01(b2), e2)
  +s3 = Equal.cong(U32, U32, z => SP.cnt_ph_p0_f(FA.FA.b01(b1), FA.FA.b01(b2), z),
          U32.shrn(u3, 31n), FA.FA.b01(b3), e3)
  Equal.trans(U32,
    SP.cnt_ph_p0_f(U32.shrn(u1, 31n), U32.shrn(u2, 31n), U32.shrn(u3, 31n)),
    SP.cnt_ph_p0_f(FA.FA.b01(b1), FA.FA.b01(b2), FA.FA.b01(b3)),
    SP.cnt_ph_u32(SP.cnt_ph_p0(Bool.not(Bool.or(b1, b2)), Bool.not(b3))),
    Equal.trans(U32,
      SP.cnt_ph_p0_f(U32.shrn(u1, 31n), U32.shrn(u2, 31n), U32.shrn(u3, 31n)),
      SP.cnt_ph_p0_f(FA.FA.b01(b1), U32.shrn(u2, 31n), U32.shrn(u3, 31n)),
      SP.cnt_ph_p0_f(FA.FA.b01(b1), FA.FA.b01(b2), FA.FA.b01(b3)), s1,
      Equal.trans(U32,
        SP.cnt_ph_p0_f(FA.FA.b01(b1), U32.shrn(u2, 31n), U32.shrn(u3, 31n)),
        SP.cnt_ph_p0_f(FA.FA.b01(b1), FA.FA.b01(b2), U32.shrn(u3, 31n)),
        SP.cnt_ph_p0_f(FA.FA.b01(b1), FA.FA.b01(b2), FA.FA.b01(b3)), s2, s3)),
    SP.cnt_ph_p0_b(b1, b2, b3))

def SP.cnt_go_view(+fuel: Nat, +ph: SP.CntPh, +j: U32, +lim: U32, +g: U32, +i: U32,
    +n: U32, +sb: U32, +skip: U32, +dep: U32, +c: U32, +gg: U32,
    +t: U32, +dup: U32, +hw: U32, +n3: U32, +sq: U32, +x: U32, +r: U32,
    p: Array<U32> & U32, +m: EV.EV.Tr, +v: U32,
    +evm: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, p)) == m : EV.EV.Tr},
    +evv: {Arr.Arr.snd(Array<U32>, U32, p) == v : U32}) ->
  {EV.EV.view(S.cnt_go(fuel, SP.cnt_ph_u32(ph), j, lim, g, i, n, sb, skip, dep, c, gg,
     t, dup, hw, n3, sq, x, r, p))
   == SP.cntv(fuel, SP.cnt_ph_u32(ph), j, lim, g, i, n, sb, skip, dep, c, gg,
        t, dup, hw, n3, sq, x, r, m, v) : EV.EV.Tr}:
  match fuel:
    case 0n:
      (a2, _) = p
      evm
    case 1n+p2:
      match ph:
        case CP9{}:
          (a2, +val) = p
          +nb0 = S.ne_at(dep, c, gg)
          +z = U32.shrn(U32.sub(val, 1), 31n)
          +idx9 = U32.add(nb0, U32.mul(z, U32.sub(sb, nb0)))
          +np = SP.cnt_ph_70(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(val, 1))))
          +ep = SP.cnt_ph_70_shr(U32.sub(val, 1))
          +m3 = EV.EV.vset(m, S.dirty(dep, c, gg), 0)
          %evv :
            {EV.EV.view(S.cnt_go(p2, U32.mul(U32.sub(1, z), 7), 0, val, g, 0, n, sb, skip,
               dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
               Array.get(U32, Array.set(U32, a2, S.dirty(dep, c, gg), 0), idx9)))
             == SP.cntv(p2, U32.mul(U32.sub(1, U32.shrn(U32.sub(_, 1), 31n)), 7), 0, _,
                  g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0, m3,
                  EV.EV.vget(m3, U32.add(nb0, U32.mul(U32.shrn(U32.sub(_, 1), 31n), U32.sub(sb, nb0))))) : EV.EV.Tr}
          %Equal.sym(U32, U32.mul(U32.sub(1, z), 7), SP.cnt_ph_u32(np), ep) :
            {EV.EV.view(S.cnt_go(p2, _, 0, val, g, 0, n, sb, skip,
               dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
               Array.get(U32, Array.set(U32, a2, S.dirty(dep, c, gg), 0), idx9)))
             == SP.cntv(p2, _, 0, val, g, 0, n, sb, skip, dep, c, gg,
                  0, 0, 0, 0, 0, 0, 0, m3, EV.EV.vget(m3, idx9)) : EV.EV.Tr}
          SP.set_use(
            b1 => {EV.EV.view(S.cnt_go(p2, SP.cnt_ph_u32(np), 0, val, g, 0, n, sb, skip,
                     dep, c, gg, 0, 0, 0, 0, 0, 0, 0, Array.get(U32, b1, idx9)))
                   == SP.cntv(p2, SP.cnt_ph_u32(np), 0, val, g, 0, n, sb, skip, dep, c, gg,
                        0, 0, 0, 0, 0, 0, 0, m3, EV.EV.vget(m3, idx9)) : EV.EV.Tr},
            a2, S.dirty(dep, c, gg), 0, m, evm,
            b1 => eb1 => ev1 =>
              SP.read_use(
                q => {EV.EV.view(S.cnt_go(p2, SP.cnt_ph_u32(np), 0, val, g, 0, n, sb, skip,
                        dep, c, gg, 0, 0, 0, 0, 0, 0, 0, q))
                      == SP.cntv(p2, SP.cnt_ph_u32(np), 0, val, g, 0, n, sb, skip, dep, c, gg,
                           0, 0, 0, 0, 0, 0, 0, m3, EV.EV.vget(m3, idx9)) : EV.EV.Tr},
                b1, idx9, m3, ev1,
                q => eq => ev2 => eg2 =>
                  SP.cnt_go_view(p2, np, 0, val, g, 0, n, sb, skip, dep, c, gg,
                    0, 0, 0, 0, 0, 0, 0, q, m3, EV.EV.vget(m3, idx9), ev2, eg2)))
        case CP7{}:
          (a2, +r0) = p
          +j2 = U32.inc(j)
          +last = U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n))
          +nb = S.ne_at(dep, c, gg)
          +tb = U32.add(nb, j2)
          +idx7 = U32.add(tb, U32.mul(last, U32.sub(sb, tb)))
          +np = SP.cnt_ph_70(Bool.not(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(j2, lim)))))
          +ep = SP.cnt_ph_70_inv_shr(U32.sub(j2, lim))
          +m3 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r0), 0)
          %evv :
            {EV.EV.view(S.cnt_go(p2, U32.mul(U32.sub(1, last), 7), j2, lim, g, 0, n, sb, skip,
               dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
               Array.get(U32, Array.set(U32, a2, U32.add(S.cnt_at(dep, c, gg), r0), 0), idx7)))
             == SP.cntv(p2, U32.mul(U32.sub(1, last), 7), j2, lim, g, 0, n, sb, skip,
                  dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
                  EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), _), 0),
                  EV.EV.vget(EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), _), 0), idx7)) : EV.EV.Tr}
          %Equal.sym(U32, U32.mul(U32.sub(1, last), 7), SP.cnt_ph_u32(np), ep) :
            {EV.EV.view(S.cnt_go(p2, _, j2, lim, g, 0, n, sb, skip,
               dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
               Array.get(U32, Array.set(U32, a2, U32.add(S.cnt_at(dep, c, gg), r0), 0), idx7)))
             == SP.cntv(p2, _, j2, lim, g, 0, n, sb, skip, dep, c, gg,
                  0, 0, 0, 0, 0, 0, 0, m3, EV.EV.vget(m3, idx7)) : EV.EV.Tr}
          SP.set_use(
            b1 => {EV.EV.view(S.cnt_go(p2, SP.cnt_ph_u32(np), j2, lim, g, 0, n, sb, skip,
                     dep, c, gg, 0, 0, 0, 0, 0, 0, 0, Array.get(U32, b1, idx7)))
                   == SP.cntv(p2, SP.cnt_ph_u32(np), j2, lim, g, 0, n, sb, skip, dep, c, gg,
                        0, 0, 0, 0, 0, 0, 0, m3, EV.EV.vget(m3, idx7)) : EV.EV.Tr},
            a2, U32.add(S.cnt_at(dep, c, gg), r0), 0, m, evm,
            b1 => eb1 => ev1 =>
              SP.read_use(
                q => {EV.EV.view(S.cnt_go(p2, SP.cnt_ph_u32(np), j2, lim, g, 0, n, sb, skip,
                        dep, c, gg, 0, 0, 0, 0, 0, 0, 0, q))
                      == SP.cntv(p2, SP.cnt_ph_u32(np), j2, lim, g, 0, n, sb, skip, dep, c, gg,
                           0, 0, 0, 0, 0, 0, 0, m3, EV.EV.vget(m3, idx7)) : EV.EV.Tr},
                b1, idx7, m3, ev1,
                q => eq => ev2 => eg2 =>
                  SP.cnt_go_view(p2, np, j2, lim, g, 0, n, sb, skip, dep, c, gg,
                    0, 0, 0, 0, 0, 0, 0, q, m3, EV.EV.vget(m3, idx7), ev2, eg2)))
        case CP0{}:
          (a2, +val) = p
          +i2 = U32.inc(i)
          +last = U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))
          +sk = U32.sub(1, U32.or(U32.shrn(U32.sub(i, skip), 31n),
                                  U32.shrn(U32.sub(skip, i), 31n)))
          +ti = U32.mul(U32.sub(1, last), U32.add(sb, i2))
          +fi = U32.add(U32.mul(g, c), val)
          +wid = U32.shrn(fi, 2n)
          +idx = U32.add(wid, U32.mul(sk, U32.sub(ti, wid)))
          +phn = U32.add(U32.sub(1, sk), U32.mul(sk, U32.mul(last, 3)))
          +np = SP.cnt_ph_p0(
                  Bool.not(Bool.or(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(i, skip))),
                                   FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(skip, i))))),
                  Bool.not(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(i2, n)))))
          +ep = SP.cnt_ph_p0_shr(U32.sub(i, skip), U32.sub(skip, i), U32.sub(i2, n))
          %evv :
            {EV.EV.view(S.cnt_go(p2, phn, U32.and(fi, 3), lim, g, U32.add(i, sk), n, sb, skip,
               dep, c, gg, t, dup, hw, n3, sq, U32.mul(U32.sub(1, sk), val), r,
               Array.get(U32, a2, idx)))
             == SP.cntv(p2, phn, U32.and(U32.add(U32.mul(g, c), _), 3), lim, g,
                  U32.add(i, sk), n, sb, skip, dep, c, gg, t, dup, hw, n3, sq,
                  U32.mul(U32.sub(1, sk), _), r, m,
                  EV.EV.vget(m, U32.add(U32.shrn(U32.add(U32.mul(g, c), _), 2n),
                    U32.mul(sk, U32.sub(ti, U32.shrn(U32.add(U32.mul(g, c), _), 2n)))))) : EV.EV.Tr}
          %Equal.sym(U32, phn, SP.cnt_ph_u32(np), ep) :
            {EV.EV.view(S.cnt_go(p2, _, U32.and(fi, 3), lim, g, U32.add(i, sk), n, sb, skip,
               dep, c, gg, t, dup, hw, n3, sq, U32.mul(U32.sub(1, sk), val), r,
               Array.get(U32, a2, idx)))
             == SP.cntv(p2, _, U32.and(fi, 3), lim, g, U32.add(i, sk), n, sb, skip,
                  dep, c, gg, t, dup, hw, n3, sq, U32.mul(U32.sub(1, sk), val), r,
                  m, EV.EV.vget(m, idx)) : EV.EV.Tr}
          SP.read_use(
            q => {EV.EV.view(S.cnt_go(p2, SP.cnt_ph_u32(np), U32.and(fi, 3), lim, g,
                    U32.add(i, sk), n, sb, skip, dep, c, gg, t, dup, hw, n3, sq,
                    U32.mul(U32.sub(1, sk), val), r, q))
                  == SP.cntv(p2, SP.cnt_ph_u32(np), U32.and(fi, 3), lim, g,
                       U32.add(i, sk), n, sb, skip, dep, c, gg, t, dup, hw, n3, sq,
                       U32.mul(U32.sub(1, sk), val), r, m, EV.EV.vget(m, idx)) : EV.EV.Tr},
            a2, idx, m, evm,
            q => eq => ev1 => eg1 =>
              SP.cnt_go_view(p2, np, U32.and(fi, 3), lim, g, U32.add(i, sk), n, sb, skip,
                dep, c, gg, t, dup, hw, n3, sq, U32.mul(U32.sub(1, sk), val), r,
                q, m, EV.EV.vget(m, idx), ev1, eg1))
        case CP1{}:
          (a2, +w) = p
          +fb = SP.fb_byte(w, j)
          +cb = S.cnt_at(dep, c, gg)
          %evv :
            {EV.EV.view(S.cnt_go(p2, 2, 0, lim, g, i, n, sb, skip, dep, c, gg,
               t, dup, hw, n3, sq, x, fb, Array.get(U32, a2, U32.add(cb, fb))))
             == SP.cntv(p2, 2, 0, lim, g, i, n, sb, skip, dep, c, gg,
                  t, dup, hw, n3, sq, x, SP.fb_byte(_, j), m,
                  EV.EV.vget(m, U32.add(cb, SP.fb_byte(_, j)))) : EV.EV.Tr}
          SP.read_use(
            q => {EV.EV.view(S.cnt_go(p2, 2, 0, lim, g, i, n, sb, skip, dep, c, gg,
                    t, dup, hw, n3, sq, x, fb, q))
                  == SP.cntv(p2, 2, 0, lim, g, i, n, sb, skip, dep, c, gg,
                       t, dup, hw, n3, sq, x, fb, m, EV.EV.vget(m, U32.add(cb, fb))) : EV.EV.Tr},
            a2, U32.add(cb, fb), m, evm,
            q => eq => ev1 => eg1 =>
              SP.cnt_go_view(p2, CP2{}, 0, lim, g, i, n, sb, skip, dep, c, gg,
                t, dup, hw, n3, sq, x, fb, q, m, EV.EV.vget(m, U32.add(cb, fb)), ev1, eg1))
        case CP2{}:
          (a2, +old) = p
          +new = U32.shrn(U32.sub(old, 1), 31n)
          +cb = S.cnt_at(dep, c, gg)
          +nb = S.ne_at(dep, c, gg)
          +tb = U32.add(nb, t)
          +neidx = U32.add(U32.add(nb, 255), U32.mul(new, U32.sub(tb, U32.add(nb, 255))))
          +m3 = EV.EV.vset(m, U32.add(cb, r), U32.inc(old))
          +m4 = EV.EV.vset(m3, neidx, r)
          +i2 = U32.inc(i)
          +last = U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))
          +idx2 = U32.mul(U32.sub(1, last), U32.add(sb, i2))
          +eqw = U32.sub(1, U32.or(U32.shrn(U32.sub(r, 121), 31n),
                                   U32.shrn(U32.sub(121, r), 31n)))
          +eq2 = U32.sub(1, U32.or(U32.shrn(U32.sub(old, 2), 31n),
                                   U32.shrn(U32.sub(2, old), 31n)))
          +np = SP.cnt_ph_30(Bool.not(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(i2, n)))))
          +ep = SP.cnt_ph_30_shr(U32.sub(i2, n))
          %evv :
            {EV.EV.view(S.cnt_go(p2, U32.mul(last, 3), j, lim, g, i2, n, sb, skip, dep, c, gg,
               U32.add(t, new), U32.add(dup, U32.sub(1, new)), U32.or(hw, eqw),
               U32.add(n3, eq2), U32.add(sq, U32.add(U32.mul(old, 2), 1)), 0, 0,
               Array.get(U32,
                 Array.set(U32, Array.set(U32, a2, U32.add(cb, r), U32.inc(old)), neidx, r),
                 idx2)))
             == SP.cntv(p2, U32.mul(last, 3), j, lim, g, i2, n, sb, skip, dep, c, gg,
                  U32.add(t, U32.shrn(U32.sub(_, 1), 31n)),
                  U32.add(dup, U32.sub(1, U32.shrn(U32.sub(_, 1), 31n))),
                  U32.or(hw, eqw),
                  U32.add(n3, U32.sub(1, U32.or(U32.shrn(U32.sub(_, 2), 31n),
                                                U32.shrn(U32.sub(2, _), 31n)))),
                  U32.add(sq, U32.add(U32.mul(_, 2), 1)), 0, 0,
                  EV.EV.vset(EV.EV.vset(m, U32.add(cb, r), U32.inc(_)),
                    U32.add(U32.add(nb, 255),
                      U32.mul(U32.shrn(U32.sub(_, 1), 31n), U32.sub(tb, U32.add(nb, 255)))), r),
                  EV.EV.vget(
                    EV.EV.vset(EV.EV.vset(m, U32.add(cb, r), U32.inc(_)),
                      U32.add(U32.add(nb, 255),
                        U32.mul(U32.shrn(U32.sub(_, 1), 31n), U32.sub(tb, U32.add(nb, 255)))), r),
                    idx2)) : EV.EV.Tr}
          %Equal.sym(U32, U32.mul(last, 3), SP.cnt_ph_u32(np), ep) :
            {EV.EV.view(S.cnt_go(p2, _, j, lim, g, i2, n, sb, skip, dep, c, gg,
               U32.add(t, new), U32.add(dup, U32.sub(1, new)), U32.or(hw, eqw),
               U32.add(n3, eq2), U32.add(sq, U32.add(U32.mul(old, 2), 1)), 0, 0,
               Array.get(U32,
                 Array.set(U32, Array.set(U32, a2, U32.add(cb, r), U32.inc(old)), neidx, r),
                 idx2)))
             == SP.cntv(p2, _, j, lim, g, i2, n, sb, skip, dep, c, gg,
                  U32.add(t, new), U32.add(dup, U32.sub(1, new)), U32.or(hw, eqw),
                  U32.add(n3, eq2), U32.add(sq, U32.add(U32.mul(old, 2), 1)), 0, 0,
                  m4, EV.EV.vget(m4, idx2)) : EV.EV.Tr}
          SP.set_use(
            b1 => {EV.EV.view(S.cnt_go(p2, SP.cnt_ph_u32(np), j, lim, g, i2, n, sb, skip,
                     dep, c, gg, U32.add(t, new), U32.add(dup, U32.sub(1, new)),
                     U32.or(hw, eqw), U32.add(n3, eq2),
                     U32.add(sq, U32.add(U32.mul(old, 2), 1)), 0, 0,
                     Array.get(U32, Array.set(U32, b1, neidx, r), idx2)))
                   == SP.cntv(p2, SP.cnt_ph_u32(np), j, lim, g, i2, n, sb, skip,
                        dep, c, gg, U32.add(t, new), U32.add(dup, U32.sub(1, new)),
                        U32.or(hw, eqw), U32.add(n3, eq2),
                        U32.add(sq, U32.add(U32.mul(old, 2), 1)), 0, 0,
                        m4, EV.EV.vget(m4, idx2)) : EV.EV.Tr},
            a2, U32.add(cb, r), U32.inc(old), m, evm,
            b1 => eb1 => ev1 =>
              SP.set_use(
                b2 => {EV.EV.view(S.cnt_go(p2, SP.cnt_ph_u32(np), j, lim, g, i2, n, sb, skip,
                         dep, c, gg, U32.add(t, new), U32.add(dup, U32.sub(1, new)),
                         U32.or(hw, eqw), U32.add(n3, eq2),
                         U32.add(sq, U32.add(U32.mul(old, 2), 1)), 0, 0,
                         Array.get(U32, b2, idx2)))
                       == SP.cntv(p2, SP.cnt_ph_u32(np), j, lim, g, i2, n, sb, skip,
                            dep, c, gg, U32.add(t, new), U32.add(dup, U32.sub(1, new)),
                            U32.or(hw, eqw), U32.add(n3, eq2),
                            U32.add(sq, U32.add(U32.mul(old, 2), 1)), 0, 0,
                            m4, EV.EV.vget(m4, idx2)) : EV.EV.Tr},
                b1, neidx, r, m3, ev1,
                b2 => eb2 => ev2 =>
                  SP.read_use(
                    q => {EV.EV.view(S.cnt_go(p2, SP.cnt_ph_u32(np), j, lim, g, i2, n, sb, skip,
                            dep, c, gg, U32.add(t, new), U32.add(dup, U32.sub(1, new)),
                            U32.or(hw, eqw), U32.add(n3, eq2),
                            U32.add(sq, U32.add(U32.mul(old, 2), 1)), 0, 0, q))
                          == SP.cntv(p2, SP.cnt_ph_u32(np), j, lim, g, i2, n, sb, skip,
                               dep, c, gg, U32.add(t, new), U32.add(dup, U32.sub(1, new)),
                               U32.or(hw, eqw), U32.add(n3, eq2),
                               U32.add(sq, U32.add(U32.mul(old, 2), 1)), 0, 0,
                               m4, EV.EV.vget(m4, idx2)) : EV.EV.Tr},
                    b2, idx2, m4, ev2,
                    q => eq => ev3 => eg3 =>
                      SP.cnt_go_view(p2, np, j, lim, g, i2, n, sb, skip, dep, c, gg,
                        U32.add(t, new), U32.add(dup, U32.sub(1, new)), U32.or(hw, eqw),
                        U32.add(n3, eq2), U32.add(sq, U32.add(U32.mul(old, 2), 1)), 0, 0,
                        q, m4, EV.EV.vget(m4, idx2), ev3, eg3))))
        case CP3{}:
          (a2, _) = p
          +pk = U32.add(U32.add(t, U32.mul(dup, 4096)), U32.mul(hw, 16777216))
          +m5 = EV.EV.vset(m, S.pkcell(c, gg), pk)
          +m6 = EV.EV.vset(m5, S.n3cell(c, gg), n3)
          +m7 = EV.EV.vset(m6, S.sqcell(c, gg), sq)
          +m8 = EV.EV.vset(m7, S.dirty(dep, c, gg), t)
          SP.set_use(
            b1 => {EV.EV.view(Array.set(U32, Array.set(U32, Array.set(U32, b1,
                     S.n3cell(c, gg), n3), S.sqcell(c, gg), sq), S.dirty(dep, c, gg), t))
                   == m8 : EV.EV.Tr},
            a2, S.pkcell(c, gg), pk, m, evm,
            b1 => eb1 => ev1 =>
              SP.set_use(
                b2 => {EV.EV.view(Array.set(U32, Array.set(U32, b2,
                         S.sqcell(c, gg), sq), S.dirty(dep, c, gg), t))
                       == m8 : EV.EV.Tr},
                b1, S.n3cell(c, gg), n3, m5, ev1,
                b2 => eb2 => ev2 =>
                  SP.set_use(
                    b3 => {EV.EV.view(Array.set(U32, b3, S.dirty(dep, c, gg), t))
                           == m8 : EV.EV.Tr},
                    b2, S.sqcell(c, gg), sq, m6, ev2,
                    b3 => eb3 => ev3 =>
                      SP.set_use(
                        b4 => {EV.EV.view(b4) == m8 : EV.EV.Tr},
                        b3, S.dirty(dep, c, gg), t, m7, ev3,
                        b4 => eb4 => ev4 => ev4))))

def SP.cnt_view(+g: U32, +sb: U32, +n: U32, +skip: U32, +dep: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr}) ->
  {EV.EV.view(S.cnt(g, sb, n, skip, dep, c, gg, a))
   == SP.cntv_run(g, sb, n, skip, dep, c, gg, m) : EV.EV.Tr}:
  SP.read_use(
    q => {EV.EV.view(S.cnt_go(SP.cnt_fuel(n), 9, 0, 0, g, 0, n, sb, skip, dep, c, gg,
            0, 0, 0, 0, 0, 0, 0, q))
          == SP.cntv_run(g, sb, n, skip, dep, c, gg, m) : EV.EV.Tr},
    a, S.dirty(dep, c, gg), m, evm,
    q => eq => ev => eg =>
      SP.cnt_go_view(SP.cnt_fuel(n), CP9{}, 0, 0, g, 0, n, sb, skip, dep, c, gg,
        0, 0, 0, 0, 0, 0, 0, q, m, EV.EV.vget(m, S.dirty(dep, c, gg)), ev, eg))

def SP.cntv_depth(+d: Nat, +fuel: Nat, +ph: SP.CntPh, +j: U32, +lim: U32, +g: U32, +i: U32,
    +n: U32, +sb: U32, +skip: U32, +dep: U32, +c: U32, +gg: U32,
    +t: U32, +dup: U32, +hw: U32, +n3: U32, +sq: U32, +x: U32, +r: U32,
    +m: EV.EV.Tr, +v: U32, +hd: EV.EV.TDepth(d, m)) ->
  EV.EV.TDepth(d, SP.cntv(fuel, SP.cnt_ph_u32(ph), j, lim, g, i, n, sb, skip, dep, c, gg,
    t, dup, hw, n3, sq, x, r, m, v)):
  match fuel:
    case 0n:
      hd
    case 1n+p2:
      match ph:
        case CP9{}:
          +m3 = EV.EV.vset(m, S.dirty(dep, c, gg), 0)
          +nb0 = S.ne_at(dep, c, gg)
          +z = U32.shrn(U32.sub(v, 1), 31n)
          +idx9 = U32.add(nb0, U32.mul(z, U32.sub(sb, nb0)))
          +np = SP.cnt_ph_70(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(v, 1))))
          +ep = SP.cnt_ph_70_shr(U32.sub(v, 1))
          %Equal.sym(U32, U32.mul(U32.sub(1, z), 7), SP.cnt_ph_u32(np), ep) :
            EV.EV.TDepth(d, SP.cntv(p2, _, 0, v, g, 0, n, sb, skip, dep, c, gg,
              0, 0, 0, 0, 0, 0, 0, m3, EV.EV.vget(m3, idx9)))
          SP.cntv_depth(d, p2, np, 0, v, g, 0, n, sb, skip, dep, c, gg,
            0, 0, 0, 0, 0, 0, 0, m3, EV.EV.vget(m3, idx9),
            EV.EV.tdepth_vset(d, m, S.dirty(dep, c, gg), 0, hd))
        case CP7{}:
          +m3 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), v), 0)
          +j2 = U32.inc(j)
          +last = U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n))
          +nb = S.ne_at(dep, c, gg)
          +tb = U32.add(nb, j2)
          +idx7 = U32.add(tb, U32.mul(last, U32.sub(sb, tb)))
          +np = SP.cnt_ph_70(Bool.not(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(j2, lim)))))
          +ep = SP.cnt_ph_70_inv_shr(U32.sub(j2, lim))
          %Equal.sym(U32, U32.mul(U32.sub(1, last), 7), SP.cnt_ph_u32(np), ep) :
            EV.EV.TDepth(d, SP.cntv(p2, _, j2, lim, g, 0, n, sb, skip, dep, c, gg,
              0, 0, 0, 0, 0, 0, 0, m3, EV.EV.vget(m3, idx7)))
          SP.cntv_depth(d, p2, np, j2, lim, g, 0, n, sb, skip, dep, c, gg,
            0, 0, 0, 0, 0, 0, 0, m3, EV.EV.vget(m3, idx7),
            EV.EV.tdepth_vset(d, m, U32.add(S.cnt_at(dep, c, gg), v), 0, hd))
        case CP0{}:
          +i2 = U32.inc(i)
          +last = U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))
          +sk = U32.sub(1, U32.or(U32.shrn(U32.sub(i, skip), 31n),
                                  U32.shrn(U32.sub(skip, i), 31n)))
          +ti = U32.mul(U32.sub(1, last), U32.add(sb, i2))
          +fi = U32.add(U32.mul(g, c), v)
          +wid = U32.shrn(fi, 2n)
          +idx = U32.add(wid, U32.mul(sk, U32.sub(ti, wid)))
          +phn = U32.add(U32.sub(1, sk), U32.mul(sk, U32.mul(last, 3)))
          +np = SP.cnt_ph_p0(
                  Bool.not(Bool.or(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(i, skip))),
                                   FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(skip, i))))),
                  Bool.not(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(i2, n)))))
          +ep = SP.cnt_ph_p0_shr(U32.sub(i, skip), U32.sub(skip, i), U32.sub(i2, n))
          %Equal.sym(U32, phn, SP.cnt_ph_u32(np), ep) :
            EV.EV.TDepth(d, SP.cntv(p2, _, U32.and(fi, 3), lim, g, U32.add(i, sk),
              n, sb, skip, dep, c, gg, t, dup, hw, n3, sq, U32.mul(U32.sub(1, sk), v), r,
              m, EV.EV.vget(m, idx)))
          SP.cntv_depth(d, p2, np, U32.and(fi, 3), lim, g, U32.add(i, sk), n, sb, skip,
            dep, c, gg, t, dup, hw, n3, sq, U32.mul(U32.sub(1, sk), v), r,
            m, EV.EV.vget(m, idx), hd)
        case CP1{}:
          +fb = SP.fb_byte(v, j)
          +cb = S.cnt_at(dep, c, gg)
          SP.cntv_depth(d, p2, CP2{}, 0, lim, g, i, n, sb, skip, dep, c, gg,
            t, dup, hw, n3, sq, x, fb, m, EV.EV.vget(m, U32.add(cb, fb)), hd)
        case CP2{}:
          +new = U32.shrn(U32.sub(v, 1), 31n)
          +cb = S.cnt_at(dep, c, gg)
          +nb = S.ne_at(dep, c, gg)
          +tb = U32.add(nb, t)
          +neidx = U32.add(U32.add(nb, 255), U32.mul(new, U32.sub(tb, U32.add(nb, 255))))
          +m3 = EV.EV.vset(m, U32.add(cb, r), U32.inc(v))
          +m4 = EV.EV.vset(m3, neidx, r)
          +i2 = U32.inc(i)
          +last = U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))
          +idx2 = U32.mul(U32.sub(1, last), U32.add(sb, i2))
          +eqw = U32.sub(1, U32.or(U32.shrn(U32.sub(r, 121), 31n),
                                   U32.shrn(U32.sub(121, r), 31n)))
          +eq2 = U32.sub(1, U32.or(U32.shrn(U32.sub(v, 2), 31n),
                                   U32.shrn(U32.sub(2, v), 31n)))
          +np = SP.cnt_ph_30(Bool.not(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(i2, n)))))
          +ep = SP.cnt_ph_30_shr(U32.sub(i2, n))
          +hd3 = EV.EV.tdepth_vset(d, m, U32.add(cb, r), U32.inc(v), hd)
          +hd4 = EV.EV.tdepth_vset(d, m3, neidx, r, hd3)
          %Equal.sym(U32, U32.mul(last, 3), SP.cnt_ph_u32(np), ep) :
            EV.EV.TDepth(d, SP.cntv(p2, _, j, lim, g, i2, n, sb, skip, dep, c, gg,
              U32.add(t, new), U32.add(dup, U32.sub(1, new)), U32.or(hw, eqw),
              U32.add(n3, eq2), U32.add(sq, U32.add(U32.mul(v, 2), 1)), 0, 0,
              m4, EV.EV.vget(m4, idx2)))
          SP.cntv_depth(d, p2, np, j, lim, g, i2, n, sb, skip, dep, c, gg,
            U32.add(t, new), U32.add(dup, U32.sub(1, new)), U32.or(hw, eqw),
            U32.add(n3, eq2), U32.add(sq, U32.add(U32.mul(v, 2), 1)), 0, 0,
            m4, EV.EV.vget(m4, idx2), hd4)
        case CP3{}:
          +pk = U32.add(U32.add(t, U32.mul(dup, 4096)), U32.mul(hw, 16777216))
          +m5 = EV.EV.vset(m, S.pkcell(c, gg), pk)
          +m6 = EV.EV.vset(m5, S.n3cell(c, gg), n3)
          +m7 = EV.EV.vset(m6, S.sqcell(c, gg), sq)
          +hd5 = EV.EV.tdepth_vset(d, m, S.pkcell(c, gg), pk, hd)
          +hd6 = EV.EV.tdepth_vset(d, m5, S.n3cell(c, gg), n3, hd5)
          +hd7 = EV.EV.tdepth_vset(d, m6, S.sqcell(c, gg), sq, hd6)
          EV.EV.tdepth_vset(d, m7, S.dirty(dep, c, gg), t, hd7)

def SP.cntv_run_depth(+d: Nat, +g: U32, +sb: U32, +n: U32, +skip: U32, +dep: U32,
    +c: U32, +gg: U32, +m: EV.EV.Tr, +hd: EV.EV.TDepth(d, m)) ->
  EV.EV.TDepth(d, SP.cntv_run(g, sb, n, skip, dep, c, gg, m)):
  SP.cntv_depth(d, SP.cnt_fuel(n), CP9{}, 0, 0, g, 0, n, sb, skip, dep, c, gg,
    0, 0, 0, 0, 0, 0, 0, m, EV.EV.vget(m, S.dirty(dep, c, gg)), hd)

# ---------------------------------------------------------------------------
# Disjointness predicate for `cnt` writes and region bounds
# ---------------------------------------------------------------------------

def SP.u32_add_zero_r(+a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z},
        Word.adc(32n, w, Word.zero(32n), False{}, False{}), w,
        FA.FA.add_zero_r(32n, w))

def SP.or_true_r(a: Bool) -> {Bool.or(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def SP.nat_is_ge_refl(+n: Nat) -> {Nat.is_ge(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      SP.nat_is_ge_refl(p)

def SP.u32_ge_refl(+a: U32) -> {U32.is_ge(a, a) == True{} : Bool}:
  Equal.trans(Bool, U32.is_ge(a, a), Nat.is_ge(U32.to_nat(a), U32.to_nat(a)), True{},
    FU.FU.u32_is_ge_nat(a, a), SP.nat_is_ge_refl(U32.to_nat(a)))

def SP.nat_is_ge_false_of_lt(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_ge(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_ge(0n, 0n) == False{} : Bool}, Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_ge(1n+ap, 0n) == False{} : Bool}, Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      SP.nat_is_ge_false_of_lt(ap, bp, h)

def SP.u32_ge_false_of_lt(+a: U32, +b: U32,
    +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_ge(a, b) == False{} : Bool}:
  Equal.trans(Bool, U32.is_ge(a, b), Nat.is_ge(U32.to_nat(a), U32.to_nat(b)), False{},
    FU.FU.u32_is_ge_nat(a, b),
    SP.nat_is_ge_false_of_lt(U32.to_nat(a), U32.to_nat(b), SP.nat_lt_of_u32(a, b, h)))

def SP.mul_lt_l(+a: Nat, +b: Nat, +k: Nat,
    +hab: {Nat.is_lt(a, b) == True{} : Bool},
    +hk: {Nat.is_lt(0n, k) == True{} : Bool}) ->
  {Nat.is_lt(Nat.mul(a, k), Nat.mul(b, k)) == True{} : Bool}:
  +h1 : {Nat.is_le(Nat.mul(1n+a, k), Nat.mul(b, k)) == True{} : Bool} =
    CB.CB.is_le_mul_l(1n+a, b, k, SP.nat_succ_le_of_lt(a, b, hab))
  +h2 : {Nat.is_lt(Nat.mul(a, k), Nat.add(k, Nat.mul(a, k))) == True{} : Bool} =
    SP.nat_lt_eq_l(Nat.add(0n, Nat.mul(a, k)), Nat.mul(a, k), Nat.add(k, Nat.mul(a, k)), {==},
      SP.nat_lt_eq_r(Nat.add(0n, Nat.mul(a, k)), Nat.add(Nat.mul(a, k), k), Nat.add(k, Nat.mul(a, k)),
        NatProof.NatPrf.add_comm(Nat.mul(a, k), k),
        SP.nat_lt_eq_l(Nat.add(Nat.mul(a, k), 0n), Nat.mul(a, k), Nat.add(Nat.mul(a, k), k),
          NatProof.NatPrf.add_zero(Nat.mul(a, k)),
          FT.FT.nat_lt_add_l(0n, k, Nat.mul(a, k), hk))))
  NatProof.Nat.is_lt_le_trans(Nat.mul(a, k), Nat.mul(1n+a, k), Nat.mul(b, k), h2, h1)

def SP.agrees_ne_vset_cnt(+d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +dep: U32, +c: U32, +gg: U32, +r: U32, len: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hlen: {Nat.is_le(len, U32.to_nat(256)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +ha: {SP.offs_agrees_ne(m0, m, dep, c, gg, len) == True{} : Bool}) ->
  {SP.offs_agrees_ne(m0, EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r), 0),
     dep, c, gg, len) == True{} : Bool}:
  match len:
    case 0n:
      {==}
    case 1n++lp:
      +hl = Logic.Proof.and_true_l(SP.offs_agrees_ne(m0, m, dep, c, gg, lp),
              U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), lp)),
                        EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))), ha)
      +hrr = Logic.Proof.and_true_r(SP.offs_agrees_ne(m0, m, dep, c, gg, lp),
               U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), lp)),
                         EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))), ha)
      +hlp_lt : {Nat.is_lt(lp, U32.to_nat(256)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(lp, U32.to_nat(256), hlen)
      +hlp_le : {Nat.is_le(lp, U32.to_nat(256)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(lp, U32.to_nat(256), hlp_lt)
      +hql : {U32.is_lt(U32.from_nat(lp), 256) == True{} : Bool} =
        SP.from_nat_lt_u32(9n, lp, 256, {==}, hlp_lt, {==})
      +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r), 0)
      +em : {EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), lp))
             == EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), lp)) : U32} =
        EV.EV.vget_vset_diff(d, m, U32.add(S.cnt_at(dep, c, gg), r),
          EP.EP.at(S.ne_at(dep, c, gg), lp), 0, hd, hdlt,
          SP.cnt_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr),
          SP.ne_zf(d, dep, c, gg, U32.from_nat(lp), hlay, hdlt, hfit, hdep, hql),
          SP.cnt_ne_ne(dep, c, gg, r, U32.from_nat(lp), hlay, hdep, hr, hql))
      +eeq : {U32.is_eq(EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), lp)),
                        EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))) == True{} : Bool} =
        Equal.trans(Bool,
          U32.is_eq(EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), lp)),
                    EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))),
          U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), lp)),
                    EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))),
            EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), lp)),
            EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), lp)), em), hrr)
      Logic.Proof.and_intro(
        SP.offs_agrees_ne(m0, m1, dep, c, gg, lp),
        U32.is_eq(EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), lp)),
                  EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), lp))),
        SP.agrees_ne_vset_cnt(d, m0, m, dep, c, gg, r, lp,
          hlay, hdlt, hfit, hdep, hr, hlp_le, hd, hl), eeq)

def SP.out_range(+lo: U32, +hi: U32, +idx: U32) -> Bool:
  Bool.or(U32.is_lt(idx, lo), U32.is_le(hi, idx))

def SP.cnt_disj(+dep: U32, +c: U32, +gg: U32, +idx: U32) -> Bool:
  Bool.and(SP.out_range(S.cnt_at(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), 256), idx),
    Bool.and(SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
      Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
        Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                 Bool.not(U32.is_eq(idx, S.sqcell(c, gg)))))))

def SP.out_range_ne_b(+base: U32, +sz: U32, +k: U32, +idx: U32,
    lt_b: Bool, +elt: {lt_b == U32.is_lt(idx, base) : Bool},
    +ho: {SP.out_range(base, U32.add(base, sz), idx) == True{} : Bool},
    +hadd_k: {U32.to_nat(U32.add(base, k)) == Nat.add(U32.to_nat(base), U32.to_nat(k)) : Nat},
    +hadd_s: {U32.to_nat(U32.add(base, sz)) == Nat.add(U32.to_nat(base), U32.to_nat(sz)) : Nat},
    +hk: {U32.is_lt(k, sz) == True{} : Bool}) ->
  {U32.is_eq(U32.add(base, k), idx) == False{} : Bool}:
  match lt_b:
    case True{}:
      +hlt : {Nat.is_lt(U32.to_nat(idx), U32.to_nat(base)) == True{} : Bool} =
        SP.nat_lt_of_u32(idx, base, Equal.sym(Bool, True{}, U32.is_lt(idx, base), elt))
      +hle : {Nat.is_le(U32.to_nat(base), U32.to_nat(U32.add(base, k))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(U32.to_nat(base),
          Nat.add(U32.to_nat(base), U32.to_nat(k)), U32.to_nat(U32.add(base, k)),
          Equal.sym(Nat, U32.to_nat(U32.add(base, k)),
            Nat.add(U32.to_nat(base), U32.to_nat(k)), hadd_k),
          FT.FT.nat_le_add_l(U32.to_nat(base), U32.to_nat(k)))
      SP.ne_of_le_gt(U32.add(base, k), U32.to_nat(base), idx, hlt, hle)
    case False{}:
      +hge : {U32.is_le(U32.add(base, sz), idx) == True{} : Bool} =
        Equal.trans(Bool, U32.is_le(U32.add(base, sz), idx),
          Bool.or(U32.is_lt(idx, base), U32.is_le(U32.add(base, sz), idx)), True{},
          Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_le(U32.add(base, sz), idx)),
            False{}, U32.is_lt(idx, base), elt), ho)
      +hlt : {Nat.is_lt(U32.to_nat(U32.add(base, k)), U32.to_nat(U32.add(base, sz))) == True{} : Bool} =
        SP.nat_lt_eq_r(U32.to_nat(U32.add(base, k)),
          Nat.add(U32.to_nat(base), U32.to_nat(sz)), U32.to_nat(U32.add(base, sz)),
          Equal.sym(Nat, U32.to_nat(U32.add(base, sz)),
            Nat.add(U32.to_nat(base), U32.to_nat(sz)), hadd_s),
          SP.nat_lt_eq_l(Nat.add(U32.to_nat(base), U32.to_nat(k)),
            U32.to_nat(U32.add(base, k)), Nat.add(U32.to_nat(base), U32.to_nat(sz)),
            Equal.sym(Nat, U32.to_nat(U32.add(base, k)),
              Nat.add(U32.to_nat(base), U32.to_nat(k)), hadd_k),
            FT.FT.nat_lt_add_l(U32.to_nat(k), U32.to_nat(sz), U32.to_nat(base),
              SP.nat_lt_of_u32(k, sz, hk))))
      SP.ne_of_lt_le(U32.add(base, k), U32.to_nat(U32.add(base, sz)), idx,
        hlt, SP.nat_le_of_u32(U32.add(base, sz), idx, hge))

def SP.word_cmp_zero_refl(+m: Nat) ->
  {Word.cmp(m, Word.zero(m), Word.zero(m)) == EQ{} : Cmp}:
  match m:
    case 0n:
      {==}
    case 1n+mp:
      Equal.cong(Cmp, Cmp, z => Word.cmp.fin(False{}, False{}, z),
        Word.cmp(mp, Word.zero(mp), Word.zero(mp)), EQ{},
        SP.word_cmp_zero_refl(mp))

def SP.word_cmp_lt_pow2(+k: Nat, +m: Nat, +w: Word(m),
    +hkm: {Nat.is_lt(k, m) == True{} : Bool},
    +hz: {Arr.Arr.word_zero_from(k, m, w) == True{} : Bool}) ->
  {Word.cmp(m, w, Arr.Arr.pow2_word(k, m)) == LT{} : Cmp}:
  match k m:
    case 0n 0n:
      Empty.absurd({Word.cmp(0n, w, Arr.Arr.pow2_word(0n, 0n)) == LT{} : Cmp},
        Logic.Proof.false_ne_true(hkm))
    case 0n 1n++mp:
      match w:
        case WCon{False{}, +wt}:
          +ez : {wt == Word.zero(mp) : Word(mp)} = SP.word_zf0_eq_zero(mp, wt, hz)
          Equal.trans(Cmp,
            Word.cmp.fin(False{}, True{}, Word.cmp(mp, wt, Word.zero(mp))),
            Word.cmp.fin(False{}, True{}, Word.cmp(mp, Word.zero(mp), Word.zero(mp))),
            LT{},
            Equal.cong(Word(mp), Cmp, z => Word.cmp.fin(False{}, True{}, Word.cmp(mp, z, Word.zero(mp))),
              wt, Word.zero(mp), ez),
            Equal.cong(Cmp, Cmp, z => Word.cmp.fin(False{}, True{}, z),
              Word.cmp(mp, Word.zero(mp), Word.zero(mp)), EQ{},
              SP.word_cmp_zero_refl(mp)))
        case WCon{True{}, +wt}:
          Empty.absurd({Word.cmp(1n+mp, WCon{True{}, wt}, Arr.Arr.pow2_word(0n, 1n+mp)) == LT{} : Cmp},
            Logic.Proof.false_ne_true(hz))
    case 1n++kp 0n:
      Empty.absurd({Word.cmp(0n, w, Arr.Arr.pow2_word(1n+kp, 0n)) == LT{} : Cmp},
        Logic.Proof.false_ne_true(hkm))
    case 1n++kp 1n++mp:
      match w:
        case WCon{+b, +wt}:
          +ih = SP.word_cmp_lt_pow2(kp, mp, wt, hkm, hz)
          Equal.cong(Cmp, Cmp, z => Word.cmp.fin(b, False{}, z),
            Word.cmp(mp, wt, Arr.Arr.pow2_word(kp, mp)), LT{}, ih)

def SP.u32_lt_pow2_of_zf(+k: Nat, +u: U32,
    +hk: {Nat.is_lt(k, 32n) == True{} : Bool},
    +hz: {Arr.Arr.u32_zero_from(k, u) == True{} : Bool}) ->
  {U32.is_lt(u, Arr.Arr.pow2_u32(k)) == True{} : Bool}:
  match u:
    case U32{+w}:
      Equal.cong(Cmp, Bool, z => Cmp.is_lt(z),
        Word.cmp(32n, w, Arr.Arr.pow2_word(k, 32n)), LT{},
        SP.word_cmp_lt_pow2(k, 32n, w, hk, hz))

def SP.word_zf_mono_step(+a: Nat, +bp: Nat, +m: Nat, +w: Word(m),
    eq: Bool, +eeq: {eq == Nat.is_eq(a, 1n+bp) : Bool},
    +hab: {Nat.is_le(a, 1n+bp) == True{} : Bool},
    +hz: {Arr.Arr.word_zero_from(a, m, w) == True{} : Bool},
    ih: {Nat.is_le(a, bp) == True{} : Bool} -> {Arr.Arr.word_zero_from(bp, m, w) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(1n+bp, m, w) == True{} : Bool}:
  match eq:
    case True{}:
      +ea : {a == 1n+bp : Nat} =
        NatProof.NatPrf.is_eq_true(a, 1n+bp, Equal.sym(Bool, True{}, Nat.is_eq(a, 1n+bp), eeq))
      %ea : {Arr.Arr.word_zero_from(_, m, w) == True{} : Bool}
      hz
    case False{}:
      +hle = SP.psum_mono_step_aux(a, bp, hab, Equal.sym(Bool, False{}, Nat.is_eq(a, 1n+bp), eeq))
      FM.FM.zero_from_weaken(bp, m, w, ih(hle))

def SP.word_zf_mono(+b: Nat, +a: Nat, +m: Nat, +w: Word(m),
    +hab: {Nat.is_le(a, b) == True{} : Bool},
    +hz: {Arr.Arr.word_zero_from(a, m, w) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(b, m, w) == True{} : Bool}:
  match b:
    case 0n:
      +ea : {a == 0n : Nat} = NatProof.Nat.eq_zero_of_le_zero(a, hab)
      %ea : {Arr.Arr.word_zero_from(_, m, w) == True{} : Bool}
      hz
    case 1n++bp:
      SP.word_zf_mono_step(a, bp, m, w, Nat.is_eq(a, 1n+bp), {==}, hab, hz,
        hle => SP.word_zf_mono(bp, a, m, w, hle, hz))

def SP.mul_go_zf(+m: Nat, +j: Nat, +l: Nat, +a: Word(m), +b: Word(32n), +acc: Word(32n),
    +ha: {Arr.Arr.word_zero_from(j, m, a) == True{} : Bool},
    +hb: {Arr.Arr.word_zero_from(l, 32n, b) == True{} : Bool},
    +hacc: {Arr.Arr.word_zero_from(l, 32n, acc) == True{} : Bool},
    +hjl: {Nat.is_le(Nat.add(j, l), 31n) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(Nat.add(j, l), 32n, Word.mul.go(32n, m, a, b, acc)) == True{} : Bool}:
  match m:
    case 0n:
      match a:
        case WNil{}:
          SP.word_zf_mono(Nat.add(j, l), l, 32n, acc,
            NatProof.Nat.is_le_add_self_l(j, l), hacc)
    case 1n++mp:
      match j:
        case 0n:
          +ea0 : {Word.to_nat(1n+mp, a) == 0n : Nat} =
            Equal.trans(Nat, Word.to_nat(1n+mp, a), Word.to_nat(1n+mp, Word.zero(1n+mp)), 0n,
              Equal.cong(Word(1n+mp), Nat, z => Word.to_nat(1n+mp, z), a, Word.zero(1n+mp),
                SP.word_zf0_eq_zero(1n+mp, a, ha)),
              FT.FT.word_to_nat_zero(1n+mp))
          +ez = FM.FM.mul_go_zero(32n, 1n+mp, a, b, acc, ea0)
          %Equal.sym(Word(32n), Word.mul.go(32n, 1n+mp, a, b, acc), acc, ez) :
            {Arr.Arr.word_zero_from(l, 32n, _) == True{} : Bool}
          hacc
        case 1n++jp:
          match a:
            case WCon{False{}, +at}:
              +hl_le : {Nat.is_le(l, 31n) == True{} : Bool} =
                NatProof.Nat.is_le_trans(l, Nat.add(1n+jp, l), 31n,
                  NatProof.Nat.is_le_add_self_l(1n+jp, l), hjl)
              +hb1 = FM.FM.shl_zero_from(l, b, hb, hl_le)
              +hacc1 = FM.FM.zero_from_weaken(l, 32n, acc, hacc)
              +hjl1 : {Nat.is_le(Nat.add(jp, 1n+l), 31n) == True{} : Bool} =
                NatProof.Nat.is_le_eq_l(31n, Nat.add(1n+jp, l), Nat.add(jp, 1n+l),
                  SP.add_succ_shift(jp, l), hjl)
              %Equal.sym(Nat, Nat.add(1n+jp, l), Nat.add(jp, 1n+l), SP.add_succ_shift(jp, l)) :
                {Arr.Arr.word_zero_from(_, 32n, Word.mul.go(32n, mp, at, Word.shl(32n, b), acc)) == True{} : Bool}
              SP.mul_go_zf(mp, jp, 1n+l, at, Word.shl(32n, b), acc, ha, hb1, hacc1, hjl1)
            case WCon{True{}, +at}:
              +hl_le : {Nat.is_le(l, 31n) == True{} : Bool} =
                NatProof.Nat.is_le_trans(l, Nat.add(1n+jp, l), 31n,
                  NatProof.Nat.is_le_add_self_l(1n+jp, l), hjl)
              +hb1 = FM.FM.shl_zero_from(l, b, hb, hl_le)
              +hacc1 = FM.FM.add_zero_from(l, acc, b, hacc, hb, hl_le)
              +hjl1 : {Nat.is_le(Nat.add(jp, 1n+l), 31n) == True{} : Bool} =
                NatProof.Nat.is_le_eq_l(31n, Nat.add(1n+jp, l), Nat.add(jp, 1n+l),
                  SP.add_succ_shift(jp, l), hjl)
              %Equal.sym(Nat, Nat.add(1n+jp, l), Nat.add(jp, 1n+l), SP.add_succ_shift(jp, l)) :
                {Arr.Arr.word_zero_from(_, 32n,
                   Word.mul.go(32n, mp, at, Word.shl(32n, b), Word.adc(32n, acc, b, False{}, False{}))) == True{} : Bool}
              SP.mul_go_zf(mp, jp, 1n+l, at, Word.shl(32n, b),
                Word.adc(32n, acc, b, False{}, False{}), ha, hb1, hacc1, hjl1)

def SP.u32_mul_lt_pow2(+a: U32, +b: U32, +p: Nat, +q: Nat, +k: Nat,
    +ha: {Arr.Arr.u32_zero_from(p, a) == True{} : Bool},
    +hb: {Arr.Arr.u32_zero_from(q, b) == True{} : Bool},
    +hpqk: {Nat.is_le(Nat.add(p, q), k) == True{} : Bool},
    +hk: {Nat.is_lt(k, 32n) == True{} : Bool}) ->
  {U32.is_lt(U32.mul(a, b), Arr.Arr.pow2_u32(k)) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      +hpq31 : {Nat.is_le(Nat.add(p, q), 31n) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.add(p, q), k, 31n, hpqk,
          NatProof.Nat.is_le_of_lt_succ(k, 31n, hk))
      +hz1 = SP.mul_go_zf(32n, p, q, wa, wb, Word.zero(32n), ha, hb,
               FM.FM.zero_from_zero(q, 32n), hpq31)
      +hz2 = SP.word_zf_mono(k, Nat.add(p, q), 32n,
               Word.mul.go(32n, 32n, wa, wb, Word.zero(32n)), hpqk, hz1)
      SP.u32_lt_pow2_of_zf(k, U32.mul(U32{wa}, U32{wb}), hk, hz2)

def SP.cell256_add_256_nat(+off: U32, +dep: U32,
    +hoff: {U32.is_lt(off, 1073741824) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool}) ->
  {U32.to_nat(U32.add(U32.add(off, U32.mul(dep, 256)), 256))
   == Nat.add(U32.to_nat(U32.add(off, U32.mul(dep, 256))), U32.to_nat(256)) : Nat}:
  +hmlt : {U32.is_lt(U32.mul(dep, 256), 1073741824) == True{} : Bool} =
    SP.u32_mul_lt_pow2(dep, 256, 7n, 9n, 30n,
      SP.u32_zero_from_of_lt_pow2(7n, dep, {==}, hdep), {==}, {==}, {==})
  FU.FU.u32_add_nat(U32.add(off, U32.mul(dep, 256)), 256,
    SP.add_lt31_of_lt30(off, U32.mul(dep, 256), hoff, hmlt), {==})

def SP.cnt_disj_ne_cnt(+dep: U32, +c: U32, +gg: U32, +k: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool},
    +hdj: {SP.cnt_disj(dep, c, gg, idx) == True{} : Bool}) ->
  {U32.is_eq(U32.add(S.cnt_at(dep, c, gg), k), idx) == False{} : Bool}:
  +ho = Logic.Proof.and_true_l(
          SP.out_range(S.cnt_at(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), 256), idx),
          Bool.and(SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
            Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
              Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                       Bool.not(U32.is_eq(idx, S.sqcell(c, gg)))))), hdj)
  +hoff = GL.GL.off_cnt_lt(c, gg, hlay)
  SP.out_range_ne_b(S.cnt_at(dep, c, gg), 256, k, idx,
    U32.is_lt(idx, S.cnt_at(dep, c, gg)), {==}, ho,
    SP.cell256_add_nat(G.off_cnt(c, gg), dep, k, hoff, hdep, hk),
    SP.cell256_add_256_nat(G.off_cnt(c, gg), dep, hoff, hdep), hk)

def SP.cnt_disj_ne_ne(+dep: U32, +c: U32, +gg: U32, +k: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool},
    +hdj: {SP.cnt_disj(dep, c, gg, idx) == True{} : Bool}) ->
  {U32.is_eq(U32.add(S.ne_at(dep, c, gg), k), idx) == False{} : Bool}:
  +r1 = Logic.Proof.and_true_r(
          SP.out_range(S.cnt_at(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), 256), idx),
          Bool.and(SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
            Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
              Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                       Bool.not(U32.is_eq(idx, S.sqcell(c, gg)))))), hdj)
  +ho = Logic.Proof.and_true_l(
          SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
          Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
            Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                     Bool.not(U32.is_eq(idx, S.sqcell(c, gg))))), r1)
  +hoff = GL.GL.off_h2_lt(c, gg, hlay)
  SP.out_range_ne_b(S.ne_at(dep, c, gg), 256, k, idx,
    U32.is_lt(idx, S.ne_at(dep, c, gg)), {==}, ho,
    SP.cell256_add_nat(G.off_h2(c, gg), dep, k, hoff, hdep, hk),
    SP.cell256_add_256_nat(G.off_h2(c, gg), dep, hoff, hdep), hk)

def SP.cnt_disj_ne_pk(+dep: U32, +c: U32, +gg: U32, +idx: U32,
    +hdj: {SP.cnt_disj(dep, c, gg, idx) == True{} : Bool}) ->
  {U32.is_eq(S.pkcell(c, gg), idx) == False{} : Bool}:
  +r1 = Logic.Proof.and_true_r(
          SP.out_range(S.cnt_at(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), 256), idx),
          Bool.and(SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
            Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
              Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                       Bool.not(U32.is_eq(idx, S.sqcell(c, gg)))))), hdj)
  +r2 = Logic.Proof.and_true_r(
          SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
          Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
            Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                     Bool.not(U32.is_eq(idx, S.sqcell(c, gg))))), r1)
  +h = Logic.Proof.and_true_l(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
         Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                  Bool.not(U32.is_eq(idx, S.sqcell(c, gg)))), r2)
  SP.u32_is_eq_sym(idx, S.pkcell(c, gg), SP.not_true_false(U32.is_eq(idx, S.pkcell(c, gg)), h))

def SP.cnt_disj_ne_n3(+dep: U32, +c: U32, +gg: U32, +idx: U32,
    +hdj: {SP.cnt_disj(dep, c, gg, idx) == True{} : Bool}) ->
  {U32.is_eq(S.n3cell(c, gg), idx) == False{} : Bool}:
  +r1 = Logic.Proof.and_true_r(
          SP.out_range(S.cnt_at(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), 256), idx),
          Bool.and(SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
            Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
              Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                       Bool.not(U32.is_eq(idx, S.sqcell(c, gg)))))), hdj)
  +r2 = Logic.Proof.and_true_r(
          SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
          Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
            Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                     Bool.not(U32.is_eq(idx, S.sqcell(c, gg))))), r1)
  +r3 = Logic.Proof.and_true_r(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
          Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                   Bool.not(U32.is_eq(idx, S.sqcell(c, gg)))), r2)
  +h = Logic.Proof.and_true_l(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
         Bool.not(U32.is_eq(idx, S.sqcell(c, gg))), r3)
  SP.u32_is_eq_sym(idx, S.n3cell(c, gg), SP.not_true_false(U32.is_eq(idx, S.n3cell(c, gg)), h))

def SP.cnt_disj_ne_sq(+dep: U32, +c: U32, +gg: U32, +idx: U32,
    +hdj: {SP.cnt_disj(dep, c, gg, idx) == True{} : Bool}) ->
  {U32.is_eq(S.sqcell(c, gg), idx) == False{} : Bool}:
  +r1 = Logic.Proof.and_true_r(
          SP.out_range(S.cnt_at(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), 256), idx),
          Bool.and(SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
            Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
              Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                       Bool.not(U32.is_eq(idx, S.sqcell(c, gg)))))), hdj)
  +r2 = Logic.Proof.and_true_r(
          SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
          Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
            Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                     Bool.not(U32.is_eq(idx, S.sqcell(c, gg))))), r1)
  +r3 = Logic.Proof.and_true_r(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
          Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                   Bool.not(U32.is_eq(idx, S.sqcell(c, gg)))), r2)
  +h = Logic.Proof.and_true_r(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
         Bool.not(U32.is_eq(idx, S.sqcell(c, gg))), r3)
  SP.u32_is_eq_sym(idx, S.sqcell(c, gg), SP.not_true_false(U32.is_eq(idx, S.sqcell(c, gg)), h))

# Any cell strictly below `G.off_cnt(c, gg)` (all of `fb` and `sets`) satisfies `SP.cnt_disj`.
def SP.cnt_disj_of_lt_cnt(+dep: U32, +c: U32, +gg: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hlt: {Nat.is_lt(U32.to_nat(idx), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool}) ->
  {SP.cnt_disj(dep, c, gg, idx) == True{} : Bool}:
  +hcnt_lo : {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), 0))) == True{} : Bool} =
    SP.dfst(
      {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), 0))) == True{} : Bool},
      {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), 0)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
      SP.cnt_bounds(dep, c, gg, 0, hlay, hdep, {==}))
  +h_lt_cb : {U32.is_lt(idx, S.cnt_at(dep, c, gg)) == True{} : Bool} =
    SP.u32_lt_of_nat(idx, S.cnt_at(dep, c, gg),
      NatProof.Nat.is_lt_le_trans(U32.to_nat(idx), U32.to_nat(G.off_cnt(c, gg)),
        U32.to_nat(S.cnt_at(dep, c, gg)), hlt,
        NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_cnt(c, gg)),
          U32.to_nat(U32.add(S.cnt_at(dep, c, gg), 0)),
          U32.to_nat(S.cnt_at(dep, c, gg)),
          Equal.cong(U32, Nat, z => U32.to_nat(z),
            U32.add(S.cnt_at(dep, c, gg), 0), S.cnt_at(dep, c, gg),
            SP.u32_add_zero_r(S.cnt_at(dep, c, gg))), hcnt_lo)))
  +m1 = GL.GL.le_next(G.off_cnt(c, gg), U32.mul(G.depths(), 256), G.off_off(c, gg), GL.GL.off_cnt_nat(c, gg, hlay))
  +m2 = GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))
  +m3 = GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay))
  +h_cnt_h2 : {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_h1(c, gg)),
      U32.to_nat(G.off_h2(c, gg)),
      NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_off(c, gg)),
        U32.to_nat(G.off_h1(c, gg)), m1, m2), m3)
  +hne_lo : {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(U32.add(S.ne_at(dep, c, gg), 0))) == True{} : Bool} =
    SP.dfst(
      {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(U32.add(S.ne_at(dep, c, gg), 0))) == True{} : Bool},
      {Nat.is_lt(U32.to_nat(U32.add(S.ne_at(dep, c, gg), 0)), U32.to_nat(G.off_ent(c, gg))) == True{} : Bool},
      SP.ne_bounds(dep, c, gg, 0, hlay, hdep, {==}))
  +h_lt_nb : {U32.is_lt(idx, S.ne_at(dep, c, gg)) == True{} : Bool} =
    SP.u32_lt_of_nat(idx, S.ne_at(dep, c, gg),
      NatProof.Nat.is_lt_le_trans(U32.to_nat(idx), U32.to_nat(G.off_h2(c, gg)),
        U32.to_nat(S.ne_at(dep, c, gg)),
        NatProof.Nat.is_lt_le_trans(U32.to_nat(idx), U32.to_nat(G.off_cnt(c, gg)),
          U32.to_nat(G.off_h2(c, gg)), hlt, h_cnt_h2),
        NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_h2(c, gg)),
          U32.to_nat(U32.add(S.ne_at(dep, c, gg), 0)), U32.to_nat(S.ne_at(dep, c, gg)),
          Equal.cong(U32, Nat, z => U32.to_nat(z),
            U32.add(S.ne_at(dep, c, gg), 0), S.ne_at(dep, c, gg),
            SP.u32_add_zero_r(S.ne_at(dep, c, gg))), hne_lo)))
  +h_cnt_qgen : {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_qgen(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_h2(c, gg)),
      U32.to_nat(G.off_qgen(c, gg)), h_cnt_h2,
      NatProof.Nat.is_le_trans(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(G.off_ent(c, gg)),
        U32.to_nat(G.off_qgen(c, gg)),
        GL.GL.le_next(G.off_h2(c, gg), U32.mul(G.depths(), 256), G.off_ent(c, gg), GL.GL.off_h2_nat(c, gg, hlay)),
        NatProof.Nat.is_le_trans(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(G.off_plb(c, gg)),
          U32.to_nat(G.off_qgen(c, gg)),
          GL.GL.le_next(G.off_ent(c, gg), U32.mul(G.depths(), G.entn()), G.off_plb(c, gg), GL.GL.off_ent_nat(c, gg, hlay)),
          SP.off_ent_le_qgen(c, gg, hlay))))
  +hlt_qg : {Nat.is_lt(U32.to_nat(idx), U32.to_nat(G.off_qgen(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(idx), U32.to_nat(G.off_cnt(c, gg)),
      U32.to_nat(G.off_qgen(c, gg)), hlt, h_cnt_qgen)
  +hpk_lo = SP.dfst(
              {Nat.is_le(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(S.pkcell(c, gg))) == True{} : Bool},
              {Nat.is_lt(U32.to_nat(S.pkcell(c, gg)), U32.to_nat(G.off_prof(c, gg))) == True{} : Bool},
              SP.qgen600_bounds(c, gg, 0, hlay, {==}))
  +hn3_lo = SP.dfst(
              {Nat.is_le(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(S.n3cell(c, gg))) == True{} : Bool},
              {Nat.is_lt(U32.to_nat(S.n3cell(c, gg)), U32.to_nat(G.off_prof(c, gg))) == True{} : Bool},
              SP.qgen600_bounds(c, gg, 1, hlay, {==}))
  +hsq_lo = SP.dfst(
              {Nat.is_le(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(S.sqcell(c, gg))) == True{} : Bool},
              {Nat.is_lt(U32.to_nat(S.sqcell(c, gg)), U32.to_nat(G.off_prof(c, gg))) == True{} : Bool},
              SP.qgen600_bounds(c, gg, 11, hlay, {==}))
  +epk = SP.not_of_false(U32.is_eq(idx, S.pkcell(c, gg)),
           SP.ne_of_lt_le(idx, U32.to_nat(G.off_qgen(c, gg)), S.pkcell(c, gg), hlt_qg, hpk_lo))
  +en3 = SP.not_of_false(U32.is_eq(idx, S.n3cell(c, gg)),
           SP.ne_of_lt_le(idx, U32.to_nat(G.off_qgen(c, gg)), S.n3cell(c, gg), hlt_qg, hn3_lo))
  +esq = SP.not_of_false(U32.is_eq(idx, S.sqcell(c, gg)),
           SP.ne_of_lt_le(idx, U32.to_nat(G.off_qgen(c, gg)), S.sqcell(c, gg), hlt_qg, hsq_lo))
  +o1 : {SP.out_range(S.cnt_at(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), 256), idx) == True{} : Bool} =
    Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_le(U32.add(S.cnt_at(dep, c, gg), 256), idx)),
      U32.is_lt(idx, S.cnt_at(dep, c, gg)), True{}, h_lt_cb)
  +o2 : {SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx) == True{} : Bool} =
    Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_le(U32.add(S.ne_at(dep, c, gg), 256), idx)),
      U32.is_lt(idx, S.ne_at(dep, c, gg)), True{}, h_lt_nb)
  Logic.Proof.and_intro(
    SP.out_range(S.cnt_at(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), 256), idx),
    Bool.and(SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
      Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
        Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                 Bool.not(U32.is_eq(idx, S.sqcell(c, gg)))))), o1,
    Logic.Proof.and_intro(
      SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
      Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
        Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                 Bool.not(U32.is_eq(idx, S.sqcell(c, gg))))), o2,
      Logic.Proof.and_intro(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
        Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                 Bool.not(U32.is_eq(idx, S.sqcell(c, gg)))), epk,
        Logic.Proof.and_intro(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
          Bool.not(U32.is_eq(idx, S.sqcell(c, gg))), en3, esq))))

# ---------------------------------------------------------------------------
# Keepsake invariant `SP.cnt_inv` and Phase 9 / Phase 7 clear pass
# ---------------------------------------------------------------------------

def SP.ne_has_range(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +r: U32, rem: Nat, +j: Nat) -> Bool:
  match rem:
    case 0n:
      False{}
    case 1n+rp:
      Bool.or(U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)), r),
              SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j))

def SP.cnt_zero_outside_go(+m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +rem: Nat, +j: Nat, k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++kp:
      +r = U32.from_nat(kp)
      Bool.and(
        SP.cnt_zero_outside_go(m0, m, dep, c, gg, rem, j, kp),
        Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rem, j),
                U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)))

# Precondition / preserved invariant on the count region at depth `dep`:
#   - `lim = dirty(dep, c, gg) < 255`
#   - every `ne[dep][0..lim)` is `< 255`
#   - every `r < 255` not listed in `ne[dep][0..lim)` already has `cnt[dep][r] == 0`.
def SP.cnt_inv(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32) -> Bool:
  +lim = EV.EV.vget(m, S.dirty(dep, c, gg))
  Bool.and(U32.is_lt(lim, 255),
    Bool.and(SP.ne_lt_255(m, dep, c, gg, U32.to_nat(lim)),
             SP.cnt_zero_outside_go(m, m, dep, c, gg, U32.to_nat(lim), 0n, 255n)))

def SP.clear_cnt(rem: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: Nat) -> EV.EV.Tr:
  match rem:
    case 0n:
      m
    case 1n+rp:
      +r0 = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j))
      SP.clear_cnt(rp, m0, EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r0), 0),
        dep, c, gg, 1n+j)

def SP.clear_cnt_depth(rem: Nat, +d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: Nat, +hd: EV.EV.TDepth(d, m)) ->
  EV.EV.TDepth(d, SP.clear_cnt(rem, m0, m, dep, c, gg, j)):
  match rem:
    case 0n:
      hd
    case 1n+rp:
      +r0 = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j))
      SP.clear_cnt_depth(rp, d, m0, EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r0), 0),
        dep, c, gg, 1n+j, EV.EV.tdepth_vset(d, m, U32.add(S.cnt_at(dep, c, gg), r0), 0, hd))

def SP.clear_cnt_frame(rem: Nat, +d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +T: Nat, +j: Nat, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hjr: {Nat.is_le(Nat.add(j, rem), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +ho: {SP.out_range(S.cnt_at(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), 256), idx) == True{} : Bool}) ->
  {EV.EV.vget(SP.clear_cnt(rem, m0, m, dep, c, gg, j), idx) == EV.EV.vget(m, idx) : U32}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +r0 = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j))
      +hjlt : {Nat.is_lt(j, T) == True{} : Bool} =
        SP.nat_lt_of_succ_le(j, T,
          NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), T, SP.succ_le_add_succ(j, rp), hjr))
      +hr255 : {U32.is_lt(r0, 255) == True{} : Bool} = SP.ne_lt_255_at(m0, dep, c, gg, T, j, hlt255, hjlt)
      +hr256 : {U32.is_lt(r0, 256) == True{} : Bool} = SP.u32_lt_trans(r0, 255, 256, hr255, {==})
      +hne : {U32.is_eq(U32.add(S.cnt_at(dep, c, gg), r0), idx) == False{} : Bool} =
        SP.out_range_ne_b(S.cnt_at(dep, c, gg), 256, r0, idx,
          U32.is_lt(idx, S.cnt_at(dep, c, gg)), {==}, ho,
          SP.cell256_add_nat(G.off_cnt(c, gg), dep, r0, GL.GL.off_cnt_lt(c, gg, hlay), hdep, hr256),
          SP.cell256_add_256_nat(G.off_cnt(c, gg), dep, GL.GL.off_cnt_lt(c, gg, hlay), hdep), hr256)
      +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r0), 0)
      +hd1 = EV.EV.tdepth_vset(d, m, U32.add(S.cnt_at(dep, c, gg), r0), 0, hd)
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), T) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(T, Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      Equal.trans(U32,
        EV.EV.vget(SP.clear_cnt(rp, m0, m1, dep, c, gg, 1n+j), idx),
        EV.EV.vget(m1, idx), EV.EV.vget(m, idx),
        SP.clear_cnt_frame(rp, d, m0, m1, dep, c, gg, T, 1n+j, idx,
          hlay, hdlt, hfit, hdep, hjr2, hlt255, hd1, hzi, ho),
        EV.EV.vget_vset_diff(d, m, U32.add(S.cnt_at(dep, c, gg), r0), idx, 0,
          hd, hdlt, SP.cnt_zf(d, dep, c, gg, r0, hlay, hdlt, hfit, hdep, hr256), hzi, hne))

# One step of `cnt_zero_outside_go` when clearing `cnt[r0] = 0`.
def SP.czo_step_cell(+d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +rp: Nat, +j: Nat, +r: U32,
    eq: Bool, +eeq: {eq == U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)), r) : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hr0: {U32.is_lt(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)), 256) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hc: {Bool.or(SP.ne_has_range(m0, dep, c, gg, r, 1n+rp, j),
                  U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)) == True{} : Bool}) ->
  {Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j),
           U32.is_eq(EV.EV.vget(EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg),
                       EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j))), 0),
                     U32.add(S.cnt_at(dep, c, gg), r)), 0)) == True{} : Bool}:
  match eq:
    case True{}:
      +r0 = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j))
      +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r0), 0)
      +er : {r0 == r : U32} =
        Arr.Arr.u32_is_eq_true(r0, r, Equal.sym(Bool, True{}, U32.is_eq(r0, r), eeq))
      +ev : {EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)) == 0 : U32} =
        Equal.trans(U32, EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)),
          EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r0)), 0,
          Equal.cong(U32, U32, z => EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), z)),
            r, r0, Equal.sym(U32, r0, r, er)),
          EV.EV.vget_vset_same(d, m, U32.add(S.cnt_at(dep, c, gg), r0), 0, hd))
      +ez : {U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0) == True{} : Bool} =
        Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
          EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0, ev)
      Equal.trans(Bool,
        Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j),
                U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
        Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j), True{}), True{},
        Equal.cong(Bool, Bool, z => Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j), z),
          U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0), True{}, ez),
        SP.or_true_r(SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j)))
    case False{}:
      +r0 = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j))
      +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r0), 0)
      +hne : {U32.is_eq(r0, r) == False{} : Bool} = Equal.sym(Bool, False{}, U32.is_eq(r0, r), eeq)
      +hneq : {U32.is_eq(U32.add(S.cnt_at(dep, c, gg), r0), U32.add(S.cnt_at(dep, c, gg), r)) == False{} : Bool} =
        SP.cell256_ne_of_ne(G.off_cnt(c, gg), dep, r0, r, GL.GL.off_cnt_lt(c, gg, hlay), hdep, hr0, hr, hne)
      +ev : {EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r))
             == EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)) : U32} =
        EV.EV.vget_vset_diff(d, m, U32.add(S.cnt_at(dep, c, gg), r0),
          U32.add(S.cnt_at(dep, c, gg), r), 0, hd, hdlt,
          SP.cnt_zf(d, dep, c, gg, r0, hlay, hdlt, hfit, hdep, hr0),
          SP.cnt_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr), hneq)
      +h1 : {Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j),
                     U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)) == True{} : Bool} =
        Equal.trans(Bool,
          Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j),
                  U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
          Bool.or(Bool.or(U32.is_eq(r0, r), SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j)),
                  U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)), True{},
          Equal.cong(Bool, Bool,
            z => Bool.or(Bool.or(z, SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j)),
                   U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
            False{}, U32.is_eq(r0, r), eeq), hc)
      Equal.trans(Bool,
        Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j),
                U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
        Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j),
                U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)), True{},
        Equal.cong(U32, Bool,
          z => Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j), U32.is_eq(z, 0)),
          EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)),
          EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), ev), h1)

def SP.czo_step(+d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +rp: Nat, +j: Nat, k: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hr0: {U32.is_lt(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)), 256) == True{} : Bool},
    +hk: {Nat.is_le(k, U32.to_nat(256)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hczo: {SP.cnt_zero_outside_go(m0, m, dep, c, gg, 1n+rp, j, k) == True{} : Bool}) ->
  {SP.cnt_zero_outside_go(m0,
     EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg),
       EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j))), 0),
     dep, c, gg, rp, 1n+j, k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +r = U32.from_nat(kp)
      +hl = Logic.Proof.and_true_l(
              SP.cnt_zero_outside_go(m0, m, dep, c, gg, 1n+rp, j, kp),
              Bool.or(SP.ne_has_range(m0, dep, c, gg, r, 1n+rp, j),
                      U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)), hczo)
      +hr = Logic.Proof.and_true_r(
              SP.cnt_zero_outside_go(m0, m, dep, c, gg, 1n+rp, j, kp),
              Bool.or(SP.ne_has_range(m0, dep, c, gg, r, 1n+rp, j),
                      U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)), hczo)
      +hkp_lt : {Nat.is_lt(kp, U32.to_nat(256)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(kp, U32.to_nat(256), hk)
      +hkp_le : {Nat.is_le(kp, U32.to_nat(256)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(kp, U32.to_nat(256), hkp_lt)
      +hr_lt : {U32.is_lt(r, 256) == True{} : Bool} = SP.from_nat_lt_u32(9n, kp, 256, {==}, hkp_lt, {==})
      +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg),
              EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j))), 0)
      Logic.Proof.and_intro(
        SP.cnt_zero_outside_go(m0, m1, dep, c, gg, rp, 1n+j, kp),
        Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rp, 1n+j),
                U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
        SP.czo_step(d, m0, m, dep, c, gg, rp, j, kp, hlay, hdlt, hfit, hdep, hr0, hkp_le, hd, hl),
        SP.czo_step_cell(d, m0, m, dep, c, gg, rp, j, r,
          U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)), r), {==},
          hlay, hdlt, hfit, hdep, hr0, hr_lt, hd, hr))

def SP.clear_cnt_czo(rem: Nat, +d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +T: Nat, +j: Nat, +k: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hjr: {Nat.is_le(Nat.add(j, rem), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hk: {Nat.is_le(k, U32.to_nat(256)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hczo: {SP.cnt_zero_outside_go(m0, m, dep, c, gg, rem, j, k) == True{} : Bool}) ->
  {SP.cnt_zero_outside_go(m0, SP.clear_cnt(rem, m0, m, dep, c, gg, j),
     dep, c, gg, 0n, Nat.add(j, rem), k) == True{} : Bool}:
  match rem:
    case 0n:
      %Equal.sym(Nat, Nat.add(j, 0n), j, NatProof.NatPrf.add_zero(j)) :
        {SP.cnt_zero_outside_go(m0, m, dep, c, gg, 0n, _, k) == True{} : Bool}
      hczo
    case 1n++rp:
      +r0 = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j))
      +hjlt : {Nat.is_lt(j, T) == True{} : Bool} =
        SP.nat_lt_of_succ_le(j, T,
          NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), T, SP.succ_le_add_succ(j, rp), hjr))
      +hr0 : {U32.is_lt(r0, 256) == True{} : Bool} =
        SP.u32_lt_trans(r0, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, j, hlt255, hjlt), {==})
      +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r0), 0)
      +hd1 = EV.EV.tdepth_vset(d, m, U32.add(S.cnt_at(dep, c, gg), r0), 0, hd)
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), T) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(T, Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      +hczo1 = SP.czo_step(d, m0, m, dep, c, gg, rp, j, k, hlay, hdlt, hfit, hdep, hr0, hk, hd, hczo)
      %SP.add_succ_shift(j, rp) :
        {SP.cnt_zero_outside_go(m0, SP.clear_cnt(rp, m0, m1, dep, c, gg, 1n+j),
           dep, c, gg, 0n, _, k) == True{} : Bool}
      SP.clear_cnt_czo(rp, d, m0, m1, dep, c, gg, T, 1n+j, k,
        hlay, hdlt, hfit, hdep, hjr2, hlt255, hk, hd1, hczo1)

# Writing `dirty(dep, c, gg) = 0` preserves `cnt_zero_outside_go(..., k)` for `k <= 255`.
def SP.czo_vset_dirty(+d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +rem: Nat, +j: Nat, k: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {Nat.is_le(k, U32.to_nat(255)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hczo: {SP.cnt_zero_outside_go(m0, m, dep, c, gg, rem, j, k) == True{} : Bool}) ->
  {SP.cnt_zero_outside_go(m0, EV.EV.vset(m, S.dirty(dep, c, gg), 0),
     dep, c, gg, rem, j, k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +r = U32.from_nat(kp)
      +hl = Logic.Proof.and_true_l(
              SP.cnt_zero_outside_go(m0, m, dep, c, gg, rem, j, kp),
              Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rem, j),
                      U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)), hczo)
      +hr = Logic.Proof.and_true_r(
              SP.cnt_zero_outside_go(m0, m, dep, c, gg, rem, j, kp),
              Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rem, j),
                      U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)), hczo)
      +hkp_lt : {Nat.is_lt(kp, U32.to_nat(255)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(kp, U32.to_nat(255), hk)
      +hkp_le : {Nat.is_le(kp, U32.to_nat(255)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(kp, U32.to_nat(255), hkp_lt)
      +hr255 : {U32.is_lt(r, 255) == True{} : Bool} = SP.from_nat_lt_u32(9n, kp, 255, {==}, hkp_lt, {==})
      +hr256 : {U32.is_lt(r, 256) == True{} : Bool} = SP.u32_lt_trans(r, 255, 256, hr255, {==})
      +hne : {U32.is_eq(255, r) == False{} : Bool} =
        GL.GL.ne_idx_sym(255, r, SP.nat_lt_of_u32(r, 255, hr255))
      +hneq : {U32.is_eq(S.dirty(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), r)) == False{} : Bool} =
        SP.cell256_ne_of_ne(G.off_cnt(c, gg), dep, 255, r, GL.GL.off_cnt_lt(c, gg, hlay), hdep, {==}, hr256, hne)
      +m1 = EV.EV.vset(m, S.dirty(dep, c, gg), 0)
      +ev : {EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r))
             == EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)) : U32} =
        EV.EV.vget_vset_diff(d, m, S.dirty(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), r), 0,
          hd, hdlt, SP.cnt_zf(d, dep, c, gg, 255, hlay, hdlt, hfit, hdep, {==}),
          SP.cnt_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr256), hneq)
      +hr1 = Equal.trans(Bool,
               Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rem, j),
                       U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
               Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rem, j),
                       U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)), True{},
               Equal.cong(U32, Bool,
                 z => Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rem, j), U32.is_eq(z, 0)),
                 EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)),
                 EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), ev), hr)
      Logic.Proof.and_intro(
        SP.cnt_zero_outside_go(m0, m1, dep, c, gg, rem, j, kp),
        Bool.or(SP.ne_has_range(m0, dep, c, gg, r, rem, j),
                U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
        SP.czo_vset_dirty(d, m0, m, dep, c, gg, rem, j, kp, hlay, hdlt, hfit, hdep, hkp_le, hd, hl),
        hr1)

# Phase 7 reduction: `rem` steps of Phase 7 reduce `SP.cntv` to Phase 0 on `SP.clear_cnt`.
def SP.cntv_p7_run(rem: Nat, +d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +g: U32, +n: U32, +sb: U32, +skip: U32, +lim: U32,
    +f_after: Nat, +j: U32, +J: Nat, +v: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hlim255: {U32.is_lt(lim, 255) == True{} : Bool},
    +hrem_pos: {Nat.is_lt(0n, rem) == True{} : Bool},
    +hJrem: {Nat.add(J, rem) == U32.to_nat(lim) : Nat},
    +hj_nat: {U32.to_nat(j) == J : Nat},
    +hv: {v == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J)) : U32},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, U32.to_nat(lim)) == True{} : Bool},
    +hne: {SP.offs_agrees_ne(m0, m, dep, c, gg, U32.to_nat(lim)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m)) ->
  {SP.cntv(Nat.add(rem, f_after), 7, j, lim, g, 0, n, sb, skip, dep, c, gg,
     0, 0, 0, 0, 0, 0, 0, m, v)
   == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg,
        0, 0, 0, 0, 0, 0, 0,
        SP.clear_cnt(rem, m0, m, dep, c, gg, J),
        EV.EV.vget(SP.clear_cnt(rem, m0, m, dep, c, gg, J), sb)) : EV.EV.Tr}:
  match rem:
    case 0n:
      Empty.absurd(
        {SP.cntv(f_after, 7, j, lim, g, 0, n, sb, skip, dep, c, gg,
           0, 0, 0, 0, 0, 0, 0, m, v)
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg,
              0, 0, 0, 0, 0, 0, 0, m, EV.EV.vget(m, sb)) : EV.EV.Tr},
        NatProof.Nat.not_lt_zero(0n, hrem_pos))
    case 1n:
      +r0 = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J))
      +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r0), 0)
      +j2 = U32.inc(j)
      +hJ_lt : {Nat.is_lt(J, U32.to_nat(lim)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(J, U32.to_nat(lim),
          NatProof.Nat.is_le_eq_r(1n+J, Nat.add(J, 1n), U32.to_nat(lim),
            hJrem, SP.succ_le_add_succ(J, 0n)))
      +hj_lt30 : {U32.is_lt(j, 1073741824) == True{} : Bool} =
        SP.u32_lt_trans(j, lim, 1073741824,
          SP.u32_lt_of_nat(j, lim, SP.nat_lt_eq_l(J, U32.to_nat(j), U32.to_nat(lim),
            Equal.sym(Nat, U32.to_nat(j), J, hj_nat), hJ_lt)),
          SP.u32_lt_trans(lim, 255, 1073741824, hlim255, {==}))
      +hj2_nat : {U32.to_nat(j2) == 1n+J : Nat} =
        Equal.trans(Nat, U32.to_nat(j2), 1n+U32.to_nat(j), 1n+J,
          SP.u32_inc_nat_of_lt30(j, hj_lt30),
          Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(j), J, hj_nat))
      +hj2_lt31 : {U32.is_lt(j2, 2147483648) == True{} : Bool} =
        SP.u32_lt_of_nat(j2, 2147483648,
          SP.nat_lt_eq_l(1n+J, U32.to_nat(j2), U32.to_nat(2147483648),
            Equal.sym(Nat, U32.to_nat(j2), 1n+J, hj2_nat),
            NatProof.Nat.is_le_lt_trans(1n+J, U32.to_nat(lim), U32.to_nat(2147483648),
              SP.nat_succ_le_of_lt(J, U32.to_nat(lim), hJ_lt),
              SP.nat_lt_of_u32(lim, 2147483648, SP.u32_lt_trans(lim, 255, 2147483648, hlim255, {==})))))
      +hlim_lt31 : {U32.is_lt(lim, 2147483648) == True{} : Bool} =
        SP.u32_lt_trans(lim, 255, 2147483648, hlim255, {==})
      +nb = S.ne_at(dep, c, gg)
      +tb = U32.add(nb, j2)
      +e1J : {1n+J == U32.to_nat(lim) : Nat} =
        Equal.trans(Nat, 1n+J, Nat.add(J, 1n), U32.to_nat(lim),
          Equal.sym(Nat, Nat.add(J, 1n), 1n+J,
            Equal.trans(Nat, Nat.add(J, 1n), 1n+Nat.add(J, 0n), 1n+J,
              NatProof.NatPrf.add_succ(J, 0n),
              Equal.cong(Nat, Nat, z => 1n+z, Nat.add(J, 0n), J, NatProof.NatPrf.add_zero(J)))),
          hJrem)
      +ej2 : {j2 == lim : U32} =
        SP.u32_eq_of_to_nat_eq(j2, lim, Equal.trans(Nat, U32.to_nat(j2), 1n+J, U32.to_nat(lim), hj2_nat, e1J))
      +ege : {U32.is_ge(j2, lim) == True{} : Bool} =
        Equal.trans(Bool, U32.is_ge(j2, lim), U32.is_ge(lim, lim), True{},
          Equal.cong(U32, Bool, z => U32.is_ge(z, lim), j2, lim, ej2),
          SP.u32_ge_refl(lim))
      +elast : {U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)) == 1 : U32} =
        Equal.trans(U32, A.ge01(j2, lim), FA.FA.b01(U32.is_ge(j2, lim)), 1,
          FA.FA.ge01_eq(j2, lim, hj2_lt31, hlim_lt31),
          Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_ge(j2, lim), True{}, ege))
      +eph : {U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n))), 7) == 0 : U32} =
        Equal.cong(U32, U32, z => U32.mul(U32.sub(1, z), 7),
          U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), 1, elast)
      +eidx : {U32.add(tb, U32.mul(U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), U32.sub(sb, tb))) == sb : U32} =
        Equal.trans(U32,
          A.sel(U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), sb, tb),
          A.sel(1, sb, tb), sb,
          Equal.cong(U32, U32, z => A.sel(z, sb, tb),
            U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), 1, elast),
          FA.FA.sel_true(sb, tb))
      %Equal.sym(U32, v, r0, hv) :
        {SP.cntv(f_after, U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n))), 7),
           j2, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
           EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), _), 0),
           EV.EV.vget(EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), _), 0),
             U32.add(tb, U32.mul(U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), U32.sub(sb, tb)))))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg,
              0, 0, 0, 0, 0, 0, 0, m1, EV.EV.vget(m1, sb)) : EV.EV.Tr}
      %Equal.sym(U32, U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n))), 7), 0, eph) :
        {SP.cntv(f_after, _, j2, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
           m1, EV.EV.vget(m1,
             U32.add(tb, U32.mul(U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), U32.sub(sb, tb)))))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg,
              0, 0, 0, 0, 0, 0, 0, m1, EV.EV.vget(m1, sb)) : EV.EV.Tr}
      %Equal.sym(U32, j2, lim, ej2) :
        {SP.cntv(f_after, 0, _, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
           m1, EV.EV.vget(m1,
             U32.add(tb, U32.mul(U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), U32.sub(sb, tb)))))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg,
              0, 0, 0, 0, 0, 0, 0, m1, EV.EV.vget(m1, sb)) : EV.EV.Tr}
      %Equal.sym(U32,
         U32.add(tb, U32.mul(U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), U32.sub(sb, tb))),
         sb, eidx) :
        {SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
           m1, EV.EV.vget(m1, _))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg,
              0, 0, 0, 0, 0, 0, 0, m1, EV.EV.vget(m1, sb)) : EV.EV.Tr}
      {==}
    case 2n++rpp:
      +r0 = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), J))
      +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r0), 0)
      +j2 = U32.inc(j)
      +hJ_lt : {Nat.is_lt(J, U32.to_nat(lim)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(J, U32.to_nat(lim),
          NatProof.Nat.is_le_eq_r(1n+J, Nat.add(J, 2n+rpp), U32.to_nat(lim),
            hJrem, SP.succ_le_add_succ(J, 1n+rpp)))
      +hj_lt30 : {U32.is_lt(j, 1073741824) == True{} : Bool} =
        SP.u32_lt_trans(j, lim, 1073741824,
          SP.u32_lt_of_nat(j, lim, SP.nat_lt_eq_l(J, U32.to_nat(j), U32.to_nat(lim),
            Equal.sym(Nat, U32.to_nat(j), J, hj_nat), hJ_lt)),
          SP.u32_lt_trans(lim, 255, 1073741824, hlim255, {==}))
      +hj2_nat : {U32.to_nat(j2) == 1n+J : Nat} =
        Equal.trans(Nat, U32.to_nat(j2), 1n+U32.to_nat(j), 1n+J,
          SP.u32_inc_nat_of_lt30(j, hj_lt30),
          Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(j), J, hj_nat))
      +hj2_lt31 : {U32.is_lt(j2, 2147483648) == True{} : Bool} =
        SP.u32_lt_of_nat(j2, 2147483648,
          SP.nat_lt_eq_l(1n+J, U32.to_nat(j2), U32.to_nat(2147483648),
            Equal.sym(Nat, U32.to_nat(j2), 1n+J, hj2_nat),
            NatProof.Nat.is_le_lt_trans(1n+J, U32.to_nat(lim), U32.to_nat(2147483648),
              SP.nat_succ_le_of_lt(J, U32.to_nat(lim), hJ_lt),
              SP.nat_lt_of_u32(lim, 2147483648, SP.u32_lt_trans(lim, 255, 2147483648, hlim255, {==})))))
      +hlim_lt31 : {U32.is_lt(lim, 2147483648) == True{} : Bool} =
        SP.u32_lt_trans(lim, 255, 2147483648, hlim255, {==})
      +nb = S.ne_at(dep, c, gg)
      +tb = U32.add(nb, j2)
      +hJrem2 : {Nat.add(1n+J, 1n+rpp) == U32.to_nat(lim) : Nat} =
        Equal.trans(Nat, Nat.add(1n+J, 1n+rpp), Nat.add(J, 2n+rpp), U32.to_nat(lim),
          SP.add_succ_shift(J, 1n+rpp), hJrem)
      +hJ2_lt : {Nat.is_lt(1n+J, U32.to_nat(lim)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(1n+J, U32.to_nat(lim),
          NatProof.Nat.is_le_eq_r(2n+J, Nat.add(1n+J, 1n+rpp), U32.to_nat(lim),
            hJrem2, SP.succ_le_add_succ(1n+J, rpp)))
      +hlt_j2 : {U32.is_lt(j2, lim) == True{} : Bool} =
        SP.u32_lt_of_nat(j2, lim,
          SP.nat_lt_eq_l(1n+J, U32.to_nat(j2), U32.to_nat(lim),
            Equal.sym(Nat, U32.to_nat(j2), 1n+J, hj2_nat), hJ2_lt))
      +ege : {U32.is_ge(j2, lim) == False{} : Bool} = SP.u32_ge_false_of_lt(j2, lim, hlt_j2)
      +elast : {U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)) == 0 : U32} =
        Equal.trans(U32, A.ge01(j2, lim), FA.FA.b01(U32.is_ge(j2, lim)), 0,
          FA.FA.ge01_eq(j2, lim, hj2_lt31, hlim_lt31),
          Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_ge(j2, lim), False{}, ege))
      +eph : {U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n))), 7) == 7 : U32} =
        Equal.cong(U32, U32, z => U32.mul(U32.sub(1, z), 7),
          U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), 0, elast)
      +eidx : {U32.add(tb, U32.mul(U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), U32.sub(sb, tb))) == tb : U32} =
        Equal.trans(U32,
          A.sel(U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), sb, tb),
          A.sel(0, sb, tb), tb,
          Equal.cong(U32, U32, z => A.sel(z, sb, tb),
            U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), 0, elast),
          FA.FA.sel_false(sb, tb))
      +hr0_lt : {U32.is_lt(r0, 256) == True{} : Bool} =
        SP.u32_lt_trans(r0, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, U32.to_nat(lim), J, hlt255, hJ_lt), {==})
      +hd1 = EV.EV.tdepth_vset(d, m, U32.add(S.cnt_at(dep, c, gg), r0), 0, hd)
      +hne1 : {SP.offs_agrees_ne(m0, m1, dep, c, gg, U32.to_nat(lim)) == True{} : Bool} =
        SP.agrees_ne_vset_cnt(d, m0, m, dep, c, gg, r0, U32.to_nat(lim),
          hlay, hdlt, hfit, hdep, hr0_lt,
          NatProof.Nat.is_le_of_lt(U32.to_nat(lim), U32.to_nat(256),
            SP.nat_lt_of_u32(lim, 256, SP.u32_lt_trans(lim, 255, 256, hlim255, {==}))),
          hd, hne)
      +hJ2_256 : {Nat.is_lt(1n+J, U32.to_nat(256)) == True{} : Bool} =
        SP.nat_lt_trans(1n+J, U32.to_nat(lim), U32.to_nat(256), hJ2_lt,
          SP.nat_lt_of_u32(lim, 256, SP.u32_lt_trans(lim, 255, 256, hlim255, {==})))
      +ej2_fn : {j2 == U32.from_nat(1n+J) : U32} =
        SP.u32_eq_of_to_nat_eq(j2, U32.from_nat(1n+J),
          Equal.trans(Nat, U32.to_nat(j2), 1n+J, U32.to_nat(U32.from_nat(1n+J)),
            hj2_nat, Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+J)), 1n+J,
              SP.from_nat_to_nat_256(1n+J, hJ2_256))))
      +hv2 : {EV.EV.vget(m1, tb) == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), 1n+J)) : U32} =
        Equal.trans(U32, EV.EV.vget(m1, tb),
          EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), 1n+J)),
          EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), 1n+J)),
          Equal.cong(U32, U32, z => EV.EV.vget(m1, U32.add(nb, z)), j2, U32.from_nat(1n+J), ej2_fn),
          SP.offs_agrees_ne_at(m0, m1, dep, c, gg, U32.to_nat(lim), 1n+J, hne1, hJ2_lt))
      %Equal.sym(U32, v, r0, hv) :
        {SP.cntv(Nat.add(1n+rpp, f_after),
           U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n))), 7),
           j2, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
           EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), _), 0),
           EV.EV.vget(EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), _), 0),
             U32.add(tb, U32.mul(U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), U32.sub(sb, tb)))))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg,
              0, 0, 0, 0, 0, 0, 0,
              SP.clear_cnt(1n+rpp, m0, m1, dep, c, gg, 1n+J),
              EV.EV.vget(SP.clear_cnt(1n+rpp, m0, m1, dep, c, gg, 1n+J), sb)) : EV.EV.Tr}
      %Equal.sym(U32, U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n))), 7), 7, eph) :
        {SP.cntv(Nat.add(1n+rpp, f_after), _, j2, lim, g, 0, n, sb, skip, dep, c, gg,
           0, 0, 0, 0, 0, 0, 0, m1,
           EV.EV.vget(m1, U32.add(tb, U32.mul(U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), U32.sub(sb, tb)))))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg,
              0, 0, 0, 0, 0, 0, 0,
              SP.clear_cnt(1n+rpp, m0, m1, dep, c, gg, 1n+J),
              EV.EV.vget(SP.clear_cnt(1n+rpp, m0, m1, dep, c, gg, 1n+J), sb)) : EV.EV.Tr}
      %Equal.sym(U32,
         U32.add(tb, U32.mul(U32.sub(1, U32.shrn(U32.sub(j2, lim), 31n)), U32.sub(sb, tb))),
         tb, eidx) :
        {SP.cntv(Nat.add(1n+rpp, f_after), 7, j2, lim, g, 0, n, sb, skip, dep, c, gg,
           0, 0, 0, 0, 0, 0, 0, m1, EV.EV.vget(m1, _))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg,
              0, 0, 0, 0, 0, 0, 0,
              SP.clear_cnt(1n+rpp, m0, m1, dep, c, gg, 1n+J),
              EV.EV.vget(SP.clear_cnt(1n+rpp, m0, m1, dep, c, gg, 1n+J), sb)) : EV.EV.Tr}
      SP.cntv_p7_run(1n+rpp, d, m0, m1, dep, c, gg, g, n, sb, skip, lim,
        f_after, j2, 1n+J, EV.EV.vget(m1, tb),
        hlay, hdlt, hfit, hdep, hlim255, {==}, hJrem2, hj2_nat, hv2, hlt255, hne1, hd1)

# Phase 9 + Phase 7 combined: from `cntv_run`, clear the dirty cells and reach Phase 0
# with `m_clr = clear_cnt(to_nat(lim), m0, vset(m0, dirty, 0), dep, c, gg, 0n)`.
def SP.cnt_clr_view(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32) -> EV.EV.Tr:
  +lim = EV.EV.vget(m0, S.dirty(dep, c, gg))
  SP.clear_cnt(U32.to_nat(lim), m0, EV.EV.vset(m0, S.dirty(dep, c, gg), 0), dep, c, gg, 0n)

def SP.nat_is_lt_zero(+n: Nat) -> {Nat.is_lt(n, 0n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def SP.cntv_p9_to_p0_go(+d: Nat, +m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +g: U32, +n: U32, +sb: U32, +skip: U32, +f_after: Nat,
    +L: Nat, +eL: {U32.to_nat(EV.EV.vget(m0, S.dirty(dep, c, gg))) == L : Nat},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hlim255: {U32.is_lt(EV.EV.vget(m0, S.dirty(dep, c, gg)), 255) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, U32.to_nat(EV.EV.vget(m0, S.dirty(dep, c, gg)))) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0)) ->
  {SP.cntv(1n+Nat.add(L, f_after), 9, 0, 0, g, 0, n, sb, skip, dep, c, gg,
     0, 0, 0, 0, 0, 0, 0, m0, EV.EV.vget(m0, S.dirty(dep, c, gg)))
   == SP.cntv(f_after, 0, EV.EV.vget(m0, S.dirty(dep, c, gg)),
        EV.EV.vget(m0, S.dirty(dep, c, gg)), g, 0, n, sb, skip, dep, c, gg,
        0, 0, 0, 0, 0, 0, 0,
        SP.cnt_clr_view(m0, dep, c, gg),
        EV.EV.vget(SP.cnt_clr_view(m0, dep, c, gg), sb)) : EV.EV.Tr}:
  match L:
    case 0n:
      +lim = EV.EV.vget(m0, S.dirty(dep, c, gg))
      +m1 = EV.EV.vset(m0, S.dirty(dep, c, gg), 0)
      +nb0 = S.ne_at(dep, c, gg)
      +elim0 : {lim == 0 : U32} = SP.u32_eq_of_to_nat_eq(lim, 0, eL)
      +ez : {U32.shrn(U32.sub(lim, 1), 31n) == 1 : U32} =
        Equal.cong(U32, U32, z => U32.shrn(U32.sub(z, 1), 31n), lim, 0, elim0)
      +eph : {U32.mul(U32.sub(1, U32.shrn(U32.sub(lim, 1), 31n)), 7) == 0 : U32} =
        Equal.cong(U32, U32, z => U32.mul(U32.sub(1, z), 7),
          U32.shrn(U32.sub(lim, 1), 31n), 1, ez)
      +eidx : {U32.add(nb0, U32.mul(U32.shrn(U32.sub(lim, 1), 31n), U32.sub(sb, nb0))) == sb : U32} =
        Equal.trans(U32, A.sel(U32.shrn(U32.sub(lim, 1), 31n), sb, nb0),
          A.sel(1, sb, nb0), sb,
          Equal.cong(U32, U32, z => A.sel(z, sb, nb0), U32.shrn(U32.sub(lim, 1), 31n), 1, ez),
          FA.FA.sel_true(sb, nb0))
      +eclr : {SP.cnt_clr_view(m0, dep, c, gg) == m1 : EV.EV.Tr} =
        Equal.cong(Nat, EV.EV.Tr, z => SP.clear_cnt(z, m0, m1, dep, c, gg, 0n),
          U32.to_nat(lim), 0n, eL)
      %Equal.sym(U32, U32.mul(U32.sub(1, U32.shrn(U32.sub(lim, 1), 31n)), 7), 0, eph) :
        {SP.cntv(f_after, _, 0, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
           m1, EV.EV.vget(m1, U32.add(nb0, U32.mul(U32.shrn(U32.sub(lim, 1), 31n), U32.sub(sb, nb0)))))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
              SP.cnt_clr_view(m0, dep, c, gg), EV.EV.vget(SP.cnt_clr_view(m0, dep, c, gg), sb)) : EV.EV.Tr}
      %Equal.sym(U32, U32.add(nb0, U32.mul(U32.shrn(U32.sub(lim, 1), 31n), U32.sub(sb, nb0))), sb, eidx) :
        {SP.cntv(f_after, 0, 0, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
           m1, EV.EV.vget(m1, _))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
              SP.cnt_clr_view(m0, dep, c, gg), EV.EV.vget(SP.cnt_clr_view(m0, dep, c, gg), sb)) : EV.EV.Tr}
      %elim0 :
        {SP.cntv(f_after, 0, _, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
           m1, EV.EV.vget(m1, sb))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
              SP.cnt_clr_view(m0, dep, c, gg), EV.EV.vget(SP.cnt_clr_view(m0, dep, c, gg), sb)) : EV.EV.Tr}
      %eclr :
        {SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
           _, EV.EV.vget(_, sb))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
              SP.cnt_clr_view(m0, dep, c, gg), EV.EV.vget(SP.cnt_clr_view(m0, dep, c, gg), sb)) : EV.EV.Tr}
      {==}
    case 1n++Lp:
      +lim = EV.EV.vget(m0, S.dirty(dep, c, gg))
      +m1 = EV.EV.vset(m0, S.dirty(dep, c, gg), 0)
      +nb0 = S.ne_at(dep, c, gg)
      +hlim31 : {U32.is_lt(lim, 2147483648) == True{} : Bool} =
        SP.u32_lt_trans(lim, 255, 2147483648, hlim255, {==})
      +hlt1_f : {U32.is_lt(lim, 1) == False{} : Bool} =
        Equal.trans(Bool, U32.is_lt(lim, 1), Nat.is_lt(U32.to_nat(lim), 1n), False{},
          FU.FU.u32_is_lt_nat(lim, 1),
          Equal.trans(Bool, Nat.is_lt(U32.to_nat(lim), 1n), Nat.is_lt(1n+Lp, 1n), False{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n), U32.to_nat(lim), 1n+Lp, eL),
            SP.nat_is_lt_zero(Lp)))
      +ez : {U32.shrn(U32.sub(lim, 1), 31n) == 0 : U32} =
        Equal.trans(U32, A.lt01(lim, 1), FA.FA.b01(U32.is_lt(lim, 1)), 0,
          FA.FA.lt01_eq(lim, 1, hlim31, {==}),
          Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_lt(lim, 1), False{}, hlt1_f))
      +eph : {U32.mul(U32.sub(1, U32.shrn(U32.sub(lim, 1), 31n)), 7) == 7 : U32} =
        Equal.cong(U32, U32, z => U32.mul(U32.sub(1, z), 7),
          U32.shrn(U32.sub(lim, 1), 31n), 0, ez)
      +eidx : {U32.add(nb0, U32.mul(U32.shrn(U32.sub(lim, 1), 31n), U32.sub(sb, nb0))) == nb0 : U32} =
        Equal.trans(U32, A.sel(U32.shrn(U32.sub(lim, 1), 31n), sb, nb0),
          A.sel(0, sb, nb0), nb0,
          Equal.cong(U32, U32, z => A.sel(z, sb, nb0), U32.shrn(U32.sub(lim, 1), 31n), 0, ez),
          FA.FA.sel_false(sb, nb0))
      +hd1 = EV.EV.tdepth_vset(d, m0, S.dirty(dep, c, gg), 0, hd)
      +hne1 : {SP.offs_agrees_ne(m0, m1, dep, c, gg, U32.to_nat(lim)) == True{} : Bool} =
        SP.agrees_ne_vset_cnt(d, m0, m0, dep, c, gg, 255, U32.to_nat(lim),
          hlay, hdlt, hfit, hdep, {==},
          NatProof.Nat.is_le_of_lt(U32.to_nat(lim), U32.to_nat(256),
            SP.nat_lt_of_u32(lim, 256, SP.u32_lt_trans(lim, 255, 256, hlim255, {==}))),
          hd, SP.offs_agrees_ne_refl(m0, dep, c, gg, U32.to_nat(lim)))
      +h0lt : {Nat.is_lt(0n, U32.to_nat(lim)) == True{} : Bool} =
        Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat(lim), 1n+Lp, eL)
      +hv0 : {EV.EV.vget(m1, nb0) == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), 0n)) : U32} =
        Equal.trans(U32, EV.EV.vget(m1, nb0),
          EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), 0n)),
          EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), 0n)),
          Equal.cong(U32, U32, z => EV.EV.vget(m1, z), nb0, U32.add(nb0, 0),
            Equal.sym(U32, U32.add(nb0, 0), nb0, SP.u32_add_zero_r(nb0))),
          SP.offs_agrees_ne_at(m0, m1, dep, c, gg, U32.to_nat(lim), 0n, hne1, h0lt))
      +eclr : {SP.clear_cnt(1n+Lp, m0, m1, dep, c, gg, 0n) == SP.cnt_clr_view(m0, dep, c, gg) : EV.EV.Tr} =
        Equal.cong(Nat, EV.EV.Tr, z => SP.clear_cnt(z, m0, m1, dep, c, gg, 0n),
          1n+Lp, U32.to_nat(lim), Equal.sym(Nat, U32.to_nat(lim), 1n+Lp, eL))
      %Equal.sym(U32, U32.mul(U32.sub(1, U32.shrn(U32.sub(lim, 1), 31n)), 7), 7, eph) :
        {SP.cntv(Nat.add(1n+Lp, f_after), _, 0, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
           m1, EV.EV.vget(m1, U32.add(nb0, U32.mul(U32.shrn(U32.sub(lim, 1), 31n), U32.sub(sb, nb0)))))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
              SP.cnt_clr_view(m0, dep, c, gg), EV.EV.vget(SP.cnt_clr_view(m0, dep, c, gg), sb)) : EV.EV.Tr}
      %Equal.sym(U32, U32.add(nb0, U32.mul(U32.shrn(U32.sub(lim, 1), 31n), U32.sub(sb, nb0))), nb0, eidx) :
        {SP.cntv(Nat.add(1n+Lp, f_after), 7, 0, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
           m1, EV.EV.vget(m1, _))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
              SP.cnt_clr_view(m0, dep, c, gg), EV.EV.vget(SP.cnt_clr_view(m0, dep, c, gg), sb)) : EV.EV.Tr}
      %eclr :
        {SP.cntv(Nat.add(1n+Lp, f_after), 7, 0, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
           m1, EV.EV.vget(m1, nb0))
         == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, skip, dep, c, gg, 0, 0, 0, 0, 0, 0, 0,
              _, EV.EV.vget(_, sb)) : EV.EV.Tr}
      SP.cntv_p7_run(1n+Lp, d, m0, m1, dep, c, gg, g, n, sb, skip, lim, f_after,
        0, 0n, EV.EV.vget(m1, nb0), hlay, hdlt, hfit, hdep, hlim255, {==},
        Equal.sym(Nat, U32.to_nat(lim), 1n+Lp, eL), {==}, hv0, hlt255, hne1, hd1)

# Fuel arithmetic for `S.cnt`: when `dirty <= 9*n + 66` and `n < 65536`,
# `cnt_fuel(n) == 1 + L + f_after` with `3*n + 1 <= f_after`.
def SP.nat_add_sub_eq(+a: Nat, +b: Nat,
    +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({1n+Nat.add(ap, Nat.sub(0n, 1n+ap)) == 0n : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(ap, Nat.sub(bp, ap)), bp,
        SP.nat_add_sub_eq(ap, bp, h))

def SP.nat_le_sub_of_add_le(+a: Nat, +b: Nat, +c: Nat,
    +h: {Nat.is_le(Nat.add(a, b), c) == True{} : Bool}) ->
  {Nat.is_le(b, Nat.sub(c, a)) == True{} : Bool}:
  match a c:
    case 0n 0n:
      h
    case 0n 1n+cp:
      h
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(b, 0n) == True{} : Bool}, Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+cp:
      SP.nat_le_sub_of_add_le(ap, b, cp, h)

def SP.nat_add_mul_r(+a: Nat, +b: Nat, +n: Nat) ->
  {Nat.add(Nat.mul(n, a), Nat.mul(n, b)) == Nat.mul(n, Nat.add(a, b)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++np:
      +ih = SP.nat_add_mul_r(a, b, np)
      Equal.trans(Nat,
        Nat.add(Nat.add(a, Nat.mul(np, a)), Nat.add(b, Nat.mul(np, b))),
        Nat.add(Nat.add(a, b), Nat.add(Nat.mul(np, a), Nat.mul(np, b))),
        Nat.add(Nat.add(a, b), Nat.mul(np, Nat.add(a, b))),
        Equal.trans(Nat,
          Nat.add(Nat.add(a, Nat.mul(np, a)), Nat.add(b, Nat.mul(np, b))),
          Nat.add(a, Nat.add(Nat.mul(np, a), Nat.add(b, Nat.mul(np, b)))),
          Nat.add(Nat.add(a, b), Nat.add(Nat.mul(np, a), Nat.mul(np, b))),
          NatProof.NatPrf.add_assoc(a, Nat.mul(np, a), Nat.add(b, Nat.mul(np, b))),
          Equal.trans(Nat,
            Nat.add(a, Nat.add(Nat.mul(np, a), Nat.add(b, Nat.mul(np, b)))),
            Nat.add(a, Nat.add(b, Nat.add(Nat.mul(np, a), Nat.mul(np, b)))),
            Nat.add(Nat.add(a, b), Nat.add(Nat.mul(np, a), Nat.mul(np, b))),
            Equal.cong(Nat, Nat, z => Nat.add(a, z),
              Nat.add(Nat.mul(np, a), Nat.add(b, Nat.mul(np, b))),
              Nat.add(b, Nat.add(Nat.mul(np, a), Nat.mul(np, b))),
              Equal.trans(Nat,
                Nat.add(Nat.mul(np, a), Nat.add(b, Nat.mul(np, b))),
                Nat.add(Nat.add(Nat.mul(np, a), b), Nat.mul(np, b)),
                Nat.add(b, Nat.add(Nat.mul(np, a), Nat.mul(np, b))),
                Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(np, a), b), Nat.mul(np, b)),
                  Nat.add(Nat.mul(np, a), Nat.add(b, Nat.mul(np, b))),
                  NatProof.NatPrf.add_assoc(Nat.mul(np, a), b, Nat.mul(np, b))),
                Equal.trans(Nat,
                  Nat.add(Nat.add(Nat.mul(np, a), b), Nat.mul(np, b)),
                  Nat.add(Nat.add(b, Nat.mul(np, a)), Nat.mul(np, b)),
                  Nat.add(b, Nat.add(Nat.mul(np, a), Nat.mul(np, b))),
                  Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(np, b)),
                    Nat.add(Nat.mul(np, a), b), Nat.add(b, Nat.mul(np, a)),
                    NatProof.NatPrf.add_comm(Nat.mul(np, a), b)),
                  NatProof.NatPrf.add_assoc(b, Nat.mul(np, a), Nat.mul(np, b))))),
            Equal.sym(Nat, Nat.add(Nat.add(a, b), Nat.add(Nat.mul(np, a), Nat.mul(np, b))),
              Nat.add(a, Nat.add(b, Nat.add(Nat.mul(np, a), Nat.mul(np, b)))),
              NatProof.NatPrf.add_assoc(a, b, Nat.add(Nat.mul(np, a), Nat.mul(np, b)))))),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(a, b), z),
          Nat.add(Nat.mul(np, a), Nat.mul(np, b)), Nat.mul(np, Nat.add(a, b)), ih))

def SP.cnt_fuel_eq_12(+n: U32) ->
  {SP.cnt_fuel(n) == 1n+Nat.add(Nat.add(Nat.add(Nat.mul(9n, U32.to_nat(n)), 66n), 243n),
                                Nat.add(Nat.mul(3n, U32.to_nat(n)), 1n)) : Nat}:
  +N = U32.to_nat(n)
  +Y = Nat.add(Nat.mul(N, 8n), Nat.mul(N, 4n))
  +e1 : {Nat.add(Nat.add(Nat.mul(N, 8n), 68n), Nat.mul(N, 4n))
         == Nat.add(Nat.add(Nat.mul(N, 8n), Nat.mul(N, 4n)), 68n) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(Nat.mul(N, 8n), 68n), Nat.mul(N, 4n)),
      Nat.add(Nat.mul(N, 8n), Nat.add(68n, Nat.mul(N, 4n))),
      Nat.add(Nat.add(Nat.mul(N, 8n), Nat.mul(N, 4n)), 68n),
      NatProof.NatPrf.add_assoc(Nat.mul(N, 8n), 68n, Nat.mul(N, 4n)),
      Equal.trans(Nat,
        Nat.add(Nat.mul(N, 8n), Nat.add(68n, Nat.mul(N, 4n))),
        Nat.add(Nat.mul(N, 8n), Nat.add(Nat.mul(N, 4n), 68n)),
        Nat.add(Nat.add(Nat.mul(N, 8n), Nat.mul(N, 4n)), 68n),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(N, 8n), z),
          Nat.add(68n, Nat.mul(N, 4n)), Nat.add(Nat.mul(N, 4n), 68n),
          NatProof.NatPrf.add_comm(68n, Nat.mul(N, 4n))),
        Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(N, 8n), Nat.mul(N, 4n)), 68n),
          Nat.add(Nat.mul(N, 8n), Nat.add(Nat.mul(N, 4n), 68n)),
          NatProof.NatPrf.add_assoc(Nat.mul(N, 8n), Nat.mul(N, 4n), 68n))))
  +e1n : {SP.cnt_fuel(n) == Nat.add(Y, 311n) : Nat} =
    Equal.trans(Nat,
      SP.cnt_fuel(n),
      Nat.add(Nat.add(Y, 68n), 243n),
      Nat.add(Y, 311n),
      Equal.cong(Nat, Nat, z => Nat.add(z, 243n),
        Nat.add(Nat.add(Nat.mul(N, 8n), 68n), Nat.mul(N, 4n)),
        Nat.add(Y, 68n), e1),
      NatProof.NatPrf.add_assoc(Y, 68n, 243n))
  +e2 : {Nat.add(Nat.mul(N, 8n), Nat.mul(N, 4n)) == Nat.mul(12n, N) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(N, 8n), Nat.mul(N, 4n)), Nat.mul(N, 12n), Nat.mul(12n, N),
      SP.nat_add_mul_r(8n, 4n, N), CB.CB.mul_comm(N, 12n))
  +e3 : {Nat.add(Nat.mul(9n, N), Nat.mul(3n, N)) == Nat.mul(12n, N) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(9n, N), Nat.mul(3n, N)),
      Nat.add(Nat.mul(N, 9n), Nat.mul(N, 3n)), Nat.mul(12n, N),
      Equal.trans(Nat, Nat.add(Nat.mul(9n, N), Nat.mul(3n, N)),
        Nat.add(Nat.mul(N, 9n), Nat.mul(3n, N)), Nat.add(Nat.mul(N, 9n), Nat.mul(N, 3n)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(3n, N)), Nat.mul(9n, N), Nat.mul(N, 9n),
          CB.CB.mul_comm(9n, N)),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(N, 9n), z), Nat.mul(3n, N), Nat.mul(N, 3n),
          CB.CB.mul_comm(3n, N))),
      Equal.trans(Nat, Nat.add(Nat.mul(N, 9n), Nat.mul(N, 3n)), Nat.mul(N, 12n), Nat.mul(12n, N),
        SP.nat_add_mul_r(9n, 3n, N), CB.CB.mul_comm(N, 12n)))
  +e4 : {Nat.add(Nat.add(Nat.mul(9n, N), 66n), Nat.add(Nat.mul(3n, N), 1n))
         == Nat.add(Nat.mul(12n, N), 67n) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(Nat.mul(9n, N), 66n), Nat.add(Nat.mul(3n, N), 1n)),
      Nat.add(Nat.add(Nat.mul(9n, N), Nat.mul(3n, N)), 67n),
      Nat.add(Nat.mul(12n, N), 67n),
      Equal.trans(Nat,
        Nat.add(Nat.add(Nat.mul(9n, N), 66n), Nat.add(Nat.mul(3n, N), 1n)),
        Nat.add(Nat.mul(9n, N), Nat.add(66n, Nat.add(Nat.mul(3n, N), 1n))),
        Nat.add(Nat.add(Nat.mul(9n, N), Nat.mul(3n, N)), 67n),
        NatProof.NatPrf.add_assoc(Nat.mul(9n, N), 66n, Nat.add(Nat.mul(3n, N), 1n)),
        Equal.trans(Nat,
          Nat.add(Nat.mul(9n, N), Nat.add(66n, Nat.add(Nat.mul(3n, N), 1n))),
          Nat.add(Nat.mul(9n, N), Nat.add(Nat.mul(3n, N), 67n)),
          Nat.add(Nat.add(Nat.mul(9n, N), Nat.mul(3n, N)), 67n),
          Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(9n, N), z),
            Nat.add(66n, Nat.add(Nat.mul(3n, N), 1n)),
            Nat.add(Nat.mul(3n, N), 67n),
            Equal.trans(Nat,
              Nat.add(66n, Nat.add(Nat.mul(3n, N), 1n)),
              Nat.add(Nat.add(66n, Nat.mul(3n, N)), 1n),
              Nat.add(Nat.mul(3n, N), 67n),
              Equal.sym(Nat, Nat.add(Nat.add(66n, Nat.mul(3n, N)), 1n),
                Nat.add(66n, Nat.add(Nat.mul(3n, N), 1n)),
                NatProof.NatPrf.add_assoc(66n, Nat.mul(3n, N), 1n)),
              Equal.trans(Nat,
                Nat.add(Nat.add(66n, Nat.mul(3n, N)), 1n),
                Nat.add(Nat.add(Nat.mul(3n, N), 66n), 1n),
                Nat.add(Nat.mul(3n, N), 67n),
                Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
                  Nat.add(66n, Nat.mul(3n, N)), Nat.add(Nat.mul(3n, N), 66n),
                  NatProof.NatPrf.add_comm(66n, Nat.mul(3n, N))),
                NatProof.NatPrf.add_assoc(Nat.mul(3n, N), 66n, 1n)))),
          Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(9n, N), Nat.mul(3n, N)), 67n),
            Nat.add(Nat.mul(9n, N), Nat.add(Nat.mul(3n, N), 67n)),
            NatProof.NatPrf.add_assoc(Nat.mul(9n, N), Nat.mul(3n, N), 67n)))),
      Equal.cong(Nat, Nat, z => Nat.add(z, 67n),
        Nat.add(Nat.mul(9n, N), Nat.mul(3n, N)), Nat.mul(12n, N), e3))
  +e4n : {Nat.add(Nat.add(Nat.add(Nat.mul(9n, N), 66n), 243n), Nat.add(Nat.mul(3n, N), 1n))
          == Nat.add(Nat.mul(12n, N), 310n) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(Nat.add(Nat.mul(9n, N), 66n), 243n), Nat.add(Nat.mul(3n, N), 1n)),
      Nat.add(Nat.add(Nat.mul(9n, N), 66n), Nat.add(243n, Nat.add(Nat.mul(3n, N), 1n))),
      Nat.add(Nat.mul(12n, N), 310n),
      NatProof.NatPrf.add_assoc(Nat.add(Nat.mul(9n, N), 66n), 243n, Nat.add(Nat.mul(3n, N), 1n)),
      Equal.trans(Nat,
        Nat.add(Nat.add(Nat.mul(9n, N), 66n), Nat.add(243n, Nat.add(Nat.mul(3n, N), 1n))),
        Nat.add(Nat.add(Nat.mul(9n, N), 66n), Nat.add(Nat.add(Nat.mul(3n, N), 1n), 243n)),
        Nat.add(Nat.mul(12n, N), 310n),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Nat.mul(9n, N), 66n), z),
          Nat.add(243n, Nat.add(Nat.mul(3n, N), 1n)),
          Nat.add(Nat.add(Nat.mul(3n, N), 1n), 243n),
          NatProof.NatPrf.add_comm(243n, Nat.add(Nat.mul(3n, N), 1n))),
        Equal.trans(Nat,
          Nat.add(Nat.add(Nat.mul(9n, N), 66n), Nat.add(Nat.add(Nat.mul(3n, N), 1n), 243n)),
          Nat.add(Nat.add(Nat.add(Nat.mul(9n, N), 66n), Nat.add(Nat.mul(3n, N), 1n)), 243n),
          Nat.add(Nat.mul(12n, N), 310n),
          Equal.sym(Nat,
            Nat.add(Nat.add(Nat.add(Nat.mul(9n, N), 66n), Nat.add(Nat.mul(3n, N), 1n)), 243n),
            Nat.add(Nat.add(Nat.mul(9n, N), 66n), Nat.add(Nat.add(Nat.mul(3n, N), 1n), 243n)),
            NatProof.NatPrf.add_assoc(Nat.add(Nat.mul(9n, N), 66n), Nat.add(Nat.mul(3n, N), 1n), 243n)),
          Equal.trans(Nat,
            Nat.add(Nat.add(Nat.add(Nat.mul(9n, N), 66n), Nat.add(Nat.mul(3n, N), 1n)), 243n),
            Nat.add(Nat.add(Nat.mul(12n, N), 67n), 243n),
            Nat.add(Nat.mul(12n, N), 310n),
            Equal.cong(Nat, Nat, z => Nat.add(z, 243n),
              Nat.add(Nat.add(Nat.mul(9n, N), 66n), Nat.add(Nat.mul(3n, N), 1n)),
              Nat.add(Nat.mul(12n, N), 67n), e4),
            NatProof.NatPrf.add_assoc(Nat.mul(12n, N), 67n, 243n)))))
  Equal.trans(Nat, SP.cnt_fuel(n), Nat.add(Nat.mul(12n, N), 311n),
    1n+Nat.add(Nat.add(Nat.add(Nat.mul(9n, N), 66n), 243n), Nat.add(Nat.mul(3n, N), 1n)),
    Equal.trans(Nat, SP.cnt_fuel(n), Nat.add(Y, 311n), Nat.add(Nat.mul(12n, N), 311n),
      e1n,
      Equal.cong(Nat, Nat, z => Nat.add(z, 311n), Y, Nat.mul(12n, N), e2)),
    Equal.trans(Nat, Nat.add(Nat.mul(12n, N), 311n),
      1n+Nat.add(Nat.mul(12n, N), 310n),
      1n+Nat.add(Nat.add(Nat.add(Nat.mul(9n, N), 66n), 243n), Nat.add(Nat.mul(3n, N), 1n)),
      NatProof.NatPrf.add_succ(Nat.mul(12n, N), 310n),
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.mul(12n, N), 310n),
        Nat.add(Nat.add(Nat.add(Nat.mul(9n, N), 66n), 243n), Nat.add(Nat.mul(3n, N), 1n)),
        Equal.sym(Nat, Nat.add(Nat.add(Nat.add(Nat.mul(9n, N), 66n), 243n), Nat.add(Nat.mul(3n, N), 1n)),
          Nat.add(Nat.mul(12n, N), 310n), e4n))))

def SP.cnt_fuel_after(+n: U32, +lim: U32) -> Nat:
  Nat.sub(Nat.add(Nat.add(Nat.add(Nat.mul(9n, U32.to_nat(n)), 66n), 243n),
                  Nat.add(Nat.mul(3n, U32.to_nat(n)), 1n)),
          U32.to_nat(lim))

# The kept count from the previous scan is below 255 by `SP.cnt_inv`, which is
# below the room `9*n + 66 + 243` in the count fuel for every `n`.
def SP.dirty_bound(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +n: U32,
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(EV.EV.vget(m0, S.dirty(dep, c, gg))),
             Nat.add(Nat.add(Nat.mul(9n, U32.to_nat(n)), 66n), 243n)) == True{} : Bool}:
  +lim = EV.EV.vget(m0, S.dirty(dep, c, gg))
  +L = U32.to_nat(lim)
  +N = U32.to_nat(n)
  +A = Nat.add(Nat.mul(9n, N), 66n)
  +hlt255 : {U32.is_lt(lim, 255) == True{} : Bool} =
    Logic.Proof.and_true_l(U32.is_lt(lim, 255),
      Bool.and(SP.ne_lt_255(m0, dep, c, gg, L),
               SP.cnt_zero_outside_go(m0, m0, dep, c, gg, L, 0n, 255n)), hinv)
  +hL255 : {Nat.is_le(L, 255n) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(L, 255n, SP.nat_lt_of_u32(lim, 255, hlt255))
  +h255_309 : {Nat.is_le(255n, 309n) == True{} : Bool} = {==}
  +hL309 : {Nat.is_le(L, 309n) == True{} : Bool} =
    NatProof.Nat.is_le_trans(L, 255n, 309n, hL255, h255_309)
  +h309raw : {Nat.is_le(Nat.add(66n, 243n), Nat.add(A, 243n)) == True{} : Bool} =
    FT.FT.nat_add_le_add(66n, A, 243n, 243n,
      FT.FT.nat_le_add_r(Nat.mul(9n, N), 66n), NatProof.Nat.is_le_refl(243n))
  +h309 : {Nat.is_le(309n, Nat.add(A, 243n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(A, 243n), Nat.add(66n, 243n), 309n, {==}, h309raw)
  NatProof.Nat.is_le_trans(L, 309n, Nat.add(A, 243n), hL309, h309)

def SP.cnt_fuel_split(+n: U32, +lim: U32,
    +hlim: {Nat.is_le(U32.to_nat(lim), Nat.add(Nat.add(Nat.mul(9n, U32.to_nat(n)), 66n), 243n)) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {SP.cnt_fuel(n) == 1n+Nat.add(U32.to_nat(lim), SP.cnt_fuel_after(n, lim)) : Nat},
    {Nat.is_le(Nat.add(Nat.mul(3n, U32.to_nat(n)), 1n), SP.cnt_fuel_after(n, lim)) == True{} : Bool}>:
  +N = U32.to_nat(n)
  +L = U32.to_nat(lim)
  +A = Nat.add(Nat.mul(9n, N), 66n)
  +TT = Nat.add(Nat.add(A, 243n), Nat.add(Nat.mul(3n, N), 1n))
  +h_add_le : {Nat.is_le(Nat.add(L, Nat.add(Nat.mul(3n, N), 1n)), TT) == True{} : Bool} =
    NatProof.Nat.is_le_add_r(L, Nat.add(A, 243n), Nat.add(Nat.mul(3n, N), 1n), hlim)
  +hL_tot : {Nat.is_le(L, TT) == True{} : Bool} =
    NatProof.Nat.is_le_trans(L, Nat.add(A, 243n), TT, hlim,
      FT.FT.nat_le_add_l(Nat.add(A, 243n), Nat.add(Nat.mul(3n, N), 1n)))
  +eq_fuel : {SP.cnt_fuel(n) == 1n+Nat.add(L, SP.cnt_fuel_after(n, lim)) : Nat} =
    Equal.trans(Nat, SP.cnt_fuel(n), 1n+TT,
      1n+Nat.add(L, SP.cnt_fuel_after(n, lim)),
      SP.cnt_fuel_eq_12(n),
      Equal.cong(Nat, Nat, z => 1n+z, TT,
        Nat.add(L, SP.cnt_fuel_after(n, lim)),
        Equal.sym(Nat, Nat.add(L, SP.cnt_fuel_after(n, lim)), TT,
          SP.nat_add_sub_eq(L, TT, hL_tot))))
  +hle_after : {Nat.is_le(Nat.add(Nat.mul(3n, N), 1n), SP.cnt_fuel_after(n, lim)) == True{} : Bool} =
    SP.nat_le_sub_of_add_le(L, Nat.add(Nat.mul(3n, N), 1n), TT, h_add_le)
  Arr.DPair{eq_fuel, hle_after}

# ---------------------------------------------------------------------------
# Sub-block 1.2a: Prefix/slice helpers, `cnt_matches`, and Phase 0-1-2-3 steps
# ---------------------------------------------------------------------------

def SP.list_append_assoc(+xs: +List<U32>, +ys: +List<U32>, +zs: +List<U32>) ->
  {List.append(&2, U32, List.append(&2, U32, xs, ys), zs)
   == List.append(&2, U32, xs, List.append(&2, U32, ys, zs)) : +List<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(+List<U32>, +List<U32>, z => h <> z,
        List.append(&2, U32, List.append(&2, U32, t, ys), zs),
        List.append(&2, U32, t, List.append(&2, U32, ys, zs)),
        SP.list_append_assoc(t, ys, zs))

def SP.list_append_nil(+xs: +List<U32>) ->
  {List.append(&2, U32, xs, Nil{}) == xs : +List<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(+List<U32>, +List<U32>, z => h <> z,
        List.append(&2, U32, t, Nil{}), t, SP.list_append_nil(t))

def SP.cells_from_append(+a: Nat, +b: Nat, +m: EV.EV.Tr, +base: U32, +j: Nat) ->
  {SP.cells_from(m, base, Nat.add(a, b), j)
   == List.append(&2, U32, SP.cells_from(m, base, a, j),
        SP.cells_from(m, base, b, Nat.add(j, a))) : +List<U32>}:
  match a:
    case 0n:
      Equal.cong(Nat, +List<U32>, z => SP.cells_from(m, base, b, z),
        j, Nat.add(j, 0n), Equal.sym(Nat, Nat.add(j, 0n), j, NatProof.NatPrf.add_zero(j)))
    case 1n++ap:
      +ih = SP.cells_from_append(ap, b, m, base, 1n+j)
      +es : {Nat.add(1n+j, ap) == Nat.add(j, 1n+ap) : Nat} = SP.add_succ_shift(j, ap)
      Equal.cong(+List<U32>, +List<U32>, z => EV.EV.vget(m, EP.EP.at(base, j)) <> z,
        SP.cells_from(m, base, Nat.add(ap, b), 1n+j),
        List.append(&2, U32, SP.cells_from(m, base, ap, 1n+j),
          SP.cells_from(m, base, b, Nat.add(j, 1n+ap))),
        Equal.trans(+List<U32>,
          SP.cells_from(m, base, Nat.add(ap, b), 1n+j),
          List.append(&2, U32, SP.cells_from(m, base, ap, 1n+j),
            SP.cells_from(m, base, b, Nat.add(1n+j, ap))),
          List.append(&2, U32, SP.cells_from(m, base, ap, 1n+j),
            SP.cells_from(m, base, b, Nat.add(j, 1n+ap))), ih,
          Equal.cong(Nat, +List<U32>,
            z => List.append(&2, U32, SP.cells_from(m, base, ap, 1n+j),
                   SP.cells_from(m, base, b, z)),
            Nat.add(1n+j, ap), Nat.add(j, 1n+ap), es)))

def SP.map_fb_append(+m: EV.EV.Tr, +c: U32, +g: U32, +xs: +List<U32>, +ys: +List<U32>) ->
  {SP.map_fb(m, c, g, List.append(&2, U32, xs, ys))
   == List.append(&2, U32, SP.map_fb(m, c, g, xs), SP.map_fb(m, c, g, ys)) : +List<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(+List<U32>, +List<U32>, z => SP.fb_at(m, c, g, h) <> z,
        SP.map_fb(m, c, g, List.append(&2, U32, t, ys)),
        List.append(&2, U32, SP.map_fb(m, c, g, t), SP.map_fb(m, c, g, ys)),
        SP.map_fb_append(m, c, g, t, ys))

def SP.all_lt_append_l(+u: U32, +xs: +List<U32>, +ys: +List<U32>,
    +h: {SP.list_all_lt(u, List.append(&2, U32, xs, ys)) == True{} : Bool}) ->
  {SP.list_all_lt(u, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h1 = Logic.Proof.and_true_l(U32.is_lt(x, u),
              SP.list_all_lt(u, List.append(&2, U32, t, ys)), h)
      +h2 = Logic.Proof.and_true_r(U32.is_lt(x, u),
              SP.list_all_lt(u, List.append(&2, U32, t, ys)), h)
      Logic.Proof.and_intro(U32.is_lt(x, u), SP.list_all_lt(u, t),
        h1, SP.all_lt_append_l(u, t, ys, h2))

def SP.all_lt_append_r(+u: U32, +xs: +List<U32>, +ys: +List<U32>,
    +h: {SP.list_all_lt(u, List.append(&2, U32, xs, ys)) == True{} : Bool}) ->
  {SP.list_all_lt(u, ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +t}:
      +h2 = Logic.Proof.and_true_r(U32.is_lt(x, u),
              SP.list_all_lt(u, List.append(&2, U32, t, ys)), h)
      SP.all_lt_append_r(u, t, ys, h2)

def SP.len_cells_from(+k: Nat, +m: EV.EV.Tr, +base: U32, +j: Nat) ->
  {List.length(&2, U32, SP.cells_from(m, base, k, j)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, U32, SP.cells_from(m, base, kp, 1n+j)), kp,
        SP.len_cells_from(kp, m, base, 1n+j))

# Slice agreement predicates (Data-kinded Bool) for `sets` and `fb`.
def SP.agrees_slice(rem: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +base: U32, +j: Nat) -> Bool:
  match rem:
    case 0n:
      True{}
    case 1n+rp:
      Bool.and(
        U32.is_eq(EV.EV.vget(m, EP.EP.at(base, j)), EV.EV.vget(m0, EP.EP.at(base, j))),
        SP.agrees_slice(rp, m0, m, base, 1n+j))

def SP.agrees_slice_refl(rem: Nat, +m0: EV.EV.Tr, +base: U32, +j: Nat) ->
  {SP.agrees_slice(rem, m0, m0, base, j) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      Logic.Proof.and_intro(
        U32.is_eq(EV.EV.vget(m0, EP.EP.at(base, j)), EV.EV.vget(m0, EP.EP.at(base, j))),
        SP.agrees_slice(rp, m0, m0, base, 1n+j),
        Arr.Arr.u32_is_eq_refl(EV.EV.vget(m0, EP.EP.at(base, j))),
        SP.agrees_slice_refl(rp, m0, base, 1n+j))

def SP.agrees_fb_slice(rem: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +c: U32, +g: U32,
    +sb: U32, +j: Nat) -> Bool:
  match rem:
    case 0n:
      True{}
    case 1n+rp:
      +x = EV.EV.vget(m0, EP.EP.at(sb, j))
      +wid = U32.shrn(U32.add(U32.mul(g, c), x), 2n)
      Bool.and(
        U32.is_eq(EV.EV.vget(m, wid), EV.EV.vget(m0, wid)),
        SP.agrees_fb_slice(rp, m0, m, c, g, sb, 1n+j))

def SP.agrees_fb_slice_refl(rem: Nat, +m0: EV.EV.Tr, +c: U32, +g: U32,
    +sb: U32, +j: Nat) ->
  {SP.agrees_fb_slice(rem, m0, m0, c, g, sb, j) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +x = EV.EV.vget(m0, EP.EP.at(sb, j))
      +wid = U32.shrn(U32.add(U32.mul(g, c), x), 2n)
      Logic.Proof.and_intro(
        U32.is_eq(EV.EV.vget(m0, wid), EV.EV.vget(m0, wid)),
        SP.agrees_fb_slice(rp, m0, m0, c, g, sb, 1n+j),
        Arr.Arr.u32_is_eq_refl(EV.EV.vget(m0, wid)),
        SP.agrees_fb_slice_refl(rp, m0, c, g, sb, 1n+j))

# Index bound for `EP.at(sb, j)` when `sb < off_cnt`, `sb + n <= off_cnt`, `j < n < 65536`.
def SP.sb_at_lt_cnt(+c: U32, +gg: U32, +sb: U32, +n: U32, +j: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hj: {Nat.is_lt(j, U32.to_nat(n)) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(EP.EP.at(sb, j)), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool}:
  +hn65 : {U32.is_lt(n, 65536) == True{} : Bool} = SP.u32_le_lt_trans(n, c, 65536, hnle, hc)
  +hsb30 : {U32.is_lt(sb, 1073741824) == True{} : Bool} =
    SP.u32_lt_trans(sb, G.off_cnt(c, gg), 1073741824, hsb_lo, GL.GL.off_cnt_lt(c, gg, hlay))
  +hn30 : {U32.is_lt(n, 1073741824) == True{} : Bool} = SP.u32_lt_trans(n, 65536, 1073741824, hn65, {==})
  +hj65 : {Nat.is_lt(j, U32.to_nat(65536)) == True{} : Bool} =
    SP.nat_lt_trans(j, U32.to_nat(n), U32.to_nat(65536), hj, SP.nat_lt_of_u32(n, 65536, hn65))
  +efn : {U32.to_nat(U32.from_nat(j)) == j : Nat} =
    SP.u32_from_nat_to_nat(17n, j, 65536, {==}, hj65, {==})
  +hfn30 : {U32.is_lt(U32.from_nat(j), 1073741824) == True{} : Bool} =
    SP.u32_lt_trans(U32.from_nat(j), 65536, 1073741824,
      SP.from_nat_lt_u32(17n, j, 65536, {==}, hj65, {==}), {==})
  +ea1 : {U32.to_nat(EP.EP.at(sb, j)) == Nat.add(U32.to_nat(sb), j) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(sb, U32.from_nat(j))),
      Nat.add(U32.to_nat(sb), U32.to_nat(U32.from_nat(j))), Nat.add(U32.to_nat(sb), j),
      GL.GL.add_nat(sb, U32.from_nat(j), hsb30, hfn30),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(sb), z), U32.to_nat(U32.from_nat(j)), j, efn))
  +ea2 : {U32.to_nat(U32.add(sb, n)) == Nat.add(U32.to_nat(sb), U32.to_nat(n)) : Nat} =
    GL.GL.add_nat(sb, n, hsb30, hn30)
  +h1 : {Nat.is_lt(U32.to_nat(EP.EP.at(sb, j)), U32.to_nat(U32.add(sb, n))) == True{} : Bool} =
    SP.nat_lt_eq_r(U32.to_nat(EP.EP.at(sb, j)),
      Nat.add(U32.to_nat(sb), U32.to_nat(n)), U32.to_nat(U32.add(sb, n)),
      Equal.sym(Nat, U32.to_nat(U32.add(sb, n)), Nat.add(U32.to_nat(sb), U32.to_nat(n)), ea2),
      SP.nat_lt_eq_l(Nat.add(U32.to_nat(sb), j), U32.to_nat(EP.EP.at(sb, j)),
        Nat.add(U32.to_nat(sb), U32.to_nat(n)),
        Equal.sym(Nat, U32.to_nat(EP.EP.at(sb, j)), Nat.add(U32.to_nat(sb), j), ea1),
        FT.FT.nat_lt_add_l(j, U32.to_nat(n), U32.to_nat(sb), hj)))
  NatProof.Nat.is_lt_le_trans(U32.to_nat(EP.EP.at(sb, j)), U32.to_nat(U32.add(sb, n)),
    U32.to_nat(G.off_cnt(c, gg)), h1, SP.nat_le_of_u32(U32.add(sb, n), G.off_cnt(c, gg), hsb_hi))

# Any write at `widx >= off_cnt` preserves `agrees_slice` and `agrees_fb_slice`.
def SP.agrees_slice_vset_ge_cnt(rem: Nat, +d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +c: U32, +gg: U32, +sb: U32, +n: U32, +j: Nat, +widx: U32, +val: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hjr: {Nat.is_le(Nat.add(j, rem), U32.to_nat(n)) == True{} : Bool},
    +hzw: {Arr.Arr.u32_zero_from(d, widx) == True{} : Bool},
    +hwge: {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(widx)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +ha: {SP.agrees_slice(rem, m0, m, sb, j) == True{} : Bool}) ->
  {SP.agrees_slice(rem, m0, EV.EV.vset(m, widx, val), sb, j) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +h1 = Logic.Proof.and_true_l(
              U32.is_eq(EV.EV.vget(m, EP.EP.at(sb, j)), EV.EV.vget(m0, EP.EP.at(sb, j))),
              SP.agrees_slice(rp, m0, m, sb, 1n+j), ha)
      +h2 = Logic.Proof.and_true_r(
              U32.is_eq(EV.EV.vget(m, EP.EP.at(sb, j)), EV.EV.vget(m0, EP.EP.at(sb, j))),
              SP.agrees_slice(rp, m0, m, sb, 1n+j), ha)
      +hjlt : {Nat.is_lt(j, U32.to_nat(n)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(j, U32.to_nat(n),
          NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), U32.to_nat(n),
            SP.succ_le_add_succ(j, rp), hjr))
      +hlt : {Nat.is_lt(U32.to_nat(EP.EP.at(sb, j)), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool} =
        SP.sb_at_lt_cnt(c, gg, sb, n, j, hlay, hc, hnle, hsb_lo, hsb_hi, hjlt)
      +hzj : {Arr.Arr.u32_zero_from(d, EP.EP.at(sb, j)) == True{} : Bool} =
        SP.zf_of_lt_total(d, c, gg, EP.EP.at(sb, j), hdlt, hfit,
          NatProof.Nat.is_lt_le_trans(U32.to_nat(EP.EP.at(sb, j)),
            U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.total_size(c, gg)),
            hlt, SP.off_cnt_le_total(c, gg, hlay)))
      +hne : {U32.is_eq(widx, EP.EP.at(sb, j)) == False{} : Bool} =
        SP.ne_of_le_gt(widx, U32.to_nat(G.off_cnt(c, gg)), EP.EP.at(sb, j), hlt, hwge)
      +m1 = EV.EV.vset(m, widx, val)
      +ev : {EV.EV.vget(m1, EP.EP.at(sb, j)) == EV.EV.vget(m, EP.EP.at(sb, j)) : U32} =
        EV.EV.vget_vset_diff(d, m, widx, EP.EP.at(sb, j), val, hd, hdlt, hzw, hzj, hne)
      +h1p = Equal.trans(Bool,
               U32.is_eq(EV.EV.vget(m1, EP.EP.at(sb, j)), EV.EV.vget(m0, EP.EP.at(sb, j))),
               U32.is_eq(EV.EV.vget(m, EP.EP.at(sb, j)), EV.EV.vget(m0, EP.EP.at(sb, j))), True{},
               Equal.cong(U32, Bool, z => U32.is_eq(z, EV.EV.vget(m0, EP.EP.at(sb, j))),
                 EV.EV.vget(m1, EP.EP.at(sb, j)), EV.EV.vget(m, EP.EP.at(sb, j)), ev), h1)
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), U32.to_nat(n)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(U32.to_nat(n), Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      Logic.Proof.and_intro(
        U32.is_eq(EV.EV.vget(m1, EP.EP.at(sb, j)), EV.EV.vget(m0, EP.EP.at(sb, j))),
        SP.agrees_slice(rp, m0, m1, sb, 1n+j), h1p,
        SP.agrees_slice_vset_ge_cnt(rp, d, m0, m, c, gg, sb, n, 1n+j, widx, val,
          hlay, hdlt, hfit, hc, hnle, hsb_lo, hsb_hi, hjr2, hzw, hwge, hd, h2))

def SP.agrees_fb_slice_vset_ge_cnt(rem: Nat, +d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +c: U32, +gg: U32, +g: U32, +sb: U32, +j: Nat, +widx: U32, +val: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells_from(m0, sb, rem, j)) == True{} : Bool},
    +hzw: {Arr.Arr.u32_zero_from(d, widx) == True{} : Bool},
    +hwge: {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(widx)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +ha: {SP.agrees_fb_slice(rem, m0, m, c, g, sb, j) == True{} : Bool}) ->
  {SP.agrees_fb_slice(rem, m0, EV.EV.vset(m, widx, val), c, g, sb, j) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +x = EV.EV.vget(m0, EP.EP.at(sb, j))
      +wid = U32.shrn(U32.add(U32.mul(g, c), x), 2n)
      +hx : {U32.is_lt(x, c) == True{} : Bool} =
        Logic.Proof.and_true_l(U32.is_lt(x, c), SP.list_all_lt(c, SP.cells_from(m0, sb, rp, 1n+j)), hids)
      +hidst : {SP.list_all_lt(c, SP.cells_from(m0, sb, rp, 1n+j)) == True{} : Bool} =
        Logic.Proof.and_true_r(U32.is_lt(x, c), SP.list_all_lt(c, SP.cells_from(m0, sb, rp, 1n+j)), hids)
      +h1 = Logic.Proof.and_true_l(
              U32.is_eq(EV.EV.vget(m, wid), EV.EV.vget(m0, wid)),
              SP.agrees_fb_slice(rp, m0, m, c, g, sb, 1n+j), ha)
      +h2 = Logic.Proof.and_true_r(
              U32.is_eq(EV.EV.vget(m, wid), EV.EV.vget(m0, wid)),
              SP.agrees_fb_slice(rp, m0, m, c, g, sb, 1n+j), ha)
      +hlt_z1 = SP.fb_wid_lt_z1(c, gg, g, x, hlay, hc, hgg, hg, hx)
      +hz1_cnt : {Nat.is_le(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_sets(c, gg)),
          U32.to_nat(G.off_cnt(c, gg)), SP.off_z1_le_sets(c, gg, hlay), SP.off_sets_le_cnt(c, gg, hlay))
      +hlt_cnt : {Nat.is_lt(U32.to_nat(wid), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(U32.to_nat(wid), U32.to_nat(G.off_z1(c, gg)),
          U32.to_nat(G.off_cnt(c, gg)), hlt_z1, hz1_cnt)
      +hzwid : {Arr.Arr.u32_zero_from(d, wid) == True{} : Bool} =
        SP.zf_of_lt_total(d, c, gg, wid, hdlt, hfit,
          NatProof.Nat.is_lt_le_trans(U32.to_nat(wid), U32.to_nat(G.off_cnt(c, gg)),
            U32.to_nat(G.total_size(c, gg)), hlt_cnt, SP.off_cnt_le_total(c, gg, hlay)))
      +hne : {U32.is_eq(widx, wid) == False{} : Bool} =
        SP.ne_of_le_gt(widx, U32.to_nat(G.off_cnt(c, gg)), wid, hlt_cnt, hwge)
      +m1 = EV.EV.vset(m, widx, val)
      +ev : {EV.EV.vget(m1, wid) == EV.EV.vget(m, wid) : U32} =
        EV.EV.vget_vset_diff(d, m, widx, wid, val, hd, hdlt, hzw, hzwid, hne)
      +h1p = Equal.trans(Bool,
               U32.is_eq(EV.EV.vget(m1, wid), EV.EV.vget(m0, wid)),
               U32.is_eq(EV.EV.vget(m, wid), EV.EV.vget(m0, wid)), True{},
               Equal.cong(U32, Bool, z => U32.is_eq(z, EV.EV.vget(m0, wid)),
                 EV.EV.vget(m1, wid), EV.EV.vget(m, wid), ev), h1)
      Logic.Proof.and_intro(
        U32.is_eq(EV.EV.vget(m1, wid), EV.EV.vget(m0, wid)),
        SP.agrees_fb_slice(rp, m0, m1, c, g, sb, 1n+j), h1p,
        SP.agrees_fb_slice_vset_ge_cnt(rp, d, m0, m, c, gg, g, sb, 1n+j, widx, val,
          hlay, hdlt, hfit, hc, hgg, hg, hidst, hzw, hwge, hd, h2))

# Lift slice agreement across `clear_cnt`!
def SP.agrees_slice_clear(rem_clr: Nat, +d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +dep: U32, +c: U32, +gg: U32, +T: Nat, +jc: Nat,
    +sb: U32, +n: U32, +rem_s: Nat, +js: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hjs: {Nat.is_le(Nat.add(js, rem_s), U32.to_nat(n)) == True{} : Bool},
    +hjc: {Nat.is_le(Nat.add(jc, rem_clr), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +ha: {SP.agrees_slice(rem_s, m0, m, sb, js) == True{} : Bool}) ->
  {SP.agrees_slice(rem_s, m0, SP.clear_cnt(rem_clr, m0, m, dep, c, gg, jc), sb, js) == True{} : Bool}:
  match rem_clr:
    case 0n:
      ha
    case 1n++rp:
      +r0 = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), jc))
      +hjlt : {Nat.is_lt(jc, T) == True{} : Bool} =
        SP.nat_lt_of_succ_le(jc, T,
          NatProof.Nat.is_le_trans(1n+jc, Nat.add(jc, 1n+rp), T, SP.succ_le_add_succ(jc, rp), hjc))
      +hr0 : {U32.is_lt(r0, 256) == True{} : Bool} =
        SP.u32_lt_trans(r0, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, jc, hlt255, hjlt), {==})
      +hwge = SP.dfst(
                {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r0))) == True{} : Bool},
                {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r0)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
                SP.cnt_bounds(dep, c, gg, r0, hlay, hdep, hr0))
      +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r0), 0)
      +hd1 = EV.EV.tdepth_vset(d, m, U32.add(S.cnt_at(dep, c, gg), r0), 0, hd)
      +ha1 = SP.agrees_slice_vset_ge_cnt(rem_s, d, m0, m, c, gg, sb, n, js,
               U32.add(S.cnt_at(dep, c, gg), r0), 0, hlay, hdlt, hfit, hc, hnle, hsb_lo, hsb_hi, hjs,
               SP.cnt_zf(d, dep, c, gg, r0, hlay, hdlt, hfit, hdep, hr0), hwge, hd, ha)
      +hjc2 : {Nat.is_le(Nat.add(1n+jc, rp), T) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(T, Nat.add(jc, 1n+rp), Nat.add(1n+jc, rp),
          Equal.sym(Nat, Nat.add(1n+jc, rp), Nat.add(jc, 1n+rp), SP.add_succ_shift(jc, rp)), hjc)
      SP.agrees_slice_clear(rp, d, m0, m1, dep, c, gg, T, 1n+jc, sb, n, rem_s, js,
        hlay, hdlt, hfit, hdep, hc, hnle, hsb_lo, hsb_hi, hjs, hjc2, hlt255, hd1, ha1)

def SP.agrees_fb_slice_clear(rem_clr: Nat, +d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +dep: U32, +c: U32, +gg: U32, +T: Nat, +jc: Nat,
    +g: U32, +sb: U32, +rem_s: Nat, +js: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells_from(m0, sb, rem_s, js)) == True{} : Bool},
    +hjc: {Nat.is_le(Nat.add(jc, rem_clr), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +ha: {SP.agrees_fb_slice(rem_s, m0, m, c, g, sb, js) == True{} : Bool}) ->
  {SP.agrees_fb_slice(rem_s, m0, SP.clear_cnt(rem_clr, m0, m, dep, c, gg, jc), c, g, sb, js) == True{} : Bool}:
  match rem_clr:
    case 0n:
      ha
    case 1n++rp:
      +r0 = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), jc))
      +hjlt : {Nat.is_lt(jc, T) == True{} : Bool} =
        SP.nat_lt_of_succ_le(jc, T,
          NatProof.Nat.is_le_trans(1n+jc, Nat.add(jc, 1n+rp), T, SP.succ_le_add_succ(jc, rp), hjc))
      +hr0 : {U32.is_lt(r0, 256) == True{} : Bool} =
        SP.u32_lt_trans(r0, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, jc, hlt255, hjlt), {==})
      +hwge = SP.dfst(
                {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r0))) == True{} : Bool},
                {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r0)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
                SP.cnt_bounds(dep, c, gg, r0, hlay, hdep, hr0))
      +m1 = EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), r0), 0)
      +hd1 = EV.EV.tdepth_vset(d, m, U32.add(S.cnt_at(dep, c, gg), r0), 0, hd)
      +ha1 = SP.agrees_fb_slice_vset_ge_cnt(rem_s, d, m0, m, c, gg, g, sb, js,
               U32.add(S.cnt_at(dep, c, gg), r0), 0, hlay, hdlt, hfit, hc, hgg, hg, hids,
               SP.cnt_zf(d, dep, c, gg, r0, hlay, hdlt, hfit, hdep, hr0), hwge, hd, ha)
      +hjc2 : {Nat.is_le(Nat.add(1n+jc, rp), T) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(T, Nat.add(jc, 1n+rp), Nat.add(1n+jc, rp),
          Equal.sym(Nat, Nat.add(1n+jc, rp), Nat.add(jc, 1n+rp), SP.add_succ_shift(jc, rp)), hjc)
      SP.agrees_fb_slice_clear(rp, d, m0, m1, dep, c, gg, T, 1n+jc, g, sb, rem_s, js,
        hlay, hdlt, hfit, hdep, hc, hgg, hg, hids, hjc2, hlt255, hd1, ha1)

# `cnt_matches`: every `r < k` has `to_nat(cnt[dep][r]) == count_u32(r, R)`.
def SP.cnt_matches(k: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +R: +List<U32>) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++kp:
      +r = U32.from_nat(kp)
      Bool.and(
        SP.cnt_matches(kp, m, dep, c, gg, R),
        Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
                  SP.count_u32(r, R)))

def SP.cnt_matches_of_czo0(k: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: Nat,
    +hczo: {SP.cnt_zero_outside_go(m0, m, dep, c, gg, 0n, j, k) == True{} : Bool}) ->
  {SP.cnt_matches(k, m, dep, c, gg, Nil{}) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +r = U32.from_nat(kp)
      +hl = Logic.Proof.and_true_l(
              SP.cnt_zero_outside_go(m0, m, dep, c, gg, 0n, j, kp),
              U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0), hczo)
      +hr = Logic.Proof.and_true_r(
              SP.cnt_zero_outside_go(m0, m, dep, c, gg, 0n, j, kp),
              U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0), hczo)
      +ez : {EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)) == 0 : U32} =
        Arr.Arr.u32_is_eq_true(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0, hr)
      +en : {Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))), 0n) == True{} : Bool} =
        Equal.cong(U32, Bool, z => Nat.is_eq(U32.to_nat(z), 0n),
          EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0, ez)
      Logic.Proof.and_intro(
        SP.cnt_matches(kp, m, dep, c, gg, Nil{}),
        Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))), 0n),
        SP.cnt_matches_of_czo0(kp, m0, m, dep, c, gg, j, hl), en)

def SP.cnt_matches_at_step(+kp: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +R: +List<U32>, +r: U32,
    eq: Bool, +eeq: {eq == Nat.is_eq(U32.to_nat(r), kp) : Bool},
    +hkp256: {Nat.is_lt(kp, U32.to_nat(256)) == True{} : Bool},
    +hr_eq: {Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), U32.from_nat(kp)))),
                       SP.count_u32(U32.from_nat(kp), R)) == True{} : Bool},
    +hrlt: {Nat.is_lt(U32.to_nat(r), 1n+kp) == True{} : Bool},
    ih: {Nat.is_lt(U32.to_nat(r), kp) == True{} : Bool} ->
        {U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))) == SP.count_u32(r, R) : Nat}) ->
  {U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))) == SP.count_u32(r, R) : Nat}:
  match eq:
    case True{}:
      +er_nat : {U32.to_nat(r) == kp : Nat} =
        NatProof.NatPrf.is_eq_true(U32.to_nat(r), kp,
          Equal.sym(Bool, True{}, Nat.is_eq(U32.to_nat(r), kp), eeq))
      +er : {r == U32.from_nat(kp) : U32} =
        SP.u32_eq_of_to_nat_eq(r, U32.from_nat(kp),
          Equal.trans(Nat, U32.to_nat(r), kp, U32.to_nat(U32.from_nat(kp)), er_nat,
            Equal.sym(Nat, U32.to_nat(U32.from_nat(kp)), kp, SP.from_nat_to_nat_256(kp, hkp256))))
      %Equal.sym(U32, r, U32.from_nat(kp), er) :
        {U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), _))) == SP.count_u32(_, R) : Nat}
      NatProof.NatPrf.is_eq_true(
        U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), U32.from_nat(kp)))),
        SP.count_u32(U32.from_nat(kp), R), hr_eq)
    case False{}:
      +hlt : {Nat.is_lt(U32.to_nat(r), kp) == True{} : Bool} =
        SP.nat_lt_of_le_ne(U32.to_nat(r), kp,
          NatProof.Nat.is_le_of_lt_succ(U32.to_nat(r), kp, hrlt),
          Equal.sym(Bool, False{}, Nat.is_eq(U32.to_nat(r), kp), eeq))
      ih(hlt)

def SP.cnt_matches_at(k: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +R: +List<U32>, +r: U32,
    +hk256: {Nat.is_le(k, U32.to_nat(256)) == True{} : Bool},
    +hm: {SP.cnt_matches(k, m, dep, c, gg, R) == True{} : Bool},
    +hrlt: {Nat.is_lt(U32.to_nat(r), k) == True{} : Bool}) ->
  {U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))) == SP.count_u32(r, R) : Nat}:
  match k:
    case 0n:
      Empty.absurd(
        {U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))) == SP.count_u32(r, R) : Nat},
        NatProof.Nat.not_lt_zero(U32.to_nat(r), hrlt))
    case 1n++kp:
      +hl = Logic.Proof.and_true_l(
              SP.cnt_matches(kp, m, dep, c, gg, R),
              Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), U32.from_nat(kp)))),
                        SP.count_u32(U32.from_nat(kp), R)), hm)
      +hr = Logic.Proof.and_true_r(
              SP.cnt_matches(kp, m, dep, c, gg, R),
              Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), U32.from_nat(kp)))),
                        SP.count_u32(U32.from_nat(kp), R)), hm)
      +hkp_lt : {Nat.is_lt(kp, U32.to_nat(256)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(kp, U32.to_nat(256), hk256)
      +hkp_le : {Nat.is_le(kp, U32.to_nat(256)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(kp, U32.to_nat(256), hkp_lt)
      SP.cnt_matches_at_step(kp, m, dep, c, gg, R, r, Nat.is_eq(U32.to_nat(r), kp), {==},
        hkp_lt, hr, hrlt,
        hlt => SP.cnt_matches_at(kp, m, dep, c, gg, R, r, hkp_le, hl, hlt))

# Updating `cnt_matches` on one Phase-2 write pair: `cnt[fb] <- inc(old)` and `ne[ne_off] <- fb`.
def SP.cnt_matches_step_cell(+d: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +R: +List<U32>, +fb: U32, +old: U32, +ne_off: U32, +r: U32,
    eq: Bool, +eeq: {eq == U32.is_eq(fb, r) : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hfb: {U32.is_lt(fb, 255) == True{} : Bool},
    +hne_off: {U32.is_lt(ne_off, 256) == True{} : Bool},
    +hr: {U32.is_lt(r, 255) == True{} : Bool},
    +hold30: {U32.is_lt(old, 1073741824) == True{} : Bool},
    +hold_eq: {old == EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), fb)) : U32},
    +hd: EV.EV.TDepth(d, m),
    +hmr: {Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
                     SP.count_u32(r, R)) == True{} : Bool}) ->
  {Nat.is_eq(U32.to_nat(EV.EV.vget(
     EV.EV.vset(EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), fb), U32.inc(old)),
       U32.add(S.ne_at(dep, c, gg), ne_off), fb),
     U32.add(S.cnt_at(dep, c, gg), r))),
     SP.count_u32(r, SP.snoc_u32(R, fb))) == True{} : Bool}:
  match eq:
    case True{}:
      +cb = S.cnt_at(dep, c, gg)
      +nb = S.ne_at(dep, c, gg)
      +m3 = EV.EV.vset(m, U32.add(cb, fb), U32.inc(old))
      +m4 = EV.EV.vset(m3, U32.add(nb, ne_off), fb)
      +hd3 = EV.EV.tdepth_vset(d, m, U32.add(cb, fb), U32.inc(old), hd)
      +hr256 = SP.u32_lt_trans(r, 255, 256, hr, {==})
      +er : {fb == r : U32} =
        Arr.Arr.u32_is_eq_true(fb, r, Equal.sym(Bool, True{}, U32.is_eq(fb, r), eeq))
      +ev4 : {EV.EV.vget(m4, U32.add(cb, r)) == U32.inc(old) : U32} =
        Equal.trans(U32, EV.EV.vget(m4, U32.add(cb, r)), EV.EV.vget(m3, U32.add(cb, r)), U32.inc(old),
          EV.EV.vget_vset_diff(d, m3, U32.add(nb, ne_off), U32.add(cb, r), fb, hd3, hdlt,
            SP.ne_zf(d, dep, c, gg, ne_off, hlay, hdlt, hfit, hdep, hne_off),
            SP.cnt_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr256),
            SP.u32_is_eq_sym(U32.add(cb, r), U32.add(nb, ne_off),
              SP.cnt_ne_ne(dep, c, gg, r, ne_off, hlay, hdep, hr256, hne_off))),
          Equal.trans(U32, EV.EV.vget(m3, U32.add(cb, r)), EV.EV.vget(m3, U32.add(cb, fb)), U32.inc(old),
            Equal.cong(U32, U32, z => EV.EV.vget(m3, U32.add(cb, z)), r, fb, Equal.sym(U32, fb, r, er)),
            EV.EV.vget_vset_same(d, m, U32.add(cb, fb), U32.inc(old), hd)))
      +ec_old : {U32.to_nat(old) == SP.count_u32(r, R) : Nat} =
        Equal.trans(Nat, U32.to_nat(old), U32.to_nat(EV.EV.vget(m, U32.add(cb, r))), SP.count_u32(r, R),
          Equal.cong(U32, Nat, z => U32.to_nat(z), old, EV.EV.vget(m, U32.add(cb, r)),
            Equal.trans(U32, old, EV.EV.vget(m, U32.add(cb, fb)), EV.EV.vget(m, U32.add(cb, r)),
              hold_eq, Equal.cong(U32, U32, z => EV.EV.vget(m, U32.add(cb, z)), fb, r, er))),
          NatProof.NatPrf.is_eq_true(U32.to_nat(EV.EV.vget(m, U32.add(cb, r))), SP.count_u32(r, R), hmr))
      +elhs : {U32.to_nat(EV.EV.vget(m4, U32.add(cb, r))) == 1n+SP.count_u32(r, R) : Nat} =
        Equal.trans(Nat, U32.to_nat(EV.EV.vget(m4, U32.add(cb, r))), U32.to_nat(U32.inc(old)),
          1n+SP.count_u32(r, R),
          Equal.cong(U32, Nat, z => U32.to_nat(z), EV.EV.vget(m4, U32.add(cb, r)), U32.inc(old), ev4),
          Equal.trans(Nat, U32.to_nat(U32.inc(old)), 1n+U32.to_nat(old), 1n+SP.count_u32(r, R),
            SP.u32_inc_nat_of_lt30(old, hold30),
            Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(old), SP.count_u32(r, R), ec_old)))
      +erhs : {SP.count_u32(r, SP.snoc_u32(R, fb)) == 1n+SP.count_u32(r, R) : Nat} =
        Equal.trans(Nat, SP.count_u32(r, SP.snoc_u32(R, fb)),
          SP.inc_if(U32.is_eq(fb, r), SP.count_u32(r, R)), 1n+SP.count_u32(r, R),
          SP.count_snoc(r, R, fb),
          Equal.cong(Bool, Nat, z => SP.inc_if(z, SP.count_u32(r, R)),
            U32.is_eq(fb, r), True{}, Equal.sym(Bool, True{}, U32.is_eq(fb, r), eeq)))
      +efin : {U32.to_nat(EV.EV.vget(m4, U32.add(cb, r))) == SP.count_u32(r, SP.snoc_u32(R, fb)) : Nat} =
        Equal.trans(Nat, U32.to_nat(EV.EV.vget(m4, U32.add(cb, r))), 1n+SP.count_u32(r, R),
          SP.count_u32(r, SP.snoc_u32(R, fb)), elhs,
          Equal.sym(Nat, SP.count_u32(r, SP.snoc_u32(R, fb)), 1n+SP.count_u32(r, R), erhs))
      Equal.trans(Bool,
        Nat.is_eq(U32.to_nat(EV.EV.vget(m4, U32.add(cb, r))), SP.count_u32(r, SP.snoc_u32(R, fb))),
        Nat.is_eq(SP.count_u32(r, SP.snoc_u32(R, fb)), SP.count_u32(r, SP.snoc_u32(R, fb))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, SP.count_u32(r, SP.snoc_u32(R, fb))),
          U32.to_nat(EV.EV.vget(m4, U32.add(cb, r))), SP.count_u32(r, SP.snoc_u32(R, fb)), efin),
        NatProof.NatPrf.is_eq_refl(SP.count_u32(r, SP.snoc_u32(R, fb))))
    case False{}:
      +cb = S.cnt_at(dep, c, gg)
      +nb = S.ne_at(dep, c, gg)
      +m3 = EV.EV.vset(m, U32.add(cb, fb), U32.inc(old))
      +m4 = EV.EV.vset(m3, U32.add(nb, ne_off), fb)
      +hd3 = EV.EV.tdepth_vset(d, m, U32.add(cb, fb), U32.inc(old), hd)
      +hfb256 = SP.u32_lt_trans(fb, 255, 256, hfb, {==})
      +hr256 = SP.u32_lt_trans(r, 255, 256, hr, {==})
      +hne : {U32.is_eq(fb, r) == False{} : Bool} = Equal.sym(Bool, False{}, U32.is_eq(fb, r), eeq)
      +ev4 : {EV.EV.vget(m4, U32.add(cb, r)) == EV.EV.vget(m, U32.add(cb, r)) : U32} =
        Equal.trans(U32, EV.EV.vget(m4, U32.add(cb, r)), EV.EV.vget(m3, U32.add(cb, r)),
          EV.EV.vget(m, U32.add(cb, r)),
          EV.EV.vget_vset_diff(d, m3, U32.add(nb, ne_off), U32.add(cb, r), fb, hd3, hdlt,
            SP.ne_zf(d, dep, c, gg, ne_off, hlay, hdlt, hfit, hdep, hne_off),
            SP.cnt_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr256),
            SP.u32_is_eq_sym(U32.add(cb, r), U32.add(nb, ne_off),
              SP.cnt_ne_ne(dep, c, gg, r, ne_off, hlay, hdep, hr256, hne_off))),
          EV.EV.vget_vset_diff(d, m, U32.add(cb, fb), U32.add(cb, r), U32.inc(old), hd, hdlt,
            SP.cnt_zf(d, dep, c, gg, fb, hlay, hdlt, hfit, hdep, hfb256),
            SP.cnt_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr256),
            SP.cell256_ne_of_ne(G.off_cnt(c, gg), dep, fb, r,
              GL.GL.off_cnt_lt(c, gg, hlay), hdep, hfb256, hr256, hne)))
      +erhs : {SP.count_u32(r, SP.snoc_u32(R, fb)) == SP.count_u32(r, R) : Nat} =
        Equal.trans(Nat, SP.count_u32(r, SP.snoc_u32(R, fb)),
          SP.inc_if(U32.is_eq(fb, r), SP.count_u32(r, R)), SP.count_u32(r, R),
          SP.count_snoc(r, R, fb),
          Equal.cong(Bool, Nat, z => SP.inc_if(z, SP.count_u32(r, R)), U32.is_eq(fb, r), False{}, hne))
      Equal.trans(Bool,
        Nat.is_eq(U32.to_nat(EV.EV.vget(m4, U32.add(cb, r))), SP.count_u32(r, SP.snoc_u32(R, fb))),
        Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(cb, r))), SP.count_u32(r, R)), True{},
        Equal.trans(Bool,
          Nat.is_eq(U32.to_nat(EV.EV.vget(m4, U32.add(cb, r))), SP.count_u32(r, SP.snoc_u32(R, fb))),
          Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(cb, r))), SP.count_u32(r, SP.snoc_u32(R, fb))),
          Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(cb, r))), SP.count_u32(r, R)),
          Equal.cong(U32, Bool, z => Nat.is_eq(U32.to_nat(z), SP.count_u32(r, SP.snoc_u32(R, fb))),
            EV.EV.vget(m4, U32.add(cb, r)), EV.EV.vget(m, U32.add(cb, r)), ev4),
          Equal.cong(Nat, Bool, z => Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(cb, r))), z),
            SP.count_u32(r, SP.snoc_u32(R, fb)), SP.count_u32(r, R), erhs)), hmr)

def SP.cnt_matches_step(k: Nat, +d: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +R: +List<U32>, +fb: U32, +old: U32, +ne_off: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {Nat.is_le(k, U32.to_nat(255)) == True{} : Bool},
    +hfb: {U32.is_lt(fb, 255) == True{} : Bool},
    +hne_off: {U32.is_lt(ne_off, 256) == True{} : Bool},
    +hold30: {U32.is_lt(old, 1073741824) == True{} : Bool},
    +hold_eq: {old == EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), fb)) : U32},
    +hd: EV.EV.TDepth(d, m),
    +hm: {SP.cnt_matches(k, m, dep, c, gg, R) == True{} : Bool}) ->
  {SP.cnt_matches(k,
     EV.EV.vset(EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), fb), U32.inc(old)),
       U32.add(S.ne_at(dep, c, gg), ne_off), fb),
     dep, c, gg, SP.snoc_u32(R, fb)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +r = U32.from_nat(kp)
      +hl = Logic.Proof.and_true_l(
              SP.cnt_matches(kp, m, dep, c, gg, R),
              Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
                        SP.count_u32(r, R)), hm)
      +hr = Logic.Proof.and_true_r(
              SP.cnt_matches(kp, m, dep, c, gg, R),
              Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
                        SP.count_u32(r, R)), hm)
      +hkp_lt : {Nat.is_lt(kp, U32.to_nat(255)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(kp, U32.to_nat(255), hk)
      +hkp_le : {Nat.is_le(kp, U32.to_nat(255)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(kp, U32.to_nat(255), hkp_lt)
      +hr255 : {U32.is_lt(r, 255) == True{} : Bool} = SP.from_nat_lt_u32(9n, kp, 255, {==}, hkp_lt, {==})
      +m4 = EV.EV.vset(EV.EV.vset(m, U32.add(S.cnt_at(dep, c, gg), fb), U32.inc(old)),
              U32.add(S.ne_at(dep, c, gg), ne_off), fb)
      Logic.Proof.and_intro(
        SP.cnt_matches(kp, m4, dep, c, gg, SP.snoc_u32(R, fb)),
        Nat.is_eq(U32.to_nat(EV.EV.vget(m4, U32.add(S.cnt_at(dep, c, gg), r))),
                  SP.count_u32(r, SP.snoc_u32(R, fb))),
        SP.cnt_matches_step(kp, d, m, dep, c, gg, R, fb, old, ne_off,
          hlay, hdlt, hfit, hdep, hkp_le, hfb, hne_off, hold30, hold_eq, hd, hl),
        SP.cnt_matches_step_cell(d, m, dep, c, gg, R, fb, old, ne_off, r, U32.is_eq(fb, r), {==},
          hlay, hdlt, hfit, hdep, hfb, hne_off, hr255, hold30, hold_eq, hd, hr))

# Preserving `SP.cells_from(m, S.ne_at(dep, c, gg), k, j)` under any write disjoint from `ne[dep][j..j+k)`.
def SP.cells_ne_vset_diff(k: Nat, +d: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: Nat, +widx: U32, +val: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hjk: {Nat.is_le(Nat.add(j, k), U32.to_nat(256)) == True{} : Bool},
    +hzw: {Arr.Arr.u32_zero_from(d, widx) == True{} : Bool},
    +ho: {SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), widx) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m)) ->
  {SP.cells_from(EV.EV.vset(m, widx, val), S.ne_at(dep, c, gg), k, j)
   == SP.cells_from(m, S.ne_at(dep, c, gg), k, j) : +List<U32>}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +hjlt : {Nat.is_lt(j, U32.to_nat(256)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(j, U32.to_nat(256),
          NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+kp), U32.to_nat(256),
            SP.succ_le_add_succ(j, kp), hjk))
      +hj256 : {U32.is_lt(U32.from_nat(j), 256) == True{} : Bool} =
        SP.from_nat_lt_u32(9n, j, 256, {==}, hjlt, {==})
      +hne : {U32.is_eq(widx, EP.EP.at(S.ne_at(dep, c, gg), j)) == False{} : Bool} =
        SP.u32_is_eq_sym(EP.EP.at(S.ne_at(dep, c, gg), j), widx,
          SP.out_range_ne_b(S.ne_at(dep, c, gg), 256, U32.from_nat(j), widx,
            U32.is_lt(widx, S.ne_at(dep, c, gg)), {==}, ho,
            SP.cell256_add_nat(G.off_h2(c, gg), dep, U32.from_nat(j), GL.GL.off_h2_lt(c, gg, hlay), hdep, hj256),
            SP.cell256_add_256_nat(G.off_h2(c, gg), dep, GL.GL.off_h2_lt(c, gg, hlay), hdep), hj256))
      +ev : {EV.EV.vget(EV.EV.vset(m, widx, val), EP.EP.at(S.ne_at(dep, c, gg), j))
             == EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)) : U32} =
        EV.EV.vget_vset_diff(d, m, widx, EP.EP.at(S.ne_at(dep, c, gg), j), val, hd, hdlt, hzw,
          SP.ne_zf(d, dep, c, gg, U32.from_nat(j), hlay, hdlt, hfit, hdep, hj256), hne)
      +hjk2 : {Nat.is_le(Nat.add(1n+j, kp), U32.to_nat(256)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(U32.to_nat(256), Nat.add(j, 1n+kp), Nat.add(1n+j, kp),
          Equal.sym(Nat, Nat.add(1n+j, kp), Nat.add(j, 1n+kp), SP.add_succ_shift(j, kp)), hjk)
      +ih = SP.cells_ne_vset_diff(kp, d, m, dep, c, gg, 1n+j, widx, val,
              hlay, hdlt, hfit, hdep, hjk2, hzw, ho, hd)
      Equal.trans(+List<U32>,
        EV.EV.vget(EV.EV.vset(m, widx, val), EP.EP.at(S.ne_at(dep, c, gg), j)) <>
          SP.cells_from(EV.EV.vset(m, widx, val), S.ne_at(dep, c, gg), kp, 1n+j),
        EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)) <>
          SP.cells_from(EV.EV.vset(m, widx, val), S.ne_at(dep, c, gg), kp, 1n+j),
        EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)) <>
          SP.cells_from(m, S.ne_at(dep, c, gg), kp, 1n+j),
        Equal.cong(U32, +List<U32>,
          z => z <> SP.cells_from(EV.EV.vset(m, widx, val), S.ne_at(dep, c, gg), kp, 1n+j),
          EV.EV.vget(EV.EV.vset(m, widx, val), EP.EP.at(S.ne_at(dep, c, gg), j)),
          EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)), ev),
        Equal.cong(+List<U32>, +List<U32>,
          z => EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)) <> z,
          SP.cells_from(EV.EV.vset(m, widx, val), S.ne_at(dep, c, gg), kp, 1n+j),
          SP.cells_from(m, S.ne_at(dep, c, gg), kp, 1n+j), ih))

# Preserving `SP.cells_from(m, S.ne_at(dep, c, gg), k, j)` when writing `ne[dep][w]` with `j+k <= w < 256`.
def SP.cells_ne_vset_hi(k: Nat, +d: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: Nat, +w: U32, +val: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hw256: {U32.is_lt(w, 256) == True{} : Bool},
    +hjk: {Nat.is_le(Nat.add(j, k), U32.to_nat(w)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m)) ->
  {SP.cells_from(EV.EV.vset(m, U32.add(S.ne_at(dep, c, gg), w), val), S.ne_at(dep, c, gg), k, j)
   == SP.cells_from(m, S.ne_at(dep, c, gg), k, j) : +List<U32>}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +hjlt_w : {Nat.is_lt(j, U32.to_nat(w)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(j, U32.to_nat(w),
          NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+kp), U32.to_nat(w),
            SP.succ_le_add_succ(j, kp), hjk))
      +hjlt : {Nat.is_lt(j, U32.to_nat(256)) == True{} : Bool} =
        SP.nat_lt_trans(j, U32.to_nat(w), U32.to_nat(256), hjlt_w, SP.nat_lt_of_u32(w, 256, hw256))
      +hj256 : {U32.is_lt(U32.from_nat(j), 256) == True{} : Bool} =
        SP.from_nat_lt_u32(9n, j, 256, {==}, hjlt, {==})
      +efn : {U32.to_nat(U32.from_nat(j)) == j : Nat} = SP.from_nat_to_nat_256(j, hjlt)
      +hne_jw : {U32.is_eq(w, U32.from_nat(j)) == False{} : Bool} =
        GL.GL.ne_idx_sym(w, U32.from_nat(j),
          SP.nat_lt_eq_l(j, U32.to_nat(U32.from_nat(j)), U32.to_nat(w),
            Equal.sym(Nat, U32.to_nat(U32.from_nat(j)), j, efn), hjlt_w))
      +hne : {U32.is_eq(U32.add(S.ne_at(dep, c, gg), w), EP.EP.at(S.ne_at(dep, c, gg), j)) == False{} : Bool} =
        SP.cell256_ne_of_ne(G.off_h2(c, gg), dep, w, U32.from_nat(j),
          GL.GL.off_h2_lt(c, gg, hlay), hdep, hw256, hj256, hne_jw)
      +m1 = EV.EV.vset(m, U32.add(S.ne_at(dep, c, gg), w), val)
      +ev : {EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), j))
             == EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)) : U32} =
        EV.EV.vget_vset_diff(d, m, U32.add(S.ne_at(dep, c, gg), w),
          EP.EP.at(S.ne_at(dep, c, gg), j), val, hd, hdlt,
          SP.ne_zf(d, dep, c, gg, w, hlay, hdlt, hfit, hdep, hw256),
          SP.ne_zf(d, dep, c, gg, U32.from_nat(j), hlay, hdlt, hfit, hdep, hj256), hne)
      +hjk2 : {Nat.is_le(Nat.add(1n+j, kp), U32.to_nat(w)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(U32.to_nat(w), Nat.add(j, 1n+kp), Nat.add(1n+j, kp),
          Equal.sym(Nat, Nat.add(1n+j, kp), Nat.add(j, 1n+kp), SP.add_succ_shift(j, kp)), hjk)
      +ih = SP.cells_ne_vset_hi(kp, d, m, dep, c, gg, 1n+j, w, val,
              hlay, hdlt, hfit, hdep, hw256, hjk2, hd)
      Equal.trans(+List<U32>,
        EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), j)) <> SP.cells_from(m1, S.ne_at(dep, c, gg), kp, 1n+j),
        EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)) <> SP.cells_from(m1, S.ne_at(dep, c, gg), kp, 1n+j),
        EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)) <> SP.cells_from(m, S.ne_at(dep, c, gg), kp, 1n+j),
        Equal.cong(U32, +List<U32>, z => z <> SP.cells_from(m1, S.ne_at(dep, c, gg), kp, 1n+j),
          EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), j)), EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)), ev),
        Equal.cong(+List<U32>, +List<U32>, z => EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)) <> z,
          SP.cells_from(m1, S.ne_at(dep, c, gg), kp, 1n+j), SP.cells_from(m, S.ne_at(dep, c, gg), kp, 1n+j), ih))

# `out_range` for `ne[dep]` holds for `cnt[dep][k]` and for `qgen600[k]`.
def SP.out_range_ne_of_cnt(+dep: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  {SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256),
     U32.add(S.cnt_at(dep, c, gg), k)) == True{} : Bool}:
  +h1 = SP.dsnd(
          {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k))) == True{} : Bool},
          {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
          SP.cnt_bounds(dep, c, gg, k, hlay, hdep, hk))
  +m1 = GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))
  +m2 = GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay))
  +hne_lo = SP.dfst(
              {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(U32.add(S.ne_at(dep, c, gg), 0))) == True{} : Bool},
              {Nat.is_lt(U32.to_nat(U32.add(S.ne_at(dep, c, gg), 0)), U32.to_nat(G.off_ent(c, gg))) == True{} : Bool},
              SP.ne_bounds(dep, c, gg, 0, hlay, hdep, {==}))
  +hlt : {U32.is_lt(U32.add(S.cnt_at(dep, c, gg), k), S.ne_at(dep, c, gg)) == True{} : Bool} =
    SP.u32_lt_of_nat(U32.add(S.cnt_at(dep, c, gg), k), S.ne_at(dep, c, gg),
      NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k)),
        U32.to_nat(G.off_h2(c, gg)), U32.to_nat(S.ne_at(dep, c, gg)),
        NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k)),
          U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h2(c, gg)), h1,
          NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h1(c, gg)),
            U32.to_nat(G.off_h2(c, gg)), m1, m2)),
        NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_h2(c, gg)),
          U32.to_nat(U32.add(S.ne_at(dep, c, gg), 0)), U32.to_nat(S.ne_at(dep, c, gg)),
          Equal.cong(U32, Nat, z => U32.to_nat(z),
            U32.add(S.ne_at(dep, c, gg), 0), S.ne_at(dep, c, gg),
            SP.u32_add_zero_r(S.ne_at(dep, c, gg))), hne_lo)))
  Equal.cong(Bool, Bool,
    z => Bool.or(z, U32.is_le(U32.add(S.ne_at(dep, c, gg), 256), U32.add(S.cnt_at(dep, c, gg), k))),
    U32.is_lt(U32.add(S.cnt_at(dep, c, gg), k), S.ne_at(dep, c, gg)), True{}, hlt)

def SP.out_range_ne_of_qgen600(+dep: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 168) == True{} : Bool}) ->
  {SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256),
     U32.add(U32.add(G.off_qgen(c, gg), 600), k)) == True{} : Bool}:
  +q = U32.add(U32.add(G.off_qgen(c, gg), 600), k)
  +h255 = SP.dsnd(
            {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(U32.add(S.ne_at(dep, c, gg), 255))) == True{} : Bool},
            {Nat.is_lt(U32.to_nat(U32.add(S.ne_at(dep, c, gg), 255)), U32.to_nat(G.off_ent(c, gg))) == True{} : Bool},
            SP.ne_bounds(dep, c, gg, 255, hlay, hdep, {==}))
  +hoff = GL.GL.off_h2_lt(c, gg, hlay)
  +e256 = SP.cell256_add_256_nat(G.off_h2(c, gg), dep, hoff, hdep)
  +e255 = SP.cell256_add_nat(G.off_h2(c, gg), dep, 255, hoff, hdep, {==})
  +h256_le : {Nat.is_le(U32.to_nat(U32.add(S.ne_at(dep, c, gg), 256)), U32.to_nat(G.off_ent(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(U32.to_nat(G.off_ent(c, gg)),
      1n+U32.to_nat(U32.add(S.ne_at(dep, c, gg), 255)),
      U32.to_nat(U32.add(S.ne_at(dep, c, gg), 256)),
      Equal.trans(Nat, 1n+U32.to_nat(U32.add(S.ne_at(dep, c, gg), 255)),
        Nat.add(U32.to_nat(S.ne_at(dep, c, gg)), 256n),
        U32.to_nat(U32.add(S.ne_at(dep, c, gg), 256)),
        Equal.trans(Nat, 1n+U32.to_nat(U32.add(S.ne_at(dep, c, gg), 255)),
          1n+Nat.add(U32.to_nat(S.ne_at(dep, c, gg)), 255n),
          Nat.add(U32.to_nat(S.ne_at(dep, c, gg)), 256n),
          Equal.cong(Nat, Nat, z => 1n+z,
            U32.to_nat(U32.add(S.ne_at(dep, c, gg), 255)),
            Nat.add(U32.to_nat(S.ne_at(dep, c, gg)), 255n), e255),
          Equal.sym(Nat, Nat.add(U32.to_nat(S.ne_at(dep, c, gg)), 256n),
            1n+Nat.add(U32.to_nat(S.ne_at(dep, c, gg)), 255n),
            NatProof.NatPrf.add_succ(U32.to_nat(S.ne_at(dep, c, gg)), 255n))),
        Equal.sym(Nat, U32.to_nat(U32.add(S.ne_at(dep, c, gg), 256)),
          Nat.add(U32.to_nat(S.ne_at(dep, c, gg)), 256n), e256)),
      SP.nat_succ_le_of_lt(U32.to_nat(U32.add(S.ne_at(dep, c, gg), 255)), U32.to_nat(G.off_ent(c, gg)), h255))
  +hqlo = SP.dfst(
            {Nat.is_le(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(q)) == True{} : Bool},
            {Nat.is_lt(U32.to_nat(q), U32.to_nat(G.off_prof(c, gg))) == True{} : Bool},
            SP.qgen600_bounds(c, gg, k, hlay, hk))
  +hent_qg : {Nat.is_le(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(G.off_qgen(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(G.off_plb(c, gg)),
      U32.to_nat(G.off_qgen(c, gg)),
      GL.GL.le_next(G.off_ent(c, gg), U32.mul(G.depths(), G.entn()), G.off_plb(c, gg), GL.GL.off_ent_nat(c, gg, hlay)),
      SP.off_ent_le_qgen(c, gg, hlay))
  +hle : {U32.is_le(U32.add(S.ne_at(dep, c, gg), 256), q) == True{} : Bool} =
    SP.u32_le_of_nat(U32.add(S.ne_at(dep, c, gg), 256), q,
      NatProof.Nat.is_le_trans(U32.to_nat(U32.add(S.ne_at(dep, c, gg), 256)),
        U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(q),
        NatProof.Nat.is_le_trans(U32.to_nat(U32.add(S.ne_at(dep, c, gg), 256)),
          U32.to_nat(G.off_ent(c, gg)), U32.to_nat(G.off_qgen(c, gg)), h256_le, hent_qg), hqlo))
  Equal.trans(Bool,
    Bool.or(U32.is_lt(q, S.ne_at(dep, c, gg)), U32.is_le(U32.add(S.ne_at(dep, c, gg), 256), q)),
    Bool.or(U32.is_lt(q, S.ne_at(dep, c, gg)), True{}), True{},
    Equal.cong(Bool, Bool, z => Bool.or(U32.is_lt(q, S.ne_at(dep, c, gg)), z),
      U32.is_le(U32.add(S.ne_at(dep, c, gg), 256), q), True{}, hle),
    SP.or_true_r(U32.is_lt(q, S.ne_at(dep, c, gg))))

# Preserving `cnt_matches(k, ..., R)` across a write to `qgen600[k_q]` or `dirty` (for `k <= 255`).
def SP.cnt_matches_vset_diff(k: Nat, +d: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +R: +List<U32>, +widx: U32, +val: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {Nat.is_le(k, U32.to_nat(255)) == True{} : Bool},
    +hzw: {Arr.Arr.u32_zero_from(d, widx) == True{} : Bool},
    +hwge: {Nat.is_le(U32.to_nat(S.dirty(dep, c, gg)), U32.to_nat(widx)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hm: {SP.cnt_matches(k, m, dep, c, gg, R) == True{} : Bool}) ->
  {SP.cnt_matches(k, EV.EV.vset(m, widx, val), dep, c, gg, R) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +r = U32.from_nat(kp)
      +hl = Logic.Proof.and_true_l(
              SP.cnt_matches(kp, m, dep, c, gg, R),
              Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
                        SP.count_u32(r, R)), hm)
      +hr = Logic.Proof.and_true_r(
              SP.cnt_matches(kp, m, dep, c, gg, R),
              Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
                        SP.count_u32(r, R)), hm)
      +hkp_lt : {Nat.is_lt(kp, U32.to_nat(255)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(kp, U32.to_nat(255), hk)
      +hkp_le : {Nat.is_le(kp, U32.to_nat(255)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(kp, U32.to_nat(255), hkp_lt)
      +hr255 : {U32.is_lt(r, 255) == True{} : Bool} = SP.from_nat_lt_u32(9n, kp, 255, {==}, hkp_lt, {==})
      +hr256 : {U32.is_lt(r, 256) == True{} : Bool} = SP.u32_lt_trans(r, 255, 256, hr255, {==})
      +hoff = GL.GL.off_cnt_lt(c, gg, hlay)
      +er_add = SP.cell256_add_nat(G.off_cnt(c, gg), dep, r, hoff, hdep, hr256)
      +e255_add = SP.cell256_add_nat(G.off_cnt(c, gg), dep, 255, hoff, hdep, {==})
      +hlt_dirty : {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r)),
                              U32.to_nat(S.dirty(dep, c, gg))) == True{} : Bool} =
        SP.nat_lt_eq_r(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r)),
          Nat.add(U32.to_nat(S.cnt_at(dep, c, gg)), U32.to_nat(255)),
          U32.to_nat(S.dirty(dep, c, gg)),
          Equal.sym(Nat, U32.to_nat(S.dirty(dep, c, gg)),
            Nat.add(U32.to_nat(S.cnt_at(dep, c, gg)), U32.to_nat(255)), e255_add),
          SP.nat_lt_eq_l(Nat.add(U32.to_nat(S.cnt_at(dep, c, gg)), U32.to_nat(r)),
            U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r)),
            Nat.add(U32.to_nat(S.cnt_at(dep, c, gg)), U32.to_nat(255)),
            Equal.sym(Nat, U32.to_nat(U32.add(S.cnt_at(dep, c, gg), r)),
              Nat.add(U32.to_nat(S.cnt_at(dep, c, gg)), U32.to_nat(r)), er_add),
            FT.FT.nat_lt_add_l(U32.to_nat(r), U32.to_nat(255),
              U32.to_nat(S.cnt_at(dep, c, gg)), SP.nat_lt_of_u32(r, 255, hr255))))
      +hne : {U32.is_eq(widx, U32.add(S.cnt_at(dep, c, gg), r)) == False{} : Bool} =
        SP.ne_of_le_gt(widx, U32.to_nat(S.dirty(dep, c, gg)),
          U32.add(S.cnt_at(dep, c, gg), r), hlt_dirty, hwge)
      +m1 = EV.EV.vset(m, widx, val)
      +ev : {EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r))
             == EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)) : U32} =
        EV.EV.vget_vset_diff(d, m, widx, U32.add(S.cnt_at(dep, c, gg), r), val, hd, hdlt, hzw,
          SP.cnt_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr256), hne)
      +hr1 = Equal.trans(Bool,
               Nat.is_eq(U32.to_nat(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r))), SP.count_u32(r, R)),
               Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))), SP.count_u32(r, R)),
               True{},
               Equal.cong(U32, Bool, z => Nat.is_eq(U32.to_nat(z), SP.count_u32(r, R)),
                 EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)),
                 EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), ev), hr)
      Logic.Proof.and_intro(
        SP.cnt_matches(kp, m1, dep, c, gg, R),
        Nat.is_eq(U32.to_nat(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r))), SP.count_u32(r, R)),
        SP.cnt_matches_vset_diff(kp, d, m, dep, c, gg, R, widx, val,
          hlay, hdlt, hfit, hdep, hkp_le, hzw, hwge, hd, hl), hr1)

# ---------------------------------------------------------------------------
# Sub-block 1.2b: `CntPost`, Phase 3, `cnt_inv` preservation, and `cnt` loop
# ---------------------------------------------------------------------------

def SP.CntPost(+m0: EV.EV.Tr, +m_end: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +c: U32, +gg: U32) -> Data:
  +S = SP.cells(m0, sb, U32.to_nat(n))
  +R = SP.map_fb(m0, c, g, S)
  +D = SP.dedup_first(R)
  +t = U32.and(EV.EV.vget(m_end, S.pkcell(c, gg)), 4095)
  Arr.Arr.DPair<
    {U32.to_nat(t) == List.length(&2, U32, D) : Nat},
    Arr.Arr.DPair<
      {EV.EV.vget(m_end, S.dirty(dep, c, gg)) == t : U32},
      Arr.Arr.DPair<
        {SP.cells(m_end, S.ne_at(dep, c, gg), U32.to_nat(t)) == D : +List<U32>},
        {SP.cnt_matches(255n, m_end, dep, c, gg, R) == True{} : Bool}>>>

# `qgen600[k] >= dirty(dep, c, gg)` for `k < 168`.
def SP.dirty_le_qgen600(+dep: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 168) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(S.dirty(dep, c, gg)),
             U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k))) == True{} : Bool}:
  +hd_lt = SP.dsnd(
             {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(S.dirty(dep, c, gg))) == True{} : Bool},
             {Nat.is_lt(U32.to_nat(S.dirty(dep, c, gg)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
             SP.cnt_bounds(dep, c, gg, 255, hlay, hdep, {==}))
  +m1 = GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))
  +m2 = GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay))
  +m3 = GL.GL.le_next(G.off_h2(c, gg), U32.mul(G.depths(), 256), G.off_ent(c, gg), GL.GL.off_h2_nat(c, gg, hlay))
  +m4 = GL.GL.le_next(G.off_ent(c, gg), U32.mul(G.depths(), G.entn()), G.off_plb(c, gg), GL.GL.off_ent_nat(c, gg, hlay))
  +hoff_qg : {Nat.is_le(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_qgen(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_plb(c, gg)),
      U32.to_nat(G.off_qgen(c, gg)),
      NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_ent(c, gg)),
        U32.to_nat(G.off_plb(c, gg)),
        NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h2(c, gg)),
          U32.to_nat(G.off_ent(c, gg)),
          NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h1(c, gg)),
            U32.to_nat(G.off_h2(c, gg)), m1, m2), m3), m4),
      SP.off_ent_le_qgen(c, gg, hlay))
  +hq_lo = SP.dfst(
             {Nat.is_le(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k))) == True{} : Bool},
             {Nat.is_lt(U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k)), U32.to_nat(G.off_prof(c, gg))) == True{} : Bool},
             SP.qgen600_bounds(c, gg, k, hlay, hk))
  NatProof.Nat.is_le_trans(U32.to_nat(S.dirty(dep, c, gg)), U32.to_nat(G.off_qgen(c, gg)),
    U32.to_nat(U32.add(U32.add(G.off_qgen(c, gg), 600), k)),
    NatProof.Nat.is_le_trans(U32.to_nat(S.dirty(dep, c, gg)), U32.to_nat(G.off_off(c, gg)),
      U32.to_nat(G.off_qgen(c, gg)), NatProof.Nat.is_le_of_lt(U32.to_nat(S.dirty(dep, c, gg)),
        U32.to_nat(G.off_off(c, gg)), hd_lt), hoff_qg), hq_lo)

# Phase 3 (`cntv` with `ph = 3` and `fuel = 1n + f`): writes `pkcell`, `n3cell`, `sqcell`, `dirty`.
def SP.cnt_p3_step(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +t: U32, +dup: U32, +hw: U32, +n3: U32, +sq: U32) -> EV.EV.Tr:
  +pk = U32.add(U32.add(t, U32.mul(dup, 4096)), U32.mul(hw, 16777216))
  +m5 = EV.EV.vset(m, S.pkcell(c, gg), pk)
  +m6 = EV.EV.vset(m5, S.n3cell(c, gg), n3)
  +m7 = EV.EV.vset(m6, S.sqcell(c, gg), sq)
  EV.EV.vset(m7, S.dirty(dep, c, gg), t)

def SP.cnt_p3_post(+d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +c: U32, +gg: U32, +t: U32, +dup: U32, +hw: U32, +n3: U32, +sq: U32,
    +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +ht255: {U32.is_lt(t, 255) == True{} : Bool},
    +ht_len: {U32.to_nat(t) == List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))))) : Nat},
    +hne: {SP.cells(m, S.ne_at(dep, c, gg), U32.to_nat(t))
           == SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) : +List<U32>},
    +hcm: {SP.cnt_matches(255n, m, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdj: {SP.cnt_disj(dep, c, gg, idx) == True{} : Bool}) ->
  Arr.Arr.DPair<
    SP.CntPost(m0, SP.cnt_p3_step(m, dep, c, gg, t, dup, hw, n3, sq), g, sb, n, dep, c, gg),
    {EV.EV.vget(SP.cnt_p3_step(m, dep, c, gg, t, dup, hw, n3, sq), idx) == EV.EV.vget(m, idx) : U32}>:
  +pk = U32.add(U32.add(t, U32.mul(dup, 4096)), U32.mul(hw, 16777216))
  +m5 = EV.EV.vset(m, S.pkcell(c, gg), pk)
  +m6 = EV.EV.vset(m5, S.n3cell(c, gg), n3)
  +m7 = EV.EV.vset(m6, S.sqcell(c, gg), sq)
  +m8 = EV.EV.vset(m7, S.dirty(dep, c, gg), t)
  +hd5 = EV.EV.tdepth_vset(d, m, S.pkcell(c, gg), pk, hd)
  +hd6 = EV.EV.tdepth_vset(d, m5, S.n3cell(c, gg), n3, hd5)
  +hd7 = EV.EV.tdepth_vset(d, m6, S.sqcell(c, gg), sq, hd6)
  +hz_pk = SP.qgen600_zf(d, c, gg, 0, hlay, hdlt, hfit, {==})
  +hz_n3 = SP.qgen600_zf(d, c, gg, 1, hlay, hdlt, hfit, {==})
  +hz_sq = SP.qgen600_zf(d, c, gg, 11, hlay, hdlt, hfit, {==})
  +hz_dt = SP.cnt_zf(d, dep, c, gg, 255, hlay, hdlt, hfit, hdep, {==})
  # `vget(m8, pkcell) == pk`, so `vget(m8, pkcell) & 4095 == t`.
  +hdt_lt_pk : {Nat.is_lt(U32.to_nat(S.dirty(dep, c, gg)), U32.to_nat(S.pkcell(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(S.dirty(dep, c, gg)), U32.to_nat(G.off_off(c, gg)),
      U32.to_nat(S.pkcell(c, gg)),
      SP.dsnd(
        {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(S.dirty(dep, c, gg))) == True{} : Bool},
        {Nat.is_lt(U32.to_nat(S.dirty(dep, c, gg)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
        SP.cnt_bounds(dep, c, gg, 255, hlay, hdep, {==})),
      NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_qgen(c, gg)),
        U32.to_nat(S.pkcell(c, gg)),
        NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_plb(c, gg)),
          U32.to_nat(G.off_qgen(c, gg)),
          NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_ent(c, gg)),
            U32.to_nat(G.off_plb(c, gg)),
            NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h2(c, gg)),
              U32.to_nat(G.off_ent(c, gg)),
              NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h1(c, gg)),
                U32.to_nat(G.off_h2(c, gg)),
                GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay)),
                GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay))),
              GL.GL.le_next(G.off_h2(c, gg), U32.mul(G.depths(), 256), G.off_ent(c, gg), GL.GL.off_h2_nat(c, gg, hlay))),
            GL.GL.le_next(G.off_ent(c, gg), U32.mul(G.depths(), G.entn()), G.off_plb(c, gg), GL.GL.off_ent_nat(c, gg, hlay))),
          SP.off_ent_le_qgen(c, gg, hlay)),
        SP.dfst(
          {Nat.is_le(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(S.pkcell(c, gg))) == True{} : Bool},
          {Nat.is_lt(U32.to_nat(S.pkcell(c, gg)), U32.to_nat(G.off_prof(c, gg))) == True{} : Bool},
          SP.qgen600_bounds(c, gg, 0, hlay, {==}))))
  +epk8 : {EV.EV.vget(m8, S.pkcell(c, gg)) == pk : U32} =
    Equal.trans(U32, EV.EV.vget(m8, S.pkcell(c, gg)), EV.EV.vget(m7, S.pkcell(c, gg)), pk,
      EV.EV.vget_vset_diff(d, m7, S.dirty(dep, c, gg), S.pkcell(c, gg), t, hd7, hdlt, hz_dt, hz_pk,
        GL.GL.ne_idx(S.dirty(dep, c, gg), S.pkcell(c, gg), hdt_lt_pk)),
      Equal.trans(U32, EV.EV.vget(m7, S.pkcell(c, gg)), EV.EV.vget(m6, S.pkcell(c, gg)), pk,
        EV.EV.vget_vset_diff(d, m6, S.sqcell(c, gg), S.pkcell(c, gg), sq, hd6, hdlt, hz_sq, hz_pk,
          SP.qgen600_ne(c, gg, 11, 0, hlay, {==}, {==}, {==})),
        Equal.trans(U32, EV.EV.vget(m6, S.pkcell(c, gg)), EV.EV.vget(m5, S.pkcell(c, gg)), pk,
          EV.EV.vget_vset_diff(d, m5, S.n3cell(c, gg), S.pkcell(c, gg), n3, hd5, hdlt, hz_n3, hz_pk,
            SP.qgen600_ne(c, gg, 1, 0, hlay, {==}, {==}, {==})),
          EV.EV.vget_vset_same(d, m, S.pkcell(c, gg), pk, hd))))
  +et_eq : {U32.and(EV.EV.vget(m8, S.pkcell(c, gg)), 4095) == t : U32} =
    Equal.trans(U32, U32.and(EV.EV.vget(m8, S.pkcell(c, gg)), 4095), U32.and(pk, 4095), t,
      Equal.cong(U32, U32, z => U32.and(z, 4095), EV.EV.vget(m8, S.pkcell(c, gg)), pk, epk8),
      SP.pk_and_4095(t, dup, hw, SP.u32_lt_trans(t, 255, 4096, ht255, {==})))
  +g1 : {U32.to_nat(U32.and(EV.EV.vget(m8, S.pkcell(c, gg)), 4095))
         == List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))))) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.and(EV.EV.vget(m8, S.pkcell(c, gg)), 4095)), U32.to_nat(t),
      List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))))),
      Equal.cong(U32, Nat, z => U32.to_nat(z), U32.and(EV.EV.vget(m8, S.pkcell(c, gg)), 4095), t, et_eq),
      ht_len)
  +g2 : {EV.EV.vget(m8, S.dirty(dep, c, gg)) == U32.and(EV.EV.vget(m8, S.pkcell(c, gg)), 4095) : U32} =
    Equal.trans(U32, EV.EV.vget(m8, S.dirty(dep, c, gg)), t, U32.and(EV.EV.vget(m8, S.pkcell(c, gg)), 4095),
      EV.EV.vget_vset_same(d, m7, S.dirty(dep, c, gg), t, hd7),
      Equal.sym(U32, U32.and(EV.EV.vget(m8, S.pkcell(c, gg)), 4095), t, et_eq))
  +ht_le256 : {Nat.is_le(U32.to_nat(t), U32.to_nat(256)) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(U32.to_nat(t), U32.to_nat(256),
      SP.nat_lt_of_u32(t, 256, SP.u32_lt_trans(t, 255, 256, ht255, {==})))
  +ene_m8 : {SP.cells(m8, S.ne_at(dep, c, gg), U32.to_nat(t))
             == SP.cells(m, S.ne_at(dep, c, gg), U32.to_nat(t)) : +List<U32>} =
    Equal.trans(+List<U32>, SP.cells(m8, S.ne_at(dep, c, gg), U32.to_nat(t)),
      SP.cells(m7, S.ne_at(dep, c, gg), U32.to_nat(t)), SP.cells(m, S.ne_at(dep, c, gg), U32.to_nat(t)),
      SP.cells_ne_vset_diff(U32.to_nat(t), d, m7, dep, c, gg, 0n, S.dirty(dep, c, gg), t,
        hlay, hdlt, hfit, hdep, ht_le256, hz_dt, SP.out_range_ne_of_cnt(dep, c, gg, 255, hlay, hdep, {==}), hd7),
      Equal.trans(+List<U32>, SP.cells(m7, S.ne_at(dep, c, gg), U32.to_nat(t)),
        SP.cells(m6, S.ne_at(dep, c, gg), U32.to_nat(t)), SP.cells(m, S.ne_at(dep, c, gg), U32.to_nat(t)),
        SP.cells_ne_vset_diff(U32.to_nat(t), d, m6, dep, c, gg, 0n, S.sqcell(c, gg), sq,
          hlay, hdlt, hfit, hdep, ht_le256, hz_sq, SP.out_range_ne_of_qgen600(dep, c, gg, 11, hlay, hdep, {==}), hd6),
        Equal.trans(+List<U32>, SP.cells(m6, S.ne_at(dep, c, gg), U32.to_nat(t)),
          SP.cells(m5, S.ne_at(dep, c, gg), U32.to_nat(t)), SP.cells(m, S.ne_at(dep, c, gg), U32.to_nat(t)),
          SP.cells_ne_vset_diff(U32.to_nat(t), d, m5, dep, c, gg, 0n, S.n3cell(c, gg), n3,
            hlay, hdlt, hfit, hdep, ht_le256, hz_n3, SP.out_range_ne_of_qgen600(dep, c, gg, 1, hlay, hdep, {==}), hd5),
          SP.cells_ne_vset_diff(U32.to_nat(t), d, m, dep, c, gg, 0n, S.pkcell(c, gg), pk,
            hlay, hdlt, hfit, hdep, ht_le256, hz_pk, SP.out_range_ne_of_qgen600(dep, c, gg, 0, hlay, hdep, {==}), hd))))
  +g3 : {SP.cells(m8, S.ne_at(dep, c, gg), U32.to_nat(U32.and(EV.EV.vget(m8, S.pkcell(c, gg)), 4095)))
         == SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) : +List<U32>} =
    Equal.trans(+List<U32>,
      SP.cells(m8, S.ne_at(dep, c, gg), U32.to_nat(U32.and(EV.EV.vget(m8, S.pkcell(c, gg)), 4095))),
      SP.cells(m8, S.ne_at(dep, c, gg), U32.to_nat(t)),
      SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))),
      Equal.cong(U32, +List<U32>, z => SP.cells(m8, S.ne_at(dep, c, gg), U32.to_nat(z)),
        U32.and(EV.EV.vget(m8, S.pkcell(c, gg)), 4095), t, et_eq),
      Equal.trans(+List<U32>, SP.cells(m8, S.ne_at(dep, c, gg), U32.to_nat(t)),
        SP.cells(m, S.ne_at(dep, c, gg), U32.to_nat(t)),
        SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))), ene_m8, hne))
  +R = SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))
  +hcm5 = SP.cnt_matches_vset_diff(255n, d, m, dep, c, gg, R, S.pkcell(c, gg), pk,
            hlay, hdlt, hfit, hdep, {==}, hz_pk, SP.dirty_le_qgen600(dep, c, gg, 0, hlay, hdep, {==}), hd, hcm)
  +hcm6 = SP.cnt_matches_vset_diff(255n, d, m5, dep, c, gg, R, S.n3cell(c, gg), n3,
            hlay, hdlt, hfit, hdep, {==}, hz_n3, SP.dirty_le_qgen600(dep, c, gg, 1, hlay, hdep, {==}), hd5, hcm5)
  +hcm7 = SP.cnt_matches_vset_diff(255n, d, m6, dep, c, gg, R, S.sqcell(c, gg), sq,
            hlay, hdlt, hfit, hdep, {==}, hz_sq, SP.dirty_le_qgen600(dep, c, gg, 11, hlay, hdep, {==}), hd6, hcm6)
  +g4 = SP.cnt_matches_vset_diff(255n, d, m7, dep, c, gg, R, S.dirty(dep, c, gg), t,
          hlay, hdlt, hfit, hdep, {==}, hz_dt, NatProof.Nat.is_le_refl(U32.to_nat(S.dirty(dep, c, gg))), hd7, hcm7)
  +gfr : {EV.EV.vget(m8, idx) == EV.EV.vget(m, idx) : U32} =
    Equal.trans(U32, EV.EV.vget(m8, idx), EV.EV.vget(m7, idx), EV.EV.vget(m, idx),
      EV.EV.vget_vset_diff(d, m7, S.dirty(dep, c, gg), idx, t, hd7, hdlt, hz_dt, hzi,
        SP.cnt_disj_ne_cnt(dep, c, gg, 255, idx, hlay, hdep, {==}, hdj)),
      Equal.trans(U32, EV.EV.vget(m7, idx), EV.EV.vget(m6, idx), EV.EV.vget(m, idx),
        EV.EV.vget_vset_diff(d, m6, S.sqcell(c, gg), idx, sq, hd6, hdlt, hz_sq, hzi,
          SP.cnt_disj_ne_sq(dep, c, gg, idx, hdj)),
        Equal.trans(U32, EV.EV.vget(m6, idx), EV.EV.vget(m5, idx), EV.EV.vget(m, idx),
          EV.EV.vget_vset_diff(d, m5, S.n3cell(c, gg), idx, n3, hd5, hdlt, hz_n3, hzi,
            SP.cnt_disj_ne_n3(dep, c, gg, idx, hdj)),
          EV.EV.vget_vset_diff(d, m, S.pkcell(c, gg), idx, pk, hd, hdlt, hz_pk, hzi,
            SP.cnt_disj_ne_pk(dep, c, gg, idx, hdj)))))
  Arr.DPair{Arr.DPair{g1, Arr.DPair{g2, Arr.DPair{g3, g4}}}, gfr}

# Re-establishing `SP.cnt_inv` (and `ne_lt_255` / `ne_nodup`) from `SP.CntPost`.
def SP.list_all_lt_mono(+u1: U32, +u2: U32, +xs: +List<U32>,
    +hle: {U32.is_lt(u1, u2) == True{} : Bool},
    +h: {SP.list_all_lt(u1, xs) == True{} : Bool}) ->
  {SP.list_all_lt(u2, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h1 = Logic.Proof.and_true_l(U32.is_lt(x, u1), SP.list_all_lt(u1, t), h)
      +h2 = Logic.Proof.and_true_r(U32.is_lt(x, u1), SP.list_all_lt(u1, t), h)
      Logic.Proof.and_intro(U32.is_lt(x, u2), SP.list_all_lt(u2, t),
        SP.u32_lt_trans(x, u1, u2, h1, hle), SP.list_all_lt_mono(u1, u2, t, hle, h2))

def SP.ne_lt_255_of_cells(k: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +h: {SP.list_all_lt(255, SP.cells(m, S.ne_at(dep, c, gg), k)) == True{} : Bool}) ->
  {SP.ne_lt_255(m, dep, c, gg, k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +esn = SP.cells_snoc(m, S.ne_at(dep, c, gg), kp)
      +hsn : {SP.list_all_lt(255, SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp),
                EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)))) == True{} : Bool} =
        Equal.trans(Bool,
          SP.list_all_lt(255, SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp),
            EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)))),
          SP.list_all_lt(255, SP.cells(m, S.ne_at(dep, c, gg), 1n+kp)), True{},
          Equal.cong(+List<U32>, Bool, z => SP.list_all_lt(255, z),
            SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp))),
            SP.cells(m, S.ne_at(dep, c, gg), 1n+kp),
            Equal.sym(+List<U32>, SP.cells(m, S.ne_at(dep, c, gg), 1n+kp),
              SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp))), esn)),
          h)
      +hl = SP.all_lt_append_l(255, SP.cells(m, S.ne_at(dep, c, gg), kp),
              EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)) <> Nil{}, hsn)
      +hr1 = SP.all_lt_append_r(255, SP.cells(m, S.ne_at(dep, c, gg), kp),
               EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)) <> Nil{}, hsn)
      +hr = Logic.Proof.and_true_l(
              U32.is_lt(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), 255), True{}, hr1)
      Logic.Proof.and_intro(SP.ne_lt_255(m, dep, c, gg, kp),
        U32.is_lt(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp)), 255),
        SP.ne_lt_255_of_cells(kp, m, dep, c, gg, hl), hr)

def SP.ne_has_range_eq_mem(rem: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +r: U32, +j: Nat) ->
  {SP.ne_has_range(m, dep, c, gg, r, rem, j)
   == SP.mem_u32(r, SP.cells_from(m, S.ne_at(dep, c, gg), rem, j)) : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      Equal.cong(Bool, Bool,
        z => Bool.or(U32.is_eq(EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), j)), r), z),
        SP.ne_has_range(m, dep, c, gg, r, rp, 1n+j),
        SP.mem_u32(r, SP.cells_from(m, S.ne_at(dep, c, gg), rp, 1n+j)),
        SP.ne_has_range_eq_mem(rp, m, dep, c, gg, r, 1n+j))

def SP.czo_of_matches_cell(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +R: +List<U32>, +t: Nat, +r: U32,
    mem_b: Bool, +emem: {mem_b == SP.mem_u32(r, R) : Bool},
    +ene: {SP.cells(m, S.ne_at(dep, c, gg), t) == SP.dedup_first(R) : +List<U32>},
    +hcnt: {Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
                      SP.count_u32(r, R)) == True{} : Bool}) ->
  {Bool.or(SP.ne_has_range(m, dep, c, gg, r, t, 0n),
           U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)) == True{} : Bool}:
  match mem_b:
    case True{}:
      +eh : {SP.ne_has_range(m, dep, c, gg, r, t, 0n) == True{} : Bool} =
        Equal.trans(Bool, SP.ne_has_range(m, dep, c, gg, r, t, 0n),
          SP.mem_u32(r, SP.cells(m, S.ne_at(dep, c, gg), t)), True{},
          SP.ne_has_range_eq_mem(t, m, dep, c, gg, r, 0n),
          Equal.trans(Bool, SP.mem_u32(r, SP.cells(m, S.ne_at(dep, c, gg), t)),
            SP.mem_u32(r, SP.dedup_first(R)), True{},
            Equal.cong(+List<U32>, Bool, z => SP.mem_u32(r, z),
              SP.cells(m, S.ne_at(dep, c, gg), t), SP.dedup_first(R), ene),
            Equal.trans(Bool, SP.mem_u32(r, SP.dedup_first(R)), SP.mem_u32(r, R), True{},
              SP.mem_dedup(r, R), Equal.sym(Bool, True{}, SP.mem_u32(r, R), emem))))
      Equal.cong(Bool, Bool,
        z => Bool.or(z, U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
        SP.ne_has_range(m, dep, c, gg, r, t, 0n), True{}, eh)
    case False{}:
      +ec0 : {SP.count_u32(r, R) == 0n : Nat} =
        NatProof.NatPrf.is_eq_true(SP.count_u32(r, R), 0n,
          Equal.trans(Bool, Nat.is_eq(SP.count_u32(r, R), 0n), Bool.not(SP.mem_u32(r, R)), True{},
            SP.count_zero_iff(r, R),
            Equal.cong(Bool, Bool, z => Bool.not(z), SP.mem_u32(r, R), False{},
              Equal.sym(Bool, False{}, SP.mem_u32(r, R), emem))))
      +ev0 : {EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)) == 0 : U32} =
        SP.u32_eq_of_to_nat_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0,
          Equal.trans(Nat, U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
            SP.count_u32(r, R), 0n,
            NatProof.NatPrf.is_eq_true(
              U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))), SP.count_u32(r, R), hcnt), ec0))
      +ez : {U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0) == True{} : Bool} =
        Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
          EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0, ev0)
      Equal.trans(Bool,
        Bool.or(SP.ne_has_range(m, dep, c, gg, r, t, 0n),
                U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
        Bool.or(SP.ne_has_range(m, dep, c, gg, r, t, 0n), True{}), True{},
        Equal.cong(Bool, Bool, z => Bool.or(SP.ne_has_range(m, dep, c, gg, r, t, 0n), z),
          U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0), True{}, ez),
        SP.or_true_r(SP.ne_has_range(m, dep, c, gg, r, t, 0n)))

def SP.czo_of_matches(k: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +R: +List<U32>, +t: Nat,
    +ene: {SP.cells(m, S.ne_at(dep, c, gg), t) == SP.dedup_first(R) : +List<U32>},
    +hcm: {SP.cnt_matches(k, m, dep, c, gg, R) == True{} : Bool}) ->
  {SP.cnt_zero_outside_go(m, m, dep, c, gg, t, 0n, k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +r = U32.from_nat(kp)
      +hl = Logic.Proof.and_true_l(SP.cnt_matches(kp, m, dep, c, gg, R),
              Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
                        SP.count_u32(r, R)), hcm)
      +hr = Logic.Proof.and_true_r(SP.cnt_matches(kp, m, dep, c, gg, R),
              Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r))),
                        SP.count_u32(r, R)), hcm)
      Logic.Proof.and_intro(
        SP.cnt_zero_outside_go(m, m, dep, c, gg, t, 0n, kp),
        Bool.or(SP.ne_has_range(m, dep, c, gg, r, t, 0n),
                U32.is_eq(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
        SP.czo_of_matches(kp, m, dep, c, gg, R, t, ene, hl),
        SP.czo_of_matches_cell(m, dep, c, gg, R, t, r, SP.mem_u32(r, R), {==}, ene, hr))

def SP.cnt_inv_of_post(+m0: EV.EV.Tr, +m_end: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +c: U32, +gg: U32,
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hpost: SP.CntPost(m0, m_end, g, sb, n, dep, c, gg)) ->
  {SP.cnt_inv(m_end, dep, c, gg) == True{} : Bool}:
  Arr.DPair{+ht_len, +r1} = hpost
  Arr.DPair{+hdirty, +r2} = r1
  Arr.DPair{+hne, +hcm} = r2
  +S = SP.cells(m0, sb, U32.to_nat(n))
  +R = SP.map_fb(m0, c, g, S)
  +D = SP.dedup_first(R)
  +t = U32.and(EV.EV.vget(m_end, S.pkcell(c, gg)), 4095)
  +lim = EV.EV.vget(m_end, S.dirty(dep, c, gg))
  +ht243 : {Nat.is_le(U32.to_nat(t), U32.to_nat(243)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(U32.to_nat(243), List.length(&2, U32, D), U32.to_nat(t),
      Equal.sym(Nat, U32.to_nat(t), List.length(&2, U32, D), ht_len), SP.dedup_len_le_243(R, hfb))
  +ht255 : {U32.is_lt(t, 255) == True{} : Bool} =
    SP.u32_lt_of_nat(t, 255,
      NatProof.Nat.is_le_lt_trans(U32.to_nat(t), U32.to_nat(243), U32.to_nat(255),
        ht243, SP.nat_lt_of_u32(243, 255, {==})))
  +hlim255 : {U32.is_lt(lim, 255) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(lim, 255), U32.is_lt(t, 255), True{},
      Equal.cong(U32, Bool, z => U32.is_lt(z, 255), lim, t, hdirty), ht255)
  +ene_lim : {SP.cells(m_end, S.ne_at(dep, c, gg), U32.to_nat(lim)) == D : +List<U32>} =
    Equal.trans(+List<U32>,
      SP.cells(m_end, S.ne_at(dep, c, gg), U32.to_nat(lim)),
      SP.cells(m_end, S.ne_at(dep, c, gg), U32.to_nat(t)), D,
      Equal.cong(U32, +List<U32>, z => SP.cells(m_end, S.ne_at(dep, c, gg), U32.to_nat(z)),
        lim, t, hdirty), hne)
  +hD255 : {SP.list_all_lt(255, D) == True{} : Bool} =
    SP.list_all_lt_mono(243, 255, D, {==}, SP.dedup_all_lt(243, R, hfb))
  +hne_lt : {SP.ne_lt_255(m_end, dep, c, gg, U32.to_nat(lim)) == True{} : Bool} =
    SP.ne_lt_255_of_cells(U32.to_nat(lim), m_end, dep, c, gg,
      Equal.trans(Bool, SP.list_all_lt(255, SP.cells(m_end, S.ne_at(dep, c, gg), U32.to_nat(lim))),
        SP.list_all_lt(255, D), True{},
        Equal.cong(+List<U32>, Bool, z => SP.list_all_lt(255, z),
          SP.cells(m_end, S.ne_at(dep, c, gg), U32.to_nat(lim)), D, ene_lim), hD255))
  +hczo = SP.czo_of_matches(255n, m_end, dep, c, gg, R, U32.to_nat(lim), ene_lim, hcm)
  Logic.Proof.and_intro(U32.is_lt(lim, 255),
    Bool.and(SP.ne_lt_255(m_end, dep, c, gg, U32.to_nat(lim)),
             SP.cnt_zero_outside_go(m_end, m_end, dep, c, gg, U32.to_nat(lim), 0n, 255n)),
    hlim255,
    Logic.Proof.and_intro(SP.ne_lt_255(m_end, dep, c, gg, U32.to_nat(lim)),
      SP.cnt_zero_outside_go(m_end, m_end, dep, c, gg, U32.to_nat(lim), 0n, 255n),
      hne_lt, hczo))

# One 3-phase iteration (Phases 0 -> 1 -> 2) of `SP.cntv` with `skip = noskip()`.
def SP.cnt_p012_step(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +fb: U32, +old: U32, +t: U32) -> EV.EV.Tr:
  +new = U32.shrn(U32.sub(old, 1), 31n)
  +cb = S.cnt_at(dep, c, gg)
  +nb = S.ne_at(dep, c, gg)
  +tb = U32.add(nb, t)
  +neidx = U32.add(U32.add(nb, 255), U32.mul(new, U32.sub(tb, U32.add(nb, 255))))
  +m3 = EV.EV.vset(m, U32.add(cb, fb), U32.inc(old))
  EV.EV.vset(m3, neidx, fb)

def SP.u32_mul_zero_l(+x: U32) -> {U32.mul(0, x) == 0 : U32}:
  match x:
    case U32{+wx}:
      {==}

def SP.u32_mul_one_l(+x: U32) -> {U32.mul(1, x) == x : U32}:
  match x:
    case U32{+wx}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.mul(32n, Arr.Arr.u32_word(1), wx), wx,
        FA.FA.mul_one(wx))

def SP.cnt_three_step(+f3: Nat, +j: U32, +lim: U32, +g: U32, +i: U32, +n: U32,
    +sb: U32, +dep: U32, +c: U32, +gg: U32,
    +t: U32, +dup: U32, +hw: U32, +n3: U32, +sq: U32, +x: U32, +r: U32,
    +m: EV.EV.Tr, +val: U32,
    +hi31: {U32.is_lt(i, 2147483648) == True{} : Bool}) ->
  {SP.cntv(3n+f3, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
     t, dup, hw, n3, sq, x, r, m, val)
   == SP.cntv(f3,
        U32.mul(U32.sub(1, U32.shrn(U32.sub(U32.inc(i), n), 31n)), 3),
        0, lim, g, U32.inc(i), n, sb, SP.noskip(), dep, c, gg,
        U32.add(t, U32.shrn(U32.sub(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), SP.fb_at(m, c, g, val))), 1), 31n)),
        U32.add(dup, U32.sub(1, U32.shrn(U32.sub(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), SP.fb_at(m, c, g, val))), 1), 31n))),
        U32.or(hw, U32.sub(1, U32.or(U32.shrn(U32.sub(SP.fb_at(m, c, g, val), 121), 31n),
                                     U32.shrn(U32.sub(121, SP.fb_at(m, c, g, val)), 31n)))),
        U32.add(n3, U32.sub(1, U32.or(U32.shrn(U32.sub(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), SP.fb_at(m, c, g, val))), 2), 31n),
                                      U32.shrn(U32.sub(2, EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), SP.fb_at(m, c, g, val)))), 31n)))),
        U32.add(sq, U32.add(U32.mul(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), SP.fb_at(m, c, g, val))), 2), 1)),
        0, 0,
        SP.cnt_p012_step(m, dep, c, gg, SP.fb_at(m, c, g, val),
          EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), SP.fb_at(m, c, g, val))), t),
        EV.EV.vget(
          SP.cnt_p012_step(m, dep, c, gg, SP.fb_at(m, c, g, val),
            EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), SP.fb_at(m, c, g, val))), t),
          U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(U32.inc(i), n), 31n))),
                  U32.add(sb, U32.inc(i))))) : EV.EV.Tr}:
  +i2 = U32.inc(i)
  +last = U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))
  +sk = U32.sub(1, U32.or(U32.shrn(U32.sub(i, SP.noskip()), 31n),
                          U32.shrn(U32.sub(SP.noskip(), i), 31n)))
  +esk : {sk == 0 : U32} = SP.sk_noskip_zero(i, hi31)
  +ti = U32.mul(U32.sub(1, last), U32.add(sb, i2))
  +fi = U32.add(U32.mul(g, c), val)
  +wid = U32.shrn(fi, 2n)
  +idx = U32.add(wid, U32.mul(sk, U32.sub(ti, wid)))
  +ph1 = U32.add(U32.sub(1, sk), U32.mul(sk, U32.mul(last, 3)))
  +eph1 : {ph1 == 1 : U32} =
    Equal.trans(U32, ph1, U32.add(1, U32.mul(0, U32.mul(last, 3))), 1,
      Equal.cong(U32, U32, z => U32.add(U32.sub(1, z), U32.mul(z, U32.mul(last, 3))), sk, 0, esk),
      Equal.cong(U32, U32, z => U32.add(1, z), U32.mul(0, U32.mul(last, 3)), 0,
        SP.u32_mul_zero_l(U32.mul(last, 3))))
  +eidx : {idx == wid : U32} =
    Equal.trans(U32, A.sel(sk, ti, wid), A.sel(0, ti, wid), wid,
      Equal.cong(U32, U32, z => A.sel(z, ti, wid), sk, 0, esk), FA.FA.sel_false(ti, wid))
  +ei_add : {U32.add(i, sk) == i : U32} =
    Equal.trans(U32, U32.add(i, sk), U32.add(i, 0), i,
      Equal.cong(U32, U32, z => U32.add(i, z), sk, 0, esk), SP.u32_add_zero_r(i))
  +fb = SP.fb_at(m, c, g, val)
  +old = EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), fb))
  +m4 = SP.cnt_p012_step(m, dep, c, gg, fb, old, t)
  +rhs = SP.cntv(f3, U32.mul(last, 3), 0, lim, g, i2, n, sb, SP.noskip(), dep, c, gg,
           U32.add(t, U32.shrn(U32.sub(old, 1), 31n)),
           U32.add(dup, U32.sub(1, U32.shrn(U32.sub(old, 1), 31n))),
           U32.or(hw, U32.sub(1, U32.or(U32.shrn(U32.sub(fb, 121), 31n),
                                        U32.shrn(U32.sub(121, fb), 31n)))),
           U32.add(n3, U32.sub(1, U32.or(U32.shrn(U32.sub(old, 2), 31n),
                                         U32.shrn(U32.sub(2, old), 31n)))),
           U32.add(sq, U32.add(U32.mul(old, 2), 1)), 0, 0,
           m4, EV.EV.vget(m4, U32.mul(U32.sub(1, last), U32.add(sb, i2))))
  %Equal.sym(U32, ph1, 1, eph1) :
    {SP.cntv(2n+f3, _, U32.and(fi, 3), lim, g, U32.add(i, sk), n, sb, SP.noskip(), dep, c, gg,
       t, dup, hw, n3, sq, U32.mul(U32.sub(1, sk), val), r, m, EV.EV.vget(m, idx)) == rhs : EV.EV.Tr}
  %Equal.sym(U32, idx, wid, eidx) :
    {SP.cntv(2n+f3, 1, U32.and(fi, 3), lim, g, U32.add(i, sk), n, sb, SP.noskip(), dep, c, gg,
       t, dup, hw, n3, sq, U32.mul(U32.sub(1, sk), val), r, m, EV.EV.vget(m, _)) == rhs : EV.EV.Tr}
  %Equal.sym(U32, U32.add(i, sk), i, ei_add) :
    {SP.cntv(2n+f3, 1, U32.and(fi, 3), lim, g, _, n, sb, SP.noskip(), dep, c, gg,
       t, dup, hw, n3, sq, U32.mul(U32.sub(1, sk), val), r, m, EV.EV.vget(m, wid)) == rhs : EV.EV.Tr}
  {==}

# Invariant preservation for one Phase 0-1-2 step (`SP.cnt_p012_step`).
def SP.cnt_step_inv_res(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +g: U32, +sb: U32, +dep: U32, +c: U32, +gg: U32,
    +I: Nat, +rp: Nat, +t2: U32, +d: Nat, +idx: U32) -> Data:
  +R2 = SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))
  +D2 = SP.dedup_first(R2)
  Arr.Arr.DPair<
    EV.EV.TDepth(d, m4),
    Arr.Arr.DPair<
      {SP.agrees_slice(rp, m0, m4, sb, 1n+I) == True{} : Bool},
      Arr.Arr.DPair<
        {SP.agrees_fb_slice(rp, m0, m4, c, g, sb, 1n+I) == True{} : Bool},
        Arr.Arr.DPair<
          {U32.to_nat(t2) == List.length(&2, U32, D2) : Nat},
          Arr.Arr.DPair<
            {SP.cells(m4, S.ne_at(dep, c, gg), U32.to_nat(t2)) == D2 : +List<U32>},
            Arr.Arr.DPair<
              {SP.cnt_matches(255n, m4, dep, c, gg, R2) == True{} : Bool},
              {EV.EV.vget(m4, idx) == EV.EV.vget(m, idx) : U32}>>>>>>

def SP.nat_is_eq_zero_false_of_lt1_false(+k: Nat,
    +h: {Nat.is_lt(k, 1n) == False{} : Bool}) ->
  {Nat.is_eq(k, 0n) == False{} : Bool}:
  match k:
    case 0n:
      Empty.absurd({True{} == False{} : Bool}, Logic.Proof.true_ne_false(h))
    case 1n+kp:
      {==}

def SP.bool_true_of_not_false(b: Bool,
    +h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.true_ne_false(h))

def SP.cnt_iter_step_b(+d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +g: U32, +sb: U32, +n: U32, +dep: U32, +c: U32, +gg: U32,
    +I: Nat, +rp: Nat, +t: U32, +fb: U32, +old: U32, +idx: U32,
    new_b: Bool, +enew: {new_b == U32.is_lt(old, 1) : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hIrem: {Nat.add(I, 1n+rp) == U32.to_nat(n) : Nat},
    +hfb243: {U32.is_lt(fb, 243) == True{} : Bool},
    +efb: {fb == SP.fb_at(m0, c, g, EV.EV.vget(m0, EP.EP.at(sb, I))) : U32},
    +hold_eq: {old == EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), fb)) : U32},
    +hold_lt: {U32.is_lt(old, 65536) == True{} : Bool},
    +ht243: {U32.is_lt(t, 244) == True{} : Bool},
    +hids_r: {SP.list_all_lt(c, SP.cells_from(m0, sb, rp, 1n+I)) == True{} : Bool},
    +has_r: {SP.agrees_slice(rp, m0, m, sb, 1n+I) == True{} : Bool},
    +hafb_r: {SP.agrees_fb_slice(rp, m0, m, c, g, sb, 1n+I) == True{} : Bool},
    +ht_len: {U32.to_nat(t) == List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, I)))) : Nat},
    +hne: {SP.cells(m, S.ne_at(dep, c, gg), U32.to_nat(t)) == SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, I))) : +List<U32>},
    +hcm: {SP.cnt_matches(255n, m, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, I))) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdj: {SP.cnt_disj(dep, c, gg, idx) == True{} : Bool}) ->
  SP.cnt_step_inv_res(m0, m, SP.cnt_p012_step(m, dep, c, gg, fb, old, t),
    g, sb, dep, c, gg, I, rp, U32.add(t, U32.shrn(U32.sub(old, 1), 31n)), d, idx):
  match new_b:
    case True{}:
      +cb = S.cnt_at(dep, c, gg)
      +nb = S.ne_at(dep, c, gg)
      +R1 = SP.map_fb(m0, c, g, SP.cells(m0, sb, I))
      +D1 = SP.dedup_first(R1)
      +R2 = SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))
      +eR2 : {R2 == SP.snoc_u32(R1, fb) : +List<U32>} =
        Equal.trans(+List<U32>, R2,
          SP.map_fb(m0, c, g, SP.snoc_u32(SP.cells(m0, sb, I), EV.EV.vget(m0, EP.EP.at(sb, I)))),
          SP.snoc_u32(R1, fb),
          Equal.cong(+List<U32>, +List<U32>, z => SP.map_fb(m0, c, g, z),
            SP.cells(m0, sb, 1n+I),
            SP.snoc_u32(SP.cells(m0, sb, I), EV.EV.vget(m0, EP.EP.at(sb, I))),
            SP.cells_snoc(m0, sb, I)),
          Equal.trans(+List<U32>,
            SP.map_fb(m0, c, g, SP.snoc_u32(SP.cells(m0, sb, I), EV.EV.vget(m0, EP.EP.at(sb, I)))),
            SP.snoc_u32(R1, SP.fb_at(m0, c, g, EV.EV.vget(m0, EP.EP.at(sb, I)))),
            SP.snoc_u32(R1, fb),
            SP.map_fb_snoc(m0, c, g, SP.cells(m0, sb, I), EV.EV.vget(m0, EP.EP.at(sb, I))),
            Equal.cong(U32, +List<U32>, z => SP.snoc_u32(R1, z),
              SP.fb_at(m0, c, g, EV.EV.vget(m0, EP.EP.at(sb, I))), fb,
              Equal.sym(U32, fb, SP.fb_at(m0, c, g, EV.EV.vget(m0, EP.EP.at(sb, I))), efb))))
      +hold31 = SP.u32_lt_trans(old, 65536, 2147483648, hold_lt, {==})
      +hold30 = SP.u32_lt_trans(old, 65536, 1073741824, hold_lt, {==})
      +enew_u : {U32.shrn(U32.sub(old, 1), 31n) == 1 : U32} =
        Equal.trans(U32, A.lt01(old, 1), FA.FA.b01(U32.is_lt(old, 1)), 1,
          FA.FA.lt01_eq(old, 1, hold31, {==}),
          Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_lt(old, 1), True{},
            Equal.sym(Bool, True{}, U32.is_lt(old, 1), enew)))
      +old_zero_nat : {U32.to_nat(old) == 0n : Nat} =
        NatProof.Nat.eq_zero_of_le_zero(U32.to_nat(old),
          NatProof.Nat.is_le_of_lt_succ(U32.to_nat(old), 0n,
            SP.nat_lt_of_u32(old, 1, Equal.sym(Bool, True{}, U32.is_lt(old, 1), enew))))
      +hfb255 = SP.u32_lt_trans(fb, 243, 255, hfb243, {==})
      +hfb256 = SP.u32_lt_trans(fb, 243, 256, hfb243, {==})
      +ht256 = SP.u32_lt_trans(t, 244, 256, ht243, {==})
      +ecnt0 : {SP.count_u32(fb, R1) == 0n : Nat} =
        Equal.trans(Nat, SP.count_u32(fb, R1), U32.to_nat(EV.EV.vget(m, U32.add(cb, fb))), 0n,
          Equal.sym(Nat, U32.to_nat(EV.EV.vget(m, U32.add(cb, fb))), SP.count_u32(fb, R1),
            SP.cnt_matches_at(255n, m, dep, c, gg, R1, fb, {==}, hcm, SP.nat_lt_of_u32(fb, 255, hfb255))),
          Equal.trans(Nat, U32.to_nat(EV.EV.vget(m, U32.add(cb, fb))), U32.to_nat(old), 0n,
            Equal.cong(U32, Nat, z => U32.to_nat(z), EV.EV.vget(m, U32.add(cb, fb)), old,
              Equal.sym(U32, old, EV.EV.vget(m, U32.add(cb, fb)), hold_eq)), old_zero_nat))
      +hmem_f : {SP.mem_u32(fb, D1) == False{} : Bool} =
        Equal.trans(Bool, SP.mem_u32(fb, D1), SP.mem_u32(fb, R1), False{},
          SP.mem_dedup(fb, R1),
          SP.not_true_false(SP.mem_u32(fb, R1),
            Equal.trans(Bool, Bool.not(SP.mem_u32(fb, R1)), Nat.is_eq(SP.count_u32(fb, R1), 0n), True{},
              Equal.sym(Bool, Nat.is_eq(SP.count_u32(fb, R1), 0n), Bool.not(SP.mem_u32(fb, R1)),
                SP.count_zero_iff(fb, R1)),
              Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), SP.count_u32(fb, R1), 0n, ecnt0))))
      +eD2 : {SP.dedup_first(R2) == SP.snoc_u32(D1, fb) : +List<U32>} =
        Equal.trans(+List<U32>, SP.dedup_first(R2), SP.dedup_first(SP.snoc_u32(R1, fb)),
          SP.snoc_u32(D1, fb),
          Equal.cong(+List<U32>, +List<U32>, z => SP.dedup_first(z), R2, SP.snoc_u32(R1, fb), eR2),
          Equal.trans(+List<U32>, SP.dedup_first(SP.snoc_u32(R1, fb)),
            SP.snoc_if_new(D1, fb, SP.mem_u32(fb, D1)), SP.snoc_u32(D1, fb),
            SP.dedup_snoc(R1, fb),
            Equal.cong(Bool, +List<U32>, z => SP.snoc_if_new(D1, fb, z),
              SP.mem_u32(fb, D1), False{}, hmem_f)))
      +m3 = EV.EV.vset(m, U32.add(cb, fb), U32.inc(old))
      +m4_t = EV.EV.vset(m3, U32.add(nb, t), fb)
      +eneidx : {U32.add(U32.add(nb, 255),
                   U32.mul(U32.shrn(U32.sub(old, 1), 31n), U32.sub(U32.add(nb, t), U32.add(nb, 255))))
                 == U32.add(nb, t) : U32} =
        Equal.trans(U32, A.sel(U32.shrn(U32.sub(old, 1), 31n), U32.add(nb, t), U32.add(nb, 255)),
          A.sel(1, U32.add(nb, t), U32.add(nb, 255)), U32.add(nb, t),
          Equal.cong(U32, U32, z => A.sel(z, U32.add(nb, t), U32.add(nb, 255)),
            U32.shrn(U32.sub(old, 1), 31n), 1, enew_u),
          FA.FA.sel_true(U32.add(nb, t), U32.add(nb, 255)))
      +em4 : {SP.cnt_p012_step(m, dep, c, gg, fb, old, t) == m4_t : EV.EV.Tr} =
        Equal.cong(U32, EV.EV.Tr, z => EV.EV.vset(m3, z, fb),
          U32.add(U32.add(nb, 255), U32.mul(U32.shrn(U32.sub(old, 1), 31n), U32.sub(U32.add(nb, t), U32.add(nb, 255)))),
          U32.add(nb, t), eneidx)
      +et2 : {U32.add(t, U32.shrn(U32.sub(old, 1), 31n)) == U32.add(t, 1) : U32} =
        Equal.cong(U32, U32, z => U32.add(t, z), U32.shrn(U32.sub(old, 1), 31n), 1, enew_u)
      %Equal.sym(EV.EV.Tr, SP.cnt_p012_step(m, dep, c, gg, fb, old, t), m4_t, em4) :
        SP.cnt_step_inv_res(m0, m, _, g, sb, dep, c, gg, I, rp,
          U32.add(t, U32.shrn(U32.sub(old, 1), 31n)), d, idx)
      %Equal.sym(U32, U32.add(t, U32.shrn(U32.sub(old, 1), 31n)), U32.add(t, 1), et2) :
        SP.cnt_step_inv_res(m0, m, m4_t, g, sb, dep, c, gg, I, rp, _, d, idx)
      +hd3 = EV.EV.tdepth_vset(d, m, U32.add(cb, fb), U32.inc(old), hd)
      +hd4 = EV.EV.tdepth_vset(d, m3, U32.add(nb, t), fb, hd3)
      +hcnt_ge = SP.dfst(
                   {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(cb, fb))) == True{} : Bool},
                   {Nat.is_lt(U32.to_nat(U32.add(cb, fb)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
                   SP.cnt_bounds(dep, c, gg, fb, hlay, hdep, hfb256))
      +m1_g = GL.GL.le_next(G.off_cnt(c, gg), U32.mul(G.depths(), 256), G.off_off(c, gg), GL.GL.off_cnt_nat(c, gg, hlay))
      +m2_g = GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))
      +m3_g = GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay))
      +hne_ge : {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(nb, t))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_h2(c, gg)),
          U32.to_nat(U32.add(nb, t)),
          NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_h1(c, gg)),
            U32.to_nat(G.off_h2(c, gg)),
            NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_off(c, gg)),
              U32.to_nat(G.off_h1(c, gg)), m1_g, m2_g), m3_g),
          SP.dfst(
            {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(U32.add(nb, t))) == True{} : Bool},
            {Nat.is_lt(U32.to_nat(U32.add(nb, t)), U32.to_nat(G.off_ent(c, gg))) == True{} : Bool},
            SP.ne_bounds(dep, c, gg, t, hlay, hdep, ht256)))
      +hI1rp : {Nat.is_le(Nat.add(1n+I, rp), U32.to_nat(n)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(U32.to_nat(n), U32.to_nat(n), Nat.add(1n+I, rp),
          Equal.sym(Nat, Nat.add(1n+I, rp), U32.to_nat(n),
            Equal.trans(Nat, Nat.add(1n+I, rp), Nat.add(I, 1n+rp), U32.to_nat(n),
              SP.add_succ_shift(I, rp), hIrem)), NatProof.Nat.is_le_refl(U32.to_nat(n)))
      +hz_fb = SP.cnt_zf(d, dep, c, gg, fb, hlay, hdlt, hfit, hdep, hfb256)
      +hz_nt = SP.ne_zf(d, dep, c, gg, t, hlay, hdlt, hfit, hdep, ht256)
      +has3 = SP.agrees_slice_vset_ge_cnt(rp, d, m0, m, c, gg, sb, n, 1n+I, U32.add(cb, fb), U32.inc(old),
                hlay, hdlt, hfit, hc, hnle, hsb_lo, hsb_hi, hI1rp, hz_fb, hcnt_ge, hd, has_r)
      +has4 = SP.agrees_slice_vset_ge_cnt(rp, d, m0, m3, c, gg, sb, n, 1n+I, U32.add(nb, t), fb,
                hlay, hdlt, hfit, hc, hnle, hsb_lo, hsb_hi, hI1rp, hz_nt, hne_ge, hd3, has3)
      +hafb3 = SP.agrees_fb_slice_vset_ge_cnt(rp, d, m0, m, c, gg, g, sb, 1n+I, U32.add(cb, fb), U32.inc(old),
                 hlay, hdlt, hfit, hc, hgg, hg, hids_r, hz_fb, hcnt_ge, hd, hafb_r)
      +hafb4 = SP.agrees_fb_slice_vset_ge_cnt(rp, d, m0, m3, c, gg, g, sb, 1n+I, U32.add(nb, t), fb,
                 hlay, hdlt, hfit, hc, hgg, hg, hids_r, hz_nt, hne_ge, hd3, hafb3)
      +et1_nat : {U32.to_nat(U32.add(t, 1)) == 1n+U32.to_nat(t) : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.add(t, 1)), Nat.add(U32.to_nat(t), 1n), 1n+U32.to_nat(t),
          GL.GL.add_nat(t, 1, SP.u32_lt_trans(t, 244, 1073741824, ht243, {==}), {==}),
          Equal.trans(Nat, Nat.add(U32.to_nat(t), 1n), 1n+Nat.add(U32.to_nat(t), 0n), 1n+U32.to_nat(t),
            NatProof.NatPrf.add_succ(U32.to_nat(t), 0n),
            Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(t), 0n), U32.to_nat(t),
              NatProof.NatPrf.add_zero(U32.to_nat(t)))))
      +gt_len : {U32.to_nat(U32.add(t, 1)) == List.length(&2, U32, SP.dedup_first(R2)) : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.add(t, 1)), 1n+List.length(&2, U32, D1),
          List.length(&2, U32, SP.dedup_first(R2)),
          Equal.trans(Nat, U32.to_nat(U32.add(t, 1)), 1n+U32.to_nat(t), 1n+List.length(&2, U32, D1),
            et1_nat, Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(t), List.length(&2, U32, D1), ht_len)),
          Equal.trans(Nat, 1n+List.length(&2, U32, D1), List.length(&2, U32, SP.snoc_u32(D1, fb)),
            List.length(&2, U32, SP.dedup_first(R2)),
            Equal.sym(Nat, List.length(&2, U32, SP.snoc_u32(D1, fb)), 1n+List.length(&2, U32, D1),
              SP.len_snoc(D1, fb)),
            Equal.cong(+List<U32>, Nat, z => List.length(&2, U32, z),
              SP.snoc_u32(D1, fb), SP.dedup_first(R2),
              Equal.sym(+List<U32>, SP.dedup_first(R2), SP.snoc_u32(D1, fb), eD2))))
      +ene_pref : {SP.cells(m4_t, nb, U32.to_nat(t)) == D1 : +List<U32>} =
        Equal.trans(+List<U32>, SP.cells(m4_t, nb, U32.to_nat(t)), SP.cells(m3, nb, U32.to_nat(t)), D1,
          SP.cells_ne_vset_hi(U32.to_nat(t), d, m3, dep, c, gg, 0n, t, fb,
            hlay, hdlt, hfit, hdep, ht256, NatProof.Nat.is_le_refl(U32.to_nat(t)), hd3),
          Equal.trans(+List<U32>, SP.cells(m3, nb, U32.to_nat(t)), SP.cells(m, nb, U32.to_nat(t)), D1,
            SP.cells_ne_vset_diff(U32.to_nat(t), d, m, dep, c, gg, 0n, U32.add(cb, fb), U32.inc(old),
              hlay, hdlt, hfit, hdep,
              NatProof.Nat.is_le_of_lt(U32.to_nat(t), U32.to_nat(256), SP.nat_lt_of_u32(t, 256, ht256)),
              hz_fb, SP.out_range_ne_of_cnt(dep, c, gg, fb, hlay, hdep, hfb256), hd), hne))
      +et_fn : {U32.from_nat(U32.to_nat(t)) == t : U32} =
        SP.u32_eq_of_to_nat_eq(U32.from_nat(U32.to_nat(t)), t,
          SP.from_nat_to_nat_256(U32.to_nat(t), SP.nat_lt_of_u32(t, 256, ht256)))
      +ev_at_t : {EV.EV.vget(m4_t, EP.EP.at(nb, U32.to_nat(t))) == fb : U32} =
        Equal.trans(U32, EV.EV.vget(m4_t, EP.EP.at(nb, U32.to_nat(t))),
          EV.EV.vget(m4_t, U32.add(nb, t)), fb,
          Equal.cong(U32, U32, z => EV.EV.vget(m4_t, U32.add(nb, z)),
            U32.from_nat(U32.to_nat(t)), t, et_fn),
          EV.EV.vget_vset_same(d, m3, U32.add(nb, t), fb, hd3))
      +gne : {SP.cells(m4_t, nb, U32.to_nat(U32.add(t, 1))) == SP.dedup_first(R2) : +List<U32>} =
        Equal.trans(+List<U32>, SP.cells(m4_t, nb, U32.to_nat(U32.add(t, 1))),
          SP.snoc_u32(D1, fb), SP.dedup_first(R2),
          Equal.trans(+List<U32>, SP.cells(m4_t, nb, U32.to_nat(U32.add(t, 1))),
            SP.cells(m4_t, nb, 1n+U32.to_nat(t)), SP.snoc_u32(D1, fb),
            Equal.cong(Nat, +List<U32>, z => SP.cells(m4_t, nb, z),
              U32.to_nat(U32.add(t, 1)), 1n+U32.to_nat(t), et1_nat),
            Equal.trans(+List<U32>, SP.cells(m4_t, nb, 1n+U32.to_nat(t)),
              SP.snoc_u32(SP.cells(m4_t, nb, U32.to_nat(t)), EV.EV.vget(m4_t, EP.EP.at(nb, U32.to_nat(t)))),
              SP.snoc_u32(D1, fb),
              SP.cells_snoc(m4_t, nb, U32.to_nat(t)),
              Equal.trans(+List<U32>,
                SP.snoc_u32(SP.cells(m4_t, nb, U32.to_nat(t)), EV.EV.vget(m4_t, EP.EP.at(nb, U32.to_nat(t)))),
                SP.snoc_u32(D1, EV.EV.vget(m4_t, EP.EP.at(nb, U32.to_nat(t)))),
                SP.snoc_u32(D1, fb),
                Equal.cong(+List<U32>, +List<U32>,
                  z => SP.snoc_u32(z, EV.EV.vget(m4_t, EP.EP.at(nb, U32.to_nat(t)))),
                  SP.cells(m4_t, nb, U32.to_nat(t)), D1, ene_pref),
                Equal.cong(U32, +List<U32>, z => SP.snoc_u32(D1, z),
                  EV.EV.vget(m4_t, EP.EP.at(nb, U32.to_nat(t))), fb, ev_at_t)))),
          Equal.sym(+List<U32>, SP.dedup_first(R2), SP.snoc_u32(D1, fb), eD2))
      +gcm : {SP.cnt_matches(255n, m4_t, dep, c, gg, R2) == True{} : Bool} =
        Equal.trans(Bool, SP.cnt_matches(255n, m4_t, dep, c, gg, R2),
          SP.cnt_matches(255n, m4_t, dep, c, gg, SP.snoc_u32(R1, fb)), True{},
          Equal.cong(+List<U32>, Bool, z => SP.cnt_matches(255n, m4_t, dep, c, gg, z),
            R2, SP.snoc_u32(R1, fb), eR2),
          SP.cnt_matches_step(255n, d, m, dep, c, gg, R1, fb, old, t,
            hlay, hdlt, hfit, hdep, {==}, hfb255, ht256, hold30, hold_eq, hd, hcm))
      +gfr : {EV.EV.vget(m4_t, idx) == EV.EV.vget(m, idx) : U32} =
        Equal.trans(U32, EV.EV.vget(m4_t, idx), EV.EV.vget(m3, idx), EV.EV.vget(m, idx),
          EV.EV.vget_vset_diff(d, m3, U32.add(nb, t), idx, fb, hd3, hdlt, hz_nt, hzi,
            SP.cnt_disj_ne_ne(dep, c, gg, t, idx, hlay, hdep, ht256, hdj)),
          EV.EV.vget_vset_diff(d, m, U32.add(cb, fb), idx, U32.inc(old), hd, hdlt, hz_fb, hzi,
            SP.cnt_disj_ne_cnt(dep, c, gg, fb, idx, hlay, hdep, hfb256, hdj)))
      Arr.DPair{hd4, Arr.DPair{has4, Arr.DPair{hafb4, Arr.DPair{gt_len, Arr.DPair{gne, Arr.DPair{gcm, gfr}}}}}}
    case False{}:
      +cb = S.cnt_at(dep, c, gg)
      +nb = S.ne_at(dep, c, gg)
      +R1 = SP.map_fb(m0, c, g, SP.cells(m0, sb, I))
      +D1 = SP.dedup_first(R1)
      +R2 = SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))
      +eR2 : {R2 == SP.snoc_u32(R1, fb) : +List<U32>} =
        Equal.trans(+List<U32>, R2,
          SP.map_fb(m0, c, g, SP.snoc_u32(SP.cells(m0, sb, I), EV.EV.vget(m0, EP.EP.at(sb, I)))),
          SP.snoc_u32(R1, fb),
          Equal.cong(+List<U32>, +List<U32>, z => SP.map_fb(m0, c, g, z),
            SP.cells(m0, sb, 1n+I),
            SP.snoc_u32(SP.cells(m0, sb, I), EV.EV.vget(m0, EP.EP.at(sb, I))),
            SP.cells_snoc(m0, sb, I)),
          Equal.trans(+List<U32>,
            SP.map_fb(m0, c, g, SP.snoc_u32(SP.cells(m0, sb, I), EV.EV.vget(m0, EP.EP.at(sb, I)))),
            SP.snoc_u32(R1, SP.fb_at(m0, c, g, EV.EV.vget(m0, EP.EP.at(sb, I)))),
            SP.snoc_u32(R1, fb),
            SP.map_fb_snoc(m0, c, g, SP.cells(m0, sb, I), EV.EV.vget(m0, EP.EP.at(sb, I))),
            Equal.cong(U32, +List<U32>, z => SP.snoc_u32(R1, z),
              SP.fb_at(m0, c, g, EV.EV.vget(m0, EP.EP.at(sb, I))), fb,
              Equal.sym(U32, fb, SP.fb_at(m0, c, g, EV.EV.vget(m0, EP.EP.at(sb, I))), efb))))
      +hold31 = SP.u32_lt_trans(old, 65536, 2147483648, hold_lt, {==})
      +hold30 = SP.u32_lt_trans(old, 65536, 1073741824, hold_lt, {==})
      +enew_u : {U32.shrn(U32.sub(old, 1), 31n) == 0 : U32} =
        Equal.trans(U32, A.lt01(old, 1), FA.FA.b01(U32.is_lt(old, 1)), 0,
          FA.FA.lt01_eq(old, 1, hold31, {==}),
          Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_lt(old, 1), False{},
            Equal.sym(Bool, False{}, U32.is_lt(old, 1), enew)))
      +hfb255 = SP.u32_lt_trans(fb, 243, 255, hfb243, {==})
      +hfb256 = SP.u32_lt_trans(fb, 243, 256, hfb243, {==})
      +ht255 = SP.u32_lt_trans(t, 244, 255, ht243, {==})
      # `U32.is_lt(old, 1) == False{}` means `U32.to_nat(old) != 0n`, so `mem_u32(fb, D1) == True{}`.
      +hnot0 : {Nat.is_eq(U32.to_nat(old), 0n) == False{} : Bool} =
        SP.nat_is_eq_zero_false_of_lt1_false(U32.to_nat(old),
          Equal.trans(Bool, Nat.is_lt(U32.to_nat(old), 1n), U32.is_lt(old, 1), False{},
            Equal.sym(Bool, U32.is_lt(old, 1), Nat.is_lt(U32.to_nat(old), 1n), FU.FU.u32_is_lt_nat(old, 1)),
            Equal.sym(Bool, False{}, U32.is_lt(old, 1), enew)))
      +ecnt_eq : {SP.count_u32(fb, R1) == U32.to_nat(old) : Nat} =
        Equal.trans(Nat, SP.count_u32(fb, R1), U32.to_nat(EV.EV.vget(m, U32.add(cb, fb))), U32.to_nat(old),
          Equal.sym(Nat, U32.to_nat(EV.EV.vget(m, U32.add(cb, fb))), SP.count_u32(fb, R1),
            SP.cnt_matches_at(255n, m, dep, c, gg, R1, fb, {==}, hcm, SP.nat_lt_of_u32(fb, 255, hfb255))),
          Equal.cong(U32, Nat, z => U32.to_nat(z), EV.EV.vget(m, U32.add(cb, fb)), old,
            Equal.sym(U32, old, EV.EV.vget(m, U32.add(cb, fb)), hold_eq)))
      +hmem_t : {SP.mem_u32(fb, D1) == True{} : Bool} =
        Equal.trans(Bool, SP.mem_u32(fb, D1), SP.mem_u32(fb, R1), True{},
          SP.mem_dedup(fb, R1),
          SP.bool_true_of_not_false(SP.mem_u32(fb, R1),
            Equal.trans(Bool, Bool.not(SP.mem_u32(fb, R1)), Nat.is_eq(SP.count_u32(fb, R1), 0n), False{},
              Equal.sym(Bool, Nat.is_eq(SP.count_u32(fb, R1), 0n), Bool.not(SP.mem_u32(fb, R1)),
                SP.count_zero_iff(fb, R1)),
              Equal.trans(Bool, Nat.is_eq(SP.count_u32(fb, R1), 0n), Nat.is_eq(U32.to_nat(old), 0n), False{},
                Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), SP.count_u32(fb, R1), U32.to_nat(old), ecnt_eq),
                hnot0))))
      +eD2 : {SP.dedup_first(R2) == D1 : +List<U32>} =
        Equal.trans(+List<U32>, SP.dedup_first(R2), SP.dedup_first(SP.snoc_u32(R1, fb)), D1,
          Equal.cong(+List<U32>, +List<U32>, z => SP.dedup_first(z), R2, SP.snoc_u32(R1, fb), eR2),
          Equal.trans(+List<U32>, SP.dedup_first(SP.snoc_u32(R1, fb)),
            SP.snoc_if_new(D1, fb, SP.mem_u32(fb, D1)), D1,
            SP.dedup_snoc(R1, fb),
            Equal.cong(Bool, +List<U32>, z => SP.snoc_if_new(D1, fb, z),
              SP.mem_u32(fb, D1), True{}, hmem_t)))
      +m3 = EV.EV.vset(m, U32.add(cb, fb), U32.inc(old))
      +m4_s = EV.EV.vset(m3, U32.add(nb, 255), fb)
      +eneidx : {U32.add(U32.add(nb, 255),
                   U32.mul(U32.shrn(U32.sub(old, 1), 31n), U32.sub(U32.add(nb, t), U32.add(nb, 255))))
                 == U32.add(nb, 255) : U32} =
        Equal.trans(U32, A.sel(U32.shrn(U32.sub(old, 1), 31n), U32.add(nb, t), U32.add(nb, 255)),
          A.sel(0, U32.add(nb, t), U32.add(nb, 255)), U32.add(nb, 255),
          Equal.cong(U32, U32, z => A.sel(z, U32.add(nb, t), U32.add(nb, 255)),
            U32.shrn(U32.sub(old, 1), 31n), 0, enew_u),
          FA.FA.sel_false(U32.add(nb, t), U32.add(nb, 255)))
      +em4 : {SP.cnt_p012_step(m, dep, c, gg, fb, old, t) == m4_s : EV.EV.Tr} =
        Equal.cong(U32, EV.EV.Tr, z => EV.EV.vset(m3, z, fb),
          U32.add(U32.add(nb, 255), U32.mul(U32.shrn(U32.sub(old, 1), 31n), U32.sub(U32.add(nb, t), U32.add(nb, 255)))),
          U32.add(nb, 255), eneidx)
      +et2 : {U32.add(t, U32.shrn(U32.sub(old, 1), 31n)) == t : U32} =
        Equal.trans(U32, U32.add(t, U32.shrn(U32.sub(old, 1), 31n)), U32.add(t, 0), t,
          Equal.cong(U32, U32, z => U32.add(t, z), U32.shrn(U32.sub(old, 1), 31n), 0, enew_u),
          SP.u32_add_zero_r(t))
      %Equal.sym(EV.EV.Tr, SP.cnt_p012_step(m, dep, c, gg, fb, old, t), m4_s, em4) :
        SP.cnt_step_inv_res(m0, m, _, g, sb, dep, c, gg, I, rp,
          U32.add(t, U32.shrn(U32.sub(old, 1), 31n)), d, idx)
      %Equal.sym(U32, U32.add(t, U32.shrn(U32.sub(old, 1), 31n)), t, et2) :
        SP.cnt_step_inv_res(m0, m, m4_s, g, sb, dep, c, gg, I, rp, _, d, idx)
      +hd3 = EV.EV.tdepth_vset(d, m, U32.add(cb, fb), U32.inc(old), hd)
      +hd4 = EV.EV.tdepth_vset(d, m3, U32.add(nb, 255), fb, hd3)
      +hcnt_ge = SP.dfst(
                   {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(cb, fb))) == True{} : Bool},
                   {Nat.is_lt(U32.to_nat(U32.add(cb, fb)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
                   SP.cnt_bounds(dep, c, gg, fb, hlay, hdep, hfb256))
      +m1_g = GL.GL.le_next(G.off_cnt(c, gg), U32.mul(G.depths(), 256), G.off_off(c, gg), GL.GL.off_cnt_nat(c, gg, hlay))
      +m2_g = GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))
      +m3_g = GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay))
      +hne_ge : {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(nb, 255))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_h2(c, gg)),
          U32.to_nat(U32.add(nb, 255)),
          NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_h1(c, gg)),
            U32.to_nat(G.off_h2(c, gg)),
            NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_off(c, gg)),
              U32.to_nat(G.off_h1(c, gg)), m1_g, m2_g), m3_g),
          SP.dfst(
            {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(U32.add(nb, 255))) == True{} : Bool},
            {Nat.is_lt(U32.to_nat(U32.add(nb, 255)), U32.to_nat(G.off_ent(c, gg))) == True{} : Bool},
            SP.ne_bounds(dep, c, gg, 255, hlay, hdep, {==})))
      +hI1rp : {Nat.is_le(Nat.add(1n+I, rp), U32.to_nat(n)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(U32.to_nat(n), U32.to_nat(n), Nat.add(1n+I, rp),
          Equal.sym(Nat, Nat.add(1n+I, rp), U32.to_nat(n),
            Equal.trans(Nat, Nat.add(1n+I, rp), Nat.add(I, 1n+rp), U32.to_nat(n),
              SP.add_succ_shift(I, rp), hIrem)), NatProof.Nat.is_le_refl(U32.to_nat(n)))
      +hz_fb = SP.cnt_zf(d, dep, c, gg, fb, hlay, hdlt, hfit, hdep, hfb256)
      +hz_n255 = SP.ne_zf(d, dep, c, gg, 255, hlay, hdlt, hfit, hdep, {==})
      +has3 = SP.agrees_slice_vset_ge_cnt(rp, d, m0, m, c, gg, sb, n, 1n+I, U32.add(cb, fb), U32.inc(old),
                hlay, hdlt, hfit, hc, hnle, hsb_lo, hsb_hi, hI1rp, hz_fb, hcnt_ge, hd, has_r)
      +has4 = SP.agrees_slice_vset_ge_cnt(rp, d, m0, m3, c, gg, sb, n, 1n+I, U32.add(nb, 255), fb,
                hlay, hdlt, hfit, hc, hnle, hsb_lo, hsb_hi, hI1rp, hz_n255, hne_ge, hd3, has3)
      +hafb3 = SP.agrees_fb_slice_vset_ge_cnt(rp, d, m0, m, c, gg, g, sb, 1n+I, U32.add(cb, fb), U32.inc(old),
                 hlay, hdlt, hfit, hc, hgg, hg, hids_r, hz_fb, hcnt_ge, hd, hafb_r)
      +hafb4 = SP.agrees_fb_slice_vset_ge_cnt(rp, d, m0, m3, c, gg, g, sb, 1n+I, U32.add(nb, 255), fb,
                 hlay, hdlt, hfit, hc, hgg, hg, hids_r, hz_n255, hne_ge, hd3, hafb3)
      +gt_len : {U32.to_nat(t) == List.length(&2, U32, SP.dedup_first(R2)) : Nat} =
        Equal.trans(Nat, U32.to_nat(t), List.length(&2, U32, D1), List.length(&2, U32, SP.dedup_first(R2)),
          ht_len, Equal.cong(+List<U32>, Nat, z => List.length(&2, U32, z),
            D1, SP.dedup_first(R2), Equal.sym(+List<U32>, SP.dedup_first(R2), D1, eD2)))
      +gne : {SP.cells(m4_s, nb, U32.to_nat(t)) == SP.dedup_first(R2) : +List<U32>} =
        Equal.trans(+List<U32>, SP.cells(m4_s, nb, U32.to_nat(t)), D1, SP.dedup_first(R2),
          Equal.trans(+List<U32>, SP.cells(m4_s, nb, U32.to_nat(t)), SP.cells(m3, nb, U32.to_nat(t)), D1,
            SP.cells_ne_vset_hi(U32.to_nat(t), d, m3, dep, c, gg, 0n, 255, fb,
              hlay, hdlt, hfit, hdep, {==},
              NatProof.Nat.is_le_of_lt(U32.to_nat(t), U32.to_nat(255), SP.nat_lt_of_u32(t, 255, ht255)), hd3),
            Equal.trans(+List<U32>, SP.cells(m3, nb, U32.to_nat(t)), SP.cells(m, nb, U32.to_nat(t)), D1,
              SP.cells_ne_vset_diff(U32.to_nat(t), d, m, dep, c, gg, 0n, U32.add(cb, fb), U32.inc(old),
                hlay, hdlt, hfit, hdep,
                NatProof.Nat.is_le_of_lt(U32.to_nat(t), U32.to_nat(256),
                  SP.nat_lt_of_u32(t, 256, SP.u32_lt_trans(t, 244, 256, ht243, {==}))),
                hz_fb, SP.out_range_ne_of_cnt(dep, c, gg, fb, hlay, hdep, hfb256), hd), hne)),
          Equal.sym(+List<U32>, SP.dedup_first(R2), D1, eD2))
      +gcm : {SP.cnt_matches(255n, m4_s, dep, c, gg, R2) == True{} : Bool} =
        Equal.trans(Bool, SP.cnt_matches(255n, m4_s, dep, c, gg, R2),
          SP.cnt_matches(255n, m4_s, dep, c, gg, SP.snoc_u32(R1, fb)), True{},
          Equal.cong(+List<U32>, Bool, z => SP.cnt_matches(255n, m4_s, dep, c, gg, z),
            R2, SP.snoc_u32(R1, fb), eR2),
          SP.cnt_matches_step(255n, d, m, dep, c, gg, R1, fb, old, 255,
            hlay, hdlt, hfit, hdep, {==}, hfb255, {==}, hold30, hold_eq, hd, hcm))
      +gfr : {EV.EV.vget(m4_s, idx) == EV.EV.vget(m, idx) : U32} =
        Equal.trans(U32, EV.EV.vget(m4_s, idx), EV.EV.vget(m3, idx), EV.EV.vget(m, idx),
          EV.EV.vget_vset_diff(d, m3, U32.add(nb, 255), idx, fb, hd3, hdlt, hz_n255, hzi,
            SP.cnt_disj_ne_ne(dep, c, gg, 255, idx, hlay, hdep, {==}, hdj)),
          EV.EV.vget_vset_diff(d, m, U32.add(cb, fb), idx, U32.inc(old), hd, hdlt, hz_fb, hzi,
            SP.cnt_disj_ne_cnt(dep, c, gg, fb, idx, hlay, hdep, hfb256, hdj)))
      Arr.DPair{hd4, Arr.DPair{has4, Arr.DPair{hafb4, Arr.DPair{gt_len, Arr.DPair{gne, Arr.DPair{gcm, gfr}}}}}}


def SP.len_map_fb(+m: EV.EV.Tr, +c: U32, +g: U32, +xs: +List<U32>) ->
  {List.length(&2, U32, SP.map_fb(m, c, g, xs)) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, U32, SP.map_fb(m, c, g, t)),
        List.length(&2, U32, t), SP.len_map_fb(m, c, g, t))

def SP.fb_at_eq_of_word_eq(+m0: EV.EV.Tr, +m: EV.EV.Tr, +c: U32, +g: U32, +x: U32,
    +ew: {EV.EV.vget(m, U32.shrn(U32.add(U32.mul(g, c), x), 2n))
          == EV.EV.vget(m0, U32.shrn(U32.add(U32.mul(g, c), x), 2n)) : U32}) ->
  {SP.fb_at(m, c, g, x) == SP.fb_at(m0, c, g, x) : U32}:
  +fi = U32.add(U32.mul(g, c), x)
  +sh = U32.and(fi, 3)
  +hi = U32.sub(1, U32.shrn(U32.sub(sh, 2), 31n))
  Equal.cong(U32, U32,
    w => U32.and(
           U32.add(U32.add(w, U32.mul(hi, U32.sub(U32.shrn(w, 16n), w))),
             U32.mul(U32.and(sh, 1),
               U32.sub(U32.shrn(U32.add(w, U32.mul(hi, U32.sub(U32.shrn(w, 16n), w))), 8n),
                       U32.add(w, U32.mul(hi, U32.sub(U32.shrn(w, 16n), w)))))),
           255),
    EV.EV.vget(m, U32.shrn(fi, 2n)), EV.EV.vget(m0, U32.shrn(fi, 2n)), ew)

def SP.csir_depth(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +g: U32, +sb: U32, +dep: U32, +c: U32, +gg: U32,
    +I: Nat, +rp: Nat, +t2: U32, +d: Nat, +idx: U32,
    +p: SP.cnt_step_inv_res(m0, m, m4, g, sb, dep, c, gg, I, rp, t2, d, idx)) ->
  EV.EV.TDepth(d, m4):
  match p:
    case Arr.DPair{+a, _}:
      a

def SP.csir_as(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +g: U32, +sb: U32, +dep: U32, +c: U32, +gg: U32,
    +I: Nat, +rp: Nat, +t2: U32, +d: Nat, +idx: U32,
    +p: SP.cnt_step_inv_res(m0, m, m4, g, sb, dep, c, gg, I, rp, t2, d, idx)) ->
  {SP.agrees_slice(rp, m0, m4, sb, 1n+I) == True{} : Bool}:
  match p:
    case Arr.DPair{_, Arr.DPair{+a, _}}:
      a

def SP.csir_afb(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +g: U32, +sb: U32, +dep: U32, +c: U32, +gg: U32,
    +I: Nat, +rp: Nat, +t2: U32, +d: Nat, +idx: U32,
    +p: SP.cnt_step_inv_res(m0, m, m4, g, sb, dep, c, gg, I, rp, t2, d, idx)) ->
  {SP.agrees_fb_slice(rp, m0, m4, c, g, sb, 1n+I) == True{} : Bool}:
  match p:
    case Arr.DPair{_, Arr.DPair{_, Arr.DPair{+a, _}}}:
      a

def SP.csir_tlen(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +g: U32, +sb: U32, +dep: U32, +c: U32, +gg: U32,
    +I: Nat, +rp: Nat, +t2: U32, +d: Nat, +idx: U32,
    +p: SP.cnt_step_inv_res(m0, m, m4, g, sb, dep, c, gg, I, rp, t2, d, idx)) ->
  {U32.to_nat(t2) == List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I)))) : Nat}:
  match p:
    case Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, Arr.DPair{+a, _}}}}:
      a

def SP.csir_ne(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +g: U32, +sb: U32, +dep: U32, +c: U32, +gg: U32,
    +I: Nat, +rp: Nat, +t2: U32, +d: Nat, +idx: U32,
    +p: SP.cnt_step_inv_res(m0, m, m4, g, sb, dep, c, gg, I, rp, t2, d, idx)) ->
  {SP.cells(m4, S.ne_at(dep, c, gg), U32.to_nat(t2))
   == SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))) : +List<U32>}:
  match p:
    case Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, Arr.DPair{+a, _}}}}}:
      a

def SP.csir_cm(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +g: U32, +sb: U32, +dep: U32, +c: U32, +gg: U32,
    +I: Nat, +rp: Nat, +t2: U32, +d: Nat, +idx: U32,
    +p: SP.cnt_step_inv_res(m0, m, m4, g, sb, dep, c, gg, I, rp, t2, d, idx)) ->
  {SP.cnt_matches(255n, m4, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))) == True{} : Bool}:
  match p:
    case Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, Arr.DPair{+a, _}}}}}}:
      a

def SP.csir_fr(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +g: U32, +sb: U32, +dep: U32, +c: U32, +gg: U32,
    +I: Nat, +rp: Nat, +t2: U32, +d: Nat, +idx: U32,
    +p: SP.cnt_step_inv_res(m0, m, m4, g, sb, dep, c, gg, I, rp, t2, d, idx)) ->
  {EV.EV.vget(m4, idx) == EV.EV.vget(m, idx) : U32}:
  match p:
    case Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, +a}}}}}}:
      a

# Shared single-iteration step from Phase 0 (`rem = 1n+rp`) returning both
# `SP.cnt_step_inv_res` and the updated prefix bound `hfb_pref2`.
def SP.cnt_p0_step_call(+d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +g: U32, +sb: U32, +n: U32, +dep: U32, +c: U32, +gg: U32,
    +I: Nat, +rp: Nat, +t: U32, +val: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hIrem: {Nat.add(I, 1n+rp) == U32.to_nat(n) : Nat},
    +hval: {val == EV.EV.vget(m0, EP.EP.at(sb, I)) : U32},
    +hids: {SP.list_all_lt(c, SP.cells_from(m0, sb, 1n+rp, I)) == True{} : Bool},
    +hfb_pref: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, I))) == True{} : Bool},
    +hfb_rem: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells_from(m0, sb, 1n+rp, I))) == True{} : Bool},
    +has: {SP.agrees_slice(1n+rp, m0, m, sb, I) == True{} : Bool},
    +hafb: {SP.agrees_fb_slice(1n+rp, m0, m, c, g, sb, I) == True{} : Bool},
    +ht_len: {U32.to_nat(t) == List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, I)))) : Nat},
    +hne: {SP.cells(m, S.ne_at(dep, c, gg), U32.to_nat(t)) == SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, I))) : +List<U32>},
    +hcm: {SP.cnt_matches(255n, m, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, I))) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdj: {SP.cnt_disj(dep, c, gg, idx) == True{} : Bool}) ->
  Arr.Arr.DPair<
    SP.cnt_step_inv_res(m0, m,
      SP.cnt_p012_step(m, dep, c, gg, SP.fb_at(m, c, g, val),
        EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), SP.fb_at(m, c, g, val))), t),
      g, sb, dep, c, gg, I, rp,
      U32.add(t, U32.shrn(U32.sub(EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), SP.fb_at(m, c, g, val))), 1), 31n)),
      d, idx),
    {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))) == True{} : Bool}>:
  +x0 = EV.EV.vget(m0, EP.EP.at(sb, I))
  +fb0 = SP.fb_at(m0, c, g, x0)
  +fb = SP.fb_at(m, c, g, val)
  +old = EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), fb))
  +wid0 = U32.shrn(U32.add(U32.mul(g, c), x0), 2n)
  +hids_r = Logic.Proof.and_true_r(U32.is_lt(x0, c), SP.list_all_lt(c, SP.cells_from(m0, sb, rp, 1n+I)), hids)
  +hfb0_243 = Logic.Proof.and_true_l(U32.is_lt(fb0, 243),
                SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells_from(m0, sb, rp, 1n+I))), hfb_rem)
  +has_r = Logic.Proof.and_true_r(U32.is_eq(EV.EV.vget(m, EP.EP.at(sb, I)), x0),
             SP.agrees_slice(rp, m0, m, sb, 1n+I), has)
  +hafb_h = Logic.Proof.and_true_l(U32.is_eq(EV.EV.vget(m, wid0), EV.EV.vget(m0, wid0)),
              SP.agrees_fb_slice(rp, m0, m, c, g, sb, 1n+I), hafb)
  +hafb_r = Logic.Proof.and_true_r(U32.is_eq(EV.EV.vget(m, wid0), EV.EV.vget(m0, wid0)),
              SP.agrees_fb_slice(rp, m0, m, c, g, sb, 1n+I), hafb)
  +ew : {EV.EV.vget(m, wid0) == EV.EV.vget(m0, wid0) : U32} =
    Arr.Arr.u32_is_eq_true(EV.EV.vget(m, wid0), EV.EV.vget(m0, wid0), hafb_h)
  +efb : {fb == fb0 : U32} =
    Equal.trans(U32, fb, SP.fb_at(m, c, g, x0), fb0,
      Equal.cong(U32, U32, z => SP.fb_at(m, c, g, z), val, x0, hval),
      SP.fb_at_eq_of_word_eq(m0, m, c, g, x0, ew))
  +hfb243 : {U32.is_lt(fb, 243) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(fb, 243), U32.is_lt(fb0, 243), True{},
      Equal.cong(U32, Bool, z => U32.is_lt(z, 243), fb, fb0, efb), hfb0_243)
  +hfb255 : {U32.is_lt(fb, 255) == True{} : Bool} = SP.u32_lt_trans(fb, 243, 255, hfb243, {==})
  +R1 = SP.map_fb(m0, c, g, SP.cells(m0, sb, I))
  +D1 = SP.dedup_first(R1)
  +ht243 : {U32.is_lt(t, 244) == True{} : Bool} =
    SP.u32_lt_of_nat(t, 244,
      NatProof.Nat.is_le_lt_trans(U32.to_nat(t), U32.to_nat(243), U32.to_nat(244),
        NatProof.Nat.is_le_eq_l(U32.to_nat(243), List.length(&2, U32, D1), U32.to_nat(t),
          Equal.sym(Nat, U32.to_nat(t), List.length(&2, U32, D1), ht_len),
          SP.dedup_len_le_243(R1, hfb_pref)),
        SP.nat_lt_of_u32(243, 244, {==})))
  +hI_lt_n : {Nat.is_lt(I, U32.to_nat(n)) == True{} : Bool} =
    SP.nat_lt_of_succ_le(I, U32.to_nat(n),
      NatProof.Nat.is_le_eq_r(1n+I, Nat.add(I, 1n+rp), U32.to_nat(n), hIrem, SP.succ_le_add_succ(I, rp)))
  +hn65 : {U32.is_lt(n, 65536) == True{} : Bool} = SP.u32_le_lt_trans(n, c, 65536, hnle, hc)
  +eold_cnt : {U32.to_nat(old) == SP.count_u32(fb, R1) : Nat} =
    SP.cnt_matches_at(255n, m, dep, c, gg, R1, fb, {==}, hcm, SP.nat_lt_of_u32(fb, 255, hfb255))
  +elenR1 : {List.length(&2, U32, R1) == I : Nat} =
    Equal.trans(Nat, List.length(&2, U32, R1), List.length(&2, U32, SP.cells(m0, sb, I)), I,
      SP.len_map_fb(m0, c, g, SP.cells(m0, sb, I)), SP.len_cells_from(I, m0, sb, 0n))
  +hold_le_I : {Nat.is_le(U32.to_nat(old), I) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(U32.to_nat(old), List.length(&2, U32, R1), I, elenR1,
      NatProof.Nat.is_le_eq_l(List.length(&2, U32, R1), SP.count_u32(fb, R1), U32.to_nat(old),
        Equal.sym(Nat, U32.to_nat(old), SP.count_u32(fb, R1), eold_cnt), SP.count_le_len(fb, R1)))
  +hold_lt : {U32.is_lt(old, 65536) == True{} : Bool} =
    SP.u32_lt_of_nat(old, 65536,
      SP.nat_lt_trans(U32.to_nat(old), U32.to_nat(n), U32.to_nat(65536),
        NatProof.Nat.is_le_lt_trans(U32.to_nat(old), I, U32.to_nat(n), hold_le_I, hI_lt_n),
        SP.nat_lt_of_u32(n, 65536, hn65)))
  +res = SP.cnt_iter_step_b(d, m0, m, g, sb, n, dep, c, gg, I, rp, t, fb, old, idx,
           U32.is_lt(old, 1), {==},
           hlay, hdlt, hfit, hdep, hc, hgg, hg, hnle, hsb_lo, hsb_hi, hIrem,
           hfb243, efb, {==}, hold_lt, ht243, hids_r, has_r, hafb_r, ht_len, hne, hcm, hd, hzi, hdj)
  +eR2 : {SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I)) == SP.snoc_u32(R1, fb0) : +List<U32>} =
    Equal.trans(+List<U32>, SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I)),
      SP.map_fb(m0, c, g, SP.snoc_u32(SP.cells(m0, sb, I), x0)), SP.snoc_u32(R1, fb0),
      Equal.cong(+List<U32>, +List<U32>, z => SP.map_fb(m0, c, g, z),
        SP.cells(m0, sb, 1n+I), SP.snoc_u32(SP.cells(m0, sb, I), x0), SP.cells_snoc(m0, sb, I)),
      SP.map_fb_snoc(m0, c, g, SP.cells(m0, sb, I), x0))
  +hfb_pref2 : {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))) == True{} : Bool} =
    Equal.trans(Bool,
      SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))),
      SP.list_all_lt(243, SP.snoc_u32(R1, fb0)), True{},
      Equal.cong(+List<U32>, Bool, z => SP.list_all_lt(243, z),
        SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I)), SP.snoc_u32(R1, fb0), eR2),
      SP.all_lt_snoc(243, R1, fb0, hfb_pref, hfb0_243))
  Arr.DPair{res, hfb_pref2}

# Main Phase 0..3 loop induction: proves both `SP.CntPost` and frame at `idx`.
def SP.cntv_p0_run(rem: Nat, fuel: Nat, +d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +g: U32, +sb: U32, +n: U32, +dep: U32, +c: U32, +gg: U32,
    +j: U32, +lim: U32, +i: U32, +I: Nat, +t: U32, +dup: U32, +hw: U32,
    +n3: U32, +sq: U32, +x: U32, +r: U32, +val: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, rem) == True{} : Bool},
    +hfuel: {Nat.is_le(Nat.add(Nat.mul(rem, 3n), 1n), fuel) == True{} : Bool},
    +hIrem: {Nat.add(I, rem) == U32.to_nat(n) : Nat},
    +hi_nat: {U32.to_nat(i) == I : Nat},
    +hval: {val == EV.EV.vget(m0, EP.EP.at(sb, I)) : U32},
    +hids: {SP.list_all_lt(c, SP.cells_from(m0, sb, rem, I)) == True{} : Bool},
    +hfb_pref: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, I))) == True{} : Bool},
    +hfb_rem: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells_from(m0, sb, rem, I))) == True{} : Bool},
    +has: {SP.agrees_slice(rem, m0, m, sb, I) == True{} : Bool},
    +hafb: {SP.agrees_fb_slice(rem, m0, m, c, g, sb, I) == True{} : Bool},
    +ht_len: {U32.to_nat(t) == List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, I)))) : Nat},
    +hne: {SP.cells(m, S.ne_at(dep, c, gg), U32.to_nat(t)) == SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, I))) : +List<U32>},
    +hcm: {SP.cnt_matches(255n, m, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, I))) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdj: {SP.cnt_disj(dep, c, gg, idx) == True{} : Bool}) ->
  Arr.Arr.DPair<
    SP.CntPost(m0,
      SP.cntv(fuel, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
        t, dup, hw, n3, sq, x, r, m, val), g, sb, n, dep, c, gg),
    {EV.EV.vget(
       SP.cntv(fuel, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
         t, dup, hw, n3, sq, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>:
  match rem fuel:
    case 0n _:
      Empty.absurd(
        Arr.Arr.DPair<
          SP.CntPost(m0, SP.cntv(fuel, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), g, sb, n, dep, c, gg),
          {EV.EV.vget(SP.cntv(fuel, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hpos))
    case 1n 0n:
      Empty.absurd(
        Arr.Arr.DPair<
          SP.CntPost(m0, SP.cntv(0n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), g, sb, n, dep, c, gg),
          {EV.EV.vget(SP.cntv(0n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 1n 1n:
      Empty.absurd(
        Arr.Arr.DPair<
          SP.CntPost(m0, SP.cntv(1n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), g, sb, n, dep, c, gg),
          {EV.EV.vget(SP.cntv(1n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 1n 2n:
      Empty.absurd(
        Arr.Arr.DPair<
          SP.CntPost(m0, SP.cntv(2n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), g, sb, n, dep, c, gg),
          {EV.EV.vget(SP.cntv(2n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 1n 3n:
      Empty.absurd(
        Arr.Arr.DPair<
          SP.CntPost(m0, SP.cntv(3n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), g, sb, n, dep, c, gg),
          {EV.EV.vget(SP.cntv(3n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 1n 4n++f4:
      +hn65 : {U32.is_lt(n, 65536) == True{} : Bool} = SP.u32_le_lt_trans(n, c, 65536, hnle, hc)
      +hI_lt_n : {Nat.is_lt(I, U32.to_nat(n)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(I, U32.to_nat(n),
          NatProof.Nat.is_le_eq_r(1n+I, Nat.add(I, 1n), U32.to_nat(n), hIrem, SP.succ_le_add_succ(I, 0n)))
      +hi65 : {U32.is_lt(i, 65536) == True{} : Bool} =
        SP.u32_lt_of_nat(i, 65536,
          SP.nat_lt_trans(U32.to_nat(i), U32.to_nat(n), U32.to_nat(65536),
            SP.nat_lt_eq_l(I, U32.to_nat(i), U32.to_nat(n),
              Equal.sym(Nat, U32.to_nat(i), I, hi_nat), hI_lt_n),
            SP.nat_lt_of_u32(n, 65536, hn65)))
      +hi31 = SP.u32_lt_trans(i, 65536, 2147483648, hi65, {==})
      +hi30 = SP.u32_lt_trans(i, 65536, 1073741824, hi65, {==})
      +i2 = U32.inc(i)
      +e1I : {1n+I == U32.to_nat(n) : Nat} =
        Equal.trans(Nat, 1n+I, Nat.add(I, 1n), U32.to_nat(n),
          Equal.trans(Nat, 1n+I, 1n+Nat.add(I, 0n), Nat.add(I, 1n),
            Equal.cong(Nat, Nat, z => 1n+z, I, Nat.add(I, 0n),
              Equal.sym(Nat, Nat.add(I, 0n), I, NatProof.NatPrf.add_zero(I))),
            Equal.sym(Nat, Nat.add(I, 1n), 1n+Nat.add(I, 0n), NatProof.NatPrf.add_succ(I, 0n))),
          hIrem)
      +ei2_nat : {U32.to_nat(i2) == U32.to_nat(n) : Nat} =
        Equal.trans(Nat, U32.to_nat(i2), 1n+U32.to_nat(i), U32.to_nat(n),
          SP.u32_inc_nat_of_lt30(i, hi30),
          Equal.trans(Nat, 1n+U32.to_nat(i), 1n+I, U32.to_nat(n),
            Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(i), I, hi_nat), e1I))
      +ei2_n : {i2 == n : U32} = SP.u32_eq_of_to_nat_eq(i2, n, ei2_nat)
      +hn31 = SP.u32_lt_trans(n, 65536, 2147483648, hn65, {==})
      +hi2_31 : {U32.is_lt(i2, 2147483648) == True{} : Bool} =
        Equal.trans(Bool, U32.is_lt(i2, 2147483648), U32.is_lt(n, 2147483648), True{},
          Equal.cong(U32, Bool, z => U32.is_lt(z, 2147483648), i2, n, ei2_n), hn31)
      +ege : {U32.is_ge(i2, n) == True{} : Bool} =
        Equal.trans(Bool, U32.is_ge(i2, n), U32.is_ge(n, n), True{},
          Equal.cong(U32, Bool, z => U32.is_ge(z, n), i2, n, ei2_n), SP.u32_ge_refl(n))
      +elast : {U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)) == 1 : U32} =
        Equal.trans(U32, A.ge01(i2, n), FA.FA.b01(U32.is_ge(i2, n)), 1,
          FA.FA.ge01_eq(i2, n, hi2_31, hn31),
          Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_ge(i2, n), True{}, ege))
      +eph3 : {U32.mul(U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 3) == 3 : U32} =
        Equal.cong(U32, U32, z => U32.mul(z, 3), U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 1, elast)
      +fb = SP.fb_at(m, c, g, val)
      +old = EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), fb))
      +m4 = SP.cnt_p012_step(m, dep, c, gg, fb, old, t)
      +t2 = U32.add(t, U32.shrn(U32.sub(old, 1), 31n))
      +dup2 = U32.add(dup, U32.sub(1, U32.shrn(U32.sub(old, 1), 31n)))
      +hw2 = U32.or(hw, U32.sub(1, U32.or(U32.shrn(U32.sub(fb, 121), 31n),
                                          U32.shrn(U32.sub(121, fb), 31n))))
      +n3_2 = U32.add(n3, U32.sub(1, U32.or(U32.shrn(U32.sub(old, 2), 31n),
                                            U32.shrn(U32.sub(2, old), 31n))))
      +sq2 = U32.add(sq, U32.add(U32.mul(old, 2), 1))
      +e3 = SP.cnt_three_step(1n+f4, j, lim, g, i, n, sb, dep, c, gg,
              t, dup, hw, n3, sq, x, r, m, val, hi31)
      +eend : {SP.cntv(4n+f4, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
                 t, dup, hw, n3, sq, x, r, m, val)
               == SP.cnt_p3_step(m4, dep, c, gg, t2, dup2, hw2, n3_2, sq2) : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr,
          SP.cntv(4n+f4, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val),
          SP.cntv(1n+f4, U32.mul(U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 3),
            0, lim, g, i2, n, sb, SP.noskip(), dep, c, gg,
            t2, dup2, hw2, n3_2, sq2, 0, 0, m4,
            EV.EV.vget(m4, U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))),
                                   U32.add(sb, i2)))),
          SP.cnt_p3_step(m4, dep, c, gg, t2, dup2, hw2, n3_2, sq2),
          e3,
          Equal.cong(U32, EV.EV.Tr,
            z => SP.cntv(1n+f4, z, 0, lim, g, i2, n, sb, SP.noskip(), dep, c, gg,
                   t2, dup2, hw2, n3_2, sq2, 0, 0, m4,
                   EV.EV.vget(m4, U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))),
                                          U32.add(sb, i2)))),
            U32.mul(U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 3), 3, eph3))
      +step = SP.cnt_p0_step_call(d, m0, m, g, sb, n, dep, c, gg, I, 0n, t, val, idx,
                hlay, hdlt, hfit, hdep, hc, hgg, hg, hnle, hsb_lo, hsb_hi, hIrem, hval,
                hids, hfb_pref, hfb_rem, has, hafb, ht_len, hne, hcm, hd, hzi, hdj)
      +sres = SP.dfst(
                SP.cnt_step_inv_res(m0, m, m4, g, sb, dep, c, gg, I, 0n, t2, d, idx),
                {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))) == True{} : Bool},
                step)
      +hfb_pref2 = SP.dsnd(
                     SP.cnt_step_inv_res(m0, m, m4, g, sb, dep, c, gg, I, 0n, t2, d, idx),
                     {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))) == True{} : Bool},
                     step)
      +hd4 = SP.csir_depth(m0, m, m4, g, sb, dep, c, gg, I, 0n, t2, d, idx, sres)
      +gt2_len = SP.csir_tlen(m0, m, m4, g, sb, dep, c, gg, I, 0n, t2, d, idx, sres)
      +gne2 = SP.csir_ne(m0, m, m4, g, sb, dep, c, gg, I, 0n, t2, d, idx, sres)
      +gcm2 = SP.csir_cm(m0, m, m4, g, sb, dep, c, gg, I, 0n, t2, d, idx, sres)
      +gfr4 = SP.csir_fr(m0, m, m4, g, sb, dep, c, gg, I, 0n, t2, d, idx, sres)
      +ht2_len_n : {U32.to_nat(t2) == List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))))) : Nat} =
        Equal.trans(Nat, U32.to_nat(t2),
          List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I)))),
          List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))))),
          gt2_len,
          Equal.cong(Nat, Nat, z => List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, z)))),
            1n+I, U32.to_nat(n), e1I))
      +gne2_n : {SP.cells(m4, S.ne_at(dep, c, gg), U32.to_nat(t2))
                 == SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) : +List<U32>} =
        Equal.trans(+List<U32>, SP.cells(m4, S.ne_at(dep, c, gg), U32.to_nat(t2)),
          SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))),
          SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))),
          gne2,
          Equal.cong(Nat, +List<U32>, z => SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, z))),
            1n+I, U32.to_nat(n), e1I))
      +gcm2_n : {SP.cnt_matches(255n, m4, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool} =
        Equal.trans(Bool, SP.cnt_matches(255n, m4, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))),
          SP.cnt_matches(255n, m4, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))), True{},
          Equal.cong(Nat, Bool, z => SP.cnt_matches(255n, m4, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, z))),
            U32.to_nat(n), 1n+I, Equal.sym(Nat, 1n+I, U32.to_nat(n), e1I)), gcm2)
      +ht2_255 : {U32.is_lt(t2, 255) == True{} : Bool} =
        SP.u32_lt_of_nat(t2, 255,
          NatProof.Nat.is_le_lt_trans(U32.to_nat(t2), U32.to_nat(243), U32.to_nat(255),
            NatProof.Nat.is_le_eq_l(U32.to_nat(243),
              List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I)))), U32.to_nat(t2),
              Equal.sym(Nat, U32.to_nat(t2),
                List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I)))), gt2_len),
              SP.dedup_len_le_243(SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I)), hfb_pref2)),
            SP.nat_lt_of_u32(243, 255, {==})))
      +m_p3 = SP.cnt_p3_step(m4, dep, c, gg, t2, dup2, hw2, n3_2, sq2)
      +p3 = SP.cnt_p3_post(d, m0, m4, g, sb, n, dep, c, gg, t2, dup2, hw2, n3_2, sq2, idx,
              hlay, hdlt, hfit, hdep, ht2_255, ht2_len_n, gne2_n, gcm2_n, hd4, hzi, hdj)
      +hp3_post = SP.dfst(SP.CntPost(m0, m_p3, g, sb, n, dep, c, gg),
                    {EV.EV.vget(m_p3, idx) == EV.EV.vget(m4, idx) : U32}, p3)
      +hp3_fr = SP.dsnd(SP.CntPost(m0, m_p3, g, sb, n, dep, c, gg),
                  {EV.EV.vget(m_p3, idx) == EV.EV.vget(m4, idx) : U32}, p3)
      +gfr_end : {EV.EV.vget(m_p3, idx) == EV.EV.vget(m, idx) : U32} =
        Equal.trans(U32, EV.EV.vget(m_p3, idx), EV.EV.vget(m4, idx), EV.EV.vget(m, idx), hp3_fr, gfr4)
      %Equal.sym(EV.EV.Tr,
         SP.cntv(4n+f4, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg, t, dup, hw, n3, sq, x, r, m, val),
         m_p3, eend) :
        Arr.Arr.DPair<
          SP.CntPost(m0, _, g, sb, n, dep, c, gg),
          {EV.EV.vget(_, idx) == EV.EV.vget(m, idx) : U32}>
      Arr.DPair{hp3_post, gfr_end}
    case 2n++rpp 0n:
      Empty.absurd(
        Arr.Arr.DPair<
          SP.CntPost(m0, SP.cntv(0n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), g, sb, n, dep, c, gg),
          {EV.EV.vget(SP.cntv(0n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 2n++rpp 1n:
      Empty.absurd(
        Arr.Arr.DPair<
          SP.CntPost(m0, SP.cntv(1n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), g, sb, n, dep, c, gg),
          {EV.EV.vget(SP.cntv(1n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 2n++rpp 2n:
      Empty.absurd(
        Arr.Arr.DPair<
          SP.CntPost(m0, SP.cntv(2n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), g, sb, n, dep, c, gg),
          {EV.EV.vget(SP.cntv(2n, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 2n++rpp 3n++f3:
      +hn65 : {U32.is_lt(n, 65536) == True{} : Bool} = SP.u32_le_lt_trans(n, c, 65536, hnle, hc)
      +hI_lt_n : {Nat.is_lt(I, U32.to_nat(n)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(I, U32.to_nat(n),
          NatProof.Nat.is_le_eq_r(1n+I, Nat.add(I, 2n+rpp), U32.to_nat(n), hIrem, SP.succ_le_add_succ(I, 1n+rpp)))
      +hi65 : {U32.is_lt(i, 65536) == True{} : Bool} =
        SP.u32_lt_of_nat(i, 65536,
          SP.nat_lt_trans(U32.to_nat(i), U32.to_nat(n), U32.to_nat(65536),
            SP.nat_lt_eq_l(I, U32.to_nat(i), U32.to_nat(n),
              Equal.sym(Nat, U32.to_nat(i), I, hi_nat), hI_lt_n),
            SP.nat_lt_of_u32(n, 65536, hn65)))
      +hi31 = SP.u32_lt_trans(i, 65536, 2147483648, hi65, {==})
      +hi30 = SP.u32_lt_trans(i, 65536, 1073741824, hi65, {==})
      +i2 = U32.inc(i)
      +hi2_nat : {U32.to_nat(i2) == 1n+I : Nat} =
        Equal.trans(Nat, U32.to_nat(i2), 1n+U32.to_nat(i), 1n+I,
          SP.u32_inc_nat_of_lt30(i, hi30), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(i), I, hi_nat))
      +hIrem2 : {Nat.add(1n+I, 1n+rpp) == U32.to_nat(n) : Nat} =
        Equal.trans(Nat, Nat.add(1n+I, 1n+rpp), Nat.add(I, 2n+rpp), U32.to_nat(n),
          SP.add_succ_shift(I, 1n+rpp), hIrem)
      +hI2_lt_n : {Nat.is_lt(1n+I, U32.to_nat(n)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(1n+I, U32.to_nat(n),
          NatProof.Nat.is_le_eq_r(2n+I, Nat.add(1n+I, 1n+rpp), U32.to_nat(n),
            hIrem2, SP.succ_le_add_succ(1n+I, rpp)))
      +hi2_lt_n : {U32.is_lt(i2, n) == True{} : Bool} =
        SP.u32_lt_of_nat(i2, n,
          SP.nat_lt_eq_l(1n+I, U32.to_nat(i2), U32.to_nat(n),
            Equal.sym(Nat, U32.to_nat(i2), 1n+I, hi2_nat), hI2_lt_n))
      +hn31 = SP.u32_lt_trans(n, 65536, 2147483648, hn65, {==})
      +hi2_31 = SP.u32_lt_trans(i2, n, 2147483648, hi2_lt_n, hn31)
      +ege : {U32.is_ge(i2, n) == False{} : Bool} = SP.u32_ge_false_of_lt(i2, n, hi2_lt_n)
      +elast : {U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)) == 0 : U32} =
        Equal.trans(U32, A.ge01(i2, n), FA.FA.b01(U32.is_ge(i2, n)), 0,
          FA.FA.ge01_eq(i2, n, hi2_31, hn31),
          Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_ge(i2, n), False{}, ege))
      +eph0 : {U32.mul(U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 3) == 0 : U32} =
        Equal.cong(U32, U32, z => U32.mul(z, 3), U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 0, elast)
      +eidx2 : {U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))), U32.add(sb, i2))
                == U32.add(sb, i2) : U32} =
        Equal.trans(U32,
          U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))), U32.add(sb, i2)),
          U32.mul(1, U32.add(sb, i2)), U32.add(sb, i2),
          Equal.cong(U32, U32, z => U32.mul(U32.sub(1, z), U32.add(sb, i2)),
            U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 0, elast),
          SP.u32_mul_one_l(U32.add(sb, i2)))
      +fb = SP.fb_at(m, c, g, val)
      +old = EV.EV.vget(m, U32.add(S.cnt_at(dep, c, gg), fb))
      +m4 = SP.cnt_p012_step(m, dep, c, gg, fb, old, t)
      +t2 = U32.add(t, U32.shrn(U32.sub(old, 1), 31n))
      +dup2 = U32.add(dup, U32.sub(1, U32.shrn(U32.sub(old, 1), 31n)))
      +hw2 = U32.or(hw, U32.sub(1, U32.or(U32.shrn(U32.sub(fb, 121), 31n),
                                          U32.shrn(U32.sub(121, fb), 31n))))
      +n3_2 = U32.add(n3, U32.sub(1, U32.or(U32.shrn(U32.sub(old, 2), 31n),
                                            U32.shrn(U32.sub(2, old), 31n))))
      +sq2 = U32.add(sq, U32.add(U32.mul(old, 2), 1))
      +e3 = SP.cnt_three_step(f3, j, lim, g, i, n, sb, dep, c, gg,
              t, dup, hw, n3, sq, x, r, m, val, hi31)
      +enext : {SP.cntv(3n+f3, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
                  t, dup, hw, n3, sq, x, r, m, val)
                == SP.cntv(f3, 0, 0, lim, g, i2, n, sb, SP.noskip(), dep, c, gg,
                     t2, dup2, hw2, n3_2, sq2, 0, 0, m4, EV.EV.vget(m4, U32.add(sb, i2))) : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr,
          SP.cntv(3n+f3, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
            t, dup, hw, n3, sq, x, r, m, val),
          SP.cntv(f3, 0, 0, lim, g, i2, n, sb, SP.noskip(), dep, c, gg,
            t2, dup2, hw2, n3_2, sq2, 0, 0, m4,
            EV.EV.vget(m4, U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))),
                                   U32.add(sb, i2)))),
          SP.cntv(f3, 0, 0, lim, g, i2, n, sb, SP.noskip(), dep, c, gg,
            t2, dup2, hw2, n3_2, sq2, 0, 0, m4, EV.EV.vget(m4, U32.add(sb, i2))),
          Equal.trans(EV.EV.Tr,
            SP.cntv(3n+f3, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg,
              t, dup, hw, n3, sq, x, r, m, val),
            SP.cntv(f3, U32.mul(U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 3),
              0, lim, g, i2, n, sb, SP.noskip(), dep, c, gg,
              t2, dup2, hw2, n3_2, sq2, 0, 0, m4,
              EV.EV.vget(m4, U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))),
                                     U32.add(sb, i2)))),
            SP.cntv(f3, 0, 0, lim, g, i2, n, sb, SP.noskip(), dep, c, gg,
              t2, dup2, hw2, n3_2, sq2, 0, 0, m4,
              EV.EV.vget(m4, U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))),
                                     U32.add(sb, i2)))),
            e3,
            Equal.cong(U32, EV.EV.Tr,
              z => SP.cntv(f3, z, 0, lim, g, i2, n, sb, SP.noskip(), dep, c, gg,
                     t2, dup2, hw2, n3_2, sq2, 0, 0, m4,
                     EV.EV.vget(m4, U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))),
                                            U32.add(sb, i2)))),
              U32.mul(U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 3), 0, eph0)),
          Equal.cong(U32, EV.EV.Tr,
            z => SP.cntv(f3, 0, 0, lim, g, i2, n, sb, SP.noskip(), dep, c, gg,
                   t2, dup2, hw2, n3_2, sq2, 0, 0, m4, EV.EV.vget(m4, z)),
            U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))), U32.add(sb, i2)),
            U32.add(sb, i2), eidx2))
      +step = SP.cnt_p0_step_call(d, m0, m, g, sb, n, dep, c, gg, I, 1n+rpp, t, val, idx,
                hlay, hdlt, hfit, hdep, hc, hgg, hg, hnle, hsb_lo, hsb_hi, hIrem, hval,
                hids, hfb_pref, hfb_rem, has, hafb, ht_len, hne, hcm, hd, hzi, hdj)
      +sres = SP.dfst(
                SP.cnt_step_inv_res(m0, m, m4, g, sb, dep, c, gg, I, 1n+rpp, t2, d, idx),
                {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))) == True{} : Bool},
                step)
      +hfb_pref2 = SP.dsnd(
                     SP.cnt_step_inv_res(m0, m, m4, g, sb, dep, c, gg, I, 1n+rpp, t2, d, idx),
                     {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))) == True{} : Bool},
                     step)
      +hd4 = SP.csir_depth(m0, m, m4, g, sb, dep, c, gg, I, 1n+rpp, t2, d, idx, sres)
      +has4 = SP.csir_as(m0, m, m4, g, sb, dep, c, gg, I, 1n+rpp, t2, d, idx, sres)
      +hafb4 = SP.csir_afb(m0, m, m4, g, sb, dep, c, gg, I, 1n+rpp, t2, d, idx, sres)
      +gt2_len = SP.csir_tlen(m0, m, m4, g, sb, dep, c, gg, I, 1n+rpp, t2, d, idx, sres)
      +gne2 = SP.csir_ne(m0, m, m4, g, sb, dep, c, gg, I, 1n+rpp, t2, d, idx, sres)
      +gcm2 = SP.csir_cm(m0, m, m4, g, sb, dep, c, gg, I, 1n+rpp, t2, d, idx, sres)
      +gfr4 = SP.csir_fr(m0, m, m4, g, sb, dep, c, gg, I, 1n+rpp, t2, d, idx, sres)
      +hI2_65 : {Nat.is_lt(1n+I, U32.to_nat(65536)) == True{} : Bool} =
        SP.nat_lt_trans(1n+I, U32.to_nat(n), U32.to_nat(65536), hI2_lt_n, SP.nat_lt_of_u32(n, 65536, hn65))
      +ei2_fn : {i2 == U32.from_nat(1n+I) : U32} =
        SP.u32_eq_of_to_nat_eq(i2, U32.from_nat(1n+I),
          Equal.trans(Nat, U32.to_nat(i2), 1n+I, U32.to_nat(U32.from_nat(1n+I)), hi2_nat,
            Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+I)), 1n+I,
              SP.u32_from_nat_to_nat(17n, 1n+I, 65536, {==}, hI2_65, {==}))))
      +hval2 : {EV.EV.vget(m4, U32.add(sb, i2)) == EV.EV.vget(m0, EP.EP.at(sb, 1n+I)) : U32} =
        Equal.trans(U32, EV.EV.vget(m4, U32.add(sb, i2)),
          EV.EV.vget(m4, EP.EP.at(sb, 1n+I)), EV.EV.vget(m0, EP.EP.at(sb, 1n+I)),
          Equal.cong(U32, U32, z => EV.EV.vget(m4, U32.add(sb, z)), i2, U32.from_nat(1n+I), ei2_fn),
          Arr.Arr.u32_is_eq_true(EV.EV.vget(m4, EP.EP.at(sb, 1n+I)), EV.EV.vget(m0, EP.EP.at(sb, 1n+I)),
            Logic.Proof.and_true_l(
              U32.is_eq(EV.EV.vget(m4, EP.EP.at(sb, 1n+I)), EV.EV.vget(m0, EP.EP.at(sb, 1n+I))),
              SP.agrees_slice(rpp, m0, m4, sb, 2n+I), has4)))
      +hids2 = Logic.Proof.and_true_r(U32.is_lt(EV.EV.vget(m0, EP.EP.at(sb, I)), c),
                 SP.list_all_lt(c, SP.cells_from(m0, sb, 1n+rpp, 1n+I)), hids)
      +hfb_rem2 = Logic.Proof.and_true_r(
                    U32.is_lt(SP.fb_at(m0, c, g, EV.EV.vget(m0, EP.EP.at(sb, I))), 243),
                    SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells_from(m0, sb, 1n+rpp, 1n+I))), hfb_rem)
      +m_rec = SP.cntv(f3, 0, 0, lim, g, i2, n, sb, SP.noskip(), dep, c, gg,
                 t2, dup2, hw2, n3_2, sq2, 0, 0, m4, EV.EV.vget(m4, U32.add(sb, i2)))
      +rec = SP.cntv_p0_run(1n+rpp, f3, d, m0, m4, g, sb, n, dep, c, gg,
               0, lim, i2, 1n+I, t2, dup2, hw2, n3_2, sq2, 0, 0,
               EV.EV.vget(m4, U32.add(sb, i2)), idx,
               hlay, hdlt, hfit, hdep, hc, hgg, hg, hnle, hsb_lo, hsb_hi,
               {==}, hfuel, hIrem2, hi2_nat, hval2, hids2, hfb_pref2, hfb_rem2,
               has4, hafb4, gt2_len, gne2, gcm2, hd4, hzi, hdj)
      +hrec_post = SP.dfst(SP.CntPost(m0, m_rec, g, sb, n, dep, c, gg),
                     {EV.EV.vget(m_rec, idx) == EV.EV.vget(m4, idx) : U32}, rec)
      +hrec_fr = SP.dsnd(SP.CntPost(m0, m_rec, g, sb, n, dep, c, gg),
                   {EV.EV.vget(m_rec, idx) == EV.EV.vget(m4, idx) : U32}, rec)
      +gfr_end : {EV.EV.vget(m_rec, idx) == EV.EV.vget(m, idx) : U32} =
        Equal.trans(U32, EV.EV.vget(m_rec, idx), EV.EV.vget(m4, idx), EV.EV.vget(m, idx), hrec_fr, gfr4)
      %Equal.sym(EV.EV.Tr,
         SP.cntv(3n+f3, 0, j, lim, g, i, n, sb, SP.noskip(), dep, c, gg, t, dup, hw, n3, sq, x, r, m, val),
         m_rec, enext) :
        Arr.Arr.DPair<
          SP.CntPost(m0, _, g, sb, n, dep, c, gg),
          {EV.EV.vget(_, idx) == EV.EV.vget(m, idx) : U32}>
      Arr.DPair{hrec_post, gfr_end}

def SP.zf_of_lt_cnt(+d: Nat, +c: U32, +gg: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hlt: {Nat.is_lt(U32.to_nat(idx), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool}:
  SP.zf_of_lt_total(d, c, gg, idx, hdlt, hfit,
    NatProof.Nat.is_lt_le_trans(U32.to_nat(idx), U32.to_nat(G.off_cnt(c, gg)),
      U32.to_nat(G.total_size(c, gg)), hlt,
      NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_off(c, gg)),
        U32.to_nat(G.total_size(c, gg)),
        GL.GL.le_next(G.off_cnt(c, gg), U32.mul(G.depths(), 256), G.off_off(c, gg), GL.GL.off_cnt_nat(c, gg, hlay)),
        SP.off_off_le_total(c, gg, hlay))))

def SP.out_range_of_lt(+lo: U32, +hi: U32, +idx: U32,
    +hlt: {U32.is_lt(idx, lo) == True{} : Bool}) ->
  {SP.out_range(lo, hi, idx) == True{} : Bool}:
  Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_le(hi, idx)), U32.is_lt(idx, lo), True{}, hlt)

# Full pure-view specification + frame for `SP.cntv_run(..., SP.noskip(), ...)`.
def SP.cntv_run_spec(+d: Nat, +m0: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +c: U32, +gg: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdj: {SP.cnt_disj(dep, c, gg, idx) == True{} : Bool}) ->
  Arr.Arr.DPair<
    SP.CntPost(m0, SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), g, sb, n, dep, c, gg),
    {EV.EV.vget(SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), idx) == EV.EV.vget(m0, idx) : U32}>:
  +lim = EV.EV.vget(m0, S.dirty(dep, c, gg))
  +L = U32.to_nat(lim)
  +N = U32.to_nat(n)
  +hlim255 = Logic.Proof.and_true_l(U32.is_lt(lim, 255),
               Bool.and(SP.ne_lt_255(m0, dep, c, gg, L),
                        SP.cnt_zero_outside_go(m0, m0, dep, c, gg, L, 0n, 255n)), hinv)
  +hinv_r = Logic.Proof.and_true_r(U32.is_lt(lim, 255),
              Bool.and(SP.ne_lt_255(m0, dep, c, gg, L),
                       SP.cnt_zero_outside_go(m0, m0, dep, c, gg, L, 0n, 255n)), hinv)
  +hlt255 = Logic.Proof.and_true_l(SP.ne_lt_255(m0, dep, c, gg, L),
              SP.cnt_zero_outside_go(m0, m0, dep, c, gg, L, 0n, 255n), hinv_r)
  +hczo0 = Logic.Proof.and_true_r(SP.ne_lt_255(m0, dep, c, gg, L),
             SP.cnt_zero_outside_go(m0, m0, dep, c, gg, L, 0n, 255n), hinv_r)
  +fsp = SP.cnt_fuel_split(n, lim, SP.dirty_bound(m0, dep, c, gg, n, hinv))
  +f_after = SP.cnt_fuel_after(n, lim)
  +efuel = SP.dfst(
             {SP.cnt_fuel(n) == 1n+Nat.add(L, f_after) : Nat},
             {Nat.is_le(Nat.add(Nat.mul(3n, N), 1n), f_after) == True{} : Bool}, fsp)
  +hle_after = SP.dsnd(
                 {SP.cnt_fuel(n) == 1n+Nat.add(L, f_after) : Nat},
                 {Nat.is_le(Nat.add(Nat.mul(3n, N), 1n), f_after) == True{} : Bool}, fsp)
  +m_clr = SP.cnt_clr_view(m0, dep, c, gg)
  +ep9 : {SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0)
          == SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, SP.noskip(), dep, c, gg,
               0, 0, 0, 0, 0, 0, 0, m_clr, EV.EV.vget(m_clr, sb)) : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr,
      SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0),
      SP.cntv(1n+Nat.add(L, f_after), 9, 0, 0, g, 0, n, sb, SP.noskip(), dep, c, gg,
        0, 0, 0, 0, 0, 0, 0, m0, lim),
      SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, SP.noskip(), dep, c, gg,
        0, 0, 0, 0, 0, 0, 0, m_clr, EV.EV.vget(m_clr, sb)),
      Equal.cong(Nat, EV.EV.Tr,
        z => SP.cntv(z, 9, 0, 0, g, 0, n, sb, SP.noskip(), dep, c, gg,
               0, 0, 0, 0, 0, 0, 0, m0, lim),
        SP.cnt_fuel(n), 1n+Nat.add(L, f_after), efuel),
      SP.cntv_p9_to_p0_go(d, m0, dep, c, gg, g, n, sb, SP.noskip(), f_after, L, {==},
        hlay, hdlt, hfit, hdep, hlim255, hlt255, hd))
  +m1 = EV.EV.vset(m0, S.dirty(dep, c, gg), 0)
  +hd1 = EV.EV.tdepth_vset(d, m0, S.dirty(dep, c, gg), 0, hd)
  +hd_clr = SP.clear_cnt_depth(L, d, m0, m1, dep, c, gg, 0n, hd1)
  +hdt_ge = SP.dfst(
              {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(S.dirty(dep, c, gg))) == True{} : Bool},
              {Nat.is_lt(U32.to_nat(S.dirty(dep, c, gg)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
              SP.cnt_bounds(dep, c, gg, 255, hlay, hdep, {==}))
  +hz_dt = SP.cnt_zf(d, dep, c, gg, 255, hlay, hdlt, hfit, hdep, {==})
  +has1 = SP.agrees_slice_vset_ge_cnt(N, d, m0, m0, c, gg, sb, n, 0n, S.dirty(dep, c, gg), 0,
            hlay, hdlt, hfit, hc, hnle, hsb_lo, hsb_hi, NatProof.Nat.is_le_refl(N), hz_dt, hdt_ge, hd,
            SP.agrees_slice_refl(N, m0, sb, 0n))
  +has_clr = SP.agrees_slice_clear(L, d, m0, m1, dep, c, gg, L, 0n, sb, n, N, 0n,
               hlay, hdlt, hfit, hdep, hc, hnle, hsb_lo, hsb_hi,
               NatProof.Nat.is_le_refl(N), NatProof.Nat.is_le_refl(L), hlt255, hd1, has1)
  +hafb1 = SP.agrees_fb_slice_vset_ge_cnt(N, d, m0, m0, c, gg, g, sb, 0n, S.dirty(dep, c, gg), 0,
             hlay, hdlt, hfit, hc, hgg, hg, hids, hz_dt, hdt_ge, hd,
             SP.agrees_fb_slice_refl(N, m0, c, g, sb, 0n))
  +hafb_clr = SP.agrees_fb_slice_clear(L, d, m0, m1, dep, c, gg, L, 0n, g, sb, N, 0n,
                hlay, hdlt, hfit, hdep, hc, hgg, hg, hids, NatProof.Nat.is_le_refl(L), hlt255, hd1, hafb1)
  +hczo1 = SP.czo_vset_dirty(d, m0, m0, dep, c, gg, L, 0n, 255n, hlay, hdlt, hfit, hdep, {==}, hd, hczo0)
  +hczo_clr = SP.clear_cnt_czo(L, d, m0, m1, dep, c, gg, L, 0n, 255n,
                hlay, hdlt, hfit, hdep, NatProof.Nat.is_le_refl(L), hlt255, {==}, hd1, hczo1)
  +hcm_clr = SP.cnt_matches_of_czo0(255n, m0, m_clr, dep, c, gg, L, hczo_clr)
  +hNpos : {Nat.is_lt(0n, N) == True{} : Bool} = SP.nat_lt_of_u32(0, n, hnpos)
  +hval_clr : {EV.EV.vget(m_clr, sb) == EV.EV.vget(m0, EP.EP.at(sb, 0n)) : U32} =
    Equal.trans(U32, EV.EV.vget(m_clr, sb), EV.EV.vget(m_clr, U32.add(sb, 0)),
      EV.EV.vget(m0, EP.EP.at(sb, 0n)),
      Equal.cong(U32, U32, z => EV.EV.vget(m_clr, z), sb, U32.add(sb, 0),
        Equal.sym(U32, U32.add(sb, 0), sb, SP.u32_add_zero_r(sb))),
      Equal.trans(U32, EV.EV.vget(m_clr, EP.EP.at(sb, 0n)), EV.EV.vget(m1, EP.EP.at(sb, 0n)),
        EV.EV.vget(m0, EP.EP.at(sb, 0n)),
        SP.clear_cnt_frame(L, d, m0, m1, dep, c, gg, L, 0n, EP.EP.at(sb, 0n),
          hlay, hdlt, hfit, hdep, NatProof.Nat.is_le_refl(L), hlt255, hd1,
          SP.zf_of_lt_cnt(d, c, gg, EP.EP.at(sb, 0n), hlay, hdlt, hfit,
            SP.sb_at_lt_cnt(c, gg, sb, n, 0n, hlay, hc, hnle, hsb_lo, hsb_hi, hNpos)),
          SP.out_range_of_lt(S.cnt_at(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), 256), EP.EP.at(sb, 0n),
            SP.u32_lt_of_nat(EP.EP.at(sb, 0n), S.cnt_at(dep, c, gg),
              NatProof.Nat.is_lt_le_trans(U32.to_nat(EP.EP.at(sb, 0n)), U32.to_nat(G.off_cnt(c, gg)),
                U32.to_nat(S.cnt_at(dep, c, gg)),
                SP.sb_at_lt_cnt(c, gg, sb, n, 0n, hlay, hc, hnle, hsb_lo, hsb_hi, hNpos),
                NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_cnt(c, gg)),
                  U32.to_nat(U32.add(S.cnt_at(dep, c, gg), 0)), U32.to_nat(S.cnt_at(dep, c, gg)),
                  Equal.cong(U32, Nat, z => U32.to_nat(z), U32.add(S.cnt_at(dep, c, gg), 0),
                    S.cnt_at(dep, c, gg), SP.u32_add_zero_r(S.cnt_at(dep, c, gg))),
                  SP.dfst(
                    {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), 0))) == True{} : Bool},
                    {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), 0)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
                    SP.cnt_bounds(dep, c, gg, 0, hlay, hdep, {==}))))))),
        EV.EV.vget_vset_diff(d, m0, S.dirty(dep, c, gg), EP.EP.at(sb, 0n), 0, hd, hdlt, hz_dt,
          SP.zf_of_lt_cnt(d, c, gg, EP.EP.at(sb, 0n), hlay, hdlt, hfit,
            SP.sb_at_lt_cnt(c, gg, sb, n, 0n, hlay, hc, hnle, hsb_lo, hsb_hi, hNpos)),
          SP.ne_of_le_gt(S.dirty(dep, c, gg), U32.to_nat(G.off_cnt(c, gg)), EP.EP.at(sb, 0n),
            SP.sb_at_lt_cnt(c, gg, sb, n, 0n, hlay, hc, hnle, hsb_lo, hsb_hi, hNpos), hdt_ge))))
  +hfuel_p0 : {Nat.is_le(Nat.add(Nat.mul(N, 3n), 1n), f_after) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(f_after, Nat.add(Nat.mul(3n, N), 1n), Nat.add(Nat.mul(N, 3n), 1n),
      Equal.cong(Nat, Nat, z => Nat.add(z, 1n), Nat.mul(3n, N), Nat.mul(N, 3n), CB.CB.mul_comm(3n, N)),
      hle_after)
  +hclr_fr : {EV.EV.vget(m_clr, idx) == EV.EV.vget(m0, idx) : U32} =
    Equal.trans(U32, EV.EV.vget(m_clr, idx), EV.EV.vget(m1, idx), EV.EV.vget(m0, idx),
      SP.clear_cnt_frame(L, d, m0, m1, dep, c, gg, L, 0n, idx,
        hlay, hdlt, hfit, hdep, NatProof.Nat.is_le_refl(L), hlt255, hd1, hzi,
        Logic.Proof.and_true_l(
          SP.out_range(S.cnt_at(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), 256), idx),
          Bool.and(SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
            Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
              Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                       Bool.not(U32.is_eq(idx, S.sqcell(c, gg)))))), hdj)),
      EV.EV.vget_vset_diff(d, m0, S.dirty(dep, c, gg), idx, 0, hd, hdlt, hz_dt, hzi,
        SP.cnt_disj_ne_cnt(dep, c, gg, 255, idx, hlay, hdep, {==}, hdj)))
  +m_p0 = SP.cntv(f_after, 0, lim, lim, g, 0, n, sb, SP.noskip(), dep, c, gg,
            0, 0, 0, 0, 0, 0, 0, m_clr, EV.EV.vget(m_clr, sb))
  +p0 = SP.cntv_p0_run(N, f_after, d, m0, m_clr, g, sb, n, dep, c, gg,
          lim, lim, 0, 0n, 0, 0, 0, 0, 0, 0, 0, EV.EV.vget(m_clr, sb), idx,
          hlay, hdlt, hfit, hdep, hc, hgg, hg, hnle, hsb_lo, hsb_hi,
          hNpos, hfuel_p0, {==}, {==}, hval_clr, hids, {==}, hfb,
          has_clr, hafb_clr, {==}, {==}, hcm_clr, hd_clr, hzi, hdj)
  +hp0_post = SP.dfst(SP.CntPost(m0, m_p0, g, sb, n, dep, c, gg),
                {EV.EV.vget(m_p0, idx) == EV.EV.vget(m_clr, idx) : U32}, p0)
  +hp0_fr = SP.dsnd(SP.CntPost(m0, m_p0, g, sb, n, dep, c, gg),
              {EV.EV.vget(m_p0, idx) == EV.EV.vget(m_clr, idx) : U32}, p0)
  +gfr : {EV.EV.vget(m_p0, idx) == EV.EV.vget(m0, idx) : U32} =
    Equal.trans(U32, EV.EV.vget(m_p0, idx), EV.EV.vget(m_clr, idx), EV.EV.vget(m0, idx), hp0_fr, hclr_fr)
  %Equal.sym(EV.EV.Tr, SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), m_p0, ep9) :
    Arr.Arr.DPair<
      SP.CntPost(m0, _, g, sb, n, dep, c, gg),
      {EV.EV.vget(_, idx) == EV.EV.vget(m0, idx) : U32}>
  Arr.DPair{hp0_post, gfr}

# ---------------------------------------------------------------------------
# Public Part 1 theorems for `S.cnt` (on `EV.view`)
# ---------------------------------------------------------------------------

def SP.cnt_ok(+d: Nat, +g: U32, +sb: U32, +n: U32, +dep: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m0: EV.EV.Tr, +evm: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0)) ->
  SP.CntPost(m0, EV.EV.view(S.cnt(g, sb, n, SP.noskip(), dep, c, gg, a)), g, sb, n, dep, c, gg):
  +ev = SP.cnt_view(g, sb, n, SP.noskip(), dep, c, gg, a, m0, evm)
  %Equal.sym(EV.EV.Tr, EV.EV.view(S.cnt(g, sb, n, SP.noskip(), dep, c, gg, a)),
     SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), ev) :
    SP.CntPost(m0, _, g, sb, n, dep, c, gg)
  +hsb_nat = SP.nat_lt_of_u32(sb, G.off_cnt(c, gg), hsb_lo)
  SP.dfst(
    SP.CntPost(m0, SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), g, sb, n, dep, c, gg),
    {EV.EV.vget(SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), sb) == EV.EV.vget(m0, sb) : U32},
    SP.cntv_run_spec(d, m0, g, sb, n, dep, c, gg, sb,
      hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
      hids, hfb, hinv, hd,
      SP.zf_of_lt_cnt(d, c, gg, sb, hlay, hdlt, hfit, hsb_nat),
      SP.cnt_disj_of_lt_cnt(dep, c, gg, sb, hlay, hdep, hsb_nat)))

def SP.cnt_ne_eq(+m0: EV.EV.Tr, +m_end: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +c: U32, +gg: U32,
    +hpost: SP.CntPost(m0, m_end, g, sb, n, dep, c, gg)) ->
  {SP.cells(m_end, S.ne_at(dep, c, gg), U32.to_nat(U32.and(EV.EV.vget(m_end, S.pkcell(c, gg)), 4095)))
   == SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) : +List<U32>}:
  Arr.DPair{+ht_len, +r1} = hpost
  Arr.DPair{+hdirty, +r2} = r1
  Arr.DPair{+hne, +hcm} = r2
  hne

def SP.cnt_cell_eq(+m0: EV.EV.Tr, +m_end: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +c: U32, +gg: U32, +r: U32,
    +hr: {U32.is_lt(r, 255) == True{} : Bool},
    +hpost: SP.CntPost(m0, m_end, g, sb, n, dep, c, gg)) ->
  {U32.to_nat(EV.EV.vget(m_end, U32.add(S.cnt_at(dep, c, gg), r)))
   == SP.count_u32(r, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) : Nat}:
  Arr.DPair{+ht_len, +r1} = hpost
  Arr.DPair{+hdirty, +r2} = r1
  Arr.DPair{+hne, +hcm} = r2
  SP.cnt_matches_at(255n, m_end, dep, c, gg,
    SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), r, {==}, hcm,
    SP.nat_lt_of_u32(r, 255, hr))

def SP.cnt_inv_post(+d: Nat, +g: U32, +sb: U32, +n: U32, +dep: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m0: EV.EV.Tr, +evm: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0)) ->
  {SP.cnt_inv(EV.EV.view(S.cnt(g, sb, n, SP.noskip(), dep, c, gg, a)), dep, c, gg) == True{} : Bool}:
  +ev = SP.cnt_view(g, sb, n, SP.noskip(), dep, c, gg, a, m0, evm)
  %Equal.sym(EV.EV.Tr, EV.EV.view(S.cnt(g, sb, n, SP.noskip(), dep, c, gg, a)),
     SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), ev) :
    {SP.cnt_inv(_, dep, c, gg) == True{} : Bool}
  +hsb_nat = SP.nat_lt_of_u32(sb, G.off_cnt(c, gg), hsb_lo)
  SP.cnt_inv_of_post(m0, SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0),
    g, sb, n, dep, c, gg, hfb,
    SP.dfst(
      SP.CntPost(m0, SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), g, sb, n, dep, c, gg),
      {EV.EV.vget(SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), sb) == EV.EV.vget(m0, sb) : U32},
      SP.cntv_run_spec(d, m0, g, sb, n, dep, c, gg, sb,
        hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
        hids, hfb, hinv, hd,
        SP.zf_of_lt_cnt(d, c, gg, sb, hlay, hdlt, hfit, hsb_nat),
        SP.cnt_disj_of_lt_cnt(dep, c, gg, sb, hlay, hdep, hsb_nat))))

def SP.cnt_frame(+d: Nat, +g: U32, +sb: U32, +n: U32, +dep: U32, +c: U32, +gg: U32,
    +idx: U32, a: Array<U32>, +m0: EV.EV.Tr, +evm: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdj: {SP.cnt_disj(dep, c, gg, idx) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(S.cnt(g, sb, n, SP.noskip(), dep, c, gg, a)), idx) == EV.EV.vget(m0, idx) : U32}:
  +ev = SP.cnt_view(g, sb, n, SP.noskip(), dep, c, gg, a, m0, evm)
  %Equal.sym(EV.EV.Tr, EV.EV.view(S.cnt(g, sb, n, SP.noskip(), dep, c, gg, a)),
     SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), ev) :
    {EV.EV.vget(_, idx) == EV.EV.vget(m0, idx) : U32}
  SP.dsnd(
    SP.CntPost(m0, SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), g, sb, n, dep, c, gg),
    {EV.EV.vget(SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), idx) == EV.EV.vget(m0, idx) : U32},
    SP.cntv_run_spec(d, m0, g, sb, n, dep, c, gg, idx,
      hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
      hids, hfb, hinv, hd, hzi, hdj))

# ===========================================================================
# Part 3: `S.scatter` view mirror, stable bucketing invariant, and frame
# ===========================================================================

# ---------------------------------------------------------------------------
# Sub-block 3.1: View mirror of `S.sc_go` / `S.scatter`, fuel, disjointness,
#                prefix sums, and decidable U32 list equality
# ---------------------------------------------------------------------------

type SP.ScPh is Data:
  SP0{}
  SP1{}
  SP2{}
  SP3{}

def SP.sc_ph_u32(+p: SP.ScPh) -> U32:
  match p:
    case SP0{}:
      0
    case SP1{}:
      1
    case SP2{}:
      2
    case SP3{}:
      3

def SP.sc_ph_30(b: Bool) -> SP.ScPh:
  match b:
    case True{}:
      SP3{}
    case False{}:
      SP0{}

def SP.sc_ph_30_b(b: Bool) ->
  {U32.mul(U32.sub(1, FA.FA.b01(b)), 3) == SP.sc_ph_u32(SP.sc_ph_30(Bool.not(b))) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def SP.sc_ph_30_shr(+u: U32) ->
  {U32.mul(U32.sub(1, U32.shrn(u, 31n)), 3)
   == SP.sc_ph_u32(SP.sc_ph_30(Bool.not(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u))))) : U32}:
  +e1 = SP.shr31_b01(u)
  +b = FA.FA.msb(32n, False{}, Arr.Arr.u32_word(u))
  Equal.trans(U32,
    U32.mul(U32.sub(1, U32.shrn(u, 31n)), 3),
    U32.mul(U32.sub(1, FA.FA.b01(b)), 3),
    SP.sc_ph_u32(SP.sc_ph_30(Bool.not(b))),
    Equal.cong(U32, U32, z => U32.mul(U32.sub(1, z), 3), U32.shrn(u, 31n), FA.FA.b01(b), e1),
    SP.sc_ph_30_b(b))

def SP.scv(+fuel: Nat, +ph: U32, +i: U32, +n: U32, +sb: U32, +g: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +x: U32, +r: U32,
    +m: EV.EV.Tr, +v: U32) -> EV.EV.Tr:
  match fuel:
    case 0n:
      m
    case 1n++p2:
      match ph:
        case 0:
          +fi = U32.add(U32.mul(g, c), v)
          SP.scv(p2, 1, i, n, sb, g, dep, dst, c, gg, v, U32.and(fi, 3),
            m, EV.EV.vget(m, U32.shrn(fi, 2n)))
        case 1:
          +hi = U32.sub(1, U32.shrn(U32.sub(r, 2), 31n))
          +t1 = U32.add(v, U32.mul(hi, U32.sub(U32.shrn(v, 16n), v)))
          +t2 = U32.add(t1, U32.mul(U32.and(r, 1), U32.sub(U32.shrn(t1, 8n), t1)))
          +fb = U32.and(t2, 255)
          +ub = S.cur_at(dep, c, gg)
          SP.scv(p2, 2, i, n, sb, g, dep, dst, c, gg, x, fb,
            m, EV.EV.vget(m, U32.add(ub, fb)))
        case 2:
          +ub = S.cur_at(dep, c, gg)
          +m3 = EV.EV.vset(m, U32.add(ub, r), U32.inc(v))
          +m4 = EV.EV.vset(m3, v, x)
          +i2 = U32.inc(i)
          +last = U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))
          +idx = U32.mul(U32.sub(1, last), U32.add(sb, i2))
          SP.scv(p2, U32.mul(last, 3), i2, n, sb, g, dep, dst, c, gg, 0, 0,
            m4, EV.EV.vget(m4, idx))
        case _:
          m

def SP.sc_fuel(+n: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(n), 8n), 64n)

def SP.scv_run(+g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +m: EV.EV.Tr) -> EV.EV.Tr:
  SP.scv(SP.sc_fuel(n), 0, 0, n, sb, g, dep, dst, c, gg, 0, 0, m, EV.EV.vget(m, sb))

def SP.sc_go_view(+fuel: Nat, +ph: SP.ScPh, +i: U32, +n: U32, +sb: U32, +g: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +x: U32, +r: U32,
    p: Array<U32> & U32, +m: EV.EV.Tr, +v: U32,
    +evm: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, p)) == m : EV.EV.Tr},
    +evv: {Arr.Arr.snd(Array<U32>, U32, p) == v : U32}) ->
  {EV.EV.view(S.sc_go(fuel, SP.sc_ph_u32(ph), i, n, sb, g, dep, dst, c, gg, x, r, p))
   == SP.scv(fuel, SP.sc_ph_u32(ph), i, n, sb, g, dep, dst, c, gg, x, r, m, v) : EV.EV.Tr}:
  match fuel:
    case 0n:
      (a2, _) = p
      evm
    case 1n++p2:
      match ph:
        case SP0{}:
          (a2, +vv) = p
          %evv :
            {EV.EV.view(S.sc_go(p2, 1, i, n, sb, g, dep, dst, c, gg, vv,
               U32.and(U32.add(U32.mul(g, c), vv), 3),
               Array.get(U32, a2, U32.shrn(U32.add(U32.mul(g, c), vv), 2n))))
             == SP.scv(p2, 1, i, n, sb, g, dep, dst, c, gg, _,
                  U32.and(U32.add(U32.mul(g, c), _), 3), m,
                  EV.EV.vget(m, U32.shrn(U32.add(U32.mul(g, c), _), 2n))) : EV.EV.Tr}
          +fi = U32.add(U32.mul(g, c), vv)
          SP.read_use(
            q => {EV.EV.view(S.sc_go(p2, 1, i, n, sb, g, dep, dst, c, gg, vv, U32.and(fi, 3), q))
                  == SP.scv(p2, 1, i, n, sb, g, dep, dst, c, gg, vv, U32.and(fi, 3), m,
                       EV.EV.vget(m, U32.shrn(fi, 2n))) : EV.EV.Tr},
            a2, U32.shrn(fi, 2n), m, evm,
            q => eq => ev => eg =>
              SP.sc_go_view(p2, SP1{}, i, n, sb, g, dep, dst, c, gg, vv, U32.and(fi, 3),
                q, m, EV.EV.vget(m, U32.shrn(fi, 2n)), ev, eg))
        case SP1{}:
          (a2, +w) = p
          %evv :
            {EV.EV.view(S.sc_go(p2, 2, i, n, sb, g, dep, dst, c, gg, x,
               U32.and(U32.add(U32.add(w, U32.mul(U32.sub(1, U32.shrn(U32.sub(r, 2), 31n)), U32.sub(U32.shrn(w, 16n), w))),
                 U32.mul(U32.and(r, 1), U32.sub(U32.shrn(U32.add(w, U32.mul(U32.sub(1, U32.shrn(U32.sub(r, 2), 31n)), U32.sub(U32.shrn(w, 16n), w))), 8n),
                   U32.add(w, U32.mul(U32.sub(1, U32.shrn(U32.sub(r, 2), 31n)), U32.sub(U32.shrn(w, 16n), w)))))), 255),
               Array.get(U32, a2, U32.add(S.cur_at(dep, c, gg),
                 U32.and(U32.add(U32.add(w, U32.mul(U32.sub(1, U32.shrn(U32.sub(r, 2), 31n)), U32.sub(U32.shrn(w, 16n), w))),
                   U32.mul(U32.and(r, 1), U32.sub(U32.shrn(U32.add(w, U32.mul(U32.sub(1, U32.shrn(U32.sub(r, 2), 31n)), U32.sub(U32.shrn(w, 16n), w))), 8n),
                     U32.add(w, U32.mul(U32.sub(1, U32.shrn(U32.sub(r, 2), 31n)), U32.sub(U32.shrn(w, 16n), w)))))), 255)))))
             == SP.scv(p2, 2, i, n, sb, g, dep, dst, c, gg, x,
                  U32.and(U32.add(U32.add(_, U32.mul(U32.sub(1, U32.shrn(U32.sub(r, 2), 31n)), U32.sub(U32.shrn(_, 16n), _))),
                    U32.mul(U32.and(r, 1), U32.sub(U32.shrn(U32.add(_, U32.mul(U32.sub(1, U32.shrn(U32.sub(r, 2), 31n)), U32.sub(U32.shrn(_, 16n), _))), 8n),
                      U32.add(_, U32.mul(U32.sub(1, U32.shrn(U32.sub(r, 2), 31n)), U32.sub(U32.shrn(_, 16n), _)))))), 255),
                  m, EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg),
                    U32.and(U32.add(U32.add(_, U32.mul(U32.sub(1, U32.shrn(U32.sub(r, 2), 31n)), U32.sub(U32.shrn(_, 16n), _))),
                      U32.mul(U32.and(r, 1), U32.sub(U32.shrn(U32.add(_, U32.mul(U32.sub(1, U32.shrn(U32.sub(r, 2), 31n)), U32.sub(U32.shrn(_, 16n), _))), 8n),
                        U32.add(_, U32.mul(U32.sub(1, U32.shrn(U32.sub(r, 2), 31n)), U32.sub(U32.shrn(_, 16n), _)))))), 255)))) : EV.EV.Tr}
          +hi = U32.sub(1, U32.shrn(U32.sub(r, 2), 31n))
          +t1 = U32.add(w, U32.mul(hi, U32.sub(U32.shrn(w, 16n), w)))
          +t2 = U32.add(t1, U32.mul(U32.and(r, 1), U32.sub(U32.shrn(t1, 8n), t1)))
          +fb = U32.and(t2, 255)
          +ub = S.cur_at(dep, c, gg)
          SP.read_use(
            q => {EV.EV.view(S.sc_go(p2, 2, i, n, sb, g, dep, dst, c, gg, x, fb, q))
                  == SP.scv(p2, 2, i, n, sb, g, dep, dst, c, gg, x, fb, m, EV.EV.vget(m, U32.add(ub, fb))) : EV.EV.Tr},
            a2, U32.add(ub, fb), m, evm,
            q => eq => ev => eg =>
              SP.sc_go_view(p2, SP2{}, i, n, sb, g, dep, dst, c, gg, x, fb,
                q, m, EV.EV.vget(m, U32.add(ub, fb)), ev, eg))
        case SP2{}:
          (a2, +pos) = p
          +ub = S.cur_at(dep, c, gg)
          +i2 = U32.inc(i)
          +last = U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))
          +idx = U32.mul(U32.sub(1, last), U32.add(sb, i2))
          %evv :
            {EV.EV.view(S.sc_go(p2, U32.mul(last, 3), i2, n, sb, g, dep, dst, c, gg, 0, 0,
               Array.get(U32, Array.set(U32, Array.set(U32, a2, U32.add(ub, r), U32.inc(pos)), pos, x), idx)))
             == SP.scv(p2, U32.mul(last, 3), i2, n, sb, g, dep, dst, c, gg, 0, 0,
                  EV.EV.vset(EV.EV.vset(m, U32.add(ub, r), U32.inc(_)), _, x),
                  EV.EV.vget(EV.EV.vset(EV.EV.vset(m, U32.add(ub, r), U32.inc(_)), _, x), idx)) : EV.EV.Tr}
          +m3 = EV.EV.vset(m, U32.add(ub, r), U32.inc(pos))
          +m4 = EV.EV.vset(m3, pos, x)
          +np = SP.sc_ph_30(Bool.not(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(i2, n)))))
          +ep = SP.sc_ph_30_shr(U32.sub(i2, n))
          %Equal.sym(U32, U32.mul(last, 3), SP.sc_ph_u32(np), ep) :
            {EV.EV.view(S.sc_go(p2, _, i2, n, sb, g, dep, dst, c, gg, 0, 0,
               Array.get(U32, Array.set(U32, Array.set(U32, a2, U32.add(ub, r), U32.inc(pos)), pos, x), idx)))
             == SP.scv(p2, _, i2, n, sb, g, dep, dst, c, gg, 0, 0, m4, EV.EV.vget(m4, idx)) : EV.EV.Tr}
          SP.set_use(
            b1 => {EV.EV.view(S.sc_go(p2, SP.sc_ph_u32(np), i2, n, sb, g, dep, dst, c, gg, 0, 0,
                     Array.get(U32, Array.set(U32, b1, pos, x), idx)))
                   == SP.scv(p2, SP.sc_ph_u32(np), i2, n, sb, g, dep, dst, c, gg, 0, 0,
                        m4, EV.EV.vget(m4, idx)) : EV.EV.Tr},
            a2, U32.add(ub, r), U32.inc(pos), m, evm,
            b1 => eb1 => ev1 =>
              SP.set_use(
                b2 => {EV.EV.view(S.sc_go(p2, SP.sc_ph_u32(np), i2, n, sb, g, dep, dst, c, gg, 0, 0,
                         Array.get(U32, b2, idx)))
                       == SP.scv(p2, SP.sc_ph_u32(np), i2, n, sb, g, dep, dst, c, gg, 0, 0,
                            m4, EV.EV.vget(m4, idx)) : EV.EV.Tr},
                b1, pos, x, m3, ev1,
                b2 => eb2 => ev2 =>
                  SP.read_use(
                    q => {EV.EV.view(S.sc_go(p2, SP.sc_ph_u32(np), i2, n, sb, g, dep, dst, c, gg, 0, 0, q))
                          == SP.scv(p2, SP.sc_ph_u32(np), i2, n, sb, g, dep, dst, c, gg, 0, 0,
                               m4, EV.EV.vget(m4, idx)) : EV.EV.Tr},
                    b2, idx, m4, ev2,
                    q => eq => ev => eg =>
                      SP.sc_go_view(p2, np, i2, n, sb, g, dep, dst, c, gg, 0, 0,
                        q, m4, EV.EV.vget(m4, idx), ev, eg))))
        case SP3{}:
          (a2, _) = p
          evm

def SP.scatter_view(+g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr}) ->
  {EV.EV.view(S.scatter(g, sb, n, dep, dst, c, gg, a))
   == SP.scv_run(g, sb, n, dep, dst, c, gg, m) : EV.EV.Tr}:
  SP.read_use(
    q => {EV.EV.view(S.sc_go(SP.sc_fuel(n), 0, 0, n, sb, g, dep, dst, c, gg, 0, 0, q))
          == SP.scv_run(g, sb, n, dep, dst, c, gg, m) : EV.EV.Tr},
    a, sb, m, evm,
    q => eq => ev => eg =>
      SP.sc_go_view(SP.sc_fuel(n), SP0{}, 0, n, sb, g, dep, dst, c, gg, 0, 0,
        q, m, EV.EV.vget(m, sb), ev, eg))

def SP.scv_depth(+d: Nat, +fuel: Nat, +ph: SP.ScPh, +i: U32, +n: U32, +sb: U32, +g: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +x: U32, +r: U32,
    +m: EV.EV.Tr, +v: U32, +hd: EV.EV.TDepth(d, m)) ->
  EV.EV.TDepth(d, SP.scv(fuel, SP.sc_ph_u32(ph), i, n, sb, g, dep, dst, c, gg, x, r, m, v)):
  match fuel:
    case 0n:
      hd
    case 1n++p2:
      match ph:
        case SP0{}:
          +fi = U32.add(U32.mul(g, c), v)
          SP.scv_depth(d, p2, SP1{}, i, n, sb, g, dep, dst, c, gg, v, U32.and(fi, 3),
            m, EV.EV.vget(m, U32.shrn(fi, 2n)), hd)
        case SP1{}:
          +hi = U32.sub(1, U32.shrn(U32.sub(r, 2), 31n))
          +t1 = U32.add(v, U32.mul(hi, U32.sub(U32.shrn(v, 16n), v)))
          +t2 = U32.add(t1, U32.mul(U32.and(r, 1), U32.sub(U32.shrn(t1, 8n), t1)))
          +fb = U32.and(t2, 255)
          +ub = S.cur_at(dep, c, gg)
          SP.scv_depth(d, p2, SP2{}, i, n, sb, g, dep, dst, c, gg, x, fb,
            m, EV.EV.vget(m, U32.add(ub, fb)), hd)
        case SP2{}:
          +ub = S.cur_at(dep, c, gg)
          +m3 = EV.EV.vset(m, U32.add(ub, r), U32.inc(v))
          +m4 = EV.EV.vset(m3, v, x)
          +i2 = U32.inc(i)
          +last = U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))
          +idx = U32.mul(U32.sub(1, last), U32.add(sb, i2))
          +np = SP.sc_ph_30(Bool.not(FA.FA.msb(32n, False{}, Arr.Arr.u32_word(U32.sub(i2, n)))))
          +ep = SP.sc_ph_30_shr(U32.sub(i2, n))
          %Equal.sym(U32, U32.mul(last, 3), SP.sc_ph_u32(np), ep) :
            EV.EV.TDepth(d, SP.scv(p2, _, i2, n, sb, g, dep, dst, c, gg, 0, 0, m4, EV.EV.vget(m4, idx)))
          SP.scv_depth(d, p2, np, i2, n, sb, g, dep, dst, c, gg, 0, 0, m4, EV.EV.vget(m4, idx),
            EV.EV.tdepth_vset(d, m3, v, x, EV.EV.tdepth_vset(d, m, U32.add(ub, r), U32.inc(v), hd)))
        case SP3{}:
          hd

def SP.scv_run_depth(+d: Nat, +g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32,
    +c: U32, +gg: U32, +m: EV.EV.Tr, +hd: EV.EV.TDepth(d, m)) ->
  EV.EV.TDepth(d, SP.scv_run(g, sb, n, dep, dst, c, gg, m)):
  SP.scv_depth(d, SP.sc_fuel(n), SP0{}, 0, n, sb, g, dep, dst, c, gg, 0, 0, m, EV.EV.vget(m, sb), hd)

def SP.sc_fuel_ok(+N: Nat) ->
  {Nat.is_le(Nat.add(Nat.mul(N, 3n), 1n), Nat.add(Nat.mul(N, 8n), 64n)) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n++Np:
      NatProof.Nat.is_le_trans(
        Nat.add(Nat.mul(Np, 3n), 1n),
        Nat.add(Nat.mul(Np, 8n), 64n),
        5n+Nat.add(Nat.mul(Np, 8n), 64n),
        SP.sc_fuel_ok(Np),
        NatProof.Nat.is_le_add_self_l(5n, Nat.add(Nat.mul(Np, 8n), 64n)))

# Frame disjointness predicate for `S.scatter`:
# outside `[dst, dst+n)` and outside `cur[dep][0..256)`.
def SP.sc_disj(+dep: U32, +dst: U32, +n: U32, +c: U32, +gg: U32, +idx: U32) -> Bool:
  Bool.and(
    SP.out_range(dst, U32.add(dst, n), idx),
    SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx))

def SP.sc_disj_ne_cur(+dep: U32, +dst: U32, +n: U32, +c: U32, +gg: U32,
    +k: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool},
    +hdj: {SP.sc_disj(dep, dst, n, c, gg, idx) == True{} : Bool}) ->
  {U32.is_eq(U32.add(S.cur_at(dep, c, gg), k), idx) == False{} : Bool}:
  +ho = Logic.Proof.and_true_r(
          SP.out_range(dst, U32.add(dst, n), idx),
          SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx), hdj)
  +hoff = GL.GL.off_h1_lt(c, gg, hlay)
  SP.out_range_ne_b(S.cur_at(dep, c, gg), 256, k, idx,
    U32.is_lt(idx, S.cur_at(dep, c, gg)), {==}, ho,
    SP.cell256_add_nat(G.off_h1(c, gg), dep, k, hoff, hdep, hk),
    SP.cell256_add_256_nat(G.off_h1(c, gg), dep, hoff, hdep), hk)

def SP.out_range_ne_pos_b(+lo: U32, +hi: U32, +pos: U32, +idx: U32,
    b: Bool, +eb: {b == U32.is_lt(idx, lo) : Bool},
    +ho: {SP.out_range(lo, hi, idx) == True{} : Bool},
    +hlo: {Nat.is_le(U32.to_nat(lo), U32.to_nat(pos)) == True{} : Bool},
    +hhi: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(hi)) == True{} : Bool}) ->
  {U32.is_eq(pos, idx) == False{} : Bool}:
  match b:
    case True{}:
      +hlt : {Nat.is_lt(U32.to_nat(idx), U32.to_nat(pos)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(U32.to_nat(idx), U32.to_nat(lo), U32.to_nat(pos),
          SP.nat_lt_of_u32(idx, lo, Equal.sym(Bool, True{}, U32.is_lt(idx, lo), eb)), hlo)
      GL.GL.ne_idx_sym(pos, idx, hlt)
    case False{}:
      +hge : {U32.is_le(hi, idx) == True{} : Bool} =
        Equal.trans(Bool, U32.is_le(hi, idx),
          Bool.or(U32.is_lt(idx, lo), U32.is_le(hi, idx)), True{},
          Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_le(hi, idx)), False{}, U32.is_lt(idx, lo), eb), ho)
      GL.GL.ne_idx(pos, idx,
        NatProof.Nat.is_lt_le_trans(U32.to_nat(pos), U32.to_nat(hi), U32.to_nat(idx),
          hhi, SP.nat_le_of_u32(hi, idx, hge)))

def SP.sc_disj_ne_dst(+dep: U32, +dst: U32, +n: U32, +c: U32, +gg: U32,
    +pos: U32, +idx: U32,
    +hlo: {Nat.is_le(U32.to_nat(dst), U32.to_nat(pos)) == True{} : Bool},
    +hhi: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(U32.add(dst, n))) == True{} : Bool},
    +hdj: {SP.sc_disj(dep, dst, n, c, gg, idx) == True{} : Bool}) ->
  {U32.is_eq(pos, idx) == False{} : Bool}:
  +ho = Logic.Proof.and_true_l(
          SP.out_range(dst, U32.add(dst, n), idx),
          SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx), hdj)
  SP.out_range_ne_pos_b(dst, U32.add(dst, n), pos, idx,
    U32.is_lt(idx, dst), {==}, ho, hlo, hhi)

# Prefix sums of bucket counts over `ne[dep][0..q)` from the full response list `R`.
def SP.sc_psum(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +R: +List<U32>, q: Nat) -> Nat:
  match q:
    case 0n:
      0n
    case 1n++qp:
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), qp))
      Nat.add(SP.sc_psum(m0, dep, c, gg, R, qp), SP.count_u32(rq, R))

def SP.sc_psum_mono_step(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +R: +List<U32>,
    +p: Nat, +qp: Nat, eq: Bool, +eeq: {eq == Nat.is_eq(p, 1n+qp) : Bool},
    +hle: {Nat.is_le(p, 1n+qp) == True{} : Bool},
    ih: {Nat.is_le(p, qp) == True{} : Bool} ->
        {Nat.is_le(SP.sc_psum(m0, dep, c, gg, R, p), SP.sc_psum(m0, dep, c, gg, R, qp)) == True{} : Bool}) ->
  {Nat.is_le(SP.sc_psum(m0, dep, c, gg, R, p), SP.sc_psum(m0, dep, c, gg, R, 1n+qp)) == True{} : Bool}:
  match eq:
    case True{}:
      +ep : {p == 1n+qp : Nat} =
        NatProof.NatPrf.is_eq_true(p, 1n+qp, Equal.sym(Bool, True{}, Nat.is_eq(p, 1n+qp), eeq))
      %Equal.sym(Nat, p, 1n+qp, ep) :
        {Nat.is_le(SP.sc_psum(m0, dep, c, gg, R, _), SP.sc_psum(m0, dep, c, gg, R, 1n+qp)) == True{} : Bool}
      NatProof.Nat.is_le_refl(SP.sc_psum(m0, dep, c, gg, R, 1n+qp))
    case False{}:
      +hlt : {Nat.is_lt(p, 1n+qp) == True{} : Bool} =
        SP.nat_lt_of_le_ne(p, 1n+qp, hle, Equal.sym(Bool, False{}, Nat.is_eq(p, 1n+qp), eeq))
      +hpqp : {Nat.is_le(p, qp) == True{} : Bool} = NatProof.Nat.is_le_of_lt_succ(p, qp, hlt)
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), qp))
      NatProof.Nat.is_le_trans(
        SP.sc_psum(m0, dep, c, gg, R, p),
        SP.sc_psum(m0, dep, c, gg, R, qp),
        Nat.add(SP.sc_psum(m0, dep, c, gg, R, qp), SP.count_u32(rq, R)),
        ih(hpqp), FT.FT.nat_le_add_l(SP.sc_psum(m0, dep, c, gg, R, qp), SP.count_u32(rq, R)))

def SP.sc_psum_mono(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +R: +List<U32>,
    +p: Nat, q: Nat, +hle: {Nat.is_le(p, q) == True{} : Bool}) ->
  {Nat.is_le(SP.sc_psum(m0, dep, c, gg, R, p), SP.sc_psum(m0, dep, c, gg, R, q)) == True{} : Bool}:
  match q:
    case 0n:
      +ep0 : {p == 0n : Nat} = NatProof.Nat.eq_zero_of_le_zero(p, hle)
      %Equal.sym(Nat, p, 0n, ep0) :
        {Nat.is_le(SP.sc_psum(m0, dep, c, gg, R, _), 0n) == True{} : Bool}
      {==}
    case 1n++qp:
      SP.sc_psum_mono_step(m0, dep, c, gg, R, p, qp, Nat.is_eq(p, 1n+qp), {==}, hle,
        hp => SP.sc_psum_mono(m0, dep, c, gg, R, p, qp, hp))

# Decidable U32 list equality.
def SP.list_eq_u32(+xs: +List<U32>, +ys: +List<U32>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Nil{} Con{_, _}:
      False{}
    case Con{_, _} Nil{}:
      False{}
    case Con{+x, +xt} Con{+y, +yt}:
      Bool.and(U32.is_eq(x, y), SP.list_eq_u32(xt, yt))

def SP.list_eq_u32_refl(+xs: +List<U32>) -> {SP.list_eq_u32(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +xt}:
      Logic.Proof.and_intro(U32.is_eq(x, x), SP.list_eq_u32(xt, xt),
        Arr.Arr.u32_is_eq_refl(x), SP.list_eq_u32_refl(xt))

def SP.list_eq_u32_true(+xs: +List<U32>, +ys: +List<U32>,
    +h: {SP.list_eq_u32(xs, ys) == True{} : Bool}) -> {xs == ys : +List<U32>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +yt}:
      Empty.absurd({Nil{} == y <> yt : +List<U32>}, Logic.Proof.false_ne_true(h))
    case Con{+x, +xt} Nil{}:
      Empty.absurd({x <> xt == Nil{} : +List<U32>}, Logic.Proof.false_ne_true(h))
    case Con{+x, +xt} Con{+y, +yt}:
      +h1 = Logic.Proof.and_true_l(U32.is_eq(x, y), SP.list_eq_u32(xt, yt), h)
      +h2 = Logic.Proof.and_true_r(U32.is_eq(x, y), SP.list_eq_u32(xt, yt), h)
      +ex = Arr.Arr.u32_is_eq_true(x, y, h1)
      +et = SP.list_eq_u32_true(xt, yt, h2)
      Equal.trans(+List<U32>, x <> xt, y <> xt, y <> yt,
        Equal.cong(U32, +List<U32>, z => z <> xt, x, y, ex),
        Equal.cong(+List<U32>, +List<U32>, z => y <> z, xt, yt, et))

def SP.nat_lt_of_cmp_gt(+p: Nat, +q: Nat,
    +h: {Nat.cmp(p, q) == GT{} : Cmp}) -> {Nat.is_lt(q, p) == True{} : Bool}:
  match p q:
    case 0n 0n:
      Empty.absurd({False{} == True{} : Bool},
        Logic.Proof.false_ne_true(Equal.cong(Cmp, Bool, z => Cmp.is_gt(z), EQ{}, GT{}, h)))
    case 0n 1n+qp:
      Empty.absurd({False{} == True{} : Bool},
        Logic.Proof.false_ne_true(Equal.cong(Cmp, Bool, z => Cmp.is_gt(z), LT{}, GT{}, h)))
    case 1n+pp 0n:
      {==}
    case 1n+pp 1n+qp:
      SP.nat_lt_of_cmp_gt(pp, qp, h)

# Injectivity of `ne[dep][0..k)` from `SP.ne_nodup`, plus index lookup from `mem_u32`.
def SP.ne_nodup_inj_cmp(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +k: Nat, +p: Nat, +q: Nat, cmp: Cmp, +ecmp: {cmp == Nat.cmp(p, q) : Cmp},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, k) == True{} : Bool},
    +hp: {Nat.is_lt(p, k) == True{} : Bool},
    +hq: {Nat.is_lt(q, k) == True{} : Bool},
    +heq: {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), p))
           == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)) : U32}) ->
  {p == q : Nat}:
  match cmp:
    case LT{}:
      +hlt : {Nat.is_lt(p, q) == True{} : Bool} =
        Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Nat.cmp(p, q), LT{},
          Equal.sym(Cmp, LT{}, Nat.cmp(p, q), ecmp))
      +hne = SP.ne_nodup_ne(m0, dep, c, gg, k, p, q, hnd, hlt, hq)
      +ht : {U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), p)),
                       EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))) == True{} : Bool} =
        Equal.trans(Bool,
          U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), p)),
                    EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))),
          U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
                    EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))),
            EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), p)),
            EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)), heq),
          Arr.Arr.u32_is_eq_refl(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))))
      Empty.absurd({p == q : Nat},
        Logic.Proof.true_ne_false(Equal.trans(Bool, True{},
          U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), p)),
                    EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))), False{},
          Equal.sym(Bool, U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), p)),
                                    EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))), True{}, ht), hne)))
    case EQ{}:
      NatProof.NatPrf.is_eq_true(p, q,
        Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), Nat.cmp(p, q), EQ{},
          Equal.sym(Cmp, EQ{}, Nat.cmp(p, q), ecmp)))
    case GT{}:
      +hgt : {Nat.is_lt(q, p) == True{} : Bool} =
        SP.nat_lt_of_cmp_gt(p, q, Equal.sym(Cmp, GT{}, Nat.cmp(p, q), ecmp))
      +hne = SP.ne_nodup_ne(m0, dep, c, gg, k, q, p, hnd, hgt, hp)
      +ht : {U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
                       EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), p))) == True{} : Bool} =
        Equal.trans(Bool,
          U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
                    EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), p))),
          U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
                    EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)), z),
            EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), p)),
            EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)), heq),
          Arr.Arr.u32_is_eq_refl(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))))
      Empty.absurd({p == q : Nat},
        Logic.Proof.true_ne_false(Equal.trans(Bool, True{},
          U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
                    EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), p))), False{},
          Equal.sym(Bool, U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
                                    EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), p))), True{}, ht), hne)))

def SP.ne_nodup_inj(+m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +k: Nat, +p: Nat, +q: Nat,
    +hnd: {SP.ne_nodup(m0, dep, c, gg, k) == True{} : Bool},
    +hp: {Nat.is_lt(p, k) == True{} : Bool},
    +hq: {Nat.is_lt(q, k) == True{} : Bool},
    +heq: {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), p))
           == EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)) : U32}) ->
  {p == q : Nat}:
  SP.ne_nodup_inj_cmp(m0, dep, c, gg, k, p, q, Nat.cmp(p, q), {==}, hnd, hp, hq, heq)

# Find the index `q0 < k` of `r` in `ne[dep][j..j+k)` (pure computable finder + soundness).
def SP.ne_idx_pick(b: Bool, +j: Nat, +rec: Nat) -> Nat:
  match b:
    case True{}:
      j
    case False{}:
      rec

def SP.ne_idx(k: Nat, +m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +r: U32, +j: Nat) -> Nat:
  match k:
    case 0n:
      j
    case 1n+kp:
      SP.ne_idx_pick(U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)), r),
        j, SP.ne_idx(kp, m0, dep, c, gg, r, 1n+j))

def SP.ne_idx_ok_b(+kp: Nat, +m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +r: U32, +j: Nat,
    eq: Bool, +eeq: {eq == U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)), r) : Bool},
    +hmem: {Bool.or(U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)), r),
                    SP.mem_u32(r, SP.cells_from(m0, S.ne_at(dep, c, gg), kp, 1n+j))) == True{} : Bool},
    ih: {SP.mem_u32(r, SP.cells_from(m0, S.ne_at(dep, c, gg), kp, 1n+j)) == True{} : Bool} ->
        Arr.Arr.DPair<
          {Nat.is_lt(SP.ne_idx(kp, m0, dep, c, gg, r, 1n+j), Nat.add(1n+j, kp)) == True{} : Bool},
          {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), SP.ne_idx(kp, m0, dep, c, gg, r, 1n+j))) == r : U32}>) ->
  Arr.Arr.DPair<
    {Nat.is_lt(SP.ne_idx(1n+kp, m0, dep, c, gg, r, j), Nat.add(j, 1n+kp)) == True{} : Bool},
    {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), SP.ne_idx(1n+kp, m0, dep, c, gg, r, j))) == r : U32}>:
  match eq:
    case True{}:
      %eeq :
        Arr.Arr.DPair<
          {Nat.is_lt(SP.ne_idx_pick(_, j, SP.ne_idx(kp, m0, dep, c, gg, r, 1n+j)),
             Nat.add(j, 1n+kp)) == True{} : Bool},
          {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg),
             SP.ne_idx_pick(_, j, SP.ne_idx(kp, m0, dep, c, gg, r, 1n+j)))) == r : U32}>
      Arr.DPair{
        SP.nat_lt_of_succ_le(j, Nat.add(j, 1n+kp), SP.succ_le_add_succ(j, kp)),
        Arr.Arr.u32_is_eq_true(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)), r,
          Equal.sym(Bool, True{}, U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)), r), eeq))}
    case False{}:
      %eeq :
        Arr.Arr.DPair<
          {Nat.is_lt(SP.ne_idx_pick(_, j, SP.ne_idx(kp, m0, dep, c, gg, r, 1n+j)),
             Nat.add(j, 1n+kp)) == True{} : Bool},
          {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg),
             SP.ne_idx_pick(_, j, SP.ne_idx(kp, m0, dep, c, gg, r, 1n+j)))) == r : U32}>
      +ht : {SP.mem_u32(r, SP.cells_from(m0, S.ne_at(dep, c, gg), kp, 1n+j)) == True{} : Bool} =
        Equal.trans(Bool, SP.mem_u32(r, SP.cells_from(m0, S.ne_at(dep, c, gg), kp, 1n+j)),
          Bool.or(U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)), r),
                  SP.mem_u32(r, SP.cells_from(m0, S.ne_at(dep, c, gg), kp, 1n+j))), True{},
          Equal.cong(Bool, Bool, z => Bool.or(z, SP.mem_u32(r, SP.cells_from(m0, S.ne_at(dep, c, gg), kp, 1n+j))),
            False{}, U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)), r), eeq), hmem)
      +p = ih(ht)
      +q = SP.ne_idx(kp, m0, dep, c, gg, r, 1n+j)
      +hlt = SP.dfst(
               {Nat.is_lt(q, Nat.add(1n+j, kp)) == True{} : Bool},
               {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)) == r : U32}, p)
      +heq = SP.dsnd(
               {Nat.is_lt(q, Nat.add(1n+j, kp)) == True{} : Bool},
               {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)) == r : U32}, p)
      Arr.DPair{SP.nat_lt_eq_r(q, Nat.add(1n+j, kp), Nat.add(j, 1n+kp), SP.add_succ_shift(j, kp), hlt), heq}

def SP.ne_idx_ok(k: Nat, +m0: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +r: U32, +j: Nat,
    +hmem: {SP.mem_u32(r, SP.cells_from(m0, S.ne_at(dep, c, gg), k, j)) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {Nat.is_lt(SP.ne_idx(k, m0, dep, c, gg, r, j), Nat.add(j, k)) == True{} : Bool},
    {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), SP.ne_idx(k, m0, dep, c, gg, r, j))) == r : U32}>:
  match k:
    case 0n:
      Empty.absurd(
        Arr.Arr.DPair<
          {Nat.is_lt(j, Nat.add(j, 0n)) == True{} : Bool},
          {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)) == r : U32}>,
        Logic.Proof.false_ne_true(hmem))
    case 1n++kp:
      SP.ne_idx_ok_b(kp, m0, dep, c, gg, r, j,
        U32.is_eq(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), j)), r), {==}, hmem,
        ht => SP.ne_idx_ok(kp, m0, dep, c, gg, r, 1n+j, ht))

# List count over append & strict bound `count_u32(fb0, R_pref) < count_u32(fb0, R_full)`.
def SP.count_append_b(b: Bool, +a: Nat, +c: Nat) ->
  {Nat.add(SP.inc_if(b, a), c) == SP.inc_if(b, Nat.add(a, c)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def SP.count_append(+r: U32, +xs: +List<U32>, +ys: +List<U32>) ->
  {SP.count_u32(r, List.append(&2, U32, xs, ys))
   == Nat.add(SP.count_u32(r, xs), SP.count_u32(r, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat,
        SP.inc_if(U32.is_eq(h, r), SP.count_u32(r, List.append(&2, U32, t, ys))),
        SP.inc_if(U32.is_eq(h, r), Nat.add(SP.count_u32(r, t), SP.count_u32(r, ys))),
        Nat.add(SP.inc_if(U32.is_eq(h, r), SP.count_u32(r, t)), SP.count_u32(r, ys)),
        Equal.cong(Nat, Nat, z => SP.inc_if(U32.is_eq(h, r), z),
          SP.count_u32(r, List.append(&2, U32, t, ys)),
          Nat.add(SP.count_u32(r, t), SP.count_u32(r, ys)), SP.count_append(r, t, ys)),
        Equal.sym(Nat,
          Nat.add(SP.inc_if(U32.is_eq(h, r), SP.count_u32(r, t)), SP.count_u32(r, ys)),
          SP.inc_if(U32.is_eq(h, r), Nat.add(SP.count_u32(r, t), SP.count_u32(r, ys))),
          SP.count_append_b(U32.is_eq(h, r), SP.count_u32(r, t), SP.count_u32(r, ys))))

def SP.count_le_of_prefix(+r: U32, +xs: +List<U32>, +ys: +List<U32>) ->
  {Nat.is_le(SP.count_u32(r, xs), SP.count_u32(r, List.append(&2, U32, xs, ys))) == True{} : Bool}:
  NatProof.Nat.is_le_eq_r(SP.count_u32(r, xs),
    Nat.add(SP.count_u32(r, xs), SP.count_u32(r, ys)),
    SP.count_u32(r, List.append(&2, U32, xs, ys)),
    Equal.sym(Nat, SP.count_u32(r, List.append(&2, U32, xs, ys)),
      Nat.add(SP.count_u32(r, xs), SP.count_u32(r, ys)), SP.count_append(r, xs, ys)),
    FT.FT.nat_le_add_l(SP.count_u32(r, xs), SP.count_u32(r, ys)))

def SP.count_lt_of_prefix_elem(+r: U32, +xs: +List<U32>, +ys: +List<U32>) ->
  {Nat.is_lt(SP.count_u32(r, xs), SP.count_u32(r, List.append(&2, U32, xs, r <> ys))) == True{} : Bool}:
  +e1 : {SP.count_u32(r, r <> ys) == 1n+SP.count_u32(r, ys) : Nat} =
    Equal.cong(Bool, Nat, z => SP.inc_if(z, SP.count_u32(r, ys)),
      U32.is_eq(r, r), True{}, Arr.Arr.u32_is_eq_refl(r))
  +e2 : {SP.count_u32(r, List.append(&2, U32, xs, r <> ys))
         == Nat.add(SP.count_u32(r, xs), 1n+SP.count_u32(r, ys)) : Nat} =
    Equal.trans(Nat,
      SP.count_u32(r, List.append(&2, U32, xs, r <> ys)),
      Nat.add(SP.count_u32(r, xs), SP.count_u32(r, r <> ys)),
      Nat.add(SP.count_u32(r, xs), 1n+SP.count_u32(r, ys)),
      SP.count_append(r, xs, r <> ys),
      Equal.cong(Nat, Nat, z => Nat.add(SP.count_u32(r, xs), z),
        SP.count_u32(r, r <> ys), 1n+SP.count_u32(r, ys), e1))
  SP.nat_lt_eq_r(SP.count_u32(r, xs),
    Nat.add(SP.count_u32(r, xs), 1n+SP.count_u32(r, ys)),
    SP.count_u32(r, List.append(&2, U32, xs, r <> ys)),
    Equal.sym(Nat, SP.count_u32(r, List.append(&2, U32, xs, r <> ys)),
      Nat.add(SP.count_u32(r, xs), 1n+SP.count_u32(r, ys)), e2),
    SP.nat_lt_of_succ_le(SP.count_u32(r, xs),
      Nat.add(SP.count_u32(r, xs), 1n+SP.count_u32(r, ys)),
      SP.succ_le_add_succ(SP.count_u32(r, xs), SP.count_u32(r, ys))))

def SP.list_subset_append_r(+xs: +List<U32>, +ys: +List<U32>, +ds: +List<U32>,
    +h: {SP.list_subset(List.append(&2, U32, xs, ys), ds) == True{} : Bool}) ->
  {SP.list_subset(ys, ds) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +xt}:
      SP.list_subset_append_r(xt, ys, ds,
        Logic.Proof.and_true_r(SP.mem_u32(x, ds), SP.list_subset(List.append(&2, U32, xt, ys), ds), h))

# ---------------------------------------------------------------------------
# Sub-block 3.2: Scatter invariant, single-step update, loop induction,
#                and top-level `SP.scatter_ok` / `SP.scatter_frame`
# ---------------------------------------------------------------------------

def SP.sc_inv(k: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +c: U32, +g: U32,
    +dep: U32, +dst: U32, +gg: U32, +sb: U32, +I: Nat, +N: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++kp:
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +S_pref = SP.cells(m0, sb, I)
      +R_pref = SP.map_fb(m0, c, g, S_pref)
      +R_full = SP.map_fb(m0, c, g, SP.cells(m0, sb, N))
      +wq = SP.count_u32(rq, R_pref)
      +base_nat = Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, kp))
      +start_q = U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, R_full, kp)))
      Bool.and(
        SP.sc_inv(kp, m0, m, c, g, dep, dst, gg, sb, I, N),
        Bool.and(
          Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), rq))),
                    Nat.add(wq, base_nat)),
          SP.list_eq_u32(SP.cells(m, start_q, wq), SP.filter_fb(m0, c, g, rq, S_pref))))

def SP.sc_cur_init(k: Nat, +m0: EV.EV.Tr, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +R: +List<U32>) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++kp:
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))
      Bool.and(
        SP.sc_cur_init(kp, m0, dep, dst, c, gg, R),
        Nat.is_eq(U32.to_nat(EV.EV.vget(m0, U32.add(S.cur_at(dep, c, gg), rq))),
                  Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R, kp))))

def SP.sc_inv_of_init(k: Nat, +m0: EV.EV.Tr, +c: U32, +g: U32, +dep: U32,
    +dst: U32, +gg: U32, +sb: U32, +N: Nat,
    +hinit: {SP.sc_cur_init(k, m0, dep, dst, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, N))) == True{} : Bool}) ->
  {SP.sc_inv(k, m0, m0, c, g, dep, dst, gg, sb, 0n, N) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +R_full = SP.map_fb(m0, c, g, SP.cells(m0, sb, N))
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +hl = Logic.Proof.and_true_l(
              SP.sc_cur_init(kp, m0, dep, dst, c, gg, R_full),
              Nat.is_eq(U32.to_nat(EV.EV.vget(m0, U32.add(S.cur_at(dep, c, gg), rq))),
                        Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, kp))), hinit)
      +hr = Logic.Proof.and_true_r(
              SP.sc_cur_init(kp, m0, dep, dst, c, gg, R_full),
              Nat.is_eq(U32.to_nat(EV.EV.vget(m0, U32.add(S.cur_at(dep, c, gg), rq))),
                        Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, kp))), hinit)
      Logic.Proof.and_intro(
        SP.sc_inv(kp, m0, m0, c, g, dep, dst, gg, sb, 0n, N),
        Bool.and(
          Nat.is_eq(U32.to_nat(EV.EV.vget(m0, U32.add(S.cur_at(dep, c, gg), rq))),
                    Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, kp))),
          True{}),
        SP.sc_inv_of_init(kp, m0, c, g, dep, dst, gg, sb, N, hl),
        Logic.Proof.and_intro(
          Nat.is_eq(U32.to_nat(EV.EV.vget(m0, U32.add(S.cur_at(dep, c, gg), rq))),
                    Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, kp))),
          True{}, hr, {==}))

# Pointwise extraction from `SP.sc_inv` at any `q < k`.
def SP.sc_inv_at_step(+kp: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +c: U32, +g: U32,
    +dep: U32, +dst: U32, +gg: U32, +sb: U32, +I: Nat, +N: Nat, +q: Nat,
    eq: Bool, +eeq: {eq == Nat.is_eq(q, kp) : Bool},
    +hcur: {Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg),
                      EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))))),
              Nat.add(SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)),
                        SP.map_fb(m0, c, g, SP.cells(m0, sb, I))),
                      Nat.add(U32.to_nat(dst),
                        SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, N)), kp)))) == True{} : Bool},
    +hbuc: {SP.list_eq_u32(
              SP.cells(m, U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, N)), kp))),
                SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)),
                  SP.map_fb(m0, c, g, SP.cells(m0, sb, I)))),
              SP.filter_fb(m0, c, g, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)),
                SP.cells(m0, sb, I))) == True{} : Bool},
    +hqlt: {Nat.is_lt(q, 1n+kp) == True{} : Bool},
    ih: {Nat.is_lt(q, kp) == True{} : Bool} ->
        Arr.Arr.DPair<
          {U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg),
             EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)))))
           == Nat.add(SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
                        SP.map_fb(m0, c, g, SP.cells(m0, sb, I))),
                      Nat.add(U32.to_nat(dst),
                        SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, N)), q))) : Nat},
          {SP.cells(m, U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, N)), q))),
             SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
               SP.map_fb(m0, c, g, SP.cells(m0, sb, I))))
           == SP.filter_fb(m0, c, g, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
                SP.cells(m0, sb, I)) : +List<U32>}>) ->
  Arr.Arr.DPair<
    {U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg),
       EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)))))
     == Nat.add(SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
                  SP.map_fb(m0, c, g, SP.cells(m0, sb, I))),
                Nat.add(U32.to_nat(dst),
                  SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, N)), q))) : Nat},
    {SP.cells(m, U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, N)), q))),
       SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
         SP.map_fb(m0, c, g, SP.cells(m0, sb, I))))
     == SP.filter_fb(m0, c, g, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
          SP.cells(m0, sb, I)) : +List<U32>}>:
  match eq:
    case True{}:
      +eq_k : {q == kp : Nat} =
        NatProof.NatPrf.is_eq_true(q, kp, Equal.sym(Bool, True{}, Nat.is_eq(q, kp), eeq))
      +R_pref = SP.map_fb(m0, c, g, SP.cells(m0, sb, I))
      +R_full = SP.map_fb(m0, c, g, SP.cells(m0, sb, N))
      %Equal.sym(Nat, q, kp, eq_k) :
        Arr.Arr.DPair<
          {U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg),
             EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), _)))))
           == Nat.add(SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), _)), R_pref),
                      Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, _))) : Nat},
          {SP.cells(m, U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, R_full, _))),
             SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), _)), R_pref))
           == SP.filter_fb(m0, c, g, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), _)),
                SP.cells(m0, sb, I)) : +List<U32>}>
      +rk = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))
      Arr.DPair{
        NatProof.NatPrf.is_eq_true(
          U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), rk))),
          Nat.add(SP.count_u32(rk, R_pref), Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, kp))),
          hcur),
        SP.list_eq_u32_true(
          SP.cells(m, U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, R_full, kp))), SP.count_u32(rk, R_pref)),
          SP.filter_fb(m0, c, g, rk, SP.cells(m0, sb, I)), hbuc)}
    case False{}:
      +hlt : {Nat.is_lt(q, kp) == True{} : Bool} =
        SP.nat_lt_of_le_ne(q, kp, NatProof.Nat.is_le_of_lt_succ(q, kp, hqlt),
          Equal.sym(Bool, False{}, Nat.is_eq(q, kp), eeq))
      ih(hlt)

def SP.sc_inv_at(k: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +c: U32, +g: U32,
    +dep: U32, +dst: U32, +gg: U32, +sb: U32, +I: Nat, +N: Nat, +q: Nat,
    +hinv: {SP.sc_inv(k, m0, m, c, g, dep, dst, gg, sb, I, N) == True{} : Bool},
    +hqlt: {Nat.is_lt(q, k) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg),
       EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)))))
     == Nat.add(SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
                  SP.map_fb(m0, c, g, SP.cells(m0, sb, I))),
                Nat.add(U32.to_nat(dst),
                  SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, N)), q))) : Nat},
    {SP.cells(m, U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, N)), q))),
       SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
         SP.map_fb(m0, c, g, SP.cells(m0, sb, I))))
     == SP.filter_fb(m0, c, g, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
          SP.cells(m0, sb, I)) : +List<U32>}>:
  match k:
    case 0n:
      +R_pref = SP.map_fb(m0, c, g, SP.cells(m0, sb, I))
      +R_full = SP.map_fb(m0, c, g, SP.cells(m0, sb, N))
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))
      Empty.absurd(
        Arr.Arr.DPair<
          {U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), rq)))
           == Nat.add(SP.count_u32(rq, R_pref), Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q))) : Nat},
          {SP.cells(m, U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, R_full, q))), SP.count_u32(rq, R_pref))
           == SP.filter_fb(m0, c, g, rq, SP.cells(m0, sb, I)) : +List<U32>}>,
        NatProof.Nat.not_lt_zero(q, hqlt))
    case 1n++kp:
      +S_pref = SP.cells(m0, sb, I)
      +R_pref = SP.map_fb(m0, c, g, S_pref)
      +R_full = SP.map_fb(m0, c, g, SP.cells(m0, sb, N))
      +rk = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +wk = SP.count_u32(rk, R_pref)
      +bkn = Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, kp))
      +sk = U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, R_full, kp)))
      +hl = Logic.Proof.and_true_l(
              SP.sc_inv(kp, m0, m, c, g, dep, dst, gg, sb, I, N),
              Bool.and(Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), rk))), Nat.add(wk, bkn)),
                       SP.list_eq_u32(SP.cells(m, sk, wk), SP.filter_fb(m0, c, g, rk, S_pref))), hinv)
      +hr = Logic.Proof.and_true_r(
              SP.sc_inv(kp, m0, m, c, g, dep, dst, gg, sb, I, N),
              Bool.and(Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), rk))), Nat.add(wk, bkn)),
                       SP.list_eq_u32(SP.cells(m, sk, wk), SP.filter_fb(m0, c, g, rk, S_pref))), hinv)
      +hcur = Logic.Proof.and_true_l(
                Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), rk))), Nat.add(wk, bkn)),
                SP.list_eq_u32(SP.cells(m, sk, wk), SP.filter_fb(m0, c, g, rk, S_pref)), hr)
      +hbuc = Logic.Proof.and_true_r(
                Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), rk))), Nat.add(wk, bkn)),
                SP.list_eq_u32(SP.cells(m, sk, wk), SP.filter_fb(m0, c, g, rk, S_pref)), hr)
      SP.sc_inv_at_step(kp, m0, m, c, g, dep, dst, gg, sb, I, N, q, Nat.is_eq(q, kp), {==},
        hcur, hbuc, hqlt,
        hlt => SP.sc_inv_at(kp, m0, m, c, g, dep, dst, gg, sb, I, N, q, hl, hlt))

# Generic preservation of `SP.cells_from(m, base, len, j)` under any write `widx`
# outside `[base + j, base + j + len)`, where `base + j + len <= off_cnt` and `j + len < 65536`.
def SP.ne_of_outside_b(+a: U32, +lo: Nat, +hi: Nat, +widx: U32,
    b: Bool, +eb: {b == Nat.is_lt(U32.to_nat(widx), lo) : Bool},
    +hout: {Bool.or(Nat.is_lt(U32.to_nat(widx), lo), Nat.is_le(hi, U32.to_nat(widx))) == True{} : Bool},
    +hlo: {Nat.is_le(lo, U32.to_nat(a)) == True{} : Bool},
    +hhi: {Nat.is_lt(U32.to_nat(a), hi) == True{} : Bool}) ->
  {U32.is_eq(widx, a) == False{} : Bool}:
  match b:
    case True{}:
      +hlt = NatProof.Nat.is_lt_le_trans(U32.to_nat(widx), lo, U32.to_nat(a),
               Equal.sym(Bool, True{}, Nat.is_lt(U32.to_nat(widx), lo), eb), hlo)
      GL.GL.ne_idx(widx, a, hlt)
    case False{}:
      +hge : {Nat.is_le(hi, U32.to_nat(widx)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(hi, U32.to_nat(widx)),
          Bool.or(Nat.is_lt(U32.to_nat(widx), lo), Nat.is_le(hi, U32.to_nat(widx))), True{},
          Equal.cong(Bool, Bool, z => Bool.or(z, Nat.is_le(hi, U32.to_nat(widx))),
            False{}, Nat.is_lt(U32.to_nat(widx), lo), eb), hout)
      GL.GL.ne_idx_sym(widx, a, NatProof.Nat.is_lt_le_trans(U32.to_nat(a), hi, U32.to_nat(widx), hhi, hge))

def SP.out_widen_lo_b(+lo1: Nat, +lo2: Nat, +hi1: Nat, +hi2: Nat, +w: Nat,
    b: Bool, +eb: {b == Nat.is_lt(w, lo1) : Bool},
    +hout: {Bool.or(Nat.is_lt(w, lo1), Nat.is_le(hi1, w)) == True{} : Bool},
    +hlo: {Nat.is_le(lo1, lo2) == True{} : Bool},
    +ehi: {hi2 == hi1 : Nat}) ->
  {Bool.or(Nat.is_lt(w, lo2), Nat.is_le(hi2, w)) == True{} : Bool}:
  match b:
    case True{}:
      +hlt = NatProof.Nat.is_lt_le_trans(w, lo1, lo2,
               Equal.sym(Bool, True{}, Nat.is_lt(w, lo1), eb), hlo)
      Equal.cong(Bool, Bool, z => Bool.or(z, Nat.is_le(hi2, w)), Nat.is_lt(w, lo2), True{}, hlt)
    case False{}:
      +hge1 : {Nat.is_le(hi1, w) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(hi1, w),
          Bool.or(Nat.is_lt(w, lo1), Nat.is_le(hi1, w)), True{},
          Equal.cong(Bool, Bool, z => Bool.or(z, Nat.is_le(hi1, w)), False{}, Nat.is_lt(w, lo1), eb), hout)
      +hge2 : {Nat.is_le(hi2, w) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(w, hi1, hi2, Equal.sym(Nat, hi2, hi1, ehi), hge1)
      Equal.trans(Bool,
        Bool.or(Nat.is_lt(w, lo2), Nat.is_le(hi2, w)),
        Bool.or(Nat.is_lt(w, lo2), True{}), True{},
        Equal.cong(Bool, Bool, z => Bool.or(Nat.is_lt(w, lo2), z), Nat.is_le(hi2, w), True{}, hge2),
        SP.or_true_r(Nat.is_lt(w, lo2)))

def SP.cells_vset_out(len: Nat, +d: Nat, +m: EV.EV.Tr, +c: U32, +gg: U32,
    +base: U32, +j: Nat, +widx: U32, +val: U32, +lim: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hbase30: {U32.is_lt(base, 1073741824) == True{} : Bool},
    +hlim65: {U32.is_lt(lim, 65536) == True{} : Bool},
    +hjlen: {Nat.is_le(Nat.add(j, len), U32.to_nat(lim)) == True{} : Bool},
    +hhi_cnt: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.add(j, len)), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool},
    +hzw: {Arr.Arr.u32_zero_from(d, widx) == True{} : Bool},
    +hout: {Bool.or(Nat.is_lt(U32.to_nat(widx), Nat.add(U32.to_nat(base), j)),
                    Nat.is_le(Nat.add(U32.to_nat(base), Nat.add(j, len)), U32.to_nat(widx))) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m)) ->
  {SP.cells_from(EV.EV.vset(m, widx, val), base, len, j)
   == SP.cells_from(m, base, len, j) : +List<U32>}:
  match len:
    case 0n:
      {==}
    case 1n++lp:
      +hj_lt_jl : {Nat.is_lt(j, Nat.add(j, 1n+lp)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(j, Nat.add(j, 1n+lp), SP.succ_le_add_succ(j, lp))
      +hj_lt_lim : {Nat.is_lt(j, U32.to_nat(lim)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(j, Nat.add(j, 1n+lp), U32.to_nat(lim), hj_lt_jl, hjlen)
      +hj65 : {Nat.is_lt(j, U32.to_nat(65536)) == True{} : Bool} =
        SP.nat_lt_trans(j, U32.to_nat(lim), U32.to_nat(65536), hj_lt_lim, SP.nat_lt_of_u32(lim, 65536, hlim65))
      +efn : {U32.to_nat(U32.from_nat(j)) == j : Nat} =
        SP.u32_from_nat_to_nat(17n, j, 65536, {==}, hj65, {==})
      +hfn30 : {U32.is_lt(U32.from_nat(j), 1073741824) == True{} : Bool} =
        SP.u32_lt_trans(U32.from_nat(j), 65536, 1073741824,
          SP.from_nat_lt_u32(17n, j, 65536, {==}, hj65, {==}), {==})
      +ea : {U32.to_nat(EP.EP.at(base, j)) == Nat.add(U32.to_nat(base), j) : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.add(base, U32.from_nat(j))),
          Nat.add(U32.to_nat(base), U32.to_nat(U32.from_nat(j))), Nat.add(U32.to_nat(base), j),
          GL.GL.add_nat(base, U32.from_nat(j), hbase30, hfn30),
          Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(base), z), U32.to_nat(U32.from_nat(j)), j, efn))
      +ha_lt_hi : {Nat.is_lt(U32.to_nat(EP.EP.at(base, j)),
                             Nat.add(U32.to_nat(base), Nat.add(j, 1n+lp))) == True{} : Bool} =
        SP.nat_lt_eq_l(Nat.add(U32.to_nat(base), j), U32.to_nat(EP.EP.at(base, j)),
          Nat.add(U32.to_nat(base), Nat.add(j, 1n+lp)),
          Equal.sym(Nat, U32.to_nat(EP.EP.at(base, j)), Nat.add(U32.to_nat(base), j), ea),
          FT.FT.nat_lt_add_l(j, Nat.add(j, 1n+lp), U32.to_nat(base), hj_lt_jl))
      +ha_lt_cnt : {Nat.is_lt(U32.to_nat(EP.EP.at(base, j)), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(U32.to_nat(EP.EP.at(base, j)),
          Nat.add(U32.to_nat(base), Nat.add(j, 1n+lp)), U32.to_nat(G.off_cnt(c, gg)), ha_lt_hi, hhi_cnt)
      +hza = SP.zf_of_lt_cnt(d, c, gg, EP.EP.at(base, j), hlay, hdlt, hfit, ha_lt_cnt)
      +hlo_a : {Nat.is_le(Nat.add(U32.to_nat(base), j), U32.to_nat(EP.EP.at(base, j))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(U32.to_nat(base), j),
          Nat.add(U32.to_nat(base), j), U32.to_nat(EP.EP.at(base, j)),
          Equal.sym(Nat, U32.to_nat(EP.EP.at(base, j)), Nat.add(U32.to_nat(base), j), ea),
          NatProof.Nat.is_le_refl(Nat.add(U32.to_nat(base), j)))
      +hne = SP.ne_of_outside_b(EP.EP.at(base, j),
               Nat.add(U32.to_nat(base), j), Nat.add(U32.to_nat(base), Nat.add(j, 1n+lp)), widx,
               Nat.is_lt(U32.to_nat(widx), Nat.add(U32.to_nat(base), j)), {==}, hout, hlo_a, ha_lt_hi)
      +m1 = EV.EV.vset(m, widx, val)
      +ev : {EV.EV.vget(m1, EP.EP.at(base, j)) == EV.EV.vget(m, EP.EP.at(base, j)) : U32} =
        EV.EV.vget_vset_diff(d, m, widx, EP.EP.at(base, j), val, hd, hdlt, hzw, hza, hne)
      +eshift : {Nat.add(1n+j, lp) == Nat.add(j, 1n+lp) : Nat} = SP.add_succ_shift(j, lp)
      +hjlen2 : {Nat.is_le(Nat.add(1n+j, lp), U32.to_nat(lim)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(U32.to_nat(lim), Nat.add(j, 1n+lp), Nat.add(1n+j, lp),
          Equal.sym(Nat, Nat.add(1n+j, lp), Nat.add(j, 1n+lp), eshift), hjlen)
      +hhi_cnt2 : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.add(1n+j, lp)), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(U32.to_nat(G.off_cnt(c, gg)),
          Nat.add(U32.to_nat(base), Nat.add(j, 1n+lp)), Nat.add(U32.to_nat(base), Nat.add(1n+j, lp)),
          Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(base), z),
            Nat.add(j, 1n+lp), Nat.add(1n+j, lp),
            Equal.sym(Nat, Nat.add(1n+j, lp), Nat.add(j, 1n+lp), eshift)), hhi_cnt)
      +hout2 : {Bool.or(Nat.is_lt(U32.to_nat(widx), Nat.add(U32.to_nat(base), 1n+j)),
                        Nat.is_le(Nat.add(U32.to_nat(base), Nat.add(1n+j, lp)), U32.to_nat(widx))) == True{} : Bool} =
        SP.out_widen_lo_b(
          Nat.add(U32.to_nat(base), j), Nat.add(U32.to_nat(base), 1n+j),
          Nat.add(U32.to_nat(base), Nat.add(j, 1n+lp)), Nat.add(U32.to_nat(base), Nat.add(1n+j, lp)),
          U32.to_nat(widx), Nat.is_lt(U32.to_nat(widx), Nat.add(U32.to_nat(base), j)), {==}, hout,
          NatProof.Nat.is_le_eq_r(Nat.add(U32.to_nat(base), j),
            1n+Nat.add(U32.to_nat(base), j), Nat.add(U32.to_nat(base), 1n+j),
            Equal.sym(Nat, Nat.add(U32.to_nat(base), 1n+j), 1n+Nat.add(U32.to_nat(base), j),
              NatProof.NatPrf.add_succ(U32.to_nat(base), j)),
            NatProof.Nat.is_le_add_self_l(1n, Nat.add(U32.to_nat(base), j))),
          Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(base), z), Nat.add(1n+j, lp), Nat.add(j, 1n+lp), eshift))
      +ih = SP.cells_vset_out(lp, d, m, c, gg, base, 1n+j, widx, val, lim,
              hlay, hdlt, hfit, hbase30, hlim65, hjlen2, hhi_cnt2, hzw, hout2, hd)
      Equal.trans(+List<U32>,
        EV.EV.vget(m1, EP.EP.at(base, j)) <> SP.cells_from(m1, base, lp, 1n+j),
        EV.EV.vget(m, EP.EP.at(base, j)) <> SP.cells_from(m1, base, lp, 1n+j),
        EV.EV.vget(m, EP.EP.at(base, j)) <> SP.cells_from(m, base, lp, 1n+j),
        Equal.cong(U32, +List<U32>, z => z <> SP.cells_from(m1, base, lp, 1n+j),
          EV.EV.vget(m1, EP.EP.at(base, j)), EV.EV.vget(m, EP.EP.at(base, j)), ev),
        Equal.cong(+List<U32>, +List<U32>, z => EV.EV.vget(m, EP.EP.at(base, j)) <> z,
          SP.cells_from(m1, base, lp, 1n+j), SP.cells_from(m, base, lp, 1n+j), ih))

# Preserving `agrees_slice` and `agrees_fb_slice` across `m3 -> m4` (writing `pos` in `[dst, dst+n)`).
def SP.out_range_sd_b(+sb: U32, +dst: U32, +n: U32, +pos: U32,
    b: Bool, +eb: {b == U32.is_le(U32.add(sb, n), dst) : Bool},
    +hdisj: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hlo: {Nat.is_le(U32.to_nat(dst), U32.to_nat(pos)) == True{} : Bool},
    +hhi: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(U32.add(dst, n))) == True{} : Bool}) ->
  {SP.out_range(sb, U32.add(sb, n), pos) == True{} : Bool}:
  match b:
    case True{}:
      +hle : {U32.is_le(U32.add(sb, n), pos) == True{} : Bool} =
        SP.u32_le_of_nat(U32.add(sb, n), pos,
          NatProof.Nat.is_le_trans(U32.to_nat(U32.add(sb, n)), U32.to_nat(dst), U32.to_nat(pos),
            SP.nat_le_of_u32(U32.add(sb, n), dst, Equal.sym(Bool, True{}, U32.is_le(U32.add(sb, n), dst), eb)), hlo))
      Equal.trans(Bool,
        Bool.or(U32.is_lt(pos, sb), U32.is_le(U32.add(sb, n), pos)),
        Bool.or(U32.is_lt(pos, sb), True{}), True{},
        Equal.cong(Bool, Bool, z => Bool.or(U32.is_lt(pos, sb), z),
          U32.is_le(U32.add(sb, n), pos), True{}, hle),
        SP.or_true_r(U32.is_lt(pos, sb)))
    case False{}:
      +hdn : {U32.is_le(U32.add(dst, n), sb) == True{} : Bool} =
        Equal.trans(Bool, U32.is_le(U32.add(dst, n), sb),
          Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)), True{},
          Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_le(U32.add(dst, n), sb)),
            False{}, U32.is_le(U32.add(sb, n), dst), eb), hdisj)
      +hlt : {U32.is_lt(pos, sb) == True{} : Bool} =
        SP.u32_lt_of_nat(pos, sb,
          NatProof.Nat.is_lt_le_trans(U32.to_nat(pos), U32.to_nat(U32.add(dst, n)), U32.to_nat(sb),
            hhi, SP.nat_le_of_u32(U32.add(dst, n), sb, hdn)))
      Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_le(U32.add(sb, n), pos)),
        U32.is_lt(pos, sb), True{}, hlt)

def SP.agrees_slice_vset_out(rem: Nat, +d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +c: U32, +gg: U32, +sb: U32, +n: U32, +j: Nat, +widx: U32, +val: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hjr: {Nat.is_le(Nat.add(j, rem), U32.to_nat(n)) == True{} : Bool},
    +hzw: {Arr.Arr.u32_zero_from(d, widx) == True{} : Bool},
    +ho: {SP.out_range(sb, U32.add(sb, n), widx) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +ha: {SP.agrees_slice(rem, m0, m, sb, j) == True{} : Bool}) ->
  {SP.agrees_slice(rem, m0, EV.EV.vset(m, widx, val), sb, j) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +a = EP.EP.at(sb, j)
      +h1 = Logic.Proof.and_true_l(U32.is_eq(EV.EV.vget(m, a), EV.EV.vget(m0, a)),
              SP.agrees_slice(rp, m0, m, sb, 1n+j), ha)
      +h2 = Logic.Proof.and_true_r(U32.is_eq(EV.EV.vget(m, a), EV.EV.vget(m0, a)),
              SP.agrees_slice(rp, m0, m, sb, 1n+j), ha)
      +hjlt : {Nat.is_lt(j, U32.to_nat(n)) == True{} : Bool} =
        SP.nat_lt_of_succ_le(j, U32.to_nat(n),
          NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), U32.to_nat(n), SP.succ_le_add_succ(j, rp), hjr))
      +hn65 : {U32.is_lt(n, 65536) == True{} : Bool} = SP.u32_le_lt_trans(n, c, 65536, hnle, hc)
      +hsb30 : {U32.is_lt(sb, 1073741824) == True{} : Bool} =
        SP.u32_lt_trans(sb, G.off_cnt(c, gg), 1073741824, hsb_lo, GL.GL.off_cnt_lt(c, gg, hlay))
      +hn30 : {U32.is_lt(n, 1073741824) == True{} : Bool} = SP.u32_lt_trans(n, 65536, 1073741824, hn65, {==})
      +hj65 : {Nat.is_lt(j, U32.to_nat(65536)) == True{} : Bool} =
        SP.nat_lt_trans(j, U32.to_nat(n), U32.to_nat(65536), hjlt, SP.nat_lt_of_u32(n, 65536, hn65))
      +efn = SP.u32_from_nat_to_nat(17n, j, 65536, {==}, hj65, {==})
      +hfn30 = SP.u32_lt_trans(U32.from_nat(j), 65536, 1073741824,
                 SP.from_nat_lt_u32(17n, j, 65536, {==}, hj65, {==}), {==})
      +ea : {U32.to_nat(a) == Nat.add(U32.to_nat(sb), j) : Nat} =
        Equal.trans(Nat, U32.to_nat(a), Nat.add(U32.to_nat(sb), U32.to_nat(U32.from_nat(j))),
          Nat.add(U32.to_nat(sb), j), GL.GL.add_nat(sb, U32.from_nat(j), hsb30, hfn30),
          Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(sb), z), U32.to_nat(U32.from_nat(j)), j, efn))
      +hlo_a : {Nat.is_le(U32.to_nat(sb), U32.to_nat(a)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(U32.to_nat(sb), Nat.add(U32.to_nat(sb), j), U32.to_nat(a),
          Equal.sym(Nat, U32.to_nat(a), Nat.add(U32.to_nat(sb), j), ea),
          FT.FT.nat_le_add_l(U32.to_nat(sb), j))
      +hhi_a : {Nat.is_lt(U32.to_nat(a), U32.to_nat(U32.add(sb, n))) == True{} : Bool} =
        SP.nat_lt_eq_r(U32.to_nat(a), Nat.add(U32.to_nat(sb), U32.to_nat(n)), U32.to_nat(U32.add(sb, n)),
          Equal.sym(Nat, U32.to_nat(U32.add(sb, n)), Nat.add(U32.to_nat(sb), U32.to_nat(n)),
            GL.GL.add_nat(sb, n, hsb30, hn30)),
          SP.nat_lt_eq_l(Nat.add(U32.to_nat(sb), j), U32.to_nat(a), Nat.add(U32.to_nat(sb), U32.to_nat(n)),
            Equal.sym(Nat, U32.to_nat(a), Nat.add(U32.to_nat(sb), j), ea),
            FT.FT.nat_lt_add_l(j, U32.to_nat(n), U32.to_nat(sb), hjlt)))
      +hlt_cnt = SP.sb_at_lt_cnt(c, gg, sb, n, j, hlay, hc, hnle, hsb_lo, hsb_hi, hjlt)
      +hza = SP.zf_of_lt_cnt(d, c, gg, a, hlay, hdlt, hfit, hlt_cnt)
      +hne : {U32.is_eq(widx, a) == False{} : Bool} =
        SP.u32_is_eq_sym(a, widx,
          SP.out_range_ne_pos_b(sb, U32.add(sb, n), a, widx, U32.is_lt(widx, sb), {==}, ho, hlo_a, hhi_a))
      +m1 = EV.EV.vset(m, widx, val)
      +ev = EV.EV.vget_vset_diff(d, m, widx, a, val, hd, hdlt, hzw, hza, hne)
      +h1p = Equal.trans(Bool, U32.is_eq(EV.EV.vget(m1, a), EV.EV.vget(m0, a)),
               U32.is_eq(EV.EV.vget(m, a), EV.EV.vget(m0, a)), True{},
               Equal.cong(U32, Bool, z => U32.is_eq(z, EV.EV.vget(m0, a)), EV.EV.vget(m1, a), EV.EV.vget(m, a), ev), h1)
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), U32.to_nat(n)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(U32.to_nat(n), Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      Logic.Proof.and_intro(U32.is_eq(EV.EV.vget(m1, a), EV.EV.vget(m0, a)),
        SP.agrees_slice(rp, m0, m1, sb, 1n+j), h1p,
        SP.agrees_slice_vset_out(rp, d, m0, m, c, gg, sb, n, 1n+j, widx, val,
          hlay, hdlt, hfit, hc, hnle, hsb_lo, hsb_hi, hjr2, hzw, ho, hd, h2))

def SP.off_z1_le_cnt(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_sets(c, gg)),
    U32.to_nat(G.off_cnt(c, gg)), SP.off_z1_le_sets(c, gg, hlay), SP.off_sets_le_cnt(c, gg, hlay))

def SP.agrees_fb_slice_vset_ge_z1(rem: Nat, +d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +c: U32, +gg: U32, +g: U32, +sb: U32, +j: Nat, +widx: U32, +val: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells_from(m0, sb, rem, j)) == True{} : Bool},
    +hzw: {Arr.Arr.u32_zero_from(d, widx) == True{} : Bool},
    +hwge: {Nat.is_le(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(widx)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +ha: {SP.agrees_fb_slice(rem, m0, m, c, g, sb, j) == True{} : Bool}) ->
  {SP.agrees_fb_slice(rem, m0, EV.EV.vset(m, widx, val), c, g, sb, j) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +x = EV.EV.vget(m0, EP.EP.at(sb, j))
      +wid = U32.shrn(U32.add(U32.mul(g, c), x), 2n)
      +h1 = Logic.Proof.and_true_l(U32.is_eq(EV.EV.vget(m, wid), EV.EV.vget(m0, wid)),
              SP.agrees_fb_slice(rp, m0, m, c, g, sb, 1n+j), ha)
      +h2 = Logic.Proof.and_true_r(U32.is_eq(EV.EV.vget(m, wid), EV.EV.vget(m0, wid)),
              SP.agrees_fb_slice(rp, m0, m, c, g, sb, 1n+j), ha)
      +hx = Logic.Proof.and_true_l(U32.is_lt(x, c), SP.list_all_lt(c, SP.cells_from(m0, sb, rp, 1n+j)), hids)
      +hidst = Logic.Proof.and_true_r(U32.is_lt(x, c), SP.list_all_lt(c, SP.cells_from(m0, sb, rp, 1n+j)), hids)
      +hlt_z1 = SP.fb_wid_lt_z1(c, gg, g, x, hlay, hc, hgg, hg, hx)
      +hzwid = SP.zf_of_lt_cnt(d, c, gg, wid, hlay, hdlt, hfit,
                 NatProof.Nat.is_lt_le_trans(U32.to_nat(wid), U32.to_nat(G.off_z1(c, gg)),
                   U32.to_nat(G.off_cnt(c, gg)), hlt_z1, SP.off_z1_le_cnt(c, gg, hlay)))
      +hne = SP.ne_of_le_gt(widx, U32.to_nat(G.off_z1(c, gg)), wid, hlt_z1, hwge)
      +m1 = EV.EV.vset(m, widx, val)
      +ev = EV.EV.vget_vset_diff(d, m, widx, wid, val, hd, hdlt, hzw, hzwid, hne)
      +h1p = Equal.trans(Bool, U32.is_eq(EV.EV.vget(m1, wid), EV.EV.vget(m0, wid)),
               U32.is_eq(EV.EV.vget(m, wid), EV.EV.vget(m0, wid)), True{},
               Equal.cong(U32, Bool, z => U32.is_eq(z, EV.EV.vget(m0, wid)), EV.EV.vget(m1, wid), EV.EV.vget(m, wid), ev), h1)
      Logic.Proof.and_intro(U32.is_eq(EV.EV.vget(m1, wid), EV.EV.vget(m0, wid)),
        SP.agrees_fb_slice(rp, m0, m1, c, g, sb, 1n+j), h1p,
        SP.agrees_fb_slice_vset_ge_z1(rp, d, m0, m, c, gg, g, sb, 1n+j, widx, val,
          hlay, hdlt, hfit, hc, hgg, hg, hidst, hzw, hwge, hd, h2))

# Helper: `off_cnt <= cur[dep][r]`.
def SP.cnt_le_cur(+dep: U32, +c: U32, +gg: U32, +r: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), r))) == True{} : Bool}:
  +m1 = GL.GL.le_next(G.off_cnt(c, gg), U32.mul(G.depths(), 256), G.off_off(c, gg), GL.GL.off_cnt_nat(c, gg, hlay))
  +m2 = GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))
  +hc_lo = SP.dfst(
             {Nat.is_le(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), r))) == True{} : Bool},
             {Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), r)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool},
             SP.cur_bounds(dep, c, gg, r, hlay, hdep, hr))
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_h1(c, gg)),
    U32.to_nat(U32.add(S.cur_at(dep, c, gg), r)),
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_off(c, gg)),
      U32.to_nat(G.off_h1(c, gg)), m1, m2), hc_lo)

# Updating one bucket `kp` of `SP.sc_inv` across the scatter write pair:
#   `m3 = vset(m, cur[dep][fb0], inc(pos))` and `m4 = vset(m3, pos, x0)`.
def SP.sc_inv_step_diff_cmp(+d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +c: U32, +g: U32,
    +dep: U32, +dst: U32, +gg: U32, +sb: U32, +n: U32, +I: Nat, +T: Nat,
    +kp: Nat, +q0: Nat, +x0: U32, +fb0: U32, +pos: U32,
    cmp: Cmp, +ecmp: {cmp == Nat.cmp(kp, q0) : Cmp},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hI_le_N: {Nat.is_le(I, U32.to_nat(n)) == True{} : Bool},
    +hkp_lt_T: {Nat.is_lt(kp, T) == True{} : Bool},
    +hq0_lt_T: {Nat.is_lt(q0, T) == True{} : Bool},
    +hsum_N: {SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), T) == U32.to_nat(n) : Nat},
    +eq0: {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q0)) == fb0 : U32},
    +hne_fb: {U32.is_eq(fb0, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))) == False{} : Bool},
    +hpos_lo: {Nat.is_le(Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), q0)),
                         U32.to_nat(pos)) == True{} : Bool},
    +hpos_hi: {Nat.is_lt(U32.to_nat(pos),
                         Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), 1n+q0))) == True{} : Bool},
    +hpos_cnt: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool},
    +hfb0_256: {U32.is_lt(fb0, 256) == True{} : Bool},
    +hw_le_full: {Nat.is_le(SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)), SP.map_fb(m0, c, g, SP.cells(m0, sb, I))),
                            SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)), SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))))) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m)) ->
  {SP.cells(EV.EV.vset(EV.EV.vset(m, U32.add(S.cur_at(dep, c, gg), fb0), U32.inc(pos)), pos, x0),
     U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), kp))),
     SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)), SP.map_fb(m0, c, g, SP.cells(m0, sb, I))))
   == SP.cells(m,
     U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), kp))),
     SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)), SP.map_fb(m0, c, g, SP.cells(m0, sb, I)))) : +List<U32>}:
  match cmp:
    case EQ{}:
      +ekq : {kp == q0 : Nat} =
        NatProof.NatPrf.is_eq_true(kp, q0,
          Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), Nat.cmp(kp, q0), EQ{},
            Equal.sym(Cmp, EQ{}, Nat.cmp(kp, q0), ecmp)))
      +efbeq : {U32.is_eq(fb0, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))) == True{} : Bool} =
        Equal.trans(Bool,
          U32.is_eq(fb0, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))),
          U32.is_eq(fb0, fb0), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(fb0, z),
            EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)), fb0,
            Equal.trans(U32, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)),
              EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q0)), fb0,
              Equal.cong(Nat, U32, z => EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), z)), kp, q0, ekq), eq0)),
          Arr.Arr.u32_is_eq_refl(fb0))
      +R_full = SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +wq = SP.count_u32(rq, SP.map_fb(m0, c, g, SP.cells(m0, sb, I)))
      +sk = U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, R_full, kp)))
      Empty.absurd(
        {SP.cells(EV.EV.vset(EV.EV.vset(m, U32.add(S.cur_at(dep, c, gg), fb0), U32.inc(pos)), pos, x0), sk, wq)
         == SP.cells(m, sk, wq) : +List<U32>},
        Logic.Proof.true_ne_false(
          Equal.trans(Bool, True{}, U32.is_eq(fb0, rq), False{},
            Equal.sym(Bool, U32.is_eq(fb0, rq), True{}, efbeq), hne_fb)))
    case LT{}:
      +N = U32.to_nat(n)
      +R_full = SP.map_fb(m0, c, g, SP.cells(m0, sb, N))
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +wq = SP.count_u32(rq, SP.map_fb(m0, c, g, SP.cells(m0, sb, I)))
      +ps = SP.sc_psum(m0, dep, c, gg, R_full, kp)
      +sk = U32.add(dst, U32.from_nat(ps))
      +hn65 = SP.u32_le_lt_trans(n, c, 65536, hnle, hc)
      +hdst_lt_cnt : {Nat.is_lt(U32.to_nat(dst), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(U32.to_nat(dst), U32.to_nat(pos), U32.to_nat(G.off_cnt(c, gg)),
          NatProof.Nat.is_le_trans(U32.to_nat(dst),
            Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0)), U32.to_nat(pos),
            FT.FT.nat_le_add_l(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0)), hpos_lo), hpos_cnt)
      +hdst30 : {U32.is_lt(dst, 1073741824) == True{} : Bool} =
        SP.u32_lt_trans(dst, G.off_cnt(c, gg), 1073741824,
          SP.u32_lt_of_nat(dst, G.off_cnt(c, gg), hdst_lt_cnt), GL.GL.off_cnt_lt(c, gg, hlay))
      +hn30 = SP.u32_lt_trans(n, 65536, 1073741824, hn65, {==})
      +hps_le_N : {Nat.is_le(ps, N) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(ps, SP.sc_psum(m0, dep, c, gg, R_full, T), N, hsum_N,
          SP.sc_psum_mono(m0, dep, c, gg, R_full, kp, T, NatProof.Nat.is_le_of_lt(kp, T, hkp_lt_T)))
      +hps65 : {Nat.is_lt(ps, U32.to_nat(65536)) == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(ps, N, U32.to_nat(65536), hps_le_N, SP.nat_lt_of_u32(n, 65536, hn65))
      +efn_ps = SP.u32_from_nat_to_nat(17n, ps, 65536, {==}, hps65, {==})
      +hfn_ps30 = SP.u32_lt_trans(U32.from_nat(ps), 65536, 1073741824,
                    SP.from_nat_lt_u32(17n, ps, 65536, {==}, hps65, {==}), {==})
      +esk_nat : {U32.to_nat(sk) == Nat.add(U32.to_nat(dst), ps) : Nat} =
        Equal.trans(Nat, U32.to_nat(sk), Nat.add(U32.to_nat(dst), U32.to_nat(U32.from_nat(ps))),
          Nat.add(U32.to_nat(dst), ps), GL.GL.add_nat(dst, U32.from_nat(ps), hdst30, hfn_ps30),
          Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dst), z), U32.to_nat(U32.from_nat(ps)), ps, efn_ps))
      +hkp_lt_q0 : {Nat.is_lt(kp, q0) == True{} : Bool} =
        Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Nat.cmp(kp, q0), LT{},
          Equal.sym(Cmp, LT{}, Nat.cmp(kp, q0), ecmp))
      +hps1_le_q0 = SP.sc_psum_mono(m0, dep, c, gg, R_full, 1n+kp, q0, SP.nat_succ_le_of_lt(kp, q0, hkp_lt_q0))
      +hsk_wq_le_pos : {Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(sk), wq),
          Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0)), U32.to_nat(pos),
          NatProof.Nat.is_le_eq_l(Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0)),
            Nat.add(U32.to_nat(dst), Nat.add(ps, wq)), Nat.add(U32.to_nat(sk), wq),
            Equal.sym(Nat, Nat.add(U32.to_nat(sk), wq), Nat.add(U32.to_nat(dst), Nat.add(ps, wq)),
              Equal.trans(Nat, Nat.add(U32.to_nat(sk), wq), Nat.add(Nat.add(U32.to_nat(dst), ps), wq),
                Nat.add(U32.to_nat(dst), Nat.add(ps, wq)),
                Equal.cong(Nat, Nat, z => Nat.add(z, wq), U32.to_nat(sk), Nat.add(U32.to_nat(dst), ps), esk_nat),
                NatProof.NatPrf.add_assoc(U32.to_nat(dst), ps, wq))),
            NatProof.Nat.is_le_add_l(Nat.add(ps, wq), SP.sc_psum(m0, dep, c, gg, R_full, q0), U32.to_nat(dst),
              NatProof.Nat.is_le_trans(Nat.add(ps, wq), SP.sc_psum(m0, dep, c, gg, R_full, 1n+kp),
                SP.sc_psum(m0, dep, c, gg, R_full, q0),
                NatProof.Nat.is_le_add_l(wq, SP.count_u32(rq, R_full), ps, hw_le_full), hps1_le_q0))),
          hpos_lo)
      +hsk_wq_le_cnt : {Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(sk), wq), U32.to_nat(G.off_cnt(c, gg)),
          NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos), U32.to_nat(G.off_cnt(c, gg)),
            hsk_wq_le_pos, hpos_cnt))
      +hsk30 : {U32.is_lt(sk, 1073741824) == True{} : Bool} =
        SP.u32_le_lt_trans(sk, G.off_cnt(c, gg), 1073741824,
          SP.u32_le_of_nat(sk, G.off_cnt(c, gg),
            NatProof.Nat.is_le_trans(U32.to_nat(sk), Nat.add(U32.to_nat(sk), wq), U32.to_nat(G.off_cnt(c, gg)),
              FT.FT.nat_le_add_l(U32.to_nat(sk), wq), hsk_wq_le_cnt)), GL.GL.off_cnt_lt(c, gg, hlay))
      +hwq_le_N : {Nat.is_le(wq, N) == True{} : Bool} =
        NatProof.Nat.is_le_trans(wq, I, N,
          NatProof.Nat.is_le_eq_r(wq, List.length(&2, U32, SP.map_fb(m0, c, g, SP.cells(m0, sb, I))), I,
            Equal.trans(Nat, List.length(&2, U32, SP.map_fb(m0, c, g, SP.cells(m0, sb, I))),
              List.length(&2, U32, SP.cells(m0, sb, I)), I,
              SP.len_map_fb(m0, c, g, SP.cells(m0, sb, I)), SP.len_cells_from(I, m0, sb, 0n)),
            SP.count_le_len(rq, SP.map_fb(m0, c, g, SP.cells(m0, sb, I)))), hI_le_N)
      +m3 = EV.EV.vset(m, U32.add(S.cur_at(dep, c, gg), fb0), U32.inc(pos))
      +hd3 = EV.EV.tdepth_vset(d, m, U32.add(S.cur_at(dep, c, gg), fb0), U32.inc(pos), hd)
      +hcur_ge = NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(sk), wq), U32.to_nat(G.off_cnt(c, gg)),
                   U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)), hsk_wq_le_cnt,
                   SP.cnt_le_cur(dep, c, gg, fb0, hlay, hdep, hfb0_256))
      +hout_pos : {Bool.or(Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(sk), 0n)),
                           Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos))) == True{} : Bool} =
        Equal.trans(Bool,
          Bool.or(Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(sk), 0n)),
                  Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos))),
          Bool.or(Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(sk), 0n)), True{}), True{},
          Equal.cong(Bool, Bool, z => Bool.or(Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(sk), 0n)), z),
            Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos)), True{}, hsk_wq_le_pos),
          SP.or_true_r(Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(sk), 0n))))
      +hout_cur : {Bool.or(Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)), Nat.add(U32.to_nat(sk), 0n)),
                           Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)))) == True{} : Bool} =
        Equal.trans(Bool,
          Bool.or(Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)), Nat.add(U32.to_nat(sk), 0n)),
                  Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)))),
          Bool.or(Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)), Nat.add(U32.to_nat(sk), 0n)), True{}), True{},
          Equal.cong(Bool, Bool,
            z => Bool.or(Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)), Nat.add(U32.to_nat(sk), 0n)), z),
            Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0))), True{}, hcur_ge),
          SP.or_true_r(Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)), Nat.add(U32.to_nat(sk), 0n))))
      Equal.trans(+List<U32>,
        SP.cells(EV.EV.vset(m3, pos, x0), sk, wq), SP.cells(m3, sk, wq), SP.cells(m, sk, wq),
        SP.cells_vset_out(wq, d, m3, c, gg, sk, 0n, pos, x0, n, hlay, hdlt, hfit, hsk30, hn65, hwq_le_N, hsk_wq_le_cnt,
          SP.zf_of_lt_cnt(d, c, gg, pos, hlay, hdlt, hfit, hpos_cnt), hout_pos, hd3),
        SP.cells_vset_out(wq, d, m, c, gg, sk, 0n, U32.add(S.cur_at(dep, c, gg), fb0), U32.inc(pos), n,
          hlay, hdlt, hfit, hsk30, hn65, hwq_le_N, hsk_wq_le_cnt,
          SP.cur_zf(d, dep, c, gg, fb0, hlay, hdlt, hfit, hdep, hfb0_256), hout_cur, hd))
    case GT{}:
      +N = U32.to_nat(n)
      +R_full = SP.map_fb(m0, c, g, SP.cells(m0, sb, N))
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +wq = SP.count_u32(rq, SP.map_fb(m0, c, g, SP.cells(m0, sb, I)))
      +ps = SP.sc_psum(m0, dep, c, gg, R_full, kp)
      +sk = U32.add(dst, U32.from_nat(ps))
      +hn65 = SP.u32_le_lt_trans(n, c, 65536, hnle, hc)
      +hdst_lt_cnt : {Nat.is_lt(U32.to_nat(dst), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(U32.to_nat(dst), U32.to_nat(pos), U32.to_nat(G.off_cnt(c, gg)),
          NatProof.Nat.is_le_trans(U32.to_nat(dst),
            Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0)), U32.to_nat(pos),
            FT.FT.nat_le_add_l(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0)), hpos_lo), hpos_cnt)
      +hdst30 : {U32.is_lt(dst, 1073741824) == True{} : Bool} =
        SP.u32_lt_trans(dst, G.off_cnt(c, gg), 1073741824,
          SP.u32_lt_of_nat(dst, G.off_cnt(c, gg), hdst_lt_cnt), GL.GL.off_cnt_lt(c, gg, hlay))
      +hn30 = SP.u32_lt_trans(n, 65536, 1073741824, hn65, {==})
      +hps_le_N : {Nat.is_le(ps, N) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(ps, SP.sc_psum(m0, dep, c, gg, R_full, T), N, hsum_N,
          SP.sc_psum_mono(m0, dep, c, gg, R_full, kp, T, NatProof.Nat.is_le_of_lt(kp, T, hkp_lt_T)))
      +hps65 : {Nat.is_lt(ps, U32.to_nat(65536)) == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(ps, N, U32.to_nat(65536), hps_le_N, SP.nat_lt_of_u32(n, 65536, hn65))
      +efn_ps = SP.u32_from_nat_to_nat(17n, ps, 65536, {==}, hps65, {==})
      +hfn_ps30 = SP.u32_lt_trans(U32.from_nat(ps), 65536, 1073741824,
                    SP.from_nat_lt_u32(17n, ps, 65536, {==}, hps65, {==}), {==})
      +esk_nat : {U32.to_nat(sk) == Nat.add(U32.to_nat(dst), ps) : Nat} =
        Equal.trans(Nat, U32.to_nat(sk), Nat.add(U32.to_nat(dst), U32.to_nat(U32.from_nat(ps))),
          Nat.add(U32.to_nat(dst), ps), GL.GL.add_nat(dst, U32.from_nat(ps), hdst30, hfn_ps30),
          Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dst), z), U32.to_nat(U32.from_nat(ps)), ps, efn_ps))
      +hq0_lt_kp : {Nat.is_lt(q0, kp) == True{} : Bool} =
        SP.nat_lt_of_cmp_gt(kp, q0, Equal.sym(Cmp, GT{}, Nat.cmp(kp, q0), ecmp))
      +hq01_le_kp = SP.sc_psum_mono(m0, dep, c, gg, R_full, 1n+q0, kp, SP.nat_succ_le_of_lt(q0, kp, hq0_lt_kp))
      +hpos_lt_sk : {Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(sk), 0n)) == True{} : Bool} =
        SP.nat_lt_eq_r(U32.to_nat(pos), U32.to_nat(sk), Nat.add(U32.to_nat(sk), 0n),
          Equal.sym(Nat, Nat.add(U32.to_nat(sk), 0n), U32.to_nat(sk), NatProof.NatPrf.add_zero(U32.to_nat(sk))),
          SP.nat_lt_eq_r(U32.to_nat(pos), Nat.add(U32.to_nat(dst), ps), U32.to_nat(sk),
            Equal.sym(Nat, U32.to_nat(sk), Nat.add(U32.to_nat(dst), ps), esk_nat),
            NatProof.Nat.is_lt_le_trans(U32.to_nat(pos),
              Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, 1n+q0)),
              Nat.add(U32.to_nat(dst), ps), hpos_hi,
              NatProof.Nat.is_le_add_l(
                SP.sc_psum(m0, dep, c, gg, R_full, 1n+q0), ps, U32.to_nat(dst), hq01_le_kp))))
      +hps1_le_N : {Nat.is_le(SP.sc_psum(m0, dep, c, gg, R_full, 1n+kp), N) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(SP.sc_psum(m0, dep, c, gg, R_full, 1n+kp),
          SP.sc_psum(m0, dep, c, gg, R_full, T), N, hsum_N,
          SP.sc_psum_mono(m0, dep, c, gg, R_full, 1n+kp, T, SP.nat_succ_le_of_lt(kp, T, hkp_lt_T)))
      +hsk_wq_le_dn : {Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(U32.add(dst, n))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(U32.to_nat(sk), wq),
          Nat.add(U32.to_nat(dst), N), U32.to_nat(U32.add(dst, n)),
          Equal.sym(Nat, U32.to_nat(U32.add(dst, n)), Nat.add(U32.to_nat(dst), N), GL.GL.add_nat(dst, n, hdst30, hn30)),
          NatProof.Nat.is_le_eq_l(Nat.add(U32.to_nat(dst), N),
            Nat.add(U32.to_nat(dst), Nat.add(ps, wq)), Nat.add(U32.to_nat(sk), wq),
            Equal.sym(Nat, Nat.add(U32.to_nat(sk), wq), Nat.add(U32.to_nat(dst), Nat.add(ps, wq)),
              Equal.trans(Nat, Nat.add(U32.to_nat(sk), wq), Nat.add(Nat.add(U32.to_nat(dst), ps), wq),
                Nat.add(U32.to_nat(dst), Nat.add(ps, wq)),
                Equal.cong(Nat, Nat, z => Nat.add(z, wq), U32.to_nat(sk), Nat.add(U32.to_nat(dst), ps), esk_nat),
                NatProof.NatPrf.add_assoc(U32.to_nat(dst), ps, wq))),
            NatProof.Nat.is_le_add_l(Nat.add(ps, wq), N, U32.to_nat(dst),
              NatProof.Nat.is_le_trans(Nat.add(ps, wq), SP.sc_psum(m0, dep, c, gg, R_full, 1n+kp), N,
                NatProof.Nat.is_le_add_l(wq, SP.count_u32(rq, R_full), ps, hw_le_full), hps1_le_N))))
      +hsk_wq_le_cnt = NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(sk), wq), U32.to_nat(U32.add(dst, n)),
                         U32.to_nat(G.off_cnt(c, gg)), hsk_wq_le_dn,
                         SP.nat_le_of_u32(U32.add(dst, n), G.off_cnt(c, gg), hdst_hi))
      +hsk30 : {U32.is_lt(sk, 1073741824) == True{} : Bool} =
        SP.u32_le_lt_trans(sk, G.off_cnt(c, gg), 1073741824,
          SP.u32_le_of_nat(sk, G.off_cnt(c, gg),
            NatProof.Nat.is_le_trans(U32.to_nat(sk), Nat.add(U32.to_nat(sk), wq), U32.to_nat(G.off_cnt(c, gg)),
              FT.FT.nat_le_add_l(U32.to_nat(sk), wq), hsk_wq_le_cnt)), GL.GL.off_cnt_lt(c, gg, hlay))
      +hwq_le_N : {Nat.is_le(wq, N) == True{} : Bool} =
        NatProof.Nat.is_le_trans(wq, I, N,
          NatProof.Nat.is_le_eq_r(wq, List.length(&2, U32, SP.map_fb(m0, c, g, SP.cells(m0, sb, I))), I,
            Equal.trans(Nat, List.length(&2, U32, SP.map_fb(m0, c, g, SP.cells(m0, sb, I))),
              List.length(&2, U32, SP.cells(m0, sb, I)), I,
              SP.len_map_fb(m0, c, g, SP.cells(m0, sb, I)), SP.len_cells_from(I, m0, sb, 0n)),
            SP.count_le_len(rq, SP.map_fb(m0, c, g, SP.cells(m0, sb, I)))), hI_le_N)
      +m3 = EV.EV.vset(m, U32.add(S.cur_at(dep, c, gg), fb0), U32.inc(pos))
      +hd3 = EV.EV.tdepth_vset(d, m, U32.add(S.cur_at(dep, c, gg), fb0), U32.inc(pos), hd)
      +hcur_ge = NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(sk), wq), U32.to_nat(G.off_cnt(c, gg)),
                   U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)), hsk_wq_le_cnt,
                   SP.cnt_le_cur(dep, c, gg, fb0, hlay, hdep, hfb0_256))
      +hout_pos : {Bool.or(Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(sk), 0n)),
                           Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos))) == True{} : Bool} =
        Equal.cong(Bool, Bool, z => Bool.or(z, Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos))),
          Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(sk), 0n)), True{}, hpos_lt_sk)
      +hout_cur : {Bool.or(Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)), Nat.add(U32.to_nat(sk), 0n)),
                           Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)))) == True{} : Bool} =
        Equal.trans(Bool,
          Bool.or(Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)), Nat.add(U32.to_nat(sk), 0n)),
                  Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)))),
          Bool.or(Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)), Nat.add(U32.to_nat(sk), 0n)), True{}), True{},
          Equal.cong(Bool, Bool,
            z => Bool.or(Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)), Nat.add(U32.to_nat(sk), 0n)), z),
            Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0))), True{}, hcur_ge),
          SP.or_true_r(Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), fb0)), Nat.add(U32.to_nat(sk), 0n))))
      Equal.trans(+List<U32>,
        SP.cells(EV.EV.vset(m3, pos, x0), sk, wq), SP.cells(m3, sk, wq), SP.cells(m, sk, wq),
        SP.cells_vset_out(wq, d, m3, c, gg, sk, 0n, pos, x0, n, hlay, hdlt, hfit, hsk30, hn65, hwq_le_N, hsk_wq_le_cnt,
          SP.zf_of_lt_cnt(d, c, gg, pos, hlay, hdlt, hfit, hpos_cnt), hout_pos, hd3),
        SP.cells_vset_out(wq, d, m, c, gg, sk, 0n, U32.add(S.cur_at(dep, c, gg), fb0), U32.inc(pos), n,
          hlay, hdlt, hfit, hsk30, hn65, hwq_le_N, hsk_wq_le_cnt,
          SP.cur_zf(d, dep, c, gg, fb0, hlay, hdlt, hfit, hdep, hfb0_256), hout_cur, hd))

def SP.sc_inv_step_cell(+d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +c: U32, +g: U32,
    +dep: U32, +dst: U32, +gg: U32, +sb: U32, +n: U32, +I: Nat, +rp: Nat, +T: Nat,
    +kp: Nat, +q0: Nat, +x0: U32, +fb0: U32, +pos: U32,
    eq: Bool, +eeq: {eq == U32.is_eq(fb0, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))) : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hIrem: {Nat.add(I, 1n+rp) == U32.to_nat(n) : Nat},
    +hkp_lt_T: {Nat.is_lt(kp, T) == True{} : Bool},
    +hq0_lt_T: {Nat.is_lt(q0, T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, T) == True{} : Bool},
    +hsum_N: {SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), T) == U32.to_nat(n) : Nat},
    +ex0: {x0 == EV.EV.vget(m0, EP.EP.at(sb, I)) : U32},
    +efb0: {fb0 == SP.fb_at(m0, c, g, x0) : U32},
    +eq0: {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q0)) == fb0 : U32},
    +epos_eq: {pos == EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), fb0)) : U32},
    +hpos_lo: {Nat.is_le(Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), q0)),
                         U32.to_nat(pos)) == True{} : Bool},
    +hpos_hi: {Nat.is_lt(U32.to_nat(pos),
                         Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), 1n+q0))) == True{} : Bool},
    +hpos_cnt: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hcur: {Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg),
                      EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))))),
              Nat.add(SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)),
                        SP.map_fb(m0, c, g, SP.cells(m0, sb, I))),
                      Nat.add(U32.to_nat(dst),
                        SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), kp)))) == True{} : Bool},
    +hbuc: {SP.list_eq_u32(
              SP.cells(m, U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), kp))),
                SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)),
                  SP.map_fb(m0, c, g, SP.cells(m0, sb, I)))),
              SP.filter_fb(m0, c, g, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)),
                SP.cells(m0, sb, I))) == True{} : Bool}) ->
  {Bool.and(
     Nat.is_eq(U32.to_nat(EV.EV.vget(
       EV.EV.vset(EV.EV.vset(m, U32.add(S.cur_at(dep, c, gg), fb0), U32.inc(pos)), pos, x0),
       U32.add(S.cur_at(dep, c, gg), EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))))),
       Nat.add(SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)),
                 SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I))),
               Nat.add(U32.to_nat(dst),
                 SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), kp)))),
     SP.list_eq_u32(
       SP.cells(EV.EV.vset(EV.EV.vset(m, U32.add(S.cur_at(dep, c, gg), fb0), U32.inc(pos)), pos, x0),
         U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), kp))),
         SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)),
           SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I)))),
       SP.filter_fb(m0, c, g, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp)),
         SP.cells(m0, sb, 1n+I)))) == True{} : Bool}:
  match eq:
    case True{}:
      +N = U32.to_nat(n)
      +ub = S.cur_at(dep, c, gg)
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +S1 = SP.cells(m0, sb, I)
      +S2 = SP.cells(m0, sb, 1n+I)
      +R1 = SP.map_fb(m0, c, g, S1)
      +R2 = SP.map_fb(m0, c, g, S2)
      +R_full = SP.map_fb(m0, c, g, SP.cells(m0, sb, N))
      +wq = SP.count_u32(rq, R1)
      +wq2 = SP.count_u32(rq, R2)
      +ps = SP.sc_psum(m0, dep, c, gg, R_full, kp)
      +bn = Nat.add(U32.to_nat(dst), ps)
      +sk = U32.add(dst, U32.from_nat(ps))
      +m3 = EV.EV.vset(m, U32.add(ub, fb0), U32.inc(pos))
      +m4 = EV.EV.vset(m3, pos, x0)
      +hd3 = EV.EV.tdepth_vset(d, m, U32.add(ub, fb0), U32.inc(pos), hd)
      +efbeq : {fb0 == rq : U32} =
        Arr.Arr.u32_is_eq_true(fb0, rq, Equal.sym(Bool, True{}, U32.is_eq(fb0, rq), eeq))
      +hrq256 : {U32.is_lt(rq, 256) == True{} : Bool} =
        SP.u32_lt_trans(rq, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, kp, hlt255, hkp_lt_T), {==})
      +hfb0_256 : {U32.is_lt(fb0, 256) == True{} : Bool} =
        Equal.trans(Bool, U32.is_lt(fb0, 256), U32.is_lt(rq, 256), True{},
          Equal.cong(U32, Bool, z => U32.is_lt(z, 256), fb0, rq, efbeq), hrq256)
      +eS2 : {S2 == SP.snoc_u32(S1, x0) : +List<U32>} =
        Equal.trans(+List<U32>, S2, SP.snoc_u32(S1, EV.EV.vget(m0, EP.EP.at(sb, I))), SP.snoc_u32(S1, x0),
          SP.cells_snoc(m0, sb, I),
          Equal.cong(U32, +List<U32>, z => SP.snoc_u32(S1, z), EV.EV.vget(m0, EP.EP.at(sb, I)), x0,
            Equal.sym(U32, x0, EV.EV.vget(m0, EP.EP.at(sb, I)), ex0)))
      +eR2 : {R2 == SP.snoc_u32(R1, fb0) : +List<U32>} =
        Equal.trans(+List<U32>, R2, SP.map_fb(m0, c, g, SP.snoc_u32(S1, x0)), SP.snoc_u32(R1, fb0),
          Equal.cong(+List<U32>, +List<U32>, z => SP.map_fb(m0, c, g, z), S2, SP.snoc_u32(S1, x0), eS2),
          Equal.trans(+List<U32>, SP.map_fb(m0, c, g, SP.snoc_u32(S1, x0)),
            SP.snoc_u32(R1, SP.fb_at(m0, c, g, x0)), SP.snoc_u32(R1, fb0),
            SP.map_fb_snoc(m0, c, g, S1, x0),
            Equal.cong(U32, +List<U32>, z => SP.snoc_u32(R1, z), SP.fb_at(m0, c, g, x0), fb0,
              Equal.sym(U32, fb0, SP.fb_at(m0, c, g, x0), efb0))))
      +ewq2 : {wq2 == 1n+wq : Nat} =
        Equal.trans(Nat, wq2, SP.count_u32(rq, SP.snoc_u32(R1, fb0)), 1n+wq,
          Equal.cong(+List<U32>, Nat, z => SP.count_u32(rq, z), R2, SP.snoc_u32(R1, fb0), eR2),
          Equal.trans(Nat, SP.count_u32(rq, SP.snoc_u32(R1, fb0)),
            SP.inc_if(U32.is_eq(fb0, rq), wq), 1n+wq,
            SP.count_snoc(rq, R1, fb0),
            Equal.cong(Bool, Nat, z => SP.inc_if(z, wq), U32.is_eq(fb0, rq), True{},
              Equal.sym(Bool, True{}, U32.is_eq(fb0, rq), eeq))))
      +hcur_ge = SP.cnt_le_cur(dep, c, gg, rq, hlay, hdep, hrq256)
      +hpos_ne_cur : {U32.is_eq(pos, U32.add(ub, rq)) == False{} : Bool} =
        GL.GL.ne_idx(pos, U32.add(ub, rq),
          NatProof.Nat.is_lt_le_trans(U32.to_nat(pos), U32.to_nat(G.off_cnt(c, gg)),
            U32.to_nat(U32.add(ub, rq)), hpos_cnt, hcur_ge))
      +ev4_cur : {EV.EV.vget(m4, U32.add(ub, rq)) == U32.inc(pos) : U32} =
        Equal.trans(U32, EV.EV.vget(m4, U32.add(ub, rq)), EV.EV.vget(m3, U32.add(ub, rq)), U32.inc(pos),
          EV.EV.vget_vset_diff(d, m3, pos, U32.add(ub, rq), x0, hd3, hdlt,
            SP.zf_of_lt_cnt(d, c, gg, pos, hlay, hdlt, hfit, hpos_cnt),
            SP.cur_zf(d, dep, c, gg, rq, hlay, hdlt, hfit, hdep, hrq256), hpos_ne_cur),
          Equal.trans(U32, EV.EV.vget(m3, U32.add(ub, rq)), EV.EV.vget(m3, U32.add(ub, fb0)), U32.inc(pos),
            Equal.cong(U32, U32, z => EV.EV.vget(m3, U32.add(ub, z)), rq, fb0, Equal.sym(U32, fb0, rq, efbeq)),
            EV.EV.vget_vset_same(d, m, U32.add(ub, fb0), U32.inc(pos), hd)))
      +hpos30 : {U32.is_lt(pos, 1073741824) == True{} : Bool} =
        SP.u32_lt_trans(pos, G.off_cnt(c, gg), 1073741824,
          SP.u32_lt_of_nat(pos, G.off_cnt(c, gg), hpos_cnt), GL.GL.off_cnt_lt(c, gg, hlay))
      +epos_nat : {U32.to_nat(pos) == Nat.add(wq, bn) : Nat} =
        Equal.trans(Nat, U32.to_nat(pos), U32.to_nat(EV.EV.vget(m, U32.add(ub, rq))), Nat.add(wq, bn),
          Equal.cong(U32, Nat, z => U32.to_nat(z), pos, EV.EV.vget(m, U32.add(ub, rq)),
            Equal.trans(U32, pos, EV.EV.vget(m, U32.add(ub, fb0)), EV.EV.vget(m, U32.add(ub, rq)),
              epos_eq, Equal.cong(U32, U32, z => EV.EV.vget(m, U32.add(ub, z)), fb0, rq, efbeq))),
          NatProof.NatPrf.is_eq_true(U32.to_nat(EV.EV.vget(m, U32.add(ub, rq))), Nat.add(wq, bn), hcur))
      +ecur4 : {U32.to_nat(EV.EV.vget(m4, U32.add(ub, rq))) == Nat.add(wq2, bn) : Nat} =
        Equal.trans(Nat, U32.to_nat(EV.EV.vget(m4, U32.add(ub, rq))), 1n+Nat.add(wq, bn), Nat.add(wq2, bn),
          Equal.trans(Nat, U32.to_nat(EV.EV.vget(m4, U32.add(ub, rq))), U32.to_nat(U32.inc(pos)), 1n+Nat.add(wq, bn),
            Equal.cong(U32, Nat, z => U32.to_nat(z), EV.EV.vget(m4, U32.add(ub, rq)), U32.inc(pos), ev4_cur),
            Equal.trans(Nat, U32.to_nat(U32.inc(pos)), 1n+U32.to_nat(pos), 1n+Nat.add(wq, bn),
              SP.u32_inc_nat_of_lt30(pos, hpos30),
              Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(pos), Nat.add(wq, bn), epos_nat))),
          Equal.cong(Nat, Nat, z => Nat.add(z, bn), 1n+wq, wq2, Equal.sym(Nat, wq2, 1n+wq, ewq2)))
      +g1 : {Nat.is_eq(U32.to_nat(EV.EV.vget(m4, U32.add(ub, rq))), Nat.add(wq2, bn)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(U32.to_nat(EV.EV.vget(m4, U32.add(ub, rq))), Nat.add(wq2, bn)),
          Nat.is_eq(Nat.add(wq2, bn), Nat.add(wq2, bn)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, Nat.add(wq2, bn)),
            U32.to_nat(EV.EV.vget(m4, U32.add(ub, rq))), Nat.add(wq2, bn), ecur4),
          NatProof.NatPrf.is_eq_refl(Nat.add(wq2, bn)))
      # Bucket contents: `cells(m4, sk, wq2) == snoc(cells(m, sk, wq), x0) == filter_fb(..., S2)`.
      +hn65 = SP.u32_le_lt_trans(n, c, 65536, hnle, hc)
      +hdst_lt_cnt : {Nat.is_lt(U32.to_nat(dst), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(U32.to_nat(dst), U32.to_nat(pos), U32.to_nat(G.off_cnt(c, gg)),
          NatProof.Nat.is_le_trans(U32.to_nat(dst),
            Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0)), U32.to_nat(pos),
            FT.FT.nat_le_add_l(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0)), hpos_lo), hpos_cnt)
      +hdst30 : {U32.is_lt(dst, 1073741824) == True{} : Bool} =
        SP.u32_lt_trans(dst, G.off_cnt(c, gg), 1073741824,
          SP.u32_lt_of_nat(dst, G.off_cnt(c, gg), hdst_lt_cnt), GL.GL.off_cnt_lt(c, gg, hlay))
      +hps_le_N : {Nat.is_le(ps, N) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(ps, SP.sc_psum(m0, dep, c, gg, R_full, T), N, hsum_N,
          SP.sc_psum_mono(m0, dep, c, gg, R_full, kp, T, NatProof.Nat.is_le_of_lt(kp, T, hkp_lt_T)))
      +hps65 = NatProof.Nat.is_le_lt_trans(ps, N, U32.to_nat(65536), hps_le_N, SP.nat_lt_of_u32(n, 65536, hn65))
      +efn_ps = SP.u32_from_nat_to_nat(17n, ps, 65536, {==}, hps65, {==})
      +hfn_ps30 = SP.u32_lt_trans(U32.from_nat(ps), 65536, 1073741824,
                    SP.from_nat_lt_u32(17n, ps, 65536, {==}, hps65, {==}), {==})
      +esk_nat : {U32.to_nat(sk) == bn : Nat} =
        Equal.trans(Nat, U32.to_nat(sk), Nat.add(U32.to_nat(dst), U32.to_nat(U32.from_nat(ps))), bn,
          GL.GL.add_nat(dst, U32.from_nat(ps), hdst30, hfn_ps30),
          Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dst), z), U32.to_nat(U32.from_nat(ps)), ps, efn_ps))
      +esk_wq : {Nat.add(U32.to_nat(sk), wq) == U32.to_nat(pos) : Nat} =
        Equal.trans(Nat, Nat.add(U32.to_nat(sk), wq), Nat.add(bn, wq), U32.to_nat(pos),
          Equal.cong(Nat, Nat, z => Nat.add(z, wq), U32.to_nat(sk), bn, esk_nat),
          Equal.trans(Nat, Nat.add(bn, wq), Nat.add(wq, bn), U32.to_nat(pos),
            NatProof.NatPrf.add_comm(bn, wq), Equal.sym(Nat, U32.to_nat(pos), Nat.add(wq, bn), epos_nat)))
      +hsk_wq_cnt : {Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(sk), wq), U32.to_nat(G.off_cnt(c, gg)),
          SP.nat_lt_eq_l(U32.to_nat(pos), Nat.add(U32.to_nat(sk), wq), U32.to_nat(G.off_cnt(c, gg)),
            Equal.sym(Nat, Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos), esk_wq), hpos_cnt))
      +hsk30 : {U32.is_lt(sk, 1073741824) == True{} : Bool} =
        SP.u32_le_lt_trans(sk, G.off_cnt(c, gg), 1073741824,
          SP.u32_le_of_nat(sk, G.off_cnt(c, gg),
            NatProof.Nat.is_le_trans(U32.to_nat(sk), Nat.add(U32.to_nat(sk), wq), U32.to_nat(G.off_cnt(c, gg)),
              FT.FT.nat_le_add_l(U32.to_nat(sk), wq), hsk_wq_cnt)), GL.GL.off_cnt_lt(c, gg, hlay))
      +hI_le_N : {Nat.is_le(I, N) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(I, Nat.add(I, 1n+rp), N, hIrem, FT.FT.nat_le_add_l(I, 1n+rp))
      +hwq_le_N : {Nat.is_le(wq, N) == True{} : Bool} =
        NatProof.Nat.is_le_trans(wq, I, N,
          NatProof.Nat.is_le_eq_r(wq, List.length(&2, U32, R1), I,
            Equal.trans(Nat, List.length(&2, U32, R1), List.length(&2, U32, S1), I,
              SP.len_map_fb(m0, c, g, S1), SP.len_cells_from(I, m0, sb, 0n)),
            SP.count_le_len(rq, R1)), hI_le_N)
      +hwq65 : {Nat.is_lt(wq, U32.to_nat(65536)) == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(wq, N, U32.to_nat(65536), hwq_le_N, SP.nat_lt_of_u32(n, 65536, hn65))
      +hcur_fb0_ge = SP.cnt_le_cur(dep, c, gg, fb0, hlay, hdep, hfb0_256)
      +hsk_wq_le_pos : {Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(U32.to_nat(pos), U32.to_nat(pos), Nat.add(U32.to_nat(sk), wq),
          Equal.sym(Nat, Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos), esk_wq), NatProof.Nat.is_le_refl(U32.to_nat(pos)))
      +hout_pos : {Bool.or(Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(sk), 0n)),
                           Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos))) == True{} : Bool} =
        Equal.trans(Bool,
          Bool.or(Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(sk), 0n)),
                  Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos))),
          Bool.or(Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(sk), 0n)), True{}), True{},
          Equal.cong(Bool, Bool, z => Bool.or(Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(sk), 0n)), z),
            Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos)), True{}, hsk_wq_le_pos),
          SP.or_true_r(Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(sk), 0n))))
      +hout_cur : {Bool.or(Nat.is_lt(U32.to_nat(U32.add(ub, fb0)), Nat.add(U32.to_nat(sk), 0n)),
                           Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(U32.add(ub, fb0)))) == True{} : Bool} =
        Equal.trans(Bool,
          Bool.or(Nat.is_lt(U32.to_nat(U32.add(ub, fb0)), Nat.add(U32.to_nat(sk), 0n)),
                  Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(U32.add(ub, fb0)))),
          Bool.or(Nat.is_lt(U32.to_nat(U32.add(ub, fb0)), Nat.add(U32.to_nat(sk), 0n)), True{}), True{},
          Equal.cong(Bool, Bool, z => Bool.or(Nat.is_lt(U32.to_nat(U32.add(ub, fb0)), Nat.add(U32.to_nat(sk), 0n)), z),
            Nat.is_le(Nat.add(U32.to_nat(sk), wq), U32.to_nat(U32.add(ub, fb0))), True{},
            NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(sk), wq), U32.to_nat(G.off_cnt(c, gg)),
              U32.to_nat(U32.add(ub, fb0)), hsk_wq_cnt, hcur_fb0_ge)),
          SP.or_true_r(Nat.is_lt(U32.to_nat(U32.add(ub, fb0)), Nat.add(U32.to_nat(sk), 0n))))
      +ecells_pref : {SP.cells(m4, sk, wq) == SP.filter_fb(m0, c, g, rq, S1) : +List<U32>} =
        Equal.trans(+List<U32>, SP.cells(m4, sk, wq), SP.cells(m, sk, wq), SP.filter_fb(m0, c, g, rq, S1),
          Equal.trans(+List<U32>, SP.cells(m4, sk, wq), SP.cells(m3, sk, wq), SP.cells(m, sk, wq),
            SP.cells_vset_out(wq, d, m3, c, gg, sk, 0n, pos, x0, n, hlay, hdlt, hfit, hsk30, hn65, hwq_le_N, hsk_wq_cnt,
              SP.zf_of_lt_cnt(d, c, gg, pos, hlay, hdlt, hfit, hpos_cnt), hout_pos, hd3),
            SP.cells_vset_out(wq, d, m, c, gg, sk, 0n, U32.add(ub, fb0), U32.inc(pos), n,
              hlay, hdlt, hfit, hsk30, hn65, hwq_le_N, hsk_wq_cnt,
              SP.cur_zf(d, dep, c, gg, fb0, hlay, hdlt, hfit, hdep, hfb0_256), hout_cur, hd)),
          SP.list_eq_u32_true(SP.cells(m, sk, wq), SP.filter_fb(m0, c, g, rq, S1), hbuc))
      +eat_pos : {EP.EP.at(sk, wq) == pos : U32} =
        SP.u32_eq_of_to_nat_eq(EP.EP.at(sk, wq), pos,
          Equal.trans(Nat, U32.to_nat(EP.EP.at(sk, wq)), Nat.add(U32.to_nat(sk), wq), U32.to_nat(pos),
            Equal.trans(Nat, U32.to_nat(EP.EP.at(sk, wq)),
              Nat.add(U32.to_nat(sk), U32.to_nat(U32.from_nat(wq))), Nat.add(U32.to_nat(sk), wq),
              GL.GL.add_nat(sk, U32.from_nat(wq), hsk30,
                SP.u32_lt_trans(U32.from_nat(wq), 65536, 1073741824,
                  SP.from_nat_lt_u32(17n, wq, 65536, {==}, hwq65, {==}), {==})),
              Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(sk), z), U32.to_nat(U32.from_nat(wq)), wq,
                SP.u32_from_nat_to_nat(17n, wq, 65536, {==}, hwq65, {==}))), esk_wq))
      +ev4_pos : {EV.EV.vget(m4, EP.EP.at(sk, wq)) == x0 : U32} =
        Equal.trans(U32, EV.EV.vget(m4, EP.EP.at(sk, wq)), EV.EV.vget(m4, pos), x0,
          Equal.cong(U32, U32, z => EV.EV.vget(m4, z), EP.EP.at(sk, wq), pos, eat_pos),
          EV.EV.vget_vset_same(d, m3, pos, x0, hd3))
      +efilt2 : {SP.filter_fb(m0, c, g, rq, S2) == SP.snoc_u32(SP.filter_fb(m0, c, g, rq, S1), x0) : +List<U32>} =
        Equal.trans(+List<U32>, SP.filter_fb(m0, c, g, rq, S2),
          SP.filter_fb(m0, c, g, rq, SP.snoc_u32(S1, x0)),
          SP.snoc_u32(SP.filter_fb(m0, c, g, rq, S1), x0),
          Equal.cong(+List<U32>, +List<U32>, z => SP.filter_fb(m0, c, g, rq, z), S2, SP.snoc_u32(S1, x0), eS2),
          Equal.trans(+List<U32>, SP.filter_fb(m0, c, g, rq, SP.snoc_u32(S1, x0)),
            SP.snoc_if_new(SP.filter_fb(m0, c, g, rq, S1), x0, Bool.not(U32.is_eq(SP.fb_at(m0, c, g, x0), rq))),
            SP.snoc_u32(SP.filter_fb(m0, c, g, rq, S1), x0),
            SP.filter_fb_snoc(m0, c, g, rq, S1, x0),
            Equal.cong(Bool, +List<U32>, z => SP.snoc_if_new(SP.filter_fb(m0, c, g, rq, S1), x0, Bool.not(z)),
              U32.is_eq(SP.fb_at(m0, c, g, x0), rq), True{},
              Equal.trans(Bool, U32.is_eq(SP.fb_at(m0, c, g, x0), rq), U32.is_eq(fb0, rq), True{},
                Equal.cong(U32, Bool, z => U32.is_eq(z, rq), SP.fb_at(m0, c, g, x0), fb0,
                  Equal.sym(U32, fb0, SP.fb_at(m0, c, g, x0), efb0)),
                Equal.sym(Bool, True{}, U32.is_eq(fb0, rq), eeq)))))
      +ecells4 : {SP.cells(m4, sk, wq2) == SP.filter_fb(m0, c, g, rq, S2) : +List<U32>} =
        Equal.trans(+List<U32>, SP.cells(m4, sk, wq2),
          SP.snoc_u32(SP.filter_fb(m0, c, g, rq, S1), x0), SP.filter_fb(m0, c, g, rq, S2),
          Equal.trans(+List<U32>, SP.cells(m4, sk, wq2), SP.cells(m4, sk, 1n+wq),
            SP.snoc_u32(SP.filter_fb(m0, c, g, rq, S1), x0),
            Equal.cong(Nat, +List<U32>, z => SP.cells(m4, sk, z), wq2, 1n+wq, ewq2),
            Equal.trans(+List<U32>, SP.cells(m4, sk, 1n+wq),
              SP.snoc_u32(SP.cells(m4, sk, wq), EV.EV.vget(m4, EP.EP.at(sk, wq))),
              SP.snoc_u32(SP.filter_fb(m0, c, g, rq, S1), x0),
              SP.cells_snoc(m4, sk, wq),
              Equal.trans(+List<U32>,
                SP.snoc_u32(SP.cells(m4, sk, wq), EV.EV.vget(m4, EP.EP.at(sk, wq))),
                SP.snoc_u32(SP.filter_fb(m0, c, g, rq, S1), EV.EV.vget(m4, EP.EP.at(sk, wq))),
                SP.snoc_u32(SP.filter_fb(m0, c, g, rq, S1), x0),
                Equal.cong(+List<U32>, +List<U32>, z => SP.snoc_u32(z, EV.EV.vget(m4, EP.EP.at(sk, wq))),
                  SP.cells(m4, sk, wq), SP.filter_fb(m0, c, g, rq, S1), ecells_pref),
                Equal.cong(U32, +List<U32>, z => SP.snoc_u32(SP.filter_fb(m0, c, g, rq, S1), z),
                  EV.EV.vget(m4, EP.EP.at(sk, wq)), x0, ev4_pos)))),
          Equal.sym(+List<U32>, SP.filter_fb(m0, c, g, rq, S2),
            SP.snoc_u32(SP.filter_fb(m0, c, g, rq, S1), x0), efilt2))
      +g2 : {SP.list_eq_u32(SP.cells(m4, sk, wq2), SP.filter_fb(m0, c, g, rq, S2)) == True{} : Bool} =
        Equal.trans(Bool, SP.list_eq_u32(SP.cells(m4, sk, wq2), SP.filter_fb(m0, c, g, rq, S2)),
          SP.list_eq_u32(SP.filter_fb(m0, c, g, rq, S2), SP.filter_fb(m0, c, g, rq, S2)), True{},
          Equal.cong(+List<U32>, Bool, z => SP.list_eq_u32(z, SP.filter_fb(m0, c, g, rq, S2)),
            SP.cells(m4, sk, wq2), SP.filter_fb(m0, c, g, rq, S2), ecells4),
          SP.list_eq_u32_refl(SP.filter_fb(m0, c, g, rq, S2)))
      Logic.Proof.and_intro(
        Nat.is_eq(U32.to_nat(EV.EV.vget(m4, U32.add(ub, rq))), Nat.add(wq2, bn)),
        SP.list_eq_u32(SP.cells(m4, sk, wq2), SP.filter_fb(m0, c, g, rq, S2)), g1, g2)
    case False{}:
      +N = U32.to_nat(n)
      +ub = S.cur_at(dep, c, gg)
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +S1 = SP.cells(m0, sb, I)
      +S2 = SP.cells(m0, sb, 1n+I)
      +R1 = SP.map_fb(m0, c, g, S1)
      +R2 = SP.map_fb(m0, c, g, S2)
      +R_full = SP.map_fb(m0, c, g, SP.cells(m0, sb, N))
      +wq = SP.count_u32(rq, R1)
      +wq2 = SP.count_u32(rq, R2)
      +ps = SP.sc_psum(m0, dep, c, gg, R_full, kp)
      +bn = Nat.add(U32.to_nat(dst), ps)
      +sk = U32.add(dst, U32.from_nat(ps))
      +m3 = EV.EV.vset(m, U32.add(ub, fb0), U32.inc(pos))
      +m4 = EV.EV.vset(m3, pos, x0)
      +hd3 = EV.EV.tdepth_vset(d, m, U32.add(ub, fb0), U32.inc(pos), hd)
      +hne_fb : {U32.is_eq(fb0, rq) == False{} : Bool} = Equal.sym(Bool, False{}, U32.is_eq(fb0, rq), eeq)
      +hrq256 : {U32.is_lt(rq, 256) == True{} : Bool} =
        SP.u32_lt_trans(rq, 255, 256, SP.ne_lt_255_at(m0, dep, c, gg, T, kp, hlt255, hkp_lt_T), {==})
      +hfb0_256 : {U32.is_lt(fb0, 256) == True{} : Bool} =
        SP.u32_lt_trans(fb0, 255, 256,
          Equal.trans(Bool, U32.is_lt(fb0, 255),
            U32.is_lt(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q0)), 255), True{},
            Equal.cong(U32, Bool, z => U32.is_lt(z, 255), fb0,
              EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q0)),
              Equal.sym(U32, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q0)), fb0, eq0)),
            SP.ne_lt_255_at(m0, dep, c, gg, T, q0, hlt255, hq0_lt_T)), {==})
      +eS2 : {S2 == SP.snoc_u32(S1, x0) : +List<U32>} =
        Equal.trans(+List<U32>, S2, SP.snoc_u32(S1, EV.EV.vget(m0, EP.EP.at(sb, I))), SP.snoc_u32(S1, x0),
          SP.cells_snoc(m0, sb, I),
          Equal.cong(U32, +List<U32>, z => SP.snoc_u32(S1, z), EV.EV.vget(m0, EP.EP.at(sb, I)), x0,
            Equal.sym(U32, x0, EV.EV.vget(m0, EP.EP.at(sb, I)), ex0)))
      +eR2 : {R2 == SP.snoc_u32(R1, fb0) : +List<U32>} =
        Equal.trans(+List<U32>, R2, SP.map_fb(m0, c, g, SP.snoc_u32(S1, x0)), SP.snoc_u32(R1, fb0),
          Equal.cong(+List<U32>, +List<U32>, z => SP.map_fb(m0, c, g, z), S2, SP.snoc_u32(S1, x0), eS2),
          Equal.trans(+List<U32>, SP.map_fb(m0, c, g, SP.snoc_u32(S1, x0)),
            SP.snoc_u32(R1, SP.fb_at(m0, c, g, x0)), SP.snoc_u32(R1, fb0),
            SP.map_fb_snoc(m0, c, g, S1, x0),
            Equal.cong(U32, +List<U32>, z => SP.snoc_u32(R1, z), SP.fb_at(m0, c, g, x0), fb0,
              Equal.sym(U32, fb0, SP.fb_at(m0, c, g, x0), efb0))))
      +ewq2 : {wq2 == wq : Nat} =
        Equal.trans(Nat, wq2, SP.count_u32(rq, SP.snoc_u32(R1, fb0)), wq,
          Equal.cong(+List<U32>, Nat, z => SP.count_u32(rq, z), R2, SP.snoc_u32(R1, fb0), eR2),
          Equal.trans(Nat, SP.count_u32(rq, SP.snoc_u32(R1, fb0)), SP.inc_if(U32.is_eq(fb0, rq), wq), wq,
            SP.count_snoc(rq, R1, fb0),
            Equal.cong(Bool, Nat, z => SP.inc_if(z, wq), U32.is_eq(fb0, rq), False{}, hne_fb)))
      +hcur_ge = SP.cnt_le_cur(dep, c, gg, rq, hlay, hdep, hrq256)
      +hpos_ne_cur : {U32.is_eq(pos, U32.add(ub, rq)) == False{} : Bool} =
        GL.GL.ne_idx(pos, U32.add(ub, rq),
          NatProof.Nat.is_lt_le_trans(U32.to_nat(pos), U32.to_nat(G.off_cnt(c, gg)),
            U32.to_nat(U32.add(ub, rq)), hpos_cnt, hcur_ge))
      +ev4_cur : {EV.EV.vget(m4, U32.add(ub, rq)) == EV.EV.vget(m, U32.add(ub, rq)) : U32} =
        Equal.trans(U32, EV.EV.vget(m4, U32.add(ub, rq)), EV.EV.vget(m3, U32.add(ub, rq)),
          EV.EV.vget(m, U32.add(ub, rq)),
          EV.EV.vget_vset_diff(d, m3, pos, U32.add(ub, rq), x0, hd3, hdlt,
            SP.zf_of_lt_cnt(d, c, gg, pos, hlay, hdlt, hfit, hpos_cnt),
            SP.cur_zf(d, dep, c, gg, rq, hlay, hdlt, hfit, hdep, hrq256), hpos_ne_cur),
          EV.EV.vget_vset_diff(d, m, U32.add(ub, fb0), U32.add(ub, rq), U32.inc(pos), hd, hdlt,
            SP.cur_zf(d, dep, c, gg, fb0, hlay, hdlt, hfit, hdep, hfb0_256),
            SP.cur_zf(d, dep, c, gg, rq, hlay, hdlt, hfit, hdep, hrq256),
            SP.cell256_ne_of_ne(G.off_h1(c, gg), dep, fb0, rq, GL.GL.off_h1_lt(c, gg, hlay), hdep, hfb0_256, hrq256, hne_fb)))
      +g1 : {Nat.is_eq(U32.to_nat(EV.EV.vget(m4, U32.add(ub, rq))), Nat.add(wq2, bn)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(U32.to_nat(EV.EV.vget(m4, U32.add(ub, rq))), Nat.add(wq2, bn)),
          Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(ub, rq))), Nat.add(wq, bn)), True{},
          Equal.trans(Bool, Nat.is_eq(U32.to_nat(EV.EV.vget(m4, U32.add(ub, rq))), Nat.add(wq2, bn)),
            Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(ub, rq))), Nat.add(wq2, bn)),
            Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(ub, rq))), Nat.add(wq, bn)),
            Equal.cong(U32, Bool, z => Nat.is_eq(U32.to_nat(z), Nat.add(wq2, bn)),
              EV.EV.vget(m4, U32.add(ub, rq)), EV.EV.vget(m, U32.add(ub, rq)), ev4_cur),
            Equal.cong(Nat, Bool, z => Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(ub, rq))), Nat.add(z, bn)),
              wq2, wq, ewq2)), hcur)
      +hI_le_N : {Nat.is_le(I, N) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(I, Nat.add(I, 1n+rp), N, hIrem, FT.FT.nat_le_add_l(I, 1n+rp))
      +eR_split : {R_full == List.append(&2, U32, R1, SP.map_fb(m0, c, g, SP.cells_from(m0, sb, 1n+rp, I))) : +List<U32>} =
        Equal.trans(+List<U32>, R_full,
          SP.map_fb(m0, c, g, List.append(&2, U32, S1, SP.cells_from(m0, sb, 1n+rp, I))),
          List.append(&2, U32, R1, SP.map_fb(m0, c, g, SP.cells_from(m0, sb, 1n+rp, I))),
          Equal.cong(+List<U32>, +List<U32>, z => SP.map_fb(m0, c, g, z),
            SP.cells(m0, sb, N), List.append(&2, U32, S1, SP.cells_from(m0, sb, 1n+rp, I)),
            Equal.trans(+List<U32>, SP.cells(m0, sb, N), SP.cells(m0, sb, Nat.add(I, 1n+rp)),
              List.append(&2, U32, S1, SP.cells_from(m0, sb, 1n+rp, I)),
              Equal.cong(Nat, +List<U32>, z => SP.cells(m0, sb, z), N, Nat.add(I, 1n+rp),
                Equal.sym(Nat, Nat.add(I, 1n+rp), N, hIrem)),
              SP.cells_from_append(I, 1n+rp, m0, sb, 0n))),
          SP.map_fb_append(m0, c, g, S1, SP.cells_from(m0, sb, 1n+rp, I)))
      +hw_le_full : {Nat.is_le(wq, SP.count_u32(rq, R_full)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(wq,
          SP.count_u32(rq, List.append(&2, U32, R1, SP.map_fb(m0, c, g, SP.cells_from(m0, sb, 1n+rp, I)))),
          SP.count_u32(rq, R_full),
          Equal.cong(+List<U32>, Nat, z => SP.count_u32(rq, z),
            List.append(&2, U32, R1, SP.map_fb(m0, c, g, SP.cells_from(m0, sb, 1n+rp, I))), R_full,
            Equal.sym(+List<U32>, R_full, List.append(&2, U32, R1, SP.map_fb(m0, c, g, SP.cells_from(m0, sb, 1n+rp, I))), eR_split)),
          SP.count_le_of_prefix(rq, R1, SP.map_fb(m0, c, g, SP.cells_from(m0, sb, 1n+rp, I))))
      +ecells4_eq : {SP.cells(m4, sk, wq) == SP.cells(m, sk, wq) : +List<U32>} =
        SP.sc_inv_step_diff_cmp(d, m0, m, c, g, dep, dst, gg, sb, n, I, T, kp, q0, x0, fb0, pos,
          Nat.cmp(kp, q0), {==}, hlay, hdlt, hfit, hdep, hc, hnle, hdst_hi, hI_le_N,
          hkp_lt_T, hq0_lt_T, hsum_N, eq0, hne_fb, hpos_lo, hpos_hi, hpos_cnt, hfb0_256, hw_le_full, hd)
      +efilt2 : {SP.filter_fb(m0, c, g, rq, S2) == SP.filter_fb(m0, c, g, rq, S1) : +List<U32>} =
        Equal.trans(+List<U32>, SP.filter_fb(m0, c, g, rq, S2),
          SP.filter_fb(m0, c, g, rq, SP.snoc_u32(S1, x0)), SP.filter_fb(m0, c, g, rq, S1),
          Equal.cong(+List<U32>, +List<U32>, z => SP.filter_fb(m0, c, g, rq, z), S2, SP.snoc_u32(S1, x0), eS2),
          Equal.trans(+List<U32>, SP.filter_fb(m0, c, g, rq, SP.snoc_u32(S1, x0)),
            SP.snoc_if_new(SP.filter_fb(m0, c, g, rq, S1), x0, Bool.not(U32.is_eq(SP.fb_at(m0, c, g, x0), rq))),
            SP.filter_fb(m0, c, g, rq, S1),
            SP.filter_fb_snoc(m0, c, g, rq, S1, x0),
            Equal.cong(Bool, +List<U32>, z => SP.snoc_if_new(SP.filter_fb(m0, c, g, rq, S1), x0, Bool.not(z)),
              U32.is_eq(SP.fb_at(m0, c, g, x0), rq), False{},
              Equal.trans(Bool, U32.is_eq(SP.fb_at(m0, c, g, x0), rq), U32.is_eq(fb0, rq), False{},
                Equal.cong(U32, Bool, z => U32.is_eq(z, rq), SP.fb_at(m0, c, g, x0), fb0,
                  Equal.sym(U32, fb0, SP.fb_at(m0, c, g, x0), efb0)), hne_fb))))
      +g2 : {SP.list_eq_u32(SP.cells(m4, sk, wq2), SP.filter_fb(m0, c, g, rq, S2)) == True{} : Bool} =
        Equal.trans(Bool, SP.list_eq_u32(SP.cells(m4, sk, wq2), SP.filter_fb(m0, c, g, rq, S2)),
          SP.list_eq_u32(SP.cells(m, sk, wq), SP.filter_fb(m0, c, g, rq, S1)), True{},
          Equal.trans(Bool,
            SP.list_eq_u32(SP.cells(m4, sk, wq2), SP.filter_fb(m0, c, g, rq, S2)),
            SP.list_eq_u32(SP.cells(m, sk, wq), SP.filter_fb(m0, c, g, rq, S2)),
            SP.list_eq_u32(SP.cells(m, sk, wq), SP.filter_fb(m0, c, g, rq, S1)),
            Equal.cong(+List<U32>, Bool, z => SP.list_eq_u32(z, SP.filter_fb(m0, c, g, rq, S2)),
              SP.cells(m4, sk, wq2), SP.cells(m, sk, wq),
              Equal.trans(+List<U32>, SP.cells(m4, sk, wq2), SP.cells(m4, sk, wq), SP.cells(m, sk, wq),
                Equal.cong(Nat, +List<U32>, z => SP.cells(m4, sk, z), wq2, wq, ewq2), ecells4_eq)),
            Equal.cong(+List<U32>, Bool, z => SP.list_eq_u32(SP.cells(m, sk, wq), z),
              SP.filter_fb(m0, c, g, rq, S2), SP.filter_fb(m0, c, g, rq, S1), efilt2)), hbuc)
      Logic.Proof.and_intro(
        Nat.is_eq(U32.to_nat(EV.EV.vget(m4, U32.add(ub, rq))), Nat.add(wq2, bn)),
        SP.list_eq_u32(SP.cells(m4, sk, wq2), SP.filter_fb(m0, c, g, rq, S2)), g1, g2)

def SP.sc_inv_step(k: Nat, +d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr, +c: U32, +g: U32,
    +dep: U32, +dst: U32, +gg: U32, +sb: U32, +n: U32, +I: Nat, +rp: Nat, +T: Nat,
    +q0: Nat, +x0: U32, +fb0: U32, +pos: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hIrem: {Nat.add(I, 1n+rp) == U32.to_nat(n) : Nat},
    +hk_le_T: {Nat.is_le(k, T) == True{} : Bool},
    +hq0_lt_T: {Nat.is_lt(q0, T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, T) == True{} : Bool},
    +hsum_N: {SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), T) == U32.to_nat(n) : Nat},
    +ex0: {x0 == EV.EV.vget(m0, EP.EP.at(sb, I)) : U32},
    +efb0: {fb0 == SP.fb_at(m0, c, g, x0) : U32},
    +eq0: {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q0)) == fb0 : U32},
    +epos_eq: {pos == EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), fb0)) : U32},
    +hpos_lo: {Nat.is_le(Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), q0)),
                         U32.to_nat(pos)) == True{} : Bool},
    +hpos_hi: {Nat.is_lt(U32.to_nat(pos),
                         Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), 1n+q0))) == True{} : Bool},
    +hpos_cnt: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hinv: {SP.sc_inv(k, m0, m, c, g, dep, dst, gg, sb, I, U32.to_nat(n)) == True{} : Bool}) ->
  {SP.sc_inv(k, m0, EV.EV.vset(EV.EV.vset(m, U32.add(S.cur_at(dep, c, gg), fb0), U32.inc(pos)), pos, x0),
     c, g, dep, dst, gg, sb, 1n+I, U32.to_nat(n)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +N = U32.to_nat(n)
      +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +S1 = SP.cells(m0, sb, I)
      +R1 = SP.map_fb(m0, c, g, S1)
      +R_full = SP.map_fb(m0, c, g, SP.cells(m0, sb, N))
      +wq = SP.count_u32(rq, R1)
      +bn = Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, kp))
      +sk = U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, R_full, kp)))
      +hl = Logic.Proof.and_true_l(
              SP.sc_inv(kp, m0, m, c, g, dep, dst, gg, sb, I, N),
              Bool.and(Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), rq))), Nat.add(wq, bn)),
                       SP.list_eq_u32(SP.cells(m, sk, wq), SP.filter_fb(m0, c, g, rq, S1))), hinv)
      +hr = Logic.Proof.and_true_r(
              SP.sc_inv(kp, m0, m, c, g, dep, dst, gg, sb, I, N),
              Bool.and(Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), rq))), Nat.add(wq, bn)),
                       SP.list_eq_u32(SP.cells(m, sk, wq), SP.filter_fb(m0, c, g, rq, S1))), hinv)
      +hcur = Logic.Proof.and_true_l(
                Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), rq))), Nat.add(wq, bn)),
                SP.list_eq_u32(SP.cells(m, sk, wq), SP.filter_fb(m0, c, g, rq, S1)), hr)
      +hbuc = Logic.Proof.and_true_r(
                Nat.is_eq(U32.to_nat(EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), rq))), Nat.add(wq, bn)),
                SP.list_eq_u32(SP.cells(m, sk, wq), SP.filter_fb(m0, c, g, rq, S1)), hr)
      +hkp_lt_T = SP.nat_lt_of_succ_le(kp, T, hk_le_T)
      +hkp_le_T = NatProof.Nat.is_le_of_lt(kp, T, hkp_lt_T)
      +m4 = EV.EV.vset(EV.EV.vset(m, U32.add(S.cur_at(dep, c, gg), fb0), U32.inc(pos)), pos, x0)
      +wq2 = SP.count_u32(rq, SP.map_fb(m0, c, g, SP.cells(m0, sb, 1n+I)))
      Logic.Proof.and_intro(
        SP.sc_inv(kp, m0, m4, c, g, dep, dst, gg, sb, 1n+I, N),
        Bool.and(Nat.is_eq(U32.to_nat(EV.EV.vget(m4, U32.add(S.cur_at(dep, c, gg), rq))), Nat.add(wq2, bn)),
                 SP.list_eq_u32(SP.cells(m4, sk, wq2), SP.filter_fb(m0, c, g, rq, SP.cells(m0, sb, 1n+I)))),
        SP.sc_inv_step(kp, d, m0, m, c, g, dep, dst, gg, sb, n, I, rp, T, q0, x0, fb0, pos,
          hlay, hdlt, hfit, hdep, hc, hnle, hdst_hi, hIrem, hkp_le_T, hq0_lt_T, hlt255, hnd,
          hsum_N, ex0, efb0, eq0, epos_eq, hpos_lo, hpos_hi, hpos_cnt, hd, hl),
        SP.sc_inv_step_cell(d, m0, m, c, g, dep, dst, gg, sb, n, I, rp, T, kp, q0, x0, fb0, pos,
          U32.is_eq(fb0, rq), {==}, hlay, hdlt, hfit, hdep, hc, hnle, hdst_hi, hIrem,
          hkp_lt_T, hq0_lt_T, hlt255, hnd, hsum_N, ex0, efb0, eq0, epos_eq, hpos_lo, hpos_hi, hpos_cnt,
          hd, hcur, hbuc))

# One 3-phase iteration (Phases 0 -> 1 -> 2) of `SP.scv`.
def SP.sc_p012_step(+m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +x: U32, +fb: U32, +pos: U32) -> EV.EV.Tr:
  +m3 = EV.EV.vset(m, U32.add(S.cur_at(dep, c, gg), fb), U32.inc(pos))
  EV.EV.vset(m3, pos, x)

def SP.sc_step_inv_res(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +c: U32, +g: U32, +dep: U32, +dst: U32, +gg: U32, +sb: U32,
    +I: Nat, +rp: Nat, +N: Nat, +T: Nat, +d: Nat, +idx: U32) -> Data:
  Arr.Arr.DPair<
    EV.EV.TDepth(d, m4),
    Arr.Arr.DPair<
      {SP.agrees_slice(rp, m0, m4, sb, 1n+I) == True{} : Bool},
      Arr.Arr.DPair<
        {SP.agrees_fb_slice(rp, m0, m4, c, g, sb, 1n+I) == True{} : Bool},
        Arr.Arr.DPair<
          {SP.sc_inv(T, m0, m4, c, g, dep, dst, gg, sb, 1n+I, N) == True{} : Bool},
          {EV.EV.vget(m4, idx) == EV.EV.vget(m, idx) : U32}>>>>

def SP.scsir_depth(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +c: U32, +g: U32, +dep: U32, +dst: U32, +gg: U32, +sb: U32,
    +I: Nat, +rp: Nat, +N: Nat, +T: Nat, +d: Nat, +idx: U32,
    +p: SP.sc_step_inv_res(m0, m, m4, c, g, dep, dst, gg, sb, I, rp, N, T, d, idx)) ->
  EV.EV.TDepth(d, m4):
  match p:
    case Arr.DPair{+a, _}:
      a

def SP.scsir_as(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +c: U32, +g: U32, +dep: U32, +dst: U32, +gg: U32, +sb: U32,
    +I: Nat, +rp: Nat, +N: Nat, +T: Nat, +d: Nat, +idx: U32,
    +p: SP.sc_step_inv_res(m0, m, m4, c, g, dep, dst, gg, sb, I, rp, N, T, d, idx)) ->
  {SP.agrees_slice(rp, m0, m4, sb, 1n+I) == True{} : Bool}:
  match p:
    case Arr.DPair{_, Arr.DPair{+a, _}}:
      a

def SP.scsir_afb(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +c: U32, +g: U32, +dep: U32, +dst: U32, +gg: U32, +sb: U32,
    +I: Nat, +rp: Nat, +N: Nat, +T: Nat, +d: Nat, +idx: U32,
    +p: SP.sc_step_inv_res(m0, m, m4, c, g, dep, dst, gg, sb, I, rp, N, T, d, idx)) ->
  {SP.agrees_fb_slice(rp, m0, m4, c, g, sb, 1n+I) == True{} : Bool}:
  match p:
    case Arr.DPair{_, Arr.DPair{_, Arr.DPair{+a, _}}}:
      a

def SP.scsir_inv(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +c: U32, +g: U32, +dep: U32, +dst: U32, +gg: U32, +sb: U32,
    +I: Nat, +rp: Nat, +N: Nat, +T: Nat, +d: Nat, +idx: U32,
    +p: SP.sc_step_inv_res(m0, m, m4, c, g, dep, dst, gg, sb, I, rp, N, T, d, idx)) ->
  {SP.sc_inv(T, m0, m4, c, g, dep, dst, gg, sb, 1n+I, N) == True{} : Bool}:
  match p:
    case Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, Arr.DPair{+a, _}}}}:
      a

def SP.scsir_fr(+m0: EV.EV.Tr, +m: EV.EV.Tr, +m4: EV.EV.Tr,
    +c: U32, +g: U32, +dep: U32, +dst: U32, +gg: U32, +sb: U32,
    +I: Nat, +rp: Nat, +N: Nat, +T: Nat, +d: Nat, +idx: U32,
    +p: SP.sc_step_inv_res(m0, m, m4, c, g, dep, dst, gg, sb, I, rp, N, T, d, idx)) ->
  {EV.EV.vget(m4, idx) == EV.EV.vget(m, idx) : U32}:
  match p:
    case Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, +a}}}}:
      a

def SP.sc_step_call(+d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +I: Nat, +rp: Nat, +T: Nat, +val: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hIrem: {Nat.add(I, 1n+rp) == U32.to_nat(n) : Nat},
    +hval: {val == EV.EV.vget(m0, EP.EP.at(sb, I)) : U32},
    +hids: {SP.list_all_lt(c, SP.cells_from(m0, sb, 1n+rp, I)) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, T) == True{} : Bool},
    +hsub: {SP.list_subset(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))),
                           SP.cells(m0, S.ne_at(dep, c, gg), T)) == True{} : Bool},
    +hsum_N: {SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), T) == U32.to_nat(n) : Nat},
    +has: {SP.agrees_slice(1n+rp, m0, m, sb, I) == True{} : Bool},
    +hafb: {SP.agrees_fb_slice(1n+rp, m0, m, c, g, sb, I) == True{} : Bool},
    +hinv: {SP.sc_inv(T, m0, m, c, g, dep, dst, gg, sb, I, U32.to_nat(n)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdj: {SP.sc_disj(dep, dst, n, c, gg, idx) == True{} : Bool}) ->
  SP.sc_step_inv_res(m0, m,
    SP.sc_p012_step(m, dep, c, gg, val, SP.fb_at(m, c, g, val),
      EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), SP.fb_at(m, c, g, val)))),
    c, g, dep, dst, gg, sb, I, rp, U32.to_nat(n), T, d, idx):
  +N = U32.to_nat(n)
  +ub = S.cur_at(dep, c, gg)
  +x0 = EV.EV.vget(m0, EP.EP.at(sb, I))
  +fb0 = SP.fb_at(m0, c, g, x0)
  +fb = SP.fb_at(m, c, g, val)
  +pos = EV.EV.vget(m, U32.add(ub, fb))
  +wid0 = U32.shrn(U32.add(U32.mul(g, c), x0), 2n)
  +hids_r = Logic.Proof.and_true_r(U32.is_lt(x0, c), SP.list_all_lt(c, SP.cells_from(m0, sb, rp, 1n+I)), hids)
  +has_r = Logic.Proof.and_true_r(U32.is_eq(EV.EV.vget(m, EP.EP.at(sb, I)), x0),
             SP.agrees_slice(rp, m0, m, sb, 1n+I), has)
  +hafb_h = Logic.Proof.and_true_l(U32.is_eq(EV.EV.vget(m, wid0), EV.EV.vget(m0, wid0)),
              SP.agrees_fb_slice(rp, m0, m, c, g, sb, 1n+I), hafb)
  +hafb_r = Logic.Proof.and_true_r(U32.is_eq(EV.EV.vget(m, wid0), EV.EV.vget(m0, wid0)),
              SP.agrees_fb_slice(rp, m0, m, c, g, sb, 1n+I), hafb)
  +ew = Arr.Arr.u32_is_eq_true(EV.EV.vget(m, wid0), EV.EV.vget(m0, wid0), hafb_h)
  +efb : {fb == fb0 : U32} =
    Equal.trans(U32, fb, SP.fb_at(m, c, g, x0), fb0,
      Equal.cong(U32, U32, z => SP.fb_at(m, c, g, z), val, x0, hval),
      SP.fb_at_eq_of_word_eq(m0, m, c, g, x0, ew))
  +S1 = SP.cells(m0, sb, I)
  +R1 = SP.map_fb(m0, c, g, S1)
  +R_full = SP.map_fb(m0, c, g, SP.cells(m0, sb, N))
  +R_rem = SP.map_fb(m0, c, g, SP.cells_from(m0, sb, rp, 1n+I))
  +eR_split : {R_full == List.append(&2, U32, R1, fb0 <> R_rem) : +List<U32>} =
    Equal.trans(+List<U32>, R_full,
      SP.map_fb(m0, c, g, List.append(&2, U32, S1, SP.cells_from(m0, sb, 1n+rp, I))),
      List.append(&2, U32, R1, fb0 <> R_rem),
      Equal.cong(+List<U32>, +List<U32>, z => SP.map_fb(m0, c, g, z),
        SP.cells(m0, sb, N), List.append(&2, U32, S1, SP.cells_from(m0, sb, 1n+rp, I)),
        Equal.trans(+List<U32>, SP.cells(m0, sb, N), SP.cells(m0, sb, Nat.add(I, 1n+rp)),
          List.append(&2, U32, S1, SP.cells_from(m0, sb, 1n+rp, I)),
          Equal.cong(Nat, +List<U32>, z => SP.cells(m0, sb, z), N, Nat.add(I, 1n+rp),
            Equal.sym(Nat, Nat.add(I, 1n+rp), N, hIrem)),
          SP.cells_from_append(I, 1n+rp, m0, sb, 0n))),
      SP.map_fb_append(m0, c, g, S1, SP.cells_from(m0, sb, 1n+rp, I)))
  +hsub_rem : {SP.list_subset(fb0 <> R_rem, SP.cells(m0, S.ne_at(dep, c, gg), T)) == True{} : Bool} =
    SP.list_subset_append_r(R1, fb0 <> R_rem, SP.cells(m0, S.ne_at(dep, c, gg), T),
      Equal.trans(Bool, SP.list_subset(List.append(&2, U32, R1, fb0 <> R_rem), SP.cells(m0, S.ne_at(dep, c, gg), T)),
        SP.list_subset(R_full, SP.cells(m0, S.ne_at(dep, c, gg), T)), True{},
        Equal.cong(+List<U32>, Bool, z => SP.list_subset(z, SP.cells(m0, S.ne_at(dep, c, gg), T)),
          List.append(&2, U32, R1, fb0 <> R_rem), R_full,
          Equal.sym(+List<U32>, R_full, List.append(&2, U32, R1, fb0 <> R_rem), eR_split)), hsub))
  +hfb0_mem : {SP.mem_u32(fb0, SP.cells(m0, S.ne_at(dep, c, gg), T)) == True{} : Bool} =
    Logic.Proof.and_true_l(SP.mem_u32(fb0, SP.cells(m0, S.ne_at(dep, c, gg), T)),
      SP.list_subset(R_rem, SP.cells(m0, S.ne_at(dep, c, gg), T)), hsub_rem)
  +q0 = SP.ne_idx(T, m0, dep, c, gg, fb0, 0n)
  +q0_ok = SP.ne_idx_ok(T, m0, dep, c, gg, fb0, 0n, hfb0_mem)
  +hq0_lt = SP.dfst({Nat.is_lt(q0, T) == True{} : Bool},
              {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q0)) == fb0 : U32}, q0_ok)
  +eq0 = SP.dsnd({Nat.is_lt(q0, T) == True{} : Bool},
           {EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q0)) == fb0 : U32}, q0_ok)
  +hfb0_255 : {U32.is_lt(fb0, 255) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(fb0, 255), U32.is_lt(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q0)), 255), True{},
      Equal.cong(U32, Bool, z => U32.is_lt(z, 255), fb0, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q0)),
        Equal.sym(U32, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q0)), fb0, eq0)),
      SP.ne_lt_255_at(m0, dep, c, gg, T, q0, hlt255, hq0_lt))
  +hfb0_256 = SP.u32_lt_trans(fb0, 255, 256, hfb0_255, {==})
  +epos_fb0 : {pos == EV.EV.vget(m, U32.add(ub, fb0)) : U32} =
    Equal.cong(U32, U32, z => EV.EV.vget(m, U32.add(ub, z)), fb, fb0, efb)
  +sc_q0 = SP.sc_inv_at(T, m0, m, c, g, dep, dst, gg, sb, I, N, q0, hinv, hq0_lt)
  +rq0 = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q0))
  +epos_q0_nat : {U32.to_nat(pos) == Nat.add(SP.count_u32(fb0, R1), Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0))) : Nat} =
    Equal.trans(Nat, U32.to_nat(pos),
      Nat.add(SP.count_u32(rq0, R1), Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0))),
      Nat.add(SP.count_u32(fb0, R1), Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0))),
      Equal.trans(Nat, U32.to_nat(pos), U32.to_nat(EV.EV.vget(m, U32.add(ub, rq0))),
        Nat.add(SP.count_u32(rq0, R1), Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0))),
        Equal.cong(U32, Nat, z => U32.to_nat(z), pos, EV.EV.vget(m, U32.add(ub, rq0)),
          Equal.trans(U32, pos, EV.EV.vget(m, U32.add(ub, fb0)), EV.EV.vget(m, U32.add(ub, rq0)),
            epos_fb0, Equal.cong(U32, U32, z => EV.EV.vget(m, U32.add(ub, z)), fb0, rq0, Equal.sym(U32, rq0, fb0, eq0)))),
        SP.dfst(
          {U32.to_nat(EV.EV.vget(m, U32.add(ub, rq0)))
           == Nat.add(SP.count_u32(rq0, R1), Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0))) : Nat},
          {SP.cells(m, U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, R_full, q0))), SP.count_u32(rq0, R1))
           == SP.filter_fb(m0, c, g, rq0, S1) : +List<U32>}, sc_q0)),
      Equal.cong(U32, Nat, z => Nat.add(SP.count_u32(z, R1), Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, q0))),
        rq0, fb0, eq0))
  +hc_lt_full : {Nat.is_lt(SP.count_u32(fb0, R1), SP.count_u32(rq0, R_full)) == True{} : Bool} =
    SP.nat_lt_eq_r(SP.count_u32(fb0, R1), SP.count_u32(fb0, R_full), SP.count_u32(rq0, R_full),
      Equal.cong(U32, Nat, z => SP.count_u32(z, R_full), fb0, rq0, Equal.sym(U32, rq0, fb0, eq0)),
      SP.nat_lt_eq_r(SP.count_u32(fb0, R1), SP.count_u32(fb0, List.append(&2, U32, R1, fb0 <> R_rem)),
        SP.count_u32(fb0, R_full),
        Equal.cong(+List<U32>, Nat, z => SP.count_u32(fb0, z),
          List.append(&2, U32, R1, fb0 <> R_rem), R_full,
          Equal.sym(+List<U32>, R_full, List.append(&2, U32, R1, fb0 <> R_rem), eR_split)),
        SP.count_lt_of_prefix_elem(fb0, R1, R_rem)))
  +ps_q0 = SP.sc_psum(m0, dep, c, gg, R_full, q0)
  +hpos_lo_q0 : {Nat.is_le(Nat.add(U32.to_nat(dst), ps_q0), U32.to_nat(pos)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(U32.to_nat(dst), ps_q0),
      Nat.add(SP.count_u32(fb0, R1), Nat.add(U32.to_nat(dst), ps_q0)), U32.to_nat(pos),
      Equal.sym(Nat, U32.to_nat(pos), Nat.add(SP.count_u32(fb0, R1), Nat.add(U32.to_nat(dst), ps_q0)), epos_q0_nat),
      NatProof.Nat.is_le_add_self_l(SP.count_u32(fb0, R1), Nat.add(U32.to_nat(dst), ps_q0)))
  +hpos_hi_q0 : {Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, 1n+q0))) == True{} : Bool} =
    SP.nat_lt_eq_l(Nat.add(Nat.add(U32.to_nat(dst), ps_q0), SP.count_u32(fb0, R1)), U32.to_nat(pos),
      Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, 1n+q0)),
      Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(dst), ps_q0), SP.count_u32(fb0, R1)),
        Nat.add(SP.count_u32(fb0, R1), Nat.add(U32.to_nat(dst), ps_q0)), U32.to_nat(pos),
        NatProof.NatPrf.add_comm(Nat.add(U32.to_nat(dst), ps_q0), SP.count_u32(fb0, R1)),
        Equal.sym(Nat, U32.to_nat(pos), Nat.add(SP.count_u32(fb0, R1), Nat.add(U32.to_nat(dst), ps_q0)), epos_q0_nat)),
      SP.nat_lt_eq_r(Nat.add(Nat.add(U32.to_nat(dst), ps_q0), SP.count_u32(fb0, R1)),
        Nat.add(Nat.add(U32.to_nat(dst), ps_q0), SP.count_u32(rq0, R_full)),
        Nat.add(U32.to_nat(dst), Nat.add(ps_q0, SP.count_u32(rq0, R_full))),
        NatProof.NatPrf.add_assoc(U32.to_nat(dst), ps_q0, SP.count_u32(rq0, R_full)),
        FT.FT.nat_lt_add_l(SP.count_u32(fb0, R1), SP.count_u32(rq0, R_full),
          Nat.add(U32.to_nat(dst), ps_q0), hc_lt_full)))
  +hpos_lo_dst : {Nat.is_le(U32.to_nat(dst), U32.to_nat(pos)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(dst), Nat.add(U32.to_nat(dst), ps_q0), U32.to_nat(pos),
      FT.FT.nat_le_add_l(U32.to_nat(dst), ps_q0), hpos_lo_q0)
  +hpos_lt_dn_nat : {Nat.is_lt(U32.to_nat(pos), Nat.add(U32.to_nat(dst), N)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(pos),
      Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R_full, 1n+q0)),
      Nat.add(U32.to_nat(dst), N), hpos_hi_q0,
      NatProof.Nat.is_le_add_l(SP.sc_psum(m0, dep, c, gg, R_full, 1n+q0), N, U32.to_nat(dst),
        NatProof.Nat.is_le_eq_r(SP.sc_psum(m0, dep, c, gg, R_full, 1n+q0),
          SP.sc_psum(m0, dep, c, gg, R_full, T), N, hsum_N,
          SP.sc_psum_mono(m0, dep, c, gg, R_full, 1n+q0, T, SP.nat_succ_le_of_lt(q0, T, hq0_lt)))))
  +hn65 = SP.u32_le_lt_trans(n, c, 65536, hnle, hc)
  +hn30 = SP.u32_lt_trans(n, 65536, 1073741824, hn65, {==})
  +m3_0 = EV.EV.vset(m, U32.add(ub, fb0), U32.inc(pos))
  +m4_0 = EV.EV.vset(m3_0, pos, x0)
  +em4 : {SP.sc_p012_step(m, dep, c, gg, val, fb, pos) == m4_0 : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr,
      EV.EV.vset(EV.EV.vset(m, U32.add(ub, fb), U32.inc(pos)), pos, val),
      EV.EV.vset(m3_0, pos, val), m4_0,
      Equal.cong(U32, EV.EV.Tr, z => EV.EV.vset(EV.EV.vset(m, U32.add(ub, z), U32.inc(pos)), pos, val), fb, fb0, efb),
      Equal.cong(U32, EV.EV.Tr, z => EV.EV.vset(m3_0, pos, z), val, x0, hval))
  %Equal.sym(EV.EV.Tr, SP.sc_p012_step(m, dep, c, gg, val, fb, pos), m4_0, em4) :
    SP.sc_step_inv_res(m0, m, _, c, g, dep, dst, gg, sb, I, rp, N, T, d, idx)
  +hdst30 = SP.u32_lt_trans(dst, G.off_cnt(c, gg), 1073741824, hdst_lt, GL.GL.off_cnt_lt(c, gg, hlay))
  +hpos_lt_dn : {Nat.is_lt(U32.to_nat(pos), U32.to_nat(U32.add(dst, n))) == True{} : Bool} =
    SP.nat_lt_eq_r(U32.to_nat(pos), Nat.add(U32.to_nat(dst), N), U32.to_nat(U32.add(dst, n)),
      Equal.sym(Nat, U32.to_nat(U32.add(dst, n)), Nat.add(U32.to_nat(dst), N), GL.GL.add_nat(dst, n, hdst30, hn30)),
      hpos_lt_dn_nat)
  +hpos_cnt : {Nat.is_lt(U32.to_nat(pos), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(pos), U32.to_nat(U32.add(dst, n)), U32.to_nat(G.off_cnt(c, gg)),
      hpos_lt_dn, SP.nat_le_of_u32(U32.add(dst, n), G.off_cnt(c, gg), hdst_hi))
  +hd3 = EV.EV.tdepth_vset(d, m, U32.add(ub, fb0), U32.inc(pos), hd)
  +hd4 = EV.EV.tdepth_vset(d, m3_0, pos, x0, hd3)
  +hI1rp : {Nat.is_le(Nat.add(1n+I, rp), N) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(N, N, Nat.add(1n+I, rp),
      Equal.sym(Nat, Nat.add(1n+I, rp), N, Equal.trans(Nat, Nat.add(1n+I, rp), Nat.add(I, 1n+rp), N,
        SP.add_succ_shift(I, rp), hIrem)), NatProof.Nat.is_le_refl(N))
  +hz_cur = SP.cur_zf(d, dep, c, gg, fb0, hlay, hdlt, hfit, hdep, hfb0_256)
  +hz_pos = SP.zf_of_lt_cnt(d, c, gg, pos, hlay, hdlt, hfit, hpos_cnt)
  +hcur_ge = SP.cnt_le_cur(dep, c, gg, fb0, hlay, hdep, hfb0_256)
  +has3 = SP.agrees_slice_vset_ge_cnt(rp, d, m0, m, c, gg, sb, n, 1n+I, U32.add(ub, fb0), U32.inc(pos),
            hlay, hdlt, hfit, hc, hnle, hsb_lo, hsb_hi, hI1rp, hz_cur, hcur_ge, hd, has_r)
  +ho_sd = SP.out_range_sd_b(sb, dst, n, pos, U32.is_le(U32.add(sb, n), dst), {==},
             hdisj_sd, hpos_lo_dst, hpos_lt_dn)
  +has4 = SP.agrees_slice_vset_out(rp, d, m0, m3_0, c, gg, sb, n, 1n+I, pos, x0,
            hlay, hdlt, hfit, hc, hnle, hsb_lo, hsb_hi, hI1rp, hz_pos, ho_sd, hd3, has3)
  +hafb3 = SP.agrees_fb_slice_vset_ge_cnt(rp, d, m0, m, c, gg, g, sb, 1n+I, U32.add(ub, fb0), U32.inc(pos),
             hlay, hdlt, hfit, hc, hgg, hg, hids_r, hz_cur, hcur_ge, hd, hafb_r)
  +hpos_ge_z1 : {Nat.is_le(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(pos)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(dst), U32.to_nat(pos),
      SP.nat_le_of_u32(G.off_z1(c, gg), dst, hdst_lo), hpos_lo_dst)
  +hafb4 = SP.agrees_fb_slice_vset_ge_z1(rp, d, m0, m3_0, c, gg, g, sb, 1n+I, pos, x0,
             hlay, hdlt, hfit, hc, hgg, hg, hids_r, hz_pos, hpos_ge_z1, hd3, hafb3)
  +ginv = SP.sc_inv_step(T, d, m0, m, c, g, dep, dst, gg, sb, n, I, rp, T, q0, x0, fb0, pos,
            hlay, hdlt, hfit, hdep, hc, hnle, hdst_hi, hIrem, NatProof.Nat.is_le_refl(T),
            hq0_lt, hlt255, hnd, hsum_N, {==}, {==}, eq0, epos_fb0, hpos_lo_q0, hpos_hi_q0, hpos_cnt, hd, hinv)
  +gfr : {EV.EV.vget(m4_0, idx) == EV.EV.vget(m, idx) : U32} =
    Equal.trans(U32, EV.EV.vget(m4_0, idx), EV.EV.vget(m3_0, idx), EV.EV.vget(m, idx),
      EV.EV.vget_vset_diff(d, m3_0, pos, idx, x0, hd3, hdlt, hz_pos, hzi,
        SP.sc_disj_ne_dst(dep, dst, n, c, gg, pos, idx, hpos_lo_dst, hpos_lt_dn, hdj)),
      EV.EV.vget_vset_diff(d, m, U32.add(ub, fb0), idx, U32.inc(pos), hd, hdlt, hz_cur, hzi,
        SP.sc_disj_ne_cur(dep, dst, n, c, gg, fb0, idx, hlay, hdep, hfb0_256, hdj)))
  Arr.DPair{hd4, Arr.DPair{has4, Arr.DPair{hafb4, Arr.DPair{ginv, gfr}}}}

# Main Phase 0..3 loop induction for `S.scatter`: proves both `SP.sc_inv(..., N, N)` and frame at `idx`.
def SP.scv_p0_run(rem: Nat, fuel: Nat, +d: Nat, +m0: EV.EV.Tr, +m: EV.EV.Tr,
    +g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +i: U32, +I: Nat, +T: Nat, +x: U32, +r: U32, +val: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, rem) == True{} : Bool},
    +hfuel: {Nat.is_le(Nat.add(Nat.mul(rem, 3n), 1n), fuel) == True{} : Bool},
    +hIrem: {Nat.add(I, rem) == U32.to_nat(n) : Nat},
    +hi_nat: {U32.to_nat(i) == I : Nat},
    +hval: {val == EV.EV.vget(m0, EP.EP.at(sb, I)) : U32},
    +hids: {SP.list_all_lt(c, SP.cells_from(m0, sb, rem, I)) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, T) == True{} : Bool},
    +hsub: {SP.list_subset(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))),
                           SP.cells(m0, S.ne_at(dep, c, gg), T)) == True{} : Bool},
    +hsum_N: {SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), T) == U32.to_nat(n) : Nat},
    +has: {SP.agrees_slice(rem, m0, m, sb, I) == True{} : Bool},
    +hafb: {SP.agrees_fb_slice(rem, m0, m, c, g, sb, I) == True{} : Bool},
    +hinv: {SP.sc_inv(T, m0, m, c, g, dep, dst, gg, sb, I, U32.to_nat(n)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdj: {SP.sc_disj(dep, dst, n, c, gg, idx) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {SP.sc_inv(T, m0,
       SP.scv(fuel, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val),
       c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
    {EV.EV.vget(
       SP.scv(fuel, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>:
  match rem fuel:
    case 0n _:
      Empty.absurd(
        Arr.Arr.DPair<
          {SP.sc_inv(T, m0, SP.scv(fuel, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val),
             c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
          {EV.EV.vget(SP.scv(fuel, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hpos))
    case 1n 0n:
      Empty.absurd(
        Arr.Arr.DPair<
          {SP.sc_inv(T, m0, SP.scv(0n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val),
             c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
          {EV.EV.vget(SP.scv(0n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 1n 1n:
      Empty.absurd(
        Arr.Arr.DPair<
          {SP.sc_inv(T, m0, SP.scv(1n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val),
             c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
          {EV.EV.vget(SP.scv(1n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 1n 2n:
      Empty.absurd(
        Arr.Arr.DPair<
          {SP.sc_inv(T, m0, SP.scv(2n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val),
             c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
          {EV.EV.vget(SP.scv(2n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 1n 3n:
      Empty.absurd(
        Arr.Arr.DPair<
          {SP.sc_inv(T, m0, SP.scv(3n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val),
             c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
          {EV.EV.vget(SP.scv(3n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 1n 4n++f4:
      +N = U32.to_nat(n)
      +hn65 = SP.u32_le_lt_trans(n, c, 65536, hnle, hc)
      +hI_lt_n : {Nat.is_lt(I, N) == True{} : Bool} =
        SP.nat_lt_of_succ_le(I, N,
          NatProof.Nat.is_le_eq_r(1n+I, Nat.add(I, 1n), N, hIrem, SP.succ_le_add_succ(I, 0n)))
      +hi65 : {U32.is_lt(i, 65536) == True{} : Bool} =
        SP.u32_lt_of_nat(i, 65536,
          SP.nat_lt_trans(U32.to_nat(i), N, U32.to_nat(65536),
            SP.nat_lt_eq_l(I, U32.to_nat(i), N, Equal.sym(Nat, U32.to_nat(i), I, hi_nat), hI_lt_n),
            SP.nat_lt_of_u32(n, 65536, hn65)))
      +hi30 = SP.u32_lt_trans(i, 65536, 1073741824, hi65, {==})
      +i2 = U32.inc(i)
      +e1I : {1n+I == N : Nat} =
        Equal.trans(Nat, 1n+I, Nat.add(I, 1n), N,
          Equal.trans(Nat, 1n+I, 1n+Nat.add(I, 0n), Nat.add(I, 1n),
            Equal.cong(Nat, Nat, z => 1n+z, I, Nat.add(I, 0n),
              Equal.sym(Nat, Nat.add(I, 0n), I, NatProof.NatPrf.add_zero(I))),
            Equal.sym(Nat, Nat.add(I, 1n), 1n+Nat.add(I, 0n), NatProof.NatPrf.add_succ(I, 0n))), hIrem)
      +ei2_n : {i2 == n : U32} =
        SP.u32_eq_of_to_nat_eq(i2, n,
          Equal.trans(Nat, U32.to_nat(i2), 1n+U32.to_nat(i), N, SP.u32_inc_nat_of_lt30(i, hi30),
            Equal.trans(Nat, 1n+U32.to_nat(i), 1n+I, N, Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(i), I, hi_nat), e1I)))
      +hn31 = SP.u32_lt_trans(n, 65536, 2147483648, hn65, {==})
      +hi2_31 : {U32.is_lt(i2, 2147483648) == True{} : Bool} =
        Equal.trans(Bool, U32.is_lt(i2, 2147483648), U32.is_lt(n, 2147483648), True{},
          Equal.cong(U32, Bool, z => U32.is_lt(z, 2147483648), i2, n, ei2_n), hn31)
      +ege : {U32.is_ge(i2, n) == True{} : Bool} =
        Equal.trans(Bool, U32.is_ge(i2, n), U32.is_ge(n, n), True{},
          Equal.cong(U32, Bool, z => U32.is_ge(z, n), i2, n, ei2_n), SP.u32_ge_refl(n))
      +elast : {U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)) == 1 : U32} =
        Equal.trans(U32, A.ge01(i2, n), FA.FA.b01(U32.is_ge(i2, n)), 1,
          FA.FA.ge01_eq(i2, n, hi2_31, hn31),
          Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_ge(i2, n), True{}, ege))
      +eph3 : {U32.mul(U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 3) == 3 : U32} =
        Equal.cong(U32, U32, z => U32.mul(z, 3), U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 1, elast)
      +fb = SP.fb_at(m, c, g, val)
      +pos = EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), fb))
      +m4 = SP.sc_p012_step(m, dep, c, gg, val, fb, pos)
      +eend : {SP.scv(4n+f4, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val) == m4 : EV.EV.Tr} =
        Equal.cong(U32, EV.EV.Tr,
          z => SP.scv(1n+f4, z, i2, n, sb, g, dep, dst, c, gg, 0, 0, m4,
                 EV.EV.vget(m4, U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))), U32.add(sb, i2)))),
          U32.mul(U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 3), 3, eph3)
      +sres = SP.sc_step_call(d, m0, m, g, sb, n, dep, dst, c, gg, I, 0n, T, val, idx,
                hlay, hdlt, hfit, hdep, hc, hgg, hg, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
                hdisj_sd, hIrem, hval, hids, hlt255, hnd, hsub, hsum_N, has, hafb, hinv, hd, hzi, hdj)
      +ginv1 = SP.scsir_inv(m0, m, m4, c, g, dep, dst, gg, sb, I, 0n, N, T, d, idx, sres)
      +gfr4 = SP.scsir_fr(m0, m, m4, c, g, dep, dst, gg, sb, I, 0n, N, T, d, idx, sres)
      +ginvN : {SP.sc_inv(T, m0, m4, c, g, dep, dst, gg, sb, N, N) == True{} : Bool} =
        Equal.trans(Bool, SP.sc_inv(T, m0, m4, c, g, dep, dst, gg, sb, N, N),
          SP.sc_inv(T, m0, m4, c, g, dep, dst, gg, sb, 1n+I, N), True{},
          Equal.cong(Nat, Bool, z => SP.sc_inv(T, m0, m4, c, g, dep, dst, gg, sb, z, N),
            N, 1n+I, Equal.sym(Nat, 1n+I, N, e1I)), ginv1)
      %Equal.sym(EV.EV.Tr, SP.scv(4n+f4, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val), m4, eend) :
        Arr.Arr.DPair<
          {SP.sc_inv(T, m0, _, c, g, dep, dst, gg, sb, N, N) == True{} : Bool},
          {EV.EV.vget(_, idx) == EV.EV.vget(m, idx) : U32}>
      Arr.DPair{ginvN, gfr4}
    case 2n++rpp 0n:
      Empty.absurd(
        Arr.Arr.DPair<
          {SP.sc_inv(T, m0, SP.scv(0n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val),
             c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
          {EV.EV.vget(SP.scv(0n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 2n++rpp 1n:
      Empty.absurd(
        Arr.Arr.DPair<
          {SP.sc_inv(T, m0, SP.scv(1n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val),
             c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
          {EV.EV.vget(SP.scv(1n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 2n++rpp 2n:
      Empty.absurd(
        Arr.Arr.DPair<
          {SP.sc_inv(T, m0, SP.scv(2n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val),
             c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
          {EV.EV.vget(SP.scv(2n, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val), idx) == EV.EV.vget(m, idx) : U32}>,
        Logic.Proof.false_ne_true(hfuel))
    case 2n++rpp 3n++f3:
      +N = U32.to_nat(n)
      +hn65 = SP.u32_le_lt_trans(n, c, 65536, hnle, hc)
      +hI_lt_n : {Nat.is_lt(I, N) == True{} : Bool} =
        SP.nat_lt_of_succ_le(I, N,
          NatProof.Nat.is_le_eq_r(1n+I, Nat.add(I, 2n+rpp), N, hIrem, SP.succ_le_add_succ(I, 1n+rpp)))
      +hi65 : {U32.is_lt(i, 65536) == True{} : Bool} =
        SP.u32_lt_of_nat(i, 65536,
          SP.nat_lt_trans(U32.to_nat(i), N, U32.to_nat(65536),
            SP.nat_lt_eq_l(I, U32.to_nat(i), N, Equal.sym(Nat, U32.to_nat(i), I, hi_nat), hI_lt_n),
            SP.nat_lt_of_u32(n, 65536, hn65)))
      +hi30 = SP.u32_lt_trans(i, 65536, 1073741824, hi65, {==})
      +i2 = U32.inc(i)
      +hi2_nat : {U32.to_nat(i2) == 1n+I : Nat} =
        Equal.trans(Nat, U32.to_nat(i2), 1n+U32.to_nat(i), 1n+I,
          SP.u32_inc_nat_of_lt30(i, hi30), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(i), I, hi_nat))
      +hIrem2 : {Nat.add(1n+I, 1n+rpp) == N : Nat} =
        Equal.trans(Nat, Nat.add(1n+I, 1n+rpp), Nat.add(I, 2n+rpp), N, SP.add_succ_shift(I, 1n+rpp), hIrem)
      +hI2_lt_n : {Nat.is_lt(1n+I, N) == True{} : Bool} =
        SP.nat_lt_of_succ_le(1n+I, N,
          NatProof.Nat.is_le_eq_r(2n+I, Nat.add(1n+I, 1n+rpp), N, hIrem2, SP.succ_le_add_succ(1n+I, rpp)))
      +hi2_lt_n : {U32.is_lt(i2, n) == True{} : Bool} =
        SP.u32_lt_of_nat(i2, n,
          SP.nat_lt_eq_l(1n+I, U32.to_nat(i2), N, Equal.sym(Nat, U32.to_nat(i2), 1n+I, hi2_nat), hI2_lt_n))
      +hn31 = SP.u32_lt_trans(n, 65536, 2147483648, hn65, {==})
      +hi2_31 = SP.u32_lt_trans(i2, n, 2147483648, hi2_lt_n, hn31)
      +ege = SP.u32_ge_false_of_lt(i2, n, hi2_lt_n)
      +elast : {U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)) == 0 : U32} =
        Equal.trans(U32, A.ge01(i2, n), FA.FA.b01(U32.is_ge(i2, n)), 0,
          FA.FA.ge01_eq(i2, n, hi2_31, hn31),
          Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_ge(i2, n), False{}, ege))
      +eph0 : {U32.mul(U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 3) == 0 : U32} =
        Equal.cong(U32, U32, z => U32.mul(z, 3), U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 0, elast)
      +eidx2 : {U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))), U32.add(sb, i2))
                == U32.add(sb, i2) : U32} =
        Equal.trans(U32,
          U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))), U32.add(sb, i2)),
          U32.mul(1, U32.add(sb, i2)), U32.add(sb, i2),
          Equal.cong(U32, U32, z => U32.mul(U32.sub(1, z), U32.add(sb, i2)),
            U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 0, elast),
          SP.u32_mul_one_l(U32.add(sb, i2)))
      +fb = SP.fb_at(m, c, g, val)
      +pos = EV.EV.vget(m, U32.add(S.cur_at(dep, c, gg), fb))
      +m4 = SP.sc_p012_step(m, dep, c, gg, val, fb, pos)
      +m_rec = SP.scv(f3, 0, i2, n, sb, g, dep, dst, c, gg, 0, 0, m4, EV.EV.vget(m4, U32.add(sb, i2)))
      +enext : {SP.scv(3n+f3, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val) == m_rec : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr,
          SP.scv(3n+f3, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val),
          SP.scv(f3, 0, i2, n, sb, g, dep, dst, c, gg, 0, 0, m4,
            EV.EV.vget(m4, U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))), U32.add(sb, i2)))),
          m_rec,
          Equal.cong(U32, EV.EV.Tr,
            z => SP.scv(f3, z, i2, n, sb, g, dep, dst, c, gg, 0, 0, m4,
                   EV.EV.vget(m4, U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))), U32.add(sb, i2)))),
            U32.mul(U32.sub(1, U32.shrn(U32.sub(i2, n), 31n)), 3), 0, eph0),
          Equal.cong(U32, EV.EV.Tr,
            z => SP.scv(f3, 0, i2, n, sb, g, dep, dst, c, gg, 0, 0, m4, EV.EV.vget(m4, z)),
            U32.mul(U32.sub(1, U32.sub(1, U32.shrn(U32.sub(i2, n), 31n))), U32.add(sb, i2)),
            U32.add(sb, i2), eidx2))
      +sres = SP.sc_step_call(d, m0, m, g, sb, n, dep, dst, c, gg, I, 1n+rpp, T, val, idx,
                hlay, hdlt, hfit, hdep, hc, hgg, hg, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
                hdisj_sd, hIrem, hval, hids, hlt255, hnd, hsub, hsum_N, has, hafb, hinv, hd, hzi, hdj)
      +hd4 = SP.scsir_depth(m0, m, m4, c, g, dep, dst, gg, sb, I, 1n+rpp, N, T, d, idx, sres)
      +has4 = SP.scsir_as(m0, m, m4, c, g, dep, dst, gg, sb, I, 1n+rpp, N, T, d, idx, sres)
      +hafb4 = SP.scsir_afb(m0, m, m4, c, g, dep, dst, gg, sb, I, 1n+rpp, N, T, d, idx, sres)
      +ginv1 = SP.scsir_inv(m0, m, m4, c, g, dep, dst, gg, sb, I, 1n+rpp, N, T, d, idx, sres)
      +gfr4 = SP.scsir_fr(m0, m, m4, c, g, dep, dst, gg, sb, I, 1n+rpp, N, T, d, idx, sres)
      +hI2_65 = SP.nat_lt_trans(1n+I, N, U32.to_nat(65536), hI2_lt_n, SP.nat_lt_of_u32(n, 65536, hn65))
      +ei2_fn : {i2 == U32.from_nat(1n+I) : U32} =
        SP.u32_eq_of_to_nat_eq(i2, U32.from_nat(1n+I),
          Equal.trans(Nat, U32.to_nat(i2), 1n+I, U32.to_nat(U32.from_nat(1n+I)), hi2_nat,
            Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+I)), 1n+I,
              SP.u32_from_nat_to_nat(17n, 1n+I, 65536, {==}, hI2_65, {==}))))
      +hval2 : {EV.EV.vget(m4, U32.add(sb, i2)) == EV.EV.vget(m0, EP.EP.at(sb, 1n+I)) : U32} =
        Equal.trans(U32, EV.EV.vget(m4, U32.add(sb, i2)),
          EV.EV.vget(m4, EP.EP.at(sb, 1n+I)), EV.EV.vget(m0, EP.EP.at(sb, 1n+I)),
          Equal.cong(U32, U32, z => EV.EV.vget(m4, U32.add(sb, z)), i2, U32.from_nat(1n+I), ei2_fn),
          Arr.Arr.u32_is_eq_true(EV.EV.vget(m4, EP.EP.at(sb, 1n+I)), EV.EV.vget(m0, EP.EP.at(sb, 1n+I)),
            Logic.Proof.and_true_l(
              U32.is_eq(EV.EV.vget(m4, EP.EP.at(sb, 1n+I)), EV.EV.vget(m0, EP.EP.at(sb, 1n+I))),
              SP.agrees_slice(rpp, m0, m4, sb, 2n+I), has4)))
      +hids2 = Logic.Proof.and_true_r(U32.is_lt(EV.EV.vget(m0, EP.EP.at(sb, I)), c),
                 SP.list_all_lt(c, SP.cells_from(m0, sb, 1n+rpp, 1n+I)), hids)
      +rec = SP.scv_p0_run(1n+rpp, f3, d, m0, m4, g, sb, n, dep, dst, c, gg,
               i2, 1n+I, T, 0, 0, EV.EV.vget(m4, U32.add(sb, i2)), idx,
               hlay, hdlt, hfit, hdep, hc, hgg, hg, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
               hdisj_sd, {==}, hfuel, hIrem2, hi2_nat, hval2, hids2, hlt255, hnd, hsub, hsum_N,
               has4, hafb4, ginv1, hd4, hzi, hdj)
      +hrec_inv = SP.dfst({SP.sc_inv(T, m0, m_rec, c, g, dep, dst, gg, sb, N, N) == True{} : Bool},
                    {EV.EV.vget(m_rec, idx) == EV.EV.vget(m4, idx) : U32}, rec)
      +hrec_fr = SP.dsnd({SP.sc_inv(T, m0, m_rec, c, g, dep, dst, gg, sb, N, N) == True{} : Bool},
                   {EV.EV.vget(m_rec, idx) == EV.EV.vget(m4, idx) : U32}, rec)
      +gfr_end = Equal.trans(U32, EV.EV.vget(m_rec, idx), EV.EV.vget(m4, idx), EV.EV.vget(m, idx), hrec_fr, gfr4)
      %Equal.sym(EV.EV.Tr, SP.scv(3n+f3, 0, i, n, sb, g, dep, dst, c, gg, x, r, m, val), m_rec, enext) :
        Arr.Arr.DPair<
          {SP.sc_inv(T, m0, _, c, g, dep, dst, gg, sb, N, N) == True{} : Bool},
          {EV.EV.vget(_, idx) == EV.EV.vget(m, idx) : U32}>
      Arr.DPair{hrec_inv, gfr_end}

# Helper: `S.dirty(dep, c, gg)` satisfies `SP.sc_disj` (used as witness index in `scatter_ok`).
def SP.sc_disj_dirty(+dep: U32, +dst: U32, +n: U32, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool}) ->
  {SP.sc_disj(dep, dst, n, c, gg, S.dirty(dep, c, gg)) == True{} : Bool}:
  +dt = S.dirty(dep, c, gg)
  +hdt_lo = SP.dfst(
              {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(dt)) == True{} : Bool},
              {Nat.is_lt(U32.to_nat(dt), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
              SP.cnt_bounds(dep, c, gg, 255, hlay, hdep, {==}))
  +hdt_hi = SP.dsnd(
              {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(dt)) == True{} : Bool},
              {Nat.is_lt(U32.to_nat(dt), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
              SP.cnt_bounds(dep, c, gg, 255, hlay, hdep, {==}))
  +hle = SP.u32_le_of_nat(U32.add(dst, n), dt,
           NatProof.Nat.is_le_trans(U32.to_nat(U32.add(dst, n)), U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(dt),
             SP.nat_le_of_u32(U32.add(dst, n), G.off_cnt(c, gg), hdst_hi), hdt_lo))
  +ho1 : {SP.out_range(dst, U32.add(dst, n), dt) == True{} : Bool} =
    Equal.trans(Bool, Bool.or(U32.is_lt(dt, dst), U32.is_le(U32.add(dst, n), dt)),
      Bool.or(U32.is_lt(dt, dst), True{}), True{},
      Equal.cong(Bool, Bool, z => Bool.or(U32.is_lt(dt, dst), z), U32.is_le(U32.add(dst, n), dt), True{}, hle),
      SP.or_true_r(U32.is_lt(dt, dst)))
  +hcur_lo = SP.dfst(
               {Nat.is_le(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), 0))) == True{} : Bool},
               {Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), 0)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool},
               SP.cur_bounds(dep, c, gg, 0, hlay, hdep, {==}))
  +ho2 : {SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), dt) == True{} : Bool} =
    SP.out_range_of_lt(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), dt,
      SP.u32_lt_of_nat(dt, S.cur_at(dep, c, gg),
        NatProof.Nat.is_lt_le_trans(U32.to_nat(dt), U32.to_nat(G.off_h1(c, gg)), U32.to_nat(S.cur_at(dep, c, gg)),
          NatProof.Nat.is_lt_le_trans(U32.to_nat(dt), U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h1(c, gg)),
            hdt_hi, GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))),
          NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), 0)),
            U32.to_nat(S.cur_at(dep, c, gg)),
            Equal.cong(U32, Nat, z => U32.to_nat(z), U32.add(S.cur_at(dep, c, gg), 0),
              S.cur_at(dep, c, gg), SP.u32_add_zero_r(S.cur_at(dep, c, gg))), hcur_lo))))
  Logic.Proof.and_intro(
    SP.out_range(dst, U32.add(dst, n), dt),
    SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), dt), ho1, ho2)

# Full pure-view specification + frame for `SP.scv_run`.
def SP.scv_run_spec(+d: Nat, +m0: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +T: Nat, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, T) == True{} : Bool},
    +hsub: {SP.list_subset(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))),
                           SP.cells(m0, S.ne_at(dep, c, gg), T)) == True{} : Bool},
    +hsum_N: {SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), T) == U32.to_nat(n) : Nat},
    +hcur_init: {SP.sc_cur_init(T, m0, dep, dst, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdj: {SP.sc_disj(dep, dst, n, c, gg, idx) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {SP.sc_inv(T, m0, SP.scv_run(g, sb, n, dep, dst, c, gg, m0),
       c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
    {EV.EV.vget(SP.scv_run(g, sb, n, dep, dst, c, gg, m0), idx) == EV.EV.vget(m0, idx) : U32}>:
  +N = U32.to_nat(n)
  +hval0 : {EV.EV.vget(m0, sb) == EV.EV.vget(m0, EP.EP.at(sb, 0n)) : U32} =
    Equal.cong(U32, U32, z => EV.EV.vget(m0, z), sb, U32.add(sb, 0),
      Equal.sym(U32, U32.add(sb, 0), sb, SP.u32_add_zero_r(sb)))
  SP.scv_p0_run(N, SP.sc_fuel(n), d, m0, m0, g, sb, n, dep, dst, c, gg,
    0, 0n, T, 0, 0, EV.EV.vget(m0, sb), idx,
    hlay, hdlt, hfit, hdep, hc, hgg, hg, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
    hdisj_sd, SP.nat_lt_of_u32(0, n, hnpos), SP.sc_fuel_ok(N), {==}, {==}, hval0,
    hids, hlt255, hnd, hsub, hsum_N,
    SP.agrees_slice_refl(N, m0, sb, 0n),
    SP.agrees_fb_slice_refl(N, m0, c, g, sb, 0n),
    SP.sc_inv_of_init(T, m0, c, g, dep, dst, gg, sb, N, hcur_init), hd, hzi, hdj)

# ---------------------------------------------------------------------------
# Public Part 3 theorems for `S.scatter` (on `EV.view`)
# ---------------------------------------------------------------------------

# 3a. Stable bucketing postcondition: for every `q < T` with `r = ne[dep][q]`,
#     `k = count_u32(r, R)`, and `start_q = dst + sc_psum(q)`:
#       `cells(m_end, start_q, k) == SP.filter_fb(m0, c, g, r, S)`
#     and `cur[dep][r] == dst + sc_psum(q) + k`.
def SP.scatter_ok(+d: Nat, +g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32,
    +c: U32, +gg: U32, +T: Nat, +q: Nat, a: Array<U32>, +m0: EV.EV.Tr,
    +evm: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, T) == True{} : Bool},
    +hsub: {SP.list_subset(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))),
                           SP.cells(m0, S.ne_at(dep, c, gg), T)) == True{} : Bool},
    +hsum_N: {SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), T) == U32.to_nat(n) : Nat},
    +hcur_init: {SP.sc_cur_init(T, m0, dep, dst, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hq: {Nat.is_lt(q, T) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {SP.cells(EV.EV.view(S.scatter(g, sb, n, dep, dst, c, gg, a)),
       U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), q))),
       SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
         SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))))
     == SP.filter_fb(m0, c, g, EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
          SP.cells(m0, sb, U32.to_nat(n))) : +List<U32>},
    {U32.to_nat(EV.EV.vget(EV.EV.view(S.scatter(g, sb, n, dep, dst, c, gg, a)),
       U32.add(S.cur_at(dep, c, gg), EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)))))
     == Nat.add(SP.count_u32(EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)),
                  SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))),
                Nat.add(U32.to_nat(dst),
                  SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), q))) : Nat}>:
  +ev = SP.scatter_view(g, sb, n, dep, dst, c, gg, a, m0, evm)
  +N = U32.to_nat(n)
  +S = SP.cells(m0, sb, N)
  +R = SP.map_fb(m0, c, g, S)
  +rq = EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))
  +sq = U32.add(dst, U32.from_nat(SP.sc_psum(m0, dep, c, gg, R, q)))
  +kq = SP.count_u32(rq, R)
  %Equal.sym(EV.EV.Tr, EV.EV.view(S.scatter(g, sb, n, dep, dst, c, gg, a)),
     SP.scv_run(g, sb, n, dep, dst, c, gg, m0), ev) :
    Arr.Arr.DPair<
      {SP.cells(_, sq, kq) == SP.filter_fb(m0, c, g, rq, S) : +List<U32>},
      {U32.to_nat(EV.EV.vget(_, U32.add(S.cur_at(dep, c, gg), rq)))
       == Nat.add(kq, Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R, q))) : Nat}>
  +m_end = SP.scv_run(g, sb, n, dep, dst, c, gg, m0)
  +spec = SP.scv_run_spec(d, m0, g, sb, n, dep, dst, c, gg, T, S.dirty(dep, c, gg),
            hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
            hdisj_sd, hids, hlt255, hnd, hsub, hsum_N, hcur_init, hd,
            SP.cnt_zf(d, dep, c, gg, 255, hlay, hdlt, hfit, hdep, {==}),
            SP.sc_disj_dirty(dep, dst, n, c, gg, hlay, hdep, hdst_hi))
  +hinv_end = SP.dfst({SP.sc_inv(T, m0, m_end, c, g, dep, dst, gg, sb, N, N) == True{} : Bool},
                {EV.EV.vget(m_end, S.dirty(dep, c, gg)) == EV.EV.vget(m0, S.dirty(dep, c, gg)) : U32}, spec)
  +atq = SP.sc_inv_at(T, m0, m_end, c, g, dep, dst, gg, sb, N, N, q, hinv_end, hq)
  +ecur = SP.dfst(
            {U32.to_nat(EV.EV.vget(m_end, U32.add(S.cur_at(dep, c, gg), rq)))
             == Nat.add(kq, Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R, q))) : Nat},
            {SP.cells(m_end, sq, kq) == SP.filter_fb(m0, c, g, rq, S) : +List<U32>}, atq)
  +ebuc = SP.dsnd(
            {U32.to_nat(EV.EV.vget(m_end, U32.add(S.cur_at(dep, c, gg), rq)))
             == Nat.add(kq, Nat.add(U32.to_nat(dst), SP.sc_psum(m0, dep, c, gg, R, q))) : Nat},
            {SP.cells(m_end, sq, kq) == SP.filter_fb(m0, c, g, rq, S) : +List<U32>}, atq)
  Arr.DPair{ebuc, ecur}

# 3b. Sharp frame of `S.scatter`: any in-range cell `idx` outside `[dst, dst+n)` and `cur[dep][0..256)`
#     keeps its value.
def SP.scatter_frame(+d: Nat, +g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32,
    +c: U32, +gg: U32, +T: Nat, +idx: U32, a: Array<U32>, +m0: EV.EV.Tr,
    +evm: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m0, dep, c, gg, T) == True{} : Bool},
    +hnd: {SP.ne_nodup(m0, dep, c, gg, T) == True{} : Bool},
    +hsub: {SP.list_subset(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))),
                           SP.cells(m0, S.ne_at(dep, c, gg), T)) == True{} : Bool},
    +hsum_N: {SP.sc_psum(m0, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))), T) == U32.to_nat(n) : Nat},
    +hcur_init: {SP.sc_cur_init(T, m0, dep, dst, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdj: {SP.sc_disj(dep, dst, n, c, gg, idx) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(S.scatter(g, sb, n, dep, dst, c, gg, a)), idx) == EV.EV.vget(m0, idx) : U32}:
  +ev = SP.scatter_view(g, sb, n, dep, dst, c, gg, a, m0, evm)
  %Equal.sym(EV.EV.Tr, EV.EV.view(S.scatter(g, sb, n, dep, dst, c, gg, a)),
     SP.scv_run(g, sb, n, dep, dst, c, gg, m0), ev) :
    {EV.EV.vget(_, idx) == EV.EV.vget(m0, idx) : U32}
  SP.dsnd(
    {SP.sc_inv(T, m0, SP.scv_run(g, sb, n, dep, dst, c, gg, m0),
       c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
    {EV.EV.vget(SP.scv_run(g, sb, n, dep, dst, c, gg, m0), idx) == EV.EV.vget(m0, idx) : U32},
    SP.scv_run_spec(d, m0, g, sb, n, dep, dst, c, gg, T, idx,
      hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
      hdisj_sd, hids, hlt255, hnd, hsub, hsum_N, hcur_init, hd, hzi, hdj))


# ===========================================================================
# Part 4: Combined engine-order partition (`cnt` -> `offsets` -> `scatter`)
# ===========================================================================

# ---------------------------------------------------------------------------
# Sub-block 4.1: Pure-list & `ne`-array bridges for chaining the three stages
# ---------------------------------------------------------------------------

def SP.len_snoc_u32(+xs: +List<U32>, +x: U32) ->
  {List.length(&2, U32, SP.snoc_u32(xs, x)) == 1n+List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, U32, SP.snoc_u32(t, x)), 1n+List.length(&2, U32, t),
        SP.len_snoc_u32(t, x))

def SP.snoc_if_new_len_pos(+acc: +List<U32>, +x: U32, seen: Bool,
    +hpos: {Nat.is_lt(0n, List.length(&2, U32, acc)) == True{} : Bool}) ->
  {Nat.is_lt(0n, List.length(&2, U32, SP.snoc_if_new(acc, x, seen))) == True{} : Bool}:
  match seen:
    case True{}:
      hpos
    case False{}:
      SP.nat_lt_eq_r(0n, 1n+List.length(&2, U32, acc), List.length(&2, U32, SP.snoc_u32(acc, x)),
        Equal.sym(Nat, List.length(&2, U32, SP.snoc_u32(acc, x)), 1n+List.length(&2, U32, acc),
          SP.len_snoc_u32(acc, x)), {==})

def SP.dedup_go_len_pos(+xs: +List<U32>, +acc: +List<U32>,
    +hpos: {Nat.is_lt(0n, List.length(&2, U32, acc)) == True{} : Bool}) ->
  {Nat.is_lt(0n, List.length(&2, U32, SP.dedup_go(xs, acc))) == True{} : Bool}:
  match xs:
    case Nil{}:
      hpos
    case Con{+h, +t}:
      SP.dedup_go_len_pos(t, SP.snoc_if_new(acc, h, SP.mem_u32(h, acc)),
        SP.snoc_if_new_len_pos(acc, h, SP.mem_u32(h, acc), hpos))

def SP.dedup_len_pos(+xs: +List<U32>,
    +hpos: {Nat.is_lt(0n, List.length(&2, U32, xs)) == True{} : Bool}) ->
  {Nat.is_lt(0n, List.length(&2, U32, SP.dedup_first(xs))) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({Nat.is_lt(0n, List.length(&2, U32, SP.dedup_first(Nil{}))) == True{} : Bool},
        Logic.Proof.false_ne_true(hpos))
    case Con{+h, +t}:
      SP.dedup_go_len_pos(t, h <> Nil{}, {==})

def SP.list_subset_cons_r(+xs: +List<U32>, +a: U32, +ds: +List<U32>,
    +h: {SP.list_subset(xs, ds) == True{} : Bool}) ->
  {SP.list_subset(xs, a <> ds) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h0, +t}:
      +hm = Logic.Proof.and_true_l(SP.mem_u32(h0, ds), SP.list_subset(t, ds), h)
      +ht = Logic.Proof.and_true_r(SP.mem_u32(h0, ds), SP.list_subset(t, ds), h)
      +hm2 : {Bool.or(U32.is_eq(a, h0), SP.mem_u32(h0, ds)) == True{} : Bool} =
        Equal.trans(Bool, Bool.or(U32.is_eq(a, h0), SP.mem_u32(h0, ds)),
          Bool.or(U32.is_eq(a, h0), True{}), True{},
          Equal.cong(Bool, Bool, z => Bool.or(U32.is_eq(a, h0), z), SP.mem_u32(h0, ds), True{}, hm),
          SP.or_true_r(U32.is_eq(a, h0)))
      Logic.Proof.and_intro(Bool.or(U32.is_eq(a, h0), SP.mem_u32(h0, ds)),
        SP.list_subset(t, a <> ds), hm2, SP.list_subset_cons_r(t, a, ds, ht))

def SP.list_subset_refl(+xs: +List<U32>) ->
  {SP.list_subset(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hm : {Bool.or(U32.is_eq(h, h), SP.mem_u32(h, t)) == True{} : Bool} =
        Equal.cong(Bool, Bool, z => Bool.or(z, SP.mem_u32(h, t)),
          U32.is_eq(h, h), True{}, Arr.Arr.u32_is_eq_refl(h))
      Logic.Proof.and_intro(Bool.or(U32.is_eq(h, h), SP.mem_u32(h, t)),
        SP.list_subset(t, h <> t), hm, SP.list_subset_cons_r(t, h, t, SP.list_subset_refl(t)))

def SP.list_subset_to_dedup(+xs: +List<U32>, +ys: +List<U32>,
    +h: {SP.list_subset(xs, ys) == True{} : Bool}) ->
  {SP.list_subset(xs, SP.dedup_first(ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h0, +t}:
      +hm = Logic.Proof.and_true_l(SP.mem_u32(h0, ys), SP.list_subset(t, ys), h)
      +ht = Logic.Proof.and_true_r(SP.mem_u32(h0, ys), SP.list_subset(t, ys), h)
      +hm2 : {SP.mem_u32(h0, SP.dedup_first(ys)) == True{} : Bool} =
        Equal.trans(Bool, SP.mem_u32(h0, SP.dedup_first(ys)), SP.mem_u32(h0, ys), True{},
          SP.mem_dedup(h0, ys), hm)
      Logic.Proof.and_intro(SP.mem_u32(h0, SP.dedup_first(ys)),
        SP.list_subset(t, SP.dedup_first(ys)), hm2, SP.list_subset_to_dedup(t, ys, ht))

def SP.list_subset_self_dedup(+xs: +List<U32>) ->
  {SP.list_subset(xs, SP.dedup_first(xs)) == True{} : Bool}:
  SP.list_subset_to_dedup(xs, xs, SP.list_subset_refl(xs))

def SP.nodup_snoc_inv(+xs: +List<U32>, +x: U32,
    +h: {SP.list_nodup(SP.snoc_u32(xs, x)) == True{} : Bool}) ->
  Arr.Arr.DPair<
    {SP.list_nodup(xs) == True{} : Bool},
    {SP.mem_u32(x, xs) == False{} : Bool}>:
  match xs:
    case Nil{}:
      Arr.DPair{{==}, {==}}
    case Con{+h0, +t}:
      +h1 = Logic.Proof.and_true_l(Bool.not(SP.mem_u32(h0, SP.snoc_u32(t, x))),
              SP.list_nodup(SP.snoc_u32(t, x)), h)
      +h2 = Logic.Proof.and_true_r(Bool.not(SP.mem_u32(h0, SP.snoc_u32(t, x))),
              SP.list_nodup(SP.snoc_u32(t, x)), h)
      +hmf : {Bool.or(SP.mem_u32(h0, t), U32.is_eq(x, h0)) == False{} : Bool} =
        Equal.trans(Bool, Bool.or(SP.mem_u32(h0, t), U32.is_eq(x, h0)),
          SP.mem_u32(h0, SP.snoc_u32(t, x)), False{},
          Equal.sym(Bool, SP.mem_u32(h0, SP.snoc_u32(t, x)),
            Bool.or(SP.mem_u32(h0, t), U32.is_eq(x, h0)), SP.mem_snoc(h0, t, x)),
          SP.not_true_false(SP.mem_u32(h0, SP.snoc_u32(t, x)), h1))
      +hmt = SP.or_false_l(SP.mem_u32(h0, t), U32.is_eq(x, h0), hmf)
      +hxh = SP.or_false_rr(SP.mem_u32(h0, t), U32.is_eq(x, h0), hmf)
      +hhx : {U32.is_eq(h0, x) == False{} : Bool} =
        Equal.trans(Bool, U32.is_eq(h0, x), U32.is_eq(x, h0), False{}, SP.u32_eq_comm(h0, x), hxh)
      +ih = SP.nodup_snoc_inv(t, x, h2)
      +ht_nd = SP.dfst({SP.list_nodup(t) == True{} : Bool}, {SP.mem_u32(x, t) == False{} : Bool}, ih)
      +ht_nm = SP.dsnd({SP.list_nodup(t) == True{} : Bool}, {SP.mem_u32(x, t) == False{} : Bool}, ih)
      Arr.DPair{
        Logic.Proof.and_intro(Bool.not(SP.mem_u32(h0, t)), SP.list_nodup(t),
          SP.not_of_false(SP.mem_u32(h0, t), hmt), ht_nd),
        Equal.trans(Bool, Bool.or(U32.is_eq(h0, x), SP.mem_u32(x, t)),
          Bool.or(False{}, SP.mem_u32(x, t)), False{},
          Equal.cong(Bool, Bool, z => Bool.or(z, SP.mem_u32(x, t)), U32.is_eq(h0, x), False{}, hhx), ht_nm)}

def SP.ne_not_in_of_not_mem(k: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +r: U32,
    +hnm: {SP.mem_u32(r, SP.cells(m, S.ne_at(dep, c, gg), k)) == False{} : Bool}) ->
  {SP.ne_not_in(m, dep, c, gg, r, k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +rk = EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +esn = SP.cells_snoc(m, S.ne_at(dep, c, gg), kp)
      +hmor : {Bool.or(SP.mem_u32(r, SP.cells(m, S.ne_at(dep, c, gg), kp)), U32.is_eq(rk, r)) == False{} : Bool} =
        Equal.trans(Bool,
          Bool.or(SP.mem_u32(r, SP.cells(m, S.ne_at(dep, c, gg), kp)), U32.is_eq(rk, r)),
          SP.mem_u32(r, SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), rk)), False{},
          Equal.sym(Bool, SP.mem_u32(r, SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), rk)),
            Bool.or(SP.mem_u32(r, SP.cells(m, S.ne_at(dep, c, gg), kp)), U32.is_eq(rk, r)),
            SP.mem_snoc(r, SP.cells(m, S.ne_at(dep, c, gg), kp), rk)),
          Equal.trans(Bool,
            SP.mem_u32(r, SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), rk)),
            SP.mem_u32(r, SP.cells(m, S.ne_at(dep, c, gg), 1n+kp)), False{},
            Equal.cong(+List<U32>, Bool, z => SP.mem_u32(r, z),
              SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), rk),
              SP.cells(m, S.ne_at(dep, c, gg), 1n+kp),
              Equal.sym(+List<U32>, SP.cells(m, S.ne_at(dep, c, gg), 1n+kp),
                SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), rk), esn)), hnm))
      +h1 = SP.or_false_l(SP.mem_u32(r, SP.cells(m, S.ne_at(dep, c, gg), kp)), U32.is_eq(rk, r), hmor)
      +h2 = SP.or_false_rr(SP.mem_u32(r, SP.cells(m, S.ne_at(dep, c, gg), kp)), U32.is_eq(rk, r), hmor)
      Logic.Proof.and_intro(SP.ne_not_in(m, dep, c, gg, r, kp), Bool.not(U32.is_eq(rk, r)),
        SP.ne_not_in_of_not_mem(kp, m, dep, c, gg, r, h1), SP.not_of_false(U32.is_eq(rk, r), h2))

def SP.ne_nodup_of_cells(k: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +hnd: {SP.list_nodup(SP.cells(m, S.ne_at(dep, c, gg), k)) == True{} : Bool}) ->
  {SP.ne_nodup(m, dep, c, gg, k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +rk = EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +esn = SP.cells_snoc(m, S.ne_at(dep, c, gg), kp)
      +hsn : {SP.list_nodup(SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), rk)) == True{} : Bool} =
        Equal.trans(Bool, SP.list_nodup(SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), rk)),
          SP.list_nodup(SP.cells(m, S.ne_at(dep, c, gg), 1n+kp)), True{},
          Equal.cong(+List<U32>, Bool, z => SP.list_nodup(z),
            SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), rk),
            SP.cells(m, S.ne_at(dep, c, gg), 1n+kp),
            Equal.sym(+List<U32>, SP.cells(m, S.ne_at(dep, c, gg), 1n+kp),
              SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), rk), esn)), hnd)
      +sp = SP.nodup_snoc_inv(SP.cells(m, S.ne_at(dep, c, gg), kp), rk, hsn)
      +hnd_kp = SP.dfst({SP.list_nodup(SP.cells(m, S.ne_at(dep, c, gg), kp)) == True{} : Bool},
                  {SP.mem_u32(rk, SP.cells(m, S.ne_at(dep, c, gg), kp)) == False{} : Bool}, sp)
      +hnm_kp = SP.dsnd({SP.list_nodup(SP.cells(m, S.ne_at(dep, c, gg), kp)) == True{} : Bool},
                  {SP.mem_u32(rk, SP.cells(m, S.ne_at(dep, c, gg), kp)) == False{} : Bool}, sp)
      Logic.Proof.and_intro(SP.ne_nodup(m, dep, c, gg, kp), SP.ne_not_in(m, dep, c, gg, rk, kp),
        SP.ne_nodup_of_cells(kp, m, dep, c, gg, hnd_kp),
        SP.ne_not_in_of_not_mem(kp, m, dep, c, gg, rk, hnm_kp))

def SP.sc_psum_eq_sum_counts(k: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +R: +List<U32>) ->
  {SP.sc_psum(m, dep, c, gg, R, k) == SP.sum_counts(R, SP.cells(m, S.ne_at(dep, c, gg), k)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +rk = EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +ih = SP.sc_psum_eq_sum_counts(kp, m, dep, c, gg, R)
      Equal.trans(Nat,
        Nat.add(SP.sc_psum(m, dep, c, gg, R, kp), SP.count_u32(rk, R)),
        Nat.add(SP.sum_counts(R, SP.cells(m, S.ne_at(dep, c, gg), kp)), SP.count_u32(rk, R)),
        SP.sum_counts(R, SP.cells(m, S.ne_at(dep, c, gg), 1n+kp)),
        Equal.cong(Nat, Nat, z => Nat.add(z, SP.count_u32(rk, R)),
          SP.sc_psum(m, dep, c, gg, R, kp), SP.sum_counts(R, SP.cells(m, S.ne_at(dep, c, gg), kp)), ih),
        Equal.trans(Nat,
          Nat.add(SP.sum_counts(R, SP.cells(m, S.ne_at(dep, c, gg), kp)), SP.count_u32(rk, R)),
          SP.sum_counts(R, SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), rk)),
          SP.sum_counts(R, SP.cells(m, S.ne_at(dep, c, gg), 1n+kp)),
          Equal.sym(Nat, SP.sum_counts(R, SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), rk)),
            Nat.add(SP.sum_counts(R, SP.cells(m, S.ne_at(dep, c, gg), kp)), SP.count_u32(rk, R)),
            SP.sum_counts_snoc_ds(R, SP.cells(m, S.ne_at(dep, c, gg), kp), rk)),
          Equal.cong(+List<U32>, Nat, z => SP.sum_counts(R, z),
            SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), rk),
            SP.cells(m, S.ne_at(dep, c, gg), 1n+kp),
            Equal.sym(+List<U32>, SP.cells(m, S.ne_at(dep, c, gg), 1n+kp),
              SP.snoc_u32(SP.cells(m, S.ne_at(dep, c, gg), kp), rk),
              SP.cells_snoc(m, S.ne_at(dep, c, gg), kp)))))

def SP.psum_eq_sc_psum(q: Nat, +m: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32, +R: +List<U32>, +T: Nat,
    +hq_le: {Nat.is_le(q, T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m, dep, c, gg, T) == True{} : Bool},
    +hcm: {SP.cnt_matches(255n, m, dep, c, gg, R) == True{} : Bool}) ->
  {SP.psum(m, dep, c, gg, q) == SP.sc_psum(m, dep, c, gg, R, q) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n++qp:
      +hqp_lt = SP.nat_lt_of_succ_le(qp, T, hq_le)
      +hqp_le = NatProof.Nat.is_le_of_lt(qp, T, hqp_lt)
      +ih = SP.psum_eq_sc_psum(qp, m, dep, c, gg, R, T, hqp_le, hlt255, hcm)
      +rq = EV.EV.vget(m, EP.EP.at(S.ne_at(dep, c, gg), qp))
      +hr255 = SP.ne_lt_255_at(m, dep, c, gg, T, qp, hlt255, hqp_lt)
      +ec : {U32.to_nat(SP.cnt_of(m, dep, c, gg, qp)) == SP.count_u32(rq, R) : Nat} =
        SP.cnt_matches_at(255n, m, dep, c, gg, R, rq, {==}, hcm, SP.nat_lt_of_u32(rq, 255, hr255))
      Equal.trans(Nat,
        Nat.add(SP.psum(m, dep, c, gg, qp), U32.to_nat(SP.cnt_of(m, dep, c, gg, qp))),
        Nat.add(SP.sc_psum(m, dep, c, gg, R, qp), U32.to_nat(SP.cnt_of(m, dep, c, gg, qp))),
        Nat.add(SP.sc_psum(m, dep, c, gg, R, qp), SP.count_u32(rq, R)),
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(SP.cnt_of(m, dep, c, gg, qp))),
          SP.psum(m, dep, c, gg, qp), SP.sc_psum(m, dep, c, gg, R, qp), ih),
        Equal.cong(Nat, Nat, z => Nat.add(SP.sc_psum(m, dep, c, gg, R, qp), z),
          U32.to_nat(SP.cnt_of(m, dep, c, gg, qp)), SP.count_u32(rq, R), ec))

# ---------------------------------------------------------------------------
# Sub-block 4.2: Disjointness and cross-stage transfer helpers
# ---------------------------------------------------------------------------

def SP.out_range_of_le(+lo: U32, +hi: U32, +idx: U32,
    +hle: {U32.is_le(hi, idx) == True{} : Bool}) ->
  {SP.out_range(lo, hi, idx) == True{} : Bool}:
  Equal.trans(Bool, Bool.or(U32.is_lt(idx, lo), U32.is_le(hi, idx)),
    Bool.or(U32.is_lt(idx, lo), True{}), True{},
    Equal.cong(Bool, Bool, z => Bool.or(U32.is_lt(idx, lo), z), U32.is_le(hi, idx), True{}, hle),
    SP.or_true_r(U32.is_lt(idx, lo)))

# Combined frame disjointness predicate: outside `[dst, dst+n)`, `cnt[dep]`, `ne[dep]`,
# `{pkcell, n3cell, sqcell}`, `off[dep]`, `cur[dep]`, `ent[dep]`.
def SP.part_disj(+dep: U32, +dst: U32, +n: U32, +c: U32, +gg: U32, +idx: U32) -> Bool:
  Bool.and(SP.out_range(dst, U32.add(dst, n), idx),
    Bool.and(SP.cnt_disj(dep, c, gg, idx),
      Bool.and(SP.out_range(S.off_at(dep, c, gg), U32.add(S.off_at(dep, c, gg), 256), idx),
        Bool.and(SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx),
                 SP.out_range(S.ent_at(dep, c, gg), U32.add(S.ent_at(dep, c, gg), 256), idx)))))

def SP.offs_disj_of_out(rem: Nat, +m1: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +idx: U32, +j: Nat, +T: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hT256: {Nat.is_le(T, U32.to_nat(256)) == True{} : Bool},
    +hjr: {Nat.is_le(Nat.add(j, rem), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, T) == True{} : Bool},
    +ho_cnt: {SP.out_range(S.cnt_at(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), 256), idx) == True{} : Bool},
    +ho_off: {SP.out_range(S.off_at(dep, c, gg), U32.add(S.off_at(dep, c, gg), 256), idx) == True{} : Bool},
    +ho_cur: {SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx) == True{} : Bool},
    +ho_ent: {SP.out_range(S.ent_at(dep, c, gg), U32.add(S.ent_at(dep, c, gg), 256), idx) == True{} : Bool}) ->
  {SP.offs_disj(m1, dep, c, gg, idx, rem, j) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +hjlt : {Nat.is_lt(j, T) == True{} : Bool} =
        SP.nat_lt_of_succ_le(j, T,
          NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), T, SP.succ_le_add_succ(j, rp), hjr))
      +rj = EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), j))
      +hr256 = SP.u32_lt_trans(rj, 255, 256, SP.ne_lt_255_at(m1, dep, c, gg, T, j, hlt255, hjlt), {==})
      +hj256_nat = NatProof.Nat.is_lt_le_trans(j, T, U32.to_nat(256), hjlt, hT256)
      +jq = U32.from_nat(j)
      +hjq256 = SP.from_nat_lt_u32(9n, j, 256, {==}, hj256_nat, {==})
      +h1 = SP.not_of_false(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), rj), idx),
              SP.out_range_ne_b(S.cnt_at(dep, c, gg), 256, rj, idx,
                U32.is_lt(idx, S.cnt_at(dep, c, gg)), {==}, ho_cnt,
                SP.cell256_add_nat(G.off_cnt(c, gg), dep, rj, GL.GL.off_cnt_lt(c, gg, hlay), hdep, hr256),
                SP.cell256_add_256_nat(G.off_cnt(c, gg), dep, GL.GL.off_cnt_lt(c, gg, hlay), hdep), hr256))
      +h2 = SP.not_of_false(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx),
              SP.out_range_ne_b(S.off_at(dep, c, gg), 256, jq, idx,
                U32.is_lt(idx, S.off_at(dep, c, gg)), {==}, ho_off,
                SP.cell256_add_nat(G.off_off(c, gg), dep, jq, GL.GL.off_off_lt(c, gg, hlay), hdep, hjq256),
                SP.cell256_add_256_nat(G.off_off(c, gg), dep, GL.GL.off_off_lt(c, gg, hlay), hdep), hjq256))
      +h3 = SP.not_of_false(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx),
              SP.out_range_ne_b(S.ent_at(dep, c, gg), 256, jq, idx,
                U32.is_lt(idx, S.ent_at(dep, c, gg)), {==}, ho_ent,
                SP.cell256_add_nat(G.off_ent(c, gg), dep, jq, GL.GL.off_ent_lt(c, gg, hlay), hdep, hjq256),
                SP.cell256_add_256_nat(G.off_ent(c, gg), dep, GL.GL.off_ent_lt(c, gg, hlay), hdep), hjq256))
      +h4 = SP.not_of_false(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx),
              SP.out_range_ne_b(S.cur_at(dep, c, gg), 256, rj, idx,
                U32.is_lt(idx, S.cur_at(dep, c, gg)), {==}, ho_cur,
                SP.cell256_add_nat(G.off_h1(c, gg), dep, rj, GL.GL.off_h1_lt(c, gg, hlay), hdep, hr256),
                SP.cell256_add_256_nat(G.off_h1(c, gg), dep, GL.GL.off_h1_lt(c, gg, hlay), hdep), hr256))
      +hone : {SP.offs_disj_one(m1, dep, c, gg, idx, j) == True{} : Bool} =
        Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), rj), idx)),
          Bool.and(Bool.not(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx)),
            Bool.and(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx)),
                     Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx)))), h1,
          Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx)),
            Bool.and(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx)),
                     Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx))), h2,
            Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx)),
              Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx)), h3, h4)))
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), T) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(T, Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      Logic.Proof.and_intro(SP.offs_disj_one(m1, dep, c, gg, idx, j),
        SP.offs_disj(m1, dep, c, gg, idx, rp, 1n+j), hone,
        SP.offs_disj_of_out(rp, m1, dep, c, gg, idx, 1n+j, T,
          hlay, hdep, hT256, hjr2, hlt255, ho_cnt, ho_off, ho_cur, ho_ent))

def SP.offs_disj_of_lt_cnt(rem: Nat, +m1: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +idx: U32, +j: Nat, +T: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hT256: {Nat.is_le(T, U32.to_nat(256)) == True{} : Bool},
    +hjr: {Nat.is_le(Nat.add(j, rem), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, T) == True{} : Bool},
    +hlt: {Nat.is_lt(U32.to_nat(idx), U32.to_nat(G.off_cnt(c, gg))) == True{} : Bool}) ->
  {SP.offs_disj(m1, dep, c, gg, idx, rem, j) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +hjlt : {Nat.is_lt(j, T) == True{} : Bool} =
        SP.nat_lt_of_succ_le(j, T,
          NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), T, SP.succ_le_add_succ(j, rp), hjr))
      +rj = EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), j))
      +hr256 = SP.u32_lt_trans(rj, 255, 256, SP.ne_lt_255_at(m1, dep, c, gg, T, j, hlt255, hjlt), {==})
      +hj256_nat = NatProof.Nat.is_lt_le_trans(j, T, U32.to_nat(256), hjlt, hT256)
      +jq = U32.from_nat(j)
      +hjq256 = SP.from_nat_lt_u32(9n, j, 256, {==}, hj256_nat, {==})
      +m_co = GL.GL.le_next(G.off_cnt(c, gg), U32.mul(G.depths(), 256), G.off_off(c, gg), GL.GL.off_cnt_nat(c, gg, hlay))
      +m_oh1 = GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))
      +m_h1h2 = GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay))
      +m_h2e = GL.GL.le_next(G.off_h2(c, gg), U32.mul(G.depths(), 256), G.off_ent(c, gg), GL.GL.off_h2_nat(c, gg, hlay))
      +hc_lo = SP.dfst(
                 {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), rj))) == True{} : Bool},
                 {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), rj)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
                 SP.cnt_bounds(dep, c, gg, rj, hlay, hdep, hr256))
      +ho_lo = SP.dfst(
                 {Nat.is_le(U32.to_nat(G.off_off(c, gg)), U32.to_nat(U32.add(S.off_at(dep, c, gg), jq))) == True{} : Bool},
                 {Nat.is_lt(U32.to_nat(U32.add(S.off_at(dep, c, gg), jq)), U32.to_nat(G.off_h1(c, gg))) == True{} : Bool},
                 SP.off_bounds(dep, c, gg, jq, hlay, hdep, hjq256))
      +he_lo = SP.dfst(
                 {Nat.is_le(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(U32.add(S.ent_at(dep, c, gg), jq))) == True{} : Bool},
                 {Nat.is_lt(U32.to_nat(U32.add(S.ent_at(dep, c, gg), jq)), U32.to_nat(G.off_plb(c, gg))) == True{} : Bool},
                 SP.ent_bounds(dep, c, gg, jq, hlay, hdep, hjq256))
      +hu_lo = SP.dfst(
                 {Nat.is_le(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), rj))) == True{} : Bool},
                 {Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), rj)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool},
                 SP.cur_bounds(dep, c, gg, rj, hlay, hdep, hr256))
      +h1 = SP.not_of_false(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), rj), idx),
              SP.ne_of_le_gt(U32.add(S.cnt_at(dep, c, gg), rj), U32.to_nat(G.off_cnt(c, gg)), idx, hlt, hc_lo))
      +h2 = SP.not_of_false(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx),
              SP.ne_of_le_gt(U32.add(S.off_at(dep, c, gg), jq), U32.to_nat(G.off_cnt(c, gg)), idx, hlt,
                NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_off(c, gg)),
                  U32.to_nat(U32.add(S.off_at(dep, c, gg), jq)), m_co, ho_lo)))
      +m_ce = NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_h2(c, gg)),
                U32.to_nat(G.off_ent(c, gg)),
                NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_h1(c, gg)),
                  U32.to_nat(G.off_h2(c, gg)),
                  NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_off(c, gg)),
                    U32.to_nat(G.off_h1(c, gg)), m_co, m_oh1), m_h1h2), m_h2e)
      +h3 = SP.not_of_false(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx),
              SP.ne_of_le_gt(U32.add(S.ent_at(dep, c, gg), jq), U32.to_nat(G.off_cnt(c, gg)), idx, hlt,
                NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_ent(c, gg)),
                  U32.to_nat(U32.add(S.ent_at(dep, c, gg), jq)), m_ce, he_lo)))
      +h4 = SP.not_of_false(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx),
              SP.ne_of_le_gt(U32.add(S.cur_at(dep, c, gg), rj), U32.to_nat(G.off_cnt(c, gg)), idx, hlt,
                NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_h1(c, gg)),
                  U32.to_nat(U32.add(S.cur_at(dep, c, gg), rj)),
                  NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_off(c, gg)),
                    U32.to_nat(G.off_h1(c, gg)), m_co, m_oh1), hu_lo)))
      +hone : {SP.offs_disj_one(m1, dep, c, gg, idx, j) == True{} : Bool} =
        Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), rj), idx)),
          Bool.and(Bool.not(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx)),
            Bool.and(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx)),
                     Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx)))), h1,
          Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx)),
            Bool.and(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx)),
                     Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx))), h2,
            Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx)),
              Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx)), h3, h4)))
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), T) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(T, Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      Logic.Proof.and_intro(SP.offs_disj_one(m1, dep, c, gg, idx, j),
        SP.offs_disj(m1, dep, c, gg, idx, rp, 1n+j), hone,
        SP.offs_disj_of_lt_cnt(rp, m1, dep, c, gg, idx, 1n+j, T, hlay, hdep, hT256, hjr2, hlt255, hlt))

def SP.offs_disj_ne_cell(rem: Nat, +m1: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +k: U32, +j: Nat, +T: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool},
    +hT256: {Nat.is_le(T, U32.to_nat(256)) == True{} : Bool},
    +hjr: {Nat.is_le(Nat.add(j, rem), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, T) == True{} : Bool}) ->
  {SP.offs_disj(m1, dep, c, gg, U32.add(S.ne_at(dep, c, gg), k), rem, j) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +hjlt = SP.nat_lt_of_succ_le(j, T,
                NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), T, SP.succ_le_add_succ(j, rp), hjr))
      +rj = EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), j))
      +hr256 = SP.u32_lt_trans(rj, 255, 256, SP.ne_lt_255_at(m1, dep, c, gg, T, j, hlt255, hjlt), {==})
      +hj256_nat = NatProof.Nat.is_lt_le_trans(j, T, U32.to_nat(256), hjlt, hT256)
      +jq = U32.from_nat(j)
      +hjq256 = SP.from_nat_lt_u32(9n, j, 256, {==}, hj256_nat, {==})
      +idx = U32.add(S.ne_at(dep, c, gg), k)
      +h1 = SP.not_of_false(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), rj), idx),
              SP.cnt_ne_ne(dep, c, gg, rj, k, hlay, hdep, hr256, hk))
      +h2 = SP.not_of_false(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx),
              SP.off_ne_ne(dep, c, gg, jq, k, hlay, hdep, hjq256, hk))
      +h3 = SP.not_of_false(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx),
              SP.u32_is_eq_sym(idx, U32.add(S.ent_at(dep, c, gg), jq),
                SP.ne_ne_ent(dep, c, gg, k, jq, hlay, hdep, hk, hjq256)))
      +h4 = SP.not_of_false(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx),
              SP.cur_ne_ne(dep, c, gg, rj, k, hlay, hdep, hr256, hk))
      +hone : {SP.offs_disj_one(m1, dep, c, gg, idx, j) == True{} : Bool} =
        Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), rj), idx)),
          Bool.and(Bool.not(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx)),
            Bool.and(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx)),
                     Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx)))), h1,
          Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx)),
            Bool.and(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx)),
                     Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx))), h2,
            Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx)),
              Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx)), h3, h4)))
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), T) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(T, Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      Logic.Proof.and_intro(SP.offs_disj_one(m1, dep, c, gg, idx, j),
        SP.offs_disj(m1, dep, c, gg, idx, rp, 1n+j), hone,
        SP.offs_disj_ne_cell(rp, m1, dep, c, gg, k, 1n+j, T, hlay, hdep, hk, hT256, hjr2, hlt255))

def SP.offs_disj_cnt_outside(rem: Nat, +m1: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +r: U32, +j: Nat, +T: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hT256: {Nat.is_le(T, U32.to_nat(256)) == True{} : Bool},
    +hjr: {Nat.is_le(Nat.add(j, rem), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, T) == True{} : Bool},
    +hnm: {SP.ne_has_range(m1, dep, c, gg, r, rem, j) == False{} : Bool}) ->
  {SP.offs_disj(m1, dep, c, gg, U32.add(S.cnt_at(dep, c, gg), r), rem, j) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +hjlt = SP.nat_lt_of_succ_le(j, T,
                NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), T, SP.succ_le_add_succ(j, rp), hjr))
      +rj = EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), j))
      +hr256 = SP.u32_lt_trans(rj, 255, 256, SP.ne_lt_255_at(m1, dep, c, gg, T, j, hlt255, hjlt), {==})
      +hj256_nat = NatProof.Nat.is_lt_le_trans(j, T, U32.to_nat(256), hjlt, hT256)
      +jq = U32.from_nat(j)
      +hjq256 = SP.from_nat_lt_u32(9n, j, 256, {==}, hj256_nat, {==})
      +hne_rj = SP.or_false_l(U32.is_eq(rj, r), SP.ne_has_range(m1, dep, c, gg, r, rp, 1n+j), hnm)
      +hnm_r = SP.or_false_rr(U32.is_eq(rj, r), SP.ne_has_range(m1, dep, c, gg, r, rp, 1n+j), hnm)
      +idx = U32.add(S.cnt_at(dep, c, gg), r)
      +h1 = SP.not_of_false(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), rj), idx),
              SP.cell256_ne_of_ne(G.off_cnt(c, gg), dep, rj, r,
                GL.GL.off_cnt_lt(c, gg, hlay), hdep, hr256, hr, hne_rj))
      +h2 = SP.not_of_false(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx),
              SP.u32_is_eq_sym(idx, U32.add(S.off_at(dep, c, gg), jq),
                SP.cnt_ne_off(dep, c, gg, r, jq, hlay, hdep, hr, hjq256)))
      +h3 = SP.not_of_false(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx),
              SP.u32_is_eq_sym(idx, U32.add(S.ent_at(dep, c, gg), jq),
                SP.cnt_ne_ent(dep, c, gg, r, jq, hlay, hdep, hr, hjq256)))
      +h4 = SP.not_of_false(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx),
              SP.u32_is_eq_sym(idx, U32.add(S.cur_at(dep, c, gg), rj),
                SP.cnt_ne_cur(dep, c, gg, r, rj, hlay, hdep, hr, hr256)))
      +hone : {SP.offs_disj_one(m1, dep, c, gg, idx, j) == True{} : Bool} =
        Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), rj), idx)),
          Bool.and(Bool.not(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx)),
            Bool.and(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx)),
                     Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx)))), h1,
          Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), idx)),
            Bool.and(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx)),
                     Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx))), h2,
            Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), idx)),
              Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), idx)), h3, h4)))
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), T) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(T, Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      Logic.Proof.and_intro(SP.offs_disj_one(m1, dep, c, gg, idx, j),
        SP.offs_disj(m1, dep, c, gg, idx, rp, 1n+j), hone,
        SP.offs_disj_cnt_outside(rp, m1, dep, c, gg, r, 1n+j, T,
          hlay, hdep, hr, hT256, hjr2, hlt255, hnm_r))

def SP.ne_has_range_255_false(rem: Nat, +m1: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: Nat, +T: Nat,
    +hjr: {Nat.is_le(Nat.add(j, rem), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, T) == True{} : Bool}) ->
  {SP.ne_has_range(m1, dep, c, gg, 255, rem, j) == False{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +hjlt = SP.nat_lt_of_succ_le(j, T,
                NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), T, SP.succ_le_add_succ(j, rp), hjr))
      +rj = EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), j))
      +hne = GL.GL.ne_idx(rj, 255, SP.nat_lt_of_u32(rj, 255, SP.ne_lt_255_at(m1, dep, c, gg, T, j, hlt255, hjlt)))
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), T) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(T, Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      +ih = SP.ne_has_range_255_false(rp, m1, dep, c, gg, 1n+j, T, hjr2, hlt255)
      Equal.trans(Bool, Bool.or(U32.is_eq(rj, 255), SP.ne_has_range(m1, dep, c, gg, 255, rp, 1n+j)),
        Bool.or(False{}, SP.ne_has_range(m1, dep, c, gg, 255, rp, 1n+j)), False{},
        Equal.cong(Bool, Bool, z => Bool.or(z, SP.ne_has_range(m1, dep, c, gg, 255, rp, 1n+j)),
          U32.is_eq(rj, 255), False{}, hne), ih)

def SP.offs_disj_pkcell(rem: Nat, +m1: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +j: Nat, +T: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hT256: {Nat.is_le(T, U32.to_nat(256)) == True{} : Bool},
    +hjr: {Nat.is_le(Nat.add(j, rem), T) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, T) == True{} : Bool}) ->
  {SP.offs_disj(m1, dep, c, gg, S.pkcell(c, gg), rem, j) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +hjlt = SP.nat_lt_of_succ_le(j, T,
                NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), T, SP.succ_le_add_succ(j, rp), hjr))
      +rj = EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), j))
      +hr256 = SP.u32_lt_trans(rj, 255, 256, SP.ne_lt_255_at(m1, dep, c, gg, T, j, hlt255, hjlt), {==})
      +hj256_nat = NatProof.Nat.is_lt_le_trans(j, T, U32.to_nat(256), hjlt, hT256)
      +jq = U32.from_nat(j)
      +hjq256 = SP.from_nat_lt_u32(9n, j, 256, {==}, hj256_nat, {==})
      +pk = S.pkcell(c, gg)
      +hpk_lo = SP.dfst(
                  {Nat.is_le(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(pk)) == True{} : Bool},
                  {Nat.is_lt(U32.to_nat(pk), U32.to_nat(G.off_prof(c, gg))) == True{} : Bool},
                  SP.qgen600_bounds(c, gg, 0, hlay, {==}))
      +he_hi = SP.dsnd(
                 {Nat.is_le(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(U32.add(S.ent_at(dep, c, gg), jq))) == True{} : Bool},
                 {Nat.is_lt(U32.to_nat(U32.add(S.ent_at(dep, c, gg), jq)), U32.to_nat(G.off_plb(c, gg))) == True{} : Bool},
                 SP.ent_bounds(dep, c, gg, jq, hlay, hdep, hjq256))
      +m_plb_q = SP.off_ent_le_qgen(c, gg, hlay)
      +m_eq = NatProof.Nat.is_le_trans(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(G.off_plb(c, gg)),
                U32.to_nat(G.off_qgen(c, gg)),
                GL.GL.le_next(G.off_ent(c, gg), U32.mul(G.depths(), G.entn()), G.off_plb(c, gg), GL.GL.off_ent_nat(c, gg, hlay)),
                m_plb_q)
      +m_oh1 = GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))
      +m_h1h2 = GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay))
      +m_h2e = GL.GL.le_next(G.off_h2(c, gg), U32.mul(G.depths(), 256), G.off_ent(c, gg), GL.GL.off_h2_nat(c, gg, hlay))
      +m_oe = NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h2(c, gg)),
                U32.to_nat(G.off_ent(c, gg)),
                NatProof.Nat.is_le_trans(U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h1(c, gg)),
                  U32.to_nat(G.off_h2(c, gg)), m_oh1, m_h1h2), m_h2e)
      +hc_hi = SP.dsnd(
                 {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), rj))) == True{} : Bool},
                 {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), rj)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool},
                 SP.cnt_bounds(dep, c, gg, rj, hlay, hdep, hr256))
      +ho_hi = SP.dsnd(
                 {Nat.is_le(U32.to_nat(G.off_off(c, gg)), U32.to_nat(U32.add(S.off_at(dep, c, gg), jq))) == True{} : Bool},
                 {Nat.is_lt(U32.to_nat(U32.add(S.off_at(dep, c, gg), jq)), U32.to_nat(G.off_h1(c, gg))) == True{} : Bool},
                 SP.off_bounds(dep, c, gg, jq, hlay, hdep, hjq256))
      +hu_hi = SP.dsnd(
                 {Nat.is_le(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), rj))) == True{} : Bool},
                 {Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), rj)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool},
                 SP.cur_bounds(dep, c, gg, rj, hlay, hdep, hr256))
      +h1 = SP.not_of_false(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), rj), pk),
              SP.ne_of_lt_le(U32.add(S.cnt_at(dep, c, gg), rj), U32.to_nat(G.off_qgen(c, gg)), pk,
                NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), rj)),
                  U32.to_nat(G.off_ent(c, gg)), U32.to_nat(G.off_qgen(c, gg)),
                  NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), rj)),
                    U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_ent(c, gg)), hc_hi, m_oe), m_eq), hpk_lo))
      +h2 = SP.not_of_false(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), pk),
              SP.ne_of_lt_le(U32.add(S.off_at(dep, c, gg), jq), U32.to_nat(G.off_qgen(c, gg)), pk,
                NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.off_at(dep, c, gg), jq)),
                  U32.to_nat(G.off_ent(c, gg)), U32.to_nat(G.off_qgen(c, gg)),
                  NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.off_at(dep, c, gg), jq)),
                    U32.to_nat(G.off_h1(c, gg)), U32.to_nat(G.off_ent(c, gg)), ho_hi,
                    NatProof.Nat.is_le_trans(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(G.off_h2(c, gg)),
                      U32.to_nat(G.off_ent(c, gg)), m_h1h2, m_h2e)), m_eq), hpk_lo))
      +h3 = SP.not_of_false(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), pk),
              SP.ne_of_lt_le(U32.add(S.ent_at(dep, c, gg), jq), U32.to_nat(G.off_qgen(c, gg)), pk,
                NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.ent_at(dep, c, gg), jq)),
                  U32.to_nat(G.off_plb(c, gg)), U32.to_nat(G.off_qgen(c, gg)), he_hi, m_plb_q), hpk_lo))
      +h4 = SP.not_of_false(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), pk),
              SP.ne_of_lt_le(U32.add(S.cur_at(dep, c, gg), rj), U32.to_nat(G.off_qgen(c, gg)), pk,
                NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.cur_at(dep, c, gg), rj)),
                  U32.to_nat(G.off_ent(c, gg)), U32.to_nat(G.off_qgen(c, gg)),
                  NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.cur_at(dep, c, gg), rj)),
                    U32.to_nat(G.off_h2(c, gg)), U32.to_nat(G.off_ent(c, gg)), hu_hi, m_h2e), m_eq), hpk_lo))
      +hone : {SP.offs_disj_one(m1, dep, c, gg, pk, j) == True{} : Bool} =
        Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.cnt_at(dep, c, gg), rj), pk)),
          Bool.and(Bool.not(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), pk)),
            Bool.and(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), pk)),
                     Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), pk)))), h1,
          Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.off_at(dep, c, gg), jq), pk)),
            Bool.and(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), pk)),
                     Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), pk))), h2,
            Logic.Proof.and_intro(Bool.not(U32.is_eq(U32.add(S.ent_at(dep, c, gg), jq), pk)),
              Bool.not(U32.is_eq(U32.add(S.cur_at(dep, c, gg), rj), pk)), h3, h4)))
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), T) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(T, Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      Logic.Proof.and_intro(SP.offs_disj_one(m1, dep, c, gg, pk, j),
        SP.offs_disj(m1, dep, c, gg, pk, rp, 1n+j), hone,
        SP.offs_disj_pkcell(rp, m1, dep, c, gg, 1n+j, T, hlay, hdep, hT256, hjr2, hlt255))

# Helpers showing `cnt`, `off`, `ne`, `ent`, `pkcell` satisfy `SP.sc_disj`.
def SP.sc_disj_of_bounds_lt_cur(+dep: U32, +dst: U32, +n: U32, +c: U32, +gg: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hlo: {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(idx)) == True{} : Bool},
    +hhi: {Nat.is_lt(U32.to_nat(idx), U32.to_nat(G.off_h1(c, gg))) == True{} : Bool}) ->
  {SP.sc_disj(dep, dst, n, c, gg, idx) == True{} : Bool}:
  +ho1 = SP.out_range_of_le(dst, U32.add(dst, n), idx,
           SP.u32_le_of_nat(U32.add(dst, n), idx,
             NatProof.Nat.is_le_trans(U32.to_nat(U32.add(dst, n)), U32.to_nat(G.off_cnt(c, gg)),
               U32.to_nat(idx), SP.nat_le_of_u32(U32.add(dst, n), G.off_cnt(c, gg), hdst_hi), hlo)))
  +hcur_lo = SP.dfst(
               {Nat.is_le(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), 0))) == True{} : Bool},
               {Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), 0)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool},
               SP.cur_bounds(dep, c, gg, 0, hlay, hdep, {==}))
  +ho2 = SP.out_range_of_lt(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx,
           SP.u32_lt_of_nat(idx, S.cur_at(dep, c, gg),
             NatProof.Nat.is_lt_le_trans(U32.to_nat(idx), U32.to_nat(G.off_h1(c, gg)),
               U32.to_nat(S.cur_at(dep, c, gg)), hhi,
               NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_h1(c, gg)),
                 U32.to_nat(U32.add(S.cur_at(dep, c, gg), 0)), U32.to_nat(S.cur_at(dep, c, gg)),
                 Equal.cong(U32, Nat, z => U32.to_nat(z), U32.add(S.cur_at(dep, c, gg), 0),
                   S.cur_at(dep, c, gg), SP.u32_add_zero_r(S.cur_at(dep, c, gg))), hcur_lo))))
  Logic.Proof.and_intro(
    SP.out_range(dst, U32.add(dst, n), idx),
    SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx), ho1, ho2)

def SP.sc_disj_of_ge_h2(+dep: U32, +dst: U32, +n: U32, +c: U32, +gg: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hlo: {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(idx)) == True{} : Bool}) ->
  {SP.sc_disj(dep, dst, n, c, gg, idx) == True{} : Bool}:
  +m_co = GL.GL.le_next(G.off_cnt(c, gg), U32.mul(G.depths(), 256), G.off_off(c, gg), GL.GL.off_cnt_nat(c, gg, hlay))
  +m_oh1 = GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))
  +m_h1h2 = GL.GL.le_next(G.off_h1(c, gg), U32.mul(G.depths(), 256), G.off_h2(c, gg), GL.GL.off_h1_nat(c, gg, hlay))
  +m_ch2 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_h1(c, gg)),
             U32.to_nat(G.off_h2(c, gg)),
             NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_off(c, gg)),
               U32.to_nat(G.off_h1(c, gg)), m_co, m_oh1), m_h1h2)
  +ho1 = SP.out_range_of_le(dst, U32.add(dst, n), idx,
           SP.u32_le_of_nat(U32.add(dst, n), idx,
             NatProof.Nat.is_le_trans(U32.to_nat(U32.add(dst, n)), U32.to_nat(G.off_h2(c, gg)), U32.to_nat(idx),
               NatProof.Nat.is_le_trans(U32.to_nat(U32.add(dst, n)), U32.to_nat(G.off_cnt(c, gg)),
                 U32.to_nat(G.off_h2(c, gg)),
                 SP.nat_le_of_u32(U32.add(dst, n), G.off_cnt(c, gg), hdst_hi), m_ch2), hlo)))
  +hcur255 = SP.dsnd(
               {Nat.is_le(U32.to_nat(G.off_h1(c, gg)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), 255))) == True{} : Bool},
               {Nat.is_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), 255)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool},
               SP.cur_bounds(dep, c, gg, 255, hlay, hdep, {==}))
  +e256 : {U32.to_nat(U32.add(S.cur_at(dep, c, gg), 256))
           == 1n+U32.to_nat(U32.add(S.cur_at(dep, c, gg), 255)) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(S.cur_at(dep, c, gg), 256)),
      Nat.add(U32.to_nat(S.cur_at(dep, c, gg)), U32.to_nat(256)),
      1n+U32.to_nat(U32.add(S.cur_at(dep, c, gg), 255)),
      SP.cell256_add_256_nat(G.off_h1(c, gg), dep, GL.GL.off_h1_lt(c, gg, hlay), hdep),
      Equal.trans(Nat, Nat.add(U32.to_nat(S.cur_at(dep, c, gg)), U32.to_nat(256)),
        1n+Nat.add(U32.to_nat(S.cur_at(dep, c, gg)), U32.to_nat(255)),
        1n+U32.to_nat(U32.add(S.cur_at(dep, c, gg), 255)),
        NatProof.NatPrf.add_succ(U32.to_nat(S.cur_at(dep, c, gg)), U32.to_nat(255)),
        Equal.cong(Nat, Nat, z => 1n+z,
          Nat.add(U32.to_nat(S.cur_at(dep, c, gg)), U32.to_nat(255)),
          U32.to_nat(U32.add(S.cur_at(dep, c, gg), 255)),
          Equal.sym(Nat, U32.to_nat(U32.add(S.cur_at(dep, c, gg), 255)),
            Nat.add(U32.to_nat(S.cur_at(dep, c, gg)), U32.to_nat(255)),
            SP.cell256_add_nat(G.off_h1(c, gg), dep, 255, GL.GL.off_h1_lt(c, gg, hlay), hdep, {==})))))
  +h256_le : {Nat.is_le(U32.to_nat(U32.add(S.cur_at(dep, c, gg), 256)), U32.to_nat(G.off_h2(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(U32.to_nat(G.off_h2(c, gg)),
      1n+U32.to_nat(U32.add(S.cur_at(dep, c, gg), 255)), U32.to_nat(U32.add(S.cur_at(dep, c, gg), 256)),
      Equal.sym(Nat, U32.to_nat(U32.add(S.cur_at(dep, c, gg), 256)),
        1n+U32.to_nat(U32.add(S.cur_at(dep, c, gg), 255)), e256),
      SP.nat_succ_le_of_lt(U32.to_nat(U32.add(S.cur_at(dep, c, gg), 255)), U32.to_nat(G.off_h2(c, gg)), hcur255))
  +ho2 = SP.out_range_of_le(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx,
           SP.u32_le_of_nat(U32.add(S.cur_at(dep, c, gg), 256), idx,
             NatProof.Nat.is_le_trans(U32.to_nat(U32.add(S.cur_at(dep, c, gg), 256)),
               U32.to_nat(G.off_h2(c, gg)), U32.to_nat(idx), h256_le, hlo)))
  Logic.Proof.and_intro(
    SP.out_range(dst, U32.add(dst, n), idx),
    SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx), ho1, ho2)

def SP.sc_disj_cnt_cell(+dep: U32, +dst: U32, +n: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  {SP.sc_disj(dep, dst, n, c, gg, U32.add(S.cnt_at(dep, c, gg), k)) == True{} : Bool}:
  +cb = SP.cnt_bounds(dep, c, gg, k, hlay, hdep, hk)
  +hlo = SP.dfst(
           {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k))) == True{} : Bool},
           {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool}, cb)
  +hhi = SP.dsnd(
           {Nat.is_le(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k))) == True{} : Bool},
           {Nat.is_lt(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k)), U32.to_nat(G.off_off(c, gg))) == True{} : Bool}, cb)
  SP.sc_disj_of_bounds_lt_cur(dep, dst, n, c, gg, U32.add(S.cnt_at(dep, c, gg), k),
    hlay, hdep, hdst_hi, hlo,
    NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(S.cnt_at(dep, c, gg), k)),
      U32.to_nat(G.off_off(c, gg)), U32.to_nat(G.off_h1(c, gg)), hhi,
      GL.GL.le_next(G.off_off(c, gg), U32.mul(G.depths(), 256), G.off_h1(c, gg), GL.GL.off_off_nat(c, gg, hlay))))

def SP.sc_disj_off_cell(+dep: U32, +dst: U32, +n: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  {SP.sc_disj(dep, dst, n, c, gg, U32.add(S.off_at(dep, c, gg), k)) == True{} : Bool}:
  +ob = SP.off_bounds(dep, c, gg, k, hlay, hdep, hk)
  +hlo = SP.dfst(
           {Nat.is_le(U32.to_nat(G.off_off(c, gg)), U32.to_nat(U32.add(S.off_at(dep, c, gg), k))) == True{} : Bool},
           {Nat.is_lt(U32.to_nat(U32.add(S.off_at(dep, c, gg), k)), U32.to_nat(G.off_h1(c, gg))) == True{} : Bool}, ob)
  +hhi = SP.dsnd(
           {Nat.is_le(U32.to_nat(G.off_off(c, gg)), U32.to_nat(U32.add(S.off_at(dep, c, gg), k))) == True{} : Bool},
           {Nat.is_lt(U32.to_nat(U32.add(S.off_at(dep, c, gg), k)), U32.to_nat(G.off_h1(c, gg))) == True{} : Bool}, ob)
  SP.sc_disj_of_bounds_lt_cur(dep, dst, n, c, gg, U32.add(S.off_at(dep, c, gg), k),
    hlay, hdep, hdst_hi,
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_cnt(c, gg)), U32.to_nat(G.off_off(c, gg)),
      U32.to_nat(U32.add(S.off_at(dep, c, gg), k)),
      GL.GL.le_next(G.off_cnt(c, gg), U32.mul(G.depths(), 256), G.off_off(c, gg), GL.GL.off_cnt_nat(c, gg, hlay)), hlo),
    hhi)

def SP.sc_disj_ne_cell(+dep: U32, +dst: U32, +n: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  {SP.sc_disj(dep, dst, n, c, gg, U32.add(S.ne_at(dep, c, gg), k)) == True{} : Bool}:
  SP.sc_disj_of_ge_h2(dep, dst, n, c, gg, U32.add(S.ne_at(dep, c, gg), k), hlay, hdep, hdst_hi,
    SP.dfst(
      {Nat.is_le(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(U32.add(S.ne_at(dep, c, gg), k))) == True{} : Bool},
      {Nat.is_lt(U32.to_nat(U32.add(S.ne_at(dep, c, gg), k)), U32.to_nat(G.off_ent(c, gg))) == True{} : Bool},
      SP.ne_bounds(dep, c, gg, k, hlay, hdep, hk)))

def SP.sc_disj_ent_cell(+dep: U32, +dst: U32, +n: U32, +c: U32, +gg: U32, +k: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hk: {U32.is_lt(k, 256) == True{} : Bool}) ->
  {SP.sc_disj(dep, dst, n, c, gg, U32.add(S.ent_at(dep, c, gg), k)) == True{} : Bool}:
  SP.sc_disj_of_ge_h2(dep, dst, n, c, gg, U32.add(S.ent_at(dep, c, gg), k), hlay, hdep, hdst_hi,
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(G.off_ent(c, gg)),
      U32.to_nat(U32.add(S.ent_at(dep, c, gg), k)),
      GL.GL.le_next(G.off_h2(c, gg), U32.mul(G.depths(), 256), G.off_ent(c, gg), GL.GL.off_h2_nat(c, gg, hlay)),
      SP.dfst(
        {Nat.is_le(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(U32.add(S.ent_at(dep, c, gg), k))) == True{} : Bool},
        {Nat.is_lt(U32.to_nat(U32.add(S.ent_at(dep, c, gg), k)), U32.to_nat(G.off_plb(c, gg))) == True{} : Bool},
        SP.ent_bounds(dep, c, gg, k, hlay, hdep, hk))))

def SP.sc_disj_pkcell(+dep: U32, +dst: U32, +n: U32, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool}) ->
  {SP.sc_disj(dep, dst, n, c, gg, S.pkcell(c, gg)) == True{} : Bool}:
  +m_eq = NatProof.Nat.is_le_trans(U32.to_nat(G.off_ent(c, gg)), U32.to_nat(G.off_plb(c, gg)),
            U32.to_nat(G.off_qgen(c, gg)),
            GL.GL.le_next(G.off_ent(c, gg), U32.mul(G.depths(), G.entn()), G.off_plb(c, gg), GL.GL.off_ent_nat(c, gg, hlay)),
            SP.off_ent_le_qgen(c, gg, hlay))
  SP.sc_disj_of_ge_h2(dep, dst, n, c, gg, S.pkcell(c, gg), hlay, hdep, hdst_hi,
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(G.off_qgen(c, gg)),
      U32.to_nat(S.pkcell(c, gg)),
      NatProof.Nat.is_le_trans(U32.to_nat(G.off_h2(c, gg)), U32.to_nat(G.off_ent(c, gg)),
        U32.to_nat(G.off_qgen(c, gg)),
        GL.GL.le_next(G.off_h2(c, gg), U32.mul(G.depths(), 256), G.off_ent(c, gg), GL.GL.off_h2_nat(c, gg, hlay)),
        m_eq),
      SP.dfst(
        {Nat.is_le(U32.to_nat(G.off_qgen(c, gg)), U32.to_nat(S.pkcell(c, gg))) == True{} : Bool},
        {Nat.is_lt(U32.to_nat(S.pkcell(c, gg)), U32.to_nat(G.off_prof(c, gg))) == True{} : Bool},
        SP.qgen600_bounds(c, gg, 0, hlay, {==}))))

# Transferring `SP.cells(m, sb, N)`, `SP.map_fb`, `SP.filter_fb`, `SP.cells(m, ne_at, k)`,
# `SP.sc_psum`, `SP.ne_lt_255`, `SP.ne_nodup`, `SP.sc_cur_init`, and `SP.cnt_inv` across stages.

def SP.cells_sb_eq_cnt(rem: Nat, +d: Nat, +m0: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +c: U32, +gg: U32, +j: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hjr: {Nat.is_le(Nat.add(j, rem), U32.to_nat(n)) == True{} : Bool}) ->
  {SP.cells_from(SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), sb, rem, j)
   == SP.cells_from(m0, sb, rem, j) : +List<U32>}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +m1 = SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0)
      +hjlt = SP.nat_lt_of_succ_le(j, U32.to_nat(n),
                NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), U32.to_nat(n), SP.succ_le_add_succ(j, rp), hjr))
      +idx = EP.EP.at(sb, j)
      +hlt = SP.sb_at_lt_cnt(c, gg, sb, n, j, hlay, hc, hnle, hsb_lo, hsb_hi, hjlt)
      +efr = SP.dsnd(
               SP.CntPost(m0, m1, g, sb, n, dep, c, gg),
               {EV.EV.vget(m1, idx) == EV.EV.vget(m0, idx) : U32},
               SP.cntv_run_spec(d, m0, g, sb, n, dep, c, gg, idx,
                 hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
                 hids, hfb, hinv, hd,
                 SP.zf_of_lt_cnt(d, c, gg, idx, hlay, hdlt, hfit, hlt),
                 SP.cnt_disj_of_lt_cnt(dep, c, gg, idx, hlay, hdep, hlt)))
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), U32.to_nat(n)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(U32.to_nat(n), Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      +ih = SP.cells_sb_eq_cnt(rp, d, m0, g, sb, n, dep, c, gg, 1n+j,
              hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
              hids, hfb, hinv, hd, hjr2)
      Equal.trans(+List<U32>,
        EV.EV.vget(m1, idx) <> SP.cells_from(m1, sb, rp, 1n+j),
        EV.EV.vget(m0, idx) <> SP.cells_from(m1, sb, rp, 1n+j),
        EV.EV.vget(m0, idx) <> SP.cells_from(m0, sb, rp, 1n+j),
        Equal.cong(U32, +List<U32>, z => z <> SP.cells_from(m1, sb, rp, 1n+j),
          EV.EV.vget(m1, idx), EV.EV.vget(m0, idx), efr),
        Equal.cong(+List<U32>, +List<U32>, z => EV.EV.vget(m0, idx) <> z,
          SP.cells_from(m1, sb, rp, 1n+j), SP.cells_from(m0, sb, rp, 1n+j), ih))

def SP.cells_sb_eq_offs(rem: Nat, +d: Nat, +t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +sb: U32, +n: U32, +m1: EV.EV.Tr, +j: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hd1: EV.EV.TDepth(d, m1),
    +hjr: {Nat.is_le(Nat.add(j, rem), U32.to_nat(n)) == True{} : Bool}) ->
  {SP.cells_from(SP.offsv_run(t, dep, dst, c, gg, m1), sb, rem, j)
   == SP.cells_from(m1, sb, rem, j) : +List<U32>}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +m2 = SP.offsv_run(t, dep, dst, c, gg, m1)
      +hjlt = SP.nat_lt_of_succ_le(j, U32.to_nat(n),
                NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), U32.to_nat(n), SP.succ_le_add_succ(j, rp), hjr))
      +idx = EP.EP.at(sb, j)
      +hlt = SP.sb_at_lt_cnt(c, gg, sb, n, j, hlay, hc, hnle, hsb_lo, hsb_hi, hjlt)
      +hT256 = NatProof.Nat.is_le_of_lt(U32.to_nat(t), U32.to_nat(256), SP.nat_lt_of_u32(t, 256, ht256))
      +efr = SP.offsv_run_frame(d, t, dep, dst, c, gg, m1, idx,
               hlay, hdlt, hfit, hdep, htpos, ht256, hlt255, hnd, hd1,
               SP.zf_of_lt_cnt(d, c, gg, idx, hlay, hdlt, hfit, hlt),
               SP.offs_disj_of_lt_cnt(U32.to_nat(t), m1, dep, c, gg, idx, 0n, U32.to_nat(t),
                 hlay, hdep, hT256, NatProof.Nat.is_le_refl(U32.to_nat(t)), hlt255, hlt))
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), U32.to_nat(n)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(U32.to_nat(n), Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      +ih = SP.cells_sb_eq_offs(rp, d, t, dep, dst, c, gg, sb, n, m1, 1n+j,
              hlay, hdlt, hfit, hdep, hc, hnle, hsb_lo, hsb_hi, htpos, ht256, hlt255, hnd, hd1, hjr2)
      Equal.trans(+List<U32>,
        EV.EV.vget(m2, idx) <> SP.cells_from(m2, sb, rp, 1n+j),
        EV.EV.vget(m1, idx) <> SP.cells_from(m2, sb, rp, 1n+j),
        EV.EV.vget(m1, idx) <> SP.cells_from(m1, sb, rp, 1n+j),
        Equal.cong(U32, +List<U32>, z => z <> SP.cells_from(m2, sb, rp, 1n+j),
          EV.EV.vget(m2, idx), EV.EV.vget(m1, idx), efr),
        Equal.cong(+List<U32>, +List<U32>, z => EV.EV.vget(m1, idx) <> z,
          SP.cells_from(m2, sb, rp, 1n+j), SP.cells_from(m1, sb, rp, 1n+j), ih))

def SP.fb_at_eq_cnt(+d: Nat, +m0: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +c: U32, +gg: U32, +x: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hx: {U32.is_lt(x, c) == True{} : Bool}) ->
  {SP.fb_at(SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), c, g, x) == SP.fb_at(m0, c, g, x) : U32}:
  +m1 = SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0)
  +wid = U32.shrn(U32.add(U32.mul(g, c), x), 2n)
  +hlt = NatProof.Nat.is_lt_le_trans(U32.to_nat(wid), U32.to_nat(G.off_z1(c, gg)),
           U32.to_nat(G.off_cnt(c, gg)),
           SP.fb_wid_lt_z1(c, gg, g, x, hlay, hc, hgg, hg, hx), SP.off_z1_le_cnt(c, gg, hlay))
  +ew = SP.dsnd(
          SP.CntPost(m0, m1, g, sb, n, dep, c, gg),
          {EV.EV.vget(m1, wid) == EV.EV.vget(m0, wid) : U32},
          SP.cntv_run_spec(d, m0, g, sb, n, dep, c, gg, wid,
            hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
            hids, hfb, hinv, hd,
            SP.zf_of_lt_cnt(d, c, gg, wid, hlay, hdlt, hfit, hlt),
            SP.cnt_disj_of_lt_cnt(dep, c, gg, wid, hlay, hdep, hlt)))
  SP.fb_at_eq_of_word_eq(m0, m1, c, g, x, ew)

def SP.fb_at_eq_offs(+d: Nat, +t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32, +g: U32,
    +m1: EV.EV.Tr, +x: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hd1: EV.EV.TDepth(d, m1),
    +hx: {U32.is_lt(x, c) == True{} : Bool}) ->
  {SP.fb_at(SP.offsv_run(t, dep, dst, c, gg, m1), c, g, x) == SP.fb_at(m1, c, g, x) : U32}:
  +wid = U32.shrn(U32.add(U32.mul(g, c), x), 2n)
  +hlt = NatProof.Nat.is_lt_le_trans(U32.to_nat(wid), U32.to_nat(G.off_z1(c, gg)),
           U32.to_nat(G.off_cnt(c, gg)),
           SP.fb_wid_lt_z1(c, gg, g, x, hlay, hc, hgg, hg, hx), SP.off_z1_le_cnt(c, gg, hlay))
  +hT256 = NatProof.Nat.is_le_of_lt(U32.to_nat(t), U32.to_nat(256), SP.nat_lt_of_u32(t, 256, ht256))
  +ew = SP.offsv_run_frame(d, t, dep, dst, c, gg, m1, wid,
          hlay, hdlt, hfit, hdep, htpos, ht256, hlt255, hnd, hd1,
          SP.zf_of_lt_cnt(d, c, gg, wid, hlay, hdlt, hfit, hlt),
          SP.offs_disj_of_lt_cnt(U32.to_nat(t), m1, dep, c, gg, wid, 0n, U32.to_nat(t),
            hlay, hdep, hT256, NatProof.Nat.is_le_refl(U32.to_nat(t)), hlt255, hlt))
  SP.fb_at_eq_of_word_eq(m1, SP.offsv_run(t, dep, dst, c, gg, m1), c, g, x, ew)

def SP.map_fb_eq_m2(+d: Nat, +m0: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +t: U32, +xs: +List<U32>,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hxs: {SP.list_all_lt(c, xs) == True{} : Bool}) ->
  {SP.map_fb(SP.offsv_run(t, dep, dst, c, gg, SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0)), c, g, xs)
   == SP.map_fb(m0, c, g, xs) : +List<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +xt}:
      +m1 = SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0)
      +m2 = SP.offsv_run(t, dep, dst, c, gg, m1)
      +hd1 = SP.cntv_run_depth(d, g, sb, n, SP.noskip(), dep, c, gg, m0, hd)
      +hx = Logic.Proof.and_true_l(U32.is_lt(x, c), SP.list_all_lt(c, xt), hxs)
      +hxt = Logic.Proof.and_true_r(U32.is_lt(x, c), SP.list_all_lt(c, xt), hxs)
      +eh = Equal.trans(U32, SP.fb_at(m2, c, g, x), SP.fb_at(m1, c, g, x), SP.fb_at(m0, c, g, x),
              SP.fb_at_eq_offs(d, t, dep, dst, c, gg, g, m1, x,
                hlay, hdlt, hfit, hdep, hc, hgg, hg, htpos, ht256, hlt255, hnd, hd1, hx),
              SP.fb_at_eq_cnt(d, m0, g, sb, n, dep, c, gg, x,
                hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
                hids, hfb, hinv, hd, hx))
      +et = SP.map_fb_eq_m2(d, m0, g, sb, n, dep, dst, c, gg, t, xt,
              hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
              hids, hfb, hinv, hd, htpos, ht256, hlt255, hnd, hxt)
      Equal.trans(+List<U32>,
        SP.fb_at(m2, c, g, x) <> SP.map_fb(m2, c, g, xt),
        SP.fb_at(m0, c, g, x) <> SP.map_fb(m2, c, g, xt),
        SP.fb_at(m0, c, g, x) <> SP.map_fb(m0, c, g, xt),
        Equal.cong(U32, +List<U32>, z => z <> SP.map_fb(m2, c, g, xt),
          SP.fb_at(m2, c, g, x), SP.fb_at(m0, c, g, x), eh),
        Equal.cong(+List<U32>, +List<U32>, z => SP.fb_at(m0, c, g, x) <> z,
          SP.map_fb(m2, c, g, xt), SP.map_fb(m0, c, g, xt), et))

def SP.filter_fb_eq_m2(+d: Nat, +m0: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +t: U32, +r: U32, +xs: +List<U32>,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0), dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hxs: {SP.list_all_lt(c, xs) == True{} : Bool}) ->
  {SP.filter_fb(SP.offsv_run(t, dep, dst, c, gg, SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0)), c, g, r, xs)
   == SP.filter_fb(m0, c, g, r, xs) : +List<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +xt}:
      +m1 = SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0)
      +m2 = SP.offsv_run(t, dep, dst, c, gg, m1)
      +hd1 = SP.cntv_run_depth(d, g, sb, n, SP.noskip(), dep, c, gg, m0, hd)
      +hx = Logic.Proof.and_true_l(U32.is_lt(x, c), SP.list_all_lt(c, xt), hxs)
      +hxt = Logic.Proof.and_true_r(U32.is_lt(x, c), SP.list_all_lt(c, xt), hxs)
      +eh = Equal.trans(U32, SP.fb_at(m2, c, g, x), SP.fb_at(m1, c, g, x), SP.fb_at(m0, c, g, x),
              SP.fb_at_eq_offs(d, t, dep, dst, c, gg, g, m1, x,
                hlay, hdlt, hfit, hdep, hc, hgg, hg, htpos, ht256, hlt255, hnd, hd1, hx),
              SP.fb_at_eq_cnt(d, m0, g, sb, n, dep, c, gg, x,
                hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
                hids, hfb, hinv, hd, hx))
      +et = SP.filter_fb_eq_m2(d, m0, g, sb, n, dep, dst, c, gg, t, r, xt,
              hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
              hids, hfb, hinv, hd, htpos, ht256, hlt255, hnd, hxt)
      Equal.trans(+List<U32>,
        SP.cons_if(U32.is_eq(SP.fb_at(m2, c, g, x), r), x, SP.filter_fb(m2, c, g, r, xt)),
        SP.cons_if(U32.is_eq(SP.fb_at(m0, c, g, x), r), x, SP.filter_fb(m2, c, g, r, xt)),
        SP.cons_if(U32.is_eq(SP.fb_at(m0, c, g, x), r), x, SP.filter_fb(m0, c, g, r, xt)),
        Equal.cong(U32, +List<U32>, z => SP.cons_if(U32.is_eq(z, r), x, SP.filter_fb(m2, c, g, r, xt)),
          SP.fb_at(m2, c, g, x), SP.fb_at(m0, c, g, x), eh),
        Equal.cong(+List<U32>, +List<U32>, z => SP.cons_if(U32.is_eq(SP.fb_at(m0, c, g, x), r), x, z),
          SP.filter_fb(m2, c, g, r, xt), SP.filter_fb(m0, c, g, r, xt), et))

def SP.ne_at_eq_offs(+d: Nat, +t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +m1: EV.EV.Tr, +q: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hd1: EV.EV.TDepth(d, m1),
    +hq: {Nat.is_lt(q, U32.to_nat(t)) == True{} : Bool}) ->
  {EV.EV.vget(SP.offsv_run(t, dep, dst, c, gg, m1), EP.EP.at(S.ne_at(dep, c, gg), q))
   == EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), q)) : U32}:
  +hT256 = NatProof.Nat.is_le_of_lt(U32.to_nat(t), U32.to_nat(256), SP.nat_lt_of_u32(t, 256, ht256))
  +hq256_nat = NatProof.Nat.is_lt_le_trans(q, U32.to_nat(t), U32.to_nat(256), hq, hT256)
  +kq = U32.from_nat(q)
  +hkq256 = SP.from_nat_lt_u32(9n, q, 256, {==}, hq256_nat, {==})
  SP.offsv_run_frame(d, t, dep, dst, c, gg, m1, U32.add(S.ne_at(dep, c, gg), kq),
    hlay, hdlt, hfit, hdep, htpos, ht256, hlt255, hnd, hd1,
    SP.ne_zf(d, dep, c, gg, kq, hlay, hdlt, hfit, hdep, hkq256),
    SP.offs_disj_ne_cell(U32.to_nat(t), m1, dep, c, gg, kq, 0n, U32.to_nat(t),
      hlay, hdep, hkq256, hT256, NatProof.Nat.is_le_refl(U32.to_nat(t)), hlt255))

def SP.ne_cells_eq_offs(rem: Nat, +d: Nat, +t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +m1: EV.EV.Tr, +j: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hd1: EV.EV.TDepth(d, m1),
    +hjr: {Nat.is_le(Nat.add(j, rem), U32.to_nat(t)) == True{} : Bool}) ->
  {SP.cells_from(SP.offsv_run(t, dep, dst, c, gg, m1), S.ne_at(dep, c, gg), rem, j)
   == SP.cells_from(m1, S.ne_at(dep, c, gg), rem, j) : +List<U32>}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +m2 = SP.offsv_run(t, dep, dst, c, gg, m1)
      +hjlt = SP.nat_lt_of_succ_le(j, U32.to_nat(t),
                NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), U32.to_nat(t), SP.succ_le_add_succ(j, rp), hjr))
      +eh = SP.ne_at_eq_offs(d, t, dep, dst, c, gg, m1, j,
              hlay, hdlt, hfit, hdep, htpos, ht256, hlt255, hnd, hd1, hjlt)
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), U32.to_nat(t)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(U32.to_nat(t), Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      +ih = SP.ne_cells_eq_offs(rp, d, t, dep, dst, c, gg, m1, 1n+j,
              hlay, hdlt, hfit, hdep, htpos, ht256, hlt255, hnd, hd1, hjr2)
      +idx = EP.EP.at(S.ne_at(dep, c, gg), j)
      Equal.trans(+List<U32>,
        EV.EV.vget(m2, idx) <> SP.cells_from(m2, S.ne_at(dep, c, gg), rp, 1n+j),
        EV.EV.vget(m1, idx) <> SP.cells_from(m2, S.ne_at(dep, c, gg), rp, 1n+j),
        EV.EV.vget(m1, idx) <> SP.cells_from(m1, S.ne_at(dep, c, gg), rp, 1n+j),
        Equal.cong(U32, +List<U32>, z => z <> SP.cells_from(m2, S.ne_at(dep, c, gg), rp, 1n+j),
          EV.EV.vget(m2, idx), EV.EV.vget(m1, idx), eh),
        Equal.cong(+List<U32>, +List<U32>, z => EV.EV.vget(m1, idx) <> z,
          SP.cells_from(m2, S.ne_at(dep, c, gg), rp, 1n+j), SP.cells_from(m1, S.ne_at(dep, c, gg), rp, 1n+j), ih))

def SP.sc_psum_eq_offs(q: Nat, +d: Nat, +t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +m1: EV.EV.Tr, +R: +List<U32>,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hd1: EV.EV.TDepth(d, m1),
    +hq_le: {Nat.is_le(q, U32.to_nat(t)) == True{} : Bool}) ->
  {SP.sc_psum(SP.offsv_run(t, dep, dst, c, gg, m1), dep, c, gg, R, q)
   == SP.sc_psum(m1, dep, c, gg, R, q) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n++qp:
      +m2 = SP.offsv_run(t, dep, dst, c, gg, m1)
      +hqp_lt = SP.nat_lt_of_succ_le(qp, U32.to_nat(t), hq_le)
      +hqp_le = NatProof.Nat.is_le_of_lt(qp, U32.to_nat(t), hqp_lt)
      +ih = SP.sc_psum_eq_offs(qp, d, t, dep, dst, c, gg, m1, R,
              hlay, hdlt, hfit, hdep, htpos, ht256, hlt255, hnd, hd1, hqp_le)
      +ene = SP.ne_at_eq_offs(d, t, dep, dst, c, gg, m1, qp,
               hlay, hdlt, hfit, hdep, htpos, ht256, hlt255, hnd, hd1, hqp_lt)
      +r2 = EV.EV.vget(m2, EP.EP.at(S.ne_at(dep, c, gg), qp))
      +r1 = EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), qp))
      Equal.trans(Nat,
        Nat.add(SP.sc_psum(m2, dep, c, gg, R, qp), SP.count_u32(r2, R)),
        Nat.add(SP.sc_psum(m1, dep, c, gg, R, qp), SP.count_u32(r2, R)),
        Nat.add(SP.sc_psum(m1, dep, c, gg, R, qp), SP.count_u32(r1, R)),
        Equal.cong(Nat, Nat, z => Nat.add(z, SP.count_u32(r2, R)),
          SP.sc_psum(m2, dep, c, gg, R, qp), SP.sc_psum(m1, dep, c, gg, R, qp), ih),
        Equal.cong(U32, Nat, z => Nat.add(SP.sc_psum(m1, dep, c, gg, R, qp), SP.count_u32(z, R)), r2, r1, ene))

# Projections from `SP.OffsCell` and `SP.CntPost`.
def SP.oc_off_nat(+m0: EV.EV.Tr, +m_end: EV.EV.Tr, +dep: U32, +dst0: U32,
    +c: U32, +gg: U32, +q: Nat, oc: SP.OffsCell(m0, m_end, dep, dst0, c, gg, q)) ->
  {U32.to_nat(EV.EV.vget(m_end, EP.EP.at(S.off_at(dep, c, gg), q)))
   == Nat.add(U32.to_nat(dst0), SP.psum(m0, dep, c, gg, q)) : Nat}:
  match oc:
    case Arr.DPair{+a, _}:
      a

def SP.oc_cur_off(+m0: EV.EV.Tr, +m_end: EV.EV.Tr, +dep: U32, +dst0: U32,
    +c: U32, +gg: U32, +q: Nat, oc: SP.OffsCell(m0, m_end, dep, dst0, c, gg, q)) ->
  {EV.EV.vget(m_end, U32.add(S.cur_at(dep, c, gg), EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q))))
   == EV.EV.vget(m_end, EP.EP.at(S.off_at(dep, c, gg), q)) : U32}:
  match oc:
    case Arr.DPair{_, Arr.DPair{+a, _}}:
      a

def SP.oc_ent_cnt(+m0: EV.EV.Tr, +m_end: EV.EV.Tr, +dep: U32, +dst0: U32,
    +c: U32, +gg: U32, +q: Nat, oc: SP.OffsCell(m0, m_end, dep, dst0, c, gg, q)) ->
  {EV.EV.vget(m_end, EP.EP.at(S.ent_at(dep, c, gg), q))
   == EV.EV.vget(m0, U32.add(S.cnt_at(dep, c, gg), EV.EV.vget(m0, EP.EP.at(S.ne_at(dep, c, gg), q)))) : U32}:
  match oc:
    case Arr.DPair{_, Arr.DPair{_, Arr.DPair{+a, _}}}:
      a

def SP.cp_tlen(+m0: EV.EV.Tr, +m_end: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +c: U32, +gg: U32, cp: SP.CntPost(m0, m_end, g, sb, n, dep, c, gg)) ->
  {U32.to_nat(U32.and(EV.EV.vget(m_end, S.pkcell(c, gg)), 4095))
   == List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n))))) : Nat}:
  match cp:
    case Arr.DPair{+a, _}:
      a

def SP.cp_dirty(+m0: EV.EV.Tr, +m_end: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +c: U32, +gg: U32, cp: SP.CntPost(m0, m_end, g, sb, n, dep, c, gg)) ->
  {EV.EV.vget(m_end, S.dirty(dep, c, gg))
   == U32.and(EV.EV.vget(m_end, S.pkcell(c, gg)), 4095) : U32}:
  match cp:
    case Arr.DPair{_, Arr.DPair{+a, _}}:
      a

def SP.cp_ne(+m0: EV.EV.Tr, +m_end: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +c: U32, +gg: U32, cp: SP.CntPost(m0, m_end, g, sb, n, dep, c, gg)) ->
  {SP.cells(m_end, S.ne_at(dep, c, gg), U32.to_nat(U32.and(EV.EV.vget(m_end, S.pkcell(c, gg)), 4095)))
   == SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) : +List<U32>}:
  match cp:
    case Arr.DPair{_, Arr.DPair{_, Arr.DPair{+a, _}}}:
      a

def SP.cp_cm(+m0: EV.EV.Tr, +m_end: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +c: U32, +gg: U32, cp: SP.CntPost(m0, m_end, g, sb, n, dep, c, gg)) ->
  {SP.cnt_matches(255n, m_end, dep, c, gg, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool}:
  match cp:
    case Arr.DPair{_, Arr.DPair{_, Arr.DPair{_, +a}}}:
      a

def SP.sc_cur_init_of_offs(k: Nat, +d: Nat, +t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +m1: EV.EV.Tr, +R: +List<U32>,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hsum: {Nat.is_le(Nat.add(U32.to_nat(dst), SP.psum(m1, dep, c, gg, U32.to_nat(t))),
                      U32.to_nat(G.total_size(c, gg))) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hcm: {SP.cnt_matches(255n, m1, dep, c, gg, R) == True{} : Bool},
    +hd1: EV.EV.TDepth(d, m1),
    +hk_le: {Nat.is_le(k, U32.to_nat(t)) == True{} : Bool}) ->
  {SP.sc_cur_init(k, SP.offsv_run(t, dep, dst, c, gg, m1), dep, dst, c, gg, R) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +m2 = SP.offsv_run(t, dep, dst, c, gg, m1)
      +hkp_lt = SP.nat_lt_of_succ_le(kp, U32.to_nat(t), hk_le)
      +hkp_le = NatProof.Nat.is_le_of_lt(kp, U32.to_nat(t), hkp_lt)
      +ih = SP.sc_cur_init_of_offs(kp, d, t, dep, dst, c, gg, m1, R,
              hlay, hdlt, hfit, hdep, htpos, ht256, hsum, hlt255, hnd, hcm, hd1, hkp_le)
      +r1 = EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +r2 = EV.EV.vget(m2, EP.EP.at(S.ne_at(dep, c, gg), kp))
      +o2 = EV.EV.vget(m2, EP.EP.at(S.off_at(dep, c, gg), kp))
      +oc = SP.offsv_run_ok(d, t, dep, dst, c, gg, m1, kp,
              hlay, hdlt, hfit, hdep, htpos, ht256, hsum, hlt255, hnd, hd1, hkp_lt)
      +eo_nat = SP.oc_off_nat(m1, m2, dep, dst, c, gg, kp, oc)
      +ecur_o = SP.oc_cur_off(m1, m2, dep, dst, c, gg, kp, oc)
      +ene = SP.ne_at_eq_offs(d, t, dep, dst, c, gg, m1, kp,
               hlay, hdlt, hfit, hdep, htpos, ht256, hlt255, hnd, hd1, hkp_lt)
      +eps = Equal.trans(Nat, SP.psum(m1, dep, c, gg, kp),
               SP.sc_psum(m1, dep, c, gg, R, kp), SP.sc_psum(m2, dep, c, gg, R, kp),
               SP.psum_eq_sc_psum(kp, m1, dep, c, gg, R, U32.to_nat(t), hkp_le, hlt255, hcm),
               Equal.sym(Nat, SP.sc_psum(m2, dep, c, gg, R, kp), SP.sc_psum(m1, dep, c, gg, R, kp),
                 SP.sc_psum_eq_offs(kp, d, t, dep, dst, c, gg, m1, R,
                   hlay, hdlt, hfit, hdep, htpos, ht256, hlt255, hnd, hd1, hkp_le)))
      +ecur_nat : {U32.to_nat(EV.EV.vget(m2, U32.add(S.cur_at(dep, c, gg), r2)))
                   == Nat.add(U32.to_nat(dst), SP.sc_psum(m2, dep, c, gg, R, kp)) : Nat} =
        Equal.trans(Nat,
          U32.to_nat(EV.EV.vget(m2, U32.add(S.cur_at(dep, c, gg), r2))),
          U32.to_nat(o2),
          Nat.add(U32.to_nat(dst), SP.sc_psum(m2, dep, c, gg, R, kp)),
          Equal.cong(U32, Nat, z => U32.to_nat(z),
            EV.EV.vget(m2, U32.add(S.cur_at(dep, c, gg), r2)), o2,
            Equal.trans(U32,
              EV.EV.vget(m2, U32.add(S.cur_at(dep, c, gg), r2)),
              EV.EV.vget(m2, U32.add(S.cur_at(dep, c, gg), r1)), o2,
              Equal.cong(U32, U32, z => EV.EV.vget(m2, U32.add(S.cur_at(dep, c, gg), z)), r2, r1, ene),
              ecur_o)),
          Equal.trans(Nat, U32.to_nat(o2),
            Nat.add(U32.to_nat(dst), SP.psum(m1, dep, c, gg, kp)),
            Nat.add(U32.to_nat(dst), SP.sc_psum(m2, dep, c, gg, R, kp)),
            eo_nat,
            Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dst), z),
              SP.psum(m1, dep, c, gg, kp), SP.sc_psum(m2, dep, c, gg, R, kp), eps)))
      +hcell : {Nat.is_eq(U32.to_nat(EV.EV.vget(m2, U32.add(S.cur_at(dep, c, gg), r2))),
                  Nat.add(U32.to_nat(dst), SP.sc_psum(m2, dep, c, gg, R, kp))) == True{} : Bool} =
        Equal.trans(Bool,
          Nat.is_eq(U32.to_nat(EV.EV.vget(m2, U32.add(S.cur_at(dep, c, gg), r2))),
            Nat.add(U32.to_nat(dst), SP.sc_psum(m2, dep, c, gg, R, kp))),
          Nat.is_eq(Nat.add(U32.to_nat(dst), SP.sc_psum(m2, dep, c, gg, R, kp)),
            Nat.add(U32.to_nat(dst), SP.sc_psum(m2, dep, c, gg, R, kp))), True{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, Nat.add(U32.to_nat(dst), SP.sc_psum(m2, dep, c, gg, R, kp))),
            U32.to_nat(EV.EV.vget(m2, U32.add(S.cur_at(dep, c, gg), r2))),
            Nat.add(U32.to_nat(dst), SP.sc_psum(m2, dep, c, gg, R, kp)), ecur_nat),
          NatProof.NatPrf.is_eq_refl(Nat.add(U32.to_nat(dst), SP.sc_psum(m2, dep, c, gg, R, kp))))
      Logic.Proof.and_intro(
        SP.sc_cur_init(kp, m2, dep, dst, c, gg, R),
        Nat.is_eq(U32.to_nat(EV.EV.vget(m2, U32.add(S.cur_at(dep, c, gg), r2))),
          Nat.add(U32.to_nat(dst), SP.sc_psum(m2, dep, c, gg, R, kp))), ih, hcell)

# Transferring `SP.cnt_inv` across `offsets` (`m1 -> m2`) and `scatter` (`m2 -> m3`).
def SP.ne_has_range_eq_of_ne_eq(+rem: Nat, +mA: EV.EV.Tr, +mB: EV.EV.Tr, +dep: U32, +c: U32, +gg: U32,
    +r: U32, +j: Nat,
    +ec: {SP.cells_from(mA, S.ne_at(dep, c, gg), rem, j) == SP.cells_from(mB, S.ne_at(dep, c, gg), rem, j) : +List<U32>}) ->
  {SP.ne_has_range(mA, dep, c, gg, r, rem, j) == SP.ne_has_range(mB, dep, c, gg, r, rem, j) : Bool}:
  Equal.trans(Bool,
    SP.ne_has_range(mA, dep, c, gg, r, rem, j),
    SP.mem_u32(r, SP.cells_from(mA, S.ne_at(dep, c, gg), rem, j)),
    SP.ne_has_range(mB, dep, c, gg, r, rem, j),
    SP.ne_has_range_eq_mem(rem, mA, dep, c, gg, r, j),
    Equal.trans(Bool,
      SP.mem_u32(r, SP.cells_from(mA, S.ne_at(dep, c, gg), rem, j)),
      SP.mem_u32(r, SP.cells_from(mB, S.ne_at(dep, c, gg), rem, j)),
      SP.ne_has_range(mB, dep, c, gg, r, rem, j),
      Equal.cong(+List<U32>, Bool, z => SP.mem_u32(r, z),
        SP.cells_from(mA, S.ne_at(dep, c, gg), rem, j),
        SP.cells_from(mB, S.ne_at(dep, c, gg), rem, j), ec),
      Equal.sym(Bool, SP.ne_has_range(mB, dep, c, gg, r, rem, j),
        SP.mem_u32(r, SP.cells_from(mB, S.ne_at(dep, c, gg), rem, j)),
        SP.ne_has_range_eq_mem(rem, mB, dep, c, gg, r, j))))

def SP.czo_offs_cell(+d: Nat, +t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +m1: EV.EV.Tr, +r: U32, in_b: Bool,
    +ein: {in_b == SP.ne_has_range(m1, dep, c, gg, r, U32.to_nat(t), 0n) : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hr: {U32.is_lt(r, 256) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hd1: EV.EV.TDepth(d, m1),
    +ene: {SP.cells(SP.offsv_run(t, dep, dst, c, gg, m1), S.ne_at(dep, c, gg), U32.to_nat(t))
           == SP.cells(m1, S.ne_at(dep, c, gg), U32.to_nat(t)) : +List<U32>},
    +hcell1: {Bool.or(SP.ne_has_range(m1, dep, c, gg, r, U32.to_nat(t), 0n),
                      U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0)) == True{} : Bool}) ->
  {Bool.or(SP.ne_has_range(SP.offsv_run(t, dep, dst, c, gg, m1), dep, c, gg, r, U32.to_nat(t), 0n),
           U32.is_eq(EV.EV.vget(SP.offsv_run(t, dep, dst, c, gg, m1), U32.add(S.cnt_at(dep, c, gg), r)), 0)) == True{} : Bool}:
  match in_b:
    case True{}:
      +m2 = SP.offsv_run(t, dep, dst, c, gg, m1)
      +eh2 : {SP.ne_has_range(m2, dep, c, gg, r, U32.to_nat(t), 0n) == True{} : Bool} =
        Equal.trans(Bool,
          SP.ne_has_range(m2, dep, c, gg, r, U32.to_nat(t), 0n),
          SP.ne_has_range(m1, dep, c, gg, r, U32.to_nat(t), 0n), True{},
          SP.ne_has_range_eq_of_ne_eq(U32.to_nat(t), m2, m1, dep, c, gg, r, 0n, ene),
          Equal.sym(Bool, True{}, SP.ne_has_range(m1, dep, c, gg, r, U32.to_nat(t), 0n), ein))
      Equal.cong(Bool, Bool,
        z => Bool.or(z, U32.is_eq(EV.EV.vget(m2, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
        SP.ne_has_range(m2, dep, c, gg, r, U32.to_nat(t), 0n), True{}, eh2)
    case False{}:
      +m2 = SP.offsv_run(t, dep, dst, c, gg, m1)
      +hnm = Equal.sym(Bool, False{}, SP.ne_has_range(m1, dep, c, gg, r, U32.to_nat(t), 0n), ein)
      +hz1 : {U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0) == True{} : Bool} =
        Equal.trans(Bool,
          U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0),
          Bool.or(SP.ne_has_range(m1, dep, c, gg, r, U32.to_nat(t), 0n),
                  U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0)), True{},
          Equal.cong(Bool, Bool,
            z => Bool.or(z, U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
            False{}, SP.ne_has_range(m1, dep, c, gg, r, U32.to_nat(t), 0n), ein), hcell1)
      +hT256 = NatProof.Nat.is_le_of_lt(U32.to_nat(t), U32.to_nat(256), SP.nat_lt_of_u32(t, 256, ht256))
      +ecnt = SP.offsv_run_frame(d, t, dep, dst, c, gg, m1, U32.add(S.cnt_at(dep, c, gg), r),
                hlay, hdlt, hfit, hdep, htpos, ht256, hlt255, hnd, hd1,
                SP.cnt_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr),
                SP.offs_disj_cnt_outside(U32.to_nat(t), m1, dep, c, gg, r, 0n, U32.to_nat(t),
                  hlay, hdep, hr, hT256, NatProof.Nat.is_le_refl(U32.to_nat(t)), hlt255, hnm))
      +hz2 : {U32.is_eq(EV.EV.vget(m2, U32.add(S.cnt_at(dep, c, gg), r)), 0) == True{} : Bool} =
        Equal.trans(Bool,
          U32.is_eq(EV.EV.vget(m2, U32.add(S.cnt_at(dep, c, gg), r)), 0),
          U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
            EV.EV.vget(m2, U32.add(S.cnt_at(dep, c, gg), r)),
            EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), ecnt), hz1)
      Equal.trans(Bool,
        Bool.or(SP.ne_has_range(m2, dep, c, gg, r, U32.to_nat(t), 0n),
                U32.is_eq(EV.EV.vget(m2, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
        Bool.or(SP.ne_has_range(m2, dep, c, gg, r, U32.to_nat(t), 0n), True{}), True{},
        Equal.cong(Bool, Bool, z => Bool.or(SP.ne_has_range(m2, dep, c, gg, r, U32.to_nat(t), 0n), z),
          U32.is_eq(EV.EV.vget(m2, U32.add(S.cnt_at(dep, c, gg), r)), 0), True{}, hz2),
        SP.or_true_r(SP.ne_has_range(m2, dep, c, gg, r, U32.to_nat(t), 0n)))

def SP.czo_offs(k: Nat, +d: Nat, +t: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +m1: EV.EV.Tr,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +htpos: {U32.is_lt(0, t) == True{} : Bool},
    +ht256: {U32.is_lt(t, 256) == True{} : Bool},
    +hk256: {Nat.is_le(k, U32.to_nat(256)) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hnd: {SP.ne_nodup(m1, dep, c, gg, U32.to_nat(t)) == True{} : Bool},
    +hd1: EV.EV.TDepth(d, m1),
    +ene: {SP.cells(SP.offsv_run(t, dep, dst, c, gg, m1), S.ne_at(dep, c, gg), U32.to_nat(t))
           == SP.cells(m1, S.ne_at(dep, c, gg), U32.to_nat(t)) : +List<U32>},
    +hczo: {SP.cnt_zero_outside_go(m1, m1, dep, c, gg, U32.to_nat(t), 0n, k) == True{} : Bool}) ->
  {SP.cnt_zero_outside_go(SP.offsv_run(t, dep, dst, c, gg, m1),
     SP.offsv_run(t, dep, dst, c, gg, m1), dep, c, gg, U32.to_nat(t), 0n, k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +m2 = SP.offsv_run(t, dep, dst, c, gg, m1)
      +r = U32.from_nat(kp)
      +hkp_lt = SP.nat_lt_of_succ_le(kp, U32.to_nat(256), hk256)
      +hkp_le = NatProof.Nat.is_le_of_lt(kp, U32.to_nat(256), hkp_lt)
      +hr256 = SP.from_nat_lt_u32(9n, kp, 256, {==}, hkp_lt, {==})
      +hl = Logic.Proof.and_true_l(
              SP.cnt_zero_outside_go(m1, m1, dep, c, gg, U32.to_nat(t), 0n, kp),
              Bool.or(SP.ne_has_range(m1, dep, c, gg, r, U32.to_nat(t), 0n),
                      U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0)), hczo)
      +hr = Logic.Proof.and_true_r(
              SP.cnt_zero_outside_go(m1, m1, dep, c, gg, U32.to_nat(t), 0n, kp),
              Bool.or(SP.ne_has_range(m1, dep, c, gg, r, U32.to_nat(t), 0n),
                      U32.is_eq(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), r)), 0)), hczo)
      Logic.Proof.and_intro(
        SP.cnt_zero_outside_go(m2, m2, dep, c, gg, U32.to_nat(t), 0n, kp),
        Bool.or(SP.ne_has_range(m2, dep, c, gg, r, U32.to_nat(t), 0n),
                U32.is_eq(EV.EV.vget(m2, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
        SP.czo_offs(kp, d, t, dep, dst, c, gg, m1,
          hlay, hdlt, hfit, hdep, htpos, ht256, hkp_le, hlt255, hnd, hd1, ene, hl),
        SP.czo_offs_cell(d, t, dep, dst, c, gg, m1, r,
          SP.ne_has_range(m1, dep, c, gg, r, U32.to_nat(t), 0n), {==},
          hlay, hdlt, hfit, hdep, htpos, ht256, hr256, hlt255, hnd, hd1, ene, hr))

def SP.ne_cells_eq_sc(rem: Nat, +d: Nat, +m2: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +T: Nat, +j: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m2, sb, U32.to_nat(n))) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m2, dep, c, gg, T) == True{} : Bool},
    +hnd: {SP.ne_nodup(m2, dep, c, gg, T) == True{} : Bool},
    +hsub: {SP.list_subset(SP.map_fb(m2, c, g, SP.cells(m2, sb, U32.to_nat(n))),
                           SP.cells(m2, S.ne_at(dep, c, gg), T)) == True{} : Bool},
    +hsum_N: {SP.sc_psum(m2, dep, c, gg, SP.map_fb(m2, c, g, SP.cells(m2, sb, U32.to_nat(n))), T) == U32.to_nat(n) : Nat},
    +hcur_init: {SP.sc_cur_init(T, m2, dep, dst, c, gg, SP.map_fb(m2, c, g, SP.cells(m2, sb, U32.to_nat(n)))) == True{} : Bool},
    +hd2: EV.EV.TDepth(d, m2),
    +hT256: {Nat.is_le(T, U32.to_nat(256)) == True{} : Bool},
    +hjr: {Nat.is_le(Nat.add(j, rem), T) == True{} : Bool}) ->
  {SP.cells_from(SP.scv_run(g, sb, n, dep, dst, c, gg, m2), S.ne_at(dep, c, gg), rem, j)
   == SP.cells_from(m2, S.ne_at(dep, c, gg), rem, j) : +List<U32>}:
  match rem:
    case 0n:
      {==}
    case 1n++rp:
      +m3 = SP.scv_run(g, sb, n, dep, dst, c, gg, m2)
      +hjlt = SP.nat_lt_of_succ_le(j, T,
                NatProof.Nat.is_le_trans(1n+j, Nat.add(j, 1n+rp), T, SP.succ_le_add_succ(j, rp), hjr))
      +hj256_nat = NatProof.Nat.is_lt_le_trans(j, T, U32.to_nat(256), hjlt, hT256)
      +kj = U32.from_nat(j)
      +hkj256 = SP.from_nat_lt_u32(9n, j, 256, {==}, hj256_nat, {==})
      +idx = EP.EP.at(S.ne_at(dep, c, gg), j)
      +efr = SP.dsnd(
               {SP.sc_inv(T, m2, m3, c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
               {EV.EV.vget(m3, idx) == EV.EV.vget(m2, idx) : U32},
               SP.scv_run_spec(d, m2, g, sb, n, dep, dst, c, gg, T, idx,
                 hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
                 hdisj_sd, hids, hlt255, hnd, hsub, hsum_N, hcur_init, hd2,
                 SP.ne_zf(d, dep, c, gg, kj, hlay, hdlt, hfit, hdep, hkj256),
                 SP.sc_disj_ne_cell(dep, dst, n, c, gg, kj, hlay, hdep, hdst_hi, hkj256)))
      +hjr2 : {Nat.is_le(Nat.add(1n+j, rp), T) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(T, Nat.add(j, 1n+rp), Nat.add(1n+j, rp),
          Equal.sym(Nat, Nat.add(1n+j, rp), Nat.add(j, 1n+rp), SP.add_succ_shift(j, rp)), hjr)
      +ih = SP.ne_cells_eq_sc(rp, d, m2, g, sb, n, dep, dst, c, gg, T, 1n+j,
              hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
              hdisj_sd, hids, hlt255, hnd, hsub, hsum_N, hcur_init, hd2, hT256, hjr2)
      Equal.trans(+List<U32>,
        EV.EV.vget(m3, idx) <> SP.cells_from(m3, S.ne_at(dep, c, gg), rp, 1n+j),
        EV.EV.vget(m2, idx) <> SP.cells_from(m3, S.ne_at(dep, c, gg), rp, 1n+j),
        EV.EV.vget(m2, idx) <> SP.cells_from(m2, S.ne_at(dep, c, gg), rp, 1n+j),
        Equal.cong(U32, +List<U32>, z => z <> SP.cells_from(m3, S.ne_at(dep, c, gg), rp, 1n+j),
          EV.EV.vget(m3, idx), EV.EV.vget(m2, idx), efr),
        Equal.cong(+List<U32>, +List<U32>, z => EV.EV.vget(m2, idx) <> z,
          SP.cells_from(m3, S.ne_at(dep, c, gg), rp, 1n+j), SP.cells_from(m2, S.ne_at(dep, c, gg), rp, 1n+j), ih))

def SP.sc_psum_eq_sc(q: Nat, +d: Nat, +m2: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +T: Nat, +R: +List<U32>,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m2, sb, U32.to_nat(n))) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m2, dep, c, gg, T) == True{} : Bool},
    +hnd: {SP.ne_nodup(m2, dep, c, gg, T) == True{} : Bool},
    +hsub: {SP.list_subset(SP.map_fb(m2, c, g, SP.cells(m2, sb, U32.to_nat(n))),
                           SP.cells(m2, S.ne_at(dep, c, gg), T)) == True{} : Bool},
    +hsum_N: {SP.sc_psum(m2, dep, c, gg, SP.map_fb(m2, c, g, SP.cells(m2, sb, U32.to_nat(n))), T) == U32.to_nat(n) : Nat},
    +hcur_init: {SP.sc_cur_init(T, m2, dep, dst, c, gg, SP.map_fb(m2, c, g, SP.cells(m2, sb, U32.to_nat(n)))) == True{} : Bool},
    +hd2: EV.EV.TDepth(d, m2),
    +hT256: {Nat.is_le(T, U32.to_nat(256)) == True{} : Bool},
    +hq_le: {Nat.is_le(q, T) == True{} : Bool}) ->
  {SP.sc_psum(SP.scv_run(g, sb, n, dep, dst, c, gg, m2), dep, c, gg, R, q)
   == SP.sc_psum(m2, dep, c, gg, R, q) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n++qp:
      +m3 = SP.scv_run(g, sb, n, dep, dst, c, gg, m2)
      +hqp_lt = SP.nat_lt_of_succ_le(qp, T, hq_le)
      +hqp_le = NatProof.Nat.is_le_of_lt(qp, T, hqp_lt)
      +ih = SP.sc_psum_eq_sc(qp, d, m2, g, sb, n, dep, dst, c, gg, T, R,
              hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
              hdisj_sd, hids, hlt255, hnd, hsub, hsum_N, hcur_init, hd2, hT256, hqp_le)
      +hqp256_nat = NatProof.Nat.is_lt_le_trans(qp, T, U32.to_nat(256), hqp_lt, hT256)
      +kqp = U32.from_nat(qp)
      +hkqp256 = SP.from_nat_lt_u32(9n, qp, 256, {==}, hqp256_nat, {==})
      +idx = EP.EP.at(S.ne_at(dep, c, gg), qp)
      +ene = SP.dsnd(
               {SP.sc_inv(T, m2, m3, c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
               {EV.EV.vget(m3, idx) == EV.EV.vget(m2, idx) : U32},
               SP.scv_run_spec(d, m2, g, sb, n, dep, dst, c, gg, T, idx,
                 hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
                 hdisj_sd, hids, hlt255, hnd, hsub, hsum_N, hcur_init, hd2,
                 SP.ne_zf(d, dep, c, gg, kqp, hlay, hdlt, hfit, hdep, hkqp256),
                 SP.sc_disj_ne_cell(dep, dst, n, c, gg, kqp, hlay, hdep, hdst_hi, hkqp256)))
      +r3 = EV.EV.vget(m3, idx)
      +r2 = EV.EV.vget(m2, idx)
      Equal.trans(Nat,
        Nat.add(SP.sc_psum(m3, dep, c, gg, R, qp), SP.count_u32(r3, R)),
        Nat.add(SP.sc_psum(m2, dep, c, gg, R, qp), SP.count_u32(r3, R)),
        Nat.add(SP.sc_psum(m2, dep, c, gg, R, qp), SP.count_u32(r2, R)),
        Equal.cong(Nat, Nat, z => Nat.add(z, SP.count_u32(r3, R)),
          SP.sc_psum(m3, dep, c, gg, R, qp), SP.sc_psum(m2, dep, c, gg, R, qp), ih),
        Equal.cong(U32, Nat, z => Nat.add(SP.sc_psum(m2, dep, c, gg, R, qp), SP.count_u32(z, R)), r3, r2, ene))

def SP.czo_sc(k: Nat, +d: Nat, +m2: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +T: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m2, sb, U32.to_nat(n))) == True{} : Bool},
    +hlt255: {SP.ne_lt_255(m2, dep, c, gg, T) == True{} : Bool},
    +hnd: {SP.ne_nodup(m2, dep, c, gg, T) == True{} : Bool},
    +hsub: {SP.list_subset(SP.map_fb(m2, c, g, SP.cells(m2, sb, U32.to_nat(n))),
                           SP.cells(m2, S.ne_at(dep, c, gg), T)) == True{} : Bool},
    +hsum_N: {SP.sc_psum(m2, dep, c, gg, SP.map_fb(m2, c, g, SP.cells(m2, sb, U32.to_nat(n))), T) == U32.to_nat(n) : Nat},
    +hcur_init: {SP.sc_cur_init(T, m2, dep, dst, c, gg, SP.map_fb(m2, c, g, SP.cells(m2, sb, U32.to_nat(n)))) == True{} : Bool},
    +hd2: EV.EV.TDepth(d, m2),
    +hk256: {Nat.is_le(k, U32.to_nat(256)) == True{} : Bool},
    +ene: {SP.cells(SP.scv_run(g, sb, n, dep, dst, c, gg, m2), S.ne_at(dep, c, gg), T)
           == SP.cells(m2, S.ne_at(dep, c, gg), T) : +List<U32>},
    +hczo: {SP.cnt_zero_outside_go(m2, m2, dep, c, gg, T, 0n, k) == True{} : Bool}) ->
  {SP.cnt_zero_outside_go(SP.scv_run(g, sb, n, dep, dst, c, gg, m2),
     SP.scv_run(g, sb, n, dep, dst, c, gg, m2), dep, c, gg, T, 0n, k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      +m3 = SP.scv_run(g, sb, n, dep, dst, c, gg, m2)
      +r = U32.from_nat(kp)
      +hkp_lt = SP.nat_lt_of_succ_le(kp, U32.to_nat(256), hk256)
      +hkp_le = NatProof.Nat.is_le_of_lt(kp, U32.to_nat(256), hkp_lt)
      +hr256 = SP.from_nat_lt_u32(9n, kp, 256, {==}, hkp_lt, {==})
      +hl = Logic.Proof.and_true_l(
              SP.cnt_zero_outside_go(m2, m2, dep, c, gg, T, 0n, kp),
              Bool.or(SP.ne_has_range(m2, dep, c, gg, r, T, 0n),
                      U32.is_eq(EV.EV.vget(m2, U32.add(S.cnt_at(dep, c, gg), r)), 0)), hczo)
      +hr = Logic.Proof.and_true_r(
              SP.cnt_zero_outside_go(m2, m2, dep, c, gg, T, 0n, kp),
              Bool.or(SP.ne_has_range(m2, dep, c, gg, r, T, 0n),
                      U32.is_eq(EV.EV.vget(m2, U32.add(S.cnt_at(dep, c, gg), r)), 0)), hczo)
      +ecnt = SP.dsnd(
                {SP.sc_inv(T, m2, m3, c, g, dep, dst, gg, sb, U32.to_nat(n), U32.to_nat(n)) == True{} : Bool},
                {EV.EV.vget(m3, U32.add(S.cnt_at(dep, c, gg), r)) == EV.EV.vget(m2, U32.add(S.cnt_at(dep, c, gg), r)) : U32},
                SP.scv_run_spec(d, m2, g, sb, n, dep, dst, c, gg, T, U32.add(S.cnt_at(dep, c, gg), r),
                  hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
                  hdisj_sd, hids, hlt255, hnd, hsub, hsum_N, hcur_init, hd2,
                  SP.cnt_zf(d, dep, c, gg, r, hlay, hdlt, hfit, hdep, hr256),
                  SP.sc_disj_cnt_cell(dep, dst, n, c, gg, r, hlay, hdep, hdst_hi, hr256)))
      +ehas = SP.ne_has_range_eq_of_ne_eq(T, m3, m2, dep, c, gg, r, 0n, ene)
      +hcell : {Bool.or(SP.ne_has_range(m3, dep, c, gg, r, T, 0n),
                        U32.is_eq(EV.EV.vget(m3, U32.add(S.cnt_at(dep, c, gg), r)), 0)) == True{} : Bool} =
        Equal.trans(Bool,
          Bool.or(SP.ne_has_range(m3, dep, c, gg, r, T, 0n),
                  U32.is_eq(EV.EV.vget(m3, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
          Bool.or(SP.ne_has_range(m2, dep, c, gg, r, T, 0n),
                  U32.is_eq(EV.EV.vget(m2, U32.add(S.cnt_at(dep, c, gg), r)), 0)), True{},
          Equal.trans(Bool,
            Bool.or(SP.ne_has_range(m3, dep, c, gg, r, T, 0n),
                    U32.is_eq(EV.EV.vget(m3, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
            Bool.or(SP.ne_has_range(m2, dep, c, gg, r, T, 0n),
                    U32.is_eq(EV.EV.vget(m3, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
            Bool.or(SP.ne_has_range(m2, dep, c, gg, r, T, 0n),
                    U32.is_eq(EV.EV.vget(m2, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
            Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_eq(EV.EV.vget(m3, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
              SP.ne_has_range(m3, dep, c, gg, r, T, 0n), SP.ne_has_range(m2, dep, c, gg, r, T, 0n), ehas),
            Equal.cong(U32, Bool, z => Bool.or(SP.ne_has_range(m2, dep, c, gg, r, T, 0n), U32.is_eq(z, 0)),
              EV.EV.vget(m3, U32.add(S.cnt_at(dep, c, gg), r)),
              EV.EV.vget(m2, U32.add(S.cnt_at(dep, c, gg), r)), ecnt)), hr)
      Logic.Proof.and_intro(
        SP.cnt_zero_outside_go(m3, m3, dep, c, gg, T, 0n, kp),
        Bool.or(SP.ne_has_range(m3, dep, c, gg, r, T, 0n),
                U32.is_eq(EV.EV.vget(m3, U32.add(S.cnt_at(dep, c, gg), r)), 0)),
        SP.czo_sc(kp, d, m2, g, sb, n, dep, dst, c, gg, T,
          hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
          hdisj_sd, hids, hlt255, hnd, hsub, hsum_N, hcur_init, hd2, hkp_le, ene, hl), hcell)

# ---------------------------------------------------------------------------
# Sub-block 4.3: Combined engine-order sequence & public partition theorems
# ---------------------------------------------------------------------------

# The exact three-call partition sequence from `src/fast/engine.bend` (cases 300-302):
#   1. `S.cnt(g, sb, n, noskip, dep, c, gg, a)`
#   2. read `t = pkcell & 4095`, then `S.offsets(t, dep, dst, c, gg, a1)`
#   3. `S.scatter(g, sb, n, dep, dst, c, gg, a2)`
def SP.part_after_cnt(+g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    p: Array<U32> & U32) -> Array<U32>:
  (a1, +pk) = p
  +t = U32.and(pk, 4095)
  a2 = S.offsets(t, dep, dst, c, gg, a1)
  S.scatter(g, sb, n, dep, dst, c, gg, a2)

def SP.part_run(+g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    a: Array<U32>) -> Array<U32>:
  a1 = S.cnt(g, sb, n, SP.noskip(), dep, c, gg, a)
  SP.part_after_cnt(g, sb, n, dep, dst, c, gg, Array.get(U32, a1, S.pkcell(c, gg)))

def SP.partv_run(+g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +m0: EV.EV.Tr) -> EV.EV.Tr:
  +m1 = SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0)
  +t = U32.and(EV.EV.vget(m1, S.pkcell(c, gg)), 4095)
  +m2 = SP.offsv_run(t, dep, dst, c, gg, m1)
  SP.scv_run(g, sb, n, dep, dst, c, gg, m2)

def SP.unview_view(a: Array<U32>) -> {EV.EV.unview(EV.EV.view(a)) == a : Array<U32>}:
  match a:
    case ALeaf{+x}:
      {==}
    case ANode{l, r}:
      Equal.trans(Array<U32>,
        ANode{EV.EV.unview(EV.EV.view(l)), EV.EV.unview(EV.EV.view(r))},
        ANode{l, EV.EV.unview(EV.EV.view(r))},
        ANode{l, r},
        Equal.cong(Array<U32>, Array<U32>, z => ANode{z, EV.EV.unview(EV.EV.view(r))},
          EV.EV.unview(EV.EV.view(l)), l, SP.unview_view(l)),
        Equal.cong(Array<U32>, Array<U32>, z => ANode{l, z},
          EV.EV.unview(EV.EV.view(r)), r, SP.unview_view(r)))

def SP.unview_of_view(a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr}) ->
  {EV.EV.unview(m) == a : Array<U32>}:
  Equal.trans(Array<U32>, EV.EV.unview(m), EV.EV.unview(EV.EV.view(a)), a,
    Equal.cong(EV.EV.Tr, Array<U32>, z => EV.EV.unview(z), m, EV.EV.view(a),
      Equal.sym(EV.EV.Tr, EV.EV.view(a), m, evm)),
    SP.unview_view(a))

def SP.part_after_cnt_view(+g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    p: Array<U32> & U32, +m1: EV.EV.Tr, +pk: U32,
    +evm: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, p)) == m1 : EV.EV.Tr},
    +epk: {Arr.Arr.snd(Array<U32>, U32, p) == pk : U32}) ->
  {EV.EV.view(SP.part_after_cnt(g, sb, n, dep, dst, c, gg, p))
   == SP.scv_run(g, sb, n, dep, dst, c, gg, SP.offsv_run(U32.and(pk, 4095), dep, dst, c, gg, m1)) : EV.EV.Tr}:
  (a1, +v) = p
  %SP.unview_of_view(a1, m1, evm) :
    {EV.EV.view(S.scatter(g, sb, n, dep, dst, c, gg, S.offsets(U32.and(v, 4095), dep, dst, c, gg, _)))
     == SP.scv_run(g, sb, n, dep, dst, c, gg, SP.offsv_run(U32.and(pk, 4095), dep, dst, c, gg, m1)) : EV.EV.Tr}
  %epk :
    {EV.EV.view(S.scatter(g, sb, n, dep, dst, c, gg, S.offsets(U32.and(v, 4095), dep, dst, c, gg, EV.EV.unview(m1))))
     == SP.scv_run(g, sb, n, dep, dst, c, gg, SP.offsv_run(U32.and(_, 4095), dep, dst, c, gg, m1)) : EV.EV.Tr}
  +t = U32.and(v, 4095)
  +ev2 = SP.offsets_view(t, dep, dst, c, gg, EV.EV.unview(m1), m1, EV.EV.view_unview(m1))
  SP.scatter_view(g, sb, n, dep, dst, c, gg, S.offsets(t, dep, dst, c, gg, EV.EV.unview(m1)),
    SP.offsv_run(t, dep, dst, c, gg, m1), ev2)

def SP.part_view(+g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m0: EV.EV.Tr, +evm: {EV.EV.view(a) == m0 : EV.EV.Tr}) ->
  {EV.EV.view(SP.part_run(g, sb, n, dep, dst, c, gg, a))
   == SP.partv_run(g, sb, n, dep, dst, c, gg, m0) : EV.EV.Tr}:
  %SP.unview_of_view(a, m0, evm) :
    {EV.EV.view(SP.part_run(g, sb, n, dep, dst, c, gg, _))
     == SP.partv_run(g, sb, n, dep, dst, c, gg, m0) : EV.EV.Tr}
  +m1 = SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0)
  +ev1 = SP.cnt_view(g, sb, n, SP.noskip(), dep, c, gg, EV.EV.unview(m0), m0, EV.EV.view_unview(m0))
  SP.read_use(
    q => {EV.EV.view(SP.part_after_cnt(g, sb, n, dep, dst, c, gg, q))
          == SP.partv_run(g, sb, n, dep, dst, c, gg, m0) : EV.EV.Tr},
    S.cnt(g, sb, n, SP.noskip(), dep, c, gg, EV.EV.unview(m0)), S.pkcell(c, gg), m1, ev1,
    q => eq => ev => eg =>
      SP.part_after_cnt_view(g, sb, n, dep, dst, c, gg, q, m1, EV.EV.vget(m1, S.pkcell(c, gg)), ev, eg))

# Combined postcondition of `SP.part_run` / `SP.partv_run` at bucket index `q`:
#   1. `to_nat(t) == List.length(dedup_first(R))` where `t = pkcell & 4095`
#   2. `ne[dep][0..to_nat(t)) == dedup_first(R)`
#   3. `to_nat(off[dep][q]) == to_nat(dst) + sc_psum(m_end, ..., R, q)`
#   4. `to_nat(ent[dep][q]) == count_u32(r, R)` where `r = ne[dep][q]`
#   5. `cells(m_end, off[dep][q], to_nat(ent[dep][q])) == SP.filter_fb(m0, c, g, r, S)`
#   6. `SP.cnt_inv(m_end, dep, c, gg) == True`
def SP.PartPost(+m0: EV.EV.Tr, +m_end: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +q: Nat) -> Data:
  +S = SP.cells(m0, sb, U32.to_nat(n))
  +R = SP.map_fb(m0, c, g, S)
  +D = SP.dedup_first(R)
  +t = U32.and(EV.EV.vget(m_end, S.pkcell(c, gg)), 4095)
  +r = EV.EV.vget(m_end, EP.EP.at(S.ne_at(dep, c, gg), q))
  +oq = EV.EV.vget(m_end, EP.EP.at(S.off_at(dep, c, gg), q))
  +kq = EV.EV.vget(m_end, EP.EP.at(S.ent_at(dep, c, gg), q))
  Arr.Arr.DPair<
    {U32.to_nat(t) == List.length(&2, U32, D) : Nat},
    Arr.Arr.DPair<
      {SP.cells(m_end, S.ne_at(dep, c, gg), U32.to_nat(t)) == D : +List<U32>},
      Arr.Arr.DPair<
        {U32.to_nat(oq) == Nat.add(U32.to_nat(dst), SP.sc_psum(m_end, dep, c, gg, R, q)) : Nat},
        Arr.Arr.DPair<
          {U32.to_nat(kq) == SP.count_u32(r, R) : Nat},
          Arr.Arr.DPair<
            {SP.cells(m_end, oq, U32.to_nat(kq)) == SP.filter_fb(m0, c, g, r, S) : +List<U32>},
            {SP.cnt_inv(m_end, dep, c, gg) == True{} : Bool}>>>>>

# Intermediate state bundle after `cnt` + `offsets` (`m1` and `m2`) ready for `scatter`.
def SP.PartM2Ready(+d: Nat, +m0: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32) -> Data:
  +m1 = SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0)
  +t = U32.and(EV.EV.vget(m1, S.pkcell(c, gg)), 4095)
  +T = U32.to_nat(t)
  +m2 = SP.offsv_run(t, dep, dst, c, gg, m1)
  +S = SP.cells(m0, sb, U32.to_nat(n))
  +R = SP.map_fb(m0, c, g, S)
  +D = SP.dedup_first(R)
  Arr.Arr.DPair<
    EV.EV.TDepth(d, m1),
    Arr.Arr.DPair<
      EV.EV.TDepth(d, m2),
      Arr.Arr.DPair<
        SP.CntPost(m0, m1, g, sb, n, dep, c, gg),
        Arr.Arr.DPair<
          {U32.is_lt(0, t) == True{} : Bool},
          Arr.Arr.DPair<
            {U32.is_lt(t, 256) == True{} : Bool},
            Arr.Arr.DPair<
              {Nat.is_le(Nat.add(U32.to_nat(dst), SP.psum(m1, dep, c, gg, T)),
                         U32.to_nat(G.total_size(c, gg))) == True{} : Bool},
              Arr.Arr.DPair<
                {SP.ne_lt_255(m1, dep, c, gg, T) == True{} : Bool},
                Arr.Arr.DPair<
                  {SP.ne_nodup(m1, dep, c, gg, T) == True{} : Bool},
                  Arr.Arr.DPair<
                    {SP.cells(m2, sb, U32.to_nat(n)) == S : +List<U32>},
                    Arr.Arr.DPair<
                      {SP.map_fb(m2, c, g, SP.cells(m2, sb, U32.to_nat(n))) == R : +List<U32>},
                      Arr.Arr.DPair<
                        {SP.cells(m2, S.ne_at(dep, c, gg), T) == D : +List<U32>},
                        Arr.Arr.DPair<
                          {SP.ne_lt_255(m2, dep, c, gg, T) == True{} : Bool},
                          Arr.Arr.DPair<
                            {SP.ne_nodup(m2, dep, c, gg, T) == True{} : Bool},
                            Arr.Arr.DPair<
                              {SP.list_subset(SP.map_fb(m2, c, g, SP.cells(m2, sb, U32.to_nat(n))),
                                              SP.cells(m2, S.ne_at(dep, c, gg), T)) == True{} : Bool},
                              Arr.Arr.DPair<
                                {SP.sc_psum(m2, dep, c, gg, SP.map_fb(m2, c, g, SP.cells(m2, sb, U32.to_nat(n))), T)
                                 == U32.to_nat(n) : Nat},
                                {SP.sc_cur_init(T, m2, dep, dst, c, gg,
                                   SP.map_fb(m2, c, g, SP.cells(m2, sb, U32.to_nat(n)))) == True{} : Bool}>>>>>>>>>>>>>>>

def SP.part_m2_ready(+d: Nat, +m0: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0)) ->
  SP.PartM2Ready(d, m0, g, sb, n, dep, dst, c, gg):
  +N = U32.to_nat(n)
  +S = SP.cells(m0, sb, N)
  +R = SP.map_fb(m0, c, g, S)
  +D = SP.dedup_first(R)
  +m1 = SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0)
  +t = U32.and(EV.EV.vget(m1, S.pkcell(c, gg)), 4095)
  +T = U32.to_nat(t)
  +m2 = SP.offsv_run(t, dep, dst, c, gg, m1)
  +hd1 = SP.cntv_run_depth(d, g, sb, n, SP.noskip(), dep, c, gg, m0, hd)
  +hd2 = SP.offsv_run_depth(d, t, dep, dst, c, gg, m1, hd1)
  +hsb_nat = SP.nat_lt_of_u32(sb, G.off_cnt(c, gg), hsb_lo)
  +hpost1 = SP.dfst(
              SP.CntPost(m0, m1, g, sb, n, dep, c, gg),
              {EV.EV.vget(m1, sb) == EV.EV.vget(m0, sb) : U32},
              SP.cntv_run_spec(d, m0, g, sb, n, dep, c, gg, sb,
                hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
                hids, hfb, hinv, hd,
                SP.zf_of_lt_cnt(d, c, gg, sb, hlay, hdlt, hfit, hsb_nat),
                SP.cnt_disj_of_lt_cnt(dep, c, gg, sb, hlay, hdep, hsb_nat)))
  +ht_len = SP.cp_tlen(m0, m1, g, sb, n, dep, c, gg, hpost1)
  +hdirty1 = SP.cp_dirty(m0, m1, g, sb, n, dep, c, gg, hpost1)
  +hne1 = SP.cp_ne(m0, m1, g, sb, n, dep, c, gg, hpost1)
  +hcm1 = SP.cp_cm(m0, m1, g, sb, n, dep, c, gg, hpost1)
  +eRlen : {List.length(&2, U32, R) == N : Nat} =
    Equal.trans(Nat, List.length(&2, U32, R), List.length(&2, U32, S), N,
      SP.len_map_fb(m0, c, g, S), SP.len_cells_from(N, m0, sb, 0n))
  +htpos : {U32.is_lt(0, t) == True{} : Bool} =
    SP.u32_lt_of_nat(0, t,
      SP.nat_lt_eq_r(0n, List.length(&2, U32, D), T, Equal.sym(Nat, T, List.length(&2, U32, D), ht_len),
        SP.dedup_len_pos(R,
          SP.nat_lt_eq_r(0n, N, List.length(&2, U32, R),
            Equal.sym(Nat, List.length(&2, U32, R), N, eRlen), SP.nat_lt_of_u32(0, n, hnpos)))))
  +hT_le243 : {Nat.is_le(T, U32.to_nat(243)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(U32.to_nat(243), List.length(&2, U32, D), T,
      Equal.sym(Nat, T, List.length(&2, U32, D), ht_len), SP.dedup_len_le_243(R, hfb))
  +ht256 : {U32.is_lt(t, 256) == True{} : Bool} =
    SP.u32_lt_of_nat(t, 256,
      NatProof.Nat.is_le_lt_trans(T, U32.to_nat(243), U32.to_nat(256), hT_le243, SP.nat_lt_of_u32(243, 256, {==})))
  +hD_lt255 = SP.list_all_lt_mono(243, 255, D, {==}, SP.dedup_all_lt(243, R, hfb))
  +hlt255_1 : {SP.ne_lt_255(m1, dep, c, gg, T) == True{} : Bool} =
    SP.ne_lt_255_of_cells(T, m1, dep, c, gg,
      Equal.trans(Bool, SP.list_all_lt(255, SP.cells(m1, S.ne_at(dep, c, gg), T)),
        SP.list_all_lt(255, D), True{},
        Equal.cong(+List<U32>, Bool, z => SP.list_all_lt(255, z),
          SP.cells(m1, S.ne_at(dep, c, gg), T), D, hne1), hD_lt255))
  +hnd_1 : {SP.ne_nodup(m1, dep, c, gg, T) == True{} : Bool} =
    SP.ne_nodup_of_cells(T, m1, dep, c, gg,
      Equal.trans(Bool, SP.list_nodup(SP.cells(m1, S.ne_at(dep, c, gg), T)),
        SP.list_nodup(D), True{},
        Equal.cong(+List<U32>, Bool, z => SP.list_nodup(z),
          SP.cells(m1, S.ne_at(dep, c, gg), T), D, hne1), SP.dedup_nodup(R)))
  +escp1_N : {SP.sc_psum(m1, dep, c, gg, R, T) == N : Nat} =
    Equal.trans(Nat, SP.sc_psum(m1, dep, c, gg, R, T), SP.sum_counts(R, D), N,
      Equal.trans(Nat, SP.sc_psum(m1, dep, c, gg, R, T),
        SP.sum_counts(R, SP.cells(m1, S.ne_at(dep, c, gg), T)), SP.sum_counts(R, D),
        SP.sc_psum_eq_sum_counts(T, m1, dep, c, gg, R),
        Equal.cong(+List<U32>, Nat, z => SP.sum_counts(R, z),
          SP.cells(m1, S.ne_at(dep, c, gg), T), D, hne1)),
      Equal.trans(Nat, SP.sum_counts(R, D), List.length(&2, U32, R), N,
        SP.sum_counts_cover(R, D, SP.dedup_nodup(R), SP.list_subset_self_dedup(R)), eRlen))
  +epsum1_N : {SP.psum(m1, dep, c, gg, T) == N : Nat} =
    Equal.trans(Nat, SP.psum(m1, dep, c, gg, T), SP.sc_psum(m1, dep, c, gg, R, T), N,
      SP.psum_eq_sc_psum(T, m1, dep, c, gg, R, T, NatProof.Nat.is_le_refl(T), hlt255_1, hcm1), escp1_N)
  +hn65 = SP.u32_le_lt_trans(n, c, 65536, hnle, hc)
  +hn30 = SP.u32_lt_trans(n, 65536, 1073741824, hn65, {==})
  +hdst30 = SP.u32_lt_trans(dst, G.off_cnt(c, gg), 1073741824, hdst_lt, GL.GL.off_cnt_lt(c, gg, hlay))
  +hsum : {Nat.is_le(Nat.add(U32.to_nat(dst), SP.psum(m1, dep, c, gg, T)),
                     U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(U32.to_nat(G.total_size(c, gg)),
      U32.to_nat(U32.add(dst, n)), Nat.add(U32.to_nat(dst), SP.psum(m1, dep, c, gg, T)),
      Equal.trans(Nat, U32.to_nat(U32.add(dst, n)), Nat.add(U32.to_nat(dst), N),
        Nat.add(U32.to_nat(dst), SP.psum(m1, dep, c, gg, T)),
        GL.GL.add_nat(dst, n, hdst30, hn30),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dst), z), N, SP.psum(m1, dep, c, gg, T),
          Equal.sym(Nat, SP.psum(m1, dep, c, gg, T), N, epsum1_N))),
      NatProof.Nat.is_le_trans(U32.to_nat(U32.add(dst, n)), U32.to_nat(G.off_cnt(c, gg)),
        U32.to_nat(G.total_size(c, gg)),
        SP.nat_le_of_u32(U32.add(dst, n), G.off_cnt(c, gg), hdst_hi), SP.off_cnt_le_total(c, gg, hlay)))
  +eS2 : {SP.cells(m2, sb, N) == S : +List<U32>} =
    Equal.trans(+List<U32>, SP.cells(m2, sb, N), SP.cells(m1, sb, N), S,
      SP.cells_sb_eq_offs(N, d, t, dep, dst, c, gg, sb, n, m1, 0n,
        hlay, hdlt, hfit, hdep, hc, hnle, hsb_lo, hsb_hi, htpos, ht256, hlt255_1, hnd_1, hd1,
        NatProof.Nat.is_le_refl(N)),
      SP.cells_sb_eq_cnt(N, d, m0, g, sb, n, dep, c, gg, 0n,
        hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
        hids, hfb, hinv, hd, NatProof.Nat.is_le_refl(N)))
  +eR2 : {SP.map_fb(m2, c, g, SP.cells(m2, sb, N)) == R : +List<U32>} =
    Equal.trans(+List<U32>, SP.map_fb(m2, c, g, SP.cells(m2, sb, N)), SP.map_fb(m2, c, g, S), R,
      Equal.cong(+List<U32>, +List<U32>, z => SP.map_fb(m2, c, g, z), SP.cells(m2, sb, N), S, eS2),
      SP.map_fb_eq_m2(d, m0, g, sb, n, dep, dst, c, gg, t, S,
        hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
        hids, hfb, hinv, hd, htpos, ht256, hlt255_1, hnd_1, hids))
  +ene21 : {SP.cells(m2, S.ne_at(dep, c, gg), T) == SP.cells(m1, S.ne_at(dep, c, gg), T) : +List<U32>} =
    SP.ne_cells_eq_offs(T, d, t, dep, dst, c, gg, m1, 0n,
      hlay, hdlt, hfit, hdep, htpos, ht256, hlt255_1, hnd_1, hd1, NatProof.Nat.is_le_refl(T))
  +ene2 : {SP.cells(m2, S.ne_at(dep, c, gg), T) == D : +List<U32>} =
    Equal.trans(+List<U32>, SP.cells(m2, S.ne_at(dep, c, gg), T),
      SP.cells(m1, S.ne_at(dep, c, gg), T), D, ene21, hne1)
  +hlt255_2 : {SP.ne_lt_255(m2, dep, c, gg, T) == True{} : Bool} =
    SP.ne_lt_255_of_cells(T, m2, dep, c, gg,
      Equal.trans(Bool, SP.list_all_lt(255, SP.cells(m2, S.ne_at(dep, c, gg), T)),
        SP.list_all_lt(255, D), True{},
        Equal.cong(+List<U32>, Bool, z => SP.list_all_lt(255, z),
          SP.cells(m2, S.ne_at(dep, c, gg), T), D, ene2), hD_lt255))
  +hnd_2 : {SP.ne_nodup(m2, dep, c, gg, T) == True{} : Bool} =
    SP.ne_nodup_of_cells(T, m2, dep, c, gg,
      Equal.trans(Bool, SP.list_nodup(SP.cells(m2, S.ne_at(dep, c, gg), T)),
        SP.list_nodup(D), True{},
        Equal.cong(+List<U32>, Bool, z => SP.list_nodup(z),
          SP.cells(m2, S.ne_at(dep, c, gg), T), D, ene2), SP.dedup_nodup(R)))
  +hsub2 : {SP.list_subset(SP.map_fb(m2, c, g, SP.cells(m2, sb, N)),
                           SP.cells(m2, S.ne_at(dep, c, gg), T)) == True{} : Bool} =
    Equal.trans(Bool,
      SP.list_subset(SP.map_fb(m2, c, g, SP.cells(m2, sb, N)), SP.cells(m2, S.ne_at(dep, c, gg), T)),
      SP.list_subset(R, D), True{},
      Equal.trans(Bool,
        SP.list_subset(SP.map_fb(m2, c, g, SP.cells(m2, sb, N)), SP.cells(m2, S.ne_at(dep, c, gg), T)),
        SP.list_subset(R, SP.cells(m2, S.ne_at(dep, c, gg), T)),
        SP.list_subset(R, D),
        Equal.cong(+List<U32>, Bool, z => SP.list_subset(z, SP.cells(m2, S.ne_at(dep, c, gg), T)),
          SP.map_fb(m2, c, g, SP.cells(m2, sb, N)), R, eR2),
        Equal.cong(+List<U32>, Bool, z => SP.list_subset(R, z),
          SP.cells(m2, S.ne_at(dep, c, gg), T), D, ene2)),
      SP.list_subset_self_dedup(R))
  +hsum2_N : {SP.sc_psum(m2, dep, c, gg, SP.map_fb(m2, c, g, SP.cells(m2, sb, N)), T) == N : Nat} =
    Equal.trans(Nat,
      SP.sc_psum(m2, dep, c, gg, SP.map_fb(m2, c, g, SP.cells(m2, sb, N)), T),
      SP.sc_psum(m2, dep, c, gg, R, T), N,
      Equal.cong(+List<U32>, Nat, z => SP.sc_psum(m2, dep, c, gg, z, T),
        SP.map_fb(m2, c, g, SP.cells(m2, sb, N)), R, eR2),
      Equal.trans(Nat, SP.sc_psum(m2, dep, c, gg, R, T), SP.sc_psum(m1, dep, c, gg, R, T), N,
        SP.sc_psum_eq_offs(T, d, t, dep, dst, c, gg, m1, R,
          hlay, hdlt, hfit, hdep, htpos, ht256, hlt255_1, hnd_1, hd1, NatProof.Nat.is_le_refl(T)), escp1_N))
  +hcur_init2 : {SP.sc_cur_init(T, m2, dep, dst, c, gg, SP.map_fb(m2, c, g, SP.cells(m2, sb, N))) == True{} : Bool} =
    Equal.trans(Bool,
      SP.sc_cur_init(T, m2, dep, dst, c, gg, SP.map_fb(m2, c, g, SP.cells(m2, sb, N))),
      SP.sc_cur_init(T, m2, dep, dst, c, gg, R), True{},
      Equal.cong(+List<U32>, Bool, z => SP.sc_cur_init(T, m2, dep, dst, c, gg, z),
        SP.map_fb(m2, c, g, SP.cells(m2, sb, N)), R, eR2),
      SP.sc_cur_init_of_offs(T, d, t, dep, dst, c, gg, m1, R,
        hlay, hdlt, hfit, hdep, htpos, ht256, hsum, hlt255_1, hnd_1, hcm1, hd1, NatProof.Nat.is_le_refl(T)))
  Arr.DPair{hd1, Arr.DPair{hd2, Arr.DPair{hpost1, Arr.DPair{htpos, Arr.DPair{ht256, Arr.DPair{hsum,
    Arr.DPair{hlt255_1, Arr.DPair{hnd_1, Arr.DPair{eS2, Arr.DPair{eR2, Arr.DPair{ene2,
      Arr.DPair{hlt255_2, Arr.DPair{hnd_2, Arr.DPair{hsub2, Arr.DPair{hsum2_N, hcur_init2}}}}}}}}}}}}}}}

# Pure-view combined partition postcondition at any `q < List.length(dedup_first(R))`.
def SP.partv_run_ok_go(+d: Nat, +m0: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +q: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hq: {Nat.is_lt(q, List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))))) == True{} : Bool},
    rdy: SP.PartM2Ready(d, m0, g, sb, n, dep, dst, c, gg)) ->
  SP.PartPost(m0, SP.partv_run(g, sb, n, dep, dst, c, gg, m0), g, sb, n, dep, dst, c, gg, q):
  match rdy:
    case Arr.DPair{+hd1, Arr.DPair{+hd2, Arr.DPair{+hpost1, Arr.DPair{+htpos, Arr.DPair{+ht256,
         Arr.DPair{+hsum, Arr.DPair{+hlt255_1, Arr.DPair{+hnd_1, Arr.DPair{+eS2, Arr.DPair{+eR2,
         Arr.DPair{+ene2, Arr.DPair{+hlt255_2, Arr.DPair{+hnd_2, Arr.DPair{+hsub2,
         Arr.DPair{+hsum2_N, +hcur_init2}}}}}}}}}}}}}}}:
      +N = U32.to_nat(n)
      +S = SP.cells(m0, sb, N)
      +R = SP.map_fb(m0, c, g, S)
      +D = SP.dedup_first(R)
      +m1 = SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0)
      +t1 = U32.and(EV.EV.vget(m1, S.pkcell(c, gg)), 4095)
      +T = U32.to_nat(t1)
      +m2 = SP.offsv_run(t1, dep, dst, c, gg, m1)
      +m3 = SP.scv_run(g, sb, n, dep, dst, c, gg, m2)
      +ht1_len = SP.cp_tlen(m0, m1, g, sb, n, dep, c, gg, hpost1)
      +hdirty1 = SP.cp_dirty(m0, m1, g, sb, n, dep, c, gg, hpost1)
      +hne1 = SP.cp_ne(m0, m1, g, sb, n, dep, c, gg, hpost1)
      +hcm1 = SP.cp_cm(m0, m1, g, sb, n, dep, c, gg, hpost1)
      +hids2 : {SP.list_all_lt(c, SP.cells(m2, sb, N)) == True{} : Bool} =
        Equal.trans(Bool, SP.list_all_lt(c, SP.cells(m2, sb, N)), SP.list_all_lt(c, S), True{},
          Equal.cong(+List<U32>, Bool, z => SP.list_all_lt(c, z), SP.cells(m2, sb, N), S, eS2), hids)
      +hT256 = NatProof.Nat.is_le_of_lt(T, U32.to_nat(256), SP.nat_lt_of_u32(t1, 256, ht256))
      +hqT : {Nat.is_lt(q, T) == True{} : Bool} =
        SP.nat_lt_eq_r(q, List.length(&2, U32, D), T, Equal.sym(Nat, T, List.length(&2, U32, D), ht1_len), hq)
      +hq256_nat = NatProof.Nat.is_lt_le_trans(q, T, U32.to_nat(256), hqT, hT256)
      +kq_u = U32.from_nat(q)
      +hkq256 = SP.from_nat_lt_u32(9n, q, 256, {==}, hq256_nat, {==})
      +epk2 : {EV.EV.vget(m2, S.pkcell(c, gg)) == EV.EV.vget(m1, S.pkcell(c, gg)) : U32} =
        SP.offsv_run_frame(d, t1, dep, dst, c, gg, m1, S.pkcell(c, gg),
          hlay, hdlt, hfit, hdep, htpos, ht256, hlt255_1, hnd_1, hd1,
          SP.qgen600_zf(d, c, gg, 0, hlay, hdlt, hfit, {==}),
          SP.offs_disj_pkcell(T, m1, dep, c, gg, 0n, T, hlay, hdep, hT256, NatProof.Nat.is_le_refl(T), hlt255_1))
      +spec_pk = SP.scv_run_spec(d, m2, g, sb, n, dep, dst, c, gg, T, S.pkcell(c, gg),
                   hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
                   hdisj_sd, hids2, hlt255_2, hnd_2, hsub2, hsum2_N, hcur_init2, hd2,
                   SP.qgen600_zf(d, c, gg, 0, hlay, hdlt, hfit, {==}),
                   SP.sc_disj_pkcell(dep, dst, n, c, gg, hlay, hdep, hdst_hi))
      +hinv_sc = SP.dfst({SP.sc_inv(T, m2, m3, c, g, dep, dst, gg, sb, N, N) == True{} : Bool},
                   {EV.EV.vget(m3, S.pkcell(c, gg)) == EV.EV.vget(m2, S.pkcell(c, gg)) : U32}, spec_pk)
      +epk3 = SP.dsnd({SP.sc_inv(T, m2, m3, c, g, dep, dst, gg, sb, N, N) == True{} : Bool},
                {EV.EV.vget(m3, S.pkcell(c, gg)) == EV.EV.vget(m2, S.pkcell(c, gg)) : U32}, spec_pk)
      +t3 = U32.and(EV.EV.vget(m3, S.pkcell(c, gg)), 4095)
      +et31 : {t3 == t1 : U32} =
        Equal.cong(U32, U32, z => U32.and(z, 4095),
          EV.EV.vget(m3, S.pkcell(c, gg)), EV.EV.vget(m1, S.pkcell(c, gg)),
          Equal.trans(U32, EV.EV.vget(m3, S.pkcell(c, gg)), EV.EV.vget(m2, S.pkcell(c, gg)),
            EV.EV.vget(m1, S.pkcell(c, gg)), epk3, epk2))
      +g1 : {U32.to_nat(t3) == List.length(&2, U32, D) : Nat} =
        Equal.trans(Nat, U32.to_nat(t3), T, List.length(&2, U32, D),
          Equal.cong(U32, Nat, z => U32.to_nat(z), t3, t1, et31), ht1_len)
      +ene32 : {SP.cells(m3, S.ne_at(dep, c, gg), T) == SP.cells(m2, S.ne_at(dep, c, gg), T) : +List<U32>} =
        SP.ne_cells_eq_sc(T, d, m2, g, sb, n, dep, dst, c, gg, T, 0n,
          hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
          hdisj_sd, hids2, hlt255_2, hnd_2, hsub2, hsum2_N, hcur_init2, hd2, hT256, NatProof.Nat.is_le_refl(T))
      +g2 : {SP.cells(m3, S.ne_at(dep, c, gg), U32.to_nat(t3)) == D : +List<U32>} =
        Equal.trans(+List<U32>,
          SP.cells(m3, S.ne_at(dep, c, gg), U32.to_nat(t3)),
          SP.cells(m3, S.ne_at(dep, c, gg), T), D,
          Equal.cong(Nat, +List<U32>, z => SP.cells(m3, S.ne_at(dep, c, gg), z),
            U32.to_nat(t3), T, Equal.cong(U32, Nat, z => U32.to_nat(z), t3, t1, et31)),
          Equal.trans(+List<U32>, SP.cells(m3, S.ne_at(dep, c, gg), T),
            SP.cells(m2, S.ne_at(dep, c, gg), T), D, ene32, ene2))
      +rq1 = EV.EV.vget(m1, EP.EP.at(S.ne_at(dep, c, gg), q))
      +rq2 = EV.EV.vget(m2, EP.EP.at(S.ne_at(dep, c, gg), q))
      +rq3 = EV.EV.vget(m3, EP.EP.at(S.ne_at(dep, c, gg), q))
      +erq21 : {rq2 == rq1 : U32} =
        SP.ne_at_eq_offs(d, t1, dep, dst, c, gg, m1, q,
          hlay, hdlt, hfit, hdep, htpos, ht256, hlt255_1, hnd_1, hd1, hqT)
      +erq32 : {rq3 == rq2 : U32} =
        SP.dsnd(
          {SP.sc_inv(T, m2, m3, c, g, dep, dst, gg, sb, N, N) == True{} : Bool},
          {rq3 == rq2 : U32},
          SP.scv_run_spec(d, m2, g, sb, n, dep, dst, c, gg, T, EP.EP.at(S.ne_at(dep, c, gg), q),
            hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
            hdisj_sd, hids2, hlt255_2, hnd_2, hsub2, hsum2_N, hcur_init2, hd2,
            SP.ne_zf(d, dep, c, gg, kq_u, hlay, hdlt, hfit, hdep, hkq256),
            SP.sc_disj_ne_cell(dep, dst, n, c, gg, kq_u, hlay, hdep, hdst_hi, hkq256)))
      +erq31 : {rq3 == rq1 : U32} = Equal.trans(U32, rq3, rq2, rq1, erq32, erq21)
      +oc = SP.offsv_run_ok(d, t1, dep, dst, c, gg, m1, q,
              hlay, hdlt, hfit, hdep, htpos, ht256, hsum, hlt255_1, hnd_1, hd1, hqT)
      +eo2_nat = SP.oc_off_nat(m1, m2, dep, dst, c, gg, q, oc)
      +eent2 = SP.oc_ent_cnt(m1, m2, dep, dst, c, gg, q, oc)
      +oq2 = EV.EV.vget(m2, EP.EP.at(S.off_at(dep, c, gg), q))
      +oq3 = EV.EV.vget(m3, EP.EP.at(S.off_at(dep, c, gg), q))
      +eoq32 : {oq3 == oq2 : U32} =
        SP.dsnd(
          {SP.sc_inv(T, m2, m3, c, g, dep, dst, gg, sb, N, N) == True{} : Bool},
          {oq3 == oq2 : U32},
          SP.scv_run_spec(d, m2, g, sb, n, dep, dst, c, gg, T, EP.EP.at(S.off_at(dep, c, gg), q),
            hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
            hdisj_sd, hids2, hlt255_2, hnd_2, hsub2, hsum2_N, hcur_init2, hd2,
            SP.off_zf(d, dep, c, gg, kq_u, hlay, hdlt, hfit, hdep, hkq256),
            SP.sc_disj_off_cell(dep, dst, n, c, gg, kq_u, hlay, hdep, hdst_hi, hkq256)))
      +kq2 = EV.EV.vget(m2, EP.EP.at(S.ent_at(dep, c, gg), q))
      +kq3 = EV.EV.vget(m3, EP.EP.at(S.ent_at(dep, c, gg), q))
      +ekq32 : {kq3 == kq2 : U32} =
        SP.dsnd(
          {SP.sc_inv(T, m2, m3, c, g, dep, dst, gg, sb, N, N) == True{} : Bool},
          {kq3 == kq2 : U32},
          SP.scv_run_spec(d, m2, g, sb, n, dep, dst, c, gg, T, EP.EP.at(S.ent_at(dep, c, gg), q),
            hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
            hdisj_sd, hids2, hlt255_2, hnd_2, hsub2, hsum2_N, hcur_init2, hd2,
            SP.ent_zf(d, dep, c, gg, kq_u, hlay, hdlt, hfit, hdep, hkq256),
            SP.sc_disj_ent_cell(dep, dst, n, c, gg, kq_u, hlay, hdep, hdst_hi, hkq256)))
      +hq_le_T = NatProof.Nat.is_le_of_lt(q, T, hqT)
      +eps12 : {SP.psum(m1, dep, c, gg, q) == SP.sc_psum(m2, dep, c, gg, R, q) : Nat} =
        Equal.trans(Nat, SP.psum(m1, dep, c, gg, q),
          SP.sc_psum(m1, dep, c, gg, R, q), SP.sc_psum(m2, dep, c, gg, R, q),
          SP.psum_eq_sc_psum(q, m1, dep, c, gg, R, T, hq_le_T, hlt255_1, hcm1),
          Equal.sym(Nat, SP.sc_psum(m2, dep, c, gg, R, q), SP.sc_psum(m1, dep, c, gg, R, q),
            SP.sc_psum_eq_offs(q, d, t1, dep, dst, c, gg, m1, R,
              hlay, hdlt, hfit, hdep, htpos, ht256, hlt255_1, hnd_1, hd1, hq_le_T)))
      +eps32 : {SP.sc_psum(m3, dep, c, gg, R, q) == SP.sc_psum(m2, dep, c, gg, R, q) : Nat} =
        SP.sc_psum_eq_sc(q, d, m2, g, sb, n, dep, dst, c, gg, T, R,
          hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
          hdisj_sd, hids2, hlt255_2, hnd_2, hsub2, hsum2_N, hcur_init2, hd2, hT256, hq_le_T)
      +g3 : {U32.to_nat(oq3) == Nat.add(U32.to_nat(dst), SP.sc_psum(m3, dep, c, gg, R, q)) : Nat} =
        Equal.trans(Nat, U32.to_nat(oq3), U32.to_nat(oq2),
          Nat.add(U32.to_nat(dst), SP.sc_psum(m3, dep, c, gg, R, q)),
          Equal.cong(U32, Nat, z => U32.to_nat(z), oq3, oq2, eoq32),
          Equal.trans(Nat, U32.to_nat(oq2),
            Nat.add(U32.to_nat(dst), SP.psum(m1, dep, c, gg, q)),
            Nat.add(U32.to_nat(dst), SP.sc_psum(m3, dep, c, gg, R, q)),
            eo2_nat,
            Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dst), z),
              SP.psum(m1, dep, c, gg, q), SP.sc_psum(m3, dep, c, gg, R, q),
              Equal.trans(Nat, SP.psum(m1, dep, c, gg, q),
                SP.sc_psum(m2, dep, c, gg, R, q), SP.sc_psum(m3, dep, c, gg, R, q),
                eps12, Equal.sym(Nat, SP.sc_psum(m3, dep, c, gg, R, q), SP.sc_psum(m2, dep, c, gg, R, q), eps32)))))
      +hrq1_255 = SP.ne_lt_255_at(m1, dep, c, gg, T, q, hlt255_1, hqT)
      +g4 : {U32.to_nat(kq3) == SP.count_u32(rq3, R) : Nat} =
        Equal.trans(Nat, U32.to_nat(kq3),
          U32.to_nat(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), rq1))),
          SP.count_u32(rq3, R),
          Equal.cong(U32, Nat, z => U32.to_nat(z), kq3,
            EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), rq1)),
            Equal.trans(U32, kq3, kq2, EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), rq1)), ekq32, eent2)),
          Equal.trans(Nat,
            U32.to_nat(EV.EV.vget(m1, U32.add(S.cnt_at(dep, c, gg), rq1))),
            SP.count_u32(rq1, R), SP.count_u32(rq3, R),
            SP.cnt_matches_at(255n, m1, dep, c, gg, R, rq1, {==}, hcm1, SP.nat_lt_of_u32(rq1, 255, hrq1_255)),
            Equal.cong(U32, Nat, z => SP.count_u32(z, R), rq1, rq3, Equal.sym(U32, rq3, rq1, erq31))))
      +R2 = SP.map_fb(m2, c, g, SP.cells(m2, sb, N))
      +sq2 = U32.add(dst, U32.from_nat(SP.sc_psum(m2, dep, c, gg, R2, q)))
      +cnt2 = SP.count_u32(rq2, R2)
      +atq = SP.sc_inv_at(T, m2, m3, c, g, dep, dst, gg, sb, N, N, q, hinv_sc, hqT)
      +ebuc2 = SP.dsnd(
                 {U32.to_nat(EV.EV.vget(m3, U32.add(S.cur_at(dep, c, gg), rq2)))
                  == Nat.add(cnt2, Nat.add(U32.to_nat(dst), SP.sc_psum(m2, dep, c, gg, R2, q))) : Nat},
                 {SP.cells(m3, sq2, cnt2) == SP.filter_fb(m2, c, g, rq2, SP.cells(m2, sb, N)) : +List<U32>}, atq)
      +ps2 = SP.sc_psum(m2, dep, c, gg, R2, q)
      +hn65 = SP.u32_le_lt_trans(n, c, 65536, hnle, hc)
      +hdst30 = SP.u32_lt_trans(dst, G.off_cnt(c, gg), 1073741824, hdst_lt, GL.GL.off_cnt_lt(c, gg, hlay))
      +hps2_le_N : {Nat.is_le(ps2, N) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(ps2, SP.sc_psum(m2, dep, c, gg, R2, T), N, hsum2_N,
          SP.sc_psum_mono(m2, dep, c, gg, R2, q, T, hq_le_T))
      +hps2_65 : {Nat.is_lt(ps2, U32.to_nat(65536)) == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(ps2, N, U32.to_nat(65536), hps2_le_N, SP.nat_lt_of_u32(n, 65536, hn65))
      +efn_ps2 = SP.u32_from_nat_to_nat(17n, ps2, 65536, {==}, hps2_65, {==})
      +hfn_ps2_30 = SP.u32_lt_trans(U32.from_nat(ps2), 65536, 1073741824,
                      SP.from_nat_lt_u32(17n, ps2, 65536, {==}, hps2_65, {==}), {==})
      +esq2_nat : {U32.to_nat(sq2) == Nat.add(U32.to_nat(dst), ps2) : Nat} =
        Equal.trans(Nat, U32.to_nat(sq2), Nat.add(U32.to_nat(dst), U32.to_nat(U32.from_nat(ps2))),
          Nat.add(U32.to_nat(dst), ps2), GL.GL.add_nat(dst, U32.from_nat(ps2), hdst30, hfn_ps2_30),
          Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dst), z), U32.to_nat(U32.from_nat(ps2)), ps2, efn_ps2))
      +eps2_R : {ps2 == SP.sc_psum(m2, dep, c, gg, R, q) : Nat} =
        Equal.cong(+List<U32>, Nat, z => SP.sc_psum(m2, dep, c, gg, z, q), R2, R, eR2)
      +eoq3_sq2 : {oq3 == sq2 : U32} =
        SP.u32_eq_of_to_nat_eq(oq3, sq2,
          Equal.trans(Nat, U32.to_nat(oq3), Nat.add(U32.to_nat(dst), ps2), U32.to_nat(sq2),
            Equal.trans(Nat, U32.to_nat(oq3),
              Nat.add(U32.to_nat(dst), SP.sc_psum(m3, dep, c, gg, R, q)),
              Nat.add(U32.to_nat(dst), ps2), g3,
              Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dst), z),
                SP.sc_psum(m3, dep, c, gg, R, q), ps2,
                Equal.trans(Nat, SP.sc_psum(m3, dep, c, gg, R, q),
                  SP.sc_psum(m2, dep, c, gg, R, q), ps2, eps32,
                  Equal.sym(Nat, ps2, SP.sc_psum(m2, dep, c, gg, R, q), eps2_R)))),
            Equal.sym(Nat, U32.to_nat(sq2), Nat.add(U32.to_nat(dst), ps2), esq2_nat)))
      +ekq3_cnt2 : {U32.to_nat(kq3) == cnt2 : Nat} =
        Equal.trans(Nat, U32.to_nat(kq3), SP.count_u32(rq3, R), cnt2, g4,
          Equal.trans(Nat, SP.count_u32(rq3, R), SP.count_u32(rq2, R), cnt2,
            Equal.cong(U32, Nat, z => SP.count_u32(z, R), rq3, rq2, erq32),
            Equal.cong(+List<U32>, Nat, z => SP.count_u32(rq2, z), R, R2, Equal.sym(+List<U32>, R2, R, eR2))))
      +efilt : {SP.filter_fb(m2, c, g, rq2, SP.cells(m2, sb, N)) == SP.filter_fb(m0, c, g, rq3, S) : +List<U32>} =
        Equal.trans(+List<U32>,
          SP.filter_fb(m2, c, g, rq2, SP.cells(m2, sb, N)),
          SP.filter_fb(m0, c, g, rq2, S),
          SP.filter_fb(m0, c, g, rq3, S),
          Equal.trans(+List<U32>,
            SP.filter_fb(m2, c, g, rq2, SP.cells(m2, sb, N)),
            SP.filter_fb(m2, c, g, rq2, S),
            SP.filter_fb(m0, c, g, rq2, S),
            Equal.cong(+List<U32>, +List<U32>, z => SP.filter_fb(m2, c, g, rq2, z), SP.cells(m2, sb, N), S, eS2),
            SP.filter_fb_eq_m2(d, m0, g, sb, n, dep, dst, c, gg, t1, rq2, S,
              hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
              hids, hfb, hinv, hd, htpos, ht256, hlt255_1, hnd_1, hids)),
          Equal.cong(U32, +List<U32>, z => SP.filter_fb(m0, c, g, z, S), rq2, rq3, Equal.sym(U32, rq3, rq2, erq32)))
      +g5 : {SP.cells(m3, oq3, U32.to_nat(kq3)) == SP.filter_fb(m0, c, g, rq3, S) : +List<U32>} =
        Equal.trans(+List<U32>,
          SP.cells(m3, oq3, U32.to_nat(kq3)), SP.cells(m3, sq2, cnt2), SP.filter_fb(m0, c, g, rq3, S),
          Equal.trans(+List<U32>, SP.cells(m3, oq3, U32.to_nat(kq3)), SP.cells(m3, sq2, U32.to_nat(kq3)),
            SP.cells(m3, sq2, cnt2),
            Equal.cong(U32, +List<U32>, z => SP.cells(m3, z, U32.to_nat(kq3)), oq3, sq2, eoq3_sq2),
            Equal.cong(Nat, +List<U32>, z => SP.cells(m3, sq2, z), U32.to_nat(kq3), cnt2, ekq3_cnt2)),
          Equal.trans(+List<U32>, SP.cells(m3, sq2, cnt2),
            SP.filter_fb(m2, c, g, rq2, SP.cells(m2, sb, N)), SP.filter_fb(m0, c, g, rq3, S), ebuc2, efilt))
      +hinv1 = SP.cnt_inv_of_post(m0, m1, g, sb, n, dep, c, gg, hfb, hpost1)
      +hinv1_t : {Bool.and(U32.is_lt(t1, 255),
                    Bool.and(SP.ne_lt_255(m1, dep, c, gg, T),
                             SP.cnt_zero_outside_go(m1, m1, dep, c, gg, T, 0n, 255n))) == True{} : Bool} =
        Equal.trans(Bool,
          Bool.and(U32.is_lt(t1, 255),
            Bool.and(SP.ne_lt_255(m1, dep, c, gg, T),
                     SP.cnt_zero_outside_go(m1, m1, dep, c, gg, T, 0n, 255n))),
          SP.cnt_inv(m1, dep, c, gg), True{},
          Equal.cong(U32, Bool, z => Bool.and(U32.is_lt(z, 255),
            Bool.and(SP.ne_lt_255(m1, dep, c, gg, U32.to_nat(z)),
                     SP.cnt_zero_outside_go(m1, m1, dep, c, gg, U32.to_nat(z), 0n, 255n))),
            t1, EV.EV.vget(m1, S.dirty(dep, c, gg)), Equal.sym(U32, EV.EV.vget(m1, S.dirty(dep, c, gg)), t1, hdirty1)), hinv1)
      +ht1_255 = Logic.Proof.and_true_l(U32.is_lt(t1, 255),
                   Bool.and(SP.ne_lt_255(m1, dep, c, gg, T),
                            SP.cnt_zero_outside_go(m1, m1, dep, c, gg, T, 0n, 255n)), hinv1_t)
      +hczo1 = Logic.Proof.and_true_r(SP.ne_lt_255(m1, dep, c, gg, T),
                 SP.cnt_zero_outside_go(m1, m1, dep, c, gg, T, 0n, 255n),
                 Logic.Proof.and_true_r(U32.is_lt(t1, 255),
                   Bool.and(SP.ne_lt_255(m1, dep, c, gg, T),
                            SP.cnt_zero_outside_go(m1, m1, dep, c, gg, T, 0n, 255n)), hinv1_t))
      +ene21 = SP.ne_cells_eq_offs(T, d, t1, dep, dst, c, gg, m1, 0n,
                 hlay, hdlt, hfit, hdep, htpos, ht256, hlt255_1, hnd_1, hd1, NatProof.Nat.is_le_refl(T))
      +hczo2 = SP.czo_offs(255n, d, t1, dep, dst, c, gg, m1,
                 hlay, hdlt, hfit, hdep, htpos, ht256, {==}, hlt255_1, hnd_1, hd1, ene21, hczo1)
      +hczo3 = SP.czo_sc(255n, d, m2, g, sb, n, dep, dst, c, gg, T,
                 hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
                 hdisj_sd, hids2, hlt255_2, hnd_2, hsub2, hsum2_N, hcur_init2, hd2, {==}, ene32, hczo2)
      +edirty21 : {EV.EV.vget(m2, S.dirty(dep, c, gg)) == EV.EV.vget(m1, S.dirty(dep, c, gg)) : U32} =
        SP.offsv_run_frame(d, t1, dep, dst, c, gg, m1, S.dirty(dep, c, gg),
          hlay, hdlt, hfit, hdep, htpos, ht256, hlt255_1, hnd_1, hd1,
          SP.cnt_zf(d, dep, c, gg, 255, hlay, hdlt, hfit, hdep, {==}),
          SP.offs_disj_cnt_outside(T, m1, dep, c, gg, 255, 0n, T,
            hlay, hdep, {==}, hT256, NatProof.Nat.is_le_refl(T), hlt255_1,
            SP.ne_has_range_255_false(T, m1, dep, c, gg, 0n, T, NatProof.Nat.is_le_refl(T), hlt255_1)))
      +edirty32 : {EV.EV.vget(m3, S.dirty(dep, c, gg)) == EV.EV.vget(m2, S.dirty(dep, c, gg)) : U32} =
        SP.dsnd(
          {SP.sc_inv(T, m2, m3, c, g, dep, dst, gg, sb, N, N) == True{} : Bool},
          {EV.EV.vget(m3, S.dirty(dep, c, gg)) == EV.EV.vget(m2, S.dirty(dep, c, gg)) : U32},
          SP.scv_run_spec(d, m2, g, sb, n, dep, dst, c, gg, T, S.dirty(dep, c, gg),
            hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
            hdisj_sd, hids2, hlt255_2, hnd_2, hsub2, hsum2_N, hcur_init2, hd2,
            SP.cnt_zf(d, dep, c, gg, 255, hlay, hdlt, hfit, hdep, {==}),
            SP.sc_disj_dirty(dep, dst, n, c, gg, hlay, hdep, hdst_hi)))
      +edirty3 : {EV.EV.vget(m3, S.dirty(dep, c, gg)) == t1 : U32} =
        Equal.trans(U32, EV.EV.vget(m3, S.dirty(dep, c, gg)), EV.EV.vget(m2, S.dirty(dep, c, gg)), t1,
          edirty32, Equal.trans(U32, EV.EV.vget(m2, S.dirty(dep, c, gg)), EV.EV.vget(m1, S.dirty(dep, c, gg)), t1,
            edirty21, hdirty1))
      +hlt255_3 : {SP.ne_lt_255(m3, dep, c, gg, T) == True{} : Bool} =
        SP.ne_lt_255_of_cells(T, m3, dep, c, gg,
          Equal.trans(Bool, SP.list_all_lt(255, SP.cells(m3, S.ne_at(dep, c, gg), T)),
            SP.list_all_lt(255, D), True{},
            Equal.cong(+List<U32>, Bool, z => SP.list_all_lt(255, z),
              SP.cells(m3, S.ne_at(dep, c, gg), T), D,
              Equal.trans(+List<U32>, SP.cells(m3, S.ne_at(dep, c, gg), T),
                SP.cells(m2, S.ne_at(dep, c, gg), T), D, ene32, ene2)),
            SP.list_all_lt_mono(243, 255, D, {==}, SP.dedup_all_lt(243, R, hfb))))
      +g6 : {SP.cnt_inv(m3, dep, c, gg) == True{} : Bool} =
        Equal.trans(Bool, SP.cnt_inv(m3, dep, c, gg),
          Bool.and(U32.is_lt(t1, 255),
            Bool.and(SP.ne_lt_255(m3, dep, c, gg, T),
                     SP.cnt_zero_outside_go(m3, m3, dep, c, gg, T, 0n, 255n))), True{},
          Equal.cong(U32, Bool, z => Bool.and(U32.is_lt(z, 255),
            Bool.and(SP.ne_lt_255(m3, dep, c, gg, U32.to_nat(z)),
                     SP.cnt_zero_outside_go(m3, m3, dep, c, gg, U32.to_nat(z), 0n, 255n))),
            EV.EV.vget(m3, S.dirty(dep, c, gg)), t1, edirty3),
          Logic.Proof.and_intro(U32.is_lt(t1, 255),
            Bool.and(SP.ne_lt_255(m3, dep, c, gg, T),
                     SP.cnt_zero_outside_go(m3, m3, dep, c, gg, T, 0n, 255n)),
            ht1_255,
            Logic.Proof.and_intro(SP.ne_lt_255(m3, dep, c, gg, T),
              SP.cnt_zero_outside_go(m3, m3, dep, c, gg, T, 0n, 255n), hlt255_3, hczo3)))
      Arr.DPair{g1, Arr.DPair{g2, Arr.DPair{g3, Arr.DPair{g4, Arr.DPair{g5, g6}}}}}

def SP.partv_run_ok(+d: Nat, +m0: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +q: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hq: {Nat.is_lt(q, List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))))) == True{} : Bool}) ->
  SP.PartPost(m0, SP.partv_run(g, sb, n, dep, dst, c, gg, m0), g, sb, n, dep, dst, c, gg, q):
  SP.partv_run_ok_go(d, m0, g, sb, n, dep, dst, c, gg, q,
    hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
    hdisj_sd, hids, hfb, hinv, hd, hq,
    SP.part_m2_ready(d, m0, g, sb, n, dep, dst, c, gg,
      hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lt, hdst_hi,
      hids, hfb, hinv, hd))

# Pure-view combined frame for `SP.partv_run`.
def SP.partv_run_frame_go(+d: Nat, +m0: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdj: {SP.part_disj(dep, dst, n, c, gg, idx) == True{} : Bool},
    rdy: SP.PartM2Ready(d, m0, g, sb, n, dep, dst, c, gg)) ->
  {EV.EV.vget(SP.partv_run(g, sb, n, dep, dst, c, gg, m0), idx) == EV.EV.vget(m0, idx) : U32}:
  match rdy:
    case Arr.DPair{+hd1, Arr.DPair{+hd2, Arr.DPair{+hpost1, Arr.DPair{+htpos, Arr.DPair{+ht256,
         Arr.DPair{+hsum, Arr.DPair{+hlt255_1, Arr.DPair{+hnd_1, Arr.DPair{+eS2, Arr.DPair{+eR2,
         Arr.DPair{+ene2, Arr.DPair{+hlt255_2, Arr.DPair{+hnd_2, Arr.DPair{+hsub2,
         Arr.DPair{+hsum2_N, +hcur_init2}}}}}}}}}}}}}}}:
      +N = U32.to_nat(n)
      +S = SP.cells(m0, sb, N)
      +m1 = SP.cntv_run(g, sb, n, SP.noskip(), dep, c, gg, m0)
      +t1 = U32.and(EV.EV.vget(m1, S.pkcell(c, gg)), 4095)
      +T = U32.to_nat(t1)
      +m2 = SP.offsv_run(t1, dep, dst, c, gg, m1)
      +m3 = SP.scv_run(g, sb, n, dep, dst, c, gg, m2)
      +ho_dst = Logic.Proof.and_true_l(
                  SP.out_range(dst, U32.add(dst, n), idx),
                  Bool.and(SP.cnt_disj(dep, c, gg, idx),
                    Bool.and(SP.out_range(S.off_at(dep, c, gg), U32.add(S.off_at(dep, c, gg), 256), idx),
                      Bool.and(SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx),
                               SP.out_range(S.ent_at(dep, c, gg), U32.add(S.ent_at(dep, c, gg), 256), idx)))), hdj)
      +pd1 = Logic.Proof.and_true_r(
               SP.out_range(dst, U32.add(dst, n), idx),
               Bool.and(SP.cnt_disj(dep, c, gg, idx),
                 Bool.and(SP.out_range(S.off_at(dep, c, gg), U32.add(S.off_at(dep, c, gg), 256), idx),
                   Bool.and(SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx),
                            SP.out_range(S.ent_at(dep, c, gg), U32.add(S.ent_at(dep, c, gg), 256), idx)))), hdj)
      +hcdj = Logic.Proof.and_true_l(
                SP.cnt_disj(dep, c, gg, idx),
                Bool.and(SP.out_range(S.off_at(dep, c, gg), U32.add(S.off_at(dep, c, gg), 256), idx),
                  Bool.and(SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx),
                           SP.out_range(S.ent_at(dep, c, gg), U32.add(S.ent_at(dep, c, gg), 256), idx))), pd1)
      +pd2 = Logic.Proof.and_true_r(
               SP.cnt_disj(dep, c, gg, idx),
               Bool.and(SP.out_range(S.off_at(dep, c, gg), U32.add(S.off_at(dep, c, gg), 256), idx),
                 Bool.and(SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx),
                          SP.out_range(S.ent_at(dep, c, gg), U32.add(S.ent_at(dep, c, gg), 256), idx))), pd1)
      +ho_off = Logic.Proof.and_true_l(
                  SP.out_range(S.off_at(dep, c, gg), U32.add(S.off_at(dep, c, gg), 256), idx),
                  Bool.and(SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx),
                           SP.out_range(S.ent_at(dep, c, gg), U32.add(S.ent_at(dep, c, gg), 256), idx)), pd2)
      +pd3 = Logic.Proof.and_true_r(
               SP.out_range(S.off_at(dep, c, gg), U32.add(S.off_at(dep, c, gg), 256), idx),
               Bool.and(SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx),
                        SP.out_range(S.ent_at(dep, c, gg), U32.add(S.ent_at(dep, c, gg), 256), idx)), pd2)
      +ho_cur = Logic.Proof.and_true_l(
                  SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx),
                  SP.out_range(S.ent_at(dep, c, gg), U32.add(S.ent_at(dep, c, gg), 256), idx), pd3)
      +ho_ent = Logic.Proof.and_true_r(
                  SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx),
                  SP.out_range(S.ent_at(dep, c, gg), U32.add(S.ent_at(dep, c, gg), 256), idx), pd3)
      +ho_cnt = Logic.Proof.and_true_l(
                  SP.out_range(S.cnt_at(dep, c, gg), U32.add(S.cnt_at(dep, c, gg), 256), idx),
                  Bool.and(SP.out_range(S.ne_at(dep, c, gg), U32.add(S.ne_at(dep, c, gg), 256), idx),
                    Bool.and(Bool.not(U32.is_eq(idx, S.pkcell(c, gg))),
                      Bool.and(Bool.not(U32.is_eq(idx, S.n3cell(c, gg))),
                               Bool.not(U32.is_eq(idx, S.sqcell(c, gg)))))), hcdj)
      +hids2 : {SP.list_all_lt(c, SP.cells(m2, sb, N)) == True{} : Bool} =
        Equal.trans(Bool, SP.list_all_lt(c, SP.cells(m2, sb, N)), SP.list_all_lt(c, S), True{},
          Equal.cong(+List<U32>, Bool, z => SP.list_all_lt(c, z), SP.cells(m2, sb, N), S, eS2), hids)
      +hT256 = NatProof.Nat.is_le_of_lt(T, U32.to_nat(256), SP.nat_lt_of_u32(t1, 256, ht256))
      +ef1 : {EV.EV.vget(m1, idx) == EV.EV.vget(m0, idx) : U32} =
        SP.dsnd(
          SP.CntPost(m0, m1, g, sb, n, dep, c, gg),
          {EV.EV.vget(m1, idx) == EV.EV.vget(m0, idx) : U32},
          SP.cntv_run_spec(d, m0, g, sb, n, dep, c, gg, idx,
            hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi,
            hids, hfb, hinv, hd, hzi, hcdj))
      +ef2 : {EV.EV.vget(m2, idx) == EV.EV.vget(m1, idx) : U32} =
        SP.offsv_run_frame(d, t1, dep, dst, c, gg, m1, idx,
          hlay, hdlt, hfit, hdep, htpos, ht256, hlt255_1, hnd_1, hd1, hzi,
          SP.offs_disj_of_out(T, m1, dep, c, gg, idx, 0n, T,
            hlay, hdep, hT256, NatProof.Nat.is_le_refl(T), hlt255_1, ho_cnt, ho_off, ho_cur, ho_ent))
      +ef3 : {EV.EV.vget(m3, idx) == EV.EV.vget(m2, idx) : U32} =
        SP.dsnd(
          {SP.sc_inv(T, m2, m3, c, g, dep, dst, gg, sb, N, N) == True{} : Bool},
          {EV.EV.vget(m3, idx) == EV.EV.vget(m2, idx) : U32},
          SP.scv_run_spec(d, m2, g, sb, n, dep, dst, c, gg, T, idx,
            hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
            hdisj_sd, hids2, hlt255_2, hnd_2, hsub2, hsum2_N, hcur_init2, hd2, hzi,
            Logic.Proof.and_intro(
              SP.out_range(dst, U32.add(dst, n), idx),
              SP.out_range(S.cur_at(dep, c, gg), U32.add(S.cur_at(dep, c, gg), 256), idx), ho_dst, ho_cur)))
      Equal.trans(U32, EV.EV.vget(m3, idx), EV.EV.vget(m2, idx), EV.EV.vget(m0, idx),
        ef3, Equal.trans(U32, EV.EV.vget(m2, idx), EV.EV.vget(m1, idx), EV.EV.vget(m0, idx), ef2, ef1))

def SP.partv_run_frame(+d: Nat, +m0: EV.EV.Tr, +g: U32, +sb: U32, +n: U32,
    +dep: U32, +dst: U32, +c: U32, +gg: U32, +idx: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdj: {SP.part_disj(dep, dst, n, c, gg, idx) == True{} : Bool}) ->
  {EV.EV.vget(SP.partv_run(g, sb, n, dep, dst, c, gg, m0), idx) == EV.EV.vget(m0, idx) : U32}:
  SP.partv_run_frame_go(d, m0, g, sb, n, dep, dst, c, gg, idx,
    hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
    hdisj_sd, hids, hfb, hinv, hd, hzi, hdj,
    SP.part_m2_ready(d, m0, g, sb, n, dep, dst, c, gg,
      hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lt, hdst_hi,
      hids, hfb, hinv, hd))

# ---------------------------------------------------------------------------
# Public combined theorems on `EV.view(SP.part_run(...))`
# ---------------------------------------------------------------------------

# 4a. Combined partition theorem (`cnt` -> `offsets` -> `scatter` in engine order):
#     for every bucket index `q < List.length(dedup_first(map_fb(m0, c, g, S)))`:
#       - `to_nat(t) == List.length(dedup_first(R))` where `t = pkcell & 4095`
#       - `ne[dep][0..to_nat(t)) == dedup_first(R)`
#       - `to_nat(off[dep][q]) == to_nat(dst) + sc_psum(m_end, ..., R, q)`
#       - `to_nat(ent[dep][q]) == count_u32(ne[dep][q], R)`
#       - `cells(m_end, off[dep][q], to_nat(ent[dep][q])) == SP.filter_fb(m0, c, g, ne[dep][q], S)`
#       - `SP.cnt_inv(m_end, dep, c, gg) == True`
def SP.part_ok(+d: Nat, +g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32,
    +c: U32, +gg: U32, +q: Nat, a: Array<U32>, +m0: EV.EV.Tr,
    +evm: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hq: {Nat.is_lt(q, List.length(&2, U32, SP.dedup_first(SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))))) == True{} : Bool}) ->
  SP.PartPost(m0, EV.EV.view(SP.part_run(g, sb, n, dep, dst, c, gg, a)), g, sb, n, dep, dst, c, gg, q):
  +ev = SP.part_view(g, sb, n, dep, dst, c, gg, a, m0, evm)
  %Equal.sym(EV.EV.Tr, EV.EV.view(SP.part_run(g, sb, n, dep, dst, c, gg, a)),
     SP.partv_run(g, sb, n, dep, dst, c, gg, m0), ev) :
    SP.PartPost(m0, _, g, sb, n, dep, dst, c, gg, q)
  SP.partv_run_ok(d, m0, g, sb, n, dep, dst, c, gg, q,
    hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
    hdisj_sd, hids, hfb, hinv, hd, hq)

# 4b. Combined frame of `SP.part_run`: any in-range cell `idx` outside `[dst, dst+n)`,
#     `cnt[dep]`, `off[dep]`, `cur[dep]`, `ne[dep]`, `ent[dep]`, `{pkcell, n3cell, sqcell}`
#     keeps its initial value from `m0`.
def SP.part_frame(+d: Nat, +g: U32, +sb: U32, +n: U32, +dep: U32, +dst: U32,
    +c: U32, +gg: U32, +idx: U32, a: Array<U32>, +m0: EV.EV.Tr,
    +evm: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hdlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hdep: {U32.is_lt(dep, G.depths()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hgg: {U32.is_lt(gg, 32768) == True{} : Bool},
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hnpos: {U32.is_lt(0, n) == True{} : Bool},
    +hnle: {U32.is_le(n, c) == True{} : Bool},
    +hsb_lo: {U32.is_lt(sb, G.off_cnt(c, gg)) == True{} : Bool},
    +hsb_hi: {U32.is_le(U32.add(sb, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_lo: {U32.is_le(G.off_z1(c, gg), dst) == True{} : Bool},
    +hdst_lt: {U32.is_lt(dst, G.off_cnt(c, gg)) == True{} : Bool},
    +hdst_hi: {U32.is_le(U32.add(dst, n), G.off_cnt(c, gg)) == True{} : Bool},
    +hdisj_sd: {Bool.or(U32.is_le(U32.add(sb, n), dst), U32.is_le(U32.add(dst, n), sb)) == True{} : Bool},
    +hids: {SP.list_all_lt(c, SP.cells(m0, sb, U32.to_nat(n))) == True{} : Bool},
    +hfb: {SP.list_all_lt(243, SP.map_fb(m0, c, g, SP.cells(m0, sb, U32.to_nat(n)))) == True{} : Bool},
    +hinv: {SP.cnt_inv(m0, dep, c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m0),
    +hzi: {Arr.Arr.u32_zero_from(d, idx) == True{} : Bool},
    +hdj: {SP.part_disj(dep, dst, n, c, gg, idx) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(SP.part_run(g, sb, n, dep, dst, c, gg, a)), idx) == EV.EV.vget(m0, idx) : U32}:
  +ev = SP.part_view(g, sb, n, dep, dst, c, gg, a, m0, evm)
  %Equal.sym(EV.EV.Tr, EV.EV.view(SP.part_run(g, sb, n, dep, dst, c, gg, a)),
     SP.partv_run(g, sb, n, dep, dst, c, gg, m0), ev) :
    {EV.EV.vget(_, idx) == EV.EV.vget(m0, idx) : U32}
  SP.partv_run_frame(d, m0, g, sb, n, dep, dst, c, gg, idx,
    hlay, hdlt, hfit, hdep, hc, hgg, hg, hnpos, hnle, hsb_lo, hsb_hi, hdst_lo, hdst_lt, hdst_hi,
    hdisj_sd, hids, hfb, hinv, hd, hzi, hdj)
