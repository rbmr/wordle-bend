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


