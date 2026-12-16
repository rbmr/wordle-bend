# Correctness of the capacity table fill `H.cap_fill` (`src/fast/heur.bend`)
# and reader index `S.cap_at` (`src/fast/sec.bend`).
#
# `H.cap_fill(maxk, c, gg, a)` runs `H.cap_n` over `k = 2..max(maxk, 2)` and
# `n = 0..c`, writing `U32.from_nat(B.capacity_bound(U32.to_nat(n),
# U32.to_nat(k)))` at `G.off_cap(c, gg) + k * (c + 1) + n`. This module proves:
# 1. Fill and frame on the Data view (`EV.view`): every `(k, n)` with
#    `2 <= k <= maxk` and `n <= c` holds its capacity bound, and every cell
#    outside `[off_cap, off_cap + cap_size)` keeps its value.
# 2. Reader index: `S.cap_at(k, n, c, gg)` equals
#    `U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n))`.
# 3. Combined: reading `S.cap_at(k, n, c, gg)` from the filled view returns
#    `U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k)))`.
# 4. Exactness: `U32.to_nat` of that stored value equals
#    `B.capacity_bound(U32.to_nat(n), U32.to_nat(k))` for `c < 65536`.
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
import ../src/fast/geo.bend as G
import ../src/fast/arith.bend as A
import ../src/fast/bounds.bend as B
import ../src/fast/sec.bend as S
import ../src/fast/heur.bend as H

# ---------------------------------------------------------------------------
# Basic Nat / Bool / U32 helpers
# ---------------------------------------------------------------------------

def CT.or_elim(-T: Type, +a: Bool, +b: Bool,
    +h: {Bool.or(a, b) == True{} : Bool},
    ka: {a == True{} : Bool} -> T,
    kb: {b == True{} : Bool} -> T) -> T:
  match a:
    case True{}:
      ka({==})
    case False{}:
      kb(h)

def CT.or_l(+a: Bool, +b: Bool, +h: {a == True{} : Bool}) ->
  {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({Bool.or(False{}, b) == True{} : Bool},
        Logic.Proof.false_ne_true(h))

def CT.or_r(+a: Bool, +b: Bool, +h: {b == True{} : Bool}) ->
  {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def CT.nat_lt_of_u32(+a: U32, +b: U32,
    +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b),
    True{}, Equal.sym(Bool, U32.is_lt(a, b),
      Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_lt_nat(a, b)), h)

def CT.nat_le_of_u32(+a: U32, +b: U32,
    +h: {U32.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(U32.to_nat(a), U32.to_nat(b)), U32.is_le(a, b),
    True{}, Equal.sym(Bool, U32.is_le(a, b),
      Nat.is_le(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_le_nat(a, b)), h)

def CT.u32_lt_of_nat(+a: U32, +b: U32,
    +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)),
    True{}, FU.FU.u32_is_lt_nat(a, b), h)

def CT.u32_eq_of_to_nat_eq(+a: U32, +b: U32,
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

# ---------------------------------------------------------------------------
# Bit bounds from U32 `< 2^k` comparisons (no Nat powers of two normalized)
# ---------------------------------------------------------------------------

def CT.word_not_lt_zero(+m: Nat, +w: Word(m),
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

def CT.word_eq_zero_zf(+m: Nat, +w: Word(m),
    +h: {Word.cmp(m, w, Word.zero(m)) == EQ{} : Cmp}) ->
  {Arr.Arr.word_zero_from(0n, m, w) == True{} : Bool}:
  +e1 : {w == Word.zero(m) : Word(m)} =
    Arr.Arr.word_cmp_eq_true(m, w, Word.zero(m),
      Equal.cong(Cmp, Bool, z => Cmp.is_eq(z),
        Word.cmp(m, w, Word.zero(m)), EQ{}, h))
  %Equal.sym(Word(m), w, Word.zero(m), e1) :
    {Arr.Arr.word_zero_from(0n, m, _) == True{} : Bool}
  Arr.Arr.word_zero_from_zero(m)

def CT.word_zf0_step(+mp: Nat, +b: Bool, +t: Word(mp), c: Cmp,
    +ec: {c == Word.cmp(mp, t, Word.zero(mp)) : Cmp},
    +hlt: {Cmp.is_lt(Word.cmp.fin(b, True{}, c)) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(0n, 1n+mp, WCon{b, t}) == True{} : Bool}:
  match b c:
    case _ LT{}:
      Empty.absurd(
        {Arr.Arr.word_zero_from(0n, 1n+mp, WCon{b, t}) == True{} : Bool},
        CT.word_not_lt_zero(mp, t,
          Equal.cong(Cmp, Bool, z => Cmp.is_lt(z),
            Word.cmp(mp, t, Word.zero(mp)), LT{},
            Equal.sym(Cmp, LT{}, Word.cmp(mp, t, Word.zero(mp)), ec))))
    case False{} EQ{}:
      CT.word_eq_zero_zf(mp, t,
        Equal.sym(Cmp, EQ{}, Word.cmp(mp, t, Word.zero(mp)), ec))
    case True{} EQ{}:
      Empty.absurd(
        {Arr.Arr.word_zero_from(0n, 1n+mp, WCon{True{}, t}) == True{} : Bool},
        Logic.Proof.false_ne_true(hlt))
    case _ GT{}:
      Empty.absurd(
        {Arr.Arr.word_zero_from(0n, 1n+mp, WCon{b, t}) == True{} : Bool},
        Logic.Proof.false_ne_true(hlt))

def CT.word_lt_tail(+b: Bool, c: Cmp,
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

def CT.word_zero_from_of_lt_pow2(+k: Nat, +m: Nat, +w: Word(m),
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
          CT.word_zf0_step(mp, b, t, Word.cmp(mp, t, Word.zero(mp)), {==}, hlt)
    case 1n+kp 0n:
      Empty.absurd({Arr.Arr.word_zero_from(1n+kp, 0n, w) == True{} : Bool},
        Logic.Proof.false_ne_true(hk))
    case 1n+kp 1n+mp:
      match w:
        case WCon{+b, +t}:
          CT.word_zero_from_of_lt_pow2(kp, mp, t, hk,
            CT.word_lt_tail(b, Word.cmp(mp, t, Arr.Arr.pow2_word(kp, mp)), hlt))

def CT.u32_zero_from_of_lt_pow2(+k: Nat, +u: U32,
    +hk: {Nat.is_lt(k, 32n) == True{} : Bool},
    +hlt: {U32.is_lt(u, Arr.Arr.pow2_u32(k)) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(k, u) == True{} : Bool}:
  match u:
    case U32{+w}:
      CT.word_zero_from_of_lt_pow2(k, 32n, w, hk, hlt)

# `u < 2^k` and `k < 32` give `to_nat(inc u) == 1 + to_nat u`.
def CT.u32_inc_nat_of_zf(+k: Nat, +u: U32,
    +hk: {Nat.is_lt(k, 32n) == True{} : Bool},
    +hz: {Arr.Arr.u32_zero_from(k, u) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(u)) == Nat.add(1n, U32.to_nat(u)) : Nat}:
  FT.FT.u32_inc_to_nat(k, u, hk, hz)

# `u < 2^k` and `k < 31` give `inc u` zero from `1 + k`.
def CT.u32_inc_zf(+k: Nat, +u: U32,
    +hk: {Nat.is_lt(k, 31n) == True{} : Bool},
    +hz: {Arr.Arr.u32_zero_from(k, u) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(1n+k, U32.inc(u)) == True{} : Bool}:
  +hk32 : {Nat.is_lt(k, 32n) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(k, 31n, 32n, hk, {==})
  +hinc : {U32.to_nat(U32.inc(u)) == Nat.add(1n, U32.to_nat(u)) : Nat} =
    FT.FT.u32_inc_to_nat(k, u, hk32, hz)
  +h1 : {Nat.is_lt(U32.to_nat(u), FT.FT.pow2(k)) == True{} : Bool} =
    FT.FT.u32_to_nat_zero_from(k, u, hz)
  +h2 : {Nat.is_le(1n, FT.FT.pow2(k)) == True{} : Bool} =
    FT.FT.pow2_pos(k)
  +h3 : {Nat.is_lt(Nat.add(1n, U32.to_nat(u)), FT.FT.pow2(1n+k)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(
      Nat.add(1n, U32.to_nat(u)),
      Nat.add(FT.FT.pow2(k), U32.to_nat(u)),
      Nat.add(FT.FT.pow2(k), FT.FT.pow2(k)),
      NatProof.Nat.is_le_add_r(1n, FT.FT.pow2(k), U32.to_nat(u), h2),
      FT.FT.nat_lt_add_l(U32.to_nat(u), FT.FT.pow2(k), FT.FT.pow2(k), h1))
  FT.FT.u32_zero_from_of_to_nat_lt(1n+k, U32.inc(u),
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.inc(u)), FT.FT.pow2(1n+k)),
      Nat.is_lt(Nat.add(1n, U32.to_nat(u)), FT.FT.pow2(1n+k)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(1n+k)),
        U32.to_nat(U32.inc(u)), Nat.add(1n, U32.to_nat(u)), hinc),
      h3))

# `u <= v` and `u32_zero_from(k, v)` give `u32_zero_from(k, u)`.
def CT.u32_zf_of_le(+k: Nat, +u: U32, +v: U32,
    +hle: {U32.is_le(u, v) == True{} : Bool},
    +hzv: {Arr.Arr.u32_zero_from(k, v) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(k, u) == True{} : Bool}:
  FT.FT.u32_zero_from_of_to_nat_lt(k, u,
    NatProof.Nat.is_le_lt_trans(U32.to_nat(u), U32.to_nat(v), FT.FT.pow2(k),
      CT.nat_le_of_u32(u, v, hle), FT.FT.u32_to_nat_zero_from(k, v, hzv)))

# ---------------------------------------------------------------------------
# Cap-region geometry and index arithmetic
# ---------------------------------------------------------------------------

# Under `layout_ok`, `off_cap + cap_size <= total_size`.
def CT.cap_end_le_total(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(G.cap_size(c))),
             U32.to_nat(G.total_size(c, gg))) == True{} : Bool}:
  +e1 : {Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(G.cap_size(c)))
         == U32.to_nat(G.off_tt(c, gg)) : Nat} =
    Equal.sym(Nat, U32.to_nat(G.off_tt(c, gg)),
      Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(G.cap_size(c))),
      GL.GL.off_cap_nat(c, gg, hlay))
  +h_tt_wit : {Nat.is_le(U32.to_nat(G.off_tt(c, gg)),
                         U32.to_nat(G.off_wit(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_tt(c, gg)),
      Nat.add(U32.to_nat(G.off_tt(c, gg)), U32.to_nat(G.tt_size(c))),
      U32.to_nat(G.off_wit(c, gg)),
      FT.FT.nat_le_add_l(U32.to_nat(G.off_tt(c, gg)), U32.to_nat(G.tt_size(c))),
      GL.GL.order_tt_wit(c, gg, hlay))
  +h_wit_tot : {Nat.is_le(U32.to_nat(G.off_wit(c, gg)),
                          U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_wit(c, gg), G.wit_size(c), G.total_size(c, gg),
      GL.GL.off_wit_nat(c, gg, hlay))
  +h_tt_tot : {Nat.is_le(U32.to_nat(G.off_tt(c, gg)),
                         U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_tt(c, gg)),
      U32.to_nat(G.off_wit(c, gg)), U32.to_nat(G.total_size(c, gg)),
      h_tt_wit, h_wit_tot)
  NatProof.Nat.is_le_eq_l(U32.to_nat(G.total_size(c, gg)),
    U32.to_nat(G.off_tt(c, gg)),
    Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(G.cap_size(c))),
    Equal.sym(Nat,
      Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(G.cap_size(c))),
      U32.to_nat(G.off_tt(c, gg)), e1),
    h_tt_tot)

# `G.cap_size(c)` in Nat is `256 * to_nat(inc c)`.
def CT.cap_size_nat(+c: U32,
    +hc: {U32.is_lt(c, 65536) == True{} : Bool}) ->
  {U32.to_nat(G.cap_size(c))
   == Nat.mul(U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c))) : Nat}:
  +hz16 : {Arr.Arr.u32_zero_from(16n, c) == True{} : Bool} =
    CT.u32_zero_from_of_lt_pow2(16n, c, {==}, hc)
  +hz17 : {Arr.Arr.u32_zero_from(17n, U32.inc(c)) == True{} : Bool} =
    CT.u32_inc_zf(16n, c, {==}, hz16)
  FM.FM.u32_mul_nat(G.caprows(), U32.inc(c), 9n, 17n, {==}, hz17, {==})

# `k * inc(c)` in Nat for `k < 256` and `c < 65536`.
def CT.row_off_nat(+k: U32, +c: U32,
    +hk: {U32.is_lt(k, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool}) ->
  {U32.to_nat(U32.mul(k, U32.inc(c)))
   == Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))) : Nat}:
  +hzk : {Arr.Arr.u32_zero_from(8n, k) == True{} : Bool} =
    CT.u32_zero_from_of_lt_pow2(8n, k, {==}, hk)
  +hz16 : {Arr.Arr.u32_zero_from(16n, c) == True{} : Bool} =
    CT.u32_zero_from_of_lt_pow2(16n, c, {==}, hc)
  +hz17 : {Arr.Arr.u32_zero_from(17n, U32.inc(c)) == True{} : Bool} =
    CT.u32_inc_zf(16n, c, {==}, hz16)
  FM.FM.u32_mul_nat(k, U32.inc(c), 8n, 17n, hzk, hz17, {==})

# `k * W + n < 256 * W` when `k < 256` and `n < W`.
def CT.pos_lt_size(+k: Nat, +n: Nat, +W: Nat, +R: Nat,
    +hk: {Nat.is_lt(k, R) == True{} : Bool},
    +hn: {Nat.is_lt(n, W) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.mul(k, W), n), Nat.mul(R, W)) == True{} : Bool}:
  +h1 : {Nat.is_lt(Nat.add(Nat.mul(k, W), n), Nat.add(Nat.mul(k, W), W))
         == True{} : Bool} =
    FT.FT.nat_lt_add_l(n, W, Nat.mul(k, W), hn)
  +e1 : {Nat.add(Nat.mul(k, W), W) == Nat.mul(1n+k, W) : Nat} =
    NatProof.NatPrf.add_comm(Nat.mul(k, W), W)
  +h2 : {Nat.is_lt(Nat.add(Nat.mul(k, W), n), Nat.mul(1n+k, W))
         == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(Nat.mul(k, W), n), Nat.mul(1n+k, W)),
      Nat.is_lt(Nat.add(Nat.mul(k, W), n), Nat.add(Nat.mul(k, W), W)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.mul(k, W), n), z),
        Nat.mul(1n+k, W), Nat.add(Nat.mul(k, W), W),
        Equal.sym(Nat, Nat.add(Nat.mul(k, W), W), Nat.mul(1n+k, W), e1)),
      h1)
  +h3 : {Nat.is_le(Nat.mul(1n+k, W), Nat.mul(R, W)) == True{} : Bool} =
    CB.CB.is_le_mul_l(1n+k, R, W, FT.FT.nat_le_succ_of_lt(k, R, hk))
  NatProof.Nat.is_lt_le_trans(Nat.add(Nat.mul(k, W), n), Nat.mul(1n+k, W),
    Nat.mul(R, W), h2, h3)

def CT.u32_le_zero_l(+u: U32) -> {U32.is_le(0, u) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(0, u), Nat.is_le(0n, U32.to_nat(u)), True{},
    FU.FU.u32_is_le_nat(0, u), NatProof.Nat.is_le_zero_l(U32.to_nat(u)))

# `to_nat(n) < to_nat(inc c)` when `n <= c < 65536`.
def CT.n_lt_width(+n: U32, +c: U32,
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(n), U32.to_nat(U32.inc(c))) == True{} : Bool}:
  +hz16 : {Arr.Arr.u32_zero_from(16n, c) == True{} : Bool} =
    CT.u32_zero_from_of_lt_pow2(16n, c, {==}, hc)
  +hinc : {U32.to_nat(U32.inc(c)) == Nat.add(1n, U32.to_nat(c)) : Nat} =
    FT.FT.u32_inc_to_nat(16n, c, {==}, hz16)
  +hlt : {Nat.is_lt(U32.to_nat(n), Nat.add(1n, U32.to_nat(c))) == True{} : Bool} =
    NatProof.Nat.is_lt_succ_of_le(U32.to_nat(n), U32.to_nat(c),
      CT.nat_le_of_u32(n, c, hn))
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(n), U32.to_nat(U32.inc(c))),
    Nat.is_lt(U32.to_nat(n), Nat.add(1n, U32.to_nat(c))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(n), z),
      U32.to_nat(U32.inc(c)), Nat.add(1n, U32.to_nat(c)), hinc),
    hlt)

# `to_nat(k * inc(c)) < to_nat(cap_size(c))` and `< 2^30`.
def CT.row_off_lt_size(+k: U32, +c: U32,
    +hk: {U32.is_lt(k, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(U32.mul(k, U32.inc(c))),
             U32.to_nat(G.cap_size(c))) == True{} : Bool}:
  +er : {U32.to_nat(U32.mul(k, U32.inc(c)))
         == Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))) : Nat} =
    CT.row_off_nat(k, c, hk, hc)
  +es : {U32.to_nat(G.cap_size(c))
         == Nat.mul(U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c))) : Nat} =
    CT.cap_size_nat(c, hc)
  +h0 : {Nat.is_lt(0n, U32.to_nat(U32.inc(c))) == True{} : Bool} =
    CT.n_lt_width(0, c, CT.u32_le_zero_l(c), hc)
  +hp : {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))), 0n),
                   Nat.mul(U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c))))
         == True{} : Bool} =
    CT.pos_lt_size(U32.to_nat(k), 0n, U32.to_nat(U32.inc(c)),
      U32.to_nat(G.caprows()), CT.nat_lt_of_u32(k, G.caprows(), hk), h0)
  +hp0 : {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))),
                    Nat.mul(U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c))))
          == True{} : Bool} =
    %NatProof.NatPrf.add_zero(Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c)))) :
      {Nat.is_lt(_, Nat.mul(U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c))))
       == True{} : Bool}
    hp
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(U32.mul(k, U32.inc(c))), U32.to_nat(G.cap_size(c))),
    Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))),
      Nat.mul(U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c)))), True{},
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.mul(k, U32.inc(c))), U32.to_nat(G.cap_size(c))),
      Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))),
        U32.to_nat(G.cap_size(c))),
      Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))),
        Nat.mul(U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c)))),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(G.cap_size(c))),
        U32.to_nat(U32.mul(k, U32.inc(c))),
        Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))), er),
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))), z),
        U32.to_nat(G.cap_size(c)),
        Nat.mul(U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c))), es)),
    hp0)

# Cell position inside the cap region, in Nat.
def CT.pos(+k: U32, +n: U32, +c: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))), U32.to_nat(n))

# `CT.pos(k, n, c) < to_nat(cap_size(c))` when `k < 256` and `n <= c < 65536`.
def CT.pos_lt_cap_size(+k: U32, +n: U32, +c: U32,
    +hk: {U32.is_lt(k, G.caprows()) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool}) ->
  {Nat.is_lt(CT.pos(k, n, c), U32.to_nat(G.cap_size(c))) == True{} : Bool}:
  +h1 : {Nat.is_lt(CT.pos(k, n, c),
                   Nat.mul(U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c))))
         == True{} : Bool} =
    CT.pos_lt_size(U32.to_nat(k), U32.to_nat(n), U32.to_nat(U32.inc(c)),
      U32.to_nat(G.caprows()),
      CT.nat_lt_of_u32(k, G.caprows(), hk),
      CT.n_lt_width(n, c, hn, hc))
  CB.CB.lt_eq_r(CT.pos(k, n, c),
    Nat.mul(U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c))),
    U32.to_nat(G.cap_size(c)),
    Equal.sym(Nat, U32.to_nat(G.cap_size(c)),
      Nat.mul(U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c))),
      CT.cap_size_nat(c, hc)),
    h1)

# `U32.add(U32.mul(k, inc(c)), n)` has Nat value `CT.pos(k, n, c)` and stays
# below `G.cap_size(c)`.
def CT.rel_idx_nat(+k: U32, +n: U32, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hk: {U32.is_lt(k, G.caprows()) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool}) ->
  {U32.to_nat(U32.add(U32.mul(k, U32.inc(c)), n)) == CT.pos(k, n, c) : Nat}:
  +hsz30 : {U32.is_lt(G.cap_size(c), 1073741824) == True{} : Bool} =
    GL.GL.cap_size_lt(c, gg, hlay)
  +hrow30 : {U32.is_lt(U32.mul(k, U32.inc(c)), 1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(U32.mul(k, U32.inc(c)), G.cap_size(c), 1073741824,
      CT.u32_lt_of_nat(U32.mul(k, U32.inc(c)), G.cap_size(c),
        CT.row_off_lt_size(k, c, hk, hc)),
      hsz30)
  +hn30 : {U32.is_lt(n, 1073741824) == True{} : Bool} =
    CT.u32_lt_of_nat(n, 1073741824,
      NatProof.Nat.is_le_lt_trans(U32.to_nat(n), U32.to_nat(c),
        U32.to_nat(1073741824), CT.nat_le_of_u32(n, c, hn),
        CT.nat_lt_of_u32(c, 1073741824, GL.GL.c_lt(c, gg, hlay))))
  Equal.trans(Nat,
    U32.to_nat(U32.add(U32.mul(k, U32.inc(c)), n)),
    Nat.add(U32.to_nat(U32.mul(k, U32.inc(c))), U32.to_nat(n)),
    CT.pos(k, n, c),
    GL.GL.add_nat(U32.mul(k, U32.inc(c)), n, hrow30, hn30),
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(n)),
      U32.to_nat(U32.mul(k, U32.inc(c))),
      Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))),
      CT.row_off_nat(k, c, hk, hc)))

# The index written by `H.cap_n` and read by `S.cap_at`:
# `S.cap_at(k, n, c, gg) = U32.add(U32.add(G.off_cap(c, gg), U32.mul(k, U32.inc(c))), n)`.
# Its Nat value is `to_nat(off_cap) + CT.pos(k, n, c)`.
def CT.cap_at_nat(+k: U32, +n: U32, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hk: {U32.is_lt(k, G.caprows()) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool}) ->
  {U32.to_nat(S.cap_at(k, n, c, gg))
   == Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)) : Nat}:
  +hoff30 : {U32.is_lt(G.off_cap(c, gg), 1073741824) == True{} : Bool} =
    GL.GL.off_cap_lt(c, gg, hlay)
  +hsz30 : {U32.is_lt(G.cap_size(c), 1073741824) == True{} : Bool} =
    GL.GL.cap_size_lt(c, gg, hlay)
  +hrow_lt : {Nat.is_lt(U32.to_nat(U32.mul(k, U32.inc(c))),
                        U32.to_nat(G.cap_size(c))) == True{} : Bool} =
    CT.row_off_lt_size(k, c, hk, hc)
  +hrow30 : {U32.is_lt(U32.mul(k, U32.inc(c)), 1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(U32.mul(k, U32.inc(c)), G.cap_size(c), 1073741824,
      CT.u32_lt_of_nat(U32.mul(k, U32.inc(c)), G.cap_size(c), hrow_lt), hsz30)
  +ebase : {U32.to_nat(U32.add(G.off_cap(c, gg), U32.mul(k, U32.inc(c))))
            == Nat.add(U32.to_nat(G.off_cap(c, gg)),
                 U32.to_nat(U32.mul(k, U32.inc(c)))) : Nat} =
    GL.GL.add_nat(G.off_cap(c, gg), U32.mul(k, U32.inc(c)), hoff30, hrow30)
  +ebase2 : {U32.to_nat(U32.add(G.off_cap(c, gg), U32.mul(k, U32.inc(c))))
             == Nat.add(U32.to_nat(G.off_cap(c, gg)),
                  Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c)))) : Nat} =
    Equal.trans(Nat,
      U32.to_nat(U32.add(G.off_cap(c, gg), U32.mul(k, U32.inc(c)))),
      Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(U32.mul(k, U32.inc(c)))),
      Nat.add(U32.to_nat(G.off_cap(c, gg)),
        Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c)))),
      ebase,
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(G.off_cap(c, gg)), z),
        U32.to_nat(U32.mul(k, U32.inc(c))),
        Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))),
        CT.row_off_nat(k, c, hk, hc)))
  +hbase_tt : {Nat.is_lt(U32.to_nat(U32.add(G.off_cap(c, gg),
                                            U32.mul(k, U32.inc(c)))),
                         U32.to_nat(G.off_tt(c, gg))) == True{} : Bool} =
    CB.CB.lt_eq_l(U32.to_nat(G.off_tt(c, gg)),
      Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(U32.mul(k, U32.inc(c)))),
      U32.to_nat(U32.add(G.off_cap(c, gg), U32.mul(k, U32.inc(c)))),
      Equal.sym(Nat,
        U32.to_nat(U32.add(G.off_cap(c, gg), U32.mul(k, U32.inc(c)))),
        Nat.add(U32.to_nat(G.off_cap(c, gg)),
          U32.to_nat(U32.mul(k, U32.inc(c)))), ebase),
      CB.CB.lt_eq_r(
        Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(U32.mul(k, U32.inc(c)))),
        Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(G.cap_size(c))),
        U32.to_nat(G.off_tt(c, gg)),
        Equal.sym(Nat, U32.to_nat(G.off_tt(c, gg)),
          Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(G.cap_size(c))),
          GL.GL.off_cap_nat(c, gg, hlay)),
        FT.FT.nat_lt_add_l(U32.to_nat(U32.mul(k, U32.inc(c))),
          U32.to_nat(G.cap_size(c)), U32.to_nat(G.off_cap(c, gg)), hrow_lt)))
  +hbase30 : {U32.is_lt(U32.add(G.off_cap(c, gg), U32.mul(k, U32.inc(c))),
                        1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(
      U32.add(G.off_cap(c, gg), U32.mul(k, U32.inc(c))),
      G.off_tt(c, gg), 1073741824,
      CT.u32_lt_of_nat(U32.add(G.off_cap(c, gg), U32.mul(k, U32.inc(c))),
        G.off_tt(c, gg), hbase_tt),
      GL.GL.off_tt_lt(c, gg, hlay))
  +hn30 : {U32.is_lt(n, 1073741824) == True{} : Bool} =
    CT.u32_lt_of_nat(n, 1073741824,
      NatProof.Nat.is_le_lt_trans(U32.to_nat(n), U32.to_nat(c),
        U32.to_nat(1073741824), CT.nat_le_of_u32(n, c, hn),
        CT.nat_lt_of_u32(c, 1073741824, GL.GL.c_lt(c, gg, hlay))))
  +eadd : {U32.to_nat(S.cap_at(k, n, c, gg))
           == Nat.add(U32.to_nat(U32.add(G.off_cap(c, gg),
                                         U32.mul(k, U32.inc(c)))),
                U32.to_nat(n)) : Nat} =
    GL.GL.add_nat(U32.add(G.off_cap(c, gg), U32.mul(k, U32.inc(c))), n,
      hbase30, hn30)
  Equal.trans(Nat,
    U32.to_nat(S.cap_at(k, n, c, gg)),
    Nat.add(Nat.add(U32.to_nat(G.off_cap(c, gg)),
                    Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c)))),
            U32.to_nat(n)),
    Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
    Equal.trans(Nat,
      U32.to_nat(S.cap_at(k, n, c, gg)),
      Nat.add(U32.to_nat(U32.add(G.off_cap(c, gg), U32.mul(k, U32.inc(c)))),
              U32.to_nat(n)),
      Nat.add(Nat.add(U32.to_nat(G.off_cap(c, gg)),
                      Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c)))),
              U32.to_nat(n)),
      eadd,
      Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(n)),
        U32.to_nat(U32.add(G.off_cap(c, gg), U32.mul(k, U32.inc(c)))),
        Nat.add(U32.to_nat(G.off_cap(c, gg)),
                Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c)))),
        ebase2)),
    NatProof.NatPrf.add_assoc(U32.to_nat(G.off_cap(c, gg)),
      Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))), U32.to_nat(n)))

# The spec-order index `U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n))`
# also has Nat value `to_nat(off_cap) + CT.pos(k, n, c)`.
def CT.spec_idx_nat(+k: U32, +n: U32, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hk: {U32.is_lt(k, G.caprows()) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool}) ->
  {U32.to_nat(U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n)))
   == Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)) : Nat}:
  +erel : {U32.to_nat(U32.add(U32.mul(k, U32.inc(c)), n)) == CT.pos(k, n, c) : Nat} =
    CT.rel_idx_nat(k, n, c, gg, hlay, hk, hn, hc)
  +hrel_lt : {Nat.is_lt(U32.to_nat(U32.add(U32.mul(k, U32.inc(c)), n)),
                        U32.to_nat(G.cap_size(c))) == True{} : Bool} =
    CB.CB.lt_eq_l(U32.to_nat(G.cap_size(c)), CT.pos(k, n, c),
      U32.to_nat(U32.add(U32.mul(k, U32.inc(c)), n)),
      Equal.sym(Nat, U32.to_nat(U32.add(U32.mul(k, U32.inc(c)), n)),
        CT.pos(k, n, c), erel),
      CT.pos_lt_cap_size(k, n, c, hk, hn, hc))
  +hrel30 : {U32.is_lt(U32.add(U32.mul(k, U32.inc(c)), n), 1073741824) == True{}
             : Bool} =
    GL.GL.lt_lt_trans(U32.add(U32.mul(k, U32.inc(c)), n), G.cap_size(c),
      1073741824,
      CT.u32_lt_of_nat(U32.add(U32.mul(k, U32.inc(c)), n), G.cap_size(c), hrel_lt),
      GL.GL.cap_size_lt(c, gg, hlay))
  Equal.trans(Nat,
    U32.to_nat(U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n))),
    Nat.add(U32.to_nat(G.off_cap(c, gg)),
            U32.to_nat(U32.add(U32.mul(k, U32.inc(c)), n))),
    Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
    GL.GL.add_nat(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n),
      GL.GL.off_cap_lt(c, gg, hlay), hrel30),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(G.off_cap(c, gg)), z),
      U32.to_nat(U32.add(U32.mul(k, U32.inc(c)), n)), CT.pos(k, n, c), erel))

# `S.cap_at(k, n, c, gg)` is inside the array (zero from bit `d`).
def CT.cap_at_zf(+d: Nat, +k: U32, +n: U32, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hk: {U32.is_lt(k, G.caprows()) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, S.cap_at(k, n, c, gg)) == True{} : Bool}:
  +htot_d : {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{}
             : Bool} =
    FT.FT.u32_to_nat_zero_from(d, G.total_size(c, gg),
      CT.u32_zero_from_of_lt_pow2(d, G.total_size(c, gg), hd, hfit))
  +hend_d : {Nat.is_lt(Nat.add(U32.to_nat(G.off_cap(c, gg)),
                               U32.to_nat(G.cap_size(c))),
                       FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(
      Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(G.cap_size(c))),
      U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d),
      CT.cap_end_le_total(c, gg, hlay), htot_d)
  +hcell_end : {Nat.is_lt(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
                          Nat.add(U32.to_nat(G.off_cap(c, gg)),
                                  U32.to_nat(G.cap_size(c)))) == True{} : Bool} =
    FT.FT.nat_lt_add_l(CT.pos(k, n, c), U32.to_nat(G.cap_size(c)),
      U32.to_nat(G.off_cap(c, gg)), CT.pos_lt_cap_size(k, n, c, hk, hn, hc))
  +hcell_d : {Nat.is_lt(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
                        FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(
      Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
      Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(G.cap_size(c))),
      FT.FT.pow2(d), hcell_end,
      NatProof.Nat.is_le_of_lt(
        Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(G.cap_size(c))),
        FT.FT.pow2(d), hend_d))
  FT.FT.u32_zero_from_of_to_nat_lt(d, S.cap_at(k, n, c, gg),
    CB.CB.lt_eq_l(FT.FT.pow2(d),
      Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
      U32.to_nat(S.cap_at(k, n, c, gg)),
      Equal.sym(Nat, U32.to_nat(S.cap_at(k, n, c, gg)),
        Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
        CT.cap_at_nat(k, n, c, gg, hlay, hk, hn, hc)),
      hcell_d))

# ---------------------------------------------------------------------------
# Uniqueness of quotient/remainder and branchless selection helpers
# ---------------------------------------------------------------------------

def CT.add_cancel_l(+a: Nat, +b: Nat, +c: Nat,
    +e: {Nat.add(a, b) == Nat.add(a, c) : Nat}) -> {b == c : Nat}:
  match a:
    case 0n:
      e
    case 1n+ap:
      CT.add_cancel_l(ap, b, c,
        NatProof.NatPrf.pred_succ(Nat.add(ap, b), Nat.add(ap, c), e))

def CT.divmod_succ(+k1p: Nat, +k2p: Nat, +n1: Nat, +n2: Nat,
    p: Arr.Arr.DPair<{k1p == k2p : Nat}, {n1 == n2 : Nat}>) ->
  Arr.Arr.DPair<{1n+k1p == 1n+k2p : Nat}, {n1 == n2 : Nat}>:
  match p:
    case Arr.DPair{ek, en}:
      Arr.DPair{Equal.cong(Nat, Nat, z => 1n+z, k1p, k2p, ek), en}

# If `k1 * W + n1 == k2 * W + n2` with `n1 < W` and `n2 < W`, then `k1 == k2`
# and `n1 == n2`.
def CT.divmod_uniq(+k1: Nat, +k2: Nat, +n1: Nat, +n2: Nat, +W: Nat,
    +hn1: {Nat.is_lt(n1, W) == True{} : Bool},
    +hn2: {Nat.is_lt(n2, W) == True{} : Bool},
    +eq: {Nat.add(Nat.mul(k1, W), n1) == Nat.add(Nat.mul(k2, W), n2) : Nat}) ->
  Arr.Arr.DPair<{k1 == k2 : Nat}, {n1 == n2 : Nat}>:
  match k1 k2:
    case 0n 0n:
      Arr.DPair{{==}, eq}
    case 0n 1n+k2p:
      +h1 : {Nat.is_le(W, Nat.add(W, Nat.add(Nat.mul(k2p, W), n2))) == True{}
             : Bool} =
        FT.FT.nat_le_add_l(W, Nat.add(Nat.mul(k2p, W), n2))
      +e2 : {Nat.add(Nat.mul(1n+k2p, W), n2)
             == Nat.add(W, Nat.add(Nat.mul(k2p, W), n2)) : Nat} =
        NatProof.NatPrf.add_assoc(W, Nat.mul(k2p, W), n2)
      +h2 : {Nat.is_le(W, n1) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(W,
          Nat.add(W, Nat.add(Nat.mul(k2p, W), n2)), n1,
          Equal.sym(Nat, n1, Nat.add(W, Nat.add(Nat.mul(k2p, W), n2)),
            Equal.trans(Nat, n1, Nat.add(Nat.mul(1n+k2p, W), n2),
              Nat.add(W, Nat.add(Nat.mul(k2p, W), n2)), eq, e2)),
          h1)
      Empty.absurd(Arr.Arr.DPair<{0n == 1n+k2p : Nat}, {n1 == n2 : Nat}>,
        NatProof.Nat.not_lt_self(W,
          NatProof.Nat.is_le_lt_trans(W, n1, W, h2, hn1)))
    case 1n+k1p 0n:
      +h1 : {Nat.is_le(W, Nat.add(W, Nat.add(Nat.mul(k1p, W), n1))) == True{}
             : Bool} =
        FT.FT.nat_le_add_l(W, Nat.add(Nat.mul(k1p, W), n1))
      +e1 : {Nat.add(Nat.mul(1n+k1p, W), n1)
             == Nat.add(W, Nat.add(Nat.mul(k1p, W), n1)) : Nat} =
        NatProof.NatPrf.add_assoc(W, Nat.mul(k1p, W), n1)
      +h2 : {Nat.is_le(W, n2) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(W,
          Nat.add(W, Nat.add(Nat.mul(k1p, W), n1)), n2,
          Equal.trans(Nat, Nat.add(W, Nat.add(Nat.mul(k1p, W), n1)),
            Nat.add(Nat.mul(1n+k1p, W), n1), n2,
            Equal.sym(Nat, Nat.add(Nat.mul(1n+k1p, W), n1),
              Nat.add(W, Nat.add(Nat.mul(k1p, W), n1)), e1),
            eq),
          h1)
      Empty.absurd(Arr.Arr.DPair<{1n+k1p == 0n : Nat}, {n1 == n2 : Nat}>,
        NatProof.Nat.not_lt_self(W,
          NatProof.Nat.is_le_lt_trans(W, n2, W, h2, hn2)))
    case 1n+k1p 1n+k2p:
      +e1 : {Nat.add(W, Nat.add(Nat.mul(k1p, W), n1))
             == Nat.add(W, Nat.add(Nat.mul(k2p, W), n2)) : Nat} =
        Equal.trans(Nat,
          Nat.add(W, Nat.add(Nat.mul(k1p, W), n1)),
          Nat.add(Nat.mul(1n+k1p, W), n1),
          Nat.add(W, Nat.add(Nat.mul(k2p, W), n2)),
          Equal.sym(Nat, Nat.add(Nat.mul(1n+k1p, W), n1),
            Nat.add(W, Nat.add(Nat.mul(k1p, W), n1)),
            NatProof.NatPrf.add_assoc(W, Nat.mul(k1p, W), n1)),
          Equal.trans(Nat,
            Nat.add(Nat.mul(1n+k1p, W), n1),
            Nat.add(Nat.mul(1n+k2p, W), n2),
            Nat.add(W, Nat.add(Nat.mul(k2p, W), n2)),
            eq,
            NatProof.NatPrf.add_assoc(W, Nat.mul(k2p, W), n2)))
      CT.divmod_succ(k1p, k2p, n1, n2,
        CT.divmod_uniq(k1p, k2p, n1, n2, W, hn1, hn2,
          CT.add_cancel_l(W, Nat.add(Nat.mul(k1p, W), n1),
            Nat.add(Nat.mul(k2p, W), n2), e1)))

def CT.pick_same(b: Bool, +x: U32) -> {FA.FA.pick(b, x, x) == x : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def CT.sel_eq01_same(+a: U32, +b: U32, +x: U32) ->
  {A.sel(A.eq01(a, b), x, x) == x : U32}:
  Equal.trans(U32,
    A.sel(A.eq01(a, b), x, x),
    A.sel(FA.FA.b01(U32.is_eq(a, b)), x, x),
    x,
    Equal.cong(U32, U32, s => A.sel(s, x, x),
      A.eq01(a, b), FA.FA.b01(U32.is_eq(a, b)), FA.FA.eq01_eq(a, b)),
    Equal.trans(U32,
      A.sel(FA.FA.b01(U32.is_eq(a, b)), x, x),
      FA.FA.pick(U32.is_eq(a, b), x, x),
      x,
      FA.FA.sel_b01(U32.is_eq(a, b), x, x),
      CT.pick_same(U32.is_eq(a, b), x)))

# `U32.max(maxk, 2)` helpers.
def CT.u32_max_ge_r_go(+a: U32, +b: U32, lt: Bool,
    +elt: {lt == U32.is_lt(a, b) : Bool}) ->
  {U32.is_le(b, Bool.pick(U32, lt, b, a)) == True{} : Bool}:
  match lt:
    case True{}:
      Equal.trans(Bool, U32.is_le(b, b), Nat.is_le(U32.to_nat(b), U32.to_nat(b)),
        True{}, FU.FU.u32_is_le_nat(b, b), NatProof.Nat.is_le_refl(U32.to_nat(b)))
    case False{}:
      +hf : {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)),
          U32.is_lt(a, b), False{},
          Equal.sym(Bool, U32.is_lt(a, b),
            Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_lt_nat(a, b)),
          Equal.sym(Bool, False{}, U32.is_lt(a, b), elt))
      Equal.trans(Bool, U32.is_le(b, a), Nat.is_le(U32.to_nat(b), U32.to_nat(a)),
        True{}, FU.FU.u32_is_le_nat(b, a),
        FT.FT.nat_le_of_lt_false(U32.to_nat(a), U32.to_nat(b), hf))

def CT.u32_max_ge_r(+a: U32, +b: U32) ->
  {U32.is_le(b, U32.max(a, b)) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      CT.u32_max_ge_r_go(U32{wa}, U32{wb}, U32.is_lt(U32{wa}, U32{wb}), {==})

def CT.u32_max_ge_l_go(+a: U32, +b: U32, lt: Bool,
    +elt: {lt == U32.is_lt(a, b) : Bool}) ->
  {U32.is_le(a, Bool.pick(U32, lt, b, a)) == True{} : Bool}:
  match lt:
    case True{}:
      Equal.trans(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)),
        True{}, FU.FU.u32_is_le_nat(a, b),
        NatProof.Nat.is_le_of_lt(U32.to_nat(a), U32.to_nat(b),
          CT.nat_lt_of_u32(a, b, Equal.sym(Bool, True{}, U32.is_lt(a, b), elt))))
    case False{}:
      Equal.trans(Bool, U32.is_le(a, a), Nat.is_le(U32.to_nat(a), U32.to_nat(a)),
        True{}, FU.FU.u32_is_le_nat(a, a), NatProof.Nat.is_le_refl(U32.to_nat(a)))

def CT.u32_max_ge_l(+a: U32, +b: U32) ->
  {U32.is_le(a, U32.max(a, b)) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      CT.u32_max_ge_l_go(U32{wa}, U32{wb}, U32.is_lt(U32{wa}, U32{wb}), {==})

def CT.u32_max_lt_go(+a: U32, +b: U32, +u: U32, lt: Bool,
    +ha: {U32.is_lt(a, u) == True{} : Bool},
    +hb: {U32.is_lt(b, u) == True{} : Bool}) ->
  {U32.is_lt(Bool.pick(U32, lt, b, a), u) == True{} : Bool}:
  match lt:
    case True{}:
      hb
    case False{}:
      ha

def CT.u32_max_lt(+a: U32, +b: U32, +u: U32,
    +ha: {U32.is_lt(a, u) == True{} : Bool},
    +hb: {U32.is_lt(b, u) == True{} : Bool}) ->
  {U32.is_lt(U32.max(a, b), u) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      CT.u32_max_lt_go(U32{wa}, U32{wb}, u, U32.is_lt(U32{wa}, U32{wb}), ha, hb)

def CT.u32_max_eq_l_go(+a: U32, +b: U32, lt: Bool,
    +elt: {lt == U32.is_lt(a, b) : Bool},
    +hge: {U32.is_le(b, a) == True{} : Bool}) ->
  {Bool.pick(U32, lt, b, a) == a : U32}:
  match lt:
    case True{}:
      Empty.absurd({b == a : U32},
        NatProof.Nat.not_lt_self(U32.to_nat(b),
          NatProof.Nat.is_le_lt_trans(U32.to_nat(b), U32.to_nat(a),
            U32.to_nat(b), CT.nat_le_of_u32(b, a, hge),
            CT.nat_lt_of_u32(a, b, Equal.sym(Bool, True{}, U32.is_lt(a, b), elt)))))
    case False{}:
      {==}

def CT.u32_max_eq_l(+a: U32, +b: U32,
    +hge: {U32.is_le(b, a) == True{} : Bool}) ->
  {U32.max(a, b) == a : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      CT.u32_max_eq_l_go(U32{wa}, U32{wb}, U32.is_lt(U32{wa}, U32{wb}),
        {==}, hge)

# ---------------------------------------------------------------------------
# View mirror of `H.cap_n` and `H.cap_fill`
# ---------------------------------------------------------------------------

def CT.capv_next_k(+k: U32, +n: U32, +maxk: U32, +c: U32) -> U32:
  +nd = A.eq01(n, c)
  +k2 = A.sel(nd, U32.inc(k), k)
  A.sel(A.eq01(k2, U32.inc(maxk)), k, k2)

def CT.capv_next_n(+n: U32, +c: U32) -> U32:
  A.sel(A.eq01(n, c), 0, U32.inc(n))

def CT.capv(fuel: Nat, +k: U32, +n: U32, +maxk: U32, +c: U32, +gg: U32,
    +t: EV.EV.Tr) -> EV.EV.Tr:
  match fuel:
    case 0n:
      t
    case 1n+p:
      +v = U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k)))
      +idx = S.cap_at(k, n, c, gg)
      CT.capv(p, CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c),
        maxk, c, gg, EV.EV.vset(t, idx, v))

def CT.fill_fuel(+maxk: U32, +c: U32) -> Nat:
  Nat.mul(Nat.sub(U32.to_nat(U32.max(maxk, 2)), 1n), U32.to_nat(U32.inc(c)))

def CT.capv_fill(+maxk: U32, +c: U32, +gg: U32, +t: EV.EV.Tr) -> EV.EV.Tr:
  CT.capv(CT.fill_fuel(maxk, c), 2, 0, maxk, c, gg, t)

def CT.set_use_go(-R: Array<U32> -> Type, -a: Array<U32>, +i: U32, +v: U32,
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

def CT.set_use(-R: Array<U32> -> Type, a: Array<U32>, +i: U32, +v: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> {b == Array.set(U32, a, i, v) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} -> R(b)) ->
  R(Array.set(U32, a, i, v)):
  CT.set_use_go(R, a, i, v, m, evm, EV.EV.set_ok(a, i, v), k)

# The view of `H.cap_n` equals `CT.capv`.
def CT.cap_view(+fuel: Nat, +k: U32, +n: U32, +maxk: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr}) ->
  {EV.EV.view(H.cap_n(fuel, k, n, maxk, c, gg, a))
   == CT.capv(fuel, k, n, maxk, c, gg, m) : EV.EV.Tr}:
  match fuel:
    case 0n:
      evm
    case 1n+p:
      +v = U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k)))
      +idx = S.cap_at(k, n, c, gg)
      CT.set_use(
        b => {EV.EV.view(H.cap_n(p, CT.capv_next_k(k, n, maxk, c),
                CT.capv_next_n(n, c), maxk, c, gg, b))
              == CT.capv(1n+p, k, n, maxk, c, gg, m) : EV.EV.Tr},
        a, idx, v, m, evm,
        b => eset => eview =>
          CT.cap_view(p, CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c),
            maxk, c, gg, b, EV.EV.vset(m, idx, v), eview))

def CT.cap_fill_view(+maxk: U32, +c: U32, +gg: U32, a: Array<U32>,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr}) ->
  {EV.EV.view(H.cap_fill(maxk, c, gg, a))
   == CT.capv_fill(maxk, c, gg, m) : EV.EV.Tr}:
  CT.cap_view(CT.fill_fuel(maxk, c), 2, 0, maxk, c, gg, a, m, evm)

# `CT.capv` preserves view depth.
def CT.capv_depth(+d: Nat, +fuel: Nat, +k: U32, +n: U32, +maxk: U32, +c: U32,
    +gg: U32, +t: EV.EV.Tr, +hd: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, CT.capv(fuel, k, n, maxk, c, gg, t)):
  match fuel:
    case 0n:
      hd
    case 1n+p:
      +v = U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k)))
      +idx = S.cap_at(k, n, c, gg)
      CT.capv_depth(d, p, CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c),
        maxk, c, gg, EV.EV.vset(t, idx, v),
        EV.EV.tdepth_vset(d, t, idx, v, hd))

def CT.capv_fill_depth(+d: Nat, +maxk: U32, +c: U32, +gg: U32, +t: EV.EV.Tr,
    +hd: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, CT.capv_fill(maxk, c, gg, t)):
  CT.capv_depth(d, CT.fill_fuel(maxk, c), 2, 0, maxk, c, gg, t, hd)


# ---------------------------------------------------------------------------
# Per-step arithmetic for `H.cap_n` / `CT.capv`
# ---------------------------------------------------------------------------

def CT.u32_le_of_nat(+a: U32, +b: U32,
    +h: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_le(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)),
    True{}, FU.FU.u32_is_le_nat(a, b), h)

# `a <= b` and `a != b` give `a < b` (in Nat).
def CT.nat_lt_of_le_ne(a: Nat, b: Nat,
    +hle: {Nat.is_le(a, b) == True{} : Bool},
    +hne: {Nat.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        Logic.Proof.true_ne_false(hne))
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_lt(1n+ap, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(hle))
    case 1n+ap 1n+bp:
      CT.nat_lt_of_le_ne(ap, bp, hle, hne)

# Decision of `a <= b` into `a == b` or `a < b`.
type CT.Cmp<+a: Nat, +b: Nat> is Data:
  CmpEq{e: {a == b : Nat}}
  CmpLt{e: {Nat.is_lt(a, b) == True{} : Bool}}

def CT.cmp_succ(+a: Nat, +b: Nat, c: CT.Cmp<a, b>) -> CT.Cmp<1n+a, 1n+b>:
  match c:
    case CmpEq{e}:
      CmpEq{Equal.cong(Nat, Nat, z => 1n+z, a, b, e)}
    case CmpLt{e}:
      CmpLt{e}

def CT.cmp_le(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  CT.Cmp<a, b>:
  match a b:
    case 0n 0n:
      CmpEq{{==}}
    case 0n 1n++bp:
      CmpLt{{==}}
    case 1n++ap 0n:
      Empty.absurd(CT.Cmp<1n+ap, 0n>, Logic.Proof.false_ne_true(h))
    case 1n++ap 1n++bp:
      CT.cmp_succ(ap, bp, CT.cmp_le(ap, bp, h))

def CT.cmp_elim(-T: Type, +a: Nat, +b: Nat, c: CT.Cmp<a, b>,
    ke: {a == b : Nat} -> T,
    kl: {Nat.is_lt(a, b) == True{} : Bool} -> T) -> T:
  match c:
    case CmpEq{e}:
      ke(e)
    case CmpLt{e}:
      kl(e)

# End position of `cap_fill(maxk, c, gg, a)`: `(max(maxk, 2) + 1) * (c + 1)`.
def CT.end_pos(+maxk: U32, +c: U32) -> Nat:
  Nat.mul(1n+U32.to_nat(U32.max(maxk, 2)), U32.to_nat(U32.inc(c)))

# `a + (1 + p) == (1 + a) + p`.
def CT.add_succ_r_to_l(+a: Nat, +p: Nat) ->
  {Nat.add(a, 1n+p) == Nat.add(1n+a, p) : Nat}:
  NatProof.NatPrf.add_succ(a, p)

# When `2 <= k` and `k < U32.max(maxk, 2)`, we have `2 <= maxk` and
# `U32.max(maxk, 2) == maxk`.
def CT.max_eq_of_gt2_go(+k: U32, +maxk: U32, lt: Bool,
    +elt: {lt == U32.is_lt(maxk, 2) : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hklt: {Nat.is_lt(U32.to_nat(k), U32.to_nat(Bool.pick(U32, lt, 2, maxk)))
            == True{} : Bool}) ->
  {Bool.pick(U32, lt, 2, maxk) == maxk : U32}:
  match lt:
    case True{}:
      Empty.absurd({2 == maxk : U32},
        NatProof.Nat.not_lt_self(2n,
          NatProof.Nat.is_le_lt_trans(2n, U32.to_nat(k), 2n,
            CT.nat_le_of_u32(2, k, hklo), hklt)))
    case False{}:
      {==}

def CT.max_eq_of_gt2(+k: U32, +maxk: U32,
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hklt: {Nat.is_lt(U32.to_nat(k), U32.to_nat(U32.max(maxk, 2)))
            == True{} : Bool}) ->
  {U32.max(maxk, 2) == maxk : U32}:
  match maxk:
    case U32{+wm}:
      CT.max_eq_of_gt2_go(k, U32{wm}, U32.is_lt(U32{wm}, 2), {==}, hklo, hklt)

# `U32.is_lt(2, G.caprows()) == True`.
def CT.two_lt_caprows() -> {U32.is_lt(2, G.caprows()) == True{} : Bool}:
  {==}

# `U32.max(maxk, 2) < 256` when `maxk < 256`.
def CT.eff_maxk_lt(+maxk: U32,
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool}) ->
  {U32.is_lt(U32.max(maxk, 2), G.caprows()) == True{} : Bool}:
  CT.u32_max_lt(maxk, 2, G.caprows(), hmk, CT.two_lt_caprows())

# `k <= U32.max(maxk, 2)` and `maxk < 256` give `k < 256`.
def CT.k_lt_caprows(+k: U32, +maxk: U32,
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hkhi: {U32.is_le(k, U32.max(maxk, 2)) == True{} : Bool}) ->
  {U32.is_lt(k, G.caprows()) == True{} : Bool}:
  CT.u32_lt_of_nat(k, G.caprows(),
    NatProof.Nat.is_le_lt_trans(U32.to_nat(k), U32.to_nat(U32.max(maxk, 2)),
      U32.to_nat(G.caprows()),
      CT.nat_le_of_u32(k, U32.max(maxk, 2), hkhi),
      CT.nat_lt_of_u32(U32.max(maxk, 2), G.caprows(), CT.eff_maxk_lt(maxk, hmk))))

# Result type of one step of `CT.capv` when remaining fuel `p > 0`.
def CT.StepInv(+k: U32, +n: U32, +maxk: U32, +c: U32) -> Data:
  Arr.Arr.DPair<
    {U32.is_le(2, CT.capv_next_k(k, n, maxk, c)) == True{} : Bool},
    Arr.Arr.DPair<
      {U32.is_le(CT.capv_next_k(k, n, maxk, c), U32.max(maxk, 2)) == True{} : Bool},
      Arr.Arr.DPair<
        {U32.is_le(CT.capv_next_n(n, c), c) == True{} : Bool},
        {CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c)
         == 1n+CT.pos(k, n, c) : Nat}>>>

# Step case `n < c` (`U32.is_eq(n, c) == False`).
def CT.step_inv_lt(+k: U32, +n: U32, +maxk: U32, +c: U32,
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, U32.max(maxk, 2)) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +heq: {U32.is_eq(n, c) == False{} : Bool}) ->
  CT.StepInv(k, n, maxk, c):
  +end0 : {A.eq01(n, c) == 0 : U32} =
    Equal.trans(U32, A.eq01(n, c), FA.FA.b01(U32.is_eq(n, c)), 0,
      FA.FA.eq01_eq(n, c),
      Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_eq(n, c), False{}, heq))
  +ek2 : {A.sel(A.eq01(n, c), U32.inc(k), k) == k : U32} =
    Equal.trans(U32, A.sel(A.eq01(n, c), U32.inc(k), k),
      A.sel(0, U32.inc(k), k), k,
      Equal.cong(U32, U32, s => A.sel(s, U32.inc(k), k), A.eq01(n, c), 0, end0),
      FA.FA.sel_false(U32.inc(k), k))
  +ekn : {CT.capv_next_k(k, n, maxk, c) == k : U32} =
    Equal.trans(U32, CT.capv_next_k(k, n, maxk, c),
      A.sel(A.eq01(k, U32.inc(maxk)), k, k), k,
      Equal.cong(U32, U32, z => A.sel(A.eq01(z, U32.inc(maxk)), k, z),
        A.sel(A.eq01(n, c), U32.inc(k), k), k, ek2),
      CT.sel_eq01_same(k, U32.inc(maxk), k))
  +enn : {CT.capv_next_n(n, c) == U32.inc(n) : U32} =
    Equal.trans(U32, CT.capv_next_n(n, c), A.sel(0, 0, U32.inc(n)), U32.inc(n),
      Equal.cong(U32, U32, s => A.sel(s, 0, U32.inc(n)), A.eq01(n, c), 0, end0),
      FA.FA.sel_false(0, U32.inc(n)))
  +hneq : {Nat.is_eq(U32.to_nat(n), U32.to_nat(c)) == False{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(n), U32.to_nat(c)), U32.is_eq(n, c),
      False{}, Equal.sym(Bool, U32.is_eq(n, c),
        Nat.is_eq(U32.to_nat(n), U32.to_nat(c)), FU.FU.u32_is_eq_nat(n, c)), heq)
  +hnlt : {Nat.is_lt(U32.to_nat(n), U32.to_nat(c)) == True{} : Bool} =
    CT.nat_lt_of_le_ne(U32.to_nat(n), U32.to_nat(c),
      CT.nat_le_of_u32(n, c, hn), hneq)
  +hzn : {Arr.Arr.u32_zero_from(16n, n) == True{} : Bool} =
    CT.u32_zf_of_le(16n, n, c, hn, CT.u32_zero_from_of_lt_pow2(16n, c, {==}, hc))
  +hinc : {U32.to_nat(U32.inc(n)) == Nat.add(1n, U32.to_nat(n)) : Nat} =
    FT.FT.u32_inc_to_nat(16n, n, {==}, hzn)
  +hn2_le : {U32.is_le(U32.inc(n), c) == True{} : Bool} =
    CT.u32_le_of_nat(U32.inc(n), c,
      NatProof.Nat.is_le_eq_l(U32.to_nat(c), Nat.add(1n, U32.to_nat(n)),
        U32.to_nat(U32.inc(n)),
        Equal.sym(Nat, U32.to_nat(U32.inc(n)), Nat.add(1n, U32.to_nat(n)), hinc),
        FT.FT.nat_le_succ_of_lt(U32.to_nat(n), U32.to_nat(c), hnlt)))
  +hpos : {CT.pos(k, U32.inc(n), c) == 1n+CT.pos(k, n, c) : Nat} =
    Equal.trans(Nat,
      CT.pos(k, U32.inc(n), c),
      Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))),
              Nat.add(1n, U32.to_nat(n))),
      1n+CT.pos(k, n, c),
      Equal.cong(Nat, Nat,
        z => Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))), z),
        U32.to_nat(U32.inc(n)), Nat.add(1n, U32.to_nat(n)), hinc),
      NatProof.NatPrf.add_succ(
        Nat.mul(U32.to_nat(k), U32.to_nat(U32.inc(c))), U32.to_nat(n)))
  +rklo : {U32.is_le(2, CT.capv_next_k(k, n, maxk, c)) == True{} : Bool} =
    %Equal.sym(U32, CT.capv_next_k(k, n, maxk, c), k, ekn) :
      {U32.is_le(2, _) == True{} : Bool}
    hklo
  +rkhi : {U32.is_le(CT.capv_next_k(k, n, maxk, c), U32.max(maxk, 2)) == True{}
           : Bool} =
    %Equal.sym(U32, CT.capv_next_k(k, n, maxk, c), k, ekn) :
      {U32.is_le(_, U32.max(maxk, 2)) == True{} : Bool}
    hkhi
  +rn : {U32.is_le(CT.capv_next_n(n, c), c) == True{} : Bool} =
    %Equal.sym(U32, CT.capv_next_n(n, c), U32.inc(n), enn) :
      {U32.is_le(_, c) == True{} : Bool}
    hn2_le
  +rpos : {CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c)
           == 1n+CT.pos(k, n, c) : Nat} =
    Equal.trans(Nat,
      CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c),
      CT.pos(k, U32.inc(n), c),
      1n+CT.pos(k, n, c),
      Equal.trans(Nat,
        CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c),
        CT.pos(k, CT.capv_next_n(n, c), c),
        CT.pos(k, U32.inc(n), c),
        Equal.cong(U32, Nat, z => CT.pos(z, CT.capv_next_n(n, c), c),
          CT.capv_next_k(k, n, maxk, c), k, ekn),
        Equal.cong(U32, Nat, z => CT.pos(k, z, c),
          CT.capv_next_n(n, c), U32.inc(n), enn)),
      hpos)
  Arr.DPair{rklo, Arr.DPair{rkhi, Arr.DPair{rn, rpos}}}

# Step case `n == c` (`U32.is_eq(n, c) == True`) with `p > 0`.
def CT.step_inv_eq(+k: U32, +n: U32, +maxk: U32, +c: U32, +p: Nat,
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, U32.max(maxk, 2)) == True{} : Bool},
    +hsum: {Nat.add(CT.pos(k, n, c), 1n+p) == CT.end_pos(maxk, c) : Nat},
    +hp: {Nat.is_lt(0n, p) == True{} : Bool},
    +heq: {U32.is_eq(n, c) == True{} : Bool}) ->
  CT.StepInv(k, n, maxk, c):
  +enc : {n == c : U32} = Arr.Arr.u32_is_eq_true(n, c, heq)
  +hzc : {Arr.Arr.u32_zero_from(16n, c) == True{} : Bool} =
    CT.u32_zero_from_of_lt_pow2(16n, c, {==}, hc)
  +hincc : {U32.to_nat(U32.inc(c)) == Nat.add(1n, U32.to_nat(c)) : Nat} =
    FT.FT.u32_inc_to_nat(16n, c, {==}, hzc)
  +W : Nat = U32.to_nat(U32.inc(c))
  +esucc : {1n+CT.pos(k, n, c) == Nat.mul(1n+U32.to_nat(k), W) : Nat} =
    Equal.trans(Nat,
      1n+CT.pos(k, n, c),
      Nat.add(Nat.mul(U32.to_nat(k), W), W),
      Nat.mul(1n+U32.to_nat(k), W),
      Equal.trans(Nat,
        1n+CT.pos(k, n, c),
        Nat.add(Nat.mul(U32.to_nat(k), W), 1n+U32.to_nat(n)),
        Nat.add(Nat.mul(U32.to_nat(k), W), W),
        Equal.sym(Nat,
          Nat.add(Nat.mul(U32.to_nat(k), W), 1n+U32.to_nat(n)),
          1n+CT.pos(k, n, c),
          NatProof.NatPrf.add_succ(Nat.mul(U32.to_nat(k), W), U32.to_nat(n))),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(U32.to_nat(k), W), z),
          1n+U32.to_nat(n), W,
          Equal.trans(Nat, 1n+U32.to_nat(n), 1n+U32.to_nat(c), W,
            Equal.cong(U32, Nat, z => 1n+U32.to_nat(z), n, c, enc),
            Equal.sym(Nat, W, 1n+U32.to_nat(c), hincc)))),
      NatProof.NatPrf.add_comm(Nat.mul(U32.to_nat(k), W), W))
  +hklt : {Nat.is_lt(U32.to_nat(k), U32.to_nat(U32.max(maxk, 2)))
           == True{} : Bool} =
    CT.cmp_elim(
      {Nat.is_lt(U32.to_nat(k), U32.to_nat(U32.max(maxk, 2))) == True{} : Bool},
      U32.to_nat(k), U32.to_nat(U32.max(maxk, 2)),
      CT.cmp_le(U32.to_nat(k), U32.to_nat(U32.max(maxk, 2)),
        CT.nat_le_of_u32(k, U32.max(maxk, 2), hkhi)),
      ekm => (
        +e1 : {1n+CT.pos(k, n, c) == CT.end_pos(maxk, c) : Nat} =
          Equal.trans(Nat, 1n+CT.pos(k, n, c),
            Nat.mul(1n+U32.to_nat(k), W), CT.end_pos(maxk, c),
            esucc,
            Equal.cong(Nat, Nat, z => Nat.mul(1n+z, W),
              U32.to_nat(k), U32.to_nat(U32.max(maxk, 2)), ekm))
        +e2 : {Nat.add(CT.end_pos(maxk, c), p)
               == Nat.add(CT.end_pos(maxk, c), 0n) : Nat} =
          Equal.trans(Nat,
            Nat.add(CT.end_pos(maxk, c), p),
            CT.end_pos(maxk, c),
            Nat.add(CT.end_pos(maxk, c), 0n),
            Equal.trans(Nat,
              Nat.add(CT.end_pos(maxk, c), p),
              Nat.add(1n+CT.pos(k, n, c), p),
              CT.end_pos(maxk, c),
              Equal.cong(Nat, Nat, z => Nat.add(z, p),
                CT.end_pos(maxk, c), 1n+CT.pos(k, n, c),
                Equal.sym(Nat, 1n+CT.pos(k, n, c), CT.end_pos(maxk, c), e1)),
              Equal.trans(Nat,
                Nat.add(1n+CT.pos(k, n, c), p),
                Nat.add(CT.pos(k, n, c), 1n+p),
                CT.end_pos(maxk, c),
                Equal.sym(Nat, Nat.add(CT.pos(k, n, c), 1n+p),
                  Nat.add(1n+CT.pos(k, n, c), p),
                  CT.add_succ_r_to_l(CT.pos(k, n, c), p)),
                hsum)),
            Equal.sym(Nat, Nat.add(CT.end_pos(maxk, c), 0n),
              CT.end_pos(maxk, c),
              NatProof.NatPrf.add_zero(CT.end_pos(maxk, c))))
        +ep0 : {p == 0n : Nat} =
          CT.add_cancel_l(CT.end_pos(maxk, c), p, 0n, e2)
        Empty.absurd(
          {Nat.is_lt(U32.to_nat(k), U32.to_nat(U32.max(maxk, 2)))
           == True{} : Bool},
          NatProof.Nat.not_lt_zero(0n,
            CB.CB.lt_eq_r(0n, p, 0n, ep0, hp)))),
      hlt => hlt)
  +emax : {U32.max(maxk, 2) == maxk : U32} =
    CT.max_eq_of_gt2(k, maxk, hklo, hklt)
  +hklm : {Nat.is_lt(U32.to_nat(k), U32.to_nat(maxk)) == True{} : Bool} =
    CB.CB.lt_eq_r(U32.to_nat(k), U32.to_nat(U32.max(maxk, 2)), U32.to_nat(maxk),
      Equal.cong(U32, Nat, z => U32.to_nat(z), U32.max(maxk, 2), maxk, emax),
      hklt)
  +hzk : {Arr.Arr.u32_zero_from(8n, k) == True{} : Bool} =
    CT.u32_zero_from_of_lt_pow2(8n, k, {==}, CT.k_lt_caprows(k, maxk, hmk, hkhi))
  +hzm : {Arr.Arr.u32_zero_from(8n, maxk) == True{} : Bool} =
    CT.u32_zero_from_of_lt_pow2(8n, maxk, {==}, hmk)
  +hinck : {U32.to_nat(U32.inc(k)) == Nat.add(1n, U32.to_nat(k)) : Nat} =
    FT.FT.u32_inc_to_nat(8n, k, {==}, hzk)
  +hincm : {U32.to_nat(U32.inc(maxk)) == Nat.add(1n, U32.to_nat(maxk)) : Nat} =
    FT.FT.u32_inc_to_nat(8n, maxk, {==}, hzm)
  +hinc_lt : {Nat.is_lt(U32.to_nat(U32.inc(k)), U32.to_nat(U32.inc(maxk)))
              == True{} : Bool} =
    CB.CB.lt_eq_l(U32.to_nat(U32.inc(maxk)),
      Nat.add(1n, U32.to_nat(k)), U32.to_nat(U32.inc(k)),
      Equal.sym(Nat, U32.to_nat(U32.inc(k)), Nat.add(1n, U32.to_nat(k)), hinck),
      CB.CB.lt_eq_r(Nat.add(1n, U32.to_nat(k)),
        Nat.add(1n, U32.to_nat(maxk)), U32.to_nat(U32.inc(maxk)),
        Equal.sym(Nat, U32.to_nat(U32.inc(maxk)),
          Nat.add(1n, U32.to_nat(maxk)), hincm),
        hklm))
  +hne_inc : {U32.is_eq(U32.inc(k), U32.inc(maxk)) == False{} : Bool} =
    GL.GL.ne_idx(U32.inc(k), U32.inc(maxk), hinc_lt)
  +end1 : {A.eq01(n, c) == 1 : U32} =
    Equal.trans(U32, A.eq01(n, c), FA.FA.b01(U32.is_eq(n, c)), 1,
      FA.FA.eq01_eq(n, c),
      Equal.cong(Bool, U32, z => FA.FA.b01(z), U32.is_eq(n, c), True{}, heq))
  +ek2 : {A.sel(A.eq01(n, c), U32.inc(k), k) == U32.inc(k) : U32} =
    Equal.trans(U32, A.sel(A.eq01(n, c), U32.inc(k), k),
      A.sel(1, U32.inc(k), k), U32.inc(k),
      Equal.cong(U32, U32, s => A.sel(s, U32.inc(k), k), A.eq01(n, c), 1, end1),
      FA.FA.sel_true(U32.inc(k), k))
  +eeq0 : {A.eq01(U32.inc(k), U32.inc(maxk)) == 0 : U32} =
    Equal.trans(U32, A.eq01(U32.inc(k), U32.inc(maxk)),
      FA.FA.b01(U32.is_eq(U32.inc(k), U32.inc(maxk))), 0,
      FA.FA.eq01_eq(U32.inc(k), U32.inc(maxk)),
      Equal.cong(Bool, U32, z => FA.FA.b01(z),
        U32.is_eq(U32.inc(k), U32.inc(maxk)), False{}, hne_inc))
  +ekn : {CT.capv_next_k(k, n, maxk, c) == U32.inc(k) : U32} =
    Equal.trans(U32, CT.capv_next_k(k, n, maxk, c),
      A.sel(A.eq01(U32.inc(k), U32.inc(maxk)), k, U32.inc(k)), U32.inc(k),
      Equal.cong(U32, U32, z => A.sel(A.eq01(z, U32.inc(maxk)), k, z),
        A.sel(A.eq01(n, c), U32.inc(k), k), U32.inc(k), ek2),
      Equal.trans(U32,
        A.sel(A.eq01(U32.inc(k), U32.inc(maxk)), k, U32.inc(k)),
        A.sel(0, k, U32.inc(k)), U32.inc(k),
        Equal.cong(U32, U32, s => A.sel(s, k, U32.inc(k)),
          A.eq01(U32.inc(k), U32.inc(maxk)), 0, eeq0),
        FA.FA.sel_false(k, U32.inc(k))))
  +enn : {CT.capv_next_n(n, c) == 0 : U32} =
    Equal.trans(U32, CT.capv_next_n(n, c), A.sel(1, 0, U32.inc(n)), 0,
      Equal.cong(U32, U32, s => A.sel(s, 0, U32.inc(n)), A.eq01(n, c), 1, end1),
      FA.FA.sel_true(0, U32.inc(n)))
  +h2le : {U32.is_le(2, U32.inc(k)) == True{} : Bool} =
    CT.u32_le_of_nat(2, U32.inc(k),
      NatProof.Nat.is_le_eq_r(2n, Nat.add(1n, U32.to_nat(k)),
        U32.to_nat(U32.inc(k)),
        Equal.sym(Nat, U32.to_nat(U32.inc(k)), Nat.add(1n, U32.to_nat(k)), hinck),
        NatProof.Nat.is_le_trans(2n, U32.to_nat(k), Nat.add(1n, U32.to_nat(k)),
          CT.nat_le_of_u32(2, k, hklo),
          NatProof.Nat.is_le_of_lt(U32.to_nat(k), Nat.add(1n, U32.to_nat(k)),
            NatProof.Nat.is_lt_succ_self(U32.to_nat(k))))))
  +hkle : {U32.is_le(U32.inc(k), U32.max(maxk, 2)) == True{} : Bool} =
    CT.u32_le_of_nat(U32.inc(k), U32.max(maxk, 2),
      NatProof.Nat.is_le_eq_l(U32.to_nat(U32.max(maxk, 2)),
        Nat.add(1n, U32.to_nat(k)), U32.to_nat(U32.inc(k)),
        Equal.sym(Nat, U32.to_nat(U32.inc(k)), Nat.add(1n, U32.to_nat(k)), hinck),
        FT.FT.nat_le_succ_of_lt(U32.to_nat(k), U32.to_nat(U32.max(maxk, 2)),
          hklt)))
  +hpos : {CT.pos(U32.inc(k), 0, c) == 1n+CT.pos(k, n, c) : Nat} =
    Equal.trans(Nat,
      CT.pos(U32.inc(k), 0, c),
      Nat.mul(1n+U32.to_nat(k), W),
      1n+CT.pos(k, n, c),
      Equal.trans(Nat,
        Nat.add(Nat.mul(U32.to_nat(U32.inc(k)), W), 0n),
        Nat.mul(U32.to_nat(U32.inc(k)), W),
        Nat.mul(1n+U32.to_nat(k), W),
        NatProof.NatPrf.add_zero(Nat.mul(U32.to_nat(U32.inc(k)), W)),
        Equal.cong(Nat, Nat, z => Nat.mul(z, W),
          U32.to_nat(U32.inc(k)), 1n+U32.to_nat(k), hinck)),
      Equal.sym(Nat, 1n+CT.pos(k, n, c), Nat.mul(1n+U32.to_nat(k), W), esucc))
  +rklo : {U32.is_le(2, CT.capv_next_k(k, n, maxk, c)) == True{} : Bool} =
    %Equal.sym(U32, CT.capv_next_k(k, n, maxk, c), U32.inc(k), ekn) :
      {U32.is_le(2, _) == True{} : Bool}
    h2le
  +rkhi : {U32.is_le(CT.capv_next_k(k, n, maxk, c), U32.max(maxk, 2)) == True{}
           : Bool} =
    %Equal.sym(U32, CT.capv_next_k(k, n, maxk, c), U32.inc(k), ekn) :
      {U32.is_le(_, U32.max(maxk, 2)) == True{} : Bool}
    hkle
  +rn : {U32.is_le(CT.capv_next_n(n, c), c) == True{} : Bool} =
    %Equal.sym(U32, CT.capv_next_n(n, c), 0, enn) :
      {U32.is_le(_, c) == True{} : Bool}
    CT.u32_le_zero_l(c)
  +rpos : {CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c)
           == 1n+CT.pos(k, n, c) : Nat} =
    Equal.trans(Nat,
      CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c),
      CT.pos(U32.inc(k), 0, c),
      1n+CT.pos(k, n, c),
      Equal.trans(Nat,
        CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c),
        CT.pos(U32.inc(k), CT.capv_next_n(n, c), c),
        CT.pos(U32.inc(k), 0, c),
        Equal.cong(U32, Nat, z => CT.pos(z, CT.capv_next_n(n, c), c),
          CT.capv_next_k(k, n, maxk, c), U32.inc(k), ekn),
        Equal.cong(U32, Nat, z => CT.pos(U32.inc(k), z, c),
          CT.capv_next_n(n, c), 0, enn)),
      hpos)
  Arr.DPair{rklo, Arr.DPair{rkhi, Arr.DPair{rn, rpos}}}

def CT.step_inv_go(+k: U32, +n: U32, +maxk: U32, +c: U32, +p: Nat, b: Bool,
    +eb: {b == U32.is_eq(n, c) : Bool},
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, U32.max(maxk, 2)) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hsum: {Nat.add(CT.pos(k, n, c), 1n+p) == CT.end_pos(maxk, c) : Nat},
    +hp: {Nat.is_lt(0n, p) == True{} : Bool}) ->
  CT.StepInv(k, n, maxk, c):
  match b:
    case True{}:
      CT.step_inv_eq(k, n, maxk, c, p, hmk, hc, hklo, hkhi, hsum, hp,
        Equal.sym(Bool, True{}, U32.is_eq(n, c), eb))
    case False{}:
      CT.step_inv_lt(k, n, maxk, c, hc, hklo, hkhi, hn,
        Equal.sym(Bool, False{}, U32.is_eq(n, c), eb))

# Per-step invariant of `H.cap_n` / `CT.capv`: when `p > 0`, the next `(k, n)`
# stays in range and advances `CT.pos` by exactly 1.
def CT.step_inv(+k: U32, +n: U32, +maxk: U32, +c: U32, +p: Nat,
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, U32.max(maxk, 2)) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hsum: {Nat.add(CT.pos(k, n, c), 1n+p) == CT.end_pos(maxk, c) : Nat},
    +hp: {Nat.is_lt(0n, p) == True{} : Bool}) ->
  CT.StepInv(k, n, maxk, c):
  CT.step_inv_go(k, n, maxk, c, p, U32.is_eq(n, c), {==}, hmk, hc, hklo, hkhi,
    hn, hsum, hp)

# ---------------------------------------------------------------------------
# Loop invariant over fuel: frame and fill spec on `CT.capv`
# ---------------------------------------------------------------------------

def CT.nat_pos_of_ne_zero(p: Nat, +h: {Nat.is_eq(p, 0n) == False{} : Bool}) ->
  {Nat.is_lt(0n, p) == True{} : Bool}:
  match p:
    case 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        Logic.Proof.true_ne_false(h))
    case 1n+q:
      {==}

def CT.step_inv_elim(-T: Type, +k: U32, +n: U32, +maxk: U32, +c: U32,
    s: CT.StepInv(k, n, maxk, c),
    cont: {U32.is_le(2, CT.capv_next_k(k, n, maxk, c)) == True{} : Bool} ->
          {U32.is_le(CT.capv_next_k(k, n, maxk, c), U32.max(maxk, 2)) == True{} : Bool} ->
          {U32.is_le(CT.capv_next_n(n, c), c) == True{} : Bool} ->
          {CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c)
           == 1n+CT.pos(k, n, c) : Nat} -> T) -> T:
  match s:
    case Arr.DPair{rklo, r1}:
      match r1:
        case Arr.DPair{rkhi, r2}:
          match r2:
            case Arr.DPair{rn, rpos}:
              cont(rklo, rkhi, rn, rpos)

# `a < a + (1 + p)`.
def CT.lt_add_succ(+a: Nat, +p: Nat) ->
  {Nat.is_lt(a, Nat.add(a, 1n+p)) == True{} : Bool}:
  +h0 : {Nat.is_lt(Nat.add(a, 0n), Nat.add(a, 1n+p)) == True{} : Bool} =
    FT.FT.nat_lt_add_l(0n, 1n+p, a, {==})
  CB.CB.lt_eq_l(Nat.add(a, 1n+p), Nat.add(a, 0n), a,
    NatProof.NatPrf.add_zero(a), h0)

# Frame continuation: if `p == 0`, stop; if `p > 0`, advance one step and recurse.
def CT.frame_cont(+d: Nat, +p: Nat, +k: U32, +n: U32, +maxk: U32, +c: U32,
    +gg: U32, +t1: EV.EV.Tr, +x: U32, bz: Bool,
    +ebz: {bz == Nat.is_eq(p, 0n) : Bool},
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, U32.max(maxk, 2)) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hsum: {Nat.add(CT.pos(k, n, c), 1n+p) == CT.end_pos(maxk, c) : Nat},
    +hout: {Bool.or(
              Nat.is_lt(U32.to_nat(x),
                        Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c))),
              Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
                        U32.to_nat(x))) == True{} : Bool},
    ih: {U32.is_le(2, CT.capv_next_k(k, n, maxk, c)) == True{} : Bool} ->
        {U32.is_le(CT.capv_next_k(k, n, maxk, c), U32.max(maxk, 2)) == True{} : Bool} ->
        {U32.is_le(CT.capv_next_n(n, c), c) == True{} : Bool} ->
        {Nat.add(CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c), p)
         == CT.end_pos(maxk, c) : Nat} ->
        {Bool.or(
           Nat.is_lt(U32.to_nat(x),
                     Nat.add(U32.to_nat(G.off_cap(c, gg)),
                             CT.pos(CT.capv_next_k(k, n, maxk, c),
                                    CT.capv_next_n(n, c), c))),
           Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
                     U32.to_nat(x))) == True{} : Bool} ->
        {EV.EV.vget(CT.capv(p, CT.capv_next_k(k, n, maxk, c),
                            CT.capv_next_n(n, c), maxk, c, gg, t1), x)
         == EV.EV.vget(t1, x) : U32}) ->
  {EV.EV.vget(CT.capv(p, CT.capv_next_k(k, n, maxk, c),
                      CT.capv_next_n(n, c), maxk, c, gg, t1), x)
   == EV.EV.vget(t1, x) : U32}:
  match bz:
    case True{}:
      +ep0 : {p == 0n : Nat} =
        NatProof.NatPrf.is_eq_true(p, 0n,
          Equal.sym(Bool, True{}, Nat.is_eq(p, 0n), ebz))
      %Equal.sym(Nat, p, 0n, ep0) :
        {EV.EV.vget(CT.capv(_, CT.capv_next_k(k, n, maxk, c),
                            CT.capv_next_n(n, c), maxk, c, gg, t1), x)
         == EV.EV.vget(t1, x) : U32}
      {==}
    case False{}:
      +hp : {Nat.is_lt(0n, p) == True{} : Bool} =
        CT.nat_pos_of_ne_zero(p, Equal.sym(Bool, False{}, Nat.is_eq(p, 0n), ebz))
      CT.step_inv_elim(
        {EV.EV.vget(CT.capv(p, CT.capv_next_k(k, n, maxk, c),
                            CT.capv_next_n(n, c), maxk, c, gg, t1), x)
         == EV.EV.vget(t1, x) : U32},
        k, n, maxk, c,
        CT.step_inv(k, n, maxk, c, p, hmk, hc, hklo, hkhi, hn, hsum, hp),
        rklo => rkhi => rn => +rpos => (
          +hsum2 : {Nat.add(CT.pos(CT.capv_next_k(k, n, maxk, c),
                                   CT.capv_next_n(n, c), c), p)
                    == CT.end_pos(maxk, c) : Nat} =
            Equal.trans(Nat,
              Nat.add(CT.pos(CT.capv_next_k(k, n, maxk, c),
                             CT.capv_next_n(n, c), c), p),
              Nat.add(1n+CT.pos(k, n, c), p),
              CT.end_pos(maxk, c),
              Equal.cong(Nat, Nat, z => Nat.add(z, p),
                CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c),
                1n+CT.pos(k, n, c), rpos),
              Equal.trans(Nat,
                Nat.add(1n+CT.pos(k, n, c), p),
                Nat.add(CT.pos(k, n, c), 1n+p),
                CT.end_pos(maxk, c),
                Equal.sym(Nat, Nat.add(CT.pos(k, n, c), 1n+p),
                  Nat.add(1n+CT.pos(k, n, c), p),
                  CT.add_succ_r_to_l(CT.pos(k, n, c), p)),
                hsum))
          +hout2 : {Bool.or(
                      Nat.is_lt(U32.to_nat(x),
                                Nat.add(U32.to_nat(G.off_cap(c, gg)),
                                        CT.pos(CT.capv_next_k(k, n, maxk, c),
                                               CT.capv_next_n(n, c), c))),
                      Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)),
                                        CT.end_pos(maxk, c)),
                                U32.to_nat(x))) == True{} : Bool} =
            CT.or_elim(
              {Bool.or(
                 Nat.is_lt(U32.to_nat(x),
                           Nat.add(U32.to_nat(G.off_cap(c, gg)),
                                   CT.pos(CT.capv_next_k(k, n, maxk, c),
                                          CT.capv_next_n(n, c), c))),
                 Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)),
                                   CT.end_pos(maxk, c)),
                           U32.to_nat(x))) == True{} : Bool},
              Nat.is_lt(U32.to_nat(x),
                        Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c))),
              Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
                        U32.to_nat(x)),
              hout,
              ha => CT.or_l(
                Nat.is_lt(U32.to_nat(x),
                          Nat.add(U32.to_nat(G.off_cap(c, gg)),
                                  CT.pos(CT.capv_next_k(k, n, maxk, c),
                                         CT.capv_next_n(n, c), c))),
                Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
                          U32.to_nat(x)),
                CB.CB.lt_eq_r(U32.to_nat(x),
                  Nat.add(U32.to_nat(G.off_cap(c, gg)), 1n+CT.pos(k, n, c)),
                  Nat.add(U32.to_nat(G.off_cap(c, gg)),
                          CT.pos(CT.capv_next_k(k, n, maxk, c),
                                 CT.capv_next_n(n, c), c)),
                  Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(G.off_cap(c, gg)), z),
                    1n+CT.pos(k, n, c),
                    CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c),
                    Equal.sym(Nat,
                      CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c),
                      1n+CT.pos(k, n, c), rpos)),
                  NatProof.Nat.is_lt_le_trans(U32.to_nat(x),
                    Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
                    Nat.add(U32.to_nat(G.off_cap(c, gg)), 1n+CT.pos(k, n, c)),
                    ha,
                    NatProof.Nat.is_le_add_l(CT.pos(k, n, c), 1n+CT.pos(k, n, c),
                      U32.to_nat(G.off_cap(c, gg)),
                      NatProof.Nat.is_le_of_lt(CT.pos(k, n, c), 1n+CT.pos(k, n, c),
                        NatProof.Nat.is_lt_succ_self(CT.pos(k, n, c))))))),
              hb => CT.or_r(
                Nat.is_lt(U32.to_nat(x),
                          Nat.add(U32.to_nat(G.off_cap(c, gg)),
                                  CT.pos(CT.capv_next_k(k, n, maxk, c),
                                         CT.capv_next_n(n, c), c))),
                Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
                          U32.to_nat(x)),
                hb))
          ih(rklo, rkhi, rn, hsum2, hout2)))

# Frame of `CT.capv`: any in-range cell outside `[off_cap + cur_pos, off_cap + end_pos)`
# keeps its value.
def CT.capv_frame(+d: Nat, +fuel: Nat, +k: U32, +n: U32, +maxk: U32, +c: U32,
    +gg: U32, +t: EV.EV.Tr, +x: U32,
    +hdm: EV.EV.TDepth(d, t),
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, U32.max(maxk, 2)) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hsum: {Nat.add(CT.pos(k, n, c), fuel) == CT.end_pos(maxk, c) : Nat},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hout: {Bool.or(
              Nat.is_lt(U32.to_nat(x),
                        Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c))),
              Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
                        U32.to_nat(x))) == True{} : Bool}) ->
  {EV.EV.vget(CT.capv(fuel, k, n, maxk, c, gg, t), x) == EV.EV.vget(t, x) : U32}:
  match fuel:
    case 0n:
      {==}
    case 1n++p:
      +v = U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k)))
      +widx = S.cap_at(k, n, c, gg)
      +t1 = EV.EV.vset(t, widx, v)
      +hk256 : {U32.is_lt(k, G.caprows()) == True{} : Bool} =
        CT.k_lt_caprows(k, maxk, hmk, hkhi)
      +ew : {U32.to_nat(widx)
             == Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)) : Nat} =
        CT.cap_at_nat(k, n, c, gg, hlay, hk256, hn, hc)
      +hzw : {Arr.Arr.u32_zero_from(d, widx) == True{} : Bool} =
        CT.cap_at_zf(d, k, n, c, gg, hlay, hd, hfit, hk256, hn, hc)
      +hlt_pe : {Nat.is_lt(CT.pos(k, n, c), CT.end_pos(maxk, c)) == True{} : Bool} =
        CB.CB.lt_eq_r(CT.pos(k, n, c), Nat.add(CT.pos(k, n, c), 1n+p),
          CT.end_pos(maxk, c), hsum, CT.lt_add_succ(CT.pos(k, n, c), p))
      +hne : {U32.is_eq(widx, x) == False{} : Bool} =
        CT.or_elim(
          {U32.is_eq(widx, x) == False{} : Bool},
          Nat.is_lt(U32.to_nat(x),
                    Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c))),
          Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
                    U32.to_nat(x)),
          hout,
          ha => GL.GL.ne_idx_sym(widx, x,
            CB.CB.lt_eq_r(U32.to_nat(x),
              Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
              U32.to_nat(widx),
              Equal.sym(Nat, U32.to_nat(widx),
                Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)), ew),
              ha)),
          hb => GL.GL.ne_idx(widx, x,
            CB.CB.lt_eq_l(U32.to_nat(x),
              Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
              U32.to_nat(widx),
              Equal.sym(Nat, U32.to_nat(widx),
                Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)), ew),
              NatProof.Nat.is_lt_le_trans(
                Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
                Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
                U32.to_nat(x),
                FT.FT.nat_lt_add_l(CT.pos(k, n, c), CT.end_pos(maxk, c),
                  U32.to_nat(G.off_cap(c, gg)), hlt_pe),
                hb))))
      +ecell : {EV.EV.vget(t1, x) == EV.EV.vget(t, x) : U32} =
        EV.EV.vget_vset_diff(d, t, widx, x, v, hdm, hd, hzw, hzx, hne)
      +hdm1 : EV.EV.TDepth(d, t1) = EV.EV.tdepth_vset(d, t, widx, v, hdm)
      +erest : {EV.EV.vget(CT.capv(p, CT.capv_next_k(k, n, maxk, c),
                                   CT.capv_next_n(n, c), maxk, c, gg, t1), x)
                == EV.EV.vget(t1, x) : U32} =
        CT.frame_cont(d, p, k, n, maxk, c, gg, t1, x, Nat.is_eq(p, 0n), {==},
          hmk, hc, hklo, hkhi, hn, hsum, hout,
          rklo => rkhi => rn => hsum2 => hout2 =>
            CT.capv_frame(d, p, CT.capv_next_k(k, n, maxk, c),
              CT.capv_next_n(n, c), maxk, c, gg, t1, x, hdm1, hlay, hd, hfit,
              hmk, hc, rklo, rkhi, rn, hsum2, hzx, hout2))
      Equal.trans(U32,
        EV.EV.vget(CT.capv(1n+p, k, n, maxk, c, gg, t), x),
        EV.EV.vget(t1, x),
        EV.EV.vget(t, x),
        erest, ecell)

# Every valid target `(tk, tn)` with `tk <= maxk` and `tn <= c` lies below `CT.end_pos`.
def CT.target_lt_end(+tk: U32, +tn: U32, +maxk: U32, +c: U32,
    +htkhi: {U32.is_le(tk, maxk) == True{} : Bool},
    +htn: {U32.is_le(tn, c) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool}) ->
  {Nat.is_lt(CT.pos(tk, tn, c), CT.end_pos(maxk, c)) == True{} : Bool}:
  +h1 : {Nat.is_le(U32.to_nat(tk), U32.to_nat(U32.max(maxk, 2))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(tk), U32.to_nat(maxk),
      U32.to_nat(U32.max(maxk, 2)),
      CT.nat_le_of_u32(tk, maxk, htkhi),
      CT.nat_le_of_u32(maxk, U32.max(maxk, 2), CT.u32_max_ge_l(maxk, 2)))
  CT.pos_lt_size(U32.to_nat(tk), U32.to_nat(tn), U32.to_nat(U32.inc(c)),
    1n+U32.to_nat(U32.max(maxk, 2)),
    NatProof.Nat.is_lt_succ_of_le(U32.to_nat(tk), U32.to_nat(U32.max(maxk, 2)), h1),
    CT.n_lt_width(tn, c, htn, hc))

# If `a + (1 + p) == e` and `a < b < e`, then `0 < p`.
def CT.p_pos_of_between(+a: Nat, +b: Nat, +p: Nat, +e: Nat,
    +hsum: {Nat.add(a, 1n+p) == e : Nat},
    +hab: {Nat.is_lt(a, b) == True{} : Bool},
    +hbe: {Nat.is_lt(b, e) == True{} : Bool}) ->
  {Nat.is_lt(0n, p) == True{} : Bool}:
  match p:
    case 0n:
      +h1 : {Nat.is_le(1n+a, b) == True{} : Bool} =
        FT.FT.nat_le_succ_of_lt(a, b, hab)
      +h2 : {Nat.is_lt(1n+a, e) == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(1n+a, b, e, h1, hbe)
      +ee : {1n+a == e : Nat} =
        Equal.trans(Nat, 1n+a, Nat.add(a, 1n), e,
          Equal.sym(Nat, Nat.add(a, 1n), 1n+a,
            Equal.trans(Nat, Nat.add(a, 1n), 1n+Nat.add(a, 0n), 1n+a,
              NatProof.NatPrf.add_succ(a, 0n),
              Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, 0n), a,
                NatProof.NatPrf.add_zero(a)))),
          hsum)
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        NatProof.Nat.not_lt_self(e, CB.CB.lt_eq_l(e, 1n+a, e, ee, h2)))
    case 1n+q:
      {==}

# Helper for the `CT.pos(k, n, c) == CT.pos(tk, tn, c)` branch of `CT.capv_cell`.
def CT.cell_hit_cont(+d: Nat, +p: Nat, +k: U32, +n: U32, +maxk: U32, +c: U32,
    +gg: U32, +t1: EV.EV.Tr, +tk: U32, +tn: U32, bz: Bool,
    +ebz: {bz == Nat.is_eq(p, 0n) : Bool},
    +hdm1: EV.EV.TDepth(d, t1),
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, U32.max(maxk, 2)) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hsum: {Nat.add(CT.pos(k, n, c), 1n+p) == CT.end_pos(maxk, c) : Nat},
    +epos: {CT.pos(k, n, c) == CT.pos(tk, tn, c) : Nat},
    +hzt: {Arr.Arr.u32_zero_from(d, S.cap_at(tk, tn, c, gg)) == True{} : Bool},
    +etn: {U32.to_nat(S.cap_at(tk, tn, c, gg))
           == Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(tk, tn, c)) : Nat}) ->
  {EV.EV.vget(CT.capv(p, CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c),
                      maxk, c, gg, t1), S.cap_at(tk, tn, c, gg))
   == EV.EV.vget(t1, S.cap_at(tk, tn, c, gg)) : U32}:
  match bz:
    case True{}:
      +ep0 : {p == 0n : Nat} =
        NatProof.NatPrf.is_eq_true(p, 0n,
          Equal.sym(Bool, True{}, Nat.is_eq(p, 0n), ebz))
      %Equal.sym(Nat, p, 0n, ep0) :
        {EV.EV.vget(CT.capv(_, CT.capv_next_k(k, n, maxk, c),
                            CT.capv_next_n(n, c), maxk, c, gg, t1),
                    S.cap_at(tk, tn, c, gg))
         == EV.EV.vget(t1, S.cap_at(tk, tn, c, gg)) : U32}
      {==}
    case False{}:
      +hp : {Nat.is_lt(0n, p) == True{} : Bool} =
        CT.nat_pos_of_ne_zero(p, Equal.sym(Bool, False{}, Nat.is_eq(p, 0n), ebz))
      CT.step_inv_elim(
        {EV.EV.vget(CT.capv(p, CT.capv_next_k(k, n, maxk, c),
                            CT.capv_next_n(n, c), maxk, c, gg, t1),
                    S.cap_at(tk, tn, c, gg))
         == EV.EV.vget(t1, S.cap_at(tk, tn, c, gg)) : U32},
        k, n, maxk, c,
        CT.step_inv(k, n, maxk, c, p, hmk, hc, hklo, hkhi, hn, hsum, hp),
        rklo => rkhi => rn => +rpos => (
          +hsum2 : {Nat.add(CT.pos(CT.capv_next_k(k, n, maxk, c),
                                   CT.capv_next_n(n, c), c), p)
                    == CT.end_pos(maxk, c) : Nat} =
            Equal.trans(Nat,
              Nat.add(CT.pos(CT.capv_next_k(k, n, maxk, c),
                             CT.capv_next_n(n, c), c), p),
              Nat.add(1n+CT.pos(k, n, c), p),
              CT.end_pos(maxk, c),
              Equal.cong(Nat, Nat, z => Nat.add(z, p),
                CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c),
                1n+CT.pos(k, n, c), rpos),
              Equal.trans(Nat,
                Nat.add(1n+CT.pos(k, n, c), p),
                Nat.add(CT.pos(k, n, c), 1n+p),
                CT.end_pos(maxk, c),
                Equal.sym(Nat, Nat.add(CT.pos(k, n, c), 1n+p),
                  Nat.add(1n+CT.pos(k, n, c), p),
                  CT.add_succ_r_to_l(CT.pos(k, n, c), p)),
                hsum))
          +hlt_t : {Nat.is_lt(U32.to_nat(S.cap_at(tk, tn, c, gg)),
                              Nat.add(U32.to_nat(G.off_cap(c, gg)),
                                      CT.pos(CT.capv_next_k(k, n, maxk, c),
                                             CT.capv_next_n(n, c), c)))
                    == True{} : Bool} =
            CB.CB.lt_eq_l(
              Nat.add(U32.to_nat(G.off_cap(c, gg)),
                      CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c)),
              Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(tk, tn, c)),
              U32.to_nat(S.cap_at(tk, tn, c, gg)),
              Equal.sym(Nat, U32.to_nat(S.cap_at(tk, tn, c, gg)),
                Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(tk, tn, c)), etn),
              FT.FT.nat_lt_add_l(CT.pos(tk, tn, c),
                CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c),
                U32.to_nat(G.off_cap(c, gg)),
                CB.CB.lt_eq_r(CT.pos(tk, tn, c), 1n+CT.pos(k, n, c),
                  CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c),
                  Equal.sym(Nat,
                    CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c),
                    1n+CT.pos(k, n, c), rpos),
                  CB.CB.lt_eq_l(1n+CT.pos(k, n, c), CT.pos(k, n, c),
                    CT.pos(tk, tn, c), epos,
                    NatProof.Nat.is_lt_succ_self(CT.pos(k, n, c))))))
          +hout2 : {Bool.or(
                      Nat.is_lt(U32.to_nat(S.cap_at(tk, tn, c, gg)),
                                Nat.add(U32.to_nat(G.off_cap(c, gg)),
                                        CT.pos(CT.capv_next_k(k, n, maxk, c),
                                               CT.capv_next_n(n, c), c))),
                      Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)),
                                        CT.end_pos(maxk, c)),
                                U32.to_nat(S.cap_at(tk, tn, c, gg))))
                    == True{} : Bool} =
            CT.or_l(
              Nat.is_lt(U32.to_nat(S.cap_at(tk, tn, c, gg)),
                        Nat.add(U32.to_nat(G.off_cap(c, gg)),
                                CT.pos(CT.capv_next_k(k, n, maxk, c),
                                       CT.capv_next_n(n, c), c))),
              Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
                        U32.to_nat(S.cap_at(tk, tn, c, gg))),
              hlt_t)
          CT.capv_frame(d, p, CT.capv_next_k(k, n, maxk, c),
            CT.capv_next_n(n, c), maxk, c, gg, t1, S.cap_at(tk, tn, c, gg),
            hdm1, hlay, hd, hfit, hmk, hc, rklo, rkhi, rn, hsum2, hzt, hout2)))

def CT.divmod_elim(-T: Type, +k1: Nat, +k2: Nat, +n1: Nat, +n2: Nat,
    p: Arr.Arr.DPair<{k1 == k2 : Nat}, {n1 == n2 : Nat}>,
    cont: {k1 == k2 : Nat} -> {n1 == n2 : Nat} -> T) -> T:
  match p:
    case Arr.DPair{ek, en}:
      cont(ek, en)

# Fill invariant of `CT.capv`: any target `(tk, tn)` at or after `(k, n)` holds
# its capacity bound after the loop finishes.
def CT.capv_cell(+d: Nat, +fuel: Nat, +k: U32, +n: U32, +maxk: U32, +c: U32,
    +gg: U32, +t: EV.EV.Tr, +tk: U32, +tn: U32,
    +hdm: EV.EV.TDepth(d, t),
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, U32.max(maxk, 2)) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hsum: {Nat.add(CT.pos(k, n, c), fuel) == CT.end_pos(maxk, c) : Nat},
    +htklo: {U32.is_le(2, tk) == True{} : Bool},
    +htkhi: {U32.is_le(tk, maxk) == True{} : Bool},
    +htn: {U32.is_le(tn, c) == True{} : Bool},
    +hpos: {Nat.is_le(CT.pos(k, n, c), CT.pos(tk, tn, c)) == True{} : Bool}) ->
  {EV.EV.vget(CT.capv(fuel, k, n, maxk, c, gg, t), S.cap_at(tk, tn, c, gg))
   == U32.from_nat(B.capacity_bound(U32.to_nat(tn), U32.to_nat(tk))) : U32}:
  match fuel:
    case 0n:
      +ht_end : {Nat.is_lt(CT.pos(tk, tn, c), CT.end_pos(maxk, c)) == True{} : Bool} =
        CT.target_lt_end(tk, tn, maxk, c, htkhi, htn, hc)
      +e0 : {CT.pos(k, n, c) == CT.end_pos(maxk, c) : Nat} =
        Equal.trans(Nat, CT.pos(k, n, c), Nat.add(CT.pos(k, n, c), 0n),
          CT.end_pos(maxk, c),
          Equal.sym(Nat, Nat.add(CT.pos(k, n, c), 0n), CT.pos(k, n, c),
            NatProof.NatPrf.add_zero(CT.pos(k, n, c))),
          hsum)
      +hlt_self : {Nat.is_lt(CT.end_pos(maxk, c), CT.end_pos(maxk, c))
                   == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(CT.end_pos(maxk, c), CT.pos(tk, tn, c),
          CT.end_pos(maxk, c),
          NatProof.Nat.is_le_eq_l(CT.pos(tk, tn, c), CT.pos(k, n, c),
            CT.end_pos(maxk, c), e0, hpos),
          ht_end)
      Empty.absurd(
        {EV.EV.vget(t, S.cap_at(tk, tn, c, gg))
         == U32.from_nat(B.capacity_bound(U32.to_nat(tn), U32.to_nat(tk))) : U32},
        NatProof.Nat.not_lt_self(CT.end_pos(maxk, c), hlt_self))
    case 1n++p:
      +ht_end : {Nat.is_lt(CT.pos(tk, tn, c), CT.end_pos(maxk, c)) == True{} : Bool} =
        CT.target_lt_end(tk, tn, maxk, c, htkhi, htn, hc)
      +v = U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k)))
      +widx = S.cap_at(k, n, c, gg)
      +t1 = EV.EV.vset(t, widx, v)
      +hdm1 : EV.EV.TDepth(d, t1) = EV.EV.tdepth_vset(d, t, widx, v, hdm)
      CT.cmp_elim(
        {EV.EV.vget(CT.capv(1n+p, k, n, maxk, c, gg, t), S.cap_at(tk, tn, c, gg))
         == U32.from_nat(B.capacity_bound(U32.to_nat(tn), U32.to_nat(tk))) : U32},
        CT.pos(k, n, c), CT.pos(tk, tn, c),
        CT.cmp_le(CT.pos(k, n, c), CT.pos(tk, tn, c), hpos),
        +epos => (
          CT.divmod_elim(
            {EV.EV.vget(CT.capv(1n+p, k, n, maxk, c, gg, t),
                        S.cap_at(tk, tn, c, gg))
             == U32.from_nat(B.capacity_bound(U32.to_nat(tn), U32.to_nat(tk)))
             : U32},
            U32.to_nat(k), U32.to_nat(tk), U32.to_nat(n), U32.to_nat(tn),
            CT.divmod_uniq(U32.to_nat(k), U32.to_nat(tk), U32.to_nat(n),
              U32.to_nat(tn), U32.to_nat(U32.inc(c)),
              CT.n_lt_width(n, c, hn, hc), CT.n_lt_width(tn, c, htn, hc), epos),
            +ekn => +enn => (
              +ek : {k == tk : U32} = CT.u32_eq_of_to_nat_eq(k, tk, ekn)
              +en : {n == tn : U32} = CT.u32_eq_of_to_nat_eq(n, tn, enn)
              +eidx : {widx == S.cap_at(tk, tn, c, gg) : U32} =
                Equal.trans(U32, S.cap_at(k, n, c, gg), S.cap_at(tk, n, c, gg),
                  S.cap_at(tk, tn, c, gg),
                  Equal.cong(U32, U32, z => S.cap_at(z, n, c, gg), k, tk, ek),
                  Equal.cong(U32, U32, z => S.cap_at(tk, z, c, gg), n, tn, en))
              +ev : {v == U32.from_nat(B.capacity_bound(U32.to_nat(tn),
                                                        U32.to_nat(tk))) : U32} =
                Equal.trans(U32,
                  U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k))),
                  U32.from_nat(B.capacity_bound(U32.to_nat(tn), U32.to_nat(k))),
                  U32.from_nat(B.capacity_bound(U32.to_nat(tn), U32.to_nat(tk))),
                  Equal.cong(Nat, U32,
                    z => U32.from_nat(B.capacity_bound(z, U32.to_nat(k))),
                    U32.to_nat(n), U32.to_nat(tn), enn),
                  Equal.cong(Nat, U32,
                    z => U32.from_nat(B.capacity_bound(U32.to_nat(tn), z)),
                    U32.to_nat(k), U32.to_nat(tk), ekn))
              +ehit : {EV.EV.vget(t1, S.cap_at(tk, tn, c, gg))
                       == U32.from_nat(B.capacity_bound(U32.to_nat(tn),
                                                        U32.to_nat(tk))) : U32} =
                Equal.trans(U32,
                  EV.EV.vget(t1, S.cap_at(tk, tn, c, gg)),
                  EV.EV.vget(t1, widx),
                  U32.from_nat(B.capacity_bound(U32.to_nat(tn), U32.to_nat(tk))),
                  Equal.cong(U32, U32, z => EV.EV.vget(t1, z),
                    S.cap_at(tk, tn, c, gg), widx,
                    Equal.sym(U32, widx, S.cap_at(tk, tn, c, gg), eidx)),
                  Equal.trans(U32, EV.EV.vget(t1, widx), v,
                    U32.from_nat(B.capacity_bound(U32.to_nat(tn), U32.to_nat(tk))),
                    EV.EV.vget_vset_same(d, t, widx, v, hdm), ev))
              +htk256 : {U32.is_lt(tk, G.caprows()) == True{} : Bool} =
                CT.u32_lt_of_nat(tk, G.caprows(),
                  NatProof.Nat.is_le_lt_trans(U32.to_nat(tk), U32.to_nat(maxk),
                    U32.to_nat(G.caprows()),
                    CT.nat_le_of_u32(tk, maxk, htkhi),
                    CT.nat_lt_of_u32(maxk, G.caprows(), hmk)))
              +hzt : {Arr.Arr.u32_zero_from(d, S.cap_at(tk, tn, c, gg))
                      == True{} : Bool} =
                CT.cap_at_zf(d, tk, tn, c, gg, hlay, hd, hfit, htk256, htn, hc)
              +etn : {U32.to_nat(S.cap_at(tk, tn, c, gg))
                      == Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(tk, tn, c))
                      : Nat} =
                CT.cap_at_nat(tk, tn, c, gg, hlay, htk256, htn, hc)
              +efr : {EV.EV.vget(CT.capv(p, CT.capv_next_k(k, n, maxk, c),
                                         CT.capv_next_n(n, c), maxk, c, gg, t1),
                                 S.cap_at(tk, tn, c, gg))
                      == EV.EV.vget(t1, S.cap_at(tk, tn, c, gg)) : U32} =
                CT.cell_hit_cont(d, p, k, n, maxk, c, gg, t1, tk, tn,
                  Nat.is_eq(p, 0n), {==}, hdm1, hlay, hd, hfit, hmk, hc,
                  hklo, hkhi, hn, hsum, epos, hzt, etn)
              Equal.trans(U32,
                EV.EV.vget(CT.capv(1n+p, k, n, maxk, c, gg, t),
                           S.cap_at(tk, tn, c, gg)),
                EV.EV.vget(t1, S.cap_at(tk, tn, c, gg)),
                U32.from_nat(B.capacity_bound(U32.to_nat(tn), U32.to_nat(tk))),
                efr, ehit)))),
        +hlt => (
          +hp : {Nat.is_lt(0n, p) == True{} : Bool} =
            CT.p_pos_of_between(CT.pos(k, n, c), CT.pos(tk, tn, c), p,
              CT.end_pos(maxk, c), hsum, hlt, ht_end)
          CT.step_inv_elim(
            {EV.EV.vget(CT.capv(1n+p, k, n, maxk, c, gg, t),
                        S.cap_at(tk, tn, c, gg))
             == U32.from_nat(B.capacity_bound(U32.to_nat(tn), U32.to_nat(tk)))
             : U32},
            k, n, maxk, c,
            CT.step_inv(k, n, maxk, c, p, hmk, hc, hklo, hkhi, hn, hsum, hp),
            rklo => rkhi => rn => +rpos => (
              +hsum2 : {Nat.add(CT.pos(CT.capv_next_k(k, n, maxk, c),
                                       CT.capv_next_n(n, c), c), p)
                        == CT.end_pos(maxk, c) : Nat} =
                Equal.trans(Nat,
                  Nat.add(CT.pos(CT.capv_next_k(k, n, maxk, c),
                                 CT.capv_next_n(n, c), c), p),
                  Nat.add(1n+CT.pos(k, n, c), p),
                  CT.end_pos(maxk, c),
                  Equal.cong(Nat, Nat, z => Nat.add(z, p),
                    CT.pos(CT.capv_next_k(k, n, maxk, c),
                           CT.capv_next_n(n, c), c),
                    1n+CT.pos(k, n, c), rpos),
                  Equal.trans(Nat,
                    Nat.add(1n+CT.pos(k, n, c), p),
                    Nat.add(CT.pos(k, n, c), 1n+p),
                    CT.end_pos(maxk, c),
                    Equal.sym(Nat, Nat.add(CT.pos(k, n, c), 1n+p),
                      Nat.add(1n+CT.pos(k, n, c), p),
                      CT.add_succ_r_to_l(CT.pos(k, n, c), p)),
                    hsum))
              +hpos2 : {Nat.is_le(CT.pos(CT.capv_next_k(k, n, maxk, c),
                                         CT.capv_next_n(n, c), c),
                                  CT.pos(tk, tn, c)) == True{} : Bool} =
                NatProof.Nat.is_le_eq_l(CT.pos(tk, tn, c), 1n+CT.pos(k, n, c),
                  CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c),
                  Equal.sym(Nat,
                    CT.pos(CT.capv_next_k(k, n, maxk, c), CT.capv_next_n(n, c), c),
                    1n+CT.pos(k, n, c), rpos),
                  FT.FT.nat_le_succ_of_lt(CT.pos(k, n, c), CT.pos(tk, tn, c), hlt))
              CT.capv_cell(d, p, CT.capv_next_k(k, n, maxk, c),
                CT.capv_next_n(n, c), maxk, c, gg, t1, tk, tn, hdm1, hlay, hd,
                hfit, hmk, hc, rklo, rkhi, rn, hsum2, htklo, htkhi, htn, hpos2)))))

# ---------------------------------------------------------------------------
# Specialization to `H.cap_fill` (Part 1: fill spec and frame)
# ---------------------------------------------------------------------------

def CT.two_add_sub1(m: Nat, +hm: {Nat.is_le(1n, m) == True{} : Bool}) ->
  {Nat.add(2n, Nat.sub(m, 1n)) == 1n+m : Nat}:
  match m:
    case 0n:
      Empty.absurd({Nat.add(2n, Nat.sub(0n, 1n)) == 1n : Nat},
        Logic.Proof.false_ne_true(hm))
    case 1n+mp:
      Equal.cong(Nat, Nat, z => 2n+z, Nat.sub(mp, 0n), mp,
        FT.FT.nat_sub_zero(mp))

def CT.fill_init_sum(+maxk: U32, +c: U32) ->
  {Nat.add(CT.pos(2, 0, c), CT.fill_fuel(maxk, c)) == CT.end_pos(maxk, c) : Nat}:
  +M : Nat = U32.to_nat(U32.max(maxk, 2))
  +W : Nat = U32.to_nat(U32.inc(c))
  +h2M : {Nat.is_le(2n, M) == True{} : Bool} =
    CT.nat_le_of_u32(2, U32.max(maxk, 2), CT.u32_max_ge_r(maxk, 2))
  +h1M : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, h2M)
  Equal.trans(Nat,
    Nat.add(Nat.add(Nat.mul(2n, W), 0n), Nat.mul(Nat.sub(M, 1n), W)),
    Nat.add(Nat.mul(2n, W), Nat.mul(Nat.sub(M, 1n), W)),
    Nat.mul(1n+M, W),
    Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(Nat.sub(M, 1n), W)),
      Nat.add(Nat.mul(2n, W), 0n), Nat.mul(2n, W),
      NatProof.NatPrf.add_zero(Nat.mul(2n, W))),
    Equal.trans(Nat,
      Nat.add(Nat.mul(2n, W), Nat.mul(Nat.sub(M, 1n), W)),
      Nat.mul(Nat.add(2n, Nat.sub(M, 1n)), W),
      Nat.mul(1n+M, W),
      Equal.sym(Nat, Nat.mul(Nat.add(2n, Nat.sub(M, 1n)), W),
        Nat.add(Nat.mul(2n, W), Nat.mul(Nat.sub(M, 1n), W)),
        CB.CB.mul_add_l(2n, Nat.sub(M, 1n), W)),
      Equal.cong(Nat, Nat, z => Nat.mul(z, W),
        Nat.add(2n, Nat.sub(M, 1n)), 1n+M, CT.two_add_sub1(M, h1M))))

# `CT.end_pos(maxk, c) <= to_nat(G.cap_size(c))` when `maxk < 256` and `c < 65536`.
def CT.end_pos_le_cap_size(+maxk: U32, +c: U32,
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool}) ->
  {Nat.is_le(CT.end_pos(maxk, c), U32.to_nat(G.cap_size(c))) == True{} : Bool}:
  +hlt : {Nat.is_lt(U32.to_nat(U32.max(maxk, 2)), U32.to_nat(G.caprows()))
          == True{} : Bool} =
    CT.nat_lt_of_u32(U32.max(maxk, 2), G.caprows(), CT.eff_maxk_lt(maxk, hmk))
  +hle : {Nat.is_le(1n+U32.to_nat(U32.max(maxk, 2)), U32.to_nat(G.caprows()))
          == True{} : Bool} =
    FT.FT.nat_le_succ_of_lt(U32.to_nat(U32.max(maxk, 2)),
      U32.to_nat(G.caprows()), hlt)
  NatProof.Nat.is_le_eq_r(CT.end_pos(maxk, c),
    Nat.mul(U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c))),
    U32.to_nat(G.cap_size(c)),
    Equal.sym(Nat, U32.to_nat(G.cap_size(c)),
      Nat.mul(U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c))),
      CT.cap_size_nat(c, hc)),
    CB.CB.is_le_mul_l(1n+U32.to_nat(U32.max(maxk, 2)),
      U32.to_nat(G.caprows()), U32.to_nat(U32.inc(c)), hle))

# Frame on the pure view `CT.capv_fill`: any in-range cell `x` outside
# `[off_cap, off_cap + cap_size(c))` keeps its value.
def CT.capv_fill_frame(+d: Nat, +maxk: U32, +c: U32, +gg: U32, +m: EV.EV.Tr,
    +x: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hx: {U32.is_lt(x, Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hout: {Bool.or(U32.is_lt(x, G.off_cap(c, gg)),
                    U32.is_le(U32.add(G.off_cap(c, gg), G.cap_size(c)), x))
            == True{} : Bool}) ->
  {EV.EV.vget(CT.capv_fill(maxk, c, gg, m), x) == EV.EV.vget(m, x) : U32}:
  +hzx : {Arr.Arr.u32_zero_from(d, x) == True{} : Bool} =
    CT.u32_zero_from_of_lt_pow2(d, x, hd, hx)
  +hout_n : {Bool.or(
               Nat.is_lt(U32.to_nat(x),
                         Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(2, 0, c))),
               Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
                         U32.to_nat(x))) == True{} : Bool} =
    CT.or_elim(
      {Bool.or(
         Nat.is_lt(U32.to_nat(x),
                   Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(2, 0, c))),
         Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
                   U32.to_nat(x))) == True{} : Bool},
      U32.is_lt(x, G.off_cap(c, gg)),
      U32.is_le(U32.add(G.off_cap(c, gg), G.cap_size(c)), x), hout,
      ha => CT.or_l(
        Nat.is_lt(U32.to_nat(x),
                  Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(2, 0, c))),
        Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
                  U32.to_nat(x)),
        NatProof.Nat.is_lt_le_trans(U32.to_nat(x),
          U32.to_nat(G.off_cap(c, gg)),
          Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(2, 0, c)),
          CT.nat_lt_of_u32(x, G.off_cap(c, gg), ha),
          FT.FT.nat_le_add_l(U32.to_nat(G.off_cap(c, gg)), CT.pos(2, 0, c)))),
      hb => CT.or_r(
        Nat.is_lt(U32.to_nat(x),
                  Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(2, 0, c))),
        Nat.is_le(Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
                  U32.to_nat(x)),
        NatProof.Nat.is_le_trans(
          Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.end_pos(maxk, c)),
          Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(G.cap_size(c))),
          U32.to_nat(x),
          NatProof.Nat.is_le_add_l(CT.end_pos(maxk, c), U32.to_nat(G.cap_size(c)),
            U32.to_nat(G.off_cap(c, gg)), CT.end_pos_le_cap_size(maxk, c, hmk, hc)),
          NatProof.Nat.is_le_eq_l(U32.to_nat(x),
            U32.to_nat(G.off_tt(c, gg)),
            Nat.add(U32.to_nat(G.off_cap(c, gg)), U32.to_nat(G.cap_size(c))),
            GL.GL.off_cap_nat(c, gg, hlay),
            CT.nat_le_of_u32(G.off_tt(c, gg), x, hb)))))
  CT.capv_frame(d, CT.fill_fuel(maxk, c), 2, 0, maxk, c, gg, m, x, hdm, hlay,
    hd, hfit, hmk, hc, {==}, CT.u32_max_ge_r(maxk, 2), CT.u32_le_zero_l(c),
    CT.fill_init_sum(maxk, c), hzx, hout_n)

# Frame of `H.cap_fill`: every in-range cell outside `[off_cap, off_cap + cap_size)`
# keeps its value.
def CT.cap_fill_frame(+d: Nat, +maxk: U32, +c: U32, +gg: U32, a: Array<U32>,
    +m: EV.EV.Tr, +x: U32,
    +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hx: {U32.is_lt(x, Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hout: {Bool.or(U32.is_lt(x, G.off_cap(c, gg)),
                    U32.is_le(U32.add(G.off_cap(c, gg), G.cap_size(c)), x))
            == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(H.cap_fill(maxk, c, gg, a)), x)
   == EV.EV.vget(m, x) : U32}:
  Equal.trans(U32,
    EV.EV.vget(EV.EV.view(H.cap_fill(maxk, c, gg, a)), x),
    EV.EV.vget(CT.capv_fill(maxk, c, gg, m), x),
    EV.EV.vget(m, x),
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x),
      EV.EV.view(H.cap_fill(maxk, c, gg, a)), CT.capv_fill(maxk, c, gg, m),
      CT.cap_fill_view(maxk, c, gg, a, m, evm)),
    CT.capv_fill_frame(d, maxk, c, gg, m, x, hdm, hlay, hd, hfit, hmk, hc,
      hx, hout))

# Fill spec on the pure view `CT.capv_fill` at `S.cap_at(k, n, c, gg)`.
def CT.capv_fill_cell_at(+d: Nat, +maxk: U32, +c: U32, +gg: U32, +m: EV.EV.Tr,
    +k: U32, +n: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, maxk) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool}) ->
  {EV.EV.vget(CT.capv_fill(maxk, c, gg, m), S.cap_at(k, n, c, gg))
   == U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k))) : U32}:
  +W : Nat = U32.to_nat(U32.inc(c))
  +hpos : {Nat.is_le(CT.pos(2, 0, c), CT.pos(k, n, c)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(CT.pos(k, n, c), Nat.mul(2n, W),
      Nat.add(Nat.mul(2n, W), 0n),
      Equal.sym(Nat, Nat.add(Nat.mul(2n, W), 0n), Nat.mul(2n, W),
        NatProof.NatPrf.add_zero(Nat.mul(2n, W))),
      NatProof.Nat.is_le_trans(Nat.mul(2n, W), Nat.mul(U32.to_nat(k), W),
        CT.pos(k, n, c),
        CB.CB.is_le_mul_l(2n, U32.to_nat(k), W, CT.nat_le_of_u32(2, k, hklo)),
        FT.FT.nat_le_add_l(Nat.mul(U32.to_nat(k), W), U32.to_nat(n))))
  CT.capv_cell(d, CT.fill_fuel(maxk, c), 2, 0, maxk, c, gg, m, k, n, hdm, hlay,
    hd, hfit, hmk, hc, {==}, CT.u32_max_ge_r(maxk, 2), CT.u32_le_zero_l(c),
    CT.fill_init_sum(maxk, c), hklo, hkhi, hn, hpos)

# Fill spec on `CT.capv_fill` at `U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n))`.
def CT.capv_fill_cell(+d: Nat, +maxk: U32, +c: U32, +gg: U32, +m: EV.EV.Tr,
    +k: U32, +n: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, maxk) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool}) ->
  {EV.EV.vget(CT.capv_fill(maxk, c, gg, m),
              U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n)))
   == U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k))) : U32}:
  +hk256 : {U32.is_lt(k, G.caprows()) == True{} : Bool} =
    CT.u32_lt_of_nat(k, G.caprows(),
      NatProof.Nat.is_le_lt_trans(U32.to_nat(k), U32.to_nat(maxk),
        U32.to_nat(G.caprows()),
        CT.nat_le_of_u32(k, maxk, hkhi),
        CT.nat_lt_of_u32(maxk, G.caprows(), hmk)))
  +eidx : {U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n))
           == S.cap_at(k, n, c, gg) : U32} =
    CT.u32_eq_of_to_nat_eq(
      U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n)),
      S.cap_at(k, n, c, gg),
      Equal.trans(Nat,
        U32.to_nat(U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n))),
        Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
        U32.to_nat(S.cap_at(k, n, c, gg)),
        CT.spec_idx_nat(k, n, c, gg, hlay, hk256, hn, hc),
        Equal.sym(Nat, U32.to_nat(S.cap_at(k, n, c, gg)),
          Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
          CT.cap_at_nat(k, n, c, gg, hlay, hk256, hn, hc))))
  Equal.trans(U32,
    EV.EV.vget(CT.capv_fill(maxk, c, gg, m),
               U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n))),
    EV.EV.vget(CT.capv_fill(maxk, c, gg, m), S.cap_at(k, n, c, gg)),
    U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k))),
    Equal.cong(U32, U32, z => EV.EV.vget(CT.capv_fill(maxk, c, gg, m), z),
      U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n)),
      S.cap_at(k, n, c, gg), eidx),
    CT.capv_fill_cell_at(d, maxk, c, gg, m, k, n, hdm, hlay, hd, hfit, hmk, hc,
      hklo, hkhi, hn))

# Fill spec of `H.cap_fill`: for every `2 <= k <= maxk` and `n <= c`, the cell
# at `U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n))` holds
# `U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k)))`.
def CT.cap_fill_cell(+d: Nat, +maxk: U32, +c: U32, +gg: U32, a: Array<U32>,
    +m: EV.EV.Tr, +k: U32, +n: U32,
    +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, maxk) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(H.cap_fill(maxk, c, gg, a)),
              U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n)))
   == U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k))) : U32}:
  Equal.trans(U32,
    EV.EV.vget(EV.EV.view(H.cap_fill(maxk, c, gg, a)),
               U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n))),
    EV.EV.vget(CT.capv_fill(maxk, c, gg, m),
               U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n))),
    U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k))),
    Equal.cong(EV.EV.Tr, U32,
      z => EV.EV.vget(z, U32.add(G.off_cap(c, gg),
                                 U32.add(U32.mul(k, U32.inc(c)), n))),
      EV.EV.view(H.cap_fill(maxk, c, gg, a)), CT.capv_fill(maxk, c, gg, m),
      CT.cap_fill_view(maxk, c, gg, a, m, evm)),
    CT.capv_fill_cell(d, maxk, c, gg, m, k, n, hdm, hlay, hd, hfit, hmk, hc,
      hklo, hkhi, hn))

# ---------------------------------------------------------------------------
# Reader index equality (Part 2) and combined read theorem (Part 3)
# ---------------------------------------------------------------------------

# Part 2: for `k < G.caprows()` (256), `n <= c < 65536` and `layout_ok(c, gg)`,
# `S.cap_at(k, n, c, gg)` is exactly the spec index
# `U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n))`.
def CT.cap_at_eq(+k: U32, +n: U32, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hk: {U32.is_lt(k, G.caprows()) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool}) ->
  {S.cap_at(k, n, c, gg)
   == U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n)) : U32}:
  CT.u32_eq_of_to_nat_eq(
    S.cap_at(k, n, c, gg),
    U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n)),
    Equal.trans(Nat,
      U32.to_nat(S.cap_at(k, n, c, gg)),
      Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
      U32.to_nat(U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n))),
      CT.cap_at_nat(k, n, c, gg, hlay, hk, hn, hc),
      Equal.sym(Nat,
        U32.to_nat(U32.add(G.off_cap(c, gg), U32.add(U32.mul(k, U32.inc(c)), n))),
        Nat.add(U32.to_nat(G.off_cap(c, gg)), CT.pos(k, n, c)),
        CT.spec_idx_nat(k, n, c, gg, hlay, hk, hn, hc))))

# Part 3: reading `S.cap_at(k, n, c, gg)` from the filled view gives
# `U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k)))`.
def CT.cap_fill_at(+d: Nat, +maxk: U32, +c: U32, +gg: U32, a: Array<U32>,
    +m: EV.EV.Tr, +k: U32, +n: U32,
    +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, maxk) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(H.cap_fill(maxk, c, gg, a)), S.cap_at(k, n, c, gg))
   == U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k))) : U32}:
  Equal.trans(U32,
    EV.EV.vget(EV.EV.view(H.cap_fill(maxk, c, gg, a)), S.cap_at(k, n, c, gg)),
    EV.EV.vget(CT.capv_fill(maxk, c, gg, m), S.cap_at(k, n, c, gg)),
    U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k))),
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, S.cap_at(k, n, c, gg)),
      EV.EV.view(H.cap_fill(maxk, c, gg, a)), CT.capv_fill(maxk, c, gg, m),
      CT.cap_fill_view(maxk, c, gg, a, m, evm)),
    CT.capv_fill_cell_at(d, maxk, c, gg, m, k, n, hdm, hlay, hd, hfit, hmk, hc,
      hklo, hkhi, hn))

# ---------------------------------------------------------------------------
# Exact U32 roundtrip of `B.capacity_bound` (Part 4)
# ---------------------------------------------------------------------------

def CT.nat_sub_le(+a: Nat, +b: Nat) ->
  {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      match b:
        case 0n:
          NatProof.Nat.is_le_refl(1n+ap)
        case 1n+bp:
          NatProof.Nat.is_le_trans(Nat.sub(ap, bp), ap, 1n+ap,
            CT.nat_sub_le(ap, bp),
            NatProof.Nat.is_le_of_lt(ap, 1n+ap,
              NatProof.Nat.is_lt_succ_self(ap)))

def CT.nat_add_sub_of_le(+a: Nat, +b: Nat,
    +hle: {Nat.is_le(b, a) == True{} : Bool}) ->
  {Nat.add(b, Nat.sub(a, b)) == a : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 1n+ap 0n:
      {==}
    case 0n 1n+bp:
      Empty.absurd({Nat.add(1n+bp, Nat.sub(0n, 1n+bp)) == 0n : Nat},
        Logic.Proof.false_ne_true(hle))
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(bp, Nat.sub(ap, bp)), ap,
        CT.nat_add_sub_of_le(ap, bp, hle))

def CT.nat_min_le_l(+a: Nat, +b: Nat) ->
  {Nat.is_le(B.nat_min(a, b), a) == True{} : Bool}:
  CT.nat_sub_le(a, Nat.sub(a, b))

# Every step of `B.all_fill_go` pays at most `depth + fuel` per remaining item.
def CT.all_fill_go_le(+fuel: Nat, +rem: Nat, +depth: Nat, +cap: Nat,
    +cost: Nat, +k: Nat, le: Bool,
    +ele: {le == Nat.is_le(rem, cap) : Bool}) ->
  {Nat.is_le(B.all_fill_go(fuel, rem, depth, cap, cost, k, le),
             Nat.add(cost, Nat.mul(rem, Nat.add(depth, fuel)))) == True{} : Bool}:
  match fuel:
    case 0n:
      FT.FT.nat_le_add_l(cost, Nat.mul(rem, Nat.add(depth, 0n)))
    case 1n+f:
      match le:
        case True{}:
          NatProof.Nat.is_le_add_l(
            Nat.mul(rem, depth),
            Nat.mul(rem, Nat.add(depth, 1n+f)),
            cost,
            CB.CB.is_le_mul_r(depth, Nat.add(depth, 1n+f), rem,
              FT.FT.nat_le_add_l(depth, 1n+f)))
        case False{}:
          +rem2 : Nat = Nat.sub(rem, cap)
          +cap2 : Nat = Nat.mul(cap, Nat.sub(k, 1n))
          +D : Nat = Nat.add(depth, 1n+f)
          +D2 : Nat = Nat.add(Nat.add(depth, 1n), f)
          +hcap : {Nat.is_le(cap, rem) == True{} : Bool} =
            NatProof.NatPrf.is_le_swap_of_false(rem, cap,
              Equal.sym(Bool, False{}, Nat.is_le(rem, cap), ele))
          +esum : {Nat.add(cap, rem2) == rem : Nat} =
            CT.nat_add_sub_of_le(rem, cap, hcap)
          +eD : {D2 == D : Nat} = NatProof.NatPrf.add_assoc(depth, 1n, f)
          +ih : {Nat.is_le(
                   B.all_fill_go(f, rem2, Nat.add(depth, 1n), cap2,
                     Nat.add(cost, Nat.mul(cap, depth)), k,
                     Nat.is_le(rem2, cap2)),
                   Nat.add(Nat.add(cost, Nat.mul(cap, depth)),
                     Nat.mul(rem2, D2))) == True{} : Bool} =
            CT.all_fill_go_le(f, rem2, Nat.add(depth, 1n), cap2,
              Nat.add(cost, Nat.mul(cap, depth)), k, Nat.is_le(rem2, cap2), {==})
          +h1 : {Nat.is_le(
                   B.all_fill_go(f, rem2, Nat.add(depth, 1n), cap2,
                     Nat.add(cost, Nat.mul(cap, depth)), k,
                     Nat.is_le(rem2, cap2)),
                   Nat.add(Nat.add(cost, Nat.mul(cap, depth)),
                     Nat.mul(rem2, D))) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(
              B.all_fill_go(f, rem2, Nat.add(depth, 1n), cap2,
                Nat.add(cost, Nat.mul(cap, depth)), k, Nat.is_le(rem2, cap2)),
              Nat.add(Nat.add(cost, Nat.mul(cap, depth)), Nat.mul(rem2, D2)),
              Nat.add(Nat.add(cost, Nat.mul(cap, depth)), Nat.mul(rem2, D)),
              Equal.cong(Nat, Nat,
                z => Nat.add(Nat.add(cost, Nat.mul(cap, depth)),
                       Nat.mul(rem2, z)),
                D2, D, eD),
              ih)
          +h2 : {Nat.is_le(
                   Nat.add(Nat.add(cost, Nat.mul(cap, depth)), Nat.mul(rem2, D)),
                   Nat.add(Nat.add(cost, Nat.mul(cap, D)), Nat.mul(rem2, D)))
                 == True{} : Bool} =
            NatProof.Nat.is_le_add_r(
              Nat.add(cost, Nat.mul(cap, depth)),
              Nat.add(cost, Nat.mul(cap, D)),
              Nat.mul(rem2, D),
              NatProof.Nat.is_le_add_l(
                Nat.mul(cap, depth), Nat.mul(cap, D), cost,
                CB.CB.is_le_mul_r(depth, D, cap, FT.FT.nat_le_add_l(depth, 1n+f))))
          +e3 : {Nat.add(Nat.add(cost, Nat.mul(cap, D)), Nat.mul(rem2, D))
                 == Nat.add(cost, Nat.mul(rem, D)) : Nat} =
            Equal.trans(Nat,
              Nat.add(Nat.add(cost, Nat.mul(cap, D)), Nat.mul(rem2, D)),
              Nat.add(cost, Nat.add(Nat.mul(cap, D), Nat.mul(rem2, D))),
              Nat.add(cost, Nat.mul(rem, D)),
              NatProof.NatPrf.add_assoc(cost, Nat.mul(cap, D), Nat.mul(rem2, D)),
              Equal.cong(Nat, Nat, z => Nat.add(cost, z),
                Nat.add(Nat.mul(cap, D), Nat.mul(rem2, D)),
                Nat.mul(rem, D),
                Equal.trans(Nat,
                  Nat.add(Nat.mul(cap, D), Nat.mul(rem2, D)),
                  Nat.mul(Nat.add(cap, rem2), D),
                  Nat.mul(rem, D),
                  Equal.sym(Nat, Nat.mul(Nat.add(cap, rem2), D),
                    Nat.add(Nat.mul(cap, D), Nat.mul(rem2, D)),
                    CB.CB.mul_add_l(cap, rem2, D)),
                  Equal.cong(Nat, Nat, z => Nat.mul(z, D),
                    Nat.add(cap, rem2), rem, esum))))
          NatProof.Nat.is_le_eq_r(
            B.all_fill_go(f, rem2, Nat.add(depth, 1n), cap2,
              Nat.add(cost, Nat.mul(cap, depth)), k, Nat.is_le(rem2, cap2)),
            Nat.add(Nat.add(cost, Nat.mul(cap, D)), Nat.mul(rem2, D)),
            Nat.add(cost, Nat.mul(rem, D)),
            e3,
            NatProof.Nat.is_le_trans(
              B.all_fill_go(f, rem2, Nat.add(depth, 1n), cap2,
                Nat.add(cost, Nat.mul(cap, depth)), k, Nat.is_le(rem2, cap2)),
              Nat.add(Nat.add(cost, Nat.mul(cap, depth)), Nat.mul(rem2, D)),
              Nat.add(Nat.add(cost, Nat.mul(cap, D)), Nat.mul(rem2, D)),
              h1, h2))

def CT.all_candidates_fill_le(+m: Nat, +roots: Nat, +k: Nat) ->
  {Nat.is_le(B.all_candidates_fill(m, roots, k), Nat.mul(33n, m)) == True{} : Bool}:
  NatProof.Nat.is_le_eq_r(B.all_candidates_fill(m, roots, k),
    Nat.mul(m, 33n), Nat.mul(33n, m), CB.CB.mul_comm(m, 33n),
    CT.all_fill_go_le(32n, m, 1n, roots, 0n, k, Nat.is_le(m, roots), {==}))

# Each step of `B.forest_g_go` adds at most `m`.
def CT.forest_g_go_le(+fuel: Nat, +m: Nat, +roots: Nat, +k: Nat, +a1: Nat,
    +pow: Nat, +cost: Nat, done: Bool) ->
  {Nat.is_le(B.forest_g_go(fuel, m, roots, k, a1, pow, cost, done),
             Nat.add(cost, Nat.mul(fuel, m))) == True{} : Bool}:
  match fuel:
    case 0n:
      FT.FT.nat_le_add_l(cost, 0n)
    case 1n+f:
      match done:
        case True{}:
          FT.FT.nat_le_add_l(cost, Nat.mul(1n+f, m))
        case False{}:
          +cap : Nat = Nat.mul(roots, Nat.mul(pow, k))
          +used : Nat = Nat.mul(Nat.sub(pow, 1n), a1)
          +reach : Nat = Nat.sub(cap, used)
          +pow2 : Nat = Nat.mul(pow, k)
          +cap2 : Nat = Nat.mul(roots, Nat.mul(pow2, k))
          +used2 : Nat = Nat.mul(Nat.sub(pow2, 1n), a1)
          +ih : {Nat.is_le(
                   B.forest_g_go(f, m, roots, k, a1, pow2,
                     Nat.add(cost, Nat.sub(m, reach)),
                     Nat.is_le(m, Nat.sub(cap2, used2))),
                   Nat.add(Nat.add(cost, Nat.sub(m, reach)), Nat.mul(f, m)))
                 == True{} : Bool} =
            CT.forest_g_go_le(f, m, roots, k, a1, pow2,
              Nat.add(cost, Nat.sub(m, reach)),
              Nat.is_le(m, Nat.sub(cap2, used2)))
          +hstep : {Nat.is_le(
                      Nat.add(Nat.add(cost, Nat.sub(m, reach)), Nat.mul(f, m)),
                      Nat.add(Nat.add(cost, m), Nat.mul(f, m))) == True{} : Bool} =
            NatProof.Nat.is_le_add_r(
              Nat.add(cost, Nat.sub(m, reach)),
              Nat.add(cost, m),
              Nat.mul(f, m),
              NatProof.Nat.is_le_add_l(Nat.sub(m, reach), m, cost,
                CT.nat_sub_le(m, reach)))
          NatProof.Nat.is_le_eq_r(
            B.forest_g_go(f, m, roots, k, a1, pow2,
              Nat.add(cost, Nat.sub(m, reach)),
              Nat.is_le(m, Nat.sub(cap2, used2))),
            Nat.add(Nat.add(cost, m), Nat.mul(f, m)),
            Nat.add(cost, Nat.add(m, Nat.mul(f, m))),
            NatProof.NatPrf.add_assoc(cost, m, Nat.mul(f, m)),
            NatProof.Nat.is_le_trans(
              B.forest_g_go(f, m, roots, k, a1, pow2,
                Nat.add(cost, Nat.sub(m, reach)),
                Nat.is_le(m, Nat.sub(cap2, used2))),
              Nat.add(Nat.add(cost, Nat.sub(m, reach)), Nat.mul(f, m)),
              Nat.add(Nat.add(cost, m), Nat.mul(f, m)),
              ih, hstep))

def CT.forest_g_zero_le(+m: Nat, +roots: Nat, +k: Nat) ->
  {Nat.is_le(B.forest_g(m, roots, k, 0n), Nat.mul(33n, m)) == True{} : Bool}:
  +h1 : {Nat.is_le(B.forest_g(m, roots, k, 0n),
                   Nat.add(Nat.add(m, Nat.sub(m, 0n)), Nat.mul(24n, m)))
         == True{} : Bool} =
    CT.forest_g_go_le(24n, m, roots, k, 0n, 1n, Nat.add(m, Nat.sub(m, 0n)),
      Nat.is_le(m, Nat.mul(roots, k)))
  +e1 : {Nat.add(Nat.add(m, Nat.sub(m, 0n)), Nat.mul(24n, m))
         == Nat.mul(26n, m) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(m, Nat.sub(m, 0n)), Nat.mul(24n, m)),
      Nat.add(Nat.add(m, m), Nat.mul(24n, m)),
      Nat.mul(26n, m),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(m, z), Nat.mul(24n, m)),
        Nat.sub(m, 0n), m, FT.FT.nat_sub_zero(m)),
      NatProof.NatPrf.add_assoc(m, m, Nat.mul(24n, m)))
  NatProof.Nat.is_le_trans(B.forest_g(m, roots, k, 0n), Nat.mul(26n, m),
    Nat.mul(33n, m),
    NatProof.Nat.is_le_eq_r(B.forest_g(m, roots, k, 0n),
      Nat.add(Nat.add(m, Nat.sub(m, 0n)), Nat.mul(24n, m)),
      Nat.mul(26n, m), e1, h1),
    CB.CB.is_le_mul_l(26n, 33n, m, {==}))

# `B.forest_kinks` only lowers its `best` accumulator.
def CT.forest_kinks_le(+fuel: Nat, +m: Nat, +roots: Nat, +k: Nat, +hi: Nat,
    +pow: Nat, +best: Nat, done: Bool, cap_lt: Bool, kink_le_hi: Bool,
    +kink: Nat) ->
  {Nat.is_le(B.forest_kinks(fuel, m, roots, k, hi, pow, best, done, cap_lt,
                            kink_le_hi, kink),
             best) == True{} : Bool}:
  match fuel:
    case 0n:
      NatProof.Nat.is_le_refl(best)
    case 1n+f:
      match done:
        case True{}:
          NatProof.Nat.is_le_refl(best)
        case False{}:
          match cap_lt:
            case True{}:
              +pow2 : Nat = Nat.mul(pow, k)
              +coeff2 : Nat = Nat.sub(pow2, 1n)
              +cap2 : Nat = Nat.mul(roots, Nat.mul(pow2, k))
              +kink2 : Nat = Nat.div(Nat.sub(cap2, m), coeff2)
              CT.forest_kinks_le(f, m, roots, k, hi, pow2, best,
                Nat.is_le(m, Nat.sub(cap2, Nat.mul(coeff2, hi))),
                Nat.is_lt(cap2, m), Nat.is_le(Nat.add(kink2, 1n), hi), kink2)
            case False{}:
              match kink_le_hi:
                case True{}:
                  +pow2 : Nat = Nat.mul(pow, k)
                  +coeff2 : Nat = Nat.sub(pow2, 1n)
                  +cap2 : Nat = Nat.mul(roots, Nat.mul(pow2, k))
                  +kink2 : Nat = Nat.div(Nat.sub(cap2, m), coeff2)
                  +b1 : Nat = B.nat_min(best, B.forest_g(m, roots, k, kink))
                  +b2 : Nat = B.nat_min(b1, B.forest_g(m, roots, k, Nat.add(kink, 1n)))
                  +hb2 : {Nat.is_le(b2, best) == True{} : Bool} =
                    NatProof.Nat.is_le_trans(b2, b1, best,
                      CT.nat_min_le_l(b1, B.forest_g(m, roots, k, Nat.add(kink, 1n))),
                      CT.nat_min_le_l(best, B.forest_g(m, roots, k, kink)))
                  NatProof.Nat.is_le_trans(
                    B.forest_kinks(f, m, roots, k, hi, pow2, b2,
                      Nat.is_le(m, Nat.sub(cap2, Nat.mul(coeff2, hi))),
                      Nat.is_lt(cap2, m), Nat.is_le(Nat.add(kink2, 1n), hi), kink2),
                    b2, best,
                    CT.forest_kinks_le(f, m, roots, k, hi, pow2, b2,
                      Nat.is_le(m, Nat.sub(cap2, Nat.mul(coeff2, hi))),
                      Nat.is_lt(cap2, m), Nat.is_le(Nat.add(kink2, 1n), hi), kink2),
                    hb2)
                case False{}:
                  +pow2 : Nat = Nat.mul(pow, k)
                  +coeff2 : Nat = Nat.sub(pow2, 1n)
                  +cap2 : Nat = Nat.mul(roots, Nat.mul(pow2, k))
                  +kink2 : Nat = Nat.div(Nat.sub(cap2, m), coeff2)
                  +b1 : Nat = B.nat_min(best, B.forest_g(m, roots, k, kink))
                  NatProof.Nat.is_le_trans(
                    B.forest_kinks(f, m, roots, k, hi, pow2, b1,
                      Nat.is_le(m, Nat.sub(cap2, Nat.mul(coeff2, hi))),
                      Nat.is_lt(cap2, m), Nat.is_le(Nat.add(kink2, 1n), hi), kink2),
                    b1, best,
                    CT.forest_kinks_le(f, m, roots, k, hi, pow2, b1,
                      Nat.is_le(m, Nat.sub(cap2, Nat.mul(coeff2, hi))),
                      Nat.is_lt(cap2, m), Nat.is_le(Nat.add(kink2, 1n), hi), kink2),
                    CT.nat_min_le_l(best, B.forest_g(m, roots, k, kink)))

def CT.forest_bound_b_le(+m: Nat, +roots: Nat, +k: Nat,
    mle_roots: Bool, mle_thresh: Bool) ->
  {Nat.is_le(B.forest_bound_b(m, roots, k, mle_roots, mle_thresh),
             Nat.mul(33n, m)) == True{} : Bool}:
  match mle_roots:
    case True{}:
      NatProof.Nat.is_le_eq_l(Nat.mul(33n, m), Nat.mul(1n, m), m,
        CB.CB.mul_one_l(m), CB.CB.is_le_mul_l(1n, 33n, m, {==}))
    case False{}:
      match mle_thresh:
        case True{}:
          CT.all_candidates_fill_le(m, roots, k)
        case False{}:
          +hi : Nat = B.nat_min(roots, m)
          +b0 : Nat = B.forest_g(m, roots, k, 0n)
          +bh : Nat = B.forest_g(m, roots, k, hi)
          +best : Nat = B.nat_min(b0, bh)
          +cap : Nat = Nat.mul(roots, Nat.mul(k, k))
          +coeff : Nat = Nat.sub(k, 1n)
          +kink : Nat = Nat.div(Nat.sub(cap, m), coeff)
          +hk : {Nat.is_le(
                   B.forest_kinks(24n, m, roots, k, hi, k, best,
                     Nat.is_le(m, Nat.sub(cap, Nat.mul(coeff, hi))),
                     Nat.is_lt(cap, m), Nat.is_le(Nat.add(kink, 1n), hi), kink),
                   best) == True{} : Bool} =
            CT.forest_kinks_le(24n, m, roots, k, hi, k, best,
              Nat.is_le(m, Nat.sub(cap, Nat.mul(coeff, hi))),
              Nat.is_lt(cap, m), Nat.is_le(Nat.add(kink, 1n), hi), kink)
          NatProof.Nat.is_le_trans(
            B.forest_kinks(24n, m, roots, k, hi, k, best,
              Nat.is_le(m, Nat.sub(cap, Nat.mul(coeff, hi))),
              Nat.is_lt(cap, m), Nat.is_le(Nat.add(kink, 1n), hi), kink),
            best, Nat.mul(33n, m), hk,
            NatProof.Nat.is_le_trans(best, b0, Nat.mul(33n, m),
              CT.nat_min_le_l(b0, bh), CT.forest_g_zero_le(m, roots, k)))

# Unconditional linear upper bound: `B.capacity_bound(n, k) <= 33 * n`.
def CT.capacity_bound_le(+n: Nat, +k: Nat) ->
  {Nat.is_le(B.capacity_bound(n, k), Nat.mul(33n, n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n+np:
      match k:
        case 0n:
          NatProof.Nat.is_le_zero_l(Nat.mul(33n, 3n+np))
        case 1n:
          NatProof.Nat.is_le_zero_l(Nat.mul(33n, 3n+np))
        case 2n+kp:
          +thresh : Nat = Nat.add(
            Nat.mul(1n, Nat.add(Nat.sub(Nat.mul(2n+kp, 2n+kp), 2n+kp), 1n)), 1n)
          CT.forest_bound_b_le(3n+np, 1n, 2n+kp, Nat.is_le(3n+np, 1n),
            Nat.is_le(3n+np, thresh))

def CT.pow2_add(+a: Nat, +b: Nat) ->
  {FT.FT.pow2(Nat.add(a, b)) == Nat.mul(FT.FT.pow2(a), FT.FT.pow2(b)) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.mul(1n, FT.FT.pow2(b)), FT.FT.pow2(b),
        CB.CB.mul_one_l(FT.FT.pow2(b)))
    case 1n+ap:
      +ih : {FT.FT.pow2(Nat.add(ap, b))
             == Nat.mul(FT.FT.pow2(ap), FT.FT.pow2(b)) : Nat} =
        CT.pow2_add(ap, b)
      Equal.trans(Nat,
        Nat.add(FT.FT.pow2(Nat.add(ap, b)), FT.FT.pow2(Nat.add(ap, b))),
        Nat.add(Nat.mul(FT.FT.pow2(ap), FT.FT.pow2(b)),
                Nat.mul(FT.FT.pow2(ap), FT.FT.pow2(b))),
        Nat.mul(Nat.add(FT.FT.pow2(ap), FT.FT.pow2(ap)), FT.FT.pow2(b)),
        Equal.cong(Nat, Nat, z => Nat.add(z, z),
          FT.FT.pow2(Nat.add(ap, b)),
          Nat.mul(FT.FT.pow2(ap), FT.FT.pow2(b)), ih),
        Equal.sym(Nat,
          Nat.mul(Nat.add(FT.FT.pow2(ap), FT.FT.pow2(ap)), FT.FT.pow2(b)),
          Nat.add(Nat.mul(FT.FT.pow2(ap), FT.FT.pow2(b)),
                  Nat.mul(FT.FT.pow2(ap), FT.FT.pow2(b))),
          CB.CB.mul_add_l(FT.FT.pow2(ap), FT.FT.pow2(ap), FT.FT.pow2(b))))

def CT.nat_lt_mul_l(+p: Nat, +x: Nat, +y: Nat,
    +hp: {Nat.is_le(1n, p) == True{} : Bool},
    +hxy: {Nat.is_lt(x, y) == True{} : Bool}) ->
  {Nat.is_lt(Nat.mul(p, x), Nat.mul(p, y)) == True{} : Bool}:
  match p:
    case 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(hp))
    case 1n+pp:
      NatProof.Nat.is_lt_le_trans(
        Nat.add(x, Nat.mul(pp, x)),
        Nat.add(y, Nat.mul(pp, x)),
        Nat.add(y, Nat.mul(pp, y)),
        FT.FT.nat_lt_add_r(x, y, Nat.mul(pp, x), hxy),
        NatProof.Nat.is_le_add_l(Nat.mul(pp, x), Nat.mul(pp, y), y,
          CB.CB.is_le_mul_r(x, y, pp, NatProof.Nat.is_le_of_lt(x, y, hxy))))

def CT.from_nat_exact_mul(+a: Nat, +b: Nat, +m: Nat, +n: U32, +v: Nat,
    +hab: {Nat.is_lt(Nat.add(a, b), 32n) == True{} : Bool},
    +hm: {Nat.is_le(m, FT.FT.pow2(a)) == True{} : Bool},
    +hzn: {Arr.Arr.u32_zero_from(b, n) == True{} : Bool},
    +hv: {Nat.is_le(v, Nat.mul(m, U32.to_nat(n))) == True{} : Bool}) ->
  {U32.to_nat(U32.from_nat(v)) == v : Nat}:
  +hx : {Nat.is_lt(U32.to_nat(n), FT.FT.pow2(b)) == True{} : Bool} =
    FT.FT.u32_to_nat_zero_from(b, n, hzn)
  +h1 : {Nat.is_lt(Nat.mul(m, U32.to_nat(n)),
                   Nat.mul(FT.FT.pow2(a), FT.FT.pow2(b))) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(
      Nat.mul(m, U32.to_nat(n)),
      Nat.mul(FT.FT.pow2(a), U32.to_nat(n)),
      Nat.mul(FT.FT.pow2(a), FT.FT.pow2(b)),
      CB.CB.is_le_mul_l(m, FT.FT.pow2(a), U32.to_nat(n), hm),
      CT.nat_lt_mul_l(FT.FT.pow2(a), U32.to_nat(n), FT.FT.pow2(b),
        FT.FT.pow2_pos(a), hx))
  +h2 : {Nat.is_lt(Nat.mul(m, U32.to_nat(n)), FT.FT.pow2(Nat.add(a, b)))
         == True{} : Bool} =
    CB.CB.lt_eq_r(Nat.mul(m, U32.to_nat(n)),
      Nat.mul(FT.FT.pow2(a), FT.FT.pow2(b)), FT.FT.pow2(Nat.add(a, b)),
      Equal.sym(Nat, FT.FT.pow2(Nat.add(a, b)),
        Nat.mul(FT.FT.pow2(a), FT.FT.pow2(b)), CT.pow2_add(a, b)),
      h1)
  FT.FT.u32_to_nat_from_nat(Nat.add(a, b), v, hab,
    NatProof.Nat.is_le_lt_trans(v, Nat.mul(m, U32.to_nat(n)),
      FT.FT.pow2(Nat.add(a, b)), hv, h2))

def CT.capacity_bound_to_nat_zf(+n: U32, +k: U32,
    +hzn: {Arr.Arr.u32_zero_from(16n, n) == True{} : Bool}) ->
  {U32.to_nat(U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k))))
   == B.capacity_bound(U32.to_nat(n), U32.to_nat(k)) : Nat}:
  CT.from_nat_exact_mul(6n, 16n, 33n, n,
    B.capacity_bound(U32.to_nat(n), U32.to_nat(k)),
    {==}, {==}, hzn, CT.capacity_bound_le(U32.to_nat(n), U32.to_nat(k)))

# Part 4a: for `n < 65536`, `U32.from_nat(B.capacity_bound(to_nat n, to_nat k))`
# does not wrap.
def CT.capacity_bound_to_nat(+n: U32, +k: U32,
    +hn: {U32.is_lt(n, 65536) == True{} : Bool}) ->
  {U32.to_nat(U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k))))
   == B.capacity_bound(U32.to_nat(n), U32.to_nat(k)) : Nat}:
  CT.capacity_bound_to_nat_zf(n, k,
    CT.u32_zero_from_of_lt_pow2(16n, n, {==}, hn))

# Part 4b: reading `S.cap_at(k, n, c, gg)` from the filled view and converting
# with `U32.to_nat` gives `B.capacity_bound(U32.to_nat(n), U32.to_nat(k))`.
def CT.cap_fill_at_nat(+d: Nat, +maxk: U32, +c: U32, +gg: U32, a: Array<U32>,
    +m: EV.EV.Tr, +k: U32, +n: U32,
    +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, maxk) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool}) ->
  {U32.to_nat(EV.EV.vget(EV.EV.view(H.cap_fill(maxk, c, gg, a)),
                         S.cap_at(k, n, c, gg)))
   == B.capacity_bound(U32.to_nat(n), U32.to_nat(k)) : Nat}:
  +hzc : {Arr.Arr.u32_zero_from(16n, c) == True{} : Bool} =
    CT.u32_zero_from_of_lt_pow2(16n, c, {==}, hc)
  +hzn : {Arr.Arr.u32_zero_from(16n, n) == True{} : Bool} =
    CT.u32_zf_of_le(16n, n, c, hn, hzc)
  Equal.trans(Nat,
    U32.to_nat(EV.EV.vget(EV.EV.view(H.cap_fill(maxk, c, gg, a)),
                          S.cap_at(k, n, c, gg))),
    U32.to_nat(U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k)))),
    B.capacity_bound(U32.to_nat(n), U32.to_nat(k)),
    Equal.cong(U32, Nat, z => U32.to_nat(z),
      EV.EV.vget(EV.EV.view(H.cap_fill(maxk, c, gg, a)), S.cap_at(k, n, c, gg)),
      U32.from_nat(B.capacity_bound(U32.to_nat(n), U32.to_nat(k))),
      CT.cap_fill_at(d, maxk, c, gg, a, m, k, n, evm, hdm, hlay, hd, hfit, hmk,
        hc, hklo, hkhi, hn)),
    CT.capacity_bound_to_nat_zf(n, k, hzn))
