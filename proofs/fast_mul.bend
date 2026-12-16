# U32 multiplication without overflow is Nat multiplication.
#
# `U32.mul(a, b)` is `Word.mul(32n, x, y)`, that is,
# `Word.mul.go(32n, 32n, x, y, Word.zero(32n))`. The loop walks the bits of the
# first operand, least significant first, shifting the second operand left at
# each step and adding it to the accumulator when the bit is set. So at every
# step the accumulator plus the remaining part of the first operand times the
# current second operand is the whole product.
#
# `FM.go_inv` states that invariant. Bounds are carried as bit positions:
# `zero_from k w` says every bit of `w` from position `k` up is zero, i.e.
# `w < 2^k`, so the checker never reduces a large power of two. With `j` the
# bound position of the remaining first operand, `l` the bound position of both
# the second operand and the accumulator, and `j + l <= 31`, the accumulator
# and the shifted operand stay below `2^31`, where 32-bit addition is exact.
#
# The main result is `FM.u32_mul_nat`: multiplying two values below `2^31`
# whose bit bounds sum to at most 31 gives Nat multiplication.
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_arith.bend as FA
import ./fast_tbl.bend as FT
import ./fast_u32.bend as FU
import ./classbound_nat.bend as CB

# ---------------------------------------------------------------------------
# Nat helpers
# ---------------------------------------------------------------------------

# A doubled value is zero only if the value is.
def FM.double_zero(+x: Nat, +h: {Nat.double(x) == 0n : Nat}) ->
  {x == 0n : Nat}:
  +h1 : {Nat.add(x, x) == 0n : Nat} =
    Equal.trans(Nat, Nat.add(x, x), Nat.double(x), 0n,
      Equal.sym(Nat, Nat.double(x), Nat.add(x, x), FT.FT.double_eq_add(x)), h)
  +h2 : {Nat.is_le(x, 0n) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(x, Nat.add(x, x), 0n, h1, FT.FT.nat_le_add_l(x, x))
  NatProof.Nat.eq_zero_of_le_zero(x, h2)

# `a + (1 + b)` read from the other side.
def FM.add_swap_succ(a: Nat, +b: Nat) ->
  {Nat.add(a, 1n+b) == Nat.add(1n+a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(ap, 1n+b), Nat.add(1n+ap, b),
        FM.add_swap_succ(ap, b))

# Distributivity over a doubled right factor.
def FM.mul_double_l(+a: Nat, +b: Nat) ->
  {Nat.mul(a, Nat.double(b)) == Nat.add(Nat.mul(a, b), Nat.mul(a, b)) : Nat}:
  Equal.trans(Nat,
    Nat.mul(a, Nat.double(b)),
    Nat.mul(a, Nat.add(b, b)),
    Nat.add(Nat.mul(a, b), Nat.mul(a, b)),
    Equal.cong(Nat, Nat, x => Nat.mul(a, x), Nat.double(b), Nat.add(b, b),
      FT.FT.double_eq_add(b)),
    CB.CB.mul_add(a, b, b))

# Distributivity over a doubled left factor.
def FM.mul_double_r(+a: Nat, +b: Nat) ->
  {Nat.mul(Nat.double(a), b) == Nat.add(Nat.mul(a, b), Nat.mul(a, b)) : Nat}:
  Equal.trans(Nat,
    Nat.mul(Nat.double(a), b),
    Nat.mul(Nat.add(a, a), b),
    Nat.add(Nat.mul(a, b), Nat.mul(a, b)),
    Equal.cong(Nat, Nat, x => Nat.mul(x, b), Nat.double(a), Nat.add(a, a),
      FT.FT.double_eq_add(a)),
    FT.FT.mul_add_r(a, a, b))

# ---------------------------------------------------------------------------
# `Word.to_nat` and bit bounds
# ---------------------------------------------------------------------------

# A word with all bits zero has value zero.
def FM.to_nat_zero(+m: Nat, +w: Word(m),
    +hz: {Arr.Arr.word_zero_from(0n, m, w) == True{} : Bool}) ->
  {Word.to_nat(m, w) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+mp:
      match w:
        case WCon{+b, +t}:
          match b:
            case False{}:
              Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(mp, t), 0n,
                FM.to_nat_zero(mp, t,
                  Logic.Proof.and_true_r(Bool.not(False{}),
                    Arr.Arr.word_zero_from(0n, mp, t), hz)))
            case True{}:
              Empty.absurd(
                {Word.to_nat(1n+mp, WCon{True{}, t}) == 0n : Nat},
                Logic.Proof.false_ne_true(hz))

# The all-zero word satisfies every bit bound.
def FM.zero_from_zero(+l: Nat, +m: Nat) ->
  {Arr.Arr.word_zero_from(l, m, Word.zero(m)) == True{} : Bool}:
  match l:
    case 0n:
      Arr.Arr.word_zero_from_zero(m)
    case 1n+lp:
      match m:
        case 0n:
          {==}
        case 1n+mp:
          FM.zero_from_zero(lp, mp)

# A bit bound stays true when its position moves up by one.
def FM.zero_from_weaken(+l: Nat, +m: Nat, +w: Word(m),
    +hz: {Arr.Arr.word_zero_from(l, m, w) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(1n+l, m, w) == True{} : Bool}:
  match l:
    case 0n:
      match m:
        case 0n:
          {==}
        case 1n+mp:
          match w:
            case WCon{+b, +t}:
              Logic.Proof.and_true_r(Bool.not(b),
                Arr.Arr.word_zero_from(0n, mp, t), hz)
    case 1n+lp:
      match m:
        case 0n:
          {==}
        case 1n+mp:
          match w:
            case WCon{+b, +t}:
              FM.zero_from_weaken(lp, mp, t, hz)

# With every bit zero, every bit inside the word is false.
def FM.bit_false_all0(+j: Nat, +m: Nat, +w: Word(m),
    +hz: {Arr.Arr.word_zero_from(0n, m, w) == True{} : Bool},
    +hj: {Nat.is_lt(j, m) == True{} : Bool}) ->
  {Arr.Arr.word_bit(j, m, w) == False{} : Bool}:
  match j:
    case 0n:
      match m:
        case 0n:
          {==}
        case 1n+mp:
          match w:
            case WCon{+b, +t}:
              Arr.Arr.bool_not_true(b,
                Logic.Proof.and_true_l(Bool.not(b),
                  Arr.Arr.word_zero_from(0n, mp, t), hz))
    case 1n+jp:
      match m:
        case 0n:
          {==}
        case 1n+mp:
          match w:
            case WCon{+b, +t}:
              FM.bit_false_all0(jp, mp, t,
                Logic.Proof.and_true_r(Bool.not(b),
                  Arr.Arr.word_zero_from(0n, mp, t), hz),
                hj)

# A bit above the bound position of a word is false.
def FM.bit_false_zero(+k: Nat, +j: Nat, +m: Nat, +w: Word(m),
    +hz: {Arr.Arr.word_zero_from(k, m, w) == True{} : Bool},
    +hle: {Nat.is_le(k, j) == True{} : Bool},
    +hj: {Nat.is_lt(j, m) == True{} : Bool}) ->
  {Arr.Arr.word_bit(j, m, w) == False{} : Bool}:
  match k:
    case 0n:
      FM.bit_false_all0(j, m, w, hz, hj)
    case 1n+kp:
      match j:
        case 0n:
          Empty.absurd({Arr.Arr.word_bit(0n, m, w) == False{} : Bool},
            Logic.Proof.false_ne_true(hle))
        case 1n+jp:
          match m:
            case 0n:
              {==}
            case 1n+mp:
              match w:
                case WCon{+b, +t}:
                  FM.bit_false_zero(kp, jp, mp, t, hz, hle, hj)

# A 32-bit word below `2^31` has a false top bit.
def FM.msb_false(+l: Nat, +w: Word(32n),
    +hz: {Arr.Arr.word_zero_from(l, 32n, w) == True{} : Bool},
    +hl: {Nat.is_le(l, 31n) == True{} : Bool}) ->
  {FA.FA.msb(32n, False{}, w) == False{} : Bool}:
  Equal.trans(Bool,
    FA.FA.msb(32n, False{}, w),
    Arr.Arr.word_bit(31n, 32n, w),
    False{},
    Equal.sym(Bool, Arr.Arr.word_bit(31n, 32n, w), FA.FA.msb(32n, False{}, w),
      FA.FA.bit_msb(31n, False{}, w)),
    FM.bit_false_zero(l, 31n, 32n, w, hz, hl, {==}))

# ---------------------------------------------------------------------------
# Shifting a word left doubles its value while the top bit is clear
# ---------------------------------------------------------------------------

# A shifted word puts a given bit below the old bits, doubling the value. The
# hypothesis keeps a bit in the last position free: `msb(p, c, w)` is `c` when
# `w` is empty, so passing the bit being inserted makes the empty case work.
def FM.put_val(+p: Nat, +c: Bool, +w: Word(p),
    +h: {FA.FA.msb(p, c, w) == False{} : Bool}) ->
  {Word.to_nat(p, Word.shl.put(p, c, w))
   == Nat.add(FU.FU.b2n(c), Nat.double(Word.to_nat(p, w))) : Nat}:
  match p:
    case 0n:
      match c:
        case False{}:
          {==}
        case True{}:
          Empty.absurd(
            {Word.to_nat(0n, Word.shl.put(0n, True{}, w))
             == Nat.add(FU.FU.b2n(True{}), Nat.double(Word.to_nat(0n, w))) : Nat},
            Logic.Proof.true_ne_false(h))
    case 1n+mp:
      match c:
        case False{}:
          match w:
            case WCon{+b, +t}:
              match b:
                case False{}:
                  +ih : {Word.to_nat(mp, Word.shl.put(mp, False{}, t))
                         == Nat.add(FU.FU.b2n(False{}),
                              Nat.double(Word.to_nat(mp, t))) : Nat} =
                    FM.put_val(mp, False{}, t, h)
                  Equal.cong(Nat, Nat, x => Nat.double(x),
                    Word.to_nat(mp, Word.shl.put(mp, False{}, t)),
                    Nat.add(FU.FU.b2n(False{}), Nat.double(Word.to_nat(mp, t))),
                    ih)
                case True{}:
                  +ih : {Word.to_nat(mp, Word.shl.put(mp, True{}, t))
                         == Nat.add(FU.FU.b2n(True{}),
                              Nat.double(Word.to_nat(mp, t))) : Nat} =
                    FM.put_val(mp, True{}, t, h)
                  Equal.cong(Nat, Nat, x => Nat.double(x),
                    Word.to_nat(mp, Word.shl.put(mp, True{}, t)),
                    Nat.add(FU.FU.b2n(True{}), Nat.double(Word.to_nat(mp, t))),
                    ih)
        case True{}:
          match w:
            case WCon{+b, +t}:
              match b:
                case False{}:
                  +ih : {Word.to_nat(mp, Word.shl.put(mp, False{}, t))
                         == Nat.add(FU.FU.b2n(False{}),
                              Nat.double(Word.to_nat(mp, t))) : Nat} =
                    FM.put_val(mp, False{}, t, h)
                  Equal.cong(Nat, Nat, x => Nat.add(1n, Nat.double(x)),
                    Word.to_nat(mp, Word.shl.put(mp, False{}, t)),
                    Nat.add(FU.FU.b2n(False{}), Nat.double(Word.to_nat(mp, t))),
                    ih)
                case True{}:
                  +ih : {Word.to_nat(mp, Word.shl.put(mp, True{}, t))
                         == Nat.add(FU.FU.b2n(True{}),
                              Nat.double(Word.to_nat(mp, t))) : Nat} =
                    FM.put_val(mp, True{}, t, h)
                  Equal.cong(Nat, Nat, x => Nat.add(1n, Nat.double(x)),
                    Word.to_nat(mp, Word.shl.put(mp, True{}, t)),
                    Nat.add(FU.FU.b2n(True{}), Nat.double(Word.to_nat(mp, t))),
                    ih)

# Shifting a word left doubles its value.
def FM.shl_val(+m: Nat, +w: Word(m),
    +h: {FA.FA.msb(m, False{}, w) == False{} : Bool}) ->
  {Word.to_nat(m, Word.shl(m, w)) == Nat.double(Word.to_nat(m, w)) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+mp:
      match w:
        case WCon{+b, +t}:
          match b:
            case False{}:
              +ih : {Word.to_nat(mp, Word.shl.put(mp, False{}, t))
                     == Nat.add(FU.FU.b2n(False{}), Nat.double(Word.to_nat(mp, t)))
                     : Nat} =
                FM.put_val(mp, False{}, t, h)
              Equal.cong(Nat, Nat, x => Nat.double(x),
                Word.to_nat(mp, Word.shl.put(mp, False{}, t)),
                Nat.add(FU.FU.b2n(False{}), Nat.double(Word.to_nat(mp, t))), ih)
            case True{}:
              +ih : {Word.to_nat(mp, Word.shl.put(mp, True{}, t))
                     == Nat.add(FU.FU.b2n(True{}), Nat.double(Word.to_nat(mp, t)))
                     : Nat} =
                FM.put_val(mp, True{}, t, h)
              Equal.cong(Nat, Nat, x => Nat.double(x),
                Word.to_nat(mp, Word.shl.put(mp, True{}, t)),
                Nat.add(FU.FU.b2n(True{}), Nat.double(Word.to_nat(mp, t))), ih)

# Adding two words with the same bit bound is Nat addition.
def FM.word_add_nat(+l: Nat, +a: Word(32n), +b: Word(32n),
    +ha: {Arr.Arr.word_zero_from(l, 32n, a) == True{} : Bool},
    +hb: {Arr.Arr.word_zero_from(l, 32n, b) == True{} : Bool},
    +hl: {Nat.is_le(l, 31n) == True{} : Bool}) ->
  {Word.to_nat(32n, Word.add(32n, a, b))
   == Nat.add(Word.to_nat(32n, a), Word.to_nat(32n, b)) : Nat}:
  Equal.trans(Nat,
    Word.to_nat(32n, Word.add(32n, a, b)),
    Nat.add(Nat.add(Word.to_nat(32n, a), Word.to_nat(32n, b)), 0n),
    Nat.add(Word.to_nat(32n, a), Word.to_nat(32n, b)),
    FU.FU.adc_top(31n, a, b, False{},
      FM.msb_false(l, a, ha, hl), FM.msb_false(l, b, hb, hl)),
    NatProof.NatPrf.add_zero(Nat.add(Word.to_nat(32n, a), Word.to_nat(32n, b))))

# ---------------------------------------------------------------------------
# The multiplication loop
# ---------------------------------------------------------------------------

# Once every bit of the first operand is zero, the loop only shifts the second
# operand and returns the accumulator unchanged.
def FM.mul_go_zero(+n: Nat, +m: Nat, +a: Word(m), +b: Word(n), +acc: Word(n),
    +h: {Word.to_nat(m, a) == 0n : Nat}) ->
  {Word.mul.go(n, m, a, b, acc) == acc : Word(n)}:
  match m:
    case 0n:
      {==}
    case 1n+mp:
      match a:
        case WCon{+bit, +at}:
          match bit:
            case False{}:
              +ht : {Word.to_nat(mp, at) == 0n : Nat} =
                FM.double_zero(Word.to_nat(mp, at), h)
              FM.mul_go_zero(n, mp, at, Word.shl(n, b), acc, ht)
            case True{}:
              Empty.absurd(
                {Word.mul.go(n, 1n+mp, WCon{True{}, at}, b, acc) == acc
                 : Word(n)},
                NatProof.NatPrf.zero_ne_succ(Nat.double(Word.to_nat(mp, at)),
                  Equal.sym(Nat, 1n+Nat.double(Word.to_nat(mp, at)), 0n, h)))

# ---------------------------------------------------------------------------
# Moving bit bounds through the loop
# ---------------------------------------------------------------------------

# Two values below `2^l` add to a value below `2^(l+1)`.
def FM.add_lt_pow2(+l: Nat, +x: Nat, +y: Nat,
    +hx: {Nat.is_lt(x, FT.FT.pow2(l)) == True{} : Bool},
    +hy: {Nat.is_lt(y, FT.FT.pow2(l)) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(x, y), FT.FT.pow2(1n+l)) == True{} : Bool}:
  +hyle : {Nat.is_le(y, FT.FT.pow2(l)) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(y, FT.FT.pow2(l), hy)
  +h1 : {Nat.is_le(Nat.add(x, y), Nat.add(x, FT.FT.pow2(l))) == True{} : Bool} =
    FT.FT.nat_add_le_add(x, x, y, FT.FT.pow2(l),
      NatProof.Nat.is_le_refl(x), hyle)
  +h2 : {Nat.is_lt(Nat.add(x, FT.FT.pow2(l)), FT.FT.pow2(1n+l)) == True{}
         : Bool} =
    FT.FT.nat_lt_add_r(x, FT.FT.pow2(l), FT.FT.pow2(l), hx)
  NatProof.Nat.is_le_lt_trans(Nat.add(x, y), Nat.add(x, FT.FT.pow2(l)),
    FT.FT.pow2(1n+l), h1, h2)

# A doubled value below `2^l` is below `2^(l+1)`.
def FM.double_lt_pow2(+l: Nat, +x: Nat,
    +hx: {Nat.is_lt(x, FT.FT.pow2(l)) == True{} : Bool}) ->
  {Nat.is_lt(Nat.double(x), FT.FT.pow2(1n+l)) == True{} : Bool}:
  +hadd : {Nat.is_lt(Nat.add(x, x), FT.FT.pow2(1n+l)) == True{} : Bool} =
    FM.add_lt_pow2(l, x, x, hx, hx)
  Equal.trans(Bool,
    Nat.is_lt(Nat.double(x), FT.FT.pow2(1n+l)),
    Nat.is_lt(Nat.add(x, x), FT.FT.pow2(1n+l)),
    True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(1n+l)),
      Nat.double(x), Nat.add(x, x), FT.FT.double_eq_add(x)),
    hadd)

# Shifting a word below `2^l` left moves its bound up by one.
def FM.shl_zero_from(+l: Nat, +w: Word(32n),
    +hz: {Arr.Arr.word_zero_from(l, 32n, w) == True{} : Bool},
    +hl: {Nat.is_le(l, 31n) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(1n+l, 32n, Word.shl(32n, w)) == True{} : Bool}:
  +hlt : {Nat.is_lt(Word.to_nat(32n, w), FT.FT.pow2(l)) == True{} : Bool} =
    FT.FT.word_to_nat_zero_from(l, 32n, w, hz)
  +hshl : {Word.to_nat(32n, Word.shl(32n, w))
           == Nat.double(Word.to_nat(32n, w)) : Nat} =
    FM.shl_val(32n, w, FM.msb_false(l, w, hz, hl))
  +hlt2 : {Nat.is_lt(Nat.double(Word.to_nat(32n, w)), FT.FT.pow2(1n+l))
           == True{} : Bool} =
    FM.double_lt_pow2(l, Word.to_nat(32n, w), hlt)
  FT.FT.word_zero_from_of_to_nat_lt(1n+l, 32n, Word.shl(32n, w),
    Equal.trans(Bool,
      Nat.is_lt(Word.to_nat(32n, Word.shl(32n, w)), FT.FT.pow2(1n+l)),
      Nat.is_lt(Nat.double(Word.to_nat(32n, w)), FT.FT.pow2(1n+l)),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(1n+l)),
        Word.to_nat(32n, Word.shl(32n, w)),
        Nat.double(Word.to_nat(32n, w)), hshl),
      hlt2))

# Adding two words below `2^l` gives a word below `2^(l+1)`.
def FM.add_zero_from(+l: Nat, +a: Word(32n), +b: Word(32n),
    +ha: {Arr.Arr.word_zero_from(l, 32n, a) == True{} : Bool},
    +hb: {Arr.Arr.word_zero_from(l, 32n, b) == True{} : Bool},
    +hl: {Nat.is_le(l, 31n) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(1n+l, 32n, Word.add(32n, a, b)) == True{} : Bool}:
  +hadd : {Word.to_nat(32n, Word.add(32n, a, b))
           == Nat.add(Word.to_nat(32n, a), Word.to_nat(32n, b)) : Nat} =
    FM.word_add_nat(l, a, b, ha, hb, hl)
  +hlt : {Nat.is_lt(Nat.add(Word.to_nat(32n, a), Word.to_nat(32n, b)),
            FT.FT.pow2(1n+l)) == True{} : Bool} =
    FM.add_lt_pow2(l, Word.to_nat(32n, a), Word.to_nat(32n, b),
      FT.FT.word_to_nat_zero_from(l, 32n, a, ha),
      FT.FT.word_to_nat_zero_from(l, 32n, b, hb))
  FT.FT.word_zero_from_of_to_nat_lt(1n+l, 32n, Word.add(32n, a, b),
    Equal.trans(Bool,
      Nat.is_lt(Word.to_nat(32n, Word.add(32n, a, b)), FT.FT.pow2(1n+l)),
      Nat.is_lt(Nat.add(Word.to_nat(32n, a), Word.to_nat(32n, b)),
        FT.FT.pow2(1n+l)),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(1n+l)),
        Word.to_nat(32n, Word.add(32n, a, b)),
        Nat.add(Word.to_nat(32n, a), Word.to_nat(32n, b)), hadd),
      hlt))

# The bound position of the second operand bounds the shifted operand's too.
def FM.pred_add_le(+jp: Nat, +l: Nat,
    +h: {Nat.is_le(Nat.add(1n+jp, l), 31n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(jp, 1n+l), 31n) == True{} : Bool}:
  Equal.trans(Bool,
    Nat.is_le(Nat.add(jp, 1n+l), 31n),
    Nat.is_le(Nat.add(1n+jp, l), 31n),
    True{},
    Equal.cong(Nat, Bool, x => Nat.is_le(x, 31n),
      Nat.add(jp, 1n+l), Nat.add(1n+jp, l), FM.add_swap_succ(jp, l)),
    h)

# Either operand's position alone is within 31.
def FM.le_of_add_le(+jp: Nat, +l: Nat,
    +h: {Nat.is_le(Nat.add(1n+jp, l), 31n) == True{} : Bool}) ->
  {Nat.is_le(l, 31n) == True{} : Bool}:
  NatProof.Nat.is_le_trans(l, Nat.add(1n+jp, l), 31n,
    FT.FT.nat_le_add_r(1n+jp, l), h)

# ---------------------------------------------------------------------------
# Product rearrangement
# ---------------------------------------------------------------------------

# `2^l * b` as `l * 2b` with the factor doubled on the other side.
def FM.prod_false(+p: Nat, +b: Nat) ->
  {Nat.mul(Nat.double(p), b) == Nat.mul(p, Nat.double(b)) : Nat}:
  Equal.trans(Nat,
    Nat.mul(Nat.double(p), b),
    Nat.add(Nat.mul(p, b), Nat.mul(p, b)),
    Nat.mul(p, Nat.double(b)),
    FM.mul_double_r(p, b),
    Equal.sym(Nat, Nat.mul(p, Nat.double(b)),
      Nat.add(Nat.mul(p, b), Nat.mul(p, b)), FM.mul_double_l(p, b)))

# `(1 + 2p) * b` as `b + pb + pb`.
def FM.mul_one_add(+c: Nat, +b: Nat) ->
  {Nat.mul(Nat.add(1n, c), b) == Nat.add(b, Nat.mul(c, b)) : Nat}:
  Equal.trans(Nat,
    Nat.mul(Nat.add(1n, c), b),
    Nat.add(Nat.mul(1n, b), Nat.mul(c, b)),
    Nat.add(b, Nat.mul(c, b)),
    FT.FT.mul_add_r(1n, c, b),
    Equal.cong(Nat, Nat, x => Nat.add(x, Nat.mul(c, b)),
      Nat.mul(1n, b), b, CB.CB.mul_one_l(b)))

def FM.prod_true(+p: Nat, +b: Nat) ->
  {Nat.mul(Nat.add(1n, Nat.double(p)), b)
   == Nat.add(b, Nat.add(Nat.mul(p, b), Nat.mul(p, b))) : Nat}:
  Equal.trans(Nat,
    Nat.mul(Nat.add(1n, Nat.double(p)), b),
    Nat.add(b, Nat.mul(Nat.double(p), b)),
    Nat.add(b, Nat.add(Nat.mul(p, b), Nat.mul(p, b))),
    FM.mul_one_add(Nat.double(p), b),
    Equal.cong(Nat, Nat, x => Nat.add(b, x),
      Nat.mul(Nat.double(p), b), Nat.add(Nat.mul(p, b), Nat.mul(p, b)),
      FM.mul_double_r(p, b)))

# ---------------------------------------------------------------------------
# The loop invariant
# ---------------------------------------------------------------------------

# With the remaining first operand below `2^j`, both the second operand and the
# accumulator below `2^l`, and `j + l <= 31`, the loop returns the accumulator
# plus the remaining first operand times the second operand, as a Nat.
def FM.go_inv(+m: Nat, +j: Nat, +l: Nat, +a: Word(m), +b: Word(32n),
    +acc: Word(32n),
    +hza: {Arr.Arr.word_zero_from(j, m, a) == True{} : Bool},
    +hzb: {Arr.Arr.word_zero_from(l, 32n, b) == True{} : Bool},
    +hzc: {Arr.Arr.word_zero_from(l, 32n, acc) == True{} : Bool},
    +hjl: {Nat.is_le(Nat.add(j, l), 31n) == True{} : Bool}) ->
  {Word.to_nat(32n, Word.mul.go(32n, m, a, b, acc))
   == Nat.add(Word.to_nat(32n, acc),
        Nat.mul(Word.to_nat(m, a), Word.to_nat(32n, b))) : Nat}:
  match m:
    case 0n:
      match a:
        case WNil{}:
          Equal.trans(Nat,
            Word.to_nat(32n, acc),
            Nat.add(Word.to_nat(32n, acc), 0n),
            Nat.add(Word.to_nat(32n, acc),
              Nat.mul(Word.to_nat(0n, WNil{}), Word.to_nat(32n, b))),
            Equal.sym(Nat, Nat.add(Word.to_nat(32n, acc), 0n),
              Word.to_nat(32n, acc),
              NatProof.NatPrf.add_zero(Word.to_nat(32n, acc))),
            Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(32n, acc), z),
              0n, Nat.mul(Word.to_nat(0n, WNil{}), Word.to_nat(32n, b)),
              Equal.sym(Nat,
                Nat.mul(Word.to_nat(0n, WNil{}), Word.to_nat(32n, b)),
                0n, CB.CB.mul_zero_l(Word.to_nat(32n, b)))))
    case 1n+mp:
      match j:
        case 0n:
          match a:
            case WCon{+bit, +at}:
              +h0 : {Word.to_nat(1n+mp, WCon{bit, at}) == 0n : Nat} =
                FM.to_nat_zero(1n+mp, WCon{bit, at}, hza)
              +ez : {Word.mul.go(32n, 1n+mp, WCon{bit, at}, b, acc) == acc
                     : Word(32n)} =
                FM.mul_go_zero(32n, 1n+mp, WCon{bit, at}, b, acc, h0)
              +em : {Nat.mul(Word.to_nat(1n+mp, WCon{bit, at}),
                        Word.to_nat(32n, b)) == 0n : Nat} =
                Equal.trans(Nat,
                  Nat.mul(Word.to_nat(1n+mp, WCon{bit, at}),
                    Word.to_nat(32n, b)),
                  Nat.mul(0n, Word.to_nat(32n, b)),
                  0n,
                  Equal.cong(Nat, Nat, x => Nat.mul(x, Word.to_nat(32n, b)),
                    Word.to_nat(1n+mp, WCon{bit, at}), 0n, h0),
                  CB.CB.mul_zero_l(Word.to_nat(32n, b)))
              Equal.trans(Nat,
                Word.to_nat(32n,
                  Word.mul.go(32n, 1n+mp, WCon{bit, at}, b, acc)),
                Word.to_nat(32n, acc),
                Nat.add(Word.to_nat(32n, acc),
                  Nat.mul(Word.to_nat(1n+mp, WCon{bit, at}),
                    Word.to_nat(32n, b))),
                Equal.cong(Word(32n), Nat, w => Word.to_nat(32n, w),
                  Word.mul.go(32n, 1n+mp, WCon{bit, at}, b, acc), acc, ez),
                Equal.trans(Nat,
                  Word.to_nat(32n, acc),
                  Nat.add(Word.to_nat(32n, acc), 0n),
                  Nat.add(Word.to_nat(32n, acc),
                    Nat.mul(Word.to_nat(1n+mp, WCon{bit, at}),
                      Word.to_nat(32n, b))),
                  Equal.sym(Nat, Nat.add(Word.to_nat(32n, acc), 0n),
                    Word.to_nat(32n, acc),
                    NatProof.NatPrf.add_zero(Word.to_nat(32n, acc))),
                  Equal.cong(Nat, Nat,
                    z => Nat.add(Word.to_nat(32n, acc), z),
                    0n,
                    Nat.mul(Word.to_nat(1n+mp, WCon{bit, at}),
                      Word.to_nat(32n, b)),
                    Equal.sym(Nat,
                      Nat.mul(Word.to_nat(1n+mp, WCon{bit, at}),
                        Word.to_nat(32n, b)),
                      0n, em))))
        case 1n+jp:
          match a:
            case WCon{+bit, +at}:
              match bit:
                case False{}:
                  +hl : {Nat.is_le(l, 31n) == True{} : Bool} =
                    FM.le_of_add_le(jp, l, hjl)
                  +hshlz : {Arr.Arr.word_zero_from(1n+l, 32n,
                             Word.shl(32n, b)) == True{} : Bool} =
                    FM.shl_zero_from(l, b, hzb, hl)
                  +haddz : {Arr.Arr.word_zero_from(1n+l, 32n, acc) == True{}
                            : Bool} =
                    FM.zero_from_weaken(l, 32n, acc, hzc)
                  +hjl2 : {Nat.is_le(Nat.add(jp, 1n+l), 31n) == True{}
                           : Bool} =
                    FM.pred_add_le(jp, l, hjl)
                  +ih : {Word.to_nat(32n,
                           Word.mul.go(32n, mp, at, Word.shl(32n, b), acc))
                         == Nat.add(Word.to_nat(32n, acc),
                              Nat.mul(Word.to_nat(mp, at),
                                Word.to_nat(32n, Word.shl(32n, b)))) : Nat} =
                    FM.go_inv(mp, jp, 1n+l, at, Word.shl(32n, b), acc,
                      hza, hshlz, haddz, hjl2)
                  +hshl : {Word.to_nat(32n, Word.shl(32n, b))
                           == Nat.double(Word.to_nat(32n, b)) : Nat} =
                    FM.shl_val(32n, b, FM.msb_false(l, b, hzb, hl))
                  Equal.trans(Nat,
                    Word.to_nat(32n,
                      Word.mul.go(32n, 1n+mp, WCon{False{}, at}, b, acc)),
                    Nat.add(Word.to_nat(32n, acc),
                      Nat.mul(Word.to_nat(mp, at),
                        Nat.double(Word.to_nat(32n, b)))),
                    Nat.add(Word.to_nat(32n, acc),
                      Nat.mul(Word.to_nat(1n+mp, WCon{False{}, at}),
                        Word.to_nat(32n, b))),
                    Equal.trans(Nat,
                      Word.to_nat(32n,
                        Word.mul.go(32n, 1n+mp, WCon{False{}, at}, b, acc)),
                      Nat.add(Word.to_nat(32n, acc),
                        Nat.mul(Word.to_nat(mp, at),
                          Word.to_nat(32n, Word.shl(32n, b)))),
                      Nat.add(Word.to_nat(32n, acc),
                        Nat.mul(Word.to_nat(mp, at),
                          Nat.double(Word.to_nat(32n, b)))),
                      ih,
                      Equal.cong(Nat, Nat,
                        y => Nat.add(Word.to_nat(32n, acc),
                          Nat.mul(Word.to_nat(mp, at), y)),
                        Word.to_nat(32n, Word.shl(32n, b)),
                        Nat.double(Word.to_nat(32n, b)), hshl)),
                    Equal.cong(Nat, Nat,
                      z => Nat.add(Word.to_nat(32n, acc), z),
                      Nat.mul(Word.to_nat(mp, at),
                        Nat.double(Word.to_nat(32n, b))),
                      Nat.mul(Word.to_nat(1n+mp, WCon{False{}, at}),
                        Word.to_nat(32n, b)),
                      Equal.sym(Nat,
                        Nat.mul(Word.to_nat(1n+mp, WCon{False{}, at}),
                          Word.to_nat(32n, b)),
                        Nat.mul(Word.to_nat(mp, at),
                          Nat.double(Word.to_nat(32n, b))),
                        FM.prod_false(Word.to_nat(mp, at),
                          Word.to_nat(32n, b)))))
                case True{}:
                  +hl : {Nat.is_le(l, 31n) == True{} : Bool} =
                    FM.le_of_add_le(jp, l, hjl)
                  +hshlz : {Arr.Arr.word_zero_from(1n+l, 32n,
                             Word.shl(32n, b)) == True{} : Bool} =
                    FM.shl_zero_from(l, b, hzb, hl)
                  +haddz : {Arr.Arr.word_zero_from(1n+l, 32n,
                             Word.add(32n, acc, b)) == True{} : Bool} =
                    FM.add_zero_from(l, acc, b, hzc, hzb, hl)
                  +hjl2 : {Nat.is_le(Nat.add(jp, 1n+l), 31n) == True{}
                           : Bool} =
                    FM.pred_add_le(jp, l, hjl)
                  +ih : {Word.to_nat(32n,
                           Word.mul.go(32n, mp, at, Word.shl(32n, b),
                             Word.add(32n, acc, b)))
                         == Nat.add(Word.to_nat(32n, Word.add(32n, acc, b)),
                              Nat.mul(Word.to_nat(mp, at),
                                Word.to_nat(32n, Word.shl(32n, b)))) : Nat} =
                    FM.go_inv(mp, jp, 1n+l, at, Word.shl(32n, b),
                      Word.add(32n, acc, b), hza, hshlz, haddz, hjl2)
                  +hshl : {Word.to_nat(32n, Word.shl(32n, b))
                           == Nat.double(Word.to_nat(32n, b)) : Nat} =
                    FM.shl_val(32n, b, FM.msb_false(l, b, hzb, hl))
                  +hadd : {Word.to_nat(32n, Word.add(32n, acc, b))
                           == Nat.add(Word.to_nat(32n, acc),
                                Word.to_nat(32n, b)) : Nat} =
                    FM.word_add_nat(l, acc, b, hzc, hzb, hl)
                  +e1 : {Word.to_nat(32n,
                           Word.mul.go(32n, mp, at, Word.shl(32n, b),
                             Word.add(32n, acc, b)))
                         == Nat.add(
                              Nat.add(Word.to_nat(32n, acc),
                                Word.to_nat(32n, b)),
                              Nat.mul(Word.to_nat(mp, at),
                                Nat.double(Word.to_nat(32n, b)))) : Nat} =
                    Equal.trans(Nat,
                      Word.to_nat(32n,
                        Word.mul.go(32n, mp, at, Word.shl(32n, b),
                          Word.add(32n, acc, b))),
                      Nat.add(
                        Word.to_nat(32n, Word.add(32n, acc, b)),
                        Nat.mul(Word.to_nat(mp, at),
                          Word.to_nat(32n, Word.shl(32n, b)))),
                      Nat.add(
                        Nat.add(Word.to_nat(32n, acc),
                          Word.to_nat(32n, b)),
                        Nat.mul(Word.to_nat(mp, at),
                          Nat.double(Word.to_nat(32n, b)))),
                      ih,
                      Equal.trans(Nat,
                        Nat.add(
                          Word.to_nat(32n, Word.add(32n, acc, b)),
                          Nat.mul(Word.to_nat(mp, at),
                            Word.to_nat(32n, Word.shl(32n, b)))),
                        Nat.add(
                          Nat.add(Word.to_nat(32n, acc),
                            Word.to_nat(32n, b)),
                          Nat.mul(Word.to_nat(mp, at),
                            Word.to_nat(32n, Word.shl(32n, b)))),
                        Nat.add(
                          Nat.add(Word.to_nat(32n, acc),
                            Word.to_nat(32n, b)),
                          Nat.mul(Word.to_nat(mp, at),
                            Nat.double(Word.to_nat(32n, b)))),
                        Equal.cong(Nat, Nat,
                          t => Nat.add(t,
                            Nat.mul(Word.to_nat(mp, at),
                              Word.to_nat(32n, Word.shl(32n, b)))),
                          Word.to_nat(32n, Word.add(32n, acc, b)),
                          Nat.add(Word.to_nat(32n, acc),
                            Word.to_nat(32n, b)), hadd),
                        Equal.cong(Nat, Nat,
                          z => Nat.add(
                            Nat.add(Word.to_nat(32n, acc),
                              Word.to_nat(32n, b)), z),
                          Nat.mul(Word.to_nat(mp, at),
                            Word.to_nat(32n, Word.shl(32n, b))),
                          Nat.mul(Word.to_nat(mp, at),
                            Nat.double(Word.to_nat(32n, b))),
                          Equal.cong(Nat, Nat,
                            y => Nat.mul(Word.to_nat(mp, at), y),
                            Word.to_nat(32n, Word.shl(32n, b)),
                            Nat.double(Word.to_nat(32n, b)), hshl))))
                  +e2 : {Nat.add(
                           Nat.add(Word.to_nat(32n, acc),
                             Word.to_nat(32n, b)),
                           Nat.mul(Word.to_nat(mp, at),
                             Nat.double(Word.to_nat(32n, b))))
                         == Nat.add(
                              Nat.add(Word.to_nat(32n, acc),
                                Word.to_nat(32n, b)),
                              Nat.add(
                                Nat.mul(Word.to_nat(mp, at),
                                  Word.to_nat(32n, b)),
                                Nat.mul(Word.to_nat(mp, at),
                                  Word.to_nat(32n, b)))) : Nat} =
                    Equal.cong(Nat, Nat,
                      z => Nat.add(
                        Nat.add(Word.to_nat(32n, acc),
                          Word.to_nat(32n, b)), z),
                      Nat.mul(Word.to_nat(mp, at),
                        Nat.double(Word.to_nat(32n, b))),
                      Nat.add(
                        Nat.mul(Word.to_nat(mp, at),
                          Word.to_nat(32n, b)),
                        Nat.mul(Word.to_nat(mp, at),
                          Word.to_nat(32n, b))),
                      FM.mul_double_l(Word.to_nat(mp, at),
                        Word.to_nat(32n, b)))
                  +e3 : {Nat.add(
                           Nat.add(Word.to_nat(32n, acc),
                             Word.to_nat(32n, b)),
                           Nat.add(
                             Nat.mul(Word.to_nat(mp, at),
                               Word.to_nat(32n, b)),
                             Nat.mul(Word.to_nat(mp, at),
                               Word.to_nat(32n, b))))
                         == Nat.add(Word.to_nat(32n, acc),
                              Nat.add(Word.to_nat(32n, b),
                                Nat.add(
                                  Nat.mul(Word.to_nat(mp, at),
                                    Word.to_nat(32n, b)),
                                  Nat.mul(Word.to_nat(mp, at),
                                    Word.to_nat(32n, b))))) : Nat} =
                    NatProof.NatPrf.add_assoc(Word.to_nat(32n, acc),
                      Word.to_nat(32n, b),
                      Nat.add(Nat.mul(Word.to_nat(mp, at),
                          Word.to_nat(32n, b)),
                        Nat.mul(Word.to_nat(mp, at),
                          Word.to_nat(32n, b))))
                  +e4 : {Nat.mul(
                           Nat.add(1n, Nat.double(Word.to_nat(mp, at))),
                           Word.to_nat(32n, b))
                         == Nat.add(Word.to_nat(32n, b),
                              Nat.add(
                                Nat.mul(Word.to_nat(mp, at),
                                  Word.to_nat(32n, b)),
                                Nat.mul(Word.to_nat(mp, at),
                                  Word.to_nat(32n, b)))) : Nat} =
                    FM.prod_true(Word.to_nat(mp, at),
                      Word.to_nat(32n, b))
                  Equal.trans(Nat,
                    Word.to_nat(32n,
                      Word.mul.go(32n, 1n+mp, WCon{True{}, at}, b, acc)),
                    Nat.add(
                      Nat.add(Word.to_nat(32n, acc),
                        Word.to_nat(32n, b)),
                      Nat.add(
                        Nat.mul(Word.to_nat(mp, at),
                          Word.to_nat(32n, b)),
                        Nat.mul(Word.to_nat(mp, at),
                          Word.to_nat(32n, b)))),
                    Nat.add(Word.to_nat(32n, acc),
                      Nat.mul(
                        Nat.add(1n, Nat.double(Word.to_nat(mp, at))),
                        Word.to_nat(32n, b))),
                    Equal.trans(Nat,
                      Word.to_nat(32n,
                        Word.mul.go(32n, 1n+mp, WCon{True{}, at}, b, acc)),
                      Nat.add(
                        Nat.add(Word.to_nat(32n, acc),
                          Word.to_nat(32n, b)),
                        Nat.mul(Word.to_nat(mp, at),
                          Nat.double(Word.to_nat(32n, b)))),
                      Nat.add(
                        Nat.add(Word.to_nat(32n, acc),
                          Word.to_nat(32n, b)),
                        Nat.add(
                          Nat.mul(Word.to_nat(mp, at),
                            Word.to_nat(32n, b)),
                          Nat.mul(Word.to_nat(mp, at),
                            Word.to_nat(32n, b)))),
                      e1, e2),
                    Equal.trans(Nat,
                      Nat.add(
                        Nat.add(Word.to_nat(32n, acc),
                          Word.to_nat(32n, b)),
                        Nat.add(
                          Nat.mul(Word.to_nat(mp, at),
                            Word.to_nat(32n, b)),
                          Nat.mul(Word.to_nat(mp, at),
                            Word.to_nat(32n, b)))),
                      Nat.add(Word.to_nat(32n, acc),
                        Nat.add(Word.to_nat(32n, b),
                          Nat.add(
                            Nat.mul(Word.to_nat(mp, at),
                              Word.to_nat(32n, b)),
                            Nat.mul(Word.to_nat(mp, at),
                              Word.to_nat(32n, b))))),
                      Nat.add(Word.to_nat(32n, acc),
                        Nat.mul(
                          Nat.add(1n, Nat.double(Word.to_nat(mp, at))),
                          Word.to_nat(32n, b))),
                      e3,
                      Equal.sym(Nat,
                        Nat.add(Word.to_nat(32n, acc),
                          Nat.mul(
                            Nat.add(1n, Nat.double(Word.to_nat(mp, at))),
                            Word.to_nat(32n, b))),
                        Nat.add(Word.to_nat(32n, acc),
                          Nat.add(Word.to_nat(32n, b),
                            Nat.add(
                              Nat.mul(Word.to_nat(mp, at),
                                Word.to_nat(32n, b)),
                              Nat.mul(Word.to_nat(mp, at),
                                Word.to_nat(32n, b))))),
                        Equal.cong(Nat, Nat,
                          z => Nat.add(Word.to_nat(32n, acc), z),
                          Nat.mul(
                            Nat.add(1n, Nat.double(Word.to_nat(mp, at))),
                            Word.to_nat(32n, b)),
                          Nat.add(Word.to_nat(32n, b),
                            Nat.add(
                              Nat.mul(Word.to_nat(mp, at),
                                Word.to_nat(32n, b)),
                              Nat.mul(Word.to_nat(mp, at),
                                Word.to_nat(32n, b)))),
                          e4))))

# ---------------------------------------------------------------------------
# Main result
# ---------------------------------------------------------------------------

# Multiplying two U32 values whose bit bounds add up to at most 31 is Nat
# multiplication: the product fits in 32 bits, so nothing wraps.
def FM.u32_mul_nat(+a: U32, +b: U32, +p: Nat, +q: Nat,
    +ha: {Arr.Arr.u32_zero_from(p, a) == True{} : Bool},
    +hb: {Arr.Arr.u32_zero_from(q, b) == True{} : Bool},
    +hpq: {Nat.is_le(Nat.add(p, q), 31n) == True{} : Bool}) ->
  {U32.to_nat(U32.mul(a, b))
   == Nat.mul(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+wa} U32{+wb}:
      +hz0 : {Arr.Arr.word_zero_from(q, 32n, Word.zero(32n)) == True{}
             : Bool} =
        FM.zero_from_zero(q, 32n)
      +e : {Word.to_nat(32n,
              Word.mul.go(32n, 32n, wa, wb, Word.zero(32n)))
            == Nat.add(Word.to_nat(32n, Word.zero(32n)),
                 Nat.mul(Word.to_nat(32n, wa), Word.to_nat(32n, wb)))
            : Nat} =
        FM.go_inv(32n, p, q, wa, wb, Word.zero(32n), ha, hb, hz0, hpq)
      Equal.trans(Nat,
        Word.to_nat(32n, Word.mul.go(32n, 32n, wa, wb, Word.zero(32n))),
        Nat.add(Word.to_nat(32n, Word.zero(32n)),
          Nat.mul(Word.to_nat(32n, wa), Word.to_nat(32n, wb))),
        Nat.mul(Word.to_nat(32n, wa), Word.to_nat(32n, wb)),
        e,
        Equal.trans(Nat,
          Nat.add(Word.to_nat(32n, Word.zero(32n)),
            Nat.mul(Word.to_nat(32n, wa), Word.to_nat(32n, wb))),
          Nat.add(0n,
            Nat.mul(Word.to_nat(32n, wa), Word.to_nat(32n, wb))),
          Nat.mul(Word.to_nat(32n, wa), Word.to_nat(32n, wb)),
          Equal.cong(Nat, Nat,
            x => Nat.add(x,
              Nat.mul(Word.to_nat(32n, wa), Word.to_nat(32n, wb))),
            Word.to_nat(32n, Word.zero(32n)), 0n,
            FT.FT.word_to_nat_zero(32n)),
          {==}))
