# Bit-level facts for the transposition-table insert of `src/fast/engine.bend`
# (phases 100-141).
#
# The table entry is four cells: key word 1, key word 2, the packed value and
# the witness word. The packed value is
# `pack_val(v, beta, n) = (v & 2^18 - 1) + lt01(v, beta) * 2^18 + (n << 19)`,
# so the low 18 bits are the value's low bits, bit 18 is the exact flag and the
# bits from 19 up are the set size `n`. The lookup reads the size back with
# `pk_n = (pk >> 19)`. This module proves the decoding facts the insert needs
# at the level of the 32-bit words the code manipulates: a word's bit `j`, the
# carry chain of `Word.adc`, the shifts `shln`/`shrn`, and word equality from
# equality of every bit.
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_u32.bend as FU
import ./fast_arith.bend as FA
import ./fast_tbl.bend as FT
import ./fast_mul.bend as FM
import ./fast_ep.bend as EP
import ../src/fast/arith.bend as A
import ../src/fast/engine.bend as E

# ---------------------------------------------------------------------------
# Bits of the word operations
# ---------------------------------------------------------------------------

# Bit `k` of an AND is the AND of the bits.
def EI.bit_and(+k: Nat, +m: Nat, +a: Word(m), +b: Word(m)) ->
  {Arr.Arr.word_bit(k, m, Word.and(m, a, b))
   == Bool.and(Arr.Arr.word_bit(k, m, a), Arr.Arr.word_bit(k, m, b)) : Bool}:
  match k m:
    case _ 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 0n 1n++mp:
      match a b:
        case WCon{ab, at} WCon{bb, bt}:
          {==}
    case 1n++kp 1n++mp:
      match a b:
        case WCon{ab, at} WCon{bb, bt}:
          EI.bit_and(kp, mp, at, bt)

# A Bool that is both true and false.
def EI.contra(b: Bool, +h: {b == True{} : Bool},
    +hf: {b == False{} : Bool}) -> Empty:
  Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, b, True{},
    Equal.sym(Bool, b, False{}, hf), h))

# Every bit of the empty word is false.
def EI.bit_nil(+j: Nat, +t: Word(0n)) ->
  {Arr.Arr.word_bit(j, 0n, t) == False{} : Bool}:
  match j t:
    case 0n WNil{}:
      {==}
    case 1n++jp WNil{}:
      {==}

# Every bit of the zero word is false.
def EI.bit_zero(+j: Nat, +m: Nat) ->
  {Arr.Arr.word_bit(j, m, Word.zero(m)) == False{} : Bool}:
  match j m:
    case _ 0n:
      {==}
    case 0n 1n++mp:
      {==}
    case 1n++jp 1n++mp:
      EI.bit_zero(jp, mp)

# Bits inside the mask are true.
def EI.mask_bit_lt(+k: Nat, +m: Nat, +j: Nat,
    +hj: {Nat.is_lt(j, m) == True{} : Bool},
    +h: {Nat.is_lt(j, k) == True{} : Bool}) ->
  {Arr.Arr.word_bit(j, m, Arr.Arr.mask_word(k, m)) == True{} : Bool}:
  match k:
    case 0n:
      match m:
        case 0n:
          Empty.absurd(
            {Arr.Arr.word_bit(j, 0n, Arr.Arr.mask_word(0n, 0n)) == True{}
             : Bool},
            EI.contra(Nat.is_lt(j, 0n), hj, FT.FT.nat_lt_zero_false(j)))
        case 1n++mp:
          Empty.absurd(
            {Arr.Arr.word_bit(j, 1n+mp, Arr.Arr.mask_word(0n, 1n+mp)) == True{}
             : Bool},
            EI.contra(Nat.is_lt(j, 0n), h, FT.FT.nat_lt_zero_false(j)))
    case 1n++kp:
      match m:
        case 0n:
          Empty.absurd(
            {Arr.Arr.word_bit(j, 0n, Arr.Arr.mask_word(1n+kp, 0n)) == True{}
             : Bool},
            EI.contra(Nat.is_lt(j, 0n), hj, FT.FT.nat_lt_zero_false(j)))
        case 1n++mp:
          match j:
            case 0n:
              {==}
            case 1n++jp:
              EI.mask_bit_lt(kp, mp, jp, hj, h)

# Bits outside the mask are false.
def EI.mask_bit_ge(+k: Nat, +m: Nat, +j: Nat,
    +hj: {Nat.is_lt(j, m) == True{} : Bool},
    +h: {Nat.is_lt(j, k) == False{} : Bool}) ->
  {Arr.Arr.word_bit(j, m, Arr.Arr.mask_word(k, m)) == False{} : Bool}:
  match k:
    case 0n:
      match m:
        case 0n:
          FM.FM.bit_false_all0(j, 0n, Arr.Arr.mask_word(0n, 0n),
            Arr.Arr.word_zero_from_zero(0n), hj)
        case 1n++mp:
          match j:
            case 0n:
              {==}
            case 1n++jp:
              EI.bit_zero(jp, mp)
    case 1n++kp:
      match m:
        case 0n:
          FM.FM.bit_false_all0(j, 0n, Arr.Arr.mask_word(1n+kp, 0n),
            Arr.Arr.word_zero_from_zero(0n), hj)
        case 1n++mp:
          match j:
            case 0n:
              Empty.absurd(
                {Arr.Arr.word_bit(0n, 1n+mp, Arr.Arr.mask_word(1n+kp, 1n+mp))
                 == False{} : Bool},
                Logic.Proof.true_ne_false(h))
            case 1n++jp:
              EI.mask_bit_ge(kp, mp, jp, hj, h)

# Bit 0 of a left shift is the inserted zero.
def EI.bit_shl0(+m: Nat, +w: Word(m)) ->
  {Arr.Arr.word_bit(0n, m, Word.shl(m, w)) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n++mp:
      match w:
        case WCon{b, t}:
          {==}

# Bit 0 of a left shift with a carry-in is that bit.
def EI.put_bit0(+p: Nat, +b: Bool, +t: Word(1n+p)) ->
  {Arr.Arr.word_bit(0n, 1n+p, Word.shl.put(1n+p, b, t)) == b : Bool}:
  match t:
    case WCon{tb, tt}:
      {==}

# The bits from 1 up of a left shift with a carry-in are the old bits from 0 up.
def EI.put_bit_succ(+p: Nat, +b: Bool, +t: Word(p), +j: Nat,
    +hm: {Nat.is_lt(1n+j, p) == True{} : Bool}) ->
  {Arr.Arr.word_bit(1n+j, p, Word.shl.put(p, b, t)) == Arr.Arr.word_bit(j, p, t)
   : Bool}:
  match p:
    case 0n:
      Empty.absurd(
        {Arr.Arr.word_bit(1n+j, 0n, Word.shl.put(0n, b, t))
         == Arr.Arr.word_bit(j, 0n, t) : Bool}, Logic.Proof.false_ne_true(hm))
    case 1n++q:
      match q:
        case 0n:
          Empty.absurd(
            {Arr.Arr.word_bit(1n+j, 1n, Word.shl.put(1n, b, t))
             == Arr.Arr.word_bit(j, 1n, t) : Bool},
            EI.contra(Nat.is_lt(j, 0n), hm, FT.FT.nat_lt_zero_false(j)))
        case 1n++qq:
          match t:
            case WCon{tb, +tt}:
              match j:
                case 0n:
                  EI.put_bit0(qq, tb, tt)
                case 1n++jp:
                  EI.put_bit_succ(1n+qq, tb, tt, jp, hm)

# Adding zero to a bit with no carry in gives that bit and no carry out.
def EI.full_add_ff(t: Bool) ->
  {Bool.full_add(t, False{}, False{}) == (t, False{}) : Bool & Bool}:
  match t:
    case False{}:
      {==}
    case True{}:
      {==}

# The bits from 1 up of a left shift are the old bits from 0 up.
def EI.bit_shl_succ(+m: Nat, +w: Word(m), +j: Nat,
    +hm: {Nat.is_lt(1n+j, m) == True{} : Bool}) ->
  {Arr.Arr.word_bit(1n+j, m, Word.shl(m, w)) == Arr.Arr.word_bit(j, m, w) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {Arr.Arr.word_bit(1n+j, 0n, Word.shl(0n, w))
         == Arr.Arr.word_bit(j, 0n, w) : Bool}, Logic.Proof.false_ne_true(hm))
    case 1n++mp:
      match mp:
        case 0n:
          Empty.absurd(
            {Arr.Arr.word_bit(1n+j, 1n, Word.shl(1n, w))
             == Arr.Arr.word_bit(j, 1n, w) : Bool},
            EI.contra(Nat.is_lt(j, 0n), hm, FT.FT.nat_lt_zero_false(j)))
        case 1n++p:
          match w:
            case WCon{b, +t}:
              match j:
                case 0n:
                  EI.put_bit0(p, b, t)
                case 1n++jp:
                  EI.put_bit_succ(1n+p, b, t, jp, hm)

# Appending a false bit at the top leaves the bits below it unchanged.
def EI.bit_pad(+m: Nat, +w: Word(m), +j: Nat) ->
  {Arr.Arr.word_bit(j, 1n+m, Word.shr.pad(m, w)) == Arr.Arr.word_bit(j, m, w)
   : Bool}:
  match m:
    case 0n:
      match j:
        case 0n:
          Equal.trans(Bool,
            Arr.Arr.word_bit(0n, 1n, Word.shr.pad(0n, w)),
            False{},
            Arr.Arr.word_bit(0n, 0n, w),
            {==},
            Equal.sym(Bool, Arr.Arr.word_bit(0n, 0n, w), False{},
              EI.bit_nil(0n, w)))
        case 1n++jp:
          Equal.trans(Bool,
            Arr.Arr.word_bit(1n+jp, 1n, Word.shr.pad(0n, w)),
            False{},
            Arr.Arr.word_bit(1n+jp, 0n, w),
            EI.bit_nil(jp, w),
            Equal.sym(Bool, Arr.Arr.word_bit(1n+jp, 0n, w), False{},
              EI.bit_nil(1n+jp, w)))
    case 1n++mp:
      match w:
        case WCon{b, +t}:
          match j:
            case 0n:
              {==}
            case 1n++jp:
              EI.bit_pad(mp, t, jp)

# The bits from 0 up of a right shift are the old bits from 1 up. Bits past the
# word's length are false on both sides, so no index bound is needed.
def EI.bit_shr(+m: Nat, +w: Word(m), +j: Nat) ->
  {Arr.Arr.word_bit(j, m, Word.shr(m, w)) == Arr.Arr.word_bit(1n+j, m, w) : Bool}:
  match m:
    case 0n:
      Equal.trans(Bool,
        Arr.Arr.word_bit(j, 0n, Word.shr(0n, w)),
        False{},
        Arr.Arr.word_bit(1n+j, 0n, w),
        EI.bit_nil(j, Word.shr(0n, w)),
        Equal.sym(Bool, Arr.Arr.word_bit(1n+j, 0n, w), False{},
          EI.bit_nil(1n+j, w)))
    case 1n++mp:
      match mp:
        case 0n:
          match w:
            case WCon{b, t}:
              match j:
                case 0n:
                  Equal.trans(Bool,
                    Arr.Arr.word_bit(0n, 1n, Word.shr(1n, WCon{b, t})),
                    False{},
                    Arr.Arr.word_bit(1n, 1n, WCon{b, t}),
                    {==},
                    Equal.sym(Bool,
                      Arr.Arr.word_bit(1n, 1n, WCon{b, t}), False{},
                      EI.bit_nil(0n, t)))
                case 1n++jp:
                  Equal.trans(Bool,
                    Arr.Arr.word_bit(1n+jp, 1n, Word.shr(1n, WCon{b, t})),
                    False{},
                    Arr.Arr.word_bit(1n+(1n+jp), 1n, WCon{b, t}),
                    EI.bit_nil(jp, t),
                    Equal.sym(Bool,
                      Arr.Arr.word_bit(1n+(1n+jp), 1n, WCon{b, t}), False{},
                      EI.bit_nil(1n+jp, t)))
        case 1n++p:
          match w:
            case WCon{b, +t}:
              match t:
                case WCon{tb, +tt}:
                  match j:
                    case 0n:
                      {==}
                    case 1n++jp:
                      EI.bit_pad(p, tt, jp)

# `1 + a < b` gives `a < b`.
def EI.lt_succ_l(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(1n+a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  NatProof.Nat.is_lt_le_trans(a, 1n+a, b, NatProof.Nat.is_lt_succ_self(a),
    NatProof.Nat.is_le_of_lt(1n+a, b, h))

# ---------------------------------------------------------------------------
# Low bits zero
# ---------------------------------------------------------------------------

# Bits 0 up to `k - 1` are false.
def EI.lz(k: Nat, m: Nat, +w: Word(m)) -> Bool:
  match k m:
    case _ 0n:
      True{}
    case 0n 1n++mp:
      True{}
    case 1n++kp 1n++mp:
      match w:
        case WCon{b, t}:
          Bool.and(Bool.not(b), EI.lz(kp, mp, t))

def EI.lz_zero(+k: Nat, +m: Nat) ->
  {EI.lz(k, m, Word.zero(m)) == True{} : Bool}:
  match k m:
    case _ 0n:
      {==}
    case 0n 1n++mp:
      {==}
    case 1n++kp 1n++mp:
      EI.lz_zero(kp, mp)

# A false bit below the bound.
def EI.bit_lz(+m: Nat, +w: Word(m), +k: Nat, +i: Nat,
    +hz: {EI.lz(k, m, w) == True{} : Bool},
    +hi: {Nat.is_lt(i, k) == True{} : Bool}) ->
  {Arr.Arr.word_bit(i, m, w) == False{} : Bool}:
  match m:
    case 0n:
      EI.bit_nil(i, w)
    case 1n++mp:
      match w:
        case WCon{b, +t}:
          match k i:
            case 0n _:
              Empty.absurd(
                {Arr.Arr.word_bit(i, 1n+mp, WCon{b, t}) == False{} : Bool},
                EI.contra(Nat.is_lt(i, 0n), hi, FT.FT.nat_lt_zero_false(i)))
            case 1n++kp 0n:
              Arr.Arr.bool_not_true(b,
                Logic.Proof.and_true_l(Bool.not(b), EI.lz(kp, mp, t), hz))
            case 1n++kp 1n++ip:
              EI.bit_lz(mp, t, kp, ip,
                Logic.Proof.and_true_r(Bool.not(b), EI.lz(kp, mp, t), hz), hi)

# A false bit has a true negation.
def EI.not_true_of_false(b: Bool, +hf: {b == False{} : Bool}) ->
  {Bool.not(b) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({Bool.not(True{}) == True{} : Bool},
        Logic.Proof.true_ne_false(hf))

# The power of two has its low `k` bits false.
def EI.pow2_lz(+k: Nat, +m: Nat) ->
  {EI.lz(k, m, Arr.Arr.pow2_word(k, m)) == True{} : Bool}:
  match k m:
    case _ 0n:
      {==}
    case 0n 1n++mp:
      {==}
    case 1n++kp 1n++mp:
      EI.pow2_lz(kp, mp)

# The power of two has every bit from `k + 1` up false.
def EI.pow2_zf(+k: Nat, +m: Nat) ->
  {Arr.Arr.word_zero_from(1n+k, m, Arr.Arr.pow2_word(k, m)) == True{}
   : Bool}:
  match k m:
    case _ 0n:
      {==}
    case 0n 1n++mp:
      Arr.Arr.word_zero_from_zero(mp)
    case 1n++kp 1n++mp:
      EI.pow2_zf(kp, mp)

# A bit at or above the bound is false.
def EI.zf_bit(+k: Nat, +m: Nat, +w: Word(m), +i: Nat,
    +hz: {Arr.Arr.word_zero_from(k, m, w) == True{} : Bool},
    +hi: {Nat.is_le(k, i) == True{} : Bool}) ->
  {Arr.Arr.word_bit(i, m, w) == False{} : Bool}:
  match k:
    case 0n:
      +ex : {w == Word.zero(m) : Word(m)} = Arr.Arr.word_eq_zero(m, w, hz)
      Equal.trans(Bool, Arr.Arr.word_bit(i, m, w),
        Arr.Arr.word_bit(i, m, Word.zero(m)), False{},
        Equal.cong(Word(m), Bool, z => Arr.Arr.word_bit(i, m, z), w,
          Word.zero(m), ex),
        EI.bit_zero(i, m))
    case 1n++kp:
      match m:
        case 0n:
          EI.bit_nil(i, w)
        case 1n++mp:
          match w:
            case WCon{b, +t}:
              match i:
                case 0n:
                  Empty.absurd(
                    {Arr.Arr.word_bit(0n, 1n+mp, WCon{b, t}) == False{} : Bool},
                    Logic.Proof.false_ne_true(hi))
                case 1n++ip:
                  EI.zf_bit(kp, mp, t, ip, hz, hi)

# The high bits of `w AND mask(k)` are zero.
def EI.and_mask_zf(+k: Nat, +m: Nat, +w: Word(m)) ->
  {Arr.Arr.word_zero_from(k, m, Word.and(m, w, Arr.Arr.mask_word(k, m)))
   == True{} : Bool}:
  match k m:
    case _ 0n:
      {==}
    case 0n 1n++mp:
      match w:
        case WCon{b, +t}:
          +e1 : {Word.and(1n+mp, WCon{b, t}, Arr.Arr.mask_word(0n, 1n+mp))
                 == WCon{False{}, Word.and(mp, t, Word.zero(mp))}
                 : Word(1n+mp)} =
            Equal.cong(Bool, Word(1n+mp),
              z => WCon{z, Word.and(mp, t, Word.zero(mp))},
              Bool.and(b, False{}), False{}, Arr.Arr.bool_and_false_r(b))
          +e2 : {Word.and(mp, t, Word.zero(mp)) == Word.zero(mp) : Word(mp)} =
            Arr.Arr.word_and_zero_r(mp, t)
          Equal.trans(Bool,
            Arr.Arr.word_zero_from(0n, 1n+mp,
              Word.and(1n+mp, WCon{b, t}, Arr.Arr.mask_word(0n, 1n+mp))),
            Arr.Arr.word_zero_from(0n, 1n+mp,
              WCon{False{}, Word.and(mp, t, Word.zero(mp))}),
            True{},
            Equal.cong(Word(1n+mp), Bool,
              z => Arr.Arr.word_zero_from(0n, 1n+mp, z),
              Word.and(1n+mp, WCon{b, t}, Arr.Arr.mask_word(0n, 1n+mp)),
              WCon{False{}, Word.and(mp, t, Word.zero(mp))}, e1),
            Equal.trans(Bool,
              Arr.Arr.word_zero_from(0n, 1n+mp,
                WCon{False{}, Word.and(mp, t, Word.zero(mp))}),
              Arr.Arr.word_zero_from(0n, 1n+mp, WCon{False{}, Word.zero(mp)}),
              True{},
              Equal.cong(Word(1n+mp), Bool,
                z => Arr.Arr.word_zero_from(0n, 1n+mp, z),
                WCon{False{}, Word.and(mp, t, Word.zero(mp))},
                WCon{False{}, Word.zero(mp)},
                Equal.cong(Word(mp), Word(1n+mp), z => WCon{False{}, z},
                  Word.and(mp, t, Word.zero(mp)), Word.zero(mp), e2)),
              Arr.Arr.word_zero_from_zero(1n+mp)))
    case 1n++kp 1n++mp:
      match w:
        case WCon{b, +t}:
          +e1 : {Word.and(1n+mp, WCon{b, t}, Arr.Arr.mask_word(1n+kp, 1n+mp))
                 == WCon{b, Word.and(mp, t, Arr.Arr.mask_word(kp, mp))}
                 : Word(1n+mp)} =
            Equal.cong(Bool, Word(1n+mp),
              z => WCon{z, Word.and(mp, t, Arr.Arr.mask_word(kp, mp))},
              Bool.and(b, True{}), b, Arr.Arr.bool_and_true_r(b))
          Equal.trans(Bool,
            Arr.Arr.word_zero_from(1n+kp, 1n+mp,
              Word.and(1n+mp, WCon{b, t}, Arr.Arr.mask_word(1n+kp, 1n+mp))),
            Arr.Arr.word_zero_from(1n+kp, 1n+mp,
              WCon{b, Word.and(mp, t, Arr.Arr.mask_word(kp, mp))}),
            True{},
            Equal.cong(Word(1n+mp), Bool,
              z => Arr.Arr.word_zero_from(1n+kp, 1n+mp, z),
              Word.and(1n+mp, WCon{b, t}, Arr.Arr.mask_word(1n+kp, 1n+mp)),
              WCon{b, Word.and(mp, t, Arr.Arr.mask_word(kp, mp))}, e1),
            EI.and_mask_zf(kp, mp, t))

# ---------------------------------------------------------------------------
# Adding a value whose low bits are zero
# ---------------------------------------------------------------------------

# A false second head leaves the first head and the tail addition.
def EI.add_head_false(+p: Nat, +xb: Bool, +xt: Word(p), +yt: Word(p)) ->
  {Word.add(1n+p, WCon{xb, xt}, WCon{False{}, yt})
   == WCon{xb, Word.add(p, xt, yt)} : Word(1n+p)}:
  match xb:
    case False{}:
      {==}
    case True{}:
      {==}

# The low bits of the sum are the low bits of the first operand.
def EI.bit_add_low(+k: Nat, +m: Nat, +x: Word(m), +y: Word(m), +j: Nat,
    +hj: {Nat.is_lt(j, k) == True{} : Bool},
    +hz: {EI.lz(k, m, y) == True{} : Bool}) ->
  {Arr.Arr.word_bit(j, m, Word.add(m, x, y)) == Arr.Arr.word_bit(j, m, x)
   : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {Arr.Arr.word_bit(j, m, Word.add(m, x, y)) == Arr.Arr.word_bit(j, m, x)
         : Bool},
        EI.contra(Nat.is_lt(j, 0n), hj, FT.FT.nat_lt_zero_false(j)))
    case 1n++kp:
      match m:
        case 0n:
          Equal.trans(Bool,
            Arr.Arr.word_bit(j, 0n, Word.add(0n, x, y)),
            False{},
            Arr.Arr.word_bit(j, 0n, x),
            EI.bit_nil(j, Word.add(0n, x, y)),
            Equal.sym(Bool, Arr.Arr.word_bit(j, 0n, x), False{},
              EI.bit_nil(j, x)))
        case 1n++mp:
          match x y:
            case WCon{xb, +xt} WCon{yb, +yt}:
              match j:
                case 0n:
                  +e1 : {Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt})
                         == Word.add(1n+mp, WCon{xb, xt}, WCon{False{}, yt})
                         : Word(1n+mp)} =
                    Equal.cong(Bool, Word(1n+mp),
                      z => Word.add(1n+mp, WCon{xb, xt}, WCon{z, yt}), yb,
                      False{},
                      Arr.Arr.bool_not_true(yb,
                        Logic.Proof.and_true_l(Bool.not(yb),
                          EI.lz(kp, mp, yt), hz)))
                  +e2 : {Word.add(1n+mp, WCon{xb, xt}, WCon{False{}, yt})
                         == WCon{xb, Word.add(mp, xt, yt)} : Word(1n+mp)} =
                    EI.add_head_false(mp, xb, xt, yt)
                  Equal.trans(Bool,
                    Arr.Arr.word_bit(0n, 1n+mp,
                      Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt})),
                    Arr.Arr.word_bit(0n, 1n+mp,
                      WCon{xb, Word.add(mp, xt, yt)}),
                    Arr.Arr.word_bit(0n, 1n+mp, WCon{xb, xt}),
                    Equal.cong(Word(1n+mp), Bool,
                      z => Arr.Arr.word_bit(0n, 1n+mp, z),
                      Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt}),
                      WCon{xb, Word.add(mp, xt, yt)},
                      Equal.trans(Word(1n+mp),
                        Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt}),
                        Word.add(1n+mp, WCon{xb, xt}, WCon{False{}, yt}),
                        WCon{xb, Word.add(mp, xt, yt)}, e1, e2)),
                    {==})
                case 1n++jp:
                  +e1 : {Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt})
                         == Word.add(1n+mp, WCon{xb, xt}, WCon{False{}, yt})
                         : Word(1n+mp)} =
                    Equal.cong(Bool, Word(1n+mp),
                      z => Word.add(1n+mp, WCon{xb, xt}, WCon{z, yt}), yb,
                      False{},
                      Arr.Arr.bool_not_true(yb,
                        Logic.Proof.and_true_l(Bool.not(yb),
                          EI.lz(kp, mp, yt), hz)))
                  +e2 : {Word.add(1n+mp, WCon{xb, xt}, WCon{False{}, yt})
                         == WCon{xb, Word.add(mp, xt, yt)} : Word(1n+mp)} =
                    EI.add_head_false(mp, xb, xt, yt)
                  Equal.trans(Bool,
                    Arr.Arr.word_bit(1n+jp, 1n+mp,
                      Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt})),
                    Arr.Arr.word_bit(1n+jp, 1n+mp,
                      WCon{xb, Word.add(mp, xt, yt)}),
                    Arr.Arr.word_bit(1n+jp, 1n+mp, WCon{xb, xt}),
                    Equal.cong(Word(1n+mp), Bool,
                      z => Arr.Arr.word_bit(1n+jp, 1n+mp, z),
                      Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt}),
                      WCon{xb, Word.add(mp, xt, yt)},
                      Equal.trans(Word(1n+mp),
                        Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt}),
                        Word.add(1n+mp, WCon{xb, xt}, WCon{False{}, yt}),
                        WCon{xb, Word.add(mp, xt, yt)}, e1, e2)),
                    EI.bit_add_low(kp, mp, xt, yt, jp, hj,
                      Logic.Proof.and_true_r(Bool.not(yb), EI.lz(kp, mp, yt),
                        hz)))

# The high bits of the sum are the high bits of the second operand.
def EI.bit_add_hi(+k: Nat, +m: Nat, +x: Word(m), +y: Word(m), +d: Nat,
    +hx: {Arr.Arr.word_zero_from(k, m, x) == True{} : Bool},
    +hz: {EI.lz(k, m, y) == True{} : Bool}) ->
  {Arr.Arr.word_bit(Nat.add(k, d), m, Word.add(m, x, y))
   == Arr.Arr.word_bit(Nat.add(k, d), m, y) : Bool}:
  match k:
    case 0n:
      +ex : {x == Word.zero(m) : Word(m)} = Arr.Arr.word_eq_zero(m, x, hx)
      +eadd : {Word.add(m, x, y) == Word.add(m, Word.zero(m), y) : Word(m)} =
        Equal.cong(Word(m), Word(m), z => Word.add(m, z, y), x, Word.zero(m), ex)
      +ez : {Word.add(m, Word.zero(m), y) == y : Word(m)} =
        FT.FT.word_adc_zero_l(m, y)
      +esum : {Word.add(m, x, y) == y : Word(m)} =
        Equal.trans(Word(m), Word.add(m, x, y), Word.add(m, Word.zero(m), y), y,
          eadd, ez)
      Equal.trans(Bool,
        Arr.Arr.word_bit(Nat.add(0n, d), m, Word.add(m, x, y)),
        Arr.Arr.word_bit(Nat.add(0n, d), m, y),
        Arr.Arr.word_bit(Nat.add(0n, d), m, y),
        Equal.cong(Word(m), Bool, z => Arr.Arr.word_bit(d, m, z),
          Word.add(m, x, y), y, esum),
        {==})
    case 1n++kp:
      match m:
        case 0n:
          Equal.trans(Bool,
            Arr.Arr.word_bit(Nat.add(1n+kp, d), 0n, Word.add(0n, x, y)),
            False{},
            Arr.Arr.word_bit(Nat.add(1n+kp, d), 0n, y),
            EI.bit_nil(Nat.add(1n+kp, d), Word.add(0n, x, y)),
            Equal.sym(Bool, Arr.Arr.word_bit(Nat.add(1n+kp, d), 0n, y), False{},
              EI.bit_nil(Nat.add(1n+kp, d), y)))
        case 1n++mp:
          match x y:
            case WCon{xb, +xt} WCon{yb, +yt}:
              +e1 : {Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt})
                     == Word.add(1n+mp, WCon{xb, xt}, WCon{False{}, yt})
                     : Word(1n+mp)} =
                Equal.cong(Bool, Word(1n+mp),
                  z => Word.add(1n+mp, WCon{xb, xt}, WCon{z, yt}), yb, False{},
                  Arr.Arr.bool_not_true(yb,
                    Logic.Proof.and_true_l(Bool.not(yb), EI.lz(kp, mp, yt), hz)))
              +e2 : {Word.add(1n+mp, WCon{xb, xt}, WCon{False{}, yt})
                     == WCon{xb, Word.add(mp, xt, yt)} : Word(1n+mp)} =
                EI.add_head_false(mp, xb, xt, yt)
              +esum : {Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt})
                       == WCon{xb, Word.add(mp, xt, yt)} : Word(1n+mp)} =
                Equal.trans(Word(1n+mp),
                  Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt}),
                  Word.add(1n+mp, WCon{xb, xt}, WCon{False{}, yt}),
                  WCon{xb, Word.add(mp, xt, yt)}, e1, e2)
              Equal.trans(Bool,
                Arr.Arr.word_bit(Nat.add(1n+kp, d), 1n+mp,
                  Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt})),
                Arr.Arr.word_bit(Nat.add(1n+kp, d), 1n+mp,
                  WCon{xb, Word.add(mp, xt, yt)}),
                Arr.Arr.word_bit(Nat.add(1n+kp, d), 1n+mp, WCon{xb, yt}),
                Equal.cong(Word(1n+mp), Bool,
                  z => Arr.Arr.word_bit(Nat.add(1n+kp, d), 1n+mp, z),
                  Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt}),
                  WCon{xb, Word.add(mp, xt, yt)}, esum),
                EI.bit_add_hi(kp, mp, xt, yt, d, hx,
                  Logic.Proof.and_true_r(Bool.not(yb), EI.lz(kp, mp, yt), hz)))
