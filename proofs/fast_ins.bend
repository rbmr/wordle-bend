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
import ./fast_glue.bend as FG
import ./fast_geo.bend as GL
import ./fast_view.bend as EV
import ./fast_wcopy.bend as WCP
import ../src/fast/ttw.bend as W
import ../src/fast/geo.bend as Geo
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

# Left shift by `k` positions.
def EI.wshl(k: Nat, +m: Nat, +w: Word(m)) -> Word(m):
  match k:
    case 0n:
      w
    case 1n++kp:
      Word.shl(m, EI.wshl(kp, m, w))

# Right shift by `k` positions.
def EI.wshr(k: Nat, +m: Nat, +w: Word(m)) -> Word(m):
  match k:
    case 0n:
      w
    case 1n++kp:
      EI.wshr(kp, m, Word.shr(m, w))

# `U32.shln` is the word-level iteration.
def EI.shln_wshl(+k: Nat, u: U32) ->
  {U32.shln(u, k) == U32{EI.wshl(k, 32n, Arr.Arr.u32_word(u))} : U32}:
  match k u:
    case 0n U32{+w}:
      {==}
    case 1n++kp U32{+w}:
      Equal.cong(U32, U32, x => U32.shl(x), U32.shln(U32{w}, kp),
        U32{EI.wshl(kp, 32n, w)}, EI.shln_wshl(kp, U32{w}))

# A right shift commutes with the iteration.
def EI.wshr_shr(+k: Nat, +m: Nat, +w: Word(m)) ->
  {Word.shr(m, EI.wshr(k, m, w)) == EI.wshr(k, m, Word.shr(m, w)) : Word(m)}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      EI.wshr_shr(kp, m, Word.shr(m, w))

# `U32.shrn` is the word-level iteration.
def EI.shrn_wshr(+k: Nat, u: U32) ->
  {U32.shrn(u, k) == U32{EI.wshr(k, 32n, Arr.Arr.u32_word(u))} : U32}:
  match k u:
    case 0n U32{+w}:
      {==}
    case 1n++kp U32{+w}:
      Equal.trans(U32, U32.shrn(U32{w}, 1n+kp),
        U32{Word.shr(32n, EI.wshr(kp, 32n, w))},
        U32{EI.wshr(1n+kp, 32n, w)},
        Equal.cong(U32, U32, x => U32.shr(x), U32.shrn(U32{w}, kp),
          U32{EI.wshr(kp, 32n, w)}, EI.shrn_wshr(kp, U32{w})),
        Equal.cong(Word(32n), U32, z => U32{z},
          Word.shr(32n, EI.wshr(kp, 32n, w)),
          EI.wshr(kp, 32n, Word.shr(32n, w)),
          EI.wshr_shr(kp, 32n, w)))

# Bit `k + j` of a left shift by `k` is bit `j` of the word.
def EI.bit_wshl(+k: Nat, +j: Nat, +m: Nat, +w: Word(m),
    +hj: {Nat.is_lt(Nat.add(k, j), m) == True{} : Bool}) ->
  {Arr.Arr.word_bit(Nat.add(k, j), m, EI.wshl(k, m, w))
   == Arr.Arr.word_bit(j, m, w) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      Equal.trans(Bool,
        Arr.Arr.word_bit(Nat.add(1n+kp, j), m, EI.wshl(1n+kp, m, w)),
        Arr.Arr.word_bit(Nat.add(kp, j), m, EI.wshl(kp, m, w)),
        Arr.Arr.word_bit(j, m, w),
        EI.bit_shl_succ(m, EI.wshl(kp, m, w), Nat.add(kp, j), hj),
        EI.bit_wshl(kp, j, m, w, EI.lt_succ_l(Nat.add(kp, j), m, hj)))

# Bit `i` of a left shift by more than `i` is the padding zero.
def EI.bit_wshl_low(+k: Nat, +i: Nat, +m: Nat, +w: Word(m),
    +hi: {Nat.is_lt(i, k) == True{} : Bool},
    +hm: {Nat.is_lt(1n+i, m) == True{} : Bool}) ->
  {Arr.Arr.word_bit(i, m, EI.wshl(k, m, w)) == False{} : Bool}:
  match k i:
    case 0n 0n:
      Empty.absurd(
        {Arr.Arr.word_bit(0n, m, EI.wshl(0n, m, w)) == False{} : Bool},
        EI.contra(Nat.is_lt(0n, 0n), hi, FT.FT.nat_lt_zero_false(0n)))
    case 0n 1n++ip:
      Empty.absurd(
        {Arr.Arr.word_bit(1n+ip, m, EI.wshl(0n, m, w)) == False{} : Bool},
        EI.contra(Nat.is_lt(1n+ip, 0n), hi, FT.FT.nat_lt_zero_false(1n+ip)))
    case 1n++kp 0n:
      EI.bit_shl0(m, EI.wshl(kp, m, w))
    case 1n++kp 1n++ip:
      Equal.trans(Bool,
        Arr.Arr.word_bit(1n+ip, m, EI.wshl(1n+kp, m, w)),
        Arr.Arr.word_bit(ip, m, EI.wshl(kp, m, w)),
        False{},
        EI.bit_shl_succ(m, EI.wshl(kp, m, w), ip,
          EI.lt_succ_l(1n+ip, m, hm)),
        EI.bit_wshl_low(kp, ip, m, w, hi, EI.lt_succ_l(1n+ip, m, hm)))

# Bit `j` of a right shift by `k` is bit `k + j` of the word.
def EI.bit_wshr(+k: Nat, +j: Nat, +m: Nat, +w: Word(m),
    +hj: {Nat.is_lt(Nat.add(k, j), m) == True{} : Bool}) ->
  {Arr.Arr.word_bit(j, m, EI.wshr(k, m, w))
   == Arr.Arr.word_bit(Nat.add(k, j), m, w) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      Equal.trans(Bool,
        Arr.Arr.word_bit(j, m, EI.wshr(1n+kp, m, w)),
        Arr.Arr.word_bit(Nat.add(kp, j), m, Word.shr(m, w)),
        Arr.Arr.word_bit(Nat.add(1n+kp, j), m, w),
        EI.bit_wshr(kp, j, m, Word.shr(m, w),
          EI.lt_succ_l(Nat.add(kp, j), m, hj)),
        EI.bit_shr(m, w, Nat.add(kp, j)))

# The same without an index bound: bits past the word are false on both sides.
def EI.bit_wshr_u(+k: Nat, +i: Nat, +m: Nat, +w: Word(m)) ->
  {Arr.Arr.word_bit(i, m, EI.wshr(k, m, w))
   == Arr.Arr.word_bit(Nat.add(k, i), m, w) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      Equal.trans(Bool,
        Arr.Arr.word_bit(i, m, EI.wshr(1n+kp, m, w)),
        Arr.Arr.word_bit(Nat.add(kp, i), m, Word.shr(m, w)),
        Arr.Arr.word_bit(Nat.add(1n+kp, i), m, w),
        EI.bit_wshr_u(kp, i, m, Word.shr(m, w)),
        EI.bit_shr(m, w, Nat.add(kp, i)))

# A bit at or past the word's length is false.
def EI.bit_oob(+i: Nat, +m: Nat, +w: Word(m),
    +h: {Nat.is_lt(i, m) == False{} : Bool}) ->
  {Arr.Arr.word_bit(i, m, w) == False{} : Bool}:
  match i m:
    case 0n 0n:
      {==}
    case 0n 1n++mp:
      Empty.absurd({Arr.Arr.word_bit(0n, 1n+mp, w) == False{} : Bool},
        Logic.Proof.true_ne_false(h))
    case 1n++ip 0n:
      {==}
    case 1n++ip 1n++mp:
      match w:
        case WCon{b, t}:
          EI.bit_oob(ip, mp, t, h)

# Bits past `k` positions of a right shift by `k` are the padding zeros.
def EI.bit_wshr_high(+k: Nat, +i: Nat, +m: Nat, +w: Word(m),
    +hi: {Nat.is_le(m, Nat.add(k, i)) == True{} : Bool}) ->
  {Arr.Arr.word_bit(i, m, EI.wshr(k, m, w)) == False{} : Bool}:
  +hlt : {Nat.is_lt(Nat.add(k, i), m) == False{} : Bool} =
    FT.FT.nat_lt_false_of_le(Nat.add(k, i), m, hi)
  +eb : {Arr.Arr.word_bit(i, m, EI.wshr(k, m, w))
         == Arr.Arr.word_bit(Nat.add(k, i), m, w) : Bool} =
    EI.bit_wshr_u(k, i, m, w)
  Equal.trans(Bool, Arr.Arr.word_bit(i, m, EI.wshr(k, m, w)),
    Arr.Arr.word_bit(Nat.add(k, i), m, w), False{}, eb,
    EI.bit_oob(Nat.add(k, i), m, w, hlt))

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

# Dropping the lowest required bit of a low-zero bound.
def EI.lz_pred(+k: Nat, +m: Nat, +w: Word(m),
    +h: {EI.lz(1n+k, m, w) == True{} : Bool}) ->
  {EI.lz(k, m, w) == True{} : Bool}:
  match k:
    case 0n:
      match m:
        case 0n:
          {==}
        case 1n++mp:
          {==}
    case 1n++kq:
      match m:
        case 0n:
          {==}
        case 1n++mp:
          match w:
            case WCon{b, +t}:
              Logic.Proof.and_intro(Bool.not(b), EI.lz(kq, mp, t),
                Logic.Proof.and_true_l(Bool.not(b), EI.lz(1n+kq, mp, t), h),
                EI.lz_pred(kq, mp, t,
                  Logic.Proof.and_true_r(Bool.not(b), EI.lz(1n+kq, mp, t), h)))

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

# ---------------------------------------------------------------------------
# The value of the low bits
# ---------------------------------------------------------------------------

# `to_nat` of a non-empty word in terms of its 0/1 head.
def EI.to_nat_con(+b: Bool, +p: Nat, +t: Word(p)) ->
  {Word.to_nat(1n+p, WCon{b, t})
   == Nat.add(FU.FU.b2n(b), Nat.double(Word.to_nat(p, t))) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# The number the low `k` bits of `w` name.
def EI.lowv(k: Nat, m: Nat, +w: Word(m)) -> Nat:
  match k m:
    case _ 0n:
      0n
    case 0n 1n++mp:
      0n
    case 1n++kp 1n++mp:
      match w:
        case WCon{b, t}:
          Nat.add(FU.FU.b2n(b), Nat.double(EI.lowv(kp, mp, t)))

# Truncating with the mask gives the value of the low bits.
def EI.to_nat_and_mask(+k: Nat, +m: Nat, +w: Word(m)) ->
  {Word.to_nat(m, Word.and(m, w, Arr.Arr.mask_word(k, m))) == EI.lowv(k, m, w)
   : Nat}:
  match k m:
    case _ 0n:
      match w:
        case WNil{}:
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
          Equal.trans(Nat,
            Word.to_nat(1n+mp,
              Word.and(1n+mp, WCon{b, t}, Arr.Arr.mask_word(0n, 1n+mp))),
            Word.to_nat(1n+mp, WCon{False{}, Word.zero(mp)}),
            0n,
            Equal.cong(Word(1n+mp), Nat, z => Word.to_nat(1n+mp, z),
              Word.and(1n+mp, WCon{b, t}, Arr.Arr.mask_word(0n, 1n+mp)),
              WCon{False{}, Word.zero(mp)},
              Equal.trans(Word(1n+mp),
                Word.and(1n+mp, WCon{b, t}, Arr.Arr.mask_word(0n, 1n+mp)),
                WCon{False{}, Word.and(mp, t, Word.zero(mp))},
                WCon{False{}, Word.zero(mp)}, e1,
                Equal.cong(Word(mp), Word(1n+mp), z => WCon{False{}, z},
                  Word.and(mp, t, Word.zero(mp)), Word.zero(mp), e2))),
            Equal.cong(Nat, Nat, z => Nat.double(z),
              Word.to_nat(mp, Word.zero(mp)), 0n, FT.FT.word_to_nat_zero(mp)))
    case 1n++kp 1n++mp:
      match w:
        case WCon{b, +t}:
          +e1 : {Word.and(1n+mp, WCon{b, t}, Arr.Arr.mask_word(1n+kp, 1n+mp))
                 == WCon{b, Word.and(mp, t, Arr.Arr.mask_word(kp, mp))}
                 : Word(1n+mp)} =
            Equal.cong(Bool, Word(1n+mp),
              z => WCon{z, Word.and(mp, t, Arr.Arr.mask_word(kp, mp))},
              Bool.and(b, True{}), b, Arr.Arr.bool_and_true_r(b))
          +ih : {Word.to_nat(mp, Word.and(mp, t, Arr.Arr.mask_word(kp, mp)))
                 == EI.lowv(kp, mp, t) : Nat} =
            EI.to_nat_and_mask(kp, mp, t)
          Equal.trans(Nat,
            Word.to_nat(1n+mp,
              Word.and(1n+mp, WCon{b, t}, Arr.Arr.mask_word(1n+kp, 1n+mp))),
            Word.to_nat(1n+mp, WCon{b, Word.and(mp, t, Arr.Arr.mask_word(kp, mp))}),
            Nat.add(FU.FU.b2n(b), Nat.double(EI.lowv(kp, mp, t))),
            Equal.cong(Word(1n+mp), Nat, z => Word.to_nat(1n+mp, z),
              Word.and(1n+mp, WCon{b, t}, Arr.Arr.mask_word(1n+kp, 1n+mp)),
              WCon{b, Word.and(mp, t, Arr.Arr.mask_word(kp, mp))}, e1),
            Equal.trans(Nat,
              Word.to_nat(1n+mp, WCon{b, Word.and(mp, t, Arr.Arr.mask_word(kp, mp))}),
              Nat.add(FU.FU.b2n(b),
                Nat.double(Word.to_nat(mp, Word.and(mp, t, Arr.Arr.mask_word(kp, mp))))),
              Nat.add(FU.FU.b2n(b), Nat.double(EI.lowv(kp, mp, t))),
              EI.to_nat_con(b, mp, Word.and(mp, t, Arr.Arr.mask_word(kp, mp))),
              Equal.cong(Nat, Nat, z => Nat.add(FU.FU.b2n(b), Nat.double(z)),
                Word.to_nat(mp, Word.and(mp, t, Arr.Arr.mask_word(kp, mp))),
                EI.lowv(kp, mp, t), ih)))

# Adding a value whose low `k` bits are zero leaves the low value alone.
def EI.lowv_add(+k: Nat, +m: Nat, +x: Word(m), +y: Word(m),
    +hz: {EI.lz(k, m, y) == True{} : Bool}) ->
  {EI.lowv(k, m, Word.add(m, x, y)) == EI.lowv(k, m, x) : Nat}:
  match k:
    case 0n:
      match m:
        case 0n:
          {==}
        case 1n++mp:
          {==}
    case 1n++kp:
      match m:
        case 0n:
          {==}
        case 1n++mp:
          match x y:
            case WCon{xb, +xt} WCon{yb, +yt}:
              +eyb : {yb == False{} : Bool} =
                Arr.Arr.bool_not_true(yb,
                  Logic.Proof.and_true_l(Bool.not(yb), EI.lz(kp, mp, yt), hz))
              +e1 : {Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt})
                     == Word.add(1n+mp, WCon{xb, xt}, WCon{False{}, yt})
                     : Word(1n+mp)} =
                Equal.cong(Bool, Word(1n+mp),
                  z => Word.add(1n+mp, WCon{xb, xt}, WCon{z, yt}), yb, False{},
                  eyb)
              +e2 : {Word.add(1n+mp, WCon{xb, xt}, WCon{False{}, yt})
                     == WCon{xb, Word.add(mp, xt, yt)} : Word(1n+mp)} =
                EI.add_head_false(mp, xb, xt, yt)
              +esum : {Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt})
                       == WCon{xb, Word.add(mp, xt, yt)} : Word(1n+mp)} =
                Equal.trans(Word(1n+mp),
                  Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt}),
                  Word.add(1n+mp, WCon{xb, xt}, WCon{False{}, yt}),
                  WCon{xb, Word.add(mp, xt, yt)}, e1, e2)
              +ih : {EI.lowv(kp, mp, Word.add(mp, xt, yt))
                     == EI.lowv(kp, mp, xt) : Nat} =
                EI.lowv_add(kp, mp, xt, yt,
                  Logic.Proof.and_true_r(Bool.not(yb), EI.lz(kp, mp, yt), hz))
              Equal.trans(Nat,
                EI.lowv(1n+kp, 1n+mp,
                  Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt})),
                EI.lowv(1n+kp, 1n+mp, WCon{xb, Word.add(mp, xt, yt)}),
                EI.lowv(1n+kp, 1n+mp, WCon{xb, xt}),
                Equal.cong(Word(1n+mp), Nat,
                  z => EI.lowv(1n+kp, 1n+mp, z),
                  Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt}),
                  WCon{xb, Word.add(mp, xt, yt)}, esum),
                Equal.trans(Nat,
                  EI.lowv(1n+kp, 1n+mp, WCon{xb, Word.add(mp, xt, yt)}),
                  Nat.add(FU.FU.b2n(xb),
                    Nat.double(EI.lowv(kp, mp, Word.add(mp, xt, yt)))),
                  EI.lowv(1n+kp, 1n+mp, WCon{xb, xt}),
                  {==},
                  Equal.trans(Nat,
                    Nat.add(FU.FU.b2n(xb),
                      Nat.double(EI.lowv(kp, mp, Word.add(mp, xt, yt)))),
                    Nat.add(FU.FU.b2n(xb), Nat.double(EI.lowv(kp, mp, xt))),
                    EI.lowv(1n+kp, 1n+mp, WCon{xb, xt}),
                    Equal.cong(Nat, Nat,
                      z => Nat.add(FU.FU.b2n(xb), Nat.double(z)),
                      EI.lowv(kp, mp, Word.add(mp, xt, yt)),
                      EI.lowv(kp, mp, xt), ih),
                    {==})))

# ---------------------------------------------------------------------------
# Shifting left keeps the low bits zero
# ---------------------------------------------------------------------------

# The shifted word keeps the low bits of the word it was built from.
def EI.shlput_lz(+p: Nat, +m: Nat, +b: Bool, +t: Word(m),
    +hz: {EI.lz(p, 1n+m, WCon{b, t}) == True{} : Bool}) ->
  {EI.lz(p, m, Word.shl.put(m, b, t)) == True{} : Bool}:
  match p:
    case 0n:
      match m:
        case 0n:
          {==}
        case 1n++mp:
          {==}
    case 1n++pp:
      match m:
        case 0n:
          {==}
        case 1n++mp:
          match t:
            case WCon{tb, +tt}:
              Logic.Proof.and_intro(Bool.not(b), EI.lz(pp, mp, Word.shl.put(mp, tb, tt)),
                Logic.Proof.and_true_l(Bool.not(b), EI.lz(pp, 1n+mp, WCon{tb, tt}),
                  hz),
                EI.shlput_lz(pp, mp, tb, tt,
                  Logic.Proof.and_true_r(Bool.not(b),
                    EI.lz(pp, 1n+mp, WCon{tb, tt}), hz)))

# The empty low-zero bound always holds.
def EI.lz0(+m: Nat, +w: Word(m)) -> {EI.lz(0n, m, w) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n++mp:
      {==}

# Shifting left grows a low-zero bound by one.
def EI.shl_lz(+p: Nat, +m: Nat, +y: Word(m),
    +hy: {EI.lz(p, m, y) == True{} : Bool}) ->
  {EI.lz(1n+p, m, Word.shl(m, y)) == True{} : Bool}:
  match p:
    case 0n:
      match m:
        case 0n:
          {==}
        case 1n++mp:
          match y:
            case WCon{yb, +yt}:
              EI.lz0(mp, Word.shl.put(mp, yb, yt))
    case 1n++pp:
      match m:
        case 0n:
          {==}
        case 1n++mp:
          match y:
            case WCon{yb, +yt}:
              EI.shlput_lz(1n+pp, mp, yb, yt, hy)

# A left shift by `k` has its low `k` bits false.
def EI.wshl_lz(+k: Nat, +m: Nat, +w: Word(m)) ->
  {EI.lz(k, m, EI.wshl(k, m, w)) == True{} : Bool}:
  match k:
    case 0n:
      match m:
        case 0n:
          {==}
        case 1n++mp:
          {==}
    case 1n++kp:
      match m:
        case 0n:
          {==}
        case 1n++mp:
          EI.shl_lz(kp, 1n+mp, EI.wshl(kp, 1n+mp, w),
            EI.wshl_lz(kp, 1n+mp, w))

# ---------------------------------------------------------------------------
# Multiplication by the one-bit exact flag and by 2^18
# ---------------------------------------------------------------------------

# Multiplying by zero from the left is zero.
def EI.mul_go_zero(+n: Nat, +m: Nat, +b: Word(n), +acc: Word(n)) ->
  {Word.mul.go(n, m, Word.zero(m), b, acc) == acc : Word(n)}:
  match m:
    case 0n:
      {==}
    case 1n++mp:
      EI.mul_go_zero(n, mp, Word.shl(n, b), acc)

def EI.mul_zero_left(+b: U32) -> {U32.mul(0, b) == 0 : U32}:
  match b:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z},
        Word.mul(32n, Word.zero(32n), w), Word.zero(32n),
        EI.mul_go_zero(32n, 32n, w, Word.zero(32n)))

def EI.mul_one_left(+b: U32) -> {U32.mul(1, b) == b : U32}:
  match b:
    case U32{w}:
      +eg : {Word.mul(32n, WCon{True{}, Word.zero(31n)}, w)
             == Word.add(32n, Word.zero(32n), w) : Word(32n)} =
        EI.mul_go_zero(32n, 31n, Word.shl(32n, w),
          Word.add(32n, Word.zero(32n), w))
      +ea : {Word.add(32n, Word.zero(32n), w) == w : Word(32n)} =
        FT.FT.word_adc_zero_l(32n, w)
      Equal.trans(U32, U32.mul(1, U32{w}),
        U32{Word.add(32n, Word.zero(32n), w)}, U32{w},
        Equal.cong(Word(32n), U32, z => U32{z},
          Word.mul(32n, WCon{True{}, Word.zero(31n)}, w),
          Word.add(32n, Word.zero(32n), w), eg),
        Equal.cong(Word(32n), U32, z => U32{z},
          Word.add(32n, Word.zero(32n), w), w, ea))

# The top bit of a wrapping difference, which `lt01` reads.
def EI.lt01_msb(+a: U32, +b: U32) -> Bool:
  FA.FA.msb(32n, False{}, Word.sub(32n, Arr.Arr.u32_word(a), Arr.Arr.u32_word(b)))

# `lt01` is the 0/1 encoding of that bit.
def EI.lt01_eq(+a: U32, +b: U32) ->
  {A.lt01(a, b) == FA.FA.b01(EI.lt01_msb(a, b)) : U32}:
  match a b:
    case U32{wa} U32{wb}:
      Equal.trans(U32, A.lt01(U32{wa}, U32{wb}),
        U32{WCon{FA.FA.msb(32n, False{}, Word.sub(32n, wa, wb)),
             Word.zero(31n)}},
        FA.FA.b01(FA.FA.msb(32n, False{}, Word.sub(32n, wa, wb))),
        FA.FA.shr31(Word.sub(32n, wa, wb)),
        FA.FA.bit01(FA.FA.msb(32n, False{}, Word.sub(32n, wa, wb))))


# ---------------------------------------------------------------------------
# The low 18 bits of a packed value
# ---------------------------------------------------------------------------

# The low-18-bit statement. `pw` is the word of the packed value and `bw` the
# word of the exact flag's product, whose low 18 bits are false.
def EI.pk_val_body(+rw: Word(32n), +nw: Word(32n), +beta: U32, +bw: Word(32n),
    +pw: Word(32n),
    +hzar: {Arr.Arr.word_zero_from(18n, 32n,
              Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n))) == True{} : Bool},
    +hlz: {EI.lz(18n, 32n, bw) == True{} : Bool},
    +epack: {E.pack_val(U32{rw}, beta, U32{nw}) == U32{pw} : U32},
    +epw: {pw == Word.add(32n,
              Word.add(32n, Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)), bw),
              EI.wshl(19n, 32n, nw)) : Word(32n)}) ->
  {EP.EP.pk_val(E.pack_val(U32{rw}, beta, U32{nw}))
   == U32.to_nat(U32.and(U32{rw}, 262143)) : Nat}:
  +aw : Word(32n) = Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n))
  +cw : Word(32n) = EI.wshl(19n, 32n, nw)
  +hlzc : {EI.lz(18n, 32n, cw) == True{} : Bool} =
    EI.lz_pred(18n, 32n, EI.wshl(19n, 32n, nw), EI.wshl_lz(19n, 32n, nw))
  +e1 : {EP.EP.pk_val(E.pack_val(U32{rw}, beta, U32{nw}))
         == EI.lowv(18n, 32n, pw) : Nat} =
    Equal.trans(Nat, EP.EP.pk_val(E.pack_val(U32{rw}, beta, U32{nw})),
      U32.to_nat(U32.and(U32{pw}, 262143)),
      EI.lowv(18n, 32n, pw),
      Equal.cong(U32, Nat, z => U32.to_nat(U32.and(z, 262143)),
        E.pack_val(U32{rw}, beta, U32{nw}), U32{pw}, epack),
      EI.to_nat_and_mask(18n, 32n, pw))
  +e2 : {EI.lowv(18n, 32n, pw)
         == EI.lowv(18n, 32n, Word.add(32n, Word.add(32n, aw, bw), cw)) : Nat} =
    Equal.cong(Word(32n), Nat, z => EI.lowv(18n, 32n, z), pw,
      Word.add(32n, Word.add(32n, aw, bw), cw), epw)
  +e3 : {EI.lowv(18n, 32n, Word.add(32n, Word.add(32n, aw, bw), cw))
         == EI.lowv(18n, 32n, Word.add(32n, aw, bw)) : Nat} =
    EI.lowv_add(18n, 32n, Word.add(32n, aw, bw), cw, hlzc)
  +e4 : {EI.lowv(18n, 32n, Word.add(32n, aw, bw))
         == EI.lowv(18n, 32n, aw) : Nat} =
    EI.lowv_add(18n, 32n, aw, bw, hlz)
  +e41 : {U32.and(U32{aw}, 262143) == U32{aw} : U32} =
    Arr.Arr.u32_and_mask(18n, U32{aw}, hzar)
  +e42 : {Word.and(32n, aw, Arr.Arr.mask_word(18n, 32n)) == aw : Word(32n)} =
    Equal.cong(U32, Word(32n), z => Arr.Arr.u32_word(z),
      U32.and(U32{aw}, 262143), U32{aw}, e41)
  +e43 : {EI.lowv(18n, 32n, aw)
          == Word.to_nat(32n, Word.and(32n, aw, Arr.Arr.mask_word(18n, 32n)))
          : Nat} =
    Equal.sym(Nat, Word.to_nat(32n,
        Word.and(32n, aw, Arr.Arr.mask_word(18n, 32n))), EI.lowv(18n, 32n, aw),
      EI.to_nat_and_mask(18n, 32n, aw))
  +e5 : {EI.lowv(18n, 32n, aw)
         == U32.to_nat(U32.and(U32{rw}, 262143)) : Nat} =
    Equal.trans(Nat, EI.lowv(18n, 32n, aw),
      Word.to_nat(32n, Word.and(32n, aw, Arr.Arr.mask_word(18n, 32n))),
      U32.to_nat(U32.and(U32{rw}, 262143)),
      e43,
      Equal.trans(Nat,
        Word.to_nat(32n, Word.and(32n, aw, Arr.Arr.mask_word(18n, 32n))),
        Word.to_nat(32n, aw),
        U32.to_nat(U32.and(U32{rw}, 262143)),
        Equal.cong(Word(32n), Nat, z => Word.to_nat(32n, z),
          Word.and(32n, aw, Arr.Arr.mask_word(18n, 32n)), aw, e42),
        {==}))
  +e6 : {EI.lowv(18n, 32n, pw)
         == EI.lowv(18n, 32n, Word.add(32n, Word.add(32n, aw, bw), cw)) : Nat} =
    e2
  +e7 : {EI.lowv(18n, 32n, Word.add(32n, Word.add(32n, aw, bw), cw))
         == EI.lowv(18n, 32n, Word.add(32n, aw, bw)) : Nat} =
    e3
  +e8 : {EI.lowv(18n, 32n, Word.add(32n, Word.add(32n, aw, bw), cw))
         == EI.lowv(18n, 32n, aw) : Nat} =
    Equal.trans(Nat, EI.lowv(18n, 32n, Word.add(32n, Word.add(32n, aw, bw), cw)),
      EI.lowv(18n, 32n, Word.add(32n, aw, bw)), EI.lowv(18n, 32n, aw), e7, e4)
  Equal.trans(Nat, EP.EP.pk_val(E.pack_val(U32{rw}, beta, U32{nw})),
    EI.lowv(18n, 32n, pw),
    U32.to_nat(U32.and(U32{rw}, 262143)),
    e1,
    Equal.trans(Nat, EI.lowv(18n, 32n, pw),
      EI.lowv(18n, 32n, Word.add(32n, Word.add(32n, aw, bw), cw)),
      U32.to_nat(U32.and(U32{rw}, 262143)),
      e6,
      Equal.trans(Nat,
        EI.lowv(18n, 32n, Word.add(32n, Word.add(32n, aw, bw), cw)),
        EI.lowv(18n, 32n, aw),
        U32.to_nat(U32.and(U32{rw}, 262143)), e8, e5)))

# The packed value's low 18 bits are the value's low 18 bits, so the value the
# lookup reads back is the one that was stored. The exact flag is `bv`.
def EI.pk_val_pack(+ret: U32, +beta: U32, +n: U32, +bv: Bool,
    +hbv: {A.lt01(ret, beta) == FA.FA.b01(bv) : U32}) ->
  {EP.EP.pk_val(E.pack_val(ret, beta, n)) == U32.to_nat(U32.and(ret, 262143))
   : Nat}:
  match ret:
    case U32{rw}:
      match n:
        case U32{nw}:
          match bv:
            case False{}:
              +hzar : {Arr.Arr.word_zero_from(18n, 32n,
                         Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)))
                       == True{} : Bool} =
                EI.and_mask_zf(18n, 32n, rw)
              +esh : {U32.shln(U32{nw}, 19n) == U32{EI.wshl(19n, 32n, nw)}
                      : U32} =
                EI.shln_wshl(19n, U32{nw})
              +eb : {U32.mul(A.lt01(U32{rw}, beta), 262144) == 0 : U32} =
                Equal.trans(U32,
                  U32.mul(A.lt01(U32{rw}, beta), 262144),
                  U32.mul(FA.FA.b01(False{}), 262144), 0,
                  Equal.cong(U32, U32, z => U32.mul(z, 262144),
                    A.lt01(U32{rw}, beta), FA.FA.b01(False{}), hbv),
                  EI.mul_zero_left(262144))
              +eA : {U32.add(U32.add(U32.and(U32{rw}, 262143),
                           U32.mul(A.lt01(U32{rw}, beta), 262144)),
                       U32.shln(U32{nw}, 19n))
                     == U32.add(U32.add(U32.and(U32{rw}, 262143), 0),
                          U32.shln(U32{nw}, 19n)) : U32} =
                Equal.cong(U32, U32,
                  z => U32.add(U32.add(U32.and(U32{rw}, 262143), z),
                    U32.shln(U32{nw}, 19n)),
                  U32.mul(A.lt01(U32{rw}, beta), 262144), 0, eb)
              +eC : {U32.add(U32.add(U32.and(U32{rw}, 262143), 0),
                       U32.shln(U32{nw}, 19n))
                     == U32.add(U32.add(U32.and(U32{rw}, 262143), 0),
                          U32{EI.wshl(19n, 32n, nw)}) : U32} =
                Equal.cong(U32, U32,
                  z => U32.add(U32.add(U32.and(U32{rw}, 262143), 0), z),
                  U32.shln(U32{nw}, 19n), U32{EI.wshl(19n, 32n, nw)}, esh)
              +eR : {U32.add(U32.add(U32.and(U32{rw}, 262143), 0),
                       U32{EI.wshl(19n, 32n, nw)})
                     == U32{Word.add(32n,
                          Word.add(32n,
                            Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)),
                            Word.zero(32n)), EI.wshl(19n, 32n, nw))}
                     : U32} =
                {==}
              +epack : {E.pack_val(U32{rw}, beta, U32{nw})
                        == U32{Word.add(32n,
                             Word.add(32n,
                               Word.and(32n, rw,
                                 Arr.Arr.mask_word(18n, 32n)),
                               Word.zero(32n)),
                             EI.wshl(19n, 32n, nw))} : U32} =
                Equal.trans(U32,
                  E.pack_val(U32{rw}, beta, U32{nw}),
                  U32.add(U32.add(U32.and(U32{rw}, 262143), 0),
                    U32.shln(U32{nw}, 19n)),
                  U32{Word.add(32n,
                    Word.add(32n,
                      Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)),
                      Word.zero(32n)), EI.wshl(19n, 32n, nw))},
                  eA,
                  Equal.trans(U32,
                    U32.add(U32.add(U32.and(U32{rw}, 262143), 0),
                      U32.shln(U32{nw}, 19n)),
                    U32.add(U32.add(U32.and(U32{rw}, 262143), 0),
                      U32{EI.wshl(19n, 32n, nw)}),
                    U32{Word.add(32n,
                      Word.add(32n,
                        Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)),
                        Word.zero(32n)), EI.wshl(19n, 32n, nw))}, eC, eR))
              EI.pk_val_body(rw, nw, beta, Word.zero(32n),
                Word.add(32n,
                  Word.add(32n, Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)),
                    Word.zero(32n)), EI.wshl(19n, 32n, nw)),
                hzar, EI.lz_zero(18n, 32n), epack, {==})
            case True{}:
              +hzar : {Arr.Arr.word_zero_from(18n, 32n,
                         Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)))
                       == True{} : Bool} =
                EI.and_mask_zf(18n, 32n, rw)
              +esh : {U32.shln(U32{nw}, 19n) == U32{EI.wshl(19n, 32n, nw)}
                      : U32} =
                EI.shln_wshl(19n, U32{nw})
              +eb : {U32.mul(A.lt01(U32{rw}, beta), 262144) == 262144 : U32} =
                Equal.trans(U32,
                  U32.mul(A.lt01(U32{rw}, beta), 262144),
                  U32.mul(FA.FA.b01(True{}), 262144), 262144,
                  Equal.cong(U32, U32, z => U32.mul(z, 262144),
                    A.lt01(U32{rw}, beta), FA.FA.b01(True{}), hbv),
                  EI.mul_one_left(262144))
              +eA : {U32.add(U32.add(U32.and(U32{rw}, 262143),
                           U32.mul(A.lt01(U32{rw}, beta), 262144)),
                       U32.shln(U32{nw}, 19n))
                     == U32.add(U32.add(U32.and(U32{rw}, 262143), 262144),
                          U32.shln(U32{nw}, 19n)) : U32} =
                Equal.cong(U32, U32,
                  z => U32.add(U32.add(U32.and(U32{rw}, 262143), z),
                    U32.shln(U32{nw}, 19n)),
                  U32.mul(A.lt01(U32{rw}, beta), 262144), 262144, eb)
              +eC : {U32.add(U32.add(U32.and(U32{rw}, 262143), 262144),
                       U32.shln(U32{nw}, 19n))
                     == U32.add(U32.add(U32.and(U32{rw}, 262143), 262144),
                          U32{EI.wshl(19n, 32n, nw)}) : U32} =
                Equal.cong(U32, U32,
                  z => U32.add(U32.add(U32.and(U32{rw}, 262143), 262144), z),
                  U32.shln(U32{nw}, 19n), U32{EI.wshl(19n, 32n, nw)}, esh)
              +eR : {U32.add(U32.add(U32.and(U32{rw}, 262143), 262144),
                       U32{EI.wshl(19n, 32n, nw)})
                     == U32{Word.add(32n,
                          Word.add(32n,
                            Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)),
                            Arr.Arr.pow2_word(18n, 32n)),
                          EI.wshl(19n, 32n, nw))}
                     : U32} =
                {==}
              +epack : {E.pack_val(U32{rw}, beta, U32{nw})
                        == U32{Word.add(32n,
                             Word.add(32n,
                               Word.and(32n, rw,
                                 Arr.Arr.mask_word(18n, 32n)),
                               Arr.Arr.pow2_word(18n, 32n)),
                             EI.wshl(19n, 32n, nw))} : U32} =
                Equal.trans(U32,
                  E.pack_val(U32{rw}, beta, U32{nw}),
                  U32.add(U32.add(U32.and(U32{rw}, 262143), 262144),
                    U32.shln(U32{nw}, 19n)),
                  U32{Word.add(32n,
                    Word.add(32n,
                      Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)),
                      Arr.Arr.pow2_word(18n, 32n)),
                    EI.wshl(19n, 32n, nw))},
                  eA,
                  Equal.trans(U32,
                    U32.add(U32.add(U32.and(U32{rw}, 262143), 262144),
                      U32.shln(U32{nw}, 19n)),
                    U32.add(U32.add(U32.and(U32{rw}, 262143), 262144),
                      U32{EI.wshl(19n, 32n, nw)}),
                    U32{Word.add(32n,
                      Word.add(32n,
                        Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)),
                        Arr.Arr.pow2_word(18n, 32n)),
                      EI.wshl(19n, 32n, nw))}, eC, eR))
              EI.pk_val_body(rw, nw, beta, Arr.Arr.pow2_word(18n, 32n),
                Word.add(32n,
                  Word.add(32n, Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)),
                    Arr.Arr.pow2_word(18n, 32n)), EI.wshl(19n, 32n, nw)),
                hzar, EI.pow2_lz(18n, 32n), epack, {==})

# The value stored in a packed cell is the value the lookup reads back.
def EI.pk_val_pack_low(+ret: U32, +beta: U32, +n: U32) ->
  {EP.EP.pk_val(E.pack_val(ret, beta, n)) == U32.to_nat(U32.and(ret, 262143))
   : Nat}:
  EI.pk_val_pack(ret, beta, n, EI.lt01_msb(ret, beta), EI.lt01_eq(ret, beta))

# ---------------------------------------------------------------------------
# The value of the power of two
# ---------------------------------------------------------------------------

# `to_nat` of `2^k` is `FT.pow2(k)`, for a position inside the word.
def EI.to_nat_pow2_word(+k: Nat, +m: Nat,
    +hk: {Nat.is_lt(k, m) == True{} : Bool}) ->
  {Word.to_nat(m, Arr.Arr.pow2_word(k, m)) == FT.FT.pow2(k) : Nat}:
  match k m:
    case _ 0n:
      Empty.absurd(
        {Word.to_nat(0n, Arr.Arr.pow2_word(k, 0n)) == FT.FT.pow2(k) : Nat},
        EI.contra(Nat.is_lt(k, 0n), hk, FT.FT.nat_lt_zero_false(k)))
    case 0n 1n++mp:
      Equal.trans(Nat,
        Word.to_nat(1n+mp, Arr.Arr.pow2_word(0n, 1n+mp)),
        Nat.add(1n, Nat.double(Word.to_nat(mp, Word.zero(mp)))),
        1n,
        {==},
        Equal.trans(Nat,
          Nat.add(1n, Nat.double(Word.to_nat(mp, Word.zero(mp)))),
          Nat.add(1n, Nat.double(0n)),
          1n,
          Equal.cong(Nat, Nat, z => Nat.add(1n, Nat.double(z)),
            Word.to_nat(mp, Word.zero(mp)), 0n, FT.FT.word_to_nat_zero(mp)),
          {==}))
    case 1n++kp 1n++mp:
      +ih : {Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp)) == FT.FT.pow2(kp)
             : Nat} =
        EI.to_nat_pow2_word(kp, mp, hk)
      +ed : {Nat.double(Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp)))
             == Nat.add(Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp)),
                 Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp))) : Nat} =
        FT.FT.double_eq_add(Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp)))
      Equal.trans(Nat,
        Word.to_nat(1n+mp, Arr.Arr.pow2_word(1n+kp, 1n+mp)),
        Nat.double(Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp))),
        FT.FT.pow2(1n+kp),
        {==},
        Equal.trans(Nat,
          Nat.double(Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp))),
          Nat.add(Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp)),
            Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp))),
          FT.FT.pow2(1n+kp),
          ed,
          Equal.cong(Nat, Nat, z => Nat.add(z, z),
            Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp)), FT.FT.pow2(kp), ih)))

def EI.to_nat_pow2_u32(+k: Nat, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}) ->
  {U32.to_nat(Arr.Arr.pow2_u32(k)) == FT.FT.pow2(k) : Nat}:
  EI.to_nat_pow2_word(k, 32n, hk)

# The masked word is below the power of two.
def EI.and_mask_lt_pow2(+k: Nat, +x: U32,
    +hk: {Nat.is_lt(k, 32n) == True{} : Bool}) ->
  {U32.is_lt(U32.and(x, U32.sub(Arr.Arr.pow2_u32(k), 1)), Arr.Arr.pow2_u32(k))
   == True{} : Bool}:
  match x:
    case U32{xw}:
      +esub : {U32.sub(Arr.Arr.pow2_u32(k), 1) == U32{Arr.Arr.mask_word(k, 32n)}
              : U32} =
        Equal.cong(Word(32n), U32, z => U32{z},
          Word.sub(32n, Arr.Arr.pow2_word(k, 32n), Arr.Arr.pow2_word(0n, 32n)),
          Arr.Arr.mask_word(k, 32n), Arr.Arr.word_sub_pow2_one(k, 32n))
      +hzf : {Arr.Arr.word_zero_from(k, 32n,
                Word.and(32n, xw, Arr.Arr.mask_word(k, 32n))) == True{} : Bool} =
        EI.and_mask_zf(k, 32n, xw)
      +hlt : {Nat.is_lt(
                U32.to_nat(U32{Word.and(32n, xw, Arr.Arr.mask_word(k, 32n))}),
                FT.FT.pow2(k)) == True{} : Bool} =
        FT.FT.u32_to_nat_zero_from(k,
          U32{Word.and(32n, xw, Arr.Arr.mask_word(k, 32n))}, hzf)
      Equal.trans(Bool,
        U32.is_lt(U32.and(U32{xw}, U32.sub(Arr.Arr.pow2_u32(k), 1)),
          Arr.Arr.pow2_u32(k)),
        U32.is_lt(U32.and(U32{xw}, U32{Arr.Arr.mask_word(k, 32n)}),
          Arr.Arr.pow2_u32(k)),
        True{},
        Equal.cong(U32, Bool,
          z => U32.is_lt(U32.and(U32{xw}, z), Arr.Arr.pow2_u32(k)),
          U32.sub(Arr.Arr.pow2_u32(k), 1), U32{Arr.Arr.mask_word(k, 32n)},
          esub),
        Equal.trans(Bool,
          U32.is_lt(U32.and(U32{xw}, U32{Arr.Arr.mask_word(k, 32n)}),
            Arr.Arr.pow2_u32(k)),
          Nat.is_lt(
            U32.to_nat(U32{Word.and(32n, xw, Arr.Arr.mask_word(k, 32n))}),
            U32.to_nat(Arr.Arr.pow2_u32(k))),
          True{},
          FU.FU.u32_is_lt_nat(
            U32.and(U32{xw}, U32{Arr.Arr.mask_word(k, 32n)}),
            Arr.Arr.pow2_u32(k)),
          Equal.trans(Bool,
            Nat.is_lt(
              U32.to_nat(U32{Word.and(32n, xw, Arr.Arr.mask_word(k, 32n))}),
              U32.to_nat(Arr.Arr.pow2_u32(k))),
            Nat.is_lt(
              U32.to_nat(U32{Word.and(32n, xw, Arr.Arr.mask_word(k, 32n))}),
              FT.FT.pow2(k)),
            True{},
            Equal.cong(Nat, Bool,
              z => Nat.is_lt(
                U32.to_nat(U32{Word.and(32n, xw, Arr.Arr.mask_word(k, 32n))}),
                z),
              U32.to_nat(Arr.Arr.pow2_u32(k)), FT.FT.pow2(k),
              EI.to_nat_pow2_u32(k, hk)),
            hlt)))

# ---------------------------------------------------------------------------
# The insert keeps the table invariant
# ---------------------------------------------------------------------------
#
# A slot's run is the witness arena cells from its witness cell on: `n` ids and
# the hint cell after them. The insert appends to the arena at the cursor, so an
# entry keeps its run below the cursor. The keys play no part in what a slot
# claims, so this is the whole geometric side of the insert.

# The run and hint cell of one slot lie below the cursor, the run starts at or
# above the arena's first cell, and the cursor is inside the arena.
def EI.WitSlot(+a: EV.EV.Tr, -s: U32, -woff: U32, -wsz: U32, -cur: Nat) -> Type:
  @hw: {U32.is_eq(EP.EP.rd(a, U32.add(s, 3)), 0) == False{} : Bool} ->
  {Nat.is_le(Nat.add(Nat.add(
       U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3)))),
       EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2)))), 1n),
     Nat.add(U32.to_nat(woff), cur)) == True{} : Bool}
  & {Nat.is_le(cur, U32.to_nat(wsz)) == True{} : Bool}
  & {Nat.is_le(U32.to_nat(woff),
       U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3)))))
     == True{} : Bool}

# Every slot of every bucket keeps its run below the cursor.
def EI.WitBelow(+a: EV.EV.Tr, -c: U32, -gg: U32, -cur: Nat) -> Type:
  @b: U32 -> {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool} ->
    EI.WitSlot(a, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg), Geo.wit_size(c),
      cur)
    & EI.WitSlot(a, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg),
        Geo.wit_size(c), cur)

# The table invariant: every slot keeps its claim and every run stays below the
# cursor.
def EI.Inv(+a: EV.EV.Tr, -c: U32, -gg: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>, -cur: Nat) -> Type:
  EP.EP.TTOk(a, c, gg, G, C) & EI.WitBelow(a, c, gg, cur)

# ---------------------------------------------------------------------------
# The slot cell ranges
# ---------------------------------------------------------------------------

# With the bucket count at `2^20`, the masked bucket index is a bucket number
# and the table cell it names is the bucket's first cell.
def EI.bucket_mask(+c: U32, +gg: U32, +x: U32,
    +h: {Geo.ttb(c) == 1048576 : U32},
    +hk: {Nat.is_lt(20n, 32n) == True{} : Bool}) ->
  Arr.Arr.DPair<{U32.is_lt(U32.and(x, U32.sub(Geo.ttb(c), 1)), Geo.ttb(c))
                 == True{} : Bool},
    {U32.add(Geo.off_tt(c, gg),
       U32.mul(U32.and(x, U32.sub(Geo.ttb(c), 1)), 8))
     == EP.EP.bucket(c, gg, U32.and(x, U32.sub(Geo.ttb(c), 1))) : U32}>:
  +hlt : {U32.is_lt(U32.and(x, U32.sub(Geo.ttb(c), 1)), Geo.ttb(c))
          == True{} : Bool} =
    Equal.trans(Bool,
      U32.is_lt(U32.and(x, U32.sub(Geo.ttb(c), 1)), Geo.ttb(c)),
      U32.is_lt(U32.and(x, U32.sub(Arr.Arr.pow2_u32(20n), 1)),
        Arr.Arr.pow2_u32(20n)),
      True{},
      Equal.cong(U32, Bool,
        z => U32.is_lt(U32.and(x, U32.sub(z, 1)), z),
        Geo.ttb(c), Arr.Arr.pow2_u32(20n), h),
      EI.and_mask_lt_pow2(20n, x, hk))
  Arr.DPair{hlt, {==}}

def EI.bucket_mask22(+c: U32, +gg: U32, +x: U32,
    +h: {Geo.ttb(c) == 4194304 : U32},
    +hk: {Nat.is_lt(22n, 32n) == True{} : Bool}) ->
  Arr.Arr.DPair<{U32.is_lt(U32.and(x, U32.sub(Geo.ttb(c), 1)), Geo.ttb(c))
                 == True{} : Bool},
    {U32.add(Geo.off_tt(c, gg),
       U32.mul(U32.and(x, U32.sub(Geo.ttb(c), 1)), 8))
     == EP.EP.bucket(c, gg, U32.and(x, U32.sub(Geo.ttb(c), 1))) : U32}>:
  +hlt : {U32.is_lt(U32.and(x, U32.sub(Geo.ttb(c), 1)), Geo.ttb(c))
          == True{} : Bool} =
    Equal.trans(Bool,
      U32.is_lt(U32.and(x, U32.sub(Geo.ttb(c), 1)), Geo.ttb(c)),
      U32.is_lt(U32.and(x, U32.sub(Arr.Arr.pow2_u32(22n), 1)),
        Arr.Arr.pow2_u32(22n)),
      True{},
      Equal.cong(U32, Bool,
        z => U32.is_lt(U32.and(x, U32.sub(z, 1)), z),
        Geo.ttb(c), Arr.Arr.pow2_u32(22n), h),
      EI.and_mask_lt_pow2(22n, x, hk))
  Arr.DPair{hlt, {==}}

# ---------------------------------------------------------------------------
# Doubling a number `k` times
# ---------------------------------------------------------------------------
#
# `dbln(k, x)` is `x * 2^k` written as `k` doublings, which avoids the
# multiplication lemmas. The packed value keeps the set size at bit 19, so the
# size read back is the number of doublings undone.

def EI.dbln(k: Nat, x: Nat) -> Nat:
  match k:
    case 0n:
      x
    case 1n+kp:
      Nat.double(EI.dbln(kp, x))

def EI.dbln_zero(+k: Nat) -> {EI.dbln(k, 0n) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      Equal.trans(Nat, Nat.double(EI.dbln(kp, 0n)), Nat.double(0n), 0n,
        Equal.cong(Nat, Nat, z => Nat.double(z), EI.dbln(kp, 0n), 0n,
          EI.dbln_zero(kp)),
        {==})

# Doubling `k` times distributes over addition.
def EI.dbln_add(+k: Nat, +x: Nat, +y: Nat) ->
  {EI.dbln(k, Nat.add(x, y))
   == Nat.add(EI.dbln(k, x), EI.dbln(k, y)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      Equal.trans(Nat, EI.dbln(1n+kp, Nat.add(x, y)),
        Nat.double(Nat.add(EI.dbln(kp, x), EI.dbln(kp, y))),
        Nat.add(EI.dbln(1n+kp, x), EI.dbln(1n+kp, y)),
        Equal.cong(Nat, Nat, z => Nat.double(z), EI.dbln(kp, Nat.add(x, y)),
          Nat.add(EI.dbln(kp, x), EI.dbln(kp, y)), EI.dbln_add(kp, x, y)),
        FU.FU.double_add(EI.dbln(kp, x), EI.dbln(kp, y)))

# Doubling commutes with `k` doublings.
def EI.dbln_two(+k: Nat, +x: Nat) ->
  {EI.dbln(k, Nat.double(x)) == Nat.double(EI.dbln(k, x)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      Equal.trans(Nat, EI.dbln(1n+kp, Nat.double(x)),
        Nat.double(Nat.double(EI.dbln(kp, x))),
        Nat.double(EI.dbln(1n+kp, x)),
        Equal.cong(Nat, Nat, z => Nat.double(z), EI.dbln(kp, Nat.double(x)),
          Nat.double(EI.dbln(kp, x)), EI.dbln_two(kp, x)),
        {==})

# A value whose double is zero is zero.
def EI.double_zero_r(+x: Nat, +h: {Nat.double(x) == 0n : Nat}) ->
  {x == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+xp:
      Empty.absurd({1n+xp == 0n : Nat},
        NatProof.NatPrf.zero_ne_succ(1n+Nat.double(xp),
          Equal.sym(Nat, Nat.double(1n+xp), 0n, h)))

# `2 + a` is the double of a successor.
def EI.double_succ(+x: Nat) ->
  {Nat.double(1n+x) == Nat.add(2n, Nat.double(x)) : Nat}:
  {==}

# `1 + (1 + a) == 1 + (1 + b)` gives `a == b`.
def EI.pred_succ2(+a: Nat, +b: Nat,
    +h: {Nat.add(2n, a) == Nat.add(2n, b) : Nat}) -> {a == b : Nat}:
  NatProof.NatPrf.pred_succ(a, b,
    NatProof.NatPrf.pred_succ(Nat.add(1n, a), Nat.add(1n, b), h))

# A value that vanishes when doubled `k` times is zero.
def EI.dbln_zero_r(+k: Nat, +x: Nat,
    +h: {EI.dbln(k, x) == 0n : Nat}) -> {x == 0n : Nat}:
  match k:
    case 0n:
      h
    case 1n+kp:
      EI.dbln_zero_r(kp, x, EI.double_zero_r(EI.dbln(kp, x), h))

# Doubling is injective.
def EI.double_inj(+x: Nat, +y: Nat,
    +h: {Nat.double(x) == Nat.double(y) : Nat}) -> {x == y : Nat}:
  match x:
    case 0n:
      +hy : {Nat.double(y) == 0n : Nat} =
        Equal.sym(Nat, 0n, Nat.double(y), h)
      Equal.sym(Nat, y, 0n, EI.double_zero_r(y, hy))
    case 1n+xp:
      match y:
        case 0n:
          Empty.absurd({1n+xp == 0n : Nat},
            NatProof.NatPrf.zero_ne_succ(1n+Nat.double(xp),
              Equal.sym(Nat, Nat.double(1n+xp), 0n, h)))
        case 1n+yp:
          +hp : {Nat.add(2n, Nat.double(xp)) == Nat.add(2n, Nat.double(yp))
                 : Nat} =
            Equal.trans(Nat, Nat.add(2n, Nat.double(xp)), Nat.double(1n+xp),
              Nat.add(2n, Nat.double(yp)),
              Equal.sym(Nat, Nat.double(1n+xp), Nat.add(2n, Nat.double(xp)),
                EI.double_succ(xp)),
              Equal.trans(Nat, Nat.double(1n+xp), Nat.double(1n+yp),
                Nat.add(2n, Nat.double(yp)), h, EI.double_succ(yp)))
          +ht : {xp == yp : Nat} =
            EI.double_inj(xp, yp, EI.pred_succ2(Nat.double(xp), Nat.double(yp),
              hp))
          Equal.cong(Nat, Nat, z => 1n+z, xp, yp, ht)

# Adding `a` to both sides is injective.
def EI.add_cancel_l(a: Nat, +b: Nat, +c: Nat,
    +h: {Nat.add(a, b) == Nat.add(a, c) : Nat}) -> {b == c : Nat}:
  match a:
    case 0n:
      h
    case 1n++ap:
      EI.add_cancel_l(ap, b, c, NatProof.NatPrf.pred_succ(Nat.add(ap, b),
        Nat.add(ap, c), h))

# `dbln` is injective.
def EI.dbln_inj(+k: Nat, +x: Nat, +y: Nat,
    +h: {EI.dbln(k, x) == EI.dbln(k, y) : Nat}) -> {x == y : Nat}:
  match k:
    case 0n:
      h
    case 1n+kp:
      EI.dbln_inj(kp, x, y, EI.double_inj(EI.dbln(kp, x), EI.dbln(kp, y), h))

# ---------------------------------------------------------------------------
# The low bits of a word and the value they name
# ---------------------------------------------------------------------------

def EI.lowv_zero(+m: Nat, +w: Word(m)) -> {EI.lowv(0n, m, w) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n++mp:
      {==}

# The low bits of a word of that length are the whole value.
def EI.lowv_full(+m: Nat, +w: Word(m)) ->
  {EI.lowv(m, m, w) == Word.to_nat(m, w) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n++mp:
      match w:
        case WCon{b, +t}:
          match b:
            case False{}:
              Equal.trans(Nat,
                EI.lowv(1n+mp, 1n+mp, WCon{False{}, t}),
                Nat.double(EI.lowv(mp, mp, t)),
                Word.to_nat(1n+mp, WCon{False{}, t}),
                {==},
                Equal.trans(Nat, Nat.double(EI.lowv(mp, mp, t)),
                  Nat.double(Word.to_nat(mp, t)),
                  Word.to_nat(1n+mp, WCon{False{}, t}),
                  Equal.cong(Nat, Nat, z => Nat.double(z), EI.lowv(mp, mp, t),
                    Word.to_nat(mp, t), EI.lowv_full(mp, t)),
                  {==}))
            case True{}:
              Equal.trans(Nat,
                EI.lowv(1n+mp, 1n+mp, WCon{True{}, t}),
                1n+Nat.double(EI.lowv(mp, mp, t)),
                Word.to_nat(1n+mp, WCon{True{}, t}),
                {==},
                Equal.trans(Nat, 1n+Nat.double(EI.lowv(mp, mp, t)),
                  1n+Nat.double(Word.to_nat(mp, t)),
                  Word.to_nat(1n+mp, WCon{True{}, t}),
                  Equal.cong(Nat, Nat, z => 1n+Nat.double(z),
                    EI.lowv(mp, mp, t), Word.to_nat(mp, t),
                    EI.lowv_full(mp, t)),
                  {==}))

# A word with a false bit appended at the top names the same number.
def EI.pad_val(+m: Nat, +w: Word(m)) ->
  {Word.to_nat(1n+m, Word.shr.pad(m, w)) == Word.to_nat(m, w) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n++mp:
      match w:
        case WCon{b, +t}:
          match b:
            case False{}:
              Equal.trans(Nat, Word.to_nat(1n+(1n+mp),
                  Word.shr.pad(1n+mp, WCon{False{}, t})),
                Nat.double(Word.to_nat(1n+mp, Word.shr.pad(mp, t))),
                Nat.double(Word.to_nat(mp, t)),
                {==},
                Equal.cong(Nat, Nat, z => Nat.double(z),
                  Word.to_nat(1n+mp, Word.shr.pad(mp, t)),
                  Word.to_nat(mp, t), EI.pad_val(mp, t)))
            case True{}:
              Equal.trans(Nat, Word.to_nat(1n+(1n+mp),
                  Word.shr.pad(1n+mp, WCon{True{}, t})),
                1n+Nat.double(Word.to_nat(1n+mp, Word.shr.pad(mp, t))),
                1n+Nat.double(Word.to_nat(mp, t)),
                {==},
                Equal.cong(Nat, Nat, z => 1n+Nat.double(z),
                  Word.to_nat(1n+mp, Word.shr.pad(mp, t)),
                  Word.to_nat(mp, t), EI.pad_val(mp, t)))

# A zero bound on the empty word is vacuous.
def EI.zf_nil(+k: Nat, +w: Word(0n)) ->
  {Arr.Arr.word_zero_from(k, 0n, w) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      {==}

# A zero bound survives appending a false bit at the top.
def EI.pad_zero_from(+k: Nat, +m: Nat, +w: Word(m),
    +hz: {Arr.Arr.word_zero_from(k, m, w) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(k, 1n+m, Word.shr.pad(m, w)) == True{} : Bool}:
  match k:
    case 0n:
      match m:
        case 0n:
          {==}
        case 1n++mp:
          match w:
            case WCon{b, +t}:
              Logic.Proof.and_intro(Bool.not(b),
                Arr.Arr.word_zero_from(0n, 1n+mp, Word.shr.pad(mp, t)),
                Logic.Proof.and_true_l(Bool.not(b),
                  Arr.Arr.word_zero_from(0n, mp, t), hz),
                EI.pad_zero_from(0n, mp, t,
                  Logic.Proof.and_true_r(Bool.not(b),
                    Arr.Arr.word_zero_from(0n, mp, t), hz)))
    case 1n++kp:
      match m:
        case 0n:
          EI.zf_nil(kp, w)
        case 1n++mp:
          match w:
            case WCon{b, +t}:
              EI.pad_zero_from(kp, mp, t, hz)

# A word names the number of the low bits plus the doubling of the rest.
def EI.to_nat_head_step(+m: Nat, +w: Word(1n+m)) ->
  {Word.to_nat(1n+m, w)
   == Nat.add(FU.FU.b2n(Arr.Arr.word_bit(0n, 1n+m, w)),
        Nat.double(Word.to_nat(1n+m, Word.shr(1n+m, w)))) : Nat}:
  match w:
    case WCon{b, +t}:
      match b:
        case False{}:
          Equal.trans(Nat, Word.to_nat(1n+m, WCon{False{}, t}),
            Nat.double(Word.to_nat(1n+m, Word.shr(1n+m, WCon{False{}, t}))),
            Nat.add(FU.FU.b2n(Arr.Arr.word_bit(0n, 1n+m, WCon{False{}, t})),
              Nat.double(Word.to_nat(1n+m,
                Word.shr(1n+m, WCon{False{}, t})))),
            Equal.trans(Nat, Word.to_nat(1n+m, WCon{False{}, t}),
              Nat.double(Word.to_nat(m, t)),
              Nat.double(Word.to_nat(1n+m,
                Word.shr(1n+m, WCon{False{}, t}))),
              {==},
              Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(m, t),
                Word.to_nat(1n+m, Word.shr(1n+m, WCon{False{}, t})),
                Equal.sym(Nat, Word.to_nat(1n+m,
                    Word.shr(1n+m, WCon{False{}, t})), Word.to_nat(m, t),
                  EI.pad_val(m, t)))),
            {==})
        case True{}:
          Equal.trans(Nat, Word.to_nat(1n+m, WCon{True{}, t}),
            1n+Nat.double(Word.to_nat(1n+m,
              Word.shr(1n+m, WCon{True{}, t}))),
            Nat.add(FU.FU.b2n(Arr.Arr.word_bit(0n, 1n+m, WCon{True{}, t})),
              Nat.double(Word.to_nat(1n+m,
                Word.shr(1n+m, WCon{True{}, t})))),
            Equal.trans(Nat, Word.to_nat(1n+m, WCon{True{}, t}),
              1n+Nat.double(Word.to_nat(m, t)),
              1n+Nat.double(Word.to_nat(1n+m,
                Word.shr(1n+m, WCon{True{}, t}))),
              {==},
              Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(m, t),
                Word.to_nat(1n+m, Word.shr(1n+m, WCon{True{}, t})),
                Equal.sym(Nat, Word.to_nat(1n+m,
                    Word.shr(1n+m, WCon{True{}, t})), Word.to_nat(m, t),
                  EI.pad_val(m, t)))),
            {==})

# Shifting a bit in leaves the low bits as the head followed by the tail's.
def EI.lowv_put(+i: Nat, +mp: Nat, +c: Bool, +t: Word(mp),
    +hi: {Nat.is_le(i, mp) == True{} : Bool}) ->
  {EI.lowv(i, mp, Word.shl.put(mp, c, t)) == EI.lowv(i, 1n+mp, WCon{c, t})
   : Nat}:
  match i:
    case 0n:
      match mp:
        case 0n:
          {==}
        case 1n++mp:
          {==}
    case 1n++ip:
      match mp:
        case 0n:
          Empty.absurd(
            {EI.lowv(1n+ip, 0n, Word.shl.put(0n, c, t))
             == EI.lowv(1n+ip, 1n, WCon{c, t}) : Nat},
            Logic.Proof.false_ne_true(hi))
        case 1n++mp:
          match t:
            case WCon{tb, +tt}:
              Equal.cong(Nat, Nat,
                z => Nat.add(FU.FU.b2n(c), Nat.double(z)),
                EI.lowv(ip, mp, Word.shl.put(mp, tb, tt)),
                EI.lowv(ip, 1n+mp, WCon{tb, tt}),
                EI.lowv_put(ip, mp, tb, tt, hi))

# A left shift doubles the value of the low bits it keeps.
def EI.lowv_shl(+i: Nat, +mp: Nat, +y: Word(1n+mp),
    +hi: {Nat.is_le(1n+i, 1n+mp) == True{} : Bool}) ->
  {EI.lowv(1n+i, 1n+mp, Word.shl(1n+mp, y))
   == Nat.double(EI.lowv(i, 1n+mp, y)) : Nat}:
  match y:
    case WCon{hy, +ty}:
      Equal.trans(Nat,
        EI.lowv(1n+i, 1n+mp, Word.shl(1n+mp, WCon{hy, ty})),
        Nat.double(EI.lowv(i, mp, Word.shl.put(mp, hy, ty))),
        Nat.double(EI.lowv(i, 1n+mp, WCon{hy, ty})),
        {==},
        Equal.cong(Nat, Nat, z => Nat.double(z),
          EI.lowv(i, mp, Word.shl.put(mp, hy, ty)),
          EI.lowv(i, 1n+mp, WCon{hy, ty}),
          EI.lowv_put(i, mp, hy, ty, hi)))

# The low bits grow by the bit at position `q`.
def EI.lowv_succ(+q: Nat, +m: Nat, +w: Word(m)) ->
  {EI.lowv(1n+q, m, w)
   == Nat.add(EI.lowv(q, m, w),
        EI.dbln(q, FU.FU.b2n(Arr.Arr.word_bit(q, m, w)))) : Nat}:
  match q:
    case 0n:
      match m:
        case 0n:
          {==}
        case 1n++mp:
          match w:
            case WCon{b, +t}:
              +ez : {EI.lowv(0n, mp, t) == 0n : Nat} = EI.lowv_zero(mp, t)
              Equal.trans(Nat,
                EI.lowv(1n, 1n+mp, WCon{b, t}),
                Nat.add(FU.FU.b2n(b), Nat.double(EI.lowv(0n, mp, t))),
                Nat.add(EI.lowv(0n, 1n+mp, WCon{b, t}),
                  EI.dbln(0n,
                    FU.FU.b2n(Arr.Arr.word_bit(0n, 1n+mp, WCon{b, t})))),
                {==},
                Equal.trans(Nat,
                  Nat.add(FU.FU.b2n(b), Nat.double(EI.lowv(0n, mp, t))),
                  Nat.add(FU.FU.b2n(b), Nat.double(0n)),
                  Nat.add(EI.lowv(0n, 1n+mp, WCon{b, t}),
                    EI.dbln(0n,
                      FU.FU.b2n(Arr.Arr.word_bit(0n, 1n+mp, WCon{b, t})))),
                  Equal.cong(Nat, Nat, z => Nat.add(FU.FU.b2n(b), Nat.double(z)),
                    EI.lowv(0n, mp, t), 0n, ez),
                  Equal.trans(Nat, Nat.add(FU.FU.b2n(b), Nat.double(0n)),
                    FU.FU.b2n(b),
                    Nat.add(EI.lowv(0n, 1n+mp, WCon{b, t}),
                      EI.dbln(0n,
                        FU.FU.b2n(Arr.Arr.word_bit(0n, 1n+mp, WCon{b, t})))),
                    NatProof.NatPrf.add_zero(FU.FU.b2n(b)), {==})))
    case 1n++qp:
      match m:
        case 0n:
          Equal.trans(Nat, EI.lowv(1n+(1n+qp), 0n, w), 0n,
            Nat.add(EI.lowv(1n+qp, 0n, w),
              EI.dbln(1n+qp,
                FU.FU.b2n(Arr.Arr.word_bit(1n+qp, 0n, w)))),
            {==},
            Equal.sym(Nat,
              Nat.add(EI.lowv(1n+qp, 0n, w),
                EI.dbln(1n+qp,
                  FU.FU.b2n(Arr.Arr.word_bit(1n+qp, 0n, w)))),
              0n,
              Equal.trans(Nat,
                Nat.add(EI.lowv(1n+qp, 0n, w),
                  EI.dbln(1n+qp,
                    FU.FU.b2n(Arr.Arr.word_bit(1n+qp, 0n, w)))),
                Nat.add(0n, 0n), 0n,
                Equal.cong(Nat, Nat, z => Nat.add(0n, z), EI.dbln(1n+qp, 0n),
                  0n, EI.dbln_zero(1n+qp)),
                {==})))
        case 1n++mp:
          match w:
            case WCon{b, +t}:
              +ih : {EI.lowv(1n+qp, mp, t)
                     == Nat.add(EI.lowv(qp, mp, t),
                          EI.dbln(qp,
                            FU.FU.b2n(Arr.Arr.word_bit(qp, mp, t)))) : Nat} =
                EI.lowv_succ(qp, mp, t)
              Equal.trans(Nat,
                EI.lowv(1n+(1n+qp), 1n+mp, WCon{b, t}),
                Nat.add(FU.FU.b2n(b), Nat.double(EI.lowv(1n+qp, mp, t))),
                Nat.add(EI.lowv(1n+qp, 1n+mp, WCon{b, t}),
                  EI.dbln(1n+qp,
                    FU.FU.b2n(Arr.Arr.word_bit(1n+qp, 1n+mp, WCon{b, t})))),
                {==},
                Equal.trans(Nat,
                  Nat.add(FU.FU.b2n(b), Nat.double(EI.lowv(1n+qp, mp, t))),
                  Nat.add(FU.FU.b2n(b),
                    Nat.double(Nat.add(EI.lowv(qp, mp, t),
                      EI.dbln(qp,
                        FU.FU.b2n(Arr.Arr.word_bit(qp, mp, t)))))),
                  Nat.add(EI.lowv(1n+qp, 1n+mp, WCon{b, t}),
                    EI.dbln(1n+qp,
                      FU.FU.b2n(Arr.Arr.word_bit(1n+qp, 1n+mp,
                        WCon{b, t})))),
                  Equal.cong(Nat, Nat, z => Nat.add(FU.FU.b2n(b), Nat.double(z)),
                    EI.lowv(1n+qp, mp, t),
                    Nat.add(EI.lowv(qp, mp, t),
                      EI.dbln(qp, FU.FU.b2n(Arr.Arr.word_bit(qp, mp, t)))),
                    ih),
                  Equal.trans(Nat,
                    Nat.add(FU.FU.b2n(b),
                      Nat.double(Nat.add(EI.lowv(qp, mp, t),
                        EI.dbln(qp,
                          FU.FU.b2n(Arr.Arr.word_bit(qp, mp, t)))))),
                    Nat.add(FU.FU.b2n(b),
                      Nat.add(Nat.double(EI.lowv(qp, mp, t)),
                        Nat.double(EI.dbln(qp,
                          FU.FU.b2n(Arr.Arr.word_bit(qp, mp, t)))))),
                    Nat.add(EI.lowv(1n+qp, 1n+mp, WCon{b, t}),
                      EI.dbln(1n+qp,
                        FU.FU.b2n(Arr.Arr.word_bit(1n+qp, 1n+mp,
                          WCon{b, t})))),
                    Equal.cong(Nat, Nat,
                      z => Nat.add(FU.FU.b2n(b), z),
                      Nat.double(Nat.add(EI.lowv(qp, mp, t),
                        EI.dbln(qp,
                          FU.FU.b2n(Arr.Arr.word_bit(qp, mp, t))))),
                      Nat.add(Nat.double(EI.lowv(qp, mp, t)),
                        Nat.double(EI.dbln(qp,
                          FU.FU.b2n(Arr.Arr.word_bit(qp, mp, t))))),
                      FU.FU.double_add(EI.lowv(qp, mp, t),
                        EI.dbln(qp, FU.FU.b2n(Arr.Arr.word_bit(qp, mp, t))))),
                    Equal.sym(Nat,
                      Nat.add(Nat.add(FU.FU.b2n(b),
                          Nat.double(EI.lowv(qp, mp, t))),
                        Nat.double(EI.dbln(qp,
                          FU.FU.b2n(Arr.Arr.word_bit(qp, mp, t))))),
                      Nat.add(FU.FU.b2n(b),
                        Nat.add(Nat.double(EI.lowv(qp, mp, t)),
                          Nat.double(EI.dbln(qp,
                            FU.FU.b2n(Arr.Arr.word_bit(qp, mp, t)))))),
                      NatProof.NatPrf.add_assoc(FU.FU.b2n(b),
                        Nat.double(EI.lowv(qp, mp, t)),
                        Nat.double(EI.dbln(qp,
                          FU.FU.b2n(Arr.Arr.word_bit(qp, mp, t)))))))))

# A bound below `b` is a bound below the successor of `b`.
def EI.le_succ_r(+a: Nat, +b: Nat,
    +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(a, 1n+b) == True{} : Bool}:
  NatProof.Nat.is_le_trans(a, b, 1n+b, h,
    NatProof.Nat.is_le_of_lt(b, 1n+b, NatProof.Nat.is_lt_succ_self(b)))

# Reading `k + q` bits of a word shifted left by `k` is reading `q` bits of it.
def EI.wshl_lowv(+k: Nat, +q: Nat, +r: Nat, +m: Nat, +w: Word(m),
    +h: {Nat.add(k, q) == r : Nat},
    +hr: {Nat.is_le(r, m) == True{} : Bool}) ->
  {EI.lowv(r, m, EI.wshl(k, m, w)) == EI.dbln(k, EI.lowv(q, m, w)) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, EI.lowv(q, m, w), EI.lowv(r, m, w),
        Equal.cong(Nat, Nat, z => EI.lowv(z, m, w), q, r, h))
    case 1n++kp:
      match m:
        case 0n:
          match w:
            case WNil{}:
              Empty.absurd(
                {EI.lowv(r, 0n, WNil{}) == EI.dbln(1n+kp, EI.lowv(q, 0n, WNil{}))
                 : Nat},
                Logic.Proof.false_ne_true(
                  Equal.trans(Bool, Nat.is_le(Nat.add(1n+kp, q), 0n),
                    Nat.is_le(r, 0n), True{},
                    Equal.cong(Nat, Bool, z => Nat.is_le(z, 0n),
                      Nat.add(1n+kp, q), r, h),
                    hr)))
        case 1n++mp:
          match w:
            case WCon{b, +t}:
              +hr1 : {Nat.is_le(Nat.add(1n+kp, q), 1n+mp) == True{} : Bool} =
                Equal.trans(Bool, Nat.is_le(Nat.add(1n+kp, q), 1n+mp),
                  Nat.is_le(r, 1n+mp), True{},
                  Equal.cong(Nat, Bool, z => Nat.is_le(z, 1n+mp),
                    Nat.add(1n+kp, q), r, h),
                  hr)
              Equal.trans(Nat,
                EI.lowv(r, 1n+mp,
                  EI.wshl(1n+kp, 1n+mp, WCon{b, t})),
                EI.lowv(Nat.add(1n+kp, q), 1n+mp,
                  EI.wshl(1n+kp, 1n+mp, WCon{b, t})),
                EI.dbln(1n+kp, EI.lowv(q, 1n+mp, WCon{b, t})),
                Equal.cong(Nat, Nat,
                  z => EI.lowv(z, 1n+mp,
                    EI.wshl(1n+kp, 1n+mp, WCon{b, t})),
                  r, Nat.add(1n+kp, q), Equal.sym(Nat, Nat.add(1n+kp, q), r, h)),
                Equal.trans(Nat,
                  EI.lowv(Nat.add(1n+kp, q), 1n+mp,
                    EI.wshl(1n+kp, 1n+mp, WCon{b, t})),
                  Nat.double(EI.lowv(Nat.add(kp, q), 1n+mp,
                    EI.wshl(kp, 1n+mp, WCon{b, t}))),
                  EI.dbln(1n+kp, EI.lowv(q, 1n+mp, WCon{b, t})),
                  EI.lowv_shl(Nat.add(kp, q), mp,
                    EI.wshl(kp, 1n+mp, WCon{b, t}), hr1),
                  Equal.cong(Nat, Nat, z => Nat.double(z),
                    EI.lowv(Nat.add(kp, q), 1n+mp,
                      EI.wshl(kp, 1n+mp, WCon{b, t})),
                    EI.dbln(kp, EI.lowv(q, 1n+mp, WCon{b, t})),
                    EI.wshl_lowv(kp, q, Nat.add(kp, q), 1n+mp, WCon{b, t},
                      {==}, EI.le_succ_r(Nat.add(kp, q), mp, hr1)))))

# A left shift by `k` doubles the value of the `q` bits it keeps, for
# `k + q = m`.
def EI.wshl_val(+k: Nat, +q: Nat, +m: Nat, +w: Word(m),
    +h: {Nat.add(k, q) == m : Nat}) ->
  {Word.to_nat(m, EI.wshl(k, m, w)) == EI.dbln(k, EI.lowv(q, m, w)) : Nat}:
  Equal.trans(Nat, Word.to_nat(m, EI.wshl(k, m, w)),
    EI.lowv(m, m, EI.wshl(k, m, w)),
    EI.dbln(k, EI.lowv(q, m, w)),
    Equal.sym(Nat, EI.lowv(m, m, EI.wshl(k, m, w)),
      Word.to_nat(m, EI.wshl(k, m, w)), EI.lowv_full(m, EI.wshl(k, m, w))),
    EI.wshl_lowv(k, q, m, m, w, h, NatProof.Nat.is_le_refl(m)))

# `k` doublings of `b + 2t` is `k` doublings of `b` plus `k + 1` of `t`.
def EI.dbln_step(+k: Nat, +b: Nat, +t: Nat) ->
  {EI.dbln(k, Nat.add(b, Nat.double(t)))
   == Nat.add(EI.dbln(k, b), EI.dbln(1n+k, t)) : Nat}:
  Equal.trans(Nat, EI.dbln(k, Nat.add(b, Nat.double(t))),
    Nat.add(EI.dbln(k, b), EI.dbln(k, Nat.double(t))),
    Nat.add(EI.dbln(k, b), EI.dbln(1n+k, t)),
    EI.dbln_add(k, b, Nat.double(t)),
    Equal.cong(Nat, Nat, z => Nat.add(EI.dbln(k, b), z),
      EI.dbln(k, Nat.double(t)), EI.dbln(1n+k, t),
      Equal.trans(Nat, EI.dbln(k, Nat.double(t)),
        Nat.double(EI.dbln(k, t)), EI.dbln(1n+k, t), EI.dbln_two(k, t), {==})))

# The value of a word is the value of its low bits plus the value of the rest,
# the latter shifted down by the number of bits taken.
def EI.to_nat_split(+k: Nat, +m: Nat, +w: Word(m)) ->
  {Word.to_nat(m, w)
   == Nat.add(EI.lowv(k, m, w),
        EI.dbln(k, Word.to_nat(m, EI.wshr(k, m, w)))) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat,
        Nat.add(EI.lowv(0n, m, w), Word.to_nat(m, EI.wshr(0n, m, w))),
        Word.to_nat(m, w),
        Equal.trans(Nat,
          Nat.add(EI.lowv(0n, m, w), Word.to_nat(m, EI.wshr(0n, m, w))),
          Nat.add(0n, Word.to_nat(m, w)), Word.to_nat(m, w),
          Equal.cong(Nat, Nat, z => Nat.add(z, Word.to_nat(m, w)),
            EI.lowv(0n, m, w), 0n, EI.lowv_zero(m, w)),
          {==}))
    case 1n++kp:
      match m:
        case 0n:
          match w:
            case WNil{}:
              Equal.trans(Nat, Word.to_nat(0n, WNil{}), 0n,
                Nat.add(EI.lowv(1n+kp, 0n, WNil{}),
                  EI.dbln(1n+kp, Word.to_nat(0n,
                    EI.wshr(1n+kp, 0n, WNil{})))),
                {==},
                Equal.sym(Nat,
                  Nat.add(EI.lowv(1n+kp, 0n, WNil{}),
                    EI.dbln(1n+kp, Word.to_nat(0n,
                      EI.wshr(1n+kp, 0n, WNil{})))),
                  0n,
                  Equal.trans(Nat,
                    Nat.add(EI.lowv(1n+kp, 0n, WNil{}),
                      EI.dbln(1n+kp, Word.to_nat(0n,
                        EI.wshr(1n+kp, 0n, WNil{})))),
                    Nat.add(0n, 0n), 0n,
                    Equal.cong(Nat, Nat, z => Nat.add(0n, z),
                      EI.dbln(1n+kp, Word.to_nat(0n,
                        EI.wshr(1n+kp, 0n, WNil{}))), 0n,
                      EI.dbln_zero(1n+kp)),
                    {==})))
        case 1n++mp:
          match w:
            case WCon{b, +t}:
              +v : Word(1n+mp) = EI.wshr(kp, 1n+mp, WCon{b, t})
              +w1 : Word(1n+mp) = EI.wshr(1n+kp, 1n+mp, WCon{b, t})
              +vv : Nat = Word.to_nat(1n+mp, v)
              +bv : Nat =
                FU.FU.b2n(Arr.Arr.word_bit(0n, 1n+mp, v))
              +tt : Nat = Word.to_nat(1n+mp, w1)
              +r1 : Word(1n+mp) = Word.shr(1n+mp, v)
              +ih : {Word.to_nat(1n+mp, WCon{b, t})
                     == Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}),
                          EI.dbln(kp, vv)) : Nat} =
                EI.to_nat_split(kp, 1n+mp, WCon{b, t})
              +eh : {vv == Nat.add(bv, Nat.double(Word.to_nat(1n+mp, r1)))
                     : Nat} =
                EI.to_nat_head_step(mp, v)
              +es : {Word.to_nat(1n+mp, r1) == tt : Nat} =
                Equal.cong(Word(1n+mp), Nat, z => Word.to_nat(1n+mp, z),
                  r1, w1, EI.wshr_shr(kp, 1n+mp, WCon{b, t}))
              +ed : {EI.dbln(kp, vv)
                     == Nat.add(EI.dbln(kp, bv), EI.dbln(1n+kp, tt)) : Nat} =
                Equal.trans(Nat, EI.dbln(kp, vv),
                  EI.dbln(kp, Nat.add(bv, Nat.double(Word.to_nat(1n+mp, r1)))),
                  Nat.add(EI.dbln(kp, bv), EI.dbln(1n+kp, tt)),
                  Equal.cong(Nat, Nat, z => EI.dbln(kp, z), vv,
                    Nat.add(bv, Nat.double(Word.to_nat(1n+mp, r1))), eh),
                  Equal.trans(Nat,
                    EI.dbln(kp, Nat.add(bv, Nat.double(Word.to_nat(1n+mp, r1)))),
                    Nat.add(EI.dbln(kp, bv),
                      EI.dbln(1n+kp, Word.to_nat(1n+mp, r1))),
                    Nat.add(EI.dbln(kp, bv), EI.dbln(1n+kp, tt)),
                    EI.dbln_step(kp, bv, Word.to_nat(1n+mp, r1)),
                    Equal.cong(Nat, Nat, z => Nat.add(EI.dbln(kp, bv), z),
                      EI.dbln(1n+kp, Word.to_nat(1n+mp, r1)),
                      EI.dbln(1n+kp, tt),
                      Equal.cong(Nat, Nat, x => EI.dbln(1n+kp, x),
                        Word.to_nat(1n+mp, r1), tt, es))))
              +ebit : {Arr.Arr.word_bit(0n, 1n+mp, v)
                       == Arr.Arr.word_bit(kp, 1n+mp, WCon{b, t}) : Bool} =
                Equal.trans(Bool, Arr.Arr.word_bit(0n, 1n+mp, v),
                  Arr.Arr.word_bit(Nat.add(kp, 0n), 1n+mp, WCon{b, t}),
                  Arr.Arr.word_bit(kp, 1n+mp, WCon{b, t}),
                  EI.bit_wshr_u(kp, 0n, 1n+mp, WCon{b, t}),
                  Equal.cong(Nat, Bool,
                    z => Arr.Arr.word_bit(z, 1n+mp, WCon{b, t}),
                    Nat.add(kp, 0n), kp, NatProof.NatPrf.add_zero(kp)))
              +el : {EI.lowv(1n+kp, 1n+mp, WCon{b, t})
                     == Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}),
                          EI.dbln(kp, bv)) : Nat} =
                Equal.trans(Nat, EI.lowv(1n+kp, 1n+mp, WCon{b, t}),
                  Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}),
                    EI.dbln(kp, FU.FU.b2n(Arr.Arr.word_bit(kp, 1n+mp,
                      WCon{b, t})))),
                  Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}), EI.dbln(kp, bv)),
                  EI.lowv_succ(kp, 1n+mp, WCon{b, t}),
                  Equal.cong(Nat, Nat,
                    z => Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}), z),
                    EI.dbln(kp, FU.FU.b2n(Arr.Arr.word_bit(kp, 1n+mp,
                      WCon{b, t}))),
                    EI.dbln(kp, bv),
                    Equal.cong(Nat, Nat, x => EI.dbln(kp, x),
                      FU.FU.b2n(Arr.Arr.word_bit(kp, 1n+mp, WCon{b, t})),
                      bv,
                      Equal.cong(Bool, Nat, FU.FU.b2n,
                        Arr.Arr.word_bit(kp, 1n+mp, WCon{b, t}),
                        Arr.Arr.word_bit(0n, 1n+mp, v),
                        Equal.sym(Bool, Arr.Arr.word_bit(0n, 1n+mp, v),
                          Arr.Arr.word_bit(kp, 1n+mp, WCon{b, t}), ebit)))))
              Equal.trans(Nat, Word.to_nat(1n+mp, WCon{b, t}),
                Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}), EI.dbln(kp, vv)),
                Nat.add(EI.lowv(1n+kp, 1n+mp, WCon{b, t}),
                  EI.dbln(1n+kp, tt)),
                ih,
                Equal.trans(Nat,
                  Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}), EI.dbln(kp, vv)),
                  Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}),
                    Nat.add(EI.dbln(kp, bv), EI.dbln(1n+kp, tt))),
                  Nat.add(EI.lowv(1n+kp, 1n+mp, WCon{b, t}),
                    EI.dbln(1n+kp, tt)),
                  Equal.cong(Nat, Nat,
                    z => Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}), z),
                    EI.dbln(kp, vv),
                    Nat.add(EI.dbln(kp, bv), EI.dbln(1n+kp, tt)), ed),
                  Equal.trans(Nat,
                    Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}),
                      Nat.add(EI.dbln(kp, bv), EI.dbln(1n+kp, tt))),
                    Nat.add(Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}),
                        EI.dbln(kp, bv)), EI.dbln(1n+kp, tt)),
                    Nat.add(EI.lowv(1n+kp, 1n+mp, WCon{b, t}),
                      EI.dbln(1n+kp, tt)),
                    Equal.sym(Nat,
                      Nat.add(Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}),
                          EI.dbln(kp, bv)), EI.dbln(1n+kp, tt)),
                      Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}),
                        Nat.add(EI.dbln(kp, bv), EI.dbln(1n+kp, tt))),
                      NatProof.NatPrf.add_assoc(
                        EI.lowv(kp, 1n+mp, WCon{b, t}), EI.dbln(kp, bv),
                        EI.dbln(1n+kp, tt))),
                    Equal.cong(Nat, Nat,
                      z => Nat.add(z, EI.dbln(1n+kp, tt)),
                      Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}),
                        EI.dbln(kp, bv)),
                      EI.lowv(1n+kp, 1n+mp, WCon{b, t}),
                      Equal.sym(Nat, EI.lowv(1n+kp, 1n+mp, WCon{b, t}),
                        Nat.add(EI.lowv(kp, 1n+mp, WCon{b, t}),
                          EI.dbln(kp, bv)), el)))))

# The shifted-down rest of a word with a zero bound names zero.
def EI.wshr_zero(+k: Nat, +m: Nat, +w: Word(m),
    +hz: {Arr.Arr.word_zero_from(k, m, w) == True{} : Bool}) ->
  {Word.to_nat(m, EI.wshr(k, m, w)) == 0n : Nat}:
  match k:
    case 0n:
      +ew : {w == Word.zero(m) : Word(m)} = Arr.Arr.word_eq_zero(m, w, hz)
      Equal.trans(Nat, Word.to_nat(m, w), Word.to_nat(m, Word.zero(m)), 0n,
        Equal.cong(Word(m), Nat, z => Word.to_nat(m, z), w, Word.zero(m), ew),
        FT.FT.word_to_nat_zero(m))
    case 1n++kp:
      match m:
        case 0n:
          match w:
            case WNil{}:
              {==}
        case 1n++mp:
          match w:
            case WCon{b, +t}:
              EI.wshr_zero(kp, 1n+mp, Word.shr.pad(mp, t),
                EI.pad_zero_from(kp, mp, t, hz))

# A word below `2^k` added to one with its low `k` bits false is Nat addition.
def EI.add_lz_step(+mp: Nat, +xb: Bool, +xt: Word(mp), +yt: Word(mp),
    +ih: {Word.to_nat(mp, Word.add(mp, xt, yt))
          == Nat.add(Word.to_nat(mp, xt), Word.to_nat(mp, yt)) : Nat}) ->
  {Word.to_nat(1n+mp, WCon{xb, Word.add(mp, xt, yt)})
   == Nat.add(Word.to_nat(1n+mp, WCon{xb, xt}),
        Word.to_nat(1n+mp, WCon{False{}, yt})) : Nat}:
  match xb:
    case False{}:
      Equal.trans(Nat,
        Word.to_nat(1n+mp, WCon{False{}, Word.add(mp, xt, yt)}),
        Nat.double(Nat.add(Word.to_nat(mp, xt), Word.to_nat(mp, yt))),
        Nat.add(Word.to_nat(1n+mp, WCon{False{}, xt}),
          Word.to_nat(1n+mp, WCon{False{}, yt})),
        Equal.cong(Nat, Nat, z => Nat.double(z),
          Word.to_nat(mp, Word.add(mp, xt, yt)),
          Nat.add(Word.to_nat(mp, xt), Word.to_nat(mp, yt)), ih),
        FU.FU.double_add(Word.to_nat(mp, xt), Word.to_nat(mp, yt)))
    case True{}:
      Equal.trans(Nat,
        Word.to_nat(1n+mp, WCon{True{}, Word.add(mp, xt, yt)}),
        1n+Nat.double(Nat.add(Word.to_nat(mp, xt), Word.to_nat(mp, yt))),
        Nat.add(Word.to_nat(1n+mp, WCon{True{}, xt}),
          Word.to_nat(1n+mp, WCon{False{}, yt})),
        Equal.cong(Nat, Nat, z => 1n+Nat.double(z),
          Word.to_nat(mp, Word.add(mp, xt, yt)),
          Nat.add(Word.to_nat(mp, xt), Word.to_nat(mp, yt)), ih),
        Equal.trans(Nat,
          1n+Nat.double(Nat.add(Word.to_nat(mp, xt), Word.to_nat(mp, yt))),
          1n+Nat.add(Nat.double(Word.to_nat(mp, xt)),
            Nat.double(Word.to_nat(mp, yt))),
          Nat.add(Word.to_nat(1n+mp, WCon{True{}, xt}),
            Word.to_nat(1n+mp, WCon{False{}, yt})),
          Equal.cong(Nat, Nat, z => 1n+z,
            Nat.double(Nat.add(Word.to_nat(mp, xt), Word.to_nat(mp, yt))),
            Nat.add(Nat.double(Word.to_nat(mp, xt)),
              Nat.double(Word.to_nat(mp, yt))),
            FU.FU.double_add(Word.to_nat(mp, xt), Word.to_nat(mp, yt))),
          Equal.sym(Nat,
            Nat.add(Nat.add(1n, Nat.double(Word.to_nat(mp, xt))),
              Nat.double(Word.to_nat(mp, yt))),
            Nat.add(1n, Nat.add(Nat.double(Word.to_nat(mp, xt)),
              Nat.double(Word.to_nat(mp, yt)))),
            NatProof.NatPrf.add_assoc(1n, Nat.double(Word.to_nat(mp, xt)),
              Nat.double(Word.to_nat(mp, yt))))))

def EI.add_lz(+k: Nat, +m: Nat, +x: Word(m), +y: Word(m),
    +hx: {Arr.Arr.word_zero_from(k, m, x) == True{} : Bool},
    +hy: {EI.lz(k, m, y) == True{} : Bool}) ->
  {Word.to_nat(m, Word.add(m, x, y))
   == Nat.add(Word.to_nat(m, x), Word.to_nat(m, y)) : Nat}:
  match k:
    case 0n:
      +ex : {x == Word.zero(m) : Word(m)} = Arr.Arr.word_eq_zero(m, x, hx)
      +eadd : {Word.add(m, x, y) == y : Word(m)} =
        Equal.trans(Word(m), Word.add(m, x, y), Word.add(m, Word.zero(m), y), y,
          Equal.cong(Word(m), Word(m), z => Word.add(m, z, y), x,
            Word.zero(m), ex),
          FA.FA.add_zero_l(m, y))
      +exz : {Word.to_nat(m, x) == 0n : Nat} =
        Equal.trans(Nat, Word.to_nat(m, x), Word.to_nat(m, Word.zero(m)), 0n,
          Equal.cong(Word(m), Nat, z => Word.to_nat(m, z), x, Word.zero(m), ex),
          FT.FT.word_to_nat_zero(m))
      Equal.trans(Nat, Word.to_nat(m, Word.add(m, x, y)), Word.to_nat(m, y),
        Nat.add(Word.to_nat(m, x), Word.to_nat(m, y)),
        Equal.cong(Word(m), Nat, z => Word.to_nat(m, z), Word.add(m, x, y), y,
          eadd),
        Equal.sym(Nat, Nat.add(Word.to_nat(m, x), Word.to_nat(m, y)),
          Word.to_nat(m, y),
          Equal.trans(Nat, Nat.add(Word.to_nat(m, x), Word.to_nat(m, y)),
            Nat.add(0n, Word.to_nat(m, y)), Word.to_nat(m, y),
            Equal.cong(Nat, Nat, z => Nat.add(z, Word.to_nat(m, y)),
              Word.to_nat(m, x), 0n, exz),
            {==})))
    case 1n++kp:
      match m:
        case 0n:
          match x y:
            case WNil{} WNil{}:
              {==}
        case 1n++mp:
          match x y:
            case WCon{xb, +xt} WCon{yb, +yt}:
              +eyb : {yb == False{} : Bool} =
                Arr.Arr.bool_not_true(yb,
                  Logic.Proof.and_true_l(Bool.not(yb), EI.lz(kp, mp, yt), hy))
              +eadd : {Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt})
                       == WCon{xb, Word.add(mp, xt, yt)}
                       : Word(1n+mp)} =
                Equal.trans(Word(1n+mp),
                  Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt}),
                  Word.add(1n+mp, WCon{xb, xt}, WCon{False{}, yt}),
                  WCon{xb, Word.add(mp, xt, yt)},
                  Equal.cong(Bool, Word(1n+mp),
                    z => Word.add(1n+mp, WCon{xb, xt}, WCon{z, yt}), yb,
                    False{}, eyb),
                  EI.add_head_false(mp, xb, xt, yt))
              +ih : {Word.to_nat(mp, Word.add(mp, xt, yt))
                     == Nat.add(Word.to_nat(mp, xt), Word.to_nat(mp, yt))
                     : Nat} =
                EI.add_lz(kp, mp, xt, yt, hx,
                  Logic.Proof.and_true_r(Bool.not(yb), EI.lz(kp, mp, yt), hy))
              Equal.trans(Nat,
                Word.to_nat(1n+mp, Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt})),
                Word.to_nat(1n+mp, WCon{xb, Word.add(mp, xt, yt)}),
                Nat.add(Word.to_nat(1n+mp, WCon{xb, xt}),
                  Word.to_nat(1n+mp, WCon{yb, yt})),
                Equal.cong(Word(1n+mp), Nat, z => Word.to_nat(1n+mp, z),
                  Word.add(1n+mp, WCon{xb, xt}, WCon{yb, yt}),
                  WCon{xb, Word.add(mp, xt, yt)}, eadd),
                Equal.trans(Nat,
                  Word.to_nat(1n+mp, WCon{xb, Word.add(mp, xt, yt)}),
                  Nat.add(Word.to_nat(1n+mp, WCon{xb, xt}),
                    Word.to_nat(1n+mp, WCon{False{}, yt})),
                  Nat.add(Word.to_nat(1n+mp, WCon{xb, xt}),
                    Word.to_nat(1n+mp, WCon{yb, yt})),
                  EI.add_lz_step(mp, xb, xt, yt, ih),
                  Equal.cong(Nat, Nat,
                    z => Nat.add(Word.to_nat(1n+mp, WCon{xb, xt}), z),
                    Word.to_nat(1n+mp, WCon{False{}, yt}),
                    Word.to_nat(1n+mp, WCon{yb, yt}),
                    Equal.cong(Bool, Nat,
                      z => Word.to_nat(1n+mp, WCon{z, yt}),
                      False{}, yb, Equal.sym(Bool, yb, False{}, eyb)))))

# ---------------------------------------------------------------------------
# The set size stored in a packed value
# ---------------------------------------------------------------------------
#
# The size sits at bit 19, so reading it back means splitting the packed word
# into its low 19 bits and the value above them, and undoing the 19 doublings
# of the left shift. The bounds keep the low part below `2^19` and the size
# below `2^13`.

# A word below `2^d` added to one at most `2^d` stays below `2^(1+d)`.
def EI.add_bound(+d: Nat, +aw: Word(32n), +bw: Word(32n),
    +hza: {Arr.Arr.word_zero_from(1n+d, 32n, aw) == True{} : Bool},
    +hzb: {Arr.Arr.word_zero_from(1n+d, 32n, bw) == True{} : Bool},
    +hd: {Nat.is_lt(d, 31n) == True{} : Bool},
    +han: {Nat.is_lt(Word.to_nat(32n, aw), FT.FT.pow2(d)) == True{} : Bool},
    +hbn: {Nat.is_le(Word.to_nat(32n, bw), FT.FT.pow2(d)) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(1n+d, 32n, Word.add(32n, aw, bw)) == True{} : Bool}:
  +hadd : {Word.to_nat(32n, Word.add(32n, aw, bw))
           == Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, bw)) : Nat} =
    FM.FM.word_add_nat(1n+d, aw, bw, hza, hzb,
      FT.FT.nat_le_succ_of_lt(d, 31n, hd))
  +h1 : {Nat.is_le(Nat.add(1n, Word.to_nat(32n, aw)), FT.FT.pow2(d))
         == True{} : Bool} =
    FT.FT.nat_le_succ_of_lt(Word.to_nat(32n, aw), FT.FT.pow2(d), han)
  +h2 : {Nat.is_le(
           Nat.add(Nat.add(1n, Word.to_nat(32n, aw)), Word.to_nat(32n, bw)),
           FT.FT.pow2(1n+d)) == True{} : Bool} =
    FT.FT.nat_add_le_add(Nat.add(1n, Word.to_nat(32n, aw)), FT.FT.pow2(d),
      Word.to_nat(32n, bw), FT.FT.pow2(d), h1, hbn)
  +h3 : {Nat.is_le(Nat.add(1n, Nat.add(Word.to_nat(32n, aw),
             Word.to_nat(32n, bw))), FT.FT.pow2(1n+d)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.add(1n, Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, bw))),
        FT.FT.pow2(1n+d)),
      Nat.is_le(Nat.add(Nat.add(1n, Word.to_nat(32n, aw)), Word.to_nat(32n, bw)),
        FT.FT.pow2(1n+d)),
      True{},
      Equal.sym(Bool,
        Nat.is_le(Nat.add(Nat.add(1n, Word.to_nat(32n, aw)),
            Word.to_nat(32n, bw)), FT.FT.pow2(1n+d)),
        Nat.is_le(Nat.add(1n, Nat.add(Word.to_nat(32n, aw),
            Word.to_nat(32n, bw))), FT.FT.pow2(1n+d)),
        Equal.cong(Nat, Bool,
          z => Nat.is_le(z, FT.FT.pow2(1n+d)),
          Nat.add(Nat.add(1n, Word.to_nat(32n, aw)), Word.to_nat(32n, bw)),
          Nat.add(1n, Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, bw))),
          NatProof.NatPrf.add_assoc(1n, Word.to_nat(32n, aw),
            Word.to_nat(32n, bw)))),
      h2)
  +h4 : {Nat.is_lt(Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, bw)),
           FT.FT.pow2(1n+d)) == True{} : Bool} =
    EP.EP.lt_of_succ_le(Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, bw)),
      FT.FT.pow2(1n+d), h3)
  FT.FT.word_zero_from_of_to_nat_lt(1n+d, 32n, Word.add(32n, aw, bw),
    Equal.trans(Bool,
      Nat.is_lt(Word.to_nat(32n, Word.add(32n, aw, bw)), FT.FT.pow2(1n+d)),
      Nat.is_lt(Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, bw)),
        FT.FT.pow2(1n+d)),
      True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z, FT.FT.pow2(1n+d)),
        Word.to_nat(32n, Word.add(32n, aw, bw)),
        Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, bw)), hadd),
      h4))

# The word of a packed value is the low value, the exact flag and the size
# shifted up.
def EI.pack_word(+rw: Word(32n), +beta: U32, +nw: Word(32n), +bw: Word(32n),
    +epw: {U32.mul(A.lt01(U32{rw}, beta), 262144) == U32{bw} : U32}) ->
  {Arr.Arr.u32_word(E.pack_val(U32{rw}, beta, U32{nw}))
   == Word.add(32n,
        Word.add(32n, Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)), bw),
        EI.wshl(19n, 32n, nw)) : Word(32n)}:
  Equal.cong(U32, Word(32n), Arr.Arr.u32_word,
    E.pack_val(U32{rw}, beta, U32{nw}),
    U32{Word.add(32n,
      Word.add(32n, Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)), bw),
      EI.wshl(19n, 32n, nw))},
    Equal.trans(U32, E.pack_val(U32{rw}, beta, U32{nw}),
      U32.add(U32.add(U32.and(U32{rw}, 262143), U32{bw}),
        U32.shln(U32{nw}, 19n)),
      U32{Word.add(32n,
        Word.add(32n, Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)), bw),
        EI.wshl(19n, 32n, nw))},
      Equal.cong(U32, U32,
        z => U32.add(U32.add(U32.and(U32{rw}, 262143), z),
          U32.shln(U32{nw}, 19n)),
        U32.mul(A.lt01(U32{rw}, beta), 262144), U32{bw}, epw),
      Equal.trans(U32,
        U32.add(U32.add(U32.and(U32{rw}, 262143), U32{bw}),
          U32.shln(U32{nw}, 19n)),
        U32.add(U32.add(U32.and(U32{rw}, 262143), U32{bw}),
          U32{EI.wshl(19n, 32n, nw)}),
        U32{Word.add(32n,
          Word.add(32n, Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n)), bw),
          EI.wshl(19n, 32n, nw))},
        Equal.cong(U32, U32,
          z => U32.add(U32.add(U32.and(U32{rw}, 262143), U32{bw}), z),
          U32.shln(U32{nw}, 19n), U32{EI.wshl(19n, 32n, nw)},
          EI.shln_wshl(19n, U32{nw})),
        {==})))

# Reading the packed value's size: split off the low 19 bits, undo the 19
# doublings of the shift, and the size is what remains.
def EI.pk_n_core(+pack: U32, +nw: Word(32n), +aw: Word(32n), +bw: Word(32n),
    +epw: {Arr.Arr.u32_word(pack)
           == Word.add(32n, Word.add(32n, aw, bw), EI.wshl(19n, 32n, nw))
           : Word(32n)},
    +hx: {Arr.Arr.word_zero_from(19n, 32n, Word.add(32n, aw, bw)) == True{}
         : Bool},
    +hnw: {Arr.Arr.word_zero_from(13n, 32n, nw) == True{} : Bool}) ->
  {EP.EP.pk_n(pack) == Word.to_nat(32n, nw) : Nat}:
  +x : Word(32n) = Word.add(32n, aw, bw)
  +cw : Word(32n) = EI.wshl(19n, 32n, nw)
  +wp : Word(32n) = Word.add(32n, Word.add(32n, aw, bw), EI.wshl(19n, 32n, nw))
  +hcw : {EI.lz(19n, 32n, cw) == True{} : Bool} = EI.wshl_lz(19n, 32n, nw)
  +ea : {EP.EP.pk_n(pack) == Word.to_nat(32n, EI.wshr(19n, 32n, wp)) : Nat} =
    Equal.trans(Nat, EP.EP.pk_n(pack),
      U32.to_nat(U32{EI.wshr(19n, 32n, Arr.Arr.u32_word(pack))}),
      Word.to_nat(32n, EI.wshr(19n, 32n, wp)),
      Equal.cong(U32, Nat, z => U32.to_nat(z), U32.shrn(pack, 19n),
        U32{EI.wshr(19n, 32n, Arr.Arr.u32_word(pack))},
        EI.shrn_wshr(19n, pack)),
      Equal.cong(Word(32n), Nat, z => Word.to_nat(32n, EI.wshr(19n, 32n, z)),
        Arr.Arr.u32_word(pack), wp, epw))
  +eb : {Word.to_nat(32n, wp)
         == Nat.add(EI.lowv(19n, 32n, wp),
              EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, wp)))) : Nat} =
    EI.to_nat_split(19n, 32n, wp)
  +ec : {Word.to_nat(32n, wp)
         == Nat.add(Word.to_nat(32n, x), Word.to_nat(32n, cw)) : Nat} =
    EI.add_lz(19n, 32n, x, cw, hx, hcw)
  +ed1 : {Word.to_nat(32n, x)
          == Nat.add(EI.lowv(19n, 32n, x),
               EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, x)))) : Nat} =
    EI.to_nat_split(19n, 32n, x)
  +ed2 : {Word.to_nat(32n, EI.wshr(19n, 32n, x)) == 0n : Nat} =
    EI.wshr_zero(19n, 32n, x, hx)
  +ed : {Word.to_nat(32n, x) == EI.lowv(19n, 32n, x) : Nat} =
    Equal.trans(Nat, Word.to_nat(32n, x),
      Nat.add(EI.lowv(19n, 32n, x),
        EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, x)))),
      EI.lowv(19n, 32n, x),
      ed1,
      Equal.trans(Nat,
        Nat.add(EI.lowv(19n, 32n, x),
          EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, x)))),
        Nat.add(EI.lowv(19n, 32n, x), EI.dbln(19n, 0n)),
        EI.lowv(19n, 32n, x),
        Equal.cong(Nat, Nat,
          z => Nat.add(EI.lowv(19n, 32n, x), EI.dbln(19n, z)),
          Word.to_nat(32n, EI.wshr(19n, 32n, x)), 0n, ed2),
        Equal.trans(Nat, Nat.add(EI.lowv(19n, 32n, x), EI.dbln(19n, 0n)),
          Nat.add(EI.lowv(19n, 32n, x), 0n),
          EI.lowv(19n, 32n, x),
          Equal.cong(Nat, Nat, z => Nat.add(EI.lowv(19n, 32n, x), z),
            EI.dbln(19n, 0n), 0n, EI.dbln_zero(19n)),
          NatProof.NatPrf.add_zero(EI.lowv(19n, 32n, x)))))
  +ecw : {Word.to_nat(32n, cw) == EI.dbln(19n, EI.lowv(13n, 32n, nw)) : Nat} =
    EI.wshl_val(19n, 13n, 32n, nw, {==})
  +ef1 : {Word.to_nat(32n, nw)
          == Nat.add(EI.lowv(13n, 32n, nw),
               EI.dbln(13n, Word.to_nat(32n, EI.wshr(13n, 32n, nw)))) : Nat} =
    EI.to_nat_split(13n, 32n, nw)
  +ef2 : {Word.to_nat(32n, EI.wshr(13n, 32n, nw)) == 0n : Nat} =
    EI.wshr_zero(13n, 32n, nw, hnw)
  +ef : {EI.lowv(13n, 32n, nw) == Word.to_nat(32n, nw) : Nat} =
    Equal.sym(Nat, Word.to_nat(32n, nw), EI.lowv(13n, 32n, nw),
      Equal.trans(Nat, Word.to_nat(32n, nw),
        Nat.add(EI.lowv(13n, 32n, nw),
          EI.dbln(13n, Word.to_nat(32n, EI.wshr(13n, 32n, nw)))),
        EI.lowv(13n, 32n, nw), ef1,
        Equal.trans(Nat,
          Nat.add(EI.lowv(13n, 32n, nw),
            EI.dbln(13n, Word.to_nat(32n, EI.wshr(13n, 32n, nw)))),
          Nat.add(EI.lowv(13n, 32n, nw), EI.dbln(13n, 0n)),
          EI.lowv(13n, 32n, nw),
          Equal.cong(Nat, Nat,
            z => Nat.add(EI.lowv(13n, 32n, nw), EI.dbln(13n, z)),
            Word.to_nat(32n, EI.wshr(13n, 32n, nw)), 0n, ef2),
          Equal.trans(Nat, Nat.add(EI.lowv(13n, 32n, nw), EI.dbln(13n, 0n)),
            Nat.add(EI.lowv(13n, 32n, nw), 0n),
            EI.lowv(13n, 32n, nw),
            Equal.cong(Nat, Nat, z => Nat.add(EI.lowv(13n, 32n, nw), z),
              EI.dbln(13n, 0n), 0n, EI.dbln_zero(13n)),
            NatProof.NatPrf.add_zero(EI.lowv(13n, 32n, nw))))))
  +eg : {EI.lowv(19n, 32n, wp) == EI.lowv(19n, 32n, x) : Nat} =
    EI.lowv_add(19n, 32n, x, cw, hcw)
  +er : {Nat.add(EI.lowv(19n, 32n, wp),
             EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, wp))))
         == Nat.add(EI.lowv(19n, 32n, x),
              EI.dbln(19n, Word.to_nat(32n, nw))) : Nat} =
    Equal.trans(Nat,
      Nat.add(EI.lowv(19n, 32n, wp),
        EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, wp)))),
      Nat.add(Word.to_nat(32n, x), Word.to_nat(32n, cw)),
      Nat.add(EI.lowv(19n, 32n, x), EI.dbln(19n, Word.to_nat(32n, nw))),
      Equal.trans(Nat,
        Nat.add(EI.lowv(19n, 32n, wp),
          EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, wp)))),
        Word.to_nat(32n, wp), Nat.add(Word.to_nat(32n, x), Word.to_nat(32n, cw)),
        Equal.sym(Nat, Word.to_nat(32n, wp),
          Nat.add(EI.lowv(19n, 32n, wp),
            EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, wp)))), eb),
        ec),
      Equal.trans(Nat, Nat.add(Word.to_nat(32n, x), Word.to_nat(32n, cw)),
        Nat.add(EI.lowv(19n, 32n, x), EI.dbln(19n, EI.lowv(13n, 32n, nw))),
        Nat.add(EI.lowv(19n, 32n, x), EI.dbln(19n, Word.to_nat(32n, nw))),
        Equal.trans(Nat, Nat.add(Word.to_nat(32n, x), Word.to_nat(32n, cw)),
          Nat.add(EI.lowv(19n, 32n, x), Word.to_nat(32n, cw)),
          Nat.add(EI.lowv(19n, 32n, x), EI.dbln(19n, EI.lowv(13n, 32n, nw))),
          Equal.cong(Nat, Nat, z => Nat.add(z, Word.to_nat(32n, cw)),
            Word.to_nat(32n, x), EI.lowv(19n, 32n, x), ed),
          Equal.cong(Nat, Nat, z => Nat.add(EI.lowv(19n, 32n, x), z),
            Word.to_nat(32n, cw), EI.dbln(19n, EI.lowv(13n, 32n, nw)), ecw)),
        Equal.cong(Nat, Nat,
          z => Nat.add(EI.lowv(19n, 32n, x), EI.dbln(19n, z)),
          EI.lowv(13n, 32n, nw), Word.to_nat(32n, nw), ef)))
  +er2 : {Nat.add(EI.lowv(19n, 32n, x),
              EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, wp))))
         == Nat.add(EI.lowv(19n, 32n, x),
              EI.dbln(19n, Word.to_nat(32n, nw))) : Nat} =
    Equal.trans(Nat,
      Nat.add(EI.lowv(19n, 32n, x),
        EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, wp)))),
      Nat.add(EI.lowv(19n, 32n, wp),
        EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, wp)))),
      Nat.add(EI.lowv(19n, 32n, x), EI.dbln(19n, Word.to_nat(32n, nw))),
      Equal.cong(Nat, Nat,
        z => Nat.add(z,
          EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, wp)))),
        EI.lowv(19n, 32n, x), EI.lowv(19n, 32n, wp),
        Equal.sym(Nat, EI.lowv(19n, 32n, wp), EI.lowv(19n, 32n, x), eg)),
      er)
  +ecancel : {EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, wp)))
              == EI.dbln(19n, Word.to_nat(32n, nw)) : Nat} =
    EI.add_cancel_l(EI.lowv(19n, 32n, x),
      EI.dbln(19n, Word.to_nat(32n, EI.wshr(19n, 32n, wp))),
      EI.dbln(19n, Word.to_nat(32n, nw)), er2)
  Equal.trans(Nat, EP.EP.pk_n(pack),
    Word.to_nat(32n, EI.wshr(19n, 32n, wp)), Word.to_nat(32n, nw),
    ea,
    EI.dbln_inj(19n, Word.to_nat(32n, EI.wshr(19n, 32n, wp)),
      Word.to_nat(32n, nw), ecancel))

# A value below 8192 has its top 19 bits clear.
def EI.zf13(+u: U32, +h: {U32.is_lt(u, 8192) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(13n, u) == True{} : Bool}:
  +epow : {U32.to_nat(8192) == FT.FT.pow2(13n) : Nat} =
    EI.to_nat_pow2_u32(13n, {==})
  +hnat : {Nat.is_lt(U32.to_nat(u), FT.FT.pow2(13n)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(u), FT.FT.pow2(13n)),
      Nat.is_lt(U32.to_nat(u), U32.to_nat(8192)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(u), z),
        FT.FT.pow2(13n), U32.to_nat(8192), Equal.sym(Nat, U32.to_nat(8192),
          FT.FT.pow2(13n), epow)),
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(u), U32.to_nat(8192)),
        U32.is_lt(u, 8192), True{}, Equal.sym(Bool, U32.is_lt(u, 8192),
          Nat.is_lt(U32.to_nat(u), U32.to_nat(8192)),
          FU.FU.u32_is_lt_nat(u, 8192)), h))
  FT.FT.u32_zero_from_of_to_nat_lt(13n, u, hnat)

# The size at bit 19 of a packed value: the low part is below `2^19` and the
# size below `2^13`, so undoing the shift leaves exactly the size.
def EI.pk_n_pack_bv(+ret: U32, +beta: U32, +n: U32, +bv: Bool,
    +hbv: {A.lt01(ret, beta) == FA.FA.b01(bv) : U32},
    +hn: {U32.is_lt(n, 8192) == True{} : Bool}) ->
  {EP.EP.pk_n(E.pack_val(ret, beta, n)) == U32.to_nat(n) : Nat}:
  match ret:
    case U32{rw}:
      match n:
        case U32{nw}:
          match bv:
            case False{}:
              +hnw : {Arr.Arr.word_zero_from(13n, 32n, nw) == True{} : Bool} =
                EI.zf13(U32{nw}, hn)
              +aw : Word(32n) = Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n))
              +hzar : {Arr.Arr.word_zero_from(18n, 32n, aw) == True{} : Bool} =
                EI.and_mask_zf(18n, 32n, rw)
              +hza : {Arr.Arr.word_zero_from(19n, 32n, aw) == True{} : Bool} =
                FM.FM.zero_from_weaken(18n, 32n, aw, hzar)
              +han : {Nat.is_lt(Word.to_nat(32n, aw), FT.FT.pow2(18n)) == True{}
                      : Bool} =
                FT.FT.word_to_nat_zero_from(18n, 32n, aw, hzar)
              +hd : {Nat.is_lt(18n, 31n) == True{} : Bool} = {==}
              +bw : Word(32n) = Word.zero(32n)
              +epw : {U32.mul(A.lt01(U32{rw}, beta), 262144) == U32{bw} : U32} =
                Equal.trans(U32, U32.mul(A.lt01(U32{rw}, beta), 262144),
                  U32.mul(FA.FA.b01(False{}), 262144), U32{bw},
                  Equal.cong(U32, U32, z => U32.mul(z, 262144),
                    A.lt01(U32{rw}, beta), FA.FA.b01(False{}), hbv),
                  EI.mul_zero_left(262144))
              +hzb : {Arr.Arr.word_zero_from(19n, 32n, bw) == True{} : Bool} =
                FM.FM.zero_from_zero(19n, 32n)
              +hbn : {Nat.is_le(Word.to_nat(32n, bw), FT.FT.pow2(18n))
                      == True{} : Bool} =
                Equal.trans(Bool,
                  Nat.is_le(Word.to_nat(32n, bw), FT.FT.pow2(18n)),
                  Nat.is_le(0n, FT.FT.pow2(18n)), True{},
                  Equal.cong(Nat, Bool, z => Nat.is_le(z, FT.FT.pow2(18n)),
                    Word.to_nat(32n, bw), 0n, FT.FT.word_to_nat_zero(32n)),
                  NatProof.Nat.is_le_zero_l(FT.FT.pow2(18n)))
              EI.pk_n_core(E.pack_val(ret, beta, n), nw, aw, bw,
                EI.pack_word(rw, beta, nw, bw, epw),
                EI.add_bound(18n, aw, bw, hza, hzb, hd, han, hbn), hnw)
            case True{}:
              +hnw : {Arr.Arr.word_zero_from(13n, 32n, nw) == True{} : Bool} =
                EI.zf13(U32{nw}, hn)
              +aw : Word(32n) = Word.and(32n, rw, Arr.Arr.mask_word(18n, 32n))
              +hzar : {Arr.Arr.word_zero_from(18n, 32n, aw) == True{} : Bool} =
                EI.and_mask_zf(18n, 32n, rw)
              +hza : {Arr.Arr.word_zero_from(19n, 32n, aw) == True{} : Bool} =
                FM.FM.zero_from_weaken(18n, 32n, aw, hzar)
              +han : {Nat.is_lt(Word.to_nat(32n, aw), FT.FT.pow2(18n)) == True{}
                      : Bool} =
                FT.FT.word_to_nat_zero_from(18n, 32n, aw, hzar)
              +hd : {Nat.is_lt(18n, 31n) == True{} : Bool} = {==}
              +bw : Word(32n) = Arr.Arr.pow2_word(18n, 32n)
              +epw : {U32.mul(A.lt01(U32{rw}, beta), 262144) == U32{bw} : U32} =
                Equal.trans(U32, U32.mul(A.lt01(U32{rw}, beta), 262144),
                  U32.mul(FA.FA.b01(True{}), 262144), U32{bw},
                  Equal.cong(U32, U32, z => U32.mul(z, 262144),
                    A.lt01(U32{rw}, beta), FA.FA.b01(True{}), hbv),
                  EI.mul_one_left(262144))
              +hzb : {Arr.Arr.word_zero_from(19n, 32n, bw) == True{} : Bool} =
                EI.pow2_zf(18n, 32n)
              +hbn : {Nat.is_le(Word.to_nat(32n, bw), FT.FT.pow2(18n))
                      == True{} : Bool} =
                Equal.trans(Bool,
                  Nat.is_le(Word.to_nat(32n, bw), FT.FT.pow2(18n)),
                  Nat.is_le(FT.FT.pow2(18n), FT.FT.pow2(18n)), True{},
                  Equal.cong(Nat, Bool, z => Nat.is_le(z, FT.FT.pow2(18n)),
                    Word.to_nat(32n, bw), FT.FT.pow2(18n),
                    EI.to_nat_pow2_word(18n, 32n, {==})),
                  NatProof.Nat.is_le_refl(FT.FT.pow2(18n)))
              EI.pk_n_core(E.pack_val(ret, beta, n), nw, aw, bw,
                EI.pack_word(rw, beta, nw, bw, epw),
                EI.add_bound(18n, aw, bw, hza, hzb, hd, han, hbn), hnw)

# The size stored at bit 19 of a packed value is the size that went in.
def EI.pk_n_pack(+ret: U32, +beta: U32, +n: U32,
    +hn: {U32.is_lt(n, 8192) == True{} : Bool}) ->
  {EP.EP.pk_n(E.pack_val(ret, beta, n)) == U32.to_nat(n) : Nat}:
  EI.pk_n_pack_bv(ret, beta, n, EI.lt01_msb(ret, beta), EI.lt01_eq(ret, beta), hn)

# ---------------------------------------------------------------------------
# Multiplication by eight, and doubling both sides of a bound
# ---------------------------------------------------------------------------

def EI.mul_zero_r(+b: Nat) -> {Nat.mul(b, 0n) == 0n : Nat}:
  match b:
    case 0n:
      {==}
    case 1n++p:
      EI.mul_zero_r(p)

def EI.mul_one_r(+b: Nat) -> {Nat.mul(b, 1n) == b : Nat}:
  match b:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.mul(p, 1n), p,
        EI.mul_one_r(p))

def EI.mul_add(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.mul(a, Nat.add(b, c))
   == Nat.add(Nat.mul(a, b), Nat.mul(a, c)) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(0n, 0n), 0n, {==})
    case 1n++p:
      +ih : {Nat.mul(p, Nat.add(b, c))
             == Nat.add(Nat.mul(p, b), Nat.mul(p, c)) : Nat} =
        EI.mul_add(p, b, c)
      Equal.trans(Nat, Nat.mul(1n+p, Nat.add(b, c)),
        Nat.add(Nat.add(b, c), Nat.add(Nat.mul(p, b), Nat.mul(p, c))),
        Nat.add(Nat.mul(1n+p, b), Nat.mul(1n+p, c)),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(b, c), z),
          Nat.mul(p, Nat.add(b, c)),
          Nat.add(Nat.mul(p, b), Nat.mul(p, c)), ih),
        NatProof.NatPrf.add4(b, c, Nat.mul(p, b), Nat.mul(p, c)))

def EI.mul_comm(+a: Nat, +b: Nat) -> {Nat.mul(a, b) == Nat.mul(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.mul(b, 0n), 0n, EI.mul_zero_r(b))
    case 1n++p:
      +ih : {Nat.mul(p, b) == Nat.mul(b, p) : Nat} = EI.mul_comm(p, b)
      +eb : {Nat.mul(b, 1n+p) == Nat.add(b, Nat.mul(b, p)) : Nat} =
        Equal.trans(Nat, Nat.mul(b, 1n+p),
          Nat.add(Nat.mul(b, 1n), Nat.mul(b, p)),
          Nat.add(b, Nat.mul(b, p)),
          EI.mul_add(b, 1n, p),
          Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(b, p)),
            Nat.mul(b, 1n), b, EI.mul_one_r(b)))
      Equal.trans(Nat, Nat.mul(1n+p, b), Nat.add(b, Nat.mul(p, b)),
        Nat.mul(b, 1n+p),
        {==},
        Equal.trans(Nat, Nat.add(b, Nat.mul(p, b)),
          Nat.add(b, Nat.mul(b, p)), Nat.mul(b, 1n+p),
          Equal.cong(Nat, Nat, z => Nat.add(b, z), Nat.mul(p, b),
            Nat.mul(b, p), ih),
          Equal.sym(Nat, Nat.mul(b, 1n+p), Nat.add(b, Nat.mul(b, p)), eb)))

# Eight doublings of one is eight.
def EI.dbln3_one() -> {EI.dbln(3n, 1n) == 8n : Nat}:
  {==}

def EI.dbln3_succ(+p: Nat) ->
  {EI.dbln(3n, 1n+p) == Nat.add(8n, EI.dbln(3n, p)) : Nat}:
  +e1 : {EI.dbln(1n, 1n+p) == Nat.add(2n, EI.dbln(1n, p)) : Nat} = {==}
  +e2 : {EI.dbln(2n, 1n+p) == Nat.add(4n, EI.dbln(2n, p)) : Nat} =
    Equal.trans(Nat, Nat.double(EI.dbln(1n, 1n+p)),
      Nat.double(Nat.add(2n, EI.dbln(1n, p))),
      Nat.add(4n, EI.dbln(2n, p)),
      Equal.cong(Nat, Nat, z => Nat.double(z), EI.dbln(1n, 1n+p),
        Nat.add(2n, EI.dbln(1n, p)), e1),
      Equal.trans(Nat, Nat.double(Nat.add(2n, EI.dbln(1n, p))),
        Nat.add(Nat.double(2n), Nat.double(EI.dbln(1n, p))),
        Nat.add(4n, EI.dbln(2n, p)),
        FU.FU.double_add(2n, EI.dbln(1n, p)), {==}))
  Equal.trans(Nat, EI.dbln(3n, 1n+p), Nat.double(EI.dbln(2n, 1n+p)),
    Nat.add(8n, EI.dbln(3n, p)),
    Equal.cong(Nat, Nat, z => Nat.double(z), EI.dbln(2n, 1n+p),
      Nat.add(4n, EI.dbln(2n, p)), e2),
    Equal.trans(Nat, Nat.double(Nat.add(4n, EI.dbln(2n, p))),
      Nat.add(Nat.double(4n), Nat.double(EI.dbln(2n, p))),
      Nat.add(8n, EI.dbln(3n, p)),
      FU.FU.double_add(4n, EI.dbln(2n, p)), {==}))

# A value times eight is the value doubled three times.
def EI.mul8r(+x: Nat) -> {Nat.mul(x, 8n) == EI.dbln(3n, x) : Nat}:
  match x:
    case 0n:
      Equal.sym(Nat, EI.dbln(3n, 0n), 0n, EI.dbln_zero(3n))
    case 1n++p:
      +ih : {Nat.mul(p, 8n) == EI.dbln(3n, p) : Nat} = EI.mul8r(p)
      Equal.trans(Nat, Nat.mul(1n+p, 8n), Nat.add(8n, Nat.mul(p, 8n)),
        EI.dbln(3n, 1n+p),
        {==},
        Equal.trans(Nat, Nat.add(8n, Nat.mul(p, 8n)),
          Nat.add(8n, EI.dbln(3n, p)), EI.dbln(3n, 1n+p),
          Equal.cong(Nat, Nat, z => Nat.add(8n, z), Nat.mul(p, 8n),
            EI.dbln(3n, p), ih),
          Equal.sym(Nat, EI.dbln(3n, 1n+p), Nat.add(8n, EI.dbln(3n, p)),
            EI.dbln3_succ(p))))

# Eight times a value is the value doubled three times.
def EI.mul8l(+y: Nat) -> {Nat.mul(8n, y) == EI.dbln(3n, y) : Nat}:
  Equal.trans(Nat, Nat.mul(8n, y), Nat.mul(y, 8n), EI.dbln(3n, y),
    EI.mul_comm(8n, y), EI.mul8r(y))

# Doubling both sides keeps a bound.
def EI.double_le(+a: Nat, +b: Nat,
    +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(Nat.double(a), Nat.double(b)),
    Nat.is_le(Nat.add(a, a), Nat.add(b, b)), True{},
    Equal.trans(Bool, Nat.is_le(Nat.double(a), Nat.double(b)),
      Nat.is_le(Nat.add(a, a), Nat.double(b)),
      Nat.is_le(Nat.add(a, a), Nat.add(b, b)),
      Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.double(b)),
        Nat.double(a), Nat.add(a, a), FT.FT.double_eq_add(a)),
      Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(a, a), z),
        Nat.double(b), Nat.add(b, b), FT.FT.double_eq_add(b))),
    FT.FT.nat_add_le_add(a, b, a, b, h, h))

# `k` doublings keep a bound.
def EI.dbln_le(+k: Nat, +x: Nat, +y: Nat,
    +h: {Nat.is_le(x, y) == True{} : Bool}) ->
  {Nat.is_le(EI.dbln(k, x), EI.dbln(k, y)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++kp:
      EI.double_le(EI.dbln(kp, x), EI.dbln(kp, y), EI.dbln_le(kp, x, y, h))

# A power of two grows with its exponent.
def EI.pow2_le_add(+k: Nat, +d: Nat) ->
  {Nat.is_le(FT.FT.pow2(d), FT.FT.pow2(Nat.add(k, d))) == True{} : Bool}:
  match k:
    case 0n:
      NatProof.Nat.is_le_refl(FT.FT.pow2(d))
    case 1n++kp:
      NatProof.Nat.is_le_trans(FT.FT.pow2(d), FT.FT.pow2(Nat.add(kp, d)),
        FT.FT.pow2(Nat.add(1n+kp, d)),
        EI.pow2_le_add(kp, d),
        FT.FT.nat_le_add_l(FT.FT.pow2(Nat.add(kp, d)),
          FT.FT.pow2(Nat.add(kp, d))))

# Doubling a value below `2^l` stays below `2^(l+1)`.
def EI.double_lt_pow2(+l: Nat, +x: Nat,
    +h: {Nat.is_lt(x, FT.FT.pow2(l)) == True{} : Bool}) ->
  {Nat.is_lt(Nat.double(x), FT.FT.pow2(1n+l)) == True{} : Bool}:
  +h1 : {Nat.is_le(Nat.add(1n, x), FT.FT.pow2(l)) == True{} : Bool} =
    FT.FT.nat_le_succ_of_lt(x, FT.FT.pow2(l), h)
  +h2 : {Nat.is_le(Nat.add(Nat.add(1n, x), Nat.add(1n, x)),
           FT.FT.pow2(1n+l)) == True{} : Bool} =
    FT.FT.nat_add_le_add(Nat.add(1n, x), FT.FT.pow2(l), Nat.add(1n, x),
      FT.FT.pow2(l), h1, h1)
  +e1 : {Nat.add(Nat.add(1n, x), Nat.add(1n, x))
         == Nat.add(1n, Nat.add(1n, Nat.add(x, x))) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(1n, x), Nat.add(1n, x)),
      Nat.add(1n, Nat.add(x, Nat.add(1n, x))),
      Nat.add(1n, Nat.add(1n, Nat.add(x, x))),
      NatProof.NatPrf.add_assoc(1n, x, Nat.add(1n, x)),
      Equal.cong(Nat, Nat, z => Nat.add(1n, z),
        Nat.add(x, Nat.add(1n, x)), Nat.add(1n, Nat.add(x, x)),
        Equal.trans(Nat, Nat.add(x, Nat.add(1n, x)),
          Nat.add(Nat.add(x, 1n), x), Nat.add(1n, Nat.add(x, x)),
          Equal.sym(Nat, Nat.add(Nat.add(x, 1n), x),
            Nat.add(x, Nat.add(1n, x)), NatProof.NatPrf.add_assoc(x, 1n, x)),
          Equal.trans(Nat, Nat.add(Nat.add(x, 1n), x),
            Nat.add(Nat.add(1n, x), x), Nat.add(1n, Nat.add(x, x)),
            Equal.cong(Nat, Nat, z => Nat.add(z, x), Nat.add(x, 1n),
              Nat.add(1n, x), NatProof.NatPrf.add_comm(x, 1n)),
            NatProof.NatPrf.add_assoc(1n, x, x)))))
  +h3 : {Nat.is_le(Nat.add(1n, Nat.add(1n, Nat.add(x, x))),
           FT.FT.pow2(1n+l)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.add(1n, Nat.add(1n, Nat.add(x, x))), FT.FT.pow2(1n+l)),
      Nat.is_le(Nat.add(Nat.add(1n, x), Nat.add(1n, x)), FT.FT.pow2(1n+l)),
      True{},
      Equal.sym(Bool,
        Nat.is_le(Nat.add(Nat.add(1n, x), Nat.add(1n, x)), FT.FT.pow2(1n+l)),
        Nat.is_le(Nat.add(1n, Nat.add(1n, Nat.add(x, x))),
          FT.FT.pow2(1n+l)),
        Equal.cong(Nat, Bool, z => Nat.is_le(z, FT.FT.pow2(1n+l)),
          Nat.add(Nat.add(1n, x), Nat.add(1n, x)),
          Nat.add(1n, Nat.add(1n, Nat.add(x, x))), e1)),
      h2)
  +h4 : {Nat.is_le(Nat.add(1n, Nat.add(x, x)), FT.FT.pow2(1n+l)) == True{}
         : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(1n, Nat.add(x, x)),
      Nat.add(1n, Nat.add(1n, Nat.add(x, x))), FT.FT.pow2(1n+l),
      NatProof.Nat.is_le_of_lt(Nat.add(1n, Nat.add(x, x)),
        Nat.add(1n, Nat.add(1n, Nat.add(x, x))),
        NatProof.Nat.is_lt_succ_self(Nat.add(1n, Nat.add(x, x)))),
      h3)
  +h5 : {Nat.is_lt(Nat.add(x, x), FT.FT.pow2(1n+l)) == True{} : Bool} =
    EP.EP.lt_of_succ_le(Nat.add(x, x), FT.FT.pow2(1n+l), h4)
  Equal.trans(Bool, Nat.is_lt(Nat.double(x), FT.FT.pow2(1n+l)),
    Nat.is_lt(Nat.add(x, x), FT.FT.pow2(1n+l)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(1n+l)),
      Nat.double(x), Nat.add(x, x), FT.FT.double_eq_add(x)),
    h5)

# `k` doublings stay below the power of two `k` steps up.
def EI.dbln_lt_pow2(+k: Nat, +l: Nat, +x: Nat,
    +h: {Nat.is_lt(x, FT.FT.pow2(l)) == True{} : Bool}) ->
  {Nat.is_lt(EI.dbln(k, x), FT.FT.pow2(Nat.add(k, l))) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++kp:
      EI.double_lt_pow2(Nat.add(kp, l), EI.dbln(kp, x),
        EI.dbln_lt_pow2(kp, l, x, h))

# A Nat bound below `2^d` and a U32 word naming `2^d` give the U32 comparison.
def EI.lt_pow2_u32(+d: Nat, +u: U32, +p: U32,
    +ep: {U32.to_nat(p) == FT.FT.pow2(d) : Nat},
    +h: {Nat.is_lt(U32.to_nat(u), FT.FT.pow2(d)) == True{} : Bool}) ->
  {U32.is_lt(u, p) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(u, p), Nat.is_lt(U32.to_nat(u), U32.to_nat(p)),
    True{},
    FU.FU.u32_is_lt_nat(u, p),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(u), U32.to_nat(p)),
      Nat.is_lt(U32.to_nat(u), FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(u), z),
        U32.to_nat(p), FT.FT.pow2(d), ep),
      h))

# Eight in a U32 has four bits clear.
def EI.zf8() -> {Arr.Arr.u32_zero_from(4n, 8) == True{} : Bool}:
  {==}

# A Nat bound below `2^d` from a U32 comparison against that power of two.
def EI.nat_lt_of_u32(+d: Nat, +u: U32, +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +h: {U32.is_lt(u, Arr.Arr.pow2_u32(d)) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(u), FT.FT.pow2(d)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(u), FT.FT.pow2(d)),
    Nat.is_lt(U32.to_nat(u), U32.to_nat(Arr.Arr.pow2_u32(d))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(u), z), FT.FT.pow2(d),
      U32.to_nat(Arr.Arr.pow2_u32(d)),
      Equal.sym(Nat, U32.to_nat(Arr.Arr.pow2_u32(d)), FT.FT.pow2(d),
        EI.to_nat_pow2_u32(d, hd))),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(u), U32.to_nat(Arr.Arr.pow2_u32(d))),
      U32.is_lt(u, Arr.Arr.pow2_u32(d)), True{},
      Equal.sym(Bool, U32.is_lt(u, Arr.Arr.pow2_u32(d)),
        Nat.is_lt(U32.to_nat(u), U32.to_nat(Arr.Arr.pow2_u32(d))),
        FU.FU.u32_is_lt_nat(u, Arr.Arr.pow2_u32(d))),
      h))

# `2^30` in the 32-bit form is the literal the layout bounds use.
def EI.pow2_u32_30() -> {Arr.Arr.pow2_u32(30n) == 1073741824 : U32}:
  {==}

# A comparison below `2^30` written with the power of two is below the literal.
def EI.lt30_f(+u: U32,
    +h: {U32.is_lt(u, Arr.Arr.pow2_u32(30n)) == True{} : Bool}) ->
  {U32.is_lt(u, 1073741824) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(u, 1073741824),
    U32.is_lt(u, Arr.Arr.pow2_u32(30n)), True{},
    Equal.cong(U32, Bool, z => U32.is_lt(u, z), Arr.Arr.pow2_u32(30n),
      1073741824, EI.pow2_u32_30()),
    h)

# The value of eight times a bucket number.
def EI.mul8_val(+b: U32, +hz: {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool}) ->
  {U32.to_nat(U32.mul(b, 8)) == EI.dbln(3n, U32.to_nat(b)) : Nat}:
  +e : {U32.to_nat(U32.mul(b, 8))
        == Nat.mul(U32.to_nat(b), U32.to_nat(8)) : Nat} =
    FM.FM.u32_mul_nat(b, 8, 23n, 4n, hz, EI.zf8(), {==})
  Equal.trans(Nat, U32.to_nat(U32.mul(b, 8)),
    Nat.mul(U32.to_nat(b), 8n), EI.dbln(3n, U32.to_nat(b)),
    Equal.trans(Nat, U32.to_nat(U32.mul(b, 8)),
      Nat.mul(U32.to_nat(b), U32.to_nat(8)), Nat.mul(U32.to_nat(b), 8n), e,
      {==}),
    EI.mul8r(U32.to_nat(b)))

# The table size is eight times the bucket count.
def EI.tt_size_val(+c: U32,
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool}) ->
  {U32.to_nat(Geo.tt_size(c)) == EI.dbln(3n, U32.to_nat(Geo.ttb(c))) : Nat}:
  +e : {U32.to_nat(Geo.tt_size(c))
        == Nat.mul(U32.to_nat(8), U32.to_nat(Geo.ttb(c))) : Nat} =
    FM.FM.u32_mul_nat(8, Geo.ttb(c), 4n, 23n, EI.zf8(), hzt, {==})
  Equal.trans(Nat, U32.to_nat(Geo.tt_size(c)),
    Nat.mul(8n, U32.to_nat(Geo.ttb(c))),
    EI.dbln(3n, U32.to_nat(Geo.ttb(c))),
    Equal.trans(Nat, U32.to_nat(Geo.tt_size(c)),
      Nat.mul(U32.to_nat(8), U32.to_nat(Geo.ttb(c))),
      Nat.mul(8n, U32.to_nat(Geo.ttb(c))), e, {==}),
    EI.mul8l(U32.to_nat(Geo.ttb(c))))

# A bucket number is followed by at most eight cells before the table size.
def EI.bucket_bound(+c: U32, +b: U32,
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), 8n),
     EI.dbln(3n, U32.to_nat(Geo.ttb(c)))) == True{} : Bool}:
  +hn : {Nat.is_lt(U32.to_nat(b), U32.to_nat(Geo.ttb(c))) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), U32.to_nat(Geo.ttb(c))),
      U32.is_lt(b, Geo.ttb(c)), True{},
      Equal.sym(Bool, U32.is_lt(b, Geo.ttb(c)),
        Nat.is_lt(U32.to_nat(b), U32.to_nat(Geo.ttb(c))),
        FU.FU.u32_is_lt_nat(b, Geo.ttb(c))),
      hb)
  +hs : {Nat.is_le(Nat.add(1n, U32.to_nat(b)), U32.to_nat(Geo.ttb(c)))
         == True{} : Bool} =
    FT.FT.nat_le_succ_of_lt(U32.to_nat(b), U32.to_nat(Geo.ttb(c)), hn)
  +hd : {Nat.is_le(EI.dbln(3n, Nat.add(1n, U32.to_nat(b))),
             EI.dbln(3n, U32.to_nat(Geo.ttb(c)))) == True{} : Bool} =
    EI.dbln_le(3n, Nat.add(1n, U32.to_nat(b)), U32.to_nat(Geo.ttb(c)), hs)
  Equal.trans(Bool,
    Nat.is_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), 8n),
      EI.dbln(3n, U32.to_nat(Geo.ttb(c)))),
    Nat.is_le(EI.dbln(3n, Nat.add(1n, U32.to_nat(b))),
      EI.dbln(3n, U32.to_nat(Geo.ttb(c)))),
    True{},
    Equal.sym(Bool,
      Nat.is_le(EI.dbln(3n, Nat.add(1n, U32.to_nat(b))),
        EI.dbln(3n, U32.to_nat(Geo.ttb(c)))),
      Nat.is_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), 8n),
        EI.dbln(3n, U32.to_nat(Geo.ttb(c)))),
      Equal.cong(Nat, Bool,
        z => Nat.is_le(z, EI.dbln(3n, U32.to_nat(Geo.ttb(c)))),
        EI.dbln(3n, Nat.add(1n, U32.to_nat(b))),
        Nat.add(EI.dbln(3n, U32.to_nat(b)), 8n),
        Equal.trans(Nat, EI.dbln(3n, Nat.add(1n, U32.to_nat(b))),
          Nat.add(8n, EI.dbln(3n, U32.to_nat(b))),
          Nat.add(EI.dbln(3n, U32.to_nat(b)), 8n),
          EI.dbln3_succ(U32.to_nat(b)),
          NatProof.NatPrf.add_comm(8n, EI.dbln(3n, U32.to_nat(b)))))),
    hd)


# ---------------------------------------------------------------------------
# The bucket count and the table size
# ---------------------------------------------------------------------------

# `2^23` in the 32-bit form.
def EI.pow2_u32_23() -> {Arr.Arr.pow2_u32(23n) == 8388608 : U32}:
  {==}

# A value below `2^23` has every bit from position 23 up clear.
def EI.zf23_of_lt(+b: U32,
    +h: {U32.is_lt(b, 8388608) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool}:
  +hp : {U32.is_lt(b, Arr.Arr.pow2_u32(23n)) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(b, Arr.Arr.pow2_u32(23n)),
      U32.is_lt(b, 8388608), True{},
      Equal.cong(U32, Bool, z => U32.is_lt(b, z), Arr.Arr.pow2_u32(23n),
        8388608, EI.pow2_u32_23()),
      h)
  +hn : {Nat.is_lt(U32.to_nat(b), FT.FT.pow2(23n)) == True{} : Bool} =
    EI.nat_lt_of_u32(23n, b, {==}, hp)
  FT.FT.u32_zero_from_of_to_nat_lt(23n, b, hn)

# The exact flag of the bucket-count choice: `A.ge01(c, 1025)` is 0 or 1.
def EI.ge01_bv(+c: U32,
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool}) ->
  {A.ge01(c, 1025) == FA.FA.b01(U32.is_ge(c, 1025)) : U32}:
  FA.FA.ge01_eq(c, 1025, hc, {==})

# Above 1024 candidates the bucket count is `2^22`.
def EI.ttb_hi(+c: U32, +hge: {A.ge01(c, 1025) == 1 : U32}) ->
  {Geo.ttb(c) == 4194304 : U32}:
  +e : {Geo.ttb(c) == A.sel(1, 4194304, 1048576) : U32} =
    Equal.cong(U32, U32, z => A.sel(z, 4194304, 1048576), A.ge01(c, 1025), 1,
      hge)
  Equal.trans(U32, Geo.ttb(c), A.sel(1, 4194304, 1048576), 4194304, e,
    FA.FA.sel_true(4194304, 1048576))

# Up to 1024 candidates the bucket count is `2^20`.
def EI.ttb_lo(+c: U32, +hge: {A.ge01(c, 1025) == 0 : U32}) ->
  {Geo.ttb(c) == 1048576 : U32}:
  +e : {Geo.ttb(c) == A.sel(0, 4194304, 1048576) : U32} =
    Equal.cong(U32, U32, z => A.sel(z, 4194304, 1048576), A.ge01(c, 1025), 0,
      hge)
  Equal.trans(U32, Geo.ttb(c), A.sel(0, 4194304, 1048576), 1048576, e,
    FA.FA.sel_false(4194304, 1048576))

# The bucket count has every bit from 23 up clear, in either case.
def EI.ttb_zf_go(+c: U32, +bv: Bool,
    +hge: {A.ge01(c, 1025) == FA.FA.b01(bv) : U32}) ->
  {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool}:
  match bv:
    case True{}:
      +e : {Geo.ttb(c) == 4194304 : U32} = EI.ttb_hi(c, hge)
      Equal.trans(Bool, Arr.Arr.u32_zero_from(23n, Geo.ttb(c)),
        Arr.Arr.u32_zero_from(23n, 4194304), True{},
        Equal.cong(U32, Bool, z => Arr.Arr.u32_zero_from(23n, z),
          Geo.ttb(c), 4194304, e),
        {==})
    case False{}:
      +e : {Geo.ttb(c) == 1048576 : U32} = EI.ttb_lo(c, hge)
      Equal.trans(Bool, Arr.Arr.u32_zero_from(23n, Geo.ttb(c)),
        Arr.Arr.u32_zero_from(23n, 1048576), True{},
        Equal.cong(U32, Bool, z => Arr.Arr.u32_zero_from(23n, z),
          Geo.ttb(c), 1048576, e),
        {==})

def EI.ttb_zf(+c: U32,
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool}:
  EI.ttb_zf_go(c, U32.is_ge(c, 1025), EI.ge01_bv(c, hc))

# The bucket count is below `2^23`, in either case.
def EI.ttb_lt23_go(+c: U32, +bv: Bool,
    +hge: {A.ge01(c, 1025) == FA.FA.b01(bv) : U32}) ->
  {U32.is_lt(Geo.ttb(c), 8388608) == True{} : Bool}:
  match bv:
    case True{}:
      Equal.trans(Bool, U32.is_lt(Geo.ttb(c), 8388608),
        U32.is_lt(4194304, 8388608), True{},
        Equal.cong(U32, Bool, z => U32.is_lt(z, 8388608), Geo.ttb(c),
          4194304, EI.ttb_hi(c, hge)),
        {==})
    case False{}:
      Equal.trans(Bool, U32.is_lt(Geo.ttb(c), 8388608),
        U32.is_lt(1048576, 8388608), True{},
        Equal.cong(U32, Bool, z => U32.is_lt(z, 8388608), Geo.ttb(c),
          1048576, EI.ttb_lo(c, hge)),
        {==})

def EI.ttb_lt23(+c: U32,
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool}) ->
  {U32.is_lt(Geo.ttb(c), 8388608) == True{} : Bool}:
  EI.ttb_lt23_go(c, U32.is_ge(c, 1025), EI.ge01_bv(c, hc))

# A bucket number is below `2^23`, so its bits from 23 up are clear.
def EI.zf23_b(+c: U32, +b: U32,
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool},
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool}:
  EI.zf23_of_lt(b, GL.GL.lt_lt_trans(b, Geo.ttb(c), 8388608, hb,
    EI.ttb_lt23(c, hc)))

# The masked bucket index is a bucket number and names the bucket's first
# cell, with no hypothesis on the bucket count: it is `2^20` or `2^22`, and
# both are powers of two the mask keeps below.
def EI.bucket_mask0_go(+c: U32, +gg: U32, +x: U32, +bv: Bool,
    +hge: {A.ge01(c, 1025) == FA.FA.b01(bv) : U32}) ->
  Arr.Arr.DPair<{U32.is_lt(U32.and(x, U32.sub(Geo.ttb(c), 1)), Geo.ttb(c))
                 == True{} : Bool},
    {U32.add(Geo.off_tt(c, gg),
       U32.mul(U32.and(x, U32.sub(Geo.ttb(c), 1)), 8))
     == EP.EP.bucket(c, gg, U32.and(x, U32.sub(Geo.ttb(c), 1))) : U32}>:
  match bv:
    case True{}:
      EI.bucket_mask22(c, gg, x, EI.ttb_hi(c, hge), {==})
    case False{}:
      EI.bucket_mask(c, gg, x, EI.ttb_lo(c, hge), {==})

def EI.bucket_mask0(+c: U32, +gg: U32, +x: U32,
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool}) ->
  Arr.Arr.DPair<{U32.is_lt(U32.and(x, U32.sub(Geo.ttb(c), 1)), Geo.ttb(c))
                 == True{} : Bool},
    {U32.add(Geo.off_tt(c, gg),
       U32.mul(U32.and(x, U32.sub(Geo.ttb(c), 1)), 8))
     == EP.EP.bucket(c, gg, U32.and(x, U32.sub(Geo.ttb(c), 1))) : U32}>:
  EI.bucket_mask0_go(c, gg, x, U32.is_ge(c, 1025), EI.ge01_bv(c, hc))

# ---------------------------------------------------------------------------
# The cells of a bucket
# ---------------------------------------------------------------------------
#
# A bucket is eight cells: two slots of [key 1, key 2, packed value, witness].
# A slot starts at the bucket's first cell plus `h`, and its four cells are
# `h + 0 .. h + 3`. The facts here are about the Nat values the cells name, so
# the caller keeps every bound symbolic and the checker never expands a power
# of two.

# A Nat comparison is the 32-bit comparison of the same values.
def EI.lt_u32_of_nat(+u: U32, +v: U32,
    +h: {Nat.is_lt(U32.to_nat(u), U32.to_nat(v)) == True{} : Bool}) ->
  {U32.is_lt(u, v) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(u, v),
    Nat.is_lt(U32.to_nat(u), U32.to_nat(v)), True{},
    FU.FU.u32_is_lt_nat(u, v), h)

# A bucket number is followed by at most eight cells before the table size.
def EI.m8_bnd(+c: U32, +b: U32,
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), 8n),
     U32.to_nat(Geo.tt_size(c))) == True{} : Bool}:
  Equal.trans(Bool,
    Nat.is_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), 8n),
      U32.to_nat(Geo.tt_size(c))),
    Nat.is_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), 8n),
      EI.dbln(3n, U32.to_nat(Geo.ttb(c)))),
    True{},
    Equal.cong(Nat, Bool,
      z => Nat.is_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), 8n), z),
      U32.to_nat(Geo.tt_size(c)), EI.dbln(3n, U32.to_nat(Geo.ttb(c))),
      EI.tt_size_val(c, hzt)),
    EI.bucket_bound(c, b, hb, hzt))

# Eight cells fit before the table size, with the eight on the left.
def EI.m8_bnd_l(+c: U32, +b: U32,
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(8n, EI.dbln(3n, U32.to_nat(b))),
     U32.to_nat(Geo.tt_size(c))) == True{} : Bool}:
  Equal.trans(Bool,
    Nat.is_le(Nat.add(8n, EI.dbln(3n, U32.to_nat(b))),
      U32.to_nat(Geo.tt_size(c))),
    Nat.is_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), 8n),
      U32.to_nat(Geo.tt_size(c))),
    True{},
    Equal.cong(Nat, Bool,
      z => Nat.is_le(z, U32.to_nat(Geo.tt_size(c))),
      Nat.add(8n, EI.dbln(3n, U32.to_nat(b))),
      Nat.add(EI.dbln(3n, U32.to_nat(b)), 8n),
      NatProof.NatPrf.add_comm(8n, EI.dbln(3n, U32.to_nat(b)))),
    EI.m8_bnd(c, b, hb, hzt))

# An eight fits below the table size.
def EI.eight_le_tts(+c: U32, +b: U32,
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool}) ->
  {Nat.is_le(8n, U32.to_nat(Geo.tt_size(c))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(8n, Nat.add(8n, EI.dbln(3n, U32.to_nat(b))),
    U32.to_nat(Geo.tt_size(c)),
    Equal.trans(Bool, Nat.is_le(8n, Nat.add(8n, EI.dbln(3n, U32.to_nat(b)))),
      Nat.is_le(8n, Nat.add(EI.dbln(3n, U32.to_nat(b)), 8n)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(8n, z),
        Nat.add(8n, EI.dbln(3n, U32.to_nat(b))),
        Nat.add(EI.dbln(3n, U32.to_nat(b)), 8n),
        NatProof.NatPrf.add_comm(8n, EI.dbln(3n, U32.to_nat(b)))),
      NatProof.Nat.is_le_add_self_l(EI.dbln(3n, U32.to_nat(b)), 8n)),
    EI.m8_bnd_l(c, b, hb, hzt))

# A bucket's first cell is followed by at most eight cells before the size.
def EI.m8_lt_tts(+c: U32, +b: U32,
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool}) ->
  {Nat.is_lt(EI.dbln(3n, U32.to_nat(b)), U32.to_nat(Geo.tt_size(c)))
   == True{} : Bool}:
  NatProof.Nat.is_lt_le_trans(EI.dbln(3n, U32.to_nat(b)),
    Nat.add(8n, EI.dbln(3n, U32.to_nat(b))), U32.to_nat(Geo.tt_size(c)),
    NatProof.Nat.is_lt_succ_of_le(EI.dbln(3n, U32.to_nat(b)),
      Nat.add(7n, EI.dbln(3n, U32.to_nat(b))),
      NatProof.Nat.is_le_add_self_l(7n, EI.dbln(3n, U32.to_nat(b)))),
    EI.m8_bnd_l(c, b, hb, hzt))

# Eight times a bucket number is below `2^30`.
def EI.m8_lt30(+c: U32, +b: U32,
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool}) ->
  {U32.is_lt(U32.mul(b, 8), 1073741824) == True{} : Bool}:
  GL.GL.lt_lt_trans(U32.mul(b, 8), Geo.tt_size(c), 1073741824,
    EI.lt_u32_of_nat(U32.mul(b, 8), Geo.tt_size(c),
      Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(U32.mul(b, 8)), U32.to_nat(Geo.tt_size(c))),
        Nat.is_lt(EI.dbln(3n, U32.to_nat(b)), U32.to_nat(Geo.tt_size(c))),
        True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(Geo.tt_size(c))),
          U32.to_nat(U32.mul(b, 8)), EI.dbln(3n, U32.to_nat(b)),
          EI.mul8_val(b, hbz)),
        EI.m8_lt_tts(c, b, hb, hzt))),
    hsize)

# The value of a bucket's first cell: the table offset plus eight times the
# bucket number.
def EI.bucket_nat(+c: U32, +gg: U32, +b: U32,
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, gg), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool}) ->
  {U32.to_nat(EP.EP.bucket(c, gg, b))
   == Nat.add(U32.to_nat(Geo.off_tt(c, gg)), EI.dbln(3n, U32.to_nat(b)))
   : Nat}:
  Equal.trans(Nat, U32.to_nat(EP.EP.bucket(c, gg, b)),
    Nat.add(U32.to_nat(Geo.off_tt(c, gg)), U32.to_nat(U32.mul(b, 8))),
    Nat.add(U32.to_nat(Geo.off_tt(c, gg)), EI.dbln(3n, U32.to_nat(b))),
    GL.GL.add_nat(Geo.off_tt(c, gg), U32.mul(b, 8), hoff,
      EI.m8_lt30(c, b, hb, hzt, hbz, hsize)),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(Geo.off_tt(c, gg)), z),
      U32.to_nat(U32.mul(b, 8)), EI.dbln(3n, U32.to_nat(b)),
      EI.mul8_val(b, hbz)))

# The table cells of a bucket start below the table size, so they are below
# `2^30`.
def EI.bucket_lt30(+c: U32, +gg: U32, +b: U32,
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, gg), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                     U32.to_nat(Geo.tt_size(c))) : Nat}) ->
  {U32.is_lt(EP.EP.bucket(c, gg, b), 1073741824) == True{} : Bool}:
  GL.GL.lt_lt_trans(EP.EP.bucket(c, gg, b),
    U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)), 1073741824,
    EI.lt_u32_of_nat(EP.EP.bucket(c, gg, b),
      U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)),
      Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(EP.EP.bucket(c, gg, b)),
          U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))),
        Nat.is_lt(
          Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
            EI.dbln(3n, U32.to_nat(b))),
          Nat.add(U32.to_nat(Geo.off_tt(c, gg)), U32.to_nat(Geo.tt_size(c)))),
        True{},
        Equal.trans(Bool,
          Nat.is_lt(U32.to_nat(EP.EP.bucket(c, gg, b)),
            U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))),
          Nat.is_lt(
            Nat.add(U32.to_nat(Geo.off_tt(c, gg)), EI.dbln(3n, U32.to_nat(b))),
            U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))),
          Nat.is_lt(
            Nat.add(U32.to_nat(Geo.off_tt(c, gg)), EI.dbln(3n, U32.to_nat(b))),
            Nat.add(U32.to_nat(Geo.off_tt(c, gg)), U32.to_nat(Geo.tt_size(c)))),
          Equal.cong(Nat, Bool,
            z => Nat.is_lt(z,
              U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))),
            U32.to_nat(EP.EP.bucket(c, gg, b)),
            Nat.add(U32.to_nat(Geo.off_tt(c, gg)), EI.dbln(3n, U32.to_nat(b))),
            EI.bucket_nat(c, gg, b, hb, hzt, hbz, hoff, hsize)),
          Equal.cong(Nat, Bool,
            z => Nat.is_lt(
              Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                EI.dbln(3n, U32.to_nat(b))), z),
            U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c))),
            Nat.add(U32.to_nat(Geo.off_tt(c, gg)), U32.to_nat(Geo.tt_size(c))),
            hoffs_nat)),
        FT.FT.nat_lt_add_l(EI.dbln(3n, U32.to_nat(b)),
          U32.to_nat(Geo.tt_size(c)), U32.to_nat(Geo.off_tt(c, gg)),
          EI.m8_lt_tts(c, b, hb, hzt)))),
    hoffs)

# A bucket's slot start plus its half is still below `2^30`.
def EI.bh_lt30(+c: U32, +gg: U32, +b: U32, +h: U32,
    +hh: {Nat.is_le(U32.to_nat(h), 4n) == True{} : Bool},
    +hh31: {U32.is_lt(h, 1073741824) == True{} : Bool},
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, gg), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                     U32.to_nat(Geo.tt_size(c))) : Nat}) ->
  {U32.is_lt(U32.add(EP.EP.bucket(c, gg, b), h), 1073741824) == True{} : Bool}:
  +hu : {U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), h))
         == Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
              EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), h)),
      Nat.add(U32.to_nat(EP.EP.bucket(c, gg, b)), U32.to_nat(h)),
      Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
        EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)),
      GL.GL.add_nat(EP.EP.bucket(c, gg, b), h,
        EI.bucket_lt30(c, gg, b, hb, hzt, hbz, hoff, hsize, hoffs, hoffs_nat),
        hh31),
      Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(h)),
        U32.to_nat(EP.EP.bucket(c, gg, b)),
        Nat.add(U32.to_nat(Geo.off_tt(c, gg)), EI.dbln(3n, U32.to_nat(b))),
        EI.bucket_nat(c, gg, b, hb, hzt, hbz, hoff, hsize)))
  +hle : {Nat.is_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), U32.to_nat(h)),
             Nat.add(EI.dbln(3n, U32.to_nat(b)), 4n)) == True{} : Bool} =
    FT.FT.nat_add_le_add(EI.dbln(3n, U32.to_nat(b)),
      EI.dbln(3n, U32.to_nat(b)), U32.to_nat(h), 4n,
      NatProof.Nat.is_le_refl(EI.dbln(3n, U32.to_nat(b))), hh)
  +hle2 : {Nat.is_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), 4n),
             Nat.add(7n, EI.dbln(3n, U32.to_nat(b)))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), 4n),
        Nat.add(7n, EI.dbln(3n, U32.to_nat(b)))),
      Nat.is_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), 4n),
        Nat.add(EI.dbln(3n, U32.to_nat(b)), 7n)),
      True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), 4n), z),
        Nat.add(7n, EI.dbln(3n, U32.to_nat(b))),
        Nat.add(EI.dbln(3n, U32.to_nat(b)), 7n),
        NatProof.NatPrf.add_comm(7n, EI.dbln(3n, U32.to_nat(b)))),
      NatProof.Nat.is_le_add_l(4n, 7n, EI.dbln(3n, U32.to_nat(b)), {==}))
  +h24 : {Nat.is_lt(Nat.add(EI.dbln(3n, U32.to_nat(b)), 4n),
             U32.to_nat(Geo.tt_size(c))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(EI.dbln(3n, U32.to_nat(b)), 4n),
      Nat.add(8n, EI.dbln(3n, U32.to_nat(b))), U32.to_nat(Geo.tt_size(c)),
      NatProof.Nat.is_lt_succ_of_le(Nat.add(EI.dbln(3n, U32.to_nat(b)), 4n),
        Nat.add(7n, EI.dbln(3n, U32.to_nat(b))), hle2),
      EI.m8_bnd_l(c, b, hb, hzt))
  +hX : {Nat.is_lt(Nat.add(EI.dbln(3n, U32.to_nat(b)), U32.to_nat(h)),
             U32.to_nat(Geo.tt_size(c))) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(EI.dbln(3n, U32.to_nat(b)),
        U32.to_nat(h)), Nat.add(EI.dbln(3n, U32.to_nat(b)), 4n),
      U32.to_nat(Geo.tt_size(c)), hle, h24)
  +hb2 : {Nat.is_lt(
            Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)),
            Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
              U32.to_nat(Geo.tt_size(c)))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
            EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)),
        Nat.add(U32.to_nat(Geo.off_tt(c, gg)), U32.to_nat(Geo.tt_size(c)))),
      Nat.is_lt(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
          Nat.add(EI.dbln(3n, U32.to_nat(b)), U32.to_nat(h))),
        Nat.add(U32.to_nat(Geo.off_tt(c, gg)), U32.to_nat(Geo.tt_size(c)))),
      True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z, Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
          U32.to_nat(Geo.tt_size(c)))),
        Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
          EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)),
        Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
          Nat.add(EI.dbln(3n, U32.to_nat(b)), U32.to_nat(h))),
        NatProof.NatPrf.add_assoc(U32.to_nat(Geo.off_tt(c, gg)),
          EI.dbln(3n, U32.to_nat(b)), U32.to_nat(h))),
      FT.FT.nat_lt_add_l(Nat.add(EI.dbln(3n, U32.to_nat(b)), U32.to_nat(h)),
        U32.to_nat(Geo.tt_size(c)), U32.to_nat(Geo.off_tt(c, gg)), hX))
  GL.GL.lt_lt_trans(U32.add(EP.EP.bucket(c, gg, b), h),
    U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)), 1073741824,
    EI.lt_u32_of_nat(U32.add(EP.EP.bucket(c, gg, b), h),
      U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)),
      Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), h)),
          U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))),
        Nat.is_lt(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
              EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)),
          Nat.add(U32.to_nat(Geo.off_tt(c, gg)), U32.to_nat(Geo.tt_size(c)))),
        True{},
        Equal.trans(Bool,
          Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), h)),
            U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))),
          Nat.is_lt(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)),
            U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))),
          Nat.is_lt(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)),
            Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
              U32.to_nat(Geo.tt_size(c)))),
          Equal.cong(Nat, Bool,
            z => Nat.is_lt(z,
              U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))),
            U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), h)),
            Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
              EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)), hu),
          Equal.cong(Nat, Bool,
            z => Nat.is_lt(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                  EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)), z),
            U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c))),
            Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
              U32.to_nat(Geo.tt_size(c))), hoffs_nat)),
        hb2)),
    hoffs)

# The value of a table cell in a bucket's slots.
def EI.cell_nat(+c: U32, +gg: U32, +b: U32, +h: U32, +k: U32,
    +hh: {Nat.is_le(U32.to_nat(h), 4n) == True{} : Bool},
    +hk: {Nat.is_le(U32.to_nat(k), 3n) == True{} : Bool},
    +hh30: {U32.is_lt(h, 1073741824) == True{} : Bool},
    +hk30: {U32.is_lt(k, 1073741824) == True{} : Bool},
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, gg), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                     U32.to_nat(Geo.tt_size(c))) : Nat}) ->
  {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k))
   == Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
        EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)), U32.to_nat(k)) : Nat}:
  +eb : {U32.to_nat(EP.EP.bucket(c, gg, b))
         == Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
             EI.dbln(3n, U32.to_nat(b))) : Nat} =
    EI.bucket_nat(c, gg, b, hb, hzt, hbz, hoff, hsize)
  +e2 : {U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), h))
         == Nat.add(U32.to_nat(EP.EP.bucket(c, gg, b)), U32.to_nat(h))
         : Nat} =
    GL.GL.add_nat(EP.EP.bucket(c, gg, b), h,
      EI.bucket_lt30(c, gg, b, hb, hzt, hbz, hoff, hsize, hoffs, hoffs_nat),
      hh30)
  +e3 : {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k))
         == Nat.add(U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), h)),
             U32.to_nat(k)) : Nat} =
    GL.GL.add_nat(U32.add(EP.EP.bucket(c, gg, b), h), k,
      EI.bh_lt30(c, gg, b, h, hh, hh30, hb, hzt, hbz, hoff, hsize, hoffs,
        hoffs_nat),
      hk30)
  Equal.trans(Nat, U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k)),
    Nat.add(U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), h)), U32.to_nat(k)),
    Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
      EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)), U32.to_nat(k)),
    e3,
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(k)),
      U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), h)),
      Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
        EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)),
      Equal.trans(Nat, U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), h)),
        Nat.add(U32.to_nat(EP.EP.bucket(c, gg, b)), U32.to_nat(h)),
        Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
          EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)),
        e2,
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(h)),
          U32.to_nat(EP.EP.bucket(c, gg, b)),
          Nat.add(U32.to_nat(Geo.off_tt(c, gg)), EI.dbln(3n, U32.to_nat(b))),
          eb))))

# A cell in a bucket's slot starts at the table offset or above.
def EI.cell_ge(+c: U32, +gg: U32, +b: U32, +h: U32, +k: U32,
    +hh: {Nat.is_le(U32.to_nat(h), 4n) == True{} : Bool},
    +hk: {Nat.is_le(U32.to_nat(k), 3n) == True{} : Bool},
    +hh30: {U32.is_lt(h, 1073741824) == True{} : Bool},
    +hk30: {U32.is_lt(k, 1073741824) == True{} : Bool},
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, gg), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                     U32.to_nat(Geo.tt_size(c))) : Nat}) ->
  {Nat.is_le(U32.to_nat(Geo.off_tt(c, gg)),
     U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k)))
   == True{} : Bool}:
  +o : Nat = U32.to_nat(Geo.off_tt(c, gg))
  +m : Nat = EI.dbln(3n, U32.to_nat(b))
  +hn : Nat = U32.to_nat(h)
  +kn : Nat = U32.to_nat(k)
  +h1 : {Nat.is_le(o, Nat.add(o, m)) == True{} : Bool} =
    FT.FT.nat_le_add_l(o, m)
  +h2 : {Nat.is_le(Nat.add(o, m), Nat.add(Nat.add(o, m), hn)) == True{}
         : Bool} =
    FT.FT.nat_le_add_l(Nat.add(o, m), hn)
  +h3 : {Nat.is_le(Nat.add(Nat.add(o, m), hn),
             Nat.add(Nat.add(Nat.add(o, m), hn), kn)) == True{} : Bool} =
    FT.FT.nat_le_add_l(Nat.add(Nat.add(o, m), hn), kn)
  Equal.trans(Bool,
    Nat.is_le(U32.to_nat(Geo.off_tt(c, gg)),
      U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k))),
    Nat.is_le(o, Nat.add(Nat.add(Nat.add(o, m), hn), kn)),
    True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(o, z),
      U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k)),
      Nat.add(Nat.add(Nat.add(o, m), hn), kn),
      EI.cell_nat(c, gg, b, h, k, hh, hk, hh30, hk30, hb, hzt, hbz, hoff,
        hsize, hoffs, hoffs_nat)),
    NatProof.Nat.is_le_trans(o, Nat.add(o, m),
      Nat.add(Nat.add(Nat.add(o, m), hn), kn), h1,
      NatProof.Nat.is_le_trans(Nat.add(o, m), Nat.add(Nat.add(o, m), hn),
        Nat.add(Nat.add(Nat.add(o, m), hn), kn), h2, h3)))

# A cell in a bucket's slot is below the table offset plus the table size.
def EI.cell_lt(+c: U32, +gg: U32, +b: U32, +h: U32, +k: U32,
    +hh: {Nat.is_le(U32.to_nat(h), 4n) == True{} : Bool},
    +hk: {Nat.is_le(U32.to_nat(k), 3n) == True{} : Bool},
    +hh30: {U32.is_lt(h, 1073741824) == True{} : Bool},
    +hk30: {U32.is_lt(k, 1073741824) == True{} : Bool},
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, gg), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                     U32.to_nat(Geo.tt_size(c))) : Nat}) ->
  {Nat.is_lt(U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k)),
     Nat.add(U32.to_nat(Geo.off_tt(c, gg)), U32.to_nat(Geo.tt_size(c))))
   == True{} : Bool}:
  +o : Nat = U32.to_nat(Geo.off_tt(c, gg))
  +m : Nat = EI.dbln(3n, U32.to_nat(b))
  +hn : Nat = U32.to_nat(h)
  +kn : Nat = U32.to_nat(k)
  +hle : {Nat.is_le(Nat.add(m, hn), Nat.add(m, 4n)) == True{} : Bool} =
    FT.FT.nat_add_le_add(m, m, hn, 4n, NatProof.Nat.is_le_refl(m), hh)
  +hle2 : {Nat.is_le(Nat.add(m, 4n), Nat.add(7n, m)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.add(m, 4n), Nat.add(7n, m)),
      Nat.is_le(Nat.add(m, 4n), Nat.add(m, 7n)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(m, 4n), z),
        Nat.add(7n, m), Nat.add(m, 7n), NatProof.NatPrf.add_comm(7n, m)),
      NatProof.Nat.is_le_add_l(4n, 7n, m, {==}))
  +h24 : {Nat.is_lt(Nat.add(m, 4n), U32.to_nat(Geo.tt_size(c))) == True{}
         : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(m, 4n), Nat.add(8n, m),
      U32.to_nat(Geo.tt_size(c)),
      NatProof.Nat.is_lt_succ_of_le(Nat.add(m, 4n), Nat.add(7n, m), hle2),
      EI.m8_bnd_l(c, b, hb, hzt))
  +hX : {Nat.is_lt(Nat.add(m, hn), U32.to_nat(Geo.tt_size(c))) == True{}
        : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(m, hn), Nat.add(m, 4n),
      U32.to_nat(Geo.tt_size(c)), hle, h24)
  +hsup : {Nat.is_le(Nat.add(Nat.add(m, hn), kn), Nat.add(m, 7n)) == True{}
           : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.add(Nat.add(m, hn), kn), Nat.add(m, 7n)),
      Nat.is_le(Nat.add(Nat.add(m, hn), kn), Nat.add(Nat.add(m, 4n), 3n)),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(Nat.add(m, hn), kn), z),
        Nat.add(m, 7n), Nat.add(Nat.add(m, 4n), 3n),
        Equal.sym(Nat, Nat.add(Nat.add(m, 4n), 3n), Nat.add(m, 7n),
          NatProof.NatPrf.add_assoc(m, 4n, 3n))),
      FT.FT.nat_add_le_add(Nat.add(m, hn), Nat.add(m, 4n), kn, 3n, hle, hk))
  +h7 : {Nat.is_lt(Nat.add(m, 7n), U32.to_nat(Geo.tt_size(c))) == True{}
        : Bool} =
    EP.EP.lt_of_succ_le(Nat.add(m, 7n), U32.to_nat(Geo.tt_size(c)),
      Equal.trans(Bool,
        Nat.is_le(Nat.add(1n, Nat.add(m, 7n)), U32.to_nat(Geo.tt_size(c))),
        Nat.is_le(Nat.add(m, 8n), U32.to_nat(Geo.tt_size(c))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, U32.to_nat(Geo.tt_size(c))),
          Nat.add(1n, Nat.add(m, 7n)), Nat.add(m, 8n),
          Equal.sym(Nat, Nat.add(m, 8n), Nat.add(1n, Nat.add(m, 7n)),
            NatProof.NatPrf.add_succ(m, 7n))),
        EI.m8_bnd(c, b, hb, hzt)))
  +hXk : {Nat.is_lt(Nat.add(Nat.add(m, hn), kn),
             U32.to_nat(Geo.tt_size(c))) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(Nat.add(m, hn), kn), Nat.add(m, 7n),
      U32.to_nat(Geo.tt_size(c)), hsup, h7)
  +hre : {Nat.add(Nat.add(Nat.add(o, m), hn), kn)
          == Nat.add(o, Nat.add(Nat.add(m, hn), kn)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(Nat.add(o, m), hn), kn),
      Nat.add(Nat.add(o, m), Nat.add(hn, kn)),
      Nat.add(o, Nat.add(Nat.add(m, hn), kn)),
      NatProof.NatPrf.add_assoc(Nat.add(o, m), hn, kn),
      Equal.trans(Nat, Nat.add(Nat.add(o, m), Nat.add(hn, kn)),
        Nat.add(o, Nat.add(m, Nat.add(hn, kn))),
        Nat.add(o, Nat.add(Nat.add(m, hn), kn)),
        NatProof.NatPrf.add_assoc(o, m, Nat.add(hn, kn)),
        Equal.cong(Nat, Nat, z => Nat.add(o, z),
          Nat.add(m, Nat.add(hn, kn)), Nat.add(Nat.add(m, hn), kn),
          Equal.sym(Nat, Nat.add(Nat.add(m, hn), kn),
            Nat.add(m, Nat.add(hn, kn)),
            NatProof.NatPrf.add_assoc(m, hn, kn)))))
  +hbound : {Nat.is_lt(Nat.add(o, Nat.add(Nat.add(m, hn), kn)),
               Nat.add(o, U32.to_nat(Geo.tt_size(c)))) == True{} : Bool} =
    FT.FT.nat_lt_add_l(Nat.add(Nat.add(m, hn), kn),
      U32.to_nat(Geo.tt_size(c)), o, hXk)
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k)),
      Nat.add(o, U32.to_nat(Geo.tt_size(c)))),
    Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), hn), kn),
      Nat.add(o, U32.to_nat(Geo.tt_size(c)))),
    True{},
    Equal.cong(Nat, Bool,
      z => Nat.is_lt(z, Nat.add(o, U32.to_nat(Geo.tt_size(c)))),
      U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k)),
      Nat.add(Nat.add(Nat.add(o, m), hn), kn),
      EI.cell_nat(c, gg, b, h, k, hh, hk, hh30, hk30, hb, hzt, hbz, hoff,
        hsize, hoffs, hoffs_nat)),
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), hn), kn),
        Nat.add(o, U32.to_nat(Geo.tt_size(c)))),
      Nat.is_lt(Nat.add(o, Nat.add(Nat.add(m, hn), kn)),
        Nat.add(o, U32.to_nat(Geo.tt_size(c)))),
      True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z, Nat.add(o, U32.to_nat(Geo.tt_size(c)))),
        Nat.add(Nat.add(Nat.add(o, m), hn), kn),
        Nat.add(o, Nat.add(Nat.add(m, hn), kn)), hre),
      hbound))

# `a < b` gives `1 + a <= b`, the form Nat addition lemmas use.
def EI.is_le_succ_of_lt(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n, a), b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_le(Nat.add(1n, 0n), 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      NatProof.Nat.is_le_zero_l(bp)
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(Nat.add(1n, 1n+ap), 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      NatProof.Nat.is_le_succ(Nat.add(1n, ap), bp,
        EI.is_le_succ_of_lt(ap, bp, h))

# The gap between two bucket numbers is eight cells or more.
def EI.dbln_gap(+b1: U32, +b2: U32,
    +hbb: {U32.is_lt(b1, b2) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(8n, EI.dbln(3n, U32.to_nat(b1))),
     EI.dbln(3n, U32.to_nat(b2))) == True{} : Bool}:
  +hn : {Nat.is_lt(U32.to_nat(b1), U32.to_nat(b2)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(b1), U32.to_nat(b2)),
      U32.is_lt(b1, b2), True{},
      Equal.sym(Bool, U32.is_lt(b1, b2),
        Nat.is_lt(U32.to_nat(b1), U32.to_nat(b2)),
        FU.FU.u32_is_lt_nat(b1, b2)),
      hbb)
  +hs : {Nat.is_le(Nat.add(1n, U32.to_nat(b1)), U32.to_nat(b2)) == True{}
         : Bool} =
    EI.is_le_succ_of_lt(U32.to_nat(b1), U32.to_nat(b2), hn)
  Equal.trans(Bool,
    Nat.is_le(Nat.add(8n, EI.dbln(3n, U32.to_nat(b1))),
      EI.dbln(3n, U32.to_nat(b2))),
    Nat.is_le(EI.dbln(3n, Nat.add(1n, U32.to_nat(b1))),
      EI.dbln(3n, U32.to_nat(b2))),
    True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, EI.dbln(3n, U32.to_nat(b2))),
      Nat.add(8n, EI.dbln(3n, U32.to_nat(b1))),
      EI.dbln(3n, Nat.add(1n, U32.to_nat(b1))),
      Equal.sym(Nat, EI.dbln(3n, Nat.add(1n, U32.to_nat(b1))),
        Nat.add(8n, EI.dbln(3n, U32.to_nat(b1))),
        EI.dbln3_succ(U32.to_nat(b1)))),
    EI.dbln_le(3n, Nat.add(1n, U32.to_nat(b1)), U32.to_nat(b2), hs))

# Two cells of one bucket in different halves: the half orders them.
def EI.idx_halves(+o: Nat, +m: Nat, +h1: U32, +h2: U32, +k1: U32, +k2: U32,
    +hz1: {U32.to_nat(h1) == 0n : Nat},
    +hf2: {U32.to_nat(h2) == 4n : Nat},
    +hk1: {Nat.is_le(U32.to_nat(k1), 3n) == True{} : Bool}) ->
  {Nat.is_lt(
     Nat.add(Nat.add(Nat.add(o, m), U32.to_nat(h1)), U32.to_nat(k1)),
     Nat.add(Nat.add(Nat.add(o, m), U32.to_nat(h2)), U32.to_nat(k2)))
   == True{} : Bool}:
  +e1 : {Nat.add(Nat.add(Nat.add(o, m), U32.to_nat(h1)), U32.to_nat(k1)) == Nat.add(Nat.add(o, m), U32.to_nat(k1)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(k1)), Nat.add(Nat.add(o, m), U32.to_nat(h1)), Nat.add(o, m),
      Equal.trans(Nat, Nat.add(Nat.add(o, m), U32.to_nat(h1)), Nat.add(Nat.add(o, m), 0n), Nat.add(o, m),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(o, m), z), U32.to_nat(h1), 0n, hz1),
        NatProof.NatPrf.add_zero(Nat.add(o, m))))
  +e2 : {Nat.add(Nat.add(Nat.add(o, m), U32.to_nat(h2)), U32.to_nat(k2)) == Nat.add(Nat.add(Nat.add(o, m), 4n), U32.to_nat(k2)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(k2)), Nat.add(Nat.add(o, m), U32.to_nat(h2)),
      Nat.add(Nat.add(o, m), 4n),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(o, m), z), U32.to_nat(h2), 4n, hf2))
  +s1 : {Nat.is_le(Nat.add(Nat.add(o, m), U32.to_nat(k1)), Nat.add(Nat.add(o, m), 3n)) == True{} : Bool} =
    FT.FT.nat_add_le_add(Nat.add(o, m), Nat.add(o, m), U32.to_nat(k1), 3n, NatProof.Nat.is_le_refl(Nat.add(o, m)), hk1)
  +e4 : {Nat.add(Nat.add(o, m), 4n) == Nat.add(1n, Nat.add(Nat.add(o, m), 3n)) : Nat} =
    NatProof.NatPrf.add_succ(Nat.add(o, m), 3n)
  +s2 : {Nat.is_lt(Nat.add(Nat.add(o, m), 3n), Nat.add(Nat.add(o, m), 4n)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(o, m), 3n), Nat.add(Nat.add(o, m), 4n)),
      Nat.is_lt(Nat.add(Nat.add(o, m), 3n), Nat.add(1n, Nat.add(Nat.add(o, m), 3n))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.add(o, m), 3n), z),
        Nat.add(Nat.add(o, m), 4n), Nat.add(1n, Nat.add(Nat.add(o, m), 3n)), e4),
      NatProof.Nat.is_lt_succ_of_le(Nat.add(Nat.add(o, m), 3n), Nat.add(Nat.add(o, m), 3n),
        NatProof.Nat.is_le_refl(Nat.add(Nat.add(o, m), 3n))))
  +s3 : {Nat.is_le(Nat.add(Nat.add(o, m), 4n), Nat.add(Nat.add(Nat.add(o, m), 4n), U32.to_nat(k2)))
         == True{} : Bool} =
    FT.FT.nat_le_add_l(Nat.add(Nat.add(o, m), 4n), U32.to_nat(k2))
  +hmid : {Nat.is_lt(Nat.add(Nat.add(o, m), U32.to_nat(k1)), Nat.add(Nat.add(o, m), 4n)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(Nat.add(o, m), U32.to_nat(k1)), Nat.add(Nat.add(o, m), 3n),
      Nat.add(Nat.add(o, m), 4n), s1, s2)
  +hres : {Nat.is_lt(Nat.add(Nat.add(o, m), U32.to_nat(k1)), Nat.add(Nat.add(Nat.add(o, m), 4n), U32.to_nat(k2)))
           == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(Nat.add(o, m), U32.to_nat(k1)), Nat.add(Nat.add(o, m), 4n),
      Nat.add(Nat.add(Nat.add(o, m), 4n), U32.to_nat(k2)), hmid, s3)
  Equal.trans(Bool,
    Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), U32.to_nat(h1)), U32.to_nat(k1)), Nat.add(Nat.add(Nat.add(o, m), U32.to_nat(h2)), U32.to_nat(k2))),
    Nat.is_lt(Nat.add(Nat.add(o, m), U32.to_nat(k1)), Nat.add(Nat.add(Nat.add(o, m), 4n), U32.to_nat(k2))),
    True{},
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), U32.to_nat(h1)), U32.to_nat(k1)), Nat.add(Nat.add(Nat.add(o, m), U32.to_nat(h2)), U32.to_nat(k2))),
      Nat.is_lt(Nat.add(Nat.add(o, m), U32.to_nat(k1)), Nat.add(Nat.add(Nat.add(o, m), U32.to_nat(h2)), U32.to_nat(k2))),
      Nat.is_lt(Nat.add(Nat.add(o, m), U32.to_nat(k1)), Nat.add(Nat.add(Nat.add(o, m), 4n), U32.to_nat(k2))),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(Nat.add(Nat.add(o, m), U32.to_nat(h2)), U32.to_nat(k2))),
        Nat.add(Nat.add(Nat.add(o, m), U32.to_nat(h1)), U32.to_nat(k1)), Nat.add(Nat.add(o, m), U32.to_nat(k1)), e1),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.add(o, m), U32.to_nat(k1)), z),
        Nat.add(Nat.add(Nat.add(o, m), U32.to_nat(h2)), U32.to_nat(k2)), Nat.add(Nat.add(Nat.add(o, m), 4n), U32.to_nat(k2)), e2)),
    hres)

# Two cells of different buckets: the bucket orders them.
def EI.idx_buckets(+o: Nat, +m1: Nat, +m2: Nat, +h1: U32, +h2: U32,
    +k1: U32, +k2: U32,
    +hh1: {Nat.is_le(U32.to_nat(h1), 4n) == True{} : Bool},
    +hk1: {Nat.is_le(U32.to_nat(k1), 3n) == True{} : Bool},
    +hm: {Nat.is_le(Nat.add(8n, m1), m2) == True{} : Bool}) ->
  {Nat.is_lt(
     Nat.add(Nat.add(Nat.add(o, m1), U32.to_nat(h1)), U32.to_nat(k1)),
     Nat.add(Nat.add(Nat.add(o, m2), U32.to_nat(h2)), U32.to_nat(k2)))
   == True{} : Bool}:
  +s1 : {Nat.is_le(Nat.add(Nat.add(Nat.add(o, m1), U32.to_nat(h1)), U32.to_nat(k1)),
             Nat.add(Nat.add(Nat.add(o, m1), 4n), 3n)) == True{} : Bool} =
    FT.FT.nat_add_le_add(Nat.add(Nat.add(o, m1), U32.to_nat(h1)), Nat.add(Nat.add(o, m1), 4n), U32.to_nat(k1), 3n,
      FT.FT.nat_add_le_add(Nat.add(o, m1), Nat.add(o, m1), U32.to_nat(h1), 4n,
        NatProof.Nat.is_le_refl(Nat.add(o, m1)), hh1),
      hk1)
  +e1 : {Nat.add(Nat.add(Nat.add(o, m1), 4n), 3n) == Nat.add(Nat.add(o, m1), 7n) : Nat} =
    NatProof.NatPrf.add_assoc(Nat.add(o, m1), 4n, 3n)
  +s1b : {Nat.is_le(Nat.add(Nat.add(Nat.add(o, m1), U32.to_nat(h1)), U32.to_nat(k1)), Nat.add(Nat.add(o, m1), 7n))
          == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.add(Nat.add(Nat.add(o, m1), U32.to_nat(h1)),
        U32.to_nat(k1)), Nat.add(Nat.add(o, m1), 7n)),
      Nat.is_le(Nat.add(Nat.add(Nat.add(o, m1), U32.to_nat(h1)),
        U32.to_nat(k1)), Nat.add(Nat.add(Nat.add(o, m1), 4n), 3n)),
      True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_le(Nat.add(Nat.add(Nat.add(o, m1), U32.to_nat(h1)),
          U32.to_nat(k1)), z),
        Nat.add(Nat.add(o, m1), 7n), Nat.add(Nat.add(Nat.add(o, m1), 4n), 3n),
        Equal.sym(Nat, Nat.add(Nat.add(Nat.add(o, m1), 4n), 3n),
          Nat.add(Nat.add(o, m1), 7n), e1)),
      s1)
  +e8 : {Nat.add(m1, 7n) == Nat.add(7n, m1) : Nat} =
    NatProof.NatPrf.add_comm(m1, 7n)
  +h78 : {Nat.is_lt(Nat.add(m1, 7n), Nat.add(8n, m1)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(Nat.add(m1, 7n), Nat.add(8n, m1)),
      Nat.is_lt(Nat.add(7n, m1), Nat.add(8n, m1)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(8n, m1)),
        Nat.add(m1, 7n), Nat.add(7n, m1), e8),
      NatProof.Nat.is_lt_succ_of_le(Nat.add(7n, m1), Nat.add(7n, m1),
        NatProof.Nat.is_le_refl(Nat.add(7n, m1))))
  +hm2 : {Nat.is_lt(Nat.add(m1, 7n), m2) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(m1, 7n), Nat.add(8n, m1), m2, h78, hm)
  +hbound : {Nat.is_lt(Nat.add(o, Nat.add(m1, 7n)), Nat.add(o, m2)) == True{} : Bool} =
    FT.FT.nat_lt_add_l(Nat.add(m1, 7n), m2, o, hm2)
  +e2 : {Nat.add(Nat.add(o, m1), 7n) == Nat.add(o, Nat.add(m1, 7n)) : Nat} =
    NatProof.NatPrf.add_assoc(o, m1, 7n)
  +s2 : {Nat.is_lt(Nat.add(Nat.add(o, m1), 7n), Nat.add(o, m2)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(o, m1), 7n), Nat.add(o, m2)),
      Nat.is_lt(Nat.add(o, Nat.add(m1, 7n)), Nat.add(o, m2)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(o, m2)),
        Nat.add(Nat.add(o, m1), 7n), Nat.add(o, Nat.add(m1, 7n)), e2),
      hbound)
  +hlt1 : {Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m1), U32.to_nat(h1)), U32.to_nat(k1)), Nat.add(o, m2)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(Nat.add(Nat.add(o, m1), U32.to_nat(h1)), U32.to_nat(k1)),
      Nat.add(Nat.add(o, m1), 7n), Nat.add(o, m2), s1b, s2)
  +s3 : {Nat.is_le(Nat.add(o, m2), Nat.add(Nat.add(Nat.add(o, m2), U32.to_nat(h2)), U32.to_nat(k2))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(o, m2), Nat.add(Nat.add(o, m2), U32.to_nat(h2)),
      Nat.add(Nat.add(Nat.add(o, m2), U32.to_nat(h2)), U32.to_nat(k2)), FT.FT.nat_le_add_l(Nat.add(o, m2), U32.to_nat(h2)),
      FT.FT.nat_le_add_l(Nat.add(Nat.add(o, m2), U32.to_nat(h2)), U32.to_nat(k2)))
  NatProof.Nat.is_lt_le_trans(Nat.add(Nat.add(Nat.add(o, m1), U32.to_nat(h1)), U32.to_nat(k1)), Nat.add(o, m2),
    Nat.add(Nat.add(Nat.add(o, m2), U32.to_nat(h2)), U32.to_nat(k2)), hlt1, s3)

# A cell of a lower bucket is not the cell of a higher one.
def EI.cell_ne(+c: U32, +gg: U32, +b1: U32, +h1: U32, +k1: U32,
    +b2: U32, +h2: U32, +k2: U32,
    +e1: {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b1), h1), k1))
          == Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
               EI.dbln(3n, U32.to_nat(b1))), U32.to_nat(h1)),
             U32.to_nat(k1)) : Nat},
    +e2: {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b2), h2), k2))
          == Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
               EI.dbln(3n, U32.to_nat(b2))), U32.to_nat(h2)),
             U32.to_nat(k2)) : Nat},
    +hidx: {Nat.is_lt(
              Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                   EI.dbln(3n, U32.to_nat(b1))), U32.to_nat(h1)),
                 U32.to_nat(k1)),
              Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                   EI.dbln(3n, U32.to_nat(b2))), U32.to_nat(h2)),
                 U32.to_nat(k2))) == True{} : Bool}) ->
  {U32.is_eq(U32.add(U32.add(EP.EP.bucket(c, gg, b1), h1), k1),
     U32.add(U32.add(EP.EP.bucket(c, gg, b2), h2), k2)) == False{} : Bool}:
  GL.GL.ne_idx(U32.add(U32.add(EP.EP.bucket(c, gg, b1), h1), k1),
    U32.add(U32.add(EP.EP.bucket(c, gg, b2), h2), k2),
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b1), h1), k1)),
        U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b2), h2), k2))),
      Nat.is_lt(
        Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
             EI.dbln(3n, U32.to_nat(b1))), U32.to_nat(h1)), U32.to_nat(k1)),
        Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
             EI.dbln(3n, U32.to_nat(b2))), U32.to_nat(h2)), U32.to_nat(k2))),
      True{},
      Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b1), h1), k1)),
          U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b2), h2), k2))),
        Nat.is_lt(
          Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
               EI.dbln(3n, U32.to_nat(b1))), U32.to_nat(h1)), U32.to_nat(k1)),
          U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b2), h2), k2))),
        Nat.is_lt(
          Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
               EI.dbln(3n, U32.to_nat(b1))), U32.to_nat(h1)), U32.to_nat(k1)),
          Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
               EI.dbln(3n, U32.to_nat(b2))), U32.to_nat(h2)), U32.to_nat(k2))),
        Equal.cong(Nat, Bool,
          z => Nat.is_lt(z,
            U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b2), h2), k2))),
          U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b1), h1), k1)),
          Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
               EI.dbln(3n, U32.to_nat(b1))), U32.to_nat(h1)), U32.to_nat(k1)),
          e1),
        Equal.cong(Nat, Bool,
          z => Nat.is_lt(
            Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                 EI.dbln(3n, U32.to_nat(b1))), U32.to_nat(h1)),
               U32.to_nat(k1)), z),
          U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b2), h2), k2)),
          Nat.add(Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
               EI.dbln(3n, U32.to_nat(b2))), U32.to_nat(h2)), U32.to_nat(k2)),
          e2)),
      hidx))

# ---------------------------------------------------------------------------
# The array depth and powers of two
# ---------------------------------------------------------------------------
#
# Every cell index of the array is below `2^d` for its depth `d`, and the
# layout keeps every region below `2^30`. The facts below turn bounds of the
# form `to_nat(x) < 2^d` into the 32-bit comparisons the cell arithmetic uses,
# and give the value of a run cell `off + j`.

# `2^k <= 2^j` grows with the exponent.
def EI.pow2_le(+k: Nat, +j: Nat,
    +h: {Nat.is_le(k, j) == True{} : Bool}) ->
  {Nat.is_le(FT.FT.pow2(k), FT.FT.pow2(j)) == True{} : Bool}:
  match k j:
    case 0n 0n:
      NatProof.Nat.is_le_refl(1n)
    case 0n 1n+jp:
      NatProof.Nat.is_le_trans(1n, FT.FT.pow2(jp),
        Nat.add(FT.FT.pow2(jp), FT.FT.pow2(jp)), FT.FT.pow2_pos(jp),
        FT.FT.nat_le_add_l(FT.FT.pow2(jp), FT.FT.pow2(jp)))
    case 1n+kp 0n:
      Empty.absurd({Nat.is_le(FT.FT.pow2(1n+kp), 1n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+kp 1n+jp:
      +hi : {Nat.is_le(FT.FT.pow2(kp), FT.FT.pow2(jp)) == True{} : Bool} =
        EI.pow2_le(kp, jp, NatProof.Nat.is_le_succ_inv(kp, jp, h))
      FT.FT.nat_add_le_add(FT.FT.pow2(kp), FT.FT.pow2(jp),
        FT.FT.pow2(kp), FT.FT.pow2(jp), hi, hi)

# The 32-bit `2^d` for `d <= 30` is at most `2^30`.
def EI.pow2_u32_le30(+d: Nat,
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}) ->
  {U32.is_le(Arr.Arr.pow2_u32(d), 1073741824) == True{} : Bool}:
  +hle : {Nat.is_le(FT.FT.pow2(d), FT.FT.pow2(30n)) == True{} : Bool} =
    EI.pow2_le(d, 30n, hd30)
  +e2 : {U32.to_nat(Arr.Arr.pow2_u32(30n)) == FT.FT.pow2(30n) : Nat} =
    EI.to_nat_pow2_u32(30n, {==})
  +r1 : {Nat.is_le(U32.to_nat(Arr.Arr.pow2_u32(d)),
                   U32.to_nat(Arr.Arr.pow2_u32(30n)))
         == Nat.is_le(FT.FT.pow2(d), U32.to_nat(Arr.Arr.pow2_u32(30n)))
         : Bool} =
    Equal.cong(Nat, Bool,
      z => Nat.is_le(z, U32.to_nat(Arr.Arr.pow2_u32(30n))),
      U32.to_nat(Arr.Arr.pow2_u32(d)), FT.FT.pow2(d),
      EI.to_nat_pow2_u32(d, hd))
  +r2 : {Nat.is_le(FT.FT.pow2(d), U32.to_nat(Arr.Arr.pow2_u32(30n)))
         == Nat.is_le(FT.FT.pow2(d), FT.FT.pow2(30n)) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_le(FT.FT.pow2(d), z),
      U32.to_nat(Arr.Arr.pow2_u32(30n)), FT.FT.pow2(30n), e2)
  +hn : {Nat.is_le(U32.to_nat(Arr.Arr.pow2_u32(d)),
                   U32.to_nat(Arr.Arr.pow2_u32(30n))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(U32.to_nat(Arr.Arr.pow2_u32(d)),
        U32.to_nat(Arr.Arr.pow2_u32(30n))),
      Nat.is_le(FT.FT.pow2(d), U32.to_nat(Arr.Arr.pow2_u32(30n))),
      True{}, r1,
      Equal.trans(Bool,
        Nat.is_le(FT.FT.pow2(d), U32.to_nat(Arr.Arr.pow2_u32(30n))),
        Nat.is_le(FT.FT.pow2(d), FT.FT.pow2(30n)), True{}, r2, hle))
  Equal.trans(Bool,
    U32.is_le(Arr.Arr.pow2_u32(d), 1073741824),
    U32.is_le(Arr.Arr.pow2_u32(d), Arr.Arr.pow2_u32(30n)), True{},
    Equal.cong(U32, Bool, z => U32.is_le(Arr.Arr.pow2_u32(d), z),
      Arr.Arr.pow2_u32(30n), 1073741824, EI.pow2_u32_30()),
    Equal.trans(Bool,
      U32.is_le(Arr.Arr.pow2_u32(d), Arr.Arr.pow2_u32(30n)),
      Nat.is_le(U32.to_nat(Arr.Arr.pow2_u32(d)),
        U32.to_nat(Arr.Arr.pow2_u32(30n))), True{},
      FU.FU.u32_is_le_nat(Arr.Arr.pow2_u32(d), Arr.Arr.pow2_u32(30n)), hn))

# A cell below `2^d` is below `2^30` in the 32-bit comparison.
def EI.u32_lt30_of_nat(+d: Nat, +u: U32,
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +h: {Nat.is_lt(U32.to_nat(u), FT.FT.pow2(d)) == True{} : Bool}) ->
  {U32.is_lt(u, 1073741824) == True{} : Bool}:
  +hpu : {U32.is_lt(u, Arr.Arr.pow2_u32(d)) == True{} : Bool} =
    EI.lt_pow2_u32(d, u, Arr.Arr.pow2_u32(d), EI.to_nat_pow2_u32(d, hd), h)
  GL.GL.lt_le_trans(u, Arr.Arr.pow2_u32(d), 1073741824, hpu,
    EI.pow2_u32_le30(d, hd30, hd))

# The value of a run cell `off + j`, where every index is below `2^d`.
def EI.at_nat(+d: Nat, +off: U32, +j: Nat,
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hoff: {Nat.is_lt(U32.to_nat(off), FT.FT.pow2(d)) == True{} : Bool},
    +hj: {Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool}) ->
  {U32.to_nat(EP.EP.at(off, j)) == Nat.add(U32.to_nat(off), j) : Nat}:
  +hnj : {U32.to_nat(U32.from_nat(j)) == j : Nat} =
    FT.FT.u32_to_nat_from_nat(d, j, hd, hj)
  +hj2 : {Nat.is_lt(U32.to_nat(U32.from_nat(j)), FT.FT.pow2(d)) == True{}
         : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.from_nat(j)), FT.FT.pow2(d)),
      Nat.is_lt(j, FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
        U32.to_nat(U32.from_nat(j)), j, hnj), hj)
  +hfj : {U32.is_lt(U32.from_nat(j), 1073741824) == True{} : Bool} =
    EI.u32_lt30_of_nat(d, U32.from_nat(j), hd30, hd, hj2)
  +hfo : {U32.is_lt(off, 1073741824) == True{} : Bool} =
    EI.u32_lt30_of_nat(d, off, hd30, hd, hoff)
  +ea : {U32.to_nat(U32.add(off, U32.from_nat(j)))
         == Nat.add(U32.to_nat(off), U32.to_nat(U32.from_nat(j))) : Nat} =
    GL.GL.add_nat(off, U32.from_nat(j), hfo, hfj)
  Equal.trans(Nat, U32.to_nat(U32.add(off, U32.from_nat(j))),
    Nat.add(U32.to_nat(off), U32.to_nat(U32.from_nat(j))),
    Nat.add(U32.to_nat(off), j), ea,
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(off), z),
      U32.to_nat(U32.from_nat(j)), j, hnj))

# A run cell `off + j` is below `lim` when the Nat sum is.
def EI.at_lt(+d: Nat, +off: U32, +j: Nat, +lim: U32,
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hoff: {Nat.is_lt(U32.to_nat(off), FT.FT.pow2(d)) == True{} : Bool},
    +hj: {Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool},
    +hlt: {Nat.is_lt(Nat.add(U32.to_nat(off), j), U32.to_nat(lim)) == True{}
          : Bool}) ->
  {Nat.is_lt(U32.to_nat(EP.EP.at(off, j)), U32.to_nat(lim)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(EP.EP.at(off, j)), U32.to_nat(lim)),
    Nat.is_lt(Nat.add(U32.to_nat(off), j), U32.to_nat(lim)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(lim)),
      U32.to_nat(EP.EP.at(off, j)), Nat.add(U32.to_nat(off), j),
      EI.at_nat(d, off, j, hd30, hd, hoff, hj)),
    hlt)

# ---------------------------------------------------------------------------
# Writing one slot
# ---------------------------------------------------------------------------
#
# The insert writes the four cells of a slot in order. `vset1` .. `vset4` are
# the views after 1 .. 4 writes, so a caller can name the state the code builds
# with four `Array.set`s.

def EI.vset1(+t: EV.EV.Tr, +s: U32, +v1: U32) -> EV.EV.Tr:
  EV.EV.vset(t, s, v1)

def EI.vset2(+t: EV.EV.Tr, +s: U32, +v1: U32, +v2: U32) -> EV.EV.Tr:
  EV.EV.vset(EI.vset1(t, s, v1), U32.add(s, 1), v2)

def EI.vset3(+t: EV.EV.Tr, +s: U32, +v1: U32, +v2: U32, +v3: U32) ->
  EV.EV.Tr:
  EV.EV.vset(EI.vset2(t, s, v1, v2), U32.add(s, 2), v3)

def EI.vset4(+t: EV.EV.Tr, +s: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32) ->
  EV.EV.Tr:
  EV.EV.vset(EI.vset3(t, s, v1, v2, v3), U32.add(s, 3), v4)

# Writing the four cells of a slot leaves a cell outside them as it was. The
# caller supplies the bit bounds of the five indexes and the four inequalities.
def EI.vset4_get_diff(+d: Nat, +t: EV.EV.Tr, +s: U32, +j: U32,
    +v1: U32, +v2: U32, +v3: U32, +v4: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +zj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +n0: {U32.is_eq(s, j) == False{} : Bool},
    +n1: {U32.is_eq(U32.add(s, 1), j) == False{} : Bool},
    +n2: {U32.is_eq(U32.add(s, 2), j) == False{} : Bool},
    +n3: {U32.is_eq(U32.add(s, 3), j) == False{} : Bool}) ->
  {EV.EV.vget(EI.vset4(t, s, v1, v2, v3, v4), j) == EV.EV.vget(t, j) : U32}:
  +hd1 : EV.EV.TDepth(d, EI.vset1(t, s, v1)) =
    EV.EV.tdepth_vset(d, t, s, v1, hd)
  +hd2 : EV.EV.TDepth(d, EI.vset2(t, s, v1, v2)) =
    EV.EV.tdepth_vset(d, EI.vset1(t, s, v1), U32.add(s, 1), v2, hd1)
  +hd3 : EV.EV.TDepth(d, EI.vset3(t, s, v1, v2, v3)) =
    EV.EV.tdepth_vset(d, EI.vset2(t, s, v1, v2), U32.add(s, 2), v3, hd2)
  Equal.trans(U32, EV.EV.vget(EI.vset4(t, s, v1, v2, v3, v4), j),
    EV.EV.vget(EI.vset3(t, s, v1, v2, v3), j), EV.EV.vget(t, j),
    EV.EV.vget_vset_diff(d, EI.vset3(t, s, v1, v2, v3), U32.add(s, 3), j, v4,
      hd3, hlt, z3, zj, n3),
    Equal.trans(U32, EV.EV.vget(EI.vset3(t, s, v1, v2, v3), j),
      EV.EV.vget(EI.vset2(t, s, v1, v2), j), EV.EV.vget(t, j),
      EV.EV.vget_vset_diff(d, EI.vset2(t, s, v1, v2), U32.add(s, 2), j, v3,
        hd2, hlt, z2, zj, n2),
      Equal.trans(U32, EV.EV.vget(EI.vset2(t, s, v1, v2), j),
        EV.EV.vget(EI.vset1(t, s, v1), j), EV.EV.vget(t, j),
        EV.EV.vget_vset_diff(d, EI.vset1(t, s, v1), U32.add(s, 1), j, v2,
          hd1, hlt, z1, zj, n1),
        EV.EV.vget_vset_diff(d, t, s, j, v1, hd, hlt, z0, zj, n0))))

# ---------------------------------------------------------------------------
# A block of cells equal in two views
# ---------------------------------------------------------------------------
#
# A slot's run is a block of cells whose value the copy leaves alone. The facts
# below carry such a block equality from one view to another and rebuild the
# `CellsFrom` chain on top of it.

# `off + j` up to `off + j + k - 1` have the same values in two views.
def EI.CellsSame(+a2: EV.EV.Tr, +a: EV.EV.Tr, +off: U32, +j: Nat, k: Nat) ->
  Type:
  match k:
    case 0n:
      Unit
    case 1n+kp:
      {EV.EV.vget(a2, EP.EP.at(off, j)) == EV.EV.vget(a, EP.EP.at(off, j)) : U32}
      & EI.CellsSame(a2, a, off, 1n+j, kp)

# `a + b < c` from `a + (b + k) <= c`, for `k > 0`.
def EI.lt_of_block(+a: Nat, +b: Nat, +k: Nat, +c: Nat,
    +hk: {Nat.is_lt(0n, k) == True{} : Bool},
    +h: {Nat.is_le(Nat.add(a, Nat.add(b, k)), c) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, b), c) == True{} : Bool}:
  +hz : {Nat.add(Nat.add(a, b), 0n) == Nat.add(a, b) : Nat} =
    NatProof.NatPrf.add_zero(Nat.add(a, b))
  +hup0 : {Nat.is_lt(Nat.add(Nat.add(a, b), 0n), Nat.add(Nat.add(a, b), k))
           == True{} : Bool} =
    FT.FT.nat_lt_add_l(0n, k, Nat.add(a, b), hk)
  +hup : {Nat.is_lt(Nat.add(a, b), Nat.add(Nat.add(a, b), k)) == True{}
         : Bool} =
    Equal.trans(Bool, Nat.is_lt(Nat.add(a, b), Nat.add(Nat.add(a, b), k)),
      Nat.is_lt(Nat.add(Nat.add(a, b), 0n), Nat.add(Nat.add(a, b), k)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(Nat.add(a, b), k)),
        Nat.add(a, b), Nat.add(Nat.add(a, b), 0n),
        Equal.sym(Nat, Nat.add(Nat.add(a, b), 0n), Nat.add(a, b), hz)),
      hup0)
  +hass : {Nat.add(Nat.add(a, b), k) == Nat.add(a, Nat.add(b, k)) : Nat} =
    NatProof.NatPrf.add_assoc(a, b, k)
  +hup2 : {Nat.is_lt(Nat.add(a, b), Nat.add(a, Nat.add(b, k))) == True{}
          : Bool} =
    Equal.trans(Bool, Nat.is_lt(Nat.add(a, b), Nat.add(a, Nat.add(b, k))),
      Nat.is_lt(Nat.add(a, b), Nat.add(Nat.add(a, b), k)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(a, b), z),
        Nat.add(a, Nat.add(b, k)), Nat.add(Nat.add(a, b), k),
        Equal.sym(Nat, Nat.add(Nat.add(a, b), k), Nat.add(a, Nat.add(b, k)),
          hass)),
      hup)
  NatProof.Nat.is_lt_le_trans(Nat.add(a, b), Nat.add(a, Nat.add(b, k)), c,
    hup2, h)

# `(1 + j) + k == j + (1 + k)`.
def EI.add_swap1(+j: Nat, +k: Nat) ->
  {Nat.add(Nat.add(1n, j), k) == Nat.add(j, Nat.add(1n, k)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(1n, j), k), Nat.add(1n, Nat.add(j, k)),
    Nat.add(j, Nat.add(1n, k)), NatProof.NatPrf.add_assoc(1n, j, k),
    Equal.sym(Nat, Nat.add(j, Nat.add(1n, k)), Nat.add(1n, Nat.add(j, k)),
      NatProof.NatPrf.add_succ(j, k)))

# The cell chain of a run, rebuilt on a block equality.
def EI.cells_from_same(+a2: EV.EV.Tr, +a: EV.EV.Tr, +off: U32, xs: +List<U32>,
    +j: Nat, cs: EI.CellsSame(a2, a, off, j, List.length(&2, U32, xs)),
    hs: EP.EP.CellsFrom(a, off, j, xs)) -> EP.EP.CellsFrom(a2, off, j, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (e0, et) = cs
      (h0, ht) = hs
      (Equal.trans(U32, EV.EV.vget(a2, EP.EP.at(off, j)),
         EV.EV.vget(a, EP.EP.at(off, j)), x, e0, h0),
       EI.cells_from_same(a2, a, off, t, 1n+j, et, ht))

# ---------------------------------------------------------------------------
# Whole blocks of equal cells as a reusable fact
# ---------------------------------------------------------------------------
#
# A fact about every cell of a block has to be usable at each of its indexes,
# so it is stated as a Bool predicate over the two views and held once as a
# `== True` hypothesis. `kept_same` and `copied_from` turn it into the cell
# chain the slot claims are built from.

# The cells `off + i` up to `off + i + k - 1` agree in two views.
def EI.Kept(+a2: EV.EV.Tr, +a: EV.EV.Tr, +off: U32, k: Nat, +i: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+kp:
      Bool.and(U32.is_eq(EV.EV.vget(a2, EP.EP.at(off, i)),
        EV.EV.vget(a, EP.EP.at(off, i))), EI.Kept(a2, a, off, kp, 1n+i))

# The block equality from the Bool fact.
def EI.kept_same(+a2: EV.EV.Tr, +a: EV.EV.Tr, +off: U32, +k: Nat, +i: Nat,
    +h: {EI.Kept(a2, a, off, k, i) == True{} : Bool}) ->
  EI.CellsSame(a2, a, off, i, k):
  match k:
    case 0n:
      Unit{}
    case 1n+kp:
      +hl : {U32.is_eq(EV.EV.vget(a2, EP.EP.at(off, i)),
                       EV.EV.vget(a, EP.EP.at(off, i))) == True{} : Bool} =
        Logic.Proof.and_true_l(U32.is_eq(EV.EV.vget(a2, EP.EP.at(off, i)),
          EV.EV.vget(a, EP.EP.at(off, i))),
          EI.Kept(a2, a, off, kp, 1n+i), h)
      +hr : {EI.Kept(a2, a, off, kp, 1n+i) == True{} : Bool} =
        Logic.Proof.and_true_r(U32.is_eq(EV.EV.vget(a2, EP.EP.at(off, i)),
          EV.EV.vget(a, EP.EP.at(off, i))),
          EI.Kept(a2, a, off, kp, 1n+i), h)
      (Arr.Arr.u32_is_eq_true(EV.EV.vget(a2, EP.EP.at(off, i)),
         EV.EV.vget(a, EP.EP.at(off, i)), hl),
       EI.kept_same(a2, a, off, kp, 1n+i, hr))

# The cells `dst + i` up to `dst + i + k - 1` hold the cells `src + i`.
def EI.Copied(+a2: EV.EV.Tr, +a: EV.EV.Tr, +src: U32, +dst: U32, k: Nat,
    +i: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+kp:
      Bool.and(U32.is_eq(EV.EV.vget(a2, EP.EP.at(dst, i)),
        EV.EV.vget(a, EP.EP.at(src, i))), EI.Copied(a2, a, src, dst, kp, 1n+i))

# The copied cell chain from the Bool fact.
def EI.copied_from(+a2: EV.EV.Tr, +a: EV.EV.Tr, +src: U32, +dst: U32,
    xs: +List<U32>, +i: Nat,
    +h: {EI.Copied(a2, a, src, dst, List.length(&2, U32, xs), i) == True{}
        : Bool},
    hs: EP.EP.CellsFrom(a, src, i, xs)) -> EP.EP.CellsFrom(a2, dst, i, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (h0, ht) = hs
      +hl : {U32.is_eq(EV.EV.vget(a2, EP.EP.at(dst, i)),
                       EV.EV.vget(a, EP.EP.at(src, i))) == True{} : Bool} =
        Logic.Proof.and_true_l(U32.is_eq(EV.EV.vget(a2, EP.EP.at(dst, i)),
          EV.EV.vget(a, EP.EP.at(src, i))),
          EI.Copied(a2, a, src, dst, List.length(&2, U32, t), 1n+i), h)
      +hr : {EI.Copied(a2, a, src, dst, List.length(&2, U32, t), 1n+i)
             == True{} : Bool} =
        Logic.Proof.and_true_r(U32.is_eq(EV.EV.vget(a2, EP.EP.at(dst, i)),
          EV.EV.vget(a, EP.EP.at(src, i))),
          EI.Copied(a2, a, src, dst, List.length(&2, U32, t), 1n+i), h)
      (Equal.trans(U32, EV.EV.vget(a2, EP.EP.at(dst, i)),
         EV.EV.vget(a, EP.EP.at(src, i)), x,
         Arr.Arr.u32_is_eq_true(EV.EV.vget(a2, EP.EP.at(dst, i)),
           EV.EV.vget(a, EP.EP.at(src, i)), hl),
         h0),
       EI.copied_from(a2, a, src, dst, t, 1n+i, hr, ht))

# A run's cell chain at the offset `run_off` names.
def EI.cells_run(+a: EV.EV.Tr, +woff: U32, +wo: U32, +run: U32,
    ids: +List<U32>, +e: {run == EP.EP.run_off(woff, wo) : U32},
    cp: EP.EP.CellsFrom(a, run, 0n, ids)) ->
  EP.EP.CellsFrom(a, EP.EP.run_off(woff, wo), 0n, ids):
  %e : EP.EP.CellsFrom(a, _, 0n, ids)
  cp

# A lower bound at the value a packed cell decodes to.
def EI.lb_val(-G: +List<+List<Nat>>, -S: +List<+List<Nat>>,
    +x: Nat, +y: Nat, +e: {x == y : Nat},
    hb: FG.FG.LB(G, S, x)) -> FG.FG.LB(G, S, y):
  %e : FG.FG.LB(G, S, _)
  hb

# ---------------------------------------------------------------------------
# The entry the insert writes
# ---------------------------------------------------------------------------
#
# The four cells of a finished slot: the packed value decodes to the size and
# the value the lookup reads back, and the copied run is the current set. The
# two decoding facts are the conclusions of `EI.pk_n_pack` and
# `EI.pk_val_pack_low` for the value that was written, so they stay outside
# this lemma and the checker never unfolds the packed value.

def EI.slotok_new(+a: EV.EV.Tr, +s: U32, +woff: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +n: U32, +ret: U32, +wo: U32, +run: U32,
    +ids: +List<U32>, +S: +List<+List<Nat>>,
    +hnp: {EP.EP.pk_n(EV.EV.vget(a, U32.add(s, 2))) == U32.to_nat(n) : Nat},
    +hvp: {EP.EP.pk_val(EV.EV.vget(a, U32.add(s, 2)))
           == U32.to_nat(U32.and(ret, 262143)) : Nat},
    +pw: {EV.EV.vget(a, U32.add(s, 3)) == wo : U32},
    +pr: {EP.EP.run_off(woff, wo) == run : U32},
    cp: EP.EP.CellsFrom(a, run, 0n, ids),
    +hl: {List.length(&2, U32, ids) == U32.to_nat(n) : Nat},
    +hd: {EP.EP.decode(C, ids) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    hb: FG.FG.LB(G, S, U32.to_nat(U32.and(ret, 262143)))) ->
  EP.EP.SlotOk(a, s, woff, G, C):
  hw =>
    +e1 : {EP.EP.run_off(woff, EV.EV.vget(a, U32.add(s, 3))) == run : U32} =
      Equal.trans(U32, EP.EP.run_off(woff, EV.EV.vget(a, U32.add(s, 3))),
        EP.EP.run_off(woff, wo), run,
        Equal.cong(U32, U32, z => EP.EP.run_off(woff, z),
          EV.EV.vget(a, U32.add(s, 3)), wo, pw),
        pr)
    +e2 : {List.length(&2, U32, ids)
           == EP.EP.pk_n(EV.EV.vget(a, U32.add(s, 2))) : Nat} =
      Equal.trans(Nat, List.length(&2, U32, ids), U32.to_nat(n),
        EP.EP.pk_n(EV.EV.vget(a, U32.add(s, 2))), hl,
        Equal.sym(Nat, EP.EP.pk_n(EV.EV.vget(a, U32.add(s, 2))), U32.to_nat(n),
          hnp))
    +e3 : {U32.to_nat(U32.and(ret, 262143))
           == EP.EP.pk_val(EV.EV.vget(a, U32.add(s, 2))) : Nat} =
      Equal.sym(Nat, EP.EP.pk_val(EV.EV.vget(a, U32.add(s, 2))),
        U32.to_nat(U32.and(ret, 262143)), hvp)
    (ids,
     (EI.cells_run(a, woff, EV.EV.vget(a, U32.add(s, 3)), run, ids,
        Equal.sym(U32, EP.EP.run_off(woff, EV.EV.vget(a, U32.add(s, 3))), run,
          e1), cp),
      (e2, (S, (hd, EI.lb_val(G, S, U32.to_nat(U32.and(ret, 262143)),
        EP.EP.pk_val(EV.EV.vget(a, U32.add(s, 2))), e3, hb))))))

# ---------------------------------------------------------------------------
# A slot whose cells and run did not move
# ---------------------------------------------------------------------------
#
# An old entry keeps its claim when its packed cell and its witness cell still
# hold what they held and the cells of its run below `lim` did not move.

# The body of `EP.SlotOk` at one view: what a slot claims once its witness is
# known to be nonzero.
def EI.SlotBody(+a: EV.EV.Tr, +s: U32, +woff: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>) -> Type:
  Sigma<&2, &1, +List<U32>, ids =>
    EP.EP.CellsFrom(a, EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3))), 0n, ids) &
    {List.length(&2, U32, ids) == EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2))) : Nat} &
    Sigma<&2, &1, +List<+List<Nat>>, W =>
      {EP.EP.decode(C, ids) == Some{W} : Maybe<&2, +List<+List<Nat>>>} &
      FG.FG.LB(G, W, EP.EP.pk_val(EP.EP.rd(a, U32.add(s, 2))))>>

def EI.slotok_keep_go(+m: EV.EV.Tr, +m2: EV.EV.Tr, +s0: U32, +woff: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>, +lim: U32, +d: Nat,
    +hp: {EV.EV.vget(m2, U32.add(s0, 2)) == EV.EV.vget(m, U32.add(s0, 2))
          : U32},
    +hw: {EV.EV.vget(m2, U32.add(s0, 3)) == EV.EV.vget(m, U32.add(s0, 3))
          : U32},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hoff: {Nat.is_lt(U32.to_nat(EP.EP.run_off(woff,
              EV.EV.vget(m, U32.add(s0, 3)))), FT.FT.pow2(d)) == True{}
            : Bool},
    +hlim: {Nat.is_lt(U32.to_nat(lim), FT.FT.pow2(d)) == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(U32.to_nat(EP.EP.run_off(woff,
               EV.EV.vget(m, U32.add(s0, 3)))),
               EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2)))),
             U32.to_nat(lim)) == True{} : Bool},
    +hkept: {EI.Kept(m2, m, EP.EP.run_off(woff, EV.EV.vget(m, U32.add(s0, 3))),
               EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2))), 0n) == True{}
             : Bool},
    res: EI.SlotBody(m, s0, woff, G, C)) ->
  EI.SlotBody(m2, s0, woff, G, C):
  (+ids, rest) = res
  (cells, rest2) = rest
  (+hlenm, rest3) = rest2
  (+W, rest4) = rest3
  (hdecm, lbm) = rest4
  +rm : U32 = EP.EP.run_off(woff, EV.EV.vget(m, U32.add(s0, 3)))
  +nm : Nat = EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2)))
  +er2 : {EP.EP.run_off(woff, EV.EV.vget(m2, U32.add(s0, 3))) == rm : U32} =
    Equal.cong(U32, U32, z => EP.EP.run_off(woff, z),
      EV.EV.vget(m2, U32.add(s0, 3)), EV.EV.vget(m, U32.add(s0, 3)), hw)
  +hk2 : {EI.Kept(m2, m, rm, List.length(&2, U32, ids), 0n) == True{} : Bool} =
    Equal.trans(Bool, EI.Kept(m2, m, rm, List.length(&2, U32, ids), 0n),
      EI.Kept(m2, m, rm, nm, 0n), True{},
      Equal.cong(Nat, Bool, z => EI.Kept(m2, m, rm, z, 0n),
        List.length(&2, U32, ids), nm, hlenm),
      hkept)
  cells2 : EP.EP.CellsFrom(m2, rm, 0n, ids) =
    EI.cells_from_same(m2, m, rm, ids, 0n,
      EI.kept_same(m2, m, rm, List.length(&2, U32, ids), 0n, hk2), cells)
  +e2 : {List.length(&2, U32, ids)
         == EP.EP.pk_n(EV.EV.vget(m2, U32.add(s0, 2))) : Nat} =
    Equal.trans(Nat, List.length(&2, U32, ids), nm,
      EP.EP.pk_n(EV.EV.vget(m2, U32.add(s0, 2))), hlenm,
      Equal.sym(Nat, EP.EP.pk_n(EV.EV.vget(m2, U32.add(s0, 2))), nm,
        Equal.cong(U32, Nat, z => EP.EP.pk_n(z),
          EV.EV.vget(m2, U32.add(s0, 2)), EV.EV.vget(m, U32.add(s0, 2)), hp)))
  +ev2 : {EP.EP.pk_val(EV.EV.vget(m, U32.add(s0, 2)))
          == EP.EP.pk_val(EV.EV.vget(m2, U32.add(s0, 2))) : Nat} =
    Equal.cong(U32, Nat, z => EP.EP.pk_val(z),
      EV.EV.vget(m, U32.add(s0, 2)), EV.EV.vget(m2, U32.add(s0, 2)),
      Equal.sym(U32, EV.EV.vget(m2, U32.add(s0, 2)),
        EV.EV.vget(m, U32.add(s0, 2)), hp))
  (ids,
   (EI.cells_run(m2, woff, EV.EV.vget(m2, U32.add(s0, 3)), rm, ids,
      Equal.sym(U32, EP.EP.run_off(woff, EV.EV.vget(m2, U32.add(s0, 3))), rm,
        er2), cells2),
    (e2, (W, (hdecm,
      EI.lb_val(G, W, EP.EP.pk_val(EV.EV.vget(m, U32.add(s0, 2))),
        EP.EP.pk_val(EV.EV.vget(m2, U32.add(s0, 2))), ev2, lbm))))))

def EI.slotok_keep(+m: EV.EV.Tr, +m2: EV.EV.Tr, +s0: U32, +woff: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>, +lim: U32, +d: Nat,
    ok: EP.EP.SlotOk(m, s0, woff, G, C),
    +hp: {EV.EV.vget(m2, U32.add(s0, 2)) == EV.EV.vget(m, U32.add(s0, 2))
          : U32},
    +hw: {EV.EV.vget(m2, U32.add(s0, 3)) == EV.EV.vget(m, U32.add(s0, 3))
          : U32},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hoff: {Nat.is_lt(U32.to_nat(EP.EP.run_off(woff,
              EV.EV.vget(m, U32.add(s0, 3)))), FT.FT.pow2(d)) == True{}
            : Bool},
    +hlim: {Nat.is_lt(U32.to_nat(lim), FT.FT.pow2(d)) == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(U32.to_nat(EP.EP.run_off(woff,
               EV.EV.vget(m, U32.add(s0, 3)))),
               EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2)))),
             U32.to_nat(lim)) == True{} : Bool},
    +hkept: {EI.Kept(m2, m, EP.EP.run_off(woff, EV.EV.vget(m, U32.add(s0, 3))),
               EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2))), 0n) == True{}
             : Bool}) ->
  EP.EP.SlotOk(m2, s0, woff, G, C):
  hw2 =>
    +hm : {U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0) == False{} : Bool} =
      Equal.trans(Bool,
        U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0),
        U32.is_eq(EV.EV.vget(m2, U32.add(s0, 3)), 0), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
          EV.EV.vget(m, U32.add(s0, 3)), EV.EV.vget(m2, U32.add(s0, 3)),
          Equal.sym(U32, EV.EV.vget(m2, U32.add(s0, 3)),
            EV.EV.vget(m, U32.add(s0, 3)), hw)),
        hw2)
    EI.slotok_keep_go(m, m2, s0, woff, G, C, lim, d, hp, hw, hd30, hd, hoff,
      hlim, hlen, hkept, ok(hm))

# ---------------------------------------------------------------------------
# A slot's run stays below the cursor
# ---------------------------------------------------------------------------
#
# The copy appends one run at the cursor, so after it every slot of every
# bucket keeps its run below the new cursor: an untouched slot because its run
# did not move and the cursor only grows, the written one because the copy
# placed its ids and hint cell at the cursor and stopped inside the arena.

# A slot's run body: its run and hint cell lie below the cursor, the run starts
# at or above the arena's first cell, and the cursor is inside the arena.
def EI.WitBody(+a: EV.EV.Tr, +s: U32, +woff: U32, +wsz: U32, +cur: Nat) ->
  Type:
  {Nat.is_le(Nat.add(Nat.add(
     U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3)))),
     EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2)))), 1n),
   Nat.add(U32.to_nat(woff), cur)) == True{} : Bool} &
  {Nat.is_le(cur, U32.to_nat(wsz)) == True{} : Bool} &
  {Nat.is_le(U32.to_nat(woff),
     U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3)))))
   == True{} : Bool}

def EI.witslot_keep_go(+m: EV.EV.Tr, +m2: EV.EV.Tr, +s0: U32, +woff: U32,
    +wsz: U32, +cur0: Nat, +cur1: Nat,
    +hp: {EV.EV.vget(m2, U32.add(s0, 2)) == EV.EV.vget(m, U32.add(s0, 2))
          : U32},
    +hw: {EV.EV.vget(m2, U32.add(s0, 3)) == EV.EV.vget(m, U32.add(s0, 3))
          : U32},
    +hcle: {Nat.is_le(cur0, cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(wsz)) == True{} : Bool},
    res: EI.WitBody(m, s0, woff, wsz, cur0)) ->
  EI.WitBody(m2, s0, woff, wsz, cur1):
  (runb, rest) = res
  (curb, lowb) = rest
  +rm : U32 = EP.EP.run_off(woff, EV.EV.vget(m, U32.add(s0, 3)))
  +nm : Nat = EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2)))
  +rm2 : U32 = EP.EP.run_off(woff, EV.EV.vget(m2, U32.add(s0, 3)))
  +nm2 : Nat = EP.EP.pk_n(EV.EV.vget(m2, U32.add(s0, 2)))
  +er2 : {U32.to_nat(rm2) == U32.to_nat(rm) : Nat} =
    Equal.cong(U32, Nat, z => U32.to_nat(z), rm2, rm,
      Equal.cong(U32, U32, z => EP.EP.run_off(woff, z),
        EV.EV.vget(m2, U32.add(s0, 3)), EV.EV.vget(m, U32.add(s0, 3)), hw))
  +en2 : {nm2 == nm : Nat} =
    Equal.cong(U32, Nat, z => EP.EP.pk_n(z),
      EV.EV.vget(m2, U32.add(s0, 2)), EV.EV.vget(m, U32.add(s0, 2)), hp)
  +e12 : {Nat.add(U32.to_nat(rm2), nm2) == Nat.add(U32.to_nat(rm), nm) : Nat} =
    Equal.trans(Nat, Nat.add(U32.to_nat(rm2), nm2),
      Nat.add(U32.to_nat(rm), nm2), Nat.add(U32.to_nat(rm), nm),
      Equal.cong(Nat, Nat, z => Nat.add(z, nm2), U32.to_nat(rm2),
        U32.to_nat(rm), er2),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(rm), z), nm2, nm, en2))
  +e1 : {Nat.add(Nat.add(U32.to_nat(rm2), nm2), 1n)
         == Nat.add(Nat.add(U32.to_nat(rm), nm), 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, 1n), Nat.add(U32.to_nat(rm2), nm2),
      Nat.add(U32.to_nat(rm), nm), e12)
  +b1 : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(rm2), nm2), 1n),
                   Nat.add(U32.to_nat(woff), cur0)) == True{}
         : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(U32.to_nat(woff), cur0),
      Nat.add(Nat.add(U32.to_nat(rm), nm), 1n),
      Nat.add(Nat.add(U32.to_nat(rm2), nm2), 1n),
      Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(rm2), nm2), 1n),
        Nat.add(Nat.add(U32.to_nat(rm), nm), 1n), e1), runb)
  (NatProof.Nat.is_le_trans(Nat.add(Nat.add(U32.to_nat(rm2), nm2), 1n),
     Nat.add(U32.to_nat(woff), cur0),
     Nat.add(U32.to_nat(woff), cur1), b1,
     NatProof.Nat.is_le_add_l(cur0, cur1, U32.to_nat(woff), hcle)),
   (hcw,
    NatProof.Nat.is_le_eq_r(U32.to_nat(woff), U32.to_nat(rm),
      U32.to_nat(rm2), Equal.sym(Nat, U32.to_nat(rm2), U32.to_nat(rm), er2),
      lowb)))

def EI.witslot_keep(+m: EV.EV.Tr, +m2: EV.EV.Tr, +s0: U32, +woff: U32,
    +wsz: U32, +cur0: Nat, +cur1: Nat,
    ws: EI.WitSlot(m, s0, woff, wsz, cur0),
    +hp: {EV.EV.vget(m2, U32.add(s0, 2)) == EV.EV.vget(m, U32.add(s0, 2))
          : U32},
    +hw: {EV.EV.vget(m2, U32.add(s0, 3)) == EV.EV.vget(m, U32.add(s0, 3))
          : U32},
    +hcle: {Nat.is_le(cur0, cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(wsz)) == True{} : Bool}) ->
  EI.WitSlot(m2, s0, woff, wsz, cur1):
  hw2 =>
    +hm : {U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0) == False{} : Bool} =
      Equal.trans(Bool,
        U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0),
        U32.is_eq(EV.EV.vget(m2, U32.add(s0, 3)), 0), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
          EV.EV.vget(m, U32.add(s0, 3)), EV.EV.vget(m2, U32.add(s0, 3)),
          Equal.sym(U32, EV.EV.vget(m2, U32.add(s0, 3)),
            EV.EV.vget(m, U32.add(s0, 3)), hw)),
        hw2)
    EI.witslot_keep_go(m, m2, s0, woff, wsz, cur0, cur1, hp, hw, hcle, hcw,
      ws(hm))

# The slot the copy wrote: its run starts at the copy's destination and holds
# the ids the copy moved there, so its run and hint cell end at the new cursor.
def EI.witslot_new(+a: EV.EV.Tr, +s: U32, +woff: U32, +wsz: U32, +cur1: Nat,
    +run: U32, +wo: U32, +N: Nat,
    +hnp: {EP.EP.pk_n(EV.EV.vget(a, U32.add(s, 2))) == N : Nat},
    +pw: {EV.EV.vget(a, U32.add(s, 3)) == wo : U32},
    +pr: {EP.EP.run_off(woff, wo) == run : U32},
    +hrun: {Nat.add(Nat.add(U32.to_nat(run), N), 1n)
            == Nat.add(U32.to_nat(woff), cur1) : Nat},
    +hlow: {Nat.is_le(U32.to_nat(woff), U32.to_nat(run)) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(wsz)) == True{} : Bool}) ->
  EI.WitSlot(a, s, woff, wsz, cur1):
  hw =>
    +e1 : {EP.EP.run_off(woff, EV.EV.vget(a, U32.add(s, 3))) == run : U32} =
      Equal.trans(U32, EP.EP.run_off(woff, EV.EV.vget(a, U32.add(s, 3))),
        EP.EP.run_off(woff, wo), run,
        Equal.cong(U32, U32, z => EP.EP.run_off(woff, z),
          EV.EV.vget(a, U32.add(s, 3)), wo, pw),
        pr)
    +roff : U32 = EP.EP.run_off(woff, EV.EV.vget(a, U32.add(s, 3)))
    +pn : Nat = EP.EP.pk_n(EV.EV.vget(a, U32.add(s, 2)))
    +Ea : {Nat.add(Nat.add(U32.to_nat(run), N), 1n)
           == Nat.add(Nat.add(U32.to_nat(roff), N), 1n) : Nat} =
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, N), 1n), U32.to_nat(run),
        U32.to_nat(roff), Equal.cong(U32, Nat, z => U32.to_nat(z), run, roff,
          Equal.sym(U32, roff, run, e1)))
    +Eb : {Nat.add(Nat.add(U32.to_nat(roff), N), 1n)
           == Nat.add(Nat.add(U32.to_nat(roff), pn), 1n) : Nat} =
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(U32.to_nat(roff), z), 1n), N, pn,
        Equal.sym(Nat, pn, N, hnp))
    +p1 : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(run), N), 1n),
                    Nat.add(U32.to_nat(woff), cur1)) == True{}
          : Bool} =
      NatProof.Nat.is_le_eq_r(Nat.add(Nat.add(U32.to_nat(run), N), 1n),
        Nat.add(Nat.add(U32.to_nat(run), N), 1n),
        Nat.add(U32.to_nat(woff), cur1),
        hrun,
        NatProof.Nat.is_le_refl(Nat.add(Nat.add(U32.to_nat(run), N), 1n)))
    (NatProof.Nat.is_le_eq_l(Nat.add(U32.to_nat(woff), cur1),
       Nat.add(Nat.add(U32.to_nat(run), N), 1n),
       Nat.add(Nat.add(U32.to_nat(EP.EP.run_off(woff,
         EV.EV.vget(a, U32.add(s, 3)))),
         EP.EP.pk_n(EV.EV.vget(a, U32.add(s, 2)))), 1n),
       Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(run), N), 1n),
         Nat.add(Nat.add(U32.to_nat(roff), N), 1n),
         Nat.add(Nat.add(U32.to_nat(roff), pn), 1n), Ea, Eb),
       p1),
     (hcw,
      NatProof.Nat.is_le_eq_r(U32.to_nat(woff), U32.to_nat(run),
        U32.to_nat(roff), Equal.cong(U32, Nat, z => U32.to_nat(z), run, roff,
          Equal.sym(U32, roff, run, e1)), hlow)))

# The written slot's packed and witness cells hold the values written.
def EI.vset4_at2(+d: Nat, +t: EV.EV.Tr, +s: U32, +v1: U32, +v2: U32, +v3: U32,
    +v4: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool}) ->
  {EV.EV.vget(EI.vset4(t, s, v1, v2, v3, v4), U32.add(s, 2)) == v3 : U32}:
  +es2 : {U32.to_nat(U32.add(s, 2)) == Nat.add(U32.to_nat(s), 2n) : Nat} =
    GL.GL.add_nat(s, 2, hs30, {==})
  +es3 : {U32.to_nat(U32.add(s, 3)) == Nat.add(U32.to_nat(s), 3n) : Nat} =
    GL.GL.add_nat(s, 3, hs30, {==})
  +es3 : {U32.to_nat(U32.add(s, 3)) == Nat.add(U32.to_nat(s), 3n) : Nat} =
    GL.GL.add_nat(s, 3, hs30, {==})
  +h23s : {Nat.is_lt(Nat.add(U32.to_nat(s), 2n), Nat.add(U32.to_nat(s), 3n))
           == True{} : Bool} =
    FT.FT.nat_lt_add_l(2n, 3n, U32.to_nat(s), {==})
  +h23 : {Nat.is_lt(U32.to_nat(U32.add(s, 2)), U32.to_nat(U32.add(s, 3)))
          == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(s, 2)), U32.to_nat(U32.add(s, 3))),
      Nat.is_lt(Nat.add(U32.to_nat(s), 2n), U32.to_nat(U32.add(s, 3))),
      True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z, U32.to_nat(U32.add(s, 3))),
        U32.to_nat(U32.add(s, 2)), Nat.add(U32.to_nat(s), 2n), es2),
      Equal.trans(Bool,
        Nat.is_lt(Nat.add(U32.to_nat(s), 2n), U32.to_nat(U32.add(s, 3))),
        Nat.is_lt(Nat.add(U32.to_nat(s), 2n), Nat.add(U32.to_nat(s), 3n)),
        True{},
        Equal.cong(Nat, Bool,
          z => Nat.is_lt(Nat.add(U32.to_nat(s), 2n), z),
          U32.to_nat(U32.add(s, 3)), Nat.add(U32.to_nat(s), 3n), es3),
        h23s))
  +n3 : {U32.is_eq(U32.add(s, 3), U32.add(s, 2)) == False{} : Bool} =
    GL.GL.ne_idx_sym(U32.add(s, 3), U32.add(s, 2), h23)
  +hd1 : EV.EV.TDepth(d, EI.vset1(t, s, v1)) =
    EV.EV.tdepth_vset(d, t, s, v1, hd)
  +hd2 : EV.EV.TDepth(d, EI.vset2(t, s, v1, v2)) =
    EV.EV.tdepth_vset(d, EI.vset1(t, s, v1), U32.add(s, 1), v2, hd1)
  +hd3 : EV.EV.TDepth(d, EI.vset3(t, s, v1, v2, v3)) =
    EV.EV.tdepth_vset(d, EI.vset2(t, s, v1, v2), U32.add(s, 2), v3, hd2)
  Equal.trans(U32, EV.EV.vget(EI.vset4(t, s, v1, v2, v3, v4), U32.add(s, 2)),
    EV.EV.vget(EI.vset3(t, s, v1, v2, v3), U32.add(s, 2)), v3,
    EV.EV.vget_vset_diff(d, EI.vset3(t, s, v1, v2, v3), U32.add(s, 3),
      U32.add(s, 2), v4, hd3, hlt, z3, z2, n3),
    EV.EV.vget_vset_same(d, EI.vset2(t, s, v1, v2), U32.add(s, 2), v3, hd2))

def EI.vset4_at3(+d: Nat, +t: EV.EV.Tr, +s: U32, +v1: U32, +v2: U32, +v3: U32,
    +v4: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool}) ->
  {EV.EV.vget(EI.vset4(t, s, v1, v2, v3, v4), U32.add(s, 3)) == v4 : U32}:
  +hd1 : EV.EV.TDepth(d, EI.vset1(t, s, v1)) =
    EV.EV.tdepth_vset(d, t, s, v1, hd)
  +hd2 : EV.EV.TDepth(d, EI.vset2(t, s, v1, v2)) =
    EV.EV.tdepth_vset(d, EI.vset1(t, s, v1), U32.add(s, 1), v2, hd1)
  +hd3 : EV.EV.TDepth(d, EI.vset3(t, s, v1, v2, v3)) =
    EV.EV.tdepth_vset(d, EI.vset2(t, s, v1, v2), U32.add(s, 2), v3, hd2)
  EV.EV.vget_vset_same(d, EI.vset3(t, s, v1, v2, v3), U32.add(s, 3), v4, hd3)

# A cell at or after the end of the four written cells is untouched.
def EI.vset4_get_above(+d: Nat, +t: EV.EV.Tr, +s: U32, +j: U32,
    +v1: U32, +v2: U32, +v3: U32, +v4: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +zj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +hji: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(j)) == True{}
           : Bool}) ->
  {EV.EV.vget(EI.vset4(t, s, v1, v2, v3, v4), j) == EV.EV.vget(t, j) : U32}:
  +hle3 : {Nat.is_le(Nat.add(U32.to_nat(s), 3n), U32.to_nat(j)) == True{}
          : Bool} =
    NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(j), hji)
  +es1 : {U32.to_nat(U32.add(s, 1)) == Nat.add(U32.to_nat(s), 1n) : Nat} =
    GL.GL.add_nat(s, 1, hs30, {==})
  +es2 : {U32.to_nat(U32.add(s, 2)) == Nat.add(U32.to_nat(s), 2n) : Nat} =
    GL.GL.add_nat(s, 2, hs30, {==})
  +es3 : {U32.to_nat(U32.add(s, 3)) == Nat.add(U32.to_nat(s), 3n) : Nat} =
    GL.GL.add_nat(s, 3, hs30, {==})
  +nl0 : {Nat.is_lt(Nat.add(U32.to_nat(s), 0n), U32.to_nat(j)) == True{}
         : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(s), 0n),
      Nat.add(U32.to_nat(s), 3n), U32.to_nat(j),
      FT.FT.nat_lt_add_l(0n, 3n, U32.to_nat(s), {==}), hle3)
  +nl1 : {Nat.is_lt(Nat.add(U32.to_nat(s), 1n), U32.to_nat(j)) == True{}
         : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(s), 1n),
      Nat.add(U32.to_nat(s), 3n), U32.to_nat(j),
      FT.FT.nat_lt_add_l(1n, 3n, U32.to_nat(s), {==}), hle3)
  +nl2 : {Nat.is_lt(Nat.add(U32.to_nat(s), 2n), U32.to_nat(j)) == True{}
         : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(s), 2n),
      Nat.add(U32.to_nat(s), 3n), U32.to_nat(j),
      FT.FT.nat_lt_add_l(2n, 3n, U32.to_nat(s), {==}), hle3)
  +h0 : {Nat.is_lt(U32.to_nat(s), U32.to_nat(j)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(s), U32.to_nat(j)),
      Nat.is_lt(Nat.add(U32.to_nat(s), 0n), U32.to_nat(j)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(j)), U32.to_nat(s),
        Nat.add(U32.to_nat(s), 0n),
        Equal.sym(Nat, Nat.add(U32.to_nat(s), 0n), U32.to_nat(s),
          NatProof.NatPrf.add_zero(U32.to_nat(s)))), nl0)
  +h1 : {Nat.is_lt(U32.to_nat(U32.add(s, 1)), U32.to_nat(j)) == True{}
         : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.add(s, 1)), U32.to_nat(j)),
      Nat.is_lt(Nat.add(U32.to_nat(s), 1n), U32.to_nat(j)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(j)),
        U32.to_nat(U32.add(s, 1)), Nat.add(U32.to_nat(s), 1n), es1), nl1)
  +h2 : {Nat.is_lt(U32.to_nat(U32.add(s, 2)), U32.to_nat(j)) == True{}
         : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.add(s, 2)), U32.to_nat(j)),
      Nat.is_lt(Nat.add(U32.to_nat(s), 2n), U32.to_nat(j)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(j)),
        U32.to_nat(U32.add(s, 2)), Nat.add(U32.to_nat(s), 2n), es2), nl2)
  +h3 : {Nat.is_lt(U32.to_nat(U32.add(s, 3)), U32.to_nat(j)) == True{}
         : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.add(s, 3)), U32.to_nat(j)),
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(j)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(j)),
        U32.to_nat(U32.add(s, 3)), Nat.add(U32.to_nat(s), 3n), es3), hji)
  EI.vset4_get_diff(d, t, s, j, v1, v2, v3, v4, hd, hlt, z0, z1, z2, z3, zj,
    GL.GL.ne_idx(s, j, h0), GL.GL.ne_idx(U32.add(s, 1), j, h1),
    GL.GL.ne_idx(U32.add(s, 2), j, h2), GL.GL.ne_idx(U32.add(s, 3), j, h3))

# ---------------------------------------------------------------------------
# The insert's view and its cell facts
# ---------------------------------------------------------------------------
#
# The insert runs the witness copy, then writes the four cells of one slot. The
# copy's view is `WCP.WC.fv`: the finished copy at the branch's cursor, over the
# branch's starting view (`WCP.WC.fbm` is the cleared table on the wrap branch and
# the view it was handed otherwise). The facts below read single cells of that
# view, so every later step of the insert sees Data.

# A Nat inequality gives a Nat apartness, decided by matching the `is_eq`.
def EI.nat_ne_of_lt(+a: Nat, +b: Nat,
    +hlt: {Nat.is_lt(a, b) == True{} : Bool},
    eq: Bool, +eeq: {eq == Nat.is_eq(a, b) : Bool}) ->
  {Nat.is_eq(a, b) == False{} : Bool}:
  match eq:
    case False{}:
      Equal.sym(Bool, False{}, Nat.is_eq(a, b), eeq)
    case True{}:
      +eab : {a == b : Nat} =
        NatProof.NatPrf.is_eq_true(a, b,
          Equal.sym(Bool, True{}, Nat.is_eq(a, b), eeq))
      +hself : {Nat.is_lt(b, b) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(b, b), Nat.is_lt(a, b), True{},
          Equal.cong(Nat, Bool, x => Nat.is_lt(x, b), b, a,
            Equal.sym(Nat, a, b, eab)), hlt)
      Empty.absurd({Nat.is_eq(a, b) == False{} : Bool},
        NatProof.Nat.not_lt_self(b, hself))

# Two 32-bit cells are apart when their Nat indexes are apart.
def EI.u32_ne_of_nat_ne(+x: U32, +y: U32,
    +h: {Nat.is_eq(U32.to_nat(x), U32.to_nat(y)) == False{} : Bool}) ->
  {U32.is_eq(x, y) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(x, y),
    Nat.is_eq(U32.to_nat(x), U32.to_nat(y)), False{}, FU.FU.u32_is_eq_nat(x, y),
    h)

# Cells in increasing Nat order are different cells.
def EI.u32_ne_of_lt(+x: U32, +y: U32,
    +h: {Nat.is_lt(U32.to_nat(x), U32.to_nat(y)) == True{} : Bool}) ->
  {U32.is_eq(x, y) == False{} : Bool}:
  EI.u32_ne_of_nat_ne(x, y,
    EI.nat_ne_of_lt(U32.to_nat(x), U32.to_nat(y), h, Nat.is_eq(U32.to_nat(x),
      U32.to_nat(y)), {==}))

# A Nat apartness from an order in the other direction.
def EI.nat_ne_of_gt(+a: Nat, +b: Nat,
    +hlt: {Nat.is_lt(b, a) == True{} : Bool},
    eq: Bool, +eeq: {eq == Nat.is_eq(a, b) : Bool}) ->
  {Nat.is_eq(a, b) == False{} : Bool}:
  match eq:
    case False{}:
      Equal.sym(Bool, False{}, Nat.is_eq(a, b), eeq)
    case True{}:
      +eab : {a == b : Nat} =
        NatProof.NatPrf.is_eq_true(a, b,
          Equal.sym(Bool, True{}, Nat.is_eq(a, b), eeq))
      +hself : {Nat.is_lt(b, b) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(b, b), Nat.is_lt(b, a), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(b, z), b, a,
            Equal.sym(Nat, a, b, eab)), hlt)
      Empty.absurd({Nat.is_eq(a, b) == False{} : Bool},
        NatProof.Nat.not_lt_self(b, hself))

# The same for the order the other way.
def EI.u32_ne_of_gt(+x: U32, +y: U32,
    +h: {Nat.is_lt(U32.to_nat(y), U32.to_nat(x)) == True{} : Bool}) ->
  {U32.is_eq(x, y) == False{} : Bool}:
  EI.u32_ne_of_nat_ne(x, y,
    EI.nat_ne_of_gt(U32.to_nat(x), U32.to_nat(y), h, Nat.is_eq(U32.to_nat(x),
      U32.to_nat(y)), {==}))

# The copy's result cell holds `inc` of the branch's cursor.
def EI.fv_res(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32, +n: U32,
    +hint: U32, +v: U32, +b: Bool,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool}) ->
  {EV.EV.vget(WCP.WC.fv(m0, src, n, hint, c, g, v, b), W.wrescell(c, g))
   == U32.inc(WCP.WC.bcur(v, b)) : U32}:
  Equal.trans(U32,
    EV.EV.vget(WCP.WC.fv(m0, src, n, hint, c, g, v, b), W.wrescell(c, g)),
    EV.EV.vget(WCP.WC.nwv(WCP.WC.fbm(m0, c, g, b), src, c, g, n, hint,
      WCP.WC.bcur(v, b)), W.wrescell(c, g)),
    U32.inc(WCP.WC.bcur(v, b)),
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, W.wrescell(c, g)),
      WCP.WC.fv(m0, src, n, hint, c, g, v, b),
      WCP.WC.nwv(WCP.WC.fbm(m0, c, g, b), src, c, g, n, hint, WCP.WC.bcur(v, b)),
      WCP.WC.fv_eq(m0, src, n, hint, c, g, v, b)),
    WCP.WC.nwv_wr(d, WCP.WC.fbm(m0, c, g, b), src, c, g, n, hint, WCP.WC.bcur(v, b),
      WCP.WC.bdepth(d, m0, c, g, b, hdm0), hlt))

# ---------------------------------------------------------------------------
# 32-bit equalities from Nat equalities
# ---------------------------------------------------------------------------
#
# Every offset the layout produces is below `2^30`, so the 32-bit sums the
# insert manipulates never wrap. An equality of the Nat values the cells name
# is then an equality of the cells: `U32.is_eq` reads the Nat comparison, and
# a true `is_eq` gives the cell equality.

def EI.u32_eq_of_nat_eq(+x: U32, +y: U32,
    +h: {U32.to_nat(x) == U32.to_nat(y) : Nat}) -> {x == y : U32}:
  +hi : {Nat.is_eq(U32.to_nat(x), U32.to_nat(y)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(y)),
      Nat.is_eq(U32.to_nat(y), U32.to_nat(y)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_eq(z, U32.to_nat(y)),
        U32.to_nat(x), U32.to_nat(y), h),
      NatProof.NatPrf.is_eq_refl(U32.to_nat(y)))
  Arr.Arr.u32_is_eq_true(x, y,
    Equal.trans(Bool, U32.is_eq(x, y),
      Nat.is_eq(U32.to_nat(x), U32.to_nat(y)), True{},
      FU.FU.u32_is_eq_nat(x, y), hi))

# `a + (b + 1) == (a + b) + 1` for offsets that stay below `2^30`.
def EI.add_inc_r(+a: U32, +b: U32,
    +ha: {U32.is_lt(a, 1073741824) == True{} : Bool},
    +hb: {U32.is_lt(b, 1073741824) == True{} : Bool},
    +hbi: {U32.is_lt(U32.inc(b), 1073741824) == True{} : Bool},
    +hab: {U32.is_lt(U32.add(a, b), 1073741824) == True{} : Bool}) ->
  {U32.add(a, U32.inc(b)) == U32.inc(U32.add(a, b)) : U32}:
  +hbn : {U32.to_nat(U32.inc(b)) == Nat.add(1n, U32.to_nat(b)) : Nat} =
    WCP.WC.inc_nat(b, hb)
  +han : {U32.to_nat(U32.add(a, U32.inc(b)))
          == Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b))) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(a, U32.inc(b))),
      Nat.add(U32.to_nat(a), U32.to_nat(U32.inc(b))),
      Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b))),
      GL.GL.add_nat(a, U32.inc(b), ha, hbi),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(a), z),
        U32.to_nat(U32.inc(b)), Nat.add(1n, U32.to_nat(b)), hbn))
  +hay : {U32.to_nat(U32.inc(U32.add(a, b)))
          == Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.inc(U32.add(a, b))),
      Nat.add(1n, U32.to_nat(U32.add(a, b))),
      Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))),
      WCP.WC.inc_nat(U32.add(a, b), hab),
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), U32.to_nat(U32.add(a, b)),
        Nat.add(U32.to_nat(a), U32.to_nat(b)),
        GL.GL.add_nat(a, b, ha, hb)))
  +hmid : {Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b)))
           == Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))) : Nat} =
    Equal.trans(Nat, Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b))),
      Nat.add(Nat.add(U32.to_nat(a), 1n), U32.to_nat(b)),
      Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))),
      Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(a), 1n), U32.to_nat(b)),
        Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b))),
        NatProof.NatPrf.add_assoc(U32.to_nat(a), 1n, U32.to_nat(b))),
      Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(a), 1n), U32.to_nat(b)),
        Nat.add(Nat.add(1n, U32.to_nat(a)), U32.to_nat(b)),
        Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))),
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(b)),
          Nat.add(U32.to_nat(a), 1n), Nat.add(1n, U32.to_nat(a)),
          NatProof.NatPrf.add_comm(U32.to_nat(a), 1n)),
        NatProof.NatPrf.add_assoc(1n, U32.to_nat(a), U32.to_nat(b))))
  EI.u32_eq_of_nat_eq(U32.add(a, U32.inc(b)), U32.inc(U32.add(a, b)),
    Equal.trans(Nat, U32.to_nat(U32.add(a, U32.inc(b))),
      Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b))),
      U32.to_nat(U32.inc(U32.add(a, b))), han,
      Equal.trans(Nat, Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b))),
        Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))),
        U32.to_nat(U32.inc(U32.add(a, b))), hmid,
        Equal.sym(Nat, U32.to_nat(U32.inc(U32.add(a, b))),
          Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))), hay))))

# The run the insert's witness word names starts at the copy's destination.
def EI.run_off_inc(+c: U32, +g: U32, +w: U32,
    +ho: {U32.is_lt(Geo.off_wit(c, g), 1073741824) == True{} : Bool},
    +hw: {U32.is_lt(w, 1073741824) == True{} : Bool},
    +hwi: {U32.is_lt(U32.inc(w), 1073741824) == True{} : Bool},
    +hs: {U32.is_lt(U32.add(Geo.off_wit(c, g), w), 1073741824) == True{}
         : Bool}) ->
  {EP.EP.run_off(Geo.off_wit(c, g), U32.inc(w)) == WCP.WC.dst(c, g, w) : U32}:
  +einc : {U32.add(Geo.off_wit(c, g), U32.inc(w))
           == U32.inc(U32.add(Geo.off_wit(c, g), w)) : U32} =
    EI.add_inc_r(Geo.off_wit(c, g), w, ho, hw, hwi, hs)
  +e1 : {U32.add(Geo.off_wit(c, g), U32.inc(w))
         == U32.add(U32.add(Geo.off_wit(c, g), w), 1) : U32} =
    Equal.trans(U32, U32.add(Geo.off_wit(c, g), U32.inc(w)),
      U32.inc(U32.add(Geo.off_wit(c, g), w)),
      U32.add(U32.add(Geo.off_wit(c, g), w), 1), einc,
      Equal.sym(U32, U32.add(U32.add(Geo.off_wit(c, g), w), 1),
        U32.inc(U32.add(Geo.off_wit(c, g), w)),
        WCP.WC.add_one(U32.add(Geo.off_wit(c, g), w))))
  Equal.trans(U32, EP.EP.run_off(Geo.off_wit(c, g), U32.inc(w)),
    U32.sub(U32.add(U32.add(Geo.off_wit(c, g), w), 1), 1),
    WCP.WC.dst(c, g, w),
    Equal.cong(U32, U32, z => U32.sub(z, 1),
      U32.add(Geo.off_wit(c, g), U32.inc(w)),
      U32.add(U32.add(Geo.off_wit(c, g), w), 1), e1),
    WCP.WC.add_sub_cancel_r(U32.add(Geo.off_wit(c, g), w), 1))

# `to_nat(x) < to_nat(s)` puts `x` below `s + k` for a small `k`.
def EI.lt_of_lt_add(+x: U32, +s: U32, +k: U32,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +hk: {U32.is_lt(k, 1073741824) == True{} : Bool},
    +hxs: {Nat.is_lt(U32.to_nat(x), U32.to_nat(s)) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.add(s, k))) == True{} : Bool}:
  +e : {U32.to_nat(U32.add(s, k)) == Nat.add(U32.to_nat(s), U32.to_nat(k))
        : Nat} =
    GL.GL.add_nat(s, k, hs30, hk)
  +hle : {Nat.is_le(U32.to_nat(s), Nat.add(U32.to_nat(s), U32.to_nat(k)))
          == True{} : Bool} =
    FT.FT.nat_le_add_l(U32.to_nat(s), U32.to_nat(k))
  NatProof.Nat.is_lt_le_trans(U32.to_nat(x), U32.to_nat(s),
    U32.to_nat(U32.add(s, k)), hxs,
    Equal.trans(Bool, Nat.is_le(U32.to_nat(s), U32.to_nat(U32.add(s, k))),
      Nat.is_le(U32.to_nat(s), Nat.add(U32.to_nat(s), U32.to_nat(k))), True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_le(U32.to_nat(s), z), U32.to_nat(U32.add(s, k)),
        Nat.add(U32.to_nat(s), U32.to_nat(k)), e), hle))

# The four writes of a slot leave a cell below the slot untouched. The caller
# supplies the cell bounds; the single Nat order below the slot gives all four
# apartness facts the write chain needs.
def EI.vset4_below(+d: Nat, +t: EV.EV.Tr, +s: U32, +x: U32,
    +v1: U32, +v2: U32, +v3: U32, +v4: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +zx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hxs: {Nat.is_lt(U32.to_nat(x), U32.to_nat(s)) == True{} : Bool}) ->
  {EV.EV.vget(EI.vset4(t, s, v1, v2, v3, v4), x)
   == EV.EV.vget(t, x) : U32}:
  +n0 : {U32.is_eq(s, x) == False{} : Bool} =
    EI.u32_ne_of_gt(s, x, hxs)
  +h1n : {Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.add(s, 1))) == True{}
          : Bool} =
    EI.lt_of_lt_add(x, s, 1, hs30, {==}, hxs)
  +n1 : {U32.is_eq(U32.add(s, 1), x) == False{} : Bool} =
    EI.u32_ne_of_gt(U32.add(s, 1), x, h1n)
  +h2n : {Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.add(s, 2))) == True{}
          : Bool} =
    EI.lt_of_lt_add(x, s, 2, hs30, {==}, hxs)
  +n2 : {U32.is_eq(U32.add(s, 2), x) == False{} : Bool} =
    EI.u32_ne_of_gt(U32.add(s, 2), x, h2n)
  +h3n : {Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.add(s, 3))) == True{}
          : Bool} =
    EI.lt_of_lt_add(x, s, 3, hs30, {==}, hxs)
  +n3 : {U32.is_eq(U32.add(s, 3), x) == False{} : Bool} =
    EI.u32_ne_of_gt(U32.add(s, 3), x, h3n)
  EI.vset4_get_diff(d, t, s, x, v1, v2, v3, v4, hd, hlt, z0, z1, z2, z3, zx,
    n0, n1, n2, n3)

# `at(off, (1 + i) + j) == at(off, i + (1 + j))`: the cell at one step
# further along, read with the index shifted by one.
def EI.at_shift(+off: U32, +i: Nat, +j: Nat) ->
  {EP.EP.at(off, Nat.add(1n+i, j)) == EP.EP.at(off, Nat.add(i, 1n+j))
   : U32}:
  Equal.cong(Nat, U32, z => EP.EP.at(off, z), Nat.add(1n+i, j),
    Nat.add(i, 1n+j), EI.add_swap1(i, j))

# `at(off, i + 0) == at(off, i)`: the cell is the same one.
def EI.at_zero(+off: U32, +i: Nat) ->
  {EP.EP.at(off, Nat.add(i, 0n)) == EP.EP.at(off, i) : U32}:
  Equal.cong(Nat, U32, z => EP.EP.at(off, z), Nat.add(i, 0n), i,
    NatProof.NatPrf.add_zero(i))

# ---------------------------------------------------------------------------
# Table cells against the rest of the layout
# ---------------------------------------------------------------------------
#
# The target slot of an insert lies in the table. A cell there is below the
# witness arena and below the copy's destination, its high bits are zero, and it
# is apart from the two cursor cells. The facts are stated per cell so the run
# and slot lemmas can use them at each index.

# A table cell is below the witness arena.
def EI.tbl_lt_offwit(+c: U32, +g: U32, +y: U32,
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hy: {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                                           U32.to_nat(Geo.tt_size(c)))) == True{}
          : Bool}) ->
  {Nat.is_lt(U32.to_nat(y), U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool}:
  NatProof.Nat.is_lt_le_trans(U32.to_nat(y),
    Nat.add(U32.to_nat(Geo.off_tt(c, g)), U32.to_nat(Geo.tt_size(c))),
    U32.to_nat(Geo.off_wit(c, g)), hy, GL.GL.order_tt_wit(c, g, hlay))

# A table cell is below the array's cell count.
def EI.tbl_lt_total(+c: U32, +g: U32, +y: U32,
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hy: {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                                           U32.to_nat(Geo.tt_size(c)))) == True{}
          : Bool}) ->
  {Nat.is_lt(U32.to_nat(y), U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}:
  NatProof.Nat.is_lt_le_trans(U32.to_nat(y), U32.to_nat(Geo.off_wit(c, g)),
    U32.to_nat(Geo.total_size(c, g)),
    EI.tbl_lt_offwit(c, g, y, hlay, hy),
    NatProof.Nat.is_le_of_lt(U32.to_nat(Geo.off_wit(c, g)),
      U32.to_nat(Geo.total_size(c, g)), hwt))

# The high bits of a table cell are zero; the four writes of a slot may touch it.
def EI.tbl_zf(+d: Nat, +c: U32, +g: U32, +y: U32,
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hy: {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                                           U32.to_nat(Geo.tt_size(c)))) == True{}
          : Bool}) ->
  {Arr.Arr.u32_zero_from(d, y) == True{} : Bool}:
  WCP.WC.zf_of_total(d, c, g, y, hfit, EI.tbl_lt_total(c, g, y, hlay, hwt, hy))

# A table cell is apart from a qgen cell `off_qgen + k`.
def EI.tbl_ne_qgen(+c: U32, +g: U32, +y: U32, +k: U32,
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hk: {U32.is_lt(k, 768) == True{} : Bool},
    +hy: {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                                           U32.to_nat(Geo.tt_size(c)))) == True{}
          : Bool}) ->
  {U32.is_eq(y, U32.add(Geo.off_qgen(c, g), k)) == False{} : Bool}:
  GL.GL.ne_idx(y, U32.add(Geo.off_qgen(c, g), k),
    WCP.WC.table_lt_cell(c, g, y, k, hlay, hk, hy))

# A table cell is below the copy's destination at any cursor.
def EI.tbl_lt_dst(+c: U32, +g: U32, +y: U32, +cur: U32,
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hy: {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                                           U32.to_nat(Geo.tt_size(c)))) == True{}
          : Bool}) ->
  {Nat.is_lt(U32.to_nat(y), U32.to_nat(WCP.WC.dst(c, g, cur))) == True{}
   : Bool}:
  +eD : {U32.to_nat(WCP.WC.dst(c, g, cur))
         == Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)) : Nat} =
    WCP.WC.dst_nat(c, g, cur, GL.GL.off_wit_lt(c, g, hlay), hcur30)
  +hle : {Nat.is_le(U32.to_nat(Geo.off_wit(c, g)),
                    Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)))
          == True{} : Bool} =
    FT.FT.nat_le_add_l(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur))
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(y), U32.to_nat(WCP.WC.dst(c, g, cur))),
    Nat.is_lt(U32.to_nat(y),
      Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur))),
    True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(y), z),
      U32.to_nat(WCP.WC.dst(c, g, cur)),
      Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)), eD),
    NatProof.Nat.is_lt_le_trans(U32.to_nat(y),
      U32.to_nat(Geo.off_wit(c, g)),
      Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)),
      EI.tbl_lt_offwit(c, g, y, hlay, hy), hle))

# The last cell of the target slot is below the witness arena and below the
# destination.
def EI.slot3_lt_offwit(+c: U32, +g: U32, +s: U32,
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +hy3: {Nat.is_lt(U32.to_nat(U32.add(s, 3)),
                     Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                       U32.to_nat(Geo.tt_size(c)))) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(Geo.off_wit(c, g)))
   == True{} : Bool}:
  +es3 : {U32.to_nat(U32.add(s, 3)) == Nat.add(U32.to_nat(s), 3n) : Nat} =
    GL.GL.add_nat(s, 3, hs30, {==})
  Equal.trans(Bool,
    Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(Geo.off_wit(c, g))),
    Nat.is_lt(U32.to_nat(U32.add(s, 3)), U32.to_nat(Geo.off_wit(c, g))),
    True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(Geo.off_wit(c, g))),
      Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s, 3)),
      Equal.sym(Nat, U32.to_nat(U32.add(s, 3)), Nat.add(U32.to_nat(s), 3n),
        es3)),
    EI.tbl_lt_offwit(c, g, U32.add(s, 3), hlay, hy3))

# ---------------------------------------------------------------------------
# Single cells after the insert
# ---------------------------------------------------------------------------
#
# The insert's view is the copy's finished view with the four cells of the
# target slot overwritten. A cell above the slot keeps the copy's value; in the
# no-wrap branch the copy leaves it as it was, in the wrap branch the whole
# table is zero.

# A cell above the target slot is untouched by the four writes and unchanged by
# the no-wrap copy.
def EI.nw_cell_above(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +x: U32,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +zx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hxs: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(x)) == True{}
           : Bool},
    +hxlt: {Nat.is_lt(U32.to_nat(x), U32.to_nat(WCP.WC.dst(c, g, v)))
            == True{} : Bool},
    +hneqc: {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool},
    +hneqr: {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool}) ->
  {EV.EV.vget(
     EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), x)
   == EV.EV.vget(m0, x) : U32}:
  +hdnw : EV.EV.TDepth(d, WCP.WC.nwv(m0, src, c, g, n, hint, v)) =
    WCP.WC.nwv_depth(d, m0, src, c, g, n, hint, v, hdm0)
  Equal.trans(U32,
    EV.EV.vget(
      EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), x),
    EV.EV.vget(WCP.WC.nwv(m0, src, c, g, n, hint, v), x),
    EV.EV.vget(m0, x),
    EI.vset4_get_above(d, WCP.WC.nwv(m0, src, c, g, n, hint, v), s, x, k1, k2,
      k3, k4, hdnw, hlt, hs30, z0, z1, z2, z3, zx, hxs),
    WCP.WC.fv_below(d, c, g, m0, src, n, hint, v, False{}, N, x, hdm0, hlay,
      hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN, hxlt,
      hneqc, hneqr))

# A cell below the target slot is untouched by the four writes and unchanged by
# the no-wrap copy.
def EI.nw_cell_below(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +x: U32,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +zx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hxs: {Nat.is_lt(U32.to_nat(x), U32.to_nat(s)) == True{} : Bool},
    +hxlt: {Nat.is_lt(U32.to_nat(x), U32.to_nat(WCP.WC.dst(c, g, v)))
            == True{} : Bool},
    +hneqc: {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool},
    +hneqr: {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool}) ->
  {EV.EV.vget(
     EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), x)
   == EV.EV.vget(m0, x) : U32}:
  +hdnw : EV.EV.TDepth(d, WCP.WC.nwv(m0, src, c, g, n, hint, v)) =
    WCP.WC.nwv_depth(d, m0, src, c, g, n, hint, v, hdm0)
  Equal.trans(U32,
    EV.EV.vget(
      EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), x),
    EV.EV.vget(WCP.WC.nwv(m0, src, c, g, n, hint, v), x),
    EV.EV.vget(m0, x),
    EI.vset4_below(d, WCP.WC.nwv(m0, src, c, g, n, hint, v), s, x, k1, k2, k3,
      k4, hdnw, hlt, hs30, z0, z1, z2, z3, zx, hxs),
    WCP.WC.fv_below(d, c, g, m0, src, n, hint, v, False{}, N, x, hdm0, hlay,
      hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN, hxlt,
      hneqc, hneqr))

# A table cell is zero after a wrapping copy, whatever the target slot holds.
def EI.wr_cell_zero(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +y: U32,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pd0: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, 0)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(WCP.WC.dst(c, g, 0))) == True{}
           : Bool},
    +hy1: {Nat.is_le(U32.to_nat(Geo.off_tt(c, g)), U32.to_nat(y)) == True{}
           : Bool},
    +hy2: {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                                            U32.to_nat(Geo.tt_size(c)))) == True{}
           : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +zy: {Arr.Arr.u32_zero_from(d, y) == True{} : Bool},
    +hyt: {Bool.or(Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(y)),
                   Nat.is_lt(U32.to_nat(y), U32.to_nat(s))) == True{}
           : Bool}) ->
  {EV.EV.vget(
     EI.vset4(WCP.WC.nwv(
       WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
       hint, 0), s, k1, k2, k3, k4), y)
   == 0 : U32}:
  +hdz : EV.EV.TDepth(d, WCP.WC.nwv(
      WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
      hint, 0)) =
    WCP.WC.nwv_depth(d, WCP.WC.cwv(m0, c, g,
      EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0,
      WCP.WC.cwv_depth(d, m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g)), hdm0))
  +hcell : {EV.EV.vget(
      EI.vset4(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
        hint, 0), s, k1, k2, k3, k4), y)
      == EV.EV.vget(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
        hint, 0), y) : U32} =
    WCP.WC.or_elim(
      {EV.EV.vget(
        EI.vset4(WCP.WC.nwv(
          WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
          n, hint, 0), s, k1, k2, k3, k4), y)
        == EV.EV.vget(WCP.WC.nwv(
          WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
          n, hint, 0), y) : U32},
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(y)),
      Nat.is_lt(U32.to_nat(y), U32.to_nat(s)), hyt,
      ha => EI.vset4_get_above(d, WCP.WC.nwv(
          WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
          n, hint, 0), s, y, k1, k2, k3, k4, hdz, hlt, hs30, z0, z1, z2, z3,
        zy, ha),
      hb => EI.vset4_below(d, WCP.WC.nwv(
          WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
          n, hint, 0), s, y, k1, k2, k3, k4, hdz, hlt, hs30, z0, z1, z2, z3,
        zy, hb))
  Equal.trans(U32,
    EV.EV.vget(
      EI.vset4(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
        hint, 0), s, k1, k2, k3, k4), y),
    EV.EV.vget(WCP.WC.nwv(
      WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
      hint, 0), y),
    0, hcell,
    WCP.WC.fv_zero(d, c, g, m0, src, n, hint, v, N, y, hdm0, hlay, hlt, hfit,
      htot30, hsrc30, hn30, hwt, hNwit, eN, pd0, psN, hsd, hy1, hy2))

# ---------------------------------------------------------------------------
# Run cells of a kept slot
# ---------------------------------------------------------------------------
#
# A slot's run lies in the arena below the cursor. Its cells are above the
# table, inside the array, and apart from the two cursor cells, so the four
# writes of the insert and the copy leave them as they were.

# `j < k` and `run + k + 1 <= lim` put `run + j` below `lim`.
def EI.lt_run(+run: Nat, +j: Nat, +k: Nat, +lim: Nat,
    +hjk: {Nat.is_lt(j, k) == True{} : Bool},
    +hle: {Nat.is_le(Nat.add(Nat.add(run, k), 1n), lim) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(run, j), lim) == True{} : Bool}:
  +hs : {Nat.is_le(Nat.add(1n, j), k) == True{} : Bool} =
    EI.is_le_succ_of_lt(j, k, hjk)
  +hs2 : {Nat.is_le(Nat.add(j, 1n), k) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.add(j, 1n), k),
      Nat.is_le(Nat.add(1n, j), k), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(z, k), Nat.add(j, 1n), Nat.add(1n, j),
        NatProof.NatPrf.add_comm(j, 1n)), hs)
  +hA : {Nat.is_le(Nat.add(run, Nat.add(j, 1n)), Nat.add(run, k)) == True{}
         : Bool} =
    NatProof.Nat.is_le_add_l(Nat.add(j, 1n), k, run, hs2)
  +hB : {Nat.is_le(Nat.add(Nat.add(run, j), 1n), Nat.add(run, k)) == True{}
         : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.add(Nat.add(run, j), 1n), Nat.add(run, k)),
      Nat.is_le(Nat.add(run, Nat.add(j, 1n)), Nat.add(run, k)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.add(run, k)),
        Nat.add(Nat.add(run, j), 1n), Nat.add(run, Nat.add(j, 1n)),
        NatProof.NatPrf.add_assoc(run, j, 1n)), hA)
  +hC : {Nat.is_le(Nat.add(Nat.add(run, j), 1n),
                   Nat.add(Nat.add(run, k), 1n)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(Nat.add(run, j), 1n), Nat.add(run, k),
      Nat.add(Nat.add(run, k), 1n), hB,
      FT.FT.nat_le_add_l(Nat.add(run, k), 1n))
  +hD : {Nat.is_le(Nat.add(Nat.add(run, j), 1n), lim) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(Nat.add(run, j), 1n),
      Nat.add(Nat.add(run, k), 1n), lim, hC, hle)
  NatProof.Nat.is_lt_le_trans(Nat.add(run, j), Nat.add(Nat.add(run, j), 1n),
    lim, WCP.WC.lt_add_one(Nat.add(run, j)), hD)

# The run length is a power-of-two bound: the run and its hint cell fit in the
# arena, which fits in the array.
def EI.k_lt_pow(+d: Nat, +c: U32, +g: U32, +run: U32, +k: Nat, +cur: U32,
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hcw: {Nat.is_le(U32.to_nat(cur), U32.to_nat(Geo.wit_size(c))) == True{}
           : Bool},
    +hle: {Nat.is_le(Nat.add(Nat.add(U32.to_nat(run), k), 1n),
                     Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)))
           == True{} : Bool}) ->
  {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool}:
  +eW : {U32.to_nat(Geo.total_size(c, g))
         == Nat.add(U32.to_nat(Geo.off_wit(c, g)),
             U32.to_nat(Geo.wit_size(c))) : Nat} =
    GL.GL.off_wit_nat(c, g, hlay)
  +hT : {Nat.is_le(Nat.add(U32.to_nat(Geo.off_wit(c, g)),
                           U32.to_nat(cur)),
                   U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)),
        U32.to_nat(Geo.total_size(c, g))),
      Nat.is_le(Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)),
        Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(Geo.wit_size(c)))),
      True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_le(Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)),
          z),
        U32.to_nat(Geo.total_size(c, g)),
        Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(Geo.wit_size(c))),
        eW),
      FT.FT.nat_add_le_add(U32.to_nat(Geo.off_wit(c, g)),
        U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur),
        U32.to_nat(Geo.wit_size(c)),
        NatProof.Nat.is_le_refl(U32.to_nat(Geo.off_wit(c, g))), hcw))
  +h1 : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(run), k), 1n),
                  U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(Nat.add(U32.to_nat(run), k), 1n),
      Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)),
      U32.to_nat(Geo.total_size(c, g)), hle, hT)
  +h2 : {Nat.is_lt(Nat.add(U32.to_nat(run), k),
                   U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(run), k),
      Nat.add(Nat.add(U32.to_nat(run), k), 1n),
      U32.to_nat(Geo.total_size(c, g)),
      WCP.WC.lt_add_one(Nat.add(U32.to_nat(run), k)), h1)
  +h3 : {Nat.is_lt(k, U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(k, Nat.add(U32.to_nat(run), k),
      U32.to_nat(Geo.total_size(c, g)),
      NatProof.Nat.is_le_add_self_l(U32.to_nat(run), k), h2)
  NatProof.Nat.is_lt_le_trans(k, U32.to_nat(Geo.total_size(c, g)),
    FT.FT.pow2(d), h3, NatProof.Nat.is_le_of_lt(U32.to_nat(Geo.total_size(c, g)),
      FT.FT.pow2(d), hfit))

# The cursor plus the table end stays inside the array.
def EI.cur_le_total(+c: U32, +g: U32, +cur: U32,
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hcw: {Nat.is_le(U32.to_nat(cur), U32.to_nat(Geo.wit_size(c))) == True{}
           : Bool}) ->
  {Nat.is_le(Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)),
             U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}:
  Equal.trans(Bool,
    Nat.is_le(Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)),
      U32.to_nat(Geo.total_size(c, g))),
    Nat.is_le(Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)),
      Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(Geo.wit_size(c)))),
    True{},
    Equal.cong(Nat, Bool,
      z => Nat.is_le(Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)), z),
      U32.to_nat(Geo.total_size(c, g)),
      Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(Geo.wit_size(c))),
      GL.GL.off_wit_nat(c, g, hlay)),
    FT.FT.nat_add_le_add(U32.to_nat(Geo.off_wit(c, g)),
      U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur),
      U32.to_nat(Geo.wit_size(c)),
      NatProof.Nat.is_le_refl(U32.to_nat(Geo.off_wit(c, g))), hcw))

# A cell of a kept slot's run, in the view after the insert: the four writes are
# above it and the copy left it as it was.
def EI.run_cell(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +run: U32, +k: Nat, +i: Nat,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hlo: {Nat.is_le(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(run)) == True{}
           : Bool},
    +hle: {Nat.is_le(Nat.add(Nat.add(U32.to_nat(run), k), 1n),
                     Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(v)))
           == True{} : Bool},
    +hcw: {Nat.is_le(U32.to_nat(v), U32.to_nat(Geo.wit_size(c))) == True{}
           : Bool},
    +hik: {Nat.is_lt(i, k) == True{} : Bool}) ->
  {EV.EV.vget(
     EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
     EP.EP.at(run, i))
   == EV.EV.vget(m0, EP.EP.at(run, i)) : U32}:
  +x : U32 = EP.EP.at(run, i)
  +woff : U32 = Geo.off_wit(c, g)
  +hkpow : {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool} =
    EI.k_lt_pow(d, c, g, run, k, v, hlay, hfit, hcw, hle)
  +hT : {Nat.is_le(Nat.add(U32.to_nat(woff), U32.to_nat(v)),
                   U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    EI.cur_le_total(c, g, v, hlay, hcw)
  +hleT : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(run), k), 1n),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(Nat.add(U32.to_nat(run), k), 1n),
      Nat.add(U32.to_nat(woff), U32.to_nat(v)),
      U32.to_nat(Geo.total_size(c, g)), hle, hT)
  +hkT : {Nat.is_lt(Nat.add(U32.to_nat(run), k),
                    U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(run), k),
      Nat.add(Nat.add(U32.to_nat(run), k), 1n),
      U32.to_nat(Geo.total_size(c, g)),
      WCP.WC.lt_add_one(Nat.add(U32.to_nat(run), k)), hleT)
  +hrunT : {Nat.is_lt(U32.to_nat(run), U32.to_nat(Geo.total_size(c, g)))
            == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(U32.to_nat(run),
      Nat.add(U32.to_nat(run), k), U32.to_nat(Geo.total_size(c, g)),
      FT.FT.nat_le_add_l(U32.to_nat(run), k), hkT)
  +hrun30 : {U32.is_lt(run, 1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(run, Geo.total_size(c, g), 1073741824,
      WCP.WC.u32_lt_of_nat(run, Geo.total_size(c, g), hrunT), htot30)
  +hjpow : {Nat.is_lt(i, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(i, k, FT.FT.pow2(d), hik,
      NatProof.Nat.is_le_of_lt(k, FT.FT.pow2(d), hkpow))
  +hn : {U32.to_nat(U32.from_nat(i)) == i : Nat} =
    FT.FT.u32_to_nat_from_nat(d, i, hlt, hjpow)
  +hriT : {Nat.is_lt(Nat.add(U32.to_nat(run), i),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    EI.lt_run(U32.to_nat(run), i, k, U32.to_nat(Geo.total_size(c, g)), hik,
      hleT)
  +hiT : {Nat.is_lt(i, U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(i, Nat.add(U32.to_nat(run), i),
      U32.to_nat(Geo.total_size(c, g)),
      NatProof.Nat.is_le_add_self_l(U32.to_nat(run), i), hriT)
  +hiT2 : {Nat.is_lt(U32.to_nat(U32.from_nat(i)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.from_nat(i)), U32.to_nat(Geo.total_size(c, g))),
      Nat.is_lt(i, U32.to_nat(Geo.total_size(c, g))), True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z, U32.to_nat(Geo.total_size(c, g))),
        U32.to_nat(U32.from_nat(i)), i, hn),
      hiT)
  +hif : {U32.is_lt(U32.from_nat(i), 1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(U32.from_nat(i), Geo.total_size(c, g), 1073741824,
      WCP.WC.u32_lt_of_nat(U32.from_nat(i), Geo.total_size(c, g), hiT2),
      htot30)
  +hxnat : {U32.to_nat(x) == Nat.add(U32.to_nat(run), i) : Nat} =
    WCP.WC.add_from_nat(d, run, i, hlt, hrun30, hif, hjpow)
  +hkpow2 : {Nat.is_lt(Nat.add(U32.to_nat(run), k), FT.FT.pow2(d)) == True{}
             : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(run), k),
      U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d), hkT,
      NatProof.Nat.is_le_of_lt(U32.to_nat(Geo.total_size(c, g)),
        FT.FT.pow2(d), hfit))
  +zx : {Arr.Arr.u32_zero_from(d, x) == True{} : Bool} =
    WCP.WC.zf_cell(d, run, i, k, hlt, hrun30, hif, hik, hkpow2)
  +h1 : {Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(run)) == True{}
         : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(s), 3n),
      U32.to_nat(woff), U32.to_nat(run), hs_end, hlo)
  +h2 : {Nat.is_lt(Nat.add(U32.to_nat(s), 3n), Nat.add(U32.to_nat(run), i))
         == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(s), 3n),
      U32.to_nat(run), Nat.add(U32.to_nat(run), i), h1,
      FT.FT.nat_le_add_l(U32.to_nat(run), i))
  +hxs : {Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(x)) == True{}
          : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(x)),
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), Nat.add(U32.to_nat(run), i)),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(s), 3n), z),
        U32.to_nat(x), Nat.add(U32.to_nat(run), i), hxnat), h2)
  +hri : {Nat.is_lt(Nat.add(U32.to_nat(run), i),
                     Nat.add(U32.to_nat(woff), U32.to_nat(v))) == True{}
           : Bool} =
    EI.lt_run(U32.to_nat(run), i, k,
      Nat.add(U32.to_nat(woff), U32.to_nat(v)), hik, hle)
  +eD : {U32.to_nat(WCP.WC.dst(c, g, v))
         == Nat.add(U32.to_nat(woff), U32.to_nat(v)) : Nat} =
    WCP.WC.dst_nat(c, g, v, GL.GL.off_wit_lt(c, g, hlay), hcur30)
  +hxlt : {Nat.is_lt(U32.to_nat(x), U32.to_nat(WCP.WC.dst(c, g, v))) == True{}
           : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(x), U32.to_nat(WCP.WC.dst(c, g, v))),
      Nat.is_lt(Nat.add(U32.to_nat(run), i),
        Nat.add(U32.to_nat(woff), U32.to_nat(v))),
      True{},
      Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(x), U32.to_nat(WCP.WC.dst(c, g, v))),
        Nat.is_lt(Nat.add(U32.to_nat(run), i),
          U32.to_nat(WCP.WC.dst(c, g, v))),
        Nat.is_lt(Nat.add(U32.to_nat(run), i),
          Nat.add(U32.to_nat(woff), U32.to_nat(v))),
        Equal.cong(Nat, Bool,
          z => Nat.is_lt(z, U32.to_nat(WCP.WC.dst(c, g, v))),
          U32.to_nat(x), Nat.add(U32.to_nat(run), i), hxnat),
        Equal.cong(Nat, Bool,
          z => Nat.is_lt(Nat.add(U32.to_nat(run), i), z),
          U32.to_nat(WCP.WC.dst(c, g, v)),
          Nat.add(U32.to_nat(woff), U32.to_nat(v)), eD)),
      hri)
  +hcn : {Nat.is_lt(U32.to_nat(W.wcurcell(c, g)), Nat.add(U32.to_nat(run), i))
          == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(W.wcurcell(c, g)),
      U32.to_nat(run), Nat.add(U32.to_nat(run), i),
      NatProof.Nat.is_lt_le_trans(U32.to_nat(W.wcurcell(c, g)),
        U32.to_nat(woff),
        U32.to_nat(run), WCP.WC.wc_lt_wit(c, g, hlay), hlo),
      FT.FT.nat_le_add_l(U32.to_nat(run), i))
  +hneqc : {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool} =
    GL.GL.ne_idx_sym(x, W.wcurcell(c, g),
      Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(W.wcurcell(c, g)), U32.to_nat(x)),
        Nat.is_lt(U32.to_nat(W.wcurcell(c, g)),
          Nat.add(U32.to_nat(run), i)), True{},
        Equal.cong(Nat, Bool,
          z => Nat.is_lt(U32.to_nat(W.wcurcell(c, g)), z),
          U32.to_nat(x), Nat.add(U32.to_nat(run), i), hxnat), hcn))
  +hrn : {Nat.is_lt(U32.to_nat(W.wrescell(c, g)), Nat.add(U32.to_nat(run), i))
          == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(W.wrescell(c, g)),
      U32.to_nat(run), Nat.add(U32.to_nat(run), i),
      NatProof.Nat.is_lt_le_trans(U32.to_nat(W.wrescell(c, g)),
        U32.to_nat(woff),
        U32.to_nat(run), WCP.WC.wr_lt_wit(c, g, hlay), hlo),
      FT.FT.nat_le_add_l(U32.to_nat(run), i))
  +hneqr : {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool} =
    GL.GL.ne_idx_sym(x, W.wrescell(c, g),
      Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(W.wrescell(c, g)), U32.to_nat(x)),
        Nat.is_lt(U32.to_nat(W.wrescell(c, g)),
          Nat.add(U32.to_nat(run), i)), True{},
        Equal.cong(Nat, Bool,
          z => Nat.is_lt(U32.to_nat(W.wrescell(c, g)), z),
          U32.to_nat(x), Nat.add(U32.to_nat(run), i), hxnat), hrn))
  EI.nw_cell_above(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, x,
    hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN,
    psN, hs30, z0, z1, z2, z3, zx, hxs, hxlt, hneqc, hneqr)

# ---------------------------------------------------------------------------
# Run cells of a kept slot, folded
# ---------------------------------------------------------------------------
#
# The per-cell lemma above, folded over the run with the index as the loop
# variable: the remaining count `r` falls by one each step and the invariant
# `i + r == k` names the cell the step lemma is applied to.

# n < m and m = n + (1 + r) style bound, by induction on n.
def EI.lt_add_succ(+n: Nat, +r: Nat) ->
  {Nat.is_lt(n, Nat.add(n, 1n+r)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      EI.lt_add_succ(p, r)

# The run cells i .. i+r-1 of a kept slot are unchanged by the insert, as a
# Data record (EI.CellsSame), folded over r with the invariant i + r == k.
def EI.kept_fold(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +run: U32, +k: Nat,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hlo: {Nat.is_le(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(run)) == True{}
           : Bool},
    +hle: {Nat.is_le(Nat.add(Nat.add(U32.to_nat(run), k), 1n),
                     Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(v)))
           == True{} : Bool},
    +hcw: {Nat.is_le(U32.to_nat(v), U32.to_nat(Geo.wit_size(c))) == True{}
           : Bool},
    +r: Nat, +i: Nat, +e: {Nat.add(i, r) == k : Nat}) ->
  EI.CellsSame(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
    m0, run, i, r):
  match r:
    case 0n:
      Unit{}
    case 1n+rp:
      +hik : {Nat.is_lt(i, k) == True{} : Bool} =
        (%e : {Nat.is_lt(i, _) == True{} : Bool}
         EI.lt_add_succ(i, rp))
      +e2 : {Nat.add(1n+i, rp) == k : Nat} =
        Equal.trans(Nat, 1n+Nat.add(i, rp), Nat.add(i, 1n+rp), k,
          Equal.sym(Nat, Nat.add(i, 1n+rp), 1n+Nat.add(i, rp),
            NatProof.NatPrf.add_succ(i, rp)), e)
      (EI.run_cell(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, run, k, i, hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3, hs_end, hlo, hle, hcw, hik),
       EI.kept_fold(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, run, k, hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3, hs_end, hlo, hle, hcw, rp, 1n+i, e2))

# ---------------------------------------------------------------------------
# Run cells of the copied run
# ---------------------------------------------------------------------------
#
# The copy appends the current set's ids at the destination, so the cells
# `dst + i` of the view after the insert hold the cells `src + i` of the view
# before it. The block is stated cell by cell and folded over the count, with
# the destination cell of each step taken from the finished copy.

# The cells `dst + i` up to `dst + i + k - 1` hold the cells `src + i`.
def EI.CellsCopied(+a2: EV.EV.Tr, +a: EV.EV.Tr, +src: U32, +dst: U32, +i: Nat,
    k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+kp:
      {EV.EV.vget(a2, EP.EP.at(dst, i)) == EV.EV.vget(a, EP.EP.at(src, i))
       : U32}
      & EI.CellsCopied(a2, a, src, dst, 1n+i, kp)

# A cell of the copied run in the view after the insert: the four writes of the
# slot are below it and the copy put the source cell there.
def EI.copied_cell(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +i: Nat,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WCP.WC.dst(c, g, v))) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hj: {Nat.is_lt(i, N) == True{} : Bool}) ->
  {EV.EV.vget(
     EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
     EP.EP.at(WCP.WC.dst(c, g, v), i))
   == EV.EV.vget(m0, EP.EP.at(src, i)) : U32}:
  Arr.DPair{+pd1, +pd2} = pdN
  +dstv : U32 = WCP.WC.dst(c, g, v)
  +x : U32 = EP.EP.at(dstv, i)
  +hNpow : {Nat.is_lt(N, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(N, Nat.add(U32.to_nat(dstv), N),
      FT.FT.pow2(d), NatProof.Nat.is_le_add_self_l(U32.to_nat(dstv), N), pd1)
  +hjpow : {Nat.is_lt(i, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(i, N, FT.FT.pow2(d), hj,
      NatProof.Nat.is_le_of_lt(N, FT.FT.pow2(d), hNpow))
  +a1 : {Nat.is_lt(Nat.add(U32.to_nat(dstv), N),
                   U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dstv), N),
      Nat.add(Nat.add(U32.to_nat(dstv), N), 1n),
      U32.to_nat(Geo.total_size(c, g)),
      WCP.WC.lt_add_one(Nat.add(U32.to_nat(dstv), N)), pd2)
  +hNtot : {Nat.is_lt(N, U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(N, Nat.add(U32.to_nat(dstv), N),
      U32.to_nat(Geo.total_size(c, g)),
      NatProof.Nat.is_le_add_self_l(U32.to_nat(dstv), N), a1)
  +hiT : {Nat.is_lt(i, U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(i, N, U32.to_nat(Geo.total_size(c, g)), hj,
      NatProof.Nat.is_le_of_lt(N, U32.to_nat(Geo.total_size(c, g)), hNtot))
  +hn : {U32.to_nat(U32.from_nat(i)) == i : Nat} =
    FT.FT.u32_to_nat_from_nat(d, i, hlt, hjpow)
  +hiT2 : {Nat.is_lt(U32.to_nat(U32.from_nat(i)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.from_nat(i)), U32.to_nat(Geo.total_size(c, g))),
      Nat.is_lt(i, U32.to_nat(Geo.total_size(c, g))), True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z, U32.to_nat(Geo.total_size(c, g))),
        U32.to_nat(U32.from_nat(i)), i, hn),
      hiT)
  +hif : {U32.is_lt(U32.from_nat(i), 1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(U32.from_nat(i), Geo.total_size(c, g), 1073741824,
      WCP.WC.u32_lt_of_nat(U32.from_nat(i), Geo.total_size(c, g), hiT2),
      htot30)
  +hxnat : {U32.to_nat(x) == Nat.add(U32.to_nat(dstv), i) : Nat} =
    WCP.WC.add_from_nat(d, dstv, i, hlt, hdst30, hif, hjpow)
  +hlo : {Nat.is_le(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(dstv)) == True{}
          : Bool} =
    WCP.WC.dst_le_wit(c, g, v, GL.GL.off_wit_lt(c, g, hlay), hcur30)
  +h1 : {Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(dstv)) == True{}
         : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(s), 3n),
      U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(dstv), hs_end, hlo)
  +h2 : {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                   Nat.add(U32.to_nat(dstv), i)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(s), 3n), U32.to_nat(dstv),
      Nat.add(U32.to_nat(dstv), i), h1,
      FT.FT.nat_le_add_l(U32.to_nat(dstv), i))
  +hxs : {Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(x)) == True{}
          : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(x)),
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), Nat.add(U32.to_nat(dstv), i)),
      True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(Nat.add(U32.to_nat(s), 3n), z), U32.to_nat(x),
        Nat.add(U32.to_nat(dstv), i), hxnat), h2)
  +zx : {Arr.Arr.u32_zero_from(d, x) == True{} : Bool} =
    WCP.WC.zf_cell(d, dstv, i, N, hlt, hdst30, hif, hj, pd1)
  +hdnw : EV.EV.TDepth(d, WCP.WC.nwv(m0, src, c, g, n, hint, v)) =
    WCP.WC.nwv_depth(d, m0, src, c, g, n, hint, v, hdm0)
  Equal.trans(U32,
    EV.EV.vget(
      EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), x),
    EV.EV.vget(WCP.WC.nwv(m0, src, c, g, n, hint, v), x),
    EV.EV.vget(m0, EP.EP.at(src, i)),
    EI.vset4_get_above(d, WCP.WC.nwv(m0, src, c, g, n, hint, v), s, x, k1, k2,
      k3, k4, hdnw, hlt, hs30, z0, z1, z2, z3, zx, hxs),
    WCP.WC.nwv_cell(d, c, g, m0, src, n, hint, v, N, i, hdm0, hlay, hlt, hfit,
      htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, hsd, pdN, psN, hj))

# The copied cells, folded over the count with the invariant `i + r == N`.
def EI.copied_run(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WCP.WC.dst(c, g, v))) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +r: Nat, +i: Nat, +e: {Nat.add(i, r) == N : Nat}) ->
  EI.CellsCopied(
    EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), m0,
    src, WCP.WC.dst(c, g, v), i, r):
  match r:
    case 0n:
      Unit{}
    case 1n+rp:
      +hik : {Nat.is_lt(i, N) == True{} : Bool} =
        (%e : {Nat.is_lt(i, _) == True{} : Bool}
         EI.lt_add_succ(i, rp))
      +e2 : {Nat.add(1n+i, rp) == N : Nat} =
        Equal.trans(Nat, 1n+Nat.add(i, rp), Nat.add(i, 1n+rp), N,
          Equal.sym(Nat, Nat.add(i, 1n+rp), 1n+Nat.add(i, rp),
            NatProof.NatPrf.add_succ(i, rp)), e)
      (EI.copied_cell(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, i,
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
         pdN, psN, hsd, hs30, z0, z1, z2, z3, hs_end, hik),
       EI.copied_run(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
         pdN, psN, hsd, hs30, z0, z1, z2, z3, hs_end, rp, 1n+i, e2))

# The copied block, rebuilt as the cell chain of the run it names.
def EI.cells_copied_from(+a2: EV.EV.Tr, +a: EV.EV.Tr, +src: U32, +dst: U32,
    xs: +List<U32>, +i: Nat,
    cs: EI.CellsCopied(a2, a, src, dst, i, List.length(&2, U32, xs)),
    hs: EP.EP.CellsFrom(a, src, i, xs)) -> EP.EP.CellsFrom(a2, dst, i, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (e0, et) = cs
      (h0, ht) = hs
      (Equal.trans(U32, EV.EV.vget(a2, EP.EP.at(dst, i)),
         EV.EV.vget(a, EP.EP.at(src, i)), x, e0, h0),
       EI.cells_copied_from(a2, a, src, dst, t, 1n+i, et, ht))

# ---------------------------------------------------------------------------
# A slot whose witness cell is zero
# ---------------------------------------------------------------------------
#
# After a wrapping copy every table cell is zero, so no old slot of the table
# has a claim left: a claim starts from a nonzero witness cell, and the witness
# cell of every old slot is zero there.

def EI.wit_eq_true(+x: U32, +e: {x == 0 : U32}) ->
  {U32.is_eq(x, 0) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(x, 0), U32.is_eq(0, 0), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, 0), x, 0, e),
    Arr.Arr.u32_is_eq_refl(0))

def EI.slotok_zero(+m: EV.EV.Tr, +s0: U32, +woff: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +hz: {EV.EV.vget(m, U32.add(s0, 3)) == 0 : U32}) ->
  EP.EP.SlotOk(m, s0, woff, G, C):
  hw =>
    Empty.absurd(EI.SlotBody(m, s0, woff, G, C),
      EI.contra(U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0),
        EI.wit_eq_true(EV.EV.vget(m, U32.add(s0, 3)), hz), hw))

def EI.witslot_zero(+m: EV.EV.Tr, +s0: U32, +woff: U32, +wsz: U32, +cur: Nat,
    +hz: {EV.EV.vget(m, U32.add(s0, 3)) == 0 : U32}) ->
  EI.WitSlot(m, s0, woff, wsz, cur):
  hw =>
    Empty.absurd(EI.WitBody(m, s0, woff, wsz, cur),
      EI.contra(U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0),
        EI.wit_eq_true(EV.EV.vget(m, U32.add(s0, 3)), hz), hw))

# ---------------------------------------------------------------------------
# A block of equal cells as the reusable Bool fact
# ---------------------------------------------------------------------------

# Cell equality gives the comparison the block fact is built from.
def EI.u32_eq_is_eq(+a: U32, +b: U32, +e: {a == b : U32}) ->
  {U32.is_eq(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(b, b), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, b), a, b, e),
    Arr.Arr.u32_is_eq_refl(b))

# The block equality in the form the slot lemmas take it.
def EI.same_kept(+a2: EV.EV.Tr, +a: EV.EV.Tr, +off: U32, +k: Nat, +i: Nat,
    cs: EI.CellsSame(a2, a, off, i, k)) ->
  {EI.Kept(a2, a, off, k, i) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      (e0, et) = cs
      Logic.Proof.and_intro(
        U32.is_eq(EV.EV.vget(a2, EP.EP.at(off, i)),
          EV.EV.vget(a, EP.EP.at(off, i))),
        EI.Kept(a2, a, off, kp, 1n+i),
        EI.u32_eq_is_eq(EV.EV.vget(a2, EP.EP.at(off, i)),
          EV.EV.vget(a, EP.EP.at(off, i)), e0),
        EI.same_kept(a2, a, off, kp, 1n+i, et))

# ---------------------------------------------------------------------------
# A table cell outside the target slot
# ---------------------------------------------------------------------------
#
# The insert writes the four cells of one slot. A cell of another slot is
# either below the written cells or above them, so the four writes leave it
# alone; the copy leaves it alone too, in the no-wrap branch because it lies
# below the destination.

def EI.nw_cell_off(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +x: U32,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hx: {Nat.is_lt(U32.to_nat(x), Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                                           U32.to_nat(Geo.tt_size(c)))) == True{}
          : Bool},
    +hyt: {Bool.or(Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(x)),
                   Nat.is_lt(U32.to_nat(x), U32.to_nat(s))) == True{} : Bool}) ->
  {EV.EV.vget(
     EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), x)
   == EV.EV.vget(m0, x) : U32}:
  +hxlt : {Nat.is_lt(U32.to_nat(x), U32.to_nat(WCP.WC.dst(c, g, v))) == True{}
           : Bool} =
    EI.tbl_lt_dst(c, g, x, v, hlay, hwt, hcur30, hx)
  +zx : {Arr.Arr.u32_zero_from(d, x) == True{} : Bool} =
    EI.tbl_zf(d, c, g, x, hlay, hfit, hwt, hx)
  +hnc : {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool} =
    EI.tbl_ne_qgen(c, g, x, 614, hlay, {==}, hx)
  +hnr : {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool} =
    EI.tbl_ne_qgen(c, g, x, 615, hlay, {==}, hx)
  WCP.WC.or_elim(
    {EV.EV.vget(
       EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), x)
     == EV.EV.vget(m0, x) : U32},
    Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(x)),
    Nat.is_lt(U32.to_nat(x), U32.to_nat(s)), hyt,
    ha => EI.nw_cell_above(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
      x, hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
      pdN, psN, hs30, z0, z1, z2, z3, zx, ha, hxlt, hnc, hnr),
    hb => EI.nw_cell_below(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
      x, hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
      pdN, psN, hs30, z0, z1, z2, z3, zx, hb, hxlt, hnc, hnr))

# ---------------------------------------------------------------------------
# ---------------------------------------------------------------------------
# ---------------------------------------------------------------------------
# A slot whose cells and run did not move
# ---------------------------------------------------------------------------
#
# The block fold hands the run's cell equalities over as data, so the slot
# lemma takes them directly: the packed and the witness cell still hold what
# they held, and the cells of the run below `lim` did not move.

def EI.slot_keep_go(+m: EV.EV.Tr, +m2: EV.EV.Tr, +s0: U32, +woff: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    res: EI.SlotBody(m, s0, woff, G, C),
    +hp: {EV.EV.vget(m2, U32.add(s0, 2)) == EV.EV.vget(m, U32.add(s0, 2))
          : U32},
    +hw: {EV.EV.vget(m2, U32.add(s0, 3)) == EV.EV.vget(m, U32.add(s0, 3))
          : U32},
    cs: EI.CellsSame(m2, m,
      EP.EP.run_off(woff, EV.EV.vget(m, U32.add(s0, 3))), 0n,
      EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2))))) ->
  EI.SlotBody(m2, s0, woff, G, C):
  (+ids, rest) = res
  (cells, rest2) = rest
  (+hlenm, rest3) = rest2
  (+W, rest4) = rest3
  (hdecm, lbm) = rest4
  +rm : U32 = EP.EP.run_off(woff, EV.EV.vget(m, U32.add(s0, 3)))
  +nm : Nat = EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2)))
  +er2 : {EP.EP.run_off(woff, EV.EV.vget(m2, U32.add(s0, 3))) == rm : U32} =
    Equal.cong(U32, U32, z => EP.EP.run_off(woff, z),
      EV.EV.vget(m2, U32.add(s0, 3)), EV.EV.vget(m, U32.add(s0, 3)), hw)
  +ecs : {EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2)))
          == List.length(&2, U32, ids) : Nat} =
    Equal.sym(Nat, List.length(&2, U32, ids),
      EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2))), hlenm)
  cs2 : EI.CellsSame(m2, m, rm, 0n, List.length(&2, U32, ids)) =
    %ecs : EI.CellsSame(m2, m, rm, 0n, _)
    cs
  cells2 : EP.EP.CellsFrom(m2, rm, 0n, ids) =
    EI.cells_from_same(m2, m, rm, ids, 0n, cs2, cells)
  +e2 : {List.length(&2, U32, ids)
         == EP.EP.pk_n(EV.EV.vget(m2, U32.add(s0, 2))) : Nat} =
    Equal.trans(Nat, List.length(&2, U32, ids), nm,
      EP.EP.pk_n(EV.EV.vget(m2, U32.add(s0, 2))), hlenm,
      Equal.sym(Nat, EP.EP.pk_n(EV.EV.vget(m2, U32.add(s0, 2))), nm,
        Equal.cong(U32, Nat, z => EP.EP.pk_n(z),
          EV.EV.vget(m2, U32.add(s0, 2)), EV.EV.vget(m, U32.add(s0, 2)), hp)))
  +ev2 : {EP.EP.pk_val(EV.EV.vget(m, U32.add(s0, 2)))
          == EP.EP.pk_val(EV.EV.vget(m2, U32.add(s0, 2))) : Nat} =
    Equal.cong(U32, Nat, z => EP.EP.pk_val(z),
      EV.EV.vget(m, U32.add(s0, 2)), EV.EV.vget(m2, U32.add(s0, 2)),
      Equal.sym(U32, EV.EV.vget(m2, U32.add(s0, 2)),
        EV.EV.vget(m, U32.add(s0, 2)), hp))
  (ids,
   (EI.cells_run(m2, woff, EV.EV.vget(m2, U32.add(s0, 3)), rm, ids,
      Equal.sym(U32, EP.EP.run_off(woff, EV.EV.vget(m2, U32.add(s0, 3))), rm,
        er2), cells2),
    (e2, (W, (hdecm,
      EI.lb_val(G, W, EP.EP.pk_val(EV.EV.vget(m, U32.add(s0, 2))),
        EP.EP.pk_val(EV.EV.vget(m2, U32.add(s0, 2))), ev2, lbm))))))

def EI.slot_keep(+m: EV.EV.Tr, +m2: EV.EV.Tr, +s0: U32, +woff: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    cs: EI.CellsSame(m2, m,
      EP.EP.run_off(woff, EV.EV.vget(m, U32.add(s0, 3))), 0n,
      EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2)))),
    ok: EP.EP.SlotOk(m, s0, woff, G, C),
    +hp: {EV.EV.vget(m2, U32.add(s0, 2)) == EV.EV.vget(m, U32.add(s0, 2))
          : U32},
    +hw: {EV.EV.vget(m2, U32.add(s0, 3)) == EV.EV.vget(m, U32.add(s0, 3))
          : U32}) ->
  EP.EP.SlotOk(m2, s0, woff, G, C):
  hw2 =>
    +hm : {U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0) == False{} : Bool} =
      Equal.trans(Bool,
        U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0),
        U32.is_eq(EV.EV.vget(m2, U32.add(s0, 3)), 0), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
          EV.EV.vget(m, U32.add(s0, 3)), EV.EV.vget(m2, U32.add(s0, 3)),
          Equal.sym(U32, EV.EV.vget(m2, U32.add(s0, 3)),
            EV.EV.vget(m, U32.add(s0, 3)), hw)),
        hw2)
    EI.slot_keep_go(m, m2, s0, woff, G, C, ok(hm), hp, hw, cs)

# ---------------------------------------------------------------------------
# The two read cells of a kept slot
# ---------------------------------------------------------------------------
#
# A slot is read through its packed cell `s0 + 2` and its witness cell
# `s0 + 3`. Both are inside the table, and a slot that is not the target slot
# lies either entirely below its four cells or entirely above them.

# The two read cells keep their order.
def EI.add2_3(+s0: U32,
    +hs30: {U32.is_lt(s0, 1073741824) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(U32.add(s0, 2)), U32.to_nat(U32.add(s0, 3)))
   == True{} : Bool}:
  +e2 : {U32.to_nat(U32.add(s0, 2)) == Nat.add(U32.to_nat(s0), 2n) : Nat} =
    GL.GL.add_nat(s0, 2, hs30, {==})
  +e3 : {U32.to_nat(U32.add(s0, 3)) == Nat.add(U32.to_nat(s0), 3n) : Nat} =
    GL.GL.add_nat(s0, 3, hs30, {==})
  +h : {Nat.is_le(Nat.add(U32.to_nat(s0), 2n), Nat.add(U32.to_nat(s0), 3n))
        == True{} : Bool} =
    NatProof.Nat.is_le_add_l(2n, 3n, U32.to_nat(s0), {==})
  Equal.trans(Bool,
    Nat.is_le(U32.to_nat(U32.add(s0, 2)), U32.to_nat(U32.add(s0, 3))),
    Nat.is_le(Nat.add(U32.to_nat(s0), 2n), Nat.add(U32.to_nat(s0), 3n)),
    True{},
    Equal.trans(Bool,
      Nat.is_le(U32.to_nat(U32.add(s0, 2)), U32.to_nat(U32.add(s0, 3))),
      Nat.is_le(Nat.add(U32.to_nat(s0), 2n), U32.to_nat(U32.add(s0, 3))),
      Nat.is_le(Nat.add(U32.to_nat(s0), 2n), Nat.add(U32.to_nat(s0), 3n)),
      Equal.cong(Nat, Bool,
        z => Nat.is_le(z, U32.to_nat(U32.add(s0, 3))),
        U32.to_nat(U32.add(s0, 2)), Nat.add(U32.to_nat(s0), 2n), e2),
      Equal.cong(Nat, Bool,
        z => Nat.is_le(Nat.add(U32.to_nat(s0), 2n), z),
        U32.to_nat(U32.add(s0, 3)), Nat.add(U32.to_nat(s0), 3n), e3)),
    h)

# A slot entirely below the target slot, or entirely above it: its first read
# cell is outside the written cells.
def EI.side2(+s: U32, +s0: U32,
    +hs30: {U32.is_lt(s0, 1073741824) == True{} : Bool},
    +h: {Bool.or(
           Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
           Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{}
        : Bool}) ->
  {Bool.or(
     Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
     Nat.is_lt(U32.to_nat(U32.add(s0, 2)), U32.to_nat(s))) == True{} : Bool}:
  +hle : {Nat.is_le(U32.to_nat(U32.add(s0, 2)), U32.to_nat(U32.add(s0, 3)))
          == True{} : Bool} =
    EI.add2_3(s0, hs30)
  WCP.WC.or_elim(
    {Bool.or(
       Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
       Nat.is_lt(U32.to_nat(U32.add(s0, 2)), U32.to_nat(s))) == True{} : Bool},
    Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
    Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s)), h,
    ha => WCP.WC.or_l(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 2)), U32.to_nat(s)), ha),
    hb => WCP.WC.or_r(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 2)), U32.to_nat(s)),
      NatProof.Nat.is_le_lt_trans(U32.to_nat(U32.add(s0, 2)),
        U32.to_nat(U32.add(s0, 3)), U32.to_nat(s), hle, hb)))

# The same at the slot's second read cell.
def EI.side3(+s: U32, +s0: U32,
    +hs30: {U32.is_lt(s0, 1073741824) == True{} : Bool},
    +h: {Bool.or(
           Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
           Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{}
        : Bool}) ->
  {Bool.or(
     Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 3))),
     Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{} : Bool}:
  +hle : {Nat.is_le(U32.to_nat(U32.add(s0, 2)), U32.to_nat(U32.add(s0, 3)))
          == True{} : Bool} =
    EI.add2_3(s0, hs30)
  WCP.WC.or_elim(
    {Bool.or(
       Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 3))),
       Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{} : Bool},
    Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
    Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s)), h,
    ha => WCP.WC.or_l(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 3))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s)),
      NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(s), 3n),
        U32.to_nat(U32.add(s0, 2)), U32.to_nat(U32.add(s0, 3)), ha, hle)),
    hb => WCP.WC.or_r(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 3))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s)), hb))

# A kept slot keeps its claim: its two read cells are outside the written slot
# and the cells of its run are above the table, so neither the four writes nor
# the copy touched them.
def EI.nw_keep_ok(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +s0: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hx3: {Nat.is_lt(U32.to_nat(U32.add(s0, 3)),
                     Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                       U32.to_nat(Geo.tt_size(c)))) == True{} : Bool},
    +hside: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
        Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{}
      : Bool},
    +hlo: {Nat.is_le(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(EP.EP.run_off(Geo.off_wit(c, g),
                       EV.EV.vget(m0, U32.add(s0, 3))))) == True{} : Bool},
    +hle: {Nat.is_le(Nat.add(Nat.add(
                       U32.to_nat(EP.EP.run_off(Geo.off_wit(c, g),
                         EV.EV.vget(m0, U32.add(s0, 3)))),
                       EP.EP.pk_n(EV.EV.vget(m0, U32.add(s0, 2)))), 1n),
                     Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(v)))
           == True{} : Bool},
    +hcw: {Nat.is_le(U32.to_nat(v), U32.to_nat(Geo.wit_size(c))) == True{}
           : Bool},
    +hs0: {U32.is_lt(s0, 1073741824) == True{} : Bool},
    ok: EP.EP.SlotOk(m0, s0, Geo.off_wit(c, g), G, C)) ->
  EP.EP.SlotOk(
    EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), s0,
    Geo.off_wit(c, g), G, C):
  +h2 : {Nat.is_lt(U32.to_nat(U32.add(s0, 2)),
                   Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c)))) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(U32.to_nat(U32.add(s0, 2)),
      U32.to_nat(U32.add(s0, 3)),
      Nat.add(U32.to_nat(Geo.off_tt(c, g)), U32.to_nat(Geo.tt_size(c))),
      EI.add2_3(s0, hs0), hx3)
  +hyt2 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 2)), U32.to_nat(s))) == True{} : Bool} =
    EI.side2(s, s0, hs0, hside)
  +hyt3 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 3))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{} : Bool} =
    EI.side3(s, s0, hs0, hside)
  +hp : {EV.EV.vget(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2,
                    k3, k4), U32.add(s0, 2))
         == EV.EV.vget(m0, U32.add(s0, 2)) : U32} =
    EI.nw_cell_off(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
      U32.add(s0, 2), hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30,
      hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3, h2, hyt2)
  +hw : {EV.EV.vget(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2,
                    k3, k4), U32.add(s0, 3))
         == EV.EV.vget(m0, U32.add(s0, 3)) : U32} =
    EI.nw_cell_off(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
      U32.add(s0, 3), hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30,
      hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3, hx3, hyt3)
  cs : EI.CellsSame(
      EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), m0,
      EP.EP.run_off(Geo.off_wit(c, g), EV.EV.vget(m0, U32.add(s0, 3))), 0n,
      EP.EP.pk_n(EV.EV.vget(m0, U32.add(s0, 2)))) =
    EI.kept_fold(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
      EP.EP.run_off(Geo.off_wit(c, g), EV.EV.vget(m0, U32.add(s0, 3))),
      EP.EP.pk_n(EV.EV.vget(m0, U32.add(s0, 2))), hdm0, hlay, hlt, hfit,
      htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0, z1,
      z2, z3, hs_end, hlo, hle, hcw,
      EP.EP.pk_n(EV.EV.vget(m0, U32.add(s0, 2))), 0n, {==})
  EI.slot_keep(m0,
    EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), s0,
    Geo.off_wit(c, g), G, C, cs, ok, hp, hw)

# ---------------------------------------------------------------------------
# The cursor after the insert
# ---------------------------------------------------------------------------
#
# The insert leaves the cursor at `cur + n + 1`. A kept slot sees the cursor
# only grow, and the written slot's run ends exactly at the new cursor. The
# invariant tracks the cursor as the Nat cell value it names, so these are
# plain Nat bounds.

# The next cursor names at least the old one.
def EI.cur_le_new(+cur: U32, +N: Nat) ->
  {Nat.is_le(U32.to_nat(cur), Nat.add(Nat.add(U32.to_nat(cur), N), 1n))
   == True{} : Bool}:
  +h1 : {Nat.is_le(U32.to_nat(cur), Nat.add(U32.to_nat(cur), N)) == True{}
         : Bool} =
    FT.FT.nat_le_add_l(U32.to_nat(cur), N)
  +h2 : {Nat.is_le(Nat.add(U32.to_nat(cur), N),
                   Nat.add(Nat.add(U32.to_nat(cur), N), 1n)) == True{}
         : Bool} =
    FT.FT.nat_le_add_l(Nat.add(U32.to_nat(cur), N), 1n)
  NatProof.Nat.is_le_trans(U32.to_nat(cur), Nat.add(U32.to_nat(cur), N),
    Nat.add(Nat.add(U32.to_nat(cur), N), 1n), h1, h2)

# `a <= b` from `x + a <= x + b`.
def EI.le_add_cancel(+x: Nat, +a: Nat, +b: Nat,
    h: {Nat.is_le(Nat.add(x, a), Nat.add(x, b)) == True{} : Bool}) ->
  {Nat.is_le(a, b) == True{} : Bool}:
  match x:
    case 0n:
      h
    case 1n+xp:
      EI.le_add_cancel(xp, a, b, h)

# The copy's arena fit, read as a bound on the next cursor.
def EI.cur1_le_wit(+c: U32, +g: U32, +cur: U32, +N: Nat, +dst: U32,
    +eD: {U32.to_nat(dst)
         == Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(cur)) : Nat},
    +efit: {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), N), 1n),
                      Nat.add(U32.to_nat(Geo.off_wit(c, g)),
                        U32.to_nat(Geo.wit_size(c)))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(U32.to_nat(cur), N), 1n),
             U32.to_nat(Geo.wit_size(c))) == True{} : Bool}:
  +w : Nat = U32.to_nat(Geo.off_wit(c, g))
  +x : Nat = Nat.add(Nat.add(U32.to_nat(cur), N), 1n)
  +eL : {Nat.add(Nat.add(U32.to_nat(dst), N), 1n) == Nat.add(w, x) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(dst), N), 1n),
      Nat.add(Nat.add(Nat.add(w, U32.to_nat(cur)), N), 1n),
      Nat.add(w, x),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, N), 1n),
        U32.to_nat(dst), Nat.add(w, U32.to_nat(cur)), eD),
      Equal.trans(Nat, Nat.add(Nat.add(Nat.add(w, U32.to_nat(cur)), N), 1n),
        Nat.add(Nat.add(w, Nat.add(U32.to_nat(cur), N)), 1n),
        Nat.add(w, x),
        Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
          Nat.add(Nat.add(w, U32.to_nat(cur)), N),
          Nat.add(w, Nat.add(U32.to_nat(cur), N)),
          NatProof.NatPrf.add_assoc(w, U32.to_nat(cur), N)),
        NatProof.NatPrf.add_assoc(w, Nat.add(U32.to_nat(cur), N), 1n)))
  +efit2 : {Nat.is_le(Nat.add(w, x), Nat.add(w,
               U32.to_nat(Geo.wit_size(c)))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(w, U32.to_nat(Geo.wit_size(c))),
      Nat.add(Nat.add(U32.to_nat(dst), N), 1n), Nat.add(w, x), eL, efit)
  EI.le_add_cancel(w, x, U32.to_nat(Geo.wit_size(c)), efit2)



# The slot the insert writes: both the claim and the run bound come from the
# four cells that were written and the run the copy placed at the cursor.
def EI.new_pair(+a: EV.EV.Tr, +s: U32, +woff: U32, +wsz: U32, +cur1: Nat,
    +run: U32, +wo: U32, +n: U32, +N: Nat, +ret: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>, +ids: +List<U32>,
    +S: +List<+List<Nat>>,
    +hnp: {EP.EP.pk_n(EV.EV.vget(a, U32.add(s, 2))) == U32.to_nat(n) : Nat},
    +hvp: {EP.EP.pk_val(EV.EV.vget(a, U32.add(s, 2)))
           == U32.to_nat(U32.and(ret, 262143)) : Nat},
    +pw: {EV.EV.vget(a, U32.add(s, 3)) == wo : U32},
    +pr: {EP.EP.run_off(woff, wo) == run : U32},
    cp: EP.EP.CellsFrom(a, run, 0n, ids),
    +hl: {List.length(&2, U32, ids) == U32.to_nat(n) : Nat},
    +hd: {EP.EP.decode(C, ids) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    hb: FG.FG.LB(G, S, U32.to_nat(U32.and(ret, 262143))),
    +eN: {U32.to_nat(n) == N : Nat},
    +hrun: {Nat.add(Nat.add(U32.to_nat(run), N), 1n)
            == Nat.add(U32.to_nat(woff), cur1) : Nat},
    +hlow: {Nat.is_le(U32.to_nat(woff), U32.to_nat(run)) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(wsz)) == True{} : Bool}) ->
  EP.EP.SlotOk(a, s, woff, G, C) & EI.WitSlot(a, s, woff, wsz, cur1):
  +hnp2 : {EP.EP.pk_n(EV.EV.vget(a, U32.add(s, 2))) == N : Nat} =
    Equal.trans(Nat, EP.EP.pk_n(EV.EV.vget(a, U32.add(s, 2))), U32.to_nat(n),
      N, hnp, eN)
  (EI.slotok_new(a, s, woff, G, C, n, ret, wo, run, ids, S, hnp, hvp, pw, pr,
     cp, hl, hd, hb),
   EI.witslot_new(a, s, woff, wsz, cur1, run, wo, N, hnp2, pw, pr, hrun, hlow,
     hcw))

# ---------------------------------------------------------------------------
# The slots of a bucket against the target slot
# ---------------------------------------------------------------------------
#
# The four cells of a bucket are `bucket + h` with `h` in {0, 4}, and a cell of
# a slot is `bucket + h + k` with `k` below four. The value of a slot's first
# cell is the table offset plus eight times the bucket number plus the half.

# The value of a bucket's slot start.
def EI.bucket_h_nat(+c: U32, +gg: U32, +b: U32, +h: U32,
    +hh30: {U32.is_lt(h, 1073741824) == True{} : Bool},
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, gg), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                     U32.to_nat(Geo.tt_size(c))) : Nat}) ->
  {U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), h))
   == Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
        EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), h)),
    Nat.add(U32.to_nat(EP.EP.bucket(c, gg, b)), U32.to_nat(h)),
    Nat.add(Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
        EI.dbln(3n, U32.to_nat(b))), U32.to_nat(h)),
    GL.GL.add_nat(EP.EP.bucket(c, gg, b), h,
      EI.bucket_lt30(c, gg, b, hb, hzt, hbz, hoff, hsize, hoffs, hoffs_nat),
      hh30),
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(h)),
      U32.to_nat(EP.EP.bucket(c, gg, b)),
      Nat.add(U32.to_nat(Geo.off_tt(c, gg)), EI.dbln(3n, U32.to_nat(b))),
      EI.bucket_nat(c, gg, b, hb, hzt, hbz, hoff, hsize)))

# A bucket above the target bucket: the target slot's last cell is below the
# other bucket's first cell, so the target's four cells are below all of the
# other bucket's cells.
def EI.slot3_lt_hi(+o: Nat, +m1: Nat, +m2: Nat, +hh: Nat, +h: U32, +k: U32,
    +hh4: {Nat.is_le(hh, 4n) == True{} : Bool},
    +hm: {Nat.is_le(Nat.add(8n, m1), m2) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m1), hh), 3n),
     Nat.add(Nat.add(Nat.add(o, m2), U32.to_nat(h)), U32.to_nat(k)))
   == True{} : Bool}:
  +hA1 : {Nat.is_le(Nat.add(Nat.add(o, m1), hh), Nat.add(Nat.add(o, m1), 4n))
          == True{} : Bool} =
    FT.FT.nat_add_le_add(Nat.add(o, m1), Nat.add(o, m1), hh, 4n,
      NatProof.Nat.is_le_refl(Nat.add(o, m1)), hh4)
  +hA2 : {Nat.is_le(Nat.add(Nat.add(Nat.add(o, m1), hh), 3n),
                    Nat.add(Nat.add(Nat.add(o, m1), 4n), 3n)) == True{}
          : Bool} =
    FT.FT.nat_add_le_add(Nat.add(Nat.add(o, m1), hh),
      Nat.add(Nat.add(o, m1), 4n), 3n, 3n, hA1,
      NatProof.Nat.is_le_refl(3n))
  +hA3 : {Nat.is_le(Nat.add(Nat.add(Nat.add(o, m1), hh), 3n),
                    Nat.add(Nat.add(o, m1), 7n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(Nat.add(Nat.add(o, m1), hh), 3n),
      Nat.add(Nat.add(Nat.add(o, m1), 4n), 3n), Nat.add(Nat.add(o, m1), 7n),
      NatProof.NatPrf.add_assoc(Nat.add(o, m1), 4n, 3n), hA2)
  +e8 : {Nat.add(m1, 7n) == Nat.add(7n, m1) : Nat} =
    NatProof.NatPrf.add_comm(m1, 7n)
  +h78 : {Nat.is_lt(Nat.add(m1, 7n), Nat.add(8n, m1)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(Nat.add(m1, 7n), Nat.add(8n, m1)),
      Nat.is_lt(Nat.add(7n, m1), Nat.add(8n, m1)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(8n, m1)),
        Nat.add(m1, 7n), Nat.add(7n, m1), e8),
      NatProof.Nat.is_lt_succ_of_le(Nat.add(7n, m1), Nat.add(7n, m1),
        NatProof.Nat.is_le_refl(Nat.add(7n, m1))))
  +hm2 : {Nat.is_lt(Nat.add(m1, 7n), m2) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(m1, 7n), Nat.add(8n, m1), m2, h78, hm)
  +hbound : {Nat.is_lt(Nat.add(o, Nat.add(m1, 7n)), Nat.add(o, m2)) == True{}
             : Bool} =
    FT.FT.nat_lt_add_l(Nat.add(m1, 7n), m2, o, hm2)
  +hB : {Nat.is_lt(Nat.add(Nat.add(o, m1), 7n), Nat.add(o, m2)) == True{}
         : Bool} =
    Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(o, m1), 7n), Nat.add(o, m2)),
      Nat.is_lt(Nat.add(o, Nat.add(m1, 7n)), Nat.add(o, m2)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(o, m2)),
        Nat.add(Nat.add(o, m1), 7n), Nat.add(o, Nat.add(m1, 7n)),
        NatProof.NatPrf.add_assoc(o, m1, 7n)),
      hbound)
  +hAB : {Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m1), hh), 3n),
                    Nat.add(o, m2)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(Nat.add(Nat.add(o, m1), hh), 3n),
      Nat.add(Nat.add(o, m1), 7n), Nat.add(o, m2), hA3, hB)
  +hC1 : {Nat.is_le(Nat.add(o, m2),
                    Nat.add(Nat.add(o, m2), U32.to_nat(h))) == True{}
          : Bool} =
    FT.FT.nat_le_add_l(Nat.add(o, m2), U32.to_nat(h))
  +hC2 : {Nat.is_le(Nat.add(Nat.add(o, m2), U32.to_nat(h)),
                    Nat.add(Nat.add(Nat.add(o, m2), U32.to_nat(h)),
                      U32.to_nat(k))) == True{} : Bool} =
    FT.FT.nat_le_add_l(Nat.add(Nat.add(o, m2), U32.to_nat(h)),
      U32.to_nat(k))
  +hC : {Nat.is_le(Nat.add(o, m2),
                   Nat.add(Nat.add(Nat.add(o, m2), U32.to_nat(h)),
                     U32.to_nat(k))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(o, m2),
      Nat.add(Nat.add(o, m2), U32.to_nat(h)),
      Nat.add(Nat.add(Nat.add(o, m2), U32.to_nat(h)), U32.to_nat(k)), hC1, hC2)
  NatProof.Nat.is_lt_le_trans(Nat.add(Nat.add(Nat.add(o, m1), hh), 3n),
    Nat.add(o, m2),
    Nat.add(Nat.add(Nat.add(o, m2), U32.to_nat(h)), U32.to_nat(k)), hAB, hC)

# ---------------------------------------------------------------------------
# The invariant as one claim per bucket
# ---------------------------------------------------------------------------
#
# The table invariant is a statement about every bucket: both slots of every
# bucket keep their claim and their run. The two halves are one claim per
# bucket, because keeping a slot's claim needs that slot's run bounds: the run
# cells lie below the copy's destination only because the run ends below the
# cursor, and that is the witness half. A proof that quantifies over the
# buckets twice would consume the witness half twice, so the invariant is
# stated once per bucket, carrying both halves.
#
# `EI.inv_to_joint` shows that the split form `EI.Inv` (which the lookup reads
# one bucket at a time) gives the joint form, and `EI.inv_get` reads the joint
# form at a bucket.

# One slot: its claim and its run, both under the one hypothesis that the slot
# holds a witness. Keeping the slot needs the run's bounds, which only the run
# half carries, so the two halves are claimed together under that hypothesis
# rather than one after the other.
def EI.JSlot(+a: EV.EV.Tr, -s: U32, -woff: U32, -wsz: U32, -cur: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>) -> Type:
  @hw: {U32.is_eq(EP.EP.rd(a, U32.add(s, 3)), 0) == False{} : Bool} ->
    EI.SlotBody(a, s, woff, G, C) & EI.WitBody(a, s, woff, wsz, cur)

# Both slots of a bucket: their claims and their runs.
def EI.BucketOk(+a: EV.EV.Tr, -c: U32, -gg: U32, +b: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>, -cur: Nat) -> Type:
  EI.JSlot(a, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg), Geo.wit_size(c), cur,
    G, C)
  & EI.JSlot(a, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg),
      Geo.wit_size(c), cur, G, C)

# Every bucket of the table.
def EI.InvJ(+a: EV.EV.Tr, -c: U32, -gg: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>, -cur: Nat) -> Type:
  @b: U32 -> {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool} ->
    EI.BucketOk(a, c, gg, b, G, C, cur)

# One slot's claim and its run, paired under its witness hypothesis.
def EI.jslot_of(+a: EV.EV.Tr, +s: U32, +woff: U32, +wsz: U32, +cur: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    ok: EP.EP.SlotOk(a, s, woff, G, C),
    ws: EI.WitSlot(a, s, woff, wsz, cur)) ->
  EI.JSlot(a, s, woff, wsz, cur, G, C):
  +hw => (ok(hw), ws(hw))

# The two halves of a bucket, each taken apart once and put back as one slot.
def EI.bucket_ok_join(+a: EV.EV.Tr, +c: U32, +gg: U32, +b: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>, +cur: Nat,
    p: EP.EP.SlotOk(a, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg), G, C)
      & EP.EP.SlotOk(a, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg), G,
          C),
    q: EI.WitSlot(a, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg),
        Geo.wit_size(c), cur)
      & EI.WitSlot(a, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg),
          Geo.wit_size(c), cur)) -> EI.BucketOk(a, c, gg, b, G, C, cur):
  (x, y) = p
  (u, v) = q
  (EI.jslot_of(a, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg), Geo.wit_size(c),
     cur, G, C, x, u),
   EI.jslot_of(a, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg),
     Geo.wit_size(c), cur, G, C, y, v))

# The split invariant gives the joint one.
def EI.inv_to_joint(+a: EV.EV.Tr, +c: U32, +gg: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>, +cur: Nat,
    inv: EI.Inv(a, c, gg, G, C, cur)) -> EI.InvJ(a, c, gg, G, C, cur):
  (tt, wb) = inv
  +b => +hb =>
    EI.bucket_ok_join(a, c, gg, b, G, C, cur, tt(b)(hb), wb(b)(hb))

# The joint invariant read at one bucket.
def EI.inv_get(+a: EV.EV.Tr, +c: U32, +gg: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>, +cur: Nat, +b: U32,
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    inv: EI.InvJ(a, c, gg, G, C, cur)) ->
  EI.BucketOk(a, c, gg, b, G, C, cur):
  inv(b)(hb)

# ---------------------------------------------------------------------------
# One slot's claim and run, both at once
# ---------------------------------------------------------------------------
#
# A slot that kept its cells and its run keeps both halves of its credit: the
# claim, because the run cells did not move, and the run, because the run only
# has to stay below the cursor, which grew. A slot whose witness cell is zero
# claims nothing, and both halves are vacuous.

def EI.keep_pair(+m: EV.EV.Tr, +m2: EV.EV.Tr, +s0: U32, +woff: U32,
    +wsz: U32, +cur0: Nat, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +hp: {EV.EV.vget(m2, U32.add(s0, 2)) == EV.EV.vget(m, U32.add(s0, 2))
          : U32},
    +hw: {EV.EV.vget(m2, U32.add(s0, 3)) == EV.EV.vget(m, U32.add(s0, 3))
          : U32},
    cs: EI.CellsSame(m2, m,
      EP.EP.run_off(woff, EV.EV.vget(m, U32.add(s0, 3))), 0n,
      EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2)))),
    ok: EP.EP.SlotOk(m, s0, woff, G, C),
    ws: EI.WitSlot(m, s0, woff, wsz, cur0),
    +hcle: {Nat.is_le(cur0, cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(wsz)) == True{} : Bool}) ->
  EP.EP.SlotOk(m2, s0, woff, G, C) & EI.WitSlot(m2, s0, woff, wsz, cur1):
  (EI.slot_keep(m, m2, s0, woff, G, C, cs, ok, hp, hw),
   EI.witslot_keep(m, m2, s0, woff, wsz, cur0, cur1, ws, hp, hw, hcle, hcw))

def EI.zero_pair(+m: EV.EV.Tr, +s0: U32, +woff: U32, +wsz: U32, +cur: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +hz: {EV.EV.vget(m, U32.add(s0, 3)) == 0 : U32}) ->
  EP.EP.SlotOk(m, s0, woff, G, C) & EI.WitSlot(m, s0, woff, wsz, cur):
  (EI.slotok_zero(m, s0, woff, G, C, hz),
   EI.witslot_zero(m, s0, woff, wsz, cur, hz))

# ---------------------------------------------------------------------------
# Where the target slot lies among the slots of the table
# ---------------------------------------------------------------------------
#
# The insert decides, for every bucket, whether it is the target's bucket. A
# bucket below the target bucket has every cell below the target slot's first
# cell; a bucket above it has every cell above the target slot's last cell.
# Both follow from the eight-cell stride of the buckets: a lower bucket number
# is at least eight cells lower.

# The last cell of a lower bucket's slot is below the target slot.
def EI.ord_below(+c: U32, +gg: U32, +b: U32, +h: U32, +tb: U32, +hh: U32,
    +s: U32, +es: {s == U32.add(EP.EP.bucket(c, gg, tb), hh) : U32},
    +hlt: {Nat.is_lt(U32.to_nat(b), U32.to_nat(tb)) == True{} : Bool},
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, gg), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hh4: {Nat.is_le(U32.to_nat(h), 4n) == True{} : Bool},
    +hhh4: {Nat.is_le(U32.to_nat(hh), 4n) == True{} : Bool},
    +hh30: {U32.is_lt(h, 1073741824) == True{} : Bool},
    +hhh30: {U32.is_lt(hh, 1073741824) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), 3)),
     U32.to_nat(s)) == True{} : Bool}:
  +o : Nat = U32.to_nat(Geo.off_tt(c, gg))
  +m : Nat = EI.dbln(3n, U32.to_nat(b))
  +mt : Nat = EI.dbln(3n, U32.to_nat(tb))
  +hn : Nat = U32.to_nat(h)
  +hhn : Nat = U32.to_nat(hh)
  +hb2 : {U32.is_lt(b, tb) == True{} : Bool} = EI.lt_u32_of_nat(b, tb, hlt)
  +hm : {Nat.is_le(Nat.add(8n, m), mt) == True{} : Bool} =
    EI.dbln_gap(b, tb, hb2)
  +hidx : {Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), hn), 3n),
                     Nat.add(Nat.add(Nat.add(o, mt), hhn), 0n)) == True{}
           : Bool} =
    EI.idx_buckets(o, m, mt, h, hh, 3, 0, hh4, {==}, hm)
  +e1 : {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), 3))
         == Nat.add(Nat.add(Nat.add(o, m), hn), 3n) : Nat} =
    EI.cell_nat(c, gg, b, h, 3, hh4, {==}, hh30, {==}, hb, hzt, hbz, hoff,
      hsize, hoffs, hoffs_nat)
  +e2 : {U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), hh))
         == Nat.add(Nat.add(o, mt), hhn) : Nat} =
    EI.bucket_h_nat(c, gg, tb, hh, hhh30, htb, hzt, htbz, hoff, hsize, hoffs,
      hoffs_nat)
  +e3 : {U32.to_nat(s) == U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), hh))
         : Nat} =
    Equal.cong(U32, Nat, z => U32.to_nat(z), s,
      U32.add(EP.EP.bucket(c, gg, tb), hh), es)
  +e2b : {Nat.add(Nat.add(Nat.add(o, mt), hhn), 0n)
          == Nat.add(Nat.add(o, mt), hhn) : Nat} =
    NatProof.NatPrf.add_zero(Nat.add(Nat.add(o, mt), hhn))
  +e4 : {U32.to_nat(s) == Nat.add(Nat.add(Nat.add(o, mt), hhn), 0n) : Nat} =
    Equal.trans(Nat, U32.to_nat(s), Nat.add(Nat.add(o, mt), hhn),
      Nat.add(Nat.add(Nat.add(o, mt), hhn), 0n),
      Equal.trans(Nat, U32.to_nat(s),
        U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), hh)),
        Nat.add(Nat.add(o, mt), hhn), e3, e2),
      Equal.sym(Nat, Nat.add(Nat.add(Nat.add(o, mt), hhn), 0n),
        Nat.add(Nat.add(o, mt), hhn), e2b))
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), 3)),
      U32.to_nat(s)),
    Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), hn), 3n),
      Nat.add(Nat.add(Nat.add(o, mt), hhn), 0n)),
    True{},
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), 3)),
        U32.to_nat(s)),
      Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), hn), 3n), U32.to_nat(s)),
      Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), hn), 3n),
        Nat.add(Nat.add(Nat.add(o, mt), hhn), 0n)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(s)),
        U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), 3)),
        Nat.add(Nat.add(Nat.add(o, m), hn), 3n), e1),
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), hn), 3n), z),
        U32.to_nat(s), Nat.add(Nat.add(Nat.add(o, mt), hhn), 0n), e4)),
    hidx)

# The target slot's last cell is below every cell of a higher bucket's slot.
def EI.ord_above(+c: U32, +gg: U32, +b: U32, +h: U32, +tb: U32, +hh: U32,
    +s: U32, +es: {s == U32.add(EP.EP.bucket(c, gg, tb), hh) : U32}, +k: U32,
    +hgt: {Nat.is_lt(U32.to_nat(tb), U32.to_nat(b)) == True{} : Bool},
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, gg), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hh4: {Nat.is_le(U32.to_nat(h), 4n) == True{} : Bool},
    +hhh4: {Nat.is_le(U32.to_nat(hh), 4n) == True{} : Bool},
    +hh30: {U32.is_lt(h, 1073741824) == True{} : Bool},
    +hhh30: {U32.is_lt(hh, 1073741824) == True{} : Bool},
    +hk: {Nat.is_le(U32.to_nat(k), 3n) == True{} : Bool},
    +hk30: {U32.is_lt(k, 1073741824) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
     U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k))) == True{}
   : Bool}:
  +o : Nat = U32.to_nat(Geo.off_tt(c, gg))
  +m : Nat = EI.dbln(3n, U32.to_nat(b))
  +mt : Nat = EI.dbln(3n, U32.to_nat(tb))
  +hn : Nat = U32.to_nat(h)
  +hhn : Nat = U32.to_nat(hh)
  +htb2 : {U32.is_lt(tb, b) == True{} : Bool} = EI.lt_u32_of_nat(tb, b, hgt)
  +hm : {Nat.is_le(Nat.add(8n, mt), m) == True{} : Bool} =
    EI.dbln_gap(tb, b, htb2)
  +hidx : {Nat.is_lt(Nat.add(Nat.add(Nat.add(o, mt), hhn), 3n),
                     Nat.add(Nat.add(Nat.add(o, m), hn), U32.to_nat(k)))
           == True{} : Bool} =
    EI.slot3_lt_hi(o, mt, m, hhn, h, k, hhh4, hm)
  +e2 : {U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), hh))
         == Nat.add(Nat.add(o, mt), hhn) : Nat} =
    EI.bucket_h_nat(c, gg, tb, hh, hhh30, htb, hzt, htbz, hoff, hsize, hoffs,
      hoffs_nat)
  +e3 : {U32.to_nat(s) == U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), hh))
         : Nat} =
    Equal.cong(U32, Nat, z => U32.to_nat(z), s,
      U32.add(EP.EP.bucket(c, gg, tb), hh), es)
  +e4 : {U32.to_nat(s) == Nat.add(Nat.add(o, mt), hhn) : Nat} =
    Equal.trans(Nat, U32.to_nat(s),
      U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), hh)),
      Nat.add(Nat.add(o, mt), hhn), e3, e2)
  +e5 : {Nat.add(U32.to_nat(s), 3n)
          == Nat.add(Nat.add(Nat.add(o, mt), hhn), 3n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, 3n), U32.to_nat(s),
      Nat.add(Nat.add(o, mt), hhn), e4)
  +e6 : {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k))
         == Nat.add(Nat.add(Nat.add(o, m), hn), U32.to_nat(k)) : Nat} =
    EI.cell_nat(c, gg, b, h, k, hh4, hk, hh30, hk30, hb, hzt, hbz, hoff,
      hsize, hoffs, hoffs_nat)
  Equal.trans(Bool,
    Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
      U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k))),
    Nat.is_lt(Nat.add(Nat.add(Nat.add(o, mt), hhn), 3n),
      Nat.add(Nat.add(Nat.add(o, m), hn), U32.to_nat(k))),
    True{},
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
        U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k))),
      Nat.is_lt(Nat.add(Nat.add(Nat.add(o, mt), hhn), 3n),
        U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k))),
      Nat.is_lt(Nat.add(Nat.add(Nat.add(o, mt), hhn), 3n),
        Nat.add(Nat.add(Nat.add(o, m), hn), U32.to_nat(k))),
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z,
          U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k))),
        Nat.add(U32.to_nat(s), 3n),
        Nat.add(Nat.add(Nat.add(o, mt), hhn), 3n), e5),
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(Nat.add(Nat.add(Nat.add(o, mt), hhn), 3n), z),
        U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), h), k)),
        Nat.add(Nat.add(Nat.add(o, m), hn), U32.to_nat(k)), e6)),
    hidx)

# `x + 0` is `x` for a 32-bit word.
def EI.u32_add_zero(+x: U32) -> {U32.add(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.trans(U32, U32.add(U32{w}, 0), U32.add(0, U32{w}), U32{w},
        Equal.sym(U32, U32.add(0, U32{w}), U32.add(U32{w}, 0),
          U32.add_comm(0, U32{w})),
        Equal.cong(Word(32n), U32, z => U32{z},
          Word.add(32n, Word.zero(32n), w), w, FA.FA.add_zero_l(32n, w)))

# The first slot of the target's own bucket is below the target's second slot.
def EI.ord_sib_hi(+c: U32, +gg: U32, +b: U32, +tb: U32, +s: U32,
    +es: {s == U32.add(EP.EP.bucket(c, gg, tb), 4) : U32},
    +hbt: {EI.dbln(3n, U32.to_nat(b)) == EI.dbln(3n, U32.to_nat(tb)) : Nat},
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, gg), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                     U32.to_nat(Geo.tt_size(c))) : Nat}) ->
  {Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), 3)),
     U32.to_nat(s)) == True{} : Bool}:
  +o : Nat = U32.to_nat(Geo.off_tt(c, gg))
  +m : Nat = EI.dbln(3n, U32.to_nat(b))
  +mt : Nat = EI.dbln(3n, U32.to_nat(tb))
  +hidx : {Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), 0n), 3n),
                     Nat.add(Nat.add(Nat.add(o, m), 4n), 0n)) == True{}
           : Bool} =
    EI.idx_halves(o, m, 0, 4, 3, 0, {==}, {==}, {==})
  +hzero : {U32.add(EP.EP.bucket(c, gg, b), 0) == EP.EP.bucket(c, gg, b)
            : U32} =
    EI.u32_add_zero(EP.EP.bucket(c, gg, b))
  +ez : {U32.add(EP.EP.bucket(c, gg, b), 3)
         == U32.add(U32.add(EP.EP.bucket(c, gg, b), 0), 3) : U32} =
    Equal.sym(U32, U32.add(U32.add(EP.EP.bucket(c, gg, b), 0), 3),
      U32.add(EP.EP.bucket(c, gg, b), 3),
      Equal.cong(U32, U32, z => U32.add(z, 3),
        U32.add(EP.EP.bucket(c, gg, b), 0), EP.EP.bucket(c, gg, b), hzero))
  +ez2 : {U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), 3))
          == U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), 0), 3))
          : Nat} =
    Equal.cong(U32, Nat, z => U32.to_nat(z),
      U32.add(EP.EP.bucket(c, gg, b), 3),
      U32.add(U32.add(EP.EP.bucket(c, gg, b), 0), 3), ez)
  +e1 : {U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), 3))
         == Nat.add(Nat.add(Nat.add(o, m), 0n), 3n) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), 3)),
      U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), 0), 3)),
      Nat.add(Nat.add(Nat.add(o, m), 0n), 3n), ez2,
      EI.cell_nat(c, gg, b, 0, 3, {==}, {==}, {==}, {==}, hb, hzt, hbz, hoff,
        hsize, hoffs, hoffs_nat))
  +e2 : {U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), 4))
         == Nat.add(Nat.add(o, mt), 4n) : Nat} =
    EI.bucket_h_nat(c, gg, tb, 4, {==}, htb, hzt, htbz, hoff, hsize, hoffs,
      hoffs_nat)
  +e2m : {Nat.add(Nat.add(o, mt), 4n) == Nat.add(Nat.add(o, m), 4n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(o, z), 4n), mt, m,
      Equal.sym(Nat, m, mt, hbt))
  +e3 : {U32.to_nat(s) == U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), 4))
         : Nat} =
    Equal.cong(U32, Nat, z => U32.to_nat(z), s,
      U32.add(EP.EP.bucket(c, gg, tb), 4), es)
  +e2b : {Nat.add(Nat.add(Nat.add(o, m), 4n), 0n)
          == Nat.add(Nat.add(o, m), 4n) : Nat} =
    NatProof.NatPrf.add_zero(Nat.add(Nat.add(o, m), 4n))
  +e4 : {U32.to_nat(s) == Nat.add(Nat.add(Nat.add(o, m), 4n), 0n) : Nat} =
    Equal.trans(Nat, U32.to_nat(s), Nat.add(Nat.add(o, m), 4n),
      Nat.add(Nat.add(Nat.add(o, m), 4n), 0n),
      Equal.trans(Nat, U32.to_nat(s),
        U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), 4)),
        Nat.add(Nat.add(o, m), 4n), e3,
        Equal.trans(Nat, U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), 4)),
          Nat.add(Nat.add(o, mt), 4n), Nat.add(Nat.add(o, m), 4n), e2, e2m)),
      Equal.sym(Nat, Nat.add(Nat.add(Nat.add(o, m), 4n), 0n),
        Nat.add(Nat.add(o, m), 4n), e2b))
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), 3)), U32.to_nat(s)),
    Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), 0n), 3n),
      Nat.add(Nat.add(Nat.add(o, m), 4n), 0n)),
    True{},
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), 3)),
        U32.to_nat(s)),
      Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), 0n), 3n), U32.to_nat(s)),
      Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), 0n), 3n),
        Nat.add(Nat.add(Nat.add(o, m), 4n), 0n)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(s)),
        U32.to_nat(U32.add(EP.EP.bucket(c, gg, b), 3)),
        Nat.add(Nat.add(Nat.add(o, m), 0n), 3n), e1),
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), 0n), 3n), z),
        U32.to_nat(s), Nat.add(Nat.add(Nat.add(o, m), 4n), 0n), e4)),
    hidx)

# The second slot of the target's own bucket is above the target's first slot.
def EI.ord_sib_lo(+c: U32, +gg: U32, +b: U32, +tb: U32, +s: U32, +k: U32,
    +es: {s == U32.add(EP.EP.bucket(c, gg, tb), 0) : U32},
    +hbt: {EI.dbln(3n, U32.to_nat(b)) == EI.dbln(3n, U32.to_nat(tb)) : Nat},
    +hb: {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, gg), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, gg), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, gg)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hk: {Nat.is_le(U32.to_nat(k), 3n) == True{} : Bool},
    +hk30: {U32.is_lt(k, 1073741824) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
     U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), 4), k))) == True{}
   : Bool}:
  +o : Nat = U32.to_nat(Geo.off_tt(c, gg))
  +m : Nat = EI.dbln(3n, U32.to_nat(b))
  +mt : Nat = EI.dbln(3n, U32.to_nat(tb))
  +hidx : {Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), 0n), 3n),
                     Nat.add(Nat.add(Nat.add(o, m), 4n), U32.to_nat(k)))
           == True{} : Bool} =
    EI.idx_halves(o, m, 0, 4, 3, k, {==}, {==}, {==})
  +e2 : {U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), 0))
         == Nat.add(Nat.add(o, mt), 0n) : Nat} =
    EI.bucket_h_nat(c, gg, tb, 0, {==}, htb, hzt, htbz, hoff, hsize, hoffs,
      hoffs_nat)
  +e2m : {Nat.add(Nat.add(o, mt), 0n) == Nat.add(Nat.add(o, m), 0n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(o, z), 0n), mt, m,
      Equal.sym(Nat, m, mt, hbt))
  +e3 : {U32.to_nat(s) == U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), 0))
         : Nat} =
    Equal.cong(U32, Nat, z => U32.to_nat(z), s,
      U32.add(EP.EP.bucket(c, gg, tb), 0), es)
  +e4 : {U32.to_nat(s) == Nat.add(Nat.add(o, m), 0n) : Nat} =
    Equal.trans(Nat, U32.to_nat(s),
      U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), 0)),
      Nat.add(Nat.add(o, m), 0n), e3,
      Equal.trans(Nat, U32.to_nat(U32.add(EP.EP.bucket(c, gg, tb), 0)),
        Nat.add(Nat.add(o, mt), 0n), Nat.add(Nat.add(o, m), 0n), e2, e2m))
  +e5 : {Nat.add(U32.to_nat(s), 3n)
          == Nat.add(Nat.add(Nat.add(o, m), 0n), 3n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, 3n), U32.to_nat(s),
      Nat.add(Nat.add(o, m), 0n), e4)
  +e6 : {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), 4), k))
         == Nat.add(Nat.add(Nat.add(o, m), 4n), U32.to_nat(k)) : Nat} =
    EI.cell_nat(c, gg, b, 4, k, {==}, hk, {==}, hk30, hb, hzt, hbz, hoff,
      hsize, hoffs, hoffs_nat)
  Equal.trans(Bool,
    Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
      U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), 4), k))),
    Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), 0n), 3n),
      Nat.add(Nat.add(Nat.add(o, m), 4n), U32.to_nat(k))),
    True{},
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
        U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), 4), k))),
      Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), 0n), 3n),
        U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), 4), k))),
      Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), 0n), 3n),
        Nat.add(Nat.add(Nat.add(o, m), 4n), U32.to_nat(k))),
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z,
          U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), 4), k))),
        Nat.add(U32.to_nat(s), 3n),
        Nat.add(Nat.add(Nat.add(o, m), 0n), 3n), e5),
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(Nat.add(Nat.add(Nat.add(o, m), 0n), 3n), z),
        U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, gg, b), 4), k)),
        Nat.add(Nat.add(Nat.add(o, m), 4n), U32.to_nat(k)), e6)),
    hidx)

# ---------------------------------------------------------------------------
# One slot's two halves, kept or vacuous
# ---------------------------------------------------------------------------
#
# The invariant carries a slot's claim and its run in one value, so a slot step
# takes that value apart once and puts the new halves back together. The step
# for a slot that did not move and the step for a slot whose witness is zero
# are both written at that level.

# The two halves of the written slot, from the pair the four cells and the
# copy's run give.
def EI.new_jslot(+a: EV.EV.Tr, +s: U32, +woff: U32, +wsz: U32, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    p: EP.EP.SlotOk(a, s, woff, G, C) & EI.WitSlot(a, s, woff, wsz, cur1)) ->
  EI.JSlot(a, s, woff, wsz, cur1, G, C):
  (ok, ws) = p
  +hw => (ok(hw), ws(hw))

# A slot whose claim and run did not move keeps both halves.
def EI.keep_jslot_go(+m: EV.EV.Tr, +m2: EV.EV.Tr, +s0: U32, +woff: U32,
    +wsz: U32, +cur0: Nat, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    res: EI.SlotBody(m, s0, woff, G, C) & EI.WitBody(m, s0, woff, wsz, cur0),
    +hp: {EV.EV.vget(m2, U32.add(s0, 2)) == EV.EV.vget(m, U32.add(s0, 2))
          : U32},
    +hw: {EV.EV.vget(m2, U32.add(s0, 3)) == EV.EV.vget(m, U32.add(s0, 3))
          : U32},
    cs: EI.CellsSame(m2, m,
      EP.EP.run_off(woff, EV.EV.vget(m, U32.add(s0, 3))), 0n,
      EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2)))),
    +hcle: {Nat.is_le(cur0, cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(wsz)) == True{} : Bool}) ->
  EI.SlotBody(m2, s0, woff, G, C) & EI.WitBody(m2, s0, woff, wsz, cur1):
  (body, wb) = res
  (EI.slot_keep_go(m, m2, s0, woff, G, C, body, hp, hw, cs),
   EI.witslot_keep_go(m, m2, s0, woff, wsz, cur0, cur1, hp, hw, hcle, hcw, wb))

def EI.keep_jslot(+m: EV.EV.Tr, +m2: EV.EV.Tr, +s0: U32, +woff: U32,
    +wsz: U32, +cur0: Nat, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    j: EI.JSlot(m, s0, woff, wsz, cur0, G, C),
    +hp: {EV.EV.vget(m2, U32.add(s0, 2)) == EV.EV.vget(m, U32.add(s0, 2))
          : U32},
    +hw: {EV.EV.vget(m2, U32.add(s0, 3)) == EV.EV.vget(m, U32.add(s0, 3))
          : U32},
    cs: EI.CellsSame(m2, m,
      EP.EP.run_off(woff, EV.EV.vget(m, U32.add(s0, 3))), 0n,
      EP.EP.pk_n(EV.EV.vget(m, U32.add(s0, 2)))),
    +hcle: {Nat.is_le(cur0, cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(wsz)) == True{} : Bool}) ->
  EI.JSlot(m2, s0, woff, wsz, cur1, G, C):
  +hwn =>
    +hm : {U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0) == False{} : Bool} =
      Equal.trans(Bool,
        U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0),
        U32.is_eq(EV.EV.vget(m2, U32.add(s0, 3)), 0), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
          EV.EV.vget(m, U32.add(s0, 3)), EV.EV.vget(m2, U32.add(s0, 3)),
          Equal.sym(U32, EV.EV.vget(m2, U32.add(s0, 3)),
            EV.EV.vget(m, U32.add(s0, 3)), hw)),
        hwn)
    EI.keep_jslot_go(m, m2, s0, woff, wsz, cur0, cur1, G, C, j(hm), hp, hw,
      cs, hcle, hcw)

# A slot whose witness cell is zero claims nothing and needs no run.
def EI.zero_jslot(+m: EV.EV.Tr, +s0: U32, +woff: U32, +wsz: U32, +cur: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +hz: {EV.EV.vget(m, U32.add(s0, 3)) == 0 : U32}) ->
  EI.JSlot(m, s0, woff, wsz, cur, G, C):
  +hwn =>
    Empty.absurd(
      EI.SlotBody(m, s0, woff, G, C) & EI.WitBody(m, s0, woff, wsz, cur),
      EI.contra(U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0),
        EI.wit_eq_true(EV.EV.vget(m, U32.add(s0, 3)), hz), hwn))

# The two halves of a kept slot, rebuilt from the one joint claim. Keeping the
# claim needs the run's bound, which only the run half carries, so the bound is
# read once and handed to both halves. The bounds are re-bound through the
# slot's own cell values first: the plain forms carry the layout's sums, which
# are expensive to unfold.

def EI.nw_keep_jslot_go(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +s0: U32, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    res: EI.SlotBody(m0, s0, Geo.off_wit(c, g), G, C)
      & EI.WitBody(m0, s0, Geo.off_wit(c, g), Geo.wit_size(c), U32.to_nat(v)),
    +hp: {EV.EV.vget(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2,
                    k3, k4), U32.add(s0, 2))
         == EV.EV.vget(m0, U32.add(s0, 2)) : U32},
    +hw: {EV.EV.vget(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2,
                    k3, k4), U32.add(s0, 3))
         == EV.EV.vget(m0, U32.add(s0, 3)) : U32},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  EI.SlotBody(
     EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), s0,
     Geo.off_wit(c, g), G, C)
  & EI.WitBody(
     EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), s0,
     Geo.off_wit(c, g), Geo.wit_size(c), cur1):
  (body, wb) = res
  (runb, rest) = wb
  (curb, lowb) = rest
  +o0 : U32 = Geo.off_wit(c, g)
  +w0 : U32 = Geo.wit_size(c)
  +r1 : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(EP.EP.run_off(o0,
                EV.EV.vget(m0, U32.add(s0, 3)))),
              EP.EP.pk_n(EV.EV.vget(m0, U32.add(s0, 2)))), 1n),
            Nat.add(U32.to_nat(o0), U32.to_nat(v))) == True{} : Bool} = runb
  +c1 : {Nat.is_le(U32.to_nat(v), U32.to_nat(w0)) == True{} : Bool} = curb
  +l1 : {Nat.is_le(U32.to_nat(o0),
            U32.to_nat(EP.EP.run_off(o0, EV.EV.vget(m0, U32.add(s0, 3)))))
          == True{} : Bool} = lowb
  cs : EI.CellsSame(
      EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), m0,
      EP.EP.run_off(o0, EV.EV.vget(m0, U32.add(s0, 3))), 0n,
      EP.EP.pk_n(EV.EV.vget(m0, U32.add(s0, 2)))) =
    EI.kept_fold(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
      EP.EP.run_off(o0, EV.EV.vget(m0, U32.add(s0, 3))),
      EP.EP.pk_n(EV.EV.vget(m0, U32.add(s0, 2))), hdm0, hlay, hlt, hfit,
      htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0, z1,
      z2, z3, hs_end, l1, r1, c1,
      EP.EP.pk_n(EV.EV.vget(m0, U32.add(s0, 2))), 0n, {==})
  (EI.slot_keep_go(m0,
     EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), s0,
     o0, G, C, body, hp, hw, cs),
   EI.witslot_keep_go(m0,
     EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), s0,
     o0, w0, U32.to_nat(v), cur1, hp, hw, hcle, hcw, (r1, (c1, l1))))

# A nonzero witness cell read through an equal cell of another view.
def EI.wit_nz_back(+m: EV.EV.Tr, +m2: EV.EV.Tr, +s0: U32,
    +hw: {EV.EV.vget(m2, U32.add(s0, 3)) == EV.EV.vget(m, U32.add(s0, 3))
          : U32},
    +hwn: {U32.is_eq(EV.EV.vget(m2, U32.add(s0, 3)), 0) == False{} : Bool}) ->
  {U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0) == False{} : Bool}:
  Equal.trans(Bool,
    U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0),
    U32.is_eq(EV.EV.vget(m2, U32.add(s0, 3)), 0), False{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
      EV.EV.vget(m, U32.add(s0, 3)), EV.EV.vget(m2, U32.add(s0, 3)),
      Equal.sym(U32, EV.EV.vget(m2, U32.add(s0, 3)),
        EV.EV.vget(m, U32.add(s0, 3)), hw)),
    hwn)

# A joint claim on a view from the claim's two halves, built under the old
# view's nonzero witness. The views stay abstract here, so the joint claim and
# the witness test are unfolded on variables only.
def EI.jslot_back(+m: EV.EV.Tr, +m2: EV.EV.Tr, +s0: U32, +woff: U32,
    +wsz: U32, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +hw: {EV.EV.vget(m2, U32.add(s0, 3)) == EV.EV.vget(m, U32.add(s0, 3))
          : U32},
    f: @hm: {U32.is_eq(EV.EV.vget(m, U32.add(s0, 3)), 0) == False{} : Bool} ->
      EI.SlotBody(m2, s0, woff, G, C) & EI.WitBody(m2, s0, woff, wsz, cur1)) ->
  EI.JSlot(m2, s0, woff, wsz, cur1, G, C):
  +hwn =>
    f(EI.wit_nz_back(m, m2, s0, hw, hwn))

# The kept slot as one joint value.
def EI.nw_keep_jslot(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +s0: U32, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    j: EI.JSlot(m0, s0, Geo.off_wit(c, g), Geo.wit_size(c), U32.to_nat(v),
      G, C),
    +hp: {EV.EV.vget(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2,
                    k3, k4), U32.add(s0, 2))
         == EV.EV.vget(m0, U32.add(s0, 2)) : U32},
    +hw: {EV.EV.vget(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2,
                    k3, k4), U32.add(s0, 3))
         == EV.EV.vget(m0, U32.add(s0, 3)) : U32},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  EI.JSlot(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
    s0, Geo.off_wit(c, g), Geo.wit_size(c), cur1, G, C):
  EI.jslot_back(m0,
    EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), s0,
    Geo.off_wit(c, g), Geo.wit_size(c), cur1, G, C, hw,
    hm =>
      EI.nw_keep_jslot_go(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
        s0, cur1, G, C, j(hm), hp, hw, hdm0, hlay, hlt, hfit, htot30, hsrc30,
        hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3, hs_end,
        hcle, hcw))

# ---------------------------------------------------------------------------
# Slot disjointness from the cell order
# ---------------------------------------------------------------------------
#
# A slot that is not the target slot lies entirely below or entirely above the
# target's four cells, so one of the two disjuncts of the disjointness fact
# holds and the disjunction is true.

def EI.or_true_r(+a: Bool) -> {Bool.or(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def EI.or_true_l(+b: Bool) -> {Bool.or(True{}, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# A slot below the target slot is disjoint from it.
def EI.side_below(+s: U32, +s0: U32,
    +h: {Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s)) == True{} : Bool}) ->
  {Bool.or(
     Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
     Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{} : Bool}:
  Equal.trans(Bool,
    Bool.or(Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))),
    Bool.or(Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
      True{}),
    True{},
    Equal.cong(Bool, Bool,
      z => Bool.or(Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
        U32.to_nat(U32.add(s0, 2))), z),
      Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s)), True{}, h),
    EI.or_true_r(Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
      U32.to_nat(U32.add(s0, 2)))))

# A slot above the target slot is disjoint from it.
def EI.side_above(+s: U32, +s0: U32,
    +h: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                   U32.to_nat(U32.add(s0, 2))) == True{} : Bool}) ->
  {Bool.or(
     Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
     Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{} : Bool}:
  Equal.trans(Bool,
    Bool.or(Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))),
    Bool.or(True{},
      Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))),
    True{},
    Equal.cong(Bool, Bool,
      z => Bool.or(z, Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))),
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
      True{}, h),
    EI.or_true_l(Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))))

# The first component of a computed pair, read once through a continuation.
def EI.pair_fst(-A: Type, -B: Type, p: A & B, k: A -> B -> A) -> A:
  match p:
    case (a, b):
      k(a, b)

def EI.pair_snd(-A: Type, -B: Type, p: A & B, k: A -> B -> B) -> B:
  match p:
    case (a, b):
      k(a, b)

# ---------------------------------------------------------------------------
# The halves of one joint claim
# ---------------------------------------------------------------------------
#
# A joint claim is a function of the slot's witness test, so its two halves are
# read by applying it once. Each projection applies the claim inside its own
# hypothesis and keeps one component of the pair it answers with.

def EI.jslot_ok_of(+a: EV.EV.Tr, +s: U32, +woff: U32, +wsz: U32, +cur: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    j: EI.JSlot(a, s, woff, wsz, cur, G, C)) ->
  EP.EP.SlotOk(a, s, woff, G, C):
  +hw =>
    EI.pair_fst(EI.SlotBody(a, s, woff, G, C),
      EI.WitBody(a, s, woff, wsz, cur), j(hw), x => y => x)

def EI.jslot_ws_of(+a: EV.EV.Tr, +s: U32, +woff: U32, +wsz: U32, +cur: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    j: EI.JSlot(a, s, woff, wsz, cur, G, C)) ->
  EI.WitSlot(a, s, woff, wsz, cur):
  +hw =>
    EI.pair_snd(EI.SlotBody(a, s, woff, G, C),
      EI.WitBody(a, s, woff, wsz, cur), j(hw), x => y => y)

# ---------------------------------------------------------------------------
# One slot carried into the new view
# ---------------------------------------------------------------------------
#
# A slot the copy did not move keeps both halves of its credit: its two read
# cells are outside the written slot (it lies below or above the target slot)
# and the cells of its run are unchanged, which the run half carries. The slot
# is read at its own index, so the two read cells sit at `s0 + 2` and `s0 + 3`.

def EI.nw_keep_slot(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +s0: U32, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    j: EI.JSlot(m0, s0, Geo.off_wit(c, g), Geo.wit_size(c), U32.to_nat(v),
      G, C),
    +hside: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
        Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{} : Bool},
    +hx3: {Nat.is_lt(U32.to_nat(U32.add(s0, 3)),
                     Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                       U32.to_nat(Geo.tt_size(c)))) == True{} : Bool},
    +hs030: {U32.is_lt(s0, 1073741824) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  EI.JSlot(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
    s0, Geo.off_wit(c, g), Geo.wit_size(c), cur1, G, C):
  +hyt2 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 2)), U32.to_nat(s))) == True{} : Bool} =
    EI.side2(s, s0, hs030, hside)
  +hyt3 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 3))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{} : Bool} =
    EI.side3(s, s0, hs030, hside)
  +hx2 : {Nat.is_lt(U32.to_nat(U32.add(s0, 2)),
                    Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                      U32.to_nat(Geo.tt_size(c)))) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(U32.to_nat(U32.add(s0, 2)),
      U32.to_nat(U32.add(s0, 3)),
      Nat.add(U32.to_nat(Geo.off_tt(c, g)), U32.to_nat(Geo.tt_size(c))),
      EI.add2_3(s0, hs030), hx3)
  +hp : {EV.EV.vget(
           EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
           U32.add(s0, 2))
         == EV.EV.vget(m0, U32.add(s0, 2)) : U32} =
    EI.nw_cell_off(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
      U32.add(s0, 2), hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30,
      hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3, hx2, hyt2)
  +hw : {EV.EV.vget(
           EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
           U32.add(s0, 3))
         == EV.EV.vget(m0, U32.add(s0, 3)) : U32} =
    EI.nw_cell_off(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
      U32.add(s0, 3), hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30,
      hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3, hx3, hyt3)
  EI.nw_keep_jslot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, s0,
    cur1, G, C, j, hp, hw, hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30,
    hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3, hs_end, hcle, hcw)

# A slot of the table after a wrapping copy: the clear zeroed its witness cell
# and the four writes of the target slot are elsewhere, so it claims nothing.
def EI.wr_zero_slot(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +s0: U32, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WCP.WC.dst(c, g, 0))) == True{} : Bool},
    +hy1: {Nat.is_le(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(U32.add(s0, 3))) == True{} : Bool},
    +hy2: {Nat.is_lt(U32.to_nat(U32.add(s0, 3)),
                     Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                       U32.to_nat(Geo.tt_size(c)))) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +hs030: {U32.is_lt(s0, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +zy: {Arr.Arr.u32_zero_from(d, U32.add(s0, 3)) == True{} : Bool},
    +hside: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
        Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{} : Bool}) ->
  EI.JSlot(
    EI.vset4(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
        hint, 0), s, k1, k2, k3, k4),
    s0, Geo.off_wit(c, g), Geo.wit_size(c), cur1, G, C):
  +hyt : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 3))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{} : Bool} =
    EI.side3(s, s0, hs030, hside)
  +hz : {EV.EV.vget(
           EI.vset4(WCP.WC.nwv(
               WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c,
               g, n, hint, 0), s, k1, k2, k3, k4),
           U32.add(s0, 3))
         == 0 : U32} =
    EI.wr_cell_zero(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
      U32.add(s0, 3), hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit,
      eN, WCP.WC.pd_wrap(d, c, g, N, hlay, hfit, hNwit), psN, hsd, hy1, hy2,
      hs30, z0, z1, z2, z3, zy, hyt)
  EI.zero_jslot(
    EI.vset4(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
        hint, 0), s, k1, k2, k3, k4),
    s0, Geo.off_wit(c, g), Geo.wit_size(c), cur1, G, C, hz)

# ---------------------------------------------------------------------------
# One bucket carried into the new view
# ---------------------------------------------------------------------------
#
# A bucket is its two slots, read at `bucket + 0` and `bucket + 4`. When both
# slots are kept each one keeps its joint claim by the step above; the two read
# cells of a slot outside the target slot are named by the side and table bounds
# the caller hands in, so this step carries no geometry of its own.

def EI.nw_bucket_keep(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +b2: U32, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    bk: EI.BucketOk(m0, c, g, b2, G, C, U32.to_nat(v)),
    +hside0: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
          U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 2))),
        Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)),
          U32.to_nat(s))) == True{} : Bool},
    +hx30: {Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)),
                      Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                        U32.to_nat(Geo.tt_size(c)))) == True{} : Bool},
    +hs030: {U32.is_lt(EP.EP.bucket(c, g, b2), 1073741824) == True{} : Bool},
    +hside4: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
          U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 4), 2))),
        Nat.is_lt(U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 4), 3)),
          U32.to_nat(s))) == True{} : Bool},
    +hx34: {Nat.is_lt(
              U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 4), 3)),
              Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                U32.to_nat(Geo.tt_size(c)))) == True{} : Bool},
    +hs430: {U32.is_lt(U32.add(EP.EP.bucket(c, g, b2), 4), 1073741824)
             == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  EI.BucketOk(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3,
    k4), c, g, b2, G, C, cur1):
  (j0, j4) = bk
  (EI.nw_keep_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
     EP.EP.bucket(c, g, b2), cur1, G, C, j0, hside0, hx30, hs030, hdm0, hlay,
     hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30,
     z0, z1, z2, z3, hs_end, hcle, hcw),
   EI.nw_keep_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
     U32.add(EP.EP.bucket(c, g, b2), 4), cur1, G, C, j4, hside4, hx34, hs430,
     hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN,
     psN, hs30, z0, z1, z2, z3, hs_end, hcle, hcw))

# A bucket of the table after a wrapping copy: the clear zeroed both witness
# cells, so neither slot claims anything and the four writes of the target slot
# are elsewhere.
def EI.wr_bucket_keep(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +b2: U32, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +hside0: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
          U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 2))),
        Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)),
          U32.to_nat(s))) == True{} : Bool},
    +hy10: {Nat.is_le(U32.to_nat(Geo.off_tt(c, g)),
                      U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3))) == True{}
            : Bool},
    +hy20: {Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)),
                      Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                        U32.to_nat(Geo.tt_size(c)))) == True{} : Bool},
    +hs030: {U32.is_lt(EP.EP.bucket(c, g, b2), 1073741824) == True{} : Bool},
    +zy0: {Arr.Arr.u32_zero_from(d, U32.add(EP.EP.bucket(c, g, b2), 3))
           == True{} : Bool},
    +hside4: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
          U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 4), 2))),
        Nat.is_lt(U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 4), 3)),
          U32.to_nat(s))) == True{} : Bool},
    +hy14: {Nat.is_le(U32.to_nat(Geo.off_tt(c, g)),
                      U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 4),
                        3))) == True{} : Bool},
    +hy24: {Nat.is_lt(
              U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 4), 3)),
              Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                U32.to_nat(Geo.tt_size(c)))) == True{} : Bool},
    +hs430: {U32.is_lt(U32.add(EP.EP.bucket(c, g, b2), 4), 1073741824)
             == True{} : Bool},
    +zy4: {Arr.Arr.u32_zero_from(d,
             U32.add(U32.add(EP.EP.bucket(c, g, b2), 4), 3)) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WCP.WC.dst(c, g, 0))) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool}) ->
  EI.BucketOk(
    EI.vset4(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
        hint, 0), s, k1, k2, k3, k4),
    c, g, b2, G, C, cur1):
  (EI.wr_zero_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
     EP.EP.bucket(c, g, b2), cur1, G, C, hdm0, hlay, hlt, hfit, htot30, hsrc30,
     hn30, hwt, hNwit, eN, psN, hsd, hy10, hy20, hs30, hs030, z0, z1, z2, z3,
     zy0, hside0),
   EI.wr_zero_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
     U32.add(EP.EP.bucket(c, g, b2), 4), cur1, G, C, hdm0, hlay, hlt, hfit,
     htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd, hy14, hy24, hs30, hs430,
     z0, z1, z2, z3, zy4, hside4))

# ---------------------------------------------------------------------------
# Index arithmetic for the bucket dispatch
# ---------------------------------------------------------------------------
#
# A bucket's low slot is named `offset + 8 * b + 0` by the cell lemmas and
# `off_tt + 8 * b` by the invariant, so the two differ by a zero term. The
# helpers below move a bound from one spelling to the other; the high slot's
# spelling already agrees.

def EI.add0_l(+x: U32, +k: U32) ->
  {U32.add(U32.add(x, 0), k) == U32.add(x, k) : U32}:
  Equal.cong(U32, U32, z => U32.add(z, k), U32.add(x, 0), x,
    EI.u32_add_zero(x))

# A 32-bit bound moves along an equality of its argument.
def EI.ult_cong(+w: U32, +x: U32, +e: {w == x : U32},
    +h: {U32.is_lt(w, 1073741824) == True{} : Bool}) ->
  {U32.is_lt(x, 1073741824) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(x, 1073741824), U32.is_lt(w, 1073741824), True{},
    Equal.cong(U32, Bool, z => U32.is_lt(z, 1073741824), x, w,
      Equal.sym(U32, w, x, e)), h)

# A comparison of Nat indexes moves along an equality of its left argument.
def EI.lt_cong_l(+w: Nat, +x: Nat, +y: Nat, +e: {w == x : Nat},
    +h: {Nat.is_lt(w, y) == True{} : Bool}) ->
  {Nat.is_lt(x, y) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, y), Nat.is_lt(w, y), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, y), x, w,
      Equal.sym(Nat, w, x, e)), h)

# A comparison of Nat indexes moves along an equality of its right argument.
def EI.lt_cong_r(+x: Nat, +w: Nat, +y: Nat, +e: {w == y : Nat},
    +h: {Nat.is_lt(x, w) == True{} : Bool}) ->
  {Nat.is_lt(x, y) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, y), Nat.is_lt(x, w), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), y, w,
      Equal.sym(Nat, w, y, e)), h)

# The same for `<=`.
def EI.le_cong_l(+w: Nat, +x: Nat, +y: Nat, +e: {w == x : Nat},
    +h: {Nat.is_le(w, y) == True{} : Bool}) ->
  {Nat.is_le(x, y) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(x, y), Nat.is_le(w, y), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, y), x, w,
      Equal.sym(Nat, w, x, e)), h)

def EI.le_cong_r(+x: Nat, +w: Nat, +y: Nat, +e: {w == y : Nat},
    +h: {Nat.is_le(x, w) == True{} : Bool}) ->
  {Nat.is_le(x, y) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(x, y), Nat.is_le(x, w), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(x, z), y, w,
      Equal.sym(Nat, w, y, e)), h)

# A bucket below the target's bucket: every cell of both its slots is below the
# target slot's first cell, so both slots keep their claims.
def EI.nw_bucket_lt(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +b2: U32, +cur1: Nat,
    +tb: U32, +hh: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    bk: EI.BucketOk(m0, c, g, b2, G, C, U32.to_nat(v)),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), hh) : U32},
    +hlt: {Nat.is_lt(U32.to_nat(b2), U32.to_nat(tb)) == True{} : Bool},
    +hb2: {U32.is_lt(b2, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hhh4: {Nat.is_le(U32.to_nat(hh), 4n) == True{} : Bool},
    +hhh30: {U32.is_lt(hh, 1073741824) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt2: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  EI.BucketOk(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3,
    k4), c, g, b2, G, C, cur1):
  +b : U32 = EP.EP.bucket(c, g, b2)
  +b4 : U32 = U32.add(b, 4)
  +send : Nat = Nat.add(U32.to_nat(Geo.off_tt(c, g)),
    U32.to_nat(Geo.tt_size(c)))
  +l0 : {Nat.is_lt(U32.to_nat(U32.add(U32.add(b, 0), 3)), U32.to_nat(s))
         == True{} : Bool} =
    EI.ord_below(c, g, b2, 0, tb, hh, s, es, hlt, hb2, htb, hzt, hbz, htbz,
      hoff, hsize, hoffs, hoffs_nat, {==}, hhh4, {==}, hhh30)
  +n0 : {U32.to_nat(U32.add(U32.add(b, 0), 3)) == U32.to_nat(U32.add(b, 3))
         : Nat} =
    Equal.cong(U32, Nat, U32.to_nat, U32.add(U32.add(b, 0), 3),
      U32.add(b, 3), EI.add0_l(b, 3))
  +hs030 : {U32.is_lt(b, 1073741824) == True{} : Bool} =
    EI.ult_cong(U32.add(b, 0), b, EI.u32_add_zero(b),
      EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
        hoffs_nat))
  +hside0 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(b, 2))),
      Nat.is_lt(U32.to_nat(U32.add(b, 3)), U32.to_nat(s))) == True{} : Bool} =
    EI.side_below(s, b,
      EI.lt_cong_l(U32.to_nat(U32.add(U32.add(b, 0), 3)), U32.to_nat(U32.add(b, 3)),
        U32.to_nat(s), n0, l0))
  +hx30 : {Nat.is_lt(U32.to_nat(U32.add(b, 3)), send) == True{} : Bool} =
    EI.lt_cong_l(U32.to_nat(U32.add(U32.add(b, 0), 3)), U32.to_nat(U32.add(b, 3)),
      send, n0,
      EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
        hsize, hoffs, hoffs_nat))
  +hs430 : {U32.is_lt(U32.add(b, 4), 1073741824) == True{} : Bool} =
    EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
      hoffs_nat)
  +hside4 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(U32.add(b, 4), 2))),
      Nat.is_lt(U32.to_nat(U32.add(U32.add(b, 4), 3)), U32.to_nat(s)))
      == True{} : Bool} =
    EI.side_below(s, b4,
      EI.ord_below(c, g, b2, 4, tb, hh, s, es, hlt, hb2, htb, hzt, hbz, htbz,
        hoff, hsize, hoffs, hoffs_nat, {==}, hhh4, {==}, hhh30))
  +hx34 : {Nat.is_lt(U32.to_nat(U32.add(U32.add(b, 4), 3)), send)
           == True{} : Bool} =
    EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
      hsize, hoffs, hoffs_nat)
  EI.nw_bucket_keep(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2,
    cur1, G, C, bk, hside0, hx30, hs030, hside4, hx34, hs430, hdm0, hlay, hlt2,
    hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0, z1,
    z2, z3, hs_end, hcle, hcw)

# A bucket above the target's bucket: the target slot's last cell is below every
# cell of both its slots, so both slots keep their claims.
def EI.nw_bucket_gt(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +b2: U32, +cur1: Nat,
    +tb: U32, +hh: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    bk: EI.BucketOk(m0, c, g, b2, G, C, U32.to_nat(v)),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), hh) : U32},
    +hgt: {Nat.is_lt(U32.to_nat(tb), U32.to_nat(b2)) == True{} : Bool},
    +hb2: {U32.is_lt(b2, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hhh4: {Nat.is_le(U32.to_nat(hh), 4n) == True{} : Bool},
    +hhh30: {U32.is_lt(hh, 1073741824) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt2: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  EI.BucketOk(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3,
    k4), c, g, b2, G, C, cur1):
  +b : U32 = EP.EP.bucket(c, g, b2)
  +b4 : U32 = U32.add(b, 4)
  +send : Nat = Nat.add(U32.to_nat(Geo.off_tt(c, g)),
    U32.to_nat(Geo.tt_size(c)))
  +s3 : Nat = Nat.add(U32.to_nat(s), 3n)
  +l0 : {Nat.is_lt(s3, U32.to_nat(U32.add(U32.add(b, 0), 2))) == True{}
         : Bool} =
    EI.ord_above(c, g, b2, 0, tb, hh, s, es, 2, hgt, hb2, htb, hzt, hbz, htbz,
      hoff, hsize, hoffs, hoffs_nat, {==}, hhh4, {==}, hhh30, {==}, {==})
  +n0 : {U32.to_nat(U32.add(U32.add(b, 0), 2)) == U32.to_nat(U32.add(b, 2))
         : Nat} =
    Equal.cong(U32, Nat, U32.to_nat, U32.add(U32.add(b, 0), 2),
      U32.add(b, 2), EI.add0_l(b, 2))
  +hs030 : {U32.is_lt(b, 1073741824) == True{} : Bool} =
    EI.ult_cong(U32.add(b, 0), b, EI.u32_add_zero(b),
      EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
        hoffs_nat))
  +hside0 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(b, 2))),
      Nat.is_lt(U32.to_nat(U32.add(b, 3)), U32.to_nat(s))) == True{} : Bool} =
    EI.side_above(s, b,
      EI.lt_cong_r(s3, U32.to_nat(U32.add(U32.add(b, 0), 2)), U32.to_nat(U32.add(b, 2)),
        n0, l0))
  +hx30 : {Nat.is_lt(U32.to_nat(U32.add(b, 3)), send) == True{} : Bool} =
    EI.lt_cong_l(U32.to_nat(U32.add(U32.add(b, 0), 3)), U32.to_nat(U32.add(b, 3)),
      send,
      Equal.cong(U32, Nat, U32.to_nat, U32.add(U32.add(b, 0), 3),
        U32.add(b, 3), EI.add0_l(b, 3)),
      EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
        hsize, hoffs, hoffs_nat))
  +hs430 : {U32.is_lt(U32.add(b, 4), 1073741824) == True{} : Bool} =
    EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
      hoffs_nat)
  +hside4 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(U32.add(b, 4), 2))),
      Nat.is_lt(U32.to_nat(U32.add(U32.add(b, 4), 3)), U32.to_nat(s)))
      == True{} : Bool} =
    EI.side_above(s, b4,
      EI.ord_above(c, g, b2, 4, tb, hh, s, es, 2, hgt, hb2, htb, hzt, hbz,
        htbz, hoff, hsize, hoffs, hoffs_nat, {==}, hhh4, {==}, hhh30, {==},
        {==}))
  +hx34 : {Nat.is_lt(U32.to_nat(U32.add(U32.add(b, 4), 3)), send)
           == True{} : Bool} =
    EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
      hsize, hoffs, hoffs_nat)
  EI.nw_bucket_keep(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2,
    cur1, G, C, bk, hside0, hx30, hs030, hside4, hx34, hs430, hdm0, hlay, hlt2,
    hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0, z1,
    z2, z3, hs_end, hcle, hcw)

# A bucket below the target's bucket after a wrapping copy: the clear zeroed the
# witness cell of both its slots, so neither claims anything.
def EI.wr_bucket_lt(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +b2: U32, +cur1: Nat,
    +tb: U32, +hh: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), hh) : U32},
    +hlt: {Nat.is_lt(U32.to_nat(b2), U32.to_nat(tb)) == True{} : Bool},
    +hb2: {U32.is_lt(b2, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hhh4: {Nat.is_le(U32.to_nat(hh), 4n) == True{} : Bool},
    +hhh30: {U32.is_lt(hh, 1073741824) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt2: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WCP.WC.dst(c, g, 0))) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool}) ->
  EI.BucketOk(
    EI.vset4(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
        hint, 0), s, k1, k2, k3, k4),
    c, g, b2, G, C, cur1):
  +b : U32 = EP.EP.bucket(c, g, b2)
  +b4 : U32 = U32.add(b, 4)
  +send : Nat = Nat.add(U32.to_nat(Geo.off_tt(c, g)),
    U32.to_nat(Geo.tt_size(c)))
  +o : Nat = U32.to_nat(Geo.off_tt(c, g))
  +n0 : {U32.to_nat(U32.add(U32.add(b, 0), 3)) == U32.to_nat(U32.add(b, 3))
         : Nat} =
    Equal.cong(U32, Nat, U32.to_nat, U32.add(U32.add(b, 0), 3),
      U32.add(b, 3), EI.add0_l(b, 3))
  +e0 : {U32.add(U32.add(b, 0), 3) == U32.add(b, 3) : U32} = EI.add0_l(b, 3)
  +l0 : {Nat.is_lt(U32.to_nat(U32.add(U32.add(b, 0), 3)), U32.to_nat(s))
         == True{} : Bool} =
    EI.ord_below(c, g, b2, 0, tb, hh, s, es, hlt, hb2, htb, hzt, hbz, htbz,
      hoff, hsize, hoffs, hoffs_nat, {==}, hhh4, {==}, hhh30)
  +hs030 : {U32.is_lt(b, 1073741824) == True{} : Bool} =
    EI.ult_cong(U32.add(b, 0), b, EI.u32_add_zero(b),
      EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
        hoffs_nat))
  +hside0 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(b, 2))),
      Nat.is_lt(U32.to_nat(U32.add(b, 3)), U32.to_nat(s))) == True{} : Bool} =
    EI.side_below(s, b,
      EI.lt_cong_l(U32.to_nat(U32.add(U32.add(b, 0), 3)), U32.to_nat(U32.add(b, 3)),
        U32.to_nat(s), n0, l0))
  +hy20 : {Nat.is_lt(U32.to_nat(U32.add(b, 3)), send) == True{} : Bool} =
    EI.lt_cong_l(U32.to_nat(U32.add(U32.add(b, 0), 3)), U32.to_nat(U32.add(b, 3)),
      send, n0,
      EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
        hsize, hoffs, hoffs_nat))
  +hy10 : {Nat.is_le(o, U32.to_nat(U32.add(b, 3))) == True{} : Bool} =
    EI.le_cong_r(o, U32.to_nat(U32.add(U32.add(b, 0), 3)),
      U32.to_nat(U32.add(b, 3)), n0,
      EI.cell_ge(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
        hsize, hoffs, hoffs_nat))
  +zy0 : {Arr.Arr.u32_zero_from(d, U32.add(b, 3)) == True{} : Bool} =
    Equal.trans(Bool, Arr.Arr.u32_zero_from(d, U32.add(b, 3)),
      Arr.Arr.u32_zero_from(d, U32.add(U32.add(b, 0), 3)), True{},
      Equal.cong(U32, Bool, z => Arr.Arr.u32_zero_from(d, z), U32.add(b, 3),
        U32.add(U32.add(b, 0), 3), Equal.sym(U32, U32.add(U32.add(b, 0), 3),
          U32.add(b, 3), e0)),
      EI.tbl_zf(d, c, g, U32.add(U32.add(b, 0), 3), hlay, hfit, hwt,
        EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
          hsize, hoffs, hoffs_nat)))
  +hs430 : {U32.is_lt(U32.add(b, 4), 1073741824) == True{} : Bool} =
    EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
      hoffs_nat)
  +hside4 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(U32.add(b, 4), 2))),
      Nat.is_lt(U32.to_nat(U32.add(U32.add(b, 4), 3)), U32.to_nat(s)))
      == True{} : Bool} =
    EI.side_below(s, b4,
      EI.ord_below(c, g, b2, 4, tb, hh, s, es, hlt, hb2, htb, hzt, hbz, htbz,
        hoff, hsize, hoffs, hoffs_nat, {==}, hhh4, {==}, hhh30))
  +hy24 : {Nat.is_lt(U32.to_nat(U32.add(U32.add(b, 4), 3)), send)
           == True{} : Bool} =
    EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
      hsize, hoffs, hoffs_nat)
  +hy14 : {Nat.is_le(o, U32.to_nat(U32.add(U32.add(b, 4), 3))) == True{}
           : Bool} =
    EI.cell_ge(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
      hsize, hoffs, hoffs_nat)
  +zy4 : {Arr.Arr.u32_zero_from(d, U32.add(U32.add(b, 4), 3)) == True{}
          : Bool} =
    EI.tbl_zf(d, c, g, U32.add(U32.add(b, 4), 3), hlay, hfit, hwt,
      EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
        hsize, hoffs, hoffs_nat))
  EI.wr_bucket_keep(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2,
    cur1, G, C, hside0, hy10, hy20, hs030, zy0, hside4, hy14, hy24, hs430, zy4,
    hdm0, hlay, hlt2, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd, hs30,
    z0, z1, z2, z3)

# A bucket above the target's bucket after a wrapping copy: the clear zeroed the
# witness cell of both its slots, so neither claims anything.
def EI.wr_bucket_gt(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +b2: U32, +cur1: Nat,
    +tb: U32, +hh: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), hh) : U32},
    +hgt: {Nat.is_lt(U32.to_nat(tb), U32.to_nat(b2)) == True{} : Bool},
    +hb2: {U32.is_lt(b2, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hhh4: {Nat.is_le(U32.to_nat(hh), 4n) == True{} : Bool},
    +hhh30: {U32.is_lt(hh, 1073741824) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt2: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WCP.WC.dst(c, g, 0))) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool}) ->
  EI.BucketOk(
    EI.vset4(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
        hint, 0), s, k1, k2, k3, k4),
    c, g, b2, G, C, cur1):
  +b : U32 = EP.EP.bucket(c, g, b2)
  +b4 : U32 = U32.add(b, 4)
  +send : Nat = Nat.add(U32.to_nat(Geo.off_tt(c, g)),
    U32.to_nat(Geo.tt_size(c)))
  +o : Nat = U32.to_nat(Geo.off_tt(c, g))
  +s3 : Nat = Nat.add(U32.to_nat(s), 3n)
  +l0 : {Nat.is_lt(s3, U32.to_nat(U32.add(U32.add(b, 0), 2))) == True{}
         : Bool} =
    EI.ord_above(c, g, b2, 0, tb, hh, s, es, 2, hgt, hb2, htb, hzt, hbz, htbz,
      hoff, hsize, hoffs, hoffs_nat, {==}, hhh4, {==}, hhh30, {==}, {==})
  +n02 : {U32.to_nat(U32.add(U32.add(b, 0), 2)) == U32.to_nat(U32.add(b, 2))
          : Nat} =
    Equal.cong(U32, Nat, U32.to_nat, U32.add(U32.add(b, 0), 2),
      U32.add(b, 2), EI.add0_l(b, 2))
  +n03 : {U32.to_nat(U32.add(U32.add(b, 0), 3)) == U32.to_nat(U32.add(b, 3))
          : Nat} =
    Equal.cong(U32, Nat, U32.to_nat, U32.add(U32.add(b, 0), 3),
      U32.add(b, 3), EI.add0_l(b, 3))
  +e03 : {U32.add(U32.add(b, 0), 3) == U32.add(b, 3) : U32} = EI.add0_l(b, 3)
  +hs030 : {U32.is_lt(b, 1073741824) == True{} : Bool} =
    EI.ult_cong(U32.add(b, 0), b, EI.u32_add_zero(b),
      EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
        hoffs_nat))
  +hside0 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(b, 2))),
      Nat.is_lt(U32.to_nat(U32.add(b, 3)), U32.to_nat(s))) == True{} : Bool} =
    EI.side_above(s, b,
      EI.lt_cong_r(s3, U32.to_nat(U32.add(U32.add(b, 0), 2)), U32.to_nat(U32.add(b, 2)),
        n02, l0))
  +hy20 : {Nat.is_lt(U32.to_nat(U32.add(b, 3)), send) == True{} : Bool} =
    EI.lt_cong_l(U32.to_nat(U32.add(U32.add(b, 0), 3)), U32.to_nat(U32.add(b, 3)),
      send, n03,
      EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
        hsize, hoffs, hoffs_nat))
  +hy10 : {Nat.is_le(o, U32.to_nat(U32.add(b, 3))) == True{} : Bool} =
    EI.le_cong_r(o, U32.to_nat(U32.add(U32.add(b, 0), 3)),
      U32.to_nat(U32.add(b, 3)), n03,
      EI.cell_ge(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
        hsize, hoffs, hoffs_nat))
  +zy0 : {Arr.Arr.u32_zero_from(d, U32.add(b, 3)) == True{} : Bool} =
    Equal.trans(Bool, Arr.Arr.u32_zero_from(d, U32.add(b, 3)),
      Arr.Arr.u32_zero_from(d, U32.add(U32.add(b, 0), 3)), True{},
      Equal.cong(U32, Bool, z => Arr.Arr.u32_zero_from(d, z), U32.add(b, 3),
        U32.add(U32.add(b, 0), 3), Equal.sym(U32, U32.add(U32.add(b, 0), 3),
          U32.add(b, 3), e03)),
      EI.tbl_zf(d, c, g, U32.add(U32.add(b, 0), 3), hlay, hfit, hwt,
        EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
          hsize, hoffs, hoffs_nat)))
  +hs430 : {U32.is_lt(U32.add(b, 4), 1073741824) == True{} : Bool} =
    EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
      hoffs_nat)
  +hside4 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(U32.add(b, 4), 2))),
      Nat.is_lt(U32.to_nat(U32.add(U32.add(b, 4), 3)), U32.to_nat(s)))
      == True{} : Bool} =
    EI.side_above(s, b4,
      EI.ord_above(c, g, b2, 4, tb, hh, s, es, 2, hgt, hb2, htb, hzt, hbz,
        htbz, hoff, hsize, hoffs, hoffs_nat, {==}, hhh4, {==}, hhh30, {==},
        {==}))
  +hy24 : {Nat.is_lt(U32.to_nat(U32.add(U32.add(b, 4), 3)), send)
           == True{} : Bool} =
    EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
      hsize, hoffs, hoffs_nat)
  +hy14 : {Nat.is_le(o, U32.to_nat(U32.add(U32.add(b, 4), 3))) == True{}
           : Bool} =
    EI.cell_ge(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
      hsize, hoffs, hoffs_nat)
  +zy4 : {Arr.Arr.u32_zero_from(d, U32.add(U32.add(b, 4), 3)) == True{}
          : Bool} =
    EI.tbl_zf(d, c, g, U32.add(U32.add(b, 4), 3), hlay, hfit, hwt,
      EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
        hsize, hoffs, hoffs_nat))
  EI.wr_bucket_keep(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2,
    cur1, G, C, hside0, hy10, hy20, hs030, zy0, hside4, hy14, hy24, hs430, zy4,
    hdm0, hlay, hlt2, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd, hs30,
    z0, z1, z2, z3)

# ---------------------------------------------------------------------------
# The joint form and the invariant
# ---------------------------------------------------------------------------
#
# An invariant over the whole table is a function of the bucket index, and a
# function value is linear here: it can be applied, but it cannot be copied. So
# a step that rebuilds both halves of `EI.Inv` needs the inputs of each half to
# be separate values, while a kept slot's claim needs the old run bounds that
# the witness half carries. The two halves are therefore read from one claim per
# bucket (`EI.InvJ`), and the witness half is carried beside it.

# The claim half of every bucket, from the joint form.
def EI.bucket_tt(+a: EV.EV.Tr, +c: U32, +gg: U32, +b: U32,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +cur: Nat,
    bk: EI.BucketOk(a, c, gg, b, G, C, cur)) ->
  (EP.EP.SlotOk(a, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg), G, C)
   & EP.EP.SlotOk(a, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg),
       G, C)):
  (j0, j4) = bk
  (EI.jslot_ok_of(a, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg),
     Geo.wit_size(c), cur, G, C, j0),
   EI.jslot_ok_of(a, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg),
     Geo.wit_size(c), cur, G, C, j4))

# The table of claims, from the joint form. Each bucket's claim is applied once.
def EI.invj_tt(+a: EV.EV.Tr, +c: U32, +gg: U32,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +cur: Nat,
    inv: EI.InvJ(a, c, gg, G, C, cur)) -> EP.EP.TTOk(a, c, gg, G, C):
  +b => +hb =>
    EI.bucket_tt(a, c, gg, b, G, C, cur, inv(b)(hb))

# The invariant from a joint claim and the witness half.
def EI.inv_of_parts(+a: EV.EV.Tr, +c: U32, +gg: U32,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +cur: Nat,
    p: EI.InvJ(a, c, gg, G, C, cur) & EI.WitBelow(a, c, gg, cur)) ->
  EI.Inv(a, c, gg, G, C, cur):
  (j, w) = p
  (EI.invj_tt(a, c, gg, G, C, cur, j), w)

# ---------------------------------------------------------------------------
# The target's own bucket
# ---------------------------------------------------------------------------
#
# The insert writes one of a bucket's two slots and leaves the other as it was
# (or zeroes it, when the copy wrapped). Which half was written is a Bool, so
# each branch of the step below sees the two slot starts as the bucket's own
# two cells, with no arithmetic on the index.

# The slot of a bucket the insert writes.
def EI.hslot(+b: U32, +h: Bool) -> U32:
  match h:
    case True{}:
      U32.add(b, 4)
    case False{}:
      b

# The other slot of the same bucket.
def EI.hsib(+b: U32, +h: Bool) -> U32:
  match h:
    case True{}:
      b
    case False{}:
      U32.add(b, 4)

# A joint claim carried to another name of the same slot.
def EI.jslot_at(+a: EV.EV.Tr, +s1: U32, +s2: U32, +woff: U32, +wsz: U32,
    +cur: Nat, -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    e: {s1 == s2 : U32}, j: EI.JSlot(a, s1, woff, wsz, cur, G, C)) ->
  EI.JSlot(a, s2, woff, wsz, cur, G, C):
  %e : EI.JSlot(a, _, woff, wsz, cur, G, C)
  j

# A bucket carried to another name of the same bucket.
def EI.bucket_at(+a: EV.EV.Tr, +c: U32, +gg: U32, +b1: U32, +b2: U32,
    +cur: Nat, -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    e: {b1 == b2 : U32}, bk: EI.BucketOk(a, c, gg, b1, G, C, cur)) ->
  EI.BucketOk(a, c, gg, b2, G, C, cur):
  %e : EI.BucketOk(a, c, gg, _, G, C, cur)
  bk

# The target bucket after a no-wrap copy: the written slot is the new entry and
# the other slot keeps its claim.
def EI.nw_bucket_new(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +tb: U32, +cur1: Nat, +h: Bool,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    bk: EI.BucketOk(m0, c, g, tb, G, C, U32.to_nat(v)),
    jn: EI.JSlot(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3,
          k4), EI.hslot(EP.EP.bucket(c, g, tb), h), Geo.off_wit(c, g),
          Geo.wit_size(c), cur1, G, C),
    +hside: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
          U32.to_nat(U32.add(EI.hsib(EP.EP.bucket(c, g, tb), h), 2))),
        Nat.is_lt(U32.to_nat(U32.add(EI.hsib(EP.EP.bucket(c, g, tb), h), 3)),
          U32.to_nat(s))) == True{} : Bool},
    +hx3: {Nat.is_lt(U32.to_nat(U32.add(EI.hsib(EP.EP.bucket(c, g, tb), h), 3)),
                     Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                       U32.to_nat(Geo.tt_size(c)))) == True{} : Bool},
    +hs030: {U32.is_lt(EI.hsib(EP.EP.bucket(c, g, tb), h), 1073741824)
             == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  EI.BucketOk(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3,
    k4), c, g, tb, G, C, cur1):
  match h:
    case True{}:
      (j0, j4) = bk
      (EI.nw_keep_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         EP.EP.bucket(c, g, tb), cur1, G, C, j0, hside, hx3, hs030, hdm0, hlay,
         hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN,
         hs30, z0, z1, z2, z3, hs_end, hcle, hcw), jn)
    case False{}:
      (j0, j4) = bk
      (jn, EI.nw_keep_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         U32.add(EP.EP.bucket(c, g, tb), 4), cur1, G, C, j4, hside, hx3, hs030,
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
         pdN, psN, hs30, z0, z1, z2, z3, hs_end, hcle, hcw))



# The target bucket after a wrapping copy with the second slot written. The
# clear zeroed the first slot's witness cell, so that slot claims nothing.

def EI.wr_bucket_new_hi(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +tb: U32, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    jn: EI.JSlot(EI.vset4(WCP.WC.nwv(
          WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
          n, hint, 0), s, k1, k2, k3, k4), U32.add(EP.EP.bucket(c, g, tb), 4),
          Geo.off_wit(c, g), Geo.wit_size(c), cur1, G, C),
    +hside: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
          U32.to_nat(U32.add(EP.EP.bucket(c, g, tb), 2))),
        Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, g, tb), 3)),
          U32.to_nat(s))) == True{} : Bool},
    +hy1: {Nat.is_le(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(U32.add(EP.EP.bucket(c, g, tb), 3)))
           == True{} : Bool},
    +hy2: {Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, g, tb), 3)),
                     Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                       U32.to_nat(Geo.tt_size(c)))) == True{} : Bool},
    +hs030: {U32.is_lt(EP.EP.bucket(c, g, tb), 1073741824) == True{} : Bool},
    +zy: {Arr.Arr.u32_zero_from(d,
            U32.add(EP.EP.bucket(c, g, tb), 3)) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WCP.WC.dst(c, g, 0))) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool}) ->
  EI.BucketOk(EI.vset4(WCP.WC.nwv(
      WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
      hint, 0), s, k1, k2, k3, k4), c, g, tb, G, C, cur1):
  (EI.wr_zero_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
     EP.EP.bucket(c, g, tb), cur1, G, C, hdm0, hlay, hlt, hfit, htot30, hsrc30,
     hn30, hwt, hNwit, eN, psN, hsd, hy1, hy2, hs30, hs030, z0, z1, z2, z3, zy,
     hside), jn)

# The same with the first slot written: the clear zeroed the second slot, at
# `bucket + 4`.
def EI.wr_bucket_new_lo(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +tb: U32, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    jn: EI.JSlot(EI.vset4(WCP.WC.nwv(
          WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
          n, hint, 0), s, k1, k2, k3, k4), EP.EP.bucket(c, g, tb),
          Geo.off_wit(c, g), Geo.wit_size(c), cur1, G, C),
    +hside: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
          U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, tb), 4), 2))),
        Nat.is_lt(U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, tb), 4), 3)),
          U32.to_nat(s))) == True{} : Bool},
    +hy1: {Nat.is_le(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, tb), 4), 3)))
           == True{} : Bool},
    +hy2: {Nat.is_lt(
             U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, tb), 4), 3)),
             Nat.add(U32.to_nat(Geo.off_tt(c, g)),
               U32.to_nat(Geo.tt_size(c)))) == True{} : Bool},
    +hs030: {U32.is_lt(U32.add(EP.EP.bucket(c, g, tb), 4), 1073741824)
             == True{} : Bool},
    +zy: {Arr.Arr.u32_zero_from(d,
            U32.add(U32.add(EP.EP.bucket(c, g, tb), 4), 3)) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WCP.WC.dst(c, g, 0))) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool}) ->
  EI.BucketOk(EI.vset4(WCP.WC.nwv(
      WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
      hint, 0), s, k1, k2, k3, k4), c, g, tb, G, C, cur1):
  (jn,
   EI.wr_zero_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
     U32.add(EP.EP.bucket(c, g, tb), 4), cur1, G, C, hdm0, hlay, hlt, hfit,
     htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd, hy1, hy2, hs30, hs030, z0,
     z1, z2, z3, zy, hside))

# ---------------------------------------------------------------------------
# Reading the three-way comparison
# ---------------------------------------------------------------------------
#
# The bucket dispatch decides, for every bucket, whether it lies below, at or
# above the target's bucket. `Nat.cmp` gives the three outcomes; these lemmas
# read them back as an order on the two numbers, so a branch of the dispatch
# never has to reduce the comparison itself.

# Comparison with its arguments swapped.
def EI.cmp_swap(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

def EI.cmp_swap_cmp(a: Nat, b: Nat) ->
  {Nat.cmp(b, a) == EI.cmp_swap(Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      EI.cmp_swap_cmp(ap, bp)

# `c` is `LT`: the first number is below the second.
def EI.lt_of_cmp_is_lt(+a: Nat, +b: Nat, c: Cmp,
    +ec: {c == Nat.cmp(a, b) : Cmp},
    +h: {Cmp.is_lt(c) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, b), Cmp.is_lt(c), True{},
    Equal.cong(Cmp, Bool, Cmp.is_lt, Nat.cmp(a, b), c,
      Equal.sym(Cmp, c, Nat.cmp(a, b), ec)),
    h)

# `c` is `GT`: the second number is below the first.
def EI.lt_swap_pred(c: Cmp, +h: {Cmp.is_gt(c) == True{} : Bool}) ->
  {Cmp.is_lt(EI.cmp_swap(c)) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({Cmp.is_lt(EI.cmp_swap(LT{})) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case EQ{}:
      Empty.absurd({Cmp.is_lt(EI.cmp_swap(EQ{})) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case GT{}:
      {==}

def EI.lt_swap_of_cmp_is_gt(+a: Nat, +b: Nat, c: Cmp,
    +ec: {c == Nat.cmp(a, b) : Cmp},
    +h: {Cmp.is_gt(c) == True{} : Bool}) ->
  {Nat.is_lt(b, a) == True{} : Bool}:
  +ec2 : {Nat.cmp(b, a) == EI.cmp_swap(c) : Cmp} =
    Equal.trans(Cmp, Nat.cmp(b, a), EI.cmp_swap(Nat.cmp(a, b)), EI.cmp_swap(c),
      EI.cmp_swap_cmp(a, b),
      Equal.cong(Cmp, Cmp, EI.cmp_swap, Nat.cmp(a, b), c,
        Equal.sym(Cmp, c, Nat.cmp(a, b), ec)))
  Equal.trans(Bool, Nat.is_lt(b, a), Cmp.is_lt(EI.cmp_swap(c)), True{},
    Equal.cong(Cmp, Bool, Cmp.is_lt, Nat.cmp(b, a), EI.cmp_swap(c), ec2),
    EI.lt_swap_pred(c, h))

# `c` is `EQ`: the two numbers are equal.
def EI.eq_of_cmp_is_eq(+a: Nat, +b: Nat, c: Cmp,
    +ec: {c == Nat.cmp(a, b) : Cmp},
    +h: {Cmp.is_eq(c) == True{} : Bool}) -> {a == b : Nat}:
  +he : {Nat.is_eq(a, b) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(a, b), Cmp.is_eq(c), True{},
      Equal.cong(Cmp, Bool, Cmp.is_eq, Nat.cmp(a, b), c,
        Equal.sym(Cmp, c, Nat.cmp(a, b), ec)),
      h)
  NatProof.NatPrf.is_eq_true(a, b, he)

# The same at the 32-bit cells the buckets are.
def EI.u32_eq_of_cmp_eq(+x: U32, +y: U32, c: Cmp,
    +ec: {c == Nat.cmp(U32.to_nat(x), U32.to_nat(y)) : Cmp},
    +h: {Cmp.is_eq(c) == True{} : Bool}) -> {x == y : U32}:
  EI.u32_eq_of_nat_eq(x, y,
    EI.eq_of_cmp_is_eq(U32.to_nat(x), U32.to_nat(y), c, ec, h))


# ---------------------------------------------------------------------------
# The invariant of an equal view
# ---------------------------------------------------------------------------
#
# The steps above rebuild the invariant on the copy's own view `WC.nwv`. The
# code's view after the copy is the array view `EV.view` of the copied array,
# which is equal to `WC.nwv` by the copy's soundness but not the same term. So
# the invariant has to move along that equality. Every lemma below is generic in
# the two views, so the kernel never unfolds a claim on a concrete view: the
# concrete views are only substituted at the call site.
#
# A joint claim is a function of the slot's witness test, so it is applied once
# and both of its halves are carried inside that one application.

# A cell read at the same index in an equal view.
def EI.rd_via(+a: EV.EV.Tr, +a2: EV.EV.Tr, +i: U32,
    +e: {a == a2 : EV.EV.Tr}) ->
  {EP.EP.rd(a2, i) == EP.EP.rd(a, i) : U32}:
  Equal.sym(U32, EP.EP.rd(a, i), EP.EP.rd(a2, i),
    Equal.cong(EV.EV.Tr, U32, z => EP.EP.rd(z, i), a, a2, e))

# A cell chain carried into an equal view.
def EI.cells_via(+a: EV.EV.Tr, +a2: EV.EV.Tr, +off: U32, xs: +List<U32>,
    +j: Nat, +e: {a == a2 : EV.EV.Tr},
    hs: EP.EP.CellsFrom(a, off, j, xs)) -> EP.EP.CellsFrom(a2, off, j, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (h0, ht) = hs
      (Equal.trans(U32, EP.EP.rd(a2, EP.EP.at(off, j)),
         EP.EP.rd(a, EP.EP.at(off, j)), x,
         EI.rd_via(a, a2, EP.EP.at(off, j), e), h0),
       EI.cells_via(a, a2, off, t, 1n+j, e, ht))

# The claim body carried into an equal view, from the body in the old view.
def EI.slotok_via_go(+a: EV.EV.Tr, +a2: EV.EV.Tr, +s: U32, +woff: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +e: {a == a2 : EV.EV.Tr},
    +hwn: {U32.is_eq(EP.EP.rd(a, U32.add(s, 3)), 0) == False{} : Bool},
    res: EI.SlotBody(a, s, woff, G, C)) ->
  EI.SlotBody(a2, s, woff, G, C):
  (+ids, rest) = res
  (cells, rest2) = rest
  (+hlenm, rest3) = rest2
  (+W, rest4) = rest3
  (hdecm, lbm) = rest4
  +erm : {EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))
          == EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3))) : U32} =
    Equal.cong(U32, U32, z => EP.EP.run_off(woff, z),
      EP.EP.rd(a2, U32.add(s, 3)), EP.EP.rd(a, U32.add(s, 3)),
      EI.rd_via(a, a2, U32.add(s, 3), e))
  cells0 : EP.EP.CellsFrom(a2,
      EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3))), 0n, ids) =
    EI.cells_via(a, a2, EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3))),
      ids, 0n, e, cells)
  cells2 : EP.EP.CellsFrom(a2,
      EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3))), 0n, ids) =
    EI.cells_run(a2, woff, EP.EP.rd(a2, U32.add(s, 3)),
      EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3))), ids,
      Equal.sym(U32, EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3))),
        EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3))), erm), cells0)
  +epn : {EP.EP.pk_n(EP.EP.rd(a2, U32.add(s, 2)))
          == EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2))) : Nat} =
    Equal.cong(U32, Nat, z => EP.EP.pk_n(z),
      EP.EP.rd(a2, U32.add(s, 2)), EP.EP.rd(a, U32.add(s, 2)),
      EI.rd_via(a, a2, U32.add(s, 2), e))
  +elen : {List.length(&2, U32, ids)
           == EP.EP.pk_n(EP.EP.rd(a2, U32.add(s, 2))) : Nat} =
    Equal.trans(Nat, List.length(&2, U32, ids),
      EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2))),
      EP.EP.pk_n(EP.EP.rd(a2, U32.add(s, 2))), hlenm,
      Equal.sym(Nat, EP.EP.pk_n(EP.EP.rd(a2, U32.add(s, 2))),
        EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2))), epn))
  +evp : {EP.EP.pk_val(EP.EP.rd(a2, U32.add(s, 2)))
          == EP.EP.pk_val(EP.EP.rd(a, U32.add(s, 2))) : Nat} =
    Equal.cong(U32, Nat, z => EP.EP.pk_val(z),
      EP.EP.rd(a2, U32.add(s, 2)), EP.EP.rd(a, U32.add(s, 2)),
      EI.rd_via(a, a2, U32.add(s, 2), e))
  (ids,
   (cells2,
    (elen,
     (W, (hdecm,
       EI.lb_val(G, W, EP.EP.pk_val(EP.EP.rd(a, U32.add(s, 2))),
         EP.EP.pk_val(EP.EP.rd(a2, U32.add(s, 2))),
         Equal.sym(Nat, EP.EP.pk_val(EP.EP.rd(a2, U32.add(s, 2))),
           EP.EP.pk_val(EP.EP.rd(a, U32.add(s, 2))), evp), lbm))))))

def EI.slotok_via(+a: EV.EV.Tr, +a2: EV.EV.Tr, +s: U32, +woff: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +e: {a == a2 : EV.EV.Tr}, ok: EP.EP.SlotOk(a, s, woff, G, C)) ->
  EP.EP.SlotOk(a2, s, woff, G, C):
  +hw =>
    +hwn : {U32.is_eq(EP.EP.rd(a, U32.add(s, 3)), 0) == False{} : Bool} =
      Equal.trans(Bool, U32.is_eq(EP.EP.rd(a, U32.add(s, 3)), 0),
        U32.is_eq(EP.EP.rd(a2, U32.add(s, 3)), 0), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
          EP.EP.rd(a, U32.add(s, 3)), EP.EP.rd(a2, U32.add(s, 3)),
          Equal.sym(U32, EP.EP.rd(a2, U32.add(s, 3)),
            EP.EP.rd(a, U32.add(s, 3)), EI.rd_via(a, a2, U32.add(s, 3), e))),
        hw)
    EI.slotok_via_go(a, a2, s, woff, G, C, e, hwn, ok(hwn))

# The run body carried into an equal view.
def EI.witbody_via_go(+a: EV.EV.Tr, +a2: EV.EV.Tr, +s: U32, +woff: U32,
    +wsz: U32, +cur: Nat, +e: {a == a2 : EV.EV.Tr},
    res: EI.WitBody(a, s, woff, wsz, cur)) ->
  EI.WitBody(a2, s, woff, wsz, cur):
  (runb, rest) = res
  (curb, lowb) = rest
  +erm : {U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3))))
          == U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3))))
          : Nat} =
    Equal.cong(U32, Nat, z => U32.to_nat(z),
      EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3))),
      EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3))),
      Equal.cong(U32, U32, z => EP.EP.run_off(woff, z),
        EP.EP.rd(a2, U32.add(s, 3)), EP.EP.rd(a, U32.add(s, 3)),
        EI.rd_via(a, a2, U32.add(s, 3), e)))
  +epn : {EP.EP.pk_n(EP.EP.rd(a2, U32.add(s, 2)))
          == EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2))) : Nat} =
    Equal.cong(U32, Nat, z => EP.EP.pk_n(z),
      EP.EP.rd(a2, U32.add(s, 2)), EP.EP.rd(a, U32.add(s, 2)),
      EI.rd_via(a, a2, U32.add(s, 2), e))
  +es1 : {Nat.add(
              U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))),
              EP.EP.pk_n(EP.EP.rd(a2, U32.add(s, 2))))
           == Nat.add(
              U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))),
              EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2)))) : Nat} =
    Equal.cong(Nat, Nat,
      z => Nat.add(
        U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))), z),
      EP.EP.pk_n(EP.EP.rd(a2, U32.add(s, 2))),
      EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2))), epn)
  +es2 : {Nat.add(
              U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))),
              EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2))))
           == Nat.add(
              U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3)))),
              EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2)))) : Nat} =
    Equal.cong(Nat, Nat,
      z => Nat.add(z, EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2)))),
      U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))),
      U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3)))), erm)
  +esum : {Nat.add(Nat.add(
              U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))),
              EP.EP.pk_n(EP.EP.rd(a2, U32.add(s, 2)))), 1n)
           == Nat.add(Nat.add(
              U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3)))),
              EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2)))), 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
      Nat.add(
        U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))),
        EP.EP.pk_n(EP.EP.rd(a2, U32.add(s, 2)))),
      Nat.add(
        U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3)))),
        EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2)))),
      Equal.trans(Nat,
        Nat.add(
          U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))),
          EP.EP.pk_n(EP.EP.rd(a2, U32.add(s, 2)))),
        Nat.add(
          U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))),
          EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2)))),
        Nat.add(
          U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3)))),
          EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2)))),
        es1, es2))
  +run2 : {Nat.is_le(Nat.add(Nat.add(
              U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))),
              EP.EP.pk_n(EP.EP.rd(a2, U32.add(s, 2)))), 1n),
             Nat.add(U32.to_nat(woff), cur)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(U32.to_nat(woff), cur),
      Nat.add(Nat.add(
        U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3)))),
        EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2)))), 1n),
      Nat.add(Nat.add(
        U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))),
        EP.EP.pk_n(EP.EP.rd(a2, U32.add(s, 2)))), 1n),
      Equal.sym(Nat,
        Nat.add(Nat.add(
          U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))),
          EP.EP.pk_n(EP.EP.rd(a2, U32.add(s, 2)))), 1n),
        Nat.add(Nat.add(
          U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3)))),
          EP.EP.pk_n(EP.EP.rd(a, U32.add(s, 2)))), 1n), esum), runb)
  (run2,
   (curb,
    NatProof.Nat.is_le_eq_r(U32.to_nat(woff),
      U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3)))),
      U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))),
      Equal.sym(Nat,
        U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a2, U32.add(s, 3)))),
        U32.to_nat(EP.EP.run_off(woff, EP.EP.rd(a, U32.add(s, 3)))), erm),
      lowb)))

def EI.witbody_via(+a: EV.EV.Tr, +a2: EV.EV.Tr, +s: U32, +woff: U32,
    +wsz: U32, +cur: Nat, +e: {a == a2 : EV.EV.Tr},
    ws: EI.WitSlot(a, s, woff, wsz, cur)) ->
  EI.WitSlot(a2, s, woff, wsz, cur):
  +hw =>
    +hwn : {U32.is_eq(EP.EP.rd(a, U32.add(s, 3)), 0) == False{} : Bool} =
      Equal.trans(Bool, U32.is_eq(EP.EP.rd(a, U32.add(s, 3)), 0),
        U32.is_eq(EP.EP.rd(a2, U32.add(s, 3)), 0), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
          EP.EP.rd(a, U32.add(s, 3)), EP.EP.rd(a2, U32.add(s, 3)),
          Equal.sym(U32, EP.EP.rd(a2, U32.add(s, 3)),
            EP.EP.rd(a, U32.add(s, 3)), EI.rd_via(a, a2, U32.add(s, 3), e))),
        hw)
    EI.witbody_via_go(a, a2, s, woff, wsz, cur, e, ws(hwn))

# Both halves of a joint claim at the new view, from one application of the
# claim at the old view.
def EI.jslot_via_go(+a: EV.EV.Tr, +a2: EV.EV.Tr, +s: U32, +woff: U32,
    +wsz: U32, +cur: Nat, -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +e: {a == a2 : EV.EV.Tr},
    +hwn: {U32.is_eq(EP.EP.rd(a, U32.add(s, 3)), 0) == False{} : Bool},
    res: EI.SlotBody(a, s, woff, G, C) & EI.WitBody(a, s, woff, wsz, cur)) ->
  EI.SlotBody(a2, s, woff, G, C) & EI.WitBody(a2, s, woff, wsz, cur):
  (body, wit) = res
  (EI.slotok_via_go(a, a2, s, woff, G, C, e, hwn, body),
   EI.witbody_via_go(a, a2, s, woff, wsz, cur, e, wit))

def EI.jslot_via(+a: EV.EV.Tr, +a2: EV.EV.Tr, +s: U32, +woff: U32,
    +wsz: U32, +cur: Nat, -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +e: {a == a2 : EV.EV.Tr}, j: EI.JSlot(a, s, woff, wsz, cur, G, C)) ->
  EI.JSlot(a2, s, woff, wsz, cur, G, C):
  +hw =>
    +hwn : {U32.is_eq(EP.EP.rd(a, U32.add(s, 3)), 0) == False{} : Bool} =
      Equal.trans(Bool, U32.is_eq(EP.EP.rd(a, U32.add(s, 3)), 0),
        U32.is_eq(EP.EP.rd(a2, U32.add(s, 3)), 0), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
          EP.EP.rd(a, U32.add(s, 3)), EP.EP.rd(a2, U32.add(s, 3)),
          Equal.sym(U32, EP.EP.rd(a2, U32.add(s, 3)),
            EP.EP.rd(a, U32.add(s, 3)), EI.rd_via(a, a2, U32.add(s, 3), e))),
        hw)
    EI.jslot_via_go(a, a2, s, woff, wsz, cur, G, C, e, hwn, j(hwn))

# One bucket carried into an equal view.
def EI.bucketok_via(+a: EV.EV.Tr, +a2: EV.EV.Tr, +c: U32, +gg: U32,
    +b: U32, -G: +List<+List<Nat>>, -C: +List<+List<Nat>>, +cur: Nat,
    +e: {a == a2 : EV.EV.Tr},
    bk: EI.BucketOk(a, c, gg, b, G, C, cur)) ->
  EI.BucketOk(a2, c, gg, b, G, C, cur):
  (j0, j4) = bk
  (EI.jslot_via(a, a2, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg),
     Geo.wit_size(c), cur, G, C, e, j0),
   EI.jslot_via(a, a2, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg),
     Geo.wit_size(c), cur, G, C, e, j4))

# The joint table carried into an equal view.
def EI.invj_via(+a: EV.EV.Tr, +a2: EV.EV.Tr, +c: U32, +gg: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>, +cur: Nat,
    +e: {a == a2 : EV.EV.Tr}, inv: EI.InvJ(a, c, gg, G, C, cur)) ->
  EI.InvJ(a2, c, gg, G, C, cur):
  +b => +hb =>
    EI.bucketok_via(a, a2, c, gg, b, G, C, cur, e, inv(b)(hb))

# ---------------------------------------------------------------------------
# The bucket dispatch
# ---------------------------------------------------------------------------
#
# The insert touches one bucket. For every other bucket the comparison of its
# number with the target's says whether it lies below or above, and the two
# bucket steps above carry it. The comparison is taken as a value with its
# equation, so the dispatch never reduces it: each branch only reads the order
# out of the `Cmp` it matched.

# One bucket after a no-wrap copy.
def EI.nw_bkt(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +b2: U32, +cur1: Nat,
    +tb: U32, +hh: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    oc: Cmp, +eoc: {oc == Nat.cmp(U32.to_nat(b2), U32.to_nat(tb)) : Cmp},
    bk: EI.BucketOk(m0, c, g, b2, G, C, U32.to_nat(v)),
    eqbk: EI.BucketOk(
      EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), c,
      g, tb, G, C, cur1),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), hh) : U32},
    +hb2: {U32.is_lt(b2, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hhh4: {Nat.is_le(U32.to_nat(hh), 4n) == True{} : Bool},
    +hhh30: {U32.is_lt(hh, 1073741824) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hld: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  EI.BucketOk(
    EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), c, g,
    b2, G, C, cur1):
  match oc:
    case LT{}:
      +hlt : {Nat.is_lt(U32.to_nat(b2), U32.to_nat(tb)) == True{} : Bool} =
        EI.lt_of_cmp_is_lt(U32.to_nat(b2), U32.to_nat(tb), oc, eoc, {==})
      EI.nw_bucket_lt(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2,
        cur1, tb, hh, G, C, bk, es, hlt, hb2, htb, hzt, hbz, htbz, hoff, hsize,
        hoffs, hoffs_nat, hhh4, hhh30, hdm0, hlay, hld, hfit, htot30, hsrc30,
        hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3, hs_end,
        hcle, hcw)
    case EQ{}:
      +e : {tb == b2 : U32} =
        Equal.sym(U32, b2, tb, EI.u32_eq_of_cmp_eq(b2, tb, oc, eoc, {==}))
      EI.bucket_at(
        EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), c,
        g, tb, b2, cur1, G, C, e, eqbk)
    case GT{}:
      +hgt : {Nat.is_lt(U32.to_nat(tb), U32.to_nat(b2)) == True{} : Bool} =
        EI.lt_swap_of_cmp_is_gt(U32.to_nat(b2), U32.to_nat(tb), oc, eoc, {==})
      EI.nw_bucket_gt(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2,
        cur1, tb, hh, G, C, bk, es, hgt, hb2, htb, hzt, hbz, htbz, hoff, hsize,
        hoffs, hoffs_nat, hhh4, hhh30, hdm0, hlay, hld, hfit, htot30, hsrc30,
        hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3, hs_end,
        hcle, hcw)

# One bucket after a wrapping copy. The clear zeroed the whole table, so no old
# claim is read.
def EI.wr_bkt(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +b2: U32, +cur1: Nat,
    +tb: U32, +hh: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    oc: Cmp, +eoc: {oc == Nat.cmp(U32.to_nat(b2), U32.to_nat(tb)) : Cmp},
    eqbk: EI.BucketOk(
      EI.vset4(WCP.WC.nwv(
          WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
          n, hint, 0), s, k1, k2, k3, k4), c, g, tb, G, C, cur1),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), hh) : U32},
    +hb2: {U32.is_lt(b2, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hhh4: {Nat.is_le(U32.to_nat(hh), 4n) == True{} : Bool},
    +hhh30: {U32.is_lt(hh, 1073741824) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hld: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WCP.WC.dst(c, g, 0))) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool}) ->
  EI.BucketOk(
    EI.vset4(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
        hint, 0), s, k1, k2, k3, k4), c, g, b2, G, C, cur1):
  match oc:
    case LT{}:
      +hlt : {Nat.is_lt(U32.to_nat(b2), U32.to_nat(tb)) == True{} : Bool} =
        EI.lt_of_cmp_is_lt(U32.to_nat(b2), U32.to_nat(tb), oc, eoc, {==})
      EI.wr_bucket_lt(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2,
        cur1, tb, hh, G, C, es, hlt, hb2, htb, hzt, hbz, htbz, hoff, hsize,
        hoffs, hoffs_nat, hhh4, hhh30, hdm0, hlay, hld, hfit, htot30, hsrc30,
        hn30, hwt, hNwit, eN, psN, hsd, hs30, z0, z1, z2, z3)
    case EQ{}:
      +e : {tb == b2 : U32} =
        Equal.sym(U32, b2, tb, EI.u32_eq_of_cmp_eq(b2, tb, oc, eoc, {==}))
      EI.bucket_at(
        EI.vset4(WCP.WC.nwv(
            WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c,
            g, n, hint, 0), s, k1, k2, k3, k4), c, g, tb, b2, cur1, G, C, e,
        eqbk)
    case GT{}:
      +hgt : {Nat.is_lt(U32.to_nat(tb), U32.to_nat(b2)) == True{} : Bool} =
        EI.lt_swap_of_cmp_is_gt(U32.to_nat(b2), U32.to_nat(tb), oc, eoc, {==})
      EI.wr_bucket_gt(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2,
        cur1, tb, hh, G, C, es, hgt, hb2, htb, hzt, hbz, htbz, hoff, hsize,
        hoffs, hoffs_nat, hhh4, hhh30, hdm0, hlay, hld, hfit, htot30, hsrc30,
        hn30, hwt, hNwit, eN, psN, hsd, hs30, z0, z1, z2, z3)

# ---------------------------------------------------------------------------
# The whole joint table after the insert
# ---------------------------------------------------------------------------
#
# The target bucket is proved once, outside; every other bucket is carried by
# the dispatch above. The table is a function of the bucket index, so this is
# the shape a step has to rebuild.

def EI.nw_joint(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +tb: U32, +hh: U32, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    eqbk: EI.BucketOk(
      EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), c,
      g, tb, G, C, cur1),
    inv: EI.InvJ(m0, c, g, G, C, U32.to_nat(v)),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), hh) : U32},
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hhh4: {Nat.is_le(U32.to_nat(hh), 4n) == True{} : Bool},
    +hhh30: {U32.is_lt(hh, 1073741824) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hld: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  EI.InvJ(
    EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), c, g,
    G, C, cur1):
  +b2 => +hb2 =>
    +hbz : {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool} =
      EI.zf23_b(c, b2, hc, hb2)
    EI.nw_bkt(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2, cur1,
      tb, hh, G, C, Nat.cmp(U32.to_nat(b2), U32.to_nat(tb)), {==},
      inv(b2)(hb2), eqbk, es, hb2, htb, hzt, hbz, htbz, hoff, hsize, hoffs,
      hoffs_nat, hhh4, hhh30, hdm0, hlay, hld, hfit, htot30, hsrc30, hn30,
      hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3, hs_end, hcle,
      hcw)

def EI.wr_joint(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +tb: U32, +hh: U32, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    eqbk: EI.BucketOk(
      EI.vset4(WCP.WC.nwv(
          WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
          n, hint, 0), s, k1, k2, k3, k4), c, g, tb, G, C, cur1),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), hh) : U32},
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hhh4: {Nat.is_le(U32.to_nat(hh), 4n) == True{} : Bool},
    +hhh30: {U32.is_lt(hh, 1073741824) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hld: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WCP.WC.dst(c, g, 0))) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool}) ->
  EI.InvJ(
    EI.vset4(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
        hint, 0), s, k1, k2, k3, k4), c, g, G, C, cur1):
  +b2 => +hb2 =>
    +hbz : {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool} =
      EI.zf23_b(c, b2, hc, hb2)
    EI.wr_bkt(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2, cur1,
      tb, hh, G, C, Nat.cmp(U32.to_nat(b2), U32.to_nat(tb)), {==}, eqbk, es,
      hb2, htb, hzt, hbz, htbz, hoff, hsize, hoffs, hoffs_nat, hhh4, hhh30,
      hdm0, hlay, hld, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd,
      hs30, z0, z1, z2, z3)

# ---------------------------------------------------------------------------
# The witness word of the written slot
# ---------------------------------------------------------------------------
#
# The copy stores `inc` of the cursor it started from in its result cell, and
# the insert writes that word as the new slot's witness. Reading the run back
# from it lands on the copy's destination, so the increment has to stay below
# `2^30` like the sums the copy's destination is made of.

# `a <= d` and a run of `N > 0` cells and the hint cell after it inside a
# `2^30` bound give `a + 1 <= d + N`.
def EI.succ_le_add(+a: Nat, +d: Nat, +N: Nat,
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +had: {Nat.is_le(a, d) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n, a), Nat.add(d, N)) == True{} : Bool}:
  match N:
    case 0n:
      Empty.absurd({Nat.is_le(Nat.add(1n, a), Nat.add(d, 0n)) == True{} : Bool},
        Logic.Proof.false_ne_true(hNpos))
    case 1n+Np:
      +h20 : {Nat.is_le(Nat.add(1n, d),
                        Nat.add(1n, Nat.add(d, Np))) == True{} : Bool} =
        NatProof.Nat.is_le_add_l(d, Nat.add(d, Np), 1n,
          FT.FT.nat_le_add_l(d, Np))
      +e1 : {Nat.add(1n, Nat.add(d, Np)) == Nat.add(Nat.add(1n, d), Np)
             : Nat} =
        Equal.sym(Nat, Nat.add(Nat.add(1n, d), Np),
          Nat.add(1n, Nat.add(d, Np)),
          NatProof.NatPrf.add_assoc(1n, d, Np))
      +e2 : {Nat.add(Nat.add(1n, d), Np) == Nat.add(Nat.add(d, 1n), Np)
             : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(z, Np), Nat.add(1n, d),
          Nat.add(d, 1n), NatProof.NatPrf.add_comm(1n, d))
      +e3 : {Nat.add(Nat.add(d, 1n), Np) == Nat.add(d, 1n+Np) : Nat} =
        NatProof.NatPrf.add_assoc(d, 1n, Np)
      +h2 : {Nat.is_le(Nat.add(1n, d), Nat.add(d, 1n+Np)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(1n, d),
          Nat.add(1n, Nat.add(d, Np)), Nat.add(d, 1n+Np),
          Equal.trans(Nat, Nat.add(1n, Nat.add(d, Np)),
            Nat.add(Nat.add(1n, d), Np), Nat.add(d, 1n+Np), e1,
            Equal.trans(Nat, Nat.add(Nat.add(1n, d), Np),
              Nat.add(Nat.add(d, 1n), Np), Nat.add(d, 1n+Np), e2, e3)),
          h20)
      +h1 : {Nat.is_le(Nat.add(1n, a), Nat.add(1n, d)) == True{} : Bool} =
        NatProof.Nat.is_le_succ(a, d, had)
      NatProof.Nat.is_le_trans(Nat.add(1n, a), Nat.add(1n, d),
        Nat.add(d, 1n+Np), h1, h2)

def EI.inc_lt30(+v: U32, +d: U32, +N: Nat,
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hdv: {Nat.is_le(U32.to_nat(v), U32.to_nat(d)) == True{} : Bool},
    +hroom: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(d), N), 1n),
                      U32.to_nat(1073741824)) == True{} : Bool},
    +hv30: {U32.is_lt(v, 1073741824) == True{} : Bool}) ->
  {U32.is_lt(U32.inc(v), 1073741824) == True{} : Bool}:
  +hle1 : {Nat.is_le(Nat.add(1n, U32.to_nat(v)),
                     Nat.add(U32.to_nat(d), N)) == True{} : Bool} =
    EI.succ_le_add(U32.to_nat(v), U32.to_nat(d), N, hNpos, hdv)
  +hle2 : {Nat.is_le(Nat.add(1n, U32.to_nat(v)),
                     Nat.add(Nat.add(U32.to_nat(d), N), 1n)) == True{}
           : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(1n, U32.to_nat(v)),
      Nat.add(U32.to_nat(d), N), Nat.add(Nat.add(U32.to_nat(d), N), 1n),
      hle1, FT.FT.nat_le_add_l(Nat.add(U32.to_nat(d), N), 1n))
  +hlt : {Nat.is_lt(Nat.add(1n, U32.to_nat(v)),
                    U32.to_nat(1073741824)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(1n, U32.to_nat(v)),
      Nat.add(Nat.add(U32.to_nat(d), N), 1n), U32.to_nat(1073741824), hle2,
      hroom)
  +einc : {U32.to_nat(U32.inc(v)) == Nat.add(1n, U32.to_nat(v)) : Nat} =
    WCP.WC.inc_nat(v, hv30)
  +hlt2 : {Nat.is_lt(U32.to_nat(U32.inc(v)), U32.to_nat(1073741824))
           == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.inc(v)), U32.to_nat(1073741824)),
      Nat.is_lt(Nat.add(1n, U32.to_nat(v)), U32.to_nat(1073741824)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(1073741824)),
        U32.to_nat(U32.inc(v)), Nat.add(1n, U32.to_nat(v)), einc), hlt)
  Equal.trans(Bool, U32.is_lt(U32.inc(v), 1073741824),
    Nat.is_lt(U32.to_nat(U32.inc(v)), U32.to_nat(1073741824)), True{},
    FU.FU.u32_is_lt_nat(U32.inc(v), 1073741824), hlt2)

# ---------------------------------------------------------------------------
# The written slot as one joint claim
# ---------------------------------------------------------------------------
#
# The insert's four writes land in a bucket cell, and the copy's posts give the
# run the witness word names. This section takes that run and the packed cell's
# decoding and hands back the slot's joint claim, whose two halves `EI.JSlot`
# pairs under the slot's own nonzero witness.

# The joint claim from the two halves of the entry the insert wrote.
def EI.new_slot_j(+a: EV.EV.Tr, +s: U32, +woff: U32, +wsz: U32, +cur1: Nat,
    +run: U32, +wo: U32, +n: U32, +N: Nat, +ret: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>, +ids: +List<U32>,
    +S: +List<+List<Nat>>,
    +hnp: {EP.EP.pk_n(EV.EV.vget(a, U32.add(s, 2))) == U32.to_nat(n) : Nat},
    +hvp: {EP.EP.pk_val(EV.EV.vget(a, U32.add(s, 2)))
           == U32.to_nat(U32.and(ret, 262143)) : Nat},
    +pw: {EV.EV.vget(a, U32.add(s, 3)) == wo : U32},
    +pr: {EP.EP.run_off(woff, wo) == run : U32},
    cp: EP.EP.CellsFrom(a, run, 0n, ids),
    +hl: {List.length(&2, U32, ids) == U32.to_nat(n) : Nat},
    +hd: {EP.EP.decode(C, ids) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    hb: FG.FG.LB(G, S, U32.to_nat(U32.and(ret, 262143))),
    +eN: {U32.to_nat(n) == N : Nat},
    +hrun: {Nat.add(Nat.add(U32.to_nat(run), N), 1n)
            == Nat.add(U32.to_nat(woff), cur1) : Nat},
    +hlow: {Nat.is_le(U32.to_nat(woff), U32.to_nat(run)) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(wsz)) == True{} : Bool}) ->
  EI.JSlot(a, s, woff, wsz, cur1, G, C):
  EI.new_jslot(a, s, woff, wsz, cur1, G, C,
    EI.new_pair(a, s, woff, wsz, cur1, run, wo, n, N, ret, G, C, ids, S, hnp,
      hvp, pw, pr, cp, hl, hd, hb, eN, hrun, hlow, hcw))

# The decoded packed cell and the named run, read from the written cells. The
# two key words play no part, so only the packed and witness cells are read.
def EI.nw_new_jslot(+d: Nat, +c: U32, +g: U32, +mv: EV.EV.Tr, +hdmv: EV.EV.TDepth(d, mv), +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +ret: U32, +beta: U32, +cur1: Nat,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +ids: +List<U32>, +S: +List<+List<Nat>>,
    cp: EP.EP.CellsFrom(
      EI.vset4(mv, s, k1, k2, k3, k4),
      WCP.WC.dst(c, g, v), 0n, ids),
    +hl: {List.length(&2, U32, ids) == U32.to_nat(n) : Nat},
    +hd: {EP.EP.decode(C, ids) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    hb: FG.FG.LB(G, S, U32.to_nat(U32.and(ret, 262143))),
    +hn: {U32.is_lt(n, 8192) == True{} : Bool},
    +hk3: {k3 == E.pack_val(ret, beta, n) : U32},
    +hk4: {k4 == U32.inc(v) : U32},
    +eN: {U32.to_nat(n) == N : Nat},
    +eD: {U32.to_nat(WCP.WC.dst(c, g, v))
         == Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(v)) : Nat},
    +hrun: {Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n)
            == Nat.add(U32.to_nat(Geo.off_wit(c, g)), cur1) : Nat},
    +ho: {U32.is_lt(Geo.off_wit(c, g), 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hvi30: {U32.is_lt(U32.inc(v), 1073741824) == True{} : Bool},
    +hsd: {U32.is_lt(U32.add(Geo.off_wit(c, g), v), 1073741824) == True{}
           : Bool},
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  EI.JSlot(EI.vset4(mv, s, k1, k2, k3, k4),
    s, Geo.off_wit(c, g), Geo.wit_size(c), cur1, G, C):
  +hd1 : EV.EV.TDepth(d, EI.vset1(mv, s, k1)) =
    EV.EV.tdepth_vset(d, mv, s, k1, hdmv)
  +hd2 : EV.EV.TDepth(d, EI.vset2(mv, s, k1, k2)) =
    EV.EV.tdepth_vset(d, EI.vset1(mv, s, k1), U32.add(s, 1), k2, hd1)
  +hd3 : EV.EV.TDepth(d, EI.vset3(mv, s, k1, k2, k3)) =
    EV.EV.tdepth_vset(d, EI.vset2(mv, s, k1, k2), U32.add(s, 2), k3, hd2)
  +hn2 : {EP.EP.pk_n(EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4),
              U32.add(s, 2))) == U32.to_nat(n) : Nat} =
    Equal.trans(Nat,
      EP.EP.pk_n(EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4),
        U32.add(s, 2))),
      EP.EP.pk_n(k3), U32.to_nat(n),
      Equal.cong(U32, Nat, z => EP.EP.pk_n(z),
        EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4), U32.add(s, 2)), k3,
        EI.vset4_at2(d, mv, s, k1, k2, k3, k4, hdmv, hlt, hs30, z2, z3)),
      Equal.trans(Nat, EP.EP.pk_n(k3), EP.EP.pk_n(E.pack_val(ret, beta, n)),
        U32.to_nat(n),
        Equal.cong(U32, Nat, z => EP.EP.pk_n(z), k3, E.pack_val(ret, beta, n),
          hk3),
        EI.pk_n_pack(ret, beta, n, hn)))
  +hnp2 : {EP.EP.pk_n(EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4),
               U32.add(s, 2))) == N : Nat} =
    Equal.trans(Nat,
      EP.EP.pk_n(EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4),
        U32.add(s, 2))),
      U32.to_nat(n), N, hn2, eN)
  +hv2 : {EP.EP.pk_val(EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4),
               U32.add(s, 2)))
          == U32.to_nat(U32.and(ret, 262143)) : Nat} =
    Equal.trans(Nat,
      EP.EP.pk_val(EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4),
        U32.add(s, 2))),
      EP.EP.pk_val(k3), U32.to_nat(U32.and(ret, 262143)),
      Equal.cong(U32, Nat, z => EP.EP.pk_val(z),
        EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4), U32.add(s, 2)), k3,
        EI.vset4_at2(d, mv, s, k1, k2, k3, k4, hdmv, hlt, hs30, z2, z3)),
      Equal.trans(Nat, EP.EP.pk_val(k3),
        EP.EP.pk_val(E.pack_val(ret, beta, n)),
        U32.to_nat(U32.and(ret, 262143)),
        Equal.cong(U32, Nat, z => EP.EP.pk_val(z), k3,
          E.pack_val(ret, beta, n), hk3),
        EI.pk_val_pack_low(ret, beta, n)))
  +pw2 : {EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4), U32.add(s, 3)) == k4
          : U32} =
    EI.vset4_at3(d, mv, s, k1, k2, k3, k4, hdmv, hlt)
  +pr2 : {EP.EP.run_off(Geo.off_wit(c, g), k4) == WCP.WC.dst(c, g, v) : U32} =
    Equal.trans(U32, EP.EP.run_off(Geo.off_wit(c, g), k4),
      EP.EP.run_off(Geo.off_wit(c, g), U32.inc(v)), WCP.WC.dst(c, g, v),
      Equal.cong(U32, U32, z => EP.EP.run_off(Geo.off_wit(c, g), z), k4,
        U32.inc(v), hk4),
      EI.run_off_inc(c, g, v, ho, hcur30, hvi30, hsd))
  +hlow : {Nat.is_le(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(WCP.WC.dst(c, g, v))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(U32.to_nat(Geo.off_wit(c, g)),
      Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(v)),
      U32.to_nat(WCP.WC.dst(c, g, v)),
      Equal.sym(Nat, U32.to_nat(WCP.WC.dst(c, g, v)),
        Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(v)), eD),
      FT.FT.nat_le_add_l(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(v)))
  EI.new_slot_j(EI.vset4(mv, s, k1, k2, k3, k4), s, Geo.off_wit(c, g),
    Geo.wit_size(c), cur1, WCP.WC.dst(c, g, v), k4, n, N, ret, G, C, ids, S,
    hn2, hv2, pw2, pr2, cp, hl, hd, hb, eN, hrun, hlow, hcw)

# ---------------------------------------------------------------------------
# The witness half of the new table
# ---------------------------------------------------------------------------
#
# `EI.Inv` is a pair of two claims over every bucket, and a claim over every
# bucket is a function value, which is linear: one value of the joint form
# `EI.InvJ` yields one of the two halves, not both. So the witness half is
# rebuilt from the old witness half, which is a value of its own in the old
# invariant, and the whole table is rebuilt the same way the joint table is:
# one slot at a time.
#
# A slot the insert left alone keeps its run: the two cells the run bound reads
# are unchanged, and the cursor only grew. In a wrapping copy the clear zeroed
# every table cell, so no old slot has a run left.

# A slot the insert did not touch keeps its run below the new cursor.
def EI.nw_wb_slot(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +s0: U32, +cur1: Nat,
    ws: EI.WitSlot(m0, s0, Geo.off_wit(c, g), Geo.wit_size(c), U32.to_nat(v)),
    +hside: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
        Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{} : Bool},
    +hx3: {Nat.is_lt(U32.to_nat(U32.add(s0, 3)),
                     Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                       U32.to_nat(Geo.tt_size(c)))) == True{} : Bool},
    +hs030: {U32.is_lt(s0, 1073741824) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  EI.WitSlot(
    EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), s0,
    Geo.off_wit(c, g), Geo.wit_size(c), cur1):
  +hyt2 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 2)), U32.to_nat(s))) == True{} : Bool} =
    EI.side2(s, s0, hs030, hside)
  +hyt3 : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 3))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{} : Bool} =
    EI.side3(s, s0, hs030, hside)
  +hx2 : {Nat.is_lt(U32.to_nat(U32.add(s0, 2)),
                    Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                      U32.to_nat(Geo.tt_size(c)))) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(U32.to_nat(U32.add(s0, 2)),
      U32.to_nat(U32.add(s0, 3)),
      Nat.add(U32.to_nat(Geo.off_tt(c, g)), U32.to_nat(Geo.tt_size(c))),
      EI.add2_3(s0, hs030), hx3)
  EI.witslot_keep(m0,
    EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), s0,
    Geo.off_wit(c, g), Geo.wit_size(c), U32.to_nat(v), cur1, ws,
    EI.nw_cell_off(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
      U32.add(s0, 2), hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30,
      hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3, hx2, hyt2),
    EI.nw_cell_off(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
      U32.add(s0, 3), hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30,
      hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3, hx3, hyt3),
    hcle, hcw)

# A slot of the old table after a wrapping copy: its witness cell is zero.
def EI.wr_wb_slot(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +s0: U32, +cur1: Nat,
    +hside: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 2))),
        Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{} : Bool},
    +hy1: {Nat.is_le(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(U32.add(s0, 3))) == True{} : Bool},
    +hy2: {Nat.is_lt(U32.to_nat(U32.add(s0, 3)),
                     Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                       U32.to_nat(Geo.tt_size(c)))) == True{} : Bool},
    +zy: {Arr.Arr.u32_zero_from(d, U32.add(s0, 3)) == True{} : Bool},
    +hs030: {U32.is_lt(s0, 1073741824) == True{} : Bool},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(WCP.WC.dst(c, g, 0))) == True{}
           : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool}) ->
  EI.WitSlot(
    EI.vset4(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
        n, hint, 0), s, k1, k2, k3, k4), s0, Geo.off_wit(c, g),
    Geo.wit_size(c), cur1):
  +hyt : {Bool.or(
      Nat.is_lt(Nat.add(U32.to_nat(s), 3n), U32.to_nat(U32.add(s0, 3))),
      Nat.is_lt(U32.to_nat(U32.add(s0, 3)), U32.to_nat(s))) == True{} : Bool} =
    EI.side3(s, s0, hs030, hside)
  EI.witslot_zero(
    EI.vset4(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
        n, hint, 0), s, k1, k2, k3, k4), s0, Geo.off_wit(c, g),
    Geo.wit_size(c), cur1,
    EI.wr_cell_zero(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
      U32.add(s0, 3), hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit,
      eN, WCP.WC.pd_wrap(d, c, g, N, hlay, hfit, hNwit), psN, hsd, hy1, hy2,
      hs30, z0, z1, z2, z3, zy, hyt))

# A slot's run carried to another name of the same slot.
def EI.wslot_at(+a: EV.EV.Tr, +s1: U32, +s2: U32, +woff: U32, +wsz: U32,
    +cur: Nat, e: {s1 == s2 : U32}, w: EI.WitSlot(a, s1, woff, wsz, cur)) ->
  EI.WitSlot(a, s2, woff, wsz, cur):
  %e : EI.WitSlot(a, _, woff, wsz, cur)
  w


# One bucket's witness half after a no-wrap copy, with the second slot written:
# a bucket below or above the target's bucket keeps both slots' runs, and the
# target's own bucket keeps the first slot's run.
# One bucket's witness half after a no-wrap copy, with the second slot written:
# a bucket below or above the target's bucket keeps both slots' runs, and the
# target's own bucket keeps the first slot's run.
def EI.nw_wb_hi(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +b2: U32, +cur1: Nat,
    +tb: U32,
    oc: Cmp, +eoc: {oc == Nat.cmp(U32.to_nat(b2), U32.to_nat(tb)) : Cmp},
    wb: EI.WitSlot(m0, EP.EP.bucket(c, g, b2), Geo.off_wit(c, g),
        Geo.wit_size(c), U32.to_nat(v))
      & EI.WitSlot(m0, U32.add(EP.EP.bucket(c, g, b2), 4), Geo.off_wit(c, g),
          Geo.wit_size(c), U32.to_nat(v)),
    jw: EI.WitSlot(
      EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
      U32.add(EP.EP.bucket(c, g, tb), 4), Geo.off_wit(c, g), Geo.wit_size(c),
      cur1),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), 4) : U32},
    +hb2: {U32.is_lt(b2, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  (EI.WitSlot(
     EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
     EP.EP.bucket(c, g, b2), Geo.off_wit(c, g), Geo.wit_size(c), cur1)
   & EI.WitSlot(
     EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
     U32.add(EP.EP.bucket(c, g, b2), 4), Geo.off_wit(c, g), Geo.wit_size(c),
     cur1)):
  match oc:
    case LT{}:
      (w0, w4) = wb
      +hcmp : {Nat.is_lt(U32.to_nat(b2), U32.to_nat(tb)) == True{} : Bool} =
        EI.lt_of_cmp_is_lt(U32.to_nat(b2), U32.to_nat(tb), oc, eoc, {==})
      +send : Nat = Nat.add(U32.to_nat(Geo.off_tt(c, g)),
        U32.to_nat(Geo.tt_size(c)))
      +n0 : {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3))
             == U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)) : Nat} =
        Equal.cong(U32, Nat, U32.to_nat,
          U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3),
          U32.add(EP.EP.bucket(c, g, b2), 3),
          EI.add0_l(EP.EP.bucket(c, g, b2), 3))
      (EI.nw_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         EP.EP.bucket(c, g, b2), cur1, w0,
         EI.side_below(s, EP.EP.bucket(c, g, b2),
           EI.lt_cong_l(
             U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
             U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)),
             U32.to_nat(s), n0,
             EI.ord_below(c, g, b2, 0, tb, 4, s, es, hcmp, hb2, htb, hzt, hbz,
               htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==}))),
         EI.lt_cong_l(
           U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
           U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), send, n0,
           EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat)),
         EI.ult_cong(U32.add(EP.EP.bucket(c, g, b2), 0),
           EP.EP.bucket(c, g, b2), EI.u32_add_zero(EP.EP.bucket(c, g, b2)),
           EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize,
             hoffs, hoffs_nat)),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
         pdN, psN, hs30, z0, z1, z2, z3, hcle, hcw),
       EI.nw_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         U32.add(EP.EP.bucket(c, g, b2), 4), cur1, w4,
         EI.side_below(s, U32.add(EP.EP.bucket(c, g, b2), 4),
           EI.ord_below(c, g, b2, 4, tb, 4, s, es, hcmp, hb2, htb, hzt, hbz,
             htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==})),
         EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
           hoffs_nat),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
         pdN, psN, hs30, z0, z1, z2, z3, hcle, hcw))
    case EQ{}:
      (w0, w4) = wb
      +e : {tb == b2 : U32} =
        Equal.sym(U32, b2, tb, EI.u32_eq_of_cmp_eq(b2, tb, oc, eoc, {==}))
      +etn : {U32.to_nat(tb) == U32.to_nat(b2) : Nat} =
        Equal.cong(U32, Nat, U32.to_nat, tb, b2, e)
      +ebt : {EI.dbln(3n, U32.to_nat(b2)) == EI.dbln(3n, U32.to_nat(tb)) : Nat} =
        Equal.sym(Nat, EI.dbln(3n, U32.to_nat(tb)),
          EI.dbln(3n, U32.to_nat(b2)),
          Equal.cong(Nat, Nat, z => EI.dbln(3n, z), U32.to_nat(tb),
            U32.to_nat(b2), etn))
      +send : Nat = Nat.add(U32.to_nat(Geo.off_tt(c, g)),
        U32.to_nat(Geo.tt_size(c)))
      +n0 : {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3))
             == U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)) : Nat} =
        Equal.cong(U32, Nat, U32.to_nat,
          U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3),
          U32.add(EP.EP.bucket(c, g, b2), 3),
          EI.add0_l(EP.EP.bucket(c, g, b2), 3))
      (EI.nw_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         EP.EP.bucket(c, g, b2), cur1, w0,
         EI.side_below(s, EP.EP.bucket(c, g, b2),
           EI.ord_sib_hi(c, g, b2, tb, s, es, ebt, hb2, htb, hzt, hbz, htbz,
             hoff, hsize, hoffs, hoffs_nat)),
         EI.lt_cong_l(
           U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
           U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), send, n0,
           EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat)),
         EI.ult_cong(U32.add(EP.EP.bucket(c, g, b2), 0),
           EP.EP.bucket(c, g, b2), EI.u32_add_zero(EP.EP.bucket(c, g, b2)),
           EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize,
             hoffs, hoffs_nat)),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
         pdN, psN, hs30, z0, z1, z2, z3, hcle, hcw),
       EI.wslot_at(
         EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
         U32.add(EP.EP.bucket(c, g, tb), 4), U32.add(EP.EP.bucket(c, g, b2), 4),
         Geo.off_wit(c, g), Geo.wit_size(c), cur1,
         Equal.cong(U32, U32, z => U32.add(EP.EP.bucket(c, g, z), 4), tb, b2,
           e), jw))
    case GT{}:
      (w0, w4) = wb
      +hcmp : {Nat.is_lt(U32.to_nat(tb), U32.to_nat(b2)) == True{} : Bool} =
        EI.lt_swap_of_cmp_is_gt(U32.to_nat(b2), U32.to_nat(tb), oc, eoc, {==})
      +send : Nat = Nat.add(U32.to_nat(Geo.off_tt(c, g)),
        U32.to_nat(Geo.tt_size(c)))
      +n0 : {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3))
             == U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)) : Nat} =
        Equal.cong(U32, Nat, U32.to_nat,
          U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3),
          U32.add(EP.EP.bucket(c, g, b2), 3),
          EI.add0_l(EP.EP.bucket(c, g, b2), 3))
      (EI.nw_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         EP.EP.bucket(c, g, b2), cur1, w0,
         EI.side_above(s, EP.EP.bucket(c, g, b2),
           EI.lt_cong_r(Nat.add(U32.to_nat(s), 3n),
             U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 2)),
             U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 2)),
             Equal.cong(U32, Nat, U32.to_nat,
               U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 2),
               U32.add(EP.EP.bucket(c, g, b2), 2),
               EI.add0_l(EP.EP.bucket(c, g, b2), 2)),
             EI.ord_above(c, g, b2, 0, tb, 4, s, es, 2, hcmp, hb2, htb, hzt,
               hbz, htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==},
               {==}, {==}))),
         EI.lt_cong_l(
           U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
           U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), send, n0,
           EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat)),
         EI.ult_cong(U32.add(EP.EP.bucket(c, g, b2), 0),
           EP.EP.bucket(c, g, b2), EI.u32_add_zero(EP.EP.bucket(c, g, b2)),
           EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize,
             hoffs, hoffs_nat)),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
         pdN, psN, hs30, z0, z1, z2, z3, hcle, hcw),
       EI.nw_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         U32.add(EP.EP.bucket(c, g, b2), 4), cur1, w4,
         EI.side_above(s, U32.add(EP.EP.bucket(c, g, b2), 4),
           EI.ord_above(c, g, b2, 4, tb, 4, s, es, 2, hcmp, hb2, htb, hzt, hbz,
             htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==}, {==},
             {==})),
         EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
           hoffs_nat),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
         pdN, psN, hs30, z0, z1, z2, z3, hcle, hcw))

# The same with the first slot written: the second slot is the one that keeps its
# run.
def EI.nw_wb_lo(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +b2: U32, +cur1: Nat,
    +tb: U32,
    oc: Cmp, +eoc: {oc == Nat.cmp(U32.to_nat(b2), U32.to_nat(tb)) : Cmp},
    wb: EI.WitSlot(m0, EP.EP.bucket(c, g, b2), Geo.off_wit(c, g),
        Geo.wit_size(c), U32.to_nat(v))
      & EI.WitSlot(m0, U32.add(EP.EP.bucket(c, g, b2), 4), Geo.off_wit(c, g),
          Geo.wit_size(c), U32.to_nat(v)),
    jw: EI.WitSlot(
      EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
      EP.EP.bucket(c, g, tb), Geo.off_wit(c, g), Geo.wit_size(c), cur1),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), 0) : U32},
    +hb2: {U32.is_lt(b2, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  (EI.WitSlot(
     EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
     EP.EP.bucket(c, g, b2), Geo.off_wit(c, g), Geo.wit_size(c), cur1)
   & EI.WitSlot(
     EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
     U32.add(EP.EP.bucket(c, g, b2), 4), Geo.off_wit(c, g), Geo.wit_size(c),
     cur1)):
  match oc:
    case LT{}:
      (w0, w4) = wb
      +hcmp : {Nat.is_lt(U32.to_nat(b2), U32.to_nat(tb)) == True{} : Bool} =
        EI.lt_of_cmp_is_lt(U32.to_nat(b2), U32.to_nat(tb), oc, eoc, {==})
      +send : Nat = Nat.add(U32.to_nat(Geo.off_tt(c, g)),
        U32.to_nat(Geo.tt_size(c)))
      +n0 : {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3))
             == U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)) : Nat} =
        Equal.cong(U32, Nat, U32.to_nat,
          U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3),
          U32.add(EP.EP.bucket(c, g, b2), 3),
          EI.add0_l(EP.EP.bucket(c, g, b2), 3))
      (EI.nw_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         EP.EP.bucket(c, g, b2), cur1, w0,
         EI.side_below(s, EP.EP.bucket(c, g, b2),
           EI.lt_cong_l(
             U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
             U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)),
             U32.to_nat(s), n0,
             EI.ord_below(c, g, b2, 0, tb, 0, s, es, hcmp, hb2, htb, hzt, hbz,
               htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==}))),
         EI.lt_cong_l(
           U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
           U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), send, n0,
           EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat)),
         EI.ult_cong(U32.add(EP.EP.bucket(c, g, b2), 0),
           EP.EP.bucket(c, g, b2), EI.u32_add_zero(EP.EP.bucket(c, g, b2)),
           EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize,
             hoffs, hoffs_nat)),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
         pdN, psN, hs30, z0, z1, z2, z3, hcle, hcw),
       EI.nw_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         U32.add(EP.EP.bucket(c, g, b2), 4), cur1, w4,
         EI.side_below(s, U32.add(EP.EP.bucket(c, g, b2), 4),
           EI.ord_below(c, g, b2, 4, tb, 0, s, es, hcmp, hb2, htb, hzt, hbz,
             htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==})),
         EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
           hoffs_nat),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
         pdN, psN, hs30, z0, z1, z2, z3, hcle, hcw))
    case EQ{}:
      (w0, w4) = wb
      +e : {tb == b2 : U32} =
        Equal.sym(U32, b2, tb, EI.u32_eq_of_cmp_eq(b2, tb, oc, eoc, {==}))
      +etn : {U32.to_nat(tb) == U32.to_nat(b2) : Nat} =
        Equal.cong(U32, Nat, U32.to_nat, tb, b2, e)
      +ebt : {EI.dbln(3n, U32.to_nat(b2)) == EI.dbln(3n, U32.to_nat(tb)) : Nat} =
        Equal.sym(Nat, EI.dbln(3n, U32.to_nat(tb)),
          EI.dbln(3n, U32.to_nat(b2)),
          Equal.cong(Nat, Nat, z => EI.dbln(3n, z), U32.to_nat(tb),
            U32.to_nat(b2), etn))
      (EI.wslot_at(
         EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
         EP.EP.bucket(c, g, tb), EP.EP.bucket(c, g, b2), Geo.off_wit(c, g),
         Geo.wit_size(c), cur1,
         Equal.cong(U32, U32, z => EP.EP.bucket(c, g, z), tb, b2, e), jw),
       EI.nw_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         U32.add(EP.EP.bucket(c, g, b2), 4), cur1, w4,
         EI.side_above(s, U32.add(EP.EP.bucket(c, g, b2), 4),
           EI.ord_sib_lo(c, g, b2, tb, s, 2, es, ebt, hb2, htb, hzt, hbz, htbz,
             hoff, hsize, hoffs, hoffs_nat, {==}, {==})),
         EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
           hoffs_nat),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
         pdN, psN, hs30, z0, z1, z2, z3, hcle, hcw))
    case GT{}:
      (w0, w4) = wb
      +hcmp : {Nat.is_lt(U32.to_nat(tb), U32.to_nat(b2)) == True{} : Bool} =
        EI.lt_swap_of_cmp_is_gt(U32.to_nat(b2), U32.to_nat(tb), oc, eoc, {==})
      +send : Nat = Nat.add(U32.to_nat(Geo.off_tt(c, g)),
        U32.to_nat(Geo.tt_size(c)))
      +n0 : {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3))
             == U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)) : Nat} =
        Equal.cong(U32, Nat, U32.to_nat,
          U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3),
          U32.add(EP.EP.bucket(c, g, b2), 3),
          EI.add0_l(EP.EP.bucket(c, g, b2), 3))
      (EI.nw_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         EP.EP.bucket(c, g, b2), cur1, w0,
         EI.side_above(s, EP.EP.bucket(c, g, b2),
           EI.lt_cong_r(Nat.add(U32.to_nat(s), 3n),
             U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 2)),
             U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 2)),
             Equal.cong(U32, Nat, U32.to_nat,
               U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 2),
               U32.add(EP.EP.bucket(c, g, b2), 2),
               EI.add0_l(EP.EP.bucket(c, g, b2), 2)),
             EI.ord_above(c, g, b2, 0, tb, 0, s, es, 2, hcmp, hb2, htb, hzt,
               hbz, htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==},
               {==}, {==}))),
         EI.lt_cong_l(
           U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
           U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), send, n0,
           EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat)),
         EI.ult_cong(U32.add(EP.EP.bucket(c, g, b2), 0),
           EP.EP.bucket(c, g, b2), EI.u32_add_zero(EP.EP.bucket(c, g, b2)),
           EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize,
             hoffs, hoffs_nat)),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
         pdN, psN, hs30, z0, z1, z2, z3, hcle, hcw),
       EI.nw_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         U32.add(EP.EP.bucket(c, g, b2), 4), cur1, w4,
         EI.side_above(s, U32.add(EP.EP.bucket(c, g, b2), 4),
           EI.ord_above(c, g, b2, 4, tb, 0, s, es, 2, hcmp, hb2, htb, hzt, hbz,
             htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==}, {==},
             {==})),
         EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
           hoffs_nat),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
         pdN, psN, hs30, z0, z1, z2, z3, hcle, hcw))

# The witness half of the whole table after a no-wrap copy: every bucket hands
# its two slots to the bucket step above, the target's own bucket included.
def EI.nw_wbt_hi(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +tb: U32, +cur1: Nat,
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool},
    wbm: EI.WitBelow(m0, c, g, U32.to_nat(v)),
    jw: EI.WitSlot(
      EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
      U32.add(EP.EP.bucket(c, g, tb), 4), Geo.off_wit(c, g), Geo.wit_size(c),
      cur1),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), 4) : U32}) ->
  EI.WitBelow(
    EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), c, g,
    cur1):
  +b2 => +hb2 =>
    +hbz : {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool} =
      EI.zf23_b(c, b2, hc, hb2)
    EI.nw_wb_hi(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2, cur1,
      tb, Nat.cmp(U32.to_nat(b2), U32.to_nat(tb)), {==}, wbm(b2)(hb2), jw, es,
      hb2, htb, hzt, hbz, htbz, hoff, hsize, hoffs, hoffs_nat, hdm0, hlay, hlt,
      hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0,
      z1, z2, z3, hs_end, hcle, hcw)

# The same with the first slot written.
def EI.nw_wbt_lo(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +tb: U32, +cur1: Nat,
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool},
    wbm: EI.WitBelow(m0, c, g, U32.to_nat(v)),
    jw: EI.WitSlot(
      EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
      EP.EP.bucket(c, g, tb), Geo.off_wit(c, g), Geo.wit_size(c), cur1),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), 0) : U32}) ->
  EI.WitBelow(
    EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), c, g,
    cur1):
  +b2 => +hb2 =>
    +hbz : {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool} =
      EI.zf23_b(c, b2, hc, hb2)
    EI.nw_wb_lo(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2, cur1,
      tb, Nat.cmp(U32.to_nat(b2), U32.to_nat(tb)), {==}, wbm(b2)(hb2), jw, es,
      hb2, htb, hzt, hbz, htbz, hoff, hsize, hoffs, hoffs_nat, hdm0, hlay, hlt,
      hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0,
      z1, z2, z3, hs_end, hcle, hcw)

# One bucket's witness half after a wrapping copy, with the second slot written:
# the clear zeroed every table cell, so only the written slot has a run left.
def EI.wr_wb_hi(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +b2: U32, +cur1: Nat,
    +tb: U32,
    oc: Cmp, +eoc: {oc == Nat.cmp(U32.to_nat(b2), U32.to_nat(tb)) : Cmp},
    jw: EI.WitSlot(
      EI.vset4(WCP.WC.nwv(
          WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
          n, hint, 0), s, k1, k2, k3, k4),
      U32.add(EP.EP.bucket(c, g, tb), 4), Geo.off_wit(c, g), Geo.wit_size(c),
      cur1),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), 4) : U32},
    +hb2: {U32.is_lt(b2, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(WCP.WC.dst(c, g, 0))) == True{}
           : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool}) ->
  (EI.WitSlot(
     EI.vset4(WCP.WC.nwv(
         WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
         n, hint, 0), s, k1, k2, k3, k4),
     EP.EP.bucket(c, g, b2), Geo.off_wit(c, g), Geo.wit_size(c), cur1)
   & EI.WitSlot(
     EI.vset4(WCP.WC.nwv(
         WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
         n, hint, 0), s, k1, k2, k3, k4),
     U32.add(EP.EP.bucket(c, g, b2), 4), Geo.off_wit(c, g), Geo.wit_size(c),
     cur1)):
  match oc:
    case LT{}:
      +hcmp : {Nat.is_lt(U32.to_nat(b2), U32.to_nat(tb)) == True{} : Bool} =
        EI.lt_of_cmp_is_lt(U32.to_nat(b2), U32.to_nat(tb), oc, eoc, {==})
      +send : Nat = Nat.add(U32.to_nat(Geo.off_tt(c, g)),
        U32.to_nat(Geo.tt_size(c)))
      +n0 : {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3))
             == U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)) : Nat} =
        Equal.cong(U32, Nat, U32.to_nat,
          U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3),
          U32.add(EP.EP.bucket(c, g, b2), 3),
          EI.add0_l(EP.EP.bucket(c, g, b2), 3))
      +hy2 : {Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), send)
              == True{} : Bool} =
        EI.lt_cong_l(
          U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
          U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), send, n0,
          EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
            hoff, hsize, hoffs, hoffs_nat))
      (EI.wr_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         EP.EP.bucket(c, g, b2), cur1,
         EI.side_below(s, EP.EP.bucket(c, g, b2),
           EI.lt_cong_l(
             U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
             U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)),
             U32.to_nat(s), n0,
             EI.ord_below(c, g, b2, 0, tb, 4, s, es, hcmp, hb2, htb, hzt, hbz,
               htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==}))),
         EI.le_cong_r(U32.to_nat(Geo.off_tt(c, g)),
           U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
           U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), n0,
           EI.cell_ge(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat)),
         hy2,
         EI.tbl_zf(d, c, g, U32.add(EP.EP.bucket(c, g, b2), 3), hlay, hfit,
           hwt, hy2),
         EI.ult_cong(U32.add(EP.EP.bucket(c, g, b2), 0),
           EP.EP.bucket(c, g, b2), EI.u32_add_zero(EP.EP.bucket(c, g, b2)),
           EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize,
             hoffs, hoffs_nat)),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd,
         hs30, z0, z1, z2, z3),
       EI.wr_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         U32.add(EP.EP.bucket(c, g, b2), 4), cur1,
         EI.side_below(s, U32.add(EP.EP.bucket(c, g, b2), 4),
           EI.ord_below(c, g, b2, 4, tb, 4, s, es, hcmp, hb2, htb, hzt, hbz,
             htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==})),
         EI.cell_ge(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.tbl_zf(d, c, g, U32.add(U32.add(EP.EP.bucket(c, g, b2), 4), 3),
           hlay, hfit, hwt,
           EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat)),
         EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
           hoffs_nat),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd,
         hs30, z0, z1, z2, z3))
    case EQ{}:
      +e : {tb == b2 : U32} =
        Equal.sym(U32, b2, tb, EI.u32_eq_of_cmp_eq(b2, tb, oc, eoc, {==}))
      +etn : {U32.to_nat(tb) == U32.to_nat(b2) : Nat} =
        Equal.cong(U32, Nat, U32.to_nat, tb, b2, e)
      +ebt : {EI.dbln(3n, U32.to_nat(b2)) == EI.dbln(3n, U32.to_nat(tb)) : Nat} =
        Equal.sym(Nat, EI.dbln(3n, U32.to_nat(tb)),
          EI.dbln(3n, U32.to_nat(b2)),
          Equal.cong(Nat, Nat, z => EI.dbln(3n, z), U32.to_nat(tb),
            U32.to_nat(b2), etn))
      +send : Nat = Nat.add(U32.to_nat(Geo.off_tt(c, g)),
        U32.to_nat(Geo.tt_size(c)))
      +n0 : {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3))
             == U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)) : Nat} =
        Equal.cong(U32, Nat, U32.to_nat,
          U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3),
          U32.add(EP.EP.bucket(c, g, b2), 3),
          EI.add0_l(EP.EP.bucket(c, g, b2), 3))
      +hy2 : {Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), send)
              == True{} : Bool} =
        EI.lt_cong_l(
          U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
          U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), send, n0,
          EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
            hoff, hsize, hoffs, hoffs_nat))
      (EI.wr_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         EP.EP.bucket(c, g, b2), cur1,
         EI.side_below(s, EP.EP.bucket(c, g, b2),
           EI.ord_sib_hi(c, g, b2, tb, s, es, ebt, hb2, htb, hzt, hbz, htbz,
             hoff, hsize, hoffs, hoffs_nat)),
         EI.le_cong_r(U32.to_nat(Geo.off_tt(c, g)),
           U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
           U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), n0,
           EI.cell_ge(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat)),
         hy2,
         EI.tbl_zf(d, c, g, U32.add(EP.EP.bucket(c, g, b2), 3), hlay, hfit,
           hwt, hy2),
         EI.ult_cong(U32.add(EP.EP.bucket(c, g, b2), 0),
           EP.EP.bucket(c, g, b2), EI.u32_add_zero(EP.EP.bucket(c, g, b2)),
           EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize,
             hoffs, hoffs_nat)),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd,
         hs30, z0, z1, z2, z3),
       EI.wslot_at(
         EI.vset4(WCP.WC.nwv(
             WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c,
             g, n, hint, 0), s, k1, k2, k3, k4),
         U32.add(EP.EP.bucket(c, g, tb), 4), U32.add(EP.EP.bucket(c, g, b2), 4),
         Geo.off_wit(c, g), Geo.wit_size(c), cur1,
         Equal.cong(U32, U32, z => U32.add(EP.EP.bucket(c, g, z), 4), tb, b2,
           e), jw))
    case GT{}:
      +hcmp : {Nat.is_lt(U32.to_nat(tb), U32.to_nat(b2)) == True{} : Bool} =
        EI.lt_swap_of_cmp_is_gt(U32.to_nat(b2), U32.to_nat(tb), oc, eoc, {==})
      +send : Nat = Nat.add(U32.to_nat(Geo.off_tt(c, g)),
        U32.to_nat(Geo.tt_size(c)))
      +n0 : {U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3))
             == U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)) : Nat} =
        Equal.cong(U32, Nat, U32.to_nat,
          U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3),
          U32.add(EP.EP.bucket(c, g, b2), 3),
          EI.add0_l(EP.EP.bucket(c, g, b2), 3))
      +hy2 : {Nat.is_lt(U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), send)
              == True{} : Bool} =
        EI.lt_cong_l(
          U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
          U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), send, n0,
          EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
            hoff, hsize, hoffs, hoffs_nat))
      (EI.wr_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         EP.EP.bucket(c, g, b2), cur1,
         EI.side_above(s, EP.EP.bucket(c, g, b2),
           EI.lt_cong_r(Nat.add(U32.to_nat(s), 3n),
             U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 2)),
             U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 2)),
             Equal.cong(U32, Nat, U32.to_nat,
               U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 2),
               U32.add(EP.EP.bucket(c, g, b2), 2),
               EI.add0_l(EP.EP.bucket(c, g, b2), 2)),
             EI.ord_above(c, g, b2, 0, tb, 4, s, es, 2, hcmp, hb2, htb, hzt,
               hbz, htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==},
               {==}, {==}))),
         EI.le_cong_r(U32.to_nat(Geo.off_tt(c, g)),
           U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3)),
           U32.to_nat(U32.add(EP.EP.bucket(c, g, b2), 3)), n0,
           EI.cell_ge(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat)),
         hy2,
         EI.tbl_zf(d, c, g, U32.add(EP.EP.bucket(c, g, b2), 3), hlay, hfit,
           hwt, hy2),
         EI.ult_cong(U32.add(EP.EP.bucket(c, g, b2), 0),
           EP.EP.bucket(c, g, b2), EI.u32_add_zero(EP.EP.bucket(c, g, b2)),
           EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize,
             hoffs, hoffs_nat)),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd,
         hs30, z0, z1, z2, z3),
       EI.wr_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         U32.add(EP.EP.bucket(c, g, b2), 4), cur1,
         EI.side_above(s, U32.add(EP.EP.bucket(c, g, b2), 4),
           EI.ord_above(c, g, b2, 4, tb, 4, s, es, 2, hcmp, hb2, htb, hzt, hbz,
             htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==}, {==},
             {==})),
         EI.cell_ge(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.tbl_zf(d, c, g, U32.add(U32.add(EP.EP.bucket(c, g, b2), 4), 3),
           hlay, hfit, hwt,
           EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat)),
         EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
           hoffs_nat),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd,
         hs30, z0, z1, z2, z3))

# The same after a wrapping copy with the first slot written: the second slot's
# witness cell is zero.
def EI.wr_wb_lo(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +b2: U32, +cur1: Nat,
    +tb: U32,
    oc: Cmp, +eoc: {oc == Nat.cmp(U32.to_nat(b2), U32.to_nat(tb)) : Cmp},
    jw: EI.WitSlot(
      EI.vset4(WCP.WC.nwv(
          WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
          n, hint, 0), s, k1, k2, k3, k4),
      EP.EP.bucket(c, g, tb), Geo.off_wit(c, g), Geo.wit_size(c), cur1),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), 0) : U32},
    +hb2: {U32.is_lt(b2, Geo.ttb(c)) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +hbz: {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(WCP.WC.dst(c, g, 0))) == True{}
           : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool}) ->
  (EI.WitSlot(
     EI.vset4(WCP.WC.nwv(
         WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
         n, hint, 0), s, k1, k2, k3, k4),
     EP.EP.bucket(c, g, b2), Geo.off_wit(c, g), Geo.wit_size(c), cur1)
   & EI.WitSlot(
     EI.vset4(WCP.WC.nwv(
         WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
         n, hint, 0), s, k1, k2, k3, k4),
     U32.add(EP.EP.bucket(c, g, b2), 4), Geo.off_wit(c, g), Geo.wit_size(c),
     cur1)):
  match oc:
    case LT{}:
      +hcmp : {Nat.is_lt(U32.to_nat(b2), U32.to_nat(tb)) == True{} : Bool} =
        EI.lt_of_cmp_is_lt(U32.to_nat(b2), U32.to_nat(tb), oc, eoc, {==})
      (EI.wslot_at(
         EI.vset4(WCP.WC.nwv(
             WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c,
             g, n, hint, 0), s, k1, k2, k3, k4),
         U32.add(EP.EP.bucket(c, g, b2), 0), EP.EP.bucket(c, g, b2),
         Geo.off_wit(c, g), Geo.wit_size(c), cur1,
         EI.u32_add_zero(EP.EP.bucket(c, g, b2)),
         EI.wr_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
           U32.add(EP.EP.bucket(c, g, b2), 0), cur1,
           EI.side_below(s, U32.add(EP.EP.bucket(c, g, b2), 0),
             EI.ord_below(c, g, b2, 0, tb, 0, s, es, hcmp, hb2, htb, hzt, hbz,
               htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==})),
           EI.cell_ge(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat),
           EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat),
           EI.tbl_zf(d, c, g, U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3),
             hlay, hfit, hwt,
             EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
               hoff, hsize, hoffs, hoffs_nat)),
           EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize,
             hoffs, hoffs_nat),
           hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN,
           hsd, hs30, z0, z1, z2, z3)),
       EI.wr_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         U32.add(EP.EP.bucket(c, g, b2), 4), cur1,
         EI.side_below(s, U32.add(EP.EP.bucket(c, g, b2), 4),
           EI.ord_below(c, g, b2, 4, tb, 0, s, es, hcmp, hb2, htb, hzt, hbz,
             htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==})),
         EI.cell_ge(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.tbl_zf(d, c, g, U32.add(U32.add(EP.EP.bucket(c, g, b2), 4), 3),
           hlay, hfit, hwt,
           EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat)),
         EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
           hoffs_nat),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd,
         hs30, z0, z1, z2, z3))
    case EQ{}:
      +e : {tb == b2 : U32} =
        Equal.sym(U32, b2, tb, EI.u32_eq_of_cmp_eq(b2, tb, oc, eoc, {==}))
      +etn : {U32.to_nat(tb) == U32.to_nat(b2) : Nat} =
        Equal.cong(U32, Nat, U32.to_nat, tb, b2, e)
      +ebt : {EI.dbln(3n, U32.to_nat(b2)) == EI.dbln(3n, U32.to_nat(tb)) : Nat} =
        Equal.sym(Nat, EI.dbln(3n, U32.to_nat(tb)),
          EI.dbln(3n, U32.to_nat(b2)),
          Equal.cong(Nat, Nat, z => EI.dbln(3n, z), U32.to_nat(tb),
            U32.to_nat(b2), etn))
      (EI.wslot_at(
         EI.vset4(WCP.WC.nwv(
             WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c,
             g, n, hint, 0), s, k1, k2, k3, k4),
         EP.EP.bucket(c, g, tb), EP.EP.bucket(c, g, b2), Geo.off_wit(c, g),
         Geo.wit_size(c), cur1,
         Equal.cong(U32, U32, z => EP.EP.bucket(c, g, z), tb, b2, e), jw),
       EI.wr_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         U32.add(EP.EP.bucket(c, g, b2), 4), cur1,
         EI.side_above(s, U32.add(EP.EP.bucket(c, g, b2), 4),
           EI.ord_sib_lo(c, g, b2, tb, s, 2, es, ebt, hb2, htb, hzt, hbz, htbz,
             hoff, hsize, hoffs, hoffs_nat, {==}, {==})),
         EI.cell_ge(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.tbl_zf(d, c, g, U32.add(U32.add(EP.EP.bucket(c, g, b2), 4), 3),
           hlay, hfit, hwt,
           EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat)),
         EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
           hoffs_nat),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd,
         hs30, z0, z1, z2, z3))
    case GT{}:
      +hcmp : {Nat.is_lt(U32.to_nat(tb), U32.to_nat(b2)) == True{} : Bool} =
        EI.lt_swap_of_cmp_is_gt(U32.to_nat(b2), U32.to_nat(tb), oc, eoc, {==})
      (EI.wslot_at(
         EI.vset4(WCP.WC.nwv(
             WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c,
             g, n, hint, 0), s, k1, k2, k3, k4),
         U32.add(EP.EP.bucket(c, g, b2), 0), EP.EP.bucket(c, g, b2),
         Geo.off_wit(c, g), Geo.wit_size(c), cur1,
         EI.u32_add_zero(EP.EP.bucket(c, g, b2)),
         EI.wr_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
           U32.add(EP.EP.bucket(c, g, b2), 0), cur1,
           EI.side_above(s, U32.add(EP.EP.bucket(c, g, b2), 0),
             EI.ord_above(c, g, b2, 0, tb, 0, s, es, 2, hcmp, hb2, htb, hzt,
               hbz, htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==},
               {==}, {==})),
           EI.cell_ge(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat),
           EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat),
           EI.tbl_zf(d, c, g, U32.add(U32.add(EP.EP.bucket(c, g, b2), 0), 3),
             hlay, hfit, hwt,
             EI.cell_lt(c, g, b2, 0, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
               hoff, hsize, hoffs, hoffs_nat)),
           EI.bh_lt30(c, g, b2, 0, {==}, {==}, hb2, hzt, hbz, hoff, hsize,
             hoffs, hoffs_nat),
           hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN,
           hsd, hs30, z0, z1, z2, z3)),
       EI.wr_wb_slot(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
         U32.add(EP.EP.bucket(c, g, b2), 4), cur1,
         EI.side_above(s, U32.add(EP.EP.bucket(c, g, b2), 4),
           EI.ord_above(c, g, b2, 4, tb, 0, s, es, 2, hcmp, hb2, htb, hzt, hbz,
             htbz, hoff, hsize, hoffs, hoffs_nat, {==}, {==}, {==}, {==}, {==},
             {==})),
         EI.cell_ge(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz, hoff,
           hsize, hoffs, hoffs_nat),
         EI.tbl_zf(d, c, g, U32.add(U32.add(EP.EP.bucket(c, g, b2), 4), 3),
           hlay, hfit, hwt,
           EI.cell_lt(c, g, b2, 4, 3, {==}, {==}, {==}, {==}, hb2, hzt, hbz,
             hoff, hsize, hoffs, hoffs_nat)),
         EI.bh_lt30(c, g, b2, 4, {==}, {==}, hb2, hzt, hbz, hoff, hsize, hoffs,
           hoffs_nat),
         hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd,
         hs30, z0, z1, z2, z3))

# The witness half of the whole table after a wrapping copy, with the second
# slot written.
def EI.wr_wbt_hi(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +tb: U32, +cur1: Nat,
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(WCP.WC.dst(c, g, 0))) == True{}
           : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    jw: EI.WitSlot(
      EI.vset4(WCP.WC.nwv(
          WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
          n, hint, 0), s, k1, k2, k3, k4),
      U32.add(EP.EP.bucket(c, g, tb), 4), Geo.off_wit(c, g), Geo.wit_size(c),
      cur1),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), 4) : U32}) ->
  EI.WitBelow(
    EI.vset4(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
        n, hint, 0), s, k1, k2, k3, k4), c, g, cur1):
  +b2 => +hb2 =>
    +hbz : {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool} =
      EI.zf23_b(c, b2, hc, hb2)
    EI.wr_wb_hi(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2, cur1,
      tb, Nat.cmp(U32.to_nat(b2), U32.to_nat(tb)), {==}, jw, es, hb2, htb, hzt,
      hbz, htbz, hoff, hsize, hoffs, hoffs_nat, hdm0, hlay, hlt, hfit, htot30,
      hsrc30, hn30, hwt, hNwit, eN, psN, hsd, hs30, z0, z1, z2, z3)

# The same with the first slot written.
def EI.wr_wbt_lo(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +tb: U32, +cur1: Nat,
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(WCP.WC.dst(c, g, 0))) == True{}
           : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    jw: EI.WitSlot(
      EI.vset4(WCP.WC.nwv(
          WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
          n, hint, 0), s, k1, k2, k3, k4),
      EP.EP.bucket(c, g, tb), Geo.off_wit(c, g), Geo.wit_size(c), cur1),
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), 0) : U32}) ->
  EI.WitBelow(
    EI.vset4(WCP.WC.nwv(
        WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
        n, hint, 0), s, k1, k2, k3, k4), c, g, cur1):
  +b2 => +hb2 =>
    +hbz : {Arr.Arr.u32_zero_from(23n, b2) == True{} : Bool} =
      EI.zf23_b(c, b2, hc, hb2)
    EI.wr_wb_lo(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, b2, cur1,
      tb, Nat.cmp(U32.to_nat(b2), U32.to_nat(tb)), {==}, jw, es, hb2, htb, hzt,
      hbz, htbz, hoff, hsize, hoffs, hoffs_nat, hdm0, hlay, hlt, hfit, htot30,
      hsrc30, hn30, hwt, hNwit, eN, psN, hsd, hs30, z0, z1, z2, z3)

# The written slot's run: the packed cell decodes to the count and the witness
# word names the copy's destination, so the run's end is the new cursor.
def EI.nw_new_wslot(+d: Nat, +c: U32, +g: U32, +mv: EV.EV.Tr,
    +hdmv: EV.EV.TDepth(d, mv), +src: U32,
    +n: U32, +hint: U32, +v: U32, +N: Nat, +s: U32,
    +k1: U32, +k2: U32, +k3: U32, +k4: U32, +ret: U32, +beta: U32,
    +cur1: Nat,
    +hn: {U32.is_lt(n, 8192) == True{} : Bool},
    +hk3: {k3 == E.pack_val(ret, beta, n) : U32},
    +hk4: {k4 == U32.inc(v) : U32},
    +eN: {U32.to_nat(n) == N : Nat},
    +eD: {U32.to_nat(WCP.WC.dst(c, g, v))
         == Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(v)) : Nat},
    +hrun: {Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n)
            == Nat.add(U32.to_nat(Geo.off_wit(c, g)), cur1) : Nat},
    +ho: {U32.is_lt(Geo.off_wit(c, g), 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hvi30: {U32.is_lt(U32.inc(v), 1073741824) == True{} : Bool},
    +hsd: {U32.is_lt(U32.add(Geo.off_wit(c, g), v), 1073741824) == True{}
           : Bool},
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool}) ->
  EI.WitSlot(EI.vset4(mv, s, k1, k2, k3, k4), s, Geo.off_wit(c, g),
    Geo.wit_size(c), cur1):
  +hd1 : EV.EV.TDepth(d, EI.vset1(mv, s, k1)) =
    EV.EV.tdepth_vset(d, mv, s, k1, hdmv)
  +hd2 : EV.EV.TDepth(d, EI.vset2(mv, s, k1, k2)) =
    EV.EV.tdepth_vset(d, EI.vset1(mv, s, k1), U32.add(s, 1), k2, hd1)
  +hd3 : EV.EV.TDepth(d, EI.vset3(mv, s, k1, k2, k3)) =
    EV.EV.tdepth_vset(d, EI.vset2(mv, s, k1, k2), U32.add(s, 2), k3, hd2)
  +hn2 : {EP.EP.pk_n(EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4),
              U32.add(s, 2))) == U32.to_nat(n) : Nat} =
    Equal.trans(Nat,
      EP.EP.pk_n(EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4),
        U32.add(s, 2))),
      EP.EP.pk_n(k3), U32.to_nat(n),
      Equal.cong(U32, Nat, z => EP.EP.pk_n(z),
        EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4), U32.add(s, 2)), k3,
        EI.vset4_at2(d, mv, s, k1, k2, k3, k4, hdmv, hlt, hs30, z2, z3)),
      Equal.trans(Nat, EP.EP.pk_n(k3), EP.EP.pk_n(E.pack_val(ret, beta, n)),
        U32.to_nat(n),
        Equal.cong(U32, Nat, z => EP.EP.pk_n(z), k3, E.pack_val(ret, beta, n),
          hk3),
        EI.pk_n_pack(ret, beta, n, hn)))
  +hnp2 : {EP.EP.pk_n(EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4),
               U32.add(s, 2))) == N : Nat} =
    Equal.trans(Nat,
      EP.EP.pk_n(EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4),
        U32.add(s, 2))),
      U32.to_nat(n), N, hn2, eN)
  +pw2 : {EV.EV.vget(EI.vset4(mv, s, k1, k2, k3, k4), U32.add(s, 3)) == k4
          : U32} =
    EI.vset4_at3(d, mv, s, k1, k2, k3, k4, hdmv, hlt)
  +pr2 : {EP.EP.run_off(Geo.off_wit(c, g), k4) == WCP.WC.dst(c, g, v) : U32} =
    Equal.trans(U32, EP.EP.run_off(Geo.off_wit(c, g), k4),
      EP.EP.run_off(Geo.off_wit(c, g), U32.inc(v)), WCP.WC.dst(c, g, v),
      Equal.cong(U32, U32, z => EP.EP.run_off(Geo.off_wit(c, g), z), k4,
        U32.inc(v), hk4),
      EI.run_off_inc(c, g, v, ho, hcur30, hvi30, hsd))
  +hlow : {Nat.is_le(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(WCP.WC.dst(c, g, v))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(U32.to_nat(Geo.off_wit(c, g)),
      Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(v)),
      U32.to_nat(WCP.WC.dst(c, g, v)),
      Equal.sym(Nat, U32.to_nat(WCP.WC.dst(c, g, v)),
        Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(v)), eD),
      FT.FT.nat_le_add_l(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(v)))
  EI.witslot_new(EI.vset4(mv, s, k1, k2, k3, k4), s, Geo.off_wit(c, g),
    Geo.wit_size(c), cur1, WCP.WC.dst(c, g, v), k4, N, hnp2, pw2, pr2, hrun,
    hlow, hcw)

# The half of the bucket the insert writes: its second slot or its first.
def EI.hhval(+h: Bool) -> U32:
  match h:
    case True{}:
      4
    case False{}:
      0

# One bucket's joint claim after a no-wrap copy, from the old bucket: the
# target's own bucket keeps the slot the insert did not write and takes the new
# one, so the bucket step needs the new slot's joint claim instead of a whole
# bucket built outside. The sibling's cells lie on one side of the written slot,
# so its two side facts are read off the bucket order here.
# The witness half of one bucket carried into an equal view.
def EI.wb_pair_via(+a: EV.EV.Tr, +a2: EV.EV.Tr, +c: U32, +gg: U32, +b: U32,
    +cur: Nat, +e: {a == a2 : EV.EV.Tr},
    p: EI.WitSlot(a, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg),
        Geo.wit_size(c), cur)
      & EI.WitSlot(a, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg),
          Geo.wit_size(c), cur)) ->
  (EI.WitSlot(a2, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg),
     Geo.wit_size(c), cur)
   & EI.WitSlot(a2, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg),
       Geo.wit_size(c), cur)):
  (p0, p4) = p
  (EI.witbody_via(a, a2, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg),
     Geo.wit_size(c), cur, e, p0),
   EI.witbody_via(a, a2, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg),
     Geo.wit_size(c), cur, e, p4))

# The witness half of the whole table carried into an equal view.
def EI.wb_via(+a: EV.EV.Tr, +a2: EV.EV.Tr, +c: U32, +gg: U32, +cur: Nat,
    +e: {a == a2 : EV.EV.Tr}, w: EI.WitBelow(a, c, gg, cur)) ->
  EI.WitBelow(a2, c, gg, cur):
  +b => +hb =>
    EI.wb_pair_via(a, a2, c, gg, b, cur, e, w(b)(hb))


# ---------------------------------------------------------------------------
# A run of the old table the wrap's clear left alone
# ---------------------------------------------------------------------------
#
# The wrapping copy clears the table before it copies, so the cells of the
# source run are the cells of the view the clear was applied to: the clear only
# touched the table, and the source lies before the arena. The run is a block of
# cells of that view, stated cell by cell and folded over the count.

# The cells `src + i` up to `src + i + k - 1` are the same in a view and in the
# view the clear leaves.
def EI.CellsCleared(+a2: EV.EV.Tr, +a: EV.EV.Tr, +src: U32, +i: Nat,
    k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+kp:
      {EV.EV.vget(a2, EP.EP.at(src, i)) == EV.EV.vget(a, EP.EP.at(src, i)) : U32}
      & EI.CellsCleared(a2, a, src, 1n+i, kp)

# The source cells, folded over the count with the invariant `i + r == N`.
def EI.cleared_run(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +w: U32,
    +src: U32, +N: Nat,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N),
                     U32.to_nat(Geo.off_qgen(c, g))) == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                             U32.to_nat(Geo.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +r: Nat, +i: Nat, +e: {Nat.add(i, r) == N : Nat}) ->
  EI.CellsCleared(WCP.WC.cwv(m0, c, g, w), m0, src, i, r):
  match r:
    case 0n:
      Unit{}
    case 1n+rp:
      +hik : {Nat.is_lt(i, N) == True{} : Bool} =
        (%e : {Nat.is_lt(i, _) == True{} : Bool}
         EI.lt_add_succ(i, rp))
      +e2 : {Nat.add(1n+i, rp) == N : Nat} =
        Equal.trans(Nat, 1n+Nat.add(i, rp), Nat.add(i, 1n+rp), N,
          Equal.sym(Nat, Nat.add(i, 1n+rp), 1n+Nat.add(i, rp),
            NatProof.NatPrf.add_succ(i, rp)), e)
      +hNpow : {Nat.is_lt(N, FT.FT.pow2(d)) == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(N, Nat.add(U32.to_nat(src), N),
          FT.FT.pow2(d), NatProof.Nat.is_le_add_self_l(U32.to_nat(src), N),
          WCP.WC.ps1(d, c, g, src, N, psN))
      +hjpow : {Nat.is_lt(i, FT.FT.pow2(d)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(i, N, FT.FT.pow2(d), hik,
          NatProof.Nat.is_le_of_lt(N, FT.FT.pow2(d), hNpow))
      +hif : {U32.is_lt(U32.from_nat(i), 1073741824) == True{} : Bool} =
        WCP.WC.j30(d, c, g, i, N, hlt, hlay, hNwit, hjpow, hik)
      +ex : {U32.to_nat(EP.EP.at(src, i)) == Nat.add(U32.to_nat(src), i) : Nat} =
        WCP.WC.add_from_nat(d, src, i, hlt, hsrc30, hif, hjpow)
      (WCP.WC.cwv_src(d, c, g, m0, w, src, N, i, EP.EP.at(src, i), hdm0, hlay,
         hlt, hfit, hwt, hsrc30, hNwit, hsq, hst, psN, hjpow, hik, ex),
       EI.cleared_run(d, c, g, m0, w, src, N, hdm0, hlay, hlt, hfit,
         hwt, hsrc30, hNwit, hsq, hst, psN, rp, 1n+i, e2))

# The cleared block, rebuilt as the cell chain of the run it names.
def EI.cells_cleared_from(+a2: EV.EV.Tr, +a: EV.EV.Tr, +src: U32,
    xs: +List<U32>, +i: Nat,
    cs: EI.CellsCleared(a2, a, src, i, List.length(&2, U32, xs)),
    hs: EP.EP.CellsFrom(a, src, i, xs)) -> EP.EP.CellsFrom(a2, src, i, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (e0, et) = cs
      (h0, ht) = hs
      (Equal.trans(U32, EV.EV.vget(a2, EP.EP.at(src, i)),
         EV.EV.vget(a, EP.EP.at(src, i)), x, e0, h0),
       EI.cells_cleared_from(a2, a, src, t, 1n+i, et, ht))

# Apply a continuation to both components of a pair.
def EI.pair_map(-A: Type, -B: Type, -R: Type, p: A & B, k: A -> B -> R) -> R:
  match p:
    case (a, b):
      k(a, b)

# The table of claims carried into an equal view. Each bucket's two slot claims
# are carried by `EI.slotok_via`, so one view equation serves both.
def EI.tt_via(+a: EV.EV.Tr, +a2: EV.EV.Tr, +c: U32, +gg: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    +e: {a == a2 : EV.EV.Tr}, tt: EP.EP.TTOk(a, c, gg, G, C)) ->
  EP.EP.TTOk(a2, c, gg, G, C):
  +b => +hb =>
    EI.pair_map(
      EP.EP.SlotOk(a, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg), G, C),
      EP.EP.SlotOk(a, U32.add(EP.EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg),
        G, C),
      EP.EP.SlotOk(a2, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg), G, C)
        & EP.EP.SlotOk(a2, U32.add(EP.EP.bucket(c, gg, b), 4),
            Geo.off_wit(c, gg), G, C),
      tt(b)(hb),
      p0 => p4 =>
        (EI.slotok_via(a, a2, EP.EP.bucket(c, gg, b), Geo.off_wit(c, gg), G,
           C, e, p0),
         EI.slotok_via(a, a2, U32.add(EP.EP.bucket(c, gg, b), 4),
           Geo.off_wit(c, gg), G, C, e, p4)))

# The invariant carried into an equal view. Both halves are values of their
# own, so each is carried once.
def EI.inv_via(+a: EV.EV.Tr, +a2: EV.EV.Tr, +c: U32, +gg: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>, +cur: Nat,
    +e: {a == a2 : EV.EV.Tr}, inv: EI.Inv(a, c, gg, G, C, cur)) ->
  EI.Inv(a2, c, gg, G, C, cur):
  (tt, wb) = inv
  (EI.tt_via(a, a2, c, gg, G, C, e, tt),
   EI.wb_via(a, a2, c, gg, cur, e, wb))

# The invariant after a no-wrap insert with the chosen slot written. The copy's
# view is the finished copy at the cursor; the four writes land in one bucket,
# and the copied run is read off the finished copy's cells.
def EI.insert_nw(+d: Nat, +c: U32, +g: U32, +src: U32, +n: U32, +hint: U32,
    +v: U32, +N: Nat, +m0: EV.EV.Tr, +hdm0: EV.EV.TDepth(d, m0),
    +s: U32, +k1: U32, +k2: U32, +k3: U32, +k4: U32, +tb: U32, +hh: U32,
    +h: Bool, +ehh: {hh == EI.hhval(h) : U32}, +cur1: Nat,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
    +ids: +List<U32>, +S: +List<+List<Nat>>, +ret: U32, +beta: U32,
    cp0: EP.EP.CellsFrom(m0, src, 0n, ids),
    inv: EI.InvJ(m0, c, g, G, C, U32.to_nat(v)),
    invg: EI.BucketOk(m0, c, g, tb, G, C, U32.to_nat(v)),
    wbm: EI.WitBelow(m0, c, g, U32.to_nat(v)),
    +hl: {List.length(&2, U32, ids) == U32.to_nat(n) : Nat},
    +hd: {EP.EP.decode(C, ids) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    hb: FG.FG.LB(G, S, U32.to_nat(U32.and(ret, 262143))),
    +hn: {U32.is_lt(n, 8192) == True{} : Bool},
    +hk3: {k3 == E.pack_val(ret, beta, n) : U32},
    +hk4: {k4 == U32.inc(v) : U32},
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hhh4: {Nat.is_le(U32.to_nat(hh), 4n) == True{} : Bool},
    +hhh30: {U32.is_lt(hh, 1073741824) == True{} : Bool},
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hvi30: {U32.is_lt(U32.inc(v), 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WCP.WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(v), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WCP.WC.dst(c, g, v))) == True{} : Bool},
    +hrun: {Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, v)), N), 1n)
            == Nat.add(U32.to_nat(Geo.off_wit(c, g)), cur1) : Nat},
    +hside: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
          U32.to_nat(U32.add(EI.hsib(EP.EP.bucket(c, g, tb), h), 2))),
        Nat.is_lt(U32.to_nat(U32.add(EI.hsib(EP.EP.bucket(c, g, tb), h), 3)),
          U32.to_nat(s))) == True{} : Bool},
    +hx3: {Nat.is_lt(U32.to_nat(U32.add(EI.hsib(EP.EP.bucket(c, g, tb), h), 3)),
              Nat.add(U32.to_nat(Geo.off_tt(c, g)), U32.to_nat(Geo.tt_size(c))))
           == True{} : Bool},
    +hsib30: {U32.is_lt(EI.hsib(EP.EP.bucket(c, g, tb), h), 1073741824)
              == True{} : Bool},
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), hh) : U32},
    +esj: {s == EI.hslot(EP.EP.bucket(c, g, tb), h) : U32}) ->
  EI.Inv(EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), c,
    g, G, C, cur1):
  match h:
    case True{}:
      +ho : {U32.is_lt(Geo.off_wit(c, g), 1073741824) == True{} : Bool} =
        GL.GL.off_wit_lt(c, g, hlay)
      +eD : {U32.to_nat(WCP.WC.dst(c, g, v))
             == Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(v)) : Nat} =
        WCP.WC.dst_nat(c, g, v, ho, hcur30)
      +e0 : {List.length(&2, U32, ids) == N : Nat} =
        Equal.trans(Nat, List.length(&2, U32, ids), U32.to_nat(n), N, hl, eN)
      cs : EI.CellsCopied(
        EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), m0,
        src, WCP.WC.dst(c, g, v), 0n, List.length(&2, U32, ids)) =
        EI.copied_run(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
          hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
          pdN, psN, hsd, hs30, z0, z1, z2, z3, hs_end, List.length(&2, U32, ids),
          0n, e0)
      +hdnw : EV.EV.TDepth(d, WCP.WC.nwv(m0, src, c, g, n, hint, v)) =
        WCP.WC.nwv_depth(d, m0, src, c, g, n, hint, v, hdm0)
      cp : EP.EP.CellsFrom(
        EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
        WCP.WC.dst(c, g, v), 0n, ids) =
        EI.cells_copied_from(
          EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
          m0, src, WCP.WC.dst(c, g, v), ids, 0n, cs, cp0)
      jn0 =
        EI.nw_new_jslot(d, c, g, WCP.WC.nwv(m0, src, c, g, n, hint, v), hdnw,
          src, n, hint, v, N, s, k1, k2, k3, k4, ret, beta, cur1, G, C, ids, S,
          cp, hl, hd, hb, hn, hk3, hk4, eN, eD, hrun, ho, hcur30, hvi30,
          hdst30, hlay, hlt, hs30, z2, z3, hcw)
      jw0 =
        EI.nw_new_wslot(d, c, g, WCP.WC.nwv(m0, src, c, g, n, hint, v), hdnw,
          src, n, hint, v, N, s, k1, k2, k3, k4, ret, beta, cur1, hn, hk3, hk4,
          eN, eD, hrun, ho, hcur30, hvi30, hdst30, hlay, hlt, hs30, z2, z3,
          hcw)
      jn =
        EI.jslot_at(
          EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
          s, EI.hslot(EP.EP.bucket(c, g, tb), True{}), Geo.off_wit(c, g),
          Geo.wit_size(c), cur1, G, C, esj, jn0)
      jw =
        EI.wslot_at(
          EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
          s, EI.hslot(EP.EP.bucket(c, g, tb), True{}), Geo.off_wit(c, g),
          Geo.wit_size(c), cur1, esj, jw0)
      eqbk =
        EI.nw_bucket_new(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
          tb, cur1, True{}, G, C, invg, jn, hside, hx3, hsib30, hdm0, hlay,
          hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN,
          hs30, z0, z1, z2, z3, hs_end, hcle, hcw)
      ij =
        EI.nw_joint(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, tb,
          hh, cur1, G, C, eqbk, inv, es, hc, htb, hzt, htbz, hoff, hsize,
          hoffs, hoffs_nat, hhh4, hhh30, hdm0, hlay, hlt, hfit, htot30, hsrc30,
          hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3,
          hs_end, hcle, hcw)
      +es4 : {s == U32.add(EP.EP.bucket(c, g, tb), 4) : U32} =
        Equal.trans(U32, s, U32.add(EP.EP.bucket(c, g, tb), hh),
          U32.add(EP.EP.bucket(c, g, tb), 4), es,
          Equal.cong(U32, U32, z => U32.add(EP.EP.bucket(c, g, tb), z), hh,
            4, ehh))
      wb =
        EI.nw_wbt_hi(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, tb,
          cur1, hc, htb, hzt, htbz, hoff, hsize, hoffs, hoffs_nat, hdm0, hlay,
          hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN,
          hs30, z0, z1, z2, z3, hs_end, hcle, hcw, wbm, jw, es4)
      EI.inv_of_parts(
        EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
        c, g, G, C, cur1, (ij, wb))
    case False{}:
      +ho : {U32.is_lt(Geo.off_wit(c, g), 1073741824) == True{} : Bool} =
        GL.GL.off_wit_lt(c, g, hlay)
      +eD : {U32.to_nat(WCP.WC.dst(c, g, v))
             == Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(v)) : Nat} =
        WCP.WC.dst_nat(c, g, v, ho, hcur30)
      +e0 : {List.length(&2, U32, ids) == N : Nat} =
        Equal.trans(Nat, List.length(&2, U32, ids), U32.to_nat(n), N, hl, eN)
      cs : EI.CellsCopied(
        EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4), m0,
        src, WCP.WC.dst(c, g, v), 0n, List.length(&2, U32, ids)) =
        EI.copied_run(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
          hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
          pdN, psN, hsd, hs30, z0, z1, z2, z3, hs_end, List.length(&2, U32, ids),
          0n, e0)
      +hdnw : EV.EV.TDepth(d, WCP.WC.nwv(m0, src, c, g, n, hint, v)) =
        WCP.WC.nwv_depth(d, m0, src, c, g, n, hint, v, hdm0)
      cp : EP.EP.CellsFrom(
        EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
        WCP.WC.dst(c, g, v), 0n, ids) =
        EI.cells_copied_from(
          EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
          m0, src, WCP.WC.dst(c, g, v), ids, 0n, cs, cp0)
      jn0 =
        EI.nw_new_jslot(d, c, g, WCP.WC.nwv(m0, src, c, g, n, hint, v), hdnw,
          src, n, hint, v, N, s, k1, k2, k3, k4, ret, beta, cur1, G, C, ids, S,
          cp, hl, hd, hb, hn, hk3, hk4, eN, eD, hrun, ho, hcur30, hvi30,
          hdst30, hlay, hlt, hs30, z2, z3, hcw)
      jw0 =
        EI.nw_new_wslot(d, c, g, WCP.WC.nwv(m0, src, c, g, n, hint, v), hdnw,
          src, n, hint, v, N, s, k1, k2, k3, k4, ret, beta, cur1, hn, hk3, hk4,
          eN, eD, hrun, ho, hcur30, hvi30, hdst30, hlay, hlt, hs30, z2, z3,
          hcw)
      jn =
        EI.jslot_at(
          EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
          s, EI.hslot(EP.EP.bucket(c, g, tb), False{}), Geo.off_wit(c, g),
          Geo.wit_size(c), cur1, G, C, esj, jn0)
      jw =
        EI.wslot_at(
          EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
          s, EI.hslot(EP.EP.bucket(c, g, tb), False{}), Geo.off_wit(c, g),
          Geo.wit_size(c), cur1, esj, jw0)
      eqbk =
        EI.nw_bucket_new(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4,
          tb, cur1, False{}, G, C, invg, jn, hside, hx3, hsib30, hdm0, hlay,
          hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN,
          hs30, z0, z1, z2, z3, hs_end, hcle, hcw)
      ij =
        EI.nw_joint(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, tb,
          hh, cur1, G, C, eqbk, inv, es, hc, htb, hzt, htbz, hoff, hsize,
          hoffs, hoffs_nat, hhh4, hhh30, hdm0, hlay, hlt, hfit, htot30, hsrc30,
          hn30, hcur30, hdst30, hwt, eN, pdN, psN, hs30, z0, z1, z2, z3,
          hs_end, hcle, hcw)
      +es0 : {s == U32.add(EP.EP.bucket(c, g, tb), 0) : U32} =
        Equal.trans(U32, s, U32.add(EP.EP.bucket(c, g, tb), hh),
          U32.add(EP.EP.bucket(c, g, tb), 0), es,
          Equal.cong(U32, U32, z => U32.add(EP.EP.bucket(c, g, tb), z), hh,
            0, ehh))
      wb =
        EI.nw_wbt_lo(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, tb,
          cur1, hc, htb, hzt, htbz, hoff, hsize, hoffs, hoffs_nat, hdm0, hlay,
          hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN,
          hs30, z0, z1, z2, z3, hs_end, hcle, hcw, wbm, jw, es0)
      EI.inv_of_parts(
        EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
        c, g, G, C, cur1, (ij, wb))

# The invariant after a wrapping insert with the chosen slot written. The clear
# zeroed every table cell, so only the written slot has a run; its run starts at
# the arena's first cell because the copy restarted the cursor there.
def EI.insert_wr(+d: Nat, +c: U32, +g: U32, +src: U32, +n: U32, +hint: U32,
    +v: U32, +N: Nat, +m0: EV.EV.Tr, +hdm0: EV.EV.TDepth(d, m0),
    +s: U32, +k1: U32, +k2: U32, +k3: U32, +k4: U32, +tb: U32, +hh: U32,
    +h: Bool, +ehh: {hh == EI.hhval(h) : U32}, +cur1: Nat,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
    +ids: +List<U32>, +S: +List<+List<Nat>>, +ret: U32, +beta: U32,
    cp0: EP.EP.CellsFrom(m0, src, 0n, ids),
    +hl: {List.length(&2, U32, ids) == U32.to_nat(n) : Nat},
    +hd: {EP.EP.decode(C, ids) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    hb: FG.FG.LB(G, S, U32.to_nat(U32.and(ret, 262143))),
    +hn: {U32.is_lt(n, 8192) == True{} : Bool},
    +hk3: {k3 == E.pack_val(ret, beta, n) : U32},
    +hk4: {k4 == U32.inc(0) : U32},
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hhh4: {Nat.is_le(U32.to_nat(hh), 4n) == True{} : Bool},
    +hhh30: {U32.is_lt(hh, 1073741824) == True{} : Bool},
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hdst0: {U32.is_lt(WCP.WC.dst(c, g, 0), 1073741824) == True{} : Bool},
    +hvi0: {U32.is_lt(U32.inc(0), 1073741824) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(0), cur1) == True{} : Bool},
    +hcw: {Nat.is_le(cur1, U32.to_nat(Geo.wit_size(c))) == True{} : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WCP.WC.dst(c, g, 0)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WCP.WC.dst(c, g, 0))) == True{} : Bool},
    +hrun: {Nat.add(Nat.add(U32.to_nat(WCP.WC.dst(c, g, 0)), N), 1n)
            == Nat.add(U32.to_nat(Geo.off_wit(c, g)), cur1) : Nat},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N),
                     U32.to_nat(Geo.off_qgen(c, g))) == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                             U32.to_nat(Geo.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +hside: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
          U32.to_nat(U32.add(EI.hsib(EP.EP.bucket(c, g, tb), h), 2))),
        Nat.is_lt(U32.to_nat(U32.add(EI.hsib(EP.EP.bucket(c, g, tb), h), 3)),
          U32.to_nat(s))) == True{} : Bool},
    +hx3: {Nat.is_lt(U32.to_nat(U32.add(EI.hsib(EP.EP.bucket(c, g, tb), h), 3)),
              Nat.add(U32.to_nat(Geo.off_tt(c, g)), U32.to_nat(Geo.tt_size(c))))
           == True{} : Bool},
    +hsib30: {U32.is_lt(EI.hsib(EP.EP.bucket(c, g, tb), h), 1073741824)
              == True{} : Bool},
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), hh) : U32},
    +esj: {s == EI.hslot(EP.EP.bucket(c, g, tb), h) : U32}) ->
  EI.Inv(EI.vset4(WCP.WC.nwv(
      WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n,
      hint, 0), s, k1, k2, k3, k4), c, g, G, C, cur1):
  match h:
    case True{}:
      +hdmC : EV.EV.TDepth(d, WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g)))) =
        WCP.WC.cwv_depth(d, m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g)), hdm0)
      +ho : {U32.is_lt(Geo.off_wit(c, g), 1073741824) == True{} : Bool} =
        GL.GL.off_wit_lt(c, g, hlay)
      +e0 : {List.length(&2, U32, ids) == N : Nat} =
        Equal.trans(Nat, List.length(&2, U32, ids), U32.to_nat(n), N, hl, eN)
      +hcur30z : {U32.is_lt(0, 1073741824) == True{} : Bool} = {==}
      +eD0 : {U32.to_nat(WCP.WC.dst(c, g, 0))
              == Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(0)) : Nat} =
        WCP.WC.dst_nat(c, g, 0, ho, hcur30z)
      csCleared =
        EI.cleared_run(d, c, g, m0, EV.EV.vget(m0, W.wwrapcell(c, g)), src, N, hdm0, hlay, hlt, hfit, hwt,
          hsrc30, hNwit, hsq, hst, psN, List.length(&2, U32, ids), 0n, e0)
      cpw : EP.EP.CellsFrom(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, 0n, ids) =
        EI.cells_cleared_from(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), m0, src, ids, 0n,
          csCleared, cp0)
      csCop =
        EI.copied_run(d, c, g, WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, n, hint, 0, N, s,
          k1, k2, k3, k4, hdmC, hlay, hlt, hfit, htot30, hsrc30, hn30,
          hcur30z, hdst0, hwt, eN, pdN, psN, hsd, hs30, z0, z1, z2, z3, hs_end,
          List.length(&2, U32, ids), 0n, e0)
      cp =
        EI.cells_copied_from(
          EI.vset4(WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0),
            s, k1, k2, k3, k4), WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src,
          WCP.WC.dst(c, g, 0), ids, 0n, csCop, cpw)
      +hdnw : EV.EV.TDepth(d, WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0)) =
        WCP.WC.nwv_depth(d, WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0, hdmC)
      jn0 =
        EI.nw_new_jslot(d, c, g, WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0), hdnw, src, n, hint, 0, N, s, k1, k2,
          k3, k4, ret, beta, cur1, G, C, ids, S, cp, hl, hd, hb, hn, hk3,
          hk4, eN, eD0, hrun, ho, hcur30z, hvi0, hdst0, hlay, hlt, hs30, z2,
          z3, hcw)
      jw0 =
        EI.nw_new_wslot(d, c, g, WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0), hdnw, src, n, hint, 0, N, s, k1, k2, k3,
          k4, ret, beta, cur1, hn, hk3, hk4, eN, eD0, hrun, ho, hcur30z, hvi0,
          hdst0, hlay, hlt, hs30, z2, z3, hcw)
      jn =
        EI.jslot_at(
          EI.vset4(WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0),
            s, k1, k2, k3, k4), s, EI.hslot(EP.EP.bucket(c, g, tb), True{}),
          Geo.off_wit(c, g), Geo.wit_size(c), cur1, G, C, esj, jn0)
      jw =
        EI.wslot_at(
          EI.vset4(WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0),
            s, k1, k2, k3, k4), s, EI.hslot(EP.EP.bucket(c, g, tb), True{}),
          Geo.off_wit(c, g), Geo.wit_size(c), cur1, esj, jw0)
      +hy1 : {Nat.is_le(U32.to_nat(Geo.off_tt(c, g)),
                       U32.to_nat(U32.add(EP.EP.bucket(c, g, tb), 3)))
              == True{} : Bool} =
        EI.le_cong_r(U32.to_nat(Geo.off_tt(c, g)),
          U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, tb), 0), 3)),
          U32.to_nat(U32.add(EP.EP.bucket(c, g, tb), 3)),
          Equal.cong(U32, Nat, U32.to_nat, U32.add(U32.add(EP.EP.bucket(c, g,
                tb), 0), 3), U32.add(EP.EP.bucket(c, g, tb), 3),
            EI.add0_l(EP.EP.bucket(c, g, tb), 3)),
          EI.cell_ge(c, g, tb, 0, 3, {==}, {==}, {==}, {==}, htb, hzt, htbz,
            hoff, hsize, hoffs, hoffs_nat))
      +zy : {Arr.Arr.u32_zero_from(d, U32.add(EP.EP.bucket(c, g, tb), 3))
             == True{} : Bool} =
        EI.tbl_zf(d, c, g, U32.add(EP.EP.bucket(c, g, tb), 3), hlay, hfit, hwt,
          hx3)
      eqbk =
        EI.wr_bucket_new_hi(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3,
          k4, tb, cur1, G, C, jn, hside, hy1, hx3, hsib30, zy, hdm0, hlay,
          hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd, hs30, z0,
          z1, z2, z3)
      ij =
        EI.wr_joint(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, tb,
          hh, cur1, G, C, eqbk, es, hc, htb, hzt, htbz, hoff, hsize, hoffs,
          hoffs_nat, hhh4, hhh30, hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30,
          hwt, hNwit, eN, psN, hsd, hs30, z0, z1, z2, z3)
      +es4 : {s == U32.add(EP.EP.bucket(c, g, tb), 4) : U32} =
        Equal.trans(U32, s, U32.add(EP.EP.bucket(c, g, tb), hh),
          U32.add(EP.EP.bucket(c, g, tb), 4), es,
          Equal.cong(U32, U32, z => U32.add(EP.EP.bucket(c, g, tb), z), hh,
            4, ehh))
      wb =
        EI.wr_wbt_hi(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, tb,
          cur1, hc, htb, hzt, htbz, hoff, hsize, hoffs, hoffs_nat, hdm0, hlay,
          hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd, hs30, z0,
          z1, z2, z3, jw, es4)
      EI.inv_of_parts(
        EI.vset4(WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0),
          s, k1, k2, k3, k4), c, g, G, C, cur1, (ij, wb))
    case False{}:
      +hdmC : EV.EV.TDepth(d, WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g)))) =
        WCP.WC.cwv_depth(d, m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g)), hdm0)
      +ho : {U32.is_lt(Geo.off_wit(c, g), 1073741824) == True{} : Bool} =
        GL.GL.off_wit_lt(c, g, hlay)
      +e0 : {List.length(&2, U32, ids) == N : Nat} =
        Equal.trans(Nat, List.length(&2, U32, ids), U32.to_nat(n), N, hl, eN)
      +hcur30z : {U32.is_lt(0, 1073741824) == True{} : Bool} = {==}
      +eD0 : {U32.to_nat(WCP.WC.dst(c, g, 0))
              == Nat.add(U32.to_nat(Geo.off_wit(c, g)), U32.to_nat(0)) : Nat} =
        WCP.WC.dst_nat(c, g, 0, ho, hcur30z)
      csCleared =
        EI.cleared_run(d, c, g, m0, EV.EV.vget(m0, W.wwrapcell(c, g)), src, N, hdm0, hlay, hlt, hfit, hwt,
          hsrc30, hNwit, hsq, hst, psN, List.length(&2, U32, ids), 0n, e0)
      cpw : EP.EP.CellsFrom(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, 0n, ids) =
        EI.cells_cleared_from(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), m0, src, ids, 0n,
          csCleared, cp0)
      csCop =
        EI.copied_run(d, c, g, WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, n, hint, 0, N, s,
          k1, k2, k3, k4, hdmC, hlay, hlt, hfit, htot30, hsrc30, hn30,
          hcur30z, hdst0, hwt, eN, pdN, psN, hsd, hs30, z0, z1, z2, z3, hs_end,
          List.length(&2, U32, ids), 0n, e0)
      cp =
        EI.cells_copied_from(
          EI.vset4(WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0),
            s, k1, k2, k3, k4), WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src,
          WCP.WC.dst(c, g, 0), ids, 0n, csCop, cpw)
      +hdnw : EV.EV.TDepth(d, WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0)) =
        WCP.WC.nwv_depth(d, WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0, hdmC)
      jn0 =
        EI.nw_new_jslot(d, c, g, WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0), hdnw, src, n, hint, 0, N, s, k1, k2,
          k3, k4, ret, beta, cur1, G, C, ids, S, cp, hl, hd, hb, hn, hk3,
          hk4, eN, eD0, hrun, ho, hcur30z, hvi0, hdst0, hlay, hlt, hs30, z2,
          z3, hcw)
      jw0 =
        EI.nw_new_wslot(d, c, g, WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0), hdnw, src, n, hint, 0, N, s, k1, k2, k3,
          k4, ret, beta, cur1, hn, hk3, hk4, eN, eD0, hrun, ho, hcur30z, hvi0,
          hdst0, hlay, hlt, hs30, z2, z3, hcw)
      jn =
        EI.jslot_at(
          EI.vset4(WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0),
            s, k1, k2, k3, k4), s, EI.hslot(EP.EP.bucket(c, g, tb), False{}),
          Geo.off_wit(c, g), Geo.wit_size(c), cur1, G, C, esj, jn0)
      jw =
        EI.wslot_at(
          EI.vset4(WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0),
            s, k1, k2, k3, k4), s, EI.hslot(EP.EP.bucket(c, g, tb), False{}),
          Geo.off_wit(c, g), Geo.wit_size(c), cur1, esj, jw0)
      +hy1 : {Nat.is_le(U32.to_nat(Geo.off_tt(c, g)),
                       U32.to_nat(U32.add(U32.add(EP.EP.bucket(c, g, tb), 4),
                           3))) == True{} : Bool} =
        EI.cell_ge(c, g, tb, 4, 3, {==}, {==}, {==}, {==}, htb, hzt, htbz,
          hoff, hsize, hoffs, hoffs_nat)
      +zy : {Arr.Arr.u32_zero_from(d,
              U32.add(U32.add(EP.EP.bucket(c, g, tb), 4), 3)) == True{}
             : Bool} =
        EI.tbl_zf(d, c, g, U32.add(U32.add(EP.EP.bucket(c, g, tb), 4), 3),
          hlay, hfit, hwt, hx3)
      eqbk =
        EI.wr_bucket_new_lo(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3,
          k4, tb, cur1, G, C, jn, hside, hy1, hx3, hsib30, zy, hdm0, hlay,
          hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd, hs30, z0,
          z1, z2, z3)
      ij =
        EI.wr_joint(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, tb,
          hh, cur1, G, C, eqbk, es, hc, htb, hzt, htbz, hoff, hsize, hoffs,
          hoffs_nat, hhh4, hhh30, hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30,
          hwt, hNwit, eN, psN, hsd, hs30, z0, z1, z2, z3)
      +es0 : {s == U32.add(EP.EP.bucket(c, g, tb), 0) : U32} =
        Equal.trans(U32, s, U32.add(EP.EP.bucket(c, g, tb), hh),
          U32.add(EP.EP.bucket(c, g, tb), 0), es,
          Equal.cong(U32, U32, z => U32.add(EP.EP.bucket(c, g, tb), z), hh,
            0, ehh))
      wb =
        EI.wr_wbt_lo(d, c, g, m0, src, n, hint, v, N, s, k1, k2, k3, k4, tb,
          cur1, hc, htb, hzt, htbz, hoff, hsize, hoffs, hoffs_nat, hdm0, hlay,
          hlt, hfit, htot30, hsrc30, hn30, hwt, hNwit, eN, psN, hsd, hs30, z0,
          z1, z2, z3, jw, es0)
      EI.inv_of_parts(
        EI.vset4(WCP.WC.nwv(WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0),
          s, k1, k2, k3, k4), c, g, G, C, cur1, (ij, wb))

# The insert step. The copy's soundness names the view it leaves, `mv`, and
# the write puts the four cells of one slot into it. The wrap test decides
# which copy ran, so the two branches differ only in the copy's view: without
# a wrap the old slots keep their runs below the cursor, with a wrap the clear
# zeroed them and only the written slot has one.
def EI.insert_ok(+d: Nat, +c: U32, +g: U32, +src: U32, +n: U32, +hint: U32,
    +v: U32, +N: Nat, +m0: EV.EV.Tr, +hdm0: EV.EV.TDepth(d, m0),
    +b: Bool, +mv: EV.EV.Tr,
    +emv: {mv == WCP.WC.fv(m0, src, n, hint, c, g, v, b) : EV.EV.Tr},
    +s: U32, +k1: U32, +k2: U32, +k3: U32, +k4: U32, +tb: U32, +h: Bool,
    +hh: U32, +ehh: {hh == EI.hhval(h) : U32},
    +es: {s == U32.add(EP.EP.bucket(c, g, tb), hh) : U32},
    +esj: {s == EI.hslot(EP.EP.bucket(c, g, tb), h) : U32},
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
    +ids: +List<U32>, +S: +List<+List<Nat>>, +ret: U32, +beta: U32,
    cp0: EP.EP.CellsFrom(m0, src, 0n, ids),
    inv: EI.InvJ(m0, c, g, G, C, U32.to_nat(v)),
    invg: EI.BucketOk(m0, c, g, tb, G, C, U32.to_nat(v)),
    wbm: EI.WitBelow(m0, c, g, U32.to_nat(v)),
    +hl: {List.length(&2, U32, ids) == U32.to_nat(n) : Nat},
    +hd: {EP.EP.decode(C, ids) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    hb: FG.FG.LB(G, S, U32.to_nat(U32.and(ret, 262143))),
    +hn: {U32.is_lt(n, 8192) == True{} : Bool},
    +hk3: {k3 == E.pack_val(ret, beta, n) : U32},
    +hk4: {k4 == U32.inc(WCP.WC.bcur(v, b)) : U32},
    +hc: {U32.is_lt(c, 2147483648) == True{} : Bool},
    +htb: {U32.is_lt(tb, Geo.ttb(c)) == True{} : Bool},
    +hzt: {Arr.Arr.u32_zero_from(23n, Geo.ttb(c)) == True{} : Bool},
    +htbz: {Arr.Arr.u32_zero_from(23n, tb) == True{} : Bool},
    +hoff: {U32.is_lt(Geo.off_tt(c, g), 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(Geo.tt_size(c), 1073741824) == True{} : Bool},
    +hoffs: {U32.is_lt(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)), 1073741824)
             == True{} : Bool},
    +hoffs_nat: {U32.to_nat(U32.add(Geo.off_tt(c, g), Geo.tt_size(c)))
                 == Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                     U32.to_nat(Geo.tt_size(c))) : Nat},
    +hhh4: {Nat.is_le(U32.to_nat(hh), 4n) == True{} : Bool},
    +hhh30: {U32.is_lt(hh, 1073741824) == True{} : Bool},
    +hlay: {Geo.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(Geo.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(Geo.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(Geo.off_wit(c, g)),
                     U32.to_nat(Geo.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(Geo.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                          == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hs30: {U32.is_lt(s, 1073741824) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, s) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, U32.add(s, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, U32.add(s, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, U32.add(s, 3)) == True{} : Bool},
    +hs_end: {Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
                        U32.to_nat(Geo.off_wit(c, g))) == True{} : Bool},
    +hbcur30: {U32.is_lt(WCP.WC.bcur(v, b), 1073741824) == True{} : Bool},
    +hbvi30: {U32.is_lt(U32.inc(WCP.WC.bcur(v, b)), 1073741824) == True{}
              : Bool},
    +hdstb30: {U32.is_lt(U32.add(Geo.off_wit(c, g), WCP.WC.bcur(v, b)),
                         1073741824) == True{} : Bool},
    +hcle: {Nat.is_le(U32.to_nat(WCP.WC.bcur(v, b)),
                      U32.to_nat(U32.add(U32.add(WCP.WC.bcur(v, b), n), 1)))
            == True{} : Bool},
    +hcw: {Nat.is_le(U32.to_nat(U32.add(U32.add(WCP.WC.bcur(v, b), n), 1)),
                     U32.to_nat(Geo.wit_size(c))) == True{} : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(
                           Nat.add(U32.to_nat(
                               WCP.WC.dst(c, g, WCP.WC.bcur(v, b))), N),
                           FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(
              Nat.add(Nat.add(U32.to_nat(
                  WCP.WC.dst(c, g, WCP.WC.bcur(v, b))), N), 1n),
              U32.to_nat(Geo.total_size(c, g))) == True{} : Bool}>,
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WCP.WC.dst(c, g, WCP.WC.bcur(v, b))))
           == True{} : Bool},
    +hrun: {Nat.add(Nat.add(
              U32.to_nat(WCP.WC.dst(c, g, WCP.WC.bcur(v, b))), N), 1n)
            == Nat.add(U32.to_nat(Geo.off_wit(c, g)),
                U32.to_nat(U32.add(U32.add(WCP.WC.bcur(v, b), n), 1)))
            : Nat},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N),
                     U32.to_nat(Geo.off_qgen(c, g))) == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(Geo.off_tt(c, g)),
                             U32.to_nat(Geo.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +hside: {Bool.or(
        Nat.is_lt(Nat.add(U32.to_nat(s), 3n),
          U32.to_nat(U32.add(EI.hsib(EP.EP.bucket(c, g, tb), h), 2))),
        Nat.is_lt(U32.to_nat(U32.add(EI.hsib(EP.EP.bucket(c, g, tb), h), 3)),
          U32.to_nat(s))) == True{} : Bool},
    +hx3: {Nat.is_lt(U32.to_nat(U32.add(EI.hsib(EP.EP.bucket(c, g, tb), h), 3)),
              Nat.add(U32.to_nat(Geo.off_tt(c, g)), U32.to_nat(Geo.tt_size(c))))
           == True{} : Bool},
    +hsib30: {U32.is_lt(EI.hsib(EP.EP.bucket(c, g, tb), h), 1073741824)
              == True{} : Bool}) ->
  EI.Inv(EI.vset4(mv, s, k1, k2, k3, k4), c, g, G, C,
    U32.to_nat(U32.add(U32.add(WCP.WC.bcur(v, b), n), 1))):
  match b:
    case True{}:
      +e : {EI.vset4(WCP.WC.nwv(
                WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src,
                c, g, n, hint, 0), s, k1, k2, k3, k4)
            == EI.vset4(mv, s, k1, k2, k3, k4) : EV.EV.Tr} =
        Equal.sym(EV.EV.Tr,
          EI.vset4(mv, s, k1, k2, k3, k4),
          EI.vset4(WCP.WC.nwv(
              WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src,
              c, g, n, hint, 0), s, k1, k2, k3, k4),
          Equal.cong(EV.EV.Tr, EV.EV.Tr, z => EI.vset4(z, s, k1, k2, k3, k4),
            mv,
            WCP.WC.nwv(WCP.WC.cwv(m0, c, g,
                EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0),
            emv))
      iw =
        EI.insert_wr(d, c, g, src, n, hint, v, N, m0, hdm0, s, k1, k2, k3,
          k4, tb, hh, h, ehh,
          U32.to_nat(U32.add(U32.add(WCP.WC.bcur(v, b), n), 1)), G, C, ids, S,
          ret, beta, cp0, hl, hd, hb, hn, hk3, hk4, hc, htb, hzt, htbz, hoff,
          hsize, hoffs, hoffs_nat, hhh4, hhh30, hlay, hlt, hfit, htot30,
          hsrc30, hn30, hwt, hNwit, eN, psN, hs30, z0, z1, z2, z3, hs_end,
          hdstb30, hbvi30, hcle, hcw, pdN, hsd, hrun, hsq, hst, hside, hx3,
          hsib30, es, esj)
      EI.inv_via(
        EI.vset4(WCP.WC.nwv(
            WCP.WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c,
            g, n, hint, 0), s, k1, k2, k3, k4),
        EI.vset4(mv, s, k1, k2, k3, k4), c, g, G, C,
        U32.to_nat(U32.add(U32.add(WCP.WC.bcur(v, b), n), 1)), e, iw)
    case False{}:
      +e : {EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4)
            == EI.vset4(mv, s, k1, k2, k3, k4) : EV.EV.Tr} =
        Equal.sym(EV.EV.Tr,
          EI.vset4(mv, s, k1, k2, k3, k4),
          EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
          Equal.cong(EV.EV.Tr, EV.EV.Tr, z => EI.vset4(z, s, k1, k2, k3, k4),
            mv, WCP.WC.nwv(m0, src, c, g, n, hint, v), emv))
      iw =
        EI.insert_nw(d, c, g, src, n, hint, v, N, m0, hdm0, s, k1, k2, k3,
          k4, tb, hh, h, ehh,
          U32.to_nat(U32.add(U32.add(WCP.WC.bcur(v, b), n), 1)), G, C, ids, S,
          ret, beta, cp0, inv, invg, wbm, hl, hd, hb, hn, hk3, hk4, hc, htb,
          hzt, htbz, hoff, hsize, hoffs, hoffs_nat, hhh4, hhh30, hlay, hlt,
          hfit, htot30, hsrc30, hn30, hwt, eN, psN, hs30, z0, z1, z2, z3,
          hs_end, hbcur30, hbvi30, hdstb30, hcle, hcw, pdN, hsd, hrun, hside,
          hx3, hsib30, es, esj)
      EI.inv_via(
        EI.vset4(WCP.WC.nwv(m0, src, c, g, n, hint, v), s, k1, k2, k3, k4),
        EI.vset4(mv, s, k1, k2, k3, k4), c, g, G, C,
        U32.to_nat(U32.add(U32.add(WCP.WC.bcur(v, b), n), 1)), e, iw)
