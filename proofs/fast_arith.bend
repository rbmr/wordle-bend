# Correctness of the branchless 0/1 predicates in `src/fast/arith.bend`.
#
# Each predicate is shown equal to a Bool-based reference, turned into 0/1 by
# `FA.b01`. The predicates read the top bit of a wrapping difference, so the
# proofs work on the word level (least significant bit first):
#
# * `FA.msb(m, d, w)` is the last (most significant) bit of a word, or `d` for
#   the empty word. The default `d` is the previous head, which is what lets
#   the recursion over `Word.adc` carry the state.
# * Two carry-chain lemmas relate `msb` of `Word.sub` to `Word.cmp`:
#   `FA.eq_go` (for any a, b: the top bit of a-b or of b-a is set iff a != b)
#   and `FA.lt_go` (for a, b below 2^31: the top bit of a-b is a < b).
import Base
import ./logic.bend as Logic
import ./array.bend as Arr
import ../src/fast/arith.bend as A

# 0/1 encoding of a Bool.
def FA.b01(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

# `c ? x : y`, the reference for `A.sel`.
def FA.pick(c: Bool, x: U32, y: U32) -> U32:
  match c:
    case True{}:
      x
    case False{}:
      y

# ---------------------------------------------------------------------------
# Top bit of a word
# ---------------------------------------------------------------------------

# Last bit of `w`, or `d` when `w` is empty.
def FA.msb(m: Nat, d: Bool, +w: Word(m)) -> Bool:
  match m:
    case 0n:
      d
    case 1n+p:
      match w:
        case WCon{b, t}:
          FA.msb(p, b, t)

# The top bit of an OR is the OR of the top bits.
def FA.msb_or(+m: Nat, +da: Bool, +db: Bool, +a: Word(m), +b: Word(m)) ->
  {FA.msb(m, Bool.or(da, db), Word.or(m, a, b))
   == Bool.or(FA.msb(m, da, a), FA.msb(m, db, b)) : Bool}:
  match m:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{ah, at} WCon{bh, bt}:
          FA.msb_or(p, ah, bh, at, bt)

# `x - 0 == x` on words (the subtraction adds the complement of 0 plus 1).
def FA.adc_zero(+m: Nat, +x: Word(m)) ->
  {Word.adc(m, x, Word.zero(m), True{}, True{}) == x : Word(m)}:
  match m:
    case 0n:
      match x:
        case WNil{}:
          {==}
    case 1n++p:
      match x:
        case WCon{False{}, xt}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, xt, Word.zero(p), True{}, True{}), xt,
            FA.adc_zero(p, xt))
        case WCon{True{}, xt}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w},
            Word.adc(p, xt, Word.zero(p), True{}, True{}), xt,
            FA.adc_zero(p, xt))

# ---------------------------------------------------------------------------
# Shifting right by 31 keeps only the top bit
# ---------------------------------------------------------------------------

# `x >> 31` is the 0/1 word whose only bit is the top bit of `x`.
def FA.shr31(w: Word(32n)) ->
  {U32.shrn(U32{w}, 31n) == U32{WCon{FA.msb(32n, False{}, w), Word.zero(31n)}} : U32}:
  match w:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# Subtracting a 0/1 word from 1 flips it.
def FA.sub1(t: Bool) ->
  {U32.sub(1, U32{WCon{t, Word.zero(31n)}}) == FA.b01(Bool.not(t)) : U32}:
  match t:
    case False{}:
      {==}
    case True{}:
      {==}

# A 0/1 word is its 0/1 U32.
def FA.bit01(t: Bool) ->
  {U32{WCon{t, Word.zero(31n)}} == FA.b01(t) : U32}:
  match t:
    case False{}:
      {==}
    case True{}:
      {==}

# ---------------------------------------------------------------------------
# Equality: the top bit of a-b or of b-a is set iff a != b
# ---------------------------------------------------------------------------

# Carry invariant while scanning two words from the low end: `e` says the
# scanned prefixes are equal. Equal prefixes leave both carries set; unequal
# prefixes leave exactly one of them set.
def FA.invk(e: Bool, k1: Bool, k2: Bool) -> Bool:
  match e:
    case True{}:
      Bool.and(k1, k2)
    case False{}:
      Bool.xor(k1, k2)

# Sum bit and carry of one subtraction step (a + not b + c).
def FA.sbit(a: Bool, b: Bool, c: Bool) -> Bool:
  Arr.Arr.fst(Bool, Bool, Bool.full_add(a, Bool.not(b), c))

def FA.cbit(a: Bool, b: Bool, c: Bool) -> Bool:
  Arr.Arr.snd(Bool, Bool, Bool.full_add(a, Bool.not(b), c))

# Equality of two bits.
def FA.beq(x: Bool, y: Bool) -> Bool:
  match x y:
    case False{} False{}:
      True{}
    case False{} True{}:
      False{}
    case True{} False{}:
      False{}
    case True{} True{}:
      True{}

# One step of the subtraction, with the head and tail exposed.
def FA.msb_step(+p: Nat, d: Bool, ah: Bool, at: Word(p), bh: Bool, bt: Word(p),
    c: Bool) ->
  {FA.msb(1n+p, d, Word.adc(1n+p, WCon{ah, at}, WCon{bh, bt}, True{}, c))
   == FA.msb(p, FA.sbit(ah, bh, c),
        Word.adc(p, at, bt, True{}, FA.cbit(ah, bh, c))) : Bool}:
  match ah bh c:
    case False{} False{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

def FA.or_cong(x1: Bool, x2: Bool, y1: Bool, y2: Bool,
    ex: {x1 == x2 : Bool}, ey: {y1 == y2 : Bool}) ->
  {Bool.or(x1, y1) == Bool.or(x2, y2) : Bool}:
  Equal.trans(Bool, Bool.or(x1, y1), Bool.or(x2, y1), Bool.or(x2, y2),
    Equal.cong(Bool, Bool, z => Bool.or(z, y1), x1, x2, ex),
    Equal.cong(Bool, Bool, z => Bool.or(x2, z), y1, y2, ey))

# The default bits keep `or(d1, d2) == not(e)`.
def FA.step_d(e: Bool, k1: Bool, k2: Bool, ah: Bool, bh: Bool,
    hk: {FA.invk(e, k1, k2) == True{} : Bool}) ->
  {Bool.or(FA.sbit(ah, bh, k1), FA.sbit(bh, ah, k2))
   == Bool.not(Bool.and(e, FA.beq(ah, bh))) : Bool}:
  match e k1 k2 ah bh:
    case False{} False{} False{} False{} False{}:
      Empty.absurd({Bool.or(FA.sbit(False{}, False{}, False{}), FA.sbit(False{}, False{}, False{})) == Bool.not(Bool.and(False{}, FA.beq(False{}, False{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} False{} False{} False{} True{}:
      Empty.absurd({Bool.or(FA.sbit(False{}, True{}, False{}), FA.sbit(True{}, False{}, False{})) == Bool.not(Bool.and(False{}, FA.beq(False{}, True{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} False{} False{} True{} False{}:
      Empty.absurd({Bool.or(FA.sbit(True{}, False{}, False{}), FA.sbit(False{}, True{}, False{})) == Bool.not(Bool.and(False{}, FA.beq(True{}, False{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} False{} False{} True{} True{}:
      Empty.absurd({Bool.or(FA.sbit(True{}, True{}, False{}), FA.sbit(True{}, True{}, False{})) == Bool.not(Bool.and(False{}, FA.beq(True{}, True{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      Empty.absurd({Bool.or(FA.sbit(False{}, False{}, True{}), FA.sbit(False{}, False{}, True{})) == Bool.not(Bool.and(False{}, FA.beq(False{}, False{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} True{} True{} False{} True{}:
      Empty.absurd({Bool.or(FA.sbit(False{}, True{}, True{}), FA.sbit(True{}, False{}, True{})) == Bool.not(Bool.and(False{}, FA.beq(False{}, True{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} True{} True{} True{} False{}:
      Empty.absurd({Bool.or(FA.sbit(True{}, False{}, True{}), FA.sbit(False{}, True{}, True{})) == Bool.not(Bool.and(False{}, FA.beq(True{}, False{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} True{} True{} True{} True{}:
      Empty.absurd({Bool.or(FA.sbit(True{}, True{}, True{}), FA.sbit(True{}, True{}, True{})) == Bool.not(Bool.and(False{}, FA.beq(True{}, True{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} False{} False{} False{}:
      Empty.absurd({Bool.or(FA.sbit(False{}, False{}, False{}), FA.sbit(False{}, False{}, False{})) == Bool.not(Bool.and(True{}, FA.beq(False{}, False{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} False{} False{} True{}:
      Empty.absurd({Bool.or(FA.sbit(False{}, True{}, False{}), FA.sbit(True{}, False{}, False{})) == Bool.not(Bool.and(True{}, FA.beq(False{}, True{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} False{} True{} False{}:
      Empty.absurd({Bool.or(FA.sbit(True{}, False{}, False{}), FA.sbit(False{}, True{}, False{})) == Bool.not(Bool.and(True{}, FA.beq(True{}, False{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} False{} True{} True{}:
      Empty.absurd({Bool.or(FA.sbit(True{}, True{}, False{}), FA.sbit(True{}, True{}, False{})) == Bool.not(Bool.and(True{}, FA.beq(True{}, True{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} True{} False{} False{}:
      Empty.absurd({Bool.or(FA.sbit(False{}, False{}, False{}), FA.sbit(False{}, False{}, True{})) == Bool.not(Bool.and(True{}, FA.beq(False{}, False{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} True{} False{} True{}:
      Empty.absurd({Bool.or(FA.sbit(False{}, True{}, False{}), FA.sbit(True{}, False{}, True{})) == Bool.not(Bool.and(True{}, FA.beq(False{}, True{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} True{} True{} False{}:
      Empty.absurd({Bool.or(FA.sbit(True{}, False{}, False{}), FA.sbit(False{}, True{}, True{})) == Bool.not(Bool.and(True{}, FA.beq(True{}, False{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} True{} True{} True{}:
      Empty.absurd({Bool.or(FA.sbit(True{}, True{}, False{}), FA.sbit(True{}, True{}, True{})) == Bool.not(Bool.and(True{}, FA.beq(True{}, True{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} True{} False{} False{} False{}:
      Empty.absurd({Bool.or(FA.sbit(False{}, False{}, True{}), FA.sbit(False{}, False{}, False{})) == Bool.not(Bool.and(True{}, FA.beq(False{}, False{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} True{} False{} False{} True{}:
      Empty.absurd({Bool.or(FA.sbit(False{}, True{}, True{}), FA.sbit(True{}, False{}, False{})) == Bool.not(Bool.and(True{}, FA.beq(False{}, True{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} True{} False{} True{} False{}:
      Empty.absurd({Bool.or(FA.sbit(True{}, False{}, True{}), FA.sbit(False{}, True{}, False{})) == Bool.not(Bool.and(True{}, FA.beq(True{}, False{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} True{} False{} True{} True{}:
      Empty.absurd({Bool.or(FA.sbit(True{}, True{}, True{}), FA.sbit(True{}, True{}, False{})) == Bool.not(Bool.and(True{}, FA.beq(True{}, True{}))) : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{}:
      {==}

# The carry invariant is preserved.
def FA.step_k(e: Bool, k1: Bool, k2: Bool, ah: Bool, bh: Bool,
    hk: {FA.invk(e, k1, k2) == True{} : Bool}) ->
  {FA.invk(Bool.and(e, FA.beq(ah, bh)), FA.cbit(ah, bh, k1),
     FA.cbit(bh, ah, k2)) == True{} : Bool}:
  match e k1 k2 ah bh:
    case False{} False{} False{} False{} False{}:
      Empty.absurd({FA.invk(Bool.and(False{}, FA.beq(False{}, False{})), FA.cbit(False{}, False{}, False{}), FA.cbit(False{}, False{}, False{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} False{} False{} False{} True{}:
      Empty.absurd({FA.invk(Bool.and(False{}, FA.beq(False{}, True{})), FA.cbit(False{}, True{}, False{}), FA.cbit(True{}, False{}, False{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} False{} False{} True{} False{}:
      Empty.absurd({FA.invk(Bool.and(False{}, FA.beq(True{}, False{})), FA.cbit(True{}, False{}, False{}), FA.cbit(False{}, True{}, False{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} False{} False{} True{} True{}:
      Empty.absurd({FA.invk(Bool.and(False{}, FA.beq(True{}, True{})), FA.cbit(True{}, True{}, False{}), FA.cbit(True{}, True{}, False{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      Empty.absurd({FA.invk(Bool.and(False{}, FA.beq(False{}, False{})), FA.cbit(False{}, False{}, True{}), FA.cbit(False{}, False{}, True{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} True{} True{} False{} True{}:
      Empty.absurd({FA.invk(Bool.and(False{}, FA.beq(False{}, True{})), FA.cbit(False{}, True{}, True{}), FA.cbit(True{}, False{}, True{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} True{} True{} True{} False{}:
      Empty.absurd({FA.invk(Bool.and(False{}, FA.beq(True{}, False{})), FA.cbit(True{}, False{}, True{}), FA.cbit(False{}, True{}, True{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case False{} True{} True{} True{} True{}:
      Empty.absurd({FA.invk(Bool.and(False{}, FA.beq(True{}, True{})), FA.cbit(True{}, True{}, True{}), FA.cbit(True{}, True{}, True{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} False{} False{} False{}:
      Empty.absurd({FA.invk(Bool.and(True{}, FA.beq(False{}, False{})), FA.cbit(False{}, False{}, False{}), FA.cbit(False{}, False{}, False{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} False{} False{} True{}:
      Empty.absurd({FA.invk(Bool.and(True{}, FA.beq(False{}, True{})), FA.cbit(False{}, True{}, False{}), FA.cbit(True{}, False{}, False{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} False{} True{} False{}:
      Empty.absurd({FA.invk(Bool.and(True{}, FA.beq(True{}, False{})), FA.cbit(True{}, False{}, False{}), FA.cbit(False{}, True{}, False{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} False{} True{} True{}:
      Empty.absurd({FA.invk(Bool.and(True{}, FA.beq(True{}, True{})), FA.cbit(True{}, True{}, False{}), FA.cbit(True{}, True{}, False{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} True{} False{} False{}:
      Empty.absurd({FA.invk(Bool.and(True{}, FA.beq(False{}, False{})), FA.cbit(False{}, False{}, False{}), FA.cbit(False{}, False{}, True{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} True{} False{} True{}:
      Empty.absurd({FA.invk(Bool.and(True{}, FA.beq(False{}, True{})), FA.cbit(False{}, True{}, False{}), FA.cbit(True{}, False{}, True{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} True{} True{} False{}:
      Empty.absurd({FA.invk(Bool.and(True{}, FA.beq(True{}, False{})), FA.cbit(True{}, False{}, False{}), FA.cbit(False{}, True{}, True{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} False{} True{} True{} True{}:
      Empty.absurd({FA.invk(Bool.and(True{}, FA.beq(True{}, True{})), FA.cbit(True{}, True{}, False{}), FA.cbit(True{}, True{}, True{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} True{} False{} False{} False{}:
      Empty.absurd({FA.invk(Bool.and(True{}, FA.beq(False{}, False{})), FA.cbit(False{}, False{}, True{}), FA.cbit(False{}, False{}, False{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} True{} False{} False{} True{}:
      Empty.absurd({FA.invk(Bool.and(True{}, FA.beq(False{}, True{})), FA.cbit(False{}, True{}, True{}), FA.cbit(True{}, False{}, False{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} True{} False{} True{} False{}:
      Empty.absurd({FA.invk(Bool.and(True{}, FA.beq(True{}, False{})), FA.cbit(True{}, False{}, True{}), FA.cbit(False{}, True{}, False{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} True{} False{} True{} True{}:
      Empty.absurd({FA.invk(Bool.and(True{}, FA.beq(True{}, True{})), FA.cbit(True{}, True{}, True{}), FA.cbit(True{}, True{}, False{})) == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{}:
      {==}

# Comparison of heads folded into the tail comparison.
def FA.eq_fin(e: Bool, ah: Bool, bh: Bool, t: Cmp) ->
  {Bool.not(Bool.and(Bool.and(e, FA.beq(ah, bh)), Cmp.is_eq(t)))
   == Bool.not(Bool.and(e, Cmp.is_eq(Word.cmp.fin(ah, bh, t)))) : Bool}:
  match e ah bh t:
    case False{} False{} False{} LT{}:
      {==}
    case False{} False{} False{} EQ{}:
      {==}
    case False{} False{} False{} GT{}:
      {==}
    case False{} False{} True{} LT{}:
      {==}
    case False{} False{} True{} EQ{}:
      {==}
    case False{} False{} True{} GT{}:
      {==}
    case False{} True{} False{} LT{}:
      {==}
    case False{} True{} False{} EQ{}:
      {==}
    case False{} True{} False{} GT{}:
      {==}
    case False{} True{} True{} LT{}:
      {==}
    case False{} True{} True{} EQ{}:
      {==}
    case False{} True{} True{} GT{}:
      {==}
    case True{} False{} False{} LT{}:
      {==}
    case True{} False{} False{} EQ{}:
      {==}
    case True{} False{} False{} GT{}:
      {==}
    case True{} False{} True{} LT{}:
      {==}
    case True{} False{} True{} EQ{}:
      {==}
    case True{} False{} True{} GT{}:
      {==}
    case True{} True{} False{} LT{}:
      {==}
    case True{} True{} False{} EQ{}:
      {==}
    case True{} True{} False{} GT{}:
      {==}
    case True{} True{} True{} LT{}:
      {==}
    case True{} True{} True{} EQ{}:
      {==}
    case True{} True{} True{} GT{}:
      {==}

# Scan two words: the top bit of a-b or of b-a is set iff a and b differ.
def FA.eq_go(+m: Nat, +d1: Bool, +d2: Bool, +a: Word(m), +b: Word(m), +e: Bool,
    +k1: Bool, +k2: Bool,
    hd: {Bool.or(d1, d2) == Bool.not(e) : Bool},
    +hk: {FA.invk(e, k1, k2) == True{} : Bool}) ->
  {Bool.or(FA.msb(m, d1, Word.adc(m, a, b, True{}, k1)),
           FA.msb(m, d2, Word.adc(m, b, a, True{}, k2)))
   == Bool.not(Bool.and(e, Cmp.is_eq(Word.cmp(m, a, b)))) : Bool}:
  match m:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          match e:
            case False{}:
              hd
            case True{}:
              hd
    case 1n++p:
      match a b:
        case WCon{ah, at} WCon{bh, bt}:
          Equal.trans(Bool,
            Bool.or(FA.msb(1n+p, d1, Word.adc(1n+p, WCon{ah, at}, WCon{bh, bt}, True{}, k1)),
                    FA.msb(1n+p, d2, Word.adc(1n+p, WCon{bh, bt}, WCon{ah, at}, True{}, k2))),
            Bool.or(FA.msb(p, FA.sbit(ah, bh, k1), Word.adc(p, at, bt, True{}, FA.cbit(ah, bh, k1))),
                    FA.msb(p, FA.sbit(bh, ah, k2), Word.adc(p, bt, at, True{}, FA.cbit(bh, ah, k2)))),
            Bool.not(Bool.and(e, Cmp.is_eq(Word.cmp.fin(ah, bh, Word.cmp(p, at, bt))))),
            FA.or_cong(
              FA.msb(1n+p, d1, Word.adc(1n+p, WCon{ah, at}, WCon{bh, bt}, True{}, k1)),
              FA.msb(p, FA.sbit(ah, bh, k1), Word.adc(p, at, bt, True{}, FA.cbit(ah, bh, k1))),
              FA.msb(1n+p, d2, Word.adc(1n+p, WCon{bh, bt}, WCon{ah, at}, True{}, k2)),
              FA.msb(p, FA.sbit(bh, ah, k2), Word.adc(p, bt, at, True{}, FA.cbit(bh, ah, k2))),
              FA.msb_step(p, d1, ah, at, bh, bt, k1),
              FA.msb_step(p, d2, bh, bt, ah, at, k2)),
            Equal.trans(Bool,
              Bool.or(FA.msb(p, FA.sbit(ah, bh, k1), Word.adc(p, at, bt, True{}, FA.cbit(ah, bh, k1))),
                      FA.msb(p, FA.sbit(bh, ah, k2), Word.adc(p, bt, at, True{}, FA.cbit(bh, ah, k2)))),
              Bool.not(Bool.and(Bool.and(e, FA.beq(ah, bh)), Cmp.is_eq(Word.cmp(p, at, bt)))),
              Bool.not(Bool.and(e, Cmp.is_eq(Word.cmp.fin(ah, bh, Word.cmp(p, at, bt))))),
              FA.eq_go(p, FA.sbit(ah, bh, k1), FA.sbit(bh, ah, k2), at, bt,
                Bool.and(e, FA.beq(ah, bh)), FA.cbit(ah, bh, k1), FA.cbit(bh, ah, k2),
                FA.step_d(e, k1, k2, ah, bh, hk),
                FA.step_k(e, k1, k2, ah, bh, hk)),
              FA.eq_fin(e, ah, bh, Word.cmp(p, at, bt))))

# The top bits of a-b and b-a, for whole words, against `Word.cmp`.
def FA.core_eq(+wa: Word(32n), +wb: Word(32n)) ->
  {Bool.or(FA.msb(32n, False{}, Word.adc(32n, wa, wb, True{}, True{})),
           FA.msb(32n, False{}, Word.adc(32n, wb, wa, True{}, True{})))
   == Bool.not(Cmp.is_eq(Word.cmp(32n, wa, wb))) : Bool}:
  FA.eq_go(32n, False{}, False{}, wa, wb, True{}, True{}, True{}, {==}, {==})

# ---------------------------------------------------------------------------
# Finishing a predicate: shift by 31, optionally flip
# ---------------------------------------------------------------------------

def FA.not_not01(x: Bool) -> {FA.b01(Bool.not(Bool.not(x))) == FA.b01(x) : U32}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

# `x >> 31` is the 0/1 encoding of `t` when the top bit of `w` is `t`.
def FA.fin_shr(+w: Word(32n), t: Bool,
    ht: {FA.msb(32n, False{}, w) == t : Bool}) ->
  {U32.shrn(U32{w}, 31n) == FA.b01(t) : U32}:
  Equal.trans(U32, U32.shrn(U32{w}, 31n),
    U32{WCon{FA.msb(32n, False{}, w), Word.zero(31n)}}, FA.b01(t),
    FA.shr31(w),
    Equal.trans(U32,
      U32{WCon{FA.msb(32n, False{}, w), Word.zero(31n)}},
      U32{WCon{t, Word.zero(31n)}}, FA.b01(t),
      Equal.cong(Bool, U32, x => U32{WCon{x, Word.zero(31n)}},
        FA.msb(32n, False{}, w), t, ht),
      FA.bit01(t)))

# `1 - (x >> 31)` is the 0/1 encoding of `not t`.
def FA.fin_sub1(+w: Word(32n), t: Bool,
    ht: {FA.msb(32n, False{}, w) == t : Bool}) ->
  {U32.sub(1, U32.shrn(U32{w}, 31n)) == FA.b01(Bool.not(t)) : U32}:
  Equal.trans(U32, U32.sub(1, U32.shrn(U32{w}, 31n)),
    U32.sub(1, U32{WCon{t, Word.zero(31n)}}), FA.b01(Bool.not(t)),
    Equal.trans(U32, U32.sub(1, U32.shrn(U32{w}, 31n)),
      U32.sub(1, U32{WCon{FA.msb(32n, False{}, w), Word.zero(31n)}}),
      U32.sub(1, U32{WCon{t, Word.zero(31n)}}),
      Equal.cong(U32, U32, x => U32.sub(1, x), U32.shrn(U32{w}, 31n),
        U32{WCon{FA.msb(32n, False{}, w), Word.zero(31n)}}, FA.shr31(w)),
      Equal.cong(Bool, U32, x => U32.sub(1, U32{WCon{x, Word.zero(31n)}}),
        FA.msb(32n, False{}, w), t, ht)),
    FA.sub1(t))

# The top bit of `or(d1, d2)` from the top bits of `d1` and `d2`.
def FA.msb_or32(+d1: Word(32n), +d2: Word(32n)) ->
  {FA.msb(32n, False{}, Word.or(32n, d1, d2))
   == Bool.or(FA.msb(32n, False{}, d1), FA.msb(32n, False{}, d2)) : Bool}:
  FA.msb_or(32n, False{}, False{}, d1, d2)

# ---------------------------------------------------------------------------
# eq01, ne01, nz
# ---------------------------------------------------------------------------

def FA.ne01_core(+wa: Word(32n), +wb: Word(32n)) ->
  {FA.msb(32n, False{}, Word.or(32n, Word.adc(32n, wa, wb, True{}, True{}),
                                     Word.adc(32n, wb, wa, True{}, True{})))
   == Bool.not(Cmp.is_eq(Word.cmp(32n, wa, wb))) : Bool}:
  Equal.trans(Bool,
    FA.msb(32n, False{}, Word.or(32n, Word.adc(32n, wa, wb, True{}, True{}),
                                      Word.adc(32n, wb, wa, True{}, True{}))),
    Bool.or(FA.msb(32n, False{}, Word.adc(32n, wa, wb, True{}, True{})),
            FA.msb(32n, False{}, Word.adc(32n, wb, wa, True{}, True{}))),
    Bool.not(Cmp.is_eq(Word.cmp(32n, wa, wb))),
    FA.msb_or32(Word.adc(32n, wa, wb, True{}, True{}),
                Word.adc(32n, wb, wa, True{}, True{})),
    FA.core_eq(wa, wb))

def FA.ne01_eq(+a: U32, +b: U32) ->
  {A.ne01(a, b) == FA.b01(Bool.not(U32.is_eq(a, b))) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      FA.fin_shr(Word.or(32n, Word.adc(32n, wa, wb, True{}, True{}),
                              Word.adc(32n, wb, wa, True{}, True{})),
        Bool.not(Cmp.is_eq(Word.cmp(32n, wa, wb))), FA.ne01_core(wa, wb))

def FA.eq01_eq(+a: U32, +b: U32) ->
  {A.eq01(a, b) == FA.b01(U32.is_eq(a, b)) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.trans(U32,
        U32.sub(1, U32.shrn(U32{Word.or(32n, Word.adc(32n, wa, wb, True{}, True{}),
                                             Word.adc(32n, wb, wa, True{}, True{}))}, 31n)),
        FA.b01(Bool.not(Bool.not(Cmp.is_eq(Word.cmp(32n, wa, wb))))),
        FA.b01(Cmp.is_eq(Word.cmp(32n, wa, wb))),
        FA.fin_sub1(Word.or(32n, Word.adc(32n, wa, wb, True{}, True{}),
                                 Word.adc(32n, wb, wa, True{}, True{})),
          Bool.not(Cmp.is_eq(Word.cmp(32n, wa, wb))), FA.ne01_core(wa, wb)),
        FA.not_not01(Cmp.is_eq(Word.cmp(32n, wa, wb))))

# x != 0: `x - 0 == x` turns the pair of differences into x and 0 - x.
def FA.nz_core(+w: Word(32n)) ->
  {FA.msb(32n, False{}, Word.or(32n, w,
      Word.adc(32n, Word.zero(32n), w, True{}, True{})))
   == Bool.not(Cmp.is_eq(Word.cmp(32n, w, Word.zero(32n)))) : Bool}:
  Equal.trans(Bool,
    FA.msb(32n, False{}, Word.or(32n, w,
      Word.adc(32n, Word.zero(32n), w, True{}, True{}))),
    Bool.or(FA.msb(32n, False{}, Word.adc(32n, w, Word.zero(32n), True{}, True{})),
            FA.msb(32n, False{}, Word.adc(32n, Word.zero(32n), w, True{}, True{}))),
    Bool.not(Cmp.is_eq(Word.cmp(32n, w, Word.zero(32n)))),
    Equal.trans(Bool,
      FA.msb(32n, False{}, Word.or(32n, w,
        Word.adc(32n, Word.zero(32n), w, True{}, True{}))),
      Bool.or(FA.msb(32n, False{}, w),
        FA.msb(32n, False{}, Word.adc(32n, Word.zero(32n), w, True{}, True{}))),
      Bool.or(FA.msb(32n, False{}, Word.adc(32n, w, Word.zero(32n), True{}, True{})),
        FA.msb(32n, False{}, Word.adc(32n, Word.zero(32n), w, True{}, True{}))),
      FA.msb_or32(w, Word.adc(32n, Word.zero(32n), w, True{}, True{})),
      FA.or_cong(FA.msb(32n, False{}, w),
        FA.msb(32n, False{}, Word.adc(32n, w, Word.zero(32n), True{}, True{})),
        FA.msb(32n, False{}, Word.adc(32n, Word.zero(32n), w, True{}, True{})),
        FA.msb(32n, False{}, Word.adc(32n, Word.zero(32n), w, True{}, True{})),
        Equal.sym(Bool,
          FA.msb(32n, False{}, Word.adc(32n, w, Word.zero(32n), True{}, True{})),
          FA.msb(32n, False{}, w),
          Equal.cong(Word(32n), Bool, x => FA.msb(32n, False{}, x),
            Word.adc(32n, w, Word.zero(32n), True{}, True{}), w,
            FA.adc_zero(32n, w))),
        {==})),
    FA.core_eq(w, Word.zero(32n)))

def FA.nz_eq(+x: U32) ->
  {A.nz(x) == FA.b01(Bool.not(U32.is_eq(x, 0))) : U32}:
  match x:
    case U32{+w}:
      FA.fin_shr(Word.or(32n, w, Word.adc(32n, Word.zero(32n), w, True{}, True{})),
        Bool.not(Cmp.is_eq(Word.cmp(32n, w, Word.zero(32n)))), FA.nz_core(w))

# ---------------------------------------------------------------------------
# Order: the top bit of a-b is a < b when both are below 2^31
# ---------------------------------------------------------------------------

# Carry out of a subtraction step as a function of the comparison of the rest:
# a smaller tail forces no carry, a larger one forces a carry, an equal tail
# passes the incoming carry through.
def FA.cc(c: Cmp, k: Bool) -> Bool:
  match c:
    case LT{}:
      False{}
    case EQ{}:
      k
    case GT{}:
      True{}

# Folding one head pair into the carry/compare relation.
def FA.lt_fin(ah: Bool, bh: Bool, c: Bool, t: Cmp) ->
  {Bool.not(FA.cc(t, FA.cbit(ah, bh, c)))
   == Bool.not(FA.cc(Word.cmp.fin(ah, bh, t), c)) : Bool}:
  match ah bh c t:
    case False{} False{} False{} LT{}:
      {==}
    case False{} False{} False{} EQ{}:
      {==}
    case False{} False{} False{} GT{}:
      {==}
    case False{} False{} True{} LT{}:
      {==}
    case False{} False{} True{} EQ{}:
      {==}
    case False{} False{} True{} GT{}:
      {==}
    case False{} True{} False{} LT{}:
      {==}
    case False{} True{} False{} EQ{}:
      {==}
    case False{} True{} False{} GT{}:
      {==}
    case False{} True{} True{} LT{}:
      {==}
    case False{} True{} True{} EQ{}:
      {==}
    case False{} True{} True{} GT{}:
      {==}
    case True{} False{} False{} LT{}:
      {==}
    case True{} False{} False{} EQ{}:
      {==}
    case True{} False{} False{} GT{}:
      {==}
    case True{} False{} True{} LT{}:
      {==}
    case True{} False{} True{} EQ{}:
      {==}
    case True{} False{} True{} GT{}:
      {==}
    case True{} True{} False{} LT{}:
      {==}
    case True{} True{} False{} EQ{}:
      {==}
    case True{} True{} False{} GT{}:
      {==}
    case True{} True{} True{} LT{}:
      {==}
    case True{} True{} True{} EQ{}:
      {==}
    case True{} True{} True{} GT{}:
      {==}

# Base case: both defaults are the (false) top bits.
def FA.lt_base(da: Bool, db: Bool, cp: Bool,
    ha: {da == False{} : Bool}, hb: {db == False{} : Bool}) ->
  {FA.sbit(da, db, cp) == Bool.not(FA.cbit(da, db, cp)) : Bool}:
  match da db cp:
    case False{} False{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} True{} False{}:
      Empty.absurd({FA.sbit(False{}, True{}, False{}) == Bool.not(FA.cbit(False{}, True{}, False{})) : Bool}, Logic.Proof.true_ne_false(hb))
    case False{} True{} True{}:
      Empty.absurd({FA.sbit(False{}, True{}, True{}) == Bool.not(FA.cbit(False{}, True{}, True{})) : Bool}, Logic.Proof.true_ne_false(hb))
    case True{} False{} False{}:
      Empty.absurd({FA.sbit(True{}, False{}, False{}) == Bool.not(FA.cbit(True{}, False{}, False{})) : Bool}, Logic.Proof.true_ne_false(ha))
    case True{} False{} True{}:
      Empty.absurd({FA.sbit(True{}, False{}, True{}) == Bool.not(FA.cbit(True{}, False{}, True{})) : Bool}, Logic.Proof.true_ne_false(ha))
    case True{} True{} False{}:
      Empty.absurd({FA.sbit(True{}, True{}, False{}) == Bool.not(FA.cbit(True{}, True{}, False{})) : Bool}, Logic.Proof.true_ne_false(ha))
    case True{} True{} True{}:
      Empty.absurd({FA.sbit(True{}, True{}, True{}) == Bool.not(FA.cbit(True{}, True{}, True{})) : Bool}, Logic.Proof.true_ne_false(ha))

# Scan two words whose top bits (default included) are false: the top bit of
# a-b is `not (carry out)`, where the carry out is read off `Word.cmp`.
def FA.lt_go(+m: Nat, +da: Bool, +db: Bool, +cp: Bool, +a: Word(m), +b: Word(m),
    ha: {FA.msb(m, da, a) == False{} : Bool},
    hb: {FA.msb(m, db, b) == False{} : Bool}) ->
  {FA.msb(m, FA.sbit(da, db, cp),
      Word.adc(m, a, b, True{}, FA.cbit(da, db, cp)))
   == Bool.not(FA.cc(Word.cmp(m, a, b), FA.cbit(da, db, cp))) : Bool}:
  match m:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          FA.lt_base(da, db, cp, ha, hb)
    case 1n++p:
      match a b:
        case WCon{ah, at} WCon{bh, bt}:
          Equal.trans(Bool,
            FA.msb(1n+p, FA.sbit(da, db, cp),
              Word.adc(1n+p, WCon{ah, at}, WCon{bh, bt}, True{}, FA.cbit(da, db, cp))),
            FA.msb(p, FA.sbit(ah, bh, FA.cbit(da, db, cp)),
              Word.adc(p, at, bt, True{}, FA.cbit(ah, bh, FA.cbit(da, db, cp)))),
            Bool.not(FA.cc(Word.cmp.fin(ah, bh, Word.cmp(p, at, bt)), FA.cbit(da, db, cp))),
            FA.msb_step(p, FA.sbit(da, db, cp), ah, at, bh, bt, FA.cbit(da, db, cp)),
            Equal.trans(Bool,
              FA.msb(p, FA.sbit(ah, bh, FA.cbit(da, db, cp)),
                Word.adc(p, at, bt, True{}, FA.cbit(ah, bh, FA.cbit(da, db, cp)))),
              Bool.not(FA.cc(Word.cmp(p, at, bt), FA.cbit(ah, bh, FA.cbit(da, db, cp)))),
              Bool.not(FA.cc(Word.cmp.fin(ah, bh, Word.cmp(p, at, bt)), FA.cbit(da, db, cp))),
              FA.lt_go(p, ah, bh, FA.cbit(da, db, cp), at, bt, ha, hb),
              FA.lt_fin(ah, bh, FA.cbit(da, db, cp), Word.cmp(p, at, bt))))

# The carry-out view for the whole subtraction is `Cmp.is_lt`.
def FA.not_cc_true(c: Cmp) -> {Bool.not(FA.cc(c, True{})) == Cmp.is_lt(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def FA.core_lt(+wa: Word(32n), +wb: Word(32n),
    ha: {FA.msb(32n, False{}, wa) == False{} : Bool},
    hb: {FA.msb(32n, False{}, wb) == False{} : Bool}) ->
  {FA.msb(32n, False{}, Word.adc(32n, wa, wb, True{}, True{}))
   == Cmp.is_lt(Word.cmp(32n, wa, wb)) : Bool}:
  Equal.trans(Bool,
    FA.msb(32n, False{}, Word.adc(32n, wa, wb, True{}, True{})),
    Bool.not(FA.cc(Word.cmp(32n, wa, wb), True{})),
    Cmp.is_lt(Word.cmp(32n, wa, wb)),
    FA.lt_go(32n, False{}, False{}, True{}, wa, wb, ha, hb),
    FA.not_cc_true(Word.cmp(32n, wa, wb)))

# ---------------------------------------------------------------------------
# From `a < 2^31` to a false top bit
# ---------------------------------------------------------------------------

# With the position equal to the last one, `Arr.word_bit` is the top bit.
def FA.bit_msb(+p: Nat, +d: Bool, +w: Word(1n+p)) ->
  {Arr.Arr.word_bit(p, 1n+p, w) == FA.msb(1n+p, d, w) : Bool}:
  match p:
    case 0n:
      match w:
        case WCon{b, t}:
          {==}
    case 1n++q:
      match w:
        case WCon{b, t}:
          FA.bit_msb(q, b, t)

# Everything from position `m` on of an `m`-bit word is zero.
def FA.zero_from_full(+m: Nat, +w: Word(m)) ->
  {Arr.Arr.word_zero_from(m, m, w) == True{} : Bool}:
  match m:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{b, t}:
          FA.zero_from_full(p, t)

def FA.lt_hyp(+w: Word(32n),
    h: {Cmp.is_lt(Word.cmp(32n, w, Arr.Arr.pow2_word(31n, 32n))) == True{} : Bool}) ->
  {FA.msb(32n, False{}, w) == False{} : Bool}:
  Equal.trans(Bool, FA.msb(32n, False{}, w),
    Arr.Arr.word_bit(31n, 32n, w), False{},
    Equal.sym(Bool, Arr.Arr.word_bit(31n, 32n, w), FA.msb(32n, False{}, w),
      FA.bit_msb(31n, False{}, w)),
    Arr.Arr.bool_not_true(Arr.Arr.word_bit(31n, 32n, w),
      Equal.trans(Bool, Bool.not(Arr.Arr.word_bit(31n, 32n, w)),
        Cmp.is_lt(Word.cmp(32n, w, Arr.Arr.pow2_word(31n, 32n))), True{},
        Equal.sym(Bool, Cmp.is_lt(Word.cmp(32n, w, Arr.Arr.pow2_word(31n, 32n))),
          Bool.not(Arr.Arr.word_bit(31n, 32n, w)),
          Arr.Arr.word_cmp_pow2_bit(31n, 32n, w, FA.zero_from_full(32n, w), {==})),
        h)))

# ---------------------------------------------------------------------------
# lt01, ge01, gt01b
# ---------------------------------------------------------------------------

def FA.not_lt_ge(c: Cmp) -> {Bool.not(Cmp.is_lt(c)) == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# Comparison seen from the other side.
def FA.cflip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

def FA.fin_flip(ah: Bool, bh: Bool, t: Cmp) ->
  {Word.cmp.fin(bh, ah, FA.cflip(t)) == FA.cflip(Word.cmp.fin(ah, bh, t)) : Cmp}:
  match ah bh t:
    case False{} False{} LT{}:
      {==}
    case False{} False{} EQ{}:
      {==}
    case False{} False{} GT{}:
      {==}
    case False{} True{} LT{}:
      {==}
    case False{} True{} EQ{}:
      {==}
    case False{} True{} GT{}:
      {==}
    case True{} False{} LT{}:
      {==}
    case True{} False{} EQ{}:
      {==}
    case True{} False{} GT{}:
      {==}
    case True{} True{} LT{}:
      {==}
    case True{} True{} EQ{}:
      {==}
    case True{} True{} GT{}:
      {==}

def FA.cmp_flip(+m: Nat, +a: Word(m), +b: Word(m)) ->
  {Word.cmp(m, b, a) == FA.cflip(Word.cmp(m, a, b)) : Cmp}:
  match m:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{ah, at} WCon{bh, bt}:
          Equal.trans(Cmp,
            Word.cmp.fin(bh, ah, Word.cmp(p, bt, at)),
            Word.cmp.fin(bh, ah, FA.cflip(Word.cmp(p, at, bt))),
            FA.cflip(Word.cmp.fin(ah, bh, Word.cmp(p, at, bt))),
            Equal.cong(Cmp, Cmp, t => Word.cmp.fin(bh, ah, t),
              Word.cmp(p, bt, at), FA.cflip(Word.cmp(p, at, bt)),
              FA.cmp_flip(p, at, bt)),
            FA.fin_flip(ah, bh, Word.cmp(p, at, bt)))

def FA.lt_flip_gt(c: Cmp) -> {Cmp.is_lt(FA.cflip(c)) == Cmp.is_gt(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# Hypothesis on a U32 as a false top bit of its word.
def FA.lt_hyp_u32(+a: U32,
    h: {U32.is_lt(a, 2147483648) == True{} : Bool}) ->
  {FA.msb(32n, False{}, Arr.Arr.u32_word(a)) == False{} : Bool}:
  match a:
    case U32{+w}:
      FA.lt_hyp(w, h)

def FA.lt01_eq(+a: U32, +b: U32,
    ha: {U32.is_lt(a, 2147483648) == True{} : Bool},
    hb: {U32.is_lt(b, 2147483648) == True{} : Bool}) ->
  {A.lt01(a, b) == FA.b01(U32.is_lt(a, b)) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      FA.fin_shr(Word.adc(32n, wa, wb, True{}, True{}),
        Cmp.is_lt(Word.cmp(32n, wa, wb)),
        FA.core_lt(wa, wb, FA.lt_hyp(wa, ha), FA.lt_hyp(wb, hb)))

def FA.ge01_eq(+a: U32, +b: U32,
    ha: {U32.is_lt(a, 2147483648) == True{} : Bool},
    hb: {U32.is_lt(b, 2147483648) == True{} : Bool}) ->
  {A.ge01(a, b) == FA.b01(U32.is_ge(a, b)) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.trans(U32,
        U32.sub(1, U32.shrn(U32{Word.adc(32n, wa, wb, True{}, True{})}, 31n)),
        FA.b01(Bool.not(Cmp.is_lt(Word.cmp(32n, wa, wb)))),
        FA.b01(Cmp.is_ge(Word.cmp(32n, wa, wb))),
        FA.fin_sub1(Word.adc(32n, wa, wb, True{}, True{}),
          Cmp.is_lt(Word.cmp(32n, wa, wb)),
          FA.core_lt(wa, wb, FA.lt_hyp(wa, ha), FA.lt_hyp(wb, hb))),
        Equal.cong(Bool, U32, x => FA.b01(x),
          Bool.not(Cmp.is_lt(Word.cmp(32n, wa, wb))),
          Cmp.is_ge(Word.cmp(32n, wa, wb)),
          FA.not_lt_ge(Word.cmp(32n, wa, wb))))

def FA.gt01b_eq(+a: U32, +b: U32,
    ha: {U32.is_lt(a, 2147483648) == True{} : Bool},
    hb: {U32.is_lt(b, 2147483648) == True{} : Bool}) ->
  {A.gt01b(a, b) == FA.b01(U32.is_gt(a, b)) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.trans(U32,
        U32.shrn(U32{Word.adc(32n, wb, wa, True{}, True{})}, 31n),
        FA.b01(Cmp.is_lt(Word.cmp(32n, wb, wa))),
        FA.b01(Cmp.is_gt(Word.cmp(32n, wa, wb))),
        FA.fin_shr(Word.adc(32n, wb, wa, True{}, True{}),
          Cmp.is_lt(Word.cmp(32n, wb, wa)),
          FA.core_lt(wb, wa, FA.lt_hyp(wb, hb), FA.lt_hyp(wa, ha))),
        Equal.trans(U32,
          FA.b01(Cmp.is_lt(Word.cmp(32n, wb, wa))),
          FA.b01(Cmp.is_lt(FA.cflip(Word.cmp(32n, wa, wb)))),
          FA.b01(Cmp.is_gt(Word.cmp(32n, wa, wb))),
          Equal.cong(Cmp, U32, c => FA.b01(Cmp.is_lt(c)),
            Word.cmp(32n, wb, wa), FA.cflip(Word.cmp(32n, wa, wb)),
            FA.cmp_flip(32n, wa, wb)),
          Equal.cong(Bool, U32, x => FA.b01(x),
            Cmp.is_lt(FA.cflip(Word.cmp(32n, wa, wb))),
            Cmp.is_gt(Word.cmp(32n, wa, wb)),
            FA.lt_flip_gt(Word.cmp(32n, wa, wb)))))

# ---------------------------------------------------------------------------
# sel
# ---------------------------------------------------------------------------

# 0 + x == x on words.
def FA.add_zero_l(+m: Nat, +x: Word(m)) ->
  {Word.adc(m, Word.zero(m), x, False{}, False{}) == x : Word(m)}:
  match m:
    case 0n:
      match x:
        case WNil{}:
          {==}
    case 1n++p:
      match x:
        case WCon{False{}, xt}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, Word.zero(p), xt, False{}, False{}), xt,
            FA.add_zero_l(p, xt))
        case WCon{True{}, xt}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w},
            Word.adc(p, Word.zero(p), xt, False{}, False{}), xt,
            FA.add_zero_l(p, xt))

# x + 0 == x on words.
def FA.add_zero_r(+m: Nat, +x: Word(m)) ->
  {Word.adc(m, x, Word.zero(m), False{}, False{}) == x : Word(m)}:
  match m:
    case 0n:
      match x:
        case WNil{}:
          {==}
    case 1n++p:
      match x:
        case WCon{False{}, xt}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, xt, Word.zero(p), False{}, False{}), xt,
            FA.add_zero_r(p, xt))
        case WCon{True{}, xt}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w},
            Word.adc(p, xt, Word.zero(p), False{}, False{}), xt,
            FA.add_zero_r(p, xt))

# y + (x - y) == x on words, scanning with carries c1 for the subtraction and
# `not c1` for the addition.
def FA.add_sub(+m: Nat, +x: Word(m), +y: Word(m), +c1: Bool) ->
  {Word.adc(m, y, Word.adc(m, x, y, True{}, c1), False{}, Bool.not(c1))
   == x : Word(m)}:
  match m:
    case 0n:
      match x y:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match x y c1:
        case WCon{False{}, xt} WCon{False{}, yt} False{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, yt, Word.adc(p, xt, yt, True{}, False{}), False{}, True{}), xt,
            FA.add_sub(p, xt, yt, False{}))
        case WCon{False{}, xt} WCon{False{}, yt} True{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, yt, Word.adc(p, xt, yt, True{}, True{}), False{}, False{}), xt,
            FA.add_sub(p, xt, yt, True{}))
        case WCon{False{}, xt} WCon{True{}, yt} False{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, yt, Word.adc(p, xt, yt, True{}, False{}), False{}, True{}), xt,
            FA.add_sub(p, xt, yt, False{}))
        case WCon{False{}, xt} WCon{True{}, yt} True{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, yt, Word.adc(p, xt, yt, True{}, False{}), False{}, True{}), xt,
            FA.add_sub(p, xt, yt, False{}))
        case WCon{True{}, xt} WCon{False{}, yt} False{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w},
            Word.adc(p, yt, Word.adc(p, xt, yt, True{}, True{}), False{}, False{}), xt,
            FA.add_sub(p, xt, yt, True{}))
        case WCon{True{}, xt} WCon{False{}, yt} True{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w},
            Word.adc(p, yt, Word.adc(p, xt, yt, True{}, True{}), False{}, False{}), xt,
            FA.add_sub(p, xt, yt, True{}))
        case WCon{True{}, xt} WCon{True{}, yt} False{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w},
            Word.adc(p, yt, Word.adc(p, xt, yt, True{}, False{}), False{}, True{}), xt,
            FA.add_sub(p, xt, yt, False{}))
        case WCon{True{}, xt} WCon{True{}, yt} True{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w},
            Word.adc(p, yt, Word.adc(p, xt, yt, True{}, True{}), False{}, False{}), xt,
            FA.add_sub(p, xt, yt, True{}))

# 1 * d == d on words (the product adds d to a zero accumulator once).
def FA.mul_one(+w: Word(32n)) ->
  {Word.mul(32n, Arr.Arr.u32_word(1), w) == w : Word(32n)}:
  FA.add_zero_l(32n, w)

def FA.sel_false(+x: U32, +y: U32) -> {A.sel(0, x, y) == y : U32}:
  match x y:
    case U32{+wx} U32{+wy}:
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.adc(32n, wy, Word.zero(32n), False{}, False{}), wy,
        FA.add_zero_r(32n, wy))

def FA.sel_true(+x: U32, +y: U32) -> {A.sel(1, x, y) == x : U32}:
  match x y:
    case U32{+wx} U32{+wy}:
      Equal.trans(U32,
        A.sel(1, U32{wx}, U32{wy}),
        U32{Word.adc(32n, wy, Word.adc(32n, wx, wy, True{}, True{}), False{}, False{})},
        U32{wx},
        Equal.cong(Word(32n), U32, w => U32{Word.adc(32n, wy, w, False{}, False{})},
          Word.mul(32n, Arr.Arr.u32_word(1), Word.adc(32n, wx, wy, True{}, True{})),
          Word.adc(32n, wx, wy, True{}, True{}),
          FA.mul_one(Word.adc(32n, wx, wy, True{}, True{}))),
        Equal.cong(Word(32n), U32, w => U32{w},
          Word.adc(32n, wy, Word.adc(32n, wx, wy, True{}, True{}), False{}, False{}),
          wx, FA.add_sub(32n, wx, wy, True{})))

def FA.sel_b01(c: Bool, +x: U32, +y: U32) ->
  {A.sel(FA.b01(c), x, y) == FA.pick(c, x, y) : U32}:
  match c:
    case True{}:
      FA.sel_true(x, y)
    case False{}:
      FA.sel_false(x, y)
