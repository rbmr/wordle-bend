# The `U32` index bridge for the packed fill.
#
# The fill proves the packed model with `Nat` word indices; the count machine
# reads it with `U32.shrn(..., 2)` and `U32.and(..., 3)`.  This file relates
# the two: shifting a word right twice is the `Nat` high part, masking the two
# low bits is the low part.
import Base
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_tbl.bend as FT
import ./classbound_nat.bend as CB

# `half` is the high part of a `Nat` written in binary, one bit down.  It is
# `Word.shr` on the bit list, expressed on `Nat` so the fill's indices can be
# reasoned about without a division theory.
def IX.half(+n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n:
      0n
    case 2n+q:
      1n+IX.half(q)

def IX.half_double(+n: Nat) -> {IX.half(Nat.double(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, IX.half(Nat.double(p)), p,
        IX.half_double(p))

def IX.half_one_double(+n: Nat) ->
  {IX.half(Nat.add(1n, Nat.double(n))) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z,
        IX.half(Nat.add(1n, Nat.double(p))), p,
        IX.half_one_double(p))

# Shifting a word right by one appends a zero at the top and drops the low
# bit; its `Nat` value is the high part of the old value.
def IX.shr_pad_to_nat(+p: Nat, +t: Word(p)) ->
  {Word.to_nat(1n+p, Word.shr.pad(p, t)) == Word.to_nat(p, t) : Nat}:
  match p t:
    case 0n WNil{}:
      {==}
    case 1n+pp WCon{False{}, tt}:
      Equal.cong(Nat, Nat, z => Nat.double(z),
        Word.to_nat(1n+pp, Word.shr.pad(pp, tt)), Word.to_nat(pp, tt),
        IX.shr_pad_to_nat(pp, tt))
    case 1n+pp WCon{True{}, tt}:
      Equal.cong(Nat, Nat, z => Nat.add(1n, Nat.double(z)),
        Word.to_nat(1n+pp, Word.shr.pad(pp, tt)), Word.to_nat(pp, tt),
        IX.shr_pad_to_nat(pp, tt))

def IX.shr_to_nat(+m: Nat, +w: Word(m)) ->
  {Word.to_nat(m, Word.shr(m, w)) == IX.half(Word.to_nat(m, w)) : Nat}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      Equal.trans(Nat,
        Word.to_nat(1n+p, Word.shr(1n+p, WCon{False{}, t})),
        Word.to_nat(p, t),
        IX.half(Word.to_nat(1n+p, WCon{False{}, t})),
        IX.shr_pad_to_nat(p, t),
        Equal.sym(Nat, IX.half(Nat.double(Word.to_nat(p, t))),
          Word.to_nat(p, t), IX.half_double(Word.to_nat(p, t))))
    case 1n+p WCon{True{}, t}:
      Equal.trans(Nat,
        Word.to_nat(1n+p, Word.shr(1n+p, WCon{True{}, t})),
        Word.to_nat(p, t),
        IX.half(Word.to_nat(1n+p, WCon{True{}, t})),
        IX.shr_pad_to_nat(p, t),
        Equal.sym(Nat, IX.half(Nat.add(1n, Nat.double(Word.to_nat(p, t)))),
          Word.to_nat(p, t), IX.half_one_double(Word.to_nat(p, t))))

# The low two bits, structurally.  `mod4(4+q) = mod4(q)`.
def IX.mod4(+n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n:
      1n
    case 2n:
      2n
    case 3n:
      3n
    case 4n+q:
      IX.mod4(q)

def IX.mod4_zero() -> {IX.mod4(0n) == 0n : Nat}: {==}
def IX.mod4_one() -> {IX.mod4(1n) == 1n : Nat}: {==}
def IX.mod4_two() -> {IX.mod4(2n) == 2n : Nat}: {==}
def IX.mod4_three() -> {IX.mod4(3n) == 3n : Nat}: {==}

# A multiple of four plus a residue has the residue's low bits.
def IX.mod4_add4(+a: Nat, +j: Nat) ->
  {IX.mod4(Nat.add(Nat.mul(a, 4n), j)) == IX.mod4(j) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      IX.mod4_add4(p, j)

# The high part of four times `a` plus a literal residue `0..3` is `a`.
def IX.half_half_add4(+x: Nat) ->
  {IX.half(IX.half(Nat.add(4n, x)))
   == Nat.add(1n, IX.half(IX.half(x))) : Nat}:
  {==}

def IX.hh4_0(+a: Nat) ->
  {IX.half(IX.half(Nat.add(Nat.mul(a, 4n), 0n))) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat,
        IX.half(IX.half(Nat.add(Nat.mul(1n+p, 4n), 0n))),
        Nat.add(1n, IX.half(IX.half(Nat.add(Nat.mul(p, 4n), 0n)))),
        Nat.add(1n, p),
        IX.half_half_add4(Nat.add(Nat.mul(p, 4n), 0n)),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z),
          IX.half(IX.half(Nat.add(Nat.mul(p, 4n), 0n))), p,
          IX.hh4_0(p)))

def IX.hh4_1(+a: Nat) ->
  {IX.half(IX.half(Nat.add(Nat.mul(a, 4n), 1n))) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat,
        IX.half(IX.half(Nat.add(Nat.mul(1n+p, 4n), 1n))),
        Nat.add(1n, IX.half(IX.half(Nat.add(Nat.mul(p, 4n), 1n)))),
        Nat.add(1n, p),
        IX.half_half_add4(Nat.add(Nat.mul(p, 4n), 1n)),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z),
          IX.half(IX.half(Nat.add(Nat.mul(p, 4n), 1n))), p,
          IX.hh4_1(p)))

def IX.hh4_2(+a: Nat) ->
  {IX.half(IX.half(Nat.add(Nat.mul(a, 4n), 2n))) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat,
        IX.half(IX.half(Nat.add(Nat.mul(1n+p, 4n), 2n))),
        Nat.add(1n, IX.half(IX.half(Nat.add(Nat.mul(p, 4n), 2n)))),
        Nat.add(1n, p),
        IX.half_half_add4(Nat.add(Nat.mul(p, 4n), 2n)),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z),
          IX.half(IX.half(Nat.add(Nat.mul(p, 4n), 2n))), p,
          IX.hh4_2(p)))

def IX.hh4_3(+a: Nat) ->
  {IX.half(IX.half(Nat.add(Nat.mul(a, 4n), 3n))) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat,
        IX.half(IX.half(Nat.add(Nat.mul(1n+p, 4n), 3n))),
        Nat.add(1n, IX.half(IX.half(Nat.add(Nat.mul(p, 4n), 3n)))),
        Nat.add(1n, p),
        IX.half_half_add4(Nat.add(Nat.mul(p, 4n), 3n)),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z),
          IX.half(IX.half(Nat.add(Nat.mul(p, 4n), 3n))), p,
          IX.hh4_3(p)))

def IX.mod4_lt4(+n: Nat) ->
  {Nat.is_lt(IX.mod4(n), 4n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+q:
      IX.mod4_lt4(q)

# Base-four decomposition: `n = 4*half(half n) + mod4 n`.
def IX.decomp(+n: Nat) ->
  {Nat.add(Nat.mul(IX.half(IX.half(n)), 4n), IX.mod4(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+q:
      Equal.trans(Nat,
        Nat.add(Nat.mul(IX.half(IX.half(4n+q)), 4n), IX.mod4(4n+q)),
        Nat.add(4n, Nat.add(Nat.mul(IX.half(IX.half(q)), 4n), IX.mod4(q))),
        Nat.add(4n, q),
        {==},
        Equal.cong(Nat, Nat, z => Nat.add(4n, z),
          Nat.add(Nat.mul(IX.half(IX.half(q)), 4n), IX.mod4(q)), q,
          IX.decomp(q)))

# Shifting a `U32` right twice is the `Nat` high part, two bits down.
def IX.shr2_to_nat(+u: U32) ->
  {U32.to_nat(U32.shrn(u, 2n))
   == IX.half(IX.half(U32.to_nat(u))) : Nat}:
  match u:
    case U32{w}:
      +h1 : {U32.to_nat(U32.shr(U32{w}))
            == IX.half(U32.to_nat(U32{w})) : Nat} =
        IX.shr_to_nat(32n, w)
      +h2 : {U32.to_nat(U32.shr(U32.shr(U32{w})))
            == IX.half(U32.to_nat(U32.shr(U32{w}))) : Nat} =
        IX.shr_to_nat(32n, Word.shr(32n, w))
      Equal.trans(Nat,
        U32.to_nat(U32.shrn(U32{w}, 2n)),
        IX.half(U32.to_nat(U32.shr(U32{w}))),
        IX.half(IX.half(U32.to_nat(U32{w}))),
        h2,
        Equal.cong(Nat, Nat, z => IX.half(z),
          U32.to_nat(U32.shr(U32{w})), IX.half(U32.to_nat(U32{w})), h1))

# `Nat.mul(4, a)` in the fill's own order: `a` copies of four.
def IX.mul4_comm(+a: Nat) -> {Nat.mul(4n, a) == Nat.mul(a, 4n) : Nat}:
  CB.CB.mul_comm(4n, a)

# ---------------------------------------------------------------------------
# The machine's byte index `(fb + ci) & 3`
# ---------------------------------------------------------------------------
#
# The count machine reads the packed table at the flat slot `fb + ci` and takes
# byte `(fb + ci) & 3` of word `(fb + ci) >> 2`.  The fill writes the codes at
# slots `4*tb .. 4*(tb+words)-1`, so with `fb = 4*tb` the flat slot is
# `4*(tb+w) + j` and the byte index is the literal `j`.  These lemmas turn the
# machine's `U32.and(..., 3)` into that literal.
#
# The proof is an induction on the `Nat` that `from_nat` builds: adding four to
# a word leaves its low two bits alone (`inc` four times), so the mask sees the
# same two bits.  `and` on the all-zero high part of the mask is the zero word
# (`Arr.word_and_zero_r`), which is why both sides collapse to the same
# constructor form.

def IX.and30_inc(+t: Word(30n)) ->
  {Word.and(30n, Word.inc(30n, t), Word.zero(30n))
   == Word.and(30n, t, Word.zero(30n)) : Word(30n)}:
  Equal.trans(Word(30n),
    Word.and(30n, Word.inc(30n, t), Word.zero(30n)),
    Word.zero(30n),
    Word.and(30n, t, Word.zero(30n)),
    Arr.Arr.word_and_zero_r(30n, Word.inc(30n, t)),
    Equal.sym(Word(30n), Word.and(30n, t, Word.zero(30n)),
      Word.zero(30n), Arr.Arr.word_and_zero_r(30n, t)))

def IX.and3_inc4_w(+w: Word(32n)) ->
  {U32.and(U32.inc(U32.inc(U32.inc(U32.inc(U32{w})))), 3)
   == U32.and(U32{w}, 3) : U32}:
  match w:
    case WCon{False{}, WCon{False{}, t}}:
      +ec : {WCon{False{}, WCon{False{}, Word.and(30n, Word.inc(30n, t),
                    Word.zero(30n))}}
             == WCon{False{}, WCon{False{}, Word.and(30n, t, Word.zero(30n))}}
             : Word(32n)} =
        Equal.cong(Word(30n), Word(32n), z => WCon{False{}, WCon{False{}, z}},
          Word.and(30n, Word.inc(30n, t), Word.zero(30n)),
          Word.and(30n, t, Word.zero(30n)), IX.and30_inc(t))
      Equal.cong(Word(32n), U32, x => U32{x},
        WCon{False{}, WCon{False{},
          Word.and(30n, Word.inc(30n, t), Word.zero(30n))}},
        WCon{False{}, WCon{False{}, Word.and(30n, t, Word.zero(30n))}}, ec)
    case WCon{False{}, WCon{True{}, t}}:
      +ec : {WCon{False{}, WCon{True{}, Word.and(30n, Word.inc(30n, t),
                    Word.zero(30n))}}
             == WCon{False{}, WCon{True{}, Word.and(30n, t, Word.zero(30n))}}
             : Word(32n)} =
        Equal.cong(Word(30n), Word(32n), z => WCon{False{}, WCon{True{}, z}},
          Word.and(30n, Word.inc(30n, t), Word.zero(30n)),
          Word.and(30n, t, Word.zero(30n)), IX.and30_inc(t))
      Equal.cong(Word(32n), U32, x => U32{x},
        WCon{False{}, WCon{True{},
          Word.and(30n, Word.inc(30n, t), Word.zero(30n))}},
        WCon{False{}, WCon{True{}, Word.and(30n, t, Word.zero(30n))}}, ec)
    case WCon{True{}, WCon{False{}, t}}:
      +ec : {WCon{True{}, WCon{False{}, Word.and(30n, Word.inc(30n, t),
                    Word.zero(30n))}}
             == WCon{True{}, WCon{False{}, Word.and(30n, t, Word.zero(30n))}}
             : Word(32n)} =
        Equal.cong(Word(30n), Word(32n), z => WCon{True{}, WCon{False{}, z}},
          Word.and(30n, Word.inc(30n, t), Word.zero(30n)),
          Word.and(30n, t, Word.zero(30n)), IX.and30_inc(t))
      Equal.cong(Word(32n), U32, x => U32{x},
        WCon{True{}, WCon{False{},
          Word.and(30n, Word.inc(30n, t), Word.zero(30n))}},
        WCon{True{}, WCon{False{}, Word.and(30n, t, Word.zero(30n))}}, ec)
    case WCon{True{}, WCon{True{}, t}}:
      +ec : {WCon{True{}, WCon{True{}, Word.and(30n, Word.inc(30n, t),
                    Word.zero(30n))}}
             == WCon{True{}, WCon{True{}, Word.and(30n, t, Word.zero(30n))}}
             : Word(32n)} =
        Equal.cong(Word(30n), Word(32n), z => WCon{True{}, WCon{True{}, z}},
          Word.and(30n, Word.inc(30n, t), Word.zero(30n)),
          Word.and(30n, t, Word.zero(30n)), IX.and30_inc(t))
      Equal.cong(Word(32n), U32, x => U32{x},
        WCon{True{}, WCon{True{},
          Word.and(30n, Word.inc(30n, t), Word.zero(30n))}},
        WCon{True{}, WCon{True{}, Word.and(30n, t, Word.zero(30n))}}, ec)

def IX.and3_inc4(+x: U32) ->
  {U32.and(U32.inc(U32.inc(U32.inc(U32.inc(x)))), 3)
   == U32.and(x, 3) : U32}:
  match x:
    case U32{w}:
      IX.and3_inc4_w(w)

def IX.and3_mul4_0(+a: Nat) ->
  {U32.and(U32.from_nat(Nat.add(Nat.mul(a, 4n), 0n)), 3)
   == U32.from_nat(0n) : U32}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      +e : {U32.from_nat(Nat.add(Nat.mul(1n+p, 4n), 0n))
            == U32.inc(U32.inc(U32.inc(U32.inc(
                 U32.from_nat(Nat.add(Nat.mul(p, 4n), 0n)))))) : U32} = {==}
      Equal.trans(U32,
        U32.and(U32.from_nat(Nat.add(Nat.mul(1n+p, 4n), 0n)), 3),
        U32.and(U32.inc(U32.inc(U32.inc(U32.inc(
          U32.from_nat(Nat.add(Nat.mul(p, 4n), 0n)))))), 3),
        U32.from_nat(0n),
        Equal.cong(U32, U32, z => U32.and(z, 3),
          U32.from_nat(Nat.add(Nat.mul(1n+p, 4n), 0n)),
          U32.inc(U32.inc(U32.inc(U32.inc(
            U32.from_nat(Nat.add(Nat.mul(p, 4n), 0n)))))), e),
        Equal.trans(U32,
          U32.and(U32.inc(U32.inc(U32.inc(U32.inc(
            U32.from_nat(Nat.add(Nat.mul(p, 4n), 0n)))))), 3),
          U32.and(U32.from_nat(Nat.add(Nat.mul(p, 4n), 0n)), 3),
          U32.from_nat(0n),
          IX.and3_inc4(U32.from_nat(Nat.add(Nat.mul(p, 4n), 0n))),
          IX.and3_mul4_0(p)))

def IX.and3_mul4_1(+a: Nat) ->
  {U32.and(U32.from_nat(Nat.add(Nat.mul(a, 4n), 1n)), 3)
   == U32.from_nat(1n) : U32}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      +e : {U32.from_nat(Nat.add(Nat.mul(1n+p, 4n), 1n))
            == U32.inc(U32.inc(U32.inc(U32.inc(
                 U32.from_nat(Nat.add(Nat.mul(p, 4n), 1n)))))) : U32} = {==}
      Equal.trans(U32,
        U32.and(U32.from_nat(Nat.add(Nat.mul(1n+p, 4n), 1n)), 3),
        U32.and(U32.inc(U32.inc(U32.inc(U32.inc(
          U32.from_nat(Nat.add(Nat.mul(p, 4n), 1n)))))), 3),
        U32.from_nat(1n),
        Equal.cong(U32, U32, z => U32.and(z, 3),
          U32.from_nat(Nat.add(Nat.mul(1n+p, 4n), 1n)),
          U32.inc(U32.inc(U32.inc(U32.inc(
            U32.from_nat(Nat.add(Nat.mul(p, 4n), 1n)))))), e),
        Equal.trans(U32,
          U32.and(U32.inc(U32.inc(U32.inc(U32.inc(
            U32.from_nat(Nat.add(Nat.mul(p, 4n), 1n)))))), 3),
          U32.and(U32.from_nat(Nat.add(Nat.mul(p, 4n), 1n)), 3),
          U32.from_nat(1n),
          IX.and3_inc4(U32.from_nat(Nat.add(Nat.mul(p, 4n), 1n))),
          IX.and3_mul4_1(p)))

def IX.and3_mul4_2(+a: Nat) ->
  {U32.and(U32.from_nat(Nat.add(Nat.mul(a, 4n), 2n)), 3)
   == U32.from_nat(2n) : U32}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      +e : {U32.from_nat(Nat.add(Nat.mul(1n+p, 4n), 2n))
            == U32.inc(U32.inc(U32.inc(U32.inc(
                 U32.from_nat(Nat.add(Nat.mul(p, 4n), 2n)))))) : U32} = {==}
      Equal.trans(U32,
        U32.and(U32.from_nat(Nat.add(Nat.mul(1n+p, 4n), 2n)), 3),
        U32.and(U32.inc(U32.inc(U32.inc(U32.inc(
          U32.from_nat(Nat.add(Nat.mul(p, 4n), 2n)))))), 3),
        U32.from_nat(2n),
        Equal.cong(U32, U32, z => U32.and(z, 3),
          U32.from_nat(Nat.add(Nat.mul(1n+p, 4n), 2n)),
          U32.inc(U32.inc(U32.inc(U32.inc(
            U32.from_nat(Nat.add(Nat.mul(p, 4n), 2n)))))), e),
        Equal.trans(U32,
          U32.and(U32.inc(U32.inc(U32.inc(U32.inc(
            U32.from_nat(Nat.add(Nat.mul(p, 4n), 2n)))))), 3),
          U32.and(U32.from_nat(Nat.add(Nat.mul(p, 4n), 2n)), 3),
          U32.from_nat(2n),
          IX.and3_inc4(U32.from_nat(Nat.add(Nat.mul(p, 4n), 2n))),
          IX.and3_mul4_2(p)))

def IX.and3_mul4_3(+a: Nat) ->
  {U32.and(U32.from_nat(Nat.add(Nat.mul(a, 4n), 3n)), 3)
   == U32.from_nat(3n) : U32}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      +e : {U32.from_nat(Nat.add(Nat.mul(1n+p, 4n), 3n))
            == U32.inc(U32.inc(U32.inc(U32.inc(
                 U32.from_nat(Nat.add(Nat.mul(p, 4n), 3n)))))) : U32} = {==}
      Equal.trans(U32,
        U32.and(U32.from_nat(Nat.add(Nat.mul(1n+p, 4n), 3n)), 3),
        U32.and(U32.inc(U32.inc(U32.inc(U32.inc(
          U32.from_nat(Nat.add(Nat.mul(p, 4n), 3n)))))), 3),
        U32.from_nat(3n),
        Equal.cong(U32, U32, z => U32.and(z, 3),
          U32.from_nat(Nat.add(Nat.mul(1n+p, 4n), 3n)),
          U32.inc(U32.inc(U32.inc(U32.inc(
            U32.from_nat(Nat.add(Nat.mul(p, 4n), 3n)))))), e),
        Equal.trans(U32,
          U32.and(U32.inc(U32.inc(U32.inc(U32.inc(
            U32.from_nat(Nat.add(Nat.mul(p, 4n), 3n)))))), 3),
          U32.and(U32.from_nat(Nat.add(Nat.mul(p, 4n), 3n)), 3),
          U32.from_nat(3n),
          IX.and3_inc4(U32.from_nat(Nat.add(Nat.mul(p, 4n), 3n))),
          IX.and3_mul4_3(p)))

# ---------------------------------------------------------------------------
# The word index `(fb + ci) >> 2`
# ---------------------------------------------------------------------------
#
# With `fb = 4*tb` and the base-four split `ci = 4*w + j` (`IX.decomp`), the
# machine's word index is `tb + w` and its byte index is `j`.  `hh4_add` is the
# `Nat` half: shifting a four-times multiple right twice is the multiple.

# `half(half(4*tb + n)) = tb + half(half n)`.
def IX.hh4_add(+tb: Nat, +n: Nat) ->
  {IX.half(IX.half(Nat.add(Nat.mul(tb, 4n), n)))
   == Nat.add(tb, IX.half(IX.half(n))) : Nat}:
  match tb:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat,
        IX.half(IX.half(Nat.add(Nat.mul(1n+p, 4n), n))),
        Nat.add(1n, IX.half(IX.half(Nat.add(Nat.mul(p, 4n), n)))),
        Nat.add(1n+p, IX.half(IX.half(n))),
        IX.half_half_add4(Nat.add(Nat.mul(p, 4n), n)),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z),
          IX.half(IX.half(Nat.add(Nat.mul(p, 4n), n))),
          Nat.add(p, IX.half(IX.half(n))),
          IX.hh4_add(p, n)))

# `4*(tb+w) + j = 4*tb + ci` when `4*w + j = ci`.
def IX.slot_split(+tb: Nat, +w: Nat, +j: Nat, +ci: Nat,
    +e: {Nat.add(Nat.mul(w, 4n), j) == ci : Nat}) ->
  {Nat.add(Nat.mul(Nat.add(tb, w), 4n), j)
   == Nat.add(Nat.mul(tb, 4n), ci) : Nat}:
  +emul : {Nat.mul(Nat.add(tb, w), 4n)
           == Nat.add(Nat.mul(tb, 4n), Nat.mul(w, 4n)) : Nat} =
    CB.CB.mul_add_l(tb, w, 4n)
  +e1 : {Nat.add(Nat.mul(Nat.add(tb, w), 4n), j)
         == Nat.add(Nat.add(Nat.mul(tb, 4n), Nat.mul(w, 4n)), j) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, j),
      Nat.mul(Nat.add(tb, w), 4n),
      Nat.add(Nat.mul(tb, 4n), Nat.mul(w, 4n)), emul)
  +e2 : {Nat.add(Nat.add(Nat.mul(tb, 4n), Nat.mul(w, 4n)), j)
         == Nat.add(Nat.mul(tb, 4n), Nat.add(Nat.mul(w, 4n), j)) : Nat} =
    NatProof.NatPrf.add_assoc(Nat.mul(tb, 4n), Nat.mul(w, 4n), j)
  +e3 : {Nat.add(Nat.mul(tb, 4n), Nat.add(Nat.mul(w, 4n), j))
         == Nat.add(Nat.mul(tb, 4n), ci) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(tb, 4n), z),
      Nat.add(Nat.mul(w, 4n), j), ci, e)
  Equal.trans(Nat,
    Nat.add(Nat.mul(Nat.add(tb, w), 4n), j),
    Nat.add(Nat.add(Nat.mul(tb, 4n), Nat.mul(w, 4n)), j),
    Nat.add(Nat.mul(tb, 4n), ci),
    e1,
    Equal.trans(Nat,
      Nat.add(Nat.add(Nat.mul(tb, 4n), Nat.mul(w, 4n)), j),
      Nat.add(Nat.mul(tb, 4n), Nat.add(Nat.mul(w, 4n), j)),
      Nat.add(Nat.mul(tb, 4n), ci), e2, e3))

# The machine's byte index at the fill's slot is the literal residue.
def IX.and3_slot_0(+tb: Nat, +w: Nat, +ci: Nat,
    +e: {Nat.add(Nat.mul(w, 4n), 0n) == ci : Nat}) ->
  {U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)
   == U32.from_nat(0n) : U32}:
  +es : {Nat.add(Nat.mul(tb, 4n), ci)
         == Nat.add(Nat.mul(Nat.add(tb, w), 4n), 0n) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.mul(Nat.add(tb, w), 4n), 0n),
      Nat.add(Nat.mul(tb, 4n), ci), IX.slot_split(tb, w, 0n, ci, e))
  Equal.trans(U32,
    U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3),
    U32.and(U32.from_nat(Nat.add(Nat.mul(Nat.add(tb, w), 4n), 0n)), 3),
    U32.from_nat(0n),
    Equal.cong(Nat, U32, z => U32.and(U32.from_nat(z), 3),
      Nat.add(Nat.mul(tb, 4n), ci),
      Nat.add(Nat.mul(Nat.add(tb, w), 4n), 0n), es),
    IX.and3_mul4_0(Nat.add(tb, w)))

def IX.and3_slot_1(+tb: Nat, +w: Nat, +ci: Nat,
    +e: {Nat.add(Nat.mul(w, 4n), 1n) == ci : Nat}) ->
  {U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)
   == U32.from_nat(1n) : U32}:
  +es : {Nat.add(Nat.mul(tb, 4n), ci)
         == Nat.add(Nat.mul(Nat.add(tb, w), 4n), 1n) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.mul(Nat.add(tb, w), 4n), 1n),
      Nat.add(Nat.mul(tb, 4n), ci), IX.slot_split(tb, w, 1n, ci, e))
  Equal.trans(U32,
    U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3),
    U32.and(U32.from_nat(Nat.add(Nat.mul(Nat.add(tb, w), 4n), 1n)), 3),
    U32.from_nat(1n),
    Equal.cong(Nat, U32, z => U32.and(U32.from_nat(z), 3),
      Nat.add(Nat.mul(tb, 4n), ci),
      Nat.add(Nat.mul(Nat.add(tb, w), 4n), 1n), es),
    IX.and3_mul4_1(Nat.add(tb, w)))

def IX.and3_slot_2(+tb: Nat, +w: Nat, +ci: Nat,
    +e: {Nat.add(Nat.mul(w, 4n), 2n) == ci : Nat}) ->
  {U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)
   == U32.from_nat(2n) : U32}:
  +es : {Nat.add(Nat.mul(tb, 4n), ci)
         == Nat.add(Nat.mul(Nat.add(tb, w), 4n), 2n) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.mul(Nat.add(tb, w), 4n), 2n),
      Nat.add(Nat.mul(tb, 4n), ci), IX.slot_split(tb, w, 2n, ci, e))
  Equal.trans(U32,
    U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3),
    U32.and(U32.from_nat(Nat.add(Nat.mul(Nat.add(tb, w), 4n), 2n)), 3),
    U32.from_nat(2n),
    Equal.cong(Nat, U32, z => U32.and(U32.from_nat(z), 3),
      Nat.add(Nat.mul(tb, 4n), ci),
      Nat.add(Nat.mul(Nat.add(tb, w), 4n), 2n), es),
    IX.and3_mul4_2(Nat.add(tb, w)))

def IX.and3_slot_3(+tb: Nat, +w: Nat, +ci: Nat,
    +e: {Nat.add(Nat.mul(w, 4n), 3n) == ci : Nat}) ->
  {U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)
   == U32.from_nat(3n) : U32}:
  +es : {Nat.add(Nat.mul(tb, 4n), ci)
         == Nat.add(Nat.mul(Nat.add(tb, w), 4n), 3n) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.mul(Nat.add(tb, w), 4n), 3n),
      Nat.add(Nat.mul(tb, 4n), ci), IX.slot_split(tb, w, 3n, ci, e))
  Equal.trans(U32,
    U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3),
    U32.and(U32.from_nat(Nat.add(Nat.mul(Nat.add(tb, w), 4n), 3n)), 3),
    U32.from_nat(3n),
    Equal.cong(Nat, U32, z => U32.and(U32.from_nat(z), 3),
      Nat.add(Nat.mul(tb, 4n), ci),
      Nat.add(Nat.mul(Nat.add(tb, w), 4n), 3n), es),
    IX.and3_mul4_3(Nat.add(tb, w)))

# The machine's word index at the fill's slot: `to_nat((4*tb + ci) >> 2)`.
def IX.word_index(+tb: Nat, +ci: Nat, +d: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hslot: {Nat.is_lt(Nat.add(Nat.mul(4n, tb), ci), FT.FT.pow2(d))
             == True{} : Bool}) ->
  {U32.to_nat(U32.shrn(U32.add(U32.from_nat(Nat.mul(4n, tb)),
        U32.from_nat(ci)), 2n))
   == Nat.add(tb, IX.half(IX.half(ci))) : Nat}:
  +eadd : {U32.add(U32.from_nat(Nat.mul(4n, tb)), U32.from_nat(ci))
           == U32.from_nat(Nat.add(Nat.mul(4n, tb), ci)) : U32} =
    FT.FT.u32_add_from_nat(Nat.mul(4n, tb), ci)
  +etn : {U32.to_nat(U32.from_nat(Nat.add(Nat.mul(4n, tb), ci)))
          == Nat.add(Nat.mul(4n, tb), ci) : Nat} =
    FT.FT.u32_to_nat_from_nat(d, Nat.add(Nat.mul(4n, tb), ci), hd, hslot)
  +hn1 : {U32.to_nat(U32.add(U32.from_nat(Nat.mul(4n, tb)), U32.from_nat(ci)))
          == Nat.add(Nat.mul(4n, tb), ci) : Nat} =
    Equal.trans(Nat,
      U32.to_nat(U32.add(U32.from_nat(Nat.mul(4n, tb)), U32.from_nat(ci))),
      U32.to_nat(U32.from_nat(Nat.add(Nat.mul(4n, tb), ci))),
      Nat.add(Nat.mul(4n, tb), ci),
      Equal.cong(U32, Nat, z => U32.to_nat(z),
        U32.add(U32.from_nat(Nat.mul(4n, tb)), U32.from_nat(ci)),
        U32.from_nat(Nat.add(Nat.mul(4n, tb), ci)), eadd),
      etn)
  +hn2 : {U32.to_nat(U32.shrn(U32.add(U32.from_nat(Nat.mul(4n, tb)),
             U32.from_nat(ci)), 2n))
          == IX.half(IX.half(Nat.add(Nat.mul(4n, tb), ci))) : Nat} =
    Equal.trans(Nat,
      U32.to_nat(U32.shrn(U32.add(U32.from_nat(Nat.mul(4n, tb)),
        U32.from_nat(ci)), 2n)),
      IX.half(IX.half(U32.to_nat(U32.add(U32.from_nat(Nat.mul(4n, tb)),
        U32.from_nat(ci))))),
      IX.half(IX.half(Nat.add(Nat.mul(4n, tb), ci))),
      IX.shr2_to_nat(U32.add(U32.from_nat(Nat.mul(4n, tb)),
        U32.from_nat(ci))),
      Equal.cong(Nat, Nat, z => IX.half(IX.half(z)),
        U32.to_nat(U32.add(U32.from_nat(Nat.mul(4n, tb)),
          U32.from_nat(ci))),
        Nat.add(Nat.mul(4n, tb), ci), hn1))
  +ecomm : {Nat.add(Nat.mul(4n, tb), ci) == Nat.add(Nat.mul(tb, 4n), ci)
            : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, ci),
      Nat.mul(4n, tb), Nat.mul(tb, 4n), IX.mul4_comm(tb))
  +hn3 : {IX.half(IX.half(Nat.add(Nat.mul(4n, tb), ci)))
          == Nat.add(tb, IX.half(IX.half(ci))) : Nat} =
    Equal.trans(Nat,
      IX.half(IX.half(Nat.add(Nat.mul(4n, tb), ci))),
      IX.half(IX.half(Nat.add(Nat.mul(tb, 4n), ci))),
      Nat.add(tb, IX.half(IX.half(ci))),
      Equal.cong(Nat, Nat, z => IX.half(IX.half(z)),
        Nat.add(Nat.mul(4n, tb), ci), Nat.add(Nat.mul(tb, 4n), ci), ecomm),
      IX.hh4_add(tb, ci))
  Equal.trans(Nat,
    U32.to_nat(U32.shrn(U32.add(U32.from_nat(Nat.mul(4n, tb)),
      U32.from_nat(ci)), 2n)),
    IX.half(IX.half(Nat.add(Nat.mul(4n, tb), ci))),
    Nat.add(tb, IX.half(IX.half(ci))),
    hn2, hn3)

# The four literal residues.
def IX.mod4_lit0(+a: Nat) ->
  {IX.mod4(Nat.add(Nat.mul(a, 4n), 0n)) == 0n : Nat}:
  Equal.trans(Nat, IX.mod4(Nat.add(Nat.mul(a, 4n), 0n)), IX.mod4(0n), 0n,
    IX.mod4_add4(a, 0n), IX.mod4_zero())

def IX.mod4_lit1(+a: Nat) ->
  {IX.mod4(Nat.add(Nat.mul(a, 4n), 1n)) == 1n : Nat}:
  Equal.trans(Nat, IX.mod4(Nat.add(Nat.mul(a, 4n), 1n)), IX.mod4(1n), 1n,
    IX.mod4_add4(a, 1n), IX.mod4_one())

def IX.mod4_lit2(+a: Nat) ->
  {IX.mod4(Nat.add(Nat.mul(a, 4n), 2n)) == 2n : Nat}:
  Equal.trans(Nat, IX.mod4(Nat.add(Nat.mul(a, 4n), 2n)), IX.mod4(2n), 2n,
    IX.mod4_add4(a, 2n), IX.mod4_two())

def IX.mod4_lit3(+a: Nat) ->
  {IX.mod4(Nat.add(Nat.mul(a, 4n), 3n)) == 3n : Nat}:
  Equal.trans(Nat, IX.mod4(Nat.add(Nat.mul(a, 4n), 3n)), IX.mod4(3n), 3n,
    IX.mod4_add4(a, 3n), IX.mod4_three())
