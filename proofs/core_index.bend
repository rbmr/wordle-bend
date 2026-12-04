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
