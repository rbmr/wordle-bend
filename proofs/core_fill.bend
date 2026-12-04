# Packed-table read and fill arithmetic.
#
# The packed table stores four 8-bit response codes per `U32`, little byte
# first.  The machine reads byte `i & 3` of word `i >> 2` with the
# constant-shift select of `src/core/packed.bend` (`Packed.byte`).  This file
# proves the two arithmetic pieces the fill needs:
#
#  * `FL.add_sub_cancel`: `(b - a) + a = b` for 32-bit words.  The compiled
#    byte select computes an odd byte as `w + (shr8(w) - w)`; this identity is
#    what makes the select return the byte instead of an unreduced sum.
#  * `FL.byte0` .. `FL.byte3`: the four byte cases of `Packed.byte`, each equal
#    to `and(shrn(w, 8*b), 255)`.  With these the packed fill can be stated in
#    terms of shifted 8-bit fields.
#  * `FL.shrn_or`: shifting right distributes over `or`, the first step of the
#    four-field pack lemma.
#
# Nothing here changes the runtime layout or calls the machine; the file is
# imported by `PROOF.bend`.
import Base
import ../src/core/packed.bend as Packed
import ./array.bend as Arr
import ./core_arith.bend as CA
import ./fast_tbl.bend as FT
import ./fast_fb5.bend as FF5

# ---------------------------------------------------------------- add/sub ---

# One bit of `a + (b - a)`.  The outer sum bit is the bit of `b`, and the outer
# carry is the complement of the inner subtraction carry.  Both are closed
# Bool checks over the 8 combinations.
def FL.bit(x: Bool, y: Bool, +c: Bool) ->
  {Pair.fst(Bool, Bool,
     Bool.full_add(x, Pair.fst(Bool, Bool, Bool.full_add(y, Bool.not(x), c)),
       Bool.not(c))) == y : Bool}:
  match x y c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def FL.carry(x: Bool, y: Bool, +c: Bool) ->
  {Pair.snd(Bool, Bool,
     Bool.full_add(x, Pair.fst(Bool, Bool, Bool.full_add(y, Bool.not(x), c)),
       Bool.not(c)))
   == Bool.not(Pair.snd(Bool, Bool, Bool.full_add(y, Bool.not(x), c))) : Bool}:
  match x y c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

# The definitional unfoldings of one bit of `b - a + c` and of the outer
# `a + (b - a + c)`.  The statements use `Pair.fst`/`Pair.snd` so that matching
# the three Bools lets the checker reduce `full_add`, `adc.con` and the pair
# projections to the same constructor.
def FL.inner(pp: Nat, +x: Bool, +at: Word(pp), +y: Bool, +bt: Word(pp),
    +c: Bool) ->
  {Word.adc(1n+pp, WCon{y, bt}, WCon{x, at}, True{}, c)
   == WCon{Pair.fst(Bool, Bool, Bool.full_add(y, Bool.not(x), c)),
           Word.adc(pp, bt, at, True{},
             Pair.snd(Bool, Bool, Bool.full_add(y, Bool.not(x), c)))}
   : Word(1n+pp)}:
  match x y c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def FL.outer(pp: Nat, +x: Bool, +at: Word(pp), +y: Bool, +bt: Word(pp),
    +c: Bool) ->
  {Word.adc(1n+pp, WCon{x, at},
     WCon{Pair.fst(Bool, Bool, Bool.full_add(y, Bool.not(x), c)),
          Word.adc(pp, bt, at, True{},
            Pair.snd(Bool, Bool, Bool.full_add(y, Bool.not(x), c)))},
     False{}, Bool.not(c))
   == WCon{Pair.fst(Bool, Bool,
       Bool.full_add(x, Pair.fst(Bool, Bool, Bool.full_add(y, Bool.not(x), c)),
         Bool.not(c))),
     Word.adc(pp, at,
       Word.adc(pp, bt, at, True{},
         Pair.snd(Bool, Bool, Bool.full_add(y, Bool.not(x), c))),
       False{},
       Pair.snd(Bool, Bool,
         Bool.full_add(x, Pair.fst(Bool, Bool, Bool.full_add(y, Bool.not(x), c)),
           Bool.not(c))))}
   : Word(1n+pp)}:
  match x y c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

# `(b - a) + a = b` at every width, by the carry invariant above.
def FL.adc_chain(p: Nat, +a: Word(p), +b: Word(p), +c: Bool) ->
  {Word.adc(p, a, Word.adc(p, b, a, True{}, c), False{}, Bool.not(c))
   == b : Word(p)}:
  match p:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++pp:
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +s = Pair.fst(Bool, Bool, Bool.full_add(y, Bool.not(x), c))
          +k = Pair.snd(Bool, Bool, Bool.full_add(y, Bool.not(x), c))
          +tail = Word.adc(pp, bt, at, True{}, k)
          +o = Pair.fst(Bool, Bool, Bool.full_add(x, s, Bool.not(c)))
          +k2 = Pair.snd(Bool, Bool, Bool.full_add(x, s, Bool.not(c)))
          +tail2 = Word.adc(pp, at, tail, False{}, k2)
          +eo : {o == y : Bool} = FL.bit(x, y, c)
          +ek2 : {k2 == Bool.not(k) : Bool} = FL.carry(x, y, c)
          +einner : {Word.adc(1n+pp, WCon{y, bt}, WCon{x, at}, True{}, c)
                     == WCon{s, tail} : Word(1n+pp)} =
            FL.inner(pp, x, at, y, bt, c)
          +eouter : {Word.adc(1n+pp, WCon{x, at}, WCon{s, tail}, False{},
                       Bool.not(c))
                     == WCon{o, tail2} : Word(1n+pp)} =
            FL.outer(pp, x, at, y, bt, c)
          +ih : {Word.adc(pp, at, tail, False{}, Bool.not(k)) == bt
                 : Word(pp)} =
            FL.adc_chain(pp, at, bt, k)
          +ih2 : {tail2 == bt : Word(pp)} =
            Equal.trans(Word(pp),
              Word.adc(pp, at, tail, False{}, k2),
              Word.adc(pp, at, tail, False{}, Bool.not(k)),
              bt,
              Equal.cong(Bool, Word(pp),
                z => Word.adc(pp, at, tail, False{}, z),
                k2, Bool.not(k), ek2),
              ih)
          +eb : {WCon{o, tail2} == WCon{y, bt} : Word(1n+pp)} =
            Equal.trans(Word(1n+pp),
              WCon{o, tail2}, WCon{y, tail2}, WCon{y, bt},
              Equal.cong(Bool, Word(1n+pp), z => WCon{z, tail2}, o, y, eo),
              Equal.cong(Word(pp), Word(1n+pp), z => WCon{y, z},
                tail2, bt, ih2))
          +e1 : {Word.adc(1n+pp, WCon{x, at},
                     Word.adc(1n+pp, WCon{y, bt}, WCon{x, at}, True{}, c),
                     False{}, Bool.not(c))
                 == Word.adc(1n+pp, WCon{x, at}, WCon{s, tail}, False{},
                     Bool.not(c))
                 : Word(1n+pp)} =
            Equal.cong(Word(1n+pp), Word(1n+pp),
              z => Word.adc(1n+pp, WCon{x, at}, z, False{}, Bool.not(c)),
              Word.adc(1n+pp, WCon{y, bt}, WCon{x, at}, True{}, c),
              WCon{s, tail}, einner)
          Equal.trans(Word(1n+pp),
            Word.adc(1n+pp, WCon{x, at},
              Word.adc(1n+pp, WCon{y, bt}, WCon{x, at}, True{}, c),
              False{}, Bool.not(c)),
            Word.adc(1n+pp, WCon{x, at}, WCon{s, tail}, False{}, Bool.not(c)),
            WCon{y, bt},
            e1,
            Equal.trans(Word(1n+pp),
              Word.adc(1n+pp, WCon{x, at}, WCon{s, tail}, False{}, Bool.not(c)),
              WCon{o, tail2}, WCon{y, bt}, eouter, eb))

def FL.add_sub_cancel(n: Nat, +a: Word(n), +b: Word(n)) ->
  {Word.add(n, a, Word.sub(n, b, a)) == b : Word(n)}:
  FL.adc_chain(n, a, b, True{})

# ------------------------------------------------------- byte extraction ---

def FL.mul0(x: U32) -> {U32.mul(0, x) == 0 : U32}:
  match x:
    case U32{w}:
      {==}

def FL.mul1(x: U32) -> {U32.mul(1, x) == x : U32}:
  match x:
    case U32{w}:
      FT.FT.u32_add_zero_l(U32{w})

def FL.add_sub(x: U32, w: U32) ->
  {U32.add(w, U32.sub(x, w)) == x : U32}:
  match x w:
    case U32{xw} U32{ww}:
      Equal.cong(Word(32n), U32, z => U32{z},
        Word.add(32n, ww, Word.sub(32n, xw, ww)), xw,
        FL.add_sub_cancel(32n, ww, xw))

def FL.byte0(+w: U32) ->
  {Packed.byte(w, 0) == U32.and(w, 255) : U32}:
  +a = U32.sub(U32.shrn(w, 16n), w)
  +u1 = U32.add(w, U32.mul(0, a))
  +u2 = U32.add(u1, U32.mul(0, U32.sub(U32.shrn(u1, 8n), u1)))
  +e0 : {Packed.byte(w, 0) == U32.and(u2, 255) : U32} = {==}
  +e_u1 : {u1 == w : U32} =
    Equal.trans(U32, U32.add(w, U32.mul(0, a)), U32.add(w, 0), w,
      Equal.cong(U32, U32, z => U32.add(w, z), U32.mul(0, a), 0, FL.mul0(a)),
      CA.CA.u32_add_zero_r(w))
  +e_u2 : {u2 == w : U32} =
    Equal.trans(U32, u2, u1, w,
      Equal.trans(U32, u2, U32.add(u1, 0), u1,
        Equal.cong(U32, U32, z => U32.add(u1, z),
          U32.mul(0, U32.sub(U32.shrn(u1, 8n), u1)), 0,
          FL.mul0(U32.sub(U32.shrn(u1, 8n), u1))),
        CA.CA.u32_add_zero_r(u1)),
      e_u1)
  Equal.trans(U32, Packed.byte(w, 0), U32.and(u2, 255), U32.and(w, 255),
    e0,
    Equal.cong(U32, U32, z => U32.and(z, 255), u2, w, e_u2))

def FL.byte1(+w: U32) ->
  {Packed.byte(w, 1) == U32.and(U32.shrn(w, 8n), 255) : U32}:
  +a = U32.sub(U32.shrn(w, 16n), w)
  +u1 = U32.add(w, U32.mul(0, a))
  +b = U32.sub(U32.shrn(u1, 8n), u1)
  +u2 = U32.add(u1, U32.mul(1, b))
  +e0 : {Packed.byte(w, 1) == U32.and(u2, 255) : U32} = {==}
  +e_u1 : {u1 == w : U32} =
    Equal.trans(U32, U32.add(w, U32.mul(0, a)), U32.add(w, 0), w,
      Equal.cong(U32, U32, z => U32.add(w, z), U32.mul(0, a), 0, FL.mul0(a)),
      CA.CA.u32_add_zero_r(w))
  +e_m1 : {U32.mul(1, b) == b : U32} = FL.mul1(b)
  +e_2a : {U32.add(u1, U32.mul(1, b)) == U32.add(u1, b) : U32} =
    Equal.cong(U32, U32, z => U32.add(u1, z), U32.mul(1, b), b, e_m1)
  +e_2b : {U32.add(u1, b) == U32.shrn(u1, 8n) : U32} =
    FL.add_sub(U32.shrn(u1, 8n), u1)
  +e_shr : {U32.shrn(u1, 8n) == U32.shrn(w, 8n) : U32} =
    Equal.cong(U32, U32, z => U32.shrn(z, 8n), u1, w, e_u1)
  +e_u2 : {u2 == U32.shrn(w, 8n) : U32} =
    Equal.trans(U32, u2, U32.add(u1, b), U32.shrn(w, 8n),
      e_2a, Equal.trans(U32, U32.add(u1, b), U32.shrn(u1, 8n),
        U32.shrn(w, 8n), e_2b, e_shr))
  Equal.trans(U32, Packed.byte(w, 1), U32.and(u2, 255),
    U32.and(U32.shrn(w, 8n), 255),
    e0,
    Equal.cong(U32, U32, z => U32.and(z, 255), u2, U32.shrn(w, 8n), e_u2))

def FL.byte2(+w: U32) ->
  {Packed.byte(w, 2) == U32.and(U32.shrn(w, 16n), 255) : U32}:
  +a = U32.sub(U32.shrn(w, 16n), w)
  +u1 = U32.add(w, U32.mul(1, a))
  +u2 = U32.add(u1, U32.mul(0, U32.sub(U32.shrn(u1, 8n), u1)))
  +e0 : {Packed.byte(w, 2) == U32.and(u2, 255) : U32} = {==}
  +e_m1 : {U32.mul(1, a) == a : U32} = FL.mul1(a)
  +e_1a : {U32.add(w, U32.mul(1, a)) == U32.add(w, a) : U32} =
    Equal.cong(U32, U32, z => U32.add(w, z), U32.mul(1, a), a, e_m1)
  +e_1b : {U32.add(w, a) == U32.shrn(w, 16n) : U32} =
    FL.add_sub(U32.shrn(w, 16n), w)
  +e_u1 : {u1 == U32.shrn(w, 16n) : U32} =
    Equal.trans(U32, u1, U32.add(w, a), U32.shrn(w, 16n), e_1a, e_1b)
  +e_u2 : {u2 == U32.shrn(w, 16n) : U32} =
    Equal.trans(U32, u2, u1, U32.shrn(w, 16n),
      Equal.trans(U32, u2, U32.add(u1, 0), u1,
        Equal.cong(U32, U32, z => U32.add(u1, z),
          U32.mul(0, U32.sub(U32.shrn(u1, 8n), u1)), 0,
          FL.mul0(U32.sub(U32.shrn(u1, 8n), u1))),
        CA.CA.u32_add_zero_r(u1)),
      e_u1)
  Equal.trans(U32, Packed.byte(w, 2), U32.and(u2, 255),
    U32.and(U32.shrn(w, 16n), 255),
    e0,
    Equal.cong(U32, U32, z => U32.and(z, 255), u2, U32.shrn(w, 16n), e_u2))

def FL.byte3(+w: U32) ->
  {Packed.byte(w, 3) == U32.and(U32.shrn(w, 24n), 255) : U32}:
  +a = U32.sub(U32.shrn(w, 16n), w)
  +u1 = U32.add(w, U32.mul(1, a))
  +b = U32.sub(U32.shrn(u1, 8n), u1)
  +u2 = U32.add(u1, U32.mul(1, b))
  +e0 : {Packed.byte(w, 3) == U32.and(u2, 255) : U32} = {==}
  +e_m1 : {U32.mul(1, a) == a : U32} = FL.mul1(a)
  +e_1a : {U32.add(w, U32.mul(1, a)) == U32.add(w, a) : U32} =
    Equal.cong(U32, U32, z => U32.add(w, z), U32.mul(1, a), a, e_m1)
  +e_1b : {U32.add(w, a) == U32.shrn(w, 16n) : U32} =
    FL.add_sub(U32.shrn(w, 16n), w)
  +e_u1 : {u1 == U32.shrn(w, 16n) : U32} =
    Equal.trans(U32, u1, U32.add(w, a), U32.shrn(w, 16n), e_1a, e_1b)
  +e_2a : {U32.add(u1, U32.mul(1, b)) == U32.add(u1, b) : U32} =
    Equal.cong(U32, U32, z => U32.add(u1, z), U32.mul(1, b), b, FL.mul1(b))
  +e_2b : {U32.add(u1, b) == U32.shrn(u1, 8n) : U32} =
    FL.add_sub(U32.shrn(u1, 8n), u1)
  +e_shr1 : {U32.shrn(u1, 8n) == U32.shrn(U32.shrn(w, 16n), 8n) : U32} =
    Equal.cong(U32, U32, z => U32.shrn(z, 8n), u1, U32.shrn(w, 16n), e_u1)
  +e_shr2 : {U32.shrn(U32.shrn(w, 16n), 8n) == U32.shrn(w, 24n) : U32} = {==}
  +e_shr : {U32.shrn(u1, 8n) == U32.shrn(w, 24n) : U32} =
    Equal.trans(U32, U32.shrn(u1, 8n), U32.shrn(U32.shrn(w, 16n), 8n),
      U32.shrn(w, 24n), e_shr1, e_shr2)
  +e_u2 : {u2 == U32.shrn(w, 24n) : U32} =
    Equal.trans(U32, u2, U32.add(u1, b), U32.shrn(w, 24n),
      e_2a, Equal.trans(U32, U32.add(u1, b), U32.shrn(u1, 8n),
        U32.shrn(w, 24n), e_2b, e_shr))
  Equal.trans(U32, Packed.byte(w, 3), U32.and(u2, 255),
    U32.and(U32.shrn(w, 24n), 255),
    e0,
    Equal.cong(U32, U32, z => U32.and(z, 255), u2, U32.shrn(w, 24n), e_u2))

# ------------------------------------------------------------ shift/or -----

def FL.shr_pad_or(p: Nat, +a: Word(p), +b: Word(p)) ->
  {Word.shr.pad(p, Word.or(p, a, b))
   == Word.or(1n+p, Word.shr.pad(p, a), Word.shr.pad(p, b))
   : Word(1n+p)}:
  match p:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++pp:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +ih : {Word.shr.pad(pp, Word.or(pp, at, bt))
                 == Word.or(1n+pp, Word.shr.pad(pp, at),
                    Word.shr.pad(pp, bt))
                 : Word(1n+pp)} =
            FL.shr_pad_or(pp, at, bt)
          Equal.cong(Word(1n+pp), Word(1n+(1n+pp)),
            z => WCon{Bool.or(ab, bb), z},
            Word.shr.pad(pp, Word.or(pp, at, bt)),
            Word.or(1n+pp, Word.shr.pad(pp, at), Word.shr.pad(pp, bt)),
            ih)

def FL.shr_or(n: Nat, +a: Word(n), +b: Word(n)) ->
  {Word.shr(n, Word.or(n, a, b))
   == Word.or(n, Word.shr(n, a), Word.shr(n, b)) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          FL.shr_pad_or(p, at, bt)

def FL.u32_shr_or(+a: U32, +b: U32) ->
  {U32.shr(U32.or(a, b)) == U32.or(U32.shr(a), U32.shr(b)) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, z => U32{z},
        Word.shr(32n, Word.or(32n, x, y)),
        Word.or(32n, Word.shr(32n, x), Word.shr(32n, y)),
        FL.shr_or(32n, x, y))

def FL.shrn_or(+a: U32, +b: U32, n: Nat) ->
  {U32.shrn(U32.or(a, b), n)
   == U32.or(U32.shrn(a, n), U32.shrn(b, n)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +ih : {U32.shrn(U32.or(a, b), p)
             == U32.or(U32.shrn(a, p), U32.shrn(b, p)) : U32} =
        FL.shrn_or(a, b, p)
      +e1 : {U32.shr(U32.shrn(U32.or(a, b), p))
             == U32.shr(U32.or(U32.shrn(a, p), U32.shrn(b, p))) : U32} =
        Equal.cong(U32, U32, z => U32.shr(z), U32.shrn(U32.or(a, b), p),
          U32.or(U32.shrn(a, p), U32.shrn(b, p)), ih)
      +e2 : {U32.shr(U32.or(U32.shrn(a, p), U32.shrn(b, p)))
             == U32.or(U32.shr(U32.shrn(a, p)), U32.shr(U32.shrn(b, p)))
             : U32} =
        FL.u32_shr_or(U32.shrn(a, p), U32.shrn(b, p))
      Equal.trans(U32, U32.shr(U32.shrn(U32.or(a, b), p)),
        U32.shr(U32.or(U32.shrn(a, p), U32.shrn(b, p))),
        U32.or(U32.shr(U32.shrn(a, p)), U32.shr(U32.shrn(b, p))), e1, e2)
