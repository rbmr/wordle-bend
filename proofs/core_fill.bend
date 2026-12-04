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
# ------------------------------------------------ bitwise AND commutation -----

# `Bool.and` commutes, so `Word.and` and `U32.and` do too.  The byte select
# masks a word with `255`; commuting the mask to the left makes every high-bit
# `and` reduce (`and(False, b) = False`) and every low-bit `and` keep the bit
# (`and(True, b) = b`), which is what turns the field extraction into a closed
# computation.
def FL.bool_and_comm(a: Bool, b: Bool) ->
  {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def FL.word_and_comm(+m: Nat, +a: Word(m), +b: Word(m)) ->
  {Word.and(m, a, b) == Word.and(m, b, a) : Word(m)}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match a b:
        case WCon{ab, at} WCon{bb, bt}:
          +ih : {Word.and(p, at, bt) == Word.and(p, bt, at) : Word(p)} =
            FL.word_and_comm(p, at, bt)
          Equal.trans(Word(1n+p),
            WCon{Bool.and(ab, bb), Word.and(p, at, bt)},
            WCon{Bool.and(bb, ab), Word.and(p, at, bt)},
            WCon{Bool.and(bb, ab), Word.and(p, bt, at)},
            Equal.cong(Bool, Word(1n+p),
              x => WCon{x, Word.and(p, at, bt)},
              Bool.and(ab, bb), Bool.and(bb, ab), FL.bool_and_comm(ab, bb)),
            Equal.cong(Word(p), Word(1n+p),
              x => WCon{Bool.and(bb, ab), x},
              Word.and(p, at, bt), Word.and(p, bt, at), ih))

def FL.u32_and_comm(+u: U32) ->
  {U32.and(u, 255) == U32.and(255, u) : U32}:
  match u:
    case U32{w}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.and(32n, w, Arr.Arr.mask_word(8n, 32n)),
        Word.and(32n, Arr.Arr.mask_word(8n, 32n), w),
        FL.word_and_comm(32n, w, Arr.Arr.mask_word(8n, 32n)))

# ---------------------------------------------------------- four byte rows ---

# `FL.r i j` is `and(shrn(shln(c, 8i), 8j), 255)` with `c` decomposed into

# its eight low bits and a zero high part; the row lemmas collect the four

# byte positions of one source byte.  They are the field facts of `pack4`.

def FL.w32(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool,
           +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool,
           +z: Word(24n)) -> U32:
  U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, z}}}}}}}}}

def FL.r(+i: Nat, +j: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool,
         +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +z: Word(24n)) -> U32:
  U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z),
    Nat.mul(8n, i)), Nat.mul(8n, j)), 255)

def FL.row0(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool,
              +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool,
              +z: Word(24n), +ez: {z == Word.zero(24n) : Word(24n)}) ->
{FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z) : U32}
  & ({FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32})
  & ({FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32})
  & ({FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32}):
  +z0 : Word(24n) = Word.zero(24n)
  +e00 : {FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c00 : {FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 0n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 0n)), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 0n)), {==})
  +et00 : {FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z) : U32} =
    Equal.cong(Word(24n), U32, x => FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, x), z0, z, Equal.sym(Word(24n), z, z0, ez))
  +p00 : {FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z) : U32} =
    Equal.trans(U32, FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z), e00, Equal.trans(U32, FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z), c00, et00))
  +e01 : {FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c01 : {FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 8n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 8n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 8n)), {==})
  +p01 : {FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32} =
    Equal.trans(U32, FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e01, c01)
  +e02 : {FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c02 : {FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 16n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 16n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 16n)), {==})
  +p02 : {FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32} =
    Equal.trans(U32, FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e02, c02)
  +e03 : {FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c03 : {FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 24n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 24n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 24n)), {==})
  +p03 : {FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32} =
    Equal.trans(U32, FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e03, c03)
  (p00, (p01, (p02, p03)))

def FL.row1(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool,
              +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool,
              +z: Word(24n), +ez: {z == Word.zero(24n) : Word(24n)}) ->
{FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32}
  & ({FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z) : U32})
  & ({FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32})
  & ({FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32}):
  +z0 : Word(24n) = Word.zero(24n)
  +e10 : {FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c10 : {FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 0n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 0n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 0n)), {==})
  +p10 : {FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32} =
    Equal.trans(U32, FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e10, c10)
  +e11 : {FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c11 : {FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 8n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 8n)), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 8n)), {==})
  +et11 : {FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z) : U32} =
    Equal.cong(Word(24n), U32, x => FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, x), z0, z, Equal.sym(Word(24n), z, z0, ez))
  +p11 : {FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z) : U32} =
    Equal.trans(U32, FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z), e11, Equal.trans(U32, FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z), c11, et11))
  +e12 : {FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c12 : {FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 16n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 16n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 16n)), {==})
  +p12 : {FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32} =
    Equal.trans(U32, FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e12, c12)
  +e13 : {FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c13 : {FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 24n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 24n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 24n)), {==})
  +p13 : {FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32} =
    Equal.trans(U32, FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e13, c13)
  (p10, (p11, (p12, p13)))

def FL.row2(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool,
              +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool,
              +z: Word(24n), +ez: {z == Word.zero(24n) : Word(24n)}) ->
{FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32}
  & ({FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32})
  & ({FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z) : U32})
  & ({FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32}):
  +z0 : Word(24n) = Word.zero(24n)
  +e20 : {FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c20 : {FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 0n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 0n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 0n)), {==})
  +p20 : {FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32} =
    Equal.trans(U32, FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e20, c20)
  +e21 : {FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c21 : {FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 8n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 8n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 8n)), {==})
  +p21 : {FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32} =
    Equal.trans(U32, FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e21, c21)
  +e22 : {FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c22 : {FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 16n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 16n)), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 16n)), {==})
  +et22 : {FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z) : U32} =
    Equal.cong(Word(24n), U32, x => FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, x), z0, z, Equal.sym(Word(24n), z, z0, ez))
  +p22 : {FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z) : U32} =
    Equal.trans(U32, FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z), e22, Equal.trans(U32, FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z), c22, et22))
  +e23 : {FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c23 : {FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 24n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 24n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 24n)), {==})
  +p23 : {FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32} =
    Equal.trans(U32, FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e23, c23)
  (p20, (p21, (p22, p23)))

def FL.row3(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool,
              +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool,
              +z: Word(24n), +ez: {z == Word.zero(24n) : Word(24n)}) ->
{FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32}
  & ({FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32})
  & ({FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32})
  & ({FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z) : U32}):
  +z0 : Word(24n) = Word.zero(24n)
  +e30 : {FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c30 : {FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 0n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 0n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 0n)), {==})
  +p30 : {FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32} =
    Equal.trans(U32, FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e30, c30)
  +e31 : {FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c31 : {FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 8n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 8n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 8n)), {==})
  +p31 : {FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32} =
    Equal.trans(U32, FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e31, c31)
  +e32 : {FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c32 : {FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 16n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 16n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 16n)), {==})
  +p32 : {FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z) == 0 : U32} =
    Equal.trans(U32, FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e32, c32)
  +e33 : {FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.cong(Word(24n), U32, x => FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, x), z, z0, ez)
  +c33 : {FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
    Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 24n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 24n)), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 24n)), {==})
  +et33 : {FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z) : U32} =
    Equal.cong(Word(24n), U32, x => FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, x), z0, z, Equal.sym(Word(24n), z, z0, ez))
  +p33 : {FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z) : U32} =
    Equal.trans(U32, FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z), FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z), e33, Equal.trans(U32, FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z), c33, et33))
  (p30, (p31, (p32, p33)))
# ------------------------------------------------------ byte field facts ---

# For a code below 256, the byte at position `j` of the field shifted to

# position `i` is the code itself when `i = j`, and zero otherwise.  Each

# proof decomposes the code into its eight bits and a zero high part, so

# the shifts are a closed computation on constructor form.

def FL.field00(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 0n), 0n), 255) == c : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 0n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 0n)), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 0n)), {==})
                                      +et : {FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, t8) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, x), z0, t8, Equal.sym(Word(24n), t8, z0, ew))
                                      Equal.trans(U32, FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, t8), e, Equal.trans(U32, FL.r(0n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, t8), cc, et))

def FL.field01(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 0n), 8n), 255) == 0 : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 8n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 8n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 8n)), {==})
                                      Equal.trans(U32, FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(0n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e, cc)

def FL.field02(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 0n), 16n), 255) == 0 : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 16n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 16n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 16n)), {==})
                                      Equal.trans(U32, FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(0n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e, cc)

def FL.field03(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 0n), 24n), 255) == 0 : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 24n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 24n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 0n), 24n)), {==})
                                      Equal.trans(U32, FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(0n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e, cc)

def FL.field10(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 8n), 0n), 255) == 0 : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 0n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 0n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 0n)), {==})
                                      Equal.trans(U32, FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(1n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e, cc)

def FL.field11(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 8n), 8n), 255) == c : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 8n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 8n)), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 8n)), {==})
                                      +et : {FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, t8) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, x), z0, t8, Equal.sym(Word(24n), t8, z0, ew))
                                      Equal.trans(U32, FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, t8), e, Equal.trans(U32, FL.r(1n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, t8), cc, et))

def FL.field12(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 8n), 16n), 255) == 0 : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 16n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 16n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 16n)), {==})
                                      Equal.trans(U32, FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(1n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e, cc)

def FL.field13(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 8n), 24n), 255) == 0 : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 24n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 24n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 8n), 24n)), {==})
                                      Equal.trans(U32, FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(1n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e, cc)

def FL.field20(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 16n), 0n), 255) == 0 : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 0n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 0n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 0n)), {==})
                                      Equal.trans(U32, FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(2n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e, cc)

def FL.field21(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 16n), 8n), 255) == 0 : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 8n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 8n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 8n)), {==})
                                      Equal.trans(U32, FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(2n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e, cc)

def FL.field22(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 16n), 16n), 255) == c : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 16n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 16n)), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 16n)), {==})
                                      +et : {FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, t8) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, x), z0, t8, Equal.sym(Word(24n), t8, z0, ew))
                                      Equal.trans(U32, FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, t8), e, Equal.trans(U32, FL.r(2n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, t8), cc, et))

def FL.field23(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 16n), 24n), 255) == 0 : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 24n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 24n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 16n), 24n)), {==})
                                      Equal.trans(U32, FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(2n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e, cc)

def FL.field30(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 24n), 0n), 255) == 0 : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 0n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 0n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 0n)), {==})
                                      Equal.trans(U32, FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(3n, 0n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e, cc)

def FL.field31(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 24n), 8n), 255) == 0 : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 8n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 8n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 8n)), {==})
                                      Equal.trans(U32, FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(3n, 1n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e, cc)

def FL.field32(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 24n), 16n), 255) == 0 : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == 0 : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 16n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 16n)), 0, FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 16n)), {==})
                                      Equal.trans(U32, FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(3n, 2n, b0, b1, b2, b3, b4, b5, b6, b7, z0), 0, e, cc)

def FL.field33(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(U32.shrn(U32.shln(c, 24n), 24n), 255) == c : U32}:
  match c:
    case U32{w}:
      match w:
        case WCon{b0, t1}:
          match t1:
            case WCon{b1, t2}:
              match t2:
                case WCon{b2, t3}:
                  match t3:
                    case WCon{b3, t4}:
                      match t4:
                        case WCon{b4, t5}:
                          match t5:
                            case WCon{b5, t6}:
                              match t6:
                                case WCon{b6, t7}:
                                  match t7:
                                    case WCon{b7, t8}:
                                      +hz : {Arr.Arr.word_zero_from(0n, 24n, t8) == True{} : Bool} = h
                                      +ew : {t8 == Word.zero(24n) : Word(24n)} = Arr.Arr.word_eq_zero(24n, t8, hz)
                                      +z0 : Word(24n) = Word.zero(24n)
                                      +e : {FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, t8) == FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, x), t8, z0, ew)
                                      +cc : {FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) : U32} =
                                        Equal.trans(U32, U32.and(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 24n), 255), U32.and(255, U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 24n)), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.u32_and_comm(U32.shrn(U32.shln(FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), 24n), 24n)), {==})
                                      +et : {FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0) == FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, t8) : U32} =
                                        Equal.cong(Word(24n), U32, x => FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, x), z0, t8, Equal.sym(Word(24n), t8, z0, ew))
                                      Equal.trans(U32, FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, t8), FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, t8), e, Equal.trans(U32, FL.r(3n, 3n, b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, z0), FL.w32(b0, b1, b2, b3, b4, b5, b6, b7, t8), cc, et))
# ------------------------------------------- mask-left AND distribution -----

def FL.u32_and_comm_gen(+a: U32, +b: U32) ->
  {U32.and(a, b) == U32.and(b, a) : U32}:
  match a b:
    case U32{wa} U32{wb}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.and(32n, wa, wb), Word.and(32n, wb, wa),
        FL.word_and_comm(32n, wa, wb))

def FL.u32_and_or_distrib_l(+a: U32, +b: U32, +c: U32) ->
  {U32.and(a, U32.or(b, c))
   == U32.or(U32.and(a, b), U32.and(a, c)) : U32}:
  Equal.trans(U32,
    U32.and(a, U32.or(b, c)),
    U32.and(U32.or(b, c), a),
    U32.or(U32.and(a, b), U32.and(a, c)),
    FL.u32_and_comm_gen(a, U32.or(b, c)),
    Equal.trans(U32,
      U32.and(U32.or(b, c), a),
      U32.or(U32.and(b, a), U32.and(c, a)),
      U32.or(U32.and(a, b), U32.and(a, c)),
      FF5.FF5.u32_and_or_distrib(b, c, a),
      Equal.trans(U32,
        U32.or(U32.and(b, a), U32.and(c, a)),
        U32.or(U32.and(a, b), U32.and(c, a)),
        U32.or(U32.and(a, b), U32.and(a, c)),
        Equal.cong(U32, U32, x => U32.or(x, U32.and(c, a)),
          U32.and(b, a), U32.and(a, b), FL.u32_and_comm_gen(b, a)),
        Equal.cong(U32, U32, x => U32.or(U32.and(a, b), x),
          U32.and(c, a), U32.and(a, c), FL.u32_and_comm_gen(c, a)))))
# --------------------------------------------------------- packed word ---

# `FL.pack4` is the little-endian four-byte pack of `src/core/fill.bend`.

# `FL.pack_bytej` proves that byte `j` of the packed word is `c_j`.

def FL.pack4(+c0: U32, +c1: U32, +c2: U32, +c3: U32) -> U32:
  U32.or(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), U32.shln(c3, 24n))

def FL.m25500(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 0n), 0n)) == c : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 0n), 0n)), U32.and(U32.shrn(U32.shln(c, 0n), 0n), 255), c,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 0n), 0n), 255), U32.and(255, U32.shrn(U32.shln(c, 0n), 0n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 0n), 0n))),
    FL.field00(c, h))

def FL.m25501(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 0n), 8n)) == 0 : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 0n), 8n)), U32.and(U32.shrn(U32.shln(c, 0n), 8n), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 0n), 8n), 255), U32.and(255, U32.shrn(U32.shln(c, 0n), 8n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 0n), 8n))),
    FL.field01(c, h))

def FL.m25502(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 0n), 16n)) == 0 : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 0n), 16n)), U32.and(U32.shrn(U32.shln(c, 0n), 16n), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 0n), 16n), 255), U32.and(255, U32.shrn(U32.shln(c, 0n), 16n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 0n), 16n))),
    FL.field02(c, h))

def FL.m25503(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 0n), 24n)) == 0 : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 0n), 24n)), U32.and(U32.shrn(U32.shln(c, 0n), 24n), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 0n), 24n), 255), U32.and(255, U32.shrn(U32.shln(c, 0n), 24n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 0n), 24n))),
    FL.field03(c, h))

def FL.m25510(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 8n), 0n)) == 0 : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 8n), 0n)), U32.and(U32.shrn(U32.shln(c, 8n), 0n), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 8n), 0n), 255), U32.and(255, U32.shrn(U32.shln(c, 8n), 0n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 8n), 0n))),
    FL.field10(c, h))

def FL.m25511(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 8n), 8n)) == c : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 8n), 8n)), U32.and(U32.shrn(U32.shln(c, 8n), 8n), 255), c,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 8n), 8n), 255), U32.and(255, U32.shrn(U32.shln(c, 8n), 8n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 8n), 8n))),
    FL.field11(c, h))

def FL.m25512(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 8n), 16n)) == 0 : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 8n), 16n)), U32.and(U32.shrn(U32.shln(c, 8n), 16n), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 8n), 16n), 255), U32.and(255, U32.shrn(U32.shln(c, 8n), 16n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 8n), 16n))),
    FL.field12(c, h))

def FL.m25513(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 8n), 24n)) == 0 : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 8n), 24n)), U32.and(U32.shrn(U32.shln(c, 8n), 24n), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 8n), 24n), 255), U32.and(255, U32.shrn(U32.shln(c, 8n), 24n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 8n), 24n))),
    FL.field13(c, h))

def FL.m25520(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 16n), 0n)) == 0 : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 16n), 0n)), U32.and(U32.shrn(U32.shln(c, 16n), 0n), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 16n), 0n), 255), U32.and(255, U32.shrn(U32.shln(c, 16n), 0n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 16n), 0n))),
    FL.field20(c, h))

def FL.m25521(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 16n), 8n)) == 0 : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 16n), 8n)), U32.and(U32.shrn(U32.shln(c, 16n), 8n), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 16n), 8n), 255), U32.and(255, U32.shrn(U32.shln(c, 16n), 8n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 16n), 8n))),
    FL.field21(c, h))

def FL.m25522(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 16n), 16n)) == c : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 16n), 16n)), U32.and(U32.shrn(U32.shln(c, 16n), 16n), 255), c,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 16n), 16n), 255), U32.and(255, U32.shrn(U32.shln(c, 16n), 16n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 16n), 16n))),
    FL.field22(c, h))

def FL.m25523(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 16n), 24n)) == 0 : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 16n), 24n)), U32.and(U32.shrn(U32.shln(c, 16n), 24n), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 16n), 24n), 255), U32.and(255, U32.shrn(U32.shln(c, 16n), 24n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 16n), 24n))),
    FL.field23(c, h))

def FL.m25530(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 24n), 0n)) == 0 : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 24n), 0n)), U32.and(U32.shrn(U32.shln(c, 24n), 0n), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 24n), 0n), 255), U32.and(255, U32.shrn(U32.shln(c, 24n), 0n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 24n), 0n))),
    FL.field30(c, h))

def FL.m25531(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 24n), 8n)) == 0 : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 24n), 8n)), U32.and(U32.shrn(U32.shln(c, 24n), 8n), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 24n), 8n), 255), U32.and(255, U32.shrn(U32.shln(c, 24n), 8n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 24n), 8n))),
    FL.field31(c, h))

def FL.m25532(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 24n), 16n)) == 0 : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 24n), 16n)), U32.and(U32.shrn(U32.shln(c, 24n), 16n), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 24n), 16n), 255), U32.and(255, U32.shrn(U32.shln(c, 24n), 16n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 24n), 16n))),
    FL.field32(c, h))

def FL.m25533(+c: U32, +h: {Arr.Arr.u32_zero_from(8n, c) == True{} : Bool}) ->
  {U32.and(255, U32.shrn(U32.shln(c, 24n), 24n)) == c : U32}:
  Equal.trans(U32, U32.and(255, U32.shrn(U32.shln(c, 24n), 24n)), U32.and(U32.shrn(U32.shln(c, 24n), 24n), 255), c,
    Equal.sym(U32, U32.and(U32.shrn(U32.shln(c, 24n), 24n), 255), U32.and(255, U32.shrn(U32.shln(c, 24n), 24n)), FL.u32_and_comm(U32.shrn(U32.shln(c, 24n), 24n))),
    FL.field33(c, h))
# --------------------------------------------------------- packed word ---

# Byte `j` of the little-endian four-byte pack is `c_j`.

def FL.pack_byte0(+c0: U32, +c1: U32, +c2: U32, +c3: U32,
    +h0: {Arr.Arr.u32_zero_from(8n, c0) == True{} : Bool},
    +h1: {Arr.Arr.u32_zero_from(8n, c1) == True{} : Bool},
    +h2: {Arr.Arr.u32_zero_from(8n, c2) == True{} : Bool},
    +h3: {Arr.Arr.u32_zero_from(8n, c3) == True{} : Bool}) ->
  {Packed.byte(FL.pack4(c0, c1, c2, c3), 0) == c0 : U32}:
  +e0 : {Packed.byte(FL.pack4(c0, c1, c2, c3), 0) == U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 0n), 255) : U32} = FL.byte0(FL.pack4(c0, c1, c2, c3))
  +e1 : {U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 0n), 255) == U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 0n)) : U32} = FL.u32_and_comm(U32.shrn(FL.pack4(c0, c1, c2, c3), 0n))
  +bB : {U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 0n) == U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)) : U32} = FL.shrn_or(c0, U32.shln(c1, 8n), 0n)
  +bA0 : {U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 0n) == U32.or(U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 0n), U32.shrn(U32.shln(c2, 16n), 0n)) : U32} = FL.shrn_or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n), 0n)
  +bA : {U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 0n) == U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n)) : U32} =
    Equal.trans(U32, U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 0n), U32.or(U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 0n), U32.shrn(U32.shln(c2, 16n), 0n)), U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n)), bA0, Equal.cong(U32, U32, x => U32.or(x, U32.shrn(U32.shln(c2, 16n), 0n)), U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 0n), U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), bB))
  +bP0 : {U32.shrn(FL.pack4(c0, c1, c2, c3), 0n) == U32.or(U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 0n), U32.shrn(U32.shln(c3, 24n), 0n)) : U32} = FL.shrn_or(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), U32.shln(c3, 24n), 0n)
  +bP : {U32.shrn(FL.pack4(c0, c1, c2, c3), 0n) == U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n)), U32.shrn(U32.shln(c3, 24n), 0n)) : U32} =
    Equal.trans(U32, U32.shrn(FL.pack4(c0, c1, c2, c3), 0n), U32.or(U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 0n), U32.shrn(U32.shln(c3, 24n), 0n)), U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n)), U32.shrn(U32.shln(c3, 24n), 0n)), bP0, Equal.cong(U32, U32, x => U32.or(x, U32.shrn(U32.shln(c3, 24n), 0n)), U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 0n), U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n)), bA))
  +e2 : {U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 0n)) == U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n)), U32.shrn(U32.shln(c3, 24n), 0n))) : U32} =
    Equal.cong(U32, U32, x => U32.and(255, x), U32.shrn(FL.pack4(c0, c1, c2, c3), 0n), U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n)), U32.shrn(U32.shln(c3, 24n), 0n)), bP)
  +d01 : {U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n))) == U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 0n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n))) : U32} = FL.u32_and_or_distrib_l(255, U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n))
  +d0120 : {U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n))) == U32.or(U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))) : U32} = FL.u32_and_or_distrib_l(255, U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n))
  +d012 : {U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n))) == U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 0n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))) : U32} =
    Equal.trans(U32, U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n))), U32.or(U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 0n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), d0120, Equal.cong(U32, U32, x => U32.or(x, U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n))), U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 0n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n))), d01))
  +d01230 : {U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n)), U32.shrn(U32.shln(c3, 24n), 0n))) == U32.or(U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))) : U32} = FL.u32_and_or_distrib_l(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n)), U32.shrn(U32.shln(c3, 24n), 0n))
  +d0123 : {U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n)), U32.shrn(U32.shln(c3, 24n), 0n))) == U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 0n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))) : U32} =
    Equal.trans(U32, U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n)), U32.shrn(U32.shln(c3, 24n), 0n))), U32.or(U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 0n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), d01230, Equal.cong(U32, U32, x => U32.or(x, U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n))), U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 0n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), d012))
  +f0 : {U32.and(255, U32.shrn(U32.shln(c0, 0n), 0n)) == c0 : U32} = FL.m25500(c0, h0)
  +f1 : {U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n)) == 0 : U32} = FL.m25510(c1, h1)
  +f2 : {U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n)) == 0 : U32} = FL.m25520(c2, h2)
  +f3 : {U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n)) == 0 : U32} = FL.m25530(c3, h3)
  Equal.trans(U32, Packed.byte(FL.pack4(c0, c1, c2, c3), 0), U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 0n), 255), c0, e0, Equal.trans(U32, U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 0n), 255), U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 0n)), c0, e1, Equal.trans(U32, U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 0n)), U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n)), U32.shrn(U32.shln(c3, 24n), 0n))), c0, e2, Equal.trans(U32, U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 0n), U32.shrn(U32.shln(c1, 8n), 0n)), U32.shrn(U32.shln(c2, 16n), 0n)), U32.shrn(U32.shln(c3, 24n), 0n))), U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 0n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), c0, d0123, Equal.trans(U32, U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 0n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), U32.or(U32.or(U32.or(c0, U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), c0, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(xx, U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), U32.and(255, U32.shrn(U32.shln(c0, 0n), 0n)), c0, f0), Equal.trans(U32, U32.or(U32.or(U32.or(c0, U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), U32.or(U32.or(U32.or(c0, 0), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), c0, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(c0, xx), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), U32.and(255, U32.shrn(U32.shln(c1, 8n), 0n)), 0, f1), Equal.trans(U32, U32.or(U32.or(U32.or(c0, 0), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), U32.or(U32.or(U32.or(c0, 0), 0), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), c0, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(c0, 0), xx), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 0n)), 0, f2), Equal.trans(U32, U32.or(U32.or(U32.or(c0, 0), 0), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n))), U32.or(U32.or(U32.or(c0, 0), 0), 0), c0, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(c0, 0), 0), xx), U32.and(255, U32.shrn(U32.shln(c3, 24n), 0n)), 0, f3), Equal.trans(U32, U32.or(U32.or(U32.or(c0, 0), 0), 0), U32.or(U32.or(c0, 0), 0), c0, Equal.cong(U32, U32, xx => U32.or(U32.or(xx, 0), 0), U32.or(c0, 0), c0, FF5.FF5.u32_or_zero_r(c0)), Equal.trans(U32, U32.or(U32.or(c0, 0), 0), U32.or(c0, 0), c0, Equal.cong(U32, U32, xx => U32.or(xx, 0), U32.or(c0, 0), c0, FF5.FF5.u32_or_zero_r(c0)), Equal.cong(U32, U32, xx => xx, U32.or(c0, 0), c0, FF5.FF5.u32_or_zero_r(c0))))))))))))

def FL.pack_byte1(+c0: U32, +c1: U32, +c2: U32, +c3: U32,
    +h0: {Arr.Arr.u32_zero_from(8n, c0) == True{} : Bool},
    +h1: {Arr.Arr.u32_zero_from(8n, c1) == True{} : Bool},
    +h2: {Arr.Arr.u32_zero_from(8n, c2) == True{} : Bool},
    +h3: {Arr.Arr.u32_zero_from(8n, c3) == True{} : Bool}) ->
  {Packed.byte(FL.pack4(c0, c1, c2, c3), 1) == c1 : U32}:
  +e0 : {Packed.byte(FL.pack4(c0, c1, c2, c3), 1) == U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 8n), 255) : U32} = FL.byte1(FL.pack4(c0, c1, c2, c3))
  +e1 : {U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 8n), 255) == U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 8n)) : U32} = FL.u32_and_comm(U32.shrn(FL.pack4(c0, c1, c2, c3), 8n))
  +bB : {U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 8n) == U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)) : U32} = FL.shrn_or(c0, U32.shln(c1, 8n), 8n)
  +bA0 : {U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 8n) == U32.or(U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 8n), U32.shrn(U32.shln(c2, 16n), 8n)) : U32} = FL.shrn_or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n), 8n)
  +bA : {U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 8n) == U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n)) : U32} =
    Equal.trans(U32, U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 8n), U32.or(U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 8n), U32.shrn(U32.shln(c2, 16n), 8n)), U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n)), bA0, Equal.cong(U32, U32, x => U32.or(x, U32.shrn(U32.shln(c2, 16n), 8n)), U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 8n), U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), bB))
  +bP0 : {U32.shrn(FL.pack4(c0, c1, c2, c3), 8n) == U32.or(U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 8n), U32.shrn(U32.shln(c3, 24n), 8n)) : U32} = FL.shrn_or(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), U32.shln(c3, 24n), 8n)
  +bP : {U32.shrn(FL.pack4(c0, c1, c2, c3), 8n) == U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n)), U32.shrn(U32.shln(c3, 24n), 8n)) : U32} =
    Equal.trans(U32, U32.shrn(FL.pack4(c0, c1, c2, c3), 8n), U32.or(U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 8n), U32.shrn(U32.shln(c3, 24n), 8n)), U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n)), U32.shrn(U32.shln(c3, 24n), 8n)), bP0, Equal.cong(U32, U32, x => U32.or(x, U32.shrn(U32.shln(c3, 24n), 8n)), U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 8n), U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n)), bA))
  +e2 : {U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 8n)) == U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n)), U32.shrn(U32.shln(c3, 24n), 8n))) : U32} =
    Equal.cong(U32, U32, x => U32.and(255, x), U32.shrn(FL.pack4(c0, c1, c2, c3), 8n), U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n)), U32.shrn(U32.shln(c3, 24n), 8n)), bP)
  +d01 : {U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n))) == U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 8n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n))) : U32} = FL.u32_and_or_distrib_l(255, U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n))
  +d0120 : {U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n))) == U32.or(U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))) : U32} = FL.u32_and_or_distrib_l(255, U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n))
  +d012 : {U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n))) == U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 8n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))) : U32} =
    Equal.trans(U32, U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n))), U32.or(U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 8n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), d0120, Equal.cong(U32, U32, x => U32.or(x, U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n))), U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 8n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n))), d01))
  +d01230 : {U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n)), U32.shrn(U32.shln(c3, 24n), 8n))) == U32.or(U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))) : U32} = FL.u32_and_or_distrib_l(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n)), U32.shrn(U32.shln(c3, 24n), 8n))
  +d0123 : {U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n)), U32.shrn(U32.shln(c3, 24n), 8n))) == U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 8n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))) : U32} =
    Equal.trans(U32, U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n)), U32.shrn(U32.shln(c3, 24n), 8n))), U32.or(U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 8n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), d01230, Equal.cong(U32, U32, x => U32.or(x, U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n))), U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 8n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), d012))
  +f0 : {U32.and(255, U32.shrn(U32.shln(c0, 0n), 8n)) == 0 : U32} = FL.m25501(c0, h0)
  +f1 : {U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n)) == c1 : U32} = FL.m25511(c1, h1)
  +f2 : {U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n)) == 0 : U32} = FL.m25521(c2, h2)
  +f3 : {U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n)) == 0 : U32} = FL.m25531(c3, h3)
  Equal.trans(U32, Packed.byte(FL.pack4(c0, c1, c2, c3), 1), U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 8n), 255), c1, e0, Equal.trans(U32, U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 8n), 255), U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 8n)), c1, e1, Equal.trans(U32, U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 8n)), U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n)), U32.shrn(U32.shln(c3, 24n), 8n))), c1, e2, Equal.trans(U32, U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 8n), U32.shrn(U32.shln(c1, 8n), 8n)), U32.shrn(U32.shln(c2, 16n), 8n)), U32.shrn(U32.shln(c3, 24n), 8n))), U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 8n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), c1, d0123, Equal.trans(U32, U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 8n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), U32.or(U32.or(U32.or(0, U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), c1, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(xx, U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), U32.and(255, U32.shrn(U32.shln(c0, 0n), 8n)), 0, f0), Equal.trans(U32, U32.or(U32.or(U32.or(0, U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), U32.or(U32.or(U32.or(0, c1), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), c1, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(0, xx), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), U32.and(255, U32.shrn(U32.shln(c1, 8n), 8n)), c1, f1), Equal.trans(U32, U32.or(U32.or(U32.or(0, c1), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), U32.or(U32.or(U32.or(0, c1), 0), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), c1, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(0, c1), xx), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 8n)), 0, f2), Equal.trans(U32, U32.or(U32.or(U32.or(0, c1), 0), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n))), U32.or(U32.or(U32.or(0, c1), 0), 0), c1, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(0, c1), 0), xx), U32.and(255, U32.shrn(U32.shln(c3, 24n), 8n)), 0, f3), Equal.trans(U32, U32.or(U32.or(U32.or(0, c1), 0), 0), U32.or(U32.or(c1, 0), 0), c1, Equal.cong(U32, U32, xx => U32.or(U32.or(xx, 0), 0), U32.or(0, c1), c1, FF5.FF5.u32_or_zero_l(c1)), Equal.trans(U32, U32.or(U32.or(c1, 0), 0), U32.or(c1, 0), c1, Equal.cong(U32, U32, xx => U32.or(xx, 0), U32.or(c1, 0), c1, FF5.FF5.u32_or_zero_r(c1)), Equal.cong(U32, U32, xx => xx, U32.or(c1, 0), c1, FF5.FF5.u32_or_zero_r(c1))))))))))))

def FL.pack_byte2(+c0: U32, +c1: U32, +c2: U32, +c3: U32,
    +h0: {Arr.Arr.u32_zero_from(8n, c0) == True{} : Bool},
    +h1: {Arr.Arr.u32_zero_from(8n, c1) == True{} : Bool},
    +h2: {Arr.Arr.u32_zero_from(8n, c2) == True{} : Bool},
    +h3: {Arr.Arr.u32_zero_from(8n, c3) == True{} : Bool}) ->
  {Packed.byte(FL.pack4(c0, c1, c2, c3), 2) == c2 : U32}:
  +e0 : {Packed.byte(FL.pack4(c0, c1, c2, c3), 2) == U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 16n), 255) : U32} = FL.byte2(FL.pack4(c0, c1, c2, c3))
  +e1 : {U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 16n), 255) == U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 16n)) : U32} = FL.u32_and_comm(U32.shrn(FL.pack4(c0, c1, c2, c3), 16n))
  +bB : {U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 16n) == U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)) : U32} = FL.shrn_or(c0, U32.shln(c1, 8n), 16n)
  +bA0 : {U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 16n) == U32.or(U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 16n), U32.shrn(U32.shln(c2, 16n), 16n)) : U32} = FL.shrn_or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n), 16n)
  +bA : {U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 16n) == U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n)) : U32} =
    Equal.trans(U32, U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 16n), U32.or(U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 16n), U32.shrn(U32.shln(c2, 16n), 16n)), U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n)), bA0, Equal.cong(U32, U32, x => U32.or(x, U32.shrn(U32.shln(c2, 16n), 16n)), U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 16n), U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), bB))
  +bP0 : {U32.shrn(FL.pack4(c0, c1, c2, c3), 16n) == U32.or(U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 16n), U32.shrn(U32.shln(c3, 24n), 16n)) : U32} = FL.shrn_or(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), U32.shln(c3, 24n), 16n)
  +bP : {U32.shrn(FL.pack4(c0, c1, c2, c3), 16n) == U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n)), U32.shrn(U32.shln(c3, 24n), 16n)) : U32} =
    Equal.trans(U32, U32.shrn(FL.pack4(c0, c1, c2, c3), 16n), U32.or(U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 16n), U32.shrn(U32.shln(c3, 24n), 16n)), U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n)), U32.shrn(U32.shln(c3, 24n), 16n)), bP0, Equal.cong(U32, U32, x => U32.or(x, U32.shrn(U32.shln(c3, 24n), 16n)), U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 16n), U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n)), bA))
  +e2 : {U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 16n)) == U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n)), U32.shrn(U32.shln(c3, 24n), 16n))) : U32} =
    Equal.cong(U32, U32, x => U32.and(255, x), U32.shrn(FL.pack4(c0, c1, c2, c3), 16n), U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n)), U32.shrn(U32.shln(c3, 24n), 16n)), bP)
  +d01 : {U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n))) == U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 16n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n))) : U32} = FL.u32_and_or_distrib_l(255, U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n))
  +d0120 : {U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n))) == U32.or(U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))) : U32} = FL.u32_and_or_distrib_l(255, U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n))
  +d012 : {U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n))) == U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 16n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))) : U32} =
    Equal.trans(U32, U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n))), U32.or(U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 16n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), d0120, Equal.cong(U32, U32, x => U32.or(x, U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n))), U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 16n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n))), d01))
  +d01230 : {U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n)), U32.shrn(U32.shln(c3, 24n), 16n))) == U32.or(U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))) : U32} = FL.u32_and_or_distrib_l(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n)), U32.shrn(U32.shln(c3, 24n), 16n))
  +d0123 : {U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n)), U32.shrn(U32.shln(c3, 24n), 16n))) == U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 16n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))) : U32} =
    Equal.trans(U32, U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n)), U32.shrn(U32.shln(c3, 24n), 16n))), U32.or(U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 16n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), d01230, Equal.cong(U32, U32, x => U32.or(x, U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n))), U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 16n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), d012))
  +f0 : {U32.and(255, U32.shrn(U32.shln(c0, 0n), 16n)) == 0 : U32} = FL.m25502(c0, h0)
  +f1 : {U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n)) == 0 : U32} = FL.m25512(c1, h1)
  +f2 : {U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n)) == c2 : U32} = FL.m25522(c2, h2)
  +f3 : {U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n)) == 0 : U32} = FL.m25532(c3, h3)
  Equal.trans(U32, Packed.byte(FL.pack4(c0, c1, c2, c3), 2), U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 16n), 255), c2, e0, Equal.trans(U32, U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 16n), 255), U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 16n)), c2, e1, Equal.trans(U32, U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 16n)), U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n)), U32.shrn(U32.shln(c3, 24n), 16n))), c2, e2, Equal.trans(U32, U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 16n), U32.shrn(U32.shln(c1, 8n), 16n)), U32.shrn(U32.shln(c2, 16n), 16n)), U32.shrn(U32.shln(c3, 24n), 16n))), U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 16n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), c2, d0123, Equal.trans(U32, U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 16n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), U32.or(U32.or(U32.or(0, U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), c2, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(xx, U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), U32.and(255, U32.shrn(U32.shln(c0, 0n), 16n)), 0, f0), Equal.trans(U32, U32.or(U32.or(U32.or(0, U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), U32.or(U32.or(U32.or(0, 0), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), c2, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(0, xx), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), U32.and(255, U32.shrn(U32.shln(c1, 8n), 16n)), 0, f1), Equal.trans(U32, U32.or(U32.or(U32.or(0, 0), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), U32.or(U32.or(U32.or(0, 0), c2), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), c2, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(0, 0), xx), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 16n)), c2, f2), Equal.trans(U32, U32.or(U32.or(U32.or(0, 0), c2), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n))), U32.or(U32.or(U32.or(0, 0), c2), 0), c2, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(0, 0), c2), xx), U32.and(255, U32.shrn(U32.shln(c3, 24n), 16n)), 0, f3), Equal.trans(U32, U32.or(U32.or(U32.or(0, 0), c2), 0), U32.or(U32.or(0, c2), 0), c2, Equal.cong(U32, U32, xx => U32.or(U32.or(xx, c2), 0), U32.or(0, 0), 0, FF5.FF5.u32_or_zero_l(0)), Equal.trans(U32, U32.or(U32.or(0, c2), 0), U32.or(c2, 0), c2, Equal.cong(U32, U32, xx => U32.or(xx, 0), U32.or(0, c2), c2, FF5.FF5.u32_or_zero_l(c2)), Equal.cong(U32, U32, xx => xx, U32.or(c2, 0), c2, FF5.FF5.u32_or_zero_r(c2))))))))))))

def FL.pack_byte3(+c0: U32, +c1: U32, +c2: U32, +c3: U32,
    +h0: {Arr.Arr.u32_zero_from(8n, c0) == True{} : Bool},
    +h1: {Arr.Arr.u32_zero_from(8n, c1) == True{} : Bool},
    +h2: {Arr.Arr.u32_zero_from(8n, c2) == True{} : Bool},
    +h3: {Arr.Arr.u32_zero_from(8n, c3) == True{} : Bool}) ->
  {Packed.byte(FL.pack4(c0, c1, c2, c3), 3) == c3 : U32}:
  +e0 : {Packed.byte(FL.pack4(c0, c1, c2, c3), 3) == U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 24n), 255) : U32} = FL.byte3(FL.pack4(c0, c1, c2, c3))
  +e1 : {U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 24n), 255) == U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 24n)) : U32} = FL.u32_and_comm(U32.shrn(FL.pack4(c0, c1, c2, c3), 24n))
  +bB : {U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 24n) == U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)) : U32} = FL.shrn_or(c0, U32.shln(c1, 8n), 24n)
  +bA0 : {U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 24n) == U32.or(U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 24n), U32.shrn(U32.shln(c2, 16n), 24n)) : U32} = FL.shrn_or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n), 24n)
  +bA : {U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 24n) == U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n)) : U32} =
    Equal.trans(U32, U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 24n), U32.or(U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 24n), U32.shrn(U32.shln(c2, 16n), 24n)), U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n)), bA0, Equal.cong(U32, U32, x => U32.or(x, U32.shrn(U32.shln(c2, 16n), 24n)), U32.shrn(U32.or(c0, U32.shln(c1, 8n)), 24n), U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), bB))
  +bP0 : {U32.shrn(FL.pack4(c0, c1, c2, c3), 24n) == U32.or(U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 24n), U32.shrn(U32.shln(c3, 24n), 24n)) : U32} = FL.shrn_or(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), U32.shln(c3, 24n), 24n)
  +bP : {U32.shrn(FL.pack4(c0, c1, c2, c3), 24n) == U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n)), U32.shrn(U32.shln(c3, 24n), 24n)) : U32} =
    Equal.trans(U32, U32.shrn(FL.pack4(c0, c1, c2, c3), 24n), U32.or(U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 24n), U32.shrn(U32.shln(c3, 24n), 24n)), U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n)), U32.shrn(U32.shln(c3, 24n), 24n)), bP0, Equal.cong(U32, U32, x => U32.or(x, U32.shrn(U32.shln(c3, 24n), 24n)), U32.shrn(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)), 24n), U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n)), bA))
  +e2 : {U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 24n)) == U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n)), U32.shrn(U32.shln(c3, 24n), 24n))) : U32} =
    Equal.cong(U32, U32, x => U32.and(255, x), U32.shrn(FL.pack4(c0, c1, c2, c3), 24n), U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n)), U32.shrn(U32.shln(c3, 24n), 24n)), bP)
  +d01 : {U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n))) == U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 24n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n))) : U32} = FL.u32_and_or_distrib_l(255, U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n))
  +d0120 : {U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n))) == U32.or(U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))) : U32} = FL.u32_and_or_distrib_l(255, U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n))
  +d012 : {U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n))) == U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 24n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))) : U32} =
    Equal.trans(U32, U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n))), U32.or(U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 24n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), d0120, Equal.cong(U32, U32, x => U32.or(x, U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), U32.and(255, U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n))), U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 24n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n))), d01))
  +d01230 : {U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n)), U32.shrn(U32.shln(c3, 24n), 24n))) == U32.or(U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))) : U32} = FL.u32_and_or_distrib_l(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n)), U32.shrn(U32.shln(c3, 24n), 24n))
  +d0123 : {U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n)), U32.shrn(U32.shln(c3, 24n), 24n))) == U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 24n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))) : U32} =
    Equal.trans(U32, U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n)), U32.shrn(U32.shln(c3, 24n), 24n))), U32.or(U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 24n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), d01230, Equal.cong(U32, U32, x => U32.or(x, U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), U32.and(255, U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n))), U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 24n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), d012))
  +f0 : {U32.and(255, U32.shrn(U32.shln(c0, 0n), 24n)) == 0 : U32} = FL.m25503(c0, h0)
  +f1 : {U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n)) == 0 : U32} = FL.m25513(c1, h1)
  +f2 : {U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n)) == 0 : U32} = FL.m25523(c2, h2)
  +f3 : {U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n)) == c3 : U32} = FL.m25533(c3, h3)
  Equal.trans(U32, Packed.byte(FL.pack4(c0, c1, c2, c3), 3), U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 24n), 255), c3, e0, Equal.trans(U32, U32.and(U32.shrn(FL.pack4(c0, c1, c2, c3), 24n), 255), U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 24n)), c3, e1, Equal.trans(U32, U32.and(255, U32.shrn(FL.pack4(c0, c1, c2, c3), 24n)), U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n)), U32.shrn(U32.shln(c3, 24n), 24n))), c3, e2, Equal.trans(U32, U32.and(255, U32.or(U32.or(U32.or(U32.shrn(U32.shln(c0, 0n), 24n), U32.shrn(U32.shln(c1, 8n), 24n)), U32.shrn(U32.shln(c2, 16n), 24n)), U32.shrn(U32.shln(c3, 24n), 24n))), U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 24n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), c3, d0123, Equal.trans(U32, U32.or(U32.or(U32.or(U32.and(255, U32.shrn(U32.shln(c0, 0n), 24n)), U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), U32.or(U32.or(U32.or(0, U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), c3, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(xx, U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), U32.and(255, U32.shrn(U32.shln(c0, 0n), 24n)), 0, f0), Equal.trans(U32, U32.or(U32.or(U32.or(0, U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), U32.or(U32.or(U32.or(0, 0), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), c3, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(0, xx), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), U32.and(255, U32.shrn(U32.shln(c1, 8n), 24n)), 0, f1), Equal.trans(U32, U32.or(U32.or(U32.or(0, 0), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n))), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), U32.or(U32.or(U32.or(0, 0), 0), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), c3, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(0, 0), xx), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), U32.and(255, U32.shrn(U32.shln(c2, 16n), 24n)), 0, f2), Equal.trans(U32, U32.or(U32.or(U32.or(0, 0), 0), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n))), U32.or(U32.or(U32.or(0, 0), 0), c3), c3, Equal.cong(U32, U32, xx => U32.or(U32.or(U32.or(0, 0), 0), xx), U32.and(255, U32.shrn(U32.shln(c3, 24n), 24n)), c3, f3), Equal.trans(U32, U32.or(U32.or(U32.or(0, 0), 0), c3), U32.or(U32.or(0, 0), c3), c3, Equal.cong(U32, U32, xx => U32.or(U32.or(xx, 0), c3), U32.or(0, 0), 0, FF5.FF5.u32_or_zero_l(0)), Equal.trans(U32, U32.or(U32.or(0, 0), c3), U32.or(0, c3), c3, Equal.cong(U32, U32, xx => U32.or(xx, c3), U32.or(0, 0), 0, FF5.FF5.u32_or_zero_l(0)), Equal.cong(U32, U32, xx => xx, U32.or(0, c3), c3, FF5.FF5.u32_or_zero_l(c3))))))))))))
