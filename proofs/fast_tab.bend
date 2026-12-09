# Correctness of the fast solver's feedback table (`src/fast/tab.bend`).
#
# Proves:
# 1. `pack5`/`fld`: extracting each 5-bit field of `T.pack5(l0, l1, l2, l3, l4)`
#    recovers `l0..l4` for letters below 32 (`TB.fld_pack5_0` .. `TB.fld_pack5_4`).
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_u32.bend as FU
import ./fast_arith.bend as FA
import ./fast_tbl.bend as FT
import ../src/fast/tab.bend as T
import ../src/fast/arith.bend as A

# ---------------------------------------------------------------------------
# Section 1: 5-bit letter packing (`pack5`) and field extraction (`fld`)
# ---------------------------------------------------------------------------

type TB.B5 is Data:
  B5{b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool}

def TB.b5_of(u: U32) -> TB.B5:
  match u:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, _}}}}}}:
      B5{b0, b1, b2, b3, b4}

def TB.b5_cat(+n: Nat, x: TB.B5, t: Word(n)) -> Word(5n+n):
  match x:
    case B5{b0, b1, b2, b3, b4}:
      WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, t}}}}}

def TB.b5_u32(x: TB.B5) -> U32:
  U32{TB.b5_cat(27n, x, Word.zero(27n))}

def TB.pack_w(x0: TB.B5, x1: TB.B5, x2: TB.B5, x3: TB.B5, x4: TB.B5) -> U32:
  U32{TB.b5_cat(27n, x4,
        TB.b5_cat(22n, x3,
          TB.b5_cat(17n, x2,
            TB.b5_cat(12n, x1,
              TB.b5_cat(7n, x0, Word.zero(7n))))))}

def TB.u32_lt32_zf(+u: U32, +h: {U32.is_lt(u, 32) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(5n, u) == True{} : Bool}:
  +hn : {Nat.is_lt(U32.to_nat(u), FT.FT.pow2(5n)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(u), 32n),
      U32.is_lt(u, 32),
      True{},
      Equal.sym(Bool, U32.is_lt(u, 32), Nat.is_lt(U32.to_nat(u), 32n),
        FU.FU.u32_is_lt_nat(u, 32)),
      h)
  FT.FT.u32_zero_from_of_to_nat_lt(5n, u, hn)

def TB.u32_eq_b5(+u: U32,
    +h: {Arr.Arr.u32_zero_from(5n, u) == True{} : Bool}) ->
  {u == TB.b5_u32(TB.b5_of(u)) : U32}:
  match u:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, +t}}}}}}:
      Equal.cong(Word(27n), U32,
        r => U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, r}}}}}},
        t, Word.zero(27n), Arr.Arr.word_eq_zero(27n, t, h))

def TB.adc_false_l(+p: Nat, +b: Bool, +at: Word(p), +bt: Word(p)) ->
  {Word.adc(1n+p, WCon{False{}, at}, WCon{b, bt}, False{}, False{})
   == WCon{b, Word.adc(p, at, bt, False{}, False{})} : Word(1n+p)}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def TB.adc_false5_l(+p: Nat, +x: TB.B5, +at: Word(p), +bt: Word(p)) ->
  {Word.adc(5n+p,
     WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, at}}}}},
     TB.b5_cat(p, x, bt), False{}, False{})
   == TB.b5_cat(p, x, Word.adc(p, at, bt, False{}, False{})) : Word(5n+p)}:
  match x:
    case B5{+b0, +b1, +b2, +b3, +b4}:
      +e4 = TB.adc_false_l(p, b4, at, bt)
      +e3 = Equal.trans(Word(2n+p),
              Word.adc(2n+p, WCon{False{}, WCon{False{}, at}},
                WCon{b3, WCon{b4, bt}}, False{}, False{}),
              WCon{b3, Word.adc(1n+p, WCon{False{}, at}, WCon{b4, bt}, False{}, False{})},
              WCon{b3, WCon{b4, Word.adc(p, at, bt, False{}, False{})}},
              TB.adc_false_l(1n+p, b3, WCon{False{}, at}, WCon{b4, bt}),
              Equal.cong(Word(1n+p), Word(2n+p), w => WCon{b3, w},
                Word.adc(1n+p, WCon{False{}, at}, WCon{b4, bt}, False{}, False{}),
                WCon{b4, Word.adc(p, at, bt, False{}, False{})}, e4))
      +e2 = Equal.trans(Word(3n+p),
              Word.adc(3n+p, WCon{False{}, WCon{False{}, WCon{False{}, at}}},
                WCon{b2, WCon{b3, WCon{b4, bt}}}, False{}, False{}),
              WCon{b2, Word.adc(2n+p, WCon{False{}, WCon{False{}, at}},
                         WCon{b3, WCon{b4, bt}}, False{}, False{})},
              WCon{b2, WCon{b3, WCon{b4, Word.adc(p, at, bt, False{}, False{})}}},
              TB.adc_false_l(2n+p, b2, WCon{False{}, WCon{False{}, at}},
                WCon{b3, WCon{b4, bt}}),
              Equal.cong(Word(2n+p), Word(3n+p), w => WCon{b2, w},
                Word.adc(2n+p, WCon{False{}, WCon{False{}, at}},
                  WCon{b3, WCon{b4, bt}}, False{}, False{}),
                WCon{b3, WCon{b4, Word.adc(p, at, bt, False{}, False{})}}, e3))
      +e1 = Equal.trans(Word(4n+p),
              Word.adc(4n+p, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, at}}}},
                WCon{b1, WCon{b2, WCon{b3, WCon{b4, bt}}}}, False{}, False{}),
              WCon{b1, Word.adc(3n+p, WCon{False{}, WCon{False{}, WCon{False{}, at}}},
                         WCon{b2, WCon{b3, WCon{b4, bt}}}, False{}, False{})},
              WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.adc(p, at, bt, False{}, False{})}}}},
              TB.adc_false_l(3n+p, b1, WCon{False{}, WCon{False{}, WCon{False{}, at}}},
                WCon{b2, WCon{b3, WCon{b4, bt}}}),
              Equal.cong(Word(3n+p), Word(4n+p), w => WCon{b1, w},
                Word.adc(3n+p, WCon{False{}, WCon{False{}, WCon{False{}, at}}},
                  WCon{b2, WCon{b3, WCon{b4, bt}}}, False{}, False{}),
                WCon{b2, WCon{b3, WCon{b4, Word.adc(p, at, bt, False{}, False{})}}}, e2))
      Equal.trans(Word(5n+p),
        Word.adc(5n+p,
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, at}}}}},
          WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, bt}}}}}, False{}, False{}),
        WCon{b0, Word.adc(4n+p,
                   WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, at}}}},
                   WCon{b1, WCon{b2, WCon{b3, WCon{b4, bt}}}}, False{}, False{})},
        WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.adc(p, at, bt, False{}, False{})}}}}},
        TB.adc_false_l(4n+p, b0,
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, at}}}},
          WCon{b1, WCon{b2, WCon{b3, WCon{b4, bt}}}}),
        Equal.cong(Word(4n+p), Word(5n+p), w => WCon{b0, w},
          Word.adc(4n+p, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, at}}}},
            WCon{b1, WCon{b2, WCon{b3, WCon{b4, bt}}}}, False{}, False{}),
          WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.adc(p, at, bt, False{}, False{})}}}}, e1))

def TB.pack_step34(+x3: TB.B5, +x4: TB.B5) ->
  {U32.add(U32.shln(TB.b5_u32(x3), 5n), TB.b5_u32(x4))
   == U32{TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, Word.zero(22n)))} : U32}:
  match x3:
    case B5{+a0, +a1, +a2, +a3, +a4}:
      +w3 : Word(27n) = TB.b5_cat(22n, B5{a0, a1, a2, a3, a4}, Word.zero(22n))
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.adc(32n,
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w3}}}}},
          TB.b5_cat(27n, x4, Word.zero(27n)), False{}, False{}),
        TB.b5_cat(27n, x4, w3),
        Equal.trans(Word(32n),
          Word.adc(32n,
            WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w3}}}}},
            TB.b5_cat(27n, x4, Word.zero(27n)), False{}, False{}),
          TB.b5_cat(27n, x4, Word.adc(27n, w3, Word.zero(27n), False{}, False{})),
          TB.b5_cat(27n, x4, w3),
          TB.adc_false5_l(27n, x4, w3, Word.zero(27n)),
          Equal.cong(Word(27n), Word(32n), r => TB.b5_cat(27n, x4, r),
            Word.adc(27n, w3, Word.zero(27n), False{}, False{}), w3,
            FA.FA.add_zero_r(27n, w3))))

def TB.pack_step234(+x2: TB.B5, +x3: TB.B5, +x4: TB.B5) ->
  {U32.add(U32.shln(TB.b5_u32(x2), 10n),
     U32{TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, Word.zero(22n)))})
   == U32{TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, Word.zero(17n))))}
   : U32}:
  match x2:
    case B5{+a0, +a1, +a2, +a3, +a4}:
      +w2 : Word(22n) = TB.b5_cat(17n, B5{a0, a1, a2, a3, a4}, Word.zero(17n))
      +w2z : Word(27n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w2}}}}}
      +e_in : {Word.adc(27n, w2z, TB.b5_cat(22n, x3, Word.zero(22n)), False{}, False{})
               == TB.b5_cat(22n, x3, w2) : Word(27n)} =
        Equal.trans(Word(27n),
          Word.adc(27n, w2z, TB.b5_cat(22n, x3, Word.zero(22n)), False{}, False{}),
          TB.b5_cat(22n, x3, Word.adc(22n, w2, Word.zero(22n), False{}, False{})),
          TB.b5_cat(22n, x3, w2),
          TB.adc_false5_l(22n, x3, w2, Word.zero(22n)),
          Equal.cong(Word(22n), Word(27n), r => TB.b5_cat(22n, x3, r),
            Word.adc(22n, w2, Word.zero(22n), False{}, False{}), w2,
            FA.FA.add_zero_r(22n, w2)))
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.adc(32n,
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w2z}}}}},
          TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, Word.zero(22n))), False{}, False{}),
        TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, w2)),
        Equal.trans(Word(32n),
          Word.adc(32n,
            WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w2z}}}}},
            TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, Word.zero(22n))), False{}, False{}),
          TB.b5_cat(27n, x4,
            Word.adc(27n, w2z, TB.b5_cat(22n, x3, Word.zero(22n)), False{}, False{})),
          TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, w2)),
          TB.adc_false5_l(27n, x4, w2z, TB.b5_cat(22n, x3, Word.zero(22n))),
          Equal.cong(Word(27n), Word(32n), r => TB.b5_cat(27n, x4, r),
            Word.adc(27n, w2z, TB.b5_cat(22n, x3, Word.zero(22n)), False{}, False{}),
            TB.b5_cat(22n, x3, w2), e_in)))

def TB.z5(+p: Nat, w: Word(p)) -> Word(5n+p):
  WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}}

def TB.pack_step01(+x0: TB.B5, +x1: TB.B5) ->
  {U32.add(U32.shln(TB.b5_u32(x0), 20n), U32.shln(TB.b5_u32(x1), 15n))
   == U32{TB.z5(27n, TB.z5(22n, TB.z5(17n,
        TB.b5_cat(12n, x1, TB.b5_cat(7n, x0, Word.zero(7n))))))} : U32}:
  match x0 x1:
    case B5{+a0, +a1, +a2, +a3, +a4} B5{+c0, +c1, +c2, +c3, +c4}:
      +w0 : Word(12n) = TB.b5_cat(7n, B5{a0, a1, a2, a3, a4}, Word.zero(7n))
      +e1 : {Word.adc(17n, TB.z5(12n, w0),
               TB.b5_cat(12n, B5{c0, c1, c2, c3, c4}, Word.zero(12n)), False{}, False{})
             == TB.b5_cat(12n, B5{c0, c1, c2, c3, c4}, w0) : Word(17n)} =
        Equal.trans(Word(17n),
          Word.adc(17n, TB.z5(12n, w0),
            TB.b5_cat(12n, B5{c0, c1, c2, c3, c4}, Word.zero(12n)), False{}, False{}),
          TB.b5_cat(12n, B5{c0, c1, c2, c3, c4},
            Word.adc(12n, w0, Word.zero(12n), False{}, False{})),
          TB.b5_cat(12n, B5{c0, c1, c2, c3, c4}, w0),
          TB.adc_false5_l(12n, B5{c0, c1, c2, c3, c4}, w0, Word.zero(12n)),
          Equal.cong(Word(12n), Word(17n),
            r => TB.b5_cat(12n, B5{c0, c1, c2, c3, c4}, r),
            Word.adc(12n, w0, Word.zero(12n), False{}, False{}), w0,
            FA.FA.add_zero_r(12n, w0)))
      Equal.cong(Word(17n), U32,
        r => U32{TB.z5(27n, TB.z5(22n, TB.z5(17n, r)))},
        Word.adc(17n, TB.z5(12n, w0),
          TB.b5_cat(12n, B5{c0, c1, c2, c3, c4}, Word.zero(12n)), False{}, False{}),
        TB.b5_cat(12n, B5{c0, c1, c2, c3, c4}, w0), e1)

def TB.pack_step_all(+x0: TB.B5, +x1: TB.B5, +x2: TB.B5, +x3: TB.B5, +x4: TB.B5) ->
  {U32.add(
     U32{TB.z5(27n, TB.z5(22n, TB.z5(17n,
           TB.b5_cat(12n, x1, TB.b5_cat(7n, x0, Word.zero(7n))))))},
     U32{TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, Word.zero(17n))))})
   == TB.pack_w(x0, x1, x2, x3, x4) : U32}:
  +w01 : Word(17n) = TB.b5_cat(12n, x1, TB.b5_cat(7n, x0, Word.zero(7n)))
  +e2 : {Word.adc(22n, TB.z5(17n, w01), TB.b5_cat(17n, x2, Word.zero(17n)), False{}, False{})
         == TB.b5_cat(17n, x2, w01) : Word(22n)} =
    Equal.trans(Word(22n),
      Word.adc(22n, TB.z5(17n, w01), TB.b5_cat(17n, x2, Word.zero(17n)), False{}, False{}),
      TB.b5_cat(17n, x2, Word.adc(17n, w01, Word.zero(17n), False{}, False{})),
      TB.b5_cat(17n, x2, w01),
      TB.adc_false5_l(17n, x2, w01, Word.zero(17n)),
      Equal.cong(Word(17n), Word(22n), r => TB.b5_cat(17n, x2, r),
        Word.adc(17n, w01, Word.zero(17n), False{}, False{}), w01,
        FA.FA.add_zero_r(17n, w01)))
  +e3 : {Word.adc(27n, TB.z5(22n, TB.z5(17n, w01)),
           TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, Word.zero(17n))), False{}, False{})
         == TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, w01)) : Word(27n)} =
    Equal.trans(Word(27n),
      Word.adc(27n, TB.z5(22n, TB.z5(17n, w01)),
        TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, Word.zero(17n))), False{}, False{}),
      TB.b5_cat(22n, x3,
        Word.adc(22n, TB.z5(17n, w01), TB.b5_cat(17n, x2, Word.zero(17n)), False{}, False{})),
      TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, w01)),
      TB.adc_false5_l(22n, x3, TB.z5(17n, w01), TB.b5_cat(17n, x2, Word.zero(17n))),
      Equal.cong(Word(22n), Word(27n), r => TB.b5_cat(22n, x3, r),
        Word.adc(22n, TB.z5(17n, w01), TB.b5_cat(17n, x2, Word.zero(17n)), False{}, False{}),
        TB.b5_cat(17n, x2, w01), e2))
  Equal.cong(Word(32n), U32, w => U32{w},
    Word.adc(32n, TB.z5(27n, TB.z5(22n, TB.z5(17n, w01))),
      TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, Word.zero(17n)))),
      False{}, False{}),
    TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, w01))),
    Equal.trans(Word(32n),
      Word.adc(32n, TB.z5(27n, TB.z5(22n, TB.z5(17n, w01))),
        TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, Word.zero(17n)))),
        False{}, False{}),
      TB.b5_cat(27n, x4,
        Word.adc(27n, TB.z5(22n, TB.z5(17n, w01)),
          TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, Word.zero(17n))), False{}, False{})),
      TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, w01))),
      TB.adc_false5_l(27n, x4, TB.z5(22n, TB.z5(17n, w01)),
        TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, Word.zero(17n)))),
      Equal.cong(Word(27n), Word(32n), r => TB.b5_cat(27n, x4, r),
        Word.adc(27n, TB.z5(22n, TB.z5(17n, w01)),
          TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, Word.zero(17n))), False{}, False{}),
        TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, w01)), e3)))

def TB.pack5_b5(+x0: TB.B5, +x1: TB.B5, +x2: TB.B5, +x3: TB.B5, +x4: TB.B5) ->
  {T.pack5(TB.b5_u32(x0), TB.b5_u32(x1), TB.b5_u32(x2), TB.b5_u32(x3), TB.b5_u32(x4))
   == TB.pack_w(x0, x1, x2, x3, x4) : U32}:
  +lhs : U32 = U32.add(U32.shln(TB.b5_u32(x0), 20n), U32.shln(TB.b5_u32(x1), 15n))
  +rhs0 : U32 = U32.add(U32.shln(TB.b5_u32(x3), 5n), TB.b5_u32(x4))
  +rhs : U32 = U32.add(U32.shln(TB.b5_u32(x2), 10n), rhs0)
  +t01 : U32 = U32{TB.z5(27n, TB.z5(22n, TB.z5(17n,
                 TB.b5_cat(12n, x1, TB.b5_cat(7n, x0, Word.zero(7n))))))}
  +t34 : U32 = U32{TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, Word.zero(22n)))}
  +t234 : U32 = U32{TB.b5_cat(27n, x4, TB.b5_cat(22n, x3, TB.b5_cat(17n, x2, Word.zero(17n))))}
  +erhs : {rhs == t234 : U32} =
    Equal.trans(U32, rhs, U32.add(U32.shln(TB.b5_u32(x2), 10n), t34), t234,
      Equal.cong(U32, U32, u => U32.add(U32.shln(TB.b5_u32(x2), 10n), u),
        rhs0, t34, TB.pack_step34(x3, x4)),
      TB.pack_step234(x2, x3, x4))
  Equal.trans(U32,
    U32.add(lhs, rhs),
    U32.add(t01, t234),
    TB.pack_w(x0, x1, x2, x3, x4),
    Equal.trans(U32,
      U32.add(lhs, rhs),
      U32.add(t01, rhs),
      U32.add(t01, t234),
      Equal.cong(U32, U32, u => U32.add(u, rhs), lhs, t01, TB.pack_step01(x0, x1)),
      Equal.cong(U32, U32, u => U32.add(t01, u), rhs, t234, erhs)),
    TB.pack_step_all(x0, x1, x2, x3, x4))

def TB.word_and_zero_r(+m: Nat, +w: Word(m)) ->
  {Word.and(m, w, Word.zero(m)) == Word.zero(m) : Word(m)}:
  match m:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          Equal.trans(Word(1n+p),
            WCon{Bool.and(b, False{}), Word.and(p, t, Word.zero(p))},
            WCon{False{}, Word.and(p, t, Word.zero(p))},
            WCon{False{}, Word.zero(p)},
            Equal.cong(Bool, Word(1n+p), x => WCon{x, Word.and(p, t, Word.zero(p))},
              Bool.and(b, False{}), False{}, Arr.Arr.bool_and_false_r(b)),
            Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x},
              Word.and(p, t, Word.zero(p)), Word.zero(p), TB.word_and_zero_r(p, t)))

def TB.and_cat5_31(+x: TB.B5, +t: Word(27n)) ->
  {U32.and(U32{TB.b5_cat(27n, x, t)}, 31) == TB.b5_u32(x) : U32}:
  match x:
    case B5{+b0, +b1, +b2, +b3, +b4}:
      +et = TB.word_and_zero_r(27n, t)
      +eb4 = Arr.Arr.bool_and_true_r(b4)
      +eb3 = Arr.Arr.bool_and_true_r(b3)
      +eb2 = Arr.Arr.bool_and_true_r(b2)
      +eb1 = Arr.Arr.bool_and_true_r(b1)
      +eb0 = Arr.Arr.bool_and_true_r(b0)
      %et : {U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), Word.and(27n, t, Word.zero(27n))}}}}}}
             == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, _}}}}}} : U32}
      %eb4 : {U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), Word.and(27n, t, Word.zero(27n))}}}}}}
              == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, Word.and(27n, t, Word.zero(27n))}}}}}} : U32}
      %eb3 : {U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), Word.and(27n, t, Word.zero(27n))}}}}}}
              == U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.and(b4, True{}), Word.and(27n, t, Word.zero(27n))}}}}}} : U32}
      %eb2 : {U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), Word.and(27n, t, Word.zero(27n))}}}}}}
              == U32{WCon{b0, WCon{b1, WCon{_, WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), Word.and(27n, t, Word.zero(27n))}}}}}} : U32}
      %eb1 : {U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), Word.and(27n, t, Word.zero(27n))}}}}}}
              == U32{WCon{b0, WCon{_, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), Word.and(27n, t, Word.zero(27n))}}}}}} : U32}
      %eb0 : {U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), Word.and(27n, t, Word.zero(27n))}}}}}}
              == U32{WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), Word.and(27n, t, Word.zero(27n))}}}}}} : U32}
      {==}

def TB.fld_pack_w_20(+x0: TB.B5, +x1: TB.B5, +x2: TB.B5, +x3: TB.B5, +x4: TB.B5) ->
  {T.fld(TB.pack_w(x0, x1, x2, x3, x4), 20n) == TB.b5_u32(x0) : U32}:
  match x0 x1 x2 x3 x4:
    case B5{+a0, +a1, +a2, +a3, +a4} B5{_, _, _, _, _} B5{_, _, _, _, _} B5{_, _, _, _, _} B5{_, _, _, _, _}:
      TB.and_cat5_31(B5{a0, a1, a2, a3, a4}, Word.zero(27n))

def TB.fld_pack_w_15(+x0: TB.B5, +x1: TB.B5, +x2: TB.B5, +x3: TB.B5, +x4: TB.B5) ->
  {T.fld(TB.pack_w(x0, x1, x2, x3, x4), 15n) == TB.b5_u32(x1) : U32}:
  match x0 x1 x2 x3 x4:
    case B5{+a0, +a1, +a2, +a3, +a4} B5{+c0, +c1, +c2, +c3, +c4} B5{_, _, _, _, _} B5{_, _, _, _, _} B5{_, _, _, _, _}:
      TB.and_cat5_31(B5{c0, c1, c2, c3, c4},
        TB.b5_cat(22n, B5{a0, a1, a2, a3, a4}, Word.zero(22n)))

def TB.fld_pack_w_10(+x0: TB.B5, +x1: TB.B5, +x2: TB.B5, +x3: TB.B5, +x4: TB.B5) ->
  {T.fld(TB.pack_w(x0, x1, x2, x3, x4), 10n) == TB.b5_u32(x2) : U32}:
  match x0 x1 x2 x3 x4:
    case B5{+a0, +a1, +a2, +a3, +a4} B5{+c0, +c1, +c2, +c3, +c4} B5{+d0, +d1, +d2, +d3, +d4} B5{_, _, _, _, _} B5{_, _, _, _, _}:
      TB.and_cat5_31(B5{d0, d1, d2, d3, d4},
        TB.b5_cat(22n, B5{c0, c1, c2, c3, c4},
          TB.b5_cat(17n, B5{a0, a1, a2, a3, a4}, Word.zero(17n))))

def TB.fld_pack_w_5(+x0: TB.B5, +x1: TB.B5, +x2: TB.B5, +x3: TB.B5, +x4: TB.B5) ->
  {T.fld(TB.pack_w(x0, x1, x2, x3, x4), 5n) == TB.b5_u32(x3) : U32}:
  match x0 x1 x2 x3 x4:
    case B5{+a0, +a1, +a2, +a3, +a4} B5{+c0, +c1, +c2, +c3, +c4} B5{+d0, +d1, +d2, +d3, +d4} B5{+f0, +f1, +f2, +f3, +f4} B5{_, _, _, _, _}:
      TB.and_cat5_31(B5{f0, f1, f2, f3, f4},
        TB.b5_cat(22n, B5{d0, d1, d2, d3, d4},
          TB.b5_cat(17n, B5{c0, c1, c2, c3, c4},
            TB.b5_cat(12n, B5{a0, a1, a2, a3, a4}, Word.zero(12n)))))

def TB.fld_pack_w_0(+x0: TB.B5, +x1: TB.B5, +x2: TB.B5, +x3: TB.B5, +x4: TB.B5) ->
  {T.fld(TB.pack_w(x0, x1, x2, x3, x4), 0n) == TB.b5_u32(x4) : U32}:
  TB.and_cat5_31(x4,
    TB.b5_cat(22n, x3,
      TB.b5_cat(17n, x2,
        TB.b5_cat(12n, x1,
          TB.b5_cat(7n, x0, Word.zero(7n))))))

def TB.pack5_eq_pack_w(+l0: U32, +l1: U32, +l2: U32, +l3: U32, +l4: U32,
    +h0: {U32.is_lt(l0, 32) == True{} : Bool},
    +h1: {U32.is_lt(l1, 32) == True{} : Bool},
    +h2: {U32.is_lt(l2, 32) == True{} : Bool},
    +h3: {U32.is_lt(l3, 32) == True{} : Bool},
    +h4: {U32.is_lt(l4, 32) == True{} : Bool}) ->
  {T.pack5(l0, l1, l2, l3, l4)
   == TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4))
   : U32}:
  +e0 = Equal.sym(U32, l0, TB.b5_u32(TB.b5_of(l0)), TB.u32_eq_b5(l0, TB.u32_lt32_zf(l0, h0)))
  +e1 = Equal.sym(U32, l1, TB.b5_u32(TB.b5_of(l1)), TB.u32_eq_b5(l1, TB.u32_lt32_zf(l1, h1)))
  +e2 = Equal.sym(U32, l2, TB.b5_u32(TB.b5_of(l2)), TB.u32_eq_b5(l2, TB.u32_lt32_zf(l2, h2)))
  +e3 = Equal.sym(U32, l3, TB.b5_u32(TB.b5_of(l3)), TB.u32_eq_b5(l3, TB.u32_lt32_zf(l3, h3)))
  +e4 = Equal.sym(U32, l4, TB.b5_u32(TB.b5_of(l4)), TB.u32_eq_b5(l4, TB.u32_lt32_zf(l4, h4)))
  %e0 : {T.pack5(_, l1, l2, l3, l4)
         == TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)) : U32}
  %e1 : {T.pack5(TB.b5_u32(TB.b5_of(l0)), _, l2, l3, l4)
         == TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)) : U32}
  %e2 : {T.pack5(TB.b5_u32(TB.b5_of(l0)), TB.b5_u32(TB.b5_of(l1)), _, l3, l4)
         == TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)) : U32}
  %e3 : {T.pack5(TB.b5_u32(TB.b5_of(l0)), TB.b5_u32(TB.b5_of(l1)), TB.b5_u32(TB.b5_of(l2)), _, l4)
         == TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)) : U32}
  %e4 : {T.pack5(TB.b5_u32(TB.b5_of(l0)), TB.b5_u32(TB.b5_of(l1)), TB.b5_u32(TB.b5_of(l2)), TB.b5_u32(TB.b5_of(l3)), _)
         == TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)) : U32}
  TB.pack5_b5(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4))

def TB.fld_pack5_0(+l0: U32, +l1: U32, +l2: U32, +l3: U32, +l4: U32,
    +h0: {U32.is_lt(l0, 32) == True{} : Bool},
    +h1: {U32.is_lt(l1, 32) == True{} : Bool},
    +h2: {U32.is_lt(l2, 32) == True{} : Bool},
    +h3: {U32.is_lt(l3, 32) == True{} : Bool},
    +h4: {U32.is_lt(l4, 32) == True{} : Bool}) ->
  {T.fld(T.pack5(l0, l1, l2, l3, l4), 20n) == l0 : U32}:
  Equal.trans(U32,
    T.fld(T.pack5(l0, l1, l2, l3, l4), 20n),
    T.fld(TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)), 20n),
    l0,
    Equal.cong(U32, U32, u => T.fld(u, 20n),
      T.pack5(l0, l1, l2, l3, l4),
      TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)),
      TB.pack5_eq_pack_w(l0, l1, l2, l3, l4, h0, h1, h2, h3, h4)),
    Equal.trans(U32,
      T.fld(TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)), 20n),
      TB.b5_u32(TB.b5_of(l0)), l0,
      TB.fld_pack_w_20(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)),
      Equal.sym(U32, l0, TB.b5_u32(TB.b5_of(l0)),
        TB.u32_eq_b5(l0, TB.u32_lt32_zf(l0, h0)))))

def TB.fld_pack5_1(+l0: U32, +l1: U32, +l2: U32, +l3: U32, +l4: U32,
    +h0: {U32.is_lt(l0, 32) == True{} : Bool},
    +h1: {U32.is_lt(l1, 32) == True{} : Bool},
    +h2: {U32.is_lt(l2, 32) == True{} : Bool},
    +h3: {U32.is_lt(l3, 32) == True{} : Bool},
    +h4: {U32.is_lt(l4, 32) == True{} : Bool}) ->
  {T.fld(T.pack5(l0, l1, l2, l3, l4), 15n) == l1 : U32}:
  Equal.trans(U32,
    T.fld(T.pack5(l0, l1, l2, l3, l4), 15n),
    T.fld(TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)), 15n),
    l1,
    Equal.cong(U32, U32, u => T.fld(u, 15n),
      T.pack5(l0, l1, l2, l3, l4),
      TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)),
      TB.pack5_eq_pack_w(l0, l1, l2, l3, l4, h0, h1, h2, h3, h4)),
    Equal.trans(U32,
      T.fld(TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)), 15n),
      TB.b5_u32(TB.b5_of(l1)), l1,
      TB.fld_pack_w_15(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)),
      Equal.sym(U32, l1, TB.b5_u32(TB.b5_of(l1)),
        TB.u32_eq_b5(l1, TB.u32_lt32_zf(l1, h1)))))

def TB.fld_pack5_2(+l0: U32, +l1: U32, +l2: U32, +l3: U32, +l4: U32,
    +h0: {U32.is_lt(l0, 32) == True{} : Bool},
    +h1: {U32.is_lt(l1, 32) == True{} : Bool},
    +h2: {U32.is_lt(l2, 32) == True{} : Bool},
    +h3: {U32.is_lt(l3, 32) == True{} : Bool},
    +h4: {U32.is_lt(l4, 32) == True{} : Bool}) ->
  {T.fld(T.pack5(l0, l1, l2, l3, l4), 10n) == l2 : U32}:
  Equal.trans(U32,
    T.fld(T.pack5(l0, l1, l2, l3, l4), 10n),
    T.fld(TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)), 10n),
    l2,
    Equal.cong(U32, U32, u => T.fld(u, 10n),
      T.pack5(l0, l1, l2, l3, l4),
      TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)),
      TB.pack5_eq_pack_w(l0, l1, l2, l3, l4, h0, h1, h2, h3, h4)),
    Equal.trans(U32,
      T.fld(TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)), 10n),
      TB.b5_u32(TB.b5_of(l2)), l2,
      TB.fld_pack_w_10(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)),
      Equal.sym(U32, l2, TB.b5_u32(TB.b5_of(l2)),
        TB.u32_eq_b5(l2, TB.u32_lt32_zf(l2, h2)))))

def TB.fld_pack5_3(+l0: U32, +l1: U32, +l2: U32, +l3: U32, +l4: U32,
    +h0: {U32.is_lt(l0, 32) == True{} : Bool},
    +h1: {U32.is_lt(l1, 32) == True{} : Bool},
    +h2: {U32.is_lt(l2, 32) == True{} : Bool},
    +h3: {U32.is_lt(l3, 32) == True{} : Bool},
    +h4: {U32.is_lt(l4, 32) == True{} : Bool}) ->
  {T.fld(T.pack5(l0, l1, l2, l3, l4), 5n) == l3 : U32}:
  Equal.trans(U32,
    T.fld(T.pack5(l0, l1, l2, l3, l4), 5n),
    T.fld(TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)), 5n),
    l3,
    Equal.cong(U32, U32, u => T.fld(u, 5n),
      T.pack5(l0, l1, l2, l3, l4),
      TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)),
      TB.pack5_eq_pack_w(l0, l1, l2, l3, l4, h0, h1, h2, h3, h4)),
    Equal.trans(U32,
      T.fld(TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)), 5n),
      TB.b5_u32(TB.b5_of(l3)), l3,
      TB.fld_pack_w_5(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)),
      Equal.sym(U32, l3, TB.b5_u32(TB.b5_of(l3)),
        TB.u32_eq_b5(l3, TB.u32_lt32_zf(l3, h3)))))

def TB.fld_pack5_4(+l0: U32, +l1: U32, +l2: U32, +l3: U32, +l4: U32,
    +h0: {U32.is_lt(l0, 32) == True{} : Bool},
    +h1: {U32.is_lt(l1, 32) == True{} : Bool},
    +h2: {U32.is_lt(l2, 32) == True{} : Bool},
    +h3: {U32.is_lt(l3, 32) == True{} : Bool},
    +h4: {U32.is_lt(l4, 32) == True{} : Bool}) ->
  {T.fld(T.pack5(l0, l1, l2, l3, l4), 0n) == l4 : U32}:
  Equal.trans(U32,
    T.fld(T.pack5(l0, l1, l2, l3, l4), 0n),
    T.fld(TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)), 0n),
    l4,
    Equal.cong(U32, U32, u => T.fld(u, 0n),
      T.pack5(l0, l1, l2, l3, l4),
      TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)),
      TB.pack5_eq_pack_w(l0, l1, l2, l3, l4, h0, h1, h2, h3, h4)),
    Equal.trans(U32,
      T.fld(TB.pack_w(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)), 0n),
      TB.b5_u32(TB.b5_of(l4)), l4,
      TB.fld_pack_w_0(TB.b5_of(l0), TB.b5_of(l1), TB.b5_of(l2), TB.b5_of(l3), TB.b5_of(l4)),
      Equal.sym(U32, l4, TB.b5_u32(TB.b5_of(l4)),
        TB.u32_eq_b5(l4, TB.u32_lt32_zf(l4, h4)))))
