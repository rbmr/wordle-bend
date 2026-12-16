# Correctness of the fast solver's feedback table (`src/fast/tab.bend`).
#
# Proves:
# 1. `pack5`/`fld`: extracting each 5-bit field of `T.pack5(l0, l1, l2, l3, l4)`
#    recovers `l0..l4` for letters below 32 (`TB.fld_pack5_0` .. `TB.fld_pack5_4`).
# 2. `resp`: branchless base-3 response `TB.resp_words(gp, sp)` equals the
#    base-3 encoding (`Gray=0`, `Green=1`, `Yellow=2`, position 0 least
#    significant, all-green = 121) of `Feedback.feedback` on the unpacked
#    5-letter words (`TB.resp_words_eq`, `TB.resp_pack5`, `TB.resp_nat_words`),
#    is below 243 (`TB.resp_lt_243`), reflects `121` to `Feedback.word_eq`
#    (`TB.resp_is_121_eq`), round-trips with `TB.decode_b3` (`TB.resp_decode_eq`),
#    and stands in exact bijection (`TB.b3_of_fb5` / `TB.fb5_of_b3`) with the
#    10-bit encoding of `proofs/fast_fb5.bend` (`TB.resp_eq_b3_of_fb5`,
#    `TB.fb5_of_b3_resp`, `TB.b3_eq_iff_fb_eq`).
# 3. `fill_fb`: the table-building loop (`T.fb_go` / `T.fill_fb`) computes the
#    pure view `TB.fb_rows` (`TB.fill_fb_view`), writes `TB.resp_words` (and
#    hence the base-3 reference feedback) of `gpack[g]` and `cpack[i]` into
#    cell `g * c + i` for every `g < gg` and `i < c` (`TB.fill_fb_cell`,
#    `TB.fill_fb_feedback`), and leaves every cell at or above `off_z1`
#    unchanged (`TB.fill_fb_frame`).
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_u32.bend as FU
import ./fast_arith.bend as FA
import ./fast_tbl.bend as FT
import ./fast_fb5.bend as FF5
import ./fast_mul.bend as FM
import ./fast_geo.bend as GL
import ./fast_view.bend as EV
import ../src/feedback.bend as Feedback
import ../src/solve_fast.bend as SolveFast
import ../src/fast/tab.bend as T
import ../src/fast/arith.bend as A
import ../src/fast/geo.bend as G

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

# ---------------------------------------------------------------------------
# Section 2: Letter-count arithmetic for `Feedback.feedback`
# ---------------------------------------------------------------------------

def TB.nat_eq_refl(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      TB.nat_eq_refl(p)

def TB.nat_eq_sym(+a: Nat, +b: Nat) ->
  {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      TB.nat_eq_sym(ap, bp)

def TB.nat_eq_true(+a: Nat, +b: Nat,
    +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      Empty.absurd({0n == 1n+bp : Nat}, Logic.Proof.false_ne_true(h))
    case 1n+ap 0n:
      Empty.absurd({1n+ap == 0n : Nat}, Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, x => 1n+x, ap, bp, TB.nat_eq_true(ap, bp, h))

def TB.nat_sub_zero_l(b: Nat) -> {Nat.sub(0n, b) == 0n : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+bp:
      {==}

def TB.nat_sub_b2n_add(b: Bool, +k: Nat) ->
  {Nat.sub(Nat.add(FU.FU.b2n(b), k), FU.FU.b2n(b)) == k : Nat}:
  match b:
    case True{}:
      FT.FT.nat_sub_zero(k)
    case False{}:
      FT.FT.nat_sub_zero(k)

def TB.gt_zero_sub(+a: Nat, +b: Nat) ->
  {Nat.is_lt(0n, Nat.sub(a, b)) == Nat.is_lt(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      TB.gt_zero_sub(ap, bp)

def TB.count(+x: Nat, xs: +List<Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      Nat.add(FU.FU.b2n(Nat.is_eq(x, h)), TB.count(x, t))

def TB.c_list(+x: Nat, gs: +List<Nat>, ss: +List<Nat>) -> Nat:
  match gs ss:
    case Con{g, gt} Con{s, st}:
      Nat.add(FU.FU.b2n(Nat.is_eq(s, x)), TB.c_list(x, gt, st))
    case _ _:
      0n

def TB.gc_list(+x: Nat, gs: +List<Nat>, ss: +List<Nat>) -> Nat:
  match gs ss:
    case Con{+g, gt} Con{s, st}:
      Nat.add(FU.FU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(x, g))),
              TB.gc_list(x, gt, st))
    case _ _:
      0n

def TB.count_ng1(+x: Nat, +g: Nat, +s: Nat) -> Nat:
  Feedback.Bool.case(Nat, Nat.is_eq(g, s), 0n, FU.FU.b2n(Nat.is_eq(x, s)))

def TB.ng1_add_case(+x: Nat, +g: Nat, +s: Nat, eq: Bool,
    +heq: {eq == Nat.is_eq(g, s) : Bool}) ->
  {Nat.add(FU.FU.b2n(Bool.and(eq, Nat.is_eq(x, g))),
           Feedback.Bool.case(Nat, eq, 0n, FU.FU.b2n(Nat.is_eq(x, s))))
   == FU.FU.b2n(Nat.is_eq(s, x)) : Nat}:
  match eq:
    case True{}:
      +egs : {g == s : Nat} =
        TB.nat_eq_true(g, s, Equal.sym(Bool, True{}, Nat.is_eq(g, s), heq))
      Equal.trans(Nat,
        Nat.add(FU.FU.b2n(Nat.is_eq(x, g)), 0n),
        FU.FU.b2n(Nat.is_eq(x, g)),
        FU.FU.b2n(Nat.is_eq(s, x)),
        NatProof.NatPrf.add_zero(FU.FU.b2n(Nat.is_eq(x, g))),
        Equal.trans(Nat,
          FU.FU.b2n(Nat.is_eq(x, g)),
          FU.FU.b2n(Nat.is_eq(x, s)),
          FU.FU.b2n(Nat.is_eq(s, x)),
          Equal.cong(Nat, Nat, z => FU.FU.b2n(Nat.is_eq(x, z)), g, s, egs),
          Equal.cong(Bool, Nat, b => FU.FU.b2n(b),
            Nat.is_eq(x, s), Nat.is_eq(s, x), TB.nat_eq_sym(x, s))))
    case False{}:
      Equal.cong(Bool, Nat, b => FU.FU.b2n(b),
        Nat.is_eq(x, s), Nat.is_eq(s, x), TB.nat_eq_sym(x, s))

def TB.count_ng_cons(+x: Nat, +g: Nat, +s: Nat, +rest: +List<Nat>, eq: Bool) ->
  {TB.count(x, Feedback.Bool.case(+List<Nat>, eq, rest, s <> rest))
   == Nat.add(Feedback.Bool.case(Nat, eq, 0n, FU.FU.b2n(Nat.is_eq(x, s))),
              TB.count(x, rest)) : Nat}:
  match eq:
    case True{}:
      {==}
    case False{}:
      {==}

def TB.count_non_green_add(+x: Nat, gs: +List<Nat>, ss: +List<Nat>) ->
  {Nat.add(TB.gc_list(x, gs, ss), TB.count(x, Feedback.non_green(gs, ss)))
   == TB.c_list(x, gs, ss) : Nat}:
  match gs ss:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+g, +gt} Con{+s, +st}:
      +a : Nat = FU.FU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(x, g)))
      +b : Nat = TB.gc_list(x, gt, st)
      +c : Nat = TB.count_ng1(x, g, s)
      +d : Nat = TB.count(x, Feedback.non_green(gt, st))
      +ec : {TB.count(x, Feedback.non_green(g <> gt, s <> st))
             == Nat.add(c, d) : Nat} =
        TB.count_ng_cons(x, g, s, Feedback.non_green(gt, st), Nat.is_eq(g, s))
      +eh : {Nat.add(a, c) == FU.FU.b2n(Nat.is_eq(s, x)) : Nat} =
        TB.ng1_add_case(x, g, s, Nat.is_eq(g, s), {==})
      +et : {Nat.add(b, d) == TB.c_list(x, gt, st) : Nat} =
        TB.count_non_green_add(x, gt, st)
      Equal.trans(Nat,
        Nat.add(Nat.add(a, b), TB.count(x, Feedback.non_green(g <> gt, s <> st))),
        Nat.add(Nat.add(a, b), Nat.add(c, d)),
        Nat.add(FU.FU.b2n(Nat.is_eq(s, x)), TB.c_list(x, gt, st)),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(a, b), z),
          TB.count(x, Feedback.non_green(g <> gt, s <> st)), Nat.add(c, d), ec),
        Equal.trans(Nat,
          Nat.add(Nat.add(a, b), Nat.add(c, d)),
          Nat.add(Nat.add(a, c), Nat.add(b, d)),
          Nat.add(FU.FU.b2n(Nat.is_eq(s, x)), TB.c_list(x, gt, st)),
          NatProof.NatPrf.add4(a, b, c, d),
          Equal.trans(Nat,
            Nat.add(Nat.add(a, c), Nat.add(b, d)),
            Nat.add(FU.FU.b2n(Nat.is_eq(s, x)), Nat.add(b, d)),
            Nat.add(FU.FU.b2n(Nat.is_eq(s, x)), TB.c_list(x, gt, st)),
            Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(b, d)),
              Nat.add(a, c), FU.FU.b2n(Nat.is_eq(s, x)), eh),
            Equal.cong(Nat, Nat, z => Nat.add(FU.FU.b2n(Nat.is_eq(s, x)), z),
              Nat.add(b, d), TB.c_list(x, gt, st), et))))

def TB.consume_color_spec(+x: Nat, +pool: +List<Nat>, same: Bool,
    +es: {same == Feedback.next_letter_same(x, pool) : Bool}) ->
  {Feedback.consume_color(x, pool, same)
   == Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, TB.count(x, pool)),
        Feedback.Yellow{}, Feedback.Gray{}) : Feedback.Color}:
  match pool:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match same:
        case True{}:
          +eh : {Nat.is_eq(x, h) == True{} : Bool} =
            Equal.sym(Bool, True{}, Nat.is_eq(x, h), es)
          +ec : {TB.count(x, h <> t) == 1n+TB.count(x, t) : Nat} =
            Equal.cong(Bool, Nat, b => Nat.add(FU.FU.b2n(b), TB.count(x, t)),
              Nat.is_eq(x, h), True{}, eh)
          Equal.cong(Nat, Feedback.Color,
            n => Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, n),
                   Feedback.Yellow{}, Feedback.Gray{}),
            1n+TB.count(x, t), TB.count(x, h <> t),
            Equal.sym(Nat, TB.count(x, h <> t), 1n+TB.count(x, t), ec))
        case False{}:
          +eh : {Nat.is_eq(x, h) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_eq(x, h), es)
          +ec : {TB.count(x, h <> t) == TB.count(x, t) : Nat} =
            Equal.cong(Bool, Nat, b => Nat.add(FU.FU.b2n(b), TB.count(x, t)),
              Nat.is_eq(x, h), False{}, eh)
          Equal.trans(Feedback.Color,
            Feedback.consume_color(x, t, Feedback.next_letter_same(x, t)),
            Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, TB.count(x, t)),
              Feedback.Yellow{}, Feedback.Gray{}),
            Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, TB.count(x, h <> t)),
              Feedback.Yellow{}, Feedback.Gray{}),
            TB.consume_color_spec(x, t, Feedback.next_letter_same(x, t), {==}),
            Equal.cong(Nat, Feedback.Color,
              n => Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, n),
                     Feedback.Yellow{}, Feedback.Gray{}),
              TB.count(x, t), TB.count(x, h <> t),
              Equal.sym(Nat, TB.count(x, h <> t), TB.count(x, t), ec)))

def TB.count_cp_false(+x: Nat, +y: Nat, +h: Nat, +ct: Nat, +cp: Nat, eqyx: Bool,
    +hxh: {Nat.is_eq(x, h) == False{} : Bool},
    +hyx: {eqyx == Nat.is_eq(y, x) : Bool},
    +ih: {cp == Nat.sub(ct, FU.FU.b2n(eqyx)) : Nat}) ->
  {Nat.add(FU.FU.b2n(Nat.is_eq(y, h)), cp)
   == Nat.sub(Nat.add(FU.FU.b2n(Nat.is_eq(y, h)), ct), FU.FU.b2n(eqyx)) : Nat}:
  match eqyx:
    case True{}:
      +eyx : {y == x : Nat} =
        TB.nat_eq_true(y, x, Equal.sym(Bool, True{}, Nat.is_eq(y, x), hyx))
      +eyh : {Nat.is_eq(y, h) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(y, h), Nat.is_eq(x, h), False{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, h), y, x, eyx), hxh)
      Equal.trans(Nat,
        Nat.add(FU.FU.b2n(Nat.is_eq(y, h)), cp),
        cp,
        Nat.sub(Nat.add(FU.FU.b2n(Nat.is_eq(y, h)), ct), 1n),
        Equal.cong(Bool, Nat, b => Nat.add(FU.FU.b2n(b), cp),
          Nat.is_eq(y, h), False{}, eyh),
        Equal.trans(Nat,
          cp,
          Nat.sub(ct, 1n),
          Nat.sub(Nat.add(FU.FU.b2n(Nat.is_eq(y, h)), ct), 1n),
          ih,
          Equal.cong(Bool, Nat, b => Nat.sub(Nat.add(FU.FU.b2n(b), ct), 1n),
            False{}, Nat.is_eq(y, h),
            Equal.sym(Bool, Nat.is_eq(y, h), False{}, eyh))))
    case False{}:
      +ecp : {cp == ct : Nat} =
        Equal.trans(Nat, cp, Nat.sub(ct, 0n), ct, ih, FT.FT.nat_sub_zero(ct))
      Equal.trans(Nat,
        Nat.add(FU.FU.b2n(Nat.is_eq(y, h)), cp),
        Nat.add(FU.FU.b2n(Nat.is_eq(y, h)), ct),
        Nat.sub(Nat.add(FU.FU.b2n(Nat.is_eq(y, h)), ct), 0n),
        Equal.cong(Nat, Nat, z => Nat.add(FU.FU.b2n(Nat.is_eq(y, h)), z),
          cp, ct, ecp),
        Equal.sym(Nat, Nat.sub(Nat.add(FU.FU.b2n(Nat.is_eq(y, h)), ct), 0n),
          Nat.add(FU.FU.b2n(Nat.is_eq(y, h)), ct),
          FT.FT.nat_sub_zero(Nat.add(FU.FU.b2n(Nat.is_eq(y, h)), ct))))

def TB.count_consume_pool(+x: Nat, +y: Nat, +pool: +List<Nat>, same: Bool,
    +es: {same == Feedback.next_letter_same(x, pool) : Bool}) ->
  {TB.count(y, Feedback.consume_pool(x, pool, same))
   == Nat.sub(TB.count(y, pool), FU.FU.b2n(Nat.is_eq(y, x))) : Nat}:
  match pool:
    case Nil{}:
      Equal.sym(Nat, Nat.sub(0n, FU.FU.b2n(Nat.is_eq(y, x))), 0n,
        TB.nat_sub_zero_l(FU.FU.b2n(Nat.is_eq(y, x))))
    case Con{+h, +t}:
      match same:
        case True{}:
          +exh : {x == h : Nat} =
            TB.nat_eq_true(x, h, Equal.sym(Bool, True{}, Nat.is_eq(x, h), es))
          Equal.trans(Nat,
            TB.count(y, t),
            Nat.sub(Nat.add(FU.FU.b2n(Nat.is_eq(y, x)), TB.count(y, t)),
                    FU.FU.b2n(Nat.is_eq(y, x))),
            Nat.sub(Nat.add(FU.FU.b2n(Nat.is_eq(y, h)), TB.count(y, t)),
                    FU.FU.b2n(Nat.is_eq(y, x))),
            Equal.sym(Nat,
              Nat.sub(Nat.add(FU.FU.b2n(Nat.is_eq(y, x)), TB.count(y, t)),
                      FU.FU.b2n(Nat.is_eq(y, x))),
              TB.count(y, t),
              TB.nat_sub_b2n_add(Nat.is_eq(y, x), TB.count(y, t))),
            Equal.cong(Nat, Nat,
              z => Nat.sub(Nat.add(FU.FU.b2n(Nat.is_eq(y, z)), TB.count(y, t)),
                           FU.FU.b2n(Nat.is_eq(y, x))),
              x, h, exh))
        case False{}:
          +hxh : {Nat.is_eq(x, h) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_eq(x, h), es)
          TB.count_cp_false(x, y, h, TB.count(y, t),
            TB.count(y, Feedback.consume_pool(x, t, Feedback.next_letter_same(x, t))),
            Nat.is_eq(y, x), hxh, {==},
            TB.count_consume_pool(x, y, t, Feedback.next_letter_same(x, t), {==}))

def TB.step_pool(+g: Nat, +s: Nat, +pool: +List<Nat>) -> +List<Nat>:
  Feedback.Bool.case(+List<Nat>, Nat.is_eq(g, s),
    pool, Feedback.consume_pool(g, pool, Feedback.next_letter_same(g, pool)))

def TB.step_pool_count_case(+y: Nat, +g: Nat, +s: Nat, +pool: +List<Nat>, eq: Bool,
    +heq: {eq == Nat.is_eq(g, s) : Bool}) ->
  {TB.count(y, Feedback.Bool.case(+List<Nat>, eq, pool,
       Feedback.consume_pool(g, pool, Feedback.next_letter_same(g, pool))))
   == Nat.sub(TB.count(y, pool),
              FU.FU.b2n(Bool.and(Bool.not(eq), Nat.is_eq(g, y)))) : Nat}:
  match eq:
    case True{}:
      Equal.sym(Nat, Nat.sub(TB.count(y, pool), 0n), TB.count(y, pool),
        FT.FT.nat_sub_zero(TB.count(y, pool)))
    case False{}:
      Equal.trans(Nat,
        TB.count(y, Feedback.consume_pool(g, pool, Feedback.next_letter_same(g, pool))),
        Nat.sub(TB.count(y, pool), FU.FU.b2n(Nat.is_eq(y, g))),
        Nat.sub(TB.count(y, pool), FU.FU.b2n(Nat.is_eq(g, y))),
        TB.count_consume_pool(g, y, pool, Feedback.next_letter_same(g, pool), {==}),
        Equal.cong(Bool, Nat, b => Nat.sub(TB.count(y, pool), FU.FU.b2n(b)),
          Nat.is_eq(y, g), Nat.is_eq(g, y), TB.nat_eq_sym(y, g)))

def TB.step_pool_count(+y: Nat, +g: Nat, +s: Nat, +pool: +List<Nat>) ->
  {TB.count(y, TB.step_pool(g, s, pool))
   == Nat.sub(TB.count(y, pool),
              FU.FU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, y)))) : Nat}:
  TB.step_pool_count_case(y, g, s, pool, Nat.is_eq(g, s), {==})

# ---------------------------------------------------------------------------
# Section 3: Small U32 arithmetic bridge for `resp`
# ---------------------------------------------------------------------------

def TB.eq01_nat(+u: U32, +v: U32) ->
  {A.eq01(u, v) == FA.FA.b01(Nat.is_eq(U32.to_nat(u), U32.to_nat(v))) : U32}:
  Equal.trans(U32,
    A.eq01(u, v),
    FA.FA.b01(U32.is_eq(u, v)),
    FA.FA.b01(Nat.is_eq(U32.to_nat(u), U32.to_nat(v))),
    FA.FA.eq01_eq(u, v),
    Equal.cong(Bool, U32, b => FA.FA.b01(b),
      U32.is_eq(u, v), Nat.is_eq(U32.to_nat(u), U32.to_nat(v)),
      FU.FU.u32_is_eq_nat(u, v)))

def TB.b01_from_nat(b: Bool) ->
  {FA.FA.b01(b) == U32.from_nat(FU.FU.b2n(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def TB.sub1_b01(b: Bool) ->
  {U32.sub(1, FA.FA.b01(b)) == FA.FA.b01(Bool.not(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def TB.mul_b01(a: Bool, b: Bool) ->
  {U32.mul(FA.FA.b01(a), FA.FA.b01(b)) == FA.FA.b01(Bool.and(a, b)) : U32}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def TB.bool_and_true_r(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  Arr.Arr.bool_and_true_r(b)

def TB.u32_add_zero_l(+u: U32) -> {U32.add(0, u) == u : U32}:
  match u:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.adc(32n, Word.zero(32n), w, False{}, False{}), w,
        FA.FA.add_zero_l(32n, w))

def TB.u32_add_inc_l(+a: U32, +b: U32) ->
  {U32.add(U32.inc(a), b) == U32.inc(U32.add(a, b)) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.adc(32n, Word.inc(32n, wa), wb, False{}, False{}),
        Word.inc(32n, Word.adc(32n, wa, wb, False{}, False{})),
        Equal.trans(Word(32n),
          Word.adc(32n, Word.inc(32n, wa), wb, False{}, False{}),
          Word.adc(32n, wa, wb, False{}, True{}),
          Word.inc(32n, Word.adc(32n, wa, wb, False{}, False{})),
          FT.FT.word_adc_inc_l(32n, wa, wb),
          FT.FT.word_adc_carry_eq_inc(32n, wa, wb)))

def TB.u32_add_from_nat(+x: Nat, +y: Nat) ->
  {U32.add(U32.from_nat(x), U32.from_nat(y))
   == U32.from_nat(Nat.add(x, y)) : U32}:
  match x:
    case 0n:
      TB.u32_add_zero_l(U32.from_nat(y))
    case 1n+xp:
      Equal.trans(U32,
        U32.add(U32.inc(U32.from_nat(xp)), U32.from_nat(y)),
        U32.inc(U32.add(U32.from_nat(xp), U32.from_nat(y))),
        U32.inc(U32.from_nat(Nat.add(xp, y))),
        TB.u32_add_inc_l(U32.from_nat(xp), U32.from_nat(y)),
        Equal.cong(U32, U32, u => U32.inc(u),
          U32.add(U32.from_nat(xp), U32.from_nat(y)),
          U32.from_nat(Nat.add(xp, y)),
          TB.u32_add_from_nat(xp, y)))

def TB.u32_add_sub_cancel(+a: U32, +b: U32) ->
  {U32.sub(U32.add(a, b), a) == b : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      +e1 : {Word.add(32n, wa, Word.sub(32n, Word.add(32n, wa, wb), wa))
             == Word.add(32n, wa, wb) : Word(32n)} =
        FA.FA.add_sub(32n, Word.add(32n, wa, wb), wa, True{})
      +e2 : {Word.add(32n, Word.sub(32n, Word.add(32n, wa, wb), wa), wa)
             == Word.add(32n, wb, wa) : Word(32n)} =
        Equal.trans(Word(32n),
          Word.add(32n, Word.sub(32n, Word.add(32n, wa, wb), wa), wa),
          Word.add(32n, wa, Word.sub(32n, Word.add(32n, wa, wb), wa)),
          Word.add(32n, wb, wa),
          Word.add_comm(32n, Word.sub(32n, Word.add(32n, wa, wb), wa), wa),
          Equal.trans(Word(32n),
            Word.add(32n, wa, Word.sub(32n, Word.add(32n, wa, wb), wa)),
            Word.add(32n, wa, wb),
            Word.add(32n, wb, wa),
            e1, Word.add_comm(32n, wa, wb)))
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.sub(32n, Word.add(32n, wa, wb), wa), wb,
        Arr.Arr.word_adc_inj_l(32n,
          Word.sub(32n, Word.add(32n, wa, wb), wa), wb, wa, False{}, False{}, e2))

def TB.u32_sub_from_nat_add(+a: Nat, +k: Nat) ->
  {U32.sub(U32.from_nat(Nat.add(a, k)), U32.from_nat(a))
   == U32.from_nat(k) : U32}:
  Equal.trans(U32,
    U32.sub(U32.from_nat(Nat.add(a, k)), U32.from_nat(a)),
    U32.sub(U32.add(U32.from_nat(a), U32.from_nat(k)), U32.from_nat(a)),
    U32.from_nat(k),
    Equal.cong(U32, U32, u => U32.sub(u, U32.from_nat(a)),
      U32.from_nat(Nat.add(a, k)), U32.add(U32.from_nat(a), U32.from_nat(k)),
      Equal.sym(U32, U32.add(U32.from_nat(a), U32.from_nat(k)),
        U32.from_nat(Nat.add(a, k)), TB.u32_add_from_nat(a, k))),
    TB.u32_add_sub_cancel(U32.from_nat(a), U32.from_nat(k)))

def TB.bit_false_all0(+j: Nat, +m: Nat, +w: Word(m),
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
              TB.bit_false_all0(jp, mp, t,
                Logic.Proof.and_true_r(Bool.not(b),
                  Arr.Arr.word_zero_from(0n, mp, t), hz),
                hj)

def TB.bit_false_zero(+k: Nat, +j: Nat, +m: Nat, +w: Word(m),
    +hz: {Arr.Arr.word_zero_from(k, m, w) == True{} : Bool},
    +hle: {Nat.is_le(k, j) == True{} : Bool},
    +hj: {Nat.is_lt(j, m) == True{} : Bool}) ->
  {Arr.Arr.word_bit(j, m, w) == False{} : Bool}:
  match k:
    case 0n:
      TB.bit_false_all0(j, m, w, hz, hj)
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
                  TB.bit_false_zero(kp, jp, mp, t, hz, hle, hj)

def TB.u32_lt_2p31_of_zf4(+u: U32,
    +hz: {Arr.Arr.u32_zero_from(4n, u) == True{} : Bool}) ->
  {U32.is_lt(u, 2147483648) == True{} : Bool}:
  match u:
    case U32{+w}:
      Equal.trans(Bool,
        Cmp.is_lt(Word.cmp(32n, w, Arr.Arr.pow2_word(31n, 32n))),
        Bool.not(Arr.Arr.word_bit(31n, 32n, w)),
        True{},
        Arr.Arr.word_cmp_pow2_bit(31n, 32n, w, FA.FA.zero_from_full(32n, w), {==}),
        Equal.cong(Bool, Bool, x => Bool.not(x),
          Arr.Arr.word_bit(31n, 32n, w), False{},
          TB.bit_false_zero(4n, 31n, 32n, w, hz, {==}, {==})))

def TB.gt01_from_nat(+a: Nat, +b: Nat,
    +ha: {Nat.is_lt(a, 16n) == True{} : Bool},
    +hb: {Nat.is_lt(b, 16n) == True{} : Bool}) ->
  {T.gt01(U32.from_nat(a), U32.from_nat(b))
   == FA.FA.b01(Nat.is_lt(b, a)) : U32}:
  +ha31 : {U32.is_lt(U32.from_nat(a), 2147483648) == True{} : Bool} =
    TB.u32_lt_2p31_of_zf4(U32.from_nat(a),
      FT.FT.u32_zero_from_from_nat(4n, a, {==}, ha))
  +hb31 : {U32.is_lt(U32.from_nat(b), 2147483648) == True{} : Bool} =
    TB.u32_lt_2p31_of_zf4(U32.from_nat(b),
      FT.FT.u32_zero_from_from_nat(4n, b, {==}, hb))
  +ea : {U32.to_nat(U32.from_nat(a)) == a : Nat} =
    FT.FT.u32_to_nat_from_nat(4n, a, {==}, ha)
  +eb : {U32.to_nat(U32.from_nat(b)) == b : Nat} =
    FT.FT.u32_to_nat_from_nat(4n, b, {==}, hb)
  +ecmp : {U32.is_lt(U32.from_nat(b), U32.from_nat(a))
           == Nat.is_lt(b, a) : Bool} =
    Equal.trans(Bool,
      U32.is_lt(U32.from_nat(b), U32.from_nat(a)),
      Nat.is_lt(U32.to_nat(U32.from_nat(b)), U32.to_nat(U32.from_nat(a))),
      Nat.is_lt(b, a),
      FU.FU.u32_is_lt_nat(U32.from_nat(b), U32.from_nat(a)),
      Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(U32.from_nat(b)), U32.to_nat(U32.from_nat(a))),
        Nat.is_lt(b, U32.to_nat(U32.from_nat(a))),
        Nat.is_lt(b, a),
        Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(U32.from_nat(a))),
          U32.to_nat(U32.from_nat(b)), b, eb),
        Equal.cong(Nat, Bool, x => Nat.is_lt(b, x),
          U32.to_nat(U32.from_nat(a)), a, ea)))
  Equal.trans(U32,
    A.lt01(U32.from_nat(b), U32.from_nat(a)),
    FA.FA.b01(U32.is_lt(U32.from_nat(b), U32.from_nat(a))),
    FA.FA.b01(Nat.is_lt(b, a)),
    FA.FA.lt01_eq(U32.from_nat(b), U32.from_nat(a), hb31, ha31),
    Equal.cong(Bool, U32, c => FA.FA.b01(c),
      U32.is_lt(U32.from_nat(b), U32.from_nat(a)), Nat.is_lt(b, a), ecmp))

# Base-3 encoding used by `src/fast/tab.bend`: Gray=0, Green=1, Yellow=2,
# position 0 least significant (all green = 121).
def TB.col_b3(c: Feedback.Color) -> U32:
  match c:
    case Feedback.Gray{}:
      0
    case Feedback.Green{}:
      1
    case Feedback.Yellow{}:
      2

def TB.encode_b3(+c0: Feedback.Color, +c1: Feedback.Color, +c2: Feedback.Color,
    +c3: Feedback.Color, +c4: Feedback.Color) -> U32:
  +d0 = TB.col_b3(c0)
  +d1 = TB.col_b3(c1)
  +d2 = TB.col_b3(c2)
  +d3 = TB.col_b3(c3)
  +d4 = TB.col_b3(c4)
  U32.add(U32.add(d0, U32.mul(3, d1)),
          U32.add(U32.mul(9, d2), U32.add(U32.mul(27, d3), U32.mul(81, d4))))

def TB.encode_b3_list(+fb: +List<Feedback.Color>) -> U32:
  match fb:
    case Con{c0, Con{c1, Con{c2, Con{c3, Con{c4, Nil{}}}}}}:
      TB.encode_b3(c0, c1, c2, c3, c4)
    case _:
      0

def TB.digit_eq_col(e: Bool, y: Bool) ->
  {U32.add(FA.FA.b01(e), U32.mul(2, U32.mul(U32.sub(1, FA.FA.b01(e)), FA.FA.b01(y))))
   == TB.col_b3(Feedback.Bool.case(Feedback.Color, e, Feedback.Green{},
                  Feedback.Bool.case(Feedback.Color, y, Feedback.Yellow{}, Feedback.Gray{})))
   : U32}:
  match e y:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def TB.add_swap(+x: Nat, +y: Nat, +z: Nat) ->
  {Nat.add(x, Nat.add(y, z)) == Nat.add(y, Nat.add(x, z)) : Nat}:
  Equal.trans(Nat,
    Nat.add(x, Nat.add(y, z)),
    Nat.add(Nat.add(x, y), z),
    Nat.add(y, Nat.add(x, z)),
    Equal.sym(Nat, Nat.add(Nat.add(x, y), z), Nat.add(x, Nat.add(y, z)),
      NatProof.NatPrf.add_assoc(x, y, z)),
    Equal.trans(Nat,
      Nat.add(Nat.add(x, y), z),
      Nat.add(Nat.add(y, x), z),
      Nat.add(y, Nat.add(x, z)),
      Equal.cong(Nat, Nat, w => Nat.add(w, z),
        Nat.add(x, y), Nat.add(y, x), NatProof.NatPrf.add_comm(x, y)),
      NatProof.NatPrf.add_assoc(y, x, z)))

def TB.sum5(+a0: Nat, +a1: Nat, +a2: Nat, +a3: Nat, +a4: Nat) -> Nat:
  Nat.add(a0, Nat.add(a1, Nat.add(a2, Nat.add(a3, a4))))

def TB.sum5_zero(+a0: Nat, +a1: Nat, +a2: Nat, +a3: Nat, +a4: Nat) ->
  {Nat.add(a0, Nat.add(a1, Nat.add(a2, Nat.add(a3, Nat.add(a4, 0n)))))
   == TB.sum5(a0, a1, a2, a3, a4) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.add(a0, Nat.add(a1, Nat.add(a2, Nat.add(a3, z)))),
    Nat.add(a4, 0n), a4, NatProof.NatPrf.add_zero(a4))

def TB.sum5_p1(+a0: Nat, +a1: Nat, +a2: Nat, +a3: Nat, +a4: Nat) ->
  {TB.sum5(a1, a0, a2, a3, a4) == TB.sum5(a0, a1, a2, a3, a4) : Nat}:
  TB.add_swap(a1, a0, Nat.add(a2, Nat.add(a3, a4)))

def TB.sum5_p2(+a0: Nat, +a1: Nat, +a2: Nat, +a3: Nat, +a4: Nat) ->
  {TB.sum5(a2, a0, a1, a3, a4) == TB.sum5(a0, a1, a2, a3, a4) : Nat}:
  Equal.trans(Nat,
    Nat.add(a2, Nat.add(a0, Nat.add(a1, Nat.add(a3, a4)))),
    Nat.add(a0, Nat.add(a2, Nat.add(a1, Nat.add(a3, a4)))),
    Nat.add(a0, Nat.add(a1, Nat.add(a2, Nat.add(a3, a4)))),
    TB.add_swap(a2, a0, Nat.add(a1, Nat.add(a3, a4))),
    Equal.cong(Nat, Nat, z => Nat.add(a0, z),
      Nat.add(a2, Nat.add(a1, Nat.add(a3, a4))),
      Nat.add(a1, Nat.add(a2, Nat.add(a3, a4))),
      TB.add_swap(a2, a1, Nat.add(a3, a4))))

def TB.sum5_p3(+a0: Nat, +a1: Nat, +a2: Nat, +a3: Nat, +a4: Nat) ->
  {TB.sum5(a3, a0, a1, a2, a4) == TB.sum5(a0, a1, a2, a3, a4) : Nat}:
  Equal.trans(Nat,
    Nat.add(a3, Nat.add(a0, Nat.add(a1, Nat.add(a2, a4)))),
    Nat.add(a0, Nat.add(a3, Nat.add(a1, Nat.add(a2, a4)))),
    Nat.add(a0, Nat.add(a1, Nat.add(a2, Nat.add(a3, a4)))),
    TB.add_swap(a3, a0, Nat.add(a1, Nat.add(a2, a4))),
    Equal.cong(Nat, Nat, z => Nat.add(a0, z),
      Nat.add(a3, Nat.add(a1, Nat.add(a2, a4))),
      Nat.add(a1, Nat.add(a2, Nat.add(a3, a4))),
      Equal.trans(Nat,
        Nat.add(a3, Nat.add(a1, Nat.add(a2, a4))),
        Nat.add(a1, Nat.add(a3, Nat.add(a2, a4))),
        Nat.add(a1, Nat.add(a2, Nat.add(a3, a4))),
        TB.add_swap(a3, a1, Nat.add(a2, a4)),
        Equal.cong(Nat, Nat, w => Nat.add(a1, w),
          Nat.add(a3, Nat.add(a2, a4)), Nat.add(a2, Nat.add(a3, a4)),
          TB.add_swap(a3, a2, a4)))))

def TB.sum5_p4(+a0: Nat, +a1: Nat, +a2: Nat, +a3: Nat, +a4: Nat) ->
  {TB.sum5(a4, a0, a1, a2, a3) == TB.sum5(a0, a1, a2, a3, a4) : Nat}:
  Equal.trans(Nat,
    Nat.add(a4, Nat.add(a0, Nat.add(a1, Nat.add(a2, a3)))),
    Nat.add(a0, Nat.add(a4, Nat.add(a1, Nat.add(a2, a3)))),
    Nat.add(a0, Nat.add(a1, Nat.add(a2, Nat.add(a3, a4)))),
    TB.add_swap(a4, a0, Nat.add(a1, Nat.add(a2, a3))),
    Equal.cong(Nat, Nat, z => Nat.add(a0, z),
      Nat.add(a4, Nat.add(a1, Nat.add(a2, a3))),
      Nat.add(a1, Nat.add(a2, Nat.add(a3, a4))),
      Equal.trans(Nat,
        Nat.add(a4, Nat.add(a1, Nat.add(a2, a3))),
        Nat.add(a1, Nat.add(a4, Nat.add(a2, a3))),
        Nat.add(a1, Nat.add(a2, Nat.add(a3, a4))),
        TB.add_swap(a4, a1, Nat.add(a2, a3)),
        Equal.cong(Nat, Nat, w => Nat.add(a1, w),
          Nat.add(a4, Nat.add(a2, a3)), Nat.add(a2, Nat.add(a3, a4)),
          Equal.trans(Nat,
            Nat.add(a4, Nat.add(a2, a3)),
            Nat.add(a2, Nat.add(a4, a3)),
            Nat.add(a2, Nat.add(a3, a4)),
            TB.add_swap(a4, a2, a3),
            Equal.cong(Nat, Nat, v => Nat.add(a2, v),
              Nat.add(a4, a3), Nat.add(a3, a4), NatProof.NatPrf.add_comm(a4, a3)))))))

def TB.b2n_le1(b: Bool) -> {Nat.is_le(FU.FU.b2n(b), 1n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def TB.sum5_b2n_le5(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool) ->
  {Nat.is_le(TB.sum5(FU.FU.b2n(b0), FU.FU.b2n(b1), FU.FU.b2n(b2),
                     FU.FU.b2n(b3), FU.FU.b2n(b4)), 5n) == True{} : Bool}:
  +h34 = FT.FT.nat_add_le_add(FU.FU.b2n(b3), 1n, FU.FU.b2n(b4), 1n,
           TB.b2n_le1(b3), TB.b2n_le1(b4))
  +h234 = FT.FT.nat_add_le_add(FU.FU.b2n(b2), 1n,
            Nat.add(FU.FU.b2n(b3), FU.FU.b2n(b4)), 2n,
            TB.b2n_le1(b2), h34)
  +h1234 = FT.FT.nat_add_le_add(FU.FU.b2n(b1), 1n,
             Nat.add(FU.FU.b2n(b2), Nat.add(FU.FU.b2n(b3), FU.FU.b2n(b4))), 3n,
             TB.b2n_le1(b1), h234)
  FT.FT.nat_add_le_add(FU.FU.b2n(b0), 1n,
    Nat.add(FU.FU.b2n(b1), Nat.add(FU.FU.b2n(b2), Nat.add(FU.FU.b2n(b3), FU.FU.b2n(b4)))),
    4n, TB.b2n_le1(b0), h1234)

def TB.u32_sum5_b01(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool) ->
  {U32.add(FA.FA.b01(b0),
     U32.add(FA.FA.b01(b1),
       U32.add(FA.FA.b01(b2),
         U32.add(FA.FA.b01(b3), FA.FA.b01(b4)))))
   == U32.from_nat(TB.sum5(FU.FU.b2n(b0), FU.FU.b2n(b1), FU.FU.b2n(b2),
                           FU.FU.b2n(b3), FU.FU.b2n(b4))) : U32}:
  +n0 = FU.FU.b2n(b0)
  +n1 = FU.FU.b2n(b1)
  +n2 = FU.FU.b2n(b2)
  +n3 = FU.FU.b2n(b3)
  +n4 = FU.FU.b2n(b4)
  +e34 : {U32.add(FA.FA.b01(b3), FA.FA.b01(b4)) == U32.from_nat(Nat.add(n3, n4)) : U32} =
    Equal.trans(U32,
      U32.add(FA.FA.b01(b3), FA.FA.b01(b4)),
      U32.add(U32.from_nat(n3), U32.from_nat(n4)),
      U32.from_nat(Nat.add(n3, n4)),
      Equal.trans(U32,
        U32.add(FA.FA.b01(b3), FA.FA.b01(b4)),
        U32.add(U32.from_nat(n3), FA.FA.b01(b4)),
        U32.add(U32.from_nat(n3), U32.from_nat(n4)),
        Equal.cong(U32, U32, x => U32.add(x, FA.FA.b01(b4)),
          FA.FA.b01(b3), U32.from_nat(n3), TB.b01_from_nat(b3)),
        Equal.cong(U32, U32, x => U32.add(U32.from_nat(n3), x),
          FA.FA.b01(b4), U32.from_nat(n4), TB.b01_from_nat(b4))),
      TB.u32_add_from_nat(n3, n4))
  +e234 : {U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4)))
           == U32.from_nat(Nat.add(n2, Nat.add(n3, n4))) : U32} =
    Equal.trans(U32,
      U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4))),
      U32.add(U32.from_nat(n2), U32.from_nat(Nat.add(n3, n4))),
      U32.from_nat(Nat.add(n2, Nat.add(n3, n4))),
      Equal.trans(U32,
        U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4))),
        U32.add(U32.from_nat(n2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4))),
        U32.add(U32.from_nat(n2), U32.from_nat(Nat.add(n3, n4))),
        Equal.cong(U32, U32, x => U32.add(x, U32.add(FA.FA.b01(b3), FA.FA.b01(b4))),
          FA.FA.b01(b2), U32.from_nat(n2), TB.b01_from_nat(b2)),
        Equal.cong(U32, U32, x => U32.add(U32.from_nat(n2), x),
          U32.add(FA.FA.b01(b3), FA.FA.b01(b4)), U32.from_nat(Nat.add(n3, n4)), e34)),
      TB.u32_add_from_nat(n2, Nat.add(n3, n4)))
  +e1234 : {U32.add(FA.FA.b01(b1),
              U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4))))
            == U32.from_nat(Nat.add(n1, Nat.add(n2, Nat.add(n3, n4)))) : U32} =
    Equal.trans(U32,
      U32.add(FA.FA.b01(b1), U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4)))),
      U32.add(U32.from_nat(n1), U32.from_nat(Nat.add(n2, Nat.add(n3, n4)))),
      U32.from_nat(Nat.add(n1, Nat.add(n2, Nat.add(n3, n4)))),
      Equal.trans(U32,
        U32.add(FA.FA.b01(b1), U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4)))),
        U32.add(U32.from_nat(n1), U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4)))),
        U32.add(U32.from_nat(n1), U32.from_nat(Nat.add(n2, Nat.add(n3, n4)))),
        Equal.cong(U32, U32,
          x => U32.add(x, U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4)))),
          FA.FA.b01(b1), U32.from_nat(n1), TB.b01_from_nat(b1)),
        Equal.cong(U32, U32, x => U32.add(U32.from_nat(n1), x),
          U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4))),
          U32.from_nat(Nat.add(n2, Nat.add(n3, n4))), e234)),
      TB.u32_add_from_nat(n1, Nat.add(n2, Nat.add(n3, n4))))
  Equal.trans(U32,
    U32.add(FA.FA.b01(b0),
      U32.add(FA.FA.b01(b1), U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4))))),
    U32.add(U32.from_nat(n0), U32.from_nat(Nat.add(n1, Nat.add(n2, Nat.add(n3, n4))))),
    U32.from_nat(TB.sum5(n0, n1, n2, n3, n4)),
    Equal.trans(U32,
      U32.add(FA.FA.b01(b0),
        U32.add(FA.FA.b01(b1), U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4))))),
      U32.add(U32.from_nat(n0),
        U32.add(FA.FA.b01(b1), U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4))))),
      U32.add(U32.from_nat(n0), U32.from_nat(Nat.add(n1, Nat.add(n2, Nat.add(n3, n4))))),
      Equal.cong(U32, U32,
        x => U32.add(x, U32.add(FA.FA.b01(b1), U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4))))),
        FA.FA.b01(b0), U32.from_nat(n0), TB.b01_from_nat(b0)),
      Equal.cong(U32, U32, x => U32.add(U32.from_nat(n0), x),
        U32.add(FA.FA.b01(b1), U32.add(FA.FA.b01(b2), U32.add(FA.FA.b01(b3), FA.FA.b01(b4)))),
        U32.from_nat(Nat.add(n1, Nat.add(n2, Nat.add(n3, n4)))), e1234)),
    TB.u32_add_from_nat(n0, Nat.add(n1, Nat.add(n2, Nat.add(n3, n4)))))

# ---------------------------------------------------------------------------
# Section 4: Per-position digit lemmas for `resp`
# ---------------------------------------------------------------------------

def TB.col_at(+g: Nat, +s: Nat, +pool: +List<Nat>) -> Feedback.Color:
  Feedback.Bool.case(Feedback.Color, Nat.is_eq(g, s),
    Feedback.Green{},
    Feedback.consume_color(g, pool, Feedback.next_letter_same(g, pool)))

def TB.fb_go_step_case(+g: Nat, +gt: +List<Nat>, +s: Nat, +st: +List<Nat>,
    +pool: +List<Nat>, eq: Bool, +heq: {eq == Nat.is_eq(g, s) : Bool}) ->
  {Feedback.feedback.go(g <> gt, s <> st, pool, eq)
   == Feedback.Bool.case(Feedback.Color, eq, Feedback.Green{},
        Feedback.consume_color(g, pool, Feedback.next_letter_same(g, pool)))
      <> Feedback.feedback.go(gt, st,
           Feedback.Bool.case(+List<Nat>, eq, pool,
             Feedback.consume_pool(g, pool, Feedback.next_letter_same(g, pool))),
           Feedback.next_same(gt, st)) : +List<Feedback.Color>}:
  match eq:
    case True{}:
      {==}
    case False{}:
      {==}

def TB.fb_go_step(+g: Nat, +gt: +List<Nat>, +s: Nat, +st: +List<Nat>,
    +pool: +List<Nat>) ->
  {Feedback.feedback.go(g <> gt, s <> st, pool, Nat.is_eq(g, s))
   == TB.col_at(g, s, pool)
      <> Feedback.feedback.go(gt, st, TB.step_pool(g, s, pool),
           Feedback.next_same(gt, st)) : +List<Feedback.Color>}:
  TB.fb_go_step_case(g, gt, s, st, pool, Nat.is_eq(g, s), {==})

def TB.feedback_5(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +s0: Nat, +s1: Nat, +s2: Nat, +s3: Nat, +s4: Nat) ->
  {Feedback.feedback(
     g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
     s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{})))))
   == TB.col_at(g0, s0,
        Feedback.non_green(g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                           s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))))
      <> (TB.col_at(g1, s1,
            TB.step_pool(g0, s0,
              Feedback.non_green(g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                                 s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{})))))))
      <> (TB.col_at(g2, s2,
            TB.step_pool(g1, s1,
              TB.step_pool(g0, s0,
                Feedback.non_green(g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                                   s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))))))
      <> (TB.col_at(g3, s3,
            TB.step_pool(g2, s2,
              TB.step_pool(g1, s1,
                TB.step_pool(g0, s0,
                  Feedback.non_green(g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                                     s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{})))))))))
      <> (TB.col_at(g4, s4,
            TB.step_pool(g3, s3,
              TB.step_pool(g2, s2,
                TB.step_pool(g1, s1,
                  TB.step_pool(g0, s0,
                    Feedback.non_green(g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                                       s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))))))))
      <> Nil{})))) : +List<Feedback.Color>}:
  +gw : +List<Nat> = g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{}))))
  +sw : +List<Nat> = s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))
  +p0 : +List<Nat> = Feedback.non_green(gw, sw)
  +p1 : +List<Nat> = TB.step_pool(g0, s0, p0)
  +p2 : +List<Nat> = TB.step_pool(g1, s1, p1)
  +p3 : +List<Nat> = TB.step_pool(g2, s2, p2)
  +p4 : +List<Nat> = TB.step_pool(g3, s3, p3)
  +c0 = TB.col_at(g0, s0, p0)
  +c1 = TB.col_at(g1, s1, p1)
  +c2 = TB.col_at(g2, s2, p2)
  +c3 = TB.col_at(g3, s3, p3)
  +c4 = TB.col_at(g4, s4, p4)
  +e4 : {Feedback.feedback.go(g4 <> Nil{}, s4 <> Nil{}, p4, Nat.is_eq(g4, s4))
         == c4 <> Nil{} : +List<Feedback.Color>} =
    TB.fb_go_step(g4, Nil{}, s4, Nil{}, p4)
  +e3 : {Feedback.feedback.go(g3 <> (g4 <> Nil{}), s3 <> (s4 <> Nil{}), p3, Nat.is_eq(g3, s3))
         == c3 <> (c4 <> Nil{}) : +List<Feedback.Color>} =
    Equal.trans(+List<Feedback.Color>,
      Feedback.feedback.go(g3 <> (g4 <> Nil{}), s3 <> (s4 <> Nil{}), p3, Nat.is_eq(g3, s3)),
      c3 <> Feedback.feedback.go(g4 <> Nil{}, s4 <> Nil{}, p4, Nat.is_eq(g4, s4)),
      c3 <> (c4 <> Nil{}),
      TB.fb_go_step(g3, g4 <> Nil{}, s3, s4 <> Nil{}, p3),
      Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>, t => c3 <> t,
        Feedback.feedback.go(g4 <> Nil{}, s4 <> Nil{}, p4, Nat.is_eq(g4, s4)),
        c4 <> Nil{}, e4))
  +e2 : {Feedback.feedback.go(g2 <> (g3 <> (g4 <> Nil{})), s2 <> (s3 <> (s4 <> Nil{})), p2, Nat.is_eq(g2, s2))
         == c2 <> (c3 <> (c4 <> Nil{})) : +List<Feedback.Color>} =
    Equal.trans(+List<Feedback.Color>,
      Feedback.feedback.go(g2 <> (g3 <> (g4 <> Nil{})), s2 <> (s3 <> (s4 <> Nil{})), p2, Nat.is_eq(g2, s2)),
      c2 <> Feedback.feedback.go(g3 <> (g4 <> Nil{}), s3 <> (s4 <> Nil{}), p3, Nat.is_eq(g3, s3)),
      c2 <> (c3 <> (c4 <> Nil{})),
      TB.fb_go_step(g2, g3 <> (g4 <> Nil{}), s2, s3 <> (s4 <> Nil{}), p2),
      Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>, t => c2 <> t,
        Feedback.feedback.go(g3 <> (g4 <> Nil{}), s3 <> (s4 <> Nil{}), p3, Nat.is_eq(g3, s3)),
        c3 <> (c4 <> Nil{}), e3))
  +e1 : {Feedback.feedback.go(g1 <> (g2 <> (g3 <> (g4 <> Nil{}))), s1 <> (s2 <> (s3 <> (s4 <> Nil{}))), p1, Nat.is_eq(g1, s1))
         == c1 <> (c2 <> (c3 <> (c4 <> Nil{}))) : +List<Feedback.Color>} =
    Equal.trans(+List<Feedback.Color>,
      Feedback.feedback.go(g1 <> (g2 <> (g3 <> (g4 <> Nil{}))), s1 <> (s2 <> (s3 <> (s4 <> Nil{}))), p1, Nat.is_eq(g1, s1)),
      c1 <> Feedback.feedback.go(g2 <> (g3 <> (g4 <> Nil{})), s2 <> (s3 <> (s4 <> Nil{})), p2, Nat.is_eq(g2, s2)),
      c1 <> (c2 <> (c3 <> (c4 <> Nil{}))),
      TB.fb_go_step(g1, g2 <> (g3 <> (g4 <> Nil{})), s1, s2 <> (s3 <> (s4 <> Nil{})), p1),
      Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>, t => c1 <> t,
        Feedback.feedback.go(g2 <> (g3 <> (g4 <> Nil{})), s2 <> (s3 <> (s4 <> Nil{})), p2, Nat.is_eq(g2, s2)),
        c2 <> (c3 <> (c4 <> Nil{})), e2))
  Equal.trans(+List<Feedback.Color>,
    Feedback.feedback(gw, sw),
    c0 <> Feedback.feedback.go(g1 <> (g2 <> (g3 <> (g4 <> Nil{}))), s1 <> (s2 <> (s3 <> (s4 <> Nil{}))), p1, Nat.is_eq(g1, s1)),
    c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))),
    TB.fb_go_step(g0, g1 <> (g2 <> (g3 <> (g4 <> Nil{}))), s0, s1 <> (s2 <> (s3 <> (s4 <> Nil{}))), p0),
    Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>, t => c0 <> t,
      Feedback.feedback.go(g1 <> (g2 <> (g3 <> (g4 <> Nil{}))), s1 <> (s2 <> (s3 <> (s4 <> Nil{}))), p1, Nat.is_eq(g1, s1)),
      c1 <> (c2 <> (c3 <> (c4 <> Nil{}))), e1))

def TB.d_expr(+e: Bool, +c: U32, +gc: U32, +b: U32) -> U32:
  +eb = FA.FA.b01(e)
  +nb = U32.sub(1, eb)
  +y = U32.mul(nb, T.gt01(U32.sub(c, gc), b))
  U32.add(eb, U32.mul(2, y))

def TB.pos_digit_eq(+gi: Nat, +si: Nat, +gw: +List<Nat>, +sw: +List<Nat>,
    +pi: +List<Nat>, +c_u: U32, +gc_u: U32, +b_u: U32, +b_n: Nat,
    +hc: {c_u == U32.from_nat(TB.c_list(gi, gw, sw)) : U32},
    +hgc: {gc_u == U32.from_nat(TB.gc_list(gi, gw, sw)) : U32},
    +hb: {b_u == U32.from_nat(b_n) : U32},
    +hblt: {Nat.is_lt(b_n, 16n) == True{} : Bool},
    +hclt: {Nat.is_lt(TB.c_list(gi, gw, sw), 16n) == True{} : Bool},
    +hpool: {TB.count(gi, pi) == Nat.sub(TB.count(gi, Feedback.non_green(gw, sw)), b_n) : Nat}) ->
  {TB.d_expr(Nat.is_eq(gi, si), c_u, gc_u, b_u)
   == TB.col_b3(TB.col_at(gi, si, pi)) : U32}:
  +p0 : +List<Nat> = Feedback.non_green(gw, sw)
  +cnt0 : Nat = TB.count(gi, p0)
  +gcn : Nat = TB.gc_list(gi, gw, sw)
  +cn : Nat = TB.c_list(gi, gw, sw)
  +eadd : {Nat.add(gcn, cnt0) == cn : Nat} = TB.count_non_green_add(gi, gw, sw)
  +hcnt_le : {Nat.is_le(cnt0, cn) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(cnt0, Nat.add(gcn, cnt0), cn, eadd,
      FT.FT.nat_le_add_r(gcn, cnt0))
  +hcnt_lt : {Nat.is_lt(cnt0, 16n) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(cnt0, cn, 16n, hcnt_le, hclt)
  +esub : {U32.sub(c_u, gc_u) == U32.from_nat(cnt0) : U32} =
    Equal.trans(U32,
      U32.sub(c_u, gc_u),
      U32.sub(U32.from_nat(Nat.add(gcn, cnt0)), U32.from_nat(gcn)),
      U32.from_nat(cnt0),
      Equal.trans(U32,
        U32.sub(c_u, gc_u),
        U32.sub(U32.from_nat(cn), U32.from_nat(gcn)),
        U32.sub(U32.from_nat(Nat.add(gcn, cnt0)), U32.from_nat(gcn)),
        Equal.trans(U32,
          U32.sub(c_u, gc_u),
          U32.sub(U32.from_nat(cn), gc_u),
          U32.sub(U32.from_nat(cn), U32.from_nat(gcn)),
          Equal.cong(U32, U32, x => U32.sub(x, gc_u), c_u, U32.from_nat(cn), hc),
          Equal.cong(U32, U32, x => U32.sub(U32.from_nat(cn), x), gc_u, U32.from_nat(gcn), hgc)),
        Equal.cong(Nat, U32, x => U32.sub(U32.from_nat(x), U32.from_nat(gcn)),
          cn, Nat.add(gcn, cnt0), Equal.sym(Nat, Nat.add(gcn, cnt0), cn, eadd))),
      TB.u32_sub_from_nat_add(gcn, cnt0))
  +egt : {T.gt01(U32.sub(c_u, gc_u), b_u) == FA.FA.b01(Nat.is_lt(0n, TB.count(gi, pi))) : U32} =
    Equal.trans(U32,
      T.gt01(U32.sub(c_u, gc_u), b_u),
      FA.FA.b01(Nat.is_lt(b_n, cnt0)),
      FA.FA.b01(Nat.is_lt(0n, TB.count(gi, pi))),
      Equal.trans(U32,
        T.gt01(U32.sub(c_u, gc_u), b_u),
        T.gt01(U32.from_nat(cnt0), U32.from_nat(b_n)),
        FA.FA.b01(Nat.is_lt(b_n, cnt0)),
        Equal.trans(U32,
          T.gt01(U32.sub(c_u, gc_u), b_u),
          T.gt01(U32.from_nat(cnt0), b_u),
          T.gt01(U32.from_nat(cnt0), U32.from_nat(b_n)),
          Equal.cong(U32, U32, x => T.gt01(x, b_u), U32.sub(c_u, gc_u), U32.from_nat(cnt0), esub),
          Equal.cong(U32, U32, x => T.gt01(U32.from_nat(cnt0), x), b_u, U32.from_nat(b_n), hb)),
        TB.gt01_from_nat(cnt0, b_n, hcnt_lt, hblt)),
      Equal.cong(Bool, U32, z => FA.FA.b01(z),
        Nat.is_lt(b_n, cnt0), Nat.is_lt(0n, TB.count(gi, pi)),
        Equal.trans(Bool,
          Nat.is_lt(b_n, cnt0),
          Nat.is_lt(0n, Nat.sub(cnt0, b_n)),
          Nat.is_lt(0n, TB.count(gi, pi)),
          Equal.sym(Bool, Nat.is_lt(0n, Nat.sub(cnt0, b_n)), Nat.is_lt(b_n, cnt0),
            TB.gt_zero_sub(cnt0, b_n)),
          Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x),
            Nat.sub(cnt0, b_n), TB.count(gi, pi),
            Equal.sym(Nat, TB.count(gi, pi), Nat.sub(cnt0, b_n), hpool)))))
  +ed1 : {TB.d_expr(Nat.is_eq(gi, si), c_u, gc_u, b_u)
          == TB.col_b3(Feedback.Bool.case(Feedback.Color, Nat.is_eq(gi, si), Feedback.Green{},
               Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, TB.count(gi, pi)),
                 Feedback.Yellow{}, Feedback.Gray{}))) : U32} =
    Equal.trans(U32,
      TB.d_expr(Nat.is_eq(gi, si), c_u, gc_u, b_u),
      U32.add(FA.FA.b01(Nat.is_eq(gi, si)),
        U32.mul(2, U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(gi, si))),
                           FA.FA.b01(Nat.is_lt(0n, TB.count(gi, pi)))))),
      TB.col_b3(Feedback.Bool.case(Feedback.Color, Nat.is_eq(gi, si), Feedback.Green{},
        Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, TB.count(gi, pi)),
          Feedback.Yellow{}, Feedback.Gray{}))),
      Equal.cong(U32, U32,
        w => U32.add(FA.FA.b01(Nat.is_eq(gi, si)),
               U32.mul(2, U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(gi, si))), w))),
        T.gt01(U32.sub(c_u, gc_u), b_u), FA.FA.b01(Nat.is_lt(0n, TB.count(gi, pi))), egt),
      TB.digit_eq_col(Nat.is_eq(gi, si), Nat.is_lt(0n, TB.count(gi, pi))))
  Equal.trans(U32,
    TB.d_expr(Nat.is_eq(gi, si), c_u, gc_u, b_u),
    TB.col_b3(Feedback.Bool.case(Feedback.Color, Nat.is_eq(gi, si), Feedback.Green{},
      Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, TB.count(gi, pi)),
        Feedback.Yellow{}, Feedback.Gray{}))),
    TB.col_b3(TB.col_at(gi, si, pi)),
    ed1,
    Equal.cong(Feedback.Color, U32,
      cc => TB.col_b3(Feedback.Bool.case(Feedback.Color, Nat.is_eq(gi, si), Feedback.Green{}, cc)),
      Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, TB.count(gi, pi)),
        Feedback.Yellow{}, Feedback.Gray{}),
      Feedback.consume_color(gi, pi, Feedback.next_letter_same(gi, pi)),
      Equal.sym(Feedback.Color,
        Feedback.consume_color(gi, pi, Feedback.next_letter_same(gi, pi)),
        Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, TB.count(gi, pi)),
          Feedback.Yellow{}, Feedback.Gray{}),
        TB.consume_color_spec(gi, pi, Feedback.next_letter_same(gi, pi), {==}))))

def TB.c_list_lt16(+x: Nat, +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +s0: Nat, +s1: Nat, +s2: Nat, +s3: Nat, +s4: Nat) ->
  {Nat.is_lt(
     TB.c_list(x, g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                  s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))), 16n)
   == True{} : Bool}:
  +e0 = TB.sum5_zero(FU.FU.b2n(Nat.is_eq(s0, x)), FU.FU.b2n(Nat.is_eq(s1, x)),
          FU.FU.b2n(Nat.is_eq(s2, x)), FU.FU.b2n(Nat.is_eq(s3, x)),
          FU.FU.b2n(Nat.is_eq(s4, x)))
  +hle : {Nat.is_le(
            TB.sum5(FU.FU.b2n(Nat.is_eq(s0, x)), FU.FU.b2n(Nat.is_eq(s1, x)),
              FU.FU.b2n(Nat.is_eq(s2, x)), FU.FU.b2n(Nat.is_eq(s3, x)),
              FU.FU.b2n(Nat.is_eq(s4, x))), 5n) == True{} : Bool} =
    TB.sum5_b2n_le5(Nat.is_eq(s0, x), Nat.is_eq(s1, x), Nat.is_eq(s2, x),
      Nat.is_eq(s3, x), Nat.is_eq(s4, x))
  Equal.trans(Bool,
    Nat.is_lt(TB.c_list(x, g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                           s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))), 16n),
    Nat.is_lt(TB.sum5(FU.FU.b2n(Nat.is_eq(s0, x)), FU.FU.b2n(Nat.is_eq(s1, x)),
                FU.FU.b2n(Nat.is_eq(s2, x)), FU.FU.b2n(Nat.is_eq(s3, x)),
                FU.FU.b2n(Nat.is_eq(s4, x))), 16n),
    True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n),
      TB.c_list(x, g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                   s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))),
      TB.sum5(FU.FU.b2n(Nat.is_eq(s0, x)), FU.FU.b2n(Nat.is_eq(s1, x)),
        FU.FU.b2n(Nat.is_eq(s2, x)), FU.FU.b2n(Nat.is_eq(s3, x)),
        FU.FU.b2n(Nat.is_eq(s4, x))), e0),
    NatProof.Nat.is_le_lt_trans(
      TB.sum5(FU.FU.b2n(Nat.is_eq(s0, x)), FU.FU.b2n(Nat.is_eq(s1, x)),
        FU.FU.b2n(Nat.is_eq(s2, x)), FU.FU.b2n(Nat.is_eq(s3, x)),
        FU.FU.b2n(Nat.is_eq(s4, x))), 5n, 16n, hle, {==}))

def TB.gc_self(+e: Bool, +g: Nat) ->
  {FA.FA.b01(e) == FA.FA.b01(Bool.and(e, Nat.is_eq(g, g))) : U32}:
  Equal.cong(Bool, U32, b => FA.FA.b01(b),
    e, Bool.and(e, Nat.is_eq(g, g)),
    Equal.trans(Bool, e, Bool.and(e, True{}), Bool.and(e, Nat.is_eq(g, g)),
      Equal.sym(Bool, Bool.and(e, True{}), e, Arr.Arr.bool_and_true_r(e)),
      Equal.cong(Bool, Bool, b => Bool.and(e, b), True{}, Nat.is_eq(g, g),
        Equal.sym(Bool, Nat.is_eq(g, g), True{}, TB.nat_eq_refl(g)))))

def TB.gc_mul_sym(+e: Bool, +a: Nat, +b: Nat) ->
  {U32.mul(FA.FA.b01(e), FA.FA.b01(Nat.is_eq(a, b)))
   == FA.FA.b01(Bool.and(e, Nat.is_eq(b, a))) : U32}:
  Equal.trans(U32,
    U32.mul(FA.FA.b01(e), FA.FA.b01(Nat.is_eq(a, b))),
    FA.FA.b01(Bool.and(e, Nat.is_eq(a, b))),
    FA.FA.b01(Bool.and(e, Nat.is_eq(b, a))),
    TB.mul_b01(e, Nat.is_eq(a, b)),
    Equal.cong(Bool, U32, c => FA.FA.b01(Bool.and(e, c)),
      Nat.is_eq(a, b), Nat.is_eq(b, a), TB.nat_eq_sym(a, b)))

def TB.u32_add5_cong(+a0: U32, +b0: U32, +a1: U32, +b1: U32, +a2: U32, +b2: U32,
    +a3: U32, +b3: U32, +a4: U32, +b4: U32,
    +e0: {a0 == b0 : U32}, +e1: {a1 == b1 : U32}, +e2: {a2 == b2 : U32},
    +e3: {a3 == b3 : U32}, +e4: {a4 == b4 : U32}) ->
  {U32.add(a0, U32.add(a1, U32.add(a2, U32.add(a3, a4))))
   == U32.add(b0, U32.add(b1, U32.add(b2, U32.add(b3, b4)))) : U32}:
  %Equal.sym(U32, a0, b0, e0) : {U32.add(_, U32.add(a1, U32.add(a2, U32.add(a3, a4)))) == U32.add(b0, U32.add(b1, U32.add(b2, U32.add(b3, b4)))) : U32}
  %Equal.sym(U32, a1, b1, e1) : {U32.add(b0, U32.add(_, U32.add(a2, U32.add(a3, a4)))) == U32.add(b0, U32.add(b1, U32.add(b2, U32.add(b3, b4)))) : U32}
  %Equal.sym(U32, a2, b2, e2) : {U32.add(b0, U32.add(b1, U32.add(_, U32.add(a3, a4)))) == U32.add(b0, U32.add(b1, U32.add(b2, U32.add(b3, b4)))) : U32}
  %Equal.sym(U32, a3, b3, e3) : {U32.add(b0, U32.add(b1, U32.add(b2, U32.add(_, a4)))) == U32.add(b0, U32.add(b1, U32.add(b2, U32.add(b3, b4)))) : U32}
  %Equal.sym(U32, a4, b4, e4) : {U32.add(b0, U32.add(b1, U32.add(b2, U32.add(b3, _)))) == U32.add(b0, U32.add(b1, U32.add(b2, U32.add(b3, b4)))) : U32}
  {==}

# Position 0
def TB.d0_eq(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +s0: Nat, +s1: Nat, +s2: Nat, +s3: Nat, +s4: Nat) ->
  {TB.d_expr(Nat.is_eq(g0, s0),
     U32.add(FA.FA.b01(Nat.is_eq(g0, s0)),
       U32.add(FA.FA.b01(Nat.is_eq(s1, g0)),
         U32.add(FA.FA.b01(Nat.is_eq(s2, g0)),
           U32.add(FA.FA.b01(Nat.is_eq(s3, g0)), FA.FA.b01(Nat.is_eq(s4, g0)))))),
     U32.add(FA.FA.b01(Nat.is_eq(g0, s0)),
       U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Nat.is_eq(g0, g1))),
         U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Nat.is_eq(g0, g2))),
           U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Nat.is_eq(g0, g3))),
                   U32.mul(FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Nat.is_eq(g0, g4))))))),
     0)
   == TB.col_b3(TB.col_at(g0, s0,
        Feedback.non_green(g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                           s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))))) : U32}:
  +gw : +List<Nat> = g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{}))))
  +sw : +List<Nat> = s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))
  +p0 : +List<Nat> = Feedback.non_green(gw, sw)
  +c0 = U32.add(FA.FA.b01(Nat.is_eq(g0, s0)),
          U32.add(FA.FA.b01(Nat.is_eq(s1, g0)),
            U32.add(FA.FA.b01(Nat.is_eq(s2, g0)),
              U32.add(FA.FA.b01(Nat.is_eq(s3, g0)), FA.FA.b01(Nat.is_eq(s4, g0))))))
  +gc0 = U32.add(FA.FA.b01(Nat.is_eq(g0, s0)),
           U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Nat.is_eq(g0, g1))),
             U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Nat.is_eq(g0, g2))),
               U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Nat.is_eq(g0, g3))),
                       U32.mul(FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Nat.is_eq(g0, g4)))))))
  +hc : {c0 == U32.from_nat(TB.c_list(g0, gw, sw)) : U32} =
    Equal.trans(U32, c0,
      U32.from_nat(TB.sum5(FU.FU.b2n(Nat.is_eq(s0, g0)), FU.FU.b2n(Nat.is_eq(s1, g0)),
        FU.FU.b2n(Nat.is_eq(s2, g0)), FU.FU.b2n(Nat.is_eq(s3, g0)), FU.FU.b2n(Nat.is_eq(s4, g0)))),
      U32.from_nat(TB.c_list(g0, gw, sw)),
      Equal.trans(U32, c0,
        U32.add(FA.FA.b01(Nat.is_eq(s0, g0)),
          U32.add(FA.FA.b01(Nat.is_eq(s1, g0)),
            U32.add(FA.FA.b01(Nat.is_eq(s2, g0)),
              U32.add(FA.FA.b01(Nat.is_eq(s3, g0)), FA.FA.b01(Nat.is_eq(s4, g0)))))),
        U32.from_nat(TB.sum5(FU.FU.b2n(Nat.is_eq(s0, g0)), FU.FU.b2n(Nat.is_eq(s1, g0)),
          FU.FU.b2n(Nat.is_eq(s2, g0)), FU.FU.b2n(Nat.is_eq(s3, g0)), FU.FU.b2n(Nat.is_eq(s4, g0)))),
        TB.u32_add5_cong(
          FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Nat.is_eq(s0, g0)),
          FA.FA.b01(Nat.is_eq(s1, g0)), FA.FA.b01(Nat.is_eq(s1, g0)),
          FA.FA.b01(Nat.is_eq(s2, g0)), FA.FA.b01(Nat.is_eq(s2, g0)),
          FA.FA.b01(Nat.is_eq(s3, g0)), FA.FA.b01(Nat.is_eq(s3, g0)),
          FA.FA.b01(Nat.is_eq(s4, g0)), FA.FA.b01(Nat.is_eq(s4, g0)),
          Equal.cong(Bool, U32, b => FA.FA.b01(b), Nat.is_eq(g0, s0), Nat.is_eq(s0, g0), TB.nat_eq_sym(g0, s0)),
          {==}, {==}, {==}, {==}),
        TB.u32_sum5_b01(Nat.is_eq(s0, g0), Nat.is_eq(s1, g0), Nat.is_eq(s2, g0),
          Nat.is_eq(s3, g0), Nat.is_eq(s4, g0))),
      Equal.cong(Nat, U32, z => U32.from_nat(z),
        TB.sum5(FU.FU.b2n(Nat.is_eq(s0, g0)), FU.FU.b2n(Nat.is_eq(s1, g0)),
          FU.FU.b2n(Nat.is_eq(s2, g0)), FU.FU.b2n(Nat.is_eq(s3, g0)), FU.FU.b2n(Nat.is_eq(s4, g0))),
        TB.c_list(g0, gw, sw),
        Equal.sym(Nat, TB.c_list(g0, gw, sw),
          TB.sum5(FU.FU.b2n(Nat.is_eq(s0, g0)), FU.FU.b2n(Nat.is_eq(s1, g0)),
            FU.FU.b2n(Nat.is_eq(s2, g0)), FU.FU.b2n(Nat.is_eq(s3, g0)), FU.FU.b2n(Nat.is_eq(s4, g0))),
          TB.sum5_zero(FU.FU.b2n(Nat.is_eq(s0, g0)), FU.FU.b2n(Nat.is_eq(s1, g0)),
            FU.FU.b2n(Nat.is_eq(s2, g0)), FU.FU.b2n(Nat.is_eq(s3, g0)), FU.FU.b2n(Nat.is_eq(s4, g0))))))
  +hgc : {gc0 == U32.from_nat(TB.gc_list(g0, gw, sw)) : U32} =
    Equal.trans(U32, gc0,
      U32.from_nat(TB.sum5(
        FU.FU.b2n(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g0, g0))),
        FU.FU.b2n(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g0, g1))),
        FU.FU.b2n(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g0, g2))),
        FU.FU.b2n(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g0, g3))),
        FU.FU.b2n(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g0, g4))))),
      U32.from_nat(TB.gc_list(g0, gw, sw)),
      Equal.trans(U32, gc0,
        U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g0, g0))),
          U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g0, g1))),
            U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g0, g2))),
              U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g0, g3))),
                      FA.FA.b01(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g0, g4))))))),
        U32.from_nat(TB.sum5(
          FU.FU.b2n(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g0, g0))),
          FU.FU.b2n(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g0, g1))),
          FU.FU.b2n(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g0, g2))),
          FU.FU.b2n(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g0, g3))),
          FU.FU.b2n(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g0, g4))))),
        TB.u32_add5_cong(
          FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g0, g0))),
          U32.mul(FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Nat.is_eq(g0, g1))), FA.FA.b01(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g0, g1))),
          U32.mul(FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Nat.is_eq(g0, g2))), FA.FA.b01(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g0, g2))),
          U32.mul(FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Nat.is_eq(g0, g3))), FA.FA.b01(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g0, g3))),
          U32.mul(FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Nat.is_eq(g0, g4))), FA.FA.b01(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g0, g4))),
          TB.gc_self(Nat.is_eq(g0, s0), g0),
          TB.mul_b01(Nat.is_eq(g1, s1), Nat.is_eq(g0, g1)),
          TB.mul_b01(Nat.is_eq(g2, s2), Nat.is_eq(g0, g2)),
          TB.mul_b01(Nat.is_eq(g3, s3), Nat.is_eq(g0, g3)),
          TB.mul_b01(Nat.is_eq(g4, s4), Nat.is_eq(g0, g4))),
        TB.u32_sum5_b01(
          Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g0, g0)),
          Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g0, g1)),
          Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g0, g2)),
          Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g0, g3)),
          Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g0, g4)))),
      Equal.cong(Nat, U32, z => U32.from_nat(z),
        TB.sum5(
          FU.FU.b2n(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g0, g0))),
          FU.FU.b2n(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g0, g1))),
          FU.FU.b2n(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g0, g2))),
          FU.FU.b2n(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g0, g3))),
          FU.FU.b2n(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g0, g4)))),
        TB.gc_list(g0, gw, sw),
        Equal.sym(Nat, TB.gc_list(g0, gw, sw),
          TB.sum5(
            FU.FU.b2n(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g0, g0))),
            FU.FU.b2n(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g0, g1))),
            FU.FU.b2n(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g0, g2))),
            FU.FU.b2n(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g0, g3))),
            FU.FU.b2n(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g0, g4)))),
          TB.sum5_zero(
            FU.FU.b2n(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g0, g0))),
            FU.FU.b2n(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g0, g1))),
            FU.FU.b2n(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g0, g2))),
            FU.FU.b2n(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g0, g3))),
            FU.FU.b2n(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g0, g4)))))))
  TB.pos_digit_eq(g0, s0, gw, sw, p0, c0, gc0, 0, 0n,
    hc, hgc, {==}, {==},
    TB.c_list_lt16(g0, g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
    Equal.sym(Nat, Nat.sub(TB.count(g0, p0), 0n), TB.count(g0, p0),
      FT.FT.nat_sub_zero(TB.count(g0, p0))))

def TB.b_term(e: Bool, q: Bool) ->
  {U32.mul(U32.sub(1, FA.FA.b01(e)), FA.FA.b01(q))
   == U32.from_nat(FU.FU.b2n(Bool.and(Bool.not(e), q))) : U32}:
  match e q:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def TB.u32_add2_fn(+u1: U32, +u2: U32, +n1: Nat, +n2: Nat,
    +e1: {u1 == U32.from_nat(n1) : U32},
    +e2: {u2 == U32.from_nat(n2) : U32}) ->
  {U32.add(u1, u2) == U32.from_nat(Nat.add(n1, n2)) : U32}:
  Equal.trans(U32,
    U32.add(u1, u2),
    U32.add(U32.from_nat(n1), U32.from_nat(n2)),
    U32.from_nat(Nat.add(n1, n2)),
    Equal.trans(U32,
      U32.add(u1, u2),
      U32.add(U32.from_nat(n1), u2),
      U32.add(U32.from_nat(n1), U32.from_nat(n2)),
      Equal.cong(U32, U32, x => U32.add(x, u2), u1, U32.from_nat(n1), e1),
      Equal.cong(U32, U32, x => U32.add(U32.from_nat(n1), x), u2, U32.from_nat(n2), e2)),
    TB.u32_add_from_nat(n1, n2))

def TB.step_sub(+y: Nat, +g: Nat, +s: Nat, +p: +List<Nat>, +c0: Nat, +b: Nat,
    +hp: {TB.count(y, p) == Nat.sub(c0, b) : Nat}) ->
  {TB.count(y, TB.step_pool(g, s, p))
   == Nat.sub(c0, Nat.add(b, FU.FU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, y)))))
   : Nat}:
  +d = FU.FU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, y)))
  Equal.trans(Nat,
    TB.count(y, TB.step_pool(g, s, p)),
    Nat.sub(Nat.sub(c0, b), d),
    Nat.sub(c0, Nat.add(b, d)),
    Equal.trans(Nat,
      TB.count(y, TB.step_pool(g, s, p)),
      Nat.sub(TB.count(y, p), d),
      Nat.sub(Nat.sub(c0, b), d),
      TB.step_pool_count(y, g, s, p),
      Equal.cong(Nat, Nat, x => Nat.sub(x, d), TB.count(y, p), Nat.sub(c0, b), hp)),
    FT.FT.nat_sub_sub(b, c0, d))

def TB.b2n_lt16(b: Bool) -> {Nat.is_lt(FU.FU.b2n(b), 16n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# Position 1
def TB.d1_eq(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +s0: Nat, +s1: Nat, +s2: Nat, +s3: Nat, +s4: Nat) ->
  {TB.d_expr(Nat.is_eq(g1, s1),
     U32.add(FA.FA.b01(Nat.is_eq(g1, s1)),
       U32.add(FA.FA.b01(Nat.is_eq(s0, g1)),
         U32.add(FA.FA.b01(Nat.is_eq(s2, g1)),
           U32.add(FA.FA.b01(Nat.is_eq(s3, g1)), FA.FA.b01(Nat.is_eq(s4, g1)))))),
     U32.add(FA.FA.b01(Nat.is_eq(g1, s1)),
       U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Nat.is_eq(g0, g1))),
         U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Nat.is_eq(g1, g2))),
           U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Nat.is_eq(g1, g3))),
                   U32.mul(FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Nat.is_eq(g1, g4))))))),
     U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g0, s0))), FA.FA.b01(Nat.is_eq(g0, g1))))
   == TB.col_b3(TB.col_at(g1, s1,
        TB.step_pool(g0, s0,
          Feedback.non_green(g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                             s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{})))))))) : U32}:
  +gw : +List<Nat> = g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{}))))
  +sw : +List<Nat> = s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))
  +p0 : +List<Nat> = Feedback.non_green(gw, sw)
  +p1 : +List<Nat> = TB.step_pool(g0, s0, p0)
  +c1 = U32.add(FA.FA.b01(Nat.is_eq(g1, s1)),
          U32.add(FA.FA.b01(Nat.is_eq(s0, g1)),
            U32.add(FA.FA.b01(Nat.is_eq(s2, g1)),
              U32.add(FA.FA.b01(Nat.is_eq(s3, g1)), FA.FA.b01(Nat.is_eq(s4, g1))))))
  +gc1 = U32.add(FA.FA.b01(Nat.is_eq(g1, s1)),
           U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Nat.is_eq(g0, g1))),
             U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Nat.is_eq(g1, g2))),
               U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Nat.is_eq(g1, g3))),
                       U32.mul(FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Nat.is_eq(g1, g4)))))))
  +b1 = U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g0, s0))), FA.FA.b01(Nat.is_eq(g0, g1)))
  +bn1 = FU.FU.b2n(Bool.and(Bool.not(Nat.is_eq(g0, s0)), Nat.is_eq(g0, g1)))
  +k0 = FU.FU.b2n(Nat.is_eq(s0, g1))
  +k1 = FU.FU.b2n(Nat.is_eq(s1, g1))
  +k2 = FU.FU.b2n(Nat.is_eq(s2, g1))
  +k3 = FU.FU.b2n(Nat.is_eq(s3, g1))
  +k4 = FU.FU.b2n(Nat.is_eq(s4, g1))
  +hc : {c1 == U32.from_nat(TB.c_list(g1, gw, sw)) : U32} =
    Equal.trans(U32, c1,
      U32.from_nat(TB.sum5(k1, k0, k2, k3, k4)),
      U32.from_nat(TB.c_list(g1, gw, sw)),
      Equal.trans(U32, c1,
        U32.add(FA.FA.b01(Nat.is_eq(s1, g1)),
          U32.add(FA.FA.b01(Nat.is_eq(s0, g1)),
            U32.add(FA.FA.b01(Nat.is_eq(s2, g1)),
              U32.add(FA.FA.b01(Nat.is_eq(s3, g1)), FA.FA.b01(Nat.is_eq(s4, g1)))))),
        U32.from_nat(TB.sum5(k1, k0, k2, k3, k4)),
        TB.u32_add5_cong(
          FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Nat.is_eq(s1, g1)),
          FA.FA.b01(Nat.is_eq(s0, g1)), FA.FA.b01(Nat.is_eq(s0, g1)),
          FA.FA.b01(Nat.is_eq(s2, g1)), FA.FA.b01(Nat.is_eq(s2, g1)),
          FA.FA.b01(Nat.is_eq(s3, g1)), FA.FA.b01(Nat.is_eq(s3, g1)),
          FA.FA.b01(Nat.is_eq(s4, g1)), FA.FA.b01(Nat.is_eq(s4, g1)),
          Equal.cong(Bool, U32, b => FA.FA.b01(b), Nat.is_eq(g1, s1), Nat.is_eq(s1, g1), TB.nat_eq_sym(g1, s1)),
          {==}, {==}, {==}, {==}),
        TB.u32_sum5_b01(Nat.is_eq(s1, g1), Nat.is_eq(s0, g1), Nat.is_eq(s2, g1),
          Nat.is_eq(s3, g1), Nat.is_eq(s4, g1))),
      Equal.cong(Nat, U32, z => U32.from_nat(z),
        TB.sum5(k1, k0, k2, k3, k4), TB.c_list(g1, gw, sw),
        Equal.trans(Nat, TB.sum5(k1, k0, k2, k3, k4), TB.sum5(k0, k1, k2, k3, k4),
          TB.c_list(g1, gw, sw),
          TB.sum5_p1(k0, k1, k2, k3, k4),
          Equal.sym(Nat, TB.c_list(g1, gw, sw), TB.sum5(k0, k1, k2, k3, k4),
            TB.sum5_zero(k0, k1, k2, k3, k4)))))
  +m0 = FU.FU.b2n(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g1, g0)))
  +m1 = FU.FU.b2n(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g1, g1)))
  +m2 = FU.FU.b2n(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g1, g2)))
  +m3 = FU.FU.b2n(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g1, g3)))
  +m4 = FU.FU.b2n(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g1, g4)))
  +hgc : {gc1 == U32.from_nat(TB.gc_list(g1, gw, sw)) : U32} =
    Equal.trans(U32, gc1,
      U32.from_nat(TB.sum5(m1, m0, m2, m3, m4)),
      U32.from_nat(TB.gc_list(g1, gw, sw)),
      Equal.trans(U32, gc1,
        U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g1, g1))),
          U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g1, g0))),
            U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g1, g2))),
              U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g1, g3))),
                      FA.FA.b01(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g1, g4))))))),
        U32.from_nat(TB.sum5(m1, m0, m2, m3, m4)),
        TB.u32_add5_cong(
          FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g1, g1))),
          U32.mul(FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Nat.is_eq(g0, g1))), FA.FA.b01(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g1, g0))),
          U32.mul(FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Nat.is_eq(g1, g2))), FA.FA.b01(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g1, g2))),
          U32.mul(FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Nat.is_eq(g1, g3))), FA.FA.b01(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g1, g3))),
          U32.mul(FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Nat.is_eq(g1, g4))), FA.FA.b01(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g1, g4))),
          TB.gc_self(Nat.is_eq(g1, s1), g1),
          TB.gc_mul_sym(Nat.is_eq(g0, s0), g0, g1),
          TB.mul_b01(Nat.is_eq(g2, s2), Nat.is_eq(g1, g2)),
          TB.mul_b01(Nat.is_eq(g3, s3), Nat.is_eq(g1, g3)),
          TB.mul_b01(Nat.is_eq(g4, s4), Nat.is_eq(g1, g4))),
        TB.u32_sum5_b01(
          Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g1, g1)),
          Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g1, g0)),
          Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g1, g2)),
          Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g1, g3)),
          Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g1, g4)))),
      Equal.cong(Nat, U32, z => U32.from_nat(z),
        TB.sum5(m1, m0, m2, m3, m4), TB.gc_list(g1, gw, sw),
        Equal.trans(Nat, TB.sum5(m1, m0, m2, m3, m4), TB.sum5(m0, m1, m2, m3, m4),
          TB.gc_list(g1, gw, sw),
          TB.sum5_p1(m0, m1, m2, m3, m4),
          Equal.sym(Nat, TB.gc_list(g1, gw, sw), TB.sum5(m0, m1, m2, m3, m4),
            TB.sum5_zero(m0, m1, m2, m3, m4)))))
  TB.pos_digit_eq(g1, s1, gw, sw, p1, c1, gc1, b1, bn1,
    hc, hgc, TB.b_term(Nat.is_eq(g0, s0), Nat.is_eq(g0, g1)),
    TB.b2n_lt16(Bool.and(Bool.not(Nat.is_eq(g0, s0)), Nat.is_eq(g0, g1))),
    TB.c_list_lt16(g1, g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
    TB.step_pool_count(g1, g0, s0, p0))

def TB.b2n_add2_le2(+a: Bool, +b: Bool) ->
  {Nat.is_le(Nat.add(FU.FU.b2n(a), FU.FU.b2n(b)), 2n) == True{} : Bool}:
  FT.FT.nat_add_le_add(FU.FU.b2n(a), 1n, FU.FU.b2n(b), 1n,
    TB.b2n_le1(a), TB.b2n_le1(b))

def TB.b2n_add2_lt16(+a: Bool, +b: Bool) ->
  {Nat.is_lt(Nat.add(FU.FU.b2n(a), FU.FU.b2n(b)), 16n) == True{} : Bool}:
  NatProof.Nat.is_le_lt_trans(Nat.add(FU.FU.b2n(a), FU.FU.b2n(b)), 2n, 16n,
    TB.b2n_add2_le2(a, b), {==})

# Position 2
def TB.d2_eq(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +s0: Nat, +s1: Nat, +s2: Nat, +s3: Nat, +s4: Nat) ->
  {TB.d_expr(Nat.is_eq(g2, s2),
     U32.add(FA.FA.b01(Nat.is_eq(g2, s2)),
       U32.add(FA.FA.b01(Nat.is_eq(s0, g2)),
         U32.add(FA.FA.b01(Nat.is_eq(s1, g2)),
           U32.add(FA.FA.b01(Nat.is_eq(s3, g2)), FA.FA.b01(Nat.is_eq(s4, g2)))))),
     U32.add(FA.FA.b01(Nat.is_eq(g2, s2)),
       U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Nat.is_eq(g0, g2))),
         U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Nat.is_eq(g1, g2))),
           U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Nat.is_eq(g2, g3))),
                   U32.mul(FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Nat.is_eq(g2, g4))))))),
     U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g0, s0))), FA.FA.b01(Nat.is_eq(g0, g2))),
             U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g1, s1))), FA.FA.b01(Nat.is_eq(g1, g2)))))
   == TB.col_b3(TB.col_at(g2, s2,
        TB.step_pool(g1, s1,
          TB.step_pool(g0, s0,
            Feedback.non_green(g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                               s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))))))) : U32}:
  +gw : +List<Nat> = g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{}))))
  +sw : +List<Nat> = s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))
  +p0 : +List<Nat> = Feedback.non_green(gw, sw)
  +p1 : +List<Nat> = TB.step_pool(g0, s0, p0)
  +p2 : +List<Nat> = TB.step_pool(g1, s1, p1)
  +c2 = U32.add(FA.FA.b01(Nat.is_eq(g2, s2)),
          U32.add(FA.FA.b01(Nat.is_eq(s0, g2)),
            U32.add(FA.FA.b01(Nat.is_eq(s1, g2)),
              U32.add(FA.FA.b01(Nat.is_eq(s3, g2)), FA.FA.b01(Nat.is_eq(s4, g2))))))
  +gc2 = U32.add(FA.FA.b01(Nat.is_eq(g2, s2)),
           U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Nat.is_eq(g0, g2))),
             U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Nat.is_eq(g1, g2))),
               U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Nat.is_eq(g2, g3))),
                       U32.mul(FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Nat.is_eq(g2, g4)))))))
  +b2_0 = U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g0, s0))), FA.FA.b01(Nat.is_eq(g0, g2)))
  +b2_1 = U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g1, s1))), FA.FA.b01(Nat.is_eq(g1, g2)))
  +b2 = U32.add(b2_0, b2_1)
  +q0 = Bool.and(Bool.not(Nat.is_eq(g0, s0)), Nat.is_eq(g0, g2))
  +q1 = Bool.and(Bool.not(Nat.is_eq(g1, s1)), Nat.is_eq(g1, g2))
  +bn0 = FU.FU.b2n(q0)
  +bn1 = FU.FU.b2n(q1)
  +bn2 = Nat.add(bn0, bn1)
  +k0 = FU.FU.b2n(Nat.is_eq(s0, g2))
  +k1 = FU.FU.b2n(Nat.is_eq(s1, g2))
  +k2 = FU.FU.b2n(Nat.is_eq(s2, g2))
  +k3 = FU.FU.b2n(Nat.is_eq(s3, g2))
  +k4 = FU.FU.b2n(Nat.is_eq(s4, g2))
  +hc : {c2 == U32.from_nat(TB.c_list(g2, gw, sw)) : U32} =
    Equal.trans(U32, c2,
      U32.from_nat(TB.sum5(k2, k0, k1, k3, k4)),
      U32.from_nat(TB.c_list(g2, gw, sw)),
      Equal.trans(U32, c2,
        U32.add(FA.FA.b01(Nat.is_eq(s2, g2)),
          U32.add(FA.FA.b01(Nat.is_eq(s0, g2)),
            U32.add(FA.FA.b01(Nat.is_eq(s1, g2)),
              U32.add(FA.FA.b01(Nat.is_eq(s3, g2)), FA.FA.b01(Nat.is_eq(s4, g2)))))),
        U32.from_nat(TB.sum5(k2, k0, k1, k3, k4)),
        TB.u32_add5_cong(
          FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Nat.is_eq(s2, g2)),
          FA.FA.b01(Nat.is_eq(s0, g2)), FA.FA.b01(Nat.is_eq(s0, g2)),
          FA.FA.b01(Nat.is_eq(s1, g2)), FA.FA.b01(Nat.is_eq(s1, g2)),
          FA.FA.b01(Nat.is_eq(s3, g2)), FA.FA.b01(Nat.is_eq(s3, g2)),
          FA.FA.b01(Nat.is_eq(s4, g2)), FA.FA.b01(Nat.is_eq(s4, g2)),
          Equal.cong(Bool, U32, b => FA.FA.b01(b), Nat.is_eq(g2, s2), Nat.is_eq(s2, g2), TB.nat_eq_sym(g2, s2)),
          {==}, {==}, {==}, {==}),
        TB.u32_sum5_b01(Nat.is_eq(s2, g2), Nat.is_eq(s0, g2), Nat.is_eq(s1, g2),
          Nat.is_eq(s3, g2), Nat.is_eq(s4, g2))),
      Equal.cong(Nat, U32, z => U32.from_nat(z),
        TB.sum5(k2, k0, k1, k3, k4), TB.c_list(g2, gw, sw),
        Equal.trans(Nat, TB.sum5(k2, k0, k1, k3, k4), TB.sum5(k0, k1, k2, k3, k4),
          TB.c_list(g2, gw, sw),
          TB.sum5_p2(k0, k1, k2, k3, k4),
          Equal.sym(Nat, TB.c_list(g2, gw, sw), TB.sum5(k0, k1, k2, k3, k4),
            TB.sum5_zero(k0, k1, k2, k3, k4)))))
  +m0 = FU.FU.b2n(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g2, g0)))
  +m1 = FU.FU.b2n(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g2, g1)))
  +m2 = FU.FU.b2n(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g2, g2)))
  +m3 = FU.FU.b2n(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g2, g3)))
  +m4 = FU.FU.b2n(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g2, g4)))
  +hgc : {gc2 == U32.from_nat(TB.gc_list(g2, gw, sw)) : U32} =
    Equal.trans(U32, gc2,
      U32.from_nat(TB.sum5(m2, m0, m1, m3, m4)),
      U32.from_nat(TB.gc_list(g2, gw, sw)),
      Equal.trans(U32, gc2,
        U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g2, g2))),
          U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g2, g0))),
            U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g2, g1))),
              U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g2, g3))),
                      FA.FA.b01(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g2, g4))))))),
        U32.from_nat(TB.sum5(m2, m0, m1, m3, m4)),
        TB.u32_add5_cong(
          FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g2, g2))),
          U32.mul(FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Nat.is_eq(g0, g2))), FA.FA.b01(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g2, g0))),
          U32.mul(FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Nat.is_eq(g1, g2))), FA.FA.b01(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g2, g1))),
          U32.mul(FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Nat.is_eq(g2, g3))), FA.FA.b01(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g2, g3))),
          U32.mul(FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Nat.is_eq(g2, g4))), FA.FA.b01(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g2, g4))),
          TB.gc_self(Nat.is_eq(g2, s2), g2),
          TB.gc_mul_sym(Nat.is_eq(g0, s0), g0, g2),
          TB.gc_mul_sym(Nat.is_eq(g1, s1), g1, g2),
          TB.mul_b01(Nat.is_eq(g3, s3), Nat.is_eq(g2, g3)),
          TB.mul_b01(Nat.is_eq(g4, s4), Nat.is_eq(g2, g4))),
        TB.u32_sum5_b01(
          Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g2, g2)),
          Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g2, g0)),
          Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g2, g1)),
          Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g2, g3)),
          Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g2, g4)))),
      Equal.cong(Nat, U32, z => U32.from_nat(z),
        TB.sum5(m2, m0, m1, m3, m4), TB.gc_list(g2, gw, sw),
        Equal.trans(Nat, TB.sum5(m2, m0, m1, m3, m4), TB.sum5(m0, m1, m2, m3, m4),
          TB.gc_list(g2, gw, sw),
          TB.sum5_p2(m0, m1, m2, m3, m4),
          Equal.sym(Nat, TB.gc_list(g2, gw, sw), TB.sum5(m0, m1, m2, m3, m4),
            TB.sum5_zero(m0, m1, m2, m3, m4)))))
  +hb : {b2 == U32.from_nat(bn2) : U32} =
    TB.u32_add2_fn(b2_0, b2_1, bn0, bn1,
      TB.b_term(Nat.is_eq(g0, s0), Nat.is_eq(g0, g2)),
      TB.b_term(Nat.is_eq(g1, s1), Nat.is_eq(g1, g2)))
  +hp2 : {TB.count(g2, p2) == Nat.sub(TB.count(g2, p0), bn2) : Nat} =
    TB.step_sub(g2, g1, s1, p1, TB.count(g2, p0), bn0,
      TB.step_pool_count(g2, g0, s0, p0))
  TB.pos_digit_eq(g2, s2, gw, sw, p2, c2, gc2, b2, bn2,
    hc, hgc, hb, TB.b2n_add2_lt16(q0, q1),
    TB.c_list_lt16(g2, g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
    hp2)

def TB.b2n_add3_lt16(+a: Bool, +b: Bool, +c: Bool) ->
  {Nat.is_lt(Nat.add(Nat.add(FU.FU.b2n(a), FU.FU.b2n(b)), FU.FU.b2n(c)), 16n)
   == True{} : Bool}:
  NatProof.Nat.is_le_lt_trans(
    Nat.add(Nat.add(FU.FU.b2n(a), FU.FU.b2n(b)), FU.FU.b2n(c)), 3n, 16n,
    FT.FT.nat_add_le_add(Nat.add(FU.FU.b2n(a), FU.FU.b2n(b)), 2n,
      FU.FU.b2n(c), 1n, TB.b2n_add2_le2(a, b), TB.b2n_le1(c)),
    {==})

# Position 3
def TB.d3_eq(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +s0: Nat, +s1: Nat, +s2: Nat, +s3: Nat, +s4: Nat) ->
  {TB.d_expr(Nat.is_eq(g3, s3),
     U32.add(FA.FA.b01(Nat.is_eq(g3, s3)),
       U32.add(FA.FA.b01(Nat.is_eq(s0, g3)),
         U32.add(FA.FA.b01(Nat.is_eq(s1, g3)),
           U32.add(FA.FA.b01(Nat.is_eq(s2, g3)), FA.FA.b01(Nat.is_eq(s4, g3)))))),
     U32.add(FA.FA.b01(Nat.is_eq(g3, s3)),
       U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Nat.is_eq(g0, g3))),
         U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Nat.is_eq(g1, g3))),
           U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Nat.is_eq(g2, g3))),
                   U32.mul(FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Nat.is_eq(g3, g4))))))),
     U32.add(
       U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g0, s0))), FA.FA.b01(Nat.is_eq(g0, g3))),
               U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g1, s1))), FA.FA.b01(Nat.is_eq(g1, g3)))),
       U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g2, s2))), FA.FA.b01(Nat.is_eq(g2, g3)))))
   == TB.col_b3(TB.col_at(g3, s3,
        TB.step_pool(g2, s2,
          TB.step_pool(g1, s1,
            TB.step_pool(g0, s0,
              Feedback.non_green(g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                                 s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{})))))))))) : U32}:
  +gw : +List<Nat> = g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{}))))
  +sw : +List<Nat> = s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))
  +p0 : +List<Nat> = Feedback.non_green(gw, sw)
  +p1 : +List<Nat> = TB.step_pool(g0, s0, p0)
  +p2 : +List<Nat> = TB.step_pool(g1, s1, p1)
  +p3 : +List<Nat> = TB.step_pool(g2, s2, p2)
  +c3 = U32.add(FA.FA.b01(Nat.is_eq(g3, s3)),
          U32.add(FA.FA.b01(Nat.is_eq(s0, g3)),
            U32.add(FA.FA.b01(Nat.is_eq(s1, g3)),
              U32.add(FA.FA.b01(Nat.is_eq(s2, g3)), FA.FA.b01(Nat.is_eq(s4, g3))))))
  +gc3 = U32.add(FA.FA.b01(Nat.is_eq(g3, s3)),
           U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Nat.is_eq(g0, g3))),
             U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Nat.is_eq(g1, g3))),
               U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Nat.is_eq(g2, g3))),
                       U32.mul(FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Nat.is_eq(g3, g4)))))))
  +b3_0 = U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g0, s0))), FA.FA.b01(Nat.is_eq(g0, g3)))
  +b3_1 = U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g1, s1))), FA.FA.b01(Nat.is_eq(g1, g3)))
  +b3_2 = U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g2, s2))), FA.FA.b01(Nat.is_eq(g2, g3)))
  +b3 = U32.add(U32.add(b3_0, b3_1), b3_2)
  +q0 = Bool.and(Bool.not(Nat.is_eq(g0, s0)), Nat.is_eq(g0, g3))
  +q1 = Bool.and(Bool.not(Nat.is_eq(g1, s1)), Nat.is_eq(g1, g3))
  +q2 = Bool.and(Bool.not(Nat.is_eq(g2, s2)), Nat.is_eq(g2, g3))
  +bn0 = FU.FU.b2n(q0)
  +bn1 = FU.FU.b2n(q1)
  +bn2 = FU.FU.b2n(q2)
  +bn01 = Nat.add(bn0, bn1)
  +bn3 = Nat.add(bn01, bn2)
  +k0 = FU.FU.b2n(Nat.is_eq(s0, g3))
  +k1 = FU.FU.b2n(Nat.is_eq(s1, g3))
  +k2 = FU.FU.b2n(Nat.is_eq(s2, g3))
  +k3 = FU.FU.b2n(Nat.is_eq(s3, g3))
  +k4 = FU.FU.b2n(Nat.is_eq(s4, g3))
  +hc : {c3 == U32.from_nat(TB.c_list(g3, gw, sw)) : U32} =
    Equal.trans(U32, c3,
      U32.from_nat(TB.sum5(k3, k0, k1, k2, k4)),
      U32.from_nat(TB.c_list(g3, gw, sw)),
      Equal.trans(U32, c3,
        U32.add(FA.FA.b01(Nat.is_eq(s3, g3)),
          U32.add(FA.FA.b01(Nat.is_eq(s0, g3)),
            U32.add(FA.FA.b01(Nat.is_eq(s1, g3)),
              U32.add(FA.FA.b01(Nat.is_eq(s2, g3)), FA.FA.b01(Nat.is_eq(s4, g3)))))),
        U32.from_nat(TB.sum5(k3, k0, k1, k2, k4)),
        TB.u32_add5_cong(
          FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Nat.is_eq(s3, g3)),
          FA.FA.b01(Nat.is_eq(s0, g3)), FA.FA.b01(Nat.is_eq(s0, g3)),
          FA.FA.b01(Nat.is_eq(s1, g3)), FA.FA.b01(Nat.is_eq(s1, g3)),
          FA.FA.b01(Nat.is_eq(s2, g3)), FA.FA.b01(Nat.is_eq(s2, g3)),
          FA.FA.b01(Nat.is_eq(s4, g3)), FA.FA.b01(Nat.is_eq(s4, g3)),
          Equal.cong(Bool, U32, b => FA.FA.b01(b), Nat.is_eq(g3, s3), Nat.is_eq(s3, g3), TB.nat_eq_sym(g3, s3)),
          {==}, {==}, {==}, {==}),
        TB.u32_sum5_b01(Nat.is_eq(s3, g3), Nat.is_eq(s0, g3), Nat.is_eq(s1, g3),
          Nat.is_eq(s2, g3), Nat.is_eq(s4, g3))),
      Equal.cong(Nat, U32, z => U32.from_nat(z),
        TB.sum5(k3, k0, k1, k2, k4), TB.c_list(g3, gw, sw),
        Equal.trans(Nat, TB.sum5(k3, k0, k1, k2, k4), TB.sum5(k0, k1, k2, k3, k4),
          TB.c_list(g3, gw, sw),
          TB.sum5_p3(k0, k1, k2, k3, k4),
          Equal.sym(Nat, TB.c_list(g3, gw, sw), TB.sum5(k0, k1, k2, k3, k4),
            TB.sum5_zero(k0, k1, k2, k3, k4)))))
  +m0 = FU.FU.b2n(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g3, g0)))
  +m1 = FU.FU.b2n(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g3, g1)))
  +m2 = FU.FU.b2n(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g3, g2)))
  +m3 = FU.FU.b2n(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g3, g3)))
  +m4 = FU.FU.b2n(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g3, g4)))
  +hgc : {gc3 == U32.from_nat(TB.gc_list(g3, gw, sw)) : U32} =
    Equal.trans(U32, gc3,
      U32.from_nat(TB.sum5(m3, m0, m1, m2, m4)),
      U32.from_nat(TB.gc_list(g3, gw, sw)),
      Equal.trans(U32, gc3,
        U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g3, g3))),
          U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g3, g0))),
            U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g3, g1))),
              U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g3, g2))),
                      FA.FA.b01(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g3, g4))))))),
        U32.from_nat(TB.sum5(m3, m0, m1, m2, m4)),
        TB.u32_add5_cong(
          FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g3, g3))),
          U32.mul(FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Nat.is_eq(g0, g3))), FA.FA.b01(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g3, g0))),
          U32.mul(FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Nat.is_eq(g1, g3))), FA.FA.b01(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g3, g1))),
          U32.mul(FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Nat.is_eq(g2, g3))), FA.FA.b01(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g3, g2))),
          U32.mul(FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Nat.is_eq(g3, g4))), FA.FA.b01(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g3, g4))),
          TB.gc_self(Nat.is_eq(g3, s3), g3),
          TB.gc_mul_sym(Nat.is_eq(g0, s0), g0, g3),
          TB.gc_mul_sym(Nat.is_eq(g1, s1), g1, g3),
          TB.gc_mul_sym(Nat.is_eq(g2, s2), g2, g3),
          TB.mul_b01(Nat.is_eq(g4, s4), Nat.is_eq(g3, g4))),
        TB.u32_sum5_b01(
          Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g3, g3)),
          Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g3, g0)),
          Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g3, g1)),
          Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g3, g2)),
          Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g3, g4)))),
      Equal.cong(Nat, U32, z => U32.from_nat(z),
        TB.sum5(m3, m0, m1, m2, m4), TB.gc_list(g3, gw, sw),
        Equal.trans(Nat, TB.sum5(m3, m0, m1, m2, m4), TB.sum5(m0, m1, m2, m3, m4),
          TB.gc_list(g3, gw, sw),
          TB.sum5_p3(m0, m1, m2, m3, m4),
          Equal.sym(Nat, TB.gc_list(g3, gw, sw), TB.sum5(m0, m1, m2, m3, m4),
            TB.sum5_zero(m0, m1, m2, m3, m4)))))
  +hb01 : {U32.add(b3_0, b3_1) == U32.from_nat(bn01) : U32} =
    TB.u32_add2_fn(b3_0, b3_1, bn0, bn1,
      TB.b_term(Nat.is_eq(g0, s0), Nat.is_eq(g0, g3)),
      TB.b_term(Nat.is_eq(g1, s1), Nat.is_eq(g1, g3)))
  +hb : {b3 == U32.from_nat(bn3) : U32} =
    TB.u32_add2_fn(U32.add(b3_0, b3_1), b3_2, bn01, bn2,
      hb01, TB.b_term(Nat.is_eq(g2, s2), Nat.is_eq(g2, g3)))
  +hp2 : {TB.count(g3, p2) == Nat.sub(TB.count(g3, p0), bn01) : Nat} =
    TB.step_sub(g3, g1, s1, p1, TB.count(g3, p0), bn0,
      TB.step_pool_count(g3, g0, s0, p0))
  +hp3 : {TB.count(g3, p3) == Nat.sub(TB.count(g3, p0), bn3) : Nat} =
    TB.step_sub(g3, g2, s2, p2, TB.count(g3, p0), bn01, hp2)
  TB.pos_digit_eq(g3, s3, gw, sw, p3, c3, gc3, b3, bn3,
    hc, hgc, hb, TB.b2n_add3_lt16(q0, q1, q2),
    TB.c_list_lt16(g3, g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
    hp3)

def TB.b2n_add4_lt16(+a: Bool, +b: Bool, +c: Bool, +d: Bool) ->
  {Nat.is_lt(Nat.add(Nat.add(FU.FU.b2n(a), FU.FU.b2n(b)),
                     Nat.add(FU.FU.b2n(c), FU.FU.b2n(d))), 16n)
   == True{} : Bool}:
  NatProof.Nat.is_le_lt_trans(
    Nat.add(Nat.add(FU.FU.b2n(a), FU.FU.b2n(b)),
            Nat.add(FU.FU.b2n(c), FU.FU.b2n(d))), 4n, 16n,
    FT.FT.nat_add_le_add(Nat.add(FU.FU.b2n(a), FU.FU.b2n(b)), 2n,
      Nat.add(FU.FU.b2n(c), FU.FU.b2n(d)), 2n,
      TB.b2n_add2_le2(a, b), TB.b2n_add2_le2(c, d)),
    {==})

# Position 4
def TB.d4_eq(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +s0: Nat, +s1: Nat, +s2: Nat, +s3: Nat, +s4: Nat) ->
  {TB.d_expr(Nat.is_eq(g4, s4),
     U32.add(FA.FA.b01(Nat.is_eq(g4, s4)),
       U32.add(FA.FA.b01(Nat.is_eq(s0, g4)),
         U32.add(FA.FA.b01(Nat.is_eq(s1, g4)),
           U32.add(FA.FA.b01(Nat.is_eq(s2, g4)), FA.FA.b01(Nat.is_eq(s3, g4)))))),
     U32.add(FA.FA.b01(Nat.is_eq(g4, s4)),
       U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Nat.is_eq(g0, g4))),
         U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Nat.is_eq(g1, g4))),
           U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Nat.is_eq(g2, g4))),
                   U32.mul(FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Nat.is_eq(g3, g4))))))),
     U32.add(
       U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g0, s0))), FA.FA.b01(Nat.is_eq(g0, g4))),
               U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g1, s1))), FA.FA.b01(Nat.is_eq(g1, g4)))),
       U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g2, s2))), FA.FA.b01(Nat.is_eq(g2, g4))),
               U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g3, s3))), FA.FA.b01(Nat.is_eq(g3, g4))))))
   == TB.col_b3(TB.col_at(g4, s4,
        TB.step_pool(g3, s3,
          TB.step_pool(g2, s2,
            TB.step_pool(g1, s1,
              TB.step_pool(g0, s0,
                Feedback.non_green(g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                                   s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))))))))) : U32}:
  +gw : +List<Nat> = g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{}))))
  +sw : +List<Nat> = s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))
  +p0 : +List<Nat> = Feedback.non_green(gw, sw)
  +p1 : +List<Nat> = TB.step_pool(g0, s0, p0)
  +p2 : +List<Nat> = TB.step_pool(g1, s1, p1)
  +p3 : +List<Nat> = TB.step_pool(g2, s2, p2)
  +p4 : +List<Nat> = TB.step_pool(g3, s3, p3)
  +c4 = U32.add(FA.FA.b01(Nat.is_eq(g4, s4)),
          U32.add(FA.FA.b01(Nat.is_eq(s0, g4)),
            U32.add(FA.FA.b01(Nat.is_eq(s1, g4)),
              U32.add(FA.FA.b01(Nat.is_eq(s2, g4)), FA.FA.b01(Nat.is_eq(s3, g4))))))
  +gc4 = U32.add(FA.FA.b01(Nat.is_eq(g4, s4)),
           U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Nat.is_eq(g0, g4))),
             U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Nat.is_eq(g1, g4))),
               U32.add(U32.mul(FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Nat.is_eq(g2, g4))),
                       U32.mul(FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Nat.is_eq(g3, g4)))))))
  +b4_0 = U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g0, s0))), FA.FA.b01(Nat.is_eq(g0, g4)))
  +b4_1 = U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g1, s1))), FA.FA.b01(Nat.is_eq(g1, g4)))
  +b4_2 = U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g2, s2))), FA.FA.b01(Nat.is_eq(g2, g4)))
  +b4_3 = U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(g3, s3))), FA.FA.b01(Nat.is_eq(g3, g4)))
  +b4 = U32.add(U32.add(b4_0, b4_1), U32.add(b4_2, b4_3))
  +q0 = Bool.and(Bool.not(Nat.is_eq(g0, s0)), Nat.is_eq(g0, g4))
  +q1 = Bool.and(Bool.not(Nat.is_eq(g1, s1)), Nat.is_eq(g1, g4))
  +q2 = Bool.and(Bool.not(Nat.is_eq(g2, s2)), Nat.is_eq(g2, g4))
  +q3 = Bool.and(Bool.not(Nat.is_eq(g3, s3)), Nat.is_eq(g3, g4))
  +bn0 = FU.FU.b2n(q0)
  +bn1 = FU.FU.b2n(q1)
  +bn2 = FU.FU.b2n(q2)
  +bn3 = FU.FU.b2n(q3)
  +bn01 = Nat.add(bn0, bn1)
  +bn23 = Nat.add(bn2, bn3)
  +bn012 = Nat.add(bn01, bn2)
  +bn4 = Nat.add(bn01, bn23)
  +k0 = FU.FU.b2n(Nat.is_eq(s0, g4))
  +k1 = FU.FU.b2n(Nat.is_eq(s1, g4))
  +k2 = FU.FU.b2n(Nat.is_eq(s2, g4))
  +k3 = FU.FU.b2n(Nat.is_eq(s3, g4))
  +k4 = FU.FU.b2n(Nat.is_eq(s4, g4))
  +hc : {c4 == U32.from_nat(TB.c_list(g4, gw, sw)) : U32} =
    Equal.trans(U32, c4,
      U32.from_nat(TB.sum5(k4, k0, k1, k2, k3)),
      U32.from_nat(TB.c_list(g4, gw, sw)),
      Equal.trans(U32, c4,
        U32.add(FA.FA.b01(Nat.is_eq(s4, g4)),
          U32.add(FA.FA.b01(Nat.is_eq(s0, g4)),
            U32.add(FA.FA.b01(Nat.is_eq(s1, g4)),
              U32.add(FA.FA.b01(Nat.is_eq(s2, g4)), FA.FA.b01(Nat.is_eq(s3, g4)))))),
        U32.from_nat(TB.sum5(k4, k0, k1, k2, k3)),
        TB.u32_add5_cong(
          FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Nat.is_eq(s4, g4)),
          FA.FA.b01(Nat.is_eq(s0, g4)), FA.FA.b01(Nat.is_eq(s0, g4)),
          FA.FA.b01(Nat.is_eq(s1, g4)), FA.FA.b01(Nat.is_eq(s1, g4)),
          FA.FA.b01(Nat.is_eq(s2, g4)), FA.FA.b01(Nat.is_eq(s2, g4)),
          FA.FA.b01(Nat.is_eq(s3, g4)), FA.FA.b01(Nat.is_eq(s3, g4)),
          Equal.cong(Bool, U32, b => FA.FA.b01(b), Nat.is_eq(g4, s4), Nat.is_eq(s4, g4), TB.nat_eq_sym(g4, s4)),
          {==}, {==}, {==}, {==}),
        TB.u32_sum5_b01(Nat.is_eq(s4, g4), Nat.is_eq(s0, g4), Nat.is_eq(s1, g4),
          Nat.is_eq(s2, g4), Nat.is_eq(s3, g4))),
      Equal.cong(Nat, U32, z => U32.from_nat(z),
        TB.sum5(k4, k0, k1, k2, k3), TB.c_list(g4, gw, sw),
        Equal.trans(Nat, TB.sum5(k4, k0, k1, k2, k3), TB.sum5(k0, k1, k2, k3, k4),
          TB.c_list(g4, gw, sw),
          TB.sum5_p4(k0, k1, k2, k3, k4),
          Equal.sym(Nat, TB.c_list(g4, gw, sw), TB.sum5(k0, k1, k2, k3, k4),
            TB.sum5_zero(k0, k1, k2, k3, k4)))))
  +m0 = FU.FU.b2n(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g4, g0)))
  +m1 = FU.FU.b2n(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g4, g1)))
  +m2 = FU.FU.b2n(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g4, g2)))
  +m3 = FU.FU.b2n(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g4, g3)))
  +m4 = FU.FU.b2n(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g4, g4)))
  +hgc : {gc4 == U32.from_nat(TB.gc_list(g4, gw, sw)) : U32} =
    Equal.trans(U32, gc4,
      U32.from_nat(TB.sum5(m4, m0, m1, m2, m3)),
      U32.from_nat(TB.gc_list(g4, gw, sw)),
      Equal.trans(U32, gc4,
        U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g4, g4))),
          U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g4, g0))),
            U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g4, g1))),
              U32.add(FA.FA.b01(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g4, g2))),
                      FA.FA.b01(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g4, g3))))))),
        U32.from_nat(TB.sum5(m4, m0, m1, m2, m3)),
        TB.u32_add5_cong(
          FA.FA.b01(Nat.is_eq(g4, s4)), FA.FA.b01(Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g4, g4))),
          U32.mul(FA.FA.b01(Nat.is_eq(g0, s0)), FA.FA.b01(Nat.is_eq(g0, g4))), FA.FA.b01(Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g4, g0))),
          U32.mul(FA.FA.b01(Nat.is_eq(g1, s1)), FA.FA.b01(Nat.is_eq(g1, g4))), FA.FA.b01(Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g4, g1))),
          U32.mul(FA.FA.b01(Nat.is_eq(g2, s2)), FA.FA.b01(Nat.is_eq(g2, g4))), FA.FA.b01(Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g4, g2))),
          U32.mul(FA.FA.b01(Nat.is_eq(g3, s3)), FA.FA.b01(Nat.is_eq(g3, g4))), FA.FA.b01(Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g4, g3))),
          TB.gc_self(Nat.is_eq(g4, s4), g4),
          TB.gc_mul_sym(Nat.is_eq(g0, s0), g0, g4),
          TB.gc_mul_sym(Nat.is_eq(g1, s1), g1, g4),
          TB.gc_mul_sym(Nat.is_eq(g2, s2), g2, g4),
          TB.gc_mul_sym(Nat.is_eq(g3, s3), g3, g4)),
        TB.u32_sum5_b01(
          Bool.and(Nat.is_eq(g4, s4), Nat.is_eq(g4, g4)),
          Bool.and(Nat.is_eq(g0, s0), Nat.is_eq(g4, g0)),
          Bool.and(Nat.is_eq(g1, s1), Nat.is_eq(g4, g1)),
          Bool.and(Nat.is_eq(g2, s2), Nat.is_eq(g4, g2)),
          Bool.and(Nat.is_eq(g3, s3), Nat.is_eq(g4, g3)))),
      Equal.cong(Nat, U32, z => U32.from_nat(z),
        TB.sum5(m4, m0, m1, m2, m3), TB.gc_list(g4, gw, sw),
        Equal.trans(Nat, TB.sum5(m4, m0, m1, m2, m3), TB.sum5(m0, m1, m2, m3, m4),
          TB.gc_list(g4, gw, sw),
          TB.sum5_p4(m0, m1, m2, m3, m4),
          Equal.sym(Nat, TB.gc_list(g4, gw, sw), TB.sum5(m0, m1, m2, m3, m4),
            TB.sum5_zero(m0, m1, m2, m3, m4)))))
  +hb01 : {U32.add(b4_0, b4_1) == U32.from_nat(bn01) : U32} =
    TB.u32_add2_fn(b4_0, b4_1, bn0, bn1,
      TB.b_term(Nat.is_eq(g0, s0), Nat.is_eq(g0, g4)),
      TB.b_term(Nat.is_eq(g1, s1), Nat.is_eq(g1, g4)))
  +hb23 : {U32.add(b4_2, b4_3) == U32.from_nat(bn23) : U32} =
    TB.u32_add2_fn(b4_2, b4_3, bn2, bn3,
      TB.b_term(Nat.is_eq(g2, s2), Nat.is_eq(g2, g4)),
      TB.b_term(Nat.is_eq(g3, s3), Nat.is_eq(g3, g4)))
  +hb : {b4 == U32.from_nat(bn4) : U32} =
    TB.u32_add2_fn(U32.add(b4_0, b4_1), U32.add(b4_2, b4_3), bn01, bn23,
      hb01, hb23)
  +hp2 : {TB.count(g4, p2) == Nat.sub(TB.count(g4, p0), bn01) : Nat} =
    TB.step_sub(g4, g1, s1, p1, TB.count(g4, p0), bn0,
      TB.step_pool_count(g4, g0, s0, p0))
  +hp3 : {TB.count(g4, p3) == Nat.sub(TB.count(g4, p0), bn012) : Nat} =
    TB.step_sub(g4, g2, s2, p2, TB.count(g4, p0), bn01, hp2)
  +hp4_0 : {TB.count(g4, p4) == Nat.sub(TB.count(g4, p0), Nat.add(bn012, bn3)) : Nat} =
    TB.step_sub(g4, g3, s3, p3, TB.count(g4, p0), bn012, hp3)
  +hp4 : {TB.count(g4, p4) == Nat.sub(TB.count(g4, p0), bn4) : Nat} =
    Equal.trans(Nat,
      TB.count(g4, p4),
      Nat.sub(TB.count(g4, p0), Nat.add(bn012, bn3)),
      Nat.sub(TB.count(g4, p0), bn4),
      hp4_0,
      Equal.cong(Nat, Nat, z => Nat.sub(TB.count(g4, p0), z),
        Nat.add(bn012, bn3), bn4, NatProof.NatPrf.add_assoc(bn01, bn2, bn3)))
  TB.pos_digit_eq(g4, s4, gw, sw, p4, c4, gc4, b4, bn4,
    hc, hgc, hb, TB.b2n_add4_lt16(q0, q1, q2, q3),
    TB.c_list_lt16(g4, g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
    hp4)

# ---------------------------------------------------------------------------
# Section 5: Full `resp` correctness
# ---------------------------------------------------------------------------

def TB.d_u32(+eb: U32, +c: U32, +gc: U32, +b: U32) -> U32:
  +nb = U32.sub(1, eb)
  +y = U32.mul(nb, T.gt01(U32.sub(c, gc), b))
  U32.add(eb, U32.mul(2, y))

def TB.d_u32_cong(+e1: U32, +e2: U32, +c1: U32, +c2: U32,
    +g1: U32, +g2: U32, +b1: U32, +b2: U32,
    +he: {e1 == e2 : U32}, +hc: {c1 == c2 : U32},
    +hg: {g1 == g2 : U32}, +hb: {b1 == b2 : U32}) ->
  {TB.d_u32(e1, c1, g1, b1) == TB.d_u32(e2, c2, g2, b2) : U32}:
  %Equal.sym(U32, e1, e2, he) : {TB.d_u32(_, c1, g1, b1) == TB.d_u32(e2, c2, g2, b2) : U32}
  %Equal.sym(U32, c1, c2, hc) : {TB.d_u32(e2, _, g1, b1) == TB.d_u32(e2, c2, g2, b2) : U32}
  %Equal.sym(U32, g1, g2, hg) : {TB.d_u32(e2, c2, _, b1) == TB.d_u32(e2, c2, g2, b2) : U32}
  %Equal.sym(U32, b1, b2, hb) : {TB.d_u32(e2, c2, g2, _) == TB.d_u32(e2, c2, g2, b2) : U32}
  {==}

def TB.u32_add_cong(+a1: U32, +a2: U32, +b1: U32, +b2: U32,
    +ea: {a1 == a2 : U32}, +eb: {b1 == b2 : U32}) ->
  {U32.add(a1, b1) == U32.add(a2, b2) : U32}:
  %Equal.sym(U32, a1, a2, ea) : {U32.add(_, b1) == U32.add(a2, b2) : U32}
  %Equal.sym(U32, b1, b2, eb) : {U32.add(a2, _) == U32.add(a2, b2) : U32}
  {==}

def TB.u32_mul_cong(+a1: U32, +a2: U32, +b1: U32, +b2: U32,
    +ea: {a1 == a2 : U32}, +eb: {b1 == b2 : U32}) ->
  {U32.mul(a1, b1) == U32.mul(a2, b2) : U32}:
  %Equal.sym(U32, a1, a2, ea) : {U32.mul(_, b1) == U32.mul(a2, b2) : U32}
  %Equal.sym(U32, b1, b2, eb) : {U32.mul(a2, _) == U32.mul(a2, b2) : U32}
  {==}

def TB.gc_term_eq01(+g: U32, +s: U32, +ga: U32, +gb: U32) ->
  {U32.mul(A.eq01(g, s), A.eq01(ga, gb))
   == U32.mul(FA.FA.b01(Nat.is_eq(U32.to_nat(g), U32.to_nat(s))),
              FA.FA.b01(Nat.is_eq(U32.to_nat(ga), U32.to_nat(gb)))) : U32}:
  TB.u32_mul_cong(
    A.eq01(g, s), FA.FA.b01(Nat.is_eq(U32.to_nat(g), U32.to_nat(s))),
    A.eq01(ga, gb), FA.FA.b01(Nat.is_eq(U32.to_nat(ga), U32.to_nat(gb))),
    TB.eq01_nat(g, s), TB.eq01_nat(ga, gb))

def TB.b_term_eq01(+g: U32, +s: U32, +ga: U32, +gb: U32) ->
  {U32.mul(U32.sub(1, A.eq01(g, s)), A.eq01(ga, gb))
   == U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(U32.to_nat(g), U32.to_nat(s)))),
              FA.FA.b01(Nat.is_eq(U32.to_nat(ga), U32.to_nat(gb)))) : U32}:
  TB.u32_mul_cong(
    U32.sub(1, A.eq01(g, s)),
    U32.sub(1, FA.FA.b01(Nat.is_eq(U32.to_nat(g), U32.to_nat(s)))),
    A.eq01(ga, gb), FA.FA.b01(Nat.is_eq(U32.to_nat(ga), U32.to_nat(gb))),
    Equal.cong(U32, U32, x => U32.sub(1, x),
      A.eq01(g, s), FA.FA.b01(Nat.is_eq(U32.to_nat(g), U32.to_nat(s))),
      TB.eq01_nat(g, s)),
    TB.eq01_nat(ga, gb))

def TB.resp_combine(+d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32) -> U32:
  U32.add(U32.add(d0, U32.mul(3, d1)),
          U32.add(U32.mul(9, d2), U32.add(U32.mul(27, d3), U32.mul(81, d4))))

def TB.resp_combine_cong(+a0: U32, +b0: U32, +a1: U32, +b1: U32,
    +a2: U32, +b2: U32, +a3: U32, +b3: U32, +a4: U32, +b4: U32,
    +e0: {a0 == b0 : U32}, +e1: {a1 == b1 : U32}, +e2: {a2 == b2 : U32},
    +e3: {a3 == b3 : U32}, +e4: {a4 == b4 : U32}) ->
  {TB.resp_combine(a0, a1, a2, a3, a4) == TB.resp_combine(b0, b1, b2, b3, b4) : U32}:
  %Equal.sym(U32, a0, b0, e0) : {TB.resp_combine(_, a1, a2, a3, a4) == TB.resp_combine(b0, b1, b2, b3, b4) : U32}
  %Equal.sym(U32, a1, b1, e1) : {TB.resp_combine(b0, _, a2, a3, a4) == TB.resp_combine(b0, b1, b2, b3, b4) : U32}
  %Equal.sym(U32, a2, b2, e2) : {TB.resp_combine(b0, b1, _, a3, a4) == TB.resp_combine(b0, b1, b2, b3, b4) : U32}
  %Equal.sym(U32, a3, b3, e3) : {TB.resp_combine(b0, b1, b2, _, a4) == TB.resp_combine(b0, b1, b2, b3, b4) : U32}
  %Equal.sym(U32, a4, b4, e4) : {TB.resp_combine(b0, b1, b2, b3, _) == TB.resp_combine(b0, b1, b2, b3, b4) : U32}
  {==}

def TB.resp_d0_u32(+g0: U32, +g1: U32, +g2: U32, +g3: U32, +g4: U32,
    +s0: U32, +s1: U32, +s2: U32, +s3: U32, +s4: U32) ->
  {TB.d_u32(A.eq01(g0, s0),
     U32.add(A.eq01(g0, s0), U32.add(A.eq01(s1, g0),
       U32.add(A.eq01(s2, g0), U32.add(A.eq01(s3, g0), A.eq01(s4, g0))))),
     U32.add(A.eq01(g0, s0), U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g0, g1)),
       U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g0, g2)),
         U32.add(U32.mul(A.eq01(g3, s3), A.eq01(g0, g3)),
                 U32.mul(A.eq01(g4, s4), A.eq01(g0, g4)))))),
     0)
   == TB.col_b3(TB.col_at(U32.to_nat(g0), U32.to_nat(s0),
        Feedback.non_green(
          U32.to_nat(g0) <> (U32.to_nat(g1) <> (U32.to_nat(g2) <> (U32.to_nat(g3) <> (U32.to_nat(g4) <> Nil{})))),
          U32.to_nat(s0) <> (U32.to_nat(s1) <> (U32.to_nat(s2) <> (U32.to_nat(s3) <> (U32.to_nat(s4) <> Nil{})))))))
   : U32}:
  +ng0 = U32.to_nat(g0)
  +ng1 = U32.to_nat(g1)
  +ng2 = U32.to_nat(g2)
  +ng3 = U32.to_nat(g3)
  +ng4 = U32.to_nat(g4)
  +ns0 = U32.to_nat(s0)
  +ns1 = U32.to_nat(s1)
  +ns2 = U32.to_nat(s2)
  +ns3 = U32.to_nat(s3)
  +ns4 = U32.to_nat(s4)
  +hc = TB.u32_add5_cong(
          A.eq01(g0, s0), FA.FA.b01(Nat.is_eq(ng0, ns0)),
          A.eq01(s1, g0), FA.FA.b01(Nat.is_eq(ns1, ng0)),
          A.eq01(s2, g0), FA.FA.b01(Nat.is_eq(ns2, ng0)),
          A.eq01(s3, g0), FA.FA.b01(Nat.is_eq(ns3, ng0)),
          A.eq01(s4, g0), FA.FA.b01(Nat.is_eq(ns4, ng0)),
          TB.eq01_nat(g0, s0), TB.eq01_nat(s1, g0), TB.eq01_nat(s2, g0),
          TB.eq01_nat(s3, g0), TB.eq01_nat(s4, g0))
  +hgc = TB.u32_add5_cong(
           A.eq01(g0, s0), FA.FA.b01(Nat.is_eq(ng0, ns0)),
           U32.mul(A.eq01(g1, s1), A.eq01(g0, g1)), U32.mul(FA.FA.b01(Nat.is_eq(ng1, ns1)), FA.FA.b01(Nat.is_eq(ng0, ng1))),
           U32.mul(A.eq01(g2, s2), A.eq01(g0, g2)), U32.mul(FA.FA.b01(Nat.is_eq(ng2, ns2)), FA.FA.b01(Nat.is_eq(ng0, ng2))),
           U32.mul(A.eq01(g3, s3), A.eq01(g0, g3)), U32.mul(FA.FA.b01(Nat.is_eq(ng3, ns3)), FA.FA.b01(Nat.is_eq(ng0, ng3))),
           U32.mul(A.eq01(g4, s4), A.eq01(g0, g4)), U32.mul(FA.FA.b01(Nat.is_eq(ng4, ns4)), FA.FA.b01(Nat.is_eq(ng0, ng4))),
           TB.eq01_nat(g0, s0), TB.gc_term_eq01(g1, s1, g0, g1),
           TB.gc_term_eq01(g2, s2, g0, g2), TB.gc_term_eq01(g3, s3, g0, g3),
           TB.gc_term_eq01(g4, s4, g0, g4))
  Equal.trans(U32,
    TB.d_u32(A.eq01(g0, s0),
      U32.add(A.eq01(g0, s0), U32.add(A.eq01(s1, g0),
        U32.add(A.eq01(s2, g0), U32.add(A.eq01(s3, g0), A.eq01(s4, g0))))),
      U32.add(A.eq01(g0, s0), U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g0, g1)),
        U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g0, g2)),
          U32.add(U32.mul(A.eq01(g3, s3), A.eq01(g0, g3)),
                  U32.mul(A.eq01(g4, s4), A.eq01(g0, g4)))))),
      0),
    TB.d_expr(Nat.is_eq(ng0, ns0),
      U32.add(FA.FA.b01(Nat.is_eq(ng0, ns0)),
        U32.add(FA.FA.b01(Nat.is_eq(ns1, ng0)),
          U32.add(FA.FA.b01(Nat.is_eq(ns2, ng0)),
            U32.add(FA.FA.b01(Nat.is_eq(ns3, ng0)), FA.FA.b01(Nat.is_eq(ns4, ng0)))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng0, ns0)),
        U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng1, ns1)), FA.FA.b01(Nat.is_eq(ng0, ng1))),
          U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng2, ns2)), FA.FA.b01(Nat.is_eq(ng0, ng2))),
            U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng3, ns3)), FA.FA.b01(Nat.is_eq(ng0, ng3))),
                    U32.mul(FA.FA.b01(Nat.is_eq(ng4, ns4)), FA.FA.b01(Nat.is_eq(ng0, ng4))))))),
      0),
    TB.col_b3(TB.col_at(ng0, ns0,
      Feedback.non_green(ng0 <> (ng1 <> (ng2 <> (ng3 <> (ng4 <> Nil{})))),
                         ns0 <> (ns1 <> (ns2 <> (ns3 <> (ns4 <> Nil{}))))))),
    TB.d_u32_cong(
      A.eq01(g0, s0), FA.FA.b01(Nat.is_eq(ng0, ns0)),
      U32.add(A.eq01(g0, s0), U32.add(A.eq01(s1, g0),
        U32.add(A.eq01(s2, g0), U32.add(A.eq01(s3, g0), A.eq01(s4, g0))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng0, ns0)), U32.add(FA.FA.b01(Nat.is_eq(ns1, ng0)),
        U32.add(FA.FA.b01(Nat.is_eq(ns2, ng0)), U32.add(FA.FA.b01(Nat.is_eq(ns3, ng0)), FA.FA.b01(Nat.is_eq(ns4, ng0)))))),
      U32.add(A.eq01(g0, s0), U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g0, g1)),
        U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g0, g2)),
          U32.add(U32.mul(A.eq01(g3, s3), A.eq01(g0, g3)),
                  U32.mul(A.eq01(g4, s4), A.eq01(g0, g4)))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng0, ns0)),
        U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng1, ns1)), FA.FA.b01(Nat.is_eq(ng0, ng1))),
          U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng2, ns2)), FA.FA.b01(Nat.is_eq(ng0, ng2))),
            U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng3, ns3)), FA.FA.b01(Nat.is_eq(ng0, ng3))),
                    U32.mul(FA.FA.b01(Nat.is_eq(ng4, ns4)), FA.FA.b01(Nat.is_eq(ng0, ng4))))))),
      0, 0, TB.eq01_nat(g0, s0), hc, hgc, {==}),
    TB.d0_eq(ng0, ng1, ng2, ng3, ng4, ns0, ns1, ns2, ns3, ns4))

def TB.resp_d1_u32(+g0: U32, +g1: U32, +g2: U32, +g3: U32, +g4: U32,
    +s0: U32, +s1: U32, +s2: U32, +s3: U32, +s4: U32) ->
  {TB.d_u32(A.eq01(g1, s1),
     U32.add(A.eq01(g1, s1), U32.add(A.eq01(s0, g1),
       U32.add(A.eq01(s2, g1), U32.add(A.eq01(s3, g1), A.eq01(s4, g1))))),
     U32.add(A.eq01(g1, s1), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g1)),
       U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g1, g2)),
         U32.add(U32.mul(A.eq01(g3, s3), A.eq01(g1, g3)),
                 U32.mul(A.eq01(g4, s4), A.eq01(g1, g4)))))),
     U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g1)))
   == TB.col_b3(TB.col_at(U32.to_nat(g1), U32.to_nat(s1),
        TB.step_pool(U32.to_nat(g0), U32.to_nat(s0),
          Feedback.non_green(
            U32.to_nat(g0) <> (U32.to_nat(g1) <> (U32.to_nat(g2) <> (U32.to_nat(g3) <> (U32.to_nat(g4) <> Nil{})))),
            U32.to_nat(s0) <> (U32.to_nat(s1) <> (U32.to_nat(s2) <> (U32.to_nat(s3) <> (U32.to_nat(s4) <> Nil{}))))))))
   : U32}:
  +ng0 = U32.to_nat(g0)
  +ng1 = U32.to_nat(g1)
  +ng2 = U32.to_nat(g2)
  +ng3 = U32.to_nat(g3)
  +ng4 = U32.to_nat(g4)
  +ns0 = U32.to_nat(s0)
  +ns1 = U32.to_nat(s1)
  +ns2 = U32.to_nat(s2)
  +ns3 = U32.to_nat(s3)
  +ns4 = U32.to_nat(s4)
  +hc = TB.u32_add5_cong(
          A.eq01(g1, s1), FA.FA.b01(Nat.is_eq(ng1, ns1)),
          A.eq01(s0, g1), FA.FA.b01(Nat.is_eq(ns0, ng1)),
          A.eq01(s2, g1), FA.FA.b01(Nat.is_eq(ns2, ng1)),
          A.eq01(s3, g1), FA.FA.b01(Nat.is_eq(ns3, ng1)),
          A.eq01(s4, g1), FA.FA.b01(Nat.is_eq(ns4, ng1)),
          TB.eq01_nat(g1, s1), TB.eq01_nat(s0, g1), TB.eq01_nat(s2, g1),
          TB.eq01_nat(s3, g1), TB.eq01_nat(s4, g1))
  +hgc = TB.u32_add5_cong(
           A.eq01(g1, s1), FA.FA.b01(Nat.is_eq(ng1, ns1)),
           U32.mul(A.eq01(g0, s0), A.eq01(g0, g1)), U32.mul(FA.FA.b01(Nat.is_eq(ng0, ns0)), FA.FA.b01(Nat.is_eq(ng0, ng1))),
           U32.mul(A.eq01(g2, s2), A.eq01(g1, g2)), U32.mul(FA.FA.b01(Nat.is_eq(ng2, ns2)), FA.FA.b01(Nat.is_eq(ng1, ng2))),
           U32.mul(A.eq01(g3, s3), A.eq01(g1, g3)), U32.mul(FA.FA.b01(Nat.is_eq(ng3, ns3)), FA.FA.b01(Nat.is_eq(ng1, ng3))),
           U32.mul(A.eq01(g4, s4), A.eq01(g1, g4)), U32.mul(FA.FA.b01(Nat.is_eq(ng4, ns4)), FA.FA.b01(Nat.is_eq(ng1, ng4))),
           TB.eq01_nat(g1, s1), TB.gc_term_eq01(g0, s0, g0, g1),
           TB.gc_term_eq01(g2, s2, g1, g2), TB.gc_term_eq01(g3, s3, g1, g3),
           TB.gc_term_eq01(g4, s4, g1, g4))
  Equal.trans(U32,
    TB.d_u32(A.eq01(g1, s1),
      U32.add(A.eq01(g1, s1), U32.add(A.eq01(s0, g1),
        U32.add(A.eq01(s2, g1), U32.add(A.eq01(s3, g1), A.eq01(s4, g1))))),
      U32.add(A.eq01(g1, s1), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g1)),
        U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g1, g2)),
          U32.add(U32.mul(A.eq01(g3, s3), A.eq01(g1, g3)),
                  U32.mul(A.eq01(g4, s4), A.eq01(g1, g4)))))),
      U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g1))),
    TB.d_expr(Nat.is_eq(ng1, ns1),
      U32.add(FA.FA.b01(Nat.is_eq(ng1, ns1)),
        U32.add(FA.FA.b01(Nat.is_eq(ns0, ng1)),
          U32.add(FA.FA.b01(Nat.is_eq(ns2, ng1)),
            U32.add(FA.FA.b01(Nat.is_eq(ns3, ng1)), FA.FA.b01(Nat.is_eq(ns4, ng1)))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng1, ns1)),
        U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng0, ns0)), FA.FA.b01(Nat.is_eq(ng0, ng1))),
          U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng2, ns2)), FA.FA.b01(Nat.is_eq(ng1, ng2))),
            U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng3, ns3)), FA.FA.b01(Nat.is_eq(ng1, ng3))),
                    U32.mul(FA.FA.b01(Nat.is_eq(ng4, ns4)), FA.FA.b01(Nat.is_eq(ng1, ng4))))))),
      U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng0, ns0))), FA.FA.b01(Nat.is_eq(ng0, ng1)))),
    TB.col_b3(TB.col_at(ng1, ns1,
      TB.step_pool(ng0, ns0,
        Feedback.non_green(ng0 <> (ng1 <> (ng2 <> (ng3 <> (ng4 <> Nil{})))),
                           ns0 <> (ns1 <> (ns2 <> (ns3 <> (ns4 <> Nil{})))))))),
    TB.d_u32_cong(
      A.eq01(g1, s1), FA.FA.b01(Nat.is_eq(ng1, ns1)),
      U32.add(A.eq01(g1, s1), U32.add(A.eq01(s0, g1),
        U32.add(A.eq01(s2, g1), U32.add(A.eq01(s3, g1), A.eq01(s4, g1))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng1, ns1)), U32.add(FA.FA.b01(Nat.is_eq(ns0, ng1)),
        U32.add(FA.FA.b01(Nat.is_eq(ns2, ng1)), U32.add(FA.FA.b01(Nat.is_eq(ns3, ng1)), FA.FA.b01(Nat.is_eq(ns4, ng1)))))),
      U32.add(A.eq01(g1, s1), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g1)),
        U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g1, g2)),
          U32.add(U32.mul(A.eq01(g3, s3), A.eq01(g1, g3)),
                  U32.mul(A.eq01(g4, s4), A.eq01(g1, g4)))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng1, ns1)),
        U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng0, ns0)), FA.FA.b01(Nat.is_eq(ng0, ng1))),
          U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng2, ns2)), FA.FA.b01(Nat.is_eq(ng1, ng2))),
            U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng3, ns3)), FA.FA.b01(Nat.is_eq(ng1, ng3))),
                    U32.mul(FA.FA.b01(Nat.is_eq(ng4, ns4)), FA.FA.b01(Nat.is_eq(ng1, ng4))))))),
      U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g1)),
      U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng0, ns0))), FA.FA.b01(Nat.is_eq(ng0, ng1))),
      TB.eq01_nat(g1, s1), hc, hgc, TB.b_term_eq01(g0, s0, g0, g1)),
    TB.d1_eq(ng0, ng1, ng2, ng3, ng4, ns0, ns1, ns2, ns3, ns4))

def TB.resp_d2_u32(+g0: U32, +g1: U32, +g2: U32, +g3: U32, +g4: U32,
    +s0: U32, +s1: U32, +s2: U32, +s3: U32, +s4: U32) ->
  {TB.d_u32(A.eq01(g2, s2),
     U32.add(A.eq01(g2, s2), U32.add(A.eq01(s0, g2),
       U32.add(A.eq01(s1, g2), U32.add(A.eq01(s3, g2), A.eq01(s4, g2))))),
     U32.add(A.eq01(g2, s2), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g2)),
       U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g1, g2)),
         U32.add(U32.mul(A.eq01(g3, s3), A.eq01(g2, g3)),
                 U32.mul(A.eq01(g4, s4), A.eq01(g2, g4)))))),
     U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g2)),
             U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g2))))
   == TB.col_b3(TB.col_at(U32.to_nat(g2), U32.to_nat(s2),
        TB.step_pool(U32.to_nat(g1), U32.to_nat(s1),
          TB.step_pool(U32.to_nat(g0), U32.to_nat(s0),
            Feedback.non_green(
              U32.to_nat(g0) <> (U32.to_nat(g1) <> (U32.to_nat(g2) <> (U32.to_nat(g3) <> (U32.to_nat(g4) <> Nil{})))),
              U32.to_nat(s0) <> (U32.to_nat(s1) <> (U32.to_nat(s2) <> (U32.to_nat(s3) <> (U32.to_nat(s4) <> Nil{})))))))))
   : U32}:
  +ng0 = U32.to_nat(g0)
  +ng1 = U32.to_nat(g1)
  +ng2 = U32.to_nat(g2)
  +ng3 = U32.to_nat(g3)
  +ng4 = U32.to_nat(g4)
  +ns0 = U32.to_nat(s0)
  +ns1 = U32.to_nat(s1)
  +ns2 = U32.to_nat(s2)
  +ns3 = U32.to_nat(s3)
  +ns4 = U32.to_nat(s4)
  +hc = TB.u32_add5_cong(
          A.eq01(g2, s2), FA.FA.b01(Nat.is_eq(ng2, ns2)),
          A.eq01(s0, g2), FA.FA.b01(Nat.is_eq(ns0, ng2)),
          A.eq01(s1, g2), FA.FA.b01(Nat.is_eq(ns1, ng2)),
          A.eq01(s3, g2), FA.FA.b01(Nat.is_eq(ns3, ng2)),
          A.eq01(s4, g2), FA.FA.b01(Nat.is_eq(ns4, ng2)),
          TB.eq01_nat(g2, s2), TB.eq01_nat(s0, g2), TB.eq01_nat(s1, g2),
          TB.eq01_nat(s3, g2), TB.eq01_nat(s4, g2))
  +hgc = TB.u32_add5_cong(
           A.eq01(g2, s2), FA.FA.b01(Nat.is_eq(ng2, ns2)),
           U32.mul(A.eq01(g0, s0), A.eq01(g0, g2)), U32.mul(FA.FA.b01(Nat.is_eq(ng0, ns0)), FA.FA.b01(Nat.is_eq(ng0, ng2))),
           U32.mul(A.eq01(g1, s1), A.eq01(g1, g2)), U32.mul(FA.FA.b01(Nat.is_eq(ng1, ns1)), FA.FA.b01(Nat.is_eq(ng1, ng2))),
           U32.mul(A.eq01(g3, s3), A.eq01(g2, g3)), U32.mul(FA.FA.b01(Nat.is_eq(ng3, ns3)), FA.FA.b01(Nat.is_eq(ng2, ng3))),
           U32.mul(A.eq01(g4, s4), A.eq01(g2, g4)), U32.mul(FA.FA.b01(Nat.is_eq(ng4, ns4)), FA.FA.b01(Nat.is_eq(ng2, ng4))),
           TB.eq01_nat(g2, s2), TB.gc_term_eq01(g0, s0, g0, g2),
           TB.gc_term_eq01(g1, s1, g1, g2), TB.gc_term_eq01(g3, s3, g2, g3),
           TB.gc_term_eq01(g4, s4, g2, g4))
  +hb = TB.u32_add_cong(
          U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g2)),
          U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng0, ns0))), FA.FA.b01(Nat.is_eq(ng0, ng2))),
          U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g2)),
          U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng1, ns1))), FA.FA.b01(Nat.is_eq(ng1, ng2))),
          TB.b_term_eq01(g0, s0, g0, g2), TB.b_term_eq01(g1, s1, g1, g2))
  Equal.trans(U32,
    TB.d_u32(A.eq01(g2, s2),
      U32.add(A.eq01(g2, s2), U32.add(A.eq01(s0, g2),
        U32.add(A.eq01(s1, g2), U32.add(A.eq01(s3, g2), A.eq01(s4, g2))))),
      U32.add(A.eq01(g2, s2), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g2)),
        U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g1, g2)),
          U32.add(U32.mul(A.eq01(g3, s3), A.eq01(g2, g3)),
                  U32.mul(A.eq01(g4, s4), A.eq01(g2, g4)))))),
      U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g2)),
              U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g2)))),
    TB.d_expr(Nat.is_eq(ng2, ns2),
      U32.add(FA.FA.b01(Nat.is_eq(ng2, ns2)),
        U32.add(FA.FA.b01(Nat.is_eq(ns0, ng2)),
          U32.add(FA.FA.b01(Nat.is_eq(ns1, ng2)),
            U32.add(FA.FA.b01(Nat.is_eq(ns3, ng2)), FA.FA.b01(Nat.is_eq(ns4, ng2)))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng2, ns2)),
        U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng0, ns0)), FA.FA.b01(Nat.is_eq(ng0, ng2))),
          U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng1, ns1)), FA.FA.b01(Nat.is_eq(ng1, ng2))),
            U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng3, ns3)), FA.FA.b01(Nat.is_eq(ng2, ng3))),
                    U32.mul(FA.FA.b01(Nat.is_eq(ng4, ns4)), FA.FA.b01(Nat.is_eq(ng2, ng4))))))),
      U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng0, ns0))), FA.FA.b01(Nat.is_eq(ng0, ng2))),
              U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng1, ns1))), FA.FA.b01(Nat.is_eq(ng1, ng2))))),
    TB.col_b3(TB.col_at(ng2, ns2,
      TB.step_pool(ng1, ns1,
        TB.step_pool(ng0, ns0,
          Feedback.non_green(ng0 <> (ng1 <> (ng2 <> (ng3 <> (ng4 <> Nil{})))),
                             ns0 <> (ns1 <> (ns2 <> (ns3 <> (ns4 <> Nil{}))))))))),
    TB.d_u32_cong(
      A.eq01(g2, s2), FA.FA.b01(Nat.is_eq(ng2, ns2)),
      U32.add(A.eq01(g2, s2), U32.add(A.eq01(s0, g2),
        U32.add(A.eq01(s1, g2), U32.add(A.eq01(s3, g2), A.eq01(s4, g2))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng2, ns2)), U32.add(FA.FA.b01(Nat.is_eq(ns0, ng2)),
        U32.add(FA.FA.b01(Nat.is_eq(ns1, ng2)), U32.add(FA.FA.b01(Nat.is_eq(ns3, ng2)), FA.FA.b01(Nat.is_eq(ns4, ng2)))))),
      U32.add(A.eq01(g2, s2), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g2)),
        U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g1, g2)),
          U32.add(U32.mul(A.eq01(g3, s3), A.eq01(g2, g3)),
                  U32.mul(A.eq01(g4, s4), A.eq01(g2, g4)))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng2, ns2)),
        U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng0, ns0)), FA.FA.b01(Nat.is_eq(ng0, ng2))),
          U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng1, ns1)), FA.FA.b01(Nat.is_eq(ng1, ng2))),
            U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng3, ns3)), FA.FA.b01(Nat.is_eq(ng2, ng3))),
                    U32.mul(FA.FA.b01(Nat.is_eq(ng4, ns4)), FA.FA.b01(Nat.is_eq(ng2, ng4))))))),
      U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g2)),
              U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g2))),
      U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng0, ns0))), FA.FA.b01(Nat.is_eq(ng0, ng2))),
              U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng1, ns1))), FA.FA.b01(Nat.is_eq(ng1, ng2)))),
      TB.eq01_nat(g2, s2), hc, hgc, hb),
    TB.d2_eq(ng0, ng1, ng2, ng3, ng4, ns0, ns1, ns2, ns3, ns4))

def TB.resp_d3_u32(+g0: U32, +g1: U32, +g2: U32, +g3: U32, +g4: U32,
    +s0: U32, +s1: U32, +s2: U32, +s3: U32, +s4: U32) ->
  {TB.d_u32(A.eq01(g3, s3),
     U32.add(A.eq01(g3, s3), U32.add(A.eq01(s0, g3),
       U32.add(A.eq01(s1, g3), U32.add(A.eq01(s2, g3), A.eq01(s4, g3))))),
     U32.add(A.eq01(g3, s3), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g3)),
       U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g1, g3)),
         U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g2, g3)),
                 U32.mul(A.eq01(g4, s4), A.eq01(g3, g4)))))),
     U32.add(
       U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g3)),
               U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g3))),
       U32.mul(U32.sub(1, A.eq01(g2, s2)), A.eq01(g2, g3))))
   == TB.col_b3(TB.col_at(U32.to_nat(g3), U32.to_nat(s3),
        TB.step_pool(U32.to_nat(g2), U32.to_nat(s2),
          TB.step_pool(U32.to_nat(g1), U32.to_nat(s1),
            TB.step_pool(U32.to_nat(g0), U32.to_nat(s0),
              Feedback.non_green(
                U32.to_nat(g0) <> (U32.to_nat(g1) <> (U32.to_nat(g2) <> (U32.to_nat(g3) <> (U32.to_nat(g4) <> Nil{})))),
                U32.to_nat(s0) <> (U32.to_nat(s1) <> (U32.to_nat(s2) <> (U32.to_nat(s3) <> (U32.to_nat(s4) <> Nil{}))))))))))
   : U32}:
  +ng0 = U32.to_nat(g0)
  +ng1 = U32.to_nat(g1)
  +ng2 = U32.to_nat(g2)
  +ng3 = U32.to_nat(g3)
  +ng4 = U32.to_nat(g4)
  +ns0 = U32.to_nat(s0)
  +ns1 = U32.to_nat(s1)
  +ns2 = U32.to_nat(s2)
  +ns3 = U32.to_nat(s3)
  +ns4 = U32.to_nat(s4)
  +hc = TB.u32_add5_cong(
          A.eq01(g3, s3), FA.FA.b01(Nat.is_eq(ng3, ns3)),
          A.eq01(s0, g3), FA.FA.b01(Nat.is_eq(ns0, ng3)),
          A.eq01(s1, g3), FA.FA.b01(Nat.is_eq(ns1, ng3)),
          A.eq01(s2, g3), FA.FA.b01(Nat.is_eq(ns2, ng3)),
          A.eq01(s4, g3), FA.FA.b01(Nat.is_eq(ns4, ng3)),
          TB.eq01_nat(g3, s3), TB.eq01_nat(s0, g3), TB.eq01_nat(s1, g3),
          TB.eq01_nat(s2, g3), TB.eq01_nat(s4, g3))
  +hgc = TB.u32_add5_cong(
           A.eq01(g3, s3), FA.FA.b01(Nat.is_eq(ng3, ns3)),
           U32.mul(A.eq01(g0, s0), A.eq01(g0, g3)), U32.mul(FA.FA.b01(Nat.is_eq(ng0, ns0)), FA.FA.b01(Nat.is_eq(ng0, ng3))),
           U32.mul(A.eq01(g1, s1), A.eq01(g1, g3)), U32.mul(FA.FA.b01(Nat.is_eq(ng1, ns1)), FA.FA.b01(Nat.is_eq(ng1, ng3))),
           U32.mul(A.eq01(g2, s2), A.eq01(g2, g3)), U32.mul(FA.FA.b01(Nat.is_eq(ng2, ns2)), FA.FA.b01(Nat.is_eq(ng2, ng3))),
           U32.mul(A.eq01(g4, s4), A.eq01(g3, g4)), U32.mul(FA.FA.b01(Nat.is_eq(ng4, ns4)), FA.FA.b01(Nat.is_eq(ng3, ng4))),
           TB.eq01_nat(g3, s3), TB.gc_term_eq01(g0, s0, g0, g3),
           TB.gc_term_eq01(g1, s1, g1, g3), TB.gc_term_eq01(g2, s2, g2, g3),
           TB.gc_term_eq01(g4, s4, g3, g4))
  +hb01 = TB.u32_add_cong(
            U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g3)),
            U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng0, ns0))), FA.FA.b01(Nat.is_eq(ng0, ng3))),
            U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g3)),
            U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng1, ns1))), FA.FA.b01(Nat.is_eq(ng1, ng3))),
            TB.b_term_eq01(g0, s0, g0, g3), TB.b_term_eq01(g1, s1, g1, g3))
  +hb = TB.u32_add_cong(
          U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g3)),
                  U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g3))),
          U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng0, ns0))), FA.FA.b01(Nat.is_eq(ng0, ng3))),
                  U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng1, ns1))), FA.FA.b01(Nat.is_eq(ng1, ng3)))),
          U32.mul(U32.sub(1, A.eq01(g2, s2)), A.eq01(g2, g3)),
          U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng2, ns2))), FA.FA.b01(Nat.is_eq(ng2, ng3))),
          hb01, TB.b_term_eq01(g2, s2, g2, g3))
  Equal.trans(U32,
    TB.d_u32(A.eq01(g3, s3),
      U32.add(A.eq01(g3, s3), U32.add(A.eq01(s0, g3),
        U32.add(A.eq01(s1, g3), U32.add(A.eq01(s2, g3), A.eq01(s4, g3))))),
      U32.add(A.eq01(g3, s3), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g3)),
        U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g1, g3)),
          U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g2, g3)),
                  U32.mul(A.eq01(g4, s4), A.eq01(g3, g4)))))),
      U32.add(
        U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g3)),
                U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g3))),
        U32.mul(U32.sub(1, A.eq01(g2, s2)), A.eq01(g2, g3)))),
    TB.d_expr(Nat.is_eq(ng3, ns3),
      U32.add(FA.FA.b01(Nat.is_eq(ng3, ns3)),
        U32.add(FA.FA.b01(Nat.is_eq(ns0, ng3)),
          U32.add(FA.FA.b01(Nat.is_eq(ns1, ng3)),
            U32.add(FA.FA.b01(Nat.is_eq(ns2, ng3)), FA.FA.b01(Nat.is_eq(ns4, ng3)))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng3, ns3)),
        U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng0, ns0)), FA.FA.b01(Nat.is_eq(ng0, ng3))),
          U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng1, ns1)), FA.FA.b01(Nat.is_eq(ng1, ng3))),
            U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng2, ns2)), FA.FA.b01(Nat.is_eq(ng2, ng3))),
                    U32.mul(FA.FA.b01(Nat.is_eq(ng4, ns4)), FA.FA.b01(Nat.is_eq(ng3, ng4))))))),
      U32.add(
        U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng0, ns0))), FA.FA.b01(Nat.is_eq(ng0, ng3))),
                U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng1, ns1))), FA.FA.b01(Nat.is_eq(ng1, ng3)))),
        U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng2, ns2))), FA.FA.b01(Nat.is_eq(ng2, ng3))))),
    TB.col_b3(TB.col_at(ng3, ns3,
      TB.step_pool(ng2, ns2,
        TB.step_pool(ng1, ns1,
          TB.step_pool(ng0, ns0,
            Feedback.non_green(ng0 <> (ng1 <> (ng2 <> (ng3 <> (ng4 <> Nil{})))),
                               ns0 <> (ns1 <> (ns2 <> (ns3 <> (ns4 <> Nil{})))))))))),
    TB.d_u32_cong(
      A.eq01(g3, s3), FA.FA.b01(Nat.is_eq(ng3, ns3)),
      U32.add(A.eq01(g3, s3), U32.add(A.eq01(s0, g3),
        U32.add(A.eq01(s1, g3), U32.add(A.eq01(s2, g3), A.eq01(s4, g3))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng3, ns3)), U32.add(FA.FA.b01(Nat.is_eq(ns0, ng3)),
        U32.add(FA.FA.b01(Nat.is_eq(ns1, ng3)), U32.add(FA.FA.b01(Nat.is_eq(ns2, ng3)), FA.FA.b01(Nat.is_eq(ns4, ng3)))))),
      U32.add(A.eq01(g3, s3), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g3)),
        U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g1, g3)),
          U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g2, g3)),
                  U32.mul(A.eq01(g4, s4), A.eq01(g3, g4)))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng3, ns3)),
        U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng0, ns0)), FA.FA.b01(Nat.is_eq(ng0, ng3))),
          U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng1, ns1)), FA.FA.b01(Nat.is_eq(ng1, ng3))),
            U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng2, ns2)), FA.FA.b01(Nat.is_eq(ng2, ng3))),
                    U32.mul(FA.FA.b01(Nat.is_eq(ng4, ns4)), FA.FA.b01(Nat.is_eq(ng3, ng4))))))),
      U32.add(
        U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g3)),
                U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g3))),
        U32.mul(U32.sub(1, A.eq01(g2, s2)), A.eq01(g2, g3))),
      U32.add(
        U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng0, ns0))), FA.FA.b01(Nat.is_eq(ng0, ng3))),
                U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng1, ns1))), FA.FA.b01(Nat.is_eq(ng1, ng3)))),
        U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng2, ns2))), FA.FA.b01(Nat.is_eq(ng2, ng3)))),
      TB.eq01_nat(g3, s3), hc, hgc, hb),
    TB.d3_eq(ng0, ng1, ng2, ng3, ng4, ns0, ns1, ns2, ns3, ns4))

def TB.resp_d4_u32(+g0: U32, +g1: U32, +g2: U32, +g3: U32, +g4: U32,
    +s0: U32, +s1: U32, +s2: U32, +s3: U32, +s4: U32) ->
  {TB.d_u32(A.eq01(g4, s4),
     U32.add(A.eq01(g4, s4), U32.add(A.eq01(s0, g4),
       U32.add(A.eq01(s1, g4), U32.add(A.eq01(s2, g4), A.eq01(s3, g4))))),
     U32.add(A.eq01(g4, s4), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g4)),
       U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g1, g4)),
         U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g2, g4)),
                 U32.mul(A.eq01(g3, s3), A.eq01(g3, g4)))))),
     U32.add(
       U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g4)),
               U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g4))),
       U32.add(U32.mul(U32.sub(1, A.eq01(g2, s2)), A.eq01(g2, g4)),
               U32.mul(U32.sub(1, A.eq01(g3, s3)), A.eq01(g3, g4)))))
   == TB.col_b3(TB.col_at(U32.to_nat(g4), U32.to_nat(s4),
        TB.step_pool(U32.to_nat(g3), U32.to_nat(s3),
          TB.step_pool(U32.to_nat(g2), U32.to_nat(s2),
            TB.step_pool(U32.to_nat(g1), U32.to_nat(s1),
              TB.step_pool(U32.to_nat(g0), U32.to_nat(s0),
                Feedback.non_green(
                  U32.to_nat(g0) <> (U32.to_nat(g1) <> (U32.to_nat(g2) <> (U32.to_nat(g3) <> (U32.to_nat(g4) <> Nil{})))),
                  U32.to_nat(s0) <> (U32.to_nat(s1) <> (U32.to_nat(s2) <> (U32.to_nat(s3) <> (U32.to_nat(s4) <> Nil{})))))))))))
   : U32}:
  +ng0 = U32.to_nat(g0)
  +ng1 = U32.to_nat(g1)
  +ng2 = U32.to_nat(g2)
  +ng3 = U32.to_nat(g3)
  +ng4 = U32.to_nat(g4)
  +ns0 = U32.to_nat(s0)
  +ns1 = U32.to_nat(s1)
  +ns2 = U32.to_nat(s2)
  +ns3 = U32.to_nat(s3)
  +ns4 = U32.to_nat(s4)
  +hc = TB.u32_add5_cong(
          A.eq01(g4, s4), FA.FA.b01(Nat.is_eq(ng4, ns4)),
          A.eq01(s0, g4), FA.FA.b01(Nat.is_eq(ns0, ng4)),
          A.eq01(s1, g4), FA.FA.b01(Nat.is_eq(ns1, ng4)),
          A.eq01(s2, g4), FA.FA.b01(Nat.is_eq(ns2, ng4)),
          A.eq01(s3, g4), FA.FA.b01(Nat.is_eq(ns3, ng4)),
          TB.eq01_nat(g4, s4), TB.eq01_nat(s0, g4), TB.eq01_nat(s1, g4),
          TB.eq01_nat(s2, g4), TB.eq01_nat(s3, g4))
  +hgc = TB.u32_add5_cong(
           A.eq01(g4, s4), FA.FA.b01(Nat.is_eq(ng4, ns4)),
           U32.mul(A.eq01(g0, s0), A.eq01(g0, g4)), U32.mul(FA.FA.b01(Nat.is_eq(ng0, ns0)), FA.FA.b01(Nat.is_eq(ng0, ng4))),
           U32.mul(A.eq01(g1, s1), A.eq01(g1, g4)), U32.mul(FA.FA.b01(Nat.is_eq(ng1, ns1)), FA.FA.b01(Nat.is_eq(ng1, ng4))),
           U32.mul(A.eq01(g2, s2), A.eq01(g2, g4)), U32.mul(FA.FA.b01(Nat.is_eq(ng2, ns2)), FA.FA.b01(Nat.is_eq(ng2, ng4))),
           U32.mul(A.eq01(g3, s3), A.eq01(g3, g4)), U32.mul(FA.FA.b01(Nat.is_eq(ng3, ns3)), FA.FA.b01(Nat.is_eq(ng3, ng4))),
           TB.eq01_nat(g4, s4), TB.gc_term_eq01(g0, s0, g0, g4),
           TB.gc_term_eq01(g1, s1, g1, g4), TB.gc_term_eq01(g2, s2, g2, g4),
           TB.gc_term_eq01(g3, s3, g3, g4))
  +hb01 = TB.u32_add_cong(
            U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g4)),
            U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng0, ns0))), FA.FA.b01(Nat.is_eq(ng0, ng4))),
            U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g4)),
            U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng1, ns1))), FA.FA.b01(Nat.is_eq(ng1, ng4))),
            TB.b_term_eq01(g0, s0, g0, g4), TB.b_term_eq01(g1, s1, g1, g4))
  +hb23 = TB.u32_add_cong(
            U32.mul(U32.sub(1, A.eq01(g2, s2)), A.eq01(g2, g4)),
            U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng2, ns2))), FA.FA.b01(Nat.is_eq(ng2, ng4))),
            U32.mul(U32.sub(1, A.eq01(g3, s3)), A.eq01(g3, g4)),
            U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng3, ns3))), FA.FA.b01(Nat.is_eq(ng3, ng4))),
            TB.b_term_eq01(g2, s2, g2, g4), TB.b_term_eq01(g3, s3, g3, g4))
  +hb = TB.u32_add_cong(
          U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g4)),
                  U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g4))),
          U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng0, ns0))), FA.FA.b01(Nat.is_eq(ng0, ng4))),
                  U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng1, ns1))), FA.FA.b01(Nat.is_eq(ng1, ng4)))),
          U32.add(U32.mul(U32.sub(1, A.eq01(g2, s2)), A.eq01(g2, g4)),
                  U32.mul(U32.sub(1, A.eq01(g3, s3)), A.eq01(g3, g4))),
          U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng2, ns2))), FA.FA.b01(Nat.is_eq(ng2, ng4))),
                  U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng3, ns3))), FA.FA.b01(Nat.is_eq(ng3, ng4)))),
          hb01, hb23)
  Equal.trans(U32,
    TB.d_u32(A.eq01(g4, s4),
      U32.add(A.eq01(g4, s4), U32.add(A.eq01(s0, g4),
        U32.add(A.eq01(s1, g4), U32.add(A.eq01(s2, g4), A.eq01(s3, g4))))),
      U32.add(A.eq01(g4, s4), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g4)),
        U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g1, g4)),
          U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g2, g4)),
                  U32.mul(A.eq01(g3, s3), A.eq01(g3, g4)))))),
      U32.add(
        U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g4)),
                U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g4))),
        U32.add(U32.mul(U32.sub(1, A.eq01(g2, s2)), A.eq01(g2, g4)),
                U32.mul(U32.sub(1, A.eq01(g3, s3)), A.eq01(g3, g4))))),
    TB.d_expr(Nat.is_eq(ng4, ns4),
      U32.add(FA.FA.b01(Nat.is_eq(ng4, ns4)),
        U32.add(FA.FA.b01(Nat.is_eq(ns0, ng4)),
          U32.add(FA.FA.b01(Nat.is_eq(ns1, ng4)),
            U32.add(FA.FA.b01(Nat.is_eq(ns2, ng4)), FA.FA.b01(Nat.is_eq(ns3, ng4)))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng4, ns4)),
        U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng0, ns0)), FA.FA.b01(Nat.is_eq(ng0, ng4))),
          U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng1, ns1)), FA.FA.b01(Nat.is_eq(ng1, ng4))),
            U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng2, ns2)), FA.FA.b01(Nat.is_eq(ng2, ng4))),
                    U32.mul(FA.FA.b01(Nat.is_eq(ng3, ns3)), FA.FA.b01(Nat.is_eq(ng3, ng4))))))),
      U32.add(
        U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng0, ns0))), FA.FA.b01(Nat.is_eq(ng0, ng4))),
                U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng1, ns1))), FA.FA.b01(Nat.is_eq(ng1, ng4)))),
        U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng2, ns2))), FA.FA.b01(Nat.is_eq(ng2, ng4))),
                U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng3, ns3))), FA.FA.b01(Nat.is_eq(ng3, ng4)))))),
    TB.col_b3(TB.col_at(ng4, ns4,
      TB.step_pool(ng3, ns3,
        TB.step_pool(ng2, ns2,
          TB.step_pool(ng1, ns1,
            TB.step_pool(ng0, ns0,
              Feedback.non_green(ng0 <> (ng1 <> (ng2 <> (ng3 <> (ng4 <> Nil{})))),
                                 ns0 <> (ns1 <> (ns2 <> (ns3 <> (ns4 <> Nil{}))))))))))),
    TB.d_u32_cong(
      A.eq01(g4, s4), FA.FA.b01(Nat.is_eq(ng4, ns4)),
      U32.add(A.eq01(g4, s4), U32.add(A.eq01(s0, g4),
        U32.add(A.eq01(s1, g4), U32.add(A.eq01(s2, g4), A.eq01(s3, g4))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng4, ns4)), U32.add(FA.FA.b01(Nat.is_eq(ns0, ng4)),
        U32.add(FA.FA.b01(Nat.is_eq(ns1, ng4)), U32.add(FA.FA.b01(Nat.is_eq(ns2, ng4)), FA.FA.b01(Nat.is_eq(ns3, ng4)))))),
      U32.add(A.eq01(g4, s4), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g4)),
        U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g1, g4)),
          U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g2, g4)),
                  U32.mul(A.eq01(g3, s3), A.eq01(g3, g4)))))),
      U32.add(FA.FA.b01(Nat.is_eq(ng4, ns4)),
        U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng0, ns0)), FA.FA.b01(Nat.is_eq(ng0, ng4))),
          U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng1, ns1)), FA.FA.b01(Nat.is_eq(ng1, ng4))),
            U32.add(U32.mul(FA.FA.b01(Nat.is_eq(ng2, ns2)), FA.FA.b01(Nat.is_eq(ng2, ng4))),
                    U32.mul(FA.FA.b01(Nat.is_eq(ng3, ns3)), FA.FA.b01(Nat.is_eq(ng3, ng4))))))),
      U32.add(
        U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g4)),
                U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g4))),
        U32.add(U32.mul(U32.sub(1, A.eq01(g2, s2)), A.eq01(g2, g4)),
                U32.mul(U32.sub(1, A.eq01(g3, s3)), A.eq01(g3, g4)))),
      U32.add(
        U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng0, ns0))), FA.FA.b01(Nat.is_eq(ng0, ng4))),
                U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng1, ns1))), FA.FA.b01(Nat.is_eq(ng1, ng4)))),
        U32.add(U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng2, ns2))), FA.FA.b01(Nat.is_eq(ng2, ng4))),
                U32.mul(U32.sub(1, FA.FA.b01(Nat.is_eq(ng3, ns3))), FA.FA.b01(Nat.is_eq(ng3, ng4))))),
      TB.eq01_nat(g4, s4), hc, hgc, hb),
    TB.d4_eq(ng0, ng1, ng2, ng3, ng4, ns0, ns1, ns2, ns3, ns4))

# `resp` applied to two packed words with its per-row same-letter bits computed
# directly from `gp`.
def TB.resp_words(+gp: U32, +sp: U32) -> U32:
  T.resp(
    A.eq01(T.fld(gp, 20n), T.fld(gp, 15n)),
    A.eq01(T.fld(gp, 20n), T.fld(gp, 10n)),
    A.eq01(T.fld(gp, 20n), T.fld(gp, 5n)),
    A.eq01(T.fld(gp, 20n), T.fld(gp, 0n)),
    A.eq01(T.fld(gp, 15n), T.fld(gp, 10n)),
    A.eq01(T.fld(gp, 15n), T.fld(gp, 5n)),
    A.eq01(T.fld(gp, 15n), T.fld(gp, 0n)),
    A.eq01(T.fld(gp, 10n), T.fld(gp, 5n)),
    A.eq01(T.fld(gp, 10n), T.fld(gp, 0n)),
    A.eq01(T.fld(gp, 5n), T.fld(gp, 0n)),
    gp, sp)

def TB.unpack_nat(+p: U32) -> +List<Nat>:
  U32.to_nat(T.fld(p, 20n))
  <> (U32.to_nat(T.fld(p, 15n))
  <> (U32.to_nat(T.fld(p, 10n))
  <> (U32.to_nat(T.fld(p, 5n))
  <> (U32.to_nat(T.fld(p, 0n)) <> Nil{}))))

def TB.resp_words_eq(+gp: U32, +sp: U32) ->
  {TB.resp_words(gp, sp)
   == TB.encode_b3_list(Feedback.feedback(TB.unpack_nat(gp), TB.unpack_nat(sp)))
   : U32}:
  +g0 = T.fld(gp, 20n)
  +g1 = T.fld(gp, 15n)
  +g2 = T.fld(gp, 10n)
  +g3 = T.fld(gp, 5n)
  +g4 = T.fld(gp, 0n)
  +s0 = T.fld(sp, 20n)
  +s1 = T.fld(sp, 15n)
  +s2 = T.fld(sp, 10n)
  +s3 = T.fld(sp, 5n)
  +s4 = T.fld(sp, 0n)
  +ng0 = U32.to_nat(g0)
  +ng1 = U32.to_nat(g1)
  +ng2 = U32.to_nat(g2)
  +ng3 = U32.to_nat(g3)
  +ng4 = U32.to_nat(g4)
  +ns0 = U32.to_nat(s0)
  +ns1 = U32.to_nat(s1)
  +ns2 = U32.to_nat(s2)
  +ns3 = U32.to_nat(s3)
  +ns4 = U32.to_nat(s4)
  +gw : +List<Nat> = TB.unpack_nat(gp)
  +sw : +List<Nat> = TB.unpack_nat(sp)
  +p0 : +List<Nat> = Feedback.non_green(gw, sw)
  +p1 : +List<Nat> = TB.step_pool(ng0, ns0, p0)
  +p2 : +List<Nat> = TB.step_pool(ng1, ns1, p1)
  +p3 : +List<Nat> = TB.step_pool(ng2, ns2, p2)
  +p4 : +List<Nat> = TB.step_pool(ng3, ns3, p3)
  +c0 = TB.col_at(ng0, ns0, p0)
  +c1 = TB.col_at(ng1, ns1, p1)
  +c2 = TB.col_at(ng2, ns2, p2)
  +c3 = TB.col_at(ng3, ns3, p3)
  +c4 = TB.col_at(ng4, ns4, p4)
  +e_comb : {TB.resp_words(gp, sp) == TB.encode_b3(c0, c1, c2, c3, c4) : U32} =
    TB.resp_combine_cong(
      TB.d_u32(A.eq01(g0, s0),
        U32.add(A.eq01(g0, s0), U32.add(A.eq01(s1, g0),
          U32.add(A.eq01(s2, g0), U32.add(A.eq01(s3, g0), A.eq01(s4, g0))))),
        U32.add(A.eq01(g0, s0), U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g0, g1)),
          U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g0, g2)),
            U32.add(U32.mul(A.eq01(g3, s3), A.eq01(g0, g3)),
                    U32.mul(A.eq01(g4, s4), A.eq01(g0, g4)))))),
        0),
      TB.col_b3(c0),
      TB.d_u32(A.eq01(g1, s1),
        U32.add(A.eq01(g1, s1), U32.add(A.eq01(s0, g1),
          U32.add(A.eq01(s2, g1), U32.add(A.eq01(s3, g1), A.eq01(s4, g1))))),
        U32.add(A.eq01(g1, s1), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g1)),
          U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g1, g2)),
            U32.add(U32.mul(A.eq01(g3, s3), A.eq01(g1, g3)),
                    U32.mul(A.eq01(g4, s4), A.eq01(g1, g4)))))),
        U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g1))),
      TB.col_b3(c1),
      TB.d_u32(A.eq01(g2, s2),
        U32.add(A.eq01(g2, s2), U32.add(A.eq01(s0, g2),
          U32.add(A.eq01(s1, g2), U32.add(A.eq01(s3, g2), A.eq01(s4, g2))))),
        U32.add(A.eq01(g2, s2), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g2)),
          U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g1, g2)),
            U32.add(U32.mul(A.eq01(g3, s3), A.eq01(g2, g3)),
                    U32.mul(A.eq01(g4, s4), A.eq01(g2, g4)))))),
        U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g2)),
                U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g2)))),
      TB.col_b3(c2),
      TB.d_u32(A.eq01(g3, s3),
        U32.add(A.eq01(g3, s3), U32.add(A.eq01(s0, g3),
          U32.add(A.eq01(s1, g3), U32.add(A.eq01(s2, g3), A.eq01(s4, g3))))),
        U32.add(A.eq01(g3, s3), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g3)),
          U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g1, g3)),
            U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g2, g3)),
                    U32.mul(A.eq01(g4, s4), A.eq01(g3, g4)))))),
        U32.add(
          U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g3)),
                  U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g3))),
          U32.mul(U32.sub(1, A.eq01(g2, s2)), A.eq01(g2, g3)))),
      TB.col_b3(c3),
      TB.d_u32(A.eq01(g4, s4),
        U32.add(A.eq01(g4, s4), U32.add(A.eq01(s0, g4),
          U32.add(A.eq01(s1, g4), U32.add(A.eq01(s2, g4), A.eq01(s3, g4))))),
        U32.add(A.eq01(g4, s4), U32.add(U32.mul(A.eq01(g0, s0), A.eq01(g0, g4)),
          U32.add(U32.mul(A.eq01(g1, s1), A.eq01(g1, g4)),
            U32.add(U32.mul(A.eq01(g2, s2), A.eq01(g2, g4)),
                    U32.mul(A.eq01(g3, s3), A.eq01(g3, g4)))))),
        U32.add(
          U32.add(U32.mul(U32.sub(1, A.eq01(g0, s0)), A.eq01(g0, g4)),
                  U32.mul(U32.sub(1, A.eq01(g1, s1)), A.eq01(g1, g4))),
          U32.add(U32.mul(U32.sub(1, A.eq01(g2, s2)), A.eq01(g2, g4)),
                  U32.mul(U32.sub(1, A.eq01(g3, s3)), A.eq01(g3, g4))))),
      TB.col_b3(c4),
      TB.resp_d0_u32(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
      TB.resp_d1_u32(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
      TB.resp_d2_u32(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
      TB.resp_d3_u32(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
      TB.resp_d4_u32(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4))
  Equal.trans(U32,
    TB.resp_words(gp, sp),
    TB.encode_b3(c0, c1, c2, c3, c4),
    TB.encode_b3_list(Feedback.feedback(gw, sw)),
    e_comb,
    Equal.cong(+List<Feedback.Color>, U32, fb => TB.encode_b3_list(fb),
      c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))),
      Feedback.feedback(gw, sw),
      Equal.sym(+List<Feedback.Color>,
        Feedback.feedback(gw, sw),
        c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))),
        TB.feedback_5(ng0, ng1, ng2, ng3, ng4, ns0, ns1, ns2, ns3, ns4))))

def TB.list5_cong(+a0: Nat, +b0: Nat, +a1: Nat, +b1: Nat, +a2: Nat, +b2: Nat,
    +a3: Nat, +b3: Nat, +a4: Nat, +b4: Nat,
    +e0: {a0 == b0 : Nat}, +e1: {a1 == b1 : Nat}, +e2: {a2 == b2 : Nat},
    +e3: {a3 == b3 : Nat}, +e4: {a4 == b4 : Nat}) ->
  {a0 <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{}))))
   == b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{})))) : +List<Nat>}:
  %Equal.sym(Nat, a0, b0, e0) : {_ <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{})))) == b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{})))) : +List<Nat>}
  %Equal.sym(Nat, a1, b1, e1) : {b0 <> (_ <> (a2 <> (a3 <> (a4 <> Nil{})))) == b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{})))) : +List<Nat>}
  %Equal.sym(Nat, a2, b2, e2) : {b0 <> (b1 <> (_ <> (a3 <> (a4 <> Nil{})))) == b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{})))) : +List<Nat>}
  %Equal.sym(Nat, a3, b3, e3) : {b0 <> (b1 <> (b2 <> (_ <> (a4 <> Nil{})))) == b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{})))) : +List<Nat>}
  %Equal.sym(Nat, a4, b4, e4) : {b0 <> (b1 <> (b2 <> (b3 <> (_ <> Nil{})))) == b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{})))) : +List<Nat>}
  {==}

def TB.unpack_nat_pack5(+l0: U32, +l1: U32, +l2: U32, +l3: U32, +l4: U32,
    +h0: {U32.is_lt(l0, 32) == True{} : Bool},
    +h1: {U32.is_lt(l1, 32) == True{} : Bool},
    +h2: {U32.is_lt(l2, 32) == True{} : Bool},
    +h3: {U32.is_lt(l3, 32) == True{} : Bool},
    +h4: {U32.is_lt(l4, 32) == True{} : Bool}) ->
  {TB.unpack_nat(T.pack5(l0, l1, l2, l3, l4))
   == U32.to_nat(l0) <> (U32.to_nat(l1) <> (U32.to_nat(l2) <> (U32.to_nat(l3) <> (U32.to_nat(l4) <> Nil{}))))
   : +List<Nat>}:
  +p = T.pack5(l0, l1, l2, l3, l4)
  TB.list5_cong(
    U32.to_nat(T.fld(p, 20n)), U32.to_nat(l0),
    U32.to_nat(T.fld(p, 15n)), U32.to_nat(l1),
    U32.to_nat(T.fld(p, 10n)), U32.to_nat(l2),
    U32.to_nat(T.fld(p, 5n)), U32.to_nat(l3),
    U32.to_nat(T.fld(p, 0n)), U32.to_nat(l4),
    Equal.cong(U32, Nat, u => U32.to_nat(u), T.fld(p, 20n), l0, TB.fld_pack5_0(l0, l1, l2, l3, l4, h0, h1, h2, h3, h4)),
    Equal.cong(U32, Nat, u => U32.to_nat(u), T.fld(p, 15n), l1, TB.fld_pack5_1(l0, l1, l2, l3, l4, h0, h1, h2, h3, h4)),
    Equal.cong(U32, Nat, u => U32.to_nat(u), T.fld(p, 10n), l2, TB.fld_pack5_2(l0, l1, l2, l3, l4, h0, h1, h2, h3, h4)),
    Equal.cong(U32, Nat, u => U32.to_nat(u), T.fld(p, 5n), l3, TB.fld_pack5_3(l0, l1, l2, l3, l4, h0, h1, h2, h3, h4)),
    Equal.cong(U32, Nat, u => U32.to_nat(u), T.fld(p, 0n), l4, TB.fld_pack5_4(l0, l1, l2, l3, l4, h0, h1, h2, h3, h4)))

def TB.resp_pack5(+g0: U32, +g1: U32, +g2: U32, +g3: U32, +g4: U32,
    +s0: U32, +s1: U32, +s2: U32, +s3: U32, +s4: U32,
    +hg0: {U32.is_lt(g0, 32) == True{} : Bool},
    +hg1: {U32.is_lt(g1, 32) == True{} : Bool},
    +hg2: {U32.is_lt(g2, 32) == True{} : Bool},
    +hg3: {U32.is_lt(g3, 32) == True{} : Bool},
    +hg4: {U32.is_lt(g4, 32) == True{} : Bool},
    +hs0: {U32.is_lt(s0, 32) == True{} : Bool},
    +hs1: {U32.is_lt(s1, 32) == True{} : Bool},
    +hs2: {U32.is_lt(s2, 32) == True{} : Bool},
    +hs3: {U32.is_lt(s3, 32) == True{} : Bool},
    +hs4: {U32.is_lt(s4, 32) == True{} : Bool}) ->
  {TB.resp_words(T.pack5(g0, g1, g2, g3, g4), T.pack5(s0, s1, s2, s3, s4))
   == TB.encode_b3_list(Feedback.feedback(
        U32.to_nat(g0) <> (U32.to_nat(g1) <> (U32.to_nat(g2) <> (U32.to_nat(g3) <> (U32.to_nat(g4) <> Nil{})))),
        U32.to_nat(s0) <> (U32.to_nat(s1) <> (U32.to_nat(s2) <> (U32.to_nat(s3) <> (U32.to_nat(s4) <> Nil{}))))))
   : U32}:
  +gp = T.pack5(g0, g1, g2, g3, g4)
  +sp = T.pack5(s0, s1, s2, s3, s4)
  +gw : +List<Nat> = U32.to_nat(g0) <> (U32.to_nat(g1) <> (U32.to_nat(g2) <> (U32.to_nat(g3) <> (U32.to_nat(g4) <> Nil{}))))
  +sw : +List<Nat> = U32.to_nat(s0) <> (U32.to_nat(s1) <> (U32.to_nat(s2) <> (U32.to_nat(s3) <> (U32.to_nat(s4) <> Nil{}))))
  Equal.trans(U32,
    TB.resp_words(gp, sp),
    TB.encode_b3_list(Feedback.feedback(TB.unpack_nat(gp), TB.unpack_nat(sp))),
    TB.encode_b3_list(Feedback.feedback(gw, sw)),
    TB.resp_words_eq(gp, sp),
    Equal.trans(U32,
      TB.encode_b3_list(Feedback.feedback(TB.unpack_nat(gp), TB.unpack_nat(sp))),
      TB.encode_b3_list(Feedback.feedback(gw, TB.unpack_nat(sp))),
      TB.encode_b3_list(Feedback.feedback(gw, sw)),
      Equal.cong(+List<Nat>, U32, x => TB.encode_b3_list(Feedback.feedback(x, TB.unpack_nat(sp))),
        TB.unpack_nat(gp), gw, TB.unpack_nat_pack5(g0, g1, g2, g3, g4, hg0, hg1, hg2, hg3, hg4)),
      Equal.cong(+List<Nat>, U32, x => TB.encode_b3_list(Feedback.feedback(gw, x)),
        TB.unpack_nat(sp), sw, TB.unpack_nat_pack5(s0, s1, s2, s3, s4, hs0, hs1, hs2, hs3, hs4))))

def TB.u32_lt32_of_nat(+n: Nat, +h: {Nat.is_lt(n, 32n) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(n), 32) == True{} : Bool}:
  Equal.trans(Bool,
    U32.is_lt(U32.from_nat(n), 32),
    Nat.is_lt(U32.to_nat(U32.from_nat(n)), 32n),
    True{},
    FU.FU.u32_is_lt_nat(U32.from_nat(n), 32),
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.from_nat(n)), 32n),
      Nat.is_lt(n, 32n),
      True{},
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, 32n),
        U32.to_nat(U32.from_nat(n)), n, FT.FT.u32_to_nat_from_nat(5n, n, {==}, h)),
      h))

def TB.resp_nat_words(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +s0: Nat, +s1: Nat, +s2: Nat, +s3: Nat, +s4: Nat,
    +hg0: {Nat.is_lt(g0, 32n) == True{} : Bool},
    +hg1: {Nat.is_lt(g1, 32n) == True{} : Bool},
    +hg2: {Nat.is_lt(g2, 32n) == True{} : Bool},
    +hg3: {Nat.is_lt(g3, 32n) == True{} : Bool},
    +hg4: {Nat.is_lt(g4, 32n) == True{} : Bool},
    +hs0: {Nat.is_lt(s0, 32n) == True{} : Bool},
    +hs1: {Nat.is_lt(s1, 32n) == True{} : Bool},
    +hs2: {Nat.is_lt(s2, 32n) == True{} : Bool},
    +hs3: {Nat.is_lt(s3, 32n) == True{} : Bool},
    +hs4: {Nat.is_lt(s4, 32n) == True{} : Bool}) ->
  {TB.resp_words(
     T.pack5(U32.from_nat(g0), U32.from_nat(g1), U32.from_nat(g2), U32.from_nat(g3), U32.from_nat(g4)),
     T.pack5(U32.from_nat(s0), U32.from_nat(s1), U32.from_nat(s2), U32.from_nat(s3), U32.from_nat(s4)))
   == TB.encode_b3_list(Feedback.feedback(
        g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
        s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{})))))) : U32}:
  +ug0 = U32.from_nat(g0)
  +ug1 = U32.from_nat(g1)
  +ug2 = U32.from_nat(g2)
  +ug3 = U32.from_nat(g3)
  +ug4 = U32.from_nat(g4)
  +us0 = U32.from_nat(s0)
  +us1 = U32.from_nat(s1)
  +us2 = U32.from_nat(s2)
  +us3 = U32.from_nat(s3)
  +us4 = U32.from_nat(s4)
  +gw0 : +List<Nat> = U32.to_nat(ug0) <> (U32.to_nat(ug1) <> (U32.to_nat(ug2) <> (U32.to_nat(ug3) <> (U32.to_nat(ug4) <> Nil{}))))
  +sw0 : +List<Nat> = U32.to_nat(us0) <> (U32.to_nat(us1) <> (U32.to_nat(us2) <> (U32.to_nat(us3) <> (U32.to_nat(us4) <> Nil{}))))
  +gw : +List<Nat> = g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{}))))
  +sw : +List<Nat> = s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))
  +eg : {gw0 == gw : +List<Nat>} =
    TB.list5_cong(
      U32.to_nat(ug0), g0, U32.to_nat(ug1), g1, U32.to_nat(ug2), g2,
      U32.to_nat(ug3), g3, U32.to_nat(ug4), g4,
      FT.FT.u32_to_nat_from_nat(5n, g0, {==}, hg0),
      FT.FT.u32_to_nat_from_nat(5n, g1, {==}, hg1),
      FT.FT.u32_to_nat_from_nat(5n, g2, {==}, hg2),
      FT.FT.u32_to_nat_from_nat(5n, g3, {==}, hg3),
      FT.FT.u32_to_nat_from_nat(5n, g4, {==}, hg4))
  +es : {sw0 == sw : +List<Nat>} =
    TB.list5_cong(
      U32.to_nat(us0), s0, U32.to_nat(us1), s1, U32.to_nat(us2), s2,
      U32.to_nat(us3), s3, U32.to_nat(us4), s4,
      FT.FT.u32_to_nat_from_nat(5n, s0, {==}, hs0),
      FT.FT.u32_to_nat_from_nat(5n, s1, {==}, hs1),
      FT.FT.u32_to_nat_from_nat(5n, s2, {==}, hs2),
      FT.FT.u32_to_nat_from_nat(5n, s3, {==}, hs3),
      FT.FT.u32_to_nat_from_nat(5n, s4, {==}, hs4))
  Equal.trans(U32,
    TB.resp_words(T.pack5(ug0, ug1, ug2, ug3, ug4), T.pack5(us0, us1, us2, us3, us4)),
    TB.encode_b3_list(Feedback.feedback(gw0, sw0)),
    TB.encode_b3_list(Feedback.feedback(gw, sw)),
    TB.resp_pack5(ug0, ug1, ug2, ug3, ug4, us0, us1, us2, us3, us4,
      TB.u32_lt32_of_nat(g0, hg0), TB.u32_lt32_of_nat(g1, hg1),
      TB.u32_lt32_of_nat(g2, hg2), TB.u32_lt32_of_nat(g3, hg3),
      TB.u32_lt32_of_nat(g4, hg4),
      TB.u32_lt32_of_nat(s0, hs0), TB.u32_lt32_of_nat(s1, hs1),
      TB.u32_lt32_of_nat(s2, hs2), TB.u32_lt32_of_nat(s3, hs3),
      TB.u32_lt32_of_nat(s4, hs4)),
    Equal.trans(U32,
      TB.encode_b3_list(Feedback.feedback(gw0, sw0)),
      TB.encode_b3_list(Feedback.feedback(gw, sw0)),
      TB.encode_b3_list(Feedback.feedback(gw, sw)),
      Equal.cong(+List<Nat>, U32, x => TB.encode_b3_list(Feedback.feedback(x, sw0)), gw0, gw, eg),
      Equal.cong(+List<Nat>, U32, x => TB.encode_b3_list(Feedback.feedback(gw, x)), sw0, sw, es)))

# ---------------------------------------------------------------------------
# Section 6: Base-3 decoding, range < 243, and exact bijection with FF5
# ---------------------------------------------------------------------------
#
# `FF5` (`SolveFast.encode_fb5` / `SolveFast.decode_fb5`) uses 2-bit slots
# (base 4), position 0 least significant, with Gray=0, Yellow=1, Green=2
# (all-green = 682). `src/fast/tab.bend` uses base 3, position 0 least
# significant, with Gray=0, Green=1, Yellow=2 (all-green = 121; yellow and
# green are swapped relative to FF5). `TB.b3_of_fb5` and `TB.fb5_of_b3`
# translate between the two encodings via the 5-color list and are mutual
# inverses on every valid 5-color feedback.

def TB.col_b3_nat(c: Feedback.Color) -> Nat:
  match c:
    case Feedback.Gray{}:
      0n
    case Feedback.Green{}:
      1n
    case Feedback.Yellow{}:
      2n

def TB.col_of_nat(n: Nat) -> Feedback.Color:
  match n:
    case 0n:
      Feedback.Gray{}
    case 1n:
      Feedback.Green{}
    case _:
      Feedback.Yellow{}

def TB.mul3(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      3n+TB.mul3(p)

def TB.div3(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n:
      0n
    case 2n:
      0n
    case 3n+p:
      1n+TB.div3(p)

def TB.mod3(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n:
      1n
    case 2n:
      2n
    case 3n+p:
      TB.mod3(p)

def TB.mul3_add(+a: Nat, +b: Nat) ->
  {TB.mul3(Nat.add(a, b)) == Nat.add(TB.mul3(a), TB.mul3(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 3n+x,
        TB.mul3(Nat.add(p, b)), Nat.add(TB.mul3(p), TB.mul3(b)),
        TB.mul3_add(p, b))

def TB.div3_mul3_0(k: Nat) -> {TB.div3(TB.mul3(k)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, TB.div3(TB.mul3(p)), p, TB.div3_mul3_0(p))

def TB.div3_mul3_1(k: Nat) -> {TB.div3(1n+TB.mul3(k)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, TB.div3(1n+TB.mul3(p)), p, TB.div3_mul3_1(p))

def TB.div3_mul3_2(k: Nat) -> {TB.div3(2n+TB.mul3(k)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, TB.div3(2n+TB.mul3(p)), p, TB.div3_mul3_2(p))

def TB.div3_col(c: Feedback.Color, +k: Nat) ->
  {TB.div3(Nat.add(TB.col_b3_nat(c), TB.mul3(k))) == k : Nat}:
  match c:
    case Feedback.Gray{}:
      TB.div3_mul3_0(k)
    case Feedback.Green{}:
      TB.div3_mul3_1(k)
    case Feedback.Yellow{}:
      TB.div3_mul3_2(k)

def TB.mod3_mul3_0(k: Nat) -> {TB.mod3(TB.mul3(k)) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      TB.mod3_mul3_0(p)

def TB.mod3_mul3_1(k: Nat) -> {TB.mod3(1n+TB.mul3(k)) == 1n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      TB.mod3_mul3_1(p)

def TB.mod3_mul3_2(k: Nat) -> {TB.mod3(2n+TB.mul3(k)) == 2n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      TB.mod3_mul3_2(p)

def TB.mod3_col(c: Feedback.Color, +k: Nat) ->
  {TB.col_of_nat(TB.mod3(Nat.add(TB.col_b3_nat(c), TB.mul3(k)))) == c : Feedback.Color}:
  match c:
    case Feedback.Gray{}:
      Equal.cong(Nat, Feedback.Color, x => TB.col_of_nat(x),
        TB.mod3(TB.mul3(k)), 0n, TB.mod3_mul3_0(k))
    case Feedback.Green{}:
      Equal.cong(Nat, Feedback.Color, x => TB.col_of_nat(x),
        TB.mod3(1n+TB.mul3(k)), 1n, TB.mod3_mul3_1(k))
    case Feedback.Yellow{}:
      Equal.cong(Nat, Feedback.Color, x => TB.col_of_nat(x),
        TB.mod3(2n+TB.mul3(k)), 2n, TB.mod3_mul3_2(k))

def TB.col_of_mod3_single(c: Feedback.Color) ->
  {TB.col_of_nat(TB.mod3(TB.col_b3_nat(c))) == c : Feedback.Color}:
  match c:
    case Feedback.Gray{}:
      {==}
    case Feedback.Green{}:
      {==}
    case Feedback.Yellow{}:
      {==}

def TB.encode_b3_nat(+c0: Feedback.Color, +c1: Feedback.Color, +c2: Feedback.Color,
    +c3: Feedback.Color, +c4: Feedback.Color) -> Nat:
  Nat.add(TB.col_b3_nat(c0),
    TB.mul3(Nat.add(TB.col_b3_nat(c1),
      TB.mul3(Nat.add(TB.col_b3_nat(c2),
        TB.mul3(Nat.add(TB.col_b3_nat(c3), TB.mul3(TB.col_b3_nat(c4)))))))))

def TB.col_b3_fn(c: Feedback.Color) ->
  {TB.col_b3(c) == U32.from_nat(TB.col_b3_nat(c)) : U32}:
  match c:
    case Feedback.Gray{}:
      {==}
    case Feedback.Green{}:
      {==}
    case Feedback.Yellow{}:
      {==}

def TB.col_b3_m3(c: Feedback.Color) ->
  {U32.mul(3, TB.col_b3(c)) == U32.from_nat(TB.mul3(TB.col_b3_nat(c))) : U32}:
  match c:
    case Feedback.Gray{}:
      {==}
    case Feedback.Green{}:
      {==}
    case Feedback.Yellow{}:
      {==}

def TB.col_b3_m9(c: Feedback.Color) ->
  {U32.mul(9, TB.col_b3(c)) == U32.from_nat(TB.mul3(TB.mul3(TB.col_b3_nat(c)))) : U32}:
  match c:
    case Feedback.Gray{}:
      {==}
    case Feedback.Green{}:
      {==}
    case Feedback.Yellow{}:
      {==}

def TB.col_b3_m27(c: Feedback.Color) ->
  {U32.mul(27, TB.col_b3(c)) == U32.from_nat(TB.mul3(TB.mul3(TB.mul3(TB.col_b3_nat(c))))) : U32}:
  match c:
    case Feedback.Gray{}:
      {==}
    case Feedback.Green{}:
      {==}
    case Feedback.Yellow{}:
      {==}

def TB.col_b3_m81(c: Feedback.Color) ->
  {U32.mul(81, TB.col_b3(c)) == U32.from_nat(TB.mul3(TB.mul3(TB.mul3(TB.mul3(TB.col_b3_nat(c)))))) : U32}:
  match c:
    case Feedback.Gray{}:
      {==}
    case Feedback.Green{}:
      {==}
    case Feedback.Yellow{}:
      {==}

def TB.mul3_le(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(TB.mul3(a), TB.mul3(b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(TB.mul3(1n+ap), 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      TB.mul3_le(ap, bp, h)

def TB.col_b3_le2(c: Feedback.Color) ->
  {Nat.is_le(TB.col_b3_nat(c), 2n) == True{} : Bool}:
  match c:
    case Feedback.Gray{}:
      {==}
    case Feedback.Green{}:
      {==}
    case Feedback.Yellow{}:
      {==}

def TB.encode_b3_nat_lt243(+c0: Feedback.Color, +c1: Feedback.Color, +c2: Feedback.Color,
    +c3: Feedback.Color, +c4: Feedback.Color) ->
  {Nat.is_lt(TB.encode_b3_nat(c0, c1, c2, c3, c4), 243n) == True{} : Bool}:
  +d0 = TB.col_b3_nat(c0)
  +d1 = TB.col_b3_nat(c1)
  +d2 = TB.col_b3_nat(c2)
  +d3 = TB.col_b3_nat(c3)
  +d4 = TB.col_b3_nat(c4)
  +h4 : {Nat.is_le(TB.mul3(d4), 6n) == True{} : Bool} = TB.mul3_le(d4, 2n, TB.col_b3_le2(c4))
  +h34 = FT.FT.nat_add_le_add(d3, 2n, TB.mul3(d4), 6n, TB.col_b3_le2(c3), h4)
  +h3 = TB.mul3_le(Nat.add(d3, TB.mul3(d4)), 8n, h34)
  +h234 = FT.FT.nat_add_le_add(d2, 2n, TB.mul3(Nat.add(d3, TB.mul3(d4))), 24n, TB.col_b3_le2(c2), h3)
  +h2 = TB.mul3_le(Nat.add(d2, TB.mul3(Nat.add(d3, TB.mul3(d4)))), 26n, h234)
  +h1234 = FT.FT.nat_add_le_add(d1, 2n, TB.mul3(Nat.add(d2, TB.mul3(Nat.add(d3, TB.mul3(d4))))), 78n, TB.col_b3_le2(c1), h2)
  +h1 = TB.mul3_le(Nat.add(d1, TB.mul3(Nat.add(d2, TB.mul3(Nat.add(d3, TB.mul3(d4)))))), 80n, h1234)
  +h0 = FT.FT.nat_add_le_add(d0, 2n, TB.mul3(Nat.add(d1, TB.mul3(Nat.add(d2, TB.mul3(Nat.add(d3, TB.mul3(d4))))))), 240n, TB.col_b3_le2(c0), h1)
  NatProof.Nat.is_le_lt_trans(TB.encode_b3_nat(c0, c1, c2, c3, c4), 242n, 243n, h0, {==})

def TB.encode_b3_eq_from_nat(+c0: Feedback.Color, +c1: Feedback.Color, +c2: Feedback.Color,
    +c3: Feedback.Color, +c4: Feedback.Color) ->
  {TB.encode_b3(c0, c1, c2, c3, c4) == U32.from_nat(TB.encode_b3_nat(c0, c1, c2, c3, c4)) : U32}:
  +d0 = TB.col_b3_nat(c0)
  +d1 = TB.col_b3_nat(c1)
  +d2 = TB.col_b3_nat(c2)
  +d3 = TB.col_b3_nat(c3)
  +d4 = TB.col_b3_nat(c4)
  +n34 = Nat.add(d3, TB.mul3(d4))
  +n234 = Nat.add(d2, TB.mul3(n34))
  +n1234 = Nat.add(d1, TB.mul3(n234))
  +m34 : {Nat.add(TB.mul3(TB.mul3(TB.mul3(d3))), TB.mul3(TB.mul3(TB.mul3(TB.mul3(d4)))))
          == TB.mul3(TB.mul3(TB.mul3(n34))) : Nat} =
    Equal.trans(Nat,
      Nat.add(TB.mul3(TB.mul3(TB.mul3(d3))), TB.mul3(TB.mul3(TB.mul3(TB.mul3(d4))))),
      TB.mul3(Nat.add(TB.mul3(TB.mul3(d3)), TB.mul3(TB.mul3(TB.mul3(d4))))),
      TB.mul3(TB.mul3(TB.mul3(n34))),
      Equal.sym(Nat,
        TB.mul3(Nat.add(TB.mul3(TB.mul3(d3)), TB.mul3(TB.mul3(TB.mul3(d4))))),
        Nat.add(TB.mul3(TB.mul3(TB.mul3(d3))), TB.mul3(TB.mul3(TB.mul3(TB.mul3(d4))))),
        TB.mul3_add(TB.mul3(TB.mul3(d3)), TB.mul3(TB.mul3(TB.mul3(d4))))),
      Equal.cong(Nat, Nat, x => TB.mul3(x),
        Nat.add(TB.mul3(TB.mul3(d3)), TB.mul3(TB.mul3(TB.mul3(d4)))),
        TB.mul3(TB.mul3(n34)),
        Equal.trans(Nat,
          Nat.add(TB.mul3(TB.mul3(d3)), TB.mul3(TB.mul3(TB.mul3(d4)))),
          TB.mul3(Nat.add(TB.mul3(d3), TB.mul3(TB.mul3(d4)))),
          TB.mul3(TB.mul3(n34)),
          Equal.sym(Nat,
            TB.mul3(Nat.add(TB.mul3(d3), TB.mul3(TB.mul3(d4)))),
            Nat.add(TB.mul3(TB.mul3(d3)), TB.mul3(TB.mul3(TB.mul3(d4)))),
            TB.mul3_add(TB.mul3(d3), TB.mul3(TB.mul3(d4)))),
          Equal.cong(Nat, Nat, y => TB.mul3(y),
            Nat.add(TB.mul3(d3), TB.mul3(TB.mul3(d4))),
            TB.mul3(n34),
            Equal.sym(Nat, TB.mul3(n34), Nat.add(TB.mul3(d3), TB.mul3(TB.mul3(d4))),
              TB.mul3_add(d3, TB.mul3(d4)))))))
  +m234 : {Nat.add(TB.mul3(TB.mul3(d2)), TB.mul3(TB.mul3(TB.mul3(n34))))
           == TB.mul3(TB.mul3(n234)) : Nat} =
    Equal.trans(Nat,
      Nat.add(TB.mul3(TB.mul3(d2)), TB.mul3(TB.mul3(TB.mul3(n34)))),
      TB.mul3(Nat.add(TB.mul3(d2), TB.mul3(TB.mul3(n34)))),
      TB.mul3(TB.mul3(n234)),
      Equal.sym(Nat,
        TB.mul3(Nat.add(TB.mul3(d2), TB.mul3(TB.mul3(n34)))),
        Nat.add(TB.mul3(TB.mul3(d2)), TB.mul3(TB.mul3(TB.mul3(n34)))),
        TB.mul3_add(TB.mul3(d2), TB.mul3(TB.mul3(n34)))),
      Equal.cong(Nat, Nat, y => TB.mul3(y),
        Nat.add(TB.mul3(d2), TB.mul3(TB.mul3(n34))),
        TB.mul3(n234),
        Equal.sym(Nat, TB.mul3(n234), Nat.add(TB.mul3(d2), TB.mul3(TB.mul3(n34))),
          TB.mul3_add(d2, TB.mul3(n34)))))
  +u34 : {U32.add(U32.mul(27, TB.col_b3(c3)), U32.mul(81, TB.col_b3(c4)))
          == U32.from_nat(TB.mul3(TB.mul3(TB.mul3(n34)))) : U32} =
    Equal.trans(U32,
      U32.add(U32.mul(27, TB.col_b3(c3)), U32.mul(81, TB.col_b3(c4))),
      U32.from_nat(Nat.add(TB.mul3(TB.mul3(TB.mul3(d3))), TB.mul3(TB.mul3(TB.mul3(TB.mul3(d4)))))),
      U32.from_nat(TB.mul3(TB.mul3(TB.mul3(n34)))),
      TB.u32_add2_fn(U32.mul(27, TB.col_b3(c3)), U32.mul(81, TB.col_b3(c4)),
        TB.mul3(TB.mul3(TB.mul3(d3))), TB.mul3(TB.mul3(TB.mul3(TB.mul3(d4)))),
        TB.col_b3_m27(c3), TB.col_b3_m81(c4)),
      Equal.cong(Nat, U32, x => U32.from_nat(x),
        Nat.add(TB.mul3(TB.mul3(TB.mul3(d3))), TB.mul3(TB.mul3(TB.mul3(TB.mul3(d4))))),
        TB.mul3(TB.mul3(TB.mul3(n34))), m34))
  +u234 : {U32.add(U32.mul(9, TB.col_b3(c2)),
             U32.add(U32.mul(27, TB.col_b3(c3)), U32.mul(81, TB.col_b3(c4))))
           == U32.from_nat(TB.mul3(TB.mul3(n234))) : U32} =
    Equal.trans(U32,
      U32.add(U32.mul(9, TB.col_b3(c2)),
        U32.add(U32.mul(27, TB.col_b3(c3)), U32.mul(81, TB.col_b3(c4)))),
      U32.from_nat(Nat.add(TB.mul3(TB.mul3(d2)), TB.mul3(TB.mul3(TB.mul3(n34))))),
      U32.from_nat(TB.mul3(TB.mul3(n234))),
      TB.u32_add2_fn(U32.mul(9, TB.col_b3(c2)),
        U32.add(U32.mul(27, TB.col_b3(c3)), U32.mul(81, TB.col_b3(c4))),
        TB.mul3(TB.mul3(d2)), TB.mul3(TB.mul3(TB.mul3(n34))),
        TB.col_b3_m9(c2), u34),
      Equal.cong(Nat, U32, x => U32.from_nat(x),
        Nat.add(TB.mul3(TB.mul3(d2)), TB.mul3(TB.mul3(TB.mul3(n34)))),
        TB.mul3(TB.mul3(n234)), m234))
  +u01 : {U32.add(TB.col_b3(c0), U32.mul(3, TB.col_b3(c1)))
          == U32.from_nat(Nat.add(d0, TB.mul3(d1))) : U32} =
    TB.u32_add2_fn(TB.col_b3(c0), U32.mul(3, TB.col_b3(c1)),
      d0, TB.mul3(d1), TB.col_b3_fn(c0), TB.col_b3_m3(c1))
  Equal.trans(U32,
    TB.encode_b3(c0, c1, c2, c3, c4),
    U32.from_nat(Nat.add(Nat.add(d0, TB.mul3(d1)), TB.mul3(TB.mul3(n234)))),
    U32.from_nat(TB.encode_b3_nat(c0, c1, c2, c3, c4)),
    TB.u32_add2_fn(
      U32.add(TB.col_b3(c0), U32.mul(3, TB.col_b3(c1))),
      U32.add(U32.mul(9, TB.col_b3(c2)),
        U32.add(U32.mul(27, TB.col_b3(c3)), U32.mul(81, TB.col_b3(c4)))),
      Nat.add(d0, TB.mul3(d1)), TB.mul3(TB.mul3(n234)), u01, u234),
    Equal.cong(Nat, U32, x => U32.from_nat(x),
      Nat.add(Nat.add(d0, TB.mul3(d1)), TB.mul3(TB.mul3(n234))),
      Nat.add(d0, TB.mul3(n1234)),
      Equal.trans(Nat,
        Nat.add(Nat.add(d0, TB.mul3(d1)), TB.mul3(TB.mul3(n234))),
        Nat.add(d0, Nat.add(TB.mul3(d1), TB.mul3(TB.mul3(n234)))),
        Nat.add(d0, TB.mul3(n1234)),
        NatProof.NatPrf.add_assoc(d0, TB.mul3(d1), TB.mul3(TB.mul3(n234))),
        Equal.cong(Nat, Nat, y => Nat.add(d0, y),
          Nat.add(TB.mul3(d1), TB.mul3(TB.mul3(n234))),
          TB.mul3(n1234),
          Equal.sym(Nat, TB.mul3(n1234), Nat.add(TB.mul3(d1), TB.mul3(TB.mul3(n234))),
            TB.mul3_add(d1, TB.mul3(n234)))))))

def TB.encode_b3_to_nat(+c0: Feedback.Color, +c1: Feedback.Color, +c2: Feedback.Color,
    +c3: Feedback.Color, +c4: Feedback.Color) ->
  {U32.to_nat(TB.encode_b3(c0, c1, c2, c3, c4)) == TB.encode_b3_nat(c0, c1, c2, c3, c4) : Nat}:
  +n = TB.encode_b3_nat(c0, c1, c2, c3, c4)
  +h256 : {Nat.is_lt(n, 256n) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(n, 243n, 256n,
      TB.encode_b3_nat_lt243(c0, c1, c2, c3, c4), {==})
  Equal.trans(Nat,
    U32.to_nat(TB.encode_b3(c0, c1, c2, c3, c4)),
    U32.to_nat(U32.from_nat(n)),
    n,
    Equal.cong(U32, Nat, u => U32.to_nat(u),
      TB.encode_b3(c0, c1, c2, c3, c4), U32.from_nat(n),
      TB.encode_b3_eq_from_nat(c0, c1, c2, c3, c4)),
    FT.FT.u32_to_nat_from_nat(8n, n, {==}, h256))

def TB.encode_b3_lt_243(+c0: Feedback.Color, +c1: Feedback.Color, +c2: Feedback.Color,
    +c3: Feedback.Color, +c4: Feedback.Color) ->
  {U32.is_lt(TB.encode_b3(c0, c1, c2, c3, c4), 243) == True{} : Bool}:
  Equal.trans(Bool,
    U32.is_lt(TB.encode_b3(c0, c1, c2, c3, c4), 243),
    Nat.is_lt(U32.to_nat(TB.encode_b3(c0, c1, c2, c3, c4)), 243n),
    True{},
    FU.FU.u32_is_lt_nat(TB.encode_b3(c0, c1, c2, c3, c4), 243),
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(TB.encode_b3(c0, c1, c2, c3, c4)), 243n),
      Nat.is_lt(TB.encode_b3_nat(c0, c1, c2, c3, c4), 243n),
      True{},
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, 243n),
        U32.to_nat(TB.encode_b3(c0, c1, c2, c3, c4)),
        TB.encode_b3_nat(c0, c1, c2, c3, c4),
        TB.encode_b3_to_nat(c0, c1, c2, c3, c4)),
      TB.encode_b3_nat_lt243(c0, c1, c2, c3, c4)))

def TB.decode_b3_nat(+n0: Nat) -> +List<Feedback.Color>:
  +n1 = TB.div3(n0)
  +n2 = TB.div3(n1)
  +n3 = TB.div3(n2)
  +n4 = TB.div3(n3)
  TB.col_of_nat(TB.mod3(n0))
  <> (TB.col_of_nat(TB.mod3(n1))
  <> (TB.col_of_nat(TB.mod3(n2))
  <> (TB.col_of_nat(TB.mod3(n3))
  <> (TB.col_of_nat(TB.mod3(n4)) <> Nil{}))))

def TB.decode_b3(+u: U32) -> +List<Feedback.Color>:
  TB.decode_b3_nat(U32.to_nat(u))

def TB.decode_encode_b3_nat(+c0: Feedback.Color, +c1: Feedback.Color, +c2: Feedback.Color,
    +c3: Feedback.Color, +c4: Feedback.Color) ->
  {TB.decode_b3_nat(TB.encode_b3_nat(c0, c1, c2, c3, c4))
   == c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))) : +List<Feedback.Color>}:
  +n4 = TB.col_b3_nat(c4)
  +n3 = Nat.add(TB.col_b3_nat(c3), TB.mul3(n4))
  +n2 = Nat.add(TB.col_b3_nat(c2), TB.mul3(n3))
  +n1 = Nat.add(TB.col_b3_nat(c1), TB.mul3(n2))
  +n0 = Nat.add(TB.col_b3_nat(c0), TB.mul3(n1))
  +ed1 : {TB.div3(n0) == n1 : Nat} = TB.div3_col(c0, n1)
  +ed2 : {TB.div3(TB.div3(n0)) == n2 : Nat} =
    Equal.trans(Nat, TB.div3(TB.div3(n0)), TB.div3(n1), n2,
      Equal.cong(Nat, Nat, x => TB.div3(x), TB.div3(n0), n1, ed1),
      TB.div3_col(c1, n2))
  +ed3 : {TB.div3(TB.div3(TB.div3(n0))) == n3 : Nat} =
    Equal.trans(Nat, TB.div3(TB.div3(TB.div3(n0))), TB.div3(n2), n3,
      Equal.cong(Nat, Nat, x => TB.div3(x), TB.div3(TB.div3(n0)), n2, ed2),
      TB.div3_col(c2, n3))
  +ed4 : {TB.div3(TB.div3(TB.div3(TB.div3(n0)))) == n4 : Nat} =
    Equal.trans(Nat, TB.div3(TB.div3(TB.div3(TB.div3(n0)))), TB.div3(n3), n4,
      Equal.cong(Nat, Nat, x => TB.div3(x), TB.div3(TB.div3(TB.div3(n0))), n3, ed3),
      TB.div3_col(c3, n4))
  +e0 : {TB.col_of_nat(TB.mod3(n0)) == c0 : Feedback.Color} = TB.mod3_col(c0, n1)
  +e1 : {TB.col_of_nat(TB.mod3(TB.div3(n0))) == c1 : Feedback.Color} =
    Equal.trans(Feedback.Color,
      TB.col_of_nat(TB.mod3(TB.div3(n0))), TB.col_of_nat(TB.mod3(n1)), c1,
      Equal.cong(Nat, Feedback.Color, x => TB.col_of_nat(TB.mod3(x)), TB.div3(n0), n1, ed1),
      TB.mod3_col(c1, n2))
  +e2 : {TB.col_of_nat(TB.mod3(TB.div3(TB.div3(n0)))) == c2 : Feedback.Color} =
    Equal.trans(Feedback.Color,
      TB.col_of_nat(TB.mod3(TB.div3(TB.div3(n0)))), TB.col_of_nat(TB.mod3(n2)), c2,
      Equal.cong(Nat, Feedback.Color, x => TB.col_of_nat(TB.mod3(x)), TB.div3(TB.div3(n0)), n2, ed2),
      TB.mod3_col(c2, n3))
  +e3 : {TB.col_of_nat(TB.mod3(TB.div3(TB.div3(TB.div3(n0))))) == c3 : Feedback.Color} =
    Equal.trans(Feedback.Color,
      TB.col_of_nat(TB.mod3(TB.div3(TB.div3(TB.div3(n0))))), TB.col_of_nat(TB.mod3(n3)), c3,
      Equal.cong(Nat, Feedback.Color, x => TB.col_of_nat(TB.mod3(x)), TB.div3(TB.div3(TB.div3(n0))), n3, ed3),
      TB.mod3_col(c3, n4))
  +e4 : {TB.col_of_nat(TB.mod3(TB.div3(TB.div3(TB.div3(TB.div3(n0)))))) == c4 : Feedback.Color} =
    Equal.trans(Feedback.Color,
      TB.col_of_nat(TB.mod3(TB.div3(TB.div3(TB.div3(TB.div3(n0)))))), TB.col_of_nat(TB.mod3(n4)), c4,
      Equal.cong(Nat, Feedback.Color, x => TB.col_of_nat(TB.mod3(x)), TB.div3(TB.div3(TB.div3(TB.div3(n0)))), n4, ed4),
      TB.col_of_mod3_single(c4))
  %e0 : {TB.decode_b3_nat(n0) == _ <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))) : +List<Feedback.Color>}
  %e1 : {TB.decode_b3_nat(n0) == TB.col_of_nat(TB.mod3(n0)) <> (_ <> (c2 <> (c3 <> (c4 <> Nil{})))) : +List<Feedback.Color>}
  %e2 : {TB.decode_b3_nat(n0) == TB.col_of_nat(TB.mod3(n0)) <> (TB.col_of_nat(TB.mod3(TB.div3(n0))) <> (_ <> (c3 <> (c4 <> Nil{})))) : +List<Feedback.Color>}
  %e3 : {TB.decode_b3_nat(n0) == TB.col_of_nat(TB.mod3(n0)) <> (TB.col_of_nat(TB.mod3(TB.div3(n0))) <> (TB.col_of_nat(TB.mod3(TB.div3(TB.div3(n0)))) <> (_ <> (c4 <> Nil{})))) : +List<Feedback.Color>}
  %e4 : {TB.decode_b3_nat(n0) == TB.col_of_nat(TB.mod3(n0)) <> (TB.col_of_nat(TB.mod3(TB.div3(n0))) <> (TB.col_of_nat(TB.mod3(TB.div3(TB.div3(n0)))) <> (TB.col_of_nat(TB.mod3(TB.div3(TB.div3(TB.div3(n0))))) <> (_ <> Nil{})))) : +List<Feedback.Color>}
  {==}

def TB.decode_encode_b3(+c0: Feedback.Color, +c1: Feedback.Color, +c2: Feedback.Color,
    +c3: Feedback.Color, +c4: Feedback.Color) ->
  {TB.decode_b3(TB.encode_b3(c0, c1, c2, c3, c4))
   == c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))) : +List<Feedback.Color>}:
  Equal.trans(+List<Feedback.Color>,
    TB.decode_b3(TB.encode_b3(c0, c1, c2, c3, c4)),
    TB.decode_b3_nat(TB.encode_b3_nat(c0, c1, c2, c3, c4)),
    c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))),
    Equal.cong(Nat, +List<Feedback.Color>, n => TB.decode_b3_nat(n),
      U32.to_nat(TB.encode_b3(c0, c1, c2, c3, c4)),
      TB.encode_b3_nat(c0, c1, c2, c3, c4),
      TB.encode_b3_to_nat(c0, c1, c2, c3, c4)),
    TB.decode_encode_b3_nat(c0, c1, c2, c3, c4))

def TB.decode_encode_b3_list(+fb: +List<Feedback.Color>,
    +h5: {FF5.FF5.is_fb5(fb) == True{} : Bool}) ->
  {TB.decode_b3(TB.encode_b3_list(fb)) == fb : +List<Feedback.Color>}:
  match fb:
    case Nil{}:
      Empty.absurd({TB.decode_b3(TB.encode_b3_list(Nil{})) == Nil{} : +List<Feedback.Color>},
        Logic.Proof.false_ne_true(h5))
    case Con{+c0, +t1}:
      match t1:
        case Nil{}:
          Empty.absurd({TB.decode_b3(TB.encode_b3_list(c0 <> Nil{})) == c0 <> Nil{} : +List<Feedback.Color>},
            Logic.Proof.false_ne_true(h5))
        case Con{+c1, +t2}:
          match t2:
            case Nil{}:
              Empty.absurd({TB.decode_b3(TB.encode_b3_list(c0 <> (c1 <> Nil{}))) == c0 <> (c1 <> Nil{}) : +List<Feedback.Color>},
                Logic.Proof.false_ne_true(h5))
            case Con{+c2, +t3}:
              match t3:
                case Nil{}:
                  Empty.absurd({TB.decode_b3(TB.encode_b3_list(c0 <> (c1 <> (c2 <> Nil{})))) == c0 <> (c1 <> (c2 <> Nil{})) : +List<Feedback.Color>},
                    Logic.Proof.false_ne_true(h5))
                case Con{+c3, +t4}:
                  match t4:
                    case Nil{}:
                      Empty.absurd({TB.decode_b3(TB.encode_b3_list(c0 <> (c1 <> (c2 <> (c3 <> Nil{}))))) == c0 <> (c1 <> (c2 <> (c3 <> Nil{}))) : +List<Feedback.Color>},
                        Logic.Proof.false_ne_true(h5))
                    case Con{+c4, +t5}:
                      match t5:
                        case Nil{}:
                          TB.decode_encode_b3(c0, c1, c2, c3, c4)
                        case Con{+c5, +t6}:
                          Empty.absurd(
                            {TB.decode_b3(TB.encode_b3_list(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> (c5 <> t6)))))))
                             == c0 <> (c1 <> (c2 <> (c3 <> (c4 <> (c5 <> t6))))) : +List<Feedback.Color>},
                            Logic.Proof.false_ne_true(h5))

# Translators between FF5's 10-bit code and the fast table's base-3 code.
def TB.b3_of_fb5(+u: U32) -> U32:
  TB.encode_b3_list(SolveFast.decode_fb5(u))

def TB.fb5_of_b3(+u: U32) -> U32:
  FF5.FF5.encode_fb5_list(TB.decode_b3(u))

def TB.b3_of_fb5_encode(+c0: Feedback.Color, +c1: Feedback.Color, +c2: Feedback.Color,
    +c3: Feedback.Color, +c4: Feedback.Color) ->
  {TB.b3_of_fb5(SolveFast.encode_fb5(c0, c1, c2, c3, c4))
   == TB.encode_b3(c0, c1, c2, c3, c4) : U32}:
  Equal.cong(+List<Feedback.Color>, U32, fb => TB.encode_b3_list(fb),
    SolveFast.decode_fb5(SolveFast.encode_fb5(c0, c1, c2, c3, c4)),
    c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))),
    FF5.FF5.decode_encode(c0, c1, c2, c3, c4))

def TB.fb5_of_b3_encode(+c0: Feedback.Color, +c1: Feedback.Color, +c2: Feedback.Color,
    +c3: Feedback.Color, +c4: Feedback.Color) ->
  {TB.fb5_of_b3(TB.encode_b3(c0, c1, c2, c3, c4))
   == SolveFast.encode_fb5(c0, c1, c2, c3, c4) : U32}:
  Equal.cong(+List<Feedback.Color>, U32, fb => FF5.FF5.encode_fb5_list(fb),
    TB.decode_b3(TB.encode_b3(c0, c1, c2, c3, c4)),
    c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))),
    TB.decode_encode_b3(c0, c1, c2, c3, c4))

def TB.b3_of_fb5_list(+fb: +List<Feedback.Color>,
    +h5: {FF5.FF5.is_fb5(fb) == True{} : Bool}) ->
  {TB.b3_of_fb5(FF5.FF5.encode_fb5_list(fb)) == TB.encode_b3_list(fb) : U32}:
  Equal.cong(+List<Feedback.Color>, U32, f => TB.encode_b3_list(f),
    SolveFast.decode_fb5(FF5.FF5.encode_fb5_list(fb)), fb,
    FF5.FF5.decode_encode_list(fb, h5))

def TB.fb5_of_b3_list(+fb: +List<Feedback.Color>,
    +h5: {FF5.FF5.is_fb5(fb) == True{} : Bool}) ->
  {TB.fb5_of_b3(TB.encode_b3_list(fb)) == FF5.FF5.encode_fb5_list(fb) : U32}:
  Equal.cong(+List<Feedback.Color>, U32, f => FF5.FF5.encode_fb5_list(f),
    TB.decode_b3(TB.encode_b3_list(fb)), fb,
    TB.decode_encode_b3_list(fb, h5))

def TB.resp_decode_eq(+gp: U32, +sp: U32) ->
  {TB.decode_b3(TB.resp_words(gp, sp))
   == Feedback.feedback(TB.unpack_nat(gp), TB.unpack_nat(sp)) : +List<Feedback.Color>}:
  +g0 = U32.to_nat(T.fld(gp, 20n))
  +g1 = U32.to_nat(T.fld(gp, 15n))
  +g2 = U32.to_nat(T.fld(gp, 10n))
  +g3 = U32.to_nat(T.fld(gp, 5n))
  +g4 = U32.to_nat(T.fld(gp, 0n))
  +s0 = U32.to_nat(T.fld(sp, 20n))
  +s1 = U32.to_nat(T.fld(sp, 15n))
  +s2 = U32.to_nat(T.fld(sp, 10n))
  +s3 = U32.to_nat(T.fld(sp, 5n))
  +s4 = U32.to_nat(T.fld(sp, 0n))
  +fb = Feedback.feedback(TB.unpack_nat(gp), TB.unpack_nat(sp))
  Equal.trans(+List<Feedback.Color>,
    TB.decode_b3(TB.resp_words(gp, sp)),
    TB.decode_b3(TB.encode_b3_list(fb)),
    fb,
    Equal.cong(U32, +List<Feedback.Color>, u => TB.decode_b3(u),
      TB.resp_words(gp, sp), TB.encode_b3_list(fb), TB.resp_words_eq(gp, sp)),
    TB.decode_encode_b3_list(fb,
      FF5.FF5.feedback_len5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4)))

def TB.resp_eq_b3_of_fb5(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +s0: Nat, +s1: Nat, +s2: Nat, +s3: Nat, +s4: Nat,
    +hg0: {Nat.is_lt(g0, 32n) == True{} : Bool},
    +hg1: {Nat.is_lt(g1, 32n) == True{} : Bool},
    +hg2: {Nat.is_lt(g2, 32n) == True{} : Bool},
    +hg3: {Nat.is_lt(g3, 32n) == True{} : Bool},
    +hg4: {Nat.is_lt(g4, 32n) == True{} : Bool},
    +hs0: {Nat.is_lt(s0, 32n) == True{} : Bool},
    +hs1: {Nat.is_lt(s1, 32n) == True{} : Bool},
    +hs2: {Nat.is_lt(s2, 32n) == True{} : Bool},
    +hs3: {Nat.is_lt(s3, 32n) == True{} : Bool},
    +hs4: {Nat.is_lt(s4, 32n) == True{} : Bool}) ->
  {TB.resp_words(
     T.pack5(U32.from_nat(g0), U32.from_nat(g1), U32.from_nat(g2), U32.from_nat(g3), U32.from_nat(g4)),
     T.pack5(U32.from_nat(s0), U32.from_nat(s1), U32.from_nat(s2), U32.from_nat(s3), U32.from_nat(s4)))
   == TB.b3_of_fb5(SolveFast.feedback_code5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4)) : U32}:
  +gw : +List<Nat> = g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{}))))
  +sw : +List<Nat> = s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))
  +fb = Feedback.feedback(gw, sw)
  +h5 = FF5.FF5.feedback_len5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4)
  Equal.trans(U32,
    TB.resp_words(
      T.pack5(U32.from_nat(g0), U32.from_nat(g1), U32.from_nat(g2), U32.from_nat(g3), U32.from_nat(g4)),
      T.pack5(U32.from_nat(s0), U32.from_nat(s1), U32.from_nat(s2), U32.from_nat(s3), U32.from_nat(s4))),
    TB.encode_b3_list(fb),
    TB.b3_of_fb5(SolveFast.feedback_code5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4)),
    TB.resp_nat_words(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4,
      hg0, hg1, hg2, hg3, hg4, hs0, hs1, hs2, hs3, hs4),
    Equal.trans(U32,
      TB.encode_b3_list(fb),
      TB.b3_of_fb5(FF5.FF5.encode_fb5_list(fb)),
      TB.b3_of_fb5(SolveFast.feedback_code5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4)),
      Equal.sym(U32, TB.b3_of_fb5(FF5.FF5.encode_fb5_list(fb)), TB.encode_b3_list(fb),
        TB.b3_of_fb5_list(fb, h5)),
      Equal.cong(U32, U32, u => TB.b3_of_fb5(u),
        FF5.FF5.encode_fb5_list(fb),
        SolveFast.feedback_code5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
        Equal.sym(U32,
          SolveFast.feedback_code5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
          FF5.FF5.encode_fb5_list(fb),
          FF5.FF5.feedback_code5_eq(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4)))))

def TB.fb5_of_b3_resp(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +s0: Nat, +s1: Nat, +s2: Nat, +s3: Nat, +s4: Nat,
    +hg0: {Nat.is_lt(g0, 32n) == True{} : Bool},
    +hg1: {Nat.is_lt(g1, 32n) == True{} : Bool},
    +hg2: {Nat.is_lt(g2, 32n) == True{} : Bool},
    +hg3: {Nat.is_lt(g3, 32n) == True{} : Bool},
    +hg4: {Nat.is_lt(g4, 32n) == True{} : Bool},
    +hs0: {Nat.is_lt(s0, 32n) == True{} : Bool},
    +hs1: {Nat.is_lt(s1, 32n) == True{} : Bool},
    +hs2: {Nat.is_lt(s2, 32n) == True{} : Bool},
    +hs3: {Nat.is_lt(s3, 32n) == True{} : Bool},
    +hs4: {Nat.is_lt(s4, 32n) == True{} : Bool}) ->
  {TB.fb5_of_b3(TB.resp_words(
     T.pack5(U32.from_nat(g0), U32.from_nat(g1), U32.from_nat(g2), U32.from_nat(g3), U32.from_nat(g4)),
     T.pack5(U32.from_nat(s0), U32.from_nat(s1), U32.from_nat(s2), U32.from_nat(s3), U32.from_nat(s4))))
   == SolveFast.feedback_code5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4) : U32}:
  +gw : +List<Nat> = g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{}))))
  +sw : +List<Nat> = s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))
  +fb = Feedback.feedback(gw, sw)
  +h5 = FF5.FF5.feedback_len5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4)
  Equal.trans(U32,
    TB.fb5_of_b3(TB.resp_words(
      T.pack5(U32.from_nat(g0), U32.from_nat(g1), U32.from_nat(g2), U32.from_nat(g3), U32.from_nat(g4)),
      T.pack5(U32.from_nat(s0), U32.from_nat(s1), U32.from_nat(s2), U32.from_nat(s3), U32.from_nat(s4)))),
    TB.fb5_of_b3(TB.encode_b3_list(fb)),
    SolveFast.feedback_code5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
    Equal.cong(U32, U32, u => TB.fb5_of_b3(u),
      TB.resp_words(
        T.pack5(U32.from_nat(g0), U32.from_nat(g1), U32.from_nat(g2), U32.from_nat(g3), U32.from_nat(g4)),
        T.pack5(U32.from_nat(s0), U32.from_nat(s1), U32.from_nat(s2), U32.from_nat(s3), U32.from_nat(s4))),
      TB.encode_b3_list(fb),
      TB.resp_nat_words(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4,
        hg0, hg1, hg2, hg3, hg4, hs0, hs1, hs2, hs3, hs4)),
    Equal.trans(U32,
      TB.fb5_of_b3(TB.encode_b3_list(fb)),
      FF5.FF5.encode_fb5_list(fb),
      SolveFast.feedback_code5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
      TB.fb5_of_b3_list(fb, h5),
      Equal.sym(U32,
        SolveFast.feedback_code5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
        FF5.FF5.encode_fb5_list(fb),
        FF5.FF5.feedback_code5_eq(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4))))

def TB.encode_b3_list_lt_243(+fb: +List<Feedback.Color>,
    +h5: {FF5.FF5.is_fb5(fb) == True{} : Bool}) ->
  {U32.is_lt(TB.encode_b3_list(fb), 243) == True{} : Bool}:
  match fb:
    case Nil{}:
      Empty.absurd({U32.is_lt(TB.encode_b3_list(Nil{}), 243) == True{} : Bool},
        Logic.Proof.false_ne_true(h5))
    case Con{+c0, +t1}:
      match t1:
        case Nil{}:
          Empty.absurd({U32.is_lt(TB.encode_b3_list(c0 <> Nil{}), 243) == True{} : Bool},
            Logic.Proof.false_ne_true(h5))
        case Con{+c1, +t2}:
          match t2:
            case Nil{}:
              Empty.absurd({U32.is_lt(TB.encode_b3_list(c0 <> (c1 <> Nil{})), 243) == True{} : Bool},
                Logic.Proof.false_ne_true(h5))
            case Con{+c2, +t3}:
              match t3:
                case Nil{}:
                  Empty.absurd({U32.is_lt(TB.encode_b3_list(c0 <> (c1 <> (c2 <> Nil{}))), 243) == True{} : Bool},
                    Logic.Proof.false_ne_true(h5))
                case Con{+c3, +t4}:
                  match t4:
                    case Nil{}:
                      Empty.absurd({U32.is_lt(TB.encode_b3_list(c0 <> (c1 <> (c2 <> (c3 <> Nil{})))), 243) == True{} : Bool},
                        Logic.Proof.false_ne_true(h5))
                    case Con{+c4, +t5}:
                      match t5:
                        case Nil{}:
                          TB.encode_b3_lt_243(c0, c1, c2, c3, c4)
                        case Con{+c5, +t6}:
                          Empty.absurd(
                            {U32.is_lt(TB.encode_b3_list(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> (c5 <> t6)))))), 243) == True{} : Bool},
                            Logic.Proof.false_ne_true(h5))

def TB.resp_lt_243(+gp: U32, +sp: U32) ->
  {U32.is_lt(TB.resp_words(gp, sp), 243) == True{} : Bool}:
  +g0 = U32.to_nat(T.fld(gp, 20n))
  +g1 = U32.to_nat(T.fld(gp, 15n))
  +g2 = U32.to_nat(T.fld(gp, 10n))
  +g3 = U32.to_nat(T.fld(gp, 5n))
  +g4 = U32.to_nat(T.fld(gp, 0n))
  +s0 = U32.to_nat(T.fld(sp, 20n))
  +s1 = U32.to_nat(T.fld(sp, 15n))
  +s2 = U32.to_nat(T.fld(sp, 10n))
  +s3 = U32.to_nat(T.fld(sp, 5n))
  +s4 = U32.to_nat(T.fld(sp, 0n))
  +fb = Feedback.feedback(TB.unpack_nat(gp), TB.unpack_nat(sp))
  Equal.trans(Bool,
    U32.is_lt(TB.resp_words(gp, sp), 243),
    U32.is_lt(TB.encode_b3_list(fb), 243),
    True{},
    Equal.cong(U32, Bool, u => U32.is_lt(u, 243),
      TB.resp_words(gp, sp), TB.encode_b3_list(fb), TB.resp_words_eq(gp, sp)),
    TB.encode_b3_list_lt_243(fb,
      FF5.FF5.feedback_len5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4)))

def TB.b3_eq_iff_fb5_case(+u: U32, +v: U32, +a: U32, +b: U32,
    eq1: Bool, eq2: Bool,
    +he1: {eq1 == U32.is_eq(u, v) : Bool},
    +he2: {eq2 == U32.is_eq(a, b) : Bool},
    +hu: {TB.fb5_of_b3(u) == a : U32},
    +hv: {TB.fb5_of_b3(v) == b : U32},
    +ha: {TB.b3_of_fb5(a) == u : U32},
    +hb: {TB.b3_of_fb5(b) == v : U32}) ->
  {eq1 == eq2 : Bool}:
  match eq1 eq2:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      +euv : {u == v : U32} =
        Arr.Arr.u32_is_eq_true(u, v, Equal.sym(Bool, True{}, U32.is_eq(u, v), he1))
      +eab : {a == b : U32} =
        Equal.trans(U32, a, TB.fb5_of_b3(u), b,
          Equal.sym(U32, TB.fb5_of_b3(u), a, hu),
          Equal.trans(U32, TB.fb5_of_b3(u), TB.fb5_of_b3(v), b,
            Equal.cong(U32, U32, x => TB.fb5_of_b3(x), u, v, euv), hv))
      +et : {U32.is_eq(a, b) == True{} : Bool} =
        Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(b, b), True{},
          Equal.cong(U32, Bool, x => U32.is_eq(x, b), a, b, eab),
          Arr.Arr.u32_is_eq_refl(b))
      Empty.absurd({True{} == False{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, U32.is_eq(a, b), True{}, he2, et)))
    case False{} True{}:
      +eab : {a == b : U32} =
        Arr.Arr.u32_is_eq_true(a, b, Equal.sym(Bool, True{}, U32.is_eq(a, b), he2))
      +euv : {u == v : U32} =
        Equal.trans(U32, u, TB.b3_of_fb5(a), v,
          Equal.sym(U32, TB.b3_of_fb5(a), u, ha),
          Equal.trans(U32, TB.b3_of_fb5(a), TB.b3_of_fb5(b), v,
            Equal.cong(U32, U32, x => TB.b3_of_fb5(x), a, b, eab), hb))
      +et : {U32.is_eq(u, v) == True{} : Bool} =
        Equal.trans(Bool, U32.is_eq(u, v), U32.is_eq(v, v), True{},
          Equal.cong(U32, Bool, x => U32.is_eq(x, v), u, v, euv),
          Arr.Arr.u32_is_eq_refl(v))
      Empty.absurd({False{} == True{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, U32.is_eq(u, v), True{}, he1, et)))

def TB.b3_eq_iff_fb_eq(+fb1: +List<Feedback.Color>, +fb2: +List<Feedback.Color>,
    +h1: {FF5.FF5.is_fb5(fb1) == True{} : Bool},
    +h2: {FF5.FF5.is_fb5(fb2) == True{} : Bool}) ->
  {U32.is_eq(TB.encode_b3_list(fb1), TB.encode_b3_list(fb2))
   == Feedback.feedback_eq(fb1, fb2) : Bool}:
  Equal.trans(Bool,
    U32.is_eq(TB.encode_b3_list(fb1), TB.encode_b3_list(fb2)),
    U32.is_eq(FF5.FF5.encode_fb5_list(fb1), FF5.FF5.encode_fb5_list(fb2)),
    Feedback.feedback_eq(fb1, fb2),
    TB.b3_eq_iff_fb5_case(
      TB.encode_b3_list(fb1), TB.encode_b3_list(fb2),
      FF5.FF5.encode_fb5_list(fb1), FF5.FF5.encode_fb5_list(fb2),
      U32.is_eq(TB.encode_b3_list(fb1), TB.encode_b3_list(fb2)),
      U32.is_eq(FF5.FF5.encode_fb5_list(fb1), FF5.FF5.encode_fb5_list(fb2)),
      {==}, {==},
      TB.fb5_of_b3_list(fb1, h1), TB.fb5_of_b3_list(fb2, h2),
      TB.b3_of_fb5_list(fb1, h1), TB.b3_of_fb5_list(fb2, h2)),
    FF5.FF5.code_eq_iff_fb_eq(fb1, fb2, h1, h2))

def TB.resp_is_121_eq(+gp: U32, +sp: U32) ->
  {U32.is_eq(TB.resp_words(gp, sp), 121)
   == Feedback.word_eq(TB.unpack_nat(gp), TB.unpack_nat(sp)) : Bool}:
  +g0 = U32.to_nat(T.fld(gp, 20n))
  +g1 = U32.to_nat(T.fld(gp, 15n))
  +g2 = U32.to_nat(T.fld(gp, 10n))
  +g3 = U32.to_nat(T.fld(gp, 5n))
  +g4 = U32.to_nat(T.fld(gp, 0n))
  +s0 = U32.to_nat(T.fld(sp, 20n))
  +s1 = U32.to_nat(T.fld(sp, 15n))
  +s2 = U32.to_nat(T.fld(sp, 10n))
  +s3 = U32.to_nat(T.fld(sp, 5n))
  +s4 = U32.to_nat(T.fld(sp, 0n))
  +gw = TB.unpack_nat(gp)
  +sw = TB.unpack_nat(sp)
  +fb = Feedback.feedback(gw, sw)
  +h5 = FF5.FF5.feedback_len5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4)
  +g5 : +List<Feedback.Color> = Feedback.Green{} <> (Feedback.Green{} <> (Feedback.Green{}
        <> (Feedback.Green{} <> (Feedback.Green{} <> Nil{}))))
  +e1 : {U32.is_eq(TB.resp_words(gp, sp), 121)
         == U32.is_eq(TB.encode_b3_list(fb), TB.encode_b3_list(g5)) : Bool} =
    Equal.cong(U32, Bool, u => U32.is_eq(u, 121),
      TB.resp_words(gp, sp), TB.encode_b3_list(fb), TB.resp_words_eq(gp, sp))
  +e2 : {U32.is_eq(TB.encode_b3_list(fb), TB.encode_b3_list(g5))
         == U32.is_eq(FF5.FF5.encode_fb5_list(fb), 682) : Bool} =
    TB.b3_eq_iff_fb5_case(
      TB.encode_b3_list(fb), TB.encode_b3_list(g5),
      FF5.FF5.encode_fb5_list(fb), FF5.FF5.encode_fb5_list(g5),
      U32.is_eq(TB.encode_b3_list(fb), TB.encode_b3_list(g5)),
      U32.is_eq(FF5.FF5.encode_fb5_list(fb), FF5.FF5.encode_fb5_list(g5)),
      {==}, {==},
      TB.fb5_of_b3_list(fb, h5), TB.fb5_of_b3_list(g5, {==}),
      TB.b3_of_fb5_list(fb, h5), TB.b3_of_fb5_list(g5, {==}))
  +e3 : {U32.is_eq(FF5.FF5.encode_fb5_list(fb), 682)
         == U32.is_eq(SolveFast.feedback_code5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4), 682) : Bool} =
    Equal.cong(U32, Bool, u => U32.is_eq(u, 682),
      FF5.FF5.encode_fb5_list(fb),
      SolveFast.feedback_code5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
      Equal.sym(U32,
        SolveFast.feedback_code5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4),
        FF5.FF5.encode_fb5_list(fb),
        FF5.FF5.feedback_code5_eq(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4)))
  Equal.trans(Bool,
    U32.is_eq(TB.resp_words(gp, sp), 121),
    U32.is_eq(FF5.FF5.encode_fb5_list(fb), 682),
    Feedback.word_eq(gw, sw),
    Equal.trans(Bool,
      U32.is_eq(TB.resp_words(gp, sp), 121),
      U32.is_eq(TB.encode_b3_list(fb), TB.encode_b3_list(g5)),
      U32.is_eq(FF5.FF5.encode_fb5_list(fb), 682), e1, e2),
    Equal.trans(Bool,
      U32.is_eq(FF5.FF5.encode_fb5_list(fb), 682),
      U32.is_eq(SolveFast.feedback_code5(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4), 682),
      Feedback.word_eq(gw, sw),
      e3, FF5.FF5.code5_is_682_eq(g0, g1, g2, g3, g4, s0, s1, s2, s3, s4)))

# ---------------------------------------------------------------------------
# Section 7: Layout and index arithmetic for `fill_fb`
# ---------------------------------------------------------------------------

def TB.u32_add_zero_r(+u: U32) -> {U32.add(u, 0) == u : U32}:
  match u:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.adc(32n, w, Word.zero(32n), False{}, False{}), w,
        FA.FA.add_zero_r(32n, w))

def TB.succ_le_of_lt(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_le(1n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      NatProof.Nat.is_le_zero_l(bp)
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(1n+(1n+ap), 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      TB.succ_le_of_lt(ap, bp, h)

def TB.lt_of_succ_le(+a: Nat, +b: Nat,
    +h: {Nat.is_le(1n+a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_lt(1n+ap, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      TB.lt_of_succ_le(ap, bp, h)

def TB.lt_succ_eq(+j: Nat, +k: Nat,
    +h1: {Nat.is_lt(j, 1n+k) == True{} : Bool},
    +h2: {Nat.is_lt(j, k) == False{} : Bool}) -> {j == k : Nat}:
  match j k:
    case 0n 0n:
      {==}
    case 0n 1n+kp:
      Empty.absurd({0n == 1n+kp : Nat},
        Logic.Proof.false_ne_true(Equal.sym(Bool, True{}, False{}, h2)))
    case 1n+jp 0n:
      Empty.absurd({1n+jp == 0n : Nat},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Nat.is_lt(jp, 0n), True{},
          Equal.sym(Bool, Nat.is_lt(jp, 0n), False{}, FT.FT.nat_lt_zero_false(jp)), h1)))
    case 1n+jp 1n+kp:
      Equal.cong(Nat, Nat, x => 1n+x, jp, kp, TB.lt_succ_eq(jp, kp, h1, h2))

def TB.lt_of_le_ne(+a: Nat, +b: Nat,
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
      TB.lt_of_le_ne(ap, bp, hle, hne)

def TB.nat_mul_le_l(+a: Nat, +b: Nat, +c: Nat,
    +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(a, c), Nat.mul(b, c)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      NatProof.Nat.is_le_zero_l(Nat.mul(1n+bp, c))
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(Nat.mul(1n+ap, c), 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      FT.FT.nat_add_le_add(c, c, Nat.mul(ap, c), Nat.mul(bp, c),
        NatProof.Nat.is_le_refl(c), TB.nat_mul_le_l(ap, bp, c, h))

def TB.fb_cell_lt_prod(+g: Nat, +gg: Nat, +i: Nat, +c: Nat,
    +hg: {Nat.is_lt(g, gg) == True{} : Bool},
    +hi: {Nat.is_lt(i, c) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.mul(g, c), i), Nat.mul(gg, c)) == True{} : Bool}:
  +h1 : {Nat.is_lt(Nat.add(Nat.mul(g, c), i), Nat.add(Nat.mul(g, c), c)) == True{} : Bool} =
    FT.FT.nat_lt_add_l(i, c, Nat.mul(g, c), hi)
  +h2 : {Nat.is_lt(Nat.add(Nat.mul(g, c), i), Nat.mul(1n+g, c)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(Nat.mul(g, c), i), Nat.mul(1n+g, c)),
      Nat.is_lt(Nat.add(Nat.mul(g, c), i), Nat.add(Nat.mul(g, c), c)),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.mul(g, c), i), z),
        Nat.add(c, Nat.mul(g, c)), Nat.add(Nat.mul(g, c), c),
        NatProof.NatPrf.add_comm(c, Nat.mul(g, c))),
      h1)
  +h3 : {Nat.is_le(Nat.mul(1n+g, c), Nat.mul(gg, c)) == True{} : Bool} =
    TB.nat_mul_le_l(1n+g, gg, c, TB.succ_le_of_lt(g, gg, hg))
  NatProof.Nat.is_lt_le_trans(Nat.add(Nat.mul(g, c), i),
    Nat.mul(1n+g, c), Nat.mul(gg, c), h2, h3)

def TB.u32_zero_from_of_lt(+k: Nat, +a: U32, +b: U32,
    +hlt: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(k, b) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(k, a) == True{} : Bool}:
  +hbp : {Nat.is_lt(U32.to_nat(b), FT.FT.pow2(k)) == True{} : Bool} =
    FT.FT.u32_to_nat_zero_from(k, b, hzb)
  +hap : {Nat.is_lt(U32.to_nat(a), FT.FT.pow2(k)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(a), U32.to_nat(b), FT.FT.pow2(k),
      hlt, NatProof.Nat.is_le_of_lt(U32.to_nat(b), FT.FT.pow2(k), hbp))
  FT.FT.u32_zero_from_of_to_nat_lt(k, a, hap)

def TB.u32_lt_of_nat(+a: U32, +b: U32,
    +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)),
    True{}, FU.FU.u32_is_lt_nat(a, b), h)

def TB.nat_lt_of_u32(+a: U32, +b: U32,
    +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b),
    True{}, Equal.sym(Bool, U32.is_lt(a, b),
      Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_lt_nat(a, b)), h)

# Layout order lemmas from `G.layout_ok(c, gg)`:
# `off_z1 <= off_gpack`, `off_gpack + gg == off_cpack`, `off_cpack + c == off_gcls <= total_size`.
def TB.off_z1_le_gpack(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_z1(c, g)), U32.to_nat(G.off_gpack(c, g))) == True{} : Bool}:
  +h1 = GL.GL.le_next(G.off_z1(c, g), c, G.off_z2(c, g), GL.GL.off_z1_nat(c, g, h))
  +h2 = GL.GL.le_next(G.off_z2(c, g), c, G.off_cmask(c, g), GL.GL.off_z2_nat(c, g, h))
  +h3 = GL.GL.le_next(G.off_cmask(c, g), c, G.off_cat(c, g), GL.GL.off_cmask_nat(c, g, h))
  +h4 = GL.GL.le_next(G.off_cat(c, g), U32.mul(5, c), G.off_cdup(c, g), GL.GL.off_cat_nat(c, g, h))
  +h5 = GL.GL.le_next(G.off_cdup(c, g), c, G.off_c2g(c, g), GL.GL.off_cdup_nat(c, g, h))
  +h6 = GL.GL.le_next(G.off_c2g(c, g), c, G.off_gmask(c, g), GL.GL.off_c2g_nat(c, g, h))
  +h7 = GL.GL.le_next(G.off_gmask(c, g), g, G.off_gpack(c, g), GL.GL.off_gmask_nat(c, g, h))
  +h12 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, g)), U32.to_nat(G.off_z2(c, g)), U32.to_nat(G.off_cmask(c, g)), h1, h2)
  +h13 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, g)), U32.to_nat(G.off_cmask(c, g)), U32.to_nat(G.off_cat(c, g)), h12, h3)
  +h14 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, g)), U32.to_nat(G.off_cat(c, g)), U32.to_nat(G.off_cdup(c, g)), h13, h4)
  +h15 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, g)), U32.to_nat(G.off_cdup(c, g)), U32.to_nat(G.off_c2g(c, g)), h14, h5)
  +h16 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, g)), U32.to_nat(G.off_c2g(c, g)), U32.to_nat(G.off_gmask(c, g)), h15, h6)
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, g)), U32.to_nat(G.off_gmask(c, g)), U32.to_nat(G.off_gpack(c, g)), h16, h7)

def TB.off_z1_le_cpack(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_z1(c, g)), U32.to_nat(G.off_cpack(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, g)), U32.to_nat(G.off_gpack(c, g)),
    U32.to_nat(G.off_cpack(c, g)),
    TB.off_z1_le_gpack(c, g, h),
    GL.GL.le_next(G.off_gpack(c, g), g, G.off_cpack(c, g), GL.GL.off_gpack_nat(c, g, h)))

def TB.off_gcls_le_tot(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_gcls(c, g)), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  +h1 = GL.GL.le_next(G.off_gcls(c, g), g, G.off_hh(c, g), GL.GL.off_gcls_nat(c, g, h))
  +h2 = GL.GL.le_next(G.off_hh(c, g), G.hh_size(), G.off_cap(c, g), GL.GL.off_hh_nat(c, g, h))
  +h3 = GL.GL.le_next(G.off_cap(c, g), G.cap_size(c), G.off_tt(c, g), GL.GL.off_cap_nat(c, g, h))
  +h4 = NatProof.Nat.is_le_trans(
          U32.to_nat(G.off_tt(c, g)),
          Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
          U32.to_nat(G.off_wit(c, g)),
          FT.FT.nat_le_add_l(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
          GL.GL.order_tt_wit(c, g, h))
  +h5 = GL.GL.le_next(G.off_wit(c, g), G.wit_size(c), G.total_size(c, g), GL.GL.off_wit_nat(c, g, h))
  +h12 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_gcls(c, g)), U32.to_nat(G.off_hh(c, g)), U32.to_nat(G.off_cap(c, g)), h1, h2)
  +h13 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_gcls(c, g)), U32.to_nat(G.off_cap(c, g)), U32.to_nat(G.off_tt(c, g)), h12, h3)
  +h14 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_gcls(c, g)), U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.off_wit(c, g)), h13, h4)
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_gcls(c, g)), U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.total_size(c, g)), h14, h5)

def TB.off_cpack_le_tot(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cpack(c, g)), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_cpack(c, g)), U32.to_nat(G.off_gcls(c, g)),
    U32.to_nat(G.total_size(c, g)),
    GL.GL.le_next(G.off_cpack(c, g), c, G.off_gcls(c, g), GL.GL.off_cpack_nat(c, g, h)),
    TB.off_gcls_le_tot(c, g, h))

def TB.off_z1_le_tot(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_z1(c, g)), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, g)), U32.to_nat(G.off_cpack(c, g)),
    U32.to_nat(G.total_size(c, g)),
    TB.off_z1_le_cpack(c, g, h), TB.off_cpack_le_tot(c, g, h))

def TB.c_le_tot(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(c), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  +h1 : {Nat.is_le(U32.to_nat(c), U32.to_nat(G.off_gcls(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(U32.to_nat(c),
      Nat.add(U32.to_nat(G.off_cpack(c, g)), U32.to_nat(c)),
      U32.to_nat(G.off_gcls(c, g)),
      Equal.sym(Nat, U32.to_nat(G.off_gcls(c, g)),
        Nat.add(U32.to_nat(G.off_cpack(c, g)), U32.to_nat(c)),
        GL.GL.off_cpack_nat(c, g, h)),
      NatProof.Nat.is_le_add_self_l(U32.to_nat(G.off_cpack(c, g)), U32.to_nat(c)))
  NatProof.Nat.is_le_trans(U32.to_nat(c), U32.to_nat(G.off_gcls(c, g)),
    U32.to_nat(G.total_size(c, g)), h1, TB.off_gcls_le_tot(c, g, h))

def TB.g_le_tot(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(g), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  +h1 : {Nat.is_le(U32.to_nat(g), U32.to_nat(G.off_cpack(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(U32.to_nat(g),
      Nat.add(U32.to_nat(G.off_gpack(c, g)), U32.to_nat(g)),
      U32.to_nat(G.off_cpack(c, g)),
      Equal.sym(Nat, U32.to_nat(G.off_cpack(c, g)),
        Nat.add(U32.to_nat(G.off_gpack(c, g)), U32.to_nat(g)),
        GL.GL.off_gpack_nat(c, g, h)),
      NatProof.Nat.is_le_add_self_l(U32.to_nat(G.off_gpack(c, g)), U32.to_nat(g)))
  NatProof.Nat.is_le_trans(U32.to_nat(g), U32.to_nat(G.off_cpack(c, g)),
    U32.to_nat(G.total_size(c, g)), h1, TB.off_cpack_le_tot(c, g, h))

# Static configuration for `fill_fb`: array depth, layout check, array fit,
# and bit bounds on `gg` and `c` ensuring `g * c` fits without wrap.
type TB.FbCfg<-d: Nat, -c: U32, -gg: U32, -pg: Nat, -pc: Nat> is Data:
  FbCfg{
    hd_lt: {Nat.is_lt(d, 32n) == True{} : Bool},
    hlay: {G.layout_ok(c, gg) == True{} : Bool},
    hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    hpg: {Arr.Arr.u32_zero_from(pg, gg) == True{} : Bool},
    hpc: {Arr.Arr.u32_zero_from(pc, c) == True{} : Bool},
    hpq: {Nat.is_le(Nat.add(pg, pc), 31n) == True{} : Bool}
  }

def TB.cfg_z1_nat(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>) ->
  {U32.to_nat(G.off_z1(c, gg)) == Nat.mul(U32.to_nat(gg), U32.to_nat(c)) : Nat}:
  FbCfg{+hd_lt, +hlay, +hfit, +hpg, +hpc, +hpq} = cfg
  FM.FM.u32_mul_nat(gg, c, pg, pc, hpg, hpc, hpq)

def TB.cfg_from_nat_g(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +gn: Nat,
    +hgn: {Nat.is_le(gn, U32.to_nat(gg)) == True{} : Bool}) ->
  {U32.to_nat(U32.from_nat(gn)) == gn : Nat}:
  FbCfg{+hd_lt, +hlay, +hfit, +hpg, +hpc, +hpq} = cfg
  +hle : {Nat.is_le(gn, U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(gn, U32.to_nat(gg), U32.to_nat(G.total_size(c, gg)),
      hgn, TB.g_le_tot(c, gg, hlay))
  +hlt : {Nat.is_lt(gn, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(gn, U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d), hle, hfit)
  FT.FT.u32_to_nat_from_nat(d, gn, hd_lt, hlt)

def TB.cfg_from_nat_c(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +kn: Nat,
    +hkn: {Nat.is_le(kn, U32.to_nat(c)) == True{} : Bool}) ->
  {U32.to_nat(U32.from_nat(kn)) == kn : Nat}:
  FbCfg{+hd_lt, +hlay, +hfit, +hpg, +hpc, +hpq} = cfg
  +hle : {Nat.is_le(kn, U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(kn, U32.to_nat(c), U32.to_nat(G.total_size(c, gg)),
      hkn, TB.c_le_tot(c, gg, hlay))
  +hlt : {Nat.is_lt(kn, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(kn, U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d), hle, hfit)
  FT.FT.u32_to_nat_from_nat(d, kn, hd_lt, hlt)

def TB.fb_idx_nat(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +g: U32, +i: U32,
    +hg: {Nat.is_lt(U32.to_nat(g), U32.to_nat(gg)) == True{} : Bool},
    +hi: {Nat.is_lt(U32.to_nat(i), U32.to_nat(c)) == True{} : Bool}) ->
  {U32.to_nat(U32.add(U32.mul(g, c), i))
   == Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(i)) : Nat}:
  FbCfg{+hd_lt, +hlay, +hfit, +hpg, +hpc, +hpq} = cfg
  +hzg : {Arr.Arr.u32_zero_from(pg, g) == True{} : Bool} =
    TB.u32_zero_from_of_lt(pg, g, gg, hg, hpg)
  +emul : {U32.to_nat(U32.mul(g, c)) == Nat.mul(U32.to_nat(g), U32.to_nat(c)) : Nat} =
    FM.FM.u32_mul_nat(g, c, pg, pc, hzg, hpc, hpq)
  +ez1 : {U32.to_nat(G.off_z1(c, gg)) == Nat.mul(U32.to_nat(gg), U32.to_nat(c)) : Nat} =
    FM.FM.u32_mul_nat(gg, c, pg, pc, hpg, hpc, hpq)
  +hmul_le_z1 : {Nat.is_le(U32.to_nat(U32.mul(g, c)), U32.to_nat(G.off_z1(c, gg))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(U32.to_nat(U32.mul(g, c)), U32.to_nat(G.off_z1(c, gg))),
      Nat.is_le(Nat.mul(U32.to_nat(g), U32.to_nat(c)), Nat.mul(U32.to_nat(gg), U32.to_nat(c))),
      True{},
      Equal.trans(Bool,
        Nat.is_le(U32.to_nat(U32.mul(g, c)), U32.to_nat(G.off_z1(c, gg))),
        Nat.is_le(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(G.off_z1(c, gg))),
        Nat.is_le(Nat.mul(U32.to_nat(g), U32.to_nat(c)), Nat.mul(U32.to_nat(gg), U32.to_nat(c))),
        Equal.cong(Nat, Bool, z => Nat.is_le(z, U32.to_nat(G.off_z1(c, gg))),
          U32.to_nat(U32.mul(g, c)), Nat.mul(U32.to_nat(g), U32.to_nat(c)), emul),
        Equal.cong(Nat, Bool, z => Nat.is_le(Nat.mul(U32.to_nat(g), U32.to_nat(c)), z),
          U32.to_nat(G.off_z1(c, gg)), Nat.mul(U32.to_nat(gg), U32.to_nat(c)), ez1)),
      TB.nat_mul_le_l(U32.to_nat(g), U32.to_nat(gg), U32.to_nat(c),
        NatProof.Nat.is_le_of_lt(U32.to_nat(g), U32.to_nat(gg), hg)))
  +hmul30 : {U32.is_lt(U32.mul(g, c), 1073741824) == True{} : Bool} =
    TB.u32_lt_of_nat(U32.mul(g, c), 1073741824,
      NatProof.Nat.is_le_lt_trans(U32.to_nat(U32.mul(g, c)), U32.to_nat(G.off_z1(c, gg)),
        U32.to_nat(1073741824), hmul_le_z1,
        TB.nat_lt_of_u32(G.off_z1(c, gg), 1073741824, GL.GL.off_z1_lt(c, gg, hlay))))
  +hi30 : {U32.is_lt(i, 1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(i, c, 1073741824, TB.u32_lt_of_nat(i, c, hi), GL.GL.c_lt(c, gg, hlay))
  Equal.trans(Nat,
    U32.to_nat(U32.add(U32.mul(g, c), i)),
    Nat.add(U32.to_nat(U32.mul(g, c)), U32.to_nat(i)),
    Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(i)),
    GL.GL.add_nat(U32.mul(g, c), i, hmul30, hi30),
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(i)),
      U32.to_nat(U32.mul(g, c)), Nat.mul(U32.to_nat(g), U32.to_nat(c)), emul))

def TB.fb_idx_lt_z1(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +g: U32, +i: U32,
    +hg: {Nat.is_lt(U32.to_nat(g), U32.to_nat(gg)) == True{} : Bool},
    +hi: {Nat.is_lt(U32.to_nat(i), U32.to_nat(c)) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(U32.add(U32.mul(g, c), i)), U32.to_nat(G.off_z1(c, gg))) == True{} : Bool}:
  +eidx = TB.fb_idx_nat(d, c, gg, pg, pc, cfg, g, i, hg, hi)
  +ez1 = TB.cfg_z1_nat(d, c, gg, pg, pc, cfg)
  +hlt = TB.fb_cell_lt_prod(U32.to_nat(g), U32.to_nat(gg), U32.to_nat(i), U32.to_nat(c), hg, hi)
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(U32.add(U32.mul(g, c), i)), U32.to_nat(G.off_z1(c, gg))),
    Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(i)),
      Nat.mul(U32.to_nat(gg), U32.to_nat(c))),
    True{},
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(U32.mul(g, c), i)), U32.to_nat(G.off_z1(c, gg))),
      Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(i)),
        U32.to_nat(G.off_z1(c, gg))),
      Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(i)),
        Nat.mul(U32.to_nat(gg), U32.to_nat(c))),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(G.off_z1(c, gg))),
        U32.to_nat(U32.add(U32.mul(g, c), i)),
        Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(i)), eidx),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(i)), z),
        U32.to_nat(G.off_z1(c, gg)), Nat.mul(U32.to_nat(gg), U32.to_nat(c)), ez1)),
    hlt)

def TB.fb_idx_zf(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +g: U32, +i: U32,
    +hg: {Nat.is_lt(U32.to_nat(g), U32.to_nat(gg)) == True{} : Bool},
    +hi: {Nat.is_lt(U32.to_nat(i), U32.to_nat(c)) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, U32.add(U32.mul(g, c), i)) == True{} : Bool}:
  FbCfg{+hd_lt, +hlay, +hfit, +hpg, +hpc, +hpq} = cfg
  +hlt1 = TB.fb_idx_lt_z1(d, c, gg, pg, pc, cfg, g, i, hg, hi)
  +hlt2 = NatProof.Nat.is_lt_le_trans(
            U32.to_nat(U32.add(U32.mul(g, c), i)),
            U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.total_size(c, gg)),
            hlt1, TB.off_z1_le_tot(c, gg, hlay))
  FT.FT.u32_zero_from_of_to_nat_lt(d, U32.add(U32.mul(g, c), i),
    NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(U32.mul(g, c), i)),
      U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d), hlt2,
      NatProof.Nat.is_le_of_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d), hfit)))

def TB.gpack_cell_bounds(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +g: U32,
    +hg: {Nat.is_lt(U32.to_nat(g), U32.to_nat(gg)) == True{} : Bool}) ->
  Arr.Arr.DPair<{Nat.is_le(U32.to_nat(G.off_z1(c, gg)),
                           U32.to_nat(U32.add(G.off_gpack(c, gg), g))) == True{} : Bool},
    {Arr.Arr.u32_zero_from(d, U32.add(G.off_gpack(c, gg), g)) == True{} : Bool}>:
  FbCfg{+hd_lt, +hlay, +hfit, +hpg, +hpc, +hpq} = cfg
  +hg30 : {U32.is_lt(g, 1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(g, gg, 1073741824, TB.u32_lt_of_nat(g, gg, hg), GL.GL.g_lt(c, gg, hlay))
  +hadd : {U32.to_nat(U32.add(G.off_gpack(c, gg), g))
           == Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(g)) : Nat} =
    GL.GL.add_nat(G.off_gpack(c, gg), g, GL.GL.off_gpack_lt(c, gg, hlay), hg30)
  +hge1 : {Nat.is_le(U32.to_nat(G.off_gpack(c, gg)),
                     U32.to_nat(U32.add(G.off_gpack(c, gg), g))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_gpack(c, gg)),
      Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(g)),
      U32.to_nat(U32.add(G.off_gpack(c, gg), g)),
      Equal.sym(Nat, U32.to_nat(U32.add(G.off_gpack(c, gg), g)),
        Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(g)), hadd),
      FT.FT.nat_le_add_l(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(g)))
  +hge : {Nat.is_le(U32.to_nat(G.off_z1(c, gg)),
                    U32.to_nat(U32.add(G.off_gpack(c, gg), g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_gpack(c, gg)),
      U32.to_nat(U32.add(G.off_gpack(c, gg), g)),
      TB.off_z1_le_gpack(c, gg, hlay), hge1)
  +hup : {Nat.is_lt(U32.to_nat(U32.add(G.off_gpack(c, gg), g)),
                    Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(gg))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(G.off_gpack(c, gg), g)),
        Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(gg))),
      Nat.is_lt(Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(g)),
        Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(gg))),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(gg))),
        U32.to_nat(U32.add(G.off_gpack(c, gg), g)),
        Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(g)), hadd),
      FT.FT.nat_lt_add_l(U32.to_nat(g), U32.to_nat(gg), U32.to_nat(G.off_gpack(c, gg)), hg))
  +hlt_cp : {Nat.is_lt(U32.to_nat(U32.add(G.off_gpack(c, gg), g)),
                       U32.to_nat(G.off_cpack(c, gg))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(G.off_gpack(c, gg), g)), U32.to_nat(G.off_cpack(c, gg))),
      Nat.is_lt(U32.to_nat(U32.add(G.off_gpack(c, gg), g)),
        Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(gg))),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.add(G.off_gpack(c, gg), g)), z),
        U32.to_nat(G.off_cpack(c, gg)),
        Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(gg)),
        GL.GL.off_gpack_nat(c, gg, hlay)),
      hup)
  +hlt_tot : {Nat.is_lt(U32.to_nat(U32.add(G.off_gpack(c, gg), g)),
                        U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(G.off_gpack(c, gg), g)),
      U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(G.total_size(c, gg)),
      hlt_cp, TB.off_cpack_le_tot(c, gg, hlay))
  +hzf : {Arr.Arr.u32_zero_from(d, U32.add(G.off_gpack(c, gg), g)) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d, U32.add(G.off_gpack(c, gg), g),
      NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(G.off_gpack(c, gg), g)),
        U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d), hlt_tot,
        NatProof.Nat.is_le_of_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d), hfit)))
  Arr.DPair{hge, hzf}

def TB.cpack_cell_bounds(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +i: U32,
    +hi: {Nat.is_lt(U32.to_nat(i), U32.to_nat(c)) == True{} : Bool}) ->
  Arr.Arr.DPair<{Nat.is_le(U32.to_nat(G.off_z1(c, gg)),
                           U32.to_nat(U32.add(G.off_cpack(c, gg), i))) == True{} : Bool},
    {Arr.Arr.u32_zero_from(d, U32.add(G.off_cpack(c, gg), i)) == True{} : Bool}>:
  FbCfg{+hd_lt, +hlay, +hfit, +hpg, +hpc, +hpq} = cfg
  +hi30 : {U32.is_lt(i, 1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(i, c, 1073741824, TB.u32_lt_of_nat(i, c, hi), GL.GL.c_lt(c, gg, hlay))
  +hadd : {U32.to_nat(U32.add(G.off_cpack(c, gg), i))
           == Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(i)) : Nat} =
    GL.GL.add_nat(G.off_cpack(c, gg), i, GL.GL.off_cpack_lt(c, gg, hlay), hi30)
  +hge1 : {Nat.is_le(U32.to_nat(G.off_cpack(c, gg)),
                     U32.to_nat(U32.add(G.off_cpack(c, gg), i))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_cpack(c, gg)),
      Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(i)),
      U32.to_nat(U32.add(G.off_cpack(c, gg), i)),
      Equal.sym(Nat, U32.to_nat(U32.add(G.off_cpack(c, gg), i)),
        Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(i)), hadd),
      FT.FT.nat_le_add_l(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(i)))
  +hge : {Nat.is_le(U32.to_nat(G.off_z1(c, gg)),
                    U32.to_nat(U32.add(G.off_cpack(c, gg), i))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(G.off_cpack(c, gg)),
      U32.to_nat(U32.add(G.off_cpack(c, gg), i)),
      TB.off_z1_le_cpack(c, gg, hlay), hge1)
  +hup : {Nat.is_lt(U32.to_nat(U32.add(G.off_cpack(c, gg), i)),
                    Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(c))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(G.off_cpack(c, gg), i)),
        Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(c))),
      Nat.is_lt(Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(i)),
        Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(c))),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(c))),
        U32.to_nat(U32.add(G.off_cpack(c, gg), i)),
        Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(i)), hadd),
      FT.FT.nat_lt_add_l(U32.to_nat(i), U32.to_nat(c), U32.to_nat(G.off_cpack(c, gg)), hi))
  +hlt_gc : {Nat.is_lt(U32.to_nat(U32.add(G.off_cpack(c, gg), i)),
                       U32.to_nat(G.off_gcls(c, gg))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(G.off_cpack(c, gg), i)), U32.to_nat(G.off_gcls(c, gg))),
      Nat.is_lt(U32.to_nat(U32.add(G.off_cpack(c, gg), i)),
        Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(c))),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.add(G.off_cpack(c, gg), i)), z),
        U32.to_nat(G.off_gcls(c, gg)),
        Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(c)),
        GL.GL.off_cpack_nat(c, gg, hlay)),
      hup)
  +hlt_tot : {Nat.is_lt(U32.to_nat(U32.add(G.off_cpack(c, gg), i)),
                        U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(G.off_cpack(c, gg), i)),
      U32.to_nat(G.off_gcls(c, gg)), U32.to_nat(G.total_size(c, gg)),
      hlt_gc, TB.off_gcls_le_tot(c, gg, hlay))
  +hzf : {Arr.Arr.u32_zero_from(d, U32.add(G.off_cpack(c, gg), i)) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d, U32.add(G.off_cpack(c, gg), i),
      NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(G.off_cpack(c, gg), i)),
        U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d), hlt_tot,
        NatProof.Nat.is_le_of_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d), hfit)))
  Arr.DPair{hge, hzf}

# ---------------------------------------------------------------------------
# Section 8: Pure view model for `fill_fb` (depth, frame, and cell reads)
# ---------------------------------------------------------------------------

def TB.u32_to_nat_inj(+a: U32, +b: U32,
    +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  +hn : {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)),
      Nat.is_eq(U32.to_nat(b), U32.to_nat(b)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_eq(z, U32.to_nat(b)),
        U32.to_nat(a), U32.to_nat(b), e),
      TB.nat_eq_refl(U32.to_nat(b)))
  Arr.Arr.u32_is_eq_true(a, b,
    Equal.trans(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)),
      True{}, FU.FU.u32_is_eq_nat(a, b), hn))

def TB.fb_row(+t: EV.EV.Tr, +m0: EV.EV.Tr, +c: U32, +gg: U32, +g: U32,
    k: Nat) -> EV.EV.Tr:
  match k:
    case 0n:
      t
    case 1n++j:
      +iu = U32.from_nat(j)
      EV.EV.vset(TB.fb_row(t, m0, c, gg, g, j),
        U32.add(U32.mul(g, c), iu),
        TB.resp_words(
          EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
          EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), iu))))

def TB.fb_rows(+t: EV.EV.Tr, +m0: EV.EV.Tr, +c: U32, +gg: U32,
    n: Nat) -> EV.EV.Tr:
  match n:
    case 0n:
      t
    case 1n++gn:
      TB.fb_row(TB.fb_rows(t, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), U32.to_nat(c))

def TB.fb_row_depth(+d: Nat, +t: EV.EV.Tr, +m0: EV.EV.Tr, +c: U32, +gg: U32,
    +g: U32, k: Nat, +hd: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, TB.fb_row(t, m0, c, gg, g, k)):
  match k:
    case 0n:
      hd
    case 1n++j:
      +iu = U32.from_nat(j)
      EV.EV.tdepth_vset(d, TB.fb_row(t, m0, c, gg, g, j),
        U32.add(U32.mul(g, c), iu),
        TB.resp_words(
          EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
          EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), iu))),
        TB.fb_row_depth(d, t, m0, c, gg, g, j, hd))

def TB.fb_rows_depth(+d: Nat, +t: EV.EV.Tr, +m0: EV.EV.Tr, +c: U32, +gg: U32,
    n: Nat, +hd: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, TB.fb_rows(t, m0, c, gg, n)):
  match n:
    case 0n:
      hd
    case 1n++gn:
      TB.fb_row_depth(d, TB.fb_rows(t, m0, c, gg, gn), m0, c, gg,
        U32.from_nat(gn), U32.to_nat(c),
        TB.fb_rows_depth(d, t, m0, c, gg, gn, hd))

def TB.cfg_d_lt(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>) ->
  {Nat.is_lt(d, 32n) == True{} : Bool}:
  FbCfg{+hd_lt, +hlay, +hfit, +hpg, +hpc, +hpq} = cfg
  hd_lt

def TB.fb_row_frame_lt(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +t: EV.EV.Tr, +m0: EV.EV.Tr,
    +hd: EV.EV.TDepth(d, t), +g: U32, k: Nat, +x: U32,
    +hg: {Nat.is_lt(U32.to_nat(g), U32.to_nat(gg)) == True{} : Bool},
    +hk: {Nat.is_le(k, U32.to_nat(c)) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hxl: {Nat.is_lt(U32.to_nat(x), Nat.mul(U32.to_nat(g), U32.to_nat(c))) == True{} : Bool}) ->
  {EV.EV.vget(TB.fb_row(t, m0, c, gg, g, k), x) == EV.EV.vget(t, x) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      +hd_lt = TB.cfg_d_lt(d, c, gg, pg, pc, cfg)
      +hj_lt_c : {Nat.is_lt(j, U32.to_nat(c)) == True{} : Bool} =
        TB.lt_of_succ_le(j, U32.to_nat(c), hk)
      +hj_le_c : {Nat.is_le(j, U32.to_nat(c)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(j, U32.to_nat(c), hj_lt_c)
      +iu = U32.from_nat(j)
      +eiu : {U32.to_nat(iu) == j : Nat} =
        TB.cfg_from_nat_c(d, c, gg, pg, pc, cfg, j, hj_le_c)
      +hiu_lt : {Nat.is_lt(U32.to_nat(iu), U32.to_nat(c)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(iu), U32.to_nat(c)),
          Nat.is_lt(j, U32.to_nat(c)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(c)), U32.to_nat(iu), j, eiu),
          hj_lt_c)
      +at = U32.add(U32.mul(g, c), iu)
      +eat : {U32.to_nat(at) == Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(iu)) : Nat} =
        TB.fb_idx_nat(d, c, gg, pg, pc, cfg, g, iu, hg, hiu_lt)
      +hzat : {Arr.Arr.u32_zero_from(d, at) == True{} : Bool} =
        TB.fb_idx_zf(d, c, gg, pg, pc, cfg, g, iu, hg, hiu_lt)
      +hx_lt_at : {Nat.is_lt(U32.to_nat(x), U32.to_nat(at)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(U32.to_nat(x), Nat.mul(U32.to_nat(g), U32.to_nat(c)),
          U32.to_nat(at), hxl,
          NatProof.Nat.is_le_eq_r(Nat.mul(U32.to_nat(g), U32.to_nat(c)),
            Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(iu)),
            U32.to_nat(at),
            Equal.sym(Nat, U32.to_nat(at),
              Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(iu)), eat),
            FT.FT.nat_le_add_l(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(iu))))
      +hneq : {U32.is_eq(at, x) == False{} : Bool} =
        GL.GL.ne_idx_sym(at, x, hx_lt_at)
      +v = TB.resp_words(
             EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
             EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), iu)))
      Equal.trans(U32,
        EV.EV.vget(EV.EV.vset(TB.fb_row(t, m0, c, gg, g, j), at, v), x),
        EV.EV.vget(TB.fb_row(t, m0, c, gg, g, j), x),
        EV.EV.vget(t, x),
        EV.EV.vget_vset_diff(d, TB.fb_row(t, m0, c, gg, g, j), at, x, v,
          TB.fb_row_depth(d, t, m0, c, gg, g, j, hd), hd_lt, hzat, hzx, hneq),
        TB.fb_row_frame_lt(d, c, gg, pg, pc, cfg, t, m0, hd, g, j, x, hg, hj_le_c, hzx, hxl))

def TB.fb_row_frame_ge(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +t: EV.EV.Tr, +m0: EV.EV.Tr,
    +hd: EV.EV.TDepth(d, t), +g: U32, k: Nat, +x: U32,
    +hg: {Nat.is_lt(U32.to_nat(g), U32.to_nat(gg)) == True{} : Bool},
    +hk: {Nat.is_le(k, U32.to_nat(c)) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hxg: {Nat.is_le(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), k), U32.to_nat(x)) == True{} : Bool}) ->
  {EV.EV.vget(TB.fb_row(t, m0, c, gg, g, k), x) == EV.EV.vget(t, x) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      +hd_lt = TB.cfg_d_lt(d, c, gg, pg, pc, cfg)
      +hj_lt_c : {Nat.is_lt(j, U32.to_nat(c)) == True{} : Bool} =
        TB.lt_of_succ_le(j, U32.to_nat(c), hk)
      +hj_le_c : {Nat.is_le(j, U32.to_nat(c)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(j, U32.to_nat(c), hj_lt_c)
      +iu = U32.from_nat(j)
      +eiu : {U32.to_nat(iu) == j : Nat} =
        TB.cfg_from_nat_c(d, c, gg, pg, pc, cfg, j, hj_le_c)
      +hiu_lt : {Nat.is_lt(U32.to_nat(iu), U32.to_nat(c)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(iu), U32.to_nat(c)),
          Nat.is_lt(j, U32.to_nat(c)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(c)), U32.to_nat(iu), j, eiu),
          hj_lt_c)
      +at = U32.add(U32.mul(g, c), iu)
      +eat : {U32.to_nat(at) == Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j) : Nat} =
        Equal.trans(Nat, U32.to_nat(at),
          Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(iu)),
          Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j),
          TB.fb_idx_nat(d, c, gg, pg, pc, cfg, g, iu, hg, hiu_lt),
          Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), z),
            U32.to_nat(iu), j, eiu))
      +hzat : {Arr.Arr.u32_zero_from(d, at) == True{} : Bool} =
        TB.fb_idx_zf(d, c, gg, pg, pc, cfg, g, iu, hg, hiu_lt)
      +hstep_lt : {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j),
                             Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), 1n+j)) == True{} : Bool} =
        FT.FT.nat_lt_add_l(j, 1n+j, Nat.mul(U32.to_nat(g), U32.to_nat(c)),
          NatProof.Nat.is_lt_succ_self(j))
      +hat_lt_x : {Nat.is_lt(U32.to_nat(at), U32.to_nat(x)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(at), U32.to_nat(x)),
          Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j), U32.to_nat(x)),
          True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(x)),
            U32.to_nat(at), Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j), eat),
          NatProof.Nat.is_lt_le_trans(
            Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j),
            Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), 1n+j),
            U32.to_nat(x), hstep_lt, hxg))
      +hxg_prev : {Nat.is_le(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j), U32.to_nat(x)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(
          Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j),
          Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), 1n+j),
          U32.to_nat(x),
          NatProof.Nat.is_le_of_lt(
            Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j),
            Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), 1n+j), hstep_lt),
          hxg)
      +hneq : {U32.is_eq(at, x) == False{} : Bool} =
        GL.GL.ne_idx(at, x, hat_lt_x)
      +v = TB.resp_words(
             EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
             EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), iu)))
      Equal.trans(U32,
        EV.EV.vget(EV.EV.vset(TB.fb_row(t, m0, c, gg, g, j), at, v), x),
        EV.EV.vget(TB.fb_row(t, m0, c, gg, g, j), x),
        EV.EV.vget(t, x),
        EV.EV.vget_vset_diff(d, TB.fb_row(t, m0, c, gg, g, j), at, x, v,
          TB.fb_row_depth(d, t, m0, c, gg, g, j, hd), hd_lt, hzat, hzx, hneq),
        TB.fb_row_frame_ge(d, c, gg, pg, pc, cfg, t, m0, hd, g, j, x, hg, hj_le_c, hzx, hxg_prev))

def TB.fb_rows_frame_ge(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +t: EV.EV.Tr, +m0: EV.EV.Tr,
    +hd: EV.EV.TDepth(d, t), n: Nat, +x: U32,
    +hn: {Nat.is_le(n, U32.to_nat(gg)) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hxg: {Nat.is_le(Nat.mul(n, U32.to_nat(c)), U32.to_nat(x)) == True{} : Bool}) ->
  {EV.EV.vget(TB.fb_rows(t, m0, c, gg, n), x) == EV.EV.vget(t, x) : U32}:
  match n:
    case 0n:
      {==}
    case 1n++gn:
      +hgn_lt : {Nat.is_lt(gn, U32.to_nat(gg)) == True{} : Bool} =
        TB.lt_of_succ_le(gn, U32.to_nat(gg), hn)
      +hgn_le : {Nat.is_le(gn, U32.to_nat(gg)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(gn, U32.to_nat(gg), hgn_lt)
      +gu = U32.from_nat(gn)
      +egu : {U32.to_nat(gu) == gn : Nat} =
        TB.cfg_from_nat_g(d, c, gg, pg, pc, cfg, gn, hgn_le)
      +hgu_lt : {Nat.is_lt(U32.to_nat(gu), U32.to_nat(gg)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(gu), U32.to_nat(gg)),
          Nat.is_lt(gn, U32.to_nat(gg)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(gg)), U32.to_nat(gu), gn, egu),
          hgn_lt)
      +hrow_ge : {Nat.is_le(Nat.add(Nat.mul(U32.to_nat(gu), U32.to_nat(c)), U32.to_nat(c)), U32.to_nat(x)) == True{} : Bool} =
        Equal.trans(Bool,
          Nat.is_le(Nat.add(Nat.mul(U32.to_nat(gu), U32.to_nat(c)), U32.to_nat(c)), U32.to_nat(x)),
          Nat.is_le(Nat.mul(1n+gn, U32.to_nat(c)), U32.to_nat(x)),
          True{},
          Equal.trans(Bool,
            Nat.is_le(Nat.add(Nat.mul(U32.to_nat(gu), U32.to_nat(c)), U32.to_nat(c)), U32.to_nat(x)),
            Nat.is_le(Nat.add(Nat.mul(gn, U32.to_nat(c)), U32.to_nat(c)), U32.to_nat(x)),
            Nat.is_le(Nat.mul(1n+gn, U32.to_nat(c)), U32.to_nat(x)),
            Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(Nat.mul(z, U32.to_nat(c)), U32.to_nat(c)), U32.to_nat(x)),
              U32.to_nat(gu), gn, egu),
            Equal.cong(Nat, Bool, z => Nat.is_le(z, U32.to_nat(x)),
              Nat.add(Nat.mul(gn, U32.to_nat(c)), U32.to_nat(c)),
              Nat.add(U32.to_nat(c), Nat.mul(gn, U32.to_nat(c))),
              NatProof.NatPrf.add_comm(Nat.mul(gn, U32.to_nat(c)), U32.to_nat(c)))),
          hxg)
      +hprev_ge : {Nat.is_le(Nat.mul(gn, U32.to_nat(c)), U32.to_nat(x)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.mul(gn, U32.to_nat(c)),
          Nat.mul(1n+gn, U32.to_nat(c)), U32.to_nat(x),
          TB.nat_mul_le_l(gn, 1n+gn, U32.to_nat(c),
            NatProof.Nat.is_le_of_lt(gn, 1n+gn, NatProof.Nat.is_lt_succ_self(gn))),
          hxg)
      Equal.trans(U32,
        EV.EV.vget(TB.fb_row(TB.fb_rows(t, m0, c, gg, gn), m0, c, gg, gu, U32.to_nat(c)), x),
        EV.EV.vget(TB.fb_rows(t, m0, c, gg, gn), x),
        EV.EV.vget(t, x),
        TB.fb_row_frame_ge(d, c, gg, pg, pc, cfg, TB.fb_rows(t, m0, c, gg, gn), m0,
          TB.fb_rows_depth(d, t, m0, c, gg, gn, hd), gu, U32.to_nat(c), x,
          hgu_lt, NatProof.Nat.is_le_refl(U32.to_nat(c)), hzx, hrow_ge),
        TB.fb_rows_frame_ge(d, c, gg, pg, pc, cfg, t, m0, hd, gn, x, hgn_le, hzx, hprev_ge))

# Any cell at or above `off_z1` (including `gpack` and `cpack`) is untouched
# throughout every intermediate state of `fb_go`.
def TB.fb_state_frame_z1(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +m0: EV.EV.Tr,
    +hd: EV.EV.TDepth(d, m0), +gn: Nat, +kn: Nat, +x: U32,
    +hgn: {Nat.is_lt(gn, U32.to_nat(gg)) == True{} : Bool},
    +hkn: {Nat.is_le(kn, U32.to_nat(c)) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hxz: {Nat.is_le(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(x)) == True{} : Bool}) ->
  {EV.EV.vget(
     TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), kn), x)
   == EV.EV.vget(m0, x) : U32}:
  +hgn_le : {Nat.is_le(gn, U32.to_nat(gg)) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(gn, U32.to_nat(gg), hgn)
  +gu = U32.from_nat(gn)
  +egu : {U32.to_nat(gu) == gn : Nat} =
    TB.cfg_from_nat_g(d, c, gg, pg, pc, cfg, gn, hgn_le)
  +hgu_lt : {Nat.is_lt(U32.to_nat(gu), U32.to_nat(gg)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(gu), U32.to_nat(gg)),
      Nat.is_lt(gn, U32.to_nat(gg)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(gg)), U32.to_nat(gu), gn, egu),
      hgn)
  +ez1 = TB.cfg_z1_nat(d, c, gg, pg, pc, cfg)
  +hx_prod : {Nat.is_le(Nat.mul(U32.to_nat(gg), U32.to_nat(c)), U32.to_nat(x)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.mul(U32.to_nat(gg), U32.to_nat(c)), U32.to_nat(x)),
      Nat.is_le(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(x)),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(z, U32.to_nat(x)),
        Nat.mul(U32.to_nat(gg), U32.to_nat(c)), U32.to_nat(G.off_z1(c, gg)),
        Equal.sym(Nat, U32.to_nat(G.off_z1(c, gg)), Nat.mul(U32.to_nat(gg), U32.to_nat(c)), ez1)),
      hxz)
  +h1 : {Nat.is_le(Nat.add(Nat.mul(gn, U32.to_nat(c)), kn), Nat.mul(1n+gn, U32.to_nat(c))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(
      Nat.add(Nat.mul(gn, U32.to_nat(c)), kn),
      Nat.add(Nat.mul(gn, U32.to_nat(c)), U32.to_nat(c)),
      Nat.mul(1n+gn, U32.to_nat(c)),
      NatProof.NatPrf.add_comm(Nat.mul(gn, U32.to_nat(c)), U32.to_nat(c)),
      FT.FT.nat_add_le_add(Nat.mul(gn, U32.to_nat(c)), Nat.mul(gn, U32.to_nat(c)),
        kn, U32.to_nat(c), NatProof.Nat.is_le_refl(Nat.mul(gn, U32.to_nat(c))), hkn))
  +h2 : {Nat.is_le(Nat.mul(1n+gn, U32.to_nat(c)), Nat.mul(U32.to_nat(gg), U32.to_nat(c))) == True{} : Bool} =
    TB.nat_mul_le_l(1n+gn, U32.to_nat(gg), U32.to_nat(c), TB.succ_le_of_lt(gn, U32.to_nat(gg), hgn))
  +hrow_ge : {Nat.is_le(Nat.add(Nat.mul(U32.to_nat(gu), U32.to_nat(c)), kn), U32.to_nat(x)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.add(Nat.mul(U32.to_nat(gu), U32.to_nat(c)), kn), U32.to_nat(x)),
      Nat.is_le(Nat.add(Nat.mul(gn, U32.to_nat(c)), kn), U32.to_nat(x)),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(Nat.mul(z, U32.to_nat(c)), kn), U32.to_nat(x)),
        U32.to_nat(gu), gn, egu),
      NatProof.Nat.is_le_trans(
        Nat.add(Nat.mul(gn, U32.to_nat(c)), kn),
        Nat.mul(1n+gn, U32.to_nat(c)), U32.to_nat(x),
        h1, NatProof.Nat.is_le_trans(Nat.mul(1n+gn, U32.to_nat(c)),
              Nat.mul(U32.to_nat(gg), U32.to_nat(c)), U32.to_nat(x), h2, hx_prod)))
  +hrows_ge : {Nat.is_le(Nat.mul(gn, U32.to_nat(c)), U32.to_nat(x)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.mul(gn, U32.to_nat(c)),
      Nat.mul(U32.to_nat(gg), U32.to_nat(c)), U32.to_nat(x),
      TB.nat_mul_le_l(gn, U32.to_nat(gg), U32.to_nat(c), hgn_le), hx_prod)
  Equal.trans(U32,
    EV.EV.vget(TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, gu, kn), x),
    EV.EV.vget(TB.fb_rows(m0, m0, c, gg, gn), x),
    EV.EV.vget(m0, x),
    TB.fb_row_frame_ge(d, c, gg, pg, pc, cfg, TB.fb_rows(m0, m0, c, gg, gn), m0,
      TB.fb_rows_depth(d, m0, m0, c, gg, gn, hd), gu, kn, x, hgu_lt, hkn, hzx, hrow_ge),
    TB.fb_rows_frame_ge(d, c, gg, pg, pc, cfg, m0, m0, hd, gn, x, hgn_le, hzx, hrows_ge))

def TB.fb_row_cell_split(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +t: EV.EV.Tr, +m0: EV.EV.Tr,
    +hd: EV.EV.TDepth(d, t), +g: U32, +j: Nat, +jn: Nat, b: Bool,
    +eb: {b == Nat.is_lt(jn, j) : Bool},
    +hg: {Nat.is_lt(U32.to_nat(g), U32.to_nat(gg)) == True{} : Bool},
    +hj_lt_c: {Nat.is_lt(j, U32.to_nat(c)) == True{} : Bool},
    +hjn_lt: {Nat.is_lt(jn, 1n+j) == True{} : Bool},
    ih: {Nat.is_lt(jn, j) == True{} : Bool} ->
        {EV.EV.vget(TB.fb_row(t, m0, c, gg, g, j),
           U32.add(U32.mul(g, c), U32.from_nat(jn)))
         == TB.resp_words(
              EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
              EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(jn)))) : U32}) ->
  {EV.EV.vget(TB.fb_row(t, m0, c, gg, g, 1n+j),
     U32.add(U32.mul(g, c), U32.from_nat(jn)))
   == TB.resp_words(
        EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
        EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(jn)))) : U32}:
  match b:
    case True{}:
      +hd_lt = TB.cfg_d_lt(d, c, gg, pg, pc, cfg)
      +hjn_j : {Nat.is_lt(jn, j) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_lt(jn, j), eb)
      +hjn_c : {Nat.is_lt(jn, U32.to_nat(c)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(jn, j, U32.to_nat(c), hjn_j,
          NatProof.Nat.is_le_of_lt(j, U32.to_nat(c), hj_lt_c))
      +iu = U32.from_nat(j)
      +iun = U32.from_nat(jn)
      +eiu : {U32.to_nat(iu) == j : Nat} =
        TB.cfg_from_nat_c(d, c, gg, pg, pc, cfg, j, NatProof.Nat.is_le_of_lt(j, U32.to_nat(c), hj_lt_c))
      +eiun : {U32.to_nat(iun) == jn : Nat} =
        TB.cfg_from_nat_c(d, c, gg, pg, pc, cfg, jn, NatProof.Nat.is_le_of_lt(jn, U32.to_nat(c), hjn_c))
      +hiu_lt : {Nat.is_lt(U32.to_nat(iu), U32.to_nat(c)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(iu), U32.to_nat(c)), Nat.is_lt(j, U32.to_nat(c)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(c)), U32.to_nat(iu), j, eiu), hj_lt_c)
      +hiun_lt : {Nat.is_lt(U32.to_nat(iun), U32.to_nat(c)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(iun), U32.to_nat(c)), Nat.is_lt(jn, U32.to_nat(c)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(c)), U32.to_nat(iun), jn, eiun), hjn_c)
      +at_j = U32.add(U32.mul(g, c), iu)
      +at_jn = U32.add(U32.mul(g, c), iun)
      +eat_j : {U32.to_nat(at_j) == Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j) : Nat} =
        Equal.trans(Nat, U32.to_nat(at_j),
          Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(iu)),
          Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j),
          TB.fb_idx_nat(d, c, gg, pg, pc, cfg, g, iu, hg, hiu_lt),
          Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), z), U32.to_nat(iu), j, eiu))
      +eat_jn : {U32.to_nat(at_jn) == Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), jn) : Nat} =
        Equal.trans(Nat, U32.to_nat(at_jn),
          Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), U32.to_nat(iun)),
          Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), jn),
          TB.fb_idx_nat(d, c, gg, pg, pc, cfg, g, iun, hg, hiun_lt),
          Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), z), U32.to_nat(iun), jn, eiun))
      +hdiff : {Nat.is_lt(U32.to_nat(at_jn), U32.to_nat(at_j)) == True{} : Bool} =
        Equal.trans(Bool,
          Nat.is_lt(U32.to_nat(at_jn), U32.to_nat(at_j)),
          Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), jn),
            Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j)),
          True{},
          Equal.trans(Bool,
            Nat.is_lt(U32.to_nat(at_jn), U32.to_nat(at_j)),
            Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), jn), U32.to_nat(at_j)),
            Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), jn),
              Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j)),
            Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(at_j)), U32.to_nat(at_jn),
              Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), jn), eat_jn),
            Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), jn), z),
              U32.to_nat(at_j), Nat.add(Nat.mul(U32.to_nat(g), U32.to_nat(c)), j), eat_j)),
          FT.FT.nat_lt_add_l(jn, j, Nat.mul(U32.to_nat(g), U32.to_nat(c)), hjn_j))
      +v = TB.resp_words(
             EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
             EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), iu)))
      Equal.trans(U32,
        EV.EV.vget(EV.EV.vset(TB.fb_row(t, m0, c, gg, g, j), at_j, v), at_jn),
        EV.EV.vget(TB.fb_row(t, m0, c, gg, g, j), at_jn),
        TB.resp_words(
          EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
          EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), iun))),
        EV.EV.vget_vset_diff(d, TB.fb_row(t, m0, c, gg, g, j), at_j, at_jn, v,
          TB.fb_row_depth(d, t, m0, c, gg, g, j, hd), hd_lt,
          TB.fb_idx_zf(d, c, gg, pg, pc, cfg, g, iu, hg, hiu_lt),
          TB.fb_idx_zf(d, c, gg, pg, pc, cfg, g, iun, hg, hiun_lt),
          GL.GL.ne_idx_sym(at_j, at_jn, hdiff)),
        ih(hjn_j))
    case False{}:
      +ej : {jn == j : Nat} =
        TB.lt_succ_eq(jn, j, hjn_lt, Equal.sym(Bool, False{}, Nat.is_lt(jn, j), eb))
      %Equal.sym(Nat, jn, j, ej) :
        {EV.EV.vget(TB.fb_row(t, m0, c, gg, g, 1n+j),
           U32.add(U32.mul(g, c), U32.from_nat(_)))
         == TB.resp_words(
              EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
              EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(_)))) : U32}
      EV.EV.vget_vset_same(d, TB.fb_row(t, m0, c, gg, g, j),
        U32.add(U32.mul(g, c), U32.from_nat(j)),
        TB.resp_words(
          EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
          EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(j)))),
        TB.fb_row_depth(d, t, m0, c, gg, g, j, hd))

def TB.fb_row_cell(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +t: EV.EV.Tr, +m0: EV.EV.Tr,
    +hd: EV.EV.TDepth(d, t), +g: U32, k: Nat, +jn: Nat,
    +hg: {Nat.is_lt(U32.to_nat(g), U32.to_nat(gg)) == True{} : Bool},
    +hk: {Nat.is_le(k, U32.to_nat(c)) == True{} : Bool},
    +hjn: {Nat.is_lt(jn, k) == True{} : Bool}) ->
  {EV.EV.vget(TB.fb_row(t, m0, c, gg, g, k),
     U32.add(U32.mul(g, c), U32.from_nat(jn)))
   == TB.resp_words(
        EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
        EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(jn)))) : U32}:
  match k:
    case 0n:
      Empty.absurd(
        {EV.EV.vget(TB.fb_row(t, m0, c, gg, g, 0n),
           U32.add(U32.mul(g, c), U32.from_nat(jn)))
         == TB.resp_words(
              EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
              EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(jn)))) : U32},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Nat.is_lt(jn, 0n), True{},
          Equal.sym(Bool, Nat.is_lt(jn, 0n), False{}, FT.FT.nat_lt_zero_false(jn)), hjn)))
    case 1n++j:
      +hj_lt_c : {Nat.is_lt(j, U32.to_nat(c)) == True{} : Bool} =
        TB.lt_of_succ_le(j, U32.to_nat(c), hk)
      +hj_le_c : {Nat.is_le(j, U32.to_nat(c)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(j, U32.to_nat(c), hj_lt_c)
      TB.fb_row_cell_split(d, c, gg, pg, pc, cfg, t, m0, hd, g, j, jn,
        Nat.is_lt(jn, j), {==}, hg, hj_lt_c, hjn,
        hlt => TB.fb_row_cell(d, c, gg, pg, pc, cfg, t, m0, hd, g, j, jn, hg, hj_le_c, hlt))

def TB.fb_rows_cell_split(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +t: EV.EV.Tr, +m0: EV.EV.Tr,
    +hd: EV.EV.TDepth(d, t), +np: Nat, +gn: Nat, +jn: Nat, b: Bool,
    +eb: {b == Nat.is_lt(gn, np) : Bool},
    +hnp_lt: {Nat.is_lt(np, U32.to_nat(gg)) == True{} : Bool},
    +hgn_lt: {Nat.is_lt(gn, 1n+np) == True{} : Bool},
    +hjn: {Nat.is_lt(jn, U32.to_nat(c)) == True{} : Bool},
    ih: {Nat.is_lt(gn, np) == True{} : Bool} ->
        {EV.EV.vget(TB.fb_rows(t, m0, c, gg, np),
           U32.add(U32.mul(U32.from_nat(gn), c), U32.from_nat(jn)))
         == TB.resp_words(
              EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))),
              EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(jn)))) : U32}) ->
  {EV.EV.vget(TB.fb_rows(t, m0, c, gg, 1n+np),
     U32.add(U32.mul(U32.from_nat(gn), c), U32.from_nat(jn)))
   == TB.resp_words(
        EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))),
        EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(jn)))) : U32}:
  match b:
    case True{}:
      +hgn_np : {Nat.is_lt(gn, np) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_lt(gn, np), eb)
      +hgn_gg : {Nat.is_lt(gn, U32.to_nat(gg)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(gn, np, U32.to_nat(gg), hgn_np,
          NatProof.Nat.is_le_of_lt(np, U32.to_nat(gg), hnp_lt))
      +gunp = U32.from_nat(np)
      +gugn = U32.from_nat(gn)
      +iujn = U32.from_nat(jn)
      +enp : {U32.to_nat(gunp) == np : Nat} =
        TB.cfg_from_nat_g(d, c, gg, pg, pc, cfg, np, NatProof.Nat.is_le_of_lt(np, U32.to_nat(gg), hnp_lt))
      +egn : {U32.to_nat(gugn) == gn : Nat} =
        TB.cfg_from_nat_g(d, c, gg, pg, pc, cfg, gn, NatProof.Nat.is_le_of_lt(gn, U32.to_nat(gg), hgn_gg))
      +ejn : {U32.to_nat(iujn) == jn : Nat} =
        TB.cfg_from_nat_c(d, c, gg, pg, pc, cfg, jn, NatProof.Nat.is_le_of_lt(jn, U32.to_nat(c), hjn))
      +hnpu_lt : {Nat.is_lt(U32.to_nat(gunp), U32.to_nat(gg)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(gunp), U32.to_nat(gg)), Nat.is_lt(np, U32.to_nat(gg)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(gg)), U32.to_nat(gunp), np, enp), hnp_lt)
      +hgnu_lt : {Nat.is_lt(U32.to_nat(gugn), U32.to_nat(gg)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(gugn), U32.to_nat(gg)), Nat.is_lt(gn, U32.to_nat(gg)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(gg)), U32.to_nat(gugn), gn, egn), hgn_gg)
      +hjnu_lt : {Nat.is_lt(U32.to_nat(iujn), U32.to_nat(c)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(iujn), U32.to_nat(c)), Nat.is_lt(jn, U32.to_nat(c)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(c)), U32.to_nat(iujn), jn, ejn), hjn)
      +x = U32.add(U32.mul(gugn, c), iujn)
      +ex : {U32.to_nat(x) == Nat.add(Nat.mul(gn, U32.to_nat(c)), jn) : Nat} =
        Equal.trans(Nat, U32.to_nat(x),
          Nat.add(Nat.mul(U32.to_nat(gugn), U32.to_nat(c)), U32.to_nat(iujn)),
          Nat.add(Nat.mul(gn, U32.to_nat(c)), jn),
          TB.fb_idx_nat(d, c, gg, pg, pc, cfg, gugn, iujn, hgnu_lt, hjnu_lt),
          Equal.trans(Nat,
            Nat.add(Nat.mul(U32.to_nat(gugn), U32.to_nat(c)), U32.to_nat(iujn)),
            Nat.add(Nat.mul(gn, U32.to_nat(c)), U32.to_nat(iujn)),
            Nat.add(Nat.mul(gn, U32.to_nat(c)), jn),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, U32.to_nat(c)), U32.to_nat(iujn)), U32.to_nat(gugn), gn, egn),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(gn, U32.to_nat(c)), z), U32.to_nat(iujn), jn, ejn)))
      +hx_lt : {Nat.is_lt(U32.to_nat(x), Nat.mul(U32.to_nat(gunp), U32.to_nat(c))) == True{} : Bool} =
        Equal.trans(Bool,
          Nat.is_lt(U32.to_nat(x), Nat.mul(U32.to_nat(gunp), U32.to_nat(c))),
          Nat.is_lt(Nat.add(Nat.mul(gn, U32.to_nat(c)), jn), Nat.mul(np, U32.to_nat(c))),
          True{},
          Equal.trans(Bool,
            Nat.is_lt(U32.to_nat(x), Nat.mul(U32.to_nat(gunp), U32.to_nat(c))),
            Nat.is_lt(Nat.add(Nat.mul(gn, U32.to_nat(c)), jn), Nat.mul(U32.to_nat(gunp), U32.to_nat(c))),
            Nat.is_lt(Nat.add(Nat.mul(gn, U32.to_nat(c)), jn), Nat.mul(np, U32.to_nat(c))),
            Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.mul(U32.to_nat(gunp), U32.to_nat(c))),
              U32.to_nat(x), Nat.add(Nat.mul(gn, U32.to_nat(c)), jn), ex),
            Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.mul(gn, U32.to_nat(c)), jn), Nat.mul(z, U32.to_nat(c))),
              U32.to_nat(gunp), np, enp)),
          TB.fb_cell_lt_prod(gn, np, jn, U32.to_nat(c), hgn_np, hjn))
      Equal.trans(U32,
        EV.EV.vget(TB.fb_row(TB.fb_rows(t, m0, c, gg, np), m0, c, gg, gunp, U32.to_nat(c)), x),
        EV.EV.vget(TB.fb_rows(t, m0, c, gg, np), x),
        TB.resp_words(
          EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), gugn)),
          EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), iujn))),
        TB.fb_row_frame_lt(d, c, gg, pg, pc, cfg, TB.fb_rows(t, m0, c, gg, np), m0,
          TB.fb_rows_depth(d, t, m0, c, gg, np, hd), gunp, U32.to_nat(c), x,
          hnpu_lt, NatProof.Nat.is_le_refl(U32.to_nat(c)),
          TB.fb_idx_zf(d, c, gg, pg, pc, cfg, gugn, iujn, hgnu_lt, hjnu_lt), hx_lt),
        ih(hgn_np))
    case False{}:
      +eg : {gn == np : Nat} =
        TB.lt_succ_eq(gn, np, hgn_lt, Equal.sym(Bool, False{}, Nat.is_lt(gn, np), eb))
      +gunp = U32.from_nat(np)
      +enp : {U32.to_nat(gunp) == np : Nat} =
        TB.cfg_from_nat_g(d, c, gg, pg, pc, cfg, np, NatProof.Nat.is_le_of_lt(np, U32.to_nat(gg), hnp_lt))
      +hnpu_lt : {Nat.is_lt(U32.to_nat(gunp), U32.to_nat(gg)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(gunp), U32.to_nat(gg)), Nat.is_lt(np, U32.to_nat(gg)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(gg)), U32.to_nat(gunp), np, enp), hnp_lt)
      %Equal.sym(Nat, gn, np, eg) :
        {EV.EV.vget(TB.fb_rows(t, m0, c, gg, 1n+np),
           U32.add(U32.mul(U32.from_nat(_), c), U32.from_nat(jn)))
         == TB.resp_words(
              EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(_))),
              EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(jn)))) : U32}
      TB.fb_row_cell(d, c, gg, pg, pc, cfg, TB.fb_rows(t, m0, c, gg, np), m0,
        TB.fb_rows_depth(d, t, m0, c, gg, np, hd), gunp, U32.to_nat(c), jn,
        hnpu_lt, NatProof.Nat.is_le_refl(U32.to_nat(c)), hjn)

def TB.fb_rows_cell(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +t: EV.EV.Tr, +m0: EV.EV.Tr,
    +hd: EV.EV.TDepth(d, t), n: Nat, +gn: Nat, +jn: Nat,
    +hn: {Nat.is_le(n, U32.to_nat(gg)) == True{} : Bool},
    +hgn: {Nat.is_lt(gn, n) == True{} : Bool},
    +hjn: {Nat.is_lt(jn, U32.to_nat(c)) == True{} : Bool}) ->
  {EV.EV.vget(TB.fb_rows(t, m0, c, gg, n),
     U32.add(U32.mul(U32.from_nat(gn), c), U32.from_nat(jn)))
   == TB.resp_words(
        EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))),
        EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(jn)))) : U32}:
  match n:
    case 0n:
      Empty.absurd(
        {EV.EV.vget(TB.fb_rows(t, m0, c, gg, 0n),
           U32.add(U32.mul(U32.from_nat(gn), c), U32.from_nat(jn)))
         == TB.resp_words(
              EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))),
              EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(jn)))) : U32},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Nat.is_lt(gn, 0n), True{},
          Equal.sym(Bool, Nat.is_lt(gn, 0n), False{}, FT.FT.nat_lt_zero_false(gn)), hgn)))
    case 1n++np:
      +hnp_lt : {Nat.is_lt(np, U32.to_nat(gg)) == True{} : Bool} =
        TB.lt_of_succ_le(np, U32.to_nat(gg), hn)
      +hnp_le : {Nat.is_le(np, U32.to_nat(gg)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(np, U32.to_nat(gg), hnp_lt)
      TB.fb_rows_cell_split(d, c, gg, pg, pc, cfg, t, m0, hd, np, gn, jn,
        Nat.is_lt(gn, np), {==}, hnp_lt, hgn, hjn,
        hlt => TB.fb_rows_cell(d, c, gg, pg, pc, cfg, t, m0, hd, np, gn, jn, hnp_le, hlt, hjn))

def TB.fb_rows_cell_u32(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +t: EV.EV.Tr, +m0: EV.EV.Tr,
    +hd: EV.EV.TDepth(d, t), +g: U32, +i: U32,
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hi: {U32.is_lt(i, c) == True{} : Bool}) ->
  {EV.EV.vget(TB.fb_rows(t, m0, c, gg, U32.to_nat(gg)),
     U32.add(U32.mul(g, c), i))
   == TB.resp_words(
        EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
        EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), i))) : U32}:
  +hgn = TB.nat_lt_of_u32(g, gg, hg)
  +hin = TB.nat_lt_of_u32(i, c, hi)
  +eg : {U32.from_nat(U32.to_nat(g)) == g : U32} =
    TB.u32_to_nat_inj(U32.from_nat(U32.to_nat(g)), g,
      TB.cfg_from_nat_g(d, c, gg, pg, pc, cfg, U32.to_nat(g),
        NatProof.Nat.is_le_of_lt(U32.to_nat(g), U32.to_nat(gg), hgn)))
  +ei : {U32.from_nat(U32.to_nat(i)) == i : U32} =
    TB.u32_to_nat_inj(U32.from_nat(U32.to_nat(i)), i,
      TB.cfg_from_nat_c(d, c, gg, pg, pc, cfg, U32.to_nat(i),
        NatProof.Nat.is_le_of_lt(U32.to_nat(i), U32.to_nat(c), hin)))
  %eg : {EV.EV.vget(TB.fb_rows(t, m0, c, gg, U32.to_nat(gg)),
           U32.add(U32.mul(_, c), i))
         == TB.resp_words(
              EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), _)),
              EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), i))) : U32}
  %ei : {EV.EV.vget(TB.fb_rows(t, m0, c, gg, U32.to_nat(gg)),
           U32.add(U32.mul(U32.from_nat(U32.to_nat(g)), c), _))
         == TB.resp_words(
              EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(U32.to_nat(g)))),
              EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), _))) : U32}
  TB.fb_rows_cell(d, c, gg, pg, pc, cfg, t, m0, hd, U32.to_nat(gg),
    U32.to_nat(g), U32.to_nat(i),
    NatProof.Nat.is_le_refl(U32.to_nat(gg)), hgn, hin)

# ---------------------------------------------------------------------------
# Section 9: Loop proof for `fb_go` and soundness of `fill_fb`
# ---------------------------------------------------------------------------

def TB.nat_sub_step(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.sub(b, a) == 1n+Nat.sub(b, 1n+a) : Nat}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.sub(0n, 0n) == 1n+Nat.sub(0n, 1n) : Nat},
        Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      Equal.cong(Nat, Nat, x => 1n+x, bp, Nat.sub(bp, 0n),
        Equal.sym(Nat, Nat.sub(bp, 0n), bp, FT.FT.nat_sub_zero(bp)))
    case 1n+ap 0n:
      Empty.absurd({Nat.sub(0n, 1n+ap) == 1n+Nat.sub(0n, 2n+ap) : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      TB.nat_sub_step(ap, bp, h)

def TB.nat_sub_self(a: Nat) -> {Nat.sub(a, a) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      TB.nat_sub_self(ap)

def TB.nat_mul_succ_r(+a: Nat, +b: Nat) ->
  {Nat.mul(a, 1n+b) == Nat.add(Nat.mul(a, b), a) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      +e1 : {1n+Nat.add(b, Nat.mul(ap, 1n+b))
             == 1n+Nat.add(b, Nat.add(Nat.mul(ap, b), ap)) : Nat} =
        Equal.cong(Nat, Nat, z => 1n+Nat.add(b, z),
          Nat.mul(ap, 1n+b), Nat.add(Nat.mul(ap, b), ap),
          TB.nat_mul_succ_r(ap, b))
      +e2 : {1n+Nat.add(b, Nat.add(Nat.mul(ap, b), ap))
             == 1n+Nat.add(Nat.add(b, Nat.mul(ap, b)), ap) : Nat} =
        Equal.cong(Nat, Nat, z => 1n+z,
          Nat.add(b, Nat.add(Nat.mul(ap, b), ap)),
          Nat.add(Nat.add(b, Nat.mul(ap, b)), ap),
          Equal.sym(Nat, Nat.add(Nat.add(b, Nat.mul(ap, b)), ap),
            Nat.add(b, Nat.add(Nat.mul(ap, b), ap)),
            NatProof.NatPrf.add_assoc(b, Nat.mul(ap, b), ap)))
      +e3 : {1n+Nat.add(Nat.add(b, Nat.mul(ap, b)), ap)
             == Nat.add(Nat.add(b, Nat.mul(ap, b)), 1n+ap) : Nat} =
        Equal.sym(Nat,
          Nat.add(Nat.add(b, Nat.mul(ap, b)), 1n+ap),
          1n+Nat.add(Nat.add(b, Nat.mul(ap, b)), ap),
          NatProof.NatPrf.add_succ(Nat.add(b, Nat.mul(ap, b)), ap))
      Equal.trans(Nat,
        Nat.mul(1n+ap, 1n+b),
        1n+Nat.add(b, Nat.add(Nat.mul(ap, b), ap)),
        Nat.add(Nat.mul(1n+ap, b), 1n+ap),
        e1, Equal.trans(Nat,
          1n+Nat.add(b, Nat.add(Nat.mul(ap, b), ap)),
          1n+Nat.add(Nat.add(b, Nat.mul(ap, b)), ap),
          Nat.add(Nat.add(b, Nat.mul(ap, b)), 1n+ap), e2, e3))

def TB.read_go(-R: (Array<U32> & U32) -> Type, -a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @a3: Array<U32> -> @w: U32 ->
       {(a3, w) == Array.get(U32, a, i) : Array<U32> & U32} ->
       {EV.EV.view(a3) == m : EV.EV.Tr} ->
       {w == EV.EV.vget(m, i) : U32} ->
       R((a3, w)),
    r: Array<U32> & U32, +e0: {r == Array.get(U32, a, i) : Array<U32> & U32},
    +e1: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == EV.EV.view(a) : EV.EV.Tr},
    +e2: {Arr.Arr.snd(Array<U32>, U32, r) == EV.EV.vget(EV.EV.view(a), i) : U32}) ->
  R(Array.get(U32, a, i)):
  (a3, +w) = r
  +evw : {EV.EV.view(a3) == m : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(a3), EV.EV.view(a), m, e1, evm)
  +ew : {w == EV.EV.vget(m, i) : U32} =
    Equal.trans(U32, w, EV.EV.vget(EV.EV.view(a), i), EV.EV.vget(m, i), e2,
      Equal.cong(EV.EV.Tr, U32, x => EV.EV.vget(x, i), EV.EV.view(a), m, evm))
  kkk = k(a3, w, e0, evw, ew)
  %e0 : R(_)
  kkk

def TB.read_use3(-R: (Array<U32> & U32) -> Type, -a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @a3: Array<U32> -> @w: U32 ->
       {(a3, w) == Array.get(U32, a, i) : Array<U32> & U32} ->
       {EV.EV.view(a3) == m : EV.EV.Tr} ->
       {w == EV.EV.vget(m, i) : U32} ->
       R((a3, w)),
    s: Sigma<&1, &1, Array<U32> & U32, r => EV.EV.GetOk(a, i, r)>) ->
  R(Array.get(U32, a, i)):
  (r, facts) = s
  (e0, f12) = facts
  (e1, e2) = f12
  TB.read_go(R, a, i, m, evm, k, r, e0, e1, e2)

def TB.read_use(-R: (Array<U32> & U32) -> Type, a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @a3: Array<U32> -> @w: U32 ->
       {(a3, w) == Array.get(U32, a, i) : Array<U32> & U32} ->
       {EV.EV.view(a3) == m : EV.EV.Tr} ->
       {w == EV.EV.vget(m, i) : U32} ->
       R((a3, w))) ->
  R(Array.get(U32, a, i)):
  TB.read_use3(R, a, i, m, evm, k, EV.EV.get_ok(a, i))

def TB.set_go(-R: Array<U32> -> Type, -a: Array<U32>, +i: U32, +v: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> {b == Array.set(U32, a, i, v) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} -> R(b),
    b: Array<U32>, +e0: {b == Array.set(U32, a, i, v) : Array<U32>},
    +e1: {EV.EV.view(b) == EV.EV.vset(EV.EV.view(a), i, v) : EV.EV.Tr}) ->
  R(Array.set(U32, a, i, v)):
  +e1m : {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(b), EV.EV.vset(EV.EV.view(a), i, v),
      EV.EV.vset(m, i, v), e1,
      Equal.cong(EV.EV.Tr, EV.EV.Tr, x => EV.EV.vset(x, i, v),
        EV.EV.view(a), m, evm))
  kkk = k(b, e0, e1m)
  %e0 : R(_)
  kkk

def TB.set_use3(-R: Array<U32> -> Type, -a: Array<U32>, +i: U32, +v: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> {b == Array.set(U32, a, i, v) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} -> R(b),
    s: Sigma<&1, &1, Array<U32>, b => EV.EV.SetOk(a, i, v, b)>) ->
  R(Array.set(U32, a, i, v)):
  (b, facts) = s
  (e0, e1) = facts
  TB.set_go(R, a, i, v, m, evm, k, b, e0, e1)

def TB.set_use(-R: Array<U32> -> Type, a: Array<U32>, +i: U32, +v: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> {b == Array.set(U32, a, i, v) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(m, i, v) : EV.EV.Tr} -> R(b)) ->
  R(Array.set(U32, a, i, v)):
  TB.set_use3(R, a, i, v, m, evm, k, EV.EV.set_ok(a, i, v))

type TB.QBits is Data:
  QBits{q01: U32, q02: U32, q03: U32, q04: U32, q12: U32,
        q13: U32, q14: U32, q23: U32, q24: U32, q34: U32}

def TB.qbits_of(+gp: U32) -> TB.QBits:
  QBits{
    A.eq01(T.fld(gp, 20n), T.fld(gp, 15n)),
    A.eq01(T.fld(gp, 20n), T.fld(gp, 10n)),
    A.eq01(T.fld(gp, 20n), T.fld(gp, 5n)),
    A.eq01(T.fld(gp, 20n), T.fld(gp, 0n)),
    A.eq01(T.fld(gp, 15n), T.fld(gp, 10n)),
    A.eq01(T.fld(gp, 15n), T.fld(gp, 5n)),
    A.eq01(T.fld(gp, 15n), T.fld(gp, 0n)),
    A.eq01(T.fld(gp, 10n), T.fld(gp, 5n)),
    A.eq01(T.fld(gp, 10n), T.fld(gp, 0n)),
    A.eq01(T.fld(gp, 5n), T.fld(gp, 0n))
  }

def TB.resp_qb(qb: TB.QBits, +gp: U32, +sp: U32) -> U32:
  QBits{+q01, +q02, +q03, +q04, +q12, +q13, +q14, +q23, +q24, +q34} = qb
  T.resp(q01, q02, q03, q04, q12, q13, q14, q23, q24, q34, gp, sp)

def TB.fb_go_qb(+fuel: Nat, +ph: U32, +g: U32, +i: U32, +gp: U32,
    qb: TB.QBits, +c: U32, +gg: U32, r: Array<U32> & U32) -> Array<U32>:
  QBits{+q01, +q02, +q03, +q04, +q12, +q13, +q14, +q23, +q24, +q34} = qb
  T.fb_go(fuel, ph, g, i, gp, q01, q02, q03, q04, q12, q13, q14, q23, q24, q34, c, gg, r)

def TB.fb_step_zero_eq(+ph: U32, +g: U32, +i: U32, +gp: U32, qb: TB.QBits,
    +c: U32, +gg: U32, -a2: Array<U32>, +v: U32) ->
  {TB.fb_go_qb(0n, ph, g, i, gp, qb, c, gg, (a2, v)) == a2 : Array<U32>}:
  match qb:
    case QBits{+q01, +q02, +q03, +q04, +q12, +q13, +q14, +q23, +q24, +q34}:
      {==}

def TB.fb_step0_eq(+p: Nat, +g: U32, +i: U32, +gp: U32, qb: TB.QBits,
    +c: U32, +gg: U32, -a2: Array<U32>, +v: U32) ->
  {TB.fb_go_qb(1n+p, 0, g, i, gp, qb, c, gg, (a2, v))
   == TB.fb_go_qb(p, 1, g, 0, v, TB.qbits_of(v), c, gg,
        Array.get(U32, a2, U32.add(G.off_cpack(c, gg), 0))) : Array<U32>}:
  match qb:
    case QBits{+q01, +q02, +q03, +q04, +q12, +q13, +q14, +q23, +q24, +q34}:
      {==}

def TB.fb_step1_eq(+p: Nat, +g: U32, +i: U32, +gp: U32, qb: TB.QBits,
    +c: U32, +gg: U32, -a2: Array<U32>, +v: U32) ->
  {TB.fb_go_qb(1n+p, 1, g, i, gp, qb, c, gg, (a2, v))
   == TB.fb_go_qb(p,
        A.sel(A.eq01(U32.inc(i), c), A.sel(A.eq01(U32.inc(g), gg), 2, 0), 1),
        A.sel(A.eq01(U32.inc(i), c), U32.inc(g), g),
        U32.inc(i), gp, qb, c, gg,
        Array.get(U32,
          Array.set(U32, a2, U32.add(U32.mul(g, c), i), TB.resp_qb(qb, gp, v)),
          A.sel(A.eq01(U32.inc(i), c),
            U32.add(G.off_gpack(c, gg), U32.inc(g)),
            U32.add(G.off_cpack(c, gg), U32.inc(i))))) : Array<U32>}:
  match qb:
    case QBits{+q01, +q02, +q03, +q04, +q12, +q13, +q14, +q23, +q24, +q34}:
      {==}

def TB.fb_step2_eq(+p: Nat, +g: U32, +i: U32, +gp: U32, qb: TB.QBits,
    +c: U32, +gg: U32, -a2: Array<U32>, +v: U32) ->
  {TB.fb_go_qb(1n+p, 2, g, i, gp, qb, c, gg, (a2, v)) == a2 : Array<U32>}:
  match qb:
    case QBits{+q01, +q02, +q03, +q04, +q12, +q13, +q14, +q23, +q24, +q34}:
      {==}

type TB.Ph is Data:
  Ph0{}
  Ph1{}
  Ph2{}

def TB.ph_u32(ph: TB.Ph) -> U32:
  match ph:
    case Ph0{}:
      0
    case Ph1{}:
      1
    case Ph2{}:
      2

def TB.fb_need(ph: TB.Ph, +gn: Nat, +kn: Nat, +G: Nat, +C: Nat) -> Nat:
  match ph:
    case Ph0{}:
      Nat.mul(Nat.sub(G, gn), 1n+C)
    case Ph1{}:
      Nat.add(Nat.sub(C, kn), Nat.mul(Nat.sub(G, 1n+gn), 1n+C))
    case Ph2{}:
      0n

type TB.Inv0<-g: U32, -c: U32, -gg: U32, -gn: Nat, -m0: EV.EV.Tr,
             -a2: Array<U32>, -v: U32> is Data:
  Inv0{
    eg: {g == U32.from_nat(gn) : U32},
    hgn: {Nat.is_lt(gn, U32.to_nat(gg)) == True{} : Bool},
    ev: {EV.EV.view(a2) == TB.fb_rows(m0, m0, c, gg, gn) : EV.EV.Tr},
    evg: {v == EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))) : U32}
  }

type TB.Inv1<-g: U32, -i: U32, -gp: U32, -qb: TB.QBits, -c: U32, -gg: U32,
             -gn: Nat, -kn: Nat, -m0: EV.EV.Tr, -a2: Array<U32>, -v: U32> is Data:
  Inv1{
    eg: {g == U32.from_nat(gn) : U32},
    ei: {i == U32.from_nat(kn) : U32},
    hgn: {Nat.is_lt(gn, U32.to_nat(gg)) == True{} : Bool},
    hkn: {Nat.is_lt(kn, U32.to_nat(c)) == True{} : Bool},
    ev: {EV.EV.view(a2)
         == TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), kn)
         : EV.EV.Tr},
    egp: {gp == EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))) : U32},
    eqb: {qb == TB.qbits_of(gp) : TB.QBits},
    evc: {v == EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(kn))) : U32}
  }

type TB.Inv2<-c: U32, -gg: U32, -m0: EV.EV.Tr, -a2: Array<U32>> is Data:
  Inv2{
    ev: {EV.EV.view(a2) == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr}
  }

def TB.Inv(ph: TB.Ph, -g: U32, -i: U32, -gp: U32, -qb: TB.QBits,
    -c: U32, -gg: U32, -gn: Nat, -kn: Nat, -m0: EV.EV.Tr,
    -a2: Array<U32>, -v: U32) -> Type:
  match ph:
    case Ph0{}:
      TB.Inv0<g, c, gg, gn, m0, a2, v>
    case Ph1{}:
      TB.Inv1<g, i, gp, qb, c, gg, gn, kn, m0, a2, v>
    case Ph2{}:
      TB.Inv2<c, gg, m0, a2>

def TB.need_p0_step(+gn: Nat, +G: Nat, +C: Nat,
    +hgn: {Nat.is_lt(gn, G) == True{} : Bool}) ->
  {Nat.mul(Nat.sub(G, gn), 1n+C)
   == 1n+Nat.add(Nat.sub(C, 0n), Nat.mul(Nat.sub(G, 1n+gn), 1n+C)) : Nat}:
  Equal.trans(Nat,
    Nat.mul(Nat.sub(G, gn), 1n+C),
    1n+Nat.add(C, Nat.mul(Nat.sub(G, 1n+gn), 1n+C)),
    1n+Nat.add(Nat.sub(C, 0n), Nat.mul(Nat.sub(G, 1n+gn), 1n+C)),
    Equal.cong(Nat, Nat, z => Nat.mul(z, 1n+C),
      Nat.sub(G, gn), 1n+Nat.sub(G, 1n+gn), TB.nat_sub_step(gn, G, hgn)),
    Equal.cong(Nat, Nat, z => 1n+Nat.add(z, Nat.mul(Nat.sub(G, 1n+gn), 1n+C)),
      C, Nat.sub(C, 0n), Equal.sym(Nat, Nat.sub(C, 0n), C, FT.FT.nat_sub_zero(C))))

def TB.need_p1_step(+gn: Nat, +kn: Nat, +G: Nat, +C: Nat,
    +hkn: {Nat.is_lt(kn, C) == True{} : Bool}) ->
  {Nat.add(Nat.sub(C, kn), Nat.mul(Nat.sub(G, 1n+gn), 1n+C))
   == 1n+Nat.add(Nat.sub(C, 1n+kn), Nat.mul(Nat.sub(G, 1n+gn), 1n+C)) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(Nat.sub(G, 1n+gn), 1n+C)),
    Nat.sub(C, kn), 1n+Nat.sub(C, 1n+kn), TB.nat_sub_step(kn, C, hkn))

def TB.fill_fb_fuel_ok(+G: Nat, +C: Nat) ->
  {Nat.is_le(Nat.mul(Nat.sub(G, 0n), 1n+C),
             Nat.add(Nat.mul(G, C), Nat.add(G, 64n))) == True{} : Bool}:
  +e1 : {Nat.mul(Nat.sub(G, 0n), 1n+C) == Nat.add(Nat.mul(G, C), G) : Nat} =
    Equal.trans(Nat,
      Nat.mul(Nat.sub(G, 0n), 1n+C),
      Nat.mul(G, 1n+C),
      Nat.add(Nat.mul(G, C), G),
      Equal.cong(Nat, Nat, z => Nat.mul(z, 1n+C), Nat.sub(G, 0n), G, FT.FT.nat_sub_zero(G)),
      TB.nat_mul_succ_r(G, C))
  Equal.trans(Bool,
    Nat.is_le(Nat.mul(Nat.sub(G, 0n), 1n+C), Nat.add(Nat.mul(G, C), Nat.add(G, 64n))),
    Nat.is_le(Nat.add(Nat.mul(G, C), G), Nat.add(Nat.mul(G, C), Nat.add(G, 64n))),
    True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.add(Nat.mul(G, C), Nat.add(G, 64n))),
      Nat.mul(Nat.sub(G, 0n), 1n+C), Nat.add(Nat.mul(G, C), G), e1),
    FT.FT.nat_add_le_add(Nat.mul(G, C), Nat.mul(G, C), G, Nat.add(G, 64n),
      NatProof.Nat.is_le_refl(Nat.mul(G, C)), FT.FT.nat_le_add_l(G, 64n)))

def TB.dp_fst(-A: Data, -B: Data, p: Arr.Arr.DPair<A, B>) -> A:
  Arr.DPair{x, y} = p
  x

def TB.dp_snd(-A: Data, -B: Data, p: Arr.Arr.DPair<A, B>) -> B:
  Arr.DPair{x, y} = p
  y

def TB.p1_eq01_c(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +i: U32, +kn: Nat, +b_row: Bool,
    +ei: {i == U32.from_nat(kn) : U32},
    +hkn: {Nat.is_lt(kn, U32.to_nat(c)) == True{} : Bool},
    +eb_row: {b_row == Nat.is_eq(1n+kn, U32.to_nat(c)) : Bool}) ->
  {A.eq01(U32.inc(i), c) == FA.FA.b01(b_row) : U32}:
  +i2 = U32.inc(i)
  +ei2 : {i2 == U32.from_nat(1n+kn) : U32} =
    Equal.cong(U32, U32, u => U32.inc(u), i, U32.from_nat(kn), ei)
  +hkn1_le : {Nat.is_le(1n+kn, U32.to_nat(c)) == True{} : Bool} =
    TB.succ_le_of_lt(kn, U32.to_nat(c), hkn)
  +ei2_nat : {U32.to_nat(i2) == 1n+kn : Nat} =
    Equal.trans(Nat, U32.to_nat(i2), U32.to_nat(U32.from_nat(1n+kn)), 1n+kn,
      Equal.cong(U32, Nat, u => U32.to_nat(u), i2, U32.from_nat(1n+kn), ei2),
      TB.cfg_from_nat_c(d, c, gg, pg, pc, cfg, 1n+kn, hkn1_le))
  Equal.trans(U32,
    A.eq01(i2, c),
    FA.FA.b01(Nat.is_eq(1n+kn, U32.to_nat(c))),
    FA.FA.b01(b_row),
    Equal.trans(U32,
      A.eq01(i2, c),
      FA.FA.b01(Nat.is_eq(U32.to_nat(i2), U32.to_nat(c))),
      FA.FA.b01(Nat.is_eq(1n+kn, U32.to_nat(c))),
      TB.eq01_nat(i2, c),
      Equal.cong(Nat, U32, z => FA.FA.b01(Nat.is_eq(z, U32.to_nat(c))),
        U32.to_nat(i2), 1n+kn, ei2_nat)),
    Equal.cong(Bool, U32, b => FA.FA.b01(b), Nat.is_eq(1n+kn, U32.to_nat(c)), b_row,
      Equal.sym(Bool, b_row, Nat.is_eq(1n+kn, U32.to_nat(c)), eb_row)))

def TB.p1_eq01_g(+d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +g: U32, +gn: Nat, +b_stop: Bool,
    +eg: {g == U32.from_nat(gn) : U32},
    +hgn: {Nat.is_lt(gn, U32.to_nat(gg)) == True{} : Bool},
    +eb_stop: {b_stop == Nat.is_eq(1n+gn, U32.to_nat(gg)) : Bool}) ->
  {A.eq01(U32.inc(g), gg) == FA.FA.b01(b_stop) : U32}:
  +g2 = U32.inc(g)
  +eg2 : {g2 == U32.from_nat(1n+gn) : U32} =
    Equal.cong(U32, U32, u => U32.inc(u), g, U32.from_nat(gn), eg)
  +hgn1_le : {Nat.is_le(1n+gn, U32.to_nat(gg)) == True{} : Bool} =
    TB.succ_le_of_lt(gn, U32.to_nat(gg), hgn)
  +eg2_nat : {U32.to_nat(g2) == 1n+gn : Nat} =
    Equal.trans(Nat, U32.to_nat(g2), U32.to_nat(U32.from_nat(1n+gn)), 1n+gn,
      Equal.cong(U32, Nat, u => U32.to_nat(u), g2, U32.from_nat(1n+gn), eg2),
      TB.cfg_from_nat_g(d, c, gg, pg, pc, cfg, 1n+gn, hgn1_le))
  Equal.trans(U32,
    A.eq01(g2, gg),
    FA.FA.b01(Nat.is_eq(1n+gn, U32.to_nat(gg))),
    FA.FA.b01(b_stop),
    Equal.trans(U32,
      A.eq01(g2, gg),
      FA.FA.b01(Nat.is_eq(U32.to_nat(g2), U32.to_nat(gg))),
      FA.FA.b01(Nat.is_eq(1n+gn, U32.to_nat(gg))),
      TB.eq01_nat(g2, gg),
      Equal.cong(Nat, U32, z => FA.FA.b01(Nat.is_eq(z, U32.to_nat(gg))),
        U32.to_nat(g2), 1n+gn, eg2_nat)),
    Equal.cong(Bool, U32, b => FA.FA.b01(b), Nat.is_eq(1n+gn, U32.to_nat(gg)), b_stop,
      Equal.sym(Bool, b_stop, Nat.is_eq(1n+gn, U32.to_nat(gg)), eb_stop)))

# Phase 1 branch split: continue current row, start next row, or finish.
def TB.fb_p1_split(+p: Nat, +g: U32, +i: U32, +gp: U32, +qb: TB.QBits,
    +c: U32, +gg: U32, +gn: Nat, +kn: Nat, +d: Nat, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +m0: EV.EV.Tr, +hd: EV.EV.TDepth(d, m0),
    b_row: Bool, b_stop: Bool,
    +eb_row: {b_row == Nat.is_eq(1n+kn, U32.to_nat(c)) : Bool},
    +eb_stop: {b_stop == Nat.is_eq(1n+gn, U32.to_nat(gg)) : Bool},
    +eg: {g == U32.from_nat(gn) : U32},
    +ei: {i == U32.from_nat(kn) : U32},
    +hgn: {Nat.is_lt(gn, U32.to_nat(gg)) == True{} : Bool},
    +hkn: {Nat.is_lt(kn, U32.to_nat(c)) == True{} : Bool},
    +egp: {gp == EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))) : U32},
    +eqb: {qb == TB.qbits_of(gp) : TB.QBits},
    +hf1: {Nat.is_le(Nat.add(Nat.sub(U32.to_nat(c), 1n+kn),
                     Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))), p) == True{} : Bool},
    a4: Array<U32>, +w: U32,
    +ev4: {EV.EV.view(a4)
           == TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), 1n+kn)
           : EV.EV.Tr},
    +ew: {w == EV.EV.vget(
                 TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), 1n+kn),
                 A.sel(A.eq01(U32.inc(i), c),
                   U32.add(G.off_gpack(c, gg), U32.inc(g)),
                   U32.add(G.off_cpack(c, gg), U32.inc(i)))) : U32},
    cont: @ph2: TB.Ph -> @g2: U32 -> @i2: U32 -> @gp2: U32 -> @qb2: TB.QBits ->
          @gn2: Nat -> @kn2: Nat -> @an: Array<U32> -> @vn: U32 ->
          TB.Inv(ph2, g2, i2, gp2, qb2, c, gg, gn2, kn2, m0, an, vn) ->
          {Nat.is_le(TB.fb_need(ph2, gn2, kn2, U32.to_nat(gg), U32.to_nat(c)), p) == True{} : Bool} ->
          {EV.EV.view(TB.fb_go_qb(p, TB.ph_u32(ph2), g2, i2, gp2, qb2, c, gg, (an, vn)))
           == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr}) ->
  {EV.EV.view(TB.fb_go_qb(p,
     A.sel(A.eq01(U32.inc(i), c), A.sel(A.eq01(U32.inc(g), gg), 2, 0), 1),
     A.sel(A.eq01(U32.inc(i), c), U32.inc(g), g),
     U32.inc(i), gp, qb, c, gg, (a4, w)))
   == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr}:
  match b_row b_stop:
    case False{} _:
      +i2 = U32.inc(i)
      +g2 = U32.inc(g)
      +ei2 : {i2 == U32.from_nat(1n+kn) : U32} =
        Equal.cong(U32, U32, u => U32.inc(u), i, U32.from_nat(kn), ei)
      +hkn1_le : {Nat.is_le(1n+kn, U32.to_nat(c)) == True{} : Bool} =
        TB.succ_le_of_lt(kn, U32.to_nat(c), hkn)
      +erow : {A.eq01(i2, c) == 0 : U32} =
        TB.p1_eq01_c(d, c, gg, pg, pc, cfg, i, kn, False{}, ei, hkn, eb_row)
      +hkn1_lt : {Nat.is_lt(1n+kn, U32.to_nat(c)) == True{} : Bool} =
        TB.lt_of_le_ne(1n+kn, U32.to_nat(c), hkn1_le,
          Equal.sym(Bool, False{}, Nat.is_eq(1n+kn, U32.to_nat(c)), eb_row))
      +eph : {A.sel(A.eq01(i2, c), A.sel(A.eq01(g2, gg), 2, 0), 1) == 1 : U32} =
        Equal.trans(U32,
          A.sel(A.eq01(i2, c), A.sel(A.eq01(g2, gg), 2, 0), 1),
          A.sel(0, A.sel(A.eq01(g2, gg), 2, 0), 1), 1,
          Equal.cong(U32, U32, r => A.sel(r, A.sel(A.eq01(g2, gg), 2, 0), 1),
            A.eq01(i2, c), 0, erow),
          FA.FA.sel_false(A.sel(A.eq01(g2, gg), 2, 0), 1))
      +eng : {A.sel(A.eq01(i2, c), g2, g) == g : U32} =
        Equal.trans(U32,
          A.sel(A.eq01(i2, c), g2, g), A.sel(0, g2, g), g,
          Equal.cong(U32, U32, r => A.sel(r, g2, g), A.eq01(i2, c), 0, erow),
          FA.FA.sel_false(g2, g))
      +eidx : {A.sel(A.eq01(i2, c), U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2))
               == U32.add(G.off_cpack(c, gg), U32.from_nat(1n+kn)) : U32} =
        Equal.trans(U32,
          A.sel(A.eq01(i2, c), U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2)),
          U32.add(G.off_cpack(c, gg), i2),
          U32.add(G.off_cpack(c, gg), U32.from_nat(1n+kn)),
          Equal.trans(U32,
            A.sel(A.eq01(i2, c), U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2)),
            A.sel(0, U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2)),
            U32.add(G.off_cpack(c, gg), i2),
            Equal.cong(U32, U32, r => A.sel(r, U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2)),
              A.eq01(i2, c), 0, erow),
            FA.FA.sel_false(U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2))),
          Equal.cong(U32, U32, u => U32.add(G.off_cpack(c, gg), u), i2, U32.from_nat(1n+kn), ei2))
      +hiu_lt : {Nat.is_lt(U32.to_nat(U32.from_nat(1n+kn)), U32.to_nat(c)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.from_nat(1n+kn)), U32.to_nat(c)),
          Nat.is_lt(1n+kn, U32.to_nat(c)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(c)),
            U32.to_nat(U32.from_nat(1n+kn)), 1n+kn,
            TB.cfg_from_nat_c(d, c, gg, pg, pc, cfg, 1n+kn, hkn1_le)),
          hkn1_lt)
      +cpb = TB.cpack_cell_bounds(d, c, gg, pg, pc, cfg, U32.from_nat(1n+kn), hiu_lt)
      +hge_c = TB.dp_fst(
                 {Nat.is_le(U32.to_nat(G.off_z1(c, gg)),
                            U32.to_nat(U32.add(G.off_cpack(c, gg), U32.from_nat(1n+kn)))) == True{} : Bool},
                 {Arr.Arr.u32_zero_from(d, U32.add(G.off_cpack(c, gg), U32.from_nat(1n+kn))) == True{} : Bool},
                 cpb)
      +hzf_c = TB.dp_snd(
                 {Nat.is_le(U32.to_nat(G.off_z1(c, gg)),
                            U32.to_nat(U32.add(G.off_cpack(c, gg), U32.from_nat(1n+kn)))) == True{} : Bool},
                 {Arr.Arr.u32_zero_from(d, U32.add(G.off_cpack(c, gg), U32.from_nat(1n+kn))) == True{} : Bool},
                 cpb)
      +m1 = TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), 1n+kn)
      +ew1 : {w == EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(1n+kn))) : U32} =
        Equal.trans(U32, w,
          EV.EV.vget(m1, U32.add(G.off_cpack(c, gg), U32.from_nat(1n+kn))),
          EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(1n+kn))),
          Equal.trans(U32, w,
            EV.EV.vget(m1, A.sel(A.eq01(i2, c), U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2))),
            EV.EV.vget(m1, U32.add(G.off_cpack(c, gg), U32.from_nat(1n+kn))),
            ew,
            Equal.cong(U32, U32, x => EV.EV.vget(m1, x),
              A.sel(A.eq01(i2, c), U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2)),
              U32.add(G.off_cpack(c, gg), U32.from_nat(1n+kn)), eidx)),
          TB.fb_state_frame_z1(d, c, gg, pg, pc, cfg, m0, hd, gn, 1n+kn,
            U32.add(G.off_cpack(c, gg), U32.from_nat(1n+kn)), hgn, hkn1_le, hzf_c, hge_c))
      +inv_next : TB.Inv1<g, i2, gp, qb, c, gg, gn, 1n+kn, m0, a4, w> =
        Inv1{eg, ei2, hgn, hkn1_lt, ev4, egp, eqb, ew1}
      %Equal.sym(U32, A.sel(A.eq01(i2, c), A.sel(A.eq01(g2, gg), 2, 0), 1), 1, eph) :
        {EV.EV.view(TB.fb_go_qb(p, _, A.sel(A.eq01(i2, c), g2, g), i2, gp, qb, c, gg, (a4, w)))
         == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr}
      %Equal.sym(U32, A.sel(A.eq01(i2, c), g2, g), g, eng) :
        {EV.EV.view(TB.fb_go_qb(p, 1, _, i2, gp, qb, c, gg, (a4, w)))
         == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr}
      cont(Ph1{}, g, i2, gp, qb, gn, 1n+kn, a4, w, inv_next, hf1)
    case True{} False{}:
      +i2 = U32.inc(i)
      +g2 = U32.inc(g)
      +eg2 : {g2 == U32.from_nat(1n+gn) : U32} =
        Equal.cong(U32, U32, u => U32.inc(u), g, U32.from_nat(gn), eg)
      +hkn1_le : {Nat.is_le(1n+kn, U32.to_nat(c)) == True{} : Bool} =
        TB.succ_le_of_lt(kn, U32.to_nat(c), hkn)
      +hgn1_le : {Nat.is_le(1n+gn, U32.to_nat(gg)) == True{} : Bool} =
        TB.succ_le_of_lt(gn, U32.to_nat(gg), hgn)
      +erow : {A.eq01(i2, c) == 1 : U32} =
        TB.p1_eq01_c(d, c, gg, pg, pc, cfg, i, kn, True{}, ei, hkn, eb_row)
      +estop : {A.eq01(g2, gg) == 0 : U32} =
        TB.p1_eq01_g(d, c, gg, pg, pc, cfg, g, gn, False{}, eg, hgn, eb_stop)
      +ekn_c : {1n+kn == U32.to_nat(c) : Nat} =
        TB.nat_eq_true(1n+kn, U32.to_nat(c),
          Equal.sym(Bool, True{}, Nat.is_eq(1n+kn, U32.to_nat(c)), eb_row))
      +eng : {A.sel(A.eq01(i2, c), g2, g) == g2 : U32} =
        Equal.trans(U32,
          A.sel(A.eq01(i2, c), g2, g), A.sel(1, g2, g), g2,
          Equal.cong(U32, U32, r => A.sel(r, g2, g), A.eq01(i2, c), 1, erow),
          FA.FA.sel_true(g2, g))
      +ev4_rows : {EV.EV.view(a4) == TB.fb_rows(m0, m0, c, gg, 1n+gn) : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr,
          EV.EV.view(a4),
          TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), 1n+kn),
          TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), U32.to_nat(c)),
          ev4,
          Equal.cong(Nat, EV.EV.Tr,
            k => TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), k),
            1n+kn, U32.to_nat(c), ekn_c))
      +hgn1_lt : {Nat.is_lt(1n+gn, U32.to_nat(gg)) == True{} : Bool} =
        TB.lt_of_le_ne(1n+gn, U32.to_nat(gg), hgn1_le,
          Equal.sym(Bool, False{}, Nat.is_eq(1n+gn, U32.to_nat(gg)), eb_stop))
      +eph : {A.sel(A.eq01(i2, c), A.sel(A.eq01(g2, gg), 2, 0), 1) == 0 : U32} =
        Equal.trans(U32,
          A.sel(A.eq01(i2, c), A.sel(A.eq01(g2, gg), 2, 0), 1),
          A.sel(A.eq01(g2, gg), 2, 0), 0,
          Equal.trans(U32,
            A.sel(A.eq01(i2, c), A.sel(A.eq01(g2, gg), 2, 0), 1),
            A.sel(1, A.sel(A.eq01(g2, gg), 2, 0), 1),
            A.sel(A.eq01(g2, gg), 2, 0),
            Equal.cong(U32, U32, r => A.sel(r, A.sel(A.eq01(g2, gg), 2, 0), 1),
              A.eq01(i2, c), 1, erow),
            FA.FA.sel_true(A.sel(A.eq01(g2, gg), 2, 0), 1)),
          Equal.trans(U32,
            A.sel(A.eq01(g2, gg), 2, 0), A.sel(0, 2, 0), 0,
            Equal.cong(U32, U32, s => A.sel(s, 2, 0), A.eq01(g2, gg), 0, estop),
            FA.FA.sel_false(2, 0)))
      +eidx : {A.sel(A.eq01(i2, c), U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2))
               == U32.add(G.off_gpack(c, gg), U32.from_nat(1n+gn)) : U32} =
        Equal.trans(U32,
          A.sel(A.eq01(i2, c), U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2)),
          U32.add(G.off_gpack(c, gg), g2),
          U32.add(G.off_gpack(c, gg), U32.from_nat(1n+gn)),
          Equal.trans(U32,
            A.sel(A.eq01(i2, c), U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2)),
            A.sel(1, U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2)),
            U32.add(G.off_gpack(c, gg), g2),
            Equal.cong(U32, U32, r => A.sel(r, U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2)),
              A.eq01(i2, c), 1, erow),
            FA.FA.sel_true(U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2))),
          Equal.cong(U32, U32, u => U32.add(G.off_gpack(c, gg), u), g2, U32.from_nat(1n+gn), eg2))
      +hgu_lt : {Nat.is_lt(U32.to_nat(U32.from_nat(1n+gn)), U32.to_nat(gg)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.from_nat(1n+gn)), U32.to_nat(gg)),
          Nat.is_lt(1n+gn, U32.to_nat(gg)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(gg)),
            U32.to_nat(U32.from_nat(1n+gn)), 1n+gn,
            TB.cfg_from_nat_g(d, c, gg, pg, pc, cfg, 1n+gn, hgn1_le)),
          hgn1_lt)
      +gpb = TB.gpack_cell_bounds(d, c, gg, pg, pc, cfg, U32.from_nat(1n+gn), hgu_lt)
      +hge_g = TB.dp_fst(
                 {Nat.is_le(U32.to_nat(G.off_z1(c, gg)),
                            U32.to_nat(U32.add(G.off_gpack(c, gg), U32.from_nat(1n+gn)))) == True{} : Bool},
                 {Arr.Arr.u32_zero_from(d, U32.add(G.off_gpack(c, gg), U32.from_nat(1n+gn))) == True{} : Bool},
                 gpb)
      +hzf_g = TB.dp_snd(
                 {Nat.is_le(U32.to_nat(G.off_z1(c, gg)),
                            U32.to_nat(U32.add(G.off_gpack(c, gg), U32.from_nat(1n+gn)))) == True{} : Bool},
                 {Arr.Arr.u32_zero_from(d, U32.add(G.off_gpack(c, gg), U32.from_nat(1n+gn))) == True{} : Bool},
                 gpb)
      +m1 = TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), 1n+kn)
      +ew0 : {w == EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(1n+gn))) : U32} =
        Equal.trans(U32, w,
          EV.EV.vget(m1, U32.add(G.off_gpack(c, gg), U32.from_nat(1n+gn))),
          EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(1n+gn))),
          Equal.trans(U32, w,
            EV.EV.vget(m1, A.sel(A.eq01(i2, c), U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2))),
            EV.EV.vget(m1, U32.add(G.off_gpack(c, gg), U32.from_nat(1n+gn))),
            ew,
            Equal.cong(U32, U32, x => EV.EV.vget(m1, x),
              A.sel(A.eq01(i2, c), U32.add(G.off_gpack(c, gg), g2), U32.add(G.off_cpack(c, gg), i2)),
              U32.add(G.off_gpack(c, gg), U32.from_nat(1n+gn)), eidx)),
          TB.fb_state_frame_z1(d, c, gg, pg, pc, cfg, m0, hd, gn, 1n+kn,
            U32.add(G.off_gpack(c, gg), U32.from_nat(1n+gn)), hgn, hkn1_le, hzf_g, hge_g))
      +esub0 : {Nat.sub(U32.to_nat(c), 1n+kn) == 0n : Nat} =
        Equal.trans(Nat, Nat.sub(U32.to_nat(c), 1n+kn),
          Nat.sub(U32.to_nat(c), U32.to_nat(c)), 0n,
          Equal.cong(Nat, Nat, z => Nat.sub(U32.to_nat(c), z), 1n+kn, U32.to_nat(c), ekn_c),
          TB.nat_sub_self(U32.to_nat(c)))
      +hf0 : {Nat.is_le(Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c)), p) == True{} : Bool} =
        Equal.trans(Bool,
          Nat.is_le(Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c)), p),
          Nat.is_le(Nat.add(Nat.sub(U32.to_nat(c), 1n+kn),
            Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))), p),
          True{},
          Equal.cong(Nat, Bool,
            z => Nat.is_le(Nat.add(z, Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))), p),
            0n, Nat.sub(U32.to_nat(c), 1n+kn),
            Equal.sym(Nat, Nat.sub(U32.to_nat(c), 1n+kn), 0n, esub0)),
          hf1)
      +inv_next : TB.Inv0<g2, c, gg, 1n+gn, m0, a4, w> =
        Inv0{eg2, hgn1_lt, ev4_rows, ew0}
      %Equal.sym(U32, A.sel(A.eq01(i2, c), A.sel(A.eq01(g2, gg), 2, 0), 1), 0, eph) :
        {EV.EV.view(TB.fb_go_qb(p, _, A.sel(A.eq01(i2, c), g2, g), i2, gp, qb, c, gg, (a4, w)))
         == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr}
      %Equal.sym(U32, A.sel(A.eq01(i2, c), g2, g), g2, eng) :
        {EV.EV.view(TB.fb_go_qb(p, 0, _, i2, gp, qb, c, gg, (a4, w)))
         == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr}
      cont(Ph0{}, g2, i2, gp, qb, 1n+gn, 0n, a4, w, inv_next, hf0)
    case True{} True{}:
      +i2 = U32.inc(i)
      +g2 = U32.inc(g)
      +erow : {A.eq01(i2, c) == 1 : U32} =
        TB.p1_eq01_c(d, c, gg, pg, pc, cfg, i, kn, True{}, ei, hkn, eb_row)
      +estop : {A.eq01(g2, gg) == 1 : U32} =
        TB.p1_eq01_g(d, c, gg, pg, pc, cfg, g, gn, True{}, eg, hgn, eb_stop)
      +ekn_c : {1n+kn == U32.to_nat(c) : Nat} =
        TB.nat_eq_true(1n+kn, U32.to_nat(c),
          Equal.sym(Bool, True{}, Nat.is_eq(1n+kn, U32.to_nat(c)), eb_row))
      +egn_g : {1n+gn == U32.to_nat(gg) : Nat} =
        TB.nat_eq_true(1n+gn, U32.to_nat(gg),
          Equal.sym(Bool, True{}, Nat.is_eq(1n+gn, U32.to_nat(gg)), eb_stop))
      +eng : {A.sel(A.eq01(i2, c), g2, g) == g2 : U32} =
        Equal.trans(U32,
          A.sel(A.eq01(i2, c), g2, g), A.sel(1, g2, g), g2,
          Equal.cong(U32, U32, r => A.sel(r, g2, g), A.eq01(i2, c), 1, erow),
          FA.FA.sel_true(g2, g))
      +eph : {A.sel(A.eq01(i2, c), A.sel(A.eq01(g2, gg), 2, 0), 1) == 2 : U32} =
        Equal.trans(U32,
          A.sel(A.eq01(i2, c), A.sel(A.eq01(g2, gg), 2, 0), 1),
          A.sel(A.eq01(g2, gg), 2, 0), 2,
          Equal.trans(U32,
            A.sel(A.eq01(i2, c), A.sel(A.eq01(g2, gg), 2, 0), 1),
            A.sel(1, A.sel(A.eq01(g2, gg), 2, 0), 1),
            A.sel(A.eq01(g2, gg), 2, 0),
            Equal.cong(U32, U32, r => A.sel(r, A.sel(A.eq01(g2, gg), 2, 0), 1),
              A.eq01(i2, c), 1, erow),
            FA.FA.sel_true(A.sel(A.eq01(g2, gg), 2, 0), 1)),
          Equal.trans(U32,
            A.sel(A.eq01(g2, gg), 2, 0), A.sel(1, 2, 0), 2,
            Equal.cong(U32, U32, s => A.sel(s, 2, 0), A.eq01(g2, gg), 1, estop),
            FA.FA.sel_true(2, 0)))
      +ev4_rows : {EV.EV.view(a4) == TB.fb_rows(m0, m0, c, gg, 1n+gn) : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr,
          EV.EV.view(a4),
          TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), 1n+kn),
          TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), U32.to_nat(c)),
          ev4,
          Equal.cong(Nat, EV.EV.Tr,
            k => TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), k),
            1n+kn, U32.to_nat(c), ekn_c))
      +ev_done : {EV.EV.view(a4) == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr, EV.EV.view(a4),
          TB.fb_rows(m0, m0, c, gg, 1n+gn),
          TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)),
          ev4_rows,
          Equal.cong(Nat, EV.EV.Tr, n => TB.fb_rows(m0, m0, c, gg, n),
            1n+gn, U32.to_nat(gg), egn_g))
      +inv_next : TB.Inv2<c, gg, m0, a4> = Inv2{ev_done}
      %Equal.sym(U32, A.sel(A.eq01(i2, c), A.sel(A.eq01(g2, gg), 2, 0), 1), 2, eph) :
        {EV.EV.view(TB.fb_go_qb(p, _, A.sel(A.eq01(i2, c), g2, g), i2, gp, qb, c, gg, (a4, w)))
         == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr}
      %Equal.sym(U32, A.sel(A.eq01(i2, c), g2, g), g2, eng) :
        {EV.EV.view(TB.fb_go_qb(p, 2, _, i2, gp, qb, c, gg, (a4, w)))
         == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr}
      cont(Ph2{}, g2, i2, gp, qb, U32.to_nat(gg), 0n, a4, w, inv_next,
        NatProof.Nat.is_le_zero_l(p))

def TB.fb_loop(fuel: Nat, ph: TB.Ph, +g: U32, +i: U32, +gp: U32, +qb: TB.QBits,
    +c: U32, +gg: U32, +gn: Nat, +kn: Nat, +d: Nat, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>, +m0: EV.EV.Tr, +hd: EV.EV.TDepth(d, m0),
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    a2: Array<U32>, +v: U32,
    inv: TB.Inv(ph, g, i, gp, qb, c, gg, gn, kn, m0, a2, v),
    +hfuel: {Nat.is_le(TB.fb_need(ph, gn, kn, U32.to_nat(gg), U32.to_nat(c)), fuel) == True{} : Bool}) ->
  {EV.EV.view(TB.fb_go_qb(fuel, TB.ph_u32(ph), g, i, gp, qb, c, gg, (a2, v)))
   == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr}:
  match fuel ph:
    case 0n Ph0{}:
      Inv0{+eg, +hgn, +ev, +evg} = inv
      +hb : {Nat.is_le(1n+Nat.add(Nat.sub(U32.to_nat(c), 0n),
               Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))), 0n) == True{} : Bool} =
        Equal.trans(Bool,
          Nat.is_le(1n+Nat.add(Nat.sub(U32.to_nat(c), 0n),
            Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))), 0n),
          Nat.is_le(Nat.mul(Nat.sub(U32.to_nat(gg), gn), 1n+U32.to_nat(c)), 0n),
          True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(z, 0n),
            1n+Nat.add(Nat.sub(U32.to_nat(c), 0n),
              Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))),
            Nat.mul(Nat.sub(U32.to_nat(gg), gn), 1n+U32.to_nat(c)),
            Equal.sym(Nat,
              Nat.mul(Nat.sub(U32.to_nat(gg), gn), 1n+U32.to_nat(c)),
              1n+Nat.add(Nat.sub(U32.to_nat(c), 0n),
                Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))),
              TB.need_p0_step(gn, U32.to_nat(gg), U32.to_nat(c), hgn))),
          hfuel)
      Empty.absurd(
        {EV.EV.view(TB.fb_go_qb(0n, 0, g, i, gp, qb, c, gg, (a2, v)))
         == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr},
        Logic.Proof.false_ne_true(hb))
    case 0n Ph1{}:
      Inv1{+eg, +ei, +hgn, +hkn, +ev, +egp, +eqb, +evc} = inv
      +hb : {Nat.is_le(1n+Nat.add(Nat.sub(U32.to_nat(c), 1n+kn),
               Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))), 0n) == True{} : Bool} =
        Equal.trans(Bool,
          Nat.is_le(1n+Nat.add(Nat.sub(U32.to_nat(c), 1n+kn),
            Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))), 0n),
          Nat.is_le(Nat.add(Nat.sub(U32.to_nat(c), kn),
            Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))), 0n),
          True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(z, 0n),
            1n+Nat.add(Nat.sub(U32.to_nat(c), 1n+kn),
              Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))),
            Nat.add(Nat.sub(U32.to_nat(c), kn),
              Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))),
            Equal.sym(Nat,
              Nat.add(Nat.sub(U32.to_nat(c), kn),
                Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))),
              1n+Nat.add(Nat.sub(U32.to_nat(c), 1n+kn),
                Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))),
              TB.need_p1_step(gn, kn, U32.to_nat(gg), U32.to_nat(c), hkn))),
          hfuel)
      Empty.absurd(
        {EV.EV.view(TB.fb_go_qb(0n, 1, g, i, gp, qb, c, gg, (a2, v)))
         == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr},
        Logic.Proof.false_ne_true(hb))
    case 0n Ph2{}:
      Inv2{+ev} = inv
      Equal.trans(EV.EV.Tr,
        EV.EV.view(TB.fb_go_qb(0n, 2, g, i, gp, qb, c, gg, (a2, v))),
        EV.EV.view(a2),
        TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)),
        Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x),
          TB.fb_go_qb(0n, 2, g, i, gp, qb, c, gg, (a2, v)), a2,
          TB.fb_step_zero_eq(2, g, i, gp, qb, c, gg, a2, v)),
        ev)
    case 1n++p Ph0{}:
      Inv0{+eg, +hgn, +ev, +evg} = inv
      +m_cur = TB.fb_rows(m0, m0, c, gg, gn)
      +hfp : {Nat.is_le(Nat.add(Nat.sub(U32.to_nat(c), 0n),
                Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))), p) == True{} : Bool} =
        Equal.trans(Bool,
          Nat.is_le(1n+Nat.add(Nat.sub(U32.to_nat(c), 0n),
            Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))), 1n+p),
          Nat.is_le(Nat.mul(Nat.sub(U32.to_nat(gg), gn), 1n+U32.to_nat(c)), 1n+p),
          True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(z, 1n+p),
            1n+Nat.add(Nat.sub(U32.to_nat(c), 0n),
              Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))),
            Nat.mul(Nat.sub(U32.to_nat(gg), gn), 1n+U32.to_nat(c)),
            Equal.sym(Nat,
              Nat.mul(Nat.sub(U32.to_nat(gg), gn), 1n+U32.to_nat(c)),
              1n+Nat.add(Nat.sub(U32.to_nat(c), 0n),
                Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))),
              TB.need_p0_step(gn, U32.to_nat(gg), U32.to_nat(c), hgn))),
          hfuel)
      +cpb0 = TB.cpack_cell_bounds(d, c, gg, pg, pc, cfg, 0, hc_pos)
      +hge_c0 = TB.dp_fst(
                  {Nat.is_le(U32.to_nat(G.off_z1(c, gg)),
                             U32.to_nat(U32.add(G.off_cpack(c, gg), 0))) == True{} : Bool},
                  {Arr.Arr.u32_zero_from(d, U32.add(G.off_cpack(c, gg), 0)) == True{} : Bool},
                  cpb0)
      +hzf_c0 = TB.dp_snd(
                  {Nat.is_le(U32.to_nat(G.off_z1(c, gg)),
                             U32.to_nat(U32.add(G.off_cpack(c, gg), 0))) == True{} : Bool},
                  {Arr.Arr.u32_zero_from(d, U32.add(G.off_cpack(c, gg), 0)) == True{} : Bool},
                  cpb0)
      +step_res : {EV.EV.view(TB.fb_go_qb(p, 1, g, 0, v, TB.qbits_of(v), c, gg,
                     Array.get(U32, a2, U32.add(G.off_cpack(c, gg), 0))))
                   == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr} =
        TB.read_use(
          q => {EV.EV.view(TB.fb_go_qb(p, 1, g, 0, v, TB.qbits_of(v), c, gg, q))
                == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr},
          a2, U32.add(G.off_cpack(c, gg), 0), m_cur, ev,
          a3 => +w => er => ev3 => ew =>
            +ew0 : {w == EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), 0)) : U32} =
              Equal.trans(U32, w,
                EV.EV.vget(m_cur, U32.add(G.off_cpack(c, gg), 0)),
                EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), 0)),
                ew,
                TB.fb_state_frame_z1(d, c, gg, pg, pc, cfg, m0, hd, gn, 0n,
                  U32.add(G.off_cpack(c, gg), 0), hgn,
                  NatProof.Nat.is_le_zero_l(U32.to_nat(c)), hzf_c0, hge_c0))
            TB.fb_loop(p, Ph1{}, g, 0, v, TB.qbits_of(v), c, gg, gn, 0n,
              d, pg, pc, cfg, m0, hd, hc_pos, a3, w,
              Inv1{eg, {==}, hgn, hc_pos, ev3, evg, {==}, ew0}, hfp))
      Equal.trans(EV.EV.Tr,
        EV.EV.view(TB.fb_go_qb(1n+p, 0, g, i, gp, qb, c, gg, (a2, v))),
        EV.EV.view(TB.fb_go_qb(p, 1, g, 0, v, TB.qbits_of(v), c, gg,
          Array.get(U32, a2, U32.add(G.off_cpack(c, gg), 0)))),
        TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)),
        Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x),
          TB.fb_go_qb(1n+p, 0, g, i, gp, qb, c, gg, (a2, v)),
          TB.fb_go_qb(p, 1, g, 0, v, TB.qbits_of(v), c, gg,
            Array.get(U32, a2, U32.add(G.off_cpack(c, gg), 0))),
          TB.fb_step0_eq(p, g, i, gp, qb, c, gg, a2, v)),
        step_res)
    case 1n++p Ph1{}:
      Inv1{+eg, +ei, +hgn, +hkn, +ev, +egp, +eqb, +evc} = inv
      +m_cur = TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), kn)
      +m_next = TB.fb_row(TB.fb_rows(m0, m0, c, gg, gn), m0, c, gg, U32.from_nat(gn), 1n+kn)
      +at = U32.add(U32.mul(g, c), i)
      +eat : {at == U32.add(U32.mul(U32.from_nat(gn), c), U32.from_nat(kn)) : U32} =
        TB.u32_add_cong(U32.mul(g, c), U32.mul(U32.from_nat(gn), c), i, U32.from_nat(kn),
          Equal.cong(U32, U32, u => U32.mul(u, c), g, U32.from_nat(gn), eg), ei)
      +erw : {TB.resp_qb(qb, gp, v)
              == TB.resp_words(
                   EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))),
                   EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(kn)))) : U32} =
        Equal.trans(U32,
          TB.resp_qb(qb, gp, v),
          TB.resp_words(gp, v),
          TB.resp_words(
            EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))),
            EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(kn)))),
          Equal.cong(TB.QBits, U32, q => TB.resp_qb(q, gp, v), qb, TB.qbits_of(gp), eqb),
          Equal.trans(U32,
            TB.resp_words(gp, v),
            TB.resp_words(EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))), v),
            TB.resp_words(
              EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))),
              EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(kn)))),
            Equal.cong(U32, U32, x => TB.resp_words(x, v), gp,
              EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))), egp),
            Equal.cong(U32, U32, x => TB.resp_words(EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))), x),
              v, EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(kn))), evc)))
      +evset_eq : {EV.EV.vset(m_cur, at, TB.resp_qb(qb, gp, v)) == m_next : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr,
          EV.EV.vset(m_cur, at, TB.resp_qb(qb, gp, v)),
          EV.EV.vset(m_cur, U32.add(U32.mul(U32.from_nat(gn), c), U32.from_nat(kn)), TB.resp_qb(qb, gp, v)),
          m_next,
          Equal.cong(U32, EV.EV.Tr, x => EV.EV.vset(m_cur, x, TB.resp_qb(qb, gp, v)),
            at, U32.add(U32.mul(U32.from_nat(gn), c), U32.from_nat(kn)), eat),
          Equal.cong(U32, EV.EV.Tr,
            val => EV.EV.vset(m_cur, U32.add(U32.mul(U32.from_nat(gn), c), U32.from_nat(kn)), val),
            TB.resp_qb(qb, gp, v),
            TB.resp_words(
              EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), U32.from_nat(gn))),
              EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), U32.from_nat(kn)))),
            erw))
      +hfp : {Nat.is_le(Nat.add(Nat.sub(U32.to_nat(c), 1n+kn),
                Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))), p) == True{} : Bool} =
        Equal.trans(Bool,
          Nat.is_le(1n+Nat.add(Nat.sub(U32.to_nat(c), 1n+kn),
            Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))), 1n+p),
          Nat.is_le(Nat.add(Nat.sub(U32.to_nat(c), kn),
            Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))), 1n+p),
          True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(z, 1n+p),
            1n+Nat.add(Nat.sub(U32.to_nat(c), 1n+kn),
              Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))),
            Nat.add(Nat.sub(U32.to_nat(c), kn),
              Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))),
            Equal.sym(Nat,
              Nat.add(Nat.sub(U32.to_nat(c), kn),
                Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))),
              1n+Nat.add(Nat.sub(U32.to_nat(c), 1n+kn),
                Nat.mul(Nat.sub(U32.to_nat(gg), 1n+gn), 1n+U32.to_nat(c))),
              TB.need_p1_step(gn, kn, U32.to_nat(gg), U32.to_nat(c), hkn))),
          hfuel)
      +idx = A.sel(A.eq01(U32.inc(i), c),
               U32.add(G.off_gpack(c, gg), U32.inc(g)),
               U32.add(G.off_cpack(c, gg), U32.inc(i)))
      +step_res : {EV.EV.view(TB.fb_go_qb(p,
                     A.sel(A.eq01(U32.inc(i), c), A.sel(A.eq01(U32.inc(g), gg), 2, 0), 1),
                     A.sel(A.eq01(U32.inc(i), c), U32.inc(g), g),
                     U32.inc(i), gp, qb, c, gg,
                     Array.get(U32, Array.set(U32, a2, at, TB.resp_qb(qb, gp, v)), idx)))
                   == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr} =
        TB.set_use(
          b => {EV.EV.view(TB.fb_go_qb(p,
                  A.sel(A.eq01(U32.inc(i), c), A.sel(A.eq01(U32.inc(g), gg), 2, 0), 1),
                  A.sel(A.eq01(U32.inc(i), c), U32.inc(g), g),
                  U32.inc(i), gp, qb, c, gg, Array.get(U32, b, idx)))
                == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr},
          a2, at, TB.resp_qb(qb, gp, v), m_cur, ev,
          a3 => es => ev3 =>
            TB.read_use(
              q => {EV.EV.view(TB.fb_go_qb(p,
                      A.sel(A.eq01(U32.inc(i), c), A.sel(A.eq01(U32.inc(g), gg), 2, 0), 1),
                      A.sel(A.eq01(U32.inc(i), c), U32.inc(g), g),
                      U32.inc(i), gp, qb, c, gg, q))
                    == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr},
              a3, idx, m_next,
              Equal.trans(EV.EV.Tr, EV.EV.view(a3),
                EV.EV.vset(m_cur, at, TB.resp_qb(qb, gp, v)), m_next, ev3, evset_eq),
              a4 => +w => er => ev4 => ew =>
                TB.fb_p1_split(p, g, i, gp, qb, c, gg, gn, kn, d, pg, pc, cfg, m0, hd,
                  Nat.is_eq(1n+kn, U32.to_nat(c)), Nat.is_eq(1n+gn, U32.to_nat(gg)),
                  {==}, {==}, eg, ei, hgn, hkn, egp, eqb, hfp, a4, w, ev4, ew,
                  ph2 => g2 => i2 => gp2 => qb2 => gn2 => kn2 => an => vn => inv2 => hf2 =>
                    TB.fb_loop(p, ph2, g2, i2, gp2, qb2, c, gg, gn2, kn2, d, pg, pc, cfg, m0, hd, hc_pos, an, vn, inv2, hf2))))
      Equal.trans(EV.EV.Tr,
        EV.EV.view(TB.fb_go_qb(1n+p, 1, g, i, gp, qb, c, gg, (a2, v))),
        EV.EV.view(TB.fb_go_qb(p,
          A.sel(A.eq01(U32.inc(i), c), A.sel(A.eq01(U32.inc(g), gg), 2, 0), 1),
          A.sel(A.eq01(U32.inc(i), c), U32.inc(g), g),
          U32.inc(i), gp, qb, c, gg,
          Array.get(U32, Array.set(U32, a2, at, TB.resp_qb(qb, gp, v)), idx))),
        TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)),
        Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x),
          TB.fb_go_qb(1n+p, 1, g, i, gp, qb, c, gg, (a2, v)),
          TB.fb_go_qb(p,
            A.sel(A.eq01(U32.inc(i), c), A.sel(A.eq01(U32.inc(g), gg), 2, 0), 1),
            A.sel(A.eq01(U32.inc(i), c), U32.inc(g), g),
            U32.inc(i), gp, qb, c, gg,
            Array.get(U32, Array.set(U32, a2, at, TB.resp_qb(qb, gp, v)), idx)),
          TB.fb_step1_eq(p, g, i, gp, qb, c, gg, a2, v)),
        step_res)
    case 1n++p Ph2{}:
      Inv2{+ev} = inv
      Equal.trans(EV.EV.Tr,
        EV.EV.view(TB.fb_go_qb(1n+p, 2, g, i, gp, qb, c, gg, (a2, v))),
        EV.EV.view(a2),
        TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)),
        Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x),
          TB.fb_go_qb(1n+p, 2, g, i, gp, qb, c, gg, (a2, v)), a2,
          TB.fb_step2_eq(p, g, i, gp, qb, c, gg, a2, v)),
        ev)

def TB.fill_fb_ops(-a: Array<U32>, +d: Nat, +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>,
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    +hg_pos: {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool},
    +m0: EV.EV.Tr, +em0: {m0 == EV.EV.view(a) : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m0), b2: Array<U32>, +eb2: {b2 == a : Array<U32>}) ->
  {EV.EV.view(T.fill_fb(c, gg, a))
   == TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)) : EV.EV.Tr}:
  +fuel = Nat.add(Nat.mul(U32.to_nat(gg), U32.to_nat(c)), Nat.add(U32.to_nat(gg), 64n))
  +qb0 : TB.QBits = QBits{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  +evm0 : {EV.EV.view(b2) == m0 : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(b2), EV.EV.view(a), m0,
      Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b2, a, eb2),
      Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
  +res_b2 : {EV.EV.view(TB.fb_go_qb(fuel, 0, 0, 0, 0, qb0, c, gg,
               Array.get(U32, b2, G.off_gpack(c, gg))))
             == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr} =
    TB.read_use(
      q => {EV.EV.view(TB.fb_go_qb(fuel, 0, 0, 0, 0, qb0, c, gg, q))
            == TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)) : EV.EV.Tr},
      b2, G.off_gpack(c, gg), m0, evm0,
      a1 => +w => er => ev1 => ew =>
        +ew0 : {w == EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), 0)) : U32} =
          Equal.trans(U32, w, EV.EV.vget(m0, G.off_gpack(c, gg)),
            EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), 0)), ew,
            Equal.cong(U32, U32, x => EV.EV.vget(m0, x),
              G.off_gpack(c, gg), U32.add(G.off_gpack(c, gg), 0),
              Equal.sym(U32, U32.add(G.off_gpack(c, gg), 0), G.off_gpack(c, gg),
                TB.u32_add_zero_r(G.off_gpack(c, gg)))))
        TB.fb_loop(fuel, Ph0{}, 0, 0, 0, qb0, c, gg, 0n, 0n, d, pg, pc, cfg,
          m0, hdm, hc_pos, a1, w, Inv0{{==}, hg_pos, ev1, ew0},
          TB.fill_fb_fuel_ok(U32.to_nat(gg), U32.to_nat(c))))
  +e_lhs : {EV.EV.view(T.fill_fb(c, gg, a))
            == EV.EV.view(TB.fb_go_qb(fuel, 0, 0, 0, 0, qb0, c, gg,
                 Array.get(U32, b2, G.off_gpack(c, gg)))) : EV.EV.Tr} =
    Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(T.fill_fb(c, gg, x)),
      a, b2, Equal.sym(Array<U32>, b2, a, eb2))
  +e_rhs : {TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg))
            == TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)) : EV.EV.Tr} =
    Equal.cong(EV.EV.Tr, EV.EV.Tr, t => TB.fb_rows(t, t, c, gg, U32.to_nat(gg)),
      m0, EV.EV.view(a), em0)
  Equal.trans(EV.EV.Tr,
    EV.EV.view(T.fill_fb(c, gg, a)),
    TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)),
    TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)),
    Equal.trans(EV.EV.Tr,
      EV.EV.view(T.fill_fb(c, gg, a)),
      EV.EV.view(TB.fb_go_qb(fuel, 0, 0, 0, 0, qb0, c, gg,
        Array.get(U32, b2, G.off_gpack(c, gg)))),
      TB.fb_rows(m0, m0, c, gg, U32.to_nat(gg)),
      e_lhs, res_b2),
    e_rhs)

def TB.fill_fb_td(-a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>,
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    +hg_pos: {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool},
    +m0: EV.EV.Tr, +em0: {m0 == EV.EV.view(a) : EV.EV.Tr},
    -a2: Array<U32>, +e2: {a2 == a : Array<U32>},
    dp: &b1: Array<U32> -> &b2: Array<U32> ->
        {b1 == a2 : Array<U32>} & {b2 == b1 : Array<U32>}) ->
  {EV.EV.view(T.fill_fb(c, gg, a))
   == TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)) : EV.EV.Tr}:
  (b1, dpb) = dp
  (b2, pe) = dpb
  (+eb1, +eb2) = pe
  +hdb1 : Arr.Arr.Depth(U32, d, b1) =
    Arr.Arr.depth_transport(U32, d, a2, b1, Equal.sym(Array<U32>, b1, a2, eb1),
      Arr.Arr.depth_transport(U32, d, a, a2, Equal.sym(Array<U32>, a2, a, e2), hd))
  +evba : {EV.EV.view(b1) == EV.EV.view(a) : EV.EV.Tr} =
    %(Equal.trans(Array<U32>, b1, a2, a, eb1, e2)) :
      {EV.EV.view(b1) == EV.EV.view(_) : EV.EV.Tr}
    {==}
  +evm0 : {EV.EV.view(b1) == m0 : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(b1), EV.EV.view(a), m0, evba,
      Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
  +hdm : EV.EV.TDepth(d, m0) =
    %evm0 : EV.EV.TDepth(d, _)
    EV.EV.tdepth_view(d, b1, hdb1)
  +eb2a : {b2 == a : Array<U32>} =
    Equal.trans(Array<U32>, b2, b1, a, eb2, Equal.trans(Array<U32>, b1, a2, a, eb1, e2))
  TB.fill_fb_ops(a, d, c, gg, pg, pc, cfg, hc_pos, hg_pos, m0, em0, hdm, b2, eb2a)

def TB.fill_fb_split(-a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>,
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    +hg_pos: {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool},
    dp: &a1: Array<U32> -> &a2: Array<U32> ->
        {a1 == a : Array<U32>} & {a2 == a1 : Array<U32>}) ->
  {EV.EV.view(T.fill_fb(c, gg, a))
   == TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)) : EV.EV.Tr}:
  (a1, dpb) = dp
  (a2, pe) = dpb
  (+ea1, +ea2) = pe
  +m0 : EV.EV.Tr = EV.EV.view(a1)
  +em0 : {m0 == EV.EV.view(a) : EV.EV.Tr} =
    %ea1 : {m0 == EV.EV.view(_) : EV.EV.Tr}
    {==}
  TB.fill_fb_td(a, d, hd, c, gg, pg, pc, cfg, hc_pos, hg_pos, m0, em0, a2,
    Equal.trans(Array<U32>, a2, a1, a, ea2, ea1), Arr.Arr.dup(U32, a2))

# Main view theorem for `T.fill_fb`: running `fill_fb(c, gg, a)` produces the
# view `TB.fb_rows(EV.view(a), EV.view(a), c, gg, U32.to_nat(gg))`.
def TB.fill_fb_view(a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>,
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    +hg_pos: {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool}) ->
  {EV.EV.view(T.fill_fb(c, gg, a))
   == TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)) : EV.EV.Tr}:
  TB.fill_fb_split(a, d, hd, c, gg, pg, pc, cfg, hc_pos, hg_pos, Arr.Arr.dup(U32, a))

# Cell corollary: after `fill_fb(c, gg, a)`, for every `g < gg` and `i < c`,
# cell `g * c + i` holds `TB.resp_words` of the packed words at `gpack[g]` and
# `cpack[i]`.
def TB.fill_fb_cell_go(-a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>,
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    +hg_pos: {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool},
    +g: U32, +i: U32,
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hi: {U32.is_lt(i, c) == True{} : Bool},
    dp: &a1: Array<U32> -> &a2: Array<U32> ->
        {a1 == a : Array<U32>} & {a2 == a1 : Array<U32>},
    dp0: &a0: Array<U32> -> &a3: Array<U32> ->
        {a0 == a : Array<U32>} & {a3 == a0 : Array<U32>}) ->
  {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a)), U32.add(U32.mul(g, c), i))
   == TB.resp_words(
        EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g)),
        EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i))) : U32}:
  (a1, dpb) = dp
  (a2, pe) = dpb
  (+ea1, +ea2) = pe
  (a0, dpb0) = dp0
  (a3, pe0) = dpb0
  (+ea0, +ea3) = pe0
  +ea2a : {a2 == a : Array<U32>} = Equal.trans(Array<U32>, a2, a1, a, ea2, ea1)
  +hdb1 : Arr.Arr.Depth(U32, d, a1) =
    Arr.Arr.depth_transport(U32, d, a, a1, Equal.sym(Array<U32>, a1, a, ea1), hd)
  +hdb2 : Arr.Arr.Depth(U32, d, a2) =
    Arr.Arr.depth_transport(U32, d, a, a2, Equal.sym(Array<U32>, a2, a, ea2a), hd)
  +m0 : EV.EV.Tr = EV.EV.view(a0)
  +em0 : {m0 == EV.EV.view(a) : EV.EV.Tr} =
    %ea0 : {m0 == EV.EV.view(_) : EV.EV.Tr}
    {==}
  +eva1m : {EV.EV.view(a1) == m0 : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(a1), EV.EV.view(a), m0,
      Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), a1, a, ea1),
      Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
  +hdt1 : EV.EV.TDepth(d, EV.EV.view(a1)) = EV.EV.tdepth_view(d, a1, hdb1)
  +hdt : EV.EV.TDepth(d, m0) =
    %eva1m : EV.EV.TDepth(d, _)
    hdt1
  +eview2 : {EV.EV.view(T.fill_fb(c, gg, a2))
             == TB.fb_rows(EV.EV.view(a2), EV.EV.view(a2), c, gg, U32.to_nat(gg)) : EV.EV.Tr} =
    TB.fill_fb_view(a2, d, hdb2, c, gg, pg, pc, cfg, hc_pos, hg_pos)
  +eview : {EV.EV.view(T.fill_fb(c, gg, a))
            == TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)) : EV.EV.Tr} =
    %ea2a : {EV.EV.view(T.fill_fb(c, gg, _))
             == TB.fb_rows(EV.EV.view(_), EV.EV.view(_), c, gg, U32.to_nat(gg)) : EV.EV.Tr}
    eview2
  +ec0 = TB.fb_rows_cell_u32(d, c, gg, pg, pc, cfg, m0, m0, hdt, g, i, hg, hi)
  +ec : {EV.EV.vget(TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)), U32.add(U32.mul(g, c), i))
         == TB.resp_words(
              EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g)),
              EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i))) : U32} =
    %em0 : {EV.EV.vget(TB.fb_rows(_, _, c, gg, U32.to_nat(gg)), U32.add(U32.mul(g, c), i))
            == TB.resp_words(
                 EV.EV.vget(_, U32.add(G.off_gpack(c, gg), g)),
                 EV.EV.vget(_, U32.add(G.off_cpack(c, gg), i))) : U32}
    ec0
  Equal.trans(U32,
    EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a)), U32.add(U32.mul(g, c), i)),
    EV.EV.vget(TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)), U32.add(U32.mul(g, c), i)),
    TB.resp_words(
      EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g)),
      EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i))),
    Equal.cong(EV.EV.Tr, U32, t => EV.EV.vget(t, U32.add(U32.mul(g, c), i)),
      EV.EV.view(T.fill_fb(c, gg, a)),
      TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)), eview),
    ec)

def TB.fill_fb_cell_s(-a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>,
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    +hg_pos: {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool},
    +g: U32, +i: U32,
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hi: {U32.is_lt(i, c) == True{} : Bool},
    dp: &b1: Array<U32> -> &b2: Array<U32> ->
        {b1 == a : Array<U32>} & {b2 == b1 : Array<U32>}) ->
  {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a)), U32.add(U32.mul(g, c), i))
   == TB.resp_words(
        EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g)),
        EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i))) : U32}:
  (b1, dpb) = dp
  (b2, pe) = dpb
  (+eb1, +eb2) = pe
  +eb2a : {b2 == a : Array<U32>} = Equal.trans(Array<U32>, b2, b1, a, eb2, eb1)
  dp1 = Arr.Arr.dup(U32, b1)
  dp2 = Arr.Arr.dup(U32, b2)
  TB.fill_fb_cell_go(a, d, hd, c, gg, pg, pc, cfg, hc_pos, hg_pos, g, i, hg, hi,
    %eb1 : (&a1: Array<U32> -> &a2: Array<U32> -> {a1 == _ : Array<U32>} & {a2 == a1 : Array<U32>}); dp1,
    %eb2a : (&a0: Array<U32> -> &a3: Array<U32> -> {a0 == _ : Array<U32>} & {a3 == a0 : Array<U32>}); dp2)

def TB.fill_fb_cell(a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>,
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    +hg_pos: {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool},
    +g: U32, +i: U32,
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hi: {U32.is_lt(i, c) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a)), U32.add(U32.mul(g, c), i))
   == TB.resp_words(
        EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g)),
        EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i))) : U32}:
  TB.fill_fb_cell_s(a, d, hd, c, gg, pg, pc, cfg, hc_pos, hg_pos, g, i, hg, hi,
    Arr.Arr.dup(U32, a))

# Frame corollary: `fill_fb(c, gg, a)` leaves every in-range cell `x >= off_z1`
# (everything outside the `gg * c` feedback table) unchanged.
def TB.fill_fb_frame_go(-a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>,
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    +hg_pos: {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool},
    +x: U32,
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hxz: {Nat.is_le(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(x)) == True{} : Bool},
    dp: &a1: Array<U32> -> &a2: Array<U32> ->
        {a1 == a : Array<U32>} & {a2 == a1 : Array<U32>},
    dp0: &a0: Array<U32> -> &a3: Array<U32> ->
        {a0 == a : Array<U32>} & {a3 == a0 : Array<U32>}) ->
  {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a)), x) == EV.EV.vget(EV.EV.view(a), x) : U32}:
  (a1, dpb) = dp
  (a2, pe) = dpb
  (+ea1, +ea2) = pe
  (a0, dpb0) = dp0
  (a3, pe0) = dpb0
  (+ea0, +ea3) = pe0
  +ea2a : {a2 == a : Array<U32>} = Equal.trans(Array<U32>, a2, a1, a, ea2, ea1)
  +hdb1 : Arr.Arr.Depth(U32, d, a1) =
    Arr.Arr.depth_transport(U32, d, a, a1, Equal.sym(Array<U32>, a1, a, ea1), hd)
  +hdb2 : Arr.Arr.Depth(U32, d, a2) =
    Arr.Arr.depth_transport(U32, d, a, a2, Equal.sym(Array<U32>, a2, a, ea2a), hd)
  +m0 : EV.EV.Tr = EV.EV.view(a0)
  +em0 : {m0 == EV.EV.view(a) : EV.EV.Tr} =
    %ea0 : {m0 == EV.EV.view(_) : EV.EV.Tr}
    {==}
  +eva1m : {EV.EV.view(a1) == m0 : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(a1), EV.EV.view(a), m0,
      Equal.cong(Array<U32>, EV.EV.Tr, z => EV.EV.view(z), a1, a, ea1),
      Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
  +hdt1 : EV.EV.TDepth(d, EV.EV.view(a1)) = EV.EV.tdepth_view(d, a1, hdb1)
  +hdt : EV.EV.TDepth(d, m0) =
    %eva1m : EV.EV.TDepth(d, _)
    hdt1
  +eview2 : {EV.EV.view(T.fill_fb(c, gg, a2))
             == TB.fb_rows(EV.EV.view(a2), EV.EV.view(a2), c, gg, U32.to_nat(gg)) : EV.EV.Tr} =
    TB.fill_fb_view(a2, d, hdb2, c, gg, pg, pc, cfg, hc_pos, hg_pos)
  +eview : {EV.EV.view(T.fill_fb(c, gg, a))
            == TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)) : EV.EV.Tr} =
    %ea2a : {EV.EV.view(T.fill_fb(c, gg, _))
             == TB.fb_rows(EV.EV.view(_), EV.EV.view(_), c, gg, U32.to_nat(gg)) : EV.EV.Tr}
    eview2
  +ez1 = TB.cfg_z1_nat(d, c, gg, pg, pc, cfg)
  +hx_prod : {Nat.is_le(Nat.mul(U32.to_nat(gg), U32.to_nat(c)), U32.to_nat(x)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.mul(U32.to_nat(gg), U32.to_nat(c)), U32.to_nat(x)),
      Nat.is_le(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(x)),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(z, U32.to_nat(x)),
        Nat.mul(U32.to_nat(gg), U32.to_nat(c)), U32.to_nat(G.off_z1(c, gg)),
        Equal.sym(Nat, U32.to_nat(G.off_z1(c, gg)), Nat.mul(U32.to_nat(gg), U32.to_nat(c)), ez1)),
      hxz)
  +ef0 = TB.fb_rows_frame_ge(d, c, gg, pg, pc, cfg, m0, m0, hdt,
           U32.to_nat(gg), x, NatProof.Nat.is_le_refl(U32.to_nat(gg)), hzx, hx_prod)
  +ef : {EV.EV.vget(TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)), x)
         == EV.EV.vget(EV.EV.view(a), x) : U32} =
    %em0 : {EV.EV.vget(TB.fb_rows(_, _, c, gg, U32.to_nat(gg)), x)
            == EV.EV.vget(_, x) : U32}
    ef0
  Equal.trans(U32,
    EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a)), x),
    EV.EV.vget(TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)), x),
    EV.EV.vget(EV.EV.view(a), x),
    Equal.cong(EV.EV.Tr, U32, t => EV.EV.vget(t, x),
      EV.EV.view(T.fill_fb(c, gg, a)),
      TB.fb_rows(EV.EV.view(a), EV.EV.view(a), c, gg, U32.to_nat(gg)), eview),
    ef)

def TB.fill_fb_frame_s(-a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>,
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    +hg_pos: {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool},
    +x: U32,
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hxz: {Nat.is_le(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(x)) == True{} : Bool},
    dp: &b1: Array<U32> -> &b2: Array<U32> ->
        {b1 == a : Array<U32>} & {b2 == b1 : Array<U32>}) ->
  {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a)), x) == EV.EV.vget(EV.EV.view(a), x) : U32}:
  (b1, dpb) = dp
  (b2, pe) = dpb
  (+eb1, +eb2) = pe
  +eb2a : {b2 == a : Array<U32>} = Equal.trans(Array<U32>, b2, b1, a, eb2, eb1)
  dp1 = Arr.Arr.dup(U32, b1)
  dp2 = Arr.Arr.dup(U32, b2)
  TB.fill_fb_frame_go(a, d, hd, c, gg, pg, pc, cfg, hc_pos, hg_pos, x, hzx, hxz,
    %eb1 : (&a1: Array<U32> -> &a2: Array<U32> -> {a1 == _ : Array<U32>} & {a2 == a1 : Array<U32>}); dp1,
    %eb2a : (&a0: Array<U32> -> &a3: Array<U32> -> {a0 == _ : Array<U32>} & {a3 == a0 : Array<U32>}); dp2)

def TB.fill_fb_frame(a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>,
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    +hg_pos: {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool},
    +x: U32,
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hxz: {Nat.is_le(U32.to_nat(G.off_z1(c, gg)), U32.to_nat(x)) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a)), x) == EV.EV.vget(EV.EV.view(a), x) : U32}:
  TB.fill_fb_frame_s(a, d, hd, c, gg, pg, pc, cfg, hc_pos, hg_pos, x, hzx, hxz,
    Arr.Arr.dup(U32, a))

# End-to-end corollary: cell `g * c + i` of `fill_fb(c, gg, a)` holds the base-3
# encoding of `Feedback.feedback` applied to the unpacked words at `gpack[g]`
# and `cpack[i]`.
def TB.fill_fb_feedback_go(-a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>,
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    +hg_pos: {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool},
    +g: U32, +i: U32,
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hi: {U32.is_lt(i, c) == True{} : Bool},
    dp: &a1: Array<U32> -> &a2: Array<U32> ->
        {a1 == a : Array<U32>} & {a2 == a1 : Array<U32>}) ->
  {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a)), U32.add(U32.mul(g, c), i))
   == TB.encode_b3_list(Feedback.feedback(
        TB.unpack_nat(EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g))),
        TB.unpack_nat(EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i))))) : U32}:
  (a1, dpb) = dp
  (a2, pe) = dpb
  (+ea1, +ea2) = pe
  +ea2a : {a2 == a : Array<U32>} = Equal.trans(Array<U32>, a2, a1, a, ea2, ea1)
  +hdb2 : Arr.Arr.Depth(U32, d, a2) =
    Arr.Arr.depth_transport(U32, d, a, a2, Equal.sym(Array<U32>, a2, a, ea2a), hd)
  +m0 : EV.EV.Tr = EV.EV.view(a1)
  +em0 : {m0 == EV.EV.view(a) : EV.EV.Tr} =
    %ea1 : {m0 == EV.EV.view(_) : EV.EV.Tr}
    {==}
  +ecell2 = TB.fill_fb_cell(a2, d, hdb2, c, gg, pg, pc, cfg, hc_pos, hg_pos, g, i, hg, hi)
  +ecell : {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a)), U32.add(U32.mul(g, c), i))
            == TB.resp_words(
                 EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g)),
                 EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i))) : U32} =
    %ea2a : {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, _)), U32.add(U32.mul(g, c), i))
             == TB.resp_words(
                  EV.EV.vget(EV.EV.view(_), U32.add(G.off_gpack(c, gg), g)),
                  EV.EV.vget(EV.EV.view(_), U32.add(G.off_cpack(c, gg), i))) : U32}
    ecell2
  +eresp1 = TB.resp_words_eq(
              EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), g)),
              EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), i)))
  +eresp : {TB.resp_words(
              EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g)),
              EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i)))
            == TB.encode_b3_list(Feedback.feedback(
                 TB.unpack_nat(EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g))),
                 TB.unpack_nat(EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i))))) : U32} =
    %em0 : {TB.resp_words(
              EV.EV.vget(_, U32.add(G.off_gpack(c, gg), g)),
              EV.EV.vget(_, U32.add(G.off_cpack(c, gg), i)))
            == TB.encode_b3_list(Feedback.feedback(
                 TB.unpack_nat(EV.EV.vget(_, U32.add(G.off_gpack(c, gg), g))),
                 TB.unpack_nat(EV.EV.vget(_, U32.add(G.off_cpack(c, gg), i))))) : U32}
    eresp1
  Equal.trans(U32,
    EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a)), U32.add(U32.mul(g, c), i)),
    TB.resp_words(
      EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g)),
      EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i))),
    TB.encode_b3_list(Feedback.feedback(
      TB.unpack_nat(EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g))),
      TB.unpack_nat(EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i))))),
    ecell, eresp)

def TB.fill_fb_feedback(a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    +c: U32, +gg: U32, +pg: Nat, +pc: Nat,
    +cfg: TB.FbCfg<d, c, gg, pg, pc>,
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    +hg_pos: {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool},
    +g: U32, +i: U32,
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hi: {U32.is_lt(i, c) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a)), U32.add(U32.mul(g, c), i))
   == TB.encode_b3_list(Feedback.feedback(
        TB.unpack_nat(EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g))),
        TB.unpack_nat(EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i))))) : U32}:
  TB.fill_fb_feedback_go(a, d, hd, c, gg, pg, pc, cfg, hc_pos, hg_pos, g, i, hg, hi,
    Arr.Arr.dup(U32, a))
