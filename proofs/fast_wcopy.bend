# Soundness of the witness copy `W.wcopy` (`src/fast/ttw.bend`).
#
# `W.wcopy(a, src, n, hint, c, gg)` copies the `n` set cells at `src` into the
# append-only witness arena at the cursor, writes the best-guess hint in the
# cell after the copy and stores `dst - off_wit + 1` in the result cell, so a
# nonzero result names the run of arena cells that holds the copy. A later copy
# is placed after this one because the cursor moves on; when the arena cannot
# hold another `n + 1` cells the whole table is cleared and the arena restarts
# at its first cell. This module proves the three statements a transposition
# table lookup needs: a nonzero result means the named cells hold the copied
# set, the copy stays inside the arena and moves the cursor past itself; every
# other cell (outside the table, outside the arena and not one of the three
# cursor cells) keeps its value; and either the table and the arena below the
# copy point are untouched, or the table is all zero (the arena was reused).
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_u32.bend as FU
import ./fast_arith.bend as FA
import ./fast_tbl.bend as FT
import ./fast_geo.bend as GL
import ./fast_view.bend as EV
import ./fast_ttw.bend as WTT
import ../src/fast/ttw.bend as W
import ../src/fast/geo.bend as G
import ../src/fast/arith.bend as A

# ---------------------------------------------------------------------------
# U32 arithmetic for the copy destination
# ---------------------------------------------------------------------------
#
# The code stores `dst - off_wit + 1` in the result cell and later recovers the
# destination as `off_wit + (result - 1)`, and it moves the cursor to
# `cur + n + 1`. The proofs below need the two cancellations `(a + b) - a == b`
# and `(a + b) - b == a` for operands whose sum does not wrap, and the identity
# `a + 1 == inc a`. `FA.FA.add_sub` is the only subtraction law Base provides: it
# says `y + (x - y) == x`, and one addition cancellation turns that into `x - y`
# being the difference.

# Adding the bit pattern `1` is the same as the carry chain of an increment:
# at the lowest bit `full_add(b, True, False)` and `full_add(b, False, True)`
# agree, and the carry into the next bit is `b` in both.
def WC.adc_one(+m: Nat, +w: Word(m)) ->
  {Word.adc(m, w, Arr.Arr.pow2_word(0n, m), False{}, False{})
   == Word.adc(m, w, Word.zero(m), False{}, True{}) : Word(m)}:
  match m:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{b, t}:
          match b:
            case False{}:
              {==}
            case True{}:
              {==}

# `inc` is adding one.
def WC.adc_zero_inc(+m: Nat, +w: Word(m)) ->
  {Word.adc(m, w, Word.zero(m), False{}, True{}) == Word.inc(m, w) : Word(m)}:
  match m:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{b, +t}:
          match b:
            case False{}:
              Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x},
                Word.adc(p, t, Word.zero(p), False{}, False{}), t,
                FA.FA.add_zero_r(p, t))
            case True{}:
              Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x},
                Word.adc(p, t, Word.zero(p), False{}, True{}), Word.inc(p, t),
                WC.adc_zero_inc(p, t))

def WC.add_one(+a: U32) -> {U32.add(a, 1) == U32.inc(a) : U32}:
  match a:
    case U32{+w}:
      Equal.trans(U32,
        U32{Word.adc(32n, w, Arr.Arr.pow2_word(0n, 32n), False{}, False{})},
        U32{Word.adc(32n, w, Word.zero(32n), False{}, True{})},
        U32{Word.inc(32n, w)},
        Equal.cong(Word(32n), U32, x => U32{x},
          Word.adc(32n, w, Arr.Arr.pow2_word(0n, 32n), False{}, False{}),
          Word.adc(32n, w, Word.zero(32n), False{}, True{}),
          WC.adc_one(32n, w)),
        Equal.cong(Word(32n), U32, x => U32{x},
          Word.adc(32n, w, Word.zero(32n), False{}, True{}),
          Word.inc(32n, w), WC.adc_zero_inc(32n, w)))

# `(a + b) - a == b` when the sum does not wrap. `FA.FA.add_sub` gives
# `a + ((a + b) - a) == a + b`, and cancelling the first operand of the word
# addition (after commuting both sides) leaves the difference.
def WC.add_sub_cancel(+a: U32, +b: U32) ->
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
            e1,
            Word.add_comm(32n, wa, wb)))
      +esub : {Word.sub(32n, Word.add(32n, wa, wb), wa) == wb : Word(32n)} =
        Arr.Arr.word_adc_inj_l(32n,
          Word.sub(32n, Word.add(32n, wa, wb), wa), wb, wa, False{}, False{}, e2)
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.sub(32n, Word.add(32n, wa, wb), wa), wb, esub)

# `(a + b) - b == a`, the same cancellation on the other operand.
def WC.add_sub_cancel_r(+a: U32, +b: U32) ->
  {U32.sub(U32.add(a, b), b) == a : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      +e1 : {Word.add(32n, wb, Word.sub(32n, Word.add(32n, wa, wb), wb))
             == Word.add(32n, wa, wb) : Word(32n)} =
        FA.FA.add_sub(32n, Word.add(32n, wa, wb), wb, True{})
      +e2 : {Word.add(32n, Word.sub(32n, Word.add(32n, wa, wb), wb), wb)
             == Word.add(32n, wa, wb) : Word(32n)} =
        Equal.trans(Word(32n),
          Word.add(32n, Word.sub(32n, Word.add(32n, wa, wb), wb), wb),
          Word.add(32n, wb, Word.sub(32n, Word.add(32n, wa, wb), wb)),
          Word.add(32n, wa, wb),
          Word.add_comm(32n, Word.sub(32n, Word.add(32n, wa, wb), wb), wb),
          e1)
      +esub : {Word.sub(32n, Word.add(32n, wa, wb), wb) == wa : Word(32n)} =
        Arr.Arr.word_adc_inj_l(32n,
          Word.sub(32n, Word.add(32n, wa, wb), wb), wa, wb, False{}, False{}, e2)
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.sub(32n, Word.add(32n, wa, wb), wb), wa, esub)

# `inc` removes its own step: `(inc a) - 1 == a`.
def WC.inc_sub_one(+a: U32) -> {U32.sub(U32.inc(a), 1) == a : U32}:
  %WC.add_one(a) : {U32.sub(_, 1) == a : U32}
  WC.add_sub_cancel_r(a, 1)

# ---------------------------------------------------------------------------
# Layout facts: the cell regions are ordered and inside 2^30
# ---------------------------------------------------------------------------
#
# A table lookup needs to know that the arena starts after the qgen block (so
# the three cursor cells are below `off_wit`), that the table ends before the
# arena (so clearing the table cannot touch a copy) and that everything fits
# below 2^30 so no offset addition wraps.

# `off_qgen + 768 <= off_wit`: the qgen block, the profile scratch, the mtab,
# and the greedy arena are all between them.
def WC.qgen_size_le_wit(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
            U32.to_nat(G.off_wit(c, g))) == True{} : Bool}:
  +h1 : {Nat.is_le(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
                   U32.to_nat(G.off_prof(c, g))) == True{} : Bool} =
    GL.GL.order_qgen_prof(c, g, h)
  +h2 : {Nat.is_le(U32.to_nat(G.off_prof(c, g)),
                   U32.to_nat(G.off_mtab(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_prof(c, g), G.prof_size(), G.off_mtab(c, g),
      GL.GL.off_prof_nat(c, g, h))
  +h3 : {Nat.is_le(U32.to_nat(G.off_mtab(c, g)),
                   U32.to_nat(G.off_greedy(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_mtab(c, g), G.mtab_size(), G.off_greedy(c, g),
      GL.GL.off_mtab_nat(c, g, h))
  +h4 : {Nat.is_le(U32.to_nat(G.off_greedy(c, g)),
                   U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_greedy(c, g), G.greedy_size(c), G.off_wit(c, g),
      GL.GL.off_greedy_nat(c, g, h))
  +h12 : {Nat.is_le(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
                    U32.to_nat(G.off_mtab(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
      U32.to_nat(G.off_prof(c, g)), U32.to_nat(G.off_mtab(c, g)), h1, h2)
  +h123 : {Nat.is_le(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
                     U32.to_nat(G.off_greedy(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
      U32.to_nat(G.off_mtab(c, g)), U32.to_nat(G.off_greedy(c, g)), h12, h3)
  NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
    U32.to_nat(G.off_greedy(c, g)), U32.to_nat(G.off_wit(c, g)), h123, h4)

# A qgen cell (an offset below the 768 cells of the block) is below the arena.
def WC.qgen_idx_lt_wit(+c: U32, +g: U32, +i: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool},
    +hi: {U32.is_lt(i, 768) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(i)),
             U32.to_nat(G.off_wit(c, g))) == True{} : Bool}:
  +ho : {U32.is_lt(G.off_qgen(c, g), 1073741824) == True{} : Bool} =
    GL.GL.off_qgen_lt(c, g, h)
  +hi30 : {U32.is_lt(i, 1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(i, 768, 1073741824, hi, GL.GL.k768_lt(c, g, h))
  +ha : {U32.to_nat(U32.add(G.off_qgen(c, g), i))
         == Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(i)) : Nat} =
    GL.GL.add_nat(G.off_qgen(c, g), i, ho, hi30)
  +hin : {Nat.is_lt(U32.to_nat(i), U32.to_nat(768)) == True{} : Bool} =
    GL.GL.with2({Nat.is_lt(U32.to_nat(i), U32.to_nat(768)) == True{} : Bool},
      U32.is_lt(i, 768), hi,
      h1 => h2 => Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(i), U32.to_nat(768)), U32.is_lt(i, 768), True{},
        Equal.sym(Bool, U32.is_lt(i, 768),
          Nat.is_lt(U32.to_nat(i), U32.to_nat(768)),
          FU.FU.u32_is_lt_nat(i, 768)),
        h1))
  +hlt : {Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(i)),
                   Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)))
          == True{} : Bool} =
    FT.FT.nat_lt_add_l(U32.to_nat(i), U32.to_nat(768),
      U32.to_nat(G.off_qgen(c, g)), hin)
  +hle : {Nat.is_le(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
                    U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
    WC.qgen_size_le_wit(c, g, h)
  +hn : {Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(i)),
                   U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(
      Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(i)),
      Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
      U32.to_nat(G.off_wit(c, g)), hlt, hle)
  hn

# A Nat order between the `to_nat` of two U32 values is the U32 comparison.
def WC.u32_lt_of_nat(+a: U32, +b: U32,
    +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)),
    True{}, FU.FU.u32_is_lt_nat(a, b), h)

def WC.u32_le_of_nat(+a: U32, +b: U32,
    +h: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_le(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)),
    True{}, FU.FU.u32_is_le_nat(a, b), h)

def WC.nat_lt_of_u32(+a: U32, +b: U32,
    +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b),
    True{}, Equal.sym(Bool, U32.is_lt(a, b),
      Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_lt_nat(a, b)), h)

def WC.nat_le_of_u32(+a: U32, +b: U32,
    +h: {U32.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(U32.to_nat(a), U32.to_nat(b)), U32.is_le(a, b),
    True{}, Equal.sym(Bool, U32.is_le(a, b),
      Nat.is_le(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_le_nat(a, b)), h)

# `Nat.is_lt` of a `U32.to_nat` against a sum.
def WC.lt_of_nat_eq(+x: U32, +s: Nat, +t: Nat,
    +he: {U32.to_nat(x) == s : Nat},
    +h: {Nat.is_lt(s, t) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(x), t) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), t), Nat.is_lt(s, t), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, t), U32.to_nat(x), s, he), h)

def WC.le_of_nat_eq(+x: U32, +s: Nat, +t: Nat,
    +he: {U32.to_nat(x) == s : Nat},
    +h: {Nat.is_le(s, t) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(x), t) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(U32.to_nat(x), t), Nat.is_le(s, t), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, t), U32.to_nat(x), s, he), h)

# `a + k` on U32 is the Nat sum, for `k` below the qgen block's size.
def WC.qgen_add_nat(+c: U32, +g: U32, +k: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool},
    +hk: {U32.is_lt(k, 768) == True{} : Bool}) ->
  {U32.to_nat(U32.add(G.off_qgen(c, g), k))
   == Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k)) : Nat}:
  GL.GL.add_nat(G.off_qgen(c, g), k, GL.GL.off_qgen_lt(c, g, h),
    GL.GL.lt_lt_trans(k, 768, 1073741824, hk, GL.GL.k768_lt(c, g, h)))

# A qgen cell is below the arena.
def WC.qgen_cell_lt_wit(+c: U32, +g: U32, +k: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool},
    +hk: {U32.is_lt(k, 768) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(U32.add(G.off_qgen(c, g), k)),
             U32.to_nat(G.off_wit(c, g))) == True{} : Bool}:
  WC.lt_of_nat_eq(U32.add(G.off_qgen(c, g), k),
    Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k)),
    U32.to_nat(G.off_wit(c, g)),
    WC.qgen_add_nat(c, g, k, h, hk),
    WC.qgen_idx_lt_wit(c, g, k, h, hk))

# Two qgen cells keep their literal order.
def WC.qgen_cell_lt(+c: U32, +g: U32, +k1: U32, +k2: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool},
    +hk1: {U32.is_lt(k1, 768) == True{} : Bool},
    +hk2: {U32.is_lt(k2, 768) == True{} : Bool},
    +hk: {U32.is_lt(k1, k2) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(U32.add(G.off_qgen(c, g), k1)),
             U32.to_nat(U32.add(G.off_qgen(c, g), k2))) == True{} : Bool}:
  +h1 : {U32.to_nat(U32.add(G.off_qgen(c, g), k1))
         == Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k1)) : Nat} =
    WC.qgen_add_nat(c, g, k1, h, hk1)
  +h2 : {U32.to_nat(U32.add(G.off_qgen(c, g), k2))
         == Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k2)) : Nat} =
    WC.qgen_add_nat(c, g, k2, h, hk2)
  +hin : {Nat.is_lt(U32.to_nat(k1), U32.to_nat(k2)) == True{} : Bool} =
    WC.nat_lt_of_u32(k1, k2, hk)
  +hs : {Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k1)),
                   Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k2)))
         == True{} : Bool} =
    FT.FT.nat_lt_add_l(U32.to_nat(k1), U32.to_nat(k2),
      U32.to_nat(G.off_qgen(c, g)), hin)
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(U32.add(G.off_qgen(c, g), k1)),
      U32.to_nat(U32.add(G.off_qgen(c, g), k2))),
    Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k1)),
      Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k2))),
    True{},
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(G.off_qgen(c, g), k1)),
        U32.to_nat(U32.add(G.off_qgen(c, g), k2))),
      Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k1)),
        U32.to_nat(U32.add(G.off_qgen(c, g), k2))),
      Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k1)),
        Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k2))),
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z, U32.to_nat(U32.add(G.off_qgen(c, g), k2))),
        U32.to_nat(U32.add(G.off_qgen(c, g), k1)),
        Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k1)), h1),
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k1)), z),
        U32.to_nat(U32.add(G.off_qgen(c, g), k2)),
        Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k2)), h2)),
    hs)

# The arena starts above the qgen block's end, so it is above 0.
def WC.off_wit_lt_total(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool},
    +hw: {Nat.is_lt(0n, U32.to_nat(G.wit_size(c))) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.total_size(c, g)))
   == True{} : Bool}:
  +hs : {Nat.is_lt(Nat.add(U32.to_nat(G.off_wit(c, g)), 0n),
                   Nat.add(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.wit_size(c)))) == True{} : Bool} =
    FT.FT.nat_lt_add_l(0n, U32.to_nat(G.wit_size(c)),
      U32.to_nat(G.off_wit(c, g)), hw)
  +hl : {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                   Nat.add(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.wit_size(c)))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
        Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c)))),
      Nat.is_lt(Nat.add(U32.to_nat(G.off_wit(c, g)), 0n),
        Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c)))),
      True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z, Nat.add(U32.to_nat(G.off_wit(c, g)),
          U32.to_nat(G.wit_size(c)))),
        U32.to_nat(G.off_wit(c, g)), Nat.add(U32.to_nat(G.off_wit(c, g)), 0n),
        Equal.sym(Nat, Nat.add(U32.to_nat(G.off_wit(c, g)), 0n),
          U32.to_nat(G.off_wit(c, g)),
          NatProof.NatPrf.add_zero(U32.to_nat(G.off_wit(c, g))))),
      hs)
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.total_size(c, g))),
    Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
      Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c)))),
    True{},
    Equal.cong(Nat, Bool,
      z => Nat.is_lt(U32.to_nat(G.off_wit(c, g)), z),
      U32.to_nat(G.total_size(c, g)),
      Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c))),
      GL.GL.off_wit_nat(c, g, h)),
    hl)

# Below the whole array is below the cell count of the view.
def WC.zf_of_total(+d: Nat, +c: U32, +g: U32, +y: U32,
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hy: {Nat.is_lt(U32.to_nat(y), U32.to_nat(G.total_size(c, g)))
          == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, y) == True{} : Bool}:
  FT.FT.u32_zero_from_of_to_nat_lt(d, y,
    NatProof.Nat.is_lt_le_trans(U32.to_nat(y),
      U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d), hy,
      NatProof.Nat.is_le_of_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d),
        hfit)))

# ---------------------------------------------------------------------------
# Index arithmetic for the copied cells
# ---------------------------------------------------------------------------

# `j` is below the array size when it is below the copy prefix length.
def WC.idx_lt_pow2(+d: Nat, +j: Nat, +N: Nat,
    +hjN: {Nat.is_lt(j, N) == True{} : Bool},
    +hNd: {Nat.is_lt(N, FT.FT.pow2(d)) == True{} : Bool}) ->
  {Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool}:
  NatProof.Nat.is_lt_le_trans(j, N, FT.FT.pow2(d), hjN,
    NatProof.Nat.is_le_of_lt(N, FT.FT.pow2(d), hNd))

# `a + from_nat j` on U32 is the Nat sum, for both operands below 2^30.
def WC.add_from_nat(+d: Nat, +a: U32, +j: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +ha: {U32.is_lt(a, 1073741824) == True{} : Bool},
    +haf: {U32.is_lt(U32.from_nat(j), 1073741824) == True{} : Bool},
    +hj: {Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool}) ->
  {U32.to_nat(U32.add(a, U32.from_nat(j))) == Nat.add(U32.to_nat(a), j) : Nat}:
  +hn : {U32.to_nat(U32.from_nat(j)) == j : Nat} =
    FT.FT.u32_to_nat_from_nat(d, j, hd, hj)
  Equal.trans(Nat, U32.to_nat(U32.add(a, U32.from_nat(j))),
    Nat.add(U32.to_nat(a), U32.to_nat(U32.from_nat(j))),
    Nat.add(U32.to_nat(a), j),
    GL.GL.add_nat(a, U32.from_nat(j), ha, haf),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(a), z),
      U32.to_nat(U32.from_nat(j)), j, hn))

# A cell of the copy range is inside the array.
def WC.zf_cell(+d: Nat, +a: U32, +j: Nat, +k: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +ha: {U32.is_lt(a, 1073741824) == True{} : Bool},
    +haf: {U32.is_lt(U32.from_nat(j), 1073741824) == True{} : Bool},
    +hjk: {Nat.is_lt(j, k) == True{} : Bool},
    +hkd: {Nat.is_lt(Nat.add(U32.to_nat(a), k), FT.FT.pow2(d))
           == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, U32.add(a, U32.from_nat(j))) == True{} : Bool}:
  +he : {U32.to_nat(U32.add(a, U32.from_nat(j))) == Nat.add(U32.to_nat(a), j)
         : Nat} =
    WC.add_from_nat(d, a, j, hd, ha, haf,
      NatProof.Nat.is_lt_le_trans(j, Nat.add(U32.to_nat(a), k), FT.FT.pow2(d),
        NatProof.Nat.is_lt_le_trans(j, k, Nat.add(U32.to_nat(a), k), hjk,
          NatProof.Nat.is_le_add_self_l(U32.to_nat(a), k)),
        NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(a), k), FT.FT.pow2(d),
          hkd)))
  +hlt : {Nat.is_lt(Nat.add(U32.to_nat(a), j), FT.FT.pow2(d))
          == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(a), j),
      Nat.add(U32.to_nat(a), k), FT.FT.pow2(d),
      FT.FT.nat_lt_add_l(j, k, U32.to_nat(a), hjk),
      NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(a), k), FT.FT.pow2(d), hkd))
  FT.FT.u32_zero_from_of_to_nat_lt(d, U32.add(a, U32.from_nat(j)),
    WC.lt_of_nat_eq(U32.add(a, U32.from_nat(j)),
      Nat.add(U32.to_nat(a), j), FT.FT.pow2(d), he, hlt))

# A disjunction of two Bools, eliminated into a Type-valued branch.
def WC.or_elim(-T: Type, +a: Bool, +b: Bool, h: {Bool.or(a, b) == True{} : Bool},
    ka: {a == True{} : Bool} -> T, kb: {b == True{} : Bool} -> T) -> T:
  match a:
    case True{}:
      ka({==})
    case False{}:
      kb(h)

def WC.or_l(+a: Bool, +b: Bool, +h: {a == True{} : Bool}) ->
  {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({Bool.or(False{}, b) == True{} : Bool},
        Logic.Proof.false_ne_true(h))

def WC.or_r(+a: Bool, +b: Bool, +h: {b == True{} : Bool}) ->
  {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

# ---------------------------------------------------------------------------
# The copy as a view: `WC.cpyv` applies the copies, `WC.pe` says they agree
# ---------------------------------------------------------------------------

# The first `k` cells of the copy at `dst` hold the `k` source cells.
def WC.pe(+t: EV.EV.Tr, +s: EV.EV.Tr, +src: U32, +dst: U32, k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++j:
      Bool.and(WC.pe(t, s, src, dst, j),
        U32.is_eq(EV.EV.vget(t, U32.add(dst, U32.from_nat(j))),
                  EV.EV.vget(s, U32.add(src, U32.from_nat(j)))))

# The view after copying the first `k` cells of `s` at `src` to `dst`.
def WC.cpyv(+t: EV.EV.Tr, +s: EV.EV.Tr, +src: U32, +dst: U32, k: Nat) -> EV.EV.Tr:
  match k:
    case 0n:
      t
    case 1n++j:
      EV.EV.vset(WC.cpyv(t, s, src, dst, j), U32.add(dst, U32.from_nat(j)),
        EV.EV.vget(s, U32.add(src, U32.from_nat(j))))

# Writing keeps the depth of the view.
def WC.cpyv_depth(+d: Nat, +t: EV.EV.Tr, +s: EV.EV.Tr, +src: U32, +dst: U32,
    +k: Nat, +hd: EV.EV.TDepth(d, t)) -> EV.EV.TDepth(d, WC.cpyv(t, s, src, dst, k)):
  match k:
    case 0n:
      hd
    case 1n++j:
      EV.EV.tdepth_vset(d, WC.cpyv(t, s, src, dst, j),
        U32.add(dst, U32.from_nat(j)),
        EV.EV.vget(s, U32.add(src, U32.from_nat(j))),
        WC.cpyv_depth(d, t, s, src, dst, j, hd))

# The last copied cell holds its source cell.
def WC.cpyv_cell(+d: Nat, +t: EV.EV.Tr, +s: EV.EV.Tr, +src: U32, +dst: U32,
    +j: Nat, +hd: EV.EV.TDepth(d, t)) ->
  {EV.EV.vget(WC.cpyv(t, s, src, dst, 1n+j), U32.add(dst, U32.from_nat(j)))
   == EV.EV.vget(s, U32.add(src, U32.from_nat(j))) : U32}:
  EV.EV.vget_vset_same(d, WC.cpyv(t, s, src, dst, j),
    U32.add(dst, U32.from_nat(j)), EV.EV.vget(s, U32.add(src, U32.from_nat(j))),
    WC.cpyv_depth(d, t, s, src, dst, j, hd))

# ---------------------------------------------------------------------------
# A statement guarded by the result cell
# ---------------------------------------------------------------------------
#
# `wrescell` is 0 until the copy finishes and nonzero afterwards, so every fact
# about a finished copy is stated as "a nonzero result implies it".

type WC.Sound<-x: U32, P: Data> is Data:
  STrue{e: {U32.is_eq(x, 0) == False{} : Bool}, p: P}
  SFalse{e: {x == 0 : U32}}

def WC.sound_zero(-x: U32, P: Data, +e: {x == 0 : U32}) -> WC.Sound<x, P>:
  SFalse{e}

def WC.sound_apply(-x: U32, P: Data, s: WC.Sound<x, P>,
    +h: {U32.is_eq(x, 0) == False{} : Bool}) -> P:
  match s:
    case STrue{e, p}:
      p
    case SFalse{e}:
      +et : {U32.is_eq(x, 0) == True{} : Bool} =
        Equal.trans(Bool, U32.is_eq(x, 0), U32.is_eq(0, 0), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, 0), x, 0, e),
          Arr.Arr.u32_is_eq_refl(0))
      Empty.absurd(P, Logic.Proof.false_ne_true(
        Equal.trans(Bool, False{}, U32.is_eq(x, 0), True{},
          Equal.sym(Bool, U32.is_eq(x, 0), False{}, h), et)))

# What a finished copy states about the array view.
def WC.CopySpec(+m0: EV.EV.Tr, +m: EV.EV.Tr, +src: U32, +dst: U32, +n: U32,
    +N: Nat, +hint: U32, +c: U32, +gg: U32, +cur: U32) -> Type:
  {WC.pe(m, m0, src, dst, N) == True{} : Bool}
  & {EV.EV.vget(m, U32.add(dst, n)) == hint : U32}
  & {EV.EV.vget(m, W.wcurcell(c, gg)) == U32.add(U32.add(cur, n), 1) : U32}
  & {EV.EV.vget(m, W.wrescell(c, gg)) == U32.inc(cur) : U32}

# The view after the three phase-3 writes.
def WC.final(+m: EV.EV.Tr, +wc: U32, +cx: U32, +hn: U32, +hint: U32,
    +wr: U32, +rv: U32) -> EV.EV.Tr:
  EV.EV.vset(EV.EV.vset(EV.EV.vset(m, wc, cx), hn, hint), wr, rv)

# `a < a + 1`.
def WC.lt_add_one(+a: Nat) -> {Nat.is_lt(a, Nat.add(a, 1n)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      WC.lt_add_one(p)

# The facts of one copy cell: it is inside the array, its U32 index is below
# 2^30, and its `to_nat` is the Nat sum.
def WC.dcell(+d: Nat, +c: U32, +g: U32, +dst: U32, +j: Nat, +k: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(dst), k), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), k), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hdst30: {U32.is_lt(dst, 1073741824) == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hjk: {Nat.is_lt(j, k) == True{} : Bool}) ->
  Arr.Arr.DPair<{Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool},
    Arr.Arr.DPair<{U32.is_lt(U32.from_nat(j), 1073741824) == True{} : Bool},
      Arr.Arr.DPair<{U32.to_nat(U32.add(dst, U32.from_nat(j)))
                     == Nat.add(U32.to_nat(dst), j) : Nat},
        {Nat.is_lt(Nat.add(U32.to_nat(dst), j),
                   U32.to_nat(G.total_size(c, g))) == True{} : Bool}>>>:
  Arr.DPair{+hkd, +hkT} = pd
  +hjj : {Nat.is_lt(j, Nat.add(U32.to_nat(dst), k)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(j, k, Nat.add(U32.to_nat(dst), k), hjk,
      NatProof.Nat.is_le_add_self_l(U32.to_nat(dst), k))
  +hjd : {Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(j, Nat.add(U32.to_nat(dst), k), FT.FT.pow2(d),
      hjj, NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(dst), k), FT.FT.pow2(d),
        hkd))
  +h_lt_a : {Nat.is_lt(Nat.add(U32.to_nat(dst), j),
                       Nat.add(U32.to_nat(dst), k)) == True{} : Bool} =
    FT.FT.nat_lt_add_l(j, k, U32.to_nat(dst), hjk)
  +h_lt_a1 : {Nat.is_lt(Nat.add(U32.to_nat(dst), j),
                        Nat.add(Nat.add(U32.to_nat(dst), k), 1n))
              == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dst), j),
      Nat.add(U32.to_nat(dst), k), Nat.add(Nat.add(U32.to_nat(dst), k), 1n),
      h_lt_a, NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(dst), k),
        Nat.add(Nat.add(U32.to_nat(dst), k), 1n),
        WC.lt_add_one(Nat.add(U32.to_nat(dst), k))))
  +h_lt_T : {Nat.is_lt(Nat.add(U32.to_nat(dst), j),
                       U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dst), j),
      Nat.add(Nat.add(U32.to_nat(dst), k), 1n), U32.to_nat(G.total_size(c, g)),
      h_lt_a1, hkT)
  +h_jT : {Nat.is_lt(j, U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(j, Nat.add(U32.to_nat(dst), j),
      U32.to_nat(G.total_size(c, g)),
      NatProof.Nat.is_le_add_self_l(U32.to_nat(dst), j), h_lt_T)
  +hnn : {U32.to_nat(U32.from_nat(j)) == j : Nat} =
    FT.FT.u32_to_nat_from_nat(d, j, hd, hjd)
  +haf0 : {Nat.is_lt(U32.to_nat(U32.from_nat(j)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.from_nat(j)), U32.to_nat(G.total_size(c, g))),
      Nat.is_lt(j, U32.to_nat(G.total_size(c, g))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(G.total_size(c, g))),
        U32.to_nat(U32.from_nat(j)), j, hnn),
      h_jT)
  +haf : {U32.is_lt(U32.from_nat(j), 1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(U32.from_nat(j), G.total_size(c, g), 1073741824,
      WC.u32_lt_of_nat(U32.from_nat(j), G.total_size(c, g), haf0), htot30)
  +he : {U32.to_nat(U32.add(dst, U32.from_nat(j)))
         == Nat.add(U32.to_nat(dst), j) : Nat} =
    WC.add_from_nat(d, dst, j, hd, hdst30, haf, hjd)
  Arr.DPair{hjd, Arr.DPair{haf, Arr.DPair{he, h_lt_T}}}

# The copy-range disjunction weakens with the prefix length.
def WC.out_weaken(+dst: U32, +j: Nat, +x: U32,
    +h: {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
                 Nat.is_le(Nat.add(U32.to_nat(dst), 1n+j), U32.to_nat(x)))
         == True{} : Bool}) ->
  {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
           Nat.is_le(Nat.add(U32.to_nat(dst), j), U32.to_nat(x)))
   == True{} : Bool}:
  WC.or_elim(
    {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
             Nat.is_le(Nat.add(U32.to_nat(dst), j), U32.to_nat(x)))
     == True{} : Bool},
    Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
    Nat.is_le(Nat.add(U32.to_nat(dst), 1n+j), U32.to_nat(x)), h,
    ha => WC.or_l(Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
      Nat.is_le(Nat.add(U32.to_nat(dst), j), U32.to_nat(x)), ha),
    hb => WC.or_r(Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
      Nat.is_le(Nat.add(U32.to_nat(dst), j), U32.to_nat(x)),
      NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(dst), j),
        Nat.add(U32.to_nat(dst), 1n+j), U32.to_nat(x),
        NatProof.Nat.is_le_add_l(j, 1n+j, U32.to_nat(dst),
          NatProof.Nat.is_le_of_lt(j, 1n+j,
            NatProof.Nat.is_lt_succ_self(j))),
        hb)))


# ---------------------------------------------------------------------------
# Reading one copied cell out of a true copy prefix
# ---------------------------------------------------------------------------

# `j < k + 1` and not `j < k` give `j == k`.
def WC.lt_succ_eq(+j: Nat, +k: Nat,
    +h1: {Nat.is_lt(j, 1n+k) == True{} : Bool},
    +h2: {Nat.is_lt(j, k) == False{} : Bool}) -> {j == k : Nat}:
  match j k:
    case 0n 0n:
      {==}
    case 0n 1n+kp:
      Empty.absurd({0n == 1n+kp : Nat}, Logic.Proof.false_ne_true(
        Equal.sym(Bool, True{}, False{}, h2)))
    case 1n+jp 0n:
      Empty.absurd({1n+jp == 0n : Nat}, Logic.Proof.false_ne_true(
        Equal.trans(Bool, False{}, Nat.is_lt(jp, 0n), True{},
          Equal.sym(Bool, Nat.is_lt(jp, 0n), False{},
            FT.FT.nat_lt_zero_false(jp)), h1)))
    case 1n+jp 1n+kp:
      Equal.cong(Nat, Nat, x => 1n+x, jp, kp, WC.lt_succ_eq(jp, kp, h1, h2))

def WC.pe_split(+t: EV.EV.Tr, +s: EV.EV.Tr, +src: U32, +dst: U32, +Np: Nat,
    +j: Nat, +b: Bool, +eb: {b == Nat.is_lt(j, Np) : Bool},
    +hp: {WC.pe(t, s, src, dst, Np) == True{} : Bool},
    +hc: {U32.is_eq(EV.EV.vget(t, U32.add(dst, U32.from_nat(Np))),
                    EV.EV.vget(s, U32.add(src, U32.from_nat(Np)))) == True{}
         : Bool},
    +hj: {Nat.is_lt(j, 1n+Np) == True{} : Bool},
    ih: {Nat.is_lt(j, Np) == True{} : Bool} ->
        {EV.EV.vget(t, U32.add(dst, U32.from_nat(j)))
         == EV.EV.vget(s, U32.add(src, U32.from_nat(j))) : U32}) ->
  {EV.EV.vget(t, U32.add(dst, U32.from_nat(j)))
   == EV.EV.vget(s, U32.add(src, U32.from_nat(j))) : U32}:
  match b:
    case True{}:
      ih(Equal.sym(Bool, True{}, Nat.is_lt(j, Np), eb))
    case False{}:
      +ej : {j == Np : Nat} =
        WC.lt_succ_eq(j, Np, hj, Equal.sym(Bool, False{}, Nat.is_lt(j, Np), eb))
      +evv : {EV.EV.vget(t, U32.add(dst, U32.from_nat(Np)))
              == EV.EV.vget(s, U32.add(src, U32.from_nat(Np))) : U32} =
        Arr.Arr.u32_is_eq_true(
          EV.EV.vget(t, U32.add(dst, U32.from_nat(Np))),
          EV.EV.vget(s, U32.add(src, U32.from_nat(Np))), hc)
      %Equal.sym(Nat, j, Np, ej) :
        {EV.EV.vget(t, U32.add(dst, U32.from_nat(_)))
         == EV.EV.vget(s, U32.add(src, U32.from_nat(_))) : U32}
      evv

# A true copy prefix gives every cell inside it.
def WC.pe_true(+t: EV.EV.Tr, +s: EV.EV.Tr, +src: U32, +dst: U32, +N: Nat,
    +j: Nat,
    +p: {WC.pe(t, s, src, dst, N) == True{} : Bool},
    +hj: {Nat.is_lt(j, N) == True{} : Bool}) ->
  {EV.EV.vget(t, U32.add(dst, U32.from_nat(j)))
   == EV.EV.vget(s, U32.add(src, U32.from_nat(j))) : U32}:
  match N:
    case 0n:
      Empty.absurd(
        {EV.EV.vget(t, U32.add(dst, U32.from_nat(j)))
         == EV.EV.vget(s, U32.add(src, U32.from_nat(j))) : U32},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Nat.is_lt(j, 0n),
          True{}, Equal.sym(Bool, Nat.is_lt(j, 0n), False{},
            FT.FT.nat_lt_zero_false(j)), hj)))
    case 1n++Np:
      +hp : {WC.pe(t, s, src, dst, Np) == True{} : Bool} =
        Logic.Proof.and_true_l(WC.pe(t, s, src, dst, Np),
          U32.is_eq(EV.EV.vget(t, U32.add(dst, U32.from_nat(Np))),
                    EV.EV.vget(s, U32.add(src, U32.from_nat(Np)))), p)
      +hc : {U32.is_eq(EV.EV.vget(t, U32.add(dst, U32.from_nat(Np))),
                       EV.EV.vget(s, U32.add(src, U32.from_nat(Np)))) == True{}
             : Bool} =
        Logic.Proof.and_true_r(WC.pe(t, s, src, dst, Np),
          U32.is_eq(EV.EV.vget(t, U32.add(dst, U32.from_nat(Np))),
                    EV.EV.vget(s, U32.add(src, U32.from_nat(Np)))), p)
      WC.pe_split(t, s, src, dst, Np, j, Nat.is_lt(j, Np), {==}, hp, hc, hj,
        hlt => WC.pe_true(t, s, src, dst, Np, j, hp, hlt))

# ---------------------------------------------------------------------------
# A write outside both ranges leaves the copy prefix alone
# ---------------------------------------------------------------------------

def WC.pref_j(+d: Nat, +c: U32, +g: U32, +dst: U32, +j: Nat, +k: Nat,
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(dst), k), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), k), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hjk: {Nat.is_lt(j, k) == True{} : Bool}) ->
  Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(dst), j), FT.FT.pow2(d))
                 == True{} : Bool},
    {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), j), 1n),
               U32.to_nat(G.total_size(c, g))) == True{} : Bool}>:
  Arr.DPair{+hkd, +hkT} = pd
  +hltj : {Nat.is_lt(Nat.add(U32.to_nat(dst), j),
                     Nat.add(U32.to_nat(dst), k)) == True{} : Bool} =
    FT.FT.nat_lt_add_l(j, k, U32.to_nat(dst), hjk)
  +hle : {Nat.is_le(Nat.add(U32.to_nat(dst), j),
                    Nat.add(U32.to_nat(dst), k)) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(dst), j),
      Nat.add(U32.to_nat(dst), k), hltj)
  Arr.DPair{
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dst), j),
      Nat.add(U32.to_nat(dst), k), FT.FT.pow2(d), hltj,
      NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(dst), k), FT.FT.pow2(d),
        hkd)),
    NatProof.Nat.is_le_trans(Nat.add(Nat.add(U32.to_nat(dst), j), 1n),
      Nat.add(Nat.add(U32.to_nat(dst), k), 1n),
      U32.to_nat(G.total_size(c, g)),
      NatProof.Nat.is_le_add_r(Nat.add(U32.to_nat(dst), j),
        Nat.add(U32.to_nat(dst), k), 1n, hle),
      hkT)}


def WC.pe_set_step(+d: Nat, +c: U32, +g: U32, +t: EV.EV.Tr, +s: EV.EV.Tr,
    +src: U32, +dst: U32, +j: Nat, +i: U32, +v: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(dst, 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(dst), 1n+j), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), 1n+j), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +ps: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), 1n+j), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), 1n+j), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hzi: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +houtd: {Bool.or(Nat.is_lt(U32.to_nat(i), U32.to_nat(dst)),
                     Nat.is_le(Nat.add(U32.to_nat(dst), 1n+j), U32.to_nat(i)))
             == True{} : Bool},
    +houts: {Bool.or(Nat.is_lt(U32.to_nat(i), U32.to_nat(src)),
                     Nat.is_le(Nat.add(U32.to_nat(src), 1n+j), U32.to_nat(i)))
             == True{} : Bool},
    dsub: Arr.Arr.DPair<{Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool},
            Arr.Arr.DPair<{U32.is_lt(U32.from_nat(j), 1073741824) == True{}
                           : Bool},
              Arr.Arr.DPair<{U32.to_nat(U32.add(dst, U32.from_nat(j)))
                             == Nat.add(U32.to_nat(dst), j) : Nat},
                {Nat.is_lt(Nat.add(U32.to_nat(dst), j),
                           U32.to_nat(G.total_size(c, g))) == True{}
                 : Bool}>>>,
    ssub: Arr.Arr.DPair<{Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool},
            Arr.Arr.DPair<{U32.is_lt(U32.from_nat(j), 1073741824) == True{}
                           : Bool},
              Arr.Arr.DPair<{U32.to_nat(U32.add(src, U32.from_nat(j)))
                             == Nat.add(U32.to_nat(src), j) : Nat},
                {Nat.is_lt(Nat.add(U32.to_nat(src), j),
                           U32.to_nat(G.total_size(c, g))) == True{}
                 : Bool}>>>,
    ih: {WC.pe(EV.EV.vset(t, i, v), s, src, dst, j)
         == WC.pe(t, s, src, dst, j) : Bool}) ->
  {WC.pe(EV.EV.vset(t, i, v), s, src, dst, 1n+j)
   == WC.pe(t, s, src, dst, 1n+j) : Bool}:
  Arr.DPair{+dj1, +drest} = dsub
  Arr.DPair{+daf, +drest2} = drest
  Arr.DPair{+dhe, +dhT} = drest2
  Arr.DPair{+sj1, +srest} = ssub
  Arr.DPair{+saf, +srest2} = srest
  Arr.DPair{+she, +shT} = srest2
  +hjk : {Nat.is_lt(j, 1n+j) == True{} : Bool} =
    NatProof.Nat.is_lt_succ_self(j)
  +cell : U32 = U32.add(dst, U32.from_nat(j))
  +scell : U32 = U32.add(src, U32.from_nat(j))
  +hzcell : {Arr.Arr.u32_zero_from(d, cell) == True{} : Bool} =
    WC.zf_of_total(d, c, g, cell, hfit,
      WC.lt_of_nat_eq(cell, Nat.add(U32.to_nat(dst), j),
        U32.to_nat(G.total_size(c, g)), dhe, dhT))
  +hneqi : {U32.is_eq(i, cell) == False{} : Bool} =
    WC.or_elim({U32.is_eq(i, cell) == False{} : Bool},
      Nat.is_lt(U32.to_nat(i), U32.to_nat(dst)),
      Nat.is_le(Nat.add(U32.to_nat(dst), 1n+j), U32.to_nat(i)), houtd,
      ha => GL.GL.ne_idx(i, cell,
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat(cell)),
          Nat.is_lt(U32.to_nat(i), Nat.add(U32.to_nat(dst), j)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(i), z),
            U32.to_nat(cell), Nat.add(U32.to_nat(dst), j), dhe),
          NatProof.Nat.is_lt_le_trans(U32.to_nat(i), U32.to_nat(dst),
            Nat.add(U32.to_nat(dst), j), ha,
            FT.FT.nat_le_add_l(U32.to_nat(dst), j)))),
      hb => GL.GL.ne_idx_sym(i, cell,
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(cell), U32.to_nat(i)),
          Nat.is_lt(Nat.add(U32.to_nat(dst), j), U32.to_nat(i)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(i)),
            U32.to_nat(cell), Nat.add(U32.to_nat(dst), j), dhe),
          NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dst), j),
            Nat.add(U32.to_nat(dst), 1n+j), U32.to_nat(i),
            FT.FT.nat_lt_add_l(j, 1n+j, U32.to_nat(dst), hjk), hb))))
  +ecell : {EV.EV.vget(EV.EV.vset(t, i, v), cell) == EV.EV.vget(t, cell) : U32} =
    EV.EV.vget_vset_diff(d, t, i, cell, v, hd, hlt, hzi, hzcell, hneqi)
  +evs : U32 = EV.EV.vget(s, scell)
  +eB : {U32.is_eq(EV.EV.vget(EV.EV.vset(t, i, v), cell), evs)
         == U32.is_eq(EV.EV.vget(t, cell), evs) : Bool} =
    Equal.cong(U32, Bool, z => U32.is_eq(z, evs),
      EV.EV.vget(EV.EV.vset(t, i, v), cell), EV.EV.vget(t, cell), ecell)
  Equal.trans(Bool,
    Bool.and(WC.pe(EV.EV.vset(t, i, v), s, src, dst, j),
      U32.is_eq(EV.EV.vget(EV.EV.vset(t, i, v), cell), evs)),
    Bool.and(WC.pe(t, s, src, dst, j),
      U32.is_eq(EV.EV.vget(EV.EV.vset(t, i, v), cell), evs)),
    Bool.and(WC.pe(t, s, src, dst, j), U32.is_eq(EV.EV.vget(t, cell), evs)),
    Equal.cong(Bool, Bool, z => Bool.and(z,
        U32.is_eq(EV.EV.vget(EV.EV.vset(t, i, v), cell), evs)),
      WC.pe(EV.EV.vset(t, i, v), s, src, dst, j),
      WC.pe(t, s, src, dst, j), ih),
    Equal.cong(Bool, Bool, z => Bool.and(WC.pe(t, s, src, dst, j), z),
      U32.is_eq(EV.EV.vget(EV.EV.vset(t, i, v), cell), evs),
      U32.is_eq(EV.EV.vget(t, cell), evs), eB))

# `WC.pe` only reads the cells at `dst + j` and `src + j` for `j < k`, so a
# write at a cell outside both ranges leaves it unchanged.
def WC.pe_set(+d: Nat, +c: U32, +g: U32, +t: EV.EV.Tr, +s: EV.EV.Tr,
    +src: U32, +dst: U32, +k: Nat, +i: U32, +v: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(dst, 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(dst), k), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), k), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +ps: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), k), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), k), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hzi: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +houtd: {Bool.or(Nat.is_lt(U32.to_nat(i), U32.to_nat(dst)),
                     Nat.is_le(Nat.add(U32.to_nat(dst), k), U32.to_nat(i)))
             == True{} : Bool},
    +houts: {Bool.or(Nat.is_lt(U32.to_nat(i), U32.to_nat(src)),
                     Nat.is_le(Nat.add(U32.to_nat(src), k), U32.to_nat(i)))
             == True{} : Bool}) ->
  {WC.pe(EV.EV.vset(t, i, v), s, src, dst, k)
   == WC.pe(t, s, src, dst, k) : Bool}:
  match k:
    case 0n:
      Arr.DPair{a0, b0} = pd
      Arr.DPair{c0, d0} = ps
      {==}
    case 1n++j:
      Arr.DPair{+hkd, +hkT} = pd
      Arr.DPair{+hks, +hkTs} = ps
      +hjk : {Nat.is_lt(j, 1n+j) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_self(j)
      WC.pe_set_step(d, c, g, t, s, src, dst, j, i, v, hd, hlt, hfit, htot30,
        hdst30, hsrc30, pd, ps, hzi, houtd, houts,
        WC.dcell(d, c, g, dst, j, 1n+j, hlt, hfit, pd, hdst30, htot30, hjk),
        WC.dcell(d, c, g, src, j, 1n+j, hlt, hfit, ps, hsrc30, htot30, hjk),
        WC.pe_set(d, c, g, t, s, src, dst, j, i, v, hd, hlt, hfit, htot30,
          hdst30, hsrc30,
          WC.pref_j(d, c, g, dst, j, k, pd,
            NatProof.Nat.is_lt_succ_self(j)),
          WC.pref_j(d, c, g, src, j, k, ps,
            NatProof.Nat.is_lt_succ_self(j)),
          hzi, WC.out_weaken(dst, j, i, houtd),
          WC.out_weaken(src, j, i, houts)))

# The facts of the copy prefix at length `j`, derived from those at `k`.
def WC.cpyv_pe_step(+d: Nat, +c: U32, +g: U32, +t: EV.EV.Tr, +s: EV.EV.Tr,
    +src: U32, +dst: U32, +j: Nat,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(dst, 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(dst)) == True{} : Bool},
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(dst), j), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), j), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +ps: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), j), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), j), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    dsub: Arr.Arr.DPair<{Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool},
            Arr.Arr.DPair<{U32.is_lt(U32.from_nat(j), 1073741824) == True{}
                           : Bool},
              Arr.Arr.DPair<{U32.to_nat(U32.add(dst, U32.from_nat(j)))
                             == Nat.add(U32.to_nat(dst), j) : Nat},
                {Nat.is_lt(Nat.add(U32.to_nat(dst), j),
                           U32.to_nat(G.total_size(c, g))) == True{}
                 : Bool}>>>,
    ih: {WC.pe(WC.cpyv(t, s, src, dst, j), s, src, dst, j) == True{} : Bool}) ->
  {WC.pe(WC.cpyv(t, s, src, dst, 1n+j), s, src, dst, 1n+j) == True{} : Bool}:
  Arr.DPair{+hkdj, +hkTj} = pd
  Arr.DPair{+hksj, +hkTsj} = ps
  Arr.DPair{+hjd, +drest} = dsub
  Arr.DPair{+haf, +drest2} = drest
  Arr.DPair{+dhe, +dhT} = drest2
  +cell : U32 = U32.add(dst, U32.from_nat(j))
  +scell : U32 = U32.add(src, U32.from_nat(j))
  +v : U32 = EV.EV.vget(s, scell)
  +hdj : EV.EV.TDepth(d, WC.cpyv(t, s, src, dst, j)) =
    WC.cpyv_depth(d, t, s, src, dst, j, hd)
  +hzcell : {Arr.Arr.u32_zero_from(d, cell) == True{} : Bool} =
    WC.zf_of_total(d, c, g, cell, hfit,
      WC.lt_of_nat_eq(cell, Nat.add(U32.to_nat(dst), j),
        U32.to_nat(G.total_size(c, g)), dhe, dhT))
  +hle1 : {Nat.is_le(Nat.add(U32.to_nat(dst), j), U32.to_nat(cell))
           == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.add(U32.to_nat(dst), j), U32.to_nat(cell)),
      Nat.is_le(Nat.add(U32.to_nat(dst), j), Nat.add(U32.to_nat(dst), j)),
      True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_le(Nat.add(U32.to_nat(dst), j), z),
        U32.to_nat(cell), Nat.add(U32.to_nat(dst), j), dhe),
      NatProof.Nat.is_le_refl(Nat.add(U32.to_nat(dst), j)))
  +houtd : {Bool.or(Nat.is_lt(U32.to_nat(cell), U32.to_nat(dst)),
                    Nat.is_le(Nat.add(U32.to_nat(dst), j), U32.to_nat(cell)))
            == True{} : Bool} =
    WC.or_r(Nat.is_lt(U32.to_nat(cell), U32.to_nat(dst)),
      Nat.is_le(Nat.add(U32.to_nat(dst), j), U32.to_nat(cell)), hle1)
  +hles : {Nat.is_le(Nat.add(U32.to_nat(src), j), Nat.add(U32.to_nat(dst), j))
           == True{} : Bool} =
    NatProof.Nat.is_le_add_r(U32.to_nat(src), U32.to_nat(dst), j, hsd)
  +hles2 : {Nat.is_le(Nat.add(U32.to_nat(src), j), U32.to_nat(cell))
            == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(U32.to_nat(src), j),
      Nat.add(U32.to_nat(dst), j), U32.to_nat(cell),
      Equal.sym(Nat, U32.to_nat(cell), Nat.add(U32.to_nat(dst), j), dhe), hles)
  +houts : {Bool.or(Nat.is_lt(U32.to_nat(cell), U32.to_nat(src)),
                    Nat.is_le(Nat.add(U32.to_nat(src), j), U32.to_nat(cell)))
            == True{} : Bool} =
    WC.or_r(Nat.is_lt(U32.to_nat(cell), U32.to_nat(src)),
      Nat.is_le(Nat.add(U32.to_nat(src), j), U32.to_nat(cell)), hles2)
  +hpset : {WC.pe(EV.EV.vset(WC.cpyv(t, s, src, dst, j), cell, v), s, src, dst, j)
            == WC.pe(WC.cpyv(t, s, src, dst, j), s, src, dst, j) : Bool} =
    WC.pe_set(d, c, g, WC.cpyv(t, s, src, dst, j), s, src, dst, j, cell, v, hdj,
      hlt, hfit, htot30, hdst30, hsrc30, pd, ps, hzcell, houtd,
      houts)
  +hpk : {WC.pe(EV.EV.vset(WC.cpyv(t, s, src, dst, j), cell, v), s, src, dst, j)
          == True{} : Bool} =
    Equal.trans(Bool,
      WC.pe(EV.EV.vset(WC.cpyv(t, s, src, dst, j), cell, v), s, src, dst, j),
      WC.pe(WC.cpyv(t, s, src, dst, j), s, src, dst, j), True{}, hpset, ih)
  +hvv : {EV.EV.vget(EV.EV.vset(WC.cpyv(t, s, src, dst, j), cell, v), cell)
          == v : U32} =
    EV.EV.vget_vset_same(d, WC.cpyv(t, s, src, dst, j), cell, v, hdj)
  +hc : {U32.is_eq(
           EV.EV.vget(EV.EV.vset(WC.cpyv(t, s, src, dst, j), cell, v), cell),
           EV.EV.vget(s, scell)) == True{} : Bool} =
    Equal.trans(Bool,
      U32.is_eq(EV.EV.vget(EV.EV.vset(WC.cpyv(t, s, src, dst, j), cell, v), cell),
        EV.EV.vget(s, scell)),
      U32.is_eq(v, EV.EV.vget(s, scell)), True{},
      Equal.cong(U32, Bool, z => U32.is_eq(z, EV.EV.vget(s, scell)),
        EV.EV.vget(EV.EV.vset(WC.cpyv(t, s, src, dst, j), cell, v), cell), v,
        hvv),
      Arr.Arr.u32_is_eq_refl(EV.EV.vget(s, scell)))
  Logic.Proof.and_intro(
    WC.pe(EV.EV.vset(WC.cpyv(t, s, src, dst, j), cell, v), s, src, dst, j),
    U32.is_eq(EV.EV.vget(EV.EV.vset(WC.cpyv(t, s, src, dst, j), cell, v), cell),
      EV.EV.vget(s, scell)), hpk, hc)

# The copy prefix of the tower holds the source cells.
def WC.cpyv_pe(+d: Nat, +c: U32, +g: U32, +t: EV.EV.Tr, +s: EV.EV.Tr,
    +src: U32, +dst: U32, +k: Nat,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(dst, 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(dst)) == True{} : Bool},
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(dst), k), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), k), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +ps: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), k), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), k), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>) ->
  {WC.pe(WC.cpyv(t, s, src, dst, k), s, src, dst, k) == True{} : Bool}:
  match k:
    case 0n:
      Arr.DPair{a0, b0} = pd
      Arr.DPair{c0, d0} = ps
      {==}
    case 1n++j:
      +hjk : {Nat.is_lt(j, 1n+j) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_self(j)
      WC.cpyv_pe_step(d, c, g, t, s, src, dst, j, hd, hlt, hfit, htot30,
        hdst30, hsrc30, hsd,
        WC.pref_j(d, c, g, dst, j, 1n+j, pd, hjk),
        WC.pref_j(d, c, g, src, j, 1n+j, ps, hjk),
        WC.dcell(d, c, g, dst, j, 1n+j, hlt, hfit, pd, hdst30, htot30, hjk),
        WC.cpyv_pe(d, c, g, t, s, src, dst, j, hd, hlt, hfit, htot30, hdst30,
          hsrc30, hsd,
          WC.pref_j(d, c, g, dst, j, 1n+j, pd, hjk),
          WC.pref_j(d, c, g, src, j, 1n+j, ps, hjk)))

# The cell of the copy prefix at `j`.
def WC.cpyv_true(+d: Nat, +c: U32, +g: U32, +t: EV.EV.Tr, +s: EV.EV.Tr,
    +src: U32, +dst: U32, +N: Nat, +j: Nat,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(dst, 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(dst)) == True{} : Bool},
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(dst), N), FT.FT.pow2(d))
                        == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), N), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +ps: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                        == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hj: {Nat.is_lt(j, N) == True{} : Bool}) ->
  {EV.EV.vget(WC.cpyv(t, s, src, dst, N), U32.add(dst, U32.from_nat(j)))
   == EV.EV.vget(s, U32.add(src, U32.from_nat(j))) : U32}:
  WC.pe_true(WC.cpyv(t, s, src, dst, N), s, src, dst, N, j,
    WC.cpyv_pe(d, c, g, t, s, src, dst, N, hd, hlt, hfit, htot30, hdst30,
      hsrc30, hsd, pd, ps), hj)

# ---------------------------------------------------------------------------
# The three cursor cells are distinct and below the arena
# ---------------------------------------------------------------------------
#
# The copy moves the cursor, the result and the wrap counter, so the frame
# proofs have to know that these are three different cells, that each is below
# `off_wit` (hence not in the arena) and hence inside the array whenever the
# whole layout is.

def WC.wc_ne_wr(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_eq(W.wcurcell(c, g), W.wrescell(c, g)) == False{} : Bool}:
  GL.GL.ne_idx(W.wcurcell(c, g), W.wrescell(c, g),
    WC.qgen_cell_lt(c, g, 614, 615, h, {==}, {==}, {==}))

def WC.wc_ne_ww(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_eq(W.wcurcell(c, g), W.wwrapcell(c, g)) == False{} : Bool}:
  GL.GL.ne_idx(W.wcurcell(c, g), W.wwrapcell(c, g),
    WC.qgen_cell_lt(c, g, 614, 747, h, {==}, {==}, {==}))

def WC.wr_ne_ww(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_eq(W.wrescell(c, g), W.wwrapcell(c, g)) == False{} : Bool}:
  GL.GL.ne_idx(W.wrescell(c, g), W.wwrapcell(c, g),
    WC.qgen_cell_lt(c, g, 615, 747, h, {==}, {==}, {==}))

# Each cursor cell is below the arena.
def WC.wc_lt_wit(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(W.wcurcell(c, g)), U32.to_nat(G.off_wit(c, g)))
   == True{} : Bool}:
  WC.qgen_cell_lt_wit(c, g, 614, h, {==})

def WC.wr_lt_wit(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(W.wrescell(c, g)), U32.to_nat(G.off_wit(c, g)))
   == True{} : Bool}:
  WC.qgen_cell_lt_wit(c, g, 615, h, {==})

def WC.ww_lt_wit(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(W.wwrapcell(c, g)), U32.to_nat(G.off_wit(c, g)))
   == True{} : Bool}:
  WC.qgen_cell_lt_wit(c, g, 747, h, {==})

# ---------------------------------------------------------------------------
# A write outside the copied range leaves the view alone
# ---------------------------------------------------------------------------
#
# `WC.cpyv` only writes the cells `dst + 0 .. dst + k - 1`, so a cell below
# `dst` or at or above `dst + k` keeps its value. This is the frame fact behind
# posts 1 and 2 of the copy specification.

# Projections of the `WC.dcell` tuple that take the tuple as a parameter, so
# the body can destructure it.
def WC.dcell_he(+d: Nat, +c: U32, +g: U32, +dst: U32, +j: Nat, +k: Nat,
    p: Arr.Arr.DPair<{Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool},
          Arr.Arr.DPair<{U32.is_lt(U32.from_nat(j), 1073741824) == True{}
                         : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(dst, U32.from_nat(j)))
                           == Nat.add(U32.to_nat(dst), j) : Nat},
              {Nat.is_lt(Nat.add(U32.to_nat(dst), j),
                         U32.to_nat(G.total_size(c, g))) == True{}
               : Bool}>>>) ->
  {U32.to_nat(U32.add(dst, U32.from_nat(j)))
   == Nat.add(U32.to_nat(dst), j) : Nat}:
  Arr.DPair{+a, +r} = p
  Arr.DPair{+b, +r2} = r
  Arr.DPair{+h, +t} = r2
  h

def WC.dcell_hT(+d: Nat, +c: U32, +g: U32, +dst: U32, +j: Nat, +k: Nat,
    p: Arr.Arr.DPair<{Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool},
          Arr.Arr.DPair<{U32.is_lt(U32.from_nat(j), 1073741824) == True{}
                         : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(dst, U32.from_nat(j)))
                           == Nat.add(U32.to_nat(dst), j) : Nat},
              {Nat.is_lt(Nat.add(U32.to_nat(dst), j),
                         U32.to_nat(G.total_size(c, g))) == True{}
               : Bool}>>>) ->
  {Nat.is_lt(Nat.add(U32.to_nat(dst), j),
             U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  Arr.DPair{+a, +r} = p
  Arr.DPair{+b, +r2} = r
  Arr.DPair{+h, +t} = r2
  t

def WC.cpyv_frame(+d: Nat, +c: U32, +g: U32, +t: EV.EV.Tr, +s: EV.EV.Tr,
    +src: U32, +dst: U32, +k: Nat, +x: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(dst, 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(dst), k), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), k), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +ps: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), k), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), k), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hout: {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
                    Nat.is_le(Nat.add(U32.to_nat(dst), k), U32.to_nat(x)))
            == True{} : Bool}) ->
  {EV.EV.vget(WC.cpyv(t, s, src, dst, k), x) == EV.EV.vget(t, x) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      +hjk : {Nat.is_lt(j, 1n+j) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_self(j)
      +dhe : {U32.to_nat(U32.add(dst, U32.from_nat(j)))
              == Nat.add(U32.to_nat(dst), j) : Nat} =
        WC.dcell_he(d, c, g, dst, j, 1n+j,
          WC.dcell(d, c, g, dst, j, 1n+j, hlt, hfit, pd, hdst30, htot30, hjk))
      +dhT : {Nat.is_lt(Nat.add(U32.to_nat(dst), j),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
        WC.dcell_hT(d, c, g, dst, j, 1n+j,
          WC.dcell(d, c, g, dst, j, 1n+j, hlt, hfit, pd, hdst30, htot30, hjk))
      +cell : U32 = U32.add(dst, U32.from_nat(j))
      +hzcell : {Arr.Arr.u32_zero_from(d, cell) == True{} : Bool} =
        WC.zf_of_total(d, c, g, cell, hfit,
          WC.lt_of_nat_eq(cell, Nat.add(U32.to_nat(dst), j),
            U32.to_nat(G.total_size(c, g)), dhe, dhT))
      +hneq : {U32.is_eq(cell, x) == False{} : Bool} =
        WC.or_elim({U32.is_eq(cell, x) == False{} : Bool},
          Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
          Nat.is_le(Nat.add(U32.to_nat(dst), 1n+j), U32.to_nat(x)), hout,
          ha => GL.GL.ne_idx_sym(cell, x,
            Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(cell)),
              Nat.is_lt(U32.to_nat(x), Nat.add(U32.to_nat(dst), j)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z),
                U32.to_nat(cell), Nat.add(U32.to_nat(dst), j), dhe),
              NatProof.Nat.is_lt_le_trans(U32.to_nat(x), U32.to_nat(dst),
                Nat.add(U32.to_nat(dst), j), ha,
                FT.FT.nat_le_add_l(U32.to_nat(dst), j)))),
          hb => GL.GL.ne_idx(cell, x,
            Equal.trans(Bool, Nat.is_lt(U32.to_nat(cell), U32.to_nat(x)),
              Nat.is_lt(Nat.add(U32.to_nat(dst), j), U32.to_nat(x)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(x)),
                U32.to_nat(cell), Nat.add(U32.to_nat(dst), j), dhe),
              NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dst), j),
                Nat.add(U32.to_nat(dst), 1n+j), U32.to_nat(x),
                FT.FT.nat_lt_add_l(j, 1n+j, U32.to_nat(dst), hjk), hb))))
      +ecell : {EV.EV.vget(
                  EV.EV.vset(WC.cpyv(t, s, src, dst, j), cell,
                    EV.EV.vget(s, U32.add(src, U32.from_nat(j)))), x)
                == EV.EV.vget(WC.cpyv(t, s, src, dst, j), x) : U32} =
        EV.EV.vget_vset_diff(d, WC.cpyv(t, s, src, dst, j), cell, x,
          EV.EV.vget(s, U32.add(src, U32.from_nat(j))),
          WC.cpyv_depth(d, t, s, src, dst, j, hd), hlt, hzcell, hzx, hneq)
      +houtj : {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
                        Nat.is_le(Nat.add(U32.to_nat(dst), j), U32.to_nat(x)))
                == True{} : Bool} =
        WC.out_weaken(dst, j, x, hout)
      +ih : {EV.EV.vget(WC.cpyv(t, s, src, dst, j), x)
             == EV.EV.vget(t, x) : U32} =
        WC.cpyv_frame(d, c, g, t, s, src, dst, j, x, hd, hlt, hfit, htot30,
          hdst30, hsrc30,
          WC.pref_j(d, c, g, dst, j, 1n+j, pd, hjk),
          WC.pref_j(d, c, g, src, j, 1n+j, ps, hjk), hzx, houtj)
      Equal.trans(U32, EV.EV.vget(WC.cpyv(t, s, src, dst, 1n+j), x),
        EV.EV.vget(WC.cpyv(t, s, src, dst, j), x), EV.EV.vget(t, x), ecell, ih)

# ---------------------------------------------------------------------------
# The copy destination and the finished view
# ---------------------------------------------------------------------------
#
# In the no-wrap run the destination is `off_wit + cur` and the three phase-3
# writes take the copy `cpyv` to the final view `nwv`.

def WC.dst(+c: U32, +g: U32, +cur: U32) -> U32:
  U32.add(G.off_wit(c, g), cur)

def WC.nwv(+m: EV.EV.Tr, +src: U32, +c: U32, +g: U32, +n: U32, +hint: U32,
    +cur: U32) -> EV.EV.Tr:
  WC.final(WC.cpyv(m, m, src, WC.dst(c, g, cur), U32.to_nat(n)),
    W.wcurcell(c, g), U32.add(U32.add(cur, n), 1),
    U32.add(WC.dst(c, g, cur), n), hint, W.wrescell(c, g), U32.inc(cur))

# `to_nat` of the destination is the Nat sum, when both parts are below 2^30.
def WC.dst_nat(+c: U32, +g: U32, +cur: U32,
    +ho: {U32.is_lt(G.off_wit(c, g), 1073741824) == True{} : Bool},
    +hc: {U32.is_lt(cur, 1073741824) == True{} : Bool}) ->
  {U32.to_nat(WC.dst(c, g, cur))
   == Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(cur)) : Nat}:
  GL.GL.add_nat(G.off_wit(c, g), cur, ho, hc)

# A cell below `off_wit` has zero high bits, because the arena starts below the
# cell count of the view.
def WC.zf_wit(+d: Nat, +c: U32, +g: U32, +x: U32,
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                    U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hx: {Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_wit(c, g)))
          == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, x) == True{} : Bool}:
  WC.zf_of_total(d, c, g, x, hfit,
    NatProof.Nat.is_lt_le_trans(U32.to_nat(x), U32.to_nat(G.off_wit(c, g)),
      U32.to_nat(G.total_size(c, g)), hx,
      NatProof.Nat.is_le_of_lt(U32.to_nat(G.off_wit(c, g)),
        U32.to_nat(G.total_size(c, g)), hwt)))

# `inc u` is never zero when `u` is below 2^30.
def WC.inc_ne_zero(+u: U32,
    +hu: {U32.is_lt(u, 1073741824) == True{} : Bool}) ->
  {U32.is_eq(U32.inc(u), 0) == False{} : Bool}:
  +hu31 : {U32.is_lt(u, 2147483648) == True{} : Bool} =
    GL.GL.lt31_of_lt30(u, hu)
  +hzi : {Arr.Arr.u32_zero_from(31n, u) == True{} : Bool} =
    WTT.TW.zf_of_lt(u, hu31)
  +hinc : {U32.to_nat(U32.inc(u)) == Nat.add(1n, U32.to_nat(u)) : Nat} =
    FT.FT.u32_inc_to_nat(31n, u, {==}, hzi)
  +hpos : {Nat.is_lt(0n, U32.to_nat(U32.inc(u))) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(U32.inc(u))),
      Nat.is_lt(0n, Nat.add(1n, U32.to_nat(u))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z),
        U32.to_nat(U32.inc(u)), Nat.add(1n, U32.to_nat(u)), hinc),
      NatProof.Nat.is_lt_succ_of_le(0n, U32.to_nat(u),
        NatProof.Nat.is_le_zero_l(U32.to_nat(u))))
  GL.GL.ne_idx_sym(U32.inc(u), 0,
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(0), U32.to_nat(U32.inc(u))),
      Nat.is_lt(0n, U32.to_nat(U32.inc(u))), True{}, {==}, hpos))


# ---------------------------------------------------------------------------
# Copy bounds at any prefix length
# ---------------------------------------------------------------------------
#
# The loop reaches every prefix length `K <= N`, so the destination and source
# bounds of the finished copy restrict to those of the prefix.

def WC.pd_le(+d: Nat, +c: U32, +g: U32, +dst: U32, +K: Nat, +N: Nat,
    +hK: {Nat.is_le(K, N) == True{} : Bool},
    pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(dst), N), FT.FT.pow2(d))
                        == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), N), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>) ->
  Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(dst), K), FT.FT.pow2(d))
                 == True{} : Bool},
    {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), K), 1n),
               U32.to_nat(G.total_size(c, g))) == True{} : Bool}>:
  Arr.DPair{+a, +b} = pdN
  +le1 : {Nat.is_le(Nat.add(U32.to_nat(dst), K),
                    Nat.add(U32.to_nat(dst), N)) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(K, N, U32.to_nat(dst), hK)
  +le2 : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), K), 1n),
                    Nat.add(Nat.add(U32.to_nat(dst), N), 1n)) == True{} : Bool} =
    NatProof.Nat.is_le_add_r(Nat.add(U32.to_nat(dst), K),
      Nat.add(U32.to_nat(dst), N), 1n, le1)
  Arr.DPair{
    NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(dst), K),
      Nat.add(U32.to_nat(dst), N), FT.FT.pow2(d), le1, a),
    NatProof.Nat.is_le_trans(Nat.add(Nat.add(U32.to_nat(dst), K), 1n),
      Nat.add(Nat.add(U32.to_nat(dst), N), 1n), U32.to_nat(G.total_size(c, g)),
      le2, b)}

def WC.ps_le(+d: Nat, +c: U32, +g: U32, +src: U32, +K: Nat, +N: Nat,
    +hK: {Nat.is_le(K, N) == True{} : Bool},
    psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                        == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>) ->
  Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), K), FT.FT.pow2(d))
                 == True{} : Bool},
    {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), K), 1n),
               U32.to_nat(G.total_size(c, g))) == True{} : Bool}>:
  Arr.DPair{+a, +b} = psN
  +le1 : {Nat.is_le(Nat.add(U32.to_nat(src), K),
                    Nat.add(U32.to_nat(src), N)) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(K, N, U32.to_nat(src), hK)
  +le2 : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), K), 1n),
                    Nat.add(Nat.add(U32.to_nat(src), N), 1n)) == True{} : Bool} =
    NatProof.Nat.is_le_add_r(Nat.add(U32.to_nat(src), K),
      Nat.add(U32.to_nat(src), N), 1n, le1)
  Arr.DPair{
    NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(src), K),
      Nat.add(U32.to_nat(src), N), FT.FT.pow2(d), le1, a),
    NatProof.Nat.is_le_trans(Nat.add(Nat.add(U32.to_nat(src), K), 1n),
      Nat.add(Nat.add(U32.to_nat(src), N), 1n), U32.to_nat(G.total_size(c, g)),
      le2, b)}

# A cell below the arena is outside the copy range, so the copy leaves it.
def WC.cpyv_wit(+d: Nat, +c: U32, +g: U32, +t: EV.EV.Tr, +s: EV.EV.Tr,
    +src: U32, +dst: U32, +k: Nat, +x: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(dst, 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(dst), k), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), k), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +ps: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), k), FT.FT.pow2(d))
                       == True{} : Bool},
          {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), k), 1n),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hxwit: {Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_wit(c, g)))
             == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwd: {Nat.is_le(U32.to_nat(G.off_wit(c, g)), U32.to_nat(dst))
           == True{} : Bool}) ->
  {EV.EV.vget(WC.cpyv(t, s, src, dst, k), x) == EV.EV.vget(t, x) : U32}:
  +hzx : {Arr.Arr.u32_zero_from(d, x) == True{} : Bool} =
    WC.zf_wit(d, c, g, x, hfit, hwt, hxwit)
  +hlt_dst : {Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(x), U32.to_nat(G.off_wit(c, g)),
      U32.to_nat(dst), hxwit, hwd)
  +hout : {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
                   Nat.is_le(Nat.add(U32.to_nat(dst), k), U32.to_nat(x)))
           == True{} : Bool} =
    WC.or_l(Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
      Nat.is_le(Nat.add(U32.to_nat(dst), k), U32.to_nat(x)), hlt_dst)
  WC.cpyv_frame(d, c, g, t, s, src, dst, k, x, hd, hlt, hfit, htot30, hdst30,
    hsrc30, pd, ps, hzx, hout)

# `src + K` is below the arena when the whole source run is below the qgen
# block and `K <= N`.
def WC.src_lt_wit(+d: Nat, +c: U32, +g: U32, +src: U32, +K: Nat, +N: Nat,
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                   U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hKd: {Nat.is_lt(K, FT.FT.pow2(d)) == True{} : Bool},
    +hK: {Nat.is_le(K, N) == True{} : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N),
                     U32.to_nat(G.off_qgen(c, g))) == True{} : Bool},
    +hqw: {Nat.is_le(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
                      U32.to_nat(G.off_wit(c, g))) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(U32.add(src, U32.from_nat(K))),
             U32.to_nat(G.off_wit(c, g))) == True{} : Bool}:
  +hn : {U32.to_nat(U32.from_nat(K)) == K : Nat} =
    FT.FT.u32_to_nat_from_nat(d, K, hlt, hKd)
  +leSK : {Nat.is_le(Nat.add(U32.to_nat(src), K),
                     Nat.add(U32.to_nat(src), N)) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(K, N, U32.to_nat(src), hK)
  +leSKQ : {Nat.is_le(Nat.add(U32.to_nat(src), K),
                      Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)))
            == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(src), K),
      U32.to_nat(G.off_qgen(c, g)),
      Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
      NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(src), K),
        Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)), leSK, hsq),
      FT.FT.nat_le_add_l(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)))
  +leSKW : {Nat.is_le(Nat.add(U32.to_nat(src), K),
                      U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(src), K),
      Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
      U32.to_nat(G.off_wit(c, g)), leSKQ, hqw)
  +leKW : {Nat.is_le(K, U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(K, Nat.add(U32.to_nat(src), K),
      U32.to_nat(G.off_wit(c, g)),
      NatProof.Nat.is_le_add_self_l(U32.to_nat(src), K), leSKW)
  +ltKT : {Nat.is_lt(K, U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(K, U32.to_nat(G.off_wit(c, g)),
      U32.to_nat(G.total_size(c, g)), leKW, hwt)
  +haf0 : {U32.is_lt(U32.from_nat(K), G.total_size(c, g)) == True{} : Bool} =
    WC.u32_lt_of_nat(U32.from_nat(K), G.total_size(c, g),
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.from_nat(K)),
          U32.to_nat(G.total_size(c, g))),
        Nat.is_lt(K, U32.to_nat(G.total_size(c, g))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(G.total_size(c, g))),
          U32.to_nat(U32.from_nat(K)), K, hn), ltKT))
  +haf : {U32.is_lt(U32.from_nat(K), 1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(U32.from_nat(K), G.total_size(c, g), 1073741824, haf0,
      htot30)
  +heq : {U32.to_nat(U32.add(src, U32.from_nat(K)))
          == Nat.add(U32.to_nat(src), K) : Nat} =
    WC.add_from_nat(d, src, K, hlt, hsrc30, haf, hKd)
  +ltQQ0 : {Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, g)), 0n),
                      Nat.add(U32.to_nat(G.off_qgen(c, g)), 768n))
            == True{} : Bool} =
    FT.FT.nat_lt_add_l(0n, 768n, U32.to_nat(G.off_qgen(c, g)), {==})
  +ltQQ : {Nat.is_lt(U32.to_nat(G.off_qgen(c, g)),
                     Nat.add(U32.to_nat(G.off_qgen(c, g)), 768n))
           == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(G.off_qgen(c, g)),
        Nat.add(U32.to_nat(G.off_qgen(c, g)), 768n)),
      Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, g)), 0n),
        Nat.add(U32.to_nat(G.off_qgen(c, g)), 768n)), True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z, Nat.add(U32.to_nat(G.off_qgen(c, g)), 768n)),
        U32.to_nat(G.off_qgen(c, g)),
        Nat.add(U32.to_nat(G.off_qgen(c, g)), 0n),
        Equal.sym(Nat, Nat.add(U32.to_nat(G.off_qgen(c, g)), 0n),
          U32.to_nat(G.off_qgen(c, g)),
          NatProof.NatPrf.add_zero(U32.to_nat(G.off_qgen(c, g))))),
      ltQQ0)
  +leSKQ : {Nat.is_le(Nat.add(U32.to_nat(src), K),
                      U32.to_nat(G.off_qgen(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(src), K),
      Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)), leSK, hsq)
  +ltSKQ : {Nat.is_lt(Nat.add(U32.to_nat(src), K),
                      Nat.add(U32.to_nat(G.off_qgen(c, g)), 768n))
            == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(src), K),
      U32.to_nat(G.off_qgen(c, g)),
      Nat.add(U32.to_nat(G.off_qgen(c, g)), 768n), leSKQ, ltQQ)
  +hltw : {Nat.is_lt(Nat.add(U32.to_nat(src), K),
                     U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(src), K),
      Nat.add(U32.to_nat(G.off_qgen(c, g)), 768n),
      U32.to_nat(G.off_wit(c, g)), ltSKQ, hqw)
  WC.lt_of_nat_eq(U32.add(src, U32.from_nat(K)), Nat.add(U32.to_nat(src), K),
    U32.to_nat(G.off_wit(c, g)), heq, hltw)

# The result cell of the finished view holds `inc cur`.
def WC.nwv_wr(+d: Nat, +m: EV.EV.Tr, +src: U32, +c: U32, +g: U32, +n: U32,
    +hint: U32, +cur: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}) ->
  {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), W.wrescell(c, g))
   == U32.inc(cur) : U32}:
  +hd1 : EV.EV.TDepth(d, WC.cpyv(m, m, src, WC.dst(c, g, cur),
      U32.to_nat(n))) =
    WC.cpyv_depth(d, m, m, src, WC.dst(c, g, cur), U32.to_nat(n), hdm)
  +hd2 : EV.EV.TDepth(d, EV.EV.vset(WC.cpyv(m, m, src, WC.dst(c, g, cur),
      U32.to_nat(n)), W.wcurcell(c, g), U32.add(U32.add(cur, n), 1))) =
    EV.EV.tdepth_vset(d, WC.cpyv(m, m, src, WC.dst(c, g, cur),
      U32.to_nat(n)), W.wcurcell(c, g), U32.add(U32.add(cur, n), 1), hd1)
  +hd3 : EV.EV.TDepth(d, EV.EV.vset(EV.EV.vset(WC.cpyv(m, m, src,
      WC.dst(c, g, cur), U32.to_nat(n)), W.wcurcell(c, g),
      U32.add(U32.add(cur, n), 1)), U32.add(WC.dst(c, g, cur), n), hint)) =
    EV.EV.tdepth_vset(d, EV.EV.vset(WC.cpyv(m, m, src, WC.dst(c, g, cur),
      U32.to_nat(n)), W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)),
      U32.add(WC.dst(c, g, cur), n), hint, hd2)
  EV.EV.vget_vset_same(d, EV.EV.vset(EV.EV.vset(WC.cpyv(m, m, src,
    WC.dst(c, g, cur), U32.to_nat(n)), W.wcurcell(c, g),
    U32.add(U32.add(cur, n), 1)), U32.add(WC.dst(c, g, cur), n), hint),
    W.wrescell(c, g), U32.inc(cur), hd3)

# ---------------------------------------------------------------------------
# The no-wrap run
# ---------------------------------------------------------------------------
#
# The run from phase 1 either finishes the copy and the three phase-3 writes,
# or the fuel runs out. The result cell is still 0 until the last write, so a
# run that stops early makes no claim: the loop carries `WC.Sound` instead of a
# fuel bound, exactly as the comparison loop does.

type WC.Ph is Data:
  P1{}
  P3{}
  P4{}
  P5{}

def WC.ph(p: WC.Ph) -> U32:
  match p:
    case P1{}:
      1
    case P3{}:
      3
    case P4{}:
      4
    case P5{}:
      5

def WC.NG(+fuel: Nat, +ph: U32, +i: U32, +src: U32, +dst: U32, +n: U32,
    +cur: U32, +hint: U32, +c: U32, +g: U32, -rp: Array<U32> & U32,
    r: Array<U32>, +m: EV.EV.Tr) -> Type:
  {r == W.wcp_go(fuel, ph, i, src, dst, n, cur, hint, c, g, rp) : Array<U32>}
  & WC.Sound<EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
      {EV.EV.view(r) == WC.nwv(m, src, c, g, n, hint, cur) : EV.EV.Tr}>

# The same statement at a known phase: the code selects its next phase
# arithmetically, so `WC.NG` keeps the phase a `U32` and this alias reduces it
# to `WC.ph`. The step lemmas then rewrite the `U32` with the `{==}` lemmas.
def WC.NRes(+fuel: Nat, +p: WC.Ph, +i: U32, +src: U32, +n: U32, +cur: U32,
    +hint: U32, +c: U32, +g: U32, -a2: Array<U32>, +v: U32, r: Array<U32>,
    +m: EV.EV.Tr) -> Type:
  WC.NG(fuel, WC.ph(p), i, src, WC.dst(c, g, cur), n, cur, hint, c, g, (a2, v),
    r, m)

def WC.NInv(p: WC.Ph, +i: U32, +src: U32, +n: U32, +cur: U32, +hint: U32,
    +c: U32, +g: U32, +k: Nat, +N: Nat, +m: EV.EV.Tr, -a2: Array<U32>,
    +v: U32) -> Data:
  match p:
    case P1{}:
      Arr.Arr.DPair<{EV.EV.view(a2) == WC.cpyv(m, m, src, WC.dst(c, g, cur), k)
                     : EV.EV.Tr},
        Arr.Arr.DPair<{v == EV.EV.vget(m, U32.add(src, U32.from_nat(k))) : U32},
          Arr.Arr.DPair<{i == U32.from_nat(k) : U32},
            Arr.Arr.DPair<{Nat.is_lt(k, N) == True{} : Bool},
              Arr.Arr.DPair<{Arr.Arr.u32_zero_from(31n, i) == True{} : Bool},
                {U32.is_lt(U32.inc(i), 2147483648) == True{} : Bool}>>>>>
    case P3{}:
      Arr.Arr.DPair<{EV.EV.view(a2) == WC.cpyv(m, m, src, WC.dst(c, g, cur), N)
                     : EV.EV.Tr},
        {v == cur : U32}>
    case P4{}:
      {EV.EV.view(a2) == WC.nwv(m, src, c, g, n, hint, cur) : EV.EV.Tr}
    case P5{}:
      {EV.EV.view(a2) == WC.nwv(m, src, c, g, n, hint, cur) : EV.EV.Tr}

# ---------------------------------------------------------------------------
# The table clear, as a view
# ---------------------------------------------------------------------------
#
# `W.tclear` zeroes the whole table. `WC.tclrv` is the same walk on the view and
# `WC.tclr_view` says the code's view is that walk.

def WC.tclrv(k: Nat, +t: EV.EV.Tr, +i: U32) -> EV.EV.Tr:
  match k:
    case 0n:
      t
    case 1n+j:
      WC.tclrv(j, EV.EV.vset(t, i, 0), U32.inc(i))

def WC.tclr_view(+fuel: Nat, a: Array<U32>, +i: U32, +m: EV.EV.Tr,
    +evm: {EV.EV.view(a) == m : EV.EV.Tr}) ->
  {EV.EV.view(W.tclr_go(fuel, i, a)) == WC.tclrv(fuel, m, i) : EV.EV.Tr}:
  match fuel:
    case 0n:
      evm
    case 1n+f:
      WTT.TW.set_use(
        b => {EV.EV.view(W.tclr_go(f, U32.inc(i), b))
              == WC.tclrv(1n+f, m, i) : EV.EV.Tr},
        a, i, 0, m, evm,
        b => eset => eview =>
          WC.tclr_view(f, b, U32.inc(i), EV.EV.vset(m, i, 0), eview))

def WC.tclrv_depth(+d: Nat, +k: Nat, +t: EV.EV.Tr, +i: U32,
    +hd: EV.EV.TDepth(d, t)) -> EV.EV.TDepth(d, WC.tclrv(k, t, i)):
  match k:
    case 0n:
      hd
    case 1n+j:
      WC.tclrv_depth(d, j, EV.EV.vset(t, i, 0), U32.inc(i),
        EV.EV.tdepth_vset(d, t, i, 0, hd))

# ---------------------------------------------------------------------------
# The clear leaves cells outside its run alone and zeroes the cells inside it
# ---------------------------------------------------------------------------
#
# `WC.tclrv(k, t, i)` writes the cells `i, inc i, ... , i + k - 1`. Both facts
# below are inductions on `k` with the run measured in Nats: `i + k` stays below
# `2^d`, so every written index has zero high bits and the view laws apply. The
# successor of the index is the Nat successor because `i` itself is below `2^d`.

# `a <= b` decides between equality and strict order.
type WC.Cmp<+a: Nat, +b: Nat> is Data:
  CmpEq{e: {a == b : Nat}}
  CmpLt{e: {Nat.is_lt(a, b) == True{} : Bool}}

def WC.cmp_succ(+a: Nat, +b: Nat, c: WC.Cmp<a, b>) -> WC.Cmp<1n+a, 1n+b>:
  match c:
    case CmpEq{e}:
      CmpEq{Equal.cong(Nat, Nat, x => 1n+x, a, b, e)}
    case CmpLt{e}:
      CmpLt{e}

def WC.cmp_le(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  WC.Cmp<a, b>:
  match a b:
    case 0n 0n:
      CmpEq{{==}}
    case 0n 1n++bp:
      CmpLt{{==}}
    case 1n++ap 0n:
      Empty.absurd(WC.Cmp<1n+ap, 0n>, Logic.Proof.false_ne_true(h))
    case 1n++ap 1n++bp:
      WC.cmp_succ(ap, bp, WC.cmp_le(ap, bp, h))

# Eliminate a decision into two branches.
def WC.cmp_elim(-T: Type, +a: Nat, +b: Nat, c: WC.Cmp<a, b>,
    ke: {a == b : Nat} -> T,
    kl: {Nat.is_lt(a, b) == True{} : Bool} -> T) -> T:
  match c:
    case CmpEq{e}:
      ke(e)
    case CmpLt{e}:
      kl(e)

# `a < a + k` for a positive run length `k`.
def WC.lt_self_add(+a: Nat, +k: Nat,
    +hk: {Nat.is_lt(0n, k) == True{} : Bool}) ->
  {Nat.is_lt(a, Nat.add(a, k)) == True{} : Bool}:
  +h0 : {Nat.is_lt(Nat.add(a, 0n), Nat.add(a, k)) == True{} : Bool} =
    FT.FT.nat_lt_add_l(0n, k, a, hk)
  %NatProof.NatPrf.add_zero(a) : {Nat.is_lt(_, Nat.add(a, k)) == True{} : Bool}
  h0

# `1 + k` is positive.
def WC.zero_lt_succ(+k: Nat) -> {Nat.is_lt(0n, 1n+k) == True{} : Bool}:
  NatProof.Nat.is_lt_succ_of_le(0n, k, NatProof.Nat.is_le_zero_l(k))

# The step of the run, regrouped: `(1 + a) + j == a + (1 + j)`.
def WC.add_succ_assoc(+a: Nat, +j: Nat) ->
  {Nat.add(Nat.add(1n, a), j) == Nat.add(a, Nat.add(1n, j)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(1n, a), j), Nat.add(1n, Nat.add(a, j)),
    Nat.add(a, Nat.add(1n, j)),
    NatProof.NatPrf.add_assoc(1n, a, j),
    Equal.sym(Nat, Nat.add(a, Nat.add(1n, j)), Nat.add(1n, Nat.add(a, j)),
      NatProof.NatPrf.add_succ(a, j)))

# A cell outside the run is a different cell.
def WC.ne_of_out(+i: U32, +x: U32, +k: Nat,
    +hout: {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(i)),
                    Nat.is_le(Nat.add(U32.to_nat(i), k), U32.to_nat(x)))
            == True{} : Bool},
    +hpos: {Nat.is_lt(0n, k) == True{} : Bool}) ->
  {U32.is_eq(i, x) == False{} : Bool}:
  WC.or_elim({U32.is_eq(i, x) == False{} : Bool},
    Nat.is_lt(U32.to_nat(x), U32.to_nat(i)),
    Nat.is_le(Nat.add(U32.to_nat(i), k), U32.to_nat(x)), hout,
    ha => GL.GL.ne_idx_sym(i, x, ha),
    hb => GL.GL.ne_idx(i, x,
      NatProof.Nat.is_lt_le_trans(U32.to_nat(i), Nat.add(U32.to_nat(i), k),
        U32.to_nat(x), WC.lt_self_add(U32.to_nat(i), k, hpos), hb)))

# The `to_nat` of the run start is below `2^d` and its successor is the Nat
# successor.
def WC.run_inc(+d: Nat, +i: U32,
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hzrun: {Nat.is_lt(U32.to_nat(i), FT.FT.pow2(d)) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(i)) == Nat.add(1n, U32.to_nat(i)) : Nat}:
  +hzi : {Arr.Arr.u32_zero_from(d, i) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d, i, hzrun)
  FT.FT.u32_inc_to_nat(d, i, hlt, hzi)

# A run that ends below the array starts below it too.
def WC.run_start_lt(+d: Nat, +i: U32, +k: Nat,
    +hrun: {Nat.is_lt(Nat.add(U32.to_nat(i), k), FT.FT.pow2(d)) == True{}
            : Bool}) ->
  {Nat.is_lt(U32.to_nat(i), FT.FT.pow2(d)) == True{} : Bool}:
  NatProof.Nat.is_le_lt_trans(U32.to_nat(i), Nat.add(U32.to_nat(i), k),
    FT.FT.pow2(d), FT.FT.nat_le_add_l(U32.to_nat(i), k), hrun)

# The same bound one step later.
def WC.run_next(+d: Nat, +i: U32, +j: Nat,
    +hinc: {U32.to_nat(U32.inc(i)) == Nat.add(1n, U32.to_nat(i)) : Nat},
    +hassoc: {Nat.add(Nat.add(1n, U32.to_nat(i)), j)
              == Nat.add(U32.to_nat(i), Nat.add(1n, j)) : Nat},
    +hrun: {Nat.is_lt(Nat.add(U32.to_nat(i), Nat.add(1n, j)), FT.FT.pow2(d))
            == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(U32.to_nat(U32.inc(i)), j), FT.FT.pow2(d)) == True{} : Bool}:
  Equal.trans(Bool,
    Nat.is_lt(Nat.add(U32.to_nat(U32.inc(i)), j), FT.FT.pow2(d)),
    Nat.is_lt(Nat.add(U32.to_nat(i), Nat.add(1n, j)), FT.FT.pow2(d)), True{},
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(U32.to_nat(U32.inc(i)), j), FT.FT.pow2(d)),
      Nat.is_lt(Nat.add(Nat.add(1n, U32.to_nat(i)), j), FT.FT.pow2(d)),
      Nat.is_lt(Nat.add(U32.to_nat(i), Nat.add(1n, j)), FT.FT.pow2(d)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
        Nat.add(U32.to_nat(U32.inc(i)), j), Nat.add(Nat.add(1n, U32.to_nat(i)), j),
        Equal.cong(Nat, Nat, z => Nat.add(z, j), U32.to_nat(U32.inc(i)),
          Nat.add(1n, U32.to_nat(i)), hinc)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
        Nat.add(Nat.add(1n, U32.to_nat(i)), j),
        Nat.add(U32.to_nat(i), Nat.add(1n, j)), hassoc)),
    hrun)

# The frame of the clear: a cell at or after the run, or below its start, keeps
# its value.
def WC.tclrv_frame(+d: Nat, +k: Nat, +t: EV.EV.Tr, +i: U32, +x: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hrun: {Nat.is_lt(Nat.add(U32.to_nat(i), k), FT.FT.pow2(d)) == True{} : Bool},
    +hout: {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(i)),
                    Nat.is_le(Nat.add(U32.to_nat(i), k), U32.to_nat(x)))
            == True{} : Bool},
    +hxpow: {Nat.is_lt(U32.to_nat(x), FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(WC.tclrv(k, t, i), x) == EV.EV.vget(t, x) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      +a : Nat = U32.to_nat(i)
      +hzrun : {Nat.is_lt(a, FT.FT.pow2(d)) == True{} : Bool} =
        WC.run_start_lt(d, i, 1n+j, hrun)
      +hzi : {Arr.Arr.u32_zero_from(d, i) == True{} : Bool} =
        FT.FT.u32_zero_from_of_to_nat_lt(d, i, hzrun)
      +hzx : {Arr.Arr.u32_zero_from(d, x) == True{} : Bool} =
        FT.FT.u32_zero_from_of_to_nat_lt(d, x, hxpow)
      +hpos : {Nat.is_lt(0n, 1n+j) == True{} : Bool} = WC.zero_lt_succ(j)
      +hne : {U32.is_eq(i, x) == False{} : Bool} =
        WC.ne_of_out(i, x, 1n+j, hout, hpos)
      +ecell : {EV.EV.vget(EV.EV.vset(t, i, 0), x) == EV.EV.vget(t, x) : U32} =
        EV.EV.vget_vset_diff(d, t, i, x, 0, hd, hlt, hzi, hzx, hne)
      +hinc : {U32.to_nat(U32.inc(i)) == Nat.add(1n, a) : Nat} =
        WC.run_inc(d, i, hlt, hzrun)
      +hassoc : {Nat.add(Nat.add(1n, a), j) == Nat.add(a, Nat.add(1n, j)) : Nat} =
        WC.add_succ_assoc(a, j)
      +hrun2 : {Nat.is_lt(Nat.add(U32.to_nat(U32.inc(i)), j), FT.FT.pow2(d))
                == True{} : Bool} =
        WC.run_next(d, i, j, hinc, hassoc, hrun)
      +hout2 : {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.inc(i))),
                        Nat.is_le(Nat.add(U32.to_nat(U32.inc(i)), j), U32.to_nat(x)))
                == True{} : Bool} =
        WC.or_elim(
          {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.inc(i))),
                   Nat.is_le(Nat.add(U32.to_nat(U32.inc(i)), j), U32.to_nat(x)))
           == True{} : Bool},
          Nat.is_lt(U32.to_nat(x), U32.to_nat(i)),
          Nat.is_le(Nat.add(U32.to_nat(i), 1n+j), U32.to_nat(x)), hout,
          ha => WC.or_l(Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.inc(i))),
            Nat.is_le(Nat.add(U32.to_nat(U32.inc(i)), j), U32.to_nat(x)),
            Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.inc(i))),
              Nat.is_lt(U32.to_nat(x), Nat.add(1n, a)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z),
                U32.to_nat(U32.inc(i)), Nat.add(1n, a), hinc),
              NatProof.Nat.is_lt_le_trans(U32.to_nat(x), a, Nat.add(1n, a), ha,
                NatProof.Nat.is_le_of_lt(a, Nat.add(1n, a),
                  NatProof.Nat.lt_succ(a))))),
          hb => WC.or_r(Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.inc(i))),
            Nat.is_le(Nat.add(U32.to_nat(U32.inc(i)), j), U32.to_nat(x)),
            Equal.trans(Bool,
              Nat.is_le(Nat.add(U32.to_nat(U32.inc(i)), j), U32.to_nat(x)),
              Nat.is_le(Nat.add(Nat.add(1n, a), j), U32.to_nat(x)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_le(z, U32.to_nat(x)),
                Nat.add(U32.to_nat(U32.inc(i)), j), Nat.add(Nat.add(1n, a), j),
                Equal.cong(Nat, Nat, z => Nat.add(z, j),
                  U32.to_nat(U32.inc(i)), Nat.add(1n, a), hinc)),
              Equal.trans(Bool,
                Nat.is_le(Nat.add(Nat.add(1n, a), j), U32.to_nat(x)),
                Nat.is_le(Nat.add(a, Nat.add(1n, j)), U32.to_nat(x)), True{},
                Equal.cong(Nat, Bool, z => Nat.is_le(z, U32.to_nat(x)),
                  Nat.add(Nat.add(1n, a), j), Nat.add(a, Nat.add(1n, j)), hassoc),
                hb))))
      Equal.trans(U32, EV.EV.vget(WC.tclrv(1n+j, t, i), x),
        EV.EV.vget(EV.EV.vset(t, i, 0), x), EV.EV.vget(t, x),
        WC.tclrv_frame(d, j, EV.EV.vset(t, i, 0), U32.inc(i), x,
          EV.EV.tdepth_vset(d, t, i, 0, hd), hlt, hrun2, hout2, hxpow),
        ecell)

# A cell inside the run is zero after the clear.
def WC.tclrv_zero(+d: Nat, +k: Nat, +t: EV.EV.Tr, +i: U32, +y: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hrun: {Nat.is_lt(Nat.add(U32.to_nat(i), k), FT.FT.pow2(d)) == True{} : Bool},
    +hlo: {Nat.is_le(U32.to_nat(i), U32.to_nat(y)) == True{} : Bool},
    +hhi: {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(i), k)) == True{} : Bool},
    +hypow: {Nat.is_lt(U32.to_nat(y), FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(WC.tclrv(k, t, i), y) == 0 : U32}:
  match k:
    case 0n:
      +hhi0 : {Nat.is_lt(U32.to_nat(y), U32.to_nat(i)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(y), U32.to_nat(i)),
          Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(i), 0n)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(y), z),
            U32.to_nat(i), Nat.add(U32.to_nat(i), 0n),
            Equal.sym(Nat, Nat.add(U32.to_nat(i), 0n), U32.to_nat(i),
              NatProof.NatPrf.add_zero(U32.to_nat(i)))),
          hhi)
      Empty.absurd({EV.EV.vget(WC.tclrv(0n, t, i), y) == 0 : U32},
        NatProof.Nat.not_lt_self(U32.to_nat(i),
          NatProof.Nat.is_le_lt_trans(U32.to_nat(i), U32.to_nat(y),
            U32.to_nat(i), hlo, hhi0)))
    case 1n+j:
      +hzrun : {Nat.is_lt(U32.to_nat(i), FT.FT.pow2(d)) == True{} : Bool} =
        WC.run_start_lt(d, i, 1n+j, hrun)
      +hinc : {U32.to_nat(U32.inc(i)) == Nat.add(1n, U32.to_nat(i)) : Nat} =
        WC.run_inc(d, i, hlt, hzrun)
      +hassoc : {Nat.add(Nat.add(1n, U32.to_nat(i)), j)
                 == Nat.add(U32.to_nat(i), Nat.add(1n, j)) : Nat} =
        WC.add_succ_assoc(U32.to_nat(i), j)
      +hrun2 : {Nat.is_lt(Nat.add(U32.to_nat(U32.inc(i)), j), FT.FT.pow2(d))
                == True{} : Bool} =
        WC.run_next(d, i, j, hinc, hassoc, hrun)
      WC.cmp_elim(
        {EV.EV.vget(WC.tclrv(1n+j, t, i), y) == 0 : U32},
        U32.to_nat(i), U32.to_nat(y),
        WC.cmp_le(U32.to_nat(i), U32.to_nat(y), hlo),
        e => (
          # `y` is the cell this step writes.
          +enat : {U32.to_nat(y) == U32.to_nat(i) : Nat} =
            Equal.sym(Nat, U32.to_nat(i), U32.to_nat(y), e)
          +heq : {Nat.is_eq(U32.to_nat(y), U32.to_nat(i)) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_eq(U32.to_nat(y), U32.to_nat(i)),
              Nat.is_eq(U32.to_nat(i), U32.to_nat(i)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_eq(z, U32.to_nat(i)),
                U32.to_nat(y), U32.to_nat(i), enat),
              NatProof.NatPrf.is_eq_refl(U32.to_nat(i)))
          +hue : {U32.is_eq(y, i) == True{} : Bool} =
            Equal.trans(Bool, U32.is_eq(y, i),
              Nat.is_eq(U32.to_nat(y), U32.to_nat(i)), True{},
              FU.FU.u32_is_eq_nat(y, i), heq)
          +ey : {y == i : U32} = Arr.Arr.u32_is_eq_true(y, i, hue)
          +evt : {EV.EV.vget(EV.EV.vset(t, i, 0), y) == 0 : U32} =
            Equal.trans(U32, EV.EV.vget(EV.EV.vset(t, i, 0), y),
              EV.EV.vget(EV.EV.vset(t, i, 0), i), 0,
              Equal.cong(U32, U32, z => EV.EV.vget(EV.EV.vset(t, i, 0), z),
                y, i, ey),
              EV.EV.vget_vset_same(d, t, i, 0, hd))
          +hi : {Nat.is_lt(U32.to_nat(y), U32.to_nat(U32.inc(i)))
                 == True{} : Bool} =
            Equal.trans(Bool, Nat.is_lt(U32.to_nat(y), U32.to_nat(U32.inc(i))),
              Nat.is_lt(U32.to_nat(y), Nat.add(1n, U32.to_nat(i))), True{},
              Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(y), z),
                U32.to_nat(U32.inc(i)), Nat.add(1n, U32.to_nat(i)), hinc),
              Equal.trans(Bool,
                Nat.is_lt(U32.to_nat(y), Nat.add(1n, U32.to_nat(i))),
                Nat.is_lt(U32.to_nat(i), Nat.add(1n, U32.to_nat(i))), True{},
                Equal.cong(Nat, Bool,
                  z => Nat.is_lt(z, Nat.add(1n, U32.to_nat(i))),
                  U32.to_nat(y), U32.to_nat(i), enat),
                NatProof.Nat.lt_succ(U32.to_nat(i))))
          +hout : {Bool.or(Nat.is_lt(U32.to_nat(y), U32.to_nat(U32.inc(i))),
                           Nat.is_le(Nat.add(U32.to_nat(U32.inc(i)), j),
                             U32.to_nat(y)))
                   == True{} : Bool} =
            WC.or_l(Nat.is_lt(U32.to_nat(y), U32.to_nat(U32.inc(i))),
              Nat.is_le(Nat.add(U32.to_nat(U32.inc(i)), j), U32.to_nat(y)), hi)
          +efr : {EV.EV.vget(WC.tclrv(j, EV.EV.vset(t, i, 0), U32.inc(i)), y)
                  == EV.EV.vget(EV.EV.vset(t, i, 0), y) : U32} =
            WC.tclrv_frame(d, j, EV.EV.vset(t, i, 0), U32.inc(i), y,
              EV.EV.tdepth_vset(d, t, i, 0, hd), hlt, hrun2, hout, hypow)
          Equal.trans(U32, EV.EV.vget(WC.tclrv(1n+j, t, i), y),
            EV.EV.vget(EV.EV.vset(t, i, 0), y), 0, efr, evt)),
        e => (
          # `y` is past this step, so the recursive walk reaches it.
          +hge : {Nat.is_le(Nat.add(1n, U32.to_nat(i)), U32.to_nat(y))
                  == True{} : Bool} =
            WTT.TW.succ_le_of_lt(U32.to_nat(i), U32.to_nat(y), e)
          +hlo2 : {Nat.is_le(U32.to_nat(U32.inc(i)), U32.to_nat(y))
                   == True{} : Bool} =
            Equal.trans(Bool, Nat.is_le(U32.to_nat(U32.inc(i)), U32.to_nat(y)),
              Nat.is_le(Nat.add(1n, U32.to_nat(i)), U32.to_nat(y)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_le(z, U32.to_nat(y)),
                U32.to_nat(U32.inc(i)), Nat.add(1n, U32.to_nat(i)), hinc),
              hge)
          +hhi2 : {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(U32.inc(i)), j))
                   == True{} : Bool} =
            Equal.trans(Bool,
              Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(U32.inc(i)), j)),
              Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(i), Nat.add(1n, j))),
              True{},
              Equal.trans(Bool,
                Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(U32.inc(i)), j)),
                Nat.is_lt(U32.to_nat(y), Nat.add(Nat.add(1n, U32.to_nat(i)), j)),
                Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(i), Nat.add(1n, j))),
                Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(y), z),
                  Nat.add(U32.to_nat(U32.inc(i)), j),
                  Nat.add(Nat.add(1n, U32.to_nat(i)), j),
                  Equal.cong(Nat, Nat, z => Nat.add(z, j),
                    U32.to_nat(U32.inc(i)), Nat.add(1n, U32.to_nat(i)), hinc)),
                Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(y), z),
                  Nat.add(Nat.add(1n, U32.to_nat(i)), j),
                  Nat.add(U32.to_nat(i), Nat.add(1n, j)), hassoc)),
              hhi)
          WC.tclrv_zero(d, j, EV.EV.vset(t, i, 0), U32.inc(i), y,
            EV.EV.tdepth_vset(d, t, i, 0, hd), hlt, hrun2, hlo2, hhi2, hypow)))

# The table ends before the qgen block: every table cell is below every qgen
# cell, so the clear cannot touch the cursor cells or the arena.
def WC.tt_end_le_qgen(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
             U32.to_nat(G.off_qgen(c, g))) == True{} : Bool}:
  +ets : {Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c)))
          == U32.to_nat(G.off_sets(c, g)) : Nat} =
    Equal.sym(Nat, U32.to_nat(G.off_sets(c, g)),
      Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
      GL.GL.off_tt_nat(c, g, h))
  +l0 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
                   U32.to_nat(G.off_sets(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(
      Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
      Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
      U32.to_nat(G.off_sets(c, g)), ets,
      NatProof.Nat.is_le_refl(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c)))))
  +l1 : {Nat.is_le(U32.to_nat(G.off_sets(c, g)),
                   U32.to_nat(G.off_cnt(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_sets(c, g), U32.mul(G.depths(), c), G.off_cnt(c, g),
      GL.GL.off_sets_nat(c, g, h))
  +l2 : {Nat.is_le(U32.to_nat(G.off_cnt(c, g)),
                   U32.to_nat(G.off_off(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_cnt(c, g), U32.mul(G.depths(), 256), G.off_off(c, g),
      GL.GL.off_cnt_nat(c, g, h))
  +l3 : {Nat.is_le(U32.to_nat(G.off_off(c, g)),
                   U32.to_nat(G.off_h1(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_off(c, g), U32.mul(G.depths(), 256), G.off_h1(c, g),
      GL.GL.off_off_nat(c, g, h))
  +l4 : {Nat.is_le(U32.to_nat(G.off_h1(c, g)),
                   U32.to_nat(G.off_h2(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_h1(c, g), U32.mul(G.depths(), 256), G.off_h2(c, g),
      GL.GL.off_h1_nat(c, g, h))
  +l5 : {Nat.is_le(U32.to_nat(G.off_h2(c, g)),
                   U32.to_nat(G.off_ent(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_h2(c, g), U32.mul(G.depths(), 256), G.off_ent(c, g),
      GL.GL.off_h2_nat(c, g, h))
  +l6 : {Nat.is_le(U32.to_nat(G.off_ent(c, g)),
                   U32.to_nat(G.off_plb(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_ent(c, g), U32.mul(G.depths(), G.entn()), G.off_plb(c, g),
      GL.GL.off_ent_nat(c, g, h))
  +l7 : {Nat.is_le(U32.to_nat(G.off_plb(c, g)),
                   U32.to_nat(G.off_cmk(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_plb(c, g), U32.mul(G.depths(), G.entn()), G.off_cmk(c, g),
      GL.GL.off_plb_nat(c, g, h))
  +l8 : {Nat.is_le(U32.to_nat(G.off_cmk(c, g)),
                   U32.to_nat(G.off_flg(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_cmk(c, g), U32.mul(G.depths(), G.entn()), G.off_flg(c, g),
      GL.GL.off_cmk_nat(c, g, h))
  +l9 : {Nat.is_le(U32.to_nat(G.off_flg(c, g)),
                   U32.to_nat(G.off_p1t(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_flg(c, g), U32.mul(G.depths(), G.entn()), G.off_p1t(c, g),
      GL.GL.off_flg_nat(c, g, h))
  +l10 : {Nat.is_le(U32.to_nat(G.off_p1t(c, g)),
                    U32.to_nat(G.off_p2t(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_p1t(c, g), U32.mul(G.depths(), U32.mul(c, 3)),
      G.off_p2t(c, g), GL.GL.off_p1t_nat(c, g, h))
  +l11 : {Nat.is_le(U32.to_nat(G.off_p2t(c, g)),
                    U32.to_nat(G.off_sset(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_p2t(c, g), U32.mul(G.depths(), U32.mul(g, 3)),
      G.off_sset(c, g), GL.GL.off_p2t_nat(c, g, h))
  +l12 : {Nat.is_le(U32.to_nat(G.off_sset(c, g)),
                    U32.to_nat(G.off_gset(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_sset(c, g), U32.mul(G.depths(), g), G.off_gset(c, g),
      GL.GL.off_sset_nat(c, g, h))
  +l13 : {Nat.is_le(U32.to_nat(G.off_gset(c, g)),
                    U32.to_nat(G.off_gstk(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_gset(c, g), G.gset_size(c), G.off_gstk(c, g),
      GL.GL.off_gset_nat(c, g, h))
  +l14 : {Nat.is_le(U32.to_nat(G.off_gstk(c, g)),
                    U32.to_nat(G.off_qcnt(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_gstk(c, g), G.gstk_size(), G.off_qcnt(c, g),
      GL.GL.off_gstk_nat(c, g, h))
  +l15 : {Nat.is_le(U32.to_nat(G.off_qcnt(c, g)),
                    U32.to_nat(G.off_qgen(c, g))) == True{} : Bool} =
    GL.GL.le_next(G.off_qcnt(c, g), 256, G.off_qgen(c, g),
      GL.GL.off_qcnt_nat(c, g, h))
  +t1 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                           U32.to_nat(G.tt_size(c))),
                   U32.to_nat(G.off_cnt(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_sets(c, g)),
      U32.to_nat(G.off_cnt(c, g)), l0, l1)
  +t2 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                           U32.to_nat(G.tt_size(c))),
                   U32.to_nat(G.off_off(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_cnt(c, g)),
      U32.to_nat(G.off_off(c, g)), t1, l2)
  +t3 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                           U32.to_nat(G.tt_size(c))),
                   U32.to_nat(G.off_h1(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_off(c, g)),
      U32.to_nat(G.off_h1(c, g)), t2, l3)
  +t4 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                           U32.to_nat(G.tt_size(c))),
                   U32.to_nat(G.off_h2(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_h1(c, g)),
      U32.to_nat(G.off_h2(c, g)), t3, l4)
  +t5 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                           U32.to_nat(G.tt_size(c))),
                   U32.to_nat(G.off_ent(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_h2(c, g)),
      U32.to_nat(G.off_ent(c, g)), t4, l5)
  +t6 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                           U32.to_nat(G.tt_size(c))),
                   U32.to_nat(G.off_plb(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_ent(c, g)),
      U32.to_nat(G.off_plb(c, g)), t5, l6)
  +t7 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                           U32.to_nat(G.tt_size(c))),
                   U32.to_nat(G.off_cmk(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_plb(c, g)),
      U32.to_nat(G.off_cmk(c, g)), t6, l7)
  +t8 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                           U32.to_nat(G.tt_size(c))),
                   U32.to_nat(G.off_flg(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_cmk(c, g)),
      U32.to_nat(G.off_flg(c, g)), t7, l8)
  +t9 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                           U32.to_nat(G.tt_size(c))),
                   U32.to_nat(G.off_p1t(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_flg(c, g)),
      U32.to_nat(G.off_p1t(c, g)), t8, l9)
  +t10 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                            U32.to_nat(G.tt_size(c))),
                    U32.to_nat(G.off_p2t(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_p1t(c, g)),
      U32.to_nat(G.off_p2t(c, g)), t9, l10)
  +t11 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                            U32.to_nat(G.tt_size(c))),
                    U32.to_nat(G.off_sset(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_p2t(c, g)),
      U32.to_nat(G.off_sset(c, g)), t10, l11)
  +t12 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                            U32.to_nat(G.tt_size(c))),
                    U32.to_nat(G.off_gset(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_sset(c, g)),
      U32.to_nat(G.off_gset(c, g)), t11, l12)
  +t13 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                            U32.to_nat(G.tt_size(c))),
                    U32.to_nat(G.off_gstk(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_gset(c, g)),
      U32.to_nat(G.off_gstk(c, g)), t12, l13)
  +t14 : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                            U32.to_nat(G.tt_size(c))),
                    U32.to_nat(G.off_qcnt(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_gstk(c, g)),
      U32.to_nat(G.off_qcnt(c, g)), t13, l14)
  NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
      U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_qcnt(c, g)),
    U32.to_nat(G.off_qgen(c, g)), t14, l15)

# A table cell is below a qgen cell.
def WC.tt_cell_lt_qgen(+c: U32, +g: U32, +y: U32, +q: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool},
    +hy: {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(G.off_tt(c, g)),
                                           U32.to_nat(G.tt_size(c)))) == True{}
          : Bool},
    +hq: {Nat.is_le(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(q)) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(y), U32.to_nat(q)) == True{} : Bool}:
  NatProof.Nat.is_lt_le_trans(U32.to_nat(y),
    Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
    U32.to_nat(q), hy,
    NatProof.Nat.is_le_trans(
      Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
      U32.to_nat(G.off_qgen(c, g)), U32.to_nat(q),
      WC.tt_end_le_qgen(c, g, h), hq))



# ---------------------------------------------------------------------------
# Standing facts about one no-wrap run
# ---------------------------------------------------------------------------
#
# Every phase of the run below works at the same destination `dst = off_wit +
# cur`, on the same array view `m`, with the source run below the qgen block.
# These lemmas are the reusable consequences of that context.

# `a <= b` and `b <= a` give `a == b` on Nats.
def WC.le_antisym(a: Nat, +b: Nat,
    +hab: {Nat.is_le(a, b) == True{} : Bool},
    +hba: {Nat.is_le(b, a) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      Empty.absurd({0n == 1n+bp : Nat}, Logic.Proof.false_ne_true(hba))
    case 1n+ap 0n:
      Empty.absurd({1n+ap == 0n : Nat}, Logic.Proof.false_ne_true(hab))
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, x => Nat.add(1n, x), ap, bp,
        WC.le_antisym(ap, bp, hab, hba))

# Move the guarded statement to another value of the result cell.
def WC.sound_pull(-x1: U32, -x2: U32, P: Data, +e: {x1 == x2 : U32},
    s: WC.Sound<x1, P>) -> WC.Sound<x2, P>:
  %e : WC.Sound<_, P>
  s

# `off_wit <= dst`, because `dst` is the arena's start plus the cursor.
def WC.dst_le_wit(+c: U32, +g: U32, +cur: U32,
    +ho: {U32.is_lt(G.off_wit(c, g), 1073741824) == True{} : Bool},
    +hc: {U32.is_lt(cur, 1073741824) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_wit(c, g)), U32.to_nat(WC.dst(c, g, cur)))
   == True{} : Bool}:
  +he : {U32.to_nat(WC.dst(c, g, cur))
         == Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(cur)) : Nat} =
    WC.dst_nat(c, g, cur, ho, hc)
  NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_wit(c, g)),
    Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(cur)),
    U32.to_nat(WC.dst(c, g, cur)),
    Equal.sym(Nat, U32.to_nat(WC.dst(c, g, cur)),
      Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(cur)), he),
    FT.FT.nat_le_add_l(U32.to_nat(G.off_wit(c, g)), U32.to_nat(cur)))

# The copy frame at any prefix length: a cell below the arena keeps its value
# through the first `K` copied cells, for every `K <= N`.
def WC.cpyv_wit_le(+d: Nat, +c: U32, +g: U32, +t: EV.EV.Tr, +s: EV.EV.Tr,
    +src: U32, +dst: U32, +K: Nat, +N: Nat, +x: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(dst, 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(dst), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(dst), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hK: {Nat.is_le(K, N) == True{} : Bool},
    +hxwit: {Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_wit(c, g)))
             == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwd: {Nat.is_le(U32.to_nat(G.off_wit(c, g)), U32.to_nat(dst))
           == True{} : Bool}) ->
  {EV.EV.vget(WC.cpyv(t, s, src, dst, K), x) == EV.EV.vget(t, x) : U32}:
  WC.cpyv_wit(d, c, g, t, s, src, dst, K, x, hd, hlt, hfit, htot30, hdst30,
    hsrc30, WC.pd_le(d, c, g, dst, K, N, hK, pdN),
    WC.ps_le(d, c, g, src, K, N, hK, psN), hxwit, hwt, hwd)

# ---------------------------------------------------------------------------
# The no-wrap run, one phase at a time
# ---------------------------------------------------------------------------
#
# `WC.nw_go` mirrors `W.wcp_go` from phase 1 by induction on its fuel. Each
# phase is its own lemma, so the induction is a four-way dispatch. The context
# of the run is the same everywhere: the array view `m` with its depth, the
# layout bounds, the range of the three cursor cells, the arena-fit tuple at
# length `N`, and the source run below the qgen block.

# Fuel 0: the run hands the array back, and the result cell is still 0, so a
# copy cut short by fuel makes no claim.
def WC.nw_halt(+p: WC.Ph, +i: U32, +src: U32, +n: U32, +cur: U32,
    +hint: U32, +c: U32, +g: U32, +k: Nat, +N: Nat, +d: Nat,
    +m: EV.EV.Tr, +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwr0: {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    a2: Array<U32>, +v: U32,
    inv: WC.NInv(p, i, src, n, cur, hint, c, g, k, N, m, a2, v)) ->
  Sigma<&1, &1, Array<U32>, r =>
    WC.NRes(0n, p, i, src, n, cur, hint, c, g, a2, v, r, m)>:
  match p:
    case P1{}:
      Arr.DPair{+evk, +r1} = inv
      Arr.DPair{+evv, +r2} = r1
      Arr.DPair{+ei, +r3} = r2
      Arr.DPair{+hkN, +r4} = r3
      Arr.DPair{+hzi, +hib} = r4
      +htot30 : {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool} =
        GL.GL.total_size_lt(c, g, hlay)
      +hwd : {Nat.is_le(U32.to_nat(G.off_wit(c, g)),
                        U32.to_nat(WC.dst(c, g, cur))) == True{} : Bool} =
        WC.dst_le_wit(c, g, cur, GL.GL.off_wit_lt(c, g, hlay), hcur30)
      +hwrw : {Nat.is_lt(U32.to_nat(W.wrescell(c, g)),
                         U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
        WC.wr_lt_wit(c, g, hlay)
      +hle : {Nat.is_le(k, N) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(k, N, hkN)
      +ev1 : {EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g))
              == EV.EV.vget(WC.cpyv(m, m, src, WC.dst(c, g, cur), k),
                   W.wrescell(c, g)) : U32} =
        Equal.cong(EV.EV.Tr, U32,
          y => EV.EV.vget(y, W.wrescell(c, g)), EV.EV.view(a2),
          WC.cpyv(m, m, src, WC.dst(c, g, cur), k), evk)
      +e0 : {EV.EV.vget(WC.cpyv(m, m, src, WC.dst(c, g, cur), k),
                        W.wrescell(c, g)) == 0 : U32} =
        Equal.trans(U32,
          EV.EV.vget(WC.cpyv(m, m, src, WC.dst(c, g, cur), k),
            W.wrescell(c, g)), EV.EV.vget(m, W.wrescell(c, g)), 0,
          WC.cpyv_wit_le(d, c, g, m, m, src, WC.dst(c, g, cur), k, N,
            W.wrescell(c, g), hdm, hlt, hfit, htot30, hdst30, hsrc30, pdN, psN,
            hle, hwrw, hwt, hwd),
          hwr0)
      (a2, ({==}, SFalse{Equal.trans(U32,
        EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)),
        EV.EV.vget(WC.cpyv(m, m, src, WC.dst(c, g, cur), k),
          W.wrescell(c, g)), 0, ev1, e0)}))
    case P3{}:
      Arr.DPair{+evN, +evcur} = inv
      +htot30 : {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool} =
        GL.GL.total_size_lt(c, g, hlay)
      +hwd : {Nat.is_le(U32.to_nat(G.off_wit(c, g)),
                        U32.to_nat(WC.dst(c, g, cur))) == True{} : Bool} =
        WC.dst_le_wit(c, g, cur, GL.GL.off_wit_lt(c, g, hlay), hcur30)
      +hwrw : {Nat.is_lt(U32.to_nat(W.wrescell(c, g)),
                         U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
        WC.wr_lt_wit(c, g, hlay)
      +ev1 : {EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g))
              == EV.EV.vget(WC.cpyv(m, m, src, WC.dst(c, g, cur), N),
                   W.wrescell(c, g)) : U32} =
        Equal.cong(EV.EV.Tr, U32,
          y => EV.EV.vget(y, W.wrescell(c, g)), EV.EV.view(a2),
          WC.cpyv(m, m, src, WC.dst(c, g, cur), N), evN)
      +e0 : {EV.EV.vget(WC.cpyv(m, m, src, WC.dst(c, g, cur), N),
                        W.wrescell(c, g)) == 0 : U32} =
        Equal.trans(U32,
          EV.EV.vget(WC.cpyv(m, m, src, WC.dst(c, g, cur), N),
            W.wrescell(c, g)), EV.EV.vget(m, W.wrescell(c, g)), 0,
          WC.cpyv_wit_le(d, c, g, m, m, src, WC.dst(c, g, cur), N, N,
            W.wrescell(c, g), hdm, hlt, hfit, htot30, hdst30, hsrc30, pdN, psN,
            NatProof.Nat.is_le_refl(N), hwrw, hwt, hwd),
          hwr0)
      (a2, ({==}, SFalse{Equal.trans(U32,
        EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)),
        EV.EV.vget(WC.cpyv(m, m, src, WC.dst(c, g, cur), N),
          W.wrescell(c, g)), 0, ev1, e0)}))
    case P4{}:
      +evn : {EV.EV.view(a2) == WC.nwv(m, src, c, g, n, hint, cur) : EV.EV.Tr} =
        inv
      +ei0 : {EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)) == U32.inc(cur)
              : U32} =
        Equal.trans(U32, EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)),
          EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), W.wrescell(c, g)),
          U32.inc(cur),
          Equal.cong(EV.EV.Tr, U32, y => EV.EV.vget(y, W.wrescell(c, g)),
            EV.EV.view(a2), WC.nwv(m, src, c, g, n, hint, cur), evn),
          WC.nwv_wr(d, m, src, c, g, n, hint, cur, hdm, hlt))
      hz : {U32.is_eq(U32.inc(cur), 0) == False{} : Bool} =
        WC.inc_ne_zero(cur, hcur30)
      (a2, ({==}, WC.sound_pull(U32.inc(cur),
        EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)),
        {EV.EV.view(a2) == WC.nwv(m, src, c, g, n, hint, cur) : EV.EV.Tr},
        Equal.sym(U32, EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)),
          U32.inc(cur), ei0),
        STrue{hz, evn})))
    case P5{}:
      +evn : {EV.EV.view(a2) == WC.nwv(m, src, c, g, n, hint, cur) : EV.EV.Tr} =
        inv
      +ei0 : {EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)) == U32.inc(cur)
              : U32} =
        Equal.trans(U32, EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)),
          EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), W.wrescell(c, g)),
          U32.inc(cur),
          Equal.cong(EV.EV.Tr, U32, y => EV.EV.vget(y, W.wrescell(c, g)),
            EV.EV.view(a2), WC.nwv(m, src, c, g, n, hint, cur), evn),
          WC.nwv_wr(d, m, src, c, g, n, hint, cur, hdm, hlt))
      hz : {U32.is_eq(U32.inc(cur), 0) == False{} : Bool} =
        WC.inc_ne_zero(cur, hcur30)
      (a2, ({==}, WC.sound_pull(U32.inc(cur),
        EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)),
        {EV.EV.view(a2) == WC.nwv(m, src, c, g, n, hint, cur) : EV.EV.Tr},
        Equal.sym(U32, EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)),
          U32.inc(cur), ei0),
        STrue{hz, evn})))

# Eliminate a Bool into a Type-valued branch, keeping the equation of the
# branch as the argument.
def WC.bool_elim(-T: Type, b: Bool,
    kt: {b == True{} : Bool} -> T, kf: {b == False{} : Bool} -> T) -> T:
  match b:
    case True{}:
      kt({==})
    case False{}:
      kf({==})

# ---------------------------------------------------------------------------
# The no-wrap run: one step per phase, by induction on the fuel
# ---------------------------------------------------------------------------
#
# Phase 1 writes one copied cell, phase 3 writes the cursor, the hint and the
# result, and phases 4 and 5 hand the array back. Every read and write goes
# through the continuations of `fast_view.bend`, and the phase of the recursive
# call is the code's arithmetic expression, recovered with the `{==}` lemmas and
# `FA.sel_true` / `FA.sel_false` before the `U32` phase is rewritten to a
# constructor of `WC.Ph`.
def WC.nw_go(+fuel: Nat, +p: WC.Ph, +i: U32, +src: U32, +n: U32, +cur: U32,
    +hint: U32, +c: U32, +g: U32, +k: Nat, +N: Nat, +d: Nat,
    +m: EV.EV.Tr, +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwc: {EV.EV.vget(m, W.wcurcell(c, g)) == cur : U32},
    +hwr0: {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    a2: Array<U32>, +v: U32, b: Bool,
    +eb: {b == U32.is_ge(U32.inc(i), n) : Bool},
    inv: WC.NInv(p, i, src, n, cur, hint, c, g, k, N, m, a2, v)) ->
  Sigma<&1, &1, Array<U32>, r =>
    WC.NRes(fuel, p, i, src, n, cur, hint, c, g, a2, v, r, m)>:
  match fuel:
    case 0n:
      WC.nw_halt(p, i, src, n, cur, hint, c, g, k, N, d, m, hdm, hlay, hlt,
        hfit, hsrc30, hcur30, hdst30, hwt, hwr0, pdN, psN, a2, v, inv)
    case 1n+f:
      match p:
        case P5{}:
          +evn : {EV.EV.view(a2) == WC.nwv(m, src, c, g, n, hint, cur)
                  : EV.EV.Tr} = inv
          +ei0 : {EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)) == U32.inc(cur)
                  : U32} =
            Equal.trans(U32, EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)),
              EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), W.wrescell(c, g)),
              U32.inc(cur),
              Equal.cong(EV.EV.Tr, U32, y => EV.EV.vget(y, W.wrescell(c, g)),
                EV.EV.view(a2), WC.nwv(m, src, c, g, n, hint, cur), evn),
              WC.nwv_wr(d, m, src, c, g, n, hint, cur, hdm, hlt))
          hz : {U32.is_eq(U32.inc(cur), 0) == False{} : Bool} =
            WC.inc_ne_zero(cur, hcur30)
          (a2, ({==}, WC.sound_pull(U32.inc(cur),
            EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)),
            {EV.EV.view(a2) == WC.nwv(m, src, c, g, n, hint, cur) : EV.EV.Tr},
            Equal.sym(U32, EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)),
              U32.inc(cur), ei0),
            STrue{hz, evn})))
        case P4{}:
          +evn : {EV.EV.view(a2) == WC.nwv(m, src, c, g, n, hint, cur)
                  : EV.EV.Tr} = inv
          WTT.TW.read_use(
            q => Sigma<&1, &1, Array<U32>, r =>
              WC.NG(f, 5, i, src, WC.dst(c, g, cur), n, cur, hint, c, g, q, r, m)>,
            a2, 0, WC.nwv(m, src, c, g, n, hint, cur), evn,
            a3 => w => e0 => evw => ew =>
              WC.nw_go(f, P5{}, i, src, n, cur, hint, c, g, k, N, d, m, hdm,
                hlay, hlt, hfit, hsrc30, hn30, hnN, hcur30, hdst30, hwt, hwc,
                hwr0, hsq, pdN, psN, a3, w, b, eb, evw))
        case P3{}:
          Arr.DPair{+evN, +evcur} = inv
          +dn : U32 = WC.dst(c, g, cur)
          +wr : U32 = W.wcurcell(c, g)
          +wr2 : U32 = W.wrescell(c, g)
          +cxv : U32 = U32.add(U32.add(v, n), 1)
          +cxu : U32 = U32.add(U32.add(cur, n), 1)
          +hnv : U32 = U32.add(dn, n)
          +rv : U32 = U32.inc(U32.sub(dn, G.off_wit(c, g)))
          +mv1 : EV.EV.Tr = WC.cpyv(m, m, src, dn, N)
          +mv1u : EV.EV.Tr = WC.cpyv(m, m, src, dn, U32.to_nat(n))
          +mv2 : EV.EV.Tr = EV.EV.vset(mv1, wr, cxv)
          +mv3 : EV.EV.Tr = EV.EV.vset(mv2, hnv, hint)
          +mv4 : EV.EV.Tr = EV.EV.vset(mv3, wr2, rv)
          +eb1 : EV.EV.Tr = EV.EV.vset(mv1u, wr, cxu)
          +eb2 : EV.EV.Tr = EV.EV.vset(eb1, hnv, hint)
          +ecx : {cxv == cxu : U32} =
            Equal.cong(U32, U32, x => U32.add(U32.add(x, n), 1), v, cur, evcur)
          +erv : {rv == U32.inc(cur) : U32} =
            Equal.cong(U32, U32, x => U32.inc(x),
              U32.sub(dn, G.off_wit(c, g)), cur,
              WC.add_sub_cancel(G.off_wit(c, g), cur))
          +ecv : {mv1 == mv1u : EV.EV.Tr} =
            Equal.cong(Nat, EV.EV.Tr, x => WC.cpyv(m, m, src, dn, x), N,
              U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), N, hnN))
          +es1 : {mv2 == eb1 : EV.EV.Tr} =
            Equal.trans(EV.EV.Tr, mv2, EV.EV.vset(mv1u, wr, cxv), eb1,
              Equal.cong(EV.EV.Tr, EV.EV.Tr, y => EV.EV.vset(y, wr, cxv), mv1, mv1u,
                ecv),
              Equal.cong(U32, EV.EV.Tr, z => EV.EV.vset(mv1u, wr, z), cxv, cxu,
                ecx))
          +es2 : {mv3 == eb2 : EV.EV.Tr} =
            Equal.cong(EV.EV.Tr, EV.EV.Tr, y => EV.EV.vset(y, hnv, hint), mv2, eb1,
              es1)
          +es3 : {mv4 == EV.EV.vset(eb2, wr2, U32.inc(cur)) : EV.EV.Tr} =
            Equal.trans(EV.EV.Tr, mv4, EV.EV.vset(eb2, wr2, rv),
              EV.EV.vset(eb2, wr2, U32.inc(cur)),
              Equal.cong(EV.EV.Tr, EV.EV.Tr, y => EV.EV.vset(y, wr2, rv), mv3, eb2,
                es2),
              Equal.cong(U32, EV.EV.Tr, z => EV.EV.vset(eb2, wr2, z), rv,
                U32.inc(cur), erv))
          WTT.TW.set_use(
            q => Sigma<&1, &1, Array<U32>, r =>
              WC.NG(f, 4, i, src, WC.dst(c, g, cur), n, cur, hint, c, g,
                Array.get(U32, Array.set(U32, Array.set(U32, q, hnv, hint),
                  wr2, rv), 0), r, m)>,
            a2, wr, cxv, mv1, evN,
            b3 => e3 => ev3 =>
              WTT.TW.set_use(
                q => Sigma<&1, &1, Array<U32>, r =>
                  WC.NG(f, 4, i, src, WC.dst(c, g, cur), n, cur, hint, c, g,
                    Array.get(U32, Array.set(U32, q, wr2, rv), 0), r, m)>,
                b3, hnv, hint, mv2, ev3,
                b4 => e4 => ev4 =>
                  WTT.TW.set_use(
                    q => Sigma<&1, &1, Array<U32>, r =>
                      WC.NG(f, 4, i, src, WC.dst(c, g, cur), n, cur, hint, c, g,
                        Array.get(U32, q, 0), r, m)>,
                    b4, wr2, rv, mv3, ev4,
                    b5 => e5 => ev5 =>
                      WTT.TW.read_use(
                        q => Sigma<&1, &1, Array<U32>, r =>
                          WC.NG(f, 4, i, src, WC.dst(c, g, cur), n, cur, hint, c, g, q, r, m)>,
                        b5, 0, mv4, ev5,
                        a5 => w5 => e6 => ev6 => ew6 =>
                          +evn : {EV.EV.view(a5)
                                  == WC.nwv(m, src, c, g, n, hint, cur)
                                  : EV.EV.Tr} =
                            Equal.trans(EV.EV.Tr, EV.EV.view(a5), mv4,
                              WC.nwv(m, src, c, g, n, hint, cur), ev6, es3)
                          WC.nw_go(f, P4{}, i, src, n, cur, hint, c, g, k, N,
                            d, m, hdm, hlay, hlt, hfit, hsrc30, hn30, hnN,
                            hcur30, hdst30, hwt, hwc, hwr0, hsq, pdN, psN,
                            a5, w5, b, eb, evn)))))
        case P1{}:
          Arr.DPair{+pd1, +pd2} = pdN
          match b:
            case True{}:
              Arr.DPair{+evk, +r1} = inv
              Arr.DPair{+evv, +r2} = r1
              Arr.DPair{+ei, +r3} = r2
              Arr.DPair{+hkN, +r4} = r3
              Arr.DPair{+hzi, +hib} = r4
              +dn : U32 = WC.dst(c, g, cur)
              +wr : U32 = W.wcurcell(c, g)
              +cx : U32 = U32.add(dn, i)
              +done : U32 = A.ge01(U32.inc(i), n)
              +idxv : U32 = A.sel(A.ge01(U32.inc(i), n), W.wcurcell(c, g),
                                  U32.add(src, U32.inc(i)))
              +src1 : U32 = U32.add(src, U32.from_nat(1n+k))
              +mv : EV.EV.Tr = EV.EV.vset(WC.cpyv(m, m, src, dn, k), cx, v)
              +hn31 : {U32.is_lt(n, 2147483648) == True{} : Bool} =
                GL.GL.lt31_of_lt30(n, hn30)
              +htot30 : {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool} =
                GL.GL.total_size_lt(c, g, hlay)
              +hwd : {Nat.is_le(U32.to_nat(G.off_wit(c, g)), U32.to_nat(dn))
                      == True{} : Bool} =
                WC.dst_le_wit(c, g, cur, GL.GL.off_wit_lt(c, g, hlay), hcur30)
              +hqw : {Nat.is_le(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
                                U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
                WC.qgen_size_le_wit(c, g, hlay)
              +hnp : {Nat.is_lt(N, FT.FT.pow2(d)) == True{} : Bool} =
                NatProof.Nat.is_le_lt_trans(N, Nat.add(U32.to_nat(dn), N), FT.FT.pow2(d),
                  FT.FT.nat_le_add_r(U32.to_nat(dn), N), pd1)
              +hkd : {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool} =
                NatProof.Nat.is_lt_le_trans(k, N, FT.FT.pow2(d), hkN,
                  NatProof.Nat.is_le_of_lt(N, FT.FT.pow2(d), hnp))
              +ek : {U32.to_nat(i) == k : Nat} =
                Equal.trans(Nat, U32.to_nat(i), U32.to_nat(U32.from_nat(k)), k,
                  Equal.cong(U32, Nat, x => U32.to_nat(x), i, U32.from_nat(k), ei),
                  FT.FT.u32_to_nat_from_nat(d, k, hlt, hkd))
              +eiK : {U32.to_nat(U32.inc(i)) == 1n+k : Nat} =
                Equal.trans(Nat, U32.to_nat(U32.inc(i)), Nat.add(1n, U32.to_nat(i)), 1n+k,
                  FT.FT.u32_inc_to_nat(31n, i, {==}, hzi),
                  Equal.cong(Nat, Nat, x => Nat.add(1n, x), U32.to_nat(i), k, ek))
              +ei2 : {U32.inc(i) == U32.from_nat(1n+k) : U32} =
                Equal.cong(U32, U32, x => U32.inc(x), i, U32.from_nat(k), ei)
              +hK : {Nat.is_le(1n+k, N) == True{} : Bool} =
                WTT.TW.succ_le_of_lt(k, N, hkN)
              +hKd : {Nat.is_lt(1n+k, FT.FT.pow2(d)) == True{} : Bool} =
                NatProof.Nat.is_le_lt_trans(1n+k, N, FT.FT.pow2(d), hK, hnp)
              +hxwit : {Nat.is_lt(U32.to_nat(src1), U32.to_nat(G.off_wit(c, g)))
                        == True{} : Bool} =
                WC.src_lt_wit(d, c, g, src, 1n+k, N, hlt, hsrc30, htot30, hwt, hKd, hK, hsq,
                  hqw)
              +ege : {A.ge01(U32.inc(i), n)
                      == FA.FA.b01(U32.is_ge(U32.inc(i), n)) : U32} =
                FA.FA.ge01_eq(U32.inc(i), n, hib, hn31)
              +ecx : {U32.add(dn, i) == U32.add(dn, U32.from_nat(k)) : U32} =
                Equal.cong(U32, U32, x => U32.add(dn, x), i, U32.from_nat(k), ei)
              +enw : {mv == WC.cpyv(m, m, src, dn, 1n+k) : EV.EV.Tr} =
                Equal.trans(EV.EV.Tr, mv,
                  EV.EV.vset(WC.cpyv(m, m, src, dn, k), U32.add(dn, U32.from_nat(k)), v),
                  WC.cpyv(m, m, src, dn, 1n+k),
                  Equal.cong(U32, EV.EV.Tr,
                    z => EV.EV.vset(WC.cpyv(m, m, src, dn, k), z, v), cx,
                    U32.add(dn, U32.from_nat(k)), ecx),
                  Equal.cong(U32, EV.EV.Tr,
                    z => EV.EV.vset(WC.cpyv(m, m, src, dn, k),
                      U32.add(dn, U32.from_nat(k)), z), v,
                    EV.EV.vget(m, U32.add(src, U32.from_nat(k))), evv))

              WTT.TW.set_use(
                q => Sigma<&1, &1, Array<U32>, r =>
                  WC.NG(f, A.sel(A.ge01(U32.inc(i), n), 3, 1), U32.inc(i), src,
                    WC.dst(c, g, cur), n, cur, hint, c, g, Array.get(U32, q, idxv), r, m)>,
                a2, cx, v, WC.cpyv(m, m, src, dn, k), evk,
                b3 => e3 => ev3 =>
                  WTT.TW.read_use(
                    q => Sigma<&1, &1, Array<U32>, r =>
                      WC.NG(f, A.sel(A.ge01(U32.inc(i), n), 3, 1), U32.inc(i), src,
                        WC.dst(c, g, cur), n, cur, hint, c, g, q, r, m)>,
                    b3, idxv, mv, ev3,
                    a3 => w => e6 => ev6 => ew =>
                      +ew0 : {w == EV.EV.vget(mv, idxv) : U32} = ew
                      +ev60 : {EV.EV.view(a3) == mv : EV.EV.Tr} = ev6
                      +eT : {b == True{} : Bool} = {==}
                      +ehge : {U32.is_ge(U32.inc(i), n) == True{} : Bool} =
                        Equal.trans(Bool, U32.is_ge(U32.inc(i), n), b, True{},
                          Equal.sym(Bool, b, U32.is_ge(U32.inc(i), n), eb), eT)
                      +ed : {A.ge01(U32.inc(i), n) == 1 : U32} =
                        Equal.trans(U32, A.ge01(U32.inc(i), n),
                          FA.FA.b01(U32.is_ge(U32.inc(i), n)), 1, ege,
                          Equal.cong(Bool, U32, x => FA.FA.b01(x), U32.is_ge(U32.inc(i), n),
                            True{}, ehge))
                      +esel : {A.sel(A.ge01(U32.inc(i), n), 3, 1) == 3 : U32} =
                        Equal.trans(U32, A.sel(A.ge01(U32.inc(i), n), 3, 1), A.sel(1, 3, 1), 3,
                          Equal.cong(U32, U32, x => A.sel(x, 3, 1), done, 1, ed),
                          FA.FA.sel_true(3, 1))
                      +eph : {3 == A.sel(A.ge01(U32.inc(i), n), 3, 1) : U32} =
                        Equal.sym(U32, A.sel(A.ge01(U32.inc(i), n), 3, 1), 3, esel)
                      +eselidx : {idxv == wr : U32} =
                        Equal.trans(U32, idxv, A.sel(1, wr, U32.add(src, U32.inc(i))), wr,
                          Equal.cong(U32, U32, x => A.sel(x, wr, U32.add(src, U32.inc(i))), done, 1,
                            ed),
                          FA.FA.sel_true(wr, U32.add(src, U32.inc(i))))
                      +ewy : {w == EV.EV.vget(mv, wr) : U32} =
                        Equal.trans(U32, w, EV.EV.vget(mv, idxv), EV.EV.vget(mv, wr), ew0,
                          Equal.cong(U32, U32, y => EV.EV.vget(mv, y), idxv, wr, eselidx))
                      +ehgeN : {Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)) == True{}
                              : Bool} =
                        Equal.trans(Bool, Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)),
                          U32.is_ge(U32.inc(i), n), True{},
                          Equal.sym(Bool, U32.is_ge(U32.inc(i), n),
                            Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)),
                            FU.FU.u32_is_ge_nat(U32.inc(i), n)), ehge)
                      +hleN : {Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i))) == True{} : Bool} =
                        Equal.trans(Bool, Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i))),
                          Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)), True{},
                          Equal.sym(Bool, Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)),
                            Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i))),
                            WTT.TW.ge_le(U32.to_nat(U32.inc(i)), U32.to_nat(n))), ehgeN)
                      +hleN2 : {Nat.is_le(N, 1n+k) == True{} : Bool} =
                        Equal.trans(Bool, Nat.is_le(N, 1n+k),
                          Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i))), True{},
                          Equal.trans(Bool, Nat.is_le(N, 1n+k), Nat.is_le(U32.to_nat(n), 1n+k),
                            Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i))),
                            Equal.cong(Nat, Bool, x => Nat.is_le(x, 1n+k), N, U32.to_nat(n),
                              Equal.sym(Nat, U32.to_nat(n), N, hnN)),
                            Equal.cong(Nat, Bool, y => Nat.is_le(U32.to_nat(n), y), 1n+k,
                              U32.to_nat(U32.inc(i)),
                              Equal.sym(Nat, U32.to_nat(U32.inc(i)), 1n+k, eiK))),
                          hleN)
                      +eKN : {1n+k == N : Nat} = WC.le_antisym(1n+k, N, hK, hleN2)
                      +ecp : {WC.cpyv(m, m, src, dn, 1n+k) == WC.cpyv(m, m, src, dn, N)
                             : EV.EV.Tr} =
                        Equal.cong(Nat, EV.EV.Tr, x => WC.cpyv(m, m, src, dn, x), 1n+k, N, eKN)
                      +emvN : {mv == WC.cpyv(m, m, src, dn, N) : EV.EV.Tr} =
                        Equal.trans(EV.EV.Tr, mv, WC.cpyv(m, m, src, dn, 1n+k),
                          WC.cpyv(m, m, src, dn, N), enw, ecp)
                      +ev3n : {EV.EV.view(a3) == WC.cpyv(m, m, src, dn, N) : EV.EV.Tr} =
                        Equal.trans(EV.EV.Tr, EV.EV.view(a3), mv, WC.cpyv(m, m, src, dn, N), ev60,
                          emvN)
                      +ewr1 : {EV.EV.vget(mv, wr) == EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), wr)
                              : U32} =
                        Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, wr), mv,
                          WC.cpyv(m, m, src, dn, 1n+k), enw)
                      +ewr2 : {EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), wr)
                              == EV.EV.vget(m, wr) : U32} =
                        WC.cpyv_wit_le(d, c, g, m, m, src, dn, 1n+k, N, wr, hdm, hlt, hfit, htot30,
                          hdst30, hsrc30, pdN, psN, hK, WC.wc_lt_wit(c, g, hlay), hwt, hwd)
                      +ewrA : {EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), wr) == cur : U32} =
                        Equal.trans(U32, EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), wr),
                          EV.EV.vget(m, wr), cur, ewr2, hwc)
                      +ewcur : {w == cur : U32} =
                        Equal.trans(U32, w, EV.EV.vget(mv, wr), cur, ewy,
                          Equal.trans(U32, EV.EV.vget(mv, wr),
                            EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), wr), cur, ewr1, ewrA))
                      +inv3 : WC.NInv(P3{}, U32.inc(i), src, n, cur, hint, c, g, 1n+k, N, m, a3, w) =
                        Arr.DPair{ev3n, ewcur}
                      %eph : Sigma<&1, &1, Array<U32>, r =>
                        WC.NG(f, _, U32.inc(i), src, WC.dst(c, g, cur), n, cur, hint, c, g, (a3, w),
                          r, m)>
                      WC.nw_go(f, P3{}, U32.inc(i), src, n, cur, hint, c, g, 1n+k, N, d, m, hdm,
                        hlay, hlt, hfit, hsrc30, hn30, hnN, hcur30, hdst30, hwt, hwc, hwr0, hsq,
                        pdN, psN, a3, w, U32.is_ge(U32.inc(U32.inc(i)), n), {==}, inv3)))
            case False{}:
              Arr.DPair{+evk, +r1} = inv
              Arr.DPair{+evv, +r2} = r1
              Arr.DPair{+ei, +r3} = r2
              Arr.DPair{+hkN, +r4} = r3
              Arr.DPair{+hzi, +hib} = r4
              +dn : U32 = WC.dst(c, g, cur)
              +wr : U32 = W.wcurcell(c, g)
              +cx : U32 = U32.add(dn, i)
              +done : U32 = A.ge01(U32.inc(i), n)
              +idxv : U32 = A.sel(A.ge01(U32.inc(i), n), W.wcurcell(c, g),
                                  U32.add(src, U32.inc(i)))
              +src1 : U32 = U32.add(src, U32.from_nat(1n+k))
              +mv : EV.EV.Tr = EV.EV.vset(WC.cpyv(m, m, src, dn, k), cx, v)
              +hn31 : {U32.is_lt(n, 2147483648) == True{} : Bool} =
                GL.GL.lt31_of_lt30(n, hn30)
              +htot30 : {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool} =
                GL.GL.total_size_lt(c, g, hlay)
              +hwd : {Nat.is_le(U32.to_nat(G.off_wit(c, g)), U32.to_nat(dn))
                      == True{} : Bool} =
                WC.dst_le_wit(c, g, cur, GL.GL.off_wit_lt(c, g, hlay), hcur30)
              +hqw : {Nat.is_le(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
                                U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
                WC.qgen_size_le_wit(c, g, hlay)
              +hnp : {Nat.is_lt(N, FT.FT.pow2(d)) == True{} : Bool} =
                NatProof.Nat.is_le_lt_trans(N, Nat.add(U32.to_nat(dn), N), FT.FT.pow2(d),
                  FT.FT.nat_le_add_r(U32.to_nat(dn), N), pd1)
              +hkd : {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool} =
                NatProof.Nat.is_lt_le_trans(k, N, FT.FT.pow2(d), hkN,
                  NatProof.Nat.is_le_of_lt(N, FT.FT.pow2(d), hnp))
              +ek : {U32.to_nat(i) == k : Nat} =
                Equal.trans(Nat, U32.to_nat(i), U32.to_nat(U32.from_nat(k)), k,
                  Equal.cong(U32, Nat, x => U32.to_nat(x), i, U32.from_nat(k), ei),
                  FT.FT.u32_to_nat_from_nat(d, k, hlt, hkd))
              +eiK : {U32.to_nat(U32.inc(i)) == 1n+k : Nat} =
                Equal.trans(Nat, U32.to_nat(U32.inc(i)), Nat.add(1n, U32.to_nat(i)), 1n+k,
                  FT.FT.u32_inc_to_nat(31n, i, {==}, hzi),
                  Equal.cong(Nat, Nat, x => Nat.add(1n, x), U32.to_nat(i), k, ek))
              +ei2 : {U32.inc(i) == U32.from_nat(1n+k) : U32} =
                Equal.cong(U32, U32, x => U32.inc(x), i, U32.from_nat(k), ei)
              +hK : {Nat.is_le(1n+k, N) == True{} : Bool} =
                WTT.TW.succ_le_of_lt(k, N, hkN)
              +hKd : {Nat.is_lt(1n+k, FT.FT.pow2(d)) == True{} : Bool} =
                NatProof.Nat.is_le_lt_trans(1n+k, N, FT.FT.pow2(d), hK, hnp)
              +hxwit : {Nat.is_lt(U32.to_nat(src1), U32.to_nat(G.off_wit(c, g)))
                        == True{} : Bool} =
                WC.src_lt_wit(d, c, g, src, 1n+k, N, hlt, hsrc30, htot30, hwt, hKd, hK, hsq,
                  hqw)
              +ege : {A.ge01(U32.inc(i), n)
                      == FA.FA.b01(U32.is_ge(U32.inc(i), n)) : U32} =
                FA.FA.ge01_eq(U32.inc(i), n, hib, hn31)
              +ecx : {U32.add(dn, i) == U32.add(dn, U32.from_nat(k)) : U32} =
                Equal.cong(U32, U32, x => U32.add(dn, x), i, U32.from_nat(k), ei)
              +enw : {mv == WC.cpyv(m, m, src, dn, 1n+k) : EV.EV.Tr} =
                Equal.trans(EV.EV.Tr, mv,
                  EV.EV.vset(WC.cpyv(m, m, src, dn, k), U32.add(dn, U32.from_nat(k)), v),
                  WC.cpyv(m, m, src, dn, 1n+k),
                  Equal.cong(U32, EV.EV.Tr,
                    z => EV.EV.vset(WC.cpyv(m, m, src, dn, k), z, v), cx,
                    U32.add(dn, U32.from_nat(k)), ecx),
                  Equal.cong(U32, EV.EV.Tr,
                    z => EV.EV.vset(WC.cpyv(m, m, src, dn, k),
                      U32.add(dn, U32.from_nat(k)), z), v,
                    EV.EV.vget(m, U32.add(src, U32.from_nat(k))), evv))

              WTT.TW.set_use(
                q => Sigma<&1, &1, Array<U32>, r =>
                  WC.NG(f, A.sel(A.ge01(U32.inc(i), n), 3, 1), U32.inc(i), src,
                    WC.dst(c, g, cur), n, cur, hint, c, g, Array.get(U32, q, idxv), r, m)>,
                a2, cx, v, WC.cpyv(m, m, src, dn, k), evk,
                b3 => e3 => ev3 =>
                  WTT.TW.read_use(
                    q => Sigma<&1, &1, Array<U32>, r =>
                      WC.NG(f, A.sel(A.ge01(U32.inc(i), n), 3, 1), U32.inc(i), src,
                        WC.dst(c, g, cur), n, cur, hint, c, g, q, r, m)>,
                    b3, idxv, mv, ev3,
                    a3 => w => e6 => ev6 => ew =>
                      +ew0 : {w == EV.EV.vget(mv, idxv) : U32} = ew
                      +ev60 : {EV.EV.view(a3) == mv : EV.EV.Tr} = ev6
                      +eF : {b == False{} : Bool} = {==}
                      +ehge : {U32.is_ge(U32.inc(i), n) == False{} : Bool} =
                        Equal.trans(Bool, U32.is_ge(U32.inc(i), n), b, False{},
                          Equal.sym(Bool, b, U32.is_ge(U32.inc(i), n), eb), eF)
                      +ed0 : {A.ge01(U32.inc(i), n) == 0 : U32} =
                        Equal.trans(U32, A.ge01(U32.inc(i), n),
                          FA.FA.b01(U32.is_ge(U32.inc(i), n)), 0, ege,
                          Equal.cong(Bool, U32, x => FA.FA.b01(x), U32.is_ge(U32.inc(i), n),
                            False{}, ehge))
                      +ehlt : {U32.is_lt(U32.inc(i), n) == True{} : Bool} =
                        WTT.TW.u32_not_ge_lt(U32.inc(i), n, ehge)
                      +ehltN : {Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(n)) == True{} : Bool} =
                        Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(n)),
                          U32.is_lt(U32.inc(i), n), True{},
                          Equal.sym(Bool, U32.is_lt(U32.inc(i), n),
                            Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(n)),
                            FU.FU.u32_is_lt_nat(U32.inc(i), n)), ehlt)
                      +hk1N : {Nat.is_lt(1n+k, N) == True{} : Bool} =
                        Equal.trans(Bool, Nat.is_lt(1n+k, N),
                          Nat.is_lt(U32.to_nat(U32.inc(i)), N), True{},
                          Equal.cong(Nat, Bool, x => Nat.is_lt(x, N), 1n+k,
                            U32.to_nat(U32.inc(i)),
                            Equal.sym(Nat, U32.to_nat(U32.inc(i)), 1n+k, eiK)),
                          Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.inc(i)), N),
                            Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(n)), True{},
                            Equal.cong(Nat, Bool, y => Nat.is_lt(U32.to_nat(U32.inc(i)), y), N,
                              U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), N, hnN)), ehltN))
                      +esel : {A.sel(A.ge01(U32.inc(i), n), 3, 1) == 1 : U32} =
                        Equal.trans(U32, A.sel(A.ge01(U32.inc(i), n), 3, 1), A.sel(0, 3, 1), 1,
                          Equal.cong(U32, U32, x => A.sel(x, 3, 1), done, 0, ed0),
                          FA.FA.sel_false(3, 1))
                      +eph : {1 == A.sel(A.ge01(U32.inc(i), n), 3, 1) : U32} =
                        Equal.sym(U32, A.sel(A.ge01(U32.inc(i), n), 3, 1), 1, esel)
                      +eselidx : {idxv == U32.add(src, U32.inc(i)) : U32} =
                        Equal.trans(U32, idxv, A.sel(0, wr, U32.add(src, U32.inc(i))),
                          U32.add(src, U32.inc(i)),
                          Equal.cong(U32, U32, x => A.sel(x, wr, U32.add(src, U32.inc(i))), done, 0,
                            ed0),
                          FA.FA.sel_false(wr, U32.add(src, U32.inc(i))))
                      +eidx2 : {idxv == src1 : U32} =
                        Equal.trans(U32, idxv, U32.add(src, U32.inc(i)), src1, eselidx,
                          Equal.cong(U32, U32, x => U32.add(src, x), U32.inc(i),
                            U32.from_nat(1n+k), ei2))
                      +ewy : {w == EV.EV.vget(mv, src1) : U32} =
                        Equal.trans(U32, w, EV.EV.vget(mv, idxv), EV.EV.vget(mv, src1), ew0,
                          Equal.cong(U32, U32, y => EV.EV.vget(mv, y), idxv, src1, eidx2))
                      +emv1 : {EV.EV.vget(mv, src1) == EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), src1)
                              : U32} =
                        Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, src1), mv,
                          WC.cpyv(m, m, src, dn, 1n+k), enw)
                      +emv2 : {EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), src1)
                              == EV.EV.vget(m, src1) : U32} =
                        WC.cpyv_wit_le(d, c, g, m, m, src, dn, 1n+k, N, src1, hdm, hlt, hfit,
                          htot30, hdst30, hsrc30, pdN, psN, hK, hxwit, hwt, hwd)
                      +evv2 : {w == EV.EV.vget(m, src1) : U32} =
                        Equal.trans(U32, w, EV.EV.vget(mv, src1), EV.EV.vget(m, src1), ewy,
                          Equal.trans(U32, EV.EV.vget(mv, src1),
                            EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), src1), EV.EV.vget(m, src1),
                            emv1, emv2))
                      +hzi2 : {Arr.Arr.u32_zero_from(31n, U32.inc(i)) == True{} : Bool} =
                        WTT.TW.zf_of_lt(U32.inc(i), hib)
                      +hib2 : {U32.is_lt(U32.inc(U32.inc(i)), 2147483648) == True{} : Bool} =
                        WTT.TW.inc_lt31(U32.inc(i), n, hn31, hzi2, ehlt)
                      +evkn : {EV.EV.view(a3) == WC.cpyv(m, m, src, dn, 1n+k) : EV.EV.Tr} =
                        Equal.trans(EV.EV.Tr, EV.EV.view(a3), mv, WC.cpyv(m, m, src, dn, 1n+k),
                          ev60, enw)
                      +inv1 : WC.NInv(P1{}, U32.inc(i), src, n, cur, hint, c, g, 1n+k, N, m, a3, w) =
                        Arr.DPair{evkn, Arr.DPair{evv2, Arr.DPair{ei2,
                          Arr.DPair{hk1N, Arr.DPair{hzi2, hib2}}}}}
                      %eph : Sigma<&1, &1, Array<U32>, r =>
                        WC.NG(f, _, U32.inc(i), src, WC.dst(c, g, cur), n, cur, hint, c, g, (a3, w),
                          r, m)>
                      WC.nw_go(f, P1{}, U32.inc(i), src, n, cur, hint, c, g, 1n+k, N, d, m, hdm,
                        hlay, hlt, hfit, hsrc30, hn30, hnN, hcur30, hdst30, hwt, hwc, hwr0, hsq,
                        pdN, psN, a3, w, U32.is_ge(U32.inc(U32.inc(i)), n), {==}, inv1)))

# ---------------------------------------------------------------------------
# Phase 0: read the cursor, then start the copy at the cursor
# ---------------------------------------------------------------------------
#
# `W.wcopy` clears the result cell, reads the arena cursor and hands the pair to
# phase 0. When the cursor plus `n + 1` cells fit (`room = 1`) the run starts the
# copy at `off_wit + cur` in phase 1, so the phase, the destination and the
# cursor of the code are those of the loop `WC.nw_go`.

# The statement of the phase-0 step.
def WC.NFin(+f: Nat, +ph: U32, +src: U32, +room: U32, +dst: U32, +n: U32,
    +v: U32, +pv: U32, +hint: U32, +c: U32, +g: U32, -rp: Array<U32> & U32,
    r: Array<U32>, +m: EV.EV.Tr) -> Type:
  {r == W.wcp_go(f, ph, 0, src, dst, n, v, hint, c, g, rp) : Array<U32>}
  & WC.Sound<EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
      {EV.EV.view(r) == WC.nwv(m, src, c, g, n, hint, pv) : EV.EV.Tr}>

# The two reads of phase 0 and the fit at the cursor.
def WC.nw_p0(+f: Nat, +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32,
    +N: Nat, +v: U32, +d: Nat, +m: EV.EV.Tr, +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwc: {EV.EV.vget(m, W.wcurcell(c, g)) == v : U32},
    +hwr0: {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hroom: {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 0
             : U32},
    a0: Array<U32>, +ev0: {EV.EV.view(a0) == m : EV.EV.Tr}) ->
  Sigma<&1, &1, Array<U32>, r =>
    WC.NG(1n+f, 0, 0, src, WC.dst(c, g, v), n, v, hint, c, g,
      Array.get(U32, a0, W.wcurcell(c, g)), r, m)>:
  WTT.TW.read_use(
    q => Sigma<&1, &1, Array<U32>, r =>
      WC.NG(1n+f, 0, 0, src, WC.dst(c, g, v), n, v, hint, c, g, q, r, m)>,
    a0, W.wcurcell(c, g), m, ev0,
    a1 => +v1 => e1 => ev1 => ew1 =>
      +evv : {v1 == v : U32} =
        Equal.trans(U32, v1, EV.EV.vget(m, W.wcurcell(c, g)), v, ew1, hwc)
      +evvs : {v == v1 : U32} = Equal.sym(U32, v1, v, evv)
      +edv : {WC.dst(c, g, v) == WC.dst(c, g, v1) : U32} =
        Equal.sym(U32, WC.dst(c, g, v1), WC.dst(c, g, v),
          Equal.cong(U32, U32, x => WC.dst(c, g, x), v1, v, evv))
      +room : U32 = U32.sub(1, A.ge01(U32.add(U32.add(v1, n), 1),
        U32.inc(G.wit_size(c))))
      +hroom1 : {A.ge01(U32.add(U32.add(v1, n), 1), U32.inc(G.wit_size(c)))
                 == 0 : U32} =
        Equal.trans(U32,
          A.ge01(U32.add(U32.add(v1, n), 1), U32.inc(G.wit_size(c))),
          A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))), 0,
          Equal.cong(U32, U32,
            x => A.ge01(U32.add(U32.add(x, n), 1), U32.inc(G.wit_size(c))), v1,
            v, evv), hroom)
      +eroom : {room == 1 : U32} =
        Equal.trans(U32, room, U32.sub(1, 0), 1,
          Equal.cong(U32, U32, x => U32.sub(1, x),
            A.ge01(U32.add(U32.add(v1, n), 1), U32.inc(G.wit_size(c))), 0,
            hroom1), {==})
      +ephs : {1 == A.sel(room, 1, 2) : U32} =
        Equal.sym(U32, A.sel(room, 1, 2), 1,
          Equal.trans(U32, A.sel(room, 1, 2), A.sel(1, 1, 2), 1,
            Equal.cong(U32, U32, x => A.sel(x, 1, 2), room, 1, eroom),
            FA.FA.sel_true(1, 2)))
      +edst : {WC.dst(c, g, v1)
               == A.sel(room, U32.add(G.off_wit(c, g), v1), 0) : U32} =
        Equal.sym(U32, A.sel(room, U32.add(G.off_wit(c, g), v1), 0),
          WC.dst(c, g, v1),
          Equal.trans(U32, A.sel(room, U32.add(G.off_wit(c, g), v1), 0),
            A.sel(1, U32.add(G.off_wit(c, g), v1), 0), WC.dst(c, g, v1),
            Equal.cong(U32, U32,
              x => A.sel(x, U32.add(G.off_wit(c, g), v1), 0), room, 1, eroom),
            FA.FA.sel_true(U32.add(G.off_wit(c, g), v1), 0)))
      +eidx : {A.sel(room, src, 0) == src : U32} =
        Equal.trans(U32, A.sel(room, src, 0), A.sel(1, src, 0), src,
          Equal.cong(U32, U32, x => A.sel(x, src, 0), room, 1, eroom),
          FA.FA.sel_true(src, 0))
      WTT.TW.read_use(
        q => Sigma<&1, &1, Array<U32>, r =>
          WC.NFin(f, A.sel(room, 1, 2), src, room,
            A.sel(room, U32.add(G.off_wit(c, g), v1), 0), n, v1, v, hint, c, g,
            q, r, m)>,
        a1, A.sel(room, src, 0), m, ev1,
        a2 => +w => e2 => ev2 => ew2 =>
          %ephs : Sigma<&1, &1, Array<U32>, r =>
            WC.NFin(f, _, src, room,
              A.sel(room, U32.add(G.off_wit(c, g), v1), 0), n, v1, v, hint, c,
              g, (a2, w), r, m)>
          %edst : Sigma<&1, &1, Array<U32>, r =>
            WC.NFin(f, 1, src, room, _, n, v1, v, hint, c, g, (a2, w), r, m)>
          %edv : Sigma<&1, &1, Array<U32>, r =>
            WC.NFin(f, 1, src, room, _, n, v1, v, hint, c, g, (a2, w), r, m)>
          %evvs : Sigma<&1, &1, Array<U32>, r =>
            WC.NFin(f, 1, src, room, WC.dst(c, g, v), n, _, v, hint, c, g,
              (a2, w), r, m)>
          +eadd : {U32.add(src, U32.from_nat(0n)) == A.sel(room, src, 0)
                   : U32} =
            Equal.trans(U32, U32.add(src, U32.from_nat(0n)), src,
              A.sel(room, src, 0), WTT.TW.u32_add_zero_r(src),
              Equal.sym(U32, A.sel(room, src, 0), src, eidx))
          +evg : {EV.EV.vget(m, A.sel(room, src, 0))
                  == EV.EV.vget(m, U32.add(src, U32.from_nat(0n))) : U32} =
            Equal.cong(U32, U32, x => EV.EV.vget(m, x), A.sel(room, src, 0),
              U32.add(src, U32.from_nat(0n)),
              Equal.sym(U32, U32.add(src, U32.from_nat(0n)),
                A.sel(room, src, 0), eadd))
          +ewz : {w == EV.EV.vget(m, U32.add(src, U32.from_nat(0n))) : U32} =
            %evg : {w == _ : U32}
            ew2
          WC.nw_go(f, P1{}, 0, src, n, v, hint, c, g, 0n, N, d, m, hdm, hlay,
            hlt, hfit, hsrc30, hn30, hnN, hcur30, hdst30, hwt, hwc, hwr0, hsq,
            pdN, psN, a2, w, U32.is_ge(U32.inc(0), n), {==},
            Arr.DPair{ev2,
              Arr.DPair{ewz,
                Arr.DPair{{==},
                  Arr.DPair{hNpos,
                    Arr.DPair{{==}, {==}}}}}})))

# ---------------------------------------------------------------------------
# Reading a finished no-wrap copy
# ---------------------------------------------------------------------------
#
# The views `WC.nwv` writes the copy, then the cursor, the hint and the result.
# These lemmas read each of those cells back out of the finished view, and give
# the frame and the arena fit that posts 1 and 2 need.

def WC.nwv_depth(+d: Nat, +m: EV.EV.Tr, +src: U32, +c: U32, +g: U32,
    +n: U32, +hint: U32, +cur: U32, +hdm: EV.EV.TDepth(d, m)) ->
  EV.EV.TDepth(d, WC.nwv(m, src, c, g, n, hint, cur)):
  +dn : U32 = WC.dst(c, g, cur)
  +h1 : EV.EV.TDepth(d, WC.cpyv(m, m, src, dn, U32.to_nat(n))) =
    WC.cpyv_depth(d, m, m, src, dn, U32.to_nat(n), hdm)
  +h2 : EV.EV.TDepth(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1))) =
    EV.EV.tdepth_vset(d, WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1), h1)
  +h3 : EV.EV.TDepth(d, EV.EV.vset(EV.EV.vset(
      WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
      U32.add(U32.add(cur, n), 1)), U32.add(dn, n), hint)) =
    EV.EV.tdepth_vset(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), U32.add(dn, n), hint, h2)
  EV.EV.tdepth_vset(d, EV.EV.vset(EV.EV.vset(
      WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
      U32.add(U32.add(cur, n), 1)), U32.add(dn, n), hint),
    W.wrescell(c, g), U32.inc(cur), h3)

# A cell below the arena is below the destination plus any `n`.
def WC.below_wit_lt_dstn(+c: U32, +g: U32, +cur: U32, +n: U32, +u: U32,
    +hu: {Nat.is_lt(U32.to_nat(u), U32.to_nat(G.off_wit(c, g))) == True{}
         : Bool},
    +hwd: {Nat.is_le(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(WC.dst(c, g, cur))) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(u), U32.to_nat(U32.add(WC.dst(c, g, cur), n)))
   == True{} : Bool}:
  +e : {U32.to_nat(U32.add(WC.dst(c, g, cur), n))
        == Nat.add(U32.to_nat(WC.dst(c, g, cur)), U32.to_nat(n)) : Nat} =
    GL.GL.add_nat(WC.dst(c, g, cur), n, hdst30, hn30)
  +h1 : {Nat.is_lt(U32.to_nat(u), U32.to_nat(WC.dst(c, g, cur)))
         == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(u), U32.to_nat(G.off_wit(c, g)),
      U32.to_nat(WC.dst(c, g, cur)), hu, hwd)
  +h2 : {Nat.is_lt(U32.to_nat(u), Nat.add(U32.to_nat(WC.dst(c, g, cur)),
                                          U32.to_nat(n))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(u), U32.to_nat(WC.dst(c, g, cur)),
      Nat.add(U32.to_nat(WC.dst(c, g, cur)), U32.to_nat(n)), h1,
      FT.FT.nat_le_add_l(U32.to_nat(WC.dst(c, g, cur)), U32.to_nat(n)))
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(u), U32.to_nat(U32.add(WC.dst(c, g, cur), n))),
    Nat.is_lt(U32.to_nat(u), Nat.add(U32.to_nat(WC.dst(c, g, cur)),
                                     U32.to_nat(n))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(u), z),
      U32.to_nat(U32.add(WC.dst(c, g, cur), n)),
      Nat.add(U32.to_nat(WC.dst(c, g, cur)), U32.to_nat(n)), e),
    h2)

# A cell below the arena is below `dst + j` for every copied cell.
def WC.below_wit_lt_dstj(+c: U32, +g: U32, +cur: U32, +j: Nat, +u: U32,
    +hu: {Nat.is_lt(U32.to_nat(u), U32.to_nat(G.off_wit(c, g))) == True{}
         : Bool},
    +hwd: {Nat.is_le(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(WC.dst(c, g, cur))) == True{} : Bool},
    +he: {U32.to_nat(U32.add(WC.dst(c, g, cur), U32.from_nat(j)))
          == Nat.add(U32.to_nat(WC.dst(c, g, cur)), j) : Nat}) ->
  {Nat.is_lt(U32.to_nat(u),
             U32.to_nat(U32.add(WC.dst(c, g, cur), U32.from_nat(j))))
   == True{} : Bool}:
  +h1 : {Nat.is_lt(U32.to_nat(u), U32.to_nat(WC.dst(c, g, cur)))
         == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(u), U32.to_nat(G.off_wit(c, g)),
      U32.to_nat(WC.dst(c, g, cur)), hu, hwd)
  +h2 : {Nat.is_lt(U32.to_nat(u), Nat.add(U32.to_nat(WC.dst(c, g, cur)), j))
         == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(u), U32.to_nat(WC.dst(c, g, cur)),
      Nat.add(U32.to_nat(WC.dst(c, g, cur)), j), h1,
      FT.FT.nat_le_add_l(U32.to_nat(WC.dst(c, g, cur)), j))
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(u),
      U32.to_nat(U32.add(WC.dst(c, g, cur), U32.from_nat(j)))),
    Nat.is_lt(U32.to_nat(u), Nat.add(U32.to_nat(WC.dst(c, g, cur)), j)),
    True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(u), z),
      U32.to_nat(U32.add(WC.dst(c, g, cur), U32.from_nat(j))),
      Nat.add(U32.to_nat(WC.dst(c, g, cur)), j), he),
    h2)

# The `j`-th cell of the finished no-wrap copy holds its source cell.
def WC.nwv_cell(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +src: U32, +n: U32,
    +hint: U32, +cur: U32, +N: Nat, +j: Nat,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(WC.dst(c, g, cur))) == True{}
           : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hj: {Nat.is_lt(j, N) == True{} : Bool}) ->
  {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur),
              U32.add(WC.dst(c, g, cur), U32.from_nat(j)))
   == EV.EV.vget(m, U32.add(src, U32.from_nat(j))) : U32}:
  Arr.DPair{+pd1, +pd2} = pdN
  +dn : U32 = WC.dst(c, g, cur)
  +cell : U32 = U32.add(dn, U32.from_nat(j))
  +dsub : Arr.Arr.DPair<{Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool},
            Arr.Arr.DPair<{U32.is_lt(U32.from_nat(j), 1073741824) == True{}
                           : Bool},
              Arr.Arr.DPair<{U32.to_nat(U32.add(dn, U32.from_nat(j)))
                             == Nat.add(U32.to_nat(dn), j) : Nat},
                {Nat.is_lt(Nat.add(U32.to_nat(dn), j),
                           U32.to_nat(G.total_size(c, g))) == True{}
                 : Bool}>>> =
    WC.dcell(d, c, g, dn, j, N, hlt, hfit, pdN, hdst30, htot30, hj)
  +dhe : {U32.to_nat(cell) == Nat.add(U32.to_nat(dn), j) : Nat} =
    WC.dcell_he(d, c, g, dn, j, N, dsub)
  +dhT : {Nat.is_lt(Nat.add(U32.to_nat(dn), j),
                    U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    WC.dcell_hT(d, c, g, dn, j, N, dsub)
  +hwd : {Nat.is_le(U32.to_nat(G.off_wit(c, g)), U32.to_nat(dn))
          == True{} : Bool} =
    WC.dst_le_wit(c, g, cur, GL.GL.off_wit_lt(c, g, hlay), hcur30)
  +hqz : {Nat.is_lt(U32.to_nat(cell), U32.to_nat(G.total_size(c, g)))
          == True{} : Bool} =
    WC.lt_of_nat_eq(cell, Nat.add(U32.to_nat(dn), j),
      U32.to_nat(G.total_size(c, g)), dhe, dhT)
  +hzcell : {Arr.Arr.u32_zero_from(d, cell) == True{} : Bool} =
    WC.zf_of_total(d, c, g, cell, hfit, hqz)
  +hdn_n : {U32.to_nat(U32.add(dn, n)) == Nat.add(U32.to_nat(dn), N) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(dn, n)),
      Nat.add(U32.to_nat(dn), U32.to_nat(n)), Nat.add(U32.to_nat(dn), N),
      GL.GL.add_nat(dn, n, hdst30, hn30),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dn), z),
        U32.to_nat(n), N, eN))
  +ha : {Nat.is_lt(Nat.add(U32.to_nat(dn), N),
                   U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dn), N),
      Nat.add(Nat.add(U32.to_nat(dn), N), 1n),
      U32.to_nat(G.total_size(c, g)),
      WC.lt_add_one(Nat.add(U32.to_nat(dn), N)), pd2)
  +hdnn : {Nat.is_lt(U32.to_nat(U32.add(dn, n)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.add(dn, n)),
        U32.to_nat(G.total_size(c, g))),
      Nat.is_lt(Nat.add(U32.to_nat(dn), N),
        U32.to_nat(G.total_size(c, g))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(G.total_size(c, g))),
        U32.to_nat(U32.add(dn, n)), Nat.add(U32.to_nat(dn), N), hdn_n),
      ha)
  +hzdnn : {Arr.Arr.u32_zero_from(d, U32.add(dn, n)) == True{} : Bool} =
    WC.zf_of_total(d, c, g, U32.add(dn, n), hfit, hdnn)
  +hzc : {Arr.Arr.u32_zero_from(d, W.wcurcell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wcurcell(c, g), hfit, hwt, WC.wc_lt_wit(c, g, hlay))
  +hzr : {Arr.Arr.u32_zero_from(d, W.wrescell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wrescell(c, g), hfit, hwt, WC.wr_lt_wit(c, g, hlay))
  +hwccell : {Nat.is_lt(U32.to_nat(W.wcurcell(c, g)), U32.to_nat(cell))
              == True{} : Bool} =
    WC.below_wit_lt_dstj(c, g, cur, j, W.wcurcell(c, g),
      WC.wc_lt_wit(c, g, hlay), hwd, dhe)
  +hwrcell : {Nat.is_lt(U32.to_nat(W.wrescell(c, g)), U32.to_nat(cell))
              == True{} : Bool} =
    WC.below_wit_lt_dstj(c, g, cur, j, W.wrescell(c, g),
      WC.wr_lt_wit(c, g, hlay), hwd, dhe)
  +hc_ne : {U32.is_eq(W.wcurcell(c, g), cell) == False{} : Bool} =
    GL.GL.ne_idx(W.wcurcell(c, g), cell, hwccell)
  +hr_ne : {U32.is_eq(W.wrescell(c, g), cell) == False{} : Bool} =
    GL.GL.ne_idx(W.wrescell(c, g), cell, hwrcell)
  +hsj : {Nat.is_lt(Nat.add(U32.to_nat(dn), j), Nat.add(U32.to_nat(dn), N))
          == True{} : Bool} =
    FT.FT.nat_lt_add_l(j, N, U32.to_nat(dn), hj)
  +hsjn : {Nat.is_lt(Nat.add(U32.to_nat(dn), j), U32.to_nat(U32.add(dn, n)))
           == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(dn), j),
        U32.to_nat(U32.add(dn, n))),
      Nat.is_lt(Nat.add(U32.to_nat(dn), j), Nat.add(U32.to_nat(dn), N)),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(dn), j), z),
        U32.to_nat(U32.add(dn, n)), Nat.add(U32.to_nat(dn), N), hdn_n),
      hsj)
  +hcdnn : {Nat.is_lt(U32.to_nat(cell), U32.to_nat(U32.add(dn, n)))
            == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(cell), U32.to_nat(U32.add(dn, n))),
      Nat.is_lt(Nat.add(U32.to_nat(dn), j), U32.to_nat(U32.add(dn, n))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(U32.add(dn, n))),
        U32.to_nat(cell), Nat.add(U32.to_nat(dn), j), dhe),
      hsjn)
  +hdn_ne : {U32.is_eq(U32.add(dn, n), cell) == False{} : Bool} =
    GL.GL.ne_idx_sym(U32.add(dn, n), cell, hcdnn)
  +hdn0 : {U32.to_nat(cell) == Nat.add(U32.to_nat(dn), j) : Nat} = dhe
  +dcp : EV.EV.TDepth(d, WC.cpyv(m, m, src, dn, U32.to_nat(n))) =
    WC.cpyv_depth(d, m, m, src, dn, U32.to_nat(n), hdm)
  +h1 : EV.EV.TDepth(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1))) =
    EV.EV.tdepth_vset(d, WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1), dcp)
  +h2 : EV.EV.TDepth(d, EV.EV.vset(EV.EV.vset(
      WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
      U32.add(U32.add(cur, n), 1)), U32.add(dn, n), hint)) =
    EV.EV.tdepth_vset(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), U32.add(dn, n), hint, h1)
  +h3 : EV.EV.TDepth(d, WC.nwv(m, src, c, g, n, hint, cur)) =
    EV.EV.tdepth_vset(d, EV.EV.vset(EV.EV.vset(
      WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
      U32.add(U32.add(cur, n), 1)), U32.add(dn, n), hint),
      W.wrescell(c, g), U32.inc(cur), h2)
  +e1 : {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), cell)
         == EV.EV.vget(EV.EV.vset(EV.EV.vset(
              WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
              U32.add(U32.add(cur, n), 1)), U32.add(dn, n), hint), cell)
         : U32} =
    EV.EV.vget_vset_diff(d, EV.EV.vset(EV.EV.vset(
        WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
        U32.add(U32.add(cur, n), 1)), U32.add(dn, n), hint),
      W.wrescell(c, g), cell, U32.inc(cur), h2, hlt, hzr, hzcell, hr_ne)
  +e2 : {EV.EV.vget(EV.EV.vset(EV.EV.vset(
              WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
              U32.add(U32.add(cur, n), 1)), U32.add(dn, n), hint), cell)
         == EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
              W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), cell) : U32} =
    EV.EV.vget_vset_diff(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
        W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)),
      U32.add(dn, n), cell, hint, h1, hlt, hzdnn, hzcell, hdn_ne)
  +e3 : {EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
              W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), cell)
         == EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), cell) : U32} =
    EV.EV.vget_vset_diff(d, WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), cell, U32.add(U32.add(cur, n), 1), dcp, hlt, hzc,
      hzcell, hc_ne)
  +ecp : {EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), cell)
          == EV.EV.vget(WC.cpyv(m, m, src, dn, N), cell) : U32} =
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, cell),
      WC.cpyv(m, m, src, dn, U32.to_nat(n)), WC.cpyv(m, m, src, dn, N),
      Equal.cong(Nat, EV.EV.Tr, x => WC.cpyv(m, m, src, dn, x),
        U32.to_nat(n), N, eN))
  +esrc : {EV.EV.vget(WC.cpyv(m, m, src, dn, N), cell)
           == EV.EV.vget(m, U32.add(src, U32.from_nat(j))) : U32} =
    WC.cpyv_true(d, c, g, m, m, src, dn, N, j, hdm, hlt, hfit, htot30, hdst30,
      hsrc30, hsd, pdN, psN, hj)
  Equal.trans(U32, EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), cell),
    EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), cell),
    EV.EV.vget(m, U32.add(src, U32.from_nat(j))),
    Equal.trans(U32, EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), cell),
      EV.EV.vget(EV.EV.vset(EV.EV.vset(
          WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
          U32.add(U32.add(cur, n), 1)), U32.add(dn, n), hint), cell),
      EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), cell),
      e1, Equal.trans(U32, EV.EV.vget(EV.EV.vset(EV.EV.vset(
            WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
            U32.add(U32.add(cur, n), 1)), U32.add(dn, n), hint), cell),
        EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
          W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), cell),
        EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), cell), e2, e3)),
    Equal.trans(U32, EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), cell),
      EV.EV.vget(WC.cpyv(m, m, src, dn, N), cell),
      EV.EV.vget(m, U32.add(src, U32.from_nat(j))), ecp, esrc))

# Symmetry of `is_eq` at the `False` end.
def WC.neq_sym(+a: U32, +b: U32,
    +h: {U32.is_eq(a, b) == False{} : Bool}) ->
  {U32.is_eq(b, a) == False{} : Bool}:
  WC.bool_elim({U32.is_eq(b, a) == False{} : Bool}, U32.is_eq(b, a),
    ht => Empty.absurd({U32.is_eq(b, a) == False{} : Bool},
      Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, U32.is_eq(a, b),
        True{}, Equal.sym(Bool, U32.is_eq(a, b), False{}, h),
        Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(b, b), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, b), a, b,
            Equal.sym(U32, b, a, Arr.Arr.u32_is_eq_true(b, a, ht))),
          Arr.Arr.u32_is_eq_refl(b))))),
    hf => hf)

# `wrescell` and `wcurcell` are the other way round.
def WC.wr_ne_wc(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_eq(W.wrescell(c, g), W.wcurcell(c, g)) == False{} : Bool}:
  GL.GL.ne_idx_sym(W.wrescell(c, g), W.wcurcell(c, g),
    WC.qgen_cell_lt(c, g, 614, 615, h, {==}, {==}, {==}))

# A cell below the arena is not the destination plus `n`.
def WC.below_wit_ne_dstn(+c: U32, +g: U32, +cur: U32, +n: U32, +u: U32,
    +hu: {Nat.is_lt(U32.to_nat(u), U32.to_nat(G.off_wit(c, g))) == True{}
         : Bool},
    +hwd: {Nat.is_le(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(WC.dst(c, g, cur))) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool}) ->
  {U32.is_eq(u, U32.add(WC.dst(c, g, cur), n)) == False{} : Bool}:
  GL.GL.ne_idx(u, U32.add(WC.dst(c, g, cur), n),
    WC.below_wit_lt_dstn(c, g, cur, n, u, hu, hwd, hn30, hdst30))

# The hint cell of the finished view holds the hint.
def WC.nwv_hint(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +src: U32, +n: U32,
    +hint: U32, +cur: U32, +N: Nat,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +eN: {U32.to_nat(n) == N : Nat}) ->
  {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur),
              U32.add(WC.dst(c, g, cur), n)) == hint : U32}:
  Arr.DPair{+pd1, +pd2} = pdN
  +dn : U32 = WC.dst(c, g, cur)
  +dnn : U32 = U32.add(dn, n)
  +hwd : {Nat.is_le(U32.to_nat(G.off_wit(c, g)), U32.to_nat(dn))
          == True{} : Bool} =
    WC.dst_le_wit(c, g, cur, GL.GL.off_wit_lt(c, g, hlay), hcur30)
  +hwr : {Nat.is_lt(U32.to_nat(W.wrescell(c, g)), U32.to_nat(G.off_wit(c, g)))
          == True{} : Bool} =
    WC.wr_lt_wit(c, g, hlay)
  +hzr : {Arr.Arr.u32_zero_from(d, W.wrescell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wrescell(c, g), hfit, hwt, hwr)
  +hdn_n : {U32.to_nat(dnn) == Nat.add(U32.to_nat(dn), N) : Nat} =
    Equal.trans(Nat, U32.to_nat(dnn),
      Nat.add(U32.to_nat(dn), U32.to_nat(n)), Nat.add(U32.to_nat(dn), N),
      GL.GL.add_nat(dn, n, hdst30, hn30),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dn), z),
        U32.to_nat(n), N, eN))
  +ha : {Nat.is_lt(Nat.add(U32.to_nat(dn), N),
                   U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dn), N),
      Nat.add(Nat.add(U32.to_nat(dn), N), 1n),
      U32.to_nat(G.total_size(c, g)),
      WC.lt_add_one(Nat.add(U32.to_nat(dn), N)), pd2)
  +hdnn : {Nat.is_lt(U32.to_nat(dnn),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(dnn),
        U32.to_nat(G.total_size(c, g))),
      Nat.is_lt(Nat.add(U32.to_nat(dn), N),
        U32.to_nat(G.total_size(c, g))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(G.total_size(c, g))),
        U32.to_nat(dnn), Nat.add(U32.to_nat(dn), N), hdn_n),
      ha)
  +hzdnn : {Arr.Arr.u32_zero_from(d, dnn) == True{} : Bool} =
    WC.zf_of_total(d, c, g, dnn, hfit, hdnn)
  +hwrne : {U32.is_eq(W.wrescell(c, g), dnn) == False{} : Bool} =
    WC.below_wit_ne_dstn(c, g, cur, n, W.wrescell(c, g), hwr, hwd, hn30, hdst30)
  +dcp : EV.EV.TDepth(d, WC.cpyv(m, m, src, dn, U32.to_nat(n))) =
    WC.cpyv_depth(d, m, m, src, dn, U32.to_nat(n), hdm)
  +h1 : EV.EV.TDepth(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1))) =
    EV.EV.tdepth_vset(d, WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1), dcp)
  +h2 : EV.EV.TDepth(d, EV.EV.vset(EV.EV.vset(
      WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
      U32.add(U32.add(cur, n), 1)), dnn, hint)) =
    EV.EV.tdepth_vset(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), dnn, hint, h1)
  +e1 : {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), dnn)
         == EV.EV.vget(EV.EV.vset(EV.EV.vset(
              WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
              U32.add(U32.add(cur, n), 1)), dnn, hint), dnn) : U32} =
    EV.EV.vget_vset_diff(d, EV.EV.vset(EV.EV.vset(
        WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
        U32.add(U32.add(cur, n), 1)), dnn, hint),
      W.wrescell(c, g), dnn, U32.inc(cur), h2, hlt, hzr, hzdnn, hwrne)
  +e2 : {EV.EV.vget(EV.EV.vset(EV.EV.vset(
              WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
              U32.add(U32.add(cur, n), 1)), dnn, hint), dnn) == hint : U32} =
    EV.EV.vget_vset_same(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), dnn, hint, h1)
  Equal.trans(U32, EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), dnn),
    EV.EV.vget(EV.EV.vset(EV.EV.vset(
        WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
        U32.add(U32.add(cur, n), 1)), dnn, hint), dnn), hint, e1, e2)

# The cursor cell of the finished view holds `cur + n + 1`.
def WC.nwv_cur(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +src: U32, +n: U32,
    +hint: U32, +cur: U32, +N: Nat,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +eN: {U32.to_nat(n) == N : Nat}) ->
  {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), W.wcurcell(c, g))
   == U32.add(U32.add(cur, n), 1) : U32}:
  Arr.DPair{+pd1, +pd2} = pdN
  +dn : U32 = WC.dst(c, g, cur)
  +dnn : U32 = U32.add(dn, n)
  +hwd : {Nat.is_le(U32.to_nat(G.off_wit(c, g)), U32.to_nat(dn))
          == True{} : Bool} =
    WC.dst_le_wit(c, g, cur, GL.GL.off_wit_lt(c, g, hlay), hcur30)
  +hzwc : {Nat.is_lt(U32.to_nat(W.wcurcell(c, g)),
                     U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
    WC.wc_lt_wit(c, g, hlay)
  +hzc : {Arr.Arr.u32_zero_from(d, W.wcurcell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wcurcell(c, g), hfit, hwt, hzwc)
  +hzr : {Arr.Arr.u32_zero_from(d, W.wrescell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wrescell(c, g), hfit, hwt, WC.wr_lt_wit(c, g, hlay))
  +hwrne : {U32.is_eq(W.wrescell(c, g), W.wcurcell(c, g)) == False{} : Bool} =
    WC.wr_ne_wc(c, g, hlay)
  +hdnn_ne : {U32.is_eq(dnn, W.wcurcell(c, g)) == False{} : Bool} =
    GL.GL.ne_idx_sym(dnn, W.wcurcell(c, g),
      WC.below_wit_lt_dstn(c, g, cur, n, W.wcurcell(c, g), hzwc, hwd, hn30,
        hdst30))
  +hdn_n : {U32.to_nat(dnn) == Nat.add(U32.to_nat(dn), N) : Nat} =
    Equal.trans(Nat, U32.to_nat(dnn),
      Nat.add(U32.to_nat(dn), U32.to_nat(n)), Nat.add(U32.to_nat(dn), N),
      GL.GL.add_nat(dn, n, hdst30, hn30),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dn), z),
        U32.to_nat(n), N, eN))
  +ha : {Nat.is_lt(Nat.add(U32.to_nat(dn), N),
                   U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dn), N),
      Nat.add(Nat.add(U32.to_nat(dn), N), 1n),
      U32.to_nat(G.total_size(c, g)),
      WC.lt_add_one(Nat.add(U32.to_nat(dn), N)), pd2)
  +hdnn : {Nat.is_lt(U32.to_nat(dnn),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(dnn),
        U32.to_nat(G.total_size(c, g))),
      Nat.is_lt(Nat.add(U32.to_nat(dn), N),
        U32.to_nat(G.total_size(c, g))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(G.total_size(c, g))),
        U32.to_nat(dnn), Nat.add(U32.to_nat(dn), N), hdn_n),
      ha)
  +hzdnn : {Arr.Arr.u32_zero_from(d, dnn) == True{} : Bool} =
    WC.zf_of_total(d, c, g, dnn, hfit, hdnn)
  +dcp : EV.EV.TDepth(d, WC.cpyv(m, m, src, dn, U32.to_nat(n))) =
    WC.cpyv_depth(d, m, m, src, dn, U32.to_nat(n), hdm)
  +h1 : EV.EV.TDepth(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1))) =
    EV.EV.tdepth_vset(d, WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1), dcp)
  +h2 : EV.EV.TDepth(d, EV.EV.vset(EV.EV.vset(
      WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
      U32.add(U32.add(cur, n), 1)), dnn, hint)) =
    EV.EV.tdepth_vset(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), dnn, hint, h1)
  +e1 : {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), W.wcurcell(c, g))
         == EV.EV.vget(EV.EV.vset(EV.EV.vset(
              WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
              U32.add(U32.add(cur, n), 1)), dnn, hint),
              W.wcurcell(c, g)) : U32} =
    EV.EV.vget_vset_diff(d, EV.EV.vset(EV.EV.vset(
        WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
        U32.add(U32.add(cur, n), 1)), dnn, hint),
      W.wrescell(c, g), W.wcurcell(c, g), U32.inc(cur), h2, hlt, hzr, hzc,
      hwrne)
  +e2 : {EV.EV.vget(EV.EV.vset(EV.EV.vset(
              WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
              U32.add(U32.add(cur, n), 1)), dnn, hint), W.wcurcell(c, g))
         == EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
              W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)),
              W.wcurcell(c, g)) : U32} =
    EV.EV.vget_vset_diff(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
        W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)),
      dnn, W.wcurcell(c, g), hint, h1, hlt, hzdnn, hzc, hdnn_ne)
  +e3 : {EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
              W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)),
              W.wcurcell(c, g)) == U32.add(U32.add(cur, n), 1) : U32} =
    EV.EV.vget_vset_same(d, WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1), dcp)
  Equal.trans(U32, EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur),
      W.wcurcell(c, g)),
    EV.EV.vget(EV.EV.vset(EV.EV.vset(
        WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
        U32.add(U32.add(cur, n), 1)), dnn, hint), W.wcurcell(c, g)),
    U32.add(U32.add(cur, n), 1),
    e1, Equal.trans(U32, EV.EV.vget(EV.EV.vset(EV.EV.vset(
          WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
          U32.add(U32.add(cur, n), 1)), dnn, hint), W.wcurcell(c, g)),
      EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
        W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), W.wcurcell(c, g)),
      U32.add(U32.add(cur, n), 1), e2, e3))

# The copy fits in the arena, as a Nat inequality.
def WC.nwv_fit(+c: U32, +g: U32, +cur: U32, +N: Nat,
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +pd2: {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                    U32.to_nat(G.total_size(c, g))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
             Nat.add(U32.to_nat(G.off_wit(c, g)),
                    U32.to_nat(G.wit_size(c)))) == True{} : Bool}:
  NatProof.Nat.is_le_eq_r(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
    U32.to_nat(G.total_size(c, g)),
    Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c))),
    GL.GL.off_wit_nat(c, g, hlay), pd2)

# The finished no-wrap copy leaves every cell below the arena alone.
def WC.nwv_below_wit(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +cur: U32, +N: Nat, +x: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(WC.dst(c, g, cur))) == True{}
           : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hxwit: {Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_wit(c, g)))
             == True{} : Bool},
    +hneqc: {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool},
    +hneqr: {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool}) ->
  {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x) == EV.EV.vget(m, x)
   : U32}:
  Arr.DPair{+pd1, +pd2} = pdN
  +dn : U32 = WC.dst(c, g, cur)
  +dnn : U32 = U32.add(dn, n)
  +hwd : {Nat.is_le(U32.to_nat(G.off_wit(c, g)), U32.to_nat(dn))
          == True{} : Bool} =
    WC.dst_le_wit(c, g, cur, GL.GL.off_wit_lt(c, g, hlay), hcur30)
  +hzx : {Arr.Arr.u32_zero_from(d, x) == True{} : Bool} =
    WC.zf_wit(d, c, g, x, hfit, hwt, hxwit)
  +hzc : {Arr.Arr.u32_zero_from(d, W.wcurcell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wcurcell(c, g), hfit, hwt, WC.wc_lt_wit(c, g, hlay))
  +hzr : {Arr.Arr.u32_zero_from(d, W.wrescell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wrescell(c, g), hfit, hwt, WC.wr_lt_wit(c, g, hlay))
  +hdn_n : {U32.to_nat(dnn) == Nat.add(U32.to_nat(dn), N) : Nat} =
    Equal.trans(Nat, U32.to_nat(dnn),
      Nat.add(U32.to_nat(dn), U32.to_nat(n)), Nat.add(U32.to_nat(dn), N),
      GL.GL.add_nat(dn, n, hdst30, hn30),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dn), z),
        U32.to_nat(n), N, eN))
  +ha : {Nat.is_lt(Nat.add(U32.to_nat(dn), N),
                   U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dn), N),
      Nat.add(Nat.add(U32.to_nat(dn), N), 1n),
      U32.to_nat(G.total_size(c, g)),
      WC.lt_add_one(Nat.add(U32.to_nat(dn), N)), pd2)
  +hdnn : {Nat.is_lt(U32.to_nat(dnn),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(dnn),
        U32.to_nat(G.total_size(c, g))),
      Nat.is_lt(Nat.add(U32.to_nat(dn), N),
        U32.to_nat(G.total_size(c, g))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(G.total_size(c, g))),
        U32.to_nat(dnn), Nat.add(U32.to_nat(dn), N), hdn_n),
      ha)
  +hzdnn : {Arr.Arr.u32_zero_from(d, dnn) == True{} : Bool} =
    WC.zf_of_total(d, c, g, dnn, hfit, hdnn)
  +hdnn_ne : {U32.is_eq(dnn, x) == False{} : Bool} =
    GL.GL.ne_idx_sym(dnn, x,
      WC.below_wit_lt_dstn(c, g, cur, n, x, hxwit, hwd, hn30, hdst30))
  +hc_ne : {U32.is_eq(W.wcurcell(c, g), x) == False{} : Bool} =
    WC.neq_sym(x, W.wcurcell(c, g), hneqc)
  +hr_ne : {U32.is_eq(W.wrescell(c, g), x) == False{} : Bool} =
    WC.neq_sym(x, W.wrescell(c, g), hneqr)
  +ecp : {EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x)
          == EV.EV.vget(WC.cpyv(m, m, src, dn, N), x) : U32} =
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x),
      WC.cpyv(m, m, src, dn, U32.to_nat(n)), WC.cpyv(m, m, src, dn, N),
      Equal.cong(Nat, EV.EV.Tr, v => WC.cpyv(m, m, src, dn, v),
        U32.to_nat(n), N, eN))
  +ecpyv : {EV.EV.vget(WC.cpyv(m, m, src, dn, N), x) == EV.EV.vget(m, x)
            : U32} =
    WC.cpyv_wit(d, c, g, m, m, src, dn, N, x, hdm, hlt, hfit, htot30, hdst30,
      hsrc30, pdN, psN, hxwit, hwt, hwd)
  +dcp : EV.EV.TDepth(d, WC.cpyv(m, m, src, dn, U32.to_nat(n))) =
    WC.cpyv_depth(d, m, m, src, dn, U32.to_nat(n), hdm)
  +h1 : EV.EV.TDepth(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1))) =
    EV.EV.tdepth_vset(d, WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1), dcp)
  +h2 : EV.EV.TDepth(d, EV.EV.vset(EV.EV.vset(
      WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
      U32.add(U32.add(cur, n), 1)), dnn, hint)) =
    EV.EV.tdepth_vset(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), dnn, hint, h1)
  +e1 : {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x)
         == EV.EV.vget(EV.EV.vset(EV.EV.vset(
              WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
              U32.add(U32.add(cur, n), 1)), dnn, hint), x) : U32} =
    EV.EV.vget_vset_diff(d, EV.EV.vset(EV.EV.vset(
        WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
        U32.add(U32.add(cur, n), 1)), dnn, hint),
      W.wrescell(c, g), x, U32.inc(cur), h2, hlt, hzr, hzx, hr_ne)
  +e2 : {EV.EV.vget(EV.EV.vset(EV.EV.vset(
              WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
              U32.add(U32.add(cur, n), 1)), dnn, hint), x)
         == EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
              W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), x) : U32} =
    EV.EV.vget_vset_diff(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
        W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)),
      dnn, x, hint, h1, hlt, hzdnn, hzx, hdnn_ne)
  +e3 : {EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
              W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), x)
         == EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x) : U32} =
    EV.EV.vget_vset_diff(d, WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), x, U32.add(U32.add(cur, n), 1), dcp, hlt, hzc, hzx,
      hc_ne)
  Equal.trans(U32, EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x),
    EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x), EV.EV.vget(m, x),
    Equal.trans(U32, EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x),
      EV.EV.vget(EV.EV.vset(EV.EV.vset(
          WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
          U32.add(U32.add(cur, n), 1)), dnn, hint), x),
      EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x),
      e1, Equal.trans(U32, EV.EV.vget(EV.EV.vset(EV.EV.vset(
            WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
            U32.add(U32.add(cur, n), 1)), dnn, hint), x),
        EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
          W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), x),
        EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x), e2, e3)),
    Equal.trans(U32, EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x),
      EV.EV.vget(WC.cpyv(m, m, src, dn, N), x), EV.EV.vget(m, x), ecp, ecpyv))

# The finished no-wrap copy leaves every cell below its destination alone, not
# only those below the arena.
def WC.nwv_below_dst(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +cur: U32, +N: Nat, +x: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hxlt: {Nat.is_lt(U32.to_nat(x), U32.to_nat(WC.dst(c, g, cur))) == True{}
            : Bool},
    +hneqc: {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool},
    +hneqr: {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool}) ->
  {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x) == EV.EV.vget(m, x)
   : U32}:
  Arr.DPair{+pd1, +pd2} = pdN
  +dn : U32 = WC.dst(c, g, cur)
  +dnn : U32 = U32.add(dn, n)
  +hdstlt : {Nat.is_lt(U32.to_nat(dn),
                       U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(dn),
      Nat.add(Nat.add(U32.to_nat(dn), N), 1n),
      U32.to_nat(G.total_size(c, g)),
      NatProof.Nat.is_le_lt_trans(U32.to_nat(dn), Nat.add(U32.to_nat(dn), N),
        Nat.add(Nat.add(U32.to_nat(dn), N), 1n),
        FT.FT.nat_le_add_l(U32.to_nat(dn), N),
        WC.lt_add_one(Nat.add(U32.to_nat(dn), N))),
      pd2)
  +hxT : {Nat.is_lt(U32.to_nat(x),
                    U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(x), U32.to_nat(dn),
      U32.to_nat(G.total_size(c, g)), hxlt,
      NatProof.Nat.is_le_of_lt(U32.to_nat(dn),
        U32.to_nat(G.total_size(c, g)), hdstlt))
  +hzx : {Arr.Arr.u32_zero_from(d, x) == True{} : Bool} =
    WC.zf_of_total(d, c, g, x, hfit, hxT)
  +hzc : {Arr.Arr.u32_zero_from(d, W.wcurcell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wcurcell(c, g), hfit, hwt, WC.wc_lt_wit(c, g, hlay))
  +hzr : {Arr.Arr.u32_zero_from(d, W.wrescell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wrescell(c, g), hfit, hwt, WC.wr_lt_wit(c, g, hlay))
  +hdn_n : {U32.to_nat(dnn) == Nat.add(U32.to_nat(dn), N) : Nat} =
    Equal.trans(Nat, U32.to_nat(dnn),
      Nat.add(U32.to_nat(dn), U32.to_nat(n)), Nat.add(U32.to_nat(dn), N),
      GL.GL.add_nat(dn, n, hdst30, hn30),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dn), z),
        U32.to_nat(n), N, eN))
  +ha : {Nat.is_lt(Nat.add(U32.to_nat(dn), N),
                   U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dn), N),
      Nat.add(Nat.add(U32.to_nat(dn), N), 1n),
      U32.to_nat(G.total_size(c, g)),
      WC.lt_add_one(Nat.add(U32.to_nat(dn), N)), pd2)
  +hdnn : {Nat.is_lt(U32.to_nat(dnn),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(dnn),
        U32.to_nat(G.total_size(c, g))),
      Nat.is_lt(Nat.add(U32.to_nat(dn), N),
        U32.to_nat(G.total_size(c, g))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(G.total_size(c, g))),
        U32.to_nat(dnn), Nat.add(U32.to_nat(dn), N), hdn_n),
      ha)
  +hzdnn : {Arr.Arr.u32_zero_from(d, dnn) == True{} : Bool} =
    WC.zf_of_total(d, c, g, dnn, hfit, hdnn)
  +hxd : {Nat.is_lt(U32.to_nat(x), Nat.add(U32.to_nat(dn), N)) == True{}
          : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(x), U32.to_nat(dn),
      Nat.add(U32.to_nat(dn), N), hxlt,
      FT.FT.nat_le_add_l(U32.to_nat(dn), N))
  +hxdnn : {Nat.is_lt(U32.to_nat(x), U32.to_nat(dnn)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(dnn)),
      Nat.is_lt(U32.to_nat(x), Nat.add(U32.to_nat(dn), N)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z),
        U32.to_nat(dnn), Nat.add(U32.to_nat(dn), N), hdn_n), hxd)
  +hdnn_ne : {U32.is_eq(dnn, x) == False{} : Bool} =
    GL.GL.ne_idx_sym(dnn, x, hxdnn)
  +hc_ne : {U32.is_eq(W.wcurcell(c, g), x) == False{} : Bool} =
    WC.neq_sym(x, W.wcurcell(c, g), hneqc)
  +hr_ne : {U32.is_eq(W.wrescell(c, g), x) == False{} : Bool} =
    WC.neq_sym(x, W.wrescell(c, g), hneqr)
  +ecp : {EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x)
          == EV.EV.vget(WC.cpyv(m, m, src, dn, N), x) : U32} =
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x),
      WC.cpyv(m, m, src, dn, U32.to_nat(n)), WC.cpyv(m, m, src, dn, N),
      Equal.cong(Nat, EV.EV.Tr, v => WC.cpyv(m, m, src, dn, v),
        U32.to_nat(n), N, eN))
  +hout : {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(dn)),
                   Nat.is_le(Nat.add(U32.to_nat(dn), N),
                     U32.to_nat(x))) == True{} : Bool} =
    WC.or_l(Nat.is_lt(U32.to_nat(x), U32.to_nat(dn)),
      Nat.is_le(Nat.add(U32.to_nat(dn), N), U32.to_nat(x)), hxlt)
  +ecpyv : {EV.EV.vget(WC.cpyv(m, m, src, dn, N), x) == EV.EV.vget(m, x)
            : U32} =
    WC.cpyv_frame(d, c, g, m, m, src, dn, N, x, hdm, hlt, hfit, htot30,
      hdst30, hsrc30, pdN, psN, hzx, hout)
  +dcp : EV.EV.TDepth(d, WC.cpyv(m, m, src, dn, U32.to_nat(n))) =
    WC.cpyv_depth(d, m, m, src, dn, U32.to_nat(n), hdm)
  +h1 : EV.EV.TDepth(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1))) =
    EV.EV.tdepth_vset(d, WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1), dcp)
  +h2 : EV.EV.TDepth(d, EV.EV.vset(EV.EV.vset(
      WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
      U32.add(U32.add(cur, n), 1)), dnn, hint)) =
    EV.EV.tdepth_vset(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), dnn, hint, h1)
  +e1 : {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x)
         == EV.EV.vget(EV.EV.vset(EV.EV.vset(
              WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
              U32.add(U32.add(cur, n), 1)), dnn, hint), x) : U32} =
    EV.EV.vget_vset_diff(d, EV.EV.vset(EV.EV.vset(
        WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
        U32.add(U32.add(cur, n), 1)), dnn, hint),
      W.wrescell(c, g), x, U32.inc(cur), h2, hlt, hzr, hzx, hr_ne)
  +e2 : {EV.EV.vget(EV.EV.vset(EV.EV.vset(
              WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
              U32.add(U32.add(cur, n), 1)), dnn, hint), x)
         == EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
              W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), x) : U32} =
    EV.EV.vget_vset_diff(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
        W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)),
      dnn, x, hint, h1, hlt, hzdnn, hzx, hdnn_ne)
  +e3 : {EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
              W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), x)
         == EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x) : U32} =
    EV.EV.vget_vset_diff(d, WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), x, U32.add(U32.add(cur, n), 1), dcp, hlt, hzc, hzx,
      hc_ne)
  Equal.trans(U32, EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x),
    EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x), EV.EV.vget(m, x),
    Equal.trans(U32, EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x),
      EV.EV.vget(EV.EV.vset(EV.EV.vset(
          WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
          U32.add(U32.add(cur, n), 1)), dnn, hint), x),
      EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x),
      e1, Equal.trans(U32, EV.EV.vget(EV.EV.vset(EV.EV.vset(
            WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
            U32.add(U32.add(cur, n), 1)), dnn, hint), x),
        EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
          W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), x),
        EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x), e2, e3)),
    Equal.trans(U32, EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x),
      EV.EV.vget(WC.cpyv(m, m, src, dn, N), x), EV.EV.vget(m, x), ecp, ecpyv))

# The finished no-wrap copy leaves every cell at or above the arena alone.
def WC.nwv_above_total(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +cur: U32, +N: Nat, +x: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(WC.dst(c, g, cur))) == True{}
           : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hx: {Nat.is_le(U32.to_nat(G.total_size(c, g)), U32.to_nat(x)) == True{}
          : Bool},
    +hxpow: {Nat.is_lt(U32.to_nat(x), FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x) == EV.EV.vget(m, x)
   : U32}:
  Arr.DPair{+pd1, +pd2} = pdN
  +dn : U32 = WC.dst(c, g, cur)
  +dnn : U32 = U32.add(dn, n)
  +hwd : {Nat.is_le(U32.to_nat(G.off_wit(c, g)), U32.to_nat(dn))
          == True{} : Bool} =
    WC.dst_le_wit(c, g, cur, GL.GL.off_wit_lt(c, g, hlay), hcur30)
  +hzx : {Arr.Arr.u32_zero_from(d, x) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d, x, hxpow)
  +hzc : {Arr.Arr.u32_zero_from(d, W.wcurcell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wcurcell(c, g), hfit, hwt, WC.wc_lt_wit(c, g, hlay))
  +hzr : {Arr.Arr.u32_zero_from(d, W.wrescell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wrescell(c, g), hfit, hwt, WC.wr_lt_wit(c, g, hlay))
  +hdn_n : {U32.to_nat(dnn) == Nat.add(U32.to_nat(dn), N) : Nat} =
    Equal.trans(Nat, U32.to_nat(dnn),
      Nat.add(U32.to_nat(dn), U32.to_nat(n)), Nat.add(U32.to_nat(dn), N),
      GL.GL.add_nat(dn, n, hdst30, hn30),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dn), z),
        U32.to_nat(n), N, eN))
  +ha : {Nat.is_lt(Nat.add(U32.to_nat(dn), N),
                   U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dn), N),
      Nat.add(Nat.add(U32.to_nat(dn), N), 1n),
      U32.to_nat(G.total_size(c, g)),
      WC.lt_add_one(Nat.add(U32.to_nat(dn), N)), pd2)
  +hdnn : {Nat.is_lt(U32.to_nat(dnn),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(dnn),
        U32.to_nat(G.total_size(c, g))),
      Nat.is_lt(Nat.add(U32.to_nat(dn), N),
        U32.to_nat(G.total_size(c, g))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(G.total_size(c, g))),
        U32.to_nat(dnn), Nat.add(U32.to_nat(dn), N), hdn_n),
      ha)
  +hzdnn : {Arr.Arr.u32_zero_from(d, dnn) == True{} : Bool} =
    WC.zf_of_total(d, c, g, dnn, hfit, hdnn)
  +hdn_le_x : {Nat.is_le(Nat.add(U32.to_nat(dn), N), U32.to_nat(x))
               == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(dn), N),
      Nat.add(Nat.add(U32.to_nat(dn), N), 1n), U32.to_nat(x),
      NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(dn), N),
        Nat.add(Nat.add(U32.to_nat(dn), N), 1n),
        WC.lt_add_one(Nat.add(U32.to_nat(dn), N))),
      NatProof.Nat.is_le_trans(Nat.add(Nat.add(U32.to_nat(dn), N), 1n),
        U32.to_nat(G.total_size(c, g)), U32.to_nat(x), pd2, hx))
  +hout : {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(dn)),
                   Nat.is_le(Nat.add(U32.to_nat(dn), N), U32.to_nat(x)))
           == True{} : Bool} =
    WC.or_r(Nat.is_lt(U32.to_nat(x), U32.to_nat(dn)),
      Nat.is_le(Nat.add(U32.to_nat(dn), N), U32.to_nat(x)), hdn_le_x)
  +hxdnn : {Nat.is_lt(U32.to_nat(dnn), U32.to_nat(x)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(dnn),
      U32.to_nat(G.total_size(c, g)), U32.to_nat(x), hdnn, hx)
  +hwcx : {Nat.is_lt(U32.to_nat(W.wcurcell(c, g)), U32.to_nat(x))
           == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(W.wcurcell(c, g)),
      U32.to_nat(G.total_size(c, g)), U32.to_nat(x),
      NatProof.Nat.is_lt_le_trans(U32.to_nat(W.wcurcell(c, g)),
        U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.total_size(c, g)),
        WC.wc_lt_wit(c, g, hlay),
        NatProof.Nat.is_le_of_lt(U32.to_nat(G.off_wit(c, g)),
          U32.to_nat(G.total_size(c, g)), hwt)),
      hx)
  +hwrx : {Nat.is_lt(U32.to_nat(W.wrescell(c, g)), U32.to_nat(x))
           == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(W.wrescell(c, g)),
      U32.to_nat(G.total_size(c, g)), U32.to_nat(x),
      NatProof.Nat.is_lt_le_trans(U32.to_nat(W.wrescell(c, g)),
        U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.total_size(c, g)),
        WC.wr_lt_wit(c, g, hlay),
        NatProof.Nat.is_le_of_lt(U32.to_nat(G.off_wit(c, g)),
          U32.to_nat(G.total_size(c, g)), hwt)),
      hx)
  +hdnn_ne : {U32.is_eq(dnn, x) == False{} : Bool} =
    GL.GL.ne_idx(dnn, x, hxdnn)
  +hc_ne : {U32.is_eq(W.wcurcell(c, g), x) == False{} : Bool} =
    GL.GL.ne_idx(W.wcurcell(c, g), x, hwcx)
  +hr_ne : {U32.is_eq(W.wrescell(c, g), x) == False{} : Bool} =
    GL.GL.ne_idx(W.wrescell(c, g), x, hwrx)
  +ecp : {EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x)
          == EV.EV.vget(WC.cpyv(m, m, src, dn, N), x) : U32} =
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x),
      WC.cpyv(m, m, src, dn, U32.to_nat(n)), WC.cpyv(m, m, src, dn, N),
      Equal.cong(Nat, EV.EV.Tr, v => WC.cpyv(m, m, src, dn, v),
        U32.to_nat(n), N, eN))
  +ecpyv : {EV.EV.vget(WC.cpyv(m, m, src, dn, N), x) == EV.EV.vget(m, x)
            : U32} =
    WC.cpyv_frame(d, c, g, m, m, src, dn, N, x, hdm, hlt, hfit, htot30, hdst30,
      hsrc30, pdN, psN, hzx, hout)
  +dcp : EV.EV.TDepth(d, WC.cpyv(m, m, src, dn, U32.to_nat(n))) =
    WC.cpyv_depth(d, m, m, src, dn, U32.to_nat(n), hdm)
  +h1 : EV.EV.TDepth(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1))) =
    EV.EV.tdepth_vset(d, WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1), dcp)
  +h2 : EV.EV.TDepth(d, EV.EV.vset(EV.EV.vset(
      WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
      U32.add(U32.add(cur, n), 1)), dnn, hint)) =
    EV.EV.tdepth_vset(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), dnn, hint, h1)
  +e1 : {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x)
         == EV.EV.vget(EV.EV.vset(EV.EV.vset(
              WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
              U32.add(U32.add(cur, n), 1)), dnn, hint), x) : U32} =
    EV.EV.vget_vset_diff(d, EV.EV.vset(EV.EV.vset(
        WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
        U32.add(U32.add(cur, n), 1)), dnn, hint),
      W.wrescell(c, g), x, U32.inc(cur), h2, hlt, hzr, hzx, hr_ne)
  +e2 : {EV.EV.vget(EV.EV.vset(EV.EV.vset(
              WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
              U32.add(U32.add(cur, n), 1)), dnn, hint), x)
         == EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
              W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), x) : U32} =
    EV.EV.vget_vset_diff(d, EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
        W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)),
      dnn, x, hint, h1, hlt, hzdnn, hzx, hdnn_ne)
  +e3 : {EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
              W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), x)
         == EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x) : U32} =
    EV.EV.vget_vset_diff(d, WC.cpyv(m, m, src, dn, U32.to_nat(n)),
      W.wcurcell(c, g), x, U32.add(U32.add(cur, n), 1), dcp, hlt, hzc, hzx,
      hc_ne)
  Equal.trans(U32, EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x),
    EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x), EV.EV.vget(m, x),
    Equal.trans(U32, EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x),
      EV.EV.vget(EV.EV.vset(EV.EV.vset(
          WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
          U32.add(U32.add(cur, n), 1)), dnn, hint), x),
      EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x),
      e1, Equal.trans(U32, EV.EV.vget(EV.EV.vset(EV.EV.vset(
            WC.cpyv(m, m, src, dn, U32.to_nat(n)), W.wcurcell(c, g),
            U32.add(U32.add(cur, n), 1)), dnn, hint), x),
        EV.EV.vget(EV.EV.vset(WC.cpyv(m, m, src, dn, U32.to_nat(n)),
          W.wcurcell(c, g), U32.add(U32.add(cur, n), 1)), x),
        EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x), e2, e3)),
    Equal.trans(U32, EV.EV.vget(WC.cpyv(m, m, src, dn, U32.to_nat(n)), x),
      EV.EV.vget(WC.cpyv(m, m, src, dn, N), x), EV.EV.vget(m, x), ecp, ecpyv))


# The frame of the finished copy: below the arena or above the whole layout.
def WC.nwv_frame(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +cur: U32, +N: Nat, +x: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(WC.dst(c, g, cur))) == True{}
           : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hout: {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_wit(c, g))),
                    Nat.is_le(U32.to_nat(G.total_size(c, g)), U32.to_nat(x)))
            == True{} : Bool},
    +hxpow: {Nat.is_lt(U32.to_nat(x), FT.FT.pow2(d)) == True{} : Bool},
    +hneqc: {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool},
    +hneqr: {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool}) ->
  {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x) == EV.EV.vget(m, x)
   : U32}:
  WC.or_elim(
    {EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x) == EV.EV.vget(m, x)
     : U32},
    Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_wit(c, g))),
    Nat.is_le(U32.to_nat(G.total_size(c, g)), U32.to_nat(x)), hout,
    hltx => WC.nwv_below_wit(d, c, g, m, src, n, hint, cur, N, x, hdm, hlay,
      hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, hsd, pdN, psN,
      hltx, hneqc, hneqr),
    hgex => WC.nwv_above_total(d, c, g, m, src, n, hint, cur, N, x, hdm, hlay,
      hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, hsd, pdN, psN,
      hgex, hxpow))

# The hint cell of the result, given the finished view.
def WC.nw_hint(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +src: U32, +n: U32,
    +hint: U32, +cur: U32, +N: Nat, -r: Array<U32>,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +evn: {EV.EV.view(r) == WC.nwv(m, src, c, g, n, hint, cur) : EV.EV.Tr}) ->
  {EV.EV.vget(EV.EV.view(r), U32.add(WC.dst(c, g, cur), n)) == hint : U32}:
  Equal.trans(U32, EV.EV.vget(EV.EV.view(r), U32.add(WC.dst(c, g, cur), n)),
    EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur),
      U32.add(WC.dst(c, g, cur), n)), hint,
    Equal.cong(EV.EV.Tr, U32,
      z => EV.EV.vget(z, U32.add(WC.dst(c, g, cur), n)),
      EV.EV.view(r), WC.nwv(m, src, c, g, n, hint, cur), evn),
    WC.nwv_hint(d, c, g, m, src, n, hint, cur, N, hdm, hlay, hlt, hfit, hn30,
      hcur30, hdst30, hwt, pdN, eN))

# The cursor cell of the result, given the finished view.
def WC.nw_cur(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +src: U32, +n: U32,
    +hint: U32, +cur: U32, +N: Nat, -r: Array<U32>,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +evn: {EV.EV.view(r) == WC.nwv(m, src, c, g, n, hint, cur) : EV.EV.Tr}) ->
  {EV.EV.vget(EV.EV.view(r), W.wcurcell(c, g))
   == U32.add(U32.add(cur, n), 1) : U32}:
  Equal.trans(U32, EV.EV.vget(EV.EV.view(r), W.wcurcell(c, g)),
    EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), W.wcurcell(c, g)),
    U32.add(U32.add(cur, n), 1),
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, W.wcurcell(c, g)),
      EV.EV.view(r), WC.nwv(m, src, c, g, n, hint, cur), evn),
    WC.nwv_cur(d, c, g, m, src, n, hint, cur, N, hdm, hlay, hlt, hfit, hn30,
      hcur30, hdst30, hwt, pdN, eN))

# The copied cell of the result, given the finished view.
def WC.nw_cell(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +src: U32, +n: U32,
    +hint: U32, +cur: U32, +N: Nat, +j: Nat, -r: Array<U32>,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(WC.dst(c, g, cur))) == True{}
           : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hj: {Nat.is_lt(j, N) == True{} : Bool},
    +evn: {EV.EV.view(r) == WC.nwv(m, src, c, g, n, hint, cur) : EV.EV.Tr}) ->
  {EV.EV.vget(EV.EV.view(r), U32.add(WC.dst(c, g, cur), U32.from_nat(j)))
   == EV.EV.vget(m, U32.add(src, U32.from_nat(j))) : U32}:
  Equal.trans(U32,
    EV.EV.vget(EV.EV.view(r), U32.add(WC.dst(c, g, cur), U32.from_nat(j))),
    EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur),
      U32.add(WC.dst(c, g, cur), U32.from_nat(j))),
    EV.EV.vget(m, U32.add(src, U32.from_nat(j))),
    Equal.cong(EV.EV.Tr, U32,
      z => EV.EV.vget(z, U32.add(WC.dst(c, g, cur), U32.from_nat(j))),
      EV.EV.view(r), WC.nwv(m, src, c, g, n, hint, cur), evn),
    WC.nwv_cell(d, c, g, m, src, n, hint, cur, N, j, hdm, hlay, hlt, hfit,
      htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, hsd, pdN, psN, hj))

# The frame of the result, given the finished view.
def WC.nw_frame_res(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +src: U32,
    +n: U32, +hint: U32, +cur: U32, +N: Nat, +x: U32, -r: Array<U32>,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(WC.dst(c, g, cur))) == True{}
           : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hout: {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_wit(c, g))),
                    Nat.is_le(U32.to_nat(G.total_size(c, g)), U32.to_nat(x)))
            == True{} : Bool},
    +hxpow: {Nat.is_lt(U32.to_nat(x), FT.FT.pow2(d)) == True{} : Bool},
    +hneqc: {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool},
    +hneqr: {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool},
    +evn: {EV.EV.view(r) == WC.nwv(m, src, c, g, n, hint, cur) : EV.EV.Tr}) ->
  {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m, x) : U32}:
  Equal.trans(U32, EV.EV.vget(EV.EV.view(r), x),
    EV.EV.vget(WC.nwv(m, src, c, g, n, hint, cur), x), EV.EV.vget(m, x),
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x),
      EV.EV.view(r), WC.nwv(m, src, c, g, n, hint, cur), evn),
    WC.nwv_frame(d, c, g, m, src, n, hint, cur, N, x, hdm, hlay, hlt, hfit,
      htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, hsd, pdN, psN, hout,
      hxpow, hneqc, hneqr))

# Phase 0 ignores the destination and cursor it was called with: it reads the
# cursor from the pair and passes the computed destination and that cursor on.
def WC.wcp0_ignore(+fuel: Nat, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +dst1: U32, +cur1: U32, +dst2: U32, +cur2: U32,
    a2: Array<U32>, +v: U32) ->
  {W.wcp_go(fuel, 0, 0, src, dst1, n, cur1, hint, c, g, (a2, v))
   == W.wcp_go(fuel, 0, 0, src, dst2, n, cur2, hint, c, g, (a2, v))
   : Array<U32>}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      {==}

# The fuel of `W.wcopy` is a successor.
def WC.fuel_succ(+N: Nat) ->
  {Nat.add(Nat.mul(N, 16n), 64n)
   == Nat.add(1n, Nat.add(Nat.mul(N, 16n), 63n)) : Nat}:
  +m : Nat = Nat.mul(N, 16n)
  Equal.trans(Nat, Nat.add(m, 64n), Nat.add(Nat.add(m, 63n), 1n),
    Nat.add(1n, Nat.add(m, 63n)),
    Equal.sym(Nat, Nat.add(Nat.add(m, 63n), 1n), Nat.add(m, 64n),
      NatProof.NatPrf.add_assoc(m, 63n, 1n)),
    Equal.sym(Nat, Nat.add(1n, Nat.add(m, 63n)),
      Nat.add(Nat.add(m, 63n), 1n),
      NatProof.NatPrf.add_comm(1n, Nat.add(m, 63n))))

# Transport the result array of a phase-0 run to the call `W.wcopy` makes.
def WC.wcopy_rebind(a: Array<U32>, -a0: Array<U32>, +src: U32, +n: U32,
    +hint: U32, +c: U32, +g: U32, a2: Array<U32>, +v: U32, +ep: {(a2, v) == Array.get(U32,
        a0, W.wcurcell(c, g))
      : Array<U32> & U32},
    +ecall: {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0,
                  src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>},
    +hfuel: {Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n)
             == Nat.add(1n, Nat.add(Nat.mul(U32.to_nat(n), 16n), 63n)) : Nat},
    +Nf: Nat, +eNf: {Nf == Nat.add(Nat.mul(U32.to_nat(n), 16n), 63n) : Nat},
    +m0: EV.EV.Tr,
    s: Sigma<&1, &1, Array<U32>, r =>
      {r == W.wcp_go(Nat.add(1n, Nf), 0, 0, src, WC.dst(c, g, v), n, v, hint,
             c, g, Array.get(U32, a0, W.wcurcell(c, g))) : Array<U32>}
      & WC.Sound<EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
      {EV.EV.view(r) == WC.nwv(m0, src, c, g, n, hint, v) : EV.EV.Tr}>>) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>}
    & WC.Sound<EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
      {EV.EV.view(r) == WC.nwv(m0, src, c, g, n, hint, v) : EV.EV.Tr}>>:
  (r, facts) = s
  (er0, sound) = facts
  +eget : {Array.get(U32, a0,
                W.wcurcell(c, g)) == (a2, v) : Array<U32> & U32} =
    Equal.sym(Array<U32> & U32, (a2, v),
      Array.get(U32, a0,
        W.wcurcell(c, g)), ep)
  +dn : U32 = WC.dst(c, g, v)
  +F : Nat = Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n)
  +hfl : {Nat.add(1n, Nf) == F : Nat} =
    Equal.trans(Nat, Nat.add(1n, Nf),
      Nat.add(1n, Nat.add(Nat.mul(U32.to_nat(n), 16n), 63n)), F,
      Equal.cong(Nat, Nat, y => Nat.add(1n, y), Nf,
        Nat.add(Nat.mul(U32.to_nat(n), 16n), 63n), eNf),
      Equal.sym(Nat, F, Nat.add(1n, Nat.add(Nat.mul(U32.to_nat(n), 16n), 63n)),
        hfuel))
  +er1 : {r == W.wcp_go(Nat.add(1n, Nf), 0, 0, src, dn, n, v, hint, c, g,
              (a2, v)) : Array<U32>} =
    Equal.trans(Array<U32>, r,
      W.wcp_go(Nat.add(1n, Nf), 0, 0, src, dn, n, v, hint, c, g, Array.get(U32, a0, W.wcurcell(c, g))),
      W.wcp_go(Nat.add(1n, Nf), 0, 0, src, dn, n, v, hint, c, g, (a2, v)),
      er0,
      Equal.cong(Array<U32> & U32, Array<U32>,
        z => W.wcp_go(Nat.add(1n, Nf), 0, 0, src, dn, n, v, hint, c, g, z),
        Array.get(U32, a0, W.wcurcell(c, g)), (a2, v), eget))
  +er2 : {r == W.wcp_go(F, 0, 0, src, dn, n, v, hint, c, g, (a2, v))
          : Array<U32>} =
    Equal.trans(Array<U32>, r,
      W.wcp_go(Nat.add(1n, Nf), 0, 0, src, dn, n, v, hint, c, g, (a2, v)),
      W.wcp_go(F, 0, 0, src, dn, n, v, hint, c, g, (a2, v)),
      er1,
      Equal.cong(Nat, Array<U32>,
        x => W.wcp_go(x, 0, 0, src, dn, n, v, hint, c, g, (a2, v)),
        Nat.add(1n, Nf), F, hfl))
  +er3 : {r == W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, (a2, v))
          : Array<U32>} =
    Equal.trans(Array<U32>, r,
      W.wcp_go(F, 0, 0, src, dn, n, v, hint, c, g, (a2, v)),
      W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, (a2, v)),
      er2, WC.wcp0_ignore(F, src, n, hint, c, g, dn, v, 0, 0, a2, v))
  +ecallv : {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, Array.get(U32, a0, W.wcurcell(c, g)))
             : Array<U32>} =
    Equal.trans(Array<U32>, W.wcopy(a, src, n, hint, c, g),
      W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, (a2, v)),
      W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, Array.get(U32, a0, W.wcurcell(c, g))),
      ecall,
      Equal.cong(Array<U32> & U32, Array<U32>,
        z => W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, z),
        (a2, v), Array.get(U32, a0, W.wcurcell(c, g)), ep))
  +er4 : {r == W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, Array.get(U32, a0, W.wcurcell(c, g)))
          : Array<U32>} =
    Equal.trans(Array<U32>, r,
      W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, (a2, v)),
      W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, Array.get(U32, a0, W.wcurcell(c, g))),
      er3,
      Equal.cong(Array<U32> & U32, Array<U32>,
        z => W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, z),
        (a2, v), Array.get(U32, a0, W.wcurcell(c, g)), ep))
  +er5 : {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>} =
    Equal.trans(Array<U32>, r,
      W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, Array.get(U32, a0, W.wcurcell(c, g))),
      W.wcopy(a, src, n, hint, c, g), er4,
      Equal.sym(Array<U32>, W.wcopy(a, src, n, hint, c, g),
        W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, Array.get(U32, a0, W.wcurcell(c, g))), ecallv))
  (r, (er5, sound))


# The no-wrap run of `W.wcopy`: from the cursor read of phase 0 the copy
# finishes at `WC.nwv` and the result is sound.
def WC.wcopy_sound(a: Array<U32>, a0: Array<U32>, +d: Nat,
    +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32, +N: Nat, +cur: U32,
    a2: Array<U32>, +v: U32, +evc: {v == cur : U32},
    +eset: {a0 == Array.set(U32, a, W.wrescell(c, g), 0) : Array<U32>},
    +ep: {(a2, v) == Array.get(U32, a0, W.wcurcell(c, g))
          : Array<U32> & U32},
    +ecall: {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0,
                  src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>},
    +m0: EV.EV.Tr, +hdm0: EV.EV.TDepth(d, m0),
    +ev0: {EV.EV.view(a0) == m0 : EV.EV.Tr},
    +hwr0: {EV.EV.vget(m0, W.wrescell(c, g)) == 0 : U32},
    +hwc0: {EV.EV.vget(m0, W.wcurcell(c, g)) == v : U32},
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hroom0: {A.ge01(U32.add(U32.add(cur, n), 1), U32.inc(G.wit_size(c))) == 0
              : U32}) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>}
    & WC.Sound<EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
        {EV.EV.view(r) == WC.nwv(m0, src, c, g, n, hint, v) : EV.EV.Tr}>>:
  +ehv : {U32.add(U32.add(v, n), 1) == U32.add(U32.add(cur, n), 1) : U32} =
    Equal.cong(U32, U32, z => U32.add(U32.add(z, n), 1), v, cur, evc)
  +hroomv : {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 0
             : U32} =
    Equal.trans(U32,
      A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))),
      A.ge01(U32.add(U32.add(cur, n), 1), U32.inc(G.wit_size(c))), 0,
      Equal.cong(U32, U32, z => A.ge01(z, U32.inc(G.wit_size(c))),
        U32.add(U32.add(v, n), 1), U32.add(U32.add(cur, n), 1), ehv),
      hroom0)
  WC.wcopy_rebind(a, a0, src, n, hint, c, g, a2, v, ep, ecall,
    WC.fuel_succ(U32.to_nat(n)), Nat.add(Nat.mul(U32.to_nat(n), 16n), 63n),
    {==}, m0,
    WC.nw_p0(Nat.add(Nat.mul(U32.to_nat(n), 16n), 63n), src, n, hint, c, g, N, v, d, m0, hdm0, hlay, hlt, hfit, hsrc30,
      hn30, hnN, hNpos, hcur30, hdst30, hwt, hwc0, hwr0,
      hsq, pdN, psN, hroomv, a0, ev0))

# The package `WC.wcopy_sound` returns: the call's result array, the equation
# to `W.wcopy` and the guarded statement about its view.
def WC.Run(a: Array<U32>, +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32,
    +m0: EV.EV.Tr, +v: U32) -> Type:
  Sigma<&1, &1, Array<U32>, r =>
    {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>}
    & WC.Sound<EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
      {EV.EV.view(r) == WC.nwv(m0, src, c, g, n, hint, v) : EV.EV.Tr}>>

# The guarded run of `W.wcopy` gives every copied cell.
def WC.wcopy_cell(a: Array<U32>, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +m0: EV.EV.Tr, +v: U32, +N: Nat, +d: Nat, +j: Nat,
    s: WC.Run(a, src, n, hint, c, g, m0, v),
    +hz: {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
                    W.wrescell(c, g)), 0) == False{} : Bool},
    +hdm: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +hsd: {Nat.is_le(U32.to_nat(src), U32.to_nat(WC.dst(c, g, v))) == True{}
           : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hj: {Nat.is_lt(j, N) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
              U32.add(WC.dst(c, g, v), U32.from_nat(j)))
   == EV.EV.vget(m0, U32.add(src, U32.from_nat(j))) : U32}:
  (r, facts) = s
  (er, sound) = facts
  +evr : {EV.EV.view(r) == EV.EV.view(W.wcopy(a, src, n, hint, c, g))
          : EV.EV.Tr} =
    Equal.cong(Array<U32>, EV.EV.Tr, z => EV.EV.view(z), r,
      W.wcopy(a, src, n, hint, c, g), er)
  +hzr : {U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0)
          == False{} : Bool} =
    Equal.trans(Bool,
      U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0),
      U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
        W.wrescell(c, g)), 0), False{},
      Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
        EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
        EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
          W.wrescell(c, g)),
        Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, W.wrescell(c, g)),
          EV.EV.view(r), EV.EV.view(W.wcopy(a, src, n, hint, c, g)), evr)),
      hz)
  +evn : {EV.EV.view(r) == WC.nwv(m0, src, c, g, n, hint, v) : EV.EV.Tr} =
    WC.sound_apply(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
      {EV.EV.view(r) == WC.nwv(m0, src, c, g, n, hint, v) : EV.EV.Tr}, sound,
      hzr)
  +idx : U32 = U32.add(WC.dst(c, g, v), U32.from_nat(j))
  +ec : {EV.EV.vget(EV.EV.view(r), idx)
         == EV.EV.vget(m0, U32.add(src, U32.from_nat(j))) : U32} =
    WC.nw_cell(d, c, g, m0, src, n, hint, v, N, j, r, hdm, hlay, hlt, hfit,
      htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, hsd, pdN, psN, hj, evn)
  Equal.trans(U32,
    EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)), idx),
    EV.EV.vget(EV.EV.view(r), idx),
    EV.EV.vget(m0, U32.add(src, U32.from_nat(j))),
    Equal.sym(U32, EV.EV.vget(EV.EV.view(r), idx),
      EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)), idx),
      Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, idx),
        EV.EV.view(r), EV.EV.view(W.wcopy(a, src, n, hint, c, g)), evr)),
    ec)

# The guarded run gives the hint cell, the arena fit and the new cursor.
def WC.wcopy_rest(a: Array<U32>, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +m0: EV.EV.Tr, +v: U32, +N: Nat, +d: Nat,
    s: WC.Run(a, src, n, hint, c, g, m0, v),
    +hz: {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
                    W.wrescell(c, g)), 0) == False{} : Bool},
    +hdm: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>) ->
  {EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
              U32.add(WC.dst(c, g, v), n)) == hint : U32}
  & {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
              Nat.add(U32.to_nat(G.off_wit(c, g)),
                      U32.to_nat(G.wit_size(c)))) == True{} : Bool}
  & {EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
                W.wcurcell(c, g)) == U32.add(U32.add(v, n), 1) : U32}:
  (r, facts) = s
  (er, sound) = facts
  Arr.DPair{+pd1, +pd2} = pdN
  +evr : {EV.EV.view(r) == EV.EV.view(W.wcopy(a, src, n, hint, c, g))
          : EV.EV.Tr} =
    Equal.cong(Array<U32>, EV.EV.Tr, z => EV.EV.view(z), r,
      W.wcopy(a, src, n, hint, c, g), er)
  +hzr : {U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0)
          == False{} : Bool} =
    Equal.trans(Bool,
      U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0),
      U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
        W.wrescell(c, g)), 0), False{},
      Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
        EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
        EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
          W.wrescell(c, g)),
        Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, W.wrescell(c, g)),
          EV.EV.view(r), EV.EV.view(W.wcopy(a, src, n, hint, c, g)), evr)),
      hz)
  +evn : {EV.EV.view(r) == WC.nwv(m0, src, c, g, n, hint, v) : EV.EV.Tr} =
    WC.sound_apply(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
      {EV.EV.view(r) == WC.nwv(m0, src, c, g, n, hint, v) : EV.EV.Tr}, sound,
      hzr)
  +hh : {EV.EV.vget(EV.EV.view(r), U32.add(WC.dst(c, g, v), n)) == hint : U32} =
    WC.nw_hint(d, c, g, m0, src, n, hint, v, N, r, hdm, hlay, hlt, hfit, hn30,
      hcur30, hdst30, hwt, eN, pdN, evn)
  +hc : {EV.EV.vget(EV.EV.view(r), W.wcurcell(c, g))
         == U32.add(U32.add(v, n), 1) : U32} =
    WC.nw_cur(d, c, g, m0, src, n, hint, v, N, r, hdm, hlay, hlt, hfit, hn30,
      hcur30, hdst30, hwt, eN, pdN, evn)
  +hf : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                   Nat.add(U32.to_nat(G.off_wit(c, g)),
                           U32.to_nat(G.wit_size(c)))) == True{} : Bool} =
    WC.nwv_fit(c, g, v, N, hlay, pd2)
  (Equal.trans(U32,
     EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
       U32.add(WC.dst(c, g, v), n)),
     EV.EV.vget(EV.EV.view(r), U32.add(WC.dst(c, g, v), n)), hint,
     Equal.sym(U32,
       EV.EV.vget(EV.EV.view(r), U32.add(WC.dst(c, g, v), n)),
       EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
         U32.add(WC.dst(c, g, v), n)),
       Equal.cong(EV.EV.Tr, U32,
         z => EV.EV.vget(z, U32.add(WC.dst(c, g, v), n)),
         EV.EV.view(r), EV.EV.view(W.wcopy(a, src, n, hint, c, g)), evr)),
     hh),
   (hf,
    Equal.trans(U32,
      EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
        W.wcurcell(c, g)),
      EV.EV.vget(EV.EV.view(r), W.wcurcell(c, g)),
      U32.add(U32.add(v, n), 1),
      Equal.sym(U32, EV.EV.vget(EV.EV.view(r), W.wcurcell(c, g)),
        EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
          W.wcurcell(c, g)),
        Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, W.wcurcell(c, g)),
          EV.EV.view(r), EV.EV.view(W.wcopy(a, src, n, hint, c, g)), evr)),
      hc)))

# ---------------------------------------------------------------------------
# The clear view after a wrap and the cells it leaves alone
# ---------------------------------------------------------------------------
#
# When the arena is full the code clears the table, resets the cursor and bumps
# the wrap counter, then retries at cursor 0. `WC.cwv` is the view that clear
# leaves behind, and the lemmas below are its cell laws: table cells are zero,
# every cell above the table is unchanged except the two cursor cells.

def WC.cwv(+m: EV.EV.Tr, +c: U32, +g: U32, +w: U32) -> EV.EV.Tr:
  EV.EV.vset(
    EV.EV.vset(WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
      W.wcurcell(c, g), 0),
    W.wwrapcell(c, g), U32.inc(w))

def WC.cwv_depth(+d: Nat, +m: EV.EV.Tr, +c: U32, +g: U32, +w: U32,
    +hdm: EV.EV.TDepth(d, m)) -> EV.EV.TDepth(d, WC.cwv(m, c, g, w)):
  +h1 : EV.EV.TDepth(d, WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g))) =
    WC.tclrv_depth(d, U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g), hdm)
  +h2 : EV.EV.TDepth(d, EV.EV.vset(
      WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
      W.wcurcell(c, g), 0)) =
    EV.EV.tdepth_vset(d, WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
      W.wcurcell(c, g), 0, h1)
  EV.EV.tdepth_vset(d, EV.EV.vset(
    WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
    W.wcurcell(c, g), 0), W.wwrapcell(c, g), U32.inc(w), h2)

# `off_tt + tt_size <= total_size`.
def WC.tt_end_le_total(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
             U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(
    Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
    U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.total_size(c, g)),
    GL.GL.order_tt_wit(c, g, h),
    NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_wit(c, g)),
      Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c))),
      U32.to_nat(G.total_size(c, g)),
      Equal.sym(Nat, U32.to_nat(G.total_size(c, g)),
        Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c))),
        GL.GL.off_wit_nat(c, g, h)),
      FT.FT.nat_le_add_l(U32.to_nat(G.off_wit(c, g)),
        U32.to_nat(G.wit_size(c)))))

# A table cell is below a qgen cell.
def WC.table_lt_cell(+c: U32, +g: U32, +y: U32, +k: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool},
    +hk: {U32.is_lt(k, 768) == True{} : Bool},
    +hy: {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(G.off_tt(c, g)),
                                           U32.to_nat(G.tt_size(c)))) == True{}
          : Bool}) ->
  {Nat.is_lt(U32.to_nat(y), U32.to_nat(U32.add(G.off_qgen(c, g), k)))
   == True{} : Bool}:
  +hq : {Nat.is_lt(U32.to_nat(y), U32.to_nat(G.off_qgen(c, g))) == True{}
         : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(y),
      Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
      U32.to_nat(G.off_qgen(c, g)), hy, WC.tt_end_le_qgen(c, g, h))
  +hadd : {U32.to_nat(U32.add(G.off_qgen(c, g), k))
           == Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k)) : Nat} =
    WC.qgen_add_nat(c, g, k, h, hk)
  NatProof.Nat.is_lt_le_trans(U32.to_nat(y), U32.to_nat(G.off_qgen(c, g)),
    U32.to_nat(U32.add(G.off_qgen(c, g), k)), hq,
    NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_qgen(c, g)),
      Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k)),
      U32.to_nat(U32.add(G.off_qgen(c, g), k)),
      Equal.sym(Nat, U32.to_nat(U32.add(G.off_qgen(c, g), k)),
        Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k)), hadd),
      FT.FT.nat_le_add_l(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k))))

# A qgen cell is inside the array and below its cell count.
def WC.qgen_cell_lt_total(+c: U32, +g: U32, +k: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool},
    +hk: {U32.is_lt(k, 768) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(U32.add(G.off_qgen(c, g), k)),
             U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  NatProof.Nat.is_lt_le_trans(
    U32.to_nat(U32.add(G.off_qgen(c, g), k)), U32.to_nat(G.off_wit(c, g)),
    U32.to_nat(G.total_size(c, g)),
    WC.qgen_cell_lt_wit(c, g, k, h, hk),
    NatProof.Nat.is_le_of_lt(U32.to_nat(G.off_wit(c, g)),
      U32.to_nat(G.total_size(c, g)), hwt))

# A table cell is zero after the clear of the whole table.
def WC.tclear_zero(+d: Nat, +c: U32, +g: U32, +t: EV.EV.Tr, +y: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hy1: {Nat.is_le(U32.to_nat(G.off_tt(c, g)), U32.to_nat(y)) == True{}
           : Bool},
    +hy2: {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(G.off_tt(c, g)),
                                           U32.to_nat(G.tt_size(c)))) == True{}
           : Bool}) ->
  {EV.EV.vget(WC.tclrv(U32.to_nat(G.tt_size(c)), t, G.off_tt(c, g)), y) == 0
   : U32}:
  +hEtotal : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                                U32.to_nat(G.tt_size(c))),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    WC.tt_end_le_total(c, g, hlay)
  +hEpow : {Nat.is_lt(Nat.add(U32.to_nat(G.off_tt(c, g)),
                              U32.to_nat(G.tt_size(c))),
                      FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.total_size(c, g)),
      FT.FT.pow2(d), hEtotal, hfit)
  +hypow : {Nat.is_lt(U32.to_nat(y), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(y),
      Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
      FT.FT.pow2(d), hy2,
      NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(G.off_tt(c, g)),
          U32.to_nat(G.tt_size(c))), FT.FT.pow2(d), hEpow))
  WC.tclrv_zero(d, U32.to_nat(G.tt_size(c)), t, G.off_tt(c, g), y, hd, hlt,
    hEpow, hy1, hy2, hypow)

# A cell outside the table keeps its value through the clear.
def WC.tclear_frame(+d: Nat, +c: U32, +g: U32, +t: EV.EV.Tr, +x: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hout: {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_tt(c, g))),
                    Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                      U32.to_nat(G.tt_size(c))), U32.to_nat(x))) == True{}
            : Bool},
    +hxpow: {Nat.is_lt(U32.to_nat(x), FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(WC.tclrv(U32.to_nat(G.tt_size(c)), t, G.off_tt(c, g)), x)
   == EV.EV.vget(t, x) : U32}:
  +hEtotal : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                                U32.to_nat(G.tt_size(c))),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    WC.tt_end_le_total(c, g, hlay)
  +hEpow : {Nat.is_lt(Nat.add(U32.to_nat(G.off_tt(c, g)),
                              U32.to_nat(G.tt_size(c))),
                      FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.total_size(c, g)),
      FT.FT.pow2(d), hEtotal, hfit)
  WC.tclrv_frame(d, U32.to_nat(G.tt_size(c)), t, G.off_tt(c, g), x, hd, hlt,
    hEpow, hout, hxpow)

# Consume the array through the clear: the continuation sees the array the
# clear returns and its view.
def WC.tclr_use(-R: Array<U32> -> Type, +f: Nat, a: Array<U32>, +i: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> {b == W.tclr_go(f, i, a) : Array<U32>} ->
       {EV.EV.view(b) == WC.tclrv(f, m, i) : EV.EV.Tr} -> R(b)) ->
  R(W.tclr_go(f, i, a)):
  match f:
    case 0n:
      k(a, {==}, evm)
    case 1n++p:
      WTT.TW.set_use(
        b1 => R(W.tclr_go(p, U32.inc(i), b1)),
        a, i, 0, m, evm,
        b1 => e1 => ev1 =>
          WC.tclr_use(R, p, b1, U32.inc(i), EV.EV.vset(m, i, 0), ev1,
            b2 => e2 => ev2 =>
              k(b2,
                Equal.trans(Array<U32>, b2,
                  W.tclr_go(p, U32.inc(i), b1),
                  W.tclr_go(1n+p, i, a), e2,
                  Equal.cong(Array<U32>, Array<U32>,
                    z => W.tclr_go(p, U32.inc(i), z), b1,
                    Array.set(U32, a, i, 0), e1)),
                ev2)))

def WC.tclear_use(-R: Array<U32> -> Type, a: Array<U32>, +c: U32, +g: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> {b == W.tclear(a, c, g) : Array<U32>} ->
       {EV.EV.view(b) == WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g))
        : EV.EV.Tr} ->
       R(b)) -> R(W.tclear(a, c, g)):
  WC.tclr_use(R, U32.to_nat(G.tt_size(c)), a, G.off_tt(c, g), m, evm, k)

# `off_qgen <= off_qgen + k` for a qgen cell.
def WC.qgen_le_cell(+c: U32, +g: U32, +k: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool},
    +hk: {U32.is_lt(k, 768) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_qgen(c, g)),
             U32.to_nat(U32.add(G.off_qgen(c, g), k))) == True{} : Bool}:
  +hadd : {U32.to_nat(U32.add(G.off_qgen(c, g), k))
           == Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k)) : Nat} =
    WC.qgen_add_nat(c, g, k, h, hk)
  NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_qgen(c, g)),
    Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k)),
    U32.to_nat(U32.add(G.off_qgen(c, g), k)),
    Equal.sym(Nat, U32.to_nat(U32.add(G.off_qgen(c, g), k)),
      Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k)), hadd),
    FT.FT.nat_le_add_l(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(k)))

# The wrap counter cell is above the cursor cell.
def WC.wc_lt_ww(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(W.wcurcell(c, g)), U32.to_nat(W.wwrapcell(c, g)))
   == True{} : Bool}:
  WC.qgen_cell_lt(c, g, 614, 747, h, {==}, {==}, {==})

def WC.ww_ne_wc(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_eq(W.wwrapcell(c, g), W.wcurcell(c, g)) == False{} : Bool}:
  GL.GL.ne_idx_sym(W.wwrapcell(c, g), W.wcurcell(c, g),
    WC.qgen_cell_lt(c, g, 614, 747, h, {==}, {==}, {==}))

def WC.wr_ne_ww2(+c: U32, +g: U32,
    +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_eq(W.wrescell(c, g), W.wwrapcell(c, g)) == False{} : Bool}:
  GL.GL.ne_idx(W.wrescell(c, g), W.wwrapcell(c, g),
    WC.qgen_cell_lt(c, g, 615, 747, h, {==}, {==}, {==}))

# Every table cell is zero after the clear.
def WC.cwv_zero(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +w: U32, +y: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hy1: {Nat.is_le(U32.to_nat(G.off_tt(c, g)), U32.to_nat(y)) == True{}
           : Bool},
    +hy2: {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(G.off_tt(c, g)),
                                           U32.to_nat(G.tt_size(c)))) == True{}
           : Bool}) ->
  {EV.EV.vget(WC.cwv(m, c, g, w), y) == 0 : U32}:
  +hEtotal : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                                U32.to_nat(G.tt_size(c))),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    WC.tt_end_le_total(c, g, hlay)
  +hEpow : {Nat.is_lt(Nat.add(U32.to_nat(G.off_tt(c, g)),
                              U32.to_nat(G.tt_size(c))),
                      FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.total_size(c, g)),
      FT.FT.pow2(d), hEtotal, hfit)
  +hypow : {Nat.is_lt(U32.to_nat(y), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(y),
      Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
      FT.FT.pow2(d), hy2,
      NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(G.off_tt(c, g)),
          U32.to_nat(G.tt_size(c))), FT.FT.pow2(d), hEpow))
  +hclear : {EV.EV.vget(WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)), y)
             == 0 : U32} =
    WC.tclear_zero(d, c, g, m, y, hdm, hlt, hfit, hlay, hy1, hy2)
  +hzt : EV.EV.TDepth(d,
      WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g))) =
    WC.tclrv_depth(d, U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g), hdm)
  +hzc : {Arr.Arr.u32_zero_from(d, W.wcurcell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wcurcell(c, g), hfit, hwt, WC.wc_lt_wit(c, g, hlay))
  +hzw : {Arr.Arr.u32_zero_from(d, W.wwrapcell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wwrapcell(c, g), hfit, hwt, WC.ww_lt_wit(c, g, hlay))
  +hzy : {Arr.Arr.u32_zero_from(d, y) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d, y, hypow)
  +hne1 : {U32.is_eq(W.wcurcell(c, g), y) == False{} : Bool} =
    GL.GL.ne_idx_sym(W.wcurcell(c, g), y,
      WC.table_lt_cell(c, g, y, 614, hlay, {==}, hy2))
  +hne2 : {U32.is_eq(W.wwrapcell(c, g), y) == False{} : Bool} =
    GL.GL.ne_idx_sym(W.wwrapcell(c, g), y,
      WC.table_lt_cell(c, g, y, 747, hlay, {==}, hy2))
  Equal.trans(U32, EV.EV.vget(WC.cwv(m, c, g, w), y),
    EV.EV.vget(EV.EV.vset(WC.tclrv(U32.to_nat(G.tt_size(c)), m,
      G.off_tt(c, g)), W.wcurcell(c, g), 0), y), 0,
    EV.EV.vget_vset_diff(d, EV.EV.vset(
        WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
        W.wcurcell(c, g), 0), W.wwrapcell(c, g), y, U32.inc(w),
      EV.EV.tdepth_vset(d,
        WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
        W.wcurcell(c, g), 0, hzt), hlt, hzw, hzy, hne2),
    Equal.trans(U32,
      EV.EV.vget(EV.EV.vset(WC.tclrv(U32.to_nat(G.tt_size(c)), m,
        G.off_tt(c, g)), W.wcurcell(c, g), 0), y),
      EV.EV.vget(WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)), y), 0,
      EV.EV.vget_vset_diff(d,
        WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
        W.wcurcell(c, g), y, 0, hzt, hlt, hzc, hzy, hne1),
      hclear))

# Every cell above the table keeps its value through the clear, except the two
# cursor cells the clear writes.
def WC.cwv_above(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +w: U32, +x: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hxpow: {Nat.is_lt(U32.to_nat(x), FT.FT.pow2(d)) == True{} : Bool},
    +hxE: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(x))
           == True{} : Bool},
    +hne1: {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool},
    +hne2: {U32.is_eq(x, W.wwrapcell(c, g)) == False{} : Bool}) ->
  {EV.EV.vget(WC.cwv(m, c, g, w), x) == EV.EV.vget(m, x) : U32}:
  +hout : {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_tt(c, g))),
                   Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                     U32.to_nat(G.tt_size(c))), U32.to_nat(x))) == True{}
           : Bool} =
    WC.or_r(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_tt(c, g))),
      Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(x)), hxE)
  +hclear : {EV.EV.vget(WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)), x)
             == EV.EV.vget(m, x) : U32} =
    WC.tclear_frame(d, c, g, m, x, hdm, hlt, hfit, hlay, hout, hxpow)
  +hzt : EV.EV.TDepth(d,
      WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g))) =
    WC.tclrv_depth(d, U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g), hdm)
  +hzx : {Arr.Arr.u32_zero_from(d, x) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d, x, hxpow)
  +hzc : {Arr.Arr.u32_zero_from(d, W.wcurcell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wcurcell(c, g), hfit, hwt, WC.wc_lt_wit(c, g, hlay))
  +hzw : {Arr.Arr.u32_zero_from(d, W.wwrapcell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wwrapcell(c, g), hfit, hwt, WC.ww_lt_wit(c, g, hlay))
  +hne1s : {U32.is_eq(W.wcurcell(c, g), x) == False{} : Bool} =
    WC.neq_sym(x, W.wcurcell(c, g), hne1)
  +hne2s : {U32.is_eq(W.wwrapcell(c, g), x) == False{} : Bool} =
    WC.neq_sym(x, W.wwrapcell(c, g), hne2)
  Equal.trans(U32, EV.EV.vget(WC.cwv(m, c, g, w), x),
    EV.EV.vget(EV.EV.vset(WC.tclrv(U32.to_nat(G.tt_size(c)), m,
      G.off_tt(c, g)), W.wcurcell(c, g), 0), x), EV.EV.vget(m, x),
    EV.EV.vget_vset_diff(d, EV.EV.vset(
        WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
        W.wcurcell(c, g), 0), W.wwrapcell(c, g), x, U32.inc(w),
      EV.EV.tdepth_vset(d,
        WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
        W.wcurcell(c, g), 0, hzt), hlt, hzw, hzx, hne2s),
    Equal.trans(U32,
      EV.EV.vget(EV.EV.vset(WC.tclrv(U32.to_nat(G.tt_size(c)), m,
        G.off_tt(c, g)), W.wcurcell(c, g), 0), x),
      EV.EV.vget(WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)), x),
      EV.EV.vget(m, x),
      EV.EV.vget_vset_diff(d,
        WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
        W.wcurcell(c, g), x, 0, hzt, hlt, hzc, hzx, hne1s),
      hclear))

# The same frame for any cell outside the table, above or below it.
def WC.cwv_out(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +w: U32, +x: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hxpow: {Nat.is_lt(U32.to_nat(x), FT.FT.pow2(d)) == True{} : Bool},
    +hout: {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_tt(c, g))),
                    Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                      U32.to_nat(G.tt_size(c))), U32.to_nat(x))) == True{}
            : Bool},
    +hne1: {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool},
    +hne2: {U32.is_eq(x, W.wwrapcell(c, g)) == False{} : Bool}) ->
  {EV.EV.vget(WC.cwv(m, c, g, w), x) == EV.EV.vget(m, x) : U32}:
  +hclear : {EV.EV.vget(WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)), x)
             == EV.EV.vget(m, x) : U32} =
    WC.tclear_frame(d, c, g, m, x, hdm, hlt, hfit, hlay, hout, hxpow)
  +hzt : EV.EV.TDepth(d,
      WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g))) =
    WC.tclrv_depth(d, U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g), hdm)
  +hzx : {Arr.Arr.u32_zero_from(d, x) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d, x, hxpow)
  +hzc : {Arr.Arr.u32_zero_from(d, W.wcurcell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wcurcell(c, g), hfit, hwt, WC.wc_lt_wit(c, g, hlay))
  +hzw : {Arr.Arr.u32_zero_from(d, W.wwrapcell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wwrapcell(c, g), hfit, hwt, WC.ww_lt_wit(c, g, hlay))
  +hne1s : {U32.is_eq(W.wcurcell(c, g), x) == False{} : Bool} =
    WC.neq_sym(x, W.wcurcell(c, g), hne1)
  +hne2s : {U32.is_eq(W.wwrapcell(c, g), x) == False{} : Bool} =
    WC.neq_sym(x, W.wwrapcell(c, g), hne2)
  Equal.trans(U32, EV.EV.vget(WC.cwv(m, c, g, w), x),
    EV.EV.vget(EV.EV.vset(WC.tclrv(U32.to_nat(G.tt_size(c)), m,
      G.off_tt(c, g)), W.wcurcell(c, g), 0), x), EV.EV.vget(m, x),
    EV.EV.vget_vset_diff(d, EV.EV.vset(
        WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
        W.wcurcell(c, g), 0), W.wwrapcell(c, g), x, U32.inc(w),
      EV.EV.tdepth_vset(d,
        WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
        W.wcurcell(c, g), 0, hzt), hlt, hzw, hzx, hne2s),
    Equal.trans(U32,
      EV.EV.vget(EV.EV.vset(WC.tclrv(U32.to_nat(G.tt_size(c)), m,
        G.off_tt(c, g)), W.wcurcell(c, g), 0), x),
      EV.EV.vget(WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)), x),
      EV.EV.vget(m, x),
      EV.EV.vget_vset_diff(d,
        WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
        W.wcurcell(c, g), x, 0, hzt, hlt, hzc, hzx, hne1s),
      hclear))

# The clear leaves the cursor cell at zero.
def WC.cwv_cur(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +w: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}) ->
  {EV.EV.vget(WC.cwv(m, c, g, w), W.wcurcell(c, g)) == 0 : U32}:
  +hzt : EV.EV.TDepth(d,
      WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g))) =
    WC.tclrv_depth(d, U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g), hdm)
  +hzc : {Arr.Arr.u32_zero_from(d, W.wcurcell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wcurcell(c, g), hfit, hwt, WC.wc_lt_wit(c, g, hlay))
  +hzw : {Arr.Arr.u32_zero_from(d, W.wwrapcell(c, g)) == True{} : Bool} =
    WC.zf_wit(d, c, g, W.wwrapcell(c, g), hfit, hwt, WC.ww_lt_wit(c, g, hlay))
  +hne : {U32.is_eq(W.wwrapcell(c, g), W.wcurcell(c, g)) == False{} : Bool} =
    WC.ww_ne_wc(c, g, hlay)
  Equal.trans(U32, EV.EV.vget(WC.cwv(m, c, g, w), W.wcurcell(c, g)),
    EV.EV.vget(EV.EV.vset(WC.tclrv(U32.to_nat(G.tt_size(c)), m,
      G.off_tt(c, g)), W.wcurcell(c, g), 0), W.wcurcell(c, g)), 0,
    EV.EV.vget_vset_diff(d, EV.EV.vset(
        WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
        W.wcurcell(c, g), 0), W.wwrapcell(c, g), W.wcurcell(c, g), U32.inc(w),
      EV.EV.tdepth_vset(d,
        WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
        W.wcurcell(c, g), 0, hzt), hlt, hzw, hzc, hne),
    EV.EV.vget_vset_same(d,
      WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
      W.wcurcell(c, g), 0, hzt))

# The clear leaves the result cell alone: it is a qgen cell, above the table.
def WC.cwv_res(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +w: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool}) ->
  {EV.EV.vget(WC.cwv(m, c, g, w), W.wrescell(c, g))
   == EV.EV.vget(m, W.wrescell(c, g)) : U32}:
  +hq1 : {Nat.is_lt(U32.to_nat(U32.add(G.off_qgen(c, g), 615)),
                    U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    WC.qgen_cell_lt_total(c, g, 615, hlay, {==}, hwt)
  +hxpow : {Nat.is_lt(U32.to_nat(W.wrescell(c, g)), FT.FT.pow2(d))
            == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(W.wrescell(c, g)),
      U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d), hq1,
      NatProof.Nat.is_le_of_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d),
        hfit))
  +hxE : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                            U32.to_nat(G.tt_size(c))),
                   U32.to_nat(W.wrescell(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_qgen(c, g)),
      U32.to_nat(W.wrescell(c, g)), WC.tt_end_le_qgen(c, g, hlay),
      WC.qgen_le_cell(c, g, 615, hlay, {==}))
  WC.cwv_above(d, c, g, m, w, W.wrescell(c, g), hdm, hlay, hlt, hfit, hwt,
    hxpow, hxE, WC.wr_ne_wc(c, g, hlay), WC.wr_ne_ww(c, g, hlay))

# The clear leaves the wrap counter cell at its next value.
def WC.cwv_wrap(+d: Nat, +c: U32, +g: U32, +m: EV.EV.Tr, +w: U32,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool}) ->
  {EV.EV.vget(WC.cwv(m, c, g, w), W.wwrapcell(c, g)) == U32.inc(w) : U32}:
  +hzt : EV.EV.TDepth(d,
      WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g))) =
    WC.tclrv_depth(d, U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g), hdm)
  EV.EV.vget_vset_same(d, EV.EV.vset(
      WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
      W.wcurcell(c, g), 0), W.wwrapcell(c, g), U32.inc(w),
    EV.EV.tdepth_vset(d,
      WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)),
      W.wcurcell(c, g), 0, hzt))

# ---------------------------------------------------------------------------
# The retry at cursor 0: the arena fit and the destination facts
# ---------------------------------------------------------------------------

# `a + (b + 1) == (a + b) + 1`.
def WC.add_succ_r(a: Nat, +b: Nat) ->
  {Nat.add(a, Nat.add(b, 1n)) == Nat.add(Nat.add(a, b), 1n) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => Nat.add(1n, x),
        Nat.add(p, Nat.add(b, 1n)), Nat.add(Nat.add(p, b), 1n),
        WC.add_succ_r(p, b))

# `a < a + 1`.
def WC.lt_add_one_r(a: Nat) -> {Nat.is_lt(a, Nat.add(a, 1n)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      WC.lt_add_one_r(p)

def WC.dst_zero(+c: U32, +g: U32) -> {WC.dst(c, g, 0) == G.off_wit(c, g) : U32}:
  WTT.TW.u32_add_zero_r(G.off_wit(c, g))

def WC.dst0_nat(+c: U32, +g: U32) ->
  {U32.to_nat(WC.dst(c, g, 0)) == U32.to_nat(G.off_wit(c, g)) : Nat}:
  Equal.cong(U32, Nat, U32.to_nat, WC.dst(c, g, 0), G.off_wit(c, g),
    WC.dst_zero(c, g))

# `N + 1 <= wit_size` puts the copy at cursor 0 inside the arena.
def WC.pd_wrap(+d: Nat, +c: U32, +g: U32, +N: Nat,
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool}) ->
  Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                          FT.FT.pow2(d)) == True{} : Bool},
    {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
               U32.to_nat(G.total_size(c, g))) == True{} : Bool}>:
  +W : Nat = U32.to_nat(G.off_wit(c, g))
  +S : Nat = U32.to_nat(G.wit_size(c))
  +T : Nat = U32.to_nat(G.total_size(c, g))
  +D : Nat = U32.to_nat(WC.dst(c, g, 0))
  +eD : {D == W : Nat} = WC.dst0_nat(c, g)
  +h1 : {Nat.is_le(Nat.add(W, Nat.add(N, 1n)), Nat.add(W, S)) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.add(N, 1n), S, W, hNwit)
  +e1 : {Nat.add(W, Nat.add(N, 1n)) == Nat.add(Nat.add(W, N), 1n) : Nat} =
    WC.add_succ_r(W, N)
  +h2 : {Nat.is_le(Nat.add(Nat.add(W, N), 1n), Nat.add(W, S)) == True{}
         : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.add(Nat.add(W, N), 1n), Nat.add(W, S)),
      Nat.is_le(Nat.add(W, Nat.add(N, 1n)), Nat.add(W, S)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.add(W, S)),
        Nat.add(Nat.add(W, N), 1n), Nat.add(W, Nat.add(N, 1n)),
        Equal.sym(Nat, Nat.add(W, Nat.add(N, 1n)),
          Nat.add(Nat.add(W, N), 1n), e1)),
      h1)
  +eT : {Nat.add(W, S) == T : Nat} =
    Equal.sym(Nat, T, Nat.add(W, S), GL.GL.off_wit_nat(c, g, hlay))
  +h3 : {Nat.is_le(Nat.add(Nat.add(W, N), 1n), T) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.add(Nat.add(W, N), 1n), T),
      Nat.is_le(Nat.add(Nat.add(W, N), 1n), Nat.add(W, S)), True{},
      Equal.sym(Bool, Nat.is_le(Nat.add(Nat.add(W, N), 1n), Nat.add(W, S)),
        Nat.is_le(Nat.add(Nat.add(W, N), 1n), T),
        Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(Nat.add(W, N), 1n), z),
          Nat.add(W, S), T, eT)),
      h2)
  +eDN : {Nat.add(Nat.add(D, N), 1n) == Nat.add(Nat.add(W, N), 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, N), 1n), D, W, eD)
  +pd2 : {Nat.is_le(Nat.add(Nat.add(D, N), 1n), T) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.add(Nat.add(D, N), 1n), T),
      Nat.is_le(Nat.add(Nat.add(W, N), 1n), T), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(z, T),
        Nat.add(Nat.add(D, N), 1n), Nat.add(Nat.add(W, N), 1n), eDN),
      h3)
  +h3pow : {Nat.is_lt(Nat.add(Nat.add(W, N), 1n), FT.FT.pow2(d)) == True{}
            : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(Nat.add(W, N), 1n), T, FT.FT.pow2(d),
      h3, hfit)
  +hsucc : {Nat.is_lt(Nat.add(W, N), Nat.add(Nat.add(W, N), 1n)) == True{}
            : Bool} =
    WC.lt_add_one_r(Nat.add(W, N))
  +hWN : {Nat.is_lt(Nat.add(W, N), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(W, N), Nat.add(Nat.add(W, N), 1n),
      FT.FT.pow2(d), hsucc,
      NatProof.Nat.is_le_of_lt(Nat.add(Nat.add(W, N), 1n), FT.FT.pow2(d),
        h3pow))
  +eDN2 : {Nat.add(D, N) == Nat.add(W, N) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, N), D, W, eD)
  +pd1 : {Nat.is_lt(Nat.add(D, N), FT.FT.pow2(d)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(Nat.add(D, N), FT.FT.pow2(d)),
      Nat.is_lt(Nat.add(W, N), FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
        Nat.add(D, N), Nat.add(W, N), eDN2),
      hWN)
  Arr.DPair{pd1, pd2}

# The destination at cursor 0 is below 2^30.
def WC.dst0_lt30(+c: U32, +g: U32,
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool}) ->
  {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool}:
  +eD : {U32.to_nat(WC.dst(c, g, 0)) == U32.to_nat(G.off_wit(c, g)) : Nat} =
    WC.dst0_nat(c, g)
  +h1 : {Nat.is_lt(U32.to_nat(WC.dst(c, g, 0)),
                   U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(WC.dst(c, g, 0)), U32.to_nat(G.total_size(c, g))),
      Nat.is_lt(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.total_size(c, g))),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(G.total_size(c, g))),
        U32.to_nat(WC.dst(c, g, 0)), U32.to_nat(G.off_wit(c, g)), eD),
      hwt)
  WC.u32_lt_of_nat(WC.dst(c, g, 0), 1073741824,
    NatProof.Nat.is_lt_le_trans(U32.to_nat(WC.dst(c, g, 0)),
      U32.to_nat(G.total_size(c, g)), U32.to_nat(1073741824), h1,
      NatProof.Nat.is_le_of_lt(U32.to_nat(G.total_size(c, g)),
        U32.to_nat(1073741824),
        WC.nat_lt_of_u32(G.total_size(c, g), 1073741824, htot30))))

# ---------------------------------------------------------------------------
# The wrap run: phases 2, 8, then the copy retried at cursor 0
# ---------------------------------------------------------------------------
#
# The statement of one step of the wrap path: the run returns `r`, the call is
# the given `W.wcp_go`, and the guarded view is the finished copy. The phase,
# index, destination and cursor are parameters so the step lemmas can transport
# the code's arithmetic expressions to constants.

def WC.WG2(+fuel: Nat, +ph: U32, +i: U32, +src: U32, +dst: U32, +n: U32,
    +cur: U32, +hint: U32, +c: U32, +g: U32, -rp: Array<U32> & U32,
    r: Array<U32>, +fv: EV.EV.Tr) -> Type:
  {r == W.wcp_go(fuel, ph, i, src, dst, n, cur, hint, c, g, rp) : Array<U32>}
  & WC.Sound<EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
      {EV.EV.view(r) == fv : EV.EV.Tr}>

# The phase-0 call ignores the destination and cursor it is handed.
def WC.wcp0_ignore2(+fuel: Nat, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +dst1: U32, +cur1: U32, +dst2: U32, +cur2: U32,
    rp: Array<U32> & U32) ->
  {W.wcp_go(fuel, 0, 0, src, dst1, n, cur1, hint, c, g, rp)
   == W.wcp_go(fuel, 0, 0, src, dst2, n, cur2, hint, c, g, rp) : Array<U32>}:
  (a2, +v) = rp
  WC.wcp0_ignore(fuel, src, n, hint, c, g, dst1, cur1, dst2, cur2, a2, v)



# Phase 0 with the pair's cursor value already in hand: the same steps as
# `WC.nw_p0` without the cursor read.
def WC.p0_pair(+f: Nat, +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32,
    +N: Nat, +v: U32, +d: Nat, +m: EV.EV.Tr, +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwc: {EV.EV.vget(m, W.wcurcell(c, g)) == v : U32},
    +hwr0: {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hroom: {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 0
             : U32},
    a2: Array<U32>, +ev2: {EV.EV.view(a2) == m : EV.EV.Tr}) ->
  Sigma<&1, &1, Array<U32>, r =>
    WC.WG2(1n+f, 0, 0, src, 0, n, 0, hint, c, g, (a2, v), r,
      WC.nwv(m, src, c, g, n, hint, v))>:
  +room : U32 = U32.sub(1, A.ge01(U32.add(U32.add(v, n), 1),
    U32.inc(G.wit_size(c))))
  +eroom : {room == 1 : U32} =
    Equal.trans(U32, room, U32.sub(1, 0), 1,
      Equal.cong(U32, U32, x => U32.sub(1, x),
        A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))), 0, hroom),
      {==})
  +ephs : {1 == A.sel(room, 1, 2) : U32} =
    Equal.sym(U32, A.sel(room, 1, 2), 1,
      Equal.trans(U32, A.sel(room, 1, 2), A.sel(1, 1, 2), 1,
        Equal.cong(U32, U32, x => A.sel(x, 1, 2), room, 1, eroom),
        FA.FA.sel_true(1, 2)))
  +edst : {WC.dst(c, g, v)
           == A.sel(room, U32.add(G.off_wit(c, g), v), 0) : U32} =
    Equal.sym(U32, A.sel(room, U32.add(G.off_wit(c, g), v), 0),
      WC.dst(c, g, v),
      Equal.trans(U32, A.sel(room, U32.add(G.off_wit(c, g), v), 0),
        A.sel(1, U32.add(G.off_wit(c, g), v), 0), WC.dst(c, g, v),
        Equal.cong(U32, U32,
          x => A.sel(x, U32.add(G.off_wit(c, g), v), 0), room, 1, eroom),
        FA.FA.sel_true(U32.add(G.off_wit(c, g), v), 0)))
  +eidx : {A.sel(room, src, 0) == src : U32} =
    Equal.trans(U32, A.sel(room, src, 0), A.sel(1, src, 0), src,
      Equal.cong(U32, U32, x => A.sel(x, src, 0), room, 1, eroom),
      FA.FA.sel_true(src, 0))
  WTT.TW.read_use(
    q => Sigma<&1, &1, Array<U32>, r =>
      WC.NFin(f, A.sel(room, 1, 2), src, room,
        A.sel(room, U32.add(G.off_wit(c, g), v), 0), n, v, v, hint, c, g,
        q, r, m)>,
    a2, A.sel(room, src, 0), m, ev2,
    a3 => +w => e3 => ev3 => ew3 =>
      %ephs : Sigma<&1, &1, Array<U32>, r =>
        WC.NFin(f, _, src, room,
          A.sel(room, U32.add(G.off_wit(c, g), v), 0), n, v, v, hint, c, g,
          (a3, w), r, m)>
      %edst : Sigma<&1, &1, Array<U32>, r =>
        WC.NFin(f, 1, src, room, _, n, v, v, hint, c, g, (a3, w), r, m)>
      +eadd : {U32.add(src, U32.from_nat(0n)) == A.sel(room, src, 0) : U32} =
        Equal.trans(U32, U32.add(src, U32.from_nat(0n)), src,
          A.sel(room, src, 0), WTT.TW.u32_add_zero_r(src),
          Equal.sym(U32, A.sel(room, src, 0), src, eidx))
      +evg : {EV.EV.vget(m, A.sel(room, src, 0))
              == EV.EV.vget(m, U32.add(src, U32.from_nat(0n))) : U32} =
        Equal.cong(U32, U32, x => EV.EV.vget(m, x), A.sel(room, src, 0),
          U32.add(src, U32.from_nat(0n)),
          Equal.sym(U32, U32.add(src, U32.from_nat(0n)),
            A.sel(room, src, 0), eadd))
      +ewz : {w == EV.EV.vget(m, U32.add(src, U32.from_nat(0n))) : U32} =
        %evg : {w == _ : U32}
        ew3
      WC.nw_go(f, P1{}, 0, src, n, v, hint, c, g, 0n, N, d, m, hdm, hlay,
        hlt, hfit, hsrc30, hn30, hnN, hcur30, hdst30, hwt, hwc, hwr0, hsq,
        pdN, psN, a3, w, U32.is_ge(U32.inc(0), n), {==},
        Arr.DPair{ev3,
          Arr.DPair{ewz,
            Arr.DPair{{==},
              Arr.DPair{hNpos,
                Arr.DPair{{==}, {==}}}}}}))

# The copy retried at cursor 0 after the clear.
def WC.wrap_retry(+f4: Nat, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +N: Nat, +d: Nat, +m5: EV.EV.Tr, a7: Array<U32>,
    +ev7: {EV.EV.view(a7) == m5 : EV.EV.Tr},
    +hm5: EV.EV.TDepth(d, m5),
    +hwc5: {EV.EV.vget(m5, W.wcurcell(c, g)) == 0 : U32},
    +hwr5: {EV.EV.vget(m5, W.wrescell(c, g)) == 0 : U32},
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pd0: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hroom0: {A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))) == 0
              : U32},
    +hdst30z: {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool},
    +hcur30z: {U32.is_lt(0, 1073741824) == True{} : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    WC.WG2(1n+f4, 0, 0, src, 0, n, 0, hint, c, g,
      Array.get(U32, a7, W.wcurcell(c, g)), r,
      WC.nwv(m5, src, c, g, n, hint, 0))>:
  WTT.TW.read_use(
    q => Sigma<&1, &1, Array<U32>, r =>
      WC.WG2(1n+f4, 0, 0, src, 0, n, 0, hint, c, g, q, r,
        WC.nwv(m5, src, c, g, n, hint, 0))>,
    a7, W.wcurcell(c, g), m5, ev7,
    a8 => w8 => e8 => ev8 => ew8 =>
      %Equal.cong(U32, Array<U32> & U32, z => (a8, z), 0, w8,
          Equal.sym(U32, w8, 0,
            Equal.trans(U32, w8, EV.EV.vget(m5, W.wcurcell(c, g)), 0, ew8,
              hwc5)))
        : Sigma<&1, &1, Array<U32>, r =>
            WC.WG2(1n+f4, 0, 0, src, 0, n, 0, hint, c, g, _, r,
              WC.nwv(m5, src, c, g, n, hint, 0))>
      WC.p0_pair(f4, src, n, hint, c, g, N, 0, d, m5, hm5, hlay, hlt, hfit,
        hsrc30, hn30, hnN, hNpos, hcur30z, hdst30z, hwt, hwc5, hwr5, hsq, pd0,
        psN, hroom0, a8, ev8))

# The clear, the two cursor writes, then the run from cursor 0. The fuel is
# split at the top so both branches can open the code's phase 8.
def WC.wrap_p8(+f8: Nat, +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32,
    +N: Nat, +cur: U32, +d: Nat, +m: EV.EV.Tr, +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwr0: {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pd0: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hroom0: {A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))) == 0
              : U32},
    +hdst30z: {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool},
    +hcur30z: {U32.is_lt(0, 1073741824) == True{} : Bool},
    +w4: U32,
    a4: Array<U32>, +ev4: {EV.EV.view(a4) == m : EV.EV.Tr}) ->
  Sigma<&1, &1, Array<U32>, r =>
    WC.WG2(1n+f8, 8, 0, src, 0, n, cur, hint, c, g, (a4, w4), r,
      WC.nwv(WC.cwv(m, c, g, w4), src, c, g, n, hint, 0))>:
  match f8:
    case 0n:
      # Fuel runs out after the clear: the pair read is the last value.
      WC.tclear_use(
        d5 => Sigma<&1, &1, Array<U32>, r =>
          WC.WG2(0n, 0, 0, src, 0, n, 0, hint, c, g,
            Array.get(U32, Array.set(U32, Array.set(U32, d5,
              W.wcurcell(c, g), 0), W.wwrapcell(c, g), U32.inc(w4)),
              W.wcurcell(c, g)), r,
            WC.nwv(WC.cwv(m, c, g, w4), src, c, g, n, hint, 0))>,
        a4, c, g, m, ev4,
        c5 => ec5 => evc5 =>
          WTT.TW.set_use(
            d6 => Sigma<&1, &1, Array<U32>, r =>
              WC.WG2(0n, 0, 0, src, 0, n, 0, hint, c, g,
                Array.get(U32, Array.set(U32, d6, W.wwrapcell(c, g),
                  U32.inc(w4)), W.wcurcell(c, g)), r,
                WC.nwv(WC.cwv(m, c, g, w4), src, c, g, n, hint, 0))>,
            c5, W.wcurcell(c, g), 0,
            WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)), evc5,
            c6 => ec6 => evc6 =>
              WTT.TW.set_use(
                d7 => Sigma<&1, &1, Array<U32>, r =>
                  WC.WG2(0n, 0, 0, src, 0, n, 0, hint, c, g,
                    Array.get(U32, d7, W.wcurcell(c, g)), r,
                    WC.nwv(WC.cwv(m, c, g, w4), src, c, g, n, hint, 0))>,
                c6, W.wwrapcell(c, g), U32.inc(w4),
                EV.EV.vset(WC.tclrv(U32.to_nat(G.tt_size(c)), m,
                  G.off_tt(c, g)), W.wcurcell(c, g), 0), evc6,
                c7 => ec7 => evc7 =>
                  WTT.TW.read_use(
                    q => Sigma<&1, &1, Array<U32>, r =>
                      WC.WG2(0n, 0, 0, src, 0, n, 0, hint, c, g, q, r,
                        WC.nwv(WC.cwv(m, c, g, w4), src, c, g, n, hint, 0))>,
                    c7, W.wcurcell(c, g), WC.cwv(m, c, g, w4), evc7,
                    a8 => w8 => e8 => ev8 => ew8 =>
                      hz : {EV.EV.vget(EV.EV.view(a8), W.wrescell(c, g)) == 0
                             : U32} =
                        Equal.trans(U32,
                          EV.EV.vget(EV.EV.view(a8), W.wrescell(c, g)),
                          EV.EV.vget(WC.cwv(m, c, g, w4),
                            W.wrescell(c, g)), 0,
                          Equal.cong(EV.EV.Tr, U32,
                            z => EV.EV.vget(z, W.wrescell(c, g)),
                            EV.EV.view(a8), WC.cwv(m, c, g, w4), ev8),
                          Equal.trans(U32,
                            EV.EV.vget(WC.cwv(m, c, g, w4),
                              W.wrescell(c, g)),
                            EV.EV.vget(m, W.wrescell(c, g)), 0,
                            WC.cwv_res(d, c, g, m, w4, hdm, hlay, hlt, hfit,
                              hwt), hwr0))
                      (a8, ({==}, WC.sound_zero(
                        EV.EV.vget(EV.EV.view(a8), W.wrescell(c, g)),
                        {EV.EV.view(a8) == WC.nwv(WC.cwv(m, c, g, w4), src, c,
                           g, n, hint, 0) : EV.EV.Tr}, hz)))))))
    case 1n++f4:
      # The copy retried at cursor 0.
      WC.tclear_use(
        d5 => Sigma<&1, &1, Array<U32>, r =>
          WC.WG2(1n+f4, 0, 0, src, 0, n, 0, hint, c, g,
            Array.get(U32, Array.set(U32, Array.set(U32, d5,
              W.wcurcell(c, g), 0), W.wwrapcell(c, g), U32.inc(w4)),
              W.wcurcell(c, g)), r,
            WC.nwv(WC.cwv(m, c, g, w4), src, c, g, n, hint, 0))>,
        a4, c, g, m, ev4,
        c5 => ec5 => evc5 =>
          WTT.TW.set_use(
            d6 => Sigma<&1, &1, Array<U32>, r =>
              WC.WG2(1n+f4, 0, 0, src, 0, n, 0, hint, c, g,
                Array.get(U32, Array.set(U32, d6, W.wwrapcell(c, g),
                  U32.inc(w4)), W.wcurcell(c, g)), r,
                WC.nwv(WC.cwv(m, c, g, w4), src, c, g, n, hint, 0))>,
            c5, W.wcurcell(c, g), 0,
            WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)), evc5,
            c6 => ec6 => evc6 =>
              WTT.TW.set_use(
                d7 => Sigma<&1, &1, Array<U32>, r =>
                  WC.WG2(1n+f4, 0, 0, src, 0, n, 0, hint, c, g,
                    Array.get(U32, d7, W.wcurcell(c, g)), r,
                    WC.nwv(WC.cwv(m, c, g, w4), src, c, g, n, hint, 0))>,
                c6, W.wwrapcell(c, g), U32.inc(w4),
                EV.EV.vset(WC.tclrv(U32.to_nat(G.tt_size(c)), m,
                  G.off_tt(c, g)), W.wcurcell(c, g), 0), evc6,
                c7 => ec7 => evc7 =>
                  WC.wrap_retry(f4, src, n, hint, c, g, N, d,
                    WC.cwv(m, c, g, w4), c7, evc7,
                    WC.cwv_depth(d, m, c, g, w4, hdm),
                    WC.cwv_cur(d, c, g, m, w4, hdm, hlay, hlt, hfit, hwt),
                    Equal.trans(U32,
                      EV.EV.vget(WC.cwv(m, c, g, w4), W.wrescell(c, g)),
                      EV.EV.vget(m, W.wrescell(c, g)), 0,
                      WC.cwv_res(d, c, g, m, w4, hdm, hlay, hlt, hfit, hwt),
                      hwr0),
                    hlay, hlt, hfit, hsrc30, hn30, hnN, hNpos, hwt, hsq, pd0,
                    psN, hroom0, hdst30z, hcur30z))))

# Phase 2: read the wrap counter and hand over to phase 8.
def WC.wrap_p2(+f2: Nat, +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32,
    +N: Nat, +cur: U32, +d: Nat, +m: EV.EV.Tr, +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwr0: {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pd0: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hroom0: {A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))) == 0
              : U32},
    +hdst30z: {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool},
    +hcur30z: {U32.is_lt(0, 1073741824) == True{} : Bool},
    +w3: U32, a3: Array<U32>, +ev3: {EV.EV.view(a3) == m : EV.EV.Tr}) ->
  Sigma<&1, &1, Array<U32>, r =>
    WC.WG2(f2, 2, 0, src, 0, n, cur, hint, c, g, (a3, w3), r,
      WC.nwv(WC.cwv(m, c, g, EV.EV.vget(m, W.wwrapcell(c, g))), src, c, g,
        n, hint, 0))>:
  match f2:
    case 0n:
      (a3, ({==}, WC.sound_zero(
        EV.EV.vget(EV.EV.view(a3), W.wrescell(c, g)),
        {EV.EV.view(a3)
         == WC.nwv(WC.cwv(m, c, g, EV.EV.vget(m, W.wwrapcell(c, g))), src, c,
              g, n, hint, 0) : EV.EV.Tr},
        Equal.trans(U32, EV.EV.vget(EV.EV.view(a3), W.wrescell(c, g)),
          EV.EV.vget(m, W.wrescell(c, g)), 0,
          Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, W.wrescell(c, g)),
            EV.EV.view(a3), m, ev3), hwr0))))
    case 1n++f8:
      match f8:
        case 0n:
          # The counter read is the last value: no witness.
          WTT.TW.read_use(
            q => Sigma<&1, &1, Array<U32>, r =>
              WC.WG2(0n, 8, 0, src, 0, n, cur, hint, c, g, q, r,
                WC.nwv(WC.cwv(m, c, g, EV.EV.vget(m, W.wwrapcell(c, g))), src,
                  c, g, n, hint, 0))>,
            a3, W.wwrapcell(c, g), m, ev3,
            a4 => w4 => e4 => ev4 => ew4 =>
              (a4, ({==}, WC.sound_zero(
                EV.EV.vget(EV.EV.view(a4), W.wrescell(c, g)),
                {EV.EV.view(a4)
                 == WC.nwv(WC.cwv(m, c, g, EV.EV.vget(m, W.wwrapcell(c, g))),
                      src, c, g, n, hint, 0) : EV.EV.Tr},
                Equal.trans(U32, EV.EV.vget(EV.EV.view(a4), W.wrescell(c, g)),
                  EV.EV.vget(m, W.wrescell(c, g)), 0,
                  Equal.cong(EV.EV.Tr, U32,
                    z => EV.EV.vget(z, W.wrescell(c, g)),
                    EV.EV.view(a4), m, ev4), hwr0)))))
        case 1n++f8b:
          WTT.TW.read_use(
            q => Sigma<&1, &1, Array<U32>, r =>
              WC.WG2(f8, 8, 0, src, 0, n, cur, hint, c, g, q, r,
                WC.nwv(WC.cwv(m, c, g, EV.EV.vget(m, W.wwrapcell(c, g))), src,
                  c, g, n, hint, 0))>,
            a3, W.wwrapcell(c, g), m, ev3,
            a4 => w4 => e4 => ev4 => ew4 =>
              %Equal.cong(U32, EV.EV.Tr,
                  x => WC.nwv(WC.cwv(m, c, g, x), src, c, g, n, hint, 0),
                  w4, EV.EV.vget(m, W.wwrapcell(c, g)), ew4)
                : Sigma<&1, &1, Array<U32>, r =>
                    WC.WG2(f8, 8, 0, src, 0, n, cur, hint, c, g, (a4, w4), r,
                      _)>
              WC.wrap_p8(f8b, src, n, hint, c, g, N, cur, d, m, hdm, hlay, hlt,
                hfit, htot30, hsrc30, hn30, hnN, hNpos, hwt, hwr0, hsq, pd0,
                psN, hroom0, hdst30z, hcur30z, w4, a4, ev4))

# Phase 0 on the wrap path: the arena is full, so the run clears the table and
# retries at cursor 0. The pair's value is the cursor.
def WC.wrap_p0(+fuel: Nat, +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32,
    +N: Nat, +v: U32, +d: Nat, +m: EV.EV.Tr, +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwr0: {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pd0: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hroom0: {A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))) == 0
              : U32},
    +hdst30z: {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool},
    +hcur30z: {U32.is_lt(0, 1073741824) == True{} : Bool},
    +hroom1: {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 1
              : U32},
    a2: Array<U32>, +ev2: {EV.EV.view(a2) == m : EV.EV.Tr}) ->
  Sigma<&1, &1, Array<U32>, r =>
    WC.WG2(fuel, 0, 0, src, 0, n, 0, hint, c, g, (a2, v), r,
      WC.nwv(WC.cwv(m, c, g, EV.EV.vget(m, W.wwrapcell(c, g))), src, c, g,
        n, hint, 0))>:
  match fuel:
    case 0n:
      (a2, ({==}, WC.sound_zero(
        EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)),
        {EV.EV.view(a2)
         == WC.nwv(WC.cwv(m, c, g, EV.EV.vget(m, W.wwrapcell(c, g))), src, c,
              g, n, hint, 0) : EV.EV.Tr},
        Equal.trans(U32, EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)),
          EV.EV.vget(m, W.wrescell(c, g)), 0,
          Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, W.wrescell(c, g)),
            EV.EV.view(a2), m, ev2), hwr0))))
    case 1n++f1:
      +room : U32 = U32.sub(1, A.ge01(U32.add(U32.add(v, n), 1),
        U32.inc(G.wit_size(c))))
      +eroom : {room == 0 : U32} =
        Equal.trans(U32, room, U32.sub(1, 1), 0,
          Equal.cong(U32, U32, x => U32.sub(1, x),
            A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))), 1,
            hroom1), {==})
      +esel2 : {A.sel(room, 1, 2) == 2 : U32} =
        Equal.trans(U32, A.sel(room, 1, 2), A.sel(0, 1, 2), 2,
          Equal.cong(U32, U32, x => A.sel(x, 1, 2), room, 0, eroom),
          FA.FA.sel_false(1, 2))
      +eseld : {A.sel(room, U32.add(G.off_wit(c, g), v), 0) == 0 : U32} =
        Equal.trans(U32, A.sel(room, U32.add(G.off_wit(c, g), v), 0),
          A.sel(0, U32.add(G.off_wit(c, g), v), 0), 0,
          Equal.cong(U32, U32, x => A.sel(x, U32.add(G.off_wit(c, g), v), 0),
            room, 0, eroom),
          FA.FA.sel_false(U32.add(G.off_wit(c, g), v), 0))
      +eseli : {A.sel(room, src, 0) == 0 : U32} =
        Equal.trans(U32, A.sel(room, src, 0), A.sel(0, src, 0), 0,
          Equal.cong(U32, U32, x => A.sel(x, src, 0), room, 0, eroom),
          FA.FA.sel_false(src, 0))
      %Equal.sym(U32, A.sel(room, 1, 2), 2, esel2)
        : Sigma<&1, &1, Array<U32>, r =>
            WC.WG2(f1, _, 0, src, A.sel(room, U32.add(G.off_wit(c, g), v), 0),
              n, v, hint, c, g, Array.get(U32, a2, A.sel(room, src, 0)), r,
              WC.nwv(WC.cwv(m, c, g, EV.EV.vget(m, W.wwrapcell(c, g))), src,
                c, g, n, hint, 0))>
      %Equal.sym(U32, A.sel(room, U32.add(G.off_wit(c, g), v), 0), 0, eseld)
        : Sigma<&1, &1, Array<U32>, r =>
            WC.WG2(f1, 2, 0, src, _, n, v, hint, c, g,
              Array.get(U32, a2, A.sel(room, src, 0)), r,
              WC.nwv(WC.cwv(m, c, g, EV.EV.vget(m, W.wwrapcell(c, g))), src,
                c, g, n, hint, 0))>
      %Equal.sym(U32, A.sel(room, src, 0), 0, eseli)
        : Sigma<&1, &1, Array<U32>, r =>
            WC.WG2(f1, 2, 0, src, 0, n, v, hint, c, g,
              Array.get(U32, a2, _), r,
              WC.nwv(WC.cwv(m, c, g, EV.EV.vget(m, W.wwrapcell(c, g))), src,
                c, g, n, hint, 0))>
      WTT.TW.read_use(
        q => Sigma<&1, &1, Array<U32>, r =>
          WC.WG2(f1, 2, 0, src, 0, n, v, hint, c, g, q, r,
            WC.nwv(WC.cwv(m, c, g, EV.EV.vget(m, W.wwrapcell(c, g))), src, c,
              g, n, hint, 0))>,
        a2, 0, m, ev2,
        a3 => w3 => e3 => ev3 => ew3 =>
          WC.wrap_p2(f1, src, n, hint, c, g, N, v, d, m, hdm, hlay, hlt, hfit,
            htot30, hsrc30, hn30, hnN, hNpos, hwt, hwr0, hsq, pd0, psN, hroom0,
            hdst30z, hcur30z, w3, a3, ev3))


# The wrap decision as a `ge01` value.
def WC.room_of_ge(+a: U32, +b: U32,
    +hla: {U32.is_lt(a, 2147483648) == True{} : Bool},
    +hlb: {U32.is_lt(b, 2147483648) == True{} : Bool},
    +h: {U32.is_ge(a, b) == True{} : Bool}) ->
  {A.ge01(a, b) == 1 : U32}:
  Equal.trans(U32, A.ge01(a, b), FA.FA.b01(U32.is_ge(a, b)), 1,
    FA.FA.ge01_eq(a, b, hla, hlb),
    Equal.cong(Bool, U32, x => FA.FA.b01(x), U32.is_ge(a, b), True{}, h))

def WC.room_of_notge(+a: U32, +b: U32,
    +hla: {U32.is_lt(a, 2147483648) == True{} : Bool},
    +hlb: {U32.is_lt(b, 2147483648) == True{} : Bool},
    +h: {U32.is_ge(a, b) == False{} : Bool}) ->
  {A.ge01(a, b) == 0 : U32}:
  Equal.trans(U32, A.ge01(a, b), FA.FA.b01(U32.is_ge(a, b)), 0,
    FA.FA.ge01_eq(a, b, hla, hlb),
    Equal.cong(Bool, U32, x => FA.FA.b01(x), U32.is_ge(a, b), False{}, h))

# Transport the wrapped run to the call `W.wcopy` makes.
def WC.wcopy_wrap_rebind(a: Array<U32>, -a0: Array<U32>, +src: U32, +n: U32,
    +hint: U32, +c: U32, +g: U32, -a2: Array<U32>, +v: U32,
    +ep: {(a2, v) == Array.get(U32, a0, W.wcurcell(c, g))
          : Array<U32> & U32},
    +ecall: {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0,
                  src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>},
    +m0: EV.EV.Tr,
    s: Sigma<&1, &1, Array<U32>, r =>
      {r == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0, src, 0,
              n, 0, hint, c, g, (a2, v)) : Array<U32>}
      & WC.Sound<EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
          {EV.EV.view(r)
           == WC.nwv(WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src,
                c, g, n, hint, 0) : EV.EV.Tr}>>) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>}
    & WC.Sound<EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
        {EV.EV.view(r)
         == WC.nwv(WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c,
              g, n, hint, 0) : EV.EV.Tr}>>:
  (r, facts) = s
  (er0, sound) = facts
  +F : Nat = Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n)
  +er2 : {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>} =
    %Equal.sym(Array<U32>, W.wcopy(a, src, n, hint, c, g),
        W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, (a2, v)), ecall)
      : {r == _ : Array<U32>}
    er0
  (r, (er2, sound))

# ---------------------------------------------------------------------------
# Bounds below the sign bit
# ---------------------------------------------------------------------------
#
# The fit test calls `A.ge01`, which reduces to the comparison of its operands
# only when both are below `2^31` (`FA.ge01_eq`). The cursor, the source run and
# the arena sizes are all below `2^30`, so their sums and successors stay below
# `2^31`. The lemmas below turn the `2^30` bounds into those `2^31` bounds
# through `FU.u32_add_nat`, so no large power of two is ever formed as a Nat in
# a type.

def WC.one_nat() -> {U32.to_nat(1) == 1n : Nat}:
  {==}

# `a + 1 <= b` when `a < b`.
def WC.succ_le_of_lt(a: Nat, b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, 1n), b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_le(Nat.add(0n, 1n), 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 0n 1n++bp:
      match bp:
        case 0n:
          {==}
        case 1n++bq:
          {==}
    case 1n++ap 0n:
      Empty.absurd({Nat.is_le(Nat.add(1n+ap, 1n), 0n) == True{} : Bool},
        NatProof.Nat.not_lt_zero(1n+ap, h))
    case 1n++ap 1n++bp:
      NatProof.Nat.is_le_succ(Nat.add(ap, 1n), bp,
        WC.succ_le_of_lt(ap, bp, h))

# `a < b + 1` when `a <= b`.
def WC.lt_succ_of_le(+a: Nat, +b: Nat,
    +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, Nat.add(b, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, Nat.add(b, 1n)),
    Nat.is_lt(a, Nat.add(1n, b)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(a, z), Nat.add(b, 1n),
      Nat.add(1n, b), NatProof.NatPrf.add_comm(b, 1n)),
    NatProof.Nat.is_lt_succ_of_le(a, b, h))

# `(x + y) + 1 < k + k` when `x < k`, `y < k` and `k` is positive.
def WC.add_add_succ_lt(+x: Nat, +y: Nat, +k: Nat,
    +hk: {Nat.is_lt(0n, k) == True{} : Bool},
    +hx: {Nat.is_lt(x, k) == True{} : Bool},
    +hy: {Nat.is_lt(y, k) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.add(x, y), 1n), Nat.add(k, k)) == True{} : Bool}:
  +hx1 : {Nat.is_le(Nat.add(x, 1n), k) == True{} : Bool} =
    WC.succ_le_of_lt(x, k, hx)
  +hy1 : {Nat.is_le(Nat.add(y, 1n), k) == True{} : Bool} =
    WC.succ_le_of_lt(y, k, hy)
  +hle : {Nat.is_le(Nat.add(Nat.add(x, 1n), Nat.add(y, 1n)), Nat.add(k, k))
          == True{} : Bool} =
    FT.FT.nat_add_le_add(Nat.add(x, 1n), k, Nat.add(y, 1n), k, hx1, hy1)
  +hylt : {Nat.is_lt(y, Nat.add(y, 1n)) == True{} : Bool} =
    WC.lt_add_one(y)
  +hstep : {Nat.is_lt(Nat.add(Nat.add(x, 1n), y),
                       Nat.add(Nat.add(x, 1n), Nat.add(y, 1n))) == True{}
            : Bool} =
    FT.FT.nat_lt_add_l(y, Nat.add(y, 1n), Nat.add(x, 1n), hylt)
  +es : {Nat.add(Nat.add(x, y), 1n) == Nat.add(Nat.add(x, 1n), y) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(x, y), 1n),
      Nat.add(x, Nat.add(y, 1n)), Nat.add(Nat.add(x, 1n), y),
      NatProof.NatPrf.add_assoc(x, y, 1n),
      Equal.trans(Nat, Nat.add(x, Nat.add(y, 1n)),
        Nat.add(x, Nat.add(1n, y)), Nat.add(Nat.add(x, 1n), y),
        Equal.cong(Nat, Nat, z => Nat.add(x, z), Nat.add(y, 1n),
          Nat.add(1n, y), NatProof.NatPrf.add_comm(y, 1n)),
        Equal.sym(Nat, Nat.add(Nat.add(x, 1n), y),
          Nat.add(x, Nat.add(1n, y)),
          NatProof.NatPrf.add_assoc(x, 1n, y))))
  +hstep2 : {Nat.is_lt(Nat.add(Nat.add(x, y), 1n),
                       Nat.add(Nat.add(x, 1n), Nat.add(y, 1n))) == True{}
             : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(Nat.add(x, y), 1n),
        Nat.add(Nat.add(x, 1n), Nat.add(y, 1n))),
      Nat.is_lt(Nat.add(Nat.add(x, 1n), y),
        Nat.add(Nat.add(x, 1n), Nat.add(y, 1n))), True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z, Nat.add(Nat.add(x, 1n), Nat.add(y, 1n))),
        Nat.add(Nat.add(x, y), 1n), Nat.add(Nat.add(x, 1n), y), es),
      hstep)
  NatProof.Nat.is_lt_le_trans(Nat.add(Nat.add(x, y), 1n),
    Nat.add(Nat.add(x, 1n), Nat.add(y, 1n)), Nat.add(k, k), hstep2, hle)

# `to_nat` of the constant `2^31` is `2^30 + 2^30`.
def WC.two31_nat() ->
  {U32.to_nat(2147483648)
   == Nat.add(U32.to_nat(1073741824), U32.to_nat(1073741824)) : Nat}:
  +ha : {U32.is_lt(1073741824, 2147483648) == True{} : Bool} = {==}
  +e : {U32.add(1073741824, 1073741824) == 2147483648 : U32} = {==}
  Equal.trans(Nat, U32.to_nat(2147483648),
    U32.to_nat(U32.add(1073741824, 1073741824)),
    Nat.add(U32.to_nat(1073741824), U32.to_nat(1073741824)),
    Equal.sym(Nat, U32.to_nat(U32.add(1073741824, 1073741824)),
      U32.to_nat(2147483648),
      Equal.cong(U32, Nat, U32.to_nat, U32.add(1073741824, 1073741824),
        2147483648, e)),
    FU.FU.u32_add_nat(1073741824, 1073741824, ha, ha))

# `(a + b) + 1 < 2^31` when `a` and `b` are below `2^30`.
def WC.sum_inc_lt31(+a: U32, +b: U32,
    +ha: {U32.is_lt(a, 1073741824) == True{} : Bool},
    +hb: {U32.is_lt(b, 1073741824) == True{} : Bool}) ->
  {U32.is_lt(U32.add(U32.add(a, b), 1), 2147483648) == True{} : Bool}:
  +K : Nat = U32.to_nat(1073741824)
  +hkU : {U32.is_lt(0, 1073741824) == True{} : Bool} = {==}
  +hk : {Nat.is_lt(0n, K) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(0n, K), Nat.is_lt(U32.to_nat(0), K), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), 0n, U32.to_nat(0), {==}),
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(0), K),
        U32.is_lt(0, 1073741824), True{},
        Equal.sym(Bool, U32.is_lt(0, 1073741824),
          Nat.is_lt(U32.to_nat(0), U32.to_nat(1073741824)),
          FU.FU.u32_is_lt_nat(0, 1073741824)),
        hkU))
  +ha31 : {U32.is_lt(a, 2147483648) == True{} : Bool} =
    GL.GL.lt31_of_lt30(a, ha)
  +hb31 : {U32.is_lt(b, 2147483648) == True{} : Bool} =
    GL.GL.lt31_of_lt30(b, hb)
  +na : {Nat.is_lt(U32.to_nat(a), K) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), K),
      U32.is_lt(a, 1073741824), True{},
      Equal.sym(Bool, U32.is_lt(a, 1073741824),
        Nat.is_lt(U32.to_nat(a), U32.to_nat(1073741824)),
        FU.FU.u32_is_lt_nat(a, 1073741824)),
      ha)
  +nb : {Nat.is_lt(U32.to_nat(b), K) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), K),
      U32.is_lt(b, 1073741824), True{},
      Equal.sym(Bool, U32.is_lt(b, 1073741824),
        Nat.is_lt(U32.to_nat(b), U32.to_nat(1073741824)),
        FU.FU.u32_is_lt_nat(b, 1073741824)),
      hb)
  +hnat : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n),
                    Nat.add(K, K)) == True{} : Bool} =
    WC.add_add_succ_lt(U32.to_nat(a), U32.to_nat(b), K, hk, na, nb)
  +ea : {U32.to_nat(U32.add(a, b))
         == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat} =
    FU.FU.u32_add_nat(a, b, ha31, hb31)
  +e31 : {U32.to_nat(2147483648) == Nat.add(K, K) : Nat} = WC.two31_nat
  +hxy : {Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)),
                    Nat.add(K, K)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(a), U32.to_nat(b)),
      Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n), Nat.add(K, K),
      WC.lt_add_one(Nat.add(U32.to_nat(a), U32.to_nat(b))),
      NatProof.Nat.is_le_of_lt(
        Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n),
        Nat.add(K, K), hnat))
  +hmidnat : {Nat.is_lt(U32.to_nat(U32.add(a, b)),
                        U32.to_nat(2147483648)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(a, b)), U32.to_nat(2147483648)),
      Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(K, K)),
      True{},
      Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(U32.add(a, b)), U32.to_nat(2147483648)),
        Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)),
          U32.to_nat(2147483648)),
        Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(K, K)),
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(2147483648)),
          U32.to_nat(U32.add(a, b)),
          Nat.add(U32.to_nat(a), U32.to_nat(b)), ea),
        Equal.cong(Nat, Bool,
          z => Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), z),
          U32.to_nat(2147483648), Nat.add(K, K), e31)),
      hxy)
  +hmid : {U32.is_lt(U32.add(a, b), 2147483648) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.add(a, b), 2147483648),
      Nat.is_lt(U32.to_nat(U32.add(a, b)), U32.to_nat(2147483648)), True{},
      FU.FU.u32_is_lt_nat(U32.add(a, b), 2147483648), hmidnat)
  +h1 : {U32.is_lt(1, 2147483648) == True{} : Bool} = {==}
  +eout : {U32.to_nat(U32.add(U32.add(a, b), 1))
           == Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(U32.add(a, b), 1)),
      Nat.add(U32.to_nat(U32.add(a, b)), U32.to_nat(1)),
      Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n),
      FU.FU.u32_add_nat(U32.add(a, b), 1, hmid, h1),
      Equal.trans(Nat,
        Nat.add(U32.to_nat(U32.add(a, b)), U32.to_nat(1)),
        Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(1)),
        Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n),
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(1)),
          U32.to_nat(U32.add(a, b)),
          Nat.add(U32.to_nat(a), U32.to_nat(b)), ea),
        Equal.cong(Nat, Nat,
          z => Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), z),
          U32.to_nat(1), 1n, WC.one_nat)))
  Equal.trans(Bool, U32.is_lt(U32.add(U32.add(a, b), 1), 2147483648),
    Nat.is_lt(U32.to_nat(U32.add(U32.add(a, b), 1)),
      U32.to_nat(2147483648)), True{},
    FU.FU.u32_is_lt_nat(U32.add(U32.add(a, b), 1), 2147483648),
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(U32.add(a, b), 1)),
        U32.to_nat(2147483648)),
      Nat.is_lt(Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n),
        U32.to_nat(2147483648)),
      True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z, U32.to_nat(2147483648)),
        U32.to_nat(U32.add(U32.add(a, b), 1)),
        Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n), eout),
      Equal.trans(Bool,
        Nat.is_lt(Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n),
          U32.to_nat(2147483648)),
        Nat.is_lt(Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n),
          Nat.add(K, K)),
        True{},
        Equal.cong(Nat, Bool,
          z => Nat.is_lt(
            Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n), z),
          U32.to_nat(2147483648), Nat.add(K, K), e31),
        hnat)))

# `inc u < 2^31` when `u` is below `2^30`.
def WC.inc_lt31(+u: U32,
    +hu: {U32.is_lt(u, 1073741824) == True{} : Bool}) ->
  {U32.is_lt(U32.inc(u), 2147483648) == True{} : Bool}:
  +h : {U32.is_lt(U32.add(U32.add(u, 0), 1), 2147483648) == True{}
        : Bool} =
    WC.sum_inc_lt31(u, 0, hu, {==})
  +e1 : {U32.add(U32.add(u, 0), 1) == U32.add(u, 1) : U32} =
    Equal.cong(U32, U32, z => U32.add(z, 1), U32.add(u, 0), u,
      WTT.TW.u32_add_zero_r(u))
  +e2 : {U32.add(u, 1) == U32.inc(u) : U32} = WC.add_one(u)
  +es : {U32.inc(u) == U32.add(U32.add(u, 0), 1) : U32} =
    Equal.trans(U32, U32.inc(u), U32.add(u, 1), U32.add(U32.add(u, 0), 1),
      Equal.sym(U32, U32.add(u, 1), U32.inc(u), e2),
      Equal.sym(U32, U32.add(U32.add(u, 0), 1), U32.add(u, 1), e1))
  Equal.trans(Bool, U32.is_lt(U32.inc(u), 2147483648),
    U32.is_lt(U32.add(U32.add(u, 0), 1), 2147483648), True{},
    Equal.cong(U32, Bool, z => U32.is_lt(z, 2147483648), U32.inc(u),
      U32.add(U32.add(u, 0), 1), es),
    h)

# The retry at cursor 0 has room: `n + 1 <= wit_size` makes the fit test 0.
def WC.room0(+c: U32, +g: U32, +n: U32, +N: Nat,
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool}) ->
  {A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))) == 0 : U32}:
  +hla : {U32.is_lt(U32.add(U32.add(0, n), 1), 2147483648) == True{}
          : Bool} =
    WC.sum_inc_lt31(0, n, {==}, hn30)
  +hlb : {U32.is_lt(U32.inc(G.wit_size(c)), 2147483648) == True{} : Bool} =
    WC.inc_lt31(G.wit_size(c), GL.GL.wit_size_lt(c, g, hlay))
  +e0 : {U32.add(0, n) == n : U32} = FT.FT.u32_add_zero_l(n)
  +e1 : {U32.add(U32.add(0, n), 1) == U32.add(n, 1) : U32} =
    Equal.cong(U32, U32, z => U32.add(z, 1), U32.add(0, n), n, e0)
  +h1 : {U32.to_nat(U32.add(n, 1)) == Nat.add(N, 1n) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(n, 1)),
      Nat.add(U32.to_nat(n), U32.to_nat(1)), Nat.add(N, 1n),
      FU.FU.u32_add_nat(n, 1, GL.GL.lt31_of_lt30(n, hn30), {==}),
      Equal.trans(Nat, Nat.add(U32.to_nat(n), U32.to_nat(1)),
        Nat.add(N, U32.to_nat(1)), Nat.add(N, 1n),
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(1)),
          U32.to_nat(n), N, hnN),
        Equal.cong(Nat, Nat, z => Nat.add(N, z), U32.to_nat(1), 1n,
          WC.one_nat)))
  +e1n : {U32.to_nat(U32.add(U32.add(0, n), 1)) == Nat.add(N, 1n) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(U32.add(0, n), 1)),
      U32.to_nat(U32.add(n, 1)), Nat.add(N, 1n),
      Equal.cong(U32, Nat, U32.to_nat, U32.add(U32.add(0, n), 1),
        U32.add(n, 1), e1),
      h1)
  +einc : {U32.inc(G.wit_size(c)) == U32.add(G.wit_size(c), 1) : U32} =
    Equal.sym(U32, U32.add(G.wit_size(c), 1), U32.inc(G.wit_size(c)),
      WC.add_one(G.wit_size(c)))
  +h2 : {U32.to_nat(U32.inc(G.wit_size(c)))
         == Nat.add(U32.to_nat(G.wit_size(c)), 1n) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.inc(G.wit_size(c))),
      U32.to_nat(U32.add(G.wit_size(c), 1)),
      Nat.add(U32.to_nat(G.wit_size(c)), 1n),
      Equal.cong(U32, Nat, U32.to_nat, U32.inc(G.wit_size(c)),
        U32.add(G.wit_size(c), 1), einc),
      Equal.trans(Nat, U32.to_nat(U32.add(G.wit_size(c), 1)),
        Nat.add(U32.to_nat(G.wit_size(c)), U32.to_nat(1)),
        Nat.add(U32.to_nat(G.wit_size(c)), 1n),
        FU.FU.u32_add_nat(G.wit_size(c), 1,
          GL.GL.lt31_of_lt30(G.wit_size(c), GL.GL.wit_size_lt(c, g, hlay)),
          {==}),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(G.wit_size(c)), z),
          U32.to_nat(1), 1n, WC.one_nat)))
  +hltn : {Nat.is_lt(Nat.add(N, 1n), Nat.add(U32.to_nat(G.wit_size(c)), 1n))
           == True{} : Bool} =
    WC.lt_succ_of_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c)), hNwit)
  +hlt : {U32.is_lt(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c)))
          == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.add(U32.add(0, n), 1),
        U32.inc(G.wit_size(c))),
      Nat.is_lt(U32.to_nat(U32.add(U32.add(0, n), 1)),
        U32.to_nat(U32.inc(G.wit_size(c)))), True{},
      FU.FU.u32_is_lt_nat(U32.add(U32.add(0, n), 1),
        U32.inc(G.wit_size(c))),
      Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(U32.add(U32.add(0, n), 1)),
          U32.to_nat(U32.inc(G.wit_size(c)))),
        Nat.is_lt(Nat.add(N, 1n), Nat.add(U32.to_nat(G.wit_size(c)), 1n)),
        True{},
        Equal.trans(Bool,
          Nat.is_lt(U32.to_nat(U32.add(U32.add(0, n), 1)),
            U32.to_nat(U32.inc(G.wit_size(c)))),
          Nat.is_lt(Nat.add(N, 1n),
            U32.to_nat(U32.inc(G.wit_size(c)))),
          Nat.is_lt(Nat.add(N, 1n), Nat.add(U32.to_nat(G.wit_size(c)), 1n)),
          Equal.cong(Nat, Bool,
            z => Nat.is_lt(z, U32.to_nat(U32.inc(G.wit_size(c)))),
            U32.to_nat(U32.add(U32.add(0, n), 1)), Nat.add(N, 1n), e1n),
          Equal.cong(Nat, Bool,
            z => Nat.is_lt(Nat.add(N, 1n), z),
            U32.to_nat(U32.inc(G.wit_size(c))),
            Nat.add(U32.to_nat(G.wit_size(c)), 1n), h2)),
        hltn))
  +hgeF : {U32.is_ge(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c)))
           == False{} : Bool} =
    Equal.trans(Bool,
      U32.is_ge(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))),
      Bool.not(U32.is_lt(U32.add(U32.add(0, n), 1),
        U32.inc(G.wit_size(c)))), False{},
      Equal.sym(Bool, Bool.not(U32.is_lt(U32.add(U32.add(0, n), 1),
            U32.inc(G.wit_size(c)))),
        U32.is_ge(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))),
        FA.FA.not_lt_ge(U32.cmp(U32.add(U32.add(0, n), 1),
          U32.inc(G.wit_size(c))))),
      Equal.cong(Bool, Bool, Bool.not,
        U32.is_lt(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))),
        True{}, hlt))
  Equal.trans(U32, A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))),
    FA.FA.b01(U32.is_ge(U32.add(U32.add(0, n), 1),
      U32.inc(G.wit_size(c)))), 0,
    FA.FA.ge01_eq(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c)), hla, hlb),
    Equal.trans(U32,
      FA.FA.b01(U32.is_ge(U32.add(U32.add(0, n), 1),
        U32.inc(G.wit_size(c)))), FA.FA.b01(False{}), 0,
      Equal.cong(Bool, U32, x => FA.FA.b01(x),
        U32.is_ge(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))),
        False{}, hgeF),
      {==}))

# The two ways the search's copy can finish
# ---------------------------------------------------------------------------
#
# `WC.Post` is the view the copy leaves, decided by the wrap test. On the
# no-wrap path it is the finished copy at the cursor; on the wrap path it is
# the finished copy at the arena's first cell, over the cleared table.

# The finished view: the wrap test decides the destination and the table.
def WC.fv(+m0: EV.EV.Tr, +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32,
    +cur: U32, +b: Bool) -> EV.EV.Tr:
  match b:
    case True{}:
      WC.nwv(WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
        n, hint, 0)
    case False{}:
      WC.nwv(m0, src, c, g, n, hint, cur)

# The branch of the finished view as two values: the array view it starts from
# and the cursor it copies at. Matching the wrap test once gives every post
# below the same shape on both paths.
def WC.bcur(+v: U32, +b: Bool) -> U32:
  match b:
    case True{}:
      0
    case False{}:
      v

def WC.fbm(+m0: EV.EV.Tr, +c: U32, +g: U32, +b: Bool) -> EV.EV.Tr:
  match b:
    case True{}:
      WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g)))
    case False{}:
      m0

def WC.fv_eq(+m0: EV.EV.Tr, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +v: U32, +b: Bool) ->
  {WC.fv(m0, src, n, hint, c, g, v, b)
   == WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b))
   : EV.EV.Tr}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# The finished view of either branch, in the branch's own cursor and array.
def WC.br_view(+m0: EV.EV.Tr, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +v: U32, +b: Bool, -r: Array<U32>,
    +ev: {EV.EV.view(r) == WC.fv(m0, src, n, hint, c, g, v, b) : EV.EV.Tr}) ->
  {EV.EV.view(r)
   == WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b))
   : EV.EV.Tr}:
  Equal.trans(EV.EV.Tr, EV.EV.view(r), WC.fv(m0, src, n, hint, c, g, v, b),
    WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b)),
    ev, WC.fv_eq(m0, src, n, hint, c, g, v, b))

# The depth of the branch's starting view.
def WC.bdepth(+d: Nat, +m0: EV.EV.Tr, +c: U32, +g: U32, +b: Bool,
    +hdm: EV.EV.TDepth(d, m0)) -> EV.EV.TDepth(d, WC.fbm(m0, c, g, b)):
  match b:
    case True{}:
      WC.cwv_depth(d, m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g)), hdm)
    case False{}:
      hdm

# The branch's cursor is below 2^30.
def WC.bcur30(+v: U32, +b: Bool,
    +hv: {U32.is_lt(v, 1073741824) == True{} : Bool}) ->
  {U32.is_lt(WC.bcur(v, b), 1073741824) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      hv

# The branch's destination is below 2^30.
def WC.bdst30(+c: U32, +g: U32, +v: U32, +b: Bool,
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hv30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool}) ->
  {U32.is_lt(WC.dst(c, g, WC.bcur(v, b)), 1073741824) == True{} : Bool}:
  match b:
    case True{}:
      WC.dst0_lt30(c, g, hlay, hwt, htot30)
    case False{}:
      hv30

# The arena-fit tuple of the branch's destination.
def WC.bpd(+d: Nat, +c: U32, +g: U32, +v: U32, +N: Nat, +b: Bool,
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +pdw: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                   FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>)
  -> Arr.Arr.DPair<
       {Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, WC.bcur(v, b))), N),
                  FT.FT.pow2(d)) == True{} : Bool},
       {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, WC.bcur(v, b))), N),
                          1n), U32.to_nat(G.total_size(c, g))) == True{}
        : Bool}>:
  match b:
    case True{}:
      pdw
    case False{}:
      pdN

# The first component of the source fit tuple.
def WC.ps1(+d: Nat, +c: U32, +g: U32, +src: U32, +N: Nat,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>)
  -> {Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d)) == True{}
      : Bool}:
  Arr.Arr.dpair_l(
    {Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d)) == True{} : Bool},
    {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
               U32.to_nat(G.total_size(c, g))) == True{} : Bool}, psN)

# The `j`-th source cell is below 2^30: `j < N` and the arena has room for the
# copy.
def WC.j30(+d: Nat, +c: U32, +g: U32, +j: Nat, +N: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +hjd: {Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool},
    +hj: {Nat.is_lt(j, N) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(j), 1073741824) == True{} : Bool}:
  +K : Nat = U32.to_nat(1073741824)
  +hWit30 : {Nat.is_lt(U32.to_nat(G.wit_size(c)), K) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(G.wit_size(c)), K),
      U32.is_lt(G.wit_size(c), 1073741824), True{},
      Equal.sym(Bool, U32.is_lt(G.wit_size(c), 1073741824),
        Nat.is_lt(U32.to_nat(G.wit_size(c)), U32.to_nat(1073741824)),
        FU.FU.u32_is_lt_nat(G.wit_size(c), 1073741824)),
      GL.GL.wit_size_lt(c, g, hlay))
  +hN1 : {Nat.is_lt(Nat.add(N, 1n), K) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(N, 1n), U32.to_nat(G.wit_size(c)), K,
      hNwit, hWit30)
  +hN : {Nat.is_lt(N, K) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(N, Nat.add(N, 1n), K, WC.lt_add_one(N),
      NatProof.Nat.is_le_of_lt(Nat.add(N, 1n), K, hN1))
  +hj30 : {Nat.is_lt(j, K) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(j, N, K, hj,
      NatProof.Nat.is_le_of_lt(N, K, hN))
  +hnn : {U32.to_nat(U32.from_nat(j)) == j : Nat} =
    FT.FT.u32_to_nat_from_nat(d, j, hd, hjd)
  +hf : {Nat.is_lt(U32.to_nat(U32.from_nat(j)), K) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.from_nat(j)), K),
      Nat.is_lt(j, K), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, K),
        U32.to_nat(U32.from_nat(j)), j, hnn), hj30)
  Equal.trans(Bool, U32.is_lt(U32.from_nat(j), 1073741824),
    Nat.is_lt(U32.to_nat(U32.from_nat(j)),
      U32.to_nat(1073741824)), True{},
    FU.FU.u32_is_lt_nat(U32.from_nat(j), 1073741824), hf)

# A source cell of the copy keeps its value through the wrap's table clear.
def WC.cwv_src(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +w: U32,
    +src: U32, +N: Nat, +j: Nat, +x: U32,
    +hdm: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N),
                     U32.to_nat(G.off_qgen(c, g))) == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hjd: {Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool},
    +hj: {Nat.is_lt(j, N) == True{} : Bool},
    +ex: {U32.to_nat(x) == Nat.add(U32.to_nat(src), j) : Nat}) ->
  {EV.EV.vget(WC.cwv(m0, c, g, w), x) == EV.EV.vget(m0, x) : U32}:
  +h1 : {Nat.is_lt(Nat.add(U32.to_nat(src), j),
                   Nat.add(U32.to_nat(src), N)) == True{} : Bool} =
    FT.FT.nat_lt_add_l(j, N, U32.to_nat(src), hj)
  +h2 : {Nat.is_lt(Nat.add(U32.to_nat(src), j), FT.FT.pow2(d)) == True{}
         : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(src), j),
      Nat.add(U32.to_nat(src), N), FT.FT.pow2(d), h1,
      NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d),
        WC.ps1(d, c, g, src, N, psN)))
  +hxpow : {Nat.is_lt(U32.to_nat(x), FT.FT.pow2(d)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), FT.FT.pow2(d)),
      Nat.is_lt(Nat.add(U32.to_nat(src), j), FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
        U32.to_nat(x), Nat.add(U32.to_nat(src), j), ex), h2)
  +hleE : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(x))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), Nat.add(U32.to_nat(src), j),
      U32.to_nat(x), Equal.sym(Nat, U32.to_nat(x),
        Nat.add(U32.to_nat(src), j), ex),
      NatProof.Nat.is_le_trans(
        Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
        U32.to_nat(src), Nat.add(U32.to_nat(src), j), hst,
        FT.FT.nat_le_add_l(U32.to_nat(src), j)))
  +houtt : {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_tt(c, g))),
                    Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                      U32.to_nat(G.tt_size(c))), U32.to_nat(x))) == True{}
            : Bool} =
    WC.or_r(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_tt(c, g))),
      Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(x)), hleE)
  +hxq : {Nat.is_lt(Nat.add(U32.to_nat(src), j),
                    U32.to_nat(G.off_qgen(c, g))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(src), j),
      Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)), h1, hsq)
  +hq614 : {U32.to_nat(U32.add(G.off_qgen(c, g), 614))
            == Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(614)) : Nat} =
    WC.qgen_add_nat(c, g, 614, hlay, {==})
  +hltwc : {Nat.is_lt(U32.to_nat(x), U32.to_nat(W.wcurcell(c, g))) == True{}
            : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(x),
        U32.to_nat(U32.add(G.off_qgen(c, g), 614))),
      Nat.is_lt(Nat.add(U32.to_nat(src), j),
        Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(614))), True{},
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(x),
          U32.to_nat(U32.add(G.off_qgen(c, g), 614))),
        Nat.is_lt(Nat.add(U32.to_nat(src), j),
          U32.to_nat(U32.add(G.off_qgen(c, g), 614))),
        Nat.is_lt(Nat.add(U32.to_nat(src), j),
          Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(614))),
        Equal.cong(Nat, Bool, z => Nat.is_lt(z,
            U32.to_nat(U32.add(G.off_qgen(c, g), 614))),
          U32.to_nat(x), Nat.add(U32.to_nat(src), j), ex),
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(src), j), z),
          U32.to_nat(U32.add(G.off_qgen(c, g), 614)),
          Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(614)), hq614)),
      NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(src), j),
        U32.to_nat(G.off_qgen(c, g)),
        Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(614)), hxq,
        FT.FT.nat_le_add_l(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(614))))
  +hnec : {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool} =
    GL.GL.ne_idx(x, W.wcurcell(c, g), hltwc)
  +hq747 : {U32.to_nat(U32.add(G.off_qgen(c, g), 747))
            == Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(747)) : Nat} =
    WC.qgen_add_nat(c, g, 747, hlay, {==})
  +hltww : {Nat.is_lt(U32.to_nat(x), U32.to_nat(W.wwrapcell(c, g))) == True{}
            : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(x),
        U32.to_nat(U32.add(G.off_qgen(c, g), 747))),
      Nat.is_lt(Nat.add(U32.to_nat(src), j),
        Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(747))), True{},
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(x),
          U32.to_nat(U32.add(G.off_qgen(c, g), 747))),
        Nat.is_lt(Nat.add(U32.to_nat(src), j),
          U32.to_nat(U32.add(G.off_qgen(c, g), 747))),
        Nat.is_lt(Nat.add(U32.to_nat(src), j),
          Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(747))),
        Equal.cong(Nat, Bool, z => Nat.is_lt(z,
            U32.to_nat(U32.add(G.off_qgen(c, g), 747))),
          U32.to_nat(x), Nat.add(U32.to_nat(src), j), ex),
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(src), j), z),
          U32.to_nat(U32.add(G.off_qgen(c, g), 747)),
          Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(747)), hq747)),
      NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(src), j),
        U32.to_nat(G.off_qgen(c, g)),
        Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(747)), hxq,
        FT.FT.nat_le_add_l(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(747))))
  +hnew : {U32.is_eq(x, W.wwrapcell(c, g)) == False{} : Bool} =
    GL.GL.ne_idx(x, W.wwrapcell(c, g), hltww)
  WC.cwv_out(d, c, g, m0, w, x, hdm, hlay, hlt, hfit, hwt, hxpow, houtt, hnec,
    hnew)

# The second component of the branch's fit tuple.
def WC.bpd2(+d: Nat, +c: U32, +g: U32, +v: U32, +N: Nat, +b: Bool,
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +pdw: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                   FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>)
  -> {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, WC.bcur(v, b))), N),
                       1n), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  Arr.Arr.dpair_r(
    {Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, WC.bcur(v, b))), N),
               FT.FT.pow2(d)) == True{} : Bool},
    {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, WC.bcur(v, b))), N),
                1n), U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    WC.bpd(d, c, g, v, N, b, pdN, pdw))

# `a < a + b` when `b` is positive.
def WC.lt_add_pos(+a: Nat, +b: Nat,
    +hb: {Nat.is_lt(0n, b) == True{} : Bool}) ->
  {Nat.is_lt(a, Nat.add(a, b)) == True{} : Bool}:
  match b:
    case 0n:
      Empty.absurd({Nat.is_lt(a, Nat.add(a, 0n)) == True{} : Bool},
        NatProof.Nat.not_lt_zero(0n, hb))
    case 1n++bp:
      Equal.trans(Bool, Nat.is_lt(a, Nat.add(a, 1n+bp)),
        Nat.is_lt(a, Nat.add(1n, Nat.add(a, bp))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(a, z),
          Nat.add(a, 1n+bp), Nat.add(1n, Nat.add(a, bp)),
          NatProof.NatPrf.add_succ(a, bp)),
        NatProof.Nat.is_lt_succ_of_le(a, Nat.add(a, bp),
          FT.FT.nat_le_add_l(a, bp)))

# The source run starts below the arena: it lies between the table and the qgen
# block, and the qgen block is below `off_wit`.
def WC.src_lt_offwit(+c: U32, +g: U32, +src: U32, +N: Nat,
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N),
                     U32.to_nat(G.off_qgen(c, g))) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g))) == True{} : Bool}:
  +h1 : {Nat.is_lt(U32.to_nat(src), Nat.add(U32.to_nat(src), N)) == True{}
         : Bool} =
    WC.lt_add_pos(U32.to_nat(src), N, hNpos)
  +h2 : {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_qgen(c, g))) == True{}
         : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(src),
      Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)), h1, hsq)
  +h3 : {Nat.is_le(U32.to_nat(G.off_qgen(c, g)),
                   U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_qgen(c, g)),
      Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
      U32.to_nat(G.off_wit(c, g)),
      FT.FT.nat_le_add_l(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
      WC.qgen_size_le_wit(c, g, hlay))
  NatProof.Nat.is_lt_le_trans(U32.to_nat(src), U32.to_nat(G.off_qgen(c, g)),
    U32.to_nat(G.off_wit(c, g)), h2, h3)

# The source run starts at or below the destination, for any cursor.
def WC.src_le_dst(+c: U32, +g: U32, +src: U32, +cur: U32,
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hsw: {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g))) == True{}
          : Bool}) ->
  {Nat.is_le(U32.to_nat(src), U32.to_nat(WC.dst(c, g, cur))) == True{}
   : Bool}:
  +ho : {U32.is_lt(G.off_wit(c, g), 1073741824) == True{} : Bool} =
    GL.GL.off_wit_lt(c, g, hlay)
  +ed : {U32.to_nat(WC.dst(c, g, cur))
         == Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(cur)) : Nat} =
    WC.dst_nat(c, g, cur, ho, hcur30)
  +hltw : {Nat.is_lt(U32.to_nat(src),
                     Nat.add(U32.to_nat(G.off_wit(c, g)),
                             U32.to_nat(cur))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(src),
      U32.to_nat(G.off_wit(c, g)),
      Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(cur)), hsw,
      FT.FT.nat_le_add_l(U32.to_nat(G.off_wit(c, g)), U32.to_nat(cur)))
  +hlt : {Nat.is_lt(U32.to_nat(src), U32.to_nat(WC.dst(c, g, cur)))
          == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(src), U32.to_nat(WC.dst(c, g, cur))),
      Nat.is_lt(U32.to_nat(src),
        Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(cur))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(src), z),
        U32.to_nat(WC.dst(c, g, cur)),
        Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(cur)), ed),
      hltw)
  NatProof.Nat.is_le_of_lt(U32.to_nat(src), U32.to_nat(WC.dst(c, g, cur)),
    hlt)

# The same for the branch's cursor.
def WC.bsd(+c: U32, +g: U32, +src: U32, +v: U32, +b: Bool,
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hsw: {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g))) == True{}
          : Bool}) ->
  {Nat.is_le(U32.to_nat(src),
             U32.to_nat(WC.dst(c, g, WC.bcur(v, b)))) == True{} : Bool}:
  match b:
    case True{}:
      WC.src_le_dst(c, g, src, 0, hlay, {==}, hsw)
    case False{}:
      WC.src_le_dst(c, g, src, v, hlay, hcur30, hsw)

# ---------------------------------------------------------------------------
# The posts of the finished view, on either branch
# ---------------------------------------------------------------------------
#
# Each post reads the branch's own finished view `WC.nwv` (with the branch's
# cursor and starting array) and states its consequence for the stored offset
# `off_wit + (result - 1)`. The branch is chosen by the wrap test, so the same
# lemma serves both paths.

# The three packaged posts.
def WC.P1(-r: Array<U32>, +m0: EV.EV.Tr, +src: U32, +hint: U32, +n: U32,
    +c: U32, +g: U32, +N: Nat) -> Type:
  {U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0) == False{}
   : Bool} ->
  (@j: Nat -> {Nat.is_lt(j, N) == True{} : Bool} ->
    {EV.EV.vget(EV.EV.view(r),
       U32.add(U32.add(G.off_wit(c, g),
          U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)),
         U32.from_nat(j)))
     == EV.EV.vget(m0, U32.add(src, U32.from_nat(j))) : U32})
  & {EV.EV.vget(EV.EV.view(r),
       U32.add(U32.add(G.off_wit(c, g),
          U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)), n))
     == hint : U32}
  & {Nat.is_le(Nat.add(Nat.add(U32.to_nat(U32.add(G.off_wit(c, g),
              U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1))), N),
              1n),
              Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c))))
     == True{} : Bool}
  & {EV.EV.vget(EV.EV.view(r), W.wcurcell(c, g))
     == U32.add(U32.add(U32.sub(
          EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1), n), 1) : U32}

def WC.P2(-r: Array<U32>, +m0: EV.EV.Tr, +c: U32, +g: U32, +d: Nat) -> Type:
  {U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0) == False{}
   : Bool} ->
  (@x: U32 ->
    {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_tt(c, g))),
             Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
               U32.to_nat(G.tt_size(c))), U32.to_nat(x))) == True{} : Bool} ->
    {Nat.is_lt(U32.to_nat(x), FT.FT.pow2(d)) == True{} : Bool} ->
    {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_wit(c, g))),
             Nat.is_le(U32.to_nat(G.total_size(c, g)),
               U32.to_nat(x))) == True{} : Bool} ->
    {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool} ->
    {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool} ->
    {U32.is_eq(x, W.wwrapcell(c, g)) == False{} : Bool} ->
    {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m0, x) : U32})

# Post 3: no wrap keeps the table and the arena below the destination; a wrap
# leaves every table cell zero. The wrap test chooses which one is required.
def WC.P3(+b: Bool, -r: Array<U32>, +m0: EV.EV.Tr, +c: U32, +g: U32,
    +v: U32) -> Type:
  match b:
    case False{}:
      {U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0) == False{}
       : Bool} ->
      (@x: U32 ->
        {Nat.is_lt(U32.to_nat(x), U32.to_nat(WC.dst(c, g, v))) == True{}
         : Bool} ->
        {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool} ->
        {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool} ->
        {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m0, x) : U32})
    case True{}:
      {U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0) == False{}
       : Bool} ->
      (@y: U32 ->
        {Nat.is_le(U32.to_nat(G.off_tt(c, g)), U32.to_nat(y)) == True{}
         : Bool} ->
        {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(G.off_tt(c, g)),
                                           U32.to_nat(G.tt_size(c)))) == True{}
         : Bool} ->
        {EV.EV.vget(EV.EV.view(r), y) == 0 : U32})

# The result cell of the branch's finished view.
def WC.pR(+d: Nat, +m0: EV.EV.Tr, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +v: U32, +b: Bool, -r: Array<U32>,
    +evn: {EV.EV.view(r)
           == WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b))
           : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m0),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)) == U32.inc(WC.bcur(v, b))
   : U32}:
  Equal.trans(U32, EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
    EV.EV.vget(WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b)),
      W.wrescell(c, g)),
    U32.inc(WC.bcur(v, b)),
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, W.wrescell(c, g)),
      EV.EV.view(r),
      WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b)), evn),
    WC.nwv_wr(d, WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b),
      WC.bdepth(d, m0, c, g, b, hdm), hlt))

# The stored offset names the branch's destination: `off_wit + (r - 1)`.
def WC.dstR(+d: Nat, +m0: EV.EV.Tr, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +v: U32, +b: Bool, -r: Array<U32>,
    +evn: {EV.EV.view(r)
           == WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b))
           : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m0),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool}) ->
  {U32.add(G.off_wit(c, g),
     U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1))
   == WC.dst(c, g, WC.bcur(v, b)) : U32}:
  +hR : {EV.EV.vget(EV.EV.view(r), W.wrescell(c, g))
         == U32.inc(WC.bcur(v, b)) : U32} =
    WC.pR(d, m0, src, n, hint, c, g, v, b, r, evn, hdm, hlt)
  +e1 : {U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)
         == U32.sub(U32.inc(WC.bcur(v, b)), 1) : U32} =
    Equal.cong(U32, U32, z => U32.sub(z, 1),
      EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), U32.inc(WC.bcur(v, b)), hR)
  +e2 : {U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)
         == WC.bcur(v, b) : U32} =
    Equal.trans(U32,
      U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1),
      U32.sub(U32.inc(WC.bcur(v, b)), 1), WC.bcur(v, b), e1,
      WC.inc_sub_one(WC.bcur(v, b)))
  Equal.cong(U32, U32, z => U32.add(G.off_wit(c, g), z),
    U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1), WC.bcur(v, b), e2)

# A source cell of the copy is the same in the branch's starting view.
def WC.bsrc(+d: Nat, +m0: EV.EV.Tr, +src: U32, +N: Nat, +j: Nat, +c: U32,
    +g: U32, +b: Bool,
    +hdm: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N),
                     U32.to_nat(G.off_qgen(c, g))) == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hjd: {Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool},
    +hj: {Nat.is_lt(j, N) == True{} : Bool}) ->
  {EV.EV.vget(WC.fbm(m0, c, g, b), U32.add(src, U32.from_nat(j)))
   == EV.EV.vget(m0, U32.add(src, U32.from_nat(j))) : U32}:
  match b:
    case False{}:
      {==}
    case True{}:
      +x : U32 = U32.add(src, U32.from_nat(j))
      +haf : {U32.is_lt(U32.from_nat(j), 1073741824) == True{} : Bool} =
        WC.j30(d, c, g, j, N, hlt, hlay, hNwit, hjd, hj)
      +ex : {U32.to_nat(x) == Nat.add(U32.to_nat(src), j) : Nat} =
        WC.add_from_nat(d, src, j, hlt, hsrc30, haf, hjd)
      WC.cwv_src(d, c, g, m0, EV.EV.vget(m0, W.wwrapcell(c, g)), src, N, j, x,
        hdm, hlay, hlt, hfit, hwt, hsrc30, hNwit, hsq, hst, psN, hjd, hj, ex)

# Every copied cell, at the destination the result cell names.
def WC.pcell(+d: Nat, +m0: EV.EV.Tr, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +v: U32, +b: Bool, +N: Nat, +j: Nat, -r: Array<U32>,
    +evn: {EV.EV.view(r)
           == WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b))
           : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsw: {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g))) == True{}
           : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +pdw: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                   FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N),
                     U32.to_nat(G.off_qgen(c, g))) == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +hjd: {Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool},
    +hj: {Nat.is_lt(j, N) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(r),
              U32.add(U32.add(G.off_wit(c, g),
                       U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
                         1)), U32.from_nat(j)))
   == EV.EV.vget(m0, U32.add(src, U32.from_nat(j))) : U32}:
  +ed : {U32.add(U32.add(G.off_wit(c, g),
              U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)),
             U32.from_nat(j))
         == U32.add(WC.dst(c, g, WC.bcur(v, b)), U32.from_nat(j)) : U32} =
    Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(j)),
      U32.add(G.off_wit(c, g),
        U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)),
      WC.dst(c, g, WC.bcur(v, b)),
      WC.dstR(d, m0, src, n, hint, c, g, v, b, r, evn, hdm, hlt))
  +hc : {EV.EV.vget(EV.EV.view(r),
            U32.add(WC.dst(c, g, WC.bcur(v, b)), U32.from_nat(j)))
         == EV.EV.vget(WC.fbm(m0, c, g, b),
              U32.add(src, U32.from_nat(j))) : U32} =
    WC.nw_cell(d, c, g, WC.fbm(m0, c, g, b), src, n, hint, WC.bcur(v, b), N, j,
      r, WC.bdepth(d, m0, c, g, b, hdm), hlay, hlt, hfit, htot30, hsrc30, hn30,
      WC.bcur30(v, b, hcur30),
      WC.bdst30(c, g, v, b, hlay, hwt, htot30, hdst30), hwt, eN,
      WC.bsd(c, g, src, v, b, hlay, hcur30, hsw),
      WC.bpd(d, c, g, v, N, b, pd, pdw), psN, hj, evn)
  +hs : {EV.EV.vget(WC.fbm(m0, c, g, b),
              U32.add(src, U32.from_nat(j)))
         == EV.EV.vget(m0, U32.add(src, U32.from_nat(j))) : U32} =
    WC.bsrc(d, m0, src, N, j, c, g, b, hdm, hlay, hlt, hfit, hwt, hsrc30,
      hNwit, hsq, hst, psN, hjd, hj)
  Equal.trans(U32,
    EV.EV.vget(EV.EV.view(r),
      U32.add(U32.add(G.off_wit(c, g),
          U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)),
        U32.from_nat(j))),
    EV.EV.vget(EV.EV.view(r),
      U32.add(WC.dst(c, g, WC.bcur(v, b)), U32.from_nat(j))),
    EV.EV.vget(m0, U32.add(src, U32.from_nat(j))),
    Equal.cong(U32, U32,
      z => EV.EV.vget(EV.EV.view(r), z),
      U32.add(U32.add(G.off_wit(c, g),
          U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)),
        U32.from_nat(j)),
      U32.add(WC.dst(c, g, WC.bcur(v, b)), U32.from_nat(j)), ed),
    Equal.trans(U32,
      EV.EV.vget(EV.EV.view(r),
        U32.add(WC.dst(c, g, WC.bcur(v, b)), U32.from_nat(j))),
      EV.EV.vget(WC.fbm(m0, c, g, b), U32.add(src, U32.from_nat(j))),
      EV.EV.vget(m0, U32.add(src, U32.from_nat(j))), hc, hs))

# The hint cell, after the copied run.
def WC.phint(+d: Nat, +m0: EV.EV.Tr, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +v: U32, +b: Bool, +N: Nat, -r: Array<U32>,
    +evn: {EV.EV.view(r)
           == WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b))
           : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsw: {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g))) == True{}
           : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +pdw: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                   FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>) ->
  {EV.EV.vget(EV.EV.view(r),
              U32.add(U32.add(G.off_wit(c, g),
                       U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
                         1)), n)) == hint : U32}:
  +ed : {U32.add(U32.add(G.off_wit(c, g),
              U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)), n)
         == U32.add(WC.dst(c, g, WC.bcur(v, b)), n) : U32} =
    Equal.cong(U32, U32, z => U32.add(z, n),
      U32.add(G.off_wit(c, g),
        U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)),
      WC.dst(c, g, WC.bcur(v, b)),
      WC.dstR(d, m0, src, n, hint, c, g, v, b, r, evn, hdm, hlt))
  +hc : {EV.EV.vget(EV.EV.view(r),
            U32.add(WC.dst(c, g, WC.bcur(v, b)), n)) == hint : U32} =
    WC.nw_hint(d, c, g, WC.fbm(m0, c, g, b), src, n, hint, WC.bcur(v, b), N, r,
      WC.bdepth(d, m0, c, g, b, hdm), hlay, hlt, hfit, hn30,
      WC.bcur30(v, b, hcur30),
      WC.bdst30(c, g, v, b, hlay, hwt, htot30, hdst30), hwt, eN,
      WC.bpd(d, c, g, v, N, b, pd, pdw), evn)
  Equal.trans(U32,
    EV.EV.vget(EV.EV.view(r),
      U32.add(U32.add(G.off_wit(c, g),
          U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)), n)),
    EV.EV.vget(EV.EV.view(r), U32.add(WC.dst(c, g, WC.bcur(v, b)), n)),
    hint,
    Equal.cong(U32, U32, z => EV.EV.vget(EV.EV.view(r), z),
      U32.add(U32.add(G.off_wit(c, g),
          U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)), n),
      U32.add(WC.dst(c, g, WC.bcur(v, b)), n), ed),
    hc)

# The copy fits in the arena.
def WC.pfit(+d: Nat, +m0: EV.EV.Tr, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +v: U32, +b: Bool, +N: Nat, -r: Array<U32>,
    +evn: {EV.EV.view(r)
           == WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b))
           : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +pdw: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                   FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>) ->
  {Nat.is_le(Nat.add(Nat.add(U32.to_nat(U32.add(G.off_wit(c, g),
      U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1))), N), 1n),
              Nat.add(U32.to_nat(G.off_wit(c, g)),
                      U32.to_nat(G.wit_size(c)))) == True{} : Bool}:
  +pd2 : {Nat.is_le(Nat.add(Nat.add(
                U32.to_nat(WC.dst(c, g, WC.bcur(v, b))), N), 1n),
              U32.to_nat(G.total_size(c, g))) == True{} : Bool} =
    WC.bpd2(d, c, g, v, N, b, pd, pdw)
  +ed : {U32.to_nat(U32.add(G.off_wit(c, g),
              U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)))
         == U32.to_nat(WC.dst(c, g, WC.bcur(v, b))) : Nat} =
    Equal.cong(U32, Nat, U32.to_nat,
      U32.add(G.off_wit(c, g),
        U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)),
      WC.dst(c, g, WC.bcur(v, b)),
      WC.dstR(d, m0, src, n, hint, c, g, v, b, r, evn, hdm, hlt))
  Equal.trans(Bool,
    Nat.is_le(Nat.add(Nat.add(U32.to_nat(U32.add(G.off_wit(c, g),
        U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1))), N), 1n),
      Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c)))),
    Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, WC.bcur(v, b))), N), 1n),
      Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c)))),
    True{},
    Equal.cong(Nat, Bool,
      z => Nat.is_le(Nat.add(Nat.add(z, N), 1n),
        Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c)))),
      U32.to_nat(U32.add(G.off_wit(c, g),
        U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1))),
      U32.to_nat(WC.dst(c, g, WC.bcur(v, b))), ed),
    WC.nwv_fit(c, g, WC.bcur(v, b), N, hlay, pd2))

# The new cursor, named by the stored offset.
def WC.pcur(+d: Nat, +m0: EV.EV.Tr, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +v: U32, +b: Bool, +N: Nat, -r: Array<U32>,
    +evn: {EV.EV.view(r)
           == WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b))
           : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsw: {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g))) == True{}
           : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +pdw: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                   FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>) ->
  {EV.EV.vget(EV.EV.view(r), W.wcurcell(c, g))
   == U32.add(U32.add(U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1),
                n), 1) : U32}:
  +hR : {EV.EV.vget(EV.EV.view(r), W.wrescell(c, g))
         == U32.inc(WC.bcur(v, b)) : U32} =
    WC.pR(d, m0, src, n, hint, c, g, v, b, r, evn, hdm, hlt)
  +e1 : {U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)
         == U32.sub(U32.inc(WC.bcur(v, b)), 1) : U32} =
    Equal.cong(U32, U32, z => U32.sub(z, 1),
      EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), U32.inc(WC.bcur(v, b)), hR)
  +e2 : {U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)
         == WC.bcur(v, b) : U32} =
    Equal.trans(U32,
      U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1),
      U32.sub(U32.inc(WC.bcur(v, b)), 1), WC.bcur(v, b), e1,
      WC.inc_sub_one(WC.bcur(v, b)))
  +ed : {U32.add(U32.add(U32.sub(
              EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1), n), 1)
         == U32.add(U32.add(WC.bcur(v, b), n), 1) : U32} =
    Equal.cong(U32, U32, z => U32.add(U32.add(z, n), 1),
      U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1),
      WC.bcur(v, b), e2)
  +hc : {EV.EV.vget(EV.EV.view(r), W.wcurcell(c, g))
         == U32.add(U32.add(WC.bcur(v, b), n), 1) : U32} =
    WC.nw_cur(d, c, g, WC.fbm(m0, c, g, b), src, n, hint, WC.bcur(v, b), N, r,
      WC.bdepth(d, m0, c, g, b, hdm), hlay, hlt, hfit, hn30,
      WC.bcur30(v, b, hcur30),
      WC.bdst30(c, g, v, b, hlay, hwt, htot30, hdst30), hwt, eN,
      WC.bpd(d, c, g, v, N, b, pd, pdw), evn)
  Equal.trans(U32, EV.EV.vget(EV.EV.view(r), W.wcurcell(c, g)),
    U32.add(U32.add(WC.bcur(v, b), n), 1),
    U32.add(U32.add(U32.sub(
        EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1), n), 1),
    hc, Equal.sym(U32,
      U32.add(U32.add(U32.sub(
          EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1), n), 1),
      U32.add(U32.add(WC.bcur(v, b), n), 1), ed))

# The frame of the finished copy: every cell outside the table, outside the
# arena and different from the three cursor cells keeps its value.
def WC.pframe(+d: Nat, +m0: EV.EV.Tr, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +v: U32, +b: Bool, +N: Nat, -r: Array<U32>, +x: U32,
    +evn: {EV.EV.view(r)
           == WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b))
           : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsw: {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g))) == True{}
           : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +pdw: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                   FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hxpow: {Nat.is_lt(U32.to_nat(x), FT.FT.pow2(d)) == True{} : Bool},
    +houtt: {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_tt(c, g))),
                     Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                       U32.to_nat(G.tt_size(c))), U32.to_nat(x))) == True{}
             : Bool},
    +houta: {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_wit(c, g))),
                     Nat.is_le(U32.to_nat(G.total_size(c, g)),
                       U32.to_nat(x))) == True{} : Bool},
    +hnec: {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool},
    +hner: {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool},
    +hnew: {U32.is_eq(x, W.wwrapcell(c, g)) == False{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m0, x) : U32}:
  match b:
    case True{}:
      +h1 : {EV.EV.vget(WC.nwv(WC.cwv(m0, c, g,
                EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0), x)
             == EV.EV.vget(WC.cwv(m0, c, g,
                EV.EV.vget(m0, W.wwrapcell(c, g))), x) : U32} =
        WC.nwv_frame(d, c, g, WC.cwv(m0, c, g,
            EV.EV.vget(m0, W.wwrapcell(c, g))), src, n, hint, 0, N, x,
          WC.cwv_depth(d, m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g)), hdm),
          hlay, hlt, hfit, htot30, hsrc30, hn30, {==},
          WC.dst0_lt30(c, g, hlay, hwt, htot30), hwt, eN,
          WC.src_le_dst(c, g, src, 0, hlay, {==}, hsw), pdw, psN, houta, hxpow,
          hnec, hner)
      +h2 : {EV.EV.vget(WC.cwv(m0, c, g,
                EV.EV.vget(m0, W.wwrapcell(c, g))), x)
             == EV.EV.vget(m0, x) : U32} =
        WC.cwv_out(d, c, g, m0, EV.EV.vget(m0, W.wwrapcell(c, g)), x, hdm,
          hlay, hlt, hfit, hwt, hxpow, houtt, hnec, hnew)
      Equal.trans(U32, EV.EV.vget(EV.EV.view(r), x),
        EV.EV.vget(WC.nwv(WC.cwv(m0, c, g,
            EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0), x),
        EV.EV.vget(m0, x),
        Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x), EV.EV.view(r),
          WC.nwv(WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c,
            g, n, hint, 0), evn),
        Equal.trans(U32, EV.EV.vget(WC.nwv(WC.cwv(m0, c, g,
              EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0), x),
          EV.EV.vget(WC.cwv(m0, c, g,
            EV.EV.vget(m0, W.wwrapcell(c, g))), x),
          EV.EV.vget(m0, x), h1, h2))
    case False{}:
      Equal.trans(U32, EV.EV.vget(EV.EV.view(r), x),
        EV.EV.vget(WC.nwv(m0, src, c, g, n, hint, v), x),
        EV.EV.vget(m0, x),
        Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x), EV.EV.view(r),
          WC.nwv(m0, src, c, g, n, hint, v), evn),
        WC.nwv_frame(d, c, g, m0, src, n, hint, v, N, x, hdm, hlay, hlt, hfit,
          htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN,
          WC.src_le_dst(c, g, src, v, hlay, hcur30, hsw), pd, psN, houta,
          hxpow, hnec, hner))

# Post 3: the no-wrap copy keeps the table and the arena below its destination;
# the wrap path leaves every table cell zero.
def WC.pwrap(+d: Nat, +m0: EV.EV.Tr, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +v: U32, +b: Bool, +N: Nat, -r: Array<U32>,
    +evn: {EV.EV.view(r)
           == WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b))
           : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsw: {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g))) == True{}
           : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pd: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +pdw: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                   FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>) ->
  WC.P3(b, r, m0, c, g, v):
  match b:
    case False{}:
      +hz => x => hxlt => hnec => hner =>
        Equal.trans(U32, EV.EV.vget(EV.EV.view(r), x),
          EV.EV.vget(WC.nwv(m0, src, c, g, n, hint, v), x),
          EV.EV.vget(m0, x),
          Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x), EV.EV.view(r),
            WC.nwv(m0, src, c, g, n, hint, v), evn),
          WC.nwv_below_dst(d, c, g, m0, src, n, hint, v, N, x, hdm, hlay,
            hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pd, psN,
            hxlt, hnec, hner))
    case True{}:
      +hz => y => +hy1 => +hy2 =>
        +yy : U32 = y
        +hcm : EV.EV.Tr = WC.cwv(m0, c, g,
          EV.EV.vget(m0, W.wwrapcell(c, g)))
        +hxwit : {Nat.is_lt(U32.to_nat(yy), U32.to_nat(G.off_wit(c, g)))
                  == True{} : Bool} =
          NatProof.Nat.is_lt_le_trans(U32.to_nat(yy),
            Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
            U32.to_nat(G.off_wit(c, g)), hy2, GL.GL.order_tt_wit(c, g, hlay))
        +hnec : {U32.is_eq(yy, W.wcurcell(c, g)) == False{} : Bool} =
          GL.GL.ne_idx(yy, W.wcurcell(c, g),
            WC.table_lt_cell(c, g, yy, 614, hlay, {==}, hy2))
        +hner : {U32.is_eq(yy, W.wrescell(c, g)) == False{} : Bool} =
          GL.GL.ne_idx(yy, W.wrescell(c, g),
            WC.table_lt_cell(c, g, yy, 615, hlay, {==}, hy2))
        +h1 : {EV.EV.vget(WC.nwv(hcm, src, c, g, n, hint, 0), yy)
               == EV.EV.vget(hcm, yy) : U32} =
          WC.nwv_below_wit(d, c, g, hcm, src, n, hint, 0, N, yy,
            WC.cwv_depth(d, m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g)), hdm),
            hlay, hlt, hfit, htot30, hsrc30, hn30, {==},
            WC.dst0_lt30(c, g, hlay, hwt, htot30), hwt, eN,
            WC.src_le_dst(c, g, src, 0, hlay, {==}, hsw), pdw, psN, hxwit,
            hnec, hner)
        +h2 : {EV.EV.vget(hcm, yy) == 0 : U32} =
          WC.cwv_zero(d, c, g, m0, EV.EV.vget(m0, W.wwrapcell(c, g)), yy, hdm,
            hlay, hlt, hfit, hwt, hy1, hy2)
        Equal.trans(U32, EV.EV.vget(EV.EV.view(r), yy),
          EV.EV.vget(WC.nwv(hcm, src, c, g, n, hint, 0), yy), 0,
          Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, yy), EV.EV.view(r),
            WC.nwv(WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src,
              c, g, n, hint, 0), evn),
          Equal.trans(U32, EV.EV.vget(WC.nwv(hcm, src, c, g, n, hint, 0), yy),
            EV.EV.vget(hcm, yy), 0, h1, h2))


def WC.PostR(-r: Array<U32>, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +m0: EV.EV.Tr, +cur: U32, +b: Bool) -> Data:
  {EV.EV.view(r) == WC.fv(m0, src, n, hint, c, g, cur, b) : EV.EV.Tr}

# The view of `W.wcopy` itself, from the run's equation.
def WC.post_view(a: Array<U32>, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +m0: EV.EV.Tr, +cur: U32, +b: Bool, -r: Array<U32>,
    +er: {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>},
    +p: {EV.EV.view(r) == WC.fv(m0, src, n, hint, c, g, cur, b) : EV.EV.Tr}) ->
  {EV.EV.view(W.wcopy(a, src, n, hint, c, g))
   == WC.fv(m0, src, n, hint, c, g, cur, b) : EV.EV.Tr}:
  Equal.trans(EV.EV.Tr, EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
    EV.EV.view(r), WC.fv(m0, src, n, hint, c, g, cur, b),
    Equal.sym(EV.EV.Tr, EV.EV.view(r),
      EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
      Equal.cong(Array<U32>, EV.EV.Tr, z => EV.EV.view(z), r,
        W.wcopy(a, src, n, hint, c, g), er)),
    p)

# ---------------------------------------------------------------------------
# The destination bounds of a no-wrap copy, from the code's own fit test
# ---------------------------------------------------------------------------
#
# The packaged statement does not take the destination fit as a hypothesis:
# phase 0 decides it. `room == 1` means `(v + n) + 1 < inc(wit_size)`, which is
# `v + N + 1 <= wit_size`; with `dst = off_wit + v` that is the arena fit of the
# copy, so the destination and pow-2 bounds follow. The wrap path uses the
# cursor-0 bounds instead.

# `(a + b) + 1` as a Nat, when both parts are below `2^30`.
def WC.sum_inc_nat(+a: U32, +b: U32,
    +ha: {U32.is_lt(a, 1073741824) == True{} : Bool},
    +hb: {U32.is_lt(b, 1073741824) == True{} : Bool}) ->
  {U32.to_nat(U32.add(U32.add(a, b), 1))
   == Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n) : Nat}:
  +K : Nat = U32.to_nat(1073741824)
  +hkU : {U32.is_lt(0, 1073741824) == True{} : Bool} = {==}
  +hk : {Nat.is_lt(0n, K) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(0n, K), Nat.is_lt(U32.to_nat(0), K), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), 0n, U32.to_nat(0), {==}),
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(0), K),
        U32.is_lt(0, 1073741824), True{},
        Equal.sym(Bool, U32.is_lt(0, 1073741824),
          Nat.is_lt(U32.to_nat(0), U32.to_nat(1073741824)),
          FU.FU.u32_is_lt_nat(0, 1073741824)),
        hkU))
  +ha31 : {U32.is_lt(a, 2147483648) == True{} : Bool} =
    GL.GL.lt31_of_lt30(a, ha)
  +hb31 : {U32.is_lt(b, 2147483648) == True{} : Bool} =
    GL.GL.lt31_of_lt30(b, hb)
  +na : {Nat.is_lt(U32.to_nat(a), K) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), K),
      U32.is_lt(a, 1073741824), True{},
      Equal.sym(Bool, U32.is_lt(a, 1073741824),
        Nat.is_lt(U32.to_nat(a), U32.to_nat(1073741824)),
        FU.FU.u32_is_lt_nat(a, 1073741824)),
      ha)
  +nb : {Nat.is_lt(U32.to_nat(b), K) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), K),
      U32.is_lt(b, 1073741824), True{},
      Equal.sym(Bool, U32.is_lt(b, 1073741824),
        Nat.is_lt(U32.to_nat(b), U32.to_nat(1073741824)),
        FU.FU.u32_is_lt_nat(b, 1073741824)),
      hb)
  +hnat : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n),
                    Nat.add(K, K)) == True{} : Bool} =
    WC.add_add_succ_lt(U32.to_nat(a), U32.to_nat(b), K, hk, na, nb)
  +ea : {U32.to_nat(U32.add(a, b))
         == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat} =
    FU.FU.u32_add_nat(a, b, ha31, hb31)
  +e31 : {U32.to_nat(2147483648) == Nat.add(K, K) : Nat} = WC.two31_nat
  +hxy : {Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)),
                    Nat.add(K, K)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(a), U32.to_nat(b)),
      Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n), Nat.add(K, K),
      WC.lt_add_one(Nat.add(U32.to_nat(a), U32.to_nat(b))),
      NatProof.Nat.is_le_of_lt(
        Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n),
        Nat.add(K, K), hnat))
  +hmidnat : {Nat.is_lt(U32.to_nat(U32.add(a, b)),
                        U32.to_nat(2147483648)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(a, b)), U32.to_nat(2147483648)),
      Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(K, K)),
      True{},
      Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(U32.add(a, b)), U32.to_nat(2147483648)),
        Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)),
          U32.to_nat(2147483648)),
        Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(K, K)),
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(2147483648)),
          U32.to_nat(U32.add(a, b)),
          Nat.add(U32.to_nat(a), U32.to_nat(b)), ea),
        Equal.cong(Nat, Bool,
          z => Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), z),
          U32.to_nat(2147483648), Nat.add(K, K), e31)),
      hxy)
  +hmid : {U32.is_lt(U32.add(a, b), 2147483648) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.add(a, b), 2147483648),
      Nat.is_lt(U32.to_nat(U32.add(a, b)), U32.to_nat(2147483648)), True{},
      FU.FU.u32_is_lt_nat(U32.add(a, b), 2147483648), hmidnat)
  +h1 : {U32.is_lt(1, 2147483648) == True{} : Bool} = {==}
  Equal.trans(Nat, U32.to_nat(U32.add(U32.add(a, b), 1)),
    Nat.add(U32.to_nat(U32.add(a, b)), U32.to_nat(1)),
    Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n),
    FU.FU.u32_add_nat(U32.add(a, b), 1, hmid, h1),
    Equal.trans(Nat,
      Nat.add(U32.to_nat(U32.add(a, b)), U32.to_nat(1)),
      Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(1)),
      Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n),
      Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(1)),
        U32.to_nat(U32.add(a, b)),
        Nat.add(U32.to_nat(a), U32.to_nat(b)), ea),
      Equal.cong(Nat, Nat,
        z => Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), z),
        U32.to_nat(1), 1n, WC.one_nat)))

# `inc u` as a Nat, when `u` is below `2^30`.
def WC.inc_nat(+u: U32,
    +hu: {U32.is_lt(u, 1073741824) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(u)) == Nat.add(1n, U32.to_nat(u)) : Nat}:
  +hu31 : {U32.is_lt(u, 2147483648) == True{} : Bool} =
    GL.GL.lt31_of_lt30(u, hu)
  +hzi : {Arr.Arr.u32_zero_from(31n, u) == True{} : Bool} =
    WTT.TW.zf_of_lt(u, hu31)
  FT.FT.u32_inc_to_nat(31n, u, {==}, hzi)

# `ge01 a b == 0` is `a < b`.
def WC.room_contra(+a: U32, +b: U32,
    +hla: {U32.is_lt(a, 2147483648) == True{} : Bool},
    +hlb: {U32.is_lt(b, 2147483648) == True{} : Bool},
    +hroom: {A.ge01(a, b) == 0 : U32},
    +hg: {U32.is_ge(a, b) == True{} : Bool}) ->
  {U32.is_ge(a, b) == False{} : Bool}:
  +e1 : {A.ge01(a, b) == 1 : U32} = WC.room_of_ge(a, b, hla, hlb, hg)
  +e2 : {1 == 0 : U32} =
    Equal.trans(U32, 1, A.ge01(a, b), 0,
      Equal.sym(U32, A.ge01(a, b), 1, e1), hroom)
  +et : {U32.is_eq(1, 0) == True{} : Bool} =
    Equal.trans(Bool, U32.is_eq(1, 0), U32.is_eq(0, 0), True{},
      Equal.cong(U32, Bool, z => U32.is_eq(z, 0), 1, 0, e2),
      Arr.Arr.u32_is_eq_refl(0))
  +ef : {U32.is_eq(1, 0) == False{} : Bool} =
    GL.GL.ne_idx_sym(1, 0, {==})
  Empty.absurd({U32.is_ge(a, b) == False{} : Bool},
    Logic.Proof.false_ne_true(
      Equal.trans(Bool, False{}, U32.is_eq(1, 0), True{},
        Equal.sym(Bool, U32.is_eq(1, 0), False{}, ef), et)))

def WC.ge_false_of_room(+a: U32, +b: U32,
    +hla: {U32.is_lt(a, 2147483648) == True{} : Bool},
    +hlb: {U32.is_lt(b, 2147483648) == True{} : Bool},
    +hroom: {A.ge01(a, b) == 0 : U32}) -> {U32.is_ge(a, b) == False{} : Bool}:
  WC.bool_elim({U32.is_ge(a, b) == False{} : Bool}, U32.is_ge(a, b),
    hg => WC.room_contra(a, b, hla, hlb, hroom, hg), hf => hf)

# The fit test of a no-wrap copy, as a Nat bound on the arena.
def WC.room_nat(+c: U32, +g: U32, +v: U32, +n: U32, +N: Nat,
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hv30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hroom: {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 0
             : U32}) ->
  {Nat.is_le(Nat.add(Nat.add(U32.to_nat(v), N), 1n),
             U32.to_nat(G.wit_size(c))) == True{} : Bool}:
  +hla : {U32.is_lt(U32.add(U32.add(v, n), 1), 2147483648) == True{} : Bool} =
    WC.sum_inc_lt31(v, n, hv30, hn30)
  +hlb : {U32.is_lt(U32.inc(G.wit_size(c)), 2147483648) == True{} : Bool} =
    WC.inc_lt31(G.wit_size(c), GL.GL.wit_size_lt(c, g, hlay))
  +hgeF : {U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
           == False{} : Bool} =
    WC.ge_false_of_room(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)),
      hla, hlb, hroom)
  +hlt : {U32.is_lt(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
          == True{} : Bool} =
    WTT.TW.u32_not_ge_lt(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)),
      hgeF)
  +eA : {U32.to_nat(U32.add(U32.add(v, n), 1))
         == Nat.add(Nat.add(U32.to_nat(v), N), 1n) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(U32.add(v, n), 1)),
      Nat.add(Nat.add(U32.to_nat(v), U32.to_nat(n)), 1n),
      Nat.add(Nat.add(U32.to_nat(v), N), 1n),
      WC.sum_inc_nat(v, n, hv30, hn30),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(U32.to_nat(v), z), 1n),
        U32.to_nat(n), N, hnN))
  +eB : {U32.to_nat(U32.inc(G.wit_size(c)))
         == Nat.add(1n, U32.to_nat(G.wit_size(c))) : Nat} =
    WC.inc_nat(G.wit_size(c), GL.GL.wit_size_lt(c, g, hlay))
  +hN : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(v), N), 1n),
                   Nat.add(1n, U32.to_nat(G.wit_size(c)))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(Nat.add(U32.to_nat(v), N), 1n),
        Nat.add(1n, U32.to_nat(G.wit_size(c)))),
      Nat.is_lt(U32.to_nat(U32.add(U32.add(v, n), 1)),
        U32.to_nat(U32.inc(G.wit_size(c)))), True{},
      Equal.trans(Bool,
        Nat.is_lt(Nat.add(Nat.add(U32.to_nat(v), N), 1n),
          Nat.add(1n, U32.to_nat(G.wit_size(c)))),
        Nat.is_lt(U32.to_nat(U32.add(U32.add(v, n), 1)),
          Nat.add(1n, U32.to_nat(G.wit_size(c)))),
        Nat.is_lt(U32.to_nat(U32.add(U32.add(v, n), 1)),
          U32.to_nat(U32.inc(G.wit_size(c)))),
        Equal.cong(Nat, Bool,
          z => Nat.is_lt(z, Nat.add(1n, U32.to_nat(G.wit_size(c)))),
          Nat.add(Nat.add(U32.to_nat(v), N), 1n),
          U32.to_nat(U32.add(U32.add(v, n), 1)), Equal.sym(Nat,
            U32.to_nat(U32.add(U32.add(v, n), 1)),
            Nat.add(Nat.add(U32.to_nat(v), N), 1n), eA)),
        Equal.cong(Nat, Bool,
          z => Nat.is_lt(U32.to_nat(U32.add(U32.add(v, n), 1)), z),
          Nat.add(1n, U32.to_nat(G.wit_size(c))),
          U32.to_nat(U32.inc(G.wit_size(c))), Equal.sym(Nat,
            U32.to_nat(U32.inc(G.wit_size(c))),
            Nat.add(1n, U32.to_nat(G.wit_size(c))), eB))),
      Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(U32.add(U32.add(v, n), 1)),
          U32.to_nat(U32.inc(G.wit_size(c)))),
        U32.is_lt(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))), True{},
        Equal.sym(Bool, U32.is_lt(U32.add(U32.add(v, n), 1),
            U32.inc(G.wit_size(c))),
          Nat.is_lt(U32.to_nat(U32.add(U32.add(v, n), 1)),
            U32.to_nat(U32.inc(G.wit_size(c)))),
          FU.FU.u32_is_lt_nat(U32.add(U32.add(v, n), 1),
            U32.inc(G.wit_size(c)))),
        hlt))
  NatProof.Nat.is_le_of_lt_succ(Nat.add(Nat.add(U32.to_nat(v), N), 1n),
    U32.to_nat(G.wit_size(c)), hN)

# The destination of a no-wrap copy fits in the arena.
def WC.pd_nowrap(+d: Nat, +c: U32, +g: U32, +v: U32, +N: Nat,
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hsw: {Nat.is_le(Nat.add(Nat.add(U32.to_nat(v), N), 1n),
                     U32.to_nat(G.wit_size(c))) == True{} : Bool}) ->
  Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                          FT.FT.pow2(d)) == True{} : Bool},
    {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
               U32.to_nat(G.total_size(c, g))) == True{} : Bool}>:
  +W : Nat = U32.to_nat(G.off_wit(c, g))
  +S : Nat = U32.to_nat(G.wit_size(c))
  +T : Nat = U32.to_nat(G.total_size(c, g))
  +V : Nat = U32.to_nat(v)
  +D : Nat = U32.to_nat(WC.dst(c, g, v))
  +eD : {D == Nat.add(W, V) : Nat} =
    WC.dst_nat(c, g, v, GL.GL.off_wit_lt(c, g, hlay), hcur30)
  +h1 : {Nat.is_le(Nat.add(W, Nat.add(Nat.add(V, N), 1n)),
                   Nat.add(W, S)) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.add(Nat.add(V, N), 1n), S, W, hsw)
  +ea : {Nat.add(Nat.add(Nat.add(W, V), N), 1n)
         == Nat.add(W, Nat.add(Nat.add(V, N), 1n)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(Nat.add(W, V), N), 1n),
      Nat.add(Nat.add(W, V), Nat.add(N, 1n)),
      Nat.add(W, Nat.add(Nat.add(V, N), 1n)),
      NatProof.NatPrf.add_assoc(Nat.add(W, V), N, 1n),
      Equal.trans(Nat, Nat.add(Nat.add(W, V), Nat.add(N, 1n)),
        Nat.add(W, Nat.add(V, Nat.add(N, 1n))),
        Nat.add(W, Nat.add(Nat.add(V, N), 1n)),
        NatProof.NatPrf.add_assoc(W, V, Nat.add(N, 1n)),
        Equal.cong(Nat, Nat, z => Nat.add(W, z),
          Nat.add(V, Nat.add(N, 1n)), Nat.add(Nat.add(V, N), 1n),
          Equal.sym(Nat, Nat.add(Nat.add(V, N), 1n),
            Nat.add(V, Nat.add(N, 1n)),
            NatProof.NatPrf.add_assoc(V, N, 1n)))))
  +h2 : {Nat.is_le(Nat.add(Nat.add(D, N), 1n), Nat.add(W, S)) == True{}
         : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.add(Nat.add(D, N), 1n), Nat.add(W, S)),
      Nat.is_le(Nat.add(W, Nat.add(Nat.add(V, N), 1n)), Nat.add(W, S)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.add(W, S)),
        Nat.add(Nat.add(D, N), 1n), Nat.add(W, Nat.add(Nat.add(V, N), 1n)),
        Equal.trans(Nat, Nat.add(Nat.add(D, N), 1n),
          Nat.add(Nat.add(Nat.add(W, V), N), 1n),
          Nat.add(W, Nat.add(Nat.add(V, N), 1n)),
          Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, N), 1n), D,
            Nat.add(W, V), eD),
          ea)),
      h1)
  +eT : {Nat.add(W, S) == T : Nat} =
    Equal.sym(Nat, T, Nat.add(W, S), GL.GL.off_wit_nat(c, g, hlay))
  +h3 : {Nat.is_le(Nat.add(Nat.add(D, N), 1n), T) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.add(Nat.add(D, N), 1n), T),
      Nat.is_le(Nat.add(Nat.add(D, N), 1n), Nat.add(W, S)), True{},
      Equal.sym(Bool, Nat.is_le(Nat.add(Nat.add(D, N), 1n), Nat.add(W, S)),
        Nat.is_le(Nat.add(Nat.add(D, N), 1n), T),
        Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(Nat.add(D, N), 1n), z),
          Nat.add(W, S), T, eT)),
      h2)
  +h3pow : {Nat.is_lt(Nat.add(Nat.add(D, N), 1n), FT.FT.pow2(d)) == True{}
            : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(Nat.add(D, N), 1n), T, FT.FT.pow2(d),
      h3, hfit)
  +hsucc : {Nat.is_lt(Nat.add(D, N), Nat.add(Nat.add(D, N), 1n)) == True{}
            : Bool} =
    WC.lt_add_one_r(Nat.add(D, N))
  +hDN : {Nat.is_lt(Nat.add(D, N), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(D, N), Nat.add(Nat.add(D, N), 1n),
      FT.FT.pow2(d), hsucc,
      NatProof.Nat.is_le_of_lt(Nat.add(Nat.add(D, N), 1n), FT.FT.pow2(d),
        h3pow))
  Arr.DPair{hDN, h3}

# The destination of a no-wrap copy is below `2^30`.
def WC.dst_fit_lt30(+c: U32, +g: U32, +v: U32, +N: Nat,
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsw: {Nat.is_le(Nat.add(Nat.add(U32.to_nat(v), N), 1n),
                     U32.to_nat(G.wit_size(c))) == True{} : Bool}) ->
  {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool}:
  +W : Nat = U32.to_nat(G.off_wit(c, g))
  +S : Nat = U32.to_nat(G.wit_size(c))
  +T : Nat = U32.to_nat(G.total_size(c, g))
  +V : Nat = U32.to_nat(v)
  +D : Nat = U32.to_nat(WC.dst(c, g, v))
  +eD : {D == Nat.add(W, V) : Nat} =
    WC.dst_nat(c, g, v, GL.GL.off_wit_lt(c, g, hlay), hcur30)
  +hVle : {Nat.is_le(V, Nat.add(V, N)) == True{} : Bool} =
    FT.FT.nat_le_add_l(V, N)
  +hV1 : {Nat.is_lt(V, Nat.add(1n, Nat.add(V, N))) == True{} : Bool} =
    NatProof.Nat.is_lt_succ_of_le(V, Nat.add(V, N), hVle)
  +hVe : {Nat.add(1n, Nat.add(V, N)) == Nat.add(Nat.add(V, N), 1n) : Nat} =
    NatProof.NatPrf.add_comm(1n, Nat.add(V, N))
  +hVK : {Nat.is_lt(V, Nat.add(Nat.add(V, N), 1n)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(V, Nat.add(Nat.add(V, N), 1n)),
      Nat.is_lt(V, Nat.add(1n, Nat.add(V, N))), True{},
      Equal.sym(Bool, Nat.is_lt(V, Nat.add(1n, Nat.add(V, N))),
        Nat.is_lt(V, Nat.add(Nat.add(V, N), 1n)),
        Equal.cong(Nat, Bool, z => Nat.is_lt(V, z),
          Nat.add(1n, Nat.add(V, N)), Nat.add(Nat.add(V, N), 1n), hVe)),
      hV1)
  +hVS : {Nat.is_lt(V, S) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(V, Nat.add(Nat.add(V, N), 1n), S, hVK, hsw)
  +hWV : {Nat.is_lt(Nat.add(W, V), Nat.add(W, S)) == True{} : Bool} =
    FT.FT.nat_lt_add_l(V, S, W, hVS)
  +eT : {Nat.add(W, S) == T : Nat} =
    Equal.sym(Nat, T, Nat.add(W, S), GL.GL.off_wit_nat(c, g, hlay))
  +hDT1 : {Nat.is_lt(D, T) == Nat.is_lt(Nat.add(W, V), T) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, T), D, Nat.add(W, V), eD)
  +hDT2 : {Nat.is_lt(Nat.add(W, V), T)
           == Nat.is_lt(Nat.add(W, V), Nat.add(W, S)) : Bool} =
    Equal.sym(Bool, Nat.is_lt(Nat.add(W, V), Nat.add(W, S)),
      Nat.is_lt(Nat.add(W, V), T),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(W, V), z),
        Nat.add(W, S), T, eT))
  +hDT : {Nat.is_lt(D, T) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(D, T), Nat.is_lt(Nat.add(W, V), T), True{},
      hDT1,
      Equal.trans(Bool, Nat.is_lt(Nat.add(W, V), T),
        Nat.is_lt(Nat.add(W, V), Nat.add(W, S)), True{}, hDT2, hWV))
  +K30 : Nat = U32.to_nat(1073741824)
  +hT30 : {Nat.is_lt(T, K30) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(T, K30),
      U32.is_lt(G.total_size(c, g), 1073741824), True{},
      Equal.sym(Bool, U32.is_lt(G.total_size(c, g), 1073741824),
        Nat.is_lt(U32.to_nat(G.total_size(c, g)), U32.to_nat(1073741824)),
        FU.FU.u32_is_lt_nat(G.total_size(c, g), 1073741824)),
      htot30)
  WC.u32_lt_of_nat(WC.dst(c, g, v), 1073741824,
    NatProof.Nat.is_lt_le_trans(D, T, K30, hDT,
      NatProof.Nat.is_le_of_lt(T, K30, hT30)))

# ---------------------------------------------------------------------------
# The packaged soundness statement
# ---------------------------------------------------------------------------

# `x == 0` contradicts the nonzero guard of a finished copy.
def WC.zguard(-x: U32, +e: {x == 0 : U32},
    +h: {U32.is_eq(x, 0) == False{} : Bool}) -> Empty:
  +et : {U32.is_eq(x, 0) == True{} : Bool} =
    Equal.trans(Bool, U32.is_eq(x, 0), U32.is_eq(0, 0), True{},
      Equal.cong(U32, Bool, z => U32.is_eq(z, 0), x, 0, e),
      Arr.Arr.u32_is_eq_refl(0))
  Logic.Proof.false_ne_true(
    Equal.trans(Bool, False{}, U32.is_eq(x, 0), True{},
      Equal.sym(Bool, U32.is_eq(x, 0), False{}, h), et))

# Post 3 when the result cell is zero: there is nothing to claim.
def WC.p3_zero(+b: Bool, -r: Array<U32>, +m0: EV.EV.Tr, +c: U32, +g: U32,
    +v: U32, +e: {EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)) == 0 : U32}) ->
  WC.P3(b, r, m0, c, g, v):
  match b:
    case False{}:
      +hz => Empty.absurd(
        (@y: U32 ->
          {Nat.is_lt(U32.to_nat(y), U32.to_nat(WC.dst(c, g, v))) == True{}
           : Bool} ->
          {U32.is_eq(y, W.wcurcell(c, g)) == False{} : Bool} ->
          {U32.is_eq(y, W.wrescell(c, g)) == False{} : Bool} ->
          {EV.EV.vget(EV.EV.view(r), y) == EV.EV.vget(m0, y) : U32}),
        WC.zguard(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), e, hz))
    case True{}:
      +hz => Empty.absurd(
        (@y: U32 ->
          {Nat.is_le(U32.to_nat(G.off_tt(c, g)), U32.to_nat(y)) == True{}
           : Bool} ->
          {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(G.off_tt(c, g)),
               U32.to_nat(G.tt_size(c)))) == True{} : Bool} ->
          {EV.EV.vget(EV.EV.view(r), y) == 0 : U32}),
        WC.zguard(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), e, hz))

# Turn the guarded view equation into the guarded posts.
def WC.post_sound(+d: Nat, +m0: EV.EV.Tr, +src: U32, +n: U32, +hint: U32,
    +c: U32, +g: U32, +v: U32, +b: Bool, +N: Nat, -r: Array<U32>,
    s: WC.Sound<EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
         {EV.EV.view(r) == WC.fv(m0, src, n, hint, c, g, v, b) : EV.EV.Tr}>,
    +hdm: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsw: {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g))) == True{}
           : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N),
                     U32.to_nat(G.off_qgen(c, g))) == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +pdw: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                   FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool}) ->
  WC.P1(r, m0, src, hint, n, c, g, N) & WC.P2(r, m0, c, g, d)
  & WC.P3(b, r, m0, c, g, v):
  match s:
    case STrue{+e, ev}:
      +evn : {EV.EV.view(r)
              == WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b))
              : EV.EV.Tr} =
        WC.br_view(m0, src, n, hint, c, g, v, b, r, ev)
      p1 : WC.P1(r, m0, src, hint, n, c, g, N) =
        +hz =>
          (+j => +hj =>
            +hjd : {Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool} =
              NatProof.Nat.is_lt_le_trans(j, Nat.add(U32.to_nat(src), N),
                FT.FT.pow2(d),
                NatProof.Nat.is_lt_le_trans(j, N,
                  Nat.add(U32.to_nat(src), N), hj,
                  NatProof.Nat.is_le_add_self_l(U32.to_nat(src), N)),
                NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(src), N),
                  FT.FT.pow2(d), WC.ps1(d, c, g, src, N, psN)))
            WC.pcell(d, m0, src, n, hint, c, g, v, b, N, j, r, evn, hdm, hlay,
              hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, hsw, eN,
              pdN, pdw, psN, hNwit, hsq, hst, hjd, hj),
          (WC.phint(d, m0, src, n, hint, c, g, v, b, N, r, evn, hdm, hlay,
             hlt, hfit, hn30, hcur30, hdst30, hwt, htot30, hsw, eN, pdN, pdw),
           (WC.pfit(d, m0, src, n, hint, c, g, v, b, N, r, evn, hdm, hlay,
              hlt, pdw, pdN),
            WC.pcur(d, m0, src, n, hint, c, g, v, b, N, r, evn, hdm, hlay,
              hlt, hfit, hn30, hcur30, hdst30, hwt, htot30, hsw, eN, pdN,
              pdw))))
      p2 : WC.P2(r, m0, c, g, d) =
        +hz =>
          (x => houtt => hxpow => houta => hnec => hner => hnew =>
            WC.pframe(d, m0, src, n, hint, c, g, v, b, N, r, x, evn, hdm,
              hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt,
              hsw, eN, pdN, pdw, psN, hxpow, houtt, houta, hnec, hner, hnew))
      p3 : WC.P3(b, r, m0, c, g, v) =
        WC.pwrap(d, m0, src, n, hint, c, g, v, b, N, r, evn, hdm, hlay, hlt,
          hfit, htot30, hsrc30, hn30, hcur30, hdst30, hwt, hsw, eN, pdN, pdw,
          psN)
      (p1, (p2, p3))
    case SFalse{+e}:
      p1 : WC.P1(r, m0, src, hint, n, c, g, N) =
        +hz => Empty.absurd(
          (@j: Nat -> {Nat.is_lt(j, N) == True{} : Bool} ->
            {EV.EV.vget(EV.EV.view(r),
               U32.add(U32.add(G.off_wit(c, g),
                  U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)),
                 U32.from_nat(j)))
             == EV.EV.vget(m0, U32.add(src, U32.from_nat(j))) : U32})
          & {EV.EV.vget(EV.EV.view(r),
               U32.add(U32.add(G.off_wit(c, g),
                  U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)),
                 n)) == hint : U32}
          & {Nat.is_le(Nat.add(Nat.add(U32.to_nat(U32.add(G.off_wit(c, g),
                      U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
                        1))), N), 1n),
                      Nat.add(U32.to_nat(G.off_wit(c, g)),
                        U32.to_nat(G.wit_size(c)))) == True{} : Bool}
          & {EV.EV.vget(EV.EV.view(r), W.wcurcell(c, g))
             == U32.add(U32.add(U32.sub(
                  EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1), n), 1)
             : U32},
          WC.zguard(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), e, hz))
      p2 : WC.P2(r, m0, c, g, d) =
        +hz => Empty.absurd(
          (@y: U32 ->
            {Bool.or(Nat.is_lt(U32.to_nat(y), U32.to_nat(G.off_tt(c, g))),
                     Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                       U32.to_nat(G.tt_size(c))), U32.to_nat(y))) == True{}
             : Bool} ->
            {Nat.is_lt(U32.to_nat(y), FT.FT.pow2(d)) == True{} : Bool} ->
            {Bool.or(Nat.is_lt(U32.to_nat(y), U32.to_nat(G.off_wit(c, g))),
                     Nat.is_le(U32.to_nat(G.total_size(c, g)),
                       U32.to_nat(y))) == True{} : Bool} ->
            {U32.is_eq(y, W.wcurcell(c, g)) == False{} : Bool} ->
            {U32.is_eq(y, W.wrescell(c, g)) == False{} : Bool} ->
            {U32.is_eq(y, W.wwrapcell(c, g)) == False{} : Bool} ->
            {EV.EV.vget(EV.EV.view(r), y) == EV.EV.vget(m0, y) : U32}),
          WC.zguard(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), e, hz))
      p3 : WC.P3(b, r, m0, c, g, v) =
        WC.p3_zero(b, r, m0, c, g, v, e)
      (p1, (p2, p3))

# Mapping a guarded statement along a function of its payload.
def WC.sound_map(-x: U32, P: Data, Q: Data, s: WC.Sound<x, P>, f: P -> Q) ->
  WC.Sound<x, Q>:
  match s:
    case STrue{e, p}:
      STrue{e, f(p)}
    case SFalse{e}:
      SFalse{e}

# The wrap branch of `WC.fv` ignores the cursor it is handed.
def WC.fv_true_cur(+m0: EV.EV.Tr, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +v: U32, +w: U32) ->
  {WC.fv(m0, src, n, hint, c, g, v, True{})
   == WC.fv(m0, src, n, hint, c, g, w, True{}) : EV.EV.Tr}:
  {==}

# The run of `W.wcopy`, with the view its wrap branch leaves.
def WC.RunW(a: Array<U32>, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +m0: EV.EV.Tr, b: Bool, +cur: U32) -> Type:
  Sigma<&1, &1, Array<U32>, r =>
    {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>}
    & WC.Sound<EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
        {EV.EV.view(r) == WC.fv(m0, src, n, hint, c, g, cur, b) : EV.EV.Tr}>>

# The posts of a wrapped run. The stored offset names the arena's first cell,
# so the posts are stated at cursor 0.
def WC.finish_true(-a: Array<U32>, +d: Nat,
    +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32, +N: Nat, +cur: U32,
    +v: U32, +m0: EV.EV.Tr,
    s: WC.RunW(a, src, n, hint, c, g, m0, True{}, v),
    +hdm: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsw: {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g))) == True{}
           : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +pdw: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hdst30z: {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool},
    +hcur30z: {U32.is_lt(0, 1073741824) == True{} : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>}
    & WC.P1(r, m0, src, hint, n, c, g, N) & WC.P2(r, m0, c, g, d)
    & WC.P3(True{}, r, m0, c, g, v)>:
  (r, facts) = s
  (er, sound) = facts
  +evt : {WC.fv(m0, src, n, hint, c, g, v, True{})
          == WC.fv(m0, src, n, hint, c, g, 0, True{}) : EV.EV.Tr} =
    WC.fv_true_cur(m0, src, n, hint, c, g, v, 0)
  +sound0 : WC.Sound<EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
      {EV.EV.view(r) == WC.fv(m0, src, n, hint, c, g, 0, True{}) : EV.EV.Tr}> =
    WC.sound_map(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
      {EV.EV.view(r) == WC.fv(m0, src, n, hint, c, g, v, True{}) : EV.EV.Tr},
      {EV.EV.view(r) == WC.fv(m0, src, n, hint, c, g, 0, True{}) : EV.EV.Tr},
      sound,
      pv => Equal.trans(EV.EV.Tr, EV.EV.view(r),
        WC.fv(m0, src, n, hint, c, g, v, True{}),
        WC.fv(m0, src, n, hint, c, g, 0, True{}), pv, evt))
  (r, (er, WC.post_sound(d, m0, src, n, hint, c, g, 0, True{}, N, r, sound0,
    hdm, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30z, hdst30z, hwt, hsw, hsq,
    hst, eN, pdw, pdw, psN, hNwit)))

# The posts of a no-wrap run, at the cursor the copy started from.
def WC.finish_false(-a: Array<U32>, +d: Nat,
    +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32, +N: Nat, +cur: U32,
    +v: U32, +m0: EV.EV.Tr,
    s: WC.Run(a, src, n, hint, c, g, m0, v),
    +hdm: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsw: {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g))) == True{}
           : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +pdn: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +pdw: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hdst30n: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>}
    & WC.P1(r, m0, src, hint, n, c, g, N) & WC.P2(r, m0, c, g, d)
    & WC.P3(False{}, r, m0, c, g, v)>:
  (r, facts) = s
  (er, sound) = facts
  (r, (er, WC.post_sound(d, m0, src, n, hint, c, g, v, False{}, N, r, sound,
    hdm, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hdst30n, hwt, hsw, hsq,
    hst, eN, pdn, pdw, psN, hNwit)))

# The whole copy: the wrap test decides which view the run leaves, and each
# branch derives its own destination bounds. The wrap path uses the cursor-0
# bounds, the no-wrap path the fit test it just passed, so the statement takes
# neither `pdN` nor the destination's range as a hypothesis.
def WC.wcopy_full(a: Array<U32>, a0: Array<U32>, +d: Nat,
    +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32, +N: Nat, +cur: U32,
    a2: Array<U32>, +v: U32, +evc: {v == cur : U32},
    +eset: {a0 == Array.set(U32, a, W.wrescell(c, g), 0) : Array<U32>},
    +ep: {(a2, v) == Array.get(U32, a0, W.wcurcell(c, g))
          : Array<U32> & U32},
    +ecall: {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0,
                  src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>},
    +m0: EV.EV.Tr, +hdm0: EV.EV.TDepth(d, m0),
    +ev0: {EV.EV.view(a0) == m0 : EV.EV.Tr},
    +ev2a: {EV.EV.view(a2) == m0 : EV.EV.Tr},
    +hwr0: {EV.EV.vget(m0, W.wrescell(c, g)) == 0 : U32},
    +hwc0: {EV.EV.vget(m0, W.wcurcell(c, g)) == v : U32},
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    b: Bool,
    +eb: {b == U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
          : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>}
    & WC.P1(r, m0, src, hint, n, c, g, N) & WC.P2(r, m0, c, g, d)
    & WC.P3(b, r, m0, c, g, v)>:
  match b:
    case True{}:
      +hsw : {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g)))
              == True{} : Bool} =
        WC.src_lt_offwit(c, g, src, N, hlay, hNpos, hsq)
      +hla : {U32.is_lt(U32.add(U32.add(v, n), 1), 2147483648) == True{}
              : Bool} =
        WC.sum_inc_lt31(v, n, hcur30, hn30)
      +hlb : {U32.is_lt(U32.inc(G.wit_size(c)), 2147483648) == True{}
              : Bool} =
        WC.inc_lt31(G.wit_size(c), GL.GL.wit_size_lt(c, g, hlay))
      +hroom0 : {A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c)))
                  == 0 : U32} =
        WC.room0(c, g, n, N, hlay, hn30, hnN, hNwit)
      +hgeT : {U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
               == True{} : Bool} =
        Equal.sym(Bool, True{}, U32.is_ge(U32.add(U32.add(v, n), 1),
          U32.inc(G.wit_size(c))), eb)
      +hroom1 : {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 1
                 : U32} =
        WC.room_of_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)), hla,
          hlb, hgeT)
      +pdw : Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                      FT.FT.pow2(d)) == True{} : Bool},
             {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool}> =
        WC.pd_wrap(d, c, g, N, hlay, hfit, hNwit)
      +hdst30z : {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool} =
        WC.dst0_lt30(c, g, hlay, hwt, htot30)
      +hcur30z : {U32.is_lt(0, 1073741824) == True{} : Bool} = {==}
      WC.finish_true(a, d, src, n, hint, c, g, N, cur, v, m0,
        WC.wcopy_wrap_rebind(a, a0, src, n, hint, c, g, a2, v, ep, ecall, m0,
          WC.wrap_p0(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), src, n, hint, c,
            g, N, v, d, m0, hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hnN,
            hNpos, hwt, hwr0, hsq, pdw, psN, hroom0, hdst30z, hcur30z, hroom1,
            a2, ev2a)),
        hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hnN, hwt, hsw, hsq, hst,
        psN, hNwit, pdw, hdst30z, hcur30z)
    case False{}:
      +hsw : {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g)))
              == True{} : Bool} =
        WC.src_lt_offwit(c, g, src, N, hlay, hNpos, hsq)
      +hla : {U32.is_lt(U32.add(U32.add(v, n), 1), 2147483648) == True{}
              : Bool} =
        WC.sum_inc_lt31(v, n, hcur30, hn30)
      +hlb : {U32.is_lt(U32.inc(G.wit_size(c)), 2147483648) == True{}
              : Bool} =
        WC.inc_lt31(G.wit_size(c), GL.GL.wit_size_lt(c, g, hlay))
      +hgeF : {U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
               == False{} : Bool} =
        Equal.sym(Bool, False{}, U32.is_ge(U32.add(U32.add(v, n), 1),
          U32.inc(G.wit_size(c))), eb)
      +hroomv : {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 0
                 : U32} =
        WC.room_of_notge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)),
          hla, hlb, hgeF)
      +hnat : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(v), N), 1n),
                         U32.to_nat(G.wit_size(c))) == True{} : Bool} =
        WC.room_nat(c, g, v, n, N, hlay, hn30, hnN, hcur30, hroomv)
      +pdn : Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                      FT.FT.pow2(d)) == True{} : Bool},
             {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool}> =
        WC.pd_nowrap(d, c, g, v, N, hlay, hfit, hcur30, hnat)
      +hdst30n : {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool} =
        WC.dst_fit_lt30(c, g, v, N, hlay, hNpos, hcur30, htot30, hnat)
      +pdw : Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                      FT.FT.pow2(d)) == True{} : Bool},
             {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool}> =
        WC.pd_wrap(d, c, g, N, hlay, hfit, hNwit)
      +ehv : {U32.add(U32.add(v, n), 1) == U32.add(U32.add(cur, n), 1) : U32} =
        Equal.cong(U32, U32, x => U32.add(U32.add(x, n), 1), v, cur, evc)
      +hroom : {A.ge01(U32.add(U32.add(cur, n), 1), U32.inc(G.wit_size(c))) == 0
                : U32} =
        Equal.trans(U32,
          A.ge01(U32.add(U32.add(cur, n), 1), U32.inc(G.wit_size(c))),
          A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))), 0,
          Equal.cong(U32, U32, z => A.ge01(z, U32.inc(G.wit_size(c))),
            U32.add(U32.add(cur, n), 1), U32.add(U32.add(v, n), 1),
            Equal.sym(U32, U32.add(U32.add(v, n), 1),
              U32.add(U32.add(cur, n), 1), ehv)),
          hroomv)
      WC.finish_false(a, d, src, n, hint, c, g, N, cur, v, m0,
        WC.wcopy_sound(a, a0, d, src, n, hint, c, g, N, cur, a2, v, evc, eset,
          ep, ecall, m0, hdm0, ev0, hwr0, hwc0, hlay, hlt, hfit, hsrc30, hn30,
          hnN, hNpos, hcur30, hdst30n, hwt, hsq, pdn, psN, hroom),
        hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hnN, hwt, hsw,
        hsq, hst, psN, hNwit, pdn, pdw, hdst30n)

# The soundness of `W.wcopy`: a nonzero result names the copied cells, the
# hint, the arena fit and the new cursor; every cell outside the table, the
# arena and the three cursor cells is unchanged; and either the table and the
# arena below the copy point are untouched, or the table was cleared.
def WC.wcopy_post(a: Array<U32>, a0: Array<U32>, +d: Nat,
    +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32, +N: Nat, +cur: U32,
    a2: Array<U32>, +v: U32, +evc: {v == cur : U32},
    +eset: {a0 == Array.set(U32, a, W.wrescell(c, g), 0) : Array<U32>},
    +ep: {(a2, v) == Array.get(U32, a0, W.wcurcell(c, g))
          : Array<U32> & U32},
    +ecall: {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0,
                  src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>},
    +m0: EV.EV.Tr, +hdm0: EV.EV.TDepth(d, m0),
    +ev0: {EV.EV.view(a0) == m0 : EV.EV.Tr},
    +ev2a: {EV.EV.view(a2) == m0 : EV.EV.Tr},
    +hwr0: {EV.EV.vget(m0, W.wrescell(c, g)) == 0 : U32},
    +hwc0: {EV.EV.vget(m0, W.wcurcell(c, g)) == v : U32},
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>}
    & WC.P1(r, m0, src, hint, n, c, g, N) & WC.P2(r, m0, c, g, d)
    & WC.P3(U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))),
        r, m0, c, g, v)>:
  WC.wcopy_full(a, a0, d, src, n, hint, c, g, N, cur, a2, v, evc, eset, ep,
    ecall, m0, hdm0, ev0, ev2a, hwr0, hwc0, hlay, hlt, hfit, htot30, hsrc30,
    hn30, hnN, hNpos, hcur30, hwt, hsq, hst, psN, hNwit,
    U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))), {==})
# ---------------------------------------------------------------------------
# Fuel sufficiency: with enough fuel the copy reaches its final phase
# ---------------------------------------------------------------------------
#
# `WC.nw_go` proves that a run either finishes with the copied view or stops
# with the result cell still zero; that disjunction is what `WC.Sound` records.
# The posts the table insert needs are unconditional, and phase 3 always writes
# a nonzero result, so this section proves that the fuel `wcopy` passes is
# enough. The induction mirrors `WC.nw_go`: phase 1 at index `k` needs
# `(N - k) + 3` more steps, phase 3 needs 3, phase 4 needs 2 and phase 5 needs
# 1, written as `N + 3 <= k + fuel` in phase 1 so no subtraction appears. The
# invariant carries `WC.NInv` in phase 1, for the copied source cell, and the
# result cell and the array's view in the phases that write.

# The run statement, as a function of the pair the code is handed.
def WC.FG(+fuel: Nat, +ph: U32, +i: U32, +src: U32, +dst: U32, +n: U32,
    +cur: U32, +hint: U32, +c: U32, +g: U32, rp: Array<U32> & U32) -> Type:
  {EV.EV.vget(EV.EV.view(W.wcp_go(fuel, ph, i, src, dst, n, cur, hint, c, g,
      rp)), W.wrescell(c, g)) == U32.inc(cur) : U32}

# The nonzero result, a shape that does not name the cursor.
def WC.FZ(+fuel: Nat, +ph: U32, +i: U32, +src: U32, +dst: U32, +n: U32,
    +cur: U32, +hint: U32, +c: U32, +g: U32, rp: Array<U32> & U32) -> Type:
  {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(fuel, ph, i, src, dst, n, cur, hint,
      c, g, rp)), W.wrescell(c, g)), 0) == False{} : Bool}

# The fuel each phase still needs.
def WC.FNeed(p: WC.Ph, +k: Nat, +N: Nat, +fuel: Nat) -> Type:
  match p:
    case P1{}:
      {Nat.is_le(Nat.add(N, 3n), Nat.add(k, fuel)) == True{} : Bool}
    case P3{}:
      {Nat.is_le(3n, fuel) == True{} : Bool}
    case P4{}:
      {Nat.is_le(2n, fuel) == True{} : Bool}
    case P5{}:
      {Nat.is_le(1n, fuel) == True{} : Bool}

# The result cell in each phase: still zero until phase 3 writes it.
def WC.RB(p: WC.Ph, +cur: U32, +m: EV.EV.Tr, +c: U32, +g: U32,
    -a2: Array<U32>) -> Data:
  match p:
    case P1{}:
      {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32}
    case P3{}:
      {EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)) == 0 : U32}
    case P4{}:
      {EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)) == U32.inc(cur) : U32}
    case P5{}:
      {EV.EV.vget(EV.EV.view(a2), W.wrescell(c, g)) == U32.inc(cur) : U32}

# The phase-1 loop invariant plus the result cell; the later phases also name
# the array's view, so the writes can be computed without unfolding it.
def WC.NInv2(p: WC.Ph, +i: U32, +src: U32, +n: U32, +cur: U32, +hint: U32,
    +c: U32, +g: U32, +k: Nat, +N: Nat, +d: Nat, +m: EV.EV.Tr,
    +ma: EV.EV.Tr, -a2: Array<U32>, +v: U32) -> Data:
  match p:
    case P1{}:
      Arr.Arr.DPair<WC.NInv(P1{}, i, src, n, cur, hint, c, g, k, N, m, a2, v),
        WC.RB(P1{}, cur, m, c, g, a2)>
    case P3{}:
      Arr.Arr.DPair<EV.EV.TDepth(d, ma),
        Arr.Arr.DPair<{EV.EV.view(a2) == ma : EV.EV.Tr},
          WC.RB(P3{}, cur, m, c, g, a2)>>
    case P4{}:
      Arr.Arr.DPair<{EV.EV.view(a2) == ma : EV.EV.Tr},
        {EV.EV.vget(ma, W.wrescell(c, g)) == U32.inc(cur) : U32}>
    case P5{}:
      WC.RB(P5{}, cur, m, c, g, a2)

# `a <= b` cancels a common left summand.
def WC.le_add_cancel(a: Nat, +b: Nat, +c: Nat,
    +h: {Nat.is_le(Nat.add(a, b), Nat.add(a, c)) == True{} : Bool}) ->
  {Nat.is_le(b, c) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n++p:
      WC.le_add_cancel(p, b, c,
        NatProof.Nat.is_le_succ_inv(Nat.add(p, b), Nat.add(p, c), h))

# One phase-1 step moves the bound from index `k` to index `k + 1`.
def WC.need_step(+N: Nat, +k: Nat, +f: Nat,
    +h: {Nat.is_le(Nat.add(N, 3n), Nat.add(k, Nat.add(1n, f))) == True{}
        : Bool}) ->
  {Nat.is_le(Nat.add(N, 3n), Nat.add(Nat.add(1n, k), f)) == True{} : Bool}:
  +e : {Nat.add(k, Nat.add(1n, f)) == Nat.add(Nat.add(1n, k), f) : Nat} =
    NatProof.NatPrf.add_succ(k, f)
  NatProof.Nat.is_le_eq_r(Nat.add(N, 3n), Nat.add(k, Nat.add(1n, f)),
    Nat.add(Nat.add(1n, k), f), e, h)

# The last phase-1 step leaves phase 3, which needs three steps.
def WC.need_done(+N: Nat, +k: Nat, +f: Nat,
    +h: {Nat.is_le(Nat.add(N, 3n), Nat.add(k, Nat.add(1n, f))) == True{}
        : Bool},
    +eKN: {Nat.add(1n, k) == N : Nat}) ->
  {Nat.is_le(3n, f) == True{} : Bool}:
  +e : {Nat.add(k, Nat.add(1n, f)) == Nat.add(N, f) : Nat} =
    Equal.trans(Nat, Nat.add(k, Nat.add(1n, f)),
      Nat.add(Nat.add(1n, k), f), Nat.add(N, f),
      NatProof.NatPrf.add_succ(k, f),
      Equal.cong(Nat, Nat, z => Nat.add(z, f), Nat.add(1n, k), N, eKN))
  +hN : {Nat.is_le(Nat.add(N, 3n), Nat.add(N, f)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(N, 3n), Nat.add(k, Nat.add(1n, f)),
      Nat.add(N, f), e, h)
  WC.le_add_cancel(N, 3n, f, hN)

# A phase-1 run with no fuel cannot satisfy its bound.
def WC.nw_zero_absurd(+N: Nat, +k: Nat,
    +hkN: {Nat.is_lt(k, N) == True{} : Bool},
    +h: {Nat.is_le(Nat.add(N, 3n), k) == True{} : Bool}) -> Empty:
  +hkNle : {Nat.is_le(k, N) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(k, N, hkN)
  +h1 : {Nat.is_le(Nat.add(k, 3n), Nat.add(N, 3n)) == True{} : Bool} =
    NatProof.Nat.is_le_add_r(k, N, 3n, hkNle)
  +h3 : {Nat.is_le(Nat.add(k, 3n), k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(k, 3n), Nat.add(N, 3n), k, h1, h)
  +hltk : {Nat.is_lt(k, Nat.add(k, 3n)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(k, Nat.add(k, 3n)),
      Nat.is_lt(k, Nat.add(Nat.add(k, 2n), 1n)), True{},
      Equal.sym(Bool, Nat.is_lt(k, Nat.add(Nat.add(k, 2n), 1n)),
        Nat.is_lt(k, Nat.add(k, 3n)),
        Equal.cong(Nat, Bool, z => Nat.is_lt(k, z),
          Nat.add(Nat.add(k, 2n), 1n), Nat.add(k, 3n),
          NatProof.NatPrf.add_assoc(k, 2n, 1n))),
      WC.lt_succ_of_le(k, Nat.add(k, 2n), FT.FT.nat_le_add_l(k, 2n)))
  NatProof.Nat.not_lt_self(k,
    NatProof.Nat.is_lt_le_trans(k, Nat.add(k, 3n), k, hltk, h3))

# `dst + n` is not the result cell: the result cell is below the arena.
def WC.hnv_ne_wr(+c: U32, +g: U32, +n: U32, +N: Nat, +cur: U32,
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool}) ->
  {U32.is_eq(U32.add(WC.dst(c, g, cur), n), W.wrescell(c, g)) == False{}
   : Bool}:
  +hwrw : {Nat.is_lt(U32.to_nat(W.wrescell(c, g)), U32.to_nat(G.off_wit(c, g)))
           == True{} : Bool} =
    WC.wr_lt_wit(c, g, hlay)
  +hwd : {Nat.is_le(U32.to_nat(G.off_wit(c, g)),
                    U32.to_nat(WC.dst(c, g, cur))) == True{} : Bool} =
    WC.dst_le_wit(c, g, cur, GL.GL.off_wit_lt(c, g, hlay), hcur30)
  +edn : {U32.to_nat(U32.add(WC.dst(c, g, cur), n))
          == Nat.add(U32.to_nat(WC.dst(c, g, cur)), N) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(WC.dst(c, g, cur), n)),
      Nat.add(U32.to_nat(WC.dst(c, g, cur)), U32.to_nat(n)),
      Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
      FU.FU.u32_add_nat(WC.dst(c, g, cur), n,
        GL.GL.lt31_of_lt30(WC.dst(c, g, cur), hdst30),
        GL.GL.lt31_of_lt30(n, hn30)),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(WC.dst(c, g, cur)), z),
        U32.to_nat(n), N, hnN))
  +hle : {Nat.is_le(U32.to_nat(WC.dst(c, g, cur)),
                   Nat.add(U32.to_nat(WC.dst(c, g, cur)), N)) == True{}
          : Bool} =
    FT.FT.nat_le_add_l(U32.to_nat(WC.dst(c, g, cur)), N)
  +hDN : {Nat.is_le(U32.to_nat(WC.dst(c, g, cur)),
                    U32.to_nat(U32.add(WC.dst(c, g, cur), n))) == True{}
          : Bool} =
    NatProof.Nat.is_le_eq_r(U32.to_nat(WC.dst(c, g, cur)),
      Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
      U32.to_nat(U32.add(WC.dst(c, g, cur), n)), Equal.sym(Nat,
        U32.to_nat(U32.add(WC.dst(c, g, cur), n)),
        Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), edn), hle)
  +hlt : {Nat.is_lt(U32.to_nat(W.wrescell(c, g)),
                   U32.to_nat(U32.add(WC.dst(c, g, cur), n))) == True{}
         : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(W.wrescell(c, g)),
      U32.to_nat(G.off_wit(c, g)),
      U32.to_nat(U32.add(WC.dst(c, g, cur), n)), hwrw,
      NatProof.Nat.is_le_trans(U32.to_nat(G.off_wit(c, g)),
        U32.to_nat(WC.dst(c, g, cur)),
        U32.to_nat(U32.add(WC.dst(c, g, cur), n)), hwd, hDN))
  GL.GL.ne_idx_sym(U32.add(WC.dst(c, g, cur), n), W.wrescell(c, g), hlt)

# The finishing induction.
def WC.nw_fin(+fuel: Nat, +p: WC.Ph, +i: U32, +src: U32, +n: U32, +cur: U32,
    +hint: U32, +c: U32, +g: U32, +k: Nat, +N: Nat, +d: Nat,
    +m: EV.EV.Tr, +ma: EV.EV.Tr, +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hcur30: {U32.is_lt(cur, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, cur), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwc: {EV.EV.vget(m, W.wcurcell(c, g)) == cur : U32},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, cur)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    need: WC.FNeed(p, k, N, fuel),
    b: Bool,
    +eb: {b == U32.is_ge(U32.inc(i), n) : Bool},
    a2: Array<U32>, +v: U32,
    inv: WC.NInv2(p, i, src, n, cur, hint, c, g, k, N, d, m, ma, a2, v)) ->
  WC.FG(fuel, WC.ph(p), i, src, WC.dst(c, g, cur), n, cur, hint, c, g, (a2, v)):
  match fuel:
    case 0n:
      match p:
        case P1{}:
          Arr.DPair{+ninv, +rb0} = inv
          Arr.DPair{+evk, +r1} = ninv
          Arr.DPair{+evv, +r2} = r1
          Arr.DPair{+ei, +r3} = r2
          Arr.DPair{+hkN, +r4} = r3
          Arr.DPair{+hzi, +hib} = r4
          Empty.absurd(
            WC.FG(0n, 1, i, src, WC.dst(c, g, cur), n, cur, hint, c, g,
              (a2, v)),
            WC.nw_zero_absurd(N, k, hkN,
              NatProof.Nat.is_le_eq_r(Nat.add(N, 3n), Nat.add(k, 0n), k,
                NatProof.NatPrf.add_zero(k), need)))
        case P3{}:
          Empty.absurd(
            WC.FG(0n, 3, i, src, WC.dst(c, g, cur), n, cur, hint, c, g,
              (a2, v)),
            Logic.Proof.false_ne_true(need))
        case P4{}:
          Empty.absurd(
            WC.FG(0n, 4, i, src, WC.dst(c, g, cur), n, cur, hint, c, g,
              (a2, v)),
            Logic.Proof.false_ne_true(need))
        case P5{}:
          Empty.absurd(
            WC.FG(0n, 5, i, src, WC.dst(c, g, cur), n, cur, hint, c, g,
              (a2, v)),
            Logic.Proof.false_ne_true(need))
    case 1n+f:
      match p:
        case P5{}:
          inv
        case P4{}:
          Arr.DPair{+hview, +rb0} = inv
          WTT.TW.read_use(
            q => WC.FG(f, 5, i, src, WC.dst(c, g, cur), n, cur, hint, c, g,
              q),
            a2, 0, ma, hview,
            a3 => w => e6 => ev6 => ew =>
              need5 : WC.FNeed(P5{}, k, N, f) =
                NatProof.Nat.is_le_succ_inv(1n, f, need)
              +inv5 : WC.NInv2(P5{}, i, src, n, cur, hint, c, g, k, N, d, m,
                ma, a3, w) =
                Equal.trans(U32, EV.EV.vget(EV.EV.view(a3), W.wrescell(c, g)),
                  EV.EV.vget(ma, W.wrescell(c, g)), U32.inc(cur),
                  Equal.cong(EV.EV.Tr, U32,
                    z => EV.EV.vget(z, W.wrescell(c, g)), EV.EV.view(a3), ma,
                    ev6), rb0)
              WC.nw_fin(f, P5{}, i, src, n, cur, hint, c, g, k, N, d, m, ma,
                hdm, hlay, hlt, hfit, hsrc30, hn30, hnN, hcur30, hdst30, hwt,
                hwc, hsq, hNwit, pdN, psN, need5, b, eb, a3, w, inv5))
        case P3{}:
          Arr.DPair{+pd1, +pd2} = pdN
          Arr.DPair{+td0, +r1} = inv
          Arr.DPair{+hview, +rb0} = r1
          +dn : U32 = WC.dst(c, g, cur)
          +wr : U32 = W.wcurcell(c, g)
          +wr2 : U32 = W.wrescell(c, g)
          +cxv : U32 = U32.add(U32.add(v, n), 1)
          +hnv : U32 = U32.add(dn, n)
          +rv : U32 = U32.inc(U32.sub(dn, G.off_wit(c, g)))
          +m3 : EV.EV.Tr = EV.EV.vset(ma, wr, cxv)
          +m4 : EV.EV.Tr = EV.EV.vset(m3, hnv, hint)
          +m5 : EV.EV.Tr = EV.EV.vset(m4, wr2, rv)
          +td3 : EV.EV.TDepth(d, m3) = EV.EV.tdepth_vset(d, ma, wr, cxv, td0)
          +td4 : EV.EV.TDepth(d, m4) = EV.EV.tdepth_vset(d, m3, hnv, hint, td3)
          +td5 : EV.EV.TDepth(d, m5) = EV.EV.tdepth_vset(d, m4, wr2, rv, td4)
          +hzfm : {Arr.Arr.u32_zero_from(d, wr) == True{} : Bool} =
            WC.zf_wit(d, c, g, wr, hfit, hwt, WC.wc_lt_wit(c, g, hlay))
          +hzfr : {Arr.Arr.u32_zero_from(d, wr2) == True{} : Bool} =
            WC.zf_wit(d, c, g, wr2, hfit, hwt, WC.wr_lt_wit(c, g, hlay))
          +edn : {U32.to_nat(hnv) == Nat.add(U32.to_nat(dn), N) : Nat} =
            Equal.trans(Nat, U32.to_nat(U32.add(dn, n)),
              Nat.add(U32.to_nat(dn), U32.to_nat(n)),
              Nat.add(U32.to_nat(dn), N),
              FU.FU.u32_add_nat(dn, n, GL.GL.lt31_of_lt30(dn, hdst30),
                GL.GL.lt31_of_lt30(n, hn30)),
              Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dn), z),
                U32.to_nat(n), N, hnN))
          +hzfn : {Arr.Arr.u32_zero_from(d, hnv) == True{} : Bool} =
            FT.FT.u32_zero_from_of_to_nat_lt(d, hnv,
              WC.lt_of_nat_eq(hnv, Nat.add(U32.to_nat(dn), N), FT.FT.pow2(d),
                edn, pd1))
          +e1 : {EV.EV.vget(m3, wr2) == EV.EV.vget(ma, wr2) : U32} =
            EV.EV.vget_vset_diff(d, ma, wr, wr2, cxv, td0, hlt, hzfm, hzfr,
              WC.wc_ne_wr(c, g, hlay))
          +e2 : {EV.EV.vget(m4, wr2) == EV.EV.vget(m3, wr2) : U32} =
            EV.EV.vget_vset_diff(d, m3, hnv, wr2, hint, td3, hlt, hzfn, hzfr,
              WC.hnv_ne_wr(c, g, n, N, cur, hlay, hn30, hnN, hcur30, hdst30))
          +e3 : {EV.EV.vget(m5, wr2) == rv : U32} =
            EV.EV.vget_vset_same(d, m4, wr2, rv, td4)
          +edc : {U32.sub(dn, G.off_wit(c, g)) == cur : U32} =
            WC.add_sub_cancel(G.off_wit(c, g), cur)
          +erv : {rv == U32.inc(cur) : U32} =
            Equal.cong(U32, U32, z => U32.inc(z), U32.sub(dn, G.off_wit(c, g)),
              cur, edc)
          need4 : WC.FNeed(P4{}, k, N, f) =
            NatProof.Nat.is_le_succ_inv(2n, f, need)
          WTT.TW.set_use(
            q => WC.FG(f, 4, i, src, WC.dst(c, g, cur), n, cur, hint, c, g,
              Array.get(U32, Array.set(U32, Array.set(U32, q, hnv, hint), wr2,
                rv), 0)),
            a2, wr, cxv, ma, hview,
            b3 => e3b => ev3 =>
              WTT.TW.set_use(
                q => WC.FG(f, 4, i, src, WC.dst(c, g, cur), n, cur, hint, c,
                  g, Array.get(U32, Array.set(U32, q, wr2, rv), 0)),
                b3, hnv, hint, m3, ev3,
                b4 => e4 => ev4 =>
                  WTT.TW.set_use(
                    q => WC.FG(f, 4, i, src, WC.dst(c, g, cur), n, cur,
                      hint, c, g, Array.get(U32, q, 0)),
                    b4, wr2, rv, m4, ev4,
                    b5 => e5 => ev5 =>
                      WTT.TW.read_use(
                        q => WC.FG(f, 4, i, src, WC.dst(c, g, cur), n, cur,
                          hint, c, g, q),
                        b5, 0, m5, ev5,
                        a5 => w5 => e6 => ev6 => ew =>
                          +rb4 : {EV.EV.vget(m5, W.wrescell(c, g))
                                  == U32.inc(cur) : U32} =
                            Equal.trans(U32, EV.EV.vget(m5, W.wrescell(c, g)),
                              rv, U32.inc(cur), e3, erv)
                          +inv4 : WC.NInv2(P4{}, i, src, n, cur, hint, c, g, k,
                            N, d, m, m5, a5, w5) = Arr.DPair{ev6, rb4}
                          WC.nw_fin(f, P4{}, i, src, n, cur, hint, c, g, k, N,
                            d, m, m5, hdm, hlay, hlt, hfit, hsrc30, hn30, hnN,
                            hcur30, hdst30, hwt, hwc, hsq, hNwit, pdN,
                            psN, need4, b, eb, a5, w5, inv4)))))
        case P1{}:
          Arr.DPair{+pd1, +pd2} = pdN
          match b:
          case True{}:
            Arr.DPair{+ninv, +rb0} = inv
            Arr.DPair{+evk, +r1} = ninv
            Arr.DPair{+evv, +r2} = r1
            Arr.DPair{+ei, +r3} = r2
            Arr.DPair{+hkN, +r4} = r3
            Arr.DPair{+hzi, +hib} = r4
            +dn : U32 = WC.dst(c, g, cur)
            +wr : U32 = W.wcurcell(c, g)
            +cx : U32 = U32.add(dn, i)
            +done : U32 = A.ge01(U32.inc(i), n)
            +idxv : U32 = A.sel(A.ge01(U32.inc(i), n), W.wcurcell(c, g),
                                U32.add(src, U32.inc(i)))
            +src1 : U32 = U32.add(src, U32.from_nat(1n+k))
            +mv : EV.EV.Tr = EV.EV.vset(WC.cpyv(m, m, src, dn, k), cx, v)
            +hn31 : {U32.is_lt(n, 2147483648) == True{} : Bool} =
              GL.GL.lt31_of_lt30(n, hn30)
            +htot30 : {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool} =
              GL.GL.total_size_lt(c, g, hlay)
            +hwd : {Nat.is_le(U32.to_nat(G.off_wit(c, g)), U32.to_nat(dn))
                    == True{} : Bool} =
              WC.dst_le_wit(c, g, cur, GL.GL.off_wit_lt(c, g, hlay), hcur30)
            +hqw : {Nat.is_le(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
                              U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
              WC.qgen_size_le_wit(c, g, hlay)
            +hnp : {Nat.is_lt(N, FT.FT.pow2(d)) == True{} : Bool} =
              NatProof.Nat.is_le_lt_trans(N, Nat.add(U32.to_nat(dn), N), FT.FT.pow2(d),
                FT.FT.nat_le_add_r(U32.to_nat(dn), N), pd1)
            +hkd : {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool} =
              NatProof.Nat.is_lt_le_trans(k, N, FT.FT.pow2(d), hkN,
                NatProof.Nat.is_le_of_lt(N, FT.FT.pow2(d), hnp))
            +ek : {U32.to_nat(i) == k : Nat} =
              Equal.trans(Nat, U32.to_nat(i), U32.to_nat(U32.from_nat(k)), k,
                Equal.cong(U32, Nat, x => U32.to_nat(x), i, U32.from_nat(k), ei),
                FT.FT.u32_to_nat_from_nat(d, k, hlt, hkd))
            +eiK : {U32.to_nat(U32.inc(i)) == 1n+k : Nat} =
              Equal.trans(Nat, U32.to_nat(U32.inc(i)), Nat.add(1n, U32.to_nat(i)), 1n+k,
                FT.FT.u32_inc_to_nat(31n, i, {==}, hzi),
                Equal.cong(Nat, Nat, x => Nat.add(1n, x), U32.to_nat(i), k, ek))
            +ei2 : {U32.inc(i) == U32.from_nat(1n+k) : U32} =
              Equal.cong(U32, U32, x => U32.inc(x), i, U32.from_nat(k), ei)
            +hK : {Nat.is_le(1n+k, N) == True{} : Bool} =
              WTT.TW.succ_le_of_lt(k, N, hkN)
            +hKd : {Nat.is_lt(1n+k, FT.FT.pow2(d)) == True{} : Bool} =
              NatProof.Nat.is_le_lt_trans(1n+k, N, FT.FT.pow2(d), hK, hnp)
            +hxwit : {Nat.is_lt(U32.to_nat(src1), U32.to_nat(G.off_wit(c, g)))
                      == True{} : Bool} =
              WC.src_lt_wit(d, c, g, src, 1n+k, N, hlt, hsrc30, htot30, hwt, hKd, hK, hsq,
                hqw)
            +ege : {A.ge01(U32.inc(i), n)
                    == FA.FA.b01(U32.is_ge(U32.inc(i), n)) : U32} =
              FA.FA.ge01_eq(U32.inc(i), n, hib, hn31)
            +ecx : {U32.add(dn, i) == U32.add(dn, U32.from_nat(k)) : U32} =
              Equal.cong(U32, U32, x => U32.add(dn, x), i, U32.from_nat(k), ei)
            +enw : {mv == WC.cpyv(m, m, src, dn, 1n+k) : EV.EV.Tr} =
              Equal.trans(EV.EV.Tr, mv,
                EV.EV.vset(WC.cpyv(m, m, src, dn, k), U32.add(dn, U32.from_nat(k)), v),
                WC.cpyv(m, m, src, dn, 1n+k),
                Equal.cong(U32, EV.EV.Tr,
                  z => EV.EV.vset(WC.cpyv(m, m, src, dn, k), z, v), cx,
                  U32.add(dn, U32.from_nat(k)), ecx),
                Equal.cong(U32, EV.EV.Tr,
                  z => EV.EV.vset(WC.cpyv(m, m, src, dn, k),
                    U32.add(dn, U32.from_nat(k)), z), v,
                  EV.EV.vget(m, U32.add(src, U32.from_nat(k))), evv))

            WTT.TW.set_use(
              q => WC.FG(f, A.sel(A.ge01(U32.inc(i), n), 3, 1), U32.inc(i),
                src, WC.dst(c, g, cur), n, cur, hint, c, g,
                Array.get(U32, q, idxv)),
              a2, cx, v, WC.cpyv(m, m, src, dn, k), evk,
              b3 => e3 => ev3 =>
                WTT.TW.read_use(
                  q => WC.FG(f, A.sel(A.ge01(U32.inc(i), n), 3, 1),
                    U32.inc(i), src, WC.dst(c, g, cur), n, cur, hint, c, g, q),
                  b3, idxv, mv, ev3,
                  a3 => w => e6 => ev6 => ew =>
                    +ew0 : {w == EV.EV.vget(mv, idxv) : U32} = ew
                    +ev60 : {EV.EV.view(a3) == mv : EV.EV.Tr} = ev6
                    +eT : {b == True{} : Bool} = {==}
                    +ehge : {U32.is_ge(U32.inc(i), n) == True{} : Bool} =
                      Equal.trans(Bool, U32.is_ge(U32.inc(i), n), b, True{},
                        Equal.sym(Bool, b, U32.is_ge(U32.inc(i), n), eb), eT)
                    +ed : {A.ge01(U32.inc(i), n) == 1 : U32} =
                      Equal.trans(U32, A.ge01(U32.inc(i), n),
                        FA.FA.b01(U32.is_ge(U32.inc(i), n)), 1, ege,
                        Equal.cong(Bool, U32, x => FA.FA.b01(x), U32.is_ge(U32.inc(i), n),
                          True{}, ehge))
                    +esel : {A.sel(A.ge01(U32.inc(i), n), 3, 1) == 3 : U32} =
                      Equal.trans(U32, A.sel(A.ge01(U32.inc(i), n), 3, 1), A.sel(1, 3, 1), 3,
                        Equal.cong(U32, U32, x => A.sel(x, 3, 1), done, 1, ed),
                        FA.FA.sel_true(3, 1))
                    +eph : {3 == A.sel(A.ge01(U32.inc(i), n), 3, 1) : U32} =
                      Equal.sym(U32, A.sel(A.ge01(U32.inc(i), n), 3, 1), 3, esel)
                    +eselidx : {idxv == wr : U32} =
                      Equal.trans(U32, idxv, A.sel(1, wr, U32.add(src, U32.inc(i))), wr,
                        Equal.cong(U32, U32, x => A.sel(x, wr, U32.add(src, U32.inc(i))), done, 1,
                          ed),
                        FA.FA.sel_true(wr, U32.add(src, U32.inc(i))))
                    +ewy : {w == EV.EV.vget(mv, wr) : U32} =
                      Equal.trans(U32, w, EV.EV.vget(mv, idxv), EV.EV.vget(mv, wr), ew0,
                        Equal.cong(U32, U32, y => EV.EV.vget(mv, y), idxv, wr, eselidx))
                    +ehgeN : {Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)) == True{}
                            : Bool} =
                      Equal.trans(Bool, Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)),
                        U32.is_ge(U32.inc(i), n), True{},
                        Equal.sym(Bool, U32.is_ge(U32.inc(i), n),
                          Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)),
                          FU.FU.u32_is_ge_nat(U32.inc(i), n)), ehge)
                    +hleN : {Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i))) == True{} : Bool} =
                      Equal.trans(Bool, Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i))),
                        Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)), True{},
                        Equal.sym(Bool, Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(n)),
                          Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i))),
                          WTT.TW.ge_le(U32.to_nat(U32.inc(i)), U32.to_nat(n))), ehgeN)
                    +hleN2 : {Nat.is_le(N, 1n+k) == True{} : Bool} =
                      Equal.trans(Bool, Nat.is_le(N, 1n+k),
                        Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i))), True{},
                        Equal.trans(Bool, Nat.is_le(N, 1n+k), Nat.is_le(U32.to_nat(n), 1n+k),
                          Nat.is_le(U32.to_nat(n), U32.to_nat(U32.inc(i))),
                          Equal.cong(Nat, Bool, x => Nat.is_le(x, 1n+k), N, U32.to_nat(n),
                            Equal.sym(Nat, U32.to_nat(n), N, hnN)),
                          Equal.cong(Nat, Bool, y => Nat.is_le(U32.to_nat(n), y), 1n+k,
                            U32.to_nat(U32.inc(i)),
                            Equal.sym(Nat, U32.to_nat(U32.inc(i)), 1n+k, eiK))),
                        hleN)
                    +eKN : {1n+k == N : Nat} = WC.le_antisym(1n+k, N, hK, hleN2)
                    +ecp : {WC.cpyv(m, m, src, dn, 1n+k) == WC.cpyv(m, m, src, dn, N)
                           : EV.EV.Tr} =
                      Equal.cong(Nat, EV.EV.Tr, x => WC.cpyv(m, m, src, dn, x), 1n+k, N, eKN)
                    +emvN : {mv == WC.cpyv(m, m, src, dn, N) : EV.EV.Tr} =
                      Equal.trans(EV.EV.Tr, mv, WC.cpyv(m, m, src, dn, 1n+k),
                        WC.cpyv(m, m, src, dn, N), enw, ecp)
                    +ev3n : {EV.EV.view(a3) == WC.cpyv(m, m, src, dn, N) : EV.EV.Tr} =
                      Equal.trans(EV.EV.Tr, EV.EV.view(a3), mv, WC.cpyv(m, m, src, dn, N), ev60,
                        emvN)
                    +ewr1 : {EV.EV.vget(mv, wr) == EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), wr)
                            : U32} =
                      Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, wr), mv,
                        WC.cpyv(m, m, src, dn, 1n+k), enw)
                    +ewr2 : {EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), wr)
                            == EV.EV.vget(m, wr) : U32} =
                      WC.cpyv_wit_le(d, c, g, m, m, src, dn, 1n+k, N, wr, hdm, hlt, hfit, htot30,
                        hdst30, hsrc30, pdN, psN, hK, WC.wc_lt_wit(c, g, hlay), hwt, hwd)
                    +ewrA : {EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), wr) == cur : U32} =
                      Equal.trans(U32, EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), wr),
                        EV.EV.vget(m, wr), cur, ewr2, hwc)
                    +ewcur : {w == cur : U32} =
                      Equal.trans(U32, w, EV.EV.vget(mv, wr), cur, ewy,
                        Equal.trans(U32, EV.EV.vget(mv, wr),
                          EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), wr), cur, ewr1, ewrA))
                    +rbw : WC.RB(P3{}, cur, m, c, g, a3) =
                      Equal.trans(U32,
                        EV.EV.vget(EV.EV.view(a3), W.wrescell(c, g)),
                        EV.EV.vget(WC.cpyv(m, m, src, dn, N),
                          W.wrescell(c, g)), 0,
                        Equal.cong(EV.EV.Tr, U32,
                          z => EV.EV.vget(z, W.wrescell(c, g)),
                          EV.EV.view(a3), WC.cpyv(m, m, src, dn, N), ev3n),
                        Equal.trans(U32,
                          EV.EV.vget(WC.cpyv(m, m, src, dn, N),
                            W.wrescell(c, g)),
                          EV.EV.vget(m, W.wrescell(c, g)), 0,
                          WC.cpyv_wit_le(d, c, g, m, m, src, dn, N, N,
                            W.wrescell(c, g), hdm, hlt, hfit, htot30, hdst30,
                            hsrc30, pdN, psN, NatProof.Nat.is_le_refl(N),
                            WC.wr_lt_wit(c, g, hlay), hwt, hwd),
                          rb0))
                    +tdcp : EV.EV.TDepth(d, WC.cpyv(m, m, src, dn, N)) =
                      WC.cpyv_depth(d, m, m, src, dn, N, hdm)
                    +inv3a : WC.NInv2(P3{}, U32.inc(i), src, n, cur, hint, c,
                      g, 1n+k, N, d, m, WC.cpyv(m, m, src, dn, N), a3, w) =
                      Arr.DPair{tdcp, Arr.DPair{ev3n, rbw}}
                    need3 : WC.FNeed(P3{}, 1n+k, N, f) =
                      WC.need_done(N, k, f, need, eKN)
                    %eph : {EV.EV.vget(EV.EV.view(W.wcp_go(f, _,
                        U32.inc(i), src, WC.dst(c, g, cur), n, cur, hint, c, g,
                        (a3, w))), W.wrescell(c, g))
                      == U32.inc(cur) : U32}
                    WC.nw_fin(f, P3{}, U32.inc(i), src, n, cur, hint, c, g,
                      1n+k, N, d, m, WC.cpyv(m, m, src, dn, N), hdm, hlay,
                      hlt, hfit, hsrc30, hn30, hnN, hcur30, hdst30, hwt, hwc,
                      hsq, hNwit, pdN, psN, need3,
                      U32.is_ge(U32.inc(U32.inc(i)), n), {==}, a3, w, inv3a)))
          case False{}:
            Arr.DPair{+ninv, +rb0} = inv
            Arr.DPair{+evk, +r1} = ninv
            Arr.DPair{+evv, +r2} = r1
            Arr.DPair{+ei, +r3} = r2
            Arr.DPair{+hkN, +r4} = r3
            Arr.DPair{+hzi, +hib} = r4
            +dn : U32 = WC.dst(c, g, cur)
            +wr : U32 = W.wcurcell(c, g)
            +cx : U32 = U32.add(dn, i)
            +done : U32 = A.ge01(U32.inc(i), n)
            +idxv : U32 = A.sel(A.ge01(U32.inc(i), n), W.wcurcell(c, g),
                                U32.add(src, U32.inc(i)))
            +src1 : U32 = U32.add(src, U32.from_nat(1n+k))
            +mv : EV.EV.Tr = EV.EV.vset(WC.cpyv(m, m, src, dn, k), cx, v)
            +hn31 : {U32.is_lt(n, 2147483648) == True{} : Bool} =
              GL.GL.lt31_of_lt30(n, hn30)
            +htot30 : {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool} =
              GL.GL.total_size_lt(c, g, hlay)
            +hwd : {Nat.is_le(U32.to_nat(G.off_wit(c, g)), U32.to_nat(dn))
                    == True{} : Bool} =
              WC.dst_le_wit(c, g, cur, GL.GL.off_wit_lt(c, g, hlay), hcur30)
            +hqw : {Nat.is_le(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
                              U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
              WC.qgen_size_le_wit(c, g, hlay)
            +hnp : {Nat.is_lt(N, FT.FT.pow2(d)) == True{} : Bool} =
              NatProof.Nat.is_le_lt_trans(N, Nat.add(U32.to_nat(dn), N), FT.FT.pow2(d),
                FT.FT.nat_le_add_r(U32.to_nat(dn), N), pd1)
            +hkd : {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool} =
              NatProof.Nat.is_lt_le_trans(k, N, FT.FT.pow2(d), hkN,
                NatProof.Nat.is_le_of_lt(N, FT.FT.pow2(d), hnp))
            +ek : {U32.to_nat(i) == k : Nat} =
              Equal.trans(Nat, U32.to_nat(i), U32.to_nat(U32.from_nat(k)), k,
                Equal.cong(U32, Nat, x => U32.to_nat(x), i, U32.from_nat(k), ei),
                FT.FT.u32_to_nat_from_nat(d, k, hlt, hkd))
            +eiK : {U32.to_nat(U32.inc(i)) == 1n+k : Nat} =
              Equal.trans(Nat, U32.to_nat(U32.inc(i)), Nat.add(1n, U32.to_nat(i)), 1n+k,
                FT.FT.u32_inc_to_nat(31n, i, {==}, hzi),
                Equal.cong(Nat, Nat, x => Nat.add(1n, x), U32.to_nat(i), k, ek))
            +ei2 : {U32.inc(i) == U32.from_nat(1n+k) : U32} =
              Equal.cong(U32, U32, x => U32.inc(x), i, U32.from_nat(k), ei)
            +hK : {Nat.is_le(1n+k, N) == True{} : Bool} =
              WTT.TW.succ_le_of_lt(k, N, hkN)
            +hKd : {Nat.is_lt(1n+k, FT.FT.pow2(d)) == True{} : Bool} =
              NatProof.Nat.is_le_lt_trans(1n+k, N, FT.FT.pow2(d), hK, hnp)
            +hxwit : {Nat.is_lt(U32.to_nat(src1), U32.to_nat(G.off_wit(c, g)))
                      == True{} : Bool} =
              WC.src_lt_wit(d, c, g, src, 1n+k, N, hlt, hsrc30, htot30, hwt, hKd, hK, hsq,
                hqw)
            +ege : {A.ge01(U32.inc(i), n)
                    == FA.FA.b01(U32.is_ge(U32.inc(i), n)) : U32} =
              FA.FA.ge01_eq(U32.inc(i), n, hib, hn31)
            +ecx : {U32.add(dn, i) == U32.add(dn, U32.from_nat(k)) : U32} =
              Equal.cong(U32, U32, x => U32.add(dn, x), i, U32.from_nat(k), ei)
            +enw : {mv == WC.cpyv(m, m, src, dn, 1n+k) : EV.EV.Tr} =
              Equal.trans(EV.EV.Tr, mv,
                EV.EV.vset(WC.cpyv(m, m, src, dn, k), U32.add(dn, U32.from_nat(k)), v),
                WC.cpyv(m, m, src, dn, 1n+k),
                Equal.cong(U32, EV.EV.Tr,
                  z => EV.EV.vset(WC.cpyv(m, m, src, dn, k), z, v), cx,
                  U32.add(dn, U32.from_nat(k)), ecx),
                Equal.cong(U32, EV.EV.Tr,
                  z => EV.EV.vset(WC.cpyv(m, m, src, dn, k),
                    U32.add(dn, U32.from_nat(k)), z), v,
                  EV.EV.vget(m, U32.add(src, U32.from_nat(k))), evv))

            WTT.TW.set_use(
              q => WC.FG(f, A.sel(A.ge01(U32.inc(i), n), 3, 1), U32.inc(i),
                src, WC.dst(c, g, cur), n, cur, hint, c, g,
                Array.get(U32, q, idxv)),
              a2, cx, v, WC.cpyv(m, m, src, dn, k), evk,
              b3 => e3 => ev3 =>
                WTT.TW.read_use(
                  q => WC.FG(f, A.sel(A.ge01(U32.inc(i), n), 3, 1),
                    U32.inc(i), src, WC.dst(c, g, cur), n, cur, hint, c, g, q),
                  b3, idxv, mv, ev3,
                  a3 => w => e6 => ev6 => ew =>
                    +ew0 : {w == EV.EV.vget(mv, idxv) : U32} = ew
                    +ev60 : {EV.EV.view(a3) == mv : EV.EV.Tr} = ev6
                    +eF : {b == False{} : Bool} = {==}
                    +ehge : {U32.is_ge(U32.inc(i), n) == False{} : Bool} =
                      Equal.trans(Bool, U32.is_ge(U32.inc(i), n), b, False{},
                        Equal.sym(Bool, b, U32.is_ge(U32.inc(i), n), eb), eF)
                    +ed0 : {A.ge01(U32.inc(i), n) == 0 : U32} =
                      Equal.trans(U32, A.ge01(U32.inc(i), n),
                        FA.FA.b01(U32.is_ge(U32.inc(i), n)), 0, ege,
                        Equal.cong(Bool, U32, x => FA.FA.b01(x), U32.is_ge(U32.inc(i), n),
                          False{}, ehge))
                    +ehlt : {U32.is_lt(U32.inc(i), n) == True{} : Bool} =
                      WTT.TW.u32_not_ge_lt(U32.inc(i), n, ehge)
                    +ehltN : {Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(n)) == True{} : Bool} =
                      Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(n)),
                        U32.is_lt(U32.inc(i), n), True{},
                        Equal.sym(Bool, U32.is_lt(U32.inc(i), n),
                          Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(n)),
                          FU.FU.u32_is_lt_nat(U32.inc(i), n)), ehlt)
                    +hk1N : {Nat.is_lt(1n+k, N) == True{} : Bool} =
                      Equal.trans(Bool, Nat.is_lt(1n+k, N),
                        Nat.is_lt(U32.to_nat(U32.inc(i)), N), True{},
                        Equal.cong(Nat, Bool, x => Nat.is_lt(x, N), 1n+k,
                          U32.to_nat(U32.inc(i)),
                          Equal.sym(Nat, U32.to_nat(U32.inc(i)), 1n+k, eiK)),
                        Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.inc(i)), N),
                          Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(n)), True{},
                          Equal.cong(Nat, Bool, y => Nat.is_lt(U32.to_nat(U32.inc(i)), y), N,
                            U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), N, hnN)), ehltN))
                    +esel : {A.sel(A.ge01(U32.inc(i), n), 3, 1) == 1 : U32} =
                      Equal.trans(U32, A.sel(A.ge01(U32.inc(i), n), 3, 1), A.sel(0, 3, 1), 1,
                        Equal.cong(U32, U32, x => A.sel(x, 3, 1), done, 0, ed0),
                        FA.FA.sel_false(3, 1))
                    +eph : {1 == A.sel(A.ge01(U32.inc(i), n), 3, 1) : U32} =
                      Equal.sym(U32, A.sel(A.ge01(U32.inc(i), n), 3, 1), 1, esel)
                    +eselidx : {idxv == U32.add(src, U32.inc(i)) : U32} =
                      Equal.trans(U32, idxv, A.sel(0, wr, U32.add(src, U32.inc(i))),
                        U32.add(src, U32.inc(i)),
                        Equal.cong(U32, U32, x => A.sel(x, wr, U32.add(src, U32.inc(i))), done, 0,
                          ed0),
                        FA.FA.sel_false(wr, U32.add(src, U32.inc(i))))
                    +eidx2 : {idxv == src1 : U32} =
                      Equal.trans(U32, idxv, U32.add(src, U32.inc(i)), src1, eselidx,
                        Equal.cong(U32, U32, x => U32.add(src, x), U32.inc(i),
                          U32.from_nat(1n+k), ei2))
                    +ewy : {w == EV.EV.vget(mv, src1) : U32} =
                      Equal.trans(U32, w, EV.EV.vget(mv, idxv), EV.EV.vget(mv, src1), ew0,
                        Equal.cong(U32, U32, y => EV.EV.vget(mv, y), idxv, src1, eidx2))
                    +emv1 : {EV.EV.vget(mv, src1) == EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), src1)
                            : U32} =
                      Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, src1), mv,
                        WC.cpyv(m, m, src, dn, 1n+k), enw)
                    +emv2 : {EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), src1)
                            == EV.EV.vget(m, src1) : U32} =
                      WC.cpyv_wit_le(d, c, g, m, m, src, dn, 1n+k, N, src1, hdm, hlt, hfit,
                        htot30, hdst30, hsrc30, pdN, psN, hK, hxwit, hwt, hwd)
                    +evv2 : {w == EV.EV.vget(m, src1) : U32} =
                      Equal.trans(U32, w, EV.EV.vget(mv, src1), EV.EV.vget(m, src1), ewy,
                        Equal.trans(U32, EV.EV.vget(mv, src1),
                          EV.EV.vget(WC.cpyv(m, m, src, dn, 1n+k), src1), EV.EV.vget(m, src1),
                          emv1, emv2))
                    +hzi2 : {Arr.Arr.u32_zero_from(31n, U32.inc(i)) == True{} : Bool} =
                      WTT.TW.zf_of_lt(U32.inc(i), hib)
                    +hib2 : {U32.is_lt(U32.inc(U32.inc(i)), 2147483648) == True{} : Bool} =
                      WTT.TW.inc_lt31(U32.inc(i), n, hn31, hzi2, ehlt)
                    +evkn : {EV.EV.view(a3) == WC.cpyv(m, m, src, dn, 1n+k) : EV.EV.Tr} =
                      Equal.trans(EV.EV.Tr, EV.EV.view(a3), mv, WC.cpyv(m, m, src, dn, 1n+k),
                        ev60, enw)
                    +inv1 : WC.NInv(P1{}, U32.inc(i), src, n, cur, hint, c, g,
                      1n+k, N, m, a3, w) =
                      Arr.DPair{evkn, Arr.DPair{evv2, Arr.DPair{ei2,
                        Arr.DPair{hk1N, Arr.DPair{hzi2, hib2}}}}}
                    +inv1b : WC.NInv2(P1{}, U32.inc(i), src, n, cur, hint, c,
                      g, 1n+k, N, d, m, m, a3, w) = Arr.DPair{inv1, rb0}
                    need1 : WC.FNeed(P1{}, 1n+k, N, f) =
                      WC.need_step(N, k, f, need)
                    %eph : {EV.EV.vget(EV.EV.view(W.wcp_go(f, _,
                        U32.inc(i), src, WC.dst(c, g, cur), n, cur, hint, c, g,
                        (a3, w))), W.wrescell(c, g))
                      == U32.inc(cur) : U32}
                    WC.nw_fin(f, P1{}, U32.inc(i), src, n, cur, hint, c, g,
                      1n+k, N, d, m, m, hdm, hlay, hlt, hfit, hsrc30, hn30,
                      hnN, hcur30, hdst30, hwt, hwc, hsq, hNwit, pdN,
                      psN, need1, U32.is_ge(U32.inc(U32.inc(i)), n), {==}, a3,
                      w, inv1b)))

# The result-cell form of the phase-0 statement: after the reads the run is the
# no-wrap loop, whose fuel count phase 1 is stated against.
def WC.NFin2(+f: Nat, +ph: U32, +src: U32, +room: U32, +dst: U32, +n: U32,
    +v: U32, +pv: U32, +hint: U32, +c: U32, +g: U32,
    rp: Array<U32> & U32) -> Type:
  WC.FZ(f, ph, 0, src, dst, n, v, hint, c, g, rp)

# Phase 0 with enough fuel: the run copies and returns a nonzero result.
def WC.nw_fin_p0(+f: Nat, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +N: Nat, +v: U32, +d: Nat, +m: EV.EV.Tr,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwc: {EV.EV.vget(m, W.wcurcell(c, g)) == v : U32},
    +hwr0: {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +hroom: {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 0
             : U32},
    +hneed: {Nat.is_le(Nat.add(N, 3n), f) == True{} : Bool},
    a0: Array<U32>, +ev0: {EV.EV.view(a0) == m : EV.EV.Tr}) ->
  WC.FZ(1n+f, 0, 0, src, 0, n, 0, hint, c, g,
    Array.get(U32, a0, W.wcurcell(c, g))):
  WTT.TW.read_use(
    q => WC.FZ(1n+f, 0, 0, src, 0, n, 0, hint, c, g, q),
    a0, W.wcurcell(c, g), m, ev0,
    a1 => +v1 => e1 => ev1 => ew1 =>
      +evv : {v1 == v : U32} =
        Equal.trans(U32, v1, EV.EV.vget(m, W.wcurcell(c, g)), v, ew1, hwc)
      +evvs : {v == v1 : U32} = Equal.sym(U32, v1, v, evv)
      +edv : {WC.dst(c, g, v) == WC.dst(c, g, v1) : U32} =
        Equal.sym(U32, WC.dst(c, g, v1), WC.dst(c, g, v),
          Equal.cong(U32, U32, x => WC.dst(c, g, x), v1, v, evv))
      +room : U32 = U32.sub(1, A.ge01(U32.add(U32.add(v1, n), 1),
        U32.inc(G.wit_size(c))))
      +hroom1 : {A.ge01(U32.add(U32.add(v1, n), 1), U32.inc(G.wit_size(c)))
                 == 0 : U32} =
        Equal.trans(U32,
          A.ge01(U32.add(U32.add(v1, n), 1), U32.inc(G.wit_size(c))),
          A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))), 0,
          Equal.cong(U32, U32,
            x => A.ge01(U32.add(U32.add(x, n), 1), U32.inc(G.wit_size(c))), v1,
            v, evv), hroom)
      +eroom : {room == 1 : U32} =
        Equal.trans(U32, room, U32.sub(1, 0), 1,
          Equal.cong(U32, U32, x => U32.sub(1, x),
            A.ge01(U32.add(U32.add(v1, n), 1), U32.inc(G.wit_size(c))), 0,
            hroom1), {==})
      +ephs : {1 == A.sel(room, 1, 2) : U32} =
        Equal.sym(U32, A.sel(room, 1, 2), 1,
          Equal.trans(U32, A.sel(room, 1, 2), A.sel(1, 1, 2), 1,
            Equal.cong(U32, U32, x => A.sel(x, 1, 2), room, 1, eroom),
            FA.FA.sel_true(1, 2)))
      +edst : {WC.dst(c, g, v1)
               == A.sel(room, U32.add(G.off_wit(c, g), v1), 0) : U32} =
        Equal.sym(U32, A.sel(room, U32.add(G.off_wit(c, g), v1), 0),
          WC.dst(c, g, v1),
          Equal.trans(U32, A.sel(room, U32.add(G.off_wit(c, g), v1), 0),
            A.sel(1, U32.add(G.off_wit(c, g), v1), 0), WC.dst(c, g, v1),
            Equal.cong(U32, U32,
              x => A.sel(x, U32.add(G.off_wit(c, g), v1), 0), room, 1, eroom),
            FA.FA.sel_true(U32.add(G.off_wit(c, g), v1), 0)))
      +eidx : {A.sel(room, src, 0) == src : U32} =
        Equal.trans(U32, A.sel(room, src, 0), A.sel(1, src, 0), src,
          Equal.cong(U32, U32, x => A.sel(x, src, 0), room, 1, eroom),
          FA.FA.sel_true(src, 0))
      WTT.TW.read_use(
        q => WC.NFin2(f, A.sel(room, 1, 2), src, room,
          A.sel(room, U32.add(G.off_wit(c, g), v1), 0), n, v1, v, hint, c, g,
          q),
        a1, A.sel(room, src, 0), m, ev1,
        a2 => +w => e2 => ev2 => ew2 =>
          %ephs : WC.NFin2(f, _, src, room,
            A.sel(room, U32.add(G.off_wit(c, g), v1), 0), n, v1, v, hint, c,
            g, (a2, w))
          %edst : WC.NFin2(f, 1, src, room, _, n, v1, v, hint, c, g,
            (a2, w))
          %edv : WC.NFin2(f, 1, src, room, _, n, v1, v, hint, c, g,
            (a2, w))
          %evvs : WC.NFin2(f, 1, src, room, WC.dst(c, g, v), n, _, v, hint,
            c, g, (a2, w))
          +eadd : {U32.add(src, U32.from_nat(0n)) == A.sel(room, src, 0)
                   : U32} =
            Equal.trans(U32, U32.add(src, U32.from_nat(0n)), src,
              A.sel(room, src, 0), WTT.TW.u32_add_zero_r(src),
              Equal.sym(U32, A.sel(room, src, 0), src, eidx))
          +evg : {EV.EV.vget(m, A.sel(room, src, 0))
                  == EV.EV.vget(m, U32.add(src, U32.from_nat(0n))) : U32} =
            Equal.cong(U32, U32, x => EV.EV.vget(m, x), A.sel(room, src, 0),
              U32.add(src, U32.from_nat(0n)),
              Equal.sym(U32, U32.add(src, U32.from_nat(0n)),
                A.sel(room, src, 0), eadd))
          +ewz : {w == EV.EV.vget(m, U32.add(src, U32.from_nat(0n))) : U32} =
            %evg : {w == _ : U32}
            ew2
          +ninv : WC.NInv(P1{}, 0, src, n, v, hint, c, g, 0n, N, m, a2, w) =
            Arr.DPair{ev2, Arr.DPair{ewz, Arr.DPair{{==},
              Arr.DPair{hNpos, Arr.DPair{{==}, {==}}}}}}
          +inv0 : WC.NInv2(P1{}, 0, src, n, v, hint, c, g, 0n, N, d, m, m, a2,
            w) = Arr.DPair{ninv, hwr0}
          +hres : {EV.EV.vget(EV.EV.view(W.wcp_go(f, 1, 0, src,
                       WC.dst(c, g, v), n, v, hint, c, g, (a2, w))),
                     W.wrescell(c, g)) == U32.inc(v) : U32} =
            WC.nw_fin(f, P1{}, 0, src, n, v, hint, c, g, 0n, N, d, m, m, hdm,
              hlay, hlt, hfit, hsrc30, hn30, hnN, hcur30, hdst30, hwt, hwc,
              hsq, hNwit, pdN, psN, hneed, U32.is_ge(U32.inc(0), n), {==}, a2,
              w, inv0)
          Equal.trans(Bool,
            U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(f, 1, 0, src,
              WC.dst(c, g, v), n, v, hint, c, g, (a2, w))),
              W.wrescell(c, g)), 0),
            U32.is_eq(U32.inc(v), 0), False{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
              EV.EV.vget(EV.EV.view(W.wcp_go(f, 1, 0, src, WC.dst(c, g, v),
                  n, v, hint, c, g, (a2, w))), W.wrescell(c, g)),
              U32.inc(v), hres),
            WC.inc_ne_zero(v, hcur30))))

# Phase 0 with the pair already in hand and enough fuel: the same steps as
# `WC.p0_pair` up to the copy loop, which `WC.nw_fin` finishes with a nonzero
# result.
def WC.nw_fin_p0_pair(+f: Nat, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +N: Nat, +v: U32, +d: Nat, +m: EV.EV.Tr,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwc: {EV.EV.vget(m, W.wcurcell(c, g)) == v : U32},
    +hwr0: {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +hroom: {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 0
             : U32},
    +hneed: {Nat.is_le(Nat.add(N, 3n), f) == True{} : Bool},
    a2: Array<U32>, +ev2: {EV.EV.view(a2) == m : EV.EV.Tr}) ->
  WC.FZ(1n+f, 0, 0, src, 0, n, 0, hint, c, g, (a2, v)):
  +room : U32 = U32.sub(1, A.ge01(U32.add(U32.add(v, n), 1),
    U32.inc(G.wit_size(c))))
  +eroom : {room == 1 : U32} =
    Equal.trans(U32, room, U32.sub(1, 0), 1,
      Equal.cong(U32, U32, x => U32.sub(1, x),
        A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))), 0, hroom),
      {==})
  +ephs : {1 == A.sel(room, 1, 2) : U32} =
    Equal.sym(U32, A.sel(room, 1, 2), 1,
      Equal.trans(U32, A.sel(room, 1, 2), A.sel(1, 1, 2), 1,
        Equal.cong(U32, U32, x => A.sel(x, 1, 2), room, 1, eroom),
        FA.FA.sel_true(1, 2)))
  +edst : {WC.dst(c, g, v)
           == A.sel(room, U32.add(G.off_wit(c, g), v), 0) : U32} =
    Equal.sym(U32, A.sel(room, U32.add(G.off_wit(c, g), v), 0),
      WC.dst(c, g, v),
      Equal.trans(U32, A.sel(room, U32.add(G.off_wit(c, g), v), 0),
        A.sel(1, U32.add(G.off_wit(c, g), v), 0), WC.dst(c, g, v),
        Equal.cong(U32, U32,
          x => A.sel(x, U32.add(G.off_wit(c, g), v), 0), room, 1, eroom),
        FA.FA.sel_true(U32.add(G.off_wit(c, g), v), 0)))
  +eidx : {A.sel(room, src, 0) == src : U32} =
    Equal.trans(U32, A.sel(room, src, 0), A.sel(1, src, 0), src,
      Equal.cong(U32, U32, x => A.sel(x, src, 0), room, 1, eroom),
      FA.FA.sel_true(src, 0))
  %ephs : WC.FZ(f, _, 0, src, A.sel(room, U32.add(G.off_wit(c, g), v), 0),
      n, v, hint, c, g, Array.get(U32, a2, A.sel(room, src, 0)))
  %edst : WC.FZ(f, 1, 0, src, _, n, v, hint, c, g,
      Array.get(U32, a2, A.sel(room, src, 0)))
  WTT.TW.read_use(
    q => WC.FZ(f, 1, 0, src, WC.dst(c, g, v), n, v, hint, c, g, q),
    a2, A.sel(room, src, 0), m, ev2,
    a3 => +w => e3 => ev3 => ew3 =>
      +eadd : {U32.add(src, U32.from_nat(0n)) == A.sel(room, src, 0) : U32} =
        Equal.trans(U32, U32.add(src, U32.from_nat(0n)), src,
          A.sel(room, src, 0), WTT.TW.u32_add_zero_r(src),
          Equal.sym(U32, A.sel(room, src, 0), src, eidx))
      +evg : {EV.EV.vget(m, A.sel(room, src, 0))
              == EV.EV.vget(m, U32.add(src, U32.from_nat(0n))) : U32} =
        Equal.cong(U32, U32, x => EV.EV.vget(m, x), A.sel(room, src, 0),
          U32.add(src, U32.from_nat(0n)),
          Equal.sym(U32, U32.add(src, U32.from_nat(0n)),
            A.sel(room, src, 0), eadd))
      +ewz : {w == EV.EV.vget(m, U32.add(src, U32.from_nat(0n))) : U32} =
        %evg : {w == _ : U32}
        ew3
      +ninv : WC.NInv(P1{}, 0, src, n, v, hint, c, g, 0n, N, m, a3, w) =
        Arr.DPair{ev3, Arr.DPair{ewz, Arr.DPair{{==},
          Arr.DPair{hNpos, Arr.DPair{{==}, {==}}}}}}
      +inv0 : WC.NInv2(P1{}, 0, src, n, v, hint, c, g, 0n, N, d, m, m, a3,
        w) = Arr.DPair{ninv, hwr0}
      +hres : {EV.EV.vget(EV.EV.view(W.wcp_go(f, 1, 0, src,
                   WC.dst(c, g, v), n, v, hint, c, g, (a3, w))),
                 W.wrescell(c, g)) == U32.inc(v) : U32} =
        WC.nw_fin(f, P1{}, 0, src, n, v, hint, c, g, 0n, N, d, m, m, hdm,
          hlay, hlt, hfit, hsrc30, hn30, hnN, hcur30, hdst30, hwt, hwc, hsq,
          hNwit, pdN, psN, hneed, U32.is_ge(U32.inc(0), n), {==}, a3, w, inv0)
      Equal.trans(Bool,
        U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(f, 1, 0, src,
          WC.dst(c, g, v), n, v, hint, c, g, (a3, w))),
          W.wrescell(c, g)), 0),
        U32.is_eq(U32.inc(v), 0), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
          EV.EV.vget(EV.EV.view(W.wcp_go(f, 1, 0, src, WC.dst(c, g, v), n, v,
              hint, c, g, (a3, w))), W.wrescell(c, g)),
          U32.inc(v), hres),
        WC.inc_ne_zero(v, hcur30)))

# ---------------------------------------------------------------------------
# The wrap branch finishes with a nonzero result
# ---------------------------------------------------------------------------
#
# `WC.wrap_p0/p2/p8` follow the wrap prefix to the retry at cursor 0 while
# keeping the result cell zero; these three steps prove that the retry, with
# the fuel `wcopy` passes, returns a nonzero result. The fuel `16 * n + 64` is
# written as four successors over `16 * n + 60`, so each phase consumes one and
# the copy retried at cursor 0 keeps `16 * n + 60 >= N + 3` steps.

# Phase 8 with enough fuel: the clear and the two cursor writes, then the copy
# retried at cursor 0. The result cell is outside the table and not a cursor
# cell, so the clear leaves its zero in place.
def WC.wrap_fin_p8(+X: Nat, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +N: Nat, +cur: U32, +d: Nat, +m: EV.EV.Tr,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwr0: {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pd0: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +hroom0: {A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))) == 0
              : U32},
    +hdst30z: {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool},
    +hcur30z: {U32.is_lt(0, 1073741824) == True{} : Bool},
    +hneed: {Nat.is_le(Nat.add(N, 3n), X) == True{} : Bool},
    +w4: U32,
    a4: Array<U32>, +ev4: {EV.EV.view(a4) == m : EV.EV.Tr}) ->
  WC.FZ(1n+(1n+X), 8, 0, src, 0, n, cur, hint, c, g, (a4, w4)):
  WC.tclear_use(
    d5 => WC.FZ(1n+X, 0, 0, src, 0, n, 0, hint, c, g,
      Array.get(U32, Array.set(U32, Array.set(U32, d5,
        W.wcurcell(c, g), 0), W.wwrapcell(c, g), U32.inc(w4)),
        W.wcurcell(c, g))),
    a4, c, g, m, ev4,
    c5 => ec5 => evc5 =>
      WTT.TW.set_use(
        d6 => WC.FZ(1n+X, 0, 0, src, 0, n, 0, hint, c, g,
          Array.get(U32, Array.set(U32, d6, W.wwrapcell(c, g),
            U32.inc(w4)), W.wcurcell(c, g))),
        c5, W.wcurcell(c, g), 0,
        WC.tclrv(U32.to_nat(G.tt_size(c)), m, G.off_tt(c, g)), evc5,
        c6 => ec6 => evc6 =>
          WTT.TW.set_use(
            d7 => WC.FZ(1n+X, 0, 0, src, 0, n, 0, hint, c, g,
              Array.get(U32, d7, W.wcurcell(c, g))),
            c6, W.wwrapcell(c, g), U32.inc(w4),
            EV.EV.vset(WC.tclrv(U32.to_nat(G.tt_size(c)), m,
              G.off_tt(c, g)), W.wcurcell(c, g), 0), evc6,
            c7 => ec7 => evc7 =>
              WC.nw_fin_p0(X, src, n, hint, c, g, N, 0, d,
                WC.cwv(m, c, g, w4),
                WC.cwv_depth(d, m, c, g, w4, hdm),
                hlay, hlt, hfit, hsrc30, hn30, hnN, hNpos, hcur30z,
                hdst30z, hwt,
                WC.cwv_cur(d, c, g, m, w4, hdm, hlay, hlt, hfit, hwt),
                Equal.trans(U32,
                  EV.EV.vget(WC.cwv(m, c, g, w4), W.wrescell(c, g)),
                  EV.EV.vget(m, W.wrescell(c, g)), 0,
                  WC.cwv_res(d, c, g, m, w4, hdm, hlay, hlt, hfit, hwt),
                  hwr0),
                hsq, pd0, psN, hNwit, hroom0, hneed, c7, evc7))))

# Phase 2 with enough fuel: read the wrap counter and hand over to phase 8.
def WC.wrap_fin_p2(+X: Nat, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +N: Nat, +cur: U32, +d: Nat, +m: EV.EV.Tr,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwr0: {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pd0: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +hroom0: {A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))) == 0
              : U32},
    +hdst30z: {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool},
    +hcur30z: {U32.is_lt(0, 1073741824) == True{} : Bool},
    +hneed: {Nat.is_le(Nat.add(N, 3n), X) == True{} : Bool},
    +w3: U32, a3: Array<U32>, +ev3: {EV.EV.view(a3) == m : EV.EV.Tr}) ->
  WC.FZ(1n+(1n+(1n+X)), 2, 0, src, 0, n, cur, hint, c, g, (a3, w3)):
  WTT.TW.read_use(
    q => WC.FZ(1n+(1n+X), 8, 0, src, 0, n, cur, hint, c, g, q),
    a3, W.wwrapcell(c, g), m, ev3,
    a4 => w4 => e4 => ev4 => ew4 =>
      WC.wrap_fin_p8(X, src, n, hint, c, g, N, cur, d, m, hdm, hlay, hlt,
        hfit, hsrc30, hn30, hnN, hNpos, hwt, hwr0, hsq, pd0, psN, hNwit,
        hroom0, hdst30z, hcur30z, hneed, w4, a4, ev4))

# Phase 0 on the wrap path with enough fuel: the arena is full, so the run
# takes the clear and the retry. The pair's value is the cursor.
def WC.wrap_fin_p0(+X: Nat, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +N: Nat, +v: U32, +d: Nat, +m: EV.EV.Tr,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwr0: {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pd0: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +hroom0: {A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))) == 0
              : U32},
    +hdst30z: {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool},
    +hcur30z: {U32.is_lt(0, 1073741824) == True{} : Bool},
    +hneed: {Nat.is_le(Nat.add(N, 3n), X) == True{} : Bool},
    +hroom1: {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 1
              : U32},
    a2: Array<U32>, +ev2: {EV.EV.view(a2) == m : EV.EV.Tr}) ->
  WC.FZ(1n+(1n+(1n+(1n+X))), 0, 0, src, 0, n, 0, hint, c, g, (a2, v)):
  +room : U32 = U32.sub(1, A.ge01(U32.add(U32.add(v, n), 1),
    U32.inc(G.wit_size(c))))
  +eroom : {room == 0 : U32} =
    Equal.trans(U32, room, U32.sub(1, 1), 0,
      Equal.cong(U32, U32, x => U32.sub(1, x),
        A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))), 1,
        hroom1), {==})
  +esel2 : {A.sel(room, 1, 2) == 2 : U32} =
    Equal.trans(U32, A.sel(room, 1, 2), A.sel(0, 1, 2), 2,
      Equal.cong(U32, U32, x => A.sel(x, 1, 2), room, 0, eroom),
      FA.FA.sel_false(1, 2))
  +eseld : {A.sel(room, U32.add(G.off_wit(c, g), v), 0) == 0 : U32} =
    Equal.trans(U32, A.sel(room, U32.add(G.off_wit(c, g), v), 0),
      A.sel(0, U32.add(G.off_wit(c, g), v), 0), 0,
      Equal.cong(U32, U32, x => A.sel(x, U32.add(G.off_wit(c, g), v), 0),
        room, 0, eroom),
      FA.FA.sel_false(U32.add(G.off_wit(c, g), v), 0))
  +eseli : {A.sel(room, src, 0) == 0 : U32} =
    Equal.trans(U32, A.sel(room, src, 0), A.sel(0, src, 0), 0,
      Equal.cong(U32, U32, x => A.sel(x, src, 0), room, 0, eroom),
      FA.FA.sel_false(src, 0))
  %Equal.sym(U32, A.sel(room, 1, 2), 2, esel2)
    : WC.FZ(1n+(1n+(1n+X)), _, 0, src,
        A.sel(room, U32.add(G.off_wit(c, g), v), 0), n, v, hint, c, g,
        Array.get(U32, a2, A.sel(room, src, 0)))
  %Equal.sym(U32, A.sel(room, U32.add(G.off_wit(c, g), v), 0), 0, eseld)
    : WC.FZ(1n+(1n+(1n+X)), 2, 0, src, _, n, v, hint, c, g,
        Array.get(U32, a2, A.sel(room, src, 0)))
  %Equal.sym(U32, A.sel(room, src, 0), 0, eseli)
    : WC.FZ(1n+(1n+(1n+X)), 2, 0, src, 0, n, v, hint, c, g,
        Array.get(U32, a2, _))
  WTT.TW.read_use(
    q => WC.FZ(1n+(1n+(1n+X)), 2, 0, src, 0, n, v, hint, c, g, q),
    a2, 0, m, ev2,
    a3 => w3 => e3 => ev3 => ew3 =>
      WC.wrap_fin_p2(X, src, n, hint, c, g, N, v, d, m, hdm, hlay, hlt, hfit,
        hsrc30, hn30, hnN, hNpos, hwt, hwr0, hsq, pd0, psN, hNwit, hroom0,
        hdst30z, hcur30z, hneed, w3, a3, ev3))

# ---------------------------------------------------------------------------
# The fuel `wcopy` passes, and the top-level nonzero result
# ---------------------------------------------------------------------------
#
# `wcopy` runs with `16 * n + 64` steps. Rewritten as four successors over
# `16 * n + 60`, each phase consumes exactly one, so the retry at cursor 0
# starts its phase 0 with `16 * n + 60` and its copy loop with `16 * n + 59`.
# The bounds below are stated on those shapes, so the fuel patterns of the run
# are constructor terms and every phase reduces.

def WC.le_mul16(N: Nat) -> {Nat.is_le(N, Nat.mul(N, 16n)) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n++p:
      +ih : {Nat.is_le(p, Nat.mul(p, 16n)) == True{} : Bool} = WC.le_mul16(p)
      +h1 : {Nat.is_le(Nat.add(1n, p), Nat.add(1n, Nat.mul(p, 16n)))
             == True{} : Bool} =
        NatProof.Nat.is_le_succ(p, Nat.mul(p, 16n), ih)
      +h2a : {Nat.is_le(Nat.add(1n, Nat.mul(p, 16n)),
                        Nat.add(15n, Nat.add(1n, Nat.mul(p, 16n))))
              == True{} : Bool} =
        NatProof.Nat.is_le_add_self_l(15n, Nat.add(1n, Nat.mul(p, 16n)))
      +eassoc : {Nat.add(15n, Nat.add(1n, Nat.mul(p, 16n)))
                 == Nat.add(16n, Nat.mul(p, 16n)) : Nat} =
        Equal.sym(Nat, Nat.add(16n, Nat.mul(p, 16n)),
          Nat.add(15n, Nat.add(1n, Nat.mul(p, 16n))),
          NatProof.NatPrf.add_assoc(15n, 1n, Nat.mul(p, 16n)))
      +h2 : {Nat.is_le(Nat.add(1n, Nat.mul(p, 16n)),
                       Nat.add(16n, Nat.mul(p, 16n))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(1n, Nat.mul(p, 16n)),
          Nat.add(15n, Nat.add(1n, Nat.mul(p, 16n))),
          Nat.add(16n, Nat.mul(p, 16n)), eassoc, h2a)
      +e : {Nat.mul(1n+p, 16n) == Nat.add(16n, Nat.mul(p, 16n)) : Nat} =
        FT.FT.nat_mul_succ(p, 16n)
      NatProof.Nat.is_le_eq_r(Nat.add(1n, p),
        Nat.add(16n, Nat.mul(p, 16n)), Nat.mul(1n+p, 16n),
        Equal.sym(Nat, Nat.mul(1n+p, 16n),
          Nat.add(16n, Nat.mul(p, 16n)), e),
        NatProof.Nat.is_le_trans(Nat.add(1n, p),
          Nat.add(1n, Nat.mul(p, 16n)),
          Nat.add(16n, Nat.mul(p, 16n)), h1, h2))

def WC.fuel_base(+N: Nat) ->
  {Nat.is_le(Nat.add(N, 3n), Nat.add(Nat.mul(N, 16n), 60n)) == True{} : Bool}:
  +h16 : {Nat.is_le(N, Nat.mul(N, 16n)) == True{} : Bool} = WC.le_mul16(N)
  +h1 : {Nat.is_le(Nat.add(N, 3n), Nat.add(Nat.mul(N, 16n), 3n)) == True{}
         : Bool} =
    NatProof.Nat.is_le_add_r(N, Nat.mul(N, 16n), 3n, h16)
  +h2 : {Nat.is_le(Nat.add(Nat.mul(N, 16n), 3n),
                   Nat.add(Nat.mul(N, 16n), 60n)) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(3n, 60n, Nat.mul(N, 16n), {==})
  NatProof.Nat.is_le_trans(Nat.add(N, 3n), Nat.add(Nat.mul(N, 16n), 3n),
    Nat.add(Nat.mul(N, 16n), 60n), h1, h2)

def WC.fuel_wrap(+n: U32, +N: Nat, +hnN: {U32.to_nat(n) == N : Nat}) ->
  {Nat.is_le(Nat.add(N, 3n), Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n))
   == True{} : Bool}:
  +h : {Nat.is_le(Nat.add(N, 3n), Nat.add(Nat.mul(N, 16n), 60n)) == True{}
        : Bool} =
    WC.fuel_base(N)
  +e : {Nat.mul(N, 16n) == Nat.mul(U32.to_nat(n), 16n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(z, 16n), N, U32.to_nat(n),
      Equal.sym(Nat, U32.to_nat(n), N, hnN))
  Equal.trans(Bool,
    Nat.is_le(Nat.add(N, 3n), Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)),
    Nat.is_le(Nat.add(N, 3n), Nat.add(Nat.mul(N, 16n), 60n)), True{},
    Equal.sym(Bool,
      Nat.is_le(Nat.add(N, 3n), Nat.add(Nat.mul(N, 16n), 60n)),
      Nat.is_le(Nat.add(N, 3n), Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)),
      Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(N, 3n), Nat.add(z, 60n)),
        Nat.mul(N, 16n), Nat.mul(U32.to_nat(n), 16n), e)),
    h)

def WC.fuel_nw(+n: U32, +N: Nat, +hnN: {U32.to_nat(n) == N : Nat}) ->
  {Nat.is_le(Nat.add(N, 3n),
     Nat.add(1n, Nat.add(1n, Nat.add(1n,
       Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n))))) == True{} : Bool}:
  +M : Nat = Nat.mul(U32.to_nat(n), 16n)
  +h : {Nat.is_le(Nat.add(N, 3n), Nat.add(M, 60n)) == True{} : Bool} =
    WC.fuel_wrap(n, N, hnN)
  +h1 : {Nat.is_le(Nat.add(M, 60n), Nat.add(1n, Nat.add(M, 60n)))
         == True{} : Bool} =
    NatProof.Nat.is_le_add_self_l(1n, Nat.add(M, 60n))
  +h2 : {Nat.is_le(Nat.add(1n, Nat.add(M, 60n)),
                   Nat.add(1n, Nat.add(1n, Nat.add(M, 60n))))
         == True{} : Bool} =
    NatProof.Nat.is_le_add_self_l(1n, Nat.add(1n, Nat.add(M, 60n)))
  +h3 : {Nat.is_le(Nat.add(1n, Nat.add(1n, Nat.add(M, 60n))),
                   Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(M, 60n)))))
         == True{} : Bool} =
    NatProof.Nat.is_le_add_self_l(1n,
      Nat.add(1n, Nat.add(1n, Nat.add(M, 60n))))
  NatProof.Nat.is_le_trans(Nat.add(N, 3n), Nat.add(M, 60n),
    Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(M, 60n)))), h,
    NatProof.Nat.is_le_trans(Nat.add(M, 60n), Nat.add(1n, Nat.add(M, 60n)),
      Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(M, 60n)))), h1,
      NatProof.Nat.is_le_trans(Nat.add(1n, Nat.add(M, 60n)),
        Nat.add(1n, Nat.add(1n, Nat.add(M, 60n))),
        Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(M, 60n)))), h2, h3)))

# `16 * n + 64` as four successors over `16 * n + 60`.
def WC.fuel_eq(+n: U32) ->
  {Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n)
   == Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(1n,
        Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n))))) : Nat}:
  +X : Nat = Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)
  +e0 : {Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n) == Nat.add(X, 4n) : Nat} =
    Equal.sym(Nat, Nat.add(X, 4n), Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n),
      NatProof.NatPrf.add_assoc(Nat.mul(U32.to_nat(n), 16n), 60n, 4n))
  +e1 : {Nat.add(X, 4n) == Nat.add(1n, Nat.add(X, 3n)) : Nat} =
    NatProof.NatPrf.add_succ(X, 3n)
  +e2 : {Nat.add(X, 3n) == Nat.add(1n, Nat.add(X, 2n)) : Nat} =
    NatProof.NatPrf.add_succ(X, 2n)
  +e3 : {Nat.add(X, 2n) == Nat.add(1n, Nat.add(X, 1n)) : Nat} =
    NatProof.NatPrf.add_succ(X, 1n)
  +e4 : {Nat.add(X, 1n) == Nat.add(1n, X) : Nat} =
    Equal.trans(Nat, Nat.add(X, 1n), Nat.add(1n, Nat.add(X, 0n)),
      Nat.add(1n, X), NatProof.NatPrf.add_succ(X, 0n),
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(X, 0n), X,
        NatProof.NatPrf.add_zero(X)))
  Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), Nat.add(X, 4n),
    Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(1n, X)))),
    e0,
    Equal.trans(Nat, Nat.add(X, 4n), Nat.add(1n, Nat.add(X, 3n)),
      Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(1n, X)))),
      e1,
      Equal.trans(Nat, Nat.add(1n, Nat.add(X, 3n)),
        Nat.add(1n, Nat.add(1n, Nat.add(X, 2n))),
        Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(1n, X)))),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(X, 3n),
          Nat.add(1n, Nat.add(X, 2n)), e2),
        Equal.trans(Nat, Nat.add(1n, Nat.add(1n, Nat.add(X, 2n))),
          Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(X, 1n)))),
          Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(1n, X)))),
          Equal.cong(Nat, Nat, z => Nat.add(1n, Nat.add(1n, z)),
            Nat.add(X, 2n), Nat.add(1n, Nat.add(X, 1n)), e3),
          Equal.cong(Nat, Nat, z => Nat.add(1n, Nat.add(1n, Nat.add(1n, z))),
            Nat.add(X, 1n), Nat.add(1n, X), e4)))))

# `a <= X` also holds three successors later: the retry at cursor 0 starts its
# phase 0 with `16 * n + 60` steps, three more than `N + 3` may need.
def WC.le_deep(+a: Nat, +X: Nat,
    +h: {Nat.is_le(a, X) == True{} : Bool}) ->
  {Nat.is_le(a, Nat.add(1n, Nat.add(1n, Nat.add(1n, X)))) == True{} : Bool}:
  +hx1 : {Nat.is_le(X, Nat.add(1n, X)) == True{} : Bool} =
    NatProof.Nat.is_le_add_self_l(1n, X)
  +hx2 : {Nat.is_le(Nat.add(1n, X), Nat.add(1n, Nat.add(1n, X)))
          == True{} : Bool} =
    NatProof.Nat.is_le_add_self_l(1n, Nat.add(1n, X))
  +hx3 : {Nat.is_le(Nat.add(1n, Nat.add(1n, X)),
                    Nat.add(1n, Nat.add(1n, Nat.add(1n, X))))
          == True{} : Bool} =
    NatProof.Nat.is_le_add_self_l(1n, Nat.add(1n, Nat.add(1n, X)))
  +hx : {Nat.is_le(X, Nat.add(1n, Nat.add(1n, Nat.add(1n, X))))
         == True{} : Bool} =
    NatProof.Nat.is_le_trans(X, Nat.add(1n, X),
      Nat.add(1n, Nat.add(1n, Nat.add(1n, X))), hx1,
      NatProof.Nat.is_le_trans(Nat.add(1n, X), Nat.add(1n, Nat.add(1n, X)),
        Nat.add(1n, Nat.add(1n, Nat.add(1n, X))), hx2, hx3))
  NatProof.Nat.is_le_trans(a, X, Nat.add(1n, Nat.add(1n, Nat.add(1n, X))),
    h, hx)

# Both branches of `wcopy` finish with enough fuel: the no-wrap copy from the
# pair in hand, the wrap branch through the clear and the retry at cursor 0.
def WC.wcopy_fin_b(a: Array<U32>, a0: Array<U32>, +d: Nat,
    +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32, +N: Nat, +cur: U32,
    a2: Array<U32>, +v: U32, +evc: {v == cur : U32},
    +eset: {a0 == Array.set(U32, a, W.wrescell(c, g), 0) : Array<U32>},
    +ep: {(a2, v) == Array.get(U32, a0, W.wcurcell(c, g))
          : Array<U32> & U32},
    +ecall: {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0,
                  src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>},
    +m0: EV.EV.Tr, +hdm0: EV.EV.TDepth(d, m0),
    +ev0: {EV.EV.view(a0) == m0 : EV.EV.Tr},
    +ev2a: {EV.EV.view(a2) == m0 : EV.EV.Tr},
    +hwr0: {EV.EV.vget(m0, W.wrescell(c, g)) == 0 : U32},
    +hwc0: {EV.EV.vget(m0, W.wcurcell(c, g)) == v : U32},
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    b: Bool,
    +eb: {b == U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
          : Bool}) ->
  {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(
      Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0, src, 0, n, 0, hint,
      c, g, (a2, v))), W.wrescell(c, g)), 0) == False{} : Bool}:
  match b:
    case True{}:
      +X : Nat = Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)
      %Equal.sym(Nat, Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n),
          Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(1n, X)))),
          WC.fuel_eq(n))
        : {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(_, 0, 0, src, 0, n, 0,
            hint, c, g, (a2, v))), W.wrescell(c, g)), 0) == False{} : Bool}
      +hla : {U32.is_lt(U32.add(U32.add(v, n), 1), 2147483648) == True{}
             : Bool} =
        WC.sum_inc_lt31(v, n, hcur30, hn30)
      +hlb : {U32.is_lt(U32.inc(G.wit_size(c)), 2147483648) == True{}
             : Bool} =
        WC.inc_lt31(G.wit_size(c), GL.GL.wit_size_lt(c, g, hlay))
      +hroom0 : {A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))) == 0
                 : U32} =
        WC.room0(c, g, n, N, hlay, hn30, hnN, hNwit)
      +hgeT : {U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
               == True{} : Bool} =
        Equal.sym(Bool, True{}, U32.is_ge(U32.add(U32.add(v, n), 1),
          U32.inc(G.wit_size(c))), eb)
      +hroom1 : {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 1
                 : U32} =
        WC.room_of_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)), hla,
          hlb, hgeT)
      +pdw : Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                      FT.FT.pow2(d)) == True{} : Bool},
             {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool}> =
        WC.pd_wrap(d, c, g, N, hlay, hfit, hNwit)
      +hdst30z : {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool} =
        WC.dst0_lt30(c, g, hlay, hwt, htot30)
      +hcur30z : {U32.is_lt(0, 1073741824) == True{} : Bool} = {==}
      +hneed : {Nat.is_le(Nat.add(N, 3n), X) == True{} : Bool} =
        WC.fuel_wrap(n, N, hnN)
      WC.wrap_fin_p0(X, src, n, hint, c, g, N, v, d, m0, hdm0, hlay, hlt,
        hfit, hsrc30, hn30, hnN, hNpos, hwt, hwr0, hsq, pdw, psN, hNwit,
        hroom0, hdst30z, hcur30z, hneed, hroom1, a2, ev2a)
    case False{}:
      +X : Nat = Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)
      %Equal.sym(Nat, Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n),
          Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(1n, X)))),
          WC.fuel_eq(n))
        : {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(_, 0, 0, src, 0, n, 0,
            hint, c, g, (a2, v))), W.wrescell(c, g)), 0) == False{} : Bool}
      +hla : {U32.is_lt(U32.add(U32.add(v, n), 1), 2147483648) == True{}
             : Bool} =
        WC.sum_inc_lt31(v, n, hcur30, hn30)
      +hlb : {U32.is_lt(U32.inc(G.wit_size(c)), 2147483648) == True{}
             : Bool} =
        WC.inc_lt31(G.wit_size(c), GL.GL.wit_size_lt(c, g, hlay))
      +hgeF : {U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
               == False{} : Bool} =
        Equal.sym(Bool, False{}, U32.is_ge(U32.add(U32.add(v, n), 1),
          U32.inc(G.wit_size(c))), eb)
      +hroomv : {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 0
                 : U32} =
        WC.room_of_notge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)),
          hla, hlb, hgeF)
      +hnat : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(v), N), 1n),
                         U32.to_nat(G.wit_size(c))) == True{} : Bool} =
        WC.room_nat(c, g, v, n, N, hlay, hn30, hnN, hcur30, hroomv)
      +pdn : Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                      FT.FT.pow2(d)) == True{} : Bool},
             {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool}> =
        WC.pd_nowrap(d, c, g, v, N, hlay, hfit, hcur30, hnat)
      +hdst30n : {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool} =
        WC.dst_fit_lt30(c, g, v, N, hlay, hNpos, hcur30, htot30, hnat)
      +hneed : {Nat.is_le(Nat.add(N, 3n),
                          Nat.add(1n, Nat.add(1n, Nat.add(1n, X))))
                == True{} : Bool} =
        WC.le_deep(Nat.add(N, 3n), X, WC.fuel_wrap(n, N, hnN))
      WC.nw_fin_p0_pair(1n+(1n+(1n+X)), src, n, hint, c, g, N, v, d, m0,
        hdm0, hlay, hlt, hfit, hsrc30, hn30, hnN, hNpos, hcur30, hdst30n,
        hwt, hwc0, hwr0, hsq, pdn, psN, hNwit, hroomv, hneed, a2, ev2a)

# The soundness of `W.wcopy` with the fuel it passes: the result cell is never
# zero, so the copied cells are always named.
def WC.wcopy_nonzero(a: Array<U32>, a0: Array<U32>, +d: Nat,
    +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32, +N: Nat, +cur: U32,
    a2: Array<U32>, +v: U32, +evc: {v == cur : U32},
    +eset: {a0 == Array.set(U32, a, W.wrescell(c, g), 0) : Array<U32>},
    +ep: {(a2, v) == Array.get(U32, a0, W.wcurcell(c, g))
          : Array<U32> & U32},
    +ecall: {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0,
                  src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>},
    +m0: EV.EV.Tr, +hdm0: EV.EV.TDepth(d, m0),
    +ev0: {EV.EV.view(a0) == m0 : EV.EV.Tr},
    +ev2a: {EV.EV.view(a2) == m0 : EV.EV.Tr},
    +hwr0: {EV.EV.vget(m0, W.wrescell(c, g)) == 0 : U32},
    +hwc0: {EV.EV.vget(m0, W.wcurcell(c, g)) == v : U32},
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool}) ->
  {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
     W.wrescell(c, g)), 0) == False{} : Bool}:
  +F : Nat = Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n)
  Equal.trans(Bool,
    U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
      W.wrescell(c, g)), 0),
    U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c,
        g, (a2, v))), W.wrescell(c, g)), 0),
    False{},
    Equal.cong(Array<U32>, Bool,
      z => U32.is_eq(EV.EV.vget(EV.EV.view(z), W.wrescell(c, g)), 0),
      W.wcopy(a, src, n, hint, c, g),
      W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, (a2, v)), ecall),
    WC.wcopy_fin_b(a, a0, d, src, n, hint, c, g, N, cur, a2, v, evc, eset,
      ep, ecall, m0, hdm0, ev0, ev2a, hwr0, hwc0, hlay, hlt, hfit, htot30,
      hsrc30, hn30, hnN, hNpos, hcur30, hwt, hsq, hst, psN, hNwit,
      U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))), {==}))
# ---------------------------------------------------------------------------
# The posts without the nonzero-result guard
# ---------------------------------------------------------------------------
#
# `WC.wcopy_nonzero` discharges the guard every post of `WC.wcopy_post` starts
# with, so the posts can also be stated on their own.

def WC.P1u(-r: Array<U32>, +m0: EV.EV.Tr, +src: U32, +hint: U32, +n: U32,
    +c: U32, +g: U32, +N: Nat) -> Type:
  (@j: Nat -> {Nat.is_lt(j, N) == True{} : Bool} ->
    {EV.EV.vget(EV.EV.view(r),
       U32.add(U32.add(G.off_wit(c, g),
          U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)),
         U32.from_nat(j)))
      == EV.EV.vget(m0, U32.add(src, U32.from_nat(j))) : U32})
  & {EV.EV.vget(EV.EV.view(r),
       U32.add(U32.add(G.off_wit(c, g),
          U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1)), n))
      == hint : U32}
  & {Nat.is_le(Nat.add(Nat.add(U32.to_nat(U32.add(G.off_wit(c, g),
              U32.sub(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1))), N),
              1n),
              Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c))))
      == True{} : Bool}
  & {EV.EV.vget(EV.EV.view(r), W.wcurcell(c, g))
      == U32.add(U32.add(U32.sub(
           EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 1), n), 1) : U32}

def WC.P2u(-r: Array<U32>, +m0: EV.EV.Tr, +c: U32, +g: U32, +d: Nat) -> Type:
  (@x: U32 ->
    {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_tt(c, g))),
             Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
               U32.to_nat(G.tt_size(c))), U32.to_nat(x))) == True{} : Bool} ->
    {Nat.is_lt(U32.to_nat(x), FT.FT.pow2(d)) == True{} : Bool} ->
    {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(G.off_wit(c, g))),
             Nat.is_le(U32.to_nat(G.total_size(c, g)),
               U32.to_nat(x))) == True{} : Bool} ->
    {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool} ->
    {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool} ->
    {U32.is_eq(x, W.wwrapcell(c, g)) == False{} : Bool} ->
    {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m0, x) : U32})

def WC.P3u(+b: Bool, -r: Array<U32>, +m0: EV.EV.Tr, +c: U32, +g: U32,
    +v: U32) -> Type:
  match b:
    case False{}:
      (@x: U32 ->
        {Nat.is_lt(U32.to_nat(x), U32.to_nat(WC.dst(c, g, v))) == True{}
         : Bool} ->
        {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool} ->
        {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool} ->
        {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m0, x) : U32})
    case True{}:
      (@y: U32 ->
        {Nat.is_le(U32.to_nat(G.off_tt(c, g)), U32.to_nat(y)) == True{}
         : Bool} ->
        {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(G.off_tt(c, g)),
                                           U32.to_nat(G.tt_size(c)))) == True{}
         : Bool} ->
        {EV.EV.vget(EV.EV.view(r), y) == 0 : U32})

# ---------------------------------------------------------------------------
# The posts without the nonzero-result guard
# ---------------------------------------------------------------------------

# The result-cell fact for `W.wcopy` from the fact for the run it makes.
def WC.fz_wcopy(-a: Array<U32>, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, -a2: Array<U32>, +v: U32,
    +ecall: {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0,
                  src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>},
    fz: WC.FZ(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0, src, 0, n, 0,
      hint, c, g, (a2, v))) ->
  {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
     W.wrescell(c, g)), 0) == False{} : Bool}:
  Equal.trans(Bool,
    U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
      W.wrescell(c, g)), 0),
    U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(
        Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0, src, 0, n, 0, hint,
        c, g, (a2, v))), W.wrescell(c, g)), 0),
    False{},
    Equal.cong(Array<U32>, Bool,
      z => U32.is_eq(EV.EV.vget(EV.EV.view(z), W.wrescell(c, g)), 0),
      W.wcopy(a, src, n, hint, c, g),
      W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0, src, 0, n, 0,
        hint, c, g, (a2, v)), ecall),
    fz)

# The same fact, at the pair the run starts from.
def WC.fz_pair(+src: U32, +n: U32, +hint: U32, +c: U32, +g: U32,
    -a2: Array<U32>, +v: U32, -a0: Array<U32>,
    +ep: {(a2, v) == Array.get(U32, a0, W.wcurcell(c, g)) : Array<U32> & U32},
    fz: WC.FZ(1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))),
      0, 0, src, 0, n, 0, hint, c, g, Array.get(U32, a0, W.wcurcell(c, g)))) ->
  WC.FZ(1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))), 0, 0,
    src, 0, n, 0, hint, c, g, (a2, v)):
  Equal.trans(Bool,
    U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(
        1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))), 0, 0,
        src, 0, n, 0, hint, c, g, (a2, v))), W.wrescell(c, g)), 0),
    U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(
        1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))), 0, 0,
        src, 0, n, 0, hint, c, g, Array.get(U32, a0, W.wcurcell(c, g)))),
      W.wrescell(c, g)), 0),
    False{},
    Equal.cong(Array<U32> & U32, Bool,
      z => U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(
          1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))), 0, 0,
          src, 0, n, 0, hint, c, g, z)), W.wrescell(c, g)), 0),
      (a2, v), Array.get(U32, a0, W.wcurcell(c, g)), ep),
    fz)

# The same fact at the fuel `wcopy` passes, from the four-successor form.
def WC.fz_fuel(+src: U32, +n: U32, +hint: U32, +c: U32, +g: U32,
    -a2: Array<U32>, +v: U32,
    fz: WC.FZ(1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))),
      0, 0, src, 0, n, 0, hint, c, g, (a2, v))) ->
  WC.FZ(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0, src, 0, n, 0, hint,
    c, g, (a2, v)):
  Equal.trans(Bool,
    U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(
        Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0, src, 0, n, 0, hint,
        c, g, (a2, v))), W.wrescell(c, g)), 0),
    U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(
        1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))), 0, 0,
        src, 0, n, 0, hint, c, g, (a2, v))), W.wrescell(c, g)), 0),
    False{},
    Equal.cong(Nat, Bool,
      z => U32.is_eq(EV.EV.vget(EV.EV.view(W.wcp_go(z, 0, 0, src, 0, n, 0,
          hint, c, g, (a2, v))), W.wrescell(c, g)), 0),
      Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n),
      1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))),
      WC.fuel_eq(n)),
    fz)

# Phase 0 on the wrap path from the array the copy is handed: read the cursor,
# then clear, retry and finish at cursor 0.
def WC.wrap_fin_p0_a0(+X: Nat, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +N: Nat, +v: U32, +d: Nat, +m: EV.EV.Tr,
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hwr0: {EV.EV.vget(m, W.wrescell(c, g)) == 0 : U32},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +pd0: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                    FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +hroom0: {A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))) == 0
              : U32},
    +hdst30z: {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool},
    +hcur30z: {U32.is_lt(0, 1073741824) == True{} : Bool},
    +hneed: {Nat.is_le(Nat.add(N, 3n), X) == True{} : Bool},
    +hwc0: {EV.EV.vget(m, W.wcurcell(c, g)) == v : U32},
    +hroom1: {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 1
              : U32},
    a0: Array<U32>, +ev0: {EV.EV.view(a0) == m : EV.EV.Tr}) ->
  WC.FZ(1n+(1n+(1n+(1n+X))), 0, 0, src, 0, n, 0, hint, c, g,
    Array.get(U32, a0, W.wcurcell(c, g))):
  WTT.TW.read_use(
    q => WC.FZ(1n+(1n+(1n+(1n+X))), 0, 0, src, 0, n, 0, hint, c, g, q),
    a0, W.wcurcell(c, g), m, ev0,
    a3 => +w => e3 => ev3 => ew3 =>
      +ewv : {w == v : U32} =
        Equal.trans(U32, w, EV.EV.vget(m, W.wcurcell(c, g)), v, ew3, hwc0)
      +hroom1w : {A.ge01(U32.add(U32.add(w, n), 1), U32.inc(G.wit_size(c))) == 1
                 : U32} =
        Equal.trans(U32,
          A.ge01(U32.add(U32.add(w, n), 1), U32.inc(G.wit_size(c))),
          A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))), 1,
          Equal.cong(U32, U32,
            z => A.ge01(U32.add(U32.add(z, n), 1), U32.inc(G.wit_size(c))),
            w, v, ewv),
          hroom1)
      WC.wrap_fin_p0(X, src, n, hint, c, g, N, w, d, m, hdm, hlay, hlt, hfit,
        hsrc30, hn30, hnN, hNpos, hwt, hwr0, hsq, pd0, psN, hNwit, hroom0,
        hdst30z, hcur30z, hneed, hroom1w, a3, ev3))

# The run of `W.wcopy` from the pair the copy starts with, at the fuel it
# passes.
def WC.run_of_pair(a: Array<U32>, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, -a2: Array<U32>, +v: U32,
    +ecall: {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0,
                  src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>},
    +m0: EV.EV.Tr,
    s: Sigma<&1, &1, Array<U32>, r =>
      {r == W.wcp_go(Nat.add(1n, Nat.add(Nat.mul(U32.to_nat(n), 16n), 63n)),
             0, 0, src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>}
      & WC.Sound<EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
          {EV.EV.view(r) == WC.nwv(m0, src, c, g, n, hint, v) : EV.EV.Tr}>>) ->
  WC.Run(a, src, n, hint, c, g, m0, v):
  (r, facts) = s
  (er0, sound) = facts
  +F : Nat = Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n)
  +er1 : {r == W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, (a2, v))
          : Array<U32>} =
    Equal.trans(Array<U32>, r,
      W.wcp_go(Nat.add(1n, Nat.add(Nat.mul(U32.to_nat(n), 16n), 63n)), 0, 0,
        src, 0, n, 0, hint, c, g, (a2, v)),
      W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, (a2, v)),
      er0,
      Equal.cong(Nat, Array<U32>,
        z => W.wcp_go(z, 0, 0, src, 0, n, 0, hint, c, g, (a2, v)),
        Nat.add(1n, Nat.add(Nat.mul(U32.to_nat(n), 16n), 63n)), F,
        Equal.sym(Nat, F,
          Nat.add(1n, Nat.add(Nat.mul(U32.to_nat(n), 16n), 63n)),
          WC.fuel_succ(U32.to_nat(n)))))
  +er : {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>} =
    Equal.trans(Array<U32>, r,
      W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, (a2, v)),
      W.wcopy(a, src, n, hint, c, g), er1,
      Equal.sym(Array<U32>, W.wcopy(a, src, n, hint, c, g),
        W.wcp_go(F, 0, 0, src, 0, n, 0, hint, c, g, (a2, v)), ecall))
  (r, (er, sound))

# The guarded posts of either branch with the guard discharged.
def WC.posts2_apply(+b: Bool, +d: Nat, +src: U32, +n: U32, +hint: U32,
    +c: U32, +g: U32, +N: Nat, +m0: EV.EV.Tr, +v: U32, -a: Array<U32>,
    s: Sigma<&1, &1, Array<U32>, r =>
      {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>}
      & WC.P1(r, m0, src, hint, n, c, g, N) & WC.P2(r, m0, c, g, d)
      & WC.P3(b, r, m0, c, g, v)>,
    +hz: {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
                    W.wrescell(c, g)), 0) == False{} : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>}
    & WC.P1u(r, m0, src, hint, n, c, g, N) & WC.P2u(r, m0, c, g, d)
    & WC.P3u(b, r, m0, c, g, v)>:
  match b:
    case True{}:
      (r, facts) = s
      (+er, posts) = facts
      (p1, rest) = posts
      (p2, p3) = rest
      +hnz : {U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0)
              == False{} : Bool} =
        Equal.trans(Bool,
          U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0),
          U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
            W.wrescell(c, g)), 0),
          False{},
          Equal.cong(Array<U32>, Bool,
            z => U32.is_eq(EV.EV.vget(EV.EV.view(z), W.wrescell(c, g)), 0),
            r, W.wcopy(a, src, n, hint, c, g), er),
          hz)
      (r, (er, (p1(hnz), (p2(hnz), p3(hnz)))))
    case False{}:
      (r, facts) = s
      (+er, posts) = facts
      (p1, rest) = posts
      (p2, p3) = rest
      +hnz : {U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0)
              == False{} : Bool} =
        Equal.trans(Bool,
          U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0),
          U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
            W.wrescell(c, g)), 0),
          False{},
          Equal.cong(Array<U32>, Bool,
            z => U32.is_eq(EV.EV.vget(EV.EV.view(z), W.wrescell(c, g)), 0),
            r, W.wcopy(a, src, n, hint, c, g), er),
          hz)
      (r, (er, (p1(hnz), (p2(hnz), p3(hnz)))))

# The soundness of `W.wcopy` with the guard discharged: the run analysis reads
# the array the copy starts from, the fuel analysis the array before the result
# cell is cleared, so each array is consumed once.
def WC.wcopy_post2_split(+b: Bool, +d: Nat,
    +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32, +N: Nat, +cur: U32,
    a: Array<U32>, a0: Array<U32>, a2: Array<U32>, +v: U32,
    +evc: {v == cur : U32},
    +eset: {a0 == Array.set(U32, a, W.wrescell(c, g), 0) : Array<U32>},
    +ep: {(a2, v) == Array.get(U32, a0, W.wcurcell(c, g))
          : Array<U32> & U32},
    +ecall: {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0,
                  src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>},
    +m0: EV.EV.Tr, +hdm0: EV.EV.TDepth(d, m0),
    +ev0: {EV.EV.view(a0) == m0 : EV.EV.Tr},
    +ev2a: {EV.EV.view(a2) == m0 : EV.EV.Tr},
    +hwr0: {EV.EV.vget(m0, W.wrescell(c, g)) == 0 : U32},
    +hwc0: {EV.EV.vget(m0, W.wcurcell(c, g)) == v : U32},
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +eb: {b == U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
          : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>}
    & WC.P1u(r, m0, src, hint, n, c, g, N) & WC.P2u(r, m0, c, g, d)
    & WC.P3u(b, r, m0, c, g, v)>:
  match b:
    case True{}:
      +hla : {U32.is_lt(U32.add(U32.add(v, n), 1), 2147483648) == True{}
             : Bool} =
        WC.sum_inc_lt31(v, n, hcur30, hn30)
      +hlb : {U32.is_lt(U32.inc(G.wit_size(c)), 2147483648) == True{}
             : Bool} =
        WC.inc_lt31(G.wit_size(c), GL.GL.wit_size_lt(c, g, hlay))
      +hroom0 : {A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))) == 0
                 : U32} =
        WC.room0(c, g, n, N, hlay, hn30, hnN, hNwit)
      +hgeT : {U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
               == True{} : Bool} =
        Equal.sym(Bool, True{}, U32.is_ge(U32.add(U32.add(v, n), 1),
          U32.inc(G.wit_size(c))), eb)
      +hroom1 : {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 1
                 : U32} =
        WC.room_of_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)), hla,
          hlb, hgeT)
      +pdw : Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                      FT.FT.pow2(d)) == True{} : Bool},
             {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool}> =
        WC.pd_wrap(d, c, g, N, hlay, hfit, hNwit)
      +hdst30z : {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool} =
        WC.dst0_lt30(c, g, hlay, hwt, htot30)
      +hcur30z : {U32.is_lt(0, 1073741824) == True{} : Bool} = {==}
      +hneed : {Nat.is_le(Nat.add(N, 3n),
                          Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n))
                == True{} : Bool} =
        WC.fuel_wrap(n, N, hnN)
      +hsw : {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g)))
              == True{} : Bool} =
        WC.src_lt_offwit(c, g, src, N, hlay, hNpos, hsq)
      epz : WC.FZ(1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))),
                 0, 0, src, 0, n, 0, hint, c, g,
                 Array.get(U32, a0, W.wcurcell(c, g))) =
        WC.wrap_fin_p0_a0(Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n), src, n,
          hint, c, g, N, v, d, m0, hdm0, hlay, hlt, hfit, hsrc30, hn30, hnN,
          hNpos, hwt, hwr0, hsq, pdw, psN, hNwit, hroom0, hdst30z, hcur30z,
          hneed, hwc0, hroom1, a0, ev0)
      fpz : WC.FZ(1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))),
                 0, 0, src, 0, n, 0, hint, c, g, (a2, v)) =
        WC.fz_pair(src, n, hint, c, g, a2, v, a0, ep, epz)
      fzf : WC.FZ(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0, src, 0, n,
                 0, hint, c, g, (a2, v)) =
        WC.fz_fuel(src, n, hint, c, g, a2, v, fpz)
      hz : {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
                      W.wrescell(c, g)), 0) == False{} : Bool} =
        WC.fz_wcopy(a, src, n, hint, c, g, a2, v, ecall, fzf)
      WC.posts2_apply(True{}, d, src, n, hint, c, g, N, m0, v, a,
        WC.finish_true(a, d, src, n, hint, c, g, N, cur, v, m0,
          WC.wcopy_wrap_rebind(a, a0, src, n, hint, c, g, a2, v, ep, ecall,
            m0,
            WC.wrap_p0(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), src, n,
              hint, c, g, N, v, d, m0, hdm0, hlay, hlt, hfit, htot30, hsrc30,
              hn30, hnN, hNpos, hwt, hwr0, hsq, pdw, psN, hroom0, hdst30z,
              hcur30z, hroom1, a2, ev2a)),
          hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hnN, hwt, hsw, hsq,
          hst, psN, hNwit, pdw, hdst30z, hcur30z),
        hz)
    case False{}:
      +hla : {U32.is_lt(U32.add(U32.add(v, n), 1), 2147483648) == True{}
             : Bool} =
        WC.sum_inc_lt31(v, n, hcur30, hn30)
      +hlb : {U32.is_lt(U32.inc(G.wit_size(c)), 2147483648) == True{}
             : Bool} =
        WC.inc_lt31(G.wit_size(c), GL.GL.wit_size_lt(c, g, hlay))
      +hgeF : {U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
               == False{} : Bool} =
        Equal.sym(Bool, False{}, U32.is_ge(U32.add(U32.add(v, n), 1),
          U32.inc(G.wit_size(c))), eb)
      +hroomv : {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 0
                 : U32} =
        WC.room_of_notge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)),
          hla, hlb, hgeF)
      +hnat : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(v), N), 1n),
                         U32.to_nat(G.wit_size(c))) == True{} : Bool} =
        WC.room_nat(c, g, v, n, N, hlay, hn30, hnN, hcur30, hroomv)
      +pdn : Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                      FT.FT.pow2(d)) == True{} : Bool},
             {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool}> =
        WC.pd_nowrap(d, c, g, v, N, hlay, hfit, hcur30, hnat)
      +hdst30n : {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool} =
        WC.dst_fit_lt30(c, g, v, N, hlay, hNpos, hcur30, htot30, hnat)
      +pdw : Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                      FT.FT.pow2(d)) == True{} : Bool},
             {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool}> =
        WC.pd_wrap(d, c, g, N, hlay, hfit, hNwit)
      +hneed : {Nat.is_le(Nat.add(N, 3n),
                          Nat.add(1n, Nat.add(1n, Nat.add(1n,
                            Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))))
                == True{} : Bool} =
        WC.le_deep(Nat.add(N, 3n), Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n),
          WC.fuel_wrap(n, N, hnN))
      +hsw : {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g)))
              == True{} : Bool} =
        WC.src_lt_offwit(c, g, src, N, hlay, hNpos, hsq)
      epz : WC.FZ(1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))),
                 0, 0, src, 0, n, 0, hint, c, g,
                 Array.get(U32, a0, W.wcurcell(c, g))) =
        WC.nw_fin_p0(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n))),
          src, n, hint, c, g, N, v, d, m0, hdm0, hlay, hlt, hfit, hsrc30,
          hn30, hnN, hNpos, hcur30, hdst30n, hwt, hwc0, hwr0, hsq, pdn, psN,
          hNwit, hroomv, hneed, a0, ev0)
      fpz : WC.FZ(1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))),
                 0, 0, src, 0, n, 0, hint, c, g, (a2, v)) =
        WC.fz_pair(src, n, hint, c, g, a2, v, a0, ep, epz)
      fzf : WC.FZ(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0, src, 0, n,
                 0, hint, c, g, (a2, v)) =
        WC.fz_fuel(src, n, hint, c, g, a2, v, fpz)
      hz : {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
                      W.wrescell(c, g)), 0) == False{} : Bool} =
        WC.fz_wcopy(a, src, n, hint, c, g, a2, v, ecall, fzf)
      WC.posts2_apply(False{}, d, src, n, hint, c, g, N, m0, v, a,
        WC.finish_false(a, d, src, n, hint, c, g, N, cur, v, m0,
          WC.run_of_pair(a, src, n, hint, c, g, a2, v, ecall, m0,
            WC.p0_pair(Nat.add(Nat.mul(U32.to_nat(n), 16n), 63n), src, n,
              hint, c, g, N, v, d, m0, hdm0, hlay, hlt, hfit, hsrc30, hn30,
              hnN, hNpos, hcur30, hdst30n, hwt, hwc0, hwr0, hsq, pdn, psN,
              hroomv, a2, ev2a)),
          hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30, hcur30, hnN, hwt, hsw,
          hsq, hst, psN, hNwit, pdn, pdw, hdst30n),
        hz)

def WC.wcopy_post2(a: Array<U32>, a0: Array<U32>, +d: Nat,
    +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32, +N: Nat, +cur: U32,
    a2: Array<U32>, +v: U32, +evc: {v == cur : U32},
    +eset: {a0 == Array.set(U32, a, W.wrescell(c, g), 0) : Array<U32>},
    +ep: {(a2, v) == Array.get(U32, a0, W.wcurcell(c, g))
          : Array<U32> & U32},
    +ecall: {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0,
                  src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>},
    +m0: EV.EV.Tr, +hdm0: EV.EV.TDepth(d, m0),
    +ev0: {EV.EV.view(a0) == m0 : EV.EV.Tr},
    +ev2a: {EV.EV.view(a2) == m0 : EV.EV.Tr},
    +hwr0: {EV.EV.vget(m0, W.wrescell(c, g)) == 0 : U32},
    +hwc0: {EV.EV.vget(m0, W.wcurcell(c, g)) == v : U32},
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == W.wcopy(a, src, n, hint, c, g) : Array<U32>}
    & WC.P1u(r, m0, src, hint, n, c, g, N) & WC.P2u(r, m0, c, g, d)
    & WC.P3u(U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))),
        r, m0, c, g, v)>:
  WC.wcopy_post2_split(
    U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))), d, src, n,
    hint, c, g, N, cur, a, a0, a2, v, evc, eset, ep, ecall, m0, hdm0, ev0,
    ev2a, hwr0, hwc0, hlay, hlt, hfit, htot30, hsrc30, hn30, hnN, hNpos,
    hcur30, hwt, hsq, hst, psN, hNwit, {==})

# ---------------------------------------------------------------------------
# The view the copy leaves, as a reusable equality
# ---------------------------------------------------------------------------
#
# `WC.wcopy_post2` returns the three posts but not the view itself. The view is
# an equality of `EV.EV.Tr`, so it is Data: one proof serves every later read.
# The two helpers below take the guarded run and the fact that the result cell
# is nonzero, and hand back the view of `W.wcopy` itself.

def WC.runw_view(-a: Array<U32>, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +m0: EV.EV.Tr, +cur: U32,
    s: WC.RunW(a, src, n, hint, c, g, m0, True{}, cur),
    +hz: {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
                       W.wrescell(c, g)), 0) == False{} : Bool}) ->
  {EV.EV.view(W.wcopy(a, src, n, hint, c, g))
   == WC.fv(m0, src, n, hint, c, g, cur, True{}) : EV.EV.Tr}:
  (r, facts) = s
  (er, sound) = facts
  +evr : {EV.EV.view(r)
          == EV.EV.view(W.wcopy(a, src, n, hint, c, g)) : EV.EV.Tr} =
    Equal.cong(Array<U32>, EV.EV.Tr, z => EV.EV.view(z), r,
      W.wcopy(a, src, n, hint, c, g), er)
  +hzr : {U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0)
          == False{} : Bool} =
    Equal.trans(Bool,
      U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0),
      U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
        W.wrescell(c, g)), 0),
      False{},
      Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
        EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
        EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
          W.wrescell(c, g)),
        Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, W.wrescell(c, g)),
          EV.EV.view(r), EV.EV.view(W.wcopy(a, src, n, hint, c, g)), evr)),
      hz)
  +p : {EV.EV.view(r)
        == WC.nwv(WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src,
             c, g, n, hint, 0) : EV.EV.Tr} =
    WC.sound_apply(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
      {EV.EV.view(r)
       == WC.nwv(WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c,
            g, n, hint, 0) : EV.EV.Tr},
      sound, hzr)
  Equal.trans(EV.EV.Tr, EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
    EV.EV.view(r),
    WC.fv(m0, src, n, hint, c, g, cur, True{}),
    Equal.sym(EV.EV.Tr, EV.EV.view(r),
      EV.EV.view(W.wcopy(a, src, n, hint, c, g)), evr),
    Equal.trans(EV.EV.Tr, EV.EV.view(r),
      WC.nwv(WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
        n, hint, 0),
      WC.fv(m0, src, n, hint, c, g, cur, True{}), p,
      Equal.sym(EV.EV.Tr, WC.fv(m0, src, n, hint, c, g, cur, True{}),
        WC.nwv(WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
          n, hint, 0), {==})))

def WC.run_view(-a: Array<U32>, +src: U32, +n: U32, +hint: U32, +c: U32,
    +g: U32, +m0: EV.EV.Tr, +v: U32,
    s: WC.Run(a, src, n, hint, c, g, m0, v),
    +hz: {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
                       W.wrescell(c, g)), 0) == False{} : Bool}) ->
  {EV.EV.view(W.wcopy(a, src, n, hint, c, g))
   == WC.fv(m0, src, n, hint, c, g, v, False{}) : EV.EV.Tr}:
  (r, facts) = s
  (er, sound) = facts
  +evr : {EV.EV.view(r)
          == EV.EV.view(W.wcopy(a, src, n, hint, c, g)) : EV.EV.Tr} =
    Equal.cong(Array<U32>, EV.EV.Tr, z => EV.EV.view(z), r,
      W.wcopy(a, src, n, hint, c, g), er)
  +hzr : {U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0)
          == False{} : Bool} =
    Equal.trans(Bool,
      U32.is_eq(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)), 0),
      U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
        W.wrescell(c, g)), 0),
      False{},
      Equal.cong(U32, Bool, z => U32.is_eq(z, 0),
        EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
        EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
          W.wrescell(c, g)),
        Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, W.wrescell(c, g)),
          EV.EV.view(r), EV.EV.view(W.wcopy(a, src, n, hint, c, g)), evr)),
      hz)
  +p : {EV.EV.view(r) == WC.nwv(m0, src, c, g, n, hint, v) : EV.EV.Tr} =
    WC.sound_apply(EV.EV.vget(EV.EV.view(r), W.wrescell(c, g)),
      {EV.EV.view(r) == WC.nwv(m0, src, c, g, n, hint, v) : EV.EV.Tr},
      sound, hzr)
  Equal.trans(EV.EV.Tr, EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
    EV.EV.view(r),
    WC.fv(m0, src, n, hint, c, g, v, False{}),
    Equal.sym(EV.EV.Tr, EV.EV.view(r),
      EV.EV.view(W.wcopy(a, src, n, hint, c, g)), evr),
    Equal.trans(EV.EV.Tr, EV.EV.view(r),
      WC.nwv(m0, src, c, g, n, hint, v),
      WC.fv(m0, src, n, hint, c, g, v, False{}), p,
      Equal.sym(EV.EV.Tr, WC.fv(m0, src, n, hint, c, g, v, False{}),
        WC.nwv(m0, src, c, g, n, hint, v), {==})))

# The view of `W.wcopy` under the hypotheses of `WC.wcopy_post2`: the wrap test
# decides whether the copy starts from the cleared table at cursor 0 or from
# the view it was handed at the stored cursor.
def WC.wcopy_view2_split(+b: Bool,
    a: Array<U32>, a0: Array<U32>, +d: Nat,
    +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32, +N: Nat, +cur: U32,
    a2: Array<U32>, +v: U32, +evc: {v == cur : U32},
    +eset: {a0 == Array.set(U32, a, W.wrescell(c, g), 0) : Array<U32>},
    +ep: {(a2, v) == Array.get(U32, a0, W.wcurcell(c, g))
          : Array<U32> & U32},
    +ecall: {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0,
                  src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>},
    +m0: EV.EV.Tr, +hdm0: EV.EV.TDepth(d, m0),
    +ev0: {EV.EV.view(a0) == m0 : EV.EV.Tr},
    +ev2a: {EV.EV.view(a2) == m0 : EV.EV.Tr},
    +hwr0: {EV.EV.vget(m0, W.wrescell(c, g)) == 0 : U32},
    +hwc0: {EV.EV.vget(m0, W.wcurcell(c, g)) == v : U32},
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +eb: {b == U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
          : Bool}) ->
  {EV.EV.view(W.wcopy(a, src, n, hint, c, g))
   == WC.fv(m0, src, n, hint, c, g, v, b) : EV.EV.Tr}:
  match b:
    case True{}:
      +hla : {U32.is_lt(U32.add(U32.add(v, n), 1), 2147483648) == True{}
             : Bool} =
        WC.sum_inc_lt31(v, n, hcur30, hn30)
      +hlb : {U32.is_lt(U32.inc(G.wit_size(c)), 2147483648) == True{}
             : Bool} =
        WC.inc_lt31(G.wit_size(c), GL.GL.wit_size_lt(c, g, hlay))
      +hroom0 : {A.ge01(U32.add(U32.add(0, n), 1), U32.inc(G.wit_size(c))) == 0
                 : U32} =
        WC.room0(c, g, n, N, hlay, hn30, hnN, hNwit)
      +hgeT : {U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
               == True{} : Bool} =
        Equal.sym(Bool, True{}, U32.is_ge(U32.add(U32.add(v, n), 1),
          U32.inc(G.wit_size(c))), eb)
      +hroom1 : {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 1
                 : U32} =
        WC.room_of_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)), hla,
          hlb, hgeT)
      +pdw : Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                      FT.FT.pow2(d)) == True{} : Bool},
             {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool}> =
        WC.pd_wrap(d, c, g, N, hlay, hfit, hNwit)
      +hdst30z : {U32.is_lt(WC.dst(c, g, 0), 1073741824) == True{} : Bool} =
        WC.dst0_lt30(c, g, hlay, hwt, htot30)
      +hcur30z : {U32.is_lt(0, 1073741824) == True{} : Bool} = {==}
      +hneed : {Nat.is_le(Nat.add(N, 3n),
                          Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n))
                == True{} : Bool} =
        WC.fuel_wrap(n, N, hnN)
      +hsw : {Nat.is_lt(U32.to_nat(src), U32.to_nat(G.off_wit(c, g)))
              == True{} : Bool} =
        WC.src_lt_offwit(c, g, src, N, hlay, hNpos, hsq)
      epz : WC.FZ(1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))),
                 0, 0, src, 0, n, 0, hint, c, g,
                 Array.get(U32, a0, W.wcurcell(c, g))) =
        WC.wrap_fin_p0_a0(Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n), src, n,
          hint, c, g, N, v, d, m0, hdm0, hlay, hlt, hfit, hsrc30, hn30, hnN,
          hNpos, hwt, hwr0, hsq, pdw, psN, hNwit, hroom0, hdst30z, hcur30z,
          hneed, hwc0, hroom1, a0, ev0)
      fpz : WC.FZ(1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))),
                 0, 0, src, 0, n, 0, hint, c, g, (a2, v)) =
        WC.fz_pair(src, n, hint, c, g, a2, v, a0, ep, epz)
      fzf : WC.FZ(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0, src, 0, n,
                 0, hint, c, g, (a2, v)) =
        WC.fz_fuel(src, n, hint, c, g, a2, v, fpz)
      +hz : {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
                      W.wrescell(c, g)), 0) == False{} : Bool} =
        WC.fz_wcopy(a, src, n, hint, c, g, a2, v, ecall, fzf)
      sb : WC.RunW(a, src, n, hint, c, g, m0, True{}, 0) =
        WC.wcopy_wrap_rebind(a, a0, src, n, hint, c, g, a2, v, ep, ecall, m0,
          WC.wrap_p0(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), src, n, hint,
            c, g, N, v, d, m0, hdm0, hlay, hlt, hfit, htot30, hsrc30, hn30,
            hnN, hNpos, hwt, hwr0, hsq, pdw, psN, hroom0, hdst30z, hcur30z,
            hroom1, a2, ev2a))
      Equal.trans(EV.EV.Tr, EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
        WC.fv(m0, src, n, hint, c, g, 0, True{}),
        WC.fv(m0, src, n, hint, c, g, v, True{}),
        WC.runw_view(a, src, n, hint, c, g, m0, 0, sb, hz),
        Equal.sym(EV.EV.Tr, WC.fv(m0, src, n, hint, c, g, v, True{}),
          WC.fv(m0, src, n, hint, c, g, 0, True{}),
          WC.fv_true_cur(m0, src, n, hint, c, g, v, 0)))
    case False{}:
      +hla : {U32.is_lt(U32.add(U32.add(v, n), 1), 2147483648) == True{}
             : Bool} =
        WC.sum_inc_lt31(v, n, hcur30, hn30)
      +hlb : {U32.is_lt(U32.inc(G.wit_size(c)), 2147483648) == True{}
             : Bool} =
        WC.inc_lt31(G.wit_size(c), GL.GL.wit_size_lt(c, g, hlay))
      +hgeF : {U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))
               == False{} : Bool} =
        Equal.sym(Bool, False{}, U32.is_ge(U32.add(U32.add(v, n), 1),
          U32.inc(G.wit_size(c))), eb)
      +hroomv : {A.ge01(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))) == 0
                 : U32} =
        WC.room_of_notge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)),
          hla, hlb, hgeF)
      +hnat : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(v), N), 1n),
                         U32.to_nat(G.wit_size(c))) == True{} : Bool} =
        WC.room_nat(c, g, v, n, N, hlay, hn30, hnN, hcur30, hroomv)
      +pdn : Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, v)), N),
                                      FT.FT.pow2(d)) == True{} : Bool},
             {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, v)), N), 1n),
                        U32.to_nat(G.total_size(c, g))) == True{} : Bool}> =
        WC.pd_nowrap(d, c, g, v, N, hlay, hfit, hcur30, hnat)
      +hdst30n : {U32.is_lt(WC.dst(c, g, v), 1073741824) == True{} : Bool} =
        WC.dst_fit_lt30(c, g, v, N, hlay, hNpos, hcur30, htot30, hnat)
      +hneed : {Nat.is_le(Nat.add(N, 3n),
                          Nat.add(1n, Nat.add(1n, Nat.add(1n,
                            Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))))
                == True{} : Bool} =
        WC.le_deep(Nat.add(N, 3n), Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n),
          WC.fuel_wrap(n, N, hnN))
      epz : WC.FZ(1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))),
                 0, 0, src, 0, n, 0, hint, c, g,
                 Array.get(U32, a0, W.wcurcell(c, g))) =
        WC.nw_fin_p0(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n))),
          src, n, hint, c, g, N, v, d, m0, hdm0, hlay, hlt, hfit, hsrc30,
          hn30, hnN, hNpos, hcur30, hdst30n, hwt, hwc0, hwr0, hsq, pdn, psN,
          hNwit, hroomv, hneed, a0, ev0)
      fpz : WC.FZ(1n+(1n+(1n+(1n+Nat.add(Nat.mul(U32.to_nat(n), 16n), 60n)))),
                 0, 0, src, 0, n, 0, hint, c, g, (a2, v)) =
        WC.fz_pair(src, n, hint, c, g, a2, v, a0, ep, epz)
      fzf : WC.FZ(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0, src, 0, n,
                 0, hint, c, g, (a2, v)) =
        WC.fz_fuel(src, n, hint, c, g, a2, v, fpz)
      +hz : {U32.is_eq(EV.EV.vget(EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
                      W.wrescell(c, g)), 0) == False{} : Bool} =
        WC.fz_wcopy(a, src, n, hint, c, g, a2, v, ecall, fzf)
      sb : WC.Run(a, src, n, hint, c, g, m0, v) =
        WC.run_of_pair(a, src, n, hint, c, g, a2, v, ecall, m0,
          WC.p0_pair(Nat.add(Nat.mul(U32.to_nat(n), 16n), 63n), src, n,
            hint, c, g, N, v, d, m0, hdm0, hlay, hlt, hfit, hsrc30, hn30,
            hnN, hNpos, hcur30, hdst30n, hwt, hwc0, hwr0, hsq, pdn, psN,
            hroomv, a2, ev2a))
      WC.run_view(a, src, n, hint, c, g, m0, v, sb, hz)

# The view of `W.wcopy`, with the wrap test computed from the cursor.
def WC.wcopy_view2(a: Array<U32>, a0: Array<U32>, +d: Nat,
    +src: U32, +n: U32, +hint: U32, +c: U32, +g: U32, +N: Nat, +cur: U32,
    a2: Array<U32>, +v: U32, +evc: {v == cur : U32},
    +eset: {a0 == Array.set(U32, a, W.wrescell(c, g), 0) : Array<U32>},
    +ep: {(a2, v) == Array.get(U32, a0, W.wcurcell(c, g))
          : Array<U32> & U32},
    +ecall: {W.wcopy(a, src, n, hint, c, g)
             == W.wcp_go(Nat.add(Nat.mul(U32.to_nat(n), 16n), 64n), 0, 0,
                  src, 0, n, 0, hint, c, g, (a2, v)) : Array<U32>},
    +m0: EV.EV.Tr, +hdm0: EV.EV.TDepth(d, m0),
    +ev0: {EV.EV.view(a0) == m0 : EV.EV.Tr},
    +ev2a: {EV.EV.view(a2) == m0 : EV.EV.Tr},
    +hwr0: {EV.EV.vget(m0, W.wrescell(c, g)) == 0 : U32},
    +hwc0: {EV.EV.vget(m0, W.wcurcell(c, g)) == v : U32},
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hnN: {U32.to_nat(n) == N : Nat},
    +hNpos: {Nat.is_lt(0n, N) == True{} : Bool},
    +hcur30: {U32.is_lt(v, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hsq: {Nat.is_le(Nat.add(U32.to_nat(src), N), U32.to_nat(G.off_qgen(c, g)))
           == True{} : Bool},
    +hst: {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                             U32.to_nat(G.tt_size(c))), U32.to_nat(src))
           == True{} : Bool},
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool}) ->
  {EV.EV.view(W.wcopy(a, src, n, hint, c, g))
   == WC.fv(m0, src, n, hint, c, g, v,
        U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c))))
   : EV.EV.Tr}:
  Equal.trans(EV.EV.Tr, EV.EV.view(W.wcopy(a, src, n, hint, c, g)),
    WC.fv(m0, src, n, hint, c, g, v,
      U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))),
    WC.fv(m0, src, n, hint, c, g, v,
      U32.is_ge(U32.add(U32.add(v, n), 1), U32.inc(G.wit_size(c)))),
    WC.wcopy_view2_split(U32.is_ge(U32.add(U32.add(v, n), 1),
        U32.inc(G.wit_size(c))), a, a0, d, src, n, hint, c, g, N, cur, a2, v,
      evc, eset, ep, ecall, m0, hdm0, ev0, ev2a, hwr0, hwc0, hlay, hlt, hfit,
      htot30, hsrc30, hn30, hnN, hNpos, hcur30, hwt, hsq, hst, psN, hNwit,
      {==}),
    {==})

# The finished view, cell by cell: the two `WC.nwv` reads at the branch's own
# cursor and array, so a caller that has the view equation can name a cell of
# `W.wcopy` directly.
def WC.fv_cell(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32, +n: U32,
    +hint: U32, +v: U32, +b: Bool, +N: Nat, +j: Nat,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(WC.bcur(v, b), 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, WC.bcur(v, b)), 1073741824) == True{}
              : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +hsd: {Nat.is_le(U32.to_nat(src),
                     U32.to_nat(WC.dst(c, g, WC.bcur(v, b)))) == True{}
           : Bool},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g,
                                WC.bcur(v, b))), N), FT.FT.pow2(d)) == True{}
                         : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g,
                                WC.bcur(v, b))), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hj: {Nat.is_lt(j, N) == True{} : Bool}) ->
  {EV.EV.vget(WC.fv(m0, src, n, hint, c, g, v, b),
              U32.add(WC.dst(c, g, WC.bcur(v, b)), U32.from_nat(j)))
   == EV.EV.vget(WC.fbm(m0, c, g, b), U32.add(src, U32.from_nat(j)))
   : U32}:
  Equal.trans(U32,
    EV.EV.vget(WC.fv(m0, src, n, hint, c, g, v, b),
      U32.add(WC.dst(c, g, WC.bcur(v, b)), U32.from_nat(j))),
    EV.EV.vget(WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint,
        WC.bcur(v, b)),
      U32.add(WC.dst(c, g, WC.bcur(v, b)), U32.from_nat(j))),
    EV.EV.vget(WC.fbm(m0, c, g, b), U32.add(src, U32.from_nat(j))),
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z,
        U32.add(WC.dst(c, g, WC.bcur(v, b)), U32.from_nat(j))),
      WC.fv(m0, src, n, hint, c, g, v, b),
      WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b)),
      WC.fv_eq(m0, src, n, hint, c, g, v, b)),
    WC.nwv_cell(d, c, g, WC.fbm(m0, c, g, b), src, n, hint, WC.bcur(v, b), N,
      j, WC.bdepth(d, m0, c, g, b, hdm0), hlay, hlt, hfit, htot30, hsrc30,
      hn30, hcur30, hdst30, hwt, eN, hsd, pdN, psN, hj))

# The finished view keeps a cell below the destination, apart from the two
# result cells: the finished copy at the branch's cursor does not reach it.
def WC.fv_below(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32, +n: U32,
    +hint: U32, +v: U32, +b: Bool, +N: Nat, +x: U32,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hcur30: {U32.is_lt(WC.bcur(v, b), 1073741824) == True{} : Bool},
    +hdst30: {U32.is_lt(WC.dst(c, g, WC.bcur(v, b)), 1073741824) == True{}
              : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pdN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g,
                                WC.bcur(v, b))), N), FT.FT.pow2(d)) == True{}
                         : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g,
                                WC.bcur(v, b))), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hxlt: {Nat.is_lt(U32.to_nat(x), U32.to_nat(WC.dst(c, g, WC.bcur(v, b))))
            == True{} : Bool},
    +hneqc: {U32.is_eq(x, W.wcurcell(c, g)) == False{} : Bool},
    +hneqr: {U32.is_eq(x, W.wrescell(c, g)) == False{} : Bool}) ->
  {EV.EV.vget(WC.fv(m0, src, n, hint, c, g, v, b), x)
   == EV.EV.vget(WC.fbm(m0, c, g, b), x) : U32}:
  Equal.trans(U32, EV.EV.vget(WC.fv(m0, src, n, hint, c, g, v, b), x),
    EV.EV.vget(WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint,
      WC.bcur(v, b)), x),
    EV.EV.vget(WC.fbm(m0, c, g, b), x),
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x),
      WC.fv(m0, src, n, hint, c, g, v, b),
      WC.nwv(WC.fbm(m0, c, g, b), src, c, g, n, hint, WC.bcur(v, b)),
      WC.fv_eq(m0, src, n, hint, c, g, v, b)),
    WC.nwv_below_dst(d, c, g, WC.fbm(m0, c, g, b), src, n, hint,
      WC.bcur(v, b), N, x, WC.bdepth(d, m0, c, g, b, hdm0), hlay, hlt, hfit,
      htot30, hsrc30, hn30, hcur30, hdst30, hwt, eN, pdN, psN, hxlt, hneqc,
      hneqr))

# On the wrap branch every table cell of the finished view is zero: the clear
# zeroes the table, and the retried copy writes at the first arena cell, above
# it.
def WC.fv_zero(+d: Nat, +c: U32, +g: U32, +m0: EV.EV.Tr, +src: U32, +n: U32,
    +hint: U32, +v: U32, +N: Nat, +y: U32,
    +hdm0: EV.EV.TDepth(d, m0),
    +hlay: {G.layout_ok(c, g) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, g)), FT.FT.pow2(d))
            == True{} : Bool},
    +htot30: {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool},
    +hsrc30: {U32.is_lt(src, 1073741824) == True{} : Bool},
    +hn30: {U32.is_lt(n, 1073741824) == True{} : Bool},
    +hwt: {Nat.is_lt(U32.to_nat(G.off_wit(c, g)),
                     U32.to_nat(G.total_size(c, g))) == True{} : Bool},
    +hNwit: {Nat.is_le(Nat.add(N, 1n), U32.to_nat(G.wit_size(c))) == True{}
             : Bool},
    +eN: {U32.to_nat(n) == N : Nat},
    +pd0: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N),
                                  FT.FT.pow2(d)) == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(WC.dst(c, g, 0)), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +psN: Arr.Arr.DPair<{Nat.is_lt(Nat.add(U32.to_nat(src), N), FT.FT.pow2(d))
                         == True{} : Bool},
           {Nat.is_le(Nat.add(Nat.add(U32.to_nat(src), N), 1n),
                      U32.to_nat(G.total_size(c, g))) == True{} : Bool}>,
    +hsd : {Nat.is_le(U32.to_nat(src), U32.to_nat(WC.dst(c, g, 0))) == True{}
            : Bool},
    +hy1: {Nat.is_le(U32.to_nat(G.off_tt(c, g)), U32.to_nat(y)) == True{}
           : Bool},
    +hy2: {Nat.is_lt(U32.to_nat(y), Nat.add(U32.to_nat(G.off_tt(c, g)),
                                           U32.to_nat(G.tt_size(c)))) == True{}
           : Bool}) ->
  {EV.EV.vget(WC.fv(m0, src, n, hint, c, g, v, True{}), y) == 0 : U32}:
  +hEtotal : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                                U32.to_nat(G.tt_size(c))),
                        U32.to_nat(G.off_wit(c, g))) == True{} : Bool} =
    GL.GL.order_tt_wit(c, g, hlay)
  +hew : {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
                            U32.to_nat(G.tt_size(c))),
                    U32.to_nat(WC.dst(c, g, 0))) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(WC.dst(c, g, 0))),
      Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)),
        U32.to_nat(G.tt_size(c))), U32.to_nat(G.off_wit(c, g))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(
          U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), z),
        U32.to_nat(WC.dst(c, g, 0)), U32.to_nat(G.off_wit(c, g)),
        WC.dst0_nat(c, g)), hEtotal)
  +hylt : {Nat.is_lt(U32.to_nat(y), U32.to_nat(WC.dst(c, g, 0))) == True{}
           : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(y),
      Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
      U32.to_nat(WC.dst(c, g, 0)), hy2, hew)
  +hwn : {Nat.is_lt(U32.to_nat(y), U32.to_nat(W.wcurcell(c, g))) == True{}
          : Bool} =
    WC.table_lt_cell(c, g, y, 614, hlay, {==}, hy2)
  +hrn : {Nat.is_lt(U32.to_nat(y), U32.to_nat(W.wrescell(c, g))) == True{}
          : Bool} =
    WC.table_lt_cell(c, g, y, 615, hlay, {==}, hy2)
  +hnc : {U32.is_eq(y, W.wcurcell(c, g)) == False{} : Bool} =
    GL.GL.ne_idx(y, W.wcurcell(c, g), hwn)
  +hrc : {U32.is_eq(y, W.wrescell(c, g)) == False{} : Bool} =
    GL.GL.ne_idx(y, W.wrescell(c, g), hrn)
  Equal.trans(U32, EV.EV.vget(WC.fv(m0, src, n, hint, c, g, v, True{}), y),
    EV.EV.vget(WC.nwv(WC.cwv(m0, c, g,
        EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0), y),
    0,
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, y),
      WC.fv(m0, src, n, hint, c, g, v, True{}),
      WC.nwv(WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g,
        n, hint, 0), WC.fv_eq(m0, src, n, hint, c, g, v, True{})),
    Equal.trans(U32,
      EV.EV.vget(WC.nwv(WC.cwv(m0, c, g,
          EV.EV.vget(m0, W.wwrapcell(c, g))), src, c, g, n, hint, 0), y),
      EV.EV.vget(WC.cwv(m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g))), y),
      0,
      WC.nwv_below_dst(d, c, g, WC.cwv(m0, c, g,
          EV.EV.vget(m0, W.wwrapcell(c, g))), src, n, hint, 0, N, y,
        WC.cwv_depth(d, m0, c, g, EV.EV.vget(m0, W.wwrapcell(c, g)), hdm0),
        hlay, hlt, hfit, htot30, hsrc30, hn30, {==}, WC.dst0_lt30(c, g, hlay,
          hwt, htot30), hwt, eN, pd0, psN, hylt, hnc, hrc),
      WC.cwv_zero(d, c, g, m0, EV.EV.vget(m0, W.wwrapcell(c, g)), y, hdm0,
        hlay, hlt, hfit, hwt, hy1, hy2)))
