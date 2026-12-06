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
