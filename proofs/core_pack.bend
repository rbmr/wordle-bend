# Packed-table fill correctness.
#
# `src/core/fill.bend` packs four response codes per `U32`, little byte first,
# in place and ascending.  This file proves the state-machine steps and, on
# top of them, that the filled cells have the bytes the count machine reads.
import Base
import ../src/core/fill.bend as Fill
import ../src/core/packed.bend as Packed
import ./core_list.bend as CS
import ./core_nat.bend as CN
import ./core_scratch.bend as SN
import ./core_store.bend as CM
import ./core_swapv.bend as X
import ./array.bend as Arr
import ./fast_tbl.bend as FT
import ./core_bound.bend as BD
import ./classbound_nat.bend as CB
import ./nat.bend as NatProof
import ./core_fill.bend as FL
import ./core_dcount.bend as DC
import ./core_affine.bend as AF
import ./core_cells.bend as OldCells
import ./core_write.bend as CW

def PK.step0(+f: Nat, +rest: Nat, +k: Nat, +acc: U32, -a: Array<U32>, +v: U32) ->
  {Fill.pack_go(1n+f, 0, rest, k, acc, (a, v))
   == Fill.pack_go(f, 1, rest, k, v,
        Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, k), 1n))))
   : Array<U32>}:
  {==}

def PK.step1(+f: Nat, +rest: Nat, +k: Nat, +acc: U32, -a: Array<U32>, +v: U32) ->
  {Fill.pack_go(1n+f, 1, rest, k, acc, (a, v))
   == Fill.pack_go(f, 2, rest, k, U32.or(acc, U32.shln(v, 8n)),
        Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, k), 2n))))
   : Array<U32>}:
  {==}

def PK.step2(+f: Nat, +rest: Nat, +k: Nat, +acc: U32, -a: Array<U32>, +v: U32) ->
  {Fill.pack_go(1n+f, 2, rest, k, acc, (a, v))
   == Fill.pack_go(f, 3, rest, k, U32.or(acc, U32.shln(v, 16n)),
        Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, k), 3n))))
   : Array<U32>}:
  {==}

def PK.step3(+f: Nat, +rest: Nat, +k: Nat, +acc: U32, -a: Array<U32>, +v: U32) ->
  {Fill.pack_go(1n+f, 3, rest, k, acc, (a, v))
   == Fill.pack_go(f, 4, rest, k, 0,
        (Array.set(U32, a, U32.from_nat(k), U32.or(acc, U32.shln(v, 24n))), 0))
   : Array<U32>}:
  {==}

def PK.step4z(+f: Nat, +k: Nat, +acc: U32, -a: Array<U32>, +v: U32) ->
  {Fill.pack_go(1n+f, 4, 0n, k, acc, (a, v)) == a : Array<U32>}:
  {==}

def PK.step4s(+f: Nat, +rm: Nat, +k: Nat, +acc: U32, -a: Array<U32>, +v: U32) ->
  {Fill.pack_go(1n+f, 4, 1n+rm, k, acc, (a, v))
   == Fill.pack_go(f, 0, rm, Nat.add(1n, k), 0,
        Array.get(U32, a, U32.from_nat(Nat.mul(4n, Nat.add(1n, k)))))
   : Array<U32>}:
  {==}

# The four source codes of word `w` packed into one word.  This is exactly
# `Fill.pack4` of the response cells of the original table.
def PK.word_val(+rs: +List<U32>, +w: Nat) -> U32:
  Fill.pack4(CS.CS.nth(rs, Nat.mul(4n, w)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 1n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 2n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 3n)))

# The model after packing the first `k` words starting at absolute word index
# `tb`: cells `tb..tb+k-1` are the packed words, every other cell is still the
# original response code.
def PK.FM(+tb: Nat, +k: Nat, +rs: +List<U32>) -> +List<U32>:
  match k:
    case 0n:
      rs
    case 1n+p:
      CS.CS.set(PK.FM(tb, p, rs), Nat.add(tb, p),
        PK.word_val(rs, Nat.add(tb, p)))

def PK.fm_len(+tb: Nat, +k: Nat, +rs: +List<U32>) ->
  {CS.CS.len(PK.FM(tb, k, rs)) == CS.CS.len(rs) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat, CS.CS.len(PK.FM(tb, 1n+p, rs)),
        CS.CS.len(PK.FM(tb, p, rs)), CS.CS.len(rs),
        CS.CS.len_set(PK.FM(tb, p, rs), Nat.add(tb, p),
          PK.word_val(rs, Nat.add(tb, p))),
        PK.fm_len(tb, p, rs))

# A cell at or after the packed prefix is still the original response code.
def PK.fm_above(+tb: Nat, +k: Nat, +i: Nat, +rs: +List<U32>,
    +h: {Nat.is_le(k, i) == True{} : Bool}) ->
  {CS.CS.nth(PK.FM(tb, k, rs), Nat.add(tb, i))
   == CS.CS.nth(rs, Nat.add(tb, i)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +hlt : {Nat.is_lt(p, i) == True{} : Bool} =
        CN.core_nat_lt_of_le_succ(p, i, h)
      +hlt2 : {Nat.is_lt(Nat.add(tb, p), Nat.add(tb, i)) == True{}
               : Bool} =
        BD.BD.is_lt_add_l(p, i, tb, hlt)
      +hne : {Nat.is_eq(Nat.add(tb, p), Nat.add(tb, i)) == False{} : Bool} =
        SN.SN.nat_is_eq_false_of_lt(Nat.add(tb, p), Nat.add(tb, i), hlt2)
      +hle : {Nat.is_le(p, i) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(p, i, hlt)
      Equal.trans(U32,
        CS.CS.nth(CS.CS.set(PK.FM(tb, p, rs), Nat.add(tb, p),
          PK.word_val(rs, Nat.add(tb, p))), Nat.add(tb, i)),
        CS.CS.nth(PK.FM(tb, p, rs), Nat.add(tb, i)),
        CS.CS.nth(rs, Nat.add(tb, i)),
        CS.CS.nth_set_diff(PK.FM(tb, p, rs), Nat.add(tb, p),
          Nat.add(tb, i), PK.word_val(rs, Nat.add(tb, p)), hne),
        PK.fm_above(tb, p, i, rs, hle))


# Boolean elimination: the two branches are ordinary functions of the branch
# equation, so a recursive def can branch on a computed `Nat.is_eq` without
# matching the computed value and without matching a lambda binder.
def PK.bool_elim(b: Bool, P: Bool -> Type,
    kt: {True{} == b : Bool} -> P(True{}),
    kf: {False{} == b : Bool} -> P(False{})) -> P(b):
  match b:
    case True{}:
      kt({==})
    case False{}:
      kf({==})

# The same "still the original response code" fact for an arbitrary absolute
# index `idx` instead of the `tb + i` form.  The fill loop reads the source
# cells `4w..4w+3`, which are not naturally written as `tb + i`.
def PK.fm_above_at(+tb: Nat, +k: Nat, +idx: Nat, +rs: +List<U32>,
    +h: {Nat.is_le(Nat.add(tb, k), idx) == True{} : Bool}) ->
  {CS.CS.nth(PK.FM(tb, k, rs), idx) == CS.CS.nth(rs, idx) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +hsucc : {Nat.add(tb, 1n+p) == Nat.add(1n, Nat.add(tb, p)) : Nat} =
        NatProof.NatPrf.add_succ(tb, p)
      +hle : {Nat.is_le(Nat.add(1n, Nat.add(tb, p)), idx) == True{}
              : Bool} =
        NatProof.Nat.is_le_eq_l(idx, Nat.add(tb, 1n+p),
          Nat.add(1n, Nat.add(tb, p)), hsucc, h)
      +hlt0 : {Nat.is_lt(Nat.add(tb, p), Nat.add(1n, Nat.add(tb, p)))
               == True{} : Bool} =
        NatProof.Nat.is_lt_succ_self(Nat.add(tb, p))
      +hlt : {Nat.is_lt(Nat.add(tb, p), idx) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(Nat.add(tb, p),
          Nat.add(1n, Nat.add(tb, p)), idx, hlt0, hle)
      +hne : {Nat.is_eq(Nat.add(tb, p), idx) == False{} : Bool} =
        CN.core_nat_eq_false_of_lt(Nat.add(tb, p), idx, hlt)
      +hle2 : {Nat.is_le(Nat.add(tb, p), idx) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(Nat.add(tb, p), idx, hlt)
      Equal.trans(U32,
        CS.CS.nth(CS.CS.set(PK.FM(tb, p, rs), Nat.add(tb, p),
          PK.word_val(rs, Nat.add(tb, p))), idx),
        CS.CS.nth(PK.FM(tb, p, rs), idx),
        CS.CS.nth(rs, idx),
        CS.CS.nth_set_diff(PK.FM(tb, p, rs), Nat.add(tb, p),
          idx, PK.word_val(rs, Nat.add(tb, p)), hne),
        PK.fm_above_at(tb, p, idx, rs, hle2))

# A cell before the packed prefix is the packed word of its four source codes.
def PK.fm_below(+tb: Nat, +k: Nat, +i: Nat, +rs: +List<U32>,
    +hlen: {Nat.is_le(Nat.add(tb, k), CS.CS.len(rs)) == True{} : Bool},
    +h: {Nat.is_lt(i, k) == True{} : Bool}) ->
  {CS.CS.nth(PK.FM(tb, k, rs), Nat.add(tb, i))
   == PK.word_val(rs, Nat.add(tb, i)) : U32}:
  match k:
    case 0n:
      Empty.absurd(
        {CS.CS.nth(PK.FM(tb, 0n, rs), Nat.add(tb, i))
         == PK.word_val(rs, Nat.add(tb, i)) : U32},
        NatProof.Nat.not_lt_zero(i, h))
    case 1n+p:
      +hle : {Nat.is_le(i, p) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt_succ(i, p, h)
      +b : Bool = Nat.is_eq(i, p)
      +hb : {b == Nat.is_eq(i, p) : Bool} = {==}
      +hsucc : {Nat.add(tb, 1n+p) == Nat.add(1n, Nat.add(tb, p)) : Nat} =
        NatProof.NatPrf.add_succ(tb, p)
      +hsucc_le : {Nat.is_le(Nat.add(1n, Nat.add(tb, p)), CS.CS.len(rs))
                   == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(CS.CS.len(rs),
          Nat.add(tb, 1n+p), Nat.add(1n, Nat.add(tb, p)), hsucc, hlen)
      +hltp : {Nat.is_lt(Nat.add(tb, p), CS.CS.len(rs)) == True{} : Bool} =
        CN.core_nat_lt_of_le_succ(Nat.add(tb, p), CS.CS.len(rs), hsucc_le)
      +hlen_p : {Nat.is_le(Nat.add(tb, p), CS.CS.len(rs)) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(Nat.add(tb, p), CS.CS.len(rs), hltp)
      PK.bool_elim(b,
        bb => {CS.CS.nth(PK.FM(tb, 1n+p, rs), Nat.add(tb, i))
               == PK.word_val(rs, Nat.add(tb, i)) : U32},
        et =>
          +eit : {Nat.is_eq(i, p) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_eq(i, p), b, True{},
              Equal.sym(Bool, b, Nat.is_eq(i, p), hb),
              Equal.sym(Bool, True{}, b, et))
          +eip : {i == p : Nat} =
            NatProof.NatPrf.is_eq_true(i, p, eit)
          +eidx : {Nat.add(tb, i) == Nat.add(tb, p) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.add(tb, z), i, p, eip)
          +hltlen0 : {Nat.is_lt(Nat.add(tb, p), CS.CS.len(rs))
                      == True{} : Bool} = hltp
          +hltlen : {Nat.is_lt(Nat.add(tb, p),
                       CS.CS.len(PK.FM(tb, p, rs))) == True{} : Bool} =
            Equal.trans(Bool,
              Nat.is_lt(Nat.add(tb, p), CS.CS.len(PK.FM(tb, p, rs))),
              Nat.is_lt(Nat.add(tb, p), CS.CS.len(rs)), True{},
              Equal.cong(Nat, Bool,
                z => Nat.is_lt(Nat.add(tb, p), z),
                CS.CS.len(PK.FM(tb, p, rs)), CS.CS.len(rs),
                PK.fm_len(tb, p, rs)),
              hltlen0)
          Equal.trans(U32,
            CS.CS.nth(CS.CS.set(PK.FM(tb, p, rs), Nat.add(tb, p),
              PK.word_val(rs, Nat.add(tb, p))), Nat.add(tb, i)),
            CS.CS.nth(CS.CS.set(PK.FM(tb, p, rs), Nat.add(tb, p),
              PK.word_val(rs, Nat.add(tb, p))), Nat.add(tb, p)),
            PK.word_val(rs, Nat.add(tb, i)),
            Equal.cong(Nat, U32,
              z => CS.CS.nth(CS.CS.set(PK.FM(tb, p, rs), Nat.add(tb, p),
                PK.word_val(rs, Nat.add(tb, p))), z),
              Nat.add(tb, i), Nat.add(tb, p), eidx),
            Equal.trans(U32,
              CS.CS.nth(CS.CS.set(PK.FM(tb, p, rs), Nat.add(tb, p),
                PK.word_val(rs, Nat.add(tb, p))), Nat.add(tb, p)),
              PK.word_val(rs, Nat.add(tb, p)),
              PK.word_val(rs, Nat.add(tb, i)),
              CS.CS.nth_set_same(PK.FM(tb, p, rs), Nat.add(tb, p),
                PK.word_val(rs, Nat.add(tb, p)), hltlen),
              Equal.cong(Nat, U32, z => PK.word_val(rs, z),
                Nat.add(tb, p), Nat.add(tb, i),
                Equal.sym(Nat, Nat.add(tb, i), Nat.add(tb, p), eidx))))
        ef =>
          +hne : {Nat.is_eq(i, p) == False{} : Bool} =
            Equal.trans(Bool, Nat.is_eq(i, p), b, False{},
              Equal.sym(Bool, b, Nat.is_eq(i, p), hb),
              Equal.sym(Bool, False{}, b, ef))
          +hne2 : {Nat.is_eq(p, i) == False{} : Bool} =
            CN.core_nat_eq_false_sym(i, p, hne)
          +hlt : {Nat.is_lt(i, p) == True{} : Bool} =
            BD.BD.lt_of_le_ne(i, p, hle, hne)
          +hlt2 : {Nat.is_lt(Nat.add(tb, i), Nat.add(tb, p)) == True{}
                   : Bool} =
            BD.BD.is_lt_add_l(i, p, tb, hlt)
          +hne3 : {Nat.is_eq(Nat.add(tb, p), Nat.add(tb, i))
                    == False{} : Bool} =
            CN.core_nat_eq_false_sym(Nat.add(tb, i), Nat.add(tb, p),
              SN.SN.nat_is_eq_false_of_lt(Nat.add(tb, i), Nat.add(tb, p),
                hlt2))
          Equal.trans(U32,
            CS.CS.nth(CS.CS.set(PK.FM(tb, p, rs), Nat.add(tb, p),
              PK.word_val(rs, Nat.add(tb, p))), Nat.add(tb, i)),
            CS.CS.nth(PK.FM(tb, p, rs), Nat.add(tb, i)),
            PK.word_val(rs, Nat.add(tb, i)),
            CS.CS.nth_set_diff(PK.FM(tb, p, rs), Nat.add(tb, p),
              Nat.add(tb, i), PK.word_val(rs, Nat.add(tb, p)), hne3),
            PK.fm_below(tb, p, i, rs, hlen_p, hlt)))

# `4w` is at least `w`, so `w < 4w + 1` and `w <= 4w`.  These are the two
# bounds the word block's read and write indices need; `4w` is the reduced
# `Nat.add(w, Nat.add(w, Nat.add(w, Nat.add(w, 0n))))`.
def PK.lt4(+w: Nat) ->
  {Nat.is_lt(w, Nat.add(Nat.mul(4n, w), 1n)) == True{} : Bool}:
  +h : {Nat.is_lt(w, Nat.add(1n, Nat.mul(4n, w))) == True{} : Bool} =
    NatProof.Nat.is_lt_succ_of_le(w, Nat.mul(4n, w),
      CB.CB.is_le_add_self_r(w, Nat.add(w, Nat.add(w, Nat.add(w, 0n)))))
  CB.CB.lt_eq_r(w, Nat.add(1n, Nat.mul(4n, w)),
    Nat.add(Nat.mul(4n, w), 1n),
    Equal.sym(Nat, Nat.add(Nat.mul(4n, w), 1n),
      Nat.add(1n, Nat.mul(4n, w)),
      NatProof.NatPrf.add_comm(Nat.mul(4n, w), 1n)), h)

def PK.le4(+w: Nat) -> {Nat.is_le(w, Nat.mul(4n, w)) == True{} : Bool}:
  CB.CB.is_le_add_self_r(w, Nat.add(w, Nat.add(w, Nat.add(w, 0n))))

# `a < a + 4`.
def PK.lt_self_add4(+a: Nat) ->
  {Nat.is_lt(a, Nat.add(a, 4n)) == True{} : Bool}:
  +h04 : {Nat.is_lt(0n, 4n) == True{} : Bool} = {==}
  +h : {Nat.is_lt(Nat.add(a, 0n), Nat.add(a, 4n)) == True{} : Bool} =
    BD.BD.is_lt_add_l(0n, 4n, a, h04)
  CB.CB.lt_eq_l(Nat.add(a, 4n), Nat.add(a, 0n), a,
    NatProof.NatPrf.add_zero(a), h)

# ---------------------------------------------------------------------------
# The word block: one packed word per five machine steps.
#
# A read of a source cell.  The machine's array is `-a` (erased); the live
# copy `aL` carries the `Store` model and is consumed by the internal
# `Array.get` copy chain.  The result is the pair the machine's next phase
# receives, with the value written as the *original* response code `rs[idx]`
# (the cell has not been overwritten yet, because the source cells of word `w`
# are `4w..4w+3`, all at or after the packed prefix `tb+j <= w <= 4w`).
def PK.src_read(+d: Nat, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>}, +rs: +List<U32>,
    +tb: Nat, +j: Nat, +idx: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk: {Nat.is_lt(idx, FT.FT.pow2(d)) == True{} : Bool},
    +hs: CM.CM.Store(d, 0n, a, PK.FM(tb, j, rs)),
    +hge: {Nat.is_le(Nat.add(tb, j), idx) == True{} : Bool}) ->
  {Array.get(U32, a, U32.from_nat(idx))
   == (a, CS.CS.nth(rs, idx)) : Array<U32> & U32}:
  +hsL : CM.CM.Store(d, 0n, aL, PK.FM(tb, j, rs)) =
    CM.CM.store_transport(d, 0n, a, aL, PK.FM(tb, j, rs),
      Equal.sym(Array<U32>, aL, a, eaL), hs)
  +hrawL = AF.AF.read_pair(d, 0n, aL, PK.FM(tb, j, rs), idx, hd, hk, hsL,
    OldCells.CC.dup4(U32, aL))
  +hraw = AF.AF.move_pair(aL, a, U32.from_nat(idx),
    CS.CS.nth(PK.FM(tb, j, rs), idx), eaL, hrawL)
  +hnth : {CS.CS.nth(PK.FM(tb, j, rs), idx) == CS.CS.nth(rs, idx) : U32} =
    PK.fm_above_at(tb, j, idx, rs, hge)
  AF.AF.revalue(a, U32.from_nat(idx), CS.CS.nth(PK.FM(tb, j, rs), idx),
    CS.CS.nth(rs, idx), hnth, hraw)

# ---------------------------------------------------------------------------
# The tail of one word: after the phase-3 write, duplicate the written array,
# read the first source cell of the *next* word from one copy, and leave the
# other copy as the next phase-0 array.  `Arr.dup` gives exactly the two live
# copies; the read consumes one of them through `AF.read_pair`'s copy chain.
def PK.word_dup(+fl: Nat, +rm: Nat, +d: Nat, -a: Array<U32>, -b: Array<U32>,
    +v: U32, +rs: +List<U32>, +tb: Nat, +j: Nat, +w: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk: {Nat.is_lt(Nat.mul(4n, Nat.add(1n, w)), FT.FT.pow2(d)) == True{}
          : Bool},
    +hs: CM.CM.Store(d, 0n, b, PK.FM(tb, 1n+j, rs)),
    pre4: {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
           == Fill.pack_go(Nat.add(1n, fl), 4, 1n+rm, w, 0, (b, 0))
           : Array<U32>},
    dp: &b1: Array<U32> -> &b2: Array<U32> ->
        ({b1 == b : Array<U32>} & {b2 == b1 : Array<U32>})) ->
  Exists(Array<U32>, bOut =>
    CM.CM.Store(d, 0n, bOut, PK.FM(tb, 1n+j, rs))
    & {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
       == Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
            (bOut, CS.CS.nth(PK.FM(tb, 1n+j, rs),
              Nat.mul(4n, Nat.add(1n, w)))))
       : Array<U32>}):
  (b1, r1) = dp
  (b2, px) = r1
  (+e1, +e2) = px
  +e2b : {b2 == b : Array<U32>} =
    Equal.trans(Array<U32>, b2, b1, b, e2, e1)
  +e21 : {b1 == b2 : Array<U32>} = Equal.sym(Array<U32>, b2, b1, e2)
  +es1 : {b == b1 : Array<U32>} = Equal.sym(Array<U32>, b1, b, e1)
  +hs1 : CM.CM.Store(d, 0n, b1, PK.FM(tb, 1n+j, rs)) =
    CM.CM.store_transport(d, 0n, b, b1, PK.FM(tb, 1n+j, rs), es1, hs)
  +hrawL = AF.AF.read_pair(d, 0n, b1, PK.FM(tb, 1n+j, rs), Nat.mul(4n, Nat.add(1n, w)), hd, hk,
    hs1, OldCells.CC.dup4(U32, b1))
  +hraw = AF.AF.move_pair(b1, b2, U32.from_nat(Nat.mul(4n, Nat.add(1n, w))),
    CS.CS.nth(PK.FM(tb, 1n+j, rs), Nat.mul(4n, Nat.add(1n, w))), e21, hrawL)
  +hs2 : CM.CM.Store(d, 0n, b2, PK.FM(tb, 1n+j, rs)) =
    CM.CM.store_transport(d, 0n, b, b2, PK.FM(tb, 1n+j, rs),
      Equal.sym(Array<U32>, b2, b, e2b), hs)
  +e4 : {Fill.pack_go(Nat.add(1n, fl), 4, 1n+rm, w, 0, (b, 0))
         == Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
              Array.get(U32, b, U32.from_nat(Nat.mul(4n, Nat.add(1n, w))))) : Array<U32>} =
    PK.step4s(fl, rm, w, 0, b, 0)
  +eread : {Array.get(U32, b, U32.from_nat(Nat.mul(4n, Nat.add(1n, w))))
            == (b2, CS.CS.nth(PK.FM(tb, 1n+j, rs),
          Nat.mul(4n, Nat.add(1n, w))))
            : Array<U32> & U32} =
    Equal.trans(Array<U32> & U32,
      Array.get(U32, b, U32.from_nat(Nat.mul(4n, Nat.add(1n, w)))),
      Array.get(U32, b2, U32.from_nat(Nat.mul(4n, Nat.add(1n, w)))),
      (b2, CS.CS.nth(PK.FM(tb, 1n+j, rs),
          Nat.mul(4n, Nat.add(1n, w)))),
      Equal.cong(Array<U32>, Array<U32> & U32,
        z => Array.get(U32, z, U32.from_nat(Nat.mul(4n, Nat.add(1n, w)))), b, b2,
        Equal.sym(Array<U32>, b2, b, e2b)),
      hraw)
  +e4b : {Fill.pack_go(Nat.add(1n, fl), 4, 1n+rm, w, 0, (b, 0))
          == Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
               (b2, CS.CS.nth(PK.FM(tb, 1n+j, rs),
          Nat.mul(4n, Nat.add(1n, w)))))
          : Array<U32>} =
    Equal.trans(Array<U32>,
      Fill.pack_go(Nat.add(1n, fl), 4, 1n+rm, w, 0, (b, 0)),
      Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
        Array.get(U32, b, U32.from_nat(Nat.mul(4n, Nat.add(1n, w))))),
      Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
        (b2, CS.CS.nth(PK.FM(tb, 1n+j, rs),
          Nat.mul(4n, Nat.add(1n, w))))),
      e4,
      Equal.cong(Array<U32> & U32, Array<U32>,
        p => Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0, p),
        Array.get(U32, b, U32.from_nat(Nat.mul(4n, Nat.add(1n, w)))),
        (b2, CS.CS.nth(PK.FM(tb, 1n+j, rs),
          Nat.mul(4n, Nat.add(1n, w)))), eread))
  +echain : {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
             == Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
                  (b2, CS.CS.nth(PK.FM(tb, 1n+j, rs),
          Nat.mul(4n, Nat.add(1n, w)))))
             : Array<U32>} =
    Equal.trans(Array<U32>,
      Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v)),
      Fill.pack_go(Nat.add(1n, fl), 4, 1n+rm, w, 0, (b, 0)),
      Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
        (b2, CS.CS.nth(PK.FM(tb, 1n+j, rs),
          Nat.mul(4n, Nat.add(1n, w))))),
      pre4, e4b)
  Tuple{b2, (hs2, echain)}

# The setv2n result's continuation: rewrite the written model to `FM`, move the
# phase-3 `Array.set` equation into the chain, and hand the whole prefix to the
# next continuation.  `pre2` ends at the phase-3 state, so the step-3 lemma is
# called here and its nested-`Array.set` type never appears as a parameter.
def PK.word_pack_cont(+fl: Nat, +rm: Nat, +d: Nat, -a: Array<U32>,
    -k4: Array<U32>, +e4a: {k4 == a : Array<U32>}, +v: U32, +rs: +List<U32>, +tb: Nat, +j: Nat, +w: Nat,
    +acc2: U32, +c3: U32,
    +hw: {w == Nat.add(tb, j) : Nat},
    +hval: {U32.or(acc2, U32.shln(c3, 24n)) == PK.word_val(rs, w) : U32},
    pre2: {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
           == Fill.pack_go(Nat.add(2n, fl), 3, 1n+rm, w, acc2, (a, c3))
           : Array<U32>},
    r2: Exists(Array<U32>, b =>
      CM.CM.Store(d, 0n, b,
        CS.CS.set(PK.FM(tb, j, rs), w, PK.word_val(rs, w)))
      & {Array.set(U32, k4, U32.from_nat(w), PK.word_val(rs, w)) == b
         : Array<U32>}),
    cont: @b: Array<U32> ->
      CM.CM.Store(d, 0n, b, PK.FM(tb, 1n+j, rs)) ->
      {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
       == Fill.pack_go(Nat.add(1n, fl), 4, 1n+rm, w, 0, (b, 0))
       : Array<U32>} ->
      Exists(Array<U32>, bOut =>
        CM.CM.Store(d, 0n, bOut, PK.FM(tb, 1n+j, rs))
        & {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
           == Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
                (bOut, CS.CS.nth(PK.FM(tb, 1n+j, rs),
                  Nat.mul(4n, Nat.add(1n, w)))))
           : Array<U32>})) ->
  Exists(Array<U32>, bOut =>
    CM.CM.Store(d, 0n, bOut, PK.FM(tb, 1n+j, rs))
    & {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
       == Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
            (bOut, CS.CS.nth(PK.FM(tb, 1n+j, rs),
              Nat.mul(4n, Nat.add(1n, w)))))
       : Array<U32>}):
  (b, rest) = r2
  (storeb, eset) = rest
  +eg : {CS.CS.set(PK.FM(tb, j, rs), w, PK.word_val(rs, w))
         == PK.FM(tb, 1n+j, rs) : +List<U32>} =
    Equal.cong(Nat, +List<U32>,
      z => CS.CS.set(PK.FM(tb, j, rs), z, PK.word_val(rs, z)),
      w, Nat.add(tb, j), hw)
  +storeF : CM.CM.Store(d, 0n, b, PK.FM(tb, 1n+j, rs)) =
    CW.CW.store_ghost(d, 0n, b,
      CS.CS.set(PK.FM(tb, j, rs), w, PK.word_val(rs, w)),
      PK.FM(tb, 1n+j, rs), eg, storeb)
  +e3 : {Fill.pack_go(Nat.add(2n, fl), 3, 1n+rm, w, acc2, (a, c3))
         == Fill.pack_go(Nat.add(1n, fl), 4, 1n+rm, w, 0,
              (Array.set(U32, a, U32.from_nat(w),
                 U32.or(acc2, U32.shln(c3, 24n))), 0))
         : Array<U32>} =
    PK.step3(Nat.add(1n, fl), 1n+rm, w, acc2, a, c3)
  +epair : {(Array.set(U32, a, U32.from_nat(w),
              U32.or(acc2, U32.shln(c3, 24n))), 0)
            == (b, 0) : Array<U32> & U32} =
    Equal.cong(Array<U32>, Array<U32> & U32,
      z => (z, 0),
      Array.set(U32, a, U32.from_nat(w),
        U32.or(acc2, U32.shln(c3, 24n))), b,
      Equal.trans(Array<U32>,
        Array.set(U32, a, U32.from_nat(w),
          U32.or(acc2, U32.shln(c3, 24n))),
        Array.set(U32, k4, U32.from_nat(w),
          U32.or(acc2, U32.shln(c3, 24n))),
        b,
        Equal.cong(Array<U32>, Array<U32>,
          z => Array.set(U32, z, U32.from_nat(w),
                 U32.or(acc2, U32.shln(c3, 24n))),
          a, k4, Equal.sym(Array<U32>, k4, a, e4a)),
        Equal.trans(Array<U32>,
          Array.set(U32, k4, U32.from_nat(w),
            U32.or(acc2, U32.shln(c3, 24n))),
          Array.set(U32, k4, U32.from_nat(w), PK.word_val(rs, w)),
          b,
          Equal.cong(U32, Array<U32>,
            z => Array.set(U32, k4, U32.from_nat(w), z),
            U32.or(acc2, U32.shln(c3, 24n)), PK.word_val(rs, w), hval),
          eset)))
  +pre3 : {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
           == Fill.pack_go(Nat.add(1n, fl), 4, 1n+rm, w, 0, (b, 0))
           : Array<U32>} =
    Equal.trans(Array<U32>,
      Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v)),
      Fill.pack_go(Nat.add(2n, fl), 3, 1n+rm, w, acc2, (a, c3)),
      Fill.pack_go(Nat.add(1n, fl), 4, 1n+rm, w, 0, (b, 0)),
      pre2,
      Equal.trans(Array<U32>,
        Fill.pack_go(Nat.add(2n, fl), 3, 1n+rm, w, acc2, (a, c3)),
        Fill.pack_go(Nat.add(1n, fl), 4, 1n+rm, w, 0,
          (Array.set(U32, a, U32.from_nat(w),
             U32.or(acc2, U32.shln(c3, 24n))), 0)),
        Fill.pack_go(Nat.add(1n, fl), 4, 1n+rm, w, 0, (b, 0)),
        e3,
        Equal.cong(Array<U32> & U32, Array<U32>,
          p => Fill.pack_go(Nat.add(1n, fl), 4, 1n+rm, w, 0, p),
          (Array.set(U32, a, U32.from_nat(w),
             U32.or(acc2, U32.shln(c3, 24n))), 0), (b, 0), epair)))
  cont(b, storeF, pre3)

# One word of the fill, on the four live copies of the write array.  Reads use
# copies 1..3 (the initial value is the already-read cell `4w`), the write uses
# copy 4.  The machine chain is about the erased `a`; each read is moved there
# by its copy equality.
def PK.word_d2(+fl: Nat, +rm: Nat, +d: Nat, -a: Array<U32>,
    -aL: Array<U32>, +eaL: {aL == a : Array<U32>},
    k1: Array<U32>, k2: Array<U32>, k3: Array<U32>, k4: Array<U32>,
    +e1: {k1 == aL : Array<U32>}, +e2: {k2 == k1 : Array<U32>},
    +e3: {k3 == k2 : Array<U32>}, +e4: {k4 == k3 : Array<U32>},
    +rs: +List<U32>, +tb: Nat, +words: Nat, +j: Nat, +w: Nat, +v: U32,
    +hw: {w == Nat.add(tb, j) : Nat},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlenL: {CS.CS.len(PK.FM(tb, j, rs)) == FT.FT.pow2(d) : Nat},
    +hv: {v == CS.CS.nth(PK.FM(tb, j, rs), Nat.mul(4n, w)) : U32},
    +hjw: {Nat.is_lt(w, Nat.add(tb, words)) == True{} : Bool},
    +hcap: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
              FT.FT.pow2(d)) == True{} : Bool},
    hsL: CM.CM.Store(d, 0n, aL, PK.FM(tb, j, rs)),
    +hslenL: {Nat.is_le(FT.FT.pow2(d), CS.CS.len(PK.FM(tb, j, rs)))
              == True{} : Bool}) ->
  Exists(Array<U32>, bOut =>
    CM.CM.Store(d, 0n, bOut, PK.FM(tb, 1n+j, rs))
    & {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
       == Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
            (bOut, CS.CS.nth(PK.FM(tb, 1n+j, rs),
              Nat.mul(4n, Nat.add(1n, w)))))
       : Array<U32>}):
  +W : Nat = Nat.add(tb, words)
  +h4Wlt4 : {Nat.is_lt(Nat.mul(4n, W), Nat.add(Nat.mul(4n, W), 4n))
             == True{} : Bool} = PK.lt_self_add4(Nat.mul(4n, W))
  +h4Wlt : {Nat.is_lt(Nat.mul(4n, W), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.mul(4n, W), Nat.add(Nat.mul(4n, W), 4n),
      FT.FT.pow2(d), h4Wlt4,
      NatProof.Nat.is_le_of_lt(Nat.add(Nat.mul(4n, W), 4n), FT.FT.pow2(d),
        hcap))
  +h4wle : {Nat.is_le(Nat.mul(4n, w), Nat.mul(4n, W)) == True{} : Bool} =
    CB.CB.is_le_mul_r(w, W, 4n, NatProof.Nat.is_le_of_lt(w, W, hjw))
  +h4w4le : {Nat.is_le(Nat.add(Nat.mul(4n, w), 4n),
                        Nat.add(Nat.mul(4n, W), 4n)) == True{} : Bool} =
    NatProof.Nat.is_le_add_r(Nat.mul(4n, w), Nat.mul(4n, W), 4n, h4wle)
  +h4w4le2 : {Nat.is_le(Nat.add(Nat.mul(4n, w), 4n),
                         FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(Nat.mul(4n, w), 4n),
      Nat.add(Nat.mul(4n, W), 4n), FT.FT.pow2(d), h4w4le,
      NatProof.Nat.is_le_of_lt(Nat.add(Nat.mul(4n, W), 4n), FT.FT.pow2(d),
        hcap))
  +h1 : {Nat.is_lt(Nat.add(Nat.mul(4n, w), 1n), FT.FT.pow2(d))
         == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(Nat.mul(4n, w), 1n),
      Nat.add(Nat.mul(4n, w), 4n), FT.FT.pow2(d),
      BD.BD.is_lt_add_l(1n, 4n, Nat.mul(4n, w), {==}), h4w4le2)
  +h2 : {Nat.is_lt(Nat.add(Nat.mul(4n, w), 2n), FT.FT.pow2(d))
         == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(Nat.mul(4n, w), 2n),
      Nat.add(Nat.mul(4n, w), 4n), FT.FT.pow2(d),
      BD.BD.is_lt_add_l(2n, 4n, Nat.mul(4n, w), {==}), h4w4le2)
  +h3 : {Nat.is_lt(Nat.add(Nat.mul(4n, w), 3n), FT.FT.pow2(d))
         == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(Nat.mul(4n, w), 3n),
      Nat.add(Nat.mul(4n, w), 4n), FT.FT.pow2(d),
      BD.BD.is_lt_add_l(3n, 4n, Nat.mul(4n, w), {==}), h4w4le2)
  +hW : {Nat.is_lt(w, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(w, Nat.add(Nat.mul(4n, w), 1n), FT.FT.pow2(d),
      PK.lt4(w),
      NatProof.Nat.is_le_of_lt(Nat.add(Nat.mul(4n, w), 1n), FT.FT.pow2(d),
        h1))
  +hsucc : {Nat.is_le(Nat.add(1n, w), W) == True{} : Bool} =
    FT.FT.nat_le_succ_of_lt(w, W, hjw)
  +hk4a : {Nat.is_le(Nat.mul(4n, Nat.add(1n, w)), Nat.mul(4n, W))
           == True{} : Bool} =
    CB.CB.is_le_mul_r(Nat.add(1n, w), W, 4n, hsucc)
  +hk4 : {Nat.is_lt(Nat.mul(4n, Nat.add(1n, w)), FT.FT.pow2(d))
          == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.mul(4n, Nat.add(1n, w)), Nat.mul(4n, W),
      FT.FT.pow2(d), hk4a, h4Wlt)
  +hle4 : {Nat.is_le(w, Nat.mul(4n, w)) == True{} : Bool} = PK.le4(w)
  +hge0 : {Nat.is_le(Nat.add(tb, j), Nat.mul(4n, w)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.mul(4n, w), w, Nat.add(tb, j), hw, hle4)
  +hge1 : {Nat.is_le(Nat.add(tb, j), Nat.add(Nat.mul(4n, w), 1n))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(Nat.mul(4n, w), 1n), w, Nat.add(tb, j), hw,
      NatProof.Nat.is_le_trans(w, Nat.mul(4n, w),
        Nat.add(Nat.mul(4n, w), 1n), hle4,
        CB.CB.is_le_add_self_r(Nat.mul(4n, w), 1n)))
  +hge2 : {Nat.is_le(Nat.add(tb, j), Nat.add(Nat.mul(4n, w), 2n))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(Nat.mul(4n, w), 2n), w, Nat.add(tb, j), hw,
      NatProof.Nat.is_le_trans(w, Nat.mul(4n, w),
        Nat.add(Nat.mul(4n, w), 2n), hle4,
        CB.CB.is_le_add_self_r(Nat.mul(4n, w), 2n)))
  +hge3 : {Nat.is_le(Nat.add(tb, j), Nat.add(Nat.mul(4n, w), 3n))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(Nat.mul(4n, w), 3n), w, Nat.add(tb, j), hw,
      NatProof.Nat.is_le_trans(w, Nat.mul(4n, w),
        Nat.add(Nat.mul(4n, w), 3n), hle4,
        CB.CB.is_le_add_self_r(Nat.mul(4n, w), 3n)))
  +ec1 : {k1 == a : Array<U32>} =
    Equal.trans(Array<U32>, k1, aL, a, e1, eaL)
  +ec2 : {k2 == a : Array<U32>} =
    Equal.trans(Array<U32>, k2, k1, a, e2, ec1)
  +ec3 : {k3 == a : Array<U32>} =
    Equal.trans(Array<U32>, k3, k2, a, e3, ec2)
  +ec4 : {k4 == a : Array<U32>} =
    Equal.trans(Array<U32>, k4, k3, a, e4, ec3)
  +hsA : CM.CM.Store(d, 0n, a, PK.FM(tb, j, rs)) =
    CM.CM.store_transport(d, 0n, aL, a, PK.FM(tb, j, rs), eaL, hsL)
  +hs4 : CM.CM.Store(d, 0n, k4, PK.FM(tb, j, rs)) =
    CM.CM.store_transport(d, 0n, a, k4, PK.FM(tb, j, rs),
      Equal.sym(Array<U32>, k4, a, ec4), hsA)
  +q0 : U32 = CS.CS.nth(rs, Nat.mul(4n, w))
  +q1 : U32 = CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 1n))
  +q2 : U32 = CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 2n))
  +q3 : U32 = CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 3n))
  +acc1 : U32 = U32.or(q0, U32.shln(q1, 8n))
  +acc2 : U32 = U32.or(acc1, U32.shln(q2, 16n))
  +hval : {U32.or(acc2, U32.shln(q3, 24n)) == PK.word_val(rs, w) : U32} =
    {==}
  +hv0 : {v == q0 : U32} =
    Equal.trans(U32, v, CS.CS.nth(PK.FM(tb, j, rs), Nat.mul(4n, w)),
      CS.CS.nth(rs, Nat.mul(4n, w)), hv,
      PK.fm_above_at(tb, j, Nat.mul(4n, w), rs, hge0))
  +epair0 : {(a, v) == (a, q0) : Array<U32> & U32} =
    Equal.cong(U32, Array<U32> & U32, z => (a, z), v, q0, hv0)
  +einit : {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
            == Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, q0))
            : Array<U32>} =
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, p), (a, v), (a, q0),
      epair0)
  +e0 : {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, q0))
         == Fill.pack_go(Nat.add(4n, fl), 1, 1n+rm, w, q0,
              Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, w), 1n))))
         : Array<U32>} =
    PK.step0(Nat.add(4n, fl), 1n+rm, w, 0, a, q0)
  +r1 = PK.src_read(d, a, k1, ec1, rs, tb, j,
    Nat.add(Nat.mul(4n, w), 1n), hd, h1, hsA, hge1)
  +e0b : {Fill.pack_go(Nat.add(4n, fl), 1, 1n+rm, w, q0,
             Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, w), 1n))))
          == Fill.pack_go(Nat.add(4n, fl), 1, 1n+rm, w, q0, (a, q1))
          : Array<U32>} =
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => Fill.pack_go(Nat.add(4n, fl), 1, 1n+rm, w, q0, p),
      Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, w), 1n))),
      (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 1n))), r1)
  +pre1 : {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
           == Fill.pack_go(Nat.add(4n, fl), 1, 1n+rm, w, q0, (a, q1))
           : Array<U32>} =
    Equal.trans(Array<U32>,
      Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v)),
      Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, q0)),
      Fill.pack_go(Nat.add(4n, fl), 1, 1n+rm, w, q0, (a, q1)),
      einit, Equal.trans(Array<U32>,
        Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, q0)),
        Fill.pack_go(Nat.add(4n, fl), 1, 1n+rm, w, q0,
          Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, w), 1n)))),
        Fill.pack_go(Nat.add(4n, fl), 1, 1n+rm, w, q0, (a, q1)),
        e0, e0b))
  +e1s : {Fill.pack_go(Nat.add(4n, fl), 1, 1n+rm, w, q0, (a, q1))
          == Fill.pack_go(Nat.add(3n, fl), 2, 1n+rm, w, acc1,
               Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, w), 2n))))
          : Array<U32>} =
    PK.step1(Nat.add(3n, fl), 1n+rm, w, q0, a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 1n)))
  +r2 = PK.src_read(d, a, k2, ec2, rs, tb, j,
    Nat.add(Nat.mul(4n, w), 2n), hd, h2, hsA, hge2)
  +e1b : {Fill.pack_go(Nat.add(3n, fl), 2, 1n+rm, w, acc1,
             Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, w), 2n))))
          == Fill.pack_go(Nat.add(3n, fl), 2, 1n+rm, w, acc1, (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 2n))))
          : Array<U32>} =
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => Fill.pack_go(Nat.add(3n, fl), 2, 1n+rm, w, acc1, p),
      Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, w), 2n))),
      (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 2n))), r2)
  +pre2a : {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
            == Fill.pack_go(Nat.add(3n, fl), 2, 1n+rm, w, acc1, (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 2n))))
            : Array<U32>} =
    Equal.trans(Array<U32>,
      Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v)),
      Fill.pack_go(Nat.add(4n, fl), 1, 1n+rm, w, q0, (a, q1)),
      Fill.pack_go(Nat.add(3n, fl), 2, 1n+rm, w, acc1, (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 2n)))),
      pre1, Equal.trans(Array<U32>,
        Fill.pack_go(Nat.add(4n, fl), 1, 1n+rm, w, q0, (a, q1)),
        Fill.pack_go(Nat.add(3n, fl), 2, 1n+rm, w, acc1,
          Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, w), 2n)))),
        Fill.pack_go(Nat.add(3n, fl), 2, 1n+rm, w, acc1, (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 2n)))),
        e1s, e1b))
  +e2s : {Fill.pack_go(Nat.add(3n, fl), 2, 1n+rm, w, acc1, (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 2n))))
          == Fill.pack_go(Nat.add(2n, fl), 3, 1n+rm, w, acc2,
               Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, w), 3n))))
          : Array<U32>} =
    PK.step2(Nat.add(2n, fl), 1n+rm, w, acc1, a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 2n)))
  +r3 = PK.src_read(d, a, k3, ec3, rs, tb, j,
    Nat.add(Nat.mul(4n, w), 3n), hd, h3, hsA, hge3)
  +e2b : {Fill.pack_go(Nat.add(2n, fl), 3, 1n+rm, w, acc2,
             Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, w), 3n))))
          == Fill.pack_go(Nat.add(2n, fl), 3, 1n+rm, w, acc2, (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 3n))))
          : Array<U32>} =
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => Fill.pack_go(Nat.add(2n, fl), 3, 1n+rm, w, acc2, p),
      Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, w), 3n))),
      (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 3n))), r3)
  +pre2 : {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
           == Fill.pack_go(Nat.add(2n, fl), 3, 1n+rm, w, acc2, (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 3n))))
           : Array<U32>} =
    Equal.trans(Array<U32>,
      Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v)),
      Fill.pack_go(Nat.add(3n, fl), 2, 1n+rm, w, acc1, (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 2n)))),
      Fill.pack_go(Nat.add(2n, fl), 3, 1n+rm, w, acc2, (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 3n)))),
      pre2a, Equal.trans(Array<U32>,
        Fill.pack_go(Nat.add(3n, fl), 2, 1n+rm, w, acc1, (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 2n)))),
        Fill.pack_go(Nat.add(2n, fl), 3, 1n+rm, w, acc2,
          Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, w), 3n)))),
        Fill.pack_go(Nat.add(2n, fl), 3, 1n+rm, w, acc2, (a, CS.CS.nth(rs, Nat.add(Nat.mul(4n, w), 3n)))),
        e2s, e2b))
  r4 = X.X.setv2n(d, k4, PK.FM(tb, j, rs), w, PK.word_val(rs, w), hd, hW,
    hs4, hslenL)
  PK.word_pack_cont(fl, rm, d, a, k4, ec4, v, rs, tb, j, w, acc2, q3, hw, hval, pre2, r4,
    b => storeF => pre4 =>
      PK.word_dup(fl, rm, d, a, b, v, rs, tb, j, w, hd, hk4, storeF, pre4,
        Arr.Arr.dup(U32, b)))

def PK.word_d1(+fl: Nat, +rm: Nat, +d: Nat, -a: Array<U32>,
    -aL: Array<U32>, +eaL: {aL == a : Array<U32>},
    +rs: +List<U32>, +tb: Nat, +words: Nat, +j: Nat, +w: Nat, +v: U32,
    +hw: {w == Nat.add(tb, j) : Nat},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlenL: {CS.CS.len(PK.FM(tb, j, rs)) == FT.FT.pow2(d) : Nat},
    +hv: {v == CS.CS.nth(PK.FM(tb, j, rs), Nat.mul(4n, w)) : U32},
    +hjw: {Nat.is_lt(w, Nat.add(tb, words)) == True{} : Bool},
    +hcap: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
              FT.FT.pow2(d)) == True{} : Bool},
    hsL: CM.CM.Store(d, 0n, aL, PK.FM(tb, j, rs)),
    +hslenL: {Nat.is_le(FT.FT.pow2(d), CS.CS.len(PK.FM(tb, j, rs)))
              == True{} : Bool},
    dpW: &k1: Array<U32> -> &k2: Array<U32> -> &k3: Array<U32> ->
        &k4: Array<U32> ->
        ({k1 == aL : Array<U32>} & {k2 == k1 : Array<U32>})
        & ({k3 == k2 : Array<U32>} & {k4 == k3 : Array<U32>})) ->
  Exists(Array<U32>, bOut =>
    CM.CM.Store(d, 0n, bOut, PK.FM(tb, 1n+j, rs))
    & {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
       == Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
            (bOut, CS.CS.nth(PK.FM(tb, 1n+j, rs),
              Nat.mul(4n, Nat.add(1n, w)))))
       : Array<U32>}):
  (k1, r1) = dpW
  (k2, r2) = r1
  (k3, r3) = r2
  (k4, px) = r3
  ((e1, e2), (e3, e4)) = px
  PK.word_d2(fl, rm, d, a, aL, eaL, k1, k2, k3, k4, e1, e2, e3, e4,
    rs, tb, words, j, w, v, hw, hd, hlenL, hv, hjw, hcap, hsL, hslenL)

def PK.word_block(+fl: Nat, +rm: Nat, +d: Nat, -a: Array<U32>,
    -aL: Array<U32>, +eaL: {aL == a : Array<U32>},
    +rs: +List<U32>, +tb: Nat, +words: Nat, +j: Nat, +w: Nat, +v: U32,
    +hw: {w == Nat.add(tb, j) : Nat},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlenL: {CS.CS.len(PK.FM(tb, j, rs)) == FT.FT.pow2(d) : Nat},
    +hv: {v == CS.CS.nth(PK.FM(tb, j, rs), Nat.mul(4n, w)) : U32},
    +hjw: {Nat.is_lt(w, Nat.add(tb, words)) == True{} : Bool},
    +hcap: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
              FT.FT.pow2(d)) == True{} : Bool},
    hsL: CM.CM.Store(d, 0n, aL, PK.FM(tb, j, rs)),
    +hslenL: {Nat.is_le(FT.FT.pow2(d), CS.CS.len(PK.FM(tb, j, rs)))
              == True{} : Bool},
    dpA: &rL: Array<U32> -> &wL: Array<U32> ->
        ({rL == aL : Array<U32>} & {wL == rL : Array<U32>})) ->
  Exists(Array<U32>, bOut =>
    CM.CM.Store(d, 0n, bOut, PK.FM(tb, 1n+j, rs))
    & {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
       == Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
            (bOut, CS.CS.nth(PK.FM(tb, 1n+j, rs),
              Nat.mul(4n, Nat.add(1n, w)))))
       : Array<U32>}):
  (rL, r1) = dpA
  (wL, px) = r1
  (+eRL, +eWL) = px
  +eWLa : {wL == aL : Array<U32>} =
    Equal.trans(Array<U32>, wL, rL, aL, eWL, eRL)
  +eWa : {wL == a : Array<U32>} =
    Equal.trans(Array<U32>, wL, aL, a, eWLa, eaL)
  +hsW : CM.CM.Store(d, 0n, wL, PK.FM(tb, j, rs)) =
    CM.CM.store_transport(d, 0n, aL, wL, PK.FM(tb, j, rs),
      Equal.sym(Array<U32>, wL, aL, eWLa), hsL)
  PK.word_d1(fl, rm, d, a, wL, eWa, rs, tb, words, j, w, v, hw, hd, hlenL,
    hv, hjw, hcap, hsW, hslenL, OldCells.CC.dup4(U32, wL))

# The fill's termination step: at phase 0 with rest 0 and fuel 1 the machine
# reads the next source cell (which is past the table) and returns the pair's
# array, i.e. the already written table.  The read value is irrelevant, so the
# caller supplies any pair equality for it.
def PK.done0(+k: Nat, +acc: U32, -a: Array<U32>, +v: U32, +val: U32,
    pre: {Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, k), 1n)))
          == (a, val) : Array<U32> & U32}) ->
  {Fill.pack_go(1n, 0, 0n, k, acc, (a, v)) == a : Array<U32>}:
  +e0 : {Fill.pack_go(1n, 0, 0n, k, acc, (a, v))
         == Fill.pack_go(0n, 1, 0n, k, v,
              Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, k), 1n))))
         : Array<U32>} =
    PK.step0(0n, 0n, k, acc, a, v)
  +e1 : {Fill.pack_go(0n, 1, 0n, k, v,
             Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, k), 1n))))
         == Fill.pack_go(0n, 1, 0n, k, v, (a, val)) : Array<U32>} =
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => Fill.pack_go(0n, 1, 0n, k, v, p),
      Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, k), 1n))),
      (a, val), pre)
  Equal.trans(Array<U32>,
    Fill.pack_go(1n, 0, 0n, k, acc, (a, v)),
    Fill.pack_go(0n, 1, 0n, k, v,
      Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, k), 1n)))),
    a, e0, Equal.trans(Array<U32>,
      Fill.pack_go(0n, 1, 0n, k, v,
        Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, k), 1n)))),
      Fill.pack_go(0n, 1, 0n, k, v, (a, val)), a, e1, {==}))
# ---------------------------------------------------------------------------
# The fill loop: `pack_loop` packs `rest` words starting at absolute word `j`.
#
# State: the machine is in phase 0 with `rest` words left, current absolute
# word `w = tb + j`, and `v` the already-read first source cell of `w`.  The
# live array `aL` carries the model `FM(tb, j, rs)`.
def PK.lenL(+d: Nat, +tb: Nat, +j: Nat, +rs: +List<U32>,
    +hlenR: {CS.CS.len(rs) == FT.FT.pow2(d) : Nat}) ->
  {CS.CS.len(PK.FM(tb, j, rs)) == FT.FT.pow2(d) : Nat}:
  Equal.trans(Nat, CS.CS.len(PK.FM(tb, j, rs)), CS.CS.len(rs),
    FT.FT.pow2(d), PK.fm_len(tb, j, rs), hlenR)

def PK.pow2leL(+d: Nat, +tb: Nat, +j: Nat, +rs: +List<U32>,
    +hlenL: {CS.CS.len(PK.FM(tb, j, rs)) == FT.FT.pow2(d) : Nat}) ->
  {Nat.is_le(FT.FT.pow2(d), CS.CS.len(PK.FM(tb, j, rs))) == True{} : Bool}:
  NatProof.Nat.is_le_eq_r(FT.FT.pow2(d), FT.FT.pow2(d),
    CS.CS.len(PK.FM(tb, j, rs)), Equal.sym(Nat, CS.CS.len(PK.FM(tb, j, rs)),
      FT.FT.pow2(d), hlenL),
    NatProof.Nat.is_le_refl(FT.FT.pow2(d)))

# A `Store` over an array term moves along a propositional equality of the two
# terms (both are erased arguments here, so the equality is used once).
def PK.pstore_transport(+d: Nat, +words: Nat, +tb: Nat, +rs: +List<U32>,
    -a1: Array<U32>, -a2: Array<U32>, +e: {a1 == a2 : Array<U32>},
    +hs: CM.CM.Store(d, 0n, a1, PK.FM(tb, words, rs))) ->
  CM.CM.Store(d, 0n, a2, PK.FM(tb, words, rs)):
  CM.CM.store_transport(d, 0n, a1, a2, PK.FM(tb, words, rs), e, hs)

# The rest = 0 case: the machine reads one more source cell (past the table)
# and returns the array of the read pair.  The read consumes `aL`, but the
# array then appears only in the result *type*, and types do not consume.
def PK.pack_zero(+d: Nat, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    +rs: +List<U32>, +tb: Nat, +words: Nat,
    +j: Nat, +w: Nat, +v: U32,
    +hw: {w == Nat.add(tb, j) : Nat},
    +hj0: {j == words : Nat},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlenR: {CS.CS.len(rs) == FT.FT.pow2(d) : Nat},
    +hs: CM.CM.Store(d, 0n, aL, PK.FM(tb, j, rs)),
    +hcap: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
              FT.FT.pow2(d)) == True{} : Bool}) ->
  CM.CM.Store(d, 0n,
    Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0, (a, v)),
    PK.FM(tb, words, rs)):
  +hwW : {w == Nat.add(tb, words) : Nat} =
    Equal.trans(Nat, w, Nat.add(tb, j), Nat.add(tb, words), hw,
      Equal.cong(Nat, Nat, z => Nat.add(tb, z), j, words, hj0))
  +hcapW : {Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n)
            == Nat.add(Nat.mul(4n, w), 4n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(4n, z), 4n),
      Nat.add(tb, words), w, Equal.sym(Nat, w, Nat.add(tb, words), hwW))
  +hcapw : {Nat.is_lt(Nat.add(Nat.mul(4n, w), 4n), FT.FT.pow2(d))
            == True{} : Bool} =
    CB.CB.lt_eq_l(FT.FT.pow2(d), Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
      Nat.add(Nat.mul(4n, w), 4n), hcapW, hcap)
  +hread : {Nat.is_lt(Nat.add(Nat.mul(4n, w), 1n), FT.FT.pow2(d))
            == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(Nat.mul(4n, w), 1n),
      Nat.add(Nat.mul(4n, w), 4n), FT.FT.pow2(d),
      BD.BD.is_lt_add_l(1n, 4n, Nat.mul(4n, w), {==}),
      NatProof.Nat.is_le_of_lt(Nat.add(Nat.mul(4n, w), 4n), FT.FT.pow2(d),
        hcapw))
  +hraw = AF.AF.read_pair(d, 0n, aL, PK.FM(tb, j, rs),
    Nat.add(Nat.mul(4n, w), 1n), hd, hread, hs,
    OldCells.CC.dup4(U32, aL))
  +edone : {Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0, (aL, v))
             == aL : Array<U32>} =
    PK.done0(w, 0, aL, v,
      CS.CS.nth(PK.FM(tb, j, rs), Nat.add(Nat.mul(4n, w), 1n)), hraw)
  +epair : {(aL, v) == (a, v) : Array<U32> & U32} =
    Equal.cong(Array<U32>, Array<U32> & U32, z => (z, v), aL, a, eaL)
  +econg : {Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0, (aL, v))
            == Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0, (a, v))
            : Array<U32>} =
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0, p),
      (aL, v), (a, v), epair)
  +hs1 : CM.CM.Store(d, 0n,
      Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0, (aL, v)),
      PK.FM(tb, j, rs)) =
    CM.CM.store_transport(d, 0n, aL,
      Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0, (aL, v)),
      PK.FM(tb, j, rs), Equal.sym(Array<U32>,
        Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0, (aL, v)),
        aL, edone), hs)
  +hs2 : CM.CM.Store(d, 0n,
      Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0, (a, v)),
      PK.FM(tb, j, rs)) =
    CM.CM.store_transport(d, 0n,
      Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0, (aL, v)),
      Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0, (a, v)),
      PK.FM(tb, j, rs), econg, hs1)
  +hFM : {PK.FM(tb, j, rs) == PK.FM(tb, words, rs) : +List<U32>} =
    Equal.cong(Nat, +List<U32>, z => PK.FM(tb, z, rs), j, words, hj0)
  CW.CW.store_ghost(d, 0n,
    Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0, (a, v)),
    PK.FM(tb, j, rs), PK.FM(tb, words, rs), hFM, hs2)

# Eliminate one word block's `Exists` and hand its array, model and the block
# equality to a continuation that makes the recursive call.  The fuel rewrite
# is a `Nat` equality, so no array appears in it.
def PK.block_elim(+fl: Nat, +rm: Nat, +d: Nat, -a: Array<U32>, +words: Nat,
    +tb: Nat, +j: Nat, +w: Nat, +v: U32, +rs: +List<U32>,
    +efuel: {Nat.add(Nat.mul(1n+rm, 5n), 1n) == Nat.add(5n, fl) : Nat},
    r: Exists(Array<U32>, bOut =>
      CM.CM.Store(d, 0n, bOut, PK.FM(tb, 1n+j, rs))
      & {Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
         == Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
              (bOut, CS.CS.nth(PK.FM(tb, 1n+j, rs),
                Nat.mul(4n, Nat.add(1n, w)))))
         : Array<U32>}),
    cont: @bOut: Array<U32> ->
      CM.CM.Store(d, 0n, bOut, PK.FM(tb, 1n+j, rs)) ->
      {Fill.pack_go(Nat.add(Nat.mul(1n+rm, 5n), 1n), 0, 1n+rm, w, 0, (a, v))
       == Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
            (bOut, CS.CS.nth(PK.FM(tb, 1n+j, rs),
              Nat.mul(4n, Nat.add(1n, w)))))
       : Array<U32>} ->
      CM.CM.Store(d, 0n,
        Fill.pack_go(Nat.add(Nat.mul(1n+rm, 5n), 1n), 0, 1n+rm, w, 0, (a, v)),
        PK.FM(tb, words, rs))) ->
  CM.CM.Store(d, 0n,
    Fill.pack_go(Nat.add(Nat.mul(1n+rm, 5n), 1n), 0, 1n+rm, w, 0, (a, v)),
    PK.FM(tb, words, rs)):
  (bOut, rest) = r
  (st, eb) = rest
  +eA : {Fill.pack_go(Nat.add(Nat.mul(1n+rm, 5n), 1n), 0, 1n+rm, w, 0, (a, v))
         == Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v))
         : Array<U32>} =
    Equal.cong(Nat, Array<U32>,
      f => Fill.pack_go(f, 0, 1n+rm, w, 0, (a, v)),
      Nat.add(Nat.mul(1n+rm, 5n), 1n), Nat.add(5n, fl), efuel)
  cont(bOut, st,
    Equal.trans(Array<U32>,
      Fill.pack_go(Nat.add(Nat.mul(1n+rm, 5n), 1n), 0, 1n+rm, w, 0, (a, v)),
      Fill.pack_go(Nat.add(5n, fl), 0, 1n+rm, w, 0, (a, v)),
      Fill.pack_go(fl, 0, rm, Nat.add(1n, w), 0,
        (bOut, CS.CS.nth(PK.FM(tb, 1n+j, rs),
          Nat.mul(4n, Nat.add(1n, w))))),
      eA, eb))

# The fill loop itself, by induction on the number of words left.
def PK.pack_loop(+rest: Nat, +d: Nat, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    +rs: +List<U32>, +tb: Nat, +words: Nat,
    +j: Nat, +w: Nat, +v: U32,
    +hw: {w == Nat.add(tb, j) : Nat},
    +hjrest: {Nat.add(j, rest) == words : Nat},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlenR: {CS.CS.len(rs) == FT.FT.pow2(d) : Nat},
    +hs: CM.CM.Store(d, 0n, aL, PK.FM(tb, j, rs)),
    +hcap: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
              FT.FT.pow2(d)) == True{} : Bool},
    +hv: {v == CS.CS.nth(PK.FM(tb, j, rs), Nat.mul(4n, w)) : U32}) ->
  CM.CM.Store(d, 0n,
    Fill.pack_go(Nat.add(Nat.mul(rest, 5n), 1n), 0, rest, w, 0, (a, v)),
    PK.FM(tb, words, rs)):
  match rest:
    case 0n:
      +hj0 : {j == words : Nat} =
        Equal.trans(Nat, j, Nat.add(j, 0n), words,
          Equal.sym(Nat, Nat.add(j, 0n), j, NatProof.NatPrf.add_zero(j)),
          hjrest)
      PK.pack_zero(d, a, aL, eaL, rs, tb, words, j, w, v, hw, hj0, hd, hlenR,
        hs, hcap)
    case 1n+rm:
      +hjw0 : {Nat.is_lt(j, words) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(j, Nat.add(j, 1n), words,
          CB.CB.lt_add_one(j),
          NatProof.Nat.is_le_eq_r(Nat.add(j, 1n), Nat.add(j, 1n+rm), words,
            hjrest,
            NatProof.Nat.is_le_add_l(1n, Nat.add(1n, rm), j,
              FT.FT.nat_le_add_l(1n, rm))))
      +hjw : {Nat.is_lt(Nat.add(tb, j), Nat.add(tb, words)) == True{}
              : Bool} =
        BD.BD.is_lt_add_l(j, words, tb, hjw0)
      +hjwW : {Nat.is_lt(w, Nat.add(tb, words)) == True{} : Bool} =
        CB.CB.lt_eq_l(Nat.add(tb, words), Nat.add(tb, j), w, Equal.sym(Nat, w,
          Nat.add(tb, j), hw), hjw)
      +hlenL : {CS.CS.len(PK.FM(tb, j, rs)) == FT.FT.pow2(d) : Nat} =
        PK.lenL(d, tb, j, rs, hlenR)
      +hslenL : {Nat.is_le(FT.FT.pow2(d), CS.CS.len(PK.FM(tb, j, rs)))
                 == True{} : Bool} =
        PK.pow2leL(d, tb, j, rs, hlenL)
      +efuel : {Nat.add(Nat.mul(1n+rm, 5n), 1n)
                 == Nat.add(5n, Nat.add(Nat.mul(rm, 5n), 1n)) : Nat} =
        Equal.sym(Nat, Nat.add(5n, Nat.add(Nat.mul(rm, 5n), 1n)),
          Nat.add(Nat.add(5n, Nat.mul(rm, 5n)), 1n),
          NatProof.NatPrf.add_assoc(5n, Nat.mul(rm, 5n), 1n))
      PK.block_elim(Nat.add(Nat.mul(rm, 5n), 1n), rm, d, a, words, tb, j, w, v,
        rs, efuel,
        PK.word_block(Nat.add(Nat.mul(rm, 5n), 1n), rm, d, a, aL, eaL, rs, tb,
          words, j, w, v, hw, hd, hlenL, hv, hjwW, hcap, hs, hslenL,
          Arr.Arr.dup(U32, aL)),
        bOut => storeB => e3 =>
          PK.pstore_transport(d, words, tb, rs,
            Fill.pack_go(Nat.add(Nat.mul(rm, 5n), 1n), 0, rm, Nat.add(1n, w), 0,
              (bOut, CS.CS.nth(PK.FM(tb, 1n+j, rs),
                Nat.mul(4n, Nat.add(1n, w))))),
            Fill.pack_go(Nat.add(Nat.mul(1n+rm, 5n), 1n), 0, 1n+rm, w, 0,
              (a, v)),
            Equal.sym(Array<U32>,
              Fill.pack_go(Nat.add(Nat.mul(1n+rm, 5n), 1n), 0, 1n+rm, w, 0,
                (a, v)),
              Fill.pack_go(Nat.add(Nat.mul(rm, 5n), 1n), 0, rm, Nat.add(1n, w),
                0, (bOut, CS.CS.nth(PK.FM(tb, 1n+j, rs),
                  Nat.mul(4n, Nat.add(1n, w))))), e3),
            PK.pack_loop(rm, d, bOut, bOut, {==}, rs, tb, words, Nat.add(1n, j),
              Nat.add(1n, w), CS.CS.nth(PK.FM(tb, 1n+j, rs),
                Nat.mul(4n, Nat.add(1n, w))),
              Equal.trans(Nat, Nat.add(1n, w), Nat.add(1n, Nat.add(tb, j)),
                Nat.add(tb, Nat.add(1n, j)),
                Equal.cong(Nat, Nat, z => Nat.add(1n, z), w,
                  Nat.add(tb, j), hw),
                Equal.sym(Nat, Nat.add(tb, Nat.add(1n, j)),
                  Nat.add(1n, Nat.add(tb, j)),
                  NatProof.NatPrf.add_succ(tb, j))),
              Equal.trans(Nat, Nat.add(Nat.add(1n, j), rm),
                Nat.add(1n, Nat.add(j, rm)), words, {==},
                Equal.trans(Nat, Nat.add(1n, Nat.add(j, rm)),
                  Nat.add(j, Nat.add(1n, rm)), words,
                  Equal.sym(Nat, Nat.add(j, Nat.add(1n, rm)),
                    Nat.add(1n, Nat.add(j, rm)),
                    NatProof.NatPrf.add_succ(j, rm)),
                  hjrest)),
              hd, hlenR, storeB, hcap, {==})))

# The entry point: the fill's first read gives the pair the loop starts from.
# `Fill.pack(a, tb, words)` is `pack_go(words*5+1, 0, words, tb, 0,
# Array.get(a, 4*tb))`; the `pre` hypothesis names that read pair.
def PK.pack_spec(+d: Nat, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    +rs: +List<U32>, +tb: Nat, +words: Nat, +v0: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlenR: {CS.CS.len(rs) == FT.FT.pow2(d) : Nat},
    +hs: CM.CM.Store(d, 0n, aL, rs),
    +hcap: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
              FT.FT.pow2(d)) == True{} : Bool},
    +hv: {v0 == CS.CS.nth(rs, Nat.mul(4n, tb)) : U32},
    pre: {Array.get(U32, a, U32.from_nat(Nat.mul(4n, tb))) == (aL, v0)
          : Array<U32> & U32}) ->
  CM.CM.Store(d, 0n, Fill.pack(a, tb, words), PK.FM(tb, words, rs)):
  +hs0 : CM.CM.Store(d, 0n, aL, PK.FM(tb, 0n, rs)) = hs
  +hloop : CM.CM.Store(d, 0n,
      Fill.pack_go(Nat.add(Nat.mul(words, 5n), 1n), 0, words, tb, 0, (a, v0)),
      PK.FM(tb, words, rs)) =
    PK.pack_loop(words, d, a, aL, eaL, rs, tb, words, 0n, tb, v0,
      Equal.sym(Nat, Nat.add(tb, 0n), tb, NatProof.NatPrf.add_zero(tb)),
      {==}, hd, hlenR, hs0, hcap, hv)
  +epair : {(a, v0) == (aL, v0) : Array<U32> & U32} =
    Equal.cong(Array<U32>, Array<U32> & U32, z => (z, v0), a, aL,
      Equal.sym(Array<U32>, aL, a, eaL))
  +econg : {Fill.pack_go(Nat.add(Nat.mul(words, 5n), 1n), 0, words, tb, 0,
              (a, v0))
            == Fill.pack_go(Nat.add(Nat.mul(words, 5n), 1n), 0, words, tb, 0,
                 (aL, v0)) : Array<U32>} =
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => Fill.pack_go(Nat.add(Nat.mul(words, 5n), 1n), 0, words, tb, 0, p),
      (a, v0), (aL, v0), epair)
  +h1 : CM.CM.Store(d, 0n,
      Fill.pack_go(Nat.add(Nat.mul(words, 5n), 1n), 0, words, tb, 0, (aL, v0)),
      PK.FM(tb, words, rs)) =
    CM.CM.store_transport(d, 0n,
      Fill.pack_go(Nat.add(Nat.mul(words, 5n), 1n), 0, words, tb, 0, (a, v0)),
      Fill.pack_go(Nat.add(Nat.mul(words, 5n), 1n), 0, words, tb, 0, (aL, v0)),
      PK.FM(tb, words, rs), econg, hloop)
  +eP : {Fill.pack(a, tb, words)
         == Fill.pack_go(Nat.add(Nat.mul(words, 5n), 1n), 0, words, tb, 0,
              (aL, v0)) : Array<U32>} =
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => Fill.pack_go(Nat.add(Nat.mul(words, 5n), 1n), 0, words, tb, 0, p),
      Array.get(U32, a, U32.from_nat(Nat.mul(4n, tb))), (aL, v0), pre)
  CM.CM.store_transport(d, 0n,
    Fill.pack_go(Nat.add(Nat.mul(words, 5n), 1n), 0, words, tb, 0, (aL, v0)),
    Fill.pack(a, tb, words), PK.FM(tb, words, rs),
    Equal.sym(Array<U32>, Fill.pack(a, tb, words),
      Fill.pack_go(Nat.add(Nat.mul(words, 5n), 1n), 0, words, tb, 0, (aL, v0)),
      eP), h1)
