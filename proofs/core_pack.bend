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
import ./nat.bend as NatProof
import ./core_fill.bend as FL
import ./core_dcount.bend as DC

def PK.step0(+f: Nat, +rest: Nat, +k: Nat, +acc: U32, a: Array<U32>, +v: U32) ->
  {Fill.pack_go(1n+f, 0, rest, k, acc, (a, v))
   == Fill.pack_go(f, 1, rest, k, v,
        Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, k), 1n))))
   : Array<U32>}:
  {==}

def PK.step1(+f: Nat, +rest: Nat, +k: Nat, +acc: U32, a: Array<U32>, +v: U32) ->
  {Fill.pack_go(1n+f, 1, rest, k, acc, (a, v))
   == Fill.pack_go(f, 2, rest, k, U32.or(acc, U32.shln(v, 8n)),
        Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, k), 2n))))
   : Array<U32>}:
  {==}

def PK.step2(+f: Nat, +rest: Nat, +k: Nat, +acc: U32, a: Array<U32>, +v: U32) ->
  {Fill.pack_go(1n+f, 2, rest, k, acc, (a, v))
   == Fill.pack_go(f, 3, rest, k, U32.or(acc, U32.shln(v, 16n)),
        Array.get(U32, a, U32.from_nat(Nat.add(Nat.mul(4n, k), 3n))))
   : Array<U32>}:
  {==}

def PK.step3(+f: Nat, +rest: Nat, +k: Nat, +acc: U32, a: Array<U32>, +v: U32) ->
  {Fill.pack_go(1n+f, 3, rest, k, acc, (a, v))
   == Fill.pack_go(f, 4, rest, k, 0,
        (Array.set(U32, a, U32.from_nat(k), U32.or(acc, U32.shln(v, 24n))), 0))
   : Array<U32>}:
  {==}

def PK.step4z(+f: Nat, +k: Nat, +acc: U32, a: Array<U32>, +v: U32) ->
  {Fill.pack_go(1n+f, 4, 0n, k, acc, (a, v)) == a : Array<U32>}:
  {==}

def PK.step4s(+f: Nat, +rm: Nat, +k: Nat, +acc: U32, a: Array<U32>, +v: U32) ->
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
