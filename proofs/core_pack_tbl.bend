# Byte and slot facts for the packed table fill.
#
# `proofs/core_pack.bend` proves the fill's ghost model `PK.PK.FM`: the first
# `words` cells are `PK.PK.word_val` of the response list, the rest are unchanged.
# This file reads the bytes back out of that model.  It is the list-level half
# of `DC.TblOkU`: the machine's own `U32` shift/mask indices are the separate
# index bridge.
import Base
import ../src/core/packed.bend as Packed
import ../src/core/fill.bend as Fill
import ./core_list.bend as CS
import ./core_nat.bend as CN
import ./nat.bend as NatProof
import ./logic.bend as Logic
import ./array.bend as Arr
import ./core_fill.bend as FL
import ./core_bound.bend as BD
import ./core_pack.bend as PK

# Every response cell is at most 255, i.e. its top 24 bits are zero.  This is
# the bound the pack's byte extraction needs; the response layer
# (`cell = base3(feedback) < 243`) establishes it.
def PT.Small(+rs: +List<U32>) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{+h, +t}:
      +Sigma<{Arr.Arr.u32_zero_from(8n, h) == True{} : Bool},
        _ => PT.Small(t)>

def PT.lt_succ_inv(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(1n+a, 1n+b) == True{} : Bool}) ->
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
      h

def PT.small_nth(+rs: +List<U32>, +i: Nat, h: PT.Small(rs),
    +hlt: {Nat.is_lt(i, CS.CS.len(rs)) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(8n, CS.CS.nth(rs, i)) == True{} : Bool}:
  match rs:
    case Nil{}:
      Empty.absurd(
        {Arr.Arr.u32_zero_from(8n, CS.CS.nth(Nil{}, i)) == True{} : Bool},
        NatProof.Nat.not_lt_zero(i, hlt))
    case Con{x, rest}:
      match i:
        case 0n:
          (hh, ht) = h
          hh
        case 1n+p:
          (hh, ht) = h
          +hltp : {Nat.is_lt(p, CS.CS.len(rest)) == True{} : Bool} =
            PT.lt_succ_inv(p, CS.CS.len(rest), hlt)
          PT.small_nth(rest, p, ht, hltp)

# The four cells of word `x = tb + w` are below 256, given the whole response
# list is and the word's four slots fit in it.
def PT.small0(+rs: +List<U32>, +x: Nat, h: PT.Small(rs),
    +hb: {Nat.is_le(Nat.add(Nat.mul(4n, x), 4n), CS.CS.len(rs)) == True{}
          : Bool}) ->
  {Arr.Arr.u32_zero_from(8n, CS.CS.nth(rs, Nat.mul(4n, x))) == True{} : Bool}:
  +hlt : {Nat.is_lt(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), 4n))
          == True{} : Bool} = PK.PK.lt_self_add4(Nat.mul(4n, x))
  +hgt : {Nat.is_lt(Nat.mul(4n, x), CS.CS.len(rs)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), 4n),
      CS.CS.len(rs), hlt, hb)
  PT.small_nth(rs, Nat.mul(4n, x), h, hgt)

def PT.small1(+rs: +List<U32>, +x: Nat, h: PT.Small(rs),
    +hb: {Nat.is_le(Nat.add(Nat.mul(4n, x), 4n), CS.CS.len(rs)) == True{}
          : Bool}) ->
  {Arr.Arr.u32_zero_from(8n,
     CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 1n))) == True{} : Bool}:
  +hlt : {Nat.is_lt(Nat.add(Nat.mul(4n, x), 1n),
            Nat.add(Nat.mul(4n, x), 4n)) == True{} : Bool} =
    BD.BD.is_lt_add_l(1n, 4n, Nat.mul(4n, x), {==})
  +hgt : {Nat.is_lt(Nat.add(Nat.mul(4n, x), 1n), CS.CS.len(rs))
        == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(Nat.mul(4n, x), 1n),
      Nat.add(Nat.mul(4n, x), 4n), CS.CS.len(rs), hlt, hb)
  PT.small_nth(rs, Nat.add(Nat.mul(4n, x), 1n), h, hgt)

def PT.small2(+rs: +List<U32>, +x: Nat, h: PT.Small(rs),
    +hb: {Nat.is_le(Nat.add(Nat.mul(4n, x), 4n), CS.CS.len(rs)) == True{}
          : Bool}) ->
  {Arr.Arr.u32_zero_from(8n,
     CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 2n))) == True{} : Bool}:
  +hlt : {Nat.is_lt(Nat.add(Nat.mul(4n, x), 2n),
            Nat.add(Nat.mul(4n, x), 4n)) == True{} : Bool} =
    BD.BD.is_lt_add_l(2n, 4n, Nat.mul(4n, x), {==})
  +hgt : {Nat.is_lt(Nat.add(Nat.mul(4n, x), 2n), CS.CS.len(rs))
        == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(Nat.mul(4n, x), 2n),
      Nat.add(Nat.mul(4n, x), 4n), CS.CS.len(rs), hlt, hb)
  PT.small_nth(rs, Nat.add(Nat.mul(4n, x), 2n), h, hgt)

def PT.small3(+rs: +List<U32>, +x: Nat, h: PT.Small(rs),
    +hb: {Nat.is_le(Nat.add(Nat.mul(4n, x), 4n), CS.CS.len(rs)) == True{}
          : Bool}) ->
  {Arr.Arr.u32_zero_from(8n,
     CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 3n))) == True{} : Bool}:
  +hlt : {Nat.is_lt(Nat.add(Nat.mul(4n, x), 3n),
            Nat.add(Nat.mul(4n, x), 4n)) == True{} : Bool} =
    BD.BD.is_lt_add_l(3n, 4n, Nat.mul(4n, x), {==})
  +hgt : {Nat.is_lt(Nat.add(Nat.mul(4n, x), 3n), CS.CS.len(rs))
        == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(Nat.mul(4n, x), 3n),
      Nat.add(Nat.mul(4n, x), 4n), CS.CS.len(rs), hlt, hb)
  PT.small_nth(rs, Nat.add(Nat.mul(4n, x), 3n), h, hgt)

# The four bytes of one packed word are its four response codes.  These are
# `FL.pack_byte0..3` at the exact `PK.PK.word_val` argument list.
def PT.byte0(+rs: +List<U32>, +x: Nat, +h: PT.Small(rs),
    +hb: {Nat.is_le(Nat.add(Nat.mul(4n, x), 4n), CS.CS.len(rs)) == True{}
          : Bool}) ->
  {Packed.byte(PK.PK.word_val(rs, x), 0) == CS.CS.nth(rs, Nat.mul(4n, x))
   : U32}:
  FL.FL.pack_byte0(CS.CS.nth(rs, Nat.mul(4n, x)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 1n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 2n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 3n)),
    PT.small0(rs, x, h, hb), PT.small1(rs, x, h, hb),
    PT.small2(rs, x, h, hb), PT.small3(rs, x, h, hb))

def PT.byte1(+rs: +List<U32>, +x: Nat, +h: PT.Small(rs),
    +hb: {Nat.is_le(Nat.add(Nat.mul(4n, x), 4n), CS.CS.len(rs)) == True{}
          : Bool}) ->
  {Packed.byte(PK.PK.word_val(rs, x), 1) == CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 1n))
   : U32}:
  FL.FL.pack_byte1(CS.CS.nth(rs, Nat.mul(4n, x)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 1n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 2n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 3n)),
    PT.small0(rs, x, h, hb), PT.small1(rs, x, h, hb),
    PT.small2(rs, x, h, hb), PT.small3(rs, x, h, hb))

def PT.byte2(+rs: +List<U32>, +x: Nat, +h: PT.Small(rs),
    +hb: {Nat.is_le(Nat.add(Nat.mul(4n, x), 4n), CS.CS.len(rs)) == True{}
          : Bool}) ->
  {Packed.byte(PK.PK.word_val(rs, x), 2) == CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 2n))
   : U32}:
  FL.FL.pack_byte2(CS.CS.nth(rs, Nat.mul(4n, x)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 1n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 2n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 3n)),
    PT.small0(rs, x, h, hb), PT.small1(rs, x, h, hb),
    PT.small2(rs, x, h, hb), PT.small3(rs, x, h, hb))

def PT.byte3(+rs: +List<U32>, +x: Nat, +h: PT.Small(rs),
    +hb: {Nat.is_le(Nat.add(Nat.mul(4n, x), 4n), CS.CS.len(rs)) == True{}
          : Bool}) ->
  {Packed.byte(PK.PK.word_val(rs, x), 3) == CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 3n))
   : U32}:
  FL.FL.pack_byte3(CS.CS.nth(rs, Nat.mul(4n, x)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 1n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 2n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, x), 3n)),
    PT.small0(rs, x, h, hb), PT.small1(rs, x, h, hb),
    PT.small2(rs, x, h, hb), PT.small3(rs, x, h, hb))

# Read a byte back out of the filled model.  `tb + w` is the packed cell,
# `4*(tb+w)+j` its four source cells.
def PT.fm_byte0(+tb: Nat, +words: Nat, +w: Nat, +rs: +List<U32>,
    +h: PT.Small(rs),
    +hlen: {Nat.is_le(Nat.add(tb, words), CS.CS.len(rs)) == True{} : Bool},
    +hb: {Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, w)), 4n),
            CS.CS.len(rs)) == True{} : Bool},
    +hw: {Nat.is_lt(w, words) == True{} : Bool}) ->
  {Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), 0)
   == CS.CS.nth(rs, Nat.mul(4n, Nat.add(tb, w))) : U32}:
  +e : {CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w))
        == PK.PK.word_val(rs, Nat.add(tb, w)) : U32} =
    PK.PK.fm_below(tb, words, w, rs, hlen, hw)
  +eb : {Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), 0)
         == Packed.byte(PK.PK.word_val(rs, Nat.add(tb, w)), 0) : U32} =
    Equal.cong(U32, U32, z => Packed.byte(z, 0),
      CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
      PK.PK.word_val(rs, Nat.add(tb, w)), e)
  Equal.trans(U32,
    Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), 0),
    Packed.byte(PK.PK.word_val(rs, Nat.add(tb, w)), 0),
    CS.CS.nth(rs, Nat.mul(4n, Nat.add(tb, w))),
    eb, PT.byte0(rs, Nat.add(tb, w), h, hb))

def PT.fm_byte1(+tb: Nat, +words: Nat, +w: Nat, +rs: +List<U32>,
    +h: PT.Small(rs),
    +hlen: {Nat.is_le(Nat.add(tb, words), CS.CS.len(rs)) == True{} : Bool},
    +hb: {Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, w)), 4n),
            CS.CS.len(rs)) == True{} : Bool},
    +hw: {Nat.is_lt(w, words) == True{} : Bool}) ->
  {Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), 1)
   == CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 1n)) : U32}:
  +e : {CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w))
        == PK.PK.word_val(rs, Nat.add(tb, w)) : U32} =
    PK.PK.fm_below(tb, words, w, rs, hlen, hw)
  +eb : {Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), 1)
         == Packed.byte(PK.PK.word_val(rs, Nat.add(tb, w)), 1) : U32} =
    Equal.cong(U32, U32, z => Packed.byte(z, 1),
      CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
      PK.PK.word_val(rs, Nat.add(tb, w)), e)
  Equal.trans(U32,
    Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), 1),
    Packed.byte(PK.PK.word_val(rs, Nat.add(tb, w)), 1),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 1n)),
    eb, PT.byte1(rs, Nat.add(tb, w), h, hb))

def PT.fm_byte2(+tb: Nat, +words: Nat, +w: Nat, +rs: +List<U32>,
    +h: PT.Small(rs),
    +hlen: {Nat.is_le(Nat.add(tb, words), CS.CS.len(rs)) == True{} : Bool},
    +hb: {Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, w)), 4n),
            CS.CS.len(rs)) == True{} : Bool},
    +hw: {Nat.is_lt(w, words) == True{} : Bool}) ->
  {Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), 2)
   == CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 2n)) : U32}:
  +e : {CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w))
        == PK.PK.word_val(rs, Nat.add(tb, w)) : U32} =
    PK.PK.fm_below(tb, words, w, rs, hlen, hw)
  +eb : {Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), 2)
         == Packed.byte(PK.PK.word_val(rs, Nat.add(tb, w)), 2) : U32} =
    Equal.cong(U32, U32, z => Packed.byte(z, 2),
      CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
      PK.PK.word_val(rs, Nat.add(tb, w)), e)
  Equal.trans(U32,
    Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), 2),
    Packed.byte(PK.PK.word_val(rs, Nat.add(tb, w)), 2),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 2n)),
    eb, PT.byte2(rs, Nat.add(tb, w), h, hb))

def PT.fm_byte3(+tb: Nat, +words: Nat, +w: Nat, +rs: +List<U32>,
    +h: PT.Small(rs),
    +hlen: {Nat.is_le(Nat.add(tb, words), CS.CS.len(rs)) == True{} : Bool},
    +hb: {Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, w)), 4n),
            CS.CS.len(rs)) == True{} : Bool},
    +hw: {Nat.is_lt(w, words) == True{} : Bool}) ->
  {Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), 3)
   == CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 3n)) : U32}:
  +e : {CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w))
        == PK.PK.word_val(rs, Nat.add(tb, w)) : U32} =
    PK.PK.fm_below(tb, words, w, rs, hlen, hw)
  +eb : {Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), 3)
         == Packed.byte(PK.PK.word_val(rs, Nat.add(tb, w)), 3) : U32} =
    Equal.cong(U32, U32, z => Packed.byte(z, 3),
      CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
      PK.PK.word_val(rs, Nat.add(tb, w)), e)
  Equal.trans(U32,
    Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), 3),
    Packed.byte(PK.PK.word_val(rs, Nat.add(tb, w)), 3),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 3n)),
    eb, PT.byte3(rs, Nat.add(tb, w), h, hb))
