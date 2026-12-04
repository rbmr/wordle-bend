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
import ./core_region.bend as CR
import ./core_index.bend as IX
import ./fast_tbl.bend as FT
import ./classbound_nat.bend as CB
import ./core_store.bend as CM
import ./core_dcount.bend as DCD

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

# `j < 4` gives `a + j < a + 4`.
def PT.lt_add4(+a: Nat, +j: Nat,
    +hj: {Nat.is_lt(j, 4n) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, j), Nat.add(a, 4n)) == True{} : Bool}:
  BD.BD.is_lt_add_l(j, 4n, a, hj)

# `w < words` gives `1 + w <= words`.
def PT.succ_lt(+w: Nat, +words: Nat,
    +hw: {Nat.is_lt(w, words) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n, w), words) == True{} : Bool}:
  match w:
    case 0n:
      match words:
        case 0n:
          Empty.absurd({Nat.is_le(Nat.add(1n, 0n), 0n) == True{} : Bool},
            Logic.Proof.false_ne_true(hw))
        case 1n+wp:
          match wp:
            case 0n:
              {==}
            case 1n+wp2:
              {==}
    case 1n+wq:
      match words:
        case 0n:
          Empty.absurd({Nat.is_le(Nat.add(1n, 1n+wq), 0n) == True{} : Bool},
            Logic.Proof.false_ne_true(hw))
        case 1n+wp:
          PT.succ_lt(wq, wp, hw)

# `SmallFrom(b, n, rs)`: every cell `b .. b+n-1` is a byte.  This is the
# response window's own bound; `PT.Small` (the whole array) is too strong once
# the solver array holds other regions, so the fill proves this one instead.
def PT.SmallFrom(+b: Nat, +n: Nat, +rs: +List<U32>) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+r:
      +Sigma<{Arr.Arr.u32_zero_from(8n, CS.CS.nth(rs, b)) == True{} : Bool},
        _ => PT.SmallFrom(Nat.add(1n, b), r, rs)>

def PT.AllBytes(+tb: Nat, +words: Nat, +rs: +List<U32>) -> Data:
  PT.SmallFrom(Nat.mul(4n, tb), Nat.mul(words, 4n), rs)

# The window bound at one of its cells.
def PT.small_from_get(+n: Nat, +b: Nat, +rs: +List<U32>, +d: Nat,
    h: PT.SmallFrom(b, n, rs),
    +hd: {Nat.is_lt(d, n) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(8n, CS.CS.nth(rs, Nat.add(b, d))) == True{} : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {Arr.Arr.u32_zero_from(8n, CS.CS.nth(rs, Nat.add(b, d))) == True{}
         : Bool},
        NatProof.Nat.not_lt_zero(d, hd))
    case 1n+r:
      match d:
        case 0n:
          (hh, ht) = h
          Equal.trans(Bool,
            Arr.Arr.u32_zero_from(8n, CS.CS.nth(rs, Nat.add(b, 0n))),
            Arr.Arr.u32_zero_from(8n, CS.CS.nth(rs, b)),
            True{},
            Equal.cong(Nat, Bool,
              z => Arr.Arr.u32_zero_from(8n, CS.CS.nth(rs, z)),
              Nat.add(b, 0n), b, NatProof.NatPrf.add_zero(b)),
            hh)
        case 1n+dp:
          (hh, ht) = h
          +hd2 : {Nat.is_lt(dp, r) == True{} : Bool} = PT.lt_succ_inv(dp, r, hd)
          Equal.trans(Bool,
            Arr.Arr.u32_zero_from(8n, CS.CS.nth(rs, Nat.add(b, Nat.add(1n, dp)))),
            Arr.Arr.u32_zero_from(8n,
              CS.CS.nth(rs, Nat.add(Nat.add(1n, b), dp))),
            True{},
            Equal.cong(Nat, Bool,
              z => Arr.Arr.u32_zero_from(8n, CS.CS.nth(rs, z)),
              Nat.add(b, Nat.add(1n, dp)), Nat.add(Nat.add(1n, b), dp),
              NatProof.NatPrf.add_succ(b, dp)),
            PT.small_from_get(r, Nat.add(1n, b), rs, dp, ht, hd2))

def PT.slot_eq_0(+tb: Nat, +w: Nat, +ci: Nat,
    +e: {Nat.add(Nat.mul(w, 4n), 0n) == ci : Nat}) ->
  {Nat.mul(4n, Nat.add(tb, w)) == Nat.add(Nat.mul(4n, tb), ci) : Nat}:
  +ecw : {Nat.mul(4n, Nat.add(tb, w)) == Nat.mul(Nat.add(tb, w), 4n) : Nat} =
    IX.IX.mul4_comm(Nat.add(tb, w))
  +ect : {Nat.mul(4n, tb) == Nat.mul(tb, 4n) : Nat} = IX.IX.mul4_comm(tb)
  +es : {Nat.add(Nat.mul(Nat.add(tb, w), 4n), 0n)
         == Nat.add(Nat.mul(tb, 4n), ci) : Nat} =
    IX.IX.slot_split(tb, w, 0n, ci, e)
  Equal.trans(Nat, Nat.mul(4n, Nat.add(tb, w)),
    Nat.mul(Nat.add(tb, w), 4n), Nat.add(Nat.mul(4n, tb), ci),
    ecw,
    Equal.trans(Nat, Nat.mul(Nat.add(tb, w), 4n),
      Nat.add(Nat.mul(Nat.add(tb, w), 4n), 0n),
      Nat.add(Nat.mul(4n, tb), ci),
      Equal.sym(Nat, Nat.add(Nat.mul(Nat.add(tb, w), 4n), 0n),
        Nat.mul(Nat.add(tb, w), 4n),
        NatProof.NatPrf.add_zero(Nat.mul(Nat.add(tb, w), 4n))),
      Equal.trans(Nat, Nat.add(Nat.mul(Nat.add(tb, w), 4n), 0n),
        Nat.add(Nat.mul(tb, 4n), ci),
        Nat.add(Nat.mul(4n, tb), ci), es,
        Equal.cong(Nat, Nat, z => Nat.add(z, ci),
          Nat.mul(tb, 4n), Nat.mul(4n, tb), Equal.sym(Nat, Nat.mul(4n, tb),
            Nat.mul(tb, 4n), ect)))))

def PT.slot_eq_s(+tb: Nat, +w: Nat, +j: Nat, +ci: Nat,
    +e: {Nat.add(Nat.mul(w, 4n), j) == ci : Nat}) ->
  {Nat.add(Nat.mul(4n, Nat.add(tb, w)), j) == Nat.add(Nat.mul(4n, tb), ci) : Nat}:
  +ecw : {Nat.mul(4n, Nat.add(tb, w)) == Nat.mul(Nat.add(tb, w), 4n) : Nat} =
    IX.IX.mul4_comm(Nat.add(tb, w))
  +ect : {Nat.mul(4n, tb) == Nat.mul(tb, 4n) : Nat} = IX.IX.mul4_comm(tb)
  +es : {Nat.add(Nat.mul(Nat.add(tb, w), 4n), j)
         == Nat.add(Nat.mul(tb, 4n), ci) : Nat} =
    IX.IX.slot_split(tb, w, j, ci, e)
  Equal.trans(Nat, Nat.add(Nat.mul(4n, Nat.add(tb, w)), j),
    Nat.add(Nat.mul(Nat.add(tb, w), 4n), j),
    Nat.add(Nat.mul(4n, tb), ci),
    Equal.cong(Nat, Nat, z => Nat.add(z, j),
      Nat.mul(4n, Nat.add(tb, w)), Nat.mul(Nat.add(tb, w), 4n), ecw),
    Equal.trans(Nat, Nat.add(Nat.mul(Nat.add(tb, w), 4n), j),
      Nat.add(Nat.mul(tb, 4n), ci),
      Nat.add(Nat.mul(4n, tb), ci), es,
      Equal.cong(Nat, Nat, z => Nat.add(z, ci),
        Nat.mul(tb, 4n), Nat.mul(4n, tb), Equal.sym(Nat, Nat.mul(4n, tb),
          Nat.mul(tb, 4n), ect))))

# The four cells of word `tb + w` from the window bound.
def PT.small_j(+tb: Nat, +words: Nat, +rs: +List<U32>, +w: Nat, +j: Nat,
    h: PT.AllBytes(tb, words, rs),
    +hw: {Nat.is_lt(w, words) == True{} : Bool},
    +hj: {Nat.is_lt(j, 4n) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(8n,
     CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), j))) == True{}
   : Bool}:
  +hle : {Nat.is_le(Nat.add(1n, w), words) == True{} : Bool} =
    PT.succ_lt(w, words, hw)
  +hm : {Nat.mul(Nat.add(1n, w), 4n) == Nat.add(Nat.mul(w, 4n), 4n) : Nat} =
    NatProof.NatPrf.add_comm(4n, Nat.mul(w, 4n))
  +h4 : {Nat.is_le(Nat.add(Nat.mul(w, 4n), 4n), Nat.mul(words, 4n))
         == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.add(Nat.mul(w, 4n), 4n), Nat.mul(words, 4n)),
      Nat.is_le(Nat.mul(Nat.add(1n, w), 4n), Nat.mul(words, 4n)),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.mul(words, 4n)),
        Nat.add(Nat.mul(w, 4n), 4n), Nat.mul(Nat.add(1n, w), 4n),
        Equal.sym(Nat, Nat.mul(Nat.add(1n, w), 4n),
          Nat.add(Nat.mul(w, 4n), 4n), hm)),
      CB.CB.is_le_mul_l(Nat.add(1n, w), words, 4n, hle))
  +hd : {Nat.is_lt(Nat.add(Nat.mul(w, 4n), j), Nat.mul(words, 4n)) == True{}
         : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(Nat.mul(w, 4n), j),
      Nat.add(Nat.mul(w, 4n), 4n), Nat.mul(words, 4n),
      PT.lt_add4(Nat.mul(w, 4n), j, hj), h4)
  +esl : {Nat.add(Nat.mul(4n, Nat.add(tb, w)), j)
          == Nat.add(Nat.mul(4n, tb), Nat.add(Nat.mul(w, 4n), j)) : Nat} =
    PT.slot_eq_s(tb, w, j, Nat.add(Nat.mul(w, 4n), j), {==})
  Equal.trans(Bool,
    Arr.Arr.u32_zero_from(8n,
      CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), j))),
    Arr.Arr.u32_zero_from(8n,
      CS.CS.nth(rs, Nat.add(Nat.mul(4n, tb), Nat.add(Nat.mul(w, 4n), j)))),
    True{},
    Equal.cong(Nat, Bool, z => Arr.Arr.u32_zero_from(8n, CS.CS.nth(rs, z)),
      Nat.add(Nat.mul(4n, Nat.add(tb, w)), j),
      Nat.add(Nat.mul(4n, tb), Nat.add(Nat.mul(w, 4n), j)), esl),
    PT.small_from_get(Nat.mul(words, 4n), Nat.mul(4n, tb), rs,
      Nat.add(Nat.mul(w, 4n), j), h, hd))

# The four cells of word `tb + w` are below 256, from the window bound.
def PT.small0(+tb: Nat, +words: Nat, +rs: +List<U32>, +w: Nat,
    h: PT.AllBytes(tb, words, rs),
    +hw: {Nat.is_lt(w, words) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(8n,
     CS.CS.nth(rs, Nat.mul(4n, Nat.add(tb, w)))) == True{}
   : Bool}:
  Equal.trans(Bool,
    Arr.Arr.u32_zero_from(8n, CS.CS.nth(rs, Nat.mul(4n, Nat.add(tb, w)))),
    Arr.Arr.u32_zero_from(8n,
      CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 0n))),
    True{},
    Equal.cong(Nat, Bool, z => Arr.Arr.u32_zero_from(8n, CS.CS.nth(rs, z)),
      Nat.mul(4n, Nat.add(tb, w)), Nat.add(Nat.mul(4n, Nat.add(tb, w)), 0n),
      Equal.sym(Nat, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 0n),
        Nat.mul(4n, Nat.add(tb, w)),
        NatProof.NatPrf.add_zero(Nat.mul(4n, Nat.add(tb, w))))),
    PT.small_j(tb, words, rs, w, 0n, h, hw, {==}))

def PT.small1(+tb: Nat, +words: Nat, +rs: +List<U32>, +w: Nat,
    h: PT.AllBytes(tb, words, rs),
    +hw: {Nat.is_lt(w, words) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(8n,
     CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 1n))) == True{}
   : Bool}:
  PT.small_j(tb, words, rs, w, 1n, h, hw, {==})

def PT.small2(+tb: Nat, +words: Nat, +rs: +List<U32>, +w: Nat,
    h: PT.AllBytes(tb, words, rs),
    +hw: {Nat.is_lt(w, words) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(8n,
     CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 2n))) == True{}
   : Bool}:
  PT.small_j(tb, words, rs, w, 2n, h, hw, {==})

def PT.small3(+tb: Nat, +words: Nat, +rs: +List<U32>, +w: Nat,
    h: PT.AllBytes(tb, words, rs),
    +hw: {Nat.is_lt(w, words) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(8n,
     CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 3n))) == True{}
   : Bool}:
  PT.small_j(tb, words, rs, w, 3n, h, hw, {==})

# The four bytes of one packed word are its four response codes.  These are
# `FL.pack_byte0..3` at the exact `PK.PK.word_val` argument list.
def PT.byte0(+tb: Nat, +words: Nat, +w: Nat, +rs: +List<U32>,
    +h: PT.AllBytes(tb, words, rs),
    +hw: {Nat.is_lt(w, words) == True{} : Bool}) ->
  {Packed.byte(PK.PK.word_val(rs, Nat.add(tb, w)), 0) == CS.CS.nth(rs, Nat.mul(4n, Nat.add(tb, w)))
   : U32}:
  FL.FL.pack_byte0(CS.CS.nth(rs, Nat.mul(4n, Nat.add(tb, w))),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 1n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 2n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 3n)),
    PT.small0(tb, words, rs, w, h, hw), PT.small1(tb, words, rs, w, h, hw),
    PT.small2(tb, words, rs, w, h, hw), PT.small3(tb, words, rs, w, h, hw))

def PT.byte1(+tb: Nat, +words: Nat, +w: Nat, +rs: +List<U32>,
    +h: PT.AllBytes(tb, words, rs),
    +hw: {Nat.is_lt(w, words) == True{} : Bool}) ->
  {Packed.byte(PK.PK.word_val(rs, Nat.add(tb, w)), 1) == CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 1n))
   : U32}:
  FL.FL.pack_byte1(CS.CS.nth(rs, Nat.mul(4n, Nat.add(tb, w))),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 1n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 2n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 3n)),
    PT.small0(tb, words, rs, w, h, hw), PT.small1(tb, words, rs, w, h, hw),
    PT.small2(tb, words, rs, w, h, hw), PT.small3(tb, words, rs, w, h, hw))

def PT.byte2(+tb: Nat, +words: Nat, +w: Nat, +rs: +List<U32>,
    +h: PT.AllBytes(tb, words, rs),
    +hw: {Nat.is_lt(w, words) == True{} : Bool}) ->
  {Packed.byte(PK.PK.word_val(rs, Nat.add(tb, w)), 2) == CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 2n))
   : U32}:
  FL.FL.pack_byte2(CS.CS.nth(rs, Nat.mul(4n, Nat.add(tb, w))),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 1n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 2n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 3n)),
    PT.small0(tb, words, rs, w, h, hw), PT.small1(tb, words, rs, w, h, hw),
    PT.small2(tb, words, rs, w, h, hw), PT.small3(tb, words, rs, w, h, hw))

def PT.byte3(+tb: Nat, +words: Nat, +w: Nat, +rs: +List<U32>,
    +h: PT.AllBytes(tb, words, rs),
    +hw: {Nat.is_lt(w, words) == True{} : Bool}) ->
  {Packed.byte(PK.PK.word_val(rs, Nat.add(tb, w)), 3) == CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 3n))
   : U32}:
  FL.FL.pack_byte3(CS.CS.nth(rs, Nat.mul(4n, Nat.add(tb, w))),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 1n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 2n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 3n)),
    PT.small0(tb, words, rs, w, h, hw), PT.small1(tb, words, rs, w, h, hw),
    PT.small2(tb, words, rs, w, h, hw), PT.small3(tb, words, rs, w, h, hw))

# Read a byte back out of the filled model.  `tb + w` is the packed cell,
# `4*(tb+w)+j` its four source cells.
def PT.fm_byte0(+tb: Nat, +words: Nat, +w: Nat, +rs: +List<U32>,
    +h: PT.AllBytes(tb, words, rs),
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
    eb, PT.byte0(tb, words, w, rs, h, hw))

def PT.fm_byte1(+tb: Nat, +words: Nat, +w: Nat, +rs: +List<U32>,
    +h: PT.AllBytes(tb, words, rs),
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
    eb, PT.byte1(tb, words, w, rs, h, hw))

def PT.fm_byte2(+tb: Nat, +words: Nat, +w: Nat, +rs: +List<U32>,
    +h: PT.AllBytes(tb, words, rs),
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
    eb, PT.byte2(tb, words, w, rs, h, hw))

def PT.fm_byte3(+tb: Nat, +words: Nat, +w: Nat, +rs: +List<U32>,
    +h: PT.AllBytes(tb, words, rs),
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
    eb, PT.byte3(tb, words, w, rs, h, hw))

# ---------------------------------------------------------------------------
# The table predicate after the fill
# ---------------------------------------------------------------------------
#
# `PK.PK.pack_spec` gives the packed model `PK.PK.FM(tb, words, rs)` as the
# ghost list of the array the fill returns.  `DC.TblAt`/`DC.TblOkU` ask about
# the count machine's own index expressions
#
#   word  `(fb + ci) >> 2`      with `fb = 4*tb`
#   byte  `(fb + ci) & 3`
#
# so two bridges remain: `IX.word_index` gives the word as `tb + half(half ci)`,
# and `IX.and3_slot_j` gives the byte as the literal `mod4 ci = j`.  The cells
# themselves are the input response codes (`PT.RspCells` below), which the
# response fill writes; this file takes them as the fill's input predicate and
# does not assume anything about the table itself.

# `RspCells(tb, words, rs, idxs, ks)`: the fill's input array (its ghost list
# `rs`) holds, at the flat response slot `4*tb + ci` of every candidate, the
# code `ks[ci]`, and the candidate's slot lies inside the table region (`kn <
# 243`, `ci/4 < words`, `4*tb + ci < 2^d`).  This is the input contract of
# `Fill.pack`; the response layer establishes it from
# `base3(Feedback.feedback(G[g], C[ci]))`.
def PT.RspCells(+tb: Nat, +words: Nat, +d: Nat, +rs: +List<U32>,
    +idxs: +List<Nat>, +ks: +List<Nat>) -> Data:
  match idxs:
    case Nil{}:
      Unit
    case Con{ci, rest}:
      +Sigma<{CS.CS.nth(rs, Nat.add(Nat.mul(4n, tb), ci))
              == U32.from_nat(CR.CR.nnth(ks, ci)) : U32},
        _ => +Sigma<{Nat.is_lt(CR.CR.nnth(ks, ci), 243n) == True{} : Bool},
          _ => +Sigma<{Nat.is_lt(IX.IX.half(IX.IX.half(ci)), words)
                       == True{} : Bool},
            _ => +Sigma<{Nat.is_lt(Nat.add(Nat.mul(4n, tb), ci), FT.FT.pow2(d))
                         == True{} : Bool},
              _ => PT.RspCells(tb, words, d, rs, rest, ks)>>>>

# The fill's slot in the `Nat.mul(4n, ...)` order the byte lemmas use.
def PT.byte_at_go(+tb: Nat, +words: Nat, +w: Nat, +m: Nat, +ci: Nat, +kn: Nat,
    +rs: +List<U32>,
    h: PT.AllBytes(tb, words, rs),
    +hlen: {Nat.is_le(Nat.add(tb, words), CS.CS.len(rs)) == True{} : Bool},
    +hb: {Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, w)), 4n),
            CS.CS.len(rs)) == True{} : Bool},
    +hw: {Nat.is_lt(w, words) == True{} : Bool},
    +hm: {Nat.is_lt(m, 4n) == True{} : Bool},
    +hde: {Nat.add(Nat.mul(w, 4n), m) == ci : Nat},
    +hcode: {CS.CS.nth(rs, Nat.add(Nat.mul(4n, tb), ci))
             == U32.from_nat(kn) : U32}) ->
  {Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
     U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3))
   == U32.from_nat(kn) : U32}:
  match m:
    case 0n:
      +eb : {U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)
             == U32.from_nat(0n) : U32} = IX.IX.and3_slot_0(tb, w, ci, hde)
      +esl : {Nat.mul(4n, Nat.add(tb, w)) == Nat.add(Nat.mul(4n, tb), ci) : Nat} =
        PT.slot_eq_0(tb, w, ci, hde)
      Equal.trans(U32,
        Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
          U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)),
        Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
          U32.from_nat(0n)),
        U32.from_nat(kn),
        Equal.cong(U32, U32, z => Packed.byte(
          CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), z),
          U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3),
          U32.from_nat(0n), eb),
        Equal.trans(U32,
          Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
            U32.from_nat(0n)),
          CS.CS.nth(rs, Nat.add(Nat.mul(4n, tb), ci)),
          U32.from_nat(kn),
          Equal.trans(U32,
            Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
              U32.from_nat(0n)),
            CS.CS.nth(rs, Nat.mul(4n, Nat.add(tb, w))),
            CS.CS.nth(rs, Nat.add(Nat.mul(4n, tb), ci)),
            PT.fm_byte0(tb, words, w, rs, h, hlen, hb, hw),
            Equal.cong(Nat, U32, z => CS.CS.nth(rs, z),
              Nat.mul(4n, Nat.add(tb, w)), Nat.add(Nat.mul(4n, tb), ci), esl)),
          hcode))
    case 1n:
      +eb : {U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)
             == U32.from_nat(1n) : U32} = IX.IX.and3_slot_1(tb, w, ci, hde)
      +esl : {Nat.add(Nat.mul(4n, Nat.add(tb, w)), 1n)
              == Nat.add(Nat.mul(4n, tb), ci) : Nat} =
        PT.slot_eq_s(tb, w, 1n, ci, hde)
      Equal.trans(U32,
        Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
          U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)),
        Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
          U32.from_nat(1n)),
        U32.from_nat(kn),
        Equal.cong(U32, U32, z => Packed.byte(
          CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), z),
          U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3),
          U32.from_nat(1n), eb),
        Equal.trans(U32,
          Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
            U32.from_nat(1n)),
          CS.CS.nth(rs, Nat.add(Nat.mul(4n, tb), ci)),
          U32.from_nat(kn),
          Equal.trans(U32,
            Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
              U32.from_nat(1n)),
            CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 1n)),
            CS.CS.nth(rs, Nat.add(Nat.mul(4n, tb), ci)),
            PT.fm_byte1(tb, words, w, rs, h, hlen, hb, hw),
            Equal.cong(Nat, U32, z => CS.CS.nth(rs, z),
              Nat.add(Nat.mul(4n, Nat.add(tb, w)), 1n),
              Nat.add(Nat.mul(4n, tb), ci), esl)),
          hcode))
    case 2n:
      +eb : {U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)
             == U32.from_nat(2n) : U32} = IX.IX.and3_slot_2(tb, w, ci, hde)
      +esl : {Nat.add(Nat.mul(4n, Nat.add(tb, w)), 2n)
              == Nat.add(Nat.mul(4n, tb), ci) : Nat} =
        PT.slot_eq_s(tb, w, 2n, ci, hde)
      Equal.trans(U32,
        Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
          U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)),
        Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
          U32.from_nat(2n)),
        U32.from_nat(kn),
        Equal.cong(U32, U32, z => Packed.byte(
          CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), z),
          U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3),
          U32.from_nat(2n), eb),
        Equal.trans(U32,
          Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
            U32.from_nat(2n)),
          CS.CS.nth(rs, Nat.add(Nat.mul(4n, tb), ci)),
          U32.from_nat(kn),
          Equal.trans(U32,
            Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
              U32.from_nat(2n)),
            CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 2n)),
            CS.CS.nth(rs, Nat.add(Nat.mul(4n, tb), ci)),
            PT.fm_byte2(tb, words, w, rs, h, hlen, hb, hw),
            Equal.cong(Nat, U32, z => CS.CS.nth(rs, z),
              Nat.add(Nat.mul(4n, Nat.add(tb, w)), 2n),
              Nat.add(Nat.mul(4n, tb), ci), esl)),
          hcode))
    case 3n:
      +eb : {U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)
             == U32.from_nat(3n) : U32} = IX.IX.and3_slot_3(tb, w, ci, hde)
      +esl : {Nat.add(Nat.mul(4n, Nat.add(tb, w)), 3n)
              == Nat.add(Nat.mul(4n, tb), ci) : Nat} =
        PT.slot_eq_s(tb, w, 3n, ci, hde)
      Equal.trans(U32,
        Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
          U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)),
        Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
          U32.from_nat(3n)),
        U32.from_nat(kn),
        Equal.cong(U32, U32, z => Packed.byte(
          CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)), z),
          U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3),
          U32.from_nat(3n), eb),
        Equal.trans(U32,
          Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
            U32.from_nat(3n)),
          CS.CS.nth(rs, Nat.add(Nat.mul(4n, tb), ci)),
          U32.from_nat(kn),
          Equal.trans(U32,
            Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
              U32.from_nat(3n)),
            CS.CS.nth(rs, Nat.add(Nat.mul(4n, Nat.add(tb, w)), 3n)),
            CS.CS.nth(rs, Nat.add(Nat.mul(4n, tb), ci)),
            PT.fm_byte3(tb, words, w, rs, h, hlen, hb, hw),
            Equal.cong(Nat, U32, z => CS.CS.nth(rs, z),
              Nat.add(Nat.mul(4n, Nat.add(tb, w)), 3n),
              Nat.add(Nat.mul(4n, tb), ci), esl)),
          hcode))
    case 4n+q:
      Empty.absurd(
        {Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
           U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3))
         == U32.from_nat(kn) : U32},
        NatProof.Nat.not_lt_zero(q, hm))

# The byte of the filled word at the machine's byte index is the code.
def PT.byte_at(+tb: Nat, +words: Nat, +w: Nat, +m: Nat, +ci: Nat, +kn: Nat,
    +rs: +List<U32>,
    h: PT.AllBytes(tb, words, rs),
    +hlen: {Nat.is_le(Nat.add(tb, words), CS.CS.len(rs)) == True{} : Bool},
    +hcap: {Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
              CS.CS.len(rs)) == True{} : Bool},
    +hw: {Nat.is_lt(w, words) == True{} : Bool},
    +hm: {Nat.is_lt(m, 4n) == True{} : Bool},
    +hde: {Nat.add(Nat.mul(w, 4n), m) == ci : Nat},
    +hcode: {CS.CS.nth(rs, Nat.add(Nat.mul(4n, tb), ci))
             == U32.from_nat(kn) : U32}) ->
  {Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs), Nat.add(tb, w)),
     U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3))
   == U32.from_nat(kn) : U32}:
  +hwle : {Nat.is_le(w, words) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(w, words, hw)
  +hab : {Nat.is_le(Nat.add(tb, w), Nat.add(tb, words)) == True{} : Bool} =
    CB.CB.is_le_add(tb, tb, w, words, NatProof.Nat.is_le_refl(tb), hwle)
  +hmul : {Nat.is_le(Nat.mul(4n, Nat.add(tb, w)), Nat.mul(4n, Nat.add(tb, words)))
           == True{} : Bool} =
    CB.CB.is_le_mul_r(Nat.add(tb, w), Nat.add(tb, words), 4n, hab)
  +h4 : {Nat.is_le(4n, 4n) == True{} : Bool} = NatProof.Nat.is_le_refl(4n)
  +hab4 : {Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, w)), 4n),
             Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n)) == True{} : Bool} =
    CB.CB.is_le_add(Nat.mul(4n, Nat.add(tb, w)),
      Nat.mul(4n, Nat.add(tb, words)), 4n, 4n, hmul, h4)
  +hb : {Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, w)), 4n),
            CS.CS.len(rs)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(Nat.mul(4n, Nat.add(tb, w)), 4n),
      Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n), CS.CS.len(rs), hab4, hcap)
  PT.byte_at_go(tb, words, w, m, ci, kn, rs, h, hlen, hb, hw, hm, hde, hcode)

# The byte of the filled word at the machine's byte index is the code.

# One candidate's table cell, from the fill's model.
def PT.tbl_at(+tb: Nat, +words: Nat, +d: Nat, +rs: +List<U32>,
    +ci: Nat, +kn: Nat, +fb: U32,
    h: PT.AllBytes(tb, words, rs),
    +hefb: {fb == U32.from_nat(Nat.mul(4n, tb)) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(tb, words), CS.CS.len(rs)) == True{} : Bool},
    +hcap: {Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
              CS.CS.len(rs)) == True{} : Bool},
    +h768: {Nat.is_le(768n, tb) == True{} : Bool},
    +hcode: {CS.CS.nth(rs, Nat.add(Nat.mul(4n, tb), ci))
             == U32.from_nat(kn) : U32},
    +hsmall: {Nat.is_lt(kn, 243n) == True{} : Bool},
    +hw: {Nat.is_lt(IX.IX.half(IX.IX.half(ci)), words) == True{} : Bool},
    +hslot: {Nat.is_lt(Nat.add(Nat.mul(4n, tb), ci), FT.FT.pow2(d))
             == True{} : Bool}) ->
  DCD.DC.TblAt(fb, PK.PK.FM(tb, words, rs), ci, kn):
  # The machine's word index is `tb + half(half ci)`.
  +ewi : {U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n))
          == Nat.add(tb, IX.IX.half(IX.IX.half(ci))) : Nat} =
    Equal.trans(Nat,
      U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
      U32.to_nat(U32.shrn(U32.add(U32.from_nat(Nat.mul(4n, tb)),
        U32.from_nat(ci)), 2n)),
      Nat.add(tb, IX.IX.half(IX.IX.half(ci))),
      Equal.cong(U32, Nat, z => U32.to_nat(U32.shrn(z, 2n)),
        U32.add(fb, U32.from_nat(ci)),
        U32.add(U32.from_nat(Nat.mul(4n, tb)), U32.from_nat(ci)),
        Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(ci)), fb,
          U32.from_nat(Nat.mul(4n, tb)), hefb)),
      IX.IX.word_index(tb, ci, d, hd, hslot))
  # The word index is inside the table region.
  +hltW : {Nat.is_lt(Nat.add(tb, IX.IX.half(IX.IX.half(ci))),
             Nat.add(tb, words)) == True{} : Bool} =
    BD.BD.is_lt_add_l(IX.IX.half(IX.IX.half(ci)), words, tb, hw)
  +hltR : {Nat.is_lt(Nat.add(tb, IX.IX.half(IX.IX.half(ci))),
             CS.CS.len(rs)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(tb, IX.IX.half(IX.IX.half(ci))),
      Nat.add(tb, words), CS.CS.len(rs), hltW, hlen)
  +hlF : {Nat.is_lt(Nat.add(tb, IX.IX.half(IX.IX.half(ci))),
            CS.CS.len(PK.PK.FM(tb, words, rs))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(tb, IX.IX.half(IX.IX.half(ci))),
        CS.CS.len(PK.PK.FM(tb, words, rs))),
      Nat.is_lt(Nat.add(tb, IX.IX.half(IX.IX.half(ci))), CS.CS.len(rs)),
      True{},
      Equal.sym(Bool,
        Nat.is_lt(Nat.add(tb, IX.IX.half(IX.IX.half(ci))), CS.CS.len(rs)),
        Nat.is_lt(Nat.add(tb, IX.IX.half(IX.IX.half(ci))),
          CS.CS.len(PK.PK.FM(tb, words, rs))),
        Equal.cong(Nat, Bool, z => Nat.is_lt(
          Nat.add(tb, IX.IX.half(IX.IX.half(ci))), z),
          CS.CS.len(rs), CS.CS.len(PK.PK.FM(tb, words, rs)),
          Equal.sym(Nat, CS.CS.len(PK.PK.FM(tb, words, rs)), CS.CS.len(rs),
            PK.PK.fm_len(tb, words, rs)))),
      hltR)
  +hbound : {Nat.is_lt(U32.to_nat(U32.shrn(
      U32.add(fb, U32.from_nat(ci)), 2n)),
      CS.CS.len(PK.PK.FM(tb, words, rs))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
        CS.CS.len(PK.PK.FM(tb, words, rs))),
      Nat.is_lt(Nat.add(tb, IX.IX.half(IX.IX.half(ci))),
        CS.CS.len(PK.PK.FM(tb, words, rs))),
      True{},
      Equal.sym(Bool,
        Nat.is_lt(Nat.add(tb, IX.IX.half(IX.IX.half(ci))),
          CS.CS.len(PK.PK.FM(tb, words, rs))),
        Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
          CS.CS.len(PK.PK.FM(tb, words, rs))),
        Equal.cong(Nat, Bool, z => Nat.is_lt(z,
          CS.CS.len(PK.PK.FM(tb, words, rs))),
          Nat.add(tb, IX.IX.half(IX.IX.half(ci))),
          U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
          Equal.sym(Nat,
            U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
            Nat.add(tb, IX.IX.half(IX.IX.half(ci))), ewi))),
      hlF)
  # The byte is the code.
  +hba : {Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs),
             Nat.add(tb, IX.IX.half(IX.IX.half(ci)))),
            U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3))
          == U32.from_nat(kn) : U32} =
    PT.byte_at(tb, words, IX.IX.half(IX.IX.half(ci)), IX.IX.mod4(ci), ci, kn,
      rs, h, hlen, hcap, hw, IX.IX.mod4_lt4(ci), IX.IX.decomp(ci), hcode)
  +eaddfb : {U32.add(fb, U32.from_nat(ci))
             == U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)) : U32} =
    Equal.trans(U32,
      U32.add(fb, U32.from_nat(ci)),
      U32.add(U32.from_nat(Nat.mul(4n, tb)), U32.from_nat(ci)),
      U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)),
      Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(ci)), fb,
        U32.from_nat(Nat.mul(4n, tb)), hefb),
      Equal.trans(U32,
        U32.add(U32.from_nat(Nat.mul(4n, tb)), U32.from_nat(ci)),
        U32.from_nat(Nat.add(Nat.mul(4n, tb), ci)),
        U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)),
        FT.FT.u32_add_from_nat(Nat.mul(4n, tb), ci),
        Equal.cong(Nat, U32, z => U32.from_nat(z),
          Nat.add(Nat.mul(4n, tb), ci), Nat.add(Nat.mul(tb, 4n), ci),
          Equal.cong(Nat, Nat, z => Nat.add(z, ci), Nat.mul(4n, tb),
            Nat.mul(tb, 4n), IX.IX.mul4_comm(tb)))))
  +hidx : {CS.CS.nth(PK.PK.FM(tb, words, rs),
             U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)))
           == CS.CS.nth(PK.PK.FM(tb, words, rs),
             Nat.add(tb, IX.IX.half(IX.IX.half(ci)))) : U32} =
    Equal.cong(Nat, U32, z => CS.CS.nth(PK.PK.FM(tb, words, rs), z),
      U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
      Nat.add(tb, IX.IX.half(IX.IX.half(ci))), ewi)
  +hbyte : {Packed.byte(
      CS.CS.nth(PK.PK.FM(tb, words, rs),
        U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n))),
      U32.and(U32.add(fb, U32.from_nat(ci)), 3))
    == U32.from_nat(kn) : U32} =
    Equal.trans(U32,
      Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs),
        U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n))),
        U32.and(U32.add(fb, U32.from_nat(ci)), 3)),
      Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs),
        Nat.add(tb, IX.IX.half(IX.IX.half(ci)))),
        U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)),
      U32.from_nat(kn),
      Equal.trans(U32,
        Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs),
          U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n))),
          U32.and(U32.add(fb, U32.from_nat(ci)), 3)),
        Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs),
          Nat.add(tb, IX.IX.half(IX.IX.half(ci)))),
          U32.and(U32.add(fb, U32.from_nat(ci)), 3)),
        Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs),
          Nat.add(tb, IX.IX.half(IX.IX.half(ci)))),
          U32.and(U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), 3)),
        Equal.cong(U32, U32, z => Packed.byte(z,
          U32.and(U32.add(fb, U32.from_nat(ci)), 3)),
          CS.CS.nth(PK.PK.FM(tb, words, rs),
            U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n))),
          CS.CS.nth(PK.PK.FM(tb, words, rs),
            Nat.add(tb, IX.IX.half(IX.IX.half(ci)))), hidx),
        Equal.cong(U32, U32,
          z => Packed.byte(CS.CS.nth(PK.PK.FM(tb, words, rs),
            Nat.add(tb, IX.IX.half(IX.IX.half(ci)))), U32.and(z, 3)),
          U32.add(fb, U32.from_nat(ci)),
          U32.from_nat(Nat.add(Nat.mul(tb, 4n), ci)), eaddfb)),
      hba)
  +hsmall2 : {Nat.is_lt(kn, 256n) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(kn, 243n, 256n, hsmall, {==})
  +habove : {Nat.is_le(768n, U32.to_nat(U32.shrn(
      U32.add(fb, U32.from_nat(ci)), 2n))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(768n, U32.to_nat(U32.shrn(
        U32.add(fb, U32.from_nat(ci)), 2n))),
      Nat.is_le(768n, Nat.add(tb, IX.IX.half(IX.IX.half(ci)))),
      True{},
      Equal.sym(Bool,
        Nat.is_le(768n, Nat.add(tb, IX.IX.half(IX.IX.half(ci)))),
        Nat.is_le(768n, U32.to_nat(U32.shrn(
          U32.add(fb, U32.from_nat(ci)), 2n))),
        Equal.cong(Nat, Bool, z => Nat.is_le(768n, z),
          Nat.add(tb, IX.IX.half(IX.IX.half(ci))),
          U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
          Equal.sym(Nat,
            U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
            Nat.add(tb, IX.IX.half(IX.IX.half(ci))), ewi))),
      NatProof.Nat.is_le_trans(768n, tb,
        Nat.add(tb, IX.IX.half(IX.IX.half(ci))), h768,
        CR.CR.le_add_self(tb, IX.IX.half(IX.IX.half(ci)))))
  (hbound, (hbyte, (hsmall2, habove)))

# The whole candidate set: `TblOkU` for the filled model.
def PT.tbl_ok(+tb: Nat, +words: Nat, +d: Nat, +rs: +List<U32>,
    +idxs: +List<Nat>, +ks: +List<Nat>, +fb: U32,
    +h: PT.AllBytes(tb, words, rs),
    +hefb: {fb == U32.from_nat(Nat.mul(4n, tb)) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(tb, words), CS.CS.len(rs)) == True{} : Bool},
    +hcap: {Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
              CS.CS.len(rs)) == True{} : Bool},
    +h768: {Nat.is_le(768n, tb) == True{} : Bool},
    +hr: PT.RspCells(tb, words, d, rs, idxs, ks)) ->
  DCD.DC.TblOkU(fb, PK.PK.FM(tb, words, rs), idxs, ks):
  match idxs:
    case Nil{}:
      Unit{}
    case Con{ci, rest}:
      (hcode, (hsmall, (hw, (hslot, hrtail)))) = hr
      (PT.tbl_at(tb, words, d, rs, ci, CR.CR.nnth(ks, ci), fb, h, hefb, hd,
        hlen, hcap, h768, hcode, hsmall, hw, hslot),
       PT.tbl_ok(tb, words, d, rs, rest, ks, fb, h, hefb, hd, hlen, hcap,
         h768, hrtail))

# The code-space bound over the candidate set.
def PT.code_lt(+tb: Nat, +words: Nat, +d: Nat, +rs: +List<U32>,
    +idxs: +List<Nat>, +ks: +List<Nat>,
    +hr: PT.RspCells(tb, words, d, rs, idxs, ks)) ->
  DCD.DC.CodeLt(idxs, ks):
  match idxs:
    case Nil{}:
      Unit{}
    case Con{ci, rest}:
      (hcode, (hsmall, (hw, (hslot, hrtail)))) = hr
      (hsmall, PT.code_lt(tb, words, d, rs, rest, ks, hrtail))

# The fill's own theorem: it establishes the packed model, `TblOkU` and
# `CodeLt` from the response cells.  This is item 2's statement: the code that
# builds the packed table (`Fill.pack`) leaves a table the count machine can
# read, and no hypothesis is assumed about the table itself.
def PT.fill_spec(+d: Nat, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    +rs: +List<U32>, +tb: Nat, +words: Nat, +v0: U32,
    +idxs: +List<Nat>, +ks: +List<Nat>, +fb: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlenR: {CS.CS.len(rs) == FT.FT.pow2(d) : Nat},
    hs: CM.CM.Store(d, 0n, aL, rs),
    +hcapLt: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
                FT.FT.pow2(d)) == True{} : Bool},
    +hv: {v0 == CS.CS.nth(rs, Nat.mul(4n, tb)) : U32},
    pre: {Array.get(U32, a, U32.from_nat(Nat.mul(4n, tb))) == (aL, v0)
          : Array<U32> & U32},
    +h: PT.AllBytes(tb, words, rs),
    +hefb: {fb == U32.from_nat(Nat.mul(4n, tb)) : U32},
    +h768: {Nat.is_le(768n, tb) == True{} : Bool},
    +hr: PT.RspCells(tb, words, d, rs, idxs, ks)) ->
  CM.CM.Store(d, 0n, Fill.pack(a, tb, words), PK.PK.FM(tb, words, rs))
  & (DCD.DC.TblOkU(fb, PK.PK.FM(tb, words, rs), idxs, ks)
     & DCD.DC.CodeLt(idxs, ks)):
  +hcap : {Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
             CS.CS.len(rs)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n), CS.CS.len(rs)),
      Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n), FT.FT.pow2(d)),
      True{},
      Equal.sym(Bool,
        Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n), FT.FT.pow2(d)),
        Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n), CS.CS.len(rs)),
        Equal.cong(Nat, Bool, z => Nat.is_le(
          Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n), z),
          FT.FT.pow2(d), CS.CS.len(rs),
          Equal.sym(Nat, CS.CS.len(rs), FT.FT.pow2(d), hlenR))),
      NatProof.Nat.is_le_of_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
        FT.FT.pow2(d), hcapLt))
  (PK.PK.pack_spec(d, a, aL, eaL, rs, tb, words, v0, hd, hlenR, hs, hcapLt,
     hv, pre),
   (PT.tbl_ok(tb, words, d, rs, idxs, ks, fb, h, hefb, hd,
      NatProof.Nat.is_le_of_lt(Nat.add(tb, words), CS.CS.len(rs),
        NatProof.Nat.is_lt_le_trans(Nat.add(tb, words),
          Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n), CS.CS.len(rs),
          NatProof.Nat.is_le_lt_trans(Nat.add(tb, words),
            Nat.mul(4n, Nat.add(tb, words)),
            Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
            PK.PK.le4(Nat.add(tb, words)),
            PK.PK.lt_self_add4(Nat.mul(4n, Nat.add(tb, words)))),
          hcap)),
      hcap, h768, hr),
    PT.code_lt(tb, words, d, rs, idxs, ks, hr)))
