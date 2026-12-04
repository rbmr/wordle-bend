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

# The four source codes of word `k` packed into one word.  This is exactly
# `Fill.pack4` of the response cells of the original table.
def PK.word_val(+rs: +List<U32>, +k: Nat) -> U32:
  Fill.pack4(CS.CS.nth(rs, Nat.mul(4n, k)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, k), 1n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, k), 2n)),
    CS.CS.nth(rs, Nat.add(Nat.mul(4n, k), 3n)))

# The model after packing the first `k` words: cells `0..k-1` are the packed
# words, every cell from `k` on is still the original response code.
def PK.FM(+k: Nat, +rs: +List<U32>) -> +List<U32>:
  match k:
    case 0n:
      rs
    case 1n+p:
      CS.CS.set(PK.FM(p, rs), p, PK.word_val(rs, p))

def PK.fm_len(+k: Nat, +rs: +List<U32>) ->
  {CS.CS.len(PK.FM(k, rs)) == CS.CS.len(rs) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat, CS.CS.len(PK.FM(1n+p, rs)),
        CS.CS.len(PK.FM(p, rs)), CS.CS.len(rs),
        CS.CS.len_set(PK.FM(p, rs), p, PK.word_val(rs, p)),
        PK.fm_len(p, rs))

# A cell at or after the packed prefix is still the original response code.
def PK.fm_above(+k: Nat, +i: Nat, +rs: +List<U32>,
    +h: {Nat.is_le(k, i) == True{} : Bool}) ->
  {CS.CS.nth(PK.FM(k, rs), i) == CS.CS.nth(rs, i) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +hlt : {Nat.is_lt(p, i) == True{} : Bool} =
        CN.core_nat_lt_of_le_succ(p, i, h)
      +hne : {Nat.is_eq(p, i) == False{} : Bool} =
        SN.SN.nat_is_eq_false_of_lt(p, i, hlt)
      +hle : {Nat.is_le(p, i) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(p, i, hlt)
      Equal.trans(U32,
        CS.CS.nth(CS.CS.set(PK.FM(p, rs), p, PK.word_val(rs, p)), i),
        CS.CS.nth(PK.FM(p, rs), i),
        CS.CS.nth(rs, i),
        CS.CS.nth_set_diff(PK.FM(p, rs), p, i, PK.word_val(rs, p), hne),
        PK.fm_above(p, i, rs, hle))
