# The candidate pass's ghost updates.
#
# `LP.CInv` carries the processed prefix as `tl == passL(take(ni, selN), Nil)`.
# One candidate step appends the code at position `ni`, so the prefix grows by
# `snoc`.  The lemmas here are the two ghost facts of that step:
#
# * `LP.take_next`: `add(c, tl)` is `passL(take(1+ni, selN), Nil)` when `c` is
#   the code at position `ni` of `selN`;
# * `LP.t_step`: the machine's counter `t + (1 - v)` is the length of the new
#   list, with `v` the count cell's value (`to_u32(mem(c, cl))`).
#
# Both are stated over the ghost lists only; no array or machine term appears.
import Base
import ../src/core/dcount.bend as DCount
import ./core_list.bend as CS
import ./core_nat.bend as CN
import ./core_arith.bend as CA
import ./core_region.bend as CR
import ./core_natlist.bend as CNL
import ./core_distinct.bend as DD
import ./core_dcount.bend as CoreDC
import ./nat.bend as NatProof
import ./fast_tbl.bend as FT

# `take` of one more code is `snoc` of the code at the cursor.
def LP.take_next(+ni: Nat, +selN: +List<Nat>,
    +hn: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool}) ->
  {DD.DD.take(Nat.add(1n, ni), selN)
   == CR.CR.snoc(CR.CR.nnth(selN, ni), DD.DD.take(ni, selN))
   : +List<Nat>}:
  DD.DD.take_snoc(ni, selN, hn)

# One candidate's append is the next prefix of the first-occurrence pass.
def LP.take_pass(+c: Nat, +ni: Nat, +selN: +List<Nat>, +tl: +List<Nat>,
    +hc: {c == CR.CR.nnth(selN, ni) : Nat},
    +hpass: {tl == DD.DD.passL(DD.DD.take(ni, selN), Nil{}) : +List<Nat>},
    +hn: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool}) ->
  {DD.DD.add(c, tl)
   == DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}) : +List<Nat>}:
  +etake : {DD.DD.take(Nat.add(1n, ni), selN)
            == CR.CR.snoc(CR.CR.nnth(selN, ni), DD.DD.take(ni, selN))
            : +List<Nat>} = LP.take_next(ni, selN, hn)
  +epl : {DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{})
          == DD.DD.passL(
               CR.CR.snoc(CR.CR.nnth(selN, ni), DD.DD.take(ni, selN)),
               Nil{}) : +List<Nat>} =
    Equal.cong(+List<Nat>, +List<Nat>,
      z => DD.DD.passL(z, Nil{}),
      DD.DD.take(Nat.add(1n, ni), selN),
      CR.CR.snoc(CR.CR.nnth(selN, ni), DD.DD.take(ni, selN)), etake)
  +esnoc : {DD.DD.passL(
              CR.CR.snoc(CR.CR.nnth(selN, ni), DD.DD.take(ni, selN)), Nil{})
            == DD.DD.add(CR.CR.nnth(selN, ni),
                 DD.DD.passL(DD.DD.take(ni, selN), Nil{})) : +List<Nat>} =
    DD.DD.passL_snoc(CR.CR.nnth(selN, ni), DD.DD.take(ni, selN), Nil{})
  +epass : {DD.DD.passL(DD.DD.take(ni, selN), Nil{}) == tl : +List<Nat>} =
    Equal.sym(+List<Nat>, tl,
      DD.DD.passL(DD.DD.take(ni, selN), Nil{}), hpass)
  +eadd : {DD.DD.add(CR.CR.nnth(selN, ni),
              DD.DD.passL(DD.DD.take(ni, selN), Nil{}))
           == DD.DD.add(c, tl) : +List<Nat>} =
    Equal.trans(+List<Nat>,
      DD.DD.add(CR.CR.nnth(selN, ni),
        DD.DD.passL(DD.DD.take(ni, selN), Nil{})),
      DD.DD.add(c, DD.DD.passL(DD.DD.take(ni, selN), Nil{})),
      DD.DD.add(c, tl),
      Equal.cong(Nat, +List<Nat>,
        z => DD.DD.add(z, DD.DD.passL(DD.DD.take(ni, selN), Nil{})),
        CR.CR.nnth(selN, ni), c,
        Equal.sym(Nat, c, CR.CR.nnth(selN, ni), hc)),
      Equal.cong(+List<Nat>, +List<Nat>, z => DD.DD.add(c, z),
        DD.DD.passL(DD.DD.take(ni, selN), Nil{}), tl, epass))
  Equal.trans(+List<Nat>, DD.DD.add(c, tl),
    DD.DD.add(CR.CR.nnth(selN, ni),
      DD.DD.passL(DD.DD.take(ni, selN), Nil{})),
    DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}),
    Equal.sym(+List<Nat>,
      DD.DD.add(CR.CR.nnth(selN, ni),
        DD.DD.passL(DD.DD.take(ni, selN), Nil{})),
      DD.DD.add(c, tl), eadd),
    Equal.trans(+List<Nat>,
      DD.DD.add(CR.CR.nnth(selN, ni),
        DD.DD.passL(DD.DD.take(ni, selN), Nil{})),
      DD.DD.passL(
        CR.CR.snoc(CR.CR.nnth(selN, ni), DD.DD.take(ni, selN)), Nil{}),
      DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}),
      Equal.sym(+List<Nat>,
        DD.DD.passL(
          CR.CR.snoc(CR.CR.nnth(selN, ni), DD.DD.take(ni, selN)), Nil{}),
        DD.DD.add(CR.CR.nnth(selN, ni),
          DD.DD.passL(DD.DD.take(ni, selN), Nil{})), esnoc),
      Equal.sym(+List<Nat>,
        DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}),
        DD.DD.passL(
          CR.CR.snoc(CR.CR.nnth(selN, ni), DD.DD.take(ni, selN)), Nil{}),
        epl)))

# The counter step, duplicate branch: `v = 1`, so `t + 0` and the list is `cl`.
def LP.t_dup(+c: Nat, +cl: +List<Nat>, +t: U32, +v: U32,
    +hm: {CR.CR.mem(c, cl) == True{} : Bool},
    +hv: {v == Bool.to_u32(CR.CR.mem(c, cl)) : U32},
    +ht: {t == U32.from_nat(CR.CR.nlen(cl)) : U32}) ->
  {U32.add(t, U32.sub(1, v)) == U32.from_nat(CR.CR.nlen(cl)) : U32}:
  +em : {CR.CR.mem(c, cl) == True{} : Bool} = hm
  +ev : {v == Bool.to_u32(True{}) : U32} =
    Equal.trans(U32, v, Bool.to_u32(CR.CR.mem(c, cl)), Bool.to_u32(True{}),
      hv, Equal.cong(Bool, U32, b => Bool.to_u32(b), CR.CR.mem(c, cl),
        True{}, em))
  +en : {U32.sub(1, v) == 0 : U32} =
    Equal.trans(U32, U32.sub(1, v), U32.sub(1, 1), 0,
      Equal.cong(U32, U32, z => U32.sub(1, z), v, 1, ev),
      CA.CA.u32_sub_one_one())
  +ez : {U32.add(t, U32.sub(1, v)) == U32.add(t, 0) : U32} =
    Equal.cong(U32, U32, z => U32.add(t, z), U32.sub(1, v), 0, en)
  +e0 : {U32.add(t, 0) == t : U32} = CA.CA.u32_add_zero_r(t)
  Equal.trans(U32, U32.add(t, U32.sub(1, v)), t,
    U32.from_nat(CR.CR.nlen(cl)),
    Equal.trans(U32, U32.add(t, U32.sub(1, v)), U32.add(t, 0), t, ez, e0),
    ht)

# The counter step, first-occurrence branch: `v = 0`, so the counter grows by
# one and the list is `snoc(c, cl)`.
def LP.t_new(+c: Nat, +cl: +List<Nat>, +t: U32, +v: U32,
    +hm: {CR.CR.mem(c, cl) == False{} : Bool},
    +hv: {v == Bool.to_u32(CR.CR.mem(c, cl)) : U32},
    +ht: {t == U32.from_nat(CR.CR.nlen(cl)) : U32}) ->
  {U32.add(t, U32.sub(1, v))
   == U32.from_nat(CR.CR.nlen(CR.CR.snoc(c, cl))) : U32}:
  +ev : {v == Bool.to_u32(False{}) : U32} =
    Equal.trans(U32, v, Bool.to_u32(CR.CR.mem(c, cl)), Bool.to_u32(False{}),
      hv, Equal.cong(Bool, U32, b => Bool.to_u32(b), CR.CR.mem(c, cl),
        False{}, hm))
  +en : {U32.sub(1, v) == 1 : U32} =
    Equal.trans(U32, U32.sub(1, v), U32.sub(1, 0), 1,
      Equal.cong(U32, U32, z => U32.sub(1, z), v, 0, ev),
      CA.CA.u32_sub_one_zero())
  +eadd : {U32.add(t, U32.sub(1, v)) == U32.add(t, 1) : U32} =
    Equal.cong(U32, U32, z => U32.add(t, z), U32.sub(1, v), 1, en)
  +esnoc : {CR.CR.nlen(CR.CR.snoc(c, cl))
            == Nat.add(1n, CR.CR.nlen(cl)) : Nat} =
    CNL.CNL.nlen_snoc(c, cl)
  +enat : {Nat.add(CR.CR.nlen(cl), 1n) == CR.CR.nlen(CR.CR.snoc(c, cl))
           : Nat} =
    Equal.trans(Nat, Nat.add(CR.CR.nlen(cl), 1n),
      Nat.add(1n, CR.CR.nlen(cl)), CR.CR.nlen(CR.CR.snoc(c, cl)),
      NatProof.NatPrf.add_comm(CR.CR.nlen(cl), 1n),
      Equal.sym(Nat, CR.CR.nlen(CR.CR.snoc(c, cl)),
        Nat.add(1n, CR.CR.nlen(cl)), esnoc))
  +eu : {U32.add(U32.from_nat(CR.CR.nlen(cl)), U32.from_nat(1n))
         == U32.from_nat(Nat.add(CR.CR.nlen(cl), 1n)) : U32} =
    FT.FT.u32_add_from_nat(CR.CR.nlen(cl), 1n)
  +et : {U32.add(t, 1) == U32.add(U32.from_nat(CR.CR.nlen(cl)), 1) : U32} =
    Equal.cong(U32, U32, z => U32.add(z, 1), t,
      U32.from_nat(CR.CR.nlen(cl)), ht)
  +e1 : {U32.from_nat(1n) == 1 : U32} = {==}
  +eu2 : {U32.add(U32.from_nat(CR.CR.nlen(cl)), 1)
          == U32.from_nat(Nat.add(CR.CR.nlen(cl), 1n)) : U32} =
    Equal.trans(U32, U32.add(U32.from_nat(CR.CR.nlen(cl)), 1),
      U32.add(U32.from_nat(CR.CR.nlen(cl)), U32.from_nat(1n)),
      U32.from_nat(Nat.add(CR.CR.nlen(cl), 1n)),
      Equal.cong(U32, U32, z => U32.add(U32.from_nat(CR.CR.nlen(cl)), z),
        1, U32.from_nat(1n), Equal.sym(U32, U32.from_nat(1n), 1, e1)),
      eu)
  +efin : {U32.from_nat(Nat.add(CR.CR.nlen(cl), 1n))
           == U32.from_nat(CR.CR.nlen(CR.CR.snoc(c, cl))) : U32} =
    Equal.cong(Nat, U32, U32.from_nat,
      Nat.add(CR.CR.nlen(cl), 1n), CR.CR.nlen(CR.CR.snoc(c, cl)), enat)
  Equal.trans(U32, U32.add(t, U32.sub(1, v)), U32.add(t, 1),
    U32.from_nat(CR.CR.nlen(CR.CR.snoc(c, cl))),
    eadd,
    Equal.trans(U32, U32.add(t, 1),
      U32.add(U32.from_nat(CR.CR.nlen(cl)), 1),
      U32.from_nat(CR.CR.nlen(CR.CR.snoc(c, cl))), et,
      Equal.trans(U32, U32.add(U32.from_nat(CR.CR.nlen(cl)), 1),
        U32.from_nat(Nat.add(CR.CR.nlen(cl), 1n)),
        U32.from_nat(CR.CR.nlen(CR.CR.snoc(c, cl))), eu2, efin)))

# The code list has one entry per candidate index.
def LP.selN_len(+idxs: +List<Nat>, +ks: +List<Nat>) ->
  {CR.CR.nlen(CoreDC.DC.selN(idxs, ks)) == CR.CR.nlen(idxs) : Nat}:
  match idxs:
    case Nil{}:
      {==}
    case Con{ci, rest}:
      Equal.cong(Nat, Nat, n => Nat.add(1n, n),
        CR.CR.nlen(CoreDC.DC.selN(rest, ks)), CR.CR.nlen(rest),
        LP.selN_len(rest, ks))

# Reading the candidate codes in set order: the code at position `d` of
# `selN(idxs, ks)` is `ks` at the candidate index `idxs[d]`.  The candidate
# pass needs this to name the code it reads with the same ghost term the
# table predicate `TblOkU` (and `DC.selN`) use.
def LP.selN_nth(+idxs: +List<Nat>, +ks: +List<Nat>, +d: Nat,
    +hd: {Nat.is_lt(d, CR.CR.nlen(idxs)) == True{} : Bool}) ->
  {CR.CR.nnth(CoreDC.DC.selN(idxs, ks), d)
   == CR.CR.nnth(ks, CR.CR.nnth(idxs, d)) : Nat}:
  match idxs:
    case Nil{}:
      Empty.absurd(
        {CR.CR.nnth(CoreDC.DC.selN(Nil{}, ks), d)
         == CR.CR.nnth(ks, CR.CR.nnth(Nil{}, d)) : Nat},
        NatProof.Nat.not_lt_zero(d, hd))
    case Con{ci, rest}:
      match d:
        case 0n:
          {==}
        case 1n+dp:
          LP.selN_nth(rest, ks, dp, hd)
