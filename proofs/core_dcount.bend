# The distinct-response count slice: the exact theorem statement.
#
# This file states the predicates and the theorem of the certified count
# kernel.  It is imported so the statements are checked with the rest of the
# development; the loop theorem itself is the next slice (it is a `Type`
# statement here, not a claimed `def`).
#
# The response code is the packed table's byte: a base-3 number whose digit at
# position i is 0 for gray, 1 for green and 2 for yellow (the prototype's
# `tab.resp` and `Feedback.feedback` agree on this after `fast_fb5`-style
# encoding).  `DC.base3` is the unpacked code of a feedback list.
import Base
import ../src/feedback.bend as Feedback
import ../src/core/packed.bend as Packed
import ./array.bend as Arr
import ./core_list.bend as CS
import ./core_natlist.bend as CNL
import ./core_region.bend as CR
import ./core_distinct.bend as DD
import ./nat.bend as NatProof

# The ghost candidate word list helper (the proof-only analogue of `C`).
def DC.nth_word(+ws: +List<+List<Nat>>, i: Nat) -> +List<Nat>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, rest}:
      match i:
        case 0n:
          w
        case 1n+p:
          DC.nth_word(rest, p)

# The packed response digit of a colour: gray 0, green 1, yellow 2.  This is
# the prototype `resp` digit order, not `Feedback.Color.num` (which has yellow
# and green the other way round).
def DC.fbnum(+c: Feedback.Color) -> Nat:
  match c:
    case Feedback.Gray{}:
      0n
    case Feedback.Yellow{}:
      2n
    case Feedback.Green{}:
      1n

# Multiplication by three, written as a structural recursion.  This is the
# same number as `Nat.mul(3,q)` but its successor form is literally `3 + ...`,
# which is the form the base-3 digit lemmas in `core_count.bend` need (the
# kernel does not reduce symbolic `Nat.mul`).
def DC.times3(+q: Nat) -> Nat:
  match q:
    case 0n:
      0n
    case 1n+p:
      Nat.add(3n, DC.times3(p))

# Little-endian base-3 code of a feedback list, position 0 least significant.
def DC.base3(+fb: +List<Feedback.Color>) -> Nat:
  match fb:
    case Nil{}:
      0n
    case Con{c, rest}:
      Nat.add(DC.fbnum(c), DC.times3(DC.base3(rest)))

# `Cells(a, i, n, xs)` says cells `i .. i+n-1` of `a` hold the ghost list `xs`.
def DC.Cells(+i: Nat, +n: Nat, a: Array<U32>, +xs: +List<U32>) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+np:
      {Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a, U32.from_nat(i)))
       == CS.CS.nth(xs, i) : U32} & DC.Cells(1n+i, np, a, xs)

# `SameFrom(a0, a1, i, n)` says cells `i .. i+n-1` are unchanged.
def DC.SameFrom(+i: Nat, +n: Nat, a0: Array<U32>, a1: Array<U32>) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+np:
      {Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a1, U32.from_nat(i)))
       == Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a0, U32.from_nat(i)))
       : U32}
      & DC.SameFrom(1n+i, np, a0, a1)

# `CodesOk(a, fb, idxs, codes)` says the packed table row at flat base `fb`
# holds, for every candidate index `ci` of the set, the code `codes[ci]`.
# `Packed.at` is exactly the machine's byte extraction, so this is the table
# premise the count theorem takes; the fill proof (next slice) establishes it.
def DC.CodesOk(+fb: U32, a: Array<U32>, +idxs: +List<Nat>,
    +codes: +List<U32>) -> Type:
  match idxs:
    case Nil{}:
      Unit
    case Con{ci, rest}:
      {Packed.at(a, U32.add(fb, U32.from_nat(ci)))
       == CS.CS.nth(codes, ci) : U32}
      & DC.CodesOk(fb, a, rest, codes)

# `CodesFromFeedback(G, C, g, idxs, codes)` says every code is the base-3 code
# of exactly `Feedback.feedback(G[g], C[ci])`.  The fill slice proves this and
# `CodesOk` from the table build; the count theorem keeps both explicit.
def DC.CodesFromFeedback(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +idxs: +List<Nat>, +codes: +List<U32>) -> Type:
  match idxs:
    case Nil{}:
      Unit
    case Con{ci, rest}:
      {U32.to_nat(CS.CS.nth(codes, ci))
       == DC.base3(Feedback.feedback(DC.nth_word(G, g),
            DC.nth_word(C, ci))) : Nat}
      & DC.CodesFromFeedback(G, C, g, rest, codes)

# `CodeSmall(codes, idxs)` bounds every selected code below 256, the size of
# the count region.  The fill's byte extraction gives this directly.
def DC.CodeSmall(+codes: +List<U32>, +idxs: +List<Nat>) -> Type:
  match idxs:
    case Nil{}:
      Unit
    case Con{ci, rest}:
      {Nat.is_lt(U32.to_nat(CS.CS.nth(codes, ci)), 256n) == True{} : Bool}
      & DC.CodeSmall(codes, rest)

# The codes of the candidate set, in set order.
def DC.sel(+idxs: +List<Nat>, +codes: +List<U32>) -> +List<U32>:
  match idxs:
    case Nil{}:
      Nil{}
    case Con{ci, rest}:
      CS.CS.nth(codes, ci) <> DC.sel(rest, codes)

# The exact slice theorem.  Given:
#   - the candidate-index range cells `o..o+k-1` hold `idxs` (`SetCells`),
#   - the packed table row is correct for those indices (`CodesOk`, `CodeSmall`),
#   - `codes` are the feedback encodings (`CodesFromFeedback`),
# the machine result is `t` with:
#   - `t` = the number of distinct feedbacks over the candidate set,
#   - every count cell `0..255` is `0`,
#   - the result cell is `t`,
#   - every cell from `768` on is unchanged (`SameFrom`).
def DC.DCountSpec(+t: Nat, +codes: +List<U32>, +idxs: +List<Nat>,
    a0: Array<U32>, a1: Array<U32>, +n: Nat) -> Type:
  {Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a1, 512)) == U32.from_nat(t)
   : U32}
  & {CS.CS.len(CS.CS.dedup(DC.sel(idxs, codes))) == t : Nat}
  & DC.Cells(0n, 256n, a1, CS.CS.zeros(256n))
  & DC.SameFrom(768n, n, a0, a1)

# ---------------------------------------------------------------- the Nat codes
#
# The machine's code is the packed byte it reads, a `U32`.  Every region lemma
# is stated over `Nat` codes (`CR.Count`/`CR.Touch` membership is `CR.mem`), so
# the theorem names one ghost `List<Nat>` `ks`: the code of candidate position
# `d` is `ks[d]`.  The table predicate below ties the machine's byte read to
# `ks` directly, so the machine layer needs no `U32`/`Nat` round-trip lemma.

# The codes of the candidate set, in set order (the `Nat` analogue of `DC.sel`).
def DC.selN(+idxs: +List<Nat>, +ks: +List<Nat>) -> +List<Nat>:
  match idxs:
    case Nil{}:
      Nil{}
    case Con{ci, rest}:
      CR.CR.nnth(ks, ci) <> DC.selN(rest, ks)

# `TblOkU(fb, xs, idxs, ks)` is the "correctly filled table" premise: for every
# candidate position `d` with candidate index `ci = nnth(idxs,d)`, the packed
# word slot `(fb + ci) >> 2` is inside the array, and the machine's byte
# extraction at that slot and byte index `(fb + ci) & 3` is the `U32` of the
# ghost code `nnth(ks,d)`, which is below 256.
#
# This is exactly what `Packed.byte` computes, which is exactly what phase 2 of
# `src/core/dcount.bend` computes; the fill slice
# (`proofs/core_fill.bend`, next slice) proves
# `TblOkU(pack(G,C), xs, idxs, codesFromFeedback(G,C,g,idxs))`.
def DC.TblAt(+fb: U32, +xs: +List<U32>, +ci: Nat, +kn: Nat) -> Data:
  +Sigma<{Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
             CS.CS.len(xs)) == True{} : Bool},
    _ => +Sigma<{Packed.byte(
         CS.CS.nth(xs,
           U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n))),
         U32.and(U32.add(fb, U32.from_nat(ci)), 3))
      == U32.from_nat(kn) : U32},
     _ => +Sigma<{Nat.is_lt(kn, 256n) == True{} : Bool},
       _ => {Nat.is_le(768n,
              U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)))
             == True{} : Bool}>>>

def DC.TblOkU(+fb: U32, +xs: +List<U32>, +idxs: +List<Nat>,
    +ks: +List<Nat>) -> Data:
  match idxs:
    case Nil{}:
      Unit
    case Con{ci, rest}:
      +Sigma<DC.TblAt(fb, xs, ci, CR.CR.nnth(ks, ci)),
        _ => DC.TblOkU(fb, xs, rest, ks)>

# The response code is five base-3 digits, so at most `3^5 = 243` distinct
# codes exist.  `CodeLt(idxs, ks)` is the "correctly filled" side of that fact:
# every selected candidate's code is below 243.  The fill slice establishes it
# from `codes[ci] = base3(feedback(G[g], C[ci]))` and the five-letter length.
# The count machine needs it for one reason: a duplicate-free touched list of
# codes below 243 has at most 243 entries, so the append point `256 + t` stays
# below the result cell 512.
def DC.CodeLt(+idxs: +List<Nat>, +ks: +List<Nat>) -> Data:
  match idxs:
    case Nil{}:
      Unit
    case Con{ci, rest}:
      +Sigma<{Nat.is_lt(CR.CR.nnth(ks, ci), 243n) == True{} : Bool},
        _ => DC.CodeLt(rest, ks)>

# The `CodeLt` component at candidate position `ni`.
def DC.code_lt_get(+idxs: +List<Nat>, +ks: +List<Nat>, +ni: Nat,
    h: DC.CodeLt(idxs, ks),
    +hn: {Nat.is_lt(ni, CR.CR.nlen(idxs)) == True{} : Bool}) ->
  {Nat.is_lt(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), 243n) == True{} : Bool}:
  match idxs:
    case Nil{}:
      Empty.absurd(
        {Nat.is_lt(CR.CR.nnth(ks, CR.CR.nnth(Nil{}, ni)), 243n) == True{}
         : Bool},
        NatProof.Nat.not_lt_zero(ni, hn))
    case Con{ci, rest}:
      match ni:
        case 0n:
          (ha, _) = h
          ha
        case 1n+np:
          (_, ht) = h
          DC.code_lt_get(rest, ks, np, ht, hn)

# `NatCodesFromFeedback(G, C, g, idxs, ks)`: every ghost code is the base-3 code
# of exactly `Feedback.feedback(G[g], C[ci])`.  The bridge from "distinct codes"
# to "distinct feedbacks" is `base3` injectivity (the fill slice).
def DC.NatCodesFromFeedback(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
    +g: Nat, +idxs: +List<Nat>, +ks: +List<Nat>) -> Data:
  match idxs:
    case Nil{}:
      Unit
    case Con{ci, rest}:
      +Sigma<{CR.CR.nnth(ks, ci)
              == DC.base3(Feedback.feedback(DC.nth_word(G, g),
                   DC.nth_word(C, ci))) : Nat},
        _ => DC.NatCodesFromFeedback(G, C, g, rest, ks)>

# The exact count theorem over the machine's own data.  Given a correctly
# filled table (`TblOkU`), the candidate range (`CR.Set`), the array model
# (`CM.Store`) and the code list, `dcount` returns `t` with:
#   * the result cell is `U32.from_nat(t)`,
#   * `t` is the number of distinct codes over the candidate set
#     (`nlen(dedup(selN idxs ks))`),
#   * the count region models `Nil`, i.e. every one of the 256 count cells is 0
#     (`CR.Count` at `Nil`; `CR.count_nil_get` reads any of them as 0),
#   * the touched cells hold `tl`, a duplicate-free code list of length `t`
#     (the distinct codes, in first-occurrence order),
#   * every cell from 768 on (the table and the candidate range) is unchanged.
def DC.DCountSpecN(a1: Array<U32>, +t: Nat, +tl: +List<Nat>, +ks: +List<Nat>,
    +idxs: +List<Nat>, +xs0: +List<U32>, +xs1: +List<U32>) -> Type:
  {Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a1, 512)) == U32.from_nat(t)
   : U32}
  & {CR.CR.nlen(CNL.CNL.dedup(DC.selN(idxs, ks))) == t : Nat}
  & (CR.CR.Count(0n, 256n, xs1, Nil{})
     & ({CR.CR.nlen(tl) == t : Nat}
        & (CR.CR.Touch(0n, xs1, tl)
           & ({DD.DD.distinctB(tl) == True{} : Bool}
              & CR.CR.Agree(xs1, xs0)))))

# The table predicate at one candidate position, by induction on the position.
def DC.tbl_get(+fb: U32, +xs: +List<U32>, +idxs: +List<Nat>,
    +ks: +List<Nat>, +ni: Nat,
    h: DC.TblOkU(fb, xs, idxs, ks),
    +hn: {Nat.is_lt(ni, CR.CR.nlen(idxs)) == True{} : Bool}) ->
  DC.TblAt(fb, xs, CR.CR.nnth(idxs, ni),
    CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))):
  match idxs:
    case Nil{}:
      Empty.absurd(
        DC.TblAt(fb, xs, CR.CR.nnth(Nil{}, ni),
          CR.CR.nnth(ks, CR.CR.nnth(Nil{}, ni))),
        NatProof.Nat.not_lt_zero(ni, hn))
    case Con{ci, rest}:
      match ni:
        case 0n:
          (ha, _) = h
          ha
        case 1n+np:
          (_, ht) = h
          DC.tbl_get(fb, xs, rest, ks, np, ht, hn)

def DC.tbl_at_bound(+fb: U32, +xs: +List<U32>, +ci: Nat, +kn: Nat,
    h: DC.TblAt(fb, xs, ci, kn)) ->
  {Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
             CS.CS.len(xs)) == True{} : Bool}:
  (hb, _) = h
  hb

def DC.tbl_at_byte(+fb: U32, +xs: +List<U32>, +ci: Nat, +kn: Nat,
    h: DC.TblAt(fb, xs, ci, kn)) ->
  {Packed.byte(
     CS.CS.nth(xs,
       U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n))),
     U32.and(U32.add(fb, U32.from_nat(ci)), 3))
   == U32.from_nat(kn) : U32}:
  (_, r) = h
  (he, _) = r
  he

def DC.tbl_at_small(+fb: U32, +xs: +List<U32>, +ci: Nat, +kn: Nat,
    h: DC.TblAt(fb, xs, ci, kn)) ->
  {Nat.is_lt(kn, 256n) == True{} : Bool}:
  (_, r) = h
  (_, r2) = r
  (hs, _) = r2
  hs

# The packed word slot of a candidate lies in the table region (`>= 768`), not
# in the scratch.  This is the side condition that lets the table predicate
# survive the count machine's scratch writes (`DC.tbl_ok_agree`).
def DC.tbl_at_above(+fb: U32, +xs: +List<U32>, +ci: Nat, +kn: Nat,
    h: DC.TblAt(fb, xs, ci, kn)) ->
  {Nat.is_le(768n,
     U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n))) == True{}
   : Bool}:
  (_, r) = h
  (_, r2) = r
  (_, ha) = r2
  ha

# The distinct-count theorem in the form the loop proves directly.  The
# touched list is the first-occurrence pass over the candidate codes
# (`DD.passL(selN, Nil)`), so its length is the number of distinct codes by
# construction.  This avoids a separate `dedup`-length induction: the machine's
# `t` is exactly `nlen(tl)`, and every phase-3 append is `passL`'s own `add`.
# The earlier `DCountSpecN` names `nlen(dedup(selN))` instead; the two are the
# same number, and the bridge between them is a standalone pure lemma for the
# final law, not part of the machine proof.
def DC.DCountSpecP(a1: Array<U32>, +t: Nat, +tl: +List<Nat>,
    +ks: +List<Nat>, +idxs: +List<Nat>, +xs0: +List<U32>,
    +xs1: +List<U32>) -> Type:
  {Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a1, 512)) == U32.from_nat(t)
   : U32}
  & {tl == DD.DD.passL(DC.selN(idxs, ks), Nil{}) : +List<Nat>}
  & ({CR.CR.nlen(tl) == t : Nat}
     & (CR.CR.Count(0n, 256n, xs1, Nil{})
        & (CR.CR.Touch(0n, xs1, tl)
           & ({DD.DD.distinctB(tl) == True{} : Bool}
              & CR.CR.Agree(xs1, xs0)))))

# `TblOkU` is a predicate on the packed-table cells, all of which lie at or
# beyond 768.  It therefore survives any write below 768, i.e. any machine
# scratch write: two ghost lists with the same `drop 768` tail satisfy it
# together.  `hlen` is the length equality of the two lists (the array model
# always has length `2^d`, so the writes preserve it).
def DC.tbl_ok_agree(+fb: U32, +xs: +List<U32>, +xs1: +List<U32>,
    +idxs: +List<Nat>, +ks: +List<Nat>,
    +hlen: {CS.CS.len(xs1) == CS.CS.len(xs) : Nat},
    +h: CR.CR.Agree(xs, xs1),
    htbl: DC.TblOkU(fb, xs, idxs, ks)) -> DC.TblOkU(fb, xs1, idxs, ks):
  match idxs:
    case Nil{}:
      Unit{}
    case Con{ci, rest}:
      (hat, ht) = htbl
      (hbound, r1) = hat
      (hbyte, r2) = r1
      (hsmall, habove) = r2
      +hab : {Nat.is_le(768n,
          U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n))) == True{}
          : Bool} = habove
      +hbidx : {Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
                 CS.CS.len(xs1)) == True{} : Bool} =
        Equal.trans(Bool,
          Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
            CS.CS.len(xs1)),
          Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
            CS.CS.len(xs)),
          True{},
          Equal.sym(Bool,
            Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
              CS.CS.len(xs)),
            Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)),
              CS.CS.len(xs1)),
            Equal.cong(Nat, Bool,
              z => Nat.is_lt(U32.to_nat(U32.shrn(
                U32.add(fb, U32.from_nat(ci)), 2n)), z),
              CS.CS.len(xs), CS.CS.len(xs1), Equal.sym(Nat, CS.CS.len(xs1),
                CS.CS.len(xs), hlen))),
          hbound)
      +hnth : {CS.CS.nth(xs1,
                  U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)))
               == CS.CS.nth(xs,
                  U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n)))
               : U32} =
        Equal.sym(U32,
          CS.CS.nth(xs, U32.to_nat(U32.shrn(
            U32.add(fb, U32.from_nat(ci)), 2n))),
          CS.CS.nth(xs1, U32.to_nat(U32.shrn(
            U32.add(fb, U32.from_nat(ci)), 2n))),
          CR.CR.agree_nth(U32.to_nat(U32.shrn(
              U32.add(fb, U32.from_nat(ci)), 2n)), xs, xs1, h, hab))
      +hbyte2 : {Packed.byte(
          CS.CS.nth(xs1,
            U32.to_nat(U32.shrn(U32.add(fb, U32.from_nat(ci)), 2n))),
          U32.and(U32.add(fb, U32.from_nat(ci)), 3))
        == U32.from_nat(CR.CR.nnth(ks, ci)) : U32} =
        Equal.trans(U32,
          Packed.byte(CS.CS.nth(xs1, U32.to_nat(U32.shrn(
            U32.add(fb, U32.from_nat(ci)), 2n))),
            U32.and(U32.add(fb, U32.from_nat(ci)), 3)),
          Packed.byte(CS.CS.nth(xs, U32.to_nat(U32.shrn(
            U32.add(fb, U32.from_nat(ci)), 2n))),
            U32.and(U32.add(fb, U32.from_nat(ci)), 3)),
          U32.from_nat(CR.CR.nnth(ks, ci)),
          Equal.cong(U32, U32,
            z => Packed.byte(z, U32.and(U32.add(fb, U32.from_nat(ci)), 3)),
            CS.CS.nth(xs1, U32.to_nat(U32.shrn(
              U32.add(fb, U32.from_nat(ci)), 2n))),
            CS.CS.nth(xs, U32.to_nat(U32.shrn(
              U32.add(fb, U32.from_nat(ci)), 2n))), hnth),
          hbyte)
      ((hbidx, (hbyte2, (hsmall, hab))),
        DC.tbl_ok_agree(fb, xs, xs1, rest, ks, hlen, h, ht))
