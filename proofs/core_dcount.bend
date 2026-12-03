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

# Little-endian base-3 code of a feedback list, position 0 least significant.
def DC.base3_go(+fb: +List<Feedback.Color>, +w: Nat) -> Nat:
  match fb:
    case Nil{}:
      0n
    case Con{c, rest}:
      Nat.add(Nat.mul(w, DC.fbnum(c)),
        DC.base3_go(rest, Nat.mul(w, 3n)))

def DC.base3(+fb: +List<Feedback.Color>) -> Nat:
  DC.base3_go(fb, 1n)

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
