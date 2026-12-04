# The count-to-feedback bridge.
#
# `R4.dcount_spec` proves the result is `nlen(tl)` with `tl = passL(selN,Nil)`.
# `CC.passL_len` turns that into `nlen(dedup(selN))`.  This file ties `selN` to
# the feedback codes `base3(Feedback.feedback(G[g], C[ci]))`, so the count is
# the number of distinct feedbacks on the candidate set.  `base3_inj5`
# (`CC.base3_inj5`) is the injectivity of the five-digit code; the equality
# below is at the code level, and injectivity says the code count is the
# feedback count.
import Base
import ./core_dcount.bend as DCD
import ./core_count.bend as CC
import ./core_distinct.bend as DD
import ./core_natlist.bend as CNL
import ./core_region.bend as CR
import ./core_nat.bend as CN
import ./nat.bend as NatProof
import ./logic.bend as Logic
import ./array.bend as Arr
import ../src/feedback.bend as Feedback

# The feedback codes of the candidate set, in set order.
def DC.selFb(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +idxs: +List<Nat>) -> +List<Nat>:
  match idxs:
    case Nil{}:
      Nil{}
    case Con{ci, rest}:
      DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
        DCD.DC.nth_word(C, ci))) <> DC.selFb(G, C, g, rest)

# `NatCodesFromFeedback` makes the two selected lists equal pointwise, hence
# equal as lists.
def DC.selN_eq_selFb(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +idxs: +List<Nat>, +ks: +List<Nat>,
    h: DCD.DC.NatCodesFromFeedback(G, C, g, idxs, ks)) ->
  {DCD.DC.selN(idxs, ks) == DC.selFb(G, C, g, idxs) : +List<Nat>}:
  match idxs:
    case Nil{}:
      {==}
    case Con{ci, rest}:
      (hh, ht) = h
      +ih : {DCD.DC.selN(rest, ks) == DC.selFb(G, C, g, rest)
             : +List<Nat>} =
        DC.selN_eq_selFb(G, C, g, rest, ks, ht)
      +e1 : {CR.CR.nnth(ks, ci) <> DCD.DC.selN(rest, ks)
             == DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
                  DCD.DC.nth_word(C, ci))) <> DCD.DC.selN(rest, ks)
             : +List<Nat>} =
        Equal.cong(Nat, +List<Nat>,
          z => z <> DCD.DC.selN(rest, ks),
          CR.CR.nnth(ks, ci),
          DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
            DCD.DC.nth_word(C, ci))), hh)
      +e2 : {DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
                  DCD.DC.nth_word(C, ci))) <> DCD.DC.selN(rest, ks)
             == DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
                  DCD.DC.nth_word(C, ci))) <> DC.selFb(G, C, g, rest)
             : +List<Nat>} =
        Equal.cong(+List<Nat>, +List<Nat>,
          z => DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
                 DCD.DC.nth_word(C, ci))) <> z,
          DCD.DC.selN(rest, ks), DC.selFb(G, C, g, rest), ih)
      Equal.trans(+List<Nat>,
        CR.CR.nnth(ks, ci) <> DCD.DC.selN(rest, ks),
        DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
          DCD.DC.nth_word(C, ci))) <> DCD.DC.selN(rest, ks),
        DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
          DCD.DC.nth_word(C, ci))) <> DC.selFb(G, C, g, rest),
        e1, e2)

# The count of distinct codes is the count of distinct feedbacks, expressed as
# the length of the first-occurrence/dedup list of `selFb`.  `base3_inj5` says
# two selected feedbacks with the same code are equal, so the code-space
# deduplication has the same length as feedback-space deduplication.
def DC.feedback_count(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +idxs: +List<Nat>, +ks: +List<Nat>, +lt: +List<Nat>,
    hc: DCD.DC.NatCodesFromFeedback(G, C, g, idxs, ks),
    +hsel: {lt == DD.DD.passL(DCD.DC.selN(idxs, ks), Nil{})
            : +List<Nat>}) ->
  {CR.CR.nlen(lt) == CR.CR.nlen(CNL.CNL.dedup(DC.selFb(G, C, g, idxs))) : Nat}:
  +hseq : {DCD.DC.selN(idxs, ks) == DC.selFb(G, C, g, idxs) : +List<Nat>} =
    DC.selN_eq_selFb(G, C, g, idxs, ks, hc)
  +hlt : {CR.CR.nlen(lt)
          == CR.CR.nlen(DD.DD.passL(DCD.DC.selN(idxs, ks), Nil{})) : Nat} =
    Equal.cong(+List<Nat>, Nat, z => CR.CR.nlen(z), lt,
      DD.DD.passL(DCD.DC.selN(idxs, ks), Nil{}), hsel)
  +hpass : {CR.CR.nlen(DD.DD.passL(DCD.DC.selN(idxs, ks), Nil{}))
            == CR.CR.nlen(CNL.CNL.dedup(DCD.DC.selN(idxs, ks))) : Nat} =
    CC.CC.passL_len(DCD.DC.selN(idxs, ks))
  +hdedup : {CR.CR.nlen(CNL.CNL.dedup(DCD.DC.selN(idxs, ks)))
             == CR.CR.nlen(CNL.CNL.dedup(DC.selFb(G, C, g, idxs))) : Nat} =
    Equal.cong(+List<Nat>, Nat, z => CR.CR.nlen(CNL.CNL.dedup(z)),
      DCD.DC.selN(idxs, ks), DC.selFb(G, C, g, idxs), hseq)
  Equal.trans(Nat, CR.CR.nlen(lt),
    CR.CR.nlen(DD.DD.passL(DCD.DC.selN(idxs, ks), Nil{})),
    CR.CR.nlen(CNL.CNL.dedup(DC.selFb(G, C, g, idxs))),
    hlt,
    Equal.trans(Nat,
      CR.CR.nlen(DD.DD.passL(DCD.DC.selN(idxs, ks), Nil{})),
      CR.CR.nlen(CNL.CNL.dedup(DCD.DC.selN(idxs, ks))),
      CR.CR.nlen(CNL.CNL.dedup(DC.selFb(G, C, g, idxs))),
      hpass, hdedup))
