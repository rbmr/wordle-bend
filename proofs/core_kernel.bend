# The composed count kernel, stated with input-only hypotheses.
#
# The theorem `Core.dcount_feedback` chains the certified response fill, the
# certified packed-table fill and the certified count machine.  Its hypotheses
# are the guess and candidate word lists, the guess index, the candidate index
# list, the array size/depth bounds, and the array model of the base layout
# (zero scratch and the candidate index range).  Nothing about table cells,
# response cells, codes or any predicate the fill establishes is a hypothesis:
# `RP.fill_spec` derives the response window and `PT.fill_spec` derives
# `TblOkU`/`CodeLt` from those lists.
#
# This file also holds the pure list layer of the conclusion: the machine's
# touched count is the length of the deduplicated *feedback* list of the
# candidate range, not merely of its base-3 code list.
import Base
import ./core_list.bend as CS
import ./core_count.bend as CC
import ./core_distinct.bend as DD
import ./core_region.bend as CR
import ./core_dcount.bend as DCD
import ./core_natlist.bend as CNL
import ./core_bridge.bend as BR
import ./core_pack_tbl.bend as PT
import ./core_resp.bend as RP
import ./core_pack.bend as PK
import ./core_run4.bend as R4
import ./core_finish.bend as FIN
import ./core_store.bend as CM
import ./core_affine.bend as AF
import ./core_swapv.bend as X
import ./core_bound.bend as BD
import ./core_arith.bend as CA
import ./nat.bend as NatProof
import ./logic.bend as Logic
import ./array.bend as Arr
import ./fast_tbl.bend as FT
import ../src/feedback.bend as Feedback
import ../src/core/dcount.bend as DCount
import ../src/core/fill.bend as Fill
import ../src/core/resp.bend as RS

# ---------------------------------------------------------------------------
# The feedback list of the candidate range
# ---------------------------------------------------------------------------

# The feedbacks of the candidate range, in set order.
def K.fbSel(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +idxs: +List<Nat>) -> +List<+List<Feedback.Color>>:
  match idxs:
    case Nil{}:
      Nil{}
    case Con{ci, rest}:
      Feedback.feedback(DCD.DC.nth_word(G, g), DCD.DC.nth_word(C, ci))
      <> K.fbSel(G, C, g, rest)

# Length of a feedback list.
def K.flen(+xs: +List<+List<Feedback.Color>>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(1n, K.flen(rest))

# The base-3 codes of a feedback list, in order.
def K.fbCodes(+xs: +List<+List<Feedback.Color>>) -> +List<Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      DCD.DC.base3(f) <> K.fbCodes(rest)

# Membership on a feedback list, decided by the base-3 code.  `base3` is
# injective on same-length feedbacks, so this is genuine equality of feedbacks.
def K.fbMem(+x: +List<Feedback.Color>,
    +xs: +List<+List<Feedback.Color>>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{y, rest}:
      Bool.or(Nat.is_eq(DCD.DC.base3(x), DCD.DC.base3(y)),
        K.fbMem(x, rest))

def K.fbDedup_cons(+x: +List<Feedback.Color>, b: Bool,
    +d: +List<+List<Feedback.Color>>) -> +List<+List<Feedback.Color>>:
  match b:
    case True{}:
      d
    case False{}:
      x <> d

# Deduplication of a feedback list, mirroring `CNL.dedup` on its codes.
def K.fbDedup(+xs: +List<+List<Feedback.Color>>)
    -> +List<+List<Feedback.Color>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      +d = K.fbDedup(rest)
      K.fbDedup_cons(x, K.fbMem(x, rest), d)

# The membership test of the code list agrees with the feedback membership.
def K.mem_fbCodes(+x: +List<Feedback.Color>,
    +xs: +List<+List<Feedback.Color>>) ->
  {CR.CR.mem(DCD.DC.base3(x), K.fbCodes(xs)) == K.fbMem(x, xs) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      +ih : {CR.CR.mem(DCD.DC.base3(x), K.fbCodes(rest))
             == K.fbMem(x, rest) : Bool} =
        K.mem_fbCodes(x, rest)
      Equal.cong(Bool, Bool,
        b => Bool.or(Nat.is_eq(DCD.DC.base3(x), DCD.DC.base3(y)), b),
        CR.CR.mem(DCD.DC.base3(x), K.fbCodes(rest)), K.fbMem(x, rest), ih)

# The length step of one feedback dedup cons, mirroring `CNL.len_dedup_cons`.
def K.len_dedupFb_cons(+x: +List<Feedback.Color>, b: Bool,
    +d: +List<+List<Feedback.Color>>) ->
  {K.flen(K.fbDedup_cons(x, b, d))
   == Nat.add(K.flen(d), U32.to_nat(Bool.to_u32(Bool.not(b)))) : Nat}:
  match b:
    case True{}:
      +ez : {Nat.add(K.flen(d), 0n) == K.flen(d) : Nat} =
        NatProof.NatPrf.add_zero(K.flen(d))
      Equal.sym(Nat, Nat.add(K.flen(d), 0n), K.flen(d), ez)
    case False{}:
      Equal.sym(Nat, Nat.add(K.flen(d), 1n), Nat.add(1n, K.flen(d)),
        NatProof.NatPrf.add_comm(K.flen(d), 1n))

# The deduplicated feedback list and the deduplicated code list have the same
# length, because the two recursions test the same membership.
def K.len_dedupFb(+xs: +List<+List<Feedback.Color>>) ->
  {K.flen(K.fbDedup(xs))
   == CR.CR.nlen(CNL.CNL.dedup(K.fbCodes(xs))) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      +d = K.fbDedup(rest)
      +cs = K.fbCodes(rest)
      +ih : {K.flen(d) == CR.CR.nlen(CNL.CNL.dedup(cs)) : Nat} =
        K.len_dedupFb(rest)
      +eL : {K.flen(K.fbDedup_cons(x, K.fbMem(x, rest), d))
             == Nat.add(K.flen(d),
                  U32.to_nat(Bool.to_u32(Bool.not(K.fbMem(x, rest)))))
             : Nat} =
        K.len_dedupFb_cons(x, K.fbMem(x, rest), d)
      +eR : {CR.CR.nlen(CNL.CNL.dedup_cons(DCD.DC.base3(x),
                CR.CR.mem(DCD.DC.base3(x), cs), CNL.CNL.dedup(cs)))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(cs)),
                  U32.to_nat(Bool.to_u32(
                    Bool.not(CR.CR.mem(DCD.DC.base3(x), cs)))))
             : Nat} =
        CNL.CNL.len_dedup_cons(DCD.DC.base3(x),
          CR.CR.mem(DCD.DC.base3(x), cs), CNL.CNL.dedup(cs))
      +hm : {CR.CR.mem(DCD.DC.base3(x), cs) == K.fbMem(x, rest) : Bool} =
        K.mem_fbCodes(x, rest)
      +hf : {U32.to_nat(Bool.to_u32(Bool.not(K.fbMem(x, rest))))
             == U32.to_nat(Bool.to_u32(
                  Bool.not(CR.CR.mem(DCD.DC.base3(x), cs)))) : Nat} =
        Equal.cong(Bool, Nat,
          b => U32.to_nat(Bool.to_u32(Bool.not(b))),
          K.fbMem(x, rest), CR.CR.mem(DCD.DC.base3(x), cs),
          Equal.sym(Bool, CR.CR.mem(DCD.DC.base3(x), cs),
            K.fbMem(x, rest), hm))
      +eA : {Nat.add(K.flen(d),
               U32.to_nat(Bool.to_u32(Bool.not(K.fbMem(x, rest)))))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(cs)),
               U32.to_nat(Bool.to_u32(Bool.not(K.fbMem(x, rest))))) : Nat} =
        Equal.cong(Nat, Nat,
          z => Nat.add(z,
            U32.to_nat(Bool.to_u32(Bool.not(K.fbMem(x, rest))))),
          K.flen(d), CR.CR.nlen(CNL.CNL.dedup(cs)), ih)
      +eB : {Nat.add(CR.CR.nlen(CNL.CNL.dedup(cs)),
               U32.to_nat(Bool.to_u32(Bool.not(K.fbMem(x, rest)))))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(cs)),
               U32.to_nat(Bool.to_u32(
                 Bool.not(CR.CR.mem(DCD.DC.base3(x), cs))))) : Nat} =
        Equal.cong(Nat, Nat,
          z => Nat.add(CR.CR.nlen(CNL.CNL.dedup(cs)), z),
          U32.to_nat(Bool.to_u32(Bool.not(K.fbMem(x, rest)))),
          U32.to_nat(Bool.to_u32(
            Bool.not(CR.CR.mem(DCD.DC.base3(x), cs)))), hf)
      Equal.trans(Nat, K.flen(K.fbDedup_cons(x, K.fbMem(x, rest), d)),
        Nat.add(K.flen(d),
          U32.to_nat(Bool.to_u32(Bool.not(K.fbMem(x, rest))))),
        CR.CR.nlen(CNL.CNL.dedup_cons(DCD.DC.base3(x),
          CR.CR.mem(DCD.DC.base3(x), cs), CNL.CNL.dedup(cs))),
        eL,
        Equal.trans(Nat,
          Nat.add(K.flen(d),
            U32.to_nat(Bool.to_u32(Bool.not(K.fbMem(x, rest))))),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(cs)),
            U32.to_nat(Bool.to_u32(Bool.not(K.fbMem(x, rest))))),
          CR.CR.nlen(CNL.CNL.dedup_cons(DCD.DC.base3(x),
            CR.CR.mem(DCD.DC.base3(x), cs), CNL.CNL.dedup(cs))),
          eA,
          Equal.trans(Nat,
            Nat.add(CR.CR.nlen(CNL.CNL.dedup(cs)),
              U32.to_nat(Bool.to_u32(Bool.not(K.fbMem(x, rest))))),
            Nat.add(CR.CR.nlen(CNL.CNL.dedup(cs)),
              U32.to_nat(Bool.to_u32(
                Bool.not(CR.CR.mem(DCD.DC.base3(x), cs))))),
            CR.CR.nlen(CNL.CNL.dedup_cons(DCD.DC.base3(x),
              CR.CR.mem(DCD.DC.base3(x), cs), CNL.CNL.dedup(cs))),
            eB, Equal.sym(Nat,
              CR.CR.nlen(CNL.CNL.dedup_cons(DCD.DC.base3(x),
                CR.CR.mem(DCD.DC.base3(x), cs), CNL.CNL.dedup(cs))),
              Nat.add(CR.CR.nlen(CNL.CNL.dedup(cs)),
                U32.to_nat(Bool.to_u32(
                  Bool.not(CR.CR.mem(DCD.DC.base3(x), cs))))), eR))))

# ---------------------------------------------------------------------------
# The per-candidate code list indexed by candidate index
# ---------------------------------------------------------------------------

# Code of every candidate, indexed by its position in `C` (not by set order).
def K.kcodes(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat)
    -> +List<Nat>:
  match C:
    case Nil{}:
      Nil{}
    case Con{w, rest}:
      DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g), w))
      <> K.kcodes(G, rest, g)

# The component of `kcodes` at a candidate index.
def K.kcodes_nth(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +ci: Nat,
    +h: {Nat.is_lt(ci, RP.RP.wlen(C)) == True{} : Bool}) ->
  {CR.CR.nnth(K.kcodes(G, C, g), ci)
   == DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
        DCD.DC.nth_word(C, ci))) : Nat}:
  match C:
    case Nil{}:
      Empty.absurd(
        {CR.CR.nnth(K.kcodes(G, Nil{}, g), ci)
         == DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
              DCD.DC.nth_word(Nil{}, ci))) : Nat},
        NatProof.Nat.not_lt_zero(ci, h))
    case Con{w, rest}:
      match ci:
        case 0n:
          {==}
        case 1n+cp:
          K.kcodes_nth(G, rest, g, cp,
            PT.PT.lt_succ_inv(cp, RP.RP.wlen(rest), h))

# `NatCodesFromFeedback` holds for `kcodes` by construction.
def K.ncf_kcodes(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +idxs: +List<Nat>,
    +hidx: RP.RP.IdxLt(idxs, RP.RP.wlen(C))) ->
  DCD.DC.NatCodesFromFeedback(G, C, g, idxs, K.kcodes(G, C, g)):
  match idxs:
    case Nil{}:
      Unit{}
    case Con{ci, rest}:
      (hi1, hit) = hidx
      (K.kcodes_nth(G, C, g, ci, hi1),
        K.ncf_kcodes(G, C, g, rest, hit))

# `selN` of `kcodes` is exactly the code list of the selected feedbacks.
def K.selN_kcodes(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +idxs: +List<Nat>,
    +hidx: RP.RP.IdxLt(idxs, RP.RP.wlen(C))) ->
  {DCD.DC.selN(idxs, K.kcodes(G, C, g))
   == BR.DC.selFb(G, C, g, idxs) : +List<Nat>}:
  match idxs:
    case Nil{}:
      {==}
    case Con{ci, rest}:
      (hi1, hit) = hidx
      +e1 : {CR.CR.nnth(K.kcodes(G, C, g), ci)
             == DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
                  DCD.DC.nth_word(C, ci))) : Nat} =
        K.kcodes_nth(G, C, g, ci, hi1)
      +ih : {DCD.DC.selN(rest, K.kcodes(G, C, g))
             == BR.DC.selFb(G, C, g, rest) : +List<Nat>} =
        K.selN_kcodes(G, C, g, rest, hit)
      Equal.trans(+List<Nat>,
        CR.CR.nnth(K.kcodes(G, C, g), ci)
          <> DCD.DC.selN(rest, K.kcodes(G, C, g)),
        DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
            DCD.DC.nth_word(C, ci)))
          <> DCD.DC.selN(rest, K.kcodes(G, C, g)),
        DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
            DCD.DC.nth_word(C, ci))) <> BR.DC.selFb(G, C, g, rest),
        Equal.cong(Nat, +List<Nat>,
          z => z <> DCD.DC.selN(rest, K.kcodes(G, C, g)),
          CR.CR.nnth(K.kcodes(G, C, g), ci),
          DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
            DCD.DC.nth_word(C, ci))), e1),
        Equal.cong(+List<Nat>, +List<Nat>,
          z => DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
            DCD.DC.nth_word(C, ci))) <> z,
          DCD.DC.selN(rest, K.kcodes(G, C, g)),
          BR.DC.selFb(G, C, g, rest), ih))

# The base-3 code list of the selected feedbacks is the code list `selFb`.
def K.fbCodes_fbSel(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +idxs: +List<Nat>) ->
  {K.fbCodes(K.fbSel(G, C, g, idxs)) == BR.DC.selFb(G, C, g, idxs)
   : +List<Nat>}:
  match idxs:
    case Nil{}:
      {==}
    case Con{ci, rest}:
      +ih : {K.fbCodes(K.fbSel(G, C, g, rest))
             == BR.DC.selFb(G, C, g, rest) : +List<Nat>} =
        K.fbCodes_fbSel(G, C, g, rest)
      Equal.cong(+List<Nat>, +List<Nat>,
        z => DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
          DCD.DC.nth_word(C, ci))) <> z,
        K.fbCodes(K.fbSel(G, C, g, rest)), BR.DC.selFb(G, C, g, rest), ih)

# The machine's touched count is the number of distinct feedbacks over the
# candidate range.
def K.fb_count(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +idxs: +List<Nat>, +lt: +List<Nat>,
    +hcf: DCD.DC.NatCodesFromFeedback(G, C, g, idxs, K.kcodes(G, C, g)),
    +hsel: {lt == DD.DD.passL(DCD.DC.selN(idxs, K.kcodes(G, C, g)), Nil{})
            : +List<Nat>}) ->
  {CR.CR.nlen(lt) == K.flen(K.fbDedup(K.fbSel(G, C, g, idxs))) : Nat}:
  +hfb : {CR.CR.nlen(lt) == CR.CR.nlen(CNL.CNL.dedup(
           BR.DC.selFb(G, C, g, idxs))) : Nat} =
    BR.DC.feedback_count(G, C, g, idxs, K.kcodes(G, C, g), lt, hcf, hsel)
  +hselN : {K.fbCodes(K.fbSel(G, C, g, idxs))
            == BR.DC.selFb(G, C, g, idxs) : +List<Nat>} =
    K.fbCodes_fbSel(G, C, g, idxs)
  +hcode : {CR.CR.nlen(CNL.CNL.dedup(K.fbCodes(K.fbSel(G, C, g, idxs))))
            == CR.CR.nlen(CNL.CNL.dedup(BR.DC.selFb(G, C, g, idxs)))
            : Nat} =
    Equal.cong(+List<Nat>, Nat,
      z => CR.CR.nlen(CNL.CNL.dedup(z)),
      K.fbCodes(K.fbSel(G, C, g, idxs)), BR.DC.selFb(G, C, g, idxs),
      hselN)
  Equal.trans(Nat, CR.CR.nlen(lt),
    CR.CR.nlen(CNL.CNL.dedup(BR.DC.selFb(G, C, g, idxs))),
    K.flen(K.fbDedup(K.fbSel(G, C, g, idxs))),
    hfb,
    Equal.trans(Nat,
      CR.CR.nlen(CNL.CNL.dedup(BR.DC.selFb(G, C, g, idxs))),
      CR.CR.nlen(CNL.CNL.dedup(K.fbCodes(K.fbSel(G, C, g, idxs)))),
      K.flen(K.fbDedup(K.fbSel(G, C, g, idxs))),
      Equal.sym(Nat,
        CR.CR.nlen(CNL.CNL.dedup(K.fbCodes(K.fbSel(G, C, g, idxs)))),
        CR.CR.nlen(CNL.CNL.dedup(BR.DC.selFb(G, C, g, idxs))), hcode),
      Equal.sym(Nat, K.flen(K.fbDedup(K.fbSel(G, C, g, idxs))),
        CR.CR.nlen(CNL.CNL.dedup(K.fbCodes(K.fbSel(G, C, g, idxs)))),
        K.len_dedupFb(K.fbSel(G, C, g, idxs)))))
