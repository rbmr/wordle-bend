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
import ./core_nat.bend as CN
import ./core_bridge.bend as BR
import ./core_pack_tbl.bend as PT
import ./core_resp.bend as RP
import ./core_pack.bend as PK
import ./core_run4.bend as R4
import ./core_finish.bend as FIN
import ./core_store.bend as CM
import ./core_affine.bend as AF
import ./core_cells.bend as OldCells
import ./core_swapv.bend as X
import ./core_write.bend as CW
import ./core_bound.bend as BD
import ./classbound_nat.bend as CB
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

# ---------------------------------------------------------------------------
# List-prefix agreement and the region transports
# ---------------------------------------------------------------------------

# Cells `i .. i+n-1` of the two ghost lists hold the same values.
def K.SameFromTo(+i: Nat, +n: Nat, xs: +List<U32>, xs0: +List<U32>) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+np:
      +Sigma<{CS.CS.nth(xs, i) == CS.CS.nth(xs0, i) : U32},
        _ => K.SameFromTo(Nat.add(1n, i), np, xs, xs0)>

# Move a `SameFromTo` prefix to a propositionally equal starting index.
def K.sft_move(+n: Nat, +i1: Nat, +i2: Nat, +xs: +List<U32>, +xs0: +List<U32>,
    +e: {i1 == i2 : Nat}, h: K.SameFromTo(i1, n, xs, xs0)) ->
  K.SameFromTo(i2, n, xs, xs0):
  match n:
    case 0n:
      Unit{}
    case 1n+np:
      (hh, ht) = h
      +hh1 : {CS.CS.nth(xs, i2) == CS.CS.nth(xs, i1) : U32} =
        Equal.sym(U32, CS.CS.nth(xs, i1), CS.CS.nth(xs, i2),
          Equal.cong(Nat, U32, z => CS.CS.nth(xs, z), i1, i2, e))
      +hh2 : {CS.CS.nth(xs0, i1) == CS.CS.nth(xs0, i2) : U32} =
        Equal.cong(Nat, U32, z => CS.CS.nth(xs0, z), i1, i2, e)
      +eh : {CS.CS.nth(xs, i2) == CS.CS.nth(xs0, i2) : U32} =
        Equal.trans(U32, CS.CS.nth(xs, i2), CS.CS.nth(xs, i1),
          CS.CS.nth(xs0, i2),
          hh1,
          Equal.trans(U32, CS.CS.nth(xs, i1), CS.CS.nth(xs0, i1),
            CS.CS.nth(xs0, i2), hh, hh2))
      +et : {Nat.add(1n, i1) == Nat.add(1n, i2) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(1n, z), i1, i2, e)
      (eh, K.sft_move(np, Nat.add(1n, i1), Nat.add(1n, i2), xs, xs0, et, ht))

# The count region only reads its own cells.
def K.count_same(+n: Nat, +i: Nat, +xs: +List<U32>, +xs0: +List<U32>,
    +nl: +List<Nat>, h: K.SameFromTo(i, n, xs, xs0),
    hc: CR.CR.Count(i, n, xs0, nl)) -> CR.CR.Count(i, n, xs, nl):
  match n:
    case 0n:
      Unit{}
    case 1n+np:
      (hh, ht) = h
      (hc1, hct) = hc
      +h1 : {CS.CS.nth(xs, i) == Bool.to_u32(CR.CR.mem(i, nl)) : U32} =
        Equal.trans(U32, CS.CS.nth(xs, i), CS.CS.nth(xs0, i),
          Bool.to_u32(CR.CR.mem(i, nl)), hh, hc1)
      (h1, K.count_same(np, Nat.add(1n, i), xs, xs0, nl, ht, hct))

# The candidate range only reads its own cells.
def K.set_same(+k: Nat, +o: Nat, +d: Nat, +xs: +List<U32>, +xs0: +List<U32>,
    +idxs: +List<Nat>, h: K.SameFromTo(Nat.add(o, d), k, xs, xs0),
    hs: CR.CR.Set(o, k, d, xs0, idxs)) -> CR.CR.Set(o, k, d, xs, idxs):
  match k:
    case 0n:
      Unit{}
    case 1n+kp:
      (hh, ht) = h
      (hs1, hst) = hs
      +h1 : {CS.CS.nth(xs, Nat.add(o, d))
             == U32.from_nat(CR.CR.nnth(idxs, d)) : U32} =
        Equal.trans(U32, CS.CS.nth(xs, Nat.add(o, d)),
          CS.CS.nth(xs0, Nat.add(o, d)),
          U32.from_nat(CR.CR.nnth(idxs, d)), hh, hs1)
      +es : {Nat.add(o, 1n+d) == Nat.add(1n, Nat.add(o, d)) : Nat} =
        NatProof.NatPrf.add_succ(o, d)
      (h1, K.set_same(kp, o, Nat.add(1n, d), xs, xs0, idxs,
        K.sft_move(kp, Nat.add(1n, Nat.add(o, d)), Nat.add(o, 1n+d), xs, xs0,
          Equal.sym(Nat, Nat.add(o, 1n+d), Nat.add(1n, Nat.add(o, d)), es),
          ht),
        hst))

# ---------------------------------------------------------------------------
# The packed model writes only inside its word region
# ---------------------------------------------------------------------------

# A cell below the packed word base is unchanged by the pack.
def K.fm_lt(+tb: Nat, +k: Nat, +j: Nat, +rs: +List<U32>,
    +hj: {Nat.is_lt(j, tb) == True{} : Bool}) ->
  {CS.CS.nth(PK.PK.FM(tb, k, rs), j) == CS.CS.nth(rs, j) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +hle : {Nat.is_le(tb, Nat.add(tb, p)) == True{} : Bool} =
        CR.CR.le_add_self(tb, p)
      +hlt : {Nat.is_lt(j, Nat.add(tb, p)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(j, tb, Nat.add(tb, p), hj, hle)
      +hne : {Nat.is_eq(Nat.add(tb, p), j) == False{} : Bool} =
        CNL.CNL.is_eq_sym_false(j, Nat.add(tb, p),
          CN.core_nat_eq_false_of_lt(j, Nat.add(tb, p), hlt))
      Equal.trans(U32,
        CS.CS.nth(CS.CS.set(PK.PK.FM(tb, p, rs), Nat.add(tb, p),
          PK.PK.word_val(rs, Nat.add(tb, p))), j),
        CS.CS.nth(PK.PK.FM(tb, p, rs), j),
        CS.CS.nth(rs, j),
        CS.CS.nth_set_diff(PK.PK.FM(tb, p, rs), Nat.add(tb, p), j,
          PK.PK.word_val(rs, Nat.add(tb, p)), hne),
        K.fm_lt(tb, p, j, rs, hj))

# A cell at or above the packed prefix is still the original response code.
def K.fm_above(+tb: Nat, +k: Nat, +j: Nat, +rs: +List<U32>,
    +hj: {Nat.is_le(Nat.add(tb, k), j) == True{} : Bool}) ->
  {CS.CS.nth(PK.PK.FM(tb, k, rs), j) == CS.CS.nth(rs, j) : U32}:
  PK.PK.fm_above_at(tb, k, j, rs, hj)

# The index shift of one window step: `a + (1+b) = (1+a) + b`.
def K.add_shift(+a: Nat, +b: Nat) ->
  {Nat.add(a, Nat.add(1n, b)) == Nat.add(Nat.add(1n, a), b) : Nat}:
  +e1 : {Nat.add(Nat.add(a, 1n), b) == Nat.add(a, Nat.add(1n, b)) : Nat} =
    NatProof.NatPrf.add_assoc(a, 1n, b)
  +e2 : {Nat.add(Nat.add(a, 1n), b) == Nat.add(Nat.add(1n, a), b) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, b), Nat.add(a, 1n), Nat.add(1n, a),
      NatProof.NatPrf.add_comm(a, 1n))
  Equal.trans(Nat, Nat.add(a, Nat.add(1n, b)), Nat.add(Nat.add(a, 1n), b),
    Nat.add(Nat.add(1n, a), b), Equal.sym(Nat, Nat.add(Nat.add(a, 1n), b),
      Nat.add(a, Nat.add(1n, b)), e1), e2)

# A window below the pack's word region is unchanged.
def K.fm_same_below(+n: Nat, +tb: Nat, +k: Nat, +lo: Nat, +rs: +List<U32>,
    +h: {Nat.is_le(Nat.add(lo, n), tb) == True{} : Bool}) ->
  K.SameFromTo(lo, n, PK.PK.FM(tb, k, rs), rs):
  match n:
    case 0n:
      Unit{}
    case 1n+np:
      +hpos : {Nat.is_lt(0n, 1n+np) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(0n, np, NatProof.Nat.is_le_zero_l(np))
      +hlt0 : {Nat.is_lt(lo, Nat.add(lo, 1n+np)) == True{} : Bool} =
        CR.CR.lt_add_pos(lo, 1n+np, hpos)
      +hlt : {Nat.is_lt(lo, tb) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(lo, Nat.add(lo, 1n+np), tb, hlt0, h)
      +hnext : {Nat.is_le(Nat.add(Nat.add(1n, lo), np), tb) == True{}
                : Bool} =
        NatProof.Nat.is_le_eq_l(tb, Nat.add(lo, 1n+np),
          Nat.add(Nat.add(1n, lo), np), K.add_shift(lo, np), h)
      (K.fm_lt(tb, k, lo, rs, hlt),
        K.fm_same_below(np, tb, k, Nat.add(1n, lo), rs, hnext))

# A window above the packed prefix is unchanged.
def K.fm_same_above(+n: Nat, +tb: Nat, +k: Nat, +lo: Nat, +rs: +List<U32>,
    +h: {Nat.is_le(Nat.add(tb, k), lo) == True{} : Bool}) ->
  K.SameFromTo(lo, n, PK.PK.FM(tb, k, rs), rs):
  match n:
    case 0n:
      Unit{}
    case 1n+np:
      +hnext : {Nat.is_le(Nat.add(tb, k), Nat.add(1n, lo)) == True{}
                : Bool} =
        NatProof.Nat.is_le_trans(Nat.add(tb, k), lo, Nat.add(1n, lo), h,
          NatProof.Nat.is_le_of_lt(lo, Nat.add(1n, lo),
            NatProof.Nat.is_lt_succ_self(lo)))
      (K.fm_above(tb, k, lo, rs, h),
        K.fm_same_above(np, tb, k, Nat.add(1n, lo), rs, hnext))

# ---------------------------------------------------------------------------
# The response-fill model writes only inside its window
# ---------------------------------------------------------------------------

def K.rows_above(+rest: Nat, +y: Nat, +j: Nat, +g0: Nat, +g1: Nat,
    +g2: Nat, +g3: Nat, +g4: Nat, +C: +List<+List<Nat>>, +rs: +List<U32>,
    +hj: {Nat.is_le(Nat.add(y, rest), j) == True{} : Bool}) ->
  {CS.CS.nth(RP.RP.rows(rest, y, g0, g1, g2, g3, g4, C, rs), j)
   == CS.CS.nth(rs, j) : U32}:
  match rest:
    case 0n:
      {==}
    case 1n+r:
      match C:
        case Nil{}:
          +hnext0 : {Nat.is_le(Nat.add(y, 1n+r), j) == True{} : Bool} = hj
          +es : {Nat.add(y, 1n+r) == Nat.add(Nat.add(1n, y), r) : Nat} =
            RP.RP.shift(y, r)
          +hnext : {Nat.is_le(Nat.add(Nat.add(1n, y), r), j) == True{}
                    : Bool} =
            NatProof.Nat.is_le_eq_l(j, Nat.add(y, 1n+r),
              Nat.add(Nat.add(1n, y), r), es, hj)
          Equal.trans(U32,
            CS.CS.nth(RP.RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3, g4,
              Nil{}, CS.CS.set(rs, y, 0)), j),
            CS.CS.nth(CS.CS.set(rs, y, 0), j),
            CS.CS.nth(rs, j),
            K.rows_above(r, Nat.add(1n, y), j, g0, g1, g2, g3, g4, Nil{},
              CS.CS.set(rs, y, 0), hnext),
            CS.CS.nth_set_diff(rs, y, j, 0,
              CN.core_nat_eq_false_of_lt(y, j,
                NatProof.Nat.is_lt_le_trans(y, Nat.add(y, 1n+r), j,
                  CR.CR.lt_add_pos(y, 1n+r,
                    NatProof.Nat.is_lt_succ_of_le(0n, r,
                      NatProof.Nat.is_le_zero_l(r))),
                  hj))))
        case Con{w, +more}:
          +v = RS.code_of(g0, g1, g2, g3, g4, w)
          +hnext0 : {Nat.is_le(Nat.add(y, 1n+r), j) == True{} : Bool} = hj
          +es : {Nat.add(y, 1n+r) == Nat.add(Nat.add(1n, y), r) : Nat} =
            RP.RP.shift(y, r)
          +hnext : {Nat.is_le(Nat.add(Nat.add(1n, y), r), j) == True{}
                    : Bool} =
            NatProof.Nat.is_le_eq_l(j, Nat.add(y, 1n+r),
              Nat.add(Nat.add(1n, y), r), es, hj)
          Equal.trans(U32,
            CS.CS.nth(RP.RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3, g4,
              more, CS.CS.set(rs, y, v)), j),
            CS.CS.nth(CS.CS.set(rs, y, v), j),
            CS.CS.nth(rs, j),
            K.rows_above(r, Nat.add(1n, y), j, g0, g1, g2, g3, g4, more,
              CS.CS.set(rs, y, v), hnext),
            CS.CS.nth_set_diff(rs, y, j, v,
              CN.core_nat_eq_false_of_lt(y, j,
                NatProof.Nat.is_lt_le_trans(y, Nat.add(y, 1n+r), j,
                  CR.CR.lt_add_pos(y, 1n+r,
                    NatProof.Nat.is_lt_succ_of_le(0n, r,
                      NatProof.Nat.is_le_zero_l(r))),
                  hj))))

# A window below the response fill is unchanged.
def K.rows_same_below(+n: Nat, +rest: Nat, +y: Nat, +lo: Nat, +g0: Nat,
    +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat, +C: +List<+List<Nat>>,
    +rs: +List<U32>,
    +h: {Nat.is_le(Nat.add(lo, n), y) == True{} : Bool}) ->
  K.SameFromTo(lo, n, RP.RP.rows(rest, y, g0, g1, g2, g3, g4, C, rs), rs):
  match n:
    case 0n:
      Unit{}
    case 1n+np:
      +hpos : {Nat.is_lt(0n, 1n+np) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(0n, np, NatProof.Nat.is_le_zero_l(np))
      +hlt0 : {Nat.is_lt(lo, Nat.add(lo, 1n+np)) == True{} : Bool} =
        CR.CR.lt_add_pos(lo, 1n+np, hpos)
      +hlt : {Nat.is_lt(lo, y) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(lo, Nat.add(lo, 1n+np), y, hlt0, h)
      +hnext : {Nat.is_le(Nat.add(Nat.add(1n, lo), np), y) == True{}
                : Bool} =
        NatProof.Nat.is_le_eq_l(y, Nat.add(lo, 1n+np),
          Nat.add(Nat.add(1n, lo), np), K.add_shift(lo, np), h)
      (RP.RP.rows_lt(rest, y, lo, g0, g1, g2, g3, g4, C, rs, hlt),
        K.rows_same_below(np, rest, y, Nat.add(1n, lo), g0, g1, g2, g3, g4,
          C, rs, hnext))

# A window above the response fill is unchanged.
def K.rows_same_above(+n: Nat, +rest: Nat, +y: Nat, +lo: Nat, +g0: Nat,
    +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat, +C: +List<+List<Nat>>,
    +rs: +List<U32>,
    +h: {Nat.is_le(Nat.add(y, rest), lo) == True{} : Bool}) ->
  K.SameFromTo(lo, n, RP.RP.rows(rest, y, g0, g1, g2, g3, g4, C, rs), rs):
  match n:
    case 0n:
      Unit{}
    case 1n+np:
      +hnext : {Nat.is_le(Nat.add(y, rest), Nat.add(1n, lo)) == True{}
                : Bool} =
        NatProof.Nat.is_le_trans(Nat.add(y, rest), lo, Nat.add(1n, lo), h,
          NatProof.Nat.is_le_of_lt(lo, Nat.add(1n, lo),
            NatProof.Nat.is_lt_succ_self(lo)))
      (K.rows_above(rest, y, lo, g0, g1, g2, g3, g4, C, rs, h),
        K.rows_same_above(np, rest, y, Nat.add(1n, lo), g0, g1, g2, g3, g4,
          C, rs, hnext))

# ---------------------------------------------------------------------------
# One copy of an array with two independent equalities to the original
# ---------------------------------------------------------------------------

def K.dup2p_node(-xs: Array<U32>, -ys: Array<U32>,
    rx: &a1: Array<U32> -> {a1 == xs : Array<U32>} & {a1 == xs : Array<U32>},
    ry: &b1: Array<U32> -> {b1 == ys : Array<U32>} & {b1 == ys : Array<U32>}) ->
  &c: Array<U32> -> {c == ANode{xs, ys} : Array<U32>}
    & {c == ANode{xs, ys} : Array<U32>}:
  (x1, rx2) = rx
  (ex1, ex2) = rx2
  (y1, ry2) = ry
  (ey1, ey2) = ry2
  +e1 : {ANode{x1, y1} == ANode{xs, ys} : Array<U32>} =
    Equal.trans(Array<U32>, ANode{x1, y1}, ANode{xs, y1}, ANode{xs, ys},
      Equal.cong(Array<U32>, Array<U32>, l => ANode{l, y1}, x1, xs, ex1),
      Equal.cong(Array<U32>, Array<U32>, r => ANode{xs, r}, y1, ys, ey1))
  +e2 : {ANode{x1, y1} == ANode{xs, ys} : Array<U32>} =
    Equal.trans(Array<U32>, ANode{x1, y1}, ANode{xs, y1}, ANode{xs, ys},
      Equal.cong(Array<U32>, Array<U32>, l => ANode{l, y1}, x1, xs, ex2),
      Equal.cong(Array<U32>, Array<U32>, r => ANode{xs, r}, y1, ys, ey2))
  (ANode{x1, y1}, (e1, e2))

# A copy with two independent proofs that it is the original.
def K.dup2p(a: Array<U32>) ->
  &c: Array<U32> -> {c == a : Array<U32>} & {c == a : Array<U32>}:
  match a:
    case ALeaf{+x}:
      (ALeaf{x}, ({==}, {==}))
    case ANode{xs, ys}:
      K.dup2p_node(xs, ys, K.dup2p(xs), K.dup2p(ys))

# `fst(Array.get(a, i)) == a`, with the array erased so the caller keeps its
# live copy.
def K.fst_fact(+d: Nat, -a: Array<U32>, +xs: +List<U32>, +k: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hs: CM.CM.Store(d, 0n, a, xs),
    d2: &a1: Array<U32> -> &a2: Array<U32> ->
        {a1 == a : Array<U32>} & {a2 == a1 : Array<U32>}) ->
  {Arr.Arr.fst(Array<U32>, U32, Array.get(U32, a, U32.from_nat(k)))
   == a : Array<U32>}:
  (a1, r1) = d2
  (a2, pe) = r1
  (+e1, +e2) = pe
  +hs1 = CM.CM.store_transport(d, 0n, a, a1, xs,
    Equal.sym(Array<U32>, a1, a, e1), hs)
  +hd1 = CM.CM.store_depth(d, 0n, a1, xs, hs1)
  +hd2 = Arr.Arr.depth_transport(U32, d, a1, a2,
            Equal.sym(Array<U32>, a2, a1, e2), hd1)
  +efst = Arr.Arr.get_fst(U32, d, a2, U32.from_nat(k), hd2)
  +e2a : {a2 == a : Array<U32>} =
    Equal.trans(Array<U32>, a2, a1, a, e2, e1)
  Equal.trans(Array<U32>,
    Arr.Arr.fst(Array<U32>, U32, Array.get(U32, a, U32.from_nat(k))),
    Arr.Arr.fst(Array<U32>, U32, Array.get(U32, a2, U32.from_nat(k))),
    a,
    Equal.cong(Array<U32>, Array<U32>,
      x => Arr.Arr.fst(Array<U32>, U32, Array.get(U32, x, U32.from_nat(k))),
      a, a2, Equal.sym(Array<U32>, a2, a, e2a)),
    Equal.trans(Array<U32>,
      Arr.Arr.fst(Array<U32>, U32, Array.get(U32, a2, U32.from_nat(k))),
      a2, a, efst, e2a))

# ---------------------------------------------------------------------------
# The response fill, returning the written array and its model
# ---------------------------------------------------------------------------
#
# `RP.fill_go_spec` concludes a `Store` over the machine term.  The packed fill
# needs the written array as a live value, so this loop returns it together
# with its model and the equation to the machine term.

def K.fv_elim(+rest: Nat, +d: Nat, -a: Array<U32>, -aL: Array<U32>,
    +rs: +List<U32>, +y: Nat, +v: U32, +more: +List<+List<Nat>>,
    +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    r: Exists(Array<U32>, b =>
      CM.CM.Store(d, 0n, b, CS.CS.set(rs, y, v))
      & {Array.set(U32, aL, U32.from_nat(y), v) == b : Array<U32>}),
    cont: @b: Array<U32> -> CM.CM.Store(d, 0n, b, CS.CS.set(rs, y, v)) ->
      {Array.set(U32, aL, U32.from_nat(y), v) == b : Array<U32>} ->
      Exists(Array<U32>, b2 =>
        CM.CM.Store(d, 0n, b2,
          RP.RP.rows(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
            CS.CS.set(rs, y, v)))
        & {b2 == RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4,
              more, Array.set(U32, a, U32.from_nat(y), v)) : Array<U32>})) ->
  Exists(Array<U32>, b2 =>
    CM.CM.Store(d, 0n, b2,
      RP.RP.rows(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
        CS.CS.set(rs, y, v)))
    & {b2 == RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4,
          more, Array.set(U32, a, U32.from_nat(y), v)) : Array<U32>}):
  (b, p) = r
  (hb, eq) = p
  cont(b, hb, eq)

# Rewrite the written-cell equality to the original array, with every array
# erased so the caller keeps its live copies.
def K.set_from(-a: Array<U32>, -aL: Array<U32>, -c: Array<U32>,
    -b1: Array<U32>,
    +e1: {c == aL : Array<U32>}, +ea: {aL == a : Array<U32>},
    +i: Nat, +v: U32,
    h: {Array.set(U32, c, U32.from_nat(i), v) == b1 : Array<U32>}) ->
  {Array.set(U32, a, U32.from_nat(i), v) == b1 : Array<U32>}:
  +eac : {a == c : Array<U32>} =
    Equal.trans(Array<U32>, a, aL, c, Equal.sym(Array<U32>, aL, a, ea),
      Equal.sym(Array<U32>, c, aL, e1))
  +ec : {Array.set(U32, a, U32.from_nat(i), v)
         == Array.set(U32, c, U32.from_nat(i), v) : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      z => Array.set(U32, z, U32.from_nat(i), v), a, c, eac)
  Equal.trans(Array<U32>, Array.set(U32, a, U32.from_nat(i), v),
    Array.set(U32, c, U32.from_nat(i), v), b1, ec, h)

def K.fv_next(+rest: Nat, +d: Nat, -a: Array<U32>, -aL: Array<U32>,
    -b1: Array<U32>,
    +rs: +List<U32>, +y: Nat, +v: U32, +more: +List<+List<Nat>>,
    +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +e1: {Array.set(U32, aL, U32.from_nat(y), v) == b1 : Array<U32>},
    +ea: {aL == a : Array<U32>},
    r2: Exists(Array<U32>, b2 =>
      CM.CM.Store(d, 0n, b2,
        RP.RP.rows(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
          CS.CS.set(rs, y, v)))
      & {b2 == RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
            b1) : Array<U32>})) ->
  Exists(Array<U32>, b2 =>
    CM.CM.Store(d, 0n, b2,
      RP.RP.rows(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
        CS.CS.set(rs, y, v)))
    & {b2 == RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
          Array.set(U32, a, U32.from_nat(y), v)) : Array<U32>}):
  (b2, p) = r2
  (hb2, e2) = p
  +ec : {Array.set(U32, a, U32.from_nat(y), v)
         == Array.set(U32, aL, U32.from_nat(y), v) : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      z => Array.set(U32, z, U32.from_nat(y), v), a, aL,
      Equal.sym(Array<U32>, aL, a, ea))
  +e2b : {Array.set(U32, a, U32.from_nat(y), v) == b1 : Array<U32>} =
    Equal.trans(Array<U32>, Array.set(U32, a, U32.from_nat(y), v),
      Array.set(U32, aL, U32.from_nat(y), v), b1, ec, e1)
  +econg : {RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
              Array.set(U32, a, U32.from_nat(y), v))
            == RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
                 b1) : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      z => RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more, z),
      Array.set(U32, a, U32.from_nat(y), v), b1, e2b)
  +ef : {b2 == RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
             Array.set(U32, a, U32.from_nat(y), v)) : Array<U32>} =
    Equal.trans(Array<U32>, b2,
      RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more, b1),
      RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
        Array.set(U32, a, U32.from_nat(y), v)),
      e2, Equal.sym(Array<U32>,
        RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
          Array.set(U32, a, U32.from_nat(y), v)),
        RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more, b1),
        econg))
  Tuple{b2, (hb2, ef)}

def K.fillv(+rest: Nat, +d: Nat, -a: Array<U32>, aL: Array<U32>,
    +ea: {aL == a : Array<U32>},
    +rs: +List<U32>, +y: Nat,
    +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    C: +List<+List<Nat>>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hy: {Nat.is_le(Nat.add(y, rest), FT.FT.pow2(d)) == True{} : Bool},
    +hlen: {Nat.is_le(FT.FT.pow2(d), CS.CS.len(rs)) == True{} : Bool},
    hs: CM.CM.Store(d, 0n, aL, rs)) ->
  Exists(Array<U32>, b =>
    CM.CM.Store(d, 0n, b, RP.RP.rows(rest, y, g0, g1, g2, g3, g4, C, rs))
    & {b == RS.fill_go(rest, y, g0, g1, g2, g3, g4, C, a) : Array<U32>}):
  match rest:
    case 0n:
      Tuple{aL, (hs, ea)}
    case 1n+r:
      match C:
        case Nil{}:
          +hylt : {Nat.is_lt(y, FT.FT.pow2(d)) == True{} : Bool} =
            NatProof.Nat.is_lt_le_trans(y, Nat.add(y, Nat.add(1n, r)),
              FT.FT.pow2(d), CR.CR.lt_add_succ(y, r), hy)
          +hnext = RP.RP.next_bound(d, y, r, hy)
          K.fv_elim(r, d, a, aL, rs, y, 0, Nil{}, g0, g1, g2, g3, g4,
            X.X.setv2n(d, aL, rs, y, 0, hd, hylt, hs, hlen),
            b => hb => e =>
              K.fv_next(r, d, a, aL, b, rs, y, 0, Nil{}, g0, g1, g2, g3, g4,
                e, ea,
                K.fillv(r, d, b, b, {==}, CS.CS.set(rs, y, 0),
                  Nat.add(1n, y), g0, g1, g2, g3, g4, Nil{}, hd, hnext,
                  RP.RP.hlen_set(FT.FT.pow2(d), rs, y, 0, hlen), hb)))
        case Con{w, +more}:
          +v = RS.code_of(g0, g1, g2, g3, g4, w)
          +hylt : {Nat.is_lt(y, FT.FT.pow2(d)) == True{} : Bool} =
            NatProof.Nat.is_lt_le_trans(y, Nat.add(y, Nat.add(1n, r)),
              FT.FT.pow2(d), CR.CR.lt_add_succ(y, r), hy)
          +hnext = RP.RP.next_bound(d, y, r, hy)
          K.fv_elim(r, d, a, aL, rs, y, v, more, g0, g1, g2, g3, g4,
            X.X.setv2n(d, aL, rs, y, v, hd, hylt, hs, hlen),
            b => hb => e =>
              K.fv_next(r, d, a, aL, b, rs, y, v, more, g0, g1, g2, g3, g4,
                e, ea,
                K.fillv(r, d, b, b, {==}, CS.CS.set(rs, y, v),
                  Nat.add(1n, y), g0, g1, g2, g3, g4, more, hd, hnext,
                  RP.RP.hlen_set(FT.FT.pow2(d), rs, y, v, hlen), hb)))

# ---------------------------------------------------------------------------
# The packed fill, returning the written array and its model
# ---------------------------------------------------------------------------

def K.dup3p_node(-xs: Array<U32>, -ys: Array<U32>,
    rx: &a1: Array<U32> -> ({a1 == xs : Array<U32>} & {a1 == xs : Array<U32>})
      & {a1 == xs : Array<U32>},
    ry: &b1: Array<U32> -> ({b1 == ys : Array<U32>} & {b1 == ys : Array<U32>})
      & {b1 == ys : Array<U32>}) ->
  &c: Array<U32> -> (({c == ANode{xs, ys} : Array<U32>}
      & {c == ANode{xs, ys} : Array<U32>}) & {c == ANode{xs, ys} : Array<U32>}):
  (x1, rx2) = rx
  ((ex1, ex2), ex3) = rx2
  (y1, ry2) = ry
  ((ey1, ey2), ey3) = ry2
  +e1 : {ANode{x1, y1} == ANode{xs, ys} : Array<U32>} =
    Equal.trans(Array<U32>, ANode{x1, y1}, ANode{xs, y1}, ANode{xs, ys},
      Equal.cong(Array<U32>, Array<U32>, l => ANode{l, y1}, x1, xs, ex1),
      Equal.cong(Array<U32>, Array<U32>, r => ANode{xs, r}, y1, ys, ey1))
  +e2 : {ANode{x1, y1} == ANode{xs, ys} : Array<U32>} =
    Equal.trans(Array<U32>, ANode{x1, y1}, ANode{xs, y1}, ANode{xs, ys},
      Equal.cong(Array<U32>, Array<U32>, l => ANode{l, y1}, x1, xs, ex2),
      Equal.cong(Array<U32>, Array<U32>, r => ANode{xs, r}, y1, ys, ey2))
  +e3 : {ANode{x1, y1} == ANode{xs, ys} : Array<U32>} =
    Equal.trans(Array<U32>, ANode{x1, y1}, ANode{xs, y1}, ANode{xs, ys},
      Equal.cong(Array<U32>, Array<U32>, l => ANode{l, y1}, x1, xs, ex3),
      Equal.cong(Array<U32>, Array<U32>, r => ANode{xs, r}, y1, ys, ey3))
  (ANode{x1, y1}, ((e1, e2), e3))

def K.dup3p(a: Array<U32>) ->
  &c: Array<U32> -> (({c == a : Array<U32>} & {c == a : Array<U32>})
    & {c == a : Array<U32>}):
  match a:
    case ALeaf{+x}:
      (ALeaf{x}, (({==}, {==}), {==}))
    case ANode{xs, ys}:
      K.dup3p_node(xs, ys, K.dup3p(xs), K.dup3p(ys))

def K.dp3(+d: Nat, -a: Array<U32>, -aL: Array<U32>,
    +rs: +List<U32>, +tb: Nat, +words: Nat, +w: Nat, +v: U32,
    dp: &c: Array<U32> -> (({c == aL : Array<U32>} & {c == aL : Array<U32>})
      & {c == aL : Array<U32>}),
    cont: @c: Array<U32> -> {c == aL : Array<U32>} -> {c == aL : Array<U32>} ->
      {c == aL : Array<U32>} ->
      Exists(Array<U32>, b =>
        CM.CM.Store(d, 0n, b, PK.PK.FM(tb, words, rs))
        & {b == Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0,
              (a, v)) : Array<U32>})) ->
  Exists(Array<U32>, b =>
    CM.CM.Store(d, 0n, b, PK.PK.FM(tb, words, rs))
    & {b == Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0,
          (a, v)) : Array<U32>}):
  (c, pe) = dp
  ((e1, e2), e3) = pe
  cont(c, e1, e2, e3)

# `fst(get(a, i))` transported to a propositionally equal array.
def K.fst_cong(-a1: Array<U32>, -a2: Array<U32>, +i: U32,
    +e: {a1 == a2 : Array<U32>}, -v: Array<U32>,
    h: {Arr.Arr.fst(Array<U32>, U32, Array.get(U32, a1, i)) == v
        : Array<U32>}) ->
  {Arr.Arr.fst(Array<U32>, U32, Array.get(U32, a2, i)) == v : Array<U32>}:
  Equal.trans(Array<U32>,
    Arr.Arr.fst(Array<U32>, U32, Array.get(U32, a2, i)),
    Arr.Arr.fst(Array<U32>, U32, Array.get(U32, a1, i)), v,
    Equal.cong(Array<U32>, Array<U32>,
      z => Arr.Arr.fst(Array<U32>, U32, Array.get(U32, z, i)), a2, a1,
      Equal.sym(Array<U32>, a1, a2, e)),
    h)

# The zero-fuel read pair returns its own array.
def K.pack0(+rest: Nat, +k: Nat, +acc: U32, p: Array<U32> & U32) ->
  {Fill.pack_go(0n, 1, rest, k, acc, p)
   == Arr.Arr.fst(Array<U32>, U32, p) : Array<U32>}:
  match p:
    case (a, v):
      {==}


# Two copies, each with two independent equalities to the original.
def K.dup4p_node(-xs: Array<U32>, -ys: Array<U32>,
    rx: &xc: Array<U32> -> &xd: Array<U32> ->
      ((({xc == xs : Array<U32>} & {xc == xs : Array<U32>})
        & {xc == xs : Array<U32>})
       & (({xd == xs : Array<U32>} & {xd == xs : Array<U32>})
        & {xd == xs : Array<U32>})),
    ry: &yc: Array<U32> -> &yd: Array<U32> ->
      ((({yc == ys : Array<U32>} & {yc == ys : Array<U32>})
        & {yc == ys : Array<U32>})
       & (({yd == ys : Array<U32>} & {yd == ys : Array<U32>})
        & {yd == ys : Array<U32>}))) ->
  &c: Array<U32> -> &d: Array<U32> ->
    ((({c == ANode{xs, ys} : Array<U32>} & {c == ANode{xs, ys} : Array<U32>})
      & {c == ANode{xs, ys} : Array<U32>})
     & (({d == ANode{xs, ys} : Array<U32>} & {d == ANode{xs, ys} : Array<U32>})
      & {d == ANode{xs, ys} : Array<U32>})):
  (xc, r1) = rx
  (xd, r2) = r1
  (((xc1, xc2), xc3), ((xd1, xd2), xd3)) = r2
  (yc, s1) = ry
  (yd, s2) = s1
  (((yc1, yc2), yc3), ((yd1, yd2), yd3)) = s2
  +c1 : {ANode{xc, yc} == ANode{xs, ys} : Array<U32>} =
    Equal.trans(Array<U32>, ANode{xc, yc}, ANode{xs, yc}, ANode{xs, ys},
      Equal.cong(Array<U32>, Array<U32>, l => ANode{l, yc}, xc, xs, xc1),
      Equal.cong(Array<U32>, Array<U32>, r => ANode{xs, r}, yc, ys, yc1))
  +c2 : {ANode{xc, yc} == ANode{xs, ys} : Array<U32>} =
    Equal.trans(Array<U32>, ANode{xc, yc}, ANode{xs, yc}, ANode{xs, ys},
      Equal.cong(Array<U32>, Array<U32>, l => ANode{l, yc}, xc, xs, xc2),
      Equal.cong(Array<U32>, Array<U32>, r => ANode{xs, r}, yc, ys, yc2))
  +c3 : {ANode{xc, yc} == ANode{xs, ys} : Array<U32>} =
    Equal.trans(Array<U32>, ANode{xc, yc}, ANode{xs, yc}, ANode{xs, ys},
      Equal.cong(Array<U32>, Array<U32>, l => ANode{l, yc}, xc, xs, xc3),
      Equal.cong(Array<U32>, Array<U32>, r => ANode{xs, r}, yc, ys, yc3))
  +d1 : {ANode{xd, yd} == ANode{xs, ys} : Array<U32>} =
    Equal.trans(Array<U32>, ANode{xd, yd}, ANode{xs, yd}, ANode{xs, ys},
      Equal.cong(Array<U32>, Array<U32>, l => ANode{l, yd}, xd, xs, xd1),
      Equal.cong(Array<U32>, Array<U32>, r => ANode{xs, r}, yd, ys, yd1))
  +d2 : {ANode{xd, yd} == ANode{xs, ys} : Array<U32>} =
    Equal.trans(Array<U32>, ANode{xd, yd}, ANode{xs, yd}, ANode{xs, ys},
      Equal.cong(Array<U32>, Array<U32>, l => ANode{l, yd}, xd, xs, xd2),
      Equal.cong(Array<U32>, Array<U32>, r => ANode{xs, r}, yd, ys, yd2))
  +d3 : {ANode{xd, yd} == ANode{xs, ys} : Array<U32>} =
    Equal.trans(Array<U32>, ANode{xd, yd}, ANode{xs, yd}, ANode{xs, ys},
      Equal.cong(Array<U32>, Array<U32>, l => ANode{l, yd}, xd, xs, xd3),
      Equal.cong(Array<U32>, Array<U32>, r => ANode{xs, r}, yd, ys, yd3))
  (ANode{xc, yc}, (ANode{xd, yd}, (((c1, c2), c3), ((d1, d2), d3))))

def K.dup4p(a: Array<U32>) ->
  &c: Array<U32> -> &d: Array<U32> ->
    ((({c == a : Array<U32>} & {c == a : Array<U32>}) & {c == a : Array<U32>})
     & (({d == a : Array<U32>} & {d == a : Array<U32>}) & {d == a : Array<U32>})):
  match a:
    case ALeaf{+x}:
      (ALeaf{x}, (ALeaf{x}, ((({==}, {==}), {==}), (({==}, {==}), {==}))))
    case ANode{xs, ys}:
      K.dup4p_node(xs, ys, K.dup4p(xs), K.dup4p(ys))
def K.dp4(+d: Nat, -a: Array<U32>, -aL: Array<U32>,
    +rs: +List<U32>, +tb: Nat, +words: Nat, +w: Nat, +v: U32,
    dp: &c: Array<U32> -> &dd: Array<U32> ->
      ((({c == aL : Array<U32>} & {c == aL : Array<U32>})
        & {c == aL : Array<U32>})
       & (({dd == aL : Array<U32>} & {dd == aL : Array<U32>})
        & {dd == aL : Array<U32>})),
    cont: @c: Array<U32> -> @dd: Array<U32> ->
      {c == aL : Array<U32>} -> {c == aL : Array<U32>} ->
      {c == aL : Array<U32>} ->
      {dd == aL : Array<U32>} -> {dd == aL : Array<U32>} ->
      {dd == aL : Array<U32>} ->
      Exists(Array<U32>, b =>
        CM.CM.Store(d, 0n, b, PK.PK.FM(tb, words, rs))
        & {b == Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0,
              (a, v)) : Array<U32>})) ->
  Exists(Array<U32>, b =>
    CM.CM.Store(d, 0n, b, PK.PK.FM(tb, words, rs))
    & {b == Fill.pack_go(Nat.add(Nat.mul(0n, 5n), 1n), 0, 0n, w, 0,
          (a, v)) : Array<U32>}):
  (c, r1) = dp
  (dd, pe) = r1
  (((ec1, ec2), ec3), ((ed1, ed2), ed3)) = pe
  cont(c, dd, ec1, ec2, ec3, ed1, ed2, ed3)


# ---------------------------------------------------------------------------
# Small arithmetic bounds for the final composition
# ---------------------------------------------------------------------------

def Core.le256_4tb(+tb: Nat,
    +h: {Nat.is_le(768n, tb) == True{} : Bool}) ->
  {Nat.is_le(256n, Nat.mul(4n, tb)) == True{} : Bool}:
  +h1 : {Nat.is_le(Nat.mul(4n, 768n), Nat.mul(4n, tb)) == True{} : Bool} =
    CB.CB.is_le_mul_r(768n, tb, 4n, h)
  +h2 : {Nat.is_le(256n, Nat.mul(4n, 768n)) == True{} : Bool} = {==}
  NatProof.Nat.is_le_trans(256n, Nat.mul(4n, 768n), Nat.mul(4n, tb), h2, h1)

def Core.le256_tb(+tb: Nat,
    +h: {Nat.is_le(768n, tb) == True{} : Bool}) ->
  {Nat.is_le(256n, tb) == True{} : Bool}:
  NatProof.Nat.is_le_trans(256n, 768n, tb, {==}, h)

def Core.lt4tb_pow(+d: Nat, +tb: Nat, +words: Nat,
    +hcapLt: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
                FT.FT.pow2(d)) == True{} : Bool}) ->
  {Nat.is_lt(Nat.mul(4n, tb), FT.FT.pow2(d)) == True{} : Bool}:
  +hle1 : {Nat.is_le(tb, Nat.add(tb, words)) == True{} : Bool} =
    CB.CB.is_le_add_self_r(tb, words)
  +hle2 : {Nat.is_le(Nat.mul(4n, tb), Nat.mul(4n, Nat.add(tb, words)))
           == True{} : Bool} =
    CB.CB.is_le_mul_r(tb, Nat.add(tb, words), 4n, hle1)
  +hle3 : {Nat.is_le(Nat.mul(4n, Nat.add(tb, words)),
                     Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n)) == True{}
           : Bool} =
    CB.CB.is_le_add_self_r(Nat.mul(4n, Nat.add(tb, words)), 4n)
  +hle4 : {Nat.is_le(Nat.mul(4n, tb),
                     Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n)) == True{}
           : Bool} =
    NatProof.Nat.is_le_trans(Nat.mul(4n, tb),
      Nat.mul(4n, Nat.add(tb, words)),
      Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n), hle2, hle3)
  NatProof.Nat.is_le_lt_trans(Nat.mul(4n, tb),
    Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n), FT.FT.pow2(d), hle4, hcapLt)

def Core.le256_pow(+d: Nat, +tb: Nat, +words: Nat,
    +hcapLt: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
                FT.FT.pow2(d)) == True{} : Bool},
    +h768: {Nat.is_le(768n, tb) == True{} : Bool}) ->
  {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool}:
  +h4 : {Nat.is_lt(Nat.mul(4n, tb), FT.FT.pow2(d)) == True{} : Bool} =
    Core.lt4tb_pow(d, tb, words, hcapLt)
  +h256 : {Nat.is_le(256n, Nat.mul(4n, tb)) == True{} : Bool} =
    Core.le256_4tb(tb, h768)
  NatProof.Nat.is_le_of_lt(256n, FT.FT.pow2(d),
    NatProof.Nat.is_le_lt_trans(256n, Nat.mul(4n, tb), FT.FT.pow2(d), h256,
      h4))

def Core.le_tbw_no(+tb: Nat, +words: Nat, +no: Nat,
    +h: {Nat.is_le(Nat.add(Nat.mul(4n, tb), Nat.mul(words, 4n)), no)
         == True{} : Bool}) ->
  {Nat.is_le(Nat.add(tb, words), no) == True{} : Bool}:
  +h1 : {Nat.is_le(tb, Nat.mul(4n, tb)) == True{} : Bool} = PK.PK.le4(tb)
  +h2 : {Nat.is_le(words, Nat.mul(words, 4n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(words, Nat.mul(4n, words), Nat.mul(words, 4n),
      CB.CB.mul_comm(4n, words), PK.PK.le4(words))
  +h3 : {Nat.is_le(Nat.add(tb, words),
                   Nat.add(Nat.mul(4n, tb), Nat.mul(words, 4n))) == True{}
         : Bool} =
    CB.CB.is_le_add(tb, Nat.mul(4n, tb), words, Nat.mul(words, 4n), h1, h2)
  NatProof.Nat.is_le_trans(Nat.add(tb, words),
    Nat.add(Nat.mul(4n, tb), Nat.mul(words, 4n)), no, h3, h)

def Core.lt512_len(+d: Nat, +xs: +List<U32>,
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hlen: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat}) ->
  {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool}:
  +h512L : {Nat.is_le(512n, CS.CS.len(xs)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(512n, FT.FT.pow2(d), CS.CS.len(xs),
      Equal.sym(Nat, CS.CS.len(xs), FT.FT.pow2(d), hlen), h512)
  NatProof.Nat.is_lt_le_trans(256n, 512n, CS.CS.len(xs), {==}, h512L)

# The result-cell read is invariant under a propositional equality of the
# array the count machine ran on.
def Core.read_cong(-a1: Array<U32>, -a2: Array<U32>,
    +e: {a1 == a2 : Array<U32>},
    +fb: U32, +oU: U32, +kU: U32, +pb: U32) ->
  {Arr.Arr.snd(Array<U32>, U32,
      Array.get(U32, DCount.dcount(a1, fb, oU, kU, pb), 512))
   == Arr.Arr.snd(Array<U32>, U32,
      Array.get(U32, DCount.dcount(a2, fb, oU, kU, pb), 512)) : U32}:
  +e1 : {DCount.dcount(a1, fb, oU, kU, pb)
         == DCount.dcount(a2, fb, oU, kU, pb) : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      z => DCount.dcount(z, fb, oU, kU, pb), a1, a2, e)
  +e2 : {Array.get(U32, DCount.dcount(a1, fb, oU, kU, pb), 512)
         == Array.get(U32, DCount.dcount(a2, fb, oU, kU, pb), 512)
         : Array<U32> & U32} =
    Equal.cong(Array<U32>, Array<U32> & U32,
      z => Array.get(U32, z, 512),
      DCount.dcount(a1, fb, oU, kU, pb), DCount.dcount(a2, fb, oU, kU, pb), e1)
  Equal.cong(Array<U32> & U32, U32,
    p => Arr.Arr.snd(Array<U32>, U32, p),
    Array.get(U32, DCount.dcount(a1, fb, oU, kU, pb), 512),
    Array.get(U32, DCount.dcount(a2, fb, oU, kU, pb), 512), e2)

# The deduplicated feedback list has the length of the deduplicated code list.
def K.flen_fbDedup(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +idxs: +List<Nat>) ->
  {K.flen(K.fbDedup(K.fbSel(G, C, g, idxs)))
   == CR.CR.nlen(CNL.CNL.dedup(BR.DC.selFb(G, C, g, idxs))) : Nat}:
  +hcode : {K.fbCodes(K.fbSel(G, C, g, idxs))
           == BR.DC.selFb(G, C, g, idxs) : +List<Nat>} =
    K.fbCodes_fbSel(G, C, g, idxs)
  +hcong : {CR.CR.nlen(CNL.CNL.dedup(K.fbCodes(K.fbSel(G, C, g, idxs))))
            == CR.CR.nlen(CNL.CNL.dedup(BR.DC.selFb(G, C, g, idxs))) : Nat} =
    Equal.cong(+List<Nat>, Nat,
      z => CR.CR.nlen(CNL.CNL.dedup(z)),
      K.fbCodes(K.fbSel(G, C, g, idxs)), BR.DC.selFb(G, C, g, idxs), hcode)
  Equal.trans(Nat,
    K.flen(K.fbDedup(K.fbSel(G, C, g, idxs))),
    CR.CR.nlen(CNL.CNL.dedup(K.fbCodes(K.fbSel(G, C, g, idxs)))),
    CR.CR.nlen(CNL.CNL.dedup(BR.DC.selFb(G, C, g, idxs))),
    K.len_dedupFb(K.fbSel(G, C, g, idxs)), hcong)

# ---------------------------------------------------------------------------
# The two result shapes of the final composition
# ---------------------------------------------------------------------------
#
# `OutF` is the shape `FB.dcount_fill_spec` returns (the count is tied to the
# code-level dedup list); `OutK` is the shape the review asks for (the count is
# the length of the deduplicated feedback list).

def Core.OutF(+d: Nat, arr: Array<U32>, +tb: Nat, +words: Nat,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +fb: U32, +oU: U32, +kU: U32, +pb: U32, +idxs: +List<Nat>,
    +rr: +List<U32>) -> Type:
  Exists(+List<U32>, xs1 => Exists(+List<Nat>, lt =>
    {Arr.Arr.snd(Array<U32>, U32,
       Array.get(U32, DCount.dcount(arr, fb, oU, kU, pb), 512))
     == U32.from_nat(CR.CR.nlen(lt)) : U32}
    & ({CR.CR.nlen(lt)
        == CR.CR.nlen(CNL.CNL.dedup(BR.DC.selFb(G, C, g, idxs))) : Nat}
       & (CR.CR.Count(0n, 256n, xs1, Nil{})
          & (CR.CR.Touch(0n, xs1, lt)
             & ({DD.DD.distinctB(lt) == True{} : Bool}
                & CR.CR.Agree(xs1, PK.PK.FM(tb, words, rr))))))))

def Core.OutK(+d: Nat, arr: Array<U32>, +tb: Nat, +words: Nat,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +fb: U32, +oU: U32, +kU: U32, +pb: U32, +idxs: +List<Nat>,
    +rr: +List<U32>) -> Type:
  Exists(+List<U32>, xs1 => Exists(+List<Nat>, lt =>
    {Arr.Arr.snd(Array<U32>, U32,
       Array.get(U32, DCount.dcount(arr, fb, oU, kU, pb), 512))
     == U32.from_nat(CR.CR.nlen(lt)) : U32}
    & ({CR.CR.nlen(lt)
        == K.flen(K.fbDedup(K.fbSel(G, C, g, idxs))) : Nat}
       & (CR.CR.Count(0n, 256n, xs1, Nil{})
          & (CR.CR.Touch(0n, xs1, lt)
             & ({DD.DD.distinctB(lt) == True{} : Bool}
                & CR.CR.Agree(xs1, PK.PK.FM(tb, words, rr))))))))

# The last step of the composition: the count theorem is about the array the
# fill returns; rewrite the fill term to the one built from the input array and
# the code-level dedup length to the feedback-level one.
def Core.finish(+d: Nat, -aR: Array<U32>, -a0: Array<U32>,
    +tb: Nat, +words: Nat,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +fb: U32, +oU: U32, +kU: U32, +pb: U32, +idxs: +List<Nat>,
    +rr: +List<U32>,
    +eF0: {aR == RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1,
             g2, g3, g4, C, a0) : Array<U32>},
    r: Core.OutF(d, Fill.pack(aR, tb, words), tb, words, G, C, g, g0, g1, g2,
      g3, g4, fb, oU, kU, pb, idxs, rr)) ->
  Core.OutK(d,
    Fill.pack(RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2,
      g3, g4, C, a0), tb, words),
    tb, words, G, C, g, g0, g1, g2, g3, g4, fb, oU, kU, pb, idxs, rr):
  (+xs1, (+lt, h)) = r
  (hread, (hfb, (hc, (ht, (hdst, hag))))) = h
  +eP : {Fill.pack(aR, tb, words)
         == Fill.pack(RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0,
              g1, g2, g3, g4, C, a0), tb, words) : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      z => Fill.pack(z, tb, words), aR,
      RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4,
        C, a0), eF0)
  +eC : {Arr.Arr.snd(Array<U32>, U32,
            Array.get(U32, DCount.dcount(Fill.pack(aR, tb, words), fb, oU, kU,
              pb), 512))
         == Arr.Arr.snd(Array<U32>, U32,
            Array.get(U32, DCount.dcount(
              Fill.pack(RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0,
                g1, g2, g3, g4, C, a0), tb, words), fb, oU, kU, pb), 512))
         : U32} =
    Core.read_cong(Fill.pack(aR, tb, words),
      Fill.pack(RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2,
        g3, g4, C, a0), tb, words), eP, fb, oU, kU, pb)
  +hread2 : {Arr.Arr.snd(Array<U32>, U32,
               Array.get(U32, DCount.dcount(
                 Fill.pack(RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb),
                   g0, g1, g2, g3, g4, C, a0), tb, words), fb, oU, kU, pb),
                 512))
             == U32.from_nat(CR.CR.nlen(lt)) : U32} =
    Equal.trans(U32,
      Arr.Arr.snd(Array<U32>, U32,
        Array.get(U32, DCount.dcount(
          Fill.pack(RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1,
            g2, g3, g4, C, a0), tb, words), fb, oU, kU, pb), 512)),
      Arr.Arr.snd(Array<U32>, U32,
        Array.get(U32, DCount.dcount(Fill.pack(aR, tb, words), fb, oU, kU, pb),
          512)),
      U32.from_nat(CR.CR.nlen(lt)),
      Equal.sym(U32,
        Arr.Arr.snd(Array<U32>, U32,
          Array.get(U32, DCount.dcount(Fill.pack(aR, tb, words), fb, oU, kU,
            pb), 512)),
        Arr.Arr.snd(Array<U32>, U32,
          Array.get(U32, DCount.dcount(
            Fill.pack(RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0,
              g1, g2, g3, g4, C, a0), tb, words), fb, oU, kU, pb), 512)),
        eC),
      hread)
  +hfb2 : {CR.CR.nlen(lt)
           == K.flen(K.fbDedup(K.fbSel(G, C, g, idxs))) : Nat} =
    Equal.trans(Nat, CR.CR.nlen(lt),
      CR.CR.nlen(CNL.CNL.dedup(BR.DC.selFb(G, C, g, idxs))),
      K.flen(K.fbDedup(K.fbSel(G, C, g, idxs))),
      hfb,
      Equal.sym(Nat,
        K.flen(K.fbDedup(K.fbSel(G, C, g, idxs))),
        CR.CR.nlen(CNL.CNL.dedup(BR.DC.selFb(G, C, g, idxs))),
        K.flen_fbDedup(G, C, g, idxs)))
  Tuple{xs1, Tuple{lt, (hread2, (hfb2, (hc, (ht, (hdst, hag)))))}} 

# The packed-table stage: from a live copy of the response-filled array and its
# model, run the certified count machine on `Fill.pack`.  Every table-side
# predicate (`TblOkU`, `CodeLt`, the response window) was derived by the fills
# before this def is called.
def Core.pack_stage(+d: Nat, aR: Array<U32>, -a0: Array<U32>,
    +rs0: +List<U32>, +tb: Nat, +words: Nat,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +no: Nat, +k: Nat, +idxs: +List<Nat>,
    +fb: U32, +oU: U32, +kU: U32, +pb: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen0: {CS.CS.len(rs0) == FT.FT.pow2(d) : Nat},
    hcount0: CR.CR.Count(0n, 256n, rs0, Nil{}),
    hset0: CR.CR.Set(no, k, 0n, rs0, idxs),
    +hkU: {U32.to_nat(kU) == k : Nat},
    +hkpos: {Nat.is_lt(0n, k) == True{} : Bool},
    +ho: {oU == U32.from_nat(no) : U32},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hefb: {fb == U32.from_nat(Nat.mul(4n, tb)) : U32},
    +h768: {Nat.is_le(768n, tb) == True{} : Bool},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hcapLt: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
                FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hk512: {Nat.is_lt(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hset_above: {Nat.is_le(Nat.add(Nat.mul(4n, tb), Nat.mul(words, 4n)), no)
                  == True{} : Bool},
    +hsmall: PT.PT.AllBytes(tb, words,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0)),
    +hr: PT.PT.RspCells(tb, words, d,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), idxs, K.kcodes(G, C, g)),
    +hcf: DCD.DC.NatCodesFromFeedback(G, C, g, idxs, K.kcodes(G, C, g)),
    y1: Array<U32>, y2: Array<U32>,
    +e1: {y1 == aR : Array<U32>},
    +e2: {y2 == y1 : Array<U32>},
    +e21: {y2 == aR : Array<U32>},
    +hsY1: CM.CM.Store(d, 0n, y1,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0)),
    +hsY2: CM.CM.Store(d, 0n, y2,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0)),
    +eF0: {aR == RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2,
             g3, g4, C, a0) : Array<U32>}) ->
  Core.OutK(d,
    Fill.pack(RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
      g4, C, a0), tb, words),
    tb, words, G, C, g, g0, g1, g2, g3, g4, fb, oU, kU, pb, idxs,
    RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
      rs0)):
  +hlenR : {CS.CS.len(
              RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
                g4, C, rs0)) == FT.FT.pow2(d) : Nat} =
    Equal.trans(Nat,
      CS.CS.len(RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2,
        g3, g4, C, rs0)), CS.CS.len(rs0), FT.FT.pow2(d),
      RP.RP.rows_len(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4,
        C, rs0), hlen0)
  +h4tblt : {Nat.is_lt(Nat.mul(4n, tb), FT.FT.pow2(d)) == True{} : Bool} =
    Core.lt4tb_pow(d, tb, words, hcapLt)
  +h256_4tb : {Nat.is_le(256n, Nat.mul(4n, tb)) == True{} : Bool} =
    Core.le256_4tb(tb, h768)
  +h256_tb : {Nat.is_le(256n, tb) == True{} : Bool} =
    Core.le256_tb(tb, h768)
  +hcap256 : {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool} =
    Core.le256_pow(d, tb, words, hcapLt, h768)
  +hd256R : {Nat.is_lt(256n, CS.CS.len(
               RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
                 g4, C, rs0))) == True{} : Bool} =
    Core.lt512_len(d,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), h512, hlenR)
  +hrowsB : K.SameFromTo(0n, 256n,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), rs0) =
    K.rows_same_below(256n, Nat.mul(words, 4n), Nat.mul(4n, tb), 0n, g0, g1,
      g2, g3, g4, C, rs0, h256_4tb)
  +hcountR : CR.CR.Count(0n, 256n,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), Nil{}) =
    K.count_same(256n, 0n,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), rs0, Nil{}, hrowsB, hcount0)
  +hFMBelow : K.SameFromTo(0n, 256n,
      PK.PK.FM(tb, words,
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0)),
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0)) =
    K.fm_same_below(256n, tb, words, 0n,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), h256_tb)
  +hcountFM : CR.CR.Count(0n, 256n,
      PK.PK.FM(tb, words,
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0)), Nil{}) =
    K.count_same(256n, 0n,
      PK.PK.FM(tb, words,
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0)),
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), Nil{}, hFMBelow, hcountR)
  +htouchFM : CR.CR.Touch(0n,
      PK.PK.FM(tb, words,
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0)), Nil{}) =
    Unit{}
  +hrowsSet : K.SameFromTo(no, k,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), rs0) =
    K.rows_same_above(k, Nat.mul(words, 4n), Nat.mul(4n, tb), no, g0, g1, g2,
      g3, g4, C, rs0, hset_above)
  +hrowsSet0 : K.SameFromTo(Nat.add(no, 0n), k,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), rs0) =
    K.sft_move(k, no, Nat.add(no, 0n),
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), rs0,
      Equal.sym(Nat, Nat.add(no, 0n), no, NatProof.NatPrf.add_zero(no)),
      hrowsSet)
  +hsetRows : CR.CR.Set(no, k, 0n,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), idxs) =
    K.set_same(k, no, 0n,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), rs0, idxs, hrowsSet0, hset0)
  +h_tbw_no : {Nat.is_le(Nat.add(tb, words), no) == True{} : Bool} =
    Core.le_tbw_no(tb, words, no, hset_above)
  +hFMSet : K.SameFromTo(no, k,
      PK.PK.FM(tb, words,
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0)),
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0)) =
    K.fm_same_above(k, tb, words, no,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), h_tbw_no)
  +hFMSet0 : K.SameFromTo(Nat.add(no, 0n), k,
      PK.PK.FM(tb, words,
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0)),
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0)) =
    K.sft_move(k, no, Nat.add(no, 0n),
      PK.PK.FM(tb, words,
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0)),
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0),
      Equal.sym(Nat, Nat.add(no, 0n), no, NatProof.NatPrf.add_zero(no)),
      hFMSet)
  +hsetFM : CR.CR.Set(no, k, 0n,
      PK.PK.FM(tb, words,
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0)), idxs) =
    K.set_same(k, no, 0n,
      PK.PK.FM(tb, words,
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0)),
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), idxs, hFMSet0, hsetRows)
  +hreadPair : {Array.get(U32, y2, U32.from_nat(Nat.mul(4n, tb)))
                == (y2, CS.CS.nth(
                  RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2,
                    g3, g4, C, rs0), Nat.mul(4n, tb))) : Array<U32> & U32} =
    AF.AF.read_pair(d, 0n, y2,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), Nat.mul(4n, tb), hd, h4tblt, hsY2,
      OldCells.CC.dup4(U32, y2))
  +hreadR : {Array.get(U32, aR, U32.from_nat(Nat.mul(4n, tb)))
             == (aR, CS.CS.nth(
               RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
                 g4, C, rs0), Nat.mul(4n, tb))) : Array<U32> & U32} =
    AF.AF.move_pair(y2, aR, U32.from_nat(Nat.mul(4n, tb)),
      CS.CS.nth(RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
        g4, C, rs0), Nat.mul(4n, tb)),
      e21, hreadPair)
  +epair : {(aR, CS.CS.nth(
               RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
                 g4, C, rs0), Nat.mul(4n, tb)))
            == (y1, CS.CS.nth(
               RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
                 g4, C, rs0), Nat.mul(4n, tb))) : Array<U32> & U32} =
    Equal.cong(Array<U32>, Array<U32> & U32,
      z => (z, CS.CS.nth(
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0), Nat.mul(4n, tb))),
      aR, y1, Equal.sym(Array<U32>, y1, aR, e1))
  +pre : {Array.get(U32, aR, U32.from_nat(Nat.mul(4n, tb)))
          == (y1, CS.CS.nth(
            RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4,
              C, rs0), Nat.mul(4n, tb))) : Array<U32> & U32} =
    Equal.trans(Array<U32> & U32,
      Array.get(U32, aR, U32.from_nat(Nat.mul(4n, tb))),
      (aR, CS.CS.nth(
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0), Nat.mul(4n, tb))),
      (y1, CS.CS.nth(
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0), Nat.mul(4n, tb))),
      hreadR, epair)
  Core.finish(d, aR, a0, tb, words, G, C, g, g0, g1, g2, g3, g4, fb, oU, kU,
    pb, idxs,
    RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
      rs0), eF0,
    BR.FB.dcount_fill_spec(d, aR, y1, e1,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), tb, words, CS.CS.nth(
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0), Nat.mul(4n, tb)), fb, oU, kU, pb, G, C, g, no, k, idxs,
      DCD.DC.selN(idxs, K.kcodes(G, C, g)), K.kcodes(G, C, g), hd, hlenR,
      hsY1, hcapLt, {==}, pre, hsmall, hefb, h768, hr, hkU, hkpos, ho, hno,
      hcap256, h512, hk512, hfit, hd256R, hidxlen, {==}, hcountFM, htouchFM,
      hsetFM, hcf))

# The response-fill stage: from the response fill's model (over the fill term
# `aSrc`) and a live equal value `aR`, duplicate `aR` into the read copy and
# the `aL` copy the packed fill needs, and run `pack_stage`.
def Core.resp_stage(+d: Nat, -a0: Array<U32>, aR: Array<U32>,
    -aSrc: Array<U32>,
    +rs0: +List<U32>, +tb: Nat, +words: Nat,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +eR: {aR == aSrc : Array<U32>},
    +eF0: {aR == RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2,
             g3, g4, C, a0) : Array<U32>},
    +no: Nat, +k: Nat, +idxs: +List<Nat>,
    +fb: U32, +oU: U32, +kU: U32, +pb: U32,
    rf: CM.CM.Store(d, 0n, aSrc,
        RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          rs0))
      & (PT.PT.AllBytes(tb, words,
          RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4,
            C, rs0))
        & PT.PT.RspCells(tb, words, d,
          RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4,
            C, rs0), idxs, K.kcodes(G, C, g))),
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen0: {CS.CS.len(rs0) == FT.FT.pow2(d) : Nat},
    hcount0: CR.CR.Count(0n, 256n, rs0, Nil{}),
    hset0: CR.CR.Set(no, k, 0n, rs0, idxs),
    +hkU: {U32.to_nat(kU) == k : Nat},
    +hkpos: {Nat.is_lt(0n, k) == True{} : Bool},
    +ho: {oU == U32.from_nat(no) : U32},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hefb: {fb == U32.from_nat(Nat.mul(4n, tb)) : U32},
    +h768: {Nat.is_le(768n, tb) == True{} : Bool},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hcapLt: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
                FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hk512: {Nat.is_lt(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hset_above: {Nat.is_le(Nat.add(Nat.mul(4n, tb), Nat.mul(words, 4n)), no)
                  == True{} : Bool},
    +hcf: DCD.DC.NatCodesFromFeedback(G, C, g, idxs, K.kcodes(G, C, g))) ->
  Core.OutK(d,
    Fill.pack(RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
      g4, C, a0), tb, words),
    tb, words, G, C, g, g0, g1, g2, g3, g4, fb, oU, kU, pb, idxs,
    RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
      rs0)):
  (hsSrc, (hsmall, hr)) = rf
  +hsR1 : CM.CM.Store(d, 0n, aR,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0)) =
    CM.CM.store_transport(d, 0n, aSrc, aR,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0), Equal.sym(Array<U32>, aR, aSrc, eR), hsSrc)
  R4.R4.dup2(Core.OutK(d,
      Fill.pack(RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2,
        g3, g4, C, a0), tb, words),
      tb, words, G, C, g, g0, g1, g2, g3, g4, fb, oU, kU, pb, idxs,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0)), aR,
    y1 => y2 => +e1 => +e2 =>
      +e21 : {y2 == aR : Array<U32>} = Equal.trans(Array<U32>, y2, y1, aR, e2, e1)
      +hsY2 : CM.CM.Store(d, 0n, y2,
          RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4,
            C, rs0)) =
        CM.CM.store_transport(d, 0n, aR, y2,
          RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4,
            C, rs0), Equal.sym(Array<U32>, y2, aR, e21), hsR1)
      R4.R4.dup2(Core.OutK(d,
          Fill.pack(RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2,
            g3, g4, C, a0), tb, words),
          tb, words, G, C, g, g0, g1, g2, g3, g4, fb, oU, kU, pb, idxs,
          RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4,
            C, rs0)), y2,
        z1 => z2 => +h1 => +h2 =>
          +h21 : {z2 == y2 : Array<U32>} =
            Equal.trans(Array<U32>, z2, z1, y2, h2, h1)
          +hsZ1 : CM.CM.Store(d, 0n, z1,
              RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
                g4, C, rs0)) =
            CM.CM.store_transport(d, 0n, y2, z1,
              RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
                g4, C, rs0), Equal.sym(Array<U32>, z1, y2, h1), hsY2)
          +hsZ2 : CM.CM.Store(d, 0n, z2,
              RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
                g4, C, rs0)) =
            CM.CM.store_transport(d, 0n, y2, z2,
              RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
                g4, C, rs0), Equal.sym(Array<U32>, z2, y2, h21), hsY2)
          +eZ1 : {z1 == y1 : Array<U32>} =
            Equal.trans(Array<U32>, z1, y2, y1, h1,
              Equal.trans(Array<U32>, y2, aR, y1, e21,
                Equal.sym(Array<U32>, y1, aR, e1)))
          +eZ21 : {z2 == y1 : Array<U32>} =
            Equal.trans(Array<U32>, z2, z1, y1, h2, eZ1)
          +eF0y : {y1 == RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0,
                     g1, g2, g3, g4, C, a0) : Array<U32>} =
            Equal.trans(Array<U32>, y1, aR,
              RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
                g4, C, a0), e1, eF0)
          Core.pack_stage(d, y1, a0, rs0, tb, words, G, C, g, g0, g1, g2, g3,
            g4, no, k, idxs, fb, oU, kU, pb, hd, hlen0, hcount0, hset0, hkU,
            hkpos, ho, hidxlen, hefb, h768, hno, hcapLt, hfit, h512, hk512,
            hset_above, hsmall, hr, hcf, z1, z2, eZ1, h2, eZ21, hsZ1, hsZ2,
            eF0y)))

# ---------------------------------------------------------------------------
# The composed kernel theorem
# ---------------------------------------------------------------------------
#
# The inputs are the guess and candidate lists, the guess index, the candidate
# index list, the array size/depth bounds, and the base model: the array holds
# the zero scratch (`Count(Nil)`) and the candidate-index range (`Set`).  The
# response fill and the packed fill are run inside, so no table cell, response
# cell or code predicate is a hypothesis.  The conclusion is the result cell of
# `dcount` on the fill's output, equal to the length of the deduplicated list of
# `Feedback.feedback(G[g], C[ci])` values over the candidate range.

def Core.dcount_feedback(+d: Nat, a0: Array<U32>, +rs0: +List<U32>,
    +tb: Nat, +words: Nat,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +no: Nat, +k: Nat, +idxs: +List<Nat>,
    +fb: U32, +oU: U32, +kU: U32, +pb: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen0: {CS.CS.len(rs0) == FT.FT.pow2(d) : Nat},
    hcount0: CR.CR.Count(0n, 256n, rs0, Nil{}),
    hset0: CR.CR.Set(no, k, 0n, rs0, idxs),
    +hkU: {U32.to_nat(kU) == k : Nat},
    +hkpos: {Nat.is_lt(0n, k) == True{} : Bool},
    +ho: {oU == U32.from_nat(no) : U32},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hefb: {fb == U32.from_nat(Nat.mul(4n, tb)) : U32},
    +h768: {Nat.is_le(768n, tb) == True{} : Bool},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hcapLt: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
                FT.FT.pow2(d)) == True{} : Bool},
    +hfitrow: {Nat.is_le(Nat.add(Nat.mul(4n, tb), Nat.mul(words, 4n)),
                 FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hk512: {Nat.is_lt(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hset_above: {Nat.is_le(Nat.add(Nat.mul(4n, tb), Nat.mul(words, 4n)), no)
                  == True{} : Bool},
    +h5: RP.RP.c5(C),
    +hg: {DCD.DC.nth_word(G, g)
          == g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))) : +List<Nat>},
    +hidx: RP.RP.IdxLt(idxs, RP.RP.wlen(C)),
    +hsize: {Nat.is_le(RP.RP.wlen(C), Nat.mul(words, 4n)) == True{} : Bool},
    +hlay: RP.RP.Lay(tb, words, d, idxs),
    hs0: CM.CM.Store(d, 0n, a0, rs0)) ->
  Core.OutK(d,
    Fill.pack(RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
      g4, C, a0), tb, words),
    tb, words, G, C, g, g0, g1, g2, g3, g4, fb, oU, kU, pb, idxs,
    RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
      rs0)):
  R4.R4.dup2(Core.OutK(d,
      Fill.pack(RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2,
        g3, g4, C, a0), tb, words),
      tb, words, G, C, g, g0, g1, g2, g3, g4, fb, oU, kU, pb, idxs,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0)), a0,
    x1 => x2 => +e1 => +e2 =>
      +e12 : {x1 == x2 : Array<U32>} = Equal.sym(Array<U32>, x2, x1, e2)
      +e2a : {x2 == a0 : Array<U32>} = Equal.trans(Array<U32>, x2, x1, a0, e2, e1)
      +hs2 : CM.CM.Store(d, 0n, x2, rs0) =
        CM.CM.store_transport(d, 0n, a0, x2, rs0,
          Equal.sym(Array<U32>, x2, a0, e2a), hs0)
      +hlen0le : {Nat.is_le(FT.FT.pow2(d), CS.CS.len(rs0)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(FT.FT.pow2(d), FT.FT.pow2(d), CS.CS.len(rs0),
          Equal.sym(Nat, CS.CS.len(rs0), FT.FT.pow2(d), hlen0),
          NatProof.Nat.is_le_refl(FT.FT.pow2(d)))
      +hcf : DCD.DC.NatCodesFromFeedback(G, C, g, idxs, K.kcodes(G, C, g)) =
        K.ncf_kcodes(G, C, g, idxs, hidx)
      rf = RP.RP.fill_spec(d, x2, rs0, tb, words, g0, g1, g2, g3, g4, C, idxs,
        K.kcodes(G, C, g), G, g, hd, hlen0le, hfitrow, h5, hcf, hsize, hidx,
        hlay, hg, hs2)
      +eR : {RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
               g4, C, x1)
             == RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2,
                  g3, g4, C, x2) : Array<U32>} =
        Equal.cong(Array<U32>, Array<U32>,
          z => RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
            g4, C, z), x1, x2, e12)
      +eF0 : {RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
                g4, C, x1)
              == RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2,
                   g3, g4, C, a0) : Array<U32>} =
        Equal.cong(Array<U32>, Array<U32>,
          z => RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
            g4, C, z), x1, a0, e1)
      Core.resp_stage(d, a0,
        RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          x1),
        RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
          x2), rs0, tb, words, G, C, g, g0, g1, g2, g3, g4, eR, eF0, no, k,
        idxs, fb, oU, kU, pb, rf, hd, hlen0, hcount0, hset0, hkU, hkpos, ho,
        hidxlen, hefb, h768, hno, hcapLt, hfit, h512, hk512, hset_above, hcf))
