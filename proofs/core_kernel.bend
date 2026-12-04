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
        case Con{w, more}:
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
