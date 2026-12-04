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
import ./core_list.bend as CS
import ./core_dcount.bend as DCD
import ./core_count.bend as CC
import ./core_distinct.bend as DD
import ./core_natlist.bend as CNL
import ./core_region.bend as CR
import ./core_nat.bend as CN
import ./nat.bend as NatProof
import ./logic.bend as Logic
import ./array.bend as Arr
import ./core_store.bend as CM
import ./fast_tbl.bend as FT
import ./core_run4.bend as R4
import ../src/core/dcount.bend as DCount
import ../src/core/packed.bend as Packed
import ../src/core/fill.bend as Fill
import ../src/feedback.bend as Feedback
import ./core_pack.bend as PK
import ./core_pack_tbl.bend as PT
import ./core_resp.bend as RP
import ../src/core/resp.bend as RSP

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

# ---------------------------------------------------------------------------
# The kernel theorem in solver form
# ---------------------------------------------------------------------------
#
# Given the guess list `G`, candidate list `C`, a candidate-index range holding
# `idxs`, a correctly filled packed table (`TblOkU`) and the code list `ks`
# (`NatCodesFromFeedback`), the certified count machine returns a result cell
# `from_nat(nlen lt)` where `nlen lt` is the number of distinct
# `Feedback.feedback(G[g], C[ci])` values over the range, and leaves the count
# cells cleared and the table/candidate range unchanged.
#
# The table predicate is still an explicit hypothesis here; the fill proof is
# the next slice (`proofs/core_fill.bend`).  Nothing about it is assumed
# silently: `DC.feedback_count` consumes `NatCodesFromFeedback` and the count
# machine consumes `TblOkU`/`CodeLt`.

def FB.dcount_feedback_go(-a: Array<U32>, +fb: U32, +oU: U32, +kU: U32, +pb: U32,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
    +g: Nat, +idxs: +List<Nat>, +ks: +List<Nat>,
    +selN: +List<Nat>, +xs0: +List<U32>,
    hcf: DCD.DC.NatCodesFromFeedback(G, C, g, idxs, ks),
    r: Exists(+List<U32>, xs1 => Exists(+List<Nat>, lt =>
      DCD.DC.DCountSpecP(DCount.dcount(a, fb, oU, kU, pb),
        CR.CR.nlen(lt), lt, ks, idxs, xs0, xs1)))) ->
  Exists(+List<U32>, xs1 => Exists(+List<Nat>, lt =>
    {Arr.Arr.snd(Array<U32>, U32, Array.get(U32,
       DCount.dcount(a, fb, oU, kU, pb), 512))
     == U32.from_nat(CR.CR.nlen(lt)) : U32}
    & ({CR.CR.nlen(lt)
        == CR.CR.nlen(CNL.CNL.dedup(DC.selFb(G, C, g, idxs))) : Nat}
       & (CR.CR.Count(0n, 256n, xs1, Nil{})
          & (CR.CR.Touch(0n, xs1, lt)
             & ({DD.DD.distinctB(lt) == True{} : Bool}
                & CR.CR.Agree(xs1, xs0))))))):
  (+xs1, (+lt, hspec)) = r
  (hread, (hpass, (hcnt, (hcount1, (htouch1, (hdist1, hagree1)))))) = hspec
  +hfb : {CR.CR.nlen(lt)
          == CR.CR.nlen(CNL.CNL.dedup(DC.selFb(G, C, g, idxs))) : Nat} =
    DC.feedback_count(G, C, g, idxs, ks, lt, hcf, hpass)
  Tuple{xs1, Tuple{lt,
    (hread, (hfb, (hcount1, (htouch1, (hdist1, hagree1)))))}}

def FB.dcount_feedback_spec(+d: Nat, a: Array<U32>, +xs0: +List<U32>,
    +fb: U32, +oU: U32, +kU: U32, +pb: U32,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ks: +List<Nat>,
    +hkU: {U32.to_nat(kU) == k : Nat},
    +hkpos: {Nat.is_lt(0n, k) == True{} : Bool},
    +ho: {oU == U32.from_nat(no) : U32},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {CS.CS.len(xs0) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hk512: {Nat.is_lt(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs0)) == True{} : Bool},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hselN: {selN == DCD.DC.selN(idxs, ks) : +List<Nat>},
    hs: CM.CM.Store(d, 0n, a, xs0),
    hcount: CR.CR.Count(0n, 256n, xs0, Nil{}),
    htouch: CR.CR.Touch(0n, xs0, Nil{}),
    hset: CR.CR.Set(no, k, 0n, xs0, idxs),
    htbl: DCD.DC.TblOkU(fb, xs0, idxs, ks),
    hclt: DCD.DC.CodeLt(idxs, ks),
    hcf: DCD.DC.NatCodesFromFeedback(G, C, g, idxs, ks)) ->
  Exists(+List<U32>, xs1 => Exists(+List<Nat>, lt =>
    {Arr.Arr.snd(Array<U32>, U32, Array.get(U32,
       DCount.dcount(a, fb, oU, kU, pb), 512))
     == U32.from_nat(CR.CR.nlen(lt)) : U32}
    & ({CR.CR.nlen(lt)
        == CR.CR.nlen(CNL.CNL.dedup(DC.selFb(G, C, g, idxs))) : Nat}
       & (CR.CR.Count(0n, 256n, xs1, Nil{})
          & (CR.CR.Touch(0n, xs1, lt)
             & ({DD.DD.distinctB(lt) == True{} : Bool}
                & CR.CR.Agree(xs1, xs0))))))):
  FB.dcount_feedback_go(a, fb, oU, kU, pb, G, C, g, idxs, ks, selN, xs0,
    hcf,
    R4.R4.dcount_spec(d, a, xs0, fb, oU, kU, pb,
      no, k, idxs, selN, ks, hkU, hkpos, ho, hno, hd, hlen, hcap, h512,
      hk512, hfit, hd256, hidxlen, hselN, hs, hcount, htouch, hset, htbl,
      hclt))

# ---------------------------------------------------------------------------
# The kernel theorem with the fill composed in
# ---------------------------------------------------------------------------
#
# `PT.fill_spec` proves `TblOkU` and `CodeLt` for the array the packed fill
# returns, so neither is a hypothesis here: the table side is the fill's own
# input contract (`PT.RspCells`, `PT.Small`).  This is the form a solver uses:
# build the response table, pack it, count the distinct feedbacks.

def FB.dcount_fill_go(+d: Nat, aP: Array<U32>, +fb: U32, +oU: U32, +kU: U32, +pb: U32,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>, +ks: +List<Nat>,
    +xs0: +List<U32>,
    +hkU: {U32.to_nat(kU) == k : Nat},
    +hkpos: {Nat.is_lt(0n, k) == True{} : Bool},
    +ho: {oU == U32.from_nat(no) : U32},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlenFM: {CS.CS.len(xs0) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hk512: {Nat.is_lt(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs0)) == True{} : Bool},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hselN: {selN == DCD.DC.selN(idxs, ks) : +List<Nat>},
    hcount: CR.CR.Count(0n, 256n, xs0, Nil{}),
    htouch: CR.CR.Touch(0n, xs0, Nil{}),
    hset: CR.CR.Set(no, k, 0n, xs0, idxs),
    hcf: DCD.DC.NatCodesFromFeedback(G, C, g, idxs, ks),
    r: CM.CM.Store(d, 0n, aP, xs0)
       & (DCD.DC.TblOkU(fb, xs0, idxs, ks) & DCD.DC.CodeLt(idxs, ks))) ->
  Exists(+List<U32>, xs1 => Exists(+List<Nat>, lt =>
    {Arr.Arr.snd(Array<U32>, U32, Array.get(U32,
       DCount.dcount(aP, fb, oU, kU, pb), 512))
     == U32.from_nat(CR.CR.nlen(lt)) : U32}
    & ({CR.CR.nlen(lt)
        == CR.CR.nlen(CNL.CNL.dedup(DC.selFb(G, C, g, idxs))) : Nat}
       & (CR.CR.Count(0n, 256n, xs1, Nil{})
          & (CR.CR.Touch(0n, xs1, lt)
             & ({DD.DD.distinctB(lt) == True{} : Bool}
                & CR.CR.Agree(xs1, xs0))))))):
  (hsP, (htbl, hclt)) = r
  FB.dcount_feedback_spec(d, aP, xs0, fb, oU, kU, pb, G, C, g, no, k, idxs,
    selN, ks, hkU, hkpos, ho, hno, hd, hlenFM, hcap, h512, hk512, hfit, hd256,
    hidxlen, hselN, hsP, hcount, htouch, hset, htbl, hclt, hcf)

def FB.dcount_fill_spec(+d: Nat, a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    +rs: +List<U32>, +tb: Nat, +words: Nat, +v0: U32,
    +fb: U32, +oU: U32, +kU: U32, +pb: U32,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +g: Nat,
    +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>, +ks: +List<Nat>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlenR: {CS.CS.len(rs) == FT.FT.pow2(d) : Nat},
    hs: CM.CM.Store(d, 0n, aL, rs),
    +hcapLt: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
                FT.FT.pow2(d)) == True{} : Bool},
    +hv: {v0 == CS.CS.nth(rs, Nat.mul(4n, tb)) : U32},
    pre: {Array.get(U32, a, U32.from_nat(Nat.mul(4n, tb))) == (aL, v0)
          : Array<U32> & U32},
    +hsmall: PT.PT.AllBytes(tb, words, rs),
    +hefb: {fb == U32.from_nat(Nat.mul(4n, tb)) : U32},
    +h768: {Nat.is_le(768n, tb) == True{} : Bool},
    +hr: PT.PT.RspCells(tb, words, d, rs, idxs, ks),
    +hkU: {U32.to_nat(kU) == k : Nat},
    +hkpos: {Nat.is_lt(0n, k) == True{} : Bool},
    +ho: {oU == U32.from_nat(no) : U32},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hcap256: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hk512: {Nat.is_lt(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +hd256R: {Nat.is_lt(256n, CS.CS.len(rs)) == True{} : Bool},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hselN: {selN == DCD.DC.selN(idxs, ks) : +List<Nat>},
    hcount: CR.CR.Count(0n, 256n, PK.PK.FM(tb, words, rs), Nil{}),
    htouch: CR.CR.Touch(0n, PK.PK.FM(tb, words, rs), Nil{}),
    hset: CR.CR.Set(no, k, 0n, PK.PK.FM(tb, words, rs), idxs),
    hcf: DCD.DC.NatCodesFromFeedback(G, C, g, idxs, ks)) ->
  Exists(+List<U32>, xs1 => Exists(+List<Nat>, lt =>
    {Arr.Arr.snd(Array<U32>, U32, Array.get(U32,
       DCount.dcount(Fill.pack(a, tb, words), fb, oU, kU, pb), 512))
     == U32.from_nat(CR.CR.nlen(lt)) : U32}
    & ({CR.CR.nlen(lt)
        == CR.CR.nlen(CNL.CNL.dedup(DC.selFb(G, C, g, idxs))) : Nat}
       & (CR.CR.Count(0n, 256n, xs1, Nil{})
          & (CR.CR.Touch(0n, xs1, lt)
             & ({DD.DD.distinctB(lt) == True{} : Bool}
                & CR.CR.Agree(xs1, PK.PK.FM(tb, words, rs)))))))):
  +hlenFM : {CS.CS.len(PK.PK.FM(tb, words, rs)) == FT.FT.pow2(d) : Nat} =
    Equal.trans(Nat, CS.CS.len(PK.PK.FM(tb, words, rs)), CS.CS.len(rs),
      FT.FT.pow2(d), PK.PK.fm_len(tb, words, rs), hlenR)
  +hd256FM : {Nat.is_lt(256n, CS.CS.len(PK.PK.FM(tb, words, rs)))
              == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(256n, CS.CS.len(PK.PK.FM(tb, words, rs))),
      Nat.is_lt(256n, CS.CS.len(rs)),
      True{},
      Equal.sym(Bool,
        Nat.is_lt(256n, CS.CS.len(rs)),
        Nat.is_lt(256n, CS.CS.len(PK.PK.FM(tb, words, rs))),
        Equal.cong(Nat, Bool, z => Nat.is_lt(256n, z), CS.CS.len(rs),
          CS.CS.len(PK.PK.FM(tb, words, rs)),
          Equal.sym(Nat, CS.CS.len(PK.PK.FM(tb, words, rs)), CS.CS.len(rs),
            PK.PK.fm_len(tb, words, rs)))),
      hd256R)
  FB.dcount_fill_go(d, Fill.pack(a, tb, words), fb, oU, kU, pb, G, C, g, no, k,
    idxs, selN, ks, PK.PK.FM(tb, words, rs), hkU, hkpos, ho, hno, hd, hlenFM,
    hcap256, h512, hk512, hfit, hd256FM, hidxlen, hselN, hcount, htouch, hset,
    hcf,
    PT.PT.fill_spec(d, a, aL, eaL, rs, tb, words, v0, idxs, ks, fb, hd, hlenR,
      hs, hcapLt, hv, pre, hsmall, hefb, h768, hr))



# ---------------------------------------------------------------------------
# The packed table with the response layer discharged
# ---------------------------------------------------------------------------
#
# `PT.fill_spec` used to take the response-window predicates (`AllBytes`,
# `RspCells`) as hypotheses.  This theorem supplies them from the response
# fill's own proof, so the table side is fully derived: what remains is the
# input (five-letter candidate list, the guess word, the code list) and the
# read fact `pre` of the row's first slot.

def FB.fill_resp_spec(+d: Nat, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    +rs0: +List<U32>, +tb: Nat, +words: Nat, +v0: U32,
    +idxs: +List<Nat>, +ks: +List<Nat>, +fb: U32,
    +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +C: +List<+List<Nat>>, +G: +List<+List<Nat>>, +g: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlenR: {CS.CS.len(rs0) == FT.FT.pow2(d) : Nat},
    hs: CM.CM.Store(d, 0n, aL,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0)),
    +hcapLt: {Nat.is_lt(Nat.add(Nat.mul(4n, Nat.add(tb, words)), 4n),
                FT.FT.pow2(d)) == True{} : Bool},
    +hfitrow: {Nat.is_le(Nat.add(Nat.mul(4n, tb), Nat.mul(words, 4n)),
                FT.FT.pow2(d)) == True{} : Bool},
    +hle0: {Nat.is_le(FT.FT.pow2(d), CS.CS.len(rs0)) == True{} : Bool},
    +hv: {v0 == CS.CS.nth(
            RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4,
              C, rs0), Nat.mul(4n, tb)) : U32},
    pre: {Array.get(U32, a, U32.from_nat(Nat.mul(4n, tb))) == (aL, v0)
          : Array<U32> & U32},
    +h5: RP.RP.c5(C),
    +hcf: DCD.DC.NatCodesFromFeedback(G, C, g, idxs, ks),
    +hsize: {Nat.is_le(RP.RP.wlen(C), Nat.mul(words, 4n)) == True{} : Bool},
    +hidx: RP.RP.IdxLt(idxs, RP.RP.wlen(C)),
    +hlay: RP.RP.Lay(tb, words, d, idxs),
    +hg: {DCD.DC.nth_word(G, g)
          == g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))) : +List<Nat>},
    +hefb: {fb == U32.from_nat(Nat.mul(4n, tb)) : U32},
    +h768: {Nat.is_le(768n, tb) == True{} : Bool}) ->
  CM.CM.Store(d, 0n, Fill.pack(a, tb, words),
    PK.PK.FM(tb, words,
      RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
        rs0)))
  & (DCD.DC.TblOkU(fb,
       PK.PK.FM(tb, words,
         RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4,
           C, rs0)), idxs, ks)
     & DCD.DC.CodeLt(idxs, ks)):
  +hlenR2 : {CS.CS.len(RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0,
                g1, g2, g3, g4, C, rs0)) == FT.FT.pow2(d) : Nat} =
    Equal.trans(Nat,
      CS.CS.len(RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2,
        g3, g4, C, rs0)), CS.CS.len(rs0), FT.FT.pow2(d),
      RP.RP.rows_len(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4,
        C, rs0),
      hlenR)
  +hv2 : {v0 == CS.CS.nth(
            RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4,
              C, rs0), Nat.mul(4n, tb)) : U32} = hv
  PT.PT.fill_spec(d, a, aL, eaL,
    RP.RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
      rs0),
    tb, words, v0, idxs, ks, fb, hd, hlenR2, hs, hcapLt, hv2, pre,
    RP.RP.rows_small(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4,
      C, rs0, h5, d, hle0, hfitrow),
    hefb, h768,
    RP.RP.rsp_cells(tb, words, d, rs0, idxs, ks, C, g0, g1, g2, g3, g4, G, g,
      h5, hcf, hsize, hidx, hlay, hg, hle0, hfitrow))
