# The capacity lookup is a lower bound once the class count is bounded.
#
# `LBS.capbound_sound` turns "every node has at most `k` children" into
# `capbound(|S|, k) <= cost(t, S)`. The engine has no such bound on the tree it
# rebuilds: it only knows that a guess splits a candidate list into at most `k`
# feedback classes. This module joins the two: a valid tree whose unused
# children are removed is still valid, costs no more, and has at most `k`
# children per node, so the capacity bound holds for every valid tree.
#
# The width of the pruned node follows from `KU.kids_le_classes`: the kept
# children are pairwise distinct and each feedback is realized by a candidate.
import Base
import ../src/tree.bend as Tree
import ../src/feedback.bend as Feedback
import ../src/groups.bend as Groups
import ../src/fast/bounds.bend as B
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./feedback.bend as FbProof
import ./classbound_nat.bend as CB
import ./classbound.bend as CBS
import ./lb_twice.bend as Twice
import ./lb_nodup.bend as NodupProof
import ./lb_classes.bend as Part
import ./nodecost.bend as NodeCost
import ./groupcost.bend as GC
import ./lb_capacity.bend as Cap
import ./lb_capacity_sound.bend as LBS
import ./cover_list.bend as CoverList
import ./cover_kids.bend as CK
import ./fast_kup.bend as KU
import ./fast_glue.bend as FG
import ./fast_fb5.bend as FF5
import ./fast_tbl.bend as FT
import ../src/solve_fast.bend as SolveFast
import ./groupsdistinct.bend as GD
import ./cover_groups.bend as CoverGroups
import ./cover_oracle.bend as CoverOracle
import ./kids.bend as KidsProof
import ./cover.bend as Cover
import ./fast_cap.bend as CT
import ./fast_geo.bend as GL
import ./fast_view.bend as EV
import ./array.bend as Arr
import ../src/fast/geo.bend as G
import ../src/fast/sec.bend as S
import ../src/fast/heur.bend as H

# ---------------------------------------------------------------------------
# The pruned child list
# ---------------------------------------------------------------------------

# A child is kept when a candidate of the list still gives its feedback and no
# earlier child of the same node carries that feedback.
def CL.pkeep(+f: +List<Feedback.Color>, +g: +List<Nat>,
    +S: +List<+List<Nat>>, +pre: +List<+List<Feedback.Color>>) -> Bool:
  Bool.and(KU.KU.mem_fb(f, KU.KU.map_fb(g, S)), Bool.not(KU.KU.mem_fb(f, pre)))

# One step of the pruned list: keep the child with its pruned subtree, or skip.
def CL.pstep(+f: +List<Feedback.Color>, +t: Tree.Tree,
    +rest: +List<Tree.Child>, kept: Bool) -> +List<Tree.Child>:
  match kept:
    case True{}:
      Tree.Child{f, t} <> rest
    case False{}:
      rest

# The pruned children of a node whose guess is `g`: `S0` is the candidate list
# of the node, `rem` the candidates not yet claimed by an earlier child, and
# `pre` the feedbacks of the children already passed.
def CL.pkids(+kids: +List<Tree.Child>, +g: +List<Nat>,
    +S0: +List<+List<Nat>>, +rem: +List<+List<Nat>>,
    +pre: +List<+List<Feedback.Color>>) -> +List<Tree.Child>:
  match kids:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      match c:
        case Tree.Child{+f, +t}:
          match t:
            case Tree.Node{+gt, +ckids}:
              CL.pstep(f,
                Tree.Node{gt, CL.pkids(ckids, gt, Part.LB.keepw_b(g, f, rem),
                  Part.LB.keepw_b(g, f, rem), Nil{})},
                CL.pkids(rest, g, S0, Part.LB.remw(g, f, rem), f <> pre),
                CL.pkeep(f, g, S0, pre))

# ---------------------------------------------------------------------------
# The class bound carried as a boolean
# ---------------------------------------------------------------------------

# Every guess of `G` splits `S` into at most `k` feedback classes.
def CL.gb(+G: +List<+List<Nat>>, +S: +List<+List<Nat>>, +k: Nat) -> Bool:
  match G:
    case Nil{}:
      True{}
    case Con{+g, +t}:
      Bool.and(Nat.is_le(KU.KU.classes(g, S), k), CL.gb(t, S, k))

# The bound at a guess that occurs in the list.
def CL.gb_at(+G: +List<+List<Nat>>, +S: +List<+List<Nat>>, +k: Nat,
    +g: +List<Nat>, +h: {CL.gb(G, S, k) == True{} : Bool},
    +hm: {KU.KU.mem_word(g, G) == True{} : Bool}) ->
  {Nat.is_le(KU.KU.classes(g, S), k) == True{} : Bool}:
  match G:
    case Nil{}:
      Empty.absurd({Nat.is_le(KU.KU.classes(g, S), k) == True{} : Bool},
        Logic.Proof.false_ne_true(hm))
    case Con{+g0, +t}:
      +hb : {Bool.and(Nat.is_le(KU.KU.classes(g0, S), k), CL.gb(t, S, k)) == True{} : Bool} =
        h
      +hl : {Nat.is_le(KU.KU.classes(g0, S), k) == True{} : Bool} =
        Logic.Proof.and_true_l(Nat.is_le(KU.KU.classes(g0, S), k), CL.gb(t, S, k), hb)
      +hr : {CL.gb(t, S, k) == True{} : Bool} =
        Logic.Proof.and_true_r(Nat.is_le(KU.KU.classes(g0, S), k), CL.gb(t, S, k), hb)
      KU.KU.or_elim({Nat.is_le(KU.KU.classes(g, S), k) == True{} : Bool},
        Feedback.word_eq(g, g0), KU.KU.mem_word(g, t), hm,
        heq =>
          +eg : {g == g0 : +List<Nat>} = CoverList.Cover.word_eq_true(g, g0, heq)
          Equal.trans(Bool, Nat.is_le(KU.KU.classes(g, S), k),
            Nat.is_le(KU.KU.classes(g0, S), k), True{},
            Equal.cong(+List<Nat>, Bool, z => Nat.is_le(KU.KU.classes(z, S), k),
              g, g0, eg),
            hl),
        hmt => CL.gb_at(t, S, k, g, hr, hmt))

# The bound is inherited by a word subset of the candidate list.
def CL.gb_subset(+G: +List<+List<Nat>>, +S: +List<+List<Nat>>,
    +S2: +List<+List<Nat>>, +k: Nat, +hs: {KU.KU.word_subset(S2, S) == True{} : Bool},
    +h: {CL.gb(G, S, k) == True{} : Bool}) -> {CL.gb(G, S2, k) == True{} : Bool}:
  match G:
    case Nil{}:
      {==}
    case Con{+g, +t}:
      +hb : {Bool.and(Nat.is_le(KU.KU.classes(g, S), k), CL.gb(t, S, k)) == True{} : Bool} =
        h
      +hl : {Nat.is_le(KU.KU.classes(g, S), k) == True{} : Bool} =
        Logic.Proof.and_true_l(Nat.is_le(KU.KU.classes(g, S), k), CL.gb(t, S, k), hb)
      +hr : {CL.gb(t, S, k) == True{} : Bool} =
        Logic.Proof.and_true_r(Nat.is_le(KU.KU.classes(g, S), k), CL.gb(t, S, k), hb)
      +hm : {Nat.is_le(KU.KU.classes(g, S2), KU.KU.classes(g, S)) == True{} : Bool} =
        KU.KU.classes_mono_subset(g, S2, S, hs)
      Logic.Proof.and_intro(Nat.is_le(KU.KU.classes(g, S2), k), CL.gb(t, S2, k),
        NatProof.Nat.is_le_trans(KU.KU.classes(g, S2), KU.KU.classes(g, S), k, hm, hl),
        CL.gb_subset(t, S, S2, k, hs, hr))

# ---------------------------------------------------------------------------
# Filter facts
# ---------------------------------------------------------------------------

# The kept filter is a word subset of the list.
def CL.keepw_subset_go(+g: +List<Nat>, +f: +List<Feedback.Color>,
    +h: +List<Nat>, +t: +List<+List<Nat>>, b: Bool,
    +eb: {b == Part.LB.keep(g, f, h) : Bool},
    +ih: {KU.KU.word_subset(Part.LB.keepw_b(g, f, t), t) == True{} : Bool}) ->
  {KU.KU.word_subset(Part.LB.keepw_of(g, f, h, t, b), h <> t) == True{} : Bool}:
  match b:
    case True{}:
      Logic.Proof.and_intro(KU.KU.mem_word(h, h <> t),
        KU.KU.word_subset(Part.LB.keepw_b(g, f, t), h <> t),
        KU.KU.or_l(Feedback.word_eq(h, h), KU.KU.mem_word(h, t), KU.KU.word_eq_refl(h)),
        KU.KU.word_subset_cons_r(Part.LB.keepw_b(g, f, t), h, t, ih))
    case False{}:
      KU.KU.word_subset_cons_r(Part.LB.keepw_b(g, f, t), h, t, ih)

def CL.keepw_subset(+g: +List<Nat>, +f: +List<Feedback.Color>,
    +S: +List<+List<Nat>>) ->
  {KU.KU.word_subset(Part.LB.keepw_b(g, f, S), S) == True{} : Bool}:
  match S:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +ih : {KU.KU.word_subset(Part.LB.keepw_b(g, f, t), t) == True{} : Bool} =
        CL.keepw_subset(g, f, t)
      CL.keepw_subset_go(g, f, h, t, Part.LB.keep(g, f, h), {==}, ih)

# The leftover filter is a word subset of the list.
def CL.remw_subset_go(+g: +List<Nat>, +f: +List<Feedback.Color>,
    +h: +List<Nat>, +t: +List<+List<Nat>>, b: Bool,
    +eb: {b == Part.LB.keep(g, f, h) : Bool},
    +ih: {KU.KU.word_subset(Part.LB.remw(g, f, t), t) == True{} : Bool}) ->
  {KU.KU.word_subset(Part.LB.remw_of(g, f, h, t, b), h <> t) == True{} : Bool}:
  match b:
    case True{}:
      KU.KU.word_subset_cons_r(Part.LB.remw(g, f, t), h, t, ih)
    case False{}:
      Logic.Proof.and_intro(KU.KU.mem_word(h, h <> t),
        KU.KU.word_subset(Part.LB.remw(g, f, t), h <> t),
        KU.KU.or_l(Feedback.word_eq(h, h), KU.KU.mem_word(h, t), KU.KU.word_eq_refl(h)),
        KU.KU.word_subset_cons_r(Part.LB.remw(g, f, t), h, t, ih))

def CL.remw_subset(+g: +List<Nat>, +f: +List<Feedback.Color>,
    +S: +List<+List<Nat>>) ->
  {KU.KU.word_subset(Part.LB.remw(g, f, S), S) == True{} : Bool}:
  match S:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +ih : {KU.KU.word_subset(Part.LB.remw(g, f, t), t) == True{} : Bool} =
        CL.remw_subset(g, f, t)
      CL.remw_subset_go(g, f, h, t, Part.LB.keep(g, f, h), {==}, ih)

# ---------------------------------------------------------------------------
# Width of the pruned tree
# ---------------------------------------------------------------------------

# A kept child realizes its feedback among the candidates.
def CL.pkeep_l(+f: +List<Feedback.Color>, +g: +List<Nat>,
    +S: +List<+List<Nat>>, +pre: +List<+List<Feedback.Color>>,
    +h: {CL.pkeep(f, g, S, pre) == True{} : Bool}) ->
  {KU.KU.mem_fb(f, KU.KU.map_fb(g, S)) == True{} : Bool}:
  Logic.Proof.and_true_l(KU.KU.mem_fb(f, KU.KU.map_fb(g, S)),
    Bool.not(KU.KU.mem_fb(f, pre)), h)

# A kept child's feedback is not one an earlier child carries.
def CL.pkeep_r(+f: +List<Feedback.Color>, +g: +List<Nat>,
    +S: +List<+List<Nat>>, +pre: +List<+List<Feedback.Color>>,
    +h: {CL.pkeep(f, g, S, pre) == True{} : Bool}) ->
  {KU.KU.mem_fb(f, pre) == False{} : Bool}:
  KU.KU.not_true_eq_false(KU.KU.mem_fb(f, pre),
    Logic.Proof.and_true_r(KU.KU.mem_fb(f, KU.KU.map_fb(g, S)),
      Bool.not(KU.KU.mem_fb(f, pre)), h))

# One step of the "no kept feedback is an earlier one" lemma; `k` is the
# recursive result for the rest of the child list.
def CL.pkid_mem_rest(+f: +List<Feedback.Color>, +f0: +List<Feedback.Color>,
    +pn: Tree.Tree, +rest: +List<Tree.Child>, +g: +List<Nat>,
    +S0: +List<+List<Nat>>, +rem: +List<+List<Nat>>,
    +pre: +List<+List<Feedback.Color>>, b: Bool,
    +eb: {b == CL.pkeep(f0, g, S0, pre) : Bool},
    +hm: {KU.KU.mem_fb(f, KU.KU.child_fbs(
             CL.pstep(f0, pn, CL.pkids(rest, g, S0, Part.LB.remw(g, f0, rem), f0 <> pre), b)))
          == True{} : Bool},
    k: @q: {KU.KU.mem_fb(f, KU.KU.child_fbs(
                CL.pkids(rest, g, S0, Part.LB.remw(g, f0, rem), f0 <> pre))) == True{} : Bool}
       -> Empty,
    +hpre: {KU.KU.mem_fb(f, pre) == True{} : Bool}) -> Empty:
  match b:
    case True{}:
      KU.KU.or_elim(Empty, Feedback.feedback_eq(f, f0),
        KU.KU.mem_fb(f, KU.KU.child_fbs(
          CL.pkids(rest, g, S0, Part.LB.remw(g, f0, rem), f0 <> pre))),
        hm,
        heq =>
          +h0 : {CL.pkeep(f0, g, S0, pre) == True{} : Bool} =
            Equal.sym(Bool, b, CL.pkeep(f0, g, S0, pre), eb)
          +hnp : {KU.KU.mem_fb(f0, pre) == False{} : Bool} =
            CL.pkeep_r(f0, g, S0, pre, h0)
          +ef : {f == f0 : +List<Feedback.Color>} =
            FbProof.FbPrf.feedback_eq_true(f, f0, heq)
          +e1 : {KU.KU.mem_fb(f, pre) == KU.KU.mem_fb(f0, pre) : Bool} =
            Equal.cong(+List<Feedback.Color>, Bool, z => KU.KU.mem_fb(z, pre), f, f0, ef)
          Logic.Proof.false_ne_true(
            Equal.trans(Bool, False{}, KU.KU.mem_fb(f, pre), True{},
              Equal.sym(Bool, KU.KU.mem_fb(f, pre), False{},
                Equal.trans(Bool, KU.KU.mem_fb(f, pre), KU.KU.mem_fb(f0, pre), False{},
                  e1, hnp)),
              hpre)),
        hmt => k(hmt))
    case False{}:
      k(hm)

# No kept child's feedback occurs among the earlier ones.
def CL.pkid_mem(+kids: +List<Tree.Child>, +g: +List<Nat>,
    +S0: +List<+List<Nat>>, +rem: +List<+List<Nat>>,
    +pre: +List<+List<Feedback.Color>>, +f: +List<Feedback.Color>,
    +hm: {KU.KU.mem_fb(f, KU.KU.child_fbs(CL.pkids(kids, g, S0, rem, pre))) == True{} : Bool},
    +hpre: {KU.KU.mem_fb(f, pre) == True{} : Bool}) -> Empty:
  match kids:
    case Nil{}:
      Logic.Proof.false_ne_true(hm)
    case Con{c, rest}:
      match c:
        case Tree.Child{+f0, +t}:
          match t:
            case Tree.Node{+gt, +ckids}:
              CL.pkid_mem_rest(f, f0,
                Tree.Node{gt, CL.pkids(ckids, gt, Part.LB.keepw_b(g, f0, rem),
                  Part.LB.keepw_b(g, f0, rem), Nil{})},
                rest, g, S0, rem, pre,
                CL.pkeep(f0, g, S0, pre), {==}, hm,
                q => CL.pkid_mem(rest, g, S0, Part.LB.remw(g, f0, rem), f0 <> pre, f, q,
                  KU.KU.or_r(Feedback.feedback_eq(f, f0), KU.KU.mem_fb(f, pre), hpre)),
                hpre)

# A boolean that is not true is false.
def CL.not_true(b: Bool, k: {b == True{} : Bool} -> Empty) ->
  {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({Bool.not(True{}) == True{} : Bool}, k({==}))
    case False{}:
      {==}

# A boolean that is false has a true negation.
def CL.not_of_false(b: Bool, +h: {b == False{} : Bool}) ->
  {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({Bool.not(True{}) == True{} : Bool}, Logic.Proof.true_ne_false(h))
    case False{}:
      {==}

# The feedbacks of the kept children are pairwise distinct.
def CL.pkn_rest(+f0: +List<Feedback.Color>, +gt: +List<Nat>,
    +ckids: +List<Tree.Child>, +rest: +List<Tree.Child>, +g: +List<Nat>, +S0: +List<+List<Nat>>,
    +rem: +List<+List<Nat>>, +pre: +List<+List<Feedback.Color>>, b: Bool,
    +eb: {b == CL.pkeep(f0, g, S0, pre) : Bool},
    +hs: {KU.KU.fb_nodup(KU.KU.child_fbs(
                CL.pkids(rest, g, S0, Part.LB.remw(g, f0, rem), f0 <> pre))) == True{} : Bool}) ->
  {KU.KU.fb_nodup(KU.KU.child_fbs(
      CL.pstep(f0, Tree.Node{gt, CL.pkids(ckids, gt, Part.LB.keepw_b(g, f0, rem),
        Part.LB.keepw_b(g, f0, rem), Nil{})},
        CL.pkids(rest, g, S0, Part.LB.remw(g, f0, rem), f0 <> pre), b)))
   == True{} : Bool}:
  match b:
    case True{}:
      +h0 : {CL.pkeep(f0, g, S0, pre) == True{} : Bool} =
        Equal.sym(Bool, b, CL.pkeep(f0, g, S0, pre), eb)
      +hnp : {KU.KU.mem_fb(f0, pre) == False{} : Bool} =
        CL.pkeep_r(f0, g, S0, pre, h0)
      +htail : {KU.KU.fb_nodup(KU.KU.child_fbs(CL.pkids(rest, g, S0,
                  Part.LB.remw(g, f0, rem), f0 <> pre))) == True{} : Bool} = hs
      +hnf : {KU.KU.mem_fb(f0, KU.KU.child_fbs(CL.pkids(rest, g, S0,
                  Part.LB.remw(g, f0, rem), f0 <> pre))) == False{} : Bool} =
        KU.KU.not_true_eq_false(
          KU.KU.mem_fb(f0, KU.KU.child_fbs(CL.pkids(rest, g, S0,
            Part.LB.remw(g, f0, rem), f0 <> pre))),
          CL.not_true(
            KU.KU.mem_fb(f0, KU.KU.child_fbs(CL.pkids(rest, g, S0,
              Part.LB.remw(g, f0, rem), f0 <> pre))),
            hm => CL.pkid_mem(rest, g, S0, Part.LB.remw(g, f0, rem), f0 <> pre, f0, hm,
              KU.KU.or_l(Feedback.feedback_eq(f0, f0), KU.KU.mem_fb(f0, pre),
                KU.KU.feedback_eq_refl(f0)))))
      Logic.Proof.and_intro(Bool.not(KU.KU.mem_fb(f0, KU.KU.child_fbs(CL.pkids(rest, g, S0,
          Part.LB.remw(g, f0, rem), f0 <> pre)))),
        KU.KU.fb_nodup(KU.KU.child_fbs(CL.pkids(rest, g, S0,
          Part.LB.remw(g, f0, rem), f0 <> pre))),
        CL.not_of_false(
          KU.KU.mem_fb(f0, KU.KU.child_fbs(CL.pkids(rest, g, S0,
            Part.LB.remw(g, f0, rem), f0 <> pre))), hnf),
        htail)
    case False{}:
      hs

def CL.pkn(+kids: +List<Tree.Child>, +g: +List<Nat>, +S0: +List<+List<Nat>>,
    +rem: +List<+List<Nat>>, +pre: +List<+List<Feedback.Color>>) ->
  {KU.KU.fb_nodup(KU.KU.child_fbs(CL.pkids(kids, g, S0, rem, pre))) == True{} : Bool}:
  match kids:
    case Nil{}:
      {==}
    case Con{c, rest}:
      match c:
        case Tree.Child{+f0, +t}:
          match t:
            case Tree.Node{+gt, +ckids}:
              CL.pkn_rest(f0, gt, ckids, rest, g, S0, rem, pre,
                CL.pkeep(f0, g, S0, pre), {==},
                CL.pkn(rest, g, S0, Part.LB.remw(g, f0, rem), f0 <> pre))

# Every kept feedback is realized by a candidate of the node's list.
def CL.pksub_rest(+f0: +List<Feedback.Color>, +gt: +List<Nat>,
    +ckids: +List<Tree.Child>, +rest: +List<Tree.Child>, +g: +List<Nat>,
    +S0: +List<+List<Nat>>, +rem: +List<+List<Nat>>,
    +pre: +List<+List<Feedback.Color>>, b: Bool,
    +eb: {b == CL.pkeep(f0, g, S0, pre) : Bool},
    +hs: {KU.KU.fb_subset(KU.KU.child_fbs(
            CL.pkids(rest, g, S0, Part.LB.remw(g, f0, rem), f0 <> pre)),
          KU.KU.map_fb(g, S0)) == True{} : Bool}) ->
  {KU.KU.fb_subset(KU.KU.child_fbs(
      CL.pstep(f0, Tree.Node{gt, CL.pkids(ckids, gt, Part.LB.keepw_b(g, f0, rem),
        Part.LB.keepw_b(g, f0, rem), Nil{})},
        CL.pkids(rest, g, S0, Part.LB.remw(g, f0, rem), f0 <> pre), b)),
     KU.KU.map_fb(g, S0)) == True{} : Bool}:
  match b:
    case True{}:
      +h0 : {CL.pkeep(f0, g, S0, pre) == True{} : Bool} =
        Equal.sym(Bool, b, CL.pkeep(f0, g, S0, pre), eb)
      Logic.Proof.and_intro(KU.KU.mem_fb(f0, KU.KU.map_fb(g, S0)),
        KU.KU.fb_subset(KU.KU.child_fbs(
          CL.pkids(rest, g, S0, Part.LB.remw(g, f0, rem), f0 <> pre)),
          KU.KU.map_fb(g, S0)),
        CL.pkeep_l(f0, g, S0, pre, h0), hs)
    case False{}:
      hs

def CL.pksub(+kids: +List<Tree.Child>, +g: +List<Nat>, +S0: +List<+List<Nat>>,
    +rem: +List<+List<Nat>>, +pre: +List<+List<Feedback.Color>>) ->
  {KU.KU.fb_subset(KU.KU.child_fbs(CL.pkids(kids, g, S0, rem, pre)),
     KU.KU.map_fb(g, S0)) == True{} : Bool}:
  match kids:
    case Nil{}:
      {==}
    case Con{c, rest}:
      match c:
        case Tree.Child{+f0, +t}:
          match t:
            case Tree.Node{+gt, +ckids}:
              CL.pksub_rest(f0, gt, ckids, rest, g, S0, rem, pre,
                CL.pkeep(f0, g, S0, pre), {==},
                CL.pksub(rest, g, S0, Part.LB.remw(g, f0, rem), f0 <> pre))

# The pruned child list of a node has at most as many children as the node's
# guess has feedback classes, hence at most `k`.
def CL.pklen(+kids: +List<Tree.Child>, +g: +List<Nat>,
    +G: +List<+List<Nat>>, +S0: +List<+List<Nat>>,
    +rem: +List<+List<Nat>>, +pre: +List<+List<Feedback.Color>>, +k: Nat,
    +hgb: {CL.gb(G, S0, k) == True{} : Bool},
    +hmg: {KU.KU.mem_word(g, G) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, Tree.Child, CL.pkids(kids, g, S0, rem, pre)), k)
   == True{} : Bool}:
  +hcl : {Nat.is_le(KU.KU.classes(g, S0), k) == True{} : Bool} =
    CL.gb_at(G, S0, k, g, hgb, hmg)
  +hlen : {Nat.is_le(List.length(&2, Tree.Child, CL.pkids(kids, g, S0, rem, pre)),
                    KU.KU.classes(g, S0)) == True{} : Bool} =
    KU.KU.kids_le_classes(g, S0, CL.pkids(kids, g, S0, rem, pre),
      CL.pkn(kids, g, S0, rem, pre), CL.pksub(kids, g, S0, rem, pre))
  NatProof.Nat.is_le_trans(
    List.length(&2, Tree.Child, CL.pkids(kids, g, S0, rem, pre)),
    KU.KU.classes(g, S0), k, hlen, hcl)

# ---------------------------------------------------------------------------
# The exact minimum of the class-bounded model
# ---------------------------------------------------------------------------
#
# The engine's capacity bound is the optimistic optimum of the model in which
# every node splits its candidates into at most `k` feedback classes: a node
# pays one per candidate, and each class of size `p` then pays the optimum for
# `p` candidates. `CL.sm` computes the minimum over the partitions of a count
# into at most `j` classes by walking the candidates one at a time and either
# adding the candidate to the current class or closing the class; `CL.ix`
# supplies the optimum of a class of a given size. The rounding matters: a
# class of size `p` costs the optimum at `p`, not a continuous rate times `p`.

# The `i`-th value of a table, or zero past its end.
def CL.ix(+i: Nat, +xs: +List<Nat>) -> Nat:
  match i xs:
    case 0n Con{h, _}:
      h
    case 1n+p Con{_, t}:
      CL.ix(p, t)
    case _ _:
      0n

# The minimum cost of distributing `t` candidates into at most `j` classes from
# the state where the current class holds `c` candidates. Closing a class of
# size `p` costs `CL.ix(p, xs)`; a fresh class starts with the candidate that
# closed the previous one.
def CL.sm(+xs: +List<Nat>, +t: Nat, +j: Nat, +c: Nat) -> Nat:
  match t:
    case 0n:
      CL.ix(c, xs)
    case 1n+tp:
      match j:
        case 0n:
          0n
        case 1n:
          CL.sm(xs, tp, 1n, Nat.add(c, 1n))
        case 1n+1n+pp:
          Nat.min(CL.sm(xs, tp, Nat.add(2n, pp), Nat.add(c, 1n)),
                  Nat.add(CL.ix(c, xs), CL.sm(xs, tp, Nat.add(1n, pp), 1n)))

# The same minimum from an empty current class.
def CL.mx(+xs: +List<Nat>, +t: Nat, +j: Nat) -> Nat:
  match t:
    case 0n:
      0n
    case 1n+tp:
      CL.sm(xs, 1n+tp, j, 0n)

# The first argument bounds the minimum.
def CL.min_le_l(+a: Nat, +b: Nat) ->
  {Nat.is_le(Nat.min(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _:
      NatProof.Nat.is_le_refl(0n)
    case 1n+ap 0n:
      NatProof.Nat.is_le_zero_l(1n+ap)
    case 1n+ap 1n+bp:
      NatProof.Nat.is_le_succ(Nat.min(ap, bp), ap, CL.min_le_l(ap, bp))

# Indexing at position zero of a table with a zero head.
def CL.ix_add_zero(+c: Nat, +xs: +List<Nat>) ->
  {CL.ix(Nat.add(c, 0n), xs) == CL.ix(c, xs) : Nat}:
  Equal.cong(Nat, Nat, z => CL.ix(z, xs), Nat.add(c, 0n), c,
    NatProof.NatPrf.add_zero(c))


# Adding candidates to the current class and closing it costs its table value.
def CL.sm_zero(+xs: +List<Nat>, a: Nat, j: Nat, +c: Nat) ->
  {Nat.is_le(CL.sm(xs, a, j, c), CL.ix(Nat.add(c, a), xs)) == True{} : Bool}:
  match a:
    case 0n:
      NatProof.Nat.is_le_eq_r(CL.ix(c, xs), CL.ix(c, xs), CL.ix(Nat.add(c, 0n), xs),
        Equal.sym(Nat, CL.ix(Nat.add(c, 0n), xs), CL.ix(c, xs),
          CL.ix_add_zero(c, xs)),
        NatProof.Nat.is_le_refl(CL.ix(c, xs)))
    case 1n++ap:
      match j:
        case 0n:
          NatProof.Nat.is_le_zero_l(CL.ix(Nat.add(c, 1n+ap), xs))
        case 1n:
          +ih : {Nat.is_le(CL.sm(xs, ap, 1n, Nat.add(c, 1n)),
                           CL.ix(Nat.add(Nat.add(c, 1n), ap), xs)) == True{} : Bool} =
            CL.sm_zero(xs, ap, 1n, Nat.add(c, 1n))
          NatProof.Nat.is_le_eq_r(CL.sm(xs, ap, 1n, Nat.add(c, 1n)),
            CL.ix(Nat.add(Nat.add(c, 1n), ap), xs),
            CL.ix(Nat.add(c, 1n+ap), xs),
            Equal.cong(Nat, Nat, z => CL.ix(z, xs),
              Nat.add(Nat.add(c, 1n), ap), Nat.add(c, 1n+ap),
              NatProof.NatPrf.add_assoc(c, 1n, ap)),
            ih)
        case 1n+1n++pp:
          +ih : {Nat.is_le(CL.sm(xs, ap, Nat.add(2n, pp), Nat.add(c, 1n)),
                           CL.ix(Nat.add(Nat.add(c, 1n), ap), xs)) == True{} : Bool} =
            CL.sm_zero(xs, ap, Nat.add(2n, pp), Nat.add(c, 1n))
          +h1 : {Nat.is_le(Nat.min(CL.sm(xs, ap, Nat.add(2n, pp), Nat.add(c, 1n)),
                          Nat.add(CL.ix(c, xs), CL.sm(xs, ap, Nat.add(1n, pp), 1n))),
                         CL.ix(Nat.add(Nat.add(c, 1n), ap), xs)) == True{} : Bool} =
            NatProof.Nat.is_le_trans(
              Nat.min(CL.sm(xs, ap, Nat.add(2n, pp), Nat.add(c, 1n)),
                Nat.add(CL.ix(c, xs), CL.sm(xs, ap, Nat.add(1n, pp), 1n))),
              CL.sm(xs, ap, Nat.add(2n, pp), Nat.add(c, 1n)),
              CL.ix(Nat.add(Nat.add(c, 1n), ap), xs),
              CL.min_le_l(CL.sm(xs, ap, Nat.add(2n, pp), Nat.add(c, 1n)),
                Nat.add(CL.ix(c, xs), CL.sm(xs, ap, Nat.add(1n, pp), 1n))),
              ih)
          NatProof.Nat.is_le_eq_r(
            Nat.min(CL.sm(xs, ap, Nat.add(2n, pp), Nat.add(c, 1n)),
              Nat.add(CL.ix(c, xs), CL.sm(xs, ap, Nat.add(1n, pp), 1n))),
            CL.ix(Nat.add(Nat.add(c, 1n), ap), xs),
            CL.ix(Nat.add(c, 1n+ap), xs),
            Equal.cong(Nat, Nat, z => CL.ix(z, xs),
              Nat.add(Nat.add(c, 1n), ap), Nat.add(c, 1n+ap),
              NatProof.NatPrf.add_assoc(c, 1n, ap)),
            h1)

# Adding candidates to the current class, without closing it, is a step of the
# recursion: the same minimum from the state with the candidates already in the
# class.
def CL.sm_add(+xs: +List<Nat>, +t: Nat, a: Nat, +j: Nat, +c: Nat) ->
  {Nat.is_le(CL.sm(xs, Nat.add(a, t), j, c),
             CL.sm(xs, t, j, Nat.add(c, a))) == True{} : Bool}:
  match a:
    case 0n:
      NatProof.Nat.is_le_eq_r(CL.sm(xs, t, j, c), CL.sm(xs, t, j, c),
        CL.sm(xs, t, j, Nat.add(c, 0n)),
        Equal.sym(Nat, CL.sm(xs, t, j, Nat.add(c, 0n)), CL.sm(xs, t, j, c),
          Equal.cong(Nat, Nat, z => CL.sm(xs, t, j, z),
            Nat.add(c, 0n), c, NatProof.NatPrf.add_zero(c))),
        NatProof.Nat.is_le_refl(CL.sm(xs, t, j, c)))
    case 1n++ap:
      match j:
        case 0n:
          NatProof.Nat.is_le_zero_l(CL.sm(xs, t, 0n, Nat.add(c, 1n+ap)))
        case 1n:
          +ih : {Nat.is_le(CL.sm(xs, Nat.add(ap, t), 1n, Nat.add(c, 1n)),
                           CL.sm(xs, t, 1n, Nat.add(Nat.add(c, 1n), ap))) == True{} : Bool} =
            CL.sm_add(xs, t, ap, 1n, Nat.add(c, 1n))
          NatProof.Nat.is_le_eq_r(CL.sm(xs, Nat.add(ap, t), 1n, Nat.add(c, 1n)),
            CL.sm(xs, t, 1n, Nat.add(Nat.add(c, 1n), ap)),
            CL.sm(xs, t, 1n, Nat.add(c, 1n+ap)),
            Equal.cong(Nat, Nat, z => CL.sm(xs, t, 1n, z),
              Nat.add(Nat.add(c, 1n), ap), Nat.add(c, 1n+ap),
              NatProof.NatPrf.add_assoc(c, 1n, ap)),
            ih)
        case 1n+1n++pp:
          +ih : {Nat.is_le(CL.sm(xs, Nat.add(ap, t), Nat.add(2n, pp), Nat.add(c, 1n)),
                           CL.sm(xs, t, Nat.add(2n, pp),
                             Nat.add(Nat.add(c, 1n), ap))) == True{} : Bool} =
            CL.sm_add(xs, t, ap, Nat.add(2n, pp), Nat.add(c, 1n))
          +h1 : {Nat.is_le(Nat.min(CL.sm(xs, Nat.add(ap, t), Nat.add(2n, pp), Nat.add(c, 1n)),
                          Nat.add(CL.ix(c, xs), CL.sm(xs, Nat.add(ap, t),
                            Nat.add(1n, pp), 1n))),
                         CL.sm(xs, t, Nat.add(2n, pp),
                           Nat.add(Nat.add(c, 1n), ap))) == True{} : Bool} =
            NatProof.Nat.is_le_trans(
              Nat.min(CL.sm(xs, Nat.add(ap, t), Nat.add(2n, pp), Nat.add(c, 1n)),
                Nat.add(CL.ix(c, xs), CL.sm(xs, Nat.add(ap, t), Nat.add(1n, pp), 1n))),
              CL.sm(xs, Nat.add(ap, t), Nat.add(2n, pp), Nat.add(c, 1n)),
              CL.sm(xs, t, Nat.add(2n, pp), Nat.add(Nat.add(c, 1n), ap)),
              CL.min_le_l(CL.sm(xs, Nat.add(ap, t), Nat.add(2n, pp), Nat.add(c, 1n)),
                Nat.add(CL.ix(c, xs), CL.sm(xs, Nat.add(ap, t), Nat.add(1n, pp), 1n))),
              ih)
          NatProof.Nat.is_le_eq_r(
            Nat.min(CL.sm(xs, Nat.add(ap, t), Nat.add(2n, pp), Nat.add(c, 1n)),
              Nat.add(CL.ix(c, xs), CL.sm(xs, Nat.add(ap, t), Nat.add(1n, pp), 1n))),
            CL.sm(xs, t, Nat.add(2n, pp), Nat.add(Nat.add(c, 1n), ap)),
            CL.sm(xs, t, Nat.add(2n, pp), Nat.add(c, 1n+ap)),
            Equal.cong(Nat, Nat, z => CL.sm(xs, t, Nat.add(2n, pp), z),
              Nat.add(Nat.add(c, 1n), ap), Nat.add(c, 1n+ap),
              NatProof.NatPrf.add_assoc(c, 1n, ap)),
            h1)

# ---------------------------------------------------------------------------
# The whole function: the table of the values at `k`, the entry, `fmin`
# ---------------------------------------------------------------------------
#
# `CL.vals(k, n)` is the table `[T_0, ..., T_{n-1}]` where `T_i` is the optimum
# at `i` candidates when every node may split into `k` classes: `T_i` is
# `CL.fmin(i, k, k)`. `CL.fmin` reads its child values from that table, so its
# recursion is on `n`: the entry at `n` only consults the values below `n`.
#
# `CL.base(xs, n, kr)` is the cost of a node with `n` candidates and at most
# `kr` classes: the guess is inside the candidate list (`n + mx` of the `n-1`
# others into `kr-1` classes) or outside it (`n + omx`, all classes proper, so
# a single class of size `n` is not counted here). `CL.fmin` also admits the
# one-class guess `n + T_n`, which covers exactly that excluded partition: a
# node that does not split its candidates costs `n` plus the optimum at `n`.

# Append one value at the end of a table.
def CL.app1(+xs: +List<Nat>, +v: Nat) -> +List<Nat>:
  List.append(&2, Nat, xs, [v])

# The outside-guess branch: every class is a proper subset, so the part that
# carries the first candidate has size `p` in `1 .. n-1` and the rest of the
# candidates are distributed among the remaining classes. `fuel` counts the
# values of `p` still to try, starting at `p` and ending at `p+fuel-1`.
def CL.omx_go(+xs: +List<Nat>, +n: Nat, +j: Nat, +fuel: Nat, +p: Nat) -> Nat:
  match fuel:
    case 0n:
      0n
    case 1n:
      Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j))
    case 1n+1n+f:
      Nat.min(Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)),
              CL.omx_go(xs, n, j, 1n+f, Nat.add(p, 1n)))

def CL.omx(+xs: +List<Nat>, +n: Nat, +j: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+np:
      match j:
        case 0n:
          0n
        case 1n+jp:
          CL.omx_go(xs, n, jp, np, 1n)

# The minimum cost of a node with `n` candidates and at most `kr` classes,
# both guess branches.
def CL.base(+xs: +List<Nat>, +n: Nat, +kr: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+np:
      match kr:
        case 0n:
          0n
        case 1n+kp:
          Nat.min(Nat.add(n, CL.mx(xs, np, kp)),
                  Nat.add(n, CL.omx(xs, n, 1n+kp)))

# The entry at `n`: both branches, plus the one-class guess that leaves the
# whole candidate list to one child (`n + base(xs, n, k)`, the optimum at `n`).
def CL.fminT(+xs: +List<Nat>, +n: Nat, +kr: Nat, +k: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+np:
      Nat.min(CL.base(xs, n, kr), Nat.add(n, CL.base(xs, n, k)))

# The table of the values below `n` at `k`: `[fmin(0,k,k), ..., fmin(n-1,k,k)]`.
def CL.vals(+k: Nat, +n: Nat) -> +List<Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+np:
      +vs = CL.vals(k, np)
      CL.app1(vs, CL.fminT(vs, np, k, k))

# The exact minimum of the class-bounded model: a root with at most `kr`
# classes (the win included), every other node with at most `k` classes.
def CL.fmin(+n: Nat, +kr: Nat, +k: Nat) -> Nat:
  CL.fminT(CL.vals(k, n), n, kr, k)

# The definition pins down the values of the reference model.
def CL.fmin_val0() -> {CL.fmin(0n, 2n, 2n) == 0n : Nat}:
  {==}

def CL.fmin_val1() -> {CL.fmin(1n, 2n, 2n) == 1n : Nat}:
  {==}

def CL.fmin_val2() -> {CL.fmin(2n, 2n, 2n) == 3n : Nat}:
  {==}

def CL.fmin_val3() -> {CL.fmin(3n, 2n, 2n) == 6n : Nat}:
  {==}

def CL.fmin_val10_3() -> {CL.fmin(10n, 3n, 3n) == 28n : Nat}:
  {==}

def CL.fmin_val10_6() -> {CL.fmin(10n, 6n, 6n) == 23n : Nat}:
  {==}

# ---------------------------------------------------------------------------
# The table index
# ---------------------------------------------------------------------------
#
# `CL.vals(k, n)` is `[0, fmin(1,k,k), ..., fmin(n-1,k,k)]`, so entry `p` is
# the value of the model at `p` candidates. These are the append/nth facts the
# induction reads the entries with.

# A table built by an append is never empty.
def CL.ConsT(+xs: +List<Nat>) -> Type:
  match xs:
    case Nil{}:
      Empty
    case Con{h, t}:
      Unit

def CL.app1_consT(+xs: +List<Nat>, +v: Nat) -> CL.ConsT(CL.app1(xs, v)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{h, t}:
      Unit{}

def CL.vals_consT(+k: Nat, +n: Nat) -> CL.ConsT(CL.vals(k, Nat.add(1n, n))):
  CL.app1_consT(CL.vals(k, n), CL.fminT(CL.vals(k, n), n, k, k))

# The head of a nonempty table is unchanged by an append.
def CL.ix_zero_app1(+xs: +List<Nat>, +v: Nat, c: CL.ConsT(xs)) ->
  {CL.ix(0n, CL.app1(xs, v)) == CL.ix(0n, xs) : Nat}:
  match xs:
    case Nil{}:
      Empty.absurd({CL.ix(0n, CL.app1(Nil{}, v)) == CL.ix(0n, Nil{}) : Nat}, c)
    case Con{h, t}:
      {==}

# An index below the length reads the same in a table and in the table with
# one value appended.
def CL.ix_app1_le(+i: Nat, +xs: +List<Nat>, +v: Nat,
    +h: {Nat.is_lt(i, List.length(&2, Nat, xs)) == True{} : Bool}) ->
  {CL.ix(i, CL.app1(xs, v)) == CL.ix(i, xs) : Nat}:
  match i:
    case 0n:
      match xs:
        case Nil{}:
          Empty.absurd({CL.ix(0n, CL.app1(Nil{}, v)) == CL.ix(0n, Nil{}) : Nat},
            Logic.Proof.false_ne_true(h))
        case Con{h0, t}:
          {==}
    case 1n+p:
      match xs:
        case Nil{}:
          Empty.absurd({CL.ix(1n+p, CL.app1(Nil{}, v)) == CL.ix(1n+p, Nil{}) : Nat},
            Logic.Proof.false_ne_true(h))
        case Con{h0, t}:
          CL.ix_app1_le(p, t, v, h)

# The entry at the appended position is the appended value.
def CL.ix_app1_len(+xs: +List<Nat>, +v: Nat) ->
  {CL.ix(List.length(&2, Nat, xs), CL.app1(xs, v)) == v : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{h0, t}:
      CL.ix_app1_len(t, v)

# A strict order with a successor on the right gives the weak order.
def CL.le_of_lt_succ(a: Nat, b: Nat,
    h: {Nat.is_lt(a, Nat.add(1n, b)) == True{} : Bool}) ->
  {Nat.is_le(a, b) == True{} : Bool}:
  NatProof.Nat.is_le_of_lt_succ(a, b, h)

# A weak order that is not strict is an equality.
def CL.eq_of_le_of_not_lt(a: Nat, b: Nat,
    +h1: {Nat.is_le(a, b) == True{} : Bool},
    +h2: {Nat.is_lt(a, b) == False{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      Empty.absurd({0n == 1n+bp : Nat}, Logic.Proof.true_ne_false(h2))
    case 1n+ap 0n:
      Empty.absurd({1n+ap == 0n : Nat}, Logic.Proof.false_ne_true(h1))
    case 1n+ap 1n+bp:
      +e : {ap == bp : Nat} = CL.eq_of_le_of_not_lt(ap, bp, h1, h2)
      Equal.cong(Nat, Nat, x => 1n+x, ap, bp, e)

# An index at most the length reads the appended table either as the shorter
# table (strictly below) or as the appended value (at the length).
def CL.ix_app1_below(+i: Nat, +xs: +List<Nat>, +v: Nat,
    +hle: {Nat.is_le(i, List.length(&2, Nat, xs)) == True{} : Bool},
    b: Bool, +eb: {b == Nat.is_lt(i, List.length(&2, Nat, xs)) : Bool}) ->
  {CL.ix(i, CL.app1(xs, v))
   == Feedback.Bool.case(Nat, b, CL.ix(i, xs), v) : Nat}:
  match i:
    case 0n:
      match xs:
        case Nil{}:
          match b:
            case True{}:
              Empty.absurd(
                {CL.ix(0n, CL.app1(Nil{}, v))
                 == Feedback.Bool.case(Nat, True{}, CL.ix(0n, Nil{}), v) : Nat},
                Logic.Proof.true_ne_false(eb))
            case False{}:
              {==}
        case Con{h0, t}:
          match b:
            case True{}:
              {==}
            case False{}:
              Empty.absurd(
                {CL.ix(0n, CL.app1(h0 <> t, v))
                 == Feedback.Bool.case(Nat, False{}, CL.ix(0n, h0 <> t), v) : Nat},
                Logic.Proof.false_ne_true(eb))
    case 1n+p:
      match xs:
        case Nil{}:
          Empty.absurd(
            {CL.ix(1n+p, CL.app1(Nil{}, v))
             == Feedback.Bool.case(Nat, b, CL.ix(1n+p, Nil{}), v) : Nat},
            Logic.Proof.false_ne_true(hle))
        case Con{h0, t}:
          CL.ix_app1_below(p, t, v, hle, b, eb)

# The length of a table with one value appended.
def CL.len_app1(+xs: +List<Nat>, +v: Nat) ->
  {List.length(&2, Nat, CL.app1(xs, v))
   == Nat.add(List.length(&2, Nat, xs), 1n) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{h0, t}:
      +ih : {List.length(&2, Nat, CL.app1(t, v))
             == Nat.add(List.length(&2, Nat, t), 1n) : Nat} =
        CL.len_app1(t, v)
      +e1 : {Nat.add(1n, List.length(&2, Nat, CL.app1(t, v)))
             == Nat.add(1n, Nat.add(List.length(&2, Nat, t), 1n)) : Nat} =
        Equal.cong(Nat, Nat, x => Nat.add(1n, x),
          List.length(&2, Nat, CL.app1(t, v)),
          Nat.add(List.length(&2, Nat, t), 1n), ih)
      +e2 : {Nat.add(Nat.add(1n, List.length(&2, Nat, t)), 1n)
             == Nat.add(1n, Nat.add(List.length(&2, Nat, t), 1n)) : Nat} =
        NatProof.NatPrf.add_assoc(1n, List.length(&2, Nat, t), 1n)
      Equal.trans(Nat, List.length(&2, Nat, CL.app1(h0 <> t, v)),
        Nat.add(1n, Nat.add(List.length(&2, Nat, t), 1n)),
        Nat.add(List.length(&2, Nat, h0 <> t), 1n), e1,
        Equal.sym(Nat, Nat.add(Nat.add(1n, List.length(&2, Nat, t)), 1n),
          Nat.add(1n, Nat.add(List.length(&2, Nat, t), 1n)), e2))

# The table has one entry per value.
def CL.len_vals(+k: Nat, +n: Nat) ->
  {List.length(&2, Nat, CL.vals(k, n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      +vs : +List<Nat> = CL.vals(k, np)
      +ih : {List.length(&2, Nat, vs) == np : Nat} = CL.len_vals(k, np)
      +e1 : {List.length(&2, Nat, CL.app1(vs, CL.fminT(vs, np, k, k)))
             == Nat.add(List.length(&2, Nat, vs), 1n) : Nat} =
        CL.len_app1(vs, CL.fminT(vs, np, k, k))
      +e2 : {Nat.add(List.length(&2, Nat, vs), 1n) == Nat.add(np, 1n) : Nat} =
        Equal.cong(Nat, Nat, x => Nat.add(x, 1n),
          List.length(&2, Nat, vs), np, ih)
      +e3 : {Nat.add(np, 1n) == 1n+np : Nat} =
        NatProof.NatPrf.add_comm(np, 1n)
      Equal.trans(Nat, List.length(&2, Nat, CL.vals(k, 1n+np)),
        Nat.add(List.length(&2, Nat, vs), 1n), 1n+np, e1,
        Equal.trans(Nat, Nat.add(List.length(&2, Nat, vs), 1n),
          Nat.add(np, 1n), 1n+np, e2, e3))

# One index of the table with one more value, split on whether the index is
# still below the shorter table or is the appended entry.
def CL.ix_vals_step(+k: Nat, +m: Nat, +pp: Nat, b: Bool,
    +eb: {b == Nat.is_lt(1n+pp, 1n+m) : Bool},
    +h: {Nat.is_lt(1n+pp, 1n+(1n+m)) == True{} : Bool},
    ih: @q: {Nat.is_lt(1n+pp, 1n+m) == True{} : Bool}
        -> {CL.ix(1n+pp, CL.vals(k, 1n+m)) == CL.fmin(1n+pp, k, k) : Nat}) ->
  {CL.ix(1n+pp, CL.vals(k, 1n+(1n+m))) == CL.fmin(1n+pp, k, k) : Nat}:
  match b:
    case True{}:
      +hb : {Nat.is_lt(1n+pp, 1n+m) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_lt(1n+pp, 1n+m), eb)
      +hle : {Nat.is_le(1n+pp, 1n+m) == True{} : Bool} =
        CL.le_of_lt_succ(1n+pp, 1n+m, h)
      +lens : {Nat.add(1n, m) == List.length(&2, Nat, CL.vals(k, 1n+m)) : Nat} =
        Equal.sym(Nat, List.length(&2, Nat, CL.vals(k, 1n+m)), 1n+m,
          CL.len_vals(k, 1n+m))
      +hle2 : {Nat.is_le(1n+pp, List.length(&2, Nat, CL.vals(k, 1n+m))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(1n+pp, 1n+m,
          List.length(&2, Nat, CL.vals(k, 1n+m)), lens, hle)
      +eb2 : {True{} == Nat.is_lt(1n+pp, List.length(&2, Nat, CL.vals(k, 1n+m))) : Bool} =
        Equal.trans(Bool, True{}, Nat.is_lt(1n+pp, 1n+m),
          Nat.is_lt(1n+pp, List.length(&2, Nat, CL.vals(k, 1n+m))), eb,
          Equal.cong(Nat, Bool, x => Nat.is_lt(1n+pp, x), 1n+m,
            List.length(&2, Nat, CL.vals(k, 1n+m)), lens))
      +eg : {CL.ix(1n+pp, CL.app1(CL.vals(k, 1n+m),
                     CL.fminT(CL.vals(k, 1n+m), 1n+m, k, k)))
             == CL.ix(1n+pp, CL.vals(k, 1n+m)) : Nat} =
        CL.ix_app1_below(1n+pp, CL.vals(k, 1n+m),
          CL.fminT(CL.vals(k, 1n+m), 1n+m, k, k), hle2, True{}, eb2)
      Equal.trans(Nat, CL.ix(1n+pp, CL.vals(k, 1n+(1n+m))),
        CL.ix(1n+pp, CL.vals(k, 1n+m)), CL.fmin(1n+pp, k, k), eg, ih(hb))
    case False{}:
      +hn : {Nat.is_lt(1n+pp, 1n+m) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_lt(1n+pp, 1n+m), eb)
      +hle : {Nat.is_le(1n+pp, 1n+m) == True{} : Bool} =
        CL.le_of_lt_succ(1n+pp, 1n+m, h)
      +lens : {Nat.add(1n, m) == List.length(&2, Nat, CL.vals(k, 1n+m)) : Nat} =
        Equal.sym(Nat, List.length(&2, Nat, CL.vals(k, 1n+m)), 1n+m,
          CL.len_vals(k, 1n+m))
      +hle2 : {Nat.is_le(1n+pp, List.length(&2, Nat, CL.vals(k, 1n+m))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(1n+pp, 1n+m,
          List.length(&2, Nat, CL.vals(k, 1n+m)), lens, hle)
      +eb2 : {False{} == Nat.is_lt(1n+pp, List.length(&2, Nat, CL.vals(k, 1n+m))) : Bool} =
        Equal.trans(Bool, False{}, Nat.is_lt(1n+pp, 1n+m),
          Nat.is_lt(1n+pp, List.length(&2, Nat, CL.vals(k, 1n+m))), eb,
          Equal.cong(Nat, Bool, x => Nat.is_lt(1n+pp, x), 1n+m,
            List.length(&2, Nat, CL.vals(k, 1n+m)), lens))
      +eg : {CL.ix(1n+pp, CL.app1(CL.vals(k, 1n+m),
                     CL.fminT(CL.vals(k, 1n+m), 1n+m, k, k)))
             == CL.fminT(CL.vals(k, 1n+m), 1n+m, k, k) : Nat} =
        CL.ix_app1_below(1n+pp, CL.vals(k, 1n+m),
          CL.fminT(CL.vals(k, 1n+m), 1n+m, k, k), hle2, False{}, eb2)
      +eqp : {1n+pp == 1n+m : Nat} =
        CL.eq_of_le_of_not_lt(1n+pp, 1n+m, hle, hn)
      Equal.trans(Nat, CL.ix(1n+pp, CL.vals(k, 1n+(1n+m))),
        CL.fminT(CL.vals(k, 1n+m), 1n+m, k, k),
        CL.fmin(1n+pp, k, k), eg,
        Equal.cong(Nat, Nat, x => CL.fmin(x, k, k), 1n+m, 1n+pp,
          Equal.sym(Nat, 1n+pp, 1n+m, eqp)))

# The table entry at an index below the table is the value of the model at
# that many candidates.
def CL.ix_vals(+k: Nat, +n: Nat, +p: Nat,
    +h: {Nat.is_lt(p, n) == True{} : Bool}) ->
  {CL.ix(p, CL.vals(k, n)) == CL.fmin(p, k, k) : Nat}:
  match n:
    case 0n:
      match p:
        case 0n:
          Empty.absurd(
            {CL.ix(0n, CL.vals(k, 0n)) == CL.fmin(0n, k, k) : Nat},
            Logic.Proof.false_ne_true(h))
        case 1n+pp:
          Empty.absurd(
            {CL.ix(1n+pp, CL.vals(k, 0n)) == CL.fmin(1n+pp, k, k) : Nat},
            Logic.Proof.false_ne_true(h))
    case 1n+nq:
      match nq:
        case 0n:
          match p:
            case 0n:
              {==}
            case 1n+pp:
              match pp:
                case 0n:
                  Empty.absurd(
                    {CL.ix(1n, CL.vals(k, 1n)) == CL.fmin(1n, k, k) : Nat},
                    Logic.Proof.false_ne_true(h))
                case 1n+pp2:
                  Empty.absurd(
                    {CL.ix(1n+(1n+pp2), CL.vals(k, 1n))
                     == CL.fmin(1n+(1n+pp2), k, k) : Nat},
                    Logic.Proof.false_ne_true(h))
        case 1n+m:
          match p:
            case 0n:
              c : CL.ConsT(CL.vals(k, 1n+m)) = CL.vals_consT(k, m)
              +e1 : {CL.ix(0n, CL.app1(CL.vals(k, 1n+m),
                           CL.fminT(CL.vals(k, 1n+m), 1n+m, k, k)))
                     == CL.ix(0n, CL.vals(k, 1n+m)) : Nat} =
                CL.ix_zero_app1(CL.vals(k, 1n+m),
                  CL.fminT(CL.vals(k, 1n+m), 1n+m, k, k), c)
              +e2 : {CL.ix(0n, CL.vals(k, 1n+m)) == CL.fmin(0n, k, k) : Nat} =
                CL.ix_vals(k, 1n+m, 0n, {==})
              Equal.trans(Nat, CL.ix(0n, CL.vals(k, 1n+(1n+m))),
                CL.ix(0n, CL.vals(k, 1n+m)), CL.fmin(0n, k, k), e1, e2)
            case 1n+pp:
              CL.ix_vals_step(k, m, pp, Nat.is_lt(1n+pp, 1n+m), {==}, h,
                q => CL.ix_vals(k, 1n+m, 1n+pp, q))


# ---------------------------------------------------------------------------
# What the two steps give, and what is still missing
# ---------------------------------------------------------------------------
#
# `CL.sm_zero` closes the current class after adding `a` candidates, and
# `CL.sm_add` walks to that state at no cost. A partition `[1 + a, p2, ...]`
# of `t` is therefore read off `CL.sm(xs, t, j, 1)` by: `sm_add` to the first
# class size `1 + a`, `sm_zero` to close it (cost `ix(xs, 1 + a)`), and the
# induction hypothesis on `[p2, ...]` from the state `(sum [p2, ...], 1)`.
# The missing piece is that induction, whose count bookkeeping needs the
# number of remaining classes in the form `1 + (1 + pp)` (a match on
# `1n + jp` does not reduce on a reconstructed successor; the duplicable
# binder `1n ++ ap` in `CL.sm_zero` / `CL.sm_add` is what makes the two
# branches of the minimum share the count).
#
# The structural half of `CL.fmin_lb` is in place elsewhere: the first-match
# partition of the children (`LB.classes` / `LB.totSize_split`), its sum
# (`LB.sizes_tot`), its per-class cost identity (`LB.cls_facts`) and its
# width (`CL.pklen`), and the group partition with its class count
# (`CB.partition`, `CB.len_split`, `KU.groups_le_classes`) and per-class
# valid children (`Cover.GroupKid`).
#
# The numeric half is `CL.fmin_le_mx`, `CL.fmin_le_omx` and `CL.fmin_le_self`
# above; the class-count half is `CL.group_count` below. The tree induction
# still needs, in this order:
#
# 1. `Nat.is_le` arithmetic turning `1 + #groups <= classes(g,S) <= K` into
#    `#groups <= K - 1` (`Nat.is_le_succ_inv` twice, plus `1 <= K`);
# 2. per-class candidate facts: `Cover.all_subseq_nil` gives every class of
#    `Groups.groups_build(g,S,Nil)` as a `Cover.Subseq` of `S`, hence
#    `KU.word_subset_of_subseq` for `CL.gb_subset`, and a new lemma
#    `maxMult(ws) <= maxMult(S)` along a subsequence for `nd` (the twin of
#    `LB.maxMult_keep` for the group split);
# 3. `Cover.GroupKids` from the node's validity (`proofs/cover_kids.bend`),
#    then the per-class sum: sum over the groups of `Tree.cost(child, ws)` is
#    `GC.Total(kids, groups) = NodeCost.kid_sum(g,kids,S)` (`GC.groups_build_total`),
#    and each `Tree.cost(child,ws) >= fmin(|ws|, k, k)` is the induction
#    hypothesis, so `CL.msum(k, sizes) <= kid_sum`;
# 4. `CL.fmin_lb` itself, in the `LBS.CapT`/`LBS.KidVal` style but parameterized
#    by the guess list, with the root at `kr` and every child at `k`.
#
# The five-letter hypotheses the engine has (every candidate and every guess
# of `G` is a five-letter word) are what makes `CL.group_count` apply: they
# are carried as `KU.all_len5(S)` and `SolveFast.is_len5(g)`. Without them the
# count can fail, since `feedback(g, w)` is all green for a longer `w` that
# starts with `g` and then shares the guess's winning class.

# ---------------------------------------------------------------------------
# The partition arithmetic of the model
# ---------------------------------------------------------------------------
#
# The model's minimum over the partitions of `t` into at most `j` classes is
# below the cost of any concrete partition: writing the class sizes one after
# the other, the sequential recursion of `CL.sm` walks the partition.

# Every entry of a list is at least one.
def CL.all_pos(+ps: +List<Nat>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{p, t}:
      Bool.and(Nat.is_le(1n, p), CL.all_pos(t))

# The second argument bounds the minimum.
def CL.min_le_r(+a: Nat, +b: Nat) ->
  {Nat.is_le(Nat.min(a, b), b) == True{} : Bool}:
  match a b:
    case 0n _:
      NatProof.Nat.is_le_zero_l(b)
    case 1n+ap 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+ap 1n+bp:
      NatProof.Nat.is_le_succ(Nat.min(ap, bp), bp, CL.min_le_r(ap, bp))

# The sum of the table values of a list of sizes.
def CL.ixs(+xs: +List<Nat>, +ps: +List<Nat>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{p, t}:
      Nat.add(CL.ix(p, xs), CL.ixs(xs, t))

# The walk of `CL.sm` from a class holding one candidate is below any concrete
# partition `1 + rp, rest...` of its candidates: `rp` candidates join the open
# class, it closes, and the rest of the partition is the induction.
def CL.J(+xs: +List<Nat>, +rest: +List<Nat>, +rp: Nat, +j: Nat,
    +hpos: {CL.all_pos(rest) == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(1n, List.length(&2, Nat, rest)), j) == True{} : Bool}) ->
  {Nat.is_le(CL.sm(xs, Nat.add(rp, CB.CB.sum(rest)), j, 1n),
             Nat.add(CL.ix(Nat.add(1n, rp), xs), CL.ixs(xs, rest))) == True{} : Bool}:
  match rest:
    case Nil{}:
      +h0 : {Nat.is_le(CL.sm(xs, Nat.add(rp, 0n), j, 1n),
                       CL.ix(Nat.add(1n, rp), xs)) == True{} : Bool} =
        CL.sm_add(xs, 0n, rp, j, 1n)
      NatProof.Nat.is_le_eq_r(CL.sm(xs, Nat.add(rp, 0n), j, 1n),
        CL.ix(Nat.add(1n, rp), xs),
        Nat.add(CL.ix(Nat.add(1n, rp), xs), 0n),
        Equal.sym(Nat, Nat.add(CL.ix(Nat.add(1n, rp), xs), 0n),
          CL.ix(Nat.add(1n, rp), xs),
          NatProof.NatPrf.add_zero(CL.ix(Nat.add(1n, rp), xs))), h0)
    case Con{r2, rest2}:
      match r2:
        case 0n:
          +hp2 : {Nat.is_le(1n, 0n) == True{} : Bool} =
            Logic.Proof.and_true_l(Nat.is_le(1n, 0n), CL.all_pos(rest2), hpos)
          Empty.absurd(
            {Nat.is_le(CL.sm(xs, Nat.add(rp, CB.CB.sum(0n <> rest2)), j, 1n),
               Nat.add(CL.ix(Nat.add(1n, rp), xs), CL.ixs(xs, 0n <> rest2)))
             == True{} : Bool},
            Logic.Proof.false_ne_true(hp2))
        case 1n+r2p:
          match j:
            case 0n:
              Empty.absurd(
                {Nat.is_le(CL.sm(xs, Nat.add(rp, CB.CB.sum((1n+r2p) <> rest2)), 0n, 1n),
                   Nat.add(CL.ix(Nat.add(1n, rp), xs),
                     CL.ixs(xs, (1n+r2p) <> rest2))) == True{} : Bool},
                Logic.Proof.false_ne_true(hlen))
            case 1n+jp:
              match jp:
                case 0n:
                  Empty.absurd(
                    {Nat.is_le(CL.sm(xs, Nat.add(rp, CB.CB.sum((1n+r2p) <> rest2)), 1n, 1n),
                       Nat.add(CL.ix(Nat.add(1n, rp), xs),
                         CL.ixs(xs, (1n+r2p) <> rest2))) == True{} : Bool},
                    Logic.Proof.false_ne_true(hlen))
                case 1n+pp:
                  +hpr : {CL.all_pos(rest2) == True{} : Bool} =
                    Logic.Proof.and_true_r(Nat.is_le(1n, 1n+r2p),
                      CL.all_pos(rest2), hpos)
                  +hs1 : {Nat.is_le(
                            CL.sm(xs, Nat.add(rp, CB.CB.sum((1n+r2p) <> rest2)),
                              1n+(1n+pp), 1n),
                            CL.sm(xs, CB.CB.sum((1n+r2p) <> rest2),
                              1n+(1n+pp), Nat.add(1n, rp)))
                          == True{} : Bool} =
                    CL.sm_add(xs, CB.CB.sum((1n+r2p) <> rest2), rp, 1n+(1n+pp), 1n)
                  +hs2 : {Nat.is_le(
                            CL.sm(xs, CB.CB.sum((1n+r2p) <> rest2),
                              1n+(1n+pp), Nat.add(1n, rp)),
                            Nat.add(CL.ix(Nat.add(1n, rp), xs),
                              CL.sm(xs, Nat.add(r2p, CB.CB.sum(rest2)),
                                1n+pp, 1n)))
                          == True{} : Bool} =
                    CL.min_le_r(
                      CL.sm(xs, Nat.add(r2p, CB.CB.sum(rest2)),
                        1n+(1n+pp), Nat.add(1n, Nat.add(rp, 1n))),
                      Nat.add(CL.ix(Nat.add(1n, rp), xs),
                        CL.sm(xs, Nat.add(r2p, CB.CB.sum(rest2)), 1n+pp, 1n)))
                  +hs3 : {Nat.is_le(
                            CL.sm(xs, Nat.add(r2p, CB.CB.sum(rest2)), 1n+pp, 1n),
                            Nat.add(CL.ix(Nat.add(1n, r2p), xs),
                              CL.ixs(xs, rest2)))
                          == True{} : Bool} =
                    CL.J(xs, rest2, r2p, 1n+pp, hpr, hlen)
                  +hs23 : {Nat.is_le(
                            Nat.add(CL.ix(Nat.add(1n, rp), xs),
                              CL.sm(xs, Nat.add(r2p, CB.CB.sum(rest2)), 1n+pp, 1n)),
                            Nat.add(CL.ix(Nat.add(1n, rp), xs),
                              Nat.add(CL.ix(Nat.add(1n, r2p), xs),
                                CL.ixs(xs, rest2))))
                          == True{} : Bool} =
                    NatProof.Nat.is_le_add_l(
                      CL.sm(xs, Nat.add(r2p, CB.CB.sum(rest2)), 1n+pp, 1n),
                      Nat.add(CL.ix(Nat.add(1n, r2p), xs), CL.ixs(xs, rest2)),
                      CL.ix(Nat.add(1n, rp), xs), hs3)
                  +hs12 : {Nat.is_le(
                            CL.sm(xs, Nat.add(rp, CB.CB.sum((1n+r2p) <> rest2)),
                              1n+(1n+pp), 1n),
                            Nat.add(CL.ix(Nat.add(1n, rp), xs),
                              CL.sm(xs, Nat.add(r2p, CB.CB.sum(rest2)),
                                1n+pp, 1n)))
                          == True{} : Bool} =
                    NatProof.Nat.is_le_trans(
                      CL.sm(xs, Nat.add(rp, CB.CB.sum((1n+r2p) <> rest2)),
                        1n+(1n+pp), 1n),
                      CL.sm(xs, CB.CB.sum((1n+r2p) <> rest2),
                        1n+(1n+pp), Nat.add(1n, rp)),
                      Nat.add(CL.ix(Nat.add(1n, rp), xs),
                        CL.sm(xs, Nat.add(r2p, CB.CB.sum(rest2)), 1n+pp, 1n)),
                      hs1, hs2)
                  NatProof.Nat.is_le_trans(
                    CL.sm(xs, Nat.add(rp, CB.CB.sum((1n+r2p) <> rest2)),
                      1n+(1n+pp), 1n),
                    Nat.add(CL.ix(Nat.add(1n, rp), xs),
                      CL.sm(xs, Nat.add(r2p, CB.CB.sum(rest2)), 1n+pp, 1n)),
                    Nat.add(CL.ix(Nat.add(1n, rp), xs),
                      CL.ixs(xs, (1n+r2p) <> rest2)),
                    hs12, hs23)

# The minimum over the partitions of a positive list's sum is below the list's
# table value sum.
def CL.mx_le_ixs(+xs: +List<Nat>, +p: Nat, +rest: +List<Nat>, +j: Nat,
    +hpos: {CL.all_pos(p <> rest) == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(1n, List.length(&2, Nat, rest)), j) == True{} : Bool}) ->
  {Nat.is_le(CL.mx(xs, Nat.add(p, CB.CB.sum(rest)), j),
             Nat.add(CL.ix(p, xs), CL.ixs(xs, rest))) == True{} : Bool}:
  match p:
    case 0n:
      +hp0 : {Nat.is_le(1n, 0n) == True{} : Bool} =
        Logic.Proof.and_true_l(Nat.is_le(1n, 0n), CL.all_pos(rest), hpos)
      Empty.absurd(
        {Nat.is_le(CL.mx(xs, Nat.add(0n, CB.CB.sum(rest)), j),
           Nat.add(CL.ix(0n, xs), CL.ixs(xs, rest))) == True{} : Bool},
        Logic.Proof.false_ne_true(hp0))
    case 1n+pp:
      match j:
        case 0n:
          NatProof.Nat.is_le_zero_l(
            Nat.add(CL.ix(1n+pp, xs), CL.ixs(xs, rest)))
        case 1n+jp:
          match jp:
            case 0n:
              +hpr : {CL.all_pos(rest) == True{} : Bool} =
                Logic.Proof.and_true_r(Nat.is_le(1n, 1n+pp), CL.all_pos(rest), hpos)
              CL.J(xs, rest, pp, 1n, hpr, hlen)
            case 1n+pp2:
              +hpr : {CL.all_pos(rest) == True{} : Bool} =
                Logic.Proof.and_true_r(Nat.is_le(1n, 1n+pp), CL.all_pos(rest), hpos)
              +h1 : {Nat.is_le(
                       CL.mx(xs, Nat.add(1n+pp, CB.CB.sum(rest)), 1n+(1n+pp2)),
                       CL.sm(xs, Nat.add(pp, CB.CB.sum(rest)), 1n+(1n+pp2), 1n))
                     == True{} : Bool} =
                CL.min_le_l(
                  CL.sm(xs, Nat.add(pp, CB.CB.sum(rest)), 1n+(1n+pp2), 1n),
                  Nat.add(CL.ix(0n, xs),
                    CL.sm(xs, Nat.add(pp, CB.CB.sum(rest)), 1n+pp2, 1n)))
              +h2 : {Nat.is_le(
                       CL.sm(xs, Nat.add(pp, CB.CB.sum(rest)), 1n+(1n+pp2), 1n),
                       Nat.add(CL.ix(1n+pp, xs), CL.ixs(xs, rest)))
                     == True{} : Bool} =
                CL.J(xs, rest, pp, 1n+(1n+pp2), hpr, hlen)
              NatProof.Nat.is_le_trans(
                CL.mx(xs, Nat.add(1n+pp, CB.CB.sum(rest)), 1n+(1n+pp2)),
                CL.sm(xs, Nat.add(pp, CB.CB.sum(rest)), 1n+(1n+pp2), 1n),
                Nat.add(CL.ix(1n+pp, xs), CL.ixs(xs, rest)), h1, h2)

# ---------------------------------------------------------------------------
# The outside-guess scan reaches every proper first part
# ---------------------------------------------------------------------------
#
# `CL.omx_go` walks `p, p+1, ...` and takes the minimum: the term at an offset
# `r` below the fuel is at least the scan's value. That gives the concrete
# partition bound `CL.omx_le_part`: a proper partition whose first part is `p`
# and whose remaining parts are `rest` costs at least the outside minimum.

# `Nat.sub(a + b, a) = b`, by induction on `a`.
def CL.sub_add_l(a: Nat, +b: Nat) ->
  {Nat.sub(Nat.add(a, b), a) == b : Nat}:
  match a:
    case 0n:
      LBS.LBS.sub_zero(b)
    case 1n+ap:
      CL.sub_add_l(ap, b)

# The scan's minimum is below the term at any offset below its fuel.
def CL.omx_go_le(+xs: +List<Nat>, +n: Nat, +j: Nat, +fuel: Nat, +p: Nat,
    +r: Nat, +hr: {Nat.is_lt(r, fuel) == True{} : Bool}) ->
  {Nat.is_le(CL.omx_go(xs, n, j, fuel, p),
     Nat.add(CL.ix(Nat.add(p, r), xs),
       CL.mx(xs, Nat.sub(n, Nat.add(p, r)), j))) == True{} : Bool}:
  match fuel:
    case 0n:
      Empty.absurd(
        {Nat.is_le(CL.omx_go(xs, n, j, 0n, p),
           Nat.add(CL.ix(Nat.add(p, r), xs),
             CL.mx(xs, Nat.sub(n, Nat.add(p, r)), j))) == True{} : Bool},
        NatProof.Nat.not_lt_zero(r, hr))
    case 1n:
      match r:
        case 0n:
          +e1 : {Nat.add(p, 0n) == p : Nat} = NatProof.NatPrf.add_zero(p)
          +eix : {CL.ix(Nat.add(p, 0n), xs) == CL.ix(p, xs) : Nat} =
            Equal.cong(Nat, Nat, z => CL.ix(z, xs), Nat.add(p, 0n), p, e1)
          +esub : {Nat.sub(n, Nat.add(p, 0n)) == Nat.sub(n, p) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.sub(n, z), Nat.add(p, 0n), p, e1)
          +emx : {CL.mx(xs, Nat.sub(n, Nat.add(p, 0n)), j)
                  == CL.mx(xs, Nat.sub(n, p), j) : Nat} =
            Equal.cong(Nat, Nat, z => CL.mx(xs, z, j),
              Nat.sub(n, Nat.add(p, 0n)), Nat.sub(n, p), esub)
          +h : {Nat.is_le(CL.omx_go(xs, n, j, 1n, p),
                 Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)))
                == True{} : Bool} =
            NatProof.Nat.is_le_refl(
              Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)))
          +e_first : {Nat.add(CL.ix(Nat.add(p, 0n), xs), CL.mx(xs, Nat.sub(n, p), j))
                      == Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)) : Nat} =
            Equal.cong(Nat, Nat,
              z => Nat.add(z, CL.mx(xs, Nat.sub(n, p), j)),
              CL.ix(Nat.add(p, 0n), xs), CL.ix(p, xs), eix)
          +e_goal : {Nat.add(CL.ix(Nat.add(p, 0n), xs),
                             CL.mx(xs, Nat.sub(n, Nat.add(p, 0n)), j))
                     == Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)) : Nat} =
            Equal.trans(Nat,
              Nat.add(CL.ix(Nat.add(p, 0n), xs),
                CL.mx(xs, Nat.sub(n, Nat.add(p, 0n)), j)),
              Nat.add(CL.ix(Nat.add(p, 0n), xs), CL.mx(xs, Nat.sub(n, p), j)),
              Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)),
              Equal.cong(Nat, Nat,
                z => Nat.add(CL.ix(Nat.add(p, 0n), xs), z),
                CL.mx(xs, Nat.sub(n, Nat.add(p, 0n)), j),
                CL.mx(xs, Nat.sub(n, p), j), emx),
              e_first)
          NatProof.Nat.is_le_eq_r(CL.omx_go(xs, n, j, 1n, p),
            Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)),
            Nat.add(CL.ix(Nat.add(p, 0n), xs),
              CL.mx(xs, Nat.sub(n, Nat.add(p, 0n)), j)),
            Equal.sym(Nat,
              Nat.add(CL.ix(Nat.add(p, 0n), xs),
                CL.mx(xs, Nat.sub(n, Nat.add(p, 0n)), j)),
              Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)), e_goal),
            h)
        case 1n+rp:
          Empty.absurd(
            {Nat.is_le(CL.omx_go(xs, n, j, 1n, p),
               Nat.add(CL.ix(Nat.add(p, 1n+rp), xs),
                 CL.mx(xs, Nat.sub(n, Nat.add(p, 1n+rp)), j))) == True{} : Bool},
            NatProof.Nat.not_lt_zero(rp, hr))
    case 1n+1n+f:
      match r:
        case 0n:
          +e1 : {Nat.add(p, 0n) == p : Nat} = NatProof.NatPrf.add_zero(p)
          +eix : {CL.ix(Nat.add(p, 0n), xs) == CL.ix(p, xs) : Nat} =
            Equal.cong(Nat, Nat, z => CL.ix(z, xs), Nat.add(p, 0n), p, e1)
          +esub : {Nat.sub(n, Nat.add(p, 0n)) == Nat.sub(n, p) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.sub(n, z), Nat.add(p, 0n), p, e1)
          +emx : {CL.mx(xs, Nat.sub(n, Nat.add(p, 0n)), j)
                  == CL.mx(xs, Nat.sub(n, p), j) : Nat} =
            Equal.cong(Nat, Nat, z => CL.mx(xs, z, j),
              Nat.sub(n, Nat.add(p, 0n)), Nat.sub(n, p), esub)
          +h : {Nat.is_le(CL.omx_go(xs, n, j, 1n+1n+f, p),
                 Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)))
                == True{} : Bool} =
            CL.min_le_l(Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)),
              CL.omx_go(xs, n, j, 1n+f, Nat.add(p, 1n)))
          +e_first : {Nat.add(CL.ix(Nat.add(p, 0n), xs), CL.mx(xs, Nat.sub(n, p), j))
                      == Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)) : Nat} =
            Equal.cong(Nat, Nat,
              z => Nat.add(z, CL.mx(xs, Nat.sub(n, p), j)),
              CL.ix(Nat.add(p, 0n), xs), CL.ix(p, xs), eix)
          +e_goal : {Nat.add(CL.ix(Nat.add(p, 0n), xs),
                             CL.mx(xs, Nat.sub(n, Nat.add(p, 0n)), j))
                     == Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)) : Nat} =
            Equal.trans(Nat,
              Nat.add(CL.ix(Nat.add(p, 0n), xs),
                CL.mx(xs, Nat.sub(n, Nat.add(p, 0n)), j)),
              Nat.add(CL.ix(Nat.add(p, 0n), xs), CL.mx(xs, Nat.sub(n, p), j)),
              Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)),
              Equal.cong(Nat, Nat,
                z => Nat.add(CL.ix(Nat.add(p, 0n), xs), z),
                CL.mx(xs, Nat.sub(n, Nat.add(p, 0n)), j),
                CL.mx(xs, Nat.sub(n, p), j), emx),
              e_first)
          NatProof.Nat.is_le_eq_r(CL.omx_go(xs, n, j, 1n+1n+f, p),
            Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)),
            Nat.add(CL.ix(Nat.add(p, 0n), xs),
              CL.mx(xs, Nat.sub(n, Nat.add(p, 0n)), j)),
            Equal.sym(Nat,
              Nat.add(CL.ix(Nat.add(p, 0n), xs),
                CL.mx(xs, Nat.sub(n, Nat.add(p, 0n)), j)),
              Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)), e_goal),
            h)
        case 1n+rp:
          +hrp : {Nat.is_lt(rp, 1n+f) == True{} : Bool} = hr
          +h1 : {Nat.is_le(CL.omx_go(xs, n, j, 1n+1n+f, p),
                  CL.omx_go(xs, n, j, 1n+f, Nat.add(p, 1n))) == True{} : Bool} =
            CL.min_le_r(Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)),
              CL.omx_go(xs, n, j, 1n+f, Nat.add(p, 1n)))
          +h2 : {Nat.is_le(CL.omx_go(xs, n, j, 1n+f, Nat.add(p, 1n)),
                  Nat.add(CL.ix(Nat.add(Nat.add(p, 1n), rp), xs),
                    CL.mx(xs, Nat.sub(n, Nat.add(Nat.add(p, 1n), rp)), j)))
                 == True{} : Bool} =
            CL.omx_go_le(xs, n, j, 1n+f, Nat.add(p, 1n), rp, hrp)
          +h12 : {Nat.is_le(CL.omx_go(xs, n, j, 1n+1n+f, p),
                   Nat.add(CL.ix(Nat.add(Nat.add(p, 1n), rp), xs),
                     CL.mx(xs, Nat.sub(n, Nat.add(Nat.add(p, 1n), rp)), j)))
                  == True{} : Bool} =
            NatProof.Nat.is_le_trans(CL.omx_go(xs, n, j, 1n+1n+f, p),
              CL.omx_go(xs, n, j, 1n+f, Nat.add(p, 1n)),
              Nat.add(CL.ix(Nat.add(Nat.add(p, 1n), rp), xs),
                CL.mx(xs, Nat.sub(n, Nat.add(Nat.add(p, 1n), rp)), j)),
              h1, h2)
          +ea : {Nat.add(Nat.add(p, 1n), rp) == Nat.add(p, 1n+rp) : Nat} =
            NatProof.NatPrf.add_assoc(p, 1n, rp)
          +eix : {CL.ix(Nat.add(Nat.add(p, 1n), rp), xs)
                  == CL.ix(Nat.add(p, 1n+rp), xs) : Nat} =
            Equal.cong(Nat, Nat, z => CL.ix(z, xs),
              Nat.add(Nat.add(p, 1n), rp), Nat.add(p, 1n+rp), ea)
          +esub : {Nat.sub(n, Nat.add(Nat.add(p, 1n), rp))
                   == Nat.sub(n, Nat.add(p, 1n+rp)) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.sub(n, z),
              Nat.add(Nat.add(p, 1n), rp), Nat.add(p, 1n+rp), ea)
          +emx : {CL.mx(xs, Nat.sub(n, Nat.add(Nat.add(p, 1n), rp)), j)
                  == CL.mx(xs, Nat.sub(n, Nat.add(p, 1n+rp)), j) : Nat} =
            Equal.cong(Nat, Nat, z => CL.mx(xs, z, j),
              Nat.sub(n, Nat.add(Nat.add(p, 1n), rp)),
              Nat.sub(n, Nat.add(p, 1n+rp)), esub)
          +e_first : {Nat.add(CL.ix(Nat.add(Nat.add(p, 1n), rp), xs),
                             CL.mx(xs, Nat.sub(n, Nat.add(Nat.add(p, 1n), rp)), j))
                      == Nat.add(CL.ix(Nat.add(p, 1n+rp), xs),
                           CL.mx(xs, Nat.sub(n, Nat.add(Nat.add(p, 1n), rp)), j))
                      : Nat} =
            Equal.cong(Nat, Nat,
              z => Nat.add(z, CL.mx(xs, Nat.sub(n, Nat.add(Nat.add(p, 1n), rp)), j)),
              CL.ix(Nat.add(Nat.add(p, 1n), rp), xs),
              CL.ix(Nat.add(p, 1n+rp), xs), eix)
          +e_goal : {Nat.add(CL.ix(Nat.add(Nat.add(p, 1n), rp), xs),
                             CL.mx(xs, Nat.sub(n, Nat.add(Nat.add(p, 1n), rp)), j))
                     == Nat.add(CL.ix(Nat.add(p, 1n+rp), xs),
                          CL.mx(xs, Nat.sub(n, Nat.add(p, 1n+rp)), j)) : Nat} =
            Equal.trans(Nat,
              Nat.add(CL.ix(Nat.add(Nat.add(p, 1n), rp), xs),
                CL.mx(xs, Nat.sub(n, Nat.add(Nat.add(p, 1n), rp)), j)),
              Nat.add(CL.ix(Nat.add(p, 1n+rp), xs),
                CL.mx(xs, Nat.sub(n, Nat.add(Nat.add(p, 1n), rp)), j)),
              Nat.add(CL.ix(Nat.add(p, 1n+rp), xs),
                CL.mx(xs, Nat.sub(n, Nat.add(p, 1n+rp)), j)),
              e_first,
              Equal.cong(Nat, Nat,
                z => Nat.add(CL.ix(Nat.add(p, 1n+rp), xs), z),
                CL.mx(xs, Nat.sub(n, Nat.add(Nat.add(p, 1n), rp)), j),
                CL.mx(xs, Nat.sub(n, Nat.add(p, 1n+rp)), j), emx))
          NatProof.Nat.is_le_eq_r(CL.omx_go(xs, n, j, 1n+1n+f, p),
            Nat.add(CL.ix(Nat.add(Nat.add(p, 1n), rp), xs),
              CL.mx(xs, Nat.sub(n, Nat.add(Nat.add(p, 1n), rp)), j)),
            Nat.add(CL.ix(Nat.add(p, 1n+rp), xs),
              CL.mx(xs, Nat.sub(n, Nat.add(p, 1n+rp)), j)),
            e_goal, h12)

# The outside recurrence's remaining-class minimum is below a concrete
# partition of its candidates.
def CL.mx_sum_le(+xs: +List<Nat>, +rest: +List<Nat>, +jp: Nat,
    +hpos: {CL.all_pos(rest) == True{} : Bool},
    +hlen: {Nat.is_le(List.length(&2, Nat, rest), jp) == True{} : Bool}) ->
  {Nat.is_le(CL.mx(xs, CB.CB.sum(rest), jp), CL.ixs(xs, rest)) == True{} : Bool}:
  match rest:
    case Nil{}:
      NatProof.Nat.is_le_refl(0n)
    case Con{r2, rest2}:
      CL.mx_le_ixs(xs, r2, rest2, jp, hpos, hlen)

# The outside minimum is below a concrete proper partition: a first part `p`
# with `p < n`, positive parts summing to `n`, and at most `jp` remaining
# classes.
def CL.omx_le_part(+xs: +List<Nat>, +n: Nat, +jp: Nat, +p: Nat,
    +rest: +List<Nat>,
    +hpos: {CL.all_pos(p <> rest) == True{} : Bool},
    +hsum: {Nat.add(p, CB.CB.sum(rest)) == n : Nat},
    +hlt: {Nat.is_lt(p, n) == True{} : Bool},
    +hlen: {Nat.is_le(List.length(&2, Nat, rest), jp) == True{} : Bool}) ->
  {Nat.is_le(CL.omx(xs, n, 1n+jp), Nat.add(CL.ix(p, xs), CL.ixs(xs, rest)))
   == True{} : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {Nat.is_le(CL.omx(xs, 0n, 1n+jp), Nat.add(CL.ix(p, xs), CL.ixs(xs, rest)))
         == True{} : Bool},
        NatProof.Nat.not_lt_zero(p, hlt))
    case 1n+np:
      match p:
        case 0n:
          +hp : {Nat.is_le(1n, 0n) == True{} : Bool} =
            Logic.Proof.and_true_l(Nat.is_le(1n, 0n), CL.all_pos(rest), hpos)
          Empty.absurd(
            {Nat.is_le(CL.omx(xs, 1n+np, 1n+jp),
               Nat.add(CL.ix(0n, xs), CL.ixs(xs, rest))) == True{} : Bool},
            Logic.Proof.false_ne_true(hp))
        case 1n+pp:
          +hr : {Nat.is_lt(pp, np) == True{} : Bool} = hlt
          +h1 : {Nat.is_le(CL.omx_go(xs, 1n+np, jp, np, 1n),
                   Nat.add(CL.ix(Nat.add(1n, pp), xs),
                     CL.mx(xs, Nat.sub(1n+np, Nat.add(1n, pp)), jp)))
                  == True{} : Bool} =
            CL.omx_go_le(xs, 1n+np, jp, np, 1n, pp, hr)
          +ep : {Nat.add(1n, pp) == 1n+pp : Nat} = {==}
          +esub0 : {Nat.sub(Nat.add(1n+pp, CB.CB.sum(rest)), 1n+pp)
                    == CB.CB.sum(rest) : Nat} =
            CL.sub_add_l(1n+pp, CB.CB.sum(rest))
          +esub : {Nat.sub(1n+np, 1n+pp) == CB.CB.sum(rest) : Nat} =
            Equal.trans(Nat, Nat.sub(1n+np, 1n+pp),
              Nat.sub(Nat.add(1n+pp, CB.CB.sum(rest)), 1n+pp),
              CB.CB.sum(rest),
              Equal.cong(Nat, Nat, z => Nat.sub(z, 1n+pp),
                1n+np, Nat.add(1n+pp, CB.CB.sum(rest)),
                Equal.sym(Nat, Nat.add(1n+pp, CB.CB.sum(rest)), 1n+np, hsum)),
              esub0)
          +hpr : {CL.all_pos(rest) == True{} : Bool} =
            Logic.Proof.and_true_r(Nat.is_le(1n, 1n+pp), CL.all_pos(rest), hpos)
          +hmx : {Nat.is_le(CL.mx(xs, CB.CB.sum(rest), jp), CL.ixs(xs, rest))
                  == True{} : Bool} =
            CL.mx_sum_le(xs, rest, jp, hpr, hlen)
          +emx2 : {CL.mx(xs, Nat.sub(1n+np, Nat.add(1n, pp)), jp)
                   == CL.mx(xs, CB.CB.sum(rest), jp) : Nat} =
            Equal.cong(Nat, Nat, z => CL.mx(xs, z, jp),
              Nat.sub(1n+np, Nat.add(1n, pp)), CB.CB.sum(rest), esub)
          +hmx2 : {Nat.is_le(CL.mx(xs, Nat.sub(1n+np, Nat.add(1n, pp)), jp),
                             CL.ixs(xs, rest)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(CL.ixs(xs, rest),
              CL.mx(xs, CB.CB.sum(rest), jp),
              CL.mx(xs, Nat.sub(1n+np, Nat.add(1n, pp)), jp),
              Equal.sym(Nat, CL.mx(xs, Nat.sub(1n+np, Nat.add(1n, pp)), jp),
                CL.mx(xs, CB.CB.sum(rest), jp), emx2),
              hmx)
          +h2 : {Nat.is_le(Nat.add(CL.ix(Nat.add(1n, pp), xs),
                    CL.mx(xs, Nat.sub(1n+np, Nat.add(1n, pp)), jp)),
                   Nat.add(CL.ix(1n+pp, xs), CL.ixs(xs, rest))) == True{} : Bool} =
            NatProof.Nat.is_le_add_l(
              CL.mx(xs, Nat.sub(1n+np, Nat.add(1n, pp)), jp), CL.ixs(xs, rest),
              CL.ix(Nat.add(1n, pp), xs), hmx2)
          NatProof.Nat.is_le_eq_l(
            Nat.add(CL.ix(1n+pp, xs), CL.ixs(xs, rest)),
            CL.omx_go(xs, 1n+np, jp, np, 1n),
            CL.omx(xs, 1n+np, 1n+jp),
            {==},
            NatProof.Nat.is_le_trans(CL.omx_go(xs, 1n+np, jp, np, 1n),
              Nat.add(CL.ix(Nat.add(1n, pp), xs),
                CL.mx(xs, Nat.sub(1n+np, Nat.add(1n, pp)), jp)),
              Nat.add(CL.ix(1n+pp, xs), CL.ixs(xs, rest)), h1, h2))

# ---------------------------------------------------------------------------
# The model's node bound is below a concrete class partition
# ---------------------------------------------------------------------------
#
# `CL.fmin(n, K, k)` is a minimum over the class-bounded model, so it lies
# below the cost of any concrete class partition of a node's candidates: `n`
# guesses plus `fmin(p, k, k)` for each class of size `p`. Three shapes cover
# a node:
# - `CL.fmin_le_mx`: the guess is in the list, the classes of the other
#   candidates are a positive partition of `n-1` with at most `K-1` parts;
# - `CL.fmin_le_omx`: the guess is outside the list, the classes are a proper
#   partition of `n` with at most `K` parts;
# - `CL.fmin_le_self`: one class holds every candidate, and the model's
#   one-class term `n + base(n, k)` covers it.

# All parts of a list are below `n`.
def CL.all_lt(+ps: +List<Nat>, +n: Nat) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{p, t}:
      Bool.and(Nat.is_lt(p, n), CL.all_lt(t, n))

# The model's values of a list of class sizes.
def CL.msum(+k: Nat, +ps: +List<Nat>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{p, t}:
      Nat.add(CL.fmin(p, k, k), CL.msum(k, t))

# Below the table's length the table value is the model value.
def CL.msum_ixs(+k: Nat, +n: Nat, +ps: +List<Nat>,
    +hlt: {CL.all_lt(ps, n) == True{} : Bool}) ->
  {CL.msum(k, ps) == CL.ixs(CL.vals(k, n), ps) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{p, t}:
      +hp : {Nat.is_lt(p, n) == True{} : Bool} =
        Logic.Proof.and_true_l(Nat.is_lt(p, n), CL.all_lt(t, n), hlt)
      +ht : {CL.all_lt(t, n) == True{} : Bool} =
        Logic.Proof.and_true_r(Nat.is_lt(p, n), CL.all_lt(t, n), hlt)
      +eh : {CL.fmin(p, k, k) == CL.ix(p, CL.vals(k, n)) : Nat} =
        Equal.sym(Nat, CL.ix(p, CL.vals(k, n)), CL.fmin(p, k, k),
          CL.ix_vals(k, n, p, hp))
      +et : {CL.msum(k, t) == CL.ixs(CL.vals(k, n), t) : Nat} =
        CL.msum_ixs(k, n, t, ht)
      +e1 : {Nat.add(CL.fmin(p, k, k), CL.msum(k, t))
             == Nat.add(CL.ix(p, CL.vals(k, n)), CL.msum(k, t)) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(z, CL.msum(k, t)),
          CL.fmin(p, k, k), CL.ix(p, CL.vals(k, n)), eh)
      +e2 : {Nat.add(CL.ix(p, CL.vals(k, n)), CL.msum(k, t))
             == Nat.add(CL.ix(p, CL.vals(k, n)), CL.ixs(CL.vals(k, n), t)) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(CL.ix(p, CL.vals(k, n)), z),
          CL.msum(k, t), CL.ixs(CL.vals(k, n), t), et)
      Equal.trans(Nat, CL.msum(k, p <> t),
        Nat.add(CL.ix(p, CL.vals(k, n)), CL.msum(k, t)),
        CL.ixs(CL.vals(k, n), p <> t), e1, e2)

# A minimum equals its first argument when that is the smaller one.
def CL.min_eq_l(a: Nat, b: Nat,
    +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.min(a, b) == a : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.min(1n+ap, 0n) == 1n+ap : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(ap, bp), ap,
        CL.min_eq_l(ap, bp, h))

# The model's value at `k` classes equals the node entry: the one-class term
# `n + base(n, k)` never undercuts `base(n, k)`.
def CL.fmin_self(+k: Nat, +n: Nat) ->
  {CL.fmin(n, k, k) == CL.base(CL.vals(k, n), n, k) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      +vs : +List<Nat> = CL.vals(k, 1n+np)
      +b : Nat = CL.base(vs, 1n+np, k)
      +h : {Nat.is_le(b, Nat.add(1n+np, b)) == True{} : Bool} =
        NatProof.Nat.is_le_add_self_l(1n+np, b)
      Equal.trans(Nat, CL.fmin(1n+np, k, k),
        Nat.min(b, Nat.add(1n+np, b)), b,
        {==}, CL.min_eq_l(b, Nat.add(1n+np, b), h))

# One class holding every candidate: the one-class term covers the node.
def CL.fmin_le_self(+k: Nat, +K: Nat, +n: Nat) ->
  {Nat.is_le(CL.fmin(n, K, k), Nat.add(n, CL.fmin(n, k, k))) == True{} : Bool}:
  match n:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+np:
      +vs : +List<Nat> = CL.vals(k, 1n+np)
      +h : {Nat.is_le(CL.fmin(1n+np, K, k),
                      Nat.add(1n+np, CL.base(vs, 1n+np, k))) == True{} : Bool} =
        CL.min_le_r(CL.base(vs, 1n+np, K),
          Nat.add(1n+np, CL.base(vs, 1n+np, k)))
      +e : {Nat.add(1n+np, CL.base(vs, 1n+np, k))
            == Nat.add(1n+np, CL.fmin(1n+np, k, k)) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(1n+np, z),
          CL.base(vs, 1n+np, k), CL.fmin(1n+np, k, k),
          Equal.sym(Nat, CL.fmin(1n+np, k, k), CL.base(vs, 1n+np, k),
            CL.fmin_self(k, 1n+np)))
      NatProof.Nat.is_le_eq_r(CL.fmin(1n+np, K, k),
        Nat.add(1n+np, CL.base(vs, 1n+np, k)),
        Nat.add(1n+np, CL.fmin(1n+np, k, k)), e, h)

# The guess is in the list: the classes of the other candidates are a positive
# partition of `n-1` into at most `K-1` classes, all below `n`.
def CL.fmin_le_mx(+k: Nat, +kp: Nat, +p: Nat, +rest: +List<Nat>,
    +hpos: {CL.all_pos(p <> rest) == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(1n, List.length(&2, Nat, rest)), kp) == True{} : Bool},
    +hlt: {CL.all_lt(p <> rest,
             1n+ (Nat.add(p, CB.CB.sum(rest)))) == True{} : Bool}) ->
  {Nat.is_le(CL.fmin(1n+ (Nat.add(p, CB.CB.sum(rest))), 1n+kp, k),
             Nat.add(1n+ (Nat.add(p, CB.CB.sum(rest))),
               CL.msum(k, p <> rest))) == True{} : Bool}:
  +np : Nat = Nat.add(p, CB.CB.sum(rest))
  +xs : +List<Nat> = CL.vals(k, 1n+np)
  +h1 : {Nat.is_le(CL.fmin(1n+np, 1n+kp, k),
                   CL.base(xs, 1n+np, 1n+kp)) == True{} : Bool} =
    CL.min_le_l(CL.base(xs, 1n+np, 1n+kp),
      Nat.add(1n+np, CL.base(xs, 1n+np, k)))
  +h2 : {Nat.is_le(CL.base(xs, 1n+np, 1n+kp),
                   Nat.add(1n+np, CL.mx(xs, np, kp))) == True{} : Bool} =
    CL.min_le_l(Nat.add(1n+np, CL.mx(xs, np, kp)),
      Nat.add(1n+np, CL.omx(xs, 1n+np, 1n+kp)))
  +h3 : {Nat.is_le(CL.mx(xs, np, kp), CL.ixs(xs, p <> rest)) == True{} : Bool} =
    CL.mx_le_ixs(xs, p, rest, kp, hpos, hlen)
  +h4 : {Nat.is_le(CL.mx(xs, np, kp), CL.msum(k, p <> rest)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(CL.mx(xs, np, kp), CL.ixs(xs, p <> rest),
      CL.msum(k, p <> rest),
      Equal.sym(Nat, CL.msum(k, p <> rest), CL.ixs(xs, p <> rest),
        CL.msum_ixs(k, 1n+np, p <> rest, hlt)),
      h3)
  +h5 : {Nat.is_le(Nat.add(1n+np, CL.mx(xs, np, kp)),
                   Nat.add(1n+np, CL.msum(k, p <> rest))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(CL.mx(xs, np, kp), CL.msum(k, p <> rest),
      1n+np, h4)
  NatProof.Nat.is_le_trans(CL.fmin(1n+np, 1n+kp, k),
    Nat.add(1n+np, CL.mx(xs, np, kp)),
    Nat.add(1n+np, CL.msum(k, p <> rest)),
    NatProof.Nat.is_le_trans(CL.fmin(1n+np, 1n+kp, k),
      CL.base(xs, 1n+np, 1n+kp),
      Nat.add(1n+np, CL.mx(xs, np, kp)), h1, h2),
    h5)

# The guess is outside the list: the classes are a proper partition of the
# node's candidates into at most `K` classes, all below their count, at least
# two of them.
def CL.fmin_le_omx(+k: Nat, +kp: Nat, +pp: Nat, +rest: +List<Nat>,
    +hpos: {CL.all_pos((1n+pp) <> rest) == True{} : Bool},
    +hlen: {Nat.is_le(List.length(&2, Nat, rest), kp) == True{} : Bool},
    +hs: {Nat.is_le(1n, CB.CB.sum(rest)) == True{} : Bool},
    +hlt: {CL.all_lt((1n+pp) <> rest,
             Nat.add(1n+pp, CB.CB.sum(rest))) == True{} : Bool}) ->
  {Nat.is_le(CL.fmin(Nat.add(1n+pp, CB.CB.sum(rest)), 1n+kp, k),
             Nat.add(Nat.add(1n+pp, CB.CB.sum(rest)),
               CL.msum(k, (1n+pp) <> rest))) == True{} : Bool}:
  +s : Nat = CB.CB.sum(rest)
  +n : Nat = Nat.add(1n+pp, s)
  +xs : +List<Nat> = CL.vals(k, n)
  +hl1 : {Nat.is_le(Nat.add(1n+pp, 1n), Nat.add(1n+pp, s)) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(1n, s, 1n+pp, hs)
  +ec2 : {Nat.add(1n, 1n+pp) == Nat.add(1n+pp, 1n) : Nat} =
    NatProof.NatPrf.add_comm(1n, 1n+pp)
  +hl2 : {Nat.is_le(Nat.add(1n, 1n+pp), Nat.add(1n+pp, s)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(1n+pp, s), Nat.add(1n+pp, 1n),
      Nat.add(1n, 1n+pp),
      Equal.sym(Nat, Nat.add(1n, 1n+pp), Nat.add(1n+pp, 1n), ec2), hl1)
  +hltp : {Nat.is_lt(1n+pp, n) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(1n+pp, Nat.add(1n, 1n+pp), n,
      NatProof.Nat.is_lt_succ_self(1n+pp), hl2)
  +h1 : {Nat.is_le(CL.fmin(n, 1n+kp, k), CL.base(xs, n, 1n+kp))
         == True{} : Bool} =
    CL.min_le_l(CL.base(xs, n, 1n+kp), Nat.add(n, CL.base(xs, n, k)))
  +h2 : {Nat.is_le(CL.base(xs, n, 1n+kp),
                   Nat.add(n, CL.omx(xs, n, 1n+kp))) == True{} : Bool} =
    CL.min_le_r(Nat.add(n, CL.mx(xs, Nat.add(pp, s), kp)),
      Nat.add(n, CL.omx(xs, n, 1n+kp)))
  +h3 : {Nat.is_le(CL.omx(xs, n, 1n+kp),
                   Nat.add(CL.ix(1n+pp, xs), CL.ixs(xs, rest))) == True{} : Bool} =
    CL.omx_le_part(xs, n, kp, 1n+pp, rest, hpos, {==}, hltp, hlen)
  +eh : {CL.ix(1n+pp, xs) == CL.fmin(1n+pp, k, k) : Nat} =
    CL.ix_vals(k, n, 1n+pp, hltp)
  +et : {CL.ixs(xs, rest) == CL.msum(k, rest) : Nat} =
    Equal.sym(Nat, CL.msum(k, rest), CL.ixs(xs, rest),
      CL.msum_ixs(k, n, rest,
        Logic.Proof.and_true_r(Nat.is_lt(1n+pp, n), CL.all_lt(rest, n), hlt)))
  +e1 : {Nat.add(CL.ix(1n+pp, xs), CL.ixs(xs, rest))
         == Nat.add(CL.fmin(1n+pp, k, k), CL.ixs(xs, rest)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, CL.ixs(xs, rest)),
      CL.ix(1n+pp, xs), CL.fmin(1n+pp, k, k), eh)
  +e2 : {Nat.add(CL.fmin(1n+pp, k, k), CL.ixs(xs, rest))
         == CL.msum(k, (1n+pp) <> rest) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(CL.fmin(1n+pp, k, k), z),
      CL.ixs(xs, rest), CL.msum(k, rest), et)
  +h4 : {Nat.add(CL.ix(1n+pp, xs), CL.ixs(xs, rest))
         == CL.msum(k, (1n+pp) <> rest) : Nat} =
    Equal.trans(Nat, Nat.add(CL.ix(1n+pp, xs), CL.ixs(xs, rest)),
      Nat.add(CL.fmin(1n+pp, k, k), CL.ixs(xs, rest)),
      CL.msum(k, (1n+pp) <> rest), e1, e2)
  +h5 : {Nat.is_le(CL.omx(xs, n, 1n+kp),
                   CL.msum(k, (1n+pp) <> rest)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(CL.omx(xs, n, 1n+kp),
      Nat.add(CL.ix(1n+pp, xs), CL.ixs(xs, rest)),
      CL.msum(k, (1n+pp) <> rest), h4, h3)
  +h6 : {Nat.is_le(Nat.add(n, CL.omx(xs, n, 1n+kp)),
                   Nat.add(n, CL.msum(k, (1n+pp) <> rest))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(CL.omx(xs, n, 1n+kp),
      CL.msum(k, (1n+pp) <> rest), n, h5)
  NatProof.Nat.is_le_trans(CL.fmin(n, 1n+kp, k),
    Nat.add(n, CL.omx(xs, n, 1n+kp)),
    Nat.add(n, CL.msum(k, (1n+pp) <> rest)),
    NatProof.Nat.is_le_trans(CL.fmin(n, 1n+kp, k), CL.base(xs, n, 1n+kp),
      Nat.add(n, CL.omx(xs, n, 1n+kp)), h1, h2),
    h6)

# ---------------------------------------------------------------------------
# The winning class and the class count
# ---------------------------------------------------------------------------
#
# A guess inside the candidate list keeps the win as one of its classes, so the
# other classes number at most one less than the guess's class count. That
# needs the winning feedback (all green) to be produced by the guess alone,
# which holds for five-letter words: `CL.all_green_word_eq` reads the all-green
# test of `Feedback.feedback` as `Feedback.word_eq`, through the packed
# five-letter encoder. `CL.agf` says no feedback of a list is all green;
# `CL.agf_ga`/`CL.agf_gb` carry it through `Groups.group_add` and
# `Groups.groups_build` (which only add feedbacks of words that differ from the
# guess), and `CL.mem_fb_ag_false` then rules out the all-green feedback in the
# built list. `CL.group_count` adds that feedback to the built classes and
# applies the duplicate-free pigeonhole `KU.nodup_fb_len_le`.

# All-green feedback means the words are equal, for five-letter words.
def CL.all_green_word_eq(+g: +List<Nat>, +w: +List<Nat>,
    +hg: {SolveFast.is_len5(g) == True{} : Bool},
    +hw: {SolveFast.is_len5(w) == True{} : Bool}) ->
  {FF5.FF5.all_green(Feedback.feedback(g, w)) == Feedback.word_eq(g, w) : Bool}:
  FT.FT.is_len5_elim(
    {FF5.FF5.all_green(Feedback.feedback(g, w)) == Feedback.word_eq(g, w) : Bool},
    g, hg,
    +g0 => +g1 => +g2 => +g3 => +g4 => eg =>
      FT.FT.is_len5_elim(
        {FF5.FF5.all_green(Feedback.feedback(g, w)) == Feedback.word_eq(g, w) : Bool},
        w, hw,
        +a0 => +a1 => +a2 => +a3 => +a4 => ew =>
          %Equal.sym(+List<Nat>, g,
             g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))), eg) :
            {FF5.FF5.all_green(Feedback.feedback(_, w)) == Feedback.word_eq(_, w)
             : Bool}
          %Equal.sym(+List<Nat>, w,
             a0 <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{})))), ew) :
            {FF5.FF5.all_green(Feedback.feedback(
               g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))), _))
             == Feedback.word_eq(
               g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))), _) : Bool}
          +gw : +List<Nat> = g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{}))))
          +aw : +List<Nat> = a0 <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{}))))
          +fb : +List<Feedback.Color> = Feedback.feedback(gw, aw)
          +g5 : +List<Feedback.Color> = Feedback.Green{} <> (Feedback.Green{}
                 <> (Feedback.Green{} <> (Feedback.Green{}
                 <> (Feedback.Green{} <> Nil{}))))
          +h5 : {FF5.FF5.is_fb5(fb) == True{} : Bool} =
            FF5.FF5.feedback_len5(g0, g1, g2, g3, g4, a0, a1, a2, a3, a4)
          +e1 : {FF5.FF5.all_green(fb) == Feedback.feedback_eq(fb, g5) : Bool} =
            FF5.FF5.all_green_fb5_iff(fb, h5)
          +e2 : {Feedback.feedback_eq(fb, g5)
                 == U32.is_eq(FF5.FF5.encode_fb5_list(fb),
                              FF5.FF5.encode_fb5_list(g5)) : Bool} =
            Equal.sym(Bool,
              U32.is_eq(FF5.FF5.encode_fb5_list(fb), FF5.FF5.encode_fb5_list(g5)),
              Feedback.feedback_eq(fb, g5),
              FF5.FF5.code_eq_iff_fb_eq(fb, g5, h5, {==}))
          +ec : {FF5.FF5.encode_fb5_list(fb)
                 == SolveFast.feedback_code5(g0, g1, g2, g3, g4, a0, a1, a2, a3, a4)
                 : U32} =
            Equal.sym(U32,
              SolveFast.feedback_code5(g0, g1, g2, g3, g4, a0, a1, a2, a3, a4),
              FF5.FF5.encode_fb5_list(fb),
              FF5.FF5.feedback_code5_eq(g0, g1, g2, g3, g4, a0, a1, a2, a3, a4))
          +eg5 : {FF5.FF5.encode_fb5_list(g5) == 682 : U32} = {==}
          +e3 : {U32.is_eq(FF5.FF5.encode_fb5_list(fb),
                           FF5.FF5.encode_fb5_list(g5))
                 == U32.is_eq(
                      SolveFast.feedback_code5(g0, g1, g2, g3, g4, a0, a1, a2, a3, a4),
                      682) : Bool} =
            Equal.trans(Bool,
              U32.is_eq(FF5.FF5.encode_fb5_list(fb), FF5.FF5.encode_fb5_list(g5)),
              U32.is_eq(
                SolveFast.feedback_code5(g0, g1, g2, g3, g4, a0, a1, a2, a3, a4),
                FF5.FF5.encode_fb5_list(g5)),
              U32.is_eq(
                SolveFast.feedback_code5(g0, g1, g2, g3, g4, a0, a1, a2, a3, a4),
                682),
              Equal.cong(U32, Bool,
                u => U32.is_eq(u, FF5.FF5.encode_fb5_list(g5)),
                FF5.FF5.encode_fb5_list(fb),
                SolveFast.feedback_code5(g0, g1, g2, g3, g4, a0, a1, a2, a3, a4),
                ec),
              Equal.cong(U32, Bool,
                u => U32.is_eq(
                  SolveFast.feedback_code5(g0, g1, g2, g3, g4, a0, a1, a2, a3, a4),
                  u),
                FF5.FF5.encode_fb5_list(g5), 682, eg5))
          +e4 : {U32.is_eq(
                   SolveFast.feedback_code5(g0, g1, g2, g3, g4, a0, a1, a2, a3, a4),
                   682)
                 == Feedback.word_eq(gw, aw) : Bool} =
            FF5.FF5.code5_is_682_eq(g0, g1, g2, g3, g4, a0, a1, a2, a3, a4)
          Equal.trans(Bool, FF5.FF5.all_green(fb), Feedback.feedback_eq(fb, g5),
            Feedback.word_eq(gw, aw), e1,
            Equal.trans(Bool, Feedback.feedback_eq(fb, g5),
              U32.is_eq(FF5.FF5.encode_fb5_list(fb), FF5.FF5.encode_fb5_list(g5)),
              Feedback.word_eq(gw, aw), e2,
              Equal.trans(Bool,
                U32.is_eq(FF5.FF5.encode_fb5_list(fb), FF5.FF5.encode_fb5_list(g5)),
                U32.is_eq(
                  SolveFast.feedback_code5(g0, g1, g2, g3, g4, a0, a1, a2, a3, a4),
                  682),
                Feedback.word_eq(gw, aw), e3, e4)))))

# A length-5 word passes the solver's structural five-letter test.
def CL.is_len5_of_len(+w: +List<Nat>,
    +h: {Nat.is_eq(List.length(&2, Nat, w), 5n) == True{} : Bool}) ->
  {SolveFast.is_len5(w) == True{} : Bool}:
  match w:
    case Nil{}:
      Empty.absurd({SolveFast.is_len5(Nil{}) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case Con{a0, t1}:
      match t1:
        case Nil{}:
          Empty.absurd({SolveFast.is_len5(a0 <> Nil{}) == True{} : Bool},
            Logic.Proof.false_ne_true(h))
        case Con{a1, t2}:
          match t2:
            case Nil{}:
              Empty.absurd(
                {SolveFast.is_len5(a0 <> (a1 <> Nil{})) == True{} : Bool},
                Logic.Proof.false_ne_true(h))
            case Con{a2, t3}:
              match t3:
                case Nil{}:
                  Empty.absurd(
                    {SolveFast.is_len5(a0 <> (a1 <> (a2 <> Nil{}))) == True{} : Bool},
                    Logic.Proof.false_ne_true(h))
                case Con{a3, t4}:
                  match t4:
                    case Nil{}:
                      Empty.absurd(
                        {SolveFast.is_len5(
                           a0 <> (a1 <> (a2 <> (a3 <> Nil{})))) == True{} : Bool},
                        Logic.Proof.false_ne_true(h))
                    case Con{a4, t5}:
                      match t5:
                        case Nil{}:
                          {==}
                        case Con{a5, t6}:
                          Empty.absurd(
                            {SolveFast.is_len5(
                               a0 <> (a1 <> (a2 <> (a3 <> (a4 <> (a5 <> t6))))))
                             == True{} : Bool},
                            Logic.Proof.false_ne_true(h))

# A boolean that is not true is false.
def CL.false_of_not(b: Bool, +h: {Bool.not(b) == True{} : Bool}) ->
  {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Logic.Proof.false_ne_true(h))
    case False{}:
      {==}

# Every feedback of a list is not all-green.
def CL.agf(+fbs: +List<+List<Feedback.Color>>) -> Bool:
  match fbs:
    case Nil{}:
      True{}
    case Con{f, t}:
      Bool.and(Bool.not(FF5.FF5.all_green(f)), CL.agf(t))

# Two equal feedbacks have equal all-green tests, so an all-green one cannot
# equal a not-all-green one.
def CL.ag_contra(+x: +List<Feedback.Color>, +y: +List<Feedback.Color>,
    +hx: {FF5.FF5.all_green(x) == True{} : Bool},
    +hy: {FF5.FF5.all_green(y) == False{} : Bool},
    +e: {Feedback.feedback_eq(x, y) == True{} : Bool}) -> Empty:
  +ee : {x == y : +List<Feedback.Color>} = KU.KU.feedback_eq_true(x, y, e)
  +ec : {FF5.FF5.all_green(x) == FF5.FF5.all_green(y) : Bool} =
    Equal.cong(+List<Feedback.Color>, Bool, z => FF5.FF5.all_green(z), x, y, ee)
  +hy2 : {FF5.FF5.all_green(y) == True{} : Bool} =
    Equal.trans(Bool, FF5.FF5.all_green(y), FF5.FF5.all_green(x), True{},
      Equal.sym(Bool, FF5.FF5.all_green(x), FF5.FF5.all_green(y), ec), hx)
  Logic.Proof.false_ne_true(
    Equal.trans(Bool, False{}, FF5.FF5.all_green(y), True{},
      Equal.sym(Bool, FF5.FF5.all_green(y), False{}, hy), hy2))

# An all-green feedback is not in a list whose feedbacks are all not green.
def CL.mem_fb_ag_false(+x: +List<Feedback.Color>,
    +ys: +List<+List<Feedback.Color>>,
    +hx: {FF5.FF5.all_green(x) == True{} : Bool},
    +ha: {CL.agf(ys) == True{} : Bool}) ->
  {KU.KU.mem_fb(x, ys) == False{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{f, t}:
      +hnf : {FF5.FF5.all_green(f) == False{} : Bool} =
        CL.false_of_not(FF5.FF5.all_green(f),
          Logic.Proof.and_true_l(Bool.not(FF5.FF5.all_green(f)), CL.agf(t), ha))
      +ht : {CL.agf(t) == True{} : Bool} =
        Logic.Proof.and_true_r(Bool.not(FF5.FF5.all_green(f)), CL.agf(t), ha)
      +he : {Feedback.feedback_eq(x, f) == False{} : Bool} =
        CL.false_of_not(Feedback.feedback_eq(x, f),
          CL.not_true(Feedback.feedback_eq(x, f),
            q => CL.ag_contra(x, f, hx, hnf, q)))
      +ht2 : {KU.KU.mem_fb(x, t) == False{} : Bool} =
        CL.mem_fb_ag_false(x, t, hx, ht)
      Equal.trans(Bool,
        Bool.or(Feedback.feedback_eq(x, f), KU.KU.mem_fb(x, t)),
        KU.KU.mem_fb(x, t), False{},
        Equal.cong(Bool, Bool, z => Bool.or(z, KU.KU.mem_fb(x, t)),
          Feedback.feedback_eq(x, f), False{}, he),
        ht2)

# `group_add` adds one more not-all-green feedback.
def CL.agf_ga_go(+w: +List<Nat>, +fb: +List<Feedback.Color>,
    +f: +List<Feedback.Color>, +ws: +List<+List<Nat>>,
    +rest: +List<Groups.Group>, b: Bool,
    +eb: {b == Feedback.feedback_eq(fb, f) : Bool},
    +hfb: {FF5.FF5.all_green(fb) == False{} : Bool},
    +ha: {CL.agf(KU.KU.group_fbs(Groups.Group{f, ws} <> rest)) == True{} : Bool},
    +k: {CL.agf(KU.KU.group_fbs(Groups.group_add(w, fb, rest)))
         == True{} : Bool}) ->
  {CL.agf(KU.KU.group_fbs(
     Feedback.Bool.case(+List<Groups.Group>, b,
       Groups.Group{f, List.append(&2, +List<Nat>, ws, w <> Nil{})} <> rest,
       Groups.Group{f, ws} <> Groups.group_add(w, fb, rest)))) == True{} : Bool}:
  match b:
    case True{}:
      ha
    case False{}:
      +hnt : {Bool.not(FF5.FF5.all_green(f)) == True{} : Bool} =
        Logic.Proof.and_true_l(Bool.not(FF5.FF5.all_green(f)),
          CL.agf(KU.KU.group_fbs(rest)), ha)
      +ht : {CL.agf(KU.KU.group_fbs(rest)) == True{} : Bool} =
        Logic.Proof.and_true_r(Bool.not(FF5.FF5.all_green(f)),
          CL.agf(KU.KU.group_fbs(rest)), ha)
      Logic.Proof.and_intro(Bool.not(FF5.FF5.all_green(f)),
        CL.agf(KU.KU.group_fbs(Groups.group_add(w, fb, rest))), hnt, k)

def CL.agf_ga(+w: +List<Nat>, +fb: +List<Feedback.Color>,
    +gs: +List<Groups.Group>,
    +hfb: {FF5.FF5.all_green(fb) == False{} : Bool},
    +ha: {CL.agf(KU.KU.group_fbs(gs)) == True{} : Bool}) ->
  {CL.agf(KU.KU.group_fbs(Groups.group_add(w, fb, gs))) == True{} : Bool}:
  match gs:
    case Nil{}:
      Equal.cong(Bool, Bool, z => Bool.and(z, True{}),
        Bool.not(FF5.FF5.all_green(fb)), True{},
        CL.not_of_false(FF5.FF5.all_green(fb), hfb))
    case Con{gp, rest}:
      match gp:
        case Groups.Group{f, ws}:
          CL.agf_ga_go(w, fb, f, ws, rest, Feedback.feedback_eq(fb, f), {==},
            hfb, ha,
            CL.agf_ga(w, fb, rest, hfb,
              Logic.Proof.and_true_r(Bool.not(FF5.FF5.all_green(f)),
                CL.agf(KU.KU.group_fbs(rest)), ha)))

# The feedbacks of `groups_build` are all not green.
def CL.agf_gb_go(+g: +List<Nat>, +w: +List<Nat>, +t: +List<+List<Nat>>,
    +acc: +List<Groups.Group>, b: Bool,
    +eb: {b == Feedback.word_eq(g, w) : Bool},
    +hg5: {SolveFast.is_len5(g) == True{} : Bool},
    +hw5: {SolveFast.is_len5(w) == True{} : Bool},
    +hacc: {CL.agf(KU.KU.group_fbs(acc)) == True{} : Bool},
    k: @a: +List<Groups.Group> -> {CL.agf(KU.KU.group_fbs(a)) == True{} : Bool}
       -> {CL.agf(KU.KU.group_fbs(Groups.groups_build(g, t, a))) == True{} : Bool}) ->
  {CL.agf(KU.KU.group_fbs(
     Feedback.Bool.case(+List<Groups.Group>, b,
       Groups.groups_build(g, t, acc),
       Groups.groups_build(g, t,
         Groups.group_add(w, Feedback.feedback(g, w), acc))))) == True{} : Bool}:
  match b:
    case True{}:
      k(acc, hacc)
    case False{}:
      +hwf : {Feedback.word_eq(g, w) == False{} : Bool} =
        Equal.sym(Bool, False{}, Feedback.word_eq(g, w), eb)
      +hag : {FF5.FF5.all_green(Feedback.feedback(g, w)) == False{} : Bool} =
        Equal.trans(Bool, FF5.FF5.all_green(Feedback.feedback(g, w)),
          Feedback.word_eq(g, w), False{},
          CL.all_green_word_eq(g, w, hg5, hw5), hwf)
      k(Groups.group_add(w, Feedback.feedback(g, w), acc),
        CL.agf_ga(w, Feedback.feedback(g, w), acc, hag, hacc))

def CL.agf_gb(+g: +List<Nat>, +S: +List<+List<Nat>>,
    +acc: +List<Groups.Group>,
    +hg5: {SolveFast.is_len5(g) == True{} : Bool},
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +hacc: {CL.agf(KU.KU.group_fbs(acc)) == True{} : Bool}) ->
  {CL.agf(KU.KU.group_fbs(Groups.groups_build(g, S, acc))) == True{} : Bool}:
  match S:
    case Nil{}:
      hacc
    case Con{w, t}:
      +hl : {List.length(&2, Nat, w) == 5n : Nat} =
        KU.KU.len5_of_mem(w, w <> t, hS5,
          KU.KU.or_l(Feedback.word_eq(w, w), KU.KU.mem_word(w, t),
            KU.KU.word_eq_refl(w)))
      +hb : {Nat.is_eq(List.length(&2, Nat, w), 5n) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(List.length(&2, Nat, w), 5n),
          Nat.is_eq(5n, 5n), True{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, 5n),
            List.length(&2, Nat, w), 5n, hl),
          NatProof.NatPrf.is_eq_refl(5n))
      +hw5 : {SolveFast.is_len5(w) == True{} : Bool} =
        CL.is_len5_of_len(w, hb)
      +ht5 : {KU.KU.all_len5(t) == True{} : Bool} =
        Logic.Proof.and_true_r(Nat.is_eq(List.length(&2, Nat, w), 5n),
          KU.KU.all_len5(t), hS5)
      CL.agf_gb_go(g, w, t, acc, Feedback.word_eq(g, w), {==}, hg5, hw5, hacc,
        a => q => CL.agf_gb(g, t, a, hg5, ht5, q))

# The number of classes built from a list that contains the guess is at most
# the guess's class count minus the winning class.
def CL.group_count(+g: +List<Nat>, +S: +List<+List<Nat>>,
    +hg5: {SolveFast.is_len5(g) == True{} : Bool},
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +hm: {KU.KU.mem_word(g, S) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n, List.length(&2, Groups.Group,
                  Groups.groups_build(g, S, Nil{}))), KU.KU.classes(g, S))
   == True{} : Bool}:
  +gs : +List<Groups.Group> = Groups.groups_build(g, S, Nil{})
  +ha : {CL.agf(KU.KU.group_fbs(gs)) == True{} : Bool} =
    CL.agf_gb(g, S, Nil{}, hg5, hS5, {==})
  +hgg : {FF5.FF5.all_green(Feedback.feedback(g, g)) == True{} : Bool} =
    Equal.trans(Bool, FF5.FF5.all_green(Feedback.feedback(g, g)),
      Feedback.word_eq(g, g), True{},
      CL.all_green_word_eq(g, g, hg5, hg5), KU.KU.word_eq_refl(g))
  +hnm : {KU.KU.mem_fb(Feedback.feedback(g, g), KU.KU.group_fbs(gs))
          == False{} : Bool} =
    CL.mem_fb_ag_false(Feedback.feedback(g, g), KU.KU.group_fbs(gs), hgg, ha)
  +hnd : {KU.KU.fb_nodup(KU.KU.group_fbs(gs)) == True{} : Bool} =
    KU.KU.distinct_fb_nodup(gs, GD.GD.groups_build_distinct(g, S, Nil{}, Unit{}))
  +hnd2 : {KU.KU.fb_nodup(Feedback.feedback(g, g) <> KU.KU.group_fbs(gs))
           == True{} : Bool} =
    Logic.Proof.and_intro(Bool.not(KU.KU.mem_fb(Feedback.feedback(g, g),
        KU.KU.group_fbs(gs))), KU.KU.fb_nodup(KU.KU.group_fbs(gs)),
      CL.not_of_false(KU.KU.mem_fb(Feedback.feedback(g, g), KU.KU.group_fbs(gs)),
        hnm), hnd)
  +hsub1 : {KU.KU.mem_fb(Feedback.feedback(g, g),
              KU.KU.dedup_fb(KU.KU.map_fb(g, S))) == True{} : Bool} =
    KU.KU.mem_dedup_of_mem(Feedback.feedback(g, g), KU.KU.map_fb(g, S),
      KU.KU.mem_map_fb_of_mem(g, g, S, hm))
  +hsub2 : {KU.KU.fb_subset(KU.KU.group_fbs(gs),
              KU.KU.dedup_fb(KU.KU.map_fb(g, S))) == True{} : Bool} =
    KU.KU.fb_subset_dedup_r(KU.KU.group_fbs(gs), KU.KU.map_fb(g, S),
      KU.KU.groups_build_fbs_sub(g, S, Nil{}, KU.KU.map_fb(g, S),
        KU.KU.fb_subset_refl(KU.KU.map_fb(g, S)), {==}))
  +hsub : {KU.KU.fb_subset(Feedback.feedback(g, g) <> KU.KU.group_fbs(gs),
             KU.KU.dedup_fb(KU.KU.map_fb(g, S))) == True{} : Bool} =
    Logic.Proof.and_intro(
      KU.KU.mem_fb(Feedback.feedback(g, g), KU.KU.dedup_fb(KU.KU.map_fb(g, S))),
      KU.KU.fb_subset(KU.KU.group_fbs(gs), KU.KU.dedup_fb(KU.KU.map_fb(g, S))),
      hsub1, hsub2)
  +hle : {Nat.is_le(
            List.length(&2, +List<Feedback.Color>,
              Feedback.feedback(g, g) <> KU.KU.group_fbs(gs)),
            List.length(&2, +List<Feedback.Color>,
              KU.KU.dedup_fb(KU.KU.map_fb(g, S)))) == True{} : Bool} =
    KU.KU.nodup_fb_len_le(Feedback.feedback(g, g) <> KU.KU.group_fbs(gs),
      KU.KU.dedup_fb(KU.KU.map_fb(g, S)), hnd2, hsub)
  +elen : {List.length(&2, +List<Feedback.Color>,
                Feedback.feedback(g, g) <> KU.KU.group_fbs(gs))
           == Nat.add(1n, List.length(&2, Groups.Group, gs)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(1n, z),
      List.length(&2, +List<Feedback.Color>, KU.KU.group_fbs(gs)),
      List.length(&2, Groups.Group, gs), KU.KU.group_fbs_len(gs))
  NatProof.Nat.is_le_eq_l(
    List.length(&2, +List<Feedback.Color>, KU.KU.dedup_fb(KU.KU.map_fb(g, S))),
    List.length(&2, +List<Feedback.Color>,
      Feedback.feedback(g, g) <> KU.KU.group_fbs(gs)),
    Nat.add(1n, List.length(&2, Groups.Group, gs)),
    elen, hle)

# The count a node inside the list needs: at most `K-1` classes, when its
# guess's class count is at most `K` (the win is one of them).
def CL.groups_le_pred(+g: +List<Nat>, +S: +List<+List<Nat>>, +kp: Nat,
    +hg5: {SolveFast.is_len5(g) == True{} : Bool},
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +hm: {KU.KU.mem_word(g, S) == True{} : Bool},
    +hcl: {Nat.is_le(KU.KU.classes(g, S), 1n+kp) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})),
             kp) == True{} : Bool}:
  NatProof.Nat.is_le_succ_inv(
    List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})), kp,
    NatProof.Nat.is_le_trans(
      Nat.add(1n, List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{}))),
      KU.KU.classes(g, S), 1n+kp,
      CL.group_count(g, S, hg5, hS5, hm), hcl))

# The count a node outside the list needs: every class is proper, so the
# guess's class count bounds the classes directly.
def CL.groups_le(+g: +List<Nat>, +S: +List<+List<Nat>>, +K: Nat,
    +hcl: {Nat.is_le(KU.KU.classes(g, S), K) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})),
             K) == True{} : Bool}:
  NatProof.Nat.is_le_trans(
    List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})),
    KU.KU.classes(g, S), K, KU.KU.groups_le_classes(g, S), hcl)

# ---------------------------------------------------------------------------
# The classes of a guess are word subsets of its candidate list
# ---------------------------------------------------------------------------
#
# `CL.GSub` says every word of every class occurs in a fixed list. The classes
# `Groups.groups_build` builds only hold words of the list they split (the
# guess itself is dropped, and `group_add` appends a processed word to a class
# or opens a new one), so `CL.gsub_groups` gives that invariant for the classes
# of a guess. `CL.gsub_head`/`CL.gsub_tail` read it class by class, which is
# what transfers the class bound (`CL.gb_subset`) and the duplicate-freeness
# of the candidates to each class's own list.

# Every word of every group occurs in the candidate list.
def CL.GSub(+groups: +List<Groups.Group>, +S: +List<+List<Nat>>) -> Bool:
  match groups:
    case Nil{}:
      True{}
    case Con{gp, rest}:
      match gp:
        case Groups.Group{f, ws}:
          Bool.and(KU.KU.word_subset(ws, S), CL.GSub(rest, S))

# A class with one more word of `S` is still a subset of `S`.
def CL.ws_snoc(+ws: +List<+List<Nat>>, +w: +List<Nat>, +S: +List<+List<Nat>>,
    +hs: {KU.KU.word_subset(ws, S) == True{} : Bool},
    +hm: {KU.KU.mem_word(w, S) == True{} : Bool}) ->
  {KU.KU.word_subset(List.append(&2, +List<Nat>, ws, w <> Nil{}), S)
   == True{} : Bool}:
  match ws:
    case Nil{}:
      Logic.Proof.and_intro(KU.KU.mem_word(w, S), KU.KU.word_subset(Nil{}, S),
        hm, {==})
    case Con{h, t}:
      +hh : {KU.KU.mem_word(h, S) == True{} : Bool} =
        Logic.Proof.and_true_l(KU.KU.mem_word(h, S), KU.KU.word_subset(t, S), hs)
      +ht : {KU.KU.word_subset(t, S) == True{} : Bool} =
        Logic.Proof.and_true_r(KU.KU.mem_word(h, S), KU.KU.word_subset(t, S), hs)
      Logic.Proof.and_intro(KU.KU.mem_word(h, S),
        KU.KU.word_subset(List.append(&2, +List<Nat>, t, w <> Nil{}), S),
        hh, CL.ws_snoc(t, w, S, ht, hm))

# One step of `group_add` on the subset invariant.
def CL.gsub_ga_go(+w: +List<Nat>, +fb: +List<Feedback.Color>,
    +f: +List<Feedback.Color>, +ws: +List<+List<Nat>>,
    +rest: +List<Groups.Group>, +S: +List<+List<Nat>>, b: Bool,
    +eb: {b == Feedback.feedback_eq(fb, f) : Bool},
    +hw : {KU.KU.word_subset(ws, S) == True{} : Bool},
    +hm : {KU.KU.mem_word(w, S) == True{} : Bool},
    +hacc: {CL.GSub(Groups.Group{f, ws} <> rest, S) == True{} : Bool},
    +k: {CL.GSub(Groups.group_add(w, fb, rest), S) == True{} : Bool}) ->
  {CL.GSub(Feedback.Bool.case(+List<Groups.Group>, b,
     Groups.Group{f, List.append(&2, +List<Nat>, ws, w <> Nil{})} <> rest,
     Groups.Group{f, ws} <> Groups.group_add(w, fb, rest)), S) == True{} : Bool}:
  match b:
    case True{}:
      +hr : {CL.GSub(rest, S) == True{} : Bool} =
        Logic.Proof.and_true_r(KU.KU.word_subset(ws, S), CL.GSub(rest, S), hacc)
      Logic.Proof.and_intro(
        KU.KU.word_subset(List.append(&2, +List<Nat>, ws, w <> Nil{}), S),
        CL.GSub(rest, S), CL.ws_snoc(ws, w, S, hw, hm), hr)
    case False{}:
      +hr : {CL.GSub(rest, S) == True{} : Bool} =
        Logic.Proof.and_true_r(KU.KU.word_subset(ws, S), CL.GSub(rest, S), hacc)
      Logic.Proof.and_intro(KU.KU.word_subset(ws, S),
        CL.GSub(Groups.group_add(w, fb, rest), S), hw, k)

# `group_add` keeps the subset invariant.
def CL.gsub_ga(+w: +List<Nat>, +fb: +List<Feedback.Color>,
    +gs: +List<Groups.Group>, +S: +List<+List<Nat>>,
    +hm : {KU.KU.mem_word(w, S) == True{} : Bool},
    +hacc: {CL.GSub(gs, S) == True{} : Bool}) ->
  {CL.GSub(Groups.group_add(w, fb, gs), S) == True{} : Bool}:
  match gs:
    case Nil{}:
      Logic.Proof.and_intro(KU.KU.word_subset(w <> Nil{}, S),
        CL.GSub(Nil{}, S),
        Logic.Proof.and_intro(KU.KU.mem_word(w, S), KU.KU.word_subset(Nil{}, S),
          hm, {==}),
        {==})
    case Con{gp, rest}:
      match gp:
        case Groups.Group{f, ws}:
          +hw : {KU.KU.word_subset(ws, S) == True{} : Bool} =
            Logic.Proof.and_true_l(KU.KU.word_subset(ws, S), CL.GSub(rest, S),
              hacc)
          +hr : {CL.GSub(rest, S) == True{} : Bool} =
            Logic.Proof.and_true_r(KU.KU.word_subset(ws, S), CL.GSub(rest, S),
              hacc)
          CL.gsub_ga_go(w, fb, f, ws, rest, S, Feedback.feedback_eq(fb, f), {==},
            hw, hm, hacc, CL.gsub_ga(w, fb, rest, S, hm, hr))

# One step of `groups_build` on the subset invariant.
def CL.gsub_gb_go(+g: +List<Nat>, +w: +List<Nat>, +t: +List<+List<Nat>>,
    +S0: +List<+List<Nat>>, +acc: +List<Groups.Group>, b: Bool,
    +eb: {b == Feedback.word_eq(g, w) : Bool},
    +hm : {KU.KU.mem_word(w, S0) == True{} : Bool},
    +hacc: {CL.GSub(acc, S0) == True{} : Bool},
    k: @a: +List<Groups.Group> -> {CL.GSub(a, S0) == True{} : Bool}
       -> {CL.GSub(Groups.groups_build(g, t, a), S0) == True{} : Bool}) ->
  {CL.GSub(Feedback.Bool.case(+List<Groups.Group>, b,
     Groups.groups_build(g, t, acc),
     Groups.groups_build(g, t,
       Groups.group_add(w, Feedback.feedback(g, w), acc))), S0)
   == True{} : Bool}:
  match b:
    case True{}:
      k(acc, hacc)
    case False{}:
      k(Groups.group_add(w, Feedback.feedback(g, w), acc),
        CL.gsub_ga(w, Feedback.feedback(g, w), acc, S0, hm, hacc))

# `groups_build` keeps the subset invariant with respect to a fixed list.
def CL.gsub_gb(+g: +List<Nat>, +S0: +List<+List<Nat>>,
    +S: +List<+List<Nat>>, +acc: +List<Groups.Group>,
    +hsub: {KU.KU.word_subset(S, S0) == True{} : Bool},
    +hacc: {CL.GSub(acc, S0) == True{} : Bool}) ->
  {CL.GSub(Groups.groups_build(g, S, acc), S0) == True{} : Bool}:
  match S:
    case Nil{}:
      hacc
    case Con{w, t}:
      +hm : {KU.KU.mem_word(w, S0) == True{} : Bool} =
        Logic.Proof.and_true_l(KU.KU.mem_word(w, S0), KU.KU.word_subset(t, S0),
          hsub)
      +ht : {KU.KU.word_subset(t, S0) == True{} : Bool} =
        Logic.Proof.and_true_r(KU.KU.mem_word(w, S0), KU.KU.word_subset(t, S0),
          hsub)
      CL.gsub_gb_go(g, w, t, S0, acc, Feedback.word_eq(g, w), {==}, hm, hacc,
        a => q => CL.gsub_gb(g, S0, t, a, ht, q))

# The classes built from `S` are word subsets of `S`.
def CL.gsub_groups(+g: +List<Nat>, +S: +List<+List<Nat>>) ->
  {CL.GSub(Groups.groups_build(g, S, Nil{}), S) == True{} : Bool}:
  CL.gsub_gb(g, S, S, Nil{}, KU.KU.word_subset_refl(S), {==})

# The head class of a subset list is a word subset.
def CL.gsub_head(+f: +List<Feedback.Color>, +ws: +List<+List<Nat>>,
    +rest: +List<Groups.Group>, +S: +List<+List<Nat>>,
    +h: {CL.GSub(Groups.Group{f, ws} <> rest, S) == True{} : Bool}) ->
  {KU.KU.word_subset(ws, S) == True{} : Bool}:
  Logic.Proof.and_true_l(KU.KU.word_subset(ws, S), CL.GSub(rest, S), h)

# The tail of a subset list is a subset list.
def CL.gsub_tail(+f: +List<Feedback.Color>, +ws: +List<+List<Nat>>,
    +rest: +List<Groups.Group>, +S: +List<+List<Nat>>,
    +h: {CL.GSub(Groups.Group{f, ws} <> rest, S) == True{} : Bool}) ->
  {CL.GSub(rest, S) == True{} : Bool}:
  Logic.Proof.and_true_r(KU.KU.word_subset(ws, S), CL.GSub(rest, S), h)


# ---------------------------------------------------------------------------
# Multiplicity along a subsequence
# ---------------------------------------------------------------------------
#
# A class built for a guess is a subsequence of the node's candidate list, so a
# duplicate-free list hands duplicate-freeness to every class: a word can occur
# in a subsequence no more often than in the supersequence.

# A subsequence witness that propositional equality is a word equality.
def CL.word_eq_of_eq(+h: +List<Nat>, +y: +List<Nat>,
    e: {h == y : +List<Nat>}) ->
  {Feedback.word_eq(h, y) == True{} : Bool}:
  Equal.trans(Bool, Feedback.word_eq(h, y), Feedback.word_eq(h, h), True{},
    Equal.cong(+List<Nat>, Bool, z => Feedback.word_eq(h, z), y, h,
      Equal.sym(+List<Nat>, h, y, e)),
    KU.KU.word_eq_refl(h))

# Eliminate a pair into a continuation. The pair comes from a def, so it is
# destructured as a parameter here rather than by a `let` pattern.
def CL.use_pair(-R: Type, -A: Type, -B: Type, p: A & B,
    k: A -> B -> R) -> R:
  match p:
    case (a, b):
      k(a, b)

# Two copies of one subsequence witness. The witness is linear, so the two
# facts a class needs (the head's multiplicity and the tail's induction) each
# take their own copy.
def CL.subseq_copy_inl(+h: +List<Nat>, +t: +List<+List<Nat>>,
    +y: +List<Nat>, +r: +List<+List<Nat>>, +e: {h == y : +List<Nat>},
    q: CoverList.Cover.Subseq(t, r) & CoverList.Cover.Subseq(t, r)) ->
  CoverList.Cover.Subseq(h <> t, y <> r)
  & CoverList.Cover.Subseq(h <> t, y <> r):
  (pa, pb) = q
  (Inl{(e, pa)}, Inl{(e, pb)})

def CL.subseq_copy_inr(+h: +List<Nat>, +t: +List<+List<Nat>>, +y: +List<Nat>,
    +r: +List<+List<Nat>>,
    q: CoverList.Cover.Subseq(h <> t, r) & CoverList.Cover.Subseq(h <> t, r)) ->
  CoverList.Cover.Subseq(h <> t, y <> r)
  & CoverList.Cover.Subseq(h <> t, y <> r):
  (pa, pb) = q
  (Inr{pa}, Inr{pb})

def CL.subseq_copy(+xs: +List<+List<Nat>>, +ys: +List<+List<Nat>>,
    p: CoverList.Cover.Subseq(xs, ys)) ->
  CoverList.Cover.Subseq(xs, ys) & CoverList.Cover.Subseq(xs, ys):
  match xs ys:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{h, t} Nil{}:
      match p:
    case Con{h, t} Con{y, r}:
      match p:
        case Inl{q}:
          (+e, pt) = q
          CL.subseq_copy_inl(h, t, y, r, e, CL.subseq_copy(t, r, pt))
        case Inr{q}:
          CL.subseq_copy_inr(h, t, y, r, CL.subseq_copy(h <> t, r, q))

# A word occurs no more often in a subsequence than in its supersequence.
def CL.mult_subseq(+w: +List<Nat>, +xs: +List<+List<Nat>>,
    +ys: +List<+List<Nat>>, p: CoverList.Cover.Subseq(xs, ys)) ->
  {Nat.is_le(Twice.LB.mult(w, xs), Twice.LB.mult(w, ys)) == True{} : Bool}:
  match xs ys:
    case Nil{} _:
      NatProof.Nat.is_le_zero_l(Twice.LB.mult(w, ys))
    case Con{h, t} Nil{}:
      match p:
    case Con{h, t} Con{y, r}:
      match p:
        case Inl{q}:
          (+e, pt) = q
          +ih : {Nat.is_le(Twice.LB.mult(w, t), Twice.LB.mult(w, r)) == True{} : Bool} =
            CL.mult_subseq(w, t, r, pt)
          +h1 : {Nat.is_le(Nat.add(Twice.LB.hit(w, h), Twice.LB.mult(w, t)),
                           Nat.add(Twice.LB.hit(w, h), Twice.LB.mult(w, r)))
                 == True{} : Bool} =
            NatProof.Nat.is_le_add_l(Twice.LB.mult(w, t), Twice.LB.mult(w, r),
              Twice.LB.hit(w, h), ih)
          +eh : {Twice.LB.hit(w, h) == Twice.LB.hit(w, y) : Nat} =
            Equal.cong(+List<Nat>, Nat, z => Twice.LB.hit(w, z), h, y, e)
          +e2 : {Nat.add(Twice.LB.hit(w, h), Twice.LB.mult(w, r))
                 == Twice.LB.mult(w, y <> r) : Nat} =
            Equal.trans(Nat, Nat.add(Twice.LB.hit(w, h), Twice.LB.mult(w, r)),
              Nat.add(Twice.LB.hit(w, y), Twice.LB.mult(w, r)),
              Twice.LB.mult(w, y <> r),
              Equal.cong(Nat, Nat, z => Nat.add(z, Twice.LB.mult(w, r)),
                Twice.LB.hit(w, h), Twice.LB.hit(w, y), eh),
              {==})
          +h2 : {Nat.is_le(Nat.add(Twice.LB.hit(w, h), Twice.LB.mult(w, t)),
                           Twice.LB.mult(w, y <> r)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(Nat.add(Twice.LB.hit(w, h), Twice.LB.mult(w, t)),
              Nat.add(Twice.LB.hit(w, h), Twice.LB.mult(w, r)),
              Twice.LB.mult(w, y <> r), e2, h1)
          NatProof.Nat.is_le_eq_l(Twice.LB.mult(w, y <> r),
            Nat.add(Twice.LB.hit(w, h), Twice.LB.mult(w, t)),
            Twice.LB.mult(w, h <> t),
            Equal.sym(Nat, Twice.LB.mult(w, h <> t),
              Nat.add(Twice.LB.hit(w, h), Twice.LB.mult(w, t)), {==}), h2)
        case Inr{q}:
          +ih : {Nat.is_le(Twice.LB.mult(w, xs), Twice.LB.mult(w, r))
                 == True{} : Bool} =
            CL.mult_subseq(w, xs, r, q)
          NatProof.Nat.is_le_trans(Twice.LB.mult(w, xs), Twice.LB.mult(w, r),
            Twice.LB.mult(w, y <> r), ih, Part.LB.mult_le_cons(w, y, r))

# Both components of the head-and-tail step, from the tail's two facts.
def CL.maxMult_inl(+h: +List<Nat>, +t: +List<+List<Nat>>, +y: +List<Nat>,
    +r: +List<+List<Nat>>, +e: {h == y : +List<Nat>},
    +ihm: {Nat.is_le(Twice.LB.maxMult(t), Twice.LB.maxMult(r))
           == True{} : Bool},
    +ihw: {Nat.is_le(Twice.LB.mult(h, t), Twice.LB.mult(h, r))
           == True{} : Bool}) ->
  {Nat.is_le(Twice.LB.maxMult(h <> t), Twice.LB.maxMult(y <> r)) == True{} : Bool}:
  +eh : {Twice.LB.hit(h, h) == Twice.LB.hit(h, y) : Nat} =
    Equal.cong(+List<Nat>, Nat, z => Twice.LB.hit(h, z), h, y, e)
  +eh1 : {Twice.LB.hit(h, y) == 1n : Nat} =
    Twice.LB.hit_bool_eq(Feedback.word_eq(h, y), True{},
      CL.word_eq_of_eq(h, y, e))
  +mh2 : {Nat.is_le(Nat.add(1n, Twice.LB.mult(h, t)),
                    Nat.add(1n, Twice.LB.mult(h, r))) == True{} : Bool} =
    NatProof.Nat.is_le_succ(Twice.LB.mult(h, t), Twice.LB.mult(h, r), ihw)
  +mh3 : {Nat.is_le(Twice.LB.mult(h, h <> t),
                    Nat.add(1n, Twice.LB.mult(h, r))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(1n, Twice.LB.mult(h, r)),
      Nat.add(1n, Twice.LB.mult(h, t)), Twice.LB.mult(h, h <> t),
      Equal.sym(Nat, Twice.LB.mult(h, h <> t),
        Nat.add(1n, Twice.LB.mult(h, t)), Part.LB.mult_cons_self(h, t)),
      mh2)
  +eh2 : {Nat.add(Twice.LB.hit(h, y), Twice.LB.mult(h, r))
          == Nat.add(1n, Twice.LB.mult(h, r)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, Twice.LB.mult(h, r)),
      Twice.LB.hit(h, y), 1n, eh1)
  +eh3 : {Nat.add(Twice.LB.hit(h, y), Twice.LB.mult(h, r))
          == Twice.LB.mult(h, y <> r) : Nat} =
    {==}
  +em : {Nat.add(1n, Twice.LB.mult(h, r)) == Twice.LB.mult(h, y <> r) : Nat} =
    Equal.trans(Nat, Nat.add(1n, Twice.LB.mult(h, r)),
      Nat.add(Twice.LB.hit(h, y), Twice.LB.mult(h, r)),
      Twice.LB.mult(h, y <> r),
      Equal.sym(Nat, Nat.add(Twice.LB.hit(h, y), Twice.LB.mult(h, r)),
        Nat.add(1n, Twice.LB.mult(h, r)), eh2), eh3)
  +mh5 : {Nat.is_le(Twice.LB.mult(h, h <> t),
                    Twice.LB.maxMult(y <> r)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Twice.LB.mult(h, h <> t),
      Twice.LB.mult(h, y <> r), Twice.LB.maxMult(y <> r),
      NatProof.Nat.is_le_eq_r(Twice.LB.mult(h, h <> t),
        Nat.add(1n, Twice.LB.mult(h, r)), Twice.LB.mult(h, y <> r), em, mh3),
      Twice.LB.mult_le_maxMult(h, y <> r))
  +mt : {Nat.is_le(Twice.LB.maxMult(t), Twice.LB.maxMult(y <> r))
         == True{} : Bool} =
    NatProof.Nat.is_le_trans(Twice.LB.maxMult(t), Twice.LB.maxMult(r),
      Twice.LB.maxMult(y <> r), ihm, NodupProof.LB.maxMult_tail(y, r))
  NodupProof.LB.max_le(Twice.LB.mult(h, h <> t), Twice.LB.maxMult(t),
    Twice.LB.maxMult(y <> r), mh5, mt)

# The largest multiplicity of a subsequence is at most that of the whole.
def CL.maxMult_subseq(+xs: +List<+List<Nat>>, +ys: +List<+List<Nat>>,
    p: CoverList.Cover.Subseq(xs, ys)) ->
  {Nat.is_le(Twice.LB.maxMult(xs), Twice.LB.maxMult(ys)) == True{} : Bool}:
  match xs ys:
    case Nil{} _:
      NatProof.Nat.is_le_zero_l(Twice.LB.maxMult(ys))
    case Con{h, t} Nil{}:
      match p:
    case Con{h, t} Con{y, r}:
      match p:
        case Inl{q}:
          (+e, pt) = q
          CL.use_pair({Nat.is_le(Twice.LB.maxMult(h <> t),
              Twice.LB.maxMult(y <> r)) == True{} : Bool},
            CoverList.Cover.Subseq(t, r), CoverList.Cover.Subseq(t, r),
            CL.subseq_copy(t, r, pt),
            s1 => s2 => CL.maxMult_inl(h, t, y, r, e,
              CL.maxMult_subseq(t, r, s1), CL.mult_subseq(h, t, r, s2)))
        case Inr{q}:
          +ih : {Nat.is_le(Twice.LB.maxMult(xs), Twice.LB.maxMult(r))
                 == True{} : Bool} =
            CL.maxMult_subseq(xs, r, q)
          NatProof.Nat.is_le_trans(Twice.LB.maxMult(xs), Twice.LB.maxMult(r),
            Twice.LB.maxMult(y <> r), ih, NodupProof.LB.maxMult_tail(y, r))

# Duplicate-freeness survives a subsequence.
def CL.nodup_subseq(+xs: +List<+List<Nat>>, +ys: +List<+List<Nat>>,
    p: CoverList.Cover.Subseq(xs, ys),
    +nd: {Nat.is_le(Twice.LB.maxMult(ys), 1n) == True{} : Bool}) ->
  {Nat.is_le(Twice.LB.maxMult(xs), 1n) == True{} : Bool}:
  NatProof.Nat.is_le_trans(Twice.LB.maxMult(xs), Twice.LB.maxMult(ys), 1n,
    CL.maxMult_subseq(xs, ys, p), nd)

# ---------------------------------------------------------------------------
# The class sizes the model's node step reads
# ---------------------------------------------------------------------------
#
# `CB.sizes` of the built classes is a list of positive sizes whose sum is the
# number of non-guess candidates (`CB.partition`). With the candidate list
# duplicate-free the guess contributes at most one candidate, so the sum is
# exactly `n - 1` when the guess occurs and `n` when it does not. These are the
# numeric hypotheses of the model's node step.

# Zero on the left of an addition.
def CL.add_zero_l(+a: Nat) -> {Nat.add(0n, a) == a : Nat}:
  Equal.trans(Nat, Nat.add(0n, a), Nat.add(a, 0n), a,
    NatProof.NatPrf.add_comm(0n, a), NatProof.NatPrf.add_zero(a))

# The multiplicity of a word is the count of the candidates equal to it.
def CL.mult_dropped_go(+g: +List<Nat>, +w: +List<Nat>,
    +t: +List<+List<Nat>>, b: Bool,
    +eb: {b == Feedback.word_eq(g, w) : Bool},
    +ih: {Twice.LB.mult(g, t) == CBS.CB.dropped(g, t) : Nat}) ->
  {Twice.LB.mult(g, w <> t) == CBS.CB.dropped(g, w <> t) : Nat}:
  match b:
    case True{}:
      +ew : {Feedback.word_eq(g, w) == True{} : Bool} =
        Equal.sym(Bool, b, Feedback.word_eq(g, w), eb)
      +ec : {CBS.CB.dropped(g, w <> t) == Nat.add(1n, CBS.CB.dropped(g, t)) : Nat} =
        Equal.cong(Bool, Nat,
          x => Feedback.Bool.case(Nat, x, Nat.add(1n, CBS.CB.dropped(g, t)),
            CBS.CB.dropped(g, t)),
          Feedback.word_eq(g, w), True{}, ew)
      +e1 : {Twice.LB.mult(g, w <> t)
             == Nat.add(1n, Twice.LB.mult(g, t)) : Nat} =
        Equal.trans(Nat, Twice.LB.mult(g, w <> t),
          Nat.add(Twice.LB.hit(g, w), Twice.LB.mult(g, t)),
          Nat.add(1n, Twice.LB.mult(g, t)), {==},
          Equal.cong(Nat, Nat, z => Nat.add(z, Twice.LB.mult(g, t)),
            Twice.LB.hit(g, w), 1n,
            Twice.LB.hit_bool_eq(Feedback.word_eq(g, w), True{}, ew)))
      +e2 : {Nat.add(1n, Twice.LB.mult(g, t))
             == Nat.add(1n, CBS.CB.dropped(g, t)) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(1n, z),
          Twice.LB.mult(g, t), CBS.CB.dropped(g, t), ih)
      Equal.trans(Nat, Twice.LB.mult(g, w <> t),
        Nat.add(1n, Twice.LB.mult(g, t)), CBS.CB.dropped(g, w <> t), e1,
        Equal.trans(Nat, Nat.add(1n, Twice.LB.mult(g, t)),
          Nat.add(1n, CBS.CB.dropped(g, t)), CBS.CB.dropped(g, w <> t), e2,
          Equal.sym(Nat, CBS.CB.dropped(g, w <> t),
            Nat.add(1n, CBS.CB.dropped(g, t)), ec)))
    case False{}:
      +ew : {Feedback.word_eq(g, w) == False{} : Bool} =
        Equal.sym(Bool, b, Feedback.word_eq(g, w), eb)
      +ec : {CBS.CB.dropped(g, w <> t) == CBS.CB.dropped(g, t) : Nat} =
        Equal.cong(Bool, Nat,
          x => Feedback.Bool.case(Nat, x, Nat.add(1n, CBS.CB.dropped(g, t)),
            CBS.CB.dropped(g, t)),
          Feedback.word_eq(g, w), False{}, ew)
      +e1 : {Twice.LB.mult(g, w <> t) == Twice.LB.mult(g, t) : Nat} =
        Equal.trans(Nat, Twice.LB.mult(g, w <> t),
          Nat.add(Twice.LB.hit(g, w), Twice.LB.mult(g, t)),
          Twice.LB.mult(g, t), {==},
          Equal.trans(Nat, Nat.add(Twice.LB.hit(g, w), Twice.LB.mult(g, t)),
            Nat.add(0n, Twice.LB.mult(g, t)), Twice.LB.mult(g, t),
            Equal.cong(Nat, Nat, z => Nat.add(z, Twice.LB.mult(g, t)),
              Twice.LB.hit(g, w), 0n,
              Twice.LB.hit_bool_eq(Feedback.word_eq(g, w), False{}, ew)),
            CL.add_zero_l(Twice.LB.mult(g, t))))
      Equal.trans(Nat, Twice.LB.mult(g, w <> t), Twice.LB.mult(g, t),
        CBS.CB.dropped(g, w <> t), e1,
        Equal.trans(Nat, Twice.LB.mult(g, t), CBS.CB.dropped(g, t),
          CBS.CB.dropped(g, w <> t), ih,
          Equal.sym(Nat, CBS.CB.dropped(g, w <> t), CBS.CB.dropped(g, t), ec)))

def CL.mult_dropped(+g: +List<Nat>, +S: +List<+List<Nat>>) ->
  {Twice.LB.mult(g, S) == CBS.CB.dropped(g, S) : Nat}:
  match S:
    case Nil{}:
      {==}
    case Con{w, t}:
      CL.mult_dropped_go(g, w, t, Feedback.word_eq(g, w), {==},
        CL.mult_dropped(g, t))

# Duplicate-freeness bounds the count of the candidates equal to a word.
def CL.dropped_le_one(+g: +List<Nat>, +S: +List<+List<Nat>>,
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool}) ->
  {Nat.is_le(CBS.CB.dropped(g, S), 1n) == True{} : Bool}:
  +h : {Nat.is_le(Twice.LB.mult(g, S), 1n) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Twice.LB.mult(g, S), Twice.LB.maxMult(S), 1n,
      Twice.LB.mult_le_maxMult(g, S), nd)
  NatProof.Nat.is_le_eq_l(1n, Twice.LB.mult(g, S), CBS.CB.dropped(g, S),
    CL.mult_dropped(g, S), h)

# A candidate equal to the word contributes one.
def CL.dropped_pos_go(+g: +List<Nat>, +w: +List<Nat>, +t: +List<+List<Nat>>,
    b: Bool, +eb: {b == Feedback.word_eq(g, w) : Bool},
    k: @q: {KU.KU.mem_word(g, t) == True{} : Bool}
       -> {Nat.is_le(1n, CBS.CB.dropped(g, t)) == True{} : Bool},
    +hm: {KU.KU.mem_word(g, w <> t) == True{} : Bool}) ->
  {Nat.is_le(1n, CBS.CB.dropped(g, w <> t)) == True{} : Bool}:
  match b:
    case True{}:
      +ew : {Feedback.word_eq(g, w) == True{} : Bool} =
        Equal.sym(Bool, b, Feedback.word_eq(g, w), eb)
      +ec : {CBS.CB.dropped(g, w <> t) == Nat.add(1n, CBS.CB.dropped(g, t)) : Nat} =
        Equal.cong(Bool, Nat,
          x => Feedback.Bool.case(Nat, x, Nat.add(1n, CBS.CB.dropped(g, t)),
            CBS.CB.dropped(g, t)),
          Feedback.word_eq(g, w), True{}, ew)
      +h0 : {Nat.is_le(1n, Nat.add(1n, CBS.CB.dropped(g, t))) == True{} : Bool} =
        CB.CB.is_le_add_self_r(1n, CBS.CB.dropped(g, t))
      NatProof.Nat.is_le_eq_r(1n, Nat.add(1n, CBS.CB.dropped(g, t)),
        CBS.CB.dropped(g, w <> t), Equal.sym(Nat, CBS.CB.dropped(g, w <> t),
          Nat.add(1n, CBS.CB.dropped(g, t)), ec), h0)
    case False{}:
      +ew : {Feedback.word_eq(g, w) == False{} : Bool} =
        Equal.sym(Bool, b, Feedback.word_eq(g, w), eb)
      +ec : {CBS.CB.dropped(g, w <> t) == CBS.CB.dropped(g, t) : Nat} =
        Equal.cong(Bool, Nat,
          x => Feedback.Bool.case(Nat, x, Nat.add(1n, CBS.CB.dropped(g, t)),
            CBS.CB.dropped(g, t)),
          Feedback.word_eq(g, w), False{}, ew)
      +ht : {KU.KU.mem_word(g, t) == True{} : Bool} =
        LBS.LBS.or_elim_r(Feedback.word_eq(g, w), KU.KU.mem_word(g, t), hm, ew)
      NatProof.Nat.is_le_eq_r(1n, CBS.CB.dropped(g, t), CBS.CB.dropped(g, w <> t),
        Equal.sym(Nat, CBS.CB.dropped(g, w <> t), CBS.CB.dropped(g, t), ec), k(ht))

def CL.dropped_pos(+g: +List<Nat>, +S: +List<+List<Nat>>,
    +hm: {KU.KU.mem_word(g, S) == True{} : Bool}) ->
  {Nat.is_le(1n, CBS.CB.dropped(g, S)) == True{} : Bool}:
  match S:
    case Nil{}:
      Empty.absurd({Nat.is_le(1n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(hm))
    case Con{w, t}:
      CL.dropped_pos_go(g, w, t, Feedback.word_eq(g, w), {==},
        q => CL.dropped_pos(g, t, q), hm)

def CL.dropped_zero_go(+g: +List<Nat>, +w: +List<Nat>, +t: +List<+List<Nat>>,
    b: Bool, +eb: {b == Feedback.word_eq(g, w) : Bool},
    k: @q: {KU.KU.mem_word(g, t) == False{} : Bool}
       -> {CBS.CB.dropped(g, t) == 0n : Nat},
    +hm: {KU.KU.mem_word(g, w <> t) == False{} : Bool}) ->
  {CBS.CB.dropped(g, w <> t) == 0n : Nat}:
  match b:
    case True{}:
      +ew : {Feedback.word_eq(g, w) == True{} : Bool} =
        Equal.sym(Bool, b, Feedback.word_eq(g, w), eb)
      +h1 : {Bool.or(Feedback.word_eq(g, w), KU.KU.mem_word(g, t))
             == True{} : Bool} =
        LBS.LBS.or_intro_l(Feedback.word_eq(g, w), KU.KU.mem_word(g, t), ew)
      Empty.absurd({CBS.CB.dropped(g, w <> t) == 0n : Nat},
        Logic.Proof.true_ne_false(
          Equal.trans(Bool, True{},
            Bool.or(Feedback.word_eq(g, w), KU.KU.mem_word(g, t)), False{},
            Equal.sym(Bool,
              Bool.or(Feedback.word_eq(g, w), KU.KU.mem_word(g, t)), True{}, h1),
            hm)))
    case False{}:
      +ew : {Feedback.word_eq(g, w) == False{} : Bool} =
        Equal.sym(Bool, b, Feedback.word_eq(g, w), eb)
      +ec : {CBS.CB.dropped(g, w <> t) == CBS.CB.dropped(g, t) : Nat} =
        Equal.cong(Bool, Nat,
          x => Feedback.Bool.case(Nat, x, Nat.add(1n, CBS.CB.dropped(g, t)),
            CBS.CB.dropped(g, t)),
          Feedback.word_eq(g, w), False{}, ew)
      +ht : {KU.KU.mem_word(g, t) == False{} : Bool} =
        LBS.LBS.or_elim_r_false(Feedback.word_eq(g, w), KU.KU.mem_word(g, t), hm, ew)
      Equal.trans(Nat, CBS.CB.dropped(g, w <> t), CBS.CB.dropped(g, t), 0n, ec, k(ht))

def CL.dropped_zero(+g: +List<Nat>, +S: +List<+List<Nat>>,
    +hm: {KU.KU.mem_word(g, S) == False{} : Bool}) ->
  {CBS.CB.dropped(g, S) == 0n : Nat}:
  match S:
    case Nil{}:
      {==}
    case Con{w, t}:
      CL.dropped_zero_go(g, w, t, Feedback.word_eq(g, w), {==},
        q => CL.dropped_zero(g, t, q), hm)

# A list with an occurrence of the guess has one candidate fewer than its
# length outside the guess.
def CL.keep_of_mem(+g: +List<Nat>, +S: +List<+List<Nat>>,
    +hm: {KU.KU.mem_word(g, S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool}) ->
  {Nat.add(CBS.CB.keep(g, S), 1n) == List.length(&2, +List<Nat>, S) : Nat}:
  +d1 : {Nat.is_le(1n, CBS.CB.dropped(g, S)) == True{} : Bool} =
    CL.dropped_pos(g, S, hm)
  +d2 : {Nat.is_le(CBS.CB.dropped(g, S), 1n) == True{} : Bool} =
    CL.dropped_le_one(g, S, nd)
  +d3 : {CBS.CB.dropped(g, S) == 1n : Nat} =
    Equal.sym(Nat, 1n, CBS.CB.dropped(g, S),
      CoverList.Cover.is_le_antisym(1n, CBS.CB.dropped(g, S), d1, d2))
  +e1 : {List.length(&2, +List<Nat>, S)
         == Nat.add(CBS.CB.keep(g, S), CBS.CB.dropped(g, S)) : Nat} =
    CBS.CB.len_split(g, S)
  +e2 : {Nat.add(CBS.CB.keep(g, S), CBS.CB.dropped(g, S))
         == Nat.add(CBS.CB.keep(g, S), 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(CBS.CB.keep(g, S), z),
      CBS.CB.dropped(g, S), 1n, d3)
  Equal.sym(Nat, List.length(&2, +List<Nat>, S), Nat.add(CBS.CB.keep(g, S), 1n),
    Equal.trans(Nat, List.length(&2, +List<Nat>, S),
      Nat.add(CBS.CB.keep(g, S), CBS.CB.dropped(g, S)),
      Nat.add(CBS.CB.keep(g, S), 1n), e1, e2))

# A list without the guess keeps every candidate.
def CL.keep_of_not_mem(+g: +List<Nat>, +S: +List<+List<Nat>>,
    +hm: {KU.KU.mem_word(g, S) == False{} : Bool}) ->
  {CBS.CB.keep(g, S) == List.length(&2, +List<Nat>, S) : Nat}:
  +d0 : {CBS.CB.dropped(g, S) == 0n : Nat} = CL.dropped_zero(g, S, hm)
  +e1 : {List.length(&2, +List<Nat>, S)
         == Nat.add(CBS.CB.keep(g, S), CBS.CB.dropped(g, S)) : Nat} =
    CBS.CB.len_split(g, S)
  +e2 : {Nat.add(CBS.CB.keep(g, S), CBS.CB.dropped(g, S))
         == Nat.add(CBS.CB.keep(g, S), 0n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(CBS.CB.keep(g, S), z),
      CBS.CB.dropped(g, S), 0n, d0)
  +e3 : {List.length(&2, +List<Nat>, S) == CBS.CB.keep(g, S) : Nat} =
    Equal.trans(Nat, List.length(&2, +List<Nat>, S),
      Nat.add(CBS.CB.keep(g, S), CBS.CB.dropped(g, S)), CBS.CB.keep(g, S), e1,
      Equal.trans(Nat, Nat.add(CBS.CB.keep(g, S), CBS.CB.dropped(g, S)),
        Nat.add(CBS.CB.keep(g, S), 0n), CBS.CB.keep(g, S), e2,
        NatProof.NatPrf.add_zero(CBS.CB.keep(g, S))))
  Equal.sym(Nat, List.length(&2, +List<Nat>, S), CBS.CB.keep(g, S), e3)

# A class has a positive number of words.
def CL.ne_pos(+ws: +List<+List<Nat>>,
    +h: {CK.Cover.words_ne(ws) == True{} : Bool}) ->
  {Nat.is_le(1n, Groups.len_words(ws)) == True{} : Bool}:
  match ws:
    case Nil{}:
      Empty.absurd({Nat.is_le(1n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case Con{w, t}:
      CB.CB.is_le_add_self_r(1n, Groups.len_words(t))

# Every class size of a group list without an empty class is positive.
def CL.groups_pos(+groups: +List<Groups.Group>,
    +h: {CK.Cover.all_ne(groups) == True{} : Bool}) ->
  {CL.all_pos(CBS.CB.sizes(groups)) == True{} : Bool}:
  match groups:
    case Nil{}:
      {==}
    case Con{gp, rest}:
      match gp:
        case Groups.Group{f, ws}:
          Logic.Proof.and_intro(Nat.is_le(1n, Groups.len_words(ws)),
            CL.all_pos(CBS.CB.sizes(rest)),
            CL.ne_pos(ws,
              Logic.Proof.and_true_l(CK.Cover.words_ne(ws), CK.Cover.all_ne(rest), h)),
            CL.groups_pos(rest,
              Logic.Proof.and_true_r(CK.Cover.words_ne(ws), CK.Cover.all_ne(rest), h)))

# The size list has one entry per class.
def CL.gsizes_len(+groups: +List<Groups.Group>) ->
  {List.length(&2, Nat, CBS.CB.sizes(groups))
   == List.length(&2, Groups.Group, groups) : Nat}:
  match groups:
    case Nil{}:
      {==}
    case Con{gp, rest}:
      match gp:
        case Groups.Group{f, ws}:
          Equal.cong(Nat, Nat, x => Nat.add(1n, x),
            List.length(&2, Nat, CBS.CB.sizes(rest)),
            List.length(&2, Groups.Group, rest), CL.gsizes_len(rest))

# A word subset of a five-letter list is five letters.
def CL.all_len5_subset(+ws: +List<+List<Nat>>, +S: +List<+List<Nat>>,
    +hw: {KU.KU.word_subset(ws, S) == True{} : Bool},
    +hS: {KU.KU.all_len5(S) == True{} : Bool}) ->
  {KU.KU.all_len5(ws) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{w, t}:
      +hm : {KU.KU.mem_word(w, S) == True{} : Bool} =
        Logic.Proof.and_true_l(KU.KU.mem_word(w, S), KU.KU.word_subset(t, S), hw)
      +ht : {KU.KU.word_subset(t, S) == True{} : Bool} =
        Logic.Proof.and_true_r(KU.KU.mem_word(w, S), KU.KU.word_subset(t, S), hw)
      +hl : {List.length(&2, Nat, w) == 5n : Nat} =
        KU.KU.len5_of_mem(w, S, hS, hm)
      +hb : {Nat.is_eq(List.length(&2, Nat, w), 5n) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(List.length(&2, Nat, w), 5n),
          Nat.is_eq(5n, 5n), True{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, 5n),
            List.length(&2, Nat, w), 5n, hl),
          NatProof.NatPrf.is_eq_refl(5n))
      Logic.Proof.and_intro(Nat.is_eq(List.length(&2, Nat, w), 5n),
        KU.KU.all_len5(t), hb, CL.all_len5_subset(t, S, ht, hS))

# The entry bound moves with the bound.
def CL.all_lt_mono(+ps: +List<Nat>, +m: Nat, +n: Nat,
    +hle: {Nat.is_le(m, n) == True{} : Bool},
    +h: {CL.all_lt(ps, m) == True{} : Bool}) ->
  {CL.all_lt(ps, n) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{p, t}:
      +hp : {Nat.is_lt(p, m) == True{} : Bool} =
        Logic.Proof.and_true_l(Nat.is_lt(p, m), CL.all_lt(t, m), h)
      +ht : {CL.all_lt(t, m) == True{} : Bool} =
        Logic.Proof.and_true_r(Nat.is_lt(p, m), CL.all_lt(t, m), h)
      Logic.Proof.and_intro(Nat.is_lt(p, n), CL.all_lt(t, n),
        NatProof.Nat.is_lt_le_trans(p, m, n, hp, hle),
        CL.all_lt_mono(t, m, n, hle, ht))

# Every entry of a list is below one more than the list's sum.
def CL.all_lt_self(+ps: +List<Nat>) ->
  {CL.all_lt(ps, Nat.add(1n, CB.CB.sum(ps))) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{p, t}:
      +h1 : {Nat.is_le(p, Nat.add(p, CB.CB.sum(t))) == True{} : Bool} =
        CB.CB.is_le_add_self_r(p, CB.CB.sum(t))
      +h2 : {Nat.is_lt(p, Nat.add(1n, Nat.add(p, CB.CB.sum(t))))
             == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(p, Nat.add(p, CB.CB.sum(t)), h1)
      +h3 : {Nat.is_le(Nat.add(1n, CB.CB.sum(t)),
                       Nat.add(1n, Nat.add(p, CB.CB.sum(t)))) == True{} : Bool} =
        NatProof.Nat.is_le_add_l(CB.CB.sum(t), Nat.add(p, CB.CB.sum(t)), 1n,
          NatProof.Nat.is_le_add_self_l(p, CB.CB.sum(t)))
      Logic.Proof.and_intro(Nat.is_lt(p, Nat.add(1n, Nat.add(p, CB.CB.sum(t)))),
        CL.all_lt(t, Nat.add(1n, Nat.add(p, CB.CB.sum(t)))), h2,
        CL.all_lt_mono(t, Nat.add(1n, CB.CB.sum(t)),
          Nat.add(1n, Nat.add(p, CB.CB.sum(t))), h3, CL.all_lt_self(t)))

# The entry bound for a partition of `n - 1`.
def CL.all_lt_mx(+ps: +List<Nat>, +n: Nat,
    +e: {Nat.add(1n, CB.CB.sum(ps)) == n : Nat}) ->
  {CL.all_lt(ps, n) == True{} : Bool}:
  CL.all_lt_mono(ps, Nat.add(1n, CB.CB.sum(ps)), n,
    NatProof.Nat.is_le_eq_r(Nat.add(1n, CB.CB.sum(ps)),
      Nat.add(1n, CB.CB.sum(ps)), n, e,
      NatProof.Nat.is_le_refl(Nat.add(1n, CB.CB.sum(ps)))),
    CL.all_lt_self(ps))

# The entry bound for a proper partition of `n` into positive parts.
def CL.all_lt_omx(+p: Nat, +rest: +List<Nat>, +n: Nat,
    +hpos: {CL.all_pos(p <> rest) == True{} : Bool},
    +hs: {Nat.is_le(1n, CB.CB.sum(rest)) == True{} : Bool},
    +e: {Nat.add(p, CB.CB.sum(rest)) == n : Nat}) ->
  {CL.all_lt(p <> rest, n) == True{} : Bool}:
  +hp : {Nat.is_le(1n, p) == True{} : Bool} =
    Logic.Proof.and_true_l(Nat.is_le(1n, p), CL.all_pos(rest), hpos)
  +hle1 : {Nat.is_le(Nat.add(p, 1n), Nat.add(p, CB.CB.sum(rest)))
           == True{} : Bool} =
    NatProof.Nat.is_le_add_l(1n, CB.CB.sum(rest), p, hs)
  +hle2 : {Nat.is_le(Nat.add(p, 1n), n) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(p, 1n), Nat.add(p, CB.CB.sum(rest)), n,
      e, hle1)
  +ec : {Nat.add(p, 1n) == Nat.add(1n, p) : Nat} =
    Equal.sym(Nat, Nat.add(1n, p), Nat.add(p, 1n),
      NatProof.NatPrf.add_comm(1n, p))
  +hle3 : {Nat.is_le(Nat.add(1n, p), n) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(n, Nat.add(p, 1n), Nat.add(1n, p), ec, hle2)
  +hhead : {Nat.is_lt(p, n) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(p, Nat.add(1n, p), n,
      NatProof.Nat.is_lt_succ_self(p), hle3)
  +hle4 : {Nat.is_le(Nat.add(1n, CB.CB.sum(rest)),
                     Nat.add(p, CB.CB.sum(rest))) == True{} : Bool} =
    NatProof.Nat.is_le_add_r(1n, p, CB.CB.sum(rest), hp)
  +hle5 : {Nat.is_le(Nat.add(1n, CB.CB.sum(rest)), n) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(1n, CB.CB.sum(rest)),
      Nat.add(p, CB.CB.sum(rest)), n, e, hle4)
  Logic.Proof.and_intro(Nat.is_lt(p, n), CL.all_lt(rest, n), hhead,
    CL.all_lt_mono(rest, Nat.add(1n, CB.CB.sum(rest)), n, hle5,
      CL.all_lt_self(rest)))

# ---------------------------------------------------------------------------
# The per-class bound at the model minimum
# ---------------------------------------------------------------------------
#
# The node step of the tree induction needs, for every feedback class of the
# node's guess, the model's minimum of the class's size to sit below the class's
# cost in the children. That is one `Bool` fact per class, so the fact list is
# data and can be folded after it is built. `CL.GL` is that list-indexed
# predicate; `CL.gl_fold` is the per-group scan from the facts to
# `msum <= GroupCost` summed over the list.

def CL.GL(+k: Nat, +kids: +List<Tree.Child>,
    +groups: +List<Groups.Group>) -> Type:
  match groups:
    case Nil{}:
      Unit
    case Con{gp, rest}:
      match gp:
        case Groups.Group{fb, ws}:
          {Nat.is_le(CL.fmin(Groups.len_words(ws), k, k),
                     GC.GC.GroupCost(kids, Groups.Group{fb, ws}))
           == True{} : Bool}
          & CL.GL(k, kids, rest)

def CL.gl_fold(+k: Nat, +kids: +List<Tree.Child>,
    +groups: +List<Groups.Group>, gl: CL.GL(k, kids, groups)) ->
  {Nat.is_le(CL.msum(k, CBS.CB.sizes(groups)),
             GC.GC.Total(kids, groups)) == True{} : Bool}:
  match groups:
    case Nil{}:
      NatProof.Nat.is_le_refl(0n)
    case Con{gp, rest}:
      match gp:
        case Groups.Group{fb, ws}:
          (hh, ht) = gl
          CB.CB.is_le_add(CL.fmin(Groups.len_words(ws), k, k),
            GC.GC.GroupCost(kids, Groups.Group{fb, ws}),
            CL.msum(k, CBS.CB.sizes(rest)), GC.GC.Total(kids, rest),
            hh, CL.gl_fold(k, kids, rest, ht))

# ---------------------------------------------------------------------------
# The class list of a node of a valid tree
# ---------------------------------------------------------------------------
#
# The node step receives the class list as a parameter together with the
# equality that it is the build of the node's guess, so it can inspect the
# classes structurally. These are the transports of the list facts along that
# equality.

def CL.sizes_at(+g: +List<Nat>, +S: +List<+List<Nat>>,
    +groups: +List<Groups.Group>,
    +eg: {groups == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>}) ->
  {CBS.CB.sizes(groups) == CBS.CB.sizes(Groups.groups_build(g, S, Nil{}))
   : +List<Nat>}:
  Equal.cong(+List<Groups.Group>, +List<Nat>, z => CBS.CB.sizes(z),
    groups, Groups.groups_build(g, S, Nil{}), eg)

def CL.all_ne_at(+g: +List<Nat>, +S: +List<+List<Nat>>,
    +groups: +List<Groups.Group>,
    +eg: {groups == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>}) ->
  {CK.Cover.all_ne(groups) == True{} : Bool}:
  +hb : {CK.Cover.all_ne(Groups.groups_build(g, S, Nil{})) == True{} : Bool} =
    CK.Cover.groups_build_ne(g, S, Nil{}, {==})
  Equal.trans(Bool, CK.Cover.all_ne(groups),
    CK.Cover.all_ne(Groups.groups_build(g, S, Nil{})), True{},
    Equal.sym(Bool, CK.Cover.all_ne(Groups.groups_build(g, S, Nil{})),
      CK.Cover.all_ne(groups),
      Equal.cong(+List<Groups.Group>, Bool, z => CK.Cover.all_ne(z),
        Groups.groups_build(g, S, Nil{}), groups, Equal.sym(+List<Groups.Group>,
          groups, Groups.groups_build(g, S, Nil{}), eg))),
    hb)

def CL.partition_at(+g: +List<Nat>, +S: +List<+List<Nat>>,
    +groups: +List<Groups.Group>,
    +eg: {groups == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>}) ->
  {CB.CB.sum(CBS.CB.sizes(groups)) == CBS.CB.keep(g, S) : Nat}:
  +eb : {CB.CB.sum(CBS.CB.sizes(Groups.groups_build(g, S, Nil{})))
         == CBS.CB.keep(g, S) : Nat} =
    CBS.CB.partition(g, S, Nil{})
  Equal.trans(Nat, CB.CB.sum(CBS.CB.sizes(groups)),
    CB.CB.sum(CBS.CB.sizes(Groups.groups_build(g, S, Nil{}))),
    CBS.CB.keep(g, S),
    Equal.cong(+List<Nat>, Nat, z => CB.CB.sum(z), CBS.CB.sizes(groups),
      CBS.CB.sizes(Groups.groups_build(g, S, Nil{})),
      CL.sizes_at(g, S, groups, eg)),
    eb)

def CL.total_at(+g: +List<Nat>, +kids: +List<Tree.Child>,
    +S: +List<+List<Nat>>, +groups: +List<Groups.Group>,
    +eg: {groups == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>}) ->
  {GC.GC.Total(kids, groups) == NodeCost.NodeCost.kid_sum(g, kids, S) : Nat}:
  +eb : {GC.GC.Total(kids, Groups.groups_build(g, S, Nil{}))
         == NodeCost.NodeCost.kid_sum(g, kids, S) : Nat} =
    GC.GC.groups_build_total(g, kids, S)
  Equal.trans(Nat, GC.GC.Total(kids, groups),
    GC.GC.Total(kids, Groups.groups_build(g, S, Nil{})),
    NodeCost.NodeCost.kid_sum(g, kids, S),
    Equal.cong(+List<Groups.Group>, Nat, z => GC.GC.Total(kids, z),
      groups, Groups.groups_build(g, S, Nil{}), eg),
    eb)

# The candidate count from the class sizes, when the guess is a candidate.
def CL.count_mem(+g: +List<Nat>, +S: +List<+List<Nat>>,
    +groups: +List<Groups.Group>,
    +eg: {groups == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>},
    +hm: {KU.KU.mem_word(g, S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool}) ->
  {List.length(&2, +List<Nat>, S)
   == Nat.add(1n, CB.CB.sum(CBS.CB.sizes(groups))) : Nat}:
  +es : {CB.CB.sum(CBS.CB.sizes(groups)) == CBS.CB.keep(g, S) : Nat} =
    CL.partition_at(g, S, groups, eg)
  +ek : {Nat.add(CBS.CB.keep(g, S), 1n)
         == List.length(&2, +List<Nat>, S) : Nat} =
    CL.keep_of_mem(g, S, hm, nd)
  Equal.trans(Nat, List.length(&2, +List<Nat>, S),
    Nat.add(CBS.CB.keep(g, S), 1n),
    Nat.add(1n, CB.CB.sum(CBS.CB.sizes(groups))),
    Equal.sym(Nat, Nat.add(CBS.CB.keep(g, S), 1n),
      List.length(&2, +List<Nat>, S), ek),
    Equal.trans(Nat, Nat.add(CBS.CB.keep(g, S), 1n),
      Nat.add(1n, CBS.CB.keep(g, S)),
      Nat.add(1n, CB.CB.sum(CBS.CB.sizes(groups))),
      NatProof.NatPrf.add_comm(CBS.CB.keep(g, S), 1n),
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), CBS.CB.keep(g, S),
        CB.CB.sum(CBS.CB.sizes(groups)), Equal.sym(Nat,
          CB.CB.sum(CBS.CB.sizes(groups)), CBS.CB.keep(g, S), es))))

# The candidate count from the class sizes, when the guess is not a candidate.
def CL.count_not_mem(+g: +List<Nat>, +S: +List<+List<Nat>>,
    +groups: +List<Groups.Group>,
    +eg: {groups == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>},
    +hm: {KU.KU.mem_word(g, S) == False{} : Bool}) ->
  {List.length(&2, +List<Nat>, S)
   == CB.CB.sum(CBS.CB.sizes(groups)) : Nat}:
  +es : {CB.CB.sum(CBS.CB.sizes(groups)) == CBS.CB.keep(g, S) : Nat} =
    CL.partition_at(g, S, groups, eg)
  +ek : {CBS.CB.keep(g, S) == List.length(&2, +List<Nat>, S) : Nat} =
    CL.keep_of_not_mem(g, S, hm)
  Equal.trans(Nat, List.length(&2, +List<Nat>, S), CBS.CB.keep(g, S),
    CB.CB.sum(CBS.CB.sizes(groups)),
    Equal.sym(Nat, CBS.CB.keep(g, S), List.length(&2, +List<Nat>, S), ek),
    Equal.sym(Nat, CB.CB.sum(CBS.CB.sizes(groups)), CBS.CB.keep(g, S), es))

# The model minimum at one candidate is at most one.
def CL.base_one(+k: Nat, +kr: Nat) ->
  {Nat.is_le(CL.base(CL.vals(k, 1n), 1n, kr), 1n) == True{} : Bool}:
  match kr:
    case 0n:
      NatProof.Nat.is_le_zero_l(1n)
    case 1n+kp:
      NatProof.Nat.is_le_refl(1n)

def CL.fmin_le_one(+kr: Nat, +k: Nat) ->
  {Nat.is_le(CL.fmin(1n, kr, k), 1n) == True{} : Bool}:
  NatProof.Nat.is_le_trans(CL.fmin(1n, kr, k),
    CL.base(CL.vals(k, 1n), 1n, kr), 1n,
    CL.min_le_l(CL.base(CL.vals(k, 1n), 1n, kr),
      Nat.add(1n, CL.base(CL.vals(k, 1n), 1n, k))),
    CL.base_one(k, kr))

# A nonempty group list has a positive size sum.
def CL.sum_sizes_cons(+gp: Groups.Group, +rest: +List<Groups.Group>,
    +hne: {CK.Cover.all_ne(gp <> rest) == True{} : Bool}) ->
  {Nat.is_le(1n, CB.CB.sum(CBS.CB.sizes(gp <> rest))) == True{} : Bool}:
  match gp:
    case Groups.Group{f, ws}:
      +hn : {CK.Cover.words_ne(ws) == True{} : Bool} =
        Logic.Proof.and_true_l(CK.Cover.words_ne(ws), CK.Cover.all_ne(rest), hne)
      +hp : {Nat.is_le(1n, Groups.len_words(ws)) == True{} : Bool} =
        CL.ne_pos(ws, hn)
      NatProof.Nat.is_le_trans(1n, Groups.len_words(ws),
        Nat.add(Groups.len_words(ws), CB.CB.sum(CBS.CB.sizes(rest))),
        hp, CB.CB.is_le_add_self_r(Groups.len_words(ws),
          CB.CB.sum(CBS.CB.sizes(rest))))

# ---------------------------------------------------------------------------
# The node step with the per-class facts as a parameter
# ---------------------------------------------------------------------------
#
# `CL.finish` combines the scan of `CL.gl_fold` with the model's node entry.
# The three branches of the node differ only in the model inequality they
# supply; the cost identity is the same. The guess membership test is a
# parameter so the branches can split on it.

# Eliminate the word test of a tree membership scan with continuations.
def CL.mem_step(-R: Type, +x: +List<Nat>, +h0: +List<Nat>,
    +t: +List<+List<Nat>>, b: Bool,
    +hb: {b == Feedback.word_eq(x, h0) : Bool},
    +hm: {Feedback.Bool.case(Bool, b, True{}, Tree.member_word(x, t))
          == True{} : Bool},
    kt: {Feedback.word_eq(x, h0) == True{} : Bool} -> R,
    kf: {Feedback.word_eq(x, h0) == False{} : Bool}
        -> {Tree.member_word(x, t) == True{} : Bool} -> R) -> R:
  match b:
    case True{}:
      kt(Equal.trans(Bool, Feedback.word_eq(x, h0), b, True{},
        Equal.sym(Bool, b, Feedback.word_eq(x, h0), hb), {==}))
    case False{}:
      kf(Equal.sym(Bool, False{}, Feedback.word_eq(x, h0), hb),
        Equal.trans(Bool, Tree.member_word(x, t),
        Feedback.Bool.case(Bool, b, True{}, Tree.member_word(x, t)), True{},
        Equal.sym(Bool,
          Feedback.Bool.case(Bool, b, True{}, Tree.member_word(x, t)),
          Tree.member_word(x, t),
          Equal.cong(Bool, Bool,
            z => Feedback.Bool.case(Bool, z, True{}, Tree.member_word(x, t)),
            b, False{}, {==})),
        hm))

# Tree membership agrees with the class-count membership.
def CL.mem_tree_ku(+x: +List<Nat>, +S: +List<+List<Nat>>,
    +h: {Tree.member_word(x, S) == True{} : Bool}) ->
  {KU.KU.mem_word(x, S) == True{} : Bool}:
  match S:
    case Nil{}:
      Empty.absurd({KU.KU.mem_word(x, Nil{}) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case Con{h0, t}:
      +hh : {Feedback.Bool.case(Bool, Feedback.word_eq(x, h0), True{},
                Tree.member_word(x, t)) == True{} : Bool} = h
      CL.mem_step({KU.KU.mem_word(x, h0 <> t) == True{} : Bool},
        x, h0, t, Feedback.word_eq(x, h0), {==}, hh,
        ew =>
          Equal.trans(Bool, KU.KU.mem_word(x, h0 <> t),
            Bool.or(True{}, KU.KU.mem_word(x, t)), True{},
            Equal.cong(Bool, Bool, z => Bool.or(z, KU.KU.mem_word(x, t)),
              Feedback.word_eq(x, h0), True{}, ew),
            {==}),
        ewf => ht =>
          +hku : {KU.KU.mem_word(x, t) == True{} : Bool} =
            CL.mem_tree_ku(x, t, ht)
          Equal.trans(Bool, KU.KU.mem_word(x, h0 <> t),
            Bool.or(False{}, KU.KU.mem_word(x, t)), True{},
            Equal.cong(Bool, Bool, z => Bool.or(z, KU.KU.mem_word(x, t)),
              Feedback.word_eq(x, h0), False{}, ewf),
            hku))

# ---------------------------------------------------------------------------
# The node step with the per-class facts as a parameter
# ---------------------------------------------------------------------------
#
# `CL.finish` combines the scan of `CL.gl_fold` with the model's node entry.
# The three branches of the node differ only in the model inequality they
# supply; the cost identity is the same. The guess membership test is a
# parameter so the branches can split on it.

def CL.finish(+k: Nat, +kp: Nat, +g: +List<Nat>, +kids: +List<Tree.Child>,
    +G: +List<+List<Nat>>, +S: +List<+List<Nat>>,
    +groups: +List<Groups.Group>,
    +eg: {groups == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>},
    +hms : {Nat.is_le(CL.msum(k, CBS.CB.sizes(groups)), GC.GC.Total(kids, groups)) == True{} : Bool},
    hlow: {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
                     Nat.add(List.length(&2, +List<Nat>, S),
                       CL.msum(k, CBS.CB.sizes(groups)))) == True{} : Bool},
    v: Tree.Valid(Tree.Node{g, kids}, G, S)) ->
  {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
             Tree.cost(Tree.Node{g, kids}, S)) == True{} : Bool}:
  (ti, ad) = v
  +n : Nat = List.length(&2, +List<Nat>, S)
  +ms : Nat = CL.msum(k, CBS.CB.sizes(groups))
  +ks : Nat = NodeCost.NodeCost.kid_sum(g, kids, S)
  +hfold : {Nat.is_le(ms, GC.GC.Total(kids, groups)) == True{} : Bool} = hms
  +etot : {GC.GC.Total(kids, groups) == ks : Nat} =
    CL.total_at(g, kids, S, groups, eg)
  +hfk : {Nat.is_le(ms, ks) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(ms, GC.GC.Total(kids, groups), ks, etot, hfold)
  +had : {Nat.is_le(Nat.add(n, ms), Nat.add(n, ks)) == True{} : Bool} =
    CB.CB.is_le_add(n, n, ms, ks, NatProof.Nat.is_le_refl(n), hfk)
  +hmain : {Nat.is_le(CL.fmin(n, 1n+kp, k), Nat.add(n, ks)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(CL.fmin(n, 1n+kp, k), Nat.add(n, ms),
      Nat.add(n, ks), hlow, had)
  +ec : {Tree.cost(Tree.Node{g, kids}, S) == Nat.add(n, ks) : Nat} =
    NodeCost.NodeCost.cost_node(g, kids, S, ad)
  NatProof.Nat.is_le_eq_r(CL.fmin(n, 1n+kp, k), Nat.add(n, ks),
    Tree.cost(Tree.Node{g, kids}, S), Equal.sym(Nat,
      Tree.cost(Tree.Node{g, kids}, S), Nat.add(n, ks), ec), hmain)

def CL.node_nil(+k: Nat, +kp: Nat, +g: +List<Nat>,
    +kids: +List<Tree.Child>, +G: +List<+List<Nat>>,
    +S: +List<+List<Nat>>,
    +eg: {Nil{} == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>},
    +hms : {Nat.is_le(CL.msum(k, CBS.CB.sizes(Nil{})), GC.GC.Total(kids, Nil{})) == True{} : Bool},
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, k) == True{} : Bool},
    +hbkr: {CL.gb(G, S, kp) == True{} : Bool},
    v: Tree.Valid(Tree.Node{g, kids}, G, S),
    b: Bool, +eb: {b == KU.KU.mem_word(g, S) : Bool}) ->
  {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
             Tree.cost(Tree.Node{g, kids}, S)) == True{} : Bool}:
  match b:
    case True{}:
      +hm : {KU.KU.mem_word(g, S) == True{} : Bool} =
        Equal.trans(Bool, KU.KU.mem_word(g, S), b, True{},
          Equal.sym(Bool, b, KU.KU.mem_word(g, S), eb), {==})
      +en : {List.length(&2, +List<Nat>, S)
             == Nat.add(1n, CB.CB.sum(CBS.CB.sizes(Nil{}))) : Nat} =
        CL.count_mem(g, S, Nil{}, eg, hm, nd)
      +h1 : {Nat.is_le(CL.fmin(1n, 1n+kp, k), 1n) == True{} : Bool} =
        CL.fmin_le_one(1n+kp, k)
      +h2 : {Nat.is_le(CL.fmin(1n, 1n+kp, k),
                       Nat.add(List.length(&2, +List<Nat>, S),
                         CL.msum(k, CBS.CB.sizes(Nil{})))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(CL.fmin(1n, 1n+kp, k), 1n,
          Nat.add(List.length(&2, +List<Nat>, S),
            CL.msum(k, CBS.CB.sizes(Nil{}))),
          Equal.sym(Nat,
            Nat.add(List.length(&2, +List<Nat>, S),
              CL.msum(k, CBS.CB.sizes(Nil{}))), 1n,
            Equal.trans(Nat,
              Nat.add(List.length(&2, +List<Nat>, S),
                CL.msum(k, CBS.CB.sizes(Nil{}))),
              Nat.add(Nat.add(1n, CB.CB.sum(CBS.CB.sizes(Nil{}))),
                CL.msum(k, CBS.CB.sizes(Nil{}))),
              1n,
              Equal.cong(Nat, Nat,
                z => Nat.add(z, CL.msum(k, CBS.CB.sizes(Nil{}))),
                List.length(&2, +List<Nat>, S),
                Nat.add(1n, CB.CB.sum(CBS.CB.sizes(Nil{}))), en),
              {==})),
          h1)
      CL.finish(k, kp, g, kids, G, S, Nil{}, eg, hms,
        NatProof.Nat.is_le_eq_l(
          Nat.add(List.length(&2, +List<Nat>, S),
            CL.msum(k, CBS.CB.sizes(Nil{}))),
          CL.fmin(1n, 1n+kp, k),
          CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
          Equal.sym(Nat, CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
            CL.fmin(1n, 1n+kp, k),
            Equal.cong(Nat, Nat, z => CL.fmin(z, 1n+kp, k),
              List.length(&2, +List<Nat>, S),
              Nat.add(1n, CB.CB.sum(CBS.CB.sizes(Nil{}))), en)),
          h2),
        v)
    case False{}:
      +hm : {KU.KU.mem_word(g, S) == False{} : Bool} =
        Equal.trans(Bool, KU.KU.mem_word(g, S), b, False{},
          Equal.sym(Bool, b, KU.KU.mem_word(g, S), eb), {==})
      +en : {List.length(&2, +List<Nat>, S)
             == CB.CB.sum(CBS.CB.sizes(Nil{})) : Nat} =
        CL.count_not_mem(g, S, Nil{}, eg, hm)
      +h1 : {Nat.is_le(CL.fmin(0n, 1n+kp, k), 0n) == True{} : Bool} =
        NatProof.Nat.is_le_refl(0n)
      +h2 : {Nat.is_le(CL.fmin(0n, 1n+kp, k),
                       Nat.add(List.length(&2, +List<Nat>, S),
                         CL.msum(k, CBS.CB.sizes(Nil{})))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(CL.fmin(0n, 1n+kp, k), 0n,
          Nat.add(List.length(&2, +List<Nat>, S),
            CL.msum(k, CBS.CB.sizes(Nil{}))),
          Equal.sym(Nat,
            Nat.add(List.length(&2, +List<Nat>, S),
              CL.msum(k, CBS.CB.sizes(Nil{}))), 0n,
            Equal.trans(Nat,
              Nat.add(List.length(&2, +List<Nat>, S),
                CL.msum(k, CBS.CB.sizes(Nil{}))),
              Nat.add(CB.CB.sum(CBS.CB.sizes(Nil{})),
                CL.msum(k, CBS.CB.sizes(Nil{}))),
              0n,
              Equal.cong(Nat, Nat,
                z => Nat.add(z, CL.msum(k, CBS.CB.sizes(Nil{}))),
                List.length(&2, +List<Nat>, S),
                CB.CB.sum(CBS.CB.sizes(Nil{})), en),
              {==})),
          h1)
      CL.finish(k, kp, g, kids, G, S, Nil{}, eg, hms,
        NatProof.Nat.is_le_eq_l(
          Nat.add(List.length(&2, +List<Nat>, S),
            CL.msum(k, CBS.CB.sizes(Nil{}))),
          CL.fmin(0n, 1n+kp, k),
          CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
          Equal.sym(Nat, CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
            CL.fmin(0n, 1n+kp, k),
            Equal.cong(Nat, Nat, z => CL.fmin(z, 1n+kp, k),
              List.length(&2, +List<Nat>, S),
              CB.CB.sum(CBS.CB.sizes(Nil{})), en)),
          h2),
        v)

# ---------------------------------------------------------------------------
# The pure node arithmetic of the model
# ---------------------------------------------------------------------------
#
# The class sizes of the node are passed as a list `ps` equal to `sizes(groups)`,
# so the model inequality can be matched on the sizes rather than on the group
# list. The three shapes of `ps` are a partition of `n-1` (guess in the list),
# an empty list (empty list without the guess), and a proper positive partition
# of `n` (guess outside the list).

def CL.le_l(a: Nat, b: Nat, c: Nat, +e: {a == b : Nat},
    +h: {Nat.is_le(a, c) == True{} : Bool}) ->
  {Nat.is_le(b, c) == True{} : Bool}:
  NatProof.Nat.is_le_eq_l(c, a, b, e, h)

def CL.le_r(a: Nat, b: Nat, c: Nat, +e: {b == c : Nat},
    +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  NatProof.Nat.is_le_eq_r(a, b, c, e, h)

def CL.msum_at(+k: Nat, +ps: +List<Nat>, +groups: +List<Groups.Group>,
    +ep: {ps == CBS.CB.sizes(groups) : +List<Nat>}) ->
  {CL.msum(k, ps) == CL.msum(k, CBS.CB.sizes(groups)) : Nat}:
  Equal.cong(+List<Nat>, Nat, z => CL.msum(k, z), ps,
    CBS.CB.sizes(groups), ep)

# The guess is in the list and no candidate is left outside its class.
def CL.mem_nil(+k: Nat, +kp: Nat, +n: Nat, +e: {n == 1n : Nat}) ->
  {Nat.is_le(CL.fmin(n, 1n+kp, k), Nat.add(n, CL.msum(k, Nil{})))
   == True{} : Bool}:
  +h1 : {Nat.is_le(CL.fmin(1n, 1n+kp, k), 1n) == True{} : Bool} =
    CL.fmin_le_one(1n+kp, k)
  +h2 : {Nat.is_le(CL.fmin(1n, 1n+kp, k),
                   Nat.add(n, CL.msum(k, Nil{}))) == True{} : Bool} =
    CL.le_r(CL.fmin(1n, 1n+kp, k), 1n,
      Nat.add(n, CL.msum(k, Nil{})),
      Equal.sym(Nat, Nat.add(n, CL.msum(k, Nil{})), 1n,
        Equal.trans(Nat, Nat.add(n, CL.msum(k, Nil{})), Nat.add(1n, 0n), 1n,
          Equal.cong(Nat, Nat, z => Nat.add(z, CL.msum(k, Nil{})), n, 1n, e),
          {==})), h1)
  CL.le_l(CL.fmin(1n, 1n+kp, k), CL.fmin(n, 1n+kp, k),
    Nat.add(n, CL.msum(k, Nil{})),
    Equal.sym(Nat, CL.fmin(n, 1n+kp, k), CL.fmin(1n, 1n+kp, k),
      Equal.cong(Nat, Nat, z => CL.fmin(z, 1n+kp, k), n, 1n, e)), h2)

# The guess is not in an empty list.
def CL.notmem_nil(+k: Nat, +kp: Nat, +n: Nat, +e: {n == 0n : Nat}) ->
  {Nat.is_le(CL.fmin(n, 1n+kp, k), Nat.add(n, CL.msum(k, Nil{})))
   == True{} : Bool}:
  +h1 : {Nat.is_le(CL.fmin(0n, 1n+kp, k), 0n) == True{} : Bool} =
    NatProof.Nat.is_le_refl(0n)
  +h2 : {Nat.is_le(CL.fmin(0n, 1n+kp, k),
                   Nat.add(n, CL.msum(k, Nil{}))) == True{} : Bool} =
    CL.le_r(CL.fmin(0n, 1n+kp, k), 0n,
      Nat.add(n, CL.msum(k, Nil{})),
      Equal.sym(Nat, Nat.add(n, CL.msum(k, Nil{})), 0n,
        Equal.trans(Nat, Nat.add(n, CL.msum(k, Nil{})), Nat.add(0n, 0n), 0n,
          Equal.cong(Nat, Nat, z => Nat.add(z, CL.msum(k, Nil{})), n, 0n, e),
          {==})), h1)
  CL.le_l(CL.fmin(0n, 1n+kp, k), CL.fmin(n, 1n+kp, k),
    Nat.add(n, CL.msum(k, Nil{})),
    Equal.sym(Nat, CL.fmin(n, 1n+kp, k), CL.fmin(0n, 1n+kp, k),
      Equal.cong(Nat, Nat, z => CL.fmin(z, 1n+kp, k), n, 0n, e)), h2)

# The guess is in the list and the classes are a positive partition of `n-1`.
def CL.mem_cons(+k: Nat, +kp: Nat, +p: Nat, +rest: +List<Nat>, +n: Nat,
    +e: {n == Nat.add(1n, Nat.add(p, CB.CB.sum(rest))) : Nat},
    +hpos: {CL.all_pos(p <> rest) == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(1n, List.length(&2, Nat, rest)), kp)
            == True{} : Bool},
    +hlt: {CL.all_lt(p <> rest,
             Nat.add(1n, Nat.add(p, CB.CB.sum(rest)))) == True{} : Bool}) ->
  {Nat.is_le(CL.fmin(n, 1n+kp, k), Nat.add(n, CL.msum(k, p <> rest)))
   == True{} : Bool}:
  +hm : {Nat.is_le(CL.fmin(Nat.add(1n, Nat.add(p, CB.CB.sum(rest))), 1n+kp, k),
                   Nat.add(Nat.add(1n, Nat.add(p, CB.CB.sum(rest))),
                     CL.msum(k, p <> rest))) == True{} : Bool} =
    CL.fmin_le_mx(k, kp, p, rest, hpos, hlen, hlt)
  CL.le_l(CL.fmin(Nat.add(1n, Nat.add(p, CB.CB.sum(rest))), 1n+kp, k),
    CL.fmin(n, 1n+kp, k), Nat.add(n, CL.msum(k, p <> rest)),
    Equal.sym(Nat, CL.fmin(n, 1n+kp, k),
      CL.fmin(Nat.add(1n, Nat.add(p, CB.CB.sum(rest))), 1n+kp, k),
      Equal.cong(Nat, Nat, z => CL.fmin(z, 1n+kp, k),
        n, Nat.add(1n, Nat.add(p, CB.CB.sum(rest))), e)),
    CL.le_r(CL.fmin(Nat.add(1n, Nat.add(p, CB.CB.sum(rest))), 1n+kp, k),
      Nat.add(Nat.add(1n, Nat.add(p, CB.CB.sum(rest))), CL.msum(k, p <> rest)),
      Nat.add(n, CL.msum(k, p <> rest)),
      Equal.cong(Nat, Nat, z => Nat.add(z, CL.msum(k, p <> rest)),
        Nat.add(1n, Nat.add(p, CB.CB.sum(rest))), n,
        Equal.sym(Nat, n, Nat.add(1n, Nat.add(p, CB.CB.sum(rest))), e)),
      hm))

# The guess is outside the list and one class holds every candidate.
def CL.notmem_one(+k: Nat, +kp: Nat, +p: Nat, +n: Nat,
    +epn: {p == n : Nat}) ->
  {Nat.is_le(CL.fmin(n, 1n+kp, k), Nat.add(n, CL.msum(k, p <> Nil{})))
   == True{} : Bool}:
  +h : {Nat.is_le(CL.fmin(n, 1n+kp, k),
                  Nat.add(n, CL.fmin(n, k, k))) == True{} : Bool} =
    CL.fmin_le_self(k, 1n+kp, n)
  +ems : {CL.msum(k, p <> Nil{}) == CL.fmin(n, k, k) : Nat} =
    Equal.trans(Nat, CL.msum(k, p <> Nil{}),
      CL.fmin(p, k, k), CL.fmin(n, k, k),
      NatProof.NatPrf.add_zero(CL.fmin(p, k, k)),
      Equal.cong(Nat, Nat, z => CL.fmin(z, k, k), p, n, epn))
  CL.le_r(CL.fmin(n, 1n+kp, k), Nat.add(n, CL.fmin(n, k, k)),
    Nat.add(n, CL.msum(k, p <> Nil{})),
    Equal.sym(Nat, Nat.add(n, CL.msum(k, p <> Nil{})),
      Nat.add(n, CL.fmin(n, k, k)),
      Equal.cong(Nat, Nat, z => Nat.add(n, z),
        CL.msum(k, p <> Nil{}), CL.fmin(n, k, k), ems)), h)

# The guess is outside the list and the classes are a proper positive
# partition of `n`, at least two of them.
def CL.notmem_many(+k: Nat, +kp: Nat, +p: Nat, +rest: +List<Nat>, +n: Nat,
    +hpos: {CL.all_pos(p <> rest) == True{} : Bool},
    +hlen: {Nat.is_le(List.length(&2, Nat, rest), kp) == True{} : Bool},
    +hs: {Nat.is_le(1n, CB.CB.sum(rest)) == True{} : Bool},
    +e: {n == Nat.add(p, CB.CB.sum(rest)) : Nat},
    +hlt: {CL.all_lt(p <> rest, Nat.add(p, CB.CB.sum(rest)))
           == True{} : Bool}) ->
  {Nat.is_le(CL.fmin(n, 1n+kp, k), Nat.add(n, CL.msum(k, p <> rest)))
   == True{} : Bool}:
  match p:
    case 0n:
      Empty.absurd(
        {Nat.is_le(CL.fmin(n, 1n+kp, k),
                   Nat.add(n, CL.msum(k, 0n <> rest))) == True{} : Bool},
        Logic.Proof.false_ne_true(hpos))
    case 1n+pp:
      +hm : {Nat.is_le(CL.fmin(Nat.add(Nat.add(1n, pp), CB.CB.sum(rest)),
                              1n+kp, k),
                       Nat.add(Nat.add(Nat.add(1n, pp), CB.CB.sum(rest)),
                         CL.msum(k, (1n+pp) <> rest))) == True{} : Bool} =
        CL.fmin_le_omx(k, kp, pp, rest, hpos, hlen, hs, hlt)
      +lm : Nat = Nat.add(Nat.add(1n, pp), CB.CB.sum(rest))
      CL.le_l(CL.fmin(lm, 1n+kp, k),
        CL.fmin(n, 1n+kp, k),
        Nat.add(n, CL.msum(k, (1n+pp) <> rest)),
        Equal.sym(Nat, CL.fmin(n, 1n+kp, k), CL.fmin(lm, 1n+kp, k),
          Equal.cong(Nat, Nat, z => CL.fmin(z, 1n+kp, k), n, lm, e)),
        CL.le_r(CL.fmin(lm, 1n+kp, k),
          Nat.add(lm, CL.msum(k, (1n+pp) <> rest)),
          Nat.add(n, CL.msum(k, (1n+pp) <> rest)),
          Equal.sym(Nat, Nat.add(n, CL.msum(k, (1n+pp) <> rest)),
            Nat.add(lm, CL.msum(k, (1n+pp) <> rest)),
            Equal.cong(Nat, Nat, z => Nat.add(z, CL.msum(k, (1n+pp) <> rest)),
              n, lm, e)),
          hm))

# A nonempty positive list has a positive sum.
def CL.sum_pos_cons(+q: Nat, +rest: +List<Nat>,
    +hpos: {CL.all_pos(q <> rest) == True{} : Bool}) ->
  {Nat.is_le(1n, CB.CB.sum(q <> rest)) == True{} : Bool}:
  +hq : {Nat.is_le(1n, q) == True{} : Bool} =
    Logic.Proof.and_true_l(Nat.is_le(1n, q), CL.all_pos(rest), hpos)
  NatProof.Nat.is_le_trans(1n, q, Nat.add(q, CB.CB.sum(rest)), hq,
    CB.CB.is_le_add_self_r(q, CB.CB.sum(rest)))

# The class-count bounds the node step needs from the guess list.
def CL.mem_kp_le(+g: +List<Nat>, +S: +List<+List<Nat>>, +kp: Nat,
    +G: +List<+List<Nat>>,
    +hm: {KU.KU.mem_word(g, S) == True{} : Bool},
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +hbkr: {CL.gb(G, S, 1n+kp) == True{} : Bool},
    +hmg: {KU.KU.mem_word(g, G) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})), kp)
   == True{} : Bool}:
  +hl : {List.length(&2, Nat, g) == 5n : Nat} =
    KU.KU.len5_of_mem(g, S, hS5, hm)
  +he : {Nat.is_eq(List.length(&2, Nat, g), 5n) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(List.length(&2, Nat, g), 5n),
      Nat.is_eq(5n, 5n), True{},
      Equal.cong(Nat, Bool, z => Nat.is_eq(z, 5n),
        List.length(&2, Nat, g), 5n, hl),
      NatProof.NatPrf.is_eq_refl(5n))
  +hg5 : {SolveFast.is_len5(g) == True{} : Bool} =
    CL.is_len5_of_len(g, he)
  +hcl : {Nat.is_le(KU.KU.classes(g, S), 1n+kp) == True{} : Bool} =
    CL.gb_at(G, S, 1n+kp, g, hbkr, hmg)
  CL.groups_le_pred(g, S, kp, hg5, hS5, hm, hcl)

def CL.notmem_len_le(+g: +List<Nat>, +S: +List<+List<Nat>>, +kp: Nat,
    +G: +List<+List<Nat>>,
    +hbkr: {CL.gb(G, S, 1n+kp) == True{} : Bool},
    +hmg: {KU.KU.mem_word(g, G) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})),
             1n+kp) == True{} : Bool}:
  +hcl : {Nat.is_le(KU.KU.classes(g, S), 1n+kp) == True{} : Bool} =
    CL.gb_at(G, S, 1n+kp, g, hbkr, hmg)
  CL.groups_le(g, S, 1n+kp, hcl)

def CL.allpos_at(+ps: +List<Nat>, +groups: +List<Groups.Group>,
    +ep: {ps == CBS.CB.sizes(groups) : +List<Nat>}) ->
  {CL.all_pos(ps) == CL.all_pos(CBS.CB.sizes(groups)) : Bool}:
  Equal.cong(+List<Nat>, Bool, z => CL.all_pos(z), ps,
    CBS.CB.sizes(groups), ep)

# `sizes(groups)` has the same length as the group list.
def CL.sizes_len_at(+ps: +List<Nat>, +g: +List<Nat>,
    +S: +List<+List<Nat>>, +groups: +List<Groups.Group>,
    +ep: {ps == CBS.CB.sizes(groups) : +List<Nat>},
    +eg: {groups == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>}) ->
  {List.length(&2, Nat, ps)
   == List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})) : Nat}:
  Equal.trans(Nat, List.length(&2, Nat, ps),
    List.length(&2, Nat, CBS.CB.sizes(groups)),
    List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})),
    Equal.cong(+List<Nat>, Nat, z => List.length(&2, Nat, z), ps,
      CBS.CB.sizes(groups), ep),
    Equal.trans(Nat, List.length(&2, Nat, CBS.CB.sizes(groups)),
      List.length(&2, Groups.Group, groups),
      List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})),
      CL.gsizes_len(groups),
      Equal.cong(+List<Groups.Group>, Nat,
        z => List.length(&2, Groups.Group, z), groups,
        Groups.groups_build(g, S, Nil{}), eg)))

# The same, with `groups` in place of the build, for the finite group lists.
def CL.ps_len(+ps: +List<Nat>, +groups: +List<Groups.Group>,
    +ep: {ps == CBS.CB.sizes(groups) : +List<Nat>}) ->
  {List.length(&2, Nat, ps) == List.length(&2, Nat, CBS.CB.sizes(groups)) : Nat}:
  Equal.cong(+List<Nat>, Nat, z => List.length(&2, Nat, z), ps,
    CBS.CB.sizes(groups), ep)

def CL.node_ps_nil(+k: Nat, +kp: Nat, +g: +List<Nat>,
    +kids: +List<Tree.Child>, +G: +List<+List<Nat>>,
    +S: +List<+List<Nat>>, +groups: +List<Groups.Group>,
    +ep: {Nil{} == CBS.CB.sizes(groups) : +List<Nat>},
    +eg: {groups == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>},
    +hms : {Nat.is_le(CL.msum(k, CBS.CB.sizes(groups)), GC.GC.Total(kids, groups)) == True{} : Bool},
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, k) == True{} : Bool},
    +hbkr: {CL.gb(G, S, 1n+kp) == True{} : Bool},
    v: Tree.Valid(Tree.Node{g, kids}, G, S),
    +hmg: {KU.KU.mem_word(g, G) == True{} : Bool},
    b: Bool, +eb: {b == KU.KU.mem_word(g, S) : Bool}) ->
  {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
             Tree.cost(Tree.Node{g, kids}, S)) == True{} : Bool}:
  match b:
    case True{}:
      +hm : {KU.KU.mem_word(g, S) == True{} : Bool} =
        Equal.trans(Bool, KU.KU.mem_word(g, S), b, True{},
          Equal.sym(Bool, b, KU.KU.mem_word(g, S), eb), {==})
      +e0 : {List.length(&2, +List<Nat>, S)
             == Nat.add(1n, CB.CB.sum(CBS.CB.sizes(groups))) : Nat} =
        CL.count_mem(g, S, groups, eg, hm, nd)
      +e1 : {Nat.add(1n, CB.CB.sum(CBS.CB.sizes(groups)))
             == Nat.add(1n, CB.CB.sum(Nil{})) : Nat} =
        Equal.cong(+List<Nat>, Nat, z => Nat.add(1n, CB.CB.sum(z)),
          CBS.CB.sizes(groups), Nil{}, Equal.sym(+List<Nat>, Nil{},
            CBS.CB.sizes(groups), ep))
      +e : {List.length(&2, +List<Nat>, S) == 1n : Nat} =
        Equal.trans(Nat, List.length(&2, +List<Nat>, S),
          Nat.add(1n, CB.CB.sum(CBS.CB.sizes(groups))),
          Nat.add(1n, CB.CB.sum(Nil{})), e0, Equal.trans(Nat,
            Nat.add(1n, CB.CB.sum(CBS.CB.sizes(groups))),
            Nat.add(1n, CB.CB.sum(Nil{})), 1n, e1, {==}))
      +h : {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
                      Nat.add(List.length(&2, +List<Nat>, S),
                        CL.msum(k, Nil{}))) == True{} : Bool} =
        CL.mem_nil(k, kp, List.length(&2, +List<Nat>, S), e)
      CL.finish(k, kp, g, kids, G, S, groups, eg, hms,
        CL.le_r(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
          Nat.add(List.length(&2, +List<Nat>, S), CL.msum(k, Nil{})),
          Nat.add(List.length(&2, +List<Nat>, S),
            CL.msum(k, CBS.CB.sizes(groups))),
          Equal.cong(Nat, Nat,
            z => Nat.add(List.length(&2, +List<Nat>, S), z),
            CL.msum(k, Nil{}), CL.msum(k, CBS.CB.sizes(groups)),
            CL.msum_at(k, Nil{}, groups, ep)),
          h), v)
    case False{}:
      +hm : {KU.KU.mem_word(g, S) == False{} : Bool} =
        Equal.trans(Bool, KU.KU.mem_word(g, S), b, False{},
          Equal.sym(Bool, b, KU.KU.mem_word(g, S), eb), {==})
      +e0 : {List.length(&2, +List<Nat>, S)
             == CB.CB.sum(CBS.CB.sizes(groups)) : Nat} =
        CL.count_not_mem(g, S, groups, eg, hm)
      +e1 : {CB.CB.sum(CBS.CB.sizes(groups)) == CB.CB.sum(Nil{}) : Nat} =
        Equal.cong(+List<Nat>, Nat, z => CB.CB.sum(z),
          CBS.CB.sizes(groups), Nil{}, Equal.sym(+List<Nat>, Nil{},
            CBS.CB.sizes(groups), ep))
      +e : {List.length(&2, +List<Nat>, S) == 0n : Nat} =
        Equal.trans(Nat, List.length(&2, +List<Nat>, S),
          CB.CB.sum(CBS.CB.sizes(groups)), 0n, e0,
          Equal.trans(Nat, CB.CB.sum(CBS.CB.sizes(groups)), CB.CB.sum(Nil{}),
            0n, e1, {==}))
      +h : {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
                      Nat.add(List.length(&2, +List<Nat>, S),
                        CL.msum(k, Nil{}))) == True{} : Bool} =
        CL.notmem_nil(k, kp, List.length(&2, +List<Nat>, S), e)
      CL.finish(k, kp, g, kids, G, S, groups, eg, hms,
        CL.le_r(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
          Nat.add(List.length(&2, +List<Nat>, S), CL.msum(k, Nil{})),
          Nat.add(List.length(&2, +List<Nat>, S),
            CL.msum(k, CBS.CB.sizes(groups))),
          Equal.cong(Nat, Nat,
            z => Nat.add(List.length(&2, +List<Nat>, S), z),
            CL.msum(k, Nil{}), CL.msum(k, CBS.CB.sizes(groups)),
            CL.msum_at(k, Nil{}, groups, ep)),
          h), v)

def CL.node_ps_one(+k: Nat, +kp: Nat, +g: +List<Nat>,
    +kids: +List<Tree.Child>, +G: +List<+List<Nat>>,
    +S: +List<+List<Nat>>, +groups: +List<Groups.Group>, +p: Nat,
    +ep: {p <> Nil{} == CBS.CB.sizes(groups) : +List<Nat>},
    +eg: {groups == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>},
    +hms : {Nat.is_le(CL.msum(k, CBS.CB.sizes(groups)), GC.GC.Total(kids, groups)) == True{} : Bool},
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, k) == True{} : Bool},
    +hbkr: {CL.gb(G, S, 1n+kp) == True{} : Bool},
    v: Tree.Valid(Tree.Node{g, kids}, G, S),
    +hmg: {KU.KU.mem_word(g, G) == True{} : Bool},
    b: Bool, +eb: {b == KU.KU.mem_word(g, S) : Bool}) ->
  {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
             Tree.cost(Tree.Node{g, kids}, S)) == True{} : Bool}:
  match b:
    case True{}:
      +hm : {KU.KU.mem_word(g, S) == True{} : Bool} =
        Equal.trans(Bool, KU.KU.mem_word(g, S), b, True{},
          Equal.sym(Bool, b, KU.KU.mem_word(g, S), eb), {==})
      +hpos : {CL.all_pos(p <> Nil{}) == True{} : Bool} =
        Equal.trans(Bool, CL.all_pos(p <> Nil{}),
          CL.all_pos(CBS.CB.sizes(groups)), True{},
          CL.allpos_at(p <> Nil{}, groups, ep),
          CL.groups_pos(groups, CL.all_ne_at(g, S, groups, eg)))
      +hlg : {Nat.is_le(List.length(&2, Groups.Group,
                     Groups.groups_build(g, S, Nil{})), kp) == True{} : Bool} =
        CL.mem_kp_le(g, S, kp, G, hm, hS5, hbkr, hmg)
      +el : {List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{}))
             == 1n : Nat} =
        Equal.sym(Nat, List.length(&2, Nat, p <> Nil{}),
          List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})),
          CL.sizes_len_at(p <> Nil{}, g, S, groups, ep, eg))
      +hlen : {Nat.is_le(Nat.add(1n, List.length(&2, Nat, Nil{})), kp)
               == True{} : Bool} =
        CL.le_l(List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})),
          1n, kp, el, hlg)
      +e0 : {List.length(&2, +List<Nat>, S)
             == Nat.add(1n, CB.CB.sum(CBS.CB.sizes(groups))) : Nat} =
        CL.count_mem(g, S, groups, eg, hm, nd)
      +es : {Nat.add(1n, CB.CB.sum(CBS.CB.sizes(groups)))
             == Nat.add(1n, CB.CB.sum(p <> Nil{})) : Nat} =
        Equal.cong(+List<Nat>, Nat, z => Nat.add(1n, CB.CB.sum(z)),
          CBS.CB.sizes(groups), p <> Nil{}, Equal.sym(+List<Nat>,
            p <> Nil{}, CBS.CB.sizes(groups), ep))
      +en : {List.length(&2, +List<Nat>, S)
             == Nat.add(1n, Nat.add(p, CB.CB.sum(Nil{}))) : Nat} =
        Equal.trans(Nat, List.length(&2, +List<Nat>, S),
          Nat.add(1n, CB.CB.sum(CBS.CB.sizes(groups))),
          Nat.add(1n, Nat.add(p, CB.CB.sum(Nil{}))), e0, es)
      +hlt : {CL.all_lt(p <> Nil{},
                Nat.add(1n, Nat.add(p, CB.CB.sum(Nil{})))) == True{} : Bool} =
        CL.all_lt_self(p <> Nil{})
      +h : {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
                      Nat.add(List.length(&2, +List<Nat>, S),
                        CL.msum(k, p <> Nil{}))) == True{} : Bool} =
        CL.mem_cons(k, kp, p, Nil{}, List.length(&2, +List<Nat>, S), en,
          hpos, hlen, hlt)
      CL.finish(k, kp, g, kids, G, S, groups, eg, hms,
        CL.le_r(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
          Nat.add(List.length(&2, +List<Nat>, S), CL.msum(k, p <> Nil{})),
          Nat.add(List.length(&2, +List<Nat>, S),
            CL.msum(k, CBS.CB.sizes(groups))),
          Equal.cong(Nat, Nat,
            z => Nat.add(List.length(&2, +List<Nat>, S), z),
            CL.msum(k, p <> Nil{}), CL.msum(k, CBS.CB.sizes(groups)),
            CL.msum_at(k, p <> Nil{}, groups, ep)),
          h), v)
    case False{}:
      +hm : {KU.KU.mem_word(g, S) == False{} : Bool} =
        Equal.trans(Bool, KU.KU.mem_word(g, S), b, False{},
          Equal.sym(Bool, b, KU.KU.mem_word(g, S), eb), {==})
      +e0 : {List.length(&2, +List<Nat>, S)
             == CB.CB.sum(CBS.CB.sizes(groups)) : Nat} =
        CL.count_not_mem(g, S, groups, eg, hm)
      +es : {CB.CB.sum(CBS.CB.sizes(groups))
             == CB.CB.sum(p <> Nil{}) : Nat} =
        Equal.cong(+List<Nat>, Nat, z => CB.CB.sum(z),
          CBS.CB.sizes(groups), p <> Nil{}, Equal.sym(+List<Nat>,
            p <> Nil{}, CBS.CB.sizes(groups), ep))
      +en : {List.length(&2, +List<Nat>, S)
             == Nat.add(p, CB.CB.sum(Nil{})) : Nat} =
        Equal.trans(Nat, List.length(&2, +List<Nat>, S),
          CB.CB.sum(CBS.CB.sizes(groups)), Nat.add(p, CB.CB.sum(Nil{})),
          e0, es)
      +epn : {p == List.length(&2, +List<Nat>, S) : Nat} =
        Equal.trans(Nat, p, Nat.add(p, CB.CB.sum(Nil{})),
          List.length(&2, +List<Nat>, S),
          Equal.sym(Nat, Nat.add(p, 0n), p, NatProof.NatPrf.add_zero(p)),
          Equal.sym(Nat,
            List.length(&2, +List<Nat>, S), Nat.add(p, CB.CB.sum(Nil{})), en))
      +h : {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
                      Nat.add(List.length(&2, +List<Nat>, S),
                        CL.msum(k, p <> Nil{}))) == True{} : Bool} =
        CL.notmem_one(k, kp, p, List.length(&2, +List<Nat>, S), epn)
      CL.finish(k, kp, g, kids, G, S, groups, eg, hms,
        CL.le_r(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
          Nat.add(List.length(&2, +List<Nat>, S), CL.msum(k, p <> Nil{})),
          Nat.add(List.length(&2, +List<Nat>, S),
            CL.msum(k, CBS.CB.sizes(groups))),
          Equal.cong(Nat, Nat,
            z => Nat.add(List.length(&2, +List<Nat>, S), z),
            CL.msum(k, p <> Nil{}), CL.msum(k, CBS.CB.sizes(groups)),
            CL.msum_at(k, p <> Nil{}, groups, ep)),
          h), v)

def CL.node_ps_many(+k: Nat, +kp: Nat, +g: +List<Nat>,
    +kids: +List<Tree.Child>, +G: +List<+List<Nat>>,
    +S: +List<+List<Nat>>, +groups: +List<Groups.Group>, +p: Nat,
    +q: Nat, +rest2: +List<Nat>,
    +ep: {p <> (q <> rest2) == CBS.CB.sizes(groups) : +List<Nat>},
    +eg: {groups == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>},
    +hms : {Nat.is_le(CL.msum(k, CBS.CB.sizes(groups)), GC.GC.Total(kids, groups)) == True{} : Bool},
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, k) == True{} : Bool},
    +hbkr: {CL.gb(G, S, 1n+kp) == True{} : Bool},
    v: Tree.Valid(Tree.Node{g, kids}, G, S),
    +hmg: {KU.KU.mem_word(g, G) == True{} : Bool},
    b: Bool, +eb: {b == KU.KU.mem_word(g, S) : Bool}) ->
  {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
             Tree.cost(Tree.Node{g, kids}, S)) == True{} : Bool}:
  match b:
    case True{}:
      +hm : {KU.KU.mem_word(g, S) == True{} : Bool} =
        Equal.trans(Bool, KU.KU.mem_word(g, S), b, True{},
          Equal.sym(Bool, b, KU.KU.mem_word(g, S), eb), {==})
      +hpos : {CL.all_pos(p <> (q <> rest2)) == True{} : Bool} =
        Equal.trans(Bool, CL.all_pos(p <> (q <> rest2)),
          CL.all_pos(CBS.CB.sizes(groups)), True{},
          CL.allpos_at(p <> (q <> rest2), groups, ep),
          CL.groups_pos(groups, CL.all_ne_at(g, S, groups, eg)))
      +hlg : {Nat.is_le(List.length(&2, Groups.Group,
                     Groups.groups_build(g, S, Nil{})), kp) == True{} : Bool} =
        CL.mem_kp_le(g, S, kp, G, hm, hS5, hbkr, hmg)
      +el : {List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{}))
             == Nat.add(1n, List.length(&2, Nat, q <> rest2)) : Nat} =
        Equal.sym(Nat, List.length(&2, Nat, p <> (q <> rest2)),
          List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})),
          CL.sizes_len_at(p <> (q <> rest2), g, S, groups, ep, eg))
      +hlen : {Nat.is_le(Nat.add(1n, List.length(&2, Nat, q <> rest2)), kp)
               == True{} : Bool} =
        CL.le_l(List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})),
          Nat.add(1n, List.length(&2, Nat, q <> rest2)), kp, el, hlg)
      +e0 : {List.length(&2, +List<Nat>, S)
             == Nat.add(1n, CB.CB.sum(CBS.CB.sizes(groups))) : Nat} =
        CL.count_mem(g, S, groups, eg, hm, nd)
      +es : {Nat.add(1n, CB.CB.sum(CBS.CB.sizes(groups)))
             == Nat.add(1n, CB.CB.sum(p <> (q <> rest2))) : Nat} =
        Equal.cong(+List<Nat>, Nat, z => Nat.add(1n, CB.CB.sum(z)),
          CBS.CB.sizes(groups), p <> (q <> rest2), Equal.sym(+List<Nat>,
            p <> (q <> rest2), CBS.CB.sizes(groups), ep))
      +en : {List.length(&2, +List<Nat>, S)
             == Nat.add(1n, Nat.add(p, CB.CB.sum(q <> rest2))) : Nat} =
        Equal.trans(Nat, List.length(&2, +List<Nat>, S),
          Nat.add(1n, CB.CB.sum(CBS.CB.sizes(groups))),
          Nat.add(1n, Nat.add(p, CB.CB.sum(q <> rest2))), e0, es)
      +hlt : {CL.all_lt(p <> (q <> rest2),
                Nat.add(1n, Nat.add(p, CB.CB.sum(q <> rest2))))
              == True{} : Bool} =
        CL.all_lt_self(p <> (q <> rest2))
      +h : {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
                      Nat.add(List.length(&2, +List<Nat>, S),
                        CL.msum(k, p <> (q <> rest2)))) == True{} : Bool} =
        CL.mem_cons(k, kp, p, q <> rest2, List.length(&2, +List<Nat>, S),
          en, hpos, hlen, hlt)
      CL.finish(k, kp, g, kids, G, S, groups, eg, hms,
        CL.le_r(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
          Nat.add(List.length(&2, +List<Nat>, S),
            CL.msum(k, p <> (q <> rest2))),
          Nat.add(List.length(&2, +List<Nat>, S),
            CL.msum(k, CBS.CB.sizes(groups))),
          Equal.cong(Nat, Nat,
            z => Nat.add(List.length(&2, +List<Nat>, S), z),
            CL.msum(k, p <> (q <> rest2)), CL.msum(k, CBS.CB.sizes(groups)),
            CL.msum_at(k, p <> (q <> rest2), groups, ep)),
          h), v)
    case False{}:
      +hm : {KU.KU.mem_word(g, S) == False{} : Bool} =
        Equal.trans(Bool, KU.KU.mem_word(g, S), b, False{},
          Equal.sym(Bool, b, KU.KU.mem_word(g, S), eb), {==})
      +hpos : {CL.all_pos(p <> (q <> rest2)) == True{} : Bool} =
        Equal.trans(Bool, CL.all_pos(p <> (q <> rest2)),
          CL.all_pos(CBS.CB.sizes(groups)), True{},
          CL.allpos_at(p <> (q <> rest2), groups, ep),
          CL.groups_pos(groups, CL.all_ne_at(g, S, groups, eg)))
      +hposr : {CL.all_pos(q <> rest2) == True{} : Bool} =
        Logic.Proof.and_true_r(Nat.is_le(1n, p), CL.all_pos(q <> rest2), hpos)
      +hlg : {Nat.is_le(List.length(&2, Groups.Group,
                     Groups.groups_build(g, S, Nil{})), 1n+kp) == True{} : Bool} =
        CL.notmem_len_le(g, S, kp, G, hbkr, hmg)
      +el : {List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{}))
             == Nat.add(1n, List.length(&2, Nat, q <> rest2)) : Nat} =
        Equal.sym(Nat, List.length(&2, Nat, p <> (q <> rest2)),
          List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})),
          CL.sizes_len_at(p <> (q <> rest2), g, S, groups, ep, eg))
      +hl : {Nat.is_le(Nat.add(1n, List.length(&2, Nat, q <> rest2)), 1n+kp)
            == True{} : Bool} =
        CL.le_l(List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})),
          Nat.add(1n, List.length(&2, Nat, q <> rest2)), 1n+kp, el, hlg)
      +hlen : {Nat.is_le(List.length(&2, Nat, q <> rest2), kp) == True{} : Bool} =
        NatProof.Nat.is_le_succ_inv(List.length(&2, Nat, q <> rest2), kp, hl)
      +hs : {Nat.is_le(1n, CB.CB.sum(q <> rest2)) == True{} : Bool} =
        CL.sum_pos_cons(q, rest2, hposr)
      +e0 : {List.length(&2, +List<Nat>, S)
             == CB.CB.sum(CBS.CB.sizes(groups)) : Nat} =
        CL.count_not_mem(g, S, groups, eg, hm)
      +es : {CB.CB.sum(CBS.CB.sizes(groups))
             == CB.CB.sum(p <> (q <> rest2)) : Nat} =
        Equal.cong(+List<Nat>, Nat, z => CB.CB.sum(z),
          CBS.CB.sizes(groups), p <> (q <> rest2), Equal.sym(+List<Nat>,
            p <> (q <> rest2), CBS.CB.sizes(groups), ep))
      +en : {List.length(&2, +List<Nat>, S)
             == Nat.add(p, CB.CB.sum(q <> rest2)) : Nat} =
        Equal.trans(Nat, List.length(&2, +List<Nat>, S),
          CB.CB.sum(CBS.CB.sizes(groups)),
          Nat.add(p, CB.CB.sum(q <> rest2)), e0, es)
      +hlt : {CL.all_lt(p <> (q <> rest2),
                Nat.add(p, CB.CB.sum(q <> rest2))) == True{} : Bool} =
        CL.all_lt_omx(p, q <> rest2, Nat.add(p, CB.CB.sum(q <> rest2)),
          hpos, hs, {==})
      +h : {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
                      Nat.add(List.length(&2, +List<Nat>, S),
                        CL.msum(k, p <> (q <> rest2)))) == True{} : Bool} =
        CL.notmem_many(k, kp, p, q <> rest2, List.length(&2, +List<Nat>, S),
          hpos, hlen, hs, en, hlt)
      CL.finish(k, kp, g, kids, G, S, groups, eg, hms,
        CL.le_r(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
          Nat.add(List.length(&2, +List<Nat>, S),
            CL.msum(k, p <> (q <> rest2))),
          Nat.add(List.length(&2, +List<Nat>, S),
            CL.msum(k, CBS.CB.sizes(groups))),
          Equal.cong(Nat, Nat,
            z => Nat.add(List.length(&2, +List<Nat>, S), z),
            CL.msum(k, p <> (q <> rest2)), CL.msum(k, CBS.CB.sizes(groups)),
            CL.msum_at(k, p <> (q <> rest2), groups, ep)),
          h), v)

def CL.node_gl_pos(+k: Nat, +kp: Nat, +g: +List<Nat>,
    +kids: +List<Tree.Child>, +groups: +List<Groups.Group>,
    +ps: +List<Nat>, +G: +List<+List<Nat>>, +S: +List<+List<Nat>>,
    +ep: {ps == CBS.CB.sizes(groups) : +List<Nat>},
    +eg: {groups == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>},
    +hms : {Nat.is_le(CL.msum(k, CBS.CB.sizes(groups)), GC.GC.Total(kids, groups)) == True{} : Bool},
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, k) == True{} : Bool},
    +hbkr: {CL.gb(G, S, 1n+kp) == True{} : Bool},
    v: Tree.Valid(Tree.Node{g, kids}, G, S),
    +hmg: {KU.KU.mem_word(g, G) == True{} : Bool},
    b: Bool, +eb: {b == KU.KU.mem_word(g, S) : Bool}) ->
  {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), 1n+kp, k),
             Tree.cost(Tree.Node{g, kids}, S)) == True{} : Bool}:
  match ps:
    case Nil{}:
      CL.node_ps_nil(k, kp, g, kids, G, S, groups, ep, eg, hms, hS5, nd,
        hbk, hbkr, v, hmg, b, eb)
    case Con{p, rest}:
      match rest:
        case Nil{}:
          CL.node_ps_one(k, kp, g, kids, G, S, groups, p, ep, eg, hms, hS5,
            nd, hbk, hbkr, v, hmg, b, eb)
        case Con{q, rest2}:
          CL.node_ps_many(k, kp, g, kids, G, S, groups, p, q, rest2, ep, eg,
            hms, hS5, nd, hbk, hbkr, v, hmg, b, eb)

def CL.fmin_zero_kr(+n: Nat, +k: Nat) -> {CL.fmin(n, 0n, k) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      {==}

def CL.node_gl(+k: Nat, +kr: Nat, +g: +List<Nat>,
    +kids: +List<Tree.Child>, +groups: +List<Groups.Group>,
    +ps: +List<Nat>, +G: +List<+List<Nat>>, +S: +List<+List<Nat>>,
    +ep: {ps == CBS.CB.sizes(groups) : +List<Nat>},
    +eg: {groups == Groups.groups_build(g, S, Nil{}) : +List<Groups.Group>},
    +hms : {Nat.is_le(CL.msum(k, CBS.CB.sizes(groups)), GC.GC.Total(kids, groups)) == True{} : Bool},
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, k) == True{} : Bool},
    +hbkr: {CL.gb(G, S, kr) == True{} : Bool},
    v: Tree.Valid(Tree.Node{g, kids}, G, S),
    +hmg: {KU.KU.mem_word(g, G) == True{} : Bool},
    b: Bool, +eb: {b == KU.KU.mem_word(g, S) : Bool}) ->
  {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), kr, k),
             Tree.cost(Tree.Node{g, kids}, S)) == True{} : Bool}:
  match kr:
    case 0n:
      NatProof.Nat.is_le_eq_l(Tree.cost(Tree.Node{g, kids}, S), 0n,
        CL.fmin(List.length(&2, +List<Nat>, S), 0n, k),
        Equal.sym(Nat, CL.fmin(List.length(&2, +List<Nat>, S), 0n, k), 0n,
          CL.fmin_zero_kr(List.length(&2, +List<Nat>, S), k)),
        NatProof.Nat.is_le_zero_l(Tree.cost(Tree.Node{g, kids}, S)))
    case 1n+kp:
      CL.node_gl_pos(k, kp, g, kids, groups, ps, G, S, ep, eg, hms, hS5, nd,
        hbk, hbkr, v, hmg, b, eb)

# ---------------------------------------------------------------------------
# The tree statement
# ---------------------------------------------------------------------------
#
# `CL.FT(k, kr, t)` is the model's lower bound for the tree `t`: the root may
# split into at most `kr` classes (the win included) and every other node into
# at most `k`, every guess of `G` splits the node's candidate list into at most
# `k` classes (`hbk`, and `hbkr` at the root), and the candidates are distinct
# five-letter words. `CL.node_gl` proves the node case once the per-class facts
# `CL.GL(k, kids, groups_build(g, S, Nil))` are supplied; the remaining step is
# to build those facts from `Tree.Valid` by recursion over the tree.

def CL.FT(+k: Nat, +kr: Nat, t: Tree.Tree) -> Type:
  @G: +List<+List<Nat>> -> @S: +List<+List<Nat>> ->
  @hS5: {KU.KU.all_len5(S) == True{} : Bool} ->
  @nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool} ->
  @hbk: {CL.gb(G, S, k) == True{} : Bool} ->
  @hbkr: {CL.gb(G, S, kr) == True{} : Bool} ->
  Tree.Valid(t, G, S) ->
  {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), kr, k), Tree.cost(t, S))
   == True{} : Bool}

# ---------------------------------------------------------------------------
# Popping a child's value from the child list
# ---------------------------------------------------------------------------
#
# The tree induction carries one value per child of a node, so the children's
# bounds are consumed in the order the classes reach them. The class list of a
# node is `groups_build`, which is ordered by the first word of each class.
# A class's feedback looks its child up; after earlier classes are consumed,
# their children are gone from the list. `CL.del` removes the first child of a
# feedback, `CL.delm` removes one child per listed feedback (last feedback
# first, which is the order the recursion below produces), and
# `CL.lookup_delm_ne` says that removing children of other feedbacks leaves a
# lookup unchanged. `CL.kv_pop` then hands out the looked-up child's value
# together with the value list with that child removed.

# The feedback of the head child, or Nil.
def CL.head_fb(+kids: +List<Tree.Child>) -> +List<Feedback.Color>:
  match kids:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      match c:
        case Tree.Child{f, t}:
          f

# The child list with the first child of feedback `fb` removed.
def CL.del(+fb: +List<Feedback.Color>, +kids: +List<Tree.Child>) -> +List<Tree.Child>:
  match kids:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      match c:
        case Tree.Child{f, t}:
          Feedback.Bool.case(+List<Tree.Child>, Feedback.feedback_eq(fb, f),
            rest, Tree.Child{f, t} <> CL.del(fb, rest))

# Remove the first child of every listed feedback, last feedback first.
def CL.delm(+fbs: +List<+List<Feedback.Color>>, +kids: +List<Tree.Child>) -> +List<Tree.Child>:
  match fbs:
    case Nil{}:
      kids
    case Con{f, rest}:
      CL.del(f, CL.delm(rest, kids))

# Every feedback of the list differs from `fb`.
def CL.fb_ne_all(+fb: +List<Feedback.Color>, +fbs: +List<+List<Feedback.Color>>) -> Bool:
  match fbs:
    case Nil{}:
      True{}
    case Con{f, t}:
      Bool.and(Bool.not(Feedback.feedback_eq(fb, f)), CL.fb_ne_all(fb, t))

# The distinctness of a group list, on its feedbacks.
def CL.fb_ne_all_of_notfb(+fb: +List<Feedback.Color>, +groups: +List<Groups.Group>,
    nf: GD.GD.NotFb(fb, groups)) ->
  {CL.fb_ne_all(fb, KU.KU.group_fbs(groups)) == True{} : Bool}:
  match groups:
    case Nil{}:
      {==}
    case Con{gp, rest}:
      match gp:
        case Groups.Group{f, ws}:
          (hh, ht) = nf
          +hb : {Bool.not(Feedback.feedback_eq(fb, f)) == True{} : Bool} =
            CL.not_of_false(Feedback.feedback_eq(fb, f), hh)
          Logic.Proof.and_intro(Bool.not(Feedback.feedback_eq(fb, f)),
            CL.fb_ne_all(fb, KU.KU.group_fbs(rest)), hb,
            CL.fb_ne_all_of_notfb(fb, rest, ht))

# One step of the deletion/lookup lemma.
def CL.lookup_del_b(+fb: +List<Feedback.Color>, +f: +List<Feedback.Color>,
    +f0: +List<Feedback.Color>, +t0: Tree.Tree, +rest: +List<Tree.Child>,
    b0: Bool, +eb0: {b0 == Feedback.feedback_eq(f, f0) : Bool},
    +h: {Feedback.feedback_eq(fb, f) == False{} : Bool},
    ih: {Tree.lookup(fb, CL.del(f, rest)) == Tree.lookup(fb, rest) : Maybe<Tree.Tree>}) ->
  {Tree.lookup(fb, CL.del(f, Tree.Child{f0, t0} <> rest))
   == Tree.lookup(fb, Tree.Child{f0, t0} <> rest) : Maybe<Tree.Tree>}:
  match b0:
    case True{}:
      +etrue : {Feedback.feedback_eq(f, f0) == True{} : Bool} =
        Equal.sym(Bool, b0, Feedback.feedback_eq(f, f0), eb0)
      +ef : {f == f0 : +List<Feedback.Color>} =
        FbProof.FbPrf.feedback_eq_true(f, f0, etrue)
      +ec : {Feedback.feedback_eq(fb, f0) == Feedback.feedback_eq(fb, f) : Bool} =
        Equal.cong(+List<Feedback.Color>, Bool, z => Feedback.feedback_eq(fb, z),
          f0, f, Equal.sym(+List<Feedback.Color>, f, f0, ef))
      +ef0 : {Feedback.feedback_eq(fb, f0) == False{} : Bool} =
        Equal.trans(Bool, Feedback.feedback_eq(fb, f0), Feedback.feedback_eq(fb, f),
          False{}, ec, h)
      +ed : {CL.del(f, Tree.Child{f0, t0} <> rest) == rest : +List<Tree.Child>} =
        Equal.cong(Bool, +List<Tree.Child>,
          z => Feedback.Bool.case(+List<Tree.Child>, z, rest,
            Tree.Child{f0, t0} <> CL.del(f, rest)),
          Feedback.feedback_eq(f, f0), True{}, etrue)
      +el : {Tree.lookup(fb, CL.del(f, Tree.Child{f0, t0} <> rest))
             == Tree.lookup(fb, rest) : Maybe<Tree.Tree>} =
        Equal.cong((+List<Tree.Child>), (Maybe<Tree.Tree>), z => Tree.lookup(fb, z),
          CL.del(f, Tree.Child{f0, t0} <> rest), rest, ed)
      +er : {Tree.lookup(fb, Tree.Child{f0, t0} <> rest)
             == Tree.lookup(fb, rest) : Maybe<Tree.Tree>} =
        Equal.cong(Bool, (Maybe<Tree.Tree>),
          z => Feedback.Bool.case(Maybe<Tree.Tree>, z, Some{t0},
            Tree.lookup(fb, rest)),
          Feedback.feedback_eq(fb, f0), False{}, ef0)
      Equal.trans((Maybe<Tree.Tree>),
        Tree.lookup(fb, CL.del(f, Tree.Child{f0, t0} <> rest)),
        Tree.lookup(fb, rest), Tree.lookup(fb, Tree.Child{f0, t0} <> rest),
        el, Equal.sym((Maybe<Tree.Tree>), Tree.lookup(fb, Tree.Child{f0, t0} <> rest),
          Tree.lookup(fb, rest), er))
    case False{}:
      +efalse : {Feedback.feedback_eq(f, f0) == False{} : Bool} =
        Equal.sym(Bool, b0, Feedback.feedback_eq(f, f0), eb0)
      +ed : {CL.del(f, Tree.Child{f0, t0} <> rest)
             == Tree.Child{f0, t0} <> CL.del(f, rest) : +List<Tree.Child>} =
        Equal.cong(Bool, +List<Tree.Child>,
          z => Feedback.Bool.case(+List<Tree.Child>, z, rest,
            Tree.Child{f0, t0} <> CL.del(f, rest)),
          Feedback.feedback_eq(f, f0), False{}, efalse)
      +e1 : {Tree.lookup(fb, CL.del(f, Tree.Child{f0, t0} <> rest))
             == Tree.lookup(fb, Tree.Child{f0, t0} <> CL.del(f, rest))
             : Maybe<Tree.Tree>} =
        Equal.cong((+List<Tree.Child>), (Maybe<Tree.Tree>), z => Tree.lookup(fb, z),
          CL.del(f, Tree.Child{f0, t0} <> rest),
          Tree.Child{f0, t0} <> CL.del(f, rest), ed)
      +e2 : {Tree.lookup(fb, Tree.Child{f0, t0} <> CL.del(f, rest))
             == Tree.lookup(fb, Tree.Child{f0, t0} <> rest) : Maybe<Tree.Tree>} =
        Equal.cong((Maybe<Tree.Tree>), (Maybe<Tree.Tree>),
          w => Feedback.Bool.case((Maybe<Tree.Tree>), Feedback.feedback_eq(fb, f0),
            Some{t0}, w),
          Tree.lookup(fb, CL.del(f, rest)), Tree.lookup(fb, rest), ih)
      Equal.trans((Maybe<Tree.Tree>),
        Tree.lookup(fb, CL.del(f, Tree.Child{f0, t0} <> rest)),
        Tree.lookup(fb, Tree.Child{f0, t0} <> CL.del(f, rest)),
        Tree.lookup(fb, Tree.Child{f0, t0} <> rest), e1, e2)

# Deleting a child of a different feedback leaves the lookup unchanged.
def CL.lookup_del_ne(+fb: +List<Feedback.Color>, +f: +List<Feedback.Color>,
    +kids: +List<Tree.Child>,
    +h: {Feedback.feedback_eq(fb, f) == False{} : Bool}) ->
  {Tree.lookup(fb, CL.del(f, kids)) == Tree.lookup(fb, kids) : Maybe<Tree.Tree>}:
  match kids:
    case Nil{}:
      {==}
    case Con{c, rest}:
      match c:
        case Tree.Child{f0, t0}:
          CL.lookup_del_b(fb, f, f0, t0, rest, Feedback.feedback_eq(f, f0), {==}, h,
            CL.lookup_del_ne(fb, f, rest, h))

# Deleting a list of other feedbacks leaves the lookup unchanged.
def CL.lookup_delm_ne(+fb: +List<Feedback.Color>,
    +fbs: +List<+List<Feedback.Color>>, +kids: +List<Tree.Child>,
    +h: {CL.fb_ne_all(fb, fbs) == True{} : Bool}) ->
  {Tree.lookup(fb, CL.delm(fbs, kids)) == Tree.lookup(fb, kids) : Maybe<Tree.Tree>}:
  match fbs:
    case Nil{}:
      {==}
    case Con{f, rest}:
      +hh : {Bool.not(Feedback.feedback_eq(fb, f)) == True{} : Bool} =
        Logic.Proof.and_true_l(Bool.not(Feedback.feedback_eq(fb, f)),
          CL.fb_ne_all(fb, rest), h)
      +ht : {CL.fb_ne_all(fb, rest) == True{} : Bool} =
        Logic.Proof.and_true_r(Bool.not(Feedback.feedback_eq(fb, f)),
          CL.fb_ne_all(fb, rest), h)
      +hn : {Feedback.feedback_eq(fb, f) == False{} : Bool} =
        KU.KU.not_true_eq_false(Feedback.feedback_eq(fb, f), hh)
      +e1 : {Tree.lookup(fb, CL.del(f, CL.delm(rest, kids)))
             == Tree.lookup(fb, CL.delm(rest, kids)) : Maybe<Tree.Tree>} =
        CL.lookup_del_ne(fb, f, CL.delm(rest, kids), hn)
      Equal.trans((Maybe<Tree.Tree>),
        Tree.lookup(fb, CL.del(f, CL.delm(rest, kids))),
        Tree.lookup(fb, CL.delm(rest, kids)), Tree.lookup(fb, kids), e1,
        CL.lookup_delm_ne(fb, rest, kids, ht))

# The class-bounded value of every child in a list.
def CL.KidVal(+k: Nat, +kids: +List<Tree.Child>) -> Type:
  match kids:
    case Nil{}:
      Unit
    case Con{c, rest}:
      match c:
        case Tree.Child{f, t}:
          CL.FT(k, k, t) & CL.KidVal(k, rest)

# Transport a child-value list along an equality of the child lists.
def CL.kidval_tr(+k: Nat, +k1: +List<Tree.Child>, +k2: +List<Tree.Child>,
    +e: {k1 == k2 : +List<Tree.Child>}, kv: CL.KidVal(k, k1)) -> CL.KidVal(k, k2):
  %e : CL.KidVal(k, _)
  kv

# The found child's fact, from the head of the list.
def CL.kv_head(+k: Nat, +fb: +List<Feedback.Color>, +f: +List<Feedback.Color>,
    +t: Tree.Tree, +rest: +List<Tree.Child>,
    +etrue: {Feedback.feedback_eq(fb, f) == True{} : Bool},
    kh: CL.FT(k, k, t), kt: CL.KidVal(k, rest),
    -R: Type,
    kk: @+T: Tree.Tree -> @+e: {Tree.lookup(fb, Tree.Child{f, t} <> rest)
                               == Some{T} : Maybe<Tree.Tree>}
        -> CL.FT(k, k, T)
        -> CL.KidVal(k, CL.del(fb, Tree.Child{f, t} <> rest)) -> R) -> R:
  +elk : {Tree.lookup(fb, Tree.Child{f, t} <> rest) == Some{t}
          : Maybe<Tree.Tree>} =
    Equal.cong(Bool, (Maybe<Tree.Tree>),
      z => Feedback.Bool.case((Maybe<Tree.Tree>), z, Some{t},
        Tree.lookup(fb, rest)),
      Feedback.feedback_eq(fb, f), True{}, etrue)
  +ed : {CL.del(fb, Tree.Child{f, t} <> rest) == rest : +List<Tree.Child>} =
    Equal.cong(Bool, (+List<Tree.Child>),
      z => Feedback.Bool.case((+List<Tree.Child>), z, rest,
        Tree.Child{f, t} <> CL.del(fb, rest)),
      Feedback.feedback_eq(fb, f), True{}, etrue)
  kk(t, elk, kh,
    CL.kidval_tr(k, rest, CL.del(fb, Tree.Child{f, t} <> rest),
      Equal.sym(+List<Tree.Child>, CL.del(fb, Tree.Child{f, t} <> rest), rest, ed),
      kt))

# One level of the pop: the head test decides between the head and the tail.
def CL.kv_b(+k: Nat, +rest: +List<Tree.Child>, +fb: +List<Feedback.Color>,
    +f: +List<Feedback.Color>, +t: Tree.Tree, b: Bool,
    +eb: {b == Feedback.feedback_eq(fb, f) : Bool},
    kv: CL.KidVal(k, Tree.Child{f, t} <> rest),
    +ok: {Maybe.is_some(&1, Tree.Tree,
            Tree.lookup(fb, Tree.Child{f, t} <> rest)) == True{} : Bool},
    -R: Type,
    kk: @+T: Tree.Tree -> @+e: {Tree.lookup(fb, Tree.Child{f, t} <> rest)
                               == Some{T} : Maybe<Tree.Tree>}
        -> CL.FT(k, k, T)
        -> CL.KidVal(k, CL.del(fb, Tree.Child{f, t} <> rest)) -> R) -> R:
  match rest:
    case Nil{}:
      match b:
        case True{}:
          (kh, kt) = kv
          +etrue : {Feedback.feedback_eq(fb, f) == True{} : Bool} =
            Equal.sym(Bool, b, Feedback.feedback_eq(fb, f), eb)
          CL.kv_head(k, fb, f, t, Nil{}, etrue, kh, kt, R, kk)
        case False{}:
          +efalse : {Feedback.feedback_eq(fb, f) == False{} : Bool} =
            Equal.sym(Bool, b, Feedback.feedback_eq(fb, f), eb)
          +einv : {Tree.lookup(fb, Tree.Child{f, t} <> Nil{})
                   == Tree.lookup(fb, Nil{}) : Maybe<Tree.Tree>} =
            Equal.cong(Bool, (Maybe<Tree.Tree>),
              z => Feedback.Bool.case((Maybe<Tree.Tree>), z, Some{t},
                Tree.lookup(fb, Nil{})),
              Feedback.feedback_eq(fb, f), False{}, efalse)
          +e0 : {Maybe.is_some(&1, Tree.Tree,
                   Tree.lookup(fb, Tree.Child{f, t} <> Nil{}))
                 == False{} : Bool} =
            Equal.trans(Bool,
              Maybe.is_some(&1, Tree.Tree, Tree.lookup(fb, Tree.Child{f, t} <> Nil{})),
              Maybe.is_some(&1, Tree.Tree, None{}), False{},
              Equal.cong((Maybe<Tree.Tree>), Bool,
                z => Maybe.is_some(&1, Tree.Tree, z),
                Tree.lookup(fb, Tree.Child{f, t} <> Nil{}), None{}, einv),
              {==})
          Empty.absurd(R,
            Logic.Proof.false_ne_true(
              Equal.trans(Bool, False{},
                Maybe.is_some(&1, Tree.Tree,
                  Tree.lookup(fb, Tree.Child{f, t} <> Nil{})), True{},
                Equal.sym(Bool, Maybe.is_some(&1, Tree.Tree,
                    Tree.lookup(fb, Tree.Child{f, t} <> Nil{})), False{}, e0),
                ok)))
    case Con{c2, rest2}:
      match c2:
        case Tree.Child{f2, t2}:
          match b:
            case True{}:
              (kh, kt) = kv
              +etrue : {Feedback.feedback_eq(fb, f) == True{} : Bool} =
                Equal.sym(Bool, b, Feedback.feedback_eq(fb, f), eb)
              CL.kv_head(k, fb, f, t, Tree.Child{f2, t2} <> rest2, etrue, kh, kt, R, kk)
            case False{}:
              (kh, kt) = kv
              +efalse : {Feedback.feedback_eq(fb, f) == False{} : Bool} =
                Equal.sym(Bool, b, Feedback.feedback_eq(fb, f), eb)
              +einv : {Tree.lookup(fb, Tree.Child{f, t} <> (Tree.Child{f2, t2} <> rest2))
                       == Tree.lookup(fb, Tree.Child{f2, t2} <> rest2)
                       : Maybe<Tree.Tree>} =
                Equal.cong(Bool, (Maybe<Tree.Tree>),
                  z => Feedback.Bool.case((Maybe<Tree.Tree>), z, Some{t},
                    Tree.lookup(fb, Tree.Child{f2, t2} <> rest2)),
                  Feedback.feedback_eq(fb, f), False{}, efalse)
              +ok2 : {Maybe.is_some(&1, Tree.Tree,
                        Tree.lookup(fb, Tree.Child{f2, t2} <> rest2)) == True{} : Bool} =
                Equal.trans(Bool,
                  Maybe.is_some(&1, Tree.Tree, Tree.lookup(fb, Tree.Child{f2, t2} <> rest2)),
                  Maybe.is_some(&1, Tree.Tree,
                    Tree.lookup(fb, Tree.Child{f, t} <> (Tree.Child{f2, t2} <> rest2))),
                  True{},
                  Equal.sym(Bool,
                    Maybe.is_some(&1, Tree.Tree,
                      Tree.lookup(fb, Tree.Child{f, t} <> (Tree.Child{f2, t2} <> rest2))),
                    Maybe.is_some(&1, Tree.Tree,
                      Tree.lookup(fb, Tree.Child{f2, t2} <> rest2)),
                    Equal.cong((Maybe<Tree.Tree>), Bool,
                      z => Maybe.is_some(&1, Tree.Tree, z),
                      Tree.lookup(fb, Tree.Child{f, t} <> (Tree.Child{f2, t2} <> rest2)),
                      Tree.lookup(fb, Tree.Child{f2, t2} <> rest2), einv)),
                  ok)
              +ed : {CL.del(fb, Tree.Child{f, t} <> (Tree.Child{f2, t2} <> rest2))
                     == Tree.Child{f, t}
                        <> CL.del(fb, Tree.Child{f2, t2} <> rest2)
                     : +List<Tree.Child>} =
                Equal.cong(Bool, (+List<Tree.Child>),
                  z => Feedback.Bool.case((+List<Tree.Child>), z,
                    Tree.Child{f2, t2} <> rest2,
                    Tree.Child{f, t} <> CL.del(fb, Tree.Child{f2, t2} <> rest2)),
                  Feedback.feedback_eq(fb, f), False{}, efalse)
              CL.kv_b(k, rest2, fb, f2, t2, Feedback.feedback_eq(fb, f2), {==},
                kt, ok2, R,
                T => e => ft => kvr =>
                  +ek : {Tree.lookup(fb, Tree.Child{f, t} <> (Tree.Child{f2, t2} <> rest2))
                         == Some{T} : Maybe<Tree.Tree>} =
                    Equal.trans((Maybe<Tree.Tree>),
                      Tree.lookup(fb, Tree.Child{f, t} <> (Tree.Child{f2, t2} <> rest2)),
                      Tree.lookup(fb, Tree.Child{f2, t2} <> rest2), Some{T}, einv, e)
                  kk(T, ek, ft,
                    CL.kidval_tr(k,
                      Tree.Child{f, t} <> CL.del(fb, Tree.Child{f2, t2} <> rest2),
                      CL.del(fb, Tree.Child{f, t} <> (Tree.Child{f2, t2} <> rest2)),
                      Equal.sym(+List<Tree.Child>,
                        CL.del(fb, Tree.Child{f, t} <> (Tree.Child{f2, t2} <> rest2)),
                        Tree.Child{f, t} <> CL.del(fb, Tree.Child{f2, t2} <> rest2), ed),
                      (kh, kvr))))

# The child's bound, popping the first child with its feedback.
def CL.kv_pop(+k: Nat, +fb: +List<Feedback.Color>, +kids: +List<Tree.Child>,
    kv: CL.KidVal(k, kids),
    +ok: {Maybe.is_some(&1, Tree.Tree, Tree.lookup(fb, kids)) == True{} : Bool},
    -R: Type,
    kk: @+T: Tree.Tree -> @+e: {Tree.lookup(fb, kids) == Some{T} : Maybe<Tree.Tree>}
        -> CL.FT(k, k, T) -> CL.KidVal(k, CL.del(fb, kids)) -> R) -> R:
  match kids:
    case Nil{}:
      Empty.absurd(R, Logic.Proof.false_ne_true(ok))
    case Con{c, rest}:
      match c:
        case Tree.Child{f, t}:
          CL.kv_b(k, rest, fb, f, t, Feedback.feedback_eq(fb, f), {==}, kv, ok, R, kk)

# ---------------------------------------------------------------------------
# The class minima sum to at most the children's cost
# ---------------------------------------------------------------------------
#
# The per-child bound of `CL.KidVal` is applied once per class of the node's
# guess, in the class order of `groups_build`. The classes are processed from
# the last one backwards, so the children of the later classes are already
# removed when a class looks its child up; `CL.Distinct` says the feedbacks
# differ, which is what `CL.lookup_delm_ne` needs. Each class's minimum is the
# model value of its size, and the values add up to `CL.msum`, which is below
# the children's cost `GC.Total`.

# Transport a validity proof along an equality of trees.
def CL.valid_transport(+t1: Tree.Tree, +t2: Tree.Tree, +G: +List<+List<Nat>>,
    +S: +List<+List<Nat>>, +e: {t1 == t2 : Tree.Tree},
    v: Tree.Valid(t1, G, S)) -> Tree.Valid(t2, G, S):
  %e : Tree.Valid(_, G, S)
  v

# The class step's facts, once the child and the tail's sum are known.
def CL.gsum_cons_do(+k: Nat, +G: +List<+List<Nat>>, +g: +List<Nat>,
    +S: +List<+List<Nat>>, +kids: +List<Tree.Child>, +fb: +List<Feedback.Color>,
    +ws: +List<+List<Nat>>, +rest: +List<Groups.Group>,
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, k) == True{} : Bool},
    sq: CoverList.Cover.Subseq(ws, S),
    +hgsub: {CL.GSub(Groups.Group{fb, ws} <> rest, S) == True{} : Bool},
    nf: GD.GD.NotFb(fb, rest),
    kvrest: CL.KidVal(k, CL.delm(KU.KU.group_fbs(rest), kids)),
    +hrest: {Nat.is_le(CL.msum(k, CBS.CB.sizes(rest)),
               GC.GC.Total(kids, rest)) == True{} : Bool},
    kid: CoverOracle.Cover.GroupKid(G, kids, Groups.Group{fb, ws})) ->
  ({Nat.is_le(CL.msum(k, CBS.CB.sizes(Groups.Group{fb, ws} <> rest)),
                       GC.GC.Total(kids, Groups.Group{fb, ws} <> rest)) == True{} : Bool}
   & CL.KidVal(k, CL.delm(KU.KU.group_fbs(Groups.Group{fb, ws} <> rest), kids))):
  match kid:
    case Tuple{+T, kp}:
      (+e_lk, valid) = kp
      +hw : {KU.KU.word_subset(ws, S) == True{} : Bool} =
        CL.gsub_head(fb, ws, rest, S, hgsub)
      +hne : {CL.fb_ne_all(fb, KU.KU.group_fbs(rest)) == True{} : Bool} =
        CL.fb_ne_all_of_notfb(fb, rest, nf)
      +einv : {Tree.lookup(fb, CL.delm(KU.KU.group_fbs(rest), kids))
               == Tree.lookup(fb, kids) : Maybe<Tree.Tree>} =
        CL.lookup_delm_ne(fb, KU.KU.group_fbs(rest), kids, hne)
      +e_lkred : {Tree.lookup(fb, CL.delm(KU.KU.group_fbs(rest), kids))
                  == Some{T} : Maybe<Tree.Tree>} =
        Equal.trans((Maybe<Tree.Tree>),
          Tree.lookup(fb, CL.delm(KU.KU.group_fbs(rest), kids)),
          Tree.lookup(fb, kids), Some{T}, einv, e_lk)
      +okd : {Maybe.is_some(&1, Tree.Tree,
                Tree.lookup(fb, CL.delm(KU.KU.group_fbs(rest), kids)))
              == True{} : Bool} =
        Equal.trans(Bool,
          Maybe.is_some(&1, Tree.Tree,
            Tree.lookup(fb, CL.delm(KU.KU.group_fbs(rest), kids))),
          Maybe.is_some(&1, Tree.Tree, Some{T}), True{},
          Equal.cong((Maybe<Tree.Tree>), Bool,
            z => Maybe.is_some(&1, Tree.Tree, z),
            Tree.lookup(fb, CL.delm(KU.KU.group_fbs(rest), kids)),
            Some{T}, e_lkred),
          {==})
      CL.kv_pop(k, fb, CL.delm(KU.KU.group_fbs(rest), kids), kvrest, okd,
        ({Nat.is_le(CL.msum(k, CBS.CB.sizes(Groups.Group{fb, ws} <> rest)),
                             GC.GC.Total(kids, Groups.Group{fb, ws} <> rest)) == True{} : Bool}
         & CL.KidVal(k, CL.delm(KU.KU.group_fbs(Groups.Group{fb, ws} <> rest), kids))),
        T2 => e2 => ft => kvnew =>
          +eTT : {T2 == T : Tree.Tree} =
            KidsProof.KidsProof.some_inj(T2, T,
              Equal.trans((Maybe<Tree.Tree>), Some{T2},
                Tree.lookup(fb, CL.delm(KU.KU.group_fbs(rest), kids)), Some{T},
                Equal.sym((Maybe<Tree.Tree>), Tree.lookup(fb, CL.delm(KU.KU.group_fbs(rest), kids)),
                  Some{T2}, e2), e_lkred))
          +hS5ws : {KU.KU.all_len5(ws) == True{} : Bool} =
            CL.all_len5_subset(ws, S, hw, hS5)
          +ndws : {Nat.is_le(Twice.LB.maxMult(ws), 1n) == True{} : Bool} =
            CL.nodup_subseq(ws, S, sq, nd)
          +gbws : {CL.gb(G, ws, k) == True{} : Bool} =
            CL.gb_subset(G, S, ws, k, hw, hbk)
          +eft : {Nat.is_le(CL.fmin(Groups.len_words(ws), k, k),
                    Tree.cost(T2, ws)) == True{} : Bool} =
            ft(G, ws, hS5ws, ndws, gbws, gbws,
              CL.valid_transport(T, T2, G, ws, Equal.sym(Tree.Tree, T2, T, eTT), valid))
          +egc : {GC.GC.GroupCost(kids, Groups.Group{fb, ws})
                  == Tree.cost(T, ws) : Nat} =
            Equal.cong((Maybe<Tree.Tree>), Nat,
              m => GC.GC.group_cost_of(kids, ws, m),
              Tree.lookup(fb, kids), Some{T}, e_lk)
          +ecost : {Tree.cost(T2, ws) == GC.GC.GroupCost(kids, Groups.Group{fb, ws}) : Nat} =
            Equal.trans(Nat, Tree.cost(T2, ws), Tree.cost(T, ws),
              GC.GC.GroupCost(kids, Groups.Group{fb, ws}),
              Equal.cong(Tree.Tree, Nat, z => Tree.cost(z, ws), T2, T, eTT),
              Equal.sym(Nat, GC.GC.GroupCost(kids, Groups.Group{fb, ws}),
                Tree.cost(T, ws), egc))
          +hfact : {Nat.is_le(CL.fmin(Groups.len_words(ws), k, k),
                      GC.GC.GroupCost(kids, Groups.Group{fb, ws})) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(CL.fmin(Groups.len_words(ws), k, k),
              Tree.cost(T2, ws), GC.GC.GroupCost(kids, Groups.Group{fb, ws}),
              ecost, eft)
          (CB.CB.is_le_add(CL.fmin(Groups.len_words(ws), k, k),
             GC.GC.GroupCost(kids, Groups.Group{fb, ws}),
             CL.msum(k, CBS.CB.sizes(rest)), GC.GC.Total(kids, rest),
             hfact, hrest),
           kvnew))

# The class step after the tail's sum bound is available.
def CL.gsum_cons(+k: Nat, +G: +List<+List<Nat>>, +g: +List<Nat>,
    +S: +List<+List<Nat>>, +kids: +List<Tree.Child>, +fb: +List<Feedback.Color>,
    +ws: +List<+List<Nat>>, +rest: +List<Groups.Group>,
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, k) == True{} : Bool},
    kid: CoverOracle.Cover.GroupKid(G, kids, Groups.Group{fb, ws}),
    sq: CoverList.Cover.Subseq(ws, S),
    +hgsub: {CL.GSub(Groups.Group{fb, ws} <> rest, S) == True{} : Bool},
    nf: GD.GD.NotFb(fb, rest),
    p: ({Nat.is_le(CL.msum(k, CBS.CB.sizes(rest)),
               GC.GC.Total(kids, rest)) == True{} : Bool}
        & CL.KidVal(k, CL.delm(KU.KU.group_fbs(rest), kids)))) ->
  ({Nat.is_le(CL.msum(k, CBS.CB.sizes(Groups.Group{fb, ws} <> rest)),
                       GC.GC.Total(kids, Groups.Group{fb, ws} <> rest)) == True{} : Bool}
   & CL.KidVal(k, CL.delm(KU.KU.group_fbs(Groups.Group{fb, ws} <> rest), kids))):
  match p:
    case Tuple{hrest, kvrest}:
      CL.gsum_cons_do(k, G, g, S, kids, fb, ws, rest, hS5, nd, hbk, sq, hgsub, nf,
        kvrest, hrest, kid)

# The sum of the class minima is below the children's cost contribution.
def CL.gsum_go(+k: Nat, +G: +List<+List<Nat>>, +g: +List<Nat>,
    +S: +List<+List<Nat>>, +kids: +List<Tree.Child>, +groups: +List<Groups.Group>,
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, k) == True{} : Bool},
    +hgsub: {CL.GSub(groups, S) == True{} : Bool},
    kv: CL.KidVal(k, kids),
    gk: CoverOracle.Cover.GroupKids(G, kids, groups),
    asq: CoverGroups.Cover.AllSubseq(groups, S),
    dist: GD.GD.Distinct(groups)) ->
  ({Nat.is_le(CL.msum(k, CBS.CB.sizes(groups)),
                       GC.GC.Total(kids, groups)) == True{} : Bool}
   & CL.KidVal(k, CL.delm(KU.KU.group_fbs(groups), kids))):
  match groups:
    case Nil{}:
      ({==}, kv)
    case Con{gp, rest}:
      match gp:
        case Groups.Group{fb, ws}:
          (kid, gkrest) = gk
          (sq, sqrest) = asq
          (nf, distrest) = dist
          +hgh : {CL.GSub(Groups.Group{fb, ws} <> rest, S) == True{} : Bool} =
            hgsub
          +hgt : {CL.GSub(rest, S) == True{} : Bool} =
            CL.gsub_tail(fb, ws, rest, S, hgsub)
          CL.gsum_cons(k, G, g, S, kids, fb, ws, rest, hS5, nd, hbk,
            kid, sq, hgh, nf,
            CL.gsum_go(k, G, g, S, kids, rest, hS5, nd, hbk,
              hgt, kv, gkrest, sqrest, distrest))

# ---------------------------------------------------------------------------
# The node step and the tree induction
# ---------------------------------------------------------------------------
#
# The node case uses the sum bound of `CL.gsum_go` and hands the model's node
# entry `CL.node_gl` the per-class sum instead of the per-class facts. The
# induction itself is carried by `CL.kid_all`, which builds one value per child
# by structural recursion on the child list; `CL.fmin_lb` is then the node case
# on the values of the node's children.

# `Bool.or` is a case on its first argument.
def CL.or_case(+b: Bool, +m: Bool) ->
  {Bool.or(b, m) == Feedback.Bool.case(Bool, b, True{}, m) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# The tree's word membership agrees with the class-count membership.
def CL.mem_word_tree_ku(+w: +List<Nat>, +S: +List<+List<Nat>>) ->
  {Tree.member_word(w, S) == KU.KU.mem_word(w, S) : Bool}:
  match S:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +ih : {Tree.member_word(w, t) == KU.KU.mem_word(w, t) : Bool} =
        CL.mem_word_tree_ku(w, t)
      Equal.trans(Bool,
        Feedback.Bool.case(Bool, Feedback.word_eq(w, h), True{}, Tree.member_word(w, t)),
        Bool.or(Feedback.word_eq(w, h), Tree.member_word(w, t)),
        KU.KU.mem_word(w, h <> t),
        Equal.sym(Bool, Bool.or(Feedback.word_eq(w, h), Tree.member_word(w, t)),
          Feedback.Bool.case(Bool, Feedback.word_eq(w, h), True{}, Tree.member_word(w, t)),
          CL.or_case(Feedback.word_eq(w, h), Tree.member_word(w, t))),
        Equal.cong(Bool, Bool, z => Bool.or(Feedback.word_eq(w, h), z),
          Tree.member_word(w, t), KU.KU.mem_word(w, t), ih))

def CL.node_finish(+k: Nat, +kr: Nat, +g: +List<Nat>, +kids: +List<Tree.Child>,
    +G: +List<+List<Nat>>, +S: +List<+List<Nat>>,
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, k) == True{} : Bool},
    +hbkr: {CL.gb(G, S, kr) == True{} : Bool},
    p: ({Nat.is_le(CL.msum(k, CBS.CB.sizes(Groups.groups_build(g, S, Nil{}))),
              GC.GC.Total(kids, Groups.groups_build(g, S, Nil{}))) == True{} : Bool}
        & CL.KidVal(k, CL.delm(KU.KU.group_fbs(Groups.groups_build(g, S, Nil{})), kids))),
    v: Tree.Valid(Tree.Node{g, kids}, G, S),
    +hmg: {KU.KU.mem_word(g, G) == True{} : Bool}) ->
  {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), kr, k),
             Tree.cost(Tree.Node{g, kids}, S)) == True{} : Bool}:
  match p:
    case Tuple{hms, kvrest}:
      CL.node_gl(k, kr, g, kids, Groups.groups_build(g, S, Nil{}),
        CBS.CB.sizes(Groups.groups_build(g, S, Nil{})), G, S, {==}, {==},
        hms, hS5, nd, hbk, hbkr, v, hmg, KU.KU.mem_word(g, S), {==})

def CL.node_case_v(+k: Nat, +kr: Nat, +g: +List<Nat>, +kids: +List<Tree.Child>,
    kv: CL.KidVal(k, kids), +G: +List<+List<Nat>>, +S: +List<+List<Nat>>,
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, k) == True{} : Bool},
    +hbkr: {CL.gb(G, S, kr) == True{} : Bool},
    v: Tree.Valid(Tree.Node{g, kids}, G, S)) ->
  {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), kr, k),
             Tree.cost(Tree.Node{g, kids}, S)) == True{} : Bool}:
  match v:
    case Tuple{ti, ad}:
      match ti:
        case Tuple{hmg, kidin}:
          +kb : {CK.Cover.kids_in_b(kids, G) == True{} : Bool} =
            CK.Cover.kids_in_to_b(kids, G, kidin)
          +hmgku : {KU.KU.mem_word(g, G) == True{} : Bool} =
            Equal.trans(Bool, KU.KU.mem_word(g, G), Tree.member_word(g, G), True{},
              Equal.sym(Bool, Tree.member_word(g, G), KU.KU.mem_word(g, G),
                CL.mem_word_tree_ku(g, G)),
              hmg)
          +hmgt : {Tree.member_word(g, G) == True{} : Bool} =
            Equal.trans(Bool, Tree.member_word(g, G), KU.KU.mem_word(g, G), True{},
              CL.mem_word_tree_ku(g, G), hmgku)
          Cover.Cover.depths_agd(
            {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), kr, k),
                       Tree.cost(Tree.Node{g, kids}, S)) == True{} : Bool},
            g, kids, S, Nil{}, ad, Unit{},
            agd => d2 =>
              +neok : {CK.Cover.all_ne(Groups.groups_build(g, S, Nil{})) == True{} : Bool} =
                CK.Cover.groups_build_ne(g, S, Nil{}, {==})
              CK.Cover.groupkids_from(
                {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), kr, k),
                           Tree.cost(Tree.Node{g, kids}, S)) == True{} : Bool},
                G, g, kids, Groups.groups_build(g, S, Nil{}), kb, neok, agd,
                gk =>
                  CL.node_finish(k, kr, g, kids, G, S, hS5, nd, hbk, hbkr,
                    CL.gsum_go(k, G, g, S, kids, Groups.groups_build(g, S, Nil{}),
                      hS5, nd, hbk, CL.gsub_groups(g, S), kv, gk,
                      CoverGroups.Cover.all_subseq_nil(g, S),
                      GD.GD.groups_distinct(g, S)),
                    ((hmgt, CK.Cover.kids_in_of_b(kids, G, kb)), d2), hmgku)))

def CL.node_case(+k: Nat, +kr: Nat, +g: +List<Nat>, +kids: +List<Tree.Child>,
    kv: CL.KidVal(k, kids)) -> CL.FT(k, kr, Tree.Node{g, kids}):
  G => S => hS5 => nd => hbk => hbkr => v =>
    CL.node_case_v(k, kr, g, kids, kv, G, S, hS5, nd, hbk, hbkr, v)

def CL.kid_all(+k: Nat, +kids: +List<Tree.Child>) -> CL.KidVal(k, kids):
  match kids:
    case Nil{}:
      Unit{}
    case Con{c, rest}:
      match c:
        case Tree.Child{f, t}:
          match t:
            case Tree.Node{g, ckids}:
              +cs : +List<Tree.Child> = ckids
              (CL.node_case(k, k, g, cs, CL.kid_all(k, cs)),
               CL.kid_all(k, rest))

def CL.fmin_lb(+k: Nat, +kr: Nat, t: Tree.Tree) -> CL.FT(k, kr, t):
  match t:
    case Tree.Node{g, kids}:
      +ks : +List<Tree.Child> = kids
      CL.node_case(k, kr, g, ks, CL.kid_all(k, ks))

# ---------------------------------------------------------------------------
# The model minimum as the fast-path lower bound
# ---------------------------------------------------------------------------
#
# `FG.LB` is the fast path's one obligation: no valid tree costs less than the
# value the search found. `CL.fmin_glue` is that statement with the model
# minimum as the value. `CL.cap_lookup_lb` is the value the engine actually
# reads: the capacity cell holds `B.capacity_bound(n, k)`, which the engine
# claims is a lower bound; `CL.cap_lb` proves
# `B.capacity_bound(n, k) <= CL.fmin(n, k, k)` for two or more classes.

def CL.fmin_glue(+k: Nat, +G: +List<+List<Nat>>, +S: +List<+List<Nat>>,
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, k) == True{} : Bool}) ->
  FG.FG.LB(G, S, CL.fmin(List.length(&2, +List<Nat>, S), k, k)):
  +T2 => v2 =>
    CL.fmin_lb(k, k, T2)(G, S, hS5, nd, hbk, hbk, v2)

# ---------------------------------------------------------------------------
# The engine's forest bound against the level sum
# ---------------------------------------------------------------------------
#
# `B.forest_bound(m, 1, k)` counts one per candidate at the root and, at every
# later level, one per candidate the level cannot hold. With `a1 = 0` the
# forest estimate adds `(m - k^d)+` at level `d`: the engine's bound is below
# `2m + sum over d of (m - k^d)+`, which is the quantity the class model's
# induction consumes. This section proves that upper bound.

# The truncated level sum `sum_{i=1}^{fuel} (m - j * pow * k^(i-1))+`.
def CL.asum(+k: Nat, +m: Nat, +j: Nat, +fuel: Nat, +pow: Nat) -> Nat:
  match fuel:
    case 0n:
      0n
    case 1n+f:
      Nat.add(Nat.sub(m, Nat.mul(j, pow)),
              CL.asum(k, m, j, f, Nat.mul(pow, k)))

# `A(k, m) = sum_{i=1}^{m+24} (m - k^i)+`, the level sum from level one.
def CL.A(+k: Nat, +m: Nat) -> Nat:
  CL.asum(k, m, 1n, Nat.add(m, 24n), k)

def CL.asum_nonneg(+k: Nat, +m: Nat, +j: Nat, +fuel: Nat, +pow: Nat) ->
  {Nat.is_le(0n, CL.asum(k, m, j, fuel, pow)) == True{} : Bool}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      NatProof.Nat.is_le_zero_l(
        Nat.add(Nat.sub(m, Nat.mul(j, pow)),
                CL.asum(k, m, j, f, Nat.mul(pow, k))))

# One more level never lowers the sum.
def CL.asum_le_succ(+k: Nat, +m: Nat, +j: Nat, +fuel: Nat, +pow: Nat) ->
  {Nat.is_le(CL.asum(k, m, j, fuel, pow),
             CL.asum(k, m, j, Nat.add(1n, fuel), pow)) == True{} : Bool}:
  match fuel:
    case 0n:
      NatProof.Nat.is_le_zero_l(
        CL.asum(k, m, j, Nat.add(1n, 0n), pow))
    case 1n+f:
      +pw : Nat = Nat.mul(pow, k)
      +head : Nat = Nat.sub(m, Nat.mul(j, pow))
      +ih : {Nat.is_le(CL.asum(k, m, j, f, pw),
                       CL.asum(k, m, j, Nat.add(1n, f), pw)) == True{} : Bool} =
        CL.asum_le_succ(k, m, j, f, pw)
      NatProof.Nat.is_le_eq_r(
        Nat.add(head, CL.asum(k, m, j, f, pw)),
        Nat.add(head, CL.asum(k, m, j, Nat.add(1n, f), pw)),
        Nat.add(head, CL.asum(k, m, j, Nat.add(1n, f), pw)),
        {==},
        NatProof.Nat.is_le_add_l(CL.asum(k, m, j, f, pw),
          CL.asum(k, m, j, Nat.add(1n, f), pw), head, ih))

# Extra levels can be padded on the left of the fuel.
def CL.asum_le_add(+k: Nat, +m: Nat, +j: Nat, +extra: Nat, +fuel: Nat,
    +pow: Nat) ->
  {Nat.is_le(CL.asum(k, m, j, fuel, pow),
             CL.asum(k, m, j, Nat.add(extra, fuel), pow)) == True{} : Bool}:
  match extra:
    case 0n:
      NatProof.Nat.is_le_refl(CL.asum(k, m, j, fuel, pow))
    case 1n+e:
      +h1 : {Nat.is_le(CL.asum(k, m, j, fuel, pow),
                       CL.asum(k, m, j, Nat.add(e, fuel), pow)) == True{} : Bool} =
        CL.asum_le_add(k, m, j, e, fuel, pow)
      +h2 : {Nat.is_le(CL.asum(k, m, j, Nat.add(e, fuel), pow),
                       CL.asum(k, m, j, Nat.add(Nat.add(1n, e), fuel), pow))
             == True{} : Bool} =
        CL.asum_le_succ(k, m, j, Nat.add(e, fuel), pow)
      NatProof.Nat.is_le_trans(CL.asum(k, m, j, fuel, pow),
        CL.asum(k, m, j, Nat.add(e, fuel), pow),
        CL.asum(k, m, j, Nat.add(Nat.add(1n, e), fuel), pow), h1, h2)

# The `a1 = 0` forest run adds at most one level term per step.
def CL.fgg_lvl(+fuel: Nat, +m: Nat, +k: Nat, +pow: Nat, +cost: Nat,
    done: Bool) ->
  {Nat.is_le(B.forest_g_go(fuel, m, 1n, k, 0n, pow, cost, done),
             Nat.add(cost, CL.asum(k, m, 1n, fuel, Nat.mul(pow, k))))
   == True{} : Bool}:
  match fuel:
    case 0n:
      CB.CB.is_le_add_self_r(cost, CL.asum(k, m, 1n, 0n, Nat.mul(pow, k)))
    case 1n+f:
      match done:
        case True{}:
          CB.CB.is_le_add_self_r(cost,
            CL.asum(k, m, 1n, Nat.add(1n, f), Nat.mul(pow, k)))
        case False{}:
          +pw : Nat = Nat.mul(pow, k)
          +hx : Nat = Nat.sub(Nat.mul(1n, pw), Nat.mul(Nat.sub(pow, 1n), 0n))
          +hx2 : Nat = Nat.sub(Nat.mul(1n, Nat.mul(pw, k)),
                               Nat.mul(Nat.sub(pw, 1n), 0n))
          +cost2 : Nat = Nat.add(cost, Nat.sub(m, hx))
          +ih : {Nat.is_le(B.forest_g_go(f, m, 1n, k, 0n, pw, cost2,
                            Nat.is_le(m, hx2)),
                          Nat.add(cost2, CL.asum(k, m, 1n, f, Nat.mul(pw, k))))
                 == True{} : Bool} =
            CL.fgg_lvl(f, m, k, pw, cost2, Nat.is_le(m, hx2))
          +ez1 : {Nat.sub(Nat.mul(1n, pw), Nat.mul(Nat.sub(pow, 1n), 0n))
                  == Nat.sub(Nat.mul(1n, pw), 0n) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.sub(Nat.mul(1n, pw), z),
              Nat.mul(Nat.sub(pow, 1n), 0n), 0n,
              CB.CB.mul_zero(Nat.sub(pow, 1n)))
          +ez2 : {Nat.sub(Nat.mul(1n, pw), 0n) == pw : Nat} =
            Equal.trans(Nat, Nat.sub(Nat.mul(1n, pw), 0n), Nat.mul(1n, pw), pw,
              FT.FT.nat_sub_zero(Nat.mul(1n, pw)), CB.CB.mul_one_l(pw))
          +eH : {Nat.sub(m, hx) == Nat.sub(m, Nat.mul(1n, pw)) : Nat} =
            Equal.trans(Nat, Nat.sub(m, hx),
              Nat.sub(m, Nat.sub(Nat.mul(1n, pw), 0n)),
              Nat.sub(m, Nat.mul(1n, pw)),
              Equal.cong(Nat, Nat, z => Nat.sub(m, z), hx,
                Nat.sub(Nat.mul(1n, pw), 0n), ez1),
              Equal.cong(Nat, Nat, z => Nat.sub(m, z),
                Nat.sub(Nat.mul(1n, pw), 0n), Nat.mul(1n, pw),
                FT.FT.nat_sub_zero(Nat.mul(1n, pw))))
          +eall : {Nat.add(cost2, CL.asum(k, m, 1n, f, Nat.mul(pw, k)))
                   == Nat.add(cost, Nat.add(Nat.sub(m, Nat.mul(1n, pw)),
                        CL.asum(k, m, 1n, f, Nat.mul(pw, k)))) : Nat} =
            Equal.trans(Nat,
              Nat.add(cost2, CL.asum(k, m, 1n, f, Nat.mul(pw, k))),
              Nat.add(cost, Nat.add(Nat.sub(m, hx),
                CL.asum(k, m, 1n, f, Nat.mul(pw, k)))),
              Nat.add(cost, Nat.add(Nat.sub(m, Nat.mul(1n, pw)),
                CL.asum(k, m, 1n, f, Nat.mul(pw, k)))),
              NatProof.NatPrf.add_assoc(cost, Nat.sub(m, hx),
                CL.asum(k, m, 1n, f, Nat.mul(pw, k))),
              Equal.cong(Nat, Nat,
                z => Nat.add(cost, Nat.add(z,
                  CL.asum(k, m, 1n, f, Nat.mul(pw, k)))),
                Nat.sub(m, hx), Nat.sub(m, Nat.mul(1n, pw)), eH))
          NatProof.Nat.is_le_eq_r(
            B.forest_g_go(f, m, 1n, k, 0n, pw, cost2, Nat.is_le(m, hx2)),
            Nat.add(cost2, CL.asum(k, m, 1n, f, Nat.mul(pw, k))),
            Nat.add(cost, CL.asum(k, m, 1n, Nat.add(1n, f), Nat.mul(pow, k))),
            eall, ih)

# The `a1 = 0` forest estimate is below `2m` plus the level sum.
def CL.forest_g_lvl(+m: Nat, +k: Nat) ->
  {Nat.is_le(B.forest_g(m, 1n, k, 0n),
             Nat.add(Nat.mul(2n, m), CL.A(k, m))) == True{} : Bool}:
  +h0 : {Nat.is_le(B.forest_g(m, 1n, k, 0n),
                   Nat.add(Nat.add(m, Nat.sub(m, 0n)),
                     CL.asum(k, m, 1n, 24n, Nat.mul(1n, k)))) == True{} : Bool} =
    CL.fgg_lvl(24n, m, k, 1n, Nat.add(m, Nat.sub(m, 0n)),
      Nat.is_le(m, Nat.mul(1n, k)))
  +ehead : {Nat.add(m, Nat.sub(m, 0n)) == Nat.mul(2n, m) : Nat} =
    Equal.trans(Nat, Nat.add(m, Nat.sub(m, 0n)), Nat.add(m, m),
      Nat.mul(2n, m),
      Equal.cong(Nat, Nat, z => Nat.add(m, z), Nat.sub(m, 0n), m,
        FT.FT.nat_sub_zero(m)),
      Equal.sym(Nat, Nat.mul(2n, m), Nat.add(m, m), KU.KU.two_mul_eq_add(m)))
  +e1 : {Nat.add(Nat.add(m, Nat.sub(m, 0n)),
                CL.asum(k, m, 1n, 24n, Nat.mul(1n, k)))
         == Nat.add(Nat.mul(2n, m), CL.asum(k, m, 1n, 24n, k)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(m, Nat.sub(m, 0n)),
        CL.asum(k, m, 1n, 24n, Nat.mul(1n, k))),
      Nat.add(Nat.mul(2n, m), CL.asum(k, m, 1n, 24n, Nat.mul(1n, k))),
      Nat.add(Nat.mul(2n, m), CL.asum(k, m, 1n, 24n, k)),
      Equal.cong(Nat, Nat, z => Nat.add(z,
          CL.asum(k, m, 1n, 24n, Nat.mul(1n, k))),
        Nat.add(m, Nat.sub(m, 0n)), Nat.mul(2n, m), ehead),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, m), z),
        CL.asum(k, m, 1n, 24n, Nat.mul(1n, k)),
        CL.asum(k, m, 1n, 24n, k),
        Equal.cong(Nat, Nat, z => CL.asum(k, m, 1n, 24n, z),
          Nat.mul(1n, k), k, CB.CB.mul_one_l(k))))
  +h1 : {Nat.is_le(B.forest_g(m, 1n, k, 0n),
                   Nat.add(Nat.mul(2n, m), CL.asum(k, m, 1n, 24n, k)))
         == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(B.forest_g(m, 1n, k, 0n),
      Nat.add(Nat.add(m, Nat.sub(m, 0n)),
        CL.asum(k, m, 1n, 24n, Nat.mul(1n, k))),
      Nat.add(Nat.mul(2n, m), CL.asum(k, m, 1n, 24n, k)), e1, h0)
  +hal : {Nat.is_le(CL.asum(k, m, 1n, 24n, k),
                    CL.asum(k, m, 1n, Nat.add(m, 24n), k)) == True{} : Bool} =
    CL.asum_le_add(k, m, 1n, m, 24n, k)
  NatProof.Nat.is_le_trans(B.forest_g(m, 1n, k, 0n),
    Nat.add(Nat.mul(2n, m), CL.asum(k, m, 1n, 24n, k)),
    Nat.add(Nat.mul(2n, m), CL.asum(k, m, 1n, Nat.add(m, 24n), k)),
    h1,
    NatProof.Nat.is_le_add_l(CL.asum(k, m, 1n, 24n, k),
      CL.asum(k, m, 1n, Nat.add(m, 24n), k), Nat.mul(2n, m), hal))

# ---------------------------------------------------------------------------
# Subtraction and level-sum arithmetic of the class model
# ---------------------------------------------------------------------------
#
# The lower bound of the model is stated with the level sums `CL.asum`: for a
# partition of `t` into `r` classes the table values add up to at least
# `2t - r + sum over d of (t - r*k^d)+`, so the arithmetic below compares the
# level sums of the parts with the level sum of their total. `CL.lev_pt` is the
# per-level inequality `(t + c) - (C + j*C) <= (c - C) + (t - j*C)`; the helpers
# before it are the subtraction facts that inequality needs (`CL.sub_le_a`,
# `CL.le_add_sub`, `CL.sub_add_out`, `CL.sub_cancel_l`). `CL.asum_zero` states
# that a level sum vanishes once its running power passes the total.

# --- a. subtraction helpers ---

def CL.sub_zero(+a: Nat, +b: Nat,
    +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.sub(1n+ap, 0n) == 0n : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      CL.sub_zero(ap, bp, h)

# `a <= b` implies `c * a <= c * b`.
def CL.le_mul_l(+a: Nat, +b: Nat, +c: Nat,
    +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(c, a), Nat.mul(c, b)) == True{} : Bool}:
  match c:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+cp:
      CB.CB.is_le_add(a, b, Nat.mul(cp, a), Nat.mul(cp, b), h,
        CL.le_mul_l(a, b, cp, h))

# `pow <= pow * k` for a positive `k`.
def CL.pow_le_mul(+pow: Nat, +k: Nat,
    +hk: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {Nat.is_le(pow, Nat.mul(pow, k)) == True{} : Bool}:
  match pow:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+p:
      +ih : {Nat.is_le(p, Nat.mul(p, k)) == True{} : Bool} = CL.pow_le_mul(p, k, hk)
      +h1 : {Nat.is_le(Nat.add(1n, p), Nat.add(1n, Nat.mul(p, k))) == True{} : Bool} =
        NatProof.Nat.is_le_add_l(p, Nat.mul(p, k), 1n, ih)
      +h2 : {Nat.is_le(Nat.add(1n, Nat.mul(p, k)),
                       Nat.add(k, Nat.mul(p, k))) == True{} : Bool} =
        NatProof.Nat.is_le_add_r(1n, k, Nat.mul(p, k), hk)
      NatProof.Nat.is_le_trans(Nat.add(1n, p), Nat.add(1n, Nat.mul(p, k)),
        Nat.add(k, Nat.mul(p, k)), h1, h2)

# --- b. the level sums vanish once the running power passes the total ---

def CL.asum_zero(+k: Nat, +t: Nat, +j: Nat, +fuel: Nat, +pow: Nat,
    +h: {Nat.is_le(t, Nat.mul(j, pow)) == True{} : Bool},
    +hj: {Nat.is_le(1n, j) == True{} : Bool},
    +hk: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {CL.asum(k, t, j, fuel, pow) == 0n : Nat}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      +h0 : {Nat.sub(t, Nat.mul(j, pow)) == 0n : Nat} = CL.sub_zero(t, Nat.mul(j, pow), h)
      +hle : {Nat.is_le(Nat.mul(j, pow), Nat.mul(j, Nat.mul(pow, k))) == True{} : Bool} =
        CL.le_mul_l(pow, Nat.mul(pow, k), j,
          CL.pow_le_mul(pow, k, hk))
      +h1 : {Nat.is_le(t, Nat.mul(j, Nat.mul(pow, k))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(t, Nat.mul(j, pow), Nat.mul(j, Nat.mul(pow, k)), h, hle)
      +e1 : {Nat.add(Nat.sub(t, Nat.mul(j, pow)),
                     CL.asum(k, t, j, f, Nat.mul(pow, k)))
             == Nat.add(0n, CL.asum(k, t, j, f, Nat.mul(pow, k))) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(z, CL.asum(k, t, j, f, Nat.mul(pow, k))),
          Nat.sub(t, Nat.mul(j, pow)), 0n, h0)
      +e2 : {Nat.add(0n, CL.asum(k, t, j, f, Nat.mul(pow, k)))
             == CL.asum(k, t, j, f, Nat.mul(pow, k)) : Nat} =
        {==}
      +estep : {CL.asum(k, t, j, 1n+f, pow)
                == CL.asum(k, t, j, f, Nat.mul(pow, k)) : Nat} =
        Equal.trans(Nat, CL.asum(k, t, j, 1n+f, pow),
          Nat.add(Nat.sub(t, Nat.mul(j, pow)), CL.asum(k, t, j, f, Nat.mul(pow, k))),
          CL.asum(k, t, j, f, Nat.mul(pow, k)),
          {==},
          Equal.trans(Nat,
            Nat.add(Nat.sub(t, Nat.mul(j, pow)), CL.asum(k, t, j, f, Nat.mul(pow, k))),
            Nat.add(0n, CL.asum(k, t, j, f, Nat.mul(pow, k))),
            CL.asum(k, t, j, f, Nat.mul(pow, k)), e1, e2))
      Equal.trans(Nat, CL.asum(k, t, j, 1n+f, pow),
        CL.asum(k, t, j, f, Nat.mul(pow, k)), 0n, estep,
        CL.asum_zero(k, t, j, f, Nat.mul(pow, k), h1, hj, hk))

# --- c. subtraction arithmetic of the level sums ---

# `b - y <= b`.
def CL.sub_le_self(+b: Nat, +y: Nat) ->
  {Nat.is_le(Nat.sub(b, y), b) == True{} : Bool}:
  match b y:
    case 0n _:
      NatProof.Nat.is_le_refl(0n)
    case 1n+bp 0n:
      NatProof.Nat.is_le_refl(1n+bp)
    case 1n+bp 1n+yp:
      NatProof.Nat.is_le_trans(Nat.sub(bp, yp), bp, 1n+bp,
        CL.sub_le_self(bp, yp),
        NatProof.Nat.is_le_of_lt(bp, 1n+bp, NatProof.Nat.is_lt_succ_self(bp)))

# `b - y <= b - x` for `x <= y`.
def CL.sub_le_l(+b: Nat, +x: Nat, +y: Nat,
    +h: {Nat.is_le(x, y) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(b, y), Nat.sub(b, x)) == True{} : Bool}:
  match b x y:
    case 0n _ _:
      NatProof.Nat.is_le_refl(0n)
    case 1n+bp 0n _:
      CL.sub_le_self(1n+bp, y)
    case 1n+bp 1n+xp 0n:
      Empty.absurd({Nat.is_le(Nat.sub(1n+bp, 0n), Nat.sub(1n+bp, 1n+xp)) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+bp 1n+xp 1n+yp:
      CL.sub_le_l(bp, xp, yp, h)

# `x + y <= x + (1 + y)`.
def CL.add_le_succ_r(+x: Nat, +y: Nat) ->
  {Nat.is_le(Nat.add(x, y), Nat.add(x, 1n+y)) == True{} : Bool}:
  match x:
    case 0n:
      NatProof.Nat.is_le_of_lt(y, 1n+y, NatProof.Nat.is_lt_succ_self(y))
    case 1n+xp:
      CL.add_le_succ_r(xp, y)

# `b - (c + d) <= b - d`.
def CL.sub_add_r(+b: Nat, +c: Nat, +d: Nat) ->
  {Nat.is_le(Nat.sub(b, Nat.add(c, d)), Nat.sub(b, d)) == True{} : Bool}:
  match c:
    case 0n:
      NatProof.Nat.is_le_refl(Nat.sub(b, d))
    case 1n+cp:
      +ih : {Nat.is_le(Nat.sub(b, Nat.add(cp, d)), Nat.sub(b, d)) == True{} : Bool} =
        CL.sub_add_r(b, cp, d)
      +hm : {Nat.is_le(Nat.sub(b, Nat.add(1n+cp, d)), Nat.sub(b, Nat.add(cp, d)))
             == True{} : Bool} =
        CL.sub_le_l(b, Nat.add(cp, d), Nat.add(1n+cp, d),
          NatProof.Nat.is_le_eq_r(Nat.add(cp, d), Nat.add(cp, 1n+d),
            1n+Nat.add(cp, d), NatProof.NatPrf.add_succ(cp, d),
            CL.add_le_succ_r(cp, d)))
      NatProof.Nat.is_le_trans(Nat.sub(b, Nat.add(1n+cp, d)),
        Nat.sub(b, Nat.add(cp, d)), Nat.sub(b, d), hm, ih)

# `a - 0 = a`.
def CL.sub_zero_r(+a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      {==}

# `x <= x - 0`.
def CL.sub_le_self0(+x: Nat) ->
  {Nat.is_le(x, Nat.sub(x, 0n)) == True{} : Bool}:
  NatProof.Nat.is_le_eq_r(x, x, Nat.sub(x, 0n),
    Equal.sym(Nat, Nat.sub(x, 0n), x, CL.sub_zero_r(x)),
    NatProof.Nat.is_le_refl(x))

# `x - y <= 1 + (x - (1 + y))`.
def CL.sub_le_succ(+x: Nat, +y: Nat) ->
  {Nat.is_le(Nat.sub(x, y), Nat.add(1n, Nat.sub(x, 1n+y))) == True{} : Bool}:
  match x y:
    case 0n _:
      NatProof.Nat.is_le_zero_l(Nat.add(1n, Nat.sub(0n, 1n+y)))
    case 1n+xp 0n:
      CL.sub_le_self0(xp)
    case 1n+xp 1n+yp:
      CL.sub_le_succ(xp, yp)

# `(1 + x) - y <= 1 + (x - y)`.
def CL.sub_succ_le(+x: Nat, +y: Nat) ->
  {Nat.is_le(Nat.sub(Nat.add(1n, x), y), Nat.add(1n, Nat.sub(x, y))) == True{} : Bool}:
  match y:
    case 0n:
      NatProof.Nat.is_le_eq_r(x, x, Nat.sub(x, 0n),
        Equal.sym(Nat, Nat.sub(x, 0n), x, CL.sub_zero_r(x)),
        NatProof.Nat.is_le_refl(x))
    case 1n+yp:
      CL.sub_le_succ(x, yp)

# `(a + b) - (a + c) = b - c`.
def CL.sub_cancel_l(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.sub(Nat.add(a, b), Nat.add(a, c)) == Nat.sub(b, c) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      CL.sub_cancel_l(ap, b, c)

# `a - z <= b - z` for `a <= b`.
def CL.sub_le_a(+a1: Nat, +a2: Nat, +z: Nat,
    +h: {Nat.is_le(a1, a2) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a1, z), Nat.sub(a2, z)) == True{} : Bool}:
  match a1 a2 z:
    case 0n _ _:
      NatProof.Nat.is_le_zero_l(Nat.sub(a2, z))
    case 1n+xp 0n _:
      Empty.absurd({Nat.is_le(Nat.sub(1n+xp, z), Nat.sub(0n, z)) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+xp 1n+yp 0n:
      h
    case 1n+xp 1n+yp 1n+zp:
      CL.sub_le_a(xp, yp, zp, h)

# `a <= b + (a - b)`.
def CL.le_add_sub(+a: Nat, +b: Nat) ->
  {Nat.is_le(a, Nat.add(b, Nat.sub(a, b))) == True{} : Bool}:
  match a b:
    case 0n _:
      NatProof.Nat.is_le_zero_l(Nat.add(b, Nat.sub(0n, b)))
    case 1n+ap 0n:
      NatProof.Nat.is_le_refl(1n+ap)
    case 1n+ap 1n+bp:
      CL.le_add_sub(ap, bp)

# `(x + y) - z <= x + (y - z)`.
def CL.sub_add_out(+x: Nat, +y: Nat, +z: Nat) ->
  {Nat.is_le(Nat.sub(Nat.add(x, y), z), Nat.add(x, Nat.sub(y, z))) == True{} : Bool}:
  match x:
    case 0n:
      NatProof.Nat.is_le_refl(Nat.sub(y, z))
    case 1n+xp:
      +ih : {Nat.is_le(Nat.sub(Nat.add(xp, y), z),
                       Nat.add(xp, Nat.sub(y, z))) == True{} : Bool} =
        CL.sub_add_out(xp, y, z)
      +h1 : {Nat.is_le(Nat.sub(Nat.add(1n+xp, y), z),
                       Nat.add(1n, Nat.sub(Nat.add(xp, y), z))) == True{} : Bool} =
        CL.sub_succ_le(Nat.add(xp, y), z)
      +h2 : {Nat.is_le(Nat.add(1n, Nat.sub(Nat.add(xp, y), z)),
                       Nat.add(1n, Nat.add(xp, Nat.sub(y, z)))) == True{} : Bool} =
        NatProof.Nat.is_le_add_l(Nat.sub(Nat.add(xp, y), z),
          Nat.add(xp, Nat.sub(y, z)), 1n, ih)
      NatProof.Nat.is_le_trans(Nat.sub(Nat.add(1n+xp, y), z),
        Nat.add(1n, Nat.sub(Nat.add(xp, y), z)),
        Nat.add(1n, Nat.add(xp, Nat.sub(y, z))), h1, h2)

# The level term: `(t + c) - (C + j*C) <= (c - C) + (t - j*C)`.
def CL.lev_pt(+t: Nat, +c: Nat, +j: Nat, +C: Nat) ->
  {Nat.is_le(Nat.sub(Nat.add(t, c), Nat.add(C, Nat.mul(j, C))),
             Nat.add(Nat.sub(c, C), Nat.sub(t, Nat.mul(j, C)))) == True{} : Bool}:
  +A : Nat = Nat.sub(c, C)
  +J : Nat = Nat.mul(j, C)
  +h1 : {Nat.is_le(Nat.add(t, c), Nat.add(t, Nat.add(C, A))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(c, Nat.add(C, A), t, CL.le_add_sub(c, C))
  +e1 : {Nat.add(t, Nat.add(C, A)) == Nat.add(Nat.add(t, C), A) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(t, C), A), Nat.add(t, Nat.add(C, A)),
      NatProof.NatPrf.add_assoc(t, C, A))
  +h1b : {Nat.is_le(Nat.add(t, c), Nat.add(Nat.add(t, C), A)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(t, c), Nat.add(t, Nat.add(C, A)),
      Nat.add(Nat.add(t, C), A), e1, h1)
  +h2 : {Nat.is_le(Nat.sub(Nat.add(t, c), Nat.add(C, J)),
                   Nat.sub(Nat.add(Nat.add(t, C), A), Nat.add(C, J)))
         == True{} : Bool} =
    CL.sub_le_a(Nat.add(t, c), Nat.add(Nat.add(t, C), A), Nat.add(C, J), h1b)
  +e2a : {Nat.add(Nat.add(t, C), A) == Nat.add(Nat.add(C, t), A) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, A), Nat.add(t, C), Nat.add(C, t),
      NatProof.NatPrf.add_comm(t, C))
  +e2b : {Nat.add(Nat.add(C, t), A) == Nat.add(C, Nat.add(t, A)) : Nat} =
    NatProof.NatPrf.add_assoc(C, t, A)
  +e2c : {Nat.add(C, Nat.add(t, A)) == Nat.add(C, Nat.add(A, t)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(C, z), Nat.add(t, A), Nat.add(A, t),
      NatProof.NatPrf.add_comm(t, A))
  +e2 : {Nat.add(Nat.add(t, C), A) == Nat.add(C, Nat.add(A, t)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(t, C), A), Nat.add(Nat.add(C, t), A),
      Nat.add(C, Nat.add(A, t)), e2a,
      Equal.trans(Nat, Nat.add(Nat.add(C, t), A), Nat.add(C, Nat.add(t, A)),
        Nat.add(C, Nat.add(A, t)), e2b, e2c))
  +e3 : {Nat.sub(Nat.add(Nat.add(t, C), A), Nat.add(C, J))
         == Nat.sub(Nat.add(C, Nat.add(A, t)), Nat.add(C, J)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(C, J)),
      Nat.add(Nat.add(t, C), A), Nat.add(C, Nat.add(A, t)), e2)
  +e4 : {Nat.sub(Nat.add(C, Nat.add(A, t)), Nat.add(C, J))
         == Nat.sub(Nat.add(A, t), J) : Nat} =
    CL.sub_cancel_l(C, Nat.add(A, t), J)
  +e5 : {Nat.sub(Nat.add(A, t), J) == Nat.sub(Nat.add(t, A), J) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.sub(z, J), Nat.add(A, t), Nat.add(t, A),
      NatProof.NatPrf.add_comm(A, t))
  +e6 : {Nat.sub(Nat.add(A, t), J) == Nat.sub(Nat.add(t, A), J) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.sub(z, J), Nat.add(A, t), Nat.add(t, A),
      NatProof.NatPrf.add_comm(A, t))
  +h3 : {Nat.is_le(Nat.sub(Nat.add(t, A), J), Nat.add(A, Nat.sub(t, J))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(A, Nat.sub(t, J)),
      Nat.sub(Nat.add(A, t), J), Nat.sub(Nat.add(t, A), J), e6,
      CL.sub_add_out(A, t, J))
  +h2a : {Nat.is_le(Nat.sub(Nat.add(t, c), Nat.add(C, J)),
                   Nat.sub(Nat.add(C, Nat.add(A, t)), Nat.add(C, J))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(Nat.add(t, c), Nat.add(C, J)),
      Nat.sub(Nat.add(Nat.add(t, C), A), Nat.add(C, J)),
      Nat.sub(Nat.add(C, Nat.add(A, t)), Nat.add(C, J)), e3, h2)
  +h2b : {Nat.is_le(Nat.sub(Nat.add(t, c), Nat.add(C, J)),
                   Nat.sub(Nat.add(A, t), J)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(Nat.add(t, c), Nat.add(C, J)),
      Nat.sub(Nat.add(C, Nat.add(A, t)), Nat.add(C, J)),
      Nat.sub(Nat.add(A, t), J), e4, h2a)
  +h2c : {Nat.is_le(Nat.sub(Nat.add(t, c), Nat.add(C, J)),
                   Nat.sub(Nat.add(t, A), J)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(Nat.add(t, c), Nat.add(C, J)),
      Nat.sub(Nat.add(A, t), J), Nat.sub(Nat.add(t, A), J), e6, h2b)
  NatProof.Nat.is_le_trans(Nat.sub(Nat.add(t, c), Nat.add(C, J)),
    Nat.sub(Nat.add(t, A), J), Nat.add(A, Nat.sub(t, J)), h2c, h3)

# The level term with the multiplier one written as `1 * C`, the shape the
# level sums unfold to.
def CL.lev_pt2(+t: Nat, +c: Nat, +j: Nat, +C: Nat) ->
  {Nat.is_le(Nat.sub(Nat.add(t, c), Nat.add(C, Nat.mul(j, C))),
             Nat.add(Nat.sub(c, Nat.mul(1n, C)), Nat.sub(t, Nat.mul(j, C))))
   == True{} : Bool}:
  NatProof.Nat.is_le_eq_r(
    Nat.sub(Nat.add(t, c), Nat.add(C, Nat.mul(j, C))),
    Nat.add(Nat.sub(c, C), Nat.sub(t, Nat.mul(j, C))),
    Nat.add(Nat.sub(c, Nat.mul(1n, C)), Nat.sub(t, Nat.mul(j, C))),
    Equal.cong(Nat, Nat, z => Nat.add(z, Nat.sub(t, Nat.mul(j, C))),
      Nat.sub(c, C), Nat.sub(c, Nat.mul(1n, C)),
      Equal.cong(Nat, Nat, z => Nat.sub(c, z), C, Nat.mul(1n, C),
        Equal.sym(Nat, Nat.mul(1n, C), C, CB.CB.mul_one_l(C)))),
    CL.lev_pt(t, c, j, C))

# The level sum of the total is below the level sums of the parts.
def CL.asum_pt(+k: Nat, +t: Nat, +c: Nat, +j: Nat, +fuel: Nat, +pow: Nat) ->
  {Nat.is_le(CL.asum(k, Nat.add(t, c), Nat.add(1n, j), fuel, pow),
             Nat.add(CL.asum(k, c, 1n, fuel, pow), CL.asum(k, t, j, fuel, pow)))
   == True{} : Bool}:
  match fuel:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+f:
      +pw : Nat = Nat.mul(pow, k)
      +jd : Nat = Nat.add(1n, j)
      +ih : {Nat.is_le(CL.asum(k, Nat.add(t, c), jd, f, pw),
                       Nat.add(CL.asum(k, c, 1n, f, pw), CL.asum(k, t, j, f, pw)))
             == True{} : Bool} =
        CL.asum_pt(k, t, c, j, f, pw)
      +hpt : {Nat.is_le(Nat.sub(Nat.add(t, c), Nat.mul(jd, pow)),
                        Nat.add(Nat.sub(c, Nat.mul(1n, pow)),
                                Nat.sub(t, Nat.mul(j, pow)))) == True{} : Bool} =
        CL.lev_pt2(t, c, j, pow)
      +h : {Nat.is_le(
              Nat.add(Nat.sub(Nat.add(t, c), Nat.mul(jd, pow)),
                      CL.asum(k, Nat.add(t, c), jd, f, pw)),
              Nat.add(Nat.add(Nat.sub(c, Nat.mul(1n, pow)),
                              Nat.sub(t, Nat.mul(j, pow))),
                      Nat.add(CL.asum(k, c, 1n, f, pw), CL.asum(k, t, j, f, pw))))
            == True{} : Bool} =
        CB.CB.is_le_add(
          Nat.sub(Nat.add(t, c), Nat.mul(jd, pow)),
          Nat.add(Nat.sub(c, Nat.mul(1n, pow)), Nat.sub(t, Nat.mul(j, pow))),
          CL.asum(k, Nat.add(t, c), jd, f, pw),
          Nat.add(CL.asum(k, c, 1n, f, pw), CL.asum(k, t, j, f, pw)), hpt, ih)
      +e : {Nat.add(Nat.add(Nat.sub(c, Nat.mul(1n, pow)),
                            CL.asum(k, c, 1n, f, pw)),
                    Nat.add(Nat.sub(t, Nat.mul(j, pow)),
                            CL.asum(k, t, j, f, pw)))
            == Nat.add(Nat.add(Nat.sub(c, Nat.mul(1n, pow)),
                               Nat.sub(t, Nat.mul(j, pow))),
                       Nat.add(CL.asum(k, c, 1n, f, pw),
                               CL.asum(k, t, j, f, pw))) : Nat} =
        NatProof.NatPrf.add4(Nat.sub(c, Nat.mul(1n, pow)),
          CL.asum(k, c, 1n, f, pw), Nat.sub(t, Nat.mul(j, pow)),
          CL.asum(k, t, j, f, pw))
      NatProof.Nat.is_le_eq_r(
        Nat.add(Nat.sub(Nat.add(t, c), Nat.mul(jd, pow)),
                CL.asum(k, Nat.add(t, c), jd, f, pw)),
        Nat.add(Nat.add(Nat.sub(c, Nat.mul(1n, pow)),
                        Nat.sub(t, Nat.mul(j, pow))),
                Nat.add(CL.asum(k, c, 1n, f, pw), CL.asum(k, t, j, f, pw))),
        Nat.add(Nat.add(Nat.sub(c, Nat.mul(1n, pow)),
                        CL.asum(k, c, 1n, f, pw)),
                Nat.add(Nat.sub(t, Nat.mul(j, pow)),
                        CL.asum(k, t, j, f, pw))),
        Equal.sym(Nat,
          Nat.add(Nat.add(Nat.sub(c, Nat.mul(1n, pow)),
                          CL.asum(k, c, 1n, f, pw)),
                  Nat.add(Nat.sub(t, Nat.mul(j, pow)),
                          CL.asum(k, t, j, f, pw))),
          Nat.add(Nat.add(Nat.sub(c, Nat.mul(1n, pow)),
                          Nat.sub(t, Nat.mul(j, pow))),
                  Nat.add(CL.asum(k, c, 1n, f, pw),
                          CL.asum(k, t, j, f, pw))), e),
        h)

# ---------------------------------------------------------------------------
# The table facts and the multiplier monotonicity
# ---------------------------------------------------------------------------
#
# The induction over the model carries one fact per table entry: the value at
# `p` candidates is at least `2p + A(p) - 1`. `CL.ixlb` is that fact at one
# size, `CL.tlbk` conjoins the facts of the sizes from `p` up to `p + fuel`,
# and `CL.tlbk_get` reads the fact at any offset below the fuel. `CL.asum_j_le`
# says that a level sum falls when the number of classes in it grows, which is
# what turns the class bound of a node into a cost.

# The table fact at one size: the model value is at least `2p + A(p) - 1`. The
# subtraction comes off the sum, not off `A`, so that the fact stays true at the
# sizes where `A` is zero (`p = 0` and `p <= k`).
def CL.ixlb(+k: Nat, +xs: +List<Nat>, +p: Nat) -> Bool:
  Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, p), CL.A(k, p)), 1n), CL.ix(p, xs))

# The table facts from `p` up to `p + fuel`.
def CL.tlbk(+k: Nat, +xs: +List<Nat>, +fuel: Nat, +p: Nat) -> Bool:
  match fuel:
    case 0n:
      True{}
    case 1n+f:
      Bool.and(CL.ixlb(k, xs, p), CL.tlbk(k, xs, f, Nat.add(p, 1n)))

# Read the table fact at an offset below the fuel.
def CL.tlbk_get(+k: Nat, +xs: +List<Nat>, +fuel: Nat, +p: Nat, +j: Nat,
    +h: {CL.tlbk(k, xs, fuel, p) == True{} : Bool},
    +hj: {Nat.is_lt(j, fuel) == True{} : Bool}) ->
  {CL.ixlb(k, xs, Nat.add(p, j)) == True{} : Bool}:
  match fuel:
    case 0n:
      Empty.absurd({CL.ixlb(k, xs, Nat.add(p, j)) == True{} : Bool},
        NatProof.Nat.not_lt_zero(j, hj))
    case 1n+f:
      match j:
        case 0n:
          +hr : {CL.ixlb(k, xs, p) == True{} : Bool} =
            Logic.Proof.and_true_l(CL.ixlb(k, xs, p),
              CL.tlbk(k, xs, f, Nat.add(p, 1n)), h)
          +e : {CL.ixlb(k, xs, Nat.add(p, 0n)) == CL.ixlb(k, xs, p) : Bool} =
            Equal.cong(Nat, Bool, z => CL.ixlb(k, xs, z), Nat.add(p, 0n), p,
              NatProof.NatPrf.add_zero(p))
          Equal.trans(Bool, CL.ixlb(k, xs, Nat.add(p, 0n)), CL.ixlb(k, xs, p),
            True{}, e, hr)
        case 1n+pj:
          +ht : {CL.tlbk(k, xs, f, Nat.add(p, 1n)) == True{} : Bool} =
            Logic.Proof.and_true_r(CL.ixlb(k, xs, p),
              CL.tlbk(k, xs, f, Nat.add(p, 1n)), h)
          +ih : {CL.ixlb(k, xs, Nat.add(Nat.add(p, 1n), pj)) == True{} : Bool} =
            CL.tlbk_get(k, xs, f, Nat.add(p, 1n), pj, ht, hj)
          +e : {Nat.add(Nat.add(p, 1n), pj) == Nat.add(p, 1n+pj) : Nat} =
            NatProof.NatPrf.add_assoc(p, 1n, pj)
          Equal.trans(Bool, CL.ixlb(k, xs, Nat.add(p, 1n+pj)),
            CL.ixlb(k, xs, Nat.add(Nat.add(p, 1n), pj)), True{},
            Equal.cong(Nat, Bool, z => CL.ixlb(k, xs, z),
              Nat.add(p, 1n+pj), Nat.add(Nat.add(p, 1n), pj),
              Equal.sym(Nat, Nat.add(Nat.add(p, 1n), pj), Nat.add(p, 1n+pj), e)),
            ih)

# A level sum with more classes is below the same sum with one class.
def CL.asum_j_le(+k: Nat, +t: Nat, +j: Nat, +fuel: Nat, +pow: Nat) ->
  {Nat.is_le(CL.asum(k, t, Nat.add(1n, j), fuel, pow),
             CL.asum(k, t, 1n, fuel, pow)) == True{} : Bool}:
  match fuel:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+f:
      +pw : Nat = Nat.mul(pow, k)
      +ih : {Nat.is_le(CL.asum(k, t, 1n+j, f, pw), CL.asum(k, t, 1n, f, pw))
             == True{} : Bool} =
        CL.asum_j_le(k, t, j, f, pw)
      +hm : {Nat.is_le(Nat.mul(1n, pow), Nat.mul(1n+j, pow)) == True{} : Bool} =
        NatProof.Nat.is_le_add_l(0n, Nat.mul(j, pow), pow,
          NatProof.Nat.is_le_zero_l(Nat.mul(j, pow)))
      +hsub : {Nat.is_le(Nat.sub(t, Nat.mul(1n+j, pow)), Nat.sub(t, Nat.mul(1n, pow)))
               == True{} : Bool} =
        CL.sub_le_l(t, Nat.mul(1n, pow), Nat.mul(1n+j, pow), hm)
      CB.CB.is_le_add(Nat.sub(t, Nat.mul(1n+j, pow)), Nat.sub(t, Nat.mul(1n, pow)),
        CL.asum(k, t, 1n+j, f, pw), CL.asum(k, t, 1n, f, pw), hsub, ih)

# ---------------------------------------------------------------------------
# Padding level sums to a longer fuel
# ---------------------------------------------------------------------------
#
# The class model's induction uses level sums at fuel `size + 24`. Comparing
# the level sums of the parts with the level sum of their total needs the fact
# that once the running power passes the total every further level term is
# zero, so extra fuel does not change the sum. `CL.pshift(k, n, pow)` is the
# power after `n` more levels, `CL.asum_split` splits a sum at a given level,
# and `CL.asum_pad` drops a zero tail.

# The power `k` multiplied `n` times onto `pow`.
def CL.pshift(+k: Nat, +n: Nat, +pow: Nat) -> Nat:
  match n:
    case 0n:
      pow
    case 1n+np:
      CL.pshift(k, np, Nat.mul(pow, k))

# The product of two numbers at least one is at least one.
def CL.one_le_mul(+a: Nat, +b: Nat,
    +ha: {Nat.is_le(1n, a) == True{} : Bool},
    +hb: {Nat.is_le(1n, b) == True{} : Bool}) ->
  {Nat.is_le(1n, Nat.mul(a, b)) == True{} : Bool}:
  +h1 : {Nat.is_le(Nat.mul(1n, b), Nat.mul(a, b)) == True{} : Bool} =
    CB.CB.is_le_mul_l(1n, a, b, ha)
  +h2 : {Nat.is_le(b, Nat.mul(a, b)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.mul(a, b), Nat.mul(1n, b), b,
      CB.CB.mul_one_l(b), h1)
  NatProof.Nat.is_le_trans(1n, b, Nat.mul(a, b), hb, h2)

# The shifted power is at least the power it started from plus the number of
# multiplications.
def CL.pshift_lb(+k: Nat, +n: Nat, +pow: Nat,
    +hp: {Nat.is_le(1n, pow) == True{} : Bool},
    +hk: {Nat.is_le(2n, k) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(pow, n), CL.pshift(k, n, pow)) == True{} : Bool}:
  match n:
    case 0n:
      NatProof.Nat.is_le_eq_l(pow, pow, Nat.add(pow, 0n),
        Equal.sym(Nat, Nat.add(pow, 0n), pow, NatProof.NatPrf.add_zero(pow)),
        NatProof.Nat.is_le_refl(pow))
    case 1n+np:
      +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
      +hp2 : {Nat.is_le(1n, Nat.mul(pow, k)) == True{} : Bool} =
        CL.one_le_mul(pow, k, hp, hk1)
      +P : Nat = CL.pshift(k, np, Nat.mul(pow, k))
      +ih : {Nat.is_le(Nat.add(Nat.mul(pow, k), np), P) == True{} : Bool} =
        CL.pshift_lb(k, np, Nat.mul(pow, k), hp2, hk)
      +ha : {Nat.is_le(Nat.add(pow, 1n), Nat.add(pow, pow)) == True{} : Bool} =
        NatProof.Nat.is_le_add_l(1n, pow, pow, hp)
      +hm : {Nat.add(pow, pow) == Nat.mul(2n, pow) : Nat} =
        Equal.sym(Nat, Nat.mul(2n, pow), Nat.add(pow, pow),
          KU.KU.two_mul_eq_add(pow))
      +hc : {Nat.is_le(Nat.mul(2n, pow), Nat.mul(pow, k)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.mul(2n, pow), Nat.mul(k, pow),
          Nat.mul(pow, k), CB.CB.mul_comm(k, pow),
          CB.CB.is_le_mul_l(2n, k, pow, hk))
      +hbc : {Nat.is_le(Nat.add(pow, pow), Nat.mul(pow, k)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(Nat.mul(pow, k), Nat.mul(2n, pow),
          Nat.add(pow, pow), Equal.sym(Nat, Nat.add(pow, pow), Nat.mul(2n, pow),
            hm), hc)
      +h1 : {Nat.is_le(Nat.add(pow, 1n), Nat.mul(pow, k)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.add(pow, 1n), Nat.add(pow, pow),
          Nat.mul(pow, k), ha, hbc)
      +h2 : {Nat.is_le(Nat.add(Nat.add(pow, 1n), np),
                       Nat.add(Nat.mul(pow, k), np)) == True{} : Bool} =
        NatProof.Nat.is_le_add_r(Nat.add(pow, 1n), Nat.mul(pow, k), np, h1)
      +h3 : {Nat.is_le(Nat.add(pow, 1n+np),
                       Nat.add(Nat.add(pow, 1n), np)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(pow, 1n+np), Nat.add(pow, 1n+np),
          Nat.add(Nat.add(pow, 1n), np),
          Equal.sym(Nat, Nat.add(Nat.add(pow, 1n), np), Nat.add(pow, 1n+np),
            NatProof.NatPrf.add_assoc(pow, 1n, np)),
          NatProof.Nat.is_le_refl(Nat.add(pow, 1n+np)))
      NatProof.Nat.is_le_trans(Nat.add(pow, 1n+np),
        Nat.add(Nat.mul(pow, k), np), P,
        NatProof.Nat.is_le_trans(Nat.add(pow, 1n+np),
          Nat.add(Nat.add(pow, 1n), np), Nat.add(Nat.mul(pow, k), np), h3, h2),
        ih)

# A level sum splits at any level.
def CL.asum_split(+k: Nat, +m: Nat, +j: Nat, +fuel: Nat, +e: Nat, +pow: Nat) ->
  {CL.asum(k, m, j, Nat.add(fuel, e), pow)
   == Nat.add(CL.asum(k, m, j, fuel, pow),
              CL.asum(k, m, j, e, CL.pshift(k, fuel, pow))) : Nat}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      +head : Nat = Nat.sub(m, Nat.mul(j, pow))
      +pw : Nat = Nat.mul(pow, k)
      +ih : {CL.asum(k, m, j, Nat.add(f, e), pw)
             == Nat.add(CL.asum(k, m, j, f, pw),
                        CL.asum(k, m, j, e, CL.pshift(k, f, pw))) : Nat} =
        CL.asum_split(k, m, j, f, e, pw)
      +e1 : {CL.asum(k, m, j, Nat.add(1n+f, e), pow)
             == Nat.add(head, CL.asum(k, m, j, Nat.add(f, e), pw)) : Nat} =
        {==}
      +e2 : {Nat.add(head, CL.asum(k, m, j, Nat.add(f, e), pw))
             == Nat.add(head, Nat.add(CL.asum(k, m, j, f, pw),
                                      CL.asum(k, m, j, e,
                                        CL.pshift(k, f, pw)))) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(head, z),
          CL.asum(k, m, j, Nat.add(f, e), pw),
          Nat.add(CL.asum(k, m, j, f, pw),
            CL.asum(k, m, j, e, CL.pshift(k, f, pw))), ih)
      +e3 : {Nat.add(head, Nat.add(CL.asum(k, m, j, f, pw),
                                   CL.asum(k, m, j, e, CL.pshift(k, f, pw))))
             == Nat.add(Nat.add(head, CL.asum(k, m, j, f, pw)),
                        CL.asum(k, m, j, e, CL.pshift(k, f, pw))) : Nat} =
        Equal.sym(Nat,
          Nat.add(Nat.add(head, CL.asum(k, m, j, f, pw)),
            CL.asum(k, m, j, e, CL.pshift(k, f, pw))),
          Nat.add(head, Nat.add(CL.asum(k, m, j, f, pw),
            CL.asum(k, m, j, e, CL.pshift(k, f, pw)))),
          NatProof.NatPrf.add_assoc(head, CL.asum(k, m, j, f, pw),
            CL.asum(k, m, j, e, CL.pshift(k, f, pw))))
      +e4 : {Nat.add(Nat.add(head, CL.asum(k, m, j, f, pw)),
                     CL.asum(k, m, j, e, CL.pshift(k, f, pw)))
             == Nat.add(CL.asum(k, m, j, 1n+f, pow),
                        CL.asum(k, m, j, e, CL.pshift(k, 1n+f, pow))) : Nat} =
        {==}
      Equal.trans(Nat, CL.asum(k, m, j, Nat.add(1n+f, e), pow),
        Nat.add(head, CL.asum(k, m, j, Nat.add(f, e), pw)),
        Nat.add(CL.asum(k, m, j, 1n+f, pow),
          CL.asum(k, m, j, e, CL.pshift(k, 1n+f, pow))), e1,
        Equal.trans(Nat, Nat.add(head, CL.asum(k, m, j, Nat.add(f, e), pw)),
          Nat.add(head, Nat.add(CL.asum(k, m, j, f, pw),
            CL.asum(k, m, j, e, CL.pshift(k, f, pw)))),
          Nat.add(CL.asum(k, m, j, 1n+f, pow),
            CL.asum(k, m, j, e, CL.pshift(k, 1n+f, pow))), e2,
          Equal.trans(Nat,
            Nat.add(head, Nat.add(CL.asum(k, m, j, f, pw),
              CL.asum(k, m, j, e, CL.pshift(k, f, pw)))),
            Nat.add(Nat.add(head, CL.asum(k, m, j, f, pw)),
              CL.asum(k, m, j, e, CL.pshift(k, f, pw))),
            Nat.add(CL.asum(k, m, j, 1n+f, pow),
              CL.asum(k, m, j, e, CL.pshift(k, 1n+f, pow))), e3, e4)))

# Extra fuel adds zero terms once the running power passes the total.
def CL.asum_pad(+k: Nat, +m: Nat, +j: Nat, +fuel: Nat, +e: Nat, +pow: Nat,
    +h : {Nat.is_le(m, CL.pshift(k, fuel, pow)) == True{} : Bool},
    +hj : {Nat.is_le(1n, j) == True{} : Bool},
    +hk : {Nat.is_le(1n, k) == True{} : Bool}) ->
  {CL.asum(k, m, j, Nat.add(fuel, e), pow)
   == CL.asum(k, m, j, fuel, pow) : Nat}:
  +P : Nat = CL.pshift(k, fuel, pow)
  +hq : {Nat.is_le(P, Nat.mul(j, P)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.mul(j, P), Nat.mul(1n, P), P,
      CB.CB.mul_one_l(P), CB.CB.is_le_mul_l(1n, j, P, hj))
  +h2 : {Nat.is_le(m, Nat.mul(j, P)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(m, P, Nat.mul(j, P), h, hq)
  +hz : {CL.asum(k, m, j, e, P) == 0n : Nat} =
    CL.asum_zero(k, m, j, e, P, h2, hj, hk)
  +hs : {CL.asum(k, m, j, Nat.add(fuel, e), pow)
         == Nat.add(CL.asum(k, m, j, fuel, pow),
                    CL.asum(k, m, j, e, P)) : Nat} =
    CL.asum_split(k, m, j, fuel, e, pow)
  +he : {Nat.add(CL.asum(k, m, j, fuel, pow), CL.asum(k, m, j, e, P))
         == Nat.add(CL.asum(k, m, j, fuel, pow), 0n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(CL.asum(k, m, j, fuel, pow), z),
      CL.asum(k, m, j, e, P), 0n, hz)
  Equal.trans(Nat, CL.asum(k, m, j, Nat.add(fuel, e), pow),
    Nat.add(CL.asum(k, m, j, fuel, pow), CL.asum(k, m, j, e, P)),
    CL.asum(k, m, j, fuel, pow), hs,
    Equal.trans(Nat,
      Nat.add(CL.asum(k, m, j, fuel, pow), CL.asum(k, m, j, e, P)),
      Nat.add(CL.asum(k, m, j, fuel, pow), 0n),
      CL.asum(k, m, j, fuel, pow), he,
      NatProof.NatPrf.add_zero(CL.asum(k, m, j, fuel, pow))))

# Padding to any longer fuel, so sums of different totals meet at one fuel.
def CL.asum_pad_to(+k: Nat, +m: Nat, +j: Nat, +fuel: Nat, +F: Nat, +pow: Nat,
    +h : {Nat.is_le(m, CL.pshift(k, fuel, pow)) == True{} : Bool},
    +hle : {Nat.is_le(fuel, F) == True{} : Bool},
    +hj : {Nat.is_le(1n, j) == True{} : Bool},
    +hk : {Nat.is_le(1n, k) == True{} : Bool}) ->
  {CL.asum(k, m, j, F, pow) == CL.asum(k, m, j, fuel, pow) : Nat}:
  +hd : {Nat.add(fuel, Nat.sub(F, fuel)) == F : Nat} =
    CT.CT.nat_add_sub_of_le(F, fuel, hle)
  +hp : {CL.asum(k, m, j, Nat.add(fuel, Nat.sub(F, fuel)), pow)
         == CL.asum(k, m, j, fuel, pow) : Nat} =
    CL.asum_pad(k, m, j, fuel, Nat.sub(F, fuel), pow, h, hj, hk)
  +e : {CL.asum(k, m, j, F, pow)
        == CL.asum(k, m, j, Nat.add(fuel, Nat.sub(F, fuel)), pow) : Nat} =
    Equal.sym(Nat, CL.asum(k, m, j, Nat.add(fuel, Nat.sub(F, fuel)), pow),
      CL.asum(k, m, j, F, pow),
      Equal.cong(Nat, Nat, z => CL.asum(k, m, j, z, pow),
        Nat.add(fuel, Nat.sub(F, fuel)), F, hd))
  Equal.trans(Nat, CL.asum(k, m, j, F, pow),
    CL.asum(k, m, j, Nat.add(fuel, Nat.sub(F, fuel)), pow),
    CL.asum(k, m, j, fuel, pow), e, hp)

# The shifted-power premise at the model's own fuel of `m + 24`.
def CL.asum_shift(+k: Nat, +m: Nat,
    +hk : {Nat.is_le(2n, k) == True{} : Bool}) ->
  {Nat.is_le(m, CL.pshift(k, Nat.add(m, 24n), k)) == True{} : Bool}:
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +hp : {Nat.is_le(Nat.add(k, Nat.add(m, 24n)),
                   CL.pshift(k, Nat.add(m, 24n), k)) == True{} : Bool} =
    CL.pshift_lb(k, Nat.add(m, 24n), k, hk1, hk)
  +h1 : {Nat.is_le(m, Nat.add(m, 24n)) == True{} : Bool} =
    CB.CB.is_le_add_self_r(m, 24n)
  +h2 : {Nat.is_le(Nat.add(m, 24n), Nat.add(k, Nat.add(m, 24n)))
         == True{} : Bool} =
    NatProof.Nat.is_le_add_self_l(k, Nat.add(m, 24n))
  NatProof.Nat.is_le_trans(m, Nat.add(k, Nat.add(m, 24n)),
    CL.pshift(k, Nat.add(m, 24n), k),
    NatProof.Nat.is_le_trans(m, Nat.add(m, 24n),
      Nat.add(k, Nat.add(m, 24n)), h1, h2), hp)

# `(1 + a) + c = a + (c + 1)`, the re-grouping the class recursion needs.
def CL.add_shift(+a: Nat, +c: Nat) ->
  {Nat.add(Nat.add(1n, a), c) == Nat.add(a, Nat.add(c, 1n)) : Nat}:
  +h1 : {Nat.add(c, 1n) == Nat.add(1n, c) : Nat} =
    NatProof.NatPrf.add_comm(c, 1n)
  +h2 : {Nat.add(a, Nat.add(c, 1n)) == Nat.add(a, Nat.add(1n, c)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(c, 1n), Nat.add(1n, c), h1)
  +h3 : {Nat.add(a, Nat.add(1n, c)) == Nat.add(1n, Nat.add(a, c)) : Nat} =
    NatProof.NatPrf.add_succ(a, c)
  Equal.trans(Nat, Nat.add(Nat.add(1n, a), c),
    Nat.add(1n, Nat.add(a, c)), Nat.add(a, Nat.add(c, 1n)),
    {==},
    Equal.sym(Nat, Nat.add(a, Nat.add(c, 1n)),
      Nat.add(1n, Nat.add(a, c)),
      Equal.trans(Nat, Nat.add(a, Nat.add(c, 1n)), Nat.add(a, 1n+c),
        Nat.add(1n, Nat.add(a, c)), h2, h3)))

# Splitting a subtraction across a sum: `z - (1 + k) <= (x - 1) + (y - k)`.
def CL.le_sub_split(+z: Nat, +x: Nat, +y: Nat, +k: Nat,
    +hz : {Nat.is_le(z, Nat.add(x, y)) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(z, Nat.add(1n, k)),
             Nat.add(Nat.sub(x, 1n), Nat.sub(y, k))) == True{} : Bool}:
  +h1 : {Nat.is_le(x, Nat.add(1n, Nat.sub(x, 1n))) == True{} : Bool} =
    CL.le_add_sub(x, 1n)
  +h2 : {Nat.is_le(y, Nat.add(k, Nat.sub(y, k))) == True{} : Bool} =
    CL.le_add_sub(y, k)
  +h3 : {Nat.is_le(Nat.add(x, y),
            Nat.add(Nat.add(1n, Nat.sub(x, 1n)),
                    Nat.add(k, Nat.sub(y, k)))) == True{} : Bool} =
    CB.CB.is_le_add(x, Nat.add(1n, Nat.sub(x, 1n)), y,
      Nat.add(k, Nat.sub(y, k)), h1, h2)
  +h4 : {Nat.is_le(z,
            Nat.add(Nat.add(1n, k),
                    Nat.add(Nat.sub(x, 1n), Nat.sub(y, k))))
         == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(z,
      Nat.add(Nat.add(1n, Nat.sub(x, 1n)), Nat.add(k, Nat.sub(y, k))),
      Nat.add(Nat.add(1n, k),
        Nat.add(Nat.sub(x, 1n), Nat.sub(y, k))),
      CB.CB.add4(1n, Nat.sub(x, 1n), k, Nat.sub(y, k)),
      NatProof.Nat.is_le_trans(z, Nat.add(x, y),
        Nat.add(Nat.add(1n, Nat.sub(x, 1n)),
          Nat.add(k, Nat.sub(y, k))), hz, h3))
  +h5 : {Nat.is_le(z,
            Nat.add(Nat.add(Nat.sub(x, 1n), Nat.sub(y, k)), Nat.add(1n, k)))
         == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(z,
      Nat.add(Nat.add(1n, k), Nat.add(Nat.sub(x, 1n), Nat.sub(y, k))),
      Nat.add(Nat.add(Nat.sub(x, 1n), Nat.sub(y, k)), Nat.add(1n, k)),
      NatProof.NatPrf.add_comm(Nat.add(1n, k),
        Nat.add(Nat.sub(x, 1n), Nat.sub(y, k))),
      h4)
  LBS.LBS.sub_le_of_le_add(z,
    Nat.add(Nat.sub(x, 1n), Nat.sub(y, k)), Nat.add(1n, k), h5)

# The class walk from a current class: the model value is at least the linear
# bound `2*(t + c) + sum over d of ((t + c) - (1 + jp)*k^d)+` minus the number
# of classes, at the common fuel `F`. The facts of the table entries come from
# `CL.tlbk`; `n` is the total `t + c` and `F` any fuel past `n + 24`.
def CL.sm_lb(+k: Nat, +xs: +List<Nat>, +M: Nat, +F: Nat, +t: Nat, +n: Nat,
    +c: Nat, +jp: Nat,
    +htab: {CL.tlbk(k, xs, M, 0n) == True{} : Bool},
    +hlt: {Nat.is_lt(n, M) == True{} : Bool},
    +hn: {n == Nat.add(t, c) : Nat},
    +hF: {Nat.is_le(Nat.add(n, 24n), F) == True{} : Bool},
    +hk: {Nat.is_le(2n, k) == True{} : Bool}) ->
  {Nat.is_le(
     Nat.sub(Nat.add(Nat.mul(2n, n), CL.asum(k, n, Nat.add(1n, jp), F, k)),
             Nat.add(1n, jp)),
     CL.sm(xs, t, Nat.add(1n, jp), c)) == True{} : Bool}:
  match t:
    case 0n:
      +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
      +hltc : {Nat.is_lt(c, M) == True{} : Bool} =
        CB.CB.lt_eq_l(M, n, c, hn, hlt)
      +hi : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, c), CL.A(k, c)), 1n),
                       CL.ix(c, xs)) == True{} : Bool} =
        CL.tlbk_get(k, xs, M, 0n, c, htab, hltc)
      +hen : {Nat.add(n, 24n) == Nat.add(c, 24n) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(z, 24n), n, c, hn)
      +hle : {Nat.is_le(Nat.add(c, 24n), F) == True{} : Bool} =
        CL.le_l(Nat.add(n, 24n), Nat.add(c, 24n), F, hen, hF)
      +hj1 : {Nat.is_le(1n, Nat.add(1n, jp)) == True{} : Bool} =
        CB.CB.is_le_add_self_r(1n, jp)
      +hpad : {CL.asum(k, c, Nat.add(1n, jp), F, k)
               == CL.asum(k, c, Nat.add(1n, jp), Nat.add(c, 24n), k) : Nat} =
        CL.asum_pad_to(k, c, Nat.add(1n, jp), Nat.add(c, 24n), F, k,
          CL.asum_shift(k, c, hk), hle, hj1, hk1)
      +hjle : {Nat.is_le(CL.asum(k, c, Nat.add(1n, jp), Nat.add(c, 24n), k),
                         CL.A(k, c)) == True{} : Bool} =
        CL.asum_j_le(k, c, jp, Nat.add(c, 24n), k)
      +eg : {Nat.sub(Nat.add(Nat.mul(2n, n),
                    CL.asum(k, n, Nat.add(1n, jp), F, k)), Nat.add(1n, jp))
             == Nat.sub(Nat.add(Nat.mul(2n, c),
                    CL.asum(k, c, Nat.add(1n, jp), F, k)),
                    Nat.add(1n, jp)) : Nat} =
        Equal.cong(Nat, Nat,
          z => Nat.sub(Nat.add(Nat.mul(2n, z),
            CL.asum(k, z, Nat.add(1n, jp), F, k)), Nat.add(1n, jp)), n, c, hn)
      +hu : {Nat.add(Nat.mul(2n, c), CL.asum(k, c, Nat.add(1n, jp), F, k))
             == Nat.add(Nat.mul(2n, c),
                  CL.asum(k, c, Nat.add(1n, jp), Nat.add(c, 24n), k)) : Nat} =
        Equal.cong(Nat, Nat,
          z => Nat.add(Nat.mul(2n, c), z),
          CL.asum(k, c, Nat.add(1n, jp), F, k),
          CL.asum(k, c, Nat.add(1n, jp), Nat.add(c, 24n), k), hpad)
      +s1 : {Nat.is_le(
               Nat.sub(Nat.add(Nat.mul(2n, c),
                 CL.asum(k, c, Nat.add(1n, jp), F, k)), Nat.add(1n, jp)),
               Nat.sub(Nat.add(Nat.mul(2n, c),
                 CL.asum(k, c, Nat.add(1n, jp), Nat.add(c, 24n), k)),
                 Nat.add(1n, jp))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(
          Nat.sub(Nat.add(Nat.mul(2n, c),
            CL.asum(k, c, Nat.add(1n, jp), F, k)), Nat.add(1n, jp)),
          Nat.sub(Nat.add(Nat.mul(2n, c),
            CL.asum(k, c, Nat.add(1n, jp), F, k)), Nat.add(1n, jp)),
          Nat.sub(Nat.add(Nat.mul(2n, c),
            CL.asum(k, c, Nat.add(1n, jp), Nat.add(c, 24n), k)),
            Nat.add(1n, jp)),
          Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(1n, jp)),
            Nat.add(Nat.mul(2n, c),
              CL.asum(k, c, Nat.add(1n, jp), F, k)),
            Nat.add(Nat.mul(2n, c),
              CL.asum(k, c, Nat.add(1n, jp), Nat.add(c, 24n), k)), hu),
          NatProof.Nat.is_le_refl(Nat.sub(Nat.add(Nat.mul(2n, c),
            CL.asum(k, c, Nat.add(1n, jp), F, k)), Nat.add(1n, jp))))
      +s2 : {Nat.is_le(
               Nat.sub(Nat.add(Nat.mul(2n, c),
                 CL.asum(k, c, Nat.add(1n, jp), Nat.add(c, 24n), k)),
                 Nat.add(1n, jp)),
               Nat.sub(Nat.add(Nat.mul(2n, c), CL.A(k, c)),
                 Nat.add(1n, jp))) == True{} : Bool} =
        CL.sub_le_a(
          Nat.add(Nat.mul(2n, c),
            CL.asum(k, c, Nat.add(1n, jp), Nat.add(c, 24n), k)),
          Nat.add(Nat.mul(2n, c), CL.A(k, c)), Nat.add(1n, jp),
          NatProof.Nat.is_le_add_l(
            CL.asum(k, c, Nat.add(1n, jp), Nat.add(c, 24n), k),
            CL.A(k, c), Nat.mul(2n, c), hjle))
      +s3 : {Nat.is_le(
               Nat.sub(Nat.add(Nat.mul(2n, c), CL.A(k, c)),
                 Nat.add(1n, jp)),
               Nat.sub(Nat.add(Nat.mul(2n, c), CL.A(k, c)), 1n))
             == True{} : Bool} =
        CL.sub_le_l(Nat.add(Nat.mul(2n, c), CL.A(k, c)), 1n,
          Nat.add(1n, jp), CB.CB.is_le_add_self_r(1n, jp))
      +s4 : {Nat.is_le(
               Nat.sub(Nat.add(Nat.mul(2n, c), CL.A(k, c)), 1n),
               CL.ix(c, xs)) == True{} : Bool} =
        hi
      NatProof.Nat.is_le_eq_l(CL.ix(c, xs),
        Nat.sub(Nat.add(Nat.mul(2n, c),
          CL.asum(k, c, Nat.add(1n, jp), F, k)), Nat.add(1n, jp)),
        Nat.sub(Nat.add(Nat.mul(2n, n),
          CL.asum(k, n, Nat.add(1n, jp), F, k)), Nat.add(1n, jp)),
        Equal.sym(Nat,
          Nat.sub(Nat.add(Nat.mul(2n, n),
            CL.asum(k, n, Nat.add(1n, jp), F, k)), Nat.add(1n, jp)),
          Nat.sub(Nat.add(Nat.mul(2n, c),
            CL.asum(k, c, Nat.add(1n, jp), F, k)), Nat.add(1n, jp)), eg),
        NatProof.Nat.is_le_trans(
          Nat.sub(Nat.add(Nat.mul(2n, c),
            CL.asum(k, c, Nat.add(1n, jp), F, k)), Nat.add(1n, jp)),
          Nat.sub(Nat.add(Nat.mul(2n, c),
            CL.asum(k, c, Nat.add(1n, jp), Nat.add(c, 24n), k)),
            Nat.add(1n, jp)),
          CL.ix(c, xs), s1,
          NatProof.Nat.is_le_trans(
            Nat.sub(Nat.add(Nat.mul(2n, c),
              CL.asum(k, c, Nat.add(1n, jp), Nat.add(c, 24n), k)),
              Nat.add(1n, jp)),
            Nat.sub(Nat.add(Nat.mul(2n, c), CL.A(k, c)), Nat.add(1n, jp)),
            CL.ix(c, xs), s2,
            NatProof.Nat.is_le_trans(
              Nat.sub(Nat.add(Nat.mul(2n, c), CL.A(k, c)), Nat.add(1n, jp)),
              Nat.sub(Nat.add(Nat.mul(2n, c), CL.A(k, c)), 1n),
              CL.ix(c, xs), s3, s4))))
    case 1n+tp:
      match jp:
        case 0n:
          +eSH : {n == Nat.add(tp, Nat.add(c, 1n)) : Nat} =
            Equal.trans(Nat, n, Nat.add(Nat.add(1n, tp), c),
              Nat.add(tp, Nat.add(c, 1n)), hn, CL.add_shift(tp, c))
          CL.sm_lb(k, xs, M, F, tp, n, Nat.add(c, 1n), 0n, htab, hlt, eSH, hF,
            hk)
        case 1n+pp:
          +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
            NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
          +eSH : {n == Nat.add(tp, Nat.add(c, 1n)) : Nat} =
            Equal.trans(Nat, n, Nat.add(Nat.add(1n, tp), c),
              Nat.add(tp, Nat.add(c, 1n)), hn, CL.add_shift(tp, c))
          +ihO : {Nat.is_le(
                    Nat.sub(Nat.add(Nat.mul(2n, n),
                      CL.asum(k, n, Nat.add(1n, 1n+pp), F, k)),
                      Nat.add(1n, 1n+pp)),
                    CL.sm(xs, tp, Nat.add(1n, 1n+pp), Nat.add(c, 1n)))
                  == True{} : Bool} =
            CL.sm_lb(k, xs, M, F, tp, n, Nat.add(c, 1n), 1n+pp, htab, hlt,
              eSH, hF, hk)
          +e_t : {Nat.add(tp, 1n) == 1n+tp : Nat} =
            NatProof.NatPrf.add_comm(tp, 1n)
          +hle_tn : {Nat.is_le(1n+tp, n) == True{} : Bool} =
            CL.le_r(1n+tp, Nat.add(1n+tp, c), n,
              Equal.sym(Nat, n, Nat.add(1n+tp, c), hn),
              CB.CB.is_le_add_self_r(1n+tp, c))
          +hlt_t : {Nat.is_lt(Nat.add(tp, 1n), M) == True{} : Bool} =
            CB.CB.lt_eq_l(M, 1n+tp, Nat.add(tp, 1n),
              Equal.sym(Nat, Nat.add(tp, 1n), 1n+tp, e_t),
              NatProof.Nat.is_le_lt_trans(1n+tp, n, M, hle_tn, hlt))
          +hF_t : {Nat.is_le(Nat.add(Nat.add(tp, 1n), 24n), F)
                   == True{} : Bool} =
            CL.le_l(Nat.add(1n+tp, 24n), Nat.add(Nat.add(tp, 1n), 24n), F,
              Equal.cong(Nat, Nat, z => Nat.add(z, 24n), 1n+tp,
                Nat.add(tp, 1n), Equal.sym(Nat, Nat.add(tp, 1n), 1n+tp, e_t)),
              NatProof.Nat.is_le_trans(Nat.add(1n+tp, 24n),
                Nat.add(n, 24n), F,
                NatProof.Nat.is_le_add_r(1n+tp, n, 24n, hle_tn), hF))
          +ihC : {Nat.is_le(
                    Nat.sub(Nat.add(Nat.mul(2n, Nat.add(tp, 1n)),
                      CL.asum(k, Nat.add(tp, 1n), Nat.add(1n, pp), F, k)),
                      Nat.add(1n, pp)),
                    CL.sm(xs, tp, Nat.add(1n, pp), 1n)) == True{} : Bool} =
            CL.sm_lb(k, xs, M, F, tp, Nat.add(tp, 1n), 1n, pp, htab, hlt_t,
              {==}, hF_t, hk)
          +AF : Nat = CL.asum(k, c, 1n, F, k)
          +St : Nat = CL.asum(k, 1n+tp, Nat.add(1n, pp), F, k)
          +Sn : Nat = CL.asum(k, n, Nat.add(1n, 1n+pp), F, k)
          +X : Nat = Nat.add(Nat.mul(2n, c), AF)
          +Y : Nat = Nat.add(Nat.mul(2n, 1n+tp), St)
          +Z : Nat = Nat.add(Nat.mul(2n, n), Sn)
          +hpt0 : {Nat.is_le(
                    CL.asum(k, Nat.add(1n+tp, c), Nat.add(1n, 1n+pp), F, k),
                    Nat.add(AF, St)) == True{} : Bool} =
            CL.asum_pt(k, 1n+tp, c, 1n+pp, F, k)
          +hpt : {Nat.is_le(Sn, Nat.add(AF, St)) == True{} : Bool} =
            CL.le_l(
              CL.asum(k, Nat.add(1n+tp, c), Nat.add(1n, 1n+pp), F, k), Sn,
              Nat.add(AF, St),
              Equal.cong(Nat, Nat,
                z => CL.asum(k, z, Nat.add(1n, 1n+pp), F, k),
                Nat.add(1n+tp, c), n,
                Equal.sym(Nat, n, Nat.add(1n+tp, c), hn)),
              hpt0)
          +hZ1 : {Nat.is_le(Z, Nat.add(Nat.mul(2n, n), Nat.add(AF, St)))
                  == True{} : Bool} =
            NatProof.Nat.is_le_add_l(Sn, Nat.add(AF, St), Nat.mul(2n, n), hpt)
          +e_nc : {n == Nat.add(c, 1n+tp) : Nat} =
            Equal.trans(Nat, n, Nat.add(1n+tp, c), Nat.add(c, 1n+tp), hn,
              NatProof.NatPrf.add_comm(1n+tp, c))
          +e_mul : {Nat.mul(2n, n) == Nat.add(Nat.mul(2n, c), Nat.mul(2n, 1n+tp))
                    : Nat} =
            Equal.trans(Nat, Nat.mul(2n, n), Nat.mul(2n, Nat.add(c, 1n+tp)),
              Nat.add(Nat.mul(2n, c), Nat.mul(2n, 1n+tp)),
              Equal.cong(Nat, Nat, z => Nat.mul(2n, z), n,
                Nat.add(c, 1n+tp), e_nc),
              CB.CB.mul_add(2n, c, 1n+tp))
          +eW1 : {Nat.add(Nat.mul(2n, n), Nat.add(AF, St))
                  == Nat.add(Nat.add(Nat.mul(2n, c), Nat.mul(2n, 1n+tp)),
                       Nat.add(AF, St)) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(AF, St)),
              Nat.mul(2n, n), Nat.add(Nat.mul(2n, c), Nat.mul(2n, 1n+tp)),
              e_mul)
          +eW2 : {Nat.add(Nat.add(Nat.mul(2n, c), Nat.mul(2n, 1n+tp)),
                         Nat.add(AF, St))
                  == Nat.add(X, Y) : Nat} =
            CB.CB.add4(Nat.mul(2n, c), Nat.mul(2n, 1n+tp), AF, St)
          +hZ : {Nat.is_le(Z, Nat.add(X, Y)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(Z,
              Nat.add(Nat.mul(2n, n), Nat.add(AF, St)), Nat.add(X, Y),
              Equal.trans(Nat, Nat.add(Nat.mul(2n, n), Nat.add(AF, St)),
                Nat.add(Nat.add(Nat.mul(2n, c), Nat.mul(2n, 1n+tp)),
                  Nat.add(AF, St)),
                Nat.add(X, Y), eW1, eW2),
              hZ1)
          +hle_cn : {Nat.is_le(c, n) == True{} : Bool} =
            CL.le_r(c, Nat.add(1n+tp, c), n,
              Equal.sym(Nat, n, Nat.add(1n+tp, c), hn),
              NatProof.Nat.is_le_add_self_l(1n+tp, c))
          +hltc : {Nat.is_lt(c, M) == True{} : Bool} =
            NatProof.Nat.is_le_lt_trans(c, n, M, hle_cn, hlt)
          +hi : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, c), CL.A(k, c)), 1n),
                         CL.ix(c, xs)) == True{} : Bool} =
            CL.tlbk_get(k, xs, M, 0n, c, htab, hltc)
          +hle24 : {Nat.is_le(Nat.add(c, 24n), F) == True{} : Bool} =
            NatProof.Nat.is_le_trans(Nat.add(c, 24n), Nat.add(n, 24n), F,
              NatProof.Nat.is_le_add_r(c, n, 24n, hle_cn), hF)
          +hpadc : {CL.asum(k, c, 1n, F, k)
                    == CL.asum(k, c, 1n, Nat.add(c, 24n), k) : Nat} =
            CL.asum_pad_to(k, c, 1n, Nat.add(c, 24n), F, k,
              CL.asum_shift(k, c, hk), hle24,
              NatProof.Nat.is_le_refl(1n), hk1)
          +eAF : {AF == CL.A(k, c) : Nat} = hpadc
          +hX1 : {Nat.is_le(Nat.sub(X, 1n),
                    Nat.sub(Nat.add(Nat.mul(2n, c), CL.A(k, c)), 1n))
                  == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(Nat.sub(X, 1n), Nat.sub(X, 1n),
              Nat.sub(Nat.add(Nat.mul(2n, c), CL.A(k, c)), 1n),
              Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), X,
                Nat.add(Nat.mul(2n, c), CL.A(k, c)),
                Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, c), z), AF,
                  CL.A(k, c), eAF)),
              NatProof.Nat.is_le_refl(Nat.sub(X, 1n)))
          +hX : {Nat.is_le(Nat.sub(X, 1n), CL.ix(c, xs)) == True{} : Bool} =
            NatProof.Nat.is_le_trans(Nat.sub(X, 1n),
              Nat.sub(Nat.add(Nat.mul(2n, c), CL.A(k, c)), 1n),
              CL.ix(c, xs), hX1, hi)
          +eY1 : {Nat.mul(2n, Nat.add(tp, 1n)) == Nat.mul(2n, 1n+tp) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.mul(2n, z), Nat.add(tp, 1n),
              1n+tp, e_t)
          +eY2 : {CL.asum(k, Nat.add(tp, 1n), Nat.add(1n, pp), F, k)
                  == CL.asum(k, 1n+tp, Nat.add(1n, pp), F, k) : Nat} =
            Equal.cong(Nat, Nat,
              z => CL.asum(k, z, Nat.add(1n, pp), F, k), Nat.add(tp, 1n),
              1n+tp, e_t)
          +eY : {Nat.add(Nat.mul(2n, Nat.add(tp, 1n)),
                        CL.asum(k, Nat.add(tp, 1n), Nat.add(1n, pp), F, k))
                 == Y : Nat} =
            Equal.trans(Nat,
              Nat.add(Nat.mul(2n, Nat.add(tp, 1n)),
                CL.asum(k, Nat.add(tp, 1n), Nat.add(1n, pp), F, k)),
              Nat.add(Nat.mul(2n, 1n+tp),
                CL.asum(k, Nat.add(tp, 1n), Nat.add(1n, pp), F, k)),
              Y,
              Equal.cong(Nat, Nat,
                z => Nat.add(z,
                  CL.asum(k, Nat.add(tp, 1n), Nat.add(1n, pp), F, k)),
                Nat.mul(2n, Nat.add(tp, 1n)), Nat.mul(2n, 1n+tp), eY1),
              Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, 1n+tp), z),
                CL.asum(k, Nat.add(tp, 1n), Nat.add(1n, pp), F, k),
                CL.asum(k, 1n+tp, Nat.add(1n, pp), F, k), eY2))
          +hY : {Nat.is_le(Nat.sub(Y, Nat.add(1n, pp)),
                    CL.sm(xs, tp, Nat.add(1n, pp), 1n)) == True{} : Bool} =
            CL.le_l(
              Nat.sub(Nat.add(Nat.mul(2n, Nat.add(tp, 1n)),
                CL.asum(k, Nat.add(tp, 1n), Nat.add(1n, pp), F, k)),
                Nat.add(1n, pp)),
              Nat.sub(Y, Nat.add(1n, pp)),
              CL.sm(xs, tp, Nat.add(1n, pp), 1n),
              Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(1n, pp)),
                Nat.add(Nat.mul(2n, Nat.add(tp, 1n)),
                  CL.asum(k, Nat.add(tp, 1n), Nat.add(1n, pp), F, k)),
                Y, eY),
              ihC)
          +hsplit : {Nat.is_le(Nat.sub(Z, Nat.add(1n, 1n+pp)),
                        Nat.add(Nat.sub(X, 1n), Nat.sub(Y, 1n+pp)))
                     == True{} : Bool} =
            CL.le_sub_split(Z, X, Y, 1n+pp, hZ)
          +hfin : {Nat.is_le(Nat.sub(Z, Nat.add(1n, 1n+pp)),
                      Nat.add(CL.ix(c, xs),
                        CL.sm(xs, tp, Nat.add(1n, pp), 1n))) == True{} : Bool} =
            NatProof.Nat.is_le_trans(Nat.sub(Z, Nat.add(1n, 1n+pp)),
              Nat.add(Nat.sub(X, 1n), Nat.sub(Y, Nat.add(1n, pp))),
              Nat.add(CL.ix(c, xs), CL.sm(xs, tp, Nat.add(1n, pp), 1n)),
              hsplit,
              CB.CB.is_le_add(Nat.sub(X, 1n), CL.ix(c, xs),
                Nat.sub(Y, Nat.add(1n, pp)),
                CL.sm(xs, tp, Nat.add(1n, pp), 1n),
                hX, hY))
          KU.KU.le_min(
            Nat.sub(Nat.add(Nat.mul(2n, n),
              CL.asum(k, n, Nat.add(1n, 1n+pp), F, k)), Nat.add(1n, 1n+pp)),
            CL.sm(xs, tp, Nat.add(2n, pp), Nat.add(c, 1n)),
            Nat.add(CL.ix(c, xs), CL.sm(xs, tp, Nat.add(1n, pp), 1n)),
            ihO, hfin)

# `(1 + a) - 1 = a`.
def CL.sub_one(+a: Nat) -> {Nat.sub(1n+a, 1n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      {==}

# `1 + (k - 1) * pow <= k * pow` for `pow >= 1`, the level comparison of the
# one-class sum against the shifted class sum.
def CL.mul_succ_sub(+k: Nat, +pow: Nat,
    +hk: {Nat.is_le(1n, k) == True{} : Bool},
    +hp: {Nat.is_le(1n, pow) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n, Nat.mul(Nat.sub(k, 1n), pow)), Nat.mul(k, pow))
   == True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {Nat.is_le(Nat.add(1n, Nat.mul(Nat.sub(0n, 1n), pow)),
                   Nat.mul(0n, pow)) == True{} : Bool},
        Logic.Proof.false_ne_true(hk))
    case 1n+kp:
      +e : {Nat.sub(1n+kp, 1n) == kp : Nat} = CL.sub_one(kp)
      +h : {Nat.is_le(Nat.add(1n, Nat.mul(kp, pow)),
                      Nat.add(pow, Nat.mul(kp, pow))) == True{} : Bool} =
        NatProof.Nat.is_le_add_r(1n, pow, Nat.mul(kp, pow), hp)
      NatProof.Nat.is_le_eq_l(Nat.mul(1n+kp, pow),
        Nat.add(1n, Nat.mul(kp, pow)),
        Nat.add(1n, Nat.mul(Nat.sub(1n+kp, 1n), pow)),
        Equal.sym(Nat, Nat.add(1n, Nat.mul(Nat.sub(1n+kp, 1n), pow)),
          Nat.add(1n, Nat.mul(kp, pow)),
          Equal.cong(Nat, Nat, z => Nat.add(1n, Nat.mul(z, pow)),
            Nat.sub(1n+kp, 1n), kp, e)), h)

# `p - (1 + b) = (p - 1) - b`.
def CL.sub_one_add(+p: Nat, +b: Nat) ->
  {Nat.sub(p, Nat.add(1n, b)) == Nat.sub(Nat.sub(p, 1n), b) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+pp:
      Equal.sym(Nat, Nat.sub(Nat.sub(1n+pp, 1n), b), Nat.sub(pp, b),
        Equal.cong(Nat, Nat, z => Nat.sub(z, b), Nat.sub(1n+pp, 1n), pp,
          CL.sub_zero_r(pp)))

# One level: `(p - k*pow)+ <= ((p-1) - (k-1)*pow)+`.
def CL.asum_pt_shift(+p: Nat, +k: Nat, +pow: Nat,
    +hk: {Nat.is_le(1n, k) == True{} : Bool},
    +hp: {Nat.is_le(1n, pow) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(p, Nat.mul(k, pow)),
             Nat.sub(Nat.sub(p, 1n), Nat.mul(Nat.sub(k, 1n), pow)))
   == True{} : Bool}:
  +hm : {Nat.is_le(Nat.add(1n, Nat.mul(Nat.sub(k, 1n), pow)),
                   Nat.mul(k, pow)) == True{} : Bool} =
    CL.mul_succ_sub(k, pow, hk, hp)
  +h1 : {Nat.is_le(Nat.sub(p, Nat.mul(k, pow)),
                   Nat.sub(p, Nat.add(1n, Nat.mul(Nat.sub(k, 1n), pow))))
         == True{} : Bool} =
    CL.sub_le_l(p, Nat.add(1n, Nat.mul(Nat.sub(k, 1n), pow)),
      Nat.mul(k, pow), hm)
  NatProof.Nat.is_le_eq_r(Nat.sub(p, Nat.mul(k, pow)),
    Nat.sub(p, Nat.add(1n, Nat.mul(Nat.sub(k, 1n), pow))),
    Nat.sub(Nat.sub(p, 1n), Nat.mul(Nat.sub(k, 1n), pow)),
    CL.sub_one_add(p, Nat.mul(Nat.sub(k, 1n), pow)), h1)

# The one-class level sum from `p` is below the `k-1`-class level sum from
# `p - 1`, the level shift of the class comparison.
def CL.asum_shift_sum(+k: Nat, +p: Nat, +fuel: Nat, +pow: Nat,
    +hk: {Nat.is_le(1n, k) == True{} : Bool},
    +hp: {Nat.is_le(1n, pow) == True{} : Bool}) ->
  {Nat.is_le(CL.asum(k, p, 1n, fuel, Nat.mul(k, pow)),
             CL.asum(k, Nat.sub(p, 1n), Nat.sub(k, 1n), fuel, pow))
   == True{} : Bool}:
  match fuel:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+f:
      +head : {Nat.is_le(Nat.sub(p, Nat.mul(1n, Nat.mul(k, pow))),
                         Nat.sub(Nat.sub(p, 1n),
                           Nat.mul(Nat.sub(k, 1n), pow))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(
          Nat.sub(Nat.sub(p, 1n), Nat.mul(Nat.sub(k, 1n), pow)),
          Nat.sub(p, Nat.mul(k, pow)),
          Nat.sub(p, Nat.mul(1n, Nat.mul(k, pow))),
          Equal.sym(Nat, Nat.sub(p, Nat.mul(1n, Nat.mul(k, pow))),
            Nat.sub(p, Nat.mul(k, pow)),
            Equal.cong(Nat, Nat, z => Nat.sub(p, z),
              Nat.mul(1n, Nat.mul(k, pow)), Nat.mul(k, pow),
              CB.CB.mul_one_l(Nat.mul(k, pow)))),
          CL.asum_pt_shift(p, k, pow, hk, hp))
      +hp2 : {Nat.is_le(1n, Nat.mul(pow, k)) == True{} : Bool} =
        CL.one_le_mul(pow, k, hp, hk)
      +ih : {Nat.is_le(CL.asum(k, p, 1n, f, Nat.mul(k, Nat.mul(pow, k))),
                       CL.asum(k, Nat.sub(p, 1n), Nat.sub(k, 1n), f,
                         Nat.mul(pow, k))) == True{} : Bool} =
        CL.asum_shift_sum(k, p, f, Nat.mul(pow, k), hk, hp2)
      +ih2 : {Nat.is_le(CL.asum(k, p, 1n, f, Nat.mul(Nat.mul(k, pow), k)),
                        CL.asum(k, Nat.sub(p, 1n), Nat.sub(k, 1n), f,
                          Nat.mul(pow, k))) == True{} : Bool} =
        CL.le_l(CL.asum(k, p, 1n, f, Nat.mul(k, Nat.mul(pow, k))),
          CL.asum(k, p, 1n, f, Nat.mul(Nat.mul(k, pow), k)),
          CL.asum(k, Nat.sub(p, 1n), Nat.sub(k, 1n), f, Nat.mul(pow, k)),
          Equal.cong(Nat, Nat, z => CL.asum(k, p, 1n, f, z),
            Nat.mul(k, Nat.mul(pow, k)), Nat.mul(Nat.mul(k, pow), k),
            Equal.sym(Nat, Nat.mul(Nat.mul(k, pow), k),
              Nat.mul(k, Nat.mul(pow, k)), KU.KU.mul_assoc(k, pow, k))),
          ih)
      CB.CB.is_le_add(
        Nat.sub(p, Nat.mul(1n, Nat.mul(k, pow))),
        Nat.sub(Nat.sub(p, 1n), Nat.mul(Nat.sub(k, 1n), pow)),
        CL.asum(k, p, 1n, f, Nat.mul(Nat.mul(k, pow), k)),
        CL.asum(k, Nat.sub(p, 1n), Nat.sub(k, 1n), f, Nat.mul(pow, k)),
        head, ih2)

# The kink loop never raises its best value.
def CL.fk_le(+fuel: Nat, +m: Nat, +roots: Nat, +k: Nat, +hi: Nat, +pow: Nat,
    +best: Nat, done: Bool, cap_lt: Bool, kink_le_hi: Bool, +kink: Nat) ->
  {Nat.is_le(B.forest_kinks(fuel, m, roots, k, hi, pow, best, done, cap_lt,
     kink_le_hi, kink), best) == True{} : Bool}:
  match fuel:
    case 0n:
      NatProof.Nat.is_le_refl(best)
    case 1n+f:
      match done:
        case True{}:
          NatProof.Nat.is_le_refl(best)
        case False{}:
          match cap_lt:
            case True{}:
              +pow2 : Nat = Nat.mul(pow, k)
              +coeff2 : Nat = Nat.sub(pow2, 1n)
              +cap2 : Nat = Nat.mul(roots, Nat.mul(pow2, k))
              +kink2 : Nat = Nat.div(Nat.sub(cap2, m), coeff2)
              CL.fk_le(f, m, roots, k, hi, pow2, best,
                Nat.is_le(m, Nat.sub(cap2, Nat.mul(coeff2, hi))),
                Nat.is_lt(cap2, m), Nat.is_le(Nat.add(kink2, 1n), hi), kink2)
            case False{}:
              match kink_le_hi:
                case True{}:
                  +b2 : Nat = B.nat_min(
                    B.nat_min(best, B.forest_g(m, roots, k, kink)),
                    B.forest_g(m, roots, k, Nat.add(kink, 1n)))
                  +pow2 : Nat = Nat.mul(pow, k)
                  +coeff2 : Nat = Nat.sub(pow2, 1n)
                  +cap2 : Nat = Nat.mul(roots, Nat.mul(pow2, k))
                  +kink2 : Nat = Nat.div(Nat.sub(cap2, m), coeff2)
                  +ih : {Nat.is_le(
                           B.forest_kinks(f, m, roots, k, hi, pow2, b2,
                             Nat.is_le(m,
                               Nat.sub(cap2, Nat.mul(coeff2, hi))),
                             Nat.is_lt(cap2, m),
                             Nat.is_le(Nat.add(kink2, 1n), hi), kink2),
                           b2) == True{} : Bool} =
                    CL.fk_le(f, m, roots, k, hi, pow2, b2,
                      Nat.is_le(m, Nat.sub(cap2, Nat.mul(coeff2, hi))),
                      Nat.is_lt(cap2, m),
                      Nat.is_le(Nat.add(kink2, 1n), hi), kink2)
                  +h1 : {Nat.is_le(b2,
                            B.nat_min(best, B.forest_g(m, roots, k, kink)))
                         == True{} : Bool} =
                    CT.CT.nat_min_le_l(B.nat_min(best,
                      B.forest_g(m, roots, k, kink)),
                      B.forest_g(m, roots, k, Nat.add(kink, 1n)))
                  +h2 : {Nat.is_le(
                           B.nat_min(best, B.forest_g(m, roots, k, kink)),
                           best) == True{} : Bool} =
                    CT.CT.nat_min_le_l(best, B.forest_g(m, roots, k, kink))
                  NatProof.Nat.is_le_trans(
                    B.forest_kinks(f, m, roots, k, hi, pow2, b2,
                      Nat.is_le(m, Nat.sub(cap2, Nat.mul(coeff2, hi))),
                      Nat.is_lt(cap2, m),
                      Nat.is_le(Nat.add(kink2, 1n), hi), kink2),
                    b2, best, ih,
                    NatProof.Nat.is_le_trans(b2,
                      B.nat_min(best, B.forest_g(m, roots, k, kink)), best,
                      h1, h2))
                case False{}:
                  +b1 : Nat = B.nat_min(best,
                    B.forest_g(m, roots, k, kink))
                  +pow2 : Nat = Nat.mul(pow, k)
                  +coeff2 : Nat = Nat.sub(pow2, 1n)
                  +cap2 : Nat = Nat.mul(roots, Nat.mul(pow2, k))
                  +kink2 : Nat = Nat.div(Nat.sub(cap2, m), coeff2)
                  +ih : {Nat.is_le(
                           B.forest_kinks(f, m, roots, k, hi, pow2, b1,
                             Nat.is_le(m,
                               Nat.sub(cap2, Nat.mul(coeff2, hi))),
                             Nat.is_lt(cap2, m),
                             Nat.is_le(Nat.add(kink2, 1n), hi), kink2),
                           b1) == True{} : Bool} =
                    CL.fk_le(f, m, roots, k, hi, pow2, b1,
                      Nat.is_le(m, Nat.sub(cap2, Nat.mul(coeff2, hi))),
                      Nat.is_lt(cap2, m),
                      Nat.is_le(Nat.add(kink2, 1n), hi), kink2)
                  NatProof.Nat.is_le_trans(
                    B.forest_kinks(f, m, roots, k, hi, pow2, b1,
                      Nat.is_le(m, Nat.sub(cap2, Nat.mul(coeff2, hi))),
                      Nat.is_lt(cap2, m),
                      Nat.is_le(Nat.add(kink2, 1n), hi), kink2),
                    b1, best, ih,
                    CT.CT.nat_min_le_l(best, B.forest_g(m, roots, k, kink)))

# The engine's forest bound is below `2n` plus the level sum, with the fill
# branch taken as a hypothesis.
def CL.fb_lvl(+n: Nat, +k: Nat, le1: Bool, leth: Bool,
    +e1: {le1 == Nat.is_le(n, 1n) : Bool},
    +eth: {leth == Nat.is_le(n, Nat.add(Nat.mul(1n,
             Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)) : Bool},
    +hfill: {Nat.is_le(B.all_candidates_fill(n, 1n, k),
               Nat.add(Nat.mul(2n, n), CL.A(k, n))) == True{} : Bool},
    +hk: {Nat.is_le(2n, k) == True{} : Bool}) ->
  {Nat.is_le(B.forest_bound(n, 1n, k),
             Nat.add(Nat.mul(2n, n), CL.A(k, n))) == True{} : Bool}:
  match n:
    case 0n:
      NatProof.Nat.is_le_zero_l(CL.A(k, 0n))
    case 1n+mp:
      match le1:
        case True{}:
        +x0 : Nat = B.forest_bound_b(1n+mp, 1n, k, Nat.is_le(1n+mp, 1n),
          Nat.is_le(1n+mp, Nat.add(Nat.mul(1n,
            Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)))
          +ex : {x0 == 1n+mp : Nat} =
            Equal.trans(Nat, x0,
              B.forest_bound_b(1n+mp, 1n, k, True{}, leth),
              1n+mp,
              Equal.trans(Nat, x0,
                B.forest_bound_b(1n+mp, 1n, k, Nat.is_le(1n+mp, 1n), leth),
                B.forest_bound_b(1n+mp, 1n, k, True{}, leth),
                Equal.cong(Bool, Nat,
                  z => B.forest_bound_b(1n+mp, 1n, k,
                    Nat.is_le(1n+mp, 1n), z),
                  Nat.is_le(1n+mp, Nat.add(Nat.mul(1n,
                    Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                  leth, Equal.sym(Bool, leth, Nat.is_le(1n+mp,
                    Nat.add(Nat.mul(1n,
                      Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)), eth)),
                Equal.cong(Bool, Nat,
                  z => B.forest_bound_b(1n+mp, 1n, k, z, leth),
                  Nat.is_le(1n+mp, 1n), True{},
                  Equal.trans(Bool, Nat.is_le(1n+mp, 1n), le1, True{},
                    Equal.sym(Bool, le1, Nat.is_le(1n+mp, 1n), e1), {==}))),
              {==})
          +h1 : {Nat.is_le(1n+mp, Nat.mul(2n, 1n+mp)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(1n+mp, Nat.add(1n+mp, 1n+mp),
              Nat.mul(2n, 1n+mp),
              Equal.sym(Nat, Nat.mul(2n, 1n+mp),
                Nat.add(1n+mp, 1n+mp), KU.KU.two_mul_eq_add(1n+mp)),
              NatProof.Nat.is_le_add_self_l(1n+mp, 1n+mp))
          NatProof.Nat.is_le_eq_l(
            Nat.add(Nat.mul(2n, 1n+mp), CL.A(k, 1n+mp)), 1n+mp,
            B.forest_bound(1n+mp, 1n, k),
            Equal.sym(Nat, B.forest_bound(1n+mp, 1n, k), 1n+mp, ex),
            NatProof.Nat.is_le_trans(1n+mp, Nat.mul(2n, 1n+mp),
              Nat.add(Nat.mul(2n, 1n+mp), CL.A(k, 1n+mp)), h1,
              CB.CB.is_le_add_self_r(Nat.mul(2n, 1n+mp),
                CL.A(k, 1n+mp))))
        case False{}:
          match leth:
            case True{}:
        +x0 : Nat = B.forest_bound_b(1n+mp, 1n, k, Nat.is_le(1n+mp, 1n),
          Nat.is_le(1n+mp, Nat.add(Nat.mul(1n,
            Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)))
              +ex : {x0 == B.all_candidates_fill(1n+mp, 1n, k) : Nat} =
                Equal.trans(Nat, x0,
                  B.forest_bound_b(1n+mp, 1n, k, False{}, True{}),
                  B.all_candidates_fill(1n+mp, 1n, k),
                  Equal.trans(Nat, x0,
                    B.forest_bound_b(1n+mp, 1n, k, Nat.is_le(1n+mp, 1n),
                      True{}),
                    B.forest_bound_b(1n+mp, 1n, k, False{}, True{}),
                    Equal.cong(Bool, Nat,
                      z => B.forest_bound_b(1n+mp, 1n, k,
                        Nat.is_le(1n+mp, 1n), z),
                      Nat.is_le(1n+mp, Nat.add(Nat.mul(1n,
                        Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                      True{},
                      Equal.trans(Bool,
                        Nat.is_le(1n+mp, Nat.add(Nat.mul(1n,
                          Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                        leth, True{},
                        Equal.sym(Bool, leth, Nat.is_le(1n+mp,
                          Nat.add(Nat.mul(1n,
                            Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                          eth), {==})),
                    Equal.cong(Bool, Nat,
                      z => B.forest_bound_b(1n+mp, 1n, k, z, True{}),
                      Nat.is_le(1n+mp, 1n), False{},
                      Equal.trans(Bool, Nat.is_le(1n+mp, 1n), le1, False{},
                        Equal.sym(Bool, le1, Nat.is_le(1n+mp, 1n), e1),
                        {==}))),
                  {==})
              NatProof.Nat.is_le_eq_l(
                Nat.add(Nat.mul(2n, 1n+mp), CL.A(k, 1n+mp)),
                B.all_candidates_fill(1n+mp, 1n, k),
                B.forest_bound(1n+mp, 1n, k),
                Equal.sym(Nat, B.forest_bound(1n+mp, 1n, k),
                  B.all_candidates_fill(1n+mp, 1n, k), ex),
                hfill)
            case False{}:
              +x0 : Nat = B.forest_bound_b(1n+mp, 1n, k, Nat.is_le(1n+mp, 1n),
                Nat.is_le(1n+mp, Nat.add(Nat.mul(1n,
                  Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)))
              +hi : Nat = B.nat_min(1n, 1n+mp)
              +b0 : Nat = B.forest_g(1n+mp, 1n, k, 0n)
              +bh : Nat = B.forest_g(1n+mp, 1n, k, hi)
              +best : Nat = B.nat_min(b0, bh)
              +cap : Nat = Nat.mul(1n, Nat.mul(k, k))
              +coeff : Nat = Nat.sub(k, 1n)
              +kink : Nat = Nat.div(Nat.sub(cap, 1n+mp), coeff)
              +fk : Nat = B.forest_kinks(24n, 1n+mp, 1n, k, hi, k, best,
                Nat.is_le(1n+mp, Nat.sub(cap, Nat.mul(coeff, hi))),
                Nat.is_lt(cap, 1n+mp),
                Nat.is_le(Nat.add(kink, 1n), hi), kink)
              +ex : {x0 == fk : Nat} =
                Equal.trans(Nat, x0,
                  B.forest_bound_b(1n+mp, 1n, k, False{}, False{}), fk,
                  Equal.trans(Nat, x0,
                    B.forest_bound_b(1n+mp, 1n, k, Nat.is_le(1n+mp, 1n),
                      False{}),
                    B.forest_bound_b(1n+mp, 1n, k, False{}, False{}),
                    Equal.cong(Bool, Nat,
                      z => B.forest_bound_b(1n+mp, 1n, k,
                        Nat.is_le(1n+mp, 1n), z),
                      Nat.is_le(1n+mp, Nat.add(Nat.mul(1n,
                        Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                      False{},
                      Equal.trans(Bool,
                        Nat.is_le(1n+mp, Nat.add(Nat.mul(1n,
                          Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                        leth, False{},
                        Equal.sym(Bool, leth, Nat.is_le(1n+mp,
                          Nat.add(Nat.mul(1n,
                            Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                          eth), {==})),
                    Equal.cong(Bool, Nat,
                      z => B.forest_bound_b(1n+mp, 1n, k, z, False{}),
                      Nat.is_le(1n+mp, 1n), False{},
                      Equal.trans(Bool, Nat.is_le(1n+mp, 1n), le1, False{},
                        Equal.sym(Bool, le1, Nat.is_le(1n+mp, 1n), e1),
                        {==}))),
                  {==})
              +hfk : {Nat.is_le(fk, best) == True{} : Bool} =
                CL.fk_le(24n, 1n+mp, 1n, k, hi, k, best,
                  Nat.is_le(1n+mp, Nat.sub(cap, Nat.mul(coeff, hi))),
                  Nat.is_lt(cap, 1n+mp),
                  Nat.is_le(Nat.add(kink, 1n), hi), kink)
              +hbest : {Nat.is_le(best, b0) == True{} : Bool} =
                CT.CT.nat_min_le_l(b0, bh)
              +h0 : {Nat.is_le(b0,
                        Nat.add(Nat.mul(2n, 1n+mp), CL.A(k, 1n+mp)))
                     == True{} : Bool} =
                CL.forest_g_lvl(1n+mp, k)
              NatProof.Nat.is_le_eq_l(
                Nat.add(Nat.mul(2n, 1n+mp), CL.A(k, 1n+mp)), fk,
                B.forest_bound(1n+mp, 1n, k),
                Equal.sym(Nat, B.forest_bound(1n+mp, 1n, k), fk, ex),
                NatProof.Nat.is_le_trans(fk, best,
                  Nat.add(Nat.mul(2n, 1n+mp), CL.A(k, 1n+mp)),
                  hfk, NatProof.Nat.is_le_trans(best, b0,
                    Nat.add(Nat.mul(2n, 1n+mp), CL.A(k, 1n+mp)),
                    hbest, h0)))

# `B.capacity_bound` at three or more candidates and two or more classes is the
# engine's forest run, the shape the level-sum bound applies to.
def CL.cap_forest(+n: Nat, +k: Nat,
    +hn: {Nat.is_le(3n, n) == True{} : Bool},
    +hk: {Nat.is_le(2n, k) == True{} : Bool}) ->
  {B.capacity_bound(n, k) == B.forest_bound(n, 1n, k) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+nq:
      match nq:
        case 0n:
          {==}
        case 1n+np:
          match np:
            case 0n:
              Empty.absurd(
                {B.capacity_bound(1n+1n, k) == B.forest_bound(1n+1n, 1n, k) : Nat},
                Logic.Proof.false_ne_true(hn))
            case 1n+mp:
              match k:
                case 0n:
                  Empty.absurd(
                    {B.capacity_bound(1n+(1n+(1n+mp)), 0n)
                     == B.forest_bound(1n+(1n+(1n+mp)), 1n, 0n) : Nat},
                    Logic.Proof.false_ne_true(hk))
                case 1n+kp:
                  match kp:
                    case 0n:
                      Empty.absurd(
                        {B.capacity_bound(1n+(1n+(1n+mp)), 1n)
                         == B.forest_bound(1n+(1n+(1n+mp)), 1n, 1n) : Nat},
                        Logic.Proof.false_ne_true(hk))
                    case 1n+kq:
                      {==}

# `A(k, p)` is at most `p - k` plus the `k - 1`-class level sum from `p - 1`,
# the level shift the class minimum needs.
def CL.asum_A_le(+k: Nat, +p: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool}) ->
  {Nat.is_le(CL.A(k, p),
     Nat.add(Nat.sub(p, k),
       CL.asum(k, Nat.sub(p, 1n), Nat.sub(k, 1n),
         Nat.add(Nat.sub(p, 1n), 24n), k))) == True{} : Bool}:
  match p:
    case 0n:
      NatProof.Nat.is_le_zero_l(Nat.add(Nat.sub(0n, k),
        CL.asum(k, Nat.sub(0n, 1n), Nat.sub(k, 1n),
          Nat.add(Nat.sub(0n, 1n), 24n), k)))
    case 1n+q:
      +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
      +hsplit : {CL.asum(k, 1n+q, 1n, Nat.add(1n, Nat.add(q, 24n)), k)
                 == Nat.add(CL.asum(k, 1n+q, 1n, 1n, k),
                      CL.asum(k, 1n+q, 1n, Nat.add(q, 24n),
                        CL.pshift(k, 1n, k))) : Nat} =
        CL.asum_split(k, 1n+q, 1n, 1n, Nat.add(q, 24n), k)
      +efirst : {CL.asum(k, 1n+q, 1n, 1n, k) == Nat.sub(1n+q, k) : Nat} =
        Equal.trans(Nat, CL.asum(k, 1n+q, 1n, 1n, k),
          Nat.add(Nat.sub(1n+q, k), 0n), Nat.sub(1n+q, k),
          Equal.cong(Nat, Nat, z => Nat.add(z, 0n),
            Nat.sub(1n+q, Nat.mul(1n, k)), Nat.sub(1n+q, k),
            Equal.cong(Nat, Nat, z => Nat.sub(1n+q, z), Nat.mul(1n, k), k,
              CB.CB.mul_one_l(k))),
          NatProof.NatPrf.add_zero(Nat.sub(1n+q, k)))
      +ebp : {CL.pshift(k, 1n, k) == Nat.mul(k, k) : Nat} = {==}
      +eboth : {Nat.add(CL.asum(k, 1n+q, 1n, 1n, k),
                        CL.asum(k, 1n+q, 1n, Nat.add(q, 24n),
                          CL.pshift(k, 1n, k)))
                == Nat.add(Nat.sub(1n+q, k),
                     CL.asum(k, 1n+q, 1n, Nat.add(q, 24n),
                       Nat.mul(k, k))) : Nat} =
        Equal.trans(Nat,
          Nat.add(CL.asum(k, 1n+q, 1n, 1n, k),
            CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), CL.pshift(k, 1n, k))),
          Nat.add(Nat.sub(1n+q, k),
            CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), CL.pshift(k, 1n, k))),
          Nat.add(Nat.sub(1n+q, k),
            CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), Nat.mul(k, k))),
          Equal.cong(Nat, Nat,
            z => Nat.add(z,
              CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), CL.pshift(k, 1n, k))),
            CL.asum(k, 1n+q, 1n, 1n, k), Nat.sub(1n+q, k), efirst),
          Equal.cong(Nat, Nat,
            z => Nat.add(Nat.sub(1n+q, k),
              CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), z)),
            CL.pshift(k, 1n, k), Nat.mul(k, k), ebp))
      +eA : {CL.A(k, 1n+q)
             == Nat.add(Nat.sub(1n+q, k),
                  CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), Nat.mul(k, k))
                ) : Nat} =
        Equal.trans(Nat, CL.A(k, 1n+q),
          CL.asum(k, 1n+q, 1n, Nat.add(1n, Nat.add(q, 24n)), k),
          Nat.add(Nat.sub(1n+q, k),
            CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), Nat.mul(k, k))),
          {==}, Equal.trans(Nat,
            CL.asum(k, 1n+q, 1n, Nat.add(1n, Nat.add(q, 24n)), k),
            Nat.add(CL.asum(k, 1n+q, 1n, 1n, k),
              CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), CL.pshift(k, 1n, k))),
            Nat.add(Nat.sub(1n+q, k),
              CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), Nat.mul(k, k))),
            hsplit, eboth))
      +hB : {Nat.is_le(
               CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), Nat.mul(k, k)),
               CL.asum(k, Nat.sub(1n+q, 1n), Nat.sub(k, 1n), Nat.add(q, 24n), k)) == True{} : Bool} =
        CL.asum_shift_sum(k, 1n+q, Nat.add(q, 24n), k, hk1, hk1)
      +h1 : {Nat.is_le(
               Nat.add(Nat.sub(1n+q, k),
                 CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), Nat.mul(k, k))),
               Nat.add(Nat.sub(1n+q, k),
                 CL.asum(k, Nat.sub(1n+q, 1n), Nat.sub(k, 1n), Nat.add(q, 24n), k)))
             == True{} : Bool} =
        NatProof.Nat.is_le_add_l(
          CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), Nat.mul(k, k)),
          CL.asum(k, Nat.sub(1n+q, 1n), Nat.sub(k, 1n), Nat.add(q, 24n), k),
          Nat.sub(1n+q, k), hB)
      +efuel : {Nat.add(q, 24n) == Nat.add(Nat.sub(q, 0n), 24n) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(z, 24n), q, Nat.sub(q, 0n),
          Equal.sym(Nat, Nat.sub(q, 0n), q, CL.sub_zero_r(q)))
      +h2 : {Nat.is_le(
               Nat.add(Nat.sub(1n+q, k),
                 CL.asum(k, Nat.sub(1n+q, 1n), Nat.sub(k, 1n), Nat.add(q, 24n), k)),
               Nat.add(Nat.sub(1n+q, k),
                 CL.asum(k, Nat.sub(1n+q, 1n), Nat.sub(k, 1n), Nat.add(Nat.sub(q, 0n), 24n), k)))
             == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(
          Nat.add(Nat.sub(1n+q, k),
            CL.asum(k, Nat.sub(1n+q, 1n), Nat.sub(k, 1n), Nat.add(q, 24n), k)),
          Nat.add(Nat.sub(1n+q, k),
            CL.asum(k, Nat.sub(1n+q, 1n), Nat.sub(k, 1n), Nat.add(q, 24n), k)),
          Nat.add(Nat.sub(1n+q, k),
            CL.asum(k, Nat.sub(1n+q, 1n), Nat.sub(k, 1n),
              Nat.add(Nat.sub(q, 0n), 24n), k)),
          Equal.cong(Nat, Nat,
            z => Nat.add(Nat.sub(1n+q, k),
              CL.asum(k, Nat.sub(1n+q, 1n), Nat.sub(k, 1n), z, k)), Nat.add(q, 24n),
            Nat.add(Nat.sub(q, 0n), 24n), efuel),
          NatProof.Nat.is_le_refl(Nat.add(Nat.sub(1n+q, k),
            CL.asum(k, Nat.sub(1n+q, 1n), Nat.sub(k, 1n), Nat.add(q, 24n), k))))
      NatProof.Nat.is_le_eq_l(
        Nat.add(Nat.sub(1n+q, k),
          CL.asum(k, Nat.sub(1n+q, 1n), Nat.sub(k, 1n),
            Nat.add(Nat.sub(1n+q, 1n), 24n), k)),
        Nat.add(Nat.sub(1n+q, k),
          CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), Nat.mul(k, k))),
        CL.A(k, 1n+q),
        Equal.sym(Nat, CL.A(k, 1n+q),
          Nat.add(Nat.sub(1n+q, k),
            CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), Nat.mul(k, k))), eA),
        NatProof.Nat.is_le_trans(
          Nat.add(Nat.sub(1n+q, k),
            CL.asum(k, 1n+q, 1n, Nat.add(q, 24n), Nat.mul(k, k))),
          Nat.add(Nat.sub(1n+q, k),
            CL.asum(k, Nat.sub(1n+q, 1n), Nat.sub(k, 1n), Nat.add(q, 24n), k)),
          Nat.add(Nat.sub(1n+q, k),
            CL.asum(k, Nat.sub(1n+q, 1n), Nat.sub(k, 1n),
              Nat.add(Nat.sub(1n+q, 1n), 24n), k)),
          h1, h2))

# ---------------------------------------------------------------------------
# The level sum of the whole against the level sums of a partition
# ---------------------------------------------------------------------------
#
# The table fact at `p` is `2p + A(p) - 1 <= fmin(p)`. The induction step reads
# the level sum of the whole against the level sums of the parts: with `A` the
# one-class sum and `B` the `k - 1`-class sum, `A(p1 + p2)` is at most one
# level of `A(p1 + p2)` plus the sums of `p1` and `p2`, because each level term
# of the total is bounded by the same level of the parts through `CL.lev_pt`.

# `(p - 1) - t = p - (1 + t)`.
def CL.sub_pred(+p: Nat, +t: Nat) ->
  {Nat.sub(Nat.sub(p, 1n), t) == Nat.sub(p, 1n+t) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+pp:
      Equal.trans(Nat, Nat.sub(Nat.sub(1n+pp, 1n), t), Nat.sub(pp, t),
        Nat.sub(1n+pp, 1n+t),
        Equal.cong(Nat, Nat, z => Nat.sub(z, t), Nat.sub(pp, 0n), pp,
          CL.sub_zero_r(pp)),
        {==})

# `p - t = 1 + (p - (1 + t))` above the first level of the subtraction.
def CL.sub_step(+p: Nat, +t: Nat,
    +h: {Nat.is_le(Nat.add(1n, t), p) == True{} : Bool}) ->
  {Nat.sub(p, t) == Nat.add(1n, Nat.sub(p, Nat.add(1n, t))) : Nat}:
  match p:
    case 0n:
      Empty.absurd(
        {Nat.sub(0n, t) == Nat.add(1n, Nat.sub(0n, Nat.add(1n, t))) : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+pp:
      match t:
        case 0n:
          Equal.sym(Nat, Nat.add(1n, Nat.sub(pp, 0n)), Nat.add(1n, pp),
            Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.sub(pp, 0n), pp,
              CL.sub_zero_r(pp)))
        case 1n+tp:
          CL.sub_step(pp, tp, h)

# `(p - 1) - (s - k) = (p - s) + (k - 1)` for `1 <= k <= s <= p`.
def CL.sub_shift(+k: Nat, +s: Nat, +p: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hks: {Nat.is_le(k, s) == True{} : Bool},
    +hsp: {Nat.is_le(s, p) == True{} : Bool}) ->
  {Nat.sub(Nat.sub(p, 1n), Nat.sub(s, k))
   == Nat.add(Nat.sub(p, s), Nat.sub(k, 1n)) : Nat}:
  match k:
    case 0n:
      Empty.absurd(
        {Nat.sub(Nat.sub(p, 1n), Nat.sub(s, 0n))
         == Nat.add(Nat.sub(p, s), Nat.sub(0n, 1n)) : Nat},
        Logic.Proof.false_ne_true(hk1))
    case 1n:
      match s:
        case 0n:
          Empty.absurd(
            {Nat.sub(Nat.sub(p, 1n), Nat.sub(0n, 1n))
             == Nat.add(Nat.sub(p, 0n), Nat.sub(1n, 1n)) : Nat},
            Logic.Proof.false_ne_true(hks))
        case 1n+sp:
          Equal.trans(Nat,
            Nat.sub(Nat.sub(p, 1n), Nat.sub(1n+sp, 1n)),
            Nat.sub(Nat.sub(p, 1n), sp),
            Nat.add(Nat.sub(p, 1n+sp), Nat.sub(1n, 1n)),
            Equal.cong(Nat, Nat, z => Nat.sub(Nat.sub(p, 1n), z),
              Nat.sub(sp, 0n), sp, CL.sub_zero_r(sp)),
            Equal.trans(Nat, Nat.sub(Nat.sub(p, 1n), sp),
              Nat.sub(p, 1n+sp),
              Nat.add(Nat.sub(p, 1n+sp), Nat.sub(1n, 1n)),
              CL.sub_pred(p, sp),
              Equal.sym(Nat,
                Nat.add(Nat.sub(p, 1n+sp), Nat.sub(1n, 1n)),
                Nat.sub(p, 1n+sp),
                NatProof.NatPrf.add_zero(Nat.sub(p, 1n+sp)))))
    case 1n+1n+kk:
      match s:
        case 0n:
          Empty.absurd(
            {Nat.sub(Nat.sub(p, 1n), Nat.sub(0n, 1n))
             == Nat.add(Nat.sub(p, 0n), Nat.sub(1n+1n+kk, 1n)) : Nat},
            Logic.Proof.false_ne_true(hks))
        case 1n+sp:
          +hk1b : {Nat.is_le(1n, 1n+kk) == True{} : Bool} =
            NatProof.Nat.is_le_zero_l(kk)
          +hle1 : {Nat.is_le(sp, 1n+sp) == True{} : Bool} =
            NatProof.Nat.is_le_of_lt(sp, 1n+sp,
              NatProof.Nat.is_lt_succ_self(sp))
          +hsp2 : {Nat.is_le(sp, p) == True{} : Bool} =
            NatProof.Nat.is_le_trans(sp, 1n+sp, p, hle1, hsp)
          +ih : {Nat.sub(Nat.sub(p, 1n), Nat.sub(sp, 1n+kk))
                 == Nat.add(Nat.sub(p, sp), Nat.sub(1n+kk, 1n)) : Nat} =
            CL.sub_shift(1n+kk, sp, p, hk1b, hks, hsp2)
          +h2 : {Nat.sub(p, sp) == Nat.add(1n, Nat.sub(p, 1n+sp)) : Nat} =
            CL.sub_step(p, sp, hsp)
          +e2 : {Nat.add(Nat.sub(p, sp), kk)
                 == Nat.add(Nat.add(1n, Nat.sub(p, 1n+sp)), kk) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.add(z, kk),
              Nat.sub(p, sp), Nat.add(1n, Nat.sub(p, 1n+sp)), h2)
          +e3 : {Nat.add(Nat.add(1n, Nat.sub(p, 1n+sp)), kk)
                 == Nat.add(1n, Nat.add(Nat.sub(p, 1n+sp), kk)) : Nat} =
            {==}
          +e4 : {Nat.add(Nat.sub(p, 1n+sp), 1n+kk)
                 == Nat.add(1n, Nat.add(Nat.sub(p, 1n+sp), kk)) : Nat} =
            NatProof.NatPrf.add_succ(Nat.sub(p, 1n+sp), kk)
          Equal.trans(Nat,
            Nat.sub(Nat.sub(p, 1n), Nat.sub(1n+sp, 1n+1n+kk)),
            Nat.add(Nat.sub(p, sp), kk),
            Nat.add(Nat.sub(p, 1n+sp), Nat.sub(1n+1n+kk, 1n)),
            Equal.trans(Nat,
              Nat.sub(Nat.sub(p, 1n), Nat.sub(1n+sp, 1n+1n+kk)),
              Nat.add(Nat.sub(p, sp), Nat.sub(1n+kk, 1n)),
              Nat.add(Nat.sub(p, sp), kk), ih,
              Equal.cong(Nat, Nat, z => Nat.add(Nat.sub(p, sp), z),
                Nat.sub(kk, 0n), kk, CL.sub_zero_r(kk))),
            Equal.trans(Nat,
              Nat.add(Nat.sub(p, sp), kk),
              Nat.add(Nat.add(1n, Nat.sub(p, 1n+sp)), kk),
              Nat.add(Nat.sub(p, 1n+sp), Nat.sub(1n+1n+kk, 1n)),
              e2,
              Equal.trans(Nat,
                Nat.add(Nat.add(1n, Nat.sub(p, 1n+sp)), kk),
                Nat.add(Nat.sub(p, 1n+sp), 1n+kk),
                Nat.add(Nat.sub(p, 1n+sp), Nat.sub(1n+1n+kk, 1n)),
                Equal.sym(Nat,
                  Nat.add(Nat.sub(p, 1n+sp), 1n+kk),
                  Nat.add(Nat.add(1n, Nat.sub(p, 1n+sp)), kk), e4),
                {==})))

# One level, shifted by one power: the one-class term of the total is below
# the one-class term of the first part plus the `k - 1`-class term of the
# second when the total is the sum of the parts.
def CL.lev_part(+t: Nat, +u: Nat, +k: Nat, +s: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(t, u), Nat.mul(k, s)),
             Nat.add(Nat.sub(t, s),
               Nat.sub(u, Nat.mul(Nat.sub(k, 1n), s)))) == True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {Nat.is_le(Nat.sub(Nat.add(t, u), Nat.mul(0n, s)),
                   Nat.add(Nat.sub(t, s),
                     Nat.sub(u, Nat.mul(Nat.sub(0n, 1n), s)))) == True{} : Bool},
        Logic.Proof.false_ne_true(hk))
    case 1n+kp:
      +X : Nat = Nat.add(s, Nat.mul(kp, s))
      +Y : Nat = Nat.add(Nat.sub(t, s), Nat.sub(u, Nat.mul(kp, s)))
      +e2 : {Nat.mul(1n+kp, s) == X : Nat} = {==}
      +h1 : {Nat.is_le(Nat.sub(Nat.add(u, t), X), Y) == True{} : Bool} =
        CL.lev_pt(u, t, kp, s)
      +h2 : {Nat.is_le(Nat.sub(Nat.add(t, u), X), Y) == True{} : Bool} =
        CL.le_l(Nat.sub(Nat.add(u, t), X), Nat.sub(Nat.add(t, u), X), Y,
          Equal.cong(Nat, Nat, z => Nat.sub(z, X), Nat.add(u, t),
            Nat.add(t, u),
            Equal.sym(Nat, Nat.add(t, u), Nat.add(u, t),
              NatProof.NatPrf.add_comm(t, u))), h1)
      +Yg : Nat = Nat.add(Nat.sub(t, s),
        Nat.sub(u, Nat.mul(Nat.sub(kp, 0n), s)))
      +hY : {Y == Yg : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(Nat.sub(t, s), Nat.sub(u, z)),
          Nat.mul(kp, s), Nat.mul(Nat.sub(kp, 0n), s),
          Equal.cong(Nat, Nat, z => Nat.mul(z, s), kp, Nat.sub(kp, 0n),
            Equal.sym(Nat, Nat.sub(kp, 0n), kp, CL.sub_zero_r(kp))))
      +h3 : {Nat.is_le(Nat.sub(Nat.add(t, u), X), Yg) == True{} : Bool} =
        CL.le_r(Nat.sub(Nat.add(t, u), X), Y, Yg, hY, h2)
      CL.le_l(Nat.sub(Nat.add(t, u), X), Nat.sub(Nat.add(t, u), Nat.mul(1n+kp, s)),
        Yg,
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(t, u), z), X,
          Nat.mul(1n+kp, s), Equal.sym(Nat, Nat.mul(1n+kp, s), X, e2)), h3)

# The level sum of the whole is at most the level sums of a split of it.
def CL.asum_part(+k: Nat, +p1: Nat, +p2: Nat, +fuel: Nat, +pow: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool}) ->
  {Nat.is_le(CL.asum(k, Nat.add(p1, p2), 1n, fuel, Nat.mul(pow, k)),
             Nat.add(CL.asum(k, p1, 1n, fuel, pow),
               CL.asum(k, p2, Nat.sub(k, 1n), fuel, pow))) == True{} : Bool}:
  match fuel:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+f:
      +pw : Nat = Nat.mul(pow, k)
      +ih : {Nat.is_le(CL.asum(k, Nat.add(p1, p2), 1n, f, Nat.mul(pw, k)),
                       Nat.add(CL.asum(k, p1, 1n, f, pw),
                         CL.asum(k, p2, Nat.sub(k, 1n), f, pw)))
             == True{} : Bool} =
        CL.asum_part(k, p1, p2, f, pw, hk)
      +hhead : {Nat.is_le(Nat.sub(Nat.add(p1, p2), Nat.mul(k, pow)),
                          Nat.add(Nat.sub(p1, pow),
                            Nat.sub(p2, Nat.mul(Nat.sub(k, 1n), pow))))
                == True{} : Bool} =
        CL.lev_part(p1, p2, k, pow, hk)
      +hL : Nat = Nat.sub(Nat.add(p1, p2), Nat.mul(1n, pw))
      +hR : Nat = Nat.add(Nat.sub(p1, Nat.mul(1n, pow)),
                    Nat.sub(p2, Nat.mul(Nat.sub(k, 1n), pow)))
      +tL : Nat = CL.asum(k, Nat.add(p1, p2), 1n, f, Nat.mul(pw, k))
      +tR : Nat = Nat.add(CL.asum(k, p1, 1n, f, pw),
                    CL.asum(k, p2, Nat.sub(k, 1n), f, pw))
      +hheadB : {Nat.is_le(Nat.sub(Nat.add(p1, p2), pw),
                           Nat.add(Nat.sub(p1, pow),
                             Nat.sub(p2, Nat.mul(Nat.sub(k, 1n), pow))))
                 == True{} : Bool} =
        CL.le_l(Nat.sub(Nat.add(p1, p2), Nat.mul(k, pow)),
          Nat.sub(Nat.add(p1, p2), pw),
          Nat.add(Nat.sub(p1, pow),
            Nat.sub(p2, Nat.mul(Nat.sub(k, 1n), pow))),
          Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(p1, p2), z),
            Nat.mul(k, pow), pw, CB.CB.mul_comm(k, pow)),
          hhead)
      +hhead2 : {Nat.is_le(Nat.sub(Nat.add(p1, p2), pw), hR) == True{} : Bool} =
        CL.le_r(Nat.sub(Nat.add(p1, p2), pw),
          Nat.add(Nat.sub(p1, pow), Nat.sub(p2, Nat.mul(Nat.sub(k, 1n), pow))),
          hR,
          Equal.cong(Nat, Nat,
            z => Nat.add(Nat.sub(p1, z),
              Nat.sub(p2, Nat.mul(Nat.sub(k, 1n), pow))),
            pow, Nat.mul(1n, pow),
            Equal.sym(Nat, Nat.mul(1n, pow), pow,
              CB.CB.mul_one_l(pow))),
          hheadB)
      +hcomb : {Nat.is_le(Nat.add(Nat.sub(Nat.add(p1, p2), pw), tL),
                         Nat.add(hR, tR)) == True{} : Bool} =
        CB.CB.is_le_add(Nat.sub(Nat.add(p1, p2), pw), hR, tL, tR, hhead2, ih)
      +e4 : {Nat.add(hR, tR)
             == Nat.add(Nat.add(Nat.sub(p1, Nat.mul(1n, pow)),
                 CL.asum(k, p1, 1n, f, pw)),
               Nat.add(Nat.sub(p2, Nat.mul(Nat.sub(k, 1n), pow)),
                 CL.asum(k, p2, Nat.sub(k, 1n), f, pw))) : Nat} =
        CB.CB.add4(Nat.sub(p1, Nat.mul(1n, pow)), Nat.sub(p2, Nat.mul(Nat.sub(k, 1n), pow)),
          CL.asum(k, p1, 1n, f, pw), CL.asum(k, p2, Nat.sub(k, 1n), f, pw))
      +eL : {Nat.add(hL, tL) == Nat.add(Nat.sub(Nat.add(p1, p2), pw), tL) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(z, tL), hL,
          Nat.sub(Nat.add(p1, p2), pw),
          Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(p1, p2), z),
            Nat.mul(1n, pw), pw, CB.CB.mul_one_l(pw)))
      CL.le_r(Nat.add(hL, tL), Nat.add(hR, tR),
        Nat.add(Nat.add(Nat.sub(p1, Nat.mul(1n, pow)),
            CL.asum(k, p1, 1n, f, pw)),
          Nat.add(Nat.sub(p2, Nat.mul(Nat.sub(k, 1n), pow)),
            CL.asum(k, p2, Nat.sub(k, 1n), f, pw))),
        e4,
        CL.le_l(Nat.add(Nat.sub(Nat.add(p1, p2), pw), tL), Nat.add(hL, tL),
          Nat.add(hR, tR), Equal.sym(Nat, Nat.add(hL, tL),
            Nat.add(Nat.sub(Nat.add(p1, p2), pw), tL), eL), hcomb))

# The smaller of two numbers is above a common lower bound.
def CL.min_ge(a: Nat, b: Nat, c: Nat,
    +ha: {Nat.is_le(c, a) == True{} : Bool},
    +hb: {Nat.is_le(c, b) == True{} : Bool}) ->
  {Nat.is_le(c, Nat.min(a, b)) == True{} : Bool}:
  match a b:
    case 0n _:
      ha
    case 1n+ap 0n:
      hb
    case 1n+ap 1n+bp:
      match c:
        case 0n:
          NatProof.Nat.is_le_zero_l(1n+Nat.min(ap, bp))
        case 1n+cp:
          CL.min_ge(ap, bp, cp, ha, hb)

# The level sum at the model's fuel, split at its first level.
def CL.A_split(+k: Nat, +n: Nat) ->
  {CL.A(k, n) == Nat.add(Nat.sub(n, k),
     CL.asum(k, n, 1n, Nat.add(n, 23n), Nat.mul(k, k))) : Nat}:
  +AS : Nat = CL.asum(k, n, 1n, Nat.add(n, 23n), Nat.mul(k, k))
  +e0 : {Nat.add(n, 24n) == Nat.add(1n, Nat.add(n, 23n)) : Nat} =
    NatProof.NatPrf.add_succ(n, 23n)
  +e1 : {CL.asum(k, n, 1n, Nat.add(1n, Nat.add(n, 23n)), k)
         == Nat.add(Nat.sub(n, Nat.mul(1n, k)), AS) : Nat} = {==}
  +e2 : {Nat.sub(n, Nat.mul(1n, k)) == Nat.sub(n, k) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.sub(n, z), Nat.mul(1n, k), k,
      CB.CB.mul_one_l(k))
  Equal.trans(Nat, CL.A(k, n),
    CL.asum(k, n, 1n, Nat.add(1n, Nat.add(n, 23n)), k),
    Nat.add(Nat.sub(n, k), AS),
    Equal.cong(Nat, Nat, z => CL.asum(k, n, 1n, z, k),
      Nat.add(n, 24n), Nat.add(1n, Nat.add(n, 23n)), e0),
    Equal.trans(Nat,
      CL.asum(k, n, 1n, Nat.add(1n, Nat.add(n, 23n)), k),
      Nat.add(Nat.sub(n, Nat.mul(1n, k)), AS),
      Nat.add(Nat.sub(n, k), AS), e1,
      Equal.cong(Nat, Nat, z => Nat.add(z, AS),
        Nat.sub(n, Nat.mul(1n, k)), Nat.sub(n, k), e2)))

# Below the first level of the table the level sum is exactly `n - k`.
def CL.A_eq(+k: Nat, +n: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hn: {Nat.is_le(n, Nat.mul(k, k)) == True{} : Bool}) ->
  {CL.A(k, n) == Nat.sub(n, k) : Nat}:
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +hsplit : {CL.A(k, n) == Nat.add(Nat.sub(n, k),
              CL.asum(k, n, 1n, Nat.add(n, 23n), Nat.mul(k, k))) : Nat} =
    CL.A_split(k, n)
  +AS : Nat = CL.asum(k, n, 1n, Nat.add(n, 23n), Nat.mul(k, k))
  +h1 : {Nat.is_le(n, Nat.mul(1n, Nat.mul(k, k))) == True{} : Bool} =
    CL.le_r(n, Nat.mul(k, k), Nat.mul(1n, Nat.mul(k, k)),
      Equal.sym(Nat, Nat.mul(1n, Nat.mul(k, k)), Nat.mul(k, k),
        CB.CB.mul_one_l(Nat.mul(k, k))), hn)
  +hz : {AS == 0n : Nat} =
    CL.asum_zero(k, n, 1n, Nat.add(n, 23n), Nat.mul(k, k), h1, {==}, hk1)
  Equal.trans(Nat, CL.A(k, n), Nat.add(Nat.sub(n, k), AS), Nat.sub(n, k),
    hsplit,
    Equal.trans(Nat, Nat.add(Nat.sub(n, k), AS),
      Nat.add(Nat.sub(n, k), 0n), Nat.sub(n, k),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.sub(n, k), z), AS, 0n, hz),
      NatProof.NatPrf.add_zero(Nat.sub(n, k))))

# ---------------------------------------------------------------------------
# The threshold of the fill branch in the shape the case split uses
# ---------------------------------------------------------------------------
#
# `CL.cap_forest` and the fill case split compare the candidate count with
# `B.forest_bound`'s threshold `roots * (k * k - k + 1) + 1` at one root. The
# clean form is `k * k - k + 2`.

def CL.thresh_eq(+k: Nat) ->
  {Nat.add(Nat.mul(1n, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)
   == Nat.add(Nat.sub(Nat.mul(k, k), k), 1n+1n) : Nat}:
  +S : Nat = Nat.sub(Nat.mul(k, k), k)
  +X : Nat = Nat.add(S, 1n)
  +e1 : {Nat.mul(1n, X) == Nat.add(X, 0n) : Nat} = {==}
  +e2 : {Nat.add(Nat.mul(1n, X), 1n) == Nat.add(X, 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, 1n), Nat.mul(1n, X), X,
      Equal.trans(Nat, Nat.mul(1n, X), Nat.add(X, 0n), X, e1,
        NatProof.NatPrf.add_zero(X)))
  Equal.trans(Nat,
    Nat.add(Nat.mul(1n, X), 1n),
    Nat.add(X, 1n),
    Nat.add(S, 1n+1n),
    e2,
    Equal.trans(Nat, Nat.add(X, 1n), Nat.add(Nat.add(S, 1n), 1n),
      Nat.add(S, 1n+1n), {==}, NatProof.NatPrf.add_assoc(S, 1n, 1n)))

# Twice a number is the sum with itself.
def CL.mul2(+a: Nat) -> {Nat.mul(2n, a) == Nat.add(a, a) : Nat}:
  Equal.trans(Nat, Nat.mul(2n, a), Nat.add(a, Nat.add(a, 0n)),
    Nat.add(a, a), {==},
    Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(a, 0n), a,
      NatProof.NatPrf.add_zero(a)))

# `A(k, n)` is `n - k` up to the threshold of the level sum.
def CL.A_two(+k: Nat, +n: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hn: {Nat.is_le(n, Nat.mul(k, k)) == True{} : Bool}) ->
  {CL.A(k, n) == Nat.sub(n, k) : Nat}:
  CL.A_eq(k, n, hk, hn)

# ---------------------------------------------------------------------------
# The fill branch at one root
# ---------------------------------------------------------------------------
#
# `B.all_candidates_fill(m, 1, k)` is the engine's estimate in the fill branch:
# a level of depth `d` holds `(k-1)^(d-1)` candidates and adds `d` per candidate
# it holds. Up to the threshold `k*k - k + 2` the loop stops at the fourth level
# at the latest, so the value is `2m - 1` while `m <= k` and
# `1 + 2(k-1) + 3(m-k)` after that. These lemmas unfold the loop one level at a
# time.

# One level of the fill loop that is not the last: the loop pays for the level's
# capacity, shrinks the remaining candidates and moves to the next level.
def CL.fillS(+f: Nat, +rem: Nat, +depth: Nat, +cap: Nat, +cost: Nat,
    +k: Nat, le: Bool, +e: {le == False{} : Bool},
    nx: Bool,
    +enx: {nx == Nat.is_le(Nat.sub(rem, cap),
              Nat.mul(cap, Nat.sub(k, 1n))) : Bool}) ->
  {B.all_fill_go(1n+f, rem, depth, cap, cost, k, le)
   == B.all_fill_go(f, Nat.sub(rem, cap), Nat.add(depth, 1n),
        Nat.mul(cap, Nat.sub(k, 1n)), Nat.add(cost, Nat.mul(cap, depth)), k, nx)
   : Nat}:
  match le:
    case True{}:
      Empty.absurd(
        {B.all_fill_go(1n+f, rem, depth, cap, cost, k, True{})
         == B.all_fill_go(f, Nat.sub(rem, cap), Nat.add(depth, 1n),
              Nat.mul(cap, Nat.sub(k, 1n)),
              Nat.add(cost, Nat.mul(cap, depth)), k, nx) : Nat},
        Logic.Proof.true_ne_false(e))
    case False{}:
      Equal.cong(Bool, Nat,
        z => B.all_fill_go(f, Nat.sub(rem, cap), Nat.add(depth, 1n),
               Nat.mul(cap, Nat.sub(k, 1n)),
               Nat.add(cost, Nat.mul(cap, depth)), k, z),
        Nat.is_le(Nat.sub(rem, cap), Nat.mul(cap, Nat.sub(k, 1n))), nx,
        Equal.sym(Bool, nx,
          Nat.is_le(Nat.sub(rem, cap), Nat.mul(cap, Nat.sub(k, 1n))), enx))

# The last level of the fill loop: the remaining candidates fit, so the loop
# stops after paying for them.
def CL.fillT(+f: Nat, +rem: Nat, +depth: Nat, +cap: Nat, +cost: Nat,
    +k: Nat, le: Bool, +e: {le == True{} : Bool}) ->
  {B.all_fill_go(1n+f, rem, depth, cap, cost, k, le)
   == Nat.add(cost, Nat.mul(rem, depth)) : Nat}:
  match le:
    case True{}:
      {==}
    case False{}:
      Empty.absurd(
        {B.all_fill_go(1n+f, rem, depth, cap, cost, k, False{})
         == Nat.add(cost, Nat.mul(rem, depth)) : Nat},
        Logic.Proof.false_ne_true(e))

# At least two is above one.
def CL.two_le_pred_false(n: Nat,
    +h: {Nat.is_le(2n, n) == True{} : Bool}) ->
  {Nat.is_le(n, 1n) == False{} : Bool}:
  match n:
    case 0n:
      Empty.absurd({Nat.is_le(0n, 1n) == False{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+np:
      match np:
        case 0n:
          Empty.absurd({Nat.is_le(1n, 1n) == False{} : Bool},
            Logic.Proof.false_ne_true(h))
        case 1n+mp:
          {==}

# `(n + n) - 1 = n + (n - 1)` for `n >= 1`.
def CL.two_n_pred(+n: Nat, +h: {Nat.is_le(1n, n) == True{} : Bool}) ->
  {Nat.sub(Nat.add(n, n), 1n) == Nat.add(n, Nat.sub(n, 1n)) : Nat}:
  match n:
    case 0n:
      Empty.absurd({Nat.sub(Nat.add(0n, 0n), 1n)
                    == Nat.add(0n, Nat.sub(0n, 1n)) : Nat},
                   Logic.Proof.false_ne_true(h))
    case 1n+np:
      +e2 : {Nat.sub(Nat.add(1n+np, 1n+np), 1n)
             == Nat.sub(1n+Nat.add(np, 1n+np), 1n) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Nat.add(1n+np, 1n+np),
          1n+Nat.add(np, 1n+np), {==})
      +e3 : {Nat.sub(1n+Nat.add(np, 1n+np), 1n)
             == Nat.add(np, 1n+np) : Nat} =
        CL.sub_one(Nat.add(np, 1n+np))
      +e4 : {Nat.add(np, 1n+np) == Nat.add(1n+np, np) : Nat} =
        NatProof.NatPrf.add_comm(np, 1n+np)
      Equal.trans(Nat, Nat.sub(Nat.add(1n+np, 1n+np), 1n),
        Nat.add(1n+np, np), Nat.add(1n+np, Nat.sub(1n+np, 1n)),
        Equal.trans(Nat, Nat.sub(Nat.add(1n+np, 1n+np), 1n),
          Nat.add(np, 1n+np), Nat.add(1n+np, np),
          Equal.trans(Nat, Nat.sub(Nat.add(1n+np, 1n+np), 1n),
            Nat.sub(1n+Nat.add(np, 1n+np), 1n), Nat.add(np, 1n+np), e2, e3),
          e4),
        Equal.sym(Nat, Nat.add(1n+np, Nat.sub(np, 0n)), Nat.add(1n+np, np),
          Equal.cong(Nat, Nat, z => Nat.add(1n+np, z), Nat.sub(np, 0n), np,
            CL.sub_zero_r(np))))

# `a <= b` gives `a - 1 <= b - 1` above one.
def CL.pred_le(+a: Nat, +b: Nat,
    +ha: {Nat.is_le(1n, a) == True{} : Bool},
    +hb: {Nat.is_le(1n, b) == True{} : Bool},
    +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, 1n), Nat.sub(b, 1n)) == True{} : Bool}:
  match a:
    case 0n:
      Empty.absurd({Nat.is_le(Nat.sub(0n, 1n), Nat.sub(b, 1n)) == True{} : Bool},
        Logic.Proof.false_ne_true(ha))
    case 1n+ap:
      match b:
        case 0n:
          Empty.absurd(
            {Nat.is_le(Nat.sub(1n+ap, 1n), Nat.sub(0n, 1n)) == True{} : Bool},
            Logic.Proof.false_ne_true(hb))
        case 1n+bp:
          +s1 : {Nat.is_le(Nat.sub(1n+ap, 1n), Nat.sub(1n+bp, 1n))
                 == Nat.is_le(ap, bp) : Bool} =
            Equal.trans(Bool,
              Nat.is_le(Nat.sub(1n+ap, 1n), Nat.sub(1n+bp, 1n)),
              Nat.is_le(ap, Nat.sub(1n+bp, 1n)), Nat.is_le(ap, bp),
              Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.sub(1n+bp, 1n)),
                Nat.sub(1n+ap, 1n), ap, CL.sub_one(ap)),
              Equal.cong(Nat, Bool, z => Nat.is_le(ap, z),
                Nat.sub(1n+bp, 1n), bp, CL.sub_one(bp)))
          Equal.trans(Bool,
            Nat.is_le(Nat.sub(1n+ap, 1n), Nat.sub(1n+bp, 1n)),
            Nat.is_le(ap, bp), True{}, s1, h)

# In the fill branch below the first threshold the value is `2n - 1`.
def CL.fillA(+k: Nat, +n: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hn2: {Nat.is_le(2n, n) == True{} : Bool},
    +hnk: {Nat.is_le(n, k) == True{} : Bool}) ->
  {B.all_candidates_fill(n, 1n, k) == Nat.sub(Nat.mul(2n, n), 1n) : Nat}:
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +hn1 : {Nat.is_le(1n, n) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, n, {==}, hn2)
  +e1 : {Nat.is_le(n, 1n) == False{} : Bool} =
    CL.two_le_pred_false(n, hn2)
  +e2a : {Nat.is_le(Nat.sub(n, 1n), Nat.mul(1n, Nat.sub(k, 1n)))
          == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.sub(n, 1n), Nat.mul(1n, Nat.sub(k, 1n))),
      Nat.is_le(Nat.sub(n, 1n), Nat.sub(k, 1n)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(Nat.sub(n, 1n), z),
        Nat.mul(1n, Nat.sub(k, 1n)), Nat.sub(k, 1n),
        CB.CB.mul_one_l(Nat.sub(k, 1n))),
      CL.pred_le(n, k, hn1, hk1, hnk))
  +x1 : Nat = B.all_fill_go(31n, Nat.sub(n, 1n), 2n,
    Nat.mul(1n, Nat.sub(k, 1n)), Nat.add(0n, Nat.mul(1n, 1n)), k,
    Nat.is_le(Nat.sub(n, 1n), Nat.mul(1n, Nat.sub(k, 1n))))
  +s1 : {B.all_fill_go(32n, n, 1n, 1n, 0n, k, Nat.is_le(n, 1n)) == x1 : Nat} =
    CL.fillS(31n, n, 1n, 1n, 0n, k, Nat.is_le(n, 1n), e1,
      Nat.is_le(Nat.sub(n, 1n), Nat.mul(1n, Nat.sub(k, 1n))), {==})
  +s2 : {x1 == Nat.add(Nat.add(0n, Nat.mul(1n, 1n)),
                       Nat.mul(Nat.sub(n, 1n), 2n)) : Nat} =
    CL.fillT(30n, Nat.sub(n, 1n), 2n, Nat.mul(1n, Nat.sub(k, 1n)),
      Nat.add(0n, Nat.mul(1n, 1n)), k,
      Nat.is_le(Nat.sub(n, 1n), Nat.mul(1n, Nat.sub(k, 1n))), e2a)
  +s3 : {Nat.add(Nat.add(0n, Nat.mul(1n, 1n)), Nat.mul(Nat.sub(n, 1n), 2n))
         == Nat.add(1n, Nat.mul(Nat.sub(n, 1n), 2n)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(Nat.sub(n, 1n), 2n)),
      Nat.add(0n, Nat.mul(1n, 1n)), 1n,
      Equal.trans(Nat, Nat.add(0n, Nat.mul(1n, 1n)), Nat.mul(1n, 1n), 1n,
        CL.add_zero_l(Nat.mul(1n, 1n)), CB.CB.mul_one_l(1n)))
  +s4 : {Nat.mul(Nat.sub(n, 1n), 2n)
         == Nat.add(Nat.sub(n, 1n), Nat.sub(n, 1n)) : Nat} =
    Equal.trans(Nat, Nat.mul(Nat.sub(n, 1n), 2n),
      Nat.mul(2n, Nat.sub(n, 1n)), Nat.add(Nat.sub(n, 1n), Nat.sub(n, 1n)),
      CB.CB.mul_comm(Nat.sub(n, 1n), 2n), CL.mul2(Nat.sub(n, 1n)))
  +s5 : {Nat.add(1n, Nat.mul(Nat.sub(n, 1n), 2n))
         == Nat.add(1n, Nat.add(Nat.sub(n, 1n), Nat.sub(n, 1n))) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.mul(Nat.sub(n, 1n), 2n),
      Nat.add(Nat.sub(n, 1n), Nat.sub(n, 1n)), s4)
  +s6 : {Nat.add(1n, Nat.add(Nat.sub(n, 1n), Nat.sub(n, 1n)))
         == Nat.add(Nat.add(1n, Nat.sub(n, 1n)), Nat.sub(n, 1n)) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(1n, Nat.sub(n, 1n)), Nat.sub(n, 1n)),
      Nat.add(1n, Nat.add(Nat.sub(n, 1n), Nat.sub(n, 1n))),
      NatProof.NatPrf.add_assoc(1n, Nat.sub(n, 1n), Nat.sub(n, 1n)))
  +s7 : {Nat.add(Nat.add(1n, Nat.sub(n, 1n)), Nat.sub(n, 1n))
         == Nat.add(n, Nat.sub(n, 1n)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, Nat.sub(n, 1n)),
      Nat.add(1n, Nat.sub(n, 1n)), n,
      CT.CT.nat_add_sub_of_le(n, 1n, hn1))
  +s8 : {Nat.add(n, Nat.sub(n, 1n))
         == Nat.sub(Nat.add(n, n), 1n) : Nat} =
    Equal.sym(Nat, Nat.sub(Nat.add(n, n), 1n),
      Nat.add(n, Nat.sub(n, 1n)), CL.two_n_pred(n, hn1))
  +s9 : {Nat.sub(Nat.add(n, n), 1n) == Nat.sub(Nat.mul(2n, n), 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Nat.add(n, n), Nat.mul(2n, n),
      Equal.sym(Nat, Nat.mul(2n, n), Nat.add(n, n), CL.mul2(n)))
  +hAG : {Nat.add(Nat.add(0n, Nat.mul(1n, 1n)),
                 Nat.mul(Nat.sub(n, 1n), 2n))
          == Nat.sub(Nat.mul(2n, n), 1n) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(0n, Nat.mul(1n, 1n)), Nat.mul(Nat.sub(n, 1n), 2n)),
      Nat.add(1n, Nat.mul(Nat.sub(n, 1n), 2n)),
      Nat.sub(Nat.mul(2n, n), 1n),
      s3,
      Equal.trans(Nat, Nat.add(1n, Nat.mul(Nat.sub(n, 1n), 2n)),
        Nat.add(1n, Nat.add(Nat.sub(n, 1n), Nat.sub(n, 1n))),
        Nat.sub(Nat.mul(2n, n), 1n), s5,
        Equal.trans(Nat,
          Nat.add(1n, Nat.add(Nat.sub(n, 1n), Nat.sub(n, 1n))),
          Nat.add(Nat.add(1n, Nat.sub(n, 1n)), Nat.sub(n, 1n)),
          Nat.sub(Nat.mul(2n, n), 1n), s6,
          Equal.trans(Nat,
            Nat.add(Nat.add(1n, Nat.sub(n, 1n)), Nat.sub(n, 1n)),
            Nat.add(n, Nat.sub(n, 1n)),
            Nat.sub(Nat.mul(2n, n), 1n), s7,
            Equal.trans(Nat, Nat.add(n, Nat.sub(n, 1n)),
              Nat.sub(Nat.add(n, n), 1n), Nat.sub(Nat.mul(2n, n), 1n),
              s8, s9)))))
  Equal.trans(Nat, B.all_candidates_fill(n, 1n, k),
    Nat.add(Nat.add(0n, Nat.mul(1n, 1n)), Nat.mul(Nat.sub(n, 1n), 2n)),
    Nat.sub(Nat.mul(2n, n), 1n),
    Equal.trans(Nat, B.all_candidates_fill(n, 1n, k), x1,
      Nat.add(Nat.add(0n, Nat.mul(1n, 1n)), Nat.mul(Nat.sub(n, 1n), 2n)),
      s1, s2),
    hAG)
def CL.le_false_of_lt(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_le(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_le(0n, 0n) == False{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(0n, 1n+ap) == False{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      CL.le_false_of_lt(ap, bp, h)

def CL.one_add_pred(+a: Nat,
    +h: {Nat.is_le(1n, a) == True{} : Bool}) ->
  {Nat.add(1n, Nat.sub(a, 1n)) == a : Nat}:
  match a:
    case 0n:
      Empty.absurd({Nat.add(1n, Nat.sub(0n, 1n)) == 0n : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+ap:
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.sub(ap, 0n), ap,
        CL.sub_zero_r(ap))

# `(n - 1) - (k - 1) = n - k` above one.

def CL.sub_sub_one(+n: Nat, +k: Nat,
    +h: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {Nat.sub(Nat.sub(n, 1n), Nat.sub(k, 1n)) == Nat.sub(n, k) : Nat}:
  match k:
    case 0n:
      Empty.absurd(
        {Nat.sub(Nat.sub(n, 1n), Nat.sub(0n, 1n)) == Nat.sub(n, 0n) : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+kp:
      Equal.trans(Nat, Nat.sub(Nat.sub(n, 1n), Nat.sub(kp, 0n)),
        Nat.sub(Nat.sub(n, 1n), kp), Nat.sub(n, 1n+kp),
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.sub(n, 1n), z),
          Nat.sub(kp, 0n), kp, CL.sub_zero_r(kp)),
        Equal.sym(Nat, Nat.sub(n, 1n+kp), Nat.sub(Nat.sub(n, 1n), kp),
          CL.sub_one_add(n, kp)))

# `(a - b) * c = a*c - b*c`.

def CL.mul_sub(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.mul(Nat.sub(a, b), c)
   == Nat.sub(Nat.mul(a, c), Nat.mul(b, c)) : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      Equal.sym(Nat, Nat.sub(Nat.add(c, Nat.mul(ap, c)), 0n),
        Nat.add(c, Nat.mul(ap, c)),
        CL.sub_zero_r(Nat.add(c, Nat.mul(ap, c))))
    case 1n+ap 1n+bp:
      +ih : {Nat.mul(Nat.sub(ap, bp), c)
             == Nat.sub(Nat.mul(ap, c), Nat.mul(bp, c)) : Nat} =
        CL.mul_sub(ap, bp, c)
      Equal.trans(Nat, Nat.mul(Nat.sub(ap, bp), c),
        Nat.sub(Nat.mul(ap, c), Nat.mul(bp, c)),
        Nat.sub(Nat.mul(1n+ap, c), Nat.mul(1n+bp, c)),
        ih,
        Equal.sym(Nat, Nat.sub(Nat.add(c, Nat.mul(ap, c)),
            Nat.add(c, Nat.mul(bp, c))),
          Nat.sub(Nat.mul(ap, c), Nat.mul(bp, c)),
          CL.sub_cancel_l(c, Nat.mul(ap, c), Nat.mul(bp, c))))

# `1 + (a - 2) = a - 1` above two.

def CL.add_one_sub_two(+a: Nat,
    +h: {Nat.is_le(2n, a) == True{} : Bool}) ->
  {Nat.add(1n, Nat.sub(a, 2n)) == Nat.sub(a, 1n) : Nat}:
  match a:
    case 0n:
      Empty.absurd({Nat.add(1n, Nat.sub(0n, 2n)) == Nat.sub(0n, 1n) : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n:
      Empty.absurd({Nat.add(1n, Nat.sub(1n, 2n)) == Nat.sub(1n, 1n) : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+1n:
      {==}
    case 1n+1n+1n+ap:
      {==}

# `(a - 1) + b = (a + b) - 1` above one.

def CL.sub_one_add_r(+a: Nat, +b: Nat,
    +h: {Nat.is_le(1n, a) == True{} : Bool}) ->
  {Nat.add(Nat.sub(a, 1n), b) == Nat.sub(Nat.add(a, b), 1n) : Nat}:
  match a:
    case 0n:
      Empty.absurd({Nat.add(Nat.sub(0n, 1n), b) == Nat.sub(Nat.add(0n, b), 1n)
                    : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+ap:
      Equal.trans(Nat, Nat.add(Nat.sub(ap, 0n), b), Nat.add(ap, b),
        Nat.sub(Nat.add(ap, b), 0n),
        Equal.cong(Nat, Nat, z => Nat.add(z, b), Nat.sub(ap, 0n), ap,
          CL.sub_zero_r(ap)),
        Equal.sym(Nat, Nat.sub(Nat.add(ap, b), 0n), Nat.add(ap, b),
          CL.sub_zero_r(Nat.add(ap, b))))

# `c + (a - b) = (c + a) - b` for `b <= a`.

def CL.add_sub_swap(+a: Nat, +b: Nat, +c: Nat,
    +h: {Nat.is_le(b, a) == True{} : Bool}) ->
  {Nat.add(c, Nat.sub(a, b)) == Nat.sub(Nat.add(c, a), b) : Nat}:
  match a:
    case 0n:
      match b:
        case 0n:
          Equal.sym(Nat, Nat.sub(Nat.add(c, 0n), 0n), Nat.add(c, 0n),
            CL.sub_zero_r(Nat.add(c, 0n)))
        case 1n+bp:
          Empty.absurd(
            {Nat.add(c, Nat.sub(0n, 1n+bp)) == Nat.sub(Nat.add(c, 0n), 1n+bp)
             : Nat},
            Logic.Proof.false_ne_true(h))
    case 1n+ap:
      match b:
        case 0n:
          Equal.sym(Nat, Nat.sub(Nat.add(c, 1n+ap), 0n), Nat.add(c, 1n+ap),
            CL.sub_zero_r(Nat.add(c, 1n+ap)))
        case 1n+bp:
          +ea : {Nat.add(c, 1n+ap) == 1n+Nat.add(c, ap) : Nat} =
            NatProof.NatPrf.add_succ(c, ap)
          +eb : {Nat.sub(Nat.add(c, 1n+ap), 1n+bp)
                 == Nat.sub(Nat.add(c, ap), bp) : Nat} =
            Equal.trans(Nat, Nat.sub(Nat.add(c, 1n+ap), 1n+bp),
              Nat.sub(Nat.add(1n, Nat.add(c, ap)), 1n+bp),
              Nat.sub(Nat.add(c, ap), bp),
              Equal.cong(Nat, Nat, z => Nat.sub(z, 1n+bp),
                Nat.add(c, 1n+ap), Nat.add(1n, Nat.add(c, ap)), ea),
              {==})
          Equal.trans(Nat, Nat.add(c, Nat.sub(ap, bp)),
            Nat.sub(Nat.add(c, ap), bp),
            Nat.sub(Nat.add(c, 1n+ap), 1n+bp),
            CL.add_sub_swap(ap, bp, c, h),
            Equal.sym(Nat, Nat.sub(Nat.add(c, 1n+ap), 1n+bp),
              Nat.sub(Nat.add(c, ap), bp), eb))

# `a + (M - a) = M` shape: `(a + M) - a = M`.

def CL.sub_add_self(+a: Nat, +M: Nat) ->
  {Nat.sub(Nat.add(a, M), a) == M : Nat}:
  match a:
    case 0n:
      CL.sub_zero_r(M)
    case 1n+ap:
      CL.sub_add_self(ap, M)

# `k + (k-1)^2 = k*k - k + 1`.

def CL.thresh_id(+k: Nat,
    +h: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {Nat.add(k, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n)))
   == Nat.add(Nat.sub(Nat.mul(k, k), k), 1n) : Nat}:
  match k:
    case 0n:
      Empty.absurd(
        {Nat.add(0n, Nat.mul(Nat.sub(0n, 1n), Nat.sub(0n, 1n)))
         == Nat.add(Nat.sub(Nat.mul(0n, 0n), 0n), 1n) : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+kp:
      +M : Nat = Nat.mul(kp, kp)
      +e1 : {Nat.mul(kp, 1n+kp) == Nat.add(kp, M) : Nat} =
        Equal.trans(Nat, Nat.mul(kp, 1n+kp),
          Nat.add(Nat.mul(kp, 1n), M), Nat.add(kp, M),
          CB.CB.mul_add(kp, 1n, kp),
          Equal.cong(Nat, Nat, z => Nat.add(z, M), Nat.mul(kp, 1n), kp,
            CB.CB.mul_one(kp)))
      +e3 : {Nat.sub(Nat.add(kp, Nat.mul(kp, 1n+kp)), kp) == Nat.add(kp, M) : Nat} =
        Equal.trans(Nat, Nat.sub(Nat.add(kp, Nat.mul(kp, 1n+kp)), kp),
          Nat.mul(kp, 1n+kp), Nat.add(kp, M),
          CL.sub_add_self(kp, Nat.mul(kp, 1n+kp)), e1)
      +f2 : {Nat.add(Nat.add(kp, M), 1n)
             == Nat.add(Nat.sub(Nat.add(kp, Nat.mul(kp, 1n+kp)), kp), 1n) : Nat} =
        Equal.sym(Nat,
          Nat.add(Nat.sub(Nat.add(kp, Nat.mul(kp, 1n+kp)), kp), 1n),
          Nat.add(Nat.add(kp, M), 1n),
          Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
            Nat.sub(Nat.add(kp, Nat.mul(kp, 1n+kp)), kp), Nat.add(kp, M), e3))
      +g0 : {Nat.mul(Nat.sub(kp, 0n), Nat.sub(kp, 0n)) == M : Nat} =
        Equal.trans(Nat, Nat.mul(Nat.sub(kp, 0n), Nat.sub(kp, 0n)),
          Nat.mul(kp, Nat.sub(kp, 0n)), M,
          Equal.cong(Nat, Nat, z => Nat.mul(z, Nat.sub(kp, 0n)),
            Nat.sub(kp, 0n), kp, CL.sub_zero_r(kp)),
          Equal.cong(Nat, Nat, z => Nat.mul(kp, z),
            Nat.sub(kp, 0n), kp, CL.sub_zero_r(kp)))
      +g1 : {Nat.add(1n+kp, Nat.mul(Nat.sub(kp, 0n), Nat.sub(kp, 0n)))
             == Nat.add(1n+kp, M) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(1n+kp, z),
          Nat.mul(Nat.sub(kp, 0n), Nat.sub(kp, 0n)), M, g0)
      Equal.trans(Nat,
        Nat.add(1n+kp, Nat.mul(Nat.sub(kp, 0n), Nat.sub(kp, 0n))),
        Nat.add(1n, Nat.add(kp, M)),
        Nat.add(Nat.sub(Nat.add(kp, Nat.mul(kp, 1n+kp)), kp), 1n),
        Equal.trans(Nat,
          Nat.add(1n+kp, Nat.mul(Nat.sub(kp, 0n), Nat.sub(kp, 0n))),
          Nat.add(1n+kp, M), Nat.add(1n, Nat.add(kp, M)), g1, {==}),
        Equal.trans(Nat, Nat.add(1n, Nat.add(kp, M)),
          Nat.add(Nat.add(kp, M), 1n),
          Nat.add(Nat.sub(Nat.add(kp, Nat.mul(kp, 1n+kp)), kp), 1n),
          NatProof.NatPrf.add_comm(1n, Nat.add(kp, M)), f2))

# `a <= b` implies `c * a <= c * b`.

def CL.fillB_arith(+k: Nat, +n: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hkn: {Nat.is_le(k, n) == True{} : Bool}) ->
  {Nat.add(Nat.add(1n, Nat.mul(Nat.sub(k, 1n), 2n)),
     Nat.mul(Nat.sub(Nat.sub(n, 1n), Nat.sub(k, 1n)), 3n))
   == Nat.sub(Nat.sub(Nat.mul(3n, n), k), 1n) : Nat}:
  +X2 : Nat = Nat.mul(2n, k)
  +Q : Nat = Nat.mul(3n, n)
  +R : Nat = Nat.mul(3n, k)
  +A : Nat = Nat.sub(Q, R)
  +rem : Nat = Nat.sub(Nat.sub(n, 1n), Nat.sub(k, 1n))
  +h2X2 : {Nat.is_le(2n, X2) == True{} : Bool} =
    CL.le_mul_l(1n, k, 2n, hk1)
  +h1X2 : {Nat.is_le(1n, X2) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, X2, {==}, h2X2)
  +e1 : {Nat.mul(Nat.sub(k, 1n), 2n) == Nat.sub(X2, 2n) : Nat} =
    Equal.trans(Nat, Nat.mul(Nat.sub(k, 1n), 2n),
      Nat.sub(Nat.mul(k, 2n), Nat.mul(1n, 2n)), Nat.sub(X2, 2n),
      CL.mul_sub(k, 1n, 2n),
      Equal.cong(Nat, Nat, z => Nat.sub(z, 2n), Nat.mul(k, 2n), X2,
        CB.CB.mul_comm(k, 2n)))
  +e2 : {Nat.add(1n, Nat.mul(Nat.sub(k, 1n), 2n)) == Nat.sub(X2, 1n) : Nat} =
    Equal.trans(Nat, Nat.add(1n, Nat.mul(Nat.sub(k, 1n), 2n)),
      Nat.add(1n, Nat.sub(X2, 2n)), Nat.sub(X2, 1n),
      Equal.cong(Nat, Nat, z => Nat.add(1n, z),
        Nat.mul(Nat.sub(k, 1n), 2n), Nat.sub(X2, 2n), e1),
      CL.add_one_sub_two(X2, h2X2))
  +e3 : {rem == Nat.sub(n, k) : Nat} = CL.sub_sub_one(n, k, hk1)
  +e4 : {Nat.mul(rem, 3n) == Nat.sub(Q, R) : Nat} =
    Equal.trans(Nat, Nat.mul(rem, 3n), Nat.mul(Nat.sub(n, k), 3n),
      Nat.sub(Q, R),
      Equal.cong(Nat, Nat, z => Nat.mul(z, 3n), rem, Nat.sub(n, k), e3),
      Equal.trans(Nat, Nat.mul(Nat.sub(n, k), 3n),
        Nat.sub(Nat.mul(n, 3n), Nat.mul(k, 3n)), Nat.sub(Q, R),
        CL.mul_sub(n, k, 3n),
        Equal.trans(Nat, Nat.sub(Nat.mul(n, 3n), Nat.mul(k, 3n)),
          Nat.sub(Q, Nat.mul(k, 3n)), Nat.sub(Q, R),
          Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.mul(k, 3n)),
            Nat.mul(n, 3n), Q, CB.CB.mul_comm(n, 3n)),
          Equal.cong(Nat, Nat, z => Nat.sub(Q, z), Nat.mul(k, 3n), R,
            CB.CB.mul_comm(k, 3n)))))
  +hA1 : {Nat.add(Nat.add(1n, Nat.mul(Nat.sub(k, 1n), 2n)),
                   Nat.mul(rem, 3n))
          == Nat.add(Nat.sub(X2, 1n), Nat.mul(rem, 3n)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(rem, 3n)),
      Nat.add(1n, Nat.mul(Nat.sub(k, 1n), 2n)), Nat.sub(X2, 1n), e2)
  +hA2 : {Nat.add(Nat.sub(X2, 1n), Nat.mul(rem, 3n))
          == Nat.add(Nat.sub(X2, 1n), Nat.sub(Q, R)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.sub(X2, 1n), z),
      Nat.mul(rem, 3n), Nat.sub(Q, R), e4)
  +hA : {Nat.add(Nat.add(1n, Nat.mul(Nat.sub(k, 1n), 2n)),
                 Nat.mul(rem, 3n))
         == Nat.add(Nat.sub(X2, 1n), Nat.sub(Q, R)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(1n, Nat.mul(Nat.sub(k, 1n), 2n)),
        Nat.mul(rem, 3n)),
      Nat.add(Nat.sub(X2, 1n), Nat.mul(rem, 3n)),
      Nat.add(Nat.sub(X2, 1n), Nat.sub(Q, R)), hA1, hA2)
  +e6 : {Nat.add(Nat.sub(X2, 1n), Nat.sub(Q, R))
         == Nat.sub(Nat.add(X2, Nat.sub(Q, R)), 1n) : Nat} =
    CL.sub_one_add_r(X2, Nat.sub(Q, R), h1X2)
  +hRQ : {Nat.is_le(R, Q) == True{} : Bool} = CL.le_mul_l(k, n, 3n, hkn)
  +e7a : {Nat.add(X2, A) == Nat.sub(Nat.add(X2, Q), R) : Nat} =
    CL.add_sub_swap(Q, R, X2, hRQ)
  +e7b2 : {R == Nat.add(X2, k) : Nat} = NatProof.NatPrf.add_comm(k, X2)
  +e7b : {Nat.sub(Nat.add(X2, Q), R)
          == Nat.sub(Nat.add(X2, Q), Nat.add(X2, k)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(X2, Q), z), R,
      Nat.add(X2, k), e7b2)
  +e7c : {Nat.sub(Nat.add(X2, Q), Nat.add(X2, k)) == Nat.sub(Q, k) : Nat} =
    CL.sub_cancel_l(X2, Q, k)
  +e7 : {Nat.add(X2, A) == Nat.sub(Q, k) : Nat} =
    Equal.trans(Nat, Nat.add(X2, A), Nat.sub(Nat.add(X2, Q), R),
      Nat.sub(Q, k), e7a,
      Equal.trans(Nat, Nat.sub(Nat.add(X2, Q), R),
        Nat.sub(Nat.add(X2, Q), Nat.add(X2, k)), Nat.sub(Q, k), e7b, e7c))
  Equal.trans(Nat, Nat.add(Nat.add(1n, Nat.mul(Nat.sub(k, 1n), 2n)),
      Nat.mul(rem, 3n)),
    Nat.add(Nat.sub(X2, 1n), Nat.sub(Q, R)),
    Nat.sub(Nat.sub(Q, k), 1n),
    hA,
    Equal.trans(Nat, Nat.add(Nat.sub(X2, 1n), Nat.sub(Q, R)),
      Nat.sub(Nat.add(X2, Nat.sub(Q, R)), 1n),
      Nat.sub(Nat.sub(Q, k), 1n),
      e6,
      Equal.cong(Nat, Nat, z => Nat.sub(z, 1n),
        Nat.add(X2, Nat.sub(Q, R)), Nat.sub(Q, k), e7)))

# `is_lt(k, n)` with `1 <= k` gives a false `is_le` of the predecessors.

def CL.pred_le_false(+k: Nat, +n: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +h: {Nat.is_lt(k, n) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(n, 1n), Nat.sub(k, 1n)) == False{} : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {Nat.is_le(Nat.sub(n, 1n), Nat.sub(0n, 1n)) == False{} : Bool},
        Logic.Proof.false_ne_true(hk1))
    case 1n+kp:
      match n:
        case 0n:
          Empty.absurd(
            {Nat.is_le(Nat.sub(0n, 1n), Nat.sub(1n+kp, 1n)) == False{} : Bool},
            Logic.Proof.false_ne_true(h))
        case 1n+np:
          +h0 : {Nat.is_le(np, kp) == False{} : Bool} =
            CL.le_false_of_lt(kp, np, h)
          +e1 : {Nat.is_le(np, Nat.sub(kp, 0n)) == Nat.is_le(np, kp) : Bool} =
            Equal.cong(Nat, Bool, z => Nat.is_le(np, z), Nat.sub(kp, 0n), kp,
              CL.sub_zero_r(kp))
          +e2 : {Nat.is_le(Nat.sub(np, 0n), Nat.sub(kp, 0n))
                 == Nat.is_le(np, Nat.sub(kp, 0n)) : Bool} =
            Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.sub(kp, 0n)),
              Nat.sub(np, 0n), np, CL.sub_zero_r(np))
          Equal.trans(Bool, Nat.is_le(Nat.sub(np, 0n), Nat.sub(kp, 0n)),
            Nat.is_le(np, Nat.sub(kp, 0n)), False{},
            e2, Equal.trans(Bool, Nat.is_le(np, Nat.sub(kp, 0n)),
              Nat.is_le(np, kp), False{}, e1, h0))

def CL.fillB_arith2(+k: Nat, +n: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hkn: {Nat.is_le(k, n) == True{} : Bool}) ->
  {Nat.add(Nat.add(Nat.add(0n, Nat.mul(1n, 1n)),
                    Nat.mul(Nat.mul(1n, Nat.sub(k, 1n)), 2n)),
            Nat.mul(Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, Nat.sub(k, 1n))), 3n))
   == Nat.sub(Nat.sub(Nat.mul(3n, n), k), 1n) : Nat}:
  +X : Nat = Nat.sub(k, 1n)
  +em : {Nat.mul(1n, X) == X : Nat} = CB.CB.mul_one_l(X)
  +c1 : {Nat.add(Nat.add(0n, Nat.mul(1n, 1n)), Nat.mul(Nat.mul(1n, X), 2n))
         == Nat.add(1n, Nat.mul(X, 2n)) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(0n, Nat.mul(1n, 1n)), Nat.mul(Nat.mul(1n, X), 2n)),
      Nat.add(1n, Nat.mul(Nat.mul(1n, X), 2n)),
      Nat.add(1n, Nat.mul(X, 2n)),
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(Nat.mul(1n, X), 2n)),
        Nat.add(0n, Nat.mul(1n, 1n)), 1n, {==}),
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.mul(Nat.mul(1n, X), 2n),
        Nat.mul(X, 2n),
        Equal.cong(Nat, Nat, z => Nat.mul(z, 2n), Nat.mul(1n, X), X, em)))
  +r1 : {Nat.mul(Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, X)), 3n)
         == Nat.mul(Nat.sub(Nat.sub(n, 1n), X), 3n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(z, 3n),
      Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, X)), Nat.sub(Nat.sub(n, 1n), X),
      Equal.cong(Nat, Nat, z => Nat.sub(Nat.sub(n, 1n), z),
        Nat.mul(1n, X), X, em))
  +t1 : {Nat.add(Nat.add(1n, Nat.mul(X, 2n)),
                Nat.mul(Nat.sub(Nat.sub(n, 1n), X), 3n))
         == Nat.sub(Nat.sub(Nat.mul(3n, n), k), 1n) : Nat} =
    CL.fillB_arith(k, n, hk1, hkn)
  Equal.trans(Nat,
    Nat.add(Nat.add(Nat.add(0n, Nat.mul(1n, 1n)),
        Nat.mul(Nat.mul(1n, X), 2n)),
      Nat.mul(Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, X)), 3n)),
    Nat.add(Nat.add(1n, Nat.mul(X, 2n)),
      Nat.mul(Nat.sub(Nat.sub(n, 1n), X), 3n)),
    Nat.sub(Nat.sub(Nat.mul(3n, n), k), 1n),
    Equal.trans(Nat,
      Nat.add(Nat.add(Nat.add(0n, Nat.mul(1n, 1n)),
          Nat.mul(Nat.mul(1n, X), 2n)),
        Nat.mul(Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, X)), 3n)),
      Nat.add(Nat.add(1n, Nat.mul(X, 2n)),
        Nat.mul(Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, X)), 3n)),
      Nat.add(Nat.add(1n, Nat.mul(X, 2n)),
        Nat.mul(Nat.sub(Nat.sub(n, 1n), X), 3n)),
      Equal.cong(Nat, Nat,
        z => Nat.add(z, Nat.mul(Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, X)), 3n)),
        Nat.add(Nat.add(0n, Nat.mul(1n, 1n)), Nat.mul(Nat.mul(1n, X), 2n)),
        Nat.add(1n, Nat.mul(X, 2n)), c1),
      Equal.cong(Nat, Nat,
        z => Nat.add(Nat.add(1n, Nat.mul(X, 2n)), z),
        Nat.mul(Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, X)), 3n),
        Nat.mul(Nat.sub(Nat.sub(n, 1n), X), 3n), r1)),
    t1)

# `(a + b) - 1 = a + (b - 1)` above one.

def CL.sub_add_one_r(+a: Nat, +b: Nat,
    +h: {Nat.is_le(1n, b) == True{} : Bool}) ->
  {Nat.sub(Nat.add(a, b), 1n) == Nat.add(a, Nat.sub(b, 1n)) : Nat}:
  match b:
    case 0n:
      Empty.absurd({Nat.sub(Nat.add(a, 0n), 1n)
                    == Nat.add(a, Nat.sub(0n, 1n)) : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+bp:
      +ea : {Nat.add(a, 1n+bp) == Nat.add(1n, Nat.add(a, bp)) : Nat} =
        NatProof.NatPrf.add_succ(a, bp)
      +eb : {Nat.sub(Nat.add(1n, Nat.add(a, bp)), 1n)
             == Nat.add(a, bp) : Nat} =
        CL.sub_zero_r(Nat.add(a, bp))
      +ec : {Nat.add(a, bp) == Nat.add(a, Nat.sub(bp, 0n)) : Nat} =
        Equal.sym(Nat, Nat.add(a, Nat.sub(bp, 0n)), Nat.add(a, bp),
          Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.sub(bp, 0n), bp,
            CL.sub_zero_r(bp)))
      Equal.trans(Nat, Nat.sub(Nat.add(a, 1n+bp), 1n),
        Nat.sub(Nat.add(1n, Nat.add(a, bp)), 1n),
        Nat.add(a, Nat.sub(1n+bp, 1n)),
        Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Nat.add(a, 1n+bp),
          Nat.add(1n, Nat.add(a, bp)), ea),
        Equal.trans(Nat, Nat.sub(Nat.add(1n, Nat.add(a, bp)), 1n),
          Nat.add(a, bp), Nat.add(a, Nat.sub(1n+bp, 1n)), eb, ec))

# `(k + M) - (k - 1) = M + 1` above one.

def CL.sub_km(+k: Nat, +M: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {Nat.sub(Nat.add(k, M), Nat.sub(k, 1n)) == Nat.add(M, 1n) : Nat}:
  match k:
    case 0n:
      Empty.absurd(
        {Nat.sub(Nat.add(0n, M), Nat.sub(0n, 1n)) == Nat.add(M, 1n) : Nat},
        Logic.Proof.false_ne_true(hk1))
    case 1n+kp:
      +e0 : {Nat.sub(1n+kp, 1n) == kp : Nat} = CL.sub_zero_r(kp)
      +e1 : {Nat.add(1n+kp, M) == Nat.add(kp, Nat.add(M, 1n)) : Nat} =
        Equal.trans(Nat, Nat.add(1n+kp, M), Nat.add(1n, Nat.add(kp, M)),
          Nat.add(kp, Nat.add(M, 1n)),
          {==},
          Equal.trans(Nat, Nat.add(1n, Nat.add(kp, M)),
            Nat.add(Nat.add(kp, M), 1n), Nat.add(kp, Nat.add(M, 1n)),
            NatProof.NatPrf.add_comm(1n, Nat.add(kp, M)),
            NatProof.NatPrf.add_assoc(kp, M, 1n)))
      Equal.trans(Nat, Nat.sub(Nat.add(1n+kp, M), Nat.sub(1n+kp, 1n)),
        Nat.sub(Nat.add(1n+kp, M), kp),
        Nat.add(M, 1n),
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(1n+kp, M), z),
          Nat.sub(1n+kp, 1n), kp, e0),
        Equal.trans(Nat, Nat.sub(Nat.add(1n+kp, M), kp),
          Nat.sub(Nat.add(kp, Nat.add(M, 1n)), kp), Nat.add(M, 1n),
          Equal.cong(Nat, Nat, z => Nat.sub(z, kp), Nat.add(1n+kp, M),
            Nat.add(kp, Nat.add(M, 1n)), e1),
          CL.sub_add_self(kp, Nat.add(M, 1n))))

# `1 + (k-1)*2 = 2k - 1`.

def CL.b1(+k: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {Nat.add(1n, Nat.mul(Nat.sub(k, 1n), 2n))
   == Nat.sub(Nat.mul(2n, k), 1n) : Nat}:
  +X2 : Nat = Nat.mul(2n, k)
  +h2X2 : {Nat.is_le(2n, X2) == True{} : Bool} = CL.le_mul_l(1n, k, 2n, hk1)
  +e1 : {Nat.mul(Nat.sub(k, 1n), 2n) == Nat.sub(X2, 2n) : Nat} =
    Equal.trans(Nat, Nat.mul(Nat.sub(k, 1n), 2n),
      Nat.sub(Nat.mul(k, 2n), Nat.mul(1n, 2n)), Nat.sub(X2, 2n),
      CL.mul_sub(k, 1n, 2n),
      Equal.cong(Nat, Nat, z => Nat.sub(z, 2n), Nat.mul(k, 2n), X2,
        CB.CB.mul_comm(k, 2n)))
  Equal.trans(Nat, Nat.add(1n, Nat.mul(Nat.sub(k, 1n), 2n)),
    Nat.add(1n, Nat.sub(X2, 2n)), Nat.sub(X2, 1n),
    Equal.cong(Nat, Nat, z => Nat.add(1n, z),
      Nat.mul(Nat.sub(k, 1n), 2n), Nat.sub(X2, 2n), e1),
    CL.add_one_sub_two(X2, h2X2))

# The fill value at the third region is `3n - k`.

def CL.fillC_arith0(+k: Nat, +n: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hn: {n == Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), 1n) : Nat}) ->
  {Nat.add(Nat.add(Nat.add(1n, Nat.mul(Nat.sub(k, 1n), 2n)),
                    Nat.mul(Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n)), 3n)),
            Nat.mul(Nat.sub(Nat.sub(Nat.sub(n, 1n), Nat.sub(k, 1n)),
                      Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n))), 4n))
   == Nat.sub(Nat.mul(3n, n), k) : Nat}:
  +X : Nat = Nat.sub(k, 1n)
  +M : Nat = Nat.mul(X, X)
  +T : Nat = Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)
  +B : Nat = Nat.mul(M, 3n)
  +X2 : Nat = Nat.mul(2n, k)
  +h14 : {Nat.is_le(1n, 4n) == True{} : Bool} = {==}
  +tid : {Nat.add(k, M) == T : Nat} = CL.thresh_id(k, hk1)
  +h1X2 : {Nat.is_le(1n, X2) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, X2, {==},
      CL.le_mul_l(1n, k, 2n, hk1))
  +hn1 : {Nat.sub(n, 1n) == T : Nat} =
    Equal.trans(Nat, Nat.sub(n, 1n), Nat.sub(Nat.add(T, 1n), 1n), T,
      Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), n, Nat.add(T, 1n), hn),
      Equal.trans(Nat, Nat.sub(Nat.add(T, 1n), 1n),
        Nat.add(T, Nat.sub(1n, 1n)), T,
        CL.sub_add_one_r(T, 1n, {==}),
        Equal.trans(Nat, Nat.add(T, Nat.sub(1n, 1n)), Nat.add(T, 0n), T,
          {==}, NatProof.NatPrf.add_zero(T))))
  +hn1k : {Nat.sub(Nat.sub(n, 1n), X) == Nat.add(M, 1n) : Nat} =
    Equal.trans(Nat, Nat.sub(Nat.sub(n, 1n), X), Nat.sub(T, X),
      Nat.add(M, 1n),
      Equal.cong(Nat, Nat, z => Nat.sub(z, X), Nat.sub(n, 1n), T, hn1),
      Equal.trans(Nat, Nat.sub(T, X), Nat.sub(Nat.add(k, M), X),
        Nat.add(M, 1n),
        Equal.cong(Nat, Nat, z => Nat.sub(z, X), T, Nat.add(k, M),
          Equal.sym(Nat, Nat.add(k, M), T, tid)),
        CL.sub_km(k, M, hk1)))
  +hR4 : {Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M) == 1n : Nat} =
    Equal.trans(Nat, Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M),
      Nat.sub(Nat.add(M, 1n), M), 1n,
      Equal.cong(Nat, Nat, z => Nat.sub(z, M),
        Nat.sub(Nat.sub(n, 1n), X), Nat.add(M, 1n), hn1k),
      CL.sub_add_self(M, 1n))
  +eA1 : {Nat.add(1n, Nat.mul(X, 2n)) == Nat.sub(X2, 1n) : Nat} =
    CL.b1(k, hk1)
  +eRem : {Nat.mul(Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M), 4n)
           == 4n : Nat} =
    Equal.trans(Nat, Nat.mul(Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M), 4n),
      Nat.mul(1n, 4n), 4n,
      Equal.cong(Nat, Nat, z => Nat.mul(z, 4n),
        Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M), 1n, hR4),
      CB.CB.mul_one_l(4n))
  +L1 : {Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
                Nat.mul(Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M), 4n))
         == Nat.add(Nat.add(Nat.sub(X2, 1n), Nat.mul(M, 3n)), 4n) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
        Nat.mul(Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M), 4n)),
      Nat.add(Nat.add(Nat.sub(X2, 1n), Nat.mul(M, 3n)),
        Nat.mul(Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M), 4n)),
      Nat.add(Nat.add(Nat.sub(X2, 1n), Nat.mul(M, 3n)), 4n),
      Equal.cong(Nat, Nat,
        z => Nat.add(z, Nat.mul(Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M), 4n)),
        Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
        Nat.add(Nat.sub(X2, 1n), Nat.mul(M, 3n)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(M, 3n)),
          Nat.add(1n, Nat.mul(X, 2n)), Nat.sub(X2, 1n), eA1)),
      Equal.cong(Nat, Nat,
        z => Nat.add(Nat.add(Nat.sub(X2, 1n), Nat.mul(M, 3n)), z),
        Nat.mul(Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M), 4n), 4n, eRem))
  +L2a : {Nat.add(Nat.add(Nat.sub(X2, 1n), B), 4n)
          == Nat.add(Nat.sub(X2, 1n), Nat.add(B, 4n)) : Nat} =
    NatProof.NatPrf.add_assoc(Nat.sub(X2, 1n), B, 4n)
  +L2b : {Nat.add(Nat.sub(X2, 1n), Nat.add(B, 4n))
          == Nat.sub(Nat.add(X2, Nat.add(B, 4n)), 1n) : Nat} =
    CL.sub_one_add_r(X2, Nat.add(B, 4n), h1X2)
  +h1B4 : {Nat.is_le(1n, Nat.add(B, 4n)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 4n, Nat.add(B, 4n), h14,
      NatProof.Nat.is_le_add_self_l(B, 4n))
  +L2c : {Nat.sub(Nat.add(X2, Nat.add(B, 4n)), 1n)
          == Nat.add(X2, Nat.sub(Nat.add(B, 4n), 1n)) : Nat} =
    CL.sub_add_one_r(X2, Nat.add(B, 4n), h1B4)
  +L2d : {Nat.add(X2, Nat.sub(Nat.add(B, 4n), 1n))
          == Nat.add(X2, Nat.add(B, 3n)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(X2, z), Nat.sub(Nat.add(B, 4n), 1n),
      Nat.add(B, 3n), CL.sub_add_one_r(B, 4n, h14))
  +L2 : {Nat.add(Nat.add(Nat.sub(X2, 1n), Nat.mul(M, 3n)), 4n)
         == Nat.add(X2, Nat.add(B, 3n)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(Nat.sub(X2, 1n), B), 4n),
      Nat.add(Nat.sub(X2, 1n), Nat.add(B, 4n)),
      Nat.add(X2, Nat.add(B, 3n)), L2a,
      Equal.trans(Nat, Nat.add(Nat.sub(X2, 1n), Nat.add(B, 4n)),
        Nat.sub(Nat.add(X2, Nat.add(B, 4n)), 1n),
        Nat.add(X2, Nat.add(B, 3n)), L2b,
        Equal.trans(Nat, Nat.sub(Nat.add(X2, Nat.add(B, 4n)), 1n),
          Nat.add(X2, Nat.sub(Nat.add(B, 4n), 1n)),
          Nat.add(X2, Nat.add(B, 3n)), L2c, L2d)))
  +en : {n == Nat.add(k, Nat.add(M, 1n)) : Nat} =
    Equal.trans(Nat, n, Nat.add(T, 1n), Nat.add(k, Nat.add(M, 1n)), hn,
      Equal.trans(Nat, Nat.add(T, 1n),
        Nat.add(Nat.add(k, M), 1n), Nat.add(k, Nat.add(M, 1n)),
        Equal.cong(Nat, Nat, z => Nat.add(z, 1n), T, Nat.add(k, M),
          Equal.sym(Nat, Nat.add(k, M), T, tid)),
        NatProof.NatPrf.add_assoc(k, M, 1n)))
  +m1 : {Nat.mul(3n, n) == Nat.mul(3n, Nat.add(k, Nat.add(M, 1n))) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(3n, z), n,
      Nat.add(k, Nat.add(M, 1n)), en)
  +m2 : {Nat.mul(3n, Nat.add(k, Nat.add(M, 1n)))
         == Nat.add(Nat.mul(3n, k), Nat.mul(3n, Nat.add(M, 1n))) : Nat} =
    CB.CB.mul_add(3n, k, Nat.add(M, 1n))
  +m3 : {Nat.mul(3n, Nat.add(M, 1n))
         == Nat.add(Nat.mul(3n, M), Nat.mul(3n, 1n)) : Nat} =
    CB.CB.mul_add(3n, M, 1n)
  +m4 : {Nat.add(Nat.mul(3n, M), Nat.mul(3n, 1n))
         == Nat.add(Nat.mul(M, 3n), 3n) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(3n, M), Nat.mul(3n, 1n)),
      Nat.add(Nat.mul(M, 3n), Nat.mul(3n, 1n)),
      Nat.add(Nat.mul(M, 3n), 3n),
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(3n, 1n)),
        Nat.mul(3n, M), Nat.mul(M, 3n), CB.CB.mul_comm(3n, M)),
      {==})
  +m5 : {Nat.add(Nat.mul(3n, k), Nat.mul(3n, Nat.add(M, 1n)))
         == Nat.add(Nat.add(k, X2), Nat.add(Nat.mul(M, 3n), 3n)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(3n, k), Nat.mul(3n, Nat.add(M, 1n))),
      Nat.add(Nat.add(k, X2), Nat.mul(3n, Nat.add(M, 1n))),
      Nat.add(Nat.add(k, X2), Nat.add(Nat.mul(M, 3n), 3n)),
      {==},
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(k, X2), z),
        Nat.mul(3n, Nat.add(M, 1n)),
        Nat.add(Nat.mul(M, 3n), 3n),
        Equal.trans(Nat, Nat.mul(3n, Nat.add(M, 1n)),
          Nat.add(Nat.mul(3n, M), Nat.mul(3n, 1n)),
          Nat.add(Nat.mul(M, 3n), 3n), m3, m4)))
  +m6 : {Nat.add(Nat.add(k, X2), Nat.add(Nat.mul(M, 3n), 3n))
         == Nat.add(k, Nat.add(X2, Nat.add(B, 3n))) : Nat} =
    NatProof.NatPrf.add_assoc(k, X2, Nat.add(B, 3n))
  +hZn : {Nat.mul(3n, n) == Nat.add(k, Nat.add(X2, Nat.add(B, 3n))) : Nat} =
    Equal.trans(Nat, Nat.mul(3n, n),
      Nat.mul(3n, Nat.add(k, Nat.add(M, 1n))),
      Nat.add(k, Nat.add(X2, Nat.add(B, 3n))), m1,
      Equal.trans(Nat, Nat.mul(3n, Nat.add(k, Nat.add(M, 1n))),
        Nat.add(Nat.mul(3n, k), Nat.mul(3n, Nat.add(M, 1n))),
        Nat.add(k, Nat.add(X2, Nat.add(B, 3n))), m2,
        Equal.trans(Nat,
          Nat.add(Nat.mul(3n, k), Nat.mul(3n, Nat.add(M, 1n))),
          Nat.add(Nat.add(k, X2), Nat.add(Nat.mul(M, 3n), 3n)),
          Nat.add(k, Nat.add(X2, Nat.add(B, 3n))), m5, m6)))
  +hR : {Nat.sub(Nat.mul(3n, n), k) == Nat.add(X2, Nat.add(B, 3n)) : Nat} =
    Equal.trans(Nat, Nat.sub(Nat.mul(3n, n), k),
      Nat.sub(Nat.add(k, Nat.add(X2, Nat.add(B, 3n))), k),
      Nat.add(X2, Nat.add(B, 3n)),
      Equal.cong(Nat, Nat, z => Nat.sub(z, k), Nat.mul(3n, n),
        Nat.add(k, Nat.add(X2, Nat.add(B, 3n))), hZn),
      CL.sub_add_self(k, Nat.add(X2, Nat.add(B, 3n))))
  Equal.trans(Nat,
    Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
      Nat.mul(Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M), 4n)),
    Nat.add(X2, Nat.add(B, 3n)),
    Nat.sub(Nat.mul(3n, n), k),
    Equal.trans(Nat,
      Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
        Nat.mul(Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M), 4n)),
      Nat.add(Nat.add(Nat.sub(X2, 1n), Nat.mul(M, 3n)), 4n),
      Nat.add(X2, Nat.add(B, 3n)), L1, L2),
    Equal.sym(Nat, Nat.sub(Nat.mul(3n, n), k),
      Nat.add(X2, Nat.add(B, 3n)), hR))

def CL.fillC_arith2(+k: Nat, +n: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hn: {n == Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), 1n) : Nat}) ->
  {Nat.add(Nat.add(Nat.add(Nat.add(0n, Nat.mul(1n, 1n)),
                    Nat.mul(Nat.mul(1n, Nat.sub(k, 1n)), 2n)),
                    Nat.mul(Nat.mul(Nat.mul(1n, Nat.sub(k, 1n)),
                      Nat.sub(k, 1n)), 3n)),
            Nat.mul(Nat.sub(Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, Nat.sub(k, 1n))),
                      Nat.mul(Nat.mul(1n, Nat.sub(k, 1n)), Nat.sub(k, 1n))), 4n))
   == Nat.sub(Nat.mul(3n, n), k) : Nat}:
  +X : Nat = Nat.sub(k, 1n)
  +M : Nat = Nat.mul(X, X)
  +em : {Nat.mul(1n, X) == X : Nat} = CB.CB.mul_one_l(X)
  +md : {Nat.mul(1n, 1n) == 1n : Nat} = CB.CB.mul_one_l(1n)
  +r3 : Nat = Nat.sub(Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, X)), Nat.mul(Nat.mul(1n, X), X))
  +rc : Nat = Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M)
  +e1 : {Nat.add(Nat.add(0n, Nat.mul(1n, 1n)), Nat.mul(Nat.mul(1n, X), 2n))
         == Nat.add(1n, Nat.mul(X, 2n)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(0n, Nat.mul(1n, 1n)),
        Nat.mul(Nat.mul(1n, X), 2n)),
      Nat.add(1n, Nat.mul(Nat.mul(1n, X), 2n)),
      Nat.add(1n, Nat.mul(X, 2n)),
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(Nat.mul(1n, X), 2n)),
        Nat.add(0n, Nat.mul(1n, 1n)), 1n,
        Equal.cong(Nat, Nat, z => Nat.add(0n, z), Nat.mul(1n, 1n), 1n, md)),
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.mul(Nat.mul(1n, X), 2n),
        Nat.mul(X, 2n),
        Equal.cong(Nat, Nat, z => Nat.mul(z, 2n), Nat.mul(1n, X), X, em)))
  +e2 : {Nat.mul(Nat.mul(Nat.mul(1n, X), X), 3n) == Nat.mul(M, 3n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(z, 3n), Nat.mul(Nat.mul(1n, X), X), M,
      Equal.cong(Nat, Nat, z => Nat.mul(z, X), Nat.mul(1n, X), X, em))
  +e3 : {r3 == rc : Nat} =
    Equal.trans(Nat,
      Nat.sub(Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, X)),
        Nat.mul(Nat.mul(1n, X), X)),
      Nat.sub(Nat.sub(Nat.sub(n, 1n), X), Nat.mul(Nat.mul(1n, X), X)),
      Nat.sub(Nat.sub(Nat.sub(n, 1n), X), M),
      Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.mul(Nat.mul(1n, X), X)),
        Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, X)),
        Nat.sub(Nat.sub(n, 1n), X),
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.sub(n, 1n), z),
          Nat.mul(1n, X), X, em)),
      Equal.cong(Nat, Nat, z => Nat.sub(Nat.sub(Nat.sub(n, 1n), X), z),
        Nat.mul(Nat.mul(1n, X), X), M,
        Equal.cong(Nat, Nat, z => Nat.mul(z, X), Nat.mul(1n, X), X, em)))
  +k1 : {Nat.add(Nat.add(Nat.add(Nat.add(0n, Nat.mul(1n, 1n)),
                    Nat.mul(Nat.mul(1n, X), 2n)),
                    Nat.mul(Nat.mul(Nat.mul(1n, X), X), 3n)),
              Nat.mul(r3, 4n))
         == Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
              Nat.mul(r3, 4n)) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(Nat.add(Nat.add(0n, Nat.mul(1n, 1n)),
          Nat.mul(Nat.mul(1n, X), 2n)),
          Nat.mul(Nat.mul(Nat.mul(1n, X), X), 3n)), Nat.mul(r3, 4n)),
      Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)),
          Nat.mul(Nat.mul(Nat.mul(1n, X), X), 3n)), Nat.mul(r3, 4n)),
      Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
        Nat.mul(r3, 4n)),
      Equal.cong(Nat, Nat,
        z => Nat.add(Nat.add(z, Nat.mul(Nat.mul(Nat.mul(1n, X), X), 3n)),
          Nat.mul(r3, 4n)),
        Nat.add(Nat.add(0n, Nat.mul(1n, 1n)), Nat.mul(Nat.mul(1n, X), 2n)),
        Nat.add(1n, Nat.mul(X, 2n)), e1),
      Equal.cong(Nat, Nat,
        z => Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), z), Nat.mul(r3, 4n)),
        Nat.mul(Nat.mul(Nat.mul(1n, X), X), 3n), Nat.mul(M, 3n), e2))
  +k2 : {Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
              Nat.mul(r3, 4n))
         == Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
              Nat.mul(rc, 4n)) : Nat} =
    Equal.cong(Nat, Nat,
      z => Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
        Nat.mul(z, 4n)), r3, rc, e3)
  +t1 : {Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
                Nat.mul(rc, 4n))
         == Nat.sub(Nat.mul(3n, n), k) : Nat} =
    CL.fillC_arith0(k, n, hk1, hn)
  Equal.trans(Nat,
    Nat.add(Nat.add(Nat.add(Nat.add(0n, Nat.mul(1n, 1n)),
        Nat.mul(Nat.mul(1n, X), 2n)),
        Nat.mul(Nat.mul(Nat.mul(1n, X), X), 3n)), Nat.mul(r3, 4n)),
    Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
      Nat.mul(r3, 4n)),
    Nat.sub(Nat.mul(3n, n), k),
    k1, Equal.trans(Nat,
      Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
        Nat.mul(r3, 4n)),
      Nat.add(Nat.add(Nat.add(1n, Nat.mul(X, 2n)), Nat.mul(M, 3n)),
        Nat.mul(rc, 4n)),
      Nat.sub(Nat.mul(3n, n), k), k2, t1))

# ---------------------------------------------------------------------------
# The fill branch above the first threshold
# ---------------------------------------------------------------------------
#
# Between the first and second thresholds the loop stops at the third level, so
# `B.all_candidates_fill(n, 1, k)` is `1 + 2(k-1) + 3(n-k) = 3n - k - 1`. At the
# second threshold `n = k*k - k + 2` the third level does not hold the rest and
# the loop stops at the fourth level with `3n - k`.

# Between the first two thresholds the fill value is `3n - k - 1`.
def CL.fillB(+k: Nat, +n: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hkn: {Nat.is_lt(k, n) == True{} : Bool},
    +hnT: {Nat.is_le(n, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n))
           == True{} : Bool}) ->
  {B.all_candidates_fill(n, 1n, k)
   == Nat.sub(Nat.sub(Nat.mul(3n, n), k), 1n) : Nat}:
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +hknle : {Nat.is_le(k, n) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(k, n, hkn)
  +h2n : {Nat.is_le(2n, n) == True{} : Bool} =
    NatProof.Nat.is_le_trans(2n, k, n, hk, hknle)
  +e1 : {Nat.is_le(n, 1n) == False{} : Bool} = CL.two_le_pred_false(n, h2n)
  +X : Nat = Nat.sub(k, 1n)
  +rem3 : Nat = Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, X))
  +cap3 : Nat = Nat.mul(Nat.mul(1n, X), X)
  +cost3 : Nat = Nat.add(Nat.add(0n, Nat.mul(1n, 1n)),
    Nat.mul(Nat.mul(1n, X), 2n))
  +nx1 : Bool = Nat.is_le(Nat.sub(n, 1n), Nat.mul(1n, X))
  +nx2 : Bool = Nat.is_le(rem3, cap3)
  +x1 : Nat = B.all_fill_go(31n, Nat.sub(n, 1n), 2n, Nat.mul(1n, X),
    Nat.add(0n, Nat.mul(1n, 1n)), k, nx1)
  +x2 : Nat = B.all_fill_go(30n, rem3, 3n, cap3, cost3, k, nx2)
  +em1 : {Nat.mul(1n, X) == X : Nat} = CB.CB.mul_one_l(X)
  +e2 : {nx1 == False{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.sub(n, 1n), Nat.mul(1n, X)),
      Nat.is_le(Nat.sub(n, 1n), X), False{},
      Equal.cong(Nat, Bool, z => Nat.is_le(Nat.sub(n, 1n), z),
        Nat.mul(1n, X), X, em1),
      CL.pred_le_false(k, n, hk1, hkn))
  +T : Nat = Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)
  +M : Nat = Nat.mul(X, X)
  +hnk1 : {Nat.is_le(Nat.sub(n, k), Nat.sub(T, k)) == True{} : Bool} =
    CL.sub_le_a(n, T, k, hnT)
  +et : {Nat.sub(T, k) == M : Nat} =
    Equal.trans(Nat, Nat.sub(T, k), Nat.sub(Nat.add(k, M), k), M,
      Equal.cong(Nat, Nat, z => Nat.sub(z, k), T, Nat.add(k, M),
        Equal.sym(Nat, Nat.add(k, M), T, CL.thresh_id(k, hk1))),
      CL.sub_add_self(k, M))
  +hnk : {Nat.is_le(Nat.sub(n, k), M) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(n, k), Nat.sub(T, k), M, et, hnk1)
  +e3b : {Nat.sub(Nat.sub(n, 1n), X) == Nat.sub(n, k) : Nat} =
    CL.sub_sub_one(n, k, hk1)
  +h3c : {Nat.is_le(Nat.sub(Nat.sub(n, 1n), X), M) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(M, Nat.sub(n, k), Nat.sub(Nat.sub(n, 1n), X),
      Equal.sym(Nat, Nat.sub(Nat.sub(n, 1n), X), Nat.sub(n, k), e3b), hnk)
  +e3a : {rem3 == Nat.sub(Nat.sub(n, 1n), X) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.sub(Nat.sub(n, 1n), z), Nat.mul(1n, X), X,
      em1)
  +h3i : {Nat.is_le(rem3, M) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(M, Nat.sub(Nat.sub(n, 1n), X), rem3,
      Equal.sym(Nat, rem3, Nat.sub(Nat.sub(n, 1n), X), e3a), h3c)
  +e3d : {Nat.mul(Nat.mul(1n, X), X) == M : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(z, X), Nat.mul(1n, X), X, em1)
  +e3 : {nx2 == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(rem3, M, Nat.mul(Nat.mul(1n, X), X),
      Equal.sym(Nat, Nat.mul(Nat.mul(1n, X), X), M, e3d), h3i)
  +s1 : {B.all_candidates_fill(n, 1n, k) == x1 : Nat} =
    CL.fillS(31n, n, 1n, 1n, 0n, k, Nat.is_le(n, 1n), e1, nx1, {==})
  +s2 : {x1 == x2 : Nat} =
    CL.fillS(30n, Nat.sub(n, 1n), 2n, Nat.mul(1n, X),
      Nat.add(0n, Nat.mul(1n, 1n)), k, nx1, e2, nx2, {==})
  +s3 : {x2 == Nat.add(cost3, Nat.mul(rem3, 3n)) : Nat} =
    CL.fillT(29n, rem3, 3n, cap3, cost3, k, nx2, e3)
  Equal.trans(Nat, B.all_candidates_fill(n, 1n, k), x1,
    Nat.sub(Nat.sub(Nat.mul(3n, n), k), 1n),
    s1,
    Equal.trans(Nat, x1, x2, Nat.sub(Nat.sub(Nat.mul(3n, n), k), 1n),
      s2,
      Equal.trans(Nat, x2, Nat.add(cost3, Nat.mul(rem3, 3n)),
        Nat.sub(Nat.sub(Nat.mul(3n, n), k), 1n),
        s3, CL.fillB_arith2(k, n, hk1, hknle))))

# At the second threshold the fill value is `3n - k`.
def CL.fillC(+k: Nat, +n: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hkn: {Nat.is_lt(k, n) == True{} : Bool},
    +hn: {n == Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), 1n) : Nat}) ->
  {B.all_candidates_fill(n, 1n, k)
   == Nat.sub(Nat.mul(3n, n), k) : Nat}:
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +h2n : {Nat.is_le(2n, n) == True{} : Bool} =
    NatProof.Nat.is_le_trans(2n, k, n, hk,
      NatProof.Nat.is_le_of_lt(k, n, hkn))
  +e1 : {Nat.is_le(n, 1n) == False{} : Bool} = CL.two_le_pred_false(n, h2n)
  +X : Nat = Nat.sub(k, 1n)
  +M : Nat = Nat.mul(X, X)
  +T : Nat = Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)
  +rem3 : Nat = Nat.sub(Nat.sub(n, 1n), Nat.mul(1n, X))
  +cap3 : Nat = Nat.mul(Nat.mul(1n, X), X)
  +cost3 : Nat = Nat.add(Nat.add(0n, Nat.mul(1n, 1n)),
    Nat.mul(Nat.mul(1n, X), 2n))
  +nx1 : Bool = Nat.is_le(Nat.sub(n, 1n), Nat.mul(1n, X))
  +nx2 : Bool = Nat.is_le(rem3, cap3)
  +nx3 : Bool = Nat.is_le(Nat.sub(rem3, cap3), Nat.mul(cap3, X))
  +x1 : Nat = B.all_fill_go(31n, Nat.sub(n, 1n), 2n, Nat.mul(1n, X),
    Nat.add(0n, Nat.mul(1n, 1n)), k, nx1)
  +x2 : Nat = B.all_fill_go(30n, rem3, 3n, cap3, cost3, k, nx2)
  +x3 : Nat = B.all_fill_go(29n, Nat.sub(rem3, cap3), 4n, Nat.mul(cap3, X),
    Nat.add(cost3, Nat.mul(cap3, 3n)), k, nx3)
  +em1 : {Nat.mul(1n, X) == X : Nat} = CB.CB.mul_one_l(X)
  +e2 : {nx1 == False{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.sub(n, 1n), Nat.mul(1n, X)),
      Nat.is_le(Nat.sub(n, 1n), X), False{},
      Equal.cong(Nat, Bool, z => Nat.is_le(Nat.sub(n, 1n), z),
        Nat.mul(1n, X), X, em1),
      CL.pred_le_false(k, n, hk1, hkn))
  +tid : {Nat.add(k, M) == T : Nat} = CL.thresh_id(k, hk1)
  +hn1 : {Nat.sub(n, 1n) == T : Nat} =
    Equal.trans(Nat, Nat.sub(n, 1n), Nat.sub(Nat.add(T, 1n), 1n), T,
      Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), n, Nat.add(T, 1n), hn),
      Equal.trans(Nat, Nat.sub(Nat.add(T, 1n), 1n),
        Nat.add(T, Nat.sub(1n, 1n)), T,
        CL.sub_add_one_r(T, 1n, {==}),
        Equal.trans(Nat, Nat.add(T, Nat.sub(1n, 1n)), Nat.add(T, 0n), T,
          {==}, NatProof.NatPrf.add_zero(T))))
  +hsub : {Nat.sub(Nat.sub(n, 1n), X) == Nat.add(M, 1n) : Nat} =
    Equal.trans(Nat, Nat.sub(Nat.sub(n, 1n), X), Nat.sub(T, X),
      Nat.add(M, 1n),
      Equal.cong(Nat, Nat, z => Nat.sub(z, X), Nat.sub(n, 1n), T, hn1),
      Equal.trans(Nat, Nat.sub(T, X), Nat.sub(Nat.add(k, M), X),
        Nat.add(M, 1n),
        Equal.cong(Nat, Nat, z => Nat.sub(z, X), T, Nat.add(k, M),
          Equal.sym(Nat, Nat.add(k, M), T, tid)),
        CL.sub_km(k, M, hk1)))
  +rem3eq : {rem3 == Nat.add(M, 1n) : Nat} =
    Equal.trans(Nat, rem3, Nat.sub(Nat.sub(n, 1n), X), Nat.add(M, 1n),
      Equal.cong(Nat, Nat, z => Nat.sub(Nat.sub(n, 1n), z), Nat.mul(1n, X),
        X, em1),
      hsub)
  +cap3eq : {cap3 == M : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(z, X), Nat.mul(1n, X), X, em1)
  +hltM : {Nat.is_lt(M, Nat.add(M, 1n)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(M, Nat.add(M, 1n)),
      Nat.is_lt(M, Nat.add(1n, M)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(M, z), Nat.add(M, 1n),
        Nat.add(1n, M), NatProof.NatPrf.add_comm(M, 1n)),
      NatProof.Nat.is_lt_succ_self(M))
  +hfalse : {Nat.is_le(Nat.add(M, 1n), M) == False{} : Bool} =
    CL.le_false_of_lt(M, Nat.add(M, 1n), hltM)
  +e3F1 : {Nat.is_le(rem3, cap3) == Nat.is_le(Nat.add(M, 1n), cap3) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_le(z, cap3), rem3, Nat.add(M, 1n),
      rem3eq)
  +e3F2 : {Nat.is_le(Nat.add(M, 1n), cap3)
           == Nat.is_le(Nat.add(M, 1n), M) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(M, 1n), z), cap3, M, cap3eq)
  +e3F : {nx2 == False{} : Bool} =
    Equal.trans(Bool, Nat.is_le(rem3, cap3), Nat.is_le(Nat.add(M, 1n), cap3),
      False{}, e3F1,
      Equal.trans(Bool, Nat.is_le(Nat.add(M, 1n), cap3),
        Nat.is_le(Nat.add(M, 1n), M), False{}, e3F2, hfalse))
  +hX1 : {Nat.is_le(1n, X) == True{} : Bool} =
    CL.sub_le_a(2n, k, 1n, hk)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    CL.one_le_mul(X, X, hX1, hX1)
  +hrem4 : {Nat.sub(rem3, cap3) == 1n : Nat} =
    Equal.trans(Nat, Nat.sub(rem3, cap3), Nat.sub(Nat.add(M, 1n), M), 1n,
      Equal.trans(Nat, Nat.sub(rem3, cap3),
        Nat.sub(Nat.add(M, 1n), cap3), Nat.sub(Nat.add(M, 1n), M),
        Equal.cong(Nat, Nat, z => Nat.sub(z, cap3), rem3, Nat.add(M, 1n),
          rem3eq),
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(M, 1n), z), cap3, M,
          cap3eq)),
      CL.sub_add_self(M, 1n))
  +cap4eq : {Nat.mul(cap3, X) == Nat.mul(M, X) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(z, X), cap3, M, cap3eq)
  +e4a : {Nat.is_le(Nat.sub(rem3, cap3), Nat.mul(cap3, X))
          == Nat.is_le(1n, Nat.mul(cap3, X)) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.mul(cap3, X)),
      Nat.sub(rem3, cap3), 1n, hrem4)
  +e4b : {Nat.is_le(1n, Nat.mul(cap3, X)) == Nat.is_le(1n, Nat.mul(M, X))
          : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_le(1n, z), Nat.mul(cap3, X),
      Nat.mul(M, X), cap4eq)
  +e4T : {nx3 == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.sub(rem3, cap3), Nat.mul(cap3, X)),
      Nat.is_le(1n, Nat.mul(cap3, X)), True{}, e4a,
      Equal.trans(Bool, Nat.is_le(1n, Nat.mul(cap3, X)),
        Nat.is_le(1n, Nat.mul(M, X)), True{}, e4b,
        CL.one_le_mul(M, X, hM1, hX1)))
  +s1 : {B.all_candidates_fill(n, 1n, k) == x1 : Nat} =
    CL.fillS(31n, n, 1n, 1n, 0n, k, Nat.is_le(n, 1n), e1, nx1, {==})
  +s2 : {x1 == x2 : Nat} =
    CL.fillS(30n, Nat.sub(n, 1n), 2n, Nat.mul(1n, X),
      Nat.add(0n, Nat.mul(1n, 1n)), k, nx1, e2, nx2, {==})
  +s3 : {x2 == x3 : Nat} =
    CL.fillS(29n, rem3, 3n, cap3, cost3, k, nx2, e3F, nx3, {==})
  +s4 : {x3 == Nat.add(Nat.add(cost3, Nat.mul(cap3, 3n)),
                        Nat.mul(Nat.sub(rem3, cap3), 4n)) : Nat} =
    CL.fillT(28n, Nat.sub(rem3, cap3), 4n, Nat.mul(cap3, X),
      Nat.add(cost3, Nat.mul(cap3, 3n)), k, nx3, e4T)
  Equal.trans(Nat, B.all_candidates_fill(n, 1n, k), x1,
    Nat.sub(Nat.mul(3n, n), k),
    s1,
    Equal.trans(Nat, x1, x2, Nat.sub(Nat.mul(3n, n), k),
      s2,
      Equal.trans(Nat, x2, x3, Nat.sub(Nat.mul(3n, n), k),
        s3,
        Equal.trans(Nat, x3,
          Nat.add(Nat.add(cost3, Nat.mul(cap3, 3n)),
            Nat.mul(Nat.sub(rem3, cap3), 4n)),
          Nat.sub(Nat.mul(3n, n), k),
          s4, CL.fillC_arith2(k, n, hk1, hn)))))

# `a <= b + 1` implies `a - 1 <= b`.
def CL.pred_le_add1(+a: Nat, +b: Nat,
    +h: {Nat.is_le(a, Nat.add(b, 1n)) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, 1n), b) == True{} : Bool}:
  match a:
    case 0n:
      NatProof.Nat.is_le_zero_l(b)
    case 1n+ap:
      +h1 : {Nat.is_le(1n+ap, Nat.add(b, 1n))
             == Nat.is_le(1n+ap, Nat.add(1n, b)) : Bool} =
        Equal.cong(Nat, Bool, z => Nat.is_le(1n+ap, z), Nat.add(b, 1n),
          Nat.add(1n, b), NatProof.NatPrf.add_comm(b, 1n))
      +hs : {Nat.is_le(1n+ap, Nat.add(1n, b)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(1n+ap, Nat.add(1n, b)),
          Nat.is_le(1n+ap, Nat.add(b, 1n)), True{},
          Equal.sym(Bool, Nat.is_le(1n+ap, Nat.add(b, 1n)),
            Nat.is_le(1n+ap, Nat.add(1n, b)), h1),
          h)
      +hp : {Nat.is_le(ap, b) == True{} : Bool} =
        NatProof.Nat.is_le_succ_inv(ap, b, hs)
      NatProof.Nat.is_le_eq_l(b, ap, Nat.sub(1n+ap, 1n),
        Equal.sym(Nat, Nat.sub(1n+ap, 1n), ap, CL.sub_one(ap)), hp)

# `a + d <= b + 1` implies `a - 1 <= b - d`.
def CL.sub1_le(+a: Nat, +b: Nat, +d: Nat,
    +h: {Nat.is_le(Nat.add(a, d), Nat.add(b, 1n)) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, 1n), Nat.sub(b, d)) == True{} : Bool}:
  match b:
    case 0n:
      match d:
        case 0n:
          +h0 : {Nat.is_le(a, Nat.add(0n, 1n)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(Nat.add(0n, 1n), Nat.add(a, 0n), a,
              NatProof.NatPrf.add_zero(a), h)
          +hp : {Nat.is_le(Nat.sub(a, 1n), 0n) == True{} : Bool} =
            CL.pred_le_add1(a, 0n, h0)
          NatProof.Nat.is_le_eq_r(Nat.sub(a, 1n), 0n, Nat.sub(0n, 0n),
            {==}, hp)
        case 1n+dp:
          +h1 : {Nat.is_le(Nat.add(1n, Nat.add(a, dp)), 1n) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(1n, Nat.add(a, 1n+dp),
              Nat.add(1n, Nat.add(a, dp)),
              NatProof.NatPrf.add_succ(a, dp), h)
          +h2 : {Nat.is_le(Nat.add(a, dp), 0n) == True{} : Bool} =
            NatProof.Nat.is_le_succ_inv(Nat.add(a, dp), 0n, h1)
          +h3 : {Nat.add(a, dp) == 0n : Nat} =
            NatProof.Nat.eq_zero_of_le_zero(Nat.add(a, dp), h2)
          +h4 : {Nat.is_le(a, Nat.add(a, dp)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(a, Nat.add(dp, a), Nat.add(a, dp),
              NatProof.NatPrf.add_comm(dp, a),
              NatProof.Nat.is_le_add_self_l(dp, a))
          +h5 : {Nat.is_le(a, 0n) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(a, Nat.add(a, dp), 0n, h3, h4)
          NatProof.Nat.is_le_trans(Nat.sub(a, 1n), a, 0n,
            CL.sub_le_self(a, 1n), h5)
    case 1n+bp:
      match d:
        case 0n:
          +h0 : {Nat.is_le(a, Nat.add(1n+bp, 1n)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(Nat.add(1n+bp, 1n), Nat.add(a, 0n), a,
              NatProof.NatPrf.add_zero(a), h)
          +hp : {Nat.is_le(Nat.sub(a, 1n), 1n+bp) == True{} : Bool} =
            CL.pred_le_add1(a, 1n+bp, h0)
          NatProof.Nat.is_le_eq_r(Nat.sub(a, 1n), 1n+bp,
            Nat.sub(1n+bp, 0n),
            Equal.sym(Nat, Nat.sub(1n+bp, 0n), 1n+bp,
              CL.sub_zero_r(1n+bp)), hp)
        case 1n+dp:
          +h1 : {Nat.is_le(Nat.add(1n, Nat.add(a, dp)),
                           Nat.add(1n, Nat.add(bp, 1n))) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(Nat.add(1n, Nat.add(bp, 1n)),
              Nat.add(a, 1n+dp), Nat.add(1n, Nat.add(a, dp)),
              NatProof.NatPrf.add_succ(a, dp), h)
          +h2 : {Nat.is_le(Nat.add(a, dp), Nat.add(bp, 1n)) == True{} : Bool} =
            NatProof.Nat.is_le_succ_inv(Nat.add(a, dp), Nat.add(bp, 1n), h1)
          CL.sub1_le(a, bp, dp, h2)

# `a <= b` false gives `b < a`.
def CL.lt_of_le_false(a: Nat, b: Nat,
    +e: {Nat.is_le(a, b) == False{} : Bool}) ->
  {Nat.is_lt(b, a) == True{} : Bool}:
  match a b:
    case 0n _:
      Empty.absurd({Nat.is_lt(b, 0n) == True{} : Bool},
        Logic.Proof.true_ne_false(
          Equal.trans(Bool, True{}, Nat.is_le(0n, b), False{},
            Equal.sym(Bool, Nat.is_le(0n, b), True{},
              NatProof.Nat.is_le_zero_l(b)), e)))
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      CL.lt_of_le_false(ap, bp, e)

# `a < b` gives `a + 1 <= b`.
def CL.le_succ_of_lt(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, 1n), b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_le(Nat.add(0n, 1n), 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      NatProof.Nat.is_le_zero_l(bp)
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(Nat.add(1n+ap, 1n), 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      CL.le_succ_of_lt(ap, bp, h)

# The first level of the class sum already gives `m - k`.
def CL.A_ge_sub(+k: Nat, +m: Nat) ->
  {Nat.is_le(Nat.sub(m, k), CL.A(k, m)) == True{} : Bool}:
  +hsplit : {CL.A(k, m) == Nat.add(Nat.sub(m, k),
     CL.asum(k, m, 1n, Nat.add(m, 23n), Nat.mul(k, k))) : Nat} =
    CL.A_split(k, m)
  +AS : Nat = CL.asum(k, m, 1n, Nat.add(m, 23n), Nat.mul(k, k))
  +h1 : {Nat.is_le(Nat.sub(m, k), Nat.add(AS, Nat.sub(m, k))) == True{} : Bool} =
    NatProof.Nat.is_le_add_self_l(AS, Nat.sub(m, k))
  +h2 : {Nat.is_le(Nat.sub(m, k), Nat.add(Nat.sub(m, k), AS))
         == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(m, k), Nat.add(AS, Nat.sub(m, k)),
      Nat.add(Nat.sub(m, k), AS),
      NatProof.NatPrf.add_comm(AS, Nat.sub(m, k)), h1)
  NatProof.Nat.is_le_eq_r(Nat.sub(m, k), Nat.add(Nat.sub(m, k), AS),
    CL.A(k, m),
    Equal.sym(Nat, CL.A(k, m), Nat.add(Nat.sub(m, k), AS), hsplit), h2)
# The fill branch stays below `2m + A(k, m)` up to the second threshold.
def CL.fill_le_lin(+k: Nat, +m: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hm2: {Nat.is_le(2n, m) == True{} : Bool},
    +hmT: {Nat.is_le(m, Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), 1n))
            == True{} : Bool},
    b: Bool, +eb: {b == Nat.is_le(m, k) : Bool},
    c: Bool, +ec: {c == Nat.is_le(m, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n))
                     : Bool}) ->
  {Nat.is_le(B.all_candidates_fill(m, 1n, k),
             Nat.add(Nat.mul(2n, m), CL.A(k, m))) == True{} : Bool}:
  match b:
    case True{}:
      +hnk : {Nat.is_le(m, k) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_le(m, k), eb)
      +hfill : {B.all_candidates_fill(m, 1n, k)
                == Nat.sub(Nat.mul(2n, m), 1n) : Nat} =
        CL.fillA(k, m, hk, hm2, hnk)
      +hself : {Nat.is_le(Nat.sub(Nat.mul(2n, m), 1n), Nat.mul(2n, m))
                == True{} : Bool} =
        CL.sub_le_self(Nat.mul(2n, m), 1n)
      +hadd : {Nat.is_le(Nat.mul(2n, m),
                  Nat.add(Nat.mul(2n, m), CL.A(k, m))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.mul(2n, m),
          Nat.add(CL.A(k, m), Nat.mul(2n, m)),
          Nat.add(Nat.mul(2n, m), CL.A(k, m)),
          NatProof.NatPrf.add_comm(CL.A(k, m), Nat.mul(2n, m)),
          NatProof.Nat.is_le_add_self_l(CL.A(k, m), Nat.mul(2n, m)))
      +h12 : {Nat.is_le(Nat.sub(Nat.mul(2n, m), 1n),
                  Nat.add(Nat.mul(2n, m), CL.A(k, m))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.sub(Nat.mul(2n, m), 1n),
          Nat.mul(2n, m), Nat.add(Nat.mul(2n, m), CL.A(k, m)), hself, hadd)
      NatProof.Nat.is_le_eq_l(
        Nat.add(Nat.mul(2n, m), CL.A(k, m)),
        Nat.sub(Nat.mul(2n, m), 1n),
        B.all_candidates_fill(m, 1n, k),
        Equal.sym(Nat, B.all_candidates_fill(m, 1n, k),
          Nat.sub(Nat.mul(2n, m), 1n), hfill),
        h12)
    case False{}:
      match c:
        case True{}:
          +hnT : {Nat.is_le(m, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n))
                   == True{} : Bool} =
            Equal.sym(Bool, True{},
              Nat.is_le(m, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), ec)
          +ef : {Nat.is_le(m, k) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_le(m, k), eb)
          +hkn : {Nat.is_lt(k, m) == True{} : Bool} =
            CL.lt_of_le_false(m, k, ef)
          +hfill : {B.all_candidates_fill(m, 1n, k)
                    == Nat.sub(Nat.sub(Nat.mul(3n, m), k), 1n) : Nat} =
            CL.fillB(k, m, hk, hkn, hnT)
          +hAge : {Nat.is_le(Nat.sub(m, k), CL.A(k, m)) == True{} : Bool} =
            CL.A_ge_sub(k, m)
          +hb : {Nat.is_le(Nat.add(Nat.mul(2n, m), Nat.sub(m, k)),
                     Nat.add(Nat.mul(2n, m), CL.A(k, m))) == True{} : Bool} =
            NatProof.Nat.is_le_add_l(Nat.sub(m, k), CL.A(k, m),
              Nat.mul(2n, m), hAge)
          +e3a : {Nat.mul(3n, m) == Nat.add(m, Nat.mul(2n, m)) : Nat} = {==}
          +e3b : {Nat.add(m, Nat.mul(2n, m))
                  == Nat.add(m, Nat.add(m, m)) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.add(m, z), Nat.mul(2n, m),
              Nat.add(m, m), CL.mul2(m))
          +e3c : {Nat.add(m, Nat.add(m, m))
                  == Nat.add(Nat.add(m, m), m) : Nat} =
            Equal.sym(Nat, Nat.add(Nat.add(m, m), m),
              Nat.add(m, Nat.add(m, m)),
              NatProof.NatPrf.add_assoc(m, m, m))
          +e3d : {Nat.add(Nat.add(m, m), m)
                  == Nat.add(Nat.mul(2n, m), m) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.add(z, m), Nat.add(m, m),
              Nat.mul(2n, m),
              Equal.sym(Nat, Nat.mul(2n, m), Nat.add(m, m), CL.mul2(m)))
          +e3 : {Nat.mul(3n, m) == Nat.add(Nat.mul(2n, m), m) : Nat} =
            Equal.trans(Nat, Nat.mul(3n, m), Nat.add(m, Nat.mul(2n, m)),
              Nat.add(Nat.mul(2n, m), m), e3a,
              Equal.trans(Nat, Nat.add(m, Nat.mul(2n, m)),
                Nat.add(m, Nat.add(m, m)), Nat.add(Nat.mul(2n, m), m),
                e3b,
                Equal.trans(Nat, Nat.add(m, Nat.add(m, m)),
                  Nat.add(Nat.add(m, m), m), Nat.add(Nat.mul(2n, m), m),
                  e3c, e3d)))
          +ha1 : {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(3n, m), k), 1n),
                     Nat.sub(Nat.mul(3n, m), k)) == True{} : Bool} =
            CL.sub_le_self(Nat.sub(Nat.mul(3n, m), k), 1n)
          +ha2 : {Nat.is_le(Nat.sub(Nat.mul(3n, m), k),
                     Nat.sub(Nat.add(Nat.mul(2n, m), m), k))
                  == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(Nat.sub(Nat.mul(3n, m), k),
              Nat.sub(Nat.mul(3n, m), k),
              Nat.sub(Nat.add(Nat.mul(2n, m), m), k),
              Equal.cong(Nat, Nat, z => Nat.sub(z, k), Nat.mul(3n, m),
                Nat.add(Nat.mul(2n, m), m), e3),
              NatProof.Nat.is_le_refl(Nat.sub(Nat.mul(3n, m), k)))
          +ha3 : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, m), m), k),
                     Nat.add(Nat.mul(2n, m), Nat.sub(m, k)))
                  == True{} : Bool} =
            CL.sub_add_out(Nat.mul(2n, m), m, k)
          +ha : {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(3n, m), k), 1n),
                     Nat.add(Nat.mul(2n, m), Nat.sub(m, k)))
                 == True{} : Bool} =
            NatProof.Nat.is_le_trans(
              Nat.sub(Nat.sub(Nat.mul(3n, m), k), 1n),
              Nat.sub(Nat.mul(3n, m), k),
              Nat.add(Nat.mul(2n, m), Nat.sub(m, k)), ha1,
              NatProof.Nat.is_le_trans(Nat.sub(Nat.mul(3n, m), k),
                Nat.sub(Nat.add(Nat.mul(2n, m), m), k),
                Nat.add(Nat.mul(2n, m), Nat.sub(m, k)), ha2, ha3))
          +h : {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(3n, m), k), 1n),
                    Nat.add(Nat.mul(2n, m), CL.A(k, m))) == True{} : Bool} =
            NatProof.Nat.is_le_trans(
              Nat.sub(Nat.sub(Nat.mul(3n, m), k), 1n),
              Nat.add(Nat.mul(2n, m), Nat.sub(m, k)),
              Nat.add(Nat.mul(2n, m), CL.A(k, m)), ha, hb)
          NatProof.Nat.is_le_eq_l(
            Nat.add(Nat.mul(2n, m), CL.A(k, m)),
            Nat.sub(Nat.sub(Nat.mul(3n, m), k), 1n),
            B.all_candidates_fill(m, 1n, k),
            Equal.sym(Nat, B.all_candidates_fill(m, 1n, k),
              Nat.sub(Nat.sub(Nat.mul(3n, m), k), 1n), hfill),
            h)
        case False{}:
          +ef2 : {Nat.is_le(m, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n))
                   == False{} : Bool} =
            Equal.sym(Bool, False{},
              Nat.is_le(m, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), ec)
          +hgt : {Nat.is_lt(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), m)
                   == True{} : Bool} =
            CL.lt_of_le_false(m, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n),
              ef2)
          +hm_eq : {m == Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), 1n)
                     : Nat} =
            CoverList.Cover.is_le_antisym(m,
              Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), 1n), hmT,
              CL.le_succ_of_lt(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), m,
                hgt))
          +ef : {Nat.is_le(m, k) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_le(m, k), eb)
          +hkn : {Nat.is_lt(k, m) == True{} : Bool} =
            CL.lt_of_le_false(m, k, ef)
          +hfill : {B.all_candidates_fill(m, 1n, k)
                    == Nat.sub(Nat.mul(3n, m), k) : Nat} =
            CL.fillC(k, m, hk, hkn, hm_eq)
          +hAge : {Nat.is_le(Nat.sub(m, k), CL.A(k, m)) == True{} : Bool} =
            CL.A_ge_sub(k, m)
          +hkm : {Nat.is_le(k, m) == True{} : Bool} =
            NatProof.Nat.is_le_of_lt(k, m, hkn)
          +e3a : {Nat.mul(3n, m) == Nat.add(m, Nat.mul(2n, m)) : Nat} = {==}
          +e3b : {Nat.add(m, Nat.mul(2n, m))
                  == Nat.add(m, Nat.add(m, m)) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.add(m, z), Nat.mul(2n, m),
              Nat.add(m, m), CL.mul2(m))
          +e3c : {Nat.add(m, Nat.add(m, m))
                  == Nat.add(Nat.add(m, m), m) : Nat} =
            Equal.sym(Nat, Nat.add(Nat.add(m, m), m),
              Nat.add(m, Nat.add(m, m)),
              NatProof.NatPrf.add_assoc(m, m, m))
          +e3d : {Nat.add(Nat.add(m, m), m)
                  == Nat.add(Nat.mul(2n, m), m) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.add(z, m), Nat.add(m, m),
              Nat.mul(2n, m),
              Equal.sym(Nat, Nat.mul(2n, m), Nat.add(m, m), CL.mul2(m)))
          +e3 : {Nat.mul(3n, m) == Nat.add(Nat.mul(2n, m), m) : Nat} =
            Equal.trans(Nat, Nat.mul(3n, m), Nat.add(m, Nat.mul(2n, m)),
              Nat.add(Nat.mul(2n, m), m), e3a,
              Equal.trans(Nat, Nat.add(m, Nat.mul(2n, m)),
                Nat.add(m, Nat.add(m, m)), Nat.add(Nat.mul(2n, m), m),
                e3b,
                Equal.trans(Nat, Nat.add(m, Nat.add(m, m)),
                  Nat.add(Nat.add(m, m), m), Nat.add(Nat.mul(2n, m), m),
                  e3c, e3d)))
          +e_swap : {Nat.add(Nat.mul(2n, m), Nat.sub(m, k))
                     == Nat.sub(Nat.add(Nat.mul(2n, m), m), k) : Nat} =
            CL.add_sub_swap(m, k, Nat.mul(2n, m), hkm)
          +e_sub : {Nat.sub(Nat.add(Nat.mul(2n, m), m), k)
                    == Nat.sub(Nat.mul(3n, m), k) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.sub(z, k),
              Nat.add(Nat.mul(2n, m), m), Nat.mul(3n, m),
              Equal.sym(Nat, Nat.mul(3n, m),
                Nat.add(Nat.mul(2n, m), m), e3))
          +hb : {Nat.is_le(Nat.add(Nat.mul(2n, m), Nat.sub(m, k)),
                     Nat.add(Nat.mul(2n, m), CL.A(k, m))) == True{} : Bool} =
            NatProof.Nat.is_le_add_l(Nat.sub(m, k), CL.A(k, m),
              Nat.mul(2n, m), hAge)
          +h : {Nat.is_le(Nat.sub(Nat.mul(3n, m), k),
                    Nat.add(Nat.mul(2n, m), CL.A(k, m))) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(
              Nat.add(Nat.mul(2n, m), CL.A(k, m)),
              Nat.add(Nat.mul(2n, m), Nat.sub(m, k)),
              Nat.sub(Nat.mul(3n, m), k),
              Equal.trans(Nat, Nat.add(Nat.mul(2n, m), Nat.sub(m, k)),
                Nat.sub(Nat.add(Nat.mul(2n, m), m), k),
                Nat.sub(Nat.mul(3n, m), k), e_swap, e_sub),
              hb)
          NatProof.Nat.is_le_eq_l(
            Nat.add(Nat.mul(2n, m), CL.A(k, m)),
            Nat.sub(Nat.mul(3n, m), k),
            B.all_candidates_fill(m, 1n, k),
            Equal.sym(Nat, B.all_candidates_fill(m, 1n, k),
              Nat.sub(Nat.mul(3n, m), k), hfill),
            h)
# From `a + b <= c` conclude `b <= c - a`.
def CL.le_sub_of_add_le(+a: Nat, +b: Nat, +c: Nat,
    +h: {Nat.is_le(Nat.add(a, b), c) == True{} : Bool}) ->
  {Nat.is_le(b, Nat.sub(c, a)) == True{} : Bool}:
  match a c:
    case 0n 0n:
      h
    case 0n 1n+cp:
      h
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(b, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+cp:
      CL.le_sub_of_add_le(ap, b, cp, h)

# The table entry at `p` is at least `p` when the table fact holds there.
def CL.ix_ge_p(+k: Nat, +M: Nat, +p: Nat,
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool},
    +hlt: {Nat.is_lt(p, M) == True{} : Bool}) ->
  {Nat.is_le(p, CL.ix(p, CL.vals(k, M))) == True{} : Bool}:
  match p:
    case 0n:
      NatProof.Nat.is_le_zero_l(CL.ix(0n, CL.vals(k, M)))
    case 1n+q:
      +hix : {CL.ixlb(k, CL.vals(k, M), 1n+q) == True{} : Bool} =
        CL.tlbk_get(k, CL.vals(k, M), M, 0n, 1n+q, htab, hlt)
      +hp1 : {Nat.is_le(Nat.add(1n+q, 1n), Nat.add(1n+q, 1n+q))
              == True{} : Bool} =
        NatProof.Nat.is_le_add_l(1n, 1n+q, 1n+q, NatProof.Nat.is_le_zero_l(q))
      +e2 : {Nat.add(1n+q, 1n+q) == Nat.mul(2n, 1n+q) : Nat} =
        Equal.sym(Nat, Nat.mul(2n, 1n+q), Nat.add(1n+q, 1n+q),
          KU.KU.two_mul_eq_add(1n+q))
      +hstep : {Nat.is_le(Nat.add(1n+q, 1n), Nat.mul(2n, 1n+q))
                == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(1n+q, 1n), Nat.add(1n+q, 1n+q),
          Nat.mul(2n, 1n+q), e2, hp1)
      +hleA : {Nat.is_le(Nat.mul(2n, 1n+q),
                  Nat.add(Nat.mul(2n, 1n+q), CL.A(k, 1n+q))) == True{} : Bool} =
        CB.CB.is_le_add_self_r(Nat.mul(2n, 1n+q), CL.A(k, 1n+q))
      +h1 : {Nat.is_le(Nat.add(1n+q, 1n),
                Nat.add(Nat.mul(2n, 1n+q), CL.A(k, 1n+q))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.add(1n+q, 1n), Nat.mul(2n, 1n+q),
          Nat.add(Nat.mul(2n, 1n+q), CL.A(k, 1n+q)), hstep, hleA)
      +h1c : {Nat.is_le(Nat.add(1n, 1n+q),
                Nat.add(Nat.mul(2n, 1n+q), CL.A(k, 1n+q))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(
          Nat.add(Nat.mul(2n, 1n+q), CL.A(k, 1n+q)),
          Nat.add(1n+q, 1n), Nat.add(1n, 1n+q),
          NatProof.NatPrf.add_comm(1n+q, 1n), h1)
      +h2 : {Nat.is_le(1n+q,
                Nat.sub(Nat.add(Nat.mul(2n, 1n+q), CL.A(k, 1n+q)), 1n))
             == True{} : Bool} =
        CL.le_sub_of_add_le(1n, 1n+q,
          Nat.add(Nat.mul(2n, 1n+q), CL.A(k, 1n+q)), h1c)
      NatProof.Nat.is_le_trans(1n+q,
        Nat.sub(Nat.add(Nat.mul(2n, 1n+q), CL.A(k, 1n+q)), 1n),
        CL.ix(1n+q, CL.vals(k, M)), h2, hix)

# The class minimum is at least the number of candidates it places, while the
# table entries below the total are at least their index.
def CL.sm_ge_n(+k: Nat, +M: Nat, +t: Nat, +j: Nat, +c: Nat,
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool},
    +hlt: {Nat.is_lt(Nat.add(t, c), M) == True{} : Bool},
    +hj: {Nat.is_le(1n, j) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(t, c), CL.sm(CL.vals(k, M), t, j, c)) == True{} : Bool}:
  match t:
    case 0n:
      CL.ix_ge_p(k, M, c, htab, hlt)
    case 1n+tp:
      match j:
        case 0n:
          Empty.absurd(
            {Nat.is_le(Nat.add(1n+tp, c), CL.sm(CL.vals(k, M), 1n+tp, 0n, c))
             == True{} : Bool},
            Logic.Proof.false_ne_true(hj))
        case 1n:
          +esh : {Nat.add(1n+tp, c) == Nat.add(tp, Nat.add(c, 1n)) : Nat} =
            CL.add_shift(tp, c)
          +hlt1 : {Nat.is_lt(Nat.add(tp, Nat.add(c, 1n)), M) == True{} : Bool} =
            CB.CB.lt_eq_l(M, Nat.add(1n+tp, c), Nat.add(tp, Nat.add(c, 1n)),
              esh, hlt)
          +ih : {Nat.is_le(Nat.add(tp, Nat.add(c, 1n)),
                    CL.sm(CL.vals(k, M), tp, 1n, Nat.add(c, 1n)))
                 == True{} : Bool} =
            CL.sm_ge_n(k, M, tp, 1n, Nat.add(c, 1n), htab, hlt1, {==})
          NatProof.Nat.is_le_eq_l(
            CL.sm(CL.vals(k, M), tp, 1n, Nat.add(c, 1n)),
            Nat.add(tp, Nat.add(c, 1n)), Nat.add(1n+tp, c),
            Equal.sym(Nat, Nat.add(1n+tp, c),
              Nat.add(tp, Nat.add(c, 1n)), esh), ih)
        case 1n+1n+pp:
          +esh : {Nat.add(1n+tp, c) == Nat.add(tp, Nat.add(c, 1n)) : Nat} =
            CL.add_shift(tp, c)
          +hlt1 : {Nat.is_lt(Nat.add(tp, Nat.add(c, 1n)), M) == True{} : Bool} =
            CB.CB.lt_eq_l(M, Nat.add(1n+tp, c), Nat.add(tp, Nat.add(c, 1n)),
              esh, hlt)
          +ihA : {Nat.is_le(Nat.add(tp, Nat.add(c, 1n)),
                     CL.sm(CL.vals(k, M), tp, Nat.add(2n, pp),
                       Nat.add(c, 1n))) == True{} : Bool} =
            CL.sm_ge_n(k, M, tp, Nat.add(2n, pp), Nat.add(c, 1n), htab,
              hlt1, CB.CB.is_le_add_self_r(1n, 1n+pp))
          +hA : {Nat.is_le(Nat.add(1n+tp, c),
                    CL.sm(CL.vals(k, M), tp, Nat.add(2n, pp),
                      Nat.add(c, 1n))) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(
              CL.sm(CL.vals(k, M), tp, Nat.add(2n, pp),
                Nat.add(c, 1n)),
              Nat.add(tp, Nat.add(c, 1n)), Nat.add(1n+tp, c),
              Equal.sym(Nat, Nat.add(1n+tp, c),
                Nat.add(tp, Nat.add(c, 1n)), esh), ihA)
          +hcle : {Nat.is_le(c, Nat.add(tp, Nat.add(c, 1n))) == True{} : Bool} =
            NatProof.Nat.is_le_trans(c, Nat.add(tp, c),
              Nat.add(tp, Nat.add(c, 1n)),
              NatProof.Nat.is_le_add_self_l(tp, c),
              NatProof.Nat.is_le_add_l(c, Nat.add(c, 1n), tp,
                CB.CB.is_le_add_self_r(c, 1n)))
          +hcM : {Nat.is_lt(c, M) == True{} : Bool} =
            NatProof.Nat.is_le_lt_trans(c, Nat.add(tp, Nat.add(c, 1n)), M,
              hcle, hlt1)
          +hixc : {Nat.is_le(c, CL.ix(c, CL.vals(k, M))) == True{} : Bool} =
            CL.ix_ge_p(k, M, c, htab, hcM)
          +h1c : {Nat.is_le(1n, Nat.add(c, 1n)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(1n, Nat.add(1n, c), Nat.add(c, 1n),
              NatProof.NatPrf.add_comm(1n, c),
              NatProof.Nat.is_le_zero_l(c))
          +hltb : {Nat.is_lt(Nat.add(tp, 1n), M) == True{} : Bool} =
            NatProof.Nat.is_le_lt_trans(Nat.add(tp, 1n),
              Nat.add(tp, Nat.add(c, 1n)), M,
              NatProof.Nat.is_le_add_l(1n, Nat.add(c, 1n), tp, h1c), hlt1)
          +ihB : {Nat.is_le(Nat.add(tp, 1n),
                     CL.sm(CL.vals(k, M), tp, Nat.add(1n, pp), 1n))
                  == True{} : Bool} =
            CL.sm_ge_n(k, M, tp, Nat.add(1n, pp), 1n, htab, hltb,
              CB.CB.is_le_add_self_r(1n, pp))
          +hcomb : {Nat.is_le(Nat.add(c, Nat.add(tp, 1n)),
                       Nat.add(CL.ix(c, CL.vals(k, M)),
                         CL.sm(CL.vals(k, M), tp, Nat.add(1n, pp), 1n)))
                    == True{} : Bool} =
            CB.CB.is_le_add(c, CL.ix(c, CL.vals(k, M)),
              Nat.add(tp, 1n),
              CL.sm(CL.vals(k, M), tp, Nat.add(1n, pp), 1n), hixc, ihB)
          +eB : {Nat.add(1n+tp, c) == Nat.add(c, Nat.add(tp, 1n)) : Nat} =
            Equal.trans(Nat, Nat.add(1n+tp, c),
              Nat.add(1n, Nat.add(tp, c)), Nat.add(c, Nat.add(tp, 1n)),
              {==},
              Equal.trans(Nat, Nat.add(1n, Nat.add(tp, c)),
                Nat.add(1n, Nat.add(c, tp)), Nat.add(c, Nat.add(tp, 1n)),
                Equal.cong(Nat, Nat, z => Nat.add(1n, z),
                  Nat.add(tp, c), Nat.add(c, tp),
                  NatProof.NatPrf.add_comm(tp, c)),
                Equal.trans(Nat, Nat.add(1n, Nat.add(c, tp)),
                  Nat.add(c, Nat.add(1n, tp)), Nat.add(c, Nat.add(tp, 1n)),
                  Equal.sym(Nat, Nat.add(c, Nat.add(1n, tp)),
                    Nat.add(1n, Nat.add(c, tp)),
                    NatProof.NatPrf.add_succ(c, tp)),
                  Equal.cong(Nat, Nat, z => Nat.add(c, z),
                    Nat.add(1n, tp), Nat.add(tp, 1n),
                    NatProof.NatPrf.add_comm(1n, tp)))))
          +hB : {Nat.is_le(Nat.add(1n+tp, c),
                    Nat.add(CL.ix(c, CL.vals(k, M)),
                      CL.sm(CL.vals(k, M), tp, Nat.add(1n, pp), 1n)))
                  == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(
              Nat.add(CL.ix(c, CL.vals(k, M)),
                CL.sm(CL.vals(k, M), tp, Nat.add(1n, pp), 1n)),
              Nat.add(c, Nat.add(tp, 1n)), Nat.add(1n+tp, c),
              Equal.sym(Nat, Nat.add(1n+tp, c),
                Nat.add(c, Nat.add(tp, 1n)), eB), hcomb)
          CL.min_ge(
            CL.sm(CL.vals(k, M), tp, Nat.add(2n, pp), Nat.add(c, 1n)),
            Nat.add(CL.ix(c, CL.vals(k, M)),
              CL.sm(CL.vals(k, M), tp, Nat.add(1n, pp), 1n)),
            Nat.add(1n+tp, c), hA, hB)

# ---------------------------------------------------------------------------
# The table facts of a grown table
# ---------------------------------------------------------------------------
#
# `CL.vals(k, M)` is the table of `CL.vals(k, M-1)` with one entry appended, and
# the appended entry does not change the facts below the old length. These two
# lemmas move `CL.tlbk` from a table to the table with one more value, which is
# the induction step of the table facts.

# One table fact survives an append when the index stays below the old length.
def CL.ixlb_app1(+k: Nat, +p: Nat, +xs: +List<Nat>, +v: Nat,
    +hlt: {Nat.is_lt(p, List.length(&2, Nat, xs)) == True{} : Bool},
    +h: {CL.ixlb(k, xs, p) == True{} : Bool}) ->
  {CL.ixlb(k, CL.app1(xs, v), p) == True{} : Bool}:
  +e : {CL.ix(p, CL.app1(xs, v)) == CL.ix(p, xs) : Nat} =
    CL.ix_app1_le(p, xs, v, hlt)
  NatProof.Nat.is_le_eq_r(
    Nat.sub(Nat.add(Nat.mul(2n, p), CL.A(k, p)), 1n),
    CL.ix(p, xs), CL.ix(p, CL.app1(xs, v)),
    Equal.sym(Nat, CL.ix(p, CL.app1(xs, v)), CL.ix(p, xs), e), h)

# The table facts from `p` up to `p + fuel` survive an append when all those
# indices stay below the old length.
def CL.tlbk_app1(+k: Nat, +xs: +List<Nat>, +v: Nat, +fuel: Nat, +p: Nat,
    +hle: {Nat.is_le(Nat.add(p, fuel), List.length(&2, Nat, xs)) == True{} : Bool},
    +h: {CL.tlbk(k, xs, fuel, p) == True{} : Bool}) ->
  {CL.tlbk(k, CL.app1(xs, v), fuel, p) == True{} : Bool}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      +hpair : {Nat.is_le(Nat.add(Nat.add(p, 1n), f), List.length(&2, Nat, xs)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(List.length(&2, Nat, xs),
          Nat.add(p, 1n+f), Nat.add(Nat.add(p, 1n), f),
          Equal.sym(Nat, Nat.add(Nat.add(p, 1n), f), Nat.add(p, 1n+f),
            NatProof.NatPrf.add_assoc(p, 1n, f)), hle)
      +hlt : {Nat.is_lt(p, List.length(&2, Nat, xs)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(p, Nat.add(p, 1n),
          List.length(&2, Nat, xs), CB.CB.lt_add_one(p),
          NatProof.Nat.is_le_trans(Nat.add(p, 1n), Nat.add(p, 1n+f),
            List.length(&2, Nat, xs),
            NatProof.Nat.is_le_add_l(1n, 1n+f, p,
              CB.CB.is_le_add_self_r(1n, f)), hle))
      +hi : {CL.ixlb(k, CL.app1(xs, v), p) == True{} : Bool} =
        CL.ixlb_app1(k, p, xs, v, hlt,
          Logic.Proof.and_true_l(CL.ixlb(k, xs, p),
            CL.tlbk(k, xs, f, Nat.add(p, 1n)), h))
      +ht : {CL.tlbk(k, xs, f, Nat.add(p, 1n)) == True{} : Bool} =
        Logic.Proof.and_true_r(CL.ixlb(k, xs, p),
          CL.tlbk(k, xs, f, Nat.add(p, 1n)), h)
      +hr : {CL.tlbk(k, CL.app1(xs, v), f, Nat.add(p, 1n)) == True{} : Bool} =
        CL.tlbk_app1(k, xs, v, f, Nat.add(p, 1n), hpair, ht)
      Logic.Proof.and_intro(CL.ixlb(k, CL.app1(xs, v), p),
        CL.tlbk(k, CL.app1(xs, v), f, Nat.add(p, 1n)), hi, hr)

# The table fact at zero is trivial: the left side is `0 - 1 = 0`.
def CL.ixlb_zero(+k: Nat, +xs: +List<Nat>) ->
  {CL.ixlb(k, xs, 0n) == True{} : Bool}:
  NatProof.Nat.is_le_zero_l(CL.ix(0n, xs))

# The entry at `mp` of `CL.vals(k, 1 + mp)` is the appended value, the model
# value at `mp`.
def CL.ix_vals_len(+k: Nat, +mp: Nat) ->
  {CL.ix(mp, CL.vals(k, Nat.add(1n, mp))) == CL.fmin(mp, k, k) : Nat}:
  +xs : +List<Nat> = CL.vals(k, mp)
  +v : Nat = CL.fminT(xs, mp, k, k)
  +e1 : {List.length(&2, Nat, xs) == mp : Nat} = CL.len_vals(k, mp)
  +e2 : {CL.ix(mp, CL.app1(xs, v))
         == CL.ix(List.length(&2, Nat, xs), CL.app1(xs, v)) : Nat} =
    Equal.cong(Nat, Nat, z => CL.ix(z, CL.app1(xs, v)), mp,
      List.length(&2, Nat, xs), Equal.sym(Nat, List.length(&2, Nat, xs), mp, e1))
  +e3 : {CL.ix(List.length(&2, Nat, xs), CL.app1(xs, v))
         == CL.fmin(mp, k, k) : Nat} =
    Equal.trans(Nat, CL.ix(List.length(&2, Nat, xs), CL.app1(xs, v)), v,
      CL.fmin(mp, k, k), CL.ix_app1_len(xs, v), {==})
  Equal.trans(Nat, CL.ix(mp, CL.vals(k, Nat.add(1n, mp))),
    CL.ix(List.length(&2, Nat, xs), CL.app1(xs, v)),
    CL.fmin(mp, k, k), e2, e3)

# The table facts from `p` up to `p + fuel` and the fact at `p + fuel` give the
# facts up to one index further. `CL.tlbk` is head first, so the new index is
# appended by induction on the fuel.
def CL.tlbk_snoc(+k: Nat, +xs: +List<Nat>, +fuel: Nat, +p: Nat,
    +h: {CL.tlbk(k, xs, fuel, p) == True{} : Bool},
    +hi: {CL.ixlb(k, xs, Nat.add(p, fuel)) == True{} : Bool}) ->
  {CL.tlbk(k, xs, Nat.add(1n, fuel), p) == True{} : Bool}:
  match fuel:
    case 0n:
      +hi0 : {CL.ixlb(k, xs, p) == True{} : Bool} =
        Equal.trans(Bool, CL.ixlb(k, xs, p), CL.ixlb(k, xs, Nat.add(p, 0n)),
          True{},
          Equal.sym(Bool, CL.ixlb(k, xs, Nat.add(p, 0n)), CL.ixlb(k, xs, p),
            Equal.cong(Nat, Bool, z => CL.ixlb(k, xs, z), Nat.add(p, 0n), p,
              NatProof.NatPrf.add_zero(p))),
          hi)
      Logic.Proof.and_intro(CL.ixlb(k, xs, p), CL.tlbk(k, xs, 0n, Nat.add(p, 1n)),
        hi0, {==})
    case 1n+f:
      +hp : {CL.ixlb(k, xs, p) == True{} : Bool} =
        Logic.Proof.and_true_l(CL.ixlb(k, xs, p),
          CL.tlbk(k, xs, f, Nat.add(p, 1n)), h)
      +ht : {CL.tlbk(k, xs, f, Nat.add(p, 1n)) == True{} : Bool} =
        Logic.Proof.and_true_r(CL.ixlb(k, xs, p),
          CL.tlbk(k, xs, f, Nat.add(p, 1n)), h)
      +hi2 : {CL.ixlb(k, xs, Nat.add(Nat.add(p, 1n), f)) == True{} : Bool} =
        Equal.trans(Bool, CL.ixlb(k, xs, Nat.add(Nat.add(p, 1n), f)),
          CL.ixlb(k, xs, Nat.add(p, 1n+f)), True{},
          Equal.cong(Nat, Bool, z => CL.ixlb(k, xs, z),
            Nat.add(Nat.add(p, 1n), f), Nat.add(p, 1n+f),
            NatProof.NatPrf.add_assoc(p, 1n, f)),
          hi)
      +hr : {CL.tlbk(k, xs, Nat.add(1n, f), Nat.add(p, 1n)) == True{} : Bool} =
        CL.tlbk_snoc(k, xs, f, Nat.add(p, 1n), ht, hi2)
      Logic.Proof.and_intro(CL.ixlb(k, xs, p),
        CL.tlbk(k, xs, Nat.add(1n, f), Nat.add(p, 1n)), hp, hr)

# ---------------------------------------------------------------------------
# Arithmetic of the model bound
# ---------------------------------------------------------------------------
#
# The model bound `2p + A(k,p) - 1` is compared with the two branches of the
# node entry. These are the small Nat identities and the linear comparison the
# branch estimates share.

# A number below its predecessor when it is at least one.
def CL.pred_lt(+M: Nat,
    +h: {Nat.is_le(1n, M) == True{} : Bool}) ->
  {Nat.is_lt(Nat.sub(M, 1n), M) == True{} : Bool}:
  match M:
    case 0n:
      Empty.absurd(
        {Nat.is_lt(Nat.sub(0n, 1n), 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+mp:
      CB.CB.lt_eq_l(Nat.add(1n, mp), mp, Nat.sub(mp, 0n),
        Equal.sym(Nat, Nat.sub(mp, 0n), mp, CL.sub_zero_r(mp)),
        NatProof.Nat.is_lt_succ_self(mp))

# `M + (M - 1) = 2*M - 1` above one.
def CL.add_pred_self(+M: Nat,
    +h: {Nat.is_le(1n, M) == True{} : Bool}) ->
  {Nat.add(M, Nat.sub(M, 1n)) == Nat.sub(Nat.mul(2n, M), 1n) : Nat}:
  +e1 : {Nat.add(Nat.sub(M, 1n), M) == Nat.sub(Nat.add(M, M), 1n) : Nat} =
    CL.sub_one_add_r(M, M, h)
  +e2 : {Nat.add(M, Nat.sub(M, 1n)) == Nat.add(Nat.sub(M, 1n), M) : Nat} =
    NatProof.NatPrf.add_comm(M, Nat.sub(M, 1n))
  +e3 : {Nat.add(M, M) == Nat.mul(2n, M) : Nat} =
    Equal.sym(Nat, Nat.mul(2n, M), Nat.add(M, M), CL.mul2(M))
  +e4 : {Nat.sub(Nat.add(M, M), 1n) == Nat.sub(Nat.mul(2n, M), 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Nat.add(M, M),
      Nat.mul(2n, M), e3)
  Equal.trans(Nat, Nat.add(M, Nat.sub(M, 1n)), Nat.add(Nat.sub(M, 1n), M),
    Nat.sub(Nat.mul(2n, M), 1n), e2,
    Equal.trans(Nat, Nat.add(Nat.sub(M, 1n), M), Nat.sub(Nat.add(M, M), 1n),
      Nat.sub(Nat.mul(2n, M), 1n), e1, e4))

# The empty-class minimum of a positive count is the class walk.
def CL.mx_sm(+xs: +List<Nat>, +q: Nat, +j: Nat,
    +h: {Nat.is_le(1n, q) == True{} : Bool}) ->
  {CL.mx(xs, q, j) == CL.sm(xs, q, j, 0n) : Nat}:
  match q:
    case 0n:
      Empty.absurd({CL.mx(xs, 0n, j) == CL.sm(xs, 0n, j, 0n) : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+qp:
      {==}

# The linear comparison of a branch estimate with the model bound:
# `AM + k <= M + Ap + Bq` and `2M + Ap + Bq <= S1 + S2 + k` give
# `2M + AM <= M + S1 + S2 + 1`.
def CL.term_arith(+k: Nat, +M: Nat, +Ap: Nat, +Bq: Nat, +AM: Nat,
    +S1: Nat, +S2: Nat,
    +hA: {Nat.is_le(Nat.add(AM, k), Nat.add(M, Nat.add(Ap, Bq))) == True{} : Bool},
    +hS: {Nat.is_le(Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)),
                    Nat.add(Nat.add(S1, S2), k)) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(2n, M), AM),
             Nat.add(Nat.add(M, Nat.add(S1, S2)), 1n)) == True{} : Bool}:
  +X : Nat = Nat.add(M, Nat.add(Ap, Bq))
  +hkX : {Nat.is_le(k, X) == True{} : Bool} =
    NatProof.Nat.is_le_trans(k, M, X, hkM, CB.CB.is_le_add_self_r(M, Nat.add(Ap, Bq)))
  +hA2 : {Nat.is_le(Nat.add(k, AM), X) == True{} : Bool} =
    CL.le_l(Nat.add(AM, k), Nat.add(k, AM), X,
      NatProof.NatPrf.add_comm(AM, k), hA)
  +h1 : {Nat.is_le(AM, Nat.sub(X, k)) == True{} : Bool} =
    CL.le_sub_of_add_le(k, AM, X, hA2)
  +h2 : {Nat.is_le(Nat.add(Nat.mul(2n, M), AM),
                   Nat.add(Nat.mul(2n, M), Nat.sub(X, k))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(AM, Nat.sub(X, k), Nat.mul(2n, M), h1)
  +h3 : {Nat.add(Nat.mul(2n, M), Nat.sub(X, k))
         == Nat.sub(Nat.add(Nat.mul(2n, M), X), k) : Nat} =
    CL.add_sub_swap(X, k, Nat.mul(2n, M), hkX)
  +h4 : {Nat.is_le(Nat.add(Nat.mul(2n, M), AM),
                   Nat.sub(Nat.add(Nat.mul(2n, M), X), k)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(Nat.mul(2n, M), AM),
      Nat.add(Nat.mul(2n, M), Nat.sub(X, k)),
      Nat.sub(Nat.add(Nat.mul(2n, M), X), k), h3, h2)
  +Y : Nat = Nat.add(Ap, Bq)
  +W : Nat = Nat.add(Nat.add(Nat.mul(2n, M), Y), M)
  +eA : {Nat.add(Nat.mul(2n, M), X)
         == Nat.add(Nat.add(Nat.mul(2n, M), M), Y) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(2n, M), M), Y),
      Nat.add(Nat.mul(2n, M), X),
      NatProof.NatPrf.add_assoc(Nat.mul(2n, M), M, Y))
  +eB : {Nat.add(Nat.add(Nat.mul(2n, M), M), Y)
         == Nat.add(Nat.add(M, Nat.mul(2n, M)), Y) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(M, Nat.mul(2n, M)), Y),
      Nat.add(Nat.add(Nat.mul(2n, M), M), Y),
      Equal.cong(Nat, Nat, z => Nat.add(z, Y), Nat.add(M, Nat.mul(2n, M)),
        Nat.add(Nat.mul(2n, M), M),
        NatProof.NatPrf.add_comm(M, Nat.mul(2n, M))))
  +eC : {Nat.add(Nat.add(M, Nat.mul(2n, M)), Y)
         == Nat.add(M, Nat.add(Nat.mul(2n, M), Y)) : Nat} =
    NatProof.NatPrf.add_assoc(M, Nat.mul(2n, M), Y)
  +eD : {Nat.add(M, Nat.add(Nat.mul(2n, M), Y)) == W : Nat} =
    NatProof.NatPrf.add_comm(M, Nat.add(Nat.mul(2n, M), Y))
  +eXW : {Nat.add(Nat.mul(2n, M), X) == W : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(2n, M), X),
      Nat.add(Nat.add(Nat.mul(2n, M), M), Y),
      W, eA,
      Equal.trans(Nat, Nat.add(Nat.add(Nat.mul(2n, M), M), Y),
        Nat.add(Nat.add(M, Nat.mul(2n, M)), Y), W, eB,
        Equal.trans(Nat, Nat.add(Nat.add(M, Nat.mul(2n, M)), Y),
          Nat.add(M, Nat.add(Nat.mul(2n, M), Y)), W, eC, eD)))
  +hW : {Nat.is_le(W, Nat.add(Nat.add(Nat.add(S1, S2), k), M)) == True{} : Bool} =
    NatProof.Nat.is_le_add_r(Nat.add(Nat.mul(2n, M), Y),
      Nat.add(Nat.add(S1, S2), k), M, hS)
  +h5 : {Nat.is_le(Nat.add(Nat.mul(2n, M), X),
                   Nat.add(Nat.add(Nat.add(S1, S2), k), M)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(Nat.add(Nat.add(S1, S2), k), M),
      W, Nat.add(Nat.mul(2n, M), X),
      Equal.sym(Nat, Nat.add(Nat.mul(2n, M), X), W, eXW), hW)
  +h6 : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), X), k),
                   Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), k), M), k))
         == True{} : Bool} =
    CL.sub_le_a(Nat.add(Nat.mul(2n, M), X),
      Nat.add(Nat.add(Nat.add(S1, S2), k), M), k, h5)
  +e7a : {Nat.add(Nat.add(Nat.add(S1, S2), k), M)
          == Nat.add(Nat.add(S1, S2), Nat.add(k, M)) : Nat} =
    NatProof.NatPrf.add_assoc(Nat.add(S1, S2), k, M)
  +e7b : {Nat.add(Nat.add(S1, S2), Nat.add(k, M))
          == Nat.add(Nat.add(S1, S2), Nat.add(M, k)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(S1, S2), z), Nat.add(k, M),
      Nat.add(M, k), NatProof.NatPrf.add_comm(k, M))
  +e7c : {Nat.add(Nat.add(S1, S2), Nat.add(M, k))
          == Nat.add(Nat.add(Nat.add(S1, S2), M), k) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(Nat.add(S1, S2), M), k),
      Nat.add(Nat.add(S1, S2), Nat.add(M, k)),
      NatProof.NatPrf.add_assoc(Nat.add(S1, S2), M, k))
  +e7 : {Nat.add(Nat.add(Nat.add(S1, S2), k), M)
         == Nat.add(Nat.add(Nat.add(S1, S2), M), k) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(Nat.add(S1, S2), k), M),
      Nat.add(Nat.add(S1, S2), Nat.add(k, M)),
      Nat.add(Nat.add(Nat.add(S1, S2), M), k), e7a,
      Equal.trans(Nat, Nat.add(Nat.add(S1, S2), Nat.add(k, M)),
        Nat.add(Nat.add(S1, S2), Nat.add(M, k)),
        Nat.add(Nat.add(Nat.add(S1, S2), M), k), e7b, e7c))
  +e8a : {Nat.add(Nat.add(Nat.add(S1, S2), M), k)
          == Nat.add(k, Nat.add(Nat.add(S1, S2), M)) : Nat} =
    NatProof.NatPrf.add_comm(Nat.add(Nat.add(S1, S2), M), k)
  +e8 : {Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), M), k), k)
         == Nat.add(Nat.add(S1, S2), M) : Nat} =
    Equal.trans(Nat, Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), M), k), k),
      Nat.sub(Nat.add(k, Nat.add(Nat.add(S1, S2), M)), k),
      Nat.add(Nat.add(S1, S2), M),
      Equal.cong(Nat, Nat, z => Nat.sub(z, k),
        Nat.add(Nat.add(Nat.add(S1, S2), M), k),
        Nat.add(k, Nat.add(Nat.add(S1, S2), M)), e8a),
      CL.sub_add_self(k, Nat.add(Nat.add(S1, S2), M)))
  +e9 : {Nat.add(Nat.add(S1, S2), M) == Nat.add(M, Nat.add(S1, S2)) : Nat} =
    NatProof.NatPrf.add_comm(Nat.add(S1, S2), M)
  +h7 : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), X), k),
                   Nat.add(M, Nat.add(S1, S2))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(Nat.add(Nat.mul(2n, M), X), k),
      Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), k), M), k),
      Nat.add(M, Nat.add(S1, S2)),
      Equal.trans(Nat,
        Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), k), M), k),
        Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), M), k), k),
        Nat.add(M, Nat.add(S1, S2)),
        Equal.cong(Nat, Nat, z => Nat.sub(z, k),
          Nat.add(Nat.add(Nat.add(S1, S2), k), M),
          Nat.add(Nat.add(Nat.add(S1, S2), M), k), e7),
        Equal.trans(Nat,
          Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), M), k), k),
          Nat.add(Nat.add(S1, S2), M), Nat.add(M, Nat.add(S1, S2)),
          e8, e9)),
      h6)
  +h8 : {Nat.is_le(Nat.add(M, Nat.add(S1, S2)),
                   Nat.add(Nat.add(M, Nat.add(S1, S2)), 1n)) == True{} : Bool} =
    CB.CB.is_le_add_self_r(Nat.add(M, Nat.add(S1, S2)), 1n)
  NatProof.Nat.is_le_trans(Nat.add(Nat.mul(2n, M), AM),
    Nat.sub(Nat.add(Nat.mul(2n, M), X), k), Nat.add(Nat.add(M, Nat.add(S1, S2)), 1n),
    h4, NatProof.Nat.is_le_trans(Nat.sub(Nat.add(Nat.mul(2n, M), X), k),
      Nat.add(M, Nat.add(S1, S2)), Nat.add(Nat.add(M, Nat.add(S1, S2)), 1n),
      h7, h8))

# `k - 1` is at least one above two.
def CL.one_le_pred(+k: Nat,
    +h: {Nat.is_le(2n, k) == True{} : Bool}) ->
  {Nat.is_le(1n, Nat.sub(k, 1n)) == True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {Nat.is_le(1n, Nat.sub(0n, 1n)) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n:
      Empty.absurd(
        {Nat.is_le(1n, Nat.sub(1n, 1n)) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+1n+kq:
      CB.CB.is_le_add_self_r(1n, kq)

# `(M - k) + k = M`.
def CL.sub_add_k(+M: Nat, +k: Nat,
    +h: {Nat.is_le(k, M) == True{} : Bool}) ->
  {Nat.add(Nat.sub(M, k), k) == M : Nat}:
  +e : {Nat.add(k, Nat.sub(M, k)) == M : Nat} =
    Equal.trans(Nat, Nat.add(k, Nat.sub(M, k)),
      Nat.sub(Nat.add(k, M), k), M,
      CL.add_sub_swap(M, k, k, h), CL.sub_add_self(k, M))
  Equal.trans(Nat, Nat.add(Nat.sub(M, k), k), Nat.add(k, Nat.sub(M, k)), M,
    NatProof.NatPrf.add_comm(Nat.sub(M, k), k), e)

# The first level of `A(k,M)` splits at `M = p + q`: the rest of the level sum
# is below the one-class sum from `p` plus the `k - 1`-class sum from `q`.
def CL.A_split_part(+k: Nat, +M: Nat, +p: Nat, +q: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hp1: {Nat.is_le(1n, p) == True{} : Bool},
    +hq1: {Nat.is_le(1n, q) == True{} : Bool},
    +hpM: {Nat.is_lt(p, M) == True{} : Bool},
    +hqM: {Nat.is_lt(q, M) == True{} : Bool},
    +hM: {M == Nat.add(p, q) : Nat}) ->
  {Nat.is_le(Nat.add(CL.A(k, M), k),
     Nat.add(M, Nat.add(CL.A(k, p),
       CL.asum(k, q, Nat.sub(k, 1n), Nat.add(q, 24n), k)))) == True{} : Bool}:
  +hkm1 : {Nat.is_le(1n, Nat.sub(k, 1n)) == True{} : Bool} =
    CL.one_le_pred(k, hk)
  +S : Nat = CL.asum(k, M, 1n, Nat.add(M, 23n), Nat.mul(k, k))
  +Bp : Nat = CL.asum(k, p, 1n, Nat.add(M, 23n), k)
  +Bq : Nat = CL.asum(k, q, Nat.sub(k, 1n), Nat.add(M, 23n), k)
  +Ap : Nat = CL.A(k, p)
  +Bqf : Nat = CL.asum(k, q, Nat.sub(k, 1n), Nat.add(q, 24n), k)
  +eM : {Nat.add(p, q) == M : Nat} =
    Equal.sym(Nat, M, Nat.add(p, q), hM)
  +apart0 : {Nat.is_le(CL.asum(k, Nat.add(p, q), 1n, Nat.add(M, 23n),
                     Nat.mul(k, k)), Nat.add(Bp, Bq)) == True{} : Bool} =
    CL.asum_part(k, p, q, Nat.add(M, 23n), k, hk)
  +eSc : {CL.asum(k, Nat.add(p, q), 1n, Nat.add(M, 23n), Nat.mul(k, k))
          == S : Nat} =
    Equal.cong(Nat, Nat, z => CL.asum(k, z, 1n, Nat.add(M, 23n), Nat.mul(k, k)),
      Nat.add(p, q), M, eM)
  +apart : {Nat.is_le(S, Nat.add(Bp, Bq)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(Bp, Bq),
      CL.asum(k, Nat.add(p, q), 1n, Nat.add(M, 23n), Nat.mul(k, k)), S,
      eSc, apart0)
  +hlep : {Nat.is_le(Nat.add(p, 24n), Nat.add(M, 23n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(M, 23n), Nat.add(Nat.add(p, 1n), 23n),
      Nat.add(p, 24n),
      NatProof.NatPrf.add_assoc(p, 1n, 23n),
      NatProof.Nat.is_le_add_r(Nat.add(p, 1n), M, 23n,
        CL.le_succ_of_lt(p, M, hpM)))
  +hleq : {Nat.is_le(Nat.add(q, 24n), Nat.add(M, 23n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(M, 23n), Nat.add(Nat.add(q, 1n), 23n),
      Nat.add(q, 24n),
      NatProof.NatPrf.add_assoc(q, 1n, 23n),
      NatProof.Nat.is_le_add_r(Nat.add(q, 1n), M, 23n,
        CL.le_succ_of_lt(q, M, hqM)))
  +ep : {Bp == Ap : Nat} =
    CL.asum_pad_to(k, p, 1n, Nat.add(p, 24n), Nat.add(M, 23n), k,
      CL.asum_shift(k, p, hk), hlep, CB.CB.is_le_add_self_r(1n, 0n), hk1)
  +eq : {Bq == Bqf : Nat} =
    CL.asum_pad_to(k, q, Nat.sub(k, 1n), Nat.add(q, 24n), Nat.add(M, 23n), k,
      CL.asum_shift(k, q, hk), hleq, hkm1, hk1)
  +hp : {Nat.is_le(Bp, Ap) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Bp, Bp, Ap, ep, NatProof.Nat.is_le_refl(Bp))
  +hq : {Nat.is_le(Bq, Bqf) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Bq, Bq, Bqf, eq, NatProof.Nat.is_le_refl(Bq))
  +hAB : {Nat.is_le(Nat.add(Bp, Bq), Nat.add(Ap, Bqf)) == True{} : Bool} =
    CB.CB.is_le_add(Bp, Ap, Bq, Bqf, hp, hq)
  +hS : {Nat.is_le(S, Nat.add(Ap, Bqf)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(S, Nat.add(Bp, Bq), Nat.add(Ap, Bqf), apart, hAB)
  +eA : {CL.A(k, M) == Nat.add(Nat.sub(M, k), S) : Nat} = CL.A_split(k, M)
  +h2 : {Nat.is_le(Nat.add(Nat.sub(M, k), S),
                   Nat.add(Nat.sub(M, k), Nat.add(Ap, Bqf))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(S, Nat.add(Ap, Bqf), Nat.sub(M, k), hS)
  +h3 : {Nat.is_le(CL.A(k, M),
                   Nat.add(Nat.sub(M, k), Nat.add(Ap, Bqf))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(Nat.sub(M, k), Nat.add(Ap, Bqf)),
      Nat.add(Nat.sub(M, k), S), CL.A(k, M),
      Equal.sym(Nat, CL.A(k, M), Nat.add(Nat.sub(M, k), S), eA), h2)
  +h4 : {Nat.is_le(Nat.add(CL.A(k, M), k),
                   Nat.add(Nat.add(Nat.sub(M, k), Nat.add(Ap, Bqf)), k))
         == True{} : Bool} =
    NatProof.Nat.is_le_add_r(CL.A(k, M),
      Nat.add(Nat.sub(M, k), Nat.add(Ap, Bqf)), k, h3)
  +Y : Nat = Nat.add(Ap, Bqf)
  +e5a : {Nat.add(Nat.add(Nat.sub(M, k), Y), k)
          == Nat.add(Nat.sub(M, k), Nat.add(Y, k)) : Nat} =
    NatProof.NatPrf.add_assoc(Nat.sub(M, k), Y, k)
  +e5b : {Nat.add(Nat.sub(M, k), Nat.add(Y, k))
          == Nat.add(Nat.sub(M, k), Nat.add(k, Y)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.sub(M, k), z), Nat.add(Y, k),
      Nat.add(k, Y), NatProof.NatPrf.add_comm(Y, k))
  +e5c : {Nat.add(Nat.sub(M, k), Nat.add(k, Y))
          == Nat.add(Nat.add(Nat.sub(M, k), k), Y) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(Nat.sub(M, k), k), Y),
      Nat.add(Nat.sub(M, k), Nat.add(k, Y)),
      NatProof.NatPrf.add_assoc(Nat.sub(M, k), k, Y))
  +e5d : {Nat.add(Nat.add(Nat.sub(M, k), k), Y) == Nat.add(M, Y) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, Y), Nat.add(Nat.sub(M, k), k), M,
      CL.sub_add_k(M, k, hkM))
  +e5 : {Nat.add(Nat.add(Nat.sub(M, k), Y), k) == Nat.add(M, Y) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(Nat.sub(M, k), Y), k),
      Nat.add(Nat.sub(M, k), Nat.add(Y, k)), Nat.add(M, Y), e5a,
      Equal.trans(Nat, Nat.add(Nat.sub(M, k), Nat.add(Y, k)),
        Nat.add(Nat.sub(M, k), Nat.add(k, Y)), Nat.add(M, Y), e5b,
        Equal.trans(Nat, Nat.add(Nat.sub(M, k), Nat.add(k, Y)),
          Nat.add(Nat.add(Nat.sub(M, k), k), Y), Nat.add(M, Y), e5c, e5d)))
  NatProof.Nat.is_le_eq_r(Nat.add(CL.A(k, M), k),
    Nat.add(Nat.add(Nat.sub(M, k), Nat.add(Ap, Bqf)), k), Nat.add(M, Y),
    e5, h4)

# One term of the outside-guess scan is above the model bound. At an offset `p`
# with `q = M - p` the table fact gives `2p + A(k,p) - 1` for the class of `p`
# and the class walk gives `2q + B - (k-1)` for the rest; the split of the level
# sum makes the total `M + A(k,M)`.
def CL.ixlb_term(+k: Nat, +M: Nat, +p: Nat, +q: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hp1: {Nat.is_le(1n, p) == True{} : Bool},
    +hq1: {Nat.is_le(1n, q) == True{} : Bool},
    +hpM: {Nat.is_lt(p, M) == True{} : Bool},
    +hqM: {Nat.is_lt(q, M) == True{} : Bool},
    +hM: {M == Nat.add(p, q) : Nat},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
     Nat.add(M, Nat.add(CL.ix(p, CL.vals(k, M)),
       CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n))))) == True{} : Bool}:
  +xs : +List<Nat> = CL.vals(k, M)
  +Ap : Nat = CL.A(k, p)
  +Bq : Nat = CL.asum(k, q, Nat.sub(k, 1n), Nat.add(q, 24n), k)
  +P2 : Nat = Nat.add(Nat.mul(2n, p), Ap)
  +Q2 : Nat = Nat.add(Nat.mul(2n, q), Bq)
  +S1 : Nat = Nat.sub(P2, 1n)
  +S2 : Nat = Nat.sub(Q2, Nat.sub(k, 1n))
  +F : Nat = Nat.add(q, 24n)
  +eJ : {Nat.add(1n, Nat.sub(k, 2n)) == Nat.sub(k, 1n) : Nat} =
    CL.add_one_sub_two(k, hk)
  +hsm0 : {Nat.is_le(
             Nat.sub(Nat.add(Nat.mul(2n, q),
               CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
               Nat.add(1n, Nat.sub(k, 2n))),
             CL.sm(xs, q, Nat.add(1n, Nat.sub(k, 2n)), 0n)) == True{} : Bool} =
    CL.sm_lb(k, xs, M, F, q, q, 0n, Nat.sub(k, 2n), htab, hqM,
      Equal.sym(Nat, Nat.add(q, 0n), q, NatProof.NatPrf.add_zero(q)),
      NatProof.Nat.is_le_refl(F), hk)
  +eA1 : {CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k)
          == Bq : Nat} =
    Equal.cong(Nat, Nat, z => CL.asum(k, q, z, F, k),
      Nat.add(1n, Nat.sub(k, 2n)), Nat.sub(k, 1n), eJ)
  +eL1 : {Nat.add(Nat.mul(2n, q),
             CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k))
          == Nat.add(Nat.mul(2n, q), Bq) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, q), z),
      CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k), Bq, eA1)
  +eL : {Nat.sub(Nat.add(Nat.mul(2n, q),
             CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
             Nat.add(1n, Nat.sub(k, 2n)))
         == S2 : Nat} =
    Equal.trans(Nat,
      Nat.sub(Nat.add(Nat.mul(2n, q),
        CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
        Nat.add(1n, Nat.sub(k, 2n))),
      Nat.sub(Nat.add(Nat.mul(2n, q), Bq), Nat.add(1n, Nat.sub(k, 2n))),
      S2,
      Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(1n, Nat.sub(k, 2n))),
        Nat.add(Nat.mul(2n, q),
          CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
        Nat.add(Nat.mul(2n, q), Bq), eL1),
      Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Nat.mul(2n, q), Bq), z),
        Nat.add(1n, Nat.sub(k, 2n)), Nat.sub(k, 1n), eJ))
  +eR : {CL.sm(xs, q, Nat.add(1n, Nat.sub(k, 2n)), 0n)
         == CL.sm(xs, q, Nat.sub(k, 1n), 0n) : Nat} =
    Equal.cong(Nat, Nat, z => CL.sm(xs, q, z, 0n),
      Nat.add(1n, Nat.sub(k, 2n)), Nat.sub(k, 1n), eJ)
  +hsm1 : {Nat.is_le(S2, CL.sm(xs, q, Nat.add(1n, Nat.sub(k, 2n)), 0n))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(CL.sm(xs, q, Nat.add(1n, Nat.sub(k, 2n)), 0n),
      Nat.sub(Nat.add(Nat.mul(2n, q),
        CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
        Nat.add(1n, Nat.sub(k, 2n))),
      S2, eL, hsm0)
  +hsm2 : {Nat.is_le(S2, CL.sm(xs, q, Nat.sub(k, 1n), 0n))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(S2, CL.sm(xs, q, Nat.add(1n, Nat.sub(k, 2n)), 0n),
      CL.sm(xs, q, Nat.sub(k, 1n), 0n), eR, hsm1)
  +hsm : {Nat.is_le(S2, CL.mx(xs, q, Nat.sub(k, 1n))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(S2, CL.sm(xs, q, Nat.sub(k, 1n), 0n),
      CL.mx(xs, q, Nat.sub(k, 1n)),
      Equal.sym(Nat, CL.mx(xs, q, Nat.sub(k, 1n)),
        CL.sm(xs, q, Nat.sub(k, 1n), 0n),
        CL.mx_sm(xs, q, Nat.sub(k, 1n), hq1)), hsm2)
  +hix : {Nat.is_le(S1, CL.ix(p, xs)) == True{} : Bool} =
    CL.tlbk_get(k, xs, M, 0n, p, htab, hpM)
  +hP0 : {Nat.is_le(P2, Nat.add(1n, S1)) == True{} : Bool} =
    CL.le_add_sub(P2, 1n)
  +hP : {Nat.is_le(P2, Nat.add(S1, 1n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(P2, Nat.add(1n, S1), Nat.add(S1, 1n),
      NatProof.NatPrf.add_comm(1n, S1), hP0)
  +hQ0 : {Nat.is_le(Q2, Nat.add(Nat.sub(k, 1n), S2)) == True{} : Bool} =
    CL.le_add_sub(Q2, Nat.sub(k, 1n))
  +hQ : {Nat.is_le(Q2, Nat.add(S2, Nat.sub(k, 1n))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Q2, Nat.add(Nat.sub(k, 1n), S2),
      Nat.add(S2, Nat.sub(k, 1n)),
      NatProof.NatPrf.add_comm(Nat.sub(k, 1n), S2), hQ0)
  +hsum : {Nat.is_le(Nat.add(P2, Q2),
             Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(k, 1n))))
           == True{} : Bool} =
    CB.CB.is_le_add(P2, Nat.add(S1, 1n), Q2, Nat.add(S2, Nat.sub(k, 1n)),
      hP, hQ)
  +eM2 : {Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)) == Nat.mul(2n, M) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)),
      Nat.mul(2n, Nat.add(p, q)), Nat.mul(2n, M),
      Equal.sym(Nat, Nat.mul(2n, Nat.add(p, q)),
        Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)), CB.CB.mul_add(2n, p, q)),
      Equal.cong(Nat, Nat, z => Nat.mul(2n, z), Nat.add(p, q), M,
        Equal.sym(Nat, M, Nat.add(p, q), hM)))
  +e_l1 : {Nat.add(P2, Q2)
           == Nat.add(Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)),
                Nat.add(Ap, Bq)) : Nat} =
    CB.CB.add4(Nat.mul(2n, p), Ap, Nat.mul(2n, q), Bq)
  +e_l2 : {Nat.add(Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)), Nat.add(Ap, Bq))
           == Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(Ap, Bq)),
      Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)), Nat.mul(2n, M), eM2)
  +e_left : {Nat.add(P2, Q2) == Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq))
             : Nat} =
    Equal.trans(Nat, Nat.add(P2, Q2),
      Nat.add(Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)), Nat.add(Ap, Bq)),
      Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)), e_l1, e_l2)
  +e_r1 : {Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(k, 1n)))
           == Nat.add(Nat.add(S1, S2), Nat.add(1n, Nat.sub(k, 1n))) : Nat} =
    CB.CB.add4(S1, 1n, S2, Nat.sub(k, 1n))
  +e_r2 : {Nat.add(Nat.add(S1, S2), Nat.add(1n, Nat.sub(k, 1n)))
           == Nat.add(Nat.add(S1, S2), k) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(S1, S2), z),
      Nat.add(1n, Nat.sub(k, 1n)), k, CL.one_add_pred(k, hk1))
  +e_right : {Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(k, 1n)))
              == Nat.add(Nat.add(S1, S2), k) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(k, 1n))),
      Nat.add(Nat.add(S1, S2), Nat.add(1n, Nat.sub(k, 1n))),
      Nat.add(Nat.add(S1, S2), k), e_r1, e_r2)
  +hS0 : {Nat.is_le(Nat.add(P2, Q2), Nat.add(Nat.add(S1, S2), k))
          == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(P2, Q2),
      Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(k, 1n))),
      Nat.add(Nat.add(S1, S2), k), e_right, hsum)
  +hS : {Nat.is_le(Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)),
                   Nat.add(Nat.add(S1, S2), k)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(Nat.add(S1, S2), k),
      Nat.add(P2, Q2), Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)),
      e_left, hS0)
  +hA : {Nat.is_le(Nat.add(CL.A(k, M), k),
             Nat.add(M, Nat.add(Ap, Bq))) == True{} : Bool} =
    CL.A_split_part(k, M, p, q, hk, hkM, hk1, hp1, hq1, hpM, hqM, hM)
  +htar : {Nat.is_le(Nat.add(Nat.mul(2n, M), CL.A(k, M)),
             Nat.add(Nat.add(M, Nat.add(S1, S2)), 1n)) == True{} : Bool} =
    CL.term_arith(k, M, Ap, Bq, CL.A(k, M), S1, S2, hA, hS, hkM)
  +hIM : {Nat.is_le(Nat.add(S1, S2),
             Nat.add(CL.ix(p, xs), CL.mx(xs, q, Nat.sub(k, 1n))))
           == True{} : Bool} =
    CB.CB.is_le_add(S1, CL.ix(p, xs), S2, CL.mx(xs, q, Nat.sub(k, 1n)),
      hix, hsm)
  +hMIM : {Nat.is_le(Nat.add(M, Nat.add(S1, S2)),
              Nat.add(M, Nat.add(CL.ix(p, xs),
                CL.mx(xs, q, Nat.sub(k, 1n))))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.add(S1, S2),
      Nat.add(CL.ix(p, xs), CL.mx(xs, q, Nat.sub(k, 1n))), M, hIM)
  +hplus : {Nat.is_le(Nat.add(Nat.add(M, Nat.add(S1, S2)), 1n),
              Nat.add(Nat.add(M, Nat.add(CL.ix(p, xs),
                CL.mx(xs, q, Nat.sub(k, 1n)))), 1n)) == True{} : Bool} =
    NatProof.Nat.is_le_add_r(Nat.add(M, Nat.add(S1, S2)),
      Nat.add(M, Nat.add(CL.ix(p, xs), CL.mx(xs, q, Nat.sub(k, 1n)))), 1n,
      hMIM)
  +hfin : {Nat.is_le(Nat.add(Nat.mul(2n, M), CL.A(k, M)),
              Nat.add(Nat.add(M, Nat.add(CL.ix(p, xs),
                CL.mx(xs, q, Nat.sub(k, 1n)))), 1n)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(Nat.mul(2n, M), CL.A(k, M)),
      Nat.add(Nat.add(M, Nat.add(S1, S2)), 1n),
      Nat.add(Nat.add(M, Nat.add(CL.ix(p, xs),
        CL.mx(xs, q, Nat.sub(k, 1n)))), 1n), htar, hplus)
  CL.pred_le_add1(Nat.add(Nat.mul(2n, M), CL.A(k, M)),
    Nat.add(M, Nat.add(CL.ix(p, xs), CL.mx(xs, q, Nat.sub(k, 1n)))), hfin)

# The outside minimum of a positive count and class count is the scan from one.
def CL.omx_succ(+xs: +List<Nat>, +n: Nat, +j: Nat,
    +hn: {Nat.is_le(1n, n) == True{} : Bool},
    +hj: {Nat.is_le(1n, j) == True{} : Bool}) ->
  {CL.omx(xs, n, j)
   == CL.omx_go(xs, n, Nat.sub(j, 1n), Nat.sub(n, 1n), 1n) : Nat}:
  match n:
    case 0n:
      Empty.absurd({CL.omx(xs, 0n, j)
        == CL.omx_go(xs, 0n, Nat.sub(j, 1n), Nat.sub(0n, 1n), 1n) : Nat},
        Logic.Proof.false_ne_true(hn))
    case 1n+np:
      match j:
        case 0n:
          Empty.absurd({CL.omx(xs, 1n+np, 0n)
            == CL.omx_go(xs, 1n+np, Nat.sub(0n, 1n),
              Nat.sub(1n+np, 1n), 1n) : Nat},
            Logic.Proof.false_ne_true(hj))
        case 1n+jp:
          +ej : {Nat.sub(1n+jp, 1n) == jp : Nat} = CL.sub_one(jp)
          +en : {Nat.sub(1n+np, 1n) == np : Nat} = CL.sub_one(np)
          +e2a : {CL.omx_go(xs, 1n+np, Nat.sub(1n+jp, 1n),
                     Nat.sub(1n+np, 1n), 1n)
                  == CL.omx_go(xs, 1n+np, jp, Nat.sub(1n+np, 1n), 1n) : Nat} =
            Equal.cong(Nat, Nat,
              z => CL.omx_go(xs, 1n+np, z, Nat.sub(1n+np, 1n), 1n),
              Nat.sub(1n+jp, 1n), jp, ej)
          +e2b : {CL.omx_go(xs, 1n+np, jp, Nat.sub(1n+np, 1n), 1n)
                  == CL.omx_go(xs, 1n+np, jp, np, 1n) : Nat} =
            Equal.cong(Nat, Nat, z => CL.omx_go(xs, 1n+np, jp, z, 1n),
              Nat.sub(1n+np, 1n), np, en)
          Equal.sym(Nat,
            CL.omx_go(xs, 1n+np, Nat.sub(1n+jp, 1n), Nat.sub(1n+np, 1n), 1n),
            CL.omx_go(xs, 1n+np, jp, np, 1n),
            Equal.trans(Nat,
              CL.omx_go(xs, 1n+np, Nat.sub(1n+jp, 1n), Nat.sub(1n+np, 1n), 1n),
              CL.omx_go(xs, 1n+np, jp, Nat.sub(1n+np, 1n), 1n),
              CL.omx_go(xs, 1n+np, jp, np, 1n), e2a, e2b))

# The remaining bound of the outside branch: the model bound minus the root
# payment `M`.
def CL.ixlbX(+k: Nat, +M: Nat) -> Nat:
  Nat.sub(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n), M)

# A conjunction of lower bounds on the scan terms.
def CL.go_lb(+xs: +List<Nat>, +n: Nat, +j: Nat, +fuel: Nat, +p: Nat,
    +X: Nat) -> Bool:
  match fuel:
    case 0n:
      True{}
    case 1n+f:
      Bool.and(Nat.is_le(X, Nat.add(CL.ix(p, xs),
                 CL.mx(xs, Nat.sub(n, p), j))),
               CL.go_lb(xs, n, j, f, Nat.add(p, 1n), X))

# A common lower bound of every term bounds the scan.
def CL.go_le(+xs: +List<Nat>, +n: Nat, +j: Nat, +fuel: Nat, +p: Nat,
    +X: Nat,
    +h: {CL.go_lb(xs, n, j, Nat.add(1n, fuel), p, X) == True{} : Bool}) ->
  {Nat.is_le(X, CL.omx_go(xs, n, j, Nat.add(1n, fuel), p)) == True{} : Bool}:
  match fuel:
    case 0n:
      +h0 : {Nat.is_le(X, Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)))
             == True{} : Bool} =
        Logic.Proof.and_true_l(
          Nat.is_le(X, Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j))),
          CL.go_lb(xs, n, j, 0n, Nat.add(p, 1n), X), h)
      h0
    case 1n+f:
      +hp : {Nat.is_le(X, Nat.add(CL.ix(p, xs),
                 CL.mx(xs, Nat.sub(n, p), j))) == True{} : Bool} =
        Logic.Proof.and_true_l(
          Nat.is_le(X, Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j))),
          CL.go_lb(xs, n, j, 1n+f, Nat.add(p, 1n), X), h)
      +ht : {CL.go_lb(xs, n, j, 1n+f, Nat.add(p, 1n), X) == True{} : Bool} =
        Logic.Proof.and_true_r(
          Nat.is_le(X, Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j))),
          CL.go_lb(xs, n, j, 1n+f, Nat.add(p, 1n), X), h)
      +hi : {Nat.is_le(X, CL.omx_go(xs, n, j, 1n+f, Nat.add(p, 1n)))
             == True{} : Bool} =
        CL.go_le(xs, n, j, f, Nat.add(p, 1n), X, ht)
      CL.min_ge(Nat.add(CL.ix(p, xs), CL.mx(xs, Nat.sub(n, p), j)),
        CL.omx_go(xs, n, j, 1n+f, Nat.add(p, 1n)), X, hp, hi)

# The scan terms from `p` on are all above `X`, one term per step.
def CL.omx_lb(+k: Nat, +M: Nat, +fuel: Nat, +p: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hp1: {Nat.is_le(1n, p) == True{} : Bool},
    +hpf: {Nat.is_le(Nat.add(p, fuel), M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {CL.go_lb(CL.vals(k, M), M, Nat.sub(k, 1n), fuel, p,
     CL.ixlbX(k, M)) == True{} : Bool}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      +hpM : {Nat.is_lt(p, M) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(p, Nat.add(p, 1n), M,
          CB.CB.lt_add_one(p),
          NatProof.Nat.is_le_trans(Nat.add(p, 1n), Nat.add(p, 1n+f), M,
            NatProof.Nat.is_le_add_l(1n, 1n+f, p,
              CB.CB.is_le_add_self_r(1n, f)), hpf))
      +hle_pM : {Nat.is_le(p, M) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(p, M, hpM)
      +q : Nat = Nat.sub(M, p)
      +hM0 : {Nat.add(p, q) == M : Nat} =
        CT.CT.nat_add_sub_of_le(M, p, hle_pM)
      +hM : {M == Nat.add(p, q) : Nat} = Equal.sym(Nat, Nat.add(p, q), M, hM0)
      +hq1 : {Nat.is_le(1n, q) == True{} : Bool} =
        CL.le_sub_of_add_le(p, 1n, M, CL.le_succ_of_lt(p, M, hpM))
      +hqpred : {Nat.is_le(q, Nat.sub(M, 1n)) == True{} : Bool} =
        CL.sub_le_l(M, 1n, p, hp1)
      +hqM0 : {Nat.is_lt(q, Nat.add(1n, Nat.sub(M, 1n))) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(q, Nat.sub(M, 1n), hqpred)
      +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, p, M, hp1, hle_pM)
      +hqM : {Nat.is_lt(q, M) == True{} : Bool} =
        CB.CB.lt_eq_r(q, Nat.add(1n, Nat.sub(M, 1n)), M,
          CL.one_add_pred(M, hM1), hqM0)
      +hterm : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
                   Nat.add(M, Nat.add(CL.ix(p, CL.vals(k, M)),
                     CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))))
                 == True{} : Bool} =
        CL.ixlb_term(k, M, p, q, hk, hkM, hk1, hp1, hq1, hpM, hqM, hM, htab)
      +hcomm : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
                   Nat.add(Nat.add(CL.ix(p, CL.vals(k, M)),
                     CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n))), M))
                 == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(
          Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
          Nat.add(M, Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))),
          Nat.add(Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n))), M),
          NatProof.NatPrf.add_comm(M, Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))), hterm)
      +hx : {Nat.is_le(CL.ixlbX(k, M), Nat.add(CL.ix(p, CL.vals(k, M)),
                 CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))) == True{} : Bool} =
        LBS.LBS.sub_le_of_le_add(
          Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
          Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n))),
          M, hcomm)
      +hpf2 : {Nat.is_le(Nat.add(Nat.add(p, 1n), f), M) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(M, Nat.add(p, 1n+f),
          Nat.add(Nat.add(p, 1n), f),
          Equal.sym(Nat, Nat.add(Nat.add(p, 1n), f), Nat.add(p, 1n+f),
            NatProof.NatPrf.add_assoc(p, 1n, f)), hpf)
      +hih : {CL.go_lb(CL.vals(k, M), M, Nat.sub(k, 1n), f,
                 Nat.add(p, 1n), CL.ixlbX(k, M)) == True{} : Bool} =
        CL.omx_lb(k, M, f, Nat.add(p, 1n), hk, hkM, hk1,
          NatProof.Nat.is_le_add_self_l(p, 1n), hpf2, htab)
      Logic.Proof.and_intro(
        Nat.is_le(CL.ixlbX(k, M), Nat.add(CL.ix(p, CL.vals(k, M)),
          CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))),
        CL.go_lb(CL.vals(k, M), M, Nat.sub(k, 1n), f, Nat.add(p, 1n),
          CL.ixlbX(k, M)),
        hx, hih)

# The outside-guess branch alone is above the model bound: every offset of the
# scan reaches `M + A(k,M)`, so the minimum does too.
def CL.ixlb_omx(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
     Nat.add(M, CL.omx(CL.vals(k, M), M, k))) == True{} : Bool}:
  +xs : +List<Nat> = CL.vals(k, M)
  +hM2 : {Nat.is_le(2n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(2n, k, M, hk, hkM)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +t : Nat = Nat.sub(M, 1n)
  +fuel2 : Nat = Nat.sub(M, 2n)
  +X : Nat = CL.ixlbX(k, M)
  +e1 : {CL.omx(xs, M, k) == CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n)
         : Nat} =
    CL.omx_succ(xs, M, k, hM1, hk1)
  +eT : {Nat.add(1n, fuel2) == t : Nat} = CL.add_one_sub_two(M, hM2)
  +eL : {Nat.add(1n, Nat.add(1n, fuel2)) == M : Nat} =
    Equal.trans(Nat, Nat.add(1n, Nat.add(1n, fuel2)), Nat.add(1n, t), M,
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(1n, fuel2), t, eT),
      CL.one_add_pred(M, hM1))
  +hpf : {Nat.is_le(Nat.add(1n, Nat.add(1n, fuel2)), M) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(1n, Nat.add(1n, fuel2)),
      Nat.add(1n, Nat.add(1n, fuel2)), M, eL,
      NatProof.Nat.is_le_refl(Nat.add(1n, Nat.add(1n, fuel2))))
  +hgo : {CL.go_lb(xs, M, Nat.sub(k, 1n), Nat.add(1n, fuel2), 1n, X)
          == True{} : Bool} =
    CL.omx_lb(k, M, Nat.add(1n, fuel2), 1n, hk, hkM, hk1,
      NatProof.Nat.is_le_refl(1n), hpf, htab)
  +hscan0 : {Nat.is_le(X, CL.omx_go(xs, M, Nat.sub(k, 1n),
                Nat.add(1n, fuel2), 1n)) == True{} : Bool} =
    CL.go_le(xs, M, Nat.sub(k, 1n), fuel2, 1n, X, hgo)
  +hscan1 : {Nat.is_le(X, CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n))
             == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(X, CL.omx_go(xs, M, Nat.sub(k, 1n),
        Nat.add(1n, fuel2), 1n), CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n),
      Equal.cong(Nat, Nat, z => CL.omx_go(xs, M, Nat.sub(k, 1n), z, 1n),
        Nat.add(1n, fuel2), t, eT), hscan0)
  +hscan : {Nat.is_le(X, CL.omx(xs, M, k)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(X, CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n),
      CL.omx(xs, M, k), Equal.sym(Nat, CL.omx(xs, M, k),
        CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n), e1), hscan1)
  +eXH : {Nat.sub(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n), M)
          == X : Nat} = {==}
  +hH : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
             Nat.add(M, X)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(
      Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
      Nat.add(M, Nat.sub(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n), M)),
      Nat.add(M, X),
      Equal.cong(Nat, Nat, z => Nat.add(M, z),
        Nat.sub(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n), M), X, eXH),
      CL.le_add_sub(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n), M))
  +hAdd : {Nat.is_le(Nat.add(M, X), Nat.add(M, CL.omx(xs, M, k)))
           == True{} : Bool} =
    NatProof.Nat.is_le_add_l(X, CL.omx(xs, M, k), M, hscan)
  NatProof.Nat.is_le_trans(
    Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
    Nat.add(M, X), Nat.add(M, CL.omx(xs, M, k)), hH, hAdd)

# `((t + 1) + B2) - 1 = t + B2`.
def CL.sub_sum_one(+t: Nat, +B2: Nat) ->
  {Nat.sub(Nat.add(Nat.add(t, 1n), B2), 1n) == Nat.add(t, B2) : Nat}:
  +e1 : {Nat.add(Nat.add(t, 1n), B2) == Nat.add(t, Nat.add(1n, B2)) : Nat} =
    NatProof.NatPrf.add_assoc(t, 1n, B2)
  +e2 : {Nat.add(t, Nat.add(1n, B2)) == Nat.add(1n, Nat.add(t, B2)) : Nat} =
    NatProof.NatPrf.add_succ(t, B2)
  +e3 : {Nat.sub(Nat.add(Nat.add(t, 1n), B2), 1n)
          == Nat.sub(Nat.add(1n, Nat.add(t, B2)), 1n) : Nat} =
    Equal.trans(Nat, Nat.sub(Nat.add(Nat.add(t, 1n), B2), 1n),
      Nat.sub(Nat.add(t, Nat.add(1n, B2)), 1n),
      Nat.sub(Nat.add(1n, Nat.add(t, B2)), 1n),
      Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Nat.add(Nat.add(t, 1n), B2),
        Nat.add(t, Nat.add(1n, B2)), e1),
      Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Nat.add(t, Nat.add(1n, B2)),
        Nat.add(1n, Nat.add(t, B2)), e2))
  Equal.trans(Nat, Nat.sub(Nat.add(Nat.add(t, 1n), B2), 1n),
    Nat.sub(Nat.add(1n, Nat.add(t, B2)), 1n), Nat.add(t, B2), e3,
    CL.sub_one(Nat.add(t, B2)))

# `X + 1 <= Z` gives `X <= Z - 1`.
def CL.le_pred_add(+X: Nat, +Z: Nat,
    +h: {Nat.is_le(Nat.add(X, 1n), Z) == True{} : Bool},
    +hZ: {Nat.is_le(1n, Z) == True{} : Bool}) ->
  {Nat.is_le(X, Nat.sub(Z, 1n)) == True{} : Bool}:
  match Z:
    case 0n:
      Empty.absurd({Nat.is_le(X, Nat.sub(0n, 1n)) == True{} : Bool},
        Logic.Proof.false_ne_true(hZ))
    case 1n+zp:
      +hs : {Nat.is_le(Nat.add(1n, X), Nat.add(1n, zp)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(Nat.add(1n, zp), Nat.add(X, 1n),
          Nat.add(1n, X), NatProof.NatPrf.add_comm(X, 1n), h)
      NatProof.Nat.is_le_eq_r(X, zp, Nat.sub(1n+zp, 1n),
        Equal.sym(Nat, Nat.sub(1n+zp, 1n), zp, CL.sub_one(zp)),
        NatProof.Nat.is_le_succ_inv(X, zp, hs))

# The linear comparison of the inside-guess branch with the model bound.
def CL.mx_arith(+k: Nat, +M: Nat, +AM: Nat, +B2: Nat, +t: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hA: {Nat.is_le(Nat.add(AM, k), Nat.add(M, B2)) == True{} : Bool},
    +ht: {Nat.add(t, 1n) == M : Nat}) ->
  {Nat.is_le(Nat.add(Nat.add(Nat.mul(2n, M), AM), Nat.sub(k, 1n)),
     Nat.add(Nat.add(M, Nat.add(Nat.mul(2n, t), B2)), 1n)) == True{} : Bool}:
  +d : Nat = Nat.sub(k, 1n)
  +Z1 : Nat = Nat.sub(Nat.add(M, B2), 1n)
  +Y : Nat = Nat.add(Nat.mul(2n, t), B2)
  +eD : {Nat.add(d, 1n) == k : Nat} =
    Equal.trans(Nat, Nat.add(d, 1n), Nat.add(1n, d), k,
      NatProof.NatPrf.add_comm(d, 1n), CL.one_add_pred(k, hk1))
  +eX : {Nat.add(Nat.add(AM, d), 1n) == Nat.add(AM, k) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(AM, d), 1n),
      Nat.add(AM, Nat.add(d, 1n)), Nat.add(AM, k),
      NatProof.NatPrf.add_assoc(AM, d, 1n),
      Equal.cong(Nat, Nat, z => Nat.add(AM, z), Nat.add(d, 1n), k, eD))
  +hA2 : {Nat.is_le(Nat.add(Nat.add(AM, d), 1n), Nat.add(M, B2))
          == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(M, B2), Nat.add(AM, k),
      Nat.add(Nat.add(AM, d), 1n),
      Equal.sym(Nat, Nat.add(Nat.add(AM, d), 1n), Nat.add(AM, k), eX), hA)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(1n, Nat.add(t, 1n), M, ht,
      NatProof.Nat.is_le_add_self_l(t, 1n))
  +hZ : {Nat.is_le(1n, Nat.add(M, B2)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, M, Nat.add(M, B2), hM1,
      CB.CB.is_le_add_self_r(M, B2))
  +hX : {Nat.is_le(Nat.add(AM, d), Z1) == True{} : Bool} =
    CL.le_pred_add(Nat.add(AM, d), Nat.add(M, B2), hA2, hZ)
  +h1 : {Nat.is_le(Nat.add(Nat.mul(2n, M), Nat.add(AM, d)),
                   Nat.add(Nat.mul(2n, M), Z1)) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.add(AM, d), Z1, Nat.mul(2n, M), hX)
  +eM : {M == Nat.add(t, 1n) : Nat} = Equal.sym(Nat, Nat.add(t, 1n), M, ht)
  +eZ1 : {Z1 == Nat.add(t, B2) : Nat} =
    Equal.trans(Nat, Z1, Nat.sub(Nat.add(Nat.add(t, 1n), B2), 1n),
      Nat.add(t, B2),
      Equal.cong(Nat, Nat,
        z => Nat.sub(Nat.add(z, B2), 1n), M, Nat.add(t, 1n), eM),
      CL.sub_sum_one(t, B2))
  +eZ2 : {Y == Nat.add(t, Z1) : Nat} =
    Equal.trans(Nat, Y, Nat.add(t, Nat.add(t, B2)),
      Nat.add(t, Z1),
      Equal.trans(Nat, Y, Nat.add(Nat.add(t, t), B2),
        Nat.add(t, Nat.add(t, B2)),
        Equal.cong(Nat, Nat, z => Nat.add(z, B2), Nat.mul(2n, t),
          Nat.add(t, t), CL.mul2(t)),
        NatProof.NatPrf.add_assoc(t, t, B2)),
      Equal.cong(Nat, Nat, z => Nat.add(t, z), Nat.add(t, B2), Z1,
        Equal.sym(Nat, Z1, Nat.add(t, B2), eZ1)))
  +eA0 : {Nat.add(Nat.mul(2n, M), Z1) == Nat.add(Nat.add(M, M), Z1) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, Z1), Nat.mul(2n, M),
      Nat.add(M, M), CL.mul2(M))
  +s1 : {Nat.add(Nat.add(M, Y), 1n) == Nat.add(M, Nat.add(Y, 1n)) : Nat} =
    NatProof.NatPrf.add_assoc(M, Y, 1n)
  +s2 : {Nat.add(M, Nat.add(Y, 1n))
         == Nat.add(M, Nat.add(Nat.add(t, Z1), 1n)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(M, Nat.add(z, 1n)), Y,
      Nat.add(t, Z1), eZ2)
  +s3 : {Nat.add(M, Nat.add(Nat.add(t, Z1), 1n))
         == Nat.add(M, Nat.add(t, Nat.add(Z1, 1n))) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(M, z),
      Nat.add(Nat.add(t, Z1), 1n), Nat.add(t, Nat.add(Z1, 1n)),
      NatProof.NatPrf.add_assoc(t, Z1, 1n))
  +s4 : {Nat.add(M, Nat.add(t, Nat.add(Z1, 1n)))
         == Nat.add(Nat.add(M, t), Nat.add(Z1, 1n)) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(M, t), Nat.add(Z1, 1n)),
      Nat.add(M, Nat.add(t, Nat.add(Z1, 1n))),
      NatProof.NatPrf.add_assoc(M, t, Nat.add(Z1, 1n)))
  +s5 : {Nat.add(Nat.add(M, t), Nat.add(Z1, 1n))
         == Nat.add(Nat.add(M, t), Nat.add(1n, Z1)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(M, t), z),
      Nat.add(Z1, 1n), Nat.add(1n, Z1), NatProof.NatPrf.add_comm(Z1, 1n))
  +s6 : {Nat.add(Nat.add(M, t), Nat.add(1n, Z1))
         == Nat.add(Nat.add(Nat.add(M, t), 1n), Z1) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(Nat.add(M, t), 1n), Z1),
      Nat.add(Nat.add(M, t), Nat.add(1n, Z1)),
      NatProof.NatPrf.add_assoc(Nat.add(M, t), 1n, Z1))
  +s7 : {Nat.add(Nat.add(Nat.add(M, t), 1n), Z1)
         == Nat.add(Nat.add(M, Nat.add(t, 1n)), Z1) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, Z1),
      Nat.add(Nat.add(M, t), 1n), Nat.add(M, Nat.add(t, 1n)),
      NatProof.NatPrf.add_assoc(M, t, 1n))
  +s8 : {Nat.add(Nat.add(M, Nat.add(t, 1n)), Z1)
         == Nat.add(Nat.add(M, M), Z1) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(M, z), Z1),
      Nat.add(t, 1n), M, ht)
  +s9 : {Nat.add(Nat.add(M, Y), 1n) == Nat.add(Nat.add(M, M), Z1) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(M, Y), 1n), Nat.add(M, Nat.add(Y, 1n)),
      Nat.add(Nat.add(M, M), Z1), s1,
      Equal.trans(Nat, Nat.add(M, Nat.add(Y, 1n)),
        Nat.add(M, Nat.add(Nat.add(t, Z1), 1n)),
        Nat.add(Nat.add(M, M), Z1), s2,
        Equal.trans(Nat, Nat.add(M, Nat.add(Nat.add(t, Z1), 1n)),
          Nat.add(M, Nat.add(t, Nat.add(Z1, 1n))),
          Nat.add(Nat.add(M, M), Z1), s3,
          Equal.trans(Nat, Nat.add(M, Nat.add(t, Nat.add(Z1, 1n))),
            Nat.add(Nat.add(M, t), Nat.add(Z1, 1n)),
            Nat.add(Nat.add(M, M), Z1), s4,
            Equal.trans(Nat, Nat.add(Nat.add(M, t), Nat.add(Z1, 1n)),
              Nat.add(Nat.add(M, t), Nat.add(1n, Z1)),
              Nat.add(Nat.add(M, M), Z1), s5,
              Equal.trans(Nat, Nat.add(Nat.add(M, t), Nat.add(1n, Z1)),
                Nat.add(Nat.add(Nat.add(M, t), 1n), Z1),
                Nat.add(Nat.add(M, M), Z1), s6,
                Equal.trans(Nat, Nat.add(Nat.add(Nat.add(M, t), 1n), Z1),
                  Nat.add(Nat.add(M, Nat.add(t, 1n)), Z1),
                  Nat.add(Nat.add(M, M), Z1), s7, s8)))))))
  +e2M : {Nat.add(Nat.mul(2n, M), Z1) == Nat.add(Nat.add(M, Y), 1n) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(2n, M), Z1),
      Nat.add(Nat.add(M, M), Z1), Nat.add(Nat.add(M, Y), 1n), eA0,
      Equal.sym(Nat, Nat.add(Nat.add(M, Y), 1n), Nat.add(Nat.add(M, M), Z1),
        s9))
  +G0 : {Nat.is_le(Nat.add(Nat.mul(2n, M), Nat.add(AM, d)),
             Nat.add(Nat.add(M, Y), 1n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(Nat.mul(2n, M), Nat.add(AM, d)),
      Nat.add(Nat.mul(2n, M), Z1), Nat.add(Nat.add(M, Y), 1n), e2M, h1)
  +eAssoc : {Nat.add(Nat.add(Nat.mul(2n, M), AM), d)
             == Nat.add(Nat.mul(2n, M), Nat.add(AM, d)) : Nat} =
    NatProof.NatPrf.add_assoc(Nat.mul(2n, M), AM, d)
  NatProof.Nat.is_le_eq_l(Nat.add(Nat.add(M, Y), 1n),
    Nat.add(Nat.mul(2n, M), Nat.add(AM, d)),
    Nat.add(Nat.add(Nat.mul(2n, M), AM), d),
    Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(2n, M), AM), d),
      Nat.add(Nat.mul(2n, M), Nat.add(AM, d)), eAssoc), G0)

# The inside-guess branch alone is above the model bound: the class walk at
# `M - 1` candidates with `k - 1` classes supplies the other classes.
def CL.ixlb_mx(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
     Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n))))
   == True{} : Bool}:
  +xs : +List<Nat> = CL.vals(k, M)
  +t : Nat = Nat.sub(M, 1n)
  +d : Nat = Nat.sub(k, 1n)
  +B2 : Nat = CL.asum(k, t, d, Nat.add(t, 24n), k)
  +Y : Nat = Nat.add(Nat.mul(2n, t), B2)
  +F : Nat = Nat.add(t, 24n)
  +hM2 : {Nat.is_le(2n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(2n, k, M, hk, hkM)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +h1t : {Nat.is_le(1n, t) == True{} : Bool} = CL.one_le_pred(M, hM2)
  +htm : {Nat.add(t, 1n) == M : Nat} =
    Equal.trans(Nat, Nat.add(t, 1n), Nat.add(1n, t), M,
      NatProof.NatPrf.add_comm(t, 1n), CT.CT.nat_add_sub_of_le(M, 1n, hM1))
  +hlt : {Nat.is_lt(t, M) == True{} : Bool} = CL.pred_lt(M, hM1)
  +eJ : {Nat.add(1n, Nat.sub(k, 2n)) == d : Nat} = CL.add_one_sub_two(k, hk)
  +hsm0 : {Nat.is_le(
             Nat.sub(Nat.add(Nat.mul(2n, t),
               CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
               Nat.add(1n, Nat.sub(k, 2n))),
             CL.sm(xs, t, Nat.add(1n, Nat.sub(k, 2n)), 0n)) == True{} : Bool} =
    CL.sm_lb(k, xs, M, F, t, t, 0n, Nat.sub(k, 2n), htab, hlt,
      Equal.sym(Nat, Nat.add(t, 0n), t, NatProof.NatPrf.add_zero(t)),
      NatProof.Nat.is_le_refl(F), hk)
  +eA1 : {CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k) == B2 : Nat} =
    Equal.cong(Nat, Nat, z => CL.asum(k, t, z, F, k),
      Nat.add(1n, Nat.sub(k, 2n)), d, eJ)
  +eL1 : {Nat.add(Nat.mul(2n, t),
             CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k))
          == Y : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, t), z),
      CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k), B2, eA1)
  +eL : {Nat.sub(Nat.add(Nat.mul(2n, t),
             CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
             Nat.add(1n, Nat.sub(k, 2n)))
         == Nat.sub(Y, d) : Nat} =
    Equal.trans(Nat,
      Nat.sub(Nat.add(Nat.mul(2n, t),
        CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
        Nat.add(1n, Nat.sub(k, 2n))),
      Nat.sub(Y, Nat.add(1n, Nat.sub(k, 2n))), Nat.sub(Y, d),
      Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(1n, Nat.sub(k, 2n))),
        Nat.add(Nat.mul(2n, t),
          CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k)), Y, eL1),
      Equal.cong(Nat, Nat, z => Nat.sub(Y, z),
        Nat.add(1n, Nat.sub(k, 2n)), d, eJ))
  +eR : {CL.sm(xs, t, Nat.add(1n, Nat.sub(k, 2n)), 0n)
         == CL.sm(xs, t, d, 0n) : Nat} =
    Equal.cong(Nat, Nat, z => CL.sm(xs, t, z, 0n),
      Nat.add(1n, Nat.sub(k, 2n)), d, eJ)
  +hsm1 : {Nat.is_le(Nat.sub(Y, d),
              CL.sm(xs, t, Nat.add(1n, Nat.sub(k, 2n)), 0n))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(CL.sm(xs, t, Nat.add(1n, Nat.sub(k, 2n)), 0n),
      Nat.sub(Nat.add(Nat.mul(2n, t),
        CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
        Nat.add(1n, Nat.sub(k, 2n))), Nat.sub(Y, d), eL, hsm0)
  +hsm2 : {Nat.is_le(Nat.sub(Y, d), CL.sm(xs, t, d, 0n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(Y, d),
      CL.sm(xs, t, Nat.add(1n, Nat.sub(k, 2n)), 0n),
      CL.sm(xs, t, d, 0n), eR, hsm1)
  +hsm : {Nat.is_le(Nat.sub(Y, d), CL.mx(xs, t, d)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(Y, d), CL.sm(xs, t, d, 0n),
      CL.mx(xs, t, d),
      Equal.sym(Nat, CL.mx(xs, t, d), CL.sm(xs, t, d, 0n),
        CL.mx_sm(xs, t, d, h1t)), hsm2)
  +hAle : {Nat.is_le(CL.A(k, M), Nat.add(Nat.sub(M, k), B2)) == True{} : Bool} =
    CL.asum_A_le(k, M, hk)
  +h1 : {Nat.is_le(Nat.add(CL.A(k, M), k),
             Nat.add(Nat.add(Nat.sub(M, k), B2), k)) == True{} : Bool} =
    NatProof.Nat.is_le_add_r(CL.A(k, M), Nat.add(Nat.sub(M, k), B2), k, hAle)
  +e1 : {Nat.add(Nat.add(Nat.sub(M, k), B2), k)
         == Nat.add(Nat.sub(M, k), Nat.add(B2, k)) : Nat} =
    NatProof.NatPrf.add_assoc(Nat.sub(M, k), B2, k)
  +e2 : {Nat.add(Nat.sub(M, k), Nat.add(B2, k))
         == Nat.add(Nat.sub(M, k), Nat.add(k, B2)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.sub(M, k), z),
      Nat.add(B2, k), Nat.add(k, B2), NatProof.NatPrf.add_comm(B2, k))
  +e3 : {Nat.add(Nat.sub(M, k), Nat.add(k, B2))
         == Nat.add(Nat.add(Nat.sub(M, k), k), B2) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(Nat.sub(M, k), k), B2),
      Nat.add(Nat.sub(M, k), Nat.add(k, B2)),
      NatProof.NatPrf.add_assoc(Nat.sub(M, k), k, B2))
  +e4 : {Nat.add(Nat.add(Nat.sub(M, k), k), B2) == Nat.add(M, B2) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, B2),
      Nat.add(Nat.sub(M, k), k), M, CL.sub_add_k(M, k, hkM))
  +e5 : {Nat.add(Nat.add(Nat.sub(M, k), B2), k) == Nat.add(M, B2) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(Nat.sub(M, k), B2), k),
      Nat.add(Nat.sub(M, k), Nat.add(B2, k)), Nat.add(M, B2), e1,
      Equal.trans(Nat, Nat.add(Nat.sub(M, k), Nat.add(B2, k)),
        Nat.add(Nat.sub(M, k), Nat.add(k, B2)), Nat.add(M, B2), e2,
        Equal.trans(Nat, Nat.add(Nat.sub(M, k), Nat.add(k, B2)),
          Nat.add(Nat.add(Nat.sub(M, k), k), B2), Nat.add(M, B2), e3, e4)))
  +hA : {Nat.is_le(Nat.add(CL.A(k, M), k), Nat.add(M, B2)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(CL.A(k, M), k),
      Nat.add(Nat.add(Nat.sub(M, k), B2), k), Nat.add(M, B2), e5, h1)
  +G : {Nat.is_le(Nat.add(Nat.add(Nat.mul(2n, M), CL.A(k, M)), d),
             Nat.add(Nat.add(M, Y), 1n)) == True{} : Bool} =
    CL.mx_arith(k, M, CL.A(k, M), B2, t, hk1, hA, htm)
  +hsub1 : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
                      Nat.sub(Nat.add(M, Y), d)) == True{} : Bool} =
    CL.sub1_le(Nat.add(Nat.mul(2n, M), CL.A(k, M)), Nat.add(M, Y), d, G)
  +hb1 : {Nat.is_le(Nat.sub(Nat.add(M, Y), d),
                    Nat.add(M, Nat.sub(Y, d))) == True{} : Bool} =
    CL.sub_add_out(M, Y, d)
  +hb2 : {Nat.is_le(Nat.add(M, Nat.sub(Y, d)),
                    Nat.add(M, CL.mx(xs, t, d))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.sub(Y, d), CL.mx(xs, t, d), M, hsm)
  NatProof.Nat.is_le_trans(
    Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
    Nat.sub(Nat.add(M, Y), d), Nat.add(M, CL.mx(xs, t, d)), hsub1,
    NatProof.Nat.is_le_trans(Nat.sub(Nat.add(M, Y), d),
      Nat.add(M, Nat.sub(Y, d)), Nat.add(M, CL.mx(xs, t, d)), hb1, hb2))

# ---------------------------------------------------------------------------
# The model value at one size
# ---------------------------------------------------------------------------
#
# `CL.ixlb_M_htab` reads the table fact at the table's own length: the model
# value at `M` candidates is at least `2M + A(k,M) - 1`, under the table fact
# for the table of `M` entries. The small sizes need `A(k,0) = A(k,1) = 0`, the
# large ones the two branches of the node entry.

# The level sum at zero candidates is zero.
def CL.A_zero(+k: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {CL.A(k, 0n) == 0n : Nat}:
  CL.asum_zero(k, 0n, 1n, Nat.add(0n, 24n), k,
    NatProof.Nat.is_le_zero_l(Nat.mul(1n, k)), {==}, hk1)

# The model value at `n` candidates is at least `n`: both terms of the node
# entry pay for every candidate once.
def CL.fmin_ge_self(+k: Nat, +kr: Nat, +n: Nat,
    +hkr: {Nat.is_le(1n, kr) == True{} : Bool}) ->
  {Nat.is_le(n, CL.fmin(n, kr, k)) == True{} : Bool}:
  match kr:
    case 0n:
      Empty.absurd({Nat.is_le(n, CL.fmin(n, 0n, k)) == True{} : Bool},
        Logic.Proof.false_ne_true(hkr))
    case 1n+kp:
      match n:
        case 0n:
          NatProof.Nat.is_le_refl(0n)
        case 1n+np:
          +vs : +List<Nat> = CL.vals(k, 1n+np)
          +mxv : Nat = CL.mx(vs, np, kp)
          +omv : Nat = CL.omx(vs, 1n+np, 1n+kp)
          +bk : Nat = CL.base(vs, 1n+np, k)
          +hx : {Nat.is_le(1n+np, Nat.add(1n+np, mxv)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(1n+np, Nat.add(mxv, 1n+np),
              Nat.add(1n+np, mxv), NatProof.NatPrf.add_comm(mxv, 1n+np),
              NatProof.Nat.is_le_add_self_l(mxv, 1n+np))
          +ho : {Nat.is_le(1n+np, Nat.add(1n+np, omv)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(1n+np, Nat.add(omv, 1n+np),
              Nat.add(1n+np, omv), NatProof.NatPrf.add_comm(omv, 1n+np),
              NatProof.Nat.is_le_add_self_l(omv, 1n+np))
          +hb : {Nat.is_le(1n+np, CL.base(vs, 1n+np, 1n+kp)) == True{} : Bool} =
            CL.min_ge(Nat.add(1n+np, mxv), Nat.add(1n+np, omv), 1n+np, hx, ho)
          +h2 : {Nat.is_le(1n+np, Nat.add(1n+np, bk)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(1n+np, Nat.add(bk, 1n+np),
              Nat.add(1n+np, bk), NatProof.NatPrf.add_comm(bk, 1n+np),
              NatProof.Nat.is_le_add_self_l(bk, 1n+np))
          CL.min_ge(CL.base(vs, 1n+np, 1n+kp), Nat.add(1n+np, bk), 1n+np,
            hb, h2)

# ---------------------------------------------------------------------------
# The outside branch below the model bound
# ---------------------------------------------------------------------------
#
# Below `k` the outside branch of the node entry still pays for every candidate:
# the class of offset `p` holds `p` candidates and the rest are `k - 1` classes
# of `M - p` candidates, so every scan term is at least `M`.

# Every scan term of the outside branch is at least the candidate count.
def CL.go_lb_M(+k: Nat, +M: Nat, +fuel: Nat, +p: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hp1: {Nat.is_le(1n, p) == True{} : Bool},
    +hpf: {Nat.is_le(Nat.add(p, fuel), M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {CL.go_lb(CL.vals(k, M), M, Nat.sub(k, 1n), fuel, p, Nat.sub(M, 1n))
   == True{} : Bool}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      +hpM : {Nat.is_lt(p, M) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(p, Nat.add(p, 1n), M,
          CB.CB.lt_add_one(p),
          NatProof.Nat.is_le_trans(Nat.add(p, 1n), Nat.add(p, 1n+f), M,
            NatProof.Nat.is_le_add_l(1n, 1n+f, p,
              CB.CB.is_le_add_self_r(1n, f)), hpf))
      +hle_pM : {Nat.is_le(p, M) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(p, M, hpM)
      +q : Nat = Nat.sub(M, p)
      +hM0 : {Nat.add(p, q) == M : Nat} =
        CT.CT.nat_add_sub_of_le(M, p, hle_pM)
      +hq1 : {Nat.is_le(1n, q) == True{} : Bool} =
        CL.le_sub_of_add_le(p, 1n, M, CL.le_succ_of_lt(p, M, hpM))
      +hqpred : {Nat.is_le(q, Nat.sub(M, 1n)) == True{} : Bool} =
        CL.sub_le_l(M, 1n, p, hp1)
      +hqM0 : {Nat.is_lt(q, Nat.add(1n, Nat.sub(M, 1n))) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(q, Nat.sub(M, 1n), hqpred)
      +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, p, M, hp1, hle_pM)
      +hqM : {Nat.is_lt(q, M) == True{} : Bool} =
        CB.CB.lt_eq_r(q, Nat.add(1n, Nat.sub(M, 1n)), M,
          CL.one_add_pred(M, hM1), hqM0)
      +hixp : {Nat.is_le(p, CL.ix(p, CL.vals(k, M))) == True{} : Bool} =
        CL.ix_ge_p(k, M, p, htab, hpM)
      +hk1 : {Nat.is_le(1n, Nat.sub(k, 1n)) == True{} : Bool} =
        CL.one_le_pred(k, hk)
      +hlt0 : {Nat.is_lt(Nat.add(q, 0n), M) == True{} : Bool} =
        CB.CB.lt_eq_l(M, q, Nat.add(q, 0n),
          Equal.sym(Nat, Nat.add(q, 0n), q, NatProof.NatPrf.add_zero(q)), hqM)
      +hsm : {Nat.is_le(Nat.add(q, 0n),
                 CL.sm(CL.vals(k, M), q, Nat.sub(k, 1n), 0n)) == True{} : Bool} =
        CL.sm_ge_n(k, M, q, Nat.sub(k, 1n), 0n, htab, hlt0, hk1)
      +hsm2 : {Nat.is_le(q, CL.sm(CL.vals(k, M), q, Nat.sub(k, 1n), 0n))
               == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(CL.sm(CL.vals(k, M), q, Nat.sub(k, 1n), 0n),
          Nat.add(q, 0n), q, NatProof.NatPrf.add_zero(q), hsm)
      +hmx : {Nat.is_le(q, CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))
              == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(q,
          CL.sm(CL.vals(k, M), q, Nat.sub(k, 1n), 0n),
          CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)),
          Equal.sym(Nat, CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)),
            CL.sm(CL.vals(k, M), q, Nat.sub(k, 1n), 0n),
            CL.mx_sm(CL.vals(k, M), q, Nat.sub(k, 1n), hq1)),
          hsm2)
      +hsum : {Nat.is_le(Nat.add(p, q), Nat.add(CL.ix(p, CL.vals(k, M)),
                 CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))) == True{} : Bool} =
        CB.CB.is_le_add(p, CL.ix(p, CL.vals(k, M)), q,
          CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)), hixp, hmx)
      +hx : {Nat.is_le(M, Nat.add(CL.ix(p, CL.vals(k, M)),
                 CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n))),
          Nat.add(p, q), M, hM0, hsum)
      +hx2 : {Nat.is_le(Nat.sub(M, 1n), Nat.add(CL.ix(p, CL.vals(k, M)),
                 CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.sub(M, 1n), M,
          Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n))),
          CL.sub_le_self(M, 1n), hx)
      +hpf2 : {Nat.is_le(Nat.add(Nat.add(p, 1n), f), M) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(M, Nat.add(p, 1n+f),
          Nat.add(Nat.add(p, 1n), f),
          Equal.sym(Nat, Nat.add(Nat.add(p, 1n), f), Nat.add(p, 1n+f),
            NatProof.NatPrf.add_assoc(p, 1n, f)), hpf)
      +hih : {CL.go_lb(CL.vals(k, M), M, Nat.sub(k, 1n), f, Nat.add(p, 1n),
                 Nat.sub(M, 1n)) == True{} : Bool} =
        CL.go_lb_M(k, M, f, Nat.add(p, 1n), hk,
          NatProof.Nat.is_le_add_self_l(p, 1n), hpf2, htab)
      Logic.Proof.and_intro(
        Nat.is_le(Nat.sub(M, 1n), Nat.add(CL.ix(p, CL.vals(k, M)),
          CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))),
        CL.go_lb(CL.vals(k, M), M, Nat.sub(k, 1n), f, Nat.add(p, 1n),
          Nat.sub(M, 1n)), hx2, hih)

# The outside branch alone is at least the candidate count minus one.
def CL.omx_lb_M(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(M, 1n), CL.omx(CL.vals(k, M), M, k)) == True{} : Bool}:
  +xs : +List<Nat> = CL.vals(k, M)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +t : Nat = Nat.sub(M, 1n)
  +fuel2 : Nat = Nat.sub(M, 2n)
  +X : Nat = Nat.sub(M, 1n)
  +e1 : {CL.omx(xs, M, k) == CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n)
         : Nat} =
    CL.omx_succ(xs, M, k, hM1, hk1)
  +eT : {Nat.add(1n, fuel2) == t : Nat} = CL.add_one_sub_two(M, hM2)
  +eL : {Nat.add(1n, Nat.add(1n, fuel2)) == M : Nat} =
    Equal.trans(Nat, Nat.add(1n, Nat.add(1n, fuel2)), Nat.add(1n, t), M,
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(1n, fuel2), t, eT),
      CL.one_add_pred(M, hM1))
  +hpf : {Nat.is_le(Nat.add(1n, Nat.add(1n, fuel2)), M) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(1n, Nat.add(1n, fuel2)),
      Nat.add(1n, Nat.add(1n, fuel2)), M, eL,
      NatProof.Nat.is_le_refl(Nat.add(1n, Nat.add(1n, fuel2))))
  +hgo : {CL.go_lb(xs, M, Nat.sub(k, 1n), Nat.add(1n, fuel2), 1n, X)
          == True{} : Bool} =
    CL.go_lb_M(k, M, Nat.add(1n, fuel2), 1n, hk,
      NatProof.Nat.is_le_refl(1n), hpf, htab)
  +hscan0 : {Nat.is_le(X, CL.omx_go(xs, M, Nat.sub(k, 1n),
                Nat.add(1n, fuel2), 1n)) == True{} : Bool} =
    CL.go_le(xs, M, Nat.sub(k, 1n), fuel2, 1n, X, hgo)
  +hscan1 : {Nat.is_le(X, CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n))
             == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(X, CL.omx_go(xs, M, Nat.sub(k, 1n),
        Nat.add(1n, fuel2), 1n), CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n),
      Equal.cong(Nat, Nat, z => CL.omx_go(xs, M, Nat.sub(k, 1n), z, 1n),
        Nat.add(1n, fuel2), t, eT), hscan0)
  NatProof.Nat.is_le_eq_r(X, CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n),
    CL.omx(xs, M, k), Equal.sym(Nat, CL.omx(xs, M, k),
      CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n), e1), hscan1)

# ---------------------------------------------------------------------------
# The table fact at the table's own length
# ---------------------------------------------------------------------------
#
# The model value at `M` candidates is above `2M + A(k,M) - 1`, the bound the
# table entries carry. `CL.ixlb_M_mx` and `CL.ixlb_M_omx` supply the two terms of
# the node entry; below `k` the level sum is `M - k = 0` and both terms pay for
# every candidate once.

# Below the first level of the table the level sum is `M - k`, which is zero
# when `M <= k`.
def CL.ixlb_M_below_A(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hMk: {Nat.is_le(M, k) == True{} : Bool}) ->
  {CL.A(k, M) == 0n : Nat}:
  +hkk : {Nat.is_le(k, Nat.mul(k, k)) == True{} : Bool} =
    CL.pow_le_mul(k, k, hk1)
  +hn : {Nat.is_le(M, Nat.mul(k, k)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(M, k, Nat.mul(k, k), hMk, hkk)
  +eA0 : {CL.A(k, M) == Nat.sub(M, k) : Nat} = CL.A_eq(k, M, hk, hn)
  +ez : {Nat.sub(M, k) == 0n : Nat} = CL.sub_zero(M, k, hMk)
  Equal.trans(Nat, CL.A(k, M), Nat.sub(M, k), 0n, eA0, ez)

# The model bound below `k` is the candidate count plus its predecessor.
def CL.ixlb_M_below_lin(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +hMk: {Nat.is_le(M, k) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
     Nat.add(M, Nat.sub(M, 1n))) == True{} : Bool}:
  +eA : {CL.A(k, M) == 0n : Nat} =
    CL.ixlb_M_below_A(k, M, hk, hk1, hMk)
  +e1 : {Nat.add(Nat.mul(2n, M), CL.A(k, M)) == Nat.mul(2n, M) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(2n, M), CL.A(k, M)),
      Nat.add(Nat.mul(2n, M), 0n), Nat.mul(2n, M),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, M), z),
        CL.A(k, M), 0n, eA),
      NatProof.NatPrf.add_zero(Nat.mul(2n, M)))
  +eL : {Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n)
         == Nat.sub(Nat.mul(2n, M), 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.sub(z, 1n),
      Nat.add(Nat.mul(2n, M), CL.A(k, M)), Nat.mul(2n, M), e1)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +hap : {Nat.add(M, Nat.sub(M, 1n)) == Nat.sub(Nat.mul(2n, M), 1n) : Nat} =
    CL.add_pred_self(M, hM1)
  +hstart : {Nat.is_le(Nat.sub(Nat.mul(2n, M), 1n),
                Nat.add(M, Nat.sub(M, 1n))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(Nat.mul(2n, M), 1n),
      Nat.sub(Nat.mul(2n, M), 1n), Nat.add(M, Nat.sub(M, 1n)),
      Equal.sym(Nat, Nat.add(M, Nat.sub(M, 1n)), Nat.sub(Nat.mul(2n, M), 1n),
        hap),
      NatProof.Nat.is_le_refl(Nat.sub(Nat.mul(2n, M), 1n)))
  NatProof.Nat.is_le_eq_l(Nat.add(M, Nat.sub(M, 1n)),
    Nat.sub(Nat.mul(2n, M), 1n),
    Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
    Equal.sym(Nat, Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
      Nat.sub(Nat.mul(2n, M), 1n), eL),
    hstart)

# The guess inside the list, below `k`: the other candidates alone are one
# class per candidate.
def CL.ixlb_M_mx_below(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool},
    +hMk: {Nat.is_le(M, k) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
     Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n))))
   == True{} : Bool}:
  +hla : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
            Nat.add(M, Nat.sub(M, 1n))) == True{} : Bool} =
    CL.ixlb_M_below_lin(k, M, hk, hk1, hM2, hMk)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +ht : {Nat.is_le(1n, Nat.sub(M, 1n)) == True{} : Bool} =
    CL.one_le_pred(M, hM2)
  +hj : {Nat.is_le(1n, Nat.sub(k, 1n)) == True{} : Bool} =
    CL.one_le_pred(k, hk)
  +hlt0 : {Nat.is_lt(Nat.add(Nat.sub(M, 1n), 0n), M) == True{} : Bool} =
    CB.CB.lt_eq_l(M, Nat.sub(M, 1n), Nat.add(Nat.sub(M, 1n), 0n),
      Equal.sym(Nat, Nat.add(Nat.sub(M, 1n), 0n), Nat.sub(M, 1n),
        NatProof.NatPrf.add_zero(Nat.sub(M, 1n))),
      CL.pred_lt(M, hM1))
  +hsm : {Nat.is_le(Nat.add(Nat.sub(M, 1n), 0n),
             CL.sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n), 0n))
           == True{} : Bool} =
    CL.sm_ge_n(k, M, Nat.sub(M, 1n), Nat.sub(k, 1n), 0n, htab, hlt0, hj)
  +hsm2 : {Nat.is_le(Nat.sub(M, 1n),
             CL.sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n), 0n))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(
      CL.sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n), 0n),
      Nat.add(Nat.sub(M, 1n), 0n), Nat.sub(M, 1n),
      NatProof.NatPrf.add_zero(Nat.sub(M, 1n)), hsm)
  +hmx : {Nat.is_le(Nat.sub(M, 1n),
             CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n)))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(M, 1n),
      CL.sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n), 0n),
      CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n)),
      Equal.sym(Nat, CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n)),
        CL.sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n), 0n),
        CL.mx_sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n), ht)),
      hsm2)
  +hmxa : {Nat.is_le(Nat.add(M, Nat.sub(M, 1n)),
              Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n),
                Nat.sub(k, 1n)))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.sub(M, 1n),
      CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n)), M, hmx)
  NatProof.Nat.is_le_trans(
    Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
    Nat.add(M, Nat.sub(M, 1n)),
    Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n))),
    hla, hmxa)

# The guess outside the list, below `k`: every class is proper, so the scan
# stays above `M - 1`.
def CL.ixlb_M_omx_below(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool},
    +hMk: {Nat.is_le(M, k) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
     Nat.add(M, CL.omx(CL.vals(k, M), M, k))) == True{} : Bool}:
  +hla : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
            Nat.add(M, Nat.sub(M, 1n))) == True{} : Bool} =
    CL.ixlb_M_below_lin(k, M, hk, hk1, hM2, hMk)
  +homx : {Nat.is_le(Nat.sub(M, 1n), CL.omx(CL.vals(k, M), M, k))
           == True{} : Bool} =
    CL.omx_lb_M(k, M, hk, hk1, hM2, htab)
  +homxa : {Nat.is_le(Nat.add(M, Nat.sub(M, 1n)),
              Nat.add(M, CL.omx(CL.vals(k, M), M, k))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.sub(M, 1n),
      CL.omx(CL.vals(k, M), M, k), M, homx)
  NatProof.Nat.is_le_trans(
    Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
    Nat.add(M, Nat.sub(M, 1n)),
    Nat.add(M, CL.omx(CL.vals(k, M), M, k)), hla, homxa)

# The guess inside the list of the node entry at `M`.
def CL.ixlb_M_mx(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool},
    b: Bool, +eb: {b == Nat.is_le(k, M) : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
     Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n))))
   == True{} : Bool}:
  match b:
    case True{}:
      +hkM : {Nat.is_le(k, M) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_le(k, M), eb)
      CL.ixlb_mx(k, M, hk, hkM, hk1, htab)
    case False{}:
      +ef : {Nat.is_le(k, M) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_le(k, M), eb)
      +hMk : {Nat.is_le(M, k) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(M, k, CL.lt_of_le_false(k, M, ef))
      CL.ixlb_M_mx_below(k, M, hk, hk1, hM2, htab, hMk)

# The guess outside the list of the node entry at `M`.
def CL.ixlb_M_omx(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool},
    b: Bool, +eb: {b == Nat.is_le(k, M) : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
     Nat.add(M, CL.omx(CL.vals(k, M), M, k))) == True{} : Bool}:
  match b:
    case True{}:
      +hkM : {Nat.is_le(k, M) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_le(k, M), eb)
      CL.ixlb_omx(k, M, hk, hkM, hk1, htab)
    case False{}:
      +ef : {Nat.is_le(k, M) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_le(k, M), eb)
      +hMk : {Nat.is_le(M, k) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(M, k, CL.lt_of_le_false(k, M, ef))
      CL.ixlb_M_omx_below(k, M, hk, hk1, hM2, htab, hMk)

# The table fact read at the table's own length.
def CL.ixlb_M_htab(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
     CL.fmin(M, k, k)) == True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(0n, M)), 1n),
           CL.fmin(M, 0n, 0n)) == True{} : Bool},
        Logic.Proof.false_ne_true(hk))
    case 1n:
      Empty.absurd(
        {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(1n, M)), 1n),
           CL.fmin(M, 1n, 1n)) == True{} : Bool},
        Logic.Proof.false_ne_true(hk))
    case 1n+1n+kp:
      match M:
        case 0n:
          +hk1 : {Nat.is_le(1n, 1n+1n+kp) == True{} : Bool} = {==}
          +eA : {CL.A(1n+1n+kp, 0n) == 0n : Nat} = CL.A_zero(1n+1n+kp, hk1)
          +e1 : {Nat.sub(Nat.add(Nat.mul(2n, 0n), CL.A(1n+1n+kp, 0n)), 1n)
                 == 0n : Nat} =
            Equal.cong(Nat, Nat,
              z => Nat.sub(Nat.add(Nat.mul(2n, 0n), z), 1n),
              CL.A(1n+1n+kp, 0n), 0n, eA)
          +h0 : {Nat.is_le(Nat.sub(0n, 1n), CL.fmin(0n, 1n+1n+kp, 1n+1n+kp))
                 == True{} : Bool} =
            NatProof.Nat.is_le_refl(0n)
          NatProof.Nat.is_le_eq_l(CL.fmin(0n, 1n+1n+kp, 1n+1n+kp),
            Nat.sub(0n, 1n),
            Nat.sub(Nat.add(Nat.mul(2n, 0n), CL.A(1n+1n+kp, 0n)), 1n),
            e1, h0)
        case 1n:
          +hk1 : {Nat.is_le(1n, 1n+1n+kp) == True{} : Bool} = {==}
          +eA0 : {CL.A(1n+1n+kp, 1n) == Nat.sub(1n, 1n+1n+kp) : Nat} =
            CL.A_eq(1n+1n+kp, 1n, hk, {==})
          +ez : {Nat.sub(1n, 1n+1n+kp) == 0n : Nat} =
            CL.sub_zero(1n, 1n+1n+kp, hk1)
          +eA : {CL.A(1n+1n+kp, 1n) == 0n : Nat} =
            Equal.trans(Nat, CL.A(1n+1n+kp, 1n), Nat.sub(1n, 1n+1n+kp),
              0n, eA0, ez)
          +e1 : {Nat.sub(Nat.add(Nat.mul(2n, 1n), CL.A(1n+1n+kp, 1n)), 1n)
                 == 1n : Nat} =
            Equal.cong(Nat, Nat,
              z => Nat.sub(Nat.add(Nat.mul(2n, 1n), z), 1n),
              CL.A(1n+1n+kp, 1n), 0n, eA)
          +hfg : {Nat.is_le(1n, CL.fmin(1n, 1n+1n+kp, 1n+1n+kp))
                  == True{} : Bool} =
            CL.fmin_ge_self(1n+1n+kp, 1n+1n+kp, 1n, hk1)
          NatProof.Nat.is_le_eq_l(CL.fmin(1n, 1n+1n+kp, 1n+1n+kp), 1n,
            Nat.sub(Nat.add(Nat.mul(2n, 1n), CL.A(1n+1n+kp, 1n)), 1n),
            Equal.sym(Nat,
              Nat.sub(Nat.add(Nat.mul(2n, 1n), CL.A(1n+1n+kp, 1n)), 1n),
              1n, e1),
            hfg)
        case 1n+1n+mp:
          +hk1 : {Nat.is_le(1n, 1n+1n+kp) == True{} : Bool} = {==}
          +hM2 : {Nat.is_le(2n, 1n+1n+mp) == True{} : Bool} =
            CL.le_r(2n, Nat.add(mp, 2n), Nat.add(2n, mp),
              NatProof.NatPrf.add_comm(mp, 2n),
              NatProof.Nat.is_le_add_self_l(mp, 2n))
          +hmxf : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, 1n+1n+mp),
                     CL.A(1n+1n+kp, 1n+1n+mp)), 1n),
                   Nat.add(1n+1n+mp,
                     CL.mx(CL.vals(1n+1n+kp, 1n+1n+mp),
                       Nat.sub(1n+1n+mp, 1n), Nat.sub(1n+1n+kp, 1n))))
                   == True{} : Bool} =
            CL.ixlb_M_mx(1n+1n+kp, 1n+1n+mp, hk, hk1, hM2, htab,
              Nat.is_le(1n+1n+kp, 1n+1n+mp), {==})
          +homxf : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, 1n+1n+mp),
                     CL.A(1n+1n+kp, 1n+1n+mp)), 1n),
                   Nat.add(1n+1n+mp,
                     CL.omx(CL.vals(1n+1n+kp, 1n+1n+mp), 1n+1n+mp,
                       1n+1n+kp))) == True{} : Bool} =
            CL.ixlb_M_omx(1n+1n+kp, 1n+1n+mp, hk, hk1, hM2, htab,
              Nat.is_le(1n+1n+kp, 1n+1n+mp), {==})
          +ef : {CL.fmin(1n+1n+mp, 1n+1n+kp, 1n+1n+kp)
                 == CL.base(CL.vals(1n+1n+kp, 1n+1n+mp), 1n+1n+mp,
                      1n+1n+kp) : Nat} =
            CL.fmin_self(1n+1n+kp, 1n+1n+mp)
          NatProof.Nat.is_le_eq_r(
            Nat.sub(Nat.add(Nat.mul(2n, 1n+1n+mp),
              CL.A(1n+1n+kp, 1n+1n+mp)), 1n),
            CL.base(CL.vals(1n+1n+kp, 1n+1n+mp), 1n+1n+mp, 1n+1n+kp),
            CL.fmin(1n+1n+mp, 1n+1n+kp, 1n+1n+kp),
            Equal.sym(Nat, CL.fmin(1n+1n+mp, 1n+1n+kp, 1n+1n+kp),
              CL.base(CL.vals(1n+1n+kp, 1n+1n+mp), 1n+1n+mp, 1n+1n+kp), ef),
            CL.min_ge(Nat.add(1n+1n+mp,
                CL.mx(CL.vals(1n+1n+kp, 1n+1n+mp), Nat.sub(1n+1n+mp, 1n),
                  Nat.sub(1n+1n+kp, 1n))),
              Nat.add(1n+1n+mp,
                CL.omx(CL.vals(1n+1n+kp, 1n+1n+mp), 1n+1n+mp,
                  1n+1n+kp)),
              Nat.sub(Nat.add(Nat.mul(2n, 1n+1n+mp),
                CL.A(1n+1n+kp, 1n+1n+mp)), 1n), hmxf, homxf))

# ---------------------------------------------------------------------------
# The table induction
# ---------------------------------------------------------------------------
#
# The table of `M` entries carries the fact at every index below `M`. The
# entries up to `M - 1` are the entries of the shorter table (an append leaves
# a value below the length unchanged), and the new last index `M - 1` is the
# value at `M - 1` candidates, which the node entry bounds.

# The facts of the shorter table carry over to the appended table.
def CL.tlbk_vals(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool}) ->
  {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}:
  match M:
    case 0n:
      {==}
    case 1n+mp:
      +ih : {CL.tlbk(k, CL.vals(k, mp), mp, 0n) == True{} : Bool} =
        CL.tlbk_vals(k, mp, hk)
      +v : Nat = CL.fminT(CL.vals(k, mp), mp, k, k)
      +xs : +List<Nat> = CL.vals(k, mp)
      +hle : {Nat.is_le(Nat.add(0n, mp), List.length(&2, Nat, xs)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(0n, mp), mp,
          List.length(&2, Nat, xs),
          Equal.sym(Nat, List.length(&2, Nat, xs), mp, CL.len_vals(k, mp)),
          NatProof.Nat.is_le_refl(Nat.add(0n, mp)))
      +happ : {CL.tlbk(k, CL.app1(xs, v), mp, 0n) == True{} : Bool} =
        CL.tlbk_app1(k, xs, v, mp, 0n, hle, ih)
      +hh : {CL.ixlb(k, CL.app1(xs, v), mp) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(
          Nat.sub(Nat.add(Nat.mul(2n, mp), CL.A(k, mp)), 1n),
          CL.fmin(mp, k, k), CL.ix(mp, CL.app1(xs, v)),
          Equal.sym(Nat, CL.ix(mp, CL.app1(xs, v)), CL.fmin(mp, k, k),
            CL.ix_vals_len(k, mp)),
          CL.ixlb_M_htab(k, mp, hk, ih))
      +hi : {CL.ixlb(k, CL.app1(xs, v), Nat.add(0n, mp)) == True{} : Bool} = hh
      CL.tlbk_snoc(k, CL.app1(xs, v), mp, 0n, happ, hi)

# The model value at `M` candidates is at least `2M + A(k,M) - 1`, without the
# table hypothesis.
def CL.ixlb_M(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), 1n),
     CL.fmin(M, k, k)) == True{} : Bool}:
  CL.ixlb_M_htab(k, M, hk, CL.tlbk_vals(k, M, hk))

# ---------------------------------------------------------------------------
# The sharp model bound
# ---------------------------------------------------------------------------
#
# At and above `k*k - k + 2` the model value pays for `2M + A(k,M)` and not one
# less. The outside branch already reaches that total term by term; the inside
# branch needs one extra unit, which comes from the strict level shift
# `1 + asum(k,M,1,.,k*k) <= asum(k,M-1,k-1,.,k)` that holds from the threshold.

# `1 + (M - (e + 1)) = M - e` above `e`.
def CL.sub_succ_eq(+M: Nat, +e: Nat,
    +h: {Nat.is_le(Nat.add(e, 1n), M) == True{} : Bool}) ->
  {Nat.add(1n, Nat.sub(M, Nat.add(e, 1n))) == Nat.sub(M, e) : Nat}:
  match M:
    case 0n:
      +hz : {Nat.add(e, 1n) == 0n : Nat} =
        NatProof.Nat.eq_zero_of_le_zero(Nat.add(e, 1n), h)
      +ez : {0n == 1n+e : Nat} =
        Equal.trans(Nat, 0n, Nat.add(e, 1n), 1n+e,
          Equal.sym(Nat, Nat.add(e, 1n), 0n, hz),
          NatProof.NatPrf.add_comm(e, 1n))
      Empty.absurd(
        {Nat.add(1n, Nat.sub(0n, Nat.add(e, 1n))) == Nat.sub(0n, e) : Nat},
        NatProof.NatPrf.zero_ne_succ(e, ez))
    case 1n+mp:
      match e:
        case 0n:
          Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.sub(mp, 0n), mp,
            CL.sub_zero_r(mp))
        case 1n+ep:
          +hp : {Nat.is_le(Nat.add(ep, 1n), mp) == True{} : Bool} =
            NatProof.Nat.is_le_succ_inv(Nat.add(ep, 1n), mp, h)
          CL.sub_succ_eq(mp, ep, hp)

# `1 + (M - (e + d)) <= M - e` for `d` at least one and `e` below `M`.
def CL.sub_pred_le(+M: Nat, +e: Nat, +d: Nat,
    +hd: {Nat.is_le(1n, d) == True{} : Bool},
    +hMe: {Nat.is_le(Nat.add(e, 1n), M) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n, Nat.sub(M, Nat.add(e, d))), Nat.sub(M, e))
   == True{} : Bool}:
  match d:
    case 0n:
      Empty.absurd(
        {Nat.is_le(Nat.add(1n, Nat.sub(M, Nat.add(e, 0n))), Nat.sub(M, e))
         == True{} : Bool},
        Logic.Proof.false_ne_true(hd))
    case 1n+dp:
      match dp:
        case 0n:
          +he : {Nat.add(1n, Nat.sub(M, Nat.add(e, 1n))) == Nat.sub(M, e)
                 : Nat} =
            CL.sub_succ_eq(M, e, hMe)
          NatProof.Nat.is_le_eq_r(
            Nat.add(1n, Nat.sub(M, Nat.add(e, 1n))),
            Nat.add(1n, Nat.sub(M, Nat.add(e, 1n))), Nat.sub(M, e), he,
            NatProof.Nat.is_le_refl(
              Nat.add(1n, Nat.sub(M, Nat.add(e, 1n)))))
        case 1n+dq:
          +ih : {Nat.is_le(Nat.add(1n, Nat.sub(M, Nat.add(e, 1n+dq))),
                           Nat.sub(M, e)) == True{} : Bool} =
            CL.sub_pred_le(M, e, 1n+dq,
              CB.CB.is_le_add_self_r(1n, dq), hMe)
          +hle0 : {Nat.is_le(Nat.add(1n, dq),
                       Nat.add(Nat.add(1n, dq), 1n)) == True{} : Bool} =
            CB.CB.is_le_add_self_r(Nat.add(1n, dq), 1n)
          +hle : {Nat.is_le(Nat.add(e, 1n+dq), Nat.add(e, 1n+(1n+dq)))
                  == True{} : Bool} =
            NatProof.Nat.is_le_add_l(Nat.add(1n, dq),
              Nat.add(1n, Nat.add(1n, dq)), e,
              NatProof.Nat.is_le_eq_r(Nat.add(1n, dq),
                Nat.add(Nat.add(1n, dq), 1n), Nat.add(1n, Nat.add(1n, dq)),
                NatProof.NatPrf.add_comm(Nat.add(1n, dq), 1n), hle0))
          +hmono : {Nat.is_le(Nat.sub(M, Nat.add(e, 1n+(1n+dq))),
                     Nat.sub(M, Nat.add(e, 1n+dq))) == True{} : Bool} =
            CL.sub_le_l(M, Nat.add(e, 1n+dq), Nat.add(e, 1n+(1n+dq)), hle)
          +hmono2 : {Nat.is_le(Nat.add(1n, Nat.sub(M, Nat.add(e, 1n+(1n+dq)))),
                       Nat.add(1n, Nat.sub(M, Nat.add(e, 1n+dq))))
                     == True{} : Bool} =
            NatProof.Nat.is_le_add_l(Nat.sub(M, Nat.add(e, 1n+(1n+dq))),
              Nat.sub(M, Nat.add(e, 1n+dq)), 1n, hmono)
          NatProof.Nat.is_le_trans(
            Nat.add(1n, Nat.sub(M, Nat.add(e, 1n+(1n+dq)))),
            Nat.add(1n, Nat.sub(M, Nat.add(e, 1n+dq))), Nat.sub(M, e),
            hmono2, ih)

# The strict head of the level shift: the first term gains one because the
# threshold `k*k - k + 2` sits one above `k*k - k + 1`.
def CL.sub_head_le(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hM: {Nat.is_le(Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), 1n), M)
           == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n, Nat.sub(M, Nat.mul(k, k))),
     Nat.sub(Nat.sub(M, 1n), Nat.mul(Nat.sub(k, 1n), k))) == True{} : Bool}:
  +Q : Nat = Nat.mul(k, k)
  +d : Nat = Nat.sub(k, 1n)
  +E : Nat = Nat.mul(d, k)
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +hd : {Nat.is_le(1n, d) == True{} : Bool} = CL.one_le_pred(k, hk)
  +hQk : {Nat.is_le(k, Q) == True{} : Bool} = CL.pow_le_mul(k, k, hk1)
  +edk : {Nat.add(d, 1n) == k : Nat} =
    Equal.trans(Nat, Nat.add(d, 1n), Nat.add(1n, d), k,
      NatProof.NatPrf.add_comm(d, 1n), CL.one_add_pred(k, hk1))
  +hQ : {Nat.is_le(Nat.add(d, 1n), Q) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Q, k, Nat.add(d, 1n),
      Equal.sym(Nat, Nat.add(d, 1n), k, edk), hQk)
  +hdk : {Nat.is_le(d, k) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(d, Nat.add(d, 1n), k, edk,
      CB.CB.is_le_add_self_r(d, 1n))
  +hQd : {Nat.is_le(d, Q) == True{} : Bool} =
    NatProof.Nat.is_le_trans(d, k, Q, hdk, hQk)
  +eQk : {Nat.sub(Q, k) == E : Nat} =
    Equal.trans(Nat, Nat.sub(Q, k), Nat.sub(Nat.mul(k, k), Nat.mul(1n, k)), E,
      Equal.sym(Nat, Nat.sub(Nat.mul(k, k), Nat.mul(1n, k)),
        Nat.sub(Nat.mul(k, k), k),
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.mul(k, k), z), Nat.mul(1n, k), k,
          CB.CB.mul_one_l(k))),
      Equal.sym(Nat, Nat.mul(Nat.sub(k, 1n), k),
        Nat.sub(Nat.mul(k, k), Nat.mul(1n, k)), CL.mul_sub(k, 1n, k)))
  +eQd1 : {Nat.sub(Q, d) == Nat.add(1n, Nat.sub(Q, k)) : Nat} =
    Equal.trans(Nat, Nat.sub(Q, d),
      Nat.add(1n, Nat.sub(Q, Nat.add(d, 1n))),
      Nat.add(1n, Nat.sub(Q, k)),
      Equal.sym(Nat, Nat.add(1n, Nat.sub(Q, Nat.add(d, 1n))), Nat.sub(Q, d),
        CL.sub_succ_eq(Q, d, hQ)),
      Equal.cong(Nat, Nat, z => Nat.add(1n, Nat.sub(Q, z)),
        Nat.add(d, 1n), k, edk))
  +eQE : {Nat.sub(Q, d) == Nat.add(E, 1n) : Nat} =
    Equal.trans(Nat, Nat.sub(Q, d), Nat.add(1n, Nat.sub(Q, k)),
      Nat.add(E, 1n),
      eQd1,
      Equal.trans(Nat, Nat.add(1n, Nat.sub(Q, k)), Nat.add(1n, E),
        Nat.add(E, 1n),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.sub(Q, k), E, eQk),
        NatProof.NatPrf.add_comm(1n, E)))
  +hMe : {Nat.is_le(Nat.add(Nat.sub(Q, d), 1n), M) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(M, Nat.add(Nat.add(Nat.sub(Q, k), 1n), 1n),
      Nat.add(Nat.sub(Q, d), 1n),
      Equal.sym(Nat, Nat.add(Nat.sub(Q, d), 1n),
        Nat.add(Nat.add(Nat.sub(Q, k), 1n), 1n),
        Equal.cong(Nat, Nat, z => Nat.add(z, 1n), Nat.sub(Q, d),
          Nat.add(Nat.sub(Q, k), 1n),
          Equal.trans(Nat, Nat.sub(Q, d), Nat.add(E, 1n),
            Nat.add(Nat.sub(Q, k), 1n),
            eQE,
            Equal.cong(Nat, Nat, z => Nat.add(z, 1n), E, Nat.sub(Q, k),
              Equal.sym(Nat, Nat.sub(Q, k), E, eQk))))),
      hM)
  +hhead0 : {Nat.is_le(Nat.add(1n, Nat.sub(M, Nat.add(Nat.sub(Q, d), d))),
               Nat.sub(M, Nat.sub(Q, d))) == True{} : Bool} =
    CL.sub_pred_le(M, Nat.sub(Q, d), d, hd, hMe)
  +eQdd : {Nat.add(Nat.sub(Q, d), d) == Q : Nat} =
    CL.sub_add_k(Q, d, hQd)
  +hhead1 : {Nat.is_le(Nat.add(1n, Nat.sub(M, Q)), Nat.sub(M, Nat.sub(Q, d)))
             == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.sub(M, Nat.sub(Q, d)),
      Nat.add(1n, Nat.sub(M, Nat.add(Nat.sub(Q, d), d))),
      Nat.add(1n, Nat.sub(M, Q)),
      Equal.cong(Nat, Nat, z => Nat.add(1n, Nat.sub(M, z)),
        Nat.add(Nat.sub(Q, d), d), Q, eQdd),
      hhead0)
  +eSE : {Nat.sub(M, Nat.sub(Q, d)) == Nat.sub(Nat.sub(M, 1n), E) : Nat} =
    Equal.trans(Nat, Nat.sub(M, Nat.sub(Q, d)),
      Nat.sub(M, Nat.add(1n, E)), Nat.sub(Nat.sub(M, 1n), E),
      Equal.cong(Nat, Nat, z => Nat.sub(M, z), Nat.sub(Q, d),
        Nat.add(1n, E),
        Equal.trans(Nat, Nat.sub(Q, d), Nat.add(E, 1n), Nat.add(1n, E),
          eQE, NatProof.NatPrf.add_comm(E, 1n))),
      CL.sub_one_add(M, E))
  NatProof.Nat.is_le_eq_r(Nat.add(1n, Nat.sub(M, Q)),
    Nat.sub(M, Nat.sub(Q, d)), Nat.sub(Nat.sub(M, 1n), E), eSE, hhead1)

# The strict level shift: at the threshold the one-class sum from `M` gains one
# against the `k-1`-class sum from `M - 1`.
def CL.asum_shift_strict(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hM: {Nat.is_le(Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), 1n), M)
           == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n, CL.asum(k, M, 1n, Nat.add(M, 23n), Nat.mul(k, k))),
             CL.asum(k, Nat.sub(M, 1n), Nat.sub(k, 1n), Nat.add(M, 23n), k))
   == True{} : Bool}:
  +Q : Nat = Nat.mul(k, k)
  +d : Nat = Nat.sub(k, 1n)
  +F : Nat = Nat.add(M, 22n)
  +TAS : Nat = CL.asum(k, M, 1n, F, Nat.mul(Q, k))
  +TB2 : Nat = CL.asum(k, Nat.sub(M, 1n), d, F, Q)
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +hp : {Nat.is_le(1n, Q) == True{} : Bool} = CL.one_le_mul(k, k, hk1, hk1)
  +hp2 : {Nat.is_le(1n, Nat.mul(Q, k)) == True{} : Bool} =
    CL.one_le_mul(Q, k, hp, hk1)
  +hHead0 : {Nat.is_le(Nat.add(1n, Nat.sub(M, Q)),
               Nat.sub(Nat.sub(M, 1n), Nat.mul(d, k))) == True{} : Bool} =
    CL.sub_head_le(k, M, hk, hM)
  +hmul : {Nat.mul(1n, Q) == Q : Nat} = CB.CB.mul_one_l(Q)
  +eleft : {Nat.add(1n, Nat.sub(M, Nat.mul(1n, Q)))
            == Nat.add(1n, Nat.sub(M, Q)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(1n, Nat.sub(M, z)), Nat.mul(1n, Q), Q,
      hmul)
  +hHead : {Nat.is_le(Nat.add(1n, Nat.sub(M, Nat.mul(1n, Q))),
               Nat.sub(Nat.sub(M, 1n), Nat.mul(d, k))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.sub(Nat.sub(M, 1n), Nat.mul(d, k)),
      Nat.add(1n, Nat.sub(M, Q)),
      Nat.add(1n, Nat.sub(M, Nat.mul(1n, Q))),
      Equal.sym(Nat, Nat.add(1n, Nat.sub(M, Nat.mul(1n, Q))),
        Nat.add(1n, Nat.sub(M, Q)), eleft),
      hHead0)
  +hT0 : {Nat.is_le(CL.asum(k, M, 1n, F, Nat.mul(k, Q)), TB2)
          == True{} : Bool} =
    CL.asum_shift_sum(k, M, F, Q, hk1, hp)
  +eP : {Nat.mul(k, Q) == Nat.mul(Q, k) : Nat} =
    Equal.sym(Nat, Nat.mul(Q, k), Nat.mul(k, Q), KU.KU.mul_assoc(k, k, k))
  +hT : {Nat.is_le(TAS, TB2) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(TB2, CL.asum(k, M, 1n, F, Nat.mul(k, Q)), TAS,
      Equal.cong(Nat, Nat, z => CL.asum(k, M, 1n, F, z), Nat.mul(k, Q),
        Nat.mul(Q, k), eP),
      hT0)
  +eF : {Nat.add(M, 23n) == Nat.add(1n, F) : Nat} =
    NatProof.NatPrf.add_succ(M, 22n)
  +hAS : {Nat.add(1n, CL.asum(k, M, 1n, Nat.add(1n, F), Q))
          == Nat.add(Nat.add(1n, Nat.sub(M, Nat.mul(1n, Q))), TAS) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(1n, Nat.sub(M, Nat.mul(1n, Q))), TAS),
      Nat.add(1n, CL.asum(k, M, 1n, Nat.add(1n, F), Q)),
      NatProof.NatPrf.add_assoc(1n, Nat.sub(M, Nat.mul(1n, Q)), TAS))
  +hcomb : {Nat.is_le(Nat.add(Nat.add(1n, Nat.sub(M, Nat.mul(1n, Q))), TAS),
              Nat.add(Nat.sub(Nat.sub(M, 1n), Nat.mul(d, k)), TB2))
            == True{} : Bool} =
    CB.CB.is_le_add(Nat.add(1n, Nat.sub(M, Nat.mul(1n, Q))),
      Nat.sub(Nat.sub(M, 1n), Nat.mul(d, k)), TAS, TB2, hHead, hT)
  +hB : {CL.asum(k, Nat.sub(M, 1n), d, Nat.add(1n, F), k)
         == Nat.add(Nat.sub(Nat.sub(M, 1n), Nat.mul(d, k)), TB2) : Nat} =
    {==}
  +hstep1 : {Nat.add(1n, CL.asum(k, M, 1n, Nat.add(M, 23n), Q))
              == Nat.add(1n, CL.asum(k, M, 1n, Nat.add(1n, F), Q)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(1n, CL.asum(k, M, 1n, z, Q)),
      Nat.add(M, 23n), Nat.add(1n, F), eF)
  +eA2 : {Nat.add(1n, CL.asum(k, M, 1n, Nat.add(M, 23n), Q))
          == Nat.add(Nat.add(1n, Nat.sub(M, Nat.mul(1n, Q))), TAS) : Nat} =
    Equal.trans(Nat, Nat.add(1n, CL.asum(k, M, 1n, Nat.add(M, 23n), Q)),
      Nat.add(1n, CL.asum(k, M, 1n, Nat.add(1n, F), Q)),
      Nat.add(Nat.add(1n, Nat.sub(M, Nat.mul(1n, Q))), TAS), hstep1, hAS)
  +h1 : {Nat.is_le(Nat.add(1n, CL.asum(k, M, 1n, Nat.add(M, 23n), Q)),
                    Nat.add(Nat.add(1n, Nat.sub(M, Nat.mul(1n, Q))), TAS))
          == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(
      Nat.add(1n, CL.asum(k, M, 1n, Nat.add(M, 23n), Q)),
      Nat.add(1n, CL.asum(k, M, 1n, Nat.add(M, 23n), Q)),
      Nat.add(Nat.add(1n, Nat.sub(M, Nat.mul(1n, Q))), TAS), eA2,
      NatProof.Nat.is_le_refl(
        Nat.add(1n, CL.asum(k, M, 1n, Nat.add(M, 23n), Q))))
  +h2 : {Nat.is_le(Nat.add(1n, CL.asum(k, M, 1n, Nat.add(M, 23n), Q)),
                   Nat.add(Nat.sub(Nat.sub(M, 1n), Nat.mul(d, k)), TB2))
          == True{} : Bool} =
    NatProof.Nat.is_le_trans(
      Nat.add(1n, CL.asum(k, M, 1n, Nat.add(M, 23n), Q)),
      Nat.add(Nat.add(1n, Nat.sub(M, Nat.mul(1n, Q))), TAS),
      Nat.add(Nat.sub(Nat.sub(M, 1n), Nat.mul(d, k)), TB2), h1, hcomb)
  +eBC : {Nat.add(Nat.sub(Nat.sub(M, 1n), Nat.mul(d, k)), TB2)
          == CL.asum(k, Nat.sub(M, 1n), d, Nat.add(M, 23n), k) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.sub(Nat.sub(M, 1n), Nat.mul(d, k)), TB2),
      CL.asum(k, Nat.sub(M, 1n), d, Nat.add(1n, F), k),
      CL.asum(k, Nat.sub(M, 1n), d, Nat.add(M, 23n), k),
      Equal.sym(Nat, CL.asum(k, Nat.sub(M, 1n), d, Nat.add(1n, F), k),
        Nat.add(Nat.sub(Nat.sub(M, 1n), Nat.mul(d, k)), TB2), hB),
      Equal.cong(Nat, Nat, z => CL.asum(k, Nat.sub(M, 1n), d, z, k),
        Nat.add(1n, F), Nat.add(M, 23n), Equal.sym(Nat, Nat.add(M, 23n),
          Nat.add(1n, F), eF)))
  NatProof.Nat.is_le_eq_r(
    Nat.add(1n, CL.asum(k, M, 1n, Nat.add(M, 23n), Q)),
    Nat.add(Nat.sub(Nat.sub(M, 1n), Nat.mul(d, k)), TB2),
    CL.asum(k, Nat.sub(M, 1n), d, Nat.add(M, 23n), k), eBC, h2)

# The tail of the sharp inside-guess comparison: from the shifted linear bound
# the `+1` carried by the class count cancels against the subtraction.
def CL.mx_sharp_tail(+M: Nat, +AM: Nat, +B2: Nat, +t: Nat, +d: Nat,
    +ht: {Nat.add(t, 1n) == M : Nat},
    +hdY: {Nat.is_le(d, Nat.add(Nat.mul(2n, t), B2)) == True{} : Bool},
    +G: {Nat.is_le(Nat.add(Nat.add(Nat.mul(2n, M), Nat.add(AM, 1n)), d),
                   Nat.add(Nat.add(M, Nat.add(Nat.mul(2n, t), B2)), 1n))
         == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(2n, M), AM),
             Nat.add(M, Nat.sub(Nat.add(Nat.mul(2n, t), B2), d)))
   == True{} : Bool}:
  +Y : Nat = Nat.add(Nat.mul(2n, t), B2)
  +e1 : {Nat.add(Nat.add(Nat.mul(2n, M), Nat.add(AM, 1n)), d)
         == Nat.add(Nat.add(Nat.add(Nat.mul(2n, M), AM), 1n), d) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, d),
      Nat.add(Nat.mul(2n, M), Nat.add(AM, 1n)),
      Nat.add(Nat.add(Nat.mul(2n, M), AM), 1n),
      Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(2n, M), AM), 1n),
        Nat.add(Nat.mul(2n, M), Nat.add(AM, 1n)),
        NatProof.NatPrf.add_assoc(Nat.mul(2n, M), AM, 1n)))
  +e2 : {Nat.add(Nat.add(Nat.add(Nat.mul(2n, M), AM), 1n), d)
         == Nat.add(Nat.add(Nat.add(Nat.mul(2n, M), AM), d), 1n) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(Nat.add(Nat.mul(2n, M), AM), 1n), d),
      Nat.add(Nat.add(Nat.mul(2n, M), AM), Nat.add(1n, d)),
      Nat.add(Nat.add(Nat.add(Nat.mul(2n, M), AM), d), 1n),
      NatProof.NatPrf.add_assoc(Nat.add(Nat.mul(2n, M), AM), 1n, d),
      Equal.trans(Nat,
        Nat.add(Nat.add(Nat.mul(2n, M), AM), Nat.add(1n, d)),
        Nat.add(Nat.add(Nat.mul(2n, M), AM), Nat.add(d, 1n)),
        Nat.add(Nat.add(Nat.add(Nat.mul(2n, M), AM), d), 1n),
        Equal.cong(Nat, Nat,
          z => Nat.add(Nat.add(Nat.mul(2n, M), AM), z), Nat.add(1n, d),
          Nat.add(d, 1n), NatProof.NatPrf.add_comm(1n, d)),
        Equal.sym(Nat, Nat.add(Nat.add(Nat.add(Nat.mul(2n, M), AM), d), 1n),
          Nat.add(Nat.add(Nat.mul(2n, M), AM), Nat.add(d, 1n)),
          NatProof.NatPrf.add_assoc(Nat.add(Nat.mul(2n, M), AM), d, 1n))))
  +G1 : {Nat.is_le(Nat.add(Nat.add(Nat.add(Nat.mul(2n, M), AM), 1n), d),
                 Nat.add(Nat.add(M, Y), 1n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(Nat.add(M, Y), 1n),
      Nat.add(Nat.add(Nat.mul(2n, M), Nat.add(AM, 1n)), d),
      Nat.add(Nat.add(Nat.add(Nat.mul(2n, M), AM), 1n), d), e1, G)
  +G2 : {Nat.is_le(Nat.add(Nat.add(Nat.add(Nat.mul(2n, M), AM), d), 1n),
                 Nat.add(Nat.add(M, Y), 1n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(Nat.add(M, Y), 1n),
      Nat.add(Nat.add(Nat.add(Nat.mul(2n, M), AM), 1n), d),
      Nat.add(Nat.add(Nat.add(Nat.mul(2n, M), AM), d), 1n), e2, G1)
  +X : Nat = Nat.add(Nat.add(Nat.mul(2n, M), AM), d)
  +G2a : {Nat.is_le(Nat.add(1n, X), Nat.add(1n, Nat.add(M, Y))) == True{} : Bool} =
    NatProof.Nat.is_le_succ_inv(X, Nat.add(M, Y),
      NatProof.Nat.is_le_eq_r(Nat.add(1n, X), Nat.add(Nat.add(M, Y), 1n),
        Nat.add(1n, Nat.add(M, Y)),
        NatProof.NatPrf.add_comm(Nat.add(M, Y), 1n),
        NatProof.Nat.is_le_eq_l(Nat.add(Nat.add(M, Y), 1n),
          Nat.add(X, 1n), Nat.add(1n, X),
          NatProof.NatPrf.add_comm(X, 1n), G2)))
  +G3 : {Nat.is_le(Nat.add(Nat.add(Nat.mul(2n, M), AM), d),
                  Nat.add(M, Y)) == True{} : Bool} = G2a
  +G4 : {Nat.is_le(Nat.add(d, Nat.add(Nat.mul(2n, M), AM)),
                  Nat.add(M, Y)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(M, Y),
      Nat.add(Nat.add(Nat.mul(2n, M), AM), d),
      Nat.add(d, Nat.add(Nat.mul(2n, M), AM)),
      NatProof.NatPrf.add_comm(Nat.add(Nat.mul(2n, M), AM), d), G3)
  +G5 : {Nat.is_le(Nat.add(Nat.mul(2n, M), AM), Nat.sub(Nat.add(M, Y), d))
         == True{} : Bool} =
    CL.le_sub_of_add_le(d, Nat.add(Nat.mul(2n, M), AM), Nat.add(M, Y), G4)
  +eS : {Nat.add(M, Nat.sub(Y, d)) == Nat.sub(Nat.add(M, Y), d) : Nat} =
    CL.add_sub_swap(Y, d, M, hdY)
  NatProof.Nat.is_le_eq_r(Nat.add(Nat.mul(2n, M), AM),
    Nat.sub(Nat.add(M, Y), d), Nat.add(M, Nat.sub(Y, d)),
    Equal.sym(Nat, Nat.add(M, Nat.sub(Y, d)), Nat.sub(Nat.add(M, Y), d), eS),
    G5)

# The inside-guess branch pays for every candidate at the threshold: the strict
# level shift gains the unit the weak table fact loses.
def CL.ixlb_mx_s(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hthr: {Nat.is_le(Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), 1n), M)
              == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(2n, M), CL.A(k, M)),
     Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(k, 1n))))
   == True{} : Bool}:
  +xs : +List<Nat> = CL.vals(k, M)
  +t : Nat = Nat.sub(M, 1n)
  +d : Nat = Nat.sub(k, 1n)
  +B2 : Nat = CL.asum(k, t, d, Nat.add(t, 24n), k)
  +Y : Nat = Nat.add(Nat.mul(2n, t), B2)
  +F : Nat = Nat.add(t, 24n)
  +AS : Nat = CL.asum(k, M, 1n, Nat.add(M, 23n), Nat.mul(k, k))
  +AM : Nat = CL.A(k, M)
  +hM2 : {Nat.is_le(2n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(2n, k, M, hk, hkM)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +h1t : {Nat.is_le(1n, t) == True{} : Bool} = CL.one_le_pred(M, hM2)
  +htm : {Nat.add(t, 1n) == M : Nat} =
    Equal.trans(Nat, Nat.add(t, 1n), Nat.add(1n, t), M,
      NatProof.NatPrf.add_comm(t, 1n), CT.CT.nat_add_sub_of_le(M, 1n, hM1))
  +hlt : {Nat.is_lt(t, M) == True{} : Bool} = CL.pred_lt(M, hM1)
  +eJ : {Nat.add(1n, Nat.sub(k, 2n)) == d : Nat} = CL.add_one_sub_two(k, hk)
  +hsm0 : {Nat.is_le(
             Nat.sub(Nat.add(Nat.mul(2n, t),
               CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
               Nat.add(1n, Nat.sub(k, 2n))),
             CL.sm(xs, t, Nat.add(1n, Nat.sub(k, 2n)), 0n)) == True{} : Bool} =
    CL.sm_lb(k, xs, M, F, t, t, 0n, Nat.sub(k, 2n), htab, hlt,
      Equal.sym(Nat, Nat.add(t, 0n), t, NatProof.NatPrf.add_zero(t)),
      NatProof.Nat.is_le_refl(F), hk)
  +eA1 : {CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k) == B2 : Nat} =
    Equal.cong(Nat, Nat, z => CL.asum(k, t, z, F, k),
      Nat.add(1n, Nat.sub(k, 2n)), d, eJ)
  +eL1 : {Nat.add(Nat.mul(2n, t),
             CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k))
          == Y : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, t), z),
      CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k), B2, eA1)
  +eL : {Nat.sub(Nat.add(Nat.mul(2n, t),
             CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
             Nat.add(1n, Nat.sub(k, 2n)))
         == Nat.sub(Y, d) : Nat} =
    Equal.trans(Nat,
      Nat.sub(Nat.add(Nat.mul(2n, t),
        CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
        Nat.add(1n, Nat.sub(k, 2n))),
      Nat.sub(Y, Nat.add(1n, Nat.sub(k, 2n))), Nat.sub(Y, d),
      Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(1n, Nat.sub(k, 2n))),
        Nat.add(Nat.mul(2n, t),
          CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k)), Y, eL1),
      Equal.cong(Nat, Nat, z => Nat.sub(Y, z),
        Nat.add(1n, Nat.sub(k, 2n)), d, eJ))
  +eR : {CL.sm(xs, t, Nat.add(1n, Nat.sub(k, 2n)), 0n)
         == CL.sm(xs, t, d, 0n) : Nat} =
    Equal.cong(Nat, Nat, z => CL.sm(xs, t, z, 0n),
      Nat.add(1n, Nat.sub(k, 2n)), d, eJ)
  +hsm1 : {Nat.is_le(Nat.sub(Y, d),
              CL.sm(xs, t, Nat.add(1n, Nat.sub(k, 2n)), 0n))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(CL.sm(xs, t, Nat.add(1n, Nat.sub(k, 2n)), 0n),
      Nat.sub(Nat.add(Nat.mul(2n, t),
        CL.asum(k, t, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
        Nat.add(1n, Nat.sub(k, 2n))), Nat.sub(Y, d), eL, hsm0)
  +hsm2 : {Nat.is_le(Nat.sub(Y, d), CL.sm(xs, t, d, 0n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(Y, d),
      CL.sm(xs, t, Nat.add(1n, Nat.sub(k, 2n)), 0n),
      CL.sm(xs, t, d, 0n), eR, hsm1)
  +hsm : {Nat.is_le(Nat.sub(Y, d), CL.mx(xs, t, d)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(Y, d), CL.sm(xs, t, d, 0n),
      CL.mx(xs, t, d),
      Equal.sym(Nat, CL.mx(xs, t, d), CL.sm(xs, t, d, 0n),
        CL.mx_sm(xs, t, d, h1t)), hsm2)
  +hst0 : {Nat.is_le(Nat.add(1n, CL.asum(k, M, 1n, Nat.add(M, 23n),
                    Nat.mul(k, k))),
              CL.asum(k, Nat.sub(M, 1n), d, Nat.add(M, 23n), k))
            == True{} : Bool} =
    CL.asum_shift_strict(k, M, hk, hthr)
  +eF : {Nat.add(M, 23n) == F : Nat} =
    Equal.trans(Nat, Nat.add(M, 23n), Nat.sub(Nat.add(M, 24n), 1n), F,
      Equal.sym(Nat, Nat.sub(Nat.add(M, 24n), 1n), Nat.add(M, 23n),
        Equal.trans(Nat, Nat.sub(Nat.add(M, 24n), 1n),
          Nat.sub(Nat.add(1n, Nat.add(M, 23n)), 1n), Nat.add(M, 23n),
          Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Nat.add(M, 24n),
            Nat.add(1n, Nat.add(M, 23n)), NatProof.NatPrf.add_succ(M, 23n)),
          CL.sub_zero_r(Nat.add(M, 23n)))),
      Equal.sym(Nat, Nat.add(Nat.sub(M, 1n), 24n),
        Nat.sub(Nat.add(M, 24n), 1n), CL.sub_one_add_r(M, 24n, hM1)))
  +hst : {Nat.is_le(Nat.add(1n, AS), B2) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(1n, AS),
      CL.asum(k, Nat.sub(M, 1n), d, Nat.add(M, 23n), k), B2,
      Equal.cong(Nat, Nat, z => CL.asum(k, Nat.sub(M, 1n), d, z, k),
        Nat.add(M, 23n), F, eF), hst0)
  +h1 : {Nat.add(Nat.add(AM, k), 1n)
         == Nat.add(Nat.add(Nat.add(Nat.sub(M, k), AS), k), 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, k), 1n), AM,
      Nat.add(Nat.sub(M, k), AS), CL.A_split(k, M))
  +h2 : {Nat.add(Nat.add(Nat.add(Nat.sub(M, k), AS), k), 1n)
         == Nat.add(Nat.add(Nat.sub(M, k), Nat.add(AS, k)), 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
      Nat.add(Nat.add(Nat.sub(M, k), AS), k),
      Nat.add(Nat.sub(M, k), Nat.add(AS, k)),
      NatProof.NatPrf.add_assoc(Nat.sub(M, k), AS, k))
  +h3 : {Nat.add(Nat.add(Nat.sub(M, k), Nat.add(AS, k)), 1n)
         == Nat.add(Nat.add(Nat.sub(M, k), Nat.add(k, AS)), 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Nat.sub(M, k), z), 1n),
      Nat.add(AS, k), Nat.add(k, AS), NatProof.NatPrf.add_comm(AS, k))
  +h4 : {Nat.add(Nat.add(Nat.sub(M, k), Nat.add(k, AS)), 1n)
         == Nat.add(Nat.add(Nat.add(Nat.sub(M, k), k), AS), 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
      Nat.add(Nat.sub(M, k), Nat.add(k, AS)),
      Nat.add(Nat.add(Nat.sub(M, k), k), AS),
      Equal.sym(Nat, Nat.add(Nat.add(Nat.sub(M, k), k), AS),
        Nat.add(Nat.sub(M, k), Nat.add(k, AS)),
        NatProof.NatPrf.add_assoc(Nat.sub(M, k), k, AS)))
  +h5 : {Nat.add(Nat.add(Nat.add(Nat.sub(M, k), k), AS), 1n)
         == Nat.add(Nat.add(M, AS), 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
      Nat.add(Nat.add(Nat.sub(M, k), k), AS), Nat.add(M, AS),
      Equal.cong(Nat, Nat, z => Nat.add(z, AS),
        Nat.add(Nat.sub(M, k), k), M, CL.sub_add_k(M, k, hkM)))
  +h6 : {Nat.add(Nat.add(M, AS), 1n) == Nat.add(M, Nat.add(AS, 1n)) : Nat} =
    NatProof.NatPrf.add_assoc(M, AS, 1n)
  +hacc : {Nat.add(Nat.add(AM, k), 1n) == Nat.add(M, Nat.add(AS, 1n)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(AM, k), 1n),
      Nat.add(Nat.add(Nat.add(Nat.sub(M, k), AS), k), 1n),
      Nat.add(M, Nat.add(AS, 1n)), h1,
      Equal.trans(Nat, Nat.add(Nat.add(Nat.add(Nat.sub(M, k), AS), k), 1n),
        Nat.add(Nat.add(Nat.sub(M, k), Nat.add(AS, k)), 1n),
        Nat.add(M, Nat.add(AS, 1n)), h2,
        Equal.trans(Nat,
          Nat.add(Nat.add(Nat.sub(M, k), Nat.add(AS, k)), 1n),
          Nat.add(Nat.add(Nat.sub(M, k), Nat.add(k, AS)), 1n),
          Nat.add(M, Nat.add(AS, 1n)), h3,
          Equal.trans(Nat,
            Nat.add(Nat.add(Nat.sub(M, k), Nat.add(k, AS)), 1n),
            Nat.add(Nat.add(Nat.add(Nat.sub(M, k), k), AS), 1n),
            Nat.add(M, Nat.add(AS, 1n)), h4,
            Equal.trans(Nat,
              Nat.add(Nat.add(Nat.add(Nat.sub(M, k), k), AS), 1n),
              Nat.add(Nat.add(M, AS), 1n),
              Nat.add(M, Nat.add(AS, 1n)), h5, h6)))))
  +hle : {Nat.is_le(Nat.add(M, Nat.add(AS, 1n)), Nat.add(M, B2))
          == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.add(AS, 1n), B2, M,
      NatProof.Nat.is_le_eq_l(B2, Nat.add(1n, AS), Nat.add(AS, 1n),
        NatProof.NatPrf.add_comm(1n, AS), hst))
  +hAstr : {Nat.is_le(Nat.add(Nat.add(AM, k), 1n), Nat.add(M, B2))
            == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(M, B2), Nat.add(M, Nat.add(AS, 1n)),
      Nat.add(Nat.add(AM, k), 1n), Equal.sym(Nat, Nat.add(Nat.add(AM, k), 1n),
        Nat.add(M, Nat.add(AS, 1n)), hacc), hle)
  +hAs : {Nat.is_le(Nat.add(Nat.add(AM, 1n), k), Nat.add(M, B2))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(M, B2), Nat.add(Nat.add(AM, k), 1n),
      Nat.add(Nat.add(AM, 1n), k),
      Equal.sym(Nat, Nat.add(Nat.add(AM, 1n), k),
        Nat.add(Nat.add(AM, k), 1n),
        Equal.trans(Nat, Nat.add(Nat.add(AM, 1n), k),
          Nat.add(AM, Nat.add(1n, k)), Nat.add(Nat.add(AM, k), 1n),
          NatProof.NatPrf.add_assoc(AM, 1n, k),
          Equal.trans(Nat, Nat.add(AM, Nat.add(1n, k)),
            Nat.add(AM, Nat.add(k, 1n)), Nat.add(Nat.add(AM, k), 1n),
            Equal.cong(Nat, Nat, z => Nat.add(AM, z), Nat.add(1n, k),
              Nat.add(k, 1n), NatProof.NatPrf.add_comm(1n, k)),
            Equal.sym(Nat, Nat.add(Nat.add(AM, k), 1n),
              Nat.add(AM, Nat.add(k, 1n)),
              NatProof.NatPrf.add_assoc(AM, k, 1n))))),
      hAstr)
  +G : {Nat.is_le(Nat.add(Nat.add(Nat.mul(2n, M), Nat.add(AM, 1n)), d),
                Nat.add(Nat.add(M, Y), 1n)) == True{} : Bool} =
    CL.mx_arith(k, M, Nat.add(AM, 1n), B2, t, hk1, hAs, htm)
  +hdt : {Nat.is_le(d, t) == True{} : Bool} =
    CL.sub_le_a(k, M, 1n, hkM)
  +h1 : {Nat.is_le(t, Nat.mul(2n, t)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(t, Nat.add(t, t), Nat.mul(2n, t),
      Equal.sym(Nat, Nat.mul(2n, t), Nat.add(t, t), CL.mul2(t)),
      NatProof.Nat.is_le_add_self_l(t, t))
  +h2 : {Nat.is_le(Nat.mul(2n, t), Nat.add(Nat.mul(2n, t), B2))
          == True{} : Bool} =
    CB.CB.is_le_add_self_r(Nat.mul(2n, t), B2)
  +htY : {Nat.is_le(t, Nat.add(Nat.mul(2n, t), B2)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(t, Nat.mul(2n, t), Nat.add(Nat.mul(2n, t), B2),
      h1, h2)
  +hdY : {Nat.is_le(d, Nat.add(Nat.mul(2n, t), B2)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(d, t, Nat.add(Nat.mul(2n, t), B2), hdt, htY)
  +htail : {Nat.is_le(Nat.add(Nat.mul(2n, M), AM),
                       Nat.add(M, Nat.sub(Y, d))) == True{} : Bool} =
    CL.mx_sharp_tail(M, AM, B2, t, d, htm, hdY, G)
  +hb2 : {Nat.is_le(Nat.add(M, Nat.sub(Y, d)), Nat.add(M, CL.mx(xs, t, d)))
          == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.sub(Y, d), CL.mx(xs, t, d), M, hsm)
  NatProof.Nat.is_le_trans(Nat.add(Nat.mul(2n, M), AM),
    Nat.add(M, Nat.sub(Y, d)), Nat.add(M, CL.mx(xs, t, d)), htail, hb2)

def CL.term_arith_s(+k: Nat, +M: Nat, +Ap: Nat, +Bq: Nat, +AM: Nat,
    +S1: Nat, +S2: Nat,
    +hA: {Nat.is_le(Nat.add(AM, k), Nat.add(M, Nat.add(Ap, Bq))) == True{} : Bool},
    +hS: {Nat.is_le(Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)),
                    Nat.add(Nat.add(S1, S2), k)) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(2n, M), AM),
             Nat.add(M, Nat.add(S1, S2))) == True{} : Bool}:
  +X : Nat = Nat.add(M, Nat.add(Ap, Bq))
  +hkX : {Nat.is_le(k, X) == True{} : Bool} =
    NatProof.Nat.is_le_trans(k, M, X, hkM, CB.CB.is_le_add_self_r(M, Nat.add(Ap, Bq)))
  +hA2 : {Nat.is_le(Nat.add(k, AM), X) == True{} : Bool} =
    CL.le_l(Nat.add(AM, k), Nat.add(k, AM), X,
      NatProof.NatPrf.add_comm(AM, k), hA)
  +h1 : {Nat.is_le(AM, Nat.sub(X, k)) == True{} : Bool} =
    CL.le_sub_of_add_le(k, AM, X, hA2)
  +h2 : {Nat.is_le(Nat.add(Nat.mul(2n, M), AM),
                   Nat.add(Nat.mul(2n, M), Nat.sub(X, k))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(AM, Nat.sub(X, k), Nat.mul(2n, M), h1)
  +h3 : {Nat.add(Nat.mul(2n, M), Nat.sub(X, k))
         == Nat.sub(Nat.add(Nat.mul(2n, M), X), k) : Nat} =
    CL.add_sub_swap(X, k, Nat.mul(2n, M), hkX)
  +h4 : {Nat.is_le(Nat.add(Nat.mul(2n, M), AM),
                   Nat.sub(Nat.add(Nat.mul(2n, M), X), k)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(Nat.mul(2n, M), AM),
      Nat.add(Nat.mul(2n, M), Nat.sub(X, k)),
      Nat.sub(Nat.add(Nat.mul(2n, M), X), k), h3, h2)
  +Y : Nat = Nat.add(Ap, Bq)
  +W : Nat = Nat.add(Nat.add(Nat.mul(2n, M), Y), M)
  +eA : {Nat.add(Nat.mul(2n, M), X)
         == Nat.add(Nat.add(Nat.mul(2n, M), M), Y) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(2n, M), M), Y),
      Nat.add(Nat.mul(2n, M), X),
      NatProof.NatPrf.add_assoc(Nat.mul(2n, M), M, Y))
  +eB : {Nat.add(Nat.add(Nat.mul(2n, M), M), Y)
         == Nat.add(Nat.add(M, Nat.mul(2n, M)), Y) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(M, Nat.mul(2n, M)), Y),
      Nat.add(Nat.add(Nat.mul(2n, M), M), Y),
      Equal.cong(Nat, Nat, z => Nat.add(z, Y), Nat.add(M, Nat.mul(2n, M)),
        Nat.add(Nat.mul(2n, M), M),
        NatProof.NatPrf.add_comm(M, Nat.mul(2n, M))))
  +eC : {Nat.add(Nat.add(M, Nat.mul(2n, M)), Y)
         == Nat.add(M, Nat.add(Nat.mul(2n, M), Y)) : Nat} =
    NatProof.NatPrf.add_assoc(M, Nat.mul(2n, M), Y)
  +eD : {Nat.add(M, Nat.add(Nat.mul(2n, M), Y)) == W : Nat} =
    NatProof.NatPrf.add_comm(M, Nat.add(Nat.mul(2n, M), Y))
  +eXW : {Nat.add(Nat.mul(2n, M), X) == W : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(2n, M), X),
      Nat.add(Nat.add(Nat.mul(2n, M), M), Y),
      W, eA,
      Equal.trans(Nat, Nat.add(Nat.add(Nat.mul(2n, M), M), Y),
        Nat.add(Nat.add(M, Nat.mul(2n, M)), Y), W, eB,
        Equal.trans(Nat, Nat.add(Nat.add(M, Nat.mul(2n, M)), Y),
          Nat.add(M, Nat.add(Nat.mul(2n, M), Y)), W, eC, eD)))
  +hW : {Nat.is_le(W, Nat.add(Nat.add(Nat.add(S1, S2), k), M)) == True{} : Bool} =
    NatProof.Nat.is_le_add_r(Nat.add(Nat.mul(2n, M), Y),
      Nat.add(Nat.add(S1, S2), k), M, hS)
  +h5 : {Nat.is_le(Nat.add(Nat.mul(2n, M), X),
                   Nat.add(Nat.add(Nat.add(S1, S2), k), M)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(Nat.add(Nat.add(S1, S2), k), M),
      W, Nat.add(Nat.mul(2n, M), X),
      Equal.sym(Nat, Nat.add(Nat.mul(2n, M), X), W, eXW), hW)
  +h6 : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), X), k),
                   Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), k), M), k))
         == True{} : Bool} =
    CL.sub_le_a(Nat.add(Nat.mul(2n, M), X),
      Nat.add(Nat.add(Nat.add(S1, S2), k), M), k, h5)
  +e7a : {Nat.add(Nat.add(Nat.add(S1, S2), k), M)
          == Nat.add(Nat.add(S1, S2), Nat.add(k, M)) : Nat} =
    NatProof.NatPrf.add_assoc(Nat.add(S1, S2), k, M)
  +e7b : {Nat.add(Nat.add(S1, S2), Nat.add(k, M))
          == Nat.add(Nat.add(S1, S2), Nat.add(M, k)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(S1, S2), z), Nat.add(k, M),
      Nat.add(M, k), NatProof.NatPrf.add_comm(k, M))
  +e7c : {Nat.add(Nat.add(S1, S2), Nat.add(M, k))
          == Nat.add(Nat.add(Nat.add(S1, S2), M), k) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(Nat.add(S1, S2), M), k),
      Nat.add(Nat.add(S1, S2), Nat.add(M, k)),
      NatProof.NatPrf.add_assoc(Nat.add(S1, S2), M, k))
  +e7 : {Nat.add(Nat.add(Nat.add(S1, S2), k), M)
         == Nat.add(Nat.add(Nat.add(S1, S2), M), k) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(Nat.add(S1, S2), k), M),
      Nat.add(Nat.add(S1, S2), Nat.add(k, M)),
      Nat.add(Nat.add(Nat.add(S1, S2), M), k), e7a,
      Equal.trans(Nat, Nat.add(Nat.add(S1, S2), Nat.add(k, M)),
        Nat.add(Nat.add(S1, S2), Nat.add(M, k)),
        Nat.add(Nat.add(Nat.add(S1, S2), M), k), e7b, e7c))
  +e8a : {Nat.add(Nat.add(Nat.add(S1, S2), M), k)
          == Nat.add(k, Nat.add(Nat.add(S1, S2), M)) : Nat} =
    NatProof.NatPrf.add_comm(Nat.add(Nat.add(S1, S2), M), k)
  +e8 : {Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), M), k), k)
         == Nat.add(Nat.add(S1, S2), M) : Nat} =
    Equal.trans(Nat, Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), M), k), k),
      Nat.sub(Nat.add(k, Nat.add(Nat.add(S1, S2), M)), k),
      Nat.add(Nat.add(S1, S2), M),
      Equal.cong(Nat, Nat, z => Nat.sub(z, k),
        Nat.add(Nat.add(Nat.add(S1, S2), M), k),
        Nat.add(k, Nat.add(Nat.add(S1, S2), M)), e8a),
      CL.sub_add_self(k, Nat.add(Nat.add(S1, S2), M)))
  +e9 : {Nat.add(Nat.add(S1, S2), M) == Nat.add(M, Nat.add(S1, S2)) : Nat} =
    NatProof.NatPrf.add_comm(Nat.add(S1, S2), M)
  +h7 : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), X), k),
                   Nat.add(M, Nat.add(S1, S2))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(Nat.add(Nat.mul(2n, M), X), k),
      Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), k), M), k),
      Nat.add(M, Nat.add(S1, S2)),
      Equal.trans(Nat,
        Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), k), M), k),
        Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), M), k), k),
        Nat.add(M, Nat.add(S1, S2)),
        Equal.cong(Nat, Nat, z => Nat.sub(z, k),
          Nat.add(Nat.add(Nat.add(S1, S2), k), M),
          Nat.add(Nat.add(Nat.add(S1, S2), M), k), e7),
        Equal.trans(Nat,
          Nat.sub(Nat.add(Nat.add(Nat.add(S1, S2), M), k), k),
          Nat.add(Nat.add(S1, S2), M), Nat.add(M, Nat.add(S1, S2)),
          e8, e9)),
      h6)
  NatProof.Nat.is_le_trans(Nat.add(Nat.mul(2n, M), AM),
    Nat.sub(Nat.add(Nat.mul(2n, M), X), k), Nat.add(M, Nat.add(S1, S2)),
    h4, h7)

def CL.ixlb_term_s(+k: Nat, +M: Nat, +p: Nat, +q: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hp1: {Nat.is_le(1n, p) == True{} : Bool},
    +hq1: {Nat.is_le(1n, q) == True{} : Bool},
    +hpM: {Nat.is_lt(p, M) == True{} : Bool},
    +hqM: {Nat.is_lt(q, M) == True{} : Bool},
    +hM: {M == Nat.add(p, q) : Nat},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(2n, M), CL.A(k, M)),
     Nat.add(M, Nat.add(CL.ix(p, CL.vals(k, M)),
       CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n))))) == True{} : Bool}:
  +xs : +List<Nat> = CL.vals(k, M)
  +Ap : Nat = CL.A(k, p)
  +Bq : Nat = CL.asum(k, q, Nat.sub(k, 1n), Nat.add(q, 24n), k)
  +P2 : Nat = Nat.add(Nat.mul(2n, p), Ap)
  +Q2 : Nat = Nat.add(Nat.mul(2n, q), Bq)
  +S1 : Nat = Nat.sub(P2, 1n)
  +S2 : Nat = Nat.sub(Q2, Nat.sub(k, 1n))
  +F : Nat = Nat.add(q, 24n)
  +eJ : {Nat.add(1n, Nat.sub(k, 2n)) == Nat.sub(k, 1n) : Nat} =
    CL.add_one_sub_two(k, hk)
  +hsm0 : {Nat.is_le(
             Nat.sub(Nat.add(Nat.mul(2n, q),
               CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
               Nat.add(1n, Nat.sub(k, 2n))),
             CL.sm(xs, q, Nat.add(1n, Nat.sub(k, 2n)), 0n)) == True{} : Bool} =
    CL.sm_lb(k, xs, M, F, q, q, 0n, Nat.sub(k, 2n), htab, hqM,
      Equal.sym(Nat, Nat.add(q, 0n), q, NatProof.NatPrf.add_zero(q)),
      NatProof.Nat.is_le_refl(F), hk)
  +eA1 : {CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k)
          == Bq : Nat} =
    Equal.cong(Nat, Nat, z => CL.asum(k, q, z, F, k),
      Nat.add(1n, Nat.sub(k, 2n)), Nat.sub(k, 1n), eJ)
  +eL1 : {Nat.add(Nat.mul(2n, q),
             CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k))
          == Nat.add(Nat.mul(2n, q), Bq) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, q), z),
      CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k), Bq, eA1)
  +eL : {Nat.sub(Nat.add(Nat.mul(2n, q),
             CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
             Nat.add(1n, Nat.sub(k, 2n)))
         == S2 : Nat} =
    Equal.trans(Nat,
      Nat.sub(Nat.add(Nat.mul(2n, q),
        CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
        Nat.add(1n, Nat.sub(k, 2n))),
      Nat.sub(Nat.add(Nat.mul(2n, q), Bq), Nat.add(1n, Nat.sub(k, 2n))),
      S2,
      Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(1n, Nat.sub(k, 2n))),
        Nat.add(Nat.mul(2n, q),
          CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
        Nat.add(Nat.mul(2n, q), Bq), eL1),
      Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Nat.mul(2n, q), Bq), z),
        Nat.add(1n, Nat.sub(k, 2n)), Nat.sub(k, 1n), eJ))
  +eR : {CL.sm(xs, q, Nat.add(1n, Nat.sub(k, 2n)), 0n)
         == CL.sm(xs, q, Nat.sub(k, 1n), 0n) : Nat} =
    Equal.cong(Nat, Nat, z => CL.sm(xs, q, z, 0n),
      Nat.add(1n, Nat.sub(k, 2n)), Nat.sub(k, 1n), eJ)
  +hsm1 : {Nat.is_le(S2, CL.sm(xs, q, Nat.add(1n, Nat.sub(k, 2n)), 0n))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(CL.sm(xs, q, Nat.add(1n, Nat.sub(k, 2n)), 0n),
      Nat.sub(Nat.add(Nat.mul(2n, q),
        CL.asum(k, q, Nat.add(1n, Nat.sub(k, 2n)), F, k)),
        Nat.add(1n, Nat.sub(k, 2n))),
      S2, eL, hsm0)
  +hsm2 : {Nat.is_le(S2, CL.sm(xs, q, Nat.sub(k, 1n), 0n))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(S2, CL.sm(xs, q, Nat.add(1n, Nat.sub(k, 2n)), 0n),
      CL.sm(xs, q, Nat.sub(k, 1n), 0n), eR, hsm1)
  +hsm : {Nat.is_le(S2, CL.mx(xs, q, Nat.sub(k, 1n))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(S2, CL.sm(xs, q, Nat.sub(k, 1n), 0n),
      CL.mx(xs, q, Nat.sub(k, 1n)),
      Equal.sym(Nat, CL.mx(xs, q, Nat.sub(k, 1n)),
        CL.sm(xs, q, Nat.sub(k, 1n), 0n),
        CL.mx_sm(xs, q, Nat.sub(k, 1n), hq1)), hsm2)
  +hix : {Nat.is_le(S1, CL.ix(p, xs)) == True{} : Bool} =
    CL.tlbk_get(k, xs, M, 0n, p, htab, hpM)
  +hP0 : {Nat.is_le(P2, Nat.add(1n, S1)) == True{} : Bool} =
    CL.le_add_sub(P2, 1n)
  +hP : {Nat.is_le(P2, Nat.add(S1, 1n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(P2, Nat.add(1n, S1), Nat.add(S1, 1n),
      NatProof.NatPrf.add_comm(1n, S1), hP0)
  +hQ0 : {Nat.is_le(Q2, Nat.add(Nat.sub(k, 1n), S2)) == True{} : Bool} =
    CL.le_add_sub(Q2, Nat.sub(k, 1n))
  +hQ : {Nat.is_le(Q2, Nat.add(S2, Nat.sub(k, 1n))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Q2, Nat.add(Nat.sub(k, 1n), S2),
      Nat.add(S2, Nat.sub(k, 1n)),
      NatProof.NatPrf.add_comm(Nat.sub(k, 1n), S2), hQ0)
  +hsum : {Nat.is_le(Nat.add(P2, Q2),
             Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(k, 1n))))
           == True{} : Bool} =
    CB.CB.is_le_add(P2, Nat.add(S1, 1n), Q2, Nat.add(S2, Nat.sub(k, 1n)),
      hP, hQ)
  +eM2 : {Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)) == Nat.mul(2n, M) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)),
      Nat.mul(2n, Nat.add(p, q)), Nat.mul(2n, M),
      Equal.sym(Nat, Nat.mul(2n, Nat.add(p, q)),
        Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)), CB.CB.mul_add(2n, p, q)),
      Equal.cong(Nat, Nat, z => Nat.mul(2n, z), Nat.add(p, q), M,
        Equal.sym(Nat, M, Nat.add(p, q), hM)))
  +e_l1 : {Nat.add(P2, Q2)
           == Nat.add(Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)),
                Nat.add(Ap, Bq)) : Nat} =
    CB.CB.add4(Nat.mul(2n, p), Ap, Nat.mul(2n, q), Bq)
  +e_l2 : {Nat.add(Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)), Nat.add(Ap, Bq))
           == Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(Ap, Bq)),
      Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)), Nat.mul(2n, M), eM2)
  +e_left : {Nat.add(P2, Q2) == Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq))
             : Nat} =
    Equal.trans(Nat, Nat.add(P2, Q2),
      Nat.add(Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)), Nat.add(Ap, Bq)),
      Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)), e_l1, e_l2)
  +e_r1 : {Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(k, 1n)))
           == Nat.add(Nat.add(S1, S2), Nat.add(1n, Nat.sub(k, 1n))) : Nat} =
    CB.CB.add4(S1, 1n, S2, Nat.sub(k, 1n))
  +e_r2 : {Nat.add(Nat.add(S1, S2), Nat.add(1n, Nat.sub(k, 1n)))
           == Nat.add(Nat.add(S1, S2), k) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(S1, S2), z),
      Nat.add(1n, Nat.sub(k, 1n)), k, CL.one_add_pred(k, hk1))
  +e_right : {Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(k, 1n)))
              == Nat.add(Nat.add(S1, S2), k) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(k, 1n))),
      Nat.add(Nat.add(S1, S2), Nat.add(1n, Nat.sub(k, 1n))),
      Nat.add(Nat.add(S1, S2), k), e_r1, e_r2)
  +hS0 : {Nat.is_le(Nat.add(P2, Q2), Nat.add(Nat.add(S1, S2), k))
          == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(P2, Q2),
      Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(k, 1n))),
      Nat.add(Nat.add(S1, S2), k), e_right, hsum)
  +hS : {Nat.is_le(Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)),
                   Nat.add(Nat.add(S1, S2), k)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(Nat.add(S1, S2), k),
      Nat.add(P2, Q2), Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)),
      e_left, hS0)
  +hA : {Nat.is_le(Nat.add(CL.A(k, M), k),
             Nat.add(M, Nat.add(Ap, Bq))) == True{} : Bool} =
    CL.A_split_part(k, M, p, q, hk, hkM, hk1, hp1, hq1, hpM, hqM, hM)
  +htar : {Nat.is_le(Nat.add(Nat.mul(2n, M), CL.A(k, M)),
             Nat.add(M, Nat.add(S1, S2))) == True{} : Bool} =
    CL.term_arith_s(k, M, Ap, Bq, CL.A(k, M), S1, S2, hA, hS, hkM)
  +hIM : {Nat.is_le(Nat.add(S1, S2),
             Nat.add(CL.ix(p, xs), CL.mx(xs, q, Nat.sub(k, 1n))))
           == True{} : Bool} =
    CB.CB.is_le_add(S1, CL.ix(p, xs), S2, CL.mx(xs, q, Nat.sub(k, 1n)),
      hix, hsm)
  +hMIM : {Nat.is_le(Nat.add(M, Nat.add(S1, S2)),
              Nat.add(M, Nat.add(CL.ix(p, xs),
                CL.mx(xs, q, Nat.sub(k, 1n))))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.add(S1, S2),
      Nat.add(CL.ix(p, xs), CL.mx(xs, q, Nat.sub(k, 1n))), M, hIM)
  NatProof.Nat.is_le_trans(Nat.add(Nat.mul(2n, M), CL.A(k, M)),
    Nat.add(M, Nat.add(S1, S2)),
    Nat.add(M, Nat.add(CL.ix(p, xs), CL.mx(xs, q, Nat.sub(k, 1n)))),
    htar, hMIM)

# The sharp scan: every term of the outside branch pays for `M + A(k,M)`.
def CL.omx_lb_s(+k: Nat, +M: Nat, +fuel: Nat, +p: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hp1: {Nat.is_le(1n, p) == True{} : Bool},
    +hpf: {Nat.is_le(Nat.add(p, fuel), M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {CL.go_lb(CL.vals(k, M), M, Nat.sub(k, 1n), fuel, p,
     Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), M)) == True{} : Bool}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      +hpM : {Nat.is_lt(p, M) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(p, Nat.add(p, 1n), M,
          CB.CB.lt_add_one(p),
          NatProof.Nat.is_le_trans(Nat.add(p, 1n), Nat.add(p, 1n+f), M,
            NatProof.Nat.is_le_add_l(1n, 1n+f, p,
              CB.CB.is_le_add_self_r(1n, f)), hpf))
      +hle_pM : {Nat.is_le(p, M) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(p, M, hpM)
      +q : Nat = Nat.sub(M, p)
      +hM0 : {Nat.add(p, q) == M : Nat} =
        CT.CT.nat_add_sub_of_le(M, p, hle_pM)
      +hM : {M == Nat.add(p, q) : Nat} = Equal.sym(Nat, Nat.add(p, q), M, hM0)
      +hq1 : {Nat.is_le(1n, q) == True{} : Bool} =
        CL.le_sub_of_add_le(p, 1n, M, CL.le_succ_of_lt(p, M, hpM))
      +hqpred : {Nat.is_le(q, Nat.sub(M, 1n)) == True{} : Bool} =
        CL.sub_le_l(M, 1n, p, hp1)
      +hqM0 : {Nat.is_lt(q, Nat.add(1n, Nat.sub(M, 1n))) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(q, Nat.sub(M, 1n), hqpred)
      +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, p, M, hp1, hle_pM)
      +hqM : {Nat.is_lt(q, M) == True{} : Bool} =
        CB.CB.lt_eq_r(q, Nat.add(1n, Nat.sub(M, 1n)), M,
          CL.one_add_pred(M, hM1), hqM0)
      +hterm : {Nat.is_le(Nat.add(Nat.mul(2n, M), CL.A(k, M)),
                   Nat.add(M, Nat.add(CL.ix(p, CL.vals(k, M)),
                     CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))))
                 == True{} : Bool} =
        CL.ixlb_term_s(k, M, p, q, hk, hkM, hk1, hp1, hq1, hpM, hqM, hM, htab)
      +hcomm : {Nat.is_le(Nat.add(Nat.mul(2n, M), CL.A(k, M)),
                   Nat.add(Nat.add(CL.ix(p, CL.vals(k, M)),
                     CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n))), M))
                 == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(
          Nat.add(Nat.mul(2n, M), CL.A(k, M)),
          Nat.add(M, Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))),
          Nat.add(Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n))), M),
          NatProof.NatPrf.add_comm(M, Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))), hterm)
      +hx : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), M),
                 Nat.add(CL.ix(p, CL.vals(k, M)),
                   CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))) == True{} : Bool} =
        LBS.LBS.sub_le_of_le_add(
          Nat.add(Nat.mul(2n, M), CL.A(k, M)),
          Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n))),
          M, hcomm)
      +hpf2 : {Nat.is_le(Nat.add(Nat.add(p, 1n), f), M) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(M, Nat.add(p, 1n+f),
          Nat.add(Nat.add(p, 1n), f),
          Equal.sym(Nat, Nat.add(Nat.add(p, 1n), f), Nat.add(p, 1n+f),
            NatProof.NatPrf.add_assoc(p, 1n, f)), hpf)
      +hih : {CL.go_lb(CL.vals(k, M), M, Nat.sub(k, 1n), f,
                 Nat.add(p, 1n),
                 Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), M))
               == True{} : Bool} =
        CL.omx_lb_s(k, M, f, Nat.add(p, 1n), hk, hkM, hk1,
          NatProof.Nat.is_le_add_self_l(p, 1n), hpf2, htab)
      Logic.Proof.and_intro(
        Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), M),
          Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(k, 1n)))),
        CL.go_lb(CL.vals(k, M), M, Nat.sub(k, 1n), f, Nat.add(p, 1n),
          Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), M)),
        hx, hih)

# The sharp outside branch: the scan minimum reaches `M + A(k,M)`, so the model
# value pays for every candidate plus the level sum.
def CL.ixlb_omx_s(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(2n, M), CL.A(k, M)),
     Nat.add(M, CL.omx(CL.vals(k, M), M, k))) == True{} : Bool}:
  +xs : +List<Nat> = CL.vals(k, M)
  +hM2 : {Nat.is_le(2n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(2n, k, M, hk, hkM)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +t : Nat = Nat.sub(M, 1n)
  +fuel2 : Nat = Nat.sub(M, 2n)
  +X : Nat = Nat.sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), M)
  +e1 : {CL.omx(xs, M, k) == CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n)
         : Nat} =
    CL.omx_succ(xs, M, k, hM1, hk1)
  +eT : {Nat.add(1n, fuel2) == t : Nat} = CL.add_one_sub_two(M, hM2)
  +eL : {Nat.add(1n, Nat.add(1n, fuel2)) == M : Nat} =
    Equal.trans(Nat, Nat.add(1n, Nat.add(1n, fuel2)), Nat.add(1n, t), M,
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(1n, fuel2), t, eT),
      CL.one_add_pred(M, hM1))
  +hpf : {Nat.is_le(Nat.add(1n, Nat.add(1n, fuel2)), M) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(1n, Nat.add(1n, fuel2)),
      Nat.add(1n, Nat.add(1n, fuel2)), M, eL,
      NatProof.Nat.is_le_refl(Nat.add(1n, Nat.add(1n, fuel2))))
  +hgo : {CL.go_lb(xs, M, Nat.sub(k, 1n), Nat.add(1n, fuel2), 1n, X)
          == True{} : Bool} =
    CL.omx_lb_s(k, M, Nat.add(1n, fuel2), 1n, hk, hkM, hk1,
      NatProof.Nat.is_le_refl(1n), hpf, htab)
  +hscan0 : {Nat.is_le(X, CL.omx_go(xs, M, Nat.sub(k, 1n),
                Nat.add(1n, fuel2), 1n)) == True{} : Bool} =
    CL.go_le(xs, M, Nat.sub(k, 1n), fuel2, 1n, X, hgo)
  +hscan1 : {Nat.is_le(X, CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n))
             == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(X, CL.omx_go(xs, M, Nat.sub(k, 1n),
        Nat.add(1n, fuel2), 1n), CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n),
      Equal.cong(Nat, Nat, z => CL.omx_go(xs, M, Nat.sub(k, 1n), z, 1n),
        Nat.add(1n, fuel2), t, eT), hscan0)
  +hscan : {Nat.is_le(X, CL.omx(xs, M, k)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(X, CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n),
      CL.omx(xs, M, k), Equal.sym(Nat, CL.omx(xs, M, k),
        CL.omx_go(xs, M, Nat.sub(k, 1n), t, 1n), e1), hscan1)
  +hH : {Nat.is_le(Nat.add(Nat.mul(2n, M), CL.A(k, M)), Nat.add(M, X))
          == True{} : Bool} =
    CL.le_add_sub(Nat.add(Nat.mul(2n, M), CL.A(k, M)), M)
  +hAdd : {Nat.is_le(Nat.add(M, X), Nat.add(M, CL.omx(xs, M, k)))
           == True{} : Bool} =
    NatProof.Nat.is_le_add_l(X, CL.omx(xs, M, k), M, hscan)
  NatProof.Nat.is_le_trans(
    Nat.add(Nat.mul(2n, M), CL.A(k, M)),
    Nat.add(M, X), Nat.add(M, CL.omx(xs, M, k)), hH, hAdd)

# The node entry is the minimum of the two branch terms.
# The node entry at a successor length and a successor class count is the
# minimum of the two branch terms.
def CL.base_min_s(+k: Nat, +np: Nat, +kp: Nat) ->
  {CL.base(CL.vals(k, 1n+np), 1n+np, 1n+kp)
   == Nat.min(Nat.add(1n+np, CL.mx(CL.vals(k, 1n+np), np, kp)),
              Nat.add(1n+np, CL.omx(CL.vals(k, 1n+np), 1n+np, 1n+kp)))
   : Nat}:
  {==}

# The sharp table fact: above the threshold the model value pays for `2M + A`.
def CL.ixlb_M_s(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hthr: {Nat.is_le(Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), 1n), M)
              == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(2n, M), CL.A(k, M)), CL.fmin(M, k, k))
   == True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {Nat.is_le(Nat.add(Nat.mul(2n, M), CL.A(0n, M)), CL.fmin(M, 0n, 0n))
         == True{} : Bool},
        Logic.Proof.false_ne_true(hk))
    case 1n:
      Empty.absurd(
        {Nat.is_le(Nat.add(Nat.mul(2n, M), CL.A(1n, M)), CL.fmin(M, 1n, 1n))
         == True{} : Bool},
        Logic.Proof.false_ne_true(hk))
    case 1n+1n+kq:
      match M:
        case 0n:
          NatProof.Nat.is_le_refl(0n)
        case 1n+mp:
          +hk1 : {Nat.is_le(1n, 1n+1n+kq) == True{} : Bool} = {==}
          +S : Nat = Nat.sub(Nat.mul(1n+1n+kq, 1n+1n+kq), 1n+1n+kq)
          +sq : Nat = Nat.mul(Nat.sub(1n+1n+kq, 1n), Nat.sub(1n+1n+kq, 1n))
          +htid : {Nat.add(1n+1n+kq, sq) == Nat.add(S, 1n) : Nat} =
            CL.thresh_id(1n+1n+kq, hk1)
          +eT : {Nat.add(Nat.add(S, 1n), 1n)
                 == Nat.add(Nat.add(1n+1n+kq, sq), 1n) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.add(z, 1n), Nat.add(S, 1n),
              Nat.add(1n+1n+kq, sq),
              Equal.sym(Nat, Nat.add(1n+1n+kq, sq), Nat.add(S, 1n), htid))
          +hthr2 : {Nat.is_le(Nat.add(Nat.add(1n+1n+kq, sq), 1n), 1n+mp)
                    == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(1n+mp,
              Nat.add(Nat.add(S, 1n), 1n),
              Nat.add(Nat.add(1n+1n+kq, sq), 1n), eT, hthr)
          +hkS : {Nat.is_le(1n+1n+kq, Nat.add(Nat.add(1n+1n+kq, sq), 1n))
                  == True{} : Bool} =
            NatProof.Nat.is_le_trans(1n+1n+kq,
              Nat.add(1n+1n+kq, sq), Nat.add(Nat.add(1n+1n+kq, sq), 1n),
              NatProof.Nat.is_le_eq_r(1n+1n+kq, Nat.add(sq, 1n+1n+kq),
                Nat.add(1n+1n+kq, sq),
                NatProof.NatPrf.add_comm(sq, 1n+1n+kq),
                NatProof.Nat.is_le_add_self_l(sq, 1n+1n+kq)),
              CB.CB.is_le_add_self_r(Nat.add(1n+1n+kq, sq), 1n))
          +hkM : {Nat.is_le(1n+1n+kq, 1n+mp) == True{} : Bool} =
            NatProof.Nat.is_le_trans(1n+1n+kq,
              Nat.add(Nat.add(1n+1n+kq, sq), 1n), 1n+mp, hkS, hthr2)
          +htab : {CL.tlbk(1n+1n+kq, CL.vals(1n+1n+kq, 1n+mp), 1n+mp, 0n)
                   == True{} : Bool} =
            CL.tlbk_vals(1n+1n+kq, 1n+mp, hk)
          +hmxf0 : {Nat.is_le(
                     Nat.add(Nat.mul(2n, 1n+mp),
                       CL.A(1n+1n+kq, 1n+mp)),
                     Nat.add(1n+mp,
                       CL.mx(CL.vals(1n+1n+kq, 1n+mp),
                         Nat.sub(mp, 0n), 1n+kq))) == True{} : Bool} =
            CL.ixlb_mx_s(1n+1n+kq, 1n+mp, hk, hkM, hk1, hthr, htab)
          +esub : {Nat.sub(mp, 0n) == mp : Nat} = CL.sub_zero_r(mp)
          +hmxf : {Nat.is_le(
                     Nat.add(Nat.mul(2n, 1n+mp),
                       CL.A(1n+1n+kq, 1n+mp)),
                     Nat.add(1n+mp,
                       CL.mx(CL.vals(1n+1n+kq, 1n+mp), mp,
                         1n+kq))) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(
              Nat.add(Nat.mul(2n, 1n+mp), CL.A(1n+1n+kq, 1n+mp)),
              Nat.add(1n+mp,
                CL.mx(CL.vals(1n+1n+kq, 1n+mp), Nat.sub(mp, 0n), 1n+kq)),
              Nat.add(1n+mp,
                CL.mx(CL.vals(1n+1n+kq, 1n+mp), mp, 1n+kq)),
              Equal.cong(Nat, Nat,
                z => Nat.add(1n+mp,
                  CL.mx(CL.vals(1n+1n+kq, 1n+mp), z, 1n+kq)),
                Nat.sub(mp, 0n), mp, esub),
              hmxf0)
          +homxf : {Nat.is_le(
                      Nat.add(Nat.mul(2n, 1n+mp),
                        CL.A(1n+1n+kq, 1n+mp)),
                      Nat.add(1n+mp,
                        CL.omx(CL.vals(1n+1n+kq, 1n+mp),
                          1n+mp, 1n+1n+kq))) == True{} : Bool} =
            CL.ixlb_omx_s(1n+1n+kq, 1n+mp, hk, hkM, hk1, htab)
          +eb : {CL.base(CL.vals(1n+1n+kq, 1n+mp), 1n+mp, 1n+1n+kq)
                 == Nat.min(
                      Nat.add(1n+mp,
                        CL.mx(CL.vals(1n+1n+kq, 1n+mp), mp, 1n+kq)),
                      Nat.add(1n+mp,
                        CL.omx(CL.vals(1n+1n+kq, 1n+mp),
                          1n+mp, 1n+1n+kq))) : Nat} =
            CL.base_min_s(1n+1n+kq, mp, 1n+kq)
          +hmin : {Nat.is_le(
                     Nat.add(Nat.mul(2n, 1n+mp),
                       CL.A(1n+1n+kq, 1n+mp)),
                     Nat.min(
                       Nat.add(1n+mp,
                         CL.mx(CL.vals(1n+1n+kq, 1n+mp), mp, 1n+kq)),
                       Nat.add(1n+mp,
                         CL.omx(CL.vals(1n+1n+kq, 1n+mp),
                           1n+mp, 1n+1n+kq)))) == True{} : Bool} =
            CL.min_ge(
              Nat.add(1n+mp,
                CL.mx(CL.vals(1n+1n+kq, 1n+mp), mp, 1n+kq)),
              Nat.add(1n+mp,
                CL.omx(CL.vals(1n+1n+kq, 1n+mp), 1n+mp, 1n+1n+kq)),
              Nat.add(Nat.mul(2n, 1n+mp), CL.A(1n+1n+kq, 1n+mp)),
              hmxf, homxf)
          +hbase : {Nat.is_le(
                      Nat.add(Nat.mul(2n, 1n+mp),
                        CL.A(1n+1n+kq, 1n+mp)),
                      CL.base(CL.vals(1n+1n+kq, 1n+mp), 1n+mp,
                        1n+1n+kq)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(
              Nat.add(Nat.mul(2n, 1n+mp), CL.A(1n+1n+kq, 1n+mp)),
              Nat.min(
                Nat.add(1n+mp,
                  CL.mx(CL.vals(1n+1n+kq, 1n+mp), mp, 1n+kq)),
                Nat.add(1n+mp,
                  CL.omx(CL.vals(1n+1n+kq, 1n+mp), 1n+mp, 1n+1n+kq))),
              CL.base(CL.vals(1n+1n+kq, 1n+mp), 1n+mp, 1n+1n+kq),
              eb, hmin)
          +hMB : {Nat.is_le(CL.base(CL.vals(1n+1n+kq, 1n+mp), 1n+mp,
                             1n+1n+kq),
                     Nat.add(1n+mp,
                       CL.base(CL.vals(1n+1n+kq, 1n+mp), 1n+mp,
                         1n+1n+kq))) == True{} : Bool} =
            NatProof.Nat.is_le_add_self_l(1n+mp,
              CL.base(CL.vals(1n+1n+kq, 1n+mp), 1n+mp, 1n+1n+kq))
          +hMB2 : {Nat.is_le(
                     Nat.add(Nat.mul(2n, 1n+mp),
                       CL.A(1n+1n+kq, 1n+mp)),
                     Nat.add(1n+mp,
                       CL.base(CL.vals(1n+1n+kq, 1n+mp), 1n+mp,
                         1n+1n+kq))) == True{} : Bool} =
            NatProof.Nat.is_le_trans(
              Nat.add(Nat.mul(2n, 1n+mp), CL.A(1n+1n+kq, 1n+mp)),
              CL.base(CL.vals(1n+1n+kq, 1n+mp), 1n+mp, 1n+1n+kq),
              Nat.add(1n+mp,
                CL.base(CL.vals(1n+1n+kq, 1n+mp), 1n+mp, 1n+1n+kq)),
              hbase, hMB)
          CL.min_ge(CL.base(CL.vals(1n+1n+kq, 1n+mp), 1n+mp, 1n+1n+kq),
            Nat.add(1n+mp,
              CL.base(CL.vals(1n+1n+kq, 1n+mp), 1n+mp, 1n+1n+kq)),
            Nat.add(Nat.mul(2n, 1n+mp), CL.A(1n+1n+kq, 1n+mp)),
            hbase, hMB2)

# The fill branch below the threshold is exactly `2n + A(k,n) - 1`: one less
# than the level-sum bound, because the last level still holds the rest.
def CL.fill_weak(+k: Nat, +n: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hn2: {Nat.is_le(2n, n) == True{} : Bool},
    +hnT: {Nat.is_le(n, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)) == True{} : Bool},
    b: Bool, +eb: {b == Nat.is_le(n, k) : Bool}) ->
  {B.all_candidates_fill(n, 1n, k)
   == Nat.sub(Nat.add(Nat.mul(2n, n), CL.A(k, n)), 1n) : Nat}:
  match b:
    case True{}:
      +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
      +hnk : {Nat.is_le(n, k) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_le(n, k), eb)
      +hfill : {B.all_candidates_fill(n, 1n, k)
                == Nat.sub(Nat.mul(2n, n), 1n) : Nat} =
        CL.fillA(k, n, hk, hn2, hnk)
      +hA : {CL.A(k, n) == 0n : Nat} =
        CL.ixlb_M_below_A(k, n, hk, hk1, hnk)
      Equal.trans(Nat, B.all_candidates_fill(n, 1n, k),
        Nat.sub(Nat.mul(2n, n), 1n),
        Nat.sub(Nat.add(Nat.mul(2n, n), CL.A(k, n)), 1n),
        hfill,
        Equal.sym(Nat,
          Nat.sub(Nat.add(Nat.mul(2n, n), CL.A(k, n)), 1n),
          Nat.sub(Nat.mul(2n, n), 1n),
          Equal.cong(Nat, Nat, z => Nat.sub(z, 1n),
            Nat.add(Nat.mul(2n, n), CL.A(k, n)), Nat.mul(2n, n),
            Equal.trans(Nat, Nat.add(Nat.mul(2n, n), CL.A(k, n)),
              Nat.add(Nat.mul(2n, n), 0n), Nat.mul(2n, n),
              Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, n), z),
                CL.A(k, n), 0n, hA),
              NatProof.NatPrf.add_zero(Nat.mul(2n, n))))))
    case False{}:
      +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
      +ef : {Nat.is_le(n, k) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_le(n, k), eb)
      +hkn : {Nat.is_lt(k, n) == True{} : Bool} =
        CL.lt_of_le_false(n, k, ef)
      +hknle : {Nat.is_le(k, n) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(k, n, hkn)
      +hfill : {B.all_candidates_fill(n, 1n, k)
                == Nat.sub(Nat.sub(Nat.mul(3n, n), k), 1n) : Nat} =
        CL.fillB(k, n, hk, hkn, hnT)
      +S : Nat = Nat.sub(Nat.mul(k, k), k)
      +hSk : {Nat.add(S, k) == Nat.mul(k, k) : Nat} =
        CL.sub_add_k(Nat.mul(k, k), k, CL.pow_le_mul(k, k, hk1))
      +h1k : {Nat.is_le(Nat.add(S, 1n), Nat.add(S, k)) == True{} : Bool} =
        NatProof.Nat.is_le_add_l(1n, k, S, hk1)
      +h1kk : {Nat.is_le(Nat.add(S, 1n), Nat.mul(k, k)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(S, 1n), Nat.add(S, k), Nat.mul(k, k),
          hSk, h1k)
      +hnkk : {Nat.is_le(n, Nat.mul(k, k)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(n, Nat.add(S, 1n), Nat.mul(k, k), hnT, h1kk)
      +hA : {CL.A(k, n) == Nat.sub(n, k) : Nat} = CL.A_two(k, n, hk, hnkk)
      +e1 : {Nat.add(Nat.mul(2n, n), Nat.sub(n, k))
             == Nat.sub(Nat.add(Nat.mul(2n, n), n), k) : Nat} =
        CL.add_sub_swap(n, k, Nat.mul(2n, n), hknle)
      +e3 : {Nat.add(Nat.mul(2n, n), n) == Nat.mul(3n, n) : Nat} =
        Equal.sym(Nat, Nat.mul(3n, n), Nat.add(Nat.mul(2n, n), n),
          NatProof.NatPrf.add_comm(n, Nat.mul(2n, n)))
      +e2 : {Nat.sub(Nat.add(Nat.mul(2n, n), n), k)
             == Nat.sub(Nat.mul(3n, n), k) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.sub(z, k),
          Nat.add(Nat.mul(2n, n), n), Nat.mul(3n, n), e3)
      Equal.trans(Nat, B.all_candidates_fill(n, 1n, k),
        Nat.sub(Nat.sub(Nat.mul(3n, n), k), 1n),
        Nat.sub(Nat.add(Nat.mul(2n, n), CL.A(k, n)), 1n),
        hfill,
        Equal.sym(Nat,
          Nat.sub(Nat.add(Nat.mul(2n, n), CL.A(k, n)), 1n),
          Nat.sub(Nat.sub(Nat.mul(3n, n), k), 1n),
          Equal.cong(Nat, Nat, z => Nat.sub(z, 1n),
            Nat.add(Nat.mul(2n, n), CL.A(k, n)),
            Nat.sub(Nat.mul(3n, n), k),
            Equal.trans(Nat, Nat.add(Nat.mul(2n, n), CL.A(k, n)),
              Nat.add(Nat.mul(2n, n), Nat.sub(n, k)),
              Nat.sub(Nat.mul(3n, n), k),
              Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, n), z),
                CL.A(k, n), Nat.sub(n, k), hA),
              Equal.trans(Nat,
                Nat.add(Nat.mul(2n, n), Nat.sub(n, k)),
                Nat.sub(Nat.add(Nat.mul(2n, n), n), k),
                Nat.sub(Nat.mul(3n, n), k), e1, e2)))))

# The forest threshold in the shape `forest_bound` writes it.
def CL.thresh_mul(+k: Nat) ->
  {Nat.add(Nat.mul(1n, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)
   == Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), 1n) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
    Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), 0n),
    Nat.add(Nat.sub(Nat.mul(k, k), k), 1n),
    NatProof.NatPrf.add_zero(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)))

# Up to the threshold the forest run is the fill branch.
def CL.fb_fill(+k: Nat, +n: Nat, leT: Bool,
    +eT: {leT == Nat.is_le(n, Nat.add(Nat.mul(1n,
            Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)) : Bool},
    +hn2: {Nat.is_le(2n, n) == True{} : Bool},
    +hnT: {Nat.is_le(n, Nat.add(Nat.mul(1n,
            Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)) == True{}
          : Bool}) ->
  {B.forest_bound(n, 1n, k) == B.all_candidates_fill(n, 1n, k) : Nat}:
  match n:
    case 0n:
      Empty.absurd({B.forest_bound(0n, 1n, k)
                    == B.all_candidates_fill(0n, 1n, k) : Nat},
        Logic.Proof.false_ne_true(hn2))
    case 1n:
      Empty.absurd({B.forest_bound(1n, 1n, k)
                    == B.all_candidates_fill(1n, 1n, k) : Nat},
        Logic.Proof.false_ne_true(hn2))
    case 1n+1n+mp:
      match leT:
        case True{}:
          Equal.trans(Nat, B.forest_bound(1n+1n+mp, 1n, k),
            B.forest_bound_b(1n+1n+mp, 1n, k, False{}, True{}),
            B.all_candidates_fill(1n+1n+mp, 1n, k),
            Equal.cong(Bool, Nat,
              z => B.forest_bound_b(1n+1n+mp, 1n, k, False{}, z),
              Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n,
                Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
              True{},
              Equal.trans(Bool,
                Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n,
                  Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                leT, True{}, Equal.sym(Bool, leT,
                  Nat.is_le(1n+1n+mp,
                    Nat.add(Nat.mul(1n,
                      Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)), eT),
                {==})),
            {==})
        case False{}:
          +ef : {Nat.is_le(n, Nat.add(Nat.mul(1n,
                    Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n))
                 == False{} : Bool} =
            Equal.trans(Bool,
              Nat.is_le(1n+1n+mp,
                Nat.add(Nat.mul(1n,
                  Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
              leT, False{}, Equal.sym(Bool, leT,
                Nat.is_le(1n+1n+mp,
                  Nat.add(Nat.mul(1n,
                    Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)), eT),
              {==})
          Empty.absurd({B.forest_bound(1n+1n+mp, 1n, k)
                        == B.all_candidates_fill(1n+1n+mp, 1n, k) : Nat},
            Logic.Proof.false_ne_true(Equal.trans(Bool, False{},
              Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n,
                Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
              True{}, Equal.sym(Bool,
                Nat.is_le(1n+1n+mp,
                  Nat.add(Nat.mul(1n,
                    Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                False{}, ef), hnT)))

# Above the threshold the forest run is the kink loop, whose best value never
# exceeds the level-sum bound.
def CL.fb_above(+k: Nat, +mp: Nat,
    +e2: {Nat.is_le(1n+1n+1n+mp, Nat.add(Nat.mul(1n,
            Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)) == False{}
          : Bool}) ->
  {Nat.is_le(B.forest_bound(1n+1n+1n+mp, 1n, k),
             Nat.add(Nat.mul(2n, 1n+1n+1n+mp), CL.A(k, 1n+1n+1n+mp)))
   == True{} : Bool}:
  +x0 : Nat = B.forest_bound_b(1n+1n+1n+mp, 1n, k,
    Nat.is_le(1n+1n+1n+mp, 1n),
    Nat.is_le(1n+1n+1n+mp, Nat.add(Nat.mul(1n,
      Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)))
  +hi : Nat = B.nat_min(1n, 1n+1n+1n+mp)
  +b0 : Nat = B.forest_g(1n+1n+1n+mp, 1n, k, 0n)
  +bh : Nat = B.forest_g(1n+1n+1n+mp, 1n, k, hi)
  +best : Nat = B.nat_min(b0, bh)
  +cap : Nat = Nat.mul(1n, Nat.mul(k, k))
  +coeff : Nat = Nat.sub(k, 1n)
  +kink : Nat = Nat.div(Nat.sub(cap, 1n+1n+1n+mp), coeff)
  +fk : Nat = B.forest_kinks(24n, 1n+1n+1n+mp, 1n, k, hi, k, best,
    Nat.is_le(1n+1n+1n+mp, Nat.sub(cap, Nat.mul(coeff, hi))),
    Nat.is_lt(cap, 1n+1n+1n+mp),
    Nat.is_le(Nat.add(kink, 1n), hi), kink)
  +ex : {x0 == fk : Nat} =
    Equal.trans(Nat, x0,
      B.forest_bound_b(1n+1n+1n+mp, 1n, k, False{}, False{}), fk,
      Equal.trans(Nat, x0,
        B.forest_bound_b(1n+1n+1n+mp, 1n, k,
          Nat.is_le(1n+1n+1n+mp, 1n), False{}),
        B.forest_bound_b(1n+1n+1n+mp, 1n, k, False{}, False{}),
        Equal.cong(Bool, Nat,
          z => B.forest_bound_b(1n+1n+1n+mp, 1n, k,
            Nat.is_le(1n+1n+1n+mp, 1n), z),
          Nat.is_le(1n+1n+1n+mp, Nat.add(Nat.mul(1n,
            Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
          False{}, e2),
        Equal.cong(Bool, Nat,
          z => B.forest_bound_b(1n+1n+1n+mp, 1n, k, z, False{}),
          Nat.is_le(1n+1n+1n+mp, 1n), False{}, {==})),
      {==})
  +hfk : {Nat.is_le(fk, best) == True{} : Bool} =
    CL.fk_le(24n, 1n+1n+1n+mp, 1n, k, hi, k, best,
      Nat.is_le(1n+1n+1n+mp, Nat.sub(cap, Nat.mul(coeff, hi))),
      Nat.is_lt(cap, 1n+1n+1n+mp),
      Nat.is_le(Nat.add(kink, 1n), hi), kink)
  +hbest : {Nat.is_le(best, b0) == True{} : Bool} =
    CT.CT.nat_min_le_l(b0, bh)
  +h0 : {Nat.is_le(b0,
            Nat.add(Nat.mul(2n, 1n+1n+1n+mp), CL.A(k, 1n+1n+1n+mp)))
         == True{} : Bool} =
    CL.forest_g_lvl(1n+1n+1n+mp, k)
  NatProof.Nat.is_le_eq_l(
    Nat.add(Nat.mul(2n, 1n+1n+1n+mp), CL.A(k, 1n+1n+1n+mp)), fk,
    B.forest_bound(1n+1n+1n+mp, 1n, k),
    Equal.sym(Nat, B.forest_bound(1n+1n+1n+mp, 1n, k), fk, ex),
    NatProof.Nat.is_le_trans(fk, best,
      Nat.add(Nat.mul(2n, 1n+1n+1n+mp), CL.A(k, 1n+1n+1n+mp)),
      hfk, NatProof.Nat.is_le_trans(best, b0,
        Nat.add(Nat.mul(2n, 1n+1n+1n+mp), CL.A(k, 1n+1n+1n+mp)),
        hbest, h0)))

# The capacity value is below the model minimum: the engine's bound is the
# fill branch up to the threshold and the kink loop above it, and both stay
# under `2n + A`, which the model value pays in full above the threshold and
# minus one below it.
def CL.cap_lb(+k: Nat, +n: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    b2: Bool, +e2: {b2 == Nat.is_le(n, Nat.add(Nat.mul(1n,
              Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)) : Bool},
    b1: Bool, +e1: {b1 == Nat.is_le(n, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n))
                      : Bool},
    b0: Bool, +e0: {b0 == Nat.is_le(n, k) : Bool}) ->
  {Nat.is_le(B.capacity_bound(n, k), CL.fmin(n, k, k)) == True{} : Bool}:
  match n:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n:
      +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
      CL.fmin_ge_self(k, k, 1n, hk1)
    case 1n+1n:
      +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
      +hA : {CL.A(k, 1n+1n) == 0n : Nat} =
        CL.ixlb_M_below_A(k, 1n+1n, hk, hk1, hk)
      +hM : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, 1n+1n), CL.A(k, 1n+1n)), 1n),
              CL.fmin(1n+1n, k, k)) == True{} : Bool} =
        CL.ixlb_M(k, 1n+1n, hk)
      +e : {Nat.sub(Nat.add(Nat.mul(2n, 1n+1n), CL.A(k, 1n+1n)), 1n) == 3n
            : Nat} =
        Equal.trans(Nat,
          Nat.sub(Nat.add(Nat.mul(2n, 1n+1n), CL.A(k, 1n+1n)), 1n),
          Nat.sub(Nat.add(Nat.mul(2n, 1n+1n), 0n), 1n), 3n,
          Equal.cong(Nat, Nat,
            z => Nat.sub(Nat.add(Nat.mul(2n, 1n+1n), z), 1n),
            CL.A(k, 1n+1n), 0n, hA),
          {==})
      NatProof.Nat.is_le_eq_l(CL.fmin(1n+1n, k, k),
        Nat.sub(Nat.add(Nat.mul(2n, 1n+1n), CL.A(k, 1n+1n)), 1n), 3n, e, hM)
    case 1n+1n+1n+mp:
      match b2:
        case True{}:
          match b1:
            case True{}:
              +hn2 : {Nat.is_le(2n, n) == True{} : Bool} =
                NatProof.Nat.is_le_trans(2n, 3n, 1n+1n+1n+mp, {==},
                  CB.CB.is_le_add_self_r(3n, mp))
              +hnT : {Nat.is_le(1n+1n+1n+mp, Nat.add(Nat.mul(1n,
                        Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n))
                      == True{} : Bool} =
                Equal.sym(Bool, True{},
                  Nat.is_le(1n+1n+1n+mp, Nat.add(Nat.mul(1n,
                    Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)), e2)
              +X : Nat = Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)
              +hnT1 : {Nat.is_le(1n+1n+1n+mp, X) == True{} : Bool} =
                Equal.sym(Bool, True{},
                  Nat.is_le(1n+1n+1n+mp, X), e1)
              +hcap : {B.capacity_bound(1n+1n+1n+mp, k)
                       == B.forest_bound(1n+1n+1n+mp, 1n, k) : Nat} =
                CL.cap_forest(1n+1n+1n+mp, k,
                  CB.CB.is_le_add_self_r(3n, mp), hk)
              +hweak : {B.all_candidates_fill(1n+1n+1n+mp, 1n, k)
                        == Nat.sub(Nat.add(Nat.mul(2n, 1n+1n+1n+mp),
                             CL.A(k, 1n+1n+1n+mp)), 1n) : Nat} =
                CL.fill_weak(k, 1n+1n+1n+mp, hk, hn2, hnT1, b0, e0)
              +hFf : {B.forest_bound(1n+1n+1n+mp, 1n, k)
                      == B.all_candidates_fill(1n+1n+1n+mp, 1n, k) : Nat} =
                CL.fb_fill(k, 1n+1n+1n+mp, b2, e2, hn2, hnT)
              +hM : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, 1n+1n+1n+mp),
                        CL.A(k, 1n+1n+1n+mp)), 1n),
                      CL.fmin(1n+1n+1n+mp, k, k)) == True{} : Bool} =
                CL.ixlb_M(k, 1n+1n+1n+mp, hk)
              +h1 : {Nat.is_le(B.capacity_bound(1n+1n+1n+mp, k),
                        B.all_candidates_fill(1n+1n+1n+mp, 1n, k))
                     == True{} : Bool} =
                NatProof.Nat.is_le_eq_l(
                  B.all_candidates_fill(1n+1n+1n+mp, 1n, k),
                  B.forest_bound(1n+1n+1n+mp, 1n, k),
                  B.capacity_bound(1n+1n+1n+mp, k),
                  Equal.sym(Nat, B.capacity_bound(1n+1n+1n+mp, k),
                    B.forest_bound(1n+1n+1n+mp, 1n, k), hcap),
                  NatProof.Nat.is_le_eq_r(
                    B.forest_bound(1n+1n+1n+mp, 1n, k),
                    B.forest_bound(1n+1n+1n+mp, 1n, k),
                    B.all_candidates_fill(1n+1n+1n+mp, 1n, k),
                    hFf, NatProof.Nat.is_le_refl(
                      B.forest_bound(1n+1n+1n+mp, 1n, k))))
              +h2 : {Nat.is_le(B.all_candidates_fill(1n+1n+1n+mp, 1n, k),
                        Nat.sub(Nat.add(Nat.mul(2n, 1n+1n+1n+mp),
                          CL.A(k, 1n+1n+1n+mp)), 1n)) == True{} : Bool} =
                NatProof.Nat.is_le_eq_r(
                  B.all_candidates_fill(1n+1n+1n+mp, 1n, k),
                  B.all_candidates_fill(1n+1n+1n+mp, 1n, k),
                  Nat.sub(Nat.add(Nat.mul(2n, 1n+1n+1n+mp),
                    CL.A(k, 1n+1n+1n+mp)), 1n),
                  hweak, NatProof.Nat.is_le_refl(
                    B.all_candidates_fill(1n+1n+1n+mp, 1n, k)))
              NatProof.Nat.is_le_trans(B.capacity_bound(1n+1n+1n+mp, k),
                B.all_candidates_fill(1n+1n+1n+mp, 1n, k),
                CL.fmin(1n+1n+1n+mp, k, k),
                h1, NatProof.Nat.is_le_trans(
                  B.all_candidates_fill(1n+1n+1n+mp, 1n, k),
                  Nat.sub(Nat.add(Nat.mul(2n, 1n+1n+1n+mp),
                    CL.A(k, 1n+1n+1n+mp)), 1n),
                  CL.fmin(1n+1n+1n+mp, k, k), h2, hM))
            case False{}:
              +hn2 : {Nat.is_le(2n, n) == True{} : Bool} =
                NatProof.Nat.is_le_trans(2n, 3n, 1n+1n+1n+mp, {==},
                  CB.CB.is_le_add_self_r(3n, mp))
              +hnT : {Nat.is_le(1n+1n+1n+mp, Nat.add(Nat.mul(1n,
                        Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n))
                      == True{} : Bool} =
                Equal.sym(Bool, True{},
                  Nat.is_le(1n+1n+1n+mp, Nat.add(Nat.mul(1n,
                    Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)), e2)
              +X : Nat = Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)
              +hmT : {Nat.is_le(1n+1n+1n+mp, Nat.add(X, 1n)) == True{}
                      : Bool} =
                NatProof.Nat.is_le_eq_r(1n+1n+1n+mp,
                  Nat.add(Nat.mul(1n, X), 1n), Nat.add(X, 1n),
                  CL.thresh_mul(k), hnT)
              +hfill : {Nat.is_le(B.all_candidates_fill(1n+1n+1n+mp, 1n, k),
                          Nat.add(Nat.mul(2n, 1n+1n+1n+mp),
                            CL.A(k, 1n+1n+1n+mp))) == True{} : Bool} =
                CL.fill_le_lin(k, 1n+1n+1n+mp, hk, hn2, hmT, b0, e0, b1, e1)
              +hFl : {Nat.is_le(B.forest_bound(1n+1n+1n+mp, 1n, k),
                        Nat.add(Nat.mul(2n, 1n+1n+1n+mp),
                          CL.A(k, 1n+1n+1n+mp))) == True{} : Bool} =
                CL.fb_lvl(1n+1n+1n+mp, k, False{}, b2, {==}, e2, hfill, hk)
              +ef1 : {Nat.is_le(1n+1n+1n+mp, X) == False{} : Bool} =
                Equal.trans(Bool, Nat.is_le(1n+1n+1n+mp, X), b1, False{},
                  Equal.sym(Bool, b1, Nat.is_le(1n+1n+1n+mp, X), e1), {==})
              +hlt : {Nat.is_lt(X, 1n+1n+1n+mp) == True{} : Bool} =
                CL.lt_of_le_false(1n+1n+1n+mp, X, ef1)
              +hX1 : {Nat.is_le(Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k),
                          1n), 1n), 1n+1n+1n+mp) == True{} : Bool} =
                CL.le_succ_of_lt(X, 1n+1n+1n+mp, hlt)
              +hsharp : {Nat.is_le(Nat.add(Nat.mul(2n, 1n+1n+1n+mp),
                           CL.A(k, 1n+1n+1n+mp)),
                           CL.fmin(1n+1n+1n+mp, k, k)) == True{} : Bool} =
                CL.ixlb_M_s(k, 1n+1n+1n+mp, hk, hX1)
              +hcap : {B.capacity_bound(1n+1n+1n+mp, k)
                       == B.forest_bound(1n+1n+1n+mp, 1n, k) : Nat} =
                CL.cap_forest(1n+1n+1n+mp, k,
                  CB.CB.is_le_add_self_r(3n, mp), hk)
              +h1 : {Nat.is_le(B.capacity_bound(1n+1n+1n+mp, k),
                        B.forest_bound(1n+1n+1n+mp, 1n, k)) == True{} : Bool} =
                NatProof.Nat.is_le_eq_l(
                  B.forest_bound(1n+1n+1n+mp, 1n, k),
                  B.forest_bound(1n+1n+1n+mp, 1n, k),
                  B.capacity_bound(1n+1n+1n+mp, k),
                  Equal.sym(Nat, B.capacity_bound(1n+1n+1n+mp, k),
                    B.forest_bound(1n+1n+1n+mp, 1n, k), hcap),
                  NatProof.Nat.is_le_refl(B.forest_bound(1n+1n+1n+mp, 1n, k)))
              NatProof.Nat.is_le_trans(B.capacity_bound(1n+1n+1n+mp, k),
                B.forest_bound(1n+1n+1n+mp, 1n, k),
                CL.fmin(1n+1n+1n+mp, k, k), h1,
                NatProof.Nat.is_le_trans(B.forest_bound(1n+1n+1n+mp, 1n, k),
                  Nat.add(Nat.mul(2n, 1n+1n+1n+mp), CL.A(k, 1n+1n+1n+mp)),
                  CL.fmin(1n+1n+1n+mp, k, k), hFl, hsharp))
        case False{}:
          +hn2 : {Nat.is_le(2n, n) == True{} : Bool} =
            NatProof.Nat.is_le_trans(2n, 3n, 1n+1n+1n+mp, {==},
              CB.CB.is_le_add_self_r(3n, mp))
          +ef2 : {Nat.is_le(1n+1n+1n+mp, Nat.add(Nat.mul(1n,
                    Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n))
                  == False{} : Bool} =
            Equal.trans(Bool,
              Nat.is_le(1n+1n+1n+mp, Nat.add(Nat.mul(1n,
                Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
              b2, False{}, Equal.sym(Bool, b2,
                Nat.is_le(1n+1n+1n+mp, Nat.add(Nat.mul(1n,
                  Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)), e2), {==})
          +hFa : {Nat.is_le(B.forest_bound(1n+1n+1n+mp, 1n, k),
                    Nat.add(Nat.mul(2n, 1n+1n+1n+mp),
                      CL.A(k, 1n+1n+1n+mp))) == True{} : Bool} =
            CL.fb_above(k, mp, ef2)
          +hlt : {Nat.is_lt(Nat.add(Nat.mul(1n,
                    Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n),
                  1n+1n+1n+mp) == True{} : Bool} =
            CL.lt_of_le_false(1n+1n+1n+mp,
              Nat.add(Nat.mul(1n, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)),
                1n), ef2)
          +hle0 : {Nat.is_le(Nat.add(Nat.mul(1n,
                      Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n),
                    1n+1n+1n+mp) == True{} : Bool} =
            NatProof.Nat.is_le_of_lt(
              Nat.add(Nat.mul(1n, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)),
                1n), 1n+1n+1n+mp, hlt)
          +hthr : {Nat.is_le(Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k),
                          1n), 1n), 1n+1n+1n+mp) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(1n+1n+1n+mp,
              Nat.add(Nat.mul(1n, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)),
                1n),
              Nat.add(Nat.add(Nat.sub(Nat.mul(k, k), k), 1n), 1n),
              CL.thresh_mul(k), hle0)
          +hsharp : {Nat.is_le(Nat.add(Nat.mul(2n, 1n+1n+1n+mp),
                       CL.A(k, 1n+1n+1n+mp)),
                       CL.fmin(1n+1n+1n+mp, k, k)) == True{} : Bool} =
            CL.ixlb_M_s(k, 1n+1n+1n+mp, hk, hthr)
          +hcap : {B.capacity_bound(1n+1n+1n+mp, k)
                   == B.forest_bound(1n+1n+1n+mp, 1n, k) : Nat} =
            CL.cap_forest(1n+1n+1n+mp, k,
              CB.CB.is_le_add_self_r(3n, mp), hk)
          +h1 : {Nat.is_le(B.capacity_bound(1n+1n+1n+mp, k),
                    B.forest_bound(1n+1n+1n+mp, 1n, k)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(
              B.forest_bound(1n+1n+1n+mp, 1n, k),
              B.forest_bound(1n+1n+1n+mp, 1n, k),
              B.capacity_bound(1n+1n+1n+mp, k),
              Equal.sym(Nat, B.capacity_bound(1n+1n+1n+mp, k),
                B.forest_bound(1n+1n+1n+mp, 1n, k), hcap),
              NatProof.Nat.is_le_refl(B.forest_bound(1n+1n+1n+mp, 1n, k)))
          NatProof.Nat.is_le_trans(B.capacity_bound(1n+1n+1n+mp, k),
            B.forest_bound(1n+1n+1n+mp, 1n, k),
            CL.fmin(1n+1n+1n+mp, k, k), h1,
            NatProof.Nat.is_le_trans(B.forest_bound(1n+1n+1n+mp, 1n, k),
              Nat.add(Nat.mul(2n, 1n+1n+1n+mp), CL.A(k, 1n+1n+1n+mp)),
              CL.fmin(1n+1n+1n+mp, k, k), hFa, hsharp))

def CL.cap_bound_lb(+k: Nat, +G: +List<+List<Nat>>, +S: +List<+List<Nat>>,
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, k) == True{} : Bool},
    +hk: {Nat.is_le(2n, k) == True{} : Bool}) ->
  FG.FG.LB(G, S, B.capacity_bound(List.length(&2, +List<Nat>, S), k)):
  +T2 => v2 =>
    NatProof.Nat.is_le_trans(B.capacity_bound(List.length(&2, +List<Nat>, S), k),
      CL.fmin(List.length(&2, +List<Nat>, S), k, k), Tree.cost(T2, S),
      CL.cap_lb(k, List.length(&2, +List<Nat>, S), hk,
        Nat.is_le(List.length(&2, +List<Nat>, S), Nat.add(Nat.mul(1n,
          Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)), {==},
        Nat.is_le(List.length(&2, +List<Nat>, S),
          Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), {==},
        Nat.is_le(List.length(&2, +List<Nat>, S), k), {==}),
      CL.fmin_lb(k, k, T2)(G, S, hS5, nd, hbk, hbk, v2))

def CL.cap_lookup_lb(+d: Nat, +maxk: U32, +c: U32, +gg: U32, a: Array<U32>,
    +m: EV.EV.Tr, +k: U32, +n: U32, +G: +List<+List<Nat>>,
    +S: +List<+List<Nat>>,
    +V: Nat,
    +hV: {V == U32.to_nat(EV.EV.vget(EV.EV.view(H.cap_fill(maxk, c, gg, a)),
                                 S.cap_at(k, n, c, gg))) : Nat},
    +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +hdm: EV.EV.TDepth(d, m),
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)) == True{} : Bool},
    +hmk: {U32.is_lt(maxk, G.caprows()) == True{} : Bool},
    +hc: {U32.is_lt(c, 65536) == True{} : Bool},
    +hklo: {U32.is_le(2, k) == True{} : Bool},
    +hkhi: {U32.is_le(k, maxk) == True{} : Bool},
    +hn: {U32.is_le(n, c) == True{} : Bool},
    +hlen: {List.length(&2, +List<Nat>, S) == U32.to_nat(n) : Nat},
    +hS5: {KU.KU.all_len5(S) == True{} : Bool},
    +nd: {Nat.is_le(Twice.LB.maxMult(S), 1n) == True{} : Bool},
    +hbk: {CL.gb(G, S, U32.to_nat(k)) == True{} : Bool}) ->
  FG.FG.LB(G, S, V):
  +T2 => v2 =>
    +eCT : {U32.to_nat(EV.EV.vget(EV.EV.view(H.cap_fill(maxk, c, gg, a)),
                          S.cap_at(k, n, c, gg)))
            == B.capacity_bound(U32.to_nat(n), U32.to_nat(k)) : Nat} =
      CT.CT.cap_fill_at_nat(d, maxk, c, gg, a, m, k, n, evm, hdm, hlay, hd,
        hfit, hmk, hc, hklo, hkhi, hn)
    +eV : {V == B.capacity_bound(U32.to_nat(n), U32.to_nat(k)) : Nat} =
      Equal.trans(Nat, V,
        U32.to_nat(EV.EV.vget(EV.EV.view(H.cap_fill(maxk, c, gg, a)),
          S.cap_at(k, n, c, gg))),
        B.capacity_bound(U32.to_nat(n), U32.to_nat(k)), hV, eCT)
    +eF : {CL.fmin(U32.to_nat(n), U32.to_nat(k), U32.to_nat(k))
           == CL.fmin(List.length(&2, +List<Nat>, S), U32.to_nat(k),
                U32.to_nat(k)) : Nat} =
      Equal.cong(Nat, Nat,
        z => CL.fmin(z, U32.to_nat(k), U32.to_nat(k)),
        U32.to_nat(n), List.length(&2, +List<Nat>, S),
        Equal.sym(Nat, List.length(&2, +List<Nat>, S), U32.to_nat(n), hlen))
    +h1 : {Nat.is_le(B.capacity_bound(U32.to_nat(n), U32.to_nat(k)),
              CL.fmin(List.length(&2, +List<Nat>, S), U32.to_nat(k),
                U32.to_nat(k))) == True{} : Bool} =
      NatProof.Nat.is_le_eq_r(B.capacity_bound(U32.to_nat(n), U32.to_nat(k)),
        CL.fmin(U32.to_nat(n), U32.to_nat(k), U32.to_nat(k)),
        CL.fmin(List.length(&2, +List<Nat>, S), U32.to_nat(k), U32.to_nat(k)),
        eF,
        CL.cap_lb(U32.to_nat(k), U32.to_nat(n),
          CT.CT.nat_le_of_u32(2, k, hklo),
          Nat.is_le(U32.to_nat(n), Nat.add(Nat.mul(1n,
            Nat.add(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(k)),
              U32.to_nat(k)), 1n)), 1n)), {==},
          Nat.is_le(U32.to_nat(n),
            Nat.add(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(k)),
              U32.to_nat(k)), 1n)), {==},
          Nat.is_le(U32.to_nat(n), U32.to_nat(k)), {==}))
    +h2 : {Nat.is_le(CL.fmin(List.length(&2, +List<Nat>, S), U32.to_nat(k),
                U32.to_nat(k)), Tree.cost(T2, S)) == True{} : Bool} =
      CL.fmin_lb(U32.to_nat(k), U32.to_nat(k), T2)(G, S, hS5, nd, hbk, hbk, v2)
    NatProof.Nat.is_le_trans(V,
      CL.fmin(List.length(&2, +List<Nat>, S), U32.to_nat(k), U32.to_nat(k)),
      Tree.cost(T2, S),
      NatProof.Nat.is_le_eq_l(
        CL.fmin(List.length(&2, +List<Nat>, S), U32.to_nat(k), U32.to_nat(k)),
        B.capacity_bound(U32.to_nat(n), U32.to_nat(k)), V,
        Equal.sym(Nat, V, B.capacity_bound(U32.to_nat(n), U32.to_nat(k)), eV),
        h1),
      h2)

# Two candidates and two classes cost three: one guess splits them, and each
# class of one candidate finishes for one more.
def CL.fmin_r2(+k: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool}) ->
  {CL.fmin(1n+1n, 1n+1n, k) == 3n : Nat}:
  match k:
    case 0n:
      Empty.absurd({CL.fmin(1n+1n, 1n+1n, 0n) == 3n : Nat},
        Logic.Proof.false_ne_true(hk))
    case 1n:
      Empty.absurd({CL.fmin(1n+1n, 1n+1n, 1n) == 3n : Nat},
        Logic.Proof.false_ne_true(hk))
    case 1n+1n+kq:
      {==}

# The `a1 = 0` forest estimate at `r` roots: the running cost stays below the
# sum of the level deficits.
def CL.fgg_lvl_r(+fuel: Nat, +m: Nat, +k: Nat, +r: Nat, +pow: Nat, +cost: Nat,
    done: Bool) ->
  {Nat.is_le(B.forest_g_go(fuel, m, r, k, 0n, pow, cost, done),
             Nat.add(cost, CL.asum(k, m, r, fuel, Nat.mul(pow, k))))
   == True{} : Bool}:
  match fuel:
    case 0n:
      CB.CB.is_le_add_self_r(cost, CL.asum(k, m, r, 0n, Nat.mul(pow, k)))
    case 1n+f:
      match done:
        case True{}:
          CB.CB.is_le_add_self_r(cost,
            CL.asum(k, m, r, Nat.add(1n, f), Nat.mul(pow, k)))
        case False{}:
          +pw : Nat = Nat.mul(pow, k)
          +hx : Nat = Nat.sub(Nat.mul(r, pw), Nat.mul(Nat.sub(pow, 1n), 0n))
          +hx2 : Nat = Nat.sub(Nat.mul(r, Nat.mul(pw, k)),
            Nat.mul(Nat.sub(pw, 1n), 0n))
          +cost2 : Nat = Nat.add(cost, Nat.sub(m, hx))
          +ih : {Nat.is_le(B.forest_g_go(f, m, r, k, 0n, pw, cost2,
                            Nat.is_le(m, hx2)),
                          Nat.add(cost2, CL.asum(k, m, r, f, Nat.mul(pw, k))))
                 == True{} : Bool} =
            CL.fgg_lvl_r(f, m, k, r, pw, cost2, Nat.is_le(m, hx2))
          +ez1 : {Nat.sub(Nat.mul(r, pw), Nat.mul(Nat.sub(pow, 1n), 0n))
                  == Nat.sub(Nat.mul(r, pw), 0n) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.sub(Nat.mul(r, pw), z),
              Nat.mul(Nat.sub(pow, 1n), 0n), 0n,
              CB.CB.mul_zero(Nat.sub(pow, 1n)))
          +eH : {Nat.sub(m, hx) == Nat.sub(m, Nat.mul(r, pw)) : Nat} =
            Equal.trans(Nat, Nat.sub(m, hx),
              Nat.sub(m, Nat.sub(Nat.mul(r, pw), 0n)),
              Nat.sub(m, Nat.mul(r, pw)),
              Equal.cong(Nat, Nat, z => Nat.sub(m, z), hx,
                Nat.sub(Nat.mul(r, pw), 0n), ez1),
              Equal.cong(Nat, Nat, z => Nat.sub(m, z),
                Nat.sub(Nat.mul(r, pw), 0n), Nat.mul(r, pw),
                FT.FT.nat_sub_zero(Nat.mul(r, pw))))
          +eall : {Nat.add(cost2, CL.asum(k, m, r, f, Nat.mul(pw, k)))
                   == Nat.add(cost, Nat.add(Nat.sub(m, Nat.mul(r, pw)),
                        CL.asum(k, m, r, f, Nat.mul(pw, k)))) : Nat} =
            Equal.trans(Nat,
              Nat.add(cost2, CL.asum(k, m, r, f, Nat.mul(pw, k))),
              Nat.add(cost, Nat.add(Nat.sub(m, hx),
                CL.asum(k, m, r, f, Nat.mul(pw, k)))),
              Nat.add(cost, Nat.add(Nat.sub(m, Nat.mul(r, pw)),
                CL.asum(k, m, r, f, Nat.mul(pw, k)))),
              NatProof.NatPrf.add_assoc(cost, Nat.sub(m, hx),
                CL.asum(k, m, r, f, Nat.mul(pw, k))),
              Equal.cong(Nat, Nat,
                z => Nat.add(cost, Nat.add(z,
                  CL.asum(k, m, r, f, Nat.mul(pw, k)))),
                Nat.sub(m, hx), Nat.sub(m, Nat.mul(r, pw)), eH))
          NatProof.Nat.is_le_eq_r(
            B.forest_g_go(f, m, r, k, 0n, pw, cost2, Nat.is_le(m, hx2)),
            Nat.add(cost2, CL.asum(k, m, r, f, Nat.mul(pw, k))),
            Nat.add(cost, CL.asum(k, m, r, Nat.add(1n, f), Nat.mul(pow, k))),
            eall, ih)

# The `a1 = 0` forest estimate at `r` roots is below `2m` plus the level sum.
def CL.forest_g_lvl_r(+m: Nat, +k: Nat, +r: Nat) ->
  {Nat.is_le(B.forest_g(m, r, k, 0n),
             Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, Nat.add(m, 24n), k)))
   == True{} : Bool}:
  +h0 : {Nat.is_le(B.forest_g(m, r, k, 0n),
                   Nat.add(Nat.add(m, Nat.sub(m, 0n)),
                     CL.asum(k, m, r, 24n, Nat.mul(1n, k)))) == True{} : Bool} =
    CL.fgg_lvl_r(24n, m, k, r, 1n, Nat.add(m, Nat.sub(m, 0n)),
      Nat.is_le(m, Nat.mul(r, k)))
  +ehead : {Nat.add(m, Nat.sub(m, 0n)) == Nat.mul(2n, m) : Nat} =
    Equal.trans(Nat, Nat.add(m, Nat.sub(m, 0n)), Nat.add(m, m),
      Nat.mul(2n, m),
      Equal.cong(Nat, Nat, z => Nat.add(m, z), Nat.sub(m, 0n), m,
        FT.FT.nat_sub_zero(m)),
      Equal.sym(Nat, Nat.mul(2n, m), Nat.add(m, m), KU.KU.two_mul_eq_add(m)))
  +e1 : {Nat.add(Nat.add(m, Nat.sub(m, 0n)),
                CL.asum(k, m, r, 24n, Nat.mul(1n, k)))
         == Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, 24n, k)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(m, Nat.sub(m, 0n)),
        CL.asum(k, m, r, 24n, Nat.mul(1n, k))),
      Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, 24n, Nat.mul(1n, k))),
      Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, 24n, k)),
      Equal.cong(Nat, Nat, z => Nat.add(z,
          CL.asum(k, m, r, 24n, Nat.mul(1n, k))),
        Nat.add(m, Nat.sub(m, 0n)), Nat.mul(2n, m), ehead),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, m), z),
        CL.asum(k, m, r, 24n, Nat.mul(1n, k)),
        CL.asum(k, m, r, 24n, k),
        Equal.cong(Nat, Nat, z => CL.asum(k, m, r, 24n, z),
          Nat.mul(1n, k), k, CB.CB.mul_one_l(k))))
  +h1 : {Nat.is_le(B.forest_g(m, r, k, 0n),
                   Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, 24n, k)))
         == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(B.forest_g(m, r, k, 0n),
      Nat.add(Nat.add(m, Nat.sub(m, 0n)),
        CL.asum(k, m, r, 24n, Nat.mul(1n, k))),
      Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, 24n, k)), e1, h0)
  +hal : {Nat.is_le(CL.asum(k, m, r, 24n, k),
                    CL.asum(k, m, r, Nat.add(m, 24n), k)) == True{} : Bool} =
    CL.asum_le_add(k, m, r, m, 24n, k)
  NatProof.Nat.is_le_trans(B.forest_g(m, r, k, 0n),
    Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, 24n, k)),
    Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, Nat.add(m, 24n), k)),
    h1,
    NatProof.Nat.is_le_add_l(CL.asum(k, m, r, 24n, k),
      CL.asum(k, m, r, Nat.add(m, 24n), k), Nat.mul(2n, m), hal))


# The fill loop stays below `2m` once its first level holds every candidate.
def CL.fill_le_2m(+k: Nat, +m: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hmk: {Nat.is_le(m, Nat.mul(r, k)) == True{} : Bool},
    le: Bool, +e: {le == Nat.is_le(m, r) : Bool},
    nx: Bool, +enx: {nx == Nat.is_le(Nat.sub(m, r),
              Nat.mul(r, Nat.sub(k, 1n))) : Bool}) ->
  {Nat.is_le(B.all_candidates_fill(m, r, k), Nat.mul(2n, m))
   == True{} : Bool}:
  match le:
    case True{}:
      +hle : {Nat.is_le(m, r) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_le(m, r), e)
      +eT : {le == True{} : Bool} =
        Equal.trans(Bool, le, Nat.is_le(m, r), True{}, e, hle)
      +hft : {B.all_fill_go(32n, m, 1n, r, 0n, k, le)
              == Nat.add(0n, Nat.mul(m, 1n)) : Nat} =
        CL.fillT(31n, m, 1n, r, 0n, k, le, eT)
      +hopen : {B.all_candidates_fill(m, r, k)
                == B.all_fill_go(32n, m, 1n, r, 0n, k, le) : Nat} =
        Equal.cong(Bool, Nat,
          z => B.all_fill_go(32n, m, 1n, r, 0n, k, z),
          Nat.is_le(m, r), le,
          Equal.trans(Bool, Nat.is_le(m, r), True{}, le, hle,
            Equal.sym(Bool, le, True{}, eT)))
      +h1 : {B.all_candidates_fill(m, r, k) == Nat.mul(m, 1n) : Nat} =
        Equal.trans(Nat, B.all_candidates_fill(m, r, k),
          Nat.add(0n, Nat.mul(m, 1n)), Nat.mul(m, 1n),
          Equal.trans(Nat, B.all_candidates_fill(m, r, k),
            B.all_fill_go(32n, m, 1n, r, 0n, k, le),
            Nat.add(0n, Nat.mul(m, 1n)), hopen, hft),
          {==})
      +e1 : {Nat.mul(m, 1n) == m : Nat} = CB.CB.mul_one(m)
      +hm : {Nat.is_le(m, Nat.mul(2n, m)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(m, Nat.add(m, m), Nat.mul(2n, m),
          Equal.sym(Nat, Nat.mul(2n, m), Nat.add(m, m),
            KU.KU.two_mul_eq_add(m)),
          NatProof.Nat.is_le_add_self_l(m, m))
      NatProof.Nat.is_le_eq_l(Nat.mul(2n, m), m, B.all_candidates_fill(m, r, k),
        Equal.sym(Nat, B.all_candidates_fill(m, r, k), m,
          Equal.trans(Nat, B.all_candidates_fill(m, r, k),
            Nat.mul(m, 1n), m, h1, e1)),
        hm)
    case False{}:
      match nx:
        case True{}:
          +hle : {Nat.is_le(m, r) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_le(m, r), e)
          +hlt : {Nat.is_lt(r, m) == True{} : Bool} =
            CL.lt_of_le_false(m, r, hle)
          +hrm : {Nat.is_le(r, m) == True{} : Bool} =
            NatProof.Nat.is_le_of_lt(r, m, hlt)

          +eF : {le == False{} : Bool} =
            Equal.trans(Bool, le, Nat.is_le(m, r), False{}, e, hle)
          +hopen : {B.all_candidates_fill(m, r, k)
                    == B.all_fill_go(32n, m, 1n, r, 0n, k, le) : Nat} =
            Equal.cong(Bool, Nat,
              z => B.all_fill_go(32n, m, 1n, r, 0n, k, z),
              Nat.is_le(m, r), le,
              Equal.trans(Bool, Nat.is_le(m, r), False{}, le, hle,
                Equal.sym(Bool, le, False{}, eF)))
          +hfs : {B.all_fill_go(32n, m, 1n, r, 0n, k, le)
                  == B.all_fill_go(31n, Nat.sub(m, r), 1n+1n,
                       Nat.mul(r, Nat.sub(k, 1n)), Nat.mul(r, 1n), k, nx) : Nat} =
            CL.fillS(31n, m, 1n, r, 0n, k, le, eF, nx, enx)
          +hft : {B.all_fill_go(31n, Nat.sub(m, r), 1n+1n,
                      Nat.mul(r, Nat.sub(k, 1n)), Nat.mul(r, 1n), k, nx)
                  == Nat.add(Nat.mul(r, 1n),
                       Nat.mul(Nat.sub(m, r), 1n+1n)) : Nat} =
            CL.fillT(30n, Nat.sub(m, r), 1n+1n, Nat.mul(r, Nat.sub(k, 1n)),
              Nat.mul(r, 1n), k, nx, {==})
          +t : Nat = Nat.sub(m, r)
          +er : {Nat.mul(r, 1n) == r : Nat} = CB.CB.mul_one(r)
          +e2 : {Nat.mul(t, 1n+1n) == Nat.add(t, t) : Nat} =
            Equal.trans(Nat, Nat.mul(t, 1n+1n), Nat.mul(1n+1n, t),
              Nat.add(t, t), CB.CB.mul_comm(t, 1n+1n),
              KU.KU.two_mul_eq_add(t))
          +e3 : {Nat.add(r, Nat.mul(t, 1n+1n)) == Nat.add(m, t) : Nat} =
            Equal.trans(Nat, Nat.add(r, Nat.mul(t, 1n+1n)),
              Nat.add(r, Nat.add(t, t)), Nat.add(m, t),
              Equal.cong(Nat, Nat, z => Nat.add(r, z),
                Nat.mul(t, 1n+1n), Nat.add(t, t), e2),
              Equal.trans(Nat, Nat.add(r, Nat.add(t, t)),
                Nat.add(Nat.add(r, t), t), Nat.add(m, t),
                Equal.sym(Nat, Nat.add(Nat.add(r, t), t),
                  Nat.add(r, Nat.add(t, t)),
                  NatProof.NatPrf.add_assoc(r, t, t)),
                Equal.cong(Nat, Nat, z => Nat.add(z, t),
                  Nat.add(r, t), m,
                  Equal.trans(Nat, Nat.add(r, t), Nat.add(t, r), m,
                    NatProof.NatPrf.add_comm(r, t),
                    CL.sub_add_k(m, r, hrm)))))
          +e3r : {Nat.add(Nat.mul(r, 1n), Nat.mul(t, 1n+1n)) == Nat.add(m, t)
                  : Nat} =
            Equal.trans(Nat, Nat.add(Nat.mul(r, 1n), Nat.mul(t, 1n+1n)),
              Nat.add(r, Nat.mul(t, 1n+1n)), Nat.add(m, t),
              Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(t, 1n+1n)),
                Nat.mul(r, 1n), r, er), e3)
          +h1 : {Nat.is_le(Nat.add(Nat.mul(r, 1n), Nat.mul(t, 1n+1n)),
                    Nat.add(m, m)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(Nat.add(m, m),
              Nat.add(m, t), Nat.add(Nat.mul(r, 1n), Nat.mul(t, 1n+1n)),
              Equal.sym(Nat, Nat.add(Nat.mul(r, 1n), Nat.mul(t, 1n+1n)),
                Nat.add(m, t), e3r),
              NatProof.Nat.is_le_add_l(t, m, m, CL.sub_le_self(m, r)))
          +h2 : {Nat.is_le(Nat.add(Nat.mul(r, 1n), Nat.mul(t, 1n+1n)),
                    Nat.mul(2n, m)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(Nat.add(Nat.mul(r, 1n), Nat.mul(t, 1n+1n)),
              Nat.add(m, m), Nat.mul(2n, m),
              Equal.sym(Nat, Nat.mul(2n, m), Nat.add(m, m),
                KU.KU.two_mul_eq_add(m)), h1)
          NatProof.Nat.is_le_eq_l(Nat.mul(2n, m),
            Nat.add(Nat.mul(r, 1n), Nat.mul(t, 1n+1n)),
            B.all_candidates_fill(m, r, k),
            Equal.sym(Nat, B.all_candidates_fill(m, r, k),
              Nat.add(Nat.mul(r, 1n), Nat.mul(t, 1n+1n)),
              Equal.trans(Nat, B.all_candidates_fill(m, r, k),
                Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.sub(m, r), 1n+1n)),
                Nat.add(Nat.mul(r, 1n), Nat.mul(t, 1n+1n)),
                Equal.trans(Nat, B.all_candidates_fill(m, r, k),
                  B.all_fill_go(32n, m, 1n, r, 0n, k, le),
                  Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.sub(m, r), 1n+1n)),
                  hopen,
                  Equal.trans(Nat, B.all_fill_go(32n, m, 1n, r, 0n, k, le),
                    B.all_fill_go(31n, Nat.sub(m, r), 1n+1n,
                      Nat.mul(r, Nat.sub(k, 1n)), Nat.mul(r, 1n), k, nx),
                    Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.sub(m, r), 1n+1n)),
                    hfs, hft)),
                Equal.cong(Nat, Nat,
                  z => Nat.add(Nat.mul(r, 1n), Nat.mul(z, 1n+1n)),
                  Nat.sub(m, r), t, {==}))),
            h2)
        case False{}:
          +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
            NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
          +hle : {Nat.is_le(m, r) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_le(m, r), e)
          +hrm : {Nat.is_le(r, m) == True{} : Bool} =
            NatProof.Nat.is_le_of_lt(r, m, CL.lt_of_le_false(m, r, hle))
          +eF : {le == False{} : Bool} =
            Equal.trans(Bool, le, Nat.is_le(m, r), False{}, e, hle)
          +hopen : {B.all_candidates_fill(m, r, k)
                    == B.all_fill_go(32n, m, 1n, r, 0n, k, le) : Nat} =
            Equal.cong(Bool, Nat,
              z => B.all_fill_go(32n, m, 1n, r, 0n, k, z),
              Nat.is_le(m, r), le,
              Equal.trans(Bool, Nat.is_le(m, r), False{}, le, hle,
                Equal.sym(Bool, le, False{}, eF)))
          +hfs : {B.all_fill_go(32n, m, 1n, r, 0n, k, le)
                  == B.all_fill_go(31n, Nat.sub(m, r), 1n+1n,
                       Nat.mul(r, Nat.sub(k, 1n)), Nat.mul(r, 1n), k, nx) : Nat} =
            CL.fillS(31n, m, 1n, r, 0n, k, le, eF, nx, enx)
          +ef : {Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n)))
                 == False{} : Bool} =
            Equal.trans(Bool,
              Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))),
              nx, False{}, Equal.sym(Bool, nx,
                Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))),
                enx), {==})
          +em : {Nat.mul(r, k) == Nat.add(r, Nat.mul(r, Nat.sub(k, 1n)))
                 : Nat} =
            Equal.trans(Nat, Nat.mul(r, k),
              Nat.mul(r, Nat.add(1n, Nat.sub(k, 1n))),
              Nat.add(r, Nat.mul(r, Nat.sub(k, 1n))),
              Equal.cong(Nat, Nat, z => Nat.mul(r, z), k,
                Nat.add(1n, Nat.sub(k, 1n)),
                Equal.sym(Nat, Nat.add(1n, Nat.sub(k, 1n)), k,
                  CL.one_add_pred(k, hk1))),
              Equal.trans(Nat,
                Nat.mul(r, Nat.add(1n, Nat.sub(k, 1n))),
                Nat.add(Nat.mul(r, 1n), Nat.mul(r, Nat.sub(k, 1n))),
                Nat.add(r, Nat.mul(r, Nat.sub(k, 1n))),
                CB.CB.mul_add(r, 1n, Nat.sub(k, 1n)),
                Equal.cong(Nat, Nat,
                  z => Nat.add(z, Nat.mul(r, Nat.sub(k, 1n))),
                  Nat.mul(r, 1n), r, CB.CB.mul_one(r))))
          +hmk2 : {Nat.is_le(m, Nat.add(r, Nat.mul(r, Nat.sub(k, 1n))))
                   == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(m, Nat.mul(r, k),
              Nat.add(r, Nat.mul(r, Nat.sub(k, 1n))), em, hmk)
          +hcontra : {Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n)))
                      == True{} : Bool} =
            LBS.LBS.sub_le_of_le_add(m, Nat.mul(r, Nat.sub(k, 1n)), r,
              NatProof.Nat.is_le_eq_r(m,
                Nat.add(r, Nat.mul(r, Nat.sub(k, 1n))),
                Nat.add(Nat.mul(r, Nat.sub(k, 1n)), r),
                NatProof.NatPrf.add_comm(r, Nat.mul(r, Nat.sub(k, 1n))),
                hmk2))
          Empty.absurd(
            {Nat.is_le(B.all_candidates_fill(m, r, k), Nat.mul(2n, m))
             == True{} : Bool},
            Logic.Proof.false_ne_true(Equal.trans(Bool, False{},
              Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))),
              True{}, Equal.sym(Bool,
                Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))),
                False{}, ef), hcontra)))

# The fill branch at `r` roots is below the level sum once the first level
# already holds every candidate: there the level sum is zero.
def CL.fill_le_lin_r_k(+k: Nat, +m: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(1n, r) == True{} : Bool},
    +hmk: {Nat.is_le(m, Nat.mul(r, k)) == True{} : Bool},
    le: Bool, +e: {le == Nat.is_le(m, r) : Bool},
    nx: Bool, +enx: {nx == Nat.is_le(Nat.sub(m, r),
              Nat.mul(r, Nat.sub(k, 1n))) : Bool}) ->
  {Nat.is_le(B.all_candidates_fill(m, r, k),
             Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, Nat.add(m, 24n), k)))
   == True{} : Bool}:
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +hsum : {CL.asum(k, m, r, Nat.add(m, 24n), k) == 0n : Nat} =
    CL.asum_zero(k, m, r, Nat.add(m, 24n), k, hmk, hr, hk1)
  NatProof.Nat.is_le_trans(B.all_candidates_fill(m, r, k), Nat.mul(2n, m),
    Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, Nat.add(m, 24n), k)),
    CL.fill_le_2m(k, m, r, hk, hmk, le, e, nx, enx),
    CB.CB.is_le_add_self_r(Nat.mul(2n, m),
      CL.asum(k, m, r, Nat.add(m, 24n), k)))

# The first level of a level sum is already a lower bound.
def CL.asum_ge_first(+k: Nat, +m: Nat, +j: Nat, +fuel: Nat, +pow: Nat,
    +hf: {Nat.is_le(1n, fuel) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(m, Nat.mul(j, pow)), CL.asum(k, m, j, fuel, pow))
   == True{} : Bool}:
  match fuel:
    case 0n:
      Empty.absurd(
        {Nat.is_le(Nat.sub(m, Nat.mul(j, pow)),
           CL.asum(k, m, j, 0n, pow)) == True{} : Bool},
        Logic.Proof.false_ne_true(hf))
    case 1n+f:
      CB.CB.is_le_add_self_r(Nat.sub(m, Nat.mul(j, pow)),
        CL.asum(k, m, j, f, Nat.mul(pow, k)))

# Two subtractions are one: `(a - b) - c = a - (b + c)`.
def CL.sub_sub_add(+a: Nat, +b: Nat, +c: Nat,
    +h: {Nat.is_le(b, a) == True{} : Bool}) ->
  {Nat.sub(Nat.sub(a, b), c) == Nat.sub(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      match b:
        case 0n:
          Equal.trans(Nat, Nat.sub(Nat.sub(1n+ap, 0n), c), Nat.sub(1n+ap, c),
            Nat.sub(1n+ap, Nat.add(0n, c)),
            Equal.cong(Nat, Nat, z => Nat.sub(z, c), Nat.sub(1n+ap, 0n),
              1n+ap, CL.sub_zero_r(1n+ap)), {==})
        case 1n+bp:
          CL.sub_sub_add(ap, bp, c, NatProof.Nat.is_le_succ_inv(bp, ap, h))

# `r*(k-1) + r = r*k`.
def CL.mul_add_pred(+r: Nat, +k: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {Nat.add(Nat.mul(r, Nat.sub(k, 1n)), r) == Nat.mul(r, k) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.mul(r, Nat.sub(k, 1n)), r),
    Nat.add(r, Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(r, k),
    NatProof.NatPrf.add_comm(Nat.mul(r, Nat.sub(k, 1n)), r),
    Equal.sym(Nat, Nat.mul(r, k),
      Nat.add(r, Nat.mul(r, Nat.sub(k, 1n))),
      Equal.trans(Nat, Nat.mul(r, k),
        Nat.mul(r, Nat.add(1n, Nat.sub(k, 1n))),
        Nat.add(r, Nat.mul(r, Nat.sub(k, 1n))),
        Equal.cong(Nat, Nat, z => Nat.mul(r, z), k,
          Nat.add(1n, Nat.sub(k, 1n)),
          Equal.sym(Nat, Nat.add(1n, Nat.sub(k, 1n)), k,
            CL.one_add_pred(k, hk1))),
        Equal.trans(Nat, Nat.mul(r, Nat.add(1n, Nat.sub(k, 1n))),
          Nat.add(Nat.mul(r, 1n), Nat.mul(r, Nat.sub(k, 1n))),
          Nat.add(r, Nat.mul(r, Nat.sub(k, 1n))),
          CB.CB.mul_add(r, 1n, Nat.sub(k, 1n)),
          Equal.cong(Nat, Nat,
            z => Nat.add(z, Nat.mul(r, Nat.sub(k, 1n))),
            Nat.mul(r, 1n), r, CB.CB.mul_one(r))))))

# The third-level running cost is below `2*r*k`:
# `r + 2*r*(k-1) <= 2*r*k`.
def CL.cost3_le(+k: Nat, +r: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), 2n)),
             Nat.mul(2n, Nat.mul(r, k))) == True{} : Bool}:
  +X : Nat = Nat.sub(k, 1n)
  +Y : Nat = Nat.mul(r, X)
  +ec1 : {Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.mul(r, X), 2n))
          == Nat.add(r, Nat.mul(Y, 2n)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(Y, 2n)),
      Nat.mul(r, 1n), r, CB.CB.mul_one(r))
  +ec2 : {Nat.add(r, Nat.mul(Y, 2n)) == Nat.add(r, Nat.add(Y, Y)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(r, z), Nat.mul(Y, 2n), Nat.add(Y, Y),
      Equal.trans(Nat, Nat.mul(Y, 2n), Nat.mul(2n, Y), Nat.add(Y, Y),
        CB.CB.mul_comm(Y, 2n), CL.mul2(Y)))
  +e_cost3 : {Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.mul(r, X), 2n))
              == Nat.add(r, Nat.add(Y, Y)) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.mul(r, X), 2n)),
      Nat.add(r, Nat.mul(Y, 2n)),
      Nat.add(r, Nat.add(Y, Y)), ec1, ec2)
  +e_2rk : {Nat.mul(2n, Nat.mul(r, k))
            == Nat.add(Nat.add(r, Y), Nat.add(r, Y)) : Nat} =
    Equal.trans(Nat, Nat.mul(2n, Nat.mul(r, k)),
      Nat.add(Nat.mul(r, k), Nat.mul(r, k)),
      Nat.add(Nat.add(r, Y), Nat.add(r, Y)),
      CL.mul2(Nat.mul(r, k)),
      Equal.cong(Nat, Nat, z => Nat.add(z, z), Nat.mul(r, k),
        Nat.add(r, Y),
        Equal.trans(Nat, Nat.mul(r, k),
          Nat.add(Nat.mul(r, 1n), Nat.mul(r, X)), Nat.add(r, Y),
          Equal.trans(Nat, Nat.mul(r, k),
            Nat.mul(r, Nat.add(1n, X)),
            Nat.add(Nat.mul(r, 1n), Nat.mul(r, X)),
            Equal.cong(Nat, Nat, z => Nat.mul(r, z), k,
              Nat.add(1n, X), Equal.sym(Nat, Nat.add(1n, X), k,
                CL.one_add_pred(k, hk1))),
            CB.CB.mul_add(r, 1n, X)),
          Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(r, X)),
            Nat.mul(r, 1n), r, CB.CB.mul_one(r)))))
  NatProof.Nat.is_le_eq_l(Nat.mul(2n, Nat.mul(r, k)), Nat.add(r, Nat.add(Y, Y)),
    Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.mul(r, X), 2n)),
    Equal.sym(Nat,
      Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.mul(r, X), 2n)),
      Nat.add(r, Nat.add(Y, Y)), e_cost3),
    NatProof.Nat.is_le_eq_r(Nat.add(r, Nat.add(Y, Y)),
      Nat.add(Nat.add(r, r), Nat.add(Y, Y)),
      Nat.mul(2n, Nat.mul(r, k)),
      Equal.trans(Nat, Nat.add(Nat.add(r, r), Nat.add(Y, Y)),
        Nat.add(Nat.add(r, Y), Nat.add(r, Y)),
        Nat.mul(2n, Nat.mul(r, k)),
        CB.CB.add4(r, r, Y, Y),
        Equal.sym(Nat, Nat.mul(2n, Nat.mul(r, k)),
          Nat.add(Nat.add(r, Y), Nat.add(r, Y)), e_2rk)),
      NatProof.Nat.is_le_add_r(r, Nat.add(r, r), Nat.add(Y, Y),
        CB.CB.is_le_add_self_r(r, r))))


# `p + (q + s) = (p + s) + q`.
def CL.add_rotate(+p: Nat, +q: Nat, +s: Nat) ->
  {Nat.add(p, Nat.add(q, s)) == Nat.add(Nat.add(p, s), q) : Nat}:
  Equal.trans(Nat, Nat.add(p, Nat.add(q, s)), Nat.add(p, Nat.add(s, q)),
    Nat.add(Nat.add(p, s), q),
    Equal.cong(Nat, Nat, z => Nat.add(p, z), Nat.add(q, s), Nat.add(s, q),
      NatProof.NatPrf.add_comm(q, s)),
    Equal.sym(Nat, Nat.add(Nat.add(p, s), q), Nat.add(p, Nat.add(s, q)),
      NatProof.NatPrf.add_assoc(p, s, q)))

# The fill branch when the loop runs two levels and stops at the third.
def CL.fill_le_3m(+k: Nat, +m: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(1n, r) == True{} : Bool},
    +hlt: {Nat.is_lt(Nat.mul(r, k), m) == True{} : Bool},
    +hm3: {Nat.is_le(m, Nat.add(Nat.mul(r, k),
              Nat.mul(r, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n)))))
            == True{} : Bool},
    le: Bool, +e: {le == Nat.is_le(m, r) : Bool},
    nx: Bool, +enx: {nx == Nat.is_le(Nat.sub(m, r),
              Nat.mul(r, Nat.sub(k, 1n))) : Bool},
    nx2: Bool, +enx2: {nx2 == Nat.is_le(Nat.sub(Nat.sub(m, r),
              Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)),
              Nat.sub(k, 1n))) : Bool}) ->
  {Nat.is_le(B.all_candidates_fill(m, r, k),
             Nat.add(Nat.mul(2n, m), Nat.sub(m, Nat.mul(r, k))))
   == True{} : Bool}:
  match le:
    case True{}:
      +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
      +hrk : {Nat.is_le(r, Nat.mul(r, k)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(Nat.mul(r, k), Nat.mul(r, 1n), r,
          CB.CB.mul_one(r), CB.CB.is_le_mul_r(1n, k, r, hk1))
      +hle : {Nat.is_le(m, r) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_le(m, r), e)
      +hmk : {Nat.is_le(m, Nat.mul(r, k)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(m, r, Nat.mul(r, k), hle, hrk)
      NatProof.Nat.is_le_trans(B.all_candidates_fill(m, r, k),
        Nat.mul(2n, m),
        Nat.add(Nat.mul(2n, m), Nat.sub(m, Nat.mul(r, k))),
        CL.fill_le_2m(k, m, r, hk, hmk, le, e, nx, enx),
        CB.CB.is_le_add_self_r(Nat.mul(2n, m), Nat.sub(m, Nat.mul(r, k))))
    case False{}:
      match nx:
        case True{}:
          +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
            NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
          +hrk : {Nat.is_le(r, Nat.mul(r, k)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(Nat.mul(r, k), Nat.mul(r, 1n), r,
              CB.CB.mul_one(r), CB.CB.is_le_mul_r(1n, k, r, hk1))
          +hrl : {Nat.is_le(r, m) == True{} : Bool} =
            NatProof.Nat.is_le_trans(r, Nat.mul(r, k), m, hrk,
              NatProof.Nat.is_le_of_lt(Nat.mul(r, k), m, hlt))
          +hnx : {Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n)))
                  == True{} : Bool} =
            Equal.sym(Bool, True{},
              Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), enx)
          +hmr : {Nat.add(Nat.sub(m, r), r) == m : Nat} =
            CL.sub_add_k(m, r, hrl)
          +hadd : {Nat.is_le(Nat.add(Nat.sub(m, r), r),
                       Nat.add(Nat.mul(r, Nat.sub(k, 1n)), r)) == True{}
                   : Bool} =
            CB.CB.is_le_add(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n)),
              r, r, hnx, NatProof.Nat.is_le_refl(r))
          +emk : {Nat.add(Nat.mul(r, Nat.sub(k, 1n)), r) == Nat.mul(r, k)
                  : Nat} =
            CL.mul_add_pred(r, k, hk1)
          +hmk : {Nat.is_le(m, Nat.mul(r, k)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(Nat.mul(r, k), Nat.add(Nat.sub(m, r), r),
              m, hmr, NatProof.Nat.is_le_eq_r(Nat.add(Nat.sub(m, r), r),
                Nat.add(Nat.mul(r, Nat.sub(k, 1n)), r), Nat.mul(r, k),
                emk, hadd))
          NatProof.Nat.is_le_trans(B.all_candidates_fill(m, r, k),
            Nat.mul(2n, m),
            Nat.add(Nat.mul(2n, m), Nat.sub(m, Nat.mul(r, k))),
            CL.fill_le_2m(k, m, r, hk, hmk, le, e, nx, enx),
            CB.CB.is_le_add_self_r(Nat.mul(2n, m),
              Nat.sub(m, Nat.mul(r, k))))
        case False{}:
          match nx2:
            case True{}:
              +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
                NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
              +hrk : {Nat.is_le(r, Nat.mul(r, k)) == True{} : Bool} =
                NatProof.Nat.is_le_eq_l(Nat.mul(r, k), Nat.mul(r, 1n), r,
                  CB.CB.mul_one(r), CB.CB.is_le_mul_r(1n, k, r, hk1))
              +hrl : {Nat.is_le(r, m) == True{} : Bool} =
                NatProof.Nat.is_le_trans(r, Nat.mul(r, k), m, hrk,
                  NatProof.Nat.is_le_of_lt(Nat.mul(r, k), m, hlt))
              +hrkm : {Nat.is_le(Nat.mul(r, k), m) == True{} : Bool} =
                NatProof.Nat.is_le_of_lt(Nat.mul(r, k), m, hlt)
              +hX : Nat = Nat.sub(k, 1n)
              +hle : {Nat.is_le(m, r) == False{} : Bool} =
                Equal.sym(Bool, False{}, Nat.is_le(m, r), e)
              +hnxF : {Nat.is_le(Nat.sub(m, r), Nat.mul(r, hX)) == False{}
                       : Bool} =
                Equal.sym(Bool, False{},
                  Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), enx)
              +rem3 : Nat = Nat.sub(Nat.sub(m, r), Nat.mul(r, hX))
              +cap3 : Nat = Nat.mul(Nat.mul(r, hX), hX)
              +cost3 : Nat = Nat.add(Nat.mul(r, 1n),
                Nat.mul(Nat.mul(r, hX), 2n))
              +hnx2T : {Nat.is_le(rem3, cap3) == True{} : Bool} =
                Equal.sym(Bool, True{}, Nat.is_le(Nat.sub(Nat.sub(m, r),
                  Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r,
                  Nat.sub(k, 1n)), Nat.sub(k, 1n))), enx2)
              +eF : {le == False{} : Bool} =
                Equal.trans(Bool, le, Nat.is_le(m, r), False{}, e, hle)
              +eF2 : {nx == False{} : Bool} =
                Equal.trans(Bool, nx, Nat.is_le(Nat.sub(m, r), Nat.mul(r, hX)),
                  False{}, enx, hnxF)
              +eT2 : {nx2 == True{} : Bool} =
                Equal.trans(Bool, nx2, Nat.is_le(rem3, cap3), True{},
                  enx2, hnx2T)
              +hopen : {B.all_candidates_fill(m, r, k)
                        == B.all_fill_go(32n, m, 1n, r, 0n, k, le) : Nat} =
                Equal.cong(Bool, Nat,
                  z => B.all_fill_go(32n, m, 1n, r, 0n, k, z),
                  Nat.is_le(m, r), le,
                  Equal.trans(Bool, Nat.is_le(m, r), False{}, le, hle,
                    Equal.sym(Bool, le, False{}, eF)))
              +hfs1 : {B.all_fill_go(32n, m, 1n, r, 0n, k, le)
                       == B.all_fill_go(31n, Nat.sub(m, r), 2n,
                            Nat.mul(r, hX), Nat.mul(r, 1n), k, nx) : Nat} =
                CL.fillS(31n, m, 1n, r, 0n, k, le, eF, nx, enx)
              +hfs2 : {B.all_fill_go(31n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
                            Nat.mul(r, 1n), k, nx)
                       == B.all_fill_go(30n, rem3, 3n, cap3, cost3, k, nx2)
                       : Nat} =
                CL.fillS(30n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
                  Nat.mul(r, 1n), k, nx, eF2, nx2, enx2)
              +hft : {B.all_fill_go(30n, rem3, 3n, cap3, cost3, k, nx2)
                      == Nat.add(cost3, Nat.mul(rem3, 3n)) : Nat} =
                CL.fillT(29n, rem3, 3n, cap3, cost3, k, nx2, eT2)
              +hval : {B.all_candidates_fill(m, r, k)
                       == Nat.add(cost3, Nat.mul(rem3, 3n)) : Nat} =
                Equal.trans(Nat, B.all_candidates_fill(m, r, k),
                  B.all_fill_go(32n, m, 1n, r, 0n, k, le),
                  Nat.add(cost3, Nat.mul(rem3, 3n)), hopen,
                  Equal.trans(Nat, B.all_fill_go(32n, m, 1n, r, 0n, k, le),
                    B.all_fill_go(31n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
                      Nat.mul(r, 1n), k, nx),
                    Nat.add(cost3, Nat.mul(rem3, 3n)), hfs1,
                    Equal.trans(Nat, B.all_fill_go(31n, Nat.sub(m, r), 2n,
                        Nat.mul(r, hX), Nat.mul(r, 1n), k, nx),
                      B.all_fill_go(30n, rem3, 3n, cap3, cost3, k, nx2),
                      Nat.add(cost3, Nat.mul(rem3, 3n)), hfs2, hft)))
              +hq : {rem3 == Nat.sub(m, Nat.mul(r, k)) : Nat} =
                Equal.trans(Nat, rem3, Nat.sub(m, Nat.add(r, Nat.mul(r, hX))),
                  Nat.sub(m, Nat.mul(r, k)),
                  CL.sub_sub_add(m, r, Nat.mul(r, hX), hrl),
                  Equal.cong(Nat, Nat, z => Nat.sub(m, z),
                    Nat.add(r, Nat.mul(r, hX)), Nat.mul(r, k),
                    Equal.trans(Nat, Nat.add(r, Nat.mul(r, hX)),
                      Nat.add(Nat.mul(r, hX), r), Nat.mul(r, k),
                      NatProof.NatPrf.add_comm(r, Nat.mul(r, hX)),
                      CL.mul_add_pred(r, k, hk1))))
              +hq2 : {Nat.add(rem3, Nat.mul(r, k)) == m : Nat} =
                Equal.trans(Nat, Nat.add(rem3, Nat.mul(r, k)),
                  Nat.add(Nat.sub(m, Nat.mul(r, k)), Nat.mul(r, k)), m,
                  Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(r, k)),
                    rem3, Nat.sub(m, Nat.mul(r, k)), hq),
                  CL.sub_add_k(m, Nat.mul(r, k), hrkm))
              +hcost : {Nat.is_le(cost3, Nat.mul(2n, Nat.mul(r, k)))
                        == True{} : Bool} =
                CL.cost3_le(k, r, hk1)
              +ha : {Nat.is_le(Nat.add(cost3, Nat.mul(rem3, 3n)),
                        Nat.add(Nat.mul(2n, Nat.mul(r, k)),
                          Nat.mul(rem3, 3n))) == True{} : Bool} =
                NatProof.Nat.is_le_add_r(cost3, Nat.mul(2n, Nat.mul(r, k)),
                  Nat.mul(rem3, 3n), hcost)
              +e2q : {Nat.mul(rem3, 3n) == Nat.add(rem3, Nat.mul(2n, rem3))
                      : Nat} =
                Equal.trans(Nat, Nat.mul(rem3, 3n), Nat.mul(3n, rem3),
                  Nat.add(rem3, Nat.mul(2n, rem3)),
                  CB.CB.mul_comm(rem3, 3n), {==})
              +hb_eq : {Nat.add(Nat.mul(2n, Nat.mul(r, k)),
                          Nat.mul(rem3, 3n))
                        == Nat.add(Nat.mul(2n, m), rem3) : Nat} =
                Equal.trans(Nat,
                  Nat.add(Nat.mul(2n, Nat.mul(r, k)), Nat.mul(rem3, 3n)),
                  Nat.add(Nat.mul(2n, Nat.mul(r, k)),
                    Nat.add(rem3, Nat.mul(2n, rem3))),
                  Nat.add(Nat.mul(2n, m), rem3),
                  Equal.cong(Nat, Nat,
                    z => Nat.add(Nat.mul(2n, Nat.mul(r, k)), z),
                    Nat.mul(rem3, 3n), Nat.add(rem3, Nat.mul(2n, rem3)), e2q),
                  Equal.trans(Nat,
                    Nat.add(Nat.mul(2n, Nat.mul(r, k)),
                      Nat.add(rem3, Nat.mul(2n, rem3))),
                    Nat.add(Nat.add(Nat.mul(2n, Nat.mul(r, k)),
                        Nat.mul(2n, rem3)), rem3),
                    Nat.add(Nat.mul(2n, m), rem3),
                    CL.add_rotate(Nat.mul(2n, Nat.mul(r, k)), rem3,
                      Nat.mul(2n, rem3)),
                    Equal.cong(Nat, Nat, z => Nat.add(z, rem3),
                      Nat.add(Nat.mul(2n, Nat.mul(r, k)), Nat.mul(2n, rem3)),
                      Nat.mul(2n, m),
                      Equal.sym(Nat, Nat.mul(2n, m),
                        Nat.add(Nat.mul(2n, Nat.mul(r, k)), Nat.mul(2n, rem3)),
                        Equal.trans(Nat, Nat.mul(2n, m),
                          Nat.mul(2n, Nat.add(Nat.mul(r, k), rem3)),
                          Nat.add(Nat.mul(2n, Nat.mul(r, k)),
                            Nat.mul(2n, rem3)),
                          Equal.cong(Nat, Nat, z => Nat.mul(2n, z), m,
                            Nat.add(Nat.mul(r, k), rem3),
                            Equal.sym(Nat, Nat.add(Nat.mul(r, k), rem3), m,
                              Equal.trans(Nat, Nat.add(Nat.mul(r, k), rem3),
                                Nat.add(rem3, Nat.mul(r, k)), m,
                                NatProof.NatPrf.add_comm(Nat.mul(r, k), rem3),
                                hq2))),
                          CB.CB.mul_add(2n, Nat.mul(r, k), rem3))))))
              +h1 : {Nat.is_le(Nat.add(cost3, Nat.mul(rem3, 3n)),
                       Nat.add(Nat.mul(2n, m), rem3)) == True{} : Bool} =
                NatProof.Nat.is_le_eq_r(
                  Nat.add(cost3, Nat.mul(rem3, 3n)),
                  Nat.add(Nat.mul(2n, Nat.mul(r, k)), Nat.mul(rem3, 3n)),
                  Nat.add(Nat.mul(2n, m), rem3), hb_eq, ha)
              NatProof.Nat.is_le_trans(B.all_candidates_fill(m, r, k),
                Nat.add(cost3, Nat.mul(rem3, 3n)),
                Nat.add(Nat.mul(2n, m), Nat.sub(m, Nat.mul(r, k))),
                NatProof.Nat.is_le_eq_r(B.all_candidates_fill(m, r, k),
                  B.all_candidates_fill(m, r, k),
                  Nat.add(cost3, Nat.mul(rem3, 3n)), hval,
                  NatProof.Nat.is_le_refl(B.all_candidates_fill(m, r, k))),
                NatProof.Nat.is_le_trans(Nat.add(cost3, Nat.mul(rem3, 3n)),
                  Nat.add(Nat.mul(2n, m), rem3),
                  Nat.add(Nat.mul(2n, m), Nat.sub(m, Nat.mul(r, k))),
                  h1,
                  NatProof.Nat.is_le_eq_r(Nat.add(Nat.mul(2n, m), rem3),
                    Nat.add(Nat.mul(2n, m), rem3),
                    Nat.add(Nat.mul(2n, m), Nat.sub(m, Nat.mul(r, k))),
                    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, m), z),
                      rem3, Nat.sub(m, Nat.mul(r, k)), hq),
                    NatProof.Nat.is_le_refl(Nat.add(Nat.mul(2n, m), rem3)))))
            case False{}:
              +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
                NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
              +hrk : {Nat.is_le(r, Nat.mul(r, k)) == True{} : Bool} =
                NatProof.Nat.is_le_eq_l(Nat.mul(r, k), Nat.mul(r, 1n), r,
                  CB.CB.mul_one(r), CB.CB.is_le_mul_r(1n, k, r, hk1))
              +hrkm : {Nat.is_le(Nat.mul(r, k), m) == True{} : Bool} =
                NatProof.Nat.is_le_of_lt(Nat.mul(r, k), m, hlt)
              +hX : Nat = Nat.sub(k, 1n)
              +rem3 : Nat = Nat.sub(Nat.sub(m, r), Nat.mul(r, hX))
              +cap3 : Nat = Nat.mul(Nat.mul(r, hX), hX)
              +hq : {rem3 == Nat.sub(m, Nat.mul(r, k)) : Nat} =
                Equal.trans(Nat, rem3, Nat.sub(m, Nat.add(r, Nat.mul(r, hX))),
                  Nat.sub(m, Nat.mul(r, k)),
                  CL.sub_sub_add(m, r, Nat.mul(r, hX),
                    NatProof.Nat.is_le_trans(r, Nat.mul(r, k), m, hrk,
                      hrkm)),
                  Equal.cong(Nat, Nat, z => Nat.sub(m, z),
                    Nat.add(r, Nat.mul(r, hX)), Nat.mul(r, k),
                    Equal.trans(Nat, Nat.add(r, Nat.mul(r, hX)),
                      Nat.add(Nat.mul(r, hX), r), Nat.mul(r, k),
                      NatProof.NatPrf.add_comm(r, Nat.mul(r, hX)),
                      CL.mul_add_pred(r, k, hk1))))
              +hnx2F : {Nat.is_le(rem3, cap3) == False{} : Bool} =
                Equal.sym(Bool, False{}, Nat.is_le(Nat.sub(Nat.sub(m, r),
                  Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r,
                  Nat.sub(k, 1n)), Nat.sub(k, 1n))), enx2)
              +hlt2 : {Nat.is_lt(cap3, rem3) == True{} : Bool} =
                CL.lt_of_le_false(rem3, cap3, hnx2F)
              +hle_s : {Nat.is_le(Nat.add(cap3, 1n), rem3) == True{} : Bool} =
                CL.le_succ_of_lt(cap3, rem3, hlt2)
              +hle_s2 : {Nat.is_le(Nat.add(Nat.add(cap3, 1n), Nat.mul(r, k)),
                         Nat.add(rem3, Nat.mul(r, k))) == True{} : Bool} =
                NatProof.Nat.is_le_add_r(Nat.add(cap3, 1n), rem3,
                  Nat.mul(r, k), hle_s)
              +hq2 : {Nat.add(rem3, Nat.mul(r, k)) == m : Nat} =
                Equal.trans(Nat, Nat.add(rem3, Nat.mul(r, k)),
                  Nat.add(Nat.sub(m, Nat.mul(r, k)), Nat.mul(r, k)), m,
                  Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(r, k)),
                    rem3, Nat.sub(m, Nat.mul(r, k)), hq),
                  CL.sub_add_k(m, Nat.mul(r, k), hrkm))
              +hm3a : {Nat.is_le(m, Nat.add(Nat.mul(r, k), cap3)) == True{}
                       : Bool} =
                NatProof.Nat.is_le_eq_r(m,
                  Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(hX, hX))),
                  Nat.add(Nat.mul(r, k), cap3),
                  Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(r, k), z),
                    Nat.mul(r, Nat.mul(hX, hX)), Nat.mul(Nat.mul(r, hX), hX),
                    Equal.sym(Nat, Nat.mul(Nat.mul(r, hX), hX),
                      Nat.mul(r, Nat.mul(hX, hX)),
                      KU.KU.mul_assoc(r, hX, hX))),
                  hm3)
              +hle_m : {Nat.is_le(Nat.add(Nat.add(cap3, 1n), Nat.mul(r, k)),
                         m) == True{} : Bool} =
                NatProof.Nat.is_le_eq_r(
                  Nat.add(Nat.add(cap3, 1n), Nat.mul(r, k)),
                  Nat.add(rem3, Nat.mul(r, k)), m, hq2, hle_s2)
              +eZ : {Nat.add(Nat.add(cap3, 1n), Nat.mul(r, k))
                     == Nat.add(Nat.add(Nat.mul(r, k), cap3), 1n) : Nat} =
                Equal.trans(Nat, Nat.add(Nat.add(cap3, 1n), Nat.mul(r, k)),
                  Nat.add(cap3, Nat.add(1n, Nat.mul(r, k))),
                  Nat.add(Nat.add(Nat.mul(r, k), cap3), 1n),
                  NatProof.NatPrf.add_assoc(cap3, 1n, Nat.mul(r, k)),
                  Equal.trans(Nat, Nat.add(cap3, Nat.add(1n, Nat.mul(r, k))),
                    Nat.add(cap3, Nat.add(Nat.mul(r, k), 1n)),
                    Nat.add(Nat.add(Nat.mul(r, k), cap3), 1n),
                    Equal.cong(Nat, Nat, z => Nat.add(cap3, z),
                      Nat.add(1n, Nat.mul(r, k)),
                      Nat.add(Nat.mul(r, k), 1n),
                      NatProof.NatPrf.add_comm(1n, Nat.mul(r, k))),
                    Equal.trans(Nat,
                      Nat.add(cap3, Nat.add(Nat.mul(r, k), 1n)),
                      Nat.add(Nat.add(cap3, Nat.mul(r, k)), 1n),
                      Nat.add(Nat.add(Nat.mul(r, k), cap3), 1n),
                      Equal.sym(Nat, Nat.add(Nat.add(cap3, Nat.mul(r, k)), 1n),
                        Nat.add(cap3, Nat.add(Nat.mul(r, k), 1n)),
                        NatProof.NatPrf.add_assoc(cap3, Nat.mul(r, k), 1n)),
                      Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
                        Nat.add(cap3, Nat.mul(r, k)),
                        Nat.add(Nat.mul(r, k), cap3),
                        NatProof.NatPrf.add_comm(cap3, Nat.mul(r, k))))))
              +hZ : {Nat.is_le(Nat.add(Nat.add(Nat.mul(r, k), cap3), 1n),
                       Nat.add(Nat.mul(r, k), cap3)) == True{} : Bool} =
                NatProof.Nat.is_le_eq_l(Nat.add(Nat.mul(r, k), cap3),
                  Nat.add(Nat.add(cap3, 1n), Nat.mul(r, k)),
                  Nat.add(Nat.add(Nat.mul(r, k), cap3), 1n),
                  eZ,
                  NatProof.Nat.is_le_trans(
                    Nat.add(Nat.add(cap3, 1n), Nat.mul(r, k)), m,
                    Nat.add(Nat.mul(r, k), cap3), hle_m, hm3a))
              Empty.absurd(
                {Nat.is_le(B.all_candidates_fill(m, r, k),
                   Nat.add(Nat.mul(2n, m), Nat.sub(m, Nat.mul(r, k))))
                 == True{} : Bool},
                Logic.Proof.false_ne_true(
                  Equal.trans(Bool, False{},
                    Nat.is_le(Nat.add(Nat.add(Nat.mul(r, k), cap3), 1n),
                      Nat.add(Nat.mul(r, k), cap3)),
                    True{},
                    Equal.sym(Bool,
                      Nat.is_le(Nat.add(Nat.add(Nat.mul(r, k), cap3), 1n),
                        Nat.add(Nat.mul(r, k), cap3)),
                      False{},
                      CL.le_false_of_lt(Nat.add(Nat.mul(r, k), cap3),
                        Nat.add(Nat.add(Nat.mul(r, k), cap3), 1n),
                        CB.CB.lt_add_one(Nat.add(Nat.mul(r, k), cap3)))),
                    hZ)))

# `a < b` and `b <= a` cannot both hold.
def CL.lt_le_absurd(+a: Nat, +b: Nat,
    +hlt: {Nat.is_lt(a, b) == True{} : Bool},
    +hle: {Nat.is_le(b, a) == True{} : Bool}) -> Empty:
  +hs : {Nat.is_le(Nat.add(a, 1n), b) == True{} : Bool} =
    CL.le_succ_of_lt(a, b, hlt)
  +h1 : {Nat.is_le(Nat.add(a, 1n), a) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(a, 1n), b, a, hs, hle)
  +hf : {Nat.is_le(Nat.add(a, 1n), a) == False{} : Bool} =
    CL.le_false_of_lt(a, Nat.add(a, 1n), CB.CB.lt_add_one(a))
  Logic.Proof.false_ne_true(Equal.trans(Bool, False{},
    Nat.is_le(Nat.add(a, 1n), a), True{},
    Equal.sym(Bool, Nat.is_le(Nat.add(a, 1n), a), False{}, hf), h1))

# The fourth-level value at the single point `m = r*s_3 + 1`, given the four
# decisions of the fill loop.
def CL.fill4_value(+k: Nat, +m: Nat, +r: Nat,
    +hm4: {m == Nat.add(Nat.mul(r, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)),
              1n) : Nat},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    le: Bool, +e: {le == Nat.is_le(m, r) : Bool}, +ef1: {le == False{} : Bool},
    nx: Bool, +enx: {nx == Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))) : Bool},
    +ef2: {nx == False{} : Bool},
    nx2: Bool, +enx2: {nx2 == Nat.is_le(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))) : Bool},
    +ef3: {nx2 == False{} : Bool},
    nx3: Bool, +enx3: {nx3 == Nat.is_le(Nat.sub(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))), Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), Nat.sub(k, 1n))) : Bool},
    +et3: {nx3 == True{} : Bool}) ->
  {B.all_candidates_fill(m, r, k)
   == Nat.add(Nat.add(Nat.add(Nat.mul(r, 1n),
          Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), 2n)),
        Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 3n)), 4n)
   : Nat}:
  +hX : Nat = Nat.sub(k, 1n)
  +cap3 : Nat = Nat.mul(Nat.mul(r, hX), hX)
  +cost3 : Nat = Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.mul(r, hX), 2n))
  +rem3 : Nat = Nat.sub(Nat.sub(m, r), Nat.mul(r, hX))
  +rem4 : Nat = Nat.sub(rem3, cap3)
  +cap4 : Nat = Nat.mul(cap3, hX)
  +cost4 : Nat = Nat.add(cost3, Nat.mul(cap3, 3n))
  +h1a : {B.all_candidates_fill(m, r, k)
          == B.all_fill_go(32n, m, 1n, r, 0n, k, le) : Nat} =
    Equal.cong(Bool, Nat,
      z => B.all_fill_go(32n, m, 1n, r, 0n, k, z),
      Nat.is_le(m, r), le, Equal.sym(Bool, le, Nat.is_le(m, r), e))
  +h1b : {B.all_fill_go(32n, m, 1n, r, 0n, k, le)
          == B.all_fill_go(31n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
               Nat.mul(r, 1n), k, Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n)))) : Nat} =
    CL.fillS(31n, m, 1n, r, 0n, k, le, ef1, Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), {==})
  +h1 : {B.all_candidates_fill(m, r, k)
         == B.all_fill_go(31n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
              Nat.mul(r, 1n), k, nx) : Nat} =
    Equal.trans(Nat, B.all_candidates_fill(m, r, k),
      B.all_fill_go(32n, m, 1n, r, 0n, k, le),
      B.all_fill_go(31n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
        Nat.mul(r, 1n), k, nx), h1a,
      Equal.trans(Nat, B.all_fill_go(32n, m, 1n, r, 0n, k, le),
        B.all_fill_go(31n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
          Nat.mul(r, 1n), k, Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n)))),
        B.all_fill_go(31n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
          Nat.mul(r, 1n), k, nx), h1b,
        Equal.cong(Bool, Nat,
          z => B.all_fill_go(31n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
            Nat.mul(r, 1n), k, z),
          Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), nx, Equal.sym(Bool, nx, Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), enx))))
  +h2 : {B.all_fill_go(31n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
           Nat.mul(r, 1n), k, nx)
         == B.all_fill_go(30n, rem3, 3n, cap3, cost3, k, Nat.is_le(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)))) : Nat} =
    CL.fillS(30n, Nat.sub(m, r), 2n, Nat.mul(r, hX), Nat.mul(r, 1n), k,
      nx, ef2, Nat.is_le(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))), {==})
  +h2t : {B.all_fill_go(31n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
            Nat.mul(r, 1n), k, nx)
          == B.all_fill_go(30n, rem3, 3n, cap3, cost3, k, nx2) : Nat} =
    Equal.trans(Nat,
      B.all_fill_go(31n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
        Nat.mul(r, 1n), k, nx),
      B.all_fill_go(30n, rem3, 3n, cap3, cost3, k, Nat.is_le(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)))),
      B.all_fill_go(30n, rem3, 3n, cap3, cost3, k, nx2), h2,
      Equal.cong(Bool, Nat, z => B.all_fill_go(30n, rem3, 3n, cap3, cost3, k, z),
        Nat.is_le(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))), nx2, Equal.sym(Bool, nx2, Nat.is_le(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))), enx2)))
  +h3 : {B.all_fill_go(30n, rem3, 3n, cap3, cost3, k, nx2)
         == B.all_fill_go(29n, rem4, 4n, cap4, cost4, k,
              Nat.is_le(Nat.sub(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))), Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), Nat.sub(k, 1n)))) : Nat} =
    CL.fillS(29n, rem3, 3n, cap3, cost3, k, nx2, ef3, Nat.is_le(Nat.sub(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))), Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), Nat.sub(k, 1n))), {==})
  +h4 : {B.all_fill_go(29n, rem4, 4n, cap4, cost4, k, nx3)
         == Nat.add(cost4, Nat.mul(rem4, 4n)) : Nat} =
    CL.fillT(28n, rem4, 4n, cap4, cost4, k, nx3, et3)
  +hval : {B.all_candidates_fill(m, r, k)
           == Nat.add(cost4, Nat.mul(rem4, 4n)) : Nat} =
    Equal.trans(Nat, B.all_candidates_fill(m, r, k),
      B.all_fill_go(31n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
        Nat.mul(r, 1n), k, nx),
      Nat.add(cost4, Nat.mul(rem4, 4n)), h1,
      Equal.trans(Nat, B.all_fill_go(31n, Nat.sub(m, r), 2n, Nat.mul(r, hX),
          Nat.mul(r, 1n), k, nx),
        B.all_fill_go(30n, rem3, 3n, cap3, cost3, k, nx2),
        Nat.add(cost4, Nat.mul(rem4, 4n)), h2t,
        Equal.trans(Nat, B.all_fill_go(30n, rem3, 3n, cap3, cost3, k, nx2),
          B.all_fill_go(29n, rem4, 4n, cap4, cost4, k, Nat.is_le(Nat.sub(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))), Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), Nat.sub(k, 1n)))),
          Nat.add(cost4, Nat.mul(rem4, 4n)), h3,
          Equal.trans(Nat, B.all_fill_go(29n, rem4, 4n, cap4, cost4, k,
              Nat.is_le(Nat.sub(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))), Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), Nat.sub(k, 1n)))),
            B.all_fill_go(29n, rem4, 4n, cap4, cost4, k, nx3),
            Nat.add(cost4, Nat.mul(rem4, 4n)),
            Equal.cong(Bool, Nat,
              z => B.all_fill_go(29n, rem4, 4n, cap4, cost4, k, z),
              Nat.is_le(Nat.sub(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))), Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), Nat.sub(k, 1n))), nx3,
              Equal.sym(Bool, nx3,
                Nat.is_le(Nat.sub(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))), Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), Nat.sub(k, 1n))), enx3)),
            h4))))
  +S : Nat = Nat.sub(Nat.mul(k, k), k)
  +s3 : Nat = Nat.add(S, 1n)
  +hrm : {Nat.is_le(r, Nat.mul(r, s3)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.mul(r, s3), Nat.mul(r, 1n), r,
      CB.CB.mul_one(r),
      CB.CB.is_le_mul_r(1n, s3, r, NatProof.Nat.is_le_add_self_l(S, 1n)))
  +hs3m : {Nat.is_lt(Nat.mul(r, s3), m) == True{} : Bool} =
    CB.CB.lt_eq_r(Nat.mul(r, s3), Nat.add(Nat.mul(r, s3), 1n), m,
      Equal.sym(Nat, m, Nat.add(Nat.mul(r, s3), 1n), hm4),
      CB.CB.lt_eq_r(Nat.mul(r, s3), Nat.add(1n, Nat.mul(r, s3)),
        Nat.add(Nat.mul(r, s3), 1n),
        NatProof.NatPrf.add_comm(1n, Nat.mul(r, s3)),
        NatProof.Nat.is_lt_succ_of_le(Nat.mul(r, s3), Nat.mul(r, s3),
          NatProof.Nat.is_le_refl(Nat.mul(r, s3)))))
  +hrl : {Nat.is_le(r, m) == True{} : Bool} =
    NatProof.Nat.is_le_trans(r, Nat.mul(r, s3), m, hrm,
      NatProof.Nat.is_le_of_lt(Nat.mul(r, s3), m, hs3m))
  +hkS : {Nat.is_le(k, s3) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(k, Nat.add(k, Nat.mul(Nat.sub(k, 1n),
        Nat.sub(k, 1n))), s3, CL.thresh_id(k, hk1),
      CB.CB.is_le_add_self_r(k, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n))))
  +hrkm : {Nat.is_le(Nat.mul(r, k), m) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.mul(r, k), Nat.mul(r, s3), m,
      CB.CB.is_le_mul_r(k, s3, r, hkS),
      NatProof.Nat.is_le_of_lt(Nat.mul(r, s3), m, hs3m))
  +hrXl : {Nat.is_le(Nat.add(r, Nat.mul(r, hX)), m) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(m, Nat.mul(r, k),
      Nat.add(r, Nat.mul(r, hX)),
      Equal.sym(Nat, Nat.add(r, Nat.mul(r, hX)), Nat.mul(r, k),
        Equal.trans(Nat, Nat.add(r, Nat.mul(r, hX)),
          Nat.add(Nat.mul(r, hX), r), Nat.mul(r, k),
          NatProof.NatPrf.add_comm(r, Nat.mul(r, hX)),
          CL.mul_add_pred(r, k, hk1))), hrkm)
  +a1 : {rem4 == Nat.sub(m, Nat.add(Nat.add(r, Nat.mul(r, hX)),
              Nat.mul(Nat.mul(r, hX), hX))) : Nat} =
    Equal.trans(Nat, rem4,
      Nat.sub(Nat.sub(m, Nat.add(r, Nat.mul(r, hX))), Nat.mul(Nat.mul(r, hX), hX)),
      Nat.sub(m, Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX))),
      Equal.cong(Nat, Nat, z => Nat.sub(z, cap3),
        Nat.sub(Nat.sub(m, r), Nat.mul(r, hX)),
        Nat.sub(m, Nat.add(r, Nat.mul(r, hX))),
        CL.sub_sub_add(m, r, Nat.mul(r, hX), hrl)),
      CL.sub_sub_add(m, Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX),
        hrXl))
  +e_T : {Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX))
          == Nat.mul(r, s3) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX)),
      Nat.add(Nat.mul(r, k), Nat.mul(Nat.mul(r, hX), hX)),
      Nat.mul(r, s3),
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(Nat.mul(r, hX), hX)),
        Nat.add(r, Nat.mul(r, hX)), Nat.mul(r, k),
        Equal.trans(Nat, Nat.add(r, Nat.mul(r, hX)),
          Nat.add(Nat.mul(r, hX), r), Nat.mul(r, k),
          NatProof.NatPrf.add_comm(r, Nat.mul(r, hX)),
          CL.mul_add_pred(r, k, hk1))),
      Equal.trans(Nat,
        Nat.add(Nat.mul(r, k), Nat.mul(Nat.mul(r, hX), hX)),
        Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(hX, hX))),
        Nat.mul(r, s3),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(r, k), z),
          Nat.mul(Nat.mul(r, hX), hX), Nat.mul(r, Nat.mul(hX, hX)),
          KU.KU.mul_assoc(r, hX, hX)),
        Equal.trans(Nat,
          Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(hX, hX))),
          Nat.mul(r, Nat.add(k, Nat.mul(hX, hX))),
          Nat.mul(r, s3),
          Equal.sym(Nat, Nat.mul(r, Nat.add(k, Nat.mul(hX, hX))),
            Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(hX, hX))),
            CB.CB.mul_add(r, k, Nat.mul(hX, hX))),
          Equal.cong(Nat, Nat, z => Nat.mul(r, z),
            Nat.add(k, Nat.mul(hX, hX)), s3, CL.thresh_id(k, hk1)))))
  +hm4s : {Nat.sub(m, Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX)))
            == Nat.sub(Nat.add(Nat.mul(r, s3), 1n),
                 Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX)))
           : Nat} =
    Equal.cong(Nat, Nat,
      z => Nat.sub(z, Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX))),
      m, Nat.add(Nat.mul(r, s3), 1n), hm4)
  +eTsub : {Nat.sub(Nat.add(Nat.mul(r, s3), 1n),
              Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX)))
             == Nat.sub(Nat.add(Nat.mul(r, s3), 1n), Nat.mul(r, s3)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Nat.mul(r, s3), 1n), z),
      Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX)),
      Nat.mul(r, s3), e_T)
  +hrem4 : {rem4 == 1n : Nat} =
    Equal.trans(Nat, rem4, Nat.sub(Nat.add(Nat.mul(r, s3), 1n), Nat.mul(r, s3)), 1n,
      Equal.trans(Nat, rem4,
        Nat.sub(m, Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX))),
        Nat.sub(Nat.add(Nat.mul(r, s3), 1n), Nat.mul(r, s3)), a1,
        Equal.trans(Nat,
          Nat.sub(m, Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX))),
          Nat.sub(Nat.add(Nat.mul(r, s3), 1n),
            Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX))),
          Nat.sub(Nat.add(Nat.mul(r, s3), 1n), Nat.mul(r, s3)), hm4s, eTsub)),
      CL.sub_add_self(Nat.mul(r, s3), 1n))
  +hcv : {Nat.add(cost4, Nat.mul(rem4, 4n)) == Nat.add(cost4, 4n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(cost4, Nat.mul(z, 4n)), rem4, 1n, hrem4)
  +hc4 : {Nat.add(cost4, 4n)
          == Nat.add(Nat.add(cost3, Nat.mul(cap3, 3n)), 4n) : Nat} =
    {==}
  Equal.trans(Nat, B.all_candidates_fill(m, r, k),
    Nat.add(cost4, Nat.mul(rem4, 4n)),
    Nat.add(Nat.add(cost3, Nat.mul(cap3, 3n)), 4n),
    hval, Equal.trans(Nat, Nat.add(cost4, Nat.mul(rem4, 4n)),
      Nat.add(cost4, 4n),
      Nat.add(Nat.add(cost3, Nat.mul(cap3, 3n)), 4n), hcv, hc4))

# The third-level running cost plus one more root class is exactly `2*r*k`.
def CL.cost3_add_r(+k: Nat, +r: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {Nat.add(Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), 2n)), r)
   == Nat.mul(2n, Nat.mul(r, k)) : Nat}:
  +X : Nat = Nat.sub(k, 1n)
  +Y : Nat = Nat.mul(r, X)
  +e1 : {Nat.add(Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.mul(r, X), 2n)), r)
         == Nat.add(Nat.add(r, Nat.add(Y, Y)), r) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, r),
      Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.mul(r, X), 2n)),
      Nat.add(r, Nat.add(Y, Y)),
      Equal.trans(Nat,
        Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.mul(r, X), 2n)),
        Nat.add(r, Nat.mul(Nat.mul(r, X), 2n)),
        Nat.add(r, Nat.add(Y, Y)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(Nat.mul(r, X), 2n)),
          Nat.mul(r, 1n), r, CB.CB.mul_one(r)),
        Equal.cong(Nat, Nat, z => Nat.add(r, z),
          Nat.mul(Nat.mul(r, X), 2n), Nat.add(Y, Y),
          Equal.trans(Nat, Nat.mul(Y, 2n), Nat.mul(2n, Y), Nat.add(Y, Y),
            CB.CB.mul_comm(Y, 2n), CL.mul2(Y)))))
  +e2 : {Nat.add(Nat.add(r, Nat.add(Y, Y)), r)
         == Nat.add(Nat.add(r, Y), Nat.add(r, Y)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(r, Nat.add(Y, Y)), r),
      Nat.add(Nat.add(Nat.add(r, Y), Y), r),
      Nat.add(Nat.add(r, Y), Nat.add(r, Y)),
      Equal.cong(Nat, Nat, z => Nat.add(z, r),
        Nat.add(r, Nat.add(Y, Y)), Nat.add(Nat.add(r, Y), Y),
        CL.add_rotate(r, Y, Y)),
      Equal.trans(Nat, Nat.add(Nat.add(Nat.add(r, Y), Y), r),
        Nat.add(Nat.add(r, Y), Nat.add(Y, r)),
        Nat.add(Nat.add(r, Y), Nat.add(r, Y)),
        NatProof.NatPrf.add_assoc(Nat.add(r, Y), Y, r),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(r, Y), z),
          Nat.add(Y, r), Nat.add(r, Y),
          NatProof.NatPrf.add_comm(Y, r))))
  +e3 : {Nat.add(Nat.add(r, Y), Nat.add(r, Y))
         == Nat.mul(2n, Nat.mul(r, k)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(r, Y), Nat.add(r, Y)),
      Nat.add(Nat.mul(r, k), Nat.mul(r, k)),
      Nat.mul(2n, Nat.mul(r, k)),
      Equal.cong(Nat, Nat, z => Nat.add(z, z),
        Nat.add(r, Y), Nat.mul(r, k),
        Equal.trans(Nat, Nat.add(r, Y),
          Nat.add(Nat.mul(r, 1n), Nat.mul(r, X)), Nat.mul(r, k),
          Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(r, X)),
            r, Nat.mul(r, 1n), Equal.sym(Nat, Nat.mul(r, 1n), r, CB.CB.mul_one(r))),
          Equal.trans(Nat, Nat.add(Nat.mul(r, 1n), Nat.mul(r, X)),
            Nat.mul(r, Nat.add(1n, X)), Nat.mul(r, k),
            Equal.sym(Nat, Nat.mul(r, Nat.add(1n, X)),
              Nat.add(Nat.mul(r, 1n), Nat.mul(r, X)),
              CB.CB.mul_add(r, 1n, X)),
            Equal.cong(Nat, Nat, z => Nat.mul(r, z), Nat.add(1n, X), k,
              CL.one_add_pred(k, hk1))))),
      Equal.sym(Nat, Nat.mul(2n, Nat.mul(r, k)),
        Nat.add(Nat.mul(r, k), Nat.mul(r, k)), CL.mul2(Nat.mul(r, k))))
  Equal.trans(Nat,
    Nat.add(Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.mul(r, X), 2n)), r),
    Nat.add(Nat.add(r, Nat.add(Y, Y)), r),
    Nat.mul(2n, Nat.mul(r, k)), e1, Equal.trans(Nat,
      Nat.add(Nat.add(r, Nat.add(Y, Y)), r),
      Nat.add(Nat.add(r, Y), Nat.add(r, Y)), Nat.mul(2n, Nat.mul(r, k)),
      e2, e3))

# Addition is cancellative on the right.
def CL.add_cancel_r(+a: Nat, +b: Nat, +c: Nat,
    +h: {Nat.add(a, c) == Nat.add(b, c) : Nat}) ->
  {a == b : Nat}:
  +s1 : {a == Nat.sub(Nat.add(a, c), c) : Nat} =
    Equal.sym(Nat, Nat.sub(Nat.add(a, c), c), a,
      Equal.trans(Nat, Nat.sub(Nat.add(a, c), c),
        Nat.sub(Nat.add(c, a), c), a,
        Equal.cong(Nat, Nat, z => Nat.sub(z, c),
          Nat.add(a, c), Nat.add(c, a), NatProof.NatPrf.add_comm(a, c)),
        CL.sub_add_self(c, a)))
  +s2 : {Nat.sub(Nat.add(a, c), c) == Nat.sub(Nat.add(b, c), c) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.sub(z, c), Nat.add(a, c), Nat.add(b, c), h)
  +s3 : {Nat.sub(Nat.add(b, c), c) == b : Nat} =
    Equal.trans(Nat, Nat.sub(Nat.add(b, c), c),
      Nat.sub(Nat.add(c, b), c), b,
      Equal.cong(Nat, Nat, z => Nat.sub(z, c),
        Nat.add(b, c), Nat.add(c, b), NatProof.NatPrf.add_comm(b, c)),
      CL.sub_add_self(c, b))
  Equal.trans(Nat, a, Nat.sub(Nat.add(a, c), c), b, s1,
    Equal.trans(Nat, Nat.sub(Nat.add(a, c), c),
      Nat.sub(Nat.add(b, c), c), b, s2, s3))

# `m = r*k + (r*(k-1)^2 + 1)` at the threshold point.
def CL.bucket_m1(+k: Nat, +m: Nat, +r: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hm4: {m == Nat.add(Nat.mul(r, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)
            : Nat}) ->
  {m == Nat.add(Nat.mul(r, k), Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)),
              Nat.sub(k, 1n)), 1n)) : Nat}:
  +X : Nat = Nat.sub(k, 1n)
  +S : Nat = Nat.sub(Nat.mul(k, k), k)
  +s3 : Nat = Nat.add(S, 1n)
  +cap3 : Nat = Nat.mul(Nat.mul(r, X), X)
  +rk : Nat = Nat.mul(r, k)
  +hCap : {Nat.mul(r, Nat.mul(X, X)) == cap3 : Nat} =
    Equal.sym(Nat, Nat.mul(Nat.mul(r, X), X), Nat.mul(r, Nat.mul(X, X)),
      KU.KU.mul_assoc(r, X, X))
  +eInner : {Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(X, X)))
             == Nat.add(rk, cap3) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(X, X))),
      Nat.add(Nat.mul(r, k), cap3), Nat.add(rk, cap3),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(r, k), z),
        Nat.mul(r, Nat.mul(X, X)), cap3, hCap),
      Equal.cong(Nat, Nat, z => Nat.add(z, cap3),
        Nat.mul(r, k), rk, {==}))
  Equal.trans(Nat, m, Nat.add(Nat.mul(r, s3), 1n),
    Nat.add(rk, Nat.add(cap3, 1n)), hm4,
    Equal.trans(Nat, Nat.add(Nat.mul(r, s3), 1n),
      Nat.add(Nat.mul(r, Nat.add(k, Nat.mul(X, X))), 1n),
      Nat.add(rk, Nat.add(cap3, 1n)),
      Equal.cong(Nat, Nat, z => Nat.add(z, 1n), Nat.mul(r, s3),
        Nat.mul(r, Nat.add(k, Nat.mul(X, X))),
        Equal.cong(Nat, Nat, z => Nat.mul(r, z), s3, Nat.add(k, Nat.mul(X, X)),
          Equal.sym(Nat, Nat.add(k, Nat.mul(X, X)), s3, CL.thresh_id(k, hk1)))),
      Equal.trans(Nat, Nat.add(Nat.mul(r, Nat.add(k, Nat.mul(X, X))), 1n),
        Nat.add(Nat.add(rk, cap3), 1n),
        Nat.add(rk, Nat.add(cap3, 1n)),
        Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
          Nat.mul(r, Nat.add(k, Nat.mul(X, X))),
          Nat.add(rk, cap3),
          Equal.trans(Nat, Nat.mul(r, Nat.add(k, Nat.mul(X, X))),
            Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(X, X))),
            Nat.add(rk, cap3),
            CB.CB.mul_add(r, k, Nat.mul(X, X)), eInner)),
        NatProof.NatPrf.add_assoc(rk, cap3, 1n))))

# `m - r*k = r*(k-1)^2 + 1` at the threshold point.
def CL.bucket_q(+k: Nat, +m: Nat, +r: Nat,
    +hm1: {m == Nat.add(Nat.mul(r, k),
              Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n))
            : Nat}) ->
  {Nat.sub(m, Nat.mul(r, k))
   == Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n) : Nat}:
  Equal.trans(Nat, Nat.sub(m, Nat.mul(r, k)),
    Nat.sub(Nat.add(Nat.mul(r, k),
      Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n)),
      Nat.mul(r, k)),
    Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n),
    Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.mul(r, k)), m,
      Nat.add(Nat.mul(r, k),
        Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n)), hm1),
    CL.sub_add_self(Nat.mul(r, k),
      Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n)))

# Three times a number is itself plus twice itself.
def CL.mul3(+c: Nat) ->
  {Nat.mul(c, 3n) == Nat.add(c, Nat.add(c, c)) : Nat}:
  Equal.trans(Nat, Nat.mul(c, 3n), Nat.mul(3n, c),
    Nat.add(c, Nat.add(c, c)),
    CB.CB.mul_comm(c, 3n),
    Equal.trans(Nat, Nat.mul(3n, c), Nat.add(c, Nat.mul(2n, c)),
      Nat.add(c, Nat.add(c, c)),
      {==}, Equal.cong(Nat, Nat, z => Nat.add(c, z), Nat.mul(2n, c),
        Nat.add(c, c), CL.mul2(c))))

# The left side of the fourth-level bound plus a root class.
def CL.fill4_left(+k: Nat, +r: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {Nat.add(Nat.add(Nat.add(Nat.add(Nat.mul(r, 1n),
        Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), 2n)),
      Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 3n)), 4n), r)
   == Nat.add(Nat.add(Nat.mul(2n, Nat.mul(r, k)),
        Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)),
          Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)),
            Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))))), 4n)
   : Nat}:
  +X : Nat = Nat.sub(k, 1n)
  +cap3 : Nat = Nat.mul(Nat.mul(r, X), X)
  +cost3 : Nat = Nat.add(Nat.mul(r, 1n), Nat.mul(Nat.mul(r, X), 2n))
  +C3 : Nat = Nat.mul(cap3, 3n)
  +rk : Nat = Nat.mul(r, k)
  +hcost : {Nat.add(cost3, r) == Nat.mul(2n, rk) : Nat} = CL.cost3_add_r(k, r, hk1)
  +hE : {Nat.add(Nat.add(cost3, C3), r) == Nat.add(Nat.add(cost3, r), C3) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(cost3, C3), r),
      Nat.add(cost3, Nat.add(C3, r)),
      Nat.add(Nat.add(cost3, r), C3),
      NatProof.NatPrf.add_assoc(cost3, C3, r),
      Equal.trans(Nat, Nat.add(cost3, Nat.add(C3, r)),
        Nat.add(cost3, Nat.add(r, C3)),
        Nat.add(Nat.add(cost3, r), C3),
        Equal.cong(Nat, Nat, z => Nat.add(cost3, z), Nat.add(C3, r),
          Nat.add(r, C3), NatProof.NatPrf.add_comm(C3, r)),
        Equal.sym(Nat, Nat.add(Nat.add(cost3, r), C3),
          Nat.add(cost3, Nat.add(r, C3)),
          NatProof.NatPrf.add_assoc(cost3, r, C3))))
  Equal.trans(Nat, Nat.add(Nat.add(Nat.add(cost3, C3), 4n), r),
    Nat.add(Nat.add(cost3, C3), Nat.add(4n, r)),
    Nat.add(Nat.add(Nat.mul(2n, rk), Nat.add(cap3, Nat.add(cap3, cap3))), 4n),
    NatProof.NatPrf.add_assoc(Nat.add(cost3, C3), 4n, r),
    Equal.trans(Nat,
      Nat.add(Nat.add(cost3, C3), Nat.add(4n, r)),
      Nat.add(Nat.add(cost3, C3), Nat.add(r, 4n)),
      Nat.add(Nat.add(Nat.mul(2n, rk), Nat.add(cap3, Nat.add(cap3, cap3))), 4n),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(cost3, C3), z),
        Nat.add(4n, r), Nat.add(r, 4n), NatProof.NatPrf.add_comm(4n, r)),
      Equal.trans(Nat,
        Nat.add(Nat.add(cost3, C3), Nat.add(r, 4n)),
        Nat.add(Nat.add(Nat.add(cost3, C3), r), 4n),
        Nat.add(Nat.add(Nat.mul(2n, rk), Nat.add(cap3, Nat.add(cap3, cap3))), 4n),
        Equal.sym(Nat, Nat.add(Nat.add(Nat.add(cost3, C3), r), 4n),
          Nat.add(Nat.add(cost3, C3), Nat.add(r, 4n)),
          NatProof.NatPrf.add_assoc(Nat.add(cost3, C3), r, 4n)),
        Equal.trans(Nat,
          Nat.add(Nat.add(Nat.add(cost3, C3), r), 4n),
          Nat.add(Nat.add(Nat.add(cost3, r), C3), 4n),
          Nat.add(Nat.add(Nat.mul(2n, rk), Nat.add(cap3, Nat.add(cap3, cap3))), 4n),
          Equal.cong(Nat, Nat, z => Nat.add(z, 4n), Nat.add(Nat.add(cost3, C3), r),
            Nat.add(Nat.add(cost3, r), C3), hE),
          Equal.trans(Nat,
            Nat.add(Nat.add(Nat.add(cost3, r), C3), 4n),
            Nat.add(Nat.add(Nat.mul(2n, rk), C3), 4n),
            Nat.add(Nat.add(Nat.mul(2n, rk), Nat.add(cap3, Nat.add(cap3, cap3))), 4n),
            Equal.cong(Nat, Nat, z => Nat.add(z, 4n),
              Nat.add(Nat.add(cost3, r), C3), Nat.add(Nat.mul(2n, rk), C3),
              Equal.cong(Nat, Nat, z => Nat.add(z, C3), Nat.add(cost3, r),
                Nat.mul(2n, rk), hcost)),
            Equal.cong(Nat, Nat, z => Nat.add(z, 4n),
              Nat.add(Nat.mul(2n, rk), C3),
              Nat.add(Nat.mul(2n, rk), Nat.add(cap3, Nat.add(cap3, cap3))),
              Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, rk), z),
                C3, Nat.add(cap3, Nat.add(cap3, cap3)), CL.mul3(cap3))))))))
# `(c+1)+(c+1) = (c+c)+2`.
def CL.add_succ_pair(+c: Nat) ->
  {Nat.add(Nat.add(c, 1n), Nat.add(c, 1n)) == Nat.add(Nat.add(c, c), 2n) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(c, 1n), Nat.add(c, 1n)),
    Nat.add(c, Nat.add(1n, Nat.add(c, 1n))),
    Nat.add(Nat.add(c, c), 2n),
    NatProof.NatPrf.add_assoc(c, 1n, Nat.add(c, 1n)),
    Equal.trans(Nat, Nat.add(c, Nat.add(1n, Nat.add(c, 1n))),
      Nat.add(c, Nat.add(Nat.add(1n, c), 1n)),
      Nat.add(Nat.add(c, c), 2n),
      Equal.cong(Nat, Nat, z => Nat.add(c, z), Nat.add(1n, Nat.add(c, 1n)),
        Nat.add(Nat.add(1n, c), 1n),
        Equal.sym(Nat, Nat.add(Nat.add(1n, c), 1n),
          Nat.add(1n, Nat.add(c, 1n)),
          NatProof.NatPrf.add_assoc(1n, c, 1n))),
      Equal.trans(Nat, Nat.add(c, Nat.add(Nat.add(1n, c), 1n)),
        Nat.add(c, Nat.add(c, 2n)),
        Nat.add(Nat.add(c, c), 2n),
        Equal.cong(Nat, Nat, z => Nat.add(c, z),
          Nat.add(Nat.add(1n, c), 1n), Nat.add(c, 2n),
          Equal.trans(Nat, Nat.add(Nat.add(1n, c), 1n),
            Nat.add(Nat.add(c, 1n), 1n), Nat.add(c, 2n),
            Equal.cong(Nat, Nat, z => Nat.add(z, 1n), Nat.add(1n, c),
              Nat.add(c, 1n), NatProof.NatPrf.add_comm(1n, c)),
            NatProof.NatPrf.add_assoc(c, 1n, 1n))),
        Equal.sym(Nat, Nat.add(Nat.add(c, c), 2n),
          Nat.add(c, Nat.add(c, 2n)), NatProof.NatPrf.add_assoc(c, c, 2n)))))

# `2m = (2*r*k + (cap3+cap3)) + 2` at the threshold point.
def CL.bucket_2m(+k: Nat, +m: Nat, +r: Nat,
    +hm1: {m == Nat.add(Nat.mul(r, k),
              Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n))
            : Nat}) ->
  {Nat.mul(2n, m) == Nat.add(Nat.add(Nat.mul(2n, Nat.mul(r, k)),
            Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)),
              Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)))), 2n) : Nat}:
  +cap3 : Nat = Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))
  +rk : Nat = Nat.mul(r, k)
  Equal.trans(Nat, Nat.mul(2n, m), Nat.add(m, m),
    Nat.add(Nat.add(Nat.mul(2n, rk), Nat.add(cap3, cap3)), 2n),
    CL.mul2(m),
    Equal.trans(Nat, Nat.add(m, m),
      Nat.add(Nat.add(rk, Nat.add(cap3, 1n)), Nat.add(rk, Nat.add(cap3, 1n))),
      Nat.add(Nat.add(Nat.mul(2n, rk), Nat.add(cap3, cap3)), 2n),
      Equal.cong(Nat, Nat, z => Nat.add(z, z), m,
        Nat.add(rk, Nat.add(cap3, 1n)), hm1),
      Equal.trans(Nat,
        Nat.add(Nat.add(rk, Nat.add(cap3, 1n)), Nat.add(rk, Nat.add(cap3, 1n))),
        Nat.add(Nat.add(rk, rk), Nat.add(Nat.add(cap3, 1n), Nat.add(cap3, 1n))),
        Nat.add(Nat.add(Nat.mul(2n, rk), Nat.add(cap3, cap3)), 2n),
        CB.CB.add4(rk, Nat.add(cap3, 1n), rk, Nat.add(cap3, 1n)),
        Equal.trans(Nat,
          Nat.add(Nat.add(rk, rk),
            Nat.add(Nat.add(cap3, 1n), Nat.add(cap3, 1n))),
          Nat.add(Nat.mul(2n, rk),
            Nat.add(Nat.add(cap3, 1n), Nat.add(cap3, 1n))),
          Nat.add(Nat.add(Nat.mul(2n, rk), Nat.add(cap3, cap3)), 2n),
          Equal.cong(Nat, Nat,
            z => Nat.add(z, Nat.add(Nat.add(cap3, 1n), Nat.add(cap3, 1n))),
            Nat.add(rk, rk), Nat.mul(2n, rk),
            Equal.sym(Nat, Nat.mul(2n, rk), Nat.add(rk, rk), CL.mul2(rk))),
          Equal.trans(Nat,
            Nat.add(Nat.mul(2n, rk),
              Nat.add(Nat.add(cap3, 1n), Nat.add(cap3, 1n))),
            Nat.add(Nat.mul(2n, rk), Nat.add(Nat.add(cap3, cap3), 2n)),
            Nat.add(Nat.add(Nat.mul(2n, rk), Nat.add(cap3, cap3)), 2n),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, rk), z),
              Nat.add(Nat.add(cap3, 1n), Nat.add(cap3, 1n)),
              Nat.add(Nat.add(cap3, cap3), 2n), CL.add_succ_pair(cap3)),
            Equal.sym(Nat,
              Nat.add(Nat.add(Nat.mul(2n, rk), Nat.add(cap3, cap3)), 2n),
              Nat.add(Nat.mul(2n, rk), Nat.add(Nat.add(cap3, cap3), 2n)),
              NatProof.NatPrf.add_assoc(Nat.mul(2n, rk), Nat.add(cap3, cap3),
                2n)))))))
# The right side of the fourth-level bound plus one.
def CL.fill4_right(+k: Nat, +m: Nat, +r: Nat,
    +hm1: {m == Nat.add(Nat.mul(r, k),
              Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n))
            : Nat},
    +hq: {Nat.sub(m, Nat.mul(r, k))
          == Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n)
          : Nat}) ->
  {Nat.add(Nat.add(Nat.mul(2n, m), Nat.sub(m, Nat.mul(r, k))), 1n)
   == Nat.add(Nat.add(Nat.mul(2n, Nat.mul(r, k)),
        Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)),
          Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)),
            Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))))), 4n)
   : Nat}:
  +cap3 : Nat = Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))
  +rk : Nat = Nat.mul(r, k)
  +Z : Nat = Nat.add(Nat.mul(2n, rk), Nat.add(cap3, cap3))
  +T : Nat = Nat.add(Nat.add(Nat.mul(2n, rk),
    Nat.add(cap3, Nat.add(cap3, cap3))), 4n)
  +s1 : {Nat.add(Z, Nat.add(cap3, 2n)) == Nat.add(Nat.add(Z, cap3), 2n) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(Z, cap3), 2n), Nat.add(Z, Nat.add(cap3, 2n)),
      NatProof.NatPrf.add_assoc(Z, cap3, 2n))
  +s2 : {Nat.add(Z, Nat.add(2n, cap3)) == Nat.add(Z, Nat.add(cap3, 2n)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Z, z), Nat.add(2n, cap3),
      Nat.add(cap3, 2n), NatProof.NatPrf.add_comm(2n, cap3))
  +s3 : {Nat.add(Nat.add(Z, 2n), cap3) == Nat.add(Z, Nat.add(2n, cap3)) : Nat} =
    NatProof.NatPrf.add_assoc(Z, 2n, cap3)
  +s4 : {Nat.add(Nat.add(Z, 2n), cap3) == Nat.add(Nat.add(Z, cap3), 2n) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(Z, 2n), cap3), Nat.add(Z, Nat.add(2n, cap3)),
      Nat.add(Nat.add(Z, cap3), 2n), s3, Equal.trans(Nat, Nat.add(Z, Nat.add(2n, cap3)),
        Nat.add(Z, Nat.add(cap3, 2n)), Nat.add(Nat.add(Z, cap3), 2n), s2, s1))
  +s5 : {Nat.add(Z, cap3) == Nat.add(Nat.mul(2n, rk),
            Nat.add(cap3, Nat.add(cap3, cap3))) : Nat} =
    Equal.trans(Nat, Nat.add(Z, cap3),
      Nat.add(Nat.mul(2n, rk), Nat.add(Nat.add(cap3, cap3), cap3)),
      Nat.add(Nat.mul(2n, rk), Nat.add(cap3, Nat.add(cap3, cap3))),
      NatProof.NatPrf.add_assoc(Nat.mul(2n, rk), Nat.add(cap3, cap3), cap3),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, rk), z),
        Nat.add(Nat.add(cap3, cap3), cap3),
        Nat.add(cap3, Nat.add(cap3, cap3)),
        NatProof.NatPrf.add_comm(Nat.add(cap3, cap3), cap3)))
  Equal.trans(Nat,
    Nat.add(Nat.add(Nat.mul(2n, m), Nat.sub(m, rk)), 1n),
    Nat.add(Nat.mul(2n, m), Nat.add(Nat.sub(m, rk), 1n)),
    T,
    NatProof.NatPrf.add_assoc(Nat.mul(2n, m), Nat.sub(m, rk), 1n),
    Equal.trans(Nat,
      Nat.add(Nat.mul(2n, m), Nat.add(Nat.sub(m, rk), 1n)),
      Nat.add(Nat.mul(2n, m), Nat.add(Nat.add(cap3, 1n), 1n)),
      T,
      Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, m), z),
        Nat.add(Nat.sub(m, rk), 1n), Nat.add(Nat.add(cap3, 1n), 1n),
        Equal.cong(Nat, Nat, z => Nat.add(z, 1n), Nat.sub(m, rk),
          Nat.add(cap3, 1n), hq)),
      Equal.trans(Nat,
        Nat.add(Nat.mul(2n, m), Nat.add(Nat.add(cap3, 1n), 1n)),
        Nat.add(Nat.mul(2n, m), Nat.add(cap3, 2n)),
        T,
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, m), z),
          Nat.add(Nat.add(cap3, 1n), 1n), Nat.add(cap3, 2n),
          NatProof.NatPrf.add_assoc(cap3, 1n, 1n)),
        Equal.trans(Nat,
          Nat.add(Nat.mul(2n, m), Nat.add(cap3, 2n)),
          Nat.add(Nat.add(Nat.mul(2n, m), cap3), 2n),
          T,
          Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(2n, m), cap3), 2n),
            Nat.add(Nat.mul(2n, m), Nat.add(cap3, 2n)),
            NatProof.NatPrf.add_assoc(Nat.mul(2n, m), cap3, 2n)),
          Equal.trans(Nat,
            Nat.add(Nat.add(Nat.mul(2n, m), cap3), 2n),
            Nat.add(Nat.add(Nat.add(Z, 2n), cap3), 2n),
            T,
            Equal.cong(Nat, Nat, z => Nat.add(z, 2n),
              Nat.add(Nat.mul(2n, m), cap3), Nat.add(Nat.add(Z, 2n), cap3),
              Equal.cong(Nat, Nat, z => Nat.add(z, cap3), Nat.mul(2n, m),
                Nat.add(Z, 2n), CL.bucket_2m(k, m, r, hm1))),
            Equal.trans(Nat,
              Nat.add(Nat.add(Nat.add(Z, 2n), cap3), 2n),
              Nat.add(Nat.add(Nat.add(Z, cap3), 2n), 2n),
              T,
              Equal.cong(Nat, Nat, z => Nat.add(z, 2n), Nat.add(Nat.add(Z, 2n), cap3),
                Nat.add(Nat.add(Z, cap3), 2n), s4),
              Equal.trans(Nat,
                Nat.add(Nat.add(Nat.add(Z, cap3), 2n), 2n),
                Nat.add(Nat.add(Z, cap3), Nat.add(2n, 2n)),
                T,
                NatProof.NatPrf.add_assoc(Nat.add(Z, cap3), 2n, 2n),
                Equal.trans(Nat,
                  Nat.add(Nat.add(Z, cap3), Nat.add(2n, 2n)),
                  Nat.add(Nat.add(Z, cap3), 4n),
                  T,
                  Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Z, cap3), z),
                    Nat.add(2n, 2n), 4n, {==}),
                  Equal.cong(Nat, Nat, z => Nat.add(z, 4n), Nat.add(Z, cap3),
                    Nat.add(Nat.mul(2n, rk), Nat.add(cap3, Nat.add(cap3, cap3))),
                    s5)))))))))
# The fourth-level bound at the threshold point.
def CL.fill4_le(+k: Nat, +m: Nat, +r: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hr: {Nat.is_le(1n, r) == True{} : Bool},
    +hm4: {m == Nat.add(Nat.mul(r, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)
            : Nat}) ->
  {Nat.is_le(Nat.add(Nat.add(Nat.add(Nat.mul(r, 1n),
                 Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), 2n)),
               Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 3n)),
             4n),
   Nat.add(Nat.mul(2n, m), Nat.sub(m, Nat.mul(r, k)))) == True{} : Bool}:
  +cap3 : Nat = Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))
  +rk : Nat = Nat.mul(r, k)
  +L : Nat = Nat.add(Nat.add(Nat.add(Nat.mul(r, 1n),
    Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), 2n)),
    Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 3n)), 4n)
  +R : Nat = Nat.add(Nat.mul(2n, m), Nat.sub(m, rk))
  +hm1 : {m == Nat.add(rk, Nat.add(cap3, 1n)) : Nat} =
    CL.bucket_m1(k, m, r, hk1, hm4)
  +hq : {Nat.sub(m, rk) == Nat.add(cap3, 1n) : Nat} =
    CL.bucket_q(k, m, r, hm1)
  +hleft : {Nat.add(L, r) == Nat.add(Nat.add(Nat.mul(2n, rk),
        Nat.add(cap3, Nat.add(cap3, cap3))), 4n) : Nat} =
    CL.fill4_left(k, r, hk1)
  +hright : {Nat.add(R, 1n) == Nat.add(Nat.add(Nat.mul(2n, rk),
        Nat.add(cap3, Nat.add(cap3, cap3))), 4n) : Nat} =
    CL.fill4_right(k, m, r, hm1, hq)
  +hp : {Nat.add(Nat.sub(r, 1n), 1n) == r : Nat} =
    Equal.trans(Nat, Nat.add(Nat.sub(r, 1n), 1n),
      Nat.add(1n, Nat.sub(r, 1n)), r,
      NatProof.NatPrf.add_comm(Nat.sub(r, 1n), 1n),
      CL.one_add_pred(r, hr))
  +e : {Nat.add(Nat.add(L, Nat.sub(r, 1n)), 1n) == Nat.add(R, 1n) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(L, Nat.sub(r, 1n)), 1n),
      Nat.add(L, Nat.add(Nat.sub(r, 1n), 1n)),
      Nat.add(R, 1n),
      NatProof.NatPrf.add_assoc(L, Nat.sub(r, 1n), 1n),
      Equal.trans(Nat, Nat.add(L, Nat.add(Nat.sub(r, 1n), 1n)),
        Nat.add(L, r), Nat.add(R, 1n),
        Equal.cong(Nat, Nat, z => Nat.add(L, z),
          Nat.add(Nat.sub(r, 1n), 1n), r, hp),
        Equal.trans(Nat, Nat.add(L, r),
          Nat.add(Nat.add(Nat.mul(2n, rk),
            Nat.add(cap3, Nat.add(cap3, cap3))), 4n), Nat.add(R, 1n),
          hleft, Equal.sym(Nat, Nat.add(R, 1n),
            Nat.add(Nat.add(Nat.mul(2n, rk),
              Nat.add(cap3, Nat.add(cap3, cap3))), 4n), hright))))
  NatProof.Nat.is_le_eq_r(L, Nat.add(L, Nat.sub(r, 1n)), R,
    CL.add_cancel_r(Nat.add(L, Nat.sub(r, 1n)), R, 1n, e),
    CB.CB.is_le_add_self_r(L, Nat.sub(r, 1n)))

def CL.rem4_one(+k: Nat, +m: Nat, +r: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hm4: {m == Nat.add(Nat.mul(r, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)
            : Nat}) ->
  {Nat.sub(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))),
     Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))) == 1n : Nat}:
  +hX : Nat = Nat.sub(k, 1n)
  +cap3 : Nat = Nat.mul(Nat.mul(r, hX), hX)
  +rem3 : Nat = Nat.sub(Nat.sub(m, r), Nat.mul(r, hX))
  +rem4 : Nat = Nat.sub(rem3, cap3)
  +S : Nat = Nat.sub(Nat.mul(k, k), k)
  +s3 : Nat = Nat.add(S, 1n)
  +hrm : {Nat.is_le(r, Nat.mul(r, s3)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.mul(r, s3), Nat.mul(r, 1n), r,
      CB.CB.mul_one(r),
      CB.CB.is_le_mul_r(1n, s3, r, NatProof.Nat.is_le_add_self_l(S, 1n)))
  +hs3m : {Nat.is_lt(Nat.mul(r, s3), m) == True{} : Bool} =
    CB.CB.lt_eq_r(Nat.mul(r, s3), Nat.add(Nat.mul(r, s3), 1n), m,
      Equal.sym(Nat, m, Nat.add(Nat.mul(r, s3), 1n), hm4),
      CB.CB.lt_eq_r(Nat.mul(r, s3), Nat.add(1n, Nat.mul(r, s3)),
        Nat.add(Nat.mul(r, s3), 1n),
        NatProof.NatPrf.add_comm(1n, Nat.mul(r, s3)),
        NatProof.Nat.is_lt_succ_of_le(Nat.mul(r, s3), Nat.mul(r, s3),
          NatProof.Nat.is_le_refl(Nat.mul(r, s3)))))
  +hrl : {Nat.is_le(r, m) == True{} : Bool} =
    NatProof.Nat.is_le_trans(r, Nat.mul(r, s3), m, hrm,
      NatProof.Nat.is_le_of_lt(Nat.mul(r, s3), m, hs3m))
  +hkS : {Nat.is_le(k, s3) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(k, Nat.add(k, Nat.mul(Nat.sub(k, 1n),
        Nat.sub(k, 1n))), s3, CL.thresh_id(k, hk1),
      CB.CB.is_le_add_self_r(k, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n))))
  +hrkm : {Nat.is_le(Nat.mul(r, k), m) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.mul(r, k), Nat.mul(r, s3), m,
      CB.CB.is_le_mul_r(k, s3, r, hkS),
      NatProof.Nat.is_le_of_lt(Nat.mul(r, s3), m, hs3m))
  +hrXl : {Nat.is_le(Nat.add(r, Nat.mul(r, hX)), m) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(m, Nat.mul(r, k),
      Nat.add(r, Nat.mul(r, hX)),
      Equal.sym(Nat, Nat.add(r, Nat.mul(r, hX)), Nat.mul(r, k),
        Equal.trans(Nat, Nat.add(r, Nat.mul(r, hX)),
          Nat.add(Nat.mul(r, hX), r), Nat.mul(r, k),
          NatProof.NatPrf.add_comm(r, Nat.mul(r, hX)),
          CL.mul_add_pred(r, k, hk1))), hrkm)
  +a1 : {rem4 == Nat.sub(m, Nat.add(Nat.add(r, Nat.mul(r, hX)),
              Nat.mul(Nat.mul(r, hX), hX))) : Nat} =
    Equal.trans(Nat, rem4,
      Nat.sub(Nat.sub(m, Nat.add(r, Nat.mul(r, hX))), Nat.mul(Nat.mul(r, hX), hX)),
      Nat.sub(m, Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX))),
      Equal.cong(Nat, Nat, z => Nat.sub(z, cap3),
        Nat.sub(Nat.sub(m, r), Nat.mul(r, hX)),
        Nat.sub(m, Nat.add(r, Nat.mul(r, hX))),
        CL.sub_sub_add(m, r, Nat.mul(r, hX), hrl)),
      CL.sub_sub_add(m, Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX),
        hrXl))
  +e_T : {Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX))
          == Nat.mul(r, s3) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX)),
      Nat.add(Nat.mul(r, k), Nat.mul(Nat.mul(r, hX), hX)),
      Nat.mul(r, s3),
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(Nat.mul(r, hX), hX)),
        Nat.add(r, Nat.mul(r, hX)), Nat.mul(r, k),
        Equal.trans(Nat, Nat.add(r, Nat.mul(r, hX)),
          Nat.add(Nat.mul(r, hX), r), Nat.mul(r, k),
          NatProof.NatPrf.add_comm(r, Nat.mul(r, hX)),
          CL.mul_add_pred(r, k, hk1))),
      Equal.trans(Nat,
        Nat.add(Nat.mul(r, k), Nat.mul(Nat.mul(r, hX), hX)),
        Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(hX, hX))),
        Nat.mul(r, s3),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(r, k), z),
          Nat.mul(Nat.mul(r, hX), hX), Nat.mul(r, Nat.mul(hX, hX)),
          KU.KU.mul_assoc(r, hX, hX)),
        Equal.trans(Nat,
          Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(hX, hX))),
          Nat.mul(r, Nat.add(k, Nat.mul(hX, hX))),
          Nat.mul(r, s3),
          Equal.sym(Nat, Nat.mul(r, Nat.add(k, Nat.mul(hX, hX))),
            Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(hX, hX))),
            CB.CB.mul_add(r, k, Nat.mul(hX, hX))),
          Equal.cong(Nat, Nat, z => Nat.mul(r, z),
            Nat.add(k, Nat.mul(hX, hX)), s3, CL.thresh_id(k, hk1)))))
  +hm4s : {Nat.sub(m, Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX)))
            == Nat.sub(Nat.add(Nat.mul(r, s3), 1n),
                 Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX)))
           : Nat} =
    Equal.cong(Nat, Nat,
      z => Nat.sub(z, Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX))),
      m, Nat.add(Nat.mul(r, s3), 1n), hm4)
  +eTsub : {Nat.sub(Nat.add(Nat.mul(r, s3), 1n),
              Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX)))
             == Nat.sub(Nat.add(Nat.mul(r, s3), 1n), Nat.mul(r, s3)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Nat.mul(r, s3), 1n), z),
      Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX)),
      Nat.mul(r, s3), e_T)
  +hrem4 : {rem4 == 1n : Nat} =
    Equal.trans(Nat, rem4, Nat.sub(Nat.add(Nat.mul(r, s3), 1n), Nat.mul(r, s3)), 1n,
      Equal.trans(Nat, rem4,
        Nat.sub(m, Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX))),
        Nat.sub(Nat.add(Nat.mul(r, s3), 1n), Nat.mul(r, s3)), a1,
        Equal.trans(Nat,
          Nat.sub(m, Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX))),
          Nat.sub(Nat.add(Nat.mul(r, s3), 1n),
            Nat.add(Nat.add(r, Nat.mul(r, hX)), Nat.mul(Nat.mul(r, hX), hX))),
          Nat.sub(Nat.add(Nat.mul(r, s3), 1n), Nat.mul(r, s3)), hm4s, eTsub)),
      CL.sub_add_self(Nat.mul(r, s3), 1n))
  hrem4

# `r` is below the threshold count.
def CL.r_le_thresh(+k: Nat, +m: Nat, +r: Nat,
    +hm4: {m == Nat.add(Nat.mul(r, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)
            : Nat}) ->
  {Nat.is_le(r, m) == True{} : Bool}:
  +S : Nat = Nat.sub(Nat.mul(k, k), k)
  +s3 : Nat = Nat.add(S, 1n)
  +hrs : {Nat.is_le(r, Nat.mul(r, s3)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.mul(r, s3), Nat.mul(r, 1n), r,
      CB.CB.mul_one(r),
      CB.CB.is_le_mul_r(1n, s3, r, NatProof.Nat.is_le_add_self_l(S, 1n)))
  +hs1 : {Nat.is_le(Nat.mul(r, s3), Nat.add(Nat.mul(r, s3), 1n)) == True{}
          : Bool} =
    CB.CB.is_le_add_self_r(Nat.mul(r, s3), 1n)
  NatProof.Nat.is_le_trans(r, Nat.mul(r, s3), m, hrs,
    NatProof.Nat.is_le_eq_r(Nat.mul(r, s3), Nat.add(Nat.mul(r, s3), 1n), m,
      Equal.sym(Nat, m, Nat.add(Nat.mul(r, s3), 1n), hm4), hs1))

# The remainder at the table's third level is one above the third capacity.
def CL.rem3_thresh(+k: Nat, +m: Nat, +r: Nat,
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hm4: {m == Nat.add(Nat.mul(r, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)
            : Nat}) ->
  {Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n)))
   == Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n) : Nat}:
  +hrl : {Nat.is_le(r, m) == True{} : Bool} = CL.r_le_thresh(k, m, r, hm4)
  +hm1 : {m == Nat.add(Nat.mul(r, k),
            Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n))
          : Nat} =
    CL.bucket_m1(k, m, r, hk1, hm4)
  +hq : {Nat.sub(m, Nat.mul(r, k))
         == Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n)
         : Nat} =
    CL.bucket_q(k, m, r, hm1)
  Equal.trans(Nat,
    Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))),
    Nat.sub(m, Nat.add(r, Nat.mul(r, Nat.sub(k, 1n)))),
    Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n),
    CL.sub_sub_add(m, r, Nat.mul(r, Nat.sub(k, 1n)), hrl),
    Equal.trans(Nat,
      Nat.sub(m, Nat.add(r, Nat.mul(r, Nat.sub(k, 1n)))),
      Nat.sub(m, Nat.mul(r, k)),
      Nat.add(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 1n),
      Equal.cong(Nat, Nat, z => Nat.sub(m, z),
        Nat.add(r, Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(r, k),
        Equal.trans(Nat, Nat.add(r, Nat.mul(r, Nat.sub(k, 1n))),
          Nat.add(Nat.mul(r, Nat.sub(k, 1n)), r), Nat.mul(r, k),
          NatProof.NatPrf.add_comm(r, Nat.mul(r, Nat.sub(k, 1n))),
          CL.mul_add_pred(r, k, hk1))),
      hq))

# The fill branch up to the threshold is below the level sum, at any number of
# root classes.
def CL.fill_le_lin_r(+k: Nat, +m: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(1n, r) == True{} : Bool},
    +hm4: {m == Nat.add(Nat.mul(r, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)
            : Nat},
    le: Bool, +e: {le == Nat.is_le(m, r) : Bool},
    nx: Bool, +enx: {nx == Nat.is_le(Nat.sub(m, r),
              Nat.mul(r, Nat.sub(k, 1n))) : Bool},
    nx2: Bool, +enx2: {nx2 == Nat.is_le(Nat.sub(Nat.sub(m, r),
              Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)),
              Nat.sub(k, 1n))) : Bool},
    b2: Bool, +eb2: {b2 == Nat.is_le(m, Nat.mul(r, k)) : Bool}) ->
  {Nat.is_le(B.all_candidates_fill(m, r, k),
             Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, Nat.add(m, 24n), k)))
   == True{} : Bool}:
  match le:
    case True{}:
      +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
      +hle : {Nat.is_le(m, r) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_le(m, r), e)
      +hrk : {Nat.is_le(r, Nat.mul(r, k)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(Nat.mul(r, k), Nat.mul(r, 1n), r,
          CB.CB.mul_one(r), CB.CB.is_le_mul_r(1n, k, r, hk1))
      +hmk : {Nat.is_le(m, Nat.mul(r, k)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(m, r, Nat.mul(r, k), hle, hrk)
      NatProof.Nat.is_le_trans(B.all_candidates_fill(m, r, k),
        Nat.mul(2n, m),
        Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, Nat.add(m, 24n), k)),
        CL.fill_le_2m(k, m, r, hk, hmk, le, e, nx, enx),
        CB.CB.is_le_add_self_r(Nat.mul(2n, m),
          CL.asum(k, m, r, Nat.add(m, 24n), k)))
    case False{}:
      match nx:
        case True{}:
          +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
            NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
          +hle : {Nat.is_le(m, r) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_le(m, r), e)
          +hrl : {Nat.is_le(r, m) == True{} : Bool} =
            NatProof.Nat.is_le_of_lt(r, m, CL.lt_of_le_false(m, r, hle))
          +hnx : {Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n)))
                  == True{} : Bool} =
            Equal.sym(Bool, True{},
              Nat.is_le(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), enx)
          +hmr : {Nat.add(Nat.sub(m, r), r) == m : Nat} =
            CL.sub_add_k(m, r, hrl)
          +hadd : {Nat.is_le(Nat.add(Nat.sub(m, r), r),
                      Nat.add(Nat.mul(r, Nat.sub(k, 1n)), r)) == True{}
                   : Bool} =
            CB.CB.is_le_add(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n)),
              r, r, hnx, NatProof.Nat.is_le_refl(r))
          +emk : {Nat.add(Nat.mul(r, Nat.sub(k, 1n)), r) == Nat.mul(r, k)
                  : Nat} =
            CL.mul_add_pred(r, k, hk1)
          +hmk : {Nat.is_le(m, Nat.mul(r, k)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(Nat.mul(r, k), Nat.add(Nat.sub(m, r), r),
              m, hmr, NatProof.Nat.is_le_eq_r(Nat.add(Nat.sub(m, r), r),
                Nat.add(Nat.mul(r, Nat.sub(k, 1n)), r), Nat.mul(r, k),
                emk, hadd))
          NatProof.Nat.is_le_trans(B.all_candidates_fill(m, r, k),
            Nat.mul(2n, m),
            Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, Nat.add(m, 24n), k)),
            CL.fill_le_2m(k, m, r, hk, hmk, le, e, nx, enx),
            CB.CB.is_le_add_self_r(Nat.mul(2n, m),
              CL.asum(k, m, r, Nat.add(m, 24n), k)))
        case False{}:
          match nx2:
            case True{}:
              match b2:
                case True{}:
                  +hmk : {Nat.is_le(m, Nat.mul(r, k)) == True{} : Bool} =
                    Equal.sym(Bool, True{}, Nat.is_le(m, Nat.mul(r, k)), eb2)
                  CL.fill_le_lin_r_k(k, m, r, hk, hr, hmk, le, e, nx, enx)
                case False{}:
                  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
                    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
                  +X : Nat = Nat.sub(k, 1n)
                  +cap3 : Nat = Nat.mul(Nat.mul(r, X), X)
                  +rk : Nat = Nat.mul(r, k)
                  +rem3 : Nat = Nat.sub(Nat.sub(m, r), Nat.mul(r, X))
                  +ef2 : {Nat.is_le(m, rk) == False{} : Bool} =
                    Equal.sym(Bool, False{}, Nat.is_le(m, rk), eb2)
                  +hlt : {Nat.is_lt(rk, m) == True{} : Bool} =
                    CL.lt_of_le_false(m, rk, ef2)
                  +S : Nat = Nat.sub(Nat.mul(k, k), k)
                  +s3 : Nat = Nat.add(S, 1n)
                  +hrm0 : {Nat.is_le(r, Nat.mul(r, s3)) == True{} : Bool} =
                    NatProof.Nat.is_le_eq_l(Nat.mul(r, s3), Nat.mul(r, 1n), r,
                      CB.CB.mul_one(r),
                      CB.CB.is_le_mul_r(1n, s3, r, NatProof.Nat.is_le_add_self_l(S, 1n)))
                  +eM : {Nat.add(1n, Nat.mul(r, s3)) == m : Nat} =
                    Equal.trans(Nat, Nat.add(1n, Nat.mul(r, s3)),
                      Nat.add(Nat.mul(r, s3), 1n), m,
                      NatProof.NatPrf.add_comm(1n, Nat.mul(r, s3)),
                      Equal.sym(Nat, m, Nat.add(Nat.mul(r, s3), 1n), hm4))
                  +hrm : {Nat.is_le(r, m) == True{} : Bool} =
                    NatProof.Nat.is_le_of_lt(r, m,
                      CB.CB.lt_eq_r(r, Nat.add(1n, Nat.mul(r, s3)), m, eM,
                        NatProof.Nat.is_lt_succ_of_le(r, Nat.mul(r, s3), hrm0)))
                  +hrkm : {Nat.is_le(rk, m) == True{} : Bool} =
                    NatProof.Nat.is_le_of_lt(rk, m, hlt)
                  +hnx2 : {Nat.is_le(rem3, cap3) == True{} : Bool} =
                    Equal.sym(Bool, True{}, Nat.is_le(Nat.sub(Nat.sub(m, r),
                      Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r,
                      Nat.sub(k, 1n)), Nat.sub(k, 1n))), enx2)
                  +hrem : {Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n)))
                           == Nat.sub(m, rk) : Nat} =
                    Equal.trans(Nat,
                      Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))),
                      Nat.sub(m, Nat.add(r, Nat.mul(r, Nat.sub(k, 1n)))),
                      Nat.sub(m, rk),
                      CL.sub_sub_add(m, r, Nat.mul(r, Nat.sub(k, 1n)), hrm),
                      Equal.cong(Nat, Nat, z => Nat.sub(m, z),
                        Nat.add(r, Nat.mul(r, Nat.sub(k, 1n))), rk,
                        Equal.trans(Nat,
                          Nat.add(r, Nat.mul(r, Nat.sub(k, 1n))),
                          Nat.add(Nat.mul(r, Nat.sub(k, 1n)), r), rk,
                          NatProof.NatPrf.add_comm(r, Nat.mul(r, Nat.sub(k, 1n))),
                          CL.mul_add_pred(r, k, hk1))))
                  +hq2 : {Nat.add(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), rk)
                          == m : Nat} =
                    Equal.trans(Nat,
                      Nat.add(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), rk),
                      Nat.add(Nat.sub(m, rk), rk), m,
                      Equal.cong(Nat, Nat, z => Nat.add(z, rk),
                        Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))),
                        Nat.sub(m, rk), hrem),
                      CL.sub_add_k(m, rk, hrkm))
                  +hadd : {Nat.is_le(Nat.add(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), rk),
                            Nat.add(cap3, rk)) == True{} : Bool} =
                    CB.CB.is_le_add(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))),
                      cap3, rk, rk, hnx2, NatProof.Nat.is_le_refl(rk))
                  +ecap : {Nat.add(cap3, rk) == Nat.mul(r, s3) : Nat} =
                    Equal.trans(Nat, Nat.add(Nat.mul(Nat.mul(r, X), X), Nat.mul(r, k)),
                      Nat.add(Nat.mul(r, Nat.mul(X, X)), Nat.mul(r, k)),
                      Nat.mul(r, s3),
                      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(r, k)),
                        Nat.mul(Nat.mul(r, X), X), Nat.mul(r, Nat.mul(X, X)),
                        KU.KU.mul_assoc(r, X, X)),
                      Equal.trans(Nat, Nat.add(Nat.mul(r, Nat.mul(X, X)), Nat.mul(r, k)),
                        Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(X, X))),
                        Nat.mul(r, s3),
                        NatProof.NatPrf.add_comm(Nat.mul(r, Nat.mul(X, X)), Nat.mul(r, k)),
                        Equal.trans(Nat, Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(X, X))),
                          Nat.mul(r, Nat.add(k, Nat.mul(X, X))),
                          Nat.mul(r, s3),
                          Equal.sym(Nat, Nat.mul(r, Nat.add(k, Nat.mul(X, X))),
                            Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(X, X))),
                            CB.CB.mul_add(r, k, Nat.mul(X, X))),
                          Equal.cong(Nat, Nat, z => Nat.mul(r, z),
                            Nat.add(k, Nat.mul(X, X)), s3, CL.thresh_id(k, hk1)))))
                  +h1 : {Nat.is_le(Nat.add(rem3, rk), Nat.mul(r, s3)) == True{} : Bool} =
                    NatProof.Nat.is_le_eq_r(Nat.add(rem3, rk), Nat.add(cap3, rk),
                      Nat.mul(r, s3), ecap, hadd)
                  +hms : {Nat.is_le(m, Nat.mul(r, s3)) == True{} : Bool} =
                    NatProof.Nat.is_le_eq_l(Nat.mul(r, s3), Nat.add(rem3, rk),
                      m, hq2, h1)
                  +efin : {Nat.mul(r, s3)
                           == Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(X, X)))
                           : Nat} =
                    Equal.trans(Nat, Nat.mul(r, s3),
                      Nat.mul(r, Nat.add(k, Nat.mul(X, X))),
                      Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(X, X))),
                      Equal.cong(Nat, Nat, z => Nat.mul(r, z), s3,
                        Nat.add(k, Nat.mul(X, X)),
                        Equal.sym(Nat, Nat.add(k, Nat.mul(X, X)), s3,
                          CL.thresh_id(k, hk1))),
                      CB.CB.mul_add(r, k, Nat.mul(X, X)))
                  +hm3 : {Nat.is_le(m, Nat.add(Nat.mul(r, k),
                             Nat.mul(r, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n)))))
                          == True{} : Bool} =
                    NatProof.Nat.is_le_eq_r(m, Nat.mul(r, s3),
                      Nat.add(Nat.mul(r, k),
                        Nat.mul(r, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n)))),
                      efin, hms)
                  NatProof.Nat.is_le_trans(B.all_candidates_fill(m, r, k),
                    Nat.add(Nat.mul(2n, m), Nat.sub(m, rk)),
                    Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, Nat.add(m, 24n), k)),
                    CL.fill_le_3m(k, m, r, hk, hr, hlt, hm3, le, e, nx, enx, nx2, enx2),
                    NatProof.Nat.is_le_add_l(Nat.sub(m, rk),
                      CL.asum(k, m, r, Nat.add(m, 24n), k), Nat.mul(2n, m),
                      CL.asum_ge_first(k, m, r, Nat.add(m, 24n), k,
                        NatProof.Nat.is_le_trans(1n, 24n, Nat.add(m, 24n),
                          {==}, NatProof.Nat.is_le_add_self_l(m, 24n)))))
            case False{}:
              +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
                NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
              +X : Nat = Nat.sub(k, 1n)
              +cap3 : Nat = Nat.mul(Nat.mul(r, X), X)
              +rem3 : Nat = Nat.sub(Nat.sub(m, r), Nat.mul(r, X))
              +hrem3 : {rem3 == Nat.add(cap3, 1n) : Nat} = CL.rem3_thresh(k, m, r, hk1, hm4)
              +hltX2 : {Nat.is_lt(cap3, rem3) == True{} : Bool} =
                CB.CB.lt_eq_r(cap3, Nat.add(cap3, 1n), rem3,
                  Equal.sym(Nat, rem3, Nat.add(cap3, 1n), hrem3),
                  CB.CB.lt_add_one(cap3))
              +hX1 : {Nat.is_le(1n, X) == True{} : Bool} = CL.one_le_pred(k, hk)
              +hcap3 : {Nat.is_le(1n, cap3) == True{} : Bool} =
                CL.one_le_mul(Nat.mul(r, X), X,
                  CL.one_le_mul(r, X, hr, hX1), hX1)
              +hcap4 : {Nat.is_le(1n, Nat.mul(cap3, X)) == True{} : Bool} =
                CL.one_le_mul(cap3, X, hcap3, hX1)
              +hrem4 : {Nat.sub(Nat.sub(Nat.sub(m, r), Nat.mul(r, X)), cap3) == 1n : Nat} =
                CL.rem4_one(k, m, r, hk1, hm4)
              +het3 : {Nat.is_le(Nat.sub(Nat.sub(Nat.sub(m, r), Nat.mul(r, X)), cap3),
                          Nat.mul(cap3, X)) == True{} : Bool} =
                NatProof.Nat.is_le_eq_l(Nat.mul(cap3, X), 1n,
                  Nat.sub(Nat.sub(Nat.sub(m, r), Nat.mul(r, X)), cap3),
                  Equal.sym(Nat,
                    Nat.sub(Nat.sub(Nat.sub(m, r), Nat.mul(r, X)), cap3), 1n, hrem4),
                  hcap4)
              +hval : {B.all_candidates_fill(m, r, k)
                      == Nat.add(Nat.add(Nat.add(Nat.mul(r, 1n),
                           Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), 2n)),
                         Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 3n)), 4n)
                       : Nat} =
                CL.fill4_value(k, m, r, hm4, hk1, le, e, {==}, nx, enx, {==},
                  nx2, enx2, {==},
                  Nat.is_le(Nat.sub(Nat.sub(Nat.sub(m, r), Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n))),
                    Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), Nat.sub(k, 1n))),
                  {==}, het3)
              NatProof.Nat.is_le_trans(B.all_candidates_fill(m, r, k),
                Nat.add(Nat.add(Nat.add(Nat.mul(r, 1n),
                    Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), 2n)),
                  Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 3n)), 4n),
                Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, Nat.add(m, 24n), k)),
                NatProof.Nat.is_le_eq_r(B.all_candidates_fill(m, r, k),
                  B.all_candidates_fill(m, r, k),
                  Nat.add(Nat.add(Nat.add(Nat.mul(r, 1n),
                      Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), 2n)),
                    Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 3n)), 4n),
                  hval, NatProof.Nat.is_le_refl(B.all_candidates_fill(m, r, k))),
                NatProof.Nat.is_le_trans(
                  Nat.add(Nat.add(Nat.add(Nat.mul(r, 1n),
                      Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), 2n)),
                    Nat.mul(Nat.mul(Nat.mul(r, Nat.sub(k, 1n)), Nat.sub(k, 1n)), 3n)), 4n),
                  Nat.add(Nat.mul(2n, m), Nat.sub(m, Nat.mul(r, k))),
                  Nat.add(Nat.mul(2n, m), CL.asum(k, m, r, Nat.add(m, 24n), k)),
                  CL.fill4_le(k, m, r, hk1, hr, hm4),
                  NatProof.Nat.is_le_add_l(Nat.sub(m, Nat.mul(r, k)),
                    CL.asum(k, m, r, Nat.add(m, 24n), k), Nat.mul(2n, m),
                    CL.asum_ge_first(k, m, r, Nat.add(m, 24n), k, NatProof.Nat.is_le_trans(1n, 24n, Nat.add(m, 24n), {==}, NatProof.Nat.is_le_add_self_l(m, 24n))))))

# The fill branch is below the level sum at every count up to the threshold.
def CL.fill_bound_r(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(1n, r) == True{} : Bool},
    +hM: {Nat.is_le(M, Nat.add(Nat.mul(r, Nat.add(Nat.sub(Nat.mul(k, k), k),
            1n)), 1n)) == True{} : Bool},
    le: Bool, +e: {le == Nat.is_le(M, r) : Bool},
    nx: Bool, +enx: {nx == Nat.is_le(Nat.sub(M, r),
              Nat.mul(r, Nat.sub(k, 1n))) : Bool},
    nx2: Bool, +enx2: {nx2 == Nat.is_le(Nat.sub(Nat.sub(M, r),
              Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)),
              Nat.sub(k, 1n))) : Bool},
    b3: Bool, +eb3: {b3 == Nat.is_le(M,
              Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(Nat.sub(k, 1n),
                Nat.sub(k, 1n))))) : Bool},
    b2: Bool, +eb2: {b2 == Nat.is_le(M, Nat.mul(r, k)) : Bool}) ->
  {Nat.is_le(B.all_candidates_fill(M, r, k),
             Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)))
   == True{} : Bool}:
  match b3:
    case True{}:
      match b2:
        case True{}:
          +hmk : {Nat.is_le(M, Nat.mul(r, k)) == True{} : Bool} =
            Equal.sym(Bool, True{}, Nat.is_le(M, Nat.mul(r, k)), eb2)
          CL.fill_le_lin_r_k(k, M, r, hk, hr, hmk, le, e, nx, enx)
        case False{}:
          +ef2 : {Nat.is_le(M, Nat.mul(r, k)) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_le(M, Nat.mul(r, k)), eb2)
          +hlt : {Nat.is_lt(Nat.mul(r, k), M) == True{} : Bool} =
            CL.lt_of_le_false(M, Nat.mul(r, k), ef2)
          +hm3 : {Nat.is_le(M, Nat.add(Nat.mul(r, k),
                     Nat.mul(r, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n)))))
                    == True{} : Bool} =
            Equal.sym(Bool, True{}, Nat.is_le(M, Nat.add(Nat.mul(r, k),
              Nat.mul(r, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n))))), eb3)
          +h3 : {Nat.is_le(B.all_candidates_fill(M, r, k),
                    Nat.add(Nat.mul(2n, M), Nat.sub(M, Nat.mul(r, k))))
                  == True{} : Bool} =
            CL.fill_le_3m(k, M, r, hk, hr, hlt, hm3, le, e, nx, enx, nx2, enx2)
          NatProof.Nat.is_le_trans(B.all_candidates_fill(M, r, k),
            Nat.add(Nat.mul(2n, M), Nat.sub(M, Nat.mul(r, k))),
            Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)),
            h3,
            NatProof.Nat.is_le_add_l(Nat.sub(M, Nat.mul(r, k)),
              CL.asum(k, M, r, Nat.add(M, 24n), k), Nat.mul(2n, M),
              CL.asum_ge_first(k, M, r, Nat.add(M, 24n), k,
                NatProof.Nat.is_le_trans(1n, 24n, Nat.add(M, 24n), {==},
                  NatProof.Nat.is_le_add_self_l(M, 24n)))))
    case False{}:
      +S : Nat = Nat.sub(Nat.mul(k, k), k)
      +s3 : Nat = Nat.add(S, 1n)
      +eform : {Nat.mul(r, s3)
                == Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(Nat.sub(k, 1n),
                     Nat.sub(k, 1n)))) : Nat} =
        Equal.trans(Nat, Nat.mul(r, s3),
          Nat.mul(r, Nat.add(k, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n)))),
          Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(Nat.sub(k, 1n),
            Nat.sub(k, 1n)))),
          Equal.cong(Nat, Nat, z => Nat.mul(r, z), s3,
            Nat.add(k, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n))),
            Equal.sym(Nat, Nat.add(k, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n))),
              s3, CL.thresh_id(k, NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)))),
          CB.CB.mul_add(r, k, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n))))
      +ef3 : {Nat.is_le(M, Nat.mul(r, s3)) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_le(M, Nat.mul(r, s3)),
          Nat.is_le(M, Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(Nat.sub(k, 1n),
            Nat.sub(k, 1n))))),
          False{},
          Equal.cong(Nat, Bool, z => Nat.is_le(M, z), Nat.mul(r, s3),
            Nat.add(Nat.mul(r, k), Nat.mul(r, Nat.mul(Nat.sub(k, 1n),
              Nat.sub(k, 1n)))), eform),
          Equal.sym(Bool, b3, Nat.is_le(M, Nat.add(Nat.mul(r, k),
            Nat.mul(r, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n))))), eb3))
      +hgt : {Nat.is_lt(Nat.mul(r, s3), M) == True{} : Bool} =
        CL.lt_of_le_false(M, Nat.mul(r, s3), ef3)
      +hMle : {Nat.is_le(M, Nat.add(Nat.mul(r, s3), 1n)) == True{} : Bool} =
        hM
      +h2 : {Nat.is_le(Nat.add(Nat.mul(r, s3), 1n), M) == True{} : Bool} =
        CL.le_succ_of_lt(Nat.mul(r, s3), M, hgt)
      +hm4 : {M == Nat.add(Nat.mul(r, s3), 1n) : Nat} =
        CoverList.Cover.is_le_antisym(M, Nat.add(Nat.mul(r, s3), 1n), hMle, h2)
      CL.fill_le_lin_r(k, M, r, hk, hr, hm4, le, e, nx, enx, nx2, enx2, b2, eb2)

def CL.forest_bound_lvl_r(+M: Nat, +k: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(1n, r) == True{} : Bool},
    le1: Bool, +e1: {le1 == Nat.is_le(M, r) : Bool},
    leth: Bool, +eth: {leth == Nat.is_le(M, Nat.add(Nat.mul(r,
             Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)) : Bool},
    le: Bool, +e: {le == Nat.is_le(M, r) : Bool},
    nx: Bool, +enx: {nx == Nat.is_le(Nat.sub(M, r),
              Nat.mul(r, Nat.sub(k, 1n))) : Bool},
    nx2: Bool, +enx2: {nx2 == Nat.is_le(Nat.sub(Nat.sub(M, r),
              Nat.mul(r, Nat.sub(k, 1n))), Nat.mul(Nat.mul(r, Nat.sub(k, 1n)),
              Nat.sub(k, 1n))) : Bool},
    b3: Bool, +eb3: {b3 == Nat.is_le(M, Nat.add(Nat.mul(r, k),
              Nat.mul(r, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n))))) : Bool},
    b2: Bool, +eb2: {b2 == Nat.is_le(M, Nat.mul(r, k)) : Bool}) ->
  {Nat.is_le(B.forest_bound(M, r, k),
             Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)))
   == True{} : Bool}:
  match M:
    case 0n:
      NatProof.Nat.is_le_zero_l(CL.asum(k, 0n, r, Nat.add(0n, 24n), k))
    case 1n+mp:
      match r:
        case 0n:
          Empty.absurd(
            {Nat.is_le(B.forest_bound(1n+mp, 0n, k),
               Nat.add(Nat.mul(2n, 1n+mp),
                 CL.asum(k, 1n+mp, 0n, Nat.add(1n+mp, 24n), k))) == True{}
             : Bool},
            Logic.Proof.false_ne_true(hr))
        case 1n+rp:
          match le1:
            case True{}:
            +x0 : Nat = B.forest_bound_b(1n+mp, r, k, Nat.is_le(1n+mp, r),
              Nat.is_le(1n+mp, Nat.add(Nat.mul(r,
                Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)))
              +ex : {x0 == 1n+mp : Nat} =
                Equal.trans(Nat, x0,
                  B.forest_bound_b(1n+mp, r, k, True{}, leth),
                  1n+mp,
                  Equal.trans(Nat, x0,
                    B.forest_bound_b(1n+mp, r, k, Nat.is_le(1n+mp, r), leth),
                    B.forest_bound_b(1n+mp, r, k, True{}, leth),
                    Equal.cong(Bool, Nat,
                      z => B.forest_bound_b(1n+mp, r, k,
                        Nat.is_le(1n+mp, r), z),
                      Nat.is_le(1n+mp, Nat.add(Nat.mul(r,
                        Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                      leth, Equal.sym(Bool, leth, Nat.is_le(1n+mp,
                        Nat.add(Nat.mul(r,
                          Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)), eth)),
                    Equal.cong(Bool, Nat,
                      z => B.forest_bound_b(1n+mp, r, k, z, leth),
                      Nat.is_le(1n+mp, r), True{},
                      Equal.trans(Bool, Nat.is_le(1n+mp, r), le1, True{},
                        Equal.sym(Bool, le1, Nat.is_le(1n+mp, r), e1), {==}))),
                  {==})
              +h1 : {Nat.is_le(1n+mp, Nat.mul(2n, 1n+mp)) == True{} : Bool} =
                NatProof.Nat.is_le_eq_r(1n+mp, Nat.add(1n+mp, 1n+mp),
                  Nat.mul(2n, 1n+mp),
                  Equal.sym(Nat, Nat.mul(2n, 1n+mp),
                    Nat.add(1n+mp, 1n+mp), KU.KU.two_mul_eq_add(1n+mp)),
                  NatProof.Nat.is_le_add_self_l(1n+mp, 1n+mp))
              NatProof.Nat.is_le_eq_l(
                Nat.add(Nat.mul(2n, 1n+mp), CL.asum(k, 1n+mp, r, Nat.add(1n+mp, 24n), k)), 1n+mp,
                B.forest_bound(1n+mp, r, k),
                Equal.sym(Nat, B.forest_bound(1n+mp, r, k), 1n+mp, ex),
                NatProof.Nat.is_le_trans(1n+mp, Nat.mul(2n, 1n+mp),
                  Nat.add(Nat.mul(2n, 1n+mp), CL.asum(k, 1n+mp, r, Nat.add(1n+mp, 24n), k)), h1,
                  CB.CB.is_le_add_self_r(Nat.mul(2n, 1n+mp),
                    CL.asum(k, 1n+mp, r, Nat.add(1n+mp, 24n), k))))
            case False{}:
              match leth:
                case True{}:
            +x0 : Nat = B.forest_bound_b(1n+mp, r, k, Nat.is_le(1n+mp, r),
              Nat.is_le(1n+mp, Nat.add(Nat.mul(r,
                Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)))
                  +ex : {x0 == B.all_candidates_fill(1n+mp, r, k) : Nat} =
                    Equal.trans(Nat, x0,
                      B.forest_bound_b(1n+mp, r, k, False{}, True{}),
                      B.all_candidates_fill(1n+mp, r, k),
                      Equal.trans(Nat, x0,
                        B.forest_bound_b(1n+mp, r, k, Nat.is_le(1n+mp, r),
                          True{}),
                        B.forest_bound_b(1n+mp, r, k, False{}, True{}),
                        Equal.cong(Bool, Nat,
                          z => B.forest_bound_b(1n+mp, r, k,
                            Nat.is_le(1n+mp, r), z),
                          Nat.is_le(1n+mp, Nat.add(Nat.mul(r,
                            Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                          True{},
                          Equal.trans(Bool,
                            Nat.is_le(1n+mp, Nat.add(Nat.mul(r,
                              Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                            leth, True{},
                            Equal.sym(Bool, leth, Nat.is_le(1n+mp,
                              Nat.add(Nat.mul(r,
                                Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                              eth), {==})),
                        Equal.cong(Bool, Nat,
                          z => B.forest_bound_b(1n+mp, r, k, z, True{}),
                          Nat.is_le(1n+mp, r), False{},
                          Equal.trans(Bool, Nat.is_le(1n+mp, r), le1, False{},
                            Equal.sym(Bool, le1, Nat.is_le(1n+mp, r), e1),
                            {==}))),
                      {==})
                  +hM : {Nat.is_le(1n+mp, Nat.add(Nat.mul(r,
                            Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)) == True{}
                         : Bool} =
                    Equal.sym(Bool, True{},
                      Nat.is_le(1n+mp, Nat.add(Nat.mul(r,
                        Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)), eth)
                  NatProof.Nat.is_le_eq_l(
                    Nat.add(Nat.mul(2n, 1n+mp), CL.asum(k, 1n+mp, r, Nat.add(1n+mp, 24n), k)),
                    B.all_candidates_fill(1n+mp, r, k),
                    B.forest_bound(1n+mp, r, k),
                    Equal.sym(Nat, B.forest_bound(1n+mp, r, k),
                      B.all_candidates_fill(1n+mp, r, k), ex),
                    CL.fill_bound_r(k, 1n+mp, r, hk, hr, hM, le, e, nx, enx, nx2,
                      enx2, b3, eb3, b2, eb2))
                case False{}:
                  +x0 : Nat = B.forest_bound_b(1n+mp, r, k, Nat.is_le(1n+mp, r),
                    Nat.is_le(1n+mp, Nat.add(Nat.mul(r,
                      Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)))
                  +hi : Nat = B.nat_min(r, 1n+mp)
                  +b0 : Nat = B.forest_g(1n+mp, r, k, 0n)
                  +bh : Nat = B.forest_g(1n+mp, r, k, hi)
                  +best : Nat = B.nat_min(b0, bh)
                  +cap : Nat = Nat.mul(r, Nat.mul(k, k))
                  +coeff : Nat = Nat.sub(k, 1n)
                  +kink : Nat = Nat.div(Nat.sub(cap, 1n+mp), coeff)
                  +fk : Nat = B.forest_kinks(24n, 1n+mp, r, k, hi, k, best,
                    Nat.is_le(1n+mp, Nat.sub(cap, Nat.mul(coeff, hi))),
                    Nat.is_lt(cap, 1n+mp),
                    Nat.is_le(Nat.add(kink, 1n), hi), kink)
                  +ex : {x0 == fk : Nat} =
                    Equal.trans(Nat, x0,
                      B.forest_bound_b(1n+mp, r, k, False{}, False{}), fk,
                      Equal.trans(Nat, x0,
                        B.forest_bound_b(1n+mp, r, k, Nat.is_le(1n+mp, r),
                          False{}),
                        B.forest_bound_b(1n+mp, r, k, False{}, False{}),
                        Equal.cong(Bool, Nat,
                          z => B.forest_bound_b(1n+mp, r, k,
                            Nat.is_le(1n+mp, r), z),
                          Nat.is_le(1n+mp, Nat.add(Nat.mul(r,
                            Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                          False{},
                          Equal.trans(Bool,
                            Nat.is_le(1n+mp, Nat.add(Nat.mul(r,
                              Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                            leth, False{},
                            Equal.sym(Bool, leth, Nat.is_le(1n+mp,
                              Nat.add(Nat.mul(r,
                                Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)),
                              eth), {==})),
                        Equal.cong(Bool, Nat,
                          z => B.forest_bound_b(1n+mp, r, k, z, False{}),
                          Nat.is_le(1n+mp, r), False{},
                          Equal.trans(Bool, Nat.is_le(1n+mp, r), le1, False{},
                            Equal.sym(Bool, le1, Nat.is_le(1n+mp, r), e1),
                            {==}))),
                      {==})
                  +hfk : {Nat.is_le(fk, best) == True{} : Bool} =
                    CL.fk_le(24n, 1n+mp, r, k, hi, k, best,
                      Nat.is_le(1n+mp, Nat.sub(cap, Nat.mul(coeff, hi))),
                      Nat.is_lt(cap, 1n+mp),
                      Nat.is_le(Nat.add(kink, 1n), hi), kink)
                  +hbest : {Nat.is_le(best, b0) == True{} : Bool} =
                    CT.CT.nat_min_le_l(b0, bh)
                  +h0 : {Nat.is_le(b0,
                            Nat.add(Nat.mul(2n, 1n+mp), CL.asum(k, 1n+mp, r, Nat.add(1n+mp, 24n), k)))
                         == True{} : Bool} =
                    CL.forest_g_lvl_r(1n+mp, k, r)
                  NatProof.Nat.is_le_eq_l(
                    Nat.add(Nat.mul(2n, 1n+mp), CL.asum(k, 1n+mp, r, Nat.add(1n+mp, 24n), k)), fk,
                    B.forest_bound(1n+mp, r, k),
                    Equal.sym(Nat, B.forest_bound(1n+mp, r, k), fk, ex),
                    NatProof.Nat.is_le_trans(fk, best,
                      Nat.add(Nat.mul(2n, 1n+mp), CL.asum(k, 1n+mp, r, Nat.add(1n+mp, 24n), k)),
                      hfk, NatProof.Nat.is_le_trans(best, b0,
                        Nat.add(Nat.mul(2n, 1n+mp), CL.asum(k, 1n+mp, r, Nat.add(1n+mp, 24n), k)),
                        hbest, h0)))

def CL.asum_part_r(+k: Nat, +p1: Nat, +p2: Nat, +fuel: Nat, +pow: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool}) ->
  {Nat.is_le(CL.asum(k, Nat.add(p1, p2), r, fuel, Nat.mul(pow, k)),
             Nat.add(CL.asum(k, p1, 1n, fuel, pow),
               CL.asum(k, p2, Nat.sub(r, 1n), fuel, pow))) == True{} : Bool}:
  match fuel:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+f:
      +pw : Nat = Nat.mul(pow, k)
      +ih : {Nat.is_le(CL.asum(k, Nat.add(p1, p2), r, f, Nat.mul(pw, k)),
                       Nat.add(CL.asum(k, p1, 1n, f, pw),
                         CL.asum(k, p2, Nat.sub(r, 1n), f, pw)))
             == True{} : Bool} =
        CL.asum_part_r(k, p1, p2, f, pw, r, hk, hr)

      +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
      +hhead0 : {Nat.is_le(Nat.sub(Nat.add(p1, p2), Nat.mul(r, pw)),
                           Nat.add(Nat.sub(p1, pw),
                             Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pw))))
                 == True{} : Bool} =
        CL.lev_part(p1, p2, r, pw, hr)
      +hpow : {Nat.is_le(pow, pw) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(pw, Nat.mul(pow, 1n), pow,
          CB.CB.mul_one(pow), CB.CB.is_le_mul_r(1n, k, pow, hk1))
      +hpp1 : {Nat.is_le(Nat.sub(p1, pw), Nat.sub(p1, Nat.mul(1n, pow))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.sub(p1, pw), Nat.sub(p1, pow),
          Nat.sub(p1, Nat.mul(1n, pow)),
          Equal.cong(Nat, Nat, z => Nat.sub(p1, z), pow, Nat.mul(1n, pow),
            Equal.sym(Nat, Nat.mul(1n, pow), pow, CB.CB.mul_one_l(pow))),
          CL.sub_le_l(p1, pow, pw, hpow))
      +hpp2 : {Nat.is_le(Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pw)),
                          Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow))) == True{}
               : Bool} =
        CL.sub_le_l(p2, Nat.mul(Nat.sub(r, 1n), pow),
          Nat.mul(Nat.sub(r, 1n), pw),
          CB.CB.is_le_mul_r(pow, pw, Nat.sub(r, 1n), hpow))
      +hheadB : {Nat.is_le(Nat.sub(Nat.add(p1, p2), Nat.mul(r, pw)),
                           Nat.add(Nat.sub(p1, Nat.mul(1n, pow)),
                             Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow))))
                 == True{} : Bool} =
        NatProof.Nat.is_le_trans(
          Nat.sub(Nat.add(p1, p2), Nat.mul(r, pw)),
          Nat.add(Nat.sub(p1, pw), Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pw))),
          Nat.add(Nat.sub(p1, Nat.mul(1n, pow)), Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow))),
          hhead0,
          CB.CB.is_le_add(Nat.sub(p1, pw), Nat.sub(p1, Nat.mul(1n, pow)),
            Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pw)),
            Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow)), hpp1, hpp2))
      +hL : Nat = Nat.sub(Nat.add(p1, p2), Nat.mul(r, pw))
      +hR : Nat = Nat.add(Nat.sub(p1, Nat.mul(1n, pow)),
                    Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow)))
      +tL : Nat = CL.asum(k, Nat.add(p1, p2), r, f, Nat.mul(pw, k))
      +tR : Nat = Nat.add(CL.asum(k, p1, 1n, f, pw),
                    CL.asum(k, p2, Nat.sub(r, 1n), f, pw))
      +hcomb : {Nat.is_le(Nat.add(hL, tL), Nat.add(hR, tR)) == True{} : Bool} =
        CB.CB.is_le_add(hL, hR, tL, tR, hheadB, ih)
      +e4 : {Nat.add(hR, tR)
             == Nat.add(Nat.add(Nat.sub(p1, Nat.mul(1n, pow)),
                 CL.asum(k, p1, 1n, f, pw)),
               Nat.add(Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow)),
                 CL.asum(k, p2, Nat.sub(r, 1n), f, pw))) : Nat} =
        CB.CB.add4(Nat.sub(p1, Nat.mul(1n, pow)),
          Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow)),
          CL.asum(k, p1, 1n, f, pw), CL.asum(k, p2, Nat.sub(r, 1n), f, pw))
      CL.le_r(Nat.add(hL, tL), Nat.add(hR, tR),
        Nat.add(Nat.add(Nat.sub(p1, Nat.mul(1n, pow)),
            CL.asum(k, p1, 1n, f, pw)),
          Nat.add(Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow)),
            CL.asum(k, p2, Nat.sub(r, 1n), f, pw))),
        e4, hcomb)

# Dropping one more from a truncated difference costs at most one.
def CL.sub_pred_one(+b: Nat, +j: Nat) ->
  {Nat.is_le(Nat.sub(b, j), Nat.add(1n, Nat.sub(b, Nat.add(1n, j))))
   == True{} : Bool}:
  match b:
    case 0n:
      NatProof.Nat.is_le_zero_l(Nat.add(1n, Nat.sub(0n, Nat.add(1n, j))))
    case 1n+bp:
      match j:
        case 0n:
          NatProof.Nat.is_le_eq_r(bp, bp, Nat.sub(bp, 0n),
            Equal.sym(Nat, Nat.sub(bp, 0n), bp, CL.sub_zero_r(bp)),
            NatProof.Nat.is_le_refl(bp))
        case 1n+jq:
          CL.sub_pred_one(bp, jq)

# `sub(a+b, j) <= a + sub(b, j)`.
def CL.sub_add_le(+a: Nat, +b: Nat, +j: Nat) ->
  {Nat.is_le(Nat.sub(Nat.add(a, b), j), Nat.add(a, Nat.sub(b, j)))
   == True{} : Bool}:
  match a:
    case 0n:
      NatProof.Nat.is_le_eq_r(Nat.sub(b, j), Nat.sub(b, j), Nat.add(0n, Nat.sub(b, j)),
        {==}, NatProof.Nat.is_le_refl(Nat.sub(b, j)))
    case 1n+ap:
      match j:
        case 0n:
          NatProof.Nat.is_le_add_l(b, Nat.sub(b, 0n), ap,
            NatProof.Nat.is_le_eq_r(b, b, Nat.sub(b, 0n),
              Equal.sym(Nat, Nat.sub(b, 0n), b, CL.sub_zero_r(b)),
              NatProof.Nat.is_le_refl(b)))
        case 1n+jq:
          +ih : {Nat.is_le(Nat.sub(Nat.add(ap, b), jq), Nat.add(ap, Nat.sub(b, jq)))
                 == True{} : Bool} =
            CL.sub_add_le(ap, b, jq)
          +h : {Nat.is_le(Nat.sub(b, jq), Nat.add(1n, Nat.sub(b, Nat.add(1n, jq))))
                == True{} : Bool} =
            CL.sub_pred_one(b, jq)
          +h2 : {Nat.is_le(Nat.add(ap, Nat.sub(b, jq)),
                     Nat.add(ap, Nat.add(1n, Nat.sub(b, Nat.add(1n, jq)))))
                 == True{} : Bool} =
            NatProof.Nat.is_le_add_l(Nat.sub(b, jq),
              Nat.add(1n, Nat.sub(b, Nat.add(1n, jq))), ap, h)
          +e : {Nat.add(ap, Nat.add(1n, Nat.sub(b, Nat.add(1n, jq))))
                == Nat.add(1n+ap, Nat.sub(b, Nat.add(1n, jq))) : Nat} =
            Equal.trans(Nat,
              Nat.add(ap, Nat.add(1n, Nat.sub(b, Nat.add(1n, jq)))),
              Nat.add(Nat.add(ap, 1n), Nat.sub(b, Nat.add(1n, jq))),
              Nat.add(1n+ap, Nat.sub(b, Nat.add(1n, jq))),
              Equal.sym(Nat, Nat.add(Nat.add(ap, 1n), Nat.sub(b, Nat.add(1n, jq))),
                Nat.add(ap, 1n+Nat.sub(b, Nat.add(1n, jq))),
                NatProof.NatPrf.add_assoc(ap, 1n, Nat.sub(b, Nat.add(1n, jq)))),
              Equal.cong(Nat, Nat, z => Nat.add(z, Nat.sub(b, Nat.add(1n, jq))),
                Nat.add(ap, 1n), 1n+ap, NatProof.NatPrf.add_comm(ap, 1n)))
          NatProof.Nat.is_le_trans(Nat.sub(Nat.add(ap, b), jq),
            Nat.add(ap, Nat.sub(b, jq)),
            Nat.add(1n+ap, Nat.sub(b, Nat.add(1n, jq))), ih,
            NatProof.Nat.is_le_eq_r(Nat.add(ap, Nat.sub(b, jq)),
              Nat.add(ap, Nat.add(1n, Nat.sub(b, Nat.add(1n, jq)))),
              Nat.add(1n+ap, Nat.sub(b, Nat.add(1n, jq))), e, h2))

# `sub(X,1) + sub(Y,rp) >= sub(X+Y, 1+rp)`.
def CL.sub_pair(+X: Nat, +Y: Nat, +rp: Nat) ->
  {Nat.is_le(Nat.sub(Nat.add(X, Y), Nat.add(1n, rp)),
             Nat.add(Nat.sub(X, 1n), Nat.sub(Y, rp))) == True{} : Bool}:
  match X:
    case 0n:
      NatProof.Nat.is_le_trans(Nat.sub(Y, Nat.add(1n, rp)), Nat.sub(Y, rp),
        Nat.add(Nat.sub(0n, 1n), Nat.sub(Y, rp)),
        CL.sub_le_l(Y, rp, Nat.add(1n, rp), NatProof.Nat.is_le_add_self_l(1n, rp)),
        NatProof.Nat.is_le_eq_r(Nat.sub(Y, rp), Nat.sub(Y, rp),
          Nat.add(Nat.sub(0n, 1n), Nat.sub(Y, rp)),
          Equal.sym(Nat, Nat.add(Nat.sub(0n, 1n), Nat.sub(Y, rp)), Nat.sub(Y, rp),
            {==}), NatProof.Nat.is_le_refl(Nat.sub(Y, rp))))
    case 1n+xp:
      NatProof.Nat.is_le_eq_r(Nat.sub(Nat.add(xp, Y), rp),
        Nat.add(xp, Nat.sub(Y, rp)),
        Nat.add(Nat.sub(1n+xp, 1n), Nat.sub(Y, rp)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Nat.sub(Y, rp)),
          xp, Nat.sub(1n+xp, 1n), Equal.sym(Nat, Nat.sub(1n+xp, 1n), xp,
            CL.sub_zero_r(xp))),
        CL.sub_add_le(xp, Y, rp))

# A level sum of a partition is at most the one-class sum plus the
# `r-1`-class sum, level by level.
def CL.asum_le_part(+k: Nat, +p1: Nat, +p2: Nat, +r: Nat, +fuel: Nat, +pow: Nat,
    +hr: {Nat.is_le(2n, r) == True{} : Bool}) ->
  {Nat.is_le(CL.asum(k, Nat.add(p1, p2), r, fuel, pow),
             Nat.add(CL.asum(k, p1, 1n, fuel, pow),
               CL.asum(k, p2, Nat.sub(r, 1n), fuel, pow))) == True{} : Bool}:
  match fuel:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+f:
      +ih : {Nat.is_le(CL.asum(k, Nat.add(p1, p2), r, f, Nat.mul(pow, k)),
                       Nat.add(CL.asum(k, p1, 1n, f, Nat.mul(pow, k)),
                         CL.asum(k, p2, Nat.sub(r, 1n), f, Nat.mul(pow, k))))
             == True{} : Bool} =
        CL.asum_le_part(k, p1, p2, r, f, Nat.mul(pow, k), hr)
      +hhead0 : {Nat.is_le(Nat.sub(Nat.add(p1, p2), Nat.mul(r, pow)),
                          Nat.add(Nat.sub(p1, pow),
                            Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow))))
                == True{} : Bool} =
        CL.lev_part(p1, p2, r, pow, hr)
      +hhead : {Nat.is_le(Nat.sub(Nat.add(p1, p2), Nat.mul(r, pow)),
                          Nat.add(Nat.sub(p1, Nat.mul(1n, pow)),
                            Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow))))
                == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.sub(Nat.add(p1, p2), Nat.mul(r, pow)),
          Nat.add(Nat.sub(p1, pow), Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow))),
          Nat.add(Nat.sub(p1, Nat.mul(1n, pow)),
            Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow))),
          Equal.cong(Nat, Nat, z => Nat.add(z, Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow))),
            Nat.sub(p1, pow), Nat.sub(p1, Nat.mul(1n, pow)),
            Equal.cong(Nat, Nat, z => Nat.sub(p1, z), pow, Nat.mul(1n, pow),
              Equal.sym(Nat, Nat.mul(1n, pow), pow, CB.CB.mul_one_l(pow)))),
          hhead0)
      +hcomb : {Nat.is_le(
                  Nat.add(Nat.sub(Nat.add(p1, p2), Nat.mul(r, pow)),
                    CL.asum(k, Nat.add(p1, p2), r, f, Nat.mul(pow, k))),
                  Nat.add(
                    Nat.add(Nat.sub(p1, Nat.mul(1n, pow)), Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow))),
                    Nat.add(CL.asum(k, p1, 1n, f, Nat.mul(pow, k)),
                      CL.asum(k, p2, Nat.sub(r, 1n), f, Nat.mul(pow, k)))))
                == True{} : Bool} =
        CB.CB.is_le_add(Nat.sub(Nat.add(p1, p2), Nat.mul(r, pow)),
          Nat.add(Nat.sub(p1, Nat.mul(1n, pow)), Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow))),
          CL.asum(k, Nat.add(p1, p2), r, f, Nat.mul(pow, k)),
          Nat.add(CL.asum(k, p1, 1n, f, Nat.mul(pow, k)),
            CL.asum(k, p2, Nat.sub(r, 1n), f, Nat.mul(pow, k))),
          hhead, ih)
      +eR : {Nat.add(
               Nat.add(Nat.sub(p1, Nat.mul(1n, pow)), Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow))),
               Nat.add(CL.asum(k, p1, 1n, f, Nat.mul(pow, k)),
                 CL.asum(k, p2, Nat.sub(r, 1n), f, Nat.mul(pow, k))))
             == Nat.add(CL.asum(k, p1, 1n, Nat.add(1n, f), pow),
                  CL.asum(k, p2, Nat.sub(r, 1n), Nat.add(1n, f), pow)) : Nat} =
        CB.CB.add4(Nat.sub(p1, Nat.mul(1n, pow)), Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow)),
          CL.asum(k, p1, 1n, f, Nat.mul(pow, k)),
          CL.asum(k, p2, Nat.sub(r, 1n), f, Nat.mul(pow, k)))
      CL.le_r(Nat.add(Nat.sub(Nat.add(p1, p2), Nat.mul(r, pow)),
            CL.asum(k, Nat.add(p1, p2), r, f, Nat.mul(pow, k))),
        Nat.add(Nat.add(Nat.sub(p1, Nat.mul(1n, pow)),
              Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow))),
          Nat.add(CL.asum(k, p1, 1n, f, Nat.mul(pow, k)),
            CL.asum(k, p2, Nat.sub(r, 1n), f, Nat.mul(pow, k)))),
        Nat.add(CL.asum(k, p1, 1n, Nat.add(1n, f), pow),
          CL.asum(k, p2, Nat.sub(r, 1n), Nat.add(1n, f), pow)),
        eR,
        CL.le_l(Nat.add(Nat.sub(Nat.add(p1, p2), Nat.mul(r, pow)),
              CL.asum(k, Nat.add(p1, p2), r, f, Nat.mul(pow, k))),
          CL.asum(k, Nat.add(p1, p2), r, 1n+f, pow),
          Nat.add(Nat.add(Nat.sub(p1, Nat.mul(1n, pow)),
                Nat.sub(p2, Nat.mul(Nat.sub(r, 1n), pow))),
            Nat.add(CL.asum(k, p1, 1n, f, Nat.mul(pow, k)),
              CL.asum(k, p2, Nat.sub(r, 1n), f, Nat.mul(pow, k)))),
          {==}, hcomb))

def CL.ixlb_term_r(+k: Nat, +M: Nat, +p: Nat, +q: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hrM: {Nat.is_le(r, M) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hp1: {Nat.is_le(1n, p) == True{} : Bool},
    +hq1: {Nat.is_le(1n, q) == True{} : Bool},
    +hpM: {Nat.is_lt(p, M) == True{} : Bool},
    +hqM: {Nat.is_lt(q, M) == True{} : Bool},
    +hM: {M == Nat.add(p, q) : Nat},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M),
       CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
     Nat.add(M, Nat.add(CL.ix(p, CL.vals(k, M)),
       CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n))))) == True{} : Bool}:
  +xs : +List<Nat> = CL.vals(k, M)
  +hr1 : {Nat.is_le(1n, r) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr)
  +Ap : Nat = CL.asum(k, p, 1n, Nat.add(p, 24n), k)
  +Bq : Nat = CL.asum(k, q, Nat.sub(r, 1n), Nat.add(q, 24n), k)
  +P2 : Nat = Nat.add(Nat.mul(2n, p), Ap)
  +Q2 : Nat = Nat.add(Nat.mul(2n, q), Bq)
  +S1 : Nat = Nat.sub(P2, 1n)
  +S2 : Nat = Nat.sub(Q2, Nat.sub(r, 1n))
  +F : Nat = Nat.add(q, 24n)
  +eJ : {Nat.add(1n, Nat.sub(r, 2n)) == Nat.sub(r, 1n) : Nat} =
    CL.add_one_sub_two(r, hr)
  +hsm0 : {Nat.is_le(
             Nat.sub(Nat.add(Nat.mul(2n, q),
               CL.asum(k, q, Nat.add(1n, Nat.sub(r, 2n)), F, k)),
               Nat.add(1n, Nat.sub(r, 2n))),
             CL.sm(xs, q, Nat.add(1n, Nat.sub(r, 2n)), 0n)) == True{} : Bool} =
    CL.sm_lb(k, xs, M, F, q, q, 0n, Nat.sub(r, 2n), htab, hqM,
      Equal.sym(Nat, Nat.add(q, 0n), q, NatProof.NatPrf.add_zero(q)),
      NatProof.Nat.is_le_refl(F), hk)
  +eA1 : {CL.asum(k, q, Nat.add(1n, Nat.sub(r, 2n)), F, k)
          == Bq : Nat} =
    Equal.cong(Nat, Nat, z => CL.asum(k, q, z, F, k),
      Nat.add(1n, Nat.sub(r, 2n)), Nat.sub(r, 1n), eJ)
  +eL1 : {Nat.add(Nat.mul(2n, q),
             CL.asum(k, q, Nat.add(1n, Nat.sub(r, 2n)), F, k))
          == Nat.add(Nat.mul(2n, q), Bq) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, q), z),
      CL.asum(k, q, Nat.add(1n, Nat.sub(r, 2n)), F, k), Bq, eA1)
  +eL : {Nat.sub(Nat.add(Nat.mul(2n, q),
             CL.asum(k, q, Nat.add(1n, Nat.sub(r, 2n)), F, k)),
             Nat.add(1n, Nat.sub(r, 2n)))
         == S2 : Nat} =
    Equal.trans(Nat,
      Nat.sub(Nat.add(Nat.mul(2n, q),
        CL.asum(k, q, Nat.add(1n, Nat.sub(r, 2n)), F, k)),
        Nat.add(1n, Nat.sub(r, 2n))),
      Nat.sub(Nat.add(Nat.mul(2n, q), Bq), Nat.add(1n, Nat.sub(r, 2n))),
      S2,
      Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(1n, Nat.sub(r, 2n))),
        Nat.add(Nat.mul(2n, q),
          CL.asum(k, q, Nat.add(1n, Nat.sub(r, 2n)), F, k)),
        Nat.add(Nat.mul(2n, q), Bq), eL1),
      Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Nat.mul(2n, q), Bq), z),
        Nat.add(1n, Nat.sub(r, 2n)), Nat.sub(r, 1n), eJ))
  +eR : {CL.sm(xs, q, Nat.add(1n, Nat.sub(r, 2n)), 0n)
         == CL.sm(xs, q, Nat.sub(r, 1n), 0n) : Nat} =
    Equal.cong(Nat, Nat, z => CL.sm(xs, q, z, 0n),
      Nat.add(1n, Nat.sub(r, 2n)), Nat.sub(r, 1n), eJ)
  +hsm1 : {Nat.is_le(S2, CL.sm(xs, q, Nat.add(1n, Nat.sub(r, 2n)), 0n))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(CL.sm(xs, q, Nat.add(1n, Nat.sub(r, 2n)), 0n),
      Nat.sub(Nat.add(Nat.mul(2n, q),
        CL.asum(k, q, Nat.add(1n, Nat.sub(r, 2n)), F, k)),
        Nat.add(1n, Nat.sub(r, 2n))),
      S2, eL, hsm0)
  +hsm2 : {Nat.is_le(S2, CL.sm(xs, q, Nat.sub(r, 1n), 0n))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(S2, CL.sm(xs, q, Nat.add(1n, Nat.sub(r, 2n)), 0n),
      CL.sm(xs, q, Nat.sub(r, 1n), 0n), eR, hsm1)
  +hsm : {Nat.is_le(S2, CL.mx(xs, q, Nat.sub(r, 1n))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(S2, CL.sm(xs, q, Nat.sub(r, 1n), 0n),
      CL.mx(xs, q, Nat.sub(r, 1n)),
      Equal.sym(Nat, CL.mx(xs, q, Nat.sub(r, 1n)),
        CL.sm(xs, q, Nat.sub(r, 1n), 0n),
        CL.mx_sm(xs, q, Nat.sub(r, 1n), hq1)), hsm2)
  +hix : {Nat.is_le(S1, CL.ix(p, xs)) == True{} : Bool} =
    CL.tlbk_get(k, xs, M, 0n, p, htab, hpM)
  +hP0 : {Nat.is_le(P2, Nat.add(1n, S1)) == True{} : Bool} =
    CL.le_add_sub(P2, 1n)
  +hP : {Nat.is_le(P2, Nat.add(S1, 1n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(P2, Nat.add(1n, S1), Nat.add(S1, 1n),
      NatProof.NatPrf.add_comm(1n, S1), hP0)
  +hQ0 : {Nat.is_le(Q2, Nat.add(Nat.sub(r, 1n), S2)) == True{} : Bool} =
    CL.le_add_sub(Q2, Nat.sub(r, 1n))
  +hQ : {Nat.is_le(Q2, Nat.add(S2, Nat.sub(r, 1n))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Q2, Nat.add(Nat.sub(r, 1n), S2),
      Nat.add(S2, Nat.sub(r, 1n)),
      NatProof.NatPrf.add_comm(Nat.sub(r, 1n), S2), hQ0)
  +hsum : {Nat.is_le(Nat.add(P2, Q2),
             Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(r, 1n))))
           == True{} : Bool} =
    CB.CB.is_le_add(P2, Nat.add(S1, 1n), Q2, Nat.add(S2, Nat.sub(r, 1n)),
      hP, hQ)
  +eM2 : {Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)) == Nat.mul(2n, M) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)),
      Nat.mul(2n, Nat.add(p, q)), Nat.mul(2n, M),
      Equal.sym(Nat, Nat.mul(2n, Nat.add(p, q)),
        Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)), CB.CB.mul_add(2n, p, q)),
      Equal.cong(Nat, Nat, z => Nat.mul(2n, z), Nat.add(p, q), M,
        Equal.sym(Nat, M, Nat.add(p, q), hM)))
  +e_l1 : {Nat.add(P2, Q2)
           == Nat.add(Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)),
                Nat.add(Ap, Bq)) : Nat} =
    CB.CB.add4(Nat.mul(2n, p), Ap, Nat.mul(2n, q), Bq)
  +e_l2 : {Nat.add(Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)), Nat.add(Ap, Bq))
           == Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(Ap, Bq)),
      Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)), Nat.mul(2n, M), eM2)
  +e_left : {Nat.add(P2, Q2) == Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq))
             : Nat} =
    Equal.trans(Nat, Nat.add(P2, Q2),
      Nat.add(Nat.add(Nat.mul(2n, p), Nat.mul(2n, q)), Nat.add(Ap, Bq)),
      Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)), e_l1, e_l2)
  +e_r1 : {Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(r, 1n)))
           == Nat.add(Nat.add(S1, S2), Nat.add(1n, Nat.sub(r, 1n))) : Nat} =
    CB.CB.add4(S1, 1n, S2, Nat.sub(r, 1n))
  +e_r2 : {Nat.add(Nat.add(S1, S2), Nat.add(1n, Nat.sub(r, 1n)))
           == Nat.add(Nat.add(S1, S2), r) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(S1, S2), z),
      Nat.add(1n, Nat.sub(r, 1n)), r, CL.one_add_pred(r, hr1))
  +e_right : {Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(r, 1n)))
              == Nat.add(Nat.add(S1, S2), r) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(r, 1n))),
      Nat.add(Nat.add(S1, S2), Nat.add(1n, Nat.sub(r, 1n))),
      Nat.add(Nat.add(S1, S2), r), e_r1, e_r2)
  +hS0 : {Nat.is_le(Nat.add(P2, Q2), Nat.add(Nat.add(S1, S2), r))
          == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(P2, Q2),
      Nat.add(Nat.add(S1, 1n), Nat.add(S2, Nat.sub(r, 1n))),
      Nat.add(Nat.add(S1, S2), r), e_right, hsum)
  +hS : {Nat.is_le(Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)),
                   Nat.add(Nat.add(S1, S2), r)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(Nat.add(S1, S2), r),
      Nat.add(P2, Q2), Nat.add(Nat.mul(2n, M), Nat.add(Ap, Bq)),
      e_left, hS0)
  +AMM : Nat = CL.asum(k, M, r, Nat.add(M, 24n), k)
  +hpadp : {CL.asum(k, p, 1n, Nat.add(M, 24n), k) == Ap : Nat} =
    CL.asum_pad_to(k, p, 1n, Nat.add(p, 24n), Nat.add(M, 24n), k,
      NatProof.Nat.is_le_trans(p, Nat.add(p, 24n), CL.pshift(k, Nat.add(p, 24n), k),
        CB.CB.is_le_add_self_r(p, 24n),
        NatProof.Nat.is_le_trans(Nat.add(p, 24n), Nat.add(k, Nat.add(p, 24n)),
          CL.pshift(k, Nat.add(p, 24n), k),
          NatProof.Nat.is_le_add_self_l(k, Nat.add(p, 24n)),
          CL.pshift_lb(k, Nat.add(p, 24n), k, hk1, hk))),
      NatProof.Nat.is_le_add_r(p, M, 24n, NatProof.Nat.is_le_of_lt(p, M, hpM)),
      {==}, hk1)
  +hpadq : {CL.asum(k, q, Nat.sub(r, 1n), Nat.add(M, 24n), k) == Bq : Nat} =
    CL.asum_pad_to(k, q, Nat.sub(r, 1n), Nat.add(q, 24n), Nat.add(M, 24n), k,
      NatProof.Nat.is_le_trans(q, Nat.add(q, 24n), CL.pshift(k, Nat.add(q, 24n), k),
        CB.CB.is_le_add_self_r(q, 24n),
        NatProof.Nat.is_le_trans(Nat.add(q, 24n), Nat.add(k, Nat.add(q, 24n)),
          CL.pshift(k, Nat.add(q, 24n), k),
          NatProof.Nat.is_le_add_self_l(k, Nat.add(q, 24n)),
          CL.pshift_lb(k, Nat.add(q, 24n), k, hk1, hk))),
      NatProof.Nat.is_le_add_r(q, M, 24n, NatProof.Nat.is_le_of_lt(q, M, hqM)),
      CL.one_le_pred(r, hr), hk1)
  +h1a : {Nat.is_le(AMM,
             Nat.add(CL.asum(k, p, 1n, Nat.add(M, 24n), k),
               CL.asum(k, q, Nat.sub(r, 1n), Nat.add(M, 24n), k))) == True{}
           : Bool} =
    NatProof.Nat.is_le_eq_l(
      Nat.add(CL.asum(k, p, 1n, Nat.add(M, 24n), k),
        CL.asum(k, q, Nat.sub(r, 1n), Nat.add(M, 24n), k)),
      CL.asum(k, Nat.add(p, q), r, Nat.add(M, 24n), k), AMM,
      Equal.sym(Nat, AMM, CL.asum(k, Nat.add(p, q), r, Nat.add(M, 24n), k),
        Equal.cong(Nat, Nat, z => CL.asum(k, z, r, Nat.add(M, 24n), k),
          M, Nat.add(p, q), hM)),
      CL.asum_le_part(k, p, q, r, Nat.add(M, 24n), k, hr))
  +h1 : {Nat.is_le(AMM, Nat.add(Ap, Bq)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(AMM,
      Nat.add(CL.asum(k, p, 1n, Nat.add(M, 24n), k),
        CL.asum(k, q, Nat.sub(r, 1n), Nat.add(M, 24n), k)),
      Nat.add(Ap, Bq),
      Equal.trans(Nat,
        Nat.add(CL.asum(k, p, 1n, Nat.add(M, 24n), k),
          CL.asum(k, q, Nat.sub(r, 1n), Nat.add(M, 24n), k)),
        Nat.add(Ap, CL.asum(k, q, Nat.sub(r, 1n), Nat.add(M, 24n), k)),
        Nat.add(Ap, Bq),
        Equal.cong(Nat, Nat,
          z => Nat.add(z, CL.asum(k, q, Nat.sub(r, 1n), Nat.add(M, 24n), k)),
          CL.asum(k, p, 1n, Nat.add(M, 24n), k), Ap, hpadp),
        Equal.cong(Nat, Nat, z => Nat.add(Ap, z),
          CL.asum(k, q, Nat.sub(r, 1n), Nat.add(M, 24n), k), Bq, hpadq)),
      h1a)
  +hA : {Nat.is_le(Nat.add(AMM, r), Nat.add(M, Nat.add(Ap, Bq))) == True{}
         : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(AMM, r), Nat.add(Nat.add(Ap, Bq), r),
      Nat.add(M, Nat.add(Ap, Bq)),
      NatProof.Nat.is_le_add_r(AMM, Nat.add(Ap, Bq), r, h1),
      NatProof.Nat.is_le_eq_l(Nat.add(M, Nat.add(Ap, Bq)),
        Nat.add(r, Nat.add(Ap, Bq)), Nat.add(Nat.add(Ap, Bq), r),
        NatProof.NatPrf.add_comm(r, Nat.add(Ap, Bq)),
        NatProof.Nat.is_le_add_r(r, M, Nat.add(Ap, Bq), hrM)))
  +hIM : {Nat.is_le(Nat.add(S1, S2),
             Nat.add(CL.ix(p, xs), CL.mx(xs, q, Nat.sub(r, 1n))))
           == True{} : Bool} =
    CB.CB.is_le_add(S1, CL.ix(p, xs), S2, CL.mx(xs, q, Nat.sub(r, 1n)),
      hix, hsm)
  +hMIM : {Nat.is_le(Nat.add(M, Nat.add(S1, S2)),
              Nat.add(M, Nat.add(CL.ix(p, xs),
                CL.mx(xs, q, Nat.sub(r, 1n))))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.add(S1, S2),
      Nat.add(CL.ix(p, xs), CL.mx(xs, q, Nat.sub(r, 1n))), M, hIM)
  +hterm : {Nat.is_le(Nat.add(Nat.mul(2n, M), AMM),
              Nat.add(M, Nat.add(S1, S2))) == True{} : Bool} =
    CL.term_arith_s(r, M, Ap, Bq, AMM, S1, S2, hA, hS, hrM)
  NatProof.Nat.is_le_trans(Nat.sub(Nat.add(Nat.mul(2n, M), AMM), r),
    Nat.add(Nat.mul(2n, M), AMM),
    Nat.add(M, Nat.add(CL.ix(p, xs), CL.mx(xs, q, Nat.sub(r, 1n)))),
    CL.sub_le_self(Nat.add(Nat.mul(2n, M), AMM), r),
    NatProof.Nat.is_le_trans(Nat.add(Nat.mul(2n, M), AMM),
      Nat.add(M, Nat.add(S1, S2)),
      Nat.add(M, Nat.add(CL.ix(p, xs), CL.mx(xs, q, Nat.sub(r, 1n)))),
      hterm, hMIM))

# A level sum falls as its class count grows.
def CL.asum_le_j(+k: Nat, +m: Nat, +j1: Nat, +j2: Nat, +fuel: Nat, +pow: Nat,
    +h: {Nat.is_le(j2, j1) == True{} : Bool}) ->
  {Nat.is_le(CL.asum(k, m, j1, fuel, pow),
             CL.asum(k, m, j2, fuel, pow)) == True{} : Bool}:
  match fuel:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+f:
      +hhead : {Nat.is_le(Nat.sub(m, Nat.mul(j1, pow)),
                          Nat.sub(m, Nat.mul(j2, pow))) == True{} : Bool} =
        CL.sub_le_l(m, Nat.mul(j2, pow), Nat.mul(j1, pow),
          CB.CB.is_le_mul_l(j2, j1, pow, h))
      +hrec : {Nat.is_le(CL.asum(k, m, j1, f, Nat.mul(pow, k)),
                         CL.asum(k, m, j2, f, Nat.mul(pow, k))) == True{}
               : Bool} =
        CL.asum_le_j(k, m, j1, j2, f, Nat.mul(pow, k), h)
      CB.CB.is_le_add(Nat.sub(m, Nat.mul(j1, pow)),
        Nat.sub(m, Nat.mul(j2, pow)),
        CL.asum(k, m, j1, f, Nat.mul(pow, k)),
        CL.asum(k, m, j2, f, Nat.mul(pow, k)), hhead, hrec)

# A truncated difference loses at most one when the bound drops by one.
def CL.sub_pred_add(+M: Nat, +x: Nat) ->
  {Nat.is_le(Nat.sub(M, x), Nat.add(1n, Nat.sub(M, Nat.add(1n, x)))) == True{}
   : Bool}:
  match M:
    case 0n:
      NatProof.Nat.is_le_zero_l(Nat.add(1n, Nat.sub(0n, Nat.add(1n, x))))
    case 1n+mp:
      match x:
        case 0n:
          NatProof.Nat.is_le_eq_r(1n+mp, 1n+mp, Nat.add(1n, Nat.sub(mp, 0n)),
            Equal.cong(Nat, Nat, z => Nat.add(1n, z), mp, Nat.sub(mp, 0n),
              Equal.sym(Nat, Nat.sub(mp, 0n), mp, CL.sub_zero_r(mp))),
            NatProof.Nat.is_le_refl(1n+mp))
        case 1n+xp:
          CL.sub_pred_add(mp, xp)

# The one-class level sum grows by at most one level's worth when the count
# grows by one.
def CL.asum_diff_le(+k: Nat, +M: Nat, +fuel: Nat, +pow: Nat,
    +hM1: {Nat.is_le(1n, M) == True{} : Bool}) ->
  {Nat.is_le(CL.asum(k, M, 1n, fuel, pow),
             Nat.add(fuel, CL.asum(k, Nat.sub(M, 1n), 1n, fuel, pow)))
   == True{} : Bool}:
  match fuel:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+f:
      +h1 : {Nat.is_le(Nat.sub(M, Nat.add(pow, 0n)),
                 Nat.add(1n, Nat.sub(Nat.sub(M, 1n), Nat.add(pow, 0n)))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.sub(M, Nat.add(pow, 0n)),
          Nat.add(1n, Nat.sub(M, Nat.add(1n, Nat.add(pow, 0n)))),
          Nat.add(1n, Nat.sub(Nat.sub(M, 1n), Nat.add(pow, 0n))),
          Equal.cong(Nat, Nat, z => Nat.add(1n, z),
            Nat.sub(M, Nat.add(1n, Nat.add(pow, 0n))), Nat.sub(Nat.sub(M, 1n), Nat.add(pow, 0n)),
            Equal.sym(Nat, Nat.sub(Nat.sub(M, 1n), Nat.add(pow, 0n)),
              Nat.sub(M, Nat.add(1n, Nat.add(pow, 0n))), CL.sub_sub_add(M, 1n, Nat.add(pow, 0n), hM1))),
          CL.sub_pred_add(M, Nat.add(pow, 0n)))
      +ih : {Nat.is_le(CL.asum(k, M, 1n, f, Nat.mul(pow, k)),
                 Nat.add(f, CL.asum(k, Nat.sub(M, 1n), 1n, f, Nat.mul(pow, k))))
               == True{} : Bool} =
        CL.asum_diff_le(k, M, f, Nat.mul(pow, k), hM1)
      NatProof.Nat.is_le_eq_r(
        Nat.add(Nat.sub(M, Nat.add(pow, 0n)), CL.asum(k, M, 1n, f, Nat.mul(pow, k))),
        Nat.add(Nat.add(1n, Nat.sub(Nat.sub(M, 1n), Nat.add(pow, 0n))),
          Nat.add(f, CL.asum(k, Nat.sub(M, 1n), 1n, f, Nat.mul(pow, k)))),
        Nat.add(Nat.add(1n, f),
          Nat.add(Nat.sub(Nat.sub(M, 1n), Nat.add(pow, 0n)),
            CL.asum(k, Nat.sub(M, 1n), 1n, f, Nat.mul(pow, k)))),
        CB.CB.add4(1n, Nat.sub(Nat.sub(M, 1n), Nat.add(pow, 0n)), f,
          CL.asum(k, Nat.sub(M, 1n), 1n, f, Nat.mul(pow, k))),
        CB.CB.is_le_add(Nat.sub(M, Nat.add(pow, 0n)),
          Nat.add(1n, Nat.sub(Nat.sub(M, 1n), Nat.add(pow, 0n))),
          CL.asum(k, M, 1n, f, Nat.mul(pow, k)),
          Nat.add(f, CL.asum(k, Nat.sub(M, 1n), 1n, f, Nat.mul(pow, k))),
          h1, ih))

# `25 + (M-1) = M + 24`.
def CL.add25_pred(+M: Nat,
    +hM1: {Nat.is_le(1n, M) == True{} : Bool}) ->
  {Nat.add(25n, Nat.sub(M, 1n)) == Nat.add(M, 24n) : Nat}:
  Equal.trans(Nat, Nat.add(25n, Nat.sub(M, 1n)),
    Nat.add(Nat.add(1n, 24n), Nat.sub(M, 1n)),
    Nat.add(M, 24n),
    Equal.cong(Nat, Nat, z => Nat.add(z, Nat.sub(M, 1n)), 25n, Nat.add(1n, 24n), {==}),
    Equal.trans(Nat, Nat.add(Nat.add(1n, 24n), Nat.sub(M, 1n)),
      Nat.add(1n, Nat.add(24n, Nat.sub(M, 1n))),
      Nat.add(M, 24n),
      NatProof.NatPrf.add_assoc(1n, 24n, Nat.sub(M, 1n)),
      Equal.trans(Nat, Nat.add(1n, Nat.add(24n, Nat.sub(M, 1n))),
        Nat.add(1n, Nat.add(Nat.sub(M, 1n), 24n)),
        Nat.add(M, 24n),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z),
          Nat.add(24n, Nat.sub(M, 1n)), Nat.add(Nat.sub(M, 1n), 24n),
          NatProof.NatPrf.add_comm(24n, Nat.sub(M, 1n))),
        Equal.trans(Nat, Nat.add(1n, Nat.add(Nat.sub(M, 1n), 24n)),
          Nat.add(Nat.add(1n, Nat.sub(M, 1n)), 24n),
          Nat.add(M, 24n),
          Equal.sym(Nat, Nat.add(Nat.add(1n, Nat.sub(M, 1n)), 24n),
            Nat.add(1n, Nat.add(Nat.sub(M, 1n), 24n)),
            NatProof.NatPrf.add_assoc(1n, Nat.sub(M, 1n), 24n)),
          Equal.cong(Nat, Nat, z => Nat.add(z, 24n), Nat.add(1n, Nat.sub(M, 1n)),
            M, CL.one_add_pred(M, hM1))))))

# The one-class level sum at `M` is at most the one at `M-1` plus `M-1`, at
# the model's fuel.
def CL.asum_diff_fuel(+k: Nat, +M: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hM1: {Nat.is_le(1n, M) == True{} : Bool}) ->
  {Nat.is_le(CL.asum(k, M, 1n, Nat.add(M, 24n), k),
             Nat.add(CL.asum(k, Nat.sub(M, 1n), 1n, Nat.add(M, 24n), k),
               Nat.sub(M, 1n))) == True{} : Bool}:
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +hp : {Nat.is_le(M, CL.pshift(k, Nat.sub(M, 1n), k)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(M, Nat.add(k, Nat.sub(M, 1n)),
      CL.pshift(k, Nat.sub(M, 1n), k),
      NatProof.Nat.is_le_eq_l(Nat.add(k, Nat.sub(M, 1n)),
        Nat.add(1n, Nat.sub(M, 1n)), M, CL.one_add_pred(M, hM1),
        NatProof.Nat.is_le_add_r(1n, k, Nat.sub(M, 1n), hk1)),
      CL.pshift_lb(k, Nat.sub(M, 1n), k, hk1, hk))
  +hle : {Nat.is_le(Nat.sub(M, 1n), Nat.add(M, 24n)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.sub(M, 1n), M, Nat.add(M, 24n),
      CL.sub_le_self(M, 1n), CB.CB.is_le_add_self_r(M, 24n))
  +hpadeq : {CL.asum(k, M, 1n, Nat.add(M, 24n), k)
             == CL.asum(k, M, 1n, Nat.sub(M, 1n), k) : Nat} =
    CL.asum_pad_to(k, M, 1n, Nat.sub(M, 1n), Nat.add(M, 24n), k, hp, hle,
      {==}, hk1)
  +h1 : {Nat.is_le(CL.asum(k, M, 1n, Nat.sub(M, 1n), k),
              Nat.add(Nat.sub(M, 1n), CL.asum(k, Nat.sub(M, 1n), 1n,
                Nat.sub(M, 1n), k))) == True{} : Bool} =
    CL.asum_diff_le(k, M, Nat.sub(M, 1n), k, hM1)
  +h1c : {Nat.is_le(CL.asum(k, M, 1n, Nat.sub(M, 1n), k),
              Nat.add(CL.asum(k, Nat.sub(M, 1n), 1n, Nat.sub(M, 1n), k),
                Nat.sub(M, 1n))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(CL.asum(k, M, 1n, Nat.sub(M, 1n), k),
      Nat.add(Nat.sub(M, 1n), CL.asum(k, Nat.sub(M, 1n), 1n, Nat.sub(M, 1n), k)),
      Nat.add(CL.asum(k, Nat.sub(M, 1n), 1n, Nat.sub(M, 1n), k), Nat.sub(M, 1n)),
      NatProof.NatPrf.add_comm(Nat.sub(M, 1n),
        CL.asum(k, Nat.sub(M, 1n), 1n, Nat.sub(M, 1n), k)), h1)
  +hpad2 : {Nat.is_le(CL.asum(k, Nat.sub(M, 1n), 1n, Nat.sub(M, 1n), k),
              CL.asum(k, Nat.sub(M, 1n), 1n, Nat.add(M, 24n), k)) == True{}
           : Bool} =
    NatProof.Nat.is_le_eq_r(CL.asum(k, Nat.sub(M, 1n), 1n, Nat.sub(M, 1n), k),
      CL.asum(k, Nat.sub(M, 1n), 1n, Nat.add(25n, Nat.sub(M, 1n)), k),
      CL.asum(k, Nat.sub(M, 1n), 1n, Nat.add(M, 24n), k),
      Equal.cong(Nat, Nat, z => CL.asum(k, Nat.sub(M, 1n), 1n, z, k),
        Nat.add(25n, Nat.sub(M, 1n)), Nat.add(M, 24n), CL.add25_pred(M, hM1)),
      CL.asum_le_add(k, Nat.sub(M, 1n), 1n, 25n, Nat.sub(M, 1n), k))
  NatProof.Nat.is_le_trans(CL.asum(k, M, 1n, Nat.add(M, 24n), k),
    CL.asum(k, M, 1n, Nat.sub(M, 1n), k),
    Nat.add(CL.asum(k, Nat.sub(M, 1n), 1n, Nat.add(M, 24n), k),
      Nat.sub(M, 1n)),
    NatProof.Nat.is_le_eq_r(CL.asum(k, M, 1n, Nat.add(M, 24n), k),
      CL.asum(k, M, 1n, Nat.add(M, 24n), k),
      CL.asum(k, M, 1n, Nat.sub(M, 1n), k), hpadeq,
      NatProof.Nat.is_le_refl(CL.asum(k, M, 1n, Nat.add(M, 24n), k))),
    NatProof.Nat.is_le_trans(CL.asum(k, M, 1n, Nat.sub(M, 1n), k),
      Nat.add(CL.asum(k, Nat.sub(M, 1n), 1n, Nat.sub(M, 1n), k), Nat.sub(M, 1n)),
      Nat.add(CL.asum(k, Nat.sub(M, 1n), 1n, Nat.add(M, 24n), k), Nat.sub(M, 1n)),
      h1c,
      NatProof.Nat.is_le_add_r(
        CL.asum(k, Nat.sub(M, 1n), 1n, Nat.sub(M, 1n), k),
        CL.asum(k, Nat.sub(M, 1n), 1n, Nat.add(M, 24n), k),
        Nat.sub(M, 1n), hpad2)))

# The count bound drops by one with the class count: `M - r*x` is at most one
# more than `(M-1) - (r-1)*x`.
def CL.sub_pred_mul(+M: Nat, +r: Nat, +pow: Nat,
    +hr: {Nat.is_le(1n, r) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(M, Nat.mul(r, pow)),
             Nat.add(1n, Nat.sub(Nat.sub(M, 1n), Nat.mul(Nat.sub(r, 1n), pow))))
   == True{} : Bool}:
  match M:
    case 0n:
      NatProof.Nat.is_le_zero_l(Nat.add(1n,
        Nat.sub(Nat.sub(0n, 1n), Nat.mul(Nat.sub(r, 1n), pow))))
    case 1n+mp:
      match r:
        case 0n:
          Empty.absurd(
            {Nat.is_le(Nat.sub(1n+mp, Nat.mul(0n, pow)),
               Nat.add(1n, Nat.sub(Nat.sub(1n+mp, 1n),
                 Nat.mul(Nat.sub(0n, 1n), pow)))) == True{} : Bool},
            Logic.Proof.false_ne_true(hr))
        case 1n+rp:
          +h1 : {Nat.is_le(Nat.sub(1n+mp, Nat.add(pow, Nat.mul(rp, pow))),
                     Nat.sub(1n+mp, Nat.mul(rp, pow))) == True{} : Bool} =
            CL.sub_le_l(1n+mp, Nat.mul(rp, pow), Nat.add(pow, Nat.mul(rp, pow)),
              NatProof.Nat.is_le_add_self_l(pow, Nat.mul(rp, pow)))
          +h2 : {Nat.is_le(Nat.sub(1n+mp, Nat.mul(rp, pow)),
                     Nat.add(1n, Nat.sub(1n+mp, Nat.add(1n, Nat.mul(rp, pow)))))
                == True{} : Bool} =
            CL.sub_pred_add(1n+mp, Nat.mul(rp, pow))
          +h34 : {Nat.sub(1n+mp, Nat.add(1n, Nat.mul(rp, pow)))
                  == Nat.sub(mp, Nat.mul(Nat.sub(rp, 0n), pow)) : Nat} =
            Equal.trans(Nat, Nat.sub(1n+mp, Nat.add(1n, Nat.mul(rp, pow))),
              Nat.sub(mp, Nat.mul(rp, pow)),
              Nat.sub(mp, Nat.mul(Nat.sub(rp, 0n), pow)),
              {==},
              Equal.cong(Nat, Nat, z => Nat.sub(mp, z), Nat.mul(rp, pow),
                Nat.mul(Nat.sub(rp, 0n), pow),
                Equal.cong(Nat, Nat, z => Nat.mul(z, pow), rp,
                  Nat.sub(rp, 0n), Equal.sym(Nat, Nat.sub(rp, 0n), rp,
                    CL.sub_zero_r(rp)))))
          +h5 : {Nat.sub(mp, Nat.mul(Nat.sub(rp, 0n), pow))
                  == Nat.sub(Nat.sub(mp, 0n), Nat.mul(Nat.sub(rp, 0n), pow))
                  : Nat} =
            Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.mul(Nat.sub(rp, 0n), pow)),
              mp, Nat.sub(mp, 0n), Equal.sym(Nat, Nat.sub(mp, 0n), mp,
                CL.sub_zero_r(mp)))
          NatProof.Nat.is_le_trans(
            Nat.sub(1n+mp, Nat.add(pow, Nat.mul(rp, pow))),
            Nat.add(1n, Nat.sub(mp, Nat.mul(Nat.sub(rp, 0n), pow))),
            Nat.add(1n, Nat.sub(Nat.sub(mp, 0n), Nat.mul(Nat.sub(rp, 0n), pow))),
            NatProof.Nat.is_le_trans(
              Nat.sub(1n+mp, Nat.add(pow, Nat.mul(rp, pow))),
              Nat.sub(1n+mp, Nat.mul(rp, pow)),
              Nat.add(1n, Nat.sub(mp, Nat.mul(Nat.sub(rp, 0n), pow))),
              h1,
              NatProof.Nat.is_le_eq_r(Nat.sub(1n+mp, Nat.mul(rp, pow)),
                Nat.add(1n, Nat.sub(1n+mp, Nat.add(1n, Nat.mul(rp, pow)))),
                Nat.add(1n, Nat.sub(mp, Nat.mul(Nat.sub(rp, 0n), pow))),
                Equal.cong(Nat, Nat, z => Nat.add(1n, z),
                  Nat.sub(1n+mp, Nat.add(1n, Nat.mul(rp, pow))),
                  Nat.sub(mp, Nat.mul(Nat.sub(rp, 0n), pow)), h34),
                h2)),
            NatProof.Nat.is_le_eq_r(
              Nat.add(1n, Nat.sub(mp, Nat.mul(Nat.sub(rp, 0n), pow))),
              Nat.add(1n, Nat.sub(mp, Nat.mul(Nat.sub(rp, 0n), pow))),
              Nat.add(1n, Nat.sub(Nat.sub(mp, 0n), Nat.mul(Nat.sub(rp, 0n), pow))),
              Equal.cong(Nat, Nat, z => Nat.add(1n, z),
                Nat.sub(mp, Nat.mul(Nat.sub(rp, 0n), pow)),
                Nat.sub(Nat.sub(mp, 0n), Nat.mul(Nat.sub(rp, 0n), pow)), h5),
              NatProof.Nat.is_le_refl(
                Nat.add(1n, Nat.sub(mp, Nat.mul(Nat.sub(rp, 0n), pow))))))

# The level sum drops by at most one level's worth when both the count and the
# class count drop by one.
def CL.asum_diff_r(+k: Nat, +M: Nat, +r: Nat, +fuel: Nat, +pow: Nat,
    +hr: {Nat.is_le(1n, r) == True{} : Bool},
    +hM1: {Nat.is_le(1n, M) == True{} : Bool}) ->
  {Nat.is_le(CL.asum(k, M, r, fuel, pow),
             Nat.add(fuel, CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), fuel, pow)))
   == True{} : Bool}:
  match fuel:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+f:
      +h1 : {Nat.is_le(Nat.sub(M, Nat.mul(r, pow)),
                 Nat.add(1n, Nat.sub(Nat.sub(M, 1n), Nat.mul(Nat.sub(r, 1n), pow))))
             == True{} : Bool} =
        CL.sub_pred_mul(M, r, pow, hr)
      +ih : {Nat.is_le(CL.asum(k, M, r, f, Nat.mul(pow, k)),
                 Nat.add(f, CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), f,
                   Nat.mul(pow, k)))) == True{} : Bool} =
        CL.asum_diff_r(k, M, r, f, Nat.mul(pow, k), hr, hM1)
      NatProof.Nat.is_le_eq_r(
        Nat.add(Nat.sub(M, Nat.mul(r, pow)),
          CL.asum(k, M, r, f, Nat.mul(pow, k))),
        Nat.add(Nat.add(1n, Nat.sub(Nat.sub(M, 1n), Nat.mul(Nat.sub(r, 1n), pow))),
          Nat.add(f, CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), f, Nat.mul(pow, k)))),
        Nat.add(Nat.add(1n, f),
          Nat.add(Nat.sub(Nat.sub(M, 1n), Nat.mul(Nat.sub(r, 1n), pow)),
            CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), f, Nat.mul(pow, k)))),
        CB.CB.add4(1n, Nat.sub(Nat.sub(M, 1n), Nat.mul(Nat.sub(r, 1n), pow)), f,
          CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), f, Nat.mul(pow, k))),
        CB.CB.is_le_add(Nat.sub(M, Nat.mul(r, pow)),
          Nat.add(1n, Nat.sub(Nat.sub(M, 1n), Nat.mul(Nat.sub(r, 1n), pow))),
          CL.asum(k, M, r, f, Nat.mul(pow, k)),
          Nat.add(f, CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), f, Nat.mul(pow, k))),
          h1, ih))

def CL.asum_diff_r_fuel(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool}) ->
  {Nat.is_le(CL.asum(k, M, r, Nat.add(M, 24n), k),
             Nat.add(CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.add(M, 24n), k),
               Nat.sub(M, 1n))) == True{} : Bool}:
  +hr1 : {Nat.is_le(1n, r) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +hp : {Nat.is_le(M, CL.pshift(k, Nat.sub(M, 1n), k)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(M, Nat.add(k, Nat.sub(M, 1n)),
      CL.pshift(k, Nat.sub(M, 1n), k),
      NatProof.Nat.is_le_eq_l(Nat.add(k, Nat.sub(M, 1n)),
        Nat.add(1n, Nat.sub(M, 1n)), M, CL.one_add_pred(M, hM1),
        NatProof.Nat.is_le_add_r(1n, k, Nat.sub(M, 1n), hk1)),
      CL.pshift_lb(k, Nat.sub(M, 1n), k, hk1, hk))
  +hle : {Nat.is_le(Nat.sub(M, 1n), Nat.add(M, 24n)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.sub(M, 1n), M, Nat.add(M, 24n),
      CL.sub_le_self(M, 1n), CB.CB.is_le_add_self_r(M, 24n))
  +hpadeq : {CL.asum(k, M, r, Nat.add(M, 24n), k)
             == CL.asum(k, M, r, Nat.sub(M, 1n), k) : Nat} =
    CL.asum_pad_to(k, M, r, Nat.sub(M, 1n), Nat.add(M, 24n), k, hp, hle,
      hr1, hk1)
  +h1 : {Nat.is_le(CL.asum(k, M, r, Nat.sub(M, 1n), k),
              Nat.add(Nat.sub(M, 1n), CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n),
                Nat.sub(M, 1n), k))) == True{} : Bool} =
    CL.asum_diff_r(k, M, r, Nat.sub(M, 1n), k, hr1, hM1)
  +h1c : {Nat.is_le(CL.asum(k, M, r, Nat.sub(M, 1n), k),
              Nat.add(CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.sub(M, 1n), k),
                Nat.sub(M, 1n))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(CL.asum(k, M, r, Nat.sub(M, 1n), k),
      Nat.add(Nat.sub(M, 1n), CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.sub(M, 1n), k)),
      Nat.add(CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.sub(M, 1n), k), Nat.sub(M, 1n)),
      NatProof.NatPrf.add_comm(Nat.sub(M, 1n),
        CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.sub(M, 1n), k)), h1)
  +hpad2 : {Nat.is_le(CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.sub(M, 1n), k),
              CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.add(M, 24n), k)) == True{}
           : Bool} =
    NatProof.Nat.is_le_eq_r(CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.sub(M, 1n), k),
      CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.add(25n, Nat.sub(M, 1n)), k),
      CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.add(M, 24n), k),
      Equal.cong(Nat, Nat, z => CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), z, k),
        Nat.add(25n, Nat.sub(M, 1n)), Nat.add(M, 24n), CL.add25_pred(M, hM1)),
      CL.asum_le_add(k, Nat.sub(M, 1n), Nat.sub(r, 1n), 25n, Nat.sub(M, 1n), k))
  NatProof.Nat.is_le_trans(CL.asum(k, M, r, Nat.add(M, 24n), k),
    CL.asum(k, M, r, Nat.sub(M, 1n), k),
    Nat.add(CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.add(M, 24n), k),
      Nat.sub(M, 1n)),
    NatProof.Nat.is_le_eq_r(CL.asum(k, M, r, Nat.add(M, 24n), k),
      CL.asum(k, M, r, Nat.add(M, 24n), k),
      CL.asum(k, M, r, Nat.sub(M, 1n), k), hpadeq,
      NatProof.Nat.is_le_refl(CL.asum(k, M, r, Nat.add(M, 24n), k))),
    NatProof.Nat.is_le_trans(CL.asum(k, M, r, Nat.sub(M, 1n), k),
      Nat.add(CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.sub(M, 1n), k), Nat.sub(M, 1n)),
      Nat.add(CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.add(M, 24n), k), Nat.sub(M, 1n)),
      h1c,
      NatProof.Nat.is_le_add_r(
        CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.sub(M, 1n), k),
        CL.asum(k, Nat.sub(M, 1n), Nat.sub(r, 1n), Nat.add(M, 24n), k),
        Nat.sub(M, 1n), hpad2)))

# The count bound drops by one with the class count: `M - r*x` is at most one
# more than `(M-1) - (r-1)*x`.
# Truncated differences add up: `(x-j) + (y-j) <= (x+y)-j`.
def CL.sub_add_both(+x: Nat, +y: Nat, +j: Nat) ->
  {Nat.is_le(Nat.add(Nat.sub(x, j), Nat.sub(y, j)), Nat.sub(Nat.add(x, y), j))
   == True{} : Bool}:
  match x:
    case 0n:
      NatProof.Nat.is_le_eq_l(Nat.sub(y, j), Nat.sub(y, j),
        Nat.sub(Nat.add(0n, y), j), {==}, NatProof.Nat.is_le_refl(Nat.sub(y, j)))
    case 1n+xp:
      match j:
        case 0n:
          NatProof.Nat.is_le_add_l(Nat.sub(y, 0n), y, xp,
            NatProof.Nat.is_le_eq_l(y, y, Nat.sub(y, 0n),
              Equal.sym(Nat, Nat.sub(y, 0n), y, CL.sub_zero_r(y)),
              NatProof.Nat.is_le_refl(y)))
        case 1n+jq:
          +ih : {Nat.is_le(Nat.add(Nat.sub(xp, jq), Nat.sub(y, jq)),
                       Nat.sub(Nat.add(xp, y), jq)) == True{} : Bool} =
            CL.sub_add_both(xp, y, jq)
          +h1 : {Nat.is_le(Nat.sub(y, Nat.add(1n, jq)), Nat.sub(y, jq)) == True{}
                 : Bool} =
            CL.sub_le_l(y, jq, Nat.add(1n, jq), NatProof.Nat.is_le_add_self_l(1n, jq))
          NatProof.Nat.is_le_trans(
            Nat.add(Nat.sub(xp, jq), Nat.sub(y, Nat.add(1n, jq))),
            Nat.add(Nat.sub(xp, jq), Nat.sub(y, jq)),
            Nat.sub(Nat.add(xp, y), jq),
            NatProof.Nat.is_le_add_l(Nat.sub(y, Nat.add(1n, jq)),
              Nat.sub(y, jq), Nat.sub(xp, jq), h1),
            ih)

# `sub(M,1) + sub(B,j) <= M + sub(Q,j)` once `B <= 1+Q`.
def CL.mx_arith_r(+M: Nat, +B: Nat, +Q: Nat, +j: Nat,
    +hBM: {Nat.is_le(B, Nat.add(1n, Q)) == True{} : Bool},
    +hM1: {Nat.is_le(1n, M) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.sub(M, 1n), Nat.sub(B, j)),
             Nat.add(M, Nat.sub(Q, j))) == True{} : Bool}:
  +s1 : {Nat.is_le(Nat.sub(B, j), Nat.sub(Nat.add(1n, Q), j)) == True{} : Bool} =
    CL.sub_le_a(B, Nat.add(1n, Q), j, hBM)
  +s2 : {Nat.is_le(Nat.sub(Nat.add(1n, Q), j), Nat.add(1n, Nat.sub(Q, j)))
          == True{} : Bool} =
    CL.sub_succ_le(Q, j)
  +h1 : {Nat.is_le(Nat.sub(B, j), Nat.add(1n, Nat.sub(Q, j))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.sub(B, j), Nat.sub(Nat.add(1n, Q), j),
      Nat.add(1n, Nat.sub(Q, j)), s1, s2)
  +h2 : {Nat.is_le(Nat.add(Nat.sub(M, 1n), Nat.sub(B, j)),
             Nat.add(Nat.sub(M, 1n), Nat.add(1n, Nat.sub(Q, j)))) == True{}
         : Bool} =
    NatProof.Nat.is_le_add_l(Nat.sub(B, j), Nat.add(1n, Nat.sub(Q, j)),
      Nat.sub(M, 1n), h1)
  +h3 : {Nat.add(Nat.sub(M, 1n), Nat.add(1n, Nat.sub(Q, j)))
         == Nat.add(M, Nat.sub(Q, j)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.sub(M, 1n), Nat.add(1n, Nat.sub(Q, j))),
      Nat.add(Nat.add(Nat.sub(M, 1n), 1n), Nat.sub(Q, j)),
      Nat.add(M, Nat.sub(Q, j)),
      Equal.sym(Nat, Nat.add(Nat.add(Nat.sub(M, 1n), 1n), Nat.sub(Q, j)),
        Nat.add(Nat.sub(M, 1n), Nat.add(1n, Nat.sub(Q, j))),
        NatProof.NatPrf.add_assoc(Nat.sub(M, 1n), 1n, Nat.sub(Q, j))),
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.sub(Q, j)),
        Nat.add(Nat.sub(M, 1n), 1n), M,
        Equal.trans(Nat, Nat.add(Nat.sub(M, 1n), 1n),
          Nat.add(1n, Nat.sub(M, 1n)), M,
          NatProof.NatPrf.add_comm(Nat.sub(M, 1n), 1n),
          CL.one_add_pred(M, hM1))))
  NatProof.Nat.is_le_eq_r(Nat.add(Nat.sub(M, 1n), Nat.sub(B, j)),
    Nat.add(Nat.sub(M, 1n), Nat.add(1n, Nat.sub(Q, j))),
    Nat.add(M, Nat.sub(Q, j)), h3, h2)

# The inside-guess branch of the model at `r` root classes: the class minimum
# of the other candidates pays the full level sum.
def CL.mx_lb_r(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
             Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n))))
   == True{} : Bool}:
  +xs : +List<Nat> = CL.vals(k, M)
  +t : Nat = Nat.sub(M, 1n)
  +j : Nat = Nat.sub(r, 1n)
  +Q : Nat = Nat.add(Nat.mul(2n, t), CL.asum(k, t, j, Nat.add(M, 24n), k))
  +AMM : Nat = CL.asum(k, M, r, Nat.add(M, 24n), k)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +hr1 : {Nat.is_le(1n, r) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr)
  +hj1 : {Nat.is_le(1n, j) == True{} : Bool} = CL.one_le_pred(r, hr)
  +ht1 : {Nat.is_le(1n, t) == True{} : Bool} = CL.one_le_pred(M, hM2)
  +hlt : {Nat.is_lt(t, M) == True{} : Bool} = CL.pred_lt(M, hM1)
  +ha4 : {Nat.is_le(t, Nat.mul(2n, t)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(t, Nat.add(t, t), Nat.mul(2n, t),
      Equal.sym(Nat, Nat.mul(2n, t), Nat.add(t, t), CL.mul2(t)),
      NatProof.Nat.is_le_add_self_l(t, t))
  +hQ1 : {Nat.is_le(AMM, Nat.add(CL.asum(k, t, j, Nat.add(M, 24n), k), t))
            == True{} : Bool} =
    CL.asum_diff_r_fuel(k, M, r, hk, hr, hM2)
  +hQ2 : {Nat.is_le(Nat.add(AMM, t),
               Nat.add(Nat.add(CL.asum(k, t, j, Nat.add(M, 24n), k), t), t))
            == True{} : Bool} =
    NatProof.Nat.is_le_add_r(AMM, Nat.add(CL.asum(k, t, j, Nat.add(M, 24n), k), t),
      t, hQ1)
  +hQ3 : {Nat.add(Nat.add(CL.asum(k, t, j, Nat.add(M, 24n), k), t), t) == Q : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(CL.asum(k, t, j, Nat.add(M, 24n), k), t), t),
      Nat.add(CL.asum(k, t, j, Nat.add(M, 24n), k), Nat.add(t, t)),
      Nat.add(Nat.mul(2n, t), CL.asum(k, t, j, Nat.add(M, 24n), k)),
      NatProof.NatPrf.add_assoc(CL.asum(k, t, j, Nat.add(M, 24n), k), t, t),
      Equal.trans(Nat,
        Nat.add(CL.asum(k, t, j, Nat.add(M, 24n), k), Nat.add(t, t)),
        Nat.add(Nat.add(t, t), CL.asum(k, t, j, Nat.add(M, 24n), k)),
        Nat.add(Nat.mul(2n, t), CL.asum(k, t, j, Nat.add(M, 24n), k)),
        NatProof.NatPrf.add_comm(CL.asum(k, t, j, Nat.add(M, 24n), k), Nat.add(t, t)),
        Equal.cong(Nat, Nat, z => Nat.add(z, CL.asum(k, t, j, Nat.add(M, 24n), k)),
          Nat.add(t, t), Nat.mul(2n, t), Equal.sym(Nat, Nat.mul(2n, t), Nat.add(t, t), CL.mul2(t)))))
  +hQ4 : {Nat.is_le(Nat.add(AMM, t), Q) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(AMM, t), Nat.add(Nat.add(CL.asum(k, t, j,
        Nat.add(M, 24n), k), t), t), Q, hQ3, hQ2)
  +eM : {M == Nat.add(t, 1n) : Nat} =
    Equal.trans(Nat, M, Nat.add(1n, t),
      Nat.add(t, 1n),
      Equal.sym(Nat, Nat.add(1n, t), M, CL.one_add_pred(M, hM1)),
      NatProof.NatPrf.add_comm(1n, t))
  +hb1 : {Nat.add(M, AMM) == Nat.add(Nat.add(AMM, t), 1n) : Nat} =
    Equal.trans(Nat, Nat.add(M, AMM), Nat.add(AMM, M),
      Nat.add(Nat.add(AMM, t), 1n),
      NatProof.NatPrf.add_comm(M, AMM),
      Equal.trans(Nat, Nat.add(AMM, M), Nat.add(AMM, Nat.add(t, 1n)),
        Nat.add(Nat.add(AMM, t), 1n),
        Equal.cong(Nat, Nat, z => Nat.add(AMM, z), M, Nat.add(t, 1n), eM),
        Equal.sym(Nat, Nat.add(Nat.add(AMM, t), 1n),
          Nat.add(AMM, Nat.add(t, 1n)),
          NatProof.NatPrf.add_assoc(AMM, t, 1n))))
  +hb2 : {Nat.is_le(Nat.add(Nat.add(AMM, t), 1n), Nat.add(Q, 1n)) == True{}
          : Bool} =
    NatProof.Nat.is_le_add_r(Nat.add(AMM, t), Q, 1n, hQ4)
  +hb3 : {Nat.add(Q, 1n) == Nat.add(1n, Q) : Nat} = NatProof.NatPrf.add_comm(Q, 1n)
  +hb2r : {Nat.is_le(Nat.add(Nat.add(AMM, t), 1n), Nat.add(1n, Q)) == True{}
           : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(Nat.add(AMM, t), 1n), Nat.add(Q, 1n),
      Nat.add(1n, Q), hb3, hb2)
  +hBM : {Nat.is_le(Nat.add(M, AMM), Nat.add(1n, Q)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(1n, Q), Nat.add(Nat.add(AMM, t), 1n),
      Nat.add(M, AMM),
      Equal.sym(Nat, Nat.add(M, AMM), Nat.add(Nat.add(AMM, t), 1n), hb1),
      hb2r)
  +hjp : Nat = Nat.sub(r, 2n)
  +hsm0 : {Nat.is_le(
             Nat.sub(Nat.add(Nat.mul(2n, t),
               CL.asum(k, t, Nat.add(1n, hjp), Nat.add(M, 24n), k)),
               Nat.add(1n, hjp)),
             CL.sm(xs, t, Nat.add(1n, hjp), 0n)) == True{} : Bool} =
    CL.sm_lb(k, xs, M, Nat.add(M, 24n), t, t, 0n, hjp, htab, hlt,
      Equal.sym(Nat, Nat.add(t, 0n), t, NatProof.NatPrf.add_zero(t)),
      NatProof.Nat.is_le_add_r(Nat.sub(M, 1n), M, 24n, CL.sub_le_self(M, 1n)), hk)
  +eJ : {Nat.add(1n, hjp) == j : Nat} = CL.add_one_sub_two(r, hr)
  +hsmA : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, t),
              CL.asum(k, t, j, Nat.add(M, 24n), k)), j),
            CL.sm(xs, t, j, 0n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(CL.sm(xs, t, j, 0n),
      Nat.sub(Nat.add(Nat.mul(2n, t),
        CL.asum(k, t, Nat.add(1n, hjp), Nat.add(M, 24n), k)),
        Nat.add(1n, hjp)),
      Nat.sub(Nat.add(Nat.mul(2n, t),
        CL.asum(k, t, j, Nat.add(M, 24n), k)), j),
      Equal.cong(Nat, Nat,
        z => Nat.sub(Nat.add(Nat.mul(2n, t), CL.asum(k, t, z,
          Nat.add(M, 24n), k)), z),
        Nat.add(1n, hjp), j, eJ),
      NatProof.Nat.is_le_eq_r(
        Nat.sub(Nat.add(Nat.mul(2n, t),
          CL.asum(k, t, Nat.add(1n, hjp), Nat.add(M, 24n), k)),
          Nat.add(1n, hjp)),
        CL.sm(xs, t, Nat.add(1n, hjp), 0n),
        CL.sm(xs, t, j, 0n),
        Equal.cong(Nat, Nat, z => CL.sm(xs, t, z, 0n), Nat.add(1n, hjp), j, eJ),
        hsm0))
  +hsm : {Nat.is_le(Nat.sub(Q, j), CL.mx(xs, t, j)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(Q, j), CL.sm(xs, t, j, 0n), CL.mx(xs, t, j),
      Equal.sym(Nat, CL.mx(xs, t, j), CL.sm(xs, t, j, 0n),
        CL.mx_sm(xs, t, j, ht1)),
      hsmA)
  +e1 : {Nat.add(M, Nat.add(M, AMM)) == Nat.add(Nat.mul(2n, M), AMM) : Nat} =
    Equal.trans(Nat, Nat.add(M, Nat.add(M, AMM)),
      Nat.add(Nat.add(M, M), AMM),
      Nat.add(Nat.mul(2n, M), AMM),
      Equal.sym(Nat, Nat.add(Nat.add(M, M), AMM),
        Nat.add(M, Nat.add(M, AMM)), NatProof.NatPrf.add_assoc(M, M, AMM)),
      Equal.cong(Nat, Nat, z => Nat.add(z, AMM), Nat.add(M, M),
        Nat.mul(2n, M), Equal.sym(Nat, Nat.mul(2n, M), Nat.add(M, M), CL.mul2(M))))
  +e2 : {Nat.add(1n, j) == r : Nat} = CL.one_add_pred(r, hr1)
  +hpair : {Nat.is_le(Nat.sub(Nat.add(M, Nat.add(M, AMM)), Nat.add(1n, j)),
                       Nat.add(Nat.sub(M, 1n), Nat.sub(Nat.add(M, AMM), j)))
             == True{} : Bool} =
    CL.sub_pair(M, Nat.add(M, AMM), j)
  +h1b : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), AMM), r),
              Nat.add(Nat.sub(M, 1n), Nat.sub(Nat.add(M, AMM), j))) == True{}
          : Bool} =
    NatProof.Nat.is_le_eq_l(
      Nat.add(Nat.sub(M, 1n), Nat.sub(Nat.add(M, AMM), j)),
      Nat.sub(Nat.add(M, Nat.add(M, AMM)), Nat.add(1n, j)),
      Nat.sub(Nat.add(Nat.mul(2n, M), AMM), r),
      Equal.trans(Nat,
        Nat.sub(Nat.add(M, Nat.add(M, AMM)), Nat.add(1n, j)),
        Nat.sub(Nat.add(Nat.mul(2n, M), AMM), Nat.add(1n, j)),
        Nat.sub(Nat.add(Nat.mul(2n, M), AMM), r),
        Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(1n, j)),
          Nat.add(M, Nat.add(M, AMM)), Nat.add(Nat.mul(2n, M), AMM), e1),
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Nat.mul(2n, M), AMM), z),
          Nat.add(1n, j), r, e2)),
      hpair)
  +hAleq : {Nat.is_le(AMM, Q) == True{} : Bool} =
    NatProof.Nat.is_le_trans(AMM, Nat.add(AMM, t), Q,
      CB.CB.is_le_add_self_r(AMM, t), hQ4)
  +h2a : {Nat.is_le(Nat.sub(Nat.add(M, AMM), j), Nat.sub(Nat.add(M, Q), j))
           == True{} : Bool} =
    CL.sub_le_a(Nat.add(M, AMM), Nat.add(M, Q), j,
      NatProof.Nat.is_le_add_l(AMM, Q, M, hAleq))
  +h2b : {Nat.is_le(Nat.sub(Nat.add(M, Q), j), Nat.add(M, Nat.sub(Q, j)))
           == True{} : Bool} = CL.sub_add_le(M, Q, j)
  +h2 : {Nat.is_le(Nat.sub(Nat.add(M, AMM), j),
             Nat.add(M, Nat.sub(Q, j))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.sub(Nat.add(M, AMM), j),
      Nat.sub(Nat.add(M, Q), j), Nat.add(M, Nat.sub(Q, j)), h2a, h2b)
  NatProof.Nat.is_le_trans(
    Nat.sub(Nat.add(Nat.mul(2n, M), AMM), r),
    Nat.add(Nat.sub(M, 1n), Nat.sub(Nat.add(M, AMM), j)),
    Nat.add(M, CL.mx(xs, t, j)),
    h1b,
    NatProof.Nat.is_le_trans(
      Nat.add(Nat.sub(M, 1n), Nat.sub(Nat.add(M, AMM), j)),
      Nat.add(M, Nat.sub(Q, j)),
      Nat.add(M, CL.mx(xs, t, j)),
      CL.mx_arith_r(M, Nat.add(M, AMM), Q, j, hBM, hM1),
      NatProof.Nat.is_le_add_l(Nat.sub(Q, j), CL.mx(xs, t, j), M, hsm)))

# The remaining bound of the outside branch at `r` root classes.
def CL.XR(+k: Nat, +M: Nat, +r: Nat) -> Nat:
  Nat.sub(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)),
    r), M)

def CL.omx_lb_r(+k: Nat, +M: Nat, +fuel: Nat, +p: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hrM: {Nat.is_le(r, M) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hp1: {Nat.is_le(1n, p) == True{} : Bool},
    +hpf: {Nat.is_le(Nat.add(p, fuel), M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {CL.go_lb(CL.vals(k, M), M, Nat.sub(r, 1n), fuel, p,
     CL.XR(k, M, r)) == True{} : Bool}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      +hpM : {Nat.is_lt(p, M) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(p, Nat.add(p, 1n), M,
          CB.CB.lt_add_one(p),
          NatProof.Nat.is_le_trans(Nat.add(p, 1n), Nat.add(p, 1n+f), M,
            NatProof.Nat.is_le_add_l(1n, 1n+f, p,
              CB.CB.is_le_add_self_r(1n, f)), hpf))
      +hle_pM : {Nat.is_le(p, M) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(p, M, hpM)
      +q : Nat = Nat.sub(M, p)
      +hM0 : {Nat.add(p, q) == M : Nat} =
        CT.CT.nat_add_sub_of_le(M, p, hle_pM)
      +hM : {M == Nat.add(p, q) : Nat} = Equal.sym(Nat, Nat.add(p, q), M, hM0)
      +hq1 : {Nat.is_le(1n, q) == True{} : Bool} =
        CL.le_sub_of_add_le(p, 1n, M, CL.le_succ_of_lt(p, M, hpM))
      +hqpred : {Nat.is_le(q, Nat.sub(M, 1n)) == True{} : Bool} =
        CL.sub_le_l(M, 1n, p, hp1)
      +hqM0 : {Nat.is_lt(q, Nat.add(1n, Nat.sub(M, 1n))) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(q, Nat.sub(M, 1n), hqpred)
      +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, p, M, hp1, hle_pM)
      +hqM : {Nat.is_lt(q, M) == True{} : Bool} =
        CB.CB.lt_eq_r(q, Nat.add(1n, Nat.sub(M, 1n)), M,
          CL.one_add_pred(M, hM1), hqM0)
      +hterm : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
                   Nat.add(M, Nat.add(CL.ix(p, CL.vals(k, M)),
                     CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n)))))
                 == True{} : Bool} =
        CL.ixlb_term_r(k, M, p, q, r, hk, hr, hrM, hkM, hk1, hp1, hq1, hpM, hqM, hM, htab)
      +hcomm : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
                   Nat.add(Nat.add(CL.ix(p, CL.vals(k, M)),
                     CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n))), M))
                 == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(
          Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
          Nat.add(M, Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n)))),
          Nat.add(Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n))), M),
          NatProof.NatPrf.add_comm(M, Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n)))), hterm)
      +hx : {Nat.is_le(CL.XR(k, M, r), Nat.add(CL.ix(p, CL.vals(k, M)),
                 CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n)))) == True{} : Bool} =
        LBS.LBS.sub_le_of_le_add(
          Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
          Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n))),
          M, hcomm)
      +hpf2 : {Nat.is_le(Nat.add(Nat.add(p, 1n), f), M) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(M, Nat.add(p, 1n+f),
          Nat.add(Nat.add(p, 1n), f),
          Equal.sym(Nat, Nat.add(Nat.add(p, 1n), f), Nat.add(p, 1n+f),
            NatProof.NatPrf.add_assoc(p, 1n, f)), hpf)
      +hih : {CL.go_lb(CL.vals(k, M), M, Nat.sub(r, 1n), f,
                 Nat.add(p, 1n), CL.XR(k, M, r)) == True{} : Bool} =
        CL.omx_lb_r(k, M, f, Nat.add(p, 1n), r, hk, hr, hrM, hkM, hk1,
          NatProof.Nat.is_le_add_self_l(p, 1n), hpf2, htab)
      Logic.Proof.and_intro(
        Nat.is_le(CL.XR(k, M, r), Nat.add(CL.ix(p, CL.vals(k, M)),
          CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n)))),
        CL.go_lb(CL.vals(k, M), M, Nat.sub(r, 1n), f, Nat.add(p, 1n),
          CL.XR(k, M, r)),
        hx, hih)


def CL.ixlb_omx_r(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hrM: {Nat.is_le(r, M) == True{} : Bool},
    +hkM: {Nat.is_le(k, M) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
     Nat.add(M, CL.omx(CL.vals(k, M), M, r))) == True{} : Bool}:
  +xs : +List<Nat> = CL.vals(k, M)
  +hM2 : {Nat.is_le(2n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(2n, k, M, hk, hkM)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +t : Nat = Nat.sub(M, 1n)
  +fuel2 : Nat = Nat.sub(M, 2n)
  +X : Nat = CL.XR(k, M, r)
  +hr1 : {Nat.is_le(1n, r) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr)
  +e1 : {CL.omx(xs, M, r) == CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n)
         : Nat} =
    CL.omx_succ(xs, M, r, hM1, hr1)
  +eT : {Nat.add(1n, fuel2) == t : Nat} = CL.add_one_sub_two(M, hM2)
  +eL : {Nat.add(1n, Nat.add(1n, fuel2)) == M : Nat} =
    Equal.trans(Nat, Nat.add(1n, Nat.add(1n, fuel2)), Nat.add(1n, t), M,
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(1n, fuel2), t, eT),
      CL.one_add_pred(M, hM1))
  +hpf : {Nat.is_le(Nat.add(1n, Nat.add(1n, fuel2)), M) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(1n, Nat.add(1n, fuel2)),
      Nat.add(1n, Nat.add(1n, fuel2)), M, eL,
      NatProof.Nat.is_le_refl(Nat.add(1n, Nat.add(1n, fuel2))))
  +hgo : {CL.go_lb(xs, M, Nat.sub(r, 1n), Nat.add(1n, fuel2), 1n, X)
          == True{} : Bool} =
    CL.omx_lb_r(k, M, Nat.add(1n, fuel2), 1n, r, hk, hr, hrM, hkM, hk1,
      NatProof.Nat.is_le_refl(1n), hpf, htab)
  +hscan0 : {Nat.is_le(X, CL.omx_go(xs, M, Nat.sub(r, 1n),
                Nat.add(1n, fuel2), 1n)) == True{} : Bool} =
    CL.go_le(xs, M, Nat.sub(r, 1n), fuel2, 1n, X, hgo)
  +hscan1 : {Nat.is_le(X, CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n))
             == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(X, CL.omx_go(xs, M, Nat.sub(r, 1n),
        Nat.add(1n, fuel2), 1n), CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n),
      Equal.cong(Nat, Nat, z => CL.omx_go(xs, M, Nat.sub(r, 1n), z, 1n),
        Nat.add(1n, fuel2), t, eT), hscan0)
  +hscan : {Nat.is_le(X, CL.omx(xs, M, r)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(X, CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n),
      CL.omx(xs, M, r), Equal.sym(Nat, CL.omx(xs, M, r),
        CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n), e1), hscan1)
  +eXH : {Nat.sub(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r), M)
          == X : Nat} = {==}
  +hH : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
             Nat.add(M, X)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(
      Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
      Nat.add(M, Nat.sub(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r), M)),
      Nat.add(M, X),
      Equal.cong(Nat, Nat, z => Nat.add(M, z),
        Nat.sub(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r), M), X, eXH),
      CL.le_add_sub(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r), M))
  +hAdd : {Nat.is_le(Nat.add(M, X), Nat.add(M, CL.omx(xs, M, r)))
           == True{} : Bool} =
    NatProof.Nat.is_le_add_l(X, CL.omx(xs, M, r), M, hscan)
  NatProof.Nat.is_le_trans(
    Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
    Nat.add(M, X), Nat.add(M, CL.omx(xs, M, r)), hH, hAdd)

# `((t + 1) + B2) - 1 = t + B2`.

# Adding a constant commutes with the minimum.
def CL.add_min(+M: Nat, +a: Nat, +b: Nat) ->
  {Nat.add(M, Nat.min(a, b)) == Nat.min(Nat.add(M, a), Nat.add(M, b)) : Nat}:
  match M:
    case 0n:
      {==}
    case 1n+mp:
      Equal.cong(Nat, Nat, z => Nat.add(1n, z),
        Nat.add(mp, Nat.min(a, b)),
        Nat.min(Nat.add(mp, a), Nat.add(mp, b)),
        CL.add_min(mp, a, b))

# Below the first level of `r` root classes the level sum is zero.
def CL.ixlb_M_below_A_r(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(1n, r) == True{} : Bool},
    +hMk: {Nat.is_le(M, Nat.mul(r, k)) == True{} : Bool}) ->
  {CL.asum(k, M, r, Nat.add(M, 24n), k) == 0n : Nat}:
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  CL.asum_zero(k, M, r, Nat.add(M, 24n), k, hMk, hr, hk1)

# Below the first level the model bound is at most twice the count minus one.
def CL.ixlb_M_below_lin_r(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(1n, r) == True{} : Bool},
    +hMk: {Nat.is_le(M, Nat.mul(r, k)) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
             Nat.add(M, Nat.sub(M, 1n))) == True{} : Bool}:
  +hr1 : {Nat.is_le(1n, r) == True{} : Bool} = hr
  +hA : {CL.asum(k, M, r, Nat.add(M, 24n), k) == 0n : Nat} =
    CL.ixlb_M_below_A_r(k, M, r, hk, hr, hMk)
  +hA1 : {Nat.is_le(Nat.sub(Nat.add(M, M), r), Nat.add(M, Nat.sub(M, r)))
          == True{} : Bool} =
    CL.sub_add_le(M, M, r)
  +hA2 : {Nat.is_le(Nat.sub(M, r), Nat.sub(M, 1n)) == True{} : Bool} =
    CL.sub_le_l(M, 1n, r, hr1)
  +h1 : {Nat.is_le(Nat.sub(Nat.add(M, M), r), Nat.add(M, Nat.sub(M, 1n)))
         == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.sub(Nat.add(M, M), r),
      Nat.add(M, Nat.sub(M, r)), Nat.add(M, Nat.sub(M, 1n)), hA1,
      NatProof.Nat.is_le_add_l(Nat.sub(M, r), Nat.sub(M, 1n), M, hA2))
  +h2 : {Nat.is_le(Nat.sub(Nat.mul(2n, M), r), Nat.add(M, Nat.sub(M, 1n)))
         == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(M, Nat.sub(M, 1n)),
      Nat.sub(Nat.add(M, M), r), Nat.sub(Nat.mul(2n, M), r),
      Equal.cong(Nat, Nat, z => Nat.sub(z, r), Nat.add(M, M), Nat.mul(2n, M),
        Equal.sym(Nat, Nat.mul(2n, M), Nat.add(M, M), CL.mul2(M))),
      h1)
  +e1 : {Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r)
         == Nat.sub(Nat.mul(2n, M), r) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.sub(z, r),
      Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)),
      Nat.mul(2n, M),
      Equal.trans(Nat,
        Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)),
        Nat.add(Nat.mul(2n, M), 0n), Nat.mul(2n, M),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, M), z),
          CL.asum(k, M, r, Nat.add(M, 24n), k), 0n, hA),
        NatProof.NatPrf.add_zero(Nat.mul(2n, M))))
  NatProof.Nat.is_le_eq_l(Nat.add(M, Nat.sub(M, 1n)), Nat.sub(Nat.mul(2n, M), r),
    Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
    Equal.sym(Nat,
      Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
      Nat.sub(Nat.mul(2n, M), r), e1),
    h2)

# Below the first level the inside-guess class minimum is at least `M-1`.
def CL.ixlb_M_mx_below_r(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool},
    +hMk: {Nat.is_le(M, Nat.mul(r, k)) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
             Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n))))
   == True{} : Bool}:
  +hr1 : {Nat.is_le(1n, r) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr)
  +hla : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
            Nat.add(M, Nat.sub(M, 1n))) == True{} : Bool} =
    CL.ixlb_M_below_lin_r(k, M, r, hk, hr1, hMk)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +ht : {Nat.is_le(1n, Nat.sub(M, 1n)) == True{} : Bool} =
    CL.one_le_pred(M, hM2)
  +hj : {Nat.is_le(1n, Nat.sub(r, 1n)) == True{} : Bool} =
    CL.one_le_pred(r, hr)
  +hlt0 : {Nat.is_lt(Nat.add(Nat.sub(M, 1n), 0n), M) == True{} : Bool} =
    CB.CB.lt_eq_l(M, Nat.sub(M, 1n), Nat.add(Nat.sub(M, 1n), 0n),
      Equal.sym(Nat, Nat.add(Nat.sub(M, 1n), 0n), Nat.sub(M, 1n),
        NatProof.NatPrf.add_zero(Nat.sub(M, 1n))),
      CL.pred_lt(M, hM1))
  +hsm : {Nat.is_le(Nat.add(Nat.sub(M, 1n), 0n),
             CL.sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n), 0n))
           == True{} : Bool} =
    CL.sm_ge_n(k, M, Nat.sub(M, 1n), Nat.sub(r, 1n), 0n, htab, hlt0, hj)
  +hsm2 : {Nat.is_le(Nat.sub(M, 1n),
             CL.sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n), 0n))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(
      CL.sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n), 0n),
      Nat.add(Nat.sub(M, 1n), 0n), Nat.sub(M, 1n),
      NatProof.NatPrf.add_zero(Nat.sub(M, 1n)), hsm)
  +hmx : {Nat.is_le(Nat.sub(M, 1n),
             CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.sub(M, 1n),
      CL.sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n), 0n),
      CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)),
      Equal.sym(Nat, CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)),
        CL.sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n), 0n),
        CL.mx_sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n), ht)),
      hsm2)
  +hmxa : {Nat.is_le(Nat.add(M, Nat.sub(M, 1n)),
              Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n),
                Nat.sub(r, 1n)))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.sub(M, 1n),
      CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)), M, hmx)
  NatProof.Nat.is_le_trans(
    Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
    Nat.add(M, Nat.sub(M, 1n)),
    Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n))),
    hla, hmxa)

def CL.go_lb_M_r(+k: Nat, +M: Nat, +fuel: Nat, +p: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hp1: {Nat.is_le(1n, p) == True{} : Bool},
    +hpf: {Nat.is_le(Nat.add(p, fuel), M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {CL.go_lb(CL.vals(k, M), M, Nat.sub(r, 1n), fuel, p, Nat.sub(M, 1n))
   == True{} : Bool}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      +hpM : {Nat.is_lt(p, M) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(p, Nat.add(p, 1n), M,
          CB.CB.lt_add_one(p),
          NatProof.Nat.is_le_trans(Nat.add(p, 1n), Nat.add(p, 1n+f), M,
            NatProof.Nat.is_le_add_l(1n, 1n+f, p,
              CB.CB.is_le_add_self_r(1n, f)), hpf))
      +hle_pM : {Nat.is_le(p, M) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(p, M, hpM)
      +q : Nat = Nat.sub(M, p)
      +hM0 : {Nat.add(p, q) == M : Nat} =
        CT.CT.nat_add_sub_of_le(M, p, hle_pM)
      +hq1 : {Nat.is_le(1n, q) == True{} : Bool} =
        CL.le_sub_of_add_le(p, 1n, M, CL.le_succ_of_lt(p, M, hpM))
      +hqpred : {Nat.is_le(q, Nat.sub(M, 1n)) == True{} : Bool} =
        CL.sub_le_l(M, 1n, p, hp1)
      +hqM0 : {Nat.is_lt(q, Nat.add(1n, Nat.sub(M, 1n))) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(q, Nat.sub(M, 1n), hqpred)
      +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, p, M, hp1, hle_pM)
      +hqM : {Nat.is_lt(q, M) == True{} : Bool} =
        CB.CB.lt_eq_r(q, Nat.add(1n, Nat.sub(M, 1n)), M,
          CL.one_add_pred(M, hM1), hqM0)
      +hixp : {Nat.is_le(p, CL.ix(p, CL.vals(k, M))) == True{} : Bool} =
        CL.ix_ge_p(k, M, p, htab, hpM)
      +hk1 : {Nat.is_le(1n, Nat.sub(r, 1n)) == True{} : Bool} =
        CL.one_le_pred(r, hr)
      +hlt0 : {Nat.is_lt(Nat.add(q, 0n), M) == True{} : Bool} =
        CB.CB.lt_eq_l(M, q, Nat.add(q, 0n),
          Equal.sym(Nat, Nat.add(q, 0n), q, NatProof.NatPrf.add_zero(q)), hqM)
      +hsm : {Nat.is_le(Nat.add(q, 0n),
                 CL.sm(CL.vals(k, M), q, Nat.sub(r, 1n), 0n)) == True{} : Bool} =
        CL.sm_ge_n(k, M, q, Nat.sub(r, 1n), 0n, htab, hlt0, hk1)
      +hsm2 : {Nat.is_le(q, CL.sm(CL.vals(k, M), q, Nat.sub(r, 1n), 0n))
               == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(CL.sm(CL.vals(k, M), q, Nat.sub(r, 1n), 0n),
          Nat.add(q, 0n), q, NatProof.NatPrf.add_zero(q), hsm)
      +hmx : {Nat.is_le(q, CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n)))
              == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(q,
          CL.sm(CL.vals(k, M), q, Nat.sub(r, 1n), 0n),
          CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n)),
          Equal.sym(Nat, CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n)),
            CL.sm(CL.vals(k, M), q, Nat.sub(r, 1n), 0n),
            CL.mx_sm(CL.vals(k, M), q, Nat.sub(r, 1n), hq1)),
          hsm2)
      +hsum : {Nat.is_le(Nat.add(p, q), Nat.add(CL.ix(p, CL.vals(k, M)),
                 CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n)))) == True{} : Bool} =
        CB.CB.is_le_add(p, CL.ix(p, CL.vals(k, M)), q,
          CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n)), hixp, hmx)
      +hx : {Nat.is_le(M, Nat.add(CL.ix(p, CL.vals(k, M)),
                 CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n)))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n))),
          Nat.add(p, q), M, hM0, hsum)
      +hx2 : {Nat.is_le(Nat.sub(M, 1n), Nat.add(CL.ix(p, CL.vals(k, M)),
                 CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n)))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.sub(M, 1n), M,
          Nat.add(CL.ix(p, CL.vals(k, M)),
            CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n))),
          CL.sub_le_self(M, 1n), hx)
      +hpf2 : {Nat.is_le(Nat.add(Nat.add(p, 1n), f), M) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(M, Nat.add(p, 1n+f),
          Nat.add(Nat.add(p, 1n), f),
          Equal.sym(Nat, Nat.add(Nat.add(p, 1n), f), Nat.add(p, 1n+f),
            NatProof.NatPrf.add_assoc(p, 1n, f)), hpf)
      +hih : {CL.go_lb(CL.vals(k, M), M, Nat.sub(r, 1n), f, Nat.add(p, 1n),
                 Nat.sub(M, 1n)) == True{} : Bool} =
        CL.go_lb_M_r(k, M, f, Nat.add(p, 1n), r, hk, hr,
          NatProof.Nat.is_le_add_self_l(p, 1n), hpf2, htab)
      Logic.Proof.and_intro(
        Nat.is_le(Nat.sub(M, 1n), Nat.add(CL.ix(p, CL.vals(k, M)),
          CL.mx(CL.vals(k, M), q, Nat.sub(r, 1n)))),
        CL.go_lb(CL.vals(k, M), M, Nat.sub(r, 1n), f, Nat.add(p, 1n),
          Nat.sub(M, 1n)), hx2, hih)

# The outside branch alone is at least the candidate count minus one.

def CL.omx_lb_M_r(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(M, 1n), CL.omx(CL.vals(k, M), M, r)) == True{} : Bool}:
  +xs : +List<Nat> = CL.vals(k, M)
  +hr1 : {Nat.is_le(1n, r) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +t : Nat = Nat.sub(M, 1n)
  +fuel2 : Nat = Nat.sub(M, 2n)
  +X : Nat = Nat.sub(M, 1n)
  +e1 : {CL.omx(xs, M, r) == CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n)
         : Nat} =
    CL.omx_succ(xs, M, r, hM1, hr1)
  +eT : {Nat.add(1n, fuel2) == t : Nat} = CL.add_one_sub_two(M, hM2)
  +eL : {Nat.add(1n, Nat.add(1n, fuel2)) == M : Nat} =
    Equal.trans(Nat, Nat.add(1n, Nat.add(1n, fuel2)), Nat.add(1n, t), M,
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(1n, fuel2), t, eT),
      CL.one_add_pred(M, hM1))
  +hpf : {Nat.is_le(Nat.add(1n, Nat.add(1n, fuel2)), M) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(1n, Nat.add(1n, fuel2)),
      Nat.add(1n, Nat.add(1n, fuel2)), M, eL,
      NatProof.Nat.is_le_refl(Nat.add(1n, Nat.add(1n, fuel2))))
  +hgo : {CL.go_lb(xs, M, Nat.sub(r, 1n), Nat.add(1n, fuel2), 1n, X)
          == True{} : Bool} =
    CL.go_lb_M_r(k, M, Nat.add(1n, fuel2), 1n, r, hk, hr,
      NatProof.Nat.is_le_refl(1n), hpf, htab)
  +hscan0 : {Nat.is_le(X, CL.omx_go(xs, M, Nat.sub(r, 1n),
                Nat.add(1n, fuel2), 1n)) == True{} : Bool} =
    CL.go_le(xs, M, Nat.sub(r, 1n), fuel2, 1n, X, hgo)
  +hscan1 : {Nat.is_le(X, CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n))
             == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(X, CL.omx_go(xs, M, Nat.sub(r, 1n),
        Nat.add(1n, fuel2), 1n), CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n),
      Equal.cong(Nat, Nat, z => CL.omx_go(xs, M, Nat.sub(r, 1n), z, 1n),
        Nat.add(1n, fuel2), t, eT), hscan0)
  NatProof.Nat.is_le_eq_r(X, CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n),
    CL.omx(xs, M, r), Equal.sym(Nat, CL.omx(xs, M, r),
      CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n), e1), hscan1)

# ---------------------------------------------------------------------------
# The table fact at the table's own length
# ---------------------------------------------------------------------------
#
# The model value at `M` candidates is above `2M + A(k,M) - 1`, the bound the
# table entries carry. `CL.ixlb_M_mx` and `CL.ixlb_M_omx` supply the two terms of
# the node entry; below `k` the level sum is `M - k = 0` and both terms pay for
# every candidate once.

# Below the first level of the table the level sum is `M - k`, which is zero
# when `M <= k`.

# Below the first level the outside guess also stays above `M-1`.
def CL.ixlb_M_omx_below_r(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool},
    +hMk: {Nat.is_le(M, Nat.mul(r, k)) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
             Nat.add(M, CL.omx(CL.vals(k, M), M, r))) == True{} : Bool}:
  +hr1 : {Nat.is_le(1n, r) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr)
  +hla : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
            Nat.add(M, Nat.sub(M, 1n))) == True{} : Bool} =
    CL.ixlb_M_below_lin_r(k, M, r, hk, hr1, hMk)
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +homx : {Nat.is_le(Nat.sub(M, 1n), CL.omx(CL.vals(k, M), M, r)) == True{}
           : Bool} =
    CL.omx_lb_M_r(k, M, r, hk, hr, hk1, hM2, htab)
  +homxa : {Nat.is_le(Nat.add(M, Nat.sub(M, 1n)),
              Nat.add(M, CL.omx(CL.vals(k, M), M, r))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.sub(M, 1n), CL.omx(CL.vals(k, M), M, r), M,
      homx)
  NatProof.Nat.is_le_trans(
    Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
    Nat.add(M, Nat.sub(M, 1n)),
    Nat.add(M, CL.omx(CL.vals(k, M), M, r)),
    hla, homxa)
# The class minimum at the table index is the one at the count itself.
def CL.mx_idx(+k: Nat, +mp: Nat, +rp: Nat) ->
  {CL.mx(CL.vals(k, 1n+mp), mp, rp)
   == CL.mx(CL.vals(k, 1n+mp), Nat.sub(1n+mp, 1n), Nat.sub(1n+rp, 1n)) : Nat}:
  Equal.trans(Nat,
    CL.mx(CL.vals(k, 1n+mp), mp, rp),
    CL.mx(CL.vals(k, 1n+mp), Nat.sub(mp, 0n), rp),
    CL.mx(CL.vals(k, 1n+mp), Nat.sub(mp, 0n), Nat.sub(rp, 0n)),
    Equal.cong(Nat, Nat, z => CL.mx(CL.vals(k, 1n+mp), z, rp),
      mp, Nat.sub(mp, 0n), Equal.sym(Nat, Nat.sub(mp, 0n), mp, CL.sub_zero_r(mp))),
    Equal.cong(Nat, Nat,
      z => CL.mx(CL.vals(k, 1n+mp), Nat.sub(mp, 0n), z),
      rp, Nat.sub(rp, 0n), Equal.sym(Nat, Nat.sub(rp, 0n), rp, CL.sub_zero_r(rp))))

# The sharp level bound is below `M` plus the one-class node entry.
def CL.base_lb_r(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr1: {Nat.is_le(1n, r) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
             Nat.add(M, CL.base(CL.vals(k, M), M, k))) == True{} : Bool}:
  match M:
    case 0n:
      NatProof.Nat.is_le_zero_l(CL.base(CL.vals(k, 0n), 0n, k))
    case 1n+mp:
      +AMM : Nat = CL.asum(k, 1n+mp, r, Nat.add(1n+mp, 24n), k)
      +A1 : Nat = CL.asum(k, 1n+mp, 1n, Nat.add(1n+mp, 24n), k)
      +hA : {Nat.is_le(AMM, A1) == True{} : Bool} =
        CL.asum_le_j(k, 1n+mp, r, 1n, Nat.add(1n+mp, 24n), k, hr1)
      +hX1a : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, 1n+mp), AMM), r),
                       Nat.sub(Nat.add(Nat.mul(2n, 1n+mp), A1), r)) == True{}
               : Bool} =
        CL.sub_le_a(Nat.add(Nat.mul(2n, 1n+mp), AMM),
          Nat.add(Nat.mul(2n, 1n+mp), A1), r,
          NatProof.Nat.is_le_add_l(AMM, A1, Nat.mul(2n, 1n+mp), hA))
      +hX1b : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, 1n+mp), A1), r),
                        Nat.sub(Nat.add(Nat.mul(2n, 1n+mp), A1), 1n)) == True{}
               : Bool} =
        CL.sub_le_l(Nat.add(Nat.mul(2n, 1n+mp), A1), 1n, r, hr1)
      +hh : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, 1n+mp), A1), 1n),
                       CL.fmin(1n+mp, k, k)) == True{} : Bool} =
        CL.ixlb_M(k, 1n+mp, hk)
      +hbase : {Nat.is_le(CL.fmin(1n+mp, k, k),
                        Nat.add(1n+mp, CL.base(CL.vals(k, 1n+mp), 1n+mp, k)))
                 == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(
          Nat.add(1n+mp, CL.base(CL.vals(k, 1n+mp), 1n+mp, k)),
          Nat.min(CL.base(CL.vals(k, 1n+mp), 1n+mp, k),
            Nat.add(1n+mp, CL.base(CL.vals(k, 1n+mp), 1n+mp, k))),
          CL.fmin(1n+mp, k, k),
          Equal.sym(Nat, CL.fmin(1n+mp, k, k),
            Nat.min(CL.base(CL.vals(k, 1n+mp), 1n+mp, k),
              Nat.add(1n+mp, CL.base(CL.vals(k, 1n+mp), 1n+mp, k))), {==}),
          CL.min_le_r(CL.base(CL.vals(k, 1n+mp), 1n+mp, k),
            Nat.add(1n+mp, CL.base(CL.vals(k, 1n+mp), 1n+mp, k))))
      NatProof.Nat.is_le_trans(
        Nat.sub(Nat.add(Nat.mul(2n, 1n+mp), AMM), r),
        Nat.sub(Nat.add(Nat.mul(2n, 1n+mp), A1), 1n),
        Nat.add(1n+mp, CL.base(CL.vals(k, 1n+mp), 1n+mp, k)),
        NatProof.Nat.is_le_trans(
          Nat.sub(Nat.add(Nat.mul(2n, 1n+mp), AMM), r),
          Nat.sub(Nat.add(Nat.mul(2n, 1n+mp), A1), r),
          Nat.sub(Nat.add(Nat.mul(2n, 1n+mp), A1), 1n), hX1a, hX1b),
        NatProof.Nat.is_le_trans(
          Nat.sub(Nat.add(Nat.mul(2n, 1n+mp), A1), 1n),
          CL.fmin(1n+mp, k, k),
          Nat.add(1n+mp, CL.base(CL.vals(k, 1n+mp), 1n+mp, k)), hh, hbase))

# The model value at `M` candidates and `r` root classes is above the sharp
# level bound.
def CL.ixlb_M_r(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hrM: {Nat.is_le(r, M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool},
    bK: Bool, +ebK: {bK == Nat.is_le(k, M) : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
             CL.fmin(M, r, k)) == True{} : Bool}:
  match M:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+mp:
      match r:
        case 0n:
          Empty.absurd(
            {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, 1n+mp),
               CL.asum(k, 1n+mp, 0n, Nat.add(1n+mp, 24n), k)), 0n),
               CL.fmin(1n+mp, 0n, k)) == True{} : Bool},
            Logic.Proof.false_ne_true(hr))
        case 1n:
          Empty.absurd(
            {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, 1n+mp),
               CL.asum(k, 1n+mp, 1n, Nat.add(1n+mp, 24n), k)), 1n),
               CL.fmin(1n+mp, 1n, k)) == True{} : Bool},
            Logic.Proof.false_ne_true(hr))
        case 1n+1n+rp:
          match bK:
            case True{}:
          +hM2 : {Nat.is_le(2n, M) == True{} : Bool} =
            NatProof.Nat.is_le_trans(2n, r, M, hr, hrM)
          +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
            NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
          +hr1 : {Nat.is_le(1n, r) == True{} : Bool} =
            NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr)
              +hkM : {Nat.is_le(k, M) == True{} : Bool} =
                Equal.sym(Bool, True{}, Nat.is_le(k, M), ebK)
              +hx0 : {Nat.is_le(
                        Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                          Nat.add(M, 24n), k)), r),
                        Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n),
                          Nat.sub(r, 1n)))) == True{} : Bool} =
                CL.mx_lb_r(k, M, r, hk, hr, hM2, htab)
              +ho : {Nat.is_le(
                       Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                         Nat.add(M, 24n), k)), r),
                       Nat.add(M, CL.omx(CL.vals(k, M), M, r))) == True{}
                     : Bool} =
                CL.ixlb_omx_r(k, M, r, hk, hr, hrM, hkM, hk1, htab)
              +hb : {Nat.is_le(
                       Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                         Nat.add(M, 24n), k)), r),
                       Nat.add(M, CL.base(CL.vals(k, M), M, k))) == True{}
                     : Bool} =
                CL.base_lb_r(k, M, r, hk, hr1)
              +hx : {Nat.is_le(
                        Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                          Nat.add(M, 24n), k)), r),
                        Nat.add(M, CL.mx(CL.vals(k, M), mp, 1n+rp))) == True{} : Bool} =
                NatProof.Nat.is_le_eq_r(
                  Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
                  Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n))),
                  Nat.add(M, CL.mx(CL.vals(k, M), mp, 1n+rp)),
                  Equal.cong(Nat, Nat, z => Nat.add(M, z),
                    CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)),
                    CL.mx(CL.vals(k, M), mp, 1n+rp),
                    Equal.cong(Nat, Nat, z => CL.mx(CL.vals(k, M), z, 1n+rp),
                      Nat.sub(mp, 0n), mp, CL.sub_zero_r(mp))),
                  hx0)
              +h1 : {Nat.is_le(
                       Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                         Nat.add(M, 24n), k)), r),
                       CL.base(CL.vals(k, M), M, r)) == True{} : Bool} =
                NatProof.Nat.is_le_eq_r(
                  Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
                  Nat.min(Nat.add(M, CL.mx(CL.vals(k, M), mp, 1n+rp)),
                    Nat.add(M, CL.omx(CL.vals(k, M), M, r))),
                  CL.base(CL.vals(k, M), M, r),
                  Equal.sym(Nat, CL.base(CL.vals(k, M), M, r),
                    Nat.min(Nat.add(M, CL.mx(CL.vals(k, M), mp, 1n+rp)),
                      Nat.add(M, CL.omx(CL.vals(k, M), M, r))),
                    CL.base_min_s(k, mp, 1n+rp)),
                  CL.min_ge(Nat.add(M, CL.mx(CL.vals(k, M), mp, 1n+rp)),
                    Nat.add(M, CL.omx(CL.vals(k, M), M, r)),
                    Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                      Nat.add(M, 24n), k)), r), hx, ho))
              NatProof.Nat.is_le_eq_r(
                Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
                Nat.min(CL.base(CL.vals(k, M), M, r),
                  Nat.add(M, CL.base(CL.vals(k, M), M, k))),
                CL.fmin(M, r, k),
                {==},
                CL.min_ge(CL.base(CL.vals(k, M), M, r),
                  Nat.add(M, CL.base(CL.vals(k, M), M, k)),
                  Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                    Nat.add(M, 24n), k)), r), h1, hb))
            case False{}:
          +hM2 : {Nat.is_le(2n, M) == True{} : Bool} =
            NatProof.Nat.is_le_trans(2n, r, M, hr, hrM)
          +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
            NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
          +hr1 : {Nat.is_le(1n, r) == True{} : Bool} =
            NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr)
              +efK : {Nat.is_le(k, M) == False{} : Bool} =
                Equal.sym(Bool, False{}, Nat.is_le(k, M), ebK)
              +hMk : {Nat.is_le(M, k) == True{} : Bool} =
                NatProof.Nat.is_le_of_lt(M, k, CL.lt_of_le_false(k, M, efK))
              +hMk2 : {Nat.is_le(M, Nat.mul(r, k)) == True{} : Bool} =
                NatProof.Nat.is_le_trans(M, k, Nat.mul(r, k), hMk,
                  NatProof.Nat.is_le_eq_l(Nat.mul(r, k), Nat.mul(1n, k), k,
                    CB.CB.mul_one_l(k), CB.CB.is_le_mul_l(1n, r, k, NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr))))
              +hx0 : {Nat.is_le(
                        Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                          Nat.add(M, 24n), k)), r),
                        Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n),
                          Nat.sub(r, 1n)))) == True{} : Bool} =
                CL.ixlb_M_mx_below_r(k, M, r, hk, hr, hM2, htab, hMk2)
              +ho : {Nat.is_le(
                       Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                         Nat.add(M, 24n), k)), r),
                       Nat.add(M, CL.omx(CL.vals(k, M), M, r))) == True{}
                     : Bool} =
                CL.ixlb_M_omx_below_r(k, M, r, hk, hr, hM2, htab, hMk2)
              +hb : {Nat.is_le(
                       Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                         Nat.add(M, 24n), k)), r),
                       Nat.add(M, CL.base(CL.vals(k, M), M, k))) == True{}
                     : Bool} =
                CL.base_lb_r(k, M, r, hk, hr1)
              +hx : {Nat.is_le(
                        Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                          Nat.add(M, 24n), k)), r),
                        Nat.add(M, CL.mx(CL.vals(k, M), mp, 1n+rp))) == True{} : Bool} =
                NatProof.Nat.is_le_eq_r(
                  Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
                  Nat.add(M, CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n))),
                  Nat.add(M, CL.mx(CL.vals(k, M), mp, 1n+rp)),
                  Equal.cong(Nat, Nat, z => Nat.add(M, z),
                    CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)),
                    CL.mx(CL.vals(k, M), mp, 1n+rp),
                    Equal.cong(Nat, Nat, z => CL.mx(CL.vals(k, M), z, 1n+rp),
                      Nat.sub(mp, 0n), mp, CL.sub_zero_r(mp))),
                  hx0)
              +h1 : {Nat.is_le(
                       Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                         Nat.add(M, 24n), k)), r),
                       CL.base(CL.vals(k, M), M, r)) == True{} : Bool} =
                NatProof.Nat.is_le_eq_r(
                  Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
                  Nat.min(Nat.add(M, CL.mx(CL.vals(k, M), mp, 1n+rp)),
                    Nat.add(M, CL.omx(CL.vals(k, M), M, r))),
                  CL.base(CL.vals(k, M), M, r),
                  Equal.sym(Nat, CL.base(CL.vals(k, M), M, r),
                    Nat.min(Nat.add(M, CL.mx(CL.vals(k, M), mp, 1n+rp)),
                      Nat.add(M, CL.omx(CL.vals(k, M), M, r))),
                    CL.base_min_s(k, mp, 1n+rp)),
                  CL.min_ge(Nat.add(M, CL.mx(CL.vals(k, M), mp, 1n+rp)),
                    Nat.add(M, CL.omx(CL.vals(k, M), M, r)),
                    Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                      Nat.add(M, 24n), k)), r), hx, ho))
              NatProof.Nat.is_le_eq_r(
                Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r, Nat.add(M, 24n), k)), r),
                Nat.min(CL.base(CL.vals(k, M), M, r),
                  Nat.add(M, CL.base(CL.vals(k, M), M, k))),
                CL.fmin(M, r, k),
                {==},
                CL.min_ge(CL.base(CL.vals(k, M), M, r),
                  Nat.add(M, CL.base(CL.vals(k, M), M, k)),
                  Nat.sub(Nat.add(Nat.mul(2n, M), CL.asum(k, M, r,
                    Nat.add(M, 24n), k)), r), h1, hb))

# The value of the class table at an index below the root class count: zero at
# the empty index and odd afterwards.
def CL.vt(+c: Nat) -> Nat:
  match c:
    case 0n:
      0n
    case 1n+cp:
      Nat.add(Nat.mul(2n, cp), 1n)

# A table prefix whose entries are `CL.vt` starting at `c`.
def CL.Counts(+zs: +List<Nat>, +c: Nat) -> Type:
  match zs:
    case Nil{}:
      Unit
    case Con{h, t}:
      {h == CL.vt(c) : Nat} & CL.Counts(t, Nat.add(c, 1n))

# A counted prefix reads back its value, within the list.
def CL.counts_get(+i: Nat, +zs: +List<Nat>, +c: Nat, hc: CL.Counts(zs, c),
    +hl: {Nat.is_le(Nat.add(i, 1n), List.length(&2, Nat, zs)) == True{}
          : Bool}) ->
  {CL.ix(i, zs) == CL.vt(Nat.add(c, i)) : Nat}:
  match i:
    case 0n:
      match zs:
        case Nil{}:
          Empty.absurd({CL.ix(0n, Nil{}) == CL.vt(Nat.add(c, 0n)) : Nat},
            Logic.Proof.false_ne_true(hl))
        case Con{h, t}:
          (ph, pt) = hc
          Equal.trans(Nat, h, CL.vt(c), CL.vt(Nat.add(c, 0n)), ph,
            Equal.cong(Nat, Nat, z => CL.vt(z), c, Nat.add(c, 0n),
              Equal.sym(Nat, Nat.add(c, 0n), c, NatProof.NatPrf.add_zero(c))))
    case 1n+ip:
      match zs:
        case Nil{}:
          Empty.absurd({CL.ix(1n+ip, Nil{}) == CL.vt(Nat.add(c, 1n+ip)) : Nat},
            Logic.Proof.false_ne_true(hl))
        case Con{h, t}:
          (ph, pt) = hc
          +hl2 : {Nat.is_le(Nat.add(ip, 1n), List.length(&2, Nat, t)) == True{}
                  : Bool} =
            NatProof.Nat.is_le_succ_inv(Nat.add(ip, 1n), List.length(&2, Nat, t),
              NatProof.Nat.is_le_eq_l(Nat.add(1n, List.length(&2, Nat, t)),
                Nat.add(1n, Nat.add(ip, 1n)), Nat.add(1n+ip, 1n),
                Equal.sym(Nat, Nat.add(1n, Nat.add(ip, 1n)), Nat.add(1n+ip, 1n),
                  NatProof.NatPrf.add_assoc(1n, ip, 1n)),
                hl))
          +ih : {CL.ix(ip, t) == CL.vt(Nat.add(Nat.add(c, 1n), ip)) : Nat} =
            CL.counts_get(ip, t, Nat.add(c, 1n), pt, hl2)
          Equal.trans(Nat, CL.ix(ip, t),
            CL.vt(Nat.add(Nat.add(c, 1n), ip)),
            CL.vt(Nat.add(c, 1n+ip)), ih,
            Equal.cong(Nat, Nat, z => CL.vt(z), Nat.add(Nat.add(c, 1n), ip),
              Nat.add(c, 1n+ip),
              NatProof.NatPrf.add_assoc(c, 1n, ip)))

# The length bound after stepping to `c+1`.
def CL.len_shift_c1(+c: Nat, +tp: Nat, +len: Nat,
    +hlen: {Nat.is_le(Nat.add(Nat.add(c, 1n+tp), 1n), len) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(1n+c, tp), 1n), len) == True{} : Bool}:
  +e1 : {Nat.add(c, 1n+tp) == Nat.add(Nat.add(c, 1n), tp) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(c, 1n), tp), Nat.add(c, Nat.add(1n, tp)),
      NatProof.NatPrf.add_assoc(c, 1n, tp))
  +e2 : {Nat.add(Nat.add(c, 1n), tp) == Nat.add(Nat.add(1n, c), tp) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, tp), Nat.add(c, 1n), Nat.add(1n, c),
      NatProof.NatPrf.add_comm(c, 1n))
  +e : {Nat.add(Nat.add(c, 1n+tp), 1n) == Nat.add(Nat.add(1n+c, tp), 1n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
      Nat.add(c, 1n+tp), Nat.add(Nat.add(1n, c), tp), Equal.trans(Nat,
        Nat.add(c, 1n+tp), Nat.add(Nat.add(c, 1n), tp),
        Nat.add(Nat.add(1n, c), tp), e1, e2))
  NatProof.Nat.is_le_eq_l(len, Nat.add(Nat.add(c, 1n+tp), 1n),
    Nat.add(Nat.add(1n+c, tp), 1n), e, hlen)

# The length bound at `c = 1`.
def CL.len_shift_one(+c: Nat, +tp: Nat, +len: Nat,
    +hlen: {Nat.is_le(Nat.add(Nat.add(c, 1n+tp), 1n), len) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(1n, tp), 1n), len) == True{} : Bool}:
  NatProof.Nat.is_le_trans(Nat.add(Nat.add(1n, tp), 1n),
    Nat.add(Nat.add(c, 1n+tp), 1n), len,
    NatProof.Nat.is_le_eq_r(Nat.add(Nat.add(1n, tp), 1n),
      Nat.add(c, Nat.add(Nat.add(1n, tp), 1n)),
      Nat.add(Nat.add(c, 1n+tp), 1n),
      Equal.sym(Nat, Nat.add(Nat.add(c, 1n+tp), 1n),
        Nat.add(c, Nat.add(Nat.add(1n, tp), 1n)),
        Equal.sym(Nat, Nat.add(c, Nat.add(Nat.add(1n, tp), 1n)),
          Nat.add(Nat.add(c, 1n+tp), 1n),
          Equal.sym(Nat, Nat.add(Nat.add(c, 1n+tp), 1n),
            Nat.add(c, Nat.add(1n+tp, 1n)),
            NatProof.NatPrf.add_assoc(c, 1n+tp, 1n)))),
      NatProof.Nat.is_le_add_self_l(c, Nat.add(Nat.add(1n, tp), 1n))),
    hlen)

# `2*(1+c) - 1 = 1 + 2*c`.
def CL.sub_mul2(+c: Nat) ->
  {Nat.sub(Nat.mul(2n, 1n+c), 1n) == Nat.add(1n, Nat.mul(2n, c)) : Nat}:
  +Z : Nat = Nat.add(c, 0n)
  +ht : {Z == Nat.add(c, 0n) : Nat} = {==}
  +e1 : {Nat.sub(Nat.add(c, Nat.add(1n, Z)), 0n)
         == Nat.add(c, Nat.add(1n, Z)) : Nat} =
    CL.sub_zero_r(Nat.add(c, Nat.add(1n, Z)))
  +e2 : {Nat.add(c, Nat.add(1n, Z)) == Nat.add(Nat.add(c, 1n), Z) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(c, 1n), Z),
      Nat.add(c, Nat.add(1n, Z)), NatProof.NatPrf.add_assoc(c, 1n, Z))
  +e3 : {Nat.add(Nat.add(c, 1n), Z) == Nat.add(Nat.add(1n, c), Z) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, Z), Nat.add(c, 1n), Nat.add(1n, c),
      NatProof.NatPrf.add_comm(c, 1n))
  +e4 : {Nat.add(Nat.add(1n, c), Z) == Nat.add(1n, Nat.add(c, Z)) : Nat} =
    NatProof.NatPrf.add_assoc(1n, c, Z)
  +e5 : {Nat.add(1n, Nat.add(c, Z)) == Nat.add(1n, Nat.mul(2n, c)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(c, Z), Nat.mul(2n, c),
      Equal.trans(Nat, Nat.add(c, Z), Nat.add(c, c),
        Nat.mul(2n, c),
        Equal.cong(Nat, Nat, z => Nat.add(c, z), Nat.add(c, 0n), c,
          NatProof.NatPrf.add_zero(c)),
        Equal.sym(Nat, Nat.mul(2n, c), Nat.add(c, c), CL.mul2(c))))
  Equal.trans(Nat, Nat.sub(Nat.mul(2n, 1n+c), 1n),
    Nat.sub(Nat.add(c, Nat.add(1n, Z)), 0n),
    Nat.add(1n, Nat.mul(2n, c)),
    {==},
    Equal.trans(Nat, Nat.sub(Nat.add(c, Nat.add(1n, Z)), 0n),
      Nat.add(c, Nat.add(1n, Z)),
      Nat.add(1n, Nat.mul(2n, c)), e1,
      Equal.trans(Nat, Nat.add(c, Nat.add(1n, Z)),
        Nat.add(Nat.add(c, 1n), Z),
        Nat.add(1n, Nat.mul(2n, c)), e2,
        Equal.trans(Nat, Nat.add(Nat.add(c, 1n), Z),
          Nat.add(Nat.add(1n, c), Z),
          Nat.add(1n, Nat.mul(2n, c)), e3,
          Equal.trans(Nat, Nat.add(Nat.add(1n, c), Z),
            Nat.add(1n, Nat.add(c, Z)),
            Nat.add(1n, Nat.mul(2n, c)), e4, e5)))))

# An index below `ct` is below the list once `ct+1` is.
def CL.len_of_le(+i: Nat, +ct: Nat, +len: Nat,
    +hlen: {Nat.is_le(Nat.add(ct, 1n), len) == True{} : Bool},
    +h: {Nat.is_le(i, ct) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(i, 1n), len) == True{} : Bool}:
  NatProof.Nat.is_le_trans(Nat.add(i, 1n), Nat.add(ct, 1n), len,
    NatProof.Nat.is_le_add_r(i, ct, 1n, h), hlen)

# The bound at `c = 1+cp` in the normal form the checker produces.
def CL.nf0(+cp: Nat) ->
  {Nat.sub(Nat.add(cp, Nat.add(1n, Nat.add(cp, 0n))), Nat.min(cp, 0n))
   == Nat.add(1n, Nat.add(cp, Nat.add(cp, 0n))) : Nat}:
  match cp:
    case 0n:
      {==}
    case 1n+cq:
      +W : Nat = Nat.add(1n+cq, 0n)
      +e : {Nat.add(cq, Nat.add(1n, W)) == Nat.add(1n+cq, W) : Nat} =
        Equal.trans(Nat, Nat.add(cq, Nat.add(1n, W)),
          Nat.add(Nat.add(cq, 1n), W), Nat.add(1n+cq, W),
          Equal.sym(Nat, Nat.add(Nat.add(cq, 1n), W),
            Nat.add(cq, Nat.add(1n, W)),
            NatProof.NatPrf.add_assoc(cq, 1n, W)),
          Equal.cong(Nat, Nat, z => Nat.add(z, W),
            Nat.add(cq, 1n), Nat.add(1n, cq), NatProof.NatPrf.add_comm(cq, 1n)))
      Equal.cong(Nat, Nat, z => Nat.add(1n, z),
        Nat.add(cq, Nat.add(1n, W)), Nat.add(1n+cq, W), e)

# The one-class walk just reads the table at `t + c`.
def CL.sm_one(+t: Nat, +c: Nat, +zs: +List<Nat>) ->
  {CL.sm(zs, t, 1n, c) == CL.ix(Nat.add(t, c), zs) : Nat}:
  match t:
    case 0n:
      {==}
    case 1n+tp:
      +ih : {CL.sm(zs, tp, 1n, Nat.add(1n, c))
             == CL.ix(Nat.add(tp, Nat.add(1n, c)), zs) : Nat} =
        CL.sm_one(tp, Nat.add(1n, c), zs)
      Equal.trans(Nat, CL.sm(zs, 1n+tp, 1n, c),
        CL.sm(zs, tp, 1n, Nat.add(1n, c)),
        CL.ix(Nat.add(1n+tp, c), zs),
        Equal.cong(Nat, Nat, z => CL.sm(zs, tp, 1n, z),
          Nat.add(c, 1n), Nat.add(1n, c), NatProof.NatPrf.add_comm(c, 1n)),
        Equal.trans(Nat, CL.sm(zs, tp, 1n, Nat.add(1n, c)),
          CL.ix(Nat.add(tp, Nat.add(1n, c)), zs),
          CL.ix(Nat.add(1n+tp, c), zs),
          ih,
          Equal.cong(Nat, Nat, z => CL.ix(z, zs),
            Nat.add(tp, Nat.add(1n, c)), Nat.add(1n+tp, c),
            Equal.trans(Nat, Nat.add(tp, Nat.add(1n, c)),
              Nat.add(Nat.add(tp, 1n), c), Nat.add(Nat.add(1n, tp), c),
              Equal.sym(Nat, Nat.add(Nat.add(tp, 1n), c),
                Nat.add(tp, Nat.add(1n, c)), NatProof.NatPrf.add_assoc(tp, 1n, c)),
              Equal.cong(Nat, Nat, z => Nat.add(z, c),
                Nat.add(tp, 1n), Nat.add(1n, tp), NatProof.NatPrf.add_comm(tp, 1n))))))

# A successor is never at most zero.
def CL.succ_not_le_zero(+a: Nat, +x: Nat) ->
  {Nat.is_le(Nat.add(a, Nat.add(1n, x)), 0n) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      {==}

# The minimum with zero is zero.
def CL.min_zero(+x: Nat) -> {Nat.min(x, 0n) == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+xp:
      {==}

# The minimum of a successor and one is one.
def CL.min_one(+x: Nat) -> {Nat.min(Nat.add(1n, x), 1n) == 1n : Nat}:
  Equal.trans(Nat, Nat.min(Nat.add(1n, x), 1n),
    Nat.add(1n, Nat.min(x, 0n)), 1n, {==},
    Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.min(x, 0n), 0n, CL.min_zero(x)))

# `2*(1+c) - min(1+c,1) = 1 + 2*c`.
def CL.nf1(+cp: Nat) ->
  {Nat.sub(Nat.mul(2n, 1n+cp), Nat.min(1n+cp, 1n)) == Nat.add(1n, Nat.mul(2n, cp))
   : Nat}:
  Equal.trans(Nat, Nat.sub(Nat.mul(2n, 1n+cp), Nat.min(1n+cp, 1n)),
    Nat.sub(Nat.mul(2n, 1n+cp), 1n),
    Nat.add(1n, Nat.mul(2n, cp)),
    Equal.cong(Nat, Nat, z => Nat.sub(Nat.mul(2n, 1n+cp), z),
      Nat.min(1n+cp, 1n), 1n, CL.min_one(cp)),
    CL.sub_mul2(cp))

# A table prefix whose entries are `CL.vt` starting at `c`, as a Bool so its
# proof is reusable data.
def CL.CountsB(+zs: +List<Nat>, +c: Nat) -> Bool:
  match zs:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.and(Nat.is_eq(h, CL.vt(c)), CL.CountsB(t, Nat.add(c, 1n)))

# A counted prefix reads back its value, within the list.
def CL.countsB_get(+i: Nat, +zs: +List<Nat>, +c: Nat,
    +hc: {CL.CountsB(zs, c) == True{} : Bool},
    +hl: {Nat.is_le(Nat.add(i, 1n), List.length(&2, Nat, zs)) == True{} : Bool}) ->
  {CL.ix(i, zs) == CL.vt(Nat.add(c, i)) : Nat}:
  match i:
    case 0n:
      match zs:
        case Nil{}:
          Empty.absurd({CL.ix(0n, Nil{}) == CL.vt(Nat.add(c, 0n)) : Nat},
            Logic.Proof.false_ne_true(hl))
        case Con{h, t}:
          +h1 : {Nat.is_eq(h, CL.vt(c)) == True{} : Bool} =
            Logic.Proof.and_true_l(Nat.is_eq(h, CL.vt(c)), CL.CountsB(t, Nat.add(c, 1n)), hc)
          +h2 : {h == CL.vt(c) : Nat} = NatProof.NatPrf.is_eq_true(h, CL.vt(c), h1)
          Equal.trans(Nat, h, CL.vt(c), CL.vt(Nat.add(c, 0n)), h2,
            Equal.cong(Nat, Nat, z => CL.vt(z), c, Nat.add(c, 0n),
              Equal.sym(Nat, Nat.add(c, 0n), c, NatProof.NatPrf.add_zero(c))))
    case 1n+ip:
      match zs:
        case Nil{}:
          Empty.absurd({CL.ix(1n+ip, Nil{}) == CL.vt(Nat.add(c, 1n+ip)) : Nat},
            Logic.Proof.false_ne_true(hl))
        case Con{h, t}:
          +h1 : {CL.CountsB(t, Nat.add(c, 1n)) == True{} : Bool} =
            Logic.Proof.and_true_r(Nat.is_eq(h, CL.vt(c)),
              CL.CountsB(t, Nat.add(c, 1n)), hc)
          +hl2 : {Nat.is_le(Nat.add(ip, 1n), List.length(&2, Nat, t)) == True{}
                  : Bool} =
            NatProof.Nat.is_le_succ_inv(Nat.add(ip, 1n), List.length(&2, Nat, t),
              NatProof.Nat.is_le_eq_l(Nat.add(1n, List.length(&2, Nat, t)),
                Nat.add(1n, Nat.add(ip, 1n)), Nat.add(1n+ip, 1n),
                Equal.sym(Nat, Nat.add(1n, Nat.add(ip, 1n)), Nat.add(1n+ip, 1n),
                  NatProof.NatPrf.add_assoc(1n, ip, 1n)),
                hl))
          Equal.trans(Nat, CL.ix(ip, t), CL.vt(Nat.add(Nat.add(c, 1n), ip)),
            CL.vt(Nat.add(c, 1n+ip)),
            CL.countsB_get(ip, t, Nat.add(c, 1n), h1, hl2),
            Equal.cong(Nat, Nat, z => CL.vt(z), Nat.add(Nat.add(c, 1n), ip),
              Nat.add(c, 1n+ip),
              NatProof.NatPrf.add_assoc(c, 1n, ip)))

# The class walk stays under its level bound.
def CL.sm_le_vt(+t: Nat, +j: Nat, +c: Nat, +zs: +List<Nat>, +hc: {CL.CountsB(zs, 0n) == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(Nat.add(c, t), 1n), List.length(&2, Nat, zs))
            == True{} : Bool},
    +hj: {Nat.is_le(Nat.add(t, Nat.min(c, 1n)), j) == True{} : Bool}) ->
  {Nat.is_le(CL.sm(zs, t, j, c),
             Nat.add(t, Nat.sub(Nat.mul(2n, c), Nat.min(c, 1n)))) == True{}
   : Bool}:
  match t:
    case 0n:
      match c:
        case 0n:
          +hg : {CL.ix(0n, zs) == 0n : Nat} =
            CL.countsB_get(0n, zs, 0n, hc,
              CL.len_of_le(0n, Nat.add(0n, 0n), List.length(&2, Nat, zs), hlen, {==}))
          NatProof.Nat.is_le_eq_l(0n, 0n, CL.ix(0n, zs),
            Equal.sym(Nat, CL.ix(0n, zs), 0n, hg),
            NatProof.Nat.is_le_refl(0n))
        case 1n+cp:
          +hg : {CL.ix(1n+cp, zs) == CL.vt(1n+cp) : Nat} =
            CL.countsB_get(1n+cp, zs, 0n, hc,
              CL.len_of_le(1n+cp, Nat.add(1n+cp, 0n), List.length(&2, Nat, zs),
                hlen, NatProof.Nat.is_le_eq_r(1n+cp, 1n+cp, Nat.add(1n+cp, 0n),
                  Equal.sym(Nat, Nat.add(1n+cp, 0n), 1n+cp,
                    NatProof.NatPrf.add_zero(1n+cp)),
                  NatProof.Nat.is_le_refl(1n+cp))))
          +hix : {CL.ix(1n+cp, zs) == Nat.add(1n, Nat.add(cp, Nat.add(cp, 0n)))
                  : Nat} =
            Equal.trans(Nat, CL.ix(1n+cp, zs), CL.vt(1n+cp),
              Nat.add(1n, Nat.add(cp, Nat.add(cp, 0n))), hg,
              NatProof.NatPrf.add_comm(Nat.add(cp, Nat.add(cp, 0n)), 1n))
          NatProof.Nat.is_le_eq_l(
            Nat.sub(Nat.add(cp, Nat.add(1n, Nat.add(cp, 0n))), Nat.min(cp, 0n)),
            Nat.add(1n, Nat.add(cp, Nat.add(cp, 0n))), CL.ix(1n+cp, zs),
            Equal.sym(Nat, CL.ix(1n+cp, zs),
              Nat.add(1n, Nat.add(cp, Nat.add(cp, 0n))), hix),
            NatProof.Nat.is_le_eq_r(Nat.add(1n, Nat.add(cp, Nat.add(cp, 0n))),
              Nat.add(1n, Nat.add(cp, Nat.add(cp, 0n))),
              Nat.sub(Nat.add(cp, Nat.add(1n, Nat.add(cp, 0n))), Nat.min(cp, 0n)),
              Equal.sym(Nat,
                Nat.sub(Nat.add(cp, Nat.add(1n, Nat.add(cp, 0n))), Nat.min(cp, 0n)),
                Nat.add(1n, Nat.add(cp, Nat.add(cp, 0n))), CL.nf0(cp)),
              NatProof.Nat.is_le_refl(Nat.add(1n, Nat.add(cp, Nat.add(cp, 0n))))))
    case 1n+tp:
      match j:
        case 0n:
          NatProof.Nat.is_le_zero_l(Nat.add(1n+tp,
            Nat.sub(Nat.mul(2n, c), Nat.min(c, 1n))))
        case 1n:
          match c:
            case 0n:
              +hetp : {tp == 0n : Nat} =
                NatProof.Nat.eq_zero_of_le_zero(tp,
                  NatProof.Nat.is_le_eq_l(0n, Nat.add(tp, 0n), tp,
                    NatProof.NatPrf.add_zero(tp), hj))
              +hsm : {CL.sm(zs, tp, 1n, 1n) == CL.ix(Nat.add(tp, 1n), zs) : Nat} =
                CL.sm_one(tp, 1n, zs)
              +hg : {CL.ix(1n+tp, zs) == Nat.add(Nat.add(tp, Nat.add(tp, 0n)), 1n)
                     : Nat} =
                CL.countsB_get(1n+tp, zs, 0n, hc,
                  CL.len_of_le(1n+tp, Nat.add(0n, 1n+tp), List.length(&2, Nat, zs),
                    hlen, NatProof.Nat.is_le_refl(Nat.add(1n, tp))))
              +hx1 : {CL.ix(Nat.add(tp, 1n), zs)
                      == Nat.add(Nat.add(tp, Nat.add(tp, 0n)), 1n) : Nat} =
                Equal.trans(Nat, CL.ix(Nat.add(tp, 1n), zs), CL.ix(1n+tp, zs),
                  Nat.add(Nat.add(tp, Nat.add(tp, 0n)), 1n),
                  Equal.cong(Nat, Nat, z => CL.ix(z, zs), Nat.add(tp, 1n),
                    Nat.add(1n, tp), NatProof.NatPrf.add_comm(tp, 1n)), hg)
              +hx2 : {Nat.add(Nat.add(tp, Nat.add(tp, 0n)), 1n) == 1n : Nat} =
                Equal.trans(Nat, Nat.add(Nat.add(tp, Nat.add(tp, 0n)), 1n),
                  Nat.add(Nat.add(0n, Nat.add(0n, 0n)), 1n), 1n,
                  Equal.cong(Nat, Nat,
                    z => Nat.add(Nat.add(z, Nat.add(z, 0n)), 1n), tp, 0n, hetp),
                  {==})
              +hx : {CL.sm(zs, tp, 1n, 1n) == 1n : Nat} =
                Equal.trans(Nat, CL.sm(zs, tp, 1n, 1n),
                  CL.ix(Nat.add(tp, 1n), zs), 1n, hsm,
                  Equal.trans(Nat, CL.ix(Nat.add(tp, 1n), zs),
                    Nat.add(Nat.add(tp, Nat.add(tp, 0n)), 1n), 1n, hx1, hx2))
              +e3 : {1n == Nat.add(1n, Nat.add(tp, 0n)) : Nat} =
                Equal.trans(Nat, 1n, Nat.add(1n, tp), Nat.add(1n, Nat.add(tp, 0n)),
                  Equal.sym(Nat, Nat.add(1n, tp), 1n,
                    Equal.trans(Nat, Nat.add(1n, tp), Nat.add(1n, 0n), 1n,
                      Equal.cong(Nat, Nat, z => Nat.add(1n, z), tp, 0n, hetp), {==})),
                  Equal.cong(Nat, Nat, z => Nat.add(1n, z), tp, Nat.add(tp, 0n),
                    Equal.sym(Nat, Nat.add(tp, 0n), tp, NatProof.NatPrf.add_zero(tp))))
              NatProof.Nat.is_le_eq_r(CL.sm(zs, tp, 1n, 1n), 1n,
                Nat.add(1n, Nat.add(tp, 0n)), e3,
                NatProof.Nat.is_le_eq_l(1n, 1n, CL.sm(zs, tp, 1n, 1n),
                  Equal.sym(Nat, CL.sm(zs, tp, 1n, 1n), 1n, hx),
                  NatProof.Nat.is_le_refl(1n)))
            case 1n+cp:
              Empty.absurd(
                {Nat.is_le(CL.sm(zs, 1n+tp, 1n, 1n+cp),
                   Nat.add(1n+tp, Nat.sub(Nat.mul(2n, 1n+cp),
                     Nat.min(1n+cp, 1n)))) == True{} : Bool},
                Logic.Proof.false_ne_true(
                  Equal.trans(Bool, False{},
                    Nat.is_le(Nat.add(tp, Nat.add(1n, Nat.min(cp, 0n))), 0n),
                    True{},
                    Equal.sym(Bool,
                      Nat.is_le(Nat.add(tp, Nat.add(1n, Nat.min(cp, 0n))), 0n),
                      False{}, CL.succ_not_le_zero(tp, Nat.min(cp, 0n))), hj)))
        case 1n+1n+pp:
          match c:
            case 0n:
              +ih : {Nat.is_le(CL.sm(zs, tp, 1n+1n+pp, 1n),
                       Nat.add(tp, Nat.sub(Nat.mul(2n, 1n), Nat.min(1n, 1n)))) == True{}
                     : Bool} =
                CL.sm_le_vt(tp, 1n+1n+pp, 1n, zs, hc, hlen,
                  NatProof.Nat.is_le_eq_r(Nat.add(tp, 1n),
                    Nat.add(Nat.add(1n, pp), 1n), Nat.add(2n, pp),
                    Equal.cong(Nat, Nat, z => Nat.add(1n, z),
                      Nat.add(pp, 1n), Nat.add(1n, pp), NatProof.NatPrf.add_comm(pp, 1n)),
                    NatProof.Nat.is_le_add_r(tp, Nat.add(1n, pp), 1n,
                      NatProof.Nat.is_le_eq_l(Nat.add(1n, pp), Nat.add(tp, 0n),
                        tp, NatProof.NatPrf.add_zero(tp), hj))))
              NatProof.Nat.is_le_eq_r(CL.sm(zs, 1n+tp, 1n+1n+pp, 0n),
                Nat.add(tp, 1n),
                Nat.add(1n+tp, Nat.sub(0n, Nat.min(0n, 1n))),
                Equal.trans(Nat, Nat.add(tp, 1n), Nat.add(1n, tp),
                  Nat.add(1n+tp, Nat.sub(0n, Nat.min(0n, 1n))),
                  NatProof.NatPrf.add_comm(tp, 1n),
                  Equal.cong(Nat, Nat, z => Nat.add(1n, z), tp,
                    Nat.add(tp, 0n),
                    Equal.sym(Nat, Nat.add(tp, 0n), tp,
                      NatProof.NatPrf.add_zero(tp)))),
                NatProof.Nat.is_le_trans(CL.sm(zs, 1n+tp, 1n+1n+pp, 0n),
                  CL.sm(zs, tp, 1n+1n+pp, 1n), Nat.add(tp, 1n),
                  CL.min_le_l(CL.sm(zs, tp, 1n+1n+pp, 1n),
                    Nat.add(CL.ix(0n, zs), CL.sm(zs, tp, 1n+pp, 1n))),
                  ih))
            case 1n+cp:
              +ih : {Nat.is_le(CL.sm(zs, tp, 1n+pp, 1n),
                       Nat.add(tp, Nat.sub(Nat.mul(2n, 1n), Nat.min(1n, 1n)))) == True{}
                     : Bool} =
                CL.sm_le_vt(tp, 1n+pp, 1n, zs, hc,
                  CL.len_shift_one(1n+cp, tp, List.length(&2, Nat, zs), hlen),
                  NatProof.Nat.is_le_trans(Nat.add(tp, 1n),
                    Nat.add(tp, Nat.add(1n, Nat.min(cp, 0n))), Nat.add(1n, pp),
                    NatProof.Nat.is_le_add_l(1n, Nat.add(1n, Nat.min(cp, 0n)), tp,
                      CB.CB.is_le_add_self_r(1n, Nat.min(cp, 0n))),
                    hj))
              +hg : {CL.ix(1n+cp, zs) == CL.vt(1n+cp) : Nat} =
                CL.countsB_get(1n+cp, zs, 0n, hc,
                  NatProof.Nat.is_le_trans(Nat.add(Nat.add(1n, cp), 1n),
                    Nat.add(Nat.add(Nat.add(1n, cp), 1n+tp), 1n),
                    List.length(&2, Nat, zs),
                    NatProof.Nat.is_le_add_r(Nat.add(1n, cp),
                      Nat.add(Nat.add(1n, cp), 1n+tp), 1n,
                      CB.CB.is_le_add_self_r(Nat.add(1n, cp), 1n+tp)),
                    hlen))
              +hix : {Nat.is_le(CL.ix(1n+cp, zs), Nat.add(1n, Nat.mul(2n, cp)))
                       == True{} : Bool} =
                NatProof.Nat.is_le_eq_r(CL.ix(1n+cp, zs), CL.vt(1n+cp),
                  Nat.add(1n, Nat.mul(2n, cp)),
                  NatProof.NatPrf.add_comm(Nat.mul(2n, cp), 1n),
                  NatProof.Nat.is_le_eq_r(CL.ix(1n+cp, zs), CL.ix(1n+cp, zs),
                    CL.vt(1n+cp), hg, NatProof.Nat.is_le_refl(CL.ix(1n+cp, zs))))
              +hsum : {Nat.is_le(Nat.add(CL.ix(1n+cp, zs), CL.sm(zs, tp, 1n+pp, 1n)),
                         Nat.add(Nat.add(1n, Nat.mul(2n, cp)), Nat.add(tp, 1n)))
                       == True{} : Bool} =
                CB.CB.is_le_add(CL.ix(1n+cp, zs), Nat.add(1n, Nat.mul(2n, cp)),
                  CL.sm(zs, tp, 1n+pp, 1n), Nat.add(tp, 1n), hix, ih)
              +h4 : {Nat.add(Nat.add(1n, Nat.mul(2n, cp)), Nat.add(tp, 1n))
                     == Nat.add(Nat.add(1n, tp), Nat.add(1n, Nat.mul(2n, cp))) : Nat} =
                Equal.trans(Nat,
                  Nat.add(Nat.add(1n, Nat.mul(2n, cp)), Nat.add(tp, 1n)),
                  Nat.add(Nat.add(1n, tp), Nat.add(Nat.mul(2n, cp), 1n)),
                  Nat.add(Nat.add(1n, tp), Nat.add(1n, Nat.mul(2n, cp))),
                  CB.CB.add4(1n, Nat.mul(2n, cp), tp, 1n),
                  Equal.cong(Nat, Nat, z => Nat.add(Nat.add(1n, tp), z),
                    Nat.add(Nat.mul(2n, cp), 1n), Nat.add(1n, Nat.mul(2n, cp)),
                    NatProof.NatPrf.add_comm(Nat.mul(2n, cp), 1n)))
              NatProof.Nat.is_le_trans(CL.sm(zs, 1n+tp, 1n+1n+pp, 1n+cp),
                Nat.add(CL.ix(1n+cp, zs), CL.sm(zs, tp, 1n+pp, 1n)),
                Nat.add(1n+tp, Nat.sub(Nat.mul(2n, 1n+cp), Nat.min(1n+cp, 1n))),
                CL.min_le_r(CL.sm(zs, tp, 1n+1n+pp, Nat.add(1n+cp, 1n)),
                  Nat.add(CL.ix(1n+cp, zs), CL.sm(zs, tp, 1n+pp, 1n))),
                NatProof.Nat.is_le_trans(
                  Nat.add(CL.ix(1n+cp, zs), CL.sm(zs, tp, 1n+pp, 1n)),
                  Nat.add(Nat.add(1n, Nat.mul(2n, cp)), Nat.add(tp, 1n)),
                  Nat.add(1n+tp, Nat.sub(Nat.mul(2n, 1n+cp), Nat.min(1n+cp, 1n))),
                  hsum,
                  NatProof.Nat.is_le_eq_r(
                    Nat.add(Nat.add(1n, Nat.mul(2n, cp)), Nat.add(tp, 1n)),
                    Nat.add(Nat.add(1n, Nat.mul(2n, cp)), Nat.add(tp, 1n)),
                    Nat.add(1n+tp, Nat.sub(Nat.mul(2n, 1n+cp), Nat.min(1n+cp, 1n))),
                    Equal.trans(Nat,
                      Nat.add(Nat.add(1n, Nat.mul(2n, cp)), Nat.add(tp, 1n)),
                      Nat.add(Nat.add(1n, tp), Nat.add(1n, Nat.mul(2n, cp))),
                      Nat.add(Nat.add(1n, tp), Nat.sub(Nat.mul(2n, 1n+cp), Nat.min(1n+cp, 1n))),
                      h4,
                      Equal.cong(Nat, Nat,
                        z => Nat.add(Nat.add(1n, tp), z),
                        Nat.add(1n, Nat.mul(2n, cp)),
                        Nat.sub(Nat.mul(2n, 1n+cp), Nat.min(1n+cp, 1n)),
                        Equal.sym(Nat, Nat.sub(Nat.mul(2n, 1n+cp), Nat.min(1n+cp, 1n)),
                          Nat.add(1n, Nat.mul(2n, cp)), CL.nf1(cp)))),
                    NatProof.Nat.is_le_refl(Nat.add(Nat.add(1n, Nat.mul(2n, cp)),
                      Nat.add(tp, 1n))))))

# A counted prefix stays counted after appending one value at the right index.
def CL.countsB_app1(+xs: +List<Nat>, +v: Nat, +c: Nat,
    +hc: {CL.CountsB(xs, c) == True{} : Bool},
    +hv: {v == CL.vt(Nat.add(c, List.length(&2, Nat, xs))) : Nat}) ->
  {CL.CountsB(CL.app1(xs, v), c) == True{} : Bool}:
  match xs:
    case Nil{}:
      +hve : {v == CL.vt(c) : Nat} =
        Equal.trans(Nat, v, CL.vt(Nat.add(c, 0n)), CL.vt(c), hv,
          Equal.cong(Nat, Nat, z => CL.vt(z), Nat.add(c, 0n), c,
            NatProof.NatPrf.add_zero(c)))
      +heq : {Nat.is_eq(v, CL.vt(c)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(v, CL.vt(c)), Nat.is_eq(CL.vt(c), CL.vt(c)),
          True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, CL.vt(c)), v,
            CL.vt(c), hve), NatProof.NatPrf.is_eq_refl(CL.vt(c)))
      Logic.Proof.and_intro(Nat.is_eq(v, CL.vt(c)), True{}, heq, {==})
    case Con{h, t}:
      +h1 : {Nat.is_eq(h, CL.vt(c)) == True{} : Bool} =
        Logic.Proof.and_true_l(Nat.is_eq(h, CL.vt(c)),
          CL.CountsB(t, Nat.add(c, 1n)), hc)
      +h2 : {CL.CountsB(t, Nat.add(c, 1n)) == True{} : Bool} =
        Logic.Proof.and_true_r(Nat.is_eq(h, CL.vt(c)),
          CL.CountsB(t, Nat.add(c, 1n)), hc)
      +hv2 : {v == CL.vt(Nat.add(Nat.add(c, 1n), List.length(&2, Nat, t))) : Nat} =
        Equal.trans(Nat, v, CL.vt(Nat.add(c, Nat.add(1n, List.length(&2, Nat, t)))),
          CL.vt(Nat.add(Nat.add(c, 1n), List.length(&2, Nat, t))), hv,
          Equal.cong(Nat, Nat, z => CL.vt(z),
            Nat.add(c, Nat.add(1n, List.length(&2, Nat, t))),
            Nat.add(Nat.add(c, 1n), List.length(&2, Nat, t)),
            Equal.sym(Nat, Nat.add(Nat.add(c, 1n), List.length(&2, Nat, t)),
              Nat.add(c, Nat.add(1n, List.length(&2, Nat, t))),
              NatProof.NatPrf.add_assoc(c, 1n, List.length(&2, Nat, t)))))
      Logic.Proof.and_intro(Nat.is_eq(h, CL.vt(c)),
        CL.CountsB(CL.app1(t, v), Nat.add(c, 1n)), h1,
        CL.countsB_app1(t, v, Nat.add(c, 1n), h2, hv2))

# The odd form of the table value: `2p - 1 = vt(p)`.
def CL.odd_vt(+p: Nat) -> {Nat.sub(Nat.mul(2n, p), 1n) == CL.vt(p) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+cp:
      +X : Nat = Nat.add(cp, 0n)
      +e1 : {Nat.sub(Nat.add(cp, Nat.add(1n, X)), 0n) == Nat.add(cp, Nat.add(1n, X))
             : Nat} =
        CL.sub_zero_r(Nat.add(cp, Nat.add(1n, X)))
      +e2 : {Nat.add(cp, Nat.add(1n, X)) == Nat.add(1n, Nat.add(cp, X)) : Nat} =
        Equal.trans(Nat, Nat.add(cp, Nat.add(1n, X)),
          Nat.add(Nat.add(cp, 1n), X), Nat.add(1n, Nat.add(cp, X)),
          Equal.sym(Nat, Nat.add(Nat.add(cp, 1n), X),
            Nat.add(cp, Nat.add(1n, X)), NatProof.NatPrf.add_assoc(cp, 1n, X)),
          Equal.trans(Nat, Nat.add(Nat.add(cp, 1n), X),
            Nat.add(Nat.add(1n, cp), X), Nat.add(1n, Nat.add(cp, X)),
            Equal.cong(Nat, Nat, z => Nat.add(z, X), Nat.add(cp, 1n),
              Nat.add(1n, cp), NatProof.NatPrf.add_comm(cp, 1n)),
            NatProof.NatPrf.add_assoc(1n, cp, X)))
      +e3 : {Nat.add(1n, Nat.add(cp, X)) == Nat.add(Nat.add(cp, X), 1n) : Nat} =
        NatProof.NatPrf.add_comm(1n, Nat.add(cp, X))
      +e4 : {Nat.add(Nat.add(cp, X), 1n) == Nat.add(Nat.mul(2n, cp), 1n) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
          Nat.add(cp, X), Nat.mul(2n, cp),
          Equal.trans(Nat, Nat.add(cp, X), Nat.add(cp, cp), Nat.mul(2n, cp),
            Equal.cong(Nat, Nat, z => Nat.add(cp, z), X, cp,
              NatProof.NatPrf.add_zero(cp)),
            Equal.sym(Nat, Nat.mul(2n, cp), Nat.add(cp, cp), CL.mul2(cp))))
      Equal.trans(Nat, Nat.sub(Nat.add(cp, Nat.add(1n, X)), 0n),
        Nat.add(cp, Nat.add(1n, X)),
        Nat.add(Nat.mul(2n, cp), 1n),
        e1, Equal.trans(Nat, Nat.add(cp, Nat.add(1n, X)),
          Nat.add(1n, Nat.add(cp, X)), Nat.add(Nat.mul(2n, cp), 1n),
          e2, Equal.trans(Nat, Nat.add(1n, Nat.add(cp, X)),
            Nat.add(Nat.add(cp, X), 1n), Nat.add(Nat.mul(2n, cp), 1n),
            e3, e4)))

# No candidates left to distribute: the class minimum is zero.
def CL.mx_zero(+zs: +List<Nat>, +j: Nat) -> {CL.mx(zs, 0n, j) == 0n : Nat}:
  {==}

# One less than twice plus the double: the `sub(·,1)` sits on a successor.
def CL.sub_2p(+p: Nat) ->
  {Nat.sub(Nat.add(2n, Nat.add(p, p)), 1n) == Nat.add(1n, Nat.add(p, p)) : Nat}:
  Equal.trans(Nat, Nat.sub(Nat.add(2n, Nat.add(p, p)), 1n),
    Nat.sub(Nat.add(1n, Nat.add(p, p)), 0n),
    Nat.add(1n, Nat.add(p, p)),
    {==}, CL.sub_zero_r(Nat.add(1n, Nat.add(p, p))))

# Twice a successor is two plus the double.
def CL.mul2_succ(+p: Nat) ->
  {Nat.mul(2n, 1n+p) == Nat.add(2n, Nat.add(p, p)) : Nat}:
  Equal.trans(Nat, Nat.mul(2n, 1n+p), Nat.add(1n+p, 1n+p),
    Nat.add(2n, Nat.add(p, p)), CL.mul2(1n+p), CB.CB.add4(1n, p, 1n, p))

# The class term at the root: one plus the double is twice the successor, less
# one.
def CL.add_pp(+pp: Nat) ->
  {Nat.add(Nat.add(1n, pp), pp) == Nat.sub(Nat.mul(2n, 1n+pp), 1n) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(1n, pp), pp),
    Nat.add(1n, Nat.add(pp, pp)),
    Nat.sub(Nat.mul(2n, 1n+pp), 1n),
    NatProof.NatPrf.add_assoc(1n, pp, pp),
    Equal.trans(Nat, Nat.add(1n, Nat.add(pp, pp)),
      Nat.sub(Nat.add(2n, Nat.add(pp, pp)), 1n),
      Nat.sub(Nat.mul(2n, 1n+pp), 1n),
      Equal.sym(Nat, Nat.sub(Nat.add(2n, Nat.add(pp, pp)), 1n),
        Nat.add(1n, Nat.add(pp, pp)), CL.sub_2p(pp)),
      Equal.sym(Nat, Nat.sub(Nat.mul(2n, 1n+pp), 1n),
        Nat.sub(Nat.add(2n, Nat.add(pp, pp)), 1n),
        Equal.cong(Nat, Nat, z => Nat.sub(z, 1n),
          Nat.mul(2n, 1n+pp), Nat.add(2n, Nat.add(pp, pp)),
          CL.mul2_succ(pp)))))


# The class minimum is at most the count once the walk is.
def CL.mx_small(+zs: +List<Nat>, +pp: Nat, +kp: Nat,
    +h: {Nat.is_le(CL.sm(zs, pp, kp, 0n), Nat.add(pp, 0n)) == True{} : Bool}) ->
  {Nat.is_le(CL.mx(zs, pp, kp), pp) == True{} : Bool}:
  match pp:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+tp:
      NatProof.Nat.is_le_eq_r(CL.sm(zs, 1n+tp, kp, 0n),
        Nat.add(1n+tp, 0n), 1n+tp, NatProof.NatPrf.add_zero(1n+tp), h)


# The table prefix of `p` entries and the small model value, together.
def CL.cv_go(-R: Type, +k: Nat, +hk: {Nat.is_le(2n, k) == True{} : Bool}, +p: Nat,
    +hpk: {Nat.is_le(p, k) == True{} : Bool},
    use: {CL.CountsB(CL.vals(k, p), 0n) == True{} : Bool} ->
         {CL.fmin(p, k, k) == Nat.sub(Nat.mul(2n, p), 1n) : Nat} -> R) -> R:
  match k:
    case 0n:
      Empty.absurd(R, Logic.Proof.false_ne_true(hk))
    case 1n+kp:
      match p:
        case 0n:
          use({==}, {==})
        case 1n+pp:
          CL.cv_go(R, 1n+kp, hk, pp,
            NatProof.Nat.is_le_trans(pp, 1n+pp, 1n+kp,
              NatProof.Nat.is_le_add_self_l(1n, pp), hpk),
            c => f =>
              +cnew : {CL.CountsB(CL.vals(1n+kp, 1n+pp), 0n) == True{} : Bool} =
                CL.countsB_app1(CL.vals(1n+kp, pp), CL.fmin(pp, 1n+kp, 1n+kp),
                  0n, c,
                  Equal.trans(Nat, CL.fmin(pp, 1n+kp, 1n+kp), CL.vt(pp),
                    CL.vt(Nat.add(0n, List.length(&2, Nat, CL.vals(1n+kp, pp)))),
                    Equal.trans(Nat, CL.fmin(pp, 1n+kp, 1n+kp),
                      Nat.sub(Nat.mul(2n, pp), 1n), CL.vt(pp), f, CL.odd_vt(pp)),
                    Equal.cong(Nat, Nat, z => CL.vt(z), pp,
                      Nat.add(0n, List.length(&2, Nat, CL.vals(1n+kp, pp))),
                      Equal.sym(Nat,
                        Nat.add(0n, List.length(&2, Nat, CL.vals(1n+kp, pp))), pp,
                        Equal.trans(Nat,
                          Nat.add(0n, List.length(&2, Nat, CL.vals(1n+kp, pp))),
                          List.length(&2, Nat, CL.vals(1n+kp, pp)), pp,
                          {==}, CL.len_vals(1n+kp, pp))))))
              +hlen : {Nat.is_le(Nat.add(Nat.add(0n, pp), 1n),
                         List.length(&2, Nat, CL.vals(1n+kp, 1n+pp)))
                       == True{} : Bool} =
                NatProof.Nat.is_le_eq_r(Nat.add(Nat.add(0n, pp), 1n),
                  Nat.add(pp, 1n), List.length(&2, Nat, CL.vals(1n+kp, 1n+pp)),
                  Equal.trans(Nat, Nat.add(pp, 1n), Nat.add(1n, pp),
                    List.length(&2, Nat, CL.vals(1n+kp, 1n+pp)),
                    NatProof.NatPrf.add_comm(pp, 1n),
                    Equal.sym(Nat,
                      List.length(&2, Nat, CL.vals(1n+kp, 1n+pp)),
                      Nat.add(1n, pp), CL.len_vals(1n+kp, 1n+pp))),
                  NatProof.Nat.is_le_refl(Nat.add(pp, 1n)))
              +hj : {Nat.is_le(Nat.add(pp, Nat.min(0n, 1n)), kp) == True{} : Bool} =
                NatProof.Nat.is_le_eq_l(kp, pp, Nat.add(pp, 0n),
                  Equal.sym(Nat, Nat.add(pp, 0n), pp, NatProof.NatPrf.add_zero(pp)),
                  NatProof.Nat.is_le_succ_inv(pp, kp, hpk))
              +hmx0 : {Nat.is_le(CL.sm(CL.vals(1n+kp, 1n+pp), pp, kp, 0n),
                         Nat.add(pp, 0n)) == True{} : Bool} =
                CL.sm_le_vt(pp, kp, 0n, CL.vals(1n+kp, 1n+pp), cnew, hlen, hj)
              +hmx : {Nat.is_le(CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp), pp) == True{}
                      : Bool} =
                CL.mx_small(CL.vals(1n+kp, 1n+pp), pp, kp, hmx0)
              +hbase2 : {Nat.is_le(Nat.add(1n+pp, Nat.min(
                            CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp),
                            CL.omx(CL.vals(1n+kp, 1n+pp), 1n+pp, 1n+kp))),
                          Nat.add(1n+pp, CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp)))
                         == True{} : Bool} =
                NatProof.Nat.is_le_add_l(Nat.min(
                    CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp),
                    CL.omx(CL.vals(1n+kp, 1n+pp), 1n+pp, 1n+kp)),
                  CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp), 1n+pp,
                  CL.min_le_l(CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp),
                    CL.omx(CL.vals(1n+kp, 1n+pp), 1n+pp, 1n+kp)))
              +hbase3 : {Nat.is_le(Nat.add(1n+pp,
                            CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp)),
                          Nat.add(1n+pp, pp)) == True{} : Bool} =
                NatProof.Nat.is_le_add_l(
                  CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp), pp, 1n+pp, hmx)
              +hbase4 : {Nat.is_le(Nat.add(1n+pp, pp),
                           Nat.sub(Nat.mul(2n, 1n+pp), 1n)) == True{} : Bool} =
                NatProof.Nat.is_le_eq_r(Nat.add(1n+pp, pp),
                  Nat.add(1n+pp, pp), Nat.sub(Nat.mul(2n, 1n+pp), 1n),
                  CL.add_pp(pp), NatProof.Nat.is_le_refl(Nat.add(1n+pp, pp)))
              +hbase : {Nat.is_le(CL.base(CL.vals(1n+kp, 1n+pp), 1n+pp, 1n+kp),
                          Nat.sub(Nat.mul(2n, 1n+pp), 1n)) == True{} : Bool} =
                NatProof.Nat.is_le_eq_l(Nat.sub(Nat.mul(2n, 1n+pp), 1n),
                  Nat.add(1n+pp, Nat.min(
                      CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp),
                      CL.omx(CL.vals(1n+kp, 1n+pp), 1n+pp, 1n+kp))),
                  CL.base(CL.vals(1n+kp, 1n+pp), 1n+pp, 1n+kp),
                  Equal.cong(Nat, Nat, z => Nat.add(1n, z),
                    Nat.add(pp, Nat.min(CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp),
                      CL.omx(CL.vals(1n+kp, 1n+pp), 1n+pp, 1n+kp))),
                    Nat.min(Nat.add(pp, CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp)),
                      Nat.add(pp, CL.omx(CL.vals(1n+kp, 1n+pp), 1n+pp, 1n+kp))),
                    CL.add_min(pp, CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp),
                      CL.omx(CL.vals(1n+kp, 1n+pp), 1n+pp, 1n+kp))),
                  NatProof.Nat.is_le_trans(
                    Nat.add(1n+pp, Nat.min(
                        CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp),
                        CL.omx(CL.vals(1n+kp, 1n+pp), 1n+pp, 1n+kp))),
                    Nat.add(1n+pp, CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp)),
                    Nat.sub(Nat.mul(2n, 1n+pp), 1n),
                    hbase2, NatProof.Nat.is_le_trans(
                      Nat.add(1n+pp, CL.mx(CL.vals(1n+kp, 1n+pp), pp, kp)),
                      Nat.add(1n+pp, pp),
                      Nat.sub(Nat.mul(2n, 1n+pp), 1n), hbase3, hbase4)))
              +hsub : {Nat.is_le(Nat.sub(Nat.mul(2n, 1n+pp), 1n),
                          Nat.sub(Nat.add(Nat.mul(2n, 1n+pp),
                            CL.asum(1n+kp, 1n+pp, 1n, Nat.add(1n+pp, 24n), 1n+kp)),
                            1n)) == True{} : Bool} =
                CL.sub_le_a(Nat.mul(2n, 1n+pp),
                  Nat.add(Nat.mul(2n, 1n+pp),
                    CL.asum(1n+kp, 1n+pp, 1n, Nat.add(1n+pp, 24n), 1n+kp)),
                  1n,
                  CB.CB.is_le_add_self_r(Nat.mul(2n, 1n+pp),
                    CL.asum(1n+kp, 1n+pp, 1n, Nat.add(1n+pp, 24n), 1n+kp)))
              +hix : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, 1n+pp),
                            CL.asum(1n+kp, 1n+pp, 1n, Nat.add(1n+pp, 24n), 1n+kp)),
                            1n),
                          CL.fmin(1n+pp, 1n+kp, 1n+kp)) == True{} : Bool} =
                CL.ixlb_M(1n+kp, 1n+pp, hk)
              +hlow : {Nat.is_le(Nat.sub(Nat.mul(2n, 1n+pp), 1n),
                           CL.fmin(1n+pp, 1n+kp, 1n+kp)) == True{} : Bool} =
                NatProof.Nat.is_le_trans(Nat.sub(Nat.mul(2n, 1n+pp), 1n),
                  Nat.sub(Nat.add(Nat.mul(2n, 1n+pp),
                    CL.asum(1n+kp, 1n+pp, 1n, Nat.add(1n+pp, 24n), 1n+kp)), 1n),
                  CL.fmin(1n+pp, 1n+kp, 1n+kp), hsub, hix)
              +hfmin : {Nat.is_le(CL.fmin(1n+pp, 1n+kp, 1n+kp),
                           Nat.sub(Nat.mul(2n, 1n+pp), 1n)) == True{} : Bool} =
                NatProof.Nat.is_le_trans(CL.fmin(1n+pp, 1n+kp, 1n+kp),
                  CL.base(CL.vals(1n+kp, 1n+pp), 1n+pp, 1n+kp),
                  Nat.sub(Nat.mul(2n, 1n+pp), 1n),
                  CL.min_le_l(CL.base(CL.vals(1n+kp, 1n+pp), 1n+pp, 1n+kp),
                    Nat.add(1n+pp, CL.base(CL.vals(1n+kp, 1n+pp), 1n+pp, 1n+kp))),
                  hbase)
              use(cnew, CoverList.Cover.is_le_antisym(CL.fmin(1n+pp, 1n+kp, 1n+kp),
                Nat.sub(Nat.mul(2n, 1n+pp), 1n), hfmin, hlow)))

# The table prefix below the root class count is counted.
def CL.counts_vals(+k: Nat, +p: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hpk: {Nat.is_le(p, k) == True{} : Bool}) ->
  {CL.CountsB(CL.vals(k, p), 0n) == True{} : Bool}:
  CL.cv_go({CL.CountsB(CL.vals(k, p), 0n) == True{} : Bool}, k, hk, p, hpk,
    c => f => c)

# The model value at `p` candidates and `p` classes is twice `p` less one.
def CL.fmin_small(+k: Nat, +p: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hpk: {Nat.is_le(p, k) == True{} : Bool}) ->
  {CL.fmin(p, k, k) == Nat.sub(Nat.mul(2n, p), 1n) : Nat}:
  CL.cv_go({CL.fmin(p, k, k) == Nat.sub(Nat.mul(2n, p), 1n) : Nat}, k, hk, p, hpk,
    c => f => f)

# One plus one plus `pp` is two plus `pp`.
def CL.one_succ(+pp: Nat) ->
  {Nat.add(1n, Nat.add(1n, pp)) == Nat.add(2n, pp) : Nat}:
  Equal.sym(Nat, Nat.add(2n, pp), Nat.add(1n, Nat.add(1n, pp)),
    Equal.sym(Nat, Nat.add(1n, Nat.add(1n, pp)), Nat.add(Nat.add(1n, 1n), pp),
      NatProof.NatPrf.add_assoc(1n, 1n, pp)))

# The class minimum at `p` candidates below `k` classes is at most `p-1`.
def CL.mx_lb(+k: Nat, +p: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hp1: {Nat.is_le(1n, p) == True{} : Bool},
    +hpk: {Nat.is_le(p, k) == True{} : Bool}) ->
  {Nat.is_le(CL.mx(CL.vals(k, p), Nat.sub(p, 1n), Nat.sub(k, 1n)),
             Nat.sub(p, 1n)) == True{} : Bool}:
  match p:
    case 0n:
      Empty.absurd(
        {Nat.is_le(CL.mx(CL.vals(k, 0n), Nat.sub(0n, 1n), Nat.sub(k, 1n)), Nat.sub(0n, 1n))
         == True{} : Bool}, Logic.Proof.false_ne_true(hp1))
    case 1n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+1n+pp:
      +hc : {CL.CountsB(CL.vals(k, 1n+1n+pp), 0n) == True{} : Bool} = CL.counts_vals(k, 1n+1n+pp, hk, hpk)
      +hh : {Nat.is_le(Nat.add(1n+pp, 1n), Nat.add(2n, pp)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(1n+pp, 1n), Nat.add(1n, Nat.add(pp, 1n)),
          Nat.add(2n, pp),
          Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(pp, 1n), Nat.add(1n, pp),
            NatProof.NatPrf.add_comm(pp, 1n)),
          NatProof.Nat.is_le_refl(Nat.add(1n+pp, 1n)))
      +hlen : {Nat.is_le(Nat.add(Nat.add(0n, 1n+pp), 1n), List.length(&2, Nat, CL.vals(k, 1n+1n+pp))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(1n+pp, 1n), Nat.add(2n, pp),
          List.length(&2, Nat, CL.vals(k, 1n+1n+pp)),
          Equal.sym(Nat, List.length(&2, Nat, CL.vals(k, 1n+1n+pp)), Nat.add(2n, pp),
            CL.len_vals(k, 1n+1n+pp)),
          hh)
      +hj : {Nat.is_le(Nat.add(1n+pp, Nat.min(0n, 1n)), Nat.sub(k, 1n)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(Nat.sub(k, 1n), 1n+pp, Nat.add(1n+pp, 0n),
          Equal.sym(Nat, Nat.add(1n+pp, 0n), 1n+pp, NatProof.NatPrf.add_zero(1n+pp)),
          CL.le_sub_of_add_le(1n, 1n+pp, k, hpk))
      +hsm : {Nat.is_le(CL.sm(CL.vals(k, 1n+1n+pp), 1n+pp, Nat.sub(k, 1n), 0n),
                 Nat.add(1n+pp, Nat.sub(0n, Nat.min(0n, 1n)))) == True{} : Bool} =
        CL.sm_le_vt(1n+pp, Nat.sub(k, 1n), 0n, CL.vals(k, 1n+1n+pp), hc, hlen, hj)
      NatProof.Nat.is_le_eq_r(CL.sm(CL.vals(k, 1n+1n+pp), 1n+pp, Nat.sub(k, 1n), 0n),
        Nat.add(1n+pp, 0n), 1n+pp,
        NatProof.NatPrf.add_zero(1n+pp), hsm)

# The table value is at most twice its index.
def CL.vt_le_2c(+c: Nat) ->
  {Nat.is_le(CL.vt(c), Nat.mul(2n, c)) == True{} : Bool}:
  match c:
    case 0n:
      NatProof.Nat.is_le_refl(0n)
    case 1n+cp:
      +h1 : {Nat.is_le(Nat.add(Nat.add(cp, cp), 1n), Nat.add(2n, Nat.add(cp, cp)))
             == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(Nat.add(2n, Nat.add(cp, cp)),
          Nat.add(1n, Nat.add(cp, cp)), Nat.add(Nat.add(cp, cp), 1n),
          Equal.sym(Nat, Nat.add(Nat.add(cp, cp), 1n),
            Nat.add(1n, Nat.add(cp, cp)), NatProof.NatPrf.add_comm(Nat.add(cp, cp), 1n)),
          NatProof.Nat.is_le_eq_r(Nat.add(1n, Nat.add(cp, cp)),
            Nat.add(1n, Nat.add(1n, Nat.add(cp, cp))),
            Nat.add(2n, Nat.add(cp, cp)),
            {==}, NatProof.Nat.is_le_add_l(Nat.add(cp, cp),
              Nat.add(1n, Nat.add(cp, cp)), 1n,
              NatProof.Nat.is_le_add_self_l(1n, Nat.add(cp, cp)))))
      +h2 : {Nat.is_le(Nat.add(Nat.add(cp, cp), 1n), Nat.mul(2n, 1n+cp))
             == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(Nat.add(cp, cp), 1n),
          Nat.add(2n, Nat.add(cp, cp)), Nat.mul(2n, 1n+cp),
          Equal.sym(Nat, Nat.mul(2n, 1n+cp), Nat.add(2n, Nat.add(cp, cp)),
            CL.mul2_succ(cp)), h1)
      NatProof.Nat.is_le_eq_l(Nat.mul(2n, 1n+cp),
        Nat.add(Nat.add(cp, cp), 1n), Nat.add(Nat.mul(2n, cp), 1n),
        Equal.cong(Nat, Nat, z => Nat.add(z, 1n), Nat.add(cp, cp), Nat.mul(2n, cp),
          Equal.sym(Nat, Nat.mul(2n, cp), Nat.add(cp, cp), CL.mul2(cp))),
        h2)

# If the class count is past `tp` but at most `1+tp`, it is `1+tp`.
def CL.sm_j_eq(+tp: Nat, +j: Nat,
    +hle: {Nat.is_le(j, tp) == False{} : Bool},
    +hj: {Nat.is_le(j, 1n+tp) == True{} : Bool}) ->
  {Nat.add(1n, tp) == j : Nat}:
  CoverList.Cover.is_le_antisym(1n+tp, j,
    NatProof.Nat.is_le_eq_l(j, Nat.add(tp, 1n), Nat.add(1n, tp),
      NatProof.NatPrf.add_comm(tp, 1n),
      CL.le_succ_of_lt(tp, j, CL.lt_of_le_false(j, tp, hle))),
    hj)

# `(a+b)+(a+b) = (a+a)+(b+b)`.
def CL.add4_swap(+a: Nat, +b: Nat) ->
  {Nat.add(Nat.add(a, b), Nat.add(a, b))
   == Nat.add(Nat.add(a, a), Nat.add(b, b)) : Nat}:
  Equal.trans(Nat,
    Nat.add(Nat.add(a, b), Nat.add(a, b)),
    Nat.add(a, Nat.add(b, Nat.add(a, b))),
    Nat.add(Nat.add(a, a), Nat.add(b, b)),
    NatProof.NatPrf.add_assoc(a, b, Nat.add(a, b)),
    Equal.trans(Nat,
      Nat.add(a, Nat.add(b, Nat.add(a, b))),
      Nat.add(a, Nat.add(Nat.add(b, a), b)),
      Nat.add(Nat.add(a, a), Nat.add(b, b)),
      Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(b, Nat.add(a, b)),
        Nat.add(Nat.add(b, a), b),
        Equal.sym(Nat, Nat.add(Nat.add(b, a), b), Nat.add(b, Nat.add(a, b)),
          NatProof.NatPrf.add_assoc(b, a, b))),
      Equal.trans(Nat,
        Nat.add(a, Nat.add(Nat.add(b, a), b)),
        Nat.add(a, Nat.add(Nat.add(a, b), b)),
        Nat.add(Nat.add(a, a), Nat.add(b, b)),
        Equal.cong(Nat, Nat, z => Nat.add(a, Nat.add(z, b)),
          Nat.add(b, a), Nat.add(a, b), NatProof.NatPrf.add_comm(b, a)),
        Equal.trans(Nat,
          Nat.add(a, Nat.add(Nat.add(a, b), b)),
          Nat.add(a, Nat.add(a, Nat.add(b, b))),
          Nat.add(Nat.add(a, a), Nat.add(b, b)),
          Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(Nat.add(a, b), b),
            Nat.add(a, Nat.add(b, b)), NatProof.NatPrf.add_assoc(a, b, b)),
          Equal.sym(Nat, Nat.add(Nat.add(a, a), Nat.add(b, b)),
            Nat.add(a, Nat.add(a, Nat.add(b, b))),
            NatProof.NatPrf.add_assoc(a, a, Nat.add(b, b)))))))

# `(x+2) - j = (x - j) + 2` while `j <= x`.
def CL.sub_add2_le(+x: Nat, +j: Nat,
    +h: {Nat.is_le(j, x) == True{} : Bool}) ->
  {Nat.sub(Nat.add(x, 2n), j) == Nat.add(Nat.sub(x, j), 2n) : Nat}:
  Equal.trans(Nat, Nat.sub(Nat.add(x, 2n), j), Nat.sub(Nat.add(2n, x), j),
    Nat.add(Nat.sub(x, j), 2n),
    Equal.cong(Nat, Nat, z => Nat.sub(z, j), Nat.add(x, 2n), Nat.add(2n, x),
      NatProof.NatPrf.add_comm(x, 2n)),
    Equal.trans(Nat, Nat.sub(Nat.add(2n, x), j), Nat.add(2n, Nat.sub(x, j)),
      Nat.add(Nat.sub(x, j), 2n),
      Equal.sym(Nat, Nat.add(2n, Nat.sub(x, j)), Nat.sub(Nat.add(2n, x), j),
        CL.add_sub_swap(x, j, 2n, h)),
      NatProof.NatPrf.add_comm(2n, Nat.sub(x, j))))

# `(x+2) - j <= 2` once `x < j`.
def CL.sub_add2_gt(+x: Nat, +j: Nat,
    +h: {Nat.is_le(j, x) == False{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(x, 2n), j), 2n) == True{} : Bool}:
  +hxj : {Nat.is_le(x, j) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(x, j, CL.lt_of_le_false(j, x, h))
  +hxj2 : {Nat.is_le(Nat.add(x, 2n), Nat.add(j, 2n)) == True{} : Bool} =
    NatProof.Nat.is_le_add_r(x, j, 2n, hxj)
  +h2 : {Nat.is_le(Nat.sub(Nat.add(x, 2n), j), Nat.sub(Nat.add(j, 2n), j))
          == True{} : Bool} =
    CL.sub_le_a(Nat.add(x, 2n), Nat.add(j, 2n), j, hxj2)
  NatProof.Nat.is_le_eq_r(Nat.sub(Nat.add(x, 2n), j), Nat.sub(Nat.add(j, 2n), j),
    2n, CL.sub_add_self(j, 2n), h2)

# `(x+2) - j <= (x - j) + 2`.
def CL.sub_add2(+x: Nat, +j: Nat, b: Bool,
    +eb: {b == Nat.is_le(j, x) : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.add(x, 2n), j), Nat.add(Nat.sub(x, j), 2n)) == True{}
   : Bool}:
  match b:
    case True{}:
      +h : {Nat.is_le(j, x) == True{} : Bool} = Equal.sym(Bool, True{}, Nat.is_le(j, x), eb)
      +e : {Nat.sub(Nat.add(x, 2n), j) == Nat.add(Nat.sub(x, j), 2n) : Nat} =
        CL.sub_add2_le(x, j, h)
      NatProof.Nat.is_le_eq_r(Nat.sub(Nat.add(x, 2n), j),
        Nat.sub(Nat.add(x, 2n), j), Nat.add(Nat.sub(x, j), 2n), e,
        NatProof.Nat.is_le_refl(Nat.sub(Nat.add(x, 2n), j)))
    case False{}:
      +h : {Nat.is_le(j, x) == False{} : Bool} = Equal.sym(Bool, False{}, Nat.is_le(j, x), eb)
      +hgt : {Nat.is_le(Nat.sub(Nat.add(x, 2n), j), 2n) == True{} : Bool} =
        CL.sub_add2_gt(x, j, h)
      +hxj : {Nat.is_le(x, j) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(x, j, CL.lt_of_le_false(j, x, h))
      +hz : {Nat.sub(x, j) == 0n : Nat} = CL.sub_zero(x, j, hxj)
      NatProof.Nat.is_le_eq_r(Nat.sub(Nat.add(x, 2n), j), 2n,
        Nat.add(Nat.sub(x, j), 2n),
        Equal.sym(Nat, Nat.add(Nat.sub(x, j), 2n), Nat.add(0n, 2n),
          Equal.cong(Nat, Nat, z => Nat.add(z, 2n), Nat.sub(x, j), 0n, hz)),
        hgt)

# The outside scan at `r` root classes is above `2M - r`: at every offset the
# index pays its own position and the class minimum of the rest pays the level
# sum, and the two truncated payments add up to the doubled count.
def CL.go_lb_M_r_s(+k: Nat, +M: Nat, +fuel: Nat, +p: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hp1: {Nat.is_le(1n, p) == True{} : Bool},
    +hpf: {Nat.is_le(Nat.add(p, fuel), M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {CL.go_lb(CL.vals(k, M), M, Nat.sub(r, 1n), fuel, p, Nat.sub(Nat.mul(2n, M), r))
   == True{} : Bool}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      +hpM : {Nat.is_lt(p, M) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(p, Nat.add(p, 1n), M,
          CB.CB.lt_add_one(p),
          NatProof.Nat.is_le_trans(Nat.add(p, 1n), Nat.add(p, 1n+f), M,
            NatProof.Nat.is_le_add_l(1n, 1n+f, p,
              CB.CB.is_le_add_self_r(1n, f)), hpf))
      +hle_pM : {Nat.is_le(p, M) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(p, M, hpM)
      +q : Nat = Nat.sub(M, p)
      +hM0 : {Nat.add(p, q) == M : Nat} =
        CT.CT.nat_add_sub_of_le(M, p, hle_pM)
      +hq1 : {Nat.is_le(1n, q) == True{} : Bool} =
        CL.le_sub_of_add_le(p, 1n, M, CL.le_succ_of_lt(p, M, hpM))
      +hqpred : {Nat.is_le(q, Nat.sub(M, 1n)) == True{} : Bool} =
        CL.sub_le_l(M, 1n, p, hp1)
      +hqM0 : {Nat.is_lt(q, Nat.add(1n, Nat.sub(M, 1n))) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(q, Nat.sub(M, 1n), hqpred)
      +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, p, M, hp1, hle_pM)
      +hqM : {Nat.is_lt(q, M) == True{} : Bool} =
        CB.CB.lt_eq_r(q, Nat.add(1n, Nat.sub(M, 1n)), M,
          CL.one_add_pred(M, hM1), hqM0)
      +hr1 : {Nat.is_le(1n, r) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr)
      +j : Nat = Nat.sub(r, 1n)
      +hjp : Nat = Nat.sub(r, 2n)
      +eJ : {Nat.add(1n, hjp) == j : Nat} = CL.add_one_sub_two(r, hr)
      +Ap : Nat = CL.A(k, p)
      +Bq : Nat = CL.asum(k, q, j, Nat.add(q, 24n), k)
      +X : Nat = Nat.add(Nat.mul(2n, p), Ap)
      +Y : Nat = Nat.add(Nat.mul(2n, q), Bq)
      +hi : {Nat.is_le(Nat.sub(X, 1n), CL.ix(p, CL.vals(k, M))) == True{} : Bool} =
        CL.tlbk_get(k, CL.vals(k, M), M, 0n, p, htab, hpM)
      +hn0 : {q == Nat.add(q, 0n) : Nat} =
        Equal.sym(Nat, Nat.add(q, 0n), q, NatProof.NatPrf.add_zero(q))
      +hF : {Nat.is_le(Nat.add(q, 24n), Nat.add(q, 24n)) == True{} : Bool} =
        NatProof.Nat.is_le_refl(Nat.add(q, 24n))
      +hsm0 : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, q),
                    CL.asum(k, q, Nat.add(1n, hjp), Nat.add(q, 24n), k)),
                    Nat.add(1n, hjp)),
                  CL.sm(CL.vals(k, M), q, Nat.add(1n, hjp), 0n)) == True{} : Bool} =
        CL.sm_lb(k, CL.vals(k, M), M, Nat.add(q, 24n), q, q, 0n, hjp, htab, hqM,
          hn0, hF, hk)
      +hsmA : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, q), Bq), j),
                  CL.sm(CL.vals(k, M), q, j, 0n)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(CL.sm(CL.vals(k, M), q, j, 0n),
          Nat.sub(Nat.add(Nat.mul(2n, q),
            CL.asum(k, q, Nat.add(1n, hjp), Nat.add(q, 24n), k)), Nat.add(1n, hjp)),
          Nat.sub(Nat.add(Nat.mul(2n, q), Bq), j),
          Equal.cong(Nat, Nat,
            z => Nat.sub(Nat.add(Nat.mul(2n, q), CL.asum(k, q, z, Nat.add(q, 24n), k)), z),
            Nat.add(1n, hjp), j, eJ),
          NatProof.Nat.is_le_eq_r(
            Nat.sub(Nat.add(Nat.mul(2n, q),
              CL.asum(k, q, Nat.add(1n, hjp), Nat.add(q, 24n), k)), Nat.add(1n, hjp)),
            CL.sm(CL.vals(k, M), q, Nat.add(1n, hjp), 0n),
            CL.sm(CL.vals(k, M), q, j, 0n),
            Equal.cong(Nat, Nat, z => CL.sm(CL.vals(k, M), q, z, 0n), Nat.add(1n, hjp), j, eJ),
            hsm0))
      +hmx : {Nat.is_le(Nat.sub(Y, j), CL.mx(CL.vals(k, M), q, j)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.sub(Y, j), CL.sm(CL.vals(k, M), q, j, 0n),
          CL.mx(CL.vals(k, M), q, j),
          Equal.sym(Nat, CL.mx(CL.vals(k, M), q, j), CL.sm(CL.vals(k, M), q, j, 0n),
            CL.mx_sm(CL.vals(k, M), q, j, hq1)),
          hsmA)
      +hh : {Nat.is_le(Nat.add(Nat.sub(X, 1n), Nat.sub(Y, j)),
                  Nat.add(CL.ix(p, CL.vals(k, M)), CL.mx(CL.vals(k, M), q, j)))
             == True{} : Bool} =
        CB.CB.is_le_add(Nat.sub(X, 1n), CL.ix(p, CL.vals(k, M)),
          Nat.sub(Y, j), CL.mx(CL.vals(k, M), q, j), hi, hmx)
      +hpair0 : {Nat.is_le(Nat.sub(Nat.add(X, Y), Nat.add(1n, j)),
                   Nat.add(Nat.sub(X, 1n), Nat.sub(Y, j))) == True{} : Bool} =
        CL.sub_pair(X, Y, j)
      +hrj : {Nat.is_le(Nat.add(1n, j), r) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(1n, j), Nat.add(1n, j), r,
          CL.one_add_pred(r, hr1), NatProof.Nat.is_le_refl(Nat.add(1n, j)))
      +hpair : {Nat.is_le(Nat.sub(Nat.add(X, Y), r),
                   Nat.add(Nat.sub(X, 1n), Nat.sub(Y, j))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.sub(Nat.add(X, Y), r),
          Nat.sub(Nat.add(X, Y), Nat.add(1n, j)),
          Nat.add(Nat.sub(X, 1n), Nat.sub(Y, j)),
          CL.sub_le_l(Nat.add(X, Y), Nat.add(1n, j), r, hrj), hpair0)
      +hterm : {Nat.is_le(Nat.sub(Nat.add(X, Y), r),
                    Nat.add(CL.ix(p, CL.vals(k, M)), CL.mx(CL.vals(k, M), q, j)))
                 == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.sub(Nat.add(X, Y), r),
          Nat.add(Nat.sub(X, 1n), Nat.sub(Y, j)),
          Nat.add(CL.ix(p, CL.vals(k, M)), CL.mx(CL.vals(k, M), q, j)), hpair, hh)
      +p2 : Nat = Nat.mul(2n, p)
      +q2 : Nat = Nat.mul(2n, q)
      +epq : {Nat.mul(2n, M) == Nat.add(p2, q2) : Nat} =
        Equal.trans(Nat, Nat.mul(2n, M), Nat.mul(2n, Nat.add(p, q)), Nat.add(p2, q2),
          Equal.cong(Nat, Nat, z => Nat.mul(2n, z), M, Nat.add(p, q),
            Equal.sym(Nat, Nat.add(p, q), M, hM0)),
          CB.CB.mul_add(2n, p, q))
      +eXY : {Nat.add(X, Y) == Nat.add(Nat.add(p2, q2), Nat.add(Ap, Bq)) : Nat} =
        CB.CB.add4(p2, Ap, q2, Bq)
      +hl : {Nat.is_le(Nat.add(p2, q2), Nat.add(X, Y)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(p2, q2),
          Nat.add(Nat.add(p2, q2), Nat.add(Ap, Bq)), Nat.add(X, Y),
          Equal.sym(Nat, Nat.add(X, Y), Nat.add(Nat.add(p2, q2), Nat.add(Ap, Bq)), eXY),
          CB.CB.is_le_add_self_r(Nat.add(p2, q2), Nat.add(Ap, Bq)))
      +h2M : {Nat.is_le(Nat.mul(2n, M), Nat.add(X, Y)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.mul(2n, M), Nat.add(p2, q2), Nat.add(X, Y),
          NatProof.Nat.is_le_eq_r(Nat.mul(2n, M), Nat.mul(2n, M), Nat.add(p2, q2), epq,
            NatProof.Nat.is_le_refl(Nat.mul(2n, M))),
          hl)
      +hx : {Nat.is_le(Nat.sub(Nat.mul(2n, M), r),
                  Nat.add(CL.ix(p, CL.vals(k, M)), CL.mx(CL.vals(k, M), q, j)))
            == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.sub(Nat.mul(2n, M), r), Nat.sub(Nat.add(X, Y), r),
          Nat.add(CL.ix(p, CL.vals(k, M)), CL.mx(CL.vals(k, M), q, j)),
          CL.sub_le_a(Nat.mul(2n, M), Nat.add(X, Y), r, h2M), hterm)
      +hpf2 : {Nat.is_le(Nat.add(Nat.add(p, 1n), f), M) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(M, Nat.add(p, 1n+f),
          Nat.add(Nat.add(p, 1n), f),
          Equal.sym(Nat, Nat.add(Nat.add(p, 1n), f), Nat.add(p, 1n+f),
            NatProof.NatPrf.add_assoc(p, 1n, f)), hpf)
      +hih : {CL.go_lb(CL.vals(k, M), M, j, f, Nat.add(p, 1n),
                 Nat.sub(Nat.mul(2n, M), r)) == True{} : Bool} =
        CL.go_lb_M_r_s(k, M, f, Nat.add(p, 1n), r, hk, hr,
          NatProof.Nat.is_le_add_self_l(p, 1n), hpf2, htab)
      Logic.Proof.and_intro(
        Nat.is_le(Nat.sub(Nat.mul(2n, M), r), Nat.add(CL.ix(p, CL.vals(k, M)),
          CL.mx(CL.vals(k, M), q, j))),
        CL.go_lb(CL.vals(k, M), M, j, f, Nat.add(p, 1n),
          Nat.sub(Nat.mul(2n, M), r)), hx, hih)

# Nested truncated subtraction is one subtraction of the sum.
def CL.sub_flatten(+b: Nat, +a: Nat, +c: Nat) ->
  {Nat.sub(Nat.sub(a, b), c) == Nat.sub(a, Nat.add(b, c)) : Nat}:
  match b:
    case 0n:
      Equal.cong(Nat, Nat, z => Nat.sub(z, c), Nat.sub(a, 0n), a, CL.sub_zero_r(a))
    case 1n+bp:
      +e1 : {Nat.sub(a, 1n+bp) == Nat.sub(Nat.sub(a, 1n), bp) : Nat} =
        CL.sub_one_add(a, bp)
      +ih : {Nat.sub(Nat.sub(Nat.sub(a, 1n), bp), c)
             == Nat.sub(Nat.sub(a, 1n), Nat.add(bp, c)) : Nat} =
        CL.sub_flatten(bp, Nat.sub(a, 1n), c)
      +e2 : {Nat.add(1n+bp, c) == Nat.add(1n, Nat.add(bp, c)) : Nat} =
        NatProof.NatPrf.add_assoc(1n, bp, c)
      +e3 : {Nat.sub(Nat.sub(a, 1n), Nat.add(bp, c))
             == Nat.sub(a, Nat.add(1n, Nat.add(bp, c))) : Nat} =
        Equal.sym(Nat, Nat.sub(a, Nat.add(1n, Nat.add(bp, c))),
          Nat.sub(Nat.sub(a, 1n), Nat.add(bp, c)), CL.sub_one_add(a, Nat.add(bp, c)))
      Equal.trans(Nat, Nat.sub(Nat.sub(a, 1n+bp), c),
        Nat.sub(Nat.sub(Nat.sub(a, 1n), bp), c),
        Nat.sub(a, Nat.add(1n+bp, c)),
        Equal.cong(Nat, Nat, z => Nat.sub(z, c), Nat.sub(a, 1n+bp),
          Nat.sub(Nat.sub(a, 1n), bp), e1),
        Equal.trans(Nat, Nat.sub(Nat.sub(Nat.sub(a, 1n), bp), c),
          Nat.sub(Nat.sub(a, 1n), Nat.add(bp, c)),
          Nat.sub(a, Nat.add(1n+bp, c)), ih,
          Equal.trans(Nat, Nat.sub(Nat.sub(a, 1n), Nat.add(bp, c)),
            Nat.sub(a, Nat.add(1n, Nat.add(bp, c))),
            Nat.sub(a, Nat.add(1n+bp, c)), e3,
            Equal.cong(Nat, Nat, z => Nat.sub(a, z),
              Nat.add(1n, Nat.add(bp, c)), Nat.add(1n+bp, c),
              Equal.sym(Nat, Nat.add(1n+bp, c), Nat.add(1n, Nat.add(bp, c)), e2)))))

# Two off both sides of a subtraction.
def CL.sub_add2_eq(+x: Nat, +y: Nat) ->
  {Nat.sub(Nat.add(x, 2n), Nat.add(y, 2n)) == Nat.sub(x, y) : Nat}:
  +h : {Nat.sub(Nat.add(2n, x), Nat.add(2n, y)) == Nat.sub(x, y) : Nat} =
    CL.sub_cancel_l(2n, x, y)
  Equal.trans(Nat, Nat.sub(Nat.add(x, 2n), Nat.add(y, 2n)),
    Nat.sub(Nat.add(2n, x), Nat.add(y, 2n)), Nat.sub(x, y),
    Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(y, 2n)),
      Nat.add(x, 2n), Nat.add(2n, x), NatProof.NatPrf.add_comm(x, 2n)),
    Equal.trans(Nat, Nat.sub(Nat.add(2n, x), Nat.add(y, 2n)),
      Nat.sub(Nat.add(2n, x), Nat.add(2n, y)), Nat.sub(x, y),
      Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(2n, x), z),
        Nat.add(y, 2n), Nat.add(2n, y), NatProof.NatPrf.add_comm(y, 2n)),
      h))

# `r + 1 = 2 + (r - 1)` above two.
def CL.add_r_one(+r: Nat,
    +hr: {Nat.is_le(2n, r) == True{} : Bool}) ->
  {Nat.add(r, 1n) == Nat.add(2n, Nat.sub(r, 1n)) : Nat}:
  +j : Nat = Nat.sub(r, 1n)
  +hr1 : {Nat.is_le(1n, r) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr)
  +h1 : {Nat.add(1n, j) == r : Nat} = CL.one_add_pred(r, hr1)
  Equal.trans(Nat, Nat.add(r, 1n), Nat.add(Nat.add(1n, j), 1n),
    Nat.add(2n, j),
    Equal.cong(Nat, Nat, z => Nat.add(z, 1n), r, Nat.add(1n, j),
      Equal.sym(Nat, Nat.add(1n, j), r, h1)),
    Equal.trans(Nat, Nat.add(Nat.add(1n, j), 1n), Nat.add(1n, Nat.add(j, 1n)),
      Nat.add(2n, j),
      NatProof.NatPrf.add_assoc(1n, j, 1n),
      Equal.trans(Nat, Nat.add(1n, Nat.add(j, 1n)), Nat.add(1n, Nat.add(1n, j)),
        Nat.add(2n, j),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(j, 1n),
          Nat.add(1n, j), NatProof.NatPrf.add_comm(j, 1n)),
        Equal.sym(Nat, Nat.add(2n, j), Nat.add(1n, Nat.add(1n, j)),
          NatProof.NatPrf.add_assoc(1n, 1n, j)))))

# The class minimum of the other candidates at `r-1` classes is at least
# `2M - 1 - r`.
def CL.mx_lb_r_s(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n),
             CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n))) == True{} : Bool}:
  +xs : +List<Nat> = CL.vals(k, M)
  +t : Nat = Nat.sub(M, 1n)
  +j : Nat = Nat.sub(r, 1n)
  +hjp : Nat = Nat.sub(r, 2n)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +ht1 : {Nat.is_le(1n, t) == True{} : Bool} = CL.one_le_pred(M, hM2)
  +hlt : {Nat.is_lt(t, M) == True{} : Bool} = CL.pred_lt(M, hM1)
  +hn : {t == Nat.add(t, 0n) : Nat} =
    Equal.sym(Nat, Nat.add(t, 0n), t, NatProof.NatPrf.add_zero(t))
  +hF : {Nat.is_le(Nat.add(t, 24n), Nat.add(t, 24n)) == True{} : Bool} =
    NatProof.Nat.is_le_refl(Nat.add(t, 24n))
  +eJ : {Nat.add(1n, hjp) == j : Nat} = CL.add_one_sub_two(r, hr)
  +hsm0 : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, t),
                CL.asum(k, t, Nat.add(1n, hjp), Nat.add(t, 24n), k)),
                Nat.add(1n, hjp)),
              CL.sm(xs, t, Nat.add(1n, hjp), 0n)) == True{} : Bool} =
    CL.sm_lb(k, xs, M, Nat.add(t, 24n), t, t, 0n, hjp, htab, hlt, hn, hF, hk)
  +hsmA : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, t),
                CL.asum(k, t, j, Nat.add(t, 24n), k)), j),
              CL.sm(xs, t, j, 0n)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(CL.sm(xs, t, j, 0n),
      Nat.sub(Nat.add(Nat.mul(2n, t),
        CL.asum(k, t, Nat.add(1n, hjp), Nat.add(t, 24n), k)), Nat.add(1n, hjp)),
      Nat.sub(Nat.add(Nat.mul(2n, t), CL.asum(k, t, j, Nat.add(t, 24n), k)), j),
      Equal.cong(Nat, Nat,
        z => Nat.sub(Nat.add(Nat.mul(2n, t), CL.asum(k, t, z, Nat.add(t, 24n), k)), z),
        Nat.add(1n, hjp), j, eJ),
      NatProof.Nat.is_le_eq_r(
        Nat.sub(Nat.add(Nat.mul(2n, t),
          CL.asum(k, t, Nat.add(1n, hjp), Nat.add(t, 24n), k)), Nat.add(1n, hjp)),
        CL.sm(xs, t, Nat.add(1n, hjp), 0n),
        CL.sm(xs, t, j, 0n),
        Equal.cong(Nat, Nat, z => CL.sm(xs, t, z, 0n), Nat.add(1n, hjp), j, eJ),
        hsm0))
  +hmx : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, t), CL.asum(k, t, j, Nat.add(t, 24n), k)), j),
              CL.mx(xs, t, j)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(
      Nat.sub(Nat.add(Nat.mul(2n, t), CL.asum(k, t, j, Nat.add(t, 24n), k)), j),
      CL.sm(xs, t, j, 0n), CL.mx(xs, t, j),
      Equal.sym(Nat, CL.mx(xs, t, j), CL.sm(xs, t, j, 0n), CL.mx_sm(xs, t, j, ht1)),
      hsmA)
  +hla : {Nat.is_le(Nat.sub(Nat.mul(2n, t), j),
              Nat.sub(Nat.add(Nat.mul(2n, t), CL.asum(k, t, j, Nat.add(t, 24n), k)), j))
          == True{} : Bool} =
    CL.sub_le_a(Nat.mul(2n, t),
      Nat.add(Nat.mul(2n, t), CL.asum(k, t, j, Nat.add(t, 24n), k)), j,
      CB.CB.is_le_add_self_r(Nat.mul(2n, t), CL.asum(k, t, j, Nat.add(t, 24n), k)))
  +e1 : {Nat.add(Nat.mul(2n, t), 2n) == Nat.mul(2n, M) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(2n, t), 2n), Nat.add(Nat.add(t, t), 2n),
      Nat.mul(2n, M),
      Equal.cong(Nat, Nat, z => Nat.add(z, 2n), Nat.mul(2n, t), Nat.add(t, t),
        CL.mul2(t)),
      Equal.trans(Nat, Nat.add(Nat.add(t, t), 2n), Nat.add(2n, Nat.add(t, t)),
        Nat.mul(2n, M),
        NatProof.NatPrf.add_comm(Nat.add(t, t), 2n),
        Equal.trans(Nat, Nat.add(2n, Nat.add(t, t)), Nat.mul(2n, 1n+t),
          Nat.mul(2n, M),
          Equal.sym(Nat, Nat.mul(2n, 1n+t), Nat.add(2n, Nat.add(t, t)),
            CL.mul2_succ(t)),
          Equal.cong(Nat, Nat, z => Nat.mul(2n, z), 1n+t, M,
            CL.one_add_pred(M, hM1)))))
  +e2 : {Nat.add(j, 2n) == Nat.add(r, 1n) : Nat} =
    Equal.trans(Nat, Nat.add(j, 2n), Nat.add(2n, j), Nat.add(r, 1n),
      NatProof.NatPrf.add_comm(j, 2n),
      Equal.sym(Nat, Nat.add(r, 1n), Nat.add(2n, j), CL.add_r_one(r, hr)))
  +hbr0 : {Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n)
           == Nat.sub(Nat.mul(2n, M), Nat.add(r, 1n)) : Nat} =
    CL.sub_flatten(r, Nat.mul(2n, M), 1n)
  +hbr1 : {Nat.sub(Nat.mul(2n, M), Nat.add(r, 1n))
           == Nat.sub(Nat.add(Nat.mul(2n, t), 2n), Nat.add(j, 2n)) : Nat} =
    Equal.trans(Nat, Nat.sub(Nat.mul(2n, M), Nat.add(r, 1n)),
      Nat.sub(Nat.add(Nat.mul(2n, t), 2n), Nat.add(r, 1n)),
      Nat.sub(Nat.add(Nat.mul(2n, t), 2n), Nat.add(j, 2n)),
      Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(r, 1n)),
        Nat.mul(2n, M), Nat.add(Nat.mul(2n, t), 2n), Equal.sym(Nat,
          Nat.add(Nat.mul(2n, t), 2n), Nat.mul(2n, M), e1)),
      Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Nat.mul(2n, t), 2n), z),
        Nat.add(r, 1n), Nat.add(j, 2n), Equal.sym(Nat, Nat.add(j, 2n),
          Nat.add(r, 1n), e2)))
  +hbr2 : {Nat.sub(Nat.mul(2n, M), Nat.add(r, 1n))
           == Nat.sub(Nat.mul(2n, t), j) : Nat} =
    Equal.trans(Nat, Nat.sub(Nat.mul(2n, M), Nat.add(r, 1n)),
      Nat.sub(Nat.add(Nat.mul(2n, t), 2n), Nat.add(j, 2n)),
      Nat.sub(Nat.mul(2n, t), j),
      hbr1,
      CL.sub_add2_eq(Nat.mul(2n, t), j))
  NatProof.Nat.is_le_eq_l(CL.mx(xs, t, j),
    Nat.sub(Nat.mul(2n, t), j),
    Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n),
    Equal.sym(Nat, Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n),
      Nat.sub(Nat.mul(2n, t), j),
      Equal.trans(Nat, Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n),
        Nat.sub(Nat.mul(2n, M), Nat.add(r, 1n)),
        Nat.sub(Nat.mul(2n, t), j), hbr0, hbr2)),
    NatProof.Nat.is_le_trans(Nat.sub(Nat.mul(2n, t), j),
      Nat.sub(Nat.add(Nat.mul(2n, t), CL.asum(k, t, j, Nat.add(t, 24n), k)), j),
      CL.mx(xs, t, j), hla, hmx))

# The outside branch at `r` classes is at least `2M - r`.
def CL.omx_lb_M_r_s(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.mul(2n, M), r), CL.omx(CL.vals(k, M), M, r))
   == True{} : Bool}:
  +xs : +List<Nat> = CL.vals(k, M)
  +hr1 : {Nat.is_le(1n, r) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr)
  +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
  +t : Nat = Nat.sub(M, 1n)
  +fuel2 : Nat = Nat.sub(M, 2n)
  +X : Nat = Nat.sub(Nat.mul(2n, M), r)
  +e1 : {CL.omx(xs, M, r) == CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n)
         : Nat} =
    CL.omx_succ(xs, M, r, hM1, hr1)
  +eT : {Nat.add(1n, fuel2) == t : Nat} = CL.add_one_sub_two(M, hM2)
  +eL : {Nat.add(1n, Nat.add(1n, fuel2)) == M : Nat} =
    Equal.trans(Nat, Nat.add(1n, Nat.add(1n, fuel2)), Nat.add(1n, t), M,
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(1n, fuel2), t, eT),
      CL.one_add_pred(M, hM1))
  +hpf : {Nat.is_le(Nat.add(1n, Nat.add(1n, fuel2)), M) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(1n, Nat.add(1n, fuel2)),
      Nat.add(1n, Nat.add(1n, fuel2)), M, eL,
      NatProof.Nat.is_le_refl(Nat.add(1n, Nat.add(1n, fuel2))))
  +hgo : {CL.go_lb(xs, M, Nat.sub(r, 1n), Nat.add(1n, fuel2), 1n, X)
          == True{} : Bool} =
    CL.go_lb_M_r_s(k, M, Nat.add(1n, fuel2), 1n, r, hk, hr,
      NatProof.Nat.is_le_refl(1n), hpf, htab)
  +hscan0 : {Nat.is_le(X, CL.omx_go(xs, M, Nat.sub(r, 1n),
                Nat.add(1n, fuel2), 1n)) == True{} : Bool} =
    CL.go_le(xs, M, Nat.sub(r, 1n), fuel2, 1n, X, hgo)
  +hscan1 : {Nat.is_le(X, CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n))
             == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(X, CL.omx_go(xs, M, Nat.sub(r, 1n),
        Nat.add(1n, fuel2), 1n), CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n),
      Equal.cong(Nat, Nat, z => CL.omx_go(xs, M, Nat.sub(r, 1n), z, 1n),
        Nat.add(1n, fuel2), t, eT), hscan0)
  NatProof.Nat.is_le_eq_r(X, CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n),
    CL.omx(xs, M, r), Equal.sym(Nat, CL.omx(xs, M, r),
      CL.omx_go(xs, M, Nat.sub(r, 1n), t, 1n), e1), hscan1)

# The minimum is symmetric.
def CL.min_comm(+a: Nat, +b: Nat) ->
  {Nat.min(a, b) == Nat.min(b, a) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(ap, bp), Nat.min(bp, ap),
        CL.min_comm(ap, bp))

# The minimum equals its second argument when that is the smaller one.
def CL.min_eq_r(+a: Nat, +b: Nat,
    +h: {Nat.is_le(b, a) == True{} : Bool}) ->
  {Nat.min(a, b) == b : Nat}:
  Equal.trans(Nat, Nat.min(a, b), Nat.min(b, a), b,
    CL.min_comm(a, b), CL.min_eq_l(b, a, h))

# Both branches of the node entry are above `2M - 1 - min(r,M)`.
def CL.min_lb_r_s(+k: Nat, +M: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, M), M, 0n) == True{} : Bool},
    b: Bool, +eb: {b == Nat.is_le(r, M) : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), Nat.min(r, M)),
     Nat.min(CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)),
       CL.omx(CL.vals(k, M), M, r))) == True{} : Bool}:
  match b:
    case True{}:
      +hrM : {Nat.is_le(r, M) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_le(r, M), eb)
      +hmin : {Nat.min(r, M) == r : Nat} = CL.min_eq_l(r, M, hrM)
      +hmx : {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n),
                  CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)))
                == True{} : Bool} =
        CL.mx_lb_r_s(k, M, r, hk, hr, hM2, htab)
      +homx : {Nat.is_le(Nat.sub(Nat.mul(2n, M), r),
                   CL.omx(CL.vals(k, M), M, r)) == True{} : Bool} =
        CL.omx_lb_M_r_s(k, M, r, hk, hr,
          NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk), hM2, htab)
      +hswap : {Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), r)
                == Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n) : Nat} =
        Equal.trans(Nat, Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), r),
          Nat.sub(Nat.mul(2n, M), Nat.add(1n, r)),
          Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n),
          CL.sub_flatten(1n, Nat.mul(2n, M), r),
          Equal.trans(Nat, Nat.sub(Nat.mul(2n, M), Nat.add(1n, r)),
            Nat.sub(Nat.mul(2n, M), Nat.add(r, 1n)),
            Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n),
            Equal.cong(Nat, Nat, z => Nat.sub(Nat.mul(2n, M), z),
              Nat.add(1n, r), Nat.add(r, 1n), NatProof.NatPrf.add_comm(1n, r)),
            Equal.sym(Nat, Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n),
              Nat.sub(Nat.mul(2n, M), Nat.add(r, 1n)),
              CL.sub_flatten(r, Nat.mul(2n, M), 1n))))
      +ha : {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), r),
                  CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)))
            == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(
          CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)),
          Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n),
          Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), r),
          Equal.sym(Nat, Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), r),
            Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n), hswap), hmx)
      +hb0 : {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n),
                   Nat.sub(Nat.mul(2n, M), r)) == True{} : Bool} =
        CL.sub_le_self(Nat.sub(Nat.mul(2n, M), r), 1n)
      +hb : {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), r),
                  CL.omx(CL.vals(k, M), M, r)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), r),
          Nat.sub(Nat.mul(2n, M), r), CL.omx(CL.vals(k, M), M, r),
          NatProof.Nat.is_le_eq_l(Nat.sub(Nat.mul(2n, M), r),
            Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n),
            Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), r),
            Equal.sym(Nat, Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), r),
              Nat.sub(Nat.sub(Nat.mul(2n, M), r), 1n), hswap), hb0),
          homx)
      NatProof.Nat.is_le_eq_l(
        Nat.min(CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)),
          CL.omx(CL.vals(k, M), M, r)),
        Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), r),
        Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), Nat.min(r, M)),
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), z),
          r, Nat.min(r, M), Equal.sym(Nat, Nat.min(r, M), r, hmin)),
        CL.min_ge(CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)),
          CL.omx(CL.vals(k, M), M, r),
          Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), r), ha, hb))
    case False{}:
      +hM1 : {Nat.is_le(1n, M) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, M, {==}, hM2)
      +erM : {Nat.is_le(r, M) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_le(r, M), eb)
      +hMle : {Nat.is_le(M, r) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(M, r, CL.lt_of_le_false(r, M, erM))
      +hmin : {Nat.min(r, M) == M : Nat} = CL.min_eq_r(r, M, hMle)
      +hj : {Nat.is_le(1n, Nat.sub(r, 1n)) == True{} : Bool} = CL.one_le_pred(r, hr)
      +hlt : {Nat.is_lt(Nat.sub(M, 1n), M) == True{} : Bool} = CL.pred_lt(M, hM1)
      +hlt0 : {Nat.is_lt(Nat.add(Nat.sub(M, 1n), 0n), M) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.sub(M, 1n), 0n), M),
          Nat.is_lt(Nat.sub(M, 1n), M), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, M),
            Nat.add(Nat.sub(M, 1n), 0n), Nat.sub(M, 1n),
            NatProof.NatPrf.add_zero(Nat.sub(M, 1n))),
          hlt)
      +hsm : {Nat.is_le(Nat.add(Nat.sub(M, 1n), 0n),
                  CL.sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n), 0n))
                == True{} : Bool} =
        CL.sm_ge_n(k, M, Nat.sub(M, 1n), Nat.sub(r, 1n), 0n, htab, hlt0, hj)
      +hmx : {Nat.is_le(Nat.sub(M, 1n),
                  CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)))
                == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.sub(M, 1n), CL.sm(CL.vals(k, M),
            Nat.sub(M, 1n), Nat.sub(r, 1n), 0n),
          CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)),
          Equal.sym(Nat, CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)),
            CL.sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n), 0n),
            CL.mx_sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n), CL.one_le_pred(M, hM2))),
          NatProof.Nat.is_le_eq_l(
            CL.sm(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n), 0n),
            Nat.add(Nat.sub(M, 1n), 0n), Nat.sub(M, 1n),
            NatProof.NatPrf.add_zero(Nat.sub(M, 1n)), hsm))
      +homx : {Nat.is_le(Nat.sub(M, 1n), CL.omx(CL.vals(k, M), M, r))
                == True{} : Bool} =
        CL.omx_lb_M_r(k, M, r, hk, hr,
          NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk), hM2, htab)
      +hfin : {Nat.is_le(Nat.sub(M, 1n),
                  Nat.min(CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)),
                    CL.omx(CL.vals(k, M), M, r))) == True{} : Bool} =
        CL.min_ge(CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)),
          CL.omx(CL.vals(k, M), M, r), Nat.sub(M, 1n), hmx, homx)
      +etarget : {Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), M) == Nat.sub(M, 1n) : Nat} =
        Equal.trans(Nat, Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), M),
          Nat.sub(Nat.mul(2n, M), Nat.add(1n, M)),
          Nat.sub(M, 1n),
          CL.sub_flatten(1n, Nat.mul(2n, M), M),
          Equal.trans(Nat, Nat.sub(Nat.mul(2n, M), Nat.add(1n, M)),
            Nat.sub(Nat.mul(2n, M), Nat.add(M, 1n)),
            Nat.sub(M, 1n),
            Equal.cong(Nat, Nat, z => Nat.sub(Nat.mul(2n, M), z),
              Nat.add(1n, M), Nat.add(M, 1n), NatProof.NatPrf.add_comm(1n, M)),
            Equal.trans(Nat, Nat.sub(Nat.mul(2n, M), Nat.add(M, 1n)),
              Nat.sub(Nat.add(M, M), Nat.add(M, 1n)),
              Nat.sub(M, 1n),
              Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.add(M, 1n)),
                Nat.mul(2n, M), Nat.add(M, M), CL.mul2(M)),
              CL.sub_cancel_l(M, M, 1n))))
      NatProof.Nat.is_le_eq_l(
        Nat.min(CL.mx(CL.vals(k, M), Nat.sub(M, 1n), Nat.sub(r, 1n)),
          CL.omx(CL.vals(k, M), M, r)),
        Nat.sub(M, 1n),
        Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), Nat.min(r, M)),
        Equal.sym(Nat,
          Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), Nat.min(r, M)),
          Nat.sub(M, 1n),
          Equal.trans(Nat,
            Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), Nat.min(r, M)),
            Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), M),
            Nat.sub(M, 1n),
            Equal.cong(Nat, Nat,
              z => Nat.sub(Nat.sub(Nat.mul(2n, M), 1n), z),
              Nat.min(r, M), M, hmin),
            etarget)),
        hfin)

# The node entry at `n` candidates and `k` classes is at least `2n-1` while
# `n <= k`.
def CL.base_small(+k: Nat, +n: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hnk: {Nat.is_le(n, k) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, n), n, 0n) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.mul(2n, n), 1n), CL.base(CL.vals(k, n), n, k))
   == True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {Nat.is_le(Nat.sub(Nat.mul(2n, n), 1n), CL.base(CL.vals(k, n), n, k))
         == True{} : Bool},
        Logic.Proof.false_ne_true(hk))
    case 1n:
      Empty.absurd(
        {Nat.is_le(Nat.sub(Nat.mul(2n, n), 1n), CL.base(CL.vals(k, n), n, k))
         == True{} : Bool},
        Logic.Proof.false_ne_true(hk))
    case 1n+1n+kq:
      match n:
        case 0n:
          {==}
        case 1n:
          {==}
        case 1n+1n+np:
          +hn1 : {Nat.is_le(1n, 1n+1n+np) == True{} : Bool} = {==}
          +hn2 : {Nat.is_le(2n, 1n+1n+np) == True{} : Bool} =
            CB.CB.is_le_add_self_r(2n, np)
          +hk1 : {Nat.is_le(1n, 1n+1n+kq) == True{} : Bool} = {==}
          +hj : {Nat.is_le(1n, Nat.sub(1n+1n+kq, 1n)) == True{} : Bool} =
            CL.one_le_pred(1n+1n+kq, hk)
          +hlt : {Nat.is_lt(Nat.sub(1n+1n+np, 1n), 1n+1n+np) == True{} : Bool} =
            CL.pred_lt(1n+1n+np, hn1)
          +hlt0 : {Nat.is_lt(Nat.add(Nat.sub(1n+1n+np, 1n), 0n), 1n+1n+np)
                   == True{} : Bool} =
            Equal.trans(Bool,
              Nat.is_lt(Nat.add(Nat.sub(1n+1n+np, 1n), 0n), 1n+1n+np),
              Nat.is_lt(Nat.sub(1n+1n+np, 1n), 1n+1n+np), True{},
              Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+1n+np),
                Nat.add(Nat.sub(1n+1n+np, 1n), 0n), Nat.sub(1n+1n+np, 1n),
                NatProof.NatPrf.add_zero(Nat.sub(1n+1n+np, 1n))),
              hlt)
          +hsm : {Nat.is_le(Nat.add(Nat.sub(1n+1n+np, 1n), 0n),
                      CL.sm(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                        Nat.sub(1n+1n+kq, 1n), 0n)) == True{} : Bool} =
            CL.sm_ge_n(1n+1n+kq, 1n+1n+np, Nat.sub(1n+1n+np, 1n),
              Nat.sub(1n+1n+kq, 1n), 0n, htab, hlt0, hj)
          +hmx0 : {Nat.is_le(Nat.sub(1n+1n+np, 1n),
                      CL.sm(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                        Nat.sub(1n+1n+kq, 1n), 0n)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(
              CL.sm(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                Nat.sub(1n+1n+kq, 1n), 0n),
              Nat.add(Nat.sub(1n+1n+np, 1n), 0n), Nat.sub(1n+1n+np, 1n),
              NatProof.NatPrf.add_zero(Nat.sub(1n+1n+np, 1n)), hsm)
          +hmx : {Nat.is_le(Nat.sub(1n+1n+np, 1n),
                      CL.mx(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                        Nat.sub(1n+1n+kq, 1n))) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(Nat.sub(1n+1n+np, 1n),
              CL.sm(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                Nat.sub(1n+1n+kq, 1n), 0n),
              CL.mx(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                Nat.sub(1n+1n+kq, 1n)),
              Equal.sym(Nat,
                CL.mx(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                  Nat.sub(1n+1n+kq, 1n)),
                CL.sm(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                  Nat.sub(1n+1n+kq, 1n), 0n),
                CL.mx_sm(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                  Nat.sub(1n+1n+kq, 1n), CL.one_le_pred(1n+1n+np, hn2))),
              hmx0)
          +homx : {Nat.is_le(Nat.sub(1n+1n+np, 1n),
                      CL.omx(CL.vals(1n+1n+kq, 1n+1n+np), 1n+1n+np, 1n+1n+kq))
                    == True{} : Bool} =
            CL.omx_lb_M_r(1n+1n+kq, 1n+1n+np, 1n+1n+kq, hk, hk, hk1, hn2, htab)
          +hmin : {Nat.is_le(Nat.sub(1n+1n+np, 1n),
                      Nat.min(CL.mx(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                          Nat.sub(1n+1n+kq, 1n)),
                        CL.omx(CL.vals(1n+1n+kq, 1n+1n+np), 1n+1n+np,
                          1n+1n+kq))) == True{} : Bool} =
            CL.min_ge(CL.mx(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                Nat.sub(1n+1n+kq, 1n)),
              CL.omx(CL.vals(1n+1n+kq, 1n+1n+np), 1n+1n+np, 1n+1n+kq),
              Nat.sub(1n+1n+np, 1n), hmx, homx)
          +ha : {Nat.is_le(Nat.add(1n+1n+np, Nat.sub(1n+1n+np, 1n)),
                      Nat.add(1n+1n+np,
                        Nat.min(CL.mx(CL.vals(1n+1n+kq, 1n+1n+np),
                            Nat.sub(1n+1n+np, 1n), Nat.sub(1n+1n+kq, 1n)),
                          CL.omx(CL.vals(1n+1n+kq, 1n+1n+np), 1n+1n+np,
                            1n+1n+kq)))) == True{} : Bool} =
            NatProof.Nat.is_le_add_l(Nat.sub(1n+1n+np, 1n),
              Nat.min(CL.mx(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                  Nat.sub(1n+1n+kq, 1n)),
                CL.omx(CL.vals(1n+1n+kq, 1n+1n+np), 1n+1n+np, 1n+1n+kq)),
              1n+1n+np, hmin)
          +en : {Nat.add(1n+1n+np, Nat.sub(1n+1n+np, 1n))
                 == Nat.sub(Nat.mul(2n, 1n+1n+np), 1n) : Nat} =
            Equal.trans(Nat, Nat.add(1n+1n+np, Nat.sub(1n+1n+np, 1n)),
              Nat.add(1n+1n+np, 1n+np),
              Nat.sub(Nat.mul(2n, 1n+1n+np), 1n),
              Equal.cong(Nat, Nat, z => Nat.add(1n+1n+np, z),
                Nat.sub(1n+1n+np, 1n), 1n+np, CL.sub_one(1n+np)),
              CL.add_pp(1n+np))
          NatProof.Nat.is_le_eq_r(
            Nat.sub(Nat.mul(2n, 1n+1n+np), 1n),
            Nat.add(1n+1n+np,
              Nat.min(CL.mx(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                  Nat.sub(1n+1n+kq, 1n)),
                CL.omx(CL.vals(1n+1n+kq, 1n+1n+np), 1n+1n+np, 1n+1n+kq))),
            CL.base(CL.vals(1n+1n+kq, 1n+1n+np), 1n+1n+np, 1n+1n+kq),
            CL.add_min(1n+1n+np,
              CL.mx(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                Nat.sub(1n+1n+kq, 1n)),
              CL.omx(CL.vals(1n+1n+kq, 1n+1n+np), 1n+1n+np, 1n+1n+kq)),
            NatProof.Nat.is_le_eq_l(
              Nat.add(1n+1n+np,
                Nat.min(CL.mx(CL.vals(1n+1n+kq, 1n+1n+np), Nat.sub(1n+1n+np, 1n),
                    Nat.sub(1n+1n+kq, 1n)),
                  CL.omx(CL.vals(1n+1n+kq, 1n+1n+np), 1n+1n+np, 1n+1n+kq))),
              Nat.add(1n+1n+np, Nat.sub(1n+1n+np, 1n)),
              Nat.sub(Nat.mul(2n, 1n+1n+np), 1n), en, ha))

# `(3n - 1) - m = n + ((2n - 1) - m)` while `m <= 2n - 1`.
def CL.three_split(+n: Nat, +m: Nat,
    +hn1: {Nat.is_le(1n, n) == True{} : Bool},
    +hm: {Nat.is_le(m, Nat.sub(Nat.mul(2n, n), 1n)) == True{} : Bool}) ->
  {Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), m)
   == Nat.add(n, Nat.sub(Nat.sub(Nat.mul(2n, n), 1n), m)) : Nat}:
  +m2 : Nat = Nat.sub(Nat.mul(2n, n), 1n)
  +e3 : {Nat.mul(3n, n) == Nat.add(n, Nat.mul(2n, n)) : Nat} =
    Equal.trans(Nat, Nat.mul(3n, n), Nat.mul(n, 3n), Nat.add(n, Nat.mul(2n, n)),
      CB.CB.mul_comm(3n, n),
      Equal.trans(Nat, Nat.mul(n, 3n), Nat.add(n, Nat.add(n, n)),
        Nat.add(n, Nat.mul(2n, n)),
        CL.mul3(n),
        Equal.cong(Nat, Nat, z => Nat.add(n, z), Nat.add(n, n), Nat.mul(2n, n),
          Equal.sym(Nat, Nat.mul(2n, n), Nat.add(n, n), CL.mul2(n)))))
  +h2n : {Nat.is_le(1n, Nat.mul(2n, n)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, n, Nat.mul(2n, n), hn1,
      NatProof.Nat.is_le_eq_r(n, Nat.add(n, n), Nat.mul(2n, n),
        Equal.sym(Nat, Nat.mul(2n, n), Nat.add(n, n), CL.mul2(n)),
        NatProof.Nat.is_le_add_self_l(n, n)))
  +h1 : {Nat.sub(Nat.mul(3n, n), 1n) == Nat.add(n, m2) : Nat} =
    Equal.trans(Nat, Nat.sub(Nat.mul(3n, n), 1n),
      Nat.sub(Nat.add(n, Nat.mul(2n, n)), 1n),
      Nat.add(n, Nat.sub(Nat.mul(2n, n), 1n)),
      Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Nat.mul(3n, n),
        Nat.add(n, Nat.mul(2n, n)), e3),
      CL.sub_add_one_r(n, Nat.mul(2n, n), h2n))
  Equal.trans(Nat, Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), m),
    Nat.sub(Nat.add(n, m2), m),
    Nat.add(n, Nat.sub(m2, m)),
    Equal.cong(Nat, Nat, z => Nat.sub(z, m), Nat.sub(Nat.mul(3n, n), 1n),
      Nat.add(n, m2), h1),
    Equal.sym(Nat, Nat.add(n, Nat.sub(m2, m)), Nat.sub(Nat.add(n, m2), m),
      CL.add_sub_swap(m2, m, n, hm)))

# `3n - 1 = n + (2n - 1)`.
def CL.sub_3n_one(+n: Nat,
    +hn1: {Nat.is_le(1n, n) == True{} : Bool}) ->
  {Nat.sub(Nat.mul(3n, n), 1n) == Nat.add(n, Nat.sub(Nat.mul(2n, n), 1n)) : Nat}:
  +e3 : {Nat.mul(3n, n) == Nat.add(n, Nat.mul(2n, n)) : Nat} =
    Equal.trans(Nat, Nat.mul(3n, n), Nat.mul(n, 3n), Nat.add(n, Nat.mul(2n, n)),
      CB.CB.mul_comm(3n, n),
      Equal.trans(Nat, Nat.mul(n, 3n), Nat.add(n, Nat.add(n, n)),
        Nat.add(n, Nat.mul(2n, n)),
        CL.mul3(n),
        Equal.cong(Nat, Nat, z => Nat.add(n, z), Nat.add(n, n), Nat.mul(2n, n),
          Equal.sym(Nat, Nat.mul(2n, n), Nat.add(n, n), CL.mul2(n)))))
  +h2n : {Nat.is_le(1n, Nat.mul(2n, n)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, n, Nat.mul(2n, n), hn1,
      NatProof.Nat.is_le_eq_r(n, Nat.add(n, n), Nat.mul(2n, n),
        Equal.sym(Nat, Nat.mul(2n, n), Nat.add(n, n), CL.mul2(n)),
        NatProof.Nat.is_le_add_self_l(n, n)))
  Equal.trans(Nat, Nat.sub(Nat.mul(3n, n), 1n),
    Nat.sub(Nat.add(n, Nat.mul(2n, n)), 1n),
    Nat.add(n, Nat.sub(Nat.mul(2n, n), 1n)),
    Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Nat.mul(3n, n),
      Nat.add(n, Nat.mul(2n, n)), e3),
    CL.sub_add_one_r(n, Nat.mul(2n, n), h2n))

# The node entry with a root class count is the minimum of the two guess
# branches.
def CL.base_eq_min(+k: Nat, +n: Nat, +r: Nat,
    +hr: {Nat.is_le(1n, r) == True{} : Bool}) ->
  {CL.base(CL.vals(k, n), n, r)
   == Nat.min(Nat.add(n, CL.mx(CL.vals(k, n), Nat.sub(n, 1n), Nat.sub(r, 1n))),
              Nat.add(n, CL.omx(CL.vals(k, n), n, r))) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      match r:
        case 0n:
          Empty.absurd(
            {CL.base(CL.vals(k, 1n+np), 1n+np, 0n)
             == Nat.min(Nat.add(1n+np,
                  CL.mx(CL.vals(k, 1n+np), Nat.sub(1n+np, 1n), Nat.sub(0n, 1n))),
                Nat.add(1n+np, CL.omx(CL.vals(k, 1n+np), 1n+np, 0n))) : Nat},
            Logic.Proof.false_ne_true(hr))
        case 1n+rp:
          +em : {CL.mx(CL.vals(k, 1n+np), Nat.sub(1n+np, 1n), Nat.sub(1n+rp, 1n))
                 == CL.mx(CL.vals(k, 1n+np), np, rp) : Nat} =
            Equal.trans(Nat,
              CL.mx(CL.vals(k, 1n+np), Nat.sub(1n+np, 1n), Nat.sub(1n+rp, 1n)),
              CL.mx(CL.vals(k, 1n+np), np, Nat.sub(1n+rp, 1n)),
              CL.mx(CL.vals(k, 1n+np), np, rp),
              Equal.cong(Nat, Nat,
                z => CL.mx(CL.vals(k, 1n+np), z, Nat.sub(1n+rp, 1n)),
                Nat.sub(1n+np, 1n), np, CL.sub_zero_r(np)),
              Equal.cong(Nat, Nat, z => CL.mx(CL.vals(k, 1n+np), np, z),
                Nat.sub(1n+rp, 1n), rp, CL.sub_zero_r(rp)))
          Equal.cong(Nat, Nat,
            z => Nat.min(Nat.add(1n+np, z),
              Nat.add(1n+np, CL.omx(CL.vals(k, 1n+np), 1n+np, 1n+rp))),
            CL.mx(CL.vals(k, 1n+np), np, rp),
            CL.mx(CL.vals(k, 1n+np), Nat.sub(1n+np, 1n), Nat.sub(1n+rp, 1n)),
            Equal.sym(Nat,
              CL.mx(CL.vals(k, 1n+np), Nat.sub(1n+np, 1n), Nat.sub(1n+rp, 1n)),
              CL.mx(CL.vals(k, 1n+np), np, rp), em))

# `3n - 1 - min(r,n)` is below the model value.
def CL.tight_le_fmin(+k: Nat, +n: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hn3: {Nat.is_le(3n, n) == True{} : Bool},
    +hnk: {Nat.is_le(n, k) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, n), n, 0n) == True{} : Bool},
    brm: Bool, +ebrm: {brm == Nat.is_le(r, n) : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), Nat.min(r, n)),
     CL.fmin(n, r, k)) == True{} : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(3n, 0n), 1n), Nat.min(r, 0n)),
           CL.fmin(0n, r, k)) == True{} : Bool},
        Logic.Proof.false_ne_true(hn3))
    case 1n:
      Empty.absurd(
        {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(3n, 1n), 1n), Nat.min(r, 1n)),
           CL.fmin(1n, r, k)) == True{} : Bool},
        Logic.Proof.false_ne_true(hn3))
    case 1n+1n:
      Empty.absurd(
        {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(3n, 1n+1n), 1n), Nat.min(r, 1n+1n)),
           CL.fmin(1n+1n, r, k)) == True{} : Bool},
        Logic.Proof.false_ne_true(hn3))
    case 1n+1n+1n+np:
      +hn1 : {Nat.is_le(1n, n) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 3n, n, {==}, hn3)
      +hn2 : {Nat.is_le(2n, n) == True{} : Bool} =
        NatProof.Nat.is_le_trans(2n, 3n, n, {==}, hn3)
      +m : Nat = Nat.min(r, n)
      +hmn : {Nat.is_le(m, n) == True{} : Bool} = CL.min_le_r(r, n)
      +hnlin : {Nat.is_le(n, Nat.sub(Nat.mul(2n, n), 1n)) == True{} : Bool} =
        CL.le_sub_of_add_le(1n, n, Nat.mul(2n, n),
          NatProof.Nat.is_le_eq_r(Nat.add(1n, n), Nat.add(n, n), Nat.mul(2n, n),
            Equal.sym(Nat, Nat.mul(2n, n), Nat.add(n, n), CL.mul2(n)),
            NatProof.Nat.is_le_add_r(1n, n, n, hn1)))
      +hm2 : {Nat.is_le(m, Nat.sub(Nat.mul(2n, n), 1n)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(m, n, Nat.sub(Nat.mul(2n, n), 1n), hmn, hnlin)
      +hbr : {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(2n, n), 1n), m),
                 Nat.min(CL.mx(CL.vals(k, n), Nat.sub(n, 1n), Nat.sub(r, 1n)),
                   CL.omx(CL.vals(k, n), n, r))) == True{} : Bool} =
        CL.min_lb_r_s(k, n, r, hk, hr, hn2, htab, brm, ebrm)
      +ha0 : {Nat.is_le(Nat.add(n, Nat.sub(Nat.sub(Nat.mul(2n, n), 1n), m)),
                   Nat.add(n, Nat.min(CL.mx(CL.vals(k, n), Nat.sub(n, 1n), Nat.sub(r, 1n)),
                     CL.omx(CL.vals(k, n), n, r)))) == True{} : Bool} =
        NatProof.Nat.is_le_add_l(Nat.sub(Nat.sub(Nat.mul(2n, n), 1n), m),
          Nat.min(CL.mx(CL.vals(k, n), Nat.sub(n, 1n), Nat.sub(r, 1n)),
            CL.omx(CL.vals(k, n), n, r)), n, hbr)
      +e : {Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), m)
            == Nat.add(n, Nat.sub(Nat.sub(Nat.mul(2n, n), 1n), m)) : Nat} =
        CL.three_split(n, m, hn1, hm2)
      +ha : {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), m),
                  Nat.add(n, Nat.min(CL.mx(CL.vals(k, n), Nat.sub(n, 1n), Nat.sub(r, 1n)),
                    CL.omx(CL.vals(k, n), n, r)))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(
          Nat.add(n, Nat.min(CL.mx(CL.vals(k, n), Nat.sub(n, 1n), Nat.sub(r, 1n)),
            CL.omx(CL.vals(k, n), n, r))),
          Nat.add(n, Nat.sub(Nat.sub(Nat.mul(2n, n), 1n), m)),
          Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), m), Equal.sym(Nat,
            Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), m),
            Nat.add(n, Nat.sub(Nat.sub(Nat.mul(2n, n), 1n), m)), e),
          ha0)
      +hb : {Nat.is_le(Nat.sub(Nat.mul(2n, n), 1n), CL.base(CL.vals(k, n), n, k))
             == True{} : Bool} =
        CL.base_small(k, n, hk, hnk, htab)
      +hbk1 : {Nat.is_le(Nat.add(n, Nat.sub(Nat.mul(2n, n), 1n)),
                    Nat.add(n, CL.base(CL.vals(k, n), n, k))) == True{} : Bool} =
        NatProof.Nat.is_le_add_l(Nat.sub(Nat.mul(2n, n), 1n),
          CL.base(CL.vals(k, n), n, k), n, hb)
      +h3 : {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), m),
                  Nat.sub(Nat.mul(3n, n), 1n)) == True{} : Bool} =
        CL.sub_le_self(Nat.sub(Nat.mul(3n, n), 1n), m)
      +e0 : {Nat.sub(Nat.mul(3n, n), 1n)
              == Nat.add(n, Nat.sub(Nat.mul(2n, n), 1n)) : Nat} =
        CL.sub_3n_one(n, hn1)
      +hbk2 : {Nat.is_le(Nat.sub(Nat.mul(3n, n), 1n),
                    Nat.add(n, CL.base(CL.vals(k, n), n, k))) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(Nat.add(n, CL.base(CL.vals(k, n), n, k)),
          Nat.add(n, Nat.sub(Nat.mul(2n, n), 1n)),
          Nat.sub(Nat.mul(3n, n), 1n), Equal.sym(Nat,
            Nat.sub(Nat.mul(3n, n), 1n),
            Nat.add(n, Nat.sub(Nat.mul(2n, n), 1n)), e0),
          hbk1)
      +hbk : {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), m),
                  Nat.add(n, CL.base(CL.vals(k, n), n, k))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), m),
          Nat.sub(Nat.mul(3n, n), 1n),
          Nat.add(n, CL.base(CL.vals(k, n), n, k)), h3, hbk2)
      +hr1 : {Nat.is_le(1n, r) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr)
      +heq : {Nat.min(Nat.add(n, CL.mx(CL.vals(k, n), Nat.sub(n, 1n), Nat.sub(r, 1n))),
                 Nat.add(n, CL.omx(CL.vals(k, n), n, r))) == CL.base(CL.vals(k, n), n, r) : Nat} =
        Equal.sym(Nat, CL.base(CL.vals(k, n), n, r),
          Nat.min(Nat.add(n, CL.mx(CL.vals(k, n), Nat.sub(n, 1n), Nat.sub(r, 1n))),
            Nat.add(n, CL.omx(CL.vals(k, n), n, r))),
          CL.base_eq_min(k, n, r, hr1))
      +hbase_r : {Nat.is_le(Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), m),
                      CL.base(CL.vals(k, n), n, r)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(
          Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), m),
          Nat.min(Nat.add(n, CL.mx(CL.vals(k, n), Nat.sub(n, 1n), Nat.sub(r, 1n))),
            Nat.add(n, CL.omx(CL.vals(k, n), n, r))),
          CL.base(CL.vals(k, n), n, r), heq,
          NatProof.Nat.is_le_eq_r(
            Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), m),
            Nat.add(n, Nat.min(CL.mx(CL.vals(k, n), Nat.sub(n, 1n), Nat.sub(r, 1n)),
              CL.omx(CL.vals(k, n), n, r))),
            Nat.min(Nat.add(n, CL.mx(CL.vals(k, n), Nat.sub(n, 1n), Nat.sub(r, 1n))),
              Nat.add(n, CL.omx(CL.vals(k, n), n, r))),
            CL.add_min(n, CL.mx(CL.vals(k, n), Nat.sub(n, 1n), Nat.sub(r, 1n)),
              CL.omx(CL.vals(k, n), n, r)),
            ha))
      CL.min_ge(CL.base(CL.vals(k, n), n, r),
        Nat.add(n, CL.base(CL.vals(k, n), n, k)),
        Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), m), hbase_r, hbk)

# The bucket value is at most its tight component.
def CL.bucket_le_tight(+n: Nat, +r: Nat, +k: Nat) ->
  {Nat.is_le(B.bucket_capacity_bound(n, r, k), B.tight_capacity_bound(n, r, k))
   == True{} : Bool}:
  CT.CT.nat_min_le_l(B.tight_capacity_bound(n, r, k), B.phase2_capacity_bound(n, r, k))

# `(1 + x) - y = 1 + (x - y)` for `y <= x`.
def CL.sub_one_le_eq(+x: Nat, +y: Nat,
    +h: {Nat.is_le(y, x) == True{} : Bool}) ->
  {Nat.sub(Nat.add(1n, x), y) == Nat.add(1n, Nat.sub(x, y)) : Nat}:
  match x y:
    case 0n 0n:
      {==}
    case 1n+xp 0n:
      {==}
    case 0n 1n+yp:
      Empty.absurd(
        {Nat.sub(Nat.add(1n, 0n), 1n+yp)
         == Nat.add(1n, Nat.sub(0n, 1n+yp)) : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+xp 1n+yp:
      CL.sub_one_le_eq(xp, yp, h)

# `a - (a - b) = min(a, b)`.
def CL.bnat_min_eq(+a: Nat, +b: Nat) ->
  {B.nat_min(a, b) == Nat.min(a, b) : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      CL.sub_zero(ap, ap, NatProof.Nat.is_le_refl(ap))
    case 1n+ap 1n+bp:
      +ih : {Nat.sub(ap, Nat.sub(ap, bp)) == Nat.min(ap, bp) : Nat} =
        CL.bnat_min_eq(ap, bp)
      +h : {Nat.is_le(Nat.sub(ap, bp), ap) == True{} : Bool} =
        CL.sub_le_self(ap, bp)
      +e1 : {Nat.sub(1n+ap, Nat.sub(ap, bp))
             == Nat.add(1n, Nat.sub(ap, Nat.sub(ap, bp))) : Nat} =
        CL.sub_one_le_eq(ap, Nat.sub(ap, bp), h)
      +e2 : {Nat.add(1n, Nat.sub(ap, Nat.sub(ap, bp)))
             == Nat.add(1n, Nat.min(ap, bp)) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(1n, z),
          Nat.sub(ap, Nat.sub(ap, bp)), Nat.min(ap, bp), ih)
      Equal.trans(Nat, Nat.sub(1n+ap, Nat.sub(ap, bp)),
        Nat.add(1n, Nat.sub(ap, Nat.sub(ap, bp))),
        Nat.add(1n, Nat.min(ap, bp)), e1, e2)

# The tight capacity value unfolds below the class count.
def CL.tight_unfold(+k: Nat, +n: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hnk: {Nat.is_le(n, k) == True{} : Bool}) ->
  {B.tight_capacity_bound(n, r, k)
   == Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), Nat.min(r, n)) : Nat}:
  match k:
    case 0n:
      Empty.absurd(
        {B.tight_capacity_bound(n, r, 0n)
         == Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), Nat.min(r, n)) : Nat},
        Logic.Proof.false_ne_true(hk))
    case 1n:
      Empty.absurd(
        {B.tight_capacity_bound(n, r, 1n)
         == Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), Nat.min(r, n)) : Nat},
        Logic.Proof.false_ne_true(hk))
    case 1n+1n+mk:
      match n:
        case 0n:
          {==}
        case 1n:
          match r:
            case 0n:
              Empty.absurd(
                {B.tight_capacity_bound(1n, 0n, k)
                 == Nat.sub(Nat.sub(Nat.mul(3n, 1n), 1n), Nat.min(0n, 1n)) : Nat},
                Logic.Proof.false_ne_true(hr))
            case 1n:
              {==}
            case 1n+1n+rp:
              {==}
        case 1n+1n:
          match r:
            case 0n:
              Empty.absurd(
                {B.tight_capacity_bound(1n+1n, 0n, k)
                 == Nat.sub(Nat.sub(Nat.mul(3n, 1n+1n), 1n), Nat.min(0n, 1n+1n)) : Nat},
                Logic.Proof.false_ne_true(hr))
            case 1n:
              Empty.absurd(
                {B.tight_capacity_bound(1n+1n, 1n, k)
                 == Nat.sub(Nat.sub(Nat.mul(3n, 1n+1n), 1n), Nat.min(1n, 1n+1n)) : Nat},
                Logic.Proof.false_ne_true(hr))
            case 1n+1n:
              {==}
            case 1n+1n+1n+rp:
              {==}
        case 1n+1n+1n+np:
          match r:
            case 0n:
              Empty.absurd(
                {B.tight_capacity_bound(n, 0n, k)
                 == Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), Nat.min(0n, n)) : Nat},
                Logic.Proof.false_ne_true(hr))
            case 1n:
              Empty.absurd(
                {B.tight_capacity_bound(n, 1n, k)
                 == Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), Nat.min(1n, n)) : Nat},
                Logic.Proof.false_ne_true(hr))
            case 1n+1n+rp:
              +e : {True{} == Nat.is_le(n, k) : Bool} =
                Equal.sym(Bool, Nat.is_le(n, k), True{}, hnk)
              %e : {B.tight_tail(n, 1n+1n+rp, k, _)
                    == Nat.sub(Nat.sub(Nat.mul(3n, n), 1n),
                         Nat.min(1n+1n+rp, n)) : Nat}
              Equal.cong(Nat, Nat,
                z => Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), z),
                B.nat_min(1n+1n+rp, n), Nat.min(1n+1n+rp, n),
                CL.bnat_min_eq(1n+1n+rp, n))

# The bucket value is below the model value at one candidate.
def CL.small_n1(+r: Nat, +k: Nat,
    +hr1: {Nat.is_le(1n, r) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {Nat.is_le(B.bucket_capacity_bound(1n, r, k), CL.fmin(1n, r, k)) == True{} : Bool}:
  match r k:
    case 0n _:
      Empty.absurd(
        {Nat.is_le(B.bucket_capacity_bound(1n, 0n, k), CL.fmin(1n, 0n, k))
         == True{} : Bool},
        Logic.Proof.false_ne_true(hr1))
    case 1n+rp 0n:
      Empty.absurd(
        {Nat.is_le(B.bucket_capacity_bound(1n, 1n+rp, 0n), CL.fmin(1n, 1n+rp, 0n))
         == True{} : Bool},
        Logic.Proof.false_ne_true(hk1))
    case 1n+rp 1n+kp:
      NatProof.Nat.is_le_eq_r(B.bucket_capacity_bound(1n, 1n+rp, 1n+kp),
        1n, CL.fmin(1n, 1n+rp, 1n+kp), {==},
        CL.sub_le_self(1n, Nat.sub(1n, B.phase2_capacity_bound(1n, 1n+rp, 1n+kp))))

# The bucket value is below the model value at two candidates.
def CL.small_n2(+r: Nat, +k: Nat,
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hk1: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {Nat.is_le(B.bucket_capacity_bound(1n+1n, r, k), CL.fmin(1n+1n, r, k))
   == True{} : Bool}:
  match r:
    case 0n:
      Empty.absurd(
        {Nat.is_le(B.bucket_capacity_bound(1n+1n, 0n, k), CL.fmin(1n+1n, 0n, k))
         == True{} : Bool},
        Logic.Proof.false_ne_true(hr))
    case 1n:
      Empty.absurd(
        {Nat.is_le(B.bucket_capacity_bound(1n+1n, 1n, k), CL.fmin(1n+1n, 1n, k))
         == True{} : Bool},
        Logic.Proof.false_ne_true(hr))
    case 1n+1n:
      match k:
        case 0n:
          Empty.absurd(
            {Nat.is_le(B.bucket_capacity_bound(1n+1n, 1n+1n, 0n),
               CL.fmin(1n+1n, 1n+1n, 0n)) == True{} : Bool},
            Logic.Proof.false_ne_true(hk1))
        case 1n+kp:
          +xs : +List<Nat> = CL.vals(1n+kp, 1n+1n)
          +hbr : {Nat.is_le(3n, CL.base(xs, 1n+1n, 1n+1n)) == True{} : Bool} =
            CL.min_ge(Nat.add(1n+1n, CL.mx(xs, 1n, 1n)),
              Nat.add(1n+1n, CL.omx(xs, 1n+1n, 1n+1n)), 3n,
              NatProof.Nat.is_le_add_l(1n, CL.mx(xs, 1n, 1n), 2n, {==}),
              NatProof.Nat.is_le_add_l(1n, CL.omx(xs, 1n+1n, 1n+1n), 2n, {==}))
          +hbk : {Nat.is_le(2n, CL.base(xs, 1n+1n, 1n+kp)) == True{} : Bool} =
            CL.min_ge(Nat.add(1n+1n, CL.mx(xs, 1n, kp)),
              Nat.add(1n+1n, CL.omx(xs, 1n+1n, 1n+kp)), 2n,
              NatProof.Nat.is_le_add_l(0n, CL.mx(xs, 1n, kp), 2n,
                NatProof.Nat.is_le_zero_l(CL.mx(xs, 1n, kp))),
              NatProof.Nat.is_le_add_l(0n, CL.omx(xs, 1n+1n, 1n+kp), 2n,
                NatProof.Nat.is_le_zero_l(CL.omx(xs, 1n+1n, 1n+kp))))
          +hbk2 : {Nat.is_le(3n, Nat.add(1n+1n, CL.base(xs, 1n+1n, 1n+kp)))
                   == True{} : Bool} =
            NatProof.Nat.is_le_trans(3n, 1n+1n+1n+1n,
              Nat.add(1n+1n, CL.base(xs, 1n+1n, 1n+kp)), {==},
              NatProof.Nat.is_le_add_l(1n+1n, CL.base(xs, 1n+1n, 1n+kp), 1n+1n,
                hbk))
          +hfmin : {Nat.is_le(3n, CL.fmin(1n+1n, 1n+1n, 1n+kp)) == True{} : Bool} =
            CL.min_ge(CL.base(xs, 1n+1n, 1n+1n),
              Nat.add(1n+1n, CL.base(xs, 1n+1n, 1n+kp)), 3n, hbr, hbk2)
          NatProof.Nat.is_le_trans(B.bucket_capacity_bound(1n+1n, 1n+1n, 1n+kp),
            3n, CL.fmin(1n+1n, 1n+1n, 1n+kp),
            CL.sub_le_self(3n,
              Nat.sub(3n, B.phase2_capacity_bound(1n+1n, 1n+1n, 1n+kp))),
            hfmin)
    case 1n+1n+1n+rp:
      match k:
        case 0n:
          Empty.absurd(
            {Nat.is_le(B.bucket_capacity_bound(1n+1n, 1n+1n+1n+rp, 0n),
               CL.fmin(1n+1n, 1n+1n+1n+rp, 0n)) == True{} : Bool},
            Logic.Proof.false_ne_true(hk1))
        case 1n+kp:
          +xs : +List<Nat> = CL.vals(1n+kp, 1n+1n)
          +hbr : {Nat.is_le(3n, CL.base(xs, 1n+1n, 1n+1n+1n+rp)) == True{} : Bool} =
            CL.min_ge(Nat.add(1n+1n, CL.mx(xs, 1n, 1n+1n+rp)),
              Nat.add(1n+1n, CL.omx(xs, 1n+1n, 1n+1n+1n+rp)), 3n,
              NatProof.Nat.is_le_add_l(1n, CL.mx(xs, 1n, 1n+1n+rp), 2n, {==}),
              NatProof.Nat.is_le_add_l(1n, CL.omx(xs, 1n+1n, 1n+1n+1n+rp), 2n, {==}))
          +hbk : {Nat.is_le(2n, CL.base(xs, 1n+1n, 1n+kp)) == True{} : Bool} =
            CL.min_ge(Nat.add(1n+1n, CL.mx(xs, 1n, kp)),
              Nat.add(1n+1n, CL.omx(xs, 1n+1n, 1n+kp)), 2n,
              NatProof.Nat.is_le_add_l(0n, CL.mx(xs, 1n, kp), 2n,
                NatProof.Nat.is_le_zero_l(CL.mx(xs, 1n, kp))),
              NatProof.Nat.is_le_add_l(0n, CL.omx(xs, 1n+1n, 1n+kp), 2n,
                NatProof.Nat.is_le_zero_l(CL.omx(xs, 1n+1n, 1n+kp))))
          +hbk2 : {Nat.is_le(3n, Nat.add(1n+1n, CL.base(xs, 1n+1n, 1n+kp)))
                   == True{} : Bool} =
            NatProof.Nat.is_le_trans(3n, 1n+1n+1n+1n,
              Nat.add(1n+1n, CL.base(xs, 1n+1n, 1n+kp)), {==},
              NatProof.Nat.is_le_add_l(1n+1n, CL.base(xs, 1n+1n, 1n+kp), 1n+1n,
                hbk))
          +hfmin : {Nat.is_le(3n, CL.fmin(1n+1n, 1n+1n+1n+rp, 1n+kp)) == True{} : Bool} =
            CL.min_ge(CL.base(xs, 1n+1n, 1n+1n+1n+rp),
              Nat.add(1n+1n, CL.base(xs, 1n+1n, 1n+kp)), 3n, hbr, hbk2)
          NatProof.Nat.is_le_trans(
            B.bucket_capacity_bound(1n+1n, 1n+1n+1n+rp, 1n+kp),
            3n, CL.fmin(1n+1n, 1n+1n+1n+rp, 1n+kp),
            CL.sub_le_self(3n,
              Nat.sub(3n, B.phase2_capacity_bound(1n+1n, 1n+1n+1n+rp, 1n+kp))),
            hfmin)

# The bucket value is below the model value.
def CL.bucket_small(+k: Nat, +n: Nat, +r: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, r) == True{} : Bool},
    +hnk: {Nat.is_le(n, k) == True{} : Bool},
    +htab: {CL.tlbk(k, CL.vals(k, n), n, 0n) == True{} : Bool},
    brm: Bool, +ebrm: {brm == Nat.is_le(r, n) : Bool}) ->
  {Nat.is_le(B.bucket_capacity_bound(n, r, k), CL.fmin(n, r, k)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      CL.small_n1(r, k,
        NatProof.Nat.is_le_trans(1n, 2n, r, {==}, hr),
        NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk))
    case 1n+1n:
      CL.small_n2(r, k, hr,
        NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk))
    case 1n+1n+1n+np:
      NatProof.Nat.is_le_trans(B.bucket_capacity_bound(n, r, k),
        B.tight_capacity_bound(n, r, k), CL.fmin(n, r, k),
        CL.bucket_le_tight(n, r, k),
        NatProof.Nat.is_le_eq_l(CL.fmin(n, r, k),
          Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), Nat.min(r, n)),
          B.tight_capacity_bound(n, r, k),
          Equal.sym(Nat, B.tight_capacity_bound(n, r, k),
            Nat.sub(Nat.sub(Nat.mul(3n, n), 1n), Nat.min(r, n)),
            CL.tight_unfold(k, n, r, hk, hr, hnk)),
          CL.tight_le_fmin(k, n, r, hk, hr,
            NatProof.Nat.is_le_add_l(0n, np, 3n, NatProof.Nat.is_le_zero_l(np)),
            hnk, htab, brm, ebrm)))

# `1 <= a + b` from `1 <= a`.
def CL.one_le_add_l(+a: Nat, +b: Nat,
    +ha: {Nat.is_le(1n, a) == True{} : Bool}) ->
  {Nat.is_le(1n, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      Empty.absurd({Nat.is_le(1n, Nat.add(0n, b)) == True{} : Bool},
        Logic.Proof.false_ne_true(ha))
    case 1n+ap:
      NatProof.Nat.is_le_zero_l(Nat.add(ap, b))

# `1 + pow <= j * pow` for `1 <= pow` and `2 <= j`.
def CL.pow_le_jpow(+pow: Nat, +j: Nat,
    +hp: {Nat.is_le(1n, pow) == True{} : Bool},
    +hj: {Nat.is_le(2n, j) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n, pow), Nat.mul(j, pow)) == True{} : Bool}:
  match j:
    case 0n:
      Empty.absurd(
        {Nat.is_le(Nat.add(1n, pow), Nat.mul(0n, pow)) == True{} : Bool},
        Logic.Proof.false_ne_true(hj))
    case 1n:
      Empty.absurd(
        {Nat.is_le(Nat.add(1n, pow), Nat.mul(1n, pow)) == True{} : Bool},
        Logic.Proof.false_ne_true(hj))
    case 1n+1n+jq:
      NatProof.Nat.is_le_eq_l(Nat.add(pow, Nat.mul(1n+jq, pow)),
        Nat.add(pow, 1n), Nat.add(1n, pow), NatProof.NatPrf.add_comm(pow, 1n),
        NatProof.Nat.is_le_add_l(1n, Nat.mul(1n+jq, pow), pow,
          CL.one_le_add_l(pow, Nat.mul(jq, pow), hp)))

# `1 + (M - J) <= M - P` for `1 + P <= J` and `1 + P <= M`.
def CL.one_add_sub_head(+M: Nat, +P: Nat, +J: Nat,
    +hMP: {Nat.is_le(Nat.add(1n, P), M) == True{} : Bool},
    +hPJ: {Nat.is_le(Nat.add(1n, P), J) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n, Nat.sub(M, J)), Nat.sub(M, P)) == True{} : Bool}:
  match M:
    case 0n:
      Empty.absurd(
        {Nat.is_le(Nat.add(1n, Nat.sub(0n, J)), Nat.sub(0n, P)) == True{} : Bool},
        Logic.Proof.false_ne_true(hMP))
    case 1n+mp:
      match P:
        case 0n:
          match J:
            case 0n:
              Empty.absurd(
                {Nat.is_le(Nat.add(1n, Nat.sub(1n+mp, 0n)), Nat.sub(1n+mp, 0n))
                 == True{} : Bool},
                Logic.Proof.false_ne_true(hPJ))
            case 1n+jp:
              NatProof.Nat.is_le_add_l(Nat.sub(mp, jp), mp, 1n,
                CL.sub_le_self(mp, jp))
        case 1n+pp:
          match J:
            case 0n:
              Empty.absurd(
                {Nat.is_le(Nat.add(1n, Nat.sub(1n+mp, 0n)), Nat.sub(1n+mp, 1n+pp))
                 == True{} : Bool},
                Logic.Proof.false_ne_true(hPJ))
            case 1n+jp:
              CL.one_add_sub_head(mp, pp, jp, hMP, hPJ)

# One more than the level sum with `j + 1` classes is at most the one-class sum.
def CL.asum_j_lt(+k: Nat, +M: Nat, +j: Nat, +fuel: Nat, +pow: Nat,
    +hp: {Nat.is_le(1n, pow) == True{} : Bool},
    +hj: {Nat.is_le(2n, j) == True{} : Bool},
    +hMp: {Nat.is_le(Nat.add(1n, pow), M) == True{} : Bool},
    +hfuel: {Nat.is_le(1n, fuel) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n, CL.asum(k, M, j, fuel, pow)),
             CL.asum(k, M, 1n, fuel, pow)) == True{} : Bool}:
  match fuel:
    case 0n:
      Empty.absurd(
        {Nat.is_le(Nat.add(1n, CL.asum(k, M, j, 0n, pow)),
           CL.asum(k, M, 1n, 0n, pow)) == True{} : Bool},
        Logic.Proof.false_ne_true(hfuel))
    case 1n+f:
      +pw : Nat = Nat.mul(pow, k)
      +hj1 : {Nat.is_le(1n, j) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, j, {==}, hj)
      +hPJ : {Nat.is_le(Nat.add(1n, pow), Nat.mul(j, pow)) == True{} : Bool} =
        CL.pow_le_jpow(pow, j, hp, hj)
      +hhead : {Nat.is_le(Nat.add(1n, Nat.sub(M, Nat.mul(j, pow))),
                    Nat.sub(M, pow)) == True{} : Bool} =
        CL.one_add_sub_head(M, pow, Nat.mul(j, pow), hMp, hPJ)
      +e : {Nat.add(1n, Nat.sub(j, 1n)) == j : Nat} = CL.one_add_pred(j, hj1)
      +hih : {Nat.is_le(CL.asum(k, M, j, f, pw), CL.asum(k, M, 1n, f, pw))
              == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(CL.asum(k, M, 1n, f, pw),
          CL.asum(k, M, Nat.add(1n, Nat.sub(j, 1n)), f, pw),
          CL.asum(k, M, j, f, pw),
          Equal.cong(Nat, Nat, z => CL.asum(k, M, z, f, pw),
            Nat.add(1n, Nat.sub(j, 1n)), j, e),
          CL.asum_j_le(k, M, Nat.sub(j, 1n), f, pw))
      +h1 : {Nat.is_le(Nat.add(Nat.add(1n, Nat.sub(M, Nat.mul(j, pow))),
                    CL.asum(k, M, j, f, pw)),
                   Nat.add(Nat.sub(M, pow), CL.asum(k, M, 1n, f, pw))) == True{}
             : Bool} =
        CB.CB.is_le_add(Nat.add(1n, Nat.sub(M, Nat.mul(j, pow))), Nat.sub(M, pow),
          CL.asum(k, M, j, f, pw), CL.asum(k, M, 1n, f, pw), hhead,
          NatProof.Nat.is_le_trans(CL.asum(k, M, j, f, pw),
            CL.asum(k, M, 1n, f, pw), CL.asum(k, M, 1n, f, pw), hih,
            NatProof.Nat.is_le_refl(CL.asum(k, M, 1n, f, pw))))
            +e1 : {Nat.sub(M, pow) == Nat.sub(M, Nat.add(pow, 0n)) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.sub(M, z), pow, Nat.add(pow, 0n),
          Equal.sym(Nat, Nat.add(pow, 0n), pow, NatProof.NatPrf.add_zero(pow)))
      +e2 : {Nat.add(Nat.sub(M, pow), CL.asum(k, M, 1n, f, pw))
             == Nat.add(Nat.sub(M, Nat.add(pow, 0n)), CL.asum(k, M, 1n, f, pw))
             : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(z, CL.asum(k, M, 1n, f, pw)),
          Nat.sub(M, pow), Nat.sub(M, Nat.add(pow, 0n)), e1)
      NatProof.Nat.is_le_eq_r(
        Nat.add(1n, Nat.add(Nat.sub(M, Nat.mul(j, pow)), CL.asum(k, M, j, f, pw))),
        Nat.add(Nat.sub(M, pow), CL.asum(k, M, 1n, f, pw)),
        Nat.add(Nat.sub(M, Nat.add(pow, 0n)), CL.asum(k, M, 1n, f, pw)),
        e2, h1)

# The forest bound at any root count is below the uniform model value, once the
# count is past the class count.
def CL.fb_fmin(+k: Nat, +M: Nat, +roots: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, roots) == True{} : Bool},
    +hMk: {Nat.is_le(Nat.add(1n, k), M) == True{} : Bool}) ->
  {Nat.is_le(B.forest_bound(M, roots, k), CL.fmin(M, k, k)) == True{} : Bool}:
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +hr1 : {Nat.is_le(1n, roots) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, roots, {==}, hr)
  +hfuel : {Nat.is_le(1n, Nat.add(M, 24n)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 24n, Nat.add(M, 24n), {==},
      NatProof.Nat.is_le_add_self_l(M, 24n))
  +A : Nat = CL.asum(k, M, 1n, Nat.add(M, 24n), k)
  +AR : Nat = CL.asum(k, M, roots, Nat.add(M, 24n), k)
  +hF : {Nat.is_le(B.forest_bound(M, roots, k), Nat.add(Nat.mul(2n, M), AR))
         == True{} : Bool} =
    CL.forest_bound_lvl_r(M, k, roots, hk, hr1,
      Nat.is_le(M, roots), {==},
      Nat.is_le(M, Nat.add(Nat.mul(roots,
        Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)), {==},
      Nat.is_le(M, roots), {==},
      Nat.is_le(Nat.sub(M, roots), Nat.mul(roots, Nat.sub(k, 1n))), {==},
      Nat.is_le(Nat.sub(Nat.sub(M, roots), Nat.mul(roots, Nat.sub(k, 1n))),
        Nat.mul(Nat.mul(roots, Nat.sub(k, 1n)), Nat.sub(k, 1n))), {==},
      Nat.is_le(M, Nat.add(Nat.mul(roots, k),
        Nat.mul(roots, Nat.mul(Nat.sub(k, 1n), Nat.sub(k, 1n))))), {==},
      Nat.is_le(M, Nat.mul(roots, k)), {==})
  +hAs : {Nat.is_le(Nat.add(1n, AR), A) == True{} : Bool} =
    CL.asum_j_lt(k, M, roots, Nat.add(M, 24n), k, hk1, hr, hMk, hfuel)
  +hM : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, M), A), 1n), CL.fmin(M, k, k))
         == True{} : Bool} =
    CL.ixlb_M(k, M, hk)
  +e : {Nat.add(Nat.mul(2n, M), Nat.add(1n, AR))
        == Nat.add(1n, Nat.add(Nat.mul(2n, M), AR)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(2n, M), Nat.add(1n, AR)),
      Nat.add(Nat.add(Nat.mul(2n, M), 1n), AR),
      Nat.add(1n, Nat.add(Nat.mul(2n, M), AR)),
      Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(2n, M), 1n), AR),
        Nat.add(Nat.mul(2n, M), Nat.add(1n, AR)),
        NatProof.NatPrf.add_assoc(Nat.mul(2n, M), 1n, AR)),
      Equal.trans(Nat, Nat.add(Nat.add(Nat.mul(2n, M), 1n), AR),
        Nat.add(Nat.add(1n, Nat.mul(2n, M)), AR),
        Nat.add(1n, Nat.add(Nat.mul(2n, M), AR)),
        Equal.cong(Nat, Nat, z => Nat.add(z, AR), Nat.add(Nat.mul(2n, M), 1n),
          Nat.add(1n, Nat.mul(2n, M)), NatProof.NatPrf.add_comm(Nat.mul(2n, M), 1n)),
        NatProof.NatPrf.add_assoc(1n, Nat.mul(2n, M), AR)))
  +h1 : {Nat.is_le(Nat.add(Nat.mul(2n, M), Nat.add(1n, AR)),
           Nat.add(Nat.mul(2n, M), A)) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.add(1n, AR), A, Nat.mul(2n, M), hAs)
  +h2 : {Nat.is_le(Nat.add(1n, Nat.add(Nat.mul(2n, M), AR)),
           Nat.add(Nat.mul(2n, M), A)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.add(Nat.mul(2n, M), A),
      Nat.add(Nat.mul(2n, M), Nat.add(1n, AR)),
      Nat.add(1n, Nat.add(Nat.mul(2n, M), AR)), e, h1)
  +h3 : {Nat.is_le(Nat.add(Nat.mul(2n, M), AR),
           Nat.sub(Nat.add(Nat.mul(2n, M), A), 1n)) == True{} : Bool} =
    CL.le_sub_of_add_le(1n, Nat.add(Nat.mul(2n, M), AR), Nat.add(Nat.mul(2n, M), A), h2)
  NatProof.Nat.is_le_trans(B.forest_bound(M, roots, k),
    Nat.sub(Nat.add(Nat.mul(2n, M), A), 1n), CL.fmin(M, k, k),
    NatProof.Nat.is_le_trans(B.forest_bound(M, roots, k),
      Nat.add(Nat.mul(2n, M), AR), Nat.sub(Nat.add(Nat.mul(2n, M), A), 1n), hF, h3),
    hM)

# Below the class count the fill pays at most twice the count less one, for any
# root count.
def CL.fillA_r(+k: Nat, +n: Nat, +roots: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hn2: {Nat.is_le(2n, n) == True{} : Bool},
    +hnk: {Nat.is_le(n, k) == True{} : Bool},
    +hr1: {Nat.is_le(1n, roots) == True{} : Bool},
    le: Bool, +e: {le == Nat.is_le(n, roots) : Bool}) ->
  {Nat.is_le(B.all_candidates_fill(n, roots, k), Nat.sub(Nat.mul(2n, n), 1n))
   == True{} : Bool}:
  match le:
    case True{}:
      +hle : {Nat.is_le(n, roots) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_le(n, roots), e)
      +hopen : {B.all_candidates_fill(n, roots, k)
                == B.all_fill_go(32n, n, 1n, roots, 0n, k, True{}) : Nat} =
        Equal.cong(Bool, Nat, z => B.all_fill_go(32n, n, 1n, roots, 0n, k, z),
          Nat.is_le(n, roots), True{}, hle)
      +hT : {B.all_fill_go(32n, n, 1n, roots, 0n, k, True{})
             == Nat.add(0n, Nat.mul(n, 1n)) : Nat} =
        CL.fillT(31n, n, 1n, roots, 0n, k, True{}, {==})
      +eA : {B.all_candidates_fill(n, roots, k) == Nat.add(0n, Nat.mul(n, 1n)) : Nat} =
        Equal.trans(Nat, B.all_candidates_fill(n, roots, k),
          B.all_fill_go(32n, n, 1n, roots, 0n, k, True{}), Nat.add(0n, Nat.mul(n, 1n)),
          hopen, hT)
      +hn1 : {Nat.is_le(1n, n) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 2n, n, {==}, hn2)
      +hp : {Nat.is_le(n, Nat.add(Nat.sub(n, 1n), n)) == True{} : Bool} =
        NatProof.Nat.is_le_add_self_l(Nat.sub(n, 1n), n)
      +ep : {Nat.add(Nat.sub(n, 1n), n) == Nat.sub(Nat.mul(2n, n), 1n) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.sub(n, 1n), n), Nat.add(n, Nat.sub(n, 1n)),
          Nat.sub(Nat.mul(2n, n), 1n),
          NatProof.NatPrf.add_comm(Nat.sub(n, 1n), n),
          Equal.trans(Nat, Nat.add(n, Nat.sub(n, 1n)), Nat.sub(Nat.add(n, n), 1n),
            Nat.sub(Nat.mul(2n, n), 1n),
            Equal.sym(Nat, Nat.sub(Nat.add(n, n), 1n), Nat.add(n, Nat.sub(n, 1n)),
              CL.two_n_pred(n, hn1)),
            Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Nat.add(n, n), Nat.mul(2n, n),
              Equal.sym(Nat, Nat.mul(2n, n), Nat.add(n, n), CL.mul2(n)))))
      +ep2 : {Nat.is_le(Nat.add(Nat.sub(n, 1n), n), Nat.sub(Nat.mul(2n, n), 1n))
              == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(Nat.add(Nat.sub(n, 1n), n), Nat.sub(Nat.mul(2n, n), 1n)),
          Nat.is_le(Nat.sub(Nat.mul(2n, n), 1n), Nat.sub(Nat.mul(2n, n), 1n)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.sub(Nat.mul(2n, n), 1n)),
            Nat.add(Nat.sub(n, 1n), n), Nat.sub(Nat.mul(2n, n), 1n), ep),
          NatProof.Nat.is_le_refl(Nat.sub(Nat.mul(2n, n), 1n)))
      +htab2 : {Nat.is_le(n, Nat.sub(Nat.mul(2n, n), 1n)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(n, Nat.add(Nat.sub(n, 1n), n),
          Nat.sub(Nat.mul(2n, n), 1n), ep,
          NatProof.Nat.is_le_add_self_l(Nat.sub(n, 1n), n))
      +efinal : {Nat.is_le(Nat.mul(n, 1n), Nat.sub(Nat.mul(2n, n), 1n)) == True{}
                 : Bool} =
        NatProof.Nat.is_le_eq_l(Nat.sub(Nat.mul(2n, n), 1n), n, Nat.mul(n, 1n),
          Equal.sym(Nat, Nat.mul(n, 1n), n, CB.CB.mul_one(n)), htab2)
      NatProof.Nat.is_le_eq_l(Nat.sub(Nat.mul(2n, n), 1n), Nat.mul(n, 1n),
        B.all_candidates_fill(n, roots, k),
        Equal.sym(Nat, B.all_candidates_fill(n, roots, k), Nat.mul(n, 1n), eA),
        efinal)
    case False{}:
      +ef : {le == False{} : Bool} = {==}
      +hleF : {Nat.is_le(n, roots) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_le(n, roots), e)
      +hlt : {Nat.is_lt(roots, n) == True{} : Bool} =
        CL.lt_of_le_false(n, roots, hleF)
      +hnr : {Nat.is_le(roots, n) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(roots, n, hlt)
      +nx : Bool = Nat.is_le(Nat.sub(n, roots), Nat.mul(roots, Nat.sub(k, 1n)))
      +hS : {B.all_fill_go(32n, n, 1n, roots, 0n, k, False{})
            == B.all_fill_go(31n, Nat.sub(n, roots), 2n,
                 Nat.mul(roots, Nat.sub(k, 1n)), Nat.add(0n, Nat.mul(roots, 1n)), k, nx)
            : Nat} =
        CL.fillS(31n, n, 1n, roots, 0n, k, False{}, {==}, nx, {==})
      +hp0 : {Nat.is_le(Nat.mul(k, 1n), Nat.mul(k, roots)) == True{} : Bool} =
        CB.CB.is_le_mul_r(1n, roots, k, hr1)
      +hp1 : {Nat.is_le(Nat.mul(k, 1n), Nat.mul(roots, k)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.mul(k, 1n), Nat.mul(k, roots), Nat.mul(roots, k),
          CB.CB.mul_comm(k, roots), hp0)
      +hkr : {Nat.is_le(k, Nat.mul(roots, k)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_l(Nat.mul(roots, k), Nat.mul(k, 1n), k,
          CB.CB.mul_one(k), hp1)
      +hn : {Nat.is_le(n, Nat.mul(roots, k)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(n, k, Nat.mul(roots, k), hnk, hkr)
      +ha : {Nat.is_le(Nat.sub(n, roots), Nat.sub(Nat.mul(roots, k), roots)) == True{} : Bool} =
        CL.sub_le_a(n, Nat.mul(roots, k), roots, hn)
      +em : {Nat.sub(Nat.mul(roots, k), roots) == Nat.mul(roots, Nat.sub(k, 1n)) : Nat} =
        Equal.trans(Nat, Nat.sub(Nat.mul(roots, k), roots),
          Nat.sub(Nat.mul(k, roots), roots), Nat.mul(roots, Nat.sub(k, 1n)),
          Equal.cong(Nat, Nat, z => Nat.sub(z, roots), Nat.mul(roots, k), Nat.mul(k, roots),
            CB.CB.mul_comm(roots, k)),
          Equal.trans(Nat, Nat.sub(Nat.mul(k, roots), roots),
            Nat.mul(Nat.sub(k, 1n), roots), Nat.mul(roots, Nat.sub(k, 1n)),
            Equal.trans(Nat, Nat.sub(Nat.mul(k, roots), roots),
              Nat.sub(Nat.mul(k, roots), Nat.mul(1n, roots)),
              Nat.mul(Nat.sub(k, 1n), roots),
              Equal.cong(Nat, Nat, z => Nat.sub(Nat.mul(k, roots), z), roots,
                Nat.mul(1n, roots), Equal.sym(Nat, Nat.mul(1n, roots), roots,
                  CB.CB.mul_one_l(roots))),
              Equal.sym(Nat, Nat.mul(Nat.sub(k, 1n), roots),
                Nat.sub(Nat.mul(k, roots), Nat.mul(1n, roots)),
                CL.mul_sub(k, 1n, roots))),
            CB.CB.mul_comm(Nat.sub(k, 1n), roots)))
      +hnx : {Nat.is_le(Nat.sub(n, roots), Nat.mul(roots, Nat.sub(k, 1n))) == True{}
              : Bool} =
        Equal.trans(Bool, Nat.is_le(Nat.sub(n, roots), Nat.mul(roots, Nat.sub(k, 1n))),
          Nat.is_le(Nat.sub(n, roots), Nat.sub(Nat.mul(roots, k), roots)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(Nat.sub(n, roots), z),
            Nat.mul(roots, Nat.sub(k, 1n)), Nat.sub(Nat.mul(roots, k), roots),
            Equal.sym(Nat, Nat.sub(Nat.mul(roots, k), roots),
              Nat.mul(roots, Nat.sub(k, 1n)), em)),
          ha)
      +hT : {B.all_fill_go(31n, Nat.sub(n, roots), 2n,
              Nat.mul(roots, Nat.sub(k, 1n)), Nat.add(0n, Nat.mul(roots, 1n)), k, nx)
             == Nat.add(Nat.add(0n, Nat.mul(roots, 1n)),
                  Nat.mul(Nat.sub(n, roots), 2n)) : Nat} =
        CL.fillT(30n, Nat.sub(n, roots), 2n, Nat.mul(roots, Nat.sub(k, 1n)),
          Nat.add(0n, Nat.mul(roots, 1n)), k, nx, hnx)
      +eA : {B.all_candidates_fill(n, roots, k)
             == Nat.add(Nat.add(0n, Nat.mul(roots, 1n)),
                  Nat.mul(Nat.sub(n, roots), 2n)) : Nat} =
        Equal.trans(Nat, B.all_candidates_fill(n, roots, k),
          B.all_fill_go(32n, n, 1n, roots, 0n, k, False{}),
          Nat.add(Nat.add(0n, Nat.mul(roots, 1n)), Nat.mul(Nat.sub(n, roots), 2n)),
          Equal.cong(Bool, Nat, z => B.all_fill_go(32n, n, 1n, roots, 0n, k, z),
            Nat.is_le(n, roots), False{}, hleF),
          Equal.trans(Nat, B.all_fill_go(32n, n, 1n, roots, 0n, k, False{}),
            B.all_fill_go(31n, Nat.sub(n, roots), 2n, Nat.mul(roots, Nat.sub(k, 1n)),
              Nat.add(0n, Nat.mul(roots, 1n)), k, nx),
            Nat.add(Nat.add(0n, Nat.mul(roots, 1n)), Nat.mul(Nat.sub(n, roots), 2n)),
            hS, hT))
      +hn2n : {Nat.is_le(roots, Nat.mul(2n, n)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(roots, n, Nat.mul(2n, n), hnr,
          NatProof.Nat.is_le_eq_r(n, Nat.add(n, n), Nat.mul(2n, n),
            Equal.sym(Nat, Nat.mul(2n, n), Nat.add(n, n), CL.mul2(n)),
            NatProof.Nat.is_le_add_self_l(n, n)))
      +ed : {Nat.mul(Nat.sub(n, roots), 2n)
             == Nat.add(Nat.sub(n, roots), Nat.sub(n, roots)) : Nat} =
        Equal.trans(Nat, Nat.mul(Nat.sub(n, roots), 2n),
          Nat.mul(2n, Nat.sub(n, roots)),
          Nat.add(Nat.sub(n, roots), Nat.sub(n, roots)),
          CB.CB.mul_comm(Nat.sub(n, roots), 2n),
          CL.mul2(Nat.sub(n, roots)))
      +e0 : {Nat.add(Nat.add(0n, Nat.mul(roots, 1n)), Nat.mul(Nat.sub(n, roots), 2n))
             == Nat.add(roots, Nat.add(Nat.sub(n, roots), Nat.sub(n, roots))) : Nat} =
        Equal.trans(Nat,
          Nat.add(Nat.add(0n, Nat.mul(roots, 1n)), Nat.mul(Nat.sub(n, roots), 2n)),
          Nat.add(roots, Nat.mul(Nat.sub(n, roots), 2n)),
          Nat.add(roots, Nat.add(Nat.sub(n, roots), Nat.sub(n, roots))),
          Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(Nat.sub(n, roots), 2n)),
            Nat.add(0n, Nat.mul(roots, 1n)), roots,
            Equal.trans(Nat, Nat.add(0n, Nat.mul(roots, 1n)), Nat.mul(roots, 1n), roots,
              {==}, CB.CB.mul_one(roots))),
          Equal.cong(Nat, Nat, z => Nat.add(roots, z), Nat.mul(Nat.sub(n, roots), 2n),
            Nat.add(Nat.sub(n, roots), Nat.sub(n, roots)), ed))
      +en : {Nat.add(roots, Nat.sub(n, roots)) == n : Nat} =
        Equal.trans(Nat, Nat.add(roots, Nat.sub(n, roots)),
          Nat.add(Nat.sub(n, roots), roots), n,
          NatProof.NatPrf.add_comm(roots, Nat.sub(n, roots)),
          CL.sub_add_k(n, roots, hnr))
      +eV : {Nat.add(roots, Nat.add(Nat.add(0n, Nat.mul(roots, 1n)),
              Nat.mul(Nat.sub(n, roots), 2n))) == Nat.mul(2n, n) : Nat} =
        Equal.trans(Nat,
          Nat.add(roots, Nat.add(Nat.add(0n, Nat.mul(roots, 1n)),
            Nat.mul(Nat.sub(n, roots), 2n))),
          Nat.add(roots, Nat.add(roots, Nat.add(Nat.sub(n, roots), Nat.sub(n, roots)))),
          Nat.mul(2n, n),
          Equal.cong(Nat, Nat, z => Nat.add(roots, z),
            Nat.add(Nat.add(0n, Nat.mul(roots, 1n)), Nat.mul(Nat.sub(n, roots), 2n)),
            Nat.add(roots, Nat.add(Nat.sub(n, roots), Nat.sub(n, roots))), e0),
          Equal.trans(Nat,
            Nat.add(roots, Nat.add(roots, Nat.add(Nat.sub(n, roots), Nat.sub(n, roots)))),
            Nat.add(Nat.add(roots, roots), Nat.add(Nat.sub(n, roots), Nat.sub(n, roots))),
            Nat.mul(2n, n),
            Equal.sym(Nat,
              Nat.add(Nat.add(roots, roots), Nat.add(Nat.sub(n, roots), Nat.sub(n, roots))),
              Nat.add(roots, Nat.add(roots, Nat.add(Nat.sub(n, roots), Nat.sub(n, roots)))),
              NatProof.NatPrf.add_assoc(roots, roots,
                Nat.add(Nat.sub(n, roots), Nat.sub(n, roots)))),
            Equal.trans(Nat,
              Nat.add(Nat.add(roots, roots), Nat.add(Nat.sub(n, roots), Nat.sub(n, roots))),
              Nat.add(Nat.add(roots, Nat.sub(n, roots)),
                Nat.add(roots, Nat.sub(n, roots))),
              Nat.mul(2n, n),
              Equal.sym(Nat,
                Nat.add(Nat.add(roots, Nat.sub(n, roots)),
                  Nat.add(roots, Nat.sub(n, roots))),
                Nat.add(Nat.add(roots, roots), Nat.add(Nat.sub(n, roots), Nat.sub(n, roots))),
                CL.add4_swap(roots, Nat.sub(n, roots))),
              Equal.trans(Nat,
                Nat.add(Nat.add(roots, Nat.sub(n, roots)),
                  Nat.add(roots, Nat.sub(n, roots))),
                Nat.add(n, n), Nat.mul(2n, n),
                Equal.cong(Nat, Nat, z => Nat.add(z, z),
                  Nat.add(roots, Nat.sub(n, roots)), n, en),
                Equal.sym(Nat, Nat.mul(2n, n), Nat.add(n, n), CL.mul2(n))))))
      +hX : {Nat.is_le(Nat.add(Nat.add(0n, Nat.mul(roots, 1n)),
                     Nat.mul(Nat.sub(n, roots), 2n)),
                   Nat.sub(Nat.mul(2n, n), roots)) == True{} : Bool} =
        CL.le_sub_of_add_le(roots,
          Nat.add(Nat.add(0n, Nat.mul(roots, 1n)), Nat.mul(Nat.sub(n, roots), 2n)),
          Nat.mul(2n, n),
          NatProof.Nat.is_le_eq_l(Nat.mul(2n, n), Nat.mul(2n, n),
            Nat.add(roots, Nat.add(Nat.add(0n, Nat.mul(roots, 1n)),
              Nat.mul(Nat.sub(n, roots), 2n))),
            Equal.sym(Nat, Nat.add(roots, Nat.add(Nat.add(0n, Nat.mul(roots, 1n)),
                Nat.mul(Nat.sub(n, roots), 2n))), Nat.mul(2n, n), eV),
            NatProof.Nat.is_le_refl(Nat.mul(2n, n))))
      +hfin : {Nat.is_le(Nat.sub(Nat.mul(2n, n), roots), Nat.sub(Nat.mul(2n, n), 1n))
               == True{} : Bool} =
        CL.sub_le_l(Nat.mul(2n, n), 1n, roots, hr1)
      NatProof.Nat.is_le_trans(
        B.all_candidates_fill(n, roots, k),
        Nat.sub(Nat.mul(2n, n), roots),
        Nat.sub(Nat.mul(2n, n), 1n),
        NatProof.Nat.is_le_eq_l(Nat.sub(Nat.mul(2n, n), roots),
          Nat.add(Nat.add(0n, Nat.mul(roots, 1n)), Nat.mul(Nat.sub(n, roots), 2n)),
          B.all_candidates_fill(n, roots, k),
          Equal.sym(Nat, B.all_candidates_fill(n, roots, k),
            Nat.add(Nat.add(0n, Nat.mul(roots, 1n)), Nat.mul(Nat.sub(n, roots), 2n)), eA),
          hX),
        hfin)

# At the class count the model value is at least twice the count less one.
def CL.fmin_kk_lb(+k: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(Nat.mul(2n, k), 1n), CL.fmin(k, k, k)) == True{} : Bool}:
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +hA : {CL.asum(k, k, 1n, Nat.add(k, 24n), k) == 0n : Nat} =
    CL.asum_zero(k, k, 1n, Nat.add(k, 24n), k,
      NatProof.Nat.is_le_eq_r(k, Nat.add(k, 0n), Nat.mul(1n, k),
        Equal.sym(Nat, Nat.mul(1n, k), Nat.add(k, 0n), {==}),
        NatProof.Nat.is_le_eq_r(k, Nat.add(0n, k), Nat.add(k, 0n),
          NatProof.NatPrf.add_comm(0n, k),
          NatProof.Nat.is_le_add_self_l(0n, k))),
      NatProof.Nat.is_le_refl(1n), hk1)
  +hM : {Nat.is_le(Nat.sub(Nat.add(Nat.mul(2n, k), CL.asum(k, k, 1n, Nat.add(k, 24n), k)),
                    1n), CL.fmin(k, k, k)) == True{} : Bool} =
    CL.ixlb_M(k, k, hk)
  NatProof.Nat.is_le_eq_l(CL.fmin(k, k, k),
    Nat.sub(Nat.add(Nat.mul(2n, k), CL.asum(k, k, 1n, Nat.add(k, 24n), k)), 1n),
    Nat.sub(Nat.mul(2n, k), 1n),
    Equal.trans(Nat,
      Nat.sub(Nat.add(Nat.mul(2n, k), CL.asum(k, k, 1n, Nat.add(k, 24n), k)), 1n),
      Nat.sub(Nat.add(Nat.mul(2n, k), 0n), 1n),
      Nat.sub(Nat.mul(2n, k), 1n),
      Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Nat.mul(2n, k), z), 1n),
        CL.asum(k, k, 1n, Nat.add(k, 24n), k), 0n, hA),
      Equal.cong(Nat, Nat, z => Nat.sub(z, 1n),
        Nat.add(Nat.mul(2n, k), 0n), Nat.mul(2n, k),
        NatProof.NatPrf.add_zero(Nat.mul(2n, k)))), hM)

# `k <= roots * (k*k - k + 1) + 1`.
def CL.k_le_thresh(+k: Nat, +roots: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr1: {Nat.is_le(1n, roots) == True{} : Bool}) ->
  {Nat.is_le(k, Nat.add(Nat.mul(roots,
     Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)) == True{} : Bool}:
  +s3 : Nat = Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)
  +hk1 : {Nat.is_le(1n, k) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, 2n, k, {==}, hk)
  +hA0 : {Nat.is_le(Nat.mul(Nat.sub(k, 1n), 1n), Nat.mul(Nat.sub(k, 1n), k))
          == True{} : Bool} =
    CB.CB.is_le_mul_r(1n, k, Nat.sub(k, 1n), hk1)
  +hA1 : {Nat.is_le(Nat.sub(k, 1n), Nat.mul(Nat.sub(k, 1n), k)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.mul(Nat.sub(k, 1n), k), Nat.mul(Nat.sub(k, 1n), 1n),
      Nat.sub(k, 1n), CB.CB.mul_one(Nat.sub(k, 1n)), hA0)
  +hstep : {Nat.is_le(Nat.add(1n, Nat.sub(k, 1n)),
              Nat.add(1n, Nat.mul(Nat.sub(k, 1n), k))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.sub(k, 1n), Nat.mul(Nat.sub(k, 1n), k), 1n, hA1)
  +e1a : {Nat.add(1n, Nat.mul(Nat.sub(k, 1n), k))
          == Nat.add(1n, Nat.mul(k, Nat.sub(k, 1n))) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.mul(Nat.sub(k, 1n), k),
      Nat.mul(k, Nat.sub(k, 1n)), CB.CB.mul_comm(Nat.sub(k, 1n), k))
  +e1b0 : {Nat.mul(k, Nat.sub(k, 1n)) == Nat.mul(Nat.sub(k, 1n), k) : Nat} =
    CB.CB.mul_comm(k, Nat.sub(k, 1n))
  +e1b1 : {Nat.mul(Nat.sub(k, 1n), k) == Nat.sub(Nat.mul(k, k), k) : Nat} =
    Equal.trans(Nat, Nat.mul(Nat.sub(k, 1n), k),
      Nat.sub(Nat.mul(k, k), Nat.mul(1n, k)), Nat.sub(Nat.mul(k, k), k),
      CL.mul_sub(k, 1n, k),
      Equal.cong(Nat, Nat, z => Nat.sub(Nat.mul(k, k), z), Nat.mul(1n, k), k,
        CB.CB.mul_one_l(k)))
  +e1b : {Nat.add(1n, Nat.mul(k, Nat.sub(k, 1n)))
          == Nat.add(1n, Nat.sub(Nat.mul(k, k), k)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.mul(k, Nat.sub(k, 1n)),
      Nat.sub(Nat.mul(k, k), k), Equal.trans(Nat, Nat.mul(k, Nat.sub(k, 1n)),
        Nat.mul(Nat.sub(k, 1n), k), Nat.sub(Nat.mul(k, k), k), e1b0, e1b1))
  +e1c : {Nat.add(1n, Nat.sub(Nat.mul(k, k), k)) == s3 : Nat} =
    NatProof.NatPrf.add_comm(1n, Nat.sub(Nat.mul(k, k), k))
  +e1 : {Nat.add(1n, Nat.mul(Nat.sub(k, 1n), k)) == s3 : Nat} =
    Equal.trans(Nat, Nat.add(1n, Nat.mul(Nat.sub(k, 1n), k)),
      Nat.add(1n, Nat.mul(k, Nat.sub(k, 1n))), s3, e1a,
      Equal.trans(Nat, Nat.add(1n, Nat.mul(k, Nat.sub(k, 1n))),
        Nat.add(1n, Nat.sub(Nat.mul(k, k), k)), s3, e1b, e1c))
  +hks : {Nat.is_le(k, s3) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(s3, Nat.add(1n, Nat.sub(k, 1n)), k,
      CL.one_add_pred(k, hk1),
      NatProof.Nat.is_le_eq_r(Nat.add(1n, Nat.sub(k, 1n)),
        Nat.add(1n, Nat.mul(Nat.sub(k, 1n), k)), s3, e1, hstep))
  +h2a : {Nat.is_le(Nat.mul(s3, 1n), Nat.mul(s3, roots)) == True{} : Bool} =
    CB.CB.is_le_mul_r(1n, roots, s3, hr1)
  +h2b : {Nat.is_le(s3, Nat.mul(s3, roots)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(Nat.mul(s3, roots), Nat.mul(s3, 1n), s3,
      CB.CB.mul_one(s3), h2a)
  +h2 : {Nat.is_le(s3, Nat.mul(roots, s3)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(s3, Nat.mul(s3, roots), Nat.mul(roots, s3),
      CB.CB.mul_comm(s3, roots), h2b)
  NatProof.Nat.is_le_trans(k, s3, Nat.add(Nat.mul(roots, s3), 1n), hks,
    NatProof.Nat.is_le_trans(s3, Nat.mul(roots, s3), Nat.add(Nat.mul(roots, s3), 1n),
      h2,
      NatProof.Nat.is_le_eq_r(Nat.mul(roots, s3), Nat.add(1n, Nat.mul(roots, s3)),
        Nat.add(Nat.mul(roots, s3), 1n),
        NatProof.NatPrf.add_comm(1n, Nat.mul(roots, s3)),
        NatProof.Nat.is_le_add_self_l(1n, Nat.mul(roots, s3)))))

# `k <= 2k - 1`.
def CL.le_2k_pred(+k: Nat,
    +hk: {Nat.is_le(1n, k) == True{} : Bool}) ->
  {Nat.is_le(k, Nat.sub(Nat.mul(2n, k), 1n)) == True{} : Bool}:
  +h1 : {Nat.is_le(k, Nat.add(Nat.sub(k, 1n), k)) == True{} : Bool} =
    NatProof.Nat.is_le_add_self_l(Nat.sub(k, 1n), k)
  +e : {Nat.add(Nat.sub(k, 1n), k) == Nat.sub(Nat.mul(2n, k), 1n) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.sub(k, 1n), k), Nat.add(k, Nat.sub(k, 1n)),
      Nat.sub(Nat.mul(2n, k), 1n),
      NatProof.NatPrf.add_comm(Nat.sub(k, 1n), k),
      Equal.trans(Nat, Nat.add(k, Nat.sub(k, 1n)), Nat.sub(Nat.add(k, k), 1n),
        Nat.sub(Nat.mul(2n, k), 1n),
        Equal.sym(Nat, Nat.sub(Nat.add(k, k), 1n), Nat.add(k, Nat.sub(k, 1n)),
          CL.two_n_pred(k, hk)),
        Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Nat.add(k, k), Nat.mul(2n, k),
          Equal.sym(Nat, Nat.mul(2n, k), Nat.add(k, k), CL.mul2(k)))))
  NatProof.Nat.is_le_eq_r(k, Nat.add(Nat.sub(k, 1n), k), Nat.sub(Nat.mul(2n, k), 1n),
    e, h1)

# At the class count the forest bound is at most twice the count less one.
def CL.fb_k(+k: Nat, +roots: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, roots) == True{} : Bool},
    b: Bool, +eb: {b == Nat.is_le(k, roots) : Bool}) ->
  {Nat.is_le(B.forest_bound(k, roots, k), Nat.sub(Nat.mul(2n, k), 1n)) == True{}
   : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {Nat.is_le(B.forest_bound(0n, roots, 0n), Nat.sub(Nat.mul(2n, 0n), 1n))
         == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case 1n:
      Empty.absurd(
        {Nat.is_le(B.forest_bound(1n, roots, 1n), Nat.sub(Nat.mul(2n, 1n), 1n))
         == True{} : Bool}, Logic.Proof.false_ne_true(hk))
    case 1n+1n+kq:
      match roots:
        case 0n:
          Empty.absurd(
            {Nat.is_le(B.forest_bound(1n+1n+kq, 0n, 1n+1n+kq),
               Nat.sub(Nat.mul(2n, 1n+1n+kq), 1n)) == True{} : Bool},
            Logic.Proof.false_ne_true(hr))
        case 1n+rp:
          match b:
            case True{}:
              +hle : {Nat.is_le(1n+1n+kq, 1n+rp) == True{} : Bool} =
                Equal.sym(Bool, True{}, Nat.is_le(1n+1n+kq, 1n+rp), eb)
              +eT : {B.forest_bound(1n+1n+kq, 1n+rp, 1n+1n+kq) == 1n+1n+kq : Nat} =
                Equal.trans(Nat, B.forest_bound(1n+1n+kq, 1n+rp, 1n+1n+kq),
                  B.forest_bound_b(1n+1n+kq, 1n+rp, 1n+1n+kq,
                    Nat.is_le(1n+1n+kq, 1n+rp),
                    Nat.is_le(1n+1n+kq, Nat.add(Nat.mul(1n+rp,
                      Nat.add(Nat.sub(Nat.mul(1n+1n+kq, 1n+1n+kq), 1n+1n+kq), 1n)), 1n))),
                  1n+1n+kq,
                  {==},
                  Equal.trans(Nat,
                    B.forest_bound_b(1n+1n+kq, 1n+rp, 1n+1n+kq,
                      Nat.is_le(1n+1n+kq, 1n+rp),
                      Nat.is_le(1n+1n+kq, Nat.add(Nat.mul(1n+rp,
                        Nat.add(Nat.sub(Nat.mul(1n+1n+kq, 1n+1n+kq), 1n+1n+kq), 1n)), 1n))),
                    B.forest_bound_b(1n+1n+kq, 1n+rp, 1n+1n+kq, True{},
                      Nat.is_le(1n+1n+kq, Nat.add(Nat.mul(1n+rp,
                        Nat.add(Nat.sub(Nat.mul(1n+1n+kq, 1n+1n+kq), 1n+1n+kq), 1n)), 1n))),
                    1n+1n+kq,
                    Equal.cong(Bool, Nat,
                      z => B.forest_bound_b(1n+1n+kq, 1n+rp, 1n+1n+kq, z,
                        Nat.is_le(1n+1n+kq, Nat.add(Nat.mul(1n+rp,
                          Nat.add(Nat.sub(Nat.mul(1n+1n+kq, 1n+1n+kq), 1n+1n+kq), 1n)), 1n))),
                      Nat.is_le(1n+1n+kq, 1n+rp), True{}, hle),
                    {==}))
              +h : {Nat.is_le(1n+1n+kq, Nat.sub(Nat.mul(2n, 1n+1n+kq), 1n)) == True{}
                    : Bool} =
                CL.le_2k_pred(1n+1n+kq,
                  NatProof.Nat.is_le_trans(1n, 2n, 1n+1n+kq, {==}, hk))
              NatProof.Nat.is_le_eq_l(Nat.sub(Nat.mul(2n, 1n+1n+kq), 1n),
                1n+1n+kq, B.forest_bound(1n+1n+kq, 1n+rp, 1n+1n+kq),
                Equal.sym(Nat, B.forest_bound(1n+1n+kq, 1n+rp, 1n+1n+kq),
                  1n+1n+kq, eT), h)
            case False{}:
              +hle : {Nat.is_le(1n+1n+kq, 1n+rp) == False{} : Bool} =
                Equal.sym(Bool, False{}, Nat.is_le(1n+1n+kq, 1n+rp), eb)
              +hr1 : {Nat.is_le(1n, 1n+rp) == True{} : Bool} =
                NatProof.Nat.is_le_trans(1n, 2n, 1n+rp, {==}, hr)
              +hth : {Nat.is_le(1n+1n+kq, Nat.add(Nat.mul(1n+rp,
                         Nat.add(Nat.sub(Nat.mul(1n+1n+kq, 1n+1n+kq), 1n+1n+kq), 1n)), 1n))
                      == True{} : Bool} =
                CL.k_le_thresh(1n+1n+kq, 1n+rp, hk, hr1)
              +eA : {B.forest_bound(1n+1n+kq, 1n+rp, 1n+1n+kq)
                     == B.all_candidates_fill(1n+1n+kq, 1n+rp, 1n+1n+kq) : Nat} =
                Equal.trans(Nat, B.forest_bound(1n+1n+kq, 1n+rp, 1n+1n+kq),
                  B.forest_bound_b(1n+1n+kq, 1n+rp, 1n+1n+kq,
                    Nat.is_le(1n+1n+kq, 1n+rp),
                    Nat.is_le(1n+1n+kq, Nat.add(Nat.mul(1n+rp,
                      Nat.add(Nat.sub(Nat.mul(1n+1n+kq, 1n+1n+kq), 1n+1n+kq), 1n)), 1n))),
                  B.all_candidates_fill(1n+1n+kq, 1n+rp, 1n+1n+kq),
                  {==},
                  Equal.trans(Nat,
                    B.forest_bound_b(1n+1n+kq, 1n+rp, 1n+1n+kq,
                      Nat.is_le(1n+1n+kq, 1n+rp),
                      Nat.is_le(1n+1n+kq, Nat.add(Nat.mul(1n+rp,
                        Nat.add(Nat.sub(Nat.mul(1n+1n+kq, 1n+1n+kq), 1n+1n+kq), 1n)), 1n))),
                    B.forest_bound_b(1n+1n+kq, 1n+rp, 1n+1n+kq, False{},
                      Nat.is_le(1n+1n+kq, Nat.add(Nat.mul(1n+rp,
                        Nat.add(Nat.sub(Nat.mul(1n+1n+kq, 1n+1n+kq), 1n+1n+kq), 1n)), 1n))),
                    B.all_candidates_fill(1n+1n+kq, 1n+rp, 1n+1n+kq),
                  Equal.cong(Bool, Nat,
                    z => B.forest_bound_b(1n+1n+kq, 1n+rp, 1n+1n+kq, z,
                      Nat.is_le(1n+1n+kq, Nat.add(Nat.mul(1n+rp,
                        Nat.add(Nat.sub(Nat.mul(1n+1n+kq, 1n+1n+kq), 1n+1n+kq), 1n)), 1n))),
                    Nat.is_le(1n+1n+kq, 1n+rp), False{}, hle),
                  Equal.cong(Bool, Nat,
                    z => B.forest_bound_b(1n+1n+kq, 1n+rp, 1n+1n+kq, False{}, z),
                    Nat.is_le(1n+1n+kq, Nat.add(Nat.mul(1n+rp,
                      Nat.add(Nat.sub(Nat.mul(1n+1n+kq, 1n+1n+kq), 1n+1n+kq), 1n)), 1n)),
                    True{}, hth)))
              +hfill : {Nat.is_le(B.all_candidates_fill(1n+1n+kq, 1n+rp, 1n+1n+kq),
                    Nat.sub(Nat.mul(2n, 1n+1n+kq), 1n)) == True{} : Bool} =
                CL.fillA_r(1n+1n+kq, 1n+1n+kq, 1n+rp, hk, hk,
                  NatProof.Nat.is_le_refl(1n+1n+kq), hr1, False{}, eb)
              NatProof.Nat.is_le_eq_l(Nat.sub(Nat.mul(2n, 1n+1n+kq), 1n),
                B.all_candidates_fill(1n+1n+kq, 1n+rp, 1n+1n+kq),
                B.forest_bound(1n+1n+kq, 1n+rp, 1n+1n+kq),
                Equal.sym(Nat, B.forest_bound(1n+1n+kq, 1n+rp, 1n+1n+kq),
                  B.all_candidates_fill(1n+1n+kq, 1n+rp, 1n+1n+kq), eA),
                hfill)

# Below the class count the forest bound is at most twice the count less one.
def CL.fb_below_k(+k: Nat, +M: Nat, +roots: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, roots) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    +hMk: {Nat.is_le(M, k) == True{} : Bool},
    b: Bool, +eb: {b == Nat.is_le(M, roots) : Bool}) ->
  {Nat.is_le(B.forest_bound(M, roots, k), Nat.sub(Nat.mul(2n, M), 1n)) == True{}
   : Bool}:
  match M:
    case 0n:
      Empty.absurd(
        {Nat.is_le(B.forest_bound(0n, roots, k), Nat.sub(Nat.mul(2n, 0n), 1n))
         == True{} : Bool}, Logic.Proof.false_ne_true(hM2))
    case 1n:
      Empty.absurd(
        {Nat.is_le(B.forest_bound(1n, roots, k), Nat.sub(Nat.mul(2n, 1n), 1n))
         == True{} : Bool}, Logic.Proof.false_ne_true(hM2))
    case 1n+1n+mp:
      match roots:
        case 0n:
          Empty.absurd(
            {Nat.is_le(B.forest_bound(1n+1n+mp, 0n, k),
               Nat.sub(Nat.mul(2n, 1n+1n+mp), 1n)) == True{} : Bool},
            Logic.Proof.false_ne_true(hr))
        case 1n+rp:
          match b:
            case True{}:
              +hle : {Nat.is_le(1n+1n+mp, 1n+rp) == True{} : Bool} =
                Equal.sym(Bool, True{}, Nat.is_le(1n+1n+mp, 1n+rp), eb)
              +eT : {B.forest_bound(1n+1n+mp, 1n+rp, k) == 1n+1n+mp : Nat} =
                Equal.trans(Nat, B.forest_bound(1n+1n+mp, 1n+rp, k),
                  B.forest_bound_b(1n+1n+mp, 1n+rp, k, Nat.is_le(1n+1n+mp, 1n+rp), Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n+rp, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n))),
                  1n+1n+mp,
                  {==},
                  Equal.cong(Bool, Nat,
                    z => B.forest_bound_b(1n+1n+mp, 1n+rp, k, z, Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n+rp, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n))),
                    Nat.is_le(1n+1n+mp, 1n+rp), True{}, hle))
              +h : {Nat.is_le(1n+1n+mp, Nat.sub(Nat.mul(2n, 1n+1n+mp), 1n)) == True{} : Bool} =
                CL.le_2k_pred(1n+1n+mp, NatProof.Nat.is_le_trans(1n, 2n, 1n+1n+mp, {==}, hM2))
              NatProof.Nat.is_le_eq_l(Nat.sub(Nat.mul(2n, 1n+1n+mp), 1n),
                1n+1n+mp, B.forest_bound(1n+1n+mp, 1n+rp, k),
                Equal.sym(Nat, B.forest_bound(1n+1n+mp, 1n+rp, k), 1n+1n+mp, eT), h)
            case False{}:
              +hr1 : {Nat.is_le(1n, 1n+rp) == True{} : Bool} =
                NatProof.Nat.is_le_trans(1n, 2n, 1n+rp, {==}, hr)
              +hkth : {Nat.is_le(k, Nat.add(Nat.mul(1n+rp,
                         Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)) == True{}
                       : Bool} =
                CL.k_le_thresh(k, 1n+rp, hk, hr1)
              +hth : {Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n+rp,
                         Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)) == True{}
                       : Bool} =
                NatProof.Nat.is_le_trans(1n+1n+mp, k,
                  Nat.add(Nat.mul(1n+rp, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n),
                  hMk, hkth)
              +hle : {Nat.is_le(1n+1n+mp, 1n+rp) == False{} : Bool} =
                Equal.sym(Bool, False{}, Nat.is_le(1n+1n+mp, 1n+rp), eb)
              +eA0 : {B.forest_bound(1n+1n+mp, 1n+rp, k)
                       == B.forest_bound_b(1n+1n+mp, 1n+rp, k, Nat.is_le(1n+1n+mp, 1n+rp), Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n+rp, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)))
                       : Nat} = {==}
              +eA1 : {B.forest_bound_b(1n+1n+mp, 1n+rp, k, Nat.is_le(1n+1n+mp, 1n+rp), Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n+rp, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)))
                       == B.forest_bound_b(1n+1n+mp, 1n+rp, k, False{}, Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n+rp, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n))) : Nat} =
                Equal.cong(Bool, Nat,
                  z => B.forest_bound_b(1n+1n+mp, 1n+rp, k, z, Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n+rp, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n))),
                  Nat.is_le(1n+1n+mp, 1n+rp), False{}, hle)
              +eA2 : {B.forest_bound_b(1n+1n+mp, 1n+rp, k, False{}, Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n+rp, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)))
                       == B.all_candidates_fill(1n+1n+mp, 1n+rp, k) : Nat} =
                Equal.cong(Bool, Nat,
                  z => B.forest_bound_b(1n+1n+mp, 1n+rp, k, False{}, z),
                  Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n+rp, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n)), True{}, hth)
              +eA : {B.forest_bound(1n+1n+mp, 1n+rp, k)
                      == B.all_candidates_fill(1n+1n+mp, 1n+rp, k) : Nat} =
                Equal.trans(Nat, B.forest_bound(1n+1n+mp, 1n+rp, k),
                  B.forest_bound_b(1n+1n+mp, 1n+rp, k, Nat.is_le(1n+1n+mp, 1n+rp), Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n+rp, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n))),
                  B.all_candidates_fill(1n+1n+mp, 1n+rp, k),
                  eA0, Equal.trans(Nat,
                    B.forest_bound_b(1n+1n+mp, 1n+rp, k, Nat.is_le(1n+1n+mp, 1n+rp), Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n+rp, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n))),
                    B.forest_bound_b(1n+1n+mp, 1n+rp, k, False{}, Nat.is_le(1n+1n+mp, Nat.add(Nat.mul(1n+rp, Nat.add(Nat.sub(Nat.mul(k, k), k), 1n)), 1n))),
                    B.all_candidates_fill(1n+1n+mp, 1n+rp, k), eA1, eA2))
              NatProof.Nat.is_le_eq_l(Nat.sub(Nat.mul(2n, 1n+1n+mp), 1n),
                B.all_candidates_fill(1n+1n+mp, 1n+rp, k),
                B.forest_bound(1n+1n+mp, 1n+rp, k),
                Equal.sym(Nat, B.forest_bound(1n+1n+mp, 1n+rp, k),
                  B.all_candidates_fill(1n+1n+mp, 1n+rp, k), eA),
                CL.fillA_r(k, 1n+1n+mp, 1n+rp, hk,
                  NatProof.Nat.is_le_zero_l(mp), hMk, hr1, False{}, eb))

# The forest bound at any root count is below the uniform model value.
def CL.fb_fmin_all(+k: Nat, +M: Nat, +roots: Nat,
    +hk: {Nat.is_le(2n, k) == True{} : Bool},
    +hr: {Nat.is_le(2n, roots) == True{} : Bool},
    +hM2: {Nat.is_le(2n, M) == True{} : Bool},
    b: Bool, +eb: {b == Nat.is_le(M, k) : Bool}) ->
  {Nat.is_le(B.forest_bound(M, roots, k), CL.fmin(M, k, k)) == True{} : Bool}:
  match M:
    case 0n:
      Empty.absurd(
        {Nat.is_le(B.forest_bound(0n, roots, k), CL.fmin(0n, k, k)) == True{} : Bool},
        Logic.Proof.false_ne_true(hM2))
    case 1n:
      Empty.absurd(
        {Nat.is_le(B.forest_bound(1n, roots, k), CL.fmin(1n, k, k)) == True{} : Bool},
        Logic.Proof.false_ne_true(hM2))
    case 1n+1n+mp:
      match b:
        case True{}:
          +hMk : {Nat.is_le(1n+1n+mp, k) == True{} : Bool} =
            Equal.sym(Bool, True{}, Nat.is_le(1n+1n+mp, k), eb)
          +hF : {Nat.is_le(B.forest_bound(1n+1n+mp, roots, k),
                    Nat.sub(Nat.mul(2n, 1n+1n+mp), 1n)) == True{} : Bool} =
            CL.fb_below_k(k, 1n+1n+mp, roots, hk, hr, hM2, hMk, Nat.is_le(1n+1n+mp, roots),
              {==})
          +hS : {CL.fmin(1n+1n+mp, k, k) == Nat.sub(Nat.mul(2n, 1n+1n+mp), 1n)
                 : Nat} =
            CL.fmin_small(k, 1n+1n+mp, hk, hMk)
          NatProof.Nat.is_le_eq_r(B.forest_bound(1n+1n+mp, roots, k),
            Nat.sub(Nat.mul(2n, 1n+1n+mp), 1n), CL.fmin(1n+1n+mp, k, k),
            Equal.sym(Nat, CL.fmin(1n+1n+mp, k, k),
              Nat.sub(Nat.mul(2n, 1n+1n+mp), 1n), hS), hF)
        case False{}:
          +hMkf : {Nat.is_le(1n+1n+mp, k) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_le(1n+1n+mp, k), eb)
          CL.fb_fmin(k, 1n+1n+mp, roots, hk, hr,
            NatProof.Nat.is_le_eq_l(1n+1n+mp, Nat.add(k, 1n), Nat.add(1n, k),
              NatProof.NatPrf.add_comm(k, 1n),
              CL.le_succ_of_lt(k, 1n+1n+mp, CL.lt_of_le_false(1n+1n+mp, k, hMkf))))

# ---------------------------------------------------------------------------
# The bucket capacity bound: state of the proof
# ---------------------------------------------------------------------------
#
# Proven towards CL.bucket_le_fmin: CL.sub_one_le_eq, CL.bnat_min_eq,
# CL.tight_unfold, CL.small_n1, CL.small_n2, CL.bucket_small, CL.asum_j_lt,
# CL.fb_fmin, CL.fillA_r, CL.fb_k, CL.fmin_kk_lb, CL.fb_below_k,
# CL.fb_fmin_all. CL.bucket_small covers n <= k: the bucket value is below
# CL.fmin(n,r,k) under the table fact and a case split on r <= n.
# CL.fb_fmin_all proves B.forest_bound(M,roots,k) <= CL.fmin(M,k,k) for
# every M >= 2 and every root count.
#
# Open: the same inequality for n > k. With
#   bucket = n + min(F(n-1,r-1,k), F(n,r,k))   and
#   fmin   = min(base(n,r), n + base(n,k))
# where F = B.forest_bound, it remains to prove
#   F(n-1,r-1,k) <= CL.mx(CL.vals(k,n), n-1, r-1)
#   F(n,r,k)     <= CL.omx(CL.vals(k,n), n, r)
# Both hold numerically with no counterexample found.
#
# Bridges that are FALSE (do not retry):
#   CL.fmin(M,k,k) <= CL.mx(CL.vals(k,M+1), M, roots)
#     fails at M=2, roots=2, k=2: 3 > 2 (same for CL.omx(vals(k,M),M,roots))
#   CL.fmin(M,k,k) <= CL.omx(CL.vals(k,M), M, roots)
#     fails at M=2, roots=2, k=2: 3 > 2
#   M + CL.mx(vals(k,M), M-1, roots-1) <= CL.mx(vals(k,M+1), M, roots)
#     fails at M=2, roots=2, k=2
#   B.all_candidates_fill(M,roots,k) <= CL.mx(vals(k,M+1),M,roots)
#     fails outside the fill region, e.g. M=9, roots=2, k=2: 25 > 24
#   Nat.add(Nat.mul(2n,M), CL.asum(k,M,roots,M+24,k)) <= CL.mx(vals(k,M+1),M,roots)
#     fails at M=2, roots=2, k=2: 4 > 2
#
# Surviving invariants (verified numerically, proofs open):
#   B.forest_bound(M,roots,k) <= M + CL.mx(CL.vals(k,M), M-1, roots-1)
#   B.forest_bound(M+c, j+c, k) <= CL.sm(CL.vals(k,M+c+1), M, j, c)  for c = 0..4
#
# The level-sum route is closed: CL.forest_bound_lvl_r gives F at most
# 2M + asum(k,M,roots,M+24,k), while the strongest asum-carrying mx lower
# bound is M + asum - roots, a gap of M + roots that no comparison of level
# sums can close (the sums carry the same j on both sides). The remaining
# route is a direct induction comparing the fill/kinks recursion of
# B.forest_bound with the sm recursion. The c-shifted invariant above needs
# monotonicity of the forest bound in the root count
# (B.forest_bound(m,r+1,k) <= B.forest_bound(m,r,k), verified numerically,
# unproven) to cover the second branch of sm.
# ---------------------------------------------------------------------------
