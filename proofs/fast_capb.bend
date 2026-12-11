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
import ./lb_twice.bend as Twice
import ./lb_nodup.bend as NodupProof
import ./lb_classes.bend as Part
import ./nodecost.bend as NodeCost
import ./lb_capacity.bend as Cap
import ./lb_capacity_sound.bend as LBS
import ./cover_list.bend as CoverList
import ./fast_kup.bend as KU
import ./fast_glue.bend as FG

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
  match xs:
    case Nil{}:
      v <> Nil{}
    case Con{h, t}:
      h <> CL.app1(t, v)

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
# valid children (`Cover.GroupKid`). What remains for `CL.fmin_lb` is the
# class-count arithmetic that turns `classes(g, S) <= k` into
# `#classes <= k - (1 if g in S else 0)`, which needs
# `feedback(g, g)` to be the all-green pattern and the all-green pattern to
# force the words equal.
