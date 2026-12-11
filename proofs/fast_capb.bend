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
