# Runtime validity and cost check for a rebuilt tree.
#
# These are exact copies of FV.kids_in_b, FV.tree_in_b, FV.all_have_depth_b and
# FV.valid_b from proofs/fast_valid.bend, renamed under this module. The result
# is a Bool, so the fast path can accept a tree only when the checked lemmas
# apply, and otherwise fall back to the proven solver.
import Base
import ../tree.bend as Tree
import ../feedback.bend as F

# Element-wise list equality (same answers as F.feedback_eq and F.word_eq,
# which build a zipped list and both lengths on every call).
def col_eq(+a: +List<F.Color>, +b: +List<F.Color>) -> Bool:
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          True{}
        case Con{_, _}:
          False{}
    case Con{+x, +xs}:
      match b:
        case Nil{}:
          False{}
        case Con{+y, +ys}:
          Bool.and(F.Color.eq(x, y), col_eq(xs, ys))

def nat_eq(+a: +List<Nat>, +b: +List<Nat>) -> Bool:
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          True{}
        case Con{_, _}:
          False{}
    case Con{+x, +xs}:
      match b:
        case Nil{}:
          False{}
        case Con{+y, +ys}:
          Bool.and(Nat.is_eq(x, y), nat_eq(xs, ys))

# ------------------------------------------------------ word membership ---
#
# Tree.member_word with lazy branching and allocation-free equality. The tree
# module chooses with Feedback.Bool.case, a function call, so both branches
# are evaluated (every lookup scans the whole list), and Feedback.word_eq
# builds a zipped list and both lengths per comparison. Here the scan stops
# at the first match and nat_eq at the first differing letter.
# Lemmas to prove: nat_eq(a, b) == Feedback.word_eq(a, b), and
# mem_go(ws, eq, w) == Bool.or(eq, Tree.member_word(w, ws)), hence
# member_fast(w, G) == Tree.member_word(w, G).
def b2n(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

def mem_go(+ws: +List<+List<Nat>>, eq: Bool, +w: +List<Nat>) -> Bool:
  match ws:
    case Nil{}:
      eq
    case Con{+h, +t}:
      match eq:
        case True{}:
          True{}
        case False{}:
          mem_go(t, nat_eq(w, h), w)

def member_fast(+w: +List<Nat>, +G: +List<+List<Nat>>) -> Bool:
  mem_go(G, False{}, w)

def kids_in_f(kids: +List<Tree.Child>, +G: +List<+List<Nat>>) -> Bool:
  match kids:
    case Nil{}:
      True{}
    case Con{ch, rest}:
      match ch:
        case Tree.Child{fb, c}:
          match c:
            case Tree.Node{g, ckids}:
              Bool.and(
                Bool.and(member_fast(g, G), kids_in_f(ckids, G)),
                kids_in_f(rest, G))

def tree_in_f(t: Tree.Tree, +G: +List<+List<Nat>>) -> Bool:
  match t:
    case Tree.Node{g, kids}:
      Bool.and(member_fast(g, G), kids_in_f(kids, G))

# ------------------------------------------------------------ lazy depth ---
#
# Tree.depth with lazy branching. Tree.depth chooses with Feedback.Bool.case,
# a function call, so both branches are evaluated: the depth of one candidate
# walks the whole tree. Here a child's two tests are computed first and passed
# to the decision step (st = 1), which matches on them, so only the chosen
# branch runs. Same result as Tree.depth when the fuel suffices; when it runs
# out the result is None, the check fails and the solver falls back.
def dgo(+fuel: Nat, +st: U32, eqf: Bool, eqw: Bool, kids: +List<Tree.Child>,
        +fb: +List<F.Color>, +a: +List<Nat>) -> Maybe<Nat>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      match st:
        case 0:
          match kids:
            case Nil{}:
              None{}
            case Con{c, rest}:
              match c:
                case Tree.Child{+fl, child}:
                  match child:
                    case Tree.Node{+g, ckids}:
                      dgo(f, 1, col_eq(fl, fb), nat_eq(g, a),
                          Tree.Child{fl, Tree.Node{g, ckids}} <> rest, fb, a)
        case _:
          match eqf:
            case False{}:
              match kids:
                case Nil{}:
                  None{}
                case Con{c, rest}:
                  dgo(f, 0, False{}, False{}, rest, fb, a)
            case True{}:
              match eqw:
                case True{}:
                  Some{1n}
                case False{}:
                  match kids:
                    case Nil{}:
                      None{}
                    case Con{c, rest}:
                      match c:
                        case Tree.Child{+fl, child}:
                          match child:
                            case Tree.Node{+g, ckids}:
                              Tree.depth.bump(dgo(f, 0, False{}, False{}, ckids,
                                                  F.feedback(g, a), a))

def dtop(eqw: Bool, t: Tree.Tree, +a: +List<Nat>) -> Maybe<Nat>:
  match eqw:
    case True{}:
      Some{1n}
    case False{}:
      match t:
        case Tree.Node{+g, kids}:
          Tree.depth.bump(dgo(1000000n, 0, False{}, False{}, kids,
                              F.feedback(g, a), a))

def depth_f(+t: Tree.Tree, +a: +List<Nat>) -> Maybe<Nat>:
  match t:
    case Tree.Node{+g, kids}:
      dtop(nat_eq(g, a), Tree.Node{g, kids}, a)

def all_have_depth_f(+t: Tree.Tree, S: +List<+List<Nat>>) -> Bool:
  match S:
    case Nil{}:
      True{}
    case Con{w, rest}:
      Bool.and(Maybe.is_some(&1, Nat, depth_f(t, w)),
               all_have_depth_f(t, rest))

# Tree.cost with the lazy depth.
def cost_f(+t: Tree.Tree, +c: +List<+List<Nat>>) -> Nat:
  match c:
    case Nil{}:
      0n
    case Con{h, tail}:
      Nat.add(Maybe.default(&1, Nat, depth_f(t, h), 0n), cost_f(t, tail))

def kids_in_b(kids: +List<Tree.Child>, +G: +List<+List<Nat>>) -> Bool:
  match kids:
    case Nil{}:
      True{}
    case Con{ch, rest}:
      match ch:
        case Tree.Child{fb, c}:
          match c:
            case Tree.Node{g, ckids}:
              Bool.and(
                Bool.and(Tree.member_word(g, G), kids_in_b(ckids, G)),
                kids_in_b(rest, G))

def tree_in_b(t: Tree.Tree, +G: +List<+List<Nat>>) -> Bool:
  match t:
    case Tree.Node{g, kids}:
      Bool.and(Tree.member_word(g, G), kids_in_b(kids, G))

def all_have_depth_b(+t: Tree.Tree, S: +List<+List<Nat>>) -> Bool:
  match S:
    case Nil{}:
      True{}
    case Con{w, rest}:
      Bool.and(Maybe.is_some(&1, Nat, Tree.depth(t, w)),
               all_have_depth_b(t, rest))

def valid_b(+t: Tree.Tree, +G: +List<+List<Nat>>,
                  +S: +List<+List<Nat>>) -> Bool:
  Bool.and(tree_in_b(t, G), all_have_depth_b(t, S))

# valid_b(t, G, S) with the lazy membership test and depth.
def valid_f(+t: Tree.Tree, +G: +List<+List<Nat>>,
            +S: +List<+List<Nat>>) -> Bool:
  Bool.and(tree_in_f(t, G), all_have_depth_f(t, S))

def ok(+t: Tree.Tree, +G: +List<+List<Nat>>,
             +S: +List<+List<Nat>>, +v: U32) -> Bool:
  Bool.and(valid_f(t, G, S),
           Nat.is_le(cost_f(t, S), U32.to_nat(v)))
