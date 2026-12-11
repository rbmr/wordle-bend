# Runtime validity and cost check for a rebuilt tree.
#
# The result is a Bool. proofs/fast_check.bend proves that ok(t, G, S, v) ==
# True gives Tree.Valid(t, G, S) and Tree.cost(t, S) <= v, so the fast path
# accepts a tree only when it is valid with the claimed cost, and otherwise
# falls back to the proven solver.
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
# proofs/fast_check.bend: nat_eq(a, b) == Feedback.word_eq(a, b), and
# mem_go(ws, eq, w) == Bool.or(eq, Tree.member_word(w, ws)), hence
# member_fast(w, G) == Tree.member_word(w, G).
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

# The input guards of the fast path: every candidate in G, and no candidate
# twice. proofs/fast_check.bend: all_in_f == FO.all_in_ref and
# has_dup_f == Bool.not(FN.no_dup_ref).
def all_in_f(+C: +List<+List<Nat>>, +G: +List<+List<Nat>>) -> Bool:
  match C:
    case Nil{}:
      True{}
    case Con{+h, +rest}:
      Bool.and(member_fast(h, G), all_in_f(rest, G))

def has_dup_f(+ws: +List<+List<Nat>>) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{+h, +rest}:
      Bool.or(member_fast(h, rest), has_dup_f(rest))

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
# to the decision step (st = True), which matches on them, so only the chosen
# branch runs. Same result as Tree.depth when the fuel suffices; when it runs
# out the result is None, the check fails and the solver falls back.
def dgo(+fuel: Nat, +st: Bool, eqf: Bool, eqw: Bool, kids: +List<Tree.Child>,
        +fb: +List<F.Color>, +a: +List<Nat>) -> Maybe<Nat>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      match st:
        case False{}:
          match kids:
            case Nil{}:
              None{}
            case Con{c, rest}:
              match c:
                case Tree.Child{+fl, child}:
                  match child:
                    case Tree.Node{+g, ckids}:
                      dgo(f, True{}, col_eq(fl, fb), nat_eq(g, a),
                          Tree.Child{fl, Tree.Node{g, ckids}} <> rest, fb, a)
        case True{}:
          match eqf:
            case False{}:
              match kids:
                case Nil{}:
                  None{}
                case Con{c, rest}:
                  dgo(f, False{}, False{}, False{}, rest, fb, a)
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
                              Tree.depth.bump(dgo(f, False{}, False{}, False{}, ckids,
                                                  F.feedback(g, a), a))

def dtop(eqw: Bool, t: Tree.Tree, +a: +List<Nat>) -> Maybe<Nat>:
  match eqw:
    case True{}:
      Some{1n}
    case False{}:
      match t:
        case Tree.Node{+g, kids}:
          Tree.depth.bump(dgo(1000000n, False{}, False{}, False{}, kids,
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

# Tree.Valid as a Bool, with the lazy membership test and depth.
def valid_f(+t: Tree.Tree, +G: +List<+List<Nat>>,
            +S: +List<+List<Nat>>) -> Bool:
  Bool.and(tree_in_f(t, G), all_have_depth_f(t, S))

def ok(+t: Tree.Tree, +G: +List<+List<Nat>>,
             +S: +List<+List<Nat>>, +v: U32) -> Bool:
  Bool.and(valid_f(t, G, S),
           Nat.is_le(cost_f(t, S), U32.to_nat(v)))
