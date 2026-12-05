# Runtime validity and cost check for a rebuilt tree.
#
# These are exact copies of FV.kids_in_b, FV.tree_in_b, FV.all_have_depth_b and
# FV.valid_b from proofs/fast_valid.bend, renamed under this module. The result
# is a Bool, so the fast path can accept a tree only when the checked lemmas
# apply, and otherwise fall back to the proven solver.
import Base
import ../tree.bend as Tree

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

def ok(+t: Tree.Tree, +G: +List<+List<Nat>>,
             +S: +List<+List<Nat>>, +v: U32) -> Bool:
  Bool.and(valid_b(t, G, S),
           Nat.is_le(Tree.cost(t, S), U32.to_nat(v)))
