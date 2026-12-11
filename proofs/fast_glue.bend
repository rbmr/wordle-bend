# The fast path's one remaining obligation.
#
# The fast solver returns a tree T and a value V. It hands T on only when the
# run-time check `Check.ok(T, G, C, V)` passes, which makes T valid with
# cost at most V (`fast_check.bend`). If V is also a lower bound, that is, no
# valid tree costs less than V, then T is optimal. So the value search needs
# one theorem, `LB(G, C, V)`; every other part of the fast path (the tree
# assembly, which guesses win, the greedy bound, the tightness of the search)
# can be wrong without making the answer wrong, because a wrong part only
# makes the check fail and the proven solver answer instead.
import Base
import ../src/fast/check.bend as Check
import ../src/tree.bend as Tree
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./spec.bend as Spec
import ./fast_check.bend as FCk

# No valid tree for (G, S) costs less than v.
def FG.LB(G: +List<+List<Nat>>, S: +List<+List<Nat>>, v: Nat) -> Type:
  @T2: Tree.Tree -> Tree.Valid(T2, G, S) ->
    {Nat.is_le(v, Tree.cost(T2, S)) == True{} : Bool}

def FG.optimal_go(+T: Tree.Tree, +G: +List<+List<Nat>>,
    +S: +List<+List<Nat>>, +V: U32,
    p: Tree.Valid(T, G, S) &
       {Nat.is_le(Tree.cost(T, S), U32.to_nat(V)) == True{} : Bool},
    lb: FG.LB(G, S, U32.to_nat(V))) ->
  Tree.Valid(T, G, S) & Spec.Optimal(T, G, S):
  (valid, le) = p
  (valid,
   +T2 => v2 =>
     NatProof.Nat.is_le_trans(Tree.cost(T, S), U32.to_nat(V), Tree.cost(T2, S),
       le, lb(T2, v2)))

# A checked tree whose value is a lower bound is valid and optimal.
def FG.optimal_of_check(+T: Tree.Tree, +G: +List<+List<Nat>>,
    +S: +List<+List<Nat>>, +V: U32,
    +h: {Check.ok(T, G, S, V) == True{} : Bool},
    lb: FG.LB(G, S, U32.to_nat(V))) ->
  Tree.Valid(T, G, S) & Spec.Optimal(T, G, S):
  FG.optimal_go(T, G, S, V, FCk.FC.ok_sound(T, G, S, V, h), lb)
