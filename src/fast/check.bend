# Runtime validity and cost check for a rebuilt tree.
#
# These are exact copies of FV.kids_in_b, FV.tree_in_b, FV.all_have_depth_b and
# FV.valid_b from proofs/fast_valid.bend, renamed under this module. The result
# is a Bool, so the fast path can accept a tree only when the checked lemmas
# apply, and otherwise fall back to the proven solver.
import Base
import ../tree.bend as Tree
import ../feedback.bend as F

# ---------------------------------------------------------- packed words ---
#
# A word of exactly five letters with codes 64..127 (the parser stores the
# character codes, A..Z = 65..90) packs into one U32, 6 bits per letter (30
# bits); 4294967295 marks every other word. Two packs that are equal and not
# the marker come from equal words, so membership in a word list can be
# tested on the packed list; a word that does not pack is tested as a list.
# Same answers as Tree.member_word, without allocating per comparison.
def b2n(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

def pk5(+w: +List<Nat>, +k: U32, +acc: U32) -> U32:
  match w:
    case Nil{}:
      +ok = b2n(U32.is_eq(k, 5))
      U32.add(4294967295, U32.mul(ok, U32.sub(acc, 4294967295)))
    case Con{+h, +t}:
      +ok = U32.mul(U32.mul(b2n(Nat.is_le(64n, h)), b2n(Nat.is_lt(h, 128n))),
                    b2n(U32.is_lt(k, 5)))
      +r = pk5(t, U32.inc(k),
               U32.add(U32.mul(acc, 64), U32.sub(U32.from_nat(h), 64)))
      U32.add(4294967295, U32.mul(ok, U32.sub(r, 4294967295)))

def pack_word(+w: +List<Nat>) -> U32:
  pk5(w, 0, 0)

def pack_words(+ws: +List<+List<Nat>>) -> +List<U32>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{+h, +t}:
      pack_word(h) <> pack_words(t)

def member_u(+x: U32, +ps: +List<U32>) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{+h, +t}:
      Bool.or(U32.is_eq(x, h), member_u(x, t))

def mf2(+x: U32, +w: +List<Nat>, +G: +List<+List<Nat>>,
        +PG: +List<U32>) -> Bool:
  match x:
    case 4294967295:
      Tree.member_word(w, G)
    case _:
      member_u(x, PG)

# member_word(w, G) when PG = pack_words(G).
def member_fast(+w: +List<Nat>, +G: +List<+List<Nat>>,
                +PG: +List<U32>) -> Bool:
  mf2(pack_word(w), w, G, PG)

def kids_in_f(kids: +List<Tree.Child>, +G: +List<+List<Nat>>,
              +PG: +List<U32>) -> Bool:
  match kids:
    case Nil{}:
      True{}
    case Con{ch, rest}:
      match ch:
        case Tree.Child{fb, c}:
          match c:
            case Tree.Node{g, ckids}:
              Bool.and(
                Bool.and(member_fast(g, G, PG), kids_in_f(ckids, G, PG)),
                kids_in_f(rest, G, PG))

def tree_in_f(t: Tree.Tree, +G: +List<+List<Nat>>, +PG: +List<U32>) -> Bool:
  match t:
    case Tree.Node{g, kids}:
      Bool.and(member_fast(g, G, PG), kids_in_f(kids, G, PG))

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

# valid_b(t, G, S) with the membership test on packed words.
def valid_f(+t: Tree.Tree, +G: +List<+List<Nat>>, +S: +List<+List<Nat>>,
            +PG: +List<U32>) -> Bool:
  Bool.and(tree_in_f(t, G, PG), all_have_depth_f(t, S))

def ok(+t: Tree.Tree, +G: +List<+List<Nat>>,
             +S: +List<+List<Nat>>, +v: U32) -> Bool:
  Bool.and(valid_f(t, G, S, pack_words(G)),
           Nat.is_le(cost_f(t, S), U32.to_nat(v)))
