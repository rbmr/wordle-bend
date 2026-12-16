# Tree rebuild after the value search.
#
# Rebuild(S) runs one value search on S as a root state, with the exact value
# of S (the parent's evaluation result) plus one as beta, and reads the guess
# that produced the best value. Splitting S by that guess gives the optimal
# children; each is rebuilt the same way. This is the Rust solver's tree
# capture (`OptimalPolicy::guess_and_cost`): take the cached exact value as
# beta, scan guesses in order, the first guess reaching it wins. Because the
# parent's search already evaluated the optimal guess, every child has an
# exact transposition entry, so the child search is cheap.
#
# Two details belong to the top state only:
#   - mode bit 7 makes the search skip the transposition probe for its own set
#     (its children still use the table normally). Otherwise the exact entry
#     the parent stored would answer the probe without scanning a guess.
#   - the search records the best-guess id: phase 174 when a tuple guess
#     lowers best (top states record, nested states never do), phase 1/2 for a
#     cheap bound that is exact without an evaluation, and heur.quick (n <= 15)
#     records the guess its exact value came from. Mode bit 8 also disables the
#     generic "expected remaining" cheap bound: a tree capture must evaluate
#     the guess whose value it records, so those guesses go through the tuple
#     walk instead. The two structural shortcuts (all responses distinct / one
#     pair) stay enabled; their guess is exact and is recorded directly.
# The recorded guess lives in hintcell(0); the quick guess in qguesscell.
#
# Any failure (no guess recorded, a class fails) returns None and the caller
# falls back, so the fast path never needs a proof for the choices made here.
#
# The control flow is one self-recursive state machine with an explicit stack,
# because Bend has no mutual recursion and no forward references. Every phase
# ends with one array read, so the read pair is a parameter of the next step.
import Base
import ./geo.bend as G
import ./sec.bend as S
import ./engine.bend as E
import ./heur.bend as H
import ./arith.bend as A
import ../feedback.bend as F
import ../tree.bend as Tree
import ../solve_k.bend as SolveK

# ------------------------------------------------------------------ words ----

def word_at(fuel: Nat, i: Nat, +ws: +List<+List<Nat>>) -> Maybe<+List<Nat>>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      match i:
        case 0n:
          match ws:
            case Nil{}:
              None{}
            case Con{h, t}:
              Some{h}
        case 1n+j:
          match ws:
            case Nil{}:
              None{}
            case Con{_, t}:
              word_at(f, j, t)

def word_of_id(+id: U32, +C: +List<+List<Nat>>) -> Maybe<+List<Nat>>:
  word_at(Nat.add(U32.to_nat(id), 1n), U32.to_nat(id), C)

def guess_word(+hint: U32, +G: +List<+List<Nat>>) -> Maybe<+List<Nat>>:
  match hint:
    case 4294967295:
      None{}
    case _:
      word_of_id(hint, G)

# The word of a Maybe word, or the empty word when absent. A def matches its
# parameter (a local binder cannot be matched in place).
def word_or_nil(m: Maybe<+List<Nat>>) -> +List<Nat>:
  match m:
    case None{}:
      Nil{}
    case Some{+w}:
      w

def len_words(+ws: +List<+List<Nat>>) -> Nat:
  match ws:
    case Nil{}:
      0n
    case Con{_, rest}:
      Nat.add(1n, len_words(rest))

# ----------------------------------------------------------------- groups ----

# One feedback class of a guess: the feedback pattern and the ids of its
# candidates, in the order they occur in S.
type Gid is Data:
  Gid{fb: +List<F.Color>, ids: +List<U32>}

# Add an id to the first class with the same feedback, or append a new class.
# A copy of Groups.group_add with the word replaced by its id.
def gid_add(+fb: +List<F.Color>, +id: U32, +gs: +List<Gid>) -> +List<Gid>:
  match gs:
    case Nil{}:
      Gid{fb, id <> Nil{}} <> Nil{}
    case Con{gp, rest}:
      match gp:
        case Gid{+f, +gi}:
          F.Bool.case(+List<Gid>, F.feedback_eq(fb, f),
                      Gid{f, List.append(&2, U32, gi, [id])} <> rest,
                      Gid{f, gi} <> gid_add(fb, id, rest))

# One candidate: add it to the classes, or drop it when it equals the guess.
def group_step(+g: +List<Nat>, +w: +List<Nat>, +id: U32,
               +acc: +List<Gid>) -> +List<Gid>:
  F.Bool.case(+List<Gid>, F.word_eq(g, w), acc,
              gid_add(F.feedback(g, w), id, acc))

# Partition S into feedback classes for the guess g, dropping the candidates
# equal to g; the first occurrence of a feedback fixes the class order. A copy
# of Groups.groups_build that keeps the candidate id beside each word; the
# words and ids are walked in parallel. The tail is used once per step (the
# branch only changes the accumulator), so the work stays linear.
def groups_build_ids(+g: +List<Nat>, +ws: +List<+List<Nat>>, +ids: +List<U32>,
                     +acc: +List<Gid>) -> +List<Gid>:
  match ws:
    case Nil{}:
      acc
    case Con{+w, wta}:
      match ids:
        case Nil{}:
          acc
        case Con{id, ita}:
          groups_build_ids(g, wta, ita, group_step(g, w, id, acc))

def len_u32(ids: +List<U32>) -> U32:
  match ids:
    case Nil{}:
      0
    case Con{_, t}:
      U32.inc(len_u32(t))

# Every class must be strictly shorter than S (no-progress guesses are skipped).
def lengths_below(+n: U32, +gs: +List<Gid>) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{gp, rest}:
      match gp:
        case Gid{f, +gi}:
          Bool.and(Nat.is_lt(U32.to_nat(len_u32(gi)), U32.to_nat(n)),
                   lengths_below(n, rest))

def cons_word(m: Maybe<+List<Nat>>, rest: +List<+List<Nat>>) ->
              +List<+List<Nat>>:
  match m:
    case None{}:
      rest
    case Some{+w}:
      w <> rest

# The words of the candidate ids, in id order.
def words_of_ids(+fuel: Nat, +ids: +List<U32>,
                 +C: +List<+List<Nat>>) -> +List<+List<Nat>>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+f:
      match ids:
        case Nil{}:
          Nil{}
        case Con{id, rest}:
          cons_word(word_of_id(id, C), words_of_ids(f, rest, C))

# ------------------------------------------------------------ leaves ---------

def leaf_words(+ws: +List<+List<Nat>>) -> Maybe<Tree.Tree>:
  match ws:
    case Nil{}:
      None{}
    case Con{+w, _}:
      Some{Tree.Node{w, Nil{}}}

def two_make(+w1: +List<Nat>, +w2: +List<Nat>) -> Maybe<Tree.Tree>:
  fb : +List<F.Color> = F.feedback(w1, w2)
  t2 : Tree.Tree = Tree.Node{w2, Nil{}}
  kid : Tree.Child = Tree.Child{fb, t2}
  Some{Tree.Node{w1, kid <> Nil{}}}

# |S| = 2: guess the first word and keep one child for the second. Its value
# is always 3, which is what the parent's search used for this class.
def two_words(+ws: +List<+List<Nat>>, b: U32) -> Maybe<Tree.Tree>:
  match ws:
    case Nil{}:
      None{}
    case Con{+w1, more}:
      match more:
        case Nil{}:
          None{}
        case Con{+w2, _}:
          F.Bool.case(Maybe<Tree.Tree>, Nat.is_le(3n, U32.to_nat(b)),
                      two_make(w1, w2), None{})

# ------------------------------------------------------------- exact value ---
#
# Read the exact value of the current set from the preferred transposition
# slot (the one the parent's search just wrote): key word 1, packed value with
# its exact bit and set size, and a non-zero witness offset. A miss (wrong
# key, inexact entry, other set size) returns 0; values of n >= 3 sets are at
# least 5, so 0 means "unknown" and the caller uses n*(n+1) as beta.

def ex4(p: Array<U32> & U32, +val: U32, +ex: U32, +c: U32,
        +gg: U32) -> Array<U32> & U32:
  (a, +wo) = p
  +ok = U32.and(A.nz(wo), ex)
  (a, U32.mul(ok, val))

def ex5(okn: Bool, a: Array<U32>, +base: U32, +val: U32, +ex: U32, +c: U32,
        +gg: U32) -> Array<U32> & U32:
  match okn:
    case True{}:
      ex4(Array.get(U32, a, U32.add(base, 7)), val, ex, c, gg)
    case False{}:
      (a, 0)

def ex6(p: Array<U32> & U32, +base: U32, +n: U32, +c: U32,
        +gg: U32) -> Array<U32> & U32:
  (a, +pk) = p
  +val = U32.and(pk, 262143)
  +ex = U32.and(U32.shrn(pk, 18n), 1)
  +okn = Nat.is_eq(U32.to_nat(U32.shrn(pk, 19n)), U32.to_nat(n))
  ex5(okn, a, base, val, ex, c, gg)

def ex2(ok1: Bool, a: Array<U32>, +base: U32, +n: U32, +c: U32,
        +gg: U32) -> Array<U32> & U32:
  match ok1:
    case True{}:
      ex6(Array.get(U32, a, U32.add(base, 6)), base, n, c, gg)
    case False{}:
      (a, 0)

def ex1(p: Array<U32> & U32, +want: U32, +base: U32, +n: U32, +c: U32,
        +gg: U32) -> Array<U32> & U32:
  (a, +k1) = p
  ex2(Nat.is_eq(U32.to_nat(k1), U32.to_nat(want)), a, base, n, c, gg)

def ex0(p: Array<U32> & U32, +n: U32, +c: U32, +gg: U32) ->
        Array<U32> & U32:
  (a, +h1) = p
  +want = U32.or(h1, 1)
  +base = U32.add(G.off_tt(c, gg),
                  U32.mul(U32.and(want, U32.sub(G.ttb(c), 1)), 8))
  ex1(Array.get(U32, a, U32.add(base, 4)), want, base, n, c, gg)

def tt_exact(a: Array<U32>, +n: U32, +c: U32, +gg: U32) ->
             Array<U32> & U32:
  ex0(Array.get(U32, a, E.hsh1(0, c, gg)), n, c, gg)

# ------------------------------------------------------------- value search --

def set_ids(ids: +List<U32>, a: Array<U32>, +base: U32, +c: U32,
            +gg: U32) -> Array<U32>:
  match ids:
    case Nil{}:
      a
    case Con{id, t}:
      set_ids(t, Array.set(U32, a, base, id), U32.inc(base), c, gg)

def search_fuel(+c: U32, +gg: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(c), 262144n), Nat.mul(U32.to_nat(gg), 65536n))

def valcell(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 744)

def hintcell2(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 745)

def eval_read_hint(p: Array<U32> & U32, +v: U32, +c: U32,
                   +gg: U32) -> Array<U32>:
  (a, +h) = p
  a1 = Array.set(U32, a, valcell(c, gg), v)
  Array.set(U32, a1, hintcell2(c, gg), h)

def eval_read_val(p: Array<U32> & U32, +c: U32, +gg: U32) -> Array<U32>:
  (a, +v) = p
  eval_read_hint(Array.get(U32, a, G.hintcell(0, c, gg)), v, c, gg)

# Run the value search on one candidate set as a root state. Mode bits 7 and
# 8 are set: the set's own transposition entry is not probed, and the generic
# expected-remaining cheap bound is off (the guess it would accept has to be
# evaluated so its hint is the earned one). Being a top state (dep 0), it
# records the guess that lowers its best value.
def search_once(a: Array<U32>, +ids: +List<U32>, +n: U32, +c: U32, +gg: U32,
                +pmk: U32, +beta: U32) -> Array<U32>:
  +sb = S.set_at(0, c, gg)
  a0 = Array.set(U32, a, H.qguesscell(c, gg), 4294967295)
  a1 = set_ids(ids, a0, sb, c, gg)
  a2 = S.hset(a1, sb, n, E.hsh1(0, c, gg), E.hsh2(0, c, gg), c, gg)
  a3 = Array.set(U32, a2, E.pr_flag(c, gg), 0)
  a4 = Array.set(U32, a3, E.cell_val(c, gg), 0)
  a5 = E.step(search_fuel(c, gg), c, gg, 0, 0, sb, n, beta, pmk, 0, beta,
              0, 0, 0, 0, 4294967295, 0, 0, 384, 0, 0, 0, 0, 0, beta,
              U32.mul(gg, 1024), 0, 0, 0, 0, 0, Nil{},
              Array.get(U32, a4, 0))
  eval_read_val(Array.get(U32, a5, E.cell_val(c, gg)), c, gg)

# ------------------------------------------------------- cached best guess ---
#
# Look the current set up in both slots of its transposition bucket (key words
# 1 and 2, exact bit, set size, witness) and read the best guess the search
# stored beside the witness. Result: 0 when there is no exact entry; else the
# value in bits 0..17 and (guess + 1) in bits 18.. (0 there when the entry has
# no usable guess). A stale or colliding entry can at worst give a wrong guess;
# the run-time check of the finished tree catches that and the solver falls
# back.
# ph 0 key1, 1 key2, 2 packed value, 3 witness, 4 hint, 9 next slot.
def th_go(+fuel: Nat, +ph: U32, +s: U32, +want: U32, +h2: U32, +base: U32,
          +n: U32, +val: U32, +c: U32, +gg: U32,
          p: Array<U32> & U32) -> Array<U32> & U32:
  match fuel:
    case 0n:
      (a, _) = p
      (a, 0)
    case 1n+f:
      match ph:
        case 0:
          (a, +k1) = p
          +ok = A.eq01(k1, want)
          +sb = U32.add(base, U32.mul(s, 4))
          th_go(f, A.sel(ok, 1, 9), s, want, h2, base, n, val, c, gg,
                Array.get(U32, a, A.sel(ok, U32.add(sb, 1), 0)))
        case 1:
          (a, +k2) = p
          +ok = A.eq01(k2, h2)
          +sb = U32.add(base, U32.mul(s, 4))
          th_go(f, A.sel(ok, 2, 9), s, want, h2, base, n, val, c, gg,
                Array.get(U32, a, A.sel(ok, U32.add(sb, 2), 0)))
        case 2:
          (a, +pk) = p
          +v = U32.and(pk, 262143)
          +ex = U32.and(U32.shrn(pk, 18n), 1)
          +okn = A.eq01(U32.shrn(pk, 19n), n)
          +ok = U32.mul(ex, okn)
          +sb = U32.add(base, U32.mul(s, 4))
          th_go(f, A.sel(ok, 3, 9), s, want, h2, base, n, v, c, gg,
                Array.get(U32, a, A.sel(ok, U32.add(sb, 3), 0)))
        case 3:
          (a, +wo) = p
          +ok = A.nz(wo)
          +hc = U32.add(U32.add(G.off_wit(c, gg), U32.sub(wo, 1)), n)
          th_go(f, A.sel(ok, 4, 9), s, want, h2, base, n, val, c, gg,
                Array.get(U32, a, A.sel(ok, hc, 0)))
        case 4:
          (a, +h) = p
          +okh = U32.mul(A.ne01(h, 4294967295), A.lt01(h, gg))
          (a, U32.add(val, U32.mul(okh, U32.mul(U32.inc(h), 262144))))
        case 8:
          (a, _) = p
          (a, 0)
        case _:
          # Next slot (slot 1 after slot 0), or give up after slot 1.
          (a, _) = p
          +last = A.nz(s)
          th_go(f, A.sel(last, 8, 0), 1, want, h2, base, n, 0, c, gg,
                Array.get(U32, a, A.sel(last, 0, U32.add(base, 4))))

def th_b(p: Array<U32> & U32, +h1: U32, +n: U32, +c: U32, +gg: U32) ->
         Array<U32> & U32:
  (a, +h2) = p
  +want = U32.or(h1, 1)
  +base = U32.add(G.off_tt(c, gg),
                  U32.mul(U32.and(want, U32.sub(G.ttb(c), 1)), 8))
  th_go(16n, 0, 0, want, h2, base, n, 0, c, gg, Array.get(U32, a, base))

def th_a(p: Array<U32> & U32, +n: U32, +c: U32, +gg: U32) ->
         Array<U32> & U32:
  (a, +h1) = p
  th_b(Array.get(U32, a, E.hsh2(0, c, gg)), h1, n, c, gg)

# Write the set's ids at depth 0, hash them, then look the set up.
def tt_hint(a: Array<U32>, +ids: +List<U32>, +n: U32, +c: U32,
            +gg: U32) -> Array<U32> & U32:
  +sb = S.set_at(0, c, gg)
  a1 = set_ids(ids, a, sb, c, gg)
  a2 = S.hset(a1, sb, n, E.hsh1(0, c, gg), E.hsh2(0, c, gg), c, gg)
  th_a(Array.get(U32, a2, E.hsh1(0, c, gg)), n, c, gg)

# ---------------------------------------------------------------- counters ---

def vcounter(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 746)

def gcounter(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 750)

# Nodes split on a guess cached by the search (no search needed).
def hcounter(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 751)

# Nodes the proven solver built (a search or a cached guess failed there).
def kcounter(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 753)

# Searches on sets of 16+ candidates (the expensive ones).
def bcounter(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 752)

def bump_read(p: Array<U32> & U32, +cell: U32) -> Array<U32>:
  (a, +v) = p
  Array.set(U32, a, cell, U32.inc(v))

def bump(a: Array<U32>, +cell: U32) -> Array<U32>:
  bump_read(Array.get(U32, a, cell), cell)

def add_read(p: Array<U32> & U32, +cell: U32, +x: U32) -> Array<U32>:
  (a, +v) = p
  Array.set(U32, a, cell, U32.add(v, x))

def add_to(a: Array<U32>, +cell: U32, +x: U32) -> Array<U32>:
  add_read(Array.get(U32, a, cell), cell, x)

def count_f(p: Array<U32> & U32, +v1: U32, +v2: U32, +v3: U32,
            +v4: U32) -> String:
  (a, +v5) = p
  "rebuild searches " ++ U32.show(v1) ++ " guesses " ++ U32.show(v2) ++
    " cached " ++ U32.show(v3) ++ " bigsearch " ++ U32.show(v4) ++
    " kfall " ++ U32.show(v5)

def count_e(p: Array<U32> & U32, +v1: U32, +v2: U32, +v3: U32, +c: U32,
            +gg: U32) -> String:
  (a, +v4) = p
  count_f(Array.get(U32, a, kcounter(c, gg)), v1, v2, v3, v4)

def count_d(p: Array<U32> & U32, +v1: U32, +v2: U32, +c: U32,
            +gg: U32) -> String:
  (a, +v3) = p
  count_e(Array.get(U32, a, bcounter(c, gg)), v1, v2, v3, c, gg)

def count_c(p: Array<U32> & U32, +v1: U32, +c: U32, +gg: U32) -> String:
  (a, +v2) = p
  count_d(Array.get(U32, a, hcounter(c, gg)), v1, v2, c, gg)

def count_b(p: Array<U32> & U32, +v1: U32, +c: U32, +gg: U32) -> String:
  (a, +v2) = p
  count_c(Array.get(U32, a, gcounter(c, gg)), v2, c, gg)

def count_line(a: Array<U32>, +c: U32, +gg: U32) -> String:
  count_b(Array.get(U32, a, vcounter(c, gg)), 0, c, gg)

# ----------------------------------------------------------- state machine ---

type RS is Type:
  SNode{ids: +List<U32>, n: U32, e: U32}
  STT{ids: +List<U32>, n: U32}
  STH{ids: +List<U32>, n: U32, e: U32}
  SSearch{ids: +List<U32>, n: U32, beta: U32}
  SRead{ids: +List<U32>, n: U32, beta: U32}
  SHint{ids: +List<U32>, n: U32, beta: U32, v: U32}
  SQ{ids: +List<U32>, n: U32, beta: U32, v: U32, h: U32}
  SCheck{ids: +List<U32>, n: U32, beta: U32, g: U32, bad: U32, v: U32}
  SRetry{ids: +List<U32>, n: U32, loose: U32, again: U32}
  SGuess{ids: +List<U32>, n: U32, g: U32}
  SExist{ids: +List<U32>, n: U32, g: U32, gw: +List<Nat>, okg: U32}
  SGroups{ids: +List<U32>, n: U32, gw: +List<Nat>, gs: +List<Gid>,
          lgb: U32}
  SSplit{guess: +List<Nat>, rest: +List<Gid>, built: +List<Tree.Child>}
  SDone{tree: Maybe<Tree.Tree>}

# A parent waiting for one child. There is only one guess per node, so a
# failed child fails the whole rebuild instead of trying another guess.
type RF is Type:
  RbWait{fb: +List<F.Color>, guess: +List<Nat>, rest: +List<Gid>,
         built: +List<Tree.Child>}

def frame_fail(w: RF) -> RS:
  match w:
    case RbWait{+fb, +guess, rest, built}:
      SDone{None{}}

def frame_ok(t: Tree.Tree, w: RF) -> RS:
  match w:
    case RbWait{+fb, +guess, rest, built}:
      ch : Tree.Child = Tree.Child{fb, t}
      SSplit{guess, rest, ch <> built}

# A node whose search gave no usable guess is solved by the proven solver,
# so one bad node does not discard the whole tree. The subtree it returns is
# valid and optimal for the node's set, so the finished tree still passes the
# run-time check when the node's value was exact.
def kfall(+n: U32, +ids: +List<U32>, +G: +List<+List<Nat>>,
          +C: +List<+List<Nat>>) -> RS:
  SDone{SolveK.solve_k(G, words_of_ids(Nat.add(U32.to_nat(n), 1n), ids, C), 1n)}

# A usable cached guess goes straight to the split; otherwise one search.
def sth_next(useh: U32, +ids: +List<U32>, +n: U32, +g: U32, +beta: U32) -> RS:
  match useh:
    case 0:
      SSearch{ids, n, beta}
    case _:
      SGuess{ids, n, g}

def rb_step(+fuel: Nat, st: RS, stk: List<RF>, +c: U32, +gg: U32,
            +pmk: U32, +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
            p: Array<U32> & U32) -> Array<U32> & Maybe<Tree.Tree>:
  match fuel:
    case 0n:
      (a, _) = p
      (a, None{})
    case 1n+f:
      match st:
        case SNode{+ids, +n, e}:
          match n:
            case 0:
              (a, _) = p
              rb_step(f, SDone{None{}}, stk, c, gg, pmk, G, C,
                      Array.get(U32, a, 0))
            case 1:
              (a, _) = p
              +wf1 = Nat.add(U32.to_nat(n), 1n)
              rb_step(f, SDone{leaf_words(words_of_ids(wf1, ids, C))}, stk,
                      c, gg, pmk, G, C, Array.get(U32, a, 0))
            case 2:
              (a, _) = p
              +wf2 = Nat.add(U32.to_nat(n), 1n)
              rb_step(f, SDone{two_words(words_of_ids(wf2, ids, C), 3)}, stk,
                      c, gg, pmk, G, C, Array.get(U32, a, 0))
            case _:
              # Follow the best guess the search cached for this set; search
              # only when there is no usable exact entry.
              (a, _) = p
              rb_step(f, STH{ids, n, e}, stk, c, gg, pmk, G, C,
                      tt_hint(a, ids, n, c, gg))
        case STH{+ids, +n, +e}:
          (a, +pk) = p
          +val = U32.and(pk, 262143)
          +hp = U32.shrn(pk, 18n)
          +okv = U32.max(A.eq01(e, 0), A.eq01(val, e))
          +useh = U32.mul(U32.mul(A.nz(hp), A.nz(val)), okv)
          +beta = A.sel(A.nz(e), U32.inc(e),
                        A.sel(A.nz(val), U32.inc(val), U32.mul(n, U32.inc(n))))
          a1 = add_to(a, hcounter(c, gg), useh)
          rb_step(f, sth_next(useh, ids, n, U32.sub(hp, 1), beta), stk, c, gg,
                  pmk, G, C, Array.get(U32, a1, 0))
        case STT{+ids, +n}:
          (a, +e) = p
          +beta = A.sel(A.eq01(e, 0), U32.mul(n, U32.inc(n)), U32.inc(e))
          rb_step(f, SSearch{ids, n, beta}, stk, c, gg, pmk, G, C,
                  Array.get(U32, a, 0))
        case SSearch{+ids, +n, +beta}:
          (a, _) = p
          a0x = bump(a, vcounter(c, gg))
          a0 = add_to(a0x, bcounter(c, gg), A.ge01(n, 16))
          a1 = search_once(a0, ids, n, c, gg, pmk, beta)
          rb_step(f, SRead{ids, n, beta}, stk, c, gg, pmk, G, C,
                  Array.get(U32, a1, valcell(c, gg)))
        case SRead{+ids, +n, +beta}:
          (a, +v) = p
          rb_step(f, SHint{ids, n, beta, v}, stk, c, gg, pmk, G, C,
                  Array.get(U32, a, hintcell2(c, gg)))
        case SHint{+ids, +n, +beta, +v}:
          (a, +h) = p
          rb_step(f, SQ{ids, n, beta, v, h}, stk, c, gg, pmk, G, C,
                  Array.get(U32, a, H.qguesscell(c, gg)))
        case SQ{+ids, +n, +beta, +v, +h}:
          (a, +q) = p
          +g = A.sel(A.eq01(h, 4294967295), q, h)
          +bad = U32.max(A.eq01(g, 4294967295),
                         U32.max(A.ge01(v, beta), A.eq01(v, 0)))
          rb_step(f, SCheck{ids, n, beta, g, bad, v}, stk, c, gg, pmk, G,
                  C, Array.get(U32, a, 0))
        case SCheck{+ids, +n, +beta, +g, bad, +v}:
          match bad:
            case 0:
              (a, _) = p
              rb_step(f, SGuess{ids, n, g}, stk, c, gg, pmk, G, C,
                      Array.get(U32, a, 0))
            case _:
              (a, _) = p
              # A transposition entry can be stale (a hash collision on the
              # preferred slot). If the exact value it gave was too low the
              # search fails high; treat the entry as unavailable and search
              # once more with the loose n*(n+1). A missing hint or a fuel
              # failure is not retried, the caller falls back.
              +loose = U32.mul(n, U32.inc(n))
              +again = U32.and(A.ge01(v, beta), A.lt01(beta, loose))
              rb_step(f, SRetry{ids, n, loose, again}, stk, c, gg, pmk, G, C,
                      Array.get(U32, a, 0))
        case SRetry{+ids, +n, +loose, again}:
          match again:
            case 0:
              (a, _) = p
              a1 = bump(a, kcounter(c, gg))
              rb_step(f, kfall(n, ids, G, C), stk, c, gg, pmk, G, C,
                      Array.get(U32, a1, 0))
            case _:
              (a, _) = p
              rb_step(f, SSearch{ids, n, loose}, stk, c, gg, pmk, G, C,
                      Array.get(U32, a, 0))
        case SGuess{+ids, +n, +g}:
          (a, _) = p
          +gw = word_or_nil(guess_word(g, G))
          +okg = G.b2u(Nat.is_lt(U32.to_nat(g), len_words(G)))
          rb_step(f, SExist{ids, n, g, gw, okg}, stk, c, gg, pmk, G, C,
                  Array.get(U32, a, 0))
        case SExist{+ids, +n, +g, +gw, okg}:
          match okg:
            case 0:
              (a, _) = p
              a1 = bump(a, kcounter(c, gg))
              rb_step(f, kfall(n, ids, G, C), stk, c, gg, pmk, G, C,
                      Array.get(U32, a1, 0))
            case _:
              (a, _) = p
              +wf = Nat.add(U32.to_nat(n), 1n)
              +gs = groups_build_ids(gw, words_of_ids(wf, ids, C), ids, Nil{})
              +lgb = G.b2u(lengths_below(n, gs))
              rb_step(f, SGroups{ids, n, gw, gs, lgb}, stk, c, gg, pmk, G,
                      C, Array.get(U32, a, 0))
        case SGroups{+ids, +n, +gw, +gs, lgb}:
          match lgb:
            case 0:
              (a, _) = p
              a1 = bump(a, kcounter(c, gg))
              rb_step(f, kfall(n, ids, G, C), stk, c, gg, pmk, G, C,
                      Array.get(U32, a1, 0))
            case _:
              (a, _) = p
              a1 = bump(a, gcounter(c, gg))
              rb_step(f, SSplit{gw, gs, Nil{}}, stk, c, gg, pmk, G, C,
                      Array.get(U32, a1, 0))
        case SSplit{+guess, rest, +built}:
          match rest:
            case Nil{}:
              (a, _) = p
              rb_step(f, SDone{Some{Tree.Node{guess, built}}}, stk, c, gg,
                      pmk, G, C, Array.get(U32, a, 0))
            case Con{gp, more}:
              match gp:
                case Gid{+fb, +gids}:
                  (a, _) = p
                  w : RF = RbWait{fb, guess, more, built}
                  rb_step(f, SNode{gids, len_u32(gids), 0}, w <> stk, c, gg,
                          pmk, G, C, Array.get(U32, a, 0))
        case SDone{tree}:
          match tree:
            case None{}:
              match stk:
                case Nil{}:
                  (a, _) = p
                  (a, None{})
                case Con{w, rest_stk}:
                  (a, _) = p
                  rb_step(f, frame_fail(w), rest_stk, c, gg, pmk, G, C,
                          Array.get(U32, a, 0))
            case Some{+t}:
              match stk:
                case Nil{}:
                  (a, _) = p
                  (a, Some{t})
                case Con{w, rest_stk}:
                  (a, _) = p
                  rb_step(f, frame_ok(t, w), rest_stk, c, gg, pmk, G, C,
                          Array.get(U32, a, 0))

# -------------------------------------------------------------------- root ---

def root_ids_go(+fuel: Nat, a: Array<U32>, +i: U32) -> Array<U32>:
  match fuel:
    case 0n:
      a
    case 1n+f:
      root_ids_go(f, Array.set(U32, a, i, i), U32.inc(i))

def root_ids(a: Array<U32>, +c: U32) -> Array<U32>:
  root_ids_go(U32.to_nat(c), a, 0)

def root_ids_list_go(+fuel: Nat, +i: U32) -> +List<U32>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+f:
      i <> root_ids_list_go(f, U32.inc(i))

def root_ids_list(+c: U32) -> +List<U32>:
  root_ids_list_go(U32.to_nat(c), 0)

# b is the root's exact value from the driver (the solve's result); the top
# state uses b + 1 as beta.
def rebuild(a: Array<U32>, +c: U32, +gg: U32, +pmk: U32, +b: U32,
            +G: +List<+List<Nat>>, +C: +List<+List<Nat>>) ->
            Array<U32> & Maybe<Tree.Tree>:
  a1 = root_ids(a, c)
  a2 = Array.set(U32, a1, vcounter(c, gg), 0)
  a3a = Array.set(U32, a2, gcounter(c, gg), 0)
  a3b = Array.set(U32, a3a, hcounter(c, gg), 0)
  a3c = Array.set(U32, a3b, bcounter(c, gg), 0)
  a3 = Array.set(U32, a3c, kcounter(c, gg), 0)
  rb_step(Nat.add(Nat.mul(U32.to_nat(c), 1000000n), 10000000n),
          SNode{root_ids_list(c), c, b}, Nil{}, c, gg, pmk, G, C,
          Array.get(U32, a3, 0))
