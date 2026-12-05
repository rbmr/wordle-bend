# Tree rebuild after the value search.
#
# For a candidate set S the rebuild tries at most eight guesses: the best-guess
# hint first, then the first candidates of S in order. The classes are exactly
# `Groups.groups_build` of the main solver, carrying each candidate's id beside
# its word (candidates equal to the guess are dropped there). A guess is kept
# only when every class is shorter than S and the set plus the exact class
# values fits the budget. Each class is then rebuilt with its exact value as
# its own budget.
#
# The hint is the guess the value search recorded when it lowered a node's
# value below beta. When the search was cut by a beta equal to the node's value
# it records no hint; the root then uses the guess the greedy pass chose, which
# is the same best-guess hint one step earlier.
#
# Any failure returns None and the caller falls back, so the fast path never
# needs a proof for the choices made here.
#
# The control flow is one self-recursive state machine with an explicit stack,
# because Bend has no mutual recursion and no forward references. Every phase
# ends with one array read, so the read pair is a parameter of the next step.
import Base
import ./geo.bend as G
import ./sec.bend as S
import ./engine.bend as E
import ./arith.bend as A
import ./greedy.bend as Gg
import ../feedback.bend as F
import ../groups.bend as Gr
import ../tree.bend as Tree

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

# --------------------------------------------------------------- guesses -----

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

# The first k words of a word list, in order.
def words_prefix(+fuel: Nat, +k: Nat,
                 +ws: +List<+List<Nat>>) -> List<+List<Nat>>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+f:
      match k:
        case 0n:
          Nil{}
        case 1n+j:
          match ws:
            case Nil{}:
              Nil{}
            case Con{+w, t}:
              w <> words_prefix(f, j, t)

def prepend_hint(m: Maybe<+List<Nat>>, ws: List<+List<Nat>>) ->
                 List<+List<Nat>>:
  match m:
    case None{}:
      ws
    case Some{+w}:
      w <> ws

# The first two hints, then candidates of S in order; at most eight guesses.
def hid(+x: U32) -> U32:
  match x:
    case 65535:
      4294967295
    case _:
      x

def two_hints(h2: U32, +h1: U32, +ws: +List<+List<Nat>>,
              +G: +List<+List<Nat>>, +fuel: Nat) -> List<+List<Nat>>:
  match h2:
    case 4294967295:
      prepend_hint(guess_word(h1, G), words_prefix(fuel, 10n, ws))
    case _:
      prepend_hint(guess_word(h1, G),
                   prepend_hint(guess_word(h2, G),
                                words_prefix(fuel, 9n, ws)))

def guess_list(+fuel: Nat, +packed: U32, +ws: +List<+List<Nat>>,
               +G: +List<+List<Nat>>) -> List<+List<Nat>>:
  two_hints(hid(U32.shrn(packed, 16n)), hid(U32.and(packed, 65535)), ws, G,
            fuel)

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

# |S| = 2: guess the first word and keep one child for the second.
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

def packcell(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 759)

def eval_read_hint(p: Array<U32> & U32, +v: U32, +c: U32,
                   +gg: U32) -> Array<U32>:
  (a, +h) = p
  a1 = Array.set(U32, a, valcell(c, gg), v)
  Array.set(U32, a1, hintcell2(c, gg), h)

def eval_read_val(p: Array<U32> & U32, +c: U32, +gg: U32) -> Array<U32>:
  (a, +v) = p
  eval_read_hint(Array.get(U32, a, G.hintcell(0, c, gg)), v, c, gg)

# When the search took its value from the transposition table it records no
# hint in hintcell; the hint sits beside the TT entry's witness copy. Read it
# back there (a wrong hint only makes the rebuild try a useless guess).
def fix5(p: Array<U32> & U32, +c: U32, +gg: U32) -> Array<U32>:
  (a, +h) = p
  Array.set(U32, a, hintcell2(c, gg), h)

def fix4(p: Array<U32> & U32, +n: U32, +c: U32, +gg: U32) -> Array<U32>:
  (a, +wo) = p
  match wo:
    case 0:
      a
    case _:
      fix5(Array.get(U32, a,
                     U32.add(U32.add(G.off_wit(c, gg), U32.sub(wo, 1)), n)),
            c, gg)

def fix3(p: Array<U32> & U32, +n: U32, +c: U32, +gg: U32) -> Array<U32>:
  (a, +h1) = p
  +base = U32.add(G.off_tt(c, gg),
                  U32.mul(U32.and(U32.or(h1, 1), U32.sub(G.ttb(), 1)), 8))
  fix4(Array.get(U32, a, U32.add(base, 7)), n, c, gg)

def fix2(p: Array<U32> & U32, +n: U32, +c: U32, +gg: U32) -> Array<U32>:
  (a, +cur) = p
  match cur:
    case 4294967295:
      fix3(Array.get(U32, a, E.hsh1(0, c, gg)), n, c, gg)
    case _:
      a

def fix_tt_hint(a: Array<U32>, +n: U32, +c: U32, +gg: U32) -> Array<U32>:
  fix2(Array.get(U32, a, hintcell2(c, gg)), n, c, gg)

# Invalidate the TT entry of the current set, so a repeated search evaluates it
# instead of taking a hit that carries no usable hint.
def drop1(p: Array<U32> & U32, +c: U32, +gg: U32) -> Array<U32>:
  (a, +h1) = p
  +base = U32.add(G.off_tt(c, gg),
                  U32.mul(U32.and(U32.or(h1, 1), U32.sub(G.ttb(), 1)), 8))
  Array.set(U32, a, U32.add(base, 4), 0)

def drop_key(a: Array<U32>, +c: U32, +gg: U32) -> Array<U32>:
  drop1(Array.get(U32, a, E.hsh1(0, c, gg)), c, gg)

# Run the value search on one candidate set at depth 0 with no useful cut and
# leave its value in valcell and its hint in hintcell2.
def search_once(a: Array<U32>, +ids: +List<U32>, +n: U32, +c: U32, +gg: U32,
                +pmk: U32, +beta: U32) -> Array<U32>:
  +sb = S.set_at(0, c, gg)
  a1 = set_ids(ids, a, sb, c, gg)
  a2 = S.hset(a1, sb, n, E.hsh1(0, c, gg), E.hsh2(0, c, gg), c, gg)
  a3 = Array.set(U32, a2, E.pr_flag(c, gg), 0)
  a4 = Array.set(U32, a3, E.cell_val(c, gg), 0)
  a5 = E.step(search_fuel(c, gg), c, gg, 0, 0, sb, n, beta, pmk, 0, beta, 0, 0,
              0, 0, 4294967295, 0, 0, 64, 0, 0, 0, 0, 0, beta,
              U32.mul(gg, 1024), 0, 0, 0, 0, 0, Nil{}, Array.get(U32, a4, 0))
  eval_read_val(Array.get(U32, a5, E.cell_val(c, gg)), c, gg)

# A search that took a hintless TT hit is repeated once with the entry dropped,
# so the second search really scans guesses and records a hint.
def retry_hint(p: Array<U32> & U32, +ids: +List<U32>, +n: U32, +c: U32,
               +gg: U32, +pmk: U32, +beta: U32) -> Array<U32>:
  (a, +h) = p
  match h:
    case 4294967295:
      search_once(drop_key(a, c, gg), ids, n, c, gg, pmk, beta)
    case _:
      a

# Read the transposition entry of the current set when it exists: its value is
# the one the search that produced the parent's split used, and its witness
# copy holds that search's hint. A hit is accepted on the key and the set size;
# a wrong entry only makes a later check fail and the caller fall back.
def setup_set(a: Array<U32>, ids: +List<U32>, +n: U32, +c: U32,
              +gg: U32) -> Array<U32>:
  +sb = S.set_at(0, c, gg)
  a1 = set_ids(ids, a, sb, c, gg)
  S.hset(a1, sb, n, E.hsh1(0, c, gg), E.hsh2(0, c, gg), c, gg)

def ttc6(p: Array<U32> & U32, +val: U32, +c: U32, +gg: U32) ->
         Array<U32> & U32:
  (a, +h) = p
  a1 = Array.set(U32, a, valcell(c, gg), val)
  (Array.set(U32, a1, hintcell2(c, gg), h), 1)

def ttc5(p: Array<U32> & U32, +val: U32, +n: U32, +c: U32, +gg: U32) ->
         Array<U32> & U32:
  (a, +wo) = p
  match wo:
    case 0:
      (Array.set(U32, a, valcell(c, gg), val), 1)
    case _:
      ttc6(Array.get(U32, a,
                     U32.add(U32.add(G.off_wit(c, gg), U32.sub(wo, 1)), n)),
           val, c, gg)

def ttc4(okn: Bool, a: Array<U32>, +base: U32, +val: U32, +n: U32, +c: U32,
         +gg: U32) -> Array<U32> & U32:
  match okn:
    case True{}:
      ttc5(Array.get(U32, a, U32.add(base, 7)), val, n, c, gg)
    case False{}:
      (a, 0)

def ttc3(p: Array<U32> & U32, +base: U32, +n: U32, +c: U32,
         +gg: U32) -> Array<U32> & U32:
  (a, +pk) = p
  +val = U32.and(pk, 262143)
  ttc4(Nat.is_eq(U32.to_nat(U32.shrn(pk, 19n)), U32.to_nat(n)), a, base, val,
       n, c, gg)

def ttc2(ok1: Bool, a: Array<U32>, +base: U32, +n: U32, +c: U32,
         +gg: U32) -> Array<U32> & U32:
  match ok1:
    case True{}:
      ttc3(Array.get(U32, a, U32.add(base, 6)), base, n, c, gg)
    case False{}:
      (a, 0)

def ttc1b(p: Array<U32> & U32, +want: U32, +base: U32, +n: U32, +c: U32,
          +gg: U32) -> Array<U32> & U32:
  (a, +k1) = p
  ttc2(Nat.is_eq(U32.to_nat(k1), U32.to_nat(want)), a, base, n, c, gg)

def ttc1(p: Array<U32> & U32, +n: U32, +c: U32, +gg: U32) ->
         Array<U32> & U32:
  (a, +h1) = p
  +want = U32.or(h1, 1)
  +base = U32.add(G.off_tt(c, gg),
                  U32.mul(U32.and(want, U32.sub(G.ttb(), 1)), 8))
  ttc1b(Array.get(U32, a, U32.add(base, 4)), want, base, n, c, gg)

def tt_try(a: Array<U32>, +n: U32, +c: U32, +gg: U32) -> Array<U32> & U32:
  ttc1(Array.get(U32, a, E.hsh1(0, c, gg)), n, c, gg)

def eval_after(p: Array<U32> & U32, +ids: +List<U32>, +n: U32, +c: U32,
               +gg: U32, +pmk: U32, +beta: U32) -> Array<U32>:
  (a, +hit) = p
  match hit:
    case 1:
      a
    case _:
      search_once(a, ids, n, c, gg, pmk, beta)

# Read the greedy pass's chosen guess id.
def gh_read(a: Array<U32>, +c: U32, +gg: U32) -> Array<U32> & U32:
  Array.get(U32, a, U32.add(G.off_qgen(c, gg), 748))

# Run the greedy pass on this candidate set (its ids are copied to set[0]).
def greedy_fill(a: Array<U32>, +ids: +List<U32>, +n: U32, +c: U32,
                +gg: U32) -> Array<U32>:
  +sb = S.set_at(0, c, gg)
  Gg.greedy(set_ids(ids, a, sb, c, gg), c, gg, n)

# Pack the search hint and the greedy hint into one cell: low 16 bits first,
# high 16 bits second, 0xFFFF when absent (guess ids stay below 65535).
def pack2(p: Array<U32> & U32, +g: U32, +cell: U32) -> Array<U32>:
  (a, +h) = p
  Array.set(U32, a, cell,
            U32.or(U32.and(h, 65535), U32.shln(U32.and(g, 65535), 16n)))

def pack1(p: Array<U32> & U32, +cell: U32, +hcell: U32) -> Array<U32>:
  (a, +g) = p
  pack2(Array.get(U32, a, hcell), g, cell)

# Exact value and hint of one candidate set. The transposition entry may hold
# only a bound from an earlier beta cut, so it is dropped and the search really
# evaluates this set with a beta above every possible value.
def eval_ids(a: Array<U32>, +ids: +List<U32>, +n: U32, +c: U32, +gg: U32,
             +pmk: U32, +beta: U32) -> Array<U32>:
  a1 = setup_set(a, ids, n, c, gg)
  a2 = search_once(drop_key(a1, c, gg), ids, n, c, gg, pmk, beta)
  pack1(gh_read(greedy_fill(a2, ids, n, c, gg), c, gg), packcell(c, gg),
        hintcell2(c, gg))

# ---------------------------------------------------------------- counters ---

def vcounter(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 746)

def gcounter(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 747)

def bump_read(p: Array<U32> & U32, +cell: U32) -> Array<U32>:
  (a, +v) = p
  Array.set(U32, a, cell, U32.inc(v))

def bump(a: Array<U32>, +cell: U32) -> Array<U32>:
  bump_read(Array.get(U32, a, cell), cell)

def count_c(p: Array<U32> & U32, +v1: U32, +c: U32, +gg: U32) -> String:
  (a, +v2) = p
  "rebuild searches " ++ U32.show(v1) ++ " guesses " ++ U32.show(v2)

def count_b(p: Array<U32> & U32, +v1: U32, +c: U32, +gg: U32) -> String:
  (a, +v2) = p
  count_c(Array.get(U32, a, gcounter(c, gg)), v1, c, gg)

def count_line(a: Array<U32>, +c: U32, +gg: U32) -> String:
  count_b(Array.get(U32, a, vcounter(c, gg)), 0, c, gg)

# The value search answers small sets from its quick in-set bound, which is
# exact for 2n-1 (all singleton classes) or 2n (one pair) but carries no hint.
# Find an in-set guess with that partition and use it as the hint.
def pick_id(ok: Bool, +id: U32, +acc: U32) -> U32:
  match ok:
    case True{}:
      id
    case False{}:
      acc

def find_go(+fuel: Nat, +aws: +List<+List<Nat>>, +aids: +List<U32>,
            +cws: +List<+List<Nat>>, +cids: +List<U32>, +lim: U32,
            +C: +List<+List<Nat>>, acc: U32) -> U32:
  match fuel:
    case 0n:
      acc
    case 1n+f:
      match cws:
        case Nil{}:
          acc
        case Con{+g, wta}:
          match cids:
            case Nil{}:
              acc
            case Con{id, ita}:
              +gs = groups_build_ids(g, aws, aids, Nil{})
              find_go(f, aws, aids, wta, ita, lim, C,
                      pick_id(lengths_below(U32.inc(lim), gs), id, acc))

def read_c2g(p: Array<U32> & U32, +c: U32, +gg: U32) -> Array<U32>:
  (a, +gi) = p
  Array.set(U32, a, hintcell2(c, gg), gi)

def on_id(id: U32, a: Array<U32>, +c: U32, +gg: U32) -> Array<U32>:
  match id:
    case 4294967295:
      a
    case _:
      read_c2g(Array.get(U32, a, U32.add(G.off_c2g(c, gg), id)), c, gg)

def find_set(a: Array<U32>, +gids: +List<U32>, +lim: U32,
             +C: +List<+List<Nat>>, +c: U32, +gg: U32) -> Array<U32>:
  +n = len_u32(gids)
  +wf = Nat.add(U32.to_nat(n), 1n)
  +ws = words_of_ids(wf, gids, C)
  on_id(find_go(wf, ws, gids, ws, gids, lim, C, 4294967295), a, c, gg)

def on_v2(eq2: Bool, a: Array<U32>, +gids: +List<U32>,
          +C: +List<+List<Nat>>, +c: U32, +gg: U32) -> Array<U32>:
  match eq2:
    case True{}:
      find_set(a, gids, 2, C, c, gg)
    case False{}:
      a

def on_val(eq1: Bool, a: Array<U32>, +val: U32, +gids: +List<U32>,
           +v2: U32, +C: +List<+List<Nat>>, +c: U32, +gg: U32) -> Array<U32>:
  match eq1:
    case True{}:
      find_set(a, gids, 1, C, c, gg)
    case False{}:
      on_v2(Nat.is_eq(U32.to_nat(val), U32.to_nat(v2)), a, gids, C, c, gg)

def on_small(small: Bool, a: Array<U32>, +val: U32, +gids: +List<U32>,
             +cls: U32, +v1: U32, +v2: U32, +C: +List<+List<Nat>>, +c: U32,
             +gg: U32) -> Array<U32>:
  match small:
    case True{}:
      on_val(Nat.is_eq(U32.to_nat(val), U32.to_nat(v1)), a, val, gids, v2, C,
             c, gg)
    case False{}:
      a

def maybe_split(a: Array<U32>, +val: U32, +gids: +List<U32>, +cls: U32,
                +C: +List<+List<Nat>>, +c: U32, +gg: U32) -> Array<U32>:
  +v1 = U32.sub(U32.mul(2, cls), 1)
  +v2 = U32.mul(2, cls)
  on_small(Nat.is_lt(U32.to_nat(cls), 16n), a, val, gids, cls, v1, v2, C, c,
           gg)

def split_or(p: Array<U32> & U32, +val: U32, +gids: +List<U32>, +cls: U32,
             +C: +List<+List<Nat>>, +c: U32, +gg: U32) -> Array<U32>:
  (a, +h) = p
  match h:
    case 4294967295:
      maybe_split(a, val, gids, cls, C, c, gg)
    case _:
      a

# -------------------------------------------------------------- evaluated ---

# One class with its exact value and the hint its search recorded.
type Ev is Data:
  Ev{fb: +List<F.Color>, ids: +List<U32>, val: U32, hint: U32}

def ev_sum(+es: +List<Ev>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{e, rest}:
      match e:
        case Ev{fb, ids, val, hint}:
          Nat.add(U32.to_nat(val), ev_sum(rest))

# ----------------------------------------------------------- state machine ---

type RS is Type:
  SNode{ids: +List<U32>, n: U32, b: U32, hint: U32}
  SGuess{ids: +List<U32>, n: U32, b: U32, next: List<+List<Nat>>}
  STry{ids: +List<U32>, n: U32, b: U32, guess: +List<Nat>,
       next: List<+List<Nat>>, rest: +List<Gid>, done: +List<Ev>}
  SVal{ids: +List<U32>, n: U32, b: U32, guess: +List<Nat>,
       next: List<+List<Nat>>, rest: +List<Gid>, done: +List<Ev>,
       gfb: +List<F.Color>, gids: +List<U32>, cls: U32}
  SHint{ids: +List<U32>, n: U32, b: U32, guess: +List<Nat>,
        next: List<+List<Nat>>, rest: +List<Gid>, done: +List<Ev>,
        gfb: +List<F.Color>, gids: +List<U32>, cls: U32, val: U32}
  SKids{ids: +List<U32>, n: U32, b: U32, guess: +List<Nat>,
        next: List<+List<Nat>>, rest: +List<Ev>, built: +List<Tree.Child>}
  SDone{tree: Maybe<Tree.Tree>}

# A parent waiting for one child: on success the child is added to `built`; on
# failure the parent abandons this guess and moves to `next`.
type RF is Type:
  RbWait{fb: +List<F.Color>, ids: +List<U32>, n: U32, b: U32,
         guess: +List<Nat>, next: List<+List<Nat>>, rest: +List<Ev>,
         built: +List<Tree.Child>}

def progress_state(ids: +List<U32>, +n: U32, +b: U32, guess: +List<Nat>,
                   next: List<+List<Nat>>, +gs: +List<Gid>,
                   ok: Bool) -> RS:
  match ok:
    case True{}:
      STry{ids, n, b, guess, next, gs, Nil{}}
    case False{}:
      SGuess{ids, n, b, next}

def fit_state(ids: +List<U32>, +n: U32, +b: U32, guess: +List<Nat>,
              next: List<+List<Nat>>, +es: +List<Ev>,
              fits: Bool) -> RS:
  match fits:
    case True{}:
      SKids{ids, n, b, guess, next, es, Nil{}}
    case False{}:
      SGuess{ids, n, b, next}

def frame_fail(w: RF) -> RS:
  match w:
    case RbWait{+fb, +ids, n, b, +guess, next, rest, built}:
      SGuess{ids, n, b, next}

def frame_ok(t: Tree.Tree, w: RF) -> RS:
  match w:
    case RbWait{+fb, +ids, n, b, +guess, next, rest, built}:
      ch : Tree.Child = Tree.Child{fb, t}
      SKids{ids, n, b, guess, next, rest, ch <> built}

def rb_step(+fuel: Nat, st: RS, stk: List<RF>, +c: U32, +gg: U32,
            +pmk: U32, +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
            p: Array<U32> & U32) -> Array<U32> & Maybe<Tree.Tree>:
  match fuel:
    case 0n:
      (a, _) = p
      (a, None{})
    case 1n+f:
      match st:
        case SNode{+ids, +n, +b, hint}:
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
              rb_step(f,
                      SDone{two_words(words_of_ids(wf2, ids, C), b)}, stk,
                      c, gg, pmk, G, C, Array.get(U32, a, 0))
            case _:
              (a, _) = p
              +wf = Nat.add(U32.to_nat(n), 1n)
              gl = guess_list(wf, hint, words_of_ids(wf, ids, C), G)
              rb_step(f, SGuess{ids, n, b, gl}, stk, c, gg, pmk, G, C,
                      Array.get(U32, a, 0))
        case SGuess{+ids, +n, +b, next}:
          match next:
            case Nil{}:
              (a, _) = p
              rb_step(f, SDone{None{}}, stk, c, gg, pmk, G, C,
                      Array.get(U32, a, 0))
            case Con{+g, more}:
              (a, _) = p
              a0 = bump(a, gcounter(c, gg))
              +wf = Nat.add(U32.to_nat(n), 1n)
              +gs = groups_build_ids(g, words_of_ids(wf, ids, C), ids, Nil{})
              rb_step(f, progress_state(ids, n, b, g, more, gs,
                                        lengths_below(n, gs)),
                      stk, c, gg, pmk, G, C, Array.get(U32, a0, 0))
        case STry{+ids, +n, +b, +guess, next, rest, +done}:
          match rest:
            case Nil{}:
              (a, _) = p
              +tot = Nat.add(U32.to_nat(n), ev_sum(done))
              rb_step(f, fit_state(ids, n, b, guess, next, done,
                                   Nat.is_le(tot, U32.to_nat(b))),
                      stk, c, gg, pmk, G, C, Array.get(U32, a, 0))
            case Con{gp, more}:
              match gp:
                case Gid{+gfb, +gids}:
                  match gids:
                    case Con{_, Nil{}}:
                      (a, _) = p
                      ev : Ev = Ev{gfb, gids, 1, 4294967295}
                      rb_step(f, STry{ids, n, b, guess, next, more,
                                      ev <> done},
                              stk, c, gg, pmk, G, C, Array.get(U32, a, 0))
                    case Con{_, Con{_, Nil{}}}:
                      (a, _) = p
                      ev : Ev = Ev{gfb, gids, 3, 4294967295}
                      rb_step(f, STry{ids, n, b, guess, next, more,
                                      ev <> done},
                              stk, c, gg, pmk, G, C, Array.get(U32, a, 0))
                    case _:
                      (a, _) = p
                      +cls = len_u32(gids)
                      +beta = U32.mul(cls, U32.inc(cls))
                      a0 = bump(a, vcounter(c, gg))
                      a1 = eval_ids(a0, gids, cls, c, gg, pmk, beta)
                      rb_step(f, SVal{ids, n, b, guess, next, more, done, gfb,
                                      gids, cls}, stk, c, gg, pmk, G, C,
                              Array.get(U32, a1, valcell(c, gg)))
        case SVal{+ids, +n, +b, +guess, next, rest, +done, +gfb, +gids, +cls}:
          (a, +v) = p
          +vv = U32.max(v, U32.mul(A.eq01(v, 0), 4294967295))
          a1 = split_or(Array.get(U32, a, hintcell2(c, gg)), vv, gids, cls, C,
                        c, gg)
          rb_step(f, SHint{ids, n, b, guess, next, rest, done, gfb, gids, cls,
                           v},
                  stk, c, gg, pmk, G, C,
                  Array.get(U32, a1, packcell(c, gg)))
        case SHint{+ids, +n, +b, +guess, next, rest, +done, +gfb, +gids, +cls,
                   +val}:
          (a, +h) = p
          ev : Ev = Ev{gfb, gids, val, h}
          rb_step(f, STry{ids, n, b, guess, next, rest, ev <> done}, stk, c,
                  gg, pmk, G, C, Array.get(U32, a, 0))
        case SKids{+ids, +n, +b, +guess, next, rest, +built}:
          match rest:
            case Nil{}:
              (a, _) = p
              rb_step(f, SDone{Some{Tree.Node{guess, built}}}, stk, c, gg,
                      pmk, G, C, Array.get(U32, a, 0))
            case Con{e, more}:
              match e:
                case Ev{+gfb, +gids, +val, +hint}:
                  (a, _) = p
                  w : RF = RbWait{gfb, ids, n, b, guess, next, more, built}
                  rb_step(f, SNode{gids, len_u32(gids), val, hint}, w <> stk,
                          c, gg, pmk, G, C, Array.get(U32, a, 0))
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

# Root guess chosen by the greedy pass (greedy.bend writes it here).
def rootgcell(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 748)

def pick_hint(+h: U32, +g: U32) -> U32:
  match h:
    case 4294967295:
      g
    case _:
      h

def start_from(p: Array<U32> & U32, +h: U32, +ids: +List<U32>, +c: U32,
               +gg: U32, +pmk: U32, +b: U32, +G: +List<+List<Nat>>,
               +C: +List<+List<Nat>>) -> Array<U32> & Maybe<Tree.Tree>:
  (a, +g0) = p
  +h2 = pick_hint(g0, h)
  +hp = U32.or(U32.and(h2, 65535), U32.shln(U32.and(h, 65535), 16n))
  rb_step(Nat.add(Nat.mul(U32.to_nat(c), 1000000n), 10000000n),
          SNode{ids, len_u32(ids), b, hp}, Nil{}, c, gg, pmk, G, C,
          Array.get(U32, a, 0))

def rebuild_hint(p: Array<U32> & U32, +ids: +List<U32>, +c: U32, +gg: U32,
                 +pmk: U32, +b: U32, +G: +List<+List<Nat>>,
                 +C: +List<+List<Nat>>) -> Array<U32> & Maybe<Tree.Tree>:
  (a, +h) = p
  start_from(Array.get(U32, a, rootgcell(c, gg)), h, ids, c, gg, pmk, b, G, C)

def rebuild(a: Array<U32>, +c: U32, +gg: U32, +pmk: U32, +b: U32,
            +G: +List<+List<Nat>>, +C: +List<+List<Nat>>) ->
            Array<U32> & Maybe<Tree.Tree>:
  a1 = root_ids(a, c)
  a2 = Array.set(U32, a1, vcounter(c, gg), 0)
  a3 = Array.set(U32, a2, gcounter(c, gg), 0)
  rebuild_hint(Array.get(U32, a3, G.hintcell(0, c, gg)), root_ids_list(c), c,
               gg, pmk, b, G, C)
