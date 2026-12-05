# Tree rebuild after the value search.
#
# The rebuild walks the candidate sets of the search instead of pruning them.
# For a set it tries the best-guess hint recorded by the value search, then the
# first candidate words of the set. For each guess it splits the set, evaluates
# every class with the value search (so the TT is reused), and keeps the first
# guess whose exact class values fit the budget. It never needs a proof: any
# wrong choice only makes it return None, and the caller falls back.
#
# The control flow is one self-recursive state machine with an explicit stack,
# because Bend has no mutual recursion and no forward references. Every phase
# ends with one array read, so the read pair is a parameter of the next step.
import Base
import ./geo.bend as G
import ./arith.bend as A
import ./sec.bend as S
import ./engine.bend as E
import ./p12.bend as P
import ../feedback.bend as F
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

# ------------------------------------------------------------- feedback ------

def color_digit(c: F.Color) -> Nat:
  match c:
    case F.Gray{}:
      0n
    case F.Yellow{}:
      2n
    case F.Green{}:
      1n

# Base-3 response code, position 0 least significant; all green is 121.
def fb_code(+fb: +List<F.Color>) -> Nat:
  match fb:
    case Nil{}:
      0n
    case Con{h, t}:
      Nat.add(color_digit(h), Nat.mul(3n, fb_code(t)))

def is_green_code(code: Nat) -> Bool:
  Nat.is_eq(code, 121n)

# ----------------------------------------------------------------- groups ----

type Grp is Data:
  Grp{fb: +List<F.Color>, ids: +List<U32>, code: Nat}

type EGrp is Data:
  EGrp{ids: +List<U32>, val: U32, hint: U32, code: Nat}

# Insert one candidate into the group with the same feedback; first-seen order
# decides the child order. One phase machine, because add/keep are mutually
# exclusive and Bend has no mutual recursion.
def add_go(+fuel: Nat, phase: U32, gs: List<Grp>, +fb: +List<F.Color>,
           +code: Nat, +id: U32, gfb: +List<F.Color>, gids: +List<U32>,
           +gcode: Nat) -> List<Grp>:
  match fuel:
    case 0n:
      gs
    case 1n+f:
      match phase:
        case 0:
          match gs:
            case Nil{}:
              Grp{fb, id <> Nil{}, code} <> Nil{}
            case Con{g, rest}:
              match g:
                case Grp{+gfb, gi, +gc}:
                  +same = G.b2u(Nat.is_eq(gc, code))
                  add_go(f, A.sel(same, 1, 2), rest, fb, code, id, gfb, gi,
                         gc)
        case 1:
          Grp{fb, id <> gids, gcode} <> gs
        case _:
          Grp{gfb, gids, gcode} <> add_go(f, 0, gs, fb, code, id, Nil{},
                                          Nil{}, 0n)

def add_id(gs: List<Grp>, +nfb: +List<F.Color>, +ncode: Nat,
           +nid: U32) -> List<Grp>:
  add_go(1000000n, 0, gs, nfb, ncode, nid, Nil{}, Nil{}, 0n)

def split_head(m: Maybe<+List<Nat>>, +guess: +List<Nat>, id: U32,
               rest_gs: List<Grp>) -> List<Grp>:
  match m:
    case None{}:
      rest_gs
    case Some{+w}:
      +fb = F.feedback(guess, w)
      add_id(rest_gs, fb, fb_code(fb), id)

def split_ids(ids: +List<U32>, +guess: +List<Nat>, +C: +List<+List<Nat>>) -> List<Grp>:
  match ids:
    case Nil{}:
      Nil{}
    case Con{+id, rest}:
      rest_gs = split_ids(rest, guess, C)
      split_head(word_of_id(id, C), guess, id, rest_gs)

# ------------------------------------------------------------------ lists ----

def len_u32(ids: +List<U32>) -> U32:
  match ids:
    case Nil{}:
      0
    case Con{_, t}:
      U32.inc(len_u32(t))

def len_nat(ids: +List<U32>) -> Nat:
  match ids:
    case Nil{}:
      0n
    case Con{_, t}:
      1n+len_nat(t)

def words_take_head(m: Maybe<+List<Nat>>, rest: List<+List<Nat>>) -> List<+List<Nat>>:
  match m:
    case None{}:
      rest
    case Some{+w}:
      w <> rest

def words_take(+fuel: Nat, ids: +List<U32>, +C: +List<+List<Nat>>) -> List<+List<Nat>>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+f:
      match ids:
        case Nil{}:
          Nil{}
        case Con{id, t}:
          rest = words_take(f, t, C)
          words_take_head(word_of_id(id, C), rest)

def take_words(+fuel: Nat, ws: List<+List<Nat>>) -> List<+List<Nat>>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+f:
      match ws:
        case Nil{}:
          Nil{}
        case Con{w, t}:
          w <> take_words(f, t)

def app_words(xs: List<+List<Nat>>, ys: List<+List<Nat>>) ->
              List<+List<Nat>>:
  match xs:
    case Nil{}:
      ys
    case Con{w, t}:
      w <> app_words(t, ys)

def len_words_local(+ws: +List<+List<Nat>>) -> Nat:
  match ws:
    case Nil{}:
      0n
    case Con{_, +t}:
      1n+len_words_local(t)

def member_nat(+code: Nat, +seen: +List<Nat>) -> Bool:
  match seen:
    case Nil{}:
      False{}
    case Con{h, t}:
      F.Bool.case(Bool, Nat.is_eq(code, h), True{}, member_nat(code, t))

def code_or(m: Maybe<+List<Nat>>, +guess: +List<Nat>) -> Nat:
  match m:
    case None{}:
      999n
    case Some{+w}:
      fb_code(F.feedback(guess, w))

def distinct_go(+fuel: Nat, phase: U32, ids: +List<U32>,
                +guess: +List<Nat>, +C: +List<+List<Nat>>, +seen: +List<Nat>,
                +t: U32, +code: Nat) -> U32:
  match fuel:
    case 0n:
      t
    case 1n+f:
      match phase:
        case 0:
          match ids:
            case Nil{}:
              t
            case Con{id, rest}:
              +c0 = code_or(word_of_id(id, C), guess)
              distinct_go(f, 1, rest, guess, C, seen, t, c0)
        case 1:
          +bad = G.b2u(Nat.is_eq(code, 999n))
          distinct_go(f, A.sel(bad, 0, 2), ids, guess, C, seen, t, code)
        case 2:
          +mem = G.b2u(member_nat(code, seen))
          distinct_go(f, A.sel(mem, 3, 4), ids, guess, C, seen, t, code)
        case 3:
          distinct_go(f, 0, ids, guess, C, seen, t, 0n)
        case _:
          distinct_go(f, 0, ids, guess, C, code <> seen, U32.inc(t), 0n)

def split_count(+guess: +List<Nat>, +ids: +List<U32>,
                +C: +List<+List<Nat>>) -> U32:
  +fuel = Nat.add(U32.to_nat(len_u32(ids)), 8n)
  distinct_go(fuel, 0, ids, guess, C, Nil{}, 0, 0n)

def max_split(+G: +List<+List<Nat>>, +ids: +List<U32>, +C: +List<+List<Nat>>,
              +acc: U32) -> U32:
  match G:
    case Nil{}:
      acc
    case Con{+w, +t}:
      max_split(t, ids, C, U32.max(acc, split_count(w, ids, C)))

def codes_go(+fuel: Nat, phase: U32, ids: +List<U32>, +guess: +List<Nat>,
             +C: +List<+List<Nat>>, +seen: +List<Nat>, +code: Nat) ->
             +List<Nat>:
  match fuel:
    case 0n:
      seen
    case 1n+f:
      match phase:
        case 0:
          match ids:
            case Nil{}:
              seen
            case Con{id, rest}:
              +c0 = code_or(word_of_id(id, C), guess)
              codes_go(f, 1, rest, guess, C, seen, c0)
        case 1:
          +bad = G.b2u(Nat.is_eq(code, 999n))
          codes_go(f, A.sel(bad, 0, 2), ids, guess, C, seen, code)
        case 2:
          +mem = G.b2u(member_nat(code, seen))
          codes_go(f, A.sel(mem, 0, 3), ids, guess, C, seen, code)
        case _:
          codes_go(f, 0, ids, guess, C, code <> seen, 0n)

def codes_of(+guess: +List<Nat>, +ids: +List<U32>,
             +C: +List<+List<Nat>>) -> +List<Nat>:
  +fuel = Nat.add(U32.to_nat(len_u32(ids)), 8n)
  codes_go(fuel, 0, ids, guess, C, Nil{}, 0n)

def count_code(+code: Nat, +ids: +List<U32>, +guess: +List<Nat>,
               +C: +List<+List<Nat>>, +acc: U32) -> U32:
  match ids:
    case Nil{}:
      acc
    case Con{id, rest}:
      +c0 = code_or(word_of_id(id, C), guess)
      +inc = G.b2u(Nat.is_eq(c0, code))
      count_code(code, rest, guess, C, U32.add(acc, inc))

def sq_seen(+seen: +List<Nat>, +ids: +List<U32>, +guess: +List<Nat>,
            +C: +List<+List<Nat>>) -> U32:
  match seen:
    case Nil{}:
      0
    case Con{+code, +rest}:
      +c = count_code(code, ids, guess, C, 0)
      +big = A.ge01(c, 3)
      +small = A.sel(A.eq01(c, 2), 3, 1)
      +lb = A.sel(big, U32.sub(U32.mul(2, c), 1), small)
      U32.add(lb, sq_seen(rest, ids, guess, C))

def sq_score(+guess: +List<Nat>, +ids: +List<U32>,
             +C: +List<+List<Nat>>) -> U32:
  sq_seen(codes_of(guess, ids, C), ids, guess, C)

def min_score(+G: +List<+List<Nat>>, +ids: +List<U32>,
              +C: +List<+List<Nat>>, +acc: U32) -> U32:
  match G:
    case Nil{}:
      acc
    case Con{+w, +t}:
      min_score(t, ids, C, U32.min(acc, sq_score(w, ids, C)))

def take_best(+fuel: Nat, phase: U32, +G: +List<+List<Nat>>, +ids: +List<U32>,
              +C: +List<+List<Nat>>, +target: U32, limit: Nat,
              +cand: +List<Nat>) -> List<+List<Nat>>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+f:
      match phase:
        case 0:
          match G:
            case Nil{}:
              Nil{}
            case Con{+w, +t}:
              take_best(f, 1, t, ids, C, target, limit, w)
        case 1:
          +same = A.eq01(sq_score(cand, ids, C), target)
          take_best(f, A.sel(same, 2, 3), G, ids, C, target, limit, cand)
        case 2:
          match limit:
            case 0n:
              Nil{}
            case 1n+l:
              cand <> take_best(f, 0, G, ids, C, target, l, Nil{})
        case _:
          take_best(f, 0, G, ids, C, target, limit, Nil{})

def best_extra(+ids: +List<U32>, +C: +List<+List<Nat>>,
               +G: +List<+List<Nat>>, +limit: Nat) -> List<+List<Nat>>:
  +target = min_score(G, ids, C, 4294967295)
  +fuel = Nat.add(len_words_local(G), Nat.add(limit, 1n))
  take_best(fuel, 0, G, ids, C, target, limit, Nil{})

def prepend_hint(m: Maybe<+List<Nat>>, ws: List<+List<Nat>>) -> List<+List<Nat>>:
  match m:
    case None{}:
      ws
    case Some{+w}:
      w <> ws

def guess_by_size(small: Bool, +ids: +List<U32>, +G: +List<+List<Nat>>,
                  +C: +List<+List<Nat>>) -> List<+List<Nat>>:
  match small:
    case True{}:
      app_words(words_take(4n, ids, C), best_extra(ids, C, G, 4n))
    case False{}:
      words_take(8n, ids, C)

def guess_list(+hint: U32, +n: U32, +ids: +List<U32>,
               +G: +List<+List<Nat>>, +C: +List<+List<Nat>>) ->
               List<+List<Nat>>:
  match hint:
    case 4294967295:
      guess_by_size(Nat.is_le(U32.to_nat(n), 20n), ids, G, C)
    case _:
      prepend_hint(guess_word(hint, G), words_take(7n, ids, C))

def group_fb_head(m: Maybe<+List<Nat>>, +guess: +List<Nat>) -> +List<F.Color>:
  match m:
    case None{}:
      Nil{}
    case Some{+w}:
      F.feedback(guess, w)

def group_fb(+guess: +List<Nat>, ids: +List<U32>, +C: +List<+List<Nat>>) ->
             +List<F.Color>:
  match ids:
    case Nil{}:
      Nil{}
    case Con{id, rest}:
      group_fb_head(word_of_id(id, C), guess)

def eg_add(rest_sum: Nat, +val: U32, green: Bool) -> Nat:
  match green:
    case True{}:
      rest_sum
    case False{}:
      Nat.add(U32.to_nat(val), rest_sum)

def eg_sum(+es: +List<EGrp>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{+e, +rest}:
      match e:
        case EGrp{ids, val, hint, code}:
          rest_sum = eg_sum(rest)
          eg_add(rest_sum, val, is_green_code(code))

def leaf_tree(m: Maybe<+List<Nat>>) -> Maybe<Tree.Tree>:
  match m:
    case None{}:
      None{}
    case Some{+w}:
      Some{Tree.Node{w, Nil{}}}

def two_tree(m1: Maybe<+List<Nat>>, m2: Maybe<+List<Nat>>) -> Maybe<Tree.Tree>:
  match m1:
    case None{}:
      None{}
    case Some{+w1}:
      match m2:
        case None{}:
          None{}
        case Some{+w2}:
          fb1 : +List<F.Color> = F.feedback(w1, w1)
          fb2 : +List<F.Color> = F.feedback(w1, w2)
          t1 : Tree.Tree = Tree.Node{w1, Nil{}}
          t2 : Tree.Tree = Tree.Node{w2, Nil{}}
          kid1 : Tree.Child = Tree.Child{fb1, t1}
          kid2 : Tree.Child = Tree.Child{fb2, t2}
          Some{Tree.Node{w1, kid1 <> (kid2 <> Nil{})}}

def two_result(ids: +List<U32>, +b: U32, +C: +List<+List<Nat>>) -> Maybe<Tree.Tree>:
  match ids:
    case Con{id1, Con{id2, _}}:
      F.Bool.case(Maybe<Tree.Tree>, Nat.is_le(3n, U32.to_nat(b)),
                  two_tree(word_of_id(id1, C), word_of_id(id2, C)),
                  None{})
    case _:
      None{}

# ------------------------------------------------------------------ engine ---

def set_ids(ids: +List<U32>, a: Array<U32>, +base: U32, +c: U32,
            +gg: U32) -> Array<U32>:
  match ids:
    case Nil{}:
      a
    case Con{id, t}:
      set_ids(t, Array.set(U32, a, base, id), U32.inc(base), c, gg)

def search_fuel(+c: U32, +gg: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(c), 65536n), Nat.mul(U32.to_nat(gg), 16384n))

def valcell(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 744)

def hintcell2(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 745)

def vcounter(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 746)

def gcounter(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 747)

def bump_read(p: Array<U32> & U32, +cell: U32) -> Array<U32>:
  (a, +v) = p
  Array.set(U32, a, cell, U32.inc(v))

def bump(a: Array<U32>, +cell: U32) -> Array<U32>:
  bump_read(Array.get(U32, a, cell), cell)

def bump_by_read(p: Array<U32> & U32, +cell: U32, +inc: U32) -> Array<U32>:
  (a, +v) = p
  Array.set(U32, a, cell, U32.add(v, inc))

def bump_by(a: Array<U32>, +cell: U32, +inc: U32) -> Array<U32>:
  bump_by_read(Array.get(U32, a, cell), cell, inc)

def fitcounter(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 761)

def totalcell(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 762)

def gcountcell(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 763)

def len_e(+es: +List<EGrp>) -> U32:
  match es:
    case Nil{}:
      0
    case Con{_, +t}:
      U32.inc(len_e(t))


def count_d(p: Array<U32> & U32, +v1: U32, +v2: U32, +v3: U32,
            +c: U32, +gg: U32) -> String:
  (a, +v4) = p
  "rebuild searches " ++ U32.show(v1) ++ " guesses " ++ U32.show(v2)

def count_c(p: Array<U32> & U32, +v1: U32, +v2: U32, +c: U32,
            +gg: U32) -> String:
  (a, +v3) = p
  count_d(Array.get(U32, a, totalcell(c, gg)), v1, v2, v3, c, gg)

def count_b(p: Array<U32> & U32, +v1: U32, +c: U32, +gg: U32) -> String:
  (a, +v2) = p
  count_c(Array.get(U32, a, gcounter(c, gg)), v1, v2, c, gg)

def count_a(p: Array<U32> & U32, +c: U32, +gg: U32) -> String:
  (a, +v1) = p
  count_b(Array.get(U32, a, gcounter(c, gg)), v1, c, gg)

def count_line(a: Array<U32>, +c: U32, +gg: U32) -> String:
  count_a(Array.get(U32, a, vcounter(c, gg)), c, gg)

def eval_read_hint(p: Array<U32> & U32, +v: U32, +c: U32, +gg: U32) ->
                   Array<U32>:
  (a, +h) = p
  a1 = Array.set(U32, a, valcell(c, gg), v)
  Array.set(U32, a1, hintcell2(c, gg), h)

def eval_read_val(p: Array<U32> & U32, +c: U32, +gg: U32) -> Array<U32>:
  (a, +v) = p
  eval_read_hint(Array.get(U32, a, G.hintcell(0, c, gg)), v, c, gg)

# Run the value search on one candidate set at depth 0 and leave its value in
# valcell and its hint in hintcell2.
def eval_ids(a: Array<U32>, ids: +List<U32>, +n: U32, +c: U32, +gg: U32,
             +pmk: U32, +beta: U32) -> Array<U32>:
  +sb = S.set_at(0, c, gg)
  a1 = set_ids(ids, a, sb, c, gg)
  a2 = S.hset(a1, sb, n, E.hsh1(0, c, gg), E.hsh2(0, c, gg), c, gg)
  a3 = Array.set(U32, a2, E.pr_flag(c, gg), 0)
  a4 = Array.set(U32, a3, E.cell_val(c, gg), 0)
  a5 = E.step(search_fuel(c, gg), c, gg, 0, 0, sb, n, beta, pmk, 0, beta, 0, 0,
              0, 0, 4294967295, 0, 0, 1, 0, 0, 0, 0, 0, beta, 1, 0, 0, 0, 0,
              0, Nil{}, Array.get(U32, a4, 0))
  eval_read_val(Array.get(U32, a5, E.cell_val(c, gg)), c, gg)

# ------------------------------------------------------- full guess order ---
#
# Used only when the search left no hint. The phase-1 and phase-2 scans give
# the same tuple order as the value search; we keep the first 3 phase-1 and the
# first 4 phase-2 guesses plus a valid first entry.

type IRes is Type:
  IRes{arr: Array<U32>, ids: List<U32>}

type GRes is Type:
  GRes{arr: Array<U32>, ws: List<+List<Nat>>}

def collect_tuples(+fuel: Nat, +i: U32, +src: U32,
                   acc: List<U32>, p: Array<U32> & U32) -> IRes:
  match fuel:
    case 0n:
      (a0, _) = p
      IRes{a0, acc}
    case 1n+f:
      (a0, +gidx) = p
      collect_tuples(f, U32.inc(i), src, gidx <> acc,
                     Array.get(U32, a0,
                               U32.add(U32.add(src, U32.mul(3, U32.inc(i))),
                                       2)))

def rev_u32(xs: List<U32>, acc: List<U32>) -> List<U32>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      rev_u32(t, h <> acc)

def prepend_index(+hint: U32, ids: List<U32>) -> List<U32>:
  match hint:
    case 4294967295:
      ids
    case _:
      hint <> ids

def words_of_guess_ids(ids: List<U32>,
                       +G: +List<+List<Nat>>) -> List<+List<Nat>>:
  match ids:
    case Nil{}:
      Nil{}
    case Con{id, t}:
      rest = words_of_guess_ids(t, G)
      words_take_head(word_of_id(id, G), rest)

def finish_full(r: IRes, +hint: U32, +G: +List<+List<Nat>>) -> GRes:
  match r:
    case IRes{a, ids}:
      ids2 = prepend_index(hint, rev_u32(ids, Nil{}))
      GRes{a, words_of_guess_ids(ids2, G)}

def make2b(r1: IRes, +lim2: Nat, +hint: U32, +G: +List<+List<Nat>>,
           +c: U32, +gg: U32) -> GRes:
  match r1:
    case IRes{a, ids}:
      r2 = collect_tuples(lim2, 0, E.p2base(0, c, gg), ids,
                          Array.get(U32, a, U32.add(E.p2base(0, c, gg), 2)))
      finish_full(r2, hint, G)

def make2(p: Array<U32> & U32, +nt1: U32, +hint: U32, +b: U32,
          +G: +List<+List<Nat>>, +c: U32, +gg: U32) -> GRes:
  (a, +nt2) = p
  a1 = P.sort3(a, E.p2base(0, c, gg), nt2)
  +lim1 = Nat.min(3n, U32.to_nat(nt1))
  +lim2 = Nat.min(4n, U32.to_nat(nt2))
  r1 = collect_tuples(lim1, 0, E.p1base(0, c, gg), Nil{},
                      Array.get(U32, a1, U32.add(E.p1base(0, c, gg), 2)))
  make2b(r1, lim2, hint, G, c, gg)

def make1(p: Array<U32> & U32, +hint: U32, +n: U32, +b: U32,
          +G: +List<+List<Nat>>, +c: U32, +gg: U32, +pmk: U32) -> GRes:
  (a, +nt1) = p
  a1 = P.sort3(a, E.p1base(0, c, gg), nt1)
  a2 = P.p2_scan(a1, S.set_at(0, c, gg), n, b, pmk, 0, 2, c, gg)
  make2(Array.get(U32, a2, U32.add(G.off_qgen(c, gg), 704)), nt1, hint, b, G,
        c, gg)

def make_p2b(p: Array<U32> & U32, +hint: U32, +G: +List<+List<Nat>>,
             +c: U32, +gg: U32) -> GRes:
  (a, +nt2) = p
  +lim = Nat.min(8n, U32.to_nat(nt2))
  r = collect_tuples(lim, 0, E.p2base(0, c, gg), Nil{},
                     Array.get(U32, a, U32.add(E.p2base(0, c, gg), 2)))
  finish_full(r, hint, G)

def make_p2(a: Array<U32>, +ids: +List<U32>, +n: U32, +b: U32, +hint: U32,
            +G: +List<+List<Nat>>, +c: U32, +gg: U32, +pmk: U32) -> GRes:
  +sb = S.set_at(0, c, gg)
  a1 = set_ids(ids, a, sb, c, gg)
  a2 = P.p2_scan(a1, sb, n, 4294967295, pmk, 0, 2, c, gg)
  make_p2b(Array.get(U32, a2, U32.add(G.off_qgen(c, gg), 704)), hint, G, c, gg)

def make_full(a: Array<U32>, +ids: +List<U32>, +n: U32, +b: U32, +hint: U32,
              +G: +List<+List<Nat>>, +c: U32, +gg: U32, +pmk: U32) -> GRes:
  +sb = S.set_at(0, c, gg)
  a1 = set_ids(ids, a, sb, c, gg)
  a2 = P.p1_scan(a1, sb, n, 4294967295, pmk, 0, 1, c, gg)
  make1(Array.get(U32, a2, U32.add(G.off_qgen(c, gg), 704)), hint, n, b, G,
        c, gg, pmk)

# ------------------------------------------------------------- state machine -

# Current work item. SNext/SKids carry the parent set so a failed child can
# abandon only the current guess.
type RS is Type:
  SStart{ids: +List<U32>, n: Nat, b: U32, hint: U32}
  SNext{ids: +List<U32>, n: Nat, b: U32, next: List<+List<Nat>>}
  SGot{ids: +List<U32>, n: Nat, b: U32, res: GRes}
  STry{ids: +List<U32>, n: Nat, b: U32, guess: +List<Nat>,
       next: List<+List<Nat>>, groups: List<Grp>, done: +List<EGrp>}
  SVal{ids: +List<U32>, n: Nat, b: U32, guess: +List<Nat>,
       next: List<+List<Nat>>, rest: List<Grp>, done: +List<EGrp>,
       gids: +List<U32>, gcode: Nat}
  SHint{ids: +List<U32>, n: Nat, b: U32, guess: +List<Nat>,
        next: List<+List<Nat>>, rest: List<Grp>, done: +List<EGrp>,
        gids: +List<U32>, gcode: Nat, val: U32}
  SKids{ids: +List<U32>, n: Nat, b: U32, guess: +List<Nat>,
        next: List<+List<Nat>>, rest: +List<EGrp>,
        built: +List<Tree.Child>}
  SDone{tree: Maybe<Tree.Tree>}

# A parent waiting for one child: on success the child is added to `built`; on
# failure the parent abandons this guess and moves to `next`.
type RF is Type:
  RbWait{ids: +List<U32>, n: Nat, b: U32, guess: +List<Nat>,
       next: List<+List<Nat>>, rest: +List<EGrp>,
       built: +List<Tree.Child>, child_ids: +List<U32>}

def fit_state(ids: +List<U32>, +n: Nat, +b: U32, guess: +List<Nat>,
              next: List<+List<Nat>>, +es: +List<EGrp>, fits: Bool) -> RS:
  match fits:
    case True{}:
      SKids{ids, n, b, guess, next, es, Nil{}}
    case False{}:
      SNext{ids, n, b, next}

def step_fit(ids: +List<U32>, +n: Nat, +b: U32, guess: +List<Nat>,
             next: List<+List<Nat>>, +es: +List<EGrp>) -> RS:
  fit_state(ids, n, b, guess, next, es,
            Nat.is_le(Nat.add(n, eg_sum(es)), U32.to_nat(b)))

def frame_fail(w: RF) -> RS:
  match w:
    case RbWait{+ids, n, b, +guess, next, rest, built, +child_ids}:
      SNext{ids, n, b, next}

# `frame_ok` needs the candidate list to build feedback; the real version is
# below and takes C, so this placeholder is replaced by frame_ok_c.
def frame_ok_c(t: Tree.Tree, w: RF, +C: +List<+List<Nat>>) -> RS:
  match w:
    case RbWait{+ids, n, b, +guess, next, rest, built, +child_ids}:
      fb : +List<F.Color> = group_fb(guess, child_ids, C)
      ch : Tree.Child = Tree.Child{fb, t}
      SKids{ids, n, b, guess, next, rest, ch <> built}

def leaf_one(ids: +List<U32>, +C: +List<+List<Nat>>) -> Maybe<Tree.Tree>:
  match ids:
    case Nil{}:
      None{}
    case Con{id, rest}:
      leaf_tree(word_of_id(id, C))

def rb_step(+fuel: Nat, st: RS, stk: List<RF>, +c: U32, +gg: U32,
            +pmk: U32, +b: U32, +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
            p: Array<U32> & U32) -> Array<U32> & Maybe<Tree.Tree>:
  match fuel:
    case 0n:
      (a, _) = p
      (a, None{})
    case 1n+f:
      match st:
        case SStart{+ids, +n, +b, hint}:
          match n:
            case 0n:
              (a, _) = p
              rb_step(f, SDone{None{}}, stk, c, gg, pmk, b, G, C,
                      Array.get(U32, a, 0))
            case 1n:
              (a, _) = p
              rb_step(f, SDone{leaf_one(ids, C)}, stk, c, gg, pmk, b, G, C,
                      Array.get(U32, a, 0))
            case 2n:
              (a, _) = p
              rb_step(f, SDone{two_result(ids, b, C)}, stk, c, gg, pmk, b, G, C,
                      Array.get(U32, a, 0))
            case _:
              (a, _) = p
              rb_step(f, SNext{ids, n, b, guess_list(hint, U32.from_nat(n), ids, G, C)}, stk,
                      c, gg, pmk, b, G, C, Array.get(U32, a, 0))
        case SGot{+ids, n, +b, res}:
          match res:
            case GRes{arr, ws}:
              (a, _) = p
              rb_step(f, SNext{ids, n, b, ws}, stk, c, gg, pmk, b, G, C,
                      Array.get(U32, arr, 0))
        case SNext{+ids, n, +b, next}:
          match next:
            case Nil{}:
              (a, _) = p
              rb_step(f, SDone{None{}}, stk, c, gg, pmk, b, G, C,
                      Array.get(U32, a, 0))
            case Con{+guess, more}:
              (a, _) = p
              a0 = bump(a, gcounter(c, gg))
              rb_step(f, STry{ids, n, b, guess, more, split_ids(ids, guess, C),
                              Nil{}}, stk, c, gg, pmk, b, G, C,
                      Array.get(U32, a0, 0))
        case STry{+ids, +n, +b, +guess, next, groups, +done}:
          match groups:
            case Nil{}:
              (a, _) = p
              +tot = Nat.add(n, eg_sum(done))
              +fits = Nat.is_le(tot, U32.to_nat(b))
              a1 = Array.set(U32, a, totalcell(c, gg), U32.from_nat(tot))
              a2 = Array.set(U32, a1, gcountcell(c, gg), len_e(done))
              a0 = bump_by(a2, fitcounter(c, gg), G.b2u(fits))
              rb_step(f, step_fit(ids, n, b, guess, next, done), stk, c, gg,
                      pmk, b, G, C, Array.get(U32, a0, 0))
            case Con{g, rest}:
              match g:
                case Grp{gfb, +gids, +gcode}:
                  (a, _) = p
                  a0 = bump(a, vcounter(c, gg))
                  a1 = eval_ids(a0, gids, len_u32(gids), c, gg, pmk, b)
                  rb_step(f, SVal{ids, n, b, guess, next, rest, done, gids,
                                  gcode}, stk, c, gg, pmk, b, G, C,
                          Array.get(U32, a1, valcell(c, gg)))
        case SVal{+ids, n, +b, +guess, next, rest, done, gids, gcode}:
          (a, +v) = p
          rb_step(f, SHint{ids, n, b, guess, next, rest, done, gids, gcode,
                           v}, stk, c, gg, pmk, b, G, C,
                  Array.get(U32, a, hintcell2(c, gg)))
        case SHint{+ids, n, +b, +guess, next, rest, done, gids, gcode, val}:
          (a, +v) = p
          rb_step(f, STry{ids, n, b, guess, next, rest,
                          EGrp{gids, val, v, gcode} <> done}, stk, c, gg, pmk,
                  b, G, C, Array.get(U32, a, 0))
        case SKids{+ids, n, +b, +guess, next, rest, built}:
          match rest:
            case Nil{}:
              (a, _) = p
              rb_step(f, SDone{Some{Tree.Node{guess, built}}}, stk, c, gg,
                      pmk, b, G, C, Array.get(U32, a, 0))
            case Con{e, more}:
              match e:
                case EGrp{+gids, +val, +h, +gcode}:
                  (a, _) = p
                  w : RF = RbWait{ids, n, b, guess, next, more, built, gids}
                  rb_step(f, SStart{gids, len_nat(gids), val, h}, w <> stk,
                          c, gg, pmk, b, G, C, Array.get(U32, a, 0))
        case SDone{tree}:
          match tree:
            case None{}:
              match stk:
                case Nil{}:
                  (a, _) = p
                  (a, None{})
                case Con{w, rest_stk}:
                  (a, _) = p
                  rb_step(f, frame_fail(w), rest_stk, c, gg, pmk, b, G, C,
                          Array.get(U32, a, 0))
            case Some{t}:
              match stk:
                case Nil{}:
                  (a, _) = p
                  (a, Some{t})
                case Con{w, rest_stk}:
                  (a, _) = p
                  rb_step(f, frame_ok_c(t, w, C), rest_stk, c, gg, pmk, b, G,
                          C, Array.get(U32, a, 0))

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

def rebuild_hint(p: Array<U32> & U32, +ids: +List<U32>, +c: U32, +gg: U32,
                 +pmk: U32, +b: U32, +G: +List<+List<Nat>>,
                 +C: +List<+List<Nat>>) -> Array<U32> & Maybe<Tree.Tree>:
  (a, +h) = p
  rb_step(Nat.add(Nat.mul(U32.to_nat(c), 1000000n), 10000000n),
          SStart{ids, len_nat(ids), b, h}, Nil{}, c, gg, pmk, b, G, C,
          Array.get(U32, a, 0))

def rebuild(a: Array<U32>, +c: U32, +gg: U32, +pmk: U32, +b: U32,
            +G: +List<+List<Nat>>, +C: +List<+List<Nat>>) ->
            Array<U32> & Maybe<Tree.Tree>:
  a1 = root_ids(a, c)
  a2 = Array.set(U32, a1, vcounter(c, gg), 0)
  a3 = Array.set(U32, a2, gcounter(c, gg), 0)
  rebuild_hint(Array.get(U32, a3, G.hintcell(0, c, gg)), root_ids_list(c), c,
               gg, pmk, b, G, C)
