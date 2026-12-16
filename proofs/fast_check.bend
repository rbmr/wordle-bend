# Soundness of the run-time tree check (`src/fast/check.bend`).
#
# The fast solver accepts a tree only when `Check.ok(t, G, S, v)` is True. This
# module proves that this gives `Tree.Valid(t, G, S)` and
# `Tree.cost(t, S) <= v`. The check uses allocation-free equality, a scan that
# stops at the first match, and a depth walk that only follows the chosen
# branch, so each piece is related here to its reference in `src/tree.bend`.
import Base
import ../src/fast/check.bend as Check
import ../src/tree.bend as Tree
import ../src/feedback.bend as Feedback
import ./logic.bend as Logic
import ./fast_one.bend as FO
import ./fast_nodup.bend as FN

# ---------------------------------------------------------------------------
# Equality: the element-wise scans give the same Bool as the references
# ---------------------------------------------------------------------------

# One step of `List.all` inside `Bool.and`, reordered.
def FC.and_all_if(+hit: Bool, +c: Bool, rest: Unit -> Bool) ->
  {Bool.and(c, List.all.if(rest, hit))
   == Bool.and(hit, Bool.and(c, rest(Unit{}))) : Bool}:
  match hit:
    case True{}:
      {==}
    case False{}:
      match c:
        case True{}:
          {==}
        case False{}:
          {==}

def FC.word_eq_cons(+x: Nat, +xs: +List<Nat>, +y: Nat, +ys: +List<Nat>) ->
  {Feedback.word_eq(x <> xs, y <> ys)
   == Bool.and(Nat.is_eq(x, y), Feedback.word_eq(xs, ys)) : Bool}:
  FC.and_all_if(Nat.is_eq(x, y),
    Nat.is_eq(List.length(&2, Nat, xs), List.length(&2, Nat, ys)),
    u => List.all(&1, Nat & Nat, Feedback.pair_nat_eq,
                  List.zip(&2, Nat, &2, Nat, xs, ys)))

def FC.feedback_eq_cons(+x: Feedback.Color, +xs: +List<Feedback.Color>,
    +y: Feedback.Color, +ys: +List<Feedback.Color>) ->
  {Feedback.feedback_eq(x <> xs, y <> ys)
   == Bool.and(Feedback.Color.eq(x, y), Feedback.feedback_eq(xs, ys)) : Bool}:
  FC.and_all_if(Feedback.Color.eq(x, y),
    Nat.is_eq(List.length(&2, Feedback.Color, xs),
              List.length(&2, Feedback.Color, ys)),
    u => List.all(&1, Feedback.Color & Feedback.Color, Feedback.pair_color_eq,
                  List.zip(&2, Feedback.Color, &2, Feedback.Color, xs, ys)))

def FC.and_cong_r(+a: Bool, +b1: Bool, +b2: Bool, +e: {b1 == b2 : Bool}) ->
  {Bool.and(a, b1) == Bool.and(a, b2) : Bool}:
  Equal.cong(Bool, Bool, b => Bool.and(a, b), b1, b2, e)

def FC.nat_eq_word_eq(+a: +List<Nat>, +b: +List<Nat>) ->
  {Check.nat_eq(a, b) == Feedback.word_eq(a, b) : Bool}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +ys}:
      {==}
    case Con{+x, +xs} Nil{}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      Equal.trans(Bool,
        Bool.and(Nat.is_eq(x, y), Check.nat_eq(xs, ys)),
        Bool.and(Nat.is_eq(x, y), Feedback.word_eq(xs, ys)),
        Feedback.word_eq(x <> xs, y <> ys),
        FC.and_cong_r(Nat.is_eq(x, y), Check.nat_eq(xs, ys),
                      Feedback.word_eq(xs, ys), FC.nat_eq_word_eq(xs, ys)),
        Equal.sym(Bool, Feedback.word_eq(x <> xs, y <> ys),
                  Bool.and(Nat.is_eq(x, y), Feedback.word_eq(xs, ys)),
                  FC.word_eq_cons(x, xs, y, ys)))

def FC.col_eq_feedback_eq(+a: +List<Feedback.Color>, +b: +List<Feedback.Color>) ->
  {Check.col_eq(a, b) == Feedback.feedback_eq(a, b) : Bool}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +ys}:
      {==}
    case Con{+x, +xs} Nil{}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      Equal.trans(Bool,
        Bool.and(Feedback.Color.eq(x, y), Check.col_eq(xs, ys)),
        Bool.and(Feedback.Color.eq(x, y), Feedback.feedback_eq(xs, ys)),
        Feedback.feedback_eq(x <> xs, y <> ys),
        FC.and_cong_r(Feedback.Color.eq(x, y), Check.col_eq(xs, ys),
                      Feedback.feedback_eq(xs, ys), FC.col_eq_feedback_eq(xs, ys)),
        Equal.sym(Bool, Feedback.feedback_eq(x <> xs, y <> ys),
                  Bool.and(Feedback.Color.eq(x, y), Feedback.feedback_eq(xs, ys)),
                  FC.feedback_eq_cons(x, xs, y, ys)))

# ---------------------------------------------------------------------------
# Membership: the stopping scan gives Tree.member_word
# ---------------------------------------------------------------------------

def FC.or_case(+b: Bool, +m: Bool) ->
  {Bool.or(b, m) == Feedback.Bool.case(Bool, b, True{}, m) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def FC.or_false(+b: Bool) -> {b == Bool.or(b, False{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def FC.mem_go_eq(+ws: +List<+List<Nat>>, +eq: Bool, +w: +List<Nat>) ->
  {Check.mem_go(ws, eq, w) == Bool.or(eq, Tree.member_word(w, ws)) : Bool}:
  match ws:
    case Nil{}:
      FC.or_false(eq)
    case Con{+h, +t}:
      match eq:
        case True{}:
          {==}
        case False{}:
          +m : Bool = Tree.member_word(w, t)
          Equal.trans(Bool,
            Check.mem_go(t, Check.nat_eq(w, h), w),
            Bool.or(Check.nat_eq(w, h), m),
            Feedback.Bool.case(Bool, Feedback.word_eq(w, h), True{}, m),
            FC.mem_go_eq(t, Check.nat_eq(w, h), w),
            Equal.trans(Bool,
              Bool.or(Check.nat_eq(w, h), m),
              Bool.or(Feedback.word_eq(w, h), m),
              Feedback.Bool.case(Bool, Feedback.word_eq(w, h), True{}, m),
              Equal.cong(Bool, Bool, b => Bool.or(b, m),
                Check.nat_eq(w, h), Feedback.word_eq(w, h),
                FC.nat_eq_word_eq(w, h)),
              FC.or_case(Feedback.word_eq(w, h), m)))

def FC.member_fast_eq(+w: +List<Nat>, +G: +List<+List<Nat>>) ->
  {Check.member_fast(w, G) == Tree.member_word(w, G) : Bool}:
  FC.mem_go_eq(G, False{}, w)

def FC.word_in_of_f(+w: +List<Nat>, +G: +List<+List<Nat>>,
    +h: {Check.member_fast(w, G) == True{} : Bool}) -> Tree.WordIn(w, G):
  Equal.trans(Bool, Tree.member_word(w, G), Check.member_fast(w, G), True{},
    Equal.sym(Bool, Check.member_fast(w, G), Tree.member_word(w, G),
              FC.member_fast_eq(w, G)),
    h)

def FC.kids_in_of_f(+kids: +List<Tree.Child>, +G: +List<+List<Nat>>,
    +h: {Check.kids_in_f(kids, G) == True{} : Bool}) -> Tree.KidsIn(kids, G):
  match kids:
    case Nil{}:
      Unit{}
    case Con{ch, rest}:
      match ch:
        case Tree.Child{+fb, c}:
          match c:
            case Tree.Node{+g, +ckids}:
              +hc : {Bool.and(Check.member_fast(g, G), Check.kids_in_f(ckids, G))
                     == True{} : Bool} =
                Logic.Proof.and_true_l(
                  Bool.and(Check.member_fast(g, G), Check.kids_in_f(ckids, G)),
                  Check.kids_in_f(rest, G), h)
              +hr : {Check.kids_in_f(rest, G) == True{} : Bool} =
                Logic.Proof.and_true_r(
                  Bool.and(Check.member_fast(g, G), Check.kids_in_f(ckids, G)),
                  Check.kids_in_f(rest, G), h)
              ((FC.word_in_of_f(g, G,
                  Logic.Proof.and_true_l(Check.member_fast(g, G),
                    Check.kids_in_f(ckids, G), hc)),
                FC.kids_in_of_f(ckids, G,
                  Logic.Proof.and_true_r(Check.member_fast(g, G),
                    Check.kids_in_f(ckids, G), hc))),
               FC.kids_in_of_f(rest, G, hr))

def FC.tree_in_of_f(+t: Tree.Tree, +G: +List<+List<Nat>>,
    +h: {Check.tree_in_f(t, G) == True{} : Bool}) -> Tree.TreeIn(t, G):
  match t:
    case Tree.Node{+g, +kids}:
      (FC.word_in_of_f(g, G,
         Logic.Proof.and_true_l(Check.member_fast(g, G),
           Check.kids_in_f(kids, G), h)),
       FC.kids_in_of_f(kids, G,
         Logic.Proof.and_true_r(Check.member_fast(g, G),
           Check.kids_in_f(kids, G), h)))

# ---------------------------------------------------------------------------
# Input guards: the same answers as the reference predicates
# ---------------------------------------------------------------------------

def FC.and_cong(+a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    +ea: {a1 == a2 : Bool}, +eb: {b1 == b2 : Bool}) ->
  {Bool.and(a1, b1) == Bool.and(a2, b2) : Bool}:
  Equal.trans(Bool, Bool.and(a1, b1), Bool.and(a2, b1), Bool.and(a2, b2),
    Equal.cong(Bool, Bool, x => Bool.and(x, b1), a1, a2, ea),
    FC.and_cong_r(a2, b1, b2, eb))

def FC.all_in_f_eq(+C: +List<+List<Nat>>, +G: +List<+List<Nat>>) ->
  {Check.all_in_f(C, G) == FO.FO.all_in_ref(C, G) : Bool}:
  match C:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      FC.and_cong(Check.member_fast(h, G), Tree.member_word(h, G),
        Check.all_in_f(rest, G), FO.FO.all_in_ref(rest, G),
        FC.member_fast_eq(h, G), FC.all_in_f_eq(rest, G))

def FC.or_not_and(+m: Bool, +n: Bool) ->
  {Bool.or(m, Bool.not(n)) == Bool.not(Bool.and(Bool.not(m), n)) : Bool}:
  match m:
    case True{}:
      {==}
    case False{}:
      {==}

def FC.has_dup_f_eq(+ws: +List<+List<Nat>>) ->
  {Check.has_dup_f(ws) == Bool.not(FN.FN.no_dup_ref(ws)) : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      Equal.trans(Bool,
        Bool.or(Check.member_fast(h, rest), Check.has_dup_f(rest)),
        Bool.or(Tree.member_word(h, rest), Bool.not(FN.FN.no_dup_ref(rest))),
        Bool.not(Bool.and(Bool.not(Tree.member_word(h, rest)),
                          FN.FN.no_dup_ref(rest))),
        Equal.trans(Bool,
          Bool.or(Check.member_fast(h, rest), Check.has_dup_f(rest)),
          Bool.or(Tree.member_word(h, rest), Check.has_dup_f(rest)),
          Bool.or(Tree.member_word(h, rest), Bool.not(FN.FN.no_dup_ref(rest))),
          Equal.cong(Bool, Bool, x => Bool.or(x, Check.has_dup_f(rest)),
            Check.member_fast(h, rest), Tree.member_word(h, rest),
            FC.member_fast_eq(h, rest)),
          Equal.cong(Bool, Bool, x => Bool.or(Tree.member_word(h, rest), x),
            Check.has_dup_f(rest), Bool.not(FN.FN.no_dup_ref(rest)),
            FC.has_dup_f_eq(rest))),
        FC.or_not_and(Tree.member_word(h, rest), FN.FN.no_dup_ref(rest)))

# ---------------------------------------------------------------------------
# Depth: whenever the lazy walk finds a depth, it is Tree.depth
# ---------------------------------------------------------------------------

# What the decision step (st = True) may assume: its two tests were computed
# for the first child of `kids`.
def FC.dinv(st: Bool, eqf: Bool, eqw: Bool, kids: +List<Tree.Child>,
    fb: +List<Feedback.Color>, a: +List<Nat>) -> Type:
  match st:
    case False{}:
      Unit
    case True{}:
      match kids:
        case Nil{}:
          Empty
        case Con{c, rest}:
          match c:
            case Tree.Child{fl, child}:
              match child:
                case Tree.Node{g, ckids}:
                  {eqf == Check.col_eq(fl, fb) : Bool} &
                  {eqw == Check.nat_eq(g, a) : Bool}

def FC.bump_some(d: Maybe<Nat>,
    +h: {Maybe.is_some(&1, Nat, Tree.depth.bump(d)) == True{} : Bool}) ->
  {Maybe.is_some(&1, Nat, d) == True{} : Bool}:
  match d:
    case None{}:
      h
    case Some{n}:
      {==}

def FC.fb_eq(+fl: +List<Feedback.Color>, +fb: +List<Feedback.Color>, +b: Bool,
    +p: {b == Check.col_eq(fl, fb) : Bool}) ->
  {Feedback.feedback_eq(fl, fb) == b : Bool}:
  Equal.sym(Bool, b, Feedback.feedback_eq(fl, fb),
    Equal.trans(Bool, b, Check.col_eq(fl, fb), Feedback.feedback_eq(fl, fb),
      p, FC.col_eq_feedback_eq(fl, fb)))

def FC.we_eq(+g: +List<Nat>, +a: +List<Nat>, +b: Bool,
    +p: {b == Check.nat_eq(g, a) : Bool}) ->
  {Feedback.word_eq(g, a) == b : Bool}:
  Equal.sym(Bool, b, Feedback.word_eq(g, a),
    Equal.trans(Bool, b, Check.nat_eq(g, a), Feedback.word_eq(g, a),
      p, FC.nat_eq_word_eq(g, a)))

def FC.dgo_eq(+fuel: Nat, +st: Bool, +eqf: Bool, +eqw: Bool,
    +kids: +List<Tree.Child>, +fb: +List<Feedback.Color>, +a: +List<Nat>,
    inv: FC.dinv(st, eqf, eqw, kids, fb, a),
    +hs: {Maybe.is_some(&1, Nat, Check.dgo(fuel, st, eqf, eqw, kids, fb, a))
          == True{} : Bool}) ->
  {Check.dgo(fuel, st, eqf, eqw, kids, fb, a)
   == Tree.depth.go(kids, fb, a) : Maybe<Nat>}:
  match fuel:
    case 0n:
      Empty.absurd(
        {Check.dgo(0n, st, eqf, eqw, kids, fb, a)
         == Tree.depth.go(kids, fb, a) : Maybe<Nat>},
        Logic.Proof.false_ne_true(hs))
    case 1n+f:
      match st:
        case False{}:
          match kids:
            case Nil{}:
              Empty.absurd({None{} == None{} : Maybe<Nat>},
                Logic.Proof.false_ne_true(hs))
            case Con{c, rest}:
              match c:
                case Tree.Child{+fl, child}:
                  match child:
                    case Tree.Node{+g, +ckids}:
                      FC.dgo_eq(f, True{}, Check.col_eq(fl, fb),
                        Check.nat_eq(g, a),
                        Tree.Child{fl, Tree.Node{g, ckids}} <> rest, fb, a,
                        ({==}, {==}), hs)
        case True{}:
          match eqf:
            case False{}:
              match kids:
                case Nil{}:
                  Empty.absurd({None{} == None{} : Maybe<Nat>}, inv)
                case Con{c, rest}:
                  match c:
                    case Tree.Child{+fl, child}:
                      match child:
                        case Tree.Node{+g, +ckids}:
                          (pf, pw) = inv
                          inner : Maybe<Nat> =
                            Feedback.Bool.case(Maybe<Nat>, Feedback.word_eq(g, a),
                              Some{1n},
                              Tree.depth.bump(Tree.depth.go(ckids,
                                Feedback.feedback(g, a), a)))
                          +ih : {Check.dgo(f, False{}, False{}, False{}, rest, fb, a)
                                 == Tree.depth.go(rest, fb, a) : Maybe<Nat>} =
                            FC.dgo_eq(f, False{}, False{}, False{}, rest, fb, a,
                              Unit{}, hs)
                          +er : {Feedback.Bool.case(Maybe<Nat>,
                                   Feedback.feedback_eq(fl, fb), inner,
                                   Tree.depth.go(rest, fb, a))
                                 == Tree.depth.go(rest, fb, a) : Maybe<Nat>} =
                            Equal.cong(Bool, Maybe<Nat>,
                              b => Feedback.Bool.case(Maybe<Nat>, b, inner,
                                     Tree.depth.go(rest, fb, a)),
                              Feedback.feedback_eq(fl, fb), False{},
                              FC.fb_eq(fl, fb, False{}, pf))
                          Equal.trans(Maybe<Nat>,
                            Check.dgo(f, False{}, False{}, False{}, rest, fb, a),
                            Tree.depth.go(rest, fb, a),
                            Feedback.Bool.case(Maybe<Nat>,
                              Feedback.feedback_eq(fl, fb), inner,
                              Tree.depth.go(rest, fb, a)),
                            ih,
                            Equal.sym(Maybe<Nat>,
                              Feedback.Bool.case(Maybe<Nat>,
                                Feedback.feedback_eq(fl, fb), inner,
                                Tree.depth.go(rest, fb, a)),
                              Tree.depth.go(rest, fb, a), er))
            case True{}:
              match eqw:
                case True{}:
                  match kids:
                    case Nil{}:
                      Empty.absurd({Some{1n} == None{} : Maybe<Nat>}, inv)
                    case Con{c, rest}:
                      match c:
                        case Tree.Child{+fl, child}:
                          match child:
                            case Tree.Node{+g, +ckids}:
                              (pf, pw) = inv
                              down : Maybe<Nat> =
                                Tree.depth.bump(Tree.depth.go(ckids,
                                  Feedback.feedback(g, a), a))
                              +e1 : {Feedback.Bool.case(Maybe<Nat>,
                                       Feedback.feedback_eq(fl, fb),
                                       Feedback.Bool.case(Maybe<Nat>,
                                         Feedback.word_eq(g, a), Some{1n}, down),
                                       Tree.depth.go(rest, fb, a))
                                     == Feedback.Bool.case(Maybe<Nat>,
                                          Feedback.word_eq(g, a), Some{1n}, down)
                                     : Maybe<Nat>} =
                                Equal.cong(Bool, Maybe<Nat>,
                                  b => Feedback.Bool.case(Maybe<Nat>, b,
                                         Feedback.Bool.case(Maybe<Nat>,
                                           Feedback.word_eq(g, a), Some{1n}, down),
                                         Tree.depth.go(rest, fb, a)),
                                  Feedback.feedback_eq(fl, fb), True{},
                                  FC.fb_eq(fl, fb, True{}, pf))
                              +e2 : {Feedback.Bool.case(Maybe<Nat>,
                                       Feedback.word_eq(g, a), Some{1n}, down)
                                     == Some{1n} : Maybe<Nat>} =
                                Equal.cong(Bool, Maybe<Nat>,
                                  b => Feedback.Bool.case(Maybe<Nat>, b,
                                         Some{1n}, down),
                                  Feedback.word_eq(g, a), True{},
                                  FC.we_eq(g, a, True{}, pw))
                              Equal.sym(Maybe<Nat>,
                                Feedback.Bool.case(Maybe<Nat>,
                                  Feedback.feedback_eq(fl, fb),
                                  Feedback.Bool.case(Maybe<Nat>,
                                    Feedback.word_eq(g, a), Some{1n}, down),
                                  Tree.depth.go(rest, fb, a)),
                                Some{1n},
                                Equal.trans(Maybe<Nat>,
                                  Feedback.Bool.case(Maybe<Nat>,
                                    Feedback.feedback_eq(fl, fb),
                                    Feedback.Bool.case(Maybe<Nat>,
                                      Feedback.word_eq(g, a), Some{1n}, down),
                                    Tree.depth.go(rest, fb, a)),
                                  Feedback.Bool.case(Maybe<Nat>,
                                    Feedback.word_eq(g, a), Some{1n}, down),
                                  Some{1n}, e1, e2))
                case False{}:
                  match kids:
                    case Nil{}:
                      Empty.absurd({None{} == None{} : Maybe<Nat>}, inv)
                    case Con{c, rest}:
                      match c:
                        case Tree.Child{+fl, child}:
                          match child:
                            case Tree.Node{+g, +ckids}:
                              (pf, pw) = inv
                              lz : Maybe<Nat> =
                                Check.dgo(f, False{}, False{}, False{}, ckids,
                                  Feedback.feedback(g, a), a)
                              rf : Maybe<Nat> =
                                Tree.depth.go(ckids, Feedback.feedback(g, a), a)
                              +ih : {lz == rf : Maybe<Nat>} =
                                FC.dgo_eq(f, False{}, False{}, False{}, ckids,
                                  Feedback.feedback(g, a), a, Unit{},
                                  FC.bump_some(lz, hs))
                              +e0 : {Tree.depth.bump(lz) == Tree.depth.bump(rf)
                                     : Maybe<Nat>} =
                                Equal.cong(Maybe<Nat>, Maybe<Nat>,
                                  Tree.depth.bump, lz, rf, ih)
                              +e1 : {Feedback.Bool.case(Maybe<Nat>,
                                       Feedback.feedback_eq(fl, fb),
                                       Feedback.Bool.case(Maybe<Nat>,
                                         Feedback.word_eq(g, a), Some{1n},
                                         Tree.depth.bump(rf)),
                                       Tree.depth.go(rest, fb, a))
                                     == Feedback.Bool.case(Maybe<Nat>,
                                          Feedback.word_eq(g, a), Some{1n},
                                          Tree.depth.bump(rf))
                                     : Maybe<Nat>} =
                                Equal.cong(Bool, Maybe<Nat>,
                                  b => Feedback.Bool.case(Maybe<Nat>, b,
                                         Feedback.Bool.case(Maybe<Nat>,
                                           Feedback.word_eq(g, a), Some{1n},
                                           Tree.depth.bump(rf)),
                                         Tree.depth.go(rest, fb, a)),
                                  Feedback.feedback_eq(fl, fb), True{},
                                  FC.fb_eq(fl, fb, True{}, pf))
                              +e2 : {Feedback.Bool.case(Maybe<Nat>,
                                       Feedback.word_eq(g, a), Some{1n},
                                       Tree.depth.bump(rf))
                                     == Tree.depth.bump(rf) : Maybe<Nat>} =
                                Equal.cong(Bool, Maybe<Nat>,
                                  b => Feedback.Bool.case(Maybe<Nat>, b,
                                         Some{1n}, Tree.depth.bump(rf)),
                                  Feedback.word_eq(g, a), False{},
                                  FC.we_eq(g, a, False{}, pw))
                              rhs : Maybe<Nat> =
                                Feedback.Bool.case(Maybe<Nat>,
                                  Feedback.feedback_eq(fl, fb),
                                  Feedback.Bool.case(Maybe<Nat>,
                                    Feedback.word_eq(g, a), Some{1n},
                                    Tree.depth.bump(rf)),
                                  Tree.depth.go(rest, fb, a))
                              Equal.trans(Maybe<Nat>,
                                Tree.depth.bump(lz), Tree.depth.bump(rf), rhs, e0,
                                Equal.sym(Maybe<Nat>, rhs, Tree.depth.bump(rf),
                                  Equal.trans(Maybe<Nat>, rhs,
                                    Feedback.Bool.case(Maybe<Nat>,
                                      Feedback.word_eq(g, a), Some{1n},
                                      Tree.depth.bump(rf)),
                                    Tree.depth.bump(rf), e1, e2)))

def FC.dtop_eq(+eqw: Bool, +g: +List<Nat>, +kids: +List<Tree.Child>,
    +a: +List<Nat>, +ew: {eqw == Check.nat_eq(g, a) : Bool},
    +hs: {Maybe.is_some(&1, Nat, Check.dtop(eqw, Tree.Node{g, kids}, a))
          == True{} : Bool}) ->
  {Check.dtop(eqw, Tree.Node{g, kids}, a)
   == Tree.depth(Tree.Node{g, kids}, a) : Maybe<Nat>}:
  match eqw:
    case True{}:
      down : Maybe<Nat> =
        Tree.depth.bump(Tree.depth.go(kids, Feedback.feedback(g, a), a))
      Equal.sym(Maybe<Nat>,
        Feedback.Bool.case(Maybe<Nat>, Feedback.word_eq(g, a), Some{1n}, down),
        Some{1n},
        Equal.cong(Bool, Maybe<Nat>,
          b => Feedback.Bool.case(Maybe<Nat>, b, Some{1n}, down),
          Feedback.word_eq(g, a), True{}, FC.we_eq(g, a, True{}, ew)))
    case False{}:
      down : Maybe<Nat> =
        Tree.depth.bump(Tree.depth.go(kids, Feedback.feedback(g, a), a))
      lz : Maybe<Nat> =
        Check.dgo(1000000n, False{}, False{}, False{}, kids,
          Feedback.feedback(g, a), a)
      +ih : {lz == Tree.depth.go(kids, Feedback.feedback(g, a), a)
             : Maybe<Nat>} =
        FC.dgo_eq(1000000n, False{}, False{}, False{}, kids,
          Feedback.feedback(g, a), a, Unit{}, FC.bump_some(lz, hs))
      Equal.trans(Maybe<Nat>, Tree.depth.bump(lz), down,
        Feedback.Bool.case(Maybe<Nat>, Feedback.word_eq(g, a), Some{1n}, down),
        Equal.cong(Maybe<Nat>, Maybe<Nat>, Tree.depth.bump, lz,
          Tree.depth.go(kids, Feedback.feedback(g, a), a), ih),
        Equal.sym(Maybe<Nat>,
          Feedback.Bool.case(Maybe<Nat>, Feedback.word_eq(g, a), Some{1n}, down),
          down,
          Equal.cong(Bool, Maybe<Nat>,
            b => Feedback.Bool.case(Maybe<Nat>, b, Some{1n}, down),
            Feedback.word_eq(g, a), False{}, FC.we_eq(g, a, False{}, ew))))

def FC.depth_f_eq(+t: Tree.Tree, +a: +List<Nat>,
    +hs: {Maybe.is_some(&1, Nat, Check.depth_f(t, a)) == True{} : Bool}) ->
  {Check.depth_f(t, a) == Tree.depth(t, a) : Maybe<Nat>}:
  match t:
    case Tree.Node{+g, +kids}:
      FC.dtop_eq(Check.nat_eq(g, a), g, kids, a, {==}, hs)

def FC.all_have_depth_of_f(+t: Tree.Tree, +S: +List<+List<Nat>>,
    +h: {Check.all_have_depth_f(t, S) == True{} : Bool}) ->
  Tree.AllHaveDepth(t, S):
  match S:
    case Nil{}:
      Unit{}
    case Con{+w, +rest}:
      +hw : {Maybe.is_some(&1, Nat, Check.depth_f(t, w)) == True{} : Bool} =
        Logic.Proof.and_true_l(Maybe.is_some(&1, Nat, Check.depth_f(t, w)),
          Check.all_have_depth_f(t, rest), h)
      (Equal.trans(Bool,
         Maybe.is_some(&1, Nat, Tree.depth(t, w)),
         Maybe.is_some(&1, Nat, Check.depth_f(t, w)), True{},
         Equal.cong(Maybe<Nat>, Bool, x => Maybe.is_some(&1, Nat, x),
           Tree.depth(t, w), Check.depth_f(t, w),
           Equal.sym(Maybe<Nat>, Check.depth_f(t, w), Tree.depth(t, w),
             FC.depth_f_eq(t, w, hw))),
         hw),
       FC.all_have_depth_of_f(t, rest,
         Logic.Proof.and_true_r(Maybe.is_some(&1, Nat, Check.depth_f(t, w)),
           Check.all_have_depth_f(t, rest), h)))

def FC.cost_f_eq(+t: Tree.Tree, +S: +List<+List<Nat>>,
    +h: {Check.all_have_depth_f(t, S) == True{} : Bool}) ->
  {Check.cost_f(t, S) == Tree.cost(t, S) : Nat}:
  match S:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      +hw : {Maybe.is_some(&1, Nat, Check.depth_f(t, w)) == True{} : Bool} =
        Logic.Proof.and_true_l(Maybe.is_some(&1, Nat, Check.depth_f(t, w)),
          Check.all_have_depth_f(t, rest), h)
      +hr : {Check.all_have_depth_f(t, rest) == True{} : Bool} =
        Logic.Proof.and_true_r(Maybe.is_some(&1, Nat, Check.depth_f(t, w)),
          Check.all_have_depth_f(t, rest), h)
      +d1 : Nat = Maybe.default(&1, Nat, Check.depth_f(t, w), 0n)
      +d2 : Nat = Maybe.default(&1, Nat, Tree.depth(t, w), 0n)
      Equal.trans(Nat,
        Nat.add(d1, Check.cost_f(t, rest)),
        Nat.add(d2, Check.cost_f(t, rest)),
        Nat.add(d2, Tree.cost(t, rest)),
        Equal.cong(Nat, Nat, x => Nat.add(x, Check.cost_f(t, rest)), d1, d2,
          Equal.cong(Maybe<Nat>, Nat, x => Maybe.default(&1, Nat, x, 0n),
            Check.depth_f(t, w), Tree.depth(t, w), FC.depth_f_eq(t, w, hw))),
        Equal.cong(Nat, Nat, x => Nat.add(d2, x),
          Check.cost_f(t, rest), Tree.cost(t, rest),
          FC.cost_f_eq(t, rest, hr)))

# ---------------------------------------------------------------------------
# The check: an accepted tree is valid, with cost at most the claimed value
# ---------------------------------------------------------------------------

def FC.ok_sound(+t: Tree.Tree, +G: +List<+List<Nat>>, +S: +List<+List<Nat>>,
    +v: U32, +h: {Check.ok(t, G, S, v) == True{} : Bool}) ->
  Tree.Valid(t, G, S) &
  {Nat.is_le(Tree.cost(t, S), U32.to_nat(v)) == True{} : Bool}:
  +hv : {Check.valid_f(t, G, S) == True{} : Bool} =
    Logic.Proof.and_true_l(Check.valid_f(t, G, S),
      Nat.is_le(Check.cost_f(t, S), U32.to_nat(v)), h)
  +hc : {Nat.is_le(Check.cost_f(t, S), U32.to_nat(v)) == True{} : Bool} =
    Logic.Proof.and_true_r(Check.valid_f(t, G, S),
      Nat.is_le(Check.cost_f(t, S), U32.to_nat(v)), h)
  +ht : {Check.tree_in_f(t, G) == True{} : Bool} =
    Logic.Proof.and_true_l(Check.tree_in_f(t, G),
      Check.all_have_depth_f(t, S), hv)
  +hd : {Check.all_have_depth_f(t, S) == True{} : Bool} =
    Logic.Proof.and_true_r(Check.tree_in_f(t, G),
      Check.all_have_depth_f(t, S), hv)
  ((FC.tree_in_of_f(t, G, ht), FC.all_have_depth_of_f(t, S, hd)),
   Equal.trans(Bool,
     Nat.is_le(Tree.cost(t, S), U32.to_nat(v)),
     Nat.is_le(Check.cost_f(t, S), U32.to_nat(v)), True{},
     Equal.cong(Nat, Bool, x => Nat.is_le(x, U32.to_nat(v)),
       Tree.cost(t, S), Check.cost_f(t, S),
       Equal.sym(Nat, Check.cost_f(t, S), Tree.cost(t, S),
         FC.cost_f_eq(t, S, hd))),
     hc))
