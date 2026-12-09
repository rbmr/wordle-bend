# Soundness of loading the input word tables (`src/fast/main.bend` and
# `src/fast/tab.bend`).
#
# Proves:
# 1. Relabelling invariance of `Feedback.feedback` (`WL.feedback_relab`,
#    `WL.feedback_relab_sub65`) for any relabelling injective across the letters
#    of guess and answer, instantiated to `x => Nat.sub(x, 65n)` on `65..90`.
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ../src/feedback.bend as Feedback

# ---------------------------------------------------------------------------
# Section 1: Relabelling invariance of Feedback.feedback
# ---------------------------------------------------------------------------

def WL.map_nat(~f: Nat -> Nat, +xs: +List<Nat>) -> +List<Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, +t}:
      f(h) <> WL.map_nat(~f, t)

def WL.bool_eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case False{} False{}:
      True{}
    case False{} True{}:
      False{}
    case True{} False{}:
      False{}
    case True{} True{}:
      True{}

def WL.letter_inj_on(~f: Nat -> Nat, +x: Nat, +ys: +List<Nat>) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{+y, +t}:
      Bool.and(WL.bool_eq(Nat.is_eq(f(x), f(y)), Nat.is_eq(x, y)),
               WL.letter_inj_on(~f, x, t))

def WL.inj_across(~f: Nat -> Nat, +xs: +List<Nat>, +ys: +List<Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, +t}:
      Bool.and(WL.letter_inj_on(~f, x, ys), WL.inj_across(~f, t, ys))

def WL.bool_eq_true(a: Bool, b: Bool,
    e: {WL.bool_eq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(e))
    case True{} False{}:
      Empty.absurd({True{} == False{} : Bool}, Logic.Proof.false_ne_true(e))
    case True{} True{}:
      {==}

def WL.bool_eq_refl(a: Bool) -> {WL.bool_eq(a, a) == True{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

def WL.inj_across_tail_r(~f: Nat -> Nat, +xs: +List<Nat>, +wh: Nat,
    +wt: +List<Nat>, +h: {WL.inj_across(~f, xs, wh <> wt) == True{} : Bool}) ->
  {WL.inj_across(~f, xs, wt) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +xt}:
      +hx = Logic.Proof.and_true_l(WL.letter_inj_on(~f, x, wh <> wt),
              WL.inj_across(~f, xt, wh <> wt), h)
      +ht = Logic.Proof.and_true_r(WL.letter_inj_on(~f, x, wh <> wt),
              WL.inj_across(~f, xt, wh <> wt), h)
      +hx_wt = Logic.Proof.and_true_r(
                 WL.bool_eq(Nat.is_eq(f(x), f(wh)), Nat.is_eq(x, wh)),
                 WL.letter_inj_on(~f, x, wt), hx)
      Logic.Proof.and_intro(
        WL.letter_inj_on(~f, x, wt),
        WL.inj_across(~f, xt, wt),
        hx_wt,
        WL.inj_across_tail_r(~f, xt, wh, wt, ht))

def WL.letter_inj_bool_case(~f: Nat -> Nat, +x: Nat, +wh: Nat,
    b: Bool, +ng: +List<Nat>,
    +eh: {WL.bool_eq(Nat.is_eq(f(x), f(wh)), Nat.is_eq(x, wh)) == True{} : Bool},
    +eng: {WL.letter_inj_on(~f, x, ng) == True{} : Bool}) ->
  {WL.letter_inj_on(~f, x, Feedback.Bool.case(+List<Nat>, b, ng, wh <> ng)) == True{} : Bool}:
  match b:
    case True{}:
      eng
    case False{}:
      Logic.Proof.and_intro(
        WL.bool_eq(Nat.is_eq(f(x), f(wh)), Nat.is_eq(x, wh)),
        WL.letter_inj_on(~f, x, ng),
        eh, eng)

def WL.letter_inj_non_green(~f: Nat -> Nat, +x: Nat, +g: +List<Nat>, +w: +List<Nat>,
    +h: {WL.letter_inj_on(~f, x, w) == True{} : Bool}) ->
  {WL.letter_inj_on(~f, x, Feedback.non_green(g, w)) == True{} : Bool}:
  match g w:
    case Nil{} _:
      {==}
    case Con{+gh, +gt} Nil{}:
      {==}
    case Con{+gh, +gt} Con{+wh, +wt}:
      +ht = Logic.Proof.and_true_r(
              WL.bool_eq(Nat.is_eq(f(x), f(wh)), Nat.is_eq(x, wh)),
              WL.letter_inj_on(~f, x, wt), h)
      +hh = Logic.Proof.and_true_l(
              WL.bool_eq(Nat.is_eq(f(x), f(wh)), Nat.is_eq(x, wh)),
              WL.letter_inj_on(~f, x, wt), h)
      +ih = WL.letter_inj_non_green(~f, x, gt, wt, ht)
      WL.letter_inj_bool_case(~f, x, wh, Nat.is_eq(gh, wh),
        Feedback.non_green(gt, wt), hh, ih)

def WL.inj_across_non_green(~f: Nat -> Nat, +xs: +List<Nat>, +g: +List<Nat>,
    +w: +List<Nat>, +h: {WL.inj_across(~f, xs, w) == True{} : Bool}) ->
  {WL.inj_across(~f, xs, Feedback.non_green(g, w)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +hx = Logic.Proof.and_true_l(WL.letter_inj_on(~f, x, w),
              WL.inj_across(~f, t, w), h)
      +ht = Logic.Proof.and_true_r(WL.letter_inj_on(~f, x, w),
              WL.inj_across(~f, t, w), h)
      Logic.Proof.and_intro(
        WL.letter_inj_on(~f, x, Feedback.non_green(g, w)),
        WL.inj_across(~f, t, Feedback.non_green(g, w)),
        WL.letter_inj_non_green(~f, x, g, w, hx),
        WL.inj_across_non_green(~f, t, g, w, ht))

def WL.letter_inj_consume_pool(~f: Nat -> Nat, +x: Nat, +z: Nat,
    +pool: +List<Nat>, same: Bool,
    +h: {WL.letter_inj_on(~f, x, pool) == True{} : Bool}) ->
  {WL.letter_inj_on(~f, x, Feedback.consume_pool(z, pool, same)) == True{} : Bool}:
  match pool same:
    case Nil{} _:
      {==}
    case Con{+ph, +pt} True{}:
      Logic.Proof.and_true_r(
        WL.bool_eq(Nat.is_eq(f(x), f(ph)), Nat.is_eq(x, ph)),
        WL.letter_inj_on(~f, x, pt), h)
    case Con{+ph, +pt} False{}:
      +hh = Logic.Proof.and_true_l(
              WL.bool_eq(Nat.is_eq(f(x), f(ph)), Nat.is_eq(x, ph)),
              WL.letter_inj_on(~f, x, pt), h)
      +ht = Logic.Proof.and_true_r(
              WL.bool_eq(Nat.is_eq(f(x), f(ph)), Nat.is_eq(x, ph)),
              WL.letter_inj_on(~f, x, pt), h)
      Logic.Proof.and_intro(
        WL.bool_eq(Nat.is_eq(f(x), f(ph)), Nat.is_eq(x, ph)),
        WL.letter_inj_on(~f, x, Feedback.consume_pool(z, pt, Feedback.next_letter_same(z, pt))),
        hh,
        WL.letter_inj_consume_pool(~f, x, z, pt, Feedback.next_letter_same(z, pt), ht))

def WL.inj_across_consume_pool(~f: Nat -> Nat, +xs: +List<Nat>, +z: Nat,
    +pool: +List<Nat>, +same: Bool,
    +h: {WL.inj_across(~f, xs, pool) == True{} : Bool}) ->
  {WL.inj_across(~f, xs, Feedback.consume_pool(z, pool, same)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +hx = Logic.Proof.and_true_l(WL.letter_inj_on(~f, x, pool),
              WL.inj_across(~f, t, pool), h)
      +ht = Logic.Proof.and_true_r(WL.letter_inj_on(~f, x, pool),
              WL.inj_across(~f, t, pool), h)
      Logic.Proof.and_intro(
        WL.letter_inj_on(~f, x, Feedback.consume_pool(z, pool, same)),
        WL.inj_across(~f, t, Feedback.consume_pool(z, pool, same)),
        WL.letter_inj_consume_pool(~f, x, z, pool, same, hx),
        WL.inj_across_consume_pool(~f, t, z, pool, same, ht))

def WL.next_same_map(~f: Nat -> Nat, +g: +List<Nat>, +w: +List<Nat>,
    +h: {WL.inj_across(~f, g, w) == True{} : Bool}) ->
  {Feedback.next_same(WL.map_nat(~f, g), WL.map_nat(~f, w))
   == Feedback.next_same(g, w) : Bool}:
  match g w:
    case Nil{} _:
      {==}
    case Con{+gh, +gt} Nil{}:
      {==}
    case Con{+gh, +gt} Con{+wh, +wt}:
      +hgh = Logic.Proof.and_true_l(WL.letter_inj_on(~f, gh, wh <> wt),
               WL.inj_across(~f, gt, wh <> wt), h)
      +heq = Logic.Proof.and_true_l(
               WL.bool_eq(Nat.is_eq(f(gh), f(wh)), Nat.is_eq(gh, wh)),
               WL.letter_inj_on(~f, gh, wt), hgh)
      WL.bool_eq_true(Nat.is_eq(f(gh), f(wh)), Nat.is_eq(gh, wh), heq)

def WL.non_green_map_case(~f: Nat -> Nat, +wh: Nat, b: Bool,
    +ng1: +List<Nat>, +ng2: +List<Nat>,
    eng: {ng1 == WL.map_nat(~f, ng2) : +List<Nat>}) ->
  {Feedback.Bool.case(+List<Nat>, b, ng1, f(wh) <> ng1)
   == WL.map_nat(~f, Feedback.Bool.case(+List<Nat>, b, ng2, wh <> ng2)) : +List<Nat>}:
  match b:
    case True{}:
      eng
    case False{}:
      Equal.cong(+List<Nat>, +List<Nat>, xs => f(wh) <> xs,
        ng1, WL.map_nat(~f, ng2), eng)

def WL.non_green_map(~f: Nat -> Nat, +g: +List<Nat>, +w: +List<Nat>,
    +h: {WL.inj_across(~f, g, w) == True{} : Bool}) ->
  {Feedback.non_green(WL.map_nat(~f, g), WL.map_nat(~f, w))
   == WL.map_nat(~f, Feedback.non_green(g, w)) : +List<Nat>}:
  match g w:
    case Nil{} _:
      {==}
    case Con{+gh, +gt} Nil{}:
      {==}
    case Con{+gh, +gt} Con{+wh, +wt}:
      +hgh = Logic.Proof.and_true_l(WL.letter_inj_on(~f, gh, wh <> wt),
               WL.inj_across(~f, gt, wh <> wt), h)
      +hgt = Logic.Proof.and_true_r(WL.letter_inj_on(~f, gh, wh <> wt),
               WL.inj_across(~f, gt, wh <> wt), h)
      +heq = WL.bool_eq_true(Nat.is_eq(f(gh), f(wh)), Nat.is_eq(gh, wh),
               Logic.Proof.and_true_l(
                 WL.bool_eq(Nat.is_eq(f(gh), f(wh)), Nat.is_eq(gh, wh)),
                 WL.letter_inj_on(~f, gh, wt), hgh))
      +hgt_wt = WL.inj_across_tail_r(~f, gt, wh, wt, hgt)
      +ih = WL.non_green_map(~f, gt, wt, hgt_wt)
      %Equal.sym(Bool, Nat.is_eq(f(gh), f(wh)), Nat.is_eq(gh, wh), heq) : {
        Feedback.Bool.case(+List<Nat>, _,
          Feedback.non_green(WL.map_nat(~f, gt), WL.map_nat(~f, wt)),
          f(wh) <> Feedback.non_green(WL.map_nat(~f, gt), WL.map_nat(~f, wt)))
        == WL.map_nat(~f, Feedback.Bool.case(+List<Nat>, Nat.is_eq(gh, wh),
             Feedback.non_green(gt, wt), wh <> Feedback.non_green(gt, wt))) : +List<Nat>}
      WL.non_green_map_case(~f, wh, Nat.is_eq(gh, wh),
        Feedback.non_green(WL.map_nat(~f, gt), WL.map_nat(~f, wt)),
        Feedback.non_green(gt, wt), ih)

def WL.next_letter_same_map(~f: Nat -> Nat, +x: Nat, +pool: +List<Nat>,
    +h: {WL.letter_inj_on(~f, x, pool) == True{} : Bool}) ->
  {Feedback.next_letter_same(f(x), WL.map_nat(~f, pool))
   == Feedback.next_letter_same(x, pool) : Bool}:
  match pool:
    case Nil{}:
      {==}
    case Con{+ph, +pt}:
      WL.bool_eq_true(Nat.is_eq(f(x), f(ph)), Nat.is_eq(x, ph),
        Logic.Proof.and_true_l(
          WL.bool_eq(Nat.is_eq(f(x), f(ph)), Nat.is_eq(x, ph)),
          WL.letter_inj_on(~f, x, pt), h))

def WL.consume_color_map(~f: Nat -> Nat, +x: Nat, +pool: +List<Nat>, same: Bool,
    +hsame: {same == Feedback.next_letter_same(x, pool) : Bool},
    +h: {WL.letter_inj_on(~f, x, pool) == True{} : Bool}) ->
  {Feedback.consume_color(f(x), WL.map_nat(~f, pool), same)
   == Feedback.consume_color(x, pool, same) : Feedback.Color}:
  match pool same:
    case Nil{} _:
      {==}
    case Con{+ph, +pt} True{}:
      {==}
    case Con{+ph, +pt} False{}:
      +ht = Logic.Proof.and_true_r(
              WL.bool_eq(Nat.is_eq(f(x), f(ph)), Nat.is_eq(x, ph)),
              WL.letter_inj_on(~f, x, pt), h)
      +enls = WL.next_letter_same_map(~f, x, pt, ht)
      %Equal.sym(Bool, Feedback.next_letter_same(f(x), WL.map_nat(~f, pt)),
                 Feedback.next_letter_same(x, pt), enls) : {
        Feedback.consume_color(f(x), WL.map_nat(~f, pt), _)
        == Feedback.consume_color(x, pt, Feedback.next_letter_same(x, pt)) : Feedback.Color}
      WL.consume_color_map(~f, x, pt, Feedback.next_letter_same(x, pt), {==}, ht)

def WL.consume_pool_map(~f: Nat -> Nat, +x: Nat, +pool: +List<Nat>, same: Bool,
    +hsame: {same == Feedback.next_letter_same(x, pool) : Bool},
    +h: {WL.letter_inj_on(~f, x, pool) == True{} : Bool}) ->
  {Feedback.consume_pool(f(x), WL.map_nat(~f, pool), same)
   == WL.map_nat(~f, Feedback.consume_pool(x, pool, same)) : +List<Nat>}:
  match pool same:
    case Nil{} _:
      {==}
    case Con{+ph, +pt} True{}:
      {==}
    case Con{+ph, +pt} False{}:
      +ht = Logic.Proof.and_true_r(
              WL.bool_eq(Nat.is_eq(f(x), f(ph)), Nat.is_eq(x, ph)),
              WL.letter_inj_on(~f, x, pt), h)
      +enls = WL.next_letter_same_map(~f, x, pt, ht)
      %Equal.sym(Bool, Feedback.next_letter_same(f(x), WL.map_nat(~f, pt)),
                 Feedback.next_letter_same(x, pt), enls) : {
        f(ph) <> Feedback.consume_pool(f(x), WL.map_nat(~f, pt), _)
        == f(ph) <> WL.map_nat(~f, Feedback.consume_pool(x, pt, Feedback.next_letter_same(x, pt))) : +List<Nat>}
      Equal.cong(+List<Nat>, +List<Nat>, xs => f(ph) <> xs,
        Feedback.consume_pool(f(x), WL.map_nat(~f, pt), Feedback.next_letter_same(x, pt)),
        WL.map_nat(~f, Feedback.consume_pool(x, pt, Feedback.next_letter_same(x, pt))),
        WL.consume_pool_map(~f, x, pt, Feedback.next_letter_same(x, pt), {==}, ht))

def WL.next_same_nil_r(+g: +List<Nat>) ->
  {Feedback.next_same(g, Nil{}) == False{} : Bool}:
  match g:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def WL.inj_across_nil_r(~f: Nat -> Nat, +g: +List<Nat>) ->
  {WL.inj_across(~f, g, Nil{}) == True{} : Bool}:
  match g:
    case Nil{}:
      {==}
    case Con{_, +gt}:
      WL.inj_across_nil_r(~f, gt)

def WL.feedback_go_map(~f: Nat -> Nat, +g: +List<Nat>, +w: +List<Nat>,
    +pool: +List<Nat>, same: Bool,
    +hsame: {same == Feedback.next_same(g, w) : Bool},
    +hgw: {WL.inj_across(~f, g, w) == True{} : Bool},
    +hgp: {WL.inj_across(~f, g, pool) == True{} : Bool}) ->
  {Feedback.feedback.go(WL.map_nat(~f, g), WL.map_nat(~f, w), WL.map_nat(~f, pool), same)
   == Feedback.feedback.go(g, w, pool, same) : +List<Feedback.Color>}:
  match g w same:
    case Nil{} _ _:
      {==}
    case Con{+gh, +gt} Nil{} _:
      +ih = WL.feedback_go_map(~f, gt, Nil{}, Nil{}, False{},
              Equal.sym(Bool, Feedback.next_same(gt, Nil{}), False{}, WL.next_same_nil_r(gt)),
              WL.inj_across_nil_r(~f, gt),
              WL.inj_across_nil_r(~f, gt))
      Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>,
        xs => Feedback.Gray{} <> xs,
        Feedback.feedback.go(WL.map_nat(~f, gt), Nil{}, Nil{}, False{}),
        Feedback.feedback.go(gt, Nil{}, Nil{}, False{}),
        ih)
    case Con{+gh, +gt} Con{+wh, +wt} True{}:
      +hgt_w = Logic.Proof.and_true_r(WL.letter_inj_on(~f, gh, wh <> wt),
                 WL.inj_across(~f, gt, wh <> wt), hgw)
      +hgt_wt = WL.inj_across_tail_r(~f, gt, wh, wt, hgt_w)
      +hgt_p = Logic.Proof.and_true_r(WL.letter_inj_on(~f, gh, pool),
                 WL.inj_across(~f, gt, pool), hgp)
      +ens_gt = WL.next_same_map(~f, gt, wt, hgt_wt)
      +ih = WL.feedback_go_map(~f, gt, wt, pool, Feedback.next_same(gt, wt),
              {==}, hgt_wt, hgt_p)
      %Equal.sym(Bool, Feedback.next_same(WL.map_nat(~f, gt), WL.map_nat(~f, wt)),
                 Feedback.next_same(gt, wt), ens_gt) : {
        Feedback.Green{} <> Feedback.feedback.go(WL.map_nat(~f, gt), WL.map_nat(~f, wt), WL.map_nat(~f, pool), _)
        == Feedback.Green{} <> Feedback.feedback.go(gt, wt, pool, Feedback.next_same(gt, wt)) : +List<Feedback.Color>}
      Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>,
        xs => Feedback.Green{} <> xs,
        Feedback.feedback.go(WL.map_nat(~f, gt), WL.map_nat(~f, wt), WL.map_nat(~f, pool), Feedback.next_same(gt, wt)),
        Feedback.feedback.go(gt, wt, pool, Feedback.next_same(gt, wt)),
        ih)
    case Con{+gh, +gt} Con{+wh, +wt} False{}:
      +hgt_w = Logic.Proof.and_true_r(WL.letter_inj_on(~f, gh, wh <> wt),
                 WL.inj_across(~f, gt, wh <> wt), hgw)
      +hgt_wt = WL.inj_across_tail_r(~f, gt, wh, wt, hgt_w)
      +hgh_p = Logic.Proof.and_true_l(WL.letter_inj_on(~f, gh, pool),
                 WL.inj_across(~f, gt, pool), hgp)
      +hgt_p = Logic.Proof.and_true_r(WL.letter_inj_on(~f, gh, pool),
                 WL.inj_across(~f, gt, pool), hgp)
      +ens_gt = WL.next_same_map(~f, gt, wt, hgt_wt)
      +enls = WL.next_letter_same_map(~f, gh, pool, hgh_p)
      +ec = WL.consume_color_map(~f, gh, pool, Feedback.next_letter_same(gh, pool), {==}, hgh_p)
      +ep = WL.consume_pool_map(~f, gh, pool, Feedback.next_letter_same(gh, pool), {==}, hgh_p)
      +hgt_cp = WL.inj_across_consume_pool(~f, gt, gh, pool, Feedback.next_letter_same(gh, pool), hgt_p)
      +ih = WL.feedback_go_map(~f, gt, wt,
              Feedback.consume_pool(gh, pool, Feedback.next_letter_same(gh, pool)),
              Feedback.next_same(gt, wt), {==}, hgt_wt, hgt_cp)
      %Equal.sym(Bool, Feedback.next_letter_same(f(gh), WL.map_nat(~f, pool)),
                 Feedback.next_letter_same(gh, pool), enls) : {
        Feedback.consume_color(f(gh), WL.map_nat(~f, pool), _)
        <> Feedback.feedback.go(WL.map_nat(~f, gt), WL.map_nat(~f, wt),
             Feedback.consume_pool(f(gh), WL.map_nat(~f, pool), _),
             Feedback.next_same(WL.map_nat(~f, gt), WL.map_nat(~f, wt)))
        == Feedback.consume_color(gh, pool, Feedback.next_letter_same(gh, pool))
        <> Feedback.feedback.go(gt, wt,
             Feedback.consume_pool(gh, pool, Feedback.next_letter_same(gh, pool)),
             Feedback.next_same(gt, wt)) : +List<Feedback.Color>}
      %Equal.sym(Bool, Feedback.next_same(WL.map_nat(~f, gt), WL.map_nat(~f, wt)),
                 Feedback.next_same(gt, wt), ens_gt) : {
        Feedback.consume_color(f(gh), WL.map_nat(~f, pool), Feedback.next_letter_same(gh, pool))
        <> Feedback.feedback.go(WL.map_nat(~f, gt), WL.map_nat(~f, wt),
             Feedback.consume_pool(f(gh), WL.map_nat(~f, pool), Feedback.next_letter_same(gh, pool)), _)
        == Feedback.consume_color(gh, pool, Feedback.next_letter_same(gh, pool))
        <> Feedback.feedback.go(gt, wt,
             Feedback.consume_pool(gh, pool, Feedback.next_letter_same(gh, pool)),
             Feedback.next_same(gt, wt)) : +List<Feedback.Color>}
      %Equal.sym(Feedback.Color,
                 Feedback.consume_color(f(gh), WL.map_nat(~f, pool), Feedback.next_letter_same(gh, pool)),
                 Feedback.consume_color(gh, pool, Feedback.next_letter_same(gh, pool)), ec) : {
        _ <> Feedback.feedback.go(WL.map_nat(~f, gt), WL.map_nat(~f, wt),
               Feedback.consume_pool(f(gh), WL.map_nat(~f, pool), Feedback.next_letter_same(gh, pool)),
               Feedback.next_same(gt, wt))
        == Feedback.consume_color(gh, pool, Feedback.next_letter_same(gh, pool))
        <> Feedback.feedback.go(gt, wt,
             Feedback.consume_pool(gh, pool, Feedback.next_letter_same(gh, pool)),
             Feedback.next_same(gt, wt)) : +List<Feedback.Color>}
      %Equal.sym(+List<Nat>,
                 Feedback.consume_pool(f(gh), WL.map_nat(~f, pool), Feedback.next_letter_same(gh, pool)),
                 WL.map_nat(~f, Feedback.consume_pool(gh, pool, Feedback.next_letter_same(gh, pool))), ep) : {
        Feedback.consume_color(gh, pool, Feedback.next_letter_same(gh, pool))
        <> Feedback.feedback.go(WL.map_nat(~f, gt), WL.map_nat(~f, wt), _, Feedback.next_same(gt, wt))
        == Feedback.consume_color(gh, pool, Feedback.next_letter_same(gh, pool))
        <> Feedback.feedback.go(gt, wt,
             Feedback.consume_pool(gh, pool, Feedback.next_letter_same(gh, pool)),
             Feedback.next_same(gt, wt)) : +List<Feedback.Color>}
      Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>,
        xs => Feedback.consume_color(gh, pool, Feedback.next_letter_same(gh, pool)) <> xs,
        Feedback.feedback.go(WL.map_nat(~f, gt), WL.map_nat(~f, wt),
          WL.map_nat(~f, Feedback.consume_pool(gh, pool, Feedback.next_letter_same(gh, pool))),
          Feedback.next_same(gt, wt)),
        Feedback.feedback.go(gt, wt,
          Feedback.consume_pool(gh, pool, Feedback.next_letter_same(gh, pool)),
          Feedback.next_same(gt, wt)),
        ih)

def WL.feedback_relab(~f: Nat -> Nat, +g: +List<Nat>, +w: +List<Nat>,
    +hinj: {WL.inj_across(~f, g, w) == True{} : Bool}) ->
  {Feedback.feedback(WL.map_nat(~f, g), WL.map_nat(~f, w))
   == Feedback.feedback(g, w) : +List<Feedback.Color>}:
  +eng = WL.non_green_map(~f, g, w, hinj)
  +ens = WL.next_same_map(~f, g, w, hinj)
  +hgp = WL.inj_across_non_green(~f, g, g, w, hinj)
  %Equal.sym(+List<Nat>,
             Feedback.non_green(WL.map_nat(~f, g), WL.map_nat(~f, w)),
             WL.map_nat(~f, Feedback.non_green(g, w)), eng) : {
    Feedback.feedback.go(WL.map_nat(~f, g), WL.map_nat(~f, w), _,
      Feedback.next_same(WL.map_nat(~f, g), WL.map_nat(~f, w)))
    == Feedback.feedback.go(g, w, Feedback.non_green(g, w), Feedback.next_same(g, w)) : +List<Feedback.Color>}
  %Equal.sym(Bool,
             Feedback.next_same(WL.map_nat(~f, g), WL.map_nat(~f, w)),
             Feedback.next_same(g, w), ens) : {
    Feedback.feedback.go(WL.map_nat(~f, g), WL.map_nat(~f, w),
      WL.map_nat(~f, Feedback.non_green(g, w)), _)
    == Feedback.feedback.go(g, w, Feedback.non_green(g, w), Feedback.next_same(g, w)) : +List<Feedback.Color>}
  WL.feedback_go_map(~f, g, w, Feedback.non_green(g, w),
    Feedback.next_same(g, w), {==}, hinj, hgp)

# Instantiation: x => x - 65 on letters in 65..90.
def WL.is_az_nat(+x: Nat) -> Bool:
  Bool.and(Nat.is_le(65n, x), Nat.is_le(x, 90n))

def WL.all_az_nat(+xs: +List<Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(WL.is_az_nat(h), WL.all_az_nat(t))

def WL.sub_inj_k(k: Nat, +x: Nat, +y: Nat,
    +hx: {Nat.is_le(k, x) == True{} : Bool},
    +hy: {Nat.is_le(k, y) == True{} : Bool}) ->
  {Nat.is_eq(Nat.sub(x, k), Nat.sub(y, k)) == Nat.is_eq(x, y) : Bool}:
  match k:
    case 0n:
      match x y:
        case 0n 0n:
          {==}
        case 0n 1n+yp:
          {==}
        case 1n+xp 0n:
          {==}
        case 1n+xp 1n+yp:
          {==}
    case 1n+kp:
      match x y:
        case 0n _:
          Empty.absurd({Nat.is_eq(Nat.sub(0n, 1n+kp), Nat.sub(y, 1n+kp)) == Nat.is_eq(0n, y) : Bool},
            Logic.Proof.false_ne_true(hx))
        case 1n+xp 0n:
          Empty.absurd({Nat.is_eq(Nat.sub(1n+xp, 1n+kp), Nat.sub(0n, 1n+kp)) == Nat.is_eq(1n+xp, 0n) : Bool},
            Logic.Proof.false_ne_true(hy))
        case 1n+xp 1n+yp:
          WL.sub_inj_k(kp, xp, yp, hx, hy)

def WL.sub65_inj(+x: Nat, +y: Nat,
    +hx: {WL.is_az_nat(x) == True{} : Bool},
    +hy: {WL.is_az_nat(y) == True{} : Bool}) ->
  {Nat.is_eq(Nat.sub(x, 65n), Nat.sub(y, 65n)) == Nat.is_eq(x, y) : Bool}:
  WL.sub_inj_k(65n, x, y,
    Logic.Proof.and_true_l(Nat.is_le(65n, x), Nat.is_le(x, 90n), hx),
    Logic.Proof.and_true_l(Nat.is_le(65n, y), Nat.is_le(y, 90n), hy))

def WL.letter_inj_sub65(+x: Nat, +ys: +List<Nat>,
    +hx: {WL.is_az_nat(x) == True{} : Bool},
    +hys: {WL.all_az_nat(ys) == True{} : Bool}) ->
  {WL.letter_inj_on(~(z => Nat.sub(z, 65n)), x, ys) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +yt}:
      +hy = Logic.Proof.and_true_l(WL.is_az_nat(y), WL.all_az_nat(yt), hys)
      +hyt = Logic.Proof.and_true_r(WL.is_az_nat(y), WL.all_az_nat(yt), hys)
      +eeq = WL.sub65_inj(x, y, hx, hy)
      +eb = Equal.trans(Bool,
              WL.bool_eq(Nat.is_eq(Nat.sub(x, 65n), Nat.sub(y, 65n)), Nat.is_eq(x, y)),
              WL.bool_eq(Nat.is_eq(x, y), Nat.is_eq(x, y)),
              True{},
              Equal.cong(Bool, Bool, b => WL.bool_eq(b, Nat.is_eq(x, y)),
                Nat.is_eq(Nat.sub(x, 65n), Nat.sub(y, 65n)), Nat.is_eq(x, y), eeq),
              WL.bool_eq_refl(Nat.is_eq(x, y)))
      Logic.Proof.and_intro(
        WL.bool_eq(Nat.is_eq(Nat.sub(x, 65n), Nat.sub(y, 65n)), Nat.is_eq(x, y)),
        WL.letter_inj_on(~(z => Nat.sub(z, 65n)), x, yt),
        eb,
        WL.letter_inj_sub65(x, yt, hx, hyt))

def WL.inj_across_sub65(+xs: +List<Nat>, +ys: +List<Nat>,
    +hxs: {WL.all_az_nat(xs) == True{} : Bool},
    +hys: {WL.all_az_nat(ys) == True{} : Bool}) ->
  {WL.inj_across(~(z => Nat.sub(z, 65n)), xs, ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +xt}:
      +hx = Logic.Proof.and_true_l(WL.is_az_nat(x), WL.all_az_nat(xt), hxs)
      +hxt = Logic.Proof.and_true_r(WL.is_az_nat(x), WL.all_az_nat(xt), hxs)
      Logic.Proof.and_intro(
        WL.letter_inj_on(~(z => Nat.sub(z, 65n)), x, ys),
        WL.inj_across(~(z => Nat.sub(z, 65n)), xt, ys),
        WL.letter_inj_sub65(x, ys, hx, hys),
        WL.inj_across_sub65(xt, ys, hxt, hys))

def WL.feedback_relab_sub65(+g: +List<Nat>, +w: +List<Nat>,
    +hg: {WL.all_az_nat(g) == True{} : Bool},
    +hw: {WL.all_az_nat(w) == True{} : Bool}) ->
  {Feedback.feedback(WL.map_nat(~(z => Nat.sub(z, 65n)), g),
                     WL.map_nat(~(z => Nat.sub(z, 65n)), w))
   == Feedback.feedback(g, w) : +List<Feedback.Color>}:
  WL.feedback_relab(~(z => Nat.sub(z, 65n)), g, w,
    WL.inj_across_sub65(g, w, hg, hw))
