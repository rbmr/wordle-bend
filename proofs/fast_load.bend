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
import ./array.bend as Arr
import ./fast_u32.bend as FU
import ./fast_arith.bend as FA
import ../src/feedback.bend as Feedback
import ../src/fast/tab.bend as T
import ../src/fast/arith.bend as A
import ../src/fast/main.bend as M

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

# ---------------------------------------------------------------------------
# Section 2 (Item 2): Parser agreement under valid_text
# ---------------------------------------------------------------------------

def WL.is_az_u32(+x: U32) -> Bool:
  Bool.and(U32.is_ge(x, 65), U32.is_le(x, 90))

def WL.and_false_r(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def WL.bool_true_of_not_false(b: Bool, h: {b == False{} : Bool} -> Empty) ->
  {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h({==}))

def WL.bool_false_of_not_true(b: Bool, h: {b == True{} : Bool} -> Empty) ->
  {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, h({==}))

def WL.nat_is_le_of_is_ge(a: Nat, b: Nat,
    h: {Nat.is_ge(b, a) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n _:
      NatProof.Nat.is_le_zero_l(b)
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(1n+ap, 0n) == True{} : Bool}, Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      WL.nat_is_le_of_is_ge(ap, bp, h)

def WL.nat_is_le_add_self_r(+a: Nat, +b: Nat) ->
  {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      NatProof.Nat.is_le_zero_l(b)
    case 1n+ap:
      WL.nat_is_le_add_self_r(ap, b)

def WL.lt_ne_u32(+a: U32, +b: U32,
    +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_eq(b, a) == False{} : Bool}:
  WL.bool_false_of_not_true(U32.is_eq(b, a), heq =>
    +enat : {Nat.is_eq(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool} =
      Equal.trans(Bool,
        Nat.is_eq(U32.to_nat(b), U32.to_nat(a)),
        U32.is_eq(b, a), True{},
        Equal.sym(Bool, U32.is_eq(b, a), Nat.is_eq(U32.to_nat(b), U32.to_nat(a)),
          FU.FU.u32_is_eq_nat(b, a)),
        heq)
    +eba : {U32.to_nat(b) == U32.to_nat(a) : Nat} =
      NatProof.NatPrf.is_eq_true(U32.to_nat(b), U32.to_nat(a), enat)
    +hlt : {Nat.is_lt(U32.to_nat(a), U32.to_nat(a)) == True{} : Bool} =
      %eba : {Nat.is_lt(U32.to_nat(a), _) == True{} : Bool}
      h
    NatProof.Nat.not_lt_self(U32.to_nat(a), hlt))

def WL.lt_le_false_u32(+a: U32, +b: U32,
    +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_le(b, a) == False{} : Bool}:
  WL.bool_false_of_not_true(U32.is_le(b, a), hle =>
    +enat : {Nat.is_le(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool} =
      Equal.trans(Bool,
        Nat.is_le(U32.to_nat(b), U32.to_nat(a)),
        U32.is_le(b, a), True{},
        Equal.sym(Bool, U32.is_le(b, a), Nat.is_le(U32.to_nat(b), U32.to_nat(a)),
          FU.FU.u32_is_le_nat(b, a)),
        hle)
    +hlt : {Nat.is_lt(U32.to_nat(a), U32.to_nat(a)) == True{} : Bool} =
      NatProof.Nat.is_lt_le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(a), h, enat)
    NatProof.Nat.not_lt_self(U32.to_nat(a), hlt))

def WL.az_ge65_nat(+x: U32, +h: {WL.is_az_u32(x) == True{} : Bool}) ->
  {Nat.is_le(65n, U32.to_nat(x)) == True{} : Bool}:
  +hge = Logic.Proof.and_true_l(U32.is_ge(x, 65), U32.is_le(x, 90), h)
  +hge_nat = Equal.trans(Bool,
               Nat.is_ge(U32.to_nat(x), 65n),
               U32.is_ge(x, 65), True{},
               Equal.sym(Bool, U32.is_ge(x, 65), Nat.is_ge(U32.to_nat(x), 65n),
                 FU.FU.u32_is_ge_nat(x, 65)),
               hge)
  WL.nat_is_le_of_is_ge(65n, U32.to_nat(x), hge_nat)

def WL.az_le90_nat(+x: U32, +h: {WL.is_az_u32(x) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(x), 90n) == True{} : Bool}:
  +hle = Logic.Proof.and_true_r(U32.is_ge(x, 65), U32.is_le(x, 90), h)
  Equal.trans(Bool,
    Nat.is_le(U32.to_nat(x), 90n),
    U32.is_le(x, 90), True{},
    Equal.sym(Bool, U32.is_le(x, 90), Nat.is_le(U32.to_nat(x), 90n),
      FU.FU.u32_is_le_nat(x, 90)),
    hle)

def WL.az_is_az_nat(+x: U32, +h: {WL.is_az_u32(x) == True{} : Bool}) ->
  {WL.is_az_nat(U32.to_nat(x)) == True{} : Bool}:
  Logic.Proof.and_intro(
    Nat.is_le(65n, U32.to_nat(x)),
    Nat.is_le(U32.to_nat(x), 90n),
    WL.az_ge65_nat(x, h),
    WL.az_le90_nat(x, h))

def WL.az_ne_10(+x: U32, +h: {WL.is_az_u32(x) == True{} : Bool}) ->
  {U32.is_eq(x, 10) == False{} : Bool}:
  +h65 = WL.az_ge65_nat(x, h)
  WL.lt_ne_u32(10, x,
    NatProof.Nat.is_lt_le_trans(10n, 65n, U32.to_nat(x), {==}, h65))

def WL.az_ne_13(+x: U32, +h: {WL.is_az_u32(x) == True{} : Bool}) ->
  {U32.is_eq(x, 13) == False{} : Bool}:
  +h65 = WL.az_ge65_nat(x, h)
  WL.lt_ne_u32(13, x,
    NatProof.Nat.is_lt_le_trans(13n, 65n, U32.to_nat(x), {==}, h65))

def WL.az_not_space(+x: U32, +h: {WL.is_az_u32(x) == True{} : Bool}) ->
  {Char.is_space(Chr{x}) == False{} : Bool}:
  +h65 = WL.az_ge65_nat(x, h)
  +ene32 = WL.lt_ne_u32(32, x,
             NatProof.Nat.is_lt_le_trans(32n, 65n, U32.to_nat(x), {==}, h65))
  +ele13 = WL.lt_le_false_u32(13, x,
             NatProof.Nat.is_lt_le_trans(13n, 65n, U32.to_nat(x), {==}, h65))
  %Equal.sym(Bool, U32.is_eq(x, 32), False{}, ene32) : {
    Bool.or(_, Bool.and(U32.is_ge(x, 9), U32.is_le(x, 13))) == False{} : Bool}
  %Equal.sym(Bool, U32.is_le(x, 13), False{}, ele13) : {
    Bool.and(U32.is_ge(x, 9), _) == False{} : Bool}
  WL.and_false_r(U32.is_ge(x, 9))

def WL.trim_word5(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32,
    +h0: {WL.is_az_u32(x0) == True{} : Bool},
    +h4: {WL.is_az_u32(x4) == True{} : Bool}) ->
  {String.trim(SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}}}})
   == SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}}}} : String}:
  +ns0 = WL.az_not_space(x0, h0)
  +ns4 = WL.az_not_space(x4, h4)
  +ts : String = SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}}}}
  +ets : {String.trim_start(ts) == ts : String} =
    %Equal.sym(Bool, Char.is_space(Chr{x0}), False{}, ns0) : {
      String.trim_start.if(SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}}}, Chr{x0}, _)
      == ts : String}
    {==}
  +rs : String = SCon{Chr{x4}, SCon{Chr{x3}, SCon{Chr{x2}, SCon{Chr{x1}, SCon{Chr{x0}, SNil{}}}}}}
  +ers : {String.trim_start(rs) == rs : String} =
    %Equal.sym(Bool, Char.is_space(Chr{x4}), False{}, ns4) : {
      String.trim_start.if(SCon{Chr{x3}, SCon{Chr{x2}, SCon{Chr{x1}, SCon{Chr{x0}, SNil{}}}}}, Chr{x4}, _)
      == rs : String}
    {==}
  %Equal.sym(String, String.trim_start(ts), ts, ets) : {
    String.reverse(String.trim_start(String.reverse(_))) == ts : String}
  %Equal.sym(String, String.trim_start(rs), rs, ers) : {
    String.reverse(_) == ts : String}
  {==}

# Structural representation of a valid input text as 5-letter lines.
type WL.Word5 is Data:
  W5{x0: U32, x1: U32, x2: U32, x3: U32, x4: U32}

type WL.Lines is Data:
  LEnd{}
  LLast{w: WL.Word5}
  LCons{w: WL.Word5, rest: WL.Lines}

def WL.word5_str(w: WL.Word5, rest: String) -> String:
  match w:
    case W5{x0, x1, x2, x3, x4}:
      SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, rest}}}}}

def WL.lines_to_str(ls: WL.Lines) -> String:
  match ls:
    case LEnd{}:
      SNil{}
    case LLast{w}:
      WL.word5_str(w, SNil{})
    case LCons{w, rest}:
      WL.word5_str(w, SCon{Chr{10}, WL.lines_to_str(rest)})

def WL.word5_to_nat_list(w: WL.Word5) -> +List<Nat>:
  match w:
    case W5{x0, x1, x2, x3, x4}:
      [U32.to_nat(x0), U32.to_nat(x1), U32.to_nat(x2), U32.to_nat(x3), U32.to_nat(x4)]

def WL.lines_to_words(ls: WL.Lines) -> +List<+List<Nat>>:
  match ls:
    case LEnd{}:
      Nil{}
    case LLast{w}:
      WL.word5_to_nat_list(w) <> Nil{}
    case LCons{w, rest}:
      WL.word5_to_nat_list(w) <> WL.lines_to_words(rest)

def WL.word5_ok(w: WL.Word5) -> Bool:
  match w:
    case W5{+x0, +x1, +x2, +x3, +x4}:
      Bool.and(WL.is_az_u32(x0),
        Bool.and(WL.is_az_u32(x1),
          Bool.and(WL.is_az_u32(x2),
            Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4)))))

def WL.lines_ok(ls: WL.Lines) -> Bool:
  match ls:
    case LEnd{}:
      True{}
    case LLast{w}:
      WL.word5_ok(w)
    case LCons{w, rest}:
      Bool.and(WL.word5_ok(w), WL.lines_ok(rest))

def WL.parse_lines(s: String) -> WL.Lines:
  match s:
    case SNil{}:
      LEnd{}
    case SCon{Chr{x0}, t0}:
      match t0:
        case SNil{}:
          LEnd{}
        case SCon{Chr{x1}, t1}:
          match t1:
            case SNil{}:
              LEnd{}
            case SCon{Chr{x2}, t2}:
              match t2:
                case SNil{}:
                  LEnd{}
                case SCon{Chr{x3}, t3}:
                  match t3:
                    case SNil{}:
                      LEnd{}
                    case SCon{Chr{x4}, rest}:
                      match rest:
                        case SNil{}:
                          LLast{W5{x0, x1, x2, x3, x4}}
                        case SCon{_, tail}:
                          LCons{W5{x0, x1, x2, x3, x4}, WL.parse_lines(tail)}

# Stepping M.valid_text_go.
def WL.valid_false(s: String, +k: U32) ->
  {M.valid_text_go(s, k, False{}) == False{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{_}, _}:
      {==}

def WL.dp_fst(-A: Data, -B: Data, p: Arr.Arr.DPair<A, B>) -> A:
  match p:
    case Arr.DPair{a, _}:
      a

def WL.dp_snd(-A: Data, -B: Data, p: Arr.Arr.DPair<A, B>) -> B:
  match p:
    case Arr.DPair{_, b}:
      b

def WL.valid_step_lt5_az_old(az: Bool, t: String, +k: U32,
    h: {M.valid_text_go(t, U32.add(k, 1), az) == True{} : Bool}) ->
  Arr.Arr.DPair<{az == True{} : Bool}, {M.valid_text_go(t, U32.add(k, 1), True{}) == True{} : Bool}>:
  match az:
    case False{}:
      +ef = Equal.trans(Bool, False{}, M.valid_text_go(t, U32.add(k, 1), False{}), True{},
              Equal.sym(Bool, M.valid_text_go(t, U32.add(k, 1), False{}), False{},
                WL.valid_false(t, U32.add(k, 1))),
              h)
      Empty.absurd(Arr.Arr.DPair<{False{} == True{} : Bool}, {M.valid_text_go(t, U32.add(k, 1), True{}) == True{} : Bool}>,
        Logic.Proof.false_ne_true(ef))
    case True{}:
      Arr.DPair{{==}, h}

def WL.valid_step_lt5_b(isnl: Bool, +k: U32,
    +hlt5: {U32.is_lt(k, 5) == True{} : Bool},
    +hne5: {U32.is_eq(k, 5) == False{} : Bool},
    +x: U32, t: String,
    +eisnl: {isnl == U32.is_eq(x, 10) : Bool},
    h: {M.valid_text_go(t,
          Bool.pick(U32, isnl, 0, U32.add(k, 1)),
          Bool.pick(Bool, isnl, U32.is_eq(k, 5),
            Bool.and(U32.is_lt(k, 5), WL.is_az_u32(x)))) == True{} : Bool}) ->
  Arr.Arr.DPair<{WL.is_az_u32(x) == True{} : Bool}, {M.valid_text_go(t, U32.add(k, 1), True{}) == True{} : Bool}>:
  match isnl:
    case True{}:
      +h2 : {M.valid_text_go(t, 0, False{}) == True{} : Bool} =
        %hne5 : {M.valid_text_go(t, 0, _) == True{} : Bool}
        h
      +ef = Equal.trans(Bool, False{}, M.valid_text_go(t, 0, False{}), True{},
              Equal.sym(Bool, M.valid_text_go(t, 0, False{}), False{}, WL.valid_false(t, 0)),
              h2)
      Empty.absurd(Arr.Arr.DPair<{WL.is_az_u32(x) == True{} : Bool}, {M.valid_text_go(t, U32.add(k, 1), True{}) == True{} : Bool}>,
        Logic.Proof.false_ne_true(ef))
    case False{}:
      +h2 : {M.valid_text_go(t, U32.add(k, 1), WL.is_az_u32(x)) == True{} : Bool} =
        %hlt5 : {M.valid_text_go(t, U32.add(k, 1), Bool.and(_, WL.is_az_u32(x))) == True{} : Bool}
        h
      WL.valid_step_lt5_az_old(WL.is_az_u32(x), t, k, h2)

def WL.valid_step_lt5_az(+k: U32,
    +hlt5: {U32.is_lt(k, 5) == True{} : Bool},
    +hne5: {U32.is_eq(k, 5) == False{} : Bool},
    +x: U32, t: String,
    h: {M.valid_text_go(SCon{Chr{x}, t}, k, True{}) == True{} : Bool}) ->
  {WL.is_az_u32(x) == True{} : Bool}:
  WL.dp_fst({WL.is_az_u32(x) == True{} : Bool},
    {M.valid_text_go(t, U32.add(k, 1), True{}) == True{} : Bool},
    WL.valid_step_lt5_b(U32.is_eq(x, 10), k, hlt5, hne5, x, t, {==}, h))

def WL.valid_step_lt5_next(+k: U32,
    +hlt5: {U32.is_lt(k, 5) == True{} : Bool},
    +hne5: {U32.is_eq(k, 5) == False{} : Bool},
    +x: U32, t: String,
    h: {M.valid_text_go(SCon{Chr{x}, t}, k, True{}) == True{} : Bool}) ->
  {M.valid_text_go(t, U32.add(k, 1), True{}) == True{} : Bool}:
  WL.dp_snd({WL.is_az_u32(x) == True{} : Bool},
    {M.valid_text_go(t, U32.add(k, 1), True{}) == True{} : Bool},
    WL.valid_step_lt5_b(U32.is_eq(x, 10), k, hlt5, hne5, x, t, {==}, h))

def WL.valid_step_k5_b(isnl: Bool, +x: U32, t: String,
    +eisnl: {isnl == U32.is_eq(x, 10) : Bool},
    h: {M.valid_text_go(t,
          Bool.pick(U32, isnl, 0, 6),
          Bool.pick(Bool, isnl, True{}, False{})) == True{} : Bool}) ->
  Arr.Arr.DPair<{U32.is_eq(x, 10) == True{} : Bool}, {M.valid_text_go(t, 0, True{}) == True{} : Bool}>:
  match isnl:
    case False{}:
      +ef = Equal.trans(Bool, False{}, M.valid_text_go(t, 6, False{}), True{},
              Equal.sym(Bool, M.valid_text_go(t, 6, False{}), False{}, WL.valid_false(t, 6)),
              h)
      Empty.absurd(Arr.Arr.DPair<{U32.is_eq(x, 10) == True{} : Bool}, {M.valid_text_go(t, 0, True{}) == True{} : Bool}>,
        Logic.Proof.false_ne_true(ef))
    case True{}:
      Arr.DPair{Equal.sym(Bool, True{}, U32.is_eq(x, 10), eisnl), h}

def WL.valid_step_k5_eq(+x: U32, t: String,
    h: {M.valid_text_go(SCon{Chr{x}, t}, 5, True{}) == True{} : Bool}) ->
  {U32.is_eq(x, 10) == True{} : Bool}:
  WL.dp_fst({U32.is_eq(x, 10) == True{} : Bool}, {M.valid_text_go(t, 0, True{}) == True{} : Bool},
    WL.valid_step_k5_b(U32.is_eq(x, 10), x, t, {==}, h))

def WL.valid_step_k5_next(+x: U32, t: String,
    h: {M.valid_text_go(SCon{Chr{x}, t}, 5, True{}) == True{} : Bool}) ->
  {M.valid_text_go(t, 0, True{}) == True{} : Bool}:
  WL.dp_snd({U32.is_eq(x, 10) == True{} : Bool}, {M.valid_text_go(t, 0, True{}) == True{} : Bool},
    WL.valid_step_k5_b(U32.is_eq(x, 10), x, t, {==}, h))

def WL.parse_lines_str(s: String,
    +h: {M.valid_text_go(s, 0, True{}) == True{} : Bool}) ->
  {s == WL.lines_to_str(WL.parse_lines(s)) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x0}, t0}:
      match t0:
        case SNil{}:
          +ht0 = WL.valid_step_lt5_next(0, {==}, {==}, x0, SNil{}, h)
          Empty.absurd({SCon{Chr{x0}, SNil{}} == WL.lines_to_str(LEnd{}) : String},
            Logic.Proof.false_ne_true(ht0))
        case SCon{Chr{+x1}, t1}:
          match t1:
            case SNil{}:
              +ht0 = WL.valid_step_lt5_next(0, {==}, {==}, x0, SCon{Chr{x1}, SNil{}}, h)
              +ht1 = WL.valid_step_lt5_next(1, {==}, {==}, x1, SNil{}, ht0)
              Empty.absurd({SCon{Chr{x0}, SCon{Chr{x1}, SNil{}}} == WL.lines_to_str(LEnd{}) : String},
                Logic.Proof.false_ne_true(ht1))
            case SCon{Chr{+x2}, t2}:
              match t2:
                case SNil{}:
                  +ht0 = WL.valid_step_lt5_next(0, {==}, {==}, x0, SCon{Chr{x1}, SCon{Chr{x2}, SNil{}}}, h)
                  +ht1 = WL.valid_step_lt5_next(1, {==}, {==}, x1, SCon{Chr{x2}, SNil{}}, ht0)
                  +ht2 = WL.valid_step_lt5_next(2, {==}, {==}, x2, SNil{}, ht1)
                  Empty.absurd({SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SNil{}}}} == WL.lines_to_str(LEnd{}) : String},
                    Logic.Proof.false_ne_true(ht2))
                case SCon{Chr{+x3}, t3}:
                  match t3:
                    case SNil{}:
                      +ht0 = WL.valid_step_lt5_next(0, {==}, {==}, x0, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SNil{}}}}, h)
                      +ht1 = WL.valid_step_lt5_next(1, {==}, {==}, x1, SCon{Chr{x2}, SCon{Chr{x3}, SNil{}}}, ht0)
                      +ht2 = WL.valid_step_lt5_next(2, {==}, {==}, x2, SCon{Chr{x3}, SNil{}}, ht1)
                      +ht3 = WL.valid_step_lt5_next(3, {==}, {==}, x3, SNil{}, ht2)
                      Empty.absurd({SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SNil{}}}}} == WL.lines_to_str(LEnd{}) : String},
                        Logic.Proof.false_ne_true(ht3))
                    case SCon{Chr{+x4}, rest}:
                      match rest:
                        case SNil{}:
                          {==}
                        case SCon{Chr{+x5}, +tail}:
                          +ht0 = WL.valid_step_lt5_next(0, {==}, {==}, x0,
                                   SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{x5}, tail}}}}}, h)
                          +ht1 = WL.valid_step_lt5_next(1, {==}, {==}, x1,
                                   SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{x5}, tail}}}}, ht0)
                          +ht2 = WL.valid_step_lt5_next(2, {==}, {==}, x2,
                                   SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{x5}, tail}}}, ht1)
                          +ht3 = WL.valid_step_lt5_next(3, {==}, {==}, x3,
                                   SCon{Chr{x4}, SCon{Chr{x5}, tail}}, ht2)
                          +hrest = WL.valid_step_lt5_next(4, {==}, {==}, x4,
                                     SCon{Chr{x5}, tail}, ht3)
                          +ex5 = WL.valid_step_k5_eq(x5, tail, hrest)
                          +htail = WL.valid_step_k5_next(x5, tail, hrest)
                          +ex5_10 : {x5 == 10 : U32} =
                            Arr.Arr.u32_is_eq_true(x5, 10, ex5)
                          +etail = WL.parse_lines_str(tail, htail)
                          %Equal.sym(U32, x5, 10, ex5_10) : {
                            SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{_}, tail}}}}}}
                            == SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{10}, WL.lines_to_str(WL.parse_lines(tail))}}}}}} : String}
                          Equal.cong(String, String,
                            z => SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{10}, z}}}}}},
                            tail, WL.lines_to_str(WL.parse_lines(tail)), etail)

def WL.parse_lines_ok(s: String,
    +h: {M.valid_text_go(s, 0, True{}) == True{} : Bool}) ->
  {WL.lines_ok(WL.parse_lines(s)) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x0}, t0}:
      match t0:
        case SNil{}:
          +ht0 = WL.valid_step_lt5_next(0, {==}, {==}, x0, SNil{}, h)
          Empty.absurd({WL.lines_ok(LEnd{}) == True{} : Bool}, Logic.Proof.false_ne_true(ht0))
        case SCon{Chr{+x1}, t1}:
          match t1:
            case SNil{}:
              +ht0 = WL.valid_step_lt5_next(0, {==}, {==}, x0, SCon{Chr{x1}, SNil{}}, h)
              +ht1 = WL.valid_step_lt5_next(1, {==}, {==}, x1, SNil{}, ht0)
              Empty.absurd({WL.lines_ok(LEnd{}) == True{} : Bool}, Logic.Proof.false_ne_true(ht1))
            case SCon{Chr{+x2}, t2}:
              match t2:
                case SNil{}:
                  +ht0 = WL.valid_step_lt5_next(0, {==}, {==}, x0, SCon{Chr{x1}, SCon{Chr{x2}, SNil{}}}, h)
                  +ht1 = WL.valid_step_lt5_next(1, {==}, {==}, x1, SCon{Chr{x2}, SNil{}}, ht0)
                  +ht2 = WL.valid_step_lt5_next(2, {==}, {==}, x2, SNil{}, ht1)
                  Empty.absurd({WL.lines_ok(LEnd{}) == True{} : Bool}, Logic.Proof.false_ne_true(ht2))
                case SCon{Chr{+x3}, t3}:
                  match t3:
                    case SNil{}:
                      +ht0 = WL.valid_step_lt5_next(0, {==}, {==}, x0, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SNil{}}}}, h)
                      +ht1 = WL.valid_step_lt5_next(1, {==}, {==}, x1, SCon{Chr{x2}, SCon{Chr{x3}, SNil{}}}, ht0)
                      +ht2 = WL.valid_step_lt5_next(2, {==}, {==}, x2, SCon{Chr{x3}, SNil{}}, ht1)
                      +ht3 = WL.valid_step_lt5_next(3, {==}, {==}, x3, SNil{}, ht2)
                      Empty.absurd({WL.lines_ok(LEnd{}) == True{} : Bool}, Logic.Proof.false_ne_true(ht3))
                    case SCon{Chr{+x4}, rest}:
                      match rest:
                        case SNil{}:
                          +hx0 = WL.valid_step_lt5_az(0, {==}, {==}, x0,
                                   SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}}}, h)
                          +ht0 = WL.valid_step_lt5_next(0, {==}, {==}, x0,
                                   SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}}}, h)
                          +hx1 = WL.valid_step_lt5_az(1, {==}, {==}, x1,
                                   SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}}, ht0)
                          +ht1 = WL.valid_step_lt5_next(1, {==}, {==}, x1,
                                   SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}}, ht0)
                          +hx2 = WL.valid_step_lt5_az(2, {==}, {==}, x2,
                                   SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}, ht1)
                          +ht2 = WL.valid_step_lt5_next(2, {==}, {==}, x2,
                                   SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}, ht1)
                          +hx3 = WL.valid_step_lt5_az(3, {==}, {==}, x3,
                                   SCon{Chr{x4}, SNil{}}, ht2)
                          +ht3 = WL.valid_step_lt5_next(3, {==}, {==}, x3,
                                   SCon{Chr{x4}, SNil{}}, ht2)
                          +hx4 = WL.valid_step_lt5_az(4, {==}, {==}, x4, SNil{}, ht3)
                          Logic.Proof.and_intro(WL.is_az_u32(x0),
                            Bool.and(WL.is_az_u32(x1),
                              Bool.and(WL.is_az_u32(x2),
                                Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4)))),
                            hx0,
                            Logic.Proof.and_intro(WL.is_az_u32(x1),
                              Bool.and(WL.is_az_u32(x2),
                                Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4))),
                              hx1,
                              Logic.Proof.and_intro(WL.is_az_u32(x2),
                                Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4)),
                                hx2,
                                Logic.Proof.and_intro(WL.is_az_u32(x3), WL.is_az_u32(x4), hx3, hx4))))
                        case SCon{Chr{+x5}, +tail}:
                          +hx0 = WL.valid_step_lt5_az(0, {==}, {==}, x0,
                                   SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{x5}, tail}}}}}, h)
                          +ht0 = WL.valid_step_lt5_next(0, {==}, {==}, x0,
                                   SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{x5}, tail}}}}}, h)
                          +hx1 = WL.valid_step_lt5_az(1, {==}, {==}, x1,
                                   SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{x5}, tail}}}}, ht0)
                          +ht1 = WL.valid_step_lt5_next(1, {==}, {==}, x1,
                                   SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{x5}, tail}}}}, ht0)
                          +hx2 = WL.valid_step_lt5_az(2, {==}, {==}, x2,
                                   SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{x5}, tail}}}, ht1)
                          +ht2 = WL.valid_step_lt5_next(2, {==}, {==}, x2,
                                   SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{x5}, tail}}}, ht1)
                          +hx3 = WL.valid_step_lt5_az(3, {==}, {==}, x3,
                                   SCon{Chr{x4}, SCon{Chr{x5}, tail}}, ht2)
                          +ht3 = WL.valid_step_lt5_next(3, {==}, {==}, x3,
                                   SCon{Chr{x4}, SCon{Chr{x5}, tail}}, ht2)
                          +hx4 = WL.valid_step_lt5_az(4, {==}, {==}, x4,
                                   SCon{Chr{x5}, tail}, ht3)
                          +hrest = WL.valid_step_lt5_next(4, {==}, {==}, x4,
                                     SCon{Chr{x5}, tail}, ht3)
                          +htail = WL.valid_step_k5_next(x5, tail, hrest)
                          +hw = Logic.Proof.and_intro(WL.is_az_u32(x0),
                                  Bool.and(WL.is_az_u32(x1),
                                    Bool.and(WL.is_az_u32(x2),
                                      Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4)))),
                                  hx0,
                                  Logic.Proof.and_intro(WL.is_az_u32(x1),
                                    Bool.and(WL.is_az_u32(x2),
                                      Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4))),
                                    hx1,
                                    Logic.Proof.and_intro(WL.is_az_u32(x2),
                                      Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4)),
                                      hx2,
                                      Logic.Proof.and_intro(WL.is_az_u32(x3), WL.is_az_u32(x4), hx3, hx4))))
                          Logic.Proof.and_intro(
                            WL.word5_ok(W5{x0, x1, x2, x3, x4}),
                            WL.lines_ok(WL.parse_lines(tail)),
                            hw, WL.parse_lines_ok(tail, htail))

# Parser agreement over WL.Lines.
def WL.lines_split_word5(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32,
    +h0: {WL.is_az_u32(x0) == True{} : Bool},
    +h1: {WL.is_az_u32(x1) == True{} : Bool},
    +h2: {WL.is_az_u32(x2) == True{} : Bool},
    +h3: {WL.is_az_u32(x3) == True{} : Bool},
    +h4: {WL.is_az_u32(x4) == True{} : Bool},
    rest: String, h: String, t: List<&2, String>,
    erest: {String.lines(rest) == h <> t : List<&2, String>}) ->
  {String.lines(WL.word5_str(W5{x0, x1, x2, x3, x4}, rest))
   == SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, h}}}}} <> t : List<&2, String>}:
  %Equal.sym(Bool, U32.is_eq(x0, 10), False{}, WL.az_ne_10(x0, h0)) : {
    String.split.fin(Chr{x0}, String.lines(SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, rest}}}}), _)
    == SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, h}}}}} <> t : List<&2, String>}
  %Equal.sym(Bool, U32.is_eq(x1, 10), False{}, WL.az_ne_10(x1, h1)) : {
    String.split.push(Chr{x0}, String.split.fin(Chr{x1}, String.lines(SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, rest}}}), _))
    == SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, h}}}}} <> t : List<&2, String>}
  %Equal.sym(Bool, U32.is_eq(x2, 10), False{}, WL.az_ne_10(x2, h2)) : {
    String.split.push(Chr{x0}, String.split.push(Chr{x1}, String.split.fin(Chr{x2}, String.lines(SCon{Chr{x3}, SCon{Chr{x4}, rest}}), _)))
    == SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, h}}}}} <> t : List<&2, String>}
  %Equal.sym(Bool, U32.is_eq(x3, 10), False{}, WL.az_ne_10(x3, h3)) : {
    String.split.push(Chr{x0}, String.split.push(Chr{x1}, String.split.push(Chr{x2}, String.split.fin(Chr{x3}, String.lines(SCon{Chr{x4}, rest}), _))))
    == SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, h}}}}} <> t : List<&2, String>}
  %Equal.sym(Bool, U32.is_eq(x4, 10), False{}, WL.az_ne_10(x4, h4)) : {
    String.split.push(Chr{x0}, String.split.push(Chr{x1}, String.split.push(Chr{x2}, String.split.push(Chr{x3}, String.split.fin(Chr{x4}, String.lines(rest), _)))))
    == SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, h}}}}} <> t : List<&2, String>}
  %Equal.sym(List<&2, String>, String.lines(rest), h <> t, erest) : {
    String.split.push(Chr{x0}, String.split.push(Chr{x1}, String.split.push(Chr{x2}, String.split.push(Chr{x3}, String.split.push(Chr{x4}, _)))))
    == SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, h}}}}} <> t : List<&2, String>}
  {==}

def WL.w5_h0(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32,
    +hw: {WL.word5_ok(W5{x0, x1, x2, x3, x4}) == True{} : Bool}) ->
  {WL.is_az_u32(x0) == True{} : Bool}:
  Logic.Proof.and_true_l(WL.is_az_u32(x0),
    Bool.and(WL.is_az_u32(x1), Bool.and(WL.is_az_u32(x2), Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4)))), hw)

def WL.w5_h1(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32,
    +hw: {WL.word5_ok(W5{x0, x1, x2, x3, x4}) == True{} : Bool}) ->
  {WL.is_az_u32(x1) == True{} : Bool}:
  +h14 = Logic.Proof.and_true_r(WL.is_az_u32(x0),
           Bool.and(WL.is_az_u32(x1), Bool.and(WL.is_az_u32(x2), Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4)))), hw)
  Logic.Proof.and_true_l(WL.is_az_u32(x1),
    Bool.and(WL.is_az_u32(x2), Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4))), h14)

def WL.w5_h2(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32,
    +hw: {WL.word5_ok(W5{x0, x1, x2, x3, x4}) == True{} : Bool}) ->
  {WL.is_az_u32(x2) == True{} : Bool}:
  +h14 = Logic.Proof.and_true_r(WL.is_az_u32(x0),
           Bool.and(WL.is_az_u32(x1), Bool.and(WL.is_az_u32(x2), Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4)))), hw)
  +h24 = Logic.Proof.and_true_r(WL.is_az_u32(x1),
           Bool.and(WL.is_az_u32(x2), Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4))), h14)
  Logic.Proof.and_true_l(WL.is_az_u32(x2),
    Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4)), h24)

def WL.w5_h3(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32,
    +hw: {WL.word5_ok(W5{x0, x1, x2, x3, x4}) == True{} : Bool}) ->
  {WL.is_az_u32(x3) == True{} : Bool}:
  +h14 = Logic.Proof.and_true_r(WL.is_az_u32(x0),
           Bool.and(WL.is_az_u32(x1), Bool.and(WL.is_az_u32(x2), Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4)))), hw)
  +h24 = Logic.Proof.and_true_r(WL.is_az_u32(x1),
           Bool.and(WL.is_az_u32(x2), Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4))), h14)
  +h34 = Logic.Proof.and_true_r(WL.is_az_u32(x2),
           Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4)), h24)
  Logic.Proof.and_true_l(WL.is_az_u32(x3), WL.is_az_u32(x4), h34)

def WL.w5_h4(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32,
    +hw: {WL.word5_ok(W5{x0, x1, x2, x3, x4}) == True{} : Bool}) ->
  {WL.is_az_u32(x4) == True{} : Bool}:
  +h14 = Logic.Proof.and_true_r(WL.is_az_u32(x0),
           Bool.and(WL.is_az_u32(x1), Bool.and(WL.is_az_u32(x2), Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4)))), hw)
  +h24 = Logic.Proof.and_true_r(WL.is_az_u32(x1),
           Bool.and(WL.is_az_u32(x2), Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4))), h14)
  +h34 = Logic.Proof.and_true_r(WL.is_az_u32(x2),
           Bool.and(WL.is_az_u32(x3), WL.is_az_u32(x4)), h24)
  Logic.Proof.and_true_r(WL.is_az_u32(x3), WL.is_az_u32(x4), h34)

def WL.words_of_lines_str(ls: WL.Lines, +hok: {WL.lines_ok(ls) == True{} : Bool}) ->
  {M.words_of_text(WL.lines_to_str(ls)) == WL.lines_to_words(ls) : +List<+List<Nat>>}:
  match ls:
    case LEnd{}:
      {==}
    case LLast{W5{+x0, +x1, +x2, +x3, +x4}}:
      +h0 = WL.w5_h0(x0, x1, x2, x3, x4, hok)
      +h1 = WL.w5_h1(x0, x1, x2, x3, x4, hok)
      +h2 = WL.w5_h2(x0, x1, x2, x3, x4, hok)
      +h3 = WL.w5_h3(x0, x1, x2, x3, x4, hok)
      +h4 = WL.w5_h4(x0, x1, x2, x3, x4, hok)
      +esplit = WL.lines_split_word5(x0, x1, x2, x3, x4, h0, h1, h2, h3, h4,
                  SNil{}, SNil{}, Nil{}, {==})
      +etrim = WL.trim_word5(x0, x1, x2, x3, x4, h0, h4)
      +wstr : String = SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}}}}
      %Equal.sym(List<&2, String>, String.lines(wstr), wstr <> Nil{}, esplit) : {
        M.words_of_lines(M.trimmed_lines(_))
        == WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4}) <> Nil{} : +List<+List<Nat>>}
      %Equal.sym(String, String.trim(wstr), wstr, etrim) : {
        M.words_of_lines(M.keep_line(_, Nil{}))
        == WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4}) <> Nil{} : +List<+List<Nat>>}
      {==}
    case LCons{W5{+x0, +x1, +x2, +x3, +x4}, +rest}:
      +hw = Logic.Proof.and_true_l(WL.word5_ok(W5{x0, x1, x2, x3, x4}), WL.lines_ok(rest), hok)
      +hr = Logic.Proof.and_true_r(WL.word5_ok(W5{x0, x1, x2, x3, x4}), WL.lines_ok(rest), hok)
      +h0 = WL.w5_h0(x0, x1, x2, x3, x4, hw)
      +h1 = WL.w5_h1(x0, x1, x2, x3, x4, hw)
      +h2 = WL.w5_h2(x0, x1, x2, x3, x4, hw)
      +h3 = WL.w5_h3(x0, x1, x2, x3, x4, hw)
      +h4 = WL.w5_h4(x0, x1, x2, x3, x4, hw)
      +esplit = WL.lines_split_word5(x0, x1, x2, x3, x4, h0, h1, h2, h3, h4,
                  SCon{Chr{10}, WL.lines_to_str(rest)},
                  SNil{}, String.lines(WL.lines_to_str(rest)), {==})
      +etrim = WL.trim_word5(x0, x1, x2, x3, x4, h0, h4)
      +ih = WL.words_of_lines_str(rest, hr)
      +wstr : String = SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}}}}
      %Equal.sym(List<&2, String>,
                 String.lines(WL.word5_str(W5{x0, x1, x2, x3, x4}, SCon{Chr{10}, WL.lines_to_str(rest)})),
                 wstr <> String.lines(WL.lines_to_str(rest)), esplit) : {
        M.words_of_lines(M.trimmed_lines(_))
        == WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4}) <> WL.lines_to_words(rest) : +List<+List<Nat>>}
      %Equal.sym(String, String.trim(wstr), wstr, etrim) : {
        M.words_of_lines(M.keep_line(_, M.trimmed_lines(String.lines(WL.lines_to_str(rest)))))
        == WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4}) <> WL.lines_to_words(rest) : +List<+List<Nat>>}
      Equal.cong(+List<+List<Nat>>, +List<+List<Nat>>,
        ws => WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4}) <> ws,
        M.words_of_text(WL.lines_to_str(rest)),
        WL.lines_to_words(rest), ih)

def WL.valid_text_is_go(s: String, h: {M.valid_text(s) == True{} : Bool}) ->
  {M.valid_text_go(s, 0, True{}) == True{} : Bool}:
  match s:
    case SNil{}:
      Empty.absurd({M.valid_text_go(SNil{}, 0, True{}) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case SCon{c, t}:
      h

def WL.words_of_text_eq(+s: String, +h: {M.valid_text(s) == True{} : Bool}) ->
  {M.words_of_text(s) == WL.lines_to_words(WL.parse_lines(s)) : +List<+List<Nat>>}:
  +hgo = WL.valid_text_is_go(s, h)
  +es = WL.parse_lines_str(s, hgo)
  +hok = WL.parse_lines_ok(s, hgo)
  %Equal.sym(String, s, WL.lines_to_str(WL.parse_lines(s)), es) : {
    M.words_of_text(_) == WL.lines_to_words(WL.parse_lines(s)) : +List<+List<Nat>>}
  WL.words_of_lines_str(WL.parse_lines(s), hok)

# Word count agreement.
def WL.lines_len(ls: WL.Lines) -> Nat:
  match ls:
    case LEnd{}:
      0n
    case LLast{_}:
      1n
    case LCons{_, rest}:
      1n+WL.lines_len(rest)

def WL.lines_to_words_len(ls: WL.Lines) ->
  {List.length(&2, +List<Nat>, WL.lines_to_words(ls)) == WL.lines_len(ls) : Nat}:
  match ls:
    case LEnd{}:
      {==}
    case LLast{W5{_, _, _, _, _}}:
      {==}
    case LCons{W5{_, _, _, _, _}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n,
        List.length(&2, +List<Nat>, WL.lines_to_words(rest)),
        WL.lines_len(rest),
        WL.lines_to_words_len(rest))

def WL.len_words_eq(ws: +List<+List<Nat>>) ->
  {M.len_words(ws) == List.length(&2, +List<Nat>, ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, n => 1n+n,
        M.len_words(rest), List.length(&2, +List<Nat>, rest),
        WL.len_words_eq(rest))

def WL.u32_add_zero_r(+u: U32) -> {U32.add(u, 0) == u : U32}:
  match u:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.adc(32n, w, Word.zero(32n), False{}, False{}), w,
        FA.FA.add_zero_r(32n, w))

def WL.mul_zero_l(+x: U32) -> {U32.mul(0, x) == 0 : U32}:
  match x:
    case U32{+w}:
      {==}

def WL.wc_az_step(+x: U32, +h: {WL.is_az_u32(x) == True{} : Bool},
    t: String, +k: U32, +n: U32) ->
  {T.wc_go(SCon{Chr{x}, t}, k, n) == T.wc_go(t, U32.add(k, 1), n) : U32}:
  +e10 : {A.eq01(x, 10) == 0 : U32} =
    Equal.trans(U32, A.eq01(x, 10), FA.FA.b01(U32.is_eq(x, 10)), 0,
      FA.FA.eq01_eq(x, 10),
      Equal.cong(Bool, U32, b => FA.FA.b01(b), U32.is_eq(x, 10), False{}, WL.az_ne_10(x, h)))
  +e13 : {A.eq01(x, 13) == 0 : U32} =
    Equal.trans(U32, A.eq01(x, 13), FA.FA.b01(U32.is_eq(x, 13)), 0,
      FA.FA.eq01_eq(x, 13),
      Equal.cong(Bool, U32, b => FA.FA.b01(b), U32.is_eq(x, 13), False{}, WL.az_ne_13(x, h)))
  %Equal.sym(U32, A.eq01(x, 10), 0, e10) : {
    T.wc_go(t, A.sel(U32.max(_, A.eq01(x, 13)), 0, U32.add(k, 1)),
               U32.add(n, U32.mul(U32.max(_, A.eq01(x, 13)), A.eq01(k, 5))))
    == T.wc_go(t, U32.add(k, 1), n) : U32}
  %Equal.sym(U32, A.eq01(x, 13), 0, e13) : {
    T.wc_go(t, A.sel(U32.max(0, _), 0, U32.add(k, 1)),
               U32.add(n, U32.mul(U32.max(0, _), A.eq01(k, 5))))
    == T.wc_go(t, U32.add(k, 1), n) : U32}
  %Equal.sym(U32, A.sel(0, 0, U32.add(k, 1)), U32.add(k, 1),
             FA.FA.sel_false(0, U32.add(k, 1))) : {
    T.wc_go(t, _, U32.add(n, U32.mul(0, A.eq01(k, 5)))) == T.wc_go(t, U32.add(k, 1), n) : U32}
  %Equal.sym(U32, U32.mul(0, A.eq01(k, 5)), 0, WL.mul_zero_l(A.eq01(k, 5))) : {
    T.wc_go(t, U32.add(k, 1), U32.add(n, _)) == T.wc_go(t, U32.add(k, 1), n) : U32}
  %Equal.sym(U32, U32.add(n, 0), n, WL.u32_add_zero_r(n)) : {
    T.wc_go(t, U32.add(k, 1), _) == T.wc_go(t, U32.add(k, 1), n) : U32}
  {==}

def WL.wc_word5(w: WL.Word5, +hw: {WL.word5_ok(w) == True{} : Bool},
    +rest: String, +n: U32) ->
  {T.wc_go(WL.word5_str(w, rest), 0, n) == T.wc_go(rest, 5, n) : U32}:
  match w:
    case W5{+x0, +x1, +x2, +x3, +x4}:
      +h0 = WL.w5_h0(x0, x1, x2, x3, x4, hw)
      +h1 = WL.w5_h1(x0, x1, x2, x3, x4, hw)
      +h2 = WL.w5_h2(x0, x1, x2, x3, x4, hw)
      +h3 = WL.w5_h3(x0, x1, x2, x3, x4, hw)
      +h4 = WL.w5_h4(x0, x1, x2, x3, x4, hw)
      +e0 = WL.wc_az_step(x0, h0, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, rest}}}}, 0, n)
      +e1 = WL.wc_az_step(x1, h1, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, rest}}}, 1, n)
      +e2 = WL.wc_az_step(x2, h2, SCon{Chr{x3}, SCon{Chr{x4}, rest}}, 2, n)
      +e3 = WL.wc_az_step(x3, h3, SCon{Chr{x4}, rest}, 3, n)
      +e4 = WL.wc_az_step(x4, h4, rest, 4, n)
      Equal.trans(U32,
        T.wc_go(WL.word5_str(W5{x0, x1, x2, x3, x4}, rest), 0, n),
        T.wc_go(SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, rest}}}}, 1, n),
        T.wc_go(rest, 5, n),
        e0,
        Equal.trans(U32,
          T.wc_go(SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, rest}}}}, 1, n),
          T.wc_go(SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, rest}}}, 2, n),
          T.wc_go(rest, 5, n),
          e1,
          Equal.trans(U32,
            T.wc_go(SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, rest}}}, 2, n),
            T.wc_go(SCon{Chr{x3}, SCon{Chr{x4}, rest}}, 3, n),
            T.wc_go(rest, 5, n),
            e2,
            Equal.trans(U32,
              T.wc_go(SCon{Chr{x3}, SCon{Chr{x4}, rest}}, 3, n),
              T.wc_go(SCon{Chr{x4}, rest}, 4, n),
              T.wc_go(rest, 5, n),
              e3, e4))))

def WL.wc_nl_k5(tail: String, +n: U32) ->
  {T.wc_go(SCon{Chr{10}, tail}, 5, n) == T.wc_go(tail, 0, U32.add(n, 1)) : U32}:
  {==}

def WL.len_u32_acc(ls: WL.Lines, +n: U32) -> U32:
  match ls:
    case LEnd{}:
      n
    case LLast{_}:
      U32.add(n, 1)
    case LCons{_, rest}:
      WL.len_u32_acc(rest, U32.add(n, 1))

def WL.wc_lines_u32(ls: WL.Lines, +hok: {WL.lines_ok(ls) == True{} : Bool}, +n: U32) ->
  {T.wc_go(WL.lines_to_str(ls), 0, n) == WL.len_u32_acc(ls, n) : U32}:
  match ls:
    case LEnd{}:
      WL.u32_add_zero_r(n)
    case LLast{+w}:
      +ew = WL.wc_word5(w, hok, SNil{}, n)
      +efin : {T.wc_go(SNil{}, 5, n) == U32.add(n, 1) : U32} = {==}
      Equal.trans(U32,
        T.wc_go(WL.word5_str(w, SNil{}), 0, n),
        T.wc_go(SNil{}, 5, n),
        U32.add(n, 1),
        ew, efin)
    case LCons{+w, +rest}:
      +hw = Logic.Proof.and_true_l(WL.word5_ok(w), WL.lines_ok(rest), hok)
      +hr = Logic.Proof.and_true_r(WL.word5_ok(w), WL.lines_ok(rest), hok)
      +ew = WL.wc_word5(w, hw, SCon{Chr{10}, WL.lines_to_str(rest)}, n)
      +ih = WL.wc_lines_u32(rest, hr, U32.add(n, 1))
      Equal.trans(U32,
        T.wc_go(WL.lines_to_str(LCons{w, rest}), 0, n),
        T.wc_go(SCon{Chr{10}, WL.lines_to_str(rest)}, 5, n),
        WL.len_u32_acc(rest, U32.add(n, 1)),
        ew,
        Equal.trans(U32,
          T.wc_go(SCon{Chr{10}, WL.lines_to_str(rest)}, 5, n),
          T.wc_go(WL.lines_to_str(rest), 0, U32.add(n, 1)),
          WL.len_u32_acc(rest, U32.add(n, 1)),
          WL.wc_nl_k5(WL.lines_to_str(rest), n),
          ih))

def WL.lt31_of_le_lim(+a: Nat, +lim: U32,
    +hlim: {U32.is_lt(lim, 2147483648) == True{} : Bool},
    +ha: {Nat.is_le(a, U32.to_nat(lim)) == True{} : Bool}) ->
  {Nat.is_lt(a, U32.to_nat(2147483648)) == True{} : Bool}:
  +hl31 : {Nat.is_lt(U32.to_nat(lim), U32.to_nat(2147483648)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(lim), U32.to_nat(2147483648)),
      U32.is_lt(lim, 2147483648), True{},
      Equal.sym(Bool, U32.is_lt(lim, 2147483648),
        Nat.is_lt(U32.to_nat(lim), U32.to_nat(2147483648)),
        FU.FU.u32_is_lt_nat(lim, 2147483648)),
      hlim)
  NatProof.Nat.is_le_lt_trans(a, U32.to_nat(lim), U32.to_nat(2147483648), ha, hl31)

def WL.wc_lines_nat(ls: WL.Lines, +hok: {WL.lines_ok(ls) == True{} : Bool},
    +n: U32, +lim: U32,
    +hlim: {U32.is_lt(lim, 2147483648) == True{} : Bool},
    +hbound: {Nat.is_le(Nat.add(U32.to_nat(n), WL.lines_len(ls)), U32.to_nat(lim)) == True{} : Bool}) ->
  {U32.to_nat(T.wc_go(WL.lines_to_str(ls), 0, n)) == Nat.add(U32.to_nat(n), WL.lines_len(ls)) : Nat}:
  match ls:
    case LEnd{}:
      +ez = Equal.cong(U32, Nat, u => U32.to_nat(u), U32.add(n, 0), n, WL.u32_add_zero_r(n))
      +ez_nat = NatProof.NatPrf.add_zero(U32.to_nat(n))
      Equal.trans(Nat, U32.to_nat(U32.add(n, 0)), U32.to_nat(n), Nat.add(U32.to_nat(n), 0n),
        ez, Equal.sym(Nat, Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), ez_nat))
    case LLast{+w}:
      +ew = WL.wc_word5(w, hok, SNil{}, n)
      +hn_le_add : {Nat.is_le(U32.to_nat(n), Nat.add(U32.to_nat(n), 1n)) == True{} : Bool} =
        WL.nat_is_le_add_self_r(U32.to_nat(n), 1n)
      +hn_le_lim : {Nat.is_le(U32.to_nat(n), U32.to_nat(lim)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(U32.to_nat(n), Nat.add(U32.to_nat(n), 1n), U32.to_nat(lim),
          hn_le_add, hbound)
      +hn31_nat = WL.lt31_of_le_lim(U32.to_nat(n), lim, hlim, hn_le_lim)
      +hn31 : {U32.is_lt(n, 2147483648) == True{} : Bool} =
        Equal.trans(Bool, U32.is_lt(n, 2147483648),
          Nat.is_lt(U32.to_nat(n), U32.to_nat(2147483648)), True{},
          FU.FU.u32_is_lt_nat(n, 2147483648), hn31_nat)
      +eadd = FU.FU.u32_add_nat(n, 1, hn31, {==})
      Equal.trans(Nat,
        U32.to_nat(T.wc_go(WL.word5_str(w, SNil{}), 0, n)),
        U32.to_nat(U32.add(n, 1)),
        Nat.add(U32.to_nat(n), 1n),
        Equal.cong(U32, Nat, u => U32.to_nat(u),
          T.wc_go(WL.word5_str(w, SNil{}), 0, n), U32.add(n, 1), ew),
        eadd)
    case LCons{+w, +rest}:
      +hw = Logic.Proof.and_true_l(WL.word5_ok(w), WL.lines_ok(rest), hok)
      +hr = Logic.Proof.and_true_r(WL.word5_ok(w), WL.lines_ok(rest), hok)
      +ew = WL.wc_word5(w, hw, SCon{Chr{10}, WL.lines_to_str(rest)}, n)
      +hn_le_add : {Nat.is_le(U32.to_nat(n), Nat.add(U32.to_nat(n), 1n+WL.lines_len(rest))) == True{} : Bool} =
        WL.nat_is_le_add_self_r(U32.to_nat(n), 1n+WL.lines_len(rest))
      +hn_le_lim : {Nat.is_le(U32.to_nat(n), U32.to_nat(lim)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(U32.to_nat(n), Nat.add(U32.to_nat(n), 1n+WL.lines_len(rest)),
          U32.to_nat(lim), hn_le_add, hbound)
      +hn31_nat = WL.lt31_of_le_lim(U32.to_nat(n), lim, hlim, hn_le_lim)
      +hn31 : {U32.is_lt(n, 2147483648) == True{} : Bool} =
        Equal.trans(Bool, U32.is_lt(n, 2147483648),
          Nat.is_lt(U32.to_nat(n), U32.to_nat(2147483648)), True{},
          FU.FU.u32_is_lt_nat(n, 2147483648), hn31_nat)
      +eadd = FU.FU.u32_add_nat(n, 1, hn31, {==})
      +eadd_len : {Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest))
                   == Nat.add(U32.to_nat(n), 1n+WL.lines_len(rest)) : Nat} =
        Equal.trans(Nat,
          Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)),
          Nat.add(Nat.add(U32.to_nat(n), 1n), WL.lines_len(rest)),
          Nat.add(U32.to_nat(n), 1n+WL.lines_len(rest)),
          Equal.cong(Nat, Nat, x => Nat.add(x, WL.lines_len(rest)),
            U32.to_nat(U32.add(n, 1)), Nat.add(U32.to_nat(n), 1n), eadd),
          NatProof.NatPrf.add_assoc(U32.to_nat(n), 1n, WL.lines_len(rest)))
      +hbound2 : {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(lim)) == True{} : Bool} =
        %Equal.sym(Nat, Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)),
                   Nat.add(U32.to_nat(n), 1n+WL.lines_len(rest)), eadd_len) : {
          Nat.is_le(_, U32.to_nat(lim)) == True{} : Bool}
        hbound
      +ih = WL.wc_lines_nat(rest, hr, U32.add(n, 1), lim, hlim, hbound2)
      Equal.trans(Nat,
        U32.to_nat(T.wc_go(WL.lines_to_str(LCons{w, rest}), 0, n)),
        U32.to_nat(T.wc_go(WL.lines_to_str(rest), 0, U32.add(n, 1))),
        Nat.add(U32.to_nat(n), 1n+WL.lines_len(rest)),
        Equal.cong(U32, Nat, u => U32.to_nat(u),
          T.wc_go(WL.lines_to_str(LCons{w, rest}), 0, n),
          T.wc_go(WL.lines_to_str(rest), 0, U32.add(n, 1)),
          Equal.trans(U32,
            T.wc_go(WL.lines_to_str(LCons{w, rest}), 0, n),
            T.wc_go(SCon{Chr{10}, WL.lines_to_str(rest)}, 5, n),
            T.wc_go(WL.lines_to_str(rest), 0, U32.add(n, 1)),
            ew, WL.wc_nl_k5(WL.lines_to_str(rest), n))),
        Equal.trans(Nat,
          U32.to_nat(T.wc_go(WL.lines_to_str(rest), 0, U32.add(n, 1))),
          Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)),
          Nat.add(U32.to_nat(n), 1n+WL.lines_len(rest)),
          ih, eadd_len))

def WL.word_count_u32(+s: String, +h: {M.valid_text(s) == True{} : Bool}) ->
  {T.word_count(s) == WL.len_u32_acc(WL.parse_lines(s), 0) : U32}:
  +hgo = WL.valid_text_is_go(s, h)
  +es = WL.parse_lines_str(s, hgo)
  +hok = WL.parse_lines_ok(s, hgo)
  +ewc = WL.wc_lines_u32(WL.parse_lines(s), hok, 0)
  %Equal.sym(String, s, WL.lines_to_str(WL.parse_lines(s)), es) : {
    T.wc_go(_, 0, 0) == WL.len_u32_acc(WL.parse_lines(s), 0) : U32}
  ewc

def WL.word_count_nat(+s: String, +h: {M.valid_text(s) == True{} : Bool},
    +lim: U32,
    +hlim: {U32.is_lt(lim, 2147483648) == True{} : Bool},
    +hbound: {Nat.is_le(List.length(&2, +List<Nat>, M.words_of_text(s)), U32.to_nat(lim)) == True{} : Bool}) ->
  {U32.to_nat(T.word_count(s)) == List.length(&2, +List<Nat>, M.words_of_text(s)) : Nat}:
  +hgo = WL.valid_text_is_go(s, h)
  +es = WL.parse_lines_str(s, hgo)
  +hok = WL.parse_lines_ok(s, hgo)
  +ewords = WL.words_of_text_eq(s, h)
  +elen = WL.lines_to_words_len(WL.parse_lines(s))
  +elen_eq : {List.length(&2, +List<Nat>, M.words_of_text(s)) == WL.lines_len(WL.parse_lines(s)) : Nat} =
    Equal.trans(Nat,
      List.length(&2, +List<Nat>, M.words_of_text(s)),
      List.length(&2, +List<Nat>, WL.lines_to_words(WL.parse_lines(s))),
      WL.lines_len(WL.parse_lines(s)),
      Equal.cong(+List<+List<Nat>>, Nat, ws => List.length(&2, +List<Nat>, ws),
        M.words_of_text(s), WL.lines_to_words(WL.parse_lines(s)), ewords),
      elen)
  +hbound2 : {Nat.is_le(WL.lines_len(WL.parse_lines(s)), U32.to_nat(lim)) == True{} : Bool} =
    %elen_eq : {Nat.is_le(_, U32.to_nat(lim)) == True{} : Bool}
    hbound
  +ewc = WL.wc_lines_nat(WL.parse_lines(s), hok, 0, lim, hlim, hbound2)
  %Equal.sym(String, s, WL.lines_to_str(WL.parse_lines(s)), es) : {
    U32.to_nat(T.wc_go(_, 0, 0)) == List.length(&2, +List<Nat>, M.words_of_text(s)) : Nat}
  %Equal.sym(Nat, List.length(&2, +List<Nat>, M.words_of_text(s)),
             WL.lines_len(WL.parse_lines(s)), elen_eq) : {
    U32.to_nat(T.wc_go(WL.lines_to_str(WL.parse_lines(s)), 0, 0)) == _ : Nat}
  ewc

# Every word has length 5 and letters in 65..90.
def WL.word_ok(+w: +List<Nat>) -> Bool:
  Bool.and(Nat.is_eq(List.length(&2, Nat, w), 5n), WL.all_az_nat(w))

def WL.words_ok(+ws: +List<+List<Nat>>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{+w, +rest}:
      Bool.and(WL.word_ok(w), WL.words_ok(rest))

def WL.word5_to_nat_list_ok(+w: WL.Word5,
    +hw: {WL.word5_ok(w) == True{} : Bool}) ->
  {WL.word_ok(WL.word5_to_nat_list(w)) == True{} : Bool}:
  match w:
    case W5{+x0, +x1, +x2, +x3, +x4}:
      +h0 = WL.w5_h0(x0, x1, x2, x3, x4, hw)
      +h1 = WL.w5_h1(x0, x1, x2, x3, x4, hw)
      +h2 = WL.w5_h2(x0, x1, x2, x3, x4, hw)
      +h3 = WL.w5_h3(x0, x1, x2, x3, x4, hw)
      +h4 = WL.w5_h4(x0, x1, x2, x3, x4, hw)
      +n0 = WL.az_is_az_nat(x0, h0)
      +n1 = WL.az_is_az_nat(x1, h1)
      +n2 = WL.az_is_az_nat(x2, h2)
      +n3 = WL.az_is_az_nat(x3, h3)
      +n4 = WL.az_is_az_nat(x4, h4)
      Logic.Proof.and_intro(WL.is_az_nat(U32.to_nat(x0)),
        Bool.and(WL.is_az_nat(U32.to_nat(x1)),
          Bool.and(WL.is_az_nat(U32.to_nat(x2)),
            Bool.and(WL.is_az_nat(U32.to_nat(x3)),
              Bool.and(WL.is_az_nat(U32.to_nat(x4)), True{})))),
        n0,
        Logic.Proof.and_intro(WL.is_az_nat(U32.to_nat(x1)),
          Bool.and(WL.is_az_nat(U32.to_nat(x2)),
            Bool.and(WL.is_az_nat(U32.to_nat(x3)),
              Bool.and(WL.is_az_nat(U32.to_nat(x4)), True{}))),
          n1,
          Logic.Proof.and_intro(WL.is_az_nat(U32.to_nat(x2)),
            Bool.and(WL.is_az_nat(U32.to_nat(x3)),
              Bool.and(WL.is_az_nat(U32.to_nat(x4)), True{})),
            n2,
            Logic.Proof.and_intro(WL.is_az_nat(U32.to_nat(x3)),
              Bool.and(WL.is_az_nat(U32.to_nat(x4)), True{}),
              n3,
              Logic.Proof.and_intro(WL.is_az_nat(U32.to_nat(x4)), True{}, n4, {==})))))

def WL.lines_words_ok(ls: WL.Lines, +hok: {WL.lines_ok(ls) == True{} : Bool}) ->
  {WL.words_ok(WL.lines_to_words(ls)) == True{} : Bool}:
  match ls:
    case LEnd{}:
      {==}
    case LLast{+w}:
      Logic.Proof.and_intro(WL.word_ok(WL.word5_to_nat_list(w)), True{},
        WL.word5_to_nat_list_ok(w, hok), {==})
    case LCons{+w, +rest}:
      +hw = Logic.Proof.and_true_l(WL.word5_ok(w), WL.lines_ok(rest), hok)
      +hr = Logic.Proof.and_true_r(WL.word5_ok(w), WL.lines_ok(rest), hok)
      Logic.Proof.and_intro(
        WL.word_ok(WL.word5_to_nat_list(w)),
        WL.words_ok(WL.lines_to_words(rest)),
        WL.word5_to_nat_list_ok(w, hw),
        WL.lines_words_ok(rest, hr))

def WL.words_ok_of_valid(+s: String, +h: {M.valid_text(s) == True{} : Bool}) ->
  {WL.words_ok(M.words_of_text(s)) == True{} : Bool}:
  +hgo = WL.valid_text_is_go(s, h)
  +hok = WL.parse_lines_ok(s, hgo)
  +ewords = WL.words_of_text_eq(s, h)
  %Equal.sym(+List<+List<Nat>>, M.words_of_text(s), WL.lines_to_words(WL.parse_lines(s)), ewords) : {
    WL.words_ok(_) == True{} : Bool}
  WL.lines_words_ok(WL.parse_lines(s), hok)

def WL.str_disc(s: String) -> Type:
  match s:
    case SNil{}:
      Unit
    case SCon{_, _}:
      Empty

def WL.snil_ne_scon(c: Char, t: String, e: {SNil{} == SCon{c, t} : String}) -> Empty:
  %e : WL.str_disc(_)
  Unit{}

def WL.lines_nonempty_of_scon(ls: WL.Lines, c: Char, t: String,
    es: {SCon{c, t} == WL.lines_to_str(ls) : String}) ->
  {Nat.is_lt(0n, List.length(&2, +List<Nat>, WL.lines_to_words(ls))) == True{} : Bool}:
  match ls:
    case LEnd{}:
      Empty.absurd({Nat.is_lt(0n, List.length(&2, +List<Nat>, WL.lines_to_words(LEnd{}))) == True{} : Bool},
        WL.snil_ne_scon(c, t, Equal.sym(String, SCon{c, t}, SNil{}, es)))
    case LLast{W5{_, _, _, _, _}}:
      {==}
    case LCons{W5{_, _, _, _, _}, _}:
      {==}

def WL.words_nonempty_of_valid(s: String, +h: {M.valid_text(s) == True{} : Bool}) ->
  {Nat.is_lt(0n, List.length(&2, +List<Nat>, M.words_of_text(s))) == True{} : Bool}:
  match s:
    case SNil{}:
      Empty.absurd({Nat.is_lt(0n, List.length(&2, +List<Nat>, M.words_of_text(SNil{}))) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case SCon{+c, +t}:
      +ewords = WL.words_of_text_eq(SCon{c, t}, h)
      %Equal.sym(+List<+List<Nat>>, M.words_of_text(SCon{c, t}),
                 WL.lines_to_words(WL.parse_lines(SCon{c, t})), ewords) : {
        Nat.is_lt(0n, List.length(&2, +List<Nat>, _)) == True{} : Bool}
      WL.lines_nonempty_of_scon(WL.parse_lines(SCon{c, t}), c, t,
        WL.parse_lines_str(SCon{c, t}, h))
