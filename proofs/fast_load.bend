# Soundness of loading the input word tables (`src/fast/main.bend` and
# `src/fast/tab.bend`).
#
# Proves:
# 1. Relabelling invariance of `Feedback.feedback` (`WL.feedback_relab`,
#    `WL.feedback_relab_sub65`) for any relabelling injective across the letters
#    of guess and answer, instantiated to `x => Nat.sub(x, 65n)` on `65..90`.
# 2. Parser and `T.word_count` agreement under `M.valid_text`
#    (`WL.words_ok_of_valid`, `WL.words_nonempty_of_valid`, `WL.word_count_nat`).
# 3. `T.fill_g` and `T.fill_c` packed-word contents, frame outside written
#    slices, depth preservation, and `WL.fill_c_preserves_gpack`.
# 4. Depth preservation and gpack/cpack frame lemmas for `T.fill_zob`,
#    `T.hh_init` (for any step count `n <= G.hh_size()`), `T.fill_hh`, and
#    `T.fill_c2g`.
# 5. End-to-end feedback table entry specification (`WL.table_fill_feedback_n`,
#    `WL.after_hh_init_feedback`): cell `g * c + i` after `T.fill_fb` equals
#    `TB.encode_b3_list(Feedback.feedback(G[g], C[i]))` (with `T.hh_init`
#    parameterized over `n <= G.hh_size()`, where `n = G.hh_size()` is the
#    body of `T.fill_hh_init`).
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_u32.bend as FU
import ./fast_arith.bend as FA
import ./fast_tbl.bend as FT
import ./fast_mul.bend as FM
import ./fast_geo.bend as GL
import ./fast_view.bend as EV
import ./fast_tab.bend as TB
import ../src/feedback.bend as Feedback
import ../src/fast/geo.bend as G
import ../src/fast/tab.bend as T
import ../src/fast/arith.bend as A
import ../src/fast/check.bend as Check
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

# ---------------------------------------------------------------------------
# Section 3 (Item 3): Table contents and frame for fill_g and fill_c
# ---------------------------------------------------------------------------

# 3.1: Letter arithmetic for `x` in `'A'..'Z'` (`65..90`).

def WL.add_sub_cancel(+a: U32, +b: U32) ->
  {U32.sub(U32.add(a, b), a) == b : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      +e1 : {Word.add(32n, wa, Word.sub(32n, Word.add(32n, wa, wb), wa))
             == Word.add(32n, wa, wb) : Word(32n)} =
        FA.FA.add_sub(32n, Word.add(32n, wa, wb), wa, True{})
      +e2 : {Word.add(32n, Word.sub(32n, Word.add(32n, wa, wb), wa), wa)
             == Word.add(32n, wb, wa) : Word(32n)} =
        Equal.trans(Word(32n),
          Word.add(32n, Word.sub(32n, Word.add(32n, wa, wb), wa), wa),
          Word.add(32n, wa, Word.sub(32n, Word.add(32n, wa, wb), wa)),
          Word.add(32n, wb, wa),
          Word.add_comm(32n, Word.sub(32n, Word.add(32n, wa, wb), wa), wa),
          Equal.trans(Word(32n),
            Word.add(32n, wa, Word.sub(32n, Word.add(32n, wa, wb), wa)),
            Word.add(32n, wa, wb),
            Word.add(32n, wb, wa),
            e1,
            Word.add_comm(32n, wa, wb)))
      +esub : {Word.sub(32n, Word.add(32n, wa, wb), wa) == wb : Word(32n)} =
        Arr.Arr.word_adc_inj_l(32n,
          Word.sub(32n, Word.add(32n, wa, wb), wa), wb, wa, False{}, False{}, e2)
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.sub(32n, Word.add(32n, wa, wb), wa), wb, esub)

def WL.nat_add_sub(+k: Nat, +x: Nat,
    +hk: {Nat.is_le(k, x) == True{} : Bool}) ->
  {Nat.add(k, Nat.sub(x, k)) == x : Nat}:
  match k x:
    case 0n 0n:
      {==}
    case 0n 1n+xp:
      {==}
    case 1n+kp 0n:
      Empty.absurd({Nat.add(1n+kp, Nat.sub(0n, 1n+kp)) == 0n : Nat},
        Logic.Proof.false_ne_true(hk))
    case 1n+kp 1n+xp:
      Equal.cong(Nat, Nat, z => 1n+z,
        Nat.add(kp, Nat.sub(xp, kp)), xp, WL.nat_add_sub(kp, xp, hk))

def WL.nat_sub_le(+k: Nat, +x: Nat, +m: Nat,
    +hk: {Nat.is_le(k, x) == True{} : Bool},
    +hm: {Nat.is_le(x, Nat.add(k, m)) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(x, k), m) == True{} : Bool}:
  match k x:
    case 0n 0n:
      hm
    case 0n 1n+xp:
      hm
    case 1n+kp 0n:
      Empty.absurd({Nat.is_le(Nat.sub(0n, 1n+kp), m) == True{} : Bool},
        Logic.Proof.false_ne_true(hk))
    case 1n+kp 1n+xp:
      WL.nat_sub_le(kp, xp, m, hk, hm)

def WL.az_sub65_eq(+x: U32, +hx: {WL.is_az_u32(x) == True{} : Bool}) ->
  {U32.sub(x, 65) == U32.from_nat(Nat.sub(U32.to_nat(x), 65n)) : U32}:
  +h65 = WL.az_ge65_nat(x, hx)
  +h90 = WL.az_le90_nat(x, hx)
  +hle25 : {Nat.is_le(Nat.sub(U32.to_nat(x), 65n), 25n) == True{} : Bool} =
    WL.nat_sub_le(65n, U32.to_nat(x), 25n, h65, h90)
  +hlt32_nat : {Nat.is_lt(Nat.sub(U32.to_nat(x), 65n), FT.FT.pow2(5n)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.sub(U32.to_nat(x), 65n), 25n, 32n, hle25, {==})
  +d : U32 = U32.from_nat(Nat.sub(U32.to_nat(x), 65n))
  +ed_nat : {U32.to_nat(d) == Nat.sub(U32.to_nat(x), 65n) : Nat} =
    FT.FT.u32_to_nat_from_nat(5n, Nat.sub(U32.to_nat(x), 65n), {==}, hlt32_nat)
  +hd32 : {U32.is_lt(d, 32) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(d, 32), Nat.is_lt(U32.to_nat(d), 32n), True{},
      FU.FU.u32_is_lt_nat(d, 32),
      %Equal.sym(Nat, U32.to_nat(d), Nat.sub(U32.to_nat(x), 65n), ed_nat) : {
        Nat.is_lt(_, 32n) == True{} : Bool}
      hlt32_nat)
  +hd31 : {U32.is_lt(d, 2147483648) == True{} : Bool} =
    GL.GL.lt_lt_trans(d, 32, 2147483648, hd32, {==})
  +eadd_nat : {U32.to_nat(U32.add(65, d)) == U32.to_nat(x) : Nat} =
    Equal.trans(Nat,
      U32.to_nat(U32.add(65, d)),
      Nat.add(65n, U32.to_nat(d)),
      U32.to_nat(x),
      FU.FU.u32_add_nat(65, d, {==}, hd31),
      Equal.trans(Nat,
        Nat.add(65n, U32.to_nat(d)),
        Nat.add(65n, Nat.sub(U32.to_nat(x), 65n)),
        U32.to_nat(x),
        Equal.cong(Nat, Nat, z => Nat.add(65n, z), U32.to_nat(d), Nat.sub(U32.to_nat(x), 65n), ed_nat),
        WL.nat_add_sub(65n, U32.to_nat(x), h65)))
  +eadd : {U32.add(65, d) == x : U32} =
    TB.TB.u32_to_nat_inj(U32.add(65, d), x, eadd_nat)
  %eadd : {U32.sub(_, 65) == d : U32}
  WL.add_sub_cancel(65, d)

def WL.az_sub65_lt32(+x: U32, +hx: {WL.is_az_u32(x) == True{} : Bool}) ->
  {U32.is_lt(U32.sub(x, 65), 32) == True{} : Bool}:
  +h65 = WL.az_ge65_nat(x, hx)
  +h90 = WL.az_le90_nat(x, hx)
  +hle25 = WL.nat_sub_le(65n, U32.to_nat(x), 25n, h65, h90)
  +hlt32_nat = NatProof.Nat.is_le_lt_trans(Nat.sub(U32.to_nat(x), 65n), 25n, 32n, hle25, {==})
  +d : U32 = U32.from_nat(Nat.sub(U32.to_nat(x), 65n))
  +ed_nat = FT.FT.u32_to_nat_from_nat(5n, Nat.sub(U32.to_nat(x), 65n), {==}, hlt32_nat)
  +hd32 : {U32.is_lt(d, 32) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(d, 32), Nat.is_lt(U32.to_nat(d), 32n), True{},
      FU.FU.u32_is_lt_nat(d, 32),
      %Equal.sym(Nat, U32.to_nat(d), Nat.sub(U32.to_nat(x), 65n), ed_nat) : {
        Nat.is_lt(_, 32n) == True{} : Bool}
      hlt32_nat)
  %Equal.sym(U32, U32.sub(x, 65), d, WL.az_sub65_eq(x, hx)) : {
    U32.is_lt(_, 32) == True{} : Bool}
  hd32

def WL.az_sub65_and31(+x: U32, +hx: {WL.is_az_u32(x) == True{} : Bool}) ->
  {U32.and(U32.sub(x, 65), 31) == U32.sub(x, 65) : U32}:
  Arr.Arr.u32_and_mask(5n, U32.sub(x, 65),
    TB.TB.u32_lt32_zf(U32.sub(x, 65), WL.az_sub65_lt32(x, hx)))

def WL.az_sub65_to_nat(+x: U32, +hx: {WL.is_az_u32(x) == True{} : Bool}) ->
  {U32.to_nat(U32.sub(x, 65)) == Nat.sub(U32.to_nat(x), 65n) : Nat}:
  +h65 = WL.az_ge65_nat(x, hx)
  +h90 = WL.az_le90_nat(x, hx)
  +hle25 = WL.nat_sub_le(65n, U32.to_nat(x), 25n, h65, h90)
  +hlt32_nat = NatProof.Nat.is_le_lt_trans(Nat.sub(U32.to_nat(x), 65n), 25n, 32n, hle25, {==})
  +ed_nat = FT.FT.u32_to_nat_from_nat(5n, Nat.sub(U32.to_nat(x), 65n), {==}, hlt32_nat)
  %Equal.sym(U32, U32.sub(x, 65), U32.from_nat(Nat.sub(U32.to_nat(x), 65n)), WL.az_sub65_eq(x, hx)) : {
    U32.to_nat(_) == Nat.sub(U32.to_nat(x), 65n) : Nat}
  ed_nat

def WL.word5_unpack_nat(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32,
    +h0: {WL.is_az_u32(x0) == True{} : Bool},
    +h1: {WL.is_az_u32(x1) == True{} : Bool},
    +h2: {WL.is_az_u32(x2) == True{} : Bool},
    +h3: {WL.is_az_u32(x3) == True{} : Bool},
    +h4: {WL.is_az_u32(x4) == True{} : Bool}) ->
  {TB.TB.unpack_nat(T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65),
                             U32.sub(x3, 65), U32.sub(x4, 65)))
   == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4}))
   : +List<Nat>}:
  +up = TB.TB.unpack_nat_pack5(
          U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65), U32.sub(x3, 65), U32.sub(x4, 65),
          WL.az_sub65_lt32(x0, h0), WL.az_sub65_lt32(x1, h1), WL.az_sub65_lt32(x2, h2),
          WL.az_sub65_lt32(x3, h3), WL.az_sub65_lt32(x4, h4))
  +lc = TB.TB.list5_cong(
          U32.to_nat(U32.sub(x0, 65)), Nat.sub(U32.to_nat(x0), 65n),
          U32.to_nat(U32.sub(x1, 65)), Nat.sub(U32.to_nat(x1), 65n),
          U32.to_nat(U32.sub(x2, 65)), Nat.sub(U32.to_nat(x2), 65n),
          U32.to_nat(U32.sub(x3, 65)), Nat.sub(U32.to_nat(x3), 65n),
          U32.to_nat(U32.sub(x4, 65)), Nat.sub(U32.to_nat(x4), 65n),
          WL.az_sub65_to_nat(x0, h0), WL.az_sub65_to_nat(x1, h1), WL.az_sub65_to_nat(x2, h2),
          WL.az_sub65_to_nat(x3, h3), WL.az_sub65_to_nat(x4, h4))
  Equal.trans(+List<Nat>,
    TB.TB.unpack_nat(T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65),
                             U32.sub(x3, 65), U32.sub(x4, 65))),
    U32.to_nat(U32.sub(x0, 65)) <> (U32.to_nat(U32.sub(x1, 65)) <>
      (U32.to_nat(U32.sub(x2, 65)) <> (U32.to_nat(U32.sub(x3, 65)) <>
        (U32.to_nat(U32.sub(x4, 65)) <> Nil{})))),
    WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4})),
    up, lc)

# 3.2: Layout region bounds and array-write continuations.

def WL.set2_use(-R: Array<U32> -> Type, a: Array<U32>,
    +i1: U32, +v1: U32, +i2: U32, +v2: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> ->
       {b == Array.set(U32, Array.set(U32, a, i1, v1), i2, v2) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(EV.EV.vset(m, i1, v1), i2, v2) : EV.EV.Tr} -> R(b)) ->
  R(Array.set(U32, Array.set(U32, a, i1, v1), i2, v2)):
  TB.TB.set_use(x => R(Array.set(U32, x, i2, v2)), a, i1, v1, m, evm, b1 => eb1 => evb1 =>
    TB.TB.set_use(R, b1, i2, v2, EV.EV.vset(m, i1, v1), evb1, b2 => eb2 => evb2 =>
      +eb2a : {b2 == Array.set(U32, Array.set(U32, a, i1, v1), i2, v2) : Array<U32>} =
        Equal.trans(Array<U32>, b2, Array.set(U32, b1, i2, v2),
          Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), eb2,
          Equal.cong(Array<U32>, Array<U32>, z => Array.set(U32, z, i2, v2),
            b1, Array.set(U32, a, i1, v1), eb1))
      k(b2, eb2a, evb2)))

def WL.set3_use(-R: Array<U32> -> Type, a: Array<U32>,
    +i1: U32, +v1: U32, +i2: U32, +v2: U32, +i3: U32, +v3: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> ->
       {b == Array.set(U32, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), i3, v3) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(EV.EV.vset(EV.EV.vset(m, i1, v1), i2, v2), i3, v3) : EV.EV.Tr} -> R(b)) ->
  R(Array.set(U32, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), i3, v3)):
  WL.set2_use(x => R(Array.set(U32, x, i3, v3)), a, i1, v1, i2, v2, m, evm, b2 => eb2 => evb2 =>
    TB.TB.set_use(R, b2, i3, v3, EV.EV.vset(EV.EV.vset(m, i1, v1), i2, v2), evb2,
      b3 => eb3 => evb3 =>
        +eb3a : {b3 == Array.set(U32, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), i3, v3) : Array<U32>} =
          Equal.trans(Array<U32>, b3, Array.set(U32, b2, i3, v3),
            Array.set(U32, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), i3, v3), eb3,
            Equal.cong(Array<U32>, Array<U32>, z => Array.set(U32, z, i3, v3),
              b2, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), eb2))
        k(b3, eb3a, evb3)))

type WL.CellRange<-d: Nat, -off: U32, -next: U32, -cell: U32> is Data:
  CellRange{
    hlo: {Nat.is_le(U32.to_nat(off), U32.to_nat(cell)) == True{} : Bool},
    hhi: {Nat.is_lt(U32.to_nat(cell), U32.to_nat(next)) == True{} : Bool},
    hzf: {Arr.Arr.u32_zero_from(d, cell) == True{} : Bool}
  }

def WL.region_cell_range_go(+d: Nat, +off: U32, +size: U32, +next: U32, +k: U32, +tot: U32,
    +hnext: {U32.to_nat(next) == Nat.add(U32.to_nat(off), U32.to_nat(size)) : Nat},
    +hntot: {Nat.is_le(U32.to_nat(next), U32.to_nat(tot)) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(tot), FT.FT.pow2(d)) == True{} : Bool},
    p: {U32.to_nat(U32.add(off, k)) == Nat.add(U32.to_nat(off), U32.to_nat(k)) : Nat}
     & {Nat.is_lt(U32.to_nat(U32.add(off, k)), Nat.add(U32.to_nat(off), U32.to_nat(size))) == True{} : Bool}) ->
  WL.CellRange<d, off, next, U32.add(off, k)>:
  (hadd, hup) = p
  +hlo : {Nat.is_le(U32.to_nat(off), U32.to_nat(U32.add(off, k))) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(U32.to_nat(off),
      Nat.add(U32.to_nat(off), U32.to_nat(k)),
      U32.to_nat(U32.add(off, k)),
      Equal.sym(Nat, U32.to_nat(U32.add(off, k)),
        Nat.add(U32.to_nat(off), U32.to_nat(k)), hadd),
      FT.FT.nat_le_add_l(U32.to_nat(off), U32.to_nat(k)))
  +hhi : {Nat.is_lt(U32.to_nat(U32.add(off, k)), U32.to_nat(next)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(off, k)), U32.to_nat(next)),
      Nat.is_lt(U32.to_nat(U32.add(off, k)), Nat.add(U32.to_nat(off), U32.to_nat(size))),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.add(off, k)), z),
        U32.to_nat(next), Nat.add(U32.to_nat(off), U32.to_nat(size)), hnext),
      hup)
  +hlt_tot : {Nat.is_lt(U32.to_nat(U32.add(off, k)), U32.to_nat(tot)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(off, k)),
      U32.to_nat(next), U32.to_nat(tot), hhi, hntot)
  +hzf : {Arr.Arr.u32_zero_from(d, U32.add(off, k)) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d, U32.add(off, k),
      NatProof.Nat.is_lt_le_trans(U32.to_nat(U32.add(off, k)),
        U32.to_nat(tot), FT.FT.pow2(d), hlt_tot,
        NatProof.Nat.is_le_of_lt(U32.to_nat(tot), FT.FT.pow2(d), hfit)))
  CellRange{hlo, hhi, hzf}

def WL.region_cell_range(+d: Nat, +off: U32, +size: U32, +next: U32, +k: U32, +tot: U32,
    +hoff: {U32.is_lt(off, 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(size, 1073741824) == True{} : Bool},
    +hnext: {U32.to_nat(next) == Nat.add(U32.to_nat(off), U32.to_nat(size)) : Nat},
    +hntot: {Nat.is_le(U32.to_nat(next), U32.to_nat(tot)) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(tot), FT.FT.pow2(d)) == True{} : Bool},
    +hk: {U32.is_lt(k, size) == True{} : Bool}) ->
  WL.CellRange<d, off, next, U32.add(off, k)>:
  WL.region_cell_range_go(d, off, size, next, k, tot, hnext, hntot, hfit,
    GL.GL.in_region(off, size, k, hoff, hsize, hk))

# Layout order lemmas for guess and candidate regions.
def WL.off_gmask_le_gpack(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_gmask(c, g)), U32.to_nat(G.off_gpack(c, g))) == True{} : Bool}:
  GL.GL.le_next(G.off_gmask(c, g), g, G.off_gpack(c, g), GL.GL.off_gmask_nat(c, g, h))

def WL.off_gpack_le_cpack(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_gpack(c, g)), U32.to_nat(G.off_cpack(c, g))) == True{} : Bool}:
  GL.GL.le_next(G.off_gpack(c, g), g, G.off_cpack(c, g), GL.GL.off_gpack_nat(c, g, h))

def WL.off_cpack_le_gcls(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cpack(c, g)), U32.to_nat(G.off_gcls(c, g))) == True{} : Bool}:
  GL.GL.le_next(G.off_cpack(c, g), c, G.off_gcls(c, g), GL.GL.off_cpack_nat(c, g, h))

def WL.off_gcls_le_hh(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_gcls(c, g)), U32.to_nat(G.off_hh(c, g))) == True{} : Bool}:
  GL.GL.le_next(G.off_gcls(c, g), g, G.off_hh(c, g), GL.GL.off_gcls_nat(c, g, h))

def WL.off_hh_le_tot(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_hh(c, g)), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  +h2 = GL.GL.le_next(G.off_hh(c, g), G.hh_size(), G.off_cap(c, g), GL.GL.off_hh_nat(c, g, h))
  +h3 = GL.GL.le_next(G.off_cap(c, g), G.cap_size(c), G.off_tt(c, g), GL.GL.off_cap_nat(c, g, h))
  +h4 = NatProof.Nat.is_le_trans(
          U32.to_nat(G.off_tt(c, g)),
          Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
          U32.to_nat(G.off_wit(c, g)),
          FT.FT.nat_le_add_l(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
          GL.GL.order_tt_wit(c, g, h))
  +h5 = GL.GL.le_next(G.off_wit(c, g), G.wit_size(c), G.total_size(c, g), GL.GL.off_wit_nat(c, g, h))
  +h23 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_hh(c, g)), U32.to_nat(G.off_cap(c, g)), U32.to_nat(G.off_tt(c, g)), h2, h3)
  +h24 = NatProof.Nat.is_le_trans(U32.to_nat(G.off_hh(c, g)), U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.off_wit(c, g)), h23, h4)
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_hh(c, g)), U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.total_size(c, g)), h24, h5)

def WL.off_gpack_le_tot(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_gpack(c, g)), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_gpack(c, g)), U32.to_nat(G.off_cpack(c, g)),
    U32.to_nat(G.total_size(c, g)), WL.off_gpack_le_cpack(c, g, h), TB.TB.off_cpack_le_tot(c, g, h))

def WL.gmask_range(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, gg) == True{} : Bool}) ->
  WL.CellRange<d, G.off_gmask(c, gg), G.off_gpack(c, gg), U32.add(G.off_gmask(c, gg), n)>:
  WL.region_cell_range(d, G.off_gmask(c, gg), gg, G.off_gpack(c, gg), n, G.total_size(c, gg),
    GL.GL.off_gmask_lt(c, gg, hlay), GL.GL.g_lt(c, gg, hlay),
    GL.GL.off_gmask_nat(c, gg, hlay), WL.off_gpack_le_tot(c, gg, hlay), hfit, hn)

def WL.gpack_range(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, gg) == True{} : Bool}) ->
  WL.CellRange<d, G.off_gpack(c, gg), G.off_cpack(c, gg), U32.add(G.off_gpack(c, gg), n)>:
  WL.region_cell_range(d, G.off_gpack(c, gg), gg, G.off_cpack(c, gg), n, G.total_size(c, gg),
    GL.GL.off_gpack_lt(c, gg, hlay), GL.GL.g_lt(c, gg, hlay),
    GL.GL.off_gpack_nat(c, gg, hlay), TB.TB.off_cpack_le_tot(c, gg, hlay), hfit, hn)

def WL.gcls_range(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, gg) == True{} : Bool}) ->
  WL.CellRange<d, G.off_gcls(c, gg), G.off_hh(c, gg), U32.add(G.off_gcls(c, gg), n)>:
  WL.region_cell_range(d, G.off_gcls(c, gg), gg, G.off_hh(c, gg), n, G.total_size(c, gg),
    GL.GL.off_gcls_lt(c, gg, hlay), GL.GL.g_lt(c, gg, hlay),
    GL.GL.off_gcls_nat(c, gg, hlay), WL.off_hh_le_tot(c, gg, hlay), hfit, hn)

def WL.outside_g(+c: U32, +gg: U32, +j: U32) -> Bool:
  Bool.or(U32.is_lt(j, G.off_gmask(c, gg)),
    Bool.or(Bool.and(U32.is_ge(j, G.off_cpack(c, gg)), U32.is_lt(j, G.off_gcls(c, gg))),
      U32.is_ge(j, G.off_hh(c, gg))))

def WL.nat_ge_is_le(+a: Nat, +b: Nat) -> {Nat.is_ge(a, b) == Nat.is_le(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      WL.nat_ge_is_le(ap, bp)

def WL.u32_ge_to_nat_le(+a: U32, +b: U32, h: {U32.is_ge(a, b) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool}:
  Equal.trans(Bool,
    Nat.is_le(U32.to_nat(b), U32.to_nat(a)),
    Nat.is_ge(U32.to_nat(a), U32.to_nat(b)),
    True{},
    Equal.sym(Bool,
      Nat.is_ge(U32.to_nat(a), U32.to_nat(b)),
      Nat.is_le(U32.to_nat(b), U32.to_nat(a)),
      WL.nat_ge_is_le(U32.to_nat(a), U32.to_nat(b))),
    Equal.trans(Bool,
      Nat.is_ge(U32.to_nat(a), U32.to_nat(b)),
      U32.is_ge(a, b),
      True{},
      Equal.sym(Bool, U32.is_ge(a, b), Nat.is_ge(U32.to_nat(a), U32.to_nat(b)),
        FU.FU.u32_is_ge_nat(a, b)),
      h))

def WL.u32_lt_to_nat_lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(a), U32.to_nat(b)),
    U32.is_lt(a, b),
    True{},
    Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)),
      FU.FU.u32_is_lt_nat(a, b)),
    h)

def WL.ne_of_cell_lt_bound(+cell: U32, +bound: U32, +j: U32,
    +hcb: {Nat.is_lt(U32.to_nat(cell), U32.to_nat(bound)) == True{} : Bool},
    +hbj: {Nat.is_le(U32.to_nat(bound), U32.to_nat(j)) == True{} : Bool}) ->
  {U32.is_eq(cell, j) == False{} : Bool}:
  GL.GL.ne_idx(cell, j,
    NatProof.Nat.is_lt_le_trans(U32.to_nat(cell), U32.to_nat(bound), U32.to_nat(j), hcb, hbj))

def WL.ne_of_bound_le_cell(+cell: U32, +bound: U32, +j: U32,
    +hj: {Nat.is_lt(U32.to_nat(j), U32.to_nat(bound)) == True{} : Bool},
    +hbc: {Nat.is_le(U32.to_nat(bound), U32.to_nat(cell)) == True{} : Bool}) ->
  {U32.is_eq(cell, j) == False{} : Bool}:
  GL.GL.ne_idx_sym(cell, j,
    NatProof.Nat.is_lt_le_trans(U32.to_nat(j), U32.to_nat(bound), U32.to_nat(cell), hj, hbc))

def WL.outside_g_ne_b2(+c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +p: U32, +m: U32, +cl: U32, +j: U32,
    +hm_hi: {Nat.is_lt(U32.to_nat(m), U32.to_nat(G.off_gpack(c, gg))) == True{} : Bool},
    +hp_hi: {Nat.is_lt(U32.to_nat(p), U32.to_nat(G.off_cpack(c, gg))) == True{} : Bool},
    +hc_lo: {Nat.is_le(U32.to_nat(G.off_gcls(c, gg)), U32.to_nat(cl)) == True{} : Bool},
    andp: {U32.is_ge(j, G.off_cpack(c, gg)) == True{} : Bool}
        & {U32.is_lt(j, G.off_gcls(c, gg)) == True{} : Bool}) ->
  Arr.Arr.DPair<{U32.is_eq(p, j) == False{} : Bool},
  Arr.Arr.DPair<{U32.is_eq(m, j) == False{} : Bool},
                {U32.is_eq(cl, j) == False{} : Bool}>>:
  (hge, hlt) = andp
  +hcp_j = WL.u32_ge_to_nat_le(j, G.off_cpack(c, gg), hge)
  +hj_gc = WL.u32_lt_to_nat_lt(j, G.off_gcls(c, gg), hlt)
  +ep = WL.ne_of_cell_lt_bound(p, G.off_cpack(c, gg), j, hp_hi, hcp_j)
  +em = WL.ne_of_cell_lt_bound(m, G.off_cpack(c, gg), j,
    NatProof.Nat.is_lt_le_trans(U32.to_nat(m), U32.to_nat(G.off_gpack(c, gg)),
      U32.to_nat(G.off_cpack(c, gg)), hm_hi, WL.off_gpack_le_cpack(c, gg, hlay)),
    hcp_j)
  +ec = WL.ne_of_bound_le_cell(cl, G.off_gcls(c, gg), j, hj_gc, hc_lo)
  Arr.DPair{ep, Arr.DPair{em, ec}}

def WL.outside_g_ne_split(b1: Bool, b2: Bool, b3: Bool,
    +c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +p: U32, +m: U32, +cl: U32, +j: U32,
    +hm_lo: {Nat.is_le(U32.to_nat(G.off_gmask(c, gg)), U32.to_nat(m)) == True{} : Bool},
    +hm_hi: {Nat.is_lt(U32.to_nat(m), U32.to_nat(G.off_gpack(c, gg))) == True{} : Bool},
    +hp_lo: {Nat.is_le(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(p)) == True{} : Bool},
    +hp_hi: {Nat.is_lt(U32.to_nat(p), U32.to_nat(G.off_cpack(c, gg))) == True{} : Bool},
    +hc_lo: {Nat.is_le(U32.to_nat(G.off_gcls(c, gg)), U32.to_nat(cl)) == True{} : Bool},
    +hc_hi: {Nat.is_lt(U32.to_nat(cl), U32.to_nat(G.off_hh(c, gg))) == True{} : Bool},
    eb1: {U32.is_lt(j, G.off_gmask(c, gg)) == b1 : Bool},
    eb2: {Bool.and(U32.is_ge(j, G.off_cpack(c, gg)), U32.is_lt(j, G.off_gcls(c, gg))) == b2 : Bool},
    eb3: {U32.is_ge(j, G.off_hh(c, gg)) == b3 : Bool},
    hor: {Bool.or(b1, Bool.or(b2, b3)) == True{} : Bool}) ->
  Arr.Arr.DPair<{U32.is_eq(p, j) == False{} : Bool},
  Arr.Arr.DPair<{U32.is_eq(m, j) == False{} : Bool},
                {U32.is_eq(cl, j) == False{} : Bool}>>:
  match b1:
    case True{}:
      +hj = WL.u32_lt_to_nat_lt(j, G.off_gmask(c, gg), eb1)
      +hgm_gp = WL.off_gmask_le_gpack(c, gg, hlay)
      +hgm_cp = NatProof.Nat.is_le_trans(U32.to_nat(G.off_gmask(c, gg)),
        U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(G.off_cpack(c, gg)),
        hgm_gp, WL.off_gpack_le_cpack(c, gg, hlay))
      +hgm_gc = NatProof.Nat.is_le_trans(U32.to_nat(G.off_gmask(c, gg)),
        U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(G.off_gcls(c, gg)),
        hgm_cp, WL.off_cpack_le_gcls(c, gg, hlay))
      +ep = WL.ne_of_bound_le_cell(p, G.off_gmask(c, gg), j, hj,
        NatProof.Nat.is_le_trans(U32.to_nat(G.off_gmask(c, gg)),
          U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(p), hgm_gp, hp_lo))
      +em = WL.ne_of_bound_le_cell(m, G.off_gmask(c, gg), j, hj, hm_lo)
      +ec = WL.ne_of_bound_le_cell(cl, G.off_gmask(c, gg), j, hj,
        NatProof.Nat.is_le_trans(U32.to_nat(G.off_gmask(c, gg)),
          U32.to_nat(G.off_gcls(c, gg)), U32.to_nat(cl), hgm_gc, hc_lo))
      Arr.DPair{ep, Arr.DPair{em, ec}}
    case False{}:
      match b2:
        case True{}:
          WL.outside_g_ne_b2(c, gg, hlay, p, m, cl, j, hm_hi, hp_hi, hc_lo,
            Logic.Proof.and_split(
              U32.is_ge(j, G.off_cpack(c, gg)),
              U32.is_lt(j, G.off_gcls(c, gg)), eb2))
        case False{}:
          match b3:
            case True{}:
              +hh_j = WL.u32_ge_to_nat_le(j, G.off_hh(c, gg), eb3)
              +hcp_gc = WL.off_cpack_le_gcls(c, gg, hlay)
              +hgc_hh = WL.off_gcls_le_hh(c, gg, hlay)
              +hcp_hh = NatProof.Nat.is_le_trans(U32.to_nat(G.off_cpack(c, gg)),
                U32.to_nat(G.off_gcls(c, gg)), U32.to_nat(G.off_hh(c, gg)), hcp_gc, hgc_hh)
              +hgp_hh = NatProof.Nat.is_le_trans(U32.to_nat(G.off_gpack(c, gg)),
                U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(G.off_hh(c, gg)),
                WL.off_gpack_le_cpack(c, gg, hlay), hcp_hh)
              +ep = WL.ne_of_cell_lt_bound(p, G.off_hh(c, gg), j,
                NatProof.Nat.is_lt_le_trans(U32.to_nat(p), U32.to_nat(G.off_cpack(c, gg)),
                  U32.to_nat(G.off_hh(c, gg)), hp_hi, hcp_hh),
                hh_j)
              +em = WL.ne_of_cell_lt_bound(m, G.off_hh(c, gg), j,
                NatProof.Nat.is_lt_le_trans(U32.to_nat(m), U32.to_nat(G.off_gpack(c, gg)),
                  U32.to_nat(G.off_hh(c, gg)), hm_hi, hgp_hh),
                hh_j)
              +ec = WL.ne_of_cell_lt_bound(cl, G.off_hh(c, gg), j, hc_hi, hh_j)
              Arr.DPair{ep, Arr.DPair{em, ec}}
            case False{}:
              Empty.absurd(
                Arr.Arr.DPair<{U32.is_eq(p, j) == False{} : Bool},
                Arr.Arr.DPair<{U32.is_eq(m, j) == False{} : Bool},
                              {U32.is_eq(cl, j) == False{} : Bool}>>,
                Logic.Proof.false_ne_true(hor))

def WL.outside_g_ne_ranges(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +n: U32, +j: U32,
    rm: WL.CellRange<d, G.off_gmask(c, gg), G.off_gpack(c, gg), U32.add(G.off_gmask(c, gg), n)>,
    rp: WL.CellRange<d, G.off_gpack(c, gg), G.off_cpack(c, gg), U32.add(G.off_gpack(c, gg), n)>,
    rc: WL.CellRange<d, G.off_gcls(c, gg), G.off_hh(c, gg), U32.add(G.off_gcls(c, gg), n)>,
    +hj: {WL.outside_g(c, gg, j) == True{} : Bool}) ->
  Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
  Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>>:
  match rm rp rc:
    case CellRange{+hm_lo, +hm_hi, +hm_zf} CellRange{+hp_lo, +hp_hi, +hp_zf} CellRange{+hc_lo, +hc_hi, +hc_zf}:
      WL.outside_g_ne_split(
        U32.is_lt(j, G.off_gmask(c, gg)),
        Bool.and(U32.is_ge(j, G.off_cpack(c, gg)), U32.is_lt(j, G.off_gcls(c, gg))),
        U32.is_ge(j, G.off_hh(c, gg)),
        c, gg, hlay,
        U32.add(G.off_gpack(c, gg), n),
        U32.add(G.off_gmask(c, gg), n),
        U32.add(G.off_gcls(c, gg), n),
        j,
        hm_lo, hm_hi, hp_lo, hp_hi, hc_lo, hc_hi,
        {==}, {==}, {==}, hj)

def WL.outside_g_ne(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, gg) == True{} : Bool},
    +j: U32, +hj: {WL.outside_g(c, gg, j) == True{} : Bool}) ->
  Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
  Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>>:
  WL.outside_g_ne_ranges(d, c, gg, hlay, n, j,
    WL.gmask_range(d, c, gg, hlay, hfit, n, hn),
    WL.gpack_range(d, c, gg, hlay, hfit, n, hn),
    WL.gcls_range(d, c, gg, hlay, hfit, n, hn),
    hj)

def WL.cr_lo(-d: Nat, -off: U32, -next: U32, -cell: U32,
    r: WL.CellRange<d, off, next, cell>) ->
  {Nat.is_le(U32.to_nat(off), U32.to_nat(cell)) == True{} : Bool}:
  match r:
    case CellRange{hlo, hhi, hzf}:
      hlo

def WL.cr_hi(-d: Nat, -off: U32, -next: U32, -cell: U32,
    r: WL.CellRange<d, off, next, cell>) ->
  {Nat.is_lt(U32.to_nat(cell), U32.to_nat(next)) == True{} : Bool}:
  match r:
    case CellRange{hlo, hhi, hzf}:
      hhi

def WL.cr_zf(-d: Nat, -off: U32, -next: U32, -cell: U32,
    r: WL.CellRange<d, off, next, cell>) ->
  {Arr.Arr.u32_zero_from(d, cell) == True{} : Bool}:
  match r:
    case CellRange{hlo, hhi, hzf}:
      hzf

def WL.nat_lt_succ_r(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_lt(0n, 1n) == True{} : Bool}, Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_lt(1n+ap, 1n) == True{} : Bool}, Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      WL.nat_lt_succ_r(ap, bp, h)

def WL.nat_add_lt_l(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_lt(b, c) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, b), Nat.add(a, c)) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+ap:
      WL.nat_add_lt_l(ap, b, c, h)

def WL.nat_add_sub_cancel_l(+a: Nat, +b: Nat) ->
  {Nat.sub(Nat.add(a, b), a) == b : Nat}:
  match a:
    case 0n:
      match b:
        case 0n:
          {==}
        case 1n+bp:
          {==}
    case 1n+ap:
      WL.nat_add_sub_cancel_l(ap, b)

def WL.word_at(+ws: +List<+List<Nat>>, +i: Nat) -> +List<Nat>:
  match ws i:
    case Con{+w, +rest} 0n:
      w
    case Con{+w, +rest} 1n+ip:
      WL.word_at(rest, ip)
    case Nil{} _:
      Nil{}

def WL.list_get_word_at(+ws: +List<+List<Nat>>, +i: Nat,
    +hi: {Nat.is_lt(i, List.length(&2, +List<Nat>, ws)) == True{} : Bool}) ->
  {List.get(&2, +List<Nat>, ws, i) == Some{WL.word_at(ws, i)} : Maybe<&2, +List<Nat>>}:
  match ws i:
    case Con{+w, +rest} 0n:
      {==}
    case Con{+w, +rest} 1n+ip:
      WL.list_get_word_at(rest, ip, hi)
    case Nil{} 0n:
      Empty.absurd({List.get(&2, +List<Nat>, Nil{}, 0n) == Some{Nil{}} : Maybe<&2, +List<Nat>>},
        Logic.Proof.false_ne_true(hi))
    case Nil{} 1n+ip:
      Empty.absurd({List.get(&2, +List<Nat>, Nil{}, 1n+ip) == Some{Nil{}} : Maybe<&2, +List<Nat>>},
        Logic.Proof.false_ne_true(hi))

# 3.3: T.fill_g contents and frame.

def WL.fg_step_v(+d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32,
    +c: U32, +gg: U32, +n: U32, +t: EV.EV.Tr) -> EV.EV.Tr:
  +t1 = EV.EV.vset(t, U32.add(G.off_gpack(c, gg), n), T.pack5(d0, d1, d2, d3, d4))
  +t2 = EV.EV.vset(t1, U32.add(G.off_gmask(c, gg), n), T.lmask5(d0, d1, d2, d3, d4))
  EV.EV.vset(t2, U32.add(G.off_gcls(c, gg), n), T.gcls5(d0, d1, d2, d3, d4))

def WL.fg_word5_v(+w: WL.Word5, +n: U32, +q0: U32, +q1: U32, +q2: U32,
    +q3: U32, +q4: U32, +c: U32, +gg: U32, +t: EV.EV.Tr) -> EV.EV.Tr:
  match w:
    case W5{+x0, +x1, +x2, +x3, +x4}:
      +a0 = U32.and(U32.sub(x0, 65), 31)
      +a1 = U32.and(U32.sub(x1, 65), 31)
      +a2 = U32.and(U32.sub(x2, 65), 31)
      +a3 = U32.and(U32.sub(x3, 65), 31)
      +a4 = U32.and(U32.sub(x4, 65), 31)
      +t1 = WL.fg_step_v(q1, q2, q3, q4, a0, c, gg, n, t)
      +t2 = WL.fg_step_v(q2, q3, q4, a0, a1, c, gg, n, t1)
      +t3 = WL.fg_step_v(q3, q4, a0, a1, a2, c, gg, n, t2)
      +t4 = WL.fg_step_v(q4, a0, a1, a2, a3, c, gg, n, t3)
      WL.fg_step_v(a0, a1, a2, a3, a4, c, gg, n, t4)

def WL.fgv(+ls: WL.Lines, +n: U32, +q0: U32, +q1: U32, +q2: U32,
    +q3: U32, +q4: U32, +c: U32, +gg: U32, +t: EV.EV.Tr) -> EV.EV.Tr:
  match ls:
    case LEnd{}:
      t
    case LLast{w}:
      WL.fg_word5_v(w, n, q0, q1, q2, q3, q4, c, gg, t)
    case LCons{w, rest}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t5 = WL.fg_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t)
          +t6 = WL.fg_step_v(a0, a1, a2, a3, a4, c, gg, n, t5)
          WL.fgv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6)

def WL.fg_step_depth(+d: Nat, +d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32,
    +c: U32, +gg: U32, +n: U32, +t: EV.EV.Tr, +hd: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, WL.fg_step_v(d0, d1, d2, d3, d4, c, gg, n, t)):
  +t1 = EV.EV.vset(t, U32.add(G.off_gpack(c, gg), n), T.pack5(d0, d1, d2, d3, d4))
  +hd1 = EV.EV.tdepth_vset(d, t, U32.add(G.off_gpack(c, gg), n), T.pack5(d0, d1, d2, d3, d4), hd)
  +t2 = EV.EV.vset(t1, U32.add(G.off_gmask(c, gg), n), T.lmask5(d0, d1, d2, d3, d4))
  +hd2 = EV.EV.tdepth_vset(d, t1, U32.add(G.off_gmask(c, gg), n), T.lmask5(d0, d1, d2, d3, d4), hd1)
  EV.EV.tdepth_vset(d, t2, U32.add(G.off_gcls(c, gg), n), T.gcls5(d0, d1, d2, d3, d4), hd2)

def WL.fg_word5_depth(+d: Nat, +w: WL.Word5, +n: U32, +q0: U32, +q1: U32, +q2: U32,
    +q3: U32, +q4: U32, +c: U32, +gg: U32, +t: EV.EV.Tr, +hd: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, WL.fg_word5_v(w, n, q0, q1, q2, q3, q4, c, gg, t)):
  match w:
    case W5{+x0, +x1, +x2, +x3, +x4}:
      +a0 = U32.and(U32.sub(x0, 65), 31)
      +a1 = U32.and(U32.sub(x1, 65), 31)
      +a2 = U32.and(U32.sub(x2, 65), 31)
      +a3 = U32.and(U32.sub(x3, 65), 31)
      +a4 = U32.and(U32.sub(x4, 65), 31)
      +t1 = WL.fg_step_v(q1, q2, q3, q4, a0, c, gg, n, t)
      +hd1 = WL.fg_step_depth(d, q1, q2, q3, q4, a0, c, gg, n, t, hd)
      +t2 = WL.fg_step_v(q2, q3, q4, a0, a1, c, gg, n, t1)
      +hd2 = WL.fg_step_depth(d, q2, q3, q4, a0, a1, c, gg, n, t1, hd1)
      +t3 = WL.fg_step_v(q3, q4, a0, a1, a2, c, gg, n, t2)
      +hd3 = WL.fg_step_depth(d, q3, q4, a0, a1, a2, c, gg, n, t2, hd2)
      +t4 = WL.fg_step_v(q4, a0, a1, a2, a3, c, gg, n, t3)
      +hd4 = WL.fg_step_depth(d, q4, a0, a1, a2, a3, c, gg, n, t3, hd3)
      WL.fg_step_depth(d, a0, a1, a2, a3, a4, c, gg, n, t4, hd4)

def WL.fgv_depth(+d: Nat, +ls: WL.Lines, +n: U32, +q0: U32, +q1: U32, +q2: U32,
    +q3: U32, +q4: U32, +c: U32, +gg: U32, +t: EV.EV.Tr, +hd: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, WL.fgv(ls, n, q0, q1, q2, q3, q4, c, gg, t)):
  match ls:
    case LEnd{}:
      hd
    case LLast{w}:
      WL.fg_word5_depth(d, w, n, q0, q1, q2, q3, q4, c, gg, t, hd)
    case LCons{w, rest}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t5 = WL.fg_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t)
          +hd5 = WL.fg_word5_depth(d, W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t, hd)
          +t6 = WL.fg_step_v(a0, a1, a2, a3, a4, c, gg, n, t5)
          +hd6 = WL.fg_step_depth(d, a0, a1, a2, a3, a4, c, gg, n, t5, hd5)
          WL.fgv_depth(d, rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6, hd6)

def WL.az_isnl_zero(+x: U32, +hx: {WL.is_az_u32(x) == True{} : Bool}) ->
  {U32.max(A.eq01(x, 10), A.eq01(x, 13)) == 0 : U32}:
  +e10 : {A.eq01(x, 10) == 0 : U32} =
    Equal.trans(U32, A.eq01(x, 10), FA.FA.b01(U32.is_eq(x, 10)), 0,
      FA.FA.eq01_eq(x, 10),
      Equal.cong(Bool, U32, b => FA.FA.b01(b), U32.is_eq(x, 10), False{}, WL.az_ne_10(x, hx)))
  +e13 : {A.eq01(x, 13) == 0 : U32} =
    Equal.trans(U32, A.eq01(x, 13), FA.FA.b01(U32.is_eq(x, 13)), 0,
      FA.FA.eq01_eq(x, 13),
      Equal.cong(Bool, U32, b => FA.FA.b01(b), U32.is_eq(x, 13), False{}, WL.az_ne_13(x, hx)))
  %Equal.sym(U32, A.eq01(x, 10), 0, e10) : {U32.max(_, A.eq01(x, 13)) == 0 : U32}
  %Equal.sym(U32, A.eq01(x, 13), 0, e13) : {U32.max(0, _) == 0 : U32}
  {==}

def WL.fg_unfold(+rest: String, +n: U32, +n1: U32, +k1: U32,
    +d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32, +c: U32, +gg: U32,
    a: Array<U32>) -> Array<U32>:
  +p = T.pack5(d0, d1, d2, d3, d4)
  +m = T.lmask5(d0, d1, d2, d3, d4)
  +o1 = G.off_gpack(c, gg)
  +o2 = G.off_gmask(c, gg)
  +o3 = U32.add(G.off_gcls(c, gg), n)
  +cl = T.gcls5(d0, d1, d2, d3, d4)
  a1 = Array.set(U32, a, U32.add(o1, n), p)
  a2 = Array.set(U32, a1, U32.add(o2, n), m)
  a3 = Array.set(U32, a2, o3, cl)
  T.fill_g_go(rest, n1, k1, d0, d1, d2, d3, d4, c, gg, a3)

def WL.fg_unfold_use(+rest: String, +n: U32, +n1: U32, +k1: U32,
    +d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +target: EV.EV.Tr,
    cont: @b: Array<U32> ->
          {EV.EV.view(b) == WL.fg_step_v(d0, d1, d2, d3, d4, c, gg, n, m) : EV.EV.Tr} ->
          {EV.EV.view(T.fill_g_go(rest, n1, k1, d0, d1, d2, d3, d4, c, gg, b)) == target : EV.EV.Tr}) ->
  {EV.EV.view(WL.fg_unfold(rest, n, n1, k1, d0, d1, d2, d3, d4, c, gg, a)) == target : EV.EV.Tr}:
  WL.set3_use(
    b => {EV.EV.view(T.fill_g_go(rest, n1, k1, d0, d1, d2, d3, d4, c, gg, b)) == target : EV.EV.Tr},
    a,
    U32.add(G.off_gpack(c, gg), n), T.pack5(d0, d1, d2, d3, d4),
    U32.add(G.off_gmask(c, gg), n), T.lmask5(d0, d1, d2, d3, d4),
    U32.add(G.off_gcls(c, gg), n), T.gcls5(d0, d1, d2, d3, d4),
    m, evm,
    b => eb => evb => cont(b, evb))

def WL.fg_az_step(+x: U32, +rest: String, +n: U32, +k: U32,
    +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +target: EV.EV.Tr,
    +hx: {WL.is_az_u32(x) == True{} : Bool},
    cont: @b: Array<U32> ->
          {EV.EV.view(b) == WL.fg_step_v(q1, q2, q3, q4, U32.and(U32.sub(x, 65), 31), c, gg, n, m) : EV.EV.Tr} ->
          {EV.EV.view(T.fill_g_go(rest, n, U32.add(k, 1), q1, q2, q3, q4, U32.and(U32.sub(x, 65), 31), c, gg, b)) == target : EV.EV.Tr}) ->
  {EV.EV.view(T.fill_g_go(SCon{Chr{x}, rest}, n, k, q0, q1, q2, q3, q4, c, gg, a)) == target : EV.EV.Tr}:
  +isnl = U32.max(A.eq01(x, 10), A.eq01(x, 13))
  +hisnl : {isnl == 0 : U32} = WL.az_isnl_zero(x, hx)
  +ax = U32.and(U32.sub(x, 65), 31)
  +hn1 : {U32.add(n, U32.mul(isnl, A.eq01(k, 5))) == n : U32} =
    Equal.trans(U32,
      U32.add(n, U32.mul(isnl, A.eq01(k, 5))),
      U32.add(n, U32.mul(0, A.eq01(k, 5))),
      n,
      Equal.cong(U32, U32, z => U32.add(n, U32.mul(z, A.eq01(k, 5))), isnl, 0, hisnl),
      Equal.trans(U32, U32.add(n, U32.mul(0, A.eq01(k, 5))), U32.add(n, 0), n,
        Equal.cong(U32, U32, z => U32.add(n, z), U32.mul(0, A.eq01(k, 5)), 0,
          WL.mul_zero_l(A.eq01(k, 5))),
        WL.u32_add_zero_r(n)))
  +hk1 : {A.sel(isnl, 0, U32.add(k, 1)) == U32.add(k, 1) : U32} =
    Equal.trans(U32, A.sel(isnl, 0, U32.add(k, 1)), A.sel(0, 0, U32.add(k, 1)), U32.add(k, 1),
      Equal.cong(U32, U32, z => A.sel(z, 0, U32.add(k, 1)), isnl, 0, hisnl),
      FA.FA.sel_false(0, U32.add(k, 1)))
  +hd0 : {A.sel(isnl, q0, q1) == q1 : U32} =
    Equal.trans(U32, A.sel(isnl, q0, q1), A.sel(0, q0, q1), q1,
      Equal.cong(U32, U32, z => A.sel(z, q0, q1), isnl, 0, hisnl),
      FA.FA.sel_false(q0, q1))
  +hd1 : {A.sel(isnl, q1, q2) == q2 : U32} =
    Equal.trans(U32, A.sel(isnl, q1, q2), A.sel(0, q1, q2), q2,
      Equal.cong(U32, U32, z => A.sel(z, q1, q2), isnl, 0, hisnl),
      FA.FA.sel_false(q1, q2))
  +hd2 : {A.sel(isnl, q2, q3) == q3 : U32} =
    Equal.trans(U32, A.sel(isnl, q2, q3), A.sel(0, q2, q3), q3,
      Equal.cong(U32, U32, z => A.sel(z, q2, q3), isnl, 0, hisnl),
      FA.FA.sel_false(q2, q3))
  +hd3 : {A.sel(isnl, q3, q4) == q4 : U32} =
    Equal.trans(U32, A.sel(isnl, q3, q4), A.sel(0, q3, q4), q4,
      Equal.cong(U32, U32, z => A.sel(z, q3, q4), isnl, 0, hisnl),
      FA.FA.sel_false(q3, q4))
  +hd4 : {A.sel(isnl, q4, ax) == ax : U32} =
    Equal.trans(U32, A.sel(isnl, q4, ax), A.sel(0, q4, ax), ax,
      Equal.cong(U32, U32, z => A.sel(z, q4, ax), isnl, 0, hisnl),
      FA.FA.sel_false(q4, ax))
  %Equal.sym(U32, U32.add(n, U32.mul(isnl, A.eq01(k, 5))), n, hn1) : {
    EV.EV.view(WL.fg_unfold(rest, n, _, A.sel(isnl, 0, U32.add(k, 1)),
      A.sel(isnl, q0, q1), A.sel(isnl, q1, q2), A.sel(isnl, q2, q3),
      A.sel(isnl, q3, q4), A.sel(isnl, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(isnl, 0, U32.add(k, 1)), U32.add(k, 1), hk1) : {
    EV.EV.view(WL.fg_unfold(rest, n, n, _,
      A.sel(isnl, q0, q1), A.sel(isnl, q1, q2), A.sel(isnl, q2, q3),
      A.sel(isnl, q3, q4), A.sel(isnl, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(isnl, q0, q1), q1, hd0) : {
    EV.EV.view(WL.fg_unfold(rest, n, n, U32.add(k, 1),
      _, A.sel(isnl, q1, q2), A.sel(isnl, q2, q3),
      A.sel(isnl, q3, q4), A.sel(isnl, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(isnl, q1, q2), q2, hd1) : {
    EV.EV.view(WL.fg_unfold(rest, n, n, U32.add(k, 1),
      q1, _, A.sel(isnl, q2, q3),
      A.sel(isnl, q3, q4), A.sel(isnl, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(isnl, q2, q3), q3, hd2) : {
    EV.EV.view(WL.fg_unfold(rest, n, n, U32.add(k, 1),
      q1, q2, _, A.sel(isnl, q3, q4), A.sel(isnl, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(isnl, q3, q4), q4, hd3) : {
    EV.EV.view(WL.fg_unfold(rest, n, n, U32.add(k, 1),
      q1, q2, q3, _, A.sel(isnl, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(isnl, q4, ax), ax, hd4) : {
    EV.EV.view(WL.fg_unfold(rest, n, n, U32.add(k, 1),
      q1, q2, q3, q4, _, c, gg, a)) == target : EV.EV.Tr}
  WL.fg_unfold_use(rest, n, n, U32.add(k, 1), q1, q2, q3, q4, ax, c, gg, a, m, evm, target, cont)

def WL.fg_nl_k5_step(+rest: String, +n: U32,
    +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +target: EV.EV.Tr,
    cont: @b: Array<U32> ->
          {EV.EV.view(b) == WL.fg_step_v(q0, q1, q2, q3, q4, c, gg, n, m) : EV.EV.Tr} ->
          {EV.EV.view(T.fill_g_go(rest, U32.add(n, 1), 0, q0, q1, q2, q3, q4, c, gg, b)) == target : EV.EV.Tr}) ->
  {EV.EV.view(T.fill_g_go(SCon{Chr{10}, rest}, n, 5, q0, q1, q2, q3, q4, c, gg, a)) == target : EV.EV.Tr}:
  +ax = U32.and(U32.sub(10, 65), 31)
  +hd0 = FA.FA.sel_true(q0, q1)
  +hd1 = FA.FA.sel_true(q1, q2)
  +hd2 = FA.FA.sel_true(q2, q3)
  +hd3 = FA.FA.sel_true(q3, q4)
  +hd4 = FA.FA.sel_true(q4, ax)
  %Equal.sym(U32, A.sel(1, q0, q1), q0, hd0) : {
    EV.EV.view(WL.fg_unfold(rest, n, U32.add(n, 1), 0,
      _, A.sel(1, q1, q2), A.sel(1, q2, q3),
      A.sel(1, q3, q4), A.sel(1, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(1, q1, q2), q1, hd1) : {
    EV.EV.view(WL.fg_unfold(rest, n, U32.add(n, 1), 0,
      q0, _, A.sel(1, q2, q3),
      A.sel(1, q3, q4), A.sel(1, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(1, q2, q3), q2, hd2) : {
    EV.EV.view(WL.fg_unfold(rest, n, U32.add(n, 1), 0,
      q0, q1, _, A.sel(1, q3, q4), A.sel(1, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(1, q3, q4), q3, hd3) : {
    EV.EV.view(WL.fg_unfold(rest, n, U32.add(n, 1), 0,
      q0, q1, q2, _, A.sel(1, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(1, q4, ax), q4, hd4) : {
    EV.EV.view(WL.fg_unfold(rest, n, U32.add(n, 1), 0,
      q0, q1, q2, q3, _, c, gg, a)) == target : EV.EV.Tr}
  WL.fg_unfold_use(rest, n, U32.add(n, 1), 0, q0, q1, q2, q3, q4, c, gg, a, m, evm, target, cont)

def WL.w5_a0(w: WL.Word5) -> U32:
  match w:
    case W5{x0, x1, x2, x3, x4}:
      U32.and(U32.sub(x0, 65), 31)

def WL.w5_a1(w: WL.Word5) -> U32:
  match w:
    case W5{x0, x1, x2, x3, x4}:
      U32.and(U32.sub(x1, 65), 31)

def WL.w5_a2(w: WL.Word5) -> U32:
  match w:
    case W5{x0, x1, x2, x3, x4}:
      U32.and(U32.sub(x2, 65), 31)

def WL.w5_a3(w: WL.Word5) -> U32:
  match w:
    case W5{x0, x1, x2, x3, x4}:
      U32.and(U32.sub(x3, 65), 31)

def WL.w5_a4(w: WL.Word5) -> U32:
  match w:
    case W5{x0, x1, x2, x3, x4}:
      U32.and(U32.sub(x4, 65), 31)

def WL.fg_word5_view(+w: WL.Word5, +hw: {WL.word5_ok(w) == True{} : Bool},
    +rest: String, +n: U32,
    +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +target: EV.EV.Tr,
    cont: @b: Array<U32> ->
          {EV.EV.view(b) == WL.fg_word5_v(w, n, q0, q1, q2, q3, q4, c, gg, m) : EV.EV.Tr} ->
          {EV.EV.view(T.fill_g_go(rest, n, 5,
            WL.w5_a0(w), WL.w5_a1(w), WL.w5_a2(w), WL.w5_a3(w), WL.w5_a4(w), c, gg, b))
           == target : EV.EV.Tr}) ->
  {EV.EV.view(T.fill_g_go(WL.word5_str(w, rest), n, 0, q0, q1, q2, q3, q4, c, gg, a))
   == target : EV.EV.Tr}:
  match w:
    case W5{+x0, +x1, +x2, +x3, +x4}:
      +h0 = WL.w5_h0(x0, x1, x2, x3, x4, hw)
      +h1 = WL.w5_h1(x0, x1, x2, x3, x4, hw)
      +h2 = WL.w5_h2(x0, x1, x2, x3, x4, hw)
      +h3 = WL.w5_h3(x0, x1, x2, x3, x4, hw)
      +h4 = WL.w5_h4(x0, x1, x2, x3, x4, hw)
      +a0 = U32.and(U32.sub(x0, 65), 31)
      +a1 = U32.and(U32.sub(x1, 65), 31)
      +a2 = U32.and(U32.sub(x2, 65), 31)
      +a3 = U32.and(U32.sub(x3, 65), 31)
      +a4 = U32.and(U32.sub(x4, 65), 31)
      +t1 = WL.fg_step_v(q1, q2, q3, q4, a0, c, gg, n, m)
      +t2 = WL.fg_step_v(q2, q3, q4, a0, a1, c, gg, n, t1)
      +t3 = WL.fg_step_v(q3, q4, a0, a1, a2, c, gg, n, t2)
      +t4 = WL.fg_step_v(q4, a0, a1, a2, a3, c, gg, n, t3)
      WL.fg_az_step(x0, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, rest}}}},
        n, 0, q0, q1, q2, q3, q4, c, gg, a, m, evm, target, h0,
        b1 => ev1 =>
          WL.fg_az_step(x1, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, rest}}},
            n, 1, q1, q2, q3, q4, a0, c, gg, b1, t1, ev1, target, h1,
            b2 => ev2 =>
              WL.fg_az_step(x2, SCon{Chr{x3}, SCon{Chr{x4}, rest}},
                n, 2, q2, q3, q4, a0, a1, c, gg, b2, t2, ev2, target, h2,
                b3 => ev3 =>
                  WL.fg_az_step(x3, SCon{Chr{x4}, rest},
                    n, 3, q3, q4, a0, a1, a2, c, gg, b3, t3, ev3, target, h3,
                    b4 => ev4 =>
                      WL.fg_az_step(x4, rest,
                        n, 4, q4, a0, a1, a2, a3, c, gg, b4, t4, ev4, target, h4,
                        cont)))))

def WL.fg_lines_view(+ls: WL.Lines, +hok: {WL.lines_ok(ls) == True{} : Bool},
    +n: U32, +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32,
    +c: U32, +gg: U32, a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr}) ->
  {EV.EV.view(T.fill_g_go(WL.lines_to_str(ls), n, 0, q0, q1, q2, q3, q4, c, gg, a))
   == WL.fgv(ls, n, q0, q1, q2, q3, q4, c, gg, m) : EV.EV.Tr}:
  match ls:
    case LEnd{}:
      evm
    case LLast{+w}:
      WL.fg_word5_view(w, hok, SNil{}, n, q0, q1, q2, q3, q4, c, gg, a, m, evm,
        WL.fg_word5_v(w, n, q0, q1, q2, q3, q4, c, gg, m),
        b => evb => evb)
    case LCons{+w, +rest}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +hw = Logic.Proof.and_true_l(WL.word5_ok(W5{x0, x1, x2, x3, x4}), WL.lines_ok(rest), hok)
          +hr = Logic.Proof.and_true_r(WL.word5_ok(W5{x0, x1, x2, x3, x4}), WL.lines_ok(rest), hok)
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t5 = WL.fg_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, m)
          +t6 = WL.fg_step_v(a0, a1, a2, a3, a4, c, gg, n, t5)
          +tgt = WL.fgv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6)
          WL.fg_word5_view(W5{x0, x1, x2, x3, x4}, hw, SCon{Chr{10}, WL.lines_to_str(rest)},
            n, q0, q1, q2, q3, q4, c, gg, a, m, evm, tgt,
            b5 => ev5 =>
              WL.fg_nl_k5_step(WL.lines_to_str(rest), n, a0, a1, a2, a3, a4, c, gg,
                b5, t5, ev5, tgt,
                b6 => ev6 =>
                  WL.fg_lines_view(rest, hr, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg,
                    b6, t6, ev6)))

def WL.fill_g_view(+gtext: String, +hval: {M.valid_text(gtext) == True{} : Bool},
    +c: U32, +gg: U32, a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr}) ->
  {EV.EV.view(T.fill_g(gtext, c, gg, a))
   == WL.fgv(WL.parse_lines(gtext), 0, 0, 0, 0, 0, 0, c, gg, m) : EV.EV.Tr}:
  +hgo = WL.valid_text_is_go(gtext, hval)
  +es = WL.parse_lines_str(gtext, hgo)
  +hok = WL.parse_lines_ok(gtext, hgo)
  %Equal.sym(String, gtext, WL.lines_to_str(WL.parse_lines(gtext)), es) : {
    EV.EV.view(T.fill_g_go(_, 0, 0, 0, 0, 0, 0, 0, c, gg, a))
    == WL.fgv(WL.parse_lines(gtext), 0, 0, 0, 0, 0, 0, c, gg, m) : EV.EV.Tr}
  WL.fg_lines_view(WL.parse_lines(gtext), hok, 0, 0, 0, 0, 0, 0, c, gg, a, m, evm)

def WL.fg_step_gpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, gg) == True{} : Bool},
    +d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t)) ->
  {EV.EV.vget(WL.fg_step_v(d0, d1, d2, d3, d4, c, gg, n, t), U32.add(G.off_gpack(c, gg), n))
   == T.pack5(d0, d1, d2, d3, d4) : U32}:
  +rp = WL.gpack_range(d, c, gg, hlay, hfit, n, hn)
  +rm = WL.gmask_range(d, c, gg, hlay, hfit, n, hn)
  +rc = WL.gcls_range(d, c, gg, hlay, hfit, n, hn)
  +p = U32.add(G.off_gpack(c, gg), n)
  +m = U32.add(G.off_gmask(c, gg), n)
  +cl = U32.add(G.off_gcls(c, gg), n)
  +val_p = T.pack5(d0, d1, d2, d3, d4)
  +val_m = T.lmask5(d0, d1, d2, d3, d4)
  +val_c = T.gcls5(d0, d1, d2, d3, d4)
  +t1 = EV.EV.vset(t, p, val_p)
  +t2 = EV.EV.vset(t1, m, val_m)
  +t3 = EV.EV.vset(t2, cl, val_c)
  +hd1 = EV.EV.tdepth_vset(d, t, p, val_p, hdt)
  +hd2 = EV.EV.tdepth_vset(d, t1, m, val_m, hd1)
  +e1 : {EV.EV.vget(t1, p) == val_p : U32} = EV.EV.vget_vset_same(d, t, p, val_p, hdt)
  +em_p = WL.ne_of_cell_lt_bound(m, G.off_gpack(c, gg), p,
    WL.cr_hi(d, G.off_gmask(c, gg), G.off_gpack(c, gg), m, rm),
    WL.cr_lo(d, G.off_gpack(c, gg), G.off_cpack(c, gg), p, rp))
  +e2 : {EV.EV.vget(t2, p) == EV.EV.vget(t1, p) : U32} =
    EV.EV.vget_vset_diff(d, t1, m, p, val_m, hd1, hlt_d,
      WL.cr_zf(d, G.off_gmask(c, gg), G.off_gpack(c, gg), m, rm),
      WL.cr_zf(d, G.off_gpack(c, gg), G.off_cpack(c, gg), p, rp), em_p)
  +ec_p = WL.ne_of_bound_le_cell(cl, G.off_gcls(c, gg), p,
    NatProof.Nat.is_lt_le_trans(U32.to_nat(p), U32.to_nat(G.off_cpack(c, gg)),
      U32.to_nat(G.off_gcls(c, gg)),
      WL.cr_hi(d, G.off_gpack(c, gg), G.off_cpack(c, gg), p, rp),
      WL.off_cpack_le_gcls(c, gg, hlay)),
    WL.cr_lo(d, G.off_gcls(c, gg), G.off_hh(c, gg), cl, rc))
  +e3 : {EV.EV.vget(t3, p) == EV.EV.vget(t2, p) : U32} =
    EV.EV.vget_vset_diff(d, t2, cl, p, val_c, hd2, hlt_d,
      WL.cr_zf(d, G.off_gcls(c, gg), G.off_hh(c, gg), cl, rc),
      WL.cr_zf(d, G.off_gpack(c, gg), G.off_cpack(c, gg), p, rp), ec_p)
  Equal.trans(U32, EV.EV.vget(t3, p), EV.EV.vget(t1, p), val_p,
    Equal.trans(U32, EV.EV.vget(t3, p), EV.EV.vget(t2, p), EV.EV.vget(t1, p), e3, e2), e1)

def WL.fg_step_preserve(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, gg) == True{} : Bool},
    +d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t),
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +nep: {U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
    +nem: {U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
    +nec: {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}) ->
  {EV.EV.vget(WL.fg_step_v(d0, d1, d2, d3, d4, c, gg, n, t), j) == EV.EV.vget(t, j) : U32}:
  +rp = WL.gpack_range(d, c, gg, hlay, hfit, n, hn)
  +rm = WL.gmask_range(d, c, gg, hlay, hfit, n, hn)
  +rc = WL.gcls_range(d, c, gg, hlay, hfit, n, hn)
  +p = U32.add(G.off_gpack(c, gg), n)
  +m = U32.add(G.off_gmask(c, gg), n)
  +cl = U32.add(G.off_gcls(c, gg), n)
  +val_p = T.pack5(d0, d1, d2, d3, d4)
  +val_m = T.lmask5(d0, d1, d2, d3, d4)
  +val_c = T.gcls5(d0, d1, d2, d3, d4)
  +t1 = EV.EV.vset(t, p, val_p)
  +t2 = EV.EV.vset(t1, m, val_m)
  +t3 = EV.EV.vset(t2, cl, val_c)
  +hd1 = EV.EV.tdepth_vset(d, t, p, val_p, hdt)
  +hd2 = EV.EV.tdepth_vset(d, t1, m, val_m, hd1)
  +e1 = EV.EV.vget_vset_diff(d, t, p, j, val_p, hdt, hlt_d,
    WL.cr_zf(d, G.off_gpack(c, gg), G.off_cpack(c, gg), p, rp), hzj, nep)
  +e2 = EV.EV.vget_vset_diff(d, t1, m, j, val_m, hd1, hlt_d,
    WL.cr_zf(d, G.off_gmask(c, gg), G.off_gpack(c, gg), m, rm), hzj, nem)
  +e3 = EV.EV.vget_vset_diff(d, t2, cl, j, val_c, hd2, hlt_d,
    WL.cr_zf(d, G.off_gcls(c, gg), G.off_hh(c, gg), cl, rc), hzj, nec)
  Equal.trans(U32, EV.EV.vget(t3, j), EV.EV.vget(t1, j), EV.EV.vget(t, j),
    Equal.trans(U32, EV.EV.vget(t3, j), EV.EV.vget(t2, j), EV.EV.vget(t1, j), e3, e2), e1)

def WL.fg_word5_preserve(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, gg) == True{} : Bool},
    +w: WL.Word5, +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t),
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +nep: {U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
    +nem: {U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
    +nec: {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}) ->
  {EV.EV.vget(WL.fg_word5_v(w, n, q0, q1, q2, q3, q4, c, gg, t), j) == EV.EV.vget(t, j) : U32}:
  match w:
    case W5{+x0, +x1, +x2, +x3, +x4}:
      +a0 = U32.and(U32.sub(x0, 65), 31)
      +a1 = U32.and(U32.sub(x1, 65), 31)
      +a2 = U32.and(U32.sub(x2, 65), 31)
      +a3 = U32.and(U32.sub(x3, 65), 31)
      +a4 = U32.and(U32.sub(x4, 65), 31)
      +t1 = WL.fg_step_v(q1, q2, q3, q4, a0, c, gg, n, t)
      +hd1 = WL.fg_step_depth(d, q1, q2, q3, q4, a0, c, gg, n, t, hdt)
      +t2 = WL.fg_step_v(q2, q3, q4, a0, a1, c, gg, n, t1)
      +hd2 = WL.fg_step_depth(d, q2, q3, q4, a0, a1, c, gg, n, t1, hd1)
      +t3 = WL.fg_step_v(q3, q4, a0, a1, a2, c, gg, n, t2)
      +hd3 = WL.fg_step_depth(d, q3, q4, a0, a1, a2, c, gg, n, t2, hd2)
      +t4 = WL.fg_step_v(q4, a0, a1, a2, a3, c, gg, n, t3)
      +hd4 = WL.fg_step_depth(d, q4, a0, a1, a2, a3, c, gg, n, t3, hd3)
      +t5 = WL.fg_step_v(a0, a1, a2, a3, a4, c, gg, n, t4)
      +e1 = WL.fg_step_preserve(d, hlt_d, c, gg, hlay, hfit, n, hn, q1, q2, q3, q4, a0, t, hdt, j, hzj, nep, nem, nec)
      +e2 = WL.fg_step_preserve(d, hlt_d, c, gg, hlay, hfit, n, hn, q2, q3, q4, a0, a1, t1, hd1, j, hzj, nep, nem, nec)
      +e3 = WL.fg_step_preserve(d, hlt_d, c, gg, hlay, hfit, n, hn, q3, q4, a0, a1, a2, t2, hd2, j, hzj, nep, nem, nec)
      +e4 = WL.fg_step_preserve(d, hlt_d, c, gg, hlay, hfit, n, hn, q4, a0, a1, a2, a3, t3, hd3, j, hzj, nep, nem, nec)
      +e5 = WL.fg_step_preserve(d, hlt_d, c, gg, hlay, hfit, n, hn, a0, a1, a2, a3, a4, t4, hd4, j, hzj, nep, nem, nec)
      Equal.trans(U32, EV.EV.vget(t5, j), EV.EV.vget(t3, j), EV.EV.vget(t, j),
        Equal.trans(U32, EV.EV.vget(t5, j), EV.EV.vget(t4, j), EV.EV.vget(t3, j), e5, e4),
        Equal.trans(U32, EV.EV.vget(t3, j), EV.EV.vget(t2, j), EV.EV.vget(t, j), e3,
          Equal.trans(U32, EV.EV.vget(t2, j), EV.EV.vget(t1, j), EV.EV.vget(t, j), e2, e1)))

def WL.nat_add_1_r(+x: Nat) -> {Nat.add(x, 1n) == 1n+x : Nat}:
  Equal.trans(Nat, Nat.add(x, 1n), 1n+Nat.add(x, 0n), 1n+x,
    NatProof.NatPrf.add_succ(x, 0n),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(x, 0n), x, NatProof.NatPrf.add_zero(x)))

def WL.len_succ_u32(+c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +n: U32, +rest_len: Nat,
    +hle: {Nat.is_le(Nat.add(U32.to_nat(n), 1n+rest_len), U32.to_nat(gg)) == True{} : Bool}) ->
  Arr.Arr.DPair<{U32.is_lt(n, gg) == True{} : Bool},
  Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), rest_len), U32.to_nat(gg)) == True{} : Bool}>>:
  +hn1_le : {Nat.is_le(1n+U32.to_nat(n), U32.to_nat(gg)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n+U32.to_nat(n), Nat.add(U32.to_nat(n), 1n+rest_len), U32.to_nat(gg),
      NatProof.Nat.is_le_eq_l(Nat.add(U32.to_nat(n), 1n+rest_len),
        Nat.add(U32.to_nat(n), 1n), 1n+U32.to_nat(n),
        WL.nat_add_1_r(U32.to_nat(n)),
        NatProof.Nat.is_le_add_l(1n, 1n+rest_len, U32.to_nat(n),
          NatProof.Nat.is_le_zero_l(rest_len))),
      hle)
  +hn_u32 = TB.TB.u32_lt_of_nat(n, gg,
    NatProof.Nat.is_lt_le_trans(U32.to_nat(n), 1n+U32.to_nat(n), U32.to_nat(gg),
      NatProof.Nat.is_lt_succ_self(U32.to_nat(n)), hn1_le))
  +hn_big = GL.GL.lt_lt_trans(n, gg, 2147483648, hn_u32,
    GL.GL.lt_lt_trans(gg, 1073741824, 2147483648, GL.GL.g_lt(c, gg, hlay), {==}))
  +eadd_0 : {U32.to_nat(U32.add(n, 1)) == Nat.add(U32.to_nat(n), 1n) : Nat} =
    FU.FU.u32_add_nat(n, 1, hn_big, {==})
  +eadd : {U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(n, 1)), Nat.add(U32.to_nat(n), 1n), 1n+U32.to_nat(n),
      eadd_0, WL.nat_add_1_r(U32.to_nat(n)))
  +eassoc : {Nat.add(U32.to_nat(U32.add(n, 1)), rest_len) == Nat.add(U32.to_nat(n), 1n+rest_len) : Nat} =
    Equal.trans(Nat,
      Nat.add(U32.to_nat(U32.add(n, 1)), rest_len),
      Nat.add(1n+U32.to_nat(n), rest_len),
      Nat.add(U32.to_nat(n), 1n+rest_len),
      Equal.cong(Nat, Nat, z => Nat.add(z, rest_len), U32.to_nat(U32.add(n, 1)), 1n+U32.to_nat(n), eadd),
      Equal.sym(Nat, Nat.add(U32.to_nat(n), 1n+rest_len), 1n+Nat.add(U32.to_nat(n), rest_len),
        NatProof.NatPrf.add_succ(U32.to_nat(n), rest_len)))
  +hle2 : {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), rest_len), U32.to_nat(gg)) == True{} : Bool} =
    %Equal.sym(Nat, Nat.add(U32.to_nat(U32.add(n, 1)), rest_len),
      Nat.add(U32.to_nat(n), 1n+rest_len), eassoc) : {Nat.is_le(_, U32.to_nat(gg)) == True{} : Bool}
    hle
  Arr.DPair{hn_u32, Arr.DPair{eadd, hle2}}

def WL.len1_lt_gg(+n: U32, +gg: U32,
    +hle: {Nat.is_le(Nat.add(U32.to_nat(n), 1n), U32.to_nat(gg)) == True{} : Bool}) ->
  {U32.is_lt(n, gg) == True{} : Bool}:
  +hn1 = NatProof.Nat.is_le_eq_l(U32.to_nat(gg), Nat.add(U32.to_nat(n), 1n), 1n+U32.to_nat(n),
    WL.nat_add_1_r(U32.to_nat(n)), hle)
  TB.TB.u32_lt_of_nat(n, gg,
    NatProof.Nat.is_lt_le_trans(U32.to_nat(n), 1n+U32.to_nat(n), U32.to_nat(gg),
      NatProof.Nat.is_lt_succ_self(U32.to_nat(n)), hn1))

def WL.in_region_add_go(+off: U32, +size: U32, +k: U32,
    p: {U32.to_nat(U32.add(off, k)) == Nat.add(U32.to_nat(off), U32.to_nat(k)) : Nat}
     & {Nat.is_lt(U32.to_nat(U32.add(off, k)), Nat.add(U32.to_nat(off), U32.to_nat(size))) == True{} : Bool}) ->
  {U32.to_nat(U32.add(off, k)) == Nat.add(U32.to_nat(off), U32.to_nat(k)) : Nat}:
  (hadd, hup) = p
  hadd

def WL.in_region_add(+off: U32, +size: U32, +k: U32,
    +hoff: {U32.is_lt(off, 1073741824) == True{} : Bool},
    +hsize: {U32.is_lt(size, 1073741824) == True{} : Bool},
    +hk: {U32.is_lt(k, size) == True{} : Bool}) ->
  {U32.to_nat(U32.add(off, k)) == Nat.add(U32.to_nat(off), U32.to_nat(k)) : Nat}:
  WL.in_region_add_go(off, size, k, GL.GL.in_region(off, size, k, hoff, hsize, hk))

def WL.fgv_preserve_outside(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +ls: WL.Lines, +n: U32, +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t),
    +hle: {Nat.is_le(Nat.add(U32.to_nat(n), WL.lines_len(ls)), U32.to_nat(gg)) == True{} : Bool},
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +hj: {WL.outside_g(c, gg, j) == True{} : Bool}) ->
  {EV.EV.vget(WL.fgv(ls, n, q0, q1, q2, q3, q4, c, gg, t), j) == EV.EV.vget(t, j) : U32}:
  match ls:
    case LEnd{}:
      {==}
    case LLast{+w}:
      +hn = WL.len1_lt_gg(n, gg, hle)
      +ne = WL.outside_g_ne(d, c, gg, hlay, hfit, n, hn, j, hj)
      +nep = WL.dp_fst({U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
        Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                      {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>, ne)
      +ne2 = WL.dp_snd({U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
        Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                      {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>, ne)
      +nem = WL.dp_fst({U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
        {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}, ne2)
      +nec = WL.dp_snd({U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
        {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}, ne2)
      WL.fg_word5_preserve(d, hlt_d, c, gg, hlay, hfit, n, hn, w, q0, q1, q2, q3, q4, t, hdt, j, hzj, nep, nem, nec)
    case LCons{+w, +rest}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +step = WL.len_succ_u32(c, gg, hlay, n, WL.lines_len(rest), hle)
          +hn = WL.dp_fst({U32.is_lt(n, gg) == True{} : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                          {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(gg)) == True{} : Bool}>,
            step)
          +step2 = WL.dp_snd({U32.is_lt(n, gg) == True{} : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                          {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(gg)) == True{} : Bool}>,
            step)
          +hle2 = WL.dp_snd({U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
            {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(gg)) == True{} : Bool},
            step2)
          +ne = WL.outside_g_ne(d, c, gg, hlay, hfit, n, hn, j, hj)
          +nep = WL.dp_fst({U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
            Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                          {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>, ne)
          +ne2 = WL.dp_snd({U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
            Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                          {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>, ne)
          +nem = WL.dp_fst({U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
            {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}, ne2)
          +nec = WL.dp_snd({U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
            {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}, ne2)
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t5 = WL.fg_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t)
          +hd5 = WL.fg_word5_depth(d, W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t, hdt)
          +t6 = WL.fg_step_v(a0, a1, a2, a3, a4, c, gg, n, t5)
          +hd6 = WL.fg_step_depth(d, a0, a1, a2, a3, a4, c, gg, n, t5, hd5)
          +e5 = WL.fg_word5_preserve(d, hlt_d, c, gg, hlay, hfit, n, hn, W5{x0, x1, x2, x3, x4}, q0, q1, q2, q3, q4, t, hdt, j, hzj, nep, nem, nec)
          +e6 = WL.fg_step_preserve(d, hlt_d, c, gg, hlay, hfit, n, hn, a0, a1, a2, a3, a4, t5, hd5, j, hzj, nep, nem, nec)
          +er = WL.fgv_preserve_outside(d, hlt_d, c, gg, hlay, hfit, rest, U32.add(n, 1), a0, a1, a2, a3, a4, t6, hd6, hle2, j, hzj, hj)
          Equal.trans(U32,
            EV.EV.vget(WL.fgv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6), j),
            EV.EV.vget(t5, j),
            EV.EV.vget(t, j),
            Equal.trans(U32,
              EV.EV.vget(WL.fgv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6), j),
              EV.EV.vget(t6, j), EV.EV.vget(t5, j), er, e6),
            e5)

def WL.before_gpack_ne(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, gg) == True{} : Bool},
    +g: U32, +hg_lt_n: {Nat.is_lt(U32.to_nat(g), U32.to_nat(n)) == True{} : Bool}) ->
  Arr.Arr.DPair<{Arr.Arr.u32_zero_from(d, U32.add(G.off_gpack(c, gg), g)) == True{} : Bool},
  Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gpack(c, gg), n), U32.add(G.off_gpack(c, gg), g)) == False{} : Bool},
  Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), U32.add(G.off_gpack(c, gg), g)) == False{} : Bool},
                {U32.is_eq(U32.add(G.off_gcls(c, gg), n), U32.add(G.off_gpack(c, gg), g)) == False{} : Bool}>>>:
  +hg_nat : {Nat.is_lt(U32.to_nat(g), U32.to_nat(gg)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(g), U32.to_nat(n), U32.to_nat(gg),
      hg_lt_n,
      NatProof.Nat.is_le_of_lt(U32.to_nat(n), U32.to_nat(gg), WL.u32_lt_to_nat_lt(n, gg, hn)))
  +hg = TB.TB.u32_lt_of_nat(g, gg, hg_nat)
  +j = U32.add(G.off_gpack(c, gg), g)
  +rp_g = WL.gpack_range(d, c, gg, hlay, hfit, g, hg)
  +rm_n = WL.gmask_range(d, c, gg, hlay, hfit, n, hn)
  +rc_n = WL.gcls_range(d, c, gg, hlay, hfit, n, hn)
  +hzj = WL.cr_zf(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rp_g)
  +ej = WL.in_region_add(G.off_gpack(c, gg), gg, g, GL.GL.off_gpack_lt(c, gg, hlay), GL.GL.g_lt(c, gg, hlay), hg)
  +ep = WL.in_region_add(G.off_gpack(c, gg), gg, n, GL.GL.off_gpack_lt(c, gg, hlay), GL.GL.g_lt(c, gg, hlay), hn)
  +hlt_sum : {Nat.is_lt(Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(g)),
                        Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(n))) == True{} : Bool} =
    WL.nat_add_lt_l(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(g), U32.to_nat(n), hg_lt_n)
  +hlt_jn : {Nat.is_lt(U32.to_nat(j), U32.to_nat(U32.add(G.off_gpack(c, gg), n))) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(U32.add(G.off_gpack(c, gg), n)),
      Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(n)), ep) : {
      Nat.is_lt(U32.to_nat(j), _) == True{} : Bool}
    %Equal.sym(Nat, U32.to_nat(j), Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(g)), ej) : {
      Nat.is_lt(_, Nat.add(U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(n))) == True{} : Bool}
    hlt_sum
  +nep = GL.GL.ne_idx_sym(U32.add(G.off_gpack(c, gg), n), j, hlt_jn)
  +nem = WL.ne_of_cell_lt_bound(U32.add(G.off_gmask(c, gg), n), G.off_gpack(c, gg), j,
    WL.cr_hi(d, G.off_gmask(c, gg), G.off_gpack(c, gg), U32.add(G.off_gmask(c, gg), n), rm_n),
    WL.cr_lo(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rp_g))
  +nec = WL.ne_of_bound_le_cell(U32.add(G.off_gcls(c, gg), n), G.off_gcls(c, gg), j,
    NatProof.Nat.is_lt_le_trans(U32.to_nat(j), U32.to_nat(G.off_cpack(c, gg)),
      U32.to_nat(G.off_gcls(c, gg)),
      WL.cr_hi(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rp_g),
      WL.off_cpack_le_gcls(c, gg, hlay)),
    WL.cr_lo(d, G.off_gcls(c, gg), G.off_hh(c, gg), U32.add(G.off_gcls(c, gg), n), rc_n))
  Arr.DPair{hzj, Arr.DPair{nep, Arr.DPair{nem, nec}}}

def WL.fgv_preserve_gpack_lt(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +ls: WL.Lines, +n: U32, +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t),
    +hle: {Nat.is_le(Nat.add(U32.to_nat(n), WL.lines_len(ls)), U32.to_nat(gg)) == True{} : Bool},
    +g: U32, +hg_lt_n: {Nat.is_lt(U32.to_nat(g), U32.to_nat(n)) == True{} : Bool}) ->
  {EV.EV.vget(WL.fgv(ls, n, q0, q1, q2, q3, q4, c, gg, t), U32.add(G.off_gpack(c, gg), g))
   == EV.EV.vget(t, U32.add(G.off_gpack(c, gg), g)) : U32}:
  match ls:
    case LEnd{}:
      {==}
    case LLast{+w}:
      +j = U32.add(G.off_gpack(c, gg), g)
      +hn = WL.len1_lt_gg(n, gg, hle)
      +ne = WL.before_gpack_ne(d, c, gg, hlay, hfit, n, hn, g, hg_lt_n)
      +hzj = WL.dp_fst({Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
        Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
        Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                      {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>>, ne)
      +r1 = WL.dp_snd({Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
        Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
        Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                      {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>>, ne)
      +nep = WL.dp_fst({U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
        Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                      {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>, r1)
      +r2 = WL.dp_snd({U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
        Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                      {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>, r1)
      +nem = WL.dp_fst({U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
        {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}, r2)
      +nec = WL.dp_snd({U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
        {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}, r2)
      WL.fg_word5_preserve(d, hlt_d, c, gg, hlay, hfit, n, hn, w, q0, q1, q2, q3, q4, t, hdt, j, hzj, nep, nem, nec)
    case LCons{+w, +rest}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +j = U32.add(G.off_gpack(c, gg), g)
          +step = WL.len_succ_u32(c, gg, hlay, n, WL.lines_len(rest), hle)
          +hn = WL.dp_fst({U32.is_lt(n, gg) == True{} : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                          {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(gg)) == True{} : Bool}>,
            step)
          +step2 = WL.dp_snd({U32.is_lt(n, gg) == True{} : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                          {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(gg)) == True{} : Bool}>,
            step)
          +eadd = WL.dp_fst({U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
            {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(gg)) == True{} : Bool},
            step2)
          +hle2 = WL.dp_snd({U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
            {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(gg)) == True{} : Bool},
            step2)
          +hg_lt_n2 : {Nat.is_lt(U32.to_nat(g), U32.to_nat(U32.add(n, 1))) == True{} : Bool} =
            %Equal.sym(Nat, U32.to_nat(U32.add(n, 1)), 1n+U32.to_nat(n), eadd) : {
              Nat.is_lt(U32.to_nat(g), _) == True{} : Bool}
            WL.nat_lt_succ_r(U32.to_nat(g), U32.to_nat(n), hg_lt_n)
          +ne = WL.before_gpack_ne(d, c, gg, hlay, hfit, n, hn, g, hg_lt_n)
          +hzj = WL.dp_fst({Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
            Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
            Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                          {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>>, ne)
          +r1 = WL.dp_snd({Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
            Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
            Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                          {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>>, ne)
          +nep = WL.dp_fst({U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
            Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                          {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>, r1)
          +r2 = WL.dp_snd({U32.is_eq(U32.add(G.off_gpack(c, gg), n), j) == False{} : Bool},
            Arr.Arr.DPair<{U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
                          {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}>, r1)
          +nem = WL.dp_fst({U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
            {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}, r2)
          +nec = WL.dp_snd({U32.is_eq(U32.add(G.off_gmask(c, gg), n), j) == False{} : Bool},
            {U32.is_eq(U32.add(G.off_gcls(c, gg), n), j) == False{} : Bool}, r2)
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t5 = WL.fg_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t)
          +hd5 = WL.fg_word5_depth(d, W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t, hdt)
          +t6 = WL.fg_step_v(a0, a1, a2, a3, a4, c, gg, n, t5)
          +hd6 = WL.fg_step_depth(d, a0, a1, a2, a3, a4, c, gg, n, t5, hd5)
          +e5 = WL.fg_word5_preserve(d, hlt_d, c, gg, hlay, hfit, n, hn, W5{x0, x1, x2, x3, x4}, q0, q1, q2, q3, q4, t, hdt, j, hzj, nep, nem, nec)
          +e6 = WL.fg_step_preserve(d, hlt_d, c, gg, hlay, hfit, n, hn, a0, a1, a2, a3, a4, t5, hd5, j, hzj, nep, nem, nec)
          +er = WL.fgv_preserve_gpack_lt(d, hlt_d, c, gg, hlay, hfit, rest, U32.add(n, 1), a0, a1, a2, a3, a4, t6, hd6, hle2, g, hg_lt_n2)
          Equal.trans(U32, EV.EV.vget(WL.fgv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6), j),
            EV.EV.vget(t5, j), EV.EV.vget(t, j),
            Equal.trans(U32, EV.EV.vget(WL.fgv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6), j),
              EV.EV.vget(t6, j), EV.EV.vget(t5, j), er, e6),
            e5)

def WL.w5_pack5_eq(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32,
    +h0: {WL.is_az_u32(x0) == True{} : Bool},
    +h1: {WL.is_az_u32(x1) == True{} : Bool},
    +h2: {WL.is_az_u32(x2) == True{} : Bool},
    +h3: {WL.is_az_u32(x3) == True{} : Bool},
    +h4: {WL.is_az_u32(x4) == True{} : Bool}) ->
  {T.pack5(U32.and(U32.sub(x0, 65), 31), U32.and(U32.sub(x1, 65), 31),
           U32.and(U32.sub(x2, 65), 31), U32.and(U32.sub(x3, 65), 31),
           U32.and(U32.sub(x4, 65), 31))
   == T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65),
              U32.sub(x3, 65), U32.sub(x4, 65)) : U32}:
  %Equal.sym(U32, U32.and(U32.sub(x0, 65), 31), U32.sub(x0, 65), WL.az_sub65_and31(x0, h0)) : {
    T.pack5(_, U32.and(U32.sub(x1, 65), 31), U32.and(U32.sub(x2, 65), 31),
             U32.and(U32.sub(x3, 65), 31), U32.and(U32.sub(x4, 65), 31))
    == T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65),
               U32.sub(x3, 65), U32.sub(x4, 65)) : U32}
  %Equal.sym(U32, U32.and(U32.sub(x1, 65), 31), U32.sub(x1, 65), WL.az_sub65_and31(x1, h1)) : {
    T.pack5(U32.sub(x0, 65), _, U32.and(U32.sub(x2, 65), 31),
             U32.and(U32.sub(x3, 65), 31), U32.and(U32.sub(x4, 65), 31))
    == T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65),
               U32.sub(x3, 65), U32.sub(x4, 65)) : U32}
  %Equal.sym(U32, U32.and(U32.sub(x2, 65), 31), U32.sub(x2, 65), WL.az_sub65_and31(x2, h2)) : {
    T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), _,
             U32.and(U32.sub(x3, 65), 31), U32.and(U32.sub(x4, 65), 31))
    == T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65),
               U32.sub(x3, 65), U32.sub(x4, 65)) : U32}
  %Equal.sym(U32, U32.and(U32.sub(x3, 65), 31), U32.sub(x3, 65), WL.az_sub65_and31(x3, h3)) : {
    T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65),
             _, U32.and(U32.sub(x4, 65), 31))
    == T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65),
               U32.sub(x3, 65), U32.sub(x4, 65)) : U32}
  %Equal.sym(U32, U32.and(U32.sub(x4, 65), 31), U32.sub(x4, 65), WL.az_sub65_and31(x4, h4)) : {
    T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65),
             U32.sub(x3, 65), _)
    == T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65),
               U32.sub(x3, 65), U32.sub(x4, 65)) : U32}
  {==}

def WL.w5_fg_step_unpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, gg) == True{} : Bool},
    +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32,
    +hw: {WL.word5_ok(W5{x0, x1, x2, x3, x4}) == True{} : Bool},
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t)) ->
  {TB.TB.unpack_nat(
     EV.EV.vget(WL.fg_step_v(
       U32.and(U32.sub(x0, 65), 31), U32.and(U32.sub(x1, 65), 31),
       U32.and(U32.sub(x2, 65), 31), U32.and(U32.sub(x3, 65), 31),
       U32.and(U32.sub(x4, 65), 31), c, gg, n, t),
       U32.add(G.off_gpack(c, gg), n)))
   == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4}))
   : +List<Nat>}:
  +h0 = WL.w5_h0(x0, x1, x2, x3, x4, hw)
  +h1 = WL.w5_h1(x0, x1, x2, x3, x4, hw)
  +h2 = WL.w5_h2(x0, x1, x2, x3, x4, hw)
  +h3 = WL.w5_h3(x0, x1, x2, x3, x4, hw)
  +h4 = WL.w5_h4(x0, x1, x2, x3, x4, hw)
  +a0 = U32.and(U32.sub(x0, 65), 31)
  +a1 = U32.and(U32.sub(x1, 65), 31)
  +a2 = U32.and(U32.sub(x2, 65), 31)
  +a3 = U32.and(U32.sub(x3, 65), 31)
  +a4 = U32.and(U32.sub(x4, 65), 31)
  +eg = WL.fg_step_gpack(d, hlt_d, c, gg, hlay, hfit, n, hn, a0, a1, a2, a3, a4, t, hdt)
  +ep = WL.w5_pack5_eq(x0, x1, x2, x3, x4, h0, h1, h2, h3, h4)
  +eunp = WL.word5_unpack_nat(x0, x1, x2, x3, x4, h0, h1, h2, h3, h4)
  Equal.trans(+List<Nat>,
    TB.TB.unpack_nat(EV.EV.vget(WL.fg_step_v(a0, a1, a2, a3, a4, c, gg, n, t), U32.add(G.off_gpack(c, gg), n))),
    TB.TB.unpack_nat(T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65), U32.sub(x3, 65), U32.sub(x4, 65))),
    WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4})),
    Equal.cong(U32, +List<Nat>, u => TB.TB.unpack_nat(u),
      EV.EV.vget(WL.fg_step_v(a0, a1, a2, a3, a4, c, gg, n, t), U32.add(G.off_gpack(c, gg), n)),
      T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65), U32.sub(x3, 65), U32.sub(x4, 65)),
      Equal.trans(U32,
        EV.EV.vget(WL.fg_step_v(a0, a1, a2, a3, a4, c, gg, n, t), U32.add(G.off_gpack(c, gg), n)),
        T.pack5(a0, a1, a2, a3, a4),
        T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65), U32.sub(x3, 65), U32.sub(x4, 65)),
        eg, ep)),
    eunp)

def WL.eq_g_n_of_sub_zero(+n: U32, +g: U32,
    +hng: {Nat.is_le(U32.to_nat(n), U32.to_nat(g)) == True{} : Bool},
    +hsub: {Nat.sub(U32.to_nat(g), U32.to_nat(n)) == 0n : Nat}) ->
  {n == g : U32}:
  +e1 = WL.nat_add_sub(U32.to_nat(n), U32.to_nat(g), hng)
  +e2 : {Nat.add(U32.to_nat(n), 0n) == U32.to_nat(g) : Nat} =
    %hsub : {Nat.add(U32.to_nat(n), _) == U32.to_nat(g) : Nat}
    e1
  TB.TB.u32_to_nat_inj(n, g,
    Equal.trans(Nat, U32.to_nat(n), Nat.add(U32.to_nat(n), 0n), U32.to_nat(g),
      Equal.sym(Nat, Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), NatProof.NatPrf.add_zero(U32.to_nat(n))),
      e2))

def WL.fgv_gpack_lcons(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32,
    +hw: {WL.word5_ok(W5{x0, x1, x2, x3, x4}) == True{} : Bool},
    +rest: WL.Lines, +n: U32,
    +hn: {U32.is_lt(n, gg) == True{} : Bool},
    +eadd: {U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
    +hle2: {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(gg)) == True{} : Bool},
    +t5: EV.EV.Tr, +hd5: EV.EV.TDepth(d, t5),
    +t6: EV.EV.Tr, +hd6: EV.EV.TDepth(d, t6),
    +et6: {t6 == WL.fg_step_v(
      U32.and(U32.sub(x0, 65), 31), U32.and(U32.sub(x1, 65), 31),
      U32.and(U32.sub(x2, 65), 31), U32.and(U32.sub(x3, 65), 31),
      U32.and(U32.sub(x4, 65), 31), c, gg, n, t5) : EV.EV.Tr},
    +g: U32, +hng: {Nat.is_le(U32.to_nat(n), U32.to_nat(g)) == True{} : Bool},
    +hgl: {Nat.is_lt(Nat.sub(U32.to_nat(g), U32.to_nat(n)), 1n+WL.lines_len(rest)) == True{} : Bool},
    +k: Nat, +ek: {Nat.sub(U32.to_nat(g), U32.to_nat(n)) == k : Nat},
    ih: {Nat.is_le(U32.to_nat(U32.add(n, 1)), U32.to_nat(g)) == True{} : Bool} ->
        {Nat.is_lt(Nat.sub(U32.to_nat(g), U32.to_nat(U32.add(n, 1))), WL.lines_len(rest)) == True{} : Bool} ->
        {TB.TB.unpack_nat(EV.EV.vget(WL.fgv(rest, U32.add(n, 1),
           U32.and(U32.sub(x0, 65), 31), U32.and(U32.sub(x1, 65), 31),
           U32.and(U32.sub(x2, 65), 31), U32.and(U32.sub(x3, 65), 31),
           U32.and(U32.sub(x4, 65), 31), c, gg, t6), U32.add(G.off_gpack(c, gg), g)))
         == WL.map_nat(~(z => Nat.sub(z, 65n)),
              WL.word_at(WL.lines_to_words(rest), Nat.sub(U32.to_nat(g), U32.to_nat(U32.add(n, 1)))))
         : +List<Nat>}) ->
  {TB.TB.unpack_nat(EV.EV.vget(WL.fgv(rest, U32.add(n, 1),
     U32.and(U32.sub(x0, 65), 31), U32.and(U32.sub(x1, 65), 31),
     U32.and(U32.sub(x2, 65), 31), U32.and(U32.sub(x3, 65), 31),
     U32.and(U32.sub(x4, 65), 31), c, gg, t6), U32.add(G.off_gpack(c, gg), g)))
   == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(WL.lines_to_words(LCons{W5{x0, x1, x2, x3, x4}, rest}), k)) : +List<Nat>}:
  match k:
    case 0n:
      +a0 = U32.and(U32.sub(x0, 65), 31)
      +a1 = U32.and(U32.sub(x1, 65), 31)
      +a2 = U32.and(U32.sub(x2, 65), 31)
      +a3 = U32.and(U32.sub(x3, 65), 31)
      +a4 = U32.and(U32.sub(x4, 65), 31)
      +eng : {n == g : U32} = WL.eq_g_n_of_sub_zero(n, g, hng, ek)
      +hlt_nn2 : {Nat.is_lt(U32.to_nat(n), U32.to_nat(U32.add(n, 1))) == True{} : Bool} =
        %Equal.sym(Nat, U32.to_nat(U32.add(n, 1)), 1n+U32.to_nat(n), eadd) : {
          Nat.is_lt(U32.to_nat(n), _) == True{} : Bool}
        NatProof.Nat.is_lt_succ_self(U32.to_nat(n))
      +epres : {EV.EV.vget(WL.fgv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6),
                           U32.add(G.off_gpack(c, gg), n))
                == EV.EV.vget(t6, U32.add(G.off_gpack(c, gg), n)) : U32} =
        WL.fgv_preserve_gpack_lt(d, hlt_d, c, gg, hlay, hfit, rest, U32.add(n, 1), a0, a1, a2, a3, a4, t6, hd6, hle2, n, hlt_nn2)
      +eunp0 = WL.w5_fg_step_unpack(d, hlt_d, c, gg, hlay, hfit, n, hn, x0, x1, x2, x3, x4, hw, t5, hd5)
      +eunp : {TB.TB.unpack_nat(EV.EV.vget(t6, U32.add(G.off_gpack(c, gg), n)))
               == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4})) : +List<Nat>} =
        %Equal.sym(EV.EV.Tr, t6, WL.fg_step_v(a0, a1, a2, a3, a4, c, gg, n, t5), et6) : {
          TB.TB.unpack_nat(EV.EV.vget(_, U32.add(G.off_gpack(c, gg), n)))
          == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4})) : +List<Nat>}
        eunp0
      +eboth : {TB.TB.unpack_nat(EV.EV.vget(WL.fgv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6),
                                            U32.add(G.off_gpack(c, gg), n)))
                == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4})) : +List<Nat>} =
        Equal.trans(+List<Nat>,
          TB.TB.unpack_nat(EV.EV.vget(WL.fgv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6),
                                      U32.add(G.off_gpack(c, gg), n))),
          TB.TB.unpack_nat(EV.EV.vget(t6, U32.add(G.off_gpack(c, gg), n))),
          WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4})),
          Equal.cong(U32, +List<Nat>, u => TB.TB.unpack_nat(u),
            EV.EV.vget(WL.fgv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6), U32.add(G.off_gpack(c, gg), n)),
            EV.EV.vget(t6, U32.add(G.off_gpack(c, gg), n)),
            epres),
          eunp)
      %eng : {TB.TB.unpack_nat(EV.EV.vget(WL.fgv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6),
                                          U32.add(G.off_gpack(c, gg), _)))
              == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4})) : +List<Nat>}
      eboth
    case 1n+kp:
      +a0 = U32.and(U32.sub(x0, 65), 31)
      +a1 = U32.and(U32.sub(x1, 65), 31)
      +a2 = U32.and(U32.sub(x2, 65), 31)
      +a3 = U32.and(U32.sub(x3, 65), 31)
      +a4 = U32.and(U32.sub(x4, 65), 31)
      +hgl2 : {Nat.is_lt(kp, WL.lines_len(rest)) == True{} : Bool} =
        %ek : {Nat.is_lt(_, 1n+WL.lines_len(rest)) == True{} : Bool}
        hgl
      +e_gnk : {U32.to_nat(g) == Nat.add(U32.to_nat(U32.add(n, 1)), kp) : Nat} =
        Equal.trans(Nat,
          U32.to_nat(g),
          Nat.add(U32.to_nat(n), 1n+kp),
          Nat.add(U32.to_nat(U32.add(n, 1)), kp),
          Equal.sym(Nat, Nat.add(U32.to_nat(n), 1n+kp), U32.to_nat(g),
            %ek : {Nat.add(U32.to_nat(n), _) == U32.to_nat(g) : Nat}
            WL.nat_add_sub(U32.to_nat(n), U32.to_nat(g), hng)),
          Equal.trans(Nat,
            Nat.add(U32.to_nat(n), 1n+kp),
            Nat.add(1n+U32.to_nat(n), kp),
            Nat.add(U32.to_nat(U32.add(n, 1)), kp),
            NatProof.NatPrf.add_succ(U32.to_nat(n), kp),
            Equal.cong(Nat, Nat, z => Nat.add(z, kp), 1n+U32.to_nat(n), U32.to_nat(U32.add(n, 1)),
              Equal.sym(Nat, U32.to_nat(U32.add(n, 1)), 1n+U32.to_nat(n), eadd))))
      +hng2 : {Nat.is_le(U32.to_nat(U32.add(n, 1)), U32.to_nat(g)) == True{} : Bool} =
        %Equal.sym(Nat, U32.to_nat(g), Nat.add(U32.to_nat(U32.add(n, 1)), kp), e_gnk) : {
          Nat.is_le(U32.to_nat(U32.add(n, 1)), _) == True{} : Bool}
        FT.FT.nat_le_add_l(U32.to_nat(U32.add(n, 1)), kp)
      +hsub2 : {Nat.sub(U32.to_nat(g), U32.to_nat(U32.add(n, 1))) == kp : Nat} =
        Equal.trans(Nat,
          Nat.sub(U32.to_nat(g), U32.to_nat(U32.add(n, 1))),
          Nat.sub(Nat.add(U32.to_nat(U32.add(n, 1)), kp), U32.to_nat(U32.add(n, 1))),
          kp,
          Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(U32.add(n, 1))),
            U32.to_nat(g), Nat.add(U32.to_nat(U32.add(n, 1)), kp), e_gnk),
          WL.nat_add_sub_cancel_l(U32.to_nat(U32.add(n, 1)), kp))
      +hgl_n2 : {Nat.is_lt(Nat.sub(U32.to_nat(g), U32.to_nat(U32.add(n, 1))), WL.lines_len(rest)) == True{} : Bool} =
        %Equal.sym(Nat, Nat.sub(U32.to_nat(g), U32.to_nat(U32.add(n, 1))), kp, hsub2) : {
          Nat.is_lt(_, WL.lines_len(rest)) == True{} : Bool}
        hgl2
      +eih = ih(hng2, hgl_n2)
      %hsub2 : {
        TB.TB.unpack_nat(EV.EV.vget(WL.fgv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6),
                                    U32.add(G.off_gpack(c, gg), g)))
        == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(WL.lines_to_words(rest), _)) : +List<Nat>}
      eih

def WL.fgv_gpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +ls: WL.Lines, +hok: {WL.lines_ok(ls) == True{} : Bool},
    +n: U32, +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t),
    +hle: {Nat.is_le(Nat.add(U32.to_nat(n), WL.lines_len(ls)), U32.to_nat(gg)) == True{} : Bool},
    +g: U32, +hng: {Nat.is_le(U32.to_nat(n), U32.to_nat(g)) == True{} : Bool},
    +hgl: {Nat.is_lt(Nat.sub(U32.to_nat(g), U32.to_nat(n)), WL.lines_len(ls)) == True{} : Bool}) ->
  {TB.TB.unpack_nat(EV.EV.vget(WL.fgv(ls, n, q0, q1, q2, q3, q4, c, gg, t), U32.add(G.off_gpack(c, gg), g)))
   == WL.map_nat(~(z => Nat.sub(z, 65n)),
        WL.word_at(WL.lines_to_words(ls), Nat.sub(U32.to_nat(g), U32.to_nat(n)))) : +List<Nat>}:
  match ls:
    case LEnd{}:
      Empty.absurd(
        {TB.TB.unpack_nat(EV.EV.vget(t, U32.add(G.off_gpack(c, gg), g)))
         == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(Nil{}, Nat.sub(U32.to_nat(g), U32.to_nat(n)))) : +List<Nat>},
        NatProof.Nat.not_lt_zero(Nat.sub(U32.to_nat(g), U32.to_nat(n)), hgl))
    case LLast{+w}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +hn = WL.len1_lt_gg(n, gg, hle)
          +hsub0 : {Nat.sub(U32.to_nat(g), U32.to_nat(n)) == 0n : Nat} =
            NatProof.Nat.eq_zero_of_le_zero(Nat.sub(U32.to_nat(g), U32.to_nat(n)),
              NatProof.Nat.is_le_of_lt_succ(Nat.sub(U32.to_nat(g), U32.to_nat(n)), 0n, hgl))
          +eng : {n == g : U32} = WL.eq_g_n_of_sub_zero(n, g, hng, hsub0)
          +h0 = WL.w5_h0(x0, x1, x2, x3, x4, hok)
          +h1 = WL.w5_h1(x0, x1, x2, x3, x4, hok)
          +h2 = WL.w5_h2(x0, x1, x2, x3, x4, hok)
          +h3 = WL.w5_h3(x0, x1, x2, x3, x4, hok)
          +h4 = WL.w5_h4(x0, x1, x2, x3, x4, hok)
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t1 = WL.fg_step_v(q1, q2, q3, q4, a0, c, gg, n, t)
          +hd1 = WL.fg_step_depth(d, q1, q2, q3, q4, a0, c, gg, n, t, hdt)
          +t2 = WL.fg_step_v(q2, q3, q4, a0, a1, c, gg, n, t1)
          +hd2 = WL.fg_step_depth(d, q2, q3, q4, a0, a1, c, gg, n, t1, hd1)
          +t3 = WL.fg_step_v(q3, q4, a0, a1, a2, c, gg, n, t2)
          +hd3 = WL.fg_step_depth(d, q3, q4, a0, a1, a2, c, gg, n, t2, hd2)
          +t4 = WL.fg_step_v(q4, a0, a1, a2, a3, c, gg, n, t3)
          +hd4 = WL.fg_step_depth(d, q4, a0, a1, a2, a3, c, gg, n, t3, hd3)
          +eunp = WL.w5_fg_step_unpack(d, hlt_d, c, gg, hlay, hfit, n, hn, x0, x1, x2, x3, x4, hok, t4, hd4)
          %eng : {TB.TB.unpack_nat(EV.EV.vget(WL.fg_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t),
                                              U32.add(G.off_gpack(c, gg), _)))
                  == WL.map_nat(~(z => Nat.sub(z, 65n)),
                       WL.word_at(WL.lines_to_words(LLast{W5{x0, x1, x2, x3, x4}}),
                         Nat.sub(U32.to_nat(g), U32.to_nat(n)))) : +List<Nat>}
          %Equal.sym(Nat, Nat.sub(U32.to_nat(g), U32.to_nat(n)), 0n, hsub0) : {
            TB.TB.unpack_nat(EV.EV.vget(WL.fg_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t),
                                        U32.add(G.off_gpack(c, gg), n)))
            == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(WL.lines_to_words(LLast{W5{x0, x1, x2, x3, x4}}), _))
            : +List<Nat>}
          eunp
    case LCons{+w, +rest}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +hw = Logic.Proof.and_true_l(WL.word5_ok(W5{x0, x1, x2, x3, x4}), WL.lines_ok(rest), hok)
          +hr = Logic.Proof.and_true_r(WL.word5_ok(W5{x0, x1, x2, x3, x4}), WL.lines_ok(rest), hok)
          +step = WL.len_succ_u32(c, gg, hlay, n, WL.lines_len(rest), hle)
          +hn = WL.dp_fst({U32.is_lt(n, gg) == True{} : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                          {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(gg)) == True{} : Bool}>,
            step)
          +step2 = WL.dp_snd({U32.is_lt(n, gg) == True{} : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                          {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(gg)) == True{} : Bool}>,
            step)
          +eadd = WL.dp_fst({U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
            {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(gg)) == True{} : Bool},
            step2)
          +hle2 = WL.dp_snd({U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
            {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(gg)) == True{} : Bool},
            step2)
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t5 = WL.fg_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t)
          +hd5 = WL.fg_word5_depth(d, W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t, hdt)
          +t6 = WL.fg_step_v(a0, a1, a2, a3, a4, c, gg, n, t5)
          +hd6 = WL.fg_step_depth(d, a0, a1, a2, a3, a4, c, gg, n, t5, hd5)
          WL.fgv_gpack_lcons(d, hlt_d, c, gg, hlay, hfit, x0, x1, x2, x3, x4, hw, rest, n, hn, eadd, hle2,
            t5, hd5, t6, hd6, {==}, g, hng, hgl, Nat.sub(U32.to_nat(g), U32.to_nat(n)), {==},
            hng2 => hgl_n2 =>
              WL.fgv_gpack(d, hlt_d, c, gg, hlay, hfit, rest, hr, U32.add(n, 1), a0, a1, a2, a3, a4, t6, hd6, hle2, g, hng2, hgl_n2))

def WL.arr_view_td_step2(-R: Type, -a: Array<U32>, +d: Nat, -a2: Array<U32>,
    +e2: {a2 == a : Array<U32>}, +hd2: Arr.Arr.Depth(U32, d, a2),
    +m0: EV.EV.Tr, +em0: {m0 == EV.EV.view(a) : EV.EV.Tr},
    dp: &b1: Array<U32> -> &b2: Array<U32> -> {b1 == a2 : Array<U32>} & {b2 == b1 : Array<U32>},
    k: (@m0: EV.EV.Tr -> {m0 == EV.EV.view(a) : EV.EV.Tr} -> EV.EV.TDepth(d, m0) ->
        @b: Array<U32> -> {b == a : Array<U32>} -> R)) -> R:
  (b1, dpb) = dp
  (b2, pe) = dpb
  (+eb1, +eb2) = pe
  +hdb1 : Arr.Arr.Depth(U32, d, b1) =
    Arr.Arr.depth_transport(U32, d, a2, b1, Equal.sym(Array<U32>, b1, a2, eb1), hd2)
  +evba : {EV.EV.view(b1) == EV.EV.view(a) : EV.EV.Tr} =
    %(Equal.trans(Array<U32>, b1, a2, a, eb1, e2)) :
      {EV.EV.view(b1) == EV.EV.view(_) : EV.EV.Tr}
    {==}
  +evm0 : {EV.EV.view(b1) == m0 : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(b1), EV.EV.view(a), m0, evba,
      Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
  +hdm : EV.EV.TDepth(d, m0) =
    %evm0 : EV.EV.TDepth(d, _)
    EV.EV.tdepth_view(d, b1, hdb1)
  +eb2a : {b2 == a : Array<U32>} =
    Equal.trans(Array<U32>, b2, b1, a, eb2, Equal.trans(Array<U32>, b1, a2, a, eb1, e2))
  k(m0, em0, hdm, b2, eb2a)

def WL.arr_view_td_step1(-R: Type, -a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    dp: &a1: Array<U32> -> &a2: Array<U32> -> {a1 == a : Array<U32>} & {a2 == a1 : Array<U32>},
    k: (@m0: EV.EV.Tr -> {m0 == EV.EV.view(a) : EV.EV.Tr} -> EV.EV.TDepth(d, m0) ->
        @b: Array<U32> -> {b == a : Array<U32>} -> R)) -> R:
  (a1, dpb) = dp
  (a2, pe) = dpb
  (+ea1, +ea2) = pe
  +m0 : EV.EV.Tr = EV.EV.view(a1)
  +em0 : {m0 == EV.EV.view(a) : EV.EV.Tr} =
    %ea1 : {m0 == EV.EV.view(_) : EV.EV.Tr}
    {==}
  +e2 : {a2 == a : Array<U32>} = Equal.trans(Array<U32>, a2, a1, a, ea2, ea1)
  +hd2 : Arr.Arr.Depth(U32, d, a2) =
    Arr.Arr.depth_transport(U32, d, a, a2, Equal.sym(Array<U32>, a2, a, e2), hd)
  WL.arr_view_td_step2(R, a, d, a2, e2, hd2, m0, em0, Arr.Arr.dup(U32, a2), k)

def WL.with_arr_view_td(-R: Type, a: Array<U32>, +d: Nat, +hd: Arr.Arr.Depth(U32, d, a),
    k: (@m0: EV.EV.Tr -> {m0 == EV.EV.view(a) : EV.EV.Tr} -> EV.EV.TDepth(d, m0) ->
        @b: Array<U32> -> {b == a : Array<U32>} -> R)) -> R:
  WL.arr_view_td_step1(R, a, d, hd, Arr.Arr.dup(U32, a), k)

def WL.nat_sub_zero_r(+x: Nat) -> {Nat.sub(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+xp:
      {==}

def WL.fill_g_unpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +gtext: String, +hval: {M.valid_text(gtext) == True{} : Bool},
    +hle: {Nat.is_le(List.length(&2, +List<Nat>, M.words_of_text(gtext)), U32.to_nat(gg)) == True{} : Bool},
    +g: U32, +hg: {Nat.is_lt(U32.to_nat(g), List.length(&2, +List<Nat>, M.words_of_text(gtext))) == True{} : Bool}) ->
  {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, a)), U32.add(G.off_gpack(c, gg), g)))
   == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(gtext), U32.to_nat(g))) : +List<Nat>}:
  +hgo = WL.valid_text_is_go(gtext, hval)
  +hok = WL.parse_lines_ok(gtext, hgo)
  +ewords = WL.words_of_text_eq(gtext, hval)
  +ls = WL.parse_lines(gtext)
  +elen : {List.length(&2, +List<Nat>, M.words_of_text(gtext)) == WL.lines_len(ls) : Nat} =
    Equal.trans(Nat,
      List.length(&2, +List<Nat>, M.words_of_text(gtext)),
      List.length(&2, +List<Nat>, WL.lines_to_words(ls)),
      WL.lines_len(ls),
      Equal.cong(+List<+List<Nat>>, Nat, ws => List.length(&2, +List<Nat>, ws),
        M.words_of_text(gtext), WL.lines_to_words(ls), ewords),
      WL.lines_to_words_len(ls))
  +hle_ls : {Nat.is_le(WL.lines_len(ls), U32.to_nat(gg)) == True{} : Bool} =
    %elen : {Nat.is_le(_, U32.to_nat(gg)) == True{} : Bool}
    hle
  +hg_ls : {Nat.is_lt(U32.to_nat(g), WL.lines_len(ls)) == True{} : Bool} =
    %elen : {Nat.is_lt(U32.to_nat(g), _) == True{} : Bool}
    hg
  WL.with_arr_view_td(
    {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, a)), U32.add(G.off_gpack(c, gg), g)))
     == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(gtext), U32.to_nat(g))) : +List<Nat>},
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      +evb : {EV.EV.view(b) == m0 : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr, EV.EV.view(b), EV.EV.view(a), m0,
          Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b, a, eb),
          Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
      +eview : {EV.EV.view(T.fill_g(gtext, c, gg, b)) == WL.fgv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0) : EV.EV.Tr} =
        WL.fill_g_view(gtext, hval, c, gg, b, m0, evb)
      +esub0 = WL.nat_sub_zero_r(U32.to_nat(g))
      +hg_ls0 : {Nat.is_lt(Nat.sub(U32.to_nat(g), 0n), WL.lines_len(ls)) == True{} : Bool} =
        %Equal.sym(Nat, Nat.sub(U32.to_nat(g), 0n), U32.to_nat(g), esub0) : {
          Nat.is_lt(_, WL.lines_len(ls)) == True{} : Bool}
        hg_ls
      +epack0 = WL.fgv_gpack(d, hlt_d, c, gg, hlay, hfit, ls, hok, 0, 0, 0, 0, 0, 0, m0, hdm,
        hle_ls, g, NatProof.Nat.is_le_zero_l(U32.to_nat(g)), hg_ls0)
      +epack : {TB.TB.unpack_nat(EV.EV.vget(WL.fgv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0),
                                             U32.add(G.off_gpack(c, gg), g)))
                == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(WL.lines_to_words(ls), U32.to_nat(g))) : +List<Nat>} =
        %esub0 : {TB.TB.unpack_nat(EV.EV.vget(WL.fgv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0),
                                              U32.add(G.off_gpack(c, gg), g)))
                  == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(WL.lines_to_words(ls), _)) : +List<Nat>}
        epack0
      +ea_repl : {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, b)),
                                              U32.add(G.off_gpack(c, gg), g)))
                  == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(gtext), U32.to_nat(g))) : +List<Nat>} =
        Equal.trans(+List<Nat>,
          TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, b)), U32.add(G.off_gpack(c, gg), g))),
          TB.TB.unpack_nat(EV.EV.vget(WL.fgv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0), U32.add(G.off_gpack(c, gg), g))),
          WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(gtext), U32.to_nat(g))),
          Equal.cong(EV.EV.Tr, +List<Nat>, tr => TB.TB.unpack_nat(EV.EV.vget(tr, U32.add(G.off_gpack(c, gg), g))),
            EV.EV.view(T.fill_g(gtext, c, gg, b)), WL.fgv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0), eview),
          Equal.trans(+List<Nat>,
            TB.TB.unpack_nat(EV.EV.vget(WL.fgv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0), U32.add(G.off_gpack(c, gg), g))),
            WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(WL.lines_to_words(ls), U32.to_nat(g))),
            WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(gtext), U32.to_nat(g))),
            epack,
            Equal.cong(+List<+List<Nat>>, +List<Nat>,
              ws => WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(ws, U32.to_nat(g))),
              WL.lines_to_words(ls), M.words_of_text(gtext),
              Equal.sym(+List<+List<Nat>>, M.words_of_text(gtext), WL.lines_to_words(ls), ewords))))
      %eb : {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, _)), U32.add(G.off_gpack(c, gg), g)))
             == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(gtext), U32.to_nat(g))) : +List<Nat>}
      ea_repl)

def WL.fill_g_frame(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +gtext: String, +hval: {M.valid_text(gtext) == True{} : Bool},
    +hle: {Nat.is_le(List.length(&2, +List<Nat>, M.words_of_text(gtext)), U32.to_nat(gg)) == True{} : Bool},
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +hj: {WL.outside_g(c, gg, j) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, a)), j) == EV.EV.vget(EV.EV.view(a), j) : U32}:
  +hgo = WL.valid_text_is_go(gtext, hval)
  +ewords = WL.words_of_text_eq(gtext, hval)
  +ls = WL.parse_lines(gtext)
  +elen : {List.length(&2, +List<Nat>, M.words_of_text(gtext)) == WL.lines_len(ls) : Nat} =
    Equal.trans(Nat,
      List.length(&2, +List<Nat>, M.words_of_text(gtext)),
      List.length(&2, +List<Nat>, WL.lines_to_words(ls)),
      WL.lines_len(ls),
      Equal.cong(+List<+List<Nat>>, Nat, ws => List.length(&2, +List<Nat>, ws),
        M.words_of_text(gtext), WL.lines_to_words(ls), ewords),
      WL.lines_to_words_len(ls))
  +hle_ls : {Nat.is_le(WL.lines_len(ls), U32.to_nat(gg)) == True{} : Bool} =
    %elen : {Nat.is_le(_, U32.to_nat(gg)) == True{} : Bool}
    hle
  WL.with_arr_view_td(
    {EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, a)), j) == EV.EV.vget(EV.EV.view(a), j) : U32},
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      +evb : {EV.EV.view(b) == m0 : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr, EV.EV.view(b), EV.EV.view(a), m0,
          Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b, a, eb),
          Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
      +eview = WL.fill_g_view(gtext, hval, c, gg, b, m0, evb)
      +epres = WL.fgv_preserve_outside(d, hlt_d, c, gg, hlay, hfit, ls, 0, 0, 0, 0, 0, 0, m0, hdm,
        hle_ls, j, hzj, hj)
      +eboth : {EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, b)), j) == EV.EV.vget(EV.EV.view(a), j) : U32} =
        Equal.trans(U32,
          EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, b)), j),
          EV.EV.vget(m0, j),
          EV.EV.vget(EV.EV.view(a), j),
          Equal.trans(U32,
            EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, b)), j),
            EV.EV.vget(WL.fgv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0), j),
            EV.EV.vget(m0, j),
            Equal.cong(EV.EV.Tr, U32, tr => EV.EV.vget(tr, j),
              EV.EV.view(T.fill_g(gtext, c, gg, b)), WL.fgv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0), eview),
            epres),
          Equal.cong(EV.EV.Tr, U32, tr => EV.EV.vget(tr, j), m0, EV.EV.view(a), em0))
      %eb : {EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, _)), j) == EV.EV.vget(EV.EV.view(a), j) : U32}
      eboth)

# 3.4: T.fill_c contents and frame.

def WL.set4_use(-R: Array<U32> -> Type, a: Array<U32>,
    +i1: U32, +v1: U32, +i2: U32, +v2: U32,
    +i3: U32, +v3: U32, +i4: U32, +v4: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> ->
       {b == Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), i3, v3), i4, v4) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(EV.EV.vset(EV.EV.vset(EV.EV.vset(m, i1, v1), i2, v2), i3, v3), i4, v4) : EV.EV.Tr} -> R(b)) ->
  R(Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), i3, v3), i4, v4)):
  WL.set2_use(
    x => R(Array.set(U32, Array.set(U32, x, i3, v3), i4, v4)),
    a, i1, v1, i2, v2, m, evm,
    b2 => eb2 => evb2 =>
      WL.set2_use(
        R, b2, i3, v3, i4, v4, EV.EV.vset(EV.EV.vset(m, i1, v1), i2, v2), evb2,
        b4 => eb4 => evb4 =>
          +eb4a : {b4 == Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), i3, v3), i4, v4) : Array<U32>} =
            Equal.trans(Array<U32>,
              b4,
              Array.set(U32, Array.set(U32, b2, i3, v3), i4, v4),
              Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), i3, v3), i4, v4),
              eb4,
              Equal.cong(Array<U32>, Array<U32>, z => Array.set(U32, Array.set(U32, z, i3, v3), i4, v4),
                b2, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), eb2))
          k(b4, eb4a, evb4)))

def WL.set8_use(-R: Array<U32> -> Type, a: Array<U32>,
    +i1: U32, +v1: U32, +i2: U32, +v2: U32,
    +i3: U32, +v3: U32, +i4: U32, +v4: U32,
    +i5: U32, +v5: U32, +i6: U32, +v6: U32,
    +i7: U32, +v7: U32, +i8: U32, +v8: U32,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> ->
       {b == Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32,
              Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), i3, v3), i4, v4),
              i5, v5), i6, v6), i7, v7), i8, v8) : Array<U32>} ->
       {EV.EV.view(b) == EV.EV.vset(EV.EV.vset(EV.EV.vset(EV.EV.vset(
              EV.EV.vset(EV.EV.vset(EV.EV.vset(EV.EV.vset(m, i1, v1), i2, v2), i3, v3), i4, v4),
              i5, v5), i6, v6), i7, v7), i8, v8) : EV.EV.Tr} -> R(b)) ->
  R(Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32,
    Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), i3, v3), i4, v4),
    i5, v5), i6, v6), i7, v7), i8, v8)):
  +m4 = EV.EV.vset(EV.EV.vset(EV.EV.vset(EV.EV.vset(m, i1, v1), i2, v2), i3, v3), i4, v4)
  WL.set4_use(
    x => R(Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, x, i5, v5), i6, v6), i7, v7), i8, v8)),
    a, i1, v1, i2, v2, i3, v3, i4, v4, m, evm,
    b4 => eb4 => evb4 =>
      WL.set4_use(
        R, b4, i5, v5, i6, v6, i7, v7, i8, v8, m4, evb4,
        b8 => eb8 => evb8 =>
          +eb8a : {b8 == Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32,
                     Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), i3, v3), i4, v4),
                     i5, v5), i6, v6), i7, v7), i8, v8) : Array<U32>} =
            Equal.trans(Array<U32>,
              b8,
              Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, b4, i5, v5), i6, v6), i7, v7), i8, v8),
              Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32,
                Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), i3, v3), i4, v4),
                i5, v5), i6, v6), i7, v7), i8, v8),
              eb8,
              Equal.cong(Array<U32>, Array<U32>,
                z => Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, z, i5, v5), i6, v6), i7, v7), i8, v8),
                b4, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, i1, v1), i2, v2), i3, v3), i4, v4), eb4))
          k(b8, eb8a, evb8)))

# Candidate layout order lemmas and region cell ranges.

def WL.off_cmask_le_cat(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(G.off_cat(c, g))) == True{} : Bool}:
  GL.GL.le_next(G.off_cmask(c, g), c, G.off_cat(c, g), GL.GL.off_cmask_nat(c, g, h))

def WL.off_cat_le_cdup(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cat(c, g)), U32.to_nat(G.off_cdup(c, g))) == True{} : Bool}:
  GL.GL.le_next(G.off_cat(c, g), U32.mul(5, c), G.off_cdup(c, g), GL.GL.off_cat_nat(c, g, h))

def WL.off_cdup_le_c2g(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cdup(c, g)), U32.to_nat(G.off_c2g(c, g))) == True{} : Bool}:
  GL.GL.le_next(G.off_cdup(c, g), c, G.off_c2g(c, g), GL.GL.off_cdup_nat(c, g, h))

def WL.off_c2g_le_gmask(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_c2g(c, g)), U32.to_nat(G.off_gmask(c, g))) == True{} : Bool}:
  GL.GL.le_next(G.off_c2g(c, g), c, G.off_gmask(c, g), GL.GL.off_c2g_nat(c, g, h))

def WL.off_c2g_le_gpack(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_c2g(c, g)), U32.to_nat(G.off_gpack(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_c2g(c, g)), U32.to_nat(G.off_gmask(c, g)),
    U32.to_nat(G.off_gpack(c, g)), WL.off_c2g_le_gmask(c, g, h), WL.off_gmask_le_gpack(c, g, h))

def WL.off_c2g_le_cpack(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_c2g(c, g)), U32.to_nat(G.off_cpack(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_c2g(c, g)), U32.to_nat(G.off_gpack(c, g)),
    U32.to_nat(G.off_cpack(c, g)), WL.off_c2g_le_gpack(c, g, h), WL.off_gpack_le_cpack(c, g, h))

def WL.off_c2g_le_tot(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_c2g(c, g)), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_c2g(c, g)), U32.to_nat(G.off_cpack(c, g)),
    U32.to_nat(G.total_size(c, g)), WL.off_c2g_le_cpack(c, g, h), TB.TB.off_cpack_le_tot(c, g, h))

def WL.off_cdup_le_tot(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cdup(c, g)), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_cdup(c, g)), U32.to_nat(G.off_c2g(c, g)),
    U32.to_nat(G.total_size(c, g)), WL.off_cdup_le_c2g(c, g, h), WL.off_c2g_le_tot(c, g, h))

def WL.off_cat_le_tot(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cat(c, g)), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_cat(c, g)), U32.to_nat(G.off_cdup(c, g)),
    U32.to_nat(G.total_size(c, g)), WL.off_cat_le_cdup(c, g, h), WL.off_cdup_le_tot(c, g, h))

def WL.nat_mul5_comm(+x: Nat) -> {Nat.mul(5n, x) == Nat.mul(x, 5n) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+xp:
      +e1 : {Nat.mul(5n, 1n+xp) == Nat.add(Nat.mul(5n, xp), 5n) : Nat} =
        TB.TB.nat_mul_succ_r(5n, xp)
      +e2 : {Nat.add(Nat.mul(5n, xp), 5n) == Nat.add(5n, Nat.mul(5n, xp)) : Nat} =
        NatProof.NatPrf.add_comm(Nat.mul(5n, xp), 5n)
      +e3 : {Nat.add(5n, Nat.mul(5n, xp)) == Nat.mul(1n+xp, 5n) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(5n, z), Nat.mul(5n, xp), Nat.mul(xp, 5n),
          WL.nat_mul5_comm(xp))
      Equal.trans(Nat, Nat.mul(5n, 1n+xp), Nat.add(Nat.mul(5n, xp), 5n), Nat.mul(1n+xp, 5n),
        e1, Equal.trans(Nat, Nat.add(Nat.mul(5n, xp), 5n), Nat.add(5n, Nat.mul(5n, xp)), Nat.mul(1n+xp, 5n), e2, e3))

def WL.nat_mul5_add_lt(+a: Nat, +r: Nat, +b: Nat,
    +hr: {Nat.is_lt(r, 5n) == True{} : Bool},
    +hab: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.mul(5n, a), r), Nat.mul(5n, b)) == True{} : Bool}:
  +hlt : {Nat.is_lt(Nat.add(Nat.mul(a, 5n), r), Nat.mul(b, 5n)) == True{} : Bool} =
    TB.TB.fb_cell_lt_prod(a, b, r, 5n, hab, hr)
  %Equal.sym(Nat, Nat.mul(5n, b), Nat.mul(b, 5n), WL.nat_mul5_comm(b)) : {
    Nat.is_lt(Nat.add(Nat.mul(5n, a), r), _) == True{} : Bool}
  %Equal.sym(Nat, Nat.mul(5n, a), Nat.mul(a, 5n), WL.nat_mul5_comm(a)) : {
    Nat.is_lt(Nat.add(_, r), Nat.mul(b, 5n)) == True{} : Bool}
  hlt

def WL.cat_idx_lt_5c(+c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool},
    +r: U32, +hr: {U32.is_lt(r, 5) == True{} : Bool}) ->
  Arr.Arr.DPair<{U32.to_nat(U32.add(U32.mul(5, n), r)) == Nat.add(U32.to_nat(U32.mul(5, n)), U32.to_nat(r)) : Nat},
                {U32.is_lt(U32.add(U32.mul(5, n), r), U32.mul(5, c)) == True{} : Bool}>:
  +hn_nat = WL.u32_lt_to_nat_lt(n, c, hn)
  +hn28 : {Arr.Arr.u32_zero_from(28n, n) == True{} : Bool} =
    TB.TB.u32_zero_from_of_lt(28n, n, c, hn_nat, hc28)
  +em5n : {U32.to_nat(U32.mul(5, n)) == Nat.mul(5n, U32.to_nat(n)) : Nat} =
    FM.FM.u32_mul_nat(5, n, 3n, 28n, {==}, hn28, {==})
  +em5c : {U32.to_nat(U32.mul(5, c)) == Nat.mul(5n, U32.to_nat(c)) : Nat} =
    FM.FM.u32_mul_nat(5, c, 3n, 28n, {==}, hc28, {==})
  +hr_nat = WL.u32_lt_to_nat_lt(r, 5, hr)
  +hlt_mul : {Nat.is_lt(Nat.add(Nat.mul(5n, U32.to_nat(n)), U32.to_nat(r)), Nat.mul(5n, U32.to_nat(c))) == True{} : Bool} =
    WL.nat_mul5_add_lt(U32.to_nat(n), U32.to_nat(r), U32.to_nat(c), hr_nat, hn_nat)
  +h5n_nat : {Nat.is_lt(U32.to_nat(U32.mul(5, n)), Nat.mul(5n, U32.to_nat(c))) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(U32.mul(5, n)), Nat.mul(5n, U32.to_nat(n)), em5n) : {
      Nat.is_lt(_, Nat.mul(5n, U32.to_nat(c))) == True{} : Bool}
    NatProof.Nat.is_le_lt_trans(Nat.mul(5n, U32.to_nat(n)),
      Nat.add(Nat.mul(5n, U32.to_nat(n)), U32.to_nat(r)),
      Nat.mul(5n, U32.to_nat(c)),
      FT.FT.nat_le_add_l(Nat.mul(5n, U32.to_nat(n)), U32.to_nat(r)),
      hlt_mul)
  +h5n_u32 : {U32.is_lt(U32.mul(5, n), 2147483648) == True{} : Bool} =
    GL.GL.lt_lt_trans(U32.mul(5, n), U32.mul(5, c), 2147483648,
      TB.TB.u32_lt_of_nat(U32.mul(5, n), U32.mul(5, c),
        %Equal.sym(Nat, U32.to_nat(U32.mul(5, c)), Nat.mul(5n, U32.to_nat(c)), em5c) : {
          Nat.is_lt(U32.to_nat(U32.mul(5, n)), _) == True{} : Bool}
        h5n_nat),
      GL.GL.lt_lt_trans(U32.mul(5, c), 1073741824, 2147483648, GL.GL.mul5c_lt(c, gg, hlay), {==}))
  +hr_big : {U32.is_lt(r, 2147483648) == True{} : Bool} =
    GL.GL.lt_lt_trans(r, 5, 2147483648, hr, {==})
  +eadd : {U32.to_nat(U32.add(U32.mul(5, n), r)) == Nat.add(U32.to_nat(U32.mul(5, n)), U32.to_nat(r)) : Nat} =
    FU.FU.u32_add_nat(U32.mul(5, n), r, h5n_u32, hr_big)
  +hlt_nat : {Nat.is_lt(U32.to_nat(U32.add(U32.mul(5, n), r)), U32.to_nat(U32.mul(5, c))) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(U32.add(U32.mul(5, n), r)), Nat.add(U32.to_nat(U32.mul(5, n)), U32.to_nat(r)), eadd) : {
      Nat.is_lt(_, U32.to_nat(U32.mul(5, c))) == True{} : Bool}
    %Equal.sym(Nat, U32.to_nat(U32.mul(5, c)), Nat.mul(5n, U32.to_nat(c)), em5c) : {
      Nat.is_lt(Nat.add(U32.to_nat(U32.mul(5, n)), U32.to_nat(r)), _) == True{} : Bool}
    %Equal.sym(Nat, U32.to_nat(U32.mul(5, n)), Nat.mul(5n, U32.to_nat(n)), em5n) : {
      Nat.is_lt(Nat.add(_, U32.to_nat(r)), Nat.mul(5n, U32.to_nat(c))) == True{} : Bool}
    hlt_mul
  Arr.DPair{eadd, TB.TB.u32_lt_of_nat(U32.add(U32.mul(5, n), r), U32.mul(5, c), hlt_nat)}

def WL.cmask_range(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool}) ->
  WL.CellRange<d, G.off_cmask(c, gg), G.off_cat(c, gg), U32.add(G.off_cmask(c, gg), n)>:
  WL.region_cell_range(d, G.off_cmask(c, gg), c, G.off_cat(c, gg), n, G.total_size(c, gg),
    GL.GL.off_cmask_lt(c, gg, hlay), GL.GL.c_lt(c, gg, hlay),
    GL.GL.off_cmask_nat(c, gg, hlay), WL.off_cat_le_tot(c, gg, hlay), hfit, hn)

def WL.cdup_range(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool}) ->
  WL.CellRange<d, G.off_cdup(c, gg), G.off_c2g(c, gg), U32.add(G.off_cdup(c, gg), n)>:
  WL.region_cell_range(d, G.off_cdup(c, gg), c, G.off_c2g(c, gg), n, G.total_size(c, gg),
    GL.GL.off_cdup_lt(c, gg, hlay), GL.GL.c_lt(c, gg, hlay),
    GL.GL.off_cdup_nat(c, gg, hlay), WL.off_c2g_le_tot(c, gg, hlay), hfit, hn)

def WL.cpack_range(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool}) ->
  WL.CellRange<d, G.off_cpack(c, gg), G.off_gcls(c, gg), U32.add(G.off_cpack(c, gg), n)>:
  WL.region_cell_range(d, G.off_cpack(c, gg), c, G.off_gcls(c, gg), n, G.total_size(c, gg),
    GL.GL.off_cpack_lt(c, gg, hlay), GL.GL.c_lt(c, gg, hlay),
    GL.GL.off_cpack_nat(c, gg, hlay), TB.TB.off_gcls_le_tot(c, gg, hlay), hfit, hn)

def WL.cat_oa_r_eq(+c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool},
    +r: U32, +hr: {U32.is_lt(r, 5) == True{} : Bool}) ->
  Arr.Arr.DPair<{U32.is_lt(U32.add(U32.mul(5, n), r), U32.mul(5, c)) == True{} : Bool},
                {U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, n)), r)
                 == U32.add(G.off_cat(c, gg), U32.add(U32.mul(5, n), r)) : U32}>:
  +p = WL.cat_idx_lt_5c(c, gg, hlay, hc28, n, hn, r, hr)
  +e5nr = WL.dp_fst({U32.to_nat(U32.add(U32.mul(5, n), r)) == Nat.add(U32.to_nat(U32.mul(5, n)), U32.to_nat(r)) : Nat},
    {U32.is_lt(U32.add(U32.mul(5, n), r), U32.mul(5, c)) == True{} : Bool}, p)
  +hlt = WL.dp_snd({U32.to_nat(U32.add(U32.mul(5, n), r)) == Nat.add(U32.to_nat(U32.mul(5, n)), U32.to_nat(r)) : Nat},
    {U32.is_lt(U32.add(U32.mul(5, n), r), U32.mul(5, c)) == True{} : Bool}, p)
  +h0 : {U32.is_lt(U32.mul(5, n), U32.mul(5, c)) == True{} : Bool} =
    %WL.u32_add_zero_r(U32.mul(5, n)) : {U32.is_lt(_, U32.mul(5, c)) == True{} : Bool}
    WL.dp_snd({U32.to_nat(U32.add(U32.mul(5, n), 0)) == Nat.add(U32.to_nat(U32.mul(5, n)), U32.to_nat(0)) : Nat},
      {U32.is_lt(U32.add(U32.mul(5, n), 0), U32.mul(5, c)) == True{} : Bool},
      WL.cat_idx_lt_5c(c, gg, hlay, hc28, n, hn, 0, {==}))
  +hoc = GL.GL.off_cat_lt(c, gg, hlay)
  +h5c = GL.GL.mul5c_lt(c, gg, hlay)
  +eoa = WL.in_region_add(G.off_cat(c, gg), U32.mul(5, c), U32.mul(5, n), hoc, h5c, h0)
  +oa = U32.add(G.off_cat(c, gg), U32.mul(5, n))
  +hoa_nat_lt : {Nat.is_lt(U32.to_nat(oa), U32.to_nat(G.off_cdup(c, gg))) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(G.off_cdup(c, gg)),
      Nat.add(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.mul(5, c))),
      GL.GL.off_cat_nat(c, gg, hlay)) : {
      Nat.is_lt(U32.to_nat(oa), _) == True{} : Bool}
    %Equal.sym(Nat, U32.to_nat(oa), Nat.add(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.mul(5, n))), eoa) : {
      Nat.is_lt(_, Nat.add(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.mul(5, c)))) == True{} : Bool}
    WL.nat_add_lt_l(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.mul(5, n)), U32.to_nat(U32.mul(5, c)),
      WL.u32_lt_to_nat_lt(U32.mul(5, n), U32.mul(5, c), h0))
  +hoa_lt30 : {U32.is_lt(oa, 1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(oa, G.off_cdup(c, gg), 1073741824,
      TB.TB.u32_lt_of_nat(oa, G.off_cdup(c, gg), hoa_nat_lt), GL.GL.off_cdup_lt(c, gg, hlay))
  +hr_lt30 : {U32.is_lt(r, 1073741824) == True{} : Bool} = GL.GL.lt_lt_trans(r, 5, 1073741824, hr, {==})
  +h5nr_lt30 : {U32.is_lt(U32.add(U32.mul(5, n), r), 1073741824) == True{} : Bool} =
    GL.GL.lt_lt_trans(U32.add(U32.mul(5, n), r), U32.mul(5, c), 1073741824, hlt, h5c)
  +elhs : {U32.to_nat(U32.add(oa, r))
           == Nat.add(Nat.add(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.mul(5, n))), U32.to_nat(r)) : Nat} =
    Equal.trans(Nat,
      U32.to_nat(U32.add(oa, r)),
      Nat.add(U32.to_nat(oa), U32.to_nat(r)),
      Nat.add(Nat.add(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.mul(5, n))), U32.to_nat(r)),
      GL.GL.add_nat(oa, r, hoa_lt30, hr_lt30),
      Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(r)),
        U32.to_nat(oa), Nat.add(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.mul(5, n))), eoa))
  +erhs : {U32.to_nat(U32.add(G.off_cat(c, gg), U32.add(U32.mul(5, n), r)))
           == Nat.add(Nat.add(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.mul(5, n))), U32.to_nat(r)) : Nat} =
    Equal.trans(Nat,
      U32.to_nat(U32.add(G.off_cat(c, gg), U32.add(U32.mul(5, n), r))),
      Nat.add(U32.to_nat(G.off_cat(c, gg)), Nat.add(U32.to_nat(U32.mul(5, n)), U32.to_nat(r))),
      Nat.add(Nat.add(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.mul(5, n))), U32.to_nat(r)),
      Equal.trans(Nat,
        U32.to_nat(U32.add(G.off_cat(c, gg), U32.add(U32.mul(5, n), r))),
        Nat.add(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.add(U32.mul(5, n), r))),
        Nat.add(U32.to_nat(G.off_cat(c, gg)), Nat.add(U32.to_nat(U32.mul(5, n)), U32.to_nat(r))),
        GL.GL.add_nat(G.off_cat(c, gg), U32.add(U32.mul(5, n), r), hoc, h5nr_lt30),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(G.off_cat(c, gg)), z),
          U32.to_nat(U32.add(U32.mul(5, n), r)), Nat.add(U32.to_nat(U32.mul(5, n)), U32.to_nat(r)), e5nr)),
      Equal.sym(Nat,
        Nat.add(Nat.add(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.mul(5, n))), U32.to_nat(r)),
        Nat.add(U32.to_nat(G.off_cat(c, gg)), Nat.add(U32.to_nat(U32.mul(5, n)), U32.to_nat(r))),
        NatProof.NatPrf.add_assoc(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.mul(5, n)), U32.to_nat(r))))
  Arr.DPair{hlt,
    TB.TB.u32_to_nat_inj(
      U32.add(oa, r), U32.add(G.off_cat(c, gg), U32.add(U32.mul(5, n), r)),
      Equal.trans(Nat,
        U32.to_nat(U32.add(oa, r)),
        Nat.add(Nat.add(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.mul(5, n))), U32.to_nat(r)),
        U32.to_nat(U32.add(G.off_cat(c, gg), U32.add(U32.mul(5, n), r))),
        elhs,
        Equal.sym(Nat,
          U32.to_nat(U32.add(G.off_cat(c, gg), U32.add(U32.mul(5, n), r))),
          Nat.add(Nat.add(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(U32.mul(5, n))), U32.to_nat(r)),
          erhs)))}

def WL.cat_range(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool},
    +r: U32, +hr: {U32.is_lt(r, 5) == True{} : Bool}) ->
  WL.CellRange<d, G.off_cat(c, gg), G.off_cdup(c, gg),
               U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, n)), r)>:
  +p = WL.cat_oa_r_eq(c, gg, hlay, hc28, n, hn, r, hr)
  +hlt = WL.dp_fst({U32.is_lt(U32.add(U32.mul(5, n), r), U32.mul(5, c)) == True{} : Bool},
    {U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, n)), r)
     == U32.add(G.off_cat(c, gg), U32.add(U32.mul(5, n), r)) : U32}, p)
  +eq = WL.dp_snd({U32.is_lt(U32.add(U32.mul(5, n), r), U32.mul(5, c)) == True{} : Bool},
    {U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, n)), r)
     == U32.add(G.off_cat(c, gg), U32.add(U32.mul(5, n), r)) : U32}, p)
  %Equal.sym(U32,
    U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, n)), r),
    U32.add(G.off_cat(c, gg), U32.add(U32.mul(5, n), r)), eq) :
    WL.CellRange<d, G.off_cat(c, gg), G.off_cdup(c, gg), _>
  WL.region_cell_range(d, G.off_cat(c, gg), U32.mul(5, c), G.off_cdup(c, gg),
    U32.add(U32.mul(5, n), r), G.total_size(c, gg),
    GL.GL.off_cat_lt(c, gg, hlay), GL.GL.mul5c_lt(c, gg, hlay),
    GL.GL.off_cat_nat(c, gg, hlay), WL.off_cdup_le_tot(c, gg, hlay), hfit, hlt)

def WL.cat0_range(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool}) ->
  WL.CellRange<d, G.off_cat(c, gg), G.off_cdup(c, gg),
               U32.add(G.off_cat(c, gg), U32.mul(5, n))>:
  +oa = U32.add(G.off_cat(c, gg), U32.mul(5, n))
  %WL.u32_add_zero_r(oa) : WL.CellRange<d, G.off_cat(c, gg), G.off_cdup(c, gg), _>
  WL.cat_range(d, c, gg, hlay, hfit, hc28, n, hn, 0, {==})

def WL.low_c_range(+d: Nat, +c: U32, +gg: U32,
    +off: U32, +next: U32, +cell: U32,
    +ho: {Nat.is_le(U32.to_nat(G.off_cmask(c, gg)), U32.to_nat(off)) == True{} : Bool},
    +hn: {Nat.is_le(U32.to_nat(next), U32.to_nat(G.off_c2g(c, gg))) == True{} : Bool},
    r: WL.CellRange<d, off, next, cell>) ->
  WL.CellRange<d, G.off_cmask(c, gg), G.off_c2g(c, gg), cell>:
  match r:
    case CellRange{+hlo, +hhi, +hzf}:
      CellRange{
        NatProof.Nat.is_le_trans(U32.to_nat(G.off_cmask(c, gg)), U32.to_nat(off), U32.to_nat(cell), ho, hlo),
        NatProof.Nat.is_lt_le_trans(U32.to_nat(cell), U32.to_nat(next), U32.to_nat(G.off_c2g(c, gg)), hhi, hn),
        hzf}

def WL.low_c_lt_cpack(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +cell: U32, +cp: U32,
    rc: WL.CellRange<d, G.off_cmask(c, gg), G.off_c2g(c, gg), cell>,
    +hcp: {Nat.is_le(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(cp)) == True{} : Bool}) ->
  {U32.is_eq(cell, cp) == False{} : Bool}:
  match rc:
    case CellRange{+hlo, +hhi, +hzf}:
      WL.ne_of_cell_lt_bound(cell, G.off_cpack(c, gg), cp,
        NatProof.Nat.is_lt_le_trans(U32.to_nat(cell), U32.to_nat(G.off_c2g(c, gg)),
          U32.to_nat(G.off_cpack(c, gg)), hhi, WL.off_c2g_le_cpack(c, gg, hlay)),
        hcp)

def WL.outside_c(+c: U32, +gg: U32, +j: U32) -> Bool:
  Bool.or(U32.is_lt(j, G.off_cmask(c, gg)),
    Bool.or(Bool.and(U32.is_ge(j, G.off_c2g(c, gg)), U32.is_lt(j, G.off_cpack(c, gg))),
      U32.is_ge(j, G.off_gcls(c, gg))))

def WL.outside_c_low_b2(+c: U32, +gg: U32, +cell: U32, +j: U32,
    +hhi: {Nat.is_lt(U32.to_nat(cell), U32.to_nat(G.off_c2g(c, gg))) == True{} : Bool},
    andp: {U32.is_ge(j, G.off_c2g(c, gg)) == True{} : Bool}
        & {U32.is_lt(j, G.off_cpack(c, gg)) == True{} : Bool}) ->
  {U32.is_eq(cell, j) == False{} : Bool}:
  (hge, hlt) = andp
  WL.ne_of_cell_lt_bound(cell, G.off_c2g(c, gg), j, hhi,
    WL.u32_ge_to_nat_le(j, G.off_c2g(c, gg), hge))

def WL.outside_c_low_ne_split(b1: Bool, b2: Bool, b3: Bool,
    +c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +cell: U32, +j: U32,
    +hlo: {Nat.is_le(U32.to_nat(G.off_cmask(c, gg)), U32.to_nat(cell)) == True{} : Bool},
    +hhi: {Nat.is_lt(U32.to_nat(cell), U32.to_nat(G.off_c2g(c, gg))) == True{} : Bool},
    eb1: {U32.is_lt(j, G.off_cmask(c, gg)) == b1 : Bool},
    eb2: {Bool.and(U32.is_ge(j, G.off_c2g(c, gg)), U32.is_lt(j, G.off_cpack(c, gg))) == b2 : Bool},
    eb3: {U32.is_ge(j, G.off_gcls(c, gg)) == b3 : Bool},
    hor: {Bool.or(b1, Bool.or(b2, b3)) == True{} : Bool}) ->
  {U32.is_eq(cell, j) == False{} : Bool}:
  match b1:
    case True{}:
      WL.ne_of_bound_le_cell(cell, G.off_cmask(c, gg), j,
        WL.u32_lt_to_nat_lt(j, G.off_cmask(c, gg), eb1), hlo)
    case False{}:
      match b2:
        case True{}:
          WL.outside_c_low_b2(c, gg, cell, j, hhi,
            Logic.Proof.and_split(U32.is_ge(j, G.off_c2g(c, gg)), U32.is_lt(j, G.off_cpack(c, gg)), eb2))
        case False{}:
          match b3:
            case True{}:
              +hc2g_gc = NatProof.Nat.is_le_trans(
                U32.to_nat(G.off_c2g(c, gg)), U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(G.off_gcls(c, gg)),
                WL.off_c2g_le_cpack(c, gg, hlay), WL.off_cpack_le_gcls(c, gg, hlay))
              WL.ne_of_cell_lt_bound(cell, G.off_gcls(c, gg), j,
                NatProof.Nat.is_lt_le_trans(U32.to_nat(cell), U32.to_nat(G.off_c2g(c, gg)),
                  U32.to_nat(G.off_gcls(c, gg)), hhi, hc2g_gc),
                WL.u32_ge_to_nat_le(j, G.off_gcls(c, gg), eb3))
            case False{}:
              Empty.absurd({U32.is_eq(cell, j) == False{} : Bool}, Logic.Proof.false_ne_true(hor))

def WL.outside_c_low_ne(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +cell: U32, +j: U32,
    rc: WL.CellRange<d, G.off_cmask(c, gg), G.off_c2g(c, gg), cell>,
    +hj: {WL.outside_c(c, gg, j) == True{} : Bool}) ->
  {U32.is_eq(cell, j) == False{} : Bool}:
  match rc:
    case CellRange{+hlo, +hhi, +hzf}:
      WL.outside_c_low_ne_split(
        U32.is_lt(j, G.off_cmask(c, gg)),
        Bool.and(U32.is_ge(j, G.off_c2g(c, gg)), U32.is_lt(j, G.off_cpack(c, gg))),
        U32.is_ge(j, G.off_gcls(c, gg)),
        c, gg, hlay, cell, j, hlo, hhi, {==}, {==}, {==}, hj)

def WL.outside_c_cp_b2(+c: U32, +gg: U32, +cp: U32, +j: U32,
    +hlo: {Nat.is_le(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(cp)) == True{} : Bool},
    andp: {U32.is_ge(j, G.off_c2g(c, gg)) == True{} : Bool}
        & {U32.is_lt(j, G.off_cpack(c, gg)) == True{} : Bool}) ->
  {U32.is_eq(cp, j) == False{} : Bool}:
  (hge, hlt) = andp
  WL.ne_of_bound_le_cell(cp, G.off_cpack(c, gg), j,
    WL.u32_lt_to_nat_lt(j, G.off_cpack(c, gg), hlt), hlo)

def WL.outside_c_cp_ne_split(b1: Bool, b2: Bool, b3: Bool,
    +c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +cp: U32, +j: U32,
    +hlo: {Nat.is_le(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(cp)) == True{} : Bool},
    +hhi: {Nat.is_lt(U32.to_nat(cp), U32.to_nat(G.off_gcls(c, gg))) == True{} : Bool},
    eb1: {U32.is_lt(j, G.off_cmask(c, gg)) == b1 : Bool},
    eb2: {Bool.and(U32.is_ge(j, G.off_c2g(c, gg)), U32.is_lt(j, G.off_cpack(c, gg))) == b2 : Bool},
    eb3: {U32.is_ge(j, G.off_gcls(c, gg)) == b3 : Bool},
    hor: {Bool.or(b1, Bool.or(b2, b3)) == True{} : Bool}) ->
  {U32.is_eq(cp, j) == False{} : Bool}:
  match b1:
    case True{}:
      +hcm_c2g = NatProof.Nat.is_le_trans(
        U32.to_nat(G.off_cmask(c, gg)), U32.to_nat(G.off_cat(c, gg)), U32.to_nat(G.off_c2g(c, gg)),
        WL.off_cmask_le_cat(c, gg, hlay),
        NatProof.Nat.is_le_trans(U32.to_nat(G.off_cat(c, gg)), U32.to_nat(G.off_cdup(c, gg)),
          U32.to_nat(G.off_c2g(c, gg)), WL.off_cat_le_cdup(c, gg, hlay), WL.off_cdup_le_c2g(c, gg, hlay)))
      +hcm_cp = NatProof.Nat.is_le_trans(U32.to_nat(G.off_cmask(c, gg)), U32.to_nat(G.off_c2g(c, gg)),
        U32.to_nat(G.off_cpack(c, gg)), hcm_c2g, WL.off_c2g_le_cpack(c, gg, hlay))
      WL.ne_of_bound_le_cell(cp, G.off_cmask(c, gg), j,
        WL.u32_lt_to_nat_lt(j, G.off_cmask(c, gg), eb1),
        NatProof.Nat.is_le_trans(U32.to_nat(G.off_cmask(c, gg)), U32.to_nat(G.off_cpack(c, gg)),
          U32.to_nat(cp), hcm_cp, hlo))
    case False{}:
      match b2:
        case True{}:
          WL.outside_c_cp_b2(c, gg, cp, j, hlo,
            Logic.Proof.and_split(U32.is_ge(j, G.off_c2g(c, gg)), U32.is_lt(j, G.off_cpack(c, gg)), eb2))
        case False{}:
          match b3:
            case True{}:
              WL.ne_of_cell_lt_bound(cp, G.off_gcls(c, gg), j, hhi,
                WL.u32_ge_to_nat_le(j, G.off_gcls(c, gg), eb3))
            case False{}:
              Empty.absurd({U32.is_eq(cp, j) == False{} : Bool}, Logic.Proof.false_ne_true(hor))

def WL.outside_c_cp_ne(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +cp: U32, +j: U32,
    rcp: WL.CellRange<d, G.off_cpack(c, gg), G.off_gcls(c, gg), cp>,
    +hj: {WL.outside_c(c, gg, j) == True{} : Bool}) ->
  {U32.is_eq(cp, j) == False{} : Bool}:
  match rcp:
    case CellRange{+hlo, +hhi, +hzf}:
      WL.outside_c_cp_ne_split(
        U32.is_lt(j, G.off_cmask(c, gg)),
        Bool.and(U32.is_ge(j, G.off_c2g(c, gg)), U32.is_lt(j, G.off_cpack(c, gg))),
        U32.is_ge(j, G.off_gcls(c, gg)),
        c, gg, hlay, cp, j, hlo, hhi, {==}, {==}, {==}, hj)

type WL.AvoidsC<-c: U32, -gg: U32, -n: U32, -j: U32> is Data:
  AvoidsC{
    ne_cp:  {U32.is_eq(U32.add(G.off_cpack(c, gg), n), j) == False{} : Bool},
    ne_cm:  {U32.is_eq(U32.add(G.off_cmask(c, gg), n), j) == False{} : Bool},
    ne_ca0: {U32.is_eq(U32.add(G.off_cat(c, gg), U32.mul(5, n)), j) == False{} : Bool},
    ne_ca1: {U32.is_eq(U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, n)), 1), j) == False{} : Bool},
    ne_ca2: {U32.is_eq(U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, n)), 2), j) == False{} : Bool},
    ne_ca3: {U32.is_eq(U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, n)), 3), j) == False{} : Bool},
    ne_ca4: {U32.is_eq(U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, n)), 4), j) == False{} : Bool},
    ne_cd:  {U32.is_eq(U32.add(G.off_cdup(c, gg), n), j) == False{} : Bool}
  }

def WL.cmask_low(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool}) ->
  WL.CellRange<d, G.off_cmask(c, gg), G.off_c2g(c, gg), U32.add(G.off_cmask(c, gg), n)>:
  +hcat_c2g = NatProof.Nat.is_le_trans(U32.to_nat(G.off_cat(c, gg)),
    U32.to_nat(G.off_cdup(c, gg)), U32.to_nat(G.off_c2g(c, gg)),
    WL.off_cat_le_cdup(c, gg, hlay), WL.off_cdup_le_c2g(c, gg, hlay))
  WL.low_c_range(d, c, gg, G.off_cmask(c, gg), G.off_cat(c, gg), U32.add(G.off_cmask(c, gg), n),
    NatProof.Nat.is_le_refl(U32.to_nat(G.off_cmask(c, gg))), hcat_c2g,
    WL.cmask_range(d, c, gg, hlay, hfit, n, hn))

def WL.cat0_low(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool}) ->
  WL.CellRange<d, G.off_cmask(c, gg), G.off_c2g(c, gg), U32.add(G.off_cat(c, gg), U32.mul(5, n))>:
  WL.low_c_range(d, c, gg, G.off_cat(c, gg), G.off_cdup(c, gg),
    U32.add(G.off_cat(c, gg), U32.mul(5, n)),
    WL.off_cmask_le_cat(c, gg, hlay), WL.off_cdup_le_c2g(c, gg, hlay),
    WL.cat0_range(d, c, gg, hlay, hfit, hc28, n, hn))

def WL.catr_low(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool},
    +r: U32, +hr: {U32.is_lt(r, 5) == True{} : Bool}) ->
  WL.CellRange<d, G.off_cmask(c, gg), G.off_c2g(c, gg),
               U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, n)), r)>:
  WL.low_c_range(d, c, gg, G.off_cat(c, gg), G.off_cdup(c, gg),
    U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, n)), r),
    WL.off_cmask_le_cat(c, gg, hlay), WL.off_cdup_le_c2g(c, gg, hlay),
    WL.cat_range(d, c, gg, hlay, hfit, hc28, n, hn, r, hr))

def WL.cdup_low(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool}) ->
  WL.CellRange<d, G.off_cmask(c, gg), G.off_c2g(c, gg), U32.add(G.off_cdup(c, gg), n)>:
  +hcm_cd = NatProof.Nat.is_le_trans(U32.to_nat(G.off_cmask(c, gg)),
    U32.to_nat(G.off_cat(c, gg)), U32.to_nat(G.off_cdup(c, gg)),
    WL.off_cmask_le_cat(c, gg, hlay), WL.off_cat_le_cdup(c, gg, hlay))
  WL.low_c_range(d, c, gg, G.off_cdup(c, gg), G.off_c2g(c, gg), U32.add(G.off_cdup(c, gg), n),
    hcm_cd, NatProof.Nat.is_le_refl(U32.to_nat(G.off_c2g(c, gg))),
    WL.cdup_range(d, c, gg, hlay, hfit, n, hn))

def WL.outside_c_avoids(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool},
    +j: U32, +hj: {WL.outside_c(c, gg, j) == True{} : Bool}) ->
  WL.AvoidsC<c, gg, n, j>:
  +oa = U32.add(G.off_cat(c, gg), U32.mul(5, n))
  AvoidsC{
    WL.outside_c_cp_ne(d, c, gg, hlay, U32.add(G.off_cpack(c, gg), n), j, WL.cpack_range(d, c, gg, hlay, hfit, n, hn), hj),
    WL.outside_c_low_ne(d, c, gg, hlay, U32.add(G.off_cmask(c, gg), n), j, WL.cmask_low(d, c, gg, hlay, hfit, n, hn), hj),
    WL.outside_c_low_ne(d, c, gg, hlay, oa, j, WL.cat0_low(d, c, gg, hlay, hfit, hc28, n, hn), hj),
    WL.outside_c_low_ne(d, c, gg, hlay, U32.add(oa, 1), j, WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 1, {==}), hj),
    WL.outside_c_low_ne(d, c, gg, hlay, U32.add(oa, 2), j, WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 2, {==}), hj),
    WL.outside_c_low_ne(d, c, gg, hlay, U32.add(oa, 3), j, WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 3, {==}), hj),
    WL.outside_c_low_ne(d, c, gg, hlay, U32.add(oa, 4), j, WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 4, {==}), hj),
    WL.outside_c_low_ne(d, c, gg, hlay, U32.add(G.off_cdup(c, gg), n), j, WL.cdup_low(d, c, gg, hlay, hfit, n, hn), hj)}

def WL.before_cpack_avoids(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool},
    +i: U32, +hi_lt_n: {Nat.is_lt(U32.to_nat(i), U32.to_nat(n)) == True{} : Bool}) ->
  Arr.Arr.DPair<{Arr.Arr.u32_zero_from(d, U32.add(G.off_cpack(c, gg), i)) == True{} : Bool},
                WL.AvoidsC<c, gg, n, U32.add(G.off_cpack(c, gg), i)>>:
  +hi_nat : {Nat.is_lt(U32.to_nat(i), U32.to_nat(c)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(i), U32.to_nat(n), U32.to_nat(c),
      hi_lt_n, NatProof.Nat.is_le_of_lt(U32.to_nat(n), U32.to_nat(c), WL.u32_lt_to_nat_lt(n, c, hn)))
  +hi = TB.TB.u32_lt_of_nat(i, c, hi_nat)
  +j = U32.add(G.off_cpack(c, gg), i)
  +rp_i = WL.cpack_range(d, c, gg, hlay, hfit, i, hi)
  +hzj = WL.cr_zf(d, G.off_cpack(c, gg), G.off_gcls(c, gg), j, rp_i)
  +hlo_j = WL.cr_lo(d, G.off_cpack(c, gg), G.off_gcls(c, gg), j, rp_i)
  +ej = WL.in_region_add(G.off_cpack(c, gg), c, i, GL.GL.off_cpack_lt(c, gg, hlay), GL.GL.c_lt(c, gg, hlay), hi)
  +en = WL.in_region_add(G.off_cpack(c, gg), c, n, GL.GL.off_cpack_lt(c, gg, hlay), GL.GL.c_lt(c, gg, hlay), hn)
  +hlt_sum = WL.nat_add_lt_l(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(i), U32.to_nat(n), hi_lt_n)
  +hlt_jn : {Nat.is_lt(U32.to_nat(j), U32.to_nat(U32.add(G.off_cpack(c, gg), n))) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(U32.add(G.off_cpack(c, gg), n)),
      Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(n)), en) : {Nat.is_lt(U32.to_nat(j), _) == True{} : Bool}
    %Equal.sym(Nat, U32.to_nat(j), Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(i)), ej) : {
      Nat.is_lt(_, Nat.add(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(n))) == True{} : Bool}
    hlt_sum
  +oa = U32.add(G.off_cat(c, gg), U32.mul(5, n))
  Arr.DPair{hzj,
    AvoidsC{
      GL.GL.ne_idx_sym(U32.add(G.off_cpack(c, gg), n), j, hlt_jn),
      WL.low_c_lt_cpack(d, c, gg, hlay, U32.add(G.off_cmask(c, gg), n), j, WL.cmask_low(d, c, gg, hlay, hfit, n, hn), hlo_j),
      WL.low_c_lt_cpack(d, c, gg, hlay, oa, j, WL.cat0_low(d, c, gg, hlay, hfit, hc28, n, hn), hlo_j),
      WL.low_c_lt_cpack(d, c, gg, hlay, U32.add(oa, 1), j, WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 1, {==}), hlo_j),
      WL.low_c_lt_cpack(d, c, gg, hlay, U32.add(oa, 2), j, WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 2, {==}), hlo_j),
      WL.low_c_lt_cpack(d, c, gg, hlay, U32.add(oa, 3), j, WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 3, {==}), hlo_j),
      WL.low_c_lt_cpack(d, c, gg, hlay, U32.add(oa, 4), j, WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 4, {==}), hlo_j),
      WL.low_c_lt_cpack(d, c, gg, hlay, U32.add(G.off_cdup(c, gg), n), j, WL.cdup_low(d, c, gg, hlay, hfit, n, hn), hlo_j)}}

# View model for fill_c.

def WL.fc_step_v(+d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32,
    +c: U32, +gg: U32, +n: U32, +t: EV.EV.Tr) -> EV.EV.Tr:
  +b0 = T.lbit(d0)
  +b1 = T.lbit(d1)
  +b2 = T.lbit(d2)
  +b3 = T.lbit(d3)
  +b4 = T.lbit(d4)
  +oa = U32.add(G.off_cat(c, gg), U32.mul(5, n))
  +t1 = EV.EV.vset(t, U32.add(G.off_cpack(c, gg), n), T.pack5(d0, d1, d2, d3, d4))
  +t2 = EV.EV.vset(t1, U32.add(G.off_cmask(c, gg), n), T.lmask5(d0, d1, d2, d3, d4))
  +t3 = EV.EV.vset(t2, oa, b0)
  +t4 = EV.EV.vset(t3, U32.add(oa, 1), b1)
  +t5 = EV.EV.vset(t4, U32.add(oa, 2), b2)
  +t6 = EV.EV.vset(t5, U32.add(oa, 3), b3)
  +t7 = EV.EV.vset(t6, U32.add(oa, 4), b4)
  EV.EV.vset(t7, U32.add(G.off_cdup(c, gg), n), T.ldup5(d0, d1, d2, d3, d4))

def WL.fc_word5_v(+w: WL.Word5, +n: U32, +q0: U32, +q1: U32, +q2: U32,
    +q3: U32, +q4: U32, +c: U32, +gg: U32, +t: EV.EV.Tr) -> EV.EV.Tr:
  match w:
    case W5{+x0, +x1, +x2, +x3, +x4}:
      +a0 = U32.and(U32.sub(x0, 65), 31)
      +a1 = U32.and(U32.sub(x1, 65), 31)
      +a2 = U32.and(U32.sub(x2, 65), 31)
      +a3 = U32.and(U32.sub(x3, 65), 31)
      +a4 = U32.and(U32.sub(x4, 65), 31)
      +t1 = WL.fc_step_v(q1, q2, q3, q4, a0, c, gg, n, t)
      +t2 = WL.fc_step_v(q2, q3, q4, a0, a1, c, gg, n, t1)
      +t3 = WL.fc_step_v(q3, q4, a0, a1, a2, c, gg, n, t2)
      +t4 = WL.fc_step_v(q4, a0, a1, a2, a3, c, gg, n, t3)
      WL.fc_step_v(a0, a1, a2, a3, a4, c, gg, n, t4)

def WL.fcv(+ls: WL.Lines, +n: U32, +q0: U32, +q1: U32, +q2: U32,
    +q3: U32, +q4: U32, +c: U32, +gg: U32, +t: EV.EV.Tr) -> EV.EV.Tr:
  match ls:
    case LEnd{}:
      t
    case LLast{w}:
      WL.fc_word5_v(w, n, q0, q1, q2, q3, q4, c, gg, t)
    case LCons{w, rest}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t5 = WL.fc_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t)
          +t6 = WL.fc_step_v(a0, a1, a2, a3, a4, c, gg, n, t5)
          WL.fcv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6)

def WL.fc_step_depth(+d: Nat, +d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32,
    +c: U32, +gg: U32, +n: U32, +t: EV.EV.Tr, +hd: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, WL.fc_step_v(d0, d1, d2, d3, d4, c, gg, n, t)):
  +b0 = T.lbit(d0)
  +b1 = T.lbit(d1)
  +b2 = T.lbit(d2)
  +b3 = T.lbit(d3)
  +b4 = T.lbit(d4)
  +oa = U32.add(G.off_cat(c, gg), U32.mul(5, n))
  +t1 = EV.EV.vset(t, U32.add(G.off_cpack(c, gg), n), T.pack5(d0, d1, d2, d3, d4))
  +hd1 = EV.EV.tdepth_vset(d, t, U32.add(G.off_cpack(c, gg), n), T.pack5(d0, d1, d2, d3, d4), hd)
  +t2 = EV.EV.vset(t1, U32.add(G.off_cmask(c, gg), n), T.lmask5(d0, d1, d2, d3, d4))
  +hd2 = EV.EV.tdepth_vset(d, t1, U32.add(G.off_cmask(c, gg), n), T.lmask5(d0, d1, d2, d3, d4), hd1)
  +t3 = EV.EV.vset(t2, oa, b0)
  +hd3 = EV.EV.tdepth_vset(d, t2, oa, b0, hd2)
  +t4 = EV.EV.vset(t3, U32.add(oa, 1), b1)
  +hd4 = EV.EV.tdepth_vset(d, t3, U32.add(oa, 1), b1, hd3)
  +t5 = EV.EV.vset(t4, U32.add(oa, 2), b2)
  +hd5 = EV.EV.tdepth_vset(d, t4, U32.add(oa, 2), b2, hd4)
  +t6 = EV.EV.vset(t5, U32.add(oa, 3), b3)
  +hd6 = EV.EV.tdepth_vset(d, t5, U32.add(oa, 3), b3, hd5)
  +t7 = EV.EV.vset(t6, U32.add(oa, 4), b4)
  +hd7 = EV.EV.tdepth_vset(d, t6, U32.add(oa, 4), b4, hd6)
  EV.EV.tdepth_vset(d, t7, U32.add(G.off_cdup(c, gg), n), T.ldup5(d0, d1, d2, d3, d4), hd7)

def WL.fc_word5_depth(+d: Nat, +w: WL.Word5, +n: U32, +q0: U32, +q1: U32, +q2: U32,
    +q3: U32, +q4: U32, +c: U32, +gg: U32, +t: EV.EV.Tr, +hd: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, WL.fc_word5_v(w, n, q0, q1, q2, q3, q4, c, gg, t)):
  match w:
    case W5{+x0, +x1, +x2, +x3, +x4}:
      +a0 = U32.and(U32.sub(x0, 65), 31)
      +a1 = U32.and(U32.sub(x1, 65), 31)
      +a2 = U32.and(U32.sub(x2, 65), 31)
      +a3 = U32.and(U32.sub(x3, 65), 31)
      +a4 = U32.and(U32.sub(x4, 65), 31)
      +t1 = WL.fc_step_v(q1, q2, q3, q4, a0, c, gg, n, t)
      +hd1 = WL.fc_step_depth(d, q1, q2, q3, q4, a0, c, gg, n, t, hd)
      +t2 = WL.fc_step_v(q2, q3, q4, a0, a1, c, gg, n, t1)
      +hd2 = WL.fc_step_depth(d, q2, q3, q4, a0, a1, c, gg, n, t1, hd1)
      +t3 = WL.fc_step_v(q3, q4, a0, a1, a2, c, gg, n, t2)
      +hd3 = WL.fc_step_depth(d, q3, q4, a0, a1, a2, c, gg, n, t2, hd2)
      +t4 = WL.fc_step_v(q4, a0, a1, a2, a3, c, gg, n, t3)
      +hd4 = WL.fc_step_depth(d, q4, a0, a1, a2, a3, c, gg, n, t3, hd3)
      WL.fc_step_depth(d, a0, a1, a2, a3, a4, c, gg, n, t4, hd4)

def WL.fcv_depth(+d: Nat, +ls: WL.Lines, +n: U32, +q0: U32, +q1: U32, +q2: U32,
    +q3: U32, +q4: U32, +c: U32, +gg: U32, +t: EV.EV.Tr, +hd: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, WL.fcv(ls, n, q0, q1, q2, q3, q4, c, gg, t)):
  match ls:
    case LEnd{}:
      hd
    case LLast{w}:
      WL.fc_word5_depth(d, w, n, q0, q1, q2, q3, q4, c, gg, t, hd)
    case LCons{w, rest}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t5 = WL.fc_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t)
          +hd5 = WL.fc_word5_depth(d, W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t, hd)
          +t6 = WL.fc_step_v(a0, a1, a2, a3, a4, c, gg, n, t5)
          +hd6 = WL.fc_step_depth(d, a0, a1, a2, a3, a4, c, gg, n, t5, hd5)
          WL.fcv_depth(d, rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6, hd6)

def WL.fc_unfold(+rest: String, +n: U32, +n1: U32, +k1: U32,
    +d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32, +c: U32, +gg: U32,
    a: Array<U32>) -> Array<U32>:
  +p = T.pack5(d0, d1, d2, d3, d4)
  +b0 = T.lbit(d0)
  +b1 = T.lbit(d1)
  +b2 = T.lbit(d2)
  +b3 = T.lbit(d3)
  +b4 = T.lbit(d4)
  +oc = G.off_cpack(c, gg)
  +om = G.off_cmask(c, gg)
  +oa = U32.add(G.off_cat(c, gg), U32.mul(5, n))
  +od = G.off_cdup(c, gg)
  a1 = Array.set(U32, a, U32.add(oc, n), p)
  a2 = Array.set(U32, a1, U32.add(om, n), U32.or(U32.or(b0, b1), U32.or(U32.or(b2, b3), b4)))
  a3 = Array.set(U32, a2, oa, b0)
  a4 = Array.set(U32, a3, U32.add(oa, 1), b1)
  a5 = Array.set(U32, a4, U32.add(oa, 2), b2)
  a6 = Array.set(U32, a5, U32.add(oa, 3), b3)
  a7 = Array.set(U32, a6, U32.add(oa, 4), b4)
  a8 = Array.set(U32, a7, U32.add(od, n), T.ldup5(d0, d1, d2, d3, d4))
  T.fill_c_go(rest, n1, k1, d0, d1, d2, d3, d4, c, gg, a8)

def WL.fc_unfold_use(+rest: String, +n: U32, +n1: U32, +k1: U32,
    +d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +target: EV.EV.Tr,
    cont: @b: Array<U32> ->
          {EV.EV.view(b) == WL.fc_step_v(d0, d1, d2, d3, d4, c, gg, n, m) : EV.EV.Tr} ->
          {EV.EV.view(T.fill_c_go(rest, n1, k1, d0, d1, d2, d3, d4, c, gg, b)) == target : EV.EV.Tr}) ->
  {EV.EV.view(WL.fc_unfold(rest, n, n1, k1, d0, d1, d2, d3, d4, c, gg, a)) == target : EV.EV.Tr}:
  +b0 = T.lbit(d0)
  +b1 = T.lbit(d1)
  +b2 = T.lbit(d2)
  +b3 = T.lbit(d3)
  +b4 = T.lbit(d4)
  +oa = U32.add(G.off_cat(c, gg), U32.mul(5, n))
  WL.set8_use(
    b => {EV.EV.view(T.fill_c_go(rest, n1, k1, d0, d1, d2, d3, d4, c, gg, b)) == target : EV.EV.Tr},
    a,
    U32.add(G.off_cpack(c, gg), n), T.pack5(d0, d1, d2, d3, d4),
    U32.add(G.off_cmask(c, gg), n), T.lmask5(d0, d1, d2, d3, d4),
    oa, b0, U32.add(oa, 1), b1, U32.add(oa, 2), b2, U32.add(oa, 3), b3, U32.add(oa, 4), b4,
    U32.add(G.off_cdup(c, gg), n), T.ldup5(d0, d1, d2, d3, d4),
    m, evm,
    b => eb => evb => cont(b, evb))

def WL.fc_az_step(+x: U32, +rest: String, +n: U32, +k: U32,
    +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +target: EV.EV.Tr,
    +hx: {WL.is_az_u32(x) == True{} : Bool},
    cont: @b: Array<U32> ->
          {EV.EV.view(b) == WL.fc_step_v(q1, q2, q3, q4, U32.and(U32.sub(x, 65), 31), c, gg, n, m) : EV.EV.Tr} ->
          {EV.EV.view(T.fill_c_go(rest, n, U32.add(k, 1), q1, q2, q3, q4, U32.and(U32.sub(x, 65), 31), c, gg, b)) == target : EV.EV.Tr}) ->
  {EV.EV.view(T.fill_c_go(SCon{Chr{x}, rest}, n, k, q0, q1, q2, q3, q4, c, gg, a)) == target : EV.EV.Tr}:
  +isnl = U32.max(A.eq01(x, 10), A.eq01(x, 13))
  +hisnl : {isnl == 0 : U32} = WL.az_isnl_zero(x, hx)
  +ax = U32.and(U32.sub(x, 65), 31)
  +hn1 : {U32.add(n, U32.mul(isnl, A.eq01(k, 5))) == n : U32} =
    Equal.trans(U32,
      U32.add(n, U32.mul(isnl, A.eq01(k, 5))),
      U32.add(n, U32.mul(0, A.eq01(k, 5))),
      n,
      Equal.cong(U32, U32, z => U32.add(n, U32.mul(z, A.eq01(k, 5))), isnl, 0, hisnl),
      Equal.trans(U32, U32.add(n, U32.mul(0, A.eq01(k, 5))), U32.add(n, 0), n,
        Equal.cong(U32, U32, z => U32.add(n, z), U32.mul(0, A.eq01(k, 5)), 0,
          WL.mul_zero_l(A.eq01(k, 5))),
        WL.u32_add_zero_r(n)))
  +hk1 : {A.sel(isnl, 0, U32.add(k, 1)) == U32.add(k, 1) : U32} =
    Equal.trans(U32, A.sel(isnl, 0, U32.add(k, 1)), A.sel(0, 0, U32.add(k, 1)), U32.add(k, 1),
      Equal.cong(U32, U32, z => A.sel(z, 0, U32.add(k, 1)), isnl, 0, hisnl),
      FA.FA.sel_false(0, U32.add(k, 1)))
  +hd0 = Equal.trans(U32, A.sel(isnl, q0, q1), A.sel(0, q0, q1), q1,
    Equal.cong(U32, U32, z => A.sel(z, q0, q1), isnl, 0, hisnl), FA.FA.sel_false(q0, q1))
  +hd1 = Equal.trans(U32, A.sel(isnl, q1, q2), A.sel(0, q1, q2), q2,
    Equal.cong(U32, U32, z => A.sel(z, q1, q2), isnl, 0, hisnl), FA.FA.sel_false(q1, q2))
  +hd2 = Equal.trans(U32, A.sel(isnl, q2, q3), A.sel(0, q2, q3), q3,
    Equal.cong(U32, U32, z => A.sel(z, q2, q3), isnl, 0, hisnl), FA.FA.sel_false(q2, q3))
  +hd3 = Equal.trans(U32, A.sel(isnl, q3, q4), A.sel(0, q3, q4), q4,
    Equal.cong(U32, U32, z => A.sel(z, q3, q4), isnl, 0, hisnl), FA.FA.sel_false(q3, q4))
  +hd4 = Equal.trans(U32, A.sel(isnl, q4, ax), A.sel(0, q4, ax), ax,
    Equal.cong(U32, U32, z => A.sel(z, q4, ax), isnl, 0, hisnl), FA.FA.sel_false(q4, ax))
  %Equal.sym(U32, U32.add(n, U32.mul(isnl, A.eq01(k, 5))), n, hn1) : {
    EV.EV.view(WL.fc_unfold(rest, n, _, A.sel(isnl, 0, U32.add(k, 1)),
      A.sel(isnl, q0, q1), A.sel(isnl, q1, q2), A.sel(isnl, q2, q3),
      A.sel(isnl, q3, q4), A.sel(isnl, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(isnl, 0, U32.add(k, 1)), U32.add(k, 1), hk1) : {
    EV.EV.view(WL.fc_unfold(rest, n, n, _,
      A.sel(isnl, q0, q1), A.sel(isnl, q1, q2), A.sel(isnl, q2, q3),
      A.sel(isnl, q3, q4), A.sel(isnl, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(isnl, q0, q1), q1, hd0) : {
    EV.EV.view(WL.fc_unfold(rest, n, n, U32.add(k, 1),
      _, A.sel(isnl, q1, q2), A.sel(isnl, q2, q3),
      A.sel(isnl, q3, q4), A.sel(isnl, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(isnl, q1, q2), q2, hd1) : {
    EV.EV.view(WL.fc_unfold(rest, n, n, U32.add(k, 1),
      q1, _, A.sel(isnl, q2, q3),
      A.sel(isnl, q3, q4), A.sel(isnl, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(isnl, q2, q3), q3, hd2) : {
    EV.EV.view(WL.fc_unfold(rest, n, n, U32.add(k, 1),
      q1, q2, _, A.sel(isnl, q3, q4), A.sel(isnl, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(isnl, q3, q4), q4, hd3) : {
    EV.EV.view(WL.fc_unfold(rest, n, n, U32.add(k, 1),
      q1, q2, q3, _, A.sel(isnl, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(isnl, q4, ax), ax, hd4) : {
    EV.EV.view(WL.fc_unfold(rest, n, n, U32.add(k, 1),
      q1, q2, q3, q4, _, c, gg, a)) == target : EV.EV.Tr}
  WL.fc_unfold_use(rest, n, n, U32.add(k, 1), q1, q2, q3, q4, ax, c, gg, a, m, evm, target, cont)

def WL.fc_nl_k5_step(+rest: String, +n: U32,
    +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +target: EV.EV.Tr,
    cont: @b: Array<U32> ->
          {EV.EV.view(b) == WL.fc_step_v(q0, q1, q2, q3, q4, c, gg, n, m) : EV.EV.Tr} ->
          {EV.EV.view(T.fill_c_go(rest, U32.add(n, 1), 0, q0, q1, q2, q3, q4, c, gg, b)) == target : EV.EV.Tr}) ->
  {EV.EV.view(T.fill_c_go(SCon{Chr{10}, rest}, n, 5, q0, q1, q2, q3, q4, c, gg, a)) == target : EV.EV.Tr}:
  +ax = U32.and(U32.sub(10, 65), 31)
  +hd0 = FA.FA.sel_true(q0, q1)
  +hd1 = FA.FA.sel_true(q1, q2)
  +hd2 = FA.FA.sel_true(q2, q3)
  +hd3 = FA.FA.sel_true(q3, q4)
  +hd4 = FA.FA.sel_true(q4, ax)
  %Equal.sym(U32, A.sel(1, q0, q1), q0, hd0) : {
    EV.EV.view(WL.fc_unfold(rest, n, U32.add(n, 1), 0,
      _, A.sel(1, q1, q2), A.sel(1, q2, q3),
      A.sel(1, q3, q4), A.sel(1, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(1, q1, q2), q1, hd1) : {
    EV.EV.view(WL.fc_unfold(rest, n, U32.add(n, 1), 0,
      q0, _, A.sel(1, q2, q3),
      A.sel(1, q3, q4), A.sel(1, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(1, q2, q3), q2, hd2) : {
    EV.EV.view(WL.fc_unfold(rest, n, U32.add(n, 1), 0,
      q0, q1, _, A.sel(1, q3, q4), A.sel(1, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(1, q3, q4), q3, hd3) : {
    EV.EV.view(WL.fc_unfold(rest, n, U32.add(n, 1), 0,
      q0, q1, q2, _, A.sel(1, q4, ax), c, gg, a)) == target : EV.EV.Tr}
  %Equal.sym(U32, A.sel(1, q4, ax), q4, hd4) : {
    EV.EV.view(WL.fc_unfold(rest, n, U32.add(n, 1), 0,
      q0, q1, q2, q3, _, c, gg, a)) == target : EV.EV.Tr}
  WL.fc_unfold_use(rest, n, U32.add(n, 1), 0, q0, q1, q2, q3, q4, c, gg, a, m, evm, target, cont)

def WL.fc_word5_view(+w: WL.Word5, +hw: {WL.word5_ok(w) == True{} : Bool},
    +rest: String, +n: U32,
    +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32, +c: U32, +gg: U32,
    a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +target: EV.EV.Tr,
    cont: @b: Array<U32> ->
          {EV.EV.view(b) == WL.fc_word5_v(w, n, q0, q1, q2, q3, q4, c, gg, m) : EV.EV.Tr} ->
          {EV.EV.view(T.fill_c_go(rest, n, 5,
            WL.w5_a0(w), WL.w5_a1(w), WL.w5_a2(w), WL.w5_a3(w), WL.w5_a4(w), c, gg, b))
           == target : EV.EV.Tr}) ->
  {EV.EV.view(T.fill_c_go(WL.word5_str(w, rest), n, 0, q0, q1, q2, q3, q4, c, gg, a))
   == target : EV.EV.Tr}:
  match w:
    case W5{+x0, +x1, +x2, +x3, +x4}:
      +h0 = WL.w5_h0(x0, x1, x2, x3, x4, hw)
      +h1 = WL.w5_h1(x0, x1, x2, x3, x4, hw)
      +h2 = WL.w5_h2(x0, x1, x2, x3, x4, hw)
      +h3 = WL.w5_h3(x0, x1, x2, x3, x4, hw)
      +h4 = WL.w5_h4(x0, x1, x2, x3, x4, hw)
      +a0 = U32.and(U32.sub(x0, 65), 31)
      +a1 = U32.and(U32.sub(x1, 65), 31)
      +a2 = U32.and(U32.sub(x2, 65), 31)
      +a3 = U32.and(U32.sub(x3, 65), 31)
      +a4 = U32.and(U32.sub(x4, 65), 31)
      +t1 = WL.fc_step_v(q1, q2, q3, q4, a0, c, gg, n, m)
      +t2 = WL.fc_step_v(q2, q3, q4, a0, a1, c, gg, n, t1)
      +t3 = WL.fc_step_v(q3, q4, a0, a1, a2, c, gg, n, t2)
      +t4 = WL.fc_step_v(q4, a0, a1, a2, a3, c, gg, n, t3)
      WL.fc_az_step(x0, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, rest}}}},
        n, 0, q0, q1, q2, q3, q4, c, gg, a, m, evm, target, h0,
        b1 => ev1 =>
          WL.fc_az_step(x1, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, rest}}},
            n, 1, q1, q2, q3, q4, a0, c, gg, b1, t1, ev1, target, h1,
            b2 => ev2 =>
              WL.fc_az_step(x2, SCon{Chr{x3}, SCon{Chr{x4}, rest}},
                n, 2, q2, q3, q4, a0, a1, c, gg, b2, t2, ev2, target, h2,
                b3 => ev3 =>
                  WL.fc_az_step(x3, SCon{Chr{x4}, rest},
                    n, 3, q3, q4, a0, a1, a2, c, gg, b3, t3, ev3, target, h3,
                    b4 => ev4 =>
                      WL.fc_az_step(x4, rest,
                        n, 4, q4, a0, a1, a2, a3, c, gg, b4, t4, ev4, target, h4,
                        cont)))))

def WL.fc_lines_view(+ls: WL.Lines, +hok: {WL.lines_ok(ls) == True{} : Bool},
    +n: U32, +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32,
    +c: U32, +gg: U32, a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr}) ->
  {EV.EV.view(T.fill_c_go(WL.lines_to_str(ls), n, 0, q0, q1, q2, q3, q4, c, gg, a))
   == WL.fcv(ls, n, q0, q1, q2, q3, q4, c, gg, m) : EV.EV.Tr}:
  match ls:
    case LEnd{}:
      evm
    case LLast{+w}:
      WL.fc_word5_view(w, hok, SNil{}, n, q0, q1, q2, q3, q4, c, gg, a, m, evm,
        WL.fc_word5_v(w, n, q0, q1, q2, q3, q4, c, gg, m),
        b => evb => evb)
    case LCons{+w, +rest}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +hw = Logic.Proof.and_true_l(WL.word5_ok(W5{x0, x1, x2, x3, x4}), WL.lines_ok(rest), hok)
          +hr = Logic.Proof.and_true_r(WL.word5_ok(W5{x0, x1, x2, x3, x4}), WL.lines_ok(rest), hok)
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t5 = WL.fc_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, m)
          +t6 = WL.fc_step_v(a0, a1, a2, a3, a4, c, gg, n, t5)
          +tgt = WL.fcv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6)
          WL.fc_word5_view(W5{x0, x1, x2, x3, x4}, hw, SCon{Chr{10}, WL.lines_to_str(rest)},
            n, q0, q1, q2, q3, q4, c, gg, a, m, evm, tgt,
            b5 => ev5 =>
              WL.fc_nl_k5_step(WL.lines_to_str(rest), n, a0, a1, a2, a3, a4, c, gg,
                b5, t5, ev5, tgt,
                b6 => ev6 =>
                  WL.fc_lines_view(rest, hr, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg,
                    b6, t6, ev6)))

def WL.fill_c_view(+ctext: String, +hval: {M.valid_text(ctext) == True{} : Bool},
    +c: U32, +gg: U32, a: Array<U32>, +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr}) ->
  {EV.EV.view(T.fill_c(ctext, c, gg, a))
   == WL.fcv(WL.parse_lines(ctext), 0, 0, 0, 0, 0, 0, c, gg, m) : EV.EV.Tr}:
  +hgo = WL.valid_text_is_go(ctext, hval)
  +es = WL.parse_lines_str(ctext, hgo)
  +hok = WL.parse_lines_ok(ctext, hgo)
  %Equal.sym(String, ctext, WL.lines_to_str(WL.parse_lines(ctext)), es) : {
    EV.EV.view(T.fill_c_go(_, 0, 0, 0, 0, 0, 0, 0, c, gg, a))
    == WL.fcv(WL.parse_lines(ctext), 0, 0, 0, 0, 0, 0, c, gg, m) : EV.EV.Tr}
  WL.fc_lines_view(WL.parse_lines(ctext), hok, 0, 0, 0, 0, 0, 0, c, gg, a, m, evm)

def WL.vget_vset_diff_low_of_cpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t),
    +cell: U32, +v: U32, +cp: U32,
    +rc: WL.CellRange<d, G.off_cmask(c, gg), G.off_c2g(c, gg), cell>,
    +rcp: WL.CellRange<d, G.off_cpack(c, gg), G.off_gcls(c, gg), cp>) ->
  {EV.EV.vget(EV.EV.vset(t, cell, v), cp) == EV.EV.vget(t, cp) : U32}:
  +ne = WL.low_c_lt_cpack(d, c, gg, hlay, cell, cp, rc,
    WL.cr_lo(d, G.off_cpack(c, gg), G.off_gcls(c, gg), cp, rcp))
  EV.EV.vget_vset_diff(d, t, cell, cp, v, hdt, hlt_d,
    WL.cr_zf(d, G.off_cmask(c, gg), G.off_c2g(c, gg), cell, rc),
    WL.cr_zf(d, G.off_cpack(c, gg), G.off_gcls(c, gg), cp, rcp), ne)

def WL.fc_step_cpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool},
    +d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t)) ->
  {EV.EV.vget(WL.fc_step_v(d0, d1, d2, d3, d4, c, gg, n, t), U32.add(G.off_cpack(c, gg), n))
   == T.pack5(d0, d1, d2, d3, d4) : U32}:
  +b0 = T.lbit(d0)
  +b1 = T.lbit(d1)
  +b2 = T.lbit(d2)
  +b3 = T.lbit(d3)
  +b4 = T.lbit(d4)
  +vp = T.pack5(d0, d1, d2, d3, d4)
  +vm = T.lmask5(d0, d1, d2, d3, d4)
  +vd = T.ldup5(d0, d1, d2, d3, d4)
  +cp = U32.add(G.off_cpack(c, gg), n)
  +cm = U32.add(G.off_cmask(c, gg), n)
  +oa = U32.add(G.off_cat(c, gg), U32.mul(5, n))
  +cd = U32.add(G.off_cdup(c, gg), n)
  +rcp = WL.cpack_range(d, c, gg, hlay, hfit, n, hn)
  +t1 = EV.EV.vset(t, cp, vp)
  +t2 = EV.EV.vset(t1, cm, vm)
  +t3 = EV.EV.vset(t2, oa, b0)
  +t4 = EV.EV.vset(t3, U32.add(oa, 1), b1)
  +t5 = EV.EV.vset(t4, U32.add(oa, 2), b2)
  +t6 = EV.EV.vset(t5, U32.add(oa, 3), b3)
  +t7 = EV.EV.vset(t6, U32.add(oa, 4), b4)
  +t8 = EV.EV.vset(t7, cd, vd)
  +hd1 = EV.EV.tdepth_vset(d, t, cp, vp, hdt)
  +hd2 = EV.EV.tdepth_vset(d, t1, cm, vm, hd1)
  +hd3 = EV.EV.tdepth_vset(d, t2, oa, b0, hd2)
  +hd4 = EV.EV.tdepth_vset(d, t3, U32.add(oa, 1), b1, hd3)
  +hd5 = EV.EV.tdepth_vset(d, t4, U32.add(oa, 2), b2, hd4)
  +hd6 = EV.EV.tdepth_vset(d, t5, U32.add(oa, 3), b3, hd5)
  +hd7 = EV.EV.tdepth_vset(d, t6, U32.add(oa, 4), b4, hd6)
  +e1 = EV.EV.vget_vset_same(d, t, cp, vp, hdt)
  +e2 = WL.vget_vset_diff_low_of_cpack(d, hlt_d, c, gg, hlay, t1, hd1, cm, vm, cp,
    WL.cmask_low(d, c, gg, hlay, hfit, n, hn), rcp)
  +e3 = WL.vget_vset_diff_low_of_cpack(d, hlt_d, c, gg, hlay, t2, hd2, oa, b0, cp,
    WL.cat0_low(d, c, gg, hlay, hfit, hc28, n, hn), rcp)
  +e4 = WL.vget_vset_diff_low_of_cpack(d, hlt_d, c, gg, hlay, t3, hd3, U32.add(oa, 1), b1, cp,
    WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 1, {==}), rcp)
  +e5 = WL.vget_vset_diff_low_of_cpack(d, hlt_d, c, gg, hlay, t4, hd4, U32.add(oa, 2), b2, cp,
    WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 2, {==}), rcp)
  +e6 = WL.vget_vset_diff_low_of_cpack(d, hlt_d, c, gg, hlay, t5, hd5, U32.add(oa, 3), b3, cp,
    WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 3, {==}), rcp)
  +e7 = WL.vget_vset_diff_low_of_cpack(d, hlt_d, c, gg, hlay, t6, hd6, U32.add(oa, 4), b4, cp,
    WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 4, {==}), rcp)
  +e8 = WL.vget_vset_diff_low_of_cpack(d, hlt_d, c, gg, hlay, t7, hd7, cd, vd, cp,
    WL.cdup_low(d, c, gg, hlay, hfit, n, hn), rcp)
  Equal.trans(U32, EV.EV.vget(t8, cp), EV.EV.vget(t4, cp), vp,
    Equal.trans(U32, EV.EV.vget(t8, cp), EV.EV.vget(t6, cp), EV.EV.vget(t4, cp),
      Equal.trans(U32, EV.EV.vget(t8, cp), EV.EV.vget(t7, cp), EV.EV.vget(t6, cp), e8, e7),
      Equal.trans(U32, EV.EV.vget(t6, cp), EV.EV.vget(t5, cp), EV.EV.vget(t4, cp), e6, e5)),
    Equal.trans(U32, EV.EV.vget(t4, cp), EV.EV.vget(t2, cp), vp,
      Equal.trans(U32, EV.EV.vget(t4, cp), EV.EV.vget(t3, cp), EV.EV.vget(t2, cp), e4, e3),
      Equal.trans(U32, EV.EV.vget(t2, cp), EV.EV.vget(t1, cp), vp, e2, e1)))

def WL.fc_step_preserve(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool},
    +d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t),
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +av: WL.AvoidsC<c, gg, n, j>) ->
  {EV.EV.vget(WL.fc_step_v(d0, d1, d2, d3, d4, c, gg, n, t), j) == EV.EV.vget(t, j) : U32}:
  match av:
    case AvoidsC{+nep, +nem, +ne0, +ne1, +ne2, +ne3, +ne4, +ned}:
      +b0 = T.lbit(d0)
      +b1 = T.lbit(d1)
      +b2 = T.lbit(d2)
      +b3 = T.lbit(d3)
      +b4 = T.lbit(d4)
      +vp = T.pack5(d0, d1, d2, d3, d4)
      +vm = T.lmask5(d0, d1, d2, d3, d4)
      +vd = T.ldup5(d0, d1, d2, d3, d4)
      +cp = U32.add(G.off_cpack(c, gg), n)
      +cm = U32.add(G.off_cmask(c, gg), n)
      +oa = U32.add(G.off_cat(c, gg), U32.mul(5, n))
      +cd = U32.add(G.off_cdup(c, gg), n)
      +t1 = EV.EV.vset(t, cp, vp)
      +t2 = EV.EV.vset(t1, cm, vm)
      +t3 = EV.EV.vset(t2, oa, b0)
      +t4 = EV.EV.vset(t3, U32.add(oa, 1), b1)
      +t5 = EV.EV.vset(t4, U32.add(oa, 2), b2)
      +t6 = EV.EV.vset(t5, U32.add(oa, 3), b3)
      +t7 = EV.EV.vset(t6, U32.add(oa, 4), b4)
      +t8 = EV.EV.vset(t7, cd, vd)
      +hd1 = EV.EV.tdepth_vset(d, t, cp, vp, hdt)
      +hd2 = EV.EV.tdepth_vset(d, t1, cm, vm, hd1)
      +hd3 = EV.EV.tdepth_vset(d, t2, oa, b0, hd2)
      +hd4 = EV.EV.tdepth_vset(d, t3, U32.add(oa, 1), b1, hd3)
      +hd5 = EV.EV.tdepth_vset(d, t4, U32.add(oa, 2), b2, hd4)
      +hd6 = EV.EV.tdepth_vset(d, t5, U32.add(oa, 3), b3, hd5)
      +hd7 = EV.EV.tdepth_vset(d, t6, U32.add(oa, 4), b4, hd6)
      +e1 = EV.EV.vget_vset_diff(d, t, cp, j, vp, hdt, hlt_d,
        WL.cr_zf(d, G.off_cpack(c, gg), G.off_gcls(c, gg), cp, WL.cpack_range(d, c, gg, hlay, hfit, n, hn)), hzj, nep)
      +e2 = EV.EV.vget_vset_diff(d, t1, cm, j, vm, hd1, hlt_d,
        WL.cr_zf(d, G.off_cmask(c, gg), G.off_c2g(c, gg), cm, WL.cmask_low(d, c, gg, hlay, hfit, n, hn)), hzj, nem)
      +e3 = EV.EV.vget_vset_diff(d, t2, oa, j, b0, hd2, hlt_d,
        WL.cr_zf(d, G.off_cmask(c, gg), G.off_c2g(c, gg), oa, WL.cat0_low(d, c, gg, hlay, hfit, hc28, n, hn)), hzj, ne0)
      +e4 = EV.EV.vget_vset_diff(d, t3, U32.add(oa, 1), j, b1, hd3, hlt_d,
        WL.cr_zf(d, G.off_cmask(c, gg), G.off_c2g(c, gg), U32.add(oa, 1), WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 1, {==})), hzj, ne1)
      +e5 = EV.EV.vget_vset_diff(d, t4, U32.add(oa, 2), j, b2, hd4, hlt_d,
        WL.cr_zf(d, G.off_cmask(c, gg), G.off_c2g(c, gg), U32.add(oa, 2), WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 2, {==})), hzj, ne2)
      +e6 = EV.EV.vget_vset_diff(d, t5, U32.add(oa, 3), j, b3, hd5, hlt_d,
        WL.cr_zf(d, G.off_cmask(c, gg), G.off_c2g(c, gg), U32.add(oa, 3), WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 3, {==})), hzj, ne3)
      +e7 = EV.EV.vget_vset_diff(d, t6, U32.add(oa, 4), j, b4, hd6, hlt_d,
        WL.cr_zf(d, G.off_cmask(c, gg), G.off_c2g(c, gg), U32.add(oa, 4), WL.catr_low(d, c, gg, hlay, hfit, hc28, n, hn, 4, {==})), hzj, ne4)
      +e8 = EV.EV.vget_vset_diff(d, t7, cd, j, vd, hd7, hlt_d,
        WL.cr_zf(d, G.off_cmask(c, gg), G.off_c2g(c, gg), cd, WL.cdup_low(d, c, gg, hlay, hfit, n, hn)), hzj, ned)
      Equal.trans(U32, EV.EV.vget(t8, j), EV.EV.vget(t4, j), EV.EV.vget(t, j),
        Equal.trans(U32, EV.EV.vget(t8, j), EV.EV.vget(t6, j), EV.EV.vget(t4, j),
          Equal.trans(U32, EV.EV.vget(t8, j), EV.EV.vget(t7, j), EV.EV.vget(t6, j), e8, e7),
          Equal.trans(U32, EV.EV.vget(t6, j), EV.EV.vget(t5, j), EV.EV.vget(t4, j), e6, e5)),
        Equal.trans(U32, EV.EV.vget(t4, j), EV.EV.vget(t2, j), EV.EV.vget(t, j),
          Equal.trans(U32, EV.EV.vget(t4, j), EV.EV.vget(t3, j), EV.EV.vget(t2, j), e4, e3),
          Equal.trans(U32, EV.EV.vget(t2, j), EV.EV.vget(t1, j), EV.EV.vget(t, j), e2, e1)))

def WL.fc_word5_preserve(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool},
    +w: WL.Word5, +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t),
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +av: WL.AvoidsC<c, gg, n, j>) ->
  {EV.EV.vget(WL.fc_word5_v(w, n, q0, q1, q2, q3, q4, c, gg, t), j) == EV.EV.vget(t, j) : U32}:
  match w:
    case W5{+x0, +x1, +x2, +x3, +x4}:
      +a0 = U32.and(U32.sub(x0, 65), 31)
      +a1 = U32.and(U32.sub(x1, 65), 31)
      +a2 = U32.and(U32.sub(x2, 65), 31)
      +a3 = U32.and(U32.sub(x3, 65), 31)
      +a4 = U32.and(U32.sub(x4, 65), 31)
      +t1 = WL.fc_step_v(q1, q2, q3, q4, a0, c, gg, n, t)
      +hd1 = WL.fc_step_depth(d, q1, q2, q3, q4, a0, c, gg, n, t, hdt)
      +t2 = WL.fc_step_v(q2, q3, q4, a0, a1, c, gg, n, t1)
      +hd2 = WL.fc_step_depth(d, q2, q3, q4, a0, a1, c, gg, n, t1, hd1)
      +t3 = WL.fc_step_v(q3, q4, a0, a1, a2, c, gg, n, t2)
      +hd3 = WL.fc_step_depth(d, q3, q4, a0, a1, a2, c, gg, n, t2, hd2)
      +t4 = WL.fc_step_v(q4, a0, a1, a2, a3, c, gg, n, t3)
      +hd4 = WL.fc_step_depth(d, q4, a0, a1, a2, a3, c, gg, n, t3, hd3)
      +t5 = WL.fc_step_v(a0, a1, a2, a3, a4, c, gg, n, t4)
      +e1 = WL.fc_step_preserve(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, q1, q2, q3, q4, a0, t, hdt, j, hzj, av)
      +e2 = WL.fc_step_preserve(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, q2, q3, q4, a0, a1, t1, hd1, j, hzj, av)
      +e3 = WL.fc_step_preserve(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, q3, q4, a0, a1, a2, t2, hd2, j, hzj, av)
      +e4 = WL.fc_step_preserve(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, q4, a0, a1, a2, a3, t3, hd3, j, hzj, av)
      +e5 = WL.fc_step_preserve(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, a0, a1, a2, a3, a4, t4, hd4, j, hzj, av)
      Equal.trans(U32, EV.EV.vget(t5, j), EV.EV.vget(t3, j), EV.EV.vget(t, j),
        Equal.trans(U32, EV.EV.vget(t5, j), EV.EV.vget(t4, j), EV.EV.vget(t3, j), e5, e4),
        Equal.trans(U32, EV.EV.vget(t3, j), EV.EV.vget(t2, j), EV.EV.vget(t, j), e3,
          Equal.trans(U32, EV.EV.vget(t2, j), EV.EV.vget(t1, j), EV.EV.vget(t, j), e2, e1)))

def WL.len_succ_c(+c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +n: U32, +rest_len: Nat,
    +hle: {Nat.is_le(Nat.add(U32.to_nat(n), 1n+rest_len), U32.to_nat(c)) == True{} : Bool}) ->
  Arr.Arr.DPair<{U32.is_lt(n, c) == True{} : Bool},
  Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), rest_len), U32.to_nat(c)) == True{} : Bool}>>:
  +hn1_le : {Nat.is_le(1n+U32.to_nat(n), U32.to_nat(c)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n+U32.to_nat(n), Nat.add(U32.to_nat(n), 1n+rest_len), U32.to_nat(c),
      NatProof.Nat.is_le_eq_l(Nat.add(U32.to_nat(n), 1n+rest_len),
        Nat.add(U32.to_nat(n), 1n), 1n+U32.to_nat(n),
        WL.nat_add_1_r(U32.to_nat(n)),
        NatProof.Nat.is_le_add_l(1n, 1n+rest_len, U32.to_nat(n), NatProof.Nat.is_le_zero_l(rest_len))),
      hle)
  +hn_u32 = TB.TB.u32_lt_of_nat(n, c,
    NatProof.Nat.is_lt_le_trans(U32.to_nat(n), 1n+U32.to_nat(n), U32.to_nat(c),
      NatProof.Nat.is_lt_succ_self(U32.to_nat(n)), hn1_le))
  +hn_big = GL.GL.lt_lt_trans(n, c, 2147483648, hn_u32,
    GL.GL.lt_lt_trans(c, 1073741824, 2147483648, GL.GL.c_lt(c, gg, hlay), {==}))
  +eadd = Equal.trans(Nat, U32.to_nat(U32.add(n, 1)), Nat.add(U32.to_nat(n), 1n), 1n+U32.to_nat(n),
    FU.FU.u32_add_nat(n, 1, hn_big, {==}), WL.nat_add_1_r(U32.to_nat(n)))
  +eassoc = Equal.trans(Nat,
    Nat.add(U32.to_nat(U32.add(n, 1)), rest_len),
    Nat.add(1n+U32.to_nat(n), rest_len),
    Nat.add(U32.to_nat(n), 1n+rest_len),
    Equal.cong(Nat, Nat, z => Nat.add(z, rest_len), U32.to_nat(U32.add(n, 1)), 1n+U32.to_nat(n), eadd),
    Equal.sym(Nat, Nat.add(U32.to_nat(n), 1n+rest_len), 1n+Nat.add(U32.to_nat(n), rest_len),
      NatProof.NatPrf.add_succ(U32.to_nat(n), rest_len)))
  +hle2 : {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), rest_len), U32.to_nat(c)) == True{} : Bool} =
    %Equal.sym(Nat, Nat.add(U32.to_nat(U32.add(n, 1)), rest_len),
      Nat.add(U32.to_nat(n), 1n+rest_len), eassoc) : {Nat.is_le(_, U32.to_nat(c)) == True{} : Bool}
    hle
  Arr.DPair{hn_u32, Arr.DPair{eadd, hle2}}

def WL.fcv_preserve_outside(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +ls: WL.Lines, +n: U32, +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t),
    +hle: {Nat.is_le(Nat.add(U32.to_nat(n), WL.lines_len(ls)), U32.to_nat(c)) == True{} : Bool},
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +hj: {WL.outside_c(c, gg, j) == True{} : Bool}) ->
  {EV.EV.vget(WL.fcv(ls, n, q0, q1, q2, q3, q4, c, gg, t), j) == EV.EV.vget(t, j) : U32}:
  match ls:
    case LEnd{}:
      {==}
    case LLast{+w}:
      +hn = WL.len1_lt_gg(n, c, hle)
      +av = WL.outside_c_avoids(d, c, gg, hlay, hfit, hc28, n, hn, j, hj)
      WL.fc_word5_preserve(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, w, q0, q1, q2, q3, q4, t, hdt, j, hzj, av)
    case LCons{+w, +rest}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +step = WL.len_succ_c(c, gg, hlay, n, WL.lines_len(rest), hle)
          +hn = WL.dp_fst({U32.is_lt(n, c) == True{} : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                          {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(c)) == True{} : Bool}>,
            step)
          +step2 = WL.dp_snd({U32.is_lt(n, c) == True{} : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                          {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(c)) == True{} : Bool}>,
            step)
          +hle2 = WL.dp_snd({U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
            {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(c)) == True{} : Bool},
            step2)
          +av = WL.outside_c_avoids(d, c, gg, hlay, hfit, hc28, n, hn, j, hj)
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t5 = WL.fc_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t)
          +hd5 = WL.fc_word5_depth(d, W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t, hdt)
          +t6 = WL.fc_step_v(a0, a1, a2, a3, a4, c, gg, n, t5)
          +hd6 = WL.fc_step_depth(d, a0, a1, a2, a3, a4, c, gg, n, t5, hd5)
          +e5 = WL.fc_word5_preserve(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, W5{x0, x1, x2, x3, x4}, q0, q1, q2, q3, q4, t, hdt, j, hzj, av)
          +e6 = WL.fc_step_preserve(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, a0, a1, a2, a3, a4, t5, hd5, j, hzj, av)
          +er = WL.fcv_preserve_outside(d, hlt_d, c, gg, hlay, hfit, hc28, rest, U32.add(n, 1), a0, a1, a2, a3, a4, t6, hd6, hle2, j, hzj, hj)
          Equal.trans(U32,
            EV.EV.vget(WL.fcv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6), j),
            EV.EV.vget(t5, j), EV.EV.vget(t, j),
            Equal.trans(U32,
              EV.EV.vget(WL.fcv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6), j),
              EV.EV.vget(t6, j), EV.EV.vget(t5, j), er, e6),
            e5)

def WL.fcv_preserve_cpack_lt(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +ls: WL.Lines, +n: U32, +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t),
    +hle: {Nat.is_le(Nat.add(U32.to_nat(n), WL.lines_len(ls)), U32.to_nat(c)) == True{} : Bool},
    +i: U32, +hi_lt_n: {Nat.is_lt(U32.to_nat(i), U32.to_nat(n)) == True{} : Bool}) ->
  {EV.EV.vget(WL.fcv(ls, n, q0, q1, q2, q3, q4, c, gg, t), U32.add(G.off_cpack(c, gg), i))
   == EV.EV.vget(t, U32.add(G.off_cpack(c, gg), i)) : U32}:
  match ls:
    case LEnd{}:
      {==}
    case LLast{+w}:
      +j = U32.add(G.off_cpack(c, gg), i)
      +hn = WL.len1_lt_gg(n, c, hle)
      +pair = WL.before_cpack_avoids(d, c, gg, hlay, hfit, hc28, n, hn, i, hi_lt_n)
      +hzj = WL.dp_fst({Arr.Arr.u32_zero_from(d, j) == True{} : Bool}, WL.AvoidsC<c, gg, n, j>, pair)
      +av = WL.dp_snd({Arr.Arr.u32_zero_from(d, j) == True{} : Bool}, WL.AvoidsC<c, gg, n, j>, pair)
      WL.fc_word5_preserve(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, w, q0, q1, q2, q3, q4, t, hdt, j, hzj, av)
    case LCons{+w, +rest}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +j = U32.add(G.off_cpack(c, gg), i)
          +step = WL.len_succ_c(c, gg, hlay, n, WL.lines_len(rest), hle)
          +hn = WL.dp_fst({U32.is_lt(n, c) == True{} : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                          {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(c)) == True{} : Bool}>,
            step)
          +step2 = WL.dp_snd({U32.is_lt(n, c) == True{} : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                          {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(c)) == True{} : Bool}>,
            step)
          +eadd = WL.dp_fst({U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
            {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(c)) == True{} : Bool},
            step2)
          +hle2 = WL.dp_snd({U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
            {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(c)) == True{} : Bool},
            step2)
          +hi_lt_n2 : {Nat.is_lt(U32.to_nat(i), U32.to_nat(U32.add(n, 1))) == True{} : Bool} =
            %Equal.sym(Nat, U32.to_nat(U32.add(n, 1)), 1n+U32.to_nat(n), eadd) : {
              Nat.is_lt(U32.to_nat(i), _) == True{} : Bool}
            WL.nat_lt_succ_r(U32.to_nat(i), U32.to_nat(n), hi_lt_n)
          +pair = WL.before_cpack_avoids(d, c, gg, hlay, hfit, hc28, n, hn, i, hi_lt_n)
          +hzj = WL.dp_fst({Arr.Arr.u32_zero_from(d, j) == True{} : Bool}, WL.AvoidsC<c, gg, n, j>, pair)
          +av = WL.dp_snd({Arr.Arr.u32_zero_from(d, j) == True{} : Bool}, WL.AvoidsC<c, gg, n, j>, pair)
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t5 = WL.fc_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t)
          +hd5 = WL.fc_word5_depth(d, W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t, hdt)
          +t6 = WL.fc_step_v(a0, a1, a2, a3, a4, c, gg, n, t5)
          +hd6 = WL.fc_step_depth(d, a0, a1, a2, a3, a4, c, gg, n, t5, hd5)
          +e5 = WL.fc_word5_preserve(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, W5{x0, x1, x2, x3, x4}, q0, q1, q2, q3, q4, t, hdt, j, hzj, av)
          +e6 = WL.fc_step_preserve(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, a0, a1, a2, a3, a4, t5, hd5, j, hzj, av)
          +er = WL.fcv_preserve_cpack_lt(d, hlt_d, c, gg, hlay, hfit, hc28, rest, U32.add(n, 1), a0, a1, a2, a3, a4, t6, hd6, hle2, i, hi_lt_n2)
          Equal.trans(U32, EV.EV.vget(WL.fcv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6), j),
            EV.EV.vget(t5, j), EV.EV.vget(t, j),
            Equal.trans(U32, EV.EV.vget(WL.fcv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6), j),
              EV.EV.vget(t6, j), EV.EV.vget(t5, j), er, e6),
            e5)

def WL.w5_fc_step_unpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +n: U32, +hn: {U32.is_lt(n, c) == True{} : Bool},
    +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32,
    +hw: {WL.word5_ok(W5{x0, x1, x2, x3, x4}) == True{} : Bool},
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t)) ->
  {TB.TB.unpack_nat(
     EV.EV.vget(WL.fc_step_v(
       U32.and(U32.sub(x0, 65), 31), U32.and(U32.sub(x1, 65), 31),
       U32.and(U32.sub(x2, 65), 31), U32.and(U32.sub(x3, 65), 31),
       U32.and(U32.sub(x4, 65), 31), c, gg, n, t),
       U32.add(G.off_cpack(c, gg), n)))
   == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4}))
   : +List<Nat>}:
  +h0 = WL.w5_h0(x0, x1, x2, x3, x4, hw)
  +h1 = WL.w5_h1(x0, x1, x2, x3, x4, hw)
  +h2 = WL.w5_h2(x0, x1, x2, x3, x4, hw)
  +h3 = WL.w5_h3(x0, x1, x2, x3, x4, hw)
  +h4 = WL.w5_h4(x0, x1, x2, x3, x4, hw)
  +a0 = U32.and(U32.sub(x0, 65), 31)
  +a1 = U32.and(U32.sub(x1, 65), 31)
  +a2 = U32.and(U32.sub(x2, 65), 31)
  +a3 = U32.and(U32.sub(x3, 65), 31)
  +a4 = U32.and(U32.sub(x4, 65), 31)
  +eg = WL.fc_step_cpack(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, a0, a1, a2, a3, a4, t, hdt)
  +ep = WL.w5_pack5_eq(x0, x1, x2, x3, x4, h0, h1, h2, h3, h4)
  +eunp = WL.word5_unpack_nat(x0, x1, x2, x3, x4, h0, h1, h2, h3, h4)
  Equal.trans(+List<Nat>,
    TB.TB.unpack_nat(EV.EV.vget(WL.fc_step_v(a0, a1, a2, a3, a4, c, gg, n, t), U32.add(G.off_cpack(c, gg), n))),
    TB.TB.unpack_nat(T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65), U32.sub(x3, 65), U32.sub(x4, 65))),
    WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4})),
    Equal.cong(U32, +List<Nat>, u => TB.TB.unpack_nat(u),
      EV.EV.vget(WL.fc_step_v(a0, a1, a2, a3, a4, c, gg, n, t), U32.add(G.off_cpack(c, gg), n)),
      T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65), U32.sub(x3, 65), U32.sub(x4, 65)),
      Equal.trans(U32,
        EV.EV.vget(WL.fc_step_v(a0, a1, a2, a3, a4, c, gg, n, t), U32.add(G.off_cpack(c, gg), n)),
        T.pack5(a0, a1, a2, a3, a4),
        T.pack5(U32.sub(x0, 65), U32.sub(x1, 65), U32.sub(x2, 65), U32.sub(x3, 65), U32.sub(x4, 65)),
        eg, ep)),
    eunp)

def WL.fcv_cpack_lcons(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32,
    +hw: {WL.word5_ok(W5{x0, x1, x2, x3, x4}) == True{} : Bool},
    +rest: WL.Lines, +n: U32,
    +hn: {U32.is_lt(n, c) == True{} : Bool},
    +eadd: {U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
    +hle2: {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(c)) == True{} : Bool},
    +t5: EV.EV.Tr, +hd5: EV.EV.TDepth(d, t5),
    +t6: EV.EV.Tr, +hd6: EV.EV.TDepth(d, t6),
    +et6: {t6 == WL.fc_step_v(
      U32.and(U32.sub(x0, 65), 31), U32.and(U32.sub(x1, 65), 31),
      U32.and(U32.sub(x2, 65), 31), U32.and(U32.sub(x3, 65), 31),
      U32.and(U32.sub(x4, 65), 31), c, gg, n, t5) : EV.EV.Tr},
    +i: U32, +hni: {Nat.is_le(U32.to_nat(n), U32.to_nat(i)) == True{} : Bool},
    +hil: {Nat.is_lt(Nat.sub(U32.to_nat(i), U32.to_nat(n)), 1n+WL.lines_len(rest)) == True{} : Bool},
    +k: Nat, +ek: {Nat.sub(U32.to_nat(i), U32.to_nat(n)) == k : Nat},
    ih: {Nat.is_le(U32.to_nat(U32.add(n, 1)), U32.to_nat(i)) == True{} : Bool} ->
        {Nat.is_lt(Nat.sub(U32.to_nat(i), U32.to_nat(U32.add(n, 1))), WL.lines_len(rest)) == True{} : Bool} ->
        {TB.TB.unpack_nat(EV.EV.vget(WL.fcv(rest, U32.add(n, 1),
           U32.and(U32.sub(x0, 65), 31), U32.and(U32.sub(x1, 65), 31),
           U32.and(U32.sub(x2, 65), 31), U32.and(U32.sub(x3, 65), 31),
           U32.and(U32.sub(x4, 65), 31), c, gg, t6), U32.add(G.off_cpack(c, gg), i)))
         == WL.map_nat(~(z => Nat.sub(z, 65n)),
              WL.word_at(WL.lines_to_words(rest), Nat.sub(U32.to_nat(i), U32.to_nat(U32.add(n, 1)))))
         : +List<Nat>}) ->
  {TB.TB.unpack_nat(EV.EV.vget(WL.fcv(rest, U32.add(n, 1),
     U32.and(U32.sub(x0, 65), 31), U32.and(U32.sub(x1, 65), 31),
     U32.and(U32.sub(x2, 65), 31), U32.and(U32.sub(x3, 65), 31),
     U32.and(U32.sub(x4, 65), 31), c, gg, t6), U32.add(G.off_cpack(c, gg), i)))
   == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(WL.lines_to_words(LCons{W5{x0, x1, x2, x3, x4}, rest}), k)) : +List<Nat>}:
  match k:
    case 0n:
      +a0 = U32.and(U32.sub(x0, 65), 31)
      +a1 = U32.and(U32.sub(x1, 65), 31)
      +a2 = U32.and(U32.sub(x2, 65), 31)
      +a3 = U32.and(U32.sub(x3, 65), 31)
      +a4 = U32.and(U32.sub(x4, 65), 31)
      +eni : {n == i : U32} = WL.eq_g_n_of_sub_zero(n, i, hni, ek)
      +hlt_nn2 : {Nat.is_lt(U32.to_nat(n), U32.to_nat(U32.add(n, 1))) == True{} : Bool} =
        %Equal.sym(Nat, U32.to_nat(U32.add(n, 1)), 1n+U32.to_nat(n), eadd) : {
          Nat.is_lt(U32.to_nat(n), _) == True{} : Bool}
        NatProof.Nat.is_lt_succ_self(U32.to_nat(n))
      +epres = WL.fcv_preserve_cpack_lt(d, hlt_d, c, gg, hlay, hfit, hc28, rest, U32.add(n, 1), a0, a1, a2, a3, a4, t6, hd6, hle2, n, hlt_nn2)
      +eunp0 = WL.w5_fc_step_unpack(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, x0, x1, x2, x3, x4, hw, t5, hd5)
      +eunp : {TB.TB.unpack_nat(EV.EV.vget(t6, U32.add(G.off_cpack(c, gg), n)))
               == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4})) : +List<Nat>} =
        %Equal.sym(EV.EV.Tr, t6, WL.fc_step_v(a0, a1, a2, a3, a4, c, gg, n, t5), et6) : {
          TB.TB.unpack_nat(EV.EV.vget(_, U32.add(G.off_cpack(c, gg), n)))
          == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4})) : +List<Nat>}
        eunp0
      +eboth = Equal.trans(+List<Nat>,
        TB.TB.unpack_nat(EV.EV.vget(WL.fcv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6),
                                    U32.add(G.off_cpack(c, gg), n))),
        TB.TB.unpack_nat(EV.EV.vget(t6, U32.add(G.off_cpack(c, gg), n))),
        WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4})),
        Equal.cong(U32, +List<Nat>, u => TB.TB.unpack_nat(u),
          EV.EV.vget(WL.fcv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6), U32.add(G.off_cpack(c, gg), n)),
          EV.EV.vget(t6, U32.add(G.off_cpack(c, gg), n)),
          epres),
        eunp)
      %eni : {TB.TB.unpack_nat(EV.EV.vget(WL.fcv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6),
                                          U32.add(G.off_cpack(c, gg), _)))
              == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word5_to_nat_list(W5{x0, x1, x2, x3, x4})) : +List<Nat>}
      eboth
    case 1n+kp:
      +a0 = U32.and(U32.sub(x0, 65), 31)
      +a1 = U32.and(U32.sub(x1, 65), 31)
      +a2 = U32.and(U32.sub(x2, 65), 31)
      +a3 = U32.and(U32.sub(x3, 65), 31)
      +a4 = U32.and(U32.sub(x4, 65), 31)
      +hil2 : {Nat.is_lt(kp, WL.lines_len(rest)) == True{} : Bool} =
        %ek : {Nat.is_lt(_, 1n+WL.lines_len(rest)) == True{} : Bool}
        hil
      +e_ink : {U32.to_nat(i) == Nat.add(U32.to_nat(U32.add(n, 1)), kp) : Nat} =
        Equal.trans(Nat,
          U32.to_nat(i),
          Nat.add(U32.to_nat(n), 1n+kp),
          Nat.add(U32.to_nat(U32.add(n, 1)), kp),
          Equal.sym(Nat, Nat.add(U32.to_nat(n), 1n+kp), U32.to_nat(i),
            %ek : {Nat.add(U32.to_nat(n), _) == U32.to_nat(i) : Nat}
            WL.nat_add_sub(U32.to_nat(n), U32.to_nat(i), hni)),
          Equal.trans(Nat,
            Nat.add(U32.to_nat(n), 1n+kp),
            Nat.add(1n+U32.to_nat(n), kp),
            Nat.add(U32.to_nat(U32.add(n, 1)), kp),
            NatProof.NatPrf.add_succ(U32.to_nat(n), kp),
            Equal.cong(Nat, Nat, z => Nat.add(z, kp), 1n+U32.to_nat(n), U32.to_nat(U32.add(n, 1)),
              Equal.sym(Nat, U32.to_nat(U32.add(n, 1)), 1n+U32.to_nat(n), eadd))))
      +hni2 : {Nat.is_le(U32.to_nat(U32.add(n, 1)), U32.to_nat(i)) == True{} : Bool} =
        %Equal.sym(Nat, U32.to_nat(i), Nat.add(U32.to_nat(U32.add(n, 1)), kp), e_ink) : {
          Nat.is_le(U32.to_nat(U32.add(n, 1)), _) == True{} : Bool}
        FT.FT.nat_le_add_l(U32.to_nat(U32.add(n, 1)), kp)
      +hsub2 : {Nat.sub(U32.to_nat(i), U32.to_nat(U32.add(n, 1))) == kp : Nat} =
        Equal.trans(Nat,
          Nat.sub(U32.to_nat(i), U32.to_nat(U32.add(n, 1))),
          Nat.sub(Nat.add(U32.to_nat(U32.add(n, 1)), kp), U32.to_nat(U32.add(n, 1))),
          kp,
          Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(U32.add(n, 1))),
            U32.to_nat(i), Nat.add(U32.to_nat(U32.add(n, 1)), kp), e_ink),
          WL.nat_add_sub_cancel_l(U32.to_nat(U32.add(n, 1)), kp))
      +hil_n2 : {Nat.is_lt(Nat.sub(U32.to_nat(i), U32.to_nat(U32.add(n, 1))), WL.lines_len(rest)) == True{} : Bool} =
        %Equal.sym(Nat, Nat.sub(U32.to_nat(i), U32.to_nat(U32.add(n, 1))), kp, hsub2) : {
          Nat.is_lt(_, WL.lines_len(rest)) == True{} : Bool}
        hil2
      +eih = ih(hni2, hil_n2)
      %hsub2 : {
        TB.TB.unpack_nat(EV.EV.vget(WL.fcv(rest, U32.add(n, 1), a0, a1, a2, a3, a4, c, gg, t6),
                                    U32.add(G.off_cpack(c, gg), i)))
        == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(WL.lines_to_words(rest), _)) : +List<Nat>}
      eih

def WL.fcv_cpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    +ls: WL.Lines, +hok: {WL.lines_ok(ls) == True{} : Bool},
    +n: U32, +q0: U32, +q1: U32, +q2: U32, +q3: U32, +q4: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t),
    +hle: {Nat.is_le(Nat.add(U32.to_nat(n), WL.lines_len(ls)), U32.to_nat(c)) == True{} : Bool},
    +i: U32, +hni: {Nat.is_le(U32.to_nat(n), U32.to_nat(i)) == True{} : Bool},
    +hil: {Nat.is_lt(Nat.sub(U32.to_nat(i), U32.to_nat(n)), WL.lines_len(ls)) == True{} : Bool}) ->
  {TB.TB.unpack_nat(EV.EV.vget(WL.fcv(ls, n, q0, q1, q2, q3, q4, c, gg, t), U32.add(G.off_cpack(c, gg), i)))
   == WL.map_nat(~(z => Nat.sub(z, 65n)),
        WL.word_at(WL.lines_to_words(ls), Nat.sub(U32.to_nat(i), U32.to_nat(n)))) : +List<Nat>}:
  match ls:
    case LEnd{}:
      Empty.absurd(
        {TB.TB.unpack_nat(EV.EV.vget(t, U32.add(G.off_cpack(c, gg), i)))
         == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(Nil{}, Nat.sub(U32.to_nat(i), U32.to_nat(n)))) : +List<Nat>},
        NatProof.Nat.not_lt_zero(Nat.sub(U32.to_nat(i), U32.to_nat(n)), hil))
    case LLast{+w}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +hn = WL.len1_lt_gg(n, c, hle)
          +hsub0 : {Nat.sub(U32.to_nat(i), U32.to_nat(n)) == 0n : Nat} =
            NatProof.Nat.eq_zero_of_le_zero(Nat.sub(U32.to_nat(i), U32.to_nat(n)),
              NatProof.Nat.is_le_of_lt_succ(Nat.sub(U32.to_nat(i), U32.to_nat(n)), 0n, hil))
          +eni : {n == i : U32} = WL.eq_g_n_of_sub_zero(n, i, hni, hsub0)
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t1 = WL.fc_step_v(q1, q2, q3, q4, a0, c, gg, n, t)
          +hd1 = WL.fc_step_depth(d, q1, q2, q3, q4, a0, c, gg, n, t, hdt)
          +t2 = WL.fc_step_v(q2, q3, q4, a0, a1, c, gg, n, t1)
          +hd2 = WL.fc_step_depth(d, q2, q3, q4, a0, a1, c, gg, n, t1, hd1)
          +t3 = WL.fc_step_v(q3, q4, a0, a1, a2, c, gg, n, t2)
          +hd3 = WL.fc_step_depth(d, q3, q4, a0, a1, a2, c, gg, n, t2, hd2)
          +t4 = WL.fc_step_v(q4, a0, a1, a2, a3, c, gg, n, t3)
          +hd4 = WL.fc_step_depth(d, q4, a0, a1, a2, a3, c, gg, n, t3, hd3)
          +eunp = WL.w5_fc_step_unpack(d, hlt_d, c, gg, hlay, hfit, hc28, n, hn, x0, x1, x2, x3, x4, hok, t4, hd4)
          %eni : {TB.TB.unpack_nat(EV.EV.vget(WL.fc_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t),
                                              U32.add(G.off_cpack(c, gg), _)))
                  == WL.map_nat(~(z => Nat.sub(z, 65n)),
                       WL.word_at(WL.lines_to_words(LLast{W5{x0, x1, x2, x3, x4}}),
                         Nat.sub(U32.to_nat(i), U32.to_nat(n)))) : +List<Nat>}
          %Equal.sym(Nat, Nat.sub(U32.to_nat(i), U32.to_nat(n)), 0n, hsub0) : {
            TB.TB.unpack_nat(EV.EV.vget(WL.fc_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t),
                                        U32.add(G.off_cpack(c, gg), n)))
            == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(WL.lines_to_words(LLast{W5{x0, x1, x2, x3, x4}}), _))
            : +List<Nat>}
          eunp
    case LCons{+w, +rest}:
      match w:
        case W5{+x0, +x1, +x2, +x3, +x4}:
          +hw = Logic.Proof.and_true_l(WL.word5_ok(W5{x0, x1, x2, x3, x4}), WL.lines_ok(rest), hok)
          +hr = Logic.Proof.and_true_r(WL.word5_ok(W5{x0, x1, x2, x3, x4}), WL.lines_ok(rest), hok)
          +step = WL.len_succ_c(c, gg, hlay, n, WL.lines_len(rest), hle)
          +hn = WL.dp_fst({U32.is_lt(n, c) == True{} : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                          {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(c)) == True{} : Bool}>,
            step)
          +step2 = WL.dp_snd({U32.is_lt(n, c) == True{} : Bool},
            Arr.Arr.DPair<{U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
                          {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(c)) == True{} : Bool}>,
            step)
          +eadd = WL.dp_fst({U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
            {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(c)) == True{} : Bool},
            step2)
          +hle2 = WL.dp_snd({U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat},
            {Nat.is_le(Nat.add(U32.to_nat(U32.add(n, 1)), WL.lines_len(rest)), U32.to_nat(c)) == True{} : Bool},
            step2)
          +a0 = U32.and(U32.sub(x0, 65), 31)
          +a1 = U32.and(U32.sub(x1, 65), 31)
          +a2 = U32.and(U32.sub(x2, 65), 31)
          +a3 = U32.and(U32.sub(x3, 65), 31)
          +a4 = U32.and(U32.sub(x4, 65), 31)
          +t5 = WL.fc_word5_v(W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t)
          +hd5 = WL.fc_word5_depth(d, W5{x0, x1, x2, x3, x4}, n, q0, q1, q2, q3, q4, c, gg, t, hdt)
          +t6 = WL.fc_step_v(a0, a1, a2, a3, a4, c, gg, n, t5)
          +hd6 = WL.fc_step_depth(d, a0, a1, a2, a3, a4, c, gg, n, t5, hd5)
          WL.fcv_cpack_lcons(d, hlt_d, c, gg, hlay, hfit, hc28, x0, x1, x2, x3, x4, hw, rest, n, hn, eadd, hle2,
            t5, hd5, t6, hd6, {==}, i, hni, hil, Nat.sub(U32.to_nat(i), U32.to_nat(n)), {==},
            hni2 => hil_n2 =>
              WL.fcv_cpack(d, hlt_d, c, gg, hlay, hfit, hc28, rest, hr, U32.add(n, 1), a0, a1, a2, a3, a4, t6, hd6, hle2, i, hni2, hil_n2))

def WL.fill_c_unpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +ctext: String, +hval: {M.valid_text(ctext) == True{} : Bool},
    +hle: {Nat.is_le(List.length(&2, +List<Nat>, M.words_of_text(ctext)), U32.to_nat(c)) == True{} : Bool},
    +i: U32, +hi: {Nat.is_lt(U32.to_nat(i), List.length(&2, +List<Nat>, M.words_of_text(ctext))) == True{} : Bool}) ->
  {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, a)), U32.add(G.off_cpack(c, gg), i)))
   == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(ctext), U32.to_nat(i))) : +List<Nat>}:
  +hgo = WL.valid_text_is_go(ctext, hval)
  +hok = WL.parse_lines_ok(ctext, hgo)
  +ewords = WL.words_of_text_eq(ctext, hval)
  +ls = WL.parse_lines(ctext)
  +elen : {List.length(&2, +List<Nat>, M.words_of_text(ctext)) == WL.lines_len(ls) : Nat} =
    Equal.trans(Nat,
      List.length(&2, +List<Nat>, M.words_of_text(ctext)),
      List.length(&2, +List<Nat>, WL.lines_to_words(ls)),
      WL.lines_len(ls),
      Equal.cong(+List<+List<Nat>>, Nat, ws => List.length(&2, +List<Nat>, ws),
        M.words_of_text(ctext), WL.lines_to_words(ls), ewords),
      WL.lines_to_words_len(ls))
  +hle_ls : {Nat.is_le(WL.lines_len(ls), U32.to_nat(c)) == True{} : Bool} =
    %elen : {Nat.is_le(_, U32.to_nat(c)) == True{} : Bool}
    hle
  +hi_ls : {Nat.is_lt(U32.to_nat(i), WL.lines_len(ls)) == True{} : Bool} =
    %elen : {Nat.is_lt(U32.to_nat(i), _) == True{} : Bool}
    hi
  WL.with_arr_view_td(
    {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, a)), U32.add(G.off_cpack(c, gg), i)))
     == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(ctext), U32.to_nat(i))) : +List<Nat>},
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      +evb : {EV.EV.view(b) == m0 : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr, EV.EV.view(b), EV.EV.view(a), m0,
          Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b, a, eb),
          Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
      +eview = WL.fill_c_view(ctext, hval, c, gg, b, m0, evb)
      +esub0 = WL.nat_sub_zero_r(U32.to_nat(i))
      +hi_ls0 : {Nat.is_lt(Nat.sub(U32.to_nat(i), 0n), WL.lines_len(ls)) == True{} : Bool} =
        %Equal.sym(Nat, Nat.sub(U32.to_nat(i), 0n), U32.to_nat(i), esub0) : {
          Nat.is_lt(_, WL.lines_len(ls)) == True{} : Bool}
        hi_ls
      +epack0 = WL.fcv_cpack(d, hlt_d, c, gg, hlay, hfit, hc28, ls, hok, 0, 0, 0, 0, 0, 0, m0, hdm,
        hle_ls, i, NatProof.Nat.is_le_zero_l(U32.to_nat(i)), hi_ls0)
      +epack : {TB.TB.unpack_nat(EV.EV.vget(WL.fcv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0),
                                             U32.add(G.off_cpack(c, gg), i)))
                == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(WL.lines_to_words(ls), U32.to_nat(i))) : +List<Nat>} =
        %esub0 : {TB.TB.unpack_nat(EV.EV.vget(WL.fcv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0),
                                              U32.add(G.off_cpack(c, gg), i)))
                  == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(WL.lines_to_words(ls), _)) : +List<Nat>}
        epack0
      +ea_repl = Equal.trans(+List<Nat>,
        TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, b)), U32.add(G.off_cpack(c, gg), i))),
        TB.TB.unpack_nat(EV.EV.vget(WL.fcv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0), U32.add(G.off_cpack(c, gg), i))),
        WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(ctext), U32.to_nat(i))),
        Equal.cong(EV.EV.Tr, +List<Nat>, tr => TB.TB.unpack_nat(EV.EV.vget(tr, U32.add(G.off_cpack(c, gg), i))),
          EV.EV.view(T.fill_c(ctext, c, gg, b)), WL.fcv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0), eview),
        Equal.trans(+List<Nat>,
          TB.TB.unpack_nat(EV.EV.vget(WL.fcv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0), U32.add(G.off_cpack(c, gg), i))),
          WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(WL.lines_to_words(ls), U32.to_nat(i))),
          WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(ctext), U32.to_nat(i))),
          epack,
          Equal.cong(+List<+List<Nat>>, +List<Nat>,
            ws => WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(ws, U32.to_nat(i))),
            WL.lines_to_words(ls), M.words_of_text(ctext),
            Equal.sym(+List<+List<Nat>>, M.words_of_text(ctext), WL.lines_to_words(ls), ewords))))
      %eb : {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, _)), U32.add(G.off_cpack(c, gg), i)))
             == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(ctext), U32.to_nat(i))) : +List<Nat>}
      ea_repl)

def WL.fill_c_frame(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +ctext: String, +hval: {M.valid_text(ctext) == True{} : Bool},
    +hle: {Nat.is_le(List.length(&2, +List<Nat>, M.words_of_text(ctext)), U32.to_nat(c)) == True{} : Bool},
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +hj: {WL.outside_c(c, gg, j) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, a)), j) == EV.EV.vget(EV.EV.view(a), j) : U32}:
  +hgo = WL.valid_text_is_go(ctext, hval)
  +ewords = WL.words_of_text_eq(ctext, hval)
  +ls = WL.parse_lines(ctext)
  +elen : {List.length(&2, +List<Nat>, M.words_of_text(ctext)) == WL.lines_len(ls) : Nat} =
    Equal.trans(Nat,
      List.length(&2, +List<Nat>, M.words_of_text(ctext)),
      List.length(&2, +List<Nat>, WL.lines_to_words(ls)),
      WL.lines_len(ls),
      Equal.cong(+List<+List<Nat>>, Nat, ws => List.length(&2, +List<Nat>, ws),
        M.words_of_text(ctext), WL.lines_to_words(ls), ewords),
      WL.lines_to_words_len(ls))
  +hle_ls : {Nat.is_le(WL.lines_len(ls), U32.to_nat(c)) == True{} : Bool} =
    %elen : {Nat.is_le(_, U32.to_nat(c)) == True{} : Bool}
    hle
  WL.with_arr_view_td(
    {EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, a)), j) == EV.EV.vget(EV.EV.view(a), j) : U32},
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      +evb : {EV.EV.view(b) == m0 : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr, EV.EV.view(b), EV.EV.view(a), m0,
          Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b, a, eb),
          Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
      +eview = WL.fill_c_view(ctext, hval, c, gg, b, m0, evb)
      +epres = WL.fcv_preserve_outside(d, hlt_d, c, gg, hlay, hfit, hc28, ls, 0, 0, 0, 0, 0, 0, m0, hdm,
        hle_ls, j, hzj, hj)
      +eboth : {EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, b)), j) == EV.EV.vget(EV.EV.view(a), j) : U32} =
        Equal.trans(U32,
          EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, b)), j),
          EV.EV.vget(m0, j),
          EV.EV.vget(EV.EV.view(a), j),
          Equal.trans(U32,
            EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, b)), j),
            EV.EV.vget(WL.fcv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0), j),
            EV.EV.vget(m0, j),
            Equal.cong(EV.EV.Tr, U32, tr => EV.EV.vget(tr, j),
              EV.EV.view(T.fill_c(ctext, c, gg, b)), WL.fcv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0), eview),
            epres),
          Equal.cong(EV.EV.Tr, U32, tr => EV.EV.vget(tr, j), m0, EV.EV.view(a), em0))
      %eb : {EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, _)), j) == EV.EV.vget(EV.EV.view(a), j) : U32}
      eboth)

def WL.or_true_l(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({Bool.or(False{}, b) == True{} : Bool}, Logic.Proof.false_ne_true(ha))

def WL.or_true_r(+a: Bool, +b: Bool, +hb: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      hb

def WL.gpack_outside_c(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +g: U32, +hg: {U32.is_lt(g, gg) == True{} : Bool}) ->
  Arr.Arr.DPair<{Arr.Arr.u32_zero_from(d, U32.add(G.off_gpack(c, gg), g)) == True{} : Bool},
                {WL.outside_c(c, gg, U32.add(G.off_gpack(c, gg), g)) == True{} : Bool}>:
  +rp = WL.gpack_range(d, c, gg, hlay, hfit, g, hg)
  +j = U32.add(G.off_gpack(c, gg), g)
  +hzj = WL.cr_zf(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rp)
  +hlo = WL.cr_lo(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rp)
  +hhi = WL.cr_hi(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rp)
  +hc2g_gp = NatProof.Nat.is_le_trans(U32.to_nat(G.off_c2g(c, gg)),
    U32.to_nat(G.off_gmask(c, gg)), U32.to_nat(G.off_gpack(c, gg)),
    WL.off_c2g_le_gmask(c, gg, hlay), WL.off_gmask_le_gpack(c, gg, hlay))
  +hc2g_j = NatProof.Nat.is_le_trans(U32.to_nat(G.off_c2g(c, gg)),
    U32.to_nat(G.off_gpack(c, gg)), U32.to_nat(j), hc2g_gp, hlo)
  +hge : {U32.is_ge(j, G.off_c2g(c, gg)) == True{} : Bool} =
    Equal.trans(Bool, U32.is_ge(j, G.off_c2g(c, gg)),
      Nat.is_ge(U32.to_nat(j), U32.to_nat(G.off_c2g(c, gg))), True{},
      FU.FU.u32_is_ge_nat(j, G.off_c2g(c, gg)),
      Equal.trans(Bool, Nat.is_ge(U32.to_nat(j), U32.to_nat(G.off_c2g(c, gg))),
        Nat.is_le(U32.to_nat(G.off_c2g(c, gg)), U32.to_nat(j)), True{},
        WL.nat_ge_is_le(U32.to_nat(j), U32.to_nat(G.off_c2g(c, gg))), hc2g_j))
  +hlt : {U32.is_lt(j, G.off_cpack(c, gg)) == True{} : Bool} =
    TB.TB.u32_lt_of_nat(j, G.off_cpack(c, gg), hhi)
  +hand = Logic.Proof.and_intro(U32.is_ge(j, G.off_c2g(c, gg)), U32.is_lt(j, G.off_cpack(c, gg)), hge, hlt)
  +hor2 : {Bool.or(Bool.and(U32.is_ge(j, G.off_c2g(c, gg)), U32.is_lt(j, G.off_cpack(c, gg))),
                   U32.is_ge(j, G.off_gcls(c, gg))) == True{} : Bool} =
    WL.or_true_l(
      Bool.and(U32.is_ge(j, G.off_c2g(c, gg)), U32.is_lt(j, G.off_cpack(c, gg))),
      U32.is_ge(j, G.off_gcls(c, gg)),
      hand)
  +hor1 : {WL.outside_c(c, gg, j) == True{} : Bool} =
    WL.or_true_r(U32.is_lt(j, G.off_cmask(c, gg)),
      Bool.or(Bool.and(U32.is_ge(j, G.off_c2g(c, gg)), U32.is_lt(j, G.off_cpack(c, gg))),
        U32.is_ge(j, G.off_gcls(c, gg))),
      hor2)
  Arr.DPair{hzj, hor1}

def WL.fill_c_preserves_gpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +ctext: String, +hval: {M.valid_text(ctext) == True{} : Bool},
    +hle: {Nat.is_le(List.length(&2, +List<Nat>, M.words_of_text(ctext)), U32.to_nat(c)) == True{} : Bool},
    +g: U32, +hg: {U32.is_lt(g, gg) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, a)), U32.add(G.off_gpack(c, gg), g))
   == EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g)) : U32}:
  +j = U32.add(G.off_gpack(c, gg), g)
  +p = WL.gpack_outside_c(d, c, gg, hlay, hfit, g, hg)
  +hzj = WL.dp_fst({Arr.Arr.u32_zero_from(d, j) == True{} : Bool}, {WL.outside_c(c, gg, j) == True{} : Bool}, p)
  +hj = WL.dp_snd({Arr.Arr.u32_zero_from(d, j) == True{} : Bool}, {WL.outside_c(c, gg, j) == True{} : Bool}, p)
  WL.fill_c_frame(d, hlt_d, c, gg, hlay, hfit, hc28, a, hd, ctext, hval, hle, j, hzj, hj)

def WL.depth_of_tdepth(+d: Nat, a: Array<U32>,
    +ht: EV.EV.TDepth(d, EV.EV.view(a))) -> Arr.Arr.Depth(U32, d, a):
  match d a:
    case 0n ALeaf{+x}:
      Unit{}
    case 1n++p ANode{xs, ys}:
      Arr.DPair{+hl, +hr} = ht
      Arr.DPair{WL.depth_of_tdepth(p, xs, hl), WL.depth_of_tdepth(p, ys, hr)}
    case 0n ANode{xs, ys}:
      Empty.absurd(Arr.Arr.Depth(U32, 0n, ANode{xs, ys}), ht)
    case 1n++p ALeaf{+x}:
      Empty.absurd(Arr.Arr.Depth(U32, 1n+p, ALeaf{x}), ht)

def WL.dup_use_go(-R: Type, -b: Array<U32>,
    dp: &b1: Array<U32> -> &b2: Array<U32> -> {b1 == b : Array<U32>} & {b2 == b1 : Array<U32>},
    k: (@b1: Array<U32> -> @b2: Array<U32> -> {b1 == b : Array<U32>} -> {b2 == b : Array<U32>} -> R)) -> R:
  (b1, dpb) = dp
  (b2, pe) = dpb
  (+eb1, +eb2) = pe
  +eb2b : {b2 == b : Array<U32>} = Equal.trans(Array<U32>, b2, b1, b, eb2, eb1)
  k(b1, b2, eb1, eb2b)

def WL.dup_use(-R: Type, b: Array<U32>,
    k: (@b1: Array<U32> -> @b2: Array<U32> -> {b1 == b : Array<U32>} -> {b2 == b : Array<U32>} -> R)) -> R:
  WL.dup_use_go(R, b, Arr.Arr.dup(U32, b), k)

def WL.nat_lt_of_le_ne(+a: Nat, +b: Nat,
    +hle: {Nat.is_le(a, b) == True{} : Bool},
    +hne: {Nat.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  TB.TB.lt_of_le_ne(a, b, hle, hne)

def WL.nat_lt_add_succ(+a: Nat, +p: Nat) ->
  {Nat.is_lt(a, Nat.add(a, 1n+p)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      WL.nat_lt_add_succ(ap, p)

def WL.word_zero_from_and_r(+k: Nat, +m: Nat, +wx: Word(m), +wm: Word(m),
    +hm: {Arr.Arr.word_zero_from(k, m, wm) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(k, m, Word.and(m, wx, wm)) == True{} : Bool}:
  match k m:
    case _ 0n:
      match wx wm:
        case WNil{} WNil{}:
          {==}
    case 0n 1n+mp:
      match wx wm:
        case WCon{+bx, +tx} WCon{+bm, +tm}:
          match bm hm:
            case False{} hm2:
              +ebf : {Bool.and(bx, False{}) == False{} : Bool} = Arr.Arr.bool_and_false_r(bx)
              +eh : {Bool.not(Bool.and(bx, False{})) == True{} : Bool} =
                Equal.cong(Bool, Bool, z => Bool.not(z), Bool.and(bx, False{}), False{}, ebf)
              Logic.Proof.and_intro(
                Bool.not(Bool.and(bx, False{})),
                Arr.Arr.word_zero_from(0n, mp, Word.and(mp, tx, tm)),
                eh, WL.word_zero_from_and_r(0n, mp, tx, tm, hm2))
            case True{} hbt:
              Empty.absurd({Arr.Arr.word_zero_from(0n, 1n+mp, Word.and(1n+mp, WCon{bx, tx}, WCon{True{}, tm})) == True{} : Bool},
                Logic.Proof.false_ne_true(Logic.Proof.and_true_l(False{}, Arr.Arr.word_zero_from(0n, mp, tm), hbt)))
    case 1n+kp 1n+mp:
      match wx wm:
        case WCon{+bx, +tx} WCon{+bm, +tm}:
          WL.word_zero_from_and_r(kp, mp, tx, tm, hm)

def WL.u32_zero_from_and_r(+k: Nat, +x: U32, +m: U32,
    +hm: {Arr.Arr.u32_zero_from(k, m) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(k, U32.and(x, m)) == True{} : Bool}:
  match x m:
    case U32{+wx} U32{+wm}:
      WL.word_zero_from_and_r(k, 32n, wx, wm, hm)

def WL.word_cmp_fin_lt(+b: Bool) ->
  {Cmp.is_lt(Word.cmp.fin(b, False{}, LT{})) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def WL.word_cmp_lt_step(+b: Bool, +m: Nat, +t: Word(m), +p: Word(m), +c: Cmp,
    +ec: {c == Word.cmp(m, t, p) : Cmp},
    +ih: {Cmp.is_lt(Word.cmp(m, t, p)) == True{} : Bool}) ->
  {Cmp.is_lt(Word.cmp.fin(b, False{}, Word.cmp(m, t, p))) == True{} : Bool}:
  match c ec:
    case LT{} ec2:
      Equal.trans(Bool,
        Cmp.is_lt(Word.cmp.fin(b, False{}, Word.cmp(m, t, p))),
        Cmp.is_lt(Word.cmp.fin(b, False{}, LT{})),
        True{},
        Equal.cong(Cmp, Bool, q => Cmp.is_lt(Word.cmp.fin(b, False{}, q)),
          Word.cmp(m, t, p), LT{}, Equal.sym(Cmp, LT{}, Word.cmp(m, t, p), ec2)),
        WL.word_cmp_fin_lt(b))
    case EQ{} ec2:
      +ef : {Cmp.is_lt(Word.cmp(m, t, p)) == False{} : Bool} =
        Equal.cong(Cmp, Bool, q => Cmp.is_lt(q), Word.cmp(m, t, p), EQ{},
          Equal.sym(Cmp, EQ{}, Word.cmp(m, t, p), ec2))
      Empty.absurd({Cmp.is_lt(Word.cmp.fin(b, False{}, Word.cmp(m, t, p))) == True{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Cmp.is_lt(Word.cmp(m, t, p)), True{},
          Equal.sym(Bool, Cmp.is_lt(Word.cmp(m, t, p)), False{}, ef), ih)))
    case GT{} ec2:
      +ef : {Cmp.is_lt(Word.cmp(m, t, p)) == False{} : Bool} =
        Equal.cong(Cmp, Bool, q => Cmp.is_lt(q), Word.cmp(m, t, p), GT{},
          Equal.sym(Cmp, GT{}, Word.cmp(m, t, p), ec2))
      Empty.absurd({Cmp.is_lt(Word.cmp.fin(b, False{}, Word.cmp(m, t, p))) == True{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Cmp.is_lt(Word.cmp(m, t, p)), True{},
          Equal.sym(Bool, Cmp.is_lt(Word.cmp(m, t, p)), False{}, ef), ih)))

def WL.word_lt_pow2_of_zero_from(+k: Nat, +m: Nat, +w: Word(m),
    +hz: {Arr.Arr.word_zero_from(k, m, w) == True{} : Bool},
    +hlt: {Nat.is_lt(k, m) == True{} : Bool}) ->
  {Cmp.is_lt(Word.cmp(m, w, Arr.Arr.pow2_word(k, m))) == True{} : Bool}:
  match k m:
    case _ 0n:
      Empty.absurd({Cmp.is_lt(Word.cmp(0n, w, Arr.Arr.pow2_word(k, 0n))) == True{} : Bool},
        Logic.Proof.false_ne_true(hlt))
    case 0n 1n+mp:
      match w:
        case WCon{+b, +t}:
          match b hz:
            case False{} htz:
              +ht : {t == Word.zero(mp) : Word(mp)} = Arr.Arr.word_eq_zero(mp, t, htz)
              +ecmp : {Word.cmp(mp, t, Word.zero(mp)) == EQ{} : Cmp} =
                Equal.trans(Cmp, Word.cmp(mp, t, Word.zero(mp)), Word.cmp(mp, Word.zero(mp), Word.zero(mp)), EQ{},
                  Equal.cong(Word(mp), Cmp, q => Word.cmp(mp, q, Word.zero(mp)), t, Word.zero(mp), ht),
                  Arr.Arr.word_cmp_zero_refl(mp))
              Equal.cong(Cmp, Bool, c => Cmp.is_lt(Word.cmp.fin(False{}, True{}, c)),
                Word.cmp(mp, t, Word.zero(mp)), EQ{}, ecmp)
            case True{} hbt:
              Empty.absurd({Cmp.is_lt(Word.cmp(1n+mp, WCon{True{}, t}, Arr.Arr.pow2_word(0n, 1n+mp))) == True{} : Bool},
                Logic.Proof.false_ne_true(Logic.Proof.and_true_l(False{}, Arr.Arr.word_zero_from(0n, mp, t), hbt)))
    case 1n+kp 1n+mp:
      match w:
        case WCon{+b, +t}:
          WL.word_cmp_lt_step(b, mp, t, Arr.Arr.pow2_word(kp, mp),
            Word.cmp(mp, t, Arr.Arr.pow2_word(kp, mp)), {==},
            WL.word_lt_pow2_of_zero_from(kp, mp, t, hz, hlt))

def WL.u32_lt_pow2_of_zero_from(+k: Nat, +u: U32,
    +hz: {Arr.Arr.u32_zero_from(k, u) == True{} : Bool},
    +hlt: {Nat.is_lt(k, 32n) == True{} : Bool}) ->
  {U32.is_lt(u, Arr.Arr.pow2_u32(k)) == True{} : Bool}:
  match u:
    case U32{+w}:
      WL.word_lt_pow2_of_zero_from(k, 32n, w, hz, hlt)

def WL.mul2_eq_shl(+w: Word(32n), +hp: {Arr.Arr.u32_zero_from(16n, U32{w}) == True{} : Bool}) ->
  {U32.mul(2, U32{w}) == U32{Word.shl(32n, w)} : U32}:
  +emul : {U32.to_nat(U32.mul(2, U32{w})) == Nat.mul(2n, U32.to_nat(U32{w})) : Nat} =
    FM.FM.u32_mul_nat(2, U32{w}, 2n, 16n, {==}, hp, {==})
  +edbl : {Nat.mul(2n, U32.to_nat(U32{w})) == Nat.double(U32.to_nat(U32{w})) : Nat} =
    Equal.trans(Nat,
      Nat.add(U32.to_nat(U32{w}), Nat.add(U32.to_nat(U32{w}), 0n)),
      Nat.add(U32.to_nat(U32{w}), U32.to_nat(U32{w})),
      Nat.double(U32.to_nat(U32{w})),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(U32{w}), z),
        Nat.add(U32.to_nat(U32{w}), 0n), U32.to_nat(U32{w}),
        NatProof.NatPrf.add_zero(U32.to_nat(U32{w}))),
      Equal.sym(Nat, Nat.double(U32.to_nat(U32{w})), Nat.add(U32.to_nat(U32{w}), U32.to_nat(U32{w})),
        FT.FT.double_eq_add(U32.to_nat(U32{w}))))
  +eshl : {Word.to_nat(32n, Word.shl(32n, w)) == Nat.double(Word.to_nat(32n, w)) : Nat} =
    FM.FM.shl_val(32n, w, FM.FM.msb_false(16n, w, hp, {==}))
  TB.TB.u32_to_nat_inj(U32.mul(2, U32{w}), U32{Word.shl(32n, w)},
    Equal.trans(Nat, U32.to_nat(U32.mul(2, U32{w})), Nat.double(U32.to_nat(U32{w})),
      Word.to_nat(32n, Word.shl(32n, w)),
      Equal.trans(Nat, U32.to_nat(U32.mul(2, U32{w})), Nat.mul(2n, U32.to_nat(U32{w})),
        Nat.double(U32.to_nat(U32{w})), emul, edbl),
      Equal.sym(Nat, Word.to_nat(32n, Word.shl(32n, w)), Nat.double(Word.to_nat(32n, w)), eshl)))

def WL.u32_lt_131072_mul2(+pos: U32,
    +hp: {Arr.Arr.u32_zero_from(16n, pos) == True{} : Bool}) ->
  {U32.is_lt(U32.mul(2, pos), G.hh_size()) == True{} : Bool}:
  match pos:
    case U32{+w}:
      +eshl_zf : {Arr.Arr.u32_zero_from(17n, U32{Word.shl(32n, w)}) == True{} : Bool} =
        FM.FM.shl_zero_from(16n, w, hp, {==})
      +emul_zf : {Arr.Arr.u32_zero_from(17n, U32.mul(2, U32{w})) == True{} : Bool} =
        Equal.trans(Bool,
          Arr.Arr.u32_zero_from(17n, U32.mul(2, U32{w})),
          Arr.Arr.u32_zero_from(17n, U32{Word.shl(32n, w)}),
          True{},
          Equal.cong(U32, Bool, q => Arr.Arr.u32_zero_from(17n, q),
            U32.mul(2, U32{w}), U32{Word.shl(32n, w)}, WL.mul2_eq_shl(w, hp)),
          eshl_zf)
      WL.u32_lt_pow2_of_zero_from(17n, U32.mul(2, U32{w}), emul_zf, {==})

def WL.u32_lt_131072_mul2_inc(+pos: U32,
    +hp: {Arr.Arr.u32_zero_from(16n, pos) == True{} : Bool}) ->
  {U32.is_lt(U32.inc(U32.mul(2, pos)), G.hh_size()) == True{} : Bool}:
  match pos:
    case U32{+w}:
      match w:
        case WCon{+b0, +t0}:
          +eshl_zf : {Arr.Arr.word_zero_from(17n, 32n, Word.shl(32n, WCon{b0, t0})) == True{} : Bool} =
            FM.FM.shl_zero_from(16n, WCon{b0, t0}, hp, {==})
          +einc_zf : {Arr.Arr.u32_zero_from(17n, U32.inc(U32{Word.shl(32n, WCon{b0, t0})})) == True{} : Bool} =
            eshl_zf
          +emul_inc_zf : {Arr.Arr.u32_zero_from(17n, U32.inc(U32.mul(2, U32{WCon{b0, t0}}))) == True{} : Bool} =
            Equal.trans(Bool,
              Arr.Arr.u32_zero_from(17n, U32.inc(U32.mul(2, U32{WCon{b0, t0}}))),
              Arr.Arr.u32_zero_from(17n, U32.inc(U32{Word.shl(32n, WCon{b0, t0})})),
              True{},
              Equal.cong(U32, Bool, q => Arr.Arr.u32_zero_from(17n, U32.inc(q)),
                U32.mul(2, U32{WCon{b0, t0}}), U32{Word.shl(32n, WCon{b0, t0})},
                WL.mul2_eq_shl(WCon{b0, t0}, hp)),
              einc_zf)
          WL.u32_lt_pow2_of_zero_from(17n, U32.inc(U32.mul(2, U32{WCon{b0, t0}})), emul_inc_zf, {==})

def WL.eq_of_nat_is_eq(+a: Nat, +b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      Empty.absurd({0n == 1n+bp : Nat}, Logic.Proof.false_ne_true(h))
    case 1n+ap 0n:
      Empty.absurd({1n+ap == 0n : Nat}, Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, x => 1n+x, ap, bp, WL.eq_of_nat_is_eq(ap, bp, h))

def WL.word_cmp_refl(+m: Nat, +w: Word(m)) -> {Word.cmp(m, w, w) == EQ{} : Cmp}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n+mp WCon{+b, +t}:
      match b:
        case False{}:
          Equal.cong(Cmp, Cmp, c => Word.cmp.fin(False{}, False{}, c),
            Word.cmp(mp, t, t), EQ{}, WL.word_cmp_refl(mp, t))
        case True{}:
          Equal.cong(Cmp, Cmp, c => Word.cmp.fin(True{}, True{}, c),
            Word.cmp(mp, t, t), EQ{}, WL.word_cmp_refl(mp, t))

def WL.u32_is_eq_refl(+u: U32) -> {U32.is_eq(u, u) == True{} : Bool}:
  match u:
    case U32{+w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, w, w), EQ{}, WL.word_cmp_refl(32n, w))

def WL.nat_is_eq_false_of_u32_split(+a: U32, +b: U32,
    +hne: {U32.is_eq(a, b) == False{} : Bool},
    +x: Bool, +eqx: {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == x : Bool}) ->
  {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}:
  match x eqx:
    case False{} eqx2:
      eqx2
    case True{} eqx2:
      +e_nat : {U32.to_nat(a) == U32.to_nat(b) : Nat} =
        WL.eq_of_nat_is_eq(U32.to_nat(a), U32.to_nat(b), eqx2)
      +e_u32 : {a == b : U32} = TB.TB.u32_to_nat_inj(a, b, e_nat)
      +heq_t : {U32.is_eq(a, b) == True{} : Bool} =
        Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(a, a), True{},
          Equal.sym(Bool, U32.is_eq(a, a), U32.is_eq(a, b),
            Equal.cong(U32, Bool, z => U32.is_eq(a, z), a, b, e_u32)),
          WL.u32_is_eq_refl(a))
      Empty.absurd({Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, U32.is_eq(a, b), True{},
          Equal.sym(Bool, U32.is_eq(a, b), False{}, hne), heq_t)))

def WL.nat_is_eq_false_of_u32(+a: U32, +b: U32,
    +hne: {U32.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}:
  WL.nat_is_eq_false_of_u32_split(a, b, hne, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), {==})

def WL.u32_add_comm(+a: U32, +b: U32) -> {U32.add(a, b) == U32.add(b, a) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.add(32n, wa, wb), Word.add(32n, wb, wa),
        Word.add_comm(32n, wa, wb))

def WL.u32_inc_eq_add1(+x: U32) -> {U32.inc(x) == U32.add(x, 1) : U32}:
  Equal.trans(U32,
    U32.inc(x),
    U32.add(1, x),
    U32.add(x, 1),
    Equal.trans(U32,
      U32.inc(x),
      U32.inc(U32.add(0, x)),
      U32.add(1, x),
      Equal.cong(U32, U32, z => U32.inc(z), x, U32.add(0, x),
        Equal.sym(U32, U32.add(0, x), x, TB.TB.u32_add_zero_l(x))),
      Equal.sym(U32, U32.add(1, x), U32.inc(U32.add(0, x)),
        TB.TB.u32_add_inc_l(0, x))),
    WL.u32_add_comm(1, x))

def WL.u32_inc_nat(+x: U32, +hx: {U32.is_lt(x, 2147483648) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(x)) == Nat.add(U32.to_nat(x), 1n) : Nat}:
  Equal.trans(Nat,
    U32.to_nat(U32.inc(x)),
    U32.to_nat(U32.add(x, 1)),
    Nat.add(U32.to_nat(x), 1n),
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.inc(x), U32.add(x, 1), WL.u32_inc_eq_add1(x)),
    FU.FU.u32_add_nat(x, 1, hx, {==}))

def WL.u32_inc_succ_nat(+x: U32, +hx: {U32.is_lt(x, 2147483648) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(x)) == 1n+U32.to_nat(x) : Nat}:
  Equal.trans(Nat,
    U32.to_nat(U32.inc(x)),
    Nat.add(U32.to_nat(x), 1n),
    1n+U32.to_nat(x),
    WL.u32_inc_nat(x, hx),
    NatProof.NatPrf.add_comm(U32.to_nat(x), 1n))

def WL.u32_inc_lt_of_lt_ne(+x: U32, +lim: U32,
    +hlim: {U32.is_lt(lim, 2147483648) == True{} : Bool},
    +hlt: {U32.is_lt(x, lim) == True{} : Bool},
    +hne: {U32.is_eq(U32.inc(x), lim) == False{} : Bool}) ->
  {U32.is_lt(U32.inc(x), lim) == True{} : Bool}:
  +hx_lt : {U32.is_lt(x, 2147483648) == True{} : Bool} =
    GL.GL.lt_lt_trans(x, lim, 2147483648, hlt, hlim)
  +einc : {U32.to_nat(U32.inc(x)) == 1n+U32.to_nat(x) : Nat} =
    WL.u32_inc_succ_nat(x, hx_lt)
  +hle : {Nat.is_le(U32.to_nat(U32.inc(x)), U32.to_nat(lim)) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(U32.inc(x)), 1n+U32.to_nat(x), einc) : {
      Nat.is_le(_, U32.to_nat(lim)) == True{} : Bool}
    TB.TB.succ_le_of_lt(U32.to_nat(x), U32.to_nat(lim), WL.u32_lt_to_nat_lt(x, lim, hlt))
  +hne_nat = WL.nat_is_eq_false_of_u32(U32.inc(x), lim, hne)
  +hlt_nat : {Nat.is_lt(U32.to_nat(U32.inc(x)), U32.to_nat(lim)) == True{} : Bool} =
    WL.nat_lt_of_le_ne(U32.to_nat(U32.inc(x)), U32.to_nat(lim), hle, hne_nat)
  TB.TB.u32_lt_of_nat(U32.inc(x), lim, hlt_nat)

# Layout ranges for zob, c2g, hh.
def WL.off_z2_le_cmask(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_z2(c, g)), U32.to_nat(G.off_cmask(c, g))) == True{} : Bool}:
  GL.GL.le_next(G.off_z2(c, g), c, G.off_cmask(c, g), GL.GL.off_z2_nat(c, g, h))

def WL.off_cmask_le_c2g(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(G.off_c2g(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(G.off_cdup(c, g)),
    U32.to_nat(G.off_c2g(c, g)),
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(G.off_cat(c, g)),
      U32.to_nat(G.off_cdup(c, g)), WL.off_cmask_le_cat(c, g, h), WL.off_cat_le_cdup(c, g, h)),
    WL.off_cdup_le_c2g(c, g, h))

def WL.off_cmask_le_gmask(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(G.off_gmask(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(G.off_c2g(c, g)),
    U32.to_nat(G.off_gmask(c, g)), WL.off_cmask_le_c2g(c, g, h), WL.off_c2g_le_gmask(c, g, h))

def WL.off_cmask_le_gpack(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(G.off_gpack(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(G.off_gmask(c, g)),
    U32.to_nat(G.off_gpack(c, g)), WL.off_cmask_le_gmask(c, g, h), WL.off_gmask_le_gpack(c, g, h))

def WL.off_cmask_le_cpack(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(G.off_cpack(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(G.off_gpack(c, g)),
    U32.to_nat(G.off_cpack(c, g)), WL.off_cmask_le_gpack(c, g, h), WL.off_gpack_le_cpack(c, g, h))

def WL.off_cmask_le_tot(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(G.off_gpack(c, g)),
    U32.to_nat(G.total_size(c, g)), WL.off_cmask_le_gpack(c, g, h), WL.off_gpack_le_tot(c, g, h))

def WL.off_gmask_le_tot(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_gmask(c, g)), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_gmask(c, g)), U32.to_nat(G.off_gpack(c, g)),
    U32.to_nat(G.total_size(c, g)), WL.off_gmask_le_gpack(c, g, h), WL.off_gpack_le_tot(c, g, h))

def WL.off_cap_le_tot(+c: U32, +g: U32, +h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_cap(c, g)), U32.to_nat(G.total_size(c, g))) == True{} : Bool}:
  +h3 = GL.GL.le_next(G.off_cap(c, g), G.cap_size(c), G.off_tt(c, g), GL.GL.off_cap_nat(c, g, h))
  +h4 = NatProof.Nat.is_le_trans(
          U32.to_nat(G.off_tt(c, g)),
          Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
          U32.to_nat(G.off_wit(c, g)),
          FT.FT.nat_le_add_l(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
          GL.GL.order_tt_wit(c, g, h))
  +h5 = GL.GL.le_next(G.off_wit(c, g), G.wit_size(c), G.total_size(c, g), GL.GL.off_wit_nat(c, g, h))
  NatProof.Nat.is_le_trans(U32.to_nat(G.off_cap(c, g)), U32.to_nat(G.off_tt(c, g)),
    U32.to_nat(G.total_size(c, g)), h3,
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.off_wit(c, g)),
      U32.to_nat(G.total_size(c, g)), h4, h5))

def WL.z1_range(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +i: U32, +hi: {U32.is_lt(i, c) == True{} : Bool}) ->
  WL.CellRange<d, G.off_z1(c, gg), G.off_z2(c, gg), U32.add(G.off_z1(c, gg), i)>:
  +hz2_tot = NatProof.Nat.is_le_trans(U32.to_nat(G.off_z2(c, gg)), U32.to_nat(G.off_cmask(c, gg)),
    U32.to_nat(G.total_size(c, gg)), WL.off_z2_le_cmask(c, gg, hlay), WL.off_cmask_le_tot(c, gg, hlay))
  WL.region_cell_range(d, G.off_z1(c, gg), c, G.off_z2(c, gg), i, G.total_size(c, gg),
    GL.GL.off_z1_lt(c, gg, hlay), GL.GL.c_lt(c, gg, hlay),
    GL.GL.off_z1_nat(c, gg, hlay), hz2_tot, hfit, hi)

def WL.z2_range(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +i: U32, +hi: {U32.is_lt(i, c) == True{} : Bool}) ->
  WL.CellRange<d, G.off_z2(c, gg), G.off_cmask(c, gg), U32.add(G.off_z2(c, gg), i)>:
  WL.region_cell_range(d, G.off_z2(c, gg), c, G.off_cmask(c, gg), i, G.total_size(c, gg),
    GL.GL.off_z2_lt(c, gg, hlay), GL.GL.c_lt(c, gg, hlay),
    GL.GL.off_z2_nat(c, gg, hlay), WL.off_cmask_le_tot(c, gg, hlay), hfit, hi)

def WL.c2g_range(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +ic: U32, +hic: {U32.is_lt(ic, c) == True{} : Bool}) ->
  WL.CellRange<d, G.off_c2g(c, gg), G.off_gmask(c, gg), U32.add(G.off_c2g(c, gg), ic)>:
  WL.region_cell_range(d, G.off_c2g(c, gg), c, G.off_gmask(c, gg), ic, G.total_size(c, gg),
    GL.GL.off_c2g_lt(c, gg, hlay), GL.GL.c_lt(c, gg, hlay),
    GL.GL.off_c2g_nat(c, gg, hlay), WL.off_gmask_le_tot(c, gg, hlay), hfit, hic)

def WL.hh_range(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +k: U32, +hk: {U32.is_lt(k, G.hh_size()) == True{} : Bool}) ->
  WL.CellRange<d, G.off_hh(c, gg), G.off_cap(c, gg), U32.add(G.off_hh(c, gg), k)>:
  WL.region_cell_range(d, G.off_hh(c, gg), G.hh_size(), G.off_cap(c, gg), k, G.total_size(c, gg),
    GL.GL.off_hh_lt(c, gg, hlay), GL.GL.hh_size_lt(c, gg, hlay),
    GL.GL.off_hh_nat(c, gg, hlay), WL.off_cap_le_tot(c, gg, hlay), hfit, hk)

# Depth preservation for fill_g and fill_c.
def WL.fill_g_depth(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +gtext: String, +hval: {M.valid_text(gtext) == True{} : Bool}) ->
  Arr.Arr.Depth(U32, d, T.fill_g(gtext, c, gg, a)):
  +hgo = WL.valid_text_is_go(gtext, hval)
  +hok = WL.parse_lines_ok(gtext, hgo)
  +ls = WL.parse_lines(gtext)
  WL.with_arr_view_td(
    Arr.Arr.Depth(U32, d, T.fill_g(gtext, c, gg, a)),
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      WL.dup_use(
        Arr.Arr.Depth(U32, d, T.fill_g(gtext, c, gg, a)),
        b,
        b1 => b2 => +eb1 => +eb2 =>
          +eb1a : {b1 == a : Array<U32>} = Equal.trans(Array<U32>, b1, b, a, eb1, eb)
          +eb2a : {b2 == a : Array<U32>} = Equal.trans(Array<U32>, b2, b, a, eb2, eb)
          +evb1 : {EV.EV.view(b1) == m0 : EV.EV.Tr} =
            Equal.trans(EV.EV.Tr, EV.EV.view(b1), EV.EV.view(a), m0,
              Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b1, a, eb1a),
              Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
          +eview1 : {EV.EV.view(T.fill_g(gtext, c, gg, b1)) == WL.fgv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0) : EV.EV.Tr} =
            WL.fill_g_view(gtext, hval, c, gg, b1, m0, evb1)
          +eview2 : {EV.EV.view(T.fill_g(gtext, c, gg, b2)) == WL.fgv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0) : EV.EV.Tr} =
            Equal.trans(EV.EV.Tr,
              EV.EV.view(T.fill_g(gtext, c, gg, b2)),
              EV.EV.view(T.fill_g(gtext, c, gg, b1)),
              WL.fgv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0),
              Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(T.fill_g(gtext, c, gg, x)), b2, b1,
                Equal.trans(Array<U32>, b2, b, b1, eb2, Equal.sym(Array<U32>, b1, b, eb1))),
              eview1)
          +ht_fgv : EV.EV.TDepth(d, WL.fgv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0)) =
            WL.fgv_depth(d, ls, 0, 0, 0, 0, 0, 0, c, gg, m0, hdm)
          +ht_b2 : EV.EV.TDepth(d, EV.EV.view(T.fill_g(gtext, c, gg, b2))) =
            %Equal.sym(EV.EV.Tr, EV.EV.view(T.fill_g(gtext, c, gg, b2)),
              WL.fgv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0), eview2) : EV.EV.TDepth(d, _)
            ht_fgv
          +hd_b2 : Arr.Arr.Depth(U32, d, T.fill_g(gtext, c, gg, b2)) =
            WL.depth_of_tdepth(d, T.fill_g(gtext, c, gg, b2), ht_b2)
          Arr.Arr.depth_transport(U32, d, T.fill_g(gtext, c, gg, b2), T.fill_g(gtext, c, gg, a),
            Equal.cong(Array<U32>, Array<U32>, x => T.fill_g(gtext, c, gg, x), b2, a, eb2a),
            hd_b2)))

def WL.fill_c_depth(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +ctext: String, +hval: {M.valid_text(ctext) == True{} : Bool}) ->
  Arr.Arr.Depth(U32, d, T.fill_c(ctext, c, gg, a)):
  +ls = WL.parse_lines(ctext)
  WL.with_arr_view_td(
    Arr.Arr.Depth(U32, d, T.fill_c(ctext, c, gg, a)),
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      WL.dup_use(
        Arr.Arr.Depth(U32, d, T.fill_c(ctext, c, gg, a)),
        b,
        b1 => b2 => +eb1 => +eb2 =>
          +eb1a : {b1 == a : Array<U32>} = Equal.trans(Array<U32>, b1, b, a, eb1, eb)
          +eb2a : {b2 == a : Array<U32>} = Equal.trans(Array<U32>, b2, b, a, eb2, eb)
          +evb1 : {EV.EV.view(b1) == m0 : EV.EV.Tr} =
            Equal.trans(EV.EV.Tr, EV.EV.view(b1), EV.EV.view(a), m0,
              Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b1, a, eb1a),
              Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
          +eview1 : {EV.EV.view(T.fill_c(ctext, c, gg, b1)) == WL.fcv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0) : EV.EV.Tr} =
            WL.fill_c_view(ctext, hval, c, gg, b1, m0, evb1)
          +eview2 : {EV.EV.view(T.fill_c(ctext, c, gg, b2)) == WL.fcv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0) : EV.EV.Tr} =
            Equal.trans(EV.EV.Tr,
              EV.EV.view(T.fill_c(ctext, c, gg, b2)),
              EV.EV.view(T.fill_c(ctext, c, gg, b1)),
              WL.fcv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0),
              Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(T.fill_c(ctext, c, gg, x)), b2, b1,
                Equal.trans(Array<U32>, b2, b, b1, eb2, Equal.sym(Array<U32>, b1, b, eb1))),
              eview1)
          +ht_fcv : EV.EV.TDepth(d, WL.fcv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0)) =
            WL.fcv_depth(d, ls, 0, 0, 0, 0, 0, 0, c, gg, m0, hdm)
          +ht_b2 : EV.EV.TDepth(d, EV.EV.view(T.fill_c(ctext, c, gg, b2))) =
            %Equal.sym(EV.EV.Tr, EV.EV.view(T.fill_c(ctext, c, gg, b2)),
              WL.fcv(ls, 0, 0, 0, 0, 0, 0, c, gg, m0), eview2) : EV.EV.TDepth(d, _)
            ht_fcv
          +hd_b2 : Arr.Arr.Depth(U32, d, T.fill_c(ctext, c, gg, b2)) =
            WL.depth_of_tdepth(d, T.fill_c(ctext, c, gg, b2), ht_b2)
          Arr.Arr.depth_transport(U32, d, T.fill_c(ctext, c, gg, b2), T.fill_c(ctext, c, gg, a),
            Equal.cong(Array<U32>, Array<U32>, x => T.fill_c(ctext, c, gg, x), b2, a, eb2a),
            hd_b2)))

# T.fill_zob: view, depth, and frame for j >= off_cmask.
def WL.zobv(+fuel: Nat, +i: U32, +c: U32, +gg: U32, +s: U32, +t: EV.EV.Tr) -> EV.EV.Tr:
  match fuel:
    case 0n:
      t
    case 1n+p:
      +s1 = U32.add(U32.mul(s, 1103515245), 12345)
      +s2 = U32.add(U32.mul(s1, 1103515245), 12345)
      +t1 = EV.EV.vset(t, U32.add(G.off_z1(c, gg), i), s1)
      +t2 = EV.EV.vset(t1, U32.add(G.off_z2(c, gg), i), s2)
      WL.zobv(p, U32.inc(i), c, gg, s2, t2)

def WL.zobv_depth(+d: Nat, +fuel: Nat, +i: U32, +c: U32, +gg: U32, +s: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, WL.zobv(fuel, i, c, gg, s, t)):
  match fuel:
    case 0n:
      hdt
    case 1n+p:
      +s1 = U32.add(U32.mul(s, 1103515245), 12345)
      +s2 = U32.add(U32.mul(s1, 1103515245), 12345)
      +t1 = EV.EV.vset(t, U32.add(G.off_z1(c, gg), i), s1)
      +t2 = EV.EV.vset(t1, U32.add(G.off_z2(c, gg), i), s2)
      +h1 = EV.EV.tdepth_vset(d, t, U32.add(G.off_z1(c, gg), i), s1, hdt)
      +h2 = EV.EV.tdepth_vset(d, t1, U32.add(G.off_z2(c, gg), i), s2, h1)
      WL.zobv_depth(d, p, U32.inc(i), c, gg, s2, t2, h2)

def WL.zob_go_view(+fuel: Nat, +i: U32, +c: U32, +gg: U32, +s: U32,
    a: Array<U32>, +t: EV.EV.Tr, +ev: {EV.EV.view(a) == t : EV.EV.Tr}) ->
  {EV.EV.view(T.zob_go(fuel, i, c, gg, s, a)) == WL.zobv(fuel, i, c, gg, s, t) : EV.EV.Tr}:
  match fuel:
    case 0n:
      ev
    case 1n+p:
      +s1 = U32.add(U32.mul(s, 1103515245), 12345)
      +s2 = U32.add(U32.mul(s1, 1103515245), 12345)
      +t1 = EV.EV.vset(t, U32.add(G.off_z1(c, gg), i), s1)
      +t2 = EV.EV.vset(t1, U32.add(G.off_z2(c, gg), i), s2)
      WL.set2_use(
        a2 => {EV.EV.view(T.zob_go(p, U32.inc(i), c, gg, s2, a2)) == WL.zobv(p, U32.inc(i), c, gg, s2, t2) : EV.EV.Tr},
        a, U32.add(G.off_z1(c, gg), i), s1, U32.add(G.off_z2(c, gg), i), s2, t, ev,
        b => +eb => +evb =>
          WL.zob_go_view(p, U32.inc(i), c, gg, s2, b, t2, evb))

def WL.fill_zob_depth(+d: Nat, +c: U32, +gg: U32,
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a)) ->
  Arr.Arr.Depth(U32, d, T.fill_zob(c, gg, a)):
  WL.with_arr_view_td(
    Arr.Arr.Depth(U32, d, T.fill_zob(c, gg, a)),
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      WL.dup_use(
        Arr.Arr.Depth(U32, d, T.fill_zob(c, gg, a)),
        b,
        b1 => b2 => +eb1 => +eb2 =>
          +eb1a : {b1 == a : Array<U32>} = Equal.trans(Array<U32>, b1, b, a, eb1, eb)
          +eb2a : {b2 == a : Array<U32>} = Equal.trans(Array<U32>, b2, b, a, eb2, eb)
          +evb1 : {EV.EV.view(b1) == m0 : EV.EV.Tr} =
            Equal.trans(EV.EV.Tr, EV.EV.view(b1), EV.EV.view(a), m0,
              Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b1, a, eb1a),
              Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
          +eview1 = WL.zob_go_view(U32.to_nat(c), 0, c, gg, 12345, b1, m0, evb1)
          +eview2 =
            Equal.trans(EV.EV.Tr,
              EV.EV.view(T.fill_zob(c, gg, b2)),
              EV.EV.view(T.fill_zob(c, gg, b1)),
              WL.zobv(U32.to_nat(c), 0, c, gg, 12345, m0),
              Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(T.fill_zob(c, gg, x)), b2, b1,
                Equal.trans(Array<U32>, b2, b, b1, eb2, Equal.sym(Array<U32>, b1, b, eb1))),
              eview1)
          +ht_zv = WL.zobv_depth(d, U32.to_nat(c), 0, c, gg, 12345, m0, hdm)
          +ht_b2 : EV.EV.TDepth(d, EV.EV.view(T.fill_zob(c, gg, b2))) =
            %Equal.sym(EV.EV.Tr, EV.EV.view(T.fill_zob(c, gg, b2)),
              WL.zobv(U32.to_nat(c), 0, c, gg, 12345, m0), eview2) : EV.EV.TDepth(d, _)
            ht_zv
          +hd_b2 = WL.depth_of_tdepth(d, T.fill_zob(c, gg, b2), ht_b2)
          Arr.Arr.depth_transport(U32, d, T.fill_zob(c, gg, b2), T.fill_zob(c, gg, a),
            Equal.cong(Array<U32>, Array<U32>, x => T.fill_zob(c, gg, x), b2, a, eb2a),
            hd_b2)))

def WL.zobv_frame(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +fuel: Nat, +i: U32, +s: U32, +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t),
    +hle: {Nat.is_le(Nat.add(U32.to_nat(i), fuel), U32.to_nat(c)) == True{} : Bool},
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +hj: {Nat.is_le(U32.to_nat(G.off_cmask(c, gg)), U32.to_nat(j)) == True{} : Bool}) ->
  {EV.EV.vget(WL.zobv(fuel, i, c, gg, s, t), j) == EV.EV.vget(t, j) : U32}:
  match fuel:
    case 0n:
      {==}
    case 1n+p:
      +s1 = U32.add(U32.mul(s, 1103515245), 12345)
      +s2 = U32.add(U32.mul(s1, 1103515245), 12345)
      +z1c = U32.add(G.off_z1(c, gg), i)
      +z2c = U32.add(G.off_z2(c, gg), i)
      +t1 = EV.EV.vset(t, z1c, s1)
      +t2 = EV.EV.vset(t1, z2c, s2)
      +hi_nat : {Nat.is_lt(U32.to_nat(i), U32.to_nat(c)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(U32.to_nat(i), Nat.add(U32.to_nat(i), 1n+p), U32.to_nat(c),
          WL.nat_lt_add_succ(U32.to_nat(i), p), hle)
      +hi = TB.TB.u32_lt_of_nat(i, c, hi_nat)
      +rz1 = WL.z1_range(d, c, gg, hlay, hfit, i, hi)
      +rz2 = WL.z2_range(d, c, gg, hlay, hfit, i, hi)
      +hj_z2 : {Nat.is_le(U32.to_nat(G.off_z2(c, gg)), U32.to_nat(j)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(U32.to_nat(G.off_z2(c, gg)), U32.to_nat(G.off_cmask(c, gg)),
          U32.to_nat(j), WL.off_z2_le_cmask(c, gg, hlay), hj)
      +ne1 = WL.ne_of_cell_lt_bound(z1c, G.off_z2(c, gg), j,
        WL.cr_hi(d, G.off_z1(c, gg), G.off_z2(c, gg), z1c, rz1), hj_z2)
      +ne2 = WL.ne_of_cell_lt_bound(z2c, G.off_cmask(c, gg), j,
        WL.cr_hi(d, G.off_z2(c, gg), G.off_cmask(c, gg), z2c, rz2), hj)
      +hdt1 = EV.EV.tdepth_vset(d, t, z1c, s1, hdt)
      +hdt2 = EV.EV.tdepth_vset(d, t1, z2c, s2, hdt1)
      +e1 = EV.EV.vget_vset_diff(d, t, z1c, j, s1, hdt, hlt_d,
        WL.cr_zf(d, G.off_z1(c, gg), G.off_z2(c, gg), z1c, rz1), hzj, ne1)
      +e2 = EV.EV.vget_vset_diff(d, t1, z2c, j, s2, hdt1, hlt_d,
        WL.cr_zf(d, G.off_z2(c, gg), G.off_cmask(c, gg), z2c, rz2), hzj, ne2)
      +hi_2p31 : {U32.is_lt(i, 2147483648) == True{} : Bool} =
        GL.GL.lt_lt_trans(i, c, 2147483648, hi,
          GL.GL.lt_lt_trans(c, 1073741824, 2147483648, GL.GL.c_lt(c, gg, hlay), {==}))
      +einc : {U32.to_nat(U32.inc(i)) == 1n+U32.to_nat(i) : Nat} =
        WL.u32_inc_succ_nat(i, hi_2p31)
      +eadd_shift : {Nat.add(U32.to_nat(U32.inc(i)), p) == Nat.add(U32.to_nat(i), 1n+p) : Nat} =
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(i)), p), Nat.add(1n+U32.to_nat(i), p),
          Nat.add(U32.to_nat(i), 1n+p),
          Equal.cong(Nat, Nat, z => Nat.add(z, p), U32.to_nat(U32.inc(i)), 1n+U32.to_nat(i), einc),
          Equal.sym(Nat, Nat.add(U32.to_nat(i), 1n+p), 1n+Nat.add(U32.to_nat(i), p),
            NatProof.NatPrf.add_succ(U32.to_nat(i), p)))
      +hle_rec : {Nat.is_le(Nat.add(U32.to_nat(U32.inc(i)), p), U32.to_nat(c)) == True{} : Bool} =
        %Equal.sym(Nat, Nat.add(U32.to_nat(U32.inc(i)), p), Nat.add(U32.to_nat(i), 1n+p), eadd_shift) : {
          Nat.is_le(_, U32.to_nat(c)) == True{} : Bool}
        hle
      +erec = WL.zobv_frame(d, hlt_d, c, gg, hlay, hfit, p, U32.inc(i), s2, t2, hdt2, hle_rec, j, hzj, hj)
      Equal.trans(U32, EV.EV.vget(WL.zobv(p, U32.inc(i), c, gg, s2, t2), j), EV.EV.vget(t2, j), EV.EV.vget(t, j),
        erec, Equal.trans(U32, EV.EV.vget(t2, j), EV.EV.vget(t1, j), EV.EV.vget(t, j), e2, e1))

def WL.fill_zob_preserves_ge_cmask(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +hj: {Nat.is_le(U32.to_nat(G.off_cmask(c, gg)), U32.to_nat(j)) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, a)), j) == EV.EV.vget(EV.EV.view(a), j) : U32}:
  WL.with_arr_view_td(
    {EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, a)), j) == EV.EV.vget(EV.EV.view(a), j) : U32},
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      +evb : {EV.EV.view(b) == m0 : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr, EV.EV.view(b), EV.EV.view(a), m0,
          Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b, a, eb),
          Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
      +eview = WL.zob_go_view(U32.to_nat(c), 0, c, gg, 12345, b, m0, evb)
      +ef = WL.zobv_frame(d, hlt_d, c, gg, hlay, hfit, U32.to_nat(c), 0, 12345, m0, hdm,
        NatProof.Nat.is_le_refl(U32.to_nat(c)), j, hzj, hj)
      +eboth = Equal.trans(U32, EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, b)), j), EV.EV.vget(m0, j),
        EV.EV.vget(EV.EV.view(a), j),
        Equal.trans(U32, EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, b)), j),
          EV.EV.vget(WL.zobv(U32.to_nat(c), 0, c, gg, 12345, m0), j), EV.EV.vget(m0, j),
          Equal.cong(EV.EV.Tr, U32, tr => EV.EV.vget(tr, j),
            EV.EV.view(T.fill_zob(c, gg, b)), WL.zobv(U32.to_nat(c), 0, c, gg, 12345, m0), eview),
          ef),
        Equal.cong(EV.EV.Tr, U32, tr => EV.EV.vget(tr, j), m0, EV.EV.view(a), em0))
      %eb : {EV.EV.vget(EV.EV.view(T.zob_go(U32.to_nat(c), 0, c, gg, 12345, _)), j)
             == EV.EV.vget(EV.EV.view(a), j) : U32}
      eboth)

def WL.fill_zob_preserves_gpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +g: U32, +hg: {U32.is_lt(g, gg) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, a)), U32.add(G.off_gpack(c, gg), g))
   == EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g)) : U32}:
  +j = U32.add(G.off_gpack(c, gg), g)
  +rg = WL.gpack_range(d, c, gg, hlay, hfit, g, hg)
  +hzj = WL.cr_zf(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rg)
  +hlo = WL.cr_lo(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rg)
  +hj = NatProof.Nat.is_le_trans(U32.to_nat(G.off_cmask(c, gg)), U32.to_nat(G.off_gpack(c, gg)),
    U32.to_nat(j), WL.off_cmask_le_gpack(c, gg, hlay), hlo)
  WL.fill_zob_preserves_ge_cmask(d, hlt_d, c, gg, hlay, hfit, a, hd, j, hzj, hj)

def WL.fill_zob_preserves_cpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +i: U32, +hi: {U32.is_lt(i, c) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, a)), U32.add(G.off_cpack(c, gg), i))
   == EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i)) : U32}:
  +j = U32.add(G.off_cpack(c, gg), i)
  +rc = WL.cpack_range(d, c, gg, hlay, hfit, i, hi)
  +hzj = WL.cr_zf(d, G.off_cpack(c, gg), G.off_gcls(c, gg), j, rc)
  +hlo = WL.cr_lo(d, G.off_cpack(c, gg), G.off_gcls(c, gg), j, rc)
  +hj = NatProof.Nat.is_le_trans(U32.to_nat(G.off_cmask(c, gg)), U32.to_nat(G.off_cpack(c, gg)),
    U32.to_nat(j), WL.off_cmask_le_cpack(c, gg, hlay), hlo)
  WL.fill_zob_preserves_ge_cmask(d, hlt_d, c, gg, hlay, hfit, a, hd, j, hzj, hj)

# T.fill_hh_init: view, depth, and frame for j < off_hh.
def WL.hhiv(+fuel: Nat, +i: U32, +base: U32, +t: EV.EV.Tr) -> EV.EV.Tr:
  match fuel:
    case 0n:
      t
    case 1n+p:
      WL.hhiv(p, U32.inc(i), base, EV.EV.vset(t, U32.add(base, i), 4294967295))

def WL.hhiv_depth(+d: Nat, +fuel: Nat, +i: U32, +base: U32,
    +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, WL.hhiv(fuel, i, base, t)):
  match fuel:
    case 0n:
      hdt
    case 1n+p:
      +t1 = EV.EV.vset(t, U32.add(base, i), 4294967295)
      +h1 = EV.EV.tdepth_vset(d, t, U32.add(base, i), 4294967295, hdt)
      WL.hhiv_depth(d, p, U32.inc(i), base, t1, h1)

def WL.hh_init_view(+fuel: Nat, +i: U32, +base: U32,
    a: Array<U32>, +t: EV.EV.Tr, +ev: {EV.EV.view(a) == t : EV.EV.Tr}) ->
  {EV.EV.view(T.hh_init(fuel, i, base, a)) == WL.hhiv(fuel, i, base, t) : EV.EV.Tr}:
  match fuel:
    case 0n:
      ev
    case 1n+p:
      +t1 = EV.EV.vset(t, U32.add(base, i), 4294967295)
      TB.TB.set_use(
        a2 => {EV.EV.view(T.hh_init(p, U32.inc(i), base, a2)) == WL.hhiv(p, U32.inc(i), base, t1) : EV.EV.Tr},
        a, U32.add(base, i), 4294967295, t, ev,
        b => +eb => +evb =>
          WL.hh_init_view(p, U32.inc(i), base, b, t1, evb))

def WL.fill_hh_init_depth_n(+d: Nat, +c: U32, +gg: U32, +n: U32,
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a)) ->
  Arr.Arr.Depth(U32, d, T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a)):
  WL.with_arr_view_td(
    Arr.Arr.Depth(U32, d, T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a)),
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      WL.dup_use(
        Arr.Arr.Depth(U32, d, T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a)),
        b,
        b1 => b2 => +eb1 => +eb2 =>
          +eb1a : {b1 == a : Array<U32>} = Equal.trans(Array<U32>, b1, b, a, eb1, eb)
          +eb2a : {b2 == a : Array<U32>} = Equal.trans(Array<U32>, b2, b, a, eb2, eb)
          +evb1 : {EV.EV.view(b1) == m0 : EV.EV.Tr} =
            Equal.trans(EV.EV.Tr, EV.EV.view(b1), EV.EV.view(a), m0,
              Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b1, a, eb1a),
              Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
          +eview1 = WL.hh_init_view(U32.to_nat(n), 0, G.off_hh(c, gg), b1, m0, evb1)
          +eview2 =
            Equal.trans(EV.EV.Tr,
              EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), b2)),
              EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), b1)),
              WL.hhiv(U32.to_nat(n), 0, G.off_hh(c, gg), m0),
              Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), x)), b2, b1,
                Equal.trans(Array<U32>, b2, b, b1, eb2, Equal.sym(Array<U32>, b1, b, eb1))),
              eview1)
          +ht_hv = WL.hhiv_depth(d, U32.to_nat(n), 0, G.off_hh(c, gg), m0, hdm)
          +ht_b2 : EV.EV.TDepth(d, EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), b2))) =
            %Equal.sym(EV.EV.Tr, EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), b2)),
              WL.hhiv(U32.to_nat(n), 0, G.off_hh(c, gg), m0), eview2) : EV.EV.TDepth(d, _)
            ht_hv
          +hd_b2 = WL.depth_of_tdepth(d, T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), b2), ht_b2)
          Arr.Arr.depth_transport(U32, d,
            T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), b2),
            T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a),
            Equal.cong(Array<U32>, Array<U32>, x => T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), x), b2, a, eb2a),
            hd_b2)))

def WL.u32_lt_le_trans(+a: U32, +b: U32, +c: U32,
    +hab: {U32.is_lt(a, b) == True{} : Bool},
    +hbc: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  +han : {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{},
      Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_lt_nat(a, b)), hab)
  +hbn : {Nat.is_le(U32.to_nat(b), U32.to_nat(c)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(U32.to_nat(b), U32.to_nat(c)), U32.is_le(b, c), True{},
      Equal.sym(Bool, U32.is_le(b, c), Nat.is_le(U32.to_nat(b), U32.to_nat(c)), FU.FU.u32_is_le_nat(b, c)), hbc)
  TB.TB.u32_lt_of_nat(a, c, NatProof.Nat.is_lt_le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), han, hbn))

def WL.hhiv_frame(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_le(n, G.hh_size()) == True{} : Bool},
    +fuel: Nat, +i: U32, +t: EV.EV.Tr, +hdt: EV.EV.TDepth(d, t),
    +hle: {Nat.is_le(Nat.add(U32.to_nat(i), fuel), U32.to_nat(n)) == True{} : Bool},
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +hj: {Nat.is_lt(U32.to_nat(j), U32.to_nat(G.off_hh(c, gg))) == True{} : Bool}) ->
  {EV.EV.vget(WL.hhiv(fuel, i, G.off_hh(c, gg), t), j) == EV.EV.vget(t, j) : U32}:
  match fuel:
    case 0n:
      {==}
    case 1n+p:
      +cell = U32.add(G.off_hh(c, gg), i)
      +t1 = EV.EV.vset(t, cell, 4294967295)
      +hi_n_nat : {Nat.is_lt(U32.to_nat(i), U32.to_nat(n)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(U32.to_nat(i), Nat.add(U32.to_nat(i), 1n+p), U32.to_nat(n),
          WL.nat_lt_add_succ(U32.to_nat(i), p), hle)
      +hi_n = TB.TB.u32_lt_of_nat(i, n, hi_n_nat)
      +hi = WL.u32_lt_le_trans(i, n, G.hh_size(), hi_n, hn)
      +rh = WL.hh_range(d, c, gg, hlay, hfit, i, hi)
      +ne = WL.ne_of_bound_le_cell(cell, G.off_hh(c, gg), j,
        hj, WL.cr_lo(d, G.off_hh(c, gg), G.off_cap(c, gg), cell, rh))
      +hdt1 = EV.EV.tdepth_vset(d, t, cell, 4294967295, hdt)
      +e1 = EV.EV.vget_vset_diff(d, t, cell, j, 4294967295, hdt, hlt_d,
        WL.cr_zf(d, G.off_hh(c, gg), G.off_cap(c, gg), cell, rh), hzj, ne)
      +hi_2p31 : {U32.is_lt(i, 2147483648) == True{} : Bool} =
        GL.GL.lt_lt_trans(i, G.hh_size(), 2147483648, hi, {==})
      +einc : {U32.to_nat(U32.inc(i)) == 1n+U32.to_nat(i) : Nat} =
        WL.u32_inc_succ_nat(i, hi_2p31)
      +eadd_shift : {Nat.add(U32.to_nat(U32.inc(i)), p) == Nat.add(U32.to_nat(i), 1n+p) : Nat} =
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(i)), p), Nat.add(1n+U32.to_nat(i), p),
          Nat.add(U32.to_nat(i), 1n+p),
          Equal.cong(Nat, Nat, z => Nat.add(z, p), U32.to_nat(U32.inc(i)), 1n+U32.to_nat(i), einc),
          Equal.sym(Nat, Nat.add(U32.to_nat(i), 1n+p), 1n+Nat.add(U32.to_nat(i), p),
            NatProof.NatPrf.add_succ(U32.to_nat(i), p)))
      +hle_rec : {Nat.is_le(Nat.add(U32.to_nat(U32.inc(i)), p), U32.to_nat(n)) == True{} : Bool} =
        %Equal.sym(Nat, Nat.add(U32.to_nat(U32.inc(i)), p), Nat.add(U32.to_nat(i), 1n+p), eadd_shift) : {
          Nat.is_le(_, U32.to_nat(n)) == True{} : Bool}
        hle
      +erec = WL.hhiv_frame(d, hlt_d, c, gg, hlay, hfit, n, hn, p, U32.inc(i), t1, hdt1, hle_rec, j, hzj, hj)
      Equal.trans(U32, EV.EV.vget(WL.hhiv(p, U32.inc(i), G.off_hh(c, gg), t1), j),
        EV.EV.vget(t1, j), EV.EV.vget(t, j), erec, e1)

def WL.fill_hh_init_preserves_lt_hh_n(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_le(n, G.hh_size()) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +hj: {Nat.is_lt(U32.to_nat(j), U32.to_nat(G.off_hh(c, gg))) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a)), j) == EV.EV.vget(EV.EV.view(a), j) : U32}:
  WL.with_arr_view_td(
    {EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a)), j) == EV.EV.vget(EV.EV.view(a), j) : U32},
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      +evb : {EV.EV.view(b) == m0 : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr, EV.EV.view(b), EV.EV.view(a), m0,
          Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b, a, eb),
          Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
      +eview = WL.hh_init_view(U32.to_nat(n), 0, G.off_hh(c, gg), b, m0, evb)
      +ef = WL.hhiv_frame(d, hlt_d, c, gg, hlay, hfit, n, hn, U32.to_nat(n), 0, m0, hdm,
        NatProof.Nat.is_le_refl(U32.to_nat(n)), j, hzj, hj)
      +eboth = Equal.trans(U32, EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), b)), j), EV.EV.vget(m0, j),
        EV.EV.vget(EV.EV.view(a), j),
        Equal.trans(U32, EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), b)), j),
          EV.EV.vget(WL.hhiv(U32.to_nat(n), 0, G.off_hh(c, gg), m0), j), EV.EV.vget(m0, j),
          Equal.cong(EV.EV.Tr, U32, tr => EV.EV.vget(tr, j),
            EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), b)), WL.hhiv(U32.to_nat(n), 0, G.off_hh(c, gg), m0), eview),
          ef),
        Equal.cong(EV.EV.Tr, U32, tr => EV.EV.vget(tr, j), m0, EV.EV.view(a), em0))
      %eb : {EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), _)), j)
             == EV.EV.vget(EV.EV.view(a), j) : U32}
      eboth)

def WL.fill_hh_init_preserves_gpack_n(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_le(n, G.hh_size()) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +g: U32, +hg: {U32.is_lt(g, gg) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a)), U32.add(G.off_gpack(c, gg), g))
   == EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g)) : U32}:
  +j = U32.add(G.off_gpack(c, gg), g)
  +rg = WL.gpack_range(d, c, gg, hlay, hfit, g, hg)
  +hzj = WL.cr_zf(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rg)
  +hhi = WL.cr_hi(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rg)
  +hcp_hh = NatProof.Nat.is_le_trans(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(G.off_gcls(c, gg)),
    U32.to_nat(G.off_hh(c, gg)), WL.off_cpack_le_gcls(c, gg, hlay), WL.off_gcls_le_hh(c, gg, hlay))
  +hj = NatProof.Nat.is_lt_le_trans(U32.to_nat(j), U32.to_nat(G.off_cpack(c, gg)),
    U32.to_nat(G.off_hh(c, gg)), hhi, hcp_hh)
  WL.fill_hh_init_preserves_lt_hh_n(d, hlt_d, c, gg, hlay, hfit, n, hn, a, hd, j, hzj, hj)

def WL.fill_hh_init_preserves_cpack_n(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_le(n, G.hh_size()) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +i: U32, +hi: {U32.is_lt(i, c) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a)), U32.add(G.off_cpack(c, gg), i))
   == EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i)) : U32}:
  +j = U32.add(G.off_cpack(c, gg), i)
  +rc = WL.cpack_range(d, c, gg, hlay, hfit, i, hi)
  +hzj = WL.cr_zf(d, G.off_cpack(c, gg), G.off_gcls(c, gg), j, rc)
  +hhi = WL.cr_hi(d, G.off_cpack(c, gg), G.off_gcls(c, gg), j, rc)
  +hj = NatProof.Nat.is_lt_le_trans(U32.to_nat(j), U32.to_nat(G.off_gcls(c, gg)),
    U32.to_nat(G.off_hh(c, gg)), hhi, WL.off_gcls_le_hh(c, gg, hlay))
  WL.fill_hh_init_preserves_lt_hh_n(d, hlt_d, c, gg, hlay, hfit, n, hn, a, hd, j, hzj, hj)

# T.fill_hh: phase enum, view, depth, and frame for j < off_hh.
type WL.HhPh is Data:
  HhP0{}
  HhP1{}
  HhP2{}
  HhP3{}

def WL.hh_ph_u32(+ph: WL.HhPh) -> U32:
  match ph:
    case HhP0{}:
      0
    case HhP1{}:
      1
    case HhP2{}:
      2
    case HhP3{}:
      3

def WL.hh_ph_sel(b: Bool, +t: WL.HhPh, +f: WL.HhPh) -> WL.HhPh:
  match b:
    case True{}:
      t
    case False{}:
      f

def WL.pick_u32(b: Bool, +t: U32, +f: U32) -> U32:
  match b:
    case True{}:
      t
    case False{}:
      f

def WL.sel_eq01_go(b: Bool, +x: U32, +y: U32, +eb: {U32.is_eq(x, y) == b : Bool},
    +u1: U32, +u2: U32) ->
  {A.sel(A.eq01(x, y), u1, u2) == WL.pick_u32(b, u1, u2) : U32}:
  match b:
    case True{}:
      Equal.trans(U32, A.sel(A.eq01(x, y), u1, u2), A.sel(1, u1, u2), u1,
        Equal.cong(U32, U32, q => A.sel(q, u1, u2), A.eq01(x, y), 1,
          Equal.trans(U32, A.eq01(x, y), FA.FA.b01(U32.is_eq(x, y)), 1,
            FA.FA.eq01_eq(x, y), Equal.cong(Bool, U32, q => FA.FA.b01(q), U32.is_eq(x, y), True{}, eb))),
        FA.FA.sel_true(u1, u2))
    case False{}:
      Equal.trans(U32, A.sel(A.eq01(x, y), u1, u2), A.sel(0, u1, u2), u2,
        Equal.cong(U32, U32, q => A.sel(q, u1, u2), A.eq01(x, y), 0,
          Equal.trans(U32, A.eq01(x, y), FA.FA.b01(U32.is_eq(x, y)), 0,
            FA.FA.eq01_eq(x, y), Equal.cong(Bool, U32, q => FA.FA.b01(q), U32.is_eq(x, y), False{}, eb))),
        FA.FA.sel_false(u1, u2))

def WL.hh_pick_u32(b: Bool, +t: WL.HhPh, +f: WL.HhPh) ->
  {WL.pick_u32(b, WL.hh_ph_u32(t), WL.hh_ph_u32(f)) == WL.hh_ph_u32(WL.hh_ph_sel(b, t, f)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def WL.hh_sel_eq(+x: U32, +y: U32, +t: WL.HhPh, +f: WL.HhPh) ->
  {A.sel(A.eq01(x, y), WL.hh_ph_u32(t), WL.hh_ph_u32(f))
   == WL.hh_ph_u32(WL.hh_ph_sel(U32.is_eq(x, y), t, f)) : U32}:
  Equal.trans(U32,
    A.sel(A.eq01(x, y), WL.hh_ph_u32(t), WL.hh_ph_u32(f)),
    WL.pick_u32(U32.is_eq(x, y), WL.hh_ph_u32(t), WL.hh_ph_u32(f)),
    WL.hh_ph_u32(WL.hh_ph_sel(U32.is_eq(x, y), t, f)),
    WL.sel_eq01_go(U32.is_eq(x, y), x, y, {==}, WL.hh_ph_u32(t), WL.hh_ph_u32(f)),
    WL.hh_pick_u32(U32.is_eq(x, y), t, f))

def WL.hhv(+fuel: Nat, +ph: WL.HhPh, +g: U32, +pos: U32, +key: U32, +c: U32, +gg: U32,
    +t: EV.EV.Tr, +v: U32) -> EV.EV.Tr:
  match fuel:
    case 0n:
      t
    case 1n+p:
      match ph:
        case HhP0{}:
          +h = T.hhash(v)
          +v2 = EV.EV.vget(t, U32.add(G.off_hh(c, gg), U32.mul(2, h)))
          WL.hhv(p, HhP1{}, g, h, v, c, gg, t, v2)
        case HhP1{}:
          +empty = A.eq01(v, 4294967295)
          +pos2 = U32.and(U32.inc(pos), 65535)
          +idx = A.sel(empty, U32.add(G.off_gpack(c, gg), g),
                       U32.add(G.off_hh(c, gg), U32.mul(2, pos2)))
          +v2 = EV.EV.vget(t, idx)
          WL.hhv(p, WL.hh_ph_sel(U32.is_eq(v, 4294967295), HhP2{}, HhP1{}),
            g, A.sel(empty, pos, pos2), key, c, gg, t, v2)
        case HhP2{}:
          +g2 = U32.inc(g)
          +widx = U32.add(G.off_hh(c, gg), U32.mul(2, pos))
          +t3 = EV.EV.vset(t, widx, key)
          +t4 = EV.EV.vset(t3, U32.inc(widx), g)
          +stop = A.eq01(g2, gg)
          +v2 = EV.EV.vget(t4, U32.add(G.off_gpack(c, gg), A.sel(stop, 0, g2)))
          WL.hhv(p, WL.hh_ph_sel(U32.is_eq(g2, gg), HhP3{}, HhP0{}), g2, 0, 0, c, gg, t4, v2)
        case HhP3{}:
          t

def WL.hhv_depth(+d: Nat, +fuel: Nat, +ph: WL.HhPh, +g: U32, +pos: U32, +key: U32, +c: U32, +gg: U32,
    +t: EV.EV.Tr, +v: U32, +hdt: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, WL.hhv(fuel, ph, g, pos, key, c, gg, t, v)):
  match fuel:
    case 0n:
      hdt
    case 1n+p:
      match ph:
        case HhP0{}:
          +h = T.hhash(v)
          +v2 = EV.EV.vget(t, U32.add(G.off_hh(c, gg), U32.mul(2, h)))
          WL.hhv_depth(d, p, HhP1{}, g, h, v, c, gg, t, v2, hdt)
        case HhP1{}:
          +empty = A.eq01(v, 4294967295)
          +pos2 = U32.and(U32.inc(pos), 65535)
          +idx = A.sel(empty, U32.add(G.off_gpack(c, gg), g),
                       U32.add(G.off_hh(c, gg), U32.mul(2, pos2)))
          +v2 = EV.EV.vget(t, idx)
          WL.hhv_depth(d, p, WL.hh_ph_sel(U32.is_eq(v, 4294967295), HhP2{}, HhP1{}),
            g, A.sel(empty, pos, pos2), key, c, gg, t, v2, hdt)
        case HhP2{}:
          +g2 = U32.inc(g)
          +widx = U32.add(G.off_hh(c, gg), U32.mul(2, pos))
          +t3 = EV.EV.vset(t, widx, key)
          +t4 = EV.EV.vset(t3, U32.inc(widx), g)
          +stop = A.eq01(g2, gg)
          +v2 = EV.EV.vget(t4, U32.add(G.off_gpack(c, gg), A.sel(stop, 0, g2)))
          +h3 = EV.EV.tdepth_vset(d, t, widx, key, hdt)
          +h4 = EV.EV.tdepth_vset(d, t3, U32.inc(widx), g, h3)
          WL.hhv_depth(d, p, WL.hh_ph_sel(U32.is_eq(g2, gg), HhP3{}, HhP0{}), g2, 0, 0, c, gg, t4, v2, h4)
        case HhP3{}:
          hdt

def WL.hh_go_view(+fuel: Nat, +ph: WL.HhPh, +g: U32, +pos: U32, +key: U32, +c: U32, +gg: U32,
    a: Array<U32>, +v: U32, +t: EV.EV.Tr, +ev: {EV.EV.view(a) == t : EV.EV.Tr}) ->
  {EV.EV.view(T.hh_go(fuel, WL.hh_ph_u32(ph), g, pos, key, c, gg, (a, v)))
   == WL.hhv(fuel, ph, g, pos, key, c, gg, t, v) : EV.EV.Tr}:
  match fuel:
    case 0n:
      ev
    case 1n+p:
      match ph:
        case HhP0{}:
          +h = T.hhash(v)
          +ridx = U32.add(G.off_hh(c, gg), U32.mul(2, h))
          TB.TB.read_use(
            r => {EV.EV.view(T.hh_go(p, 1, g, h, v, c, gg, r))
                  == WL.hhv(p, HhP1{}, g, h, v, c, gg, t, EV.EV.vget(t, ridx)) : EV.EV.Tr},
            a, ridx, t, ev,
            a3 => +w => +er => +eva3 => +ew =>
              %ew : {EV.EV.view(T.hh_go(p, 1, g, h, v, c, gg, (a3, w)))
                     == WL.hhv(p, HhP1{}, g, h, v, c, gg, t, _) : EV.EV.Tr}
              WL.hh_go_view(p, HhP1{}, g, h, v, c, gg, a3, w, t, eva3))
        case HhP1{}:
          +empty = A.eq01(v, 4294967295)
          +pos2 = U32.and(U32.inc(pos), 65535)
          +idx = A.sel(empty, U32.add(G.off_gpack(c, gg), g),
                       U32.add(G.off_hh(c, gg), U32.mul(2, pos2)))
          +ph2 = WL.hh_ph_sel(U32.is_eq(v, 4294967295), HhP2{}, HhP1{})
          +eph : {A.sel(empty, 2, 1) == WL.hh_ph_u32(ph2) : U32} =
            WL.hh_sel_eq(v, 4294967295, HhP2{}, HhP1{})
          TB.TB.read_use(
            r => {EV.EV.view(T.hh_go(p, A.sel(empty, 2, 1), g, A.sel(empty, pos, pos2), key, c, gg, r))
                  == WL.hhv(p, ph2, g, A.sel(empty, pos, pos2), key, c, gg, t, EV.EV.vget(t, idx)) : EV.EV.Tr},
            a, idx, t, ev,
            a3 => +w => +er => +eva3 => +ew =>
              %ew : {EV.EV.view(T.hh_go(p, A.sel(empty, 2, 1), g, A.sel(empty, pos, pos2), key, c, gg, (a3, w)))
                     == WL.hhv(p, ph2, g, A.sel(empty, pos, pos2), key, c, gg, t, _) : EV.EV.Tr}
              %Equal.sym(U32, A.sel(empty, 2, 1), WL.hh_ph_u32(ph2), eph) : {
                EV.EV.view(T.hh_go(p, _, g, A.sel(empty, pos, pos2), key, c, gg, (a3, w)))
                == WL.hhv(p, ph2, g, A.sel(empty, pos, pos2), key, c, gg, t, w) : EV.EV.Tr}
              WL.hh_go_view(p, ph2, g, A.sel(empty, pos, pos2), key, c, gg, a3, w, t, eva3))
        case HhP2{}:
          +g2 = U32.inc(g)
          +widx = U32.add(G.off_hh(c, gg), U32.mul(2, pos))
          +stop = A.eq01(g2, gg)
          +ridx = U32.add(G.off_gpack(c, gg), A.sel(stop, 0, g2))
          +t3 = EV.EV.vset(t, widx, key)
          +t4 = EV.EV.vset(t3, U32.inc(widx), g)
          +ph2 = WL.hh_ph_sel(U32.is_eq(g2, gg), HhP3{}, HhP0{})
          +eph : {A.sel(stop, 3, 0) == WL.hh_ph_u32(ph2) : U32} =
            WL.hh_sel_eq(g2, gg, HhP3{}, HhP0{})
          WL.set2_use(
            a4 => {EV.EV.view(T.hh_go(p, A.sel(stop, 3, 0), g2, 0, 0, c, gg, Array.get(U32, a4, ridx)))
                   == WL.hhv(p, ph2, g2, 0, 0, c, gg, t4, EV.EV.vget(t4, ridx)) : EV.EV.Tr},
            a, widx, key, U32.inc(widx), g, t, ev,
            b => +eb => +evb =>
              TB.TB.read_use(
                r => {EV.EV.view(T.hh_go(p, A.sel(stop, 3, 0), g2, 0, 0, c, gg, r))
                      == WL.hhv(p, ph2, g2, 0, 0, c, gg, t4, EV.EV.vget(t4, ridx)) : EV.EV.Tr},
                b, ridx, t4, evb,
                a5 => +w => +er => +eva5 => +ew =>
                  %ew : {EV.EV.view(T.hh_go(p, A.sel(stop, 3, 0), g2, 0, 0, c, gg, (a5, w)))
                         == WL.hhv(p, ph2, g2, 0, 0, c, gg, t4, _) : EV.EV.Tr}
                  %Equal.sym(U32, A.sel(stop, 3, 0), WL.hh_ph_u32(ph2), eph) : {
                    EV.EV.view(T.hh_go(p, _, g2, 0, 0, c, gg, (a5, w)))
                    == WL.hhv(p, ph2, g2, 0, 0, c, gg, t4, w) : EV.EV.Tr}
                  WL.hh_go_view(p, ph2, g2, 0, 0, c, gg, a5, w, t4, eva5)))
        case HhP3{}:
          ev

def WL.fill_hh_view(+c: U32, +gg: U32, a: Array<U32>, +t: EV.EV.Tr,
    +ev: {EV.EV.view(a) == t : EV.EV.Tr}) ->
  {EV.EV.view(T.fill_hh(c, gg, a))
   == WL.hhv(Nat.add(Nat.mul(U32.to_nat(gg), 32n), 64n), HhP0{}, 0, 0, 0, c, gg,
             t, EV.EV.vget(t, U32.add(G.off_gpack(c, gg), 0))) : EV.EV.Tr}:
  +fuel = Nat.add(Nat.mul(U32.to_nat(gg), 32n), 64n)
  +ridx = U32.add(G.off_gpack(c, gg), 0)
  TB.TB.read_use(
    r => {EV.EV.view(T.hh_go(fuel, 0, 0, 0, 0, c, gg, r))
          == WL.hhv(fuel, HhP0{}, 0, 0, 0, c, gg, t, EV.EV.vget(t, ridx)) : EV.EV.Tr},
    a, ridx, t, ev,
    a3 => +w => +er => +eva3 => +ew =>
      %ew : {EV.EV.view(T.hh_go(fuel, 0, 0, 0, 0, c, gg, (a3, w)))
             == WL.hhv(fuel, HhP0{}, 0, 0, 0, c, gg, t, _) : EV.EV.Tr}
      WL.hh_go_view(fuel, HhP0{}, 0, 0, 0, c, gg, a3, w, t, eva3))

def WL.fill_hh_depth(+d: Nat, +c: U32, +gg: U32,
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a)) ->
  Arr.Arr.Depth(U32, d, T.fill_hh(c, gg, a)):
  +fuel = Nat.add(Nat.mul(U32.to_nat(gg), 32n), 64n)
  WL.with_arr_view_td(
    Arr.Arr.Depth(U32, d, T.fill_hh(c, gg, a)),
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      WL.dup_use(
        Arr.Arr.Depth(U32, d, T.fill_hh(c, gg, a)),
        b,
        b1 => b2 => +eb1 => +eb2 =>
          +eb1a : {b1 == a : Array<U32>} = Equal.trans(Array<U32>, b1, b, a, eb1, eb)
          +eb2a : {b2 == a : Array<U32>} = Equal.trans(Array<U32>, b2, b, a, eb2, eb)
          +evb1 : {EV.EV.view(b1) == m0 : EV.EV.Tr} =
            Equal.trans(EV.EV.Tr, EV.EV.view(b1), EV.EV.view(a), m0,
              Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b1, a, eb1a),
              Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
          +eview1 = WL.fill_hh_view(c, gg, b1, m0, evb1)
          +eview2 =
            Equal.trans(EV.EV.Tr,
              EV.EV.view(T.fill_hh(c, gg, b2)),
              EV.EV.view(T.fill_hh(c, gg, b1)),
              WL.hhv(fuel, HhP0{}, 0, 0, 0, c, gg, m0, EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), 0))),
              Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(T.fill_hh(c, gg, x)), b2, b1,
                Equal.trans(Array<U32>, b2, b, b1, eb2, Equal.sym(Array<U32>, b1, b, eb1))),
              eview1)
          +ht_hv = WL.hhv_depth(d, fuel, HhP0{}, 0, 0, 0, c, gg, m0, EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), 0)), hdm)
          +ht_b2 : EV.EV.TDepth(d, EV.EV.view(T.fill_hh(c, gg, b2))) =
            %Equal.sym(EV.EV.Tr, EV.EV.view(T.fill_hh(c, gg, b2)),
              WL.hhv(fuel, HhP0{}, 0, 0, 0, c, gg, m0, EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), 0))), eview2) : EV.EV.TDepth(d, _)
            ht_hv
          +hd_b2 = WL.depth_of_tdepth(d, T.fill_hh(c, gg, b2), ht_b2)
          Arr.Arr.depth_transport(U32, d, T.fill_hh(c, gg, b2), T.fill_hh(c, gg, a),
            Equal.cong(Array<U32>, Array<U32>, x => T.fill_hh(c, gg, x), b2, a, eb2a),
            hd_b2)))

def WL.sel_zf16_split(+v: U32, +pos: U32, +pos2: U32,
    +hp1: {Arr.Arr.u32_zero_from(16n, pos) == True{} : Bool},
    +hp2: {Arr.Arr.u32_zero_from(16n, pos2) == True{} : Bool},
    +b: Bool, +eqb: {U32.is_eq(v, 4294967295) == b : Bool}) ->
  {Arr.Arr.u32_zero_from(16n, A.sel(A.eq01(v, 4294967295), pos, pos2)) == True{} : Bool}:
  match b eqb:
    case True{} eqb2:
      +esel : {A.sel(A.eq01(v, 4294967295), pos, pos2) == pos : U32} =
        Equal.trans(U32,
          A.sel(A.eq01(v, 4294967295), pos, pos2),
          A.sel(1, pos, pos2), pos,
          Equal.cong(U32, U32, q => A.sel(q, pos, pos2), A.eq01(v, 4294967295), 1,
            Equal.trans(U32, A.eq01(v, 4294967295), FA.FA.b01(U32.is_eq(v, 4294967295)), 1,
              FA.FA.eq01_eq(v, 4294967295), Equal.cong(Bool, U32, q => FA.FA.b01(q), U32.is_eq(v, 4294967295), True{}, eqb2))),
          FA.FA.sel_true(pos, pos2))
      %Equal.sym(U32, A.sel(A.eq01(v, 4294967295), pos, pos2), pos, esel) : {
        Arr.Arr.u32_zero_from(16n, _) == True{} : Bool}
      hp1
    case False{} eqb2:
      +esel : {A.sel(A.eq01(v, 4294967295), pos, pos2) == pos2 : U32} =
        Equal.trans(U32,
          A.sel(A.eq01(v, 4294967295), pos, pos2),
          A.sel(0, pos, pos2), pos2,
          Equal.cong(U32, U32, q => A.sel(q, pos, pos2), A.eq01(v, 4294967295), 0,
            Equal.trans(U32, A.eq01(v, 4294967295), FA.FA.b01(U32.is_eq(v, 4294967295)), 0,
              FA.FA.eq01_eq(v, 4294967295), Equal.cong(Bool, U32, q => FA.FA.b01(q), U32.is_eq(v, 4294967295), False{}, eqb2))),
          FA.FA.sel_false(pos, pos2))
      %Equal.sym(U32, A.sel(A.eq01(v, 4294967295), pos, pos2), pos2, esel) : {
        Arr.Arr.u32_zero_from(16n, _) == True{} : Bool}
      hp2

def WL.sel_zf16(+v: U32, +pos: U32, +pos2: U32,
    +hp1: {Arr.Arr.u32_zero_from(16n, pos) == True{} : Bool},
    +hp2: {Arr.Arr.u32_zero_from(16n, pos2) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(16n, A.sel(A.eq01(v, 4294967295), pos, pos2)) == True{} : Bool}:
  WL.sel_zf16_split(v, pos, pos2, hp1, hp2, U32.is_eq(v, 4294967295), {==})

def WL.hh_widx1_eq(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +pos: U32, +hpos: {Arr.Arr.u32_zero_from(16n, pos) == True{} : Bool}) ->
  {U32.inc(U32.add(G.off_hh(c, gg), U32.mul(2, pos)))
   == U32.add(G.off_hh(c, gg), U32.inc(U32.mul(2, pos))) : U32}:
  +m2 = U32.mul(2, pos)
  +hm2 = WL.u32_lt_131072_mul2(pos, hpos)
  +hm2_2p31 = GL.GL.lt_lt_trans(m2, G.hh_size(), 2147483648, hm2, {==})
  +ehh_2p31 = GL.GL.lt_lt_trans(G.off_hh(c, gg), 1073741824, 2147483648, GL.GL.off_hh_lt(c, gg, hlay), {==})
  +ehh_nat = GL.GL.off_hh_nat(c, gg, hlay)
  +hm2_nat = WL.u32_lt_to_nat_lt(m2, G.hh_size(), hm2)
  +hcap_2p30 = WL.u32_lt_to_nat_lt(G.off_cap(c, gg), 1073741824, GL.GL.off_cap_lt(c, gg, hlay))
  +widx_lt_cap_nat : {Nat.is_lt(U32.to_nat(U32.add(G.off_hh(c, gg), m2)), U32.to_nat(G.off_cap(c, gg))) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(U32.add(G.off_hh(c, gg), m2)),
      Nat.add(U32.to_nat(G.off_hh(c, gg)), U32.to_nat(m2)),
      FU.FU.u32_add_nat(G.off_hh(c, gg), m2, ehh_2p31, hm2_2p31)) : {
      Nat.is_lt(_, U32.to_nat(G.off_cap(c, gg))) == True{} : Bool}
    %Equal.sym(Nat, U32.to_nat(G.off_cap(c, gg)),
      Nat.add(U32.to_nat(G.off_hh(c, gg)), U32.to_nat(G.hh_size())), ehh_nat) : {
      Nat.is_lt(Nat.add(U32.to_nat(G.off_hh(c, gg)), U32.to_nat(m2)), _) == True{} : Bool}
    FT.FT.nat_lt_add_l(U32.to_nat(m2), U32.to_nat(G.hh_size()), U32.to_nat(G.off_hh(c, gg)), hm2_nat)
  +widx_lt_2p31 : {U32.is_lt(U32.add(G.off_hh(c, gg), m2), 2147483648) == True{} : Bool} =
    GL.GL.lt_lt_trans(U32.add(G.off_hh(c, gg), m2), G.off_cap(c, gg), 2147483648,
      TB.TB.u32_lt_of_nat(U32.add(G.off_hh(c, gg), m2), G.off_cap(c, gg), widx_lt_cap_nat),
      GL.GL.lt_lt_trans(G.off_cap(c, gg), 1073741824, 2147483648, GL.GL.off_cap_lt(c, gg, hlay), {==}))
  +elhs : {U32.to_nat(U32.inc(U32.add(G.off_hh(c, gg), m2)))
           == Nat.add(Nat.add(U32.to_nat(G.off_hh(c, gg)), U32.to_nat(m2)), 1n) : Nat} =
    Equal.trans(Nat,
      U32.to_nat(U32.inc(U32.add(G.off_hh(c, gg), m2))),
      Nat.add(U32.to_nat(U32.add(G.off_hh(c, gg), m2)), 1n),
      Nat.add(Nat.add(U32.to_nat(G.off_hh(c, gg)), U32.to_nat(m2)), 1n),
      WL.u32_inc_nat(U32.add(G.off_hh(c, gg), m2), widx_lt_2p31),
      Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
        U32.to_nat(U32.add(G.off_hh(c, gg), m2)),
        Nat.add(U32.to_nat(G.off_hh(c, gg)), U32.to_nat(m2)),
        FU.FU.u32_add_nat(G.off_hh(c, gg), m2, ehh_2p31, hm2_2p31)))
  +hm21_2p31 : {U32.is_lt(U32.inc(m2), 2147483648) == True{} : Bool} =
    GL.GL.lt_lt_trans(U32.inc(m2), G.hh_size(), 2147483648,
      WL.u32_lt_131072_mul2_inc(pos, hpos), {==})
  +erhs : {U32.to_nat(U32.add(G.off_hh(c, gg), U32.inc(m2)))
           == Nat.add(U32.to_nat(G.off_hh(c, gg)), Nat.add(U32.to_nat(m2), 1n)) : Nat} =
    Equal.trans(Nat,
      U32.to_nat(U32.add(G.off_hh(c, gg), U32.inc(m2))),
      Nat.add(U32.to_nat(G.off_hh(c, gg)), U32.to_nat(U32.inc(m2))),
      Nat.add(U32.to_nat(G.off_hh(c, gg)), Nat.add(U32.to_nat(m2), 1n)),
      FU.FU.u32_add_nat(G.off_hh(c, gg), U32.inc(m2), ehh_2p31, hm21_2p31),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(G.off_hh(c, gg)), z),
        U32.to_nat(U32.inc(m2)), Nat.add(U32.to_nat(m2), 1n),
        WL.u32_inc_nat(m2, hm2_2p31)))
  TB.TB.u32_to_nat_inj(
    U32.inc(U32.add(G.off_hh(c, gg), m2)),
    U32.add(G.off_hh(c, gg), U32.inc(m2)),
    Equal.trans(Nat,
      U32.to_nat(U32.inc(U32.add(G.off_hh(c, gg), m2))),
      Nat.add(Nat.add(U32.to_nat(G.off_hh(c, gg)), U32.to_nat(m2)), 1n),
      U32.to_nat(U32.add(G.off_hh(c, gg), U32.inc(m2))),
      elhs,
      Equal.trans(Nat,
        Nat.add(Nat.add(U32.to_nat(G.off_hh(c, gg)), U32.to_nat(m2)), 1n),
        Nat.add(U32.to_nat(G.off_hh(c, gg)), Nat.add(U32.to_nat(m2), 1n)),
        U32.to_nat(U32.add(G.off_hh(c, gg), U32.inc(m2))),
        NatProof.NatPrf.add_assoc(U32.to_nat(G.off_hh(c, gg)), U32.to_nat(m2), 1n),
        Equal.sym(Nat,
          U32.to_nat(U32.add(G.off_hh(c, gg), U32.inc(m2))),
          Nat.add(U32.to_nat(G.off_hh(c, gg)), Nat.add(U32.to_nat(m2), 1n)),
          erhs))))

def WL.hhv_frame(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +fuel: Nat, +ph: WL.HhPh, +g: U32, +pos: U32, +key: U32,
    +hpos: {Arr.Arr.u32_zero_from(16n, pos) == True{} : Bool},
    +t: EV.EV.Tr, +v: U32, +hdt: EV.EV.TDepth(d, t),
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +hj: {Nat.is_lt(U32.to_nat(j), U32.to_nat(G.off_hh(c, gg))) == True{} : Bool}) ->
  {EV.EV.vget(WL.hhv(fuel, ph, g, pos, key, c, gg, t, v), j) == EV.EV.vget(t, j) : U32}:
  match fuel:
    case 0n:
      {==}
    case 1n+p:
      match ph:
        case HhP0{}:
          +h = T.hhash(v)
          +hh_pos = WL.u32_zero_from_and_r(16n, U32.mul(v, 2654435761), 65535, {==})
          +v2 = EV.EV.vget(t, U32.add(G.off_hh(c, gg), U32.mul(2, h)))
          WL.hhv_frame(d, hlt_d, c, gg, hlay, hfit, p, HhP1{}, g, h, v, hh_pos, t, v2, hdt, j, hzj, hj)
        case HhP1{}:
          +empty = A.eq01(v, 4294967295)
          +pos2 = U32.and(U32.inc(pos), 65535)
          +idx = A.sel(empty, U32.add(G.off_gpack(c, gg), g),
                       U32.add(G.off_hh(c, gg), U32.mul(2, pos2)))
          +v2 = EV.EV.vget(t, idx)
          +hp2 = WL.u32_zero_from_and_r(16n, U32.inc(pos), 65535, {==})
          +hsel = WL.sel_zf16(v, pos, pos2, hpos, hp2)
          WL.hhv_frame(d, hlt_d, c, gg, hlay, hfit, p,
            WL.hh_ph_sel(U32.is_eq(v, 4294967295), HhP2{}, HhP1{}), g,
            A.sel(empty, pos, pos2), key, hsel, t, v2, hdt, j, hzj, hj)
        case HhP2{}:
          +g2 = U32.inc(g)
          +m2 = U32.mul(2, pos)
          +widx = U32.add(G.off_hh(c, gg), m2)
          +widx1 = U32.inc(widx)
          +t3 = EV.EV.vset(t, widx, key)
          +t4 = EV.EV.vset(t3, widx1, g)
          +stop = A.eq01(g2, gg)
          +v2 = EV.EV.vget(t4, U32.add(G.off_gpack(c, gg), A.sel(stop, 0, g2)))
          +hm2 = WL.u32_lt_131072_mul2(pos, hpos)
          +hm21 = WL.u32_lt_131072_mul2_inc(pos, hpos)
          +r1 = WL.hh_range(d, c, gg, hlay, hfit, m2, hm2)
          +r2 = WL.hh_range(d, c, gg, hlay, hfit, U32.inc(m2), hm21)
          +ew1 : {widx1 == U32.add(G.off_hh(c, gg), U32.inc(m2)) : U32} =
            WL.hh_widx1_eq(d, c, gg, hlay, pos, hpos)
          +ne1 = WL.ne_of_bound_le_cell(widx, G.off_hh(c, gg), j,
            hj, WL.cr_lo(d, G.off_hh(c, gg), G.off_cap(c, gg), widx, r1))
          +lo2 : {Nat.is_le(U32.to_nat(G.off_hh(c, gg)), U32.to_nat(widx1)) == True{} : Bool} =
            %Equal.sym(U32, widx1, U32.add(G.off_hh(c, gg), U32.inc(m2)), ew1) : {
              Nat.is_le(U32.to_nat(G.off_hh(c, gg)), U32.to_nat(_)) == True{} : Bool}
            WL.cr_lo(d, G.off_hh(c, gg), G.off_cap(c, gg), U32.add(G.off_hh(c, gg), U32.inc(m2)), r2)
          +zf2 : {Arr.Arr.u32_zero_from(d, widx1) == True{} : Bool} =
            %Equal.sym(U32, widx1, U32.add(G.off_hh(c, gg), U32.inc(m2)), ew1) : {
              Arr.Arr.u32_zero_from(d, _) == True{} : Bool}
            WL.cr_zf(d, G.off_hh(c, gg), G.off_cap(c, gg), U32.add(G.off_hh(c, gg), U32.inc(m2)), r2)
          +ne2 = WL.ne_of_bound_le_cell(widx1, G.off_hh(c, gg), j, hj, lo2)
          +hdt3 = EV.EV.tdepth_vset(d, t, widx, key, hdt)
          +hdt4 = EV.EV.tdepth_vset(d, t3, widx1, g, hdt3)
          +e3 = EV.EV.vget_vset_diff(d, t, widx, j, key, hdt, hlt_d,
            WL.cr_zf(d, G.off_hh(c, gg), G.off_cap(c, gg), widx, r1), hzj, ne1)
          +e4 = EV.EV.vget_vset_diff(d, t3, widx1, j, g, hdt3, hlt_d, zf2, hzj, ne2)
          +erec = WL.hhv_frame(d, hlt_d, c, gg, hlay, hfit, p,
            WL.hh_ph_sel(U32.is_eq(g2, gg), HhP3{}, HhP0{}), g2, 0, 0,
            {==}, t4, v2, hdt4, j, hzj, hj)
          Equal.trans(U32, EV.EV.vget(WL.hhv(p, WL.hh_ph_sel(U32.is_eq(g2, gg), HhP3{}, HhP0{}), g2, 0, 0, c, gg, t4, v2), j),
            EV.EV.vget(t4, j), EV.EV.vget(t, j),
            erec, Equal.trans(U32, EV.EV.vget(t4, j), EV.EV.vget(t3, j), EV.EV.vget(t, j), e4, e3))
        case HhP3{}:
          {==}

def WL.fill_hh_preserves_lt_hh(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +hj: {Nat.is_lt(U32.to_nat(j), U32.to_nat(G.off_hh(c, gg))) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, a)), j) == EV.EV.vget(EV.EV.view(a), j) : U32}:
  +fuel = Nat.add(Nat.mul(U32.to_nat(gg), 32n), 64n)
  WL.with_arr_view_td(
    {EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, a)), j) == EV.EV.vget(EV.EV.view(a), j) : U32},
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      +evb : {EV.EV.view(b) == m0 : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr, EV.EV.view(b), EV.EV.view(a), m0,
          Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b, a, eb),
          Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
      +eview = WL.fill_hh_view(c, gg, b, m0, evb)
      +ef = WL.hhv_frame(d, hlt_d, c, gg, hlay, hfit, fuel, HhP0{}, 0, 0, 0, {==},
        m0, EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), 0)), hdm, j, hzj, hj)
      +eboth = Equal.trans(U32, EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, b)), j), EV.EV.vget(m0, j),
        EV.EV.vget(EV.EV.view(a), j),
        Equal.trans(U32, EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, b)), j),
          EV.EV.vget(WL.hhv(fuel, HhP0{}, 0, 0, 0, c, gg, m0, EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), 0))), j),
          EV.EV.vget(m0, j),
          Equal.cong(EV.EV.Tr, U32, tr => EV.EV.vget(tr, j),
            EV.EV.view(T.fill_hh(c, gg, b)),
            WL.hhv(fuel, HhP0{}, 0, 0, 0, c, gg, m0, EV.EV.vget(m0, U32.add(G.off_gpack(c, gg), 0))), eview),
          ef),
        Equal.cong(EV.EV.Tr, U32, tr => EV.EV.vget(tr, j), m0, EV.EV.view(a), em0))
      %eb : {EV.EV.vget(EV.EV.view(T.hh_go(fuel, 0, 0, 0, 0, c, gg, Array.get(U32, _, U32.add(G.off_gpack(c, gg), 0)))), j)
             == EV.EV.vget(EV.EV.view(a), j) : U32}
      eboth)

def WL.fill_hh_preserves_gpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +g: U32, +hg: {U32.is_lt(g, gg) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, a)), U32.add(G.off_gpack(c, gg), g))
   == EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g)) : U32}:
  +j = U32.add(G.off_gpack(c, gg), g)
  +rg = WL.gpack_range(d, c, gg, hlay, hfit, g, hg)
  +hzj = WL.cr_zf(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rg)
  +hhi = WL.cr_hi(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rg)
  +hcp_hh = NatProof.Nat.is_le_trans(U32.to_nat(G.off_cpack(c, gg)), U32.to_nat(G.off_gcls(c, gg)),
    U32.to_nat(G.off_hh(c, gg)), WL.off_cpack_le_gcls(c, gg, hlay), WL.off_gcls_le_hh(c, gg, hlay))
  +hj = NatProof.Nat.is_lt_le_trans(U32.to_nat(j), U32.to_nat(G.off_cpack(c, gg)),
    U32.to_nat(G.off_hh(c, gg)), hhi, hcp_hh)
  WL.fill_hh_preserves_lt_hh(d, hlt_d, c, gg, hlay, hfit, a, hd, j, hzj, hj)

def WL.fill_hh_preserves_cpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +i: U32, +hi: {U32.is_lt(i, c) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, a)), U32.add(G.off_cpack(c, gg), i))
   == EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i)) : U32}:
  +j = U32.add(G.off_cpack(c, gg), i)
  +rc = WL.cpack_range(d, c, gg, hlay, hfit, i, hi)
  +hzj = WL.cr_zf(d, G.off_cpack(c, gg), G.off_gcls(c, gg), j, rc)
  +hhi = WL.cr_hi(d, G.off_cpack(c, gg), G.off_gcls(c, gg), j, rc)
  +hj = NatProof.Nat.is_lt_le_trans(U32.to_nat(j), U32.to_nat(G.off_gcls(c, gg)),
    U32.to_nat(G.off_hh(c, gg)), hhi, WL.off_gcls_le_hh(c, gg, hlay))
  WL.fill_hh_preserves_lt_hh(d, hlt_d, c, gg, hlay, hfit, a, hd, j, hzj, hj)

# T.fill_c2g: phase enum, view, depth, and frame for j >= off_gmask.
type WL.C2gPh is Data:
  C2gP0{}
  C2gP1{}
  C2gP2{}
  C2gP3{}
  C2gP4{}

def WL.c2g_ph_u32(+ph: WL.C2gPh) -> U32:
  match ph:
    case C2gP0{}:
      0
    case C2gP1{}:
      1
    case C2gP2{}:
      2
    case C2gP3{}:
      3
    case C2gP4{}:
      4

def WL.c2g_ph_sel(b: Bool, +t: WL.C2gPh, +f: WL.C2gPh) -> WL.C2gPh:
  match b:
    case True{}:
      t
    case False{}:
      f

def WL.c2g_is_p3(+ph: WL.C2gPh) -> Bool:
  match ph:
    case C2gP3{}:
      True{}
    case _:
      False{}

def WL.c2g_pick_u32(b: Bool, +t: WL.C2gPh, +f: WL.C2gPh) ->
  {WL.pick_u32(b, WL.c2g_ph_u32(t), WL.c2g_ph_u32(f)) == WL.c2g_ph_u32(WL.c2g_ph_sel(b, t, f)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def WL.c2g_sel_eq(+x: U32, +y: U32, +t: WL.C2gPh, +f: WL.C2gPh) ->
  {A.sel(A.eq01(x, y), WL.c2g_ph_u32(t), WL.c2g_ph_u32(f))
   == WL.c2g_ph_u32(WL.c2g_ph_sel(U32.is_eq(x, y), t, f)) : U32}:
  Equal.trans(U32,
    A.sel(A.eq01(x, y), WL.c2g_ph_u32(t), WL.c2g_ph_u32(f)),
    WL.pick_u32(U32.is_eq(x, y), WL.c2g_ph_u32(t), WL.c2g_ph_u32(f)),
    WL.c2g_ph_u32(WL.c2g_ph_sel(U32.is_eq(x, y), t, f)),
    WL.sel_eq01_go(U32.is_eq(x, y), x, y, {==}, WL.c2g_ph_u32(t), WL.c2g_ph_u32(f)),
    WL.c2g_pick_u32(U32.is_eq(x, y), t, f))

def WL.c2gv(+fuel: Nat, +ph: WL.C2gPh, +ic: U32, +pos: U32, +key: U32, +c: U32, +gg: U32,
    +t: EV.EV.Tr, +v: U32) -> EV.EV.Tr:
  match fuel:
    case 0n:
      t
    case 1n+p:
      match ph:
        case C2gP0{}:
          +h = T.hhash(v)
          +v2 = EV.EV.vget(t, U32.add(G.off_hh(c, gg), U32.mul(2, h)))
          WL.c2gv(p, C2gP1{}, ic, h, v, c, gg, t, v2)
        case C2gP1{}:
          +found = A.eq01(v, key)
          +empty = A.eq01(v, 4294967295)
          +pos2 = U32.and(U32.inc(pos), 65535)
          +idx = A.sel(empty, 0,
                       A.sel(found,
                             U32.add(G.off_hh(c, gg), U32.inc(U32.mul(2, pos))),
                             U32.add(G.off_hh(c, gg), U32.mul(2, pos2))))
          +v2 = EV.EV.vget(t, idx)
          +ph2 = WL.c2g_ph_sel(U32.is_eq(v, 4294967295), C2gP4{},
                   WL.c2g_ph_sel(U32.is_eq(v, key), C2gP2{}, C2gP1{}))
          WL.c2gv(p, ph2, ic, pos2, key, c, gg, t, v2)
        case C2gP2{}:
          +ic2 = U32.inc(ic)
          +t3 = EV.EV.vset(t, U32.add(G.off_c2g(c, gg), ic), v)
          +stop = A.eq01(ic2, c)
          +v2 = EV.EV.vget(t3, U32.add(G.off_cpack(c, gg), A.sel(stop, 0, ic2)))
          WL.c2gv(p, WL.c2g_ph_sel(U32.is_eq(ic2, c), C2gP3{}, C2gP0{}), ic2, 0, 0, c, gg, t3, v2)
        case C2gP3{}:
          t
        case C2gP4{}:
          +ic2 = U32.inc(ic)
          +t3 = EV.EV.vset(t, U32.add(G.off_c2g(c, gg), ic), 0)
          +v2 = EV.EV.vget(t3, U32.add(G.off_cpack(c, gg), ic2))
          WL.c2gv(p, WL.c2g_ph_sel(U32.is_eq(ic2, c), C2gP3{}, C2gP0{}), ic2, 0, 0, c, gg, t3, v2)

def WL.c2gv_depth(+d: Nat, +fuel: Nat, +ph: WL.C2gPh, +ic: U32, +pos: U32, +key: U32, +c: U32, +gg: U32,
    +t: EV.EV.Tr, +v: U32, +hdt: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, WL.c2gv(fuel, ph, ic, pos, key, c, gg, t, v)):
  match fuel:
    case 0n:
      hdt
    case 1n+p:
      match ph:
        case C2gP0{}:
          +h = T.hhash(v)
          +v2 = EV.EV.vget(t, U32.add(G.off_hh(c, gg), U32.mul(2, h)))
          WL.c2gv_depth(d, p, C2gP1{}, ic, h, v, c, gg, t, v2, hdt)
        case C2gP1{}:
          +found = A.eq01(v, key)
          +empty = A.eq01(v, 4294967295)
          +pos2 = U32.and(U32.inc(pos), 65535)
          +idx = A.sel(empty, 0,
                       A.sel(found,
                             U32.add(G.off_hh(c, gg), U32.inc(U32.mul(2, pos))),
                             U32.add(G.off_hh(c, gg), U32.mul(2, pos2))))
          +v2 = EV.EV.vget(t, idx)
          +ph2 = WL.c2g_ph_sel(U32.is_eq(v, 4294967295), C2gP4{},
                   WL.c2g_ph_sel(U32.is_eq(v, key), C2gP2{}, C2gP1{}))
          WL.c2gv_depth(d, p, ph2, ic, pos2, key, c, gg, t, v2, hdt)
        case C2gP2{}:
          +ic2 = U32.inc(ic)
          +t3 = EV.EV.vset(t, U32.add(G.off_c2g(c, gg), ic), v)
          +stop = A.eq01(ic2, c)
          +v2 = EV.EV.vget(t3, U32.add(G.off_cpack(c, gg), A.sel(stop, 0, ic2)))
          +h3 = EV.EV.tdepth_vset(d, t, U32.add(G.off_c2g(c, gg), ic), v, hdt)
          WL.c2gv_depth(d, p, WL.c2g_ph_sel(U32.is_eq(ic2, c), C2gP3{}, C2gP0{}), ic2, 0, 0, c, gg, t3, v2, h3)
        case C2gP3{}:
          hdt
        case C2gP4{}:
          +ic2 = U32.inc(ic)
          +t3 = EV.EV.vset(t, U32.add(G.off_c2g(c, gg), ic), 0)
          +v2 = EV.EV.vget(t3, U32.add(G.off_cpack(c, gg), ic2))
          +h3 = EV.EV.tdepth_vset(d, t, U32.add(G.off_c2g(c, gg), ic), 0, hdt)
          WL.c2gv_depth(d, p, WL.c2g_ph_sel(U32.is_eq(ic2, c), C2gP3{}, C2gP0{}), ic2, 0, 0, c, gg, t3, v2, h3)

def WL.c2g_go_view(+fuel: Nat, +ph: WL.C2gPh, +ic: U32, +pos: U32, +key: U32, +c: U32, +gg: U32,
    a: Array<U32>, +v: U32, +t: EV.EV.Tr, +ev: {EV.EV.view(a) == t : EV.EV.Tr}) ->
  {EV.EV.view(T.c2g_go(fuel, WL.c2g_ph_u32(ph), ic, pos, key, c, gg, (a, v)))
   == WL.c2gv(fuel, ph, ic, pos, key, c, gg, t, v) : EV.EV.Tr}:
  match fuel:
    case 0n:
      ev
    case 1n+p:
      match ph:
        case C2gP0{}:
          +h = T.hhash(v)
          +ridx = U32.add(G.off_hh(c, gg), U32.mul(2, h))
          TB.TB.read_use(
            r => {EV.EV.view(T.c2g_go(p, 1, ic, h, v, c, gg, r))
                  == WL.c2gv(p, C2gP1{}, ic, h, v, c, gg, t, EV.EV.vget(t, ridx)) : EV.EV.Tr},
            a, ridx, t, ev,
            a3 => +w => +er => +eva3 => +ew =>
              %ew : {EV.EV.view(T.c2g_go(p, 1, ic, h, v, c, gg, (a3, w)))
                     == WL.c2gv(p, C2gP1{}, ic, h, v, c, gg, t, _) : EV.EV.Tr}
              WL.c2g_go_view(p, C2gP1{}, ic, h, v, c, gg, a3, w, t, eva3))
        case C2gP1{}:
          +found = A.eq01(v, key)
          +empty = A.eq01(v, 4294967295)
          +pos2 = U32.and(U32.inc(pos), 65535)
          +idx = A.sel(empty, 0,
                       A.sel(found,
                             U32.add(G.off_hh(c, gg), U32.inc(U32.mul(2, pos))),
                             U32.add(G.off_hh(c, gg), U32.mul(2, pos2))))
          +ph_in = WL.c2g_ph_sel(U32.is_eq(v, key), C2gP2{}, C2gP1{})
          +ph2 = WL.c2g_ph_sel(U32.is_eq(v, 4294967295), C2gP4{}, ph_in)
          +eph1 : {A.sel(found, 2, 1) == WL.c2g_ph_u32(ph_in) : U32} =
            WL.c2g_sel_eq(v, key, C2gP2{}, C2gP1{})
          +eph2 : {A.sel(empty, 4, A.sel(found, 2, 1)) == WL.c2g_ph_u32(ph2) : U32} =
            Equal.trans(U32,
              A.sel(empty, 4, A.sel(found, 2, 1)),
              A.sel(empty, 4, WL.c2g_ph_u32(ph_in)),
              WL.c2g_ph_u32(ph2),
              Equal.cong(U32, U32, q => A.sel(empty, 4, q),
                A.sel(found, 2, 1), WL.c2g_ph_u32(ph_in), eph1),
              WL.c2g_sel_eq(v, 4294967295, C2gP4{}, ph_in))
          TB.TB.read_use(
            r => {EV.EV.view(T.c2g_go(p, A.sel(empty, 4, A.sel(found, 2, 1)), ic, pos2, key, c, gg, r))
                  == WL.c2gv(p, ph2, ic, pos2, key, c, gg, t, EV.EV.vget(t, idx)) : EV.EV.Tr},
            a, idx, t, ev,
            a3 => +w => +er => +eva3 => +ew =>
              %ew : {EV.EV.view(T.c2g_go(p, A.sel(empty, 4, A.sel(found, 2, 1)), ic, pos2, key, c, gg, (a3, w)))
                     == WL.c2gv(p, ph2, ic, pos2, key, c, gg, t, _) : EV.EV.Tr}
              %Equal.sym(U32, A.sel(empty, 4, A.sel(found, 2, 1)), WL.c2g_ph_u32(ph2), eph2) : {
                EV.EV.view(T.c2g_go(p, _, ic, pos2, key, c, gg, (a3, w)))
                == WL.c2gv(p, ph2, ic, pos2, key, c, gg, t, w) : EV.EV.Tr}
              WL.c2g_go_view(p, ph2, ic, pos2, key, c, gg, a3, w, t, eva3))
        case C2gP2{}:
          +ic2 = U32.inc(ic)
          +widx = U32.add(G.off_c2g(c, gg), ic)
          +stop = A.eq01(ic2, c)
          +ridx = U32.add(G.off_cpack(c, gg), A.sel(stop, 0, ic2))
          +t3 = EV.EV.vset(t, widx, v)
          +ph2 = WL.c2g_ph_sel(U32.is_eq(ic2, c), C2gP3{}, C2gP0{})
          +eph : {A.sel(stop, 3, 0) == WL.c2g_ph_u32(ph2) : U32} =
            WL.c2g_sel_eq(ic2, c, C2gP3{}, C2gP0{})
          TB.TB.set_use(
            a3 => {EV.EV.view(T.c2g_go(p, A.sel(stop, 3, 0), ic2, 0, 0, c, gg, Array.get(U32, a3, ridx)))
                   == WL.c2gv(p, ph2, ic2, 0, 0, c, gg, t3, EV.EV.vget(t3, ridx)) : EV.EV.Tr},
            a, widx, v, t, ev,
            b => +eb => +evb =>
              TB.TB.read_use(
                r => {EV.EV.view(T.c2g_go(p, A.sel(stop, 3, 0), ic2, 0, 0, c, gg, r))
                      == WL.c2gv(p, ph2, ic2, 0, 0, c, gg, t3, EV.EV.vget(t3, ridx)) : EV.EV.Tr},
                b, ridx, t3, evb,
                a4 => +w => +er => +eva4 => +ew =>
                  %ew : {EV.EV.view(T.c2g_go(p, A.sel(stop, 3, 0), ic2, 0, 0, c, gg, (a4, w)))
                         == WL.c2gv(p, ph2, ic2, 0, 0, c, gg, t3, _) : EV.EV.Tr}
                  %Equal.sym(U32, A.sel(stop, 3, 0), WL.c2g_ph_u32(ph2), eph) : {
                    EV.EV.view(T.c2g_go(p, _, ic2, 0, 0, c, gg, (a4, w)))
                    == WL.c2gv(p, ph2, ic2, 0, 0, c, gg, t3, w) : EV.EV.Tr}
                  WL.c2g_go_view(p, ph2, ic2, 0, 0, c, gg, a4, w, t3, eva4)))
        case C2gP3{}:
          ev
        case C2gP4{}:
          +ic2 = U32.inc(ic)
          +widx = U32.add(G.off_c2g(c, gg), ic)
          +stop = A.eq01(ic2, c)
          +ridx = U32.add(G.off_cpack(c, gg), ic2)
          +t3 = EV.EV.vset(t, widx, 0)
          +ph2 = WL.c2g_ph_sel(U32.is_eq(ic2, c), C2gP3{}, C2gP0{})
          +eph : {A.sel(stop, 3, 0) == WL.c2g_ph_u32(ph2) : U32} =
            WL.c2g_sel_eq(ic2, c, C2gP3{}, C2gP0{})
          TB.TB.set_use(
            a3 => {EV.EV.view(T.c2g_go(p, A.sel(stop, 3, 0), ic2, 0, 0, c, gg, Array.get(U32, a3, ridx)))
                   == WL.c2gv(p, ph2, ic2, 0, 0, c, gg, t3, EV.EV.vget(t3, ridx)) : EV.EV.Tr},
            a, widx, 0, t, ev,
            b => +eb => +evb =>
              TB.TB.read_use(
                r => {EV.EV.view(T.c2g_go(p, A.sel(stop, 3, 0), ic2, 0, 0, c, gg, r))
                      == WL.c2gv(p, ph2, ic2, 0, 0, c, gg, t3, EV.EV.vget(t3, ridx)) : EV.EV.Tr},
                b, ridx, t3, evb,
                a4 => +w => +er => +eva4 => +ew =>
                  %ew : {EV.EV.view(T.c2g_go(p, A.sel(stop, 3, 0), ic2, 0, 0, c, gg, (a4, w)))
                         == WL.c2gv(p, ph2, ic2, 0, 0, c, gg, t3, _) : EV.EV.Tr}
                  %Equal.sym(U32, A.sel(stop, 3, 0), WL.c2g_ph_u32(ph2), eph) : {
                    EV.EV.view(T.c2g_go(p, _, ic2, 0, 0, c, gg, (a4, w)))
                    == WL.c2gv(p, ph2, ic2, 0, 0, c, gg, t3, w) : EV.EV.Tr}
                  WL.c2g_go_view(p, ph2, ic2, 0, 0, c, gg, a4, w, t3, eva4)))

def WL.fill_c2g_view(+c: U32, +gg: U32, a: Array<U32>, +t: EV.EV.Tr,
    +ev: {EV.EV.view(a) == t : EV.EV.Tr}) ->
  {EV.EV.view(T.fill_c2g(c, gg, a))
   == WL.c2gv(Nat.add(Nat.mul(U32.to_nat(c), 32n), 64n), C2gP0{}, 0, 0, 0, c, gg,
              t, EV.EV.vget(t, U32.add(G.off_cpack(c, gg), 0))) : EV.EV.Tr}:
  +fuel = Nat.add(Nat.mul(U32.to_nat(c), 32n), 64n)
  +ridx = U32.add(G.off_cpack(c, gg), 0)
  TB.TB.read_use(
    r => {EV.EV.view(T.c2g_go(fuel, 0, 0, 0, 0, c, gg, r))
          == WL.c2gv(fuel, C2gP0{}, 0, 0, 0, c, gg, t, EV.EV.vget(t, ridx)) : EV.EV.Tr},
    a, ridx, t, ev,
    a3 => +w => +er => +eva3 => +ew =>
      %ew : {EV.EV.view(T.c2g_go(fuel, 0, 0, 0, 0, c, gg, (a3, w)))
             == WL.c2gv(fuel, C2gP0{}, 0, 0, 0, c, gg, t, _) : EV.EV.Tr}
      WL.c2g_go_view(fuel, C2gP0{}, 0, 0, 0, c, gg, a3, w, t, eva3))

def WL.fill_c2g_depth(+d: Nat, +c: U32, +gg: U32,
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a)) ->
  Arr.Arr.Depth(U32, d, T.fill_c2g(c, gg, a)):
  +fuel = Nat.add(Nat.mul(U32.to_nat(c), 32n), 64n)
  WL.with_arr_view_td(
    Arr.Arr.Depth(U32, d, T.fill_c2g(c, gg, a)),
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      WL.dup_use(
        Arr.Arr.Depth(U32, d, T.fill_c2g(c, gg, a)),
        b,
        b1 => b2 => +eb1 => +eb2 =>
          +eb1a : {b1 == a : Array<U32>} = Equal.trans(Array<U32>, b1, b, a, eb1, eb)
          +eb2a : {b2 == a : Array<U32>} = Equal.trans(Array<U32>, b2, b, a, eb2, eb)
          +evb1 : {EV.EV.view(b1) == m0 : EV.EV.Tr} =
            Equal.trans(EV.EV.Tr, EV.EV.view(b1), EV.EV.view(a), m0,
              Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b1, a, eb1a),
              Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
          +eview1 = WL.fill_c2g_view(c, gg, b1, m0, evb1)
          +eview2 =
            Equal.trans(EV.EV.Tr,
              EV.EV.view(T.fill_c2g(c, gg, b2)),
              EV.EV.view(T.fill_c2g(c, gg, b1)),
              WL.c2gv(fuel, C2gP0{}, 0, 0, 0, c, gg, m0, EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), 0))),
              Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(T.fill_c2g(c, gg, x)), b2, b1,
                Equal.trans(Array<U32>, b2, b, b1, eb2, Equal.sym(Array<U32>, b1, b, eb1))),
              eview1)
          +ht_cv = WL.c2gv_depth(d, fuel, C2gP0{}, 0, 0, 0, c, gg, m0, EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), 0)), hdm)
          +ht_b2 : EV.EV.TDepth(d, EV.EV.view(T.fill_c2g(c, gg, b2))) =
            %Equal.sym(EV.EV.Tr, EV.EV.view(T.fill_c2g(c, gg, b2)),
              WL.c2gv(fuel, C2gP0{}, 0, 0, 0, c, gg, m0, EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), 0))), eview2) : EV.EV.TDepth(d, _)
            ht_cv
          +hd_b2 = WL.depth_of_tdepth(d, T.fill_c2g(c, gg, b2), ht_b2)
          Arr.Arr.depth_transport(U32, d, T.fill_c2g(c, gg, b2), T.fill_c2g(c, gg, a),
            Equal.cong(Array<U32>, Array<U32>, x => T.fill_c2g(c, gg, x), b2, a, eb2a),
            hd_b2)))

def WL.c2g_next_inv_split(+ic: U32, +c: U32,
    +hc_lt: {U32.is_lt(c, 2147483648) == True{} : Bool},
    +hic: {U32.is_lt(ic, c) == True{} : Bool},
    +b: Bool, +eqb: {U32.is_eq(U32.inc(ic), c) == b : Bool}) ->
  {Bool.or(U32.is_lt(U32.inc(ic), c),
     WL.c2g_is_p3(WL.c2g_ph_sel(U32.is_eq(U32.inc(ic), c), C2gP3{}, C2gP0{}))) == True{} : Bool}:
  match b eqb:
    case True{} eqb2:
      +ic2 = U32.inc(ic)
      +his : {WL.c2g_is_p3(WL.c2g_ph_sel(U32.is_eq(ic2, c), C2gP3{}, C2gP0{})) == True{} : Bool} =
        Equal.cong(Bool, Bool, q => WL.c2g_is_p3(WL.c2g_ph_sel(q, C2gP3{}, C2gP0{})),
          U32.is_eq(ic2, c), True{}, eqb2)
      WL.or_true_r(U32.is_lt(ic2, c),
        WL.c2g_is_p3(WL.c2g_ph_sel(U32.is_eq(ic2, c), C2gP3{}, C2gP0{})), his)
    case False{} eqb2:
      +ic2 = U32.inc(ic)
      WL.or_true_l(U32.is_lt(ic2, c),
        WL.c2g_is_p3(WL.c2g_ph_sel(U32.is_eq(ic2, c), C2gP3{}, C2gP0{})),
        WL.u32_inc_lt_of_lt_ne(ic, c, hc_lt, hic, eqb2))

def WL.c2g_next_inv(+ic: U32, +c: U32,
    +hc_lt: {U32.is_lt(c, 2147483648) == True{} : Bool},
    +hic: {U32.is_lt(ic, c) == True{} : Bool}) ->
  {Bool.or(U32.is_lt(U32.inc(ic), c),
     WL.c2g_is_p3(WL.c2g_ph_sel(U32.is_eq(U32.inc(ic), c), C2gP3{}, C2gP0{}))) == True{} : Bool}:
  WL.c2g_next_inv_split(ic, c, hc_lt, hic, U32.is_eq(U32.inc(ic), c), {==})

def WL.or_false_r_left(+a: Bool, +h: {Bool.or(a, False{}) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(h))

def WL.c2gv_frame(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +fuel: Nat, +ph: WL.C2gPh, +ic: U32, +pos: U32, +key: U32,
    +hinv: {Bool.or(U32.is_lt(ic, c), WL.c2g_is_p3(ph)) == True{} : Bool},
    +t: EV.EV.Tr, +v: U32, +hdt: EV.EV.TDepth(d, t),
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +hj: {Nat.is_le(U32.to_nat(G.off_gmask(c, gg)), U32.to_nat(j)) == True{} : Bool}) ->
  {EV.EV.vget(WL.c2gv(fuel, ph, ic, pos, key, c, gg, t, v), j) == EV.EV.vget(t, j) : U32}:
  match fuel:
    case 0n:
      {==}
    case 1n+p:
      match ph hinv:
        case C2gP0{} hinv0:
          +hic = WL.or_false_r_left(U32.is_lt(ic, c), hinv0)
          +h = T.hhash(v)
          +v2 = EV.EV.vget(t, U32.add(G.off_hh(c, gg), U32.mul(2, h)))
          WL.c2gv_frame(d, hlt_d, c, gg, hlay, hfit, p, C2gP1{}, ic, h, v,
            WL.or_true_l(U32.is_lt(ic, c), False{}, hic), t, v2, hdt, j, hzj, hj)
        case C2gP1{} hinv1:
          +hic = WL.or_false_r_left(U32.is_lt(ic, c), hinv1)
          +found = A.eq01(v, key)
          +empty = A.eq01(v, 4294967295)
          +pos2 = U32.and(U32.inc(pos), 65535)
          +idx = A.sel(empty, 0,
                       A.sel(found,
                             U32.add(G.off_hh(c, gg), U32.inc(U32.mul(2, pos))),
                             U32.add(G.off_hh(c, gg), U32.mul(2, pos2))))
          +v2 = EV.EV.vget(t, idx)
          +ph2 = WL.c2g_ph_sel(U32.is_eq(v, 4294967295), C2gP4{},
                   WL.c2g_ph_sel(U32.is_eq(v, key), C2gP2{}, C2gP1{}))
          WL.c2gv_frame(d, hlt_d, c, gg, hlay, hfit, p, ph2, ic, pos2, key,
            WL.or_true_l(U32.is_lt(ic, c), WL.c2g_is_p3(ph2), hic), t, v2, hdt, j, hzj, hj)
        case C2gP2{} hinv2:
          +hc_2p31 = GL.GL.lt_lt_trans(c, 1073741824, 2147483648, GL.GL.c_lt(c, gg, hlay), {==})
          +hic = WL.or_false_r_left(U32.is_lt(ic, c), hinv2)
          +ic2 = U32.inc(ic)
          +widx = U32.add(G.off_c2g(c, gg), ic)
          +t3 = EV.EV.vset(t, widx, v)
          +stop = A.eq01(ic2, c)
          +v2 = EV.EV.vget(t3, U32.add(G.off_cpack(c, gg), A.sel(stop, 0, ic2)))
          +rc = WL.c2g_range(d, c, gg, hlay, hfit, ic, hic)
          +ne = WL.ne_of_cell_lt_bound(widx, G.off_gmask(c, gg), j,
            WL.cr_hi(d, G.off_c2g(c, gg), G.off_gmask(c, gg), widx, rc), hj)
          +hdt3 = EV.EV.tdepth_vset(d, t, widx, v, hdt)
          +e3 = EV.EV.vget_vset_diff(d, t, widx, j, v, hdt, hlt_d,
            WL.cr_zf(d, G.off_c2g(c, gg), G.off_gmask(c, gg), widx, rc), hzj, ne)
          +ph2 = WL.c2g_ph_sel(U32.is_eq(ic2, c), C2gP3{}, C2gP0{})
          +erec = WL.c2gv_frame(d, hlt_d, c, gg, hlay, hfit, p, ph2, ic2, 0, 0,
            WL.c2g_next_inv(ic, c, hc_2p31, hic), t3, v2, hdt3, j, hzj, hj)
          Equal.trans(U32, EV.EV.vget(WL.c2gv(p, ph2, ic2, 0, 0, c, gg, t3, v2), j),
            EV.EV.vget(t3, j), EV.EV.vget(t, j), erec, e3)
        case C2gP3{} _:
          {==}
        case C2gP4{} hinv4:
          +hc_2p31 = GL.GL.lt_lt_trans(c, 1073741824, 2147483648, GL.GL.c_lt(c, gg, hlay), {==})
          +hic = WL.or_false_r_left(U32.is_lt(ic, c), hinv4)
          +ic2 = U32.inc(ic)
          +widx = U32.add(G.off_c2g(c, gg), ic)
          +t3 = EV.EV.vset(t, widx, 0)
          +v2 = EV.EV.vget(t3, U32.add(G.off_cpack(c, gg), ic2))
          +rc = WL.c2g_range(d, c, gg, hlay, hfit, ic, hic)
          +ne = WL.ne_of_cell_lt_bound(widx, G.off_gmask(c, gg), j,
            WL.cr_hi(d, G.off_c2g(c, gg), G.off_gmask(c, gg), widx, rc), hj)
          +hdt3 = EV.EV.tdepth_vset(d, t, widx, 0, hdt)
          +e3 = EV.EV.vget_vset_diff(d, t, widx, j, 0, hdt, hlt_d,
            WL.cr_zf(d, G.off_c2g(c, gg), G.off_gmask(c, gg), widx, rc), hzj, ne)
          +ph2 = WL.c2g_ph_sel(U32.is_eq(ic2, c), C2gP3{}, C2gP0{})
          +erec = WL.c2gv_frame(d, hlt_d, c, gg, hlay, hfit, p, ph2, ic2, 0, 0,
            WL.c2g_next_inv(ic, c, hc_2p31, hic), t3, v2, hdt3, j, hzj, hj)
          Equal.trans(U32, EV.EV.vget(WL.c2gv(p, ph2, ic2, 0, 0, c, gg, t3, v2), j),
            EV.EV.vget(t3, j), EV.EV.vget(t, j), erec, e3)

def WL.fill_c2g_preserves_ge_gmask(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +j: U32, +hzj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +hj: {Nat.is_le(U32.to_nat(G.off_gmask(c, gg)), U32.to_nat(j)) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, a)), j) == EV.EV.vget(EV.EV.view(a), j) : U32}:
  +fuel = Nat.add(Nat.mul(U32.to_nat(c), 32n), 64n)
  +hc0 : {U32.is_lt(0, c) == True{} : Bool} = TB.TB.u32_lt_of_nat(0, c, hc_pos)
  WL.with_arr_view_td(
    {EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, a)), j) == EV.EV.vget(EV.EV.view(a), j) : U32},
    a, d, hd,
    +m0 => +em0 => +hdm => b => +eb =>
      +evb : {EV.EV.view(b) == m0 : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr, EV.EV.view(b), EV.EV.view(a), m0,
          Equal.cong(Array<U32>, EV.EV.Tr, x => EV.EV.view(x), b, a, eb),
          Equal.sym(EV.EV.Tr, m0, EV.EV.view(a), em0))
      +eview = WL.fill_c2g_view(c, gg, b, m0, evb)
      +ef = WL.c2gv_frame(d, hlt_d, c, gg, hlay, hfit, fuel, C2gP0{}, 0, 0, 0,
        WL.or_true_l(U32.is_lt(0, c), False{}, hc0),
        m0, EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), 0)), hdm, j, hzj, hj)
      +eboth = Equal.trans(U32, EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, b)), j), EV.EV.vget(m0, j),
        EV.EV.vget(EV.EV.view(a), j),
        Equal.trans(U32, EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, b)), j),
          EV.EV.vget(WL.c2gv(fuel, C2gP0{}, 0, 0, 0, c, gg, m0, EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), 0))), j),
          EV.EV.vget(m0, j),
          Equal.cong(EV.EV.Tr, U32, tr => EV.EV.vget(tr, j),
            EV.EV.view(T.fill_c2g(c, gg, b)),
            WL.c2gv(fuel, C2gP0{}, 0, 0, 0, c, gg, m0, EV.EV.vget(m0, U32.add(G.off_cpack(c, gg), 0))), eview),
          ef),
        Equal.cong(EV.EV.Tr, U32, tr => EV.EV.vget(tr, j), m0, EV.EV.view(a), em0))
      %eb : {EV.EV.vget(EV.EV.view(T.c2g_go(fuel, 0, 0, 0, 0, c, gg, Array.get(U32, _, U32.add(G.off_cpack(c, gg), 0)))), j)
             == EV.EV.vget(EV.EV.view(a), j) : U32}
      eboth)

def WL.fill_c2g_preserves_gpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +g: U32, +hg: {U32.is_lt(g, gg) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, a)), U32.add(G.off_gpack(c, gg), g))
   == EV.EV.vget(EV.EV.view(a), U32.add(G.off_gpack(c, gg), g)) : U32}:
  +j = U32.add(G.off_gpack(c, gg), g)
  +rg = WL.gpack_range(d, c, gg, hlay, hfit, g, hg)
  +hzj = WL.cr_zf(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rg)
  +hlo = WL.cr_lo(d, G.off_gpack(c, gg), G.off_cpack(c, gg), j, rg)
  +hj = NatProof.Nat.is_le_trans(U32.to_nat(G.off_gmask(c, gg)), U32.to_nat(G.off_gpack(c, gg)),
    U32.to_nat(j), WL.off_gmask_le_gpack(c, gg, hlay), hlo)
  WL.fill_c2g_preserves_ge_gmask(d, hlt_d, c, gg, hlay, hfit, hc_pos, a, hd, j, hzj, hj)

def WL.fill_c2g_preserves_cpack(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +i: U32, +hi: {U32.is_lt(i, c) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, a)), U32.add(G.off_cpack(c, gg), i))
   == EV.EV.vget(EV.EV.view(a), U32.add(G.off_cpack(c, gg), i)) : U32}:
  +j = U32.add(G.off_cpack(c, gg), i)
  +rc = WL.cpack_range(d, c, gg, hlay, hfit, i, hi)
  +hzj = WL.cr_zf(d, G.off_cpack(c, gg), G.off_gcls(c, gg), j, rc)
  +hlo = WL.cr_lo(d, G.off_cpack(c, gg), G.off_gcls(c, gg), j, rc)
  +hgm_cp = NatProof.Nat.is_le_trans(U32.to_nat(G.off_gmask(c, gg)), U32.to_nat(G.off_gpack(c, gg)),
    U32.to_nat(G.off_cpack(c, gg)), WL.off_gmask_le_gpack(c, gg, hlay), WL.off_gpack_le_cpack(c, gg, hlay))
  +hj = NatProof.Nat.is_le_trans(U32.to_nat(G.off_gmask(c, gg)), U32.to_nat(G.off_cpack(c, gg)),
    U32.to_nat(j), hgm_cp, hlo)
  WL.fill_c2g_preserves_ge_gmask(d, hlt_d, c, gg, hlay, hfit, hc_pos, a, hd, j, hzj, hj)

# ---------------------------------------------------------------------------
# Item 5 (Combined): End-to-end table fill feedback specification.
# ---------------------------------------------------------------------------

def WL.cmp_is_eq(+q: Cmp) -> Bool:
  match q:
    case EQ{}:
      True{}
    case LT{}:
      False{}
    case GT{}:
      False{}

def WL.word_cmp_fin_false_eq_eq(+b: Bool) ->
  {WL.cmp_is_eq(Word.cmp.fin(b, False{}, EQ{})) == Bool.not(b) : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def WL.word_cmp_fin_false_gt(+b: Bool) ->
  {Word.cmp.fin(b, False{}, GT{}) == GT{} : Cmp}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def WL.word_cmp_fin_false_eq_lt(+b: Bool) ->
  {Cmp.is_lt(Word.cmp.fin(b, False{}, EQ{})) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def WL.word_cmp_fin_false_gt_lt(+b: Bool) ->
  {Cmp.is_lt(Word.cmp.fin(b, False{}, GT{})) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def WL.word_cmp_zero_not_lt_split(+b: Bool, +mp: Nat, +tp: Word(mp), +c: Cmp,
    +ec: {c == Word.cmp(mp, tp, Word.zero(mp)) : Cmp},
    +ih: {Cmp.is_lt(Word.cmp(mp, tp, Word.zero(mp))) == False{} : Bool}) ->
  {Cmp.is_lt(Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp)))) == False{} : Bool}:
  match c ec:
    case LT{} ec2:
      +ht : {Cmp.is_lt(Word.cmp(mp, tp, Word.zero(mp))) == True{} : Bool} =
        Equal.cong(Cmp, Bool, q => Cmp.is_lt(q), Word.cmp(mp, tp, Word.zero(mp)), LT{},
          Equal.sym(Cmp, LT{}, Word.cmp(mp, tp, Word.zero(mp)), ec2))
      Empty.absurd({Cmp.is_lt(Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp)))) == False{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Cmp.is_lt(Word.cmp(mp, tp, Word.zero(mp))), True{},
          Equal.sym(Bool, Cmp.is_lt(Word.cmp(mp, tp, Word.zero(mp))), False{}, ih), ht)))
    case EQ{} ec2:
      Equal.trans(Bool,
        Cmp.is_lt(Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp)))),
        Cmp.is_lt(Word.cmp.fin(b, False{}, EQ{})),
        False{},
        Equal.cong(Cmp, Bool, q => Cmp.is_lt(Word.cmp.fin(b, False{}, q)),
          Word.cmp(mp, tp, Word.zero(mp)), EQ{},
          Equal.sym(Cmp, EQ{}, Word.cmp(mp, tp, Word.zero(mp)), ec2)),
        WL.word_cmp_fin_false_eq_lt(b))
    case GT{} ec2:
      Equal.trans(Bool,
        Cmp.is_lt(Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp)))),
        Cmp.is_lt(Word.cmp.fin(b, False{}, GT{})),
        False{},
        Equal.cong(Cmp, Bool, q => Cmp.is_lt(Word.cmp.fin(b, False{}, q)),
          Word.cmp(mp, tp, Word.zero(mp)), GT{},
          Equal.sym(Cmp, GT{}, Word.cmp(mp, tp, Word.zero(mp)), ec2)),
        WL.word_cmp_fin_false_gt_lt(b))

def WL.word_cmp_zero_not_lt(+m: Nat, +t: Word(m)) ->
  {Cmp.is_lt(Word.cmp(m, t, Word.zero(m))) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+mp:
      match t:
        case WCon{+b, +tp}:
          WL.word_cmp_zero_not_lt_split(b, mp, tp, Word.cmp(mp, tp, Word.zero(mp)), {==},
            WL.word_cmp_zero_not_lt(mp, tp))

def WL.word_zero_of_cmp_zero_eq_split(+b: Bool, +mp: Nat, +tp: Word(mp), +c: Cmp,
    +ec: {c == Word.cmp(mp, tp, Word.zero(mp)) : Cmp},
    +hnlt: {Cmp.is_lt(Word.cmp(mp, tp, Word.zero(mp))) == False{} : Bool},
    +heq: {Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp))) == EQ{} : Cmp},
    +ih: {Arr.Arr.word_zero_from(0n, mp, tp) == True{} : Bool}) ->
  {Bool.and(Bool.not(b), Arr.Arr.word_zero_from(0n, mp, tp)) == True{} : Bool}:
  match c ec:
    case LT{} ec2:
      +ht : {Cmp.is_lt(Word.cmp(mp, tp, Word.zero(mp))) == True{} : Bool} =
        Equal.cong(Cmp, Bool, q => Cmp.is_lt(q), Word.cmp(mp, tp, Word.zero(mp)), LT{},
          Equal.sym(Cmp, LT{}, Word.cmp(mp, tp, Word.zero(mp)), ec2))
      Empty.absurd({Bool.and(Bool.not(b), Arr.Arr.word_zero_from(0n, mp, tp)) == True{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Cmp.is_lt(Word.cmp(mp, tp, Word.zero(mp))), True{},
          Equal.sym(Bool, Cmp.is_lt(Word.cmp(mp, tp, Word.zero(mp))), False{}, hnlt), ht)))
    case GT{} ec2:
      +egt : {Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp))) == GT{} : Cmp} =
        Equal.trans(Cmp,
          Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp))),
          Word.cmp.fin(b, False{}, GT{}),
          GT{},
          Equal.cong(Cmp, Cmp, q => Word.cmp.fin(b, False{}, q),
            Word.cmp(mp, tp, Word.zero(mp)), GT{},
            Equal.sym(Cmp, GT{}, Word.cmp(mp, tp, Word.zero(mp)), ec2)),
          WL.word_cmp_fin_false_gt(b))
      +ef : {WL.cmp_is_eq(Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp)))) == False{} : Bool} =
        Equal.cong(Cmp, Bool, q => WL.cmp_is_eq(q),
          Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp))), GT{}, egt)
      +etr : {WL.cmp_is_eq(Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp)))) == True{} : Bool} =
        Equal.cong(Cmp, Bool, q => WL.cmp_is_eq(q),
          Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp))), EQ{}, heq)
      Empty.absurd({Bool.and(Bool.not(b), Arr.Arr.word_zero_from(0n, mp, tp)) == True{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{},
          WL.cmp_is_eq(Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp)))), True{},
          Equal.sym(Bool, WL.cmp_is_eq(Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp)))), False{}, ef), etr)))
    case EQ{} ec2:
      +hb : {Bool.not(b) == True{} : Bool} =
        Equal.trans(Bool,
          Bool.not(b),
          WL.cmp_is_eq(Word.cmp.fin(b, False{}, EQ{})),
          True{},
          Equal.sym(Bool, WL.cmp_is_eq(Word.cmp.fin(b, False{}, EQ{})), Bool.not(b),
            WL.word_cmp_fin_false_eq_eq(b)),
          Equal.trans(Bool,
            WL.cmp_is_eq(Word.cmp.fin(b, False{}, EQ{})),
            WL.cmp_is_eq(Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp)))),
            True{},
            Equal.cong(Cmp, Bool, q => WL.cmp_is_eq(Word.cmp.fin(b, False{}, q)),
              EQ{}, Word.cmp(mp, tp, Word.zero(mp)), ec2),
            Equal.cong(Cmp, Bool, q => WL.cmp_is_eq(q),
              Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp))), EQ{}, heq)))
      Logic.Proof.and_intro(Bool.not(b), Arr.Arr.word_zero_from(0n, mp, tp), hb, ih)

def WL.word_zero_of_cmp_zero_eq_rec(+b: Bool, +mp: Nat, +tp: Word(mp), +c: Cmp,
    +ec: {c == Word.cmp(mp, tp, Word.zero(mp)) : Cmp},
    +hnlt: {Cmp.is_lt(Word.cmp(mp, tp, Word.zero(mp))) == False{} : Bool},
    +heq: {Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp))) == EQ{} : Cmp}) ->
  {Word.cmp(mp, tp, Word.zero(mp)) == EQ{} : Cmp}:
  match c ec:
    case LT{} ec2:
      +ht = Equal.cong(Cmp, Bool, q => Cmp.is_lt(q), Word.cmp(mp, tp, Word.zero(mp)), LT{},
          Equal.sym(Cmp, LT{}, Word.cmp(mp, tp, Word.zero(mp)), ec2))
      Empty.absurd({Word.cmp(mp, tp, Word.zero(mp)) == EQ{} : Cmp},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Cmp.is_lt(Word.cmp(mp, tp, Word.zero(mp))), True{},
          Equal.sym(Bool, Cmp.is_lt(Word.cmp(mp, tp, Word.zero(mp))), False{}, hnlt), ht)))
    case GT{} ec2:
      +egt : {Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp))) == GT{} : Cmp} =
        Equal.trans(Cmp,
          Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp))),
          Word.cmp.fin(b, False{}, GT{}),
          GT{},
          Equal.cong(Cmp, Cmp, q => Word.cmp.fin(b, False{}, q),
            Word.cmp(mp, tp, Word.zero(mp)), GT{},
            Equal.sym(Cmp, GT{}, Word.cmp(mp, tp, Word.zero(mp)), ec2)),
          WL.word_cmp_fin_false_gt(b))
      +ef = Equal.cong(Cmp, Bool, q => WL.cmp_is_eq(q),
        Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp))), GT{}, egt)
      +etr = Equal.cong(Cmp, Bool, q => WL.cmp_is_eq(q),
        Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp))), EQ{}, heq)
      Empty.absurd({Word.cmp(mp, tp, Word.zero(mp)) == EQ{} : Cmp},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{},
          WL.cmp_is_eq(Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp)))), True{},
          Equal.sym(Bool, WL.cmp_is_eq(Word.cmp.fin(b, False{}, Word.cmp(mp, tp, Word.zero(mp)))), False{}, ef), etr)))
    case EQ{} ec2:
      Equal.sym(Cmp, EQ{}, Word.cmp(mp, tp, Word.zero(mp)), ec2)

def WL.word_zero_of_cmp_zero_eq(+m: Nat, +t: Word(m),
    +heq: {Word.cmp(m, t, Word.zero(m)) == EQ{} : Cmp}) ->
  {Arr.Arr.word_zero_from(0n, m, t) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+mp:
      match t:
        case WCon{+b, +tp}:
          +hnlt = WL.word_cmp_zero_not_lt(mp, tp)
          +heq_tp = WL.word_zero_of_cmp_zero_eq_rec(b, mp, tp, Word.cmp(mp, tp, Word.zero(mp)), {==}, hnlt, heq)
          +ih = WL.word_zero_of_cmp_zero_eq(mp, tp, heq_tp)
          WL.word_zero_of_cmp_zero_eq_split(b, mp, tp, Word.cmp(mp, tp, Word.zero(mp)), {==}, hnlt, heq, ih)

def WL.word_cmp_fin_gt_is_gt(+b1: Bool, +b2: Bool) ->
  {Word.cmp.fin(b1, b2, GT{}) == GT{} : Cmp}:
  match b1 b2:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def WL.word_le_step(+b: Bool, +bl: Bool, +mp: Nat, +tp: Word(mp), +tl: Word(mp), +c: Cmp,
    +ec: {c == Word.cmp(mp, tp, tl) : Cmp},
    +hle: {Cmp.is_le(Word.cmp.fin(b, bl, Word.cmp(mp, tp, tl))) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp(mp, tp, tl)) == True{} : Bool}:
  match c ec:
    case LT{} ec2:
      Equal.cong(Cmp, Bool, q => Cmp.is_le(q), Word.cmp(mp, tp, tl), LT{},
        Equal.sym(Cmp, LT{}, Word.cmp(mp, tp, tl), ec2))
    case EQ{} ec2:
      Equal.cong(Cmp, Bool, q => Cmp.is_le(q), Word.cmp(mp, tp, tl), EQ{},
        Equal.sym(Cmp, EQ{}, Word.cmp(mp, tp, tl), ec2))
    case GT{} ec2:
      +egt : {Word.cmp.fin(b, bl, Word.cmp(mp, tp, tl)) == GT{} : Cmp} =
        Equal.trans(Cmp,
          Word.cmp.fin(b, bl, Word.cmp(mp, tp, tl)),
          Word.cmp.fin(b, bl, GT{}),
          GT{},
          Equal.cong(Cmp, Cmp, q => Word.cmp.fin(b, bl, q),
            Word.cmp(mp, tp, tl), GT{}, Equal.sym(Cmp, GT{}, Word.cmp(mp, tp, tl), ec2)),
          WL.word_cmp_fin_gt_is_gt(b, bl))
      +ef : {Cmp.is_le(Word.cmp.fin(b, bl, Word.cmp(mp, tp, tl))) == False{} : Bool} =
        Equal.cong(Cmp, Bool, q => Cmp.is_le(q),
          Word.cmp.fin(b, bl, Word.cmp(mp, tp, tl)), GT{}, egt)
      Empty.absurd({Cmp.is_le(Word.cmp(mp, tp, tl)) == True{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{},
          Cmp.is_le(Word.cmp.fin(b, bl, Word.cmp(mp, tp, tl))), True{},
          Equal.sym(Bool, Cmp.is_le(Word.cmp.fin(b, bl, Word.cmp(mp, tp, tl))), False{}, ef), hle)))

def WL.word_zf_of_le_zero_split(+m: Nat, +w: Word(m), +c: Cmp,
    +ec: {c == Word.cmp(m, w, Word.zero(m)) : Cmp},
    +hnlt: {Cmp.is_lt(Word.cmp(m, w, Word.zero(m))) == False{} : Bool},
    +hle: {Cmp.is_le(Word.cmp(m, w, Word.zero(m))) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(0n, m, w) == True{} : Bool}:
  match c ec:
    case LT{} ec2:
      +ht = Equal.cong(Cmp, Bool, q => Cmp.is_lt(q), Word.cmp(m, w, Word.zero(m)), LT{},
        Equal.sym(Cmp, LT{}, Word.cmp(m, w, Word.zero(m)), ec2))
      Empty.absurd({Arr.Arr.word_zero_from(0n, m, w) == True{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Cmp.is_lt(Word.cmp(m, w, Word.zero(m))), True{},
          Equal.sym(Bool, Cmp.is_lt(Word.cmp(m, w, Word.zero(m))), False{}, hnlt), ht)))
    case GT{} ec2:
      +ef = Equal.cong(Cmp, Bool, q => Cmp.is_le(q), Word.cmp(m, w, Word.zero(m)), GT{},
        Equal.sym(Cmp, GT{}, Word.cmp(m, w, Word.zero(m)), ec2))
      Empty.absurd({Arr.Arr.word_zero_from(0n, m, w) == True{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Cmp.is_le(Word.cmp(m, w, Word.zero(m))), True{},
          Equal.sym(Bool, Cmp.is_le(Word.cmp(m, w, Word.zero(m))), False{}, ef), hle)))
    case EQ{} ec2:
      WL.word_zero_of_cmp_zero_eq(m, w, Equal.sym(Cmp, EQ{}, Word.cmp(m, w, Word.zero(m)), ec2))

def WL.word_zf_of_le(+k: Nat, +m: Nat, +w: Word(m), +wl: Word(m),
    +hlim: {Arr.Arr.word_zero_from(k, m, wl) == True{} : Bool},
    +hle: {Cmp.is_le(Word.cmp(m, w, wl)) == True{} : Bool}) ->
  {Arr.Arr.word_zero_from(k, m, w) == True{} : Bool}:
  match k m:
    case _ 0n:
      {==}
    case 0n 1n+mp:
      +ewl : {wl == Word.zero(1n+mp) : Word(1n+mp)} = Arr.Arr.word_eq_zero(1n+mp, wl, hlim)
      +hle0 : {Cmp.is_le(Word.cmp(1n+mp, w, Word.zero(1n+mp))) == True{} : Bool} =
        %ewl : {Cmp.is_le(Word.cmp(1n+mp, w, _)) == True{} : Bool}
        hle
      WL.word_zf_of_le_zero_split(1n+mp, w, Word.cmp(1n+mp, w, Word.zero(1n+mp)), {==},
        WL.word_cmp_zero_not_lt(1n+mp, w), hle0)
    case 1n+kp 1n+mp:
      match w wl:
        case WCon{+b, +tp} WCon{+bl, +tl}:
          +hst = WL.word_le_step(b, bl, mp, tp, tl, Word.cmp(mp, tp, tl), {==}, hle)
          WL.word_zf_of_le(kp, mp, tp, tl, hlim, hst)

def WL.u32_zf_of_le(+k: Nat, +u: U32, +lim: U32,
    +hlim: {Arr.Arr.u32_zero_from(k, lim) == True{} : Bool},
    +hle: {U32.is_le(u, lim) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(k, u) == True{} : Bool}:
  match u lim:
    case U32{+wu} U32{+wl}:
      WL.word_zf_of_le(k, 32n, wu, wl, hlim, hle)

def WL.c_zf13(+c: U32, +hc: {U32.is_le(c, 4096) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(13n, c) == True{} : Bool}:
  WL.u32_zf_of_le(13n, c, 4096, {==}, hc)

def WL.c_zf28(+c: U32, +hc: {U32.is_le(c, 4096) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool}:
  WL.u32_zf_of_le(28n, c, 4096, {==}, hc)

def WL.gg_zf16(+gg: U32, +hgg: {U32.is_le(gg, 65535) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(16n, gg) == True{} : Bool}:
  WL.u32_zf_of_le(16n, gg, 65535, {==}, hgg)

def WL.word_at_ok(+ws: +List<+List<Nat>>, +i: Nat,
    +hw: {WL.words_ok(ws) == True{} : Bool},
    +hi: {Nat.is_lt(i, List.length(&2, +List<Nat>, ws)) == True{} : Bool}) ->
  {WL.word_ok(WL.word_at(ws, i)) == True{} : Bool}:
  match ws i:
    case Con{+w, +rest} 0n:
      Logic.Proof.and_true_l(WL.word_ok(w), WL.words_ok(rest), hw)
    case Con{+w, +rest} 1n+ip:
      WL.word_at_ok(rest, ip, Logic.Proof.and_true_r(WL.word_ok(w), WL.words_ok(rest), hw), hi)
    case Nil{} 0n:
      Empty.absurd({WL.word_ok(WL.word_at(Nil{}, 0n)) == True{} : Bool},
        Logic.Proof.false_ne_true(hi))
    case Nil{} 1n+ip:
      Empty.absurd({WL.word_ok(WL.word_at(Nil{}, 1n+ip)) == True{} : Bool},
        Logic.Proof.false_ne_true(hi))

def WL.word_at_all_az(+ws: +List<+List<Nat>>, +i: Nat,
    +hw: {WL.words_ok(ws) == True{} : Bool},
    +hi: {Nat.is_lt(i, List.length(&2, +List<Nat>, ws)) == True{} : Bool}) ->
  {WL.all_az_nat(WL.word_at(ws, i)) == True{} : Bool}:
  +h = WL.word_at_ok(ws, i, hw, hi)
  Logic.Proof.and_true_r(Nat.is_eq(List.length(&2, Nat, WL.word_at(ws, i)), 5n),
    WL.all_az_nat(WL.word_at(ws, i)), h)

# Pack contents and depth across fill_g -> fill_c -> fill_zob.
def WL.with_fill_g(-R: Type, +d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +gtext: String, +hvg: {M.valid_text(gtext) == True{} : Bool},
    +hle: {Nat.is_le(List.length(&2, +List<Nat>, M.words_of_text(gtext)), U32.to_nat(gg)) == True{} : Bool},
    +g: U32, +hg: {Nat.is_lt(U32.to_nat(g), List.length(&2, +List<Nat>, M.words_of_text(gtext))) == True{} : Bool},
    k: (@a1: Array<U32> ->
        Arr.Arr.Depth(U32, d, a1) ->
        {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a1), U32.add(G.off_gpack(c, gg), g)))
         == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(gtext), U32.to_nat(g))) : +List<Nat>} ->
        {a1 == T.fill_g(gtext, c, gg, a) : Array<U32>} -> R)) -> R:
  WL.dup_use(R, a,
    a_d => a_rest => +ea_d => +ea_rest =>
      WL.dup_use(R, a_rest,
        a_u => a_run => +ea_u => +ea_run =>
          +ea_u_orig : {a_u == a : Array<U32>} = Equal.trans(Array<U32>, a_u, a_rest, a, ea_u, ea_rest)
          +ea_run_orig : {a_run == a : Array<U32>} = Equal.trans(Array<U32>, a_run, a_rest, a, ea_run, ea_rest)
          +hd_d = Arr.Arr.depth_transport(U32, d, a, a_d, Equal.sym(Array<U32>, a_d, a, ea_d), hd)
          +hd_u = Arr.Arr.depth_transport(U32, d, a, a_u, Equal.sym(Array<U32>, a_u, a, ea_u_orig), hd)
          +hd1 : Arr.Arr.Depth(U32, d, T.fill_g(gtext, c, gg, a_run)) =
            Arr.Arr.depth_transport(U32, d, T.fill_g(gtext, c, gg, a_d), T.fill_g(gtext, c, gg, a_run),
              Equal.cong(Array<U32>, Array<U32>, x => T.fill_g(gtext, c, gg, x), a_d, a_run,
                Equal.trans(Array<U32>, a_d, a, a_run, ea_d, Equal.sym(Array<U32>, a_run, a, ea_run_orig))),
              WL.fill_g_depth(d, hlt_d, c, gg, hlay, a_d, hd_d, gtext, hvg))
          +eg1 =
            Equal.trans(+List<Nat>,
              TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, a_run)), U32.add(G.off_gpack(c, gg), g))),
              TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, a_u)), U32.add(G.off_gpack(c, gg), g))),
              WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(gtext), U32.to_nat(g))),
              Equal.cong(Array<U32>, +List<Nat>,
                x => TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_g(gtext, c, gg, x)), U32.add(G.off_gpack(c, gg), g))),
                a_run, a_u,
                Equal.trans(Array<U32>, a_run, a, a_u, ea_run_orig, Equal.sym(Array<U32>, a_u, a, ea_u_orig))),
              WL.fill_g_unpack(d, hlt_d, c, gg, hlay, hfit, a_u, hd_u, gtext, hvg, hle, g, hg))
          +eq1 : {T.fill_g(gtext, c, gg, a_run) == T.fill_g(gtext, c, gg, a) : Array<U32>} =
            Equal.cong(Array<U32>, Array<U32>, x => T.fill_g(gtext, c, gg, x), a_run, a, ea_run_orig)
          k(T.fill_g(gtext, c, gg, a_run), hd1, eg1, eq1)))

def WL.with_fill_c(-R: Type, +d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc28: {Arr.Arr.u32_zero_from(28n, c) == True{} : Bool},
    a1: Array<U32>, +hd1: Arr.Arr.Depth(U32, d, a1),
    +ctext: String, +hvc: {M.valid_text(ctext) == True{} : Bool},
    +hle: {Nat.is_le(List.length(&2, +List<Nat>, M.words_of_text(ctext)), U32.to_nat(c)) == True{} : Bool},
    +g: U32, +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +i: U32, +hi_nat: {Nat.is_lt(U32.to_nat(i), List.length(&2, +List<Nat>, M.words_of_text(ctext))) == True{} : Bool},
    k: (@a2: Array<U32> ->
        Arr.Arr.Depth(U32, d, a2) ->
        {EV.EV.vget(EV.EV.view(a2), U32.add(G.off_gpack(c, gg), g))
         == EV.EV.vget(EV.EV.view(a1), U32.add(G.off_gpack(c, gg), g)) : U32} ->
        {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a2), U32.add(G.off_cpack(c, gg), i)))
         == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(ctext), U32.to_nat(i))) : +List<Nat>} ->
        {a2 == T.fill_c(ctext, c, gg, a1) : Array<U32>} -> R)) -> R:
  WL.dup_use(R, a1,
    a_d => a_rest1 => +ea_d => +ea_r1 =>
      WL.dup_use(R, a_rest1,
        a_g => a_rest2 => +ea_g => +ea_r2 =>
          WL.dup_use(R, a_rest2,
            a_u => a_run => +ea_u => +ea_run =>
              +ea_g_orig : {a_g == a1 : Array<U32>} = Equal.trans(Array<U32>, a_g, a_rest1, a1, ea_g, ea_r1)
              +ea_r2_orig : {a_rest2 == a1 : Array<U32>} = Equal.trans(Array<U32>, a_rest2, a_rest1, a1, ea_r2, ea_r1)
              +ea_u_orig : {a_u == a1 : Array<U32>} = Equal.trans(Array<U32>, a_u, a_rest2, a1, ea_u, ea_r2_orig)
              +ea_run_orig : {a_run == a1 : Array<U32>} = Equal.trans(Array<U32>, a_run, a_rest2, a1, ea_run, ea_r2_orig)
              +hd_d = Arr.Arr.depth_transport(U32, d, a1, a_d, Equal.sym(Array<U32>, a_d, a1, ea_d), hd1)
              +hd_g = Arr.Arr.depth_transport(U32, d, a1, a_g, Equal.sym(Array<U32>, a_g, a1, ea_g_orig), hd1)
              +hd_u = Arr.Arr.depth_transport(U32, d, a1, a_u, Equal.sym(Array<U32>, a_u, a1, ea_u_orig), hd1)
              +hd2 : Arr.Arr.Depth(U32, d, T.fill_c(ctext, c, gg, a_run)) =
                Arr.Arr.depth_transport(U32, d, T.fill_c(ctext, c, gg, a_d), T.fill_c(ctext, c, gg, a_run),
                  Equal.cong(Array<U32>, Array<U32>, x => T.fill_c(ctext, c, gg, x), a_d, a_run,
                    Equal.trans(Array<U32>, a_d, a1, a_run, ea_d, Equal.sym(Array<U32>, a_run, a1, ea_run_orig))),
                  WL.fill_c_depth(d, hlt_d, c, gg, hlay, a_d, hd_d, ctext, hvc))
              +eg2 : {EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, a_run)), U32.add(G.off_gpack(c, gg), g))
                      == EV.EV.vget(EV.EV.view(a1), U32.add(G.off_gpack(c, gg), g)) : U32} =
                Equal.trans(U32,
                  EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, a_run)), U32.add(G.off_gpack(c, gg), g)),
                  EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, a_g)), U32.add(G.off_gpack(c, gg), g)),
                  EV.EV.vget(EV.EV.view(a1), U32.add(G.off_gpack(c, gg), g)),
                  Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, x)), U32.add(G.off_gpack(c, gg), g)),
                    a_run, a_g, Equal.trans(Array<U32>, a_run, a1, a_g, ea_run_orig, Equal.sym(Array<U32>, a_g, a1, ea_g_orig))),
                  Equal.trans(U32,
                    EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, a_g)), U32.add(G.off_gpack(c, gg), g)),
                    EV.EV.vget(EV.EV.view(a_g), U32.add(G.off_gpack(c, gg), g)),
                    EV.EV.vget(EV.EV.view(a1), U32.add(G.off_gpack(c, gg), g)),
                    WL.fill_c_preserves_gpack(d, hlt_d, c, gg, hlay, hfit, hc28, a_g, hd_g, ctext, hvc, hle, g, hg),
                    Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(x), U32.add(G.off_gpack(c, gg), g)),
                      a_g, a1, ea_g_orig)))
              +ec2 =
                Equal.trans(+List<Nat>,
                  TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, a_run)), U32.add(G.off_cpack(c, gg), i))),
                  TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, a_u)), U32.add(G.off_cpack(c, gg), i))),
                  WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(ctext), U32.to_nat(i))),
                  Equal.cong(Array<U32>, +List<Nat>,
                    x => TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(T.fill_c(ctext, c, gg, x)), U32.add(G.off_cpack(c, gg), i))),
                    a_run, a_u, Equal.trans(Array<U32>, a_run, a1, a_u, ea_run_orig, Equal.sym(Array<U32>, a_u, a1, ea_u_orig))),
                  WL.fill_c_unpack(d, hlt_d, c, gg, hlay, hfit, hc28, a_u, hd_u, ctext, hvc, hle, i, hi_nat))
              +eq2 = Equal.cong(Array<U32>, Array<U32>, x => T.fill_c(ctext, c, gg, x), a_run, a1, ea_run_orig)
              k(T.fill_c(ctext, c, gg, a_run), hd2, eg2, ec2, eq2))))

def WL.with_fill_zob(-R: Type, +d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    a2: Array<U32>, +hd2: Arr.Arr.Depth(U32, d, a2),
    +g: U32, +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +i: U32, +hi: {U32.is_lt(i, c) == True{} : Bool},
    k: (@a3: Array<U32> ->
        Arr.Arr.Depth(U32, d, a3) ->
        {EV.EV.vget(EV.EV.view(a3), U32.add(G.off_gpack(c, gg), g))
         == EV.EV.vget(EV.EV.view(a2), U32.add(G.off_gpack(c, gg), g)) : U32} ->
        {EV.EV.vget(EV.EV.view(a3), U32.add(G.off_cpack(c, gg), i))
         == EV.EV.vget(EV.EV.view(a2), U32.add(G.off_cpack(c, gg), i)) : U32} ->
        {a3 == T.fill_zob(c, gg, a2) : Array<U32>} -> R)) -> R:
  WL.dup_use(R, a2,
    a_d => a_rest1 => +ea_d => +ea_r1 =>
      WL.dup_use(R, a_rest1,
        a_g => a_rest2 => +ea_g => +ea_r2 =>
          WL.dup_use(R, a_rest2,
            a_c => a_run => +ea_c => +ea_run =>
              +ea_g_orig : {a_g == a2 : Array<U32>} = Equal.trans(Array<U32>, a_g, a_rest1, a2, ea_g, ea_r1)
              +ea_r2_orig : {a_rest2 == a2 : Array<U32>} = Equal.trans(Array<U32>, a_rest2, a_rest1, a2, ea_r2, ea_r1)
              +ea_c_orig : {a_c == a2 : Array<U32>} = Equal.trans(Array<U32>, a_c, a_rest2, a2, ea_c, ea_r2_orig)
              +ea_run_orig : {a_run == a2 : Array<U32>} = Equal.trans(Array<U32>, a_run, a_rest2, a2, ea_run, ea_r2_orig)
              +hd_d = Arr.Arr.depth_transport(U32, d, a2, a_d, Equal.sym(Array<U32>, a_d, a2, ea_d), hd2)
              +hd_g = Arr.Arr.depth_transport(U32, d, a2, a_g, Equal.sym(Array<U32>, a_g, a2, ea_g_orig), hd2)
              +hd_c = Arr.Arr.depth_transport(U32, d, a2, a_c, Equal.sym(Array<U32>, a_c, a2, ea_c_orig), hd2)
              +hd3 : Arr.Arr.Depth(U32, d, T.fill_zob(c, gg, a_run)) =
                Arr.Arr.depth_transport(U32, d, T.fill_zob(c, gg, a_d), T.fill_zob(c, gg, a_run),
                  Equal.cong(Array<U32>, Array<U32>, x => T.fill_zob(c, gg, x), a_d, a_run,
                    Equal.trans(Array<U32>, a_d, a2, a_run, ea_d, Equal.sym(Array<U32>, a_run, a2, ea_run_orig))),
                  WL.fill_zob_depth(d, c, gg, a_d, hd_d))
              +eg3 =
                Equal.trans(U32,
                  EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, a_run)), U32.add(G.off_gpack(c, gg), g)),
                  EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, a_g)), U32.add(G.off_gpack(c, gg), g)),
                  EV.EV.vget(EV.EV.view(a2), U32.add(G.off_gpack(c, gg), g)),
                  Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, x)), U32.add(G.off_gpack(c, gg), g)),
                    a_run, a_g, Equal.trans(Array<U32>, a_run, a2, a_g, ea_run_orig, Equal.sym(Array<U32>, a_g, a2, ea_g_orig))),
                  Equal.trans(U32,
                    EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, a_g)), U32.add(G.off_gpack(c, gg), g)),
                    EV.EV.vget(EV.EV.view(a_g), U32.add(G.off_gpack(c, gg), g)),
                    EV.EV.vget(EV.EV.view(a2), U32.add(G.off_gpack(c, gg), g)),
                    WL.fill_zob_preserves_gpack(d, hlt_d, c, gg, hlay, hfit, a_g, hd_g, g, hg),
                    Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(x), U32.add(G.off_gpack(c, gg), g)),
                      a_g, a2, ea_g_orig)))
              +ec3 =
                Equal.trans(U32,
                  EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, a_run)), U32.add(G.off_cpack(c, gg), i)),
                  EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, a_c)), U32.add(G.off_cpack(c, gg), i)),
                  EV.EV.vget(EV.EV.view(a2), U32.add(G.off_cpack(c, gg), i)),
                  Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, x)), U32.add(G.off_cpack(c, gg), i)),
                    a_run, a_c, Equal.trans(Array<U32>, a_run, a2, a_c, ea_run_orig, Equal.sym(Array<U32>, a_c, a2, ea_c_orig))),
                  Equal.trans(U32,
                    EV.EV.vget(EV.EV.view(T.fill_zob(c, gg, a_c)), U32.add(G.off_cpack(c, gg), i)),
                    EV.EV.vget(EV.EV.view(a_c), U32.add(G.off_cpack(c, gg), i)),
                    EV.EV.vget(EV.EV.view(a2), U32.add(G.off_cpack(c, gg), i)),
                    WL.fill_zob_preserves_cpack(d, hlt_d, c, gg, hlay, hfit, a_c, hd_c, i, hi),
                    Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(x), U32.add(G.off_cpack(c, gg), i)),
                      a_c, a2, ea_c_orig)))
              +eq3 = Equal.cong(Array<U32>, Array<U32>, x => T.fill_zob(c, gg, x), a_run, a2, ea_run_orig)
              k(T.fill_zob(c, gg, a_run), hd3, eg3, ec3, eq3))))

def WL.with_hh_init_n(-R: Type, +d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +n: U32, +hn: {U32.is_le(n, G.hh_size()) == True{} : Bool},
    a3: Array<U32>, +hd3: Arr.Arr.Depth(U32, d, a3),
    +g: U32, +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +i: U32, +hi: {U32.is_lt(i, c) == True{} : Bool},
    k: (@a4: Array<U32> ->
        Arr.Arr.Depth(U32, d, a4) ->
        {EV.EV.vget(EV.EV.view(a4), U32.add(G.off_gpack(c, gg), g))
         == EV.EV.vget(EV.EV.view(a3), U32.add(G.off_gpack(c, gg), g)) : U32} ->
        {EV.EV.vget(EV.EV.view(a4), U32.add(G.off_cpack(c, gg), i))
         == EV.EV.vget(EV.EV.view(a3), U32.add(G.off_cpack(c, gg), i)) : U32} ->
        {a4 == T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a3) : Array<U32>} -> R)) -> R:
  WL.dup_use(R, a3,
    a_d => a_rest1 => +ea_d => +ea_r1 =>
      WL.dup_use(R, a_rest1,
        a_g => a_rest2 => +ea_g => +ea_r2 =>
          WL.dup_use(R, a_rest2,
            a_c => a_run => +ea_c => +ea_run =>
              +ea_g_orig : {a_g == a3 : Array<U32>} = Equal.trans(Array<U32>, a_g, a_rest1, a3, ea_g, ea_r1)
              +ea_r2_orig : {a_rest2 == a3 : Array<U32>} = Equal.trans(Array<U32>, a_rest2, a_rest1, a3, ea_r2, ea_r1)
              +ea_c_orig : {a_c == a3 : Array<U32>} = Equal.trans(Array<U32>, a_c, a_rest2, a3, ea_c, ea_r2_orig)
              +ea_run_orig : {a_run == a3 : Array<U32>} = Equal.trans(Array<U32>, a_run, a_rest2, a3, ea_run, ea_r2_orig)
              +hd_d = Arr.Arr.depth_transport(U32, d, a3, a_d, Equal.sym(Array<U32>, a_d, a3, ea_d), hd3)
              +hd_g = Arr.Arr.depth_transport(U32, d, a3, a_g, Equal.sym(Array<U32>, a_g, a3, ea_g_orig), hd3)
              +hd_c = Arr.Arr.depth_transport(U32, d, a3, a_c, Equal.sym(Array<U32>, a_c, a3, ea_c_orig), hd3)
              +hd4 : Arr.Arr.Depth(U32, d, T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a_run)) =
                Arr.Arr.depth_transport(U32, d,
                  T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a_d),
                  T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a_run),
                  Equal.cong(Array<U32>, Array<U32>, x => T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), x), a_d, a_run,
                    Equal.trans(Array<U32>, a_d, a3, a_run, ea_d, Equal.sym(Array<U32>, a_run, a3, ea_run_orig))),
                  WL.fill_hh_init_depth_n(d, c, gg, n, a_d, hd_d))
              +eg4 =
                Equal.trans(U32,
                  EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a_run)), U32.add(G.off_gpack(c, gg), g)),
                  EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a_g)), U32.add(G.off_gpack(c, gg), g)),
                  EV.EV.vget(EV.EV.view(a3), U32.add(G.off_gpack(c, gg), g)),
                  Equal.cong(Array<U32>, U32,
                    x => EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), x)), U32.add(G.off_gpack(c, gg), g)),
                    a_run, a_g, Equal.trans(Array<U32>, a_run, a3, a_g, ea_run_orig, Equal.sym(Array<U32>, a_g, a3, ea_g_orig))),
                  Equal.trans(U32,
                    EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a_g)), U32.add(G.off_gpack(c, gg), g)),
                    EV.EV.vget(EV.EV.view(a_g), U32.add(G.off_gpack(c, gg), g)),
                    EV.EV.vget(EV.EV.view(a3), U32.add(G.off_gpack(c, gg), g)),
                    WL.fill_hh_init_preserves_gpack_n(d, hlt_d, c, gg, hlay, hfit, n, hn, a_g, hd_g, g, hg),
                    Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(x), U32.add(G.off_gpack(c, gg), g)),
                      a_g, a3, ea_g_orig)))
              +ec4 =
                Equal.trans(U32,
                  EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a_run)), U32.add(G.off_cpack(c, gg), i)),
                  EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a_c)), U32.add(G.off_cpack(c, gg), i)),
                  EV.EV.vget(EV.EV.view(a3), U32.add(G.off_cpack(c, gg), i)),
                  Equal.cong(Array<U32>, U32,
                    x => EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), x)), U32.add(G.off_cpack(c, gg), i)),
                    a_run, a_c, Equal.trans(Array<U32>, a_run, a3, a_c, ea_run_orig, Equal.sym(Array<U32>, a_c, a3, ea_c_orig))),
                  Equal.trans(U32,
                    EV.EV.vget(EV.EV.view(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a_c)), U32.add(G.off_cpack(c, gg), i)),
                    EV.EV.vget(EV.EV.view(a_c), U32.add(G.off_cpack(c, gg), i)),
                    EV.EV.vget(EV.EV.view(a3), U32.add(G.off_cpack(c, gg), i)),
                    WL.fill_hh_init_preserves_cpack_n(d, hlt_d, c, gg, hlay, hfit, n, hn, a_c, hd_c, i, hi),
                    Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(x), U32.add(G.off_cpack(c, gg), i)),
                      a_c, a3, ea_c_orig)))
              +eq4 = Equal.cong(Array<U32>, Array<U32>, x => T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), x),
                a_run, a3, ea_run_orig)
              k(T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a_run), hd4, eg4, ec4, eq4))))

def WL.with_fill_hh(-R: Type, +d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    a4: Array<U32>, +hd4: Arr.Arr.Depth(U32, d, a4),
    +g: U32, +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +i: U32, +hi: {U32.is_lt(i, c) == True{} : Bool},
    k: (@a5: Array<U32> ->
        Arr.Arr.Depth(U32, d, a5) ->
        {EV.EV.vget(EV.EV.view(a5), U32.add(G.off_gpack(c, gg), g))
         == EV.EV.vget(EV.EV.view(a4), U32.add(G.off_gpack(c, gg), g)) : U32} ->
        {EV.EV.vget(EV.EV.view(a5), U32.add(G.off_cpack(c, gg), i))
         == EV.EV.vget(EV.EV.view(a4), U32.add(G.off_cpack(c, gg), i)) : U32} ->
        {a5 == T.fill_hh(c, gg, a4) : Array<U32>} -> R)) -> R:
  WL.dup_use(R, a4,
    a_d => a_rest1 => +ea_d => +ea_r1 =>
      WL.dup_use(R, a_rest1,
        a_g => a_rest2 => +ea_g => +ea_r2 =>
          WL.dup_use(R, a_rest2,
            a_c => a_run => +ea_c => +ea_run =>
              +ea_g_orig : {a_g == a4 : Array<U32>} = Equal.trans(Array<U32>, a_g, a_rest1, a4, ea_g, ea_r1)
              +ea_r2_orig : {a_rest2 == a4 : Array<U32>} = Equal.trans(Array<U32>, a_rest2, a_rest1, a4, ea_r2, ea_r1)
              +ea_c_orig : {a_c == a4 : Array<U32>} = Equal.trans(Array<U32>, a_c, a_rest2, a4, ea_c, ea_r2_orig)
              +ea_run_orig : {a_run == a4 : Array<U32>} = Equal.trans(Array<U32>, a_run, a_rest2, a4, ea_run, ea_r2_orig)
              +hd_d = Arr.Arr.depth_transport(U32, d, a4, a_d, Equal.sym(Array<U32>, a_d, a4, ea_d), hd4)
              +hd_g = Arr.Arr.depth_transport(U32, d, a4, a_g, Equal.sym(Array<U32>, a_g, a4, ea_g_orig), hd4)
              +hd_c = Arr.Arr.depth_transport(U32, d, a4, a_c, Equal.sym(Array<U32>, a_c, a4, ea_c_orig), hd4)
              +hd5 : Arr.Arr.Depth(U32, d, T.fill_hh(c, gg, a_run)) =
                Arr.Arr.depth_transport(U32, d, T.fill_hh(c, gg, a_d), T.fill_hh(c, gg, a_run),
                  Equal.cong(Array<U32>, Array<U32>, x => T.fill_hh(c, gg, x), a_d, a_run,
                    Equal.trans(Array<U32>, a_d, a4, a_run, ea_d, Equal.sym(Array<U32>, a_run, a4, ea_run_orig))),
                  WL.fill_hh_depth(d, c, gg, a_d, hd_d))
              +eg5 =
                Equal.trans(U32,
                  EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, a_run)), U32.add(G.off_gpack(c, gg), g)),
                  EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, a_g)), U32.add(G.off_gpack(c, gg), g)),
                  EV.EV.vget(EV.EV.view(a4), U32.add(G.off_gpack(c, gg), g)),
                  Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, x)), U32.add(G.off_gpack(c, gg), g)),
                    a_run, a_g, Equal.trans(Array<U32>, a_run, a4, a_g, ea_run_orig, Equal.sym(Array<U32>, a_g, a4, ea_g_orig))),
                  Equal.trans(U32,
                    EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, a_g)), U32.add(G.off_gpack(c, gg), g)),
                    EV.EV.vget(EV.EV.view(a_g), U32.add(G.off_gpack(c, gg), g)),
                    EV.EV.vget(EV.EV.view(a4), U32.add(G.off_gpack(c, gg), g)),
                    WL.fill_hh_preserves_gpack(d, hlt_d, c, gg, hlay, hfit, a_g, hd_g, g, hg),
                    Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(x), U32.add(G.off_gpack(c, gg), g)),
                      a_g, a4, ea_g_orig)))
              +ec5 =
                Equal.trans(U32,
                  EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, a_run)), U32.add(G.off_cpack(c, gg), i)),
                  EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, a_c)), U32.add(G.off_cpack(c, gg), i)),
                  EV.EV.vget(EV.EV.view(a4), U32.add(G.off_cpack(c, gg), i)),
                  Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, x)), U32.add(G.off_cpack(c, gg), i)),
                    a_run, a_c, Equal.trans(Array<U32>, a_run, a4, a_c, ea_run_orig, Equal.sym(Array<U32>, a_c, a4, ea_c_orig))),
                  Equal.trans(U32,
                    EV.EV.vget(EV.EV.view(T.fill_hh(c, gg, a_c)), U32.add(G.off_cpack(c, gg), i)),
                    EV.EV.vget(EV.EV.view(a_c), U32.add(G.off_cpack(c, gg), i)),
                    EV.EV.vget(EV.EV.view(a4), U32.add(G.off_cpack(c, gg), i)),
                    WL.fill_hh_preserves_cpack(d, hlt_d, c, gg, hlay, hfit, a_c, hd_c, i, hi),
                    Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(x), U32.add(G.off_cpack(c, gg), i)),
                      a_c, a4, ea_c_orig)))
              +eq5 = Equal.cong(Array<U32>, Array<U32>, x => T.fill_hh(c, gg, x), a_run, a4, ea_run_orig)
              k(T.fill_hh(c, gg, a_run), hd5, eg5, ec5, eq5))))

def WL.with_fill_c2g(-R: Type, +d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    a5: Array<U32>, +hd5: Arr.Arr.Depth(U32, d, a5),
    +g: U32, +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +i: U32, +hi: {U32.is_lt(i, c) == True{} : Bool},
    k: (@a6: Array<U32> ->
        Arr.Arr.Depth(U32, d, a6) ->
        {EV.EV.vget(EV.EV.view(a6), U32.add(G.off_gpack(c, gg), g))
         == EV.EV.vget(EV.EV.view(a5), U32.add(G.off_gpack(c, gg), g)) : U32} ->
        {EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i))
         == EV.EV.vget(EV.EV.view(a5), U32.add(G.off_cpack(c, gg), i)) : U32} ->
        {a6 == T.fill_c2g(c, gg, a5) : Array<U32>} -> R)) -> R:
  WL.dup_use(R, a5,
    a_d => a_rest1 => +ea_d => +ea_r1 =>
      WL.dup_use(R, a_rest1,
        a_g => a_rest2 => +ea_g => +ea_r2 =>
          WL.dup_use(R, a_rest2,
            a_c => a_run => +ea_c => +ea_run =>
              +ea_g_orig : {a_g == a5 : Array<U32>} = Equal.trans(Array<U32>, a_g, a_rest1, a5, ea_g, ea_r1)
              +ea_r2_orig : {a_rest2 == a5 : Array<U32>} = Equal.trans(Array<U32>, a_rest2, a_rest1, a5, ea_r2, ea_r1)
              +ea_c_orig : {a_c == a5 : Array<U32>} = Equal.trans(Array<U32>, a_c, a_rest2, a5, ea_c, ea_r2_orig)
              +ea_run_orig : {a_run == a5 : Array<U32>} = Equal.trans(Array<U32>, a_run, a_rest2, a5, ea_run, ea_r2_orig)
              +hd_d = Arr.Arr.depth_transport(U32, d, a5, a_d, Equal.sym(Array<U32>, a_d, a5, ea_d), hd5)
              +hd_g = Arr.Arr.depth_transport(U32, d, a5, a_g, Equal.sym(Array<U32>, a_g, a5, ea_g_orig), hd5)
              +hd_c = Arr.Arr.depth_transport(U32, d, a5, a_c, Equal.sym(Array<U32>, a_c, a5, ea_c_orig), hd5)
              +hd6 : Arr.Arr.Depth(U32, d, T.fill_c2g(c, gg, a_run)) =
                Arr.Arr.depth_transport(U32, d, T.fill_c2g(c, gg, a_d), T.fill_c2g(c, gg, a_run),
                  Equal.cong(Array<U32>, Array<U32>, x => T.fill_c2g(c, gg, x), a_d, a_run,
                    Equal.trans(Array<U32>, a_d, a5, a_run, ea_d, Equal.sym(Array<U32>, a_run, a5, ea_run_orig))),
                  WL.fill_c2g_depth(d, c, gg, a_d, hd_d))
              +eg6 =
                Equal.trans(U32,
                  EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, a_run)), U32.add(G.off_gpack(c, gg), g)),
                  EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, a_g)), U32.add(G.off_gpack(c, gg), g)),
                  EV.EV.vget(EV.EV.view(a5), U32.add(G.off_gpack(c, gg), g)),
                  Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, x)), U32.add(G.off_gpack(c, gg), g)),
                    a_run, a_g, Equal.trans(Array<U32>, a_run, a5, a_g, ea_run_orig, Equal.sym(Array<U32>, a_g, a5, ea_g_orig))),
                  Equal.trans(U32,
                    EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, a_g)), U32.add(G.off_gpack(c, gg), g)),
                    EV.EV.vget(EV.EV.view(a_g), U32.add(G.off_gpack(c, gg), g)),
                    EV.EV.vget(EV.EV.view(a5), U32.add(G.off_gpack(c, gg), g)),
                    WL.fill_c2g_preserves_gpack(d, hlt_d, c, gg, hlay, hfit, hc_pos, a_g, hd_g, g, hg),
                    Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(x), U32.add(G.off_gpack(c, gg), g)),
                      a_g, a5, ea_g_orig)))
              +ec6 =
                Equal.trans(U32,
                  EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, a_run)), U32.add(G.off_cpack(c, gg), i)),
                  EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, a_c)), U32.add(G.off_cpack(c, gg), i)),
                  EV.EV.vget(EV.EV.view(a5), U32.add(G.off_cpack(c, gg), i)),
                  Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, x)), U32.add(G.off_cpack(c, gg), i)),
                    a_run, a_c, Equal.trans(Array<U32>, a_run, a5, a_c, ea_run_orig, Equal.sym(Array<U32>, a_c, a5, ea_c_orig))),
                  Equal.trans(U32,
                    EV.EV.vget(EV.EV.view(T.fill_c2g(c, gg, a_c)), U32.add(G.off_cpack(c, gg), i)),
                    EV.EV.vget(EV.EV.view(a_c), U32.add(G.off_cpack(c, gg), i)),
                    EV.EV.vget(EV.EV.view(a5), U32.add(G.off_cpack(c, gg), i)),
                    WL.fill_c2g_preserves_cpack(d, hlt_d, c, gg, hlay, hfit, hc_pos, a_c, hd_c, i, hi),
                    Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(x), U32.add(G.off_cpack(c, gg), i)),
                      a_c, a5, ea_c_orig)))
              +eq6 = Equal.cong(Array<U32>, Array<U32>, x => T.fill_c2g(c, gg, x), a_run, a5, ea_run_orig)
              k(T.fill_c2g(c, gg, a_run), hd6, eg6, ec6, eq6))))

# Feedback entry given any post-hh_init array a4 matching gpack[g] and cpack[i].
def WL.after_hh_init_feedback(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +hc_le: {U32.is_le(c, 4096) == True{} : Bool},
    +hgg_le: {U32.is_le(gg, 65535) == True{} : Bool},
    +hc_pos: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool},
    +hg_pos: {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool},
    +gtext: String, +hvg: {M.valid_text(gtext) == True{} : Bool},
    +ctext: String, +hvc: {M.valid_text(ctext) == True{} : Bool},
    +egg_len: {U32.to_nat(gg) == List.length(&2, +List<Nat>, M.words_of_text(gtext)) : Nat},
    +ec_len: {U32.to_nat(c) == List.length(&2, +List<Nat>, M.words_of_text(ctext)) : Nat},
    a4: Array<U32>, +hd4: Arr.Arr.Depth(U32, d, a4),
    +g: U32, +i: U32,
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hi: {U32.is_lt(i, c) == True{} : Bool},
    +egp4: {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a4), U32.add(G.off_gpack(c, gg), g)))
            == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(gtext), U32.to_nat(g))) : +List<Nat>},
    +ecp4: {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a4), U32.add(G.off_cpack(c, gg), i)))
            == WL.map_nat(~(z => Nat.sub(z, 65n)), WL.word_at(M.words_of_text(ctext), U32.to_nat(i))) : +List<Nat>}) ->
  {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg, a4)))), U32.add(U32.mul(g, c), i))
   == TB.TB.encode_b3_list(Feedback.feedback(
        WL.word_at(M.words_of_text(gtext), U32.to_nat(g)),
        WL.word_at(M.words_of_text(ctext), U32.to_nat(i)))) : U32}:
  +G = M.words_of_text(gtext)
  +C = M.words_of_text(ctext)
  +gw = WL.word_at(G, U32.to_nat(g))
  +cw = WL.word_at(C, U32.to_nat(i))
  +gw_s = WL.map_nat(~(z => Nat.sub(z, 65n)), gw)
  +cw_s = WL.map_nat(~(z => Nat.sub(z, 65n)), cw)
  +hg_nat : {Nat.is_lt(U32.to_nat(g), List.length(&2, +List<Nat>, G)) == True{} : Bool} =
    %egg_len : {Nat.is_lt(U32.to_nat(g), _) == True{} : Bool}
    WL.u32_lt_to_nat_lt(g, gg, hg)
  +hi_nat : {Nat.is_lt(U32.to_nat(i), List.length(&2, +List<Nat>, C)) == True{} : Bool} =
    %ec_len : {Nat.is_lt(U32.to_nat(i), _) == True{} : Bool}
    WL.u32_lt_to_nat_lt(i, c, hi)
  +hg_az = WL.word_at_all_az(G, U32.to_nat(g), WL.words_ok_of_valid(gtext, hvg), hg_nat)
  +hi_az = WL.word_at_all_az(C, U32.to_nat(i), WL.words_ok_of_valid(ctext, hvc), hi_nat)
  +erelab : {Feedback.feedback(gw_s, cw_s) == Feedback.feedback(gw, cw) : +List<Feedback.Color>} =
    WL.feedback_relab_sub65(gw, cw, hg_az, hi_az)
  +cfg : TB.TB.FbCfg<d, c, gg, 16n, 13n> =
    TB.FbCfg{hlt_d, hlay, hfit, WL.gg_zf16(gg, hgg_le), WL.c_zf13(c, hc_le), {==}}
  WL.with_fill_hh(
    {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg, a4)))), U32.add(U32.mul(g, c), i))
     == TB.TB.encode_b3_list(Feedback.feedback(gw, cw)) : U32},
    d, hlt_d, c, gg, hlay, hfit, a4, hd4, g, hg, i, hi,
    a5 => hd5 => +eg5 => +ec5 => +eq5 =>
      +r5 : {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, T.fill_c2g(c, gg, a5))), U32.add(U32.mul(g, c), i))
             == TB.TB.encode_b3_list(Feedback.feedback(gw, cw)) : U32} =
        WL.with_fill_c2g(
          {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, T.fill_c2g(c, gg, a5))), U32.add(U32.mul(g, c), i))
           == TB.TB.encode_b3_list(Feedback.feedback(gw, cw)) : U32},
          d, hlt_d, c, gg, hlay, hfit, hc_pos, a5, hd5, g, hg, i, hi,
          a6 => hd6 => +eg6 => +ec6 => +eq6 =>
            +efb6 : {EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a6)), U32.add(U32.mul(g, c), i))
                     == TB.TB.encode_b3_list(Feedback.feedback(
                          TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_gpack(c, gg), g))),
                          TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i))))) : U32} =
              TB.TB.fill_fb_feedback(a6, d, hd6, c, gg, 16n, 13n, cfg, hc_pos, hg_pos, g, i, hg, hi)
            +egp6 : {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_gpack(c, gg), g))) == gw_s : +List<Nat>} =
              Equal.trans(+List<Nat>,
                TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_gpack(c, gg), g))),
                TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a4), U32.add(G.off_gpack(c, gg), g))),
                gw_s,
                Equal.cong(U32, +List<Nat>, x => TB.TB.unpack_nat(x),
                  EV.EV.vget(EV.EV.view(a6), U32.add(G.off_gpack(c, gg), g)),
                  EV.EV.vget(EV.EV.view(a4), U32.add(G.off_gpack(c, gg), g)),
                  Equal.trans(U32,
                    EV.EV.vget(EV.EV.view(a6), U32.add(G.off_gpack(c, gg), g)),
                    EV.EV.vget(EV.EV.view(a5), U32.add(G.off_gpack(c, gg), g)),
                    EV.EV.vget(EV.EV.view(a4), U32.add(G.off_gpack(c, gg), g)),
                    eg6, eg5)),
                egp4)
            +ecp6 : {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i))) == cw_s : +List<Nat>} =
              Equal.trans(+List<Nat>,
                TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i))),
                TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a4), U32.add(G.off_cpack(c, gg), i))),
                cw_s,
                Equal.cong(U32, +List<Nat>, x => TB.TB.unpack_nat(x),
                  EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i)),
                  EV.EV.vget(EV.EV.view(a4), U32.add(G.off_cpack(c, gg), i)),
                  Equal.trans(U32,
                    EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i)),
                    EV.EV.vget(EV.EV.view(a5), U32.add(G.off_cpack(c, gg), i)),
                    EV.EV.vget(EV.EV.view(a4), U32.add(G.off_cpack(c, gg), i)),
                    ec6, ec5)),
                ecp4)
            +ecolor : {Feedback.feedback(
                         TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_gpack(c, gg), g))),
                         TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i))))
                       == Feedback.feedback(gw, cw) : +List<Feedback.Color>} =
              Equal.trans(+List<Feedback.Color>,
                Feedback.feedback(
                  TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_gpack(c, gg), g))),
                  TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i)))),
                Feedback.feedback(gw_s, cw_s),
                Feedback.feedback(gw, cw),
                Equal.trans(+List<Feedback.Color>,
                  Feedback.feedback(
                    TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_gpack(c, gg), g))),
                    TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i)))),
                  Feedback.feedback(
                    gw_s,
                    TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i)))),
                  Feedback.feedback(gw_s, cw_s),
                  Equal.cong(+List<Nat>, +List<Feedback.Color>,
                    x => Feedback.feedback(x, TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i)))),
                    TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_gpack(c, gg), g))), gw_s, egp6),
                  Equal.cong(+List<Nat>, +List<Feedback.Color>,
                    y => Feedback.feedback(gw_s, y),
                    TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i))), cw_s, ecp6)),
                erelab)
            Equal.trans(U32,
              EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, T.fill_c2g(c, gg, a5))), U32.add(U32.mul(g, c), i)),
              EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a6)), U32.add(U32.mul(g, c), i)),
              TB.TB.encode_b3_list(Feedback.feedback(gw, cw)),
              Equal.cong(Array<U32>, U32, x => EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, x)), U32.add(U32.mul(g, c), i)),
                T.fill_c2g(c, gg, a5), a6, Equal.sym(Array<U32>, a6, T.fill_c2g(c, gg, a5), eq6)),
              Equal.trans(U32,
                EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, a6)), U32.add(U32.mul(g, c), i)),
                TB.TB.encode_b3_list(Feedback.feedback(
                  TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_gpack(c, gg), g))),
                  TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i))))),
                TB.TB.encode_b3_list(Feedback.feedback(gw, cw)),
                efb6,
                Equal.cong(+List<Feedback.Color>, U32, x => TB.TB.encode_b3_list(x),
                  Feedback.feedback(
                    TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_gpack(c, gg), g))),
                    TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a6), U32.add(G.off_cpack(c, gg), i)))),
                  Feedback.feedback(gw, cw), ecolor))))
      Equal.trans(U32,
        EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg, a4)))), U32.add(U32.mul(g, c), i)),
        EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, T.fill_c2g(c, gg, a5))), U32.add(U32.mul(g, c), i)),
        TB.TB.encode_b3_list(Feedback.feedback(gw, cw)),
        Equal.cong(Array<U32>, U32,
          x => EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, T.fill_c2g(c, gg, x))), U32.add(U32.mul(g, c), i)),
          T.fill_hh(c, gg, a4), a5, Equal.sym(Array<U32>, a5, T.fill_hh(c, gg, a4), eq5)),
        r5))

# Full table-fill theorem parameterized over hh_init step count n <= G.hh_size().
# (Unfolding T.fill_hh_init directly forces 131072 WHNF steps of Array.set; n = G.hh_size()
#  is the exact body of T.fill_hh_init(c, gg, a3).)
def WL.table_fill_feedback_n(+d: Nat, +hlt_d: {Nat.is_lt(d, 32n) == True{} : Bool},
    +c: U32, +gg: U32, +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)) == True{} : Bool},
    +gtext: String, +hvg: {M.valid_text(gtext) == True{} : Bool},
    +ctext: String, +hvc: {M.valid_text(ctext) == True{} : Bool},
    +hc_eq: {c == T.word_count(ctext) : U32},
    +hgg_eq: {gg == T.word_count(gtext) : U32},
    +hc_le: {U32.is_le(c, 4096) == True{} : Bool},
    +hgg_le: {U32.is_le(gg, 65535) == True{} : Bool},
    +hcb: {Nat.is_le(List.length(&2, +List<Nat>, M.words_of_text(ctext)), U32.to_nat(c)) == True{} : Bool},
    +hgb: {Nat.is_le(List.length(&2, +List<Nat>, M.words_of_text(gtext)), U32.to_nat(gg)) == True{} : Bool},
    +n: U32, +hn: {U32.is_le(n, G.hh_size()) == True{} : Bool},
    a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a),
    +g: U32, +i: U32,
    +hg: {U32.is_lt(g, gg) == True{} : Bool},
    +hi: {U32.is_lt(i, c) == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(
     T.fill_fb(c, gg,
       T.fill_c2g(c, gg,
         T.fill_hh(c, gg,
           T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg),
             T.fill_zob(c, gg,
               T.fill_c(ctext, c, gg,
                 T.fill_g(gtext, c, gg, a)))))))),
     U32.add(U32.mul(g, c), i))
   == TB.TB.encode_b3_list(Feedback.feedback(
        WL.word_at(M.words_of_text(gtext), U32.to_nat(g)),
        WL.word_at(M.words_of_text(ctext), U32.to_nat(i)))) : U32}:
  +G = M.words_of_text(gtext)
  +C = M.words_of_text(ctext)
  +hc_31 : {U32.is_lt(c, 2147483648) == True{} : Bool} =
    WL.u32_lt_pow2_of_zero_from(31n, c, WL.u32_zf_of_le(31n, c, 4096, {==}, hc_le), {==})
  +hgg_31 : {U32.is_lt(gg, 2147483648) == True{} : Bool} =
    WL.u32_lt_pow2_of_zero_from(31n, gg, WL.u32_zf_of_le(31n, gg, 65535, {==}, hgg_le), {==})
  +ec_wc : {U32.to_nat(T.word_count(ctext)) == List.length(&2, +List<Nat>, C) : Nat} =
    WL.word_count_nat(ctext, hvc, c, hc_31, hcb)
  +egg_wc : {U32.to_nat(T.word_count(gtext)) == List.length(&2, +List<Nat>, G) : Nat} =
    WL.word_count_nat(gtext, hvg, gg, hgg_31, hgb)
  +ec_len : {U32.to_nat(c) == List.length(&2, +List<Nat>, C) : Nat} =
    Equal.trans(Nat, U32.to_nat(c), U32.to_nat(T.word_count(ctext)), List.length(&2, +List<Nat>, C),
      Equal.cong(U32, Nat, x => U32.to_nat(x), c, T.word_count(ctext), hc_eq), ec_wc)
  +egg_len : {U32.to_nat(gg) == List.length(&2, +List<Nat>, G) : Nat} =
    Equal.trans(Nat, U32.to_nat(gg), U32.to_nat(T.word_count(gtext)), List.length(&2, +List<Nat>, G),
      Equal.cong(U32, Nat, x => U32.to_nat(x), gg, T.word_count(gtext), hgg_eq), egg_wc)
  +hc28 = WL.c_zf28(c, hc_le)
  +hc_pos : {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(c), List.length(&2, +List<Nat>, C), ec_len) : {
      Nat.is_lt(0n, _) == True{} : Bool}
    WL.words_nonempty_of_valid(ctext, hvc)
  +hg_pos : {Nat.is_lt(0n, U32.to_nat(gg)) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(gg), List.length(&2, +List<Nat>, G), egg_len) : {
      Nat.is_lt(0n, _) == True{} : Bool}
    WL.words_nonempty_of_valid(gtext, hvg)
  +hle_c : {Nat.is_le(List.length(&2, +List<Nat>, C), U32.to_nat(c)) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(c), List.length(&2, +List<Nat>, C), ec_len) : {
      Nat.is_le(List.length(&2, +List<Nat>, C), _) == True{} : Bool}
    NatProof.Nat.is_le_refl(List.length(&2, +List<Nat>, C))
  +hle_g : {Nat.is_le(List.length(&2, +List<Nat>, G), U32.to_nat(gg)) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(gg), List.length(&2, +List<Nat>, G), egg_len) : {
      Nat.is_le(List.length(&2, +List<Nat>, G), _) == True{} : Bool}
    NatProof.Nat.is_le_refl(List.length(&2, +List<Nat>, G))
  +hg_nat : {Nat.is_lt(U32.to_nat(g), List.length(&2, +List<Nat>, G)) == True{} : Bool} =
    %egg_len : {Nat.is_lt(U32.to_nat(g), _) == True{} : Bool}
    WL.u32_lt_to_nat_lt(g, gg, hg)
  +hi_nat : {Nat.is_lt(U32.to_nat(i), List.length(&2, +List<Nat>, C)) == True{} : Bool} =
    %ec_len : {Nat.is_lt(U32.to_nat(i), _) == True{} : Bool}
    WL.u32_lt_to_nat_lt(i, c, hi)
  +gw = WL.word_at(G, U32.to_nat(g))
  +cw = WL.word_at(C, U32.to_nat(i))
  +gw_s = WL.map_nat(~(z => Nat.sub(z, 65n)), gw)
  +cw_s = WL.map_nat(~(z => Nat.sub(z, 65n)), cw)
  WL.with_fill_g(
    {EV.EV.vget(EV.EV.view(
       T.fill_fb(c, gg,
         T.fill_c2g(c, gg,
           T.fill_hh(c, gg,
             T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg),
               T.fill_zob(c, gg,
                 T.fill_c(ctext, c, gg,
                   T.fill_g(gtext, c, gg, a)))))))),
       U32.add(U32.mul(g, c), i))
     == TB.TB.encode_b3_list(Feedback.feedback(gw, cw)) : U32},
    d, hlt_d, c, gg, hlay, hfit, a, hd, gtext, hvg, hle_g, g, hg_nat,
    a1 => hd1 => +eg1 => +eq1 =>
      +r1 : {EV.EV.vget(EV.EV.view(
               T.fill_fb(c, gg,
                 T.fill_c2g(c, gg,
                   T.fill_hh(c, gg,
                     T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg),
                       T.fill_zob(c, gg,
                         T.fill_c(ctext, c, gg, a1))))))),
               U32.add(U32.mul(g, c), i))
             == TB.TB.encode_b3_list(Feedback.feedback(gw, cw)) : U32} =
        WL.with_fill_c(
          {EV.EV.vget(EV.EV.view(
             T.fill_fb(c, gg,
               T.fill_c2g(c, gg,
                 T.fill_hh(c, gg,
                   T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg),
                     T.fill_zob(c, gg,
                       T.fill_c(ctext, c, gg, a1))))))),
             U32.add(U32.mul(g, c), i))
           == TB.TB.encode_b3_list(Feedback.feedback(gw, cw)) : U32},
          d, hlt_d, c, gg, hlay, hfit, hc28, a1, hd1, ctext, hvc, hle_c, g, hg, i, hi_nat,
          a2 => hd2 => +eg2_pres => +ec2 => +eq2 =>
            +r2 : {EV.EV.vget(EV.EV.view(
                     T.fill_fb(c, gg,
                       T.fill_c2g(c, gg,
                         T.fill_hh(c, gg,
                           T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg),
                             T.fill_zob(c, gg, a2)))))),
                     U32.add(U32.mul(g, c), i))
                   == TB.TB.encode_b3_list(Feedback.feedback(gw, cw)) : U32} =
              WL.with_fill_zob(
                {EV.EV.vget(EV.EV.view(
                   T.fill_fb(c, gg,
                     T.fill_c2g(c, gg,
                       T.fill_hh(c, gg,
                         T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg),
                           T.fill_zob(c, gg, a2)))))),
                   U32.add(U32.mul(g, c), i))
                 == TB.TB.encode_b3_list(Feedback.feedback(gw, cw)) : U32},
                d, hlt_d, c, gg, hlay, hfit, a2, hd2, g, hg, i, hi,
                a3 => hd3 => +eg3_pres => +ec3_pres => +eq3 =>
                  +r3 : {EV.EV.vget(EV.EV.view(
                           T.fill_fb(c, gg,
                             T.fill_c2g(c, gg,
                               T.fill_hh(c, gg,
                                 T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a3))))),
                           U32.add(U32.mul(g, c), i))
                         == TB.TB.encode_b3_list(Feedback.feedback(gw, cw)) : U32} =
                    WL.with_hh_init_n(
                      {EV.EV.vget(EV.EV.view(
                         T.fill_fb(c, gg,
                           T.fill_c2g(c, gg,
                             T.fill_hh(c, gg,
                               T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a3))))),
                         U32.add(U32.mul(g, c), i))
                       == TB.TB.encode_b3_list(Feedback.feedback(gw, cw)) : U32},
                      d, hlt_d, c, gg, hlay, hfit, n, hn, a3, hd3, g, hg, i, hi,
                      a4 => hd4 => +eg4_pres => +ec4_pres => +eq4 =>
                        +egp4 : {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a4), U32.add(G.off_gpack(c, gg), g))) == gw_s : +List<Nat>} =
                          Equal.trans(+List<Nat>,
                            TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a4), U32.add(G.off_gpack(c, gg), g))),
                            TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a1), U32.add(G.off_gpack(c, gg), g))),
                            gw_s,
                            Equal.cong(U32, +List<Nat>, x => TB.TB.unpack_nat(x),
                              EV.EV.vget(EV.EV.view(a4), U32.add(G.off_gpack(c, gg), g)),
                              EV.EV.vget(EV.EV.view(a1), U32.add(G.off_gpack(c, gg), g)),
                              Equal.trans(U32,
                                EV.EV.vget(EV.EV.view(a4), U32.add(G.off_gpack(c, gg), g)),
                                EV.EV.vget(EV.EV.view(a2), U32.add(G.off_gpack(c, gg), g)),
                                EV.EV.vget(EV.EV.view(a1), U32.add(G.off_gpack(c, gg), g)),
                                Equal.trans(U32,
                                  EV.EV.vget(EV.EV.view(a4), U32.add(G.off_gpack(c, gg), g)),
                                  EV.EV.vget(EV.EV.view(a3), U32.add(G.off_gpack(c, gg), g)),
                                  EV.EV.vget(EV.EV.view(a2), U32.add(G.off_gpack(c, gg), g)),
                                  eg4_pres, eg3_pres),
                                eg2_pres)),
                            eg1)
                        +ecp4 : {TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a4), U32.add(G.off_cpack(c, gg), i))) == cw_s : +List<Nat>} =
                          Equal.trans(+List<Nat>,
                            TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a4), U32.add(G.off_cpack(c, gg), i))),
                            TB.TB.unpack_nat(EV.EV.vget(EV.EV.view(a2), U32.add(G.off_cpack(c, gg), i))),
                            cw_s,
                            Equal.cong(U32, +List<Nat>, x => TB.TB.unpack_nat(x),
                              EV.EV.vget(EV.EV.view(a4), U32.add(G.off_cpack(c, gg), i)),
                              EV.EV.vget(EV.EV.view(a2), U32.add(G.off_cpack(c, gg), i)),
                              Equal.trans(U32,
                                EV.EV.vget(EV.EV.view(a4), U32.add(G.off_cpack(c, gg), i)),
                                EV.EV.vget(EV.EV.view(a3), U32.add(G.off_cpack(c, gg), i)),
                                EV.EV.vget(EV.EV.view(a2), U32.add(G.off_cpack(c, gg), i)),
                                ec4_pres, ec3_pres)),
                            ec2)
                        +eres = WL.after_hh_init_feedback(d, hlt_d, c, gg, hlay, hfit, hc_le, hgg_le,
                          hc_pos, hg_pos, gtext, hvg, ctext, hvc, egg_len, ec_len, a4, hd4, g, i, hg, hi, egp4, ecp4)
                        Equal.trans(U32,
                          EV.EV.vget(EV.EV.view(
                            T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg,
                              T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a3))))),
                            U32.add(U32.mul(g, c), i)),
                          EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg, a4)))), U32.add(U32.mul(g, c), i)),
                          TB.TB.encode_b3_list(Feedback.feedback(gw, cw)),
                          Equal.cong(Array<U32>, U32,
                            x => EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg, x)))), U32.add(U32.mul(g, c), i)),
                            T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a3),
                            a4,
                            Equal.sym(Array<U32>, a4, T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a3), eq4)),
                          eres))
                  Equal.trans(U32,
                    EV.EV.vget(EV.EV.view(
                      T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg,
                        T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), T.fill_zob(c, gg, a2)))))),
                      U32.add(U32.mul(g, c), i)),
                    EV.EV.vget(EV.EV.view(
                      T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg,
                        T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), a3))))),
                      U32.add(U32.mul(g, c), i)),
                    TB.TB.encode_b3_list(Feedback.feedback(gw, cw)),
                    Equal.cong(Array<U32>, U32,
                      x => EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg,
                        T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), x))))), U32.add(U32.mul(g, c), i)),
                      T.fill_zob(c, gg, a2), a3, Equal.sym(Array<U32>, a3, T.fill_zob(c, gg, a2), eq3)),
                    r3))
            Equal.trans(U32,
              EV.EV.vget(EV.EV.view(
                T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg,
                  T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg),
                    T.fill_zob(c, gg, T.fill_c(ctext, c, gg, a1))))))),
                U32.add(U32.mul(g, c), i)),
              EV.EV.vget(EV.EV.view(
                T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg,
                  T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), T.fill_zob(c, gg, a2)))))),
                U32.add(U32.mul(g, c), i)),
              TB.TB.encode_b3_list(Feedback.feedback(gw, cw)),
              Equal.cong(Array<U32>, U32,
                x => EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg,
                  T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg), T.fill_zob(c, gg, x)))))), U32.add(U32.mul(g, c), i)),
                T.fill_c(ctext, c, gg, a1), a2, Equal.sym(Array<U32>, a2, T.fill_c(ctext, c, gg, a1), eq2)),
              r2))
      Equal.trans(U32,
        EV.EV.vget(EV.EV.view(
          T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg,
            T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg),
              T.fill_zob(c, gg, T.fill_c(ctext, c, gg, T.fill_g(gtext, c, gg, a)))))))),
          U32.add(U32.mul(g, c), i)),
        EV.EV.vget(EV.EV.view(
          T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg,
            T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg),
              T.fill_zob(c, gg, T.fill_c(ctext, c, gg, a1))))))),
          U32.add(U32.mul(g, c), i)),
        TB.TB.encode_b3_list(Feedback.feedback(gw, cw)),
        Equal.cong(Array<U32>, U32,
          x => EV.EV.vget(EV.EV.view(T.fill_fb(c, gg, T.fill_c2g(c, gg, T.fill_hh(c, gg,
            T.hh_init(U32.to_nat(n), 0, G.off_hh(c, gg),
              T.fill_zob(c, gg, T.fill_c(ctext, c, gg, x))))))), U32.add(U32.mul(g, c), i)),
          T.fill_g(gtext, c, gg, a), a1, Equal.sym(Array<U32>, a1, T.fill_g(gtext, c, gg, a), eq1)),
        r1))

def WL.guard_c_le_split(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +b: Bool,
    +eb: {b == Nat.is_le(M.len_words(C), 4096n) : Bool},
    +hg: {M.guard_reason(G, C) == 0 : U32}) ->
  {Nat.is_le(M.len_words(C), 4096n) == True{} : Bool}:
  match b eb:
    case True{} eb2:
      Equal.sym(Bool, True{}, Nat.is_le(M.len_words(C), 4096n), eb2)
    case False{} eb2:
      +e2 : {M.guard_reason(G, C) == 2 : U32} =
        Equal.cong(Bool, U32,
          q => M.guard_cards(q, Nat.is_le(M.len_words(G), 32767n),
                 Check.has_dup_f(C), Check.all_in_f(C, G)),
          Nat.is_le(M.len_words(C), 4096n), False{},
          Equal.sym(Bool, False{}, Nat.is_le(M.len_words(C), 4096n), eb2))
      +ef : {U32.is_eq(M.guard_reason(G, C), 0) == False{} : Bool} =
        Equal.cong(U32, Bool, q => U32.is_eq(q, 0), M.guard_reason(G, C), 2, e2)
      +et : {U32.is_eq(M.guard_reason(G, C), 0) == True{} : Bool} =
        Equal.cong(U32, Bool, q => U32.is_eq(q, 0), M.guard_reason(G, C), 0, hg)
      Empty.absurd({Nat.is_le(M.len_words(C), 4096n) == True{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{},
          U32.is_eq(M.guard_reason(G, C), 0), True{},
          Equal.sym(Bool, U32.is_eq(M.guard_reason(G, C), 0), False{}, ef), et)))

def WL.guard_c_le(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
    +hg: {M.guard_reason(G, C) == 0 : U32}) ->
  {Nat.is_le(List.length(&2, +List<Nat>, C), 4096n) == True{} : Bool}:
  +h = WL.guard_c_le_split(G, C, Nat.is_le(M.len_words(C), 4096n), {==}, hg)
  %WL.len_words_eq(C) : {Nat.is_le(_, 4096n) == True{} : Bool}
  h

def WL.guard_g_le_split(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
    +hc: {Nat.is_le(M.len_words(C), 4096n) == True{} : Bool},
    +b: Bool,
    +eb: {b == Nat.is_le(M.len_words(G), 32767n) : Bool},
    +hg: {M.guard_reason(G, C) == 0 : U32}) ->
  {Nat.is_le(M.len_words(G), 32767n) == True{} : Bool}:
  match b eb:
    case True{} eb2:
      Equal.sym(Bool, True{}, Nat.is_le(M.len_words(G), 32767n), eb2)
    case False{} eb2:
      +e1 : {M.guard_reason(G, C) == M.guard_g(False{}, Check.has_dup_f(C), Check.all_in_f(C, G)) : U32} =
        Equal.trans(U32,
          M.guard_reason(G, C),
          M.guard_cards(True{}, Nat.is_le(M.len_words(G), 32767n), Check.has_dup_f(C), Check.all_in_f(C, G)),
          M.guard_g(False{}, Check.has_dup_f(C), Check.all_in_f(C, G)),
          Equal.cong(Bool, U32,
            q => M.guard_cards(q, Nat.is_le(M.len_words(G), 32767n),
                   Check.has_dup_f(C), Check.all_in_f(C, G)),
            Nat.is_le(M.len_words(C), 4096n), True{}, hc),
          Equal.cong(Bool, U32,
            q => M.guard_g(q, Check.has_dup_f(C), Check.all_in_f(C, G)),
            Nat.is_le(M.len_words(G), 32767n), False{},
            Equal.sym(Bool, False{}, Nat.is_le(M.len_words(G), 32767n), eb2)))
      +ef : {U32.is_eq(M.guard_reason(G, C), 0) == False{} : Bool} =
        Equal.cong(U32, Bool, q => U32.is_eq(q, 0), M.guard_reason(G, C), 3, e1)
      +et : {U32.is_eq(M.guard_reason(G, C), 0) == True{} : Bool} =
        Equal.cong(U32, Bool, q => U32.is_eq(q, 0), M.guard_reason(G, C), 0, hg)
      Empty.absurd({Nat.is_le(M.len_words(G), 32767n) == True{} : Bool},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{},
          U32.is_eq(M.guard_reason(G, C), 0), True{},
          Equal.sym(Bool, U32.is_eq(M.guard_reason(G, C), 0), False{}, ef), et)))

def WL.guard_g_le(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
    +hg: {M.guard_reason(G, C) == 0 : U32}) ->
  {Nat.is_le(List.length(&2, +List<Nat>, G), 32767n) == True{} : Bool}:
  +hc = WL.guard_c_le_split(G, C, Nat.is_le(M.len_words(C), 4096n), {==}, hg)
  +h = WL.guard_g_le_split(G, C, hc, Nat.is_le(M.len_words(G), 32767n), {==}, hg)
  %WL.len_words_eq(G) : {Nat.is_le(_, 32767n) == True{} : Bool}
  h

# From a passing `guard_all` on valid text, the layout Bool is the layout
# conjunction (after unfolding the text guard).
def WL.guard_all_layout(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
    +c: U32, +gg: U32, +bnd: Bool,
    +ebnd: {bnd == Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768)) : Bool},
    +h: {M.guard_all(True{}, G, C, c, gg) == 0 : U32}) ->
  {M.guard_layout(M.guard_reason(G, C), bnd) == 0 : U32}:
  Equal.trans(U32,
    M.guard_layout(M.guard_reason(G, C), bnd),
    M.guard_layout(M.guard_reason(G, C),
      Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768))),
    0,
    Equal.cong(Bool, U32, q => M.guard_layout(M.guard_reason(G, C), q),
      bnd, Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768)), ebnd),
    h)

# A layout test that returns 0 with a nonzero reason is impossible.
def WL.guard_layout_ne(+k: U32, +bnd: Bool,
    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
    +er: {M.guard_reason(G, C) == k : U32},
    +eh: {M.guard_layout(M.guard_reason(G, C), bnd) == 0 : U32},
    +hk: {U32.is_eq(k, 0) == False{} : Bool},
    +hgk: {M.guard_layout(k, bnd) == k : U32}) -> Empty:
  +ehk : {M.guard_layout(k, bnd) == 0 : U32} =
    Equal.trans(U32, M.guard_layout(k, bnd),
      M.guard_layout(M.guard_reason(G, C), bnd), 0,
      Equal.cong(U32, U32, q => M.guard_layout(q, bnd), k,
        M.guard_reason(G, C),
        Equal.sym(U32, M.guard_reason(G, C), k, er)),
      eh)
  +ek0 : {k == 0 : U32} =
    Equal.trans(U32, k, M.guard_layout(k, bnd), 0,
      Equal.sym(U32, M.guard_layout(k, bnd), k, hgk), ehk)
  +ef : {False{} == True{} : Bool} =
    Equal.trans(Bool, False{}, U32.is_eq(k, 0), U32.is_eq(0, 0),
      Equal.sym(Bool, U32.is_eq(k, 0), False{}, hk),
      Equal.cong(U32, Bool, q => U32.is_eq(q, 0), k, 0, ek0))
  Logic.Proof.false_ne_true(ef)

# `guard_all` returns 0 only when the text guard, the layout guard and the
# guess-count guard all hold. The guard-card Booleans and the layout
# conjunction are passed with their equations so each branch reduces.
def WL.guard_all_and(+tok: Bool, +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
    +c: U32, +gg: U32,
    +b1: Bool, +e1: {b1 == Nat.is_le(M.len_words(C), 4096n) : Bool},
    +b2: Bool, +e2: {b2 == Nat.is_le(M.len_words(G), 32767n) : Bool},
    +b3: Bool, +e3: {b3 == Check.has_dup_f(C) : Bool},
    +b4: Bool, +e4: {b4 == Check.all_in_f(C, G) : Bool},
    +bnd: Bool, +ebnd: {bnd == Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768)) : Bool},
    +h: {M.guard_all(tok, G, C, c, gg) == 0 : U32}) ->
  {Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768)) == True{} : Bool}:
  match tok:
    case False{}:
      +ef : {False{} == True{} : Bool} =
        Equal.cong(U32, Bool, q => U32.is_eq(q, 0), 6, 0, h)
      Empty.absurd({Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768)) == True{} : Bool},
        Logic.Proof.false_ne_true(ef))
    case True{}:
      match b1 e1:
        case False{} e1b:
          +ec1 : {Nat.is_le(M.len_words(C), 4096n) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_le(M.len_words(C), 4096n), e1b)
          +er : {M.guard_reason(G, C) == 2 : U32} =
            Equal.cong(Bool, U32,
              q => M.guard_cards(q, Nat.is_le(M.len_words(G), 32767n),
                     Check.has_dup_f(C), Check.all_in_f(C, G)),
              Nat.is_le(M.len_words(C), 4096n), False{}, ec1)
          +eh = WL.guard_all_layout(G, C, c, gg, bnd, ebnd, h)
          Empty.absurd({Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768)) == True{} : Bool},
            WL.guard_layout_ne(2, bnd, G, C, er, eh, {==}, {==}))
        case True{} e1b:
          match b2 e2:
            case False{} e2b:
              +hc : {Nat.is_le(M.len_words(C), 4096n) == True{} : Bool} =
                Equal.sym(Bool, True{}, Nat.is_le(M.len_words(C), 4096n), e1b)
              +eg : {Nat.is_le(M.len_words(G), 32767n) == False{} : Bool} =
                Equal.sym(Bool, False{}, Nat.is_le(M.len_words(G), 32767n), e2b)
              +er : {M.guard_reason(G, C) == 3 : U32} =
                Equal.trans(U32,
                  M.guard_reason(G, C),
                  M.guard_cards(True{}, Nat.is_le(M.len_words(G), 32767n),
                    Check.has_dup_f(C), Check.all_in_f(C, G)),
                  M.guard_g(False{}, Check.has_dup_f(C), Check.all_in_f(C, G)),
                  Equal.cong(Bool, U32,
                    q => M.guard_cards(q, Nat.is_le(M.len_words(G), 32767n),
                           Check.has_dup_f(C), Check.all_in_f(C, G)),
                    Nat.is_le(M.len_words(C), 4096n), True{}, hc),
                  Equal.cong(Bool, U32,
                    q => M.guard_g(q, Check.has_dup_f(C), Check.all_in_f(C, G)),
                    Nat.is_le(M.len_words(G), 32767n), False{}, eg))
              +eh = WL.guard_all_layout(G, C, c, gg, bnd, ebnd, h)
              Empty.absurd({Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768)) == True{} : Bool},
                WL.guard_layout_ne(3, bnd, G, C, er, eh, {==}, {==}))
            case True{} e2b:
              match b3 e3:
                case True{} e3b:
                  +hc : {Nat.is_le(M.len_words(C), 4096n) == True{} : Bool} =
                    Equal.sym(Bool, True{}, Nat.is_le(M.len_words(C), 4096n), e1b)
                  +hg : {Nat.is_le(M.len_words(G), 32767n) == True{} : Bool} =
                    Equal.sym(Bool, True{}, Nat.is_le(M.len_words(G), 32767n), e2b)
                  +ed : {Check.has_dup_f(C) == True{} : Bool} =
                    Equal.sym(Bool, True{}, Check.has_dup_f(C), e3b)
                  +er1 : {M.guard_reason(G, C) ==
                          M.guard_g(True{}, Check.has_dup_f(C), Check.all_in_f(C, G)) : U32} =
                    Equal.trans(U32,
                      M.guard_reason(G, C),
                      M.guard_cards(True{}, Nat.is_le(M.len_words(G), 32767n),
                        Check.has_dup_f(C), Check.all_in_f(C, G)),
                      M.guard_g(True{}, Check.has_dup_f(C), Check.all_in_f(C, G)),
                      Equal.cong(Bool, U32,
                        q => M.guard_cards(q, Nat.is_le(M.len_words(G), 32767n),
                               Check.has_dup_f(C), Check.all_in_f(C, G)),
                        Nat.is_le(M.len_words(C), 4096n), True{}, hc),
                      Equal.cong(Bool, U32,
                        q => M.guard_g(q, Check.has_dup_f(C), Check.all_in_f(C, G)),
                        Nat.is_le(M.len_words(G), 32767n), True{}, hg))
                  +er2 : {M.guard_g(True{}, Check.has_dup_f(C), Check.all_in_f(C, G)) ==
                          M.guard_d(True{}, Check.all_in_f(C, G)) : U32} =
                    Equal.cong(Bool, U32,
                      q => M.guard_d(q, Check.all_in_f(C, G)),
                      Check.has_dup_f(C), True{}, ed)
                  +er : {M.guard_reason(G, C) == 1 : U32} =
                    Equal.trans(U32, M.guard_reason(G, C),
                      M.guard_g(True{}, Check.has_dup_f(C), Check.all_in_f(C, G)),
                      1, er1, er2)
                  +eh = WL.guard_all_layout(G, C, c, gg, bnd, ebnd, h)
                  Empty.absurd({Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768)) == True{} : Bool},
                    WL.guard_layout_ne(1, bnd, G, C, er, eh, {==}, {==}))
                case False{} e3b:
                  match b4 e4:
                    case True{} e4b:
                      match bnd ebnd:
                        case True{} ebnd2:
                          Equal.sym(Bool, True{},
                            Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768)), ebnd2)
                        case False{} ebnd2:
                          +hc : {Nat.is_le(M.len_words(C), 4096n) == True{} : Bool} =
                            Equal.sym(Bool, True{}, Nat.is_le(M.len_words(C), 4096n), e1b)
                          +hg : {Nat.is_le(M.len_words(G), 32767n) == True{} : Bool} =
                            Equal.sym(Bool, True{}, Nat.is_le(M.len_words(G), 32767n), e2b)
                          +ed : {Check.has_dup_f(C) == False{} : Bool} =
                            Equal.sym(Bool, False{}, Check.has_dup_f(C), e3b)
                          +em : {Check.all_in_f(C, G) == True{} : Bool} =
                            Equal.sym(Bool, True{}, Check.all_in_f(C, G), e4b)
                          +er1 : {M.guard_reason(G, C) ==
                                  M.guard_g(True{}, Check.has_dup_f(C), Check.all_in_f(C, G)) : U32} =
                            Equal.trans(U32,
                              M.guard_reason(G, C),
                              M.guard_cards(True{}, Nat.is_le(M.len_words(G), 32767n),
                                Check.has_dup_f(C), Check.all_in_f(C, G)),
                              M.guard_g(True{}, Check.has_dup_f(C), Check.all_in_f(C, G)),
                              Equal.cong(Bool, U32,
                                q => M.guard_cards(q, Nat.is_le(M.len_words(G), 32767n),
                                       Check.has_dup_f(C), Check.all_in_f(C, G)),
                                Nat.is_le(M.len_words(C), 4096n), True{}, hc),
                              Equal.cong(Bool, U32,
                                q => M.guard_g(q, Check.has_dup_f(C), Check.all_in_f(C, G)),
                                Nat.is_le(M.len_words(G), 32767n), True{}, hg))
                          +er2 : {M.guard_g(True{}, Check.has_dup_f(C), Check.all_in_f(C, G)) ==
                                  M.guard_d(False{}, Check.all_in_f(C, G)) : U32} =
                            Equal.cong(Bool, U32,
                              q => M.guard_d(q, Check.all_in_f(C, G)),
                              Check.has_dup_f(C), False{}, ed)
                          +er3 : {M.guard_d(False{}, Check.all_in_f(C, G)) ==
                                  M.guard_m(True{}) : U32} =
                            Equal.cong(Bool, U32, q => M.guard_m(q),
                              Check.all_in_f(C, G), True{}, em)
                          +er : {M.guard_reason(G, C) == 0 : U32} =
                            Equal.trans(U32, M.guard_reason(G, C),
                              M.guard_d(False{}, Check.all_in_f(C, G)), 0,
                              Equal.trans(U32, M.guard_reason(G, C),
                                M.guard_g(True{}, Check.has_dup_f(C), Check.all_in_f(C, G)),
                                M.guard_d(False{}, Check.all_in_f(C, G)), er1, er2),
                              er3)
                          +eh0b : {M.guard_layout(0, bnd) == 0 : U32} =
                            Equal.trans(U32, M.guard_layout(0, bnd),
                              M.guard_layout(M.guard_reason(G, C), bnd), 0,
                              Equal.cong(U32, U32, q => M.guard_layout(q, bnd), 0,
                                M.guard_reason(G, C),
                                Equal.sym(U32, M.guard_reason(G, C), 0, er)),
                              WL.guard_all_layout(G, C, c, gg, bnd, ebnd, h))
                          +ef : {False{} == True{} : Bool} =
                            Equal.cong(U32, Bool, q => U32.is_eq(q, 0), 5, 0, eh0b)
                          Empty.absurd({Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768)) == True{} : Bool},
                            Logic.Proof.false_ne_true(ef))
                    case False{} e4b:
                      +hc : {Nat.is_le(M.len_words(C), 4096n) == True{} : Bool} =
                        Equal.sym(Bool, True{}, Nat.is_le(M.len_words(C), 4096n), e1b)
                      +hg : {Nat.is_le(M.len_words(G), 32767n) == True{} : Bool} =
                        Equal.sym(Bool, True{}, Nat.is_le(M.len_words(G), 32767n), e2b)
                      +ed : {Check.has_dup_f(C) == False{} : Bool} =
                        Equal.sym(Bool, False{}, Check.has_dup_f(C), e3b)
                      +em : {Check.all_in_f(C, G) == False{} : Bool} =
                        Equal.sym(Bool, False{}, Check.all_in_f(C, G), e4b)
                      +er1 : {M.guard_reason(G, C) ==
                              M.guard_g(True{}, Check.has_dup_f(C), Check.all_in_f(C, G)) : U32} =
                        Equal.trans(U32,
                          M.guard_reason(G, C),
                          M.guard_cards(True{}, Nat.is_le(M.len_words(G), 32767n),
                            Check.has_dup_f(C), Check.all_in_f(C, G)),
                          M.guard_g(True{}, Check.has_dup_f(C), Check.all_in_f(C, G)),
                          Equal.cong(Bool, U32,
                            q => M.guard_cards(q, Nat.is_le(M.len_words(G), 32767n),
                                   Check.has_dup_f(C), Check.all_in_f(C, G)),
                            Nat.is_le(M.len_words(C), 4096n), True{}, hc),
                          Equal.cong(Bool, U32,
                            q => M.guard_g(q, Check.has_dup_f(C), Check.all_in_f(C, G)),
                            Nat.is_le(M.len_words(G), 32767n), True{}, hg))
                      +er2 : {M.guard_g(True{}, Check.has_dup_f(C), Check.all_in_f(C, G)) ==
                              M.guard_d(False{}, Check.all_in_f(C, G)) : U32} =
                        Equal.cong(Bool, U32,
                          q => M.guard_d(q, Check.all_in_f(C, G)),
                          Check.has_dup_f(C), False{}, ed)
                      +er3 : {M.guard_d(False{}, Check.all_in_f(C, G)) ==
                              M.guard_m(False{}) : U32} =
                        Equal.cong(Bool, U32, q => M.guard_m(q),
                          Check.all_in_f(C, G), False{}, em)
                      +er : {M.guard_reason(G, C) == 4 : U32} =
                        Equal.trans(U32, M.guard_reason(G, C),
                          M.guard_d(False{}, Check.all_in_f(C, G)), 4,
                          Equal.trans(U32, M.guard_reason(G, C),
                            M.guard_g(True{}, Check.has_dup_f(C), Check.all_in_f(C, G)),
                            M.guard_d(False{}, Check.all_in_f(C, G)), er1, er2),
                          er3)
                      +eh = WL.guard_all_layout(G, C, c, gg, bnd, ebnd, h)
                      Empty.absurd({Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768)) == True{} : Bool},
                        WL.guard_layout_ne(4, bnd, G, C, er, eh, {==}, {==}))

def WL.guard_gg_lt32768(+tok: Bool, +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
    +c: U32, +gg: U32,
    +b1: Bool, +e1: {b1 == Nat.is_le(M.len_words(C), 4096n) : Bool},
    +b2: Bool, +e2: {b2 == Nat.is_le(M.len_words(G), 32767n) : Bool},
    +b3: Bool, +e3: {b3 == Check.has_dup_f(C) : Bool},
    +b4: Bool, +e4: {b4 == Check.all_in_f(C, G) : Bool},
    +bnd: Bool, +ebnd: {bnd == Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768)) : Bool},
    +h: {M.guard_all(tok, G, C, c, gg) == 0 : U32}) ->
  {U32.is_lt(gg, 32768) == True{} : Bool}:
  +ea = WL.guard_all_and(tok, G, C, c, gg, b1, e1, b2, e2, b3, e3, b4, e4,
    bnd, ebnd, h)
  Logic.Proof.and_true_r(G.layout_ok(c, gg), U32.is_lt(gg, 32768), ea)

def WL.guard_layout_ok(+tok: Bool, +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
    +c: U32, +gg: U32,
    +b1: Bool, +e1: {b1 == Nat.is_le(M.len_words(C), 4096n) : Bool},
    +b2: Bool, +e2: {b2 == Nat.is_le(M.len_words(G), 32767n) : Bool},
    +b3: Bool, +e3: {b3 == Check.has_dup_f(C) : Bool},
    +b4: Bool, +e4: {b4 == Check.all_in_f(C, G) : Bool},
    +bnd: Bool, +ebnd: {bnd == Bool.and(G.layout_ok(c, gg), U32.is_lt(gg, 32768)) : Bool},
    +h: {M.guard_all(tok, G, C, c, gg) == 0 : U32}) ->
  {G.layout_ok(c, gg) == True{} : Bool}:
  +ea = WL.guard_all_and(tok, G, C, c, gg, b1, e1, b2, e2, b3, e3, b4, e4,
    bnd, ebnd, h)
  Logic.Proof.and_true_l(G.layout_ok(c, gg), U32.is_lt(gg, 32768), ea)
