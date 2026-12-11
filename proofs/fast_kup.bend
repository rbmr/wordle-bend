# Soundness of the branching-factor upper bound `K.k_upper` (`src/fast/kup.bend`).
#
# `K.k_upper(a, o, k, c, gg)` walks the `k` candidate ids at `o..o+k-1`, reads
# each candidate's letter mask (`off_cmask`), duplicate mask (`off_cdup`) and
# five single-letter bitmasks (`off_cat`), accumulates per-position letter
# profiles, writes the six per-position masks of `prof.bend` to `P.pcell`, and
# writes `K = min(min(prod_i fct_i, k), 243)` to `K.kcell(c, gg)`.
#
# Note on the information-theoretic bound: the product bound
# `KU.classes(w, S) <= prod_i fct_i` (and even the tighter per-guess class
# product over `prof.bend`'s three planes) holds unconditionally for every
# five-letter guess `w` and candidate list `S`, even though a single position
# can take more than `fct_i` colors when a letter occurs once in every candidate
# (`bu[l] = 0`, `cd[l] = 0`) and is repeated in `w` (e.g.
# `S = [ABCDE, BACDE, BCADE]`, `w = AAFGH`: position 0 takes all 3 colors while
# `fct_0 = 2`). The proof therefore factors `Feedback.feedback(w, s)` by the
# distinct letters of `w`: every letter occurring at positions `P_l` in `w`
# produces at most `prod_{i in P_l} KU.pfct(i, l, cls(w, i), S) <= prod_{i in P_l} fct_i`
# distinct color tuples on `P_l`.
import Base
import ../src/feedback.bend as Feedback
import ../src/groups.bend as Groups
import ../src/tree.bend as Tree
import ../src/fast/arith.bend as A
import ../src/fast/geo.bend as G
import ../src/fast/tab.bend as T
import ../src/fast/prof.bend as P
import ../src/fast/kup.bend as K
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./feedback.bend as FbProof
import ./groupsdistinct.bend as GD
import ./cover_list.bend as CoverList
import ./classbound_nat.bend as CB
import ./fast_u32.bend as FU
import ./fast_arith.bend as FA
import ./fast_mul.bend as FM
import ./fast_tbl.bend as FT
import ./fast_geo.bend as GL
import ./fast_view.bend as EV
import ./fast_ep.bend as EP
import ./fast_ttw.bend as TW

# ---------------------------------------------------------------------------
# Section 1: Reference definitions, distinct feedback count, basic bounds,
# and monotonicity (Data lists only, no arrays)
# ---------------------------------------------------------------------------

# Five-letter word with every letter in 0..25.
def KU.word5_ok(+w: +List<Nat>) -> Bool:
  match w:
    case Con{l0, Con{l1, Con{l2, Con{l3, Con{l4, Nil{}}}}}}:
      Bool.and(Nat.is_lt(l0, 26n),
        Bool.and(Nat.is_lt(l1, 26n),
          Bool.and(Nat.is_lt(l2, 26n),
            Bool.and(Nat.is_lt(l3, 26n), Nat.is_lt(l4, 26n)))))
    case _:
      False{}

# Every word in a candidate list is a valid five-letter word.
def KU.all_word5(+S: +List<+List<Nat>>) -> Bool:
  match S:
    case Nil{}:
      True{}
    case Con{+s, +t}:
      Bool.and(KU.word5_ok(s), KU.all_word5(t))

# Feedback membership via `Feedback.feedback_eq`.
def KU.mem_fb(+fb: +List<Feedback.Color>, +fbs: +List<+List<Feedback.Color>>) -> Bool:
  match fbs:
    case Nil{}:
      False{}
    case Con{+h, +t}:
      Bool.or(Feedback.feedback_eq(fb, h), KU.mem_fb(fb, t))

# Deduplicate a feedback list, keeping the last occurrence of each pattern.
def KU.dedup_fb(+fbs: +List<+List<Feedback.Color>>) -> +List<+List<Feedback.Color>>:
  match fbs:
    case Nil{}:
      Nil{}
    case Con{+h, +t}:
      +dt = KU.dedup_fb(t)
      Feedback.Bool.case(+List<+List<Feedback.Color>>, KU.mem_fb(h, dt), dt, h <> dt)

# All feedbacks produced by guess `w` over candidate list `S`.
def KU.map_fb(+w: +List<Nat>, +S: +List<+List<Nat>>) -> +List<+List<Feedback.Color>>:
  match S:
    case Nil{}:
      Nil{}
    case Con{+s, +t}:
      Feedback.feedback(w, s) <> KU.map_fb(w, t)

# Number of distinct feedback values of `Feedback.feedback(w, s)` over `s` in `S`.
def KU.classes(+w: +List<Nat>, +S: +List<+List<Nat>>) -> Nat:
  List.length(&2, +List<Feedback.Color>, KU.dedup_fb(KU.map_fb(w, S)))

# Every element of `xs` occurs in `ys` (by `Feedback.feedback_eq`).
def KU.fb_subset(+xs: +List<+List<Feedback.Color>>,
    +ys: +List<+List<Feedback.Color>>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(KU.mem_fb(h, ys), KU.fb_subset(t, ys))

# No duplicate feedbacks in `xs`.
def KU.fb_nodup(+xs: +List<+List<Feedback.Color>>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(Bool.not(KU.mem_fb(h, t)), KU.fb_nodup(t))

# Remove every occurrence equal to `fb` from `ys`.
def KU.rm_fb(+fb: +List<Feedback.Color>,
    +ys: +List<+List<Feedback.Color>>) -> +List<+List<Feedback.Color>>:
  match ys:
    case Nil{}:
      Nil{}
    case Con{+h, +t}:
      Feedback.Bool.case(+List<+List<Feedback.Color>>,
        Feedback.feedback_eq(fb, h), KU.rm_fb(fb, t), h <> KU.rm_fb(fb, t))

# --- Equivalence properties of `Feedback.feedback_eq` ---

def KU.color_eq_refl(c: Feedback.Color) ->
  {Feedback.Color.eq(c, c) == True{} : Bool}:
  match c:
    case Feedback.Gray{}:
      {==}
    case Feedback.Yellow{}:
      {==}
    case Feedback.Green{}:
      {==}

def KU.color_eq_true(a: Feedback.Color, b: Feedback.Color,
    e: {Feedback.Color.eq(a, b) == True{} : Bool}) -> {a == b : Feedback.Color}:
  match a b:
    case Feedback.Gray{} Feedback.Gray{}:
      {==}
    case Feedback.Gray{} Feedback.Yellow{}:
      Empty.absurd({Feedback.Gray{} == Feedback.Yellow{} : Feedback.Color},
        Logic.Proof.false_ne_true(e))
    case Feedback.Gray{} Feedback.Green{}:
      Empty.absurd({Feedback.Gray{} == Feedback.Green{} : Feedback.Color},
        Logic.Proof.false_ne_true(e))
    case Feedback.Yellow{} Feedback.Gray{}:
      Empty.absurd({Feedback.Yellow{} == Feedback.Gray{} : Feedback.Color},
        Logic.Proof.false_ne_true(e))
    case Feedback.Yellow{} Feedback.Yellow{}:
      {==}
    case Feedback.Yellow{} Feedback.Green{}:
      Empty.absurd({Feedback.Yellow{} == Feedback.Green{} : Feedback.Color},
        Logic.Proof.false_ne_true(e))
    case Feedback.Green{} Feedback.Gray{}:
      Empty.absurd({Feedback.Green{} == Feedback.Gray{} : Feedback.Color},
        Logic.Proof.false_ne_true(e))
    case Feedback.Green{} Feedback.Yellow{}:
      Empty.absurd({Feedback.Green{} == Feedback.Yellow{} : Feedback.Color},
        Logic.Proof.false_ne_true(e))
    case Feedback.Green{} Feedback.Green{}:
      {==}

def KU.all_color_pairs_refl(+xs: +List<Feedback.Color>) ->
  {FbProof.FbPrf.all_pairs(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      FbProof.FbPrf.all_if_intro(
        u => FbProof.FbPrf.all_pairs(t, t),
        Feedback.Color.eq(h, h),
        KU.color_eq_refl(h),
        KU.all_color_pairs_refl(t))

def KU.feedback_eq_refl(+xs: +List<Feedback.Color>) ->
  {Feedback.feedback_eq(xs, xs) == True{} : Bool}:
  Logic.Proof.and_intro(
    Nat.is_eq(List.length(&2, Feedback.Color, xs),
              List.length(&2, Feedback.Color, xs)),
    FbProof.FbPrf.all_pairs(xs, xs),
    NatProof.NatPrf.is_eq_refl(List.length(&2, Feedback.Color, xs)),
    KU.all_color_pairs_refl(xs))

def KU.all_color_pairs_true(+a: +List<Feedback.Color>, +b: +List<Feedback.Color>,
    +len: {List.length(&2, Feedback.Color, a) == List.length(&2, Feedback.Color, b) : Nat},
    +e: {FbProof.FbPrf.all_pairs(a, b) == True{} : Bool}) ->
  {a == b : +List<Feedback.Color>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+b0, +bt}:
      Empty.absurd({Nil{} == b0 <> bt : +List<Feedback.Color>},
        NatProof.NatPrf.zero_ne_succ(List.length(&2, Feedback.Color, bt), len))
    case Con{+a0, +at} Nil{}:
      Empty.absurd({a0 <> at == Nil{} : +List<Feedback.Color>},
        NatProof.NatPrf.zero_ne_succ(List.length(&2, Feedback.Color, at),
          Equal.sym(Nat, List.length(&2, Feedback.Color, a0 <> at), 0n, len)))
    case Con{+a0, +at} Con{+b0, +bt}:
      +eh : {Feedback.Color.eq(a0, b0) == True{} : Bool} =
        FbProof.FbPrf.all_if_true_l(u => FbProof.FbPrf.all_pairs(at, bt),
          Feedback.Color.eq(a0, b0), e)
      +et : {FbProof.FbPrf.all_pairs(at, bt) == True{} : Bool} =
        FbProof.FbPrf.all_if_true_r(u => FbProof.FbPrf.all_pairs(at, bt),
          Feedback.Color.eq(a0, b0), e)
      +len_t : {List.length(&2, Feedback.Color, at)
                == List.length(&2, Feedback.Color, bt) : Nat} =
        Equal.cong(Nat, Nat, NatProof.NatPrf.pred,
          List.length(&2, Feedback.Color, a0 <> at),
          List.length(&2, Feedback.Color, b0 <> bt), len)
      +e0 : {a0 == b0 : Feedback.Color} = KU.color_eq_true(a0, b0, eh)
      +e1 : {at == bt : +List<Feedback.Color>} = KU.all_color_pairs_true(at, bt, len_t, et)
      Equal.trans(+List<Feedback.Color>, a0 <> at, b0 <> at, b0 <> bt,
        Equal.cong(Feedback.Color, +List<Feedback.Color>, x => x <> at, a0, b0, e0),
        Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>, x => b0 <> x, at, bt, e1))

def KU.feedback_eq_true(+a: +List<Feedback.Color>, +b: +List<Feedback.Color>,
    +e: {Feedback.feedback_eq(a, b) == True{} : Bool}) ->
  {a == b : +List<Feedback.Color>}:
  +hl : {Nat.is_eq(List.length(&2, Feedback.Color, a),
                   List.length(&2, Feedback.Color, b)) == True{} : Bool} =
    Logic.Proof.and_true_l(
      Nat.is_eq(List.length(&2, Feedback.Color, a),
                List.length(&2, Feedback.Color, b)),
      FbProof.FbPrf.all_pairs(a, b), e)
  +hp : {FbProof.FbPrf.all_pairs(a, b) == True{} : Bool} =
    Logic.Proof.and_true_r(
      Nat.is_eq(List.length(&2, Feedback.Color, a),
                List.length(&2, Feedback.Color, b)),
      FbProof.FbPrf.all_pairs(a, b), e)
  KU.all_color_pairs_true(a, b,
    NatProof.NatPrf.is_eq_true(
      List.length(&2, Feedback.Color, a),
      List.length(&2, Feedback.Color, b), hl),
    hp)

# --- Boolean helpers ---

def KU.or_l(+a: Bool, +b: Bool, +h: {a == True{} : Bool}) ->
  {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({Bool.or(False{}, b) == True{} : Bool},
        Logic.Proof.false_ne_true(h))

def KU.or_r(+a: Bool, +b: Bool, +h: {b == True{} : Bool}) ->
  {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def KU.or_elim(-T: Type, +a: Bool, +b: Bool,
    +h: {Bool.or(a, b) == True{} : Bool},
    ka: {a == True{} : Bool} -> T,
    kb: {b == True{} : Bool} -> T) -> T:
  match a:
    case True{}:
      ka({==})
    case False{}:
      kb(h)

def KU.not_true_eq_false(b: Bool, +h: {Bool.not(b) == True{} : Bool}) ->
  {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Logic.Proof.false_ne_true(h))
    case False{}:
      {==}

def KU.or_false_l(a: Bool, b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) ->
  {a == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Logic.Proof.true_ne_false(h))
    case False{}:
      {==}

def KU.or_false_r(a: Bool, b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) ->
  {b == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({b == False{} : Bool}, Logic.Proof.true_ne_false(h))
    case False{}:
      h

# --- Removing a feedback shrinks length and preserves other members ---

def KU.rm_fb_len_le_go(+fb: +List<Feedback.Color>, +h: +List<Feedback.Color>,
    +t: +List<+List<Feedback.Color>>, b: Bool,
    +ih: {Nat.is_le(List.length(&2, +List<Feedback.Color>, KU.rm_fb(fb, t)),
                    List.length(&2, +List<Feedback.Color>, t)) == True{} : Bool}) ->
  {Nat.is_le(
     List.length(&2, +List<Feedback.Color>,
       Feedback.Bool.case(+List<+List<Feedback.Color>>, b,
         KU.rm_fb(fb, t), h <> KU.rm_fb(fb, t))),
     1n+List.length(&2, +List<Feedback.Color>, t)) == True{} : Bool}:
  match b:
    case True{}:
      NatProof.Nat.is_le_trans(
        List.length(&2, +List<Feedback.Color>, KU.rm_fb(fb, t)),
        List.length(&2, +List<Feedback.Color>, t),
        1n+List.length(&2, +List<Feedback.Color>, t),
        ih,
        NatProof.Nat.is_le_of_lt(
          List.length(&2, +List<Feedback.Color>, t),
          1n+List.length(&2, +List<Feedback.Color>, t),
          NatProof.Nat.is_lt_succ_self(List.length(&2, +List<Feedback.Color>, t))))
    case False{}:
      ih

def KU.rm_fb_len_le(+fb: +List<Feedback.Color>,
    +ys: +List<+List<Feedback.Color>>) ->
  {Nat.is_le(List.length(&2, +List<Feedback.Color>, KU.rm_fb(fb, ys)),
             List.length(&2, +List<Feedback.Color>, ys)) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      KU.rm_fb_len_le_go(fb, h, t, Feedback.feedback_eq(fb, h),
        KU.rm_fb_len_le(fb, t))

def KU.rm_fb_len_lt_go(+fb: +List<Feedback.Color>, +h: +List<Feedback.Color>,
    +t: +List<+List<Feedback.Color>>, b: Bool,
    +eb: {b == Feedback.feedback_eq(fb, h) : Bool},
    +hm: {Bool.or(b, KU.mem_fb(fb, t)) == True{} : Bool},
    ih: {KU.mem_fb(fb, t) == True{} : Bool} ->
        {Nat.is_le(1n+List.length(&2, +List<Feedback.Color>, KU.rm_fb(fb, t)),
                   List.length(&2, +List<Feedback.Color>, t)) == True{} : Bool}) ->
  {Nat.is_le(
     1n+List.length(&2, +List<Feedback.Color>,
       Feedback.Bool.case(+List<+List<Feedback.Color>>, b,
         KU.rm_fb(fb, t), h <> KU.rm_fb(fb, t))),
     1n+List.length(&2, +List<Feedback.Color>, t)) == True{} : Bool}:
  match b:
    case True{}:
      KU.rm_fb_len_le(fb, t)
    case False{}:
      ih(hm)

def KU.rm_fb_len_lt(+fb: +List<Feedback.Color>,
    +ys: +List<+List<Feedback.Color>>,
    +hm: {KU.mem_fb(fb, ys) == True{} : Bool}) ->
  {Nat.is_le(1n+List.length(&2, +List<Feedback.Color>, KU.rm_fb(fb, ys)),
             List.length(&2, +List<Feedback.Color>, ys)) == True{} : Bool}:
  match ys:
    case Nil{}:
      Empty.absurd(
        {Nat.is_le(1n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      KU.rm_fb_len_lt_go(fb, h, t, Feedback.feedback_eq(fb, h), {==}, hm,
        mt => KU.rm_fb_len_lt(fb, t, mt))

def KU.rm_fb_mem_go(+x: +List<Feedback.Color>, +fb: +List<Feedback.Color>,
    +h: +List<Feedback.Color>, +t: +List<+List<Feedback.Color>>,
    bfh: Bool, +ebfh: {bfh == Feedback.feedback_eq(fb, h) : Bool},
    +hne: {Feedback.feedback_eq(fb, x) == False{} : Bool},
    +hm: {Bool.or(Feedback.feedback_eq(x, h), KU.mem_fb(x, t)) == True{} : Bool},
    ih: {KU.mem_fb(x, t) == True{} : Bool} ->
        {KU.mem_fb(x, KU.rm_fb(fb, t)) == True{} : Bool}) ->
  {KU.mem_fb(x, Feedback.Bool.case(+List<+List<Feedback.Color>>, bfh,
     KU.rm_fb(fb, t), h <> KU.rm_fb(fb, t))) == True{} : Bool}:
  match bfh:
    case True{}:
      +efh : {fb == h : +List<Feedback.Color>} =
        KU.feedback_eq_true(fb, h,
          Equal.sym(Bool, True{}, Feedback.feedback_eq(fb, h), ebfh))
      KU.or_elim(
        {KU.mem_fb(x, KU.rm_fb(fb, t)) == True{} : Bool},
        Feedback.feedback_eq(x, h), KU.mem_fb(x, t), hm,
        hxh =>
          +exh : {x == h : +List<Feedback.Color>} = KU.feedback_eq_true(x, h, hxh)
          +efx : {fb == x : +List<Feedback.Color>} =
            Equal.trans(+List<Feedback.Color>, fb, h, x, efh,
              Equal.sym(+List<Feedback.Color>, x, h, exh))
          +et : {Feedback.feedback_eq(fb, x) == True{} : Bool} =
            Equal.trans(Bool, Feedback.feedback_eq(fb, x),
              Feedback.feedback_eq(x, x), True{},
              Equal.cong(+List<Feedback.Color>, Bool, z => Feedback.feedback_eq(z, x),
                fb, x, efx),
              KU.feedback_eq_refl(x))
          Empty.absurd({KU.mem_fb(x, KU.rm_fb(fb, t)) == True{} : Bool},
            Logic.Proof.false_ne_true(
              Equal.trans(Bool, False{}, Feedback.feedback_eq(fb, x), True{},
                Equal.sym(Bool, Feedback.feedback_eq(fb, x), False{}, hne), et))),
        ht => ih(ht))
    case False{}:
      KU.or_elim(
        {Bool.or(Feedback.feedback_eq(x, h), KU.mem_fb(x, KU.rm_fb(fb, t))) == True{} : Bool},
        Feedback.feedback_eq(x, h), KU.mem_fb(x, t), hm,
        hxh => KU.or_l(Feedback.feedback_eq(x, h), KU.mem_fb(x, KU.rm_fb(fb, t)), hxh),
        ht => KU.or_r(Feedback.feedback_eq(x, h), KU.mem_fb(x, KU.rm_fb(fb, t)), ih(ht)))

def KU.rm_fb_mem(+x: +List<Feedback.Color>, +fb: +List<Feedback.Color>,
    +ys: +List<+List<Feedback.Color>>,
    +hne: {Feedback.feedback_eq(fb, x) == False{} : Bool},
    +hm: {KU.mem_fb(x, ys) == True{} : Bool}) ->
  {KU.mem_fb(x, KU.rm_fb(fb, ys)) == True{} : Bool}:
  match ys:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      KU.rm_fb_mem_go(x, fb, h, t, Feedback.feedback_eq(fb, h), {==}, hne, hm,
        mt => KU.rm_fb_mem(x, fb, t, hne, mt))

def KU.fb_subset_rm(+fb: +List<Feedback.Color>,
    +xs: +List<+List<Feedback.Color>>,
    +ys: +List<+List<Feedback.Color>>,
    +hnot: {KU.mem_fb(fb, xs) == False{} : Bool},
    +hsub: {KU.fb_subset(xs, ys) == True{} : Bool}) ->
  {KU.fb_subset(xs, KU.rm_fb(fb, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hne : {Feedback.feedback_eq(fb, h) == False{} : Bool} =
        KU.or_false_l(Feedback.feedback_eq(fb, h), KU.mem_fb(fb, t), hnot)
      +hnt : {KU.mem_fb(fb, t) == False{} : Bool} =
        KU.or_false_r(Feedback.feedback_eq(fb, h), KU.mem_fb(fb, t), hnot)
      +hmh : {KU.mem_fb(h, ys) == True{} : Bool} =
        Logic.Proof.and_true_l(KU.mem_fb(h, ys), KU.fb_subset(t, ys), hsub)
      +hmt : {KU.fb_subset(t, ys) == True{} : Bool} =
        Logic.Proof.and_true_r(KU.mem_fb(h, ys), KU.fb_subset(t, ys), hsub)
      Logic.Proof.and_intro(
        KU.mem_fb(h, KU.rm_fb(fb, ys)),
        KU.fb_subset(t, KU.rm_fb(fb, ys)),
        KU.rm_fb_mem(h, fb, ys, hne, hmh),
        KU.fb_subset_rm(fb, t, ys, hnt, hmt))

# Pigeonhole principle for deduplicated feedback lists:
# a duplicate-free list `xs` whose elements all occur in `ys` has `|xs| <= |ys|`.
def KU.nodup_fb_len_le(+xs: +List<+List<Feedback.Color>>,
    +ys: +List<+List<Feedback.Color>>,
    +hnd: {KU.fb_nodup(xs) == True{} : Bool},
    +hsub: {KU.fb_subset(xs, ys) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, +List<Feedback.Color>, xs),
             List.length(&2, +List<Feedback.Color>, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      NatProof.Nat.is_le_zero_l(List.length(&2, +List<Feedback.Color>, ys))
    case Con{+h, +t}:
      +hnh : {Bool.not(KU.mem_fb(h, t)) == True{} : Bool} =
        Logic.Proof.and_true_l(Bool.not(KU.mem_fb(h, t)), KU.fb_nodup(t), hnd)
      +hnt : {KU.fb_nodup(t) == True{} : Bool} =
        Logic.Proof.and_true_r(Bool.not(KU.mem_fb(h, t)), KU.fb_nodup(t), hnd)
      +hmh : {KU.mem_fb(h, ys) == True{} : Bool} =
        Logic.Proof.and_true_l(KU.mem_fb(h, ys), KU.fb_subset(t, ys), hsub)
      +hmt : {KU.fb_subset(t, ys) == True{} : Bool} =
        Logic.Proof.and_true_r(KU.mem_fb(h, ys), KU.fb_subset(t, ys), hsub)
      +hsub_rm : {KU.fb_subset(t, KU.rm_fb(h, ys)) == True{} : Bool} =
        KU.fb_subset_rm(h, t, ys, KU.not_true_eq_false(KU.mem_fb(h, t), hnh), hmt)
      +ih : {Nat.is_le(List.length(&2, +List<Feedback.Color>, t),
                       List.length(&2, +List<Feedback.Color>, KU.rm_fb(h, ys)))
             == True{} : Bool} =
        KU.nodup_fb_len_le(t, KU.rm_fb(h, ys), hnt, hsub_rm)
      +hlt : {Nat.is_le(1n+List.length(&2, +List<Feedback.Color>, KU.rm_fb(h, ys)),
                        List.length(&2, +List<Feedback.Color>, ys)) == True{} : Bool} =
        KU.rm_fb_len_lt(h, ys, hmh)
      NatProof.Nat.is_le_trans(
        1n+List.length(&2, +List<Feedback.Color>, t),
        1n+List.length(&2, +List<Feedback.Color>, KU.rm_fb(h, ys)),
        List.length(&2, +List<Feedback.Color>, ys),
        ih, hlt)

# --- Properties of `KU.dedup_fb` ---

def KU.dedup_fb_nodup_go(+h: +List<Feedback.Color>,
    +dt: +List<+List<Feedback.Color>>, b: Bool,
    +eb: {b == KU.mem_fb(h, dt) : Bool},
    +hnd: {KU.fb_nodup(dt) == True{} : Bool}) ->
  {KU.fb_nodup(Feedback.Bool.case(+List<+List<Feedback.Color>>, b, dt, h <> dt))
   == True{} : Bool}:
  match b:
    case True{}:
      hnd
    case False{}:
      +hf : {KU.mem_fb(h, dt) == False{} : Bool} =
        Equal.sym(Bool, False{}, KU.mem_fb(h, dt), eb)
      +hnt : {Bool.not(KU.mem_fb(h, dt)) == True{} : Bool} =
        Equal.cong(Bool, Bool, x => Bool.not(x), KU.mem_fb(h, dt), False{}, hf)
      Logic.Proof.and_intro(Bool.not(KU.mem_fb(h, dt)), KU.fb_nodup(dt), hnt, hnd)

def KU.dedup_fb_nodup(+xs: +List<+List<Feedback.Color>>) ->
  {KU.fb_nodup(KU.dedup_fb(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      KU.dedup_fb_nodup_go(h, KU.dedup_fb(t), KU.mem_fb(h, KU.dedup_fb(t)), {==},
        KU.dedup_fb_nodup(t))

def KU.mem_dedup_of_mem_go(+x: +List<Feedback.Color>, +h: +List<Feedback.Color>,
    +dt: +List<+List<Feedback.Color>>, b: Bool,
    +eb: {b == KU.mem_fb(h, dt) : Bool},
    +hx: {Bool.or(Feedback.feedback_eq(x, h), KU.mem_fb(x, dt)) == True{} : Bool}) ->
  {KU.mem_fb(x, Feedback.Bool.case(+List<+List<Feedback.Color>>, b, dt, h <> dt))
   == True{} : Bool}:
  match b:
    case True{}:
      KU.or_elim(
        {KU.mem_fb(x, dt) == True{} : Bool},
        Feedback.feedback_eq(x, h), KU.mem_fb(x, dt), hx,
        hxh =>
          +exh : {x == h : +List<Feedback.Color>} = KU.feedback_eq_true(x, h, hxh)
          Equal.trans(Bool, KU.mem_fb(x, dt), KU.mem_fb(h, dt), True{},
            Equal.cong(+List<Feedback.Color>, Bool, z => KU.mem_fb(z, dt), x, h, exh),
            Equal.sym(Bool, True{}, KU.mem_fb(h, dt), eb)),
        hdt => hdt)
    case False{}:
      hx

def KU.mem_dedup_of_mem(+x: +List<Feedback.Color>,
    +xs: +List<+List<Feedback.Color>>,
    +hm: {KU.mem_fb(x, xs) == True{} : Bool}) ->
  {KU.mem_fb(x, KU.dedup_fb(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      +hx : {Bool.or(Feedback.feedback_eq(x, h), KU.mem_fb(x, KU.dedup_fb(t))) == True{} : Bool} =
        KU.or_elim(
          {Bool.or(Feedback.feedback_eq(x, h), KU.mem_fb(x, KU.dedup_fb(t))) == True{} : Bool},
          Feedback.feedback_eq(x, h), KU.mem_fb(x, t), hm,
          hxh => KU.or_l(Feedback.feedback_eq(x, h), KU.mem_fb(x, KU.dedup_fb(t)), hxh),
          ht => KU.or_r(Feedback.feedback_eq(x, h), KU.mem_fb(x, KU.dedup_fb(t)),
                  KU.mem_dedup_of_mem(x, t, ht)))
      KU.mem_dedup_of_mem_go(x, h, KU.dedup_fb(t), KU.mem_fb(h, KU.dedup_fb(t)), {==}, hx)

def KU.dedup_fb_subset_go(+h: +List<Feedback.Color>,
    +dt: +List<+List<Feedback.Color>>,
    +ys: +List<+List<Feedback.Color>>, b: Bool,
    +hmh: {KU.mem_fb(h, ys) == True{} : Bool},
    +hdt: {KU.fb_subset(dt, ys) == True{} : Bool}) ->
  {KU.fb_subset(Feedback.Bool.case(+List<+List<Feedback.Color>>, b, dt, h <> dt), ys)
   == True{} : Bool}:
  match b:
    case True{}:
      hdt
    case False{}:
      Logic.Proof.and_intro(KU.mem_fb(h, ys), KU.fb_subset(dt, ys), hmh, hdt)

def KU.dedup_fb_subset(+xs: +List<+List<Feedback.Color>>,
    +ys: +List<+List<Feedback.Color>>,
    +hsub: {KU.fb_subset(xs, ys) == True{} : Bool}) ->
  {KU.fb_subset(KU.dedup_fb(xs), ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hmh = Logic.Proof.and_true_l(KU.mem_fb(h, ys), KU.fb_subset(t, ys), hsub)
      +hmt = Logic.Proof.and_true_r(KU.mem_fb(h, ys), KU.fb_subset(t, ys), hsub)
      KU.dedup_fb_subset_go(h, KU.dedup_fb(t), ys, KU.mem_fb(h, KU.dedup_fb(t)),
        hmh, KU.dedup_fb_subset(t, ys, hmt))

# Master bound lemma: if every feedback of `w` on `S` appears in `U`,
# then `KU.classes(w, S) <= |U|`.
def KU.classes_le_of_cover(+w: +List<Nat>, +S: +List<+List<Nat>>,
    +U: +List<+List<Feedback.Color>>,
    +hsub: {KU.fb_subset(KU.map_fb(w, S), U) == True{} : Bool}) ->
  {Nat.is_le(KU.classes(w, S), List.length(&2, +List<Feedback.Color>, U))
   == True{} : Bool}:
  KU.nodup_fb_len_le(KU.dedup_fb(KU.map_fb(w, S)), U,
    KU.dedup_fb_nodup(KU.map_fb(w, S)),
    KU.dedup_fb_subset(KU.map_fb(w, S), U, hsub))

# --- Bound 1: `KU.classes(w, S) <= |S|` ---

def KU.dedup_fb_len_le_go(+h: +List<Feedback.Color>,
    +dt: +List<+List<Feedback.Color>>, +n: Nat, b: Bool,
    +ih: {Nat.is_le(List.length(&2, +List<Feedback.Color>, dt), n) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, +List<Feedback.Color>,
     Feedback.Bool.case(+List<+List<Feedback.Color>>, b, dt, h <> dt)), 1n+n)
   == True{} : Bool}:
  match b:
    case True{}:
      NatProof.Nat.is_le_trans(List.length(&2, +List<Feedback.Color>, dt), n, 1n+n,
        ih, NatProof.Nat.is_le_of_lt(n, 1n+n, NatProof.Nat.is_lt_succ_self(n)))
    case False{}:
      ih

def KU.dedup_fb_len_le(+xs: +List<+List<Feedback.Color>>) ->
  {Nat.is_le(List.length(&2, +List<Feedback.Color>, KU.dedup_fb(xs)),
             List.length(&2, +List<Feedback.Color>, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      KU.dedup_fb_len_le_go(h, KU.dedup_fb(t),
        List.length(&2, +List<Feedback.Color>, t),
        KU.mem_fb(h, KU.dedup_fb(t)),
        KU.dedup_fb_len_le(t))

def KU.map_fb_len(+w: +List<Nat>, +S: +List<+List<Nat>>) ->
  {List.length(&2, +List<Feedback.Color>, KU.map_fb(w, S))
   == List.length(&2, +List<Nat>, S) : Nat}:
  match S:
    case Nil{}:
      {==}
    case Con{+s, +t}:
      Equal.cong(Nat, Nat, x => 1n+x,
        List.length(&2, +List<Feedback.Color>, KU.map_fb(w, t)),
        List.length(&2, +List<Nat>, t),
        KU.map_fb_len(w, t))

def KU.classes_le_len(+w: +List<Nat>, +S: +List<+List<Nat>>) ->
  {Nat.is_le(KU.classes(w, S), List.length(&2, +List<Nat>, S)) == True{} : Bool}:
  NatProof.Nat.is_le_eq_r(
    KU.classes(w, S),
    List.length(&2, +List<Feedback.Color>, KU.map_fb(w, S)),
    List.length(&2, +List<Nat>, S),
    KU.map_fb_len(w, S),
    KU.dedup_fb_len_le(KU.map_fb(w, S)))

# --- Bound 2: `KU.classes(w, S) <= 243` for any 5-letter guess `w` ---

def KU.cons_all(+c: Feedback.Color, +xs: +List<+List<Feedback.Color>>) ->
  +List<+List<Feedback.Color>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, +t}:
      (c <> h) <> KU.cons_all(c, t)

def KU.all_fb(+n: Nat) -> +List<+List<Feedback.Color>>:
  match n:
    case 0n:
      Nil{} <> Nil{}
    case 1n+p:
      +r = KU.all_fb(p)
      List.append(&2, +List<Feedback.Color>,
        KU.cons_all(Feedback.Gray{}, r),
        List.append(&2, +List<Feedback.Color>,
          KU.cons_all(Feedback.Yellow{}, r),
          KU.cons_all(Feedback.Green{}, r)))

def KU.cons_all_len(+c: Feedback.Color, +xs: +List<+List<Feedback.Color>>) ->
  {List.length(&2, +List<Feedback.Color>, KU.cons_all(c, xs))
   == List.length(&2, +List<Feedback.Color>, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, x => 1n+x,
        List.length(&2, +List<Feedback.Color>, KU.cons_all(c, t)),
        List.length(&2, +List<Feedback.Color>, t),
        KU.cons_all_len(c, t))

def KU.fb_len_append(+xs: +List<+List<Feedback.Color>>,
    +ys: +List<+List<Feedback.Color>>) ->
  {List.length(&2, +List<Feedback.Color>,
     List.append(&2, +List<Feedback.Color>, xs, ys))
   == Nat.add(List.length(&2, +List<Feedback.Color>, xs),
              List.length(&2, +List<Feedback.Color>, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, x => 1n+x,
        List.length(&2, +List<Feedback.Color>,
          List.append(&2, +List<Feedback.Color>, t, ys)),
        Nat.add(List.length(&2, +List<Feedback.Color>, t),
                List.length(&2, +List<Feedback.Color>, ys)),
        KU.fb_len_append(t, ys))

def KU.pow3(+n: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+p:
      +r = KU.pow3(p)
      Nat.add(r, Nat.add(r, r))

def KU.all_fb_len(+n: Nat) ->
  {List.length(&2, +List<Feedback.Color>, KU.all_fb(n)) == KU.pow3(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +r = KU.all_fb(p)
      +ih : {List.length(&2, +List<Feedback.Color>, r) == KU.pow3(p) : Nat} =
        KU.all_fb_len(p)
      +e1 : {List.length(&2, +List<Feedback.Color>, KU.all_fb(1n+p))
             == Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Gray{}, r)),
                  Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Yellow{}, r)),
                          List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Green{}, r)))) : Nat} =
        Equal.trans(Nat,
          List.length(&2, +List<Feedback.Color>, KU.all_fb(1n+p)),
          Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Gray{}, r)),
            List.length(&2, +List<Feedback.Color>,
              List.append(&2, +List<Feedback.Color>,
                KU.cons_all(Feedback.Yellow{}, r),
                KU.cons_all(Feedback.Green{}, r)))),
          Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Gray{}, r)),
            Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Yellow{}, r)),
                    List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Green{}, r)))),
          KU.fb_len_append(KU.cons_all(Feedback.Gray{}, r),
            List.append(&2, +List<Feedback.Color>,
              KU.cons_all(Feedback.Yellow{}, r),
              KU.cons_all(Feedback.Green{}, r))),
          Equal.cong(Nat, Nat,
            x => Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Gray{}, r)), x),
            List.length(&2, +List<Feedback.Color>,
              List.append(&2, +List<Feedback.Color>,
                KU.cons_all(Feedback.Yellow{}, r),
                KU.cons_all(Feedback.Green{}, r))),
            Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Yellow{}, r)),
                    List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Green{}, r))),
            KU.fb_len_append(KU.cons_all(Feedback.Yellow{}, r),
              KU.cons_all(Feedback.Green{}, r))))
      +eg = Equal.trans(Nat,
              List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Gray{}, r)),
              List.length(&2, +List<Feedback.Color>, r), KU.pow3(p),
              KU.cons_all_len(Feedback.Gray{}, r), ih)
      +ey = Equal.trans(Nat,
              List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Yellow{}, r)),
              List.length(&2, +List<Feedback.Color>, r), KU.pow3(p),
              KU.cons_all_len(Feedback.Yellow{}, r), ih)
      +en = Equal.trans(Nat,
              List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Green{}, r)),
              List.length(&2, +List<Feedback.Color>, r), KU.pow3(p),
              KU.cons_all_len(Feedback.Green{}, r), ih)
      +e2 = Equal.trans(Nat,
              Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Gray{}, r)),
                Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Yellow{}, r)),
                        List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Green{}, r)))),
              Nat.add(KU.pow3(p),
                Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Yellow{}, r)),
                        List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Green{}, r)))),
              Nat.add(KU.pow3(p), Nat.add(KU.pow3(p), KU.pow3(p))),
              Equal.cong(Nat, Nat,
                x => Nat.add(x, Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Yellow{}, r)),
                                        List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Green{}, r)))),
                List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Gray{}, r)),
                KU.pow3(p), eg),
              Equal.cong(Nat, Nat, x => Nat.add(KU.pow3(p), x),
                Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Yellow{}, r)),
                        List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Green{}, r))),
                Nat.add(KU.pow3(p), KU.pow3(p)),
                Equal.trans(Nat,
                  Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Yellow{}, r)),
                          List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Green{}, r))),
                  Nat.add(KU.pow3(p),
                          List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Green{}, r))),
                  Nat.add(KU.pow3(p), KU.pow3(p)),
                  Equal.cong(Nat, Nat,
                    x => Nat.add(x, List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Green{}, r))),
                    List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Yellow{}, r)),
                    KU.pow3(p), ey),
                  Equal.cong(Nat, Nat, x => Nat.add(KU.pow3(p), x),
                    List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Green{}, r)),
                    KU.pow3(p), en))))
      Equal.trans(Nat,
        List.length(&2, +List<Feedback.Color>, KU.all_fb(1n+p)),
        Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Gray{}, r)),
          Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Yellow{}, r)),
                  List.length(&2, +List<Feedback.Color>, KU.cons_all(Feedback.Green{}, r)))),
        KU.pow3(1n+p), e1, e2)

def KU.mem_fb_append_l(+x: +List<Feedback.Color>,
    +xs: +List<+List<Feedback.Color>>, +ys: +List<+List<Feedback.Color>>,
    +h: {KU.mem_fb(x, xs) == True{} : Bool}) ->
  {KU.mem_fb(x, List.append(&2, +List<Feedback.Color>, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({KU.mem_fb(x, ys) == True{} : Bool}, Logic.Proof.false_ne_true(h))
    case Con{+a, +t}:
      KU.or_elim(
        {Bool.or(Feedback.feedback_eq(x, a),
                 KU.mem_fb(x, List.append(&2, +List<Feedback.Color>, t, ys))) == True{} : Bool},
        Feedback.feedback_eq(x, a), KU.mem_fb(x, t), h,
        ha => KU.or_l(Feedback.feedback_eq(x, a),
                KU.mem_fb(x, List.append(&2, +List<Feedback.Color>, t, ys)), ha),
        ht => KU.or_r(Feedback.feedback_eq(x, a),
                KU.mem_fb(x, List.append(&2, +List<Feedback.Color>, t, ys)),
                KU.mem_fb_append_l(x, t, ys, ht)))

def KU.mem_fb_append_r(+x: +List<Feedback.Color>,
    +xs: +List<+List<Feedback.Color>>, +ys: +List<+List<Feedback.Color>>,
    +h: {KU.mem_fb(x, ys) == True{} : Bool}) ->
  {KU.mem_fb(x, List.append(&2, +List<Feedback.Color>, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +t}:
      KU.or_r(Feedback.feedback_eq(x, a),
        KU.mem_fb(x, List.append(&2, +List<Feedback.Color>, t, ys)),
        KU.mem_fb_append_r(x, t, ys, h))

def KU.mem_cons_all(+c: Feedback.Color, +fb: +List<Feedback.Color>,
    +xs: +List<+List<Feedback.Color>>,
    +hm: {KU.mem_fb(fb, xs) == True{} : Bool}) ->
  {KU.mem_fb(c <> fb, KU.cons_all(c, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      KU.or_elim(
        {Bool.or(Feedback.feedback_eq(c <> fb, c <> h),
                 KU.mem_fb(c <> fb, KU.cons_all(c, t))) == True{} : Bool},
        Feedback.feedback_eq(fb, h), KU.mem_fb(fb, t), hm,
        hh =>
          +efh : {fb == h : +List<Feedback.Color>} = KU.feedback_eq_true(fb, h, hh)
          +ec : {Feedback.feedback_eq(c <> fb, c <> h) == True{} : Bool} =
            Equal.trans(Bool, Feedback.feedback_eq(c <> fb, c <> h),
              Feedback.feedback_eq(c <> h, c <> h), True{},
              Equal.cong(+List<Feedback.Color>, Bool,
                z => Feedback.feedback_eq(c <> z, c <> h), fb, h, efh),
              KU.feedback_eq_refl(c <> h))
          KU.or_l(Feedback.feedback_eq(c <> fb, c <> h),
            KU.mem_fb(c <> fb, KU.cons_all(c, t)), ec),
        ht =>
          KU.or_r(Feedback.feedback_eq(c <> fb, c <> h),
            KU.mem_fb(c <> fb, KU.cons_all(c, t)),
            KU.mem_cons_all(c, fb, t, ht)))

def KU.mem_all_fb(+fb: +List<Feedback.Color>) ->
  {KU.mem_fb(fb, KU.all_fb(List.length(&2, Feedback.Color, fb))) == True{} : Bool}:
  match fb:
    case Nil{}:
      {==}
    case Con{c, +t}:
      match c:
        case Feedback.Gray{}:
          +ih = KU.mem_all_fb(t)
          +r = KU.all_fb(List.length(&2, Feedback.Color, t))
          KU.mem_fb_append_l(Feedback.Gray{} <> t,
            KU.cons_all(Feedback.Gray{}, r),
            List.append(&2, +List<Feedback.Color>,
              KU.cons_all(Feedback.Yellow{}, r),
              KU.cons_all(Feedback.Green{}, r)),
            KU.mem_cons_all(Feedback.Gray{}, t, r, ih))
        case Feedback.Yellow{}:
          +ih = KU.mem_all_fb(t)
          +r = KU.all_fb(List.length(&2, Feedback.Color, t))
          KU.mem_fb_append_r(Feedback.Yellow{} <> t,
            KU.cons_all(Feedback.Gray{}, r),
            List.append(&2, +List<Feedback.Color>,
              KU.cons_all(Feedback.Yellow{}, r),
              KU.cons_all(Feedback.Green{}, r)),
            KU.mem_fb_append_l(Feedback.Yellow{} <> t,
              KU.cons_all(Feedback.Yellow{}, r),
              KU.cons_all(Feedback.Green{}, r),
              KU.mem_cons_all(Feedback.Yellow{}, t, r, ih)))
        case Feedback.Green{}:
          +ih = KU.mem_all_fb(t)
          +r = KU.all_fb(List.length(&2, Feedback.Color, t))
          KU.mem_fb_append_r(Feedback.Green{} <> t,
            KU.cons_all(Feedback.Gray{}, r),
            List.append(&2, +List<Feedback.Color>,
              KU.cons_all(Feedback.Yellow{}, r),
              KU.cons_all(Feedback.Green{}, r)),
            KU.mem_fb_append_r(Feedback.Green{} <> t,
              KU.cons_all(Feedback.Yellow{}, r),
              KU.cons_all(Feedback.Green{}, r),
              KU.mem_cons_all(Feedback.Green{}, t, r, ih)))

def KU.feedback_length_go(+g: +List<Nat>, +a: +List<Nat>,
    +pool: +List<Nat>, same: Bool) ->
  {List.length(&2, Feedback.Color, Feedback.feedback.go(g, a, pool, same))
   == List.length(&2, Nat, g) : Nat}:
  match g:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match a:
        case Nil{}:
          Equal.cong(Nat, Nat, x => 1n+x,
            List.length(&2, Feedback.Color, Feedback.feedback.go(t, Nil{}, Nil{}, False{})),
            List.length(&2, Nat, t),
            KU.feedback_length_go(t, Nil{}, Nil{}, False{}))
        case Con{+a0, +at}:
          match same:
            case True{}:
              Equal.cong(Nat, Nat, x => 1n+x,
                List.length(&2, Feedback.Color,
                  Feedback.feedback.go(t, at, pool, Feedback.next_same(t, at))),
                List.length(&2, Nat, t),
                KU.feedback_length_go(t, at, pool, Feedback.next_same(t, at)))
            case False{}:
              Equal.cong(Nat, Nat, x => 1n+x,
                List.length(&2, Feedback.Color,
                  Feedback.feedback.go(t, at,
                    Feedback.consume_pool(h, pool, Feedback.next_letter_same(h, pool)),
                    Feedback.next_same(t, at))),
                List.length(&2, Nat, t),
                KU.feedback_length_go(t, at,
                  Feedback.consume_pool(h, pool, Feedback.next_letter_same(h, pool)),
                  Feedback.next_same(t, at)))

def KU.feedback_length(+g: +List<Nat>, +a: +List<Nat>) ->
  {List.length(&2, Feedback.Color, Feedback.feedback(g, a))
   == List.length(&2, Nat, g) : Nat}:
  KU.feedback_length_go(g, a, Feedback.non_green(g, a), Feedback.next_same(g, a))

def KU.map_fb_in_all(+w: +List<Nat>, +S: +List<+List<Nat>>) ->
  {KU.fb_subset(KU.map_fb(w, S), KU.all_fb(List.length(&2, Nat, w)))
   == True{} : Bool}:
  match S:
    case Nil{}:
      {==}
    case Con{+s, +t}:
      +hm : {KU.mem_fb(Feedback.feedback(w, s), KU.all_fb(List.length(&2, Nat, w)))
             == True{} : Bool} =
        Equal.trans(Bool,
          KU.mem_fb(Feedback.feedback(w, s), KU.all_fb(List.length(&2, Nat, w))),
          KU.mem_fb(Feedback.feedback(w, s),
            KU.all_fb(List.length(&2, Feedback.Color, Feedback.feedback(w, s)))),
          True{},
          Equal.cong(Nat, Bool, n => KU.mem_fb(Feedback.feedback(w, s), KU.all_fb(n)),
            List.length(&2, Nat, w),
            List.length(&2, Feedback.Color, Feedback.feedback(w, s)),
            Equal.sym(Nat,
              List.length(&2, Feedback.Color, Feedback.feedback(w, s)),
              List.length(&2, Nat, w),
              KU.feedback_length(w, s))),
          KU.mem_all_fb(Feedback.feedback(w, s)))
      Logic.Proof.and_intro(
        KU.mem_fb(Feedback.feedback(w, s), KU.all_fb(List.length(&2, Nat, w))),
        KU.fb_subset(KU.map_fb(w, t), KU.all_fb(List.length(&2, Nat, w))),
        hm, KU.map_fb_in_all(w, t))

def KU.word5_len(+w: +List<Nat>, +hw: {KU.word5_ok(w) == True{} : Bool}) ->
  {List.length(&2, Nat, w) == 5n : Nat}:
  match w:
    case Con{l0, Con{l1, Con{l2, Con{l3, Con{l4, Nil{}}}}}}:
      {==}
    case Nil{}:
      Empty.absurd({0n == 5n : Nat}, Logic.Proof.false_ne_true(hw))
    case Con{_, Nil{}}:
      Empty.absurd({1n == 5n : Nat}, Logic.Proof.false_ne_true(hw))
    case Con{_, Con{_, Nil{}}}:
      Empty.absurd({2n == 5n : Nat}, Logic.Proof.false_ne_true(hw))
    case Con{_, Con{_, Con{_, Nil{}}}}:
      Empty.absurd({3n == 5n : Nat}, Logic.Proof.false_ne_true(hw))
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      Empty.absurd({4n == 5n : Nat}, Logic.Proof.false_ne_true(hw))
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, +r}}}}}}:
      Empty.absurd({6n+List.length(&2, Nat, r) == 5n : Nat},
        Logic.Proof.false_ne_true(hw))

def KU.classes_le_243(+w: +List<Nat>, +S: +List<+List<Nat>>,
    +hw: {List.length(&2, Nat, w) == 5n : Nat}) ->
  {Nat.is_le(KU.classes(w, S), 243n) == True{} : Bool}:
  +h0 : {Nat.is_le(KU.classes(w, S),
           List.length(&2, +List<Feedback.Color>,
             KU.all_fb(List.length(&2, Nat, w)))) == True{} : Bool} =
    KU.classes_le_of_cover(w, S, KU.all_fb(List.length(&2, Nat, w)),
      KU.map_fb_in_all(w, S))
  +elen : {List.length(&2, +List<Feedback.Color>,
             KU.all_fb(List.length(&2, Nat, w))) == 243n : Nat} =
    Equal.trans(Nat,
      List.length(&2, +List<Feedback.Color>, KU.all_fb(List.length(&2, Nat, w))),
      KU.pow3(List.length(&2, Nat, w)),
      243n,
      KU.all_fb_len(List.length(&2, Nat, w)),
      Equal.trans(Nat, KU.pow3(List.length(&2, Nat, w)), KU.pow3(5n), 243n,
        Equal.cong(Nat, Nat, n => KU.pow3(n), List.length(&2, Nat, w), 5n, hw),
        {==}))
  NatProof.Nat.is_le_eq_r(KU.classes(w, S),
    List.length(&2, +List<Feedback.Color>, KU.all_fb(List.length(&2, Nat, w))),
    243n, elen, h0)

# --- Monotonicity (Goal 4): subset and subsequence ---

def KU.mem_word(+x: +List<Nat>, +S: +List<+List<Nat>>) -> Bool:
  match S:
    case Nil{}:
      False{}
    case Con{+h, +t}:
      Bool.or(Feedback.word_eq(x, h), KU.mem_word(x, t))

def KU.word_subset(+S1: +List<+List<Nat>>, +S2: +List<+List<Nat>>) -> Bool:
  match S1:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(KU.mem_word(h, S2), KU.word_subset(t, S2))

def KU.mem_map_fb_of_mem(+w: +List<Nat>, +s: +List<Nat>, +S: +List<+List<Nat>>,
    +hm: {KU.mem_word(s, S) == True{} : Bool}) ->
  {KU.mem_fb(Feedback.feedback(w, s), KU.map_fb(w, S)) == True{} : Bool}:
  match S:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      KU.or_elim(
        {Bool.or(Feedback.feedback_eq(Feedback.feedback(w, s), Feedback.feedback(w, h)),
                 KU.mem_fb(Feedback.feedback(w, s), KU.map_fb(w, t))) == True{} : Bool},
        Feedback.word_eq(s, h), KU.mem_word(s, t), hm,
        hsh =>
          +esh : {s == h : +List<Nat>} = CoverList.Cover.word_eq_true(s, h, hsh)
          +efb : {Feedback.feedback_eq(Feedback.feedback(w, s), Feedback.feedback(w, h))
                  == True{} : Bool} =
            Equal.trans(Bool,
              Feedback.feedback_eq(Feedback.feedback(w, s), Feedback.feedback(w, h)),
              Feedback.feedback_eq(Feedback.feedback(w, h), Feedback.feedback(w, h)),
              True{},
              Equal.cong(+List<Nat>, Bool,
                z => Feedback.feedback_eq(Feedback.feedback(w, z), Feedback.feedback(w, h)),
                s, h, esh),
              KU.feedback_eq_refl(Feedback.feedback(w, h)))
          KU.or_l(Feedback.feedback_eq(Feedback.feedback(w, s), Feedback.feedback(w, h)),
            KU.mem_fb(Feedback.feedback(w, s), KU.map_fb(w, t)), efb),
        ht =>
          KU.or_r(Feedback.feedback_eq(Feedback.feedback(w, s), Feedback.feedback(w, h)),
            KU.mem_fb(Feedback.feedback(w, s), KU.map_fb(w, t)),
            KU.mem_map_fb_of_mem(w, s, t, ht)))

def KU.map_fb_subset_dedup(+w: +List<Nat>,
    +S1: +List<+List<Nat>>, +S2: +List<+List<Nat>>,
    +hsub: {KU.word_subset(S1, S2) == True{} : Bool}) ->
  {KU.fb_subset(KU.map_fb(w, S1), KU.dedup_fb(KU.map_fb(w, S2))) == True{} : Bool}:
  match S1:
    case Nil{}:
      {==}
    case Con{+s, +t}:
      +hs = Logic.Proof.and_true_l(KU.mem_word(s, S2), KU.word_subset(t, S2), hsub)
      +ht = Logic.Proof.and_true_r(KU.mem_word(s, S2), KU.word_subset(t, S2), hsub)
      Logic.Proof.and_intro(
        KU.mem_fb(Feedback.feedback(w, s), KU.dedup_fb(KU.map_fb(w, S2))),
        KU.fb_subset(KU.map_fb(w, t), KU.dedup_fb(KU.map_fb(w, S2))),
        KU.mem_dedup_of_mem(Feedback.feedback(w, s), KU.map_fb(w, S2),
          KU.mem_map_fb_of_mem(w, s, S2, hs)),
        KU.map_fb_subset_dedup(w, t, S2, ht))

# Monotonicity under subset: if every word of `S1` occurs in `S2`, then
# `KU.classes(w, S1) <= KU.classes(w, S2)`.
def KU.classes_mono_subset(+w: +List<Nat>,
    +S1: +List<+List<Nat>>, +S2: +List<+List<Nat>>,
    +hsub: {KU.word_subset(S1, S2) == True{} : Bool}) ->
  {Nat.is_le(KU.classes(w, S1), KU.classes(w, S2)) == True{} : Bool}:
  KU.classes_le_of_cover(w, S1, KU.dedup_fb(KU.map_fb(w, S2)),
    KU.map_fb_subset_dedup(w, S1, S2, hsub))

def KU.all_nat_pairs_refl(+xs: +List<Nat>) ->
  {CoverList.Cover.nat_pairs(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      FbProof.FbPrf.all_if_intro(
        u => CoverList.Cover.nat_pairs(t, t),
        Nat.is_eq(h, h),
        NatProof.NatPrf.is_eq_refl(h),
        KU.all_nat_pairs_refl(t))

def KU.word_eq_refl(+w: +List<Nat>) -> {Feedback.word_eq(w, w) == True{} : Bool}:
  Logic.Proof.and_intro(
    Nat.is_eq(List.length(&2, Nat, w), List.length(&2, Nat, w)),
    CoverList.Cover.nat_pairs(w, w),
    NatProof.NatPrf.is_eq_refl(List.length(&2, Nat, w)),
    KU.all_nat_pairs_refl(w))

def KU.word_subset_cons_r(+S1: +List<+List<Nat>>, +y: +List<Nat>,
    +S2: +List<+List<Nat>>,
    +h: {KU.word_subset(S1, S2) == True{} : Bool}) ->
  {KU.word_subset(S1, y <> S2) == True{} : Bool}:
  match S1:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +hx = Logic.Proof.and_true_l(KU.mem_word(x, S2), KU.word_subset(t, S2), h)
      +ht = Logic.Proof.and_true_r(KU.mem_word(x, S2), KU.word_subset(t, S2), h)
      Logic.Proof.and_intro(
        Bool.or(Feedback.word_eq(x, y), KU.mem_word(x, S2)),
        KU.word_subset(t, y <> S2),
        KU.or_r(Feedback.word_eq(x, y), KU.mem_word(x, S2), hx),
        KU.word_subset_cons_r(t, y, S2, ht))

def KU.word_subset_of_subseq(+S1: +List<+List<Nat>>, +S2: +List<+List<Nat>>,
    p: CoverList.Cover.Subseq(S1, S2)) ->
  {KU.word_subset(S1, S2) == True{} : Bool}:
  match S1 S2:
    case Nil{} _:
      {==}
    case Con{+h, +t} Nil{}:
      match p:
    case Con{+h, +t} Con{+y, +r}:
      match p:
        case Inl{q}:
          (+e, pt) = q
          +ehy : {Feedback.word_eq(h, y) == True{} : Bool} =
            Equal.trans(Bool, Feedback.word_eq(h, y), Feedback.word_eq(y, y), True{},
              Equal.cong(+List<Nat>, Bool, z => Feedback.word_eq(z, y), h, y, e),
              KU.word_eq_refl(y))
          Logic.Proof.and_intro(
            Bool.or(Feedback.word_eq(h, y), KU.mem_word(h, r)),
            KU.word_subset(t, y <> r),
            KU.or_l(Feedback.word_eq(h, y), KU.mem_word(h, r), ehy),
            KU.word_subset_cons_r(t, y, r, KU.word_subset_of_subseq(t, r, pt)))
        case Inr{q}:
          KU.word_subset_cons_r(h <> t, y, r, KU.word_subset_of_subseq(h <> t, r, q))

# Monotonicity under subsequence (`Cover.Subseq`, as used for tree classes).
def KU.classes_mono_subseq(+w: +List<Nat>,
    +S1: +List<+List<Nat>>, +S2: +List<+List<Nat>>,
    p: CoverList.Cover.Subseq(S1, S2)) ->
  {Nat.is_le(KU.classes(w, S1), KU.classes(w, S2)) == True{} : Bool}:
  KU.classes_mono_subset(w, S1, S2, KU.word_subset_of_subseq(S1, S2, p))

# --- Bridge to `LBS.Wid` and `Groups.groups_build` ---

def KU.child_fbs(+kids: +List<Tree.Child>) -> +List<+List<Feedback.Color>>:
  match kids:
    case Nil{}:
      Nil{}
    case Con{Tree.Child{+f, _}, +t}:
      f <> KU.child_fbs(t)

def KU.child_fbs_len(+kids: +List<Tree.Child>) ->
  {List.length(&2, +List<Feedback.Color>, KU.child_fbs(kids))
   == List.length(&2, Tree.Child, kids) : Nat}:
  match kids:
    case Nil{}:
      {==}
    case Con{Tree.Child{_, _}, +t}:
      Equal.cong(Nat, Nat, x => 1n+x,
        List.length(&2, +List<Feedback.Color>, KU.child_fbs(t)),
        List.length(&2, Tree.Child, t),
        KU.child_fbs_len(t))

def KU.fb_subset_dedup_r(+xs: +List<+List<Feedback.Color>>,
    +ys: +List<+List<Feedback.Color>>,
    +hsub: {KU.fb_subset(xs, ys) == True{} : Bool}) ->
  {KU.fb_subset(xs, KU.dedup_fb(ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hmh = Logic.Proof.and_true_l(KU.mem_fb(h, ys), KU.fb_subset(t, ys), hsub)
      +hmt = Logic.Proof.and_true_r(KU.mem_fb(h, ys), KU.fb_subset(t, ys), hsub)
      Logic.Proof.and_intro(
        KU.mem_fb(h, KU.dedup_fb(ys)),
        KU.fb_subset(t, KU.dedup_fb(ys)),
        KU.mem_dedup_of_mem(h, ys, hmh),
        KU.fb_subset_dedup_r(t, ys, hmt))

# Any child list with pairwise distinct feedbacks that are all realized by
# candidates in `S` has length at most `KU.classes(w, S)` (plugs into `LBS.Wid`).
def KU.kids_le_classes(+w: +List<Nat>, +S: +List<+List<Nat>>,
    +kids: +List<Tree.Child>,
    +hnd: {KU.fb_nodup(KU.child_fbs(kids)) == True{} : Bool},
    +hsub: {KU.fb_subset(KU.child_fbs(kids), KU.map_fb(w, S)) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, Tree.Child, kids), KU.classes(w, S)) == True{} : Bool}:
  +hsub_d : {KU.fb_subset(KU.child_fbs(kids), KU.dedup_fb(KU.map_fb(w, S)))
             == True{} : Bool} =
    KU.fb_subset_dedup_r(KU.child_fbs(kids), KU.map_fb(w, S), hsub)
  NatProof.Nat.is_le_eq_l(KU.classes(w, S),
    List.length(&2, +List<Feedback.Color>, KU.child_fbs(kids)),
    List.length(&2, Tree.Child, kids),
    KU.child_fbs_len(kids),
    KU.nodup_fb_len_le(KU.child_fbs(kids), KU.dedup_fb(KU.map_fb(w, S)),
      hnd, hsub_d))

# Group list feedbacks, and `Groups.groups_build(w, S, Nil{})` has length
# at most `KU.classes(w, S)`.
def KU.group_fbs(+gs: +List<Groups.Group>) -> +List<+List<Feedback.Color>>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Groups.Group{+f, _}, +t}:
      f <> KU.group_fbs(t)

def KU.group_fbs_len(+gs: +List<Groups.Group>) ->
  {List.length(&2, +List<Feedback.Color>, KU.group_fbs(gs))
   == List.length(&2, Groups.Group, gs) : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{Groups.Group{_, _}, +t}:
      Equal.cong(Nat, Nat, x => 1n+x,
        List.length(&2, +List<Feedback.Color>, KU.group_fbs(t)),
        List.length(&2, Groups.Group, t),
        KU.group_fbs_len(t))

def KU.not_fb_mem_false(+fb: +List<Feedback.Color>, +gs: +List<Groups.Group>,
    nf: GD.GD.NotFb(fb, gs)) ->
  {KU.mem_fb(fb, KU.group_fbs(gs)) == False{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{Groups.Group{+f, +ws}, +t}:
      (+hf, nt) = nf
      +ht : {KU.mem_fb(fb, KU.group_fbs(t)) == False{} : Bool} =
        KU.not_fb_mem_false(fb, t, nt)
      Equal.trans(Bool,
        Bool.or(Feedback.feedback_eq(fb, f), KU.mem_fb(fb, KU.group_fbs(t))),
        Bool.or(False{}, KU.mem_fb(fb, KU.group_fbs(t))),
        False{},
        Equal.cong(Bool, Bool, x => Bool.or(x, KU.mem_fb(fb, KU.group_fbs(t))),
          Feedback.feedback_eq(fb, f), False{}, hf),
        ht)

def KU.distinct_fb_nodup(+gs: +List<Groups.Group>, d: GD.GD.Distinct(gs)) ->
  {KU.fb_nodup(KU.group_fbs(gs)) == True{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{Groups.Group{+f, +ws}, +t}:
      (nf, dt) = d
      +hf : {KU.mem_fb(f, KU.group_fbs(t)) == False{} : Bool} =
        KU.not_fb_mem_false(f, t, nf)
      +hn : {Bool.not(KU.mem_fb(f, KU.group_fbs(t))) == True{} : Bool} =
        Equal.cong(Bool, Bool, x => Bool.not(x),
          KU.mem_fb(f, KU.group_fbs(t)), False{}, hf)
      Logic.Proof.and_intro(
        Bool.not(KU.mem_fb(f, KU.group_fbs(t))),
        KU.fb_nodup(KU.group_fbs(t)),
        hn, KU.distinct_fb_nodup(t, dt))

def KU.group_add_fbs_sub_go(+w: +List<Nat>, +fb: +List<Feedback.Color>,
    +f: +List<Feedback.Color>, +ws: +List<+List<Nat>>, +t: +List<Groups.Group>,
    +ys: +List<+List<Feedback.Color>>, b: Bool,
    +hf: {KU.mem_fb(f, ys) == True{} : Bool},
    +ht: {KU.fb_subset(KU.group_fbs(t), ys) == True{} : Bool},
    +hadd: {KU.fb_subset(KU.group_fbs(Groups.group_add(w, fb, t)), ys) == True{} : Bool}) ->
  {KU.fb_subset(KU.group_fbs(
     Feedback.Bool.case(+List<Groups.Group>, b,
       Groups.Group{f, List.append(&2, +List<Nat>, ws, [w])} <> t,
       Groups.Group{f, ws} <> Groups.group_add(w, fb, t))), ys) == True{} : Bool}:
  match b:
    case True{}:
      Logic.Proof.and_intro(KU.mem_fb(f, ys), KU.fb_subset(KU.group_fbs(t), ys), hf, ht)
    case False{}:
      Logic.Proof.and_intro(KU.mem_fb(f, ys),
        KU.fb_subset(KU.group_fbs(Groups.group_add(w, fb, t)), ys), hf, hadd)

def KU.group_add_fbs_sub(+w: +List<Nat>, +fb: +List<Feedback.Color>,
    +gs: +List<Groups.Group>, +ys: +List<+List<Feedback.Color>>,
    +hfb: {KU.mem_fb(fb, ys) == True{} : Bool},
    +hgs: {KU.fb_subset(KU.group_fbs(gs), ys) == True{} : Bool}) ->
  {KU.fb_subset(KU.group_fbs(Groups.group_add(w, fb, gs)), ys) == True{} : Bool}:
  match gs:
    case Nil{}:
      Logic.Proof.and_intro(KU.mem_fb(fb, ys), True{}, hfb, {==})
    case Con{Groups.Group{+f, +ws}, +t}:
      +hf = Logic.Proof.and_true_l(KU.mem_fb(f, ys), KU.fb_subset(KU.group_fbs(t), ys), hgs)
      +ht = Logic.Proof.and_true_r(KU.mem_fb(f, ys), KU.fb_subset(KU.group_fbs(t), ys), hgs)
      KU.group_add_fbs_sub_go(w, fb, f, ws, t, ys, Feedback.feedback_eq(fb, f),
        hf, ht, KU.group_add_fbs_sub(w, fb, t, ys, hfb, ht))

def KU.groups_build_fbs_sub_go(+g: +List<Nat>, +w: +List<Nat>,
    +rest: +List<+List<Nat>>, +acc: +List<Groups.Group>,
    +ys: +List<+List<Feedback.Color>>, b: Bool,
    +h1: {KU.fb_subset(KU.group_fbs(Groups.groups_build(g, rest, acc)), ys) == True{} : Bool},
    +h2: {KU.fb_subset(KU.group_fbs(Groups.groups_build(g, rest,
            Groups.group_add(w, Feedback.feedback(g, w), acc))), ys) == True{} : Bool}) ->
  {KU.fb_subset(KU.group_fbs(
     Feedback.Bool.case(+List<Groups.Group>, b,
       Groups.groups_build(g, rest, acc),
       Groups.groups_build(g, rest, Groups.group_add(w, Feedback.feedback(g, w), acc)))), ys)
   == True{} : Bool}:
  match b:
    case True{}:
      h1
    case False{}:
      h2

def KU.groups_build_fbs_sub(+g: +List<Nat>, +S: +List<+List<Nat>>,
    +acc: +List<Groups.Group>, +ys: +List<+List<Feedback.Color>>,
    +hS: {KU.fb_subset(KU.map_fb(g, S), ys) == True{} : Bool},
    +hacc: {KU.fb_subset(KU.group_fbs(acc), ys) == True{} : Bool}) ->
  {KU.fb_subset(KU.group_fbs(Groups.groups_build(g, S, acc)), ys) == True{} : Bool}:
  match S:
    case Nil{}:
      hacc
    case Con{+w, +rest}:
      +hw = Logic.Proof.and_true_l(
              KU.mem_fb(Feedback.feedback(g, w), ys),
              KU.fb_subset(KU.map_fb(g, rest), ys), hS)
      +hrest = Logic.Proof.and_true_r(
                 KU.mem_fb(Feedback.feedback(g, w), ys),
                 KU.fb_subset(KU.map_fb(g, rest), ys), hS)
      +h1 = KU.groups_build_fbs_sub(g, rest, acc, ys, hrest, hacc)
      +h2 = KU.groups_build_fbs_sub(g, rest,
              Groups.group_add(w, Feedback.feedback(g, w), acc), ys, hrest,
              KU.group_add_fbs_sub(w, Feedback.feedback(g, w), acc, ys, hw, hacc))
      KU.groups_build_fbs_sub_go(g, w, rest, acc, ys, Feedback.word_eq(g, w), h1, h2)

def KU.fb_subset_refl_go(+xs: +List<+List<Feedback.Color>>,
    +ys: +List<+List<Feedback.Color>>,
    +h: {KU.fb_subset(xs, ys) == True{} : Bool},
    +a: +List<Feedback.Color>) ->
  {KU.fb_subset(xs, a <> ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +hx = Logic.Proof.and_true_l(KU.mem_fb(x, ys), KU.fb_subset(t, ys), h)
      +ht = Logic.Proof.and_true_r(KU.mem_fb(x, ys), KU.fb_subset(t, ys), h)
      Logic.Proof.and_intro(
        Bool.or(Feedback.feedback_eq(x, a), KU.mem_fb(x, ys)),
        KU.fb_subset(t, a <> ys),
        KU.or_r(Feedback.feedback_eq(x, a), KU.mem_fb(x, ys), hx),
        KU.fb_subset_refl_go(t, ys, ht, a))

def KU.fb_subset_refl(+xs: +List<+List<Feedback.Color>>) ->
  {KU.fb_subset(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Logic.Proof.and_intro(
        Bool.or(Feedback.feedback_eq(h, h), KU.mem_fb(h, t)),
        KU.fb_subset(t, h <> t),
        KU.or_l(Feedback.feedback_eq(h, h), KU.mem_fb(h, t), KU.feedback_eq_refl(h)),
        KU.fb_subset_refl_go(t, t, KU.fb_subset_refl(t), h))

def KU.groups_le_classes(+g: +List<Nat>, +S: +List<+List<Nat>>) ->
  {Nat.is_le(List.length(&2, Groups.Group, Groups.groups_build(g, S, Nil{})),
             KU.classes(g, S)) == True{} : Bool}:
  +gs = Groups.groups_build(g, S, Nil{})
  +hnd : {KU.fb_nodup(KU.group_fbs(gs)) == True{} : Bool} =
    KU.distinct_fb_nodup(gs, GD.GD.groups_build_distinct(g, S, Nil{}, Unit{}))
  +hsub : {KU.fb_subset(KU.group_fbs(gs), KU.map_fb(g, S)) == True{} : Bool} =
    KU.groups_build_fbs_sub(g, S, Nil{}, KU.map_fb(g, S),
      KU.fb_subset_refl(KU.map_fb(g, S)), {==})
  +hsub_d : {KU.fb_subset(KU.group_fbs(gs), KU.dedup_fb(KU.map_fb(g, S))) == True{} : Bool} =
    KU.fb_subset_dedup_r(KU.group_fbs(gs), KU.map_fb(g, S), hsub)
  NatProof.Nat.is_le_eq_l(KU.classes(g, S),
    List.length(&2, +List<Feedback.Color>, KU.group_fbs(gs)),
    List.length(&2, Groups.Group, gs),
    KU.group_fbs_len(gs),
    KU.nodup_fb_len_le(KU.group_fbs(gs), KU.dedup_fb(KU.map_fb(g, S)),
      hnd, hsub_d))


# ---------------------------------------------------------------------------
# Section 2a: Exact per-position characterization of `Feedback.feedback`,
# pure reference profile predicates, and per-class color facts
# ---------------------------------------------------------------------------

def KU.b2n(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

# `i`-th element of a Nat list (0 if out of range).
def KU.nth(+i: Nat, +xs: +List<Nat>) -> Nat:
  match i xs:
    case 0n Con{h, _}:
      h
    case 1n+p Con{_, t}:
      KU.nth(p, t)
    case _ _:
      0n

# `i`-th color of a feedback list (Gray if out of range).
def KU.nth_col(+i: Nat, +xs: +List<Feedback.Color>) -> Feedback.Color:
  match i xs:
    case 0n Con{h, _}:
      h
    case 1n+p Con{_, t}:
      KU.nth_col(p, t)
    case _ _:
      Feedback.Gray{}

# Count of letter `x` in word `xs`.
def KU.cnt(+x: Nat, +xs: +List<Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      Nat.add(KU.b2n(Nat.is_eq(x, h)), KU.cnt(x, t))

# Count of green positions carrying letter `x`.
def KU.gc(+x: Nat, +gs: +List<Nat>, +ss: +List<Nat>) -> Nat:
  match gs ss:
    case Con{+g, gt} Con{+s, st}:
      Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(x, g))),
              KU.gc(x, gt, st))
    case _ _:
      0n

# Count of letter `x` in `ss` truncated to length of `gs`.
def KU.c_pair(+x: Nat, +gs: +List<Nat>, +ss: +List<Nat>) -> Nat:
  match gs ss:
    case Con{_, gt} Con{+s, st}:
      Nat.add(KU.b2n(Nat.is_eq(x, s)), KU.c_pair(x, gt, st))
    case _ _:
      0n

# Count of positions `< i` where `gs[j] == x` and `gs[j] != ss[j]`.
def KU.prev_ng(+x: Nat, +i: Nat, +gs: +List<Nat>, +ss: +List<Nat>) -> Nat:
  match i gs ss:
    case 0n _ _:
      0n
    case 1n+p Con{+g, gt} Con{+s, st}:
      Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, x))),
              KU.prev_ng(x, p, gt, st))
    case _ _ _:
      0n

def KU.nat_eq_sym(+a: Nat, +b: Nat) ->
  {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      KU.nat_eq_sym(ap, bp)

def KU.nat_sub_zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      {==}

def KU.nat_sub_zero_l(b: Nat) -> {Nat.sub(0n, b) == 0n : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+bp:
      {==}

def KU.nat_sub_add_r(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.sub(Nat.sub(a, b), c) == Nat.sub(a, Nat.add(b, c)) : Nat}:
  match a b:
    case 0n _:
      Equal.trans(Nat, Nat.sub(Nat.sub(0n, b), c), Nat.sub(0n, c),
        Nat.sub(0n, Nat.add(b, c)),
        Equal.cong(Nat, Nat, z => Nat.sub(z, c), Nat.sub(0n, b), 0n,
          KU.nat_sub_zero_l(b)),
        Equal.trans(Nat, Nat.sub(0n, c), 0n, Nat.sub(0n, Nat.add(b, c)),
          KU.nat_sub_zero_l(c),
          Equal.sym(Nat, Nat.sub(0n, Nat.add(b, c)), 0n,
            KU.nat_sub_zero_l(Nat.add(b, c)))))
    case 1n++ap 0n:
      {==}
    case 1n++ap 1n++bp:
      KU.nat_sub_add_r(ap, bp, c)

def KU.nat_sub_b2n_add(b: Bool, +k: Nat) ->
  {Nat.sub(Nat.add(KU.b2n(b), k), KU.b2n(b)) == k : Nat}:
  match b:
    case True{}:
      KU.nat_sub_zero(k)
    case False{}:
      KU.nat_sub_zero(k)

# --- Non-green count identity: `gc(x, gs, ss) + cnt(x, non_green(gs, ss)) == c_pair(x, gs, ss)` ---

def KU.ng1_add_case(+x: Nat, +g: Nat, +s: Nat, eq: Bool,
    +heq: {eq == Nat.is_eq(g, s) : Bool}) ->
  {Nat.add(KU.b2n(Bool.and(eq, Nat.is_eq(x, g))),
           Feedback.Bool.case(Nat, eq, 0n, KU.b2n(Nat.is_eq(x, s))))
   == KU.b2n(Nat.is_eq(x, s)) : Nat}:
  match eq:
    case True{}:
      +egs : {g == s : Nat} =
        NatProof.NatPrf.is_eq_true(g, s, Equal.sym(Bool, True{}, Nat.is_eq(g, s), heq))
      Equal.trans(Nat,
        Nat.add(KU.b2n(Nat.is_eq(x, g)), 0n),
        KU.b2n(Nat.is_eq(x, g)),
        KU.b2n(Nat.is_eq(x, s)),
        NatProof.NatPrf.add_zero(KU.b2n(Nat.is_eq(x, g))),
        Equal.cong(Nat, Nat, z => KU.b2n(Nat.is_eq(x, z)), g, s, egs))
    case False{}:
      {==}

def KU.cnt_ng_cons(+x: Nat, +s: Nat, +rest: +List<Nat>, eq: Bool) ->
  {KU.cnt(x, Feedback.Bool.case(+List<Nat>, eq, rest, s <> rest))
   == Nat.add(Feedback.Bool.case(Nat, eq, 0n, KU.b2n(Nat.is_eq(x, s))),
              KU.cnt(x, rest)) : Nat}:
  match eq:
    case True{}:
      {==}
    case False{}:
      {==}

def KU.cnt_non_green_add(+x: Nat, +gs: +List<Nat>, +ss: +List<Nat>) ->
  {Nat.add(KU.gc(x, gs, ss), KU.cnt(x, Feedback.non_green(gs, ss)))
   == KU.c_pair(x, gs, ss) : Nat}:
  match gs ss:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+g, +gt} Con{+s, +st}:
      +a = KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(x, g)))
      +b = KU.gc(x, gt, st)
      +c = Feedback.Bool.case(Nat, Nat.is_eq(g, s), 0n, KU.b2n(Nat.is_eq(x, s)))
      +d = KU.cnt(x, Feedback.non_green(gt, st))
      +ec : {KU.cnt(x, Feedback.non_green(g <> gt, s <> st)) == Nat.add(c, d) : Nat} =
        KU.cnt_ng_cons(x, s, Feedback.non_green(gt, st), Nat.is_eq(g, s))
      +eh : {Nat.add(a, c) == KU.b2n(Nat.is_eq(x, s)) : Nat} =
        KU.ng1_add_case(x, g, s, Nat.is_eq(g, s), {==})
      +et : {Nat.add(b, d) == KU.c_pair(x, gt, st) : Nat} =
        KU.cnt_non_green_add(x, gt, st)
      Equal.trans(Nat,
        Nat.add(Nat.add(a, b), KU.cnt(x, Feedback.non_green(g <> gt, s <> st))),
        Nat.add(Nat.add(a, b), Nat.add(c, d)),
        Nat.add(KU.b2n(Nat.is_eq(x, s)), KU.c_pair(x, gt, st)),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(a, b), z),
          KU.cnt(x, Feedback.non_green(g <> gt, s <> st)), Nat.add(c, d), ec),
        Equal.trans(Nat,
          Nat.add(Nat.add(a, b), Nat.add(c, d)),
          Nat.add(Nat.add(a, c), Nat.add(b, d)),
          Nat.add(KU.b2n(Nat.is_eq(x, s)), KU.c_pair(x, gt, st)),
          NatProof.NatPrf.add4(a, b, c, d),
          Equal.trans(Nat,
            Nat.add(Nat.add(a, c), Nat.add(b, d)),
            Nat.add(KU.b2n(Nat.is_eq(x, s)), Nat.add(b, d)),
            Nat.add(KU.b2n(Nat.is_eq(x, s)), KU.c_pair(x, gt, st)),
            Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(b, d)),
              Nat.add(a, c), KU.b2n(Nat.is_eq(x, s)), eh),
            Equal.cong(Nat, Nat, z => Nat.add(KU.b2n(Nat.is_eq(x, s)), z),
              Nat.add(b, d), KU.c_pair(x, gt, st), et))))

# For equal-length words, `c_pair(x, gs, ss) == cnt(x, ss)`.
def KU.c_pair_eq_cnt(+x: Nat, +gs: +List<Nat>, +ss: +List<Nat>,
    +hl: {List.length(&2, Nat, gs) == List.length(&2, Nat, ss) : Nat}) ->
  {KU.c_pair(x, gs, ss) == KU.cnt(x, ss) : Nat}:
  match gs ss:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+s, +st}:
      Empty.absurd({0n == KU.cnt(x, s <> st) : Nat},
        NatProof.NatPrf.zero_ne_succ(List.length(&2, Nat, st), hl))
    case Con{+g, +gt} Nil{}:
      Empty.absurd({0n == 0n : Nat},
        NatProof.NatPrf.zero_ne_succ(List.length(&2, Nat, gt),
          Equal.sym(Nat, List.length(&2, Nat, g <> gt), 0n, hl)))
    case Con{+g, +gt} Con{+s, +st}:
      +hlt : {List.length(&2, Nat, gt) == List.length(&2, Nat, st) : Nat} =
        Equal.cong(Nat, Nat, NatProof.NatPrf.pred,
          List.length(&2, Nat, g <> gt), List.length(&2, Nat, s <> st), hl)
      Equal.cong(Nat, Nat, z => Nat.add(KU.b2n(Nat.is_eq(x, s)), z),
        KU.c_pair(x, gt, st), KU.cnt(x, st), KU.c_pair_eq_cnt(x, gt, st, hlt))

# --- Pool consumption specification ---

def KU.consume_color_spec(+x: Nat, +pool: +List<Nat>, same: Bool,
    +es: {same == Feedback.next_letter_same(x, pool) : Bool}) ->
  {Feedback.consume_color(x, pool, same)
   == Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, KU.cnt(x, pool)),
        Feedback.Yellow{}, Feedback.Gray{}) : Feedback.Color}:
  match pool:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match same:
        case True{}:
          +eh : {Nat.is_eq(x, h) == True{} : Bool} =
            Equal.sym(Bool, True{}, Nat.is_eq(x, h), es)
          +ec : {KU.cnt(x, h <> t) == 1n+KU.cnt(x, t) : Nat} =
            Equal.cong(Bool, Nat, b => Nat.add(KU.b2n(b), KU.cnt(x, t)),
              Nat.is_eq(x, h), True{}, eh)
          Equal.cong(Nat, Feedback.Color,
            n => Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, n),
                   Feedback.Yellow{}, Feedback.Gray{}),
            1n+KU.cnt(x, t), KU.cnt(x, h <> t),
            Equal.sym(Nat, KU.cnt(x, h <> t), 1n+KU.cnt(x, t), ec))
        case False{}:
          +eh : {Nat.is_eq(x, h) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_eq(x, h), es)
          +ec : {KU.cnt(x, h <> t) == KU.cnt(x, t) : Nat} =
            Equal.cong(Bool, Nat, b => Nat.add(KU.b2n(b), KU.cnt(x, t)),
              Nat.is_eq(x, h), False{}, eh)
          Equal.trans(Feedback.Color,
            Feedback.consume_color(x, t, Feedback.next_letter_same(x, t)),
            Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, KU.cnt(x, t)),
              Feedback.Yellow{}, Feedback.Gray{}),
            Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, KU.cnt(x, h <> t)),
              Feedback.Yellow{}, Feedback.Gray{}),
            KU.consume_color_spec(x, t, Feedback.next_letter_same(x, t), {==}),
            Equal.cong(Nat, Feedback.Color,
              n => Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, n),
                     Feedback.Yellow{}, Feedback.Gray{}),
              KU.cnt(x, t), KU.cnt(x, h <> t),
              Equal.sym(Nat, KU.cnt(x, h <> t), KU.cnt(x, t), ec)))

def KU.cnt_cp_false(+x: Nat, +y: Nat, +h: Nat, +ct: Nat, +cp: Nat, eqyx: Bool,
    +hxh: {Nat.is_eq(x, h) == False{} : Bool},
    +hyx: {eqyx == Nat.is_eq(y, x) : Bool},
    +ih: {cp == Nat.sub(ct, KU.b2n(eqyx)) : Nat}) ->
  {Nat.add(KU.b2n(Nat.is_eq(y, h)), cp)
   == Nat.sub(Nat.add(KU.b2n(Nat.is_eq(y, h)), ct), KU.b2n(eqyx)) : Nat}:
  match eqyx:
    case True{}:
      +eyx : {y == x : Nat} =
        NatProof.NatPrf.is_eq_true(y, x, Equal.sym(Bool, True{}, Nat.is_eq(y, x), hyx))
      +eyh : {Nat.is_eq(y, h) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(y, h), Nat.is_eq(x, h), False{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, h), y, x, eyx), hxh)
      Equal.trans(Nat,
        Nat.add(KU.b2n(Nat.is_eq(y, h)), cp),
        cp,
        Nat.sub(Nat.add(KU.b2n(Nat.is_eq(y, h)), ct), 1n),
        Equal.cong(Bool, Nat, b => Nat.add(KU.b2n(b), cp),
          Nat.is_eq(y, h), False{}, eyh),
        Equal.trans(Nat, cp, Nat.sub(ct, 1n),
          Nat.sub(Nat.add(KU.b2n(Nat.is_eq(y, h)), ct), 1n),
          ih,
          Equal.cong(Bool, Nat, b => Nat.sub(Nat.add(KU.b2n(b), ct), 1n),
            False{}, Nat.is_eq(y, h),
            Equal.sym(Bool, Nat.is_eq(y, h), False{}, eyh))))
    case False{}:
      +ecp : {cp == ct : Nat} =
        Equal.trans(Nat, cp, Nat.sub(ct, 0n), ct, ih, KU.nat_sub_zero(ct))
      Equal.trans(Nat,
        Nat.add(KU.b2n(Nat.is_eq(y, h)), cp),
        Nat.add(KU.b2n(Nat.is_eq(y, h)), ct),
        Nat.sub(Nat.add(KU.b2n(Nat.is_eq(y, h)), ct), 0n),
        Equal.cong(Nat, Nat, z => Nat.add(KU.b2n(Nat.is_eq(y, h)), z),
          cp, ct, ecp),
        Equal.sym(Nat, Nat.sub(Nat.add(KU.b2n(Nat.is_eq(y, h)), ct), 0n),
          Nat.add(KU.b2n(Nat.is_eq(y, h)), ct),
          KU.nat_sub_zero(Nat.add(KU.b2n(Nat.is_eq(y, h)), ct))))

def KU.cnt_consume_pool(+x: Nat, +y: Nat, +pool: +List<Nat>, same: Bool,
    +es: {same == Feedback.next_letter_same(x, pool) : Bool}) ->
  {KU.cnt(y, Feedback.consume_pool(x, pool, same))
   == Nat.sub(KU.cnt(y, pool), KU.b2n(Nat.is_eq(y, x))) : Nat}:
  match pool:
    case Nil{}:
      Equal.sym(Nat, Nat.sub(0n, KU.b2n(Nat.is_eq(y, x))), 0n,
        KU.nat_sub_zero_l(KU.b2n(Nat.is_eq(y, x))))
    case Con{+h, +t}:
      match same:
        case True{}:
          +exh : {x == h : Nat} =
            NatProof.NatPrf.is_eq_true(x, h, Equal.sym(Bool, True{}, Nat.is_eq(x, h), es))
          Equal.trans(Nat,
            KU.cnt(y, t),
            Nat.sub(Nat.add(KU.b2n(Nat.is_eq(y, x)), KU.cnt(y, t)),
                    KU.b2n(Nat.is_eq(y, x))),
            Nat.sub(Nat.add(KU.b2n(Nat.is_eq(y, h)), KU.cnt(y, t)),
                    KU.b2n(Nat.is_eq(y, x))),
            Equal.sym(Nat,
              Nat.sub(Nat.add(KU.b2n(Nat.is_eq(y, x)), KU.cnt(y, t)),
                      KU.b2n(Nat.is_eq(y, x))),
              KU.cnt(y, t),
              KU.nat_sub_b2n_add(Nat.is_eq(y, x), KU.cnt(y, t))),
            Equal.cong(Nat, Nat,
              z => Nat.sub(Nat.add(KU.b2n(Nat.is_eq(y, z)), KU.cnt(y, t)),
                           KU.b2n(Nat.is_eq(y, x))),
              x, h, exh))
        case False{}:
          +hxh : {Nat.is_eq(x, h) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_eq(x, h), es)
          KU.cnt_cp_false(x, y, h, KU.cnt(y, t),
            KU.cnt(y, Feedback.consume_pool(x, t, Feedback.next_letter_same(x, t))),
            Nat.is_eq(y, x), hxh, {==},
            KU.cnt_consume_pool(x, y, t, Feedback.next_letter_same(x, t), {==}))

# Exact formula for the `i`-th color of `Feedback.feedback.go(gs, ss, pool, same)`!
def KU.col_formula(+g: Nat, +s: Nat, +rem: Nat) -> Feedback.Color:
  Feedback.Bool.case(Feedback.Color, Nat.is_eq(g, s),
    Feedback.Green{},
    Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, rem),
      Feedback.Yellow{}, Feedback.Gray{}))

def KU.nat_lt_zero_false(n: Nat) -> {Nat.is_lt(n, 0n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def KU.nth_fb_go(+i: Nat, +gs: +List<Nat>, +ss: +List<Nat>,
    +pool: +List<Nat>, same: Bool,
    +es: {same == Feedback.next_same(gs, ss) : Bool},
    +hg: {Nat.is_lt(i, List.length(&2, Nat, gs)) == True{} : Bool},
    +hs: {Nat.is_lt(i, List.length(&2, Nat, ss)) == True{} : Bool}) ->
  {KU.nth_col(i, Feedback.feedback.go(gs, ss, pool, same))
   == KU.col_formula(KU.nth(i, gs), KU.nth(i, ss),
        Nat.sub(KU.cnt(KU.nth(i, gs), pool),
                KU.prev_ng(KU.nth(i, gs), i, gs, ss))) : Feedback.Color}:
  match i gs ss:
    case 0n Con{+g, +gt} Con{+s, +st}:
      match same:
        case True{}:
          +eqt : {Nat.is_eq(g, s) == True{} : Bool} =
            Equal.sym(Bool, True{}, Nat.is_eq(g, s), es)
          Equal.cong(Bool, Feedback.Color,
            b => Feedback.Bool.case(Feedback.Color, b, Feedback.Green{},
                   Feedback.Bool.case(Feedback.Color,
                     Nat.is_lt(0n, Nat.sub(KU.cnt(g, pool), 0n)),
                     Feedback.Yellow{}, Feedback.Gray{})),
            True{}, Nat.is_eq(g, s),
            Equal.sym(Bool, Nat.is_eq(g, s), True{}, eqt))
        case False{}:
          +eqf : {Nat.is_eq(g, s) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_eq(g, s), es)
          +ec : {Feedback.consume_color(g, pool, Feedback.next_letter_same(g, pool))
                 == Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, KU.cnt(g, pool)),
                      Feedback.Yellow{}, Feedback.Gray{}) : Feedback.Color} =
            KU.consume_color_spec(g, pool, Feedback.next_letter_same(g, pool), {==})
          +ec2 : {Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, KU.cnt(g, pool)),
                    Feedback.Yellow{}, Feedback.Gray{})
                  == Feedback.Bool.case(Feedback.Color,
                       Nat.is_lt(0n, Nat.sub(KU.cnt(g, pool), 0n)),
                       Feedback.Yellow{}, Feedback.Gray{}) : Feedback.Color} =
            Equal.cong(Nat, Feedback.Color,
              n => Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, n),
                     Feedback.Yellow{}, Feedback.Gray{}),
              KU.cnt(g, pool), Nat.sub(KU.cnt(g, pool), 0n),
              Equal.sym(Nat, Nat.sub(KU.cnt(g, pool), 0n), KU.cnt(g, pool),
                KU.nat_sub_zero(KU.cnt(g, pool))))
          Equal.trans(Feedback.Color,
            Feedback.consume_color(g, pool, Feedback.next_letter_same(g, pool)),
            Feedback.Bool.case(Feedback.Color,
              Nat.is_lt(0n, Nat.sub(KU.cnt(g, pool), 0n)),
              Feedback.Yellow{}, Feedback.Gray{}),
            KU.col_formula(g, s, Nat.sub(KU.cnt(g, pool), 0n)),
            Equal.trans(Feedback.Color,
              Feedback.consume_color(g, pool, Feedback.next_letter_same(g, pool)),
              Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, KU.cnt(g, pool)),
                Feedback.Yellow{}, Feedback.Gray{}),
              Feedback.Bool.case(Feedback.Color,
                Nat.is_lt(0n, Nat.sub(KU.cnt(g, pool), 0n)),
                Feedback.Yellow{}, Feedback.Gray{}), ec, ec2),
            Equal.cong(Bool, Feedback.Color,
              b => Feedback.Bool.case(Feedback.Color, b, Feedback.Green{},
                     Feedback.Bool.case(Feedback.Color,
                       Nat.is_lt(0n, Nat.sub(KU.cnt(g, pool), 0n)),
                       Feedback.Yellow{}, Feedback.Gray{})),
              False{}, Nat.is_eq(g, s),
              Equal.sym(Bool, Nat.is_eq(g, s), False{}, eqf)))
    case 1n+p Con{+g, +gt} Con{+s, +st}:
      match same:
        case True{}:
          +eqt : {Nat.is_eq(g, s) == True{} : Bool} =
            Equal.sym(Bool, True{}, Nat.is_eq(g, s), es)
          +gi = KU.nth(p, gt)
          +si = KU.nth(p, st)
          +ih : {KU.nth_col(p, Feedback.feedback.go(gt, st, pool, Feedback.next_same(gt, st)))
                 == KU.col_formula(gi, si,
                      Nat.sub(KU.cnt(gi, pool), KU.prev_ng(gi, p, gt, st))) : Feedback.Color} =
            KU.nth_fb_go(p, gt, st, pool, Feedback.next_same(gt, st), {==}, hg, hs)
          +ep : {KU.prev_ng(gi, 1n+p, g <> gt, s <> st) == KU.prev_ng(gi, p, gt, st) : Nat} =
            Equal.cong(Bool, Nat,
              b => Nat.add(KU.b2n(Bool.and(Bool.not(b), Nat.is_eq(g, gi))),
                           KU.prev_ng(gi, p, gt, st)),
              Nat.is_eq(g, s), True{}, eqt)
          Equal.trans(Feedback.Color,
            KU.nth_col(p, Feedback.feedback.go(gt, st, pool, Feedback.next_same(gt, st))),
            KU.col_formula(gi, si, Nat.sub(KU.cnt(gi, pool), KU.prev_ng(gi, p, gt, st))),
            KU.col_formula(gi, si,
              Nat.sub(KU.cnt(gi, pool), KU.prev_ng(gi, 1n+p, g <> gt, s <> st))),
            ih,
            Equal.cong(Nat, Feedback.Color,
              z => KU.col_formula(gi, si, Nat.sub(KU.cnt(gi, pool), z)),
              KU.prev_ng(gi, p, gt, st), KU.prev_ng(gi, 1n+p, g <> gt, s <> st),
              Equal.sym(Nat, KU.prev_ng(gi, 1n+p, g <> gt, s <> st),
                KU.prev_ng(gi, p, gt, st), ep)))
        case False{}:
          +eqf : {Nat.is_eq(g, s) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_eq(g, s), es)
          +gi = KU.nth(p, gt)
          +si = KU.nth(p, st)
          +pool2 = Feedback.consume_pool(g, pool, Feedback.next_letter_same(g, pool))
          +ih : {KU.nth_col(p, Feedback.feedback.go(gt, st, pool2, Feedback.next_same(gt, st)))
                 == KU.col_formula(gi, si,
                      Nat.sub(KU.cnt(gi, pool2), KU.prev_ng(gi, p, gt, st))) : Feedback.Color} =
            KU.nth_fb_go(p, gt, st, pool2, Feedback.next_same(gt, st), {==}, hg, hs)
          +ecp : {KU.cnt(gi, pool2)
                  == Nat.sub(KU.cnt(gi, pool), KU.b2n(Nat.is_eq(g, gi))) : Nat} =
            Equal.trans(Nat,
              KU.cnt(gi, pool2),
              Nat.sub(KU.cnt(gi, pool), KU.b2n(Nat.is_eq(gi, g))),
              Nat.sub(KU.cnt(gi, pool), KU.b2n(Nat.is_eq(g, gi))),
              KU.cnt_consume_pool(g, gi, pool, Feedback.next_letter_same(g, pool), {==}),
              Equal.cong(Bool, Nat, b => Nat.sub(KU.cnt(gi, pool), KU.b2n(b)),
                Nat.is_eq(gi, g), Nat.is_eq(g, gi), KU.nat_eq_sym(gi, g)))
          +ep : {KU.prev_ng(gi, 1n+p, g <> gt, s <> st)
                 == Nat.add(KU.b2n(Nat.is_eq(g, gi)), KU.prev_ng(gi, p, gt, st)) : Nat} =
            Equal.cong(Bool, Nat,
              b => Nat.add(KU.b2n(Bool.and(Bool.not(b), Nat.is_eq(g, gi))),
                           KU.prev_ng(gi, p, gt, st)),
              Nat.is_eq(g, s), False{}, eqf)
          +esub : {Nat.sub(KU.cnt(gi, pool2), KU.prev_ng(gi, p, gt, st))
                   == Nat.sub(KU.cnt(gi, pool), KU.prev_ng(gi, 1n+p, g <> gt, s <> st)) : Nat} =
            Equal.trans(Nat,
              Nat.sub(KU.cnt(gi, pool2), KU.prev_ng(gi, p, gt, st)),
              Nat.sub(Nat.sub(KU.cnt(gi, pool), KU.b2n(Nat.is_eq(g, gi))),
                      KU.prev_ng(gi, p, gt, st)),
              Nat.sub(KU.cnt(gi, pool), KU.prev_ng(gi, 1n+p, g <> gt, s <> st)),
              Equal.cong(Nat, Nat, z => Nat.sub(z, KU.prev_ng(gi, p, gt, st)),
                KU.cnt(gi, pool2),
                Nat.sub(KU.cnt(gi, pool), KU.b2n(Nat.is_eq(g, gi))), ecp),
              Equal.trans(Nat,
                Nat.sub(Nat.sub(KU.cnt(gi, pool), KU.b2n(Nat.is_eq(g, gi))),
                        KU.prev_ng(gi, p, gt, st)),
                Nat.sub(KU.cnt(gi, pool),
                        Nat.add(KU.b2n(Nat.is_eq(g, gi)), KU.prev_ng(gi, p, gt, st))),
                Nat.sub(KU.cnt(gi, pool), KU.prev_ng(gi, 1n+p, g <> gt, s <> st)),
                KU.nat_sub_add_r(KU.cnt(gi, pool), KU.b2n(Nat.is_eq(g, gi)),
                  KU.prev_ng(gi, p, gt, st)),
                Equal.cong(Nat, Nat, z => Nat.sub(KU.cnt(gi, pool), z),
                  Nat.add(KU.b2n(Nat.is_eq(g, gi)), KU.prev_ng(gi, p, gt, st)),
                  KU.prev_ng(gi, 1n+p, g <> gt, s <> st),
                  Equal.sym(Nat, KU.prev_ng(gi, 1n+p, g <> gt, s <> st),
                    Nat.add(KU.b2n(Nat.is_eq(g, gi)), KU.prev_ng(gi, p, gt, st)), ep))))
          Equal.trans(Feedback.Color,
            KU.nth_col(p, Feedback.feedback.go(gt, st, pool2, Feedback.next_same(gt, st))),
            KU.col_formula(gi, si, Nat.sub(KU.cnt(gi, pool2), KU.prev_ng(gi, p, gt, st))),
            KU.col_formula(gi, si,
              Nat.sub(KU.cnt(gi, pool), KU.prev_ng(gi, 1n+p, g <> gt, s <> st))),
            ih,
            Equal.cong(Nat, Feedback.Color, z => KU.col_formula(gi, si, z),
              Nat.sub(KU.cnt(gi, pool2), KU.prev_ng(gi, p, gt, st)),
              Nat.sub(KU.cnt(gi, pool), KU.prev_ng(gi, 1n+p, g <> gt, s <> st)), esub))
    case _ Nil{} _:
      Empty.absurd(
        {KU.nth_col(i, Feedback.feedback.go(Nil{}, ss, pool, same))
         == KU.col_formula(KU.nth(i, Nil{}), KU.nth(i, ss),
              Nat.sub(KU.cnt(KU.nth(i, Nil{}), pool),
                      KU.prev_ng(KU.nth(i, Nil{}), i, Nil{}, ss))) : Feedback.Color},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{},
            Equal.sym(Bool, Nat.is_lt(i, 0n), False{},
              KU.nat_lt_zero_false(i)), hg)))
    case _ Con{_, _} Nil{}:
      Empty.absurd(
        {KU.nth_col(i, Feedback.feedback.go(gs, Nil{}, pool, same))
         == KU.col_formula(KU.nth(i, gs), KU.nth(i, Nil{}),
              Nat.sub(KU.cnt(KU.nth(i, gs), pool),
                      KU.prev_ng(KU.nth(i, gs), i, gs, Nil{}))) : Feedback.Color},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{},
            Equal.sym(Bool, Nat.is_lt(i, 0n), False{},
              KU.nat_lt_zero_false(i)), hs)))

def KU.nth_feedback(+i: Nat, +w: +List<Nat>, +s: +List<Nat>,
    +hw: {Nat.is_lt(i, List.length(&2, Nat, w)) == True{} : Bool},
    +hs: {Nat.is_lt(i, List.length(&2, Nat, s)) == True{} : Bool}) ->
  {KU.nth_col(i, Feedback.feedback(w, s))
   == KU.col_formula(KU.nth(i, w), KU.nth(i, s),
        Nat.sub(KU.cnt(KU.nth(i, w), Feedback.non_green(w, s)),
                KU.prev_ng(KU.nth(i, w), i, w, s))) : Feedback.Color}:
  KU.nth_fb_go(i, w, s, Feedback.non_green(w, s), Feedback.next_same(w, s),
    {==}, hw, hs)

# --- Pure reference profile predicates on a candidate list `S` ---

def KU.has_at(+i: Nat, +l: Nat, +S: +List<+List<Nat>>) -> Bool:
  match S:
    case Nil{}:
      False{}
    case Con{+s, +t}:
      Bool.or(Nat.is_eq(KU.nth(i, s), l), KU.has_at(i, l, t))

def KU.has_not_at(+i: Nat, +l: Nat, +S: +List<+List<Nat>>) -> Bool:
  match S:
    case Nil{}:
      False{}
    case Con{+s, +t}:
      Bool.or(Bool.not(Nat.is_eq(KU.nth(i, s), l)), KU.has_not_at(i, l, t))

def KU.has_else(+i: Nat, +l: Nat, +S: +List<+List<Nat>>) -> Bool:
  match S:
    case Nil{}:
      False{}
    case Con{+s, +t}:
      Bool.or(Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                       Bool.not(Nat.is_eq(KU.nth(i, s), l))),
              KU.has_else(i, l, t))

def KU.has_dup_else(+i: Nat, +l: Nat, +S: +List<+List<Nat>>) -> Bool:
  match S:
    case Nil{}:
      False{}
    case Con{+s, +t}:
      Bool.or(Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                       Bool.not(Nat.is_eq(KU.nth(i, s), l))),
              KU.has_dup_else(i, l, t))

def KU.has_absent(+l: Nat, +S: +List<+List<Nat>>) -> Bool:
  match S:
    case Nil{}:
      False{}
    case Con{+s, +t}:
      Bool.or(Nat.is_eq(KU.cnt(l, s), 0n), KU.has_absent(l, t))

def KU.has_dup(+l: Nat, +S: +List<+List<Nat>>) -> Bool:
  match S:
    case Nil{}:
      False{}
    case Con{+s, +t}:
      Bool.or(Nat.is_le(2n, KU.cnt(l, s)), KU.has_dup(l, t))

# Guess letter occurrence class at position `i`.
type KU.Cls is Data:
  CUniq{}
  CFirst{}
  CLater{}

# Whether letter `l` occurs before position `i` in `w`.
def KU.occurs_before(+l: Nat, +i: Nat, +w: +List<Nat>) -> Bool:
  match i w:
    case 0n _:
      False{}
    case 1n+p Con{+h, +t}:
      Bool.or(Nat.is_eq(h, l), KU.occurs_before(l, p, t))
    case 1n+_ Nil{}:
      False{}

# Class of position `i` in `w`.
def KU.cls_of(+w: +List<Nat>, +i: Nat) -> KU.Cls:
  +l = KU.nth(i, w)
  Feedback.Bool.case(KU.Cls, Nat.is_le(2n, KU.cnt(l, w)),
    Feedback.Bool.case(KU.Cls, KU.occurs_before(l, i, w),
      CLater{}, CFirst{}),
    CUniq{})

# Pure reference factor from 3 boolean color-possibility flags.
def KU.fac3(g: Bool, y: Bool, r: Bool) -> Nat:
  match g y r:
    case True{} True{} True{}:
      3n
    case True{} True{} False{}:
      2n
    case True{} False{} True{}:
      2n
    case False{} True{} True{}:
      2n
    case _ _ _:
      1n

# Pure reference per-position factor for `(i, l, cls)` over candidate list `S`.
def KU.pfct(+i: Nat, +l: Nat, +cls: KU.Cls, +S: +List<+List<Nat>>) -> Nat:
  match cls:
    case CUniq{}:
      KU.fac3(KU.has_at(i, l, S), KU.has_else(i, l, S), KU.has_absent(l, S))
    case CFirst{}:
      KU.fac3(KU.has_at(i, l, S), KU.has_else(i, l, S),
        Bool.and(KU.has_not_at(i, l, S),
          Bool.or(KU.has_absent(l, S), KU.has_dup(l, S))))
    case CLater{}:
      KU.fac3(KU.has_at(i, l, S), KU.has_dup_else(i, l, S), KU.has_not_at(i, l, S))

def KU.pfct_at(+w: +List<Nat>, +i: Nat, +S: +List<+List<Nat>>) -> Nat:
  KU.pfct(i, KU.nth(i, w), KU.cls_of(w, i), S)

# Product of `KU.pfct_at` over all 5 positions of `w`.
def KU.pfct_prod(+w: +List<Nat>, +S: +List<+List<Nat>>) -> Nat:
  Nat.mul(
    Nat.mul(
      Nat.mul(
        Nat.mul(KU.pfct_at(w, 0n, S), KU.pfct_at(w, 1n, S)),
        KU.pfct_at(w, 2n, S)),
      KU.pfct_at(w, 3n, S)),
    KU.pfct_at(w, 4n, S))

# List of allowed colors from 3 flags.
def KU.colors3(g: Bool, y: Bool, r: Bool) -> +List<Feedback.Color>:
  +l2 = Feedback.Bool.case(+List<Feedback.Color>, r, Feedback.Gray{} <> Nil{}, Nil{})
  +l1 = Feedback.Bool.case(+List<Feedback.Color>, y, Feedback.Yellow{} <> l2, l2)
  Feedback.Bool.case(+List<Feedback.Color>, g, Feedback.Green{} <> l1, l1)

def KU.colors3_len_le(g: Bool, y: Bool, r: Bool) ->
  {Nat.is_le(List.length(&2, Feedback.Color, KU.colors3(g, y, r)),
             KU.fac3(g, y, r)) == True{} : Bool}:
  match g y r:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def KU.mem_col(+c: Feedback.Color, +cs: +List<Feedback.Color>) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{+h, +t}:
      Bool.or(Feedback.Color.eq(c, h), KU.mem_col(c, t))

def KU.mem_colors3_green(g: Bool, y: Bool, r: Bool,
    +hg: {g == True{} : Bool}) ->
  {KU.mem_col(Feedback.Green{}, KU.colors3(g, y, r)) == True{} : Bool}:
  match g:
    case True{}:
      {==}
    case False{}:
      Empty.absurd(
        {KU.mem_col(Feedback.Green{}, KU.colors3(False{}, y, r)) == True{} : Bool},
        Logic.Proof.false_ne_true(hg))

def KU.mem_colors3_yellow(g: Bool, y: Bool, r: Bool,
    +hy: {y == True{} : Bool}) ->
  {KU.mem_col(Feedback.Yellow{}, KU.colors3(g, y, r)) == True{} : Bool}:
  match g y:
    case True{} True{}:
      {==}
    case False{} True{}:
      {==}
    case _ False{}:
      Empty.absurd(
        {KU.mem_col(Feedback.Yellow{}, KU.colors3(g, False{}, r)) == True{} : Bool},
        Logic.Proof.false_ne_true(hy))

def KU.mem_colors3_gray(g: Bool, y: Bool, r: Bool,
    +hr: {r == True{} : Bool}) ->
  {KU.mem_col(Feedback.Gray{}, KU.colors3(g, y, r)) == True{} : Bool}:
  match g y r:
    case True{} True{} True{}:
      {==}
    case True{} False{} True{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} False{} True{}:
      {==}
    case _ _ False{}:
      Empty.absurd(
        {KU.mem_col(Feedback.Gray{}, KU.colors3(g, y, False{})) == True{} : Bool},
        Logic.Proof.false_ne_true(hr))

# --- Witness-lifting lemmas from `s in S` to the 6 profile predicates ---

def KU.has_at_of_mem(+i: Nat, +l: Nat, +s: +List<Nat>, +S: +List<+List<Nat>>,
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +heq: {Nat.is_eq(KU.nth(i, s), l) == True{} : Bool}) ->
  {KU.has_at(i, l, S) == True{} : Bool}:
  match S:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      KU.or_elim(
        {Bool.or(Nat.is_eq(KU.nth(i, h), l), KU.has_at(i, l, t)) == True{} : Bool},
        Feedback.word_eq(s, h), KU.mem_word(s, t), hm,
        hsh =>
          +esh = CoverList.Cover.word_eq_true(s, h, hsh)
          +eh : {Nat.is_eq(KU.nth(i, h), l) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_eq(KU.nth(i, h), l), Nat.is_eq(KU.nth(i, s), l),
              True{},
              Equal.cong(+List<Nat>, Bool, z => Nat.is_eq(KU.nth(i, z), l), h, s,
                Equal.sym(+List<Nat>, s, h, esh)),
              heq)
          KU.or_l(Nat.is_eq(KU.nth(i, h), l), KU.has_at(i, l, t), eh),
        ht =>
          KU.or_r(Nat.is_eq(KU.nth(i, h), l), KU.has_at(i, l, t),
            KU.has_at_of_mem(i, l, s, t, ht, heq)))

def KU.has_not_at_of_mem(+i: Nat, +l: Nat, +s: +List<Nat>, +S: +List<+List<Nat>>,
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hne: {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool}) ->
  {KU.has_not_at(i, l, S) == True{} : Bool}:
  match S:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      KU.or_elim(
        {Bool.or(Bool.not(Nat.is_eq(KU.nth(i, h), l)), KU.has_not_at(i, l, t))
         == True{} : Bool},
        Feedback.word_eq(s, h), KU.mem_word(s, t), hm,
        hsh =>
          +esh = CoverList.Cover.word_eq_true(s, h, hsh)
          +eh : {Bool.not(Nat.is_eq(KU.nth(i, h), l)) == True{} : Bool} =
            Equal.trans(Bool,
              Bool.not(Nat.is_eq(KU.nth(i, h), l)),
              Bool.not(Nat.is_eq(KU.nth(i, s), l)),
              True{},
              Equal.cong(+List<Nat>, Bool, z => Bool.not(Nat.is_eq(KU.nth(i, z), l)),
                h, s, Equal.sym(+List<Nat>, s, h, esh)),
              Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_eq(KU.nth(i, s), l),
                False{}, hne))
          KU.or_l(Bool.not(Nat.is_eq(KU.nth(i, h), l)), KU.has_not_at(i, l, t), eh),
        ht =>
          KU.or_r(Bool.not(Nat.is_eq(KU.nth(i, h), l)), KU.has_not_at(i, l, t),
            KU.has_not_at_of_mem(i, l, s, t, ht, hne)))

def KU.has_else_of_mem(+i: Nat, +l: Nat, +s: +List<Nat>, +S: +List<+List<Nat>>,
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hc: {Nat.is_le(1n, KU.cnt(l, s)) == True{} : Bool},
    +hne: {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool}) ->
  {KU.has_else(i, l, S) == True{} : Bool}:
  match S:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      KU.or_elim(
        {Bool.or(Bool.and(Nat.is_le(1n, KU.cnt(l, h)),
                          Bool.not(Nat.is_eq(KU.nth(i, h), l))),
                 KU.has_else(i, l, t)) == True{} : Bool},
        Feedback.word_eq(s, h), KU.mem_word(s, t), hm,
        hsh =>
          +esh = CoverList.Cover.word_eq_true(s, h, hsh)
          +ehs : {Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                           Bool.not(Nat.is_eq(KU.nth(i, s), l))) == True{} : Bool} =
            Logic.Proof.and_intro(
              Nat.is_le(1n, KU.cnt(l, s)),
              Bool.not(Nat.is_eq(KU.nth(i, s), l)),
              hc,
              Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_eq(KU.nth(i, s), l),
                False{}, hne))
          +eh : {Bool.and(Nat.is_le(1n, KU.cnt(l, h)),
                          Bool.not(Nat.is_eq(KU.nth(i, h), l))) == True{} : Bool} =
            Equal.trans(Bool,
              Bool.and(Nat.is_le(1n, KU.cnt(l, h)),
                       Bool.not(Nat.is_eq(KU.nth(i, h), l))),
              Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                       Bool.not(Nat.is_eq(KU.nth(i, s), l))),
              True{},
              Equal.cong(+List<Nat>, Bool,
                z => Bool.and(Nat.is_le(1n, KU.cnt(l, z)),
                              Bool.not(Nat.is_eq(KU.nth(i, z), l))),
                h, s, Equal.sym(+List<Nat>, s, h, esh)),
              ehs)
          KU.or_l(Bool.and(Nat.is_le(1n, KU.cnt(l, h)),
                           Bool.not(Nat.is_eq(KU.nth(i, h), l))),
            KU.has_else(i, l, t), eh),
        ht =>
          KU.or_r(Bool.and(Nat.is_le(1n, KU.cnt(l, h)),
                           Bool.not(Nat.is_eq(KU.nth(i, h), l))),
            KU.has_else(i, l, t),
            KU.has_else_of_mem(i, l, s, t, ht, hc, hne)))

def KU.has_dup_else_of_mem(+i: Nat, +l: Nat, +s: +List<Nat>, +S: +List<+List<Nat>>,
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hc: {Nat.is_le(2n, KU.cnt(l, s)) == True{} : Bool},
    +hne: {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool}) ->
  {KU.has_dup_else(i, l, S) == True{} : Bool}:
  match S:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      KU.or_elim(
        {Bool.or(Bool.and(Nat.is_le(2n, KU.cnt(l, h)),
                          Bool.not(Nat.is_eq(KU.nth(i, h), l))),
                 KU.has_dup_else(i, l, t)) == True{} : Bool},
        Feedback.word_eq(s, h), KU.mem_word(s, t), hm,
        hsh =>
          +esh = CoverList.Cover.word_eq_true(s, h, hsh)
          +ehs : {Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                           Bool.not(Nat.is_eq(KU.nth(i, s), l))) == True{} : Bool} =
            Logic.Proof.and_intro(
              Nat.is_le(2n, KU.cnt(l, s)),
              Bool.not(Nat.is_eq(KU.nth(i, s), l)),
              hc,
              Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_eq(KU.nth(i, s), l),
                False{}, hne))
          +eh : {Bool.and(Nat.is_le(2n, KU.cnt(l, h)),
                          Bool.not(Nat.is_eq(KU.nth(i, h), l))) == True{} : Bool} =
            Equal.trans(Bool,
              Bool.and(Nat.is_le(2n, KU.cnt(l, h)),
                       Bool.not(Nat.is_eq(KU.nth(i, h), l))),
              Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                       Bool.not(Nat.is_eq(KU.nth(i, s), l))),
              True{},
              Equal.cong(+List<Nat>, Bool,
                z => Bool.and(Nat.is_le(2n, KU.cnt(l, z)),
                              Bool.not(Nat.is_eq(KU.nth(i, z), l))),
                h, s, Equal.sym(+List<Nat>, s, h, esh)),
              ehs)
          KU.or_l(Bool.and(Nat.is_le(2n, KU.cnt(l, h)),
                           Bool.not(Nat.is_eq(KU.nth(i, h), l))),
            KU.has_dup_else(i, l, t), eh),
        ht =>
          KU.or_r(Bool.and(Nat.is_le(2n, KU.cnt(l, h)),
                           Bool.not(Nat.is_eq(KU.nth(i, h), l))),
            KU.has_dup_else(i, l, t),
            KU.has_dup_else_of_mem(i, l, s, t, ht, hc, hne)))

def KU.has_absent_of_mem(+l: Nat, +s: +List<Nat>, +S: +List<+List<Nat>>,
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hc: {Nat.is_eq(KU.cnt(l, s), 0n) == True{} : Bool}) ->
  {KU.has_absent(l, S) == True{} : Bool}:
  match S:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      KU.or_elim(
        {Bool.or(Nat.is_eq(KU.cnt(l, h), 0n), KU.has_absent(l, t)) == True{} : Bool},
        Feedback.word_eq(s, h), KU.mem_word(s, t), hm,
        hsh =>
          +esh = CoverList.Cover.word_eq_true(s, h, hsh)
          +eh : {Nat.is_eq(KU.cnt(l, h), 0n) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_eq(KU.cnt(l, h), 0n), Nat.is_eq(KU.cnt(l, s), 0n),
              True{},
              Equal.cong(+List<Nat>, Bool, z => Nat.is_eq(KU.cnt(l, z), 0n), h, s,
                Equal.sym(+List<Nat>, s, h, esh)),
              hc)
          KU.or_l(Nat.is_eq(KU.cnt(l, h), 0n), KU.has_absent(l, t), eh),
        ht =>
          KU.or_r(Nat.is_eq(KU.cnt(l, h), 0n), KU.has_absent(l, t),
            KU.has_absent_of_mem(l, s, t, ht, hc)))

def KU.has_dup_of_mem(+l: Nat, +s: +List<Nat>, +S: +List<+List<Nat>>,
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hc: {Nat.is_le(2n, KU.cnt(l, s)) == True{} : Bool}) ->
  {KU.has_dup(l, S) == True{} : Bool}:
  match S:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      KU.or_elim(
        {Bool.or(Nat.is_le(2n, KU.cnt(l, h)), KU.has_dup(l, t)) == True{} : Bool},
        Feedback.word_eq(s, h), KU.mem_word(s, t), hm,
        hsh =>
          +esh = CoverList.Cover.word_eq_true(s, h, hsh)
          +eh : {Nat.is_le(2n, KU.cnt(l, h)) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_le(2n, KU.cnt(l, h)), Nat.is_le(2n, KU.cnt(l, s)),
              True{},
              Equal.cong(+List<Nat>, Bool, z => Nat.is_le(2n, KU.cnt(l, z)), h, s,
                Equal.sym(+List<Nat>, s, h, esh)),
              hc)
          KU.or_l(Nat.is_le(2n, KU.cnt(l, h)), KU.has_dup(l, t), eh),
        ht =>
          KU.or_r(Nat.is_le(2n, KU.cnt(l, h)), KU.has_dup(l, t),
            KU.has_dup_of_mem(l, s, t, ht, hc)))

# Converse extraction: when `has_absent(l, S) == False` and `has_dup(l, S) == False`,
# every `s in S` has `KU.cnt(l, s) == 1n`.
def KU.cnt_eq_one_of_bounds(+n: Nat,
    +hnz: {Nat.is_eq(n, 0n) == False{} : Bool},
    +hlt2: {Nat.is_le(2n, n) == False{} : Bool}) -> {n == 1n : Nat}:
  match n:
    case 0n:
      Empty.absurd({0n == 1n : Nat}, Logic.Proof.true_ne_false(hnz))
    case 1n+0n:
      {==}
    case 1n+(1n+p):
      Empty.absurd({2n+p == 1n : Nat},
        Logic.Proof.true_ne_false(
          Equal.trans(Bool, True{}, Nat.is_le(0n, p), False{},
            Equal.sym(Bool, Nat.is_le(0n, p), True{},
              NatProof.Nat.is_le_zero_l(p)), hlt2)))

def KU.cnt_eq_one_of_mem(+l: Nat, +s: +List<Nat>, +S: +List<+List<Nat>>,
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hbu: {KU.has_absent(l, S) == False{} : Bool},
    +hcd: {KU.has_dup(l, S) == False{} : Bool}) -> {KU.cnt(l, s) == 1n : Nat}:
  +hnz : {Nat.is_eq(KU.cnt(l, s), 0n) == False{} : Bool} =
    FbProof.BoolProof.false_of_not_true(Nat.is_eq(KU.cnt(l, s), 0n),
      hz => Logic.Proof.false_ne_true(
              Equal.trans(Bool, False{}, KU.has_absent(l, S), True{},
                Equal.sym(Bool, KU.has_absent(l, S), False{}, hbu),
                KU.has_absent_of_mem(l, s, S, hm, hz))))
  +hlt2 : {Nat.is_le(2n, KU.cnt(l, s)) == False{} : Bool} =
    FbProof.BoolProof.false_of_not_true(Nat.is_le(2n, KU.cnt(l, s)),
      hd => Logic.Proof.false_ne_true(
              Equal.trans(Bool, False{}, KU.has_dup(l, S), True{},
                Equal.sym(Bool, KU.has_dup(l, S), False{}, hcd),
                KU.has_dup_of_mem(l, s, S, hm, hd))))
  KU.cnt_eq_one_of_bounds(KU.cnt(l, s), hnz, hlt2)


# ---------------------------------------------------------------------------
# Section 2b: Per-color soundness and special-case exact-1 behavior
# ---------------------------------------------------------------------------

def KU.le_of_lt_sub(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(0n, Nat.sub(a, b)) == True{} : Bool}) ->
  {Nat.is_le(1n+b, a) == True{} : Bool}:
  match a b:
    case 0n _:
      Empty.absurd({Nat.is_le(1n+b, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_lt(0n, Nat.sub(0n, b)), True{},
            Equal.sym(Bool, Nat.is_lt(0n, Nat.sub(0n, b)), False{},
              Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z),
                Nat.sub(0n, b), 0n, KU.nat_sub_zero_l(b))), h)))
    case 1n+ap 0n:
      NatProof.Nat.is_le_zero_l(ap)
    case 1n+ap 1n+bp:
      KU.le_of_lt_sub(ap, bp, h)

def KU.le_of_sub_not_pos(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(0n, Nat.sub(a, b)) == False{} : Bool}) ->
  {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n _:
      NatProof.Nat.is_le_zero_l(b)
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(1n+ap, 0n) == True{} : Bool},
        Logic.Proof.true_ne_false(h))
    case 1n+ap 1n+bp:
      KU.le_of_sub_not_pos(ap, bp, h)

def KU.sub_zero_of_le(+a: Nat, +b: Nat,
    +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n _:
      KU.nat_sub_zero_l(b)
    case 1n+ap 0n:
      Empty.absurd({1n+ap == 0n : Nat}, Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      KU.sub_zero_of_le(ap, bp, h)

def KU.cnt_ge1_of_nth(+i: Nat, +l: Nat, +xs: +List<Nat>,
    +hi: {Nat.is_lt(i, List.length(&2, Nat, xs)) == True{} : Bool},
    +he: {Nat.is_eq(KU.nth(i, xs), l) == True{} : Bool}) ->
  {Nat.is_le(1n, KU.cnt(l, xs)) == True{} : Bool}:
  match i xs:
    case 0n Con{+h, +t}:
      +el : {Nat.is_eq(l, h) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(l, h), Nat.is_eq(h, l), True{},
          KU.nat_eq_sym(l, h), he)
      Equal.trans(Bool, Nat.is_le(1n, Nat.add(KU.b2n(Nat.is_eq(l, h)), KU.cnt(l, t))),
        Nat.is_le(1n, 1n+KU.cnt(l, t)), True{},
        Equal.cong(Bool, Bool, b => Nat.is_le(1n, Nat.add(KU.b2n(b), KU.cnt(l, t))),
          Nat.is_eq(l, h), True{}, el),
        NatProof.Nat.is_le_zero_l(KU.cnt(l, t)))
    case 1n+p Con{+h, +t}:
      NatProof.Nat.is_le_trans(1n, KU.cnt(l, t),
        Nat.add(KU.b2n(Nat.is_eq(l, h)), KU.cnt(l, t)),
        KU.cnt_ge1_of_nth(p, l, t, hi, he),
        NatProof.Nat.is_le_add_self_l(KU.b2n(Nat.is_eq(l, h)), KU.cnt(l, t)))
    case _ Nil{}:
      Empty.absurd({Nat.is_le(1n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{},
            Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, KU.nat_lt_zero_false(i)), hi)))

def KU.and_false_r(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def KU.gc_zero_of_cnt_zero_go(+l: Nat, +g: Nat, +gt: +List<Nat>,
    +s: Nat, +st: +List<Nat>, b: Bool,
    +eb: {b == Nat.is_eq(l, g) : Bool},
    +hz: {Nat.add(KU.b2n(Nat.is_eq(l, g)), KU.cnt(l, gt)) == 0n : Nat},
    ih: {KU.cnt(l, gt) == 0n : Nat} -> {KU.gc(l, gt, st) == 0n : Nat}) ->
  {Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))),
           KU.gc(l, gt, st)) == 0n : Nat}:
  match b:
    case True{}:
      +h1 : {1n+KU.cnt(l, gt) == 0n : Nat} =
        Equal.trans(Nat, 1n+KU.cnt(l, gt),
          Nat.add(KU.b2n(Nat.is_eq(l, g)), KU.cnt(l, gt)), 0n,
          Equal.cong(Bool, Nat, x => Nat.add(KU.b2n(x), KU.cnt(l, gt)),
            True{}, Nat.is_eq(l, g), eb), hz)
      Empty.absurd(
        {Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))),
                 KU.gc(l, gt, st)) == 0n : Nat},
        NatProof.NatPrf.zero_ne_succ(KU.cnt(l, gt),
          Equal.sym(Nat, 1n+KU.cnt(l, gt), 0n, h1)))
    case False{}:
      +hf : {Nat.is_eq(l, g) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_eq(l, g), eb)
      +hzt : {KU.cnt(l, gt) == 0n : Nat} =
        Equal.trans(Nat, KU.cnt(l, gt),
          Nat.add(KU.b2n(Nat.is_eq(l, g)), KU.cnt(l, gt)), 0n,
          Equal.cong(Bool, Nat, x => Nat.add(KU.b2n(x), KU.cnt(l, gt)),
            False{}, Nat.is_eq(l, g), eb), hz)
      +hand : {Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g)) == False{} : Bool} =
        Equal.trans(Bool, Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g)),
          Bool.and(Nat.is_eq(g, s), False{}), False{},
          Equal.cong(Bool, Bool, x => Bool.and(Nat.is_eq(g, s), x),
            Nat.is_eq(l, g), False{}, hf),
          KU.and_false_r(Nat.is_eq(g, s)))
      Equal.trans(Nat,
        Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))),
                KU.gc(l, gt, st)),
        KU.gc(l, gt, st), 0n,
        Equal.cong(Bool, Nat, x => Nat.add(KU.b2n(x), KU.gc(l, gt, st)),
          Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g)), False{}, hand),
        ih(hzt))

def KU.gc_zero_of_cnt_zero(+l: Nat, +gs: +List<Nat>, +ss: +List<Nat>,
    +hz: {KU.cnt(l, gs) == 0n : Nat}) -> {KU.gc(l, gs, ss) == 0n : Nat}:
  match gs ss:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+g, +gt} Con{+s, +st}:
      KU.gc_zero_of_cnt_zero_go(l, g, gt, s, st, Nat.is_eq(l, g), {==}, hz,
        hzt => KU.gc_zero_of_cnt_zero(l, gt, st, hzt))

# If `occurs_before(l, i, gs) == False`, then `prev_ng(l, i, gs, ss) == 0n`.
def KU.prev_ng_zero_of_no_before(+l: Nat, +i: Nat, +gs: +List<Nat>, +ss: +List<Nat>,
    +hnb: {KU.occurs_before(l, i, gs) == False{} : Bool}) ->
  {KU.prev_ng(l, i, gs, ss) == 0n : Nat}:
  match i gs ss:
    case 0n _ _:
      {==}
    case 1n+p Con{+g, +gt} Con{+s, +st}:
      +hne : {Nat.is_eq(g, l) == False{} : Bool} =
        KU.or_false_l(Nat.is_eq(g, l), KU.occurs_before(l, p, gt), hnb)
      +hnt : {KU.occurs_before(l, p, gt) == False{} : Bool} =
        KU.or_false_r(Nat.is_eq(g, l), KU.occurs_before(l, p, gt), hnb)
      +hand : {Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l)) == False{} : Bool} =
        Equal.trans(Bool,
          Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l)),
          Bool.and(Bool.not(Nat.is_eq(g, s)), False{}), False{},
          Equal.cong(Bool, Bool, x => Bool.and(Bool.not(Nat.is_eq(g, s)), x),
            Nat.is_eq(g, l), False{}, hne),
          KU.and_false_r(Bool.not(Nat.is_eq(g, s))))
      Equal.trans(Nat,
        Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                KU.prev_ng(l, p, gt, st)),
        KU.prev_ng(l, p, gt, st), 0n,
        Equal.cong(Bool, Nat, x => Nat.add(KU.b2n(x), KU.prev_ng(l, p, gt, st)),
          Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l)), False{}, hand),
        KU.prev_ng_zero_of_no_before(l, p, gt, st, hnt))
    case 1n+_ Nil{} _:
      {==}
    case 1n+_ Con{_, _} Nil{}:
      {==}

# Unique-occurrence helper: if `cnt(l, gs) <= 1`, `gs[i] == l`, and `ss[i] != l`,
# then both `gc(l, gs, ss) == 0n` and `prev_ng(l, i, gs, ss) == 0n`.
def KU.le1_zero_of_ge1(+a: Nat, +b: Nat,
    +h1: {Nat.is_le(1n, b) == True{} : Bool},
    +h2: {Nat.is_le(Nat.add(a, b), 1n) == True{} : Bool}) ->
  {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      +hb0 : {Nat.is_le(b, 0n) == True{} : Bool} =
        NatProof.Nat.is_le_trans(b, Nat.add(ap, b), 0n,
          NatProof.Nat.is_le_add_self_l(ap, b), h2)
      +h10 : {Nat.is_le(1n, 0n) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, b, 0n, h1, hb0)
      Empty.absurd({1n+ap == 0n : Nat}, Logic.Proof.false_ne_true(h10))

def KU.uniq_gc_zero_step(+l: Nat, +p: Nat, +g: Nat, +gt: +List<Nat>,
    +s: Nat, +st: +List<Nat>, b: Bool,
    +eb: {b == Nat.is_eq(l, g) : Bool},
    +h1: {Nat.is_le(1n, KU.cnt(l, gt)) == True{} : Bool},
    +hle1: {Nat.is_le(Nat.add(KU.b2n(Nat.is_eq(l, g)), KU.cnt(l, gt)), 1n) == True{} : Bool},
    ih: {Nat.is_le(KU.cnt(l, gt), 1n) == True{} : Bool} -> {KU.gc(l, gt, st) == 0n : Nat}) ->
  {Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))),
           KU.gc(l, gt, st)) == 0n : Nat}:
  match b:
    case True{}:
      +hge : {Nat.is_le(1n+KU.cnt(l, gt), 1n) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(1n+KU.cnt(l, gt), 1n),
          Nat.is_le(Nat.add(KU.b2n(Nat.is_eq(l, g)), KU.cnt(l, gt)), 1n), True{},
          Equal.cong(Bool, Bool, x => Nat.is_le(Nat.add(KU.b2n(x), KU.cnt(l, gt)), 1n),
            True{}, Nat.is_eq(l, g), eb), hle1)
      +h10 : {Nat.is_le(1n, 0n) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, KU.cnt(l, gt), 0n, h1, hge)
      Empty.absurd(
        {Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))),
                 KU.gc(l, gt, st)) == 0n : Nat},
        Logic.Proof.false_ne_true(h10))
    case False{}:
      +hf : {Nat.is_eq(l, g) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_eq(l, g), eb)
      +hlt : {Nat.is_le(KU.cnt(l, gt), 1n) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(KU.cnt(l, gt), 1n),
          Nat.is_le(Nat.add(KU.b2n(Nat.is_eq(l, g)), KU.cnt(l, gt)), 1n), True{},
          Equal.cong(Bool, Bool, x => Nat.is_le(Nat.add(KU.b2n(x), KU.cnt(l, gt)), 1n),
            False{}, Nat.is_eq(l, g), eb), hle1)
      +hand : {Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g)) == False{} : Bool} =
        Equal.trans(Bool, Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g)),
          Bool.and(Nat.is_eq(g, s), False{}), False{},
          Equal.cong(Bool, Bool, x => Bool.and(Nat.is_eq(g, s), x),
            Nat.is_eq(l, g), False{}, hf),
          KU.and_false_r(Nat.is_eq(g, s)))
      Equal.trans(Nat,
        Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))),
                KU.gc(l, gt, st)),
        KU.gc(l, gt, st), 0n,
        Equal.cong(Bool, Nat, x => Nat.add(KU.b2n(x), KU.gc(l, gt, st)),
          Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g)), False{}, hand),
        ih(hlt))

def KU.uniq_gc_zero(+i: Nat, +l: Nat, +gs: +List<Nat>, +ss: +List<Nat>,
    +hi: {Nat.is_lt(i, List.length(&2, Nat, gs)) == True{} : Bool},
    +hgi: {Nat.is_eq(KU.nth(i, gs), l) == True{} : Bool},
    +hsi: {Nat.is_eq(KU.nth(i, ss), l) == False{} : Bool},
    +hle1: {Nat.is_le(KU.cnt(l, gs), 1n) == True{} : Bool}) ->
  {KU.gc(l, gs, ss) == 0n : Nat}:
  match i gs ss:
    case 0n Con{+g, +gt} Con{+s, +st}:
      +egl : {g == l : Nat} = NatProof.NatPrf.is_eq_true(g, l, hgi)
      +elg : {Nat.is_eq(l, g) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(l, g), Nat.is_eq(g, l), True{},
          KU.nat_eq_sym(l, g), hgi)
      +hgt_le : {Nat.is_le(1n+KU.cnt(l, gt), 1n) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(1n+KU.cnt(l, gt), 1n),
          Nat.is_le(Nat.add(KU.b2n(Nat.is_eq(l, g)), KU.cnt(l, gt)), 1n), True{},
          Equal.cong(Bool, Bool, x => Nat.is_le(Nat.add(KU.b2n(x), KU.cnt(l, gt)), 1n),
            True{}, Nat.is_eq(l, g), Equal.sym(Bool, Nat.is_eq(l, g), True{}, elg)),
          hle1)
      +hgt0 : {KU.cnt(l, gt) == 0n : Nat} =
        NatProof.Nat.eq_zero_of_le_zero(KU.cnt(l, gt), hgt_le)
      +hgs : {Nat.is_eq(g, s) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(g, s), Nat.is_eq(s, l), False{},
          Equal.trans(Bool, Nat.is_eq(g, s), Nat.is_eq(s, g), Nat.is_eq(s, l),
            KU.nat_eq_sym(g, s),
            Equal.cong(Nat, Bool, z => Nat.is_eq(s, z), g, l, egl)), hsi)
      +hand : {Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g)) == False{} : Bool} =
        Equal.cong(Bool, Bool, x => Bool.and(x, Nat.is_eq(l, g)),
          Nat.is_eq(g, s), False{}, hgs)
      Equal.trans(Nat,
        Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))),
                KU.gc(l, gt, st)),
        KU.gc(l, gt, st), 0n,
        Equal.cong(Bool, Nat, x => Nat.add(KU.b2n(x), KU.gc(l, gt, st)),
          Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g)), False{}, hand),
        KU.gc_zero_of_cnt_zero(l, gt, st, hgt0))
    case 1n+p Con{+g, +gt} Con{+s, +st}:
      +h1 : {Nat.is_le(1n, KU.cnt(l, gt)) == True{} : Bool} =
        KU.cnt_ge1_of_nth(p, l, gt, hi, hgi)
      KU.uniq_gc_zero_step(l, p, g, gt, s, st, Nat.is_eq(l, g), {==}, h1, hle1,
        hlt => KU.uniq_gc_zero(p, l, gt, st, hi, hgi, hsi, hlt))
    case _ Nil{} _:
      {==}
    case _ Con{_, _} Nil{}:
      {==}

def KU.uniq_no_before_step(+l: Nat, +g: Nat, +gt: +List<Nat>, b: Bool,
    +eb: {b == Nat.is_eq(l, g) : Bool},
    +h1: {Nat.is_le(1n, KU.cnt(l, gt)) == True{} : Bool},
    +hle1: {Nat.is_le(Nat.add(KU.b2n(Nat.is_eq(l, g)), KU.cnt(l, gt)), 1n) == True{} : Bool},
    +p: Nat,
    ih: {Nat.is_le(KU.cnt(l, gt), 1n) == True{} : Bool} ->
        {KU.occurs_before(l, p, gt) == False{} : Bool}) ->
  {Bool.or(Nat.is_eq(g, l), KU.occurs_before(l, p, gt)) == False{} : Bool}:
  match b:
    case True{}:
      +hge : {Nat.is_le(1n+KU.cnt(l, gt), 1n) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(1n+KU.cnt(l, gt), 1n),
          Nat.is_le(Nat.add(KU.b2n(Nat.is_eq(l, g)), KU.cnt(l, gt)), 1n), True{},
          Equal.cong(Bool, Bool, x => Nat.is_le(Nat.add(KU.b2n(x), KU.cnt(l, gt)), 1n),
            True{}, Nat.is_eq(l, g), eb), hle1)
      Empty.absurd(
        {Bool.or(Nat.is_eq(g, l), KU.occurs_before(l, p, gt)) == False{} : Bool},
        Logic.Proof.false_ne_true(NatProof.Nat.is_le_trans(1n, KU.cnt(l, gt), 0n, h1, hge)))
    case False{}:
      +hgl : {Nat.is_eq(g, l) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(g, l), Nat.is_eq(l, g), False{},
          KU.nat_eq_sym(g, l), Equal.sym(Bool, False{}, Nat.is_eq(l, g), eb))
      +hlt : {Nat.is_le(KU.cnt(l, gt), 1n) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(KU.cnt(l, gt), 1n),
          Nat.is_le(Nat.add(KU.b2n(Nat.is_eq(l, g)), KU.cnt(l, gt)), 1n), True{},
          Equal.cong(Bool, Bool, x => Nat.is_le(Nat.add(KU.b2n(x), KU.cnt(l, gt)), 1n),
            False{}, Nat.is_eq(l, g), eb), hle1)
      Equal.trans(Bool,
        Bool.or(Nat.is_eq(g, l), KU.occurs_before(l, p, gt)),
        KU.occurs_before(l, p, gt), False{},
        Equal.cong(Bool, Bool, x => Bool.or(x, KU.occurs_before(l, p, gt)),
          Nat.is_eq(g, l), False{}, hgl),
        ih(hlt))

def KU.uniq_no_before(+i: Nat, +l: Nat, +gs: +List<Nat>,
    +hi: {Nat.is_lt(i, List.length(&2, Nat, gs)) == True{} : Bool},
    +hgi: {Nat.is_eq(KU.nth(i, gs), l) == True{} : Bool},
    +hle1: {Nat.is_le(KU.cnt(l, gs), 1n) == True{} : Bool}) ->
  {KU.occurs_before(l, i, gs) == False{} : Bool}:
  match i gs:
    case 0n _:
      {==}
    case 1n+p Con{+g, +gt}:
      KU.uniq_no_before_step(l, g, gt, Nat.is_eq(l, g), {==},
        KU.cnt_ge1_of_nth(p, l, gt, hi, hgi), hle1, p,
        hlt => KU.uniq_no_before(p, l, gt, hi, hgi, hlt))
    case 1n+_ Nil{}:
      {==}

def KU.le_add_self_r(+a: Nat, +b: Nat) ->
  {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  NatProof.Nat.is_le_eq_r(a, Nat.add(b, a), Nat.add(a, b),
    NatProof.NatPrf.add_comm(b, a),
    NatProof.Nat.is_le_add_self_l(b, a))

# Key later-occurrence lemma: if `occurs_before(l, i, gs) == True` and
# `len(gs) == len(ss)`, then `1 <= gc(l, gs, ss) + prev_ng(l, i, gs, ss)`.
def KU.before_gc_add_prev_go(+l: Nat, +g: Nat, +s: Nat, +gt: +List<Nat>,
    +st: +List<Nat>, +p: Nat, bgs: Bool,
    +hegl: {Nat.is_eq(g, l) == True{} : Bool},
    +ebgs: {bgs == Nat.is_eq(g, s) : Bool}) ->
  {Nat.is_le(1n,
     Nat.add(Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))),
                     KU.gc(l, gt, st)),
             Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                     KU.prev_ng(l, p, gt, st)))) == True{} : Bool}:
  match bgs:
    case True{}:
      +elg : {Nat.is_eq(l, g) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(l, g), Nat.is_eq(g, l), True{},
          KU.nat_eq_sym(l, g), hegl)
      +hgs = Equal.sym(Bool, True{}, Nat.is_eq(g, s), ebgs)
      +h1 : {Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g)) == True{} : Bool} =
        Logic.Proof.and_intro(Nat.is_eq(g, s), Nat.is_eq(l, g), hgs, elg)
      +e1 : {Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))), KU.gc(l, gt, st))
             == 1n+KU.gc(l, gt, st) : Nat} =
        Equal.cong(Bool, Nat, x => Nat.add(KU.b2n(x), KU.gc(l, gt, st)),
          Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g)), True{}, h1)
      NatProof.Nat.is_le_trans(1n,
        Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))), KU.gc(l, gt, st)),
        Nat.add(Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))), KU.gc(l, gt, st)),
                Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                        KU.prev_ng(l, p, gt, st))),
        NatProof.Nat.is_le_eq_r(1n, 1n+KU.gc(l, gt, st),
          Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))), KU.gc(l, gt, st)),
          Equal.sym(Nat,
            Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))), KU.gc(l, gt, st)),
            1n+KU.gc(l, gt, st), e1),
          NatProof.Nat.is_le_zero_l(KU.gc(l, gt, st))),
        KU.le_add_self_r(
          Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))), KU.gc(l, gt, st)),
          Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                  KU.prev_ng(l, p, gt, st))))
    case False{}:
      +hgs = Equal.sym(Bool, False{}, Nat.is_eq(g, s), ebgs)
      +h1 : {Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l)) == True{} : Bool} =
        Logic.Proof.and_intro(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l),
          Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(g, s), False{}, hgs),
          hegl)
      +e1 : {Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                     KU.prev_ng(l, p, gt, st))
             == 1n+KU.prev_ng(l, p, gt, st) : Nat} =
        Equal.cong(Bool, Nat, x => Nat.add(KU.b2n(x), KU.prev_ng(l, p, gt, st)),
          Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l)), True{}, h1)
      NatProof.Nat.is_le_trans(1n,
        Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                KU.prev_ng(l, p, gt, st)),
        Nat.add(Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))), KU.gc(l, gt, st)),
                Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                        KU.prev_ng(l, p, gt, st))),
        NatProof.Nat.is_le_eq_r(1n, 1n+KU.prev_ng(l, p, gt, st),
          Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                  KU.prev_ng(l, p, gt, st)),
          Equal.sym(Nat,
            Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                    KU.prev_ng(l, p, gt, st)),
            1n+KU.prev_ng(l, p, gt, st), e1),
          NatProof.Nat.is_le_zero_l(KU.prev_ng(l, p, gt, st))),
        NatProof.Nat.is_le_add_self_l(
          Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))), KU.gc(l, gt, st)),
          Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                  KU.prev_ng(l, p, gt, st))))

def KU.before_gc_add_prev(+l: Nat, +i: Nat, +gs: +List<Nat>, +ss: +List<Nat>,
    +hl: {List.length(&2, Nat, gs) == List.length(&2, Nat, ss) : Nat},
    +hb: {KU.occurs_before(l, i, gs) == True{} : Bool}) ->
  {Nat.is_le(1n, Nat.add(KU.gc(l, gs, ss), KU.prev_ng(l, i, gs, ss))) == True{} : Bool}:
  match i gs ss:
    case 0n _ _:
      Empty.absurd(
        {Nat.is_le(1n, Nat.add(KU.gc(l, gs, ss), 0n)) == True{} : Bool},
        Logic.Proof.false_ne_true(hb))
    case 1n+p Con{+g, +gt} Con{+s, +st}:
      KU.or_elim(
        {Nat.is_le(1n,
           Nat.add(Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))),
                           KU.gc(l, gt, st)),
                   Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                           KU.prev_ng(l, p, gt, st)))) == True{} : Bool},
        Nat.is_eq(g, l), KU.occurs_before(l, p, gt), hb,
        hgl => KU.before_gc_add_prev_go(l, g, s, gt, st, p, Nat.is_eq(g, s), hgl, {==}),
        ht =>
          +hlt : {List.length(&2, Nat, gt) == List.length(&2, Nat, st) : Nat} =
            Equal.cong(Nat, Nat, NatProof.NatPrf.pred,
              List.length(&2, Nat, g <> gt), List.length(&2, Nat, s <> st), hl)
          +ih : {Nat.is_le(1n, Nat.add(KU.gc(l, gt, st), KU.prev_ng(l, p, gt, st)))
                 == True{} : Bool} =
            KU.before_gc_add_prev(l, p, gt, st, hlt, ht)
          NatProof.Nat.is_le_trans(1n,
            Nat.add(KU.gc(l, gt, st), KU.prev_ng(l, p, gt, st)),
            Nat.add(Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))),
                            KU.gc(l, gt, st)),
                    Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                            KU.prev_ng(l, p, gt, st))),
            ih,
            CB.CB.is_le_add(
              KU.gc(l, gt, st),
              Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))),
                      KU.gc(l, gt, st)),
              KU.prev_ng(l, p, gt, st),
              Nat.add(KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                      KU.prev_ng(l, p, gt, st)),
              NatProof.Nat.is_le_add_self_l(
                KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))), KU.gc(l, gt, st)),
              NatProof.Nat.is_le_add_self_l(
                KU.b2n(Bool.and(Bool.not(Nat.is_eq(g, s)), Nat.is_eq(g, l))),
                KU.prev_ng(l, p, gt, st)))))
    case 1n+p Nil{} _:
      Empty.absurd(
        {Nat.is_le(1n, Nat.add(KU.gc(l, Nil{}, ss), 0n)) == True{} : Bool},
        Logic.Proof.false_ne_true(hb))
    case 1n+p Con{+g, +gt} Nil{}:
      Empty.absurd(
        {Nat.is_le(1n, 0n) == True{} : Bool},
        NatProof.NatPrf.zero_ne_succ(List.length(&2, Nat, gt),
          Equal.sym(Nat, List.length(&2, Nat, g <> gt), 0n, hl)))

# Later occurrence producing Yellow implies `2 <= cnt(l, s)`.
def KU.later_yellow_cnt_ge2(+i: Nat, +l: Nat, +w: +List<Nat>, +s: +List<Nat>,
    +hl: {List.length(&2, Nat, w) == List.length(&2, Nat, s) : Nat},
    +hb: {KU.occurs_before(l, i, w) == True{} : Bool},
    +hy: {Nat.is_lt(0n, Nat.sub(KU.cnt(l, Feedback.non_green(w, s)),
                                KU.prev_ng(l, i, w, s))) == True{} : Bool}) ->
  {Nat.is_le(2n, KU.cnt(l, s)) == True{} : Bool}:
  +g = KU.gc(l, w, s)
  +ng = KU.cnt(l, Feedback.non_green(w, s))
  +pv = KU.prev_ng(l, i, w, s)
  +hsum : {Nat.add(g, ng) == KU.cnt(l, s) : Nat} =
    Equal.trans(Nat, Nat.add(g, ng), KU.c_pair(l, w, s), KU.cnt(l, s),
      KU.cnt_non_green_add(l, w, s), KU.c_pair_eq_cnt(l, w, s, hl))
  +h1 : {Nat.is_le(1n, Nat.add(g, pv)) == True{} : Bool} =
    KU.before_gc_add_prev(l, i, w, s, hl, hb)
  +h2 : {Nat.is_le(1n+pv, ng) == True{} : Bool} = KU.le_of_lt_sub(ng, pv, hy)
  +hstep : {Nat.is_le(Nat.add(g, 1n+pv), Nat.add(g, ng)) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(1n+pv, ng, g, h2)
  +e1 : {Nat.add(g, 1n+pv) == 1n+Nat.add(g, pv) : Nat} =
    NatProof.NatPrf.add_succ(g, pv)
  +h2le : {Nat.is_le(2n, Nat.add(g, ng)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(2n, 1n+Nat.add(g, pv), Nat.add(g, ng),
      h1,
      NatProof.Nat.is_le_eq_l(Nat.add(g, ng), Nat.add(g, 1n+pv), 1n+Nat.add(g, pv),
        e1, hstep))
  NatProof.Nat.is_le_eq_r(2n, Nat.add(g, ng), KU.cnt(l, s), hsum, h2le)

# --- Per-position allowed colors and membership in the normal case ---

def KU.pos_colors_cls(+i: Nat, +l: Nat, +cls: KU.Cls, +S: +List<+List<Nat>>) ->
  +List<Feedback.Color>:
  match cls:
    case CUniq{}:
      KU.colors3(KU.has_at(i, l, S), KU.has_else(i, l, S), KU.has_absent(l, S))
    case CFirst{}:
      KU.colors3(KU.has_at(i, l, S), KU.has_else(i, l, S),
        Bool.and(KU.has_not_at(i, l, S),
          Bool.or(KU.has_absent(l, S), KU.has_dup(l, S))))
    case CLater{}:
      KU.colors3(KU.has_at(i, l, S), KU.has_dup_else(i, l, S), KU.has_not_at(i, l, S))

def KU.pos_colors(+w: +List<Nat>, +i: Nat, +S: +List<+List<Nat>>) ->
  +List<Feedback.Color>:
  KU.pos_colors_cls(i, KU.nth(i, w), KU.cls_of(w, i), S)

def KU.pos_colors_len_le(+i: Nat, +l: Nat, +cls: KU.Cls, +S: +List<+List<Nat>>) ->
  {Nat.is_le(List.length(&2, Feedback.Color, KU.pos_colors_cls(i, l, cls, S)),
             KU.pfct(i, l, cls, S)) == True{} : Bool}:
  match cls:
    case CUniq{}:
      KU.colors3_len_le(KU.has_at(i, l, S), KU.has_else(i, l, S), KU.has_absent(l, S))
    case CFirst{}:
      KU.colors3_len_le(KU.has_at(i, l, S), KU.has_else(i, l, S),
        Bool.and(KU.has_not_at(i, l, S),
          Bool.or(KU.has_absent(l, S), KU.has_dup(l, S))))
    case CLater{}:
      KU.colors3_len_le(KU.has_at(i, l, S), KU.has_dup_else(i, l, S), KU.has_not_at(i, l, S))

# Helpers to invert `KU.cls_of`.
def KU.cls_disc_later(c: KU.Cls) -> Type:
  match c:
    case CLater{}:
      Unit
    case _:
      Empty

def KU.cls_disc_uniq(c: KU.Cls) -> Type:
  match c:
    case CUniq{}:
      Unit
    case _:
      Empty

def KU.clater_ne_cfirst(e: {CLater{} == CFirst{} : KU.Cls}) -> Empty:
  %e : KU.cls_disc_later(_)
  Unit{}

def KU.clater_ne_cuniq(e: {CLater{} == CUniq{} : KU.Cls}) -> Empty:
  %e : KU.cls_disc_later(_)
  Unit{}

def KU.cuniq_ne_clater(e: {CUniq{} == CLater{} : KU.Cls}) -> Empty:
  %e : KU.cls_disc_uniq(_)
  Unit{}

def KU.cuniq_ne_cfirst(e: {CUniq{} == CFirst{} : KU.Cls}) -> Empty:
  %e : KU.cls_disc_uniq(_)
  Unit{}

def KU.occurs_before_of_clater_go(b2: Bool, bb: Bool,
    +he: {CLater{} == Feedback.Bool.case(KU.Cls, b2,
            Feedback.Bool.case(KU.Cls, bb, CLater{}, CFirst{}), CUniq{}) : KU.Cls}) ->
  {bb == True{} : Bool}:
  match b2 bb:
    case True{} True{}:
      {==}
    case True{} False{}:
      Empty.absurd({False{} == True{} : Bool}, KU.clater_ne_cfirst(he))
    case False{} _:
      Empty.absurd({bb == True{} : Bool}, KU.clater_ne_cuniq(he))

def KU.occurs_before_of_clater(+w: +List<Nat>, +i: Nat, +l: Nat,
    +hwi: {KU.nth(i, w) == l : Nat},
    +hcls: {CLater{} == KU.cls_of(w, i) : KU.Cls}) ->
  {KU.occurs_before(l, i, w) == True{} : Bool}:
  +h0 : {KU.occurs_before(KU.nth(i, w), i, w) == True{} : Bool} =
    KU.occurs_before_of_clater_go(
      Nat.is_le(2n, KU.cnt(KU.nth(i, w), w)),
      KU.occurs_before(KU.nth(i, w), i, w), hcls)
  Equal.trans(Bool, KU.occurs_before(l, i, w),
    KU.occurs_before(KU.nth(i, w), i, w), True{},
    Equal.cong(Nat, Bool, z => KU.occurs_before(z, i, w), l, KU.nth(i, w),
      Equal.sym(Nat, KU.nth(i, w), l, hwi)), h0)

def KU.le1_of_not_ge2(n: Nat, +h: {Nat.is_le(2n, n) == False{} : Bool}) ->
  {Nat.is_le(n, 1n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+0n:
      {==}
    case 1n+(1n+p):
      Empty.absurd({Nat.is_le(2n+p, 1n) == True{} : Bool},
        Logic.Proof.true_ne_false(
          Equal.trans(Bool, True{}, Nat.is_le(0n, p), False{},
            Equal.sym(Bool, Nat.is_le(0n, p), True{},
              NatProof.Nat.is_le_zero_l(p)), h)))

def KU.cnt_le1_of_cuniq_go(b2: Bool, bb: Bool,
    +he: {CUniq{} == Feedback.Bool.case(KU.Cls, b2,
            Feedback.Bool.case(KU.Cls, bb, CLater{}, CFirst{}), CUniq{}) : KU.Cls}) ->
  {b2 == False{} : Bool}:
  match b2 bb:
    case False{} _:
      {==}
    case True{} True{}:
      Empty.absurd({True{} == False{} : Bool}, KU.cuniq_ne_clater(he))
    case True{} False{}:
      Empty.absurd({True{} == False{} : Bool}, KU.cuniq_ne_cfirst(he))

def KU.cnt_le1_of_cuniq(+w: +List<Nat>, +i: Nat, +l: Nat,
    +hwi: {KU.nth(i, w) == l : Nat},
    +hcls: {CUniq{} == KU.cls_of(w, i) : KU.Cls}) ->
  {Nat.is_le(KU.cnt(l, w), 1n) == True{} : Bool}:
  +hf0 : {Nat.is_le(2n, KU.cnt(KU.nth(i, w), w)) == False{} : Bool} =
    KU.cnt_le1_of_cuniq_go(
      Nat.is_le(2n, KU.cnt(KU.nth(i, w), w)),
      KU.occurs_before(KU.nth(i, w), i, w), hcls)
  +hf : {Nat.is_le(2n, KU.cnt(l, w)) == False{} : Bool} =
    Equal.trans(Bool, Nat.is_le(2n, KU.cnt(l, w)),
      Nat.is_le(2n, KU.cnt(KU.nth(i, w), w)), False{},
      Equal.cong(Nat, Bool, z => Nat.is_le(2n, KU.cnt(z, w)), l, KU.nth(i, w),
        Equal.sym(Nat, KU.nth(i, w), l, hwi)), hf0)
  KU.le1_of_not_ge2(KU.cnt(l, w), hf)

def KU.cls_norm(+cls: KU.Cls, +l: Nat, +S: +List<+List<Nat>>) -> Bool:
  match cls:
    case CUniq{}:
      True{}
    case CFirst{}:
      Bool.or(KU.has_absent(l, S), KU.has_dup(l, S))
    case CLater{}:
      True{}

# Membership of `col_formula(l, s[i], rem)` in `pos_colors_cls` for `CUniq`, `CFirst`
# (when `bu || cd == True`), and `CLater`.
def KU.col_in_pos_colors_green(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +cls: KU.Cls, +hat: {KU.has_at(i, l, S) == True{} : Bool}) ->
  {KU.mem_col(Feedback.Green{}, KU.pos_colors_cls(i, l, cls, S)) == True{} : Bool}:
  match cls:
    case CUniq{}:
      KU.mem_colors3_green(KU.has_at(i, l, S), KU.has_else(i, l, S),
        KU.has_absent(l, S), hat)
    case CFirst{}:
      KU.mem_colors3_green(KU.has_at(i, l, S), KU.has_else(i, l, S),
        Bool.and(KU.has_not_at(i, l, S),
          Bool.or(KU.has_absent(l, S), KU.has_dup(l, S))), hat)
    case CLater{}:
      KU.mem_colors3_green(KU.has_at(i, l, S), KU.has_dup_else(i, l, S),
        KU.has_not_at(i, l, S), hat)

def KU.col_in_pos_colors_yellow(+i: Nat, +l: Nat, +w: +List<Nat>, +s: +List<Nat>,
    +S: +List<+List<Nat>>, +cls: KU.Cls,
    +hl: {List.length(&2, Nat, w) == List.length(&2, Nat, s) : Nat},
    +hwi: {KU.nth(i, w) == l : Nat},
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hcls: {cls == KU.cls_of(w, i) : KU.Cls},
    +hsi: {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool},
    +hy: {Nat.is_lt(0n, Nat.sub(KU.cnt(l, Feedback.non_green(w, s)),
                                KU.prev_ng(l, i, w, s))) == True{} : Bool},
    +hel: {KU.has_else(i, l, S) == True{} : Bool}) ->
  {KU.mem_col(Feedback.Yellow{}, KU.pos_colors_cls(i, l, cls, S)) == True{} : Bool}:
  match cls:
    case CUniq{}:
      KU.mem_colors3_yellow(KU.has_at(i, l, S), KU.has_else(i, l, S),
        KU.has_absent(l, S), hel)
    case CFirst{}:
      KU.mem_colors3_yellow(KU.has_at(i, l, S), KU.has_else(i, l, S),
        Bool.and(KU.has_not_at(i, l, S),
          Bool.or(KU.has_absent(l, S), KU.has_dup(l, S))), hel)
    case CLater{}:
      +hb = KU.occurs_before_of_clater(w, i, l, hwi, hcls)
      +hc2 = KU.later_yellow_cnt_ge2(i, l, w, s, hl, hb, hy)
      +hde = KU.has_dup_else_of_mem(i, l, s, S, hm, hc2, hsi)
      KU.mem_colors3_yellow(KU.has_at(i, l, S), KU.has_dup_else(i, l, S),
        KU.has_not_at(i, l, S), hde)

def KU.col_in_pos_colors_gray(+i: Nat, +l: Nat, +w: +List<Nat>, +s: +List<Nat>,
    +S: +List<+List<Nat>>, +cls: KU.Cls,
    +hi: {Nat.is_lt(i, List.length(&2, Nat, w)) == True{} : Bool},
    +hl: {List.length(&2, Nat, w) == List.length(&2, Nat, s) : Nat},
    +hwi: {KU.nth(i, w) == l : Nat},
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hcls: {cls == KU.cls_of(w, i) : KU.Cls},
    +hnorm: {KU.cls_norm(cls, l, S) == True{} : Bool},
    +hsi: {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool},
    +hnat: {KU.has_not_at(i, l, S) == True{} : Bool},
    +hnylt: {Nat.is_lt(0n, Nat.sub(KU.cnt(l, Feedback.non_green(w, s)),
                                   KU.prev_ng(l, i, w, s))) == False{} : Bool}) ->
  {KU.mem_col(Feedback.Gray{}, KU.pos_colors_cls(i, l, cls, S)) == True{} : Bool}:
  match cls:
    case CUniq{}:
      +hle1 = KU.cnt_le1_of_cuniq(w, i, l, hwi, hcls)
      +hgi : {Nat.is_eq(KU.nth(i, w), l) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(KU.nth(i, w), l), Nat.is_eq(l, l), True{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, l), KU.nth(i, w), l, hwi),
          NatProof.NatPrf.is_eq_refl(l))
      +hgc0 = KU.uniq_gc_zero(i, l, w, s, hi, hgi, hsi, hle1)
      +hpv0 = KU.prev_ng_zero_of_no_before(l, i, w, s,
                KU.uniq_no_before(i, l, w, hi, hgi, hle1))
      +hng_le : {Nat.is_le(KU.cnt(l, Feedback.non_green(w, s)), 0n) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(KU.cnt(l, Feedback.non_green(w, s)),
          KU.prev_ng(l, i, w, s), 0n, hpv0,
          KU.le_of_sub_not_pos(KU.cnt(l, Feedback.non_green(w, s)),
            KU.prev_ng(l, i, w, s), hnylt))
      +hng0 = NatProof.Nat.eq_zero_of_le_zero(KU.cnt(l, Feedback.non_green(w, s)), hng_le)
      +hc0 : {KU.cnt(l, s) == 0n : Nat} =
        Equal.trans(Nat, KU.cnt(l, s),
          Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))), 0n,
          Equal.sym(Nat,
            Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))),
            KU.cnt(l, s),
            Equal.trans(Nat,
              Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))),
              KU.c_pair(l, w, s), KU.cnt(l, s),
              KU.cnt_non_green_add(l, w, s), KU.c_pair_eq_cnt(l, w, s, hl))),
          Equal.trans(Nat,
            Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))),
            Nat.add(0n, KU.cnt(l, Feedback.non_green(w, s))), 0n,
            Equal.cong(Nat, Nat, z => Nat.add(z, KU.cnt(l, Feedback.non_green(w, s))),
              KU.gc(l, w, s), 0n, hgc0),
            hng0))
      +hab = KU.has_absent_of_mem(l, s, S, hm,
               Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), KU.cnt(l, s), 0n, hc0))
      KU.mem_colors3_gray(KU.has_at(i, l, S), KU.has_else(i, l, S),
        KU.has_absent(l, S), hab)
    case CFirst{}:
      +hb1 = Logic.Proof.and_intro(KU.has_not_at(i, l, S),
               Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)), hnat, hnorm)
      KU.mem_colors3_gray(KU.has_at(i, l, S), KU.has_else(i, l, S),
        Bool.and(KU.has_not_at(i, l, S),
          Bool.or(KU.has_absent(l, S), KU.has_dup(l, S))), hb1)
    case CLater{}:
      KU.mem_colors3_gray(KU.has_at(i, l, S), KU.has_dup_else(i, l, S),
        KU.has_not_at(i, l, S), hnat)

def KU.col_in_pos_colors_go(+i: Nat, +l: Nat, +w: +List<Nat>, +s: +List<Nat>,
    +S: +List<+List<Nat>>, +cls: KU.Cls, eq: Bool, ylt: Bool,
    +hi: {Nat.is_lt(i, List.length(&2, Nat, w)) == True{} : Bool},
    +hl: {List.length(&2, Nat, w) == List.length(&2, Nat, s) : Nat},
    +hwi: {KU.nth(i, w) == l : Nat},
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hcls: {cls == KU.cls_of(w, i) : KU.Cls},
    +hnorm: {KU.cls_norm(cls, l, S) == True{} : Bool},
    +eeq: {eq == Nat.is_eq(l, KU.nth(i, s)) : Bool},
    +eylt: {ylt == Nat.is_lt(0n, Nat.sub(KU.cnt(l, Feedback.non_green(w, s)),
                                         KU.prev_ng(l, i, w, s))) : Bool}) ->
  {KU.mem_col(
     Feedback.Bool.case(Feedback.Color, eq, Feedback.Green{},
       Feedback.Bool.case(Feedback.Color, ylt, Feedback.Yellow{}, Feedback.Gray{})),
     KU.pos_colors_cls(i, l, cls, S)) == True{} : Bool}:
  match eq ylt:
    case True{} _:
      +hsi : {Nat.is_eq(KU.nth(i, s), l) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(KU.nth(i, s), l), Nat.is_eq(l, KU.nth(i, s)), True{},
          KU.nat_eq_sym(KU.nth(i, s), l),
          Equal.sym(Bool, True{}, Nat.is_eq(l, KU.nth(i, s)), eeq))
      KU.col_in_pos_colors_green(i, l, S, cls, KU.has_at_of_mem(i, l, s, S, hm, hsi))
    case False{} True{}:
      +hsi : {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(KU.nth(i, s), l), Nat.is_eq(l, KU.nth(i, s)), False{},
          KU.nat_eq_sym(KU.nth(i, s), l),
          Equal.sym(Bool, False{}, Nat.is_eq(l, KU.nth(i, s)), eeq))
      +hy : {Nat.is_lt(0n, Nat.sub(KU.cnt(l, Feedback.non_green(w, s)),
                                   KU.prev_ng(l, i, w, s))) == True{} : Bool} =
        Equal.sym(Bool, True{},
          Nat.is_lt(0n, Nat.sub(KU.cnt(l, Feedback.non_green(w, s)),
                                KU.prev_ng(l, i, w, s))), eylt)
      +hng1 : {Nat.is_le(1n, KU.cnt(l, Feedback.non_green(w, s))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 1n+KU.prev_ng(l, i, w, s),
          KU.cnt(l, Feedback.non_green(w, s)),
          NatProof.Nat.is_le_zero_l(KU.prev_ng(l, i, w, s)),
          KU.le_of_lt_sub(KU.cnt(l, Feedback.non_green(w, s)),
            KU.prev_ng(l, i, w, s), hy))
      +hsum : {Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s)))
               == KU.cnt(l, s) : Nat} =
        Equal.trans(Nat,
          Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))),
          KU.c_pair(l, w, s), KU.cnt(l, s),
          KU.cnt_non_green_add(l, w, s), KU.c_pair_eq_cnt(l, w, s, hl))
      +hc1 : {Nat.is_le(1n, KU.cnt(l, s)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(1n,
          Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))),
          KU.cnt(l, s), hsum,
          NatProof.Nat.is_le_trans(1n, KU.cnt(l, Feedback.non_green(w, s)),
            Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))),
            hng1,
            NatProof.Nat.is_le_add_self_l(KU.gc(l, w, s),
              KU.cnt(l, Feedback.non_green(w, s)))))
      KU.col_in_pos_colors_yellow(i, l, w, s, S, cls, hl, hwi, hm, hcls, hsi, hy,
        KU.has_else_of_mem(i, l, s, S, hm, hc1, hsi))
    case False{} False{}:
      +hsi : {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(KU.nth(i, s), l), Nat.is_eq(l, KU.nth(i, s)), False{},
          KU.nat_eq_sym(KU.nth(i, s), l),
          Equal.sym(Bool, False{}, Nat.is_eq(l, KU.nth(i, s)), eeq))
      +hnylt : {Nat.is_lt(0n, Nat.sub(KU.cnt(l, Feedback.non_green(w, s)),
                                      KU.prev_ng(l, i, w, s))) == False{} : Bool} =
        Equal.sym(Bool, False{},
          Nat.is_lt(0n, Nat.sub(KU.cnt(l, Feedback.non_green(w, s)),
                                KU.prev_ng(l, i, w, s))), eylt)
      KU.col_in_pos_colors_gray(i, l, w, s, S, cls, hi, hl, hwi, hm, hcls, hnorm,
        hsi, KU.has_not_at_of_mem(i, l, s, S, hm, hsi), hnylt)

def KU.nth_fb_in_pos_colors(+i: Nat, +w: +List<Nat>, +s: +List<Nat>,
    +S: +List<+List<Nat>>,
    +hi: {Nat.is_lt(i, List.length(&2, Nat, w)) == True{} : Bool},
    +hl: {List.length(&2, Nat, w) == List.length(&2, Nat, s) : Nat},
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hnorm: {KU.cls_norm(KU.cls_of(w, i), KU.nth(i, w), S) == True{} : Bool}) ->
  {KU.mem_col(KU.nth_col(i, Feedback.feedback(w, s)), KU.pos_colors(w, i, S))
   == True{} : Bool}:
  +l = KU.nth(i, w)
  +his : {Nat.is_lt(i, List.length(&2, Nat, s)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(i, List.length(&2, Nat, s)),
      Nat.is_lt(i, List.length(&2, Nat, w)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(i, z),
        List.length(&2, Nat, s), List.length(&2, Nat, w),
        Equal.sym(Nat, List.length(&2, Nat, w), List.length(&2, Nat, s), hl)), hi)
  +ef : {KU.nth_col(i, Feedback.feedback(w, s))
         == KU.col_formula(l, KU.nth(i, s),
              Nat.sub(KU.cnt(l, Feedback.non_green(w, s)),
                      KU.prev_ng(l, i, w, s))) : Feedback.Color} =
    KU.nth_feedback(i, w, s, hi, his)
  Equal.trans(Bool,
    KU.mem_col(KU.nth_col(i, Feedback.feedback(w, s)), KU.pos_colors(w, i, S)),
    KU.mem_col(
      KU.col_formula(l, KU.nth(i, s),
        Nat.sub(KU.cnt(l, Feedback.non_green(w, s)), KU.prev_ng(l, i, w, s))),
      KU.pos_colors(w, i, S)),
    True{},
    Equal.cong(Feedback.Color, Bool, c => KU.mem_col(c, KU.pos_colors(w, i, S)),
      KU.nth_col(i, Feedback.feedback(w, s)),
      KU.col_formula(l, KU.nth(i, s),
        Nat.sub(KU.cnt(l, Feedback.non_green(w, s)), KU.prev_ng(l, i, w, s))), ef),
    KU.col_in_pos_colors_go(i, l, w, s, S, KU.cls_of(w, i),
      Nat.is_eq(l, KU.nth(i, s)),
      Nat.is_lt(0n, Nat.sub(KU.cnt(l, Feedback.non_green(w, s)),
                            KU.prev_ng(l, i, w, s))),
      hi, hl, {==}, hm, {==}, hnorm, {==}, {==}))

# --- Exact-1 behavior when `cnt(l, s) == 1n` ---

def KU.gc_ge1_of_match(+t: Nat, +l: Nat, +gs: +List<Nat>, +ss: +List<Nat>,
    +ht: {Nat.is_lt(t, List.length(&2, Nat, gs)) == True{} : Bool},
    +hl: {List.length(&2, Nat, gs) == List.length(&2, Nat, ss) : Nat},
    +hg: {KU.nth(t, gs) == l : Nat},
    +hs: {KU.nth(t, ss) == l : Nat}) ->
  {Nat.is_le(1n, KU.gc(l, gs, ss)) == True{} : Bool}:
  match t gs ss:
    case 0n Con{+g, +gt} Con{+s, +st}:
      +egs : {Nat.is_eq(g, s) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(g, s), Nat.is_eq(l, l), True{},
          Equal.trans(Bool, Nat.is_eq(g, s), Nat.is_eq(l, s), Nat.is_eq(l, l),
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, s), g, l, hg),
            Equal.cong(Nat, Bool, z => Nat.is_eq(l, z), s, l, hs)),
          NatProof.NatPrf.is_eq_refl(l))
      +elg : {Nat.is_eq(l, g) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(l, g), Nat.is_eq(l, l), True{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(l, z), g, l, hg),
          NatProof.NatPrf.is_eq_refl(l))
      +hand = Logic.Proof.and_intro(Nat.is_eq(g, s), Nat.is_eq(l, g), egs, elg)
      Equal.trans(Bool,
        Nat.is_le(1n, Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))),
                              KU.gc(l, gt, st))),
        Nat.is_le(1n, 1n+KU.gc(l, gt, st)), True{},
        Equal.cong(Bool, Bool,
          x => Nat.is_le(1n, Nat.add(KU.b2n(x), KU.gc(l, gt, st))),
          Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g)), True{}, hand),
        NatProof.Nat.is_le_zero_l(KU.gc(l, gt, st)))
    case 1n+p Con{+g, +gt} Con{+s, +st}:
      +hlt = Equal.cong(Nat, Nat, NatProof.NatPrf.pred,
               List.length(&2, Nat, g <> gt), List.length(&2, Nat, s <> st), hl)
      NatProof.Nat.is_le_trans(1n, KU.gc(l, gt, st),
        Nat.add(KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))), KU.gc(l, gt, st)),
        KU.gc_ge1_of_match(p, l, gt, st, ht, hlt, hg, hs),
        NatProof.Nat.is_le_add_self_l(
          KU.b2n(Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g))), KU.gc(l, gt, st)))
    case _ Nil{} _:
      Empty.absurd({Nat.is_le(1n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_lt(t, 0n), True{},
            Equal.sym(Bool, Nat.is_lt(t, 0n), False{}, KU.nat_lt_zero_false(t)), ht)))
    case _ Con{+g, +gt} Nil{}:
      Empty.absurd({Nat.is_le(1n, 0n) == True{} : Bool},
        NatProof.NatPrf.zero_ne_succ(List.length(&2, Nat, gt),
          Equal.sym(Nat, List.length(&2, Nat, g <> gt), 0n, hl)))

def KU.nth_ne_of_cnt1_head(+l: Nat, +h: Nat, +t: +List<Nat>,
    +p: Nat, +hu: {Nat.is_lt(p, List.length(&2, Nat, t)) == True{} : Bool},
    +hc1: {Nat.add(KU.b2n(Nat.is_eq(l, h)), KU.cnt(l, t)) == 1n : Nat},
    +eh: {h == l : Nat}) -> {Nat.is_eq(KU.nth(p, t), l) == False{} : Bool}:
  +elh : {Nat.is_eq(l, h) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(l, h), Nat.is_eq(l, l), True{},
      Equal.cong(Nat, Bool, z => Nat.is_eq(l, z), h, l, eh),
      NatProof.NatPrf.is_eq_refl(l))
  +h1t : {1n+KU.cnt(l, t) == 1n : Nat} =
    Equal.trans(Nat, 1n+KU.cnt(l, t),
      Nat.add(KU.b2n(Nat.is_eq(l, h)), KU.cnt(l, t)), 1n,
      Equal.cong(Bool, Nat, b => Nat.add(KU.b2n(b), KU.cnt(l, t)),
        True{}, Nat.is_eq(l, h), Equal.sym(Bool, Nat.is_eq(l, h), True{}, elh)),
      hc1)
  +hct0 : {KU.cnt(l, t) == 0n : Nat} =
    Equal.cong(Nat, Nat, NatProof.NatPrf.pred, 1n+KU.cnt(l, t), 1n, h1t)
  FbProof.BoolProof.false_of_not_true(Nat.is_eq(KU.nth(p, t), l),
    heq => Logic.Proof.false_ne_true(
             NatProof.Nat.is_le_eq_r(1n, KU.cnt(l, t), 0n, hct0,
               KU.cnt_ge1_of_nth(p, l, t, hu, heq))))

def KU.nth_ne_of_cnt1_step(+l: Nat, +h: Nat, +t: +List<Nat>, b: Bool,
    +eb: {b == Nat.is_eq(l, h) : Bool},
    +hc1: {Nat.add(KU.b2n(Nat.is_eq(l, h)), KU.cnt(l, t)) == 1n : Nat},
    +h1: {Nat.is_le(1n, KU.cnt(l, t)) == True{} : Bool}) ->
  {KU.cnt(l, t) == 1n : Nat}:
  match b:
    case True{}:
      +h1t : {1n+KU.cnt(l, t) == 1n : Nat} =
        Equal.trans(Nat, 1n+KU.cnt(l, t),
          Nat.add(KU.b2n(Nat.is_eq(l, h)), KU.cnt(l, t)), 1n,
          Equal.cong(Bool, Nat, x => Nat.add(KU.b2n(x), KU.cnt(l, t)),
            True{}, Nat.is_eq(l, h), eb), hc1)
      +hct0 : {KU.cnt(l, t) == 0n : Nat} =
        Equal.cong(Nat, Nat, NatProof.NatPrf.pred, 1n+KU.cnt(l, t), 1n, h1t)
      Empty.absurd({KU.cnt(l, t) == 1n : Nat},
        Logic.Proof.false_ne_true(NatProof.Nat.is_le_eq_r(1n, KU.cnt(l, t), 0n, hct0, h1)))
    case False{}:
      Equal.trans(Nat, KU.cnt(l, t),
        Nat.add(KU.b2n(Nat.is_eq(l, h)), KU.cnt(l, t)), 1n,
        Equal.cong(Bool, Nat, x => Nat.add(KU.b2n(x), KU.cnt(l, t)),
          False{}, Nat.is_eq(l, h), eb), hc1)

# If `cnt(l, s) == 1n`, `s[t] == l`, and `u != t`, then `s[u] != l`.
def KU.nth_ne_of_cnt1(+t: Nat, +u: Nat, +l: Nat, +s: +List<Nat>,
    +ht: {Nat.is_lt(t, List.length(&2, Nat, s)) == True{} : Bool},
    +hu: {Nat.is_lt(u, List.length(&2, Nat, s)) == True{} : Bool},
    +hne: {Nat.is_eq(u, t) == False{} : Bool},
    +hc1: {KU.cnt(l, s) == 1n : Nat},
    +hst: {KU.nth(t, s) == l : Nat}) ->
  {Nat.is_eq(KU.nth(u, s), l) == False{} : Bool}:
  match t u s:
    case 0n 0n _:
      Empty.absurd({Nat.is_eq(KU.nth(0n, s), l) == False{} : Bool},
        Logic.Proof.true_ne_false(hne))
    case 0n 1n+up Con{+h, +tl}:
      KU.nth_ne_of_cnt1_head(l, h, tl, up, hu, hc1, hst)
    case 1n+tp 0n Con{+h, +tl}:
      +h1 : {Nat.is_le(1n, KU.cnt(l, tl)) == True{} : Bool} =
        KU.cnt_ge1_of_nth(tp, l, tl, ht,
          Equal.trans(Bool, Nat.is_eq(KU.nth(tp, tl), l), Nat.is_eq(l, l), True{},
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, l), KU.nth(tp, tl), l, hst),
            NatProof.NatPrf.is_eq_refl(l)))
      FbProof.BoolProof.false_of_not_true(Nat.is_eq(h, l),
        ehl =>
          +elh : {Nat.is_eq(l, h) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_eq(l, h), Nat.is_eq(h, l), True{},
              KU.nat_eq_sym(l, h), ehl)
          +h1t : {1n+KU.cnt(l, tl) == 1n : Nat} =
            Equal.trans(Nat, 1n+KU.cnt(l, tl),
              Nat.add(KU.b2n(Nat.is_eq(l, h)), KU.cnt(l, tl)), 1n,
              Equal.cong(Bool, Nat, x => Nat.add(KU.b2n(x), KU.cnt(l, tl)),
                True{}, Nat.is_eq(l, h), Equal.sym(Bool, Nat.is_eq(l, h), True{}, elh)),
              hc1)
          +hct0 = Equal.cong(Nat, Nat, NatProof.NatPrf.pred, 1n+KU.cnt(l, tl), 1n, h1t)
          Logic.Proof.false_ne_true(NatProof.Nat.is_le_eq_r(1n, KU.cnt(l, tl), 0n, hct0, h1)))
    case 1n+tp 1n+up Con{+h, +tl}:
      +h1 : {Nat.is_le(1n, KU.cnt(l, tl)) == True{} : Bool} =
        KU.cnt_ge1_of_nth(tp, l, tl, ht,
          Equal.trans(Bool, Nat.is_eq(KU.nth(tp, tl), l), Nat.is_eq(l, l), True{},
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, l), KU.nth(tp, tl), l, hst),
            NatProof.NatPrf.is_eq_refl(l)))
      KU.nth_ne_of_cnt1(tp, up, l, tl, ht, hu, hne,
        KU.nth_ne_of_cnt1_step(l, h, tl, Nat.is_eq(l, h), {==}, hc1, h1), hst)
    case _ _ Nil{}:
      Empty.absurd({Nat.is_eq(KU.nth(u, Nil{}), l) == False{} : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_lt(t, 0n), True{},
            Equal.sym(Bool, Nat.is_lt(t, 0n), False{}, KU.nat_lt_zero_false(t)), ht)))

def KU.exact1_green_at_go(+t: Nat, +u: Nat, +l: Nat, +w: +List<Nat>, +s: +List<Nat>,
    eq: Bool, +eeq: {eq == Nat.is_eq(u, t) : Bool},
    +ht: {Nat.is_lt(t, List.length(&2, Nat, w)) == True{} : Bool},
    +hu: {Nat.is_lt(u, List.length(&2, Nat, w)) == True{} : Bool},
    +hts: {Nat.is_lt(t, List.length(&2, Nat, s)) == True{} : Bool},
    +hus: {Nat.is_lt(u, List.length(&2, Nat, s)) == True{} : Bool},
    +hl: {List.length(&2, Nat, w) == List.length(&2, Nat, s) : Nat},
    +hc1: {KU.cnt(l, s) == 1n : Nat},
    +hwt: {KU.nth(t, w) == l : Nat},
    +hst: {KU.nth(t, s) == l : Nat},
    +hwu: {KU.nth(u, w) == l : Nat}) ->
  {KU.nth_col(u, Feedback.feedback(w, s))
   == Feedback.Bool.case(Feedback.Color, eq,
        Feedback.Green{}, Feedback.Gray{}) : Feedback.Color}:
  match eq:
    case True{}:
      +eut : {u == t : Nat} =
        NatProof.NatPrf.is_eq_true(u, t, Equal.sym(Bool, True{}, Nat.is_eq(u, t), eeq))
      +hsu : {KU.nth(u, s) == l : Nat} =
        Equal.trans(Nat, KU.nth(u, s), KU.nth(t, s), l,
          Equal.cong(Nat, Nat, z => KU.nth(z, s), u, t, eut), hst)
      +eqws : {Nat.is_eq(KU.nth(u, w), KU.nth(u, s)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(KU.nth(u, w), KU.nth(u, s)),
          Nat.is_eq(l, l), True{},
          Equal.trans(Bool, Nat.is_eq(KU.nth(u, w), KU.nth(u, s)),
            Nat.is_eq(l, KU.nth(u, s)), Nat.is_eq(l, l),
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, KU.nth(u, s)), KU.nth(u, w), l, hwu),
            Equal.cong(Nat, Bool, z => Nat.is_eq(l, z), KU.nth(u, s), l, hsu)),
          NatProof.NatPrf.is_eq_refl(l))
      Equal.trans(Feedback.Color,
        KU.nth_col(u, Feedback.feedback(w, s)),
        KU.col_formula(KU.nth(u, w), KU.nth(u, s),
          Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                  KU.prev_ng(KU.nth(u, w), u, w, s))),
        Feedback.Green{},
        KU.nth_feedback(u, w, s, hu, hus),
        Equal.cong(Bool, Feedback.Color,
          b => Feedback.Bool.case(Feedback.Color, b, Feedback.Green{},
                 Feedback.Bool.case(Feedback.Color,
                   Nat.is_lt(0n, Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                                         KU.prev_ng(KU.nth(u, w), u, w, s))),
                   Feedback.Yellow{}, Feedback.Gray{})),
          Nat.is_eq(KU.nth(u, w), KU.nth(u, s)), True{}, eqws))
    case False{}:
      +hne : {Nat.is_eq(u, t) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_eq(u, t), eeq)
      +hsu_ne : {Nat.is_eq(KU.nth(u, s), l) == False{} : Bool} =
        KU.nth_ne_of_cnt1(t, u, l, s, hts, hus, hne, hc1, hst)
      +hws_ne : {Nat.is_eq(KU.nth(u, w), KU.nth(u, s)) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(KU.nth(u, w), KU.nth(u, s)),
          Nat.is_eq(KU.nth(u, s), l), False{},
          Equal.trans(Bool, Nat.is_eq(KU.nth(u, w), KU.nth(u, s)),
            Nat.is_eq(l, KU.nth(u, s)), Nat.is_eq(KU.nth(u, s), l),
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, KU.nth(u, s)), KU.nth(u, w), l, hwu),
            KU.nat_eq_sym(l, KU.nth(u, s))),
          hsu_ne)
      +hgc1 : {Nat.is_le(1n, KU.gc(l, w, s)) == True{} : Bool} =
        KU.gc_ge1_of_match(t, l, w, s, ht, hl, hwt, hst)
      +hsum : {Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))) == 1n : Nat} =
        Equal.trans(Nat,
          Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))),
          KU.cnt(l, s), 1n,
          Equal.trans(Nat,
            Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))),
            KU.c_pair(l, w, s), KU.cnt(l, s),
            KU.cnt_non_green_add(l, w, s), KU.c_pair_eq_cnt(l, w, s, hl)),
          hc1)
      +hng0 : {KU.cnt(l, Feedback.non_green(w, s)) == 0n : Nat} =
        KU.le1_zero_of_ge1(KU.cnt(l, Feedback.non_green(w, s)), KU.gc(l, w, s), hgc1,
          NatProof.Nat.is_le_eq_l(1n, 1n,
            Nat.add(KU.cnt(l, Feedback.non_green(w, s)), KU.gc(l, w, s)),
            Equal.sym(Nat,
              Nat.add(KU.cnt(l, Feedback.non_green(w, s)), KU.gc(l, w, s)), 1n,
              Equal.trans(Nat,
                Nat.add(KU.cnt(l, Feedback.non_green(w, s)), KU.gc(l, w, s)),
                Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))), 1n,
                NatProof.NatPrf.add_comm(KU.cnt(l, Feedback.non_green(w, s)), KU.gc(l, w, s)),
                hsum)),
            NatProof.Nat.is_le_refl(1n)))
      +hsub0 : {Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                        KU.prev_ng(KU.nth(u, w), u, w, s)) == 0n : Nat} =
        Equal.trans(Nat,
          Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                  KU.prev_ng(KU.nth(u, w), u, w, s)),
          Nat.sub(0n, KU.prev_ng(KU.nth(u, w), u, w, s)), 0n,
          Equal.cong(Nat, Nat,
            z => Nat.sub(z, KU.prev_ng(KU.nth(u, w), u, w, s)),
            KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)), 0n,
            Equal.trans(Nat,
              KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
              KU.cnt(l, Feedback.non_green(w, s)), 0n,
              Equal.cong(Nat, Nat, z => KU.cnt(z, Feedback.non_green(w, s)),
                KU.nth(u, w), l, hwu), hng0)),
          KU.nat_sub_zero_l(KU.prev_ng(KU.nth(u, w), u, w, s)))
      Equal.trans(Feedback.Color,
        KU.nth_col(u, Feedback.feedback(w, s)),
        KU.col_formula(KU.nth(u, w), KU.nth(u, s),
          Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                  KU.prev_ng(KU.nth(u, w), u, w, s))),
        Feedback.Gray{},
        KU.nth_feedback(u, w, s, hu, hus),
        Equal.trans(Feedback.Color,
          KU.col_formula(KU.nth(u, w), KU.nth(u, s),
            Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                    KU.prev_ng(KU.nth(u, w), u, w, s))),
          Feedback.Bool.case(Feedback.Color,
            Nat.is_lt(0n, Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                                  KU.prev_ng(KU.nth(u, w), u, w, s))),
            Feedback.Yellow{}, Feedback.Gray{}),
          Feedback.Gray{},
          Equal.cong(Bool, Feedback.Color,
            b => Feedback.Bool.case(Feedback.Color, b, Feedback.Green{},
                   Feedback.Bool.case(Feedback.Color,
                     Nat.is_lt(0n, Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                                           KU.prev_ng(KU.nth(u, w), u, w, s))),
                     Feedback.Yellow{}, Feedback.Gray{})),
            Nat.is_eq(KU.nth(u, w), KU.nth(u, s)), False{}, hws_ne),
          Equal.cong(Nat, Feedback.Color,
            n => Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, n),
                   Feedback.Yellow{}, Feedback.Gray{}),
            Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                    KU.prev_ng(KU.nth(u, w), u, w, s)),
            0n, hsub0)))

# Exact-1 Case A: if `cnt(l, s) == 1`, `w[t] == s[t] == l`, and `w[u] == l`,
# then position `u` is Green if `u == t` and Gray if `u != t`.
def KU.exact1_green_at(+t: Nat, +u: Nat, +l: Nat, +w: +List<Nat>, +s: +List<Nat>,
    +ht: {Nat.is_lt(t, List.length(&2, Nat, w)) == True{} : Bool},
    +hu: {Nat.is_lt(u, List.length(&2, Nat, w)) == True{} : Bool},
    +hl: {List.length(&2, Nat, w) == List.length(&2, Nat, s) : Nat},
    +hc1: {KU.cnt(l, s) == 1n : Nat},
    +hwt: {KU.nth(t, w) == l : Nat},
    +hst: {KU.nth(t, s) == l : Nat},
    +hwu: {KU.nth(u, w) == l : Nat}) ->
  {KU.nth_col(u, Feedback.feedback(w, s))
   == Feedback.Bool.case(Feedback.Color, Nat.is_eq(u, t),
        Feedback.Green{}, Feedback.Gray{}) : Feedback.Color}:
  +hts : {Nat.is_lt(t, List.length(&2, Nat, s)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(t, List.length(&2, Nat, s)),
      Nat.is_lt(t, List.length(&2, Nat, w)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(t, z),
        List.length(&2, Nat, s), List.length(&2, Nat, w),
        Equal.sym(Nat, List.length(&2, Nat, w), List.length(&2, Nat, s), hl)), ht)
  +hus : {Nat.is_lt(u, List.length(&2, Nat, s)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(u, List.length(&2, Nat, s)),
      Nat.is_lt(u, List.length(&2, Nat, w)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(u, z),
        List.length(&2, Nat, s), List.length(&2, Nat, w),
        Equal.sym(Nat, List.length(&2, Nat, w), List.length(&2, Nat, s), hl)), hu)
  KU.exact1_green_at_go(t, u, l, w, s, Nat.is_eq(u, t), {==}, ht, hu, hts, hus,
    hl, hc1, hwt, hst, hwu)

# Exact-1 Case B: if `cnt(l, s) == 1`, `gc(l, w, s) == 0`, `w[u] == l`, and `s[u] != l`,
# then position `u` is Yellow if `occurs_before(l, u, w) == False` and Gray if `True`.
def KU.exact1_no_green_go(+u: Nat, +l: Nat, +w: +List<Nat>, +s: +List<Nat>,
    bf: Bool, +ebf: {bf == KU.occurs_before(l, u, w) : Bool},
    +hu: {Nat.is_lt(u, List.length(&2, Nat, w)) == True{} : Bool},
    +hus: {Nat.is_lt(u, List.length(&2, Nat, s)) == True{} : Bool},
    +hl: {List.length(&2, Nat, w) == List.length(&2, Nat, s) : Nat},
    +hgc0: {KU.gc(l, w, s) == 0n : Nat},
    +hwu: {KU.nth(u, w) == l : Nat},
    +hws_ne: {Nat.is_eq(KU.nth(u, w), KU.nth(u, s)) == False{} : Bool},
    +hng1: {KU.cnt(l, Feedback.non_green(w, s)) == 1n : Nat}) ->
  {KU.nth_col(u, Feedback.feedback(w, s))
   == Feedback.Bool.case(Feedback.Color, bf,
        Feedback.Gray{}, Feedback.Yellow{}) : Feedback.Color}:
  match bf:
    case True{}:
      +hb = Equal.sym(Bool, True{}, KU.occurs_before(l, u, w), ebf)
      +h1 : {Nat.is_le(1n, KU.prev_ng(l, u, w, s)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(1n,
          Nat.add(KU.gc(l, w, s), KU.prev_ng(l, u, w, s)),
          KU.prev_ng(l, u, w, s),
          Equal.cong(Nat, Nat, z => Nat.add(z, KU.prev_ng(l, u, w, s)),
            KU.gc(l, w, s), 0n, hgc0),
          KU.before_gc_add_prev(l, u, w, s, hl, hb))
      +hsub0 : {Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                        KU.prev_ng(KU.nth(u, w), u, w, s)) == 0n : Nat} =
        Equal.trans(Nat,
          Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                  KU.prev_ng(KU.nth(u, w), u, w, s)),
          Nat.sub(1n, KU.prev_ng(l, u, w, s)), 0n,
          Equal.trans(Nat,
            Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                    KU.prev_ng(KU.nth(u, w), u, w, s)),
            Nat.sub(KU.cnt(l, Feedback.non_green(w, s)), KU.prev_ng(l, u, w, s)),
            Nat.sub(1n, KU.prev_ng(l, u, w, s)),
            Equal.cong(Nat, Nat,
              z => Nat.sub(KU.cnt(z, Feedback.non_green(w, s)), KU.prev_ng(z, u, w, s)),
              KU.nth(u, w), l, hwu),
            Equal.cong(Nat, Nat, z => Nat.sub(z, KU.prev_ng(l, u, w, s)),
              KU.cnt(l, Feedback.non_green(w, s)), 1n, hng1)),
          KU.sub_zero_of_le(1n, KU.prev_ng(l, u, w, s), h1))
      Equal.trans(Feedback.Color,
        KU.nth_col(u, Feedback.feedback(w, s)),
        KU.col_formula(KU.nth(u, w), KU.nth(u, s),
          Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                  KU.prev_ng(KU.nth(u, w), u, w, s))),
        Feedback.Gray{},
        KU.nth_feedback(u, w, s, hu, hus),
        Equal.trans(Feedback.Color,
          KU.col_formula(KU.nth(u, w), KU.nth(u, s),
            Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                    KU.prev_ng(KU.nth(u, w), u, w, s))),
          Feedback.Bool.case(Feedback.Color,
            Nat.is_lt(0n, Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                                  KU.prev_ng(KU.nth(u, w), u, w, s))),
            Feedback.Yellow{}, Feedback.Gray{}),
          Feedback.Gray{},
          Equal.cong(Bool, Feedback.Color,
            b => Feedback.Bool.case(Feedback.Color, b, Feedback.Green{},
                   Feedback.Bool.case(Feedback.Color,
                     Nat.is_lt(0n, Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                                           KU.prev_ng(KU.nth(u, w), u, w, s))),
                     Feedback.Yellow{}, Feedback.Gray{})),
            Nat.is_eq(KU.nth(u, w), KU.nth(u, s)), False{}, hws_ne),
          Equal.cong(Nat, Feedback.Color,
            n => Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, n),
                   Feedback.Yellow{}, Feedback.Gray{}),
            Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                    KU.prev_ng(KU.nth(u, w), u, w, s)),
            0n, hsub0)))
    case False{}:
      +hnb = Equal.sym(Bool, False{}, KU.occurs_before(l, u, w), ebf)
      +hpv0 = KU.prev_ng_zero_of_no_before(l, u, w, s, hnb)
      +hsub1 : {Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                        KU.prev_ng(KU.nth(u, w), u, w, s)) == 1n : Nat} =
        Equal.trans(Nat,
          Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                  KU.prev_ng(KU.nth(u, w), u, w, s)),
          Nat.sub(KU.cnt(l, Feedback.non_green(w, s)), KU.prev_ng(l, u, w, s)), 1n,
          Equal.cong(Nat, Nat,
            z => Nat.sub(KU.cnt(z, Feedback.non_green(w, s)), KU.prev_ng(z, u, w, s)),
            KU.nth(u, w), l, hwu),
          Equal.trans(Nat,
            Nat.sub(KU.cnt(l, Feedback.non_green(w, s)), KU.prev_ng(l, u, w, s)),
            Nat.sub(1n, 0n), 1n,
            Equal.trans(Nat,
              Nat.sub(KU.cnt(l, Feedback.non_green(w, s)), KU.prev_ng(l, u, w, s)),
              Nat.sub(1n, KU.prev_ng(l, u, w, s)),
              Nat.sub(1n, 0n),
              Equal.cong(Nat, Nat, z => Nat.sub(z, KU.prev_ng(l, u, w, s)),
                KU.cnt(l, Feedback.non_green(w, s)), 1n, hng1),
              Equal.cong(Nat, Nat, z => Nat.sub(1n, z),
                KU.prev_ng(l, u, w, s), 0n, hpv0)),
            {==}))
      Equal.trans(Feedback.Color,
        KU.nth_col(u, Feedback.feedback(w, s)),
        KU.col_formula(KU.nth(u, w), KU.nth(u, s),
          Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                  KU.prev_ng(KU.nth(u, w), u, w, s))),
        Feedback.Yellow{},
        KU.nth_feedback(u, w, s, hu, hus),
        Equal.trans(Feedback.Color,
          KU.col_formula(KU.nth(u, w), KU.nth(u, s),
            Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                    KU.prev_ng(KU.nth(u, w), u, w, s))),
          Feedback.Bool.case(Feedback.Color,
            Nat.is_lt(0n, Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                                  KU.prev_ng(KU.nth(u, w), u, w, s))),
            Feedback.Yellow{}, Feedback.Gray{}),
          Feedback.Yellow{},
          Equal.cong(Bool, Feedback.Color,
            b => Feedback.Bool.case(Feedback.Color, b, Feedback.Green{},
                   Feedback.Bool.case(Feedback.Color,
                     Nat.is_lt(0n, Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                                           KU.prev_ng(KU.nth(u, w), u, w, s))),
                     Feedback.Yellow{}, Feedback.Gray{})),
            Nat.is_eq(KU.nth(u, w), KU.nth(u, s)), False{}, hws_ne),
          Equal.cong(Nat, Feedback.Color,
            n => Feedback.Bool.case(Feedback.Color, Nat.is_lt(0n, n),
                   Feedback.Yellow{}, Feedback.Gray{}),
            Nat.sub(KU.cnt(KU.nth(u, w), Feedback.non_green(w, s)),
                    KU.prev_ng(KU.nth(u, w), u, w, s)),
            1n, hsub1)))

def KU.exact1_no_green(+u: Nat, +l: Nat, +w: +List<Nat>, +s: +List<Nat>,
    +hu: {Nat.is_lt(u, List.length(&2, Nat, w)) == True{} : Bool},
    +hl: {List.length(&2, Nat, w) == List.length(&2, Nat, s) : Nat},
    +hc1: {KU.cnt(l, s) == 1n : Nat},
    +hgc0: {KU.gc(l, w, s) == 0n : Nat},
    +hwu: {KU.nth(u, w) == l : Nat},
    +hsu_ne: {Nat.is_eq(KU.nth(u, s), l) == False{} : Bool}) ->
  {KU.nth_col(u, Feedback.feedback(w, s))
   == Feedback.Bool.case(Feedback.Color, KU.occurs_before(l, u, w),
        Feedback.Gray{}, Feedback.Yellow{}) : Feedback.Color}:
  +hus : {Nat.is_lt(u, List.length(&2, Nat, s)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(u, List.length(&2, Nat, s)),
      Nat.is_lt(u, List.length(&2, Nat, w)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(u, z),
        List.length(&2, Nat, s), List.length(&2, Nat, w),
        Equal.sym(Nat, List.length(&2, Nat, w), List.length(&2, Nat, s), hl)), hu)
  +hws_ne : {Nat.is_eq(KU.nth(u, w), KU.nth(u, s)) == False{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(KU.nth(u, w), KU.nth(u, s)),
      Nat.is_eq(KU.nth(u, s), l), False{},
      Equal.trans(Bool, Nat.is_eq(KU.nth(u, w), KU.nth(u, s)),
        Nat.is_eq(l, KU.nth(u, s)), Nat.is_eq(KU.nth(u, s), l),
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, KU.nth(u, s)), KU.nth(u, w), l, hwu),
        KU.nat_eq_sym(l, KU.nth(u, s))),
      hsu_ne)
  +hng1 : {KU.cnt(l, Feedback.non_green(w, s)) == 1n : Nat} =
    Equal.trans(Nat, KU.cnt(l, Feedback.non_green(w, s)),
      Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))), 1n,
      Equal.sym(Nat,
        Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))),
        KU.cnt(l, Feedback.non_green(w, s)),
        Equal.cong(Nat, Nat, z => Nat.add(z, KU.cnt(l, Feedback.non_green(w, s))),
          KU.gc(l, w, s), 0n, hgc0)),
      Equal.trans(Nat,
        Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))),
        KU.cnt(l, s), 1n,
        Equal.trans(Nat,
          Nat.add(KU.gc(l, w, s), KU.cnt(l, Feedback.non_green(w, s))),
          KU.c_pair(l, w, s), KU.cnt(l, s),
          KU.cnt_non_green_add(l, w, s), KU.c_pair_eq_cnt(l, w, s, hl)),
        hc1))
  KU.exact1_no_green_go(u, l, w, s, KU.occurs_before(l, u, w), {==},
    hu, hus, hl, hgc0, hwu, hws_ne, hng1)




# ---------------------------------------------------------------------------
# Section 2c: Slot updates, cover extension, and per-letter tuple covers
# ---------------------------------------------------------------------------

def KU.mem_nat(+x: Nat, +xs: +List<Nat>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+h, +t}:
      Bool.or(Nat.is_eq(x, h), KU.mem_nat(x, t))

def KU.nat_nodup(+xs: +List<Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(Bool.not(KU.mem_nat(h, t)), KU.nat_nodup(t))

def KU.all_lt5(+xs: +List<Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(Nat.is_lt(h, 5n), KU.all_lt5(t))

def KU.all_len5(+S: +List<+List<Nat>>) -> Bool:
  match S:
    case Nil{}:
      True{}
    case Con{+s, +t}:
      Bool.and(Nat.is_eq(List.length(&2, Nat, s), 5n), KU.all_len5(t))

def KU.all_len5_of_all_word5(+S: +List<+List<Nat>>,
    +h: {KU.all_word5(S) == True{} : Bool}) ->
  {KU.all_len5(S) == True{} : Bool}:
  match S:
    case Nil{}:
      {==}
    case Con{+s, +t}:
      +hs = Logic.Proof.and_true_l(KU.word5_ok(s), KU.all_word5(t), h)
      +ht = Logic.Proof.and_true_r(KU.word5_ok(s), KU.all_word5(t), h)
      +el = KU.word5_len(s, hs)
      Logic.Proof.and_intro(
        Nat.is_eq(List.length(&2, Nat, s), 5n),
        KU.all_len5(t),
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 5n), List.length(&2, Nat, s), 5n, el),
        KU.all_len5_of_all_word5(t, ht))

def KU.len5_of_mem(+s: +List<Nat>, +S: +List<+List<Nat>>,
    +hS: {KU.all_len5(S) == True{} : Bool},
    +hm: {KU.mem_word(s, S) == True{} : Bool}) ->
  {List.length(&2, Nat, s) == 5n : Nat}:
  match S:
    case Nil{}:
      Empty.absurd({List.length(&2, Nat, s) == 5n : Nat},
        Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      +hlh = Logic.Proof.and_true_l(Nat.is_eq(List.length(&2, Nat, h), 5n),
               KU.all_len5(t), hS)
      +hlt = Logic.Proof.and_true_r(Nat.is_eq(List.length(&2, Nat, h), 5n),
               KU.all_len5(t), hS)
      KU.or_elim({List.length(&2, Nat, s) == 5n : Nat},
        Feedback.word_eq(s, h), KU.mem_word(s, t), hm,
        hsh =>
          +esh = CoverList.Cover.word_eq_true(s, h, hsh)
          Equal.trans(Nat, List.length(&2, Nat, s), List.length(&2, Nat, h), 5n,
            Equal.cong(+List<Nat>, Nat, z => List.length(&2, Nat, z), s, h, esh),
            NatProof.NatPrf.is_eq_true(List.length(&2, Nat, h), 5n, hlh)),
        ht => KU.len5_of_mem(s, t, hlt, ht))

# Replace position `i` of a feedback list with color `c`.
def KU.set_pos(+i: Nat, +c: Feedback.Color, +fb: +List<Feedback.Color>) ->
  +List<Feedback.Color>:
  match i fb:
    case 0n Con{_, t}:
      c <> t
    case 1n+p Con{h, t}:
      h <> KU.set_pos(p, c, t)
    case _ Nil{}:
      Nil{}

def KU.set_pos_len(+i: Nat, +c: Feedback.Color, +fb: +List<Feedback.Color>) ->
  {List.length(&2, Feedback.Color, KU.set_pos(i, c, fb))
   == List.length(&2, Feedback.Color, fb) : Nat}:
  match i fb:
    case 0n Con{_, _}:
      {==}
    case 1n+p Con{_, +t}:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, Feedback.Color, KU.set_pos(p, c, t)),
        List.length(&2, Feedback.Color, t),
        KU.set_pos_len(p, c, t))
    case 0n Nil{}:
      {==}
    case 1n+_ Nil{}:
      {==}

def KU.nth_col_set_pos_same(+i: Nat, +c: Feedback.Color, +fb: +List<Feedback.Color>,
    +hi: {Nat.is_lt(i, List.length(&2, Feedback.Color, fb)) == True{} : Bool}) ->
  {KU.nth_col(i, KU.set_pos(i, c, fb)) == c : Feedback.Color}:
  match i fb:
    case 0n Con{_, _}:
      {==}
    case 1n+p Con{_, +t}:
      KU.nth_col_set_pos_same(p, c, t, hi)
    case _ Nil{}:
      Empty.absurd({KU.nth_col(i, KU.set_pos(i, c, Nil{})) == c : Feedback.Color},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{},
            Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, KU.nat_lt_zero_false(i)), hi)))

def KU.nth_col_set_pos_diff(+i: Nat, +j: Nat, +c: Feedback.Color,
    +fb: +List<Feedback.Color>,
    +hne: {Nat.is_eq(j, i) == False{} : Bool}) ->
  {KU.nth_col(j, KU.set_pos(i, c, fb)) == KU.nth_col(j, fb) : Feedback.Color}:
  match i j fb:
    case 0n 0n _:
      Empty.absurd({KU.nth_col(0n, KU.set_pos(0n, c, fb)) == KU.nth_col(0n, fb) : Feedback.Color},
        Logic.Proof.true_ne_false(hne))
    case 0n 1n+_ Con{_, _}:
      {==}
    case 1n+_ 0n Con{_, _}:
      {==}
    case 1n+ip 1n+jp Con{_, +t}:
      KU.nth_col_set_pos_diff(ip, jp, c, t, hne)
    case 0n 1n+_ Nil{}:
      {==}
    case 1n+_ 0n Nil{}:
      {==}
    case 1n+_ 1n+_ Nil{}:
      {==}

def KU.apply_assign(+ps: +List<Nat>, +cs: +List<Feedback.Color>,
    +fb: +List<Feedback.Color>) -> +List<Feedback.Color>:
  match ps cs:
    case Con{i, pt} Con{c, ct}:
      KU.apply_assign(pt, ct, KU.set_pos(i, c, fb))
    case _ _:
      fb

def KU.apply_assign_len(+ps: +List<Nat>, +cs: +List<Feedback.Color>,
    +fb: +List<Feedback.Color>) ->
  {List.length(&2, Feedback.Color, KU.apply_assign(ps, cs, fb))
   == List.length(&2, Feedback.Color, fb) : Nat}:
  match ps cs:
    case Con{+i, +pt} Con{+c, +ct}:
      Equal.trans(Nat,
        List.length(&2, Feedback.Color, KU.apply_assign(pt, ct, KU.set_pos(i, c, fb))),
        List.length(&2, Feedback.Color, KU.set_pos(i, c, fb)),
        List.length(&2, Feedback.Color, fb),
        KU.apply_assign_len(pt, ct, KU.set_pos(i, c, fb)),
        KU.set_pos_len(i, c, fb))
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}

def KU.apply_assign_outside(+ps: +List<Nat>, +cs: +List<Feedback.Color>,
    +fb: +List<Feedback.Color>, +j: Nat,
    +hnot: {KU.mem_nat(j, ps) == False{} : Bool}) ->
  {KU.nth_col(j, KU.apply_assign(ps, cs, fb)) == KU.nth_col(j, fb) : Feedback.Color}:
  match ps cs:
    case Con{+i, +pt} Con{+c, +ct}:
      +hne = KU.or_false_l(Nat.is_eq(j, i), KU.mem_nat(j, pt), hnot)
      +hnt = KU.or_false_r(Nat.is_eq(j, i), KU.mem_nat(j, pt), hnot)
      Equal.trans(Feedback.Color,
        KU.nth_col(j, KU.apply_assign(pt, ct, KU.set_pos(i, c, fb))),
        KU.nth_col(j, KU.set_pos(i, c, fb)),
        KU.nth_col(j, fb),
        KU.apply_assign_outside(pt, ct, KU.set_pos(i, c, fb), j, hnt),
        KU.nth_col_set_pos_diff(i, j, c, fb, hne))
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}

# Extract the colors at positions `ps` from `fb`.
def KU.extract_cols(+ps: +List<Nat>, +fb: +List<Feedback.Color>) ->
  +List<Feedback.Color>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+i, +pt}:
      KU.nth_col(i, fb) <> KU.extract_cols(pt, fb)

def KU.apply_extract_inside_go(+i: Nat, +pt: +List<Nat>,
    +fb_ref: +List<Feedback.Color>, +fb: +List<Feedback.Color>, +j: Nat, b: Bool,
    +eb: {b == Nat.is_eq(j, i) : Bool},
    +hni: {KU.mem_nat(i, pt) == False{} : Bool},
    +hi: {Nat.is_lt(i, List.length(&2, Feedback.Color, fb)) == True{} : Bool},
    +hm: {Bool.or(Nat.is_eq(j, i), KU.mem_nat(j, pt)) == True{} : Bool},
    ih: {KU.mem_nat(j, pt) == True{} : Bool} ->
        {KU.nth_col(j, KU.apply_assign(pt, KU.extract_cols(pt, fb_ref),
           KU.set_pos(i, KU.nth_col(i, fb_ref), fb)))
         == KU.nth_col(j, fb_ref) : Feedback.Color}) ->
  {KU.nth_col(j, KU.apply_assign(pt, KU.extract_cols(pt, fb_ref),
     KU.set_pos(i, KU.nth_col(i, fb_ref), fb)))
   == KU.nth_col(j, fb_ref) : Feedback.Color}:
  match b:
    case True{}:
      +eji : {j == i : Nat} =
        NatProof.NatPrf.is_eq_true(j, i, Equal.sym(Bool, True{}, Nat.is_eq(j, i), eb))
      +hnj : {KU.mem_nat(j, pt) == False{} : Bool} =
        Equal.trans(Bool, KU.mem_nat(j, pt), KU.mem_nat(i, pt), False{},
          Equal.cong(Nat, Bool, z => KU.mem_nat(z, pt), j, i, eji), hni)
      Equal.trans(Feedback.Color,
        KU.nth_col(j, KU.apply_assign(pt, KU.extract_cols(pt, fb_ref),
          KU.set_pos(i, KU.nth_col(i, fb_ref), fb))),
        KU.nth_col(j, KU.set_pos(i, KU.nth_col(i, fb_ref), fb)),
        KU.nth_col(j, fb_ref),
        KU.apply_assign_outside(pt, KU.extract_cols(pt, fb_ref),
          KU.set_pos(i, KU.nth_col(i, fb_ref), fb), j, hnj),
        Equal.trans(Feedback.Color,
          KU.nth_col(j, KU.set_pos(i, KU.nth_col(i, fb_ref), fb)),
          KU.nth_col(i, KU.set_pos(i, KU.nth_col(i, fb_ref), fb)),
          KU.nth_col(j, fb_ref),
          Equal.cong(Nat, Feedback.Color,
            z => KU.nth_col(z, KU.set_pos(i, KU.nth_col(i, fb_ref), fb)), j, i, eji),
          Equal.trans(Feedback.Color,
            KU.nth_col(i, KU.set_pos(i, KU.nth_col(i, fb_ref), fb)),
            KU.nth_col(i, fb_ref),
            KU.nth_col(j, fb_ref),
            KU.nth_col_set_pos_same(i, KU.nth_col(i, fb_ref), fb, hi),
            Equal.cong(Nat, Feedback.Color, z => KU.nth_col(z, fb_ref), i, j,
              Equal.sym(Nat, j, i, eji)))))
    case False{}:
      +hf : {Nat.is_eq(j, i) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_eq(j, i), eb)
      +hmt : {KU.mem_nat(j, pt) == True{} : Bool} =
        Equal.trans(Bool, KU.mem_nat(j, pt),
          Bool.or(Nat.is_eq(j, i), KU.mem_nat(j, pt)), True{},
          Equal.cong(Bool, Bool, x => Bool.or(x, KU.mem_nat(j, pt)),
            False{}, Nat.is_eq(j, i), eb), hm)
      ih(hmt)

def KU.apply_extract_inside(+ps: +List<Nat>, +fb_ref: +List<Feedback.Color>,
    +fb: +List<Feedback.Color>, +j: Nat,
    +hnd: {KU.nat_nodup(ps) == True{} : Bool},
    +hlt: {KU.all_lt5(ps) == True{} : Bool},
    +hlen: {List.length(&2, Feedback.Color, fb) == 5n : Nat},
    +hm: {KU.mem_nat(j, ps) == True{} : Bool}) ->
  {KU.nth_col(j, KU.apply_assign(ps, KU.extract_cols(ps, fb_ref), fb))
   == KU.nth_col(j, fb_ref) : Feedback.Color}:
  match ps:
    case Nil{}:
      Empty.absurd(
        {KU.nth_col(j, fb) == KU.nth_col(j, fb_ref) : Feedback.Color},
        Logic.Proof.false_ne_true(hm))
    case Con{+i, +pt}:
      +hni = KU.not_true_eq_false(KU.mem_nat(i, pt),
               Logic.Proof.and_true_l(Bool.not(KU.mem_nat(i, pt)), KU.nat_nodup(pt), hnd))
      +hndt = Logic.Proof.and_true_r(Bool.not(KU.mem_nat(i, pt)), KU.nat_nodup(pt), hnd)
      +hi5 = Logic.Proof.and_true_l(Nat.is_lt(i, 5n), KU.all_lt5(pt), hlt)
      +hltt = Logic.Proof.and_true_r(Nat.is_lt(i, 5n), KU.all_lt5(pt), hlt)
      +hi : {Nat.is_lt(i, List.length(&2, Feedback.Color, fb)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(i, List.length(&2, Feedback.Color, fb)),
          Nat.is_lt(i, 5n), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(i, z),
            List.length(&2, Feedback.Color, fb), 5n, hlen), hi5)
      +hlen2 : {List.length(&2, Feedback.Color, KU.set_pos(i, KU.nth_col(i, fb_ref), fb))
                == 5n : Nat} =
        Equal.trans(Nat,
          List.length(&2, Feedback.Color, KU.set_pos(i, KU.nth_col(i, fb_ref), fb)),
          List.length(&2, Feedback.Color, fb), 5n,
          KU.set_pos_len(i, KU.nth_col(i, fb_ref), fb), hlen)
      KU.apply_extract_inside_go(i, pt, fb_ref, fb, j, Nat.is_eq(j, i), {==},
        hni, hi, hm,
        hmt => KU.apply_extract_inside(pt, fb_ref,
                 KU.set_pos(i, KU.nth_col(i, fb_ref), fb), j, hndt, hltt, hlen2, hmt))

# --- Cover extension: apply every tuple `t in T` to every `u in U` ---

def KU.apply_all(+ps: +List<Nat>, +T: +List<+List<Feedback.Color>>,
    +u: +List<Feedback.Color>) -> +List<+List<Feedback.Color>>:
  match T:
    case Nil{}:
      Nil{}
    case Con{+t, +tr}:
      KU.apply_assign(ps, t, u) <> KU.apply_all(ps, tr, u)

def KU.extend_cover(+ps: +List<Nat>, +T: +List<+List<Feedback.Color>>,
    +U: +List<+List<Feedback.Color>>) -> +List<+List<Feedback.Color>>:
  match U:
    case Nil{}:
      Nil{}
    case Con{+u, +ur}:
      List.append(&2, +List<Feedback.Color>,
        KU.apply_all(ps, T, u), KU.extend_cover(ps, T, ur))

def KU.apply_all_len(+ps: +List<Nat>, +T: +List<+List<Feedback.Color>>,
    +u: +List<Feedback.Color>) ->
  {List.length(&2, +List<Feedback.Color>, KU.apply_all(ps, T, u))
   == List.length(&2, +List<Feedback.Color>, T) : Nat}:
  match T:
    case Nil{}:
      {==}
    case Con{+t, +tr}:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, +List<Feedback.Color>, KU.apply_all(ps, tr, u)),
        List.length(&2, +List<Feedback.Color>, tr),
        KU.apply_all_len(ps, tr, u))

def KU.extend_cover_len(+ps: +List<Nat>, +T: +List<+List<Feedback.Color>>,
    +U: +List<+List<Feedback.Color>>) ->
  {List.length(&2, +List<Feedback.Color>, KU.extend_cover(ps, T, U))
   == Nat.mul(List.length(&2, +List<Feedback.Color>, U),
              List.length(&2, +List<Feedback.Color>, T)) : Nat}:
  match U:
    case Nil{}:
      {==}
    case Con{+u, +ur}:
      Equal.trans(Nat,
        List.length(&2, +List<Feedback.Color>,
          List.append(&2, +List<Feedback.Color>,
            KU.apply_all(ps, T, u), KU.extend_cover(ps, T, ur))),
        Nat.add(List.length(&2, +List<Feedback.Color>, KU.apply_all(ps, T, u)),
                List.length(&2, +List<Feedback.Color>, KU.extend_cover(ps, T, ur))),
        Nat.add(List.length(&2, +List<Feedback.Color>, T),
                Nat.mul(List.length(&2, +List<Feedback.Color>, ur),
                        List.length(&2, +List<Feedback.Color>, T))),
        KU.fb_len_append(KU.apply_all(ps, T, u), KU.extend_cover(ps, T, ur)),
        Equal.trans(Nat,
          Nat.add(List.length(&2, +List<Feedback.Color>, KU.apply_all(ps, T, u)),
                  List.length(&2, +List<Feedback.Color>, KU.extend_cover(ps, T, ur))),
          Nat.add(List.length(&2, +List<Feedback.Color>, T),
                  List.length(&2, +List<Feedback.Color>, KU.extend_cover(ps, T, ur))),
          Nat.add(List.length(&2, +List<Feedback.Color>, T),
                  Nat.mul(List.length(&2, +List<Feedback.Color>, ur),
                          List.length(&2, +List<Feedback.Color>, T))),
          Equal.cong(Nat, Nat,
            z => Nat.add(z, List.length(&2, +List<Feedback.Color>, KU.extend_cover(ps, T, ur))),
            List.length(&2, +List<Feedback.Color>, KU.apply_all(ps, T, u)),
            List.length(&2, +List<Feedback.Color>, T),
            KU.apply_all_len(ps, T, u)),
          Equal.cong(Nat, Nat,
            z => Nat.add(List.length(&2, +List<Feedback.Color>, T), z),
            List.length(&2, +List<Feedback.Color>, KU.extend_cover(ps, T, ur)),
            Nat.mul(List.length(&2, +List<Feedback.Color>, ur),
                    List.length(&2, +List<Feedback.Color>, T)),
            KU.extend_cover_len(ps, T, ur))))

def KU.mem_apply_all(+ps: +List<Nat>, +t: +List<Feedback.Color>,
    +T: +List<+List<Feedback.Color>>, +u: +List<Feedback.Color>,
    +ht: {KU.mem_fb(t, T) == True{} : Bool}) ->
  {KU.mem_fb(KU.apply_assign(ps, t, u), KU.apply_all(ps, T, u)) == True{} : Bool}:
  match T:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(ht))
    case Con{+h, +tr}:
      KU.or_elim(
        {Bool.or(Feedback.feedback_eq(KU.apply_assign(ps, t, u), KU.apply_assign(ps, h, u)),
                 KU.mem_fb(KU.apply_assign(ps, t, u), KU.apply_all(ps, tr, u))) == True{} : Bool},
        Feedback.feedback_eq(t, h), KU.mem_fb(t, tr), ht,
        hth =>
          +eth = KU.feedback_eq_true(t, h, hth)
          +ea : {Feedback.feedback_eq(KU.apply_assign(ps, t, u), KU.apply_assign(ps, h, u))
                 == True{} : Bool} =
            Equal.trans(Bool,
              Feedback.feedback_eq(KU.apply_assign(ps, t, u), KU.apply_assign(ps, h, u)),
              Feedback.feedback_eq(KU.apply_assign(ps, h, u), KU.apply_assign(ps, h, u)),
              True{},
              Equal.cong(+List<Feedback.Color>, Bool,
                z => Feedback.feedback_eq(KU.apply_assign(ps, z, u), KU.apply_assign(ps, h, u)),
                t, h, eth),
              KU.feedback_eq_refl(KU.apply_assign(ps, h, u)))
          KU.or_l(Feedback.feedback_eq(KU.apply_assign(ps, t, u), KU.apply_assign(ps, h, u)),
            KU.mem_fb(KU.apply_assign(ps, t, u), KU.apply_all(ps, tr, u)), ea),
        htr =>
          KU.or_r(Feedback.feedback_eq(KU.apply_assign(ps, t, u), KU.apply_assign(ps, h, u)),
            KU.mem_fb(KU.apply_assign(ps, t, u), KU.apply_all(ps, tr, u)),
            KU.mem_apply_all(ps, t, tr, u, htr)))

def KU.mem_extend_cover(+ps: +List<Nat>, +t: +List<Feedback.Color>,
    +T: +List<+List<Feedback.Color>>, +u: +List<Feedback.Color>,
    +U: +List<+List<Feedback.Color>>,
    +ht: {KU.mem_fb(t, T) == True{} : Bool},
    +hu: {KU.mem_fb(u, U) == True{} : Bool}) ->
  {KU.mem_fb(KU.apply_assign(ps, t, u), KU.extend_cover(ps, T, U)) == True{} : Bool}:
  match U:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hu))
    case Con{+uh, +ur}:
      KU.or_elim(
        {KU.mem_fb(KU.apply_assign(ps, t, u),
           List.append(&2, +List<Feedback.Color>,
             KU.apply_all(ps, T, uh), KU.extend_cover(ps, T, ur))) == True{} : Bool},
        Feedback.feedback_eq(u, uh), KU.mem_fb(u, ur), hu,
        huh =>
          +euh = KU.feedback_eq_true(u, uh, huh)
          +hm0 : {KU.mem_fb(KU.apply_assign(ps, t, u), KU.apply_all(ps, T, uh))
                  == True{} : Bool} =
            Equal.trans(Bool,
              KU.mem_fb(KU.apply_assign(ps, t, u), KU.apply_all(ps, T, uh)),
              KU.mem_fb(KU.apply_assign(ps, t, uh), KU.apply_all(ps, T, uh)),
              True{},
              Equal.cong(+List<Feedback.Color>, Bool,
                z => KU.mem_fb(KU.apply_assign(ps, t, z), KU.apply_all(ps, T, uh)),
                u, uh, euh),
              KU.mem_apply_all(ps, t, T, uh, ht))
          KU.mem_fb_append_l(KU.apply_assign(ps, t, u),
            KU.apply_all(ps, T, uh), KU.extend_cover(ps, T, ur), hm0),
        hur =>
          KU.mem_fb_append_r(KU.apply_assign(ps, t, u),
            KU.apply_all(ps, T, uh), KU.extend_cover(ps, T, ur),
            KU.mem_extend_cover(ps, t, T, u, ur, ht, hur)))

# --- Product of `KU.pfct_at` over a list of positions ---

def KU.prod_pfct(+w: +List<Nat>, +ps: +List<Nat>, +S: +List<+List<Nat>>) -> Nat:
  match ps:
    case Nil{}:
      1n
    case Con{+i, +pt}:
      Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S))

def KU.fac3_ge1(g: Bool, y: Bool, r: Bool) ->
  {Nat.is_le(1n, KU.fac3(g, y, r)) == True{} : Bool}:
  match g y r:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case False{} True{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def KU.pfct_ge1(+i: Nat, +l: Nat, +cls: KU.Cls, +S: +List<+List<Nat>>) ->
  {Nat.is_le(1n, KU.pfct(i, l, cls, S)) == True{} : Bool}:
  match cls:
    case CUniq{}:
      KU.fac3_ge1(KU.has_at(i, l, S), KU.has_else(i, l, S), KU.has_absent(l, S))
    case CFirst{}:
      KU.fac3_ge1(KU.has_at(i, l, S), KU.has_else(i, l, S),
        Bool.and(KU.has_not_at(i, l, S),
          Bool.or(KU.has_absent(l, S), KU.has_dup(l, S))))
    case CLater{}:
      KU.fac3_ge1(KU.has_at(i, l, S), KU.has_dup_else(i, l, S), KU.has_not_at(i, l, S))

def KU.prod_pfct_ge1(+w: +List<Nat>, +ps: +List<Nat>, +S: +List<+List<Nat>>) ->
  {Nat.is_le(1n, KU.prod_pfct(w, ps, S)) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+i, +pt}:
      +h1 = KU.pfct_ge1(i, KU.nth(i, w), KU.cls_of(w, i), S)
      +h2 = KU.prod_pfct_ge1(w, pt, S)
      NatProof.Nat.is_le_eq_l(
        Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S)),
        Nat.mul(1n, 1n), 1n, {==},
        NatProof.Nat.is_le_trans(
          Nat.mul(1n, 1n),
          Nat.mul(KU.pfct_at(w, i, S), 1n),
          Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S)),
          CB.CB.is_le_mul_l(1n, KU.pfct_at(w, i, S), 1n, h1),
          CB.CB.is_le_mul_r(1n, KU.prod_pfct(w, pt, S), KU.pfct_at(w, i, S), h2)))

def KU.fac3_ge2_gy(g: Bool, y: Bool, r: Bool,
    +hg: {g == True{} : Bool}, +hy: {y == True{} : Bool}) ->
  {Nat.is_le(2n, KU.fac3(g, y, r)) == True{} : Bool}:
  match g y r:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case False{} _ _:
      Empty.absurd({Nat.is_le(2n, KU.fac3(False{}, y, r)) == True{} : Bool},
        Logic.Proof.false_ne_true(hg))
    case True{} False{} _:
      Empty.absurd({Nat.is_le(2n, KU.fac3(True{}, False{}, r)) == True{} : Bool},
        Logic.Proof.false_ne_true(hy))

def KU.fac3_ge2_gr(g: Bool, y: Bool, r: Bool,
    +hg: {g == True{} : Bool}, +hr: {r == True{} : Bool}) ->
  {Nat.is_le(2n, KU.fac3(g, y, r)) == True{} : Bool}:
  match g y r:
    case True{} True{} True{}:
      {==}
    case True{} False{} True{}:
      {==}
    case False{} _ _:
      Empty.absurd({Nat.is_le(2n, KU.fac3(False{}, y, r)) == True{} : Bool},
        Logic.Proof.false_ne_true(hg))
    case True{} _ False{}:
      Empty.absurd({Nat.is_le(2n, KU.fac3(True{}, y, False{})) == True{} : Bool},
        Logic.Proof.false_ne_true(hr))

def KU.pfct_ge2_of_at_else_notat(+i: Nat, +l: Nat, +cls: KU.Cls,
    +S: +List<+List<Nat>>,
    +ha: {KU.has_at(i, l, S) == True{} : Bool},
    +he: {KU.has_else(i, l, S) == True{} : Bool},
    +hn: {KU.has_not_at(i, l, S) == True{} : Bool}) ->
  {Nat.is_le(2n, KU.pfct(i, l, cls, S)) == True{} : Bool}:
  match cls:
    case CUniq{}:
      KU.fac3_ge2_gy(KU.has_at(i, l, S), KU.has_else(i, l, S),
        KU.has_absent(l, S), ha, he)
    case CFirst{}:
      KU.fac3_ge2_gy(KU.has_at(i, l, S), KU.has_else(i, l, S),
        Bool.and(KU.has_not_at(i, l, S),
          Bool.or(KU.has_absent(l, S), KU.has_dup(l, S))), ha, he)
    case CLater{}:
      KU.fac3_ge2_gr(KU.has_at(i, l, S), KU.has_dup_else(i, l, S),
        KU.has_not_at(i, l, S), ha, hn)

# --- Cartesian product for the normal case ---

def KU.cart_step(+cs: +List<Feedback.Color>, +ts: +List<+List<Feedback.Color>>) ->
  +List<+List<Feedback.Color>>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{+c, +cr}:
      List.append(&2, +List<Feedback.Color>,
        KU.cons_all(c, ts), KU.cart_step(cr, ts))

def KU.cart_pos(+w: +List<Nat>, +ps: +List<Nat>, +S: +List<+List<Nat>>) ->
  +List<+List<Feedback.Color>>:
  match ps:
    case Nil{}:
      Nil{} <> Nil{}
    case Con{+i, +pt}:
      KU.cart_step(KU.pos_colors(w, i, S), KU.cart_pos(w, pt, S))

def KU.cart_step_len(+cs: +List<Feedback.Color>, +ts: +List<+List<Feedback.Color>>) ->
  {List.length(&2, +List<Feedback.Color>, KU.cart_step(cs, ts))
   == Nat.mul(List.length(&2, Feedback.Color, cs),
              List.length(&2, +List<Feedback.Color>, ts)) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +cr}:
      Equal.trans(Nat,
        List.length(&2, +List<Feedback.Color>,
          List.append(&2, +List<Feedback.Color>, KU.cons_all(c, ts), KU.cart_step(cr, ts))),
        Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(c, ts)),
                List.length(&2, +List<Feedback.Color>, KU.cart_step(cr, ts))),
        Nat.add(List.length(&2, +List<Feedback.Color>, ts),
                Nat.mul(List.length(&2, Feedback.Color, cr),
                        List.length(&2, +List<Feedback.Color>, ts))),
        KU.fb_len_append(KU.cons_all(c, ts), KU.cart_step(cr, ts)),
        Equal.trans(Nat,
          Nat.add(List.length(&2, +List<Feedback.Color>, KU.cons_all(c, ts)),
                  List.length(&2, +List<Feedback.Color>, KU.cart_step(cr, ts))),
          Nat.add(List.length(&2, +List<Feedback.Color>, ts),
                  List.length(&2, +List<Feedback.Color>, KU.cart_step(cr, ts))),
          Nat.add(List.length(&2, +List<Feedback.Color>, ts),
                  Nat.mul(List.length(&2, Feedback.Color, cr),
                          List.length(&2, +List<Feedback.Color>, ts))),
          Equal.cong(Nat, Nat,
            z => Nat.add(z, List.length(&2, +List<Feedback.Color>, KU.cart_step(cr, ts))),
            List.length(&2, +List<Feedback.Color>, KU.cons_all(c, ts)),
            List.length(&2, +List<Feedback.Color>, ts),
            KU.cons_all_len(c, ts)),
          Equal.cong(Nat, Nat,
            z => Nat.add(List.length(&2, +List<Feedback.Color>, ts), z),
            List.length(&2, +List<Feedback.Color>, KU.cart_step(cr, ts)),
            Nat.mul(List.length(&2, Feedback.Color, cr),
                    List.length(&2, +List<Feedback.Color>, ts)),
            KU.cart_step_len(cr, ts))))

def KU.cart_pos_len_le(+w: +List<Nat>, +ps: +List<Nat>, +S: +List<+List<Nat>>) ->
  {Nat.is_le(List.length(&2, +List<Feedback.Color>, KU.cart_pos(w, ps, S)),
             KU.prod_pfct(w, ps, S)) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+i, +pt}:
      +h1 : {Nat.is_le(List.length(&2, Feedback.Color, KU.pos_colors(w, i, S)),
                       KU.pfct_at(w, i, S)) == True{} : Bool} =
        KU.pos_colors_len_le(i, KU.nth(i, w), KU.cls_of(w, i), S)
      +h2 : {Nat.is_le(List.length(&2, +List<Feedback.Color>, KU.cart_pos(w, pt, S)),
                       KU.prod_pfct(w, pt, S)) == True{} : Bool} =
        KU.cart_pos_len_le(w, pt, S)
      +hmul : {Nat.is_le(
                 Nat.mul(List.length(&2, Feedback.Color, KU.pos_colors(w, i, S)),
                         List.length(&2, +List<Feedback.Color>, KU.cart_pos(w, pt, S))),
                 Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(
          Nat.mul(List.length(&2, Feedback.Color, KU.pos_colors(w, i, S)),
                  List.length(&2, +List<Feedback.Color>, KU.cart_pos(w, pt, S))),
          Nat.mul(KU.pfct_at(w, i, S),
                  List.length(&2, +List<Feedback.Color>, KU.cart_pos(w, pt, S))),
          Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S)),
          CB.CB.is_le_mul_l(
            List.length(&2, Feedback.Color, KU.pos_colors(w, i, S)),
            KU.pfct_at(w, i, S),
            List.length(&2, +List<Feedback.Color>, KU.cart_pos(w, pt, S)), h1),
          CB.CB.is_le_mul_r(
            List.length(&2, +List<Feedback.Color>, KU.cart_pos(w, pt, S)),
            KU.prod_pfct(w, pt, S),
            KU.pfct_at(w, i, S), h2))
      NatProof.Nat.is_le_eq_l(
        Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S)),
        Nat.mul(List.length(&2, Feedback.Color, KU.pos_colors(w, i, S)),
                List.length(&2, +List<Feedback.Color>, KU.cart_pos(w, pt, S))),
        List.length(&2, +List<Feedback.Color>,
          KU.cart_step(KU.pos_colors(w, i, S), KU.cart_pos(w, pt, S))),
        Equal.sym(Nat,
          List.length(&2, +List<Feedback.Color>,
            KU.cart_step(KU.pos_colors(w, i, S), KU.cart_pos(w, pt, S))),
          Nat.mul(List.length(&2, Feedback.Color, KU.pos_colors(w, i, S)),
                  List.length(&2, +List<Feedback.Color>, KU.cart_pos(w, pt, S))),
          KU.cart_step_len(KU.pos_colors(w, i, S), KU.cart_pos(w, pt, S))),
        hmul)

def KU.mem_cart_step(+c: Feedback.Color, +t: +List<Feedback.Color>,
    +cs: +List<Feedback.Color>, +ts: +List<+List<Feedback.Color>>,
    +hc: {KU.mem_col(c, cs) == True{} : Bool},
    +ht: {KU.mem_fb(t, ts) == True{} : Bool}) ->
  {KU.mem_fb(c <> t, KU.cart_step(cs, ts)) == True{} : Bool}:
  match cs:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hc))
    case Con{+ch, +cr}:
      KU.or_elim(
        {KU.mem_fb(c <> t, List.append(&2, +List<Feedback.Color>,
           KU.cons_all(ch, ts), KU.cart_step(cr, ts))) == True{} : Bool},
        Feedback.Color.eq(c, ch), KU.mem_col(c, cr), hc,
        hch =>
          +ech = KU.color_eq_true(c, ch, hch)
          +hm0 : {KU.mem_fb(c <> t, KU.cons_all(ch, ts)) == True{} : Bool} =
            Equal.trans(Bool,
              KU.mem_fb(c <> t, KU.cons_all(ch, ts)),
              KU.mem_fb(ch <> t, KU.cons_all(ch, ts)),
              True{},
              Equal.cong(Feedback.Color, Bool, z => KU.mem_fb(z <> t, KU.cons_all(ch, ts)),
                c, ch, ech),
              KU.mem_cons_all(ch, t, ts, ht))
          KU.mem_fb_append_l(c <> t, KU.cons_all(ch, ts), KU.cart_step(cr, ts), hm0),
        hcr =>
          KU.mem_fb_append_r(c <> t, KU.cons_all(ch, ts), KU.cart_step(cr, ts),
            KU.mem_cart_step(c, t, cr, ts, hcr, ht)))

def KU.all_cls_norm(+w: +List<Nat>, +ps: +List<Nat>, +S: +List<+List<Nat>>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{+i, +pt}:
      Bool.and(KU.cls_norm(KU.cls_of(w, i), KU.nth(i, w), S),
               KU.all_cls_norm(w, pt, S))

def KU.extract_in_cart_pos(+w: +List<Nat>, +ps: +List<Nat>, +s: +List<Nat>,
    +S: +List<+List<Nat>>,
    +hw: {List.length(&2, Nat, w) == 5n : Nat},
    +hs: {List.length(&2, Nat, s) == 5n : Nat},
    +hlt: {KU.all_lt5(ps) == True{} : Bool},
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hnorm: {KU.all_cls_norm(w, ps, S) == True{} : Bool}) ->
  {KU.mem_fb(KU.extract_cols(ps, Feedback.feedback(w, s)),
             KU.cart_pos(w, ps, S)) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+i, +pt}:
      +hi5 = Logic.Proof.and_true_l(Nat.is_lt(i, 5n), KU.all_lt5(pt), hlt)
      +hltt = Logic.Proof.and_true_r(Nat.is_lt(i, 5n), KU.all_lt5(pt), hlt)
      +hn0 = Logic.Proof.and_true_l(KU.cls_norm(KU.cls_of(w, i), KU.nth(i, w), S),
               KU.all_cls_norm(w, pt, S), hnorm)
      +hnt = Logic.Proof.and_true_r(KU.cls_norm(KU.cls_of(w, i), KU.nth(i, w), S),
               KU.all_cls_norm(w, pt, S), hnorm)
      +hiw : {Nat.is_lt(i, List.length(&2, Nat, w)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(i, List.length(&2, Nat, w)), Nat.is_lt(i, 5n), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(i, z), List.length(&2, Nat, w), 5n, hw), hi5)
      +hl : {List.length(&2, Nat, w) == List.length(&2, Nat, s) : Nat} =
        Equal.trans(Nat, List.length(&2, Nat, w), 5n, List.length(&2, Nat, s),
          hw, Equal.sym(Nat, List.length(&2, Nat, s), 5n, hs))
      +hc = KU.nth_fb_in_pos_colors(i, w, s, S, hiw, hl, hm, hn0)
      +ht = KU.extract_in_cart_pos(w, pt, s, S, hw, hs, hltt, hm, hnt)
      KU.mem_cart_step(KU.nth_col(i, Feedback.feedback(w, s)),
        KU.extract_cols(pt, Feedback.feedback(w, s)),
        KU.pos_colors(w, i, S), KU.cart_pos(w, pt, S), hc, ht)


# ---------------------------------------------------------------------------
# Section 2d: Exact-1 letter-group cover, `KU.cover_go`, and `KU.classes_le_pfct_prod`
# ---------------------------------------------------------------------------

def KU.pow2(+n: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+p:
      Nat.add(KU.pow2(p), KU.pow2(p))

def KU.succ_le_pow2(+n: Nat, +h: {Nat.is_le(1n, n) == True{} : Bool}) ->
  {Nat.is_le(1n+n, KU.pow2(n)) == True{} : Bool}:
  match n:
    case 0n:
      Empty.absurd({Nat.is_le(1n, 1n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+0n:
      {==}
    case 1n+(1n+p):
      +ih : {Nat.is_le(1n+(1n+p), KU.pow2(1n+p)) == True{} : Bool} =
        KU.succ_le_pow2(1n+p, NatProof.Nat.is_le_zero_l(p))
      +hp1 : {Nat.is_le(1n, KU.pow2(1n+p)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(1n, 1n+(1n+p), KU.pow2(1n+p),
          NatProof.Nat.is_le_zero_l(1n+p), ih)
      +hadd : {Nat.is_le(Nat.add(1n, 1n+(1n+p)),
                         Nat.add(KU.pow2(1n+p), KU.pow2(1n+p))) == True{} : Bool} =
        CB.CB.is_le_add(1n, KU.pow2(1n+p), 1n+(1n+p), KU.pow2(1n+p), hp1, ih)
      hadd

# Extract a witness word `s in S` from `KU.has_at(i, l, S) == True` or `KU.has_not_at(i, l, S) == True`.
def KU.lift_wit_at(+i: Nat, +l: Nat, +w: +List<Nat>, +t: +List<+List<Nat>>,
    sig: Sigma<&2, &2, +List<Nat>, s =>
      Arr.Arr.DPair<{KU.mem_word(s, t) == True{} : Bool},
        {Nat.is_eq(KU.nth(i, s), l) == True{} : Bool}>>) ->
  Sigma<&2, &2, +List<Nat>, s =>
    Arr.Arr.DPair<{KU.mem_word(s, w <> t) == True{} : Bool},
      {Nat.is_eq(KU.nth(i, s), l) == True{} : Bool}>>:
  (+s, +p) = sig
  Arr.DPair{+hm, +he} = p
  (s, Arr.DPair{
    KU.or_r(Feedback.word_eq(s, w), KU.mem_word(s, t), hm),
    he})

def KU.witness_has_at(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +h: {KU.has_at(i, l, S) == True{} : Bool}) ->
  Sigma<&2, &2, +List<Nat>, s =>
    Arr.Arr.DPair<{KU.mem_word(s, S) == True{} : Bool},
      {Nat.is_eq(KU.nth(i, s), l) == True{} : Bool}>>:
  match S:
    case Nil{}:
      Empty.absurd(
        Sigma<&2, &2, +List<Nat>, s =>
          Arr.Arr.DPair<{KU.mem_word(s, Nil{}) == True{} : Bool},
            {Nat.is_eq(KU.nth(i, s), l) == True{} : Bool}>>,
        Logic.Proof.false_ne_true(h))
    case Con{+w, +t}:
      KU.or_elim(
        Sigma<&2, &2, +List<Nat>, s =>
          Arr.Arr.DPair<{KU.mem_word(s, w <> t) == True{} : Bool},
            {Nat.is_eq(KU.nth(i, s), l) == True{} : Bool}>>,
        Nat.is_eq(KU.nth(i, w), l), KU.has_at(i, l, t), h,
        hw =>
          (w, Arr.DPair{
            KU.or_l(Feedback.word_eq(w, w), KU.mem_word(w, t), KU.word_eq_refl(w)),
            hw}),
        ht => KU.lift_wit_at(i, l, w, t, KU.witness_has_at(i, l, t, ht)))

def KU.lift_wit_not_at(+i: Nat, +l: Nat, +w: +List<Nat>, +t: +List<+List<Nat>>,
    sig: Sigma<&2, &2, +List<Nat>, s =>
      Arr.Arr.DPair<{KU.mem_word(s, t) == True{} : Bool},
        {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool}>>) ->
  Sigma<&2, &2, +List<Nat>, s =>
    Arr.Arr.DPair<{KU.mem_word(s, w <> t) == True{} : Bool},
      {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool}>>:
  (+s, +p) = sig
  Arr.DPair{+hm, +he} = p
  (s, Arr.DPair{
    KU.or_r(Feedback.word_eq(s, w), KU.mem_word(s, t), hm),
    he})

def KU.witness_has_not_at(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +h: {KU.has_not_at(i, l, S) == True{} : Bool}) ->
  Sigma<&2, &2, +List<Nat>, s =>
    Arr.Arr.DPair<{KU.mem_word(s, S) == True{} : Bool},
      {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool}>>:
  match S:
    case Nil{}:
      Empty.absurd(
        Sigma<&2, &2, +List<Nat>, s =>
          Arr.Arr.DPair<{KU.mem_word(s, Nil{}) == True{} : Bool},
            {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool}>>,
        Logic.Proof.false_ne_true(h))
    case Con{+w, +t}:
      KU.or_elim(
        Sigma<&2, &2, +List<Nat>, s =>
          Arr.Arr.DPair<{KU.mem_word(s, w <> t) == True{} : Bool},
            {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool}>>,
        Bool.not(Nat.is_eq(KU.nth(i, w), l)), KU.has_not_at(i, l, t), h,
        hw =>
          (w, Arr.DPair{
            KU.or_l(Feedback.word_eq(w, w), KU.mem_word(w, t), KU.word_eq_refl(w)),
            KU.not_true_eq_false(Nat.is_eq(KU.nth(i, w), l), hw)}),
        ht => KU.lift_wit_not_at(i, l, w, t, KU.witness_has_not_at(i, l, t, ht)))

# Under exact-1 (`has_absent == False`, `has_dup == False`), `has_not_at(i, l, S)`
# implies `has_else(i, l, S)` (the same witness has `cnt == 1 >= 1`).
def KU.has_else_of_not_at_exact1_go(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +hbu: {KU.has_absent(l, S) == False{} : Bool},
    +hcd: {KU.has_dup(l, S) == False{} : Bool},
    sig: Sigma<&2, &2, +List<Nat>, s =>
      Arr.Arr.DPair<{KU.mem_word(s, S) == True{} : Bool},
        {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool}>>) ->
  {KU.has_else(i, l, S) == True{} : Bool}:
  (+s, +p) = sig
  Arr.DPair{+hm, +hne} = p
  +hc1 : {KU.cnt(l, s) == 1n : Nat} = KU.cnt_eq_one_of_mem(l, s, S, hm, hbu, hcd)
  +hge1 : {Nat.is_le(1n, KU.cnt(l, s)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(1n, 1n, KU.cnt(l, s),
      Equal.sym(Nat, KU.cnt(l, s), 1n, hc1), {==})
  KU.has_else_of_mem(i, l, s, S, hm, hge1, hne)

def KU.has_else_of_not_at_exact1(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +hbu: {KU.has_absent(l, S) == False{} : Bool},
    +hcd: {KU.has_dup(l, S) == False{} : Bool},
    +hn: {KU.has_not_at(i, l, S) == True{} : Bool}) ->
  {KU.has_else(i, l, S) == True{} : Bool}:
  KU.has_else_of_not_at_exact1_go(i, l, S, hbu, hcd, KU.witness_has_not_at(i, l, S, hn))

# Under exact-1 and `all_len5`, if `has_at(t, l, S) == True` and `u != t` (`t, u < 5`),
# then `has_not_at(u, l, S) == True`.
def KU.has_not_at_of_other_at_go(+t: Nat, +u: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +hS: {KU.all_len5(S) == True{} : Bool},
    +hbu: {KU.has_absent(l, S) == False{} : Bool},
    +hcd: {KU.has_dup(l, S) == False{} : Bool},
    +ht5: {Nat.is_lt(t, 5n) == True{} : Bool},
    +hu5: {Nat.is_lt(u, 5n) == True{} : Bool},
    +hne: {Nat.is_eq(u, t) == False{} : Bool},
    sig: Sigma<&2, &2, +List<Nat>, s =>
      Arr.Arr.DPair<{KU.mem_word(s, S) == True{} : Bool},
        {Nat.is_eq(KU.nth(t, s), l) == True{} : Bool}>>) ->
  {KU.has_not_at(u, l, S) == True{} : Bool}:
  (+s, +p) = sig
  Arr.DPair{+hm, +heq} = p
  +hs5 : {List.length(&2, Nat, s) == 5n : Nat} = KU.len5_of_mem(s, S, hS, hm)
  +hts : {Nat.is_lt(t, List.length(&2, Nat, s)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(t, List.length(&2, Nat, s)), Nat.is_lt(t, 5n), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(t, z), List.length(&2, Nat, s), 5n, hs5), ht5)
  +hus : {Nat.is_lt(u, List.length(&2, Nat, s)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(u, List.length(&2, Nat, s)), Nat.is_lt(u, 5n), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(u, z), List.length(&2, Nat, s), 5n, hs5), hu5)
  +hc1 = KU.cnt_eq_one_of_mem(l, s, S, hm, hbu, hcd)
  +hst = NatProof.NatPrf.is_eq_true(KU.nth(t, s), l, heq)
  +hsu_ne = KU.nth_ne_of_cnt1(t, u, l, s, hts, hus, hne, hc1, hst)
  KU.has_not_at_of_mem(u, l, s, S, hm, hsu_ne)

def KU.has_not_at_of_other_at(+t: Nat, +u: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +hS: {KU.all_len5(S) == True{} : Bool},
    +hbu: {KU.has_absent(l, S) == False{} : Bool},
    +hcd: {KU.has_dup(l, S) == False{} : Bool},
    +ht5: {Nat.is_lt(t, 5n) == True{} : Bool},
    +hu5: {Nat.is_lt(u, 5n) == True{} : Bool},
    +hne: {Nat.is_eq(u, t) == False{} : Bool},
    +hat: {KU.has_at(t, l, S) == True{} : Bool}) ->
  {KU.has_not_at(u, l, S) == True{} : Bool}:
  KU.has_not_at_of_other_at_go(t, u, l, S, hS, hbu, hcd, ht5, hu5, hne,
    KU.witness_has_at(t, l, S, hat))

# Filter `ps` to positions where `has_at(i, l, S) == True`.
def KU.filter_has_at(+l: Nat, +S: +List<+List<Nat>>, +ps: +List<Nat>) -> +List<Nat>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+i, +pt}:
      Feedback.Bool.case(+List<Nat>, KU.has_at(i, l, S),
        i <> KU.filter_has_at(l, S, pt), KU.filter_has_at(l, S, pt))

def KU.y1_tup(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>) -> +List<Feedback.Color>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+u, +pt}:
      Feedback.Bool.case(Feedback.Color, KU.occurs_before(l, u, w),
        Feedback.Gray{}, Feedback.Yellow{}) <> KU.y1_tup(w, l, pt)

def KU.g_tup(+t: Nat, +ps: +List<Nat>) -> +List<Feedback.Color>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+u, +pt}:
      Feedback.Bool.case(Feedback.Color, Nat.is_eq(u, t),
        Feedback.Green{}, Feedback.Gray{}) <> KU.g_tup(t, pt)

def KU.g_tups(+ms: +List<Nat>, +ps: +List<Nat>) -> +List<+List<Feedback.Color>>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{+t, +mt}:
      KU.g_tup(t, ps) <> KU.g_tups(mt, ps)

def KU.g_tups_len(+ms: +List<Nat>, +ps: +List<Nat>) ->
  {List.length(&2, +List<Feedback.Color>, KU.g_tups(ms, ps))
   == List.length(&2, Nat, ms) : Nat}:
  match ms:
    case Nil{}:
      {==}
    case Con{+t, +mt}:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, +List<Feedback.Color>, KU.g_tups(mt, ps)),
        List.length(&2, Nat, mt),
        KU.g_tups_len(mt, ps))

def KU.mem_g_tups(+t: Nat, +ms: +List<Nat>, +ps: +List<Nat>,
    +hm: {KU.mem_nat(t, ms) == True{} : Bool}) ->
  {KU.mem_fb(KU.g_tup(t, ps), KU.g_tups(ms, ps)) == True{} : Bool}:
  match ms:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+h, +mt}:
      KU.or_elim(
        {Bool.or(Feedback.feedback_eq(KU.g_tup(t, ps), KU.g_tup(h, ps)),
                 KU.mem_fb(KU.g_tup(t, ps), KU.g_tups(mt, ps))) == True{} : Bool},
        Nat.is_eq(t, h), KU.mem_nat(t, mt), hm,
        hth =>
          +eth = NatProof.NatPrf.is_eq_true(t, h, hth)
          +ef : {Feedback.feedback_eq(KU.g_tup(t, ps), KU.g_tup(h, ps)) == True{} : Bool} =
            Equal.trans(Bool,
              Feedback.feedback_eq(KU.g_tup(t, ps), KU.g_tup(h, ps)),
              Feedback.feedback_eq(KU.g_tup(h, ps), KU.g_tup(h, ps)), True{},
              Equal.cong(Nat, Bool,
                z => Feedback.feedback_eq(KU.g_tup(z, ps), KU.g_tup(h, ps)), t, h, eth),
              KU.feedback_eq_refl(KU.g_tup(h, ps)))
          KU.or_l(Feedback.feedback_eq(KU.g_tup(t, ps), KU.g_tup(h, ps)),
            KU.mem_fb(KU.g_tup(t, ps), KU.g_tups(mt, ps)), ef),
        hmt =>
          KU.or_r(Feedback.feedback_eq(KU.g_tup(t, ps), KU.g_tup(h, ps)),
            KU.mem_fb(KU.g_tup(t, ps), KU.g_tups(mt, ps)),
            KU.mem_g_tups(t, mt, ps, hmt)))

def KU.exact1_tuples_of(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +S: +List<+List<Nat>>, +ms: +List<Nat>) -> +List<+List<Feedback.Color>>:
  match ms:
    case Nil{}:
      KU.y1_tup(w, l, ps) <> Nil{}
    case Con{+t0, +mt}:
      match mt:
        case Nil{}:
          Feedback.Bool.case(+List<+List<Feedback.Color>>,
            KU.has_not_at(t0, l, S),
            KU.y1_tup(w, l, ps) <> (KU.g_tup(t0, ps) <> Nil{}),
            KU.g_tup(t0, ps) <> Nil{})
        case Con{_, _}:
          KU.y1_tup(w, l, ps) <> KU.g_tups(t0 <> mt, ps)

def KU.exact1_tuples(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +S: +List<+List<Nat>>) -> +List<+List<Feedback.Color>>:
  KU.exact1_tuples_of(w, l, ps, S, KU.filter_has_at(l, S, ps))

# --- Helpers on `KU.filter_has_at` and `KU.all_eq_letter` ---

def KU.all_eq_letter(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{+i, +pt}:
      Bool.and(Nat.is_eq(KU.nth(i, w), l), KU.all_eq_letter(w, l, pt))

def KU.mem_filter_has_at_go(+x: Nat, +i: Nat, +pt: +List<Nat>, +l: Nat,
    +S: +List<+List<Nat>>, b: Bool,
    +eb: {b == KU.has_at(i, l, S) : Bool},
    +hm: {Bool.or(Nat.is_eq(x, i), KU.mem_nat(x, pt)) == True{} : Bool},
    +hx: {KU.has_at(x, l, S) == True{} : Bool},
    ih: {KU.mem_nat(x, pt) == True{} : Bool} ->
        {KU.mem_nat(x, KU.filter_has_at(l, S, pt)) == True{} : Bool}) ->
  {KU.mem_nat(x, Feedback.Bool.case(+List<Nat>, b,
     i <> KU.filter_has_at(l, S, pt), KU.filter_has_at(l, S, pt))) == True{} : Bool}:
  match b:
    case True{}:
      KU.or_elim(
        {Bool.or(Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_has_at(l, S, pt))) == True{} : Bool},
        Nat.is_eq(x, i), KU.mem_nat(x, pt), hm,
        hxi => KU.or_l(Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_has_at(l, S, pt)), hxi),
        hpt => KU.or_r(Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_has_at(l, S, pt)), ih(hpt)))
    case False{}:
      +hfi = Equal.sym(Bool, False{}, KU.has_at(i, l, S), eb)
      KU.or_elim(
        {KU.mem_nat(x, KU.filter_has_at(l, S, pt)) == True{} : Bool},
        Nat.is_eq(x, i), KU.mem_nat(x, pt), hm,
        hxi =>
          +exi = NatProof.NatPrf.is_eq_true(x, i, hxi)
          +hxt : {KU.has_at(i, l, S) == True{} : Bool} =
            Equal.trans(Bool, KU.has_at(i, l, S), KU.has_at(x, l, S), True{},
              Equal.cong(Nat, Bool, z => KU.has_at(z, l, S), i, x,
                Equal.sym(Nat, x, i, exi)), hx)
          Empty.absurd({KU.mem_nat(x, KU.filter_has_at(l, S, pt)) == True{} : Bool},
            Logic.Proof.false_ne_true(
              Equal.trans(Bool, False{}, KU.has_at(i, l, S), True{},
                Equal.sym(Bool, KU.has_at(i, l, S), False{}, hfi), hxt))),
        hpt => ih(hpt))

def KU.mem_filter_has_at(+x: Nat, +l: Nat, +S: +List<+List<Nat>>, +ps: +List<Nat>,
    +hm: {KU.mem_nat(x, ps) == True{} : Bool},
    +hx: {KU.has_at(x, l, S) == True{} : Bool}) ->
  {KU.mem_nat(x, KU.filter_has_at(l, S, ps)) == True{} : Bool}:
  match ps:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+i, +pt}:
      KU.mem_filter_has_at_go(x, i, pt, l, S, KU.has_at(i, l, S), {==}, hm, hx,
        hpt => KU.mem_filter_has_at(x, l, S, pt, hpt, hx))

def KU.filter_has_at_in_ps_go(+x: Nat, +i: Nat, +pt: +List<Nat>, +l: Nat,
    +S: +List<+List<Nat>>, b: Bool,
    +hm: {KU.mem_nat(x, Feedback.Bool.case(+List<Nat>, b,
            i <> KU.filter_has_at(l, S, pt), KU.filter_has_at(l, S, pt))) == True{} : Bool},
    ih: {KU.mem_nat(x, KU.filter_has_at(l, S, pt)) == True{} : Bool} ->
        {KU.mem_nat(x, pt) == True{} : Bool}) ->
  {Bool.or(Nat.is_eq(x, i), KU.mem_nat(x, pt)) == True{} : Bool}:
  match b:
    case True{}:
      KU.or_elim(
        {Bool.or(Nat.is_eq(x, i), KU.mem_nat(x, pt)) == True{} : Bool},
        Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_has_at(l, S, pt)), hm,
        hxi => KU.or_l(Nat.is_eq(x, i), KU.mem_nat(x, pt), hxi),
        hft => KU.or_r(Nat.is_eq(x, i), KU.mem_nat(x, pt), ih(hft)))
    case False{}:
      KU.or_r(Nat.is_eq(x, i), KU.mem_nat(x, pt), ih(hm))

def KU.filter_has_at_in_ps(+x: Nat, +l: Nat, +S: +List<+List<Nat>>, +ps: +List<Nat>,
    +hm: {KU.mem_nat(x, KU.filter_has_at(l, S, ps)) == True{} : Bool}) ->
  {KU.mem_nat(x, ps) == True{} : Bool}:
  match ps:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+i, +pt}:
      KU.filter_has_at_in_ps_go(x, i, pt, l, S, KU.has_at(i, l, S), hm,
        hft => KU.filter_has_at_in_ps(x, l, S, pt, hft))

def KU.filter_has_at_prop_go(+x: Nat, +i: Nat, +pt: +List<Nat>, +l: Nat,
    +S: +List<+List<Nat>>, b: Bool, +eb: {b == KU.has_at(i, l, S) : Bool},
    +hm: {KU.mem_nat(x, Feedback.Bool.case(+List<Nat>, b,
            i <> KU.filter_has_at(l, S, pt), KU.filter_has_at(l, S, pt))) == True{} : Bool},
    ih: {KU.mem_nat(x, KU.filter_has_at(l, S, pt)) == True{} : Bool} ->
        {KU.has_at(x, l, S) == True{} : Bool}) ->
  {KU.has_at(x, l, S) == True{} : Bool}:
  match b:
    case True{}:
      +hti = Equal.sym(Bool, True{}, KU.has_at(i, l, S), eb)
      KU.or_elim({KU.has_at(x, l, S) == True{} : Bool},
        Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_has_at(l, S, pt)), hm,
        hxi =>
          +exi = NatProof.NatPrf.is_eq_true(x, i, hxi)
          Equal.trans(Bool, KU.has_at(x, l, S), KU.has_at(i, l, S), True{},
            Equal.cong(Nat, Bool, z => KU.has_at(z, l, S), x, i, exi), hti),
        hft => ih(hft))
    case False{}:
      ih(hm)

def KU.filter_has_at_prop(+x: Nat, +l: Nat, +S: +List<+List<Nat>>, +ps: +List<Nat>,
    +hm: {KU.mem_nat(x, KU.filter_has_at(l, S, ps)) == True{} : Bool}) ->
  {KU.has_at(x, l, S) == True{} : Bool}:
  match ps:
    case Nil{}:
      Empty.absurd({KU.has_at(x, l, S) == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+i, +pt}:
      KU.filter_has_at_prop_go(x, i, pt, l, S, KU.has_at(i, l, S), {==}, hm,
        hft => KU.filter_has_at_prop(x, l, S, pt, hft))

def KU.filter_has_at_nodup_go(+i: Nat, +pt: +List<Nat>, +l: Nat,
    +S: +List<+List<Nat>>, b: Bool,
    +hni: {KU.mem_nat(i, pt) == False{} : Bool},
    +ih: {KU.nat_nodup(KU.filter_has_at(l, S, pt)) == True{} : Bool}) ->
  {KU.nat_nodup(Feedback.Bool.case(+List<Nat>, b,
     i <> KU.filter_has_at(l, S, pt), KU.filter_has_at(l, S, pt))) == True{} : Bool}:
  match b:
    case True{}:
      +hf : {KU.mem_nat(i, KU.filter_has_at(l, S, pt)) == False{} : Bool} =
        FbProof.BoolProof.false_of_not_true(KU.mem_nat(i, KU.filter_has_at(l, S, pt)),
          hm => Logic.Proof.false_ne_true(
                  Equal.trans(Bool, False{}, KU.mem_nat(i, pt), True{},
                    Equal.sym(Bool, KU.mem_nat(i, pt), False{}, hni),
                    KU.filter_has_at_in_ps(i, l, S, pt, hm))))
      Logic.Proof.and_intro(
        Bool.not(KU.mem_nat(i, KU.filter_has_at(l, S, pt))),
        KU.nat_nodup(KU.filter_has_at(l, S, pt)),
        Equal.cong(Bool, Bool, x => Bool.not(x),
          KU.mem_nat(i, KU.filter_has_at(l, S, pt)), False{}, hf),
        ih)
    case False{}:
      ih

def KU.filter_has_at_nodup(+l: Nat, +S: +List<+List<Nat>>, +ps: +List<Nat>,
    +hnd: {KU.nat_nodup(ps) == True{} : Bool}) ->
  {KU.nat_nodup(KU.filter_has_at(l, S, ps)) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+i, +pt}:
      +hni = KU.not_true_eq_false(KU.mem_nat(i, pt),
               Logic.Proof.and_true_l(Bool.not(KU.mem_nat(i, pt)), KU.nat_nodup(pt), hnd))
      +hndt = Logic.Proof.and_true_r(Bool.not(KU.mem_nat(i, pt)), KU.nat_nodup(pt), hnd)
      KU.filter_has_at_nodup_go(i, pt, l, S, KU.has_at(i, l, S), hni,
        KU.filter_has_at_nodup(l, S, pt, hndt))

def KU.lt5_of_mem(+x: Nat, +ps: +List<Nat>,
    +hlt: {KU.all_lt5(ps) == True{} : Bool},
    +hm: {KU.mem_nat(x, ps) == True{} : Bool}) ->
  {Nat.is_lt(x, 5n) == True{} : Bool}:
  match ps:
    case Nil{}:
      Empty.absurd({Nat.is_lt(x, 5n) == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      +hh = Logic.Proof.and_true_l(Nat.is_lt(h, 5n), KU.all_lt5(t), hlt)
      +ht = Logic.Proof.and_true_r(Nat.is_lt(h, 5n), KU.all_lt5(t), hlt)
      KU.or_elim({Nat.is_lt(x, 5n) == True{} : Bool},
        Nat.is_eq(x, h), KU.mem_nat(x, t), hm,
        hxh =>
          +exh = NatProof.NatPrf.is_eq_true(x, h, hxh)
          Equal.trans(Bool, Nat.is_lt(x, 5n), Nat.is_lt(h, 5n), True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(z, 5n), x, h, exh), hh),
        hmt => KU.lt5_of_mem(x, t, ht, hmt))

def KU.eq_letter_of_mem(+w: +List<Nat>, +l: Nat, +x: Nat, +ps: +List<Nat>,
    +ha: {KU.all_eq_letter(w, l, ps) == True{} : Bool},
    +hm: {KU.mem_nat(x, ps) == True{} : Bool}) ->
  {KU.nth(x, w) == l : Nat}:
  match ps:
    case Nil{}:
      Empty.absurd({KU.nth(x, w) == l : Nat}, Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      +hh = Logic.Proof.and_true_l(Nat.is_eq(KU.nth(h, w), l),
              KU.all_eq_letter(w, l, t), ha)
      +ht = Logic.Proof.and_true_r(Nat.is_eq(KU.nth(h, w), l),
              KU.all_eq_letter(w, l, t), ha)
      KU.or_elim({KU.nth(x, w) == l : Nat},
        Nat.is_eq(x, h), KU.mem_nat(x, t), hm,
        hxh =>
          +exh = NatProof.NatPrf.is_eq_true(x, h, hxh)
          Equal.trans(Nat, KU.nth(x, w), KU.nth(h, w), l,
            Equal.cong(Nat, Nat, z => KU.nth(z, w), x, h, exh),
            NatProof.NatPrf.is_eq_true(KU.nth(h, w), l, hh)),
        hmt => KU.eq_letter_of_mem(w, l, x, t, ht, hmt))

# If `t0 in ps` and `2 <= pfct_at(w, t0, S)`, then `2 <= prod_pfct(w, ps, S)`.
def KU.two_le_prod_pfct_of_mem(+w: +List<Nat>, +t0: Nat, +ps: +List<Nat>,
    +S: +List<+List<Nat>>,
    +hm: {KU.mem_nat(t0, ps) == True{} : Bool},
    +h2: {Nat.is_le(2n, KU.pfct_at(w, t0, S)) == True{} : Bool}) ->
  {Nat.is_le(2n, KU.prod_pfct(w, ps, S)) == True{} : Bool}:
  match ps:
    case Nil{}:
      Empty.absurd({Nat.is_le(2n, 1n) == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+i, +pt}:
      KU.or_elim({Nat.is_le(2n, Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S))) == True{} : Bool},
        Nat.is_eq(t0, i), KU.mem_nat(t0, pt), hm,
        ht0i =>
          +et0i = NatProof.NatPrf.is_eq_true(t0, i, ht0i)
          +h2i : {Nat.is_le(2n, KU.pfct_at(w, i, S)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(2n, KU.pfct_at(w, t0, S), KU.pfct_at(w, i, S),
              Equal.cong(Nat, Nat, z => KU.pfct_at(w, z, S), t0, i, et0i), h2)
          +h1pt = KU.prod_pfct_ge1(w, pt, S)
          NatProof.Nat.is_le_eq_l(
            Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S)),
            Nat.mul(2n, 1n), 2n, {==},
            NatProof.Nat.is_le_trans(
              Nat.mul(2n, 1n),
              Nat.mul(KU.pfct_at(w, i, S), 1n),
              Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S)),
              CB.CB.is_le_mul_l(2n, KU.pfct_at(w, i, S), 1n, h2i),
              CB.CB.is_le_mul_r(1n, KU.prod_pfct(w, pt, S), KU.pfct_at(w, i, S), h1pt))),
        hmt =>
          +h1i = KU.pfct_ge1(i, KU.nth(i, w), KU.cls_of(w, i), S)
          +h2pt = KU.two_le_prod_pfct_of_mem(w, t0, pt, S, hmt, h2)
          NatProof.Nat.is_le_eq_l(
            Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S)),
            Nat.mul(1n, 2n), 2n, {==},
            NatProof.Nat.is_le_trans(
              Nat.mul(1n, 2n),
              Nat.mul(KU.pfct_at(w, i, S), 2n),
              Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S)),
              CB.CB.is_le_mul_l(1n, KU.pfct_at(w, i, S), 2n, h1i),
              CB.CB.is_le_mul_r(2n, KU.prod_pfct(w, pt, S), KU.pfct_at(w, i, S), h2pt))))

# Under exact-1 with two distinct witnesses `t0 != t1` both having `has_at == True`,
# `KU.pow2(len(filter_has_at(l, S, ps))) <= KU.prod_pfct(w, ps, S)`.
def KU.two_mul_eq_add(+n: Nat) -> {Nat.mul(2n, n) == Nat.add(n, n) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.add(n, z), Nat.add(n, 0n), n,
    NatProof.NatPrf.add_zero(n))

def KU.has_not_at_of_two_at(+i: Nat, +t0: Nat, +t1: Nat, +l: Nat,
    +S: +List<+List<Nat>>, b: Bool, +eb: {b == Nat.is_eq(i, t0) : Bool},
    +hS: {KU.all_len5(S) == True{} : Bool},
    +hbu: {KU.has_absent(l, S) == False{} : Bool},
    +hcd: {KU.has_dup(l, S) == False{} : Bool},
    +hi5: {Nat.is_lt(i, 5n) == True{} : Bool},
    +ht05: {Nat.is_lt(t0, 5n) == True{} : Bool},
    +ht15: {Nat.is_lt(t1, 5n) == True{} : Bool},
    +hne01: {Nat.is_eq(t0, t1) == False{} : Bool},
    +hat0: {KU.has_at(t0, l, S) == True{} : Bool},
    +hat1: {KU.has_at(t1, l, S) == True{} : Bool}) ->
  {KU.has_not_at(i, l, S) == True{} : Bool}:
  match b:
    case True{}:
      +eit0 = NatProof.NatPrf.is_eq_true(i, t0, Equal.sym(Bool, True{}, Nat.is_eq(i, t0), eb))
      +hne : {Nat.is_eq(i, t1) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(i, t1), Nat.is_eq(t0, t1), False{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, t1), i, t0, eit0), hne01)
      KU.has_not_at_of_other_at(t1, i, l, S, hS, hbu, hcd, ht15, hi5, hne, hat1)
    case False{}:
      +hne = Equal.sym(Bool, False{}, Nat.is_eq(i, t0), eb)
      KU.has_not_at_of_other_at(t0, i, l, S, hS, hbu, hcd, ht05, hi5, hne, hat0)

def KU.pow2_filter_le_prod_go(+w: +List<Nat>, +l: Nat, +i: Nat, +pt: +List<Nat>,
    +S: +List<+List<Nat>>, b: Bool, +eb: {b == KU.has_at(i, l, S) : Bool},
    +t0: Nat, +t1: Nat,
    +hS: {KU.all_len5(S) == True{} : Bool},
    +hbu: {KU.has_absent(l, S) == False{} : Bool},
    +hcd: {KU.has_dup(l, S) == False{} : Bool},
    +ht05: {Nat.is_lt(t0, 5n) == True{} : Bool},
    +ht15: {Nat.is_lt(t1, 5n) == True{} : Bool},
    +hne01: {Nat.is_eq(t0, t1) == False{} : Bool},
    +hat0: {KU.has_at(t0, l, S) == True{} : Bool},
    +hat1: {KU.has_at(t1, l, S) == True{} : Bool},
    +hi5: {Nat.is_lt(i, 5n) == True{} : Bool},
    +hwi: {KU.nth(i, w) == l : Nat},
    +ih: {Nat.is_le(KU.pow2(List.length(&2, Nat, KU.filter_has_at(l, S, pt))),
                    KU.prod_pfct(w, pt, S)) == True{} : Bool}) ->
  {Nat.is_le(
     KU.pow2(List.length(&2, Nat,
       Feedback.Bool.case(+List<Nat>, b,
         i <> KU.filter_has_at(l, S, pt), KU.filter_has_at(l, S, pt)))),
     Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S))) == True{} : Bool}:
  match b:
    case True{}:
      +hati = Equal.sym(Bool, True{}, KU.has_at(i, l, S), eb)
      +hnoti : {KU.has_not_at(i, l, S) == True{} : Bool} =
        KU.has_not_at_of_two_at(i, t0, t1, l, S, Nat.is_eq(i, t0), {==},
          hS, hbu, hcd, hi5, ht05, ht15, hne01, hat0, hat1)
      +helsi : {KU.has_else(i, l, S) == True{} : Bool} =
        KU.has_else_of_not_at_exact1(i, l, S, hbu, hcd, hnoti)
      +h2i_l : {Nat.is_le(2n, KU.pfct(i, l, KU.cls_of(w, i), S)) == True{} : Bool} =
        KU.pfct_ge2_of_at_else_notat(i, l, KU.cls_of(w, i), S, hati, helsi, hnoti)
      +h2i : {Nat.is_le(2n, KU.pfct_at(w, i, S)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(2n, KU.pfct(i, l, KU.cls_of(w, i), S), KU.pfct_at(w, i, S),
          Equal.cong(Nat, Nat, z => KU.pfct(i, z, KU.cls_of(w, i), S), l, KU.nth(i, w),
            Equal.sym(Nat, KU.nth(i, w), l, hwi)), h2i_l)
      +r = KU.pow2(List.length(&2, Nat, KU.filter_has_at(l, S, pt)))
      NatProof.Nat.is_le_eq_l(
        Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S)),
        Nat.mul(2n, r), Nat.add(r, r), KU.two_mul_eq_add(r),
        NatProof.Nat.is_le_trans(
          Nat.mul(2n, r),
          Nat.mul(KU.pfct_at(w, i, S), r),
          Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S)),
          CB.CB.is_le_mul_l(2n, KU.pfct_at(w, i, S), r, h2i),
          CB.CB.is_le_mul_r(r, KU.prod_pfct(w, pt, S), KU.pfct_at(w, i, S), ih)))
    case False{}:
      +r = KU.pow2(List.length(&2, Nat, KU.filter_has_at(l, S, pt)))
      +h1i = KU.pfct_ge1(i, KU.nth(i, w), KU.cls_of(w, i), S)
      NatProof.Nat.is_le_eq_l(
        Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S)),
        Nat.mul(1n, r), r, NatProof.NatPrf.add_zero(r),
        NatProof.Nat.is_le_trans(
          Nat.mul(1n, r),
          Nat.mul(KU.pfct_at(w, i, S), r),
          Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, pt, S)),
          CB.CB.is_le_mul_l(1n, KU.pfct_at(w, i, S), r, h1i),
          CB.CB.is_le_mul_r(r, KU.prod_pfct(w, pt, S), KU.pfct_at(w, i, S), ih)))

def KU.pow2_filter_le_prod(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +S: +List<+List<Nat>>, +t0: Nat, +t1: Nat,
    +hS: {KU.all_len5(S) == True{} : Bool},
    +hbu: {KU.has_absent(l, S) == False{} : Bool},
    +hcd: {KU.has_dup(l, S) == False{} : Bool},
    +ht05: {Nat.is_lt(t0, 5n) == True{} : Bool},
    +ht15: {Nat.is_lt(t1, 5n) == True{} : Bool},
    +hne01: {Nat.is_eq(t0, t1) == False{} : Bool},
    +hat0: {KU.has_at(t0, l, S) == True{} : Bool},
    +hat1: {KU.has_at(t1, l, S) == True{} : Bool},
    +hlt: {KU.all_lt5(ps) == True{} : Bool},
    +heq: {KU.all_eq_letter(w, l, ps) == True{} : Bool}) ->
  {Nat.is_le(KU.pow2(List.length(&2, Nat, KU.filter_has_at(l, S, ps))),
             KU.prod_pfct(w, ps, S)) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+i, +pt}:
      +hi5 = Logic.Proof.and_true_l(Nat.is_lt(i, 5n), KU.all_lt5(pt), hlt)
      +hltt = Logic.Proof.and_true_r(Nat.is_lt(i, 5n), KU.all_lt5(pt), hlt)
      +hwi0 = Logic.Proof.and_true_l(Nat.is_eq(KU.nth(i, w), l),
                KU.all_eq_letter(w, l, pt), heq)
      +heqt = Logic.Proof.and_true_r(Nat.is_eq(KU.nth(i, w), l),
                KU.all_eq_letter(w, l, pt), heq)
      +hwi = NatProof.NatPrf.is_eq_true(KU.nth(i, w), l, hwi0)
      +ih = KU.pow2_filter_le_prod(w, l, pt, S, t0, t1,
              hS, hbu, hcd, ht05, ht15, hne01, hat0, hat1, hltt, heqt)
      KU.pow2_filter_le_prod_go(w, l, i, pt, S, KU.has_at(i, l, S), {==},
        t0, t1, hS, hbu, hcd, ht05, ht15, hne01, hat0, hat1, hi5, hwi, ih)

def KU.exact1_single_len_le(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +S: +List<+List<Nat>>, +t0: Nat, bn: Bool,
    +ebn: {bn == KU.has_not_at(t0, l, S) : Bool},
    +hbu: {KU.has_absent(l, S) == False{} : Bool},
    +hcd: {KU.has_dup(l, S) == False{} : Bool},
    +hm: {KU.mem_nat(t0, ps) == True{} : Bool},
    +hat: {KU.has_at(t0, l, S) == True{} : Bool},
    +hwt0: {KU.nth(t0, w) == l : Nat}) ->
  {Nat.is_le(
     List.length(&2, +List<Feedback.Color>,
       Feedback.Bool.case(+List<+List<Feedback.Color>>, bn,
         KU.y1_tup(w, l, ps) <> (KU.g_tup(t0, ps) <> Nil{}),
         KU.g_tup(t0, ps) <> Nil{})),
     KU.prod_pfct(w, ps, S)) == True{} : Bool}:
  match bn:
    case True{}:
      +hnot0 = Equal.sym(Bool, True{}, KU.has_not_at(t0, l, S), ebn)
      +hels0 = KU.has_else_of_not_at_exact1(t0, l, S, hbu, hcd, hnot0)
      +h2_l = KU.pfct_ge2_of_at_else_notat(t0, l, KU.cls_of(w, t0), S, hat, hels0, hnot0)
      +h2 : {Nat.is_le(2n, KU.pfct_at(w, t0, S)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(2n, KU.pfct(t0, l, KU.cls_of(w, t0), S),
          KU.pfct_at(w, t0, S),
          Equal.cong(Nat, Nat, z => KU.pfct(t0, z, KU.cls_of(w, t0), S), l, KU.nth(t0, w),
            Equal.sym(Nat, KU.nth(t0, w), l, hwt0)), h2_l)
      KU.two_le_prod_pfct_of_mem(w, t0, ps, S, hm, h2)
    case False{}:
      KU.prod_pfct_ge1(w, ps, S)

def KU.exact1_tuples_len_le_go(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +S: +List<+List<Nat>>, +ms: +List<Nat>,
    +ems: {ms == KU.filter_has_at(l, S, ps) : +List<Nat>},
    +hS: {KU.all_len5(S) == True{} : Bool},
    +hbu: {KU.has_absent(l, S) == False{} : Bool},
    +hcd: {KU.has_dup(l, S) == False{} : Bool},
    +hnd: {KU.nat_nodup(ps) == True{} : Bool},
    +hlt: {KU.all_lt5(ps) == True{} : Bool},
    +heq: {KU.all_eq_letter(w, l, ps) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, +List<Feedback.Color>,
     KU.exact1_tuples_of(w, l, ps, S, ms)),
     KU.prod_pfct(w, ps, S)) == True{} : Bool}:
  match ms:
    case Nil{}:
      KU.prod_pfct_ge1(w, ps, S)
    case Con{+t0, +mt}:
      match mt:
        case Nil{}:
          +hm0 : {KU.mem_nat(t0, KU.filter_has_at(l, S, ps)) == True{} : Bool} =
            Equal.trans(Bool, KU.mem_nat(t0, KU.filter_has_at(l, S, ps)),
              KU.mem_nat(t0, t0 <> Nil{}), True{},
              Equal.cong(+List<Nat>, Bool, z => KU.mem_nat(t0, z),
                KU.filter_has_at(l, S, ps), t0 <> Nil{},
                Equal.sym(+List<Nat>, t0 <> Nil{}, KU.filter_has_at(l, S, ps), ems)),
              KU.or_l(Nat.is_eq(t0, t0), False{}, NatProof.NatPrf.is_eq_refl(t0)))
          +hmp = KU.filter_has_at_in_ps(t0, l, S, ps, hm0)
          +hat = KU.filter_has_at_prop(t0, l, S, ps, hm0)
          +hwt0 = KU.eq_letter_of_mem(w, l, t0, ps, heq, hmp)
          KU.exact1_single_len_le(w, l, ps, S, t0, KU.has_not_at(t0, l, S), {==},
            hbu, hcd, hmp, hat, hwt0)
        case Con{+t1, +mr}:
          +hnd_ms : {KU.nat_nodup(t0 <> (t1 <> mr)) == True{} : Bool} =
            Equal.trans(Bool, KU.nat_nodup(t0 <> (t1 <> mr)),
              KU.nat_nodup(KU.filter_has_at(l, S, ps)), True{},
              Equal.cong(+List<Nat>, Bool, z => KU.nat_nodup(z),
                t0 <> (t1 <> mr), KU.filter_has_at(l, S, ps), ems),
              KU.filter_has_at_nodup(l, S, ps, hnd))
          +hn0 : {KU.mem_nat(t0, t1 <> mr) == False{} : Bool} =
            KU.not_true_eq_false(KU.mem_nat(t0, t1 <> mr),
              Logic.Proof.and_true_l(Bool.not(KU.mem_nat(t0, t1 <> mr)),
                KU.nat_nodup(t1 <> mr), hnd_ms))
          +hne01 = KU.or_false_l(Nat.is_eq(t0, t1), KU.mem_nat(t0, mr), hn0)
          +hm0 : {KU.mem_nat(t0, KU.filter_has_at(l, S, ps)) == True{} : Bool} =
            Equal.trans(Bool, KU.mem_nat(t0, KU.filter_has_at(l, S, ps)),
              KU.mem_nat(t0, t0 <> (t1 <> mr)), True{},
              Equal.cong(+List<Nat>, Bool, z => KU.mem_nat(t0, z),
                KU.filter_has_at(l, S, ps), t0 <> (t1 <> mr),
                Equal.sym(+List<Nat>, t0 <> (t1 <> mr), KU.filter_has_at(l, S, ps), ems)),
              KU.or_l(Nat.is_eq(t0, t0), KU.mem_nat(t0, t1 <> mr),
                NatProof.NatPrf.is_eq_refl(t0)))
          +hm1 : {KU.mem_nat(t1, KU.filter_has_at(l, S, ps)) == True{} : Bool} =
            Equal.trans(Bool, KU.mem_nat(t1, KU.filter_has_at(l, S, ps)),
              KU.mem_nat(t1, t0 <> (t1 <> mr)), True{},
              Equal.cong(+List<Nat>, Bool, z => KU.mem_nat(t1, z),
                KU.filter_has_at(l, S, ps), t0 <> (t1 <> mr),
                Equal.sym(+List<Nat>, t0 <> (t1 <> mr), KU.filter_has_at(l, S, ps), ems)),
              KU.or_r(Nat.is_eq(t1, t0), KU.mem_nat(t1, t1 <> mr),
                KU.or_l(Nat.is_eq(t1, t1), KU.mem_nat(t1, mr),
                  NatProof.NatPrf.is_eq_refl(t1))))
          +ht05 = KU.lt5_of_mem(t0, ps, hlt, KU.filter_has_at_in_ps(t0, l, S, ps, hm0))
          +ht15 = KU.lt5_of_mem(t1, ps, hlt, KU.filter_has_at_in_ps(t1, l, S, ps, hm1))
          +hat0 = KU.filter_has_at_prop(t0, l, S, ps, hm0)
          +hat1 = KU.filter_has_at_prop(t1, l, S, ps, hm1)
          +hpow : {Nat.is_le(KU.pow2(List.length(&2, Nat, KU.filter_has_at(l, S, ps))),
                             KU.prod_pfct(w, ps, S)) == True{} : Bool} =
            KU.pow2_filter_le_prod(w, l, ps, S, t0, t1,
              hS, hbu, hcd, ht05, ht15, hne01, hat0, hat1, hlt, heq)
          +hpow_ms : {Nat.is_le(KU.pow2(List.length(&2, Nat, t0 <> (t1 <> mr))),
                                KU.prod_pfct(w, ps, S)) == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(KU.prod_pfct(w, ps, S),
              KU.pow2(List.length(&2, Nat, KU.filter_has_at(l, S, ps))),
              KU.pow2(List.length(&2, Nat, t0 <> (t1 <> mr))),
              Equal.cong(+List<Nat>, Nat, z => KU.pow2(List.length(&2, Nat, z)),
                KU.filter_has_at(l, S, ps), t0 <> (t1 <> mr),
                Equal.sym(+List<Nat>, t0 <> (t1 <> mr), KU.filter_has_at(l, S, ps), ems)),
              hpow)
          +hsucc : {Nat.is_le(1n+List.length(&2, Nat, t0 <> (t1 <> mr)),
                              KU.pow2(List.length(&2, Nat, t0 <> (t1 <> mr)))) == True{} : Bool} =
            KU.succ_le_pow2(List.length(&2, Nat, t0 <> (t1 <> mr)),
              NatProof.Nat.is_le_zero_l(1n+List.length(&2, Nat, mr)))
          +hgt : {List.length(&2, +List<Feedback.Color>,
                    KU.y1_tup(w, l, ps) <> KU.g_tups(t0 <> (t1 <> mr), ps))
                  == 1n+List.length(&2, Nat, t0 <> (t1 <> mr)) : Nat} =
            Equal.cong(Nat, Nat, z => 1n+z,
              List.length(&2, +List<Feedback.Color>, KU.g_tups(t0 <> (t1 <> mr), ps)),
              List.length(&2, Nat, t0 <> (t1 <> mr)),
              KU.g_tups_len(t0 <> (t1 <> mr), ps))
          NatProof.Nat.is_le_eq_l(KU.prod_pfct(w, ps, S),
            1n+List.length(&2, Nat, t0 <> (t1 <> mr)),
            List.length(&2, +List<Feedback.Color>,
              KU.y1_tup(w, l, ps) <> KU.g_tups(t0 <> (t1 <> mr), ps)),
            Equal.sym(Nat,
              List.length(&2, +List<Feedback.Color>,
                KU.y1_tup(w, l, ps) <> KU.g_tups(t0 <> (t1 <> mr), ps)),
              1n+List.length(&2, Nat, t0 <> (t1 <> mr)), hgt),
            NatProof.Nat.is_le_trans(
              1n+List.length(&2, Nat, t0 <> (t1 <> mr)),
              KU.pow2(List.length(&2, Nat, t0 <> (t1 <> mr))),
              KU.prod_pfct(w, ps, S), hsucc, hpow_ms))

def KU.exact1_tuples_len_le(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +S: +List<+List<Nat>>,
    +hS: {KU.all_len5(S) == True{} : Bool},
    +hbu: {KU.has_absent(l, S) == False{} : Bool},
    +hcd: {KU.has_dup(l, S) == False{} : Bool},
    +hnd: {KU.nat_nodup(ps) == True{} : Bool},
    +hlt: {KU.all_lt5(ps) == True{} : Bool},
    +heq: {KU.all_eq_letter(w, l, ps) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, +List<Feedback.Color>, KU.exact1_tuples(w, l, ps, S)),
             KU.prod_pfct(w, ps, S)) == True{} : Bool}:
  KU.exact1_tuples_len_le_go(w, l, ps, S, KU.filter_has_at(l, S, ps), {==},
    hS, hbu, hcd, hnd, hlt, heq)

# --- Exact-1 coverage ---

# Find a position in `ps` where `s[i] == l`, if any.
def KU.find_match(+l: Nat, +s: +List<Nat>, +ps: +List<Nat>) -> Maybe<&2, Nat>:
  match ps:
    case Nil{}:
      None{}
    case Con{+i, +pt}:
      Feedback.Bool.case(Maybe<&2, Nat>, Nat.is_eq(KU.nth(i, s), l),
        Some{i}, KU.find_match(l, s, pt))

def KU.extract_eq_g_tup(+t: Nat, +l: Nat, +w: +List<Nat>, +s: +List<Nat>,
    +ps: +List<Nat>,
    +hw: {List.length(&2, Nat, w) == 5n : Nat},
    +hs: {List.length(&2, Nat, s) == 5n : Nat},
    +ht5: {Nat.is_lt(t, 5n) == True{} : Bool},
    +hc1: {KU.cnt(l, s) == 1n : Nat},
    +hwt: {KU.nth(t, w) == l : Nat},
    +hst: {KU.nth(t, s) == l : Nat},
    +hlt: {KU.all_lt5(ps) == True{} : Bool},
    +heq: {KU.all_eq_letter(w, l, ps) == True{} : Bool}) ->
  {KU.extract_cols(ps, Feedback.feedback(w, s)) == KU.g_tup(t, ps) : +List<Feedback.Color>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+u, +pt}:
      +hu5 = Logic.Proof.and_true_l(Nat.is_lt(u, 5n), KU.all_lt5(pt), hlt)
      +hltt = Logic.Proof.and_true_r(Nat.is_lt(u, 5n), KU.all_lt5(pt), hlt)
      +hwu0 = Logic.Proof.and_true_l(Nat.is_eq(KU.nth(u, w), l),
                KU.all_eq_letter(w, l, pt), heq)
      +heqt = Logic.Proof.and_true_r(Nat.is_eq(KU.nth(u, w), l),
                KU.all_eq_letter(w, l, pt), heq)
      +hwu = NatProof.NatPrf.is_eq_true(KU.nth(u, w), l, hwu0)
      +htw : {Nat.is_lt(t, List.length(&2, Nat, w)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(t, List.length(&2, Nat, w)), Nat.is_lt(t, 5n), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(t, z), List.length(&2, Nat, w), 5n, hw), ht5)
      +huw : {Nat.is_lt(u, List.length(&2, Nat, w)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(u, List.length(&2, Nat, w)), Nat.is_lt(u, 5n), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(u, z), List.length(&2, Nat, w), 5n, hw), hu5)
      +hl = Equal.trans(Nat, List.length(&2, Nat, w), 5n, List.length(&2, Nat, s),
              hw, Equal.sym(Nat, List.length(&2, Nat, s), 5n, hs))
      +eh = KU.exact1_green_at(t, u, l, w, s, htw, huw, hl, hc1, hwt, hst, hwu)
      +et = KU.extract_eq_g_tup(t, l, w, s, pt, hw, hs, ht5, hc1, hwt, hst, hltt, heqt)
      Equal.trans(+List<Feedback.Color>,
        KU.nth_col(u, Feedback.feedback(w, s)) <> KU.extract_cols(pt, Feedback.feedback(w, s)),
        Feedback.Bool.case(Feedback.Color, Nat.is_eq(u, t),
          Feedback.Green{}, Feedback.Gray{}) <> KU.extract_cols(pt, Feedback.feedback(w, s)),
        KU.g_tup(t, u <> pt),
        Equal.cong(Feedback.Color, +List<Feedback.Color>,
          c => c <> KU.extract_cols(pt, Feedback.feedback(w, s)),
          KU.nth_col(u, Feedback.feedback(w, s)),
          Feedback.Bool.case(Feedback.Color, Nat.is_eq(u, t),
            Feedback.Green{}, Feedback.Gray{}), eh),
        Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>,
          r => Feedback.Bool.case(Feedback.Color, Nat.is_eq(u, t),
                 Feedback.Green{}, Feedback.Gray{}) <> r,
          KU.extract_cols(pt, Feedback.feedback(w, s)), KU.g_tup(t, pt), et))

def KU.all_s_ne(+l: Nat, +s: +List<Nat>, +ps: +List<Nat>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{+u, +pt}:
      Bool.and(Bool.not(Nat.is_eq(KU.nth(u, s), l)), KU.all_s_ne(l, s, pt))

def KU.extract_eq_y1_tup(+l: Nat, +w: +List<Nat>, +s: +List<Nat>,
    +ps: +List<Nat>,
    +hw: {List.length(&2, Nat, w) == 5n : Nat},
    +hs: {List.length(&2, Nat, s) == 5n : Nat},
    +hc1: {KU.cnt(l, s) == 1n : Nat},
    +hgc0: {KU.gc(l, w, s) == 0n : Nat},
    +hlt: {KU.all_lt5(ps) == True{} : Bool},
    +heq: {KU.all_eq_letter(w, l, ps) == True{} : Bool},
    +hne: {KU.all_s_ne(l, s, ps) == True{} : Bool}) ->
  {KU.extract_cols(ps, Feedback.feedback(w, s)) == KU.y1_tup(w, l, ps) : +List<Feedback.Color>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+u, +pt}:
      +hu5 = Logic.Proof.and_true_l(Nat.is_lt(u, 5n), KU.all_lt5(pt), hlt)
      +hltt = Logic.Proof.and_true_r(Nat.is_lt(u, 5n), KU.all_lt5(pt), hlt)
      +hwu0 = Logic.Proof.and_true_l(Nat.is_eq(KU.nth(u, w), l),
                KU.all_eq_letter(w, l, pt), heq)
      +heqt = Logic.Proof.and_true_r(Nat.is_eq(KU.nth(u, w), l),
                KU.all_eq_letter(w, l, pt), heq)
      +hsu0 = Logic.Proof.and_true_l(Bool.not(Nat.is_eq(KU.nth(u, s), l)),
                KU.all_s_ne(l, s, pt), hne)
      +hnet = Logic.Proof.and_true_r(Bool.not(Nat.is_eq(KU.nth(u, s), l)),
                KU.all_s_ne(l, s, pt), hne)
      +hwu = NatProof.NatPrf.is_eq_true(KU.nth(u, w), l, hwu0)
      +hsu_ne = KU.not_true_eq_false(Nat.is_eq(KU.nth(u, s), l), hsu0)
      +huw : {Nat.is_lt(u, List.length(&2, Nat, w)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(u, List.length(&2, Nat, w)), Nat.is_lt(u, 5n), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(u, z), List.length(&2, Nat, w), 5n, hw), hu5)
      +hl = Equal.trans(Nat, List.length(&2, Nat, w), 5n, List.length(&2, Nat, s),
              hw, Equal.sym(Nat, List.length(&2, Nat, s), 5n, hs))
      +eh = KU.exact1_no_green(u, l, w, s, huw, hl, hc1, hgc0, hwu, hsu_ne)
      +et = KU.extract_eq_y1_tup(l, w, s, pt, hw, hs, hc1, hgc0, hltt, heqt, hnet)
      Equal.trans(+List<Feedback.Color>,
        KU.nth_col(u, Feedback.feedback(w, s)) <> KU.extract_cols(pt, Feedback.feedback(w, s)),
        Feedback.Bool.case(Feedback.Color, KU.occurs_before(l, u, w),
          Feedback.Gray{}, Feedback.Yellow{}) <> KU.extract_cols(pt, Feedback.feedback(w, s)),
        KU.y1_tup(w, l, u <> pt),
        Equal.cong(Feedback.Color, +List<Feedback.Color>,
          c => c <> KU.extract_cols(pt, Feedback.feedback(w, s)),
          KU.nth_col(u, Feedback.feedback(w, s)),
          Feedback.Bool.case(Feedback.Color, KU.occurs_before(l, u, w),
            Feedback.Gray{}, Feedback.Yellow{}), eh),
        Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>,
          r => Feedback.Bool.case(Feedback.Color, KU.occurs_before(l, u, w),
                 Feedback.Gray{}, Feedback.Yellow{}) <> r,
          KU.extract_cols(pt, Feedback.feedback(w, s)), KU.y1_tup(w, l, pt), et))

# --- Exact-1 coverage proof (`KU.exact1_tuples_mem`) ---

# `ps` covers every position `< 5` where `w[j] == l`:
# expressed as `KU.covers_letter_go(w, l, ps, k)` for `k = 5n`.
def KU.covers_letter_from(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>, +k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(
        Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(p, w), l),
          KU.mem_nat(p, ps), True{}),
        KU.covers_letter_from(w, l, ps, p))

def KU.covers_letter(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>) -> Bool:
  KU.covers_letter_from(w, l, ps, 5n)

def KU.lt_of_lt_succ_ne(+j: Nat, +p: Nat,
    +hlt: {Nat.is_lt(j, 1n+p) == True{} : Bool},
    +hne: {Nat.is_eq(j, p) == False{} : Bool}) ->
  {Nat.is_lt(j, p) == True{} : Bool}:
  match j p:
    case 0n 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        Logic.Proof.true_ne_false(hne))
    case 0n 1n+pp:
      {==}
    case 1n+jp 0n:
      Empty.absurd({Nat.is_lt(1n+jp, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_lt(jp, 0n), True{},
            Equal.sym(Bool, Nat.is_lt(jp, 0n), False{}, KU.nat_lt_zero_false(jp)), hlt)))
    case 1n+jp 1n+pp:
      KU.lt_of_lt_succ_ne(jp, pp, hlt, hne)

def KU.covers_letter_at_go(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>, +p: Nat, +j: Nat,
    b: Bool, +eb: {b == Nat.is_eq(j, p) : Bool},
    +hh: {Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(p, w), l),
            KU.mem_nat(p, ps), True{}) == True{} : Bool},
    +hjk: {Nat.is_lt(j, 1n+p) == True{} : Bool},
    +hwj: {Nat.is_eq(KU.nth(j, w), l) == True{} : Bool},
    ih: {Nat.is_lt(j, p) == True{} : Bool} -> {KU.mem_nat(j, ps) == True{} : Bool}) ->
  {KU.mem_nat(j, ps) == True{} : Bool}:
  match b:
    case True{}:
      +ejp = NatProof.NatPrf.is_eq_true(j, p, Equal.sym(Bool, True{}, Nat.is_eq(j, p), eb))
      +hwp : {Nat.is_eq(KU.nth(p, w), l) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(KU.nth(p, w), l), Nat.is_eq(KU.nth(j, w), l), True{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(KU.nth(z, w), l), p, j,
            Equal.sym(Nat, j, p, ejp)), hwj)
      +hmp : {KU.mem_nat(p, ps) == True{} : Bool} =
        Equal.trans(Bool, KU.mem_nat(p, ps),
          Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(p, w), l), KU.mem_nat(p, ps), True{}),
          True{},
          Equal.cong(Bool, Bool,
            x => Feedback.Bool.case(Bool, x, KU.mem_nat(p, ps), True{}),
            True{}, Nat.is_eq(KU.nth(p, w), l),
            Equal.sym(Bool, Nat.is_eq(KU.nth(p, w), l), True{}, hwp)), hh)
      Equal.trans(Bool, KU.mem_nat(j, ps), KU.mem_nat(p, ps), True{},
        Equal.cong(Nat, Bool, z => KU.mem_nat(z, ps), j, p, ejp), hmp)
    case False{}:
      ih(KU.lt_of_lt_succ_ne(j, p, hjk, Equal.sym(Bool, False{}, Nat.is_eq(j, p), eb)))

def KU.covers_letter_at(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>, +k: Nat, +j: Nat,
    +hc: {KU.covers_letter_from(w, l, ps, k) == True{} : Bool},
    +hjk: {Nat.is_lt(j, k) == True{} : Bool},
    +hwj: {Nat.is_eq(KU.nth(j, w), l) == True{} : Bool}) ->
  {KU.mem_nat(j, ps) == True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd({KU.mem_nat(j, ps) == True{} : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{},
            Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, KU.nat_lt_zero_false(j)), hjk)))
    case 1n+p:
      +hh = Logic.Proof.and_true_l(
              Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(p, w), l),
                KU.mem_nat(p, ps), True{}),
              KU.covers_letter_from(w, l, ps, p), hc)
      +ht = Logic.Proof.and_true_r(
              Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(p, w), l),
                KU.mem_nat(p, ps), True{}),
              KU.covers_letter_from(w, l, ps, p), hc)
      KU.covers_letter_at_go(w, l, ps, p, j, Nat.is_eq(j, p), {==}, hh, hjk, hwj,
        hlt => KU.covers_letter_at(w, l, ps, p, j, ht, hlt, hwj))

def KU.all_s_ne_at(+l: Nat, +s: +List<Nat>, +ps: +List<Nat>, +u: Nat,
    +hne: {KU.all_s_ne(l, s, ps) == True{} : Bool},
    +hm: {KU.mem_nat(u, ps) == True{} : Bool}) ->
  {Nat.is_eq(KU.nth(u, s), l) == False{} : Bool}:
  match ps:
    case Nil{}:
      Empty.absurd({Nat.is_eq(KU.nth(u, s), l) == False{} : Bool},
        Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      +hh = Logic.Proof.and_true_l(Bool.not(Nat.is_eq(KU.nth(h, s), l)),
              KU.all_s_ne(l, s, t), hne)
      +ht = Logic.Proof.and_true_r(Bool.not(Nat.is_eq(KU.nth(h, s), l)),
              KU.all_s_ne(l, s, t), hne)
      KU.or_elim({Nat.is_eq(KU.nth(u, s), l) == False{} : Bool},
        Nat.is_eq(u, h), KU.mem_nat(u, t), hm,
        huh =>
          +euh = NatProof.NatPrf.is_eq_true(u, h, huh)
          Equal.trans(Bool, Nat.is_eq(KU.nth(u, s), l), Nat.is_eq(KU.nth(h, s), l), False{},
            Equal.cong(Nat, Bool, z => Nat.is_eq(KU.nth(z, s), l), u, h, euh),
            KU.not_true_eq_false(Nat.is_eq(KU.nth(h, s), l), hh)),
        hmt => KU.all_s_ne_at(l, s, t, u, ht, hmt))

# If `s[u] != l` for every `u` in `ps` and `ps` covers every `j < 5` with `w[j] == l`,
# then `KU.gc(l, w, s) == 0n`.
def KU.gc_term_zero_at(+l: Nat, +g: Nat, +s: Nat, b: Bool,
    +eb: {b == Nat.is_eq(g, l) : Bool},
    himp: {Nat.is_eq(g, l) == True{} : Bool} -> {Nat.is_eq(s, l) == False{} : Bool}) ->
  {Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g)) == False{} : Bool}:
  match b:
    case True{}:
      +hgl = Equal.sym(Bool, True{}, Nat.is_eq(g, l), eb)
      +egl = NatProof.NatPrf.is_eq_true(g, l, hgl)
      +hsl = himp(hgl)
      +hgs : {Nat.is_eq(g, s) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(g, s), Nat.is_eq(s, l), False{},
          Equal.trans(Bool, Nat.is_eq(g, s), Nat.is_eq(s, g), Nat.is_eq(s, l),
            KU.nat_eq_sym(g, s),
            Equal.cong(Nat, Bool, z => Nat.is_eq(s, z), g, l, egl)), hsl)
      Equal.cong(Bool, Bool, x => Bool.and(x, Nat.is_eq(l, g)),
        Nat.is_eq(g, s), False{}, hgs)
    case False{}:
      +hlg : {Nat.is_eq(l, g) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(l, g), Nat.is_eq(g, l), False{},
          KU.nat_eq_sym(l, g), Equal.sym(Bool, False{}, Nat.is_eq(g, l), eb))
      Equal.trans(Bool, Bool.and(Nat.is_eq(g, s), Nat.is_eq(l, g)),
        Bool.and(Nat.is_eq(g, s), False{}), False{},
        Equal.cong(Bool, Bool, x => Bool.and(Nat.is_eq(g, s), x),
          Nat.is_eq(l, g), False{}, hlg),
        KU.and_false_r(Nat.is_eq(g, s)))

# Destructure any length-5 Nat list into its five elements.
def KU.with_len5(-R: Type, +xs: +List<Nat>,
    +h: {List.length(&2, Nat, xs) == 5n : Nat},
    k: @x0: Nat -> @x1: Nat -> @x2: Nat -> @x3: Nat -> @x4: Nat ->
       {xs == x0 <> (x1 <> (x2 <> (x3 <> (x4 <> Nil{})))) : +List<Nat>} -> R) -> R:
  match xs:
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}}:
      k(x0, x1, x2, x3, x4, {==})
    case Nil{}:
      Empty.absurd(R, NatProof.NatPrf.zero_ne_succ(4n, h))
    case Con{_, Nil{}}:
      Empty.absurd(R, NatProof.NatPrf.zero_ne_succ(3n,
        Equal.cong(Nat, Nat, NatProof.NatPrf.pred, 1n, 5n, h)))
    case Con{_, Con{_, Nil{}}}:
      Empty.absurd(R, NatProof.NatPrf.zero_ne_succ(2n,
        Equal.cong(Nat, Nat, x => NatProof.NatPrf.pred(NatProof.NatPrf.pred(x)), 2n, 5n, h)))
    case Con{_, Con{_, Con{_, Nil{}}}}:
      Empty.absurd(R, NatProof.NatPrf.zero_ne_succ(1n,
        Equal.cong(Nat, Nat,
          x => NatProof.NatPrf.pred(NatProof.NatPrf.pred(NatProof.NatPrf.pred(x))), 3n, 5n, h)))
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      Empty.absurd(R, NatProof.NatPrf.zero_ne_succ(0n,
        Equal.cong(Nat, Nat,
          x => NatProof.NatPrf.pred(NatProof.NatPrf.pred(
                 NatProof.NatPrf.pred(NatProof.NatPrf.pred(x)))), 4n, 5n, h)))
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, +r}}}}}}:
      +e1 = Equal.cong(Nat, Nat,
              x => NatProof.NatPrf.pred(NatProof.NatPrf.pred(
                     NatProof.NatPrf.pred(NatProof.NatPrf.pred(NatProof.NatPrf.pred(x))))),
              6n+List.length(&2, Nat, r), 5n, h)
      Empty.absurd(R, NatProof.NatPrf.zero_ne_succ(List.length(&2, Nat, r),
        Equal.sym(Nat, 1n+List.length(&2, Nat, r), 0n, e1)))

def KU.gc_zero_5_lit(+l: Nat, +w0: Nat, +w1: Nat, +w2: Nat, +w3: Nat, +w4: Nat,
    +s0: Nat, +s1: Nat, +s2: Nat, +s3: Nat, +s4: Nat, +ps: +List<Nat>,
    +hcov: {KU.covers_letter(w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{})))), l, ps) == True{} : Bool},
    +hne: {KU.all_s_ne(l, s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{})))), ps) == True{} : Bool}) ->
  {KU.gc(l, w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{})))),
            s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))) == 0n : Nat}:
  +ww : +List<Nat> = w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{}))))
  +ss : +List<Nat> = s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))
  +f0 = KU.gc_term_zero_at(l, w0, s0, Nat.is_eq(w0, l), {==},
          h => KU.all_s_ne_at(l, ss, ps, 0n, hne,
                 KU.covers_letter_at(ww, l, ps, 5n, 0n, hcov, {==}, h)))
  +f1 = KU.gc_term_zero_at(l, w1, s1, Nat.is_eq(w1, l), {==},
          h => KU.all_s_ne_at(l, ss, ps, 1n, hne,
                 KU.covers_letter_at(ww, l, ps, 5n, 1n, hcov, {==}, h)))
  +f2 = KU.gc_term_zero_at(l, w2, s2, Nat.is_eq(w2, l), {==},
          h => KU.all_s_ne_at(l, ss, ps, 2n, hne,
                 KU.covers_letter_at(ww, l, ps, 5n, 2n, hcov, {==}, h)))
  +f3 = KU.gc_term_zero_at(l, w3, s3, Nat.is_eq(w3, l), {==},
          h => KU.all_s_ne_at(l, ss, ps, 3n, hne,
                 KU.covers_letter_at(ww, l, ps, 5n, 3n, hcov, {==}, h)))
  +f4 = KU.gc_term_zero_at(l, w4, s4, Nat.is_eq(w4, l), {==},
          h => KU.all_s_ne_at(l, ss, ps, 4n, hne,
                 KU.covers_letter_at(ww, l, ps, 5n, 4n, hcov, {==}, h)))
  +e4 : {KU.gc(l, w4 <> Nil{}, s4 <> Nil{}) == 0n : Nat} =
    Equal.cong(Bool, Nat, x => Nat.add(KU.b2n(x), 0n),
      Bool.and(Nat.is_eq(w4, s4), Nat.is_eq(l, w4)), False{}, f4)
  +e3 : {KU.gc(l, w3 <> (w4 <> Nil{}), s3 <> (s4 <> Nil{})) == 0n : Nat} =
    Equal.trans(Nat,
      Nat.add(KU.b2n(Bool.and(Nat.is_eq(w3, s3), Nat.is_eq(l, w3))),
              KU.gc(l, w4 <> Nil{}, s4 <> Nil{})),
      KU.gc(l, w4 <> Nil{}, s4 <> Nil{}), 0n,
      Equal.cong(Bool, Nat, x => Nat.add(KU.b2n(x), KU.gc(l, w4 <> Nil{}, s4 <> Nil{})),
        Bool.and(Nat.is_eq(w3, s3), Nat.is_eq(l, w3)), False{}, f3), e4)
  +e2 : {KU.gc(l, w2 <> (w3 <> (w4 <> Nil{})), s2 <> (s3 <> (s4 <> Nil{}))) == 0n : Nat} =
    Equal.trans(Nat,
      Nat.add(KU.b2n(Bool.and(Nat.is_eq(w2, s2), Nat.is_eq(l, w2))),
              KU.gc(l, w3 <> (w4 <> Nil{}), s3 <> (s4 <> Nil{}))),
      KU.gc(l, w3 <> (w4 <> Nil{}), s3 <> (s4 <> Nil{})), 0n,
      Equal.cong(Bool, Nat,
        x => Nat.add(KU.b2n(x), KU.gc(l, w3 <> (w4 <> Nil{}), s3 <> (s4 <> Nil{}))),
        Bool.and(Nat.is_eq(w2, s2), Nat.is_eq(l, w2)), False{}, f2), e3)
  +e1 : {KU.gc(l, w1 <> (w2 <> (w3 <> (w4 <> Nil{}))),
                  s1 <> (s2 <> (s3 <> (s4 <> Nil{})))) == 0n : Nat} =
    Equal.trans(Nat,
      Nat.add(KU.b2n(Bool.and(Nat.is_eq(w1, s1), Nat.is_eq(l, w1))),
              KU.gc(l, w2 <> (w3 <> (w4 <> Nil{})), s2 <> (s3 <> (s4 <> Nil{})))),
      KU.gc(l, w2 <> (w3 <> (w4 <> Nil{})), s2 <> (s3 <> (s4 <> Nil{}))), 0n,
      Equal.cong(Bool, Nat,
        x => Nat.add(KU.b2n(x),
               KU.gc(l, w2 <> (w3 <> (w4 <> Nil{})), s2 <> (s3 <> (s4 <> Nil{})))),
        Bool.and(Nat.is_eq(w1, s1), Nat.is_eq(l, w1)), False{}, f1), e2)
  Equal.trans(Nat,
    Nat.add(KU.b2n(Bool.and(Nat.is_eq(w0, s0), Nat.is_eq(l, w0))),
            KU.gc(l, w1 <> (w2 <> (w3 <> (w4 <> Nil{}))),
                     s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))),
    KU.gc(l, w1 <> (w2 <> (w3 <> (w4 <> Nil{}))),
             s1 <> (s2 <> (s3 <> (s4 <> Nil{})))), 0n,
    Equal.cong(Bool, Nat,
      x => Nat.add(KU.b2n(x),
             KU.gc(l, w1 <> (w2 <> (w3 <> (w4 <> Nil{}))),
                      s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))),
      Bool.and(Nat.is_eq(w0, s0), Nat.is_eq(l, w0)), False{}, f0), e1)

def KU.gc_zero_5(+l: Nat, +w: +List<Nat>, +s: +List<Nat>, +ps: +List<Nat>,
    +hw: {List.length(&2, Nat, w) == 5n : Nat},
    +hs: {List.length(&2, Nat, s) == 5n : Nat},
    +hcov: {KU.covers_letter(w, l, ps) == True{} : Bool},
    +hne: {KU.all_s_ne(l, s, ps) == True{} : Bool}) ->
  {KU.gc(l, w, s) == 0n : Nat}:
  KU.with_len5({KU.gc(l, w, s) == 0n : Nat}, w, hw,
    +w0 => +w1 => +w2 => +w3 => +w4 => +ew =>
    KU.with_len5({KU.gc(l, w, s) == 0n : Nat}, s, hs,
      +s0 => +s1 => +s2 => +s3 => +s4 => +es =>
      +hcov2 : {KU.covers_letter(w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{})))), l, ps)
                == True{} : Bool} =
        Equal.trans(Bool,
          KU.covers_letter(w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{})))), l, ps),
          KU.covers_letter(w, l, ps), True{},
          Equal.cong(+List<Nat>, Bool, z => KU.covers_letter(z, l, ps),
            w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{})))), w,
            Equal.sym(+List<Nat>, w, w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{})))), ew)),
          hcov)
      +hne2 : {KU.all_s_ne(l, s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{})))), ps)
               == True{} : Bool} =
        Equal.trans(Bool,
          KU.all_s_ne(l, s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{})))), ps),
          KU.all_s_ne(l, s, ps), True{},
          Equal.cong(+List<Nat>, Bool, z => KU.all_s_ne(l, z, ps),
            s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{})))), s,
            Equal.sym(+List<Nat>, s, s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{})))), es)),
          hne)
      Equal.trans(Nat, KU.gc(l, w, s),
        KU.gc(l, w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{})))),
                 s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))), 0n,
        Equal.trans(Nat, KU.gc(l, w, s),
          KU.gc(l, w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{})))), s),
          KU.gc(l, w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{})))),
                   s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{}))))),
          Equal.cong(+List<Nat>, Nat, z => KU.gc(l, z, s),
            w, w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{})))), ew),
          Equal.cong(+List<Nat>, Nat,
            z => KU.gc(l, w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{})))), z),
            s, s0 <> (s1 <> (s2 <> (s3 <> (s4 <> Nil{})))), es)),
        KU.gc_zero_5_lit(l, w0, w1, w2, w3, w4, s0, s1, s2, s3, s4, ps, hcov2, hne2))))


# Either `s` matches `l` at some `t in ps`, or `KU.all_s_ne(l, s, ps) == True`.
def KU.find_match_spec_go(-R: Type, +l: Nat, +s: +List<Nat>, +i: Nat, +pt: +List<Nat>,
    b: Bool, +eb: {b == Nat.is_eq(KU.nth(i, s), l) : Bool},
    k_hit: @t: Nat -> {KU.mem_nat(t, i <> pt) == True{} : Bool} ->
           {Nat.is_eq(KU.nth(t, s), l) == True{} : Bool} -> R,
    k_none: {KU.all_s_ne(l, s, i <> pt) == True{} : Bool} -> R,
    ih: (@t: Nat -> {KU.mem_nat(t, pt) == True{} : Bool} ->
         {Nat.is_eq(KU.nth(t, s), l) == True{} : Bool} -> R) ->
        ({KU.all_s_ne(l, s, pt) == True{} : Bool} -> R) -> R) -> R:
  match b:
    case True{}:
      k_hit(i, KU.or_l(Nat.is_eq(i, i), KU.mem_nat(i, pt), NatProof.NatPrf.is_eq_refl(i)),
        Equal.sym(Bool, True{}, Nat.is_eq(KU.nth(i, s), l), eb))
    case False{}:
      +hf = Equal.sym(Bool, False{}, Nat.is_eq(KU.nth(i, s), l), eb)
      ih(+t => +hmt => +heq => k_hit(t, KU.or_r(Nat.is_eq(t, i), KU.mem_nat(t, pt), hmt), heq),
         +hne => k_none(Logic.Proof.and_intro(
                  Bool.not(Nat.is_eq(KU.nth(i, s), l)), KU.all_s_ne(l, s, pt),
                  Equal.cong(Bool, Bool, x => Bool.not(x),
                    Nat.is_eq(KU.nth(i, s), l), False{}, hf), hne)))

def KU.find_match_spec(-R: Type, +l: Nat, +s: +List<Nat>, +ps: +List<Nat>,
    k_hit: @t: Nat -> {KU.mem_nat(t, ps) == True{} : Bool} ->
           {Nat.is_eq(KU.nth(t, s), l) == True{} : Bool} -> R,
    k_none: {KU.all_s_ne(l, s, ps) == True{} : Bool} -> R) -> R:
  match ps:
    case Nil{}:
      k_none({==})
    case Con{+i, +pt}:
      KU.find_match_spec_go(R, l, s, i, pt, Nat.is_eq(KU.nth(i, s), l), {==},
        k_hit, k_none,
        kh => kn => KU.find_match_spec(R, l, s, pt, kh, kn))

def KU.mem_g_single_go(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +S: +List<+List<Nat>>, +t0: Nat, b: Bool) ->
  {KU.mem_fb(KU.g_tup(t0, ps),
     Feedback.Bool.case(+List<+List<Feedback.Color>>, b,
       KU.y1_tup(w, l, ps) <> (KU.g_tup(t0, ps) <> Nil{}),
       KU.g_tup(t0, ps) <> Nil{})) == True{} : Bool}:
  match b:
    case True{}:
      KU.or_r(Feedback.feedback_eq(KU.g_tup(t0, ps), KU.y1_tup(w, l, ps)),
        Bool.or(Feedback.feedback_eq(KU.g_tup(t0, ps), KU.g_tup(t0, ps)), False{}),
        KU.or_l(Feedback.feedback_eq(KU.g_tup(t0, ps), KU.g_tup(t0, ps)), False{},
          KU.feedback_eq_refl(KU.g_tup(t0, ps))))
    case False{}:
      KU.or_l(Feedback.feedback_eq(KU.g_tup(t0, ps), KU.g_tup(t0, ps)), False{},
        KU.feedback_eq_refl(KU.g_tup(t0, ps)))

def KU.exact1_mem_g(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +S: +List<+List<Nat>>, +t: Nat, +ms: +List<Nat>,
    +hm: {KU.mem_nat(t, ms) == True{} : Bool}) ->
  {KU.mem_fb(KU.g_tup(t, ps), KU.exact1_tuples_of(w, l, ps, S, ms)) == True{} : Bool}:
  match ms:
    case Nil{}:
      Empty.absurd(
        {KU.mem_fb(KU.g_tup(t, ps), KU.y1_tup(w, l, ps) <> Nil{}) == True{} : Bool},
        Logic.Proof.false_ne_true(hm))
    case Con{+t0, +mt}:
      match mt:
        case Nil{}:
          +ht0 : {Nat.is_eq(t, t0) == True{} : Bool} =
            KU.or_elim({Nat.is_eq(t, t0) == True{} : Bool},
              Nat.is_eq(t, t0), False{}, hm,
              h => h,
              hf => Empty.absurd({Nat.is_eq(t, t0) == True{} : Bool},
                      Logic.Proof.false_ne_true(hf)))
          +et : {t == t0 : Nat} = NatProof.NatPrf.is_eq_true(t, t0, ht0)
          Equal.trans(Bool,
            KU.mem_fb(KU.g_tup(t, ps),
              Feedback.Bool.case(+List<+List<Feedback.Color>>, KU.has_not_at(t0, l, S),
                KU.y1_tup(w, l, ps) <> (KU.g_tup(t0, ps) <> Nil{}),
                KU.g_tup(t0, ps) <> Nil{})),
            KU.mem_fb(KU.g_tup(t0, ps),
              Feedback.Bool.case(+List<+List<Feedback.Color>>, KU.has_not_at(t0, l, S),
                KU.y1_tup(w, l, ps) <> (KU.g_tup(t0, ps) <> Nil{}),
                KU.g_tup(t0, ps) <> Nil{})),
            True{},
            Equal.cong(Nat, Bool,
              z => KU.mem_fb(KU.g_tup(z, ps),
                     Feedback.Bool.case(+List<+List<Feedback.Color>>, KU.has_not_at(t0, l, S),
                       KU.y1_tup(w, l, ps) <> (KU.g_tup(t0, ps) <> Nil{}),
                       KU.g_tup(t0, ps) <> Nil{})),
              t, t0, et),
            KU.mem_g_single_go(w, l, ps, S, t0, KU.has_not_at(t0, l, S)))
        case Con{+t1, +mr}:
          KU.or_r(Feedback.feedback_eq(KU.g_tup(t, ps), KU.y1_tup(w, l, ps)),
            KU.mem_fb(KU.g_tup(t, ps), KU.g_tups(t0 <> (t1 <> mr), ps)),
            KU.mem_g_tups(t, t0 <> (t1 <> mr), ps, hm))

def KU.exact1_mem_y1(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +s: +List<Nat>, +S: +List<+List<Nat>>, +ms: +List<Nat>,
    +ems: {ms == KU.filter_has_at(l, S, ps) : +List<Nat>},
    +hms: {KU.mem_word(s, S) == True{} : Bool},
    +hne: {KU.all_s_ne(l, s, ps) == True{} : Bool}) ->
  {KU.mem_fb(KU.y1_tup(w, l, ps), KU.exact1_tuples_of(w, l, ps, S, ms)) == True{} : Bool}:
  match ms:
    case Nil{}:
      KU.or_l(Feedback.feedback_eq(KU.y1_tup(w, l, ps), KU.y1_tup(w, l, ps)), False{},
        KU.feedback_eq_refl(KU.y1_tup(w, l, ps)))
    case Con{+t0, +mt}:
      match mt:
        case Nil{}:
          +hm0 : {KU.mem_nat(t0, KU.filter_has_at(l, S, ps)) == True{} : Bool} =
            Equal.trans(Bool, KU.mem_nat(t0, KU.filter_has_at(l, S, ps)),
              KU.mem_nat(t0, t0 <> Nil{}), True{},
              Equal.cong(+List<Nat>, Bool, z => KU.mem_nat(t0, z),
                KU.filter_has_at(l, S, ps), t0 <> Nil{},
                Equal.sym(+List<Nat>, t0 <> Nil{}, KU.filter_has_at(l, S, ps), ems)),
              KU.or_l(Nat.is_eq(t0, t0), False{}, NatProof.NatPrf.is_eq_refl(t0)))
          +hmp = KU.filter_has_at_in_ps(t0, l, S, ps, hm0)
          +hst0_ne = KU.all_s_ne_at(l, s, ps, t0, hne, hmp)
          +hnot0 : {KU.has_not_at(t0, l, S) == True{} : Bool} =
            KU.has_not_at_of_mem(t0, l, s, S, hms, hst0_ne)
          Equal.trans(Bool,
            KU.mem_fb(KU.y1_tup(w, l, ps),
              Feedback.Bool.case(+List<+List<Feedback.Color>>, KU.has_not_at(t0, l, S),
                KU.y1_tup(w, l, ps) <> (KU.g_tup(t0, ps) <> Nil{}),
                KU.g_tup(t0, ps) <> Nil{})),
            KU.mem_fb(KU.y1_tup(w, l, ps),
              KU.y1_tup(w, l, ps) <> (KU.g_tup(t0, ps) <> Nil{})),
            True{},
            Equal.cong(Bool, Bool,
              b => KU.mem_fb(KU.y1_tup(w, l, ps),
                     Feedback.Bool.case(+List<+List<Feedback.Color>>, b,
                       KU.y1_tup(w, l, ps) <> (KU.g_tup(t0, ps) <> Nil{}),
                       KU.g_tup(t0, ps) <> Nil{})),
              KU.has_not_at(t0, l, S), True{}, hnot0),
            KU.or_l(Feedback.feedback_eq(KU.y1_tup(w, l, ps), KU.y1_tup(w, l, ps)),
              KU.mem_fb(KU.y1_tup(w, l, ps), KU.g_tup(t0, ps) <> Nil{}),
              KU.feedback_eq_refl(KU.y1_tup(w, l, ps))))
        case Con{+t1, +mr}:
          KU.or_l(Feedback.feedback_eq(KU.y1_tup(w, l, ps), KU.y1_tup(w, l, ps)),
            KU.mem_fb(KU.y1_tup(w, l, ps), KU.g_tups(t0 <> (t1 <> mr), ps)),
            KU.feedback_eq_refl(KU.y1_tup(w, l, ps)))

def KU.exact1_tuples_mem(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +s: +List<Nat>, +S: +List<+List<Nat>>,
    +hw: {List.length(&2, Nat, w) == 5n : Nat},
    +hs: {List.length(&2, Nat, s) == 5n : Nat},
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hbu: {KU.has_absent(l, S) == False{} : Bool},
    +hcd: {KU.has_dup(l, S) == False{} : Bool},
    +hlt: {KU.all_lt5(ps) == True{} : Bool},
    +heq: {KU.all_eq_letter(w, l, ps) == True{} : Bool},
    +hcov: {KU.covers_letter(w, l, ps) == True{} : Bool}) ->
  {KU.mem_fb(KU.extract_cols(ps, Feedback.feedback(w, s)),
             KU.exact1_tuples(w, l, ps, S)) == True{} : Bool}:
  +hc1 = KU.cnt_eq_one_of_mem(l, s, S, hm, hbu, hcd)
  KU.find_match_spec(
    {KU.mem_fb(KU.extract_cols(ps, Feedback.feedback(w, s)),
               KU.exact1_tuples(w, l, ps, S)) == True{} : Bool},
    l, s, ps,
    +t => +hmt => +heqt =>
      +ht5 = KU.lt5_of_mem(t, ps, hlt, hmt)
      +hwt = KU.eq_letter_of_mem(w, l, t, ps, heq, hmt)
      +hst = NatProof.NatPrf.is_eq_true(KU.nth(t, s), l, heqt)
      +hat = KU.has_at_of_mem(t, l, s, S, hm, heqt)
      +hmf = KU.mem_filter_has_at(t, l, S, ps, hmt, hat)
      +eex = KU.extract_eq_g_tup(t, l, w, s, ps, hw, hs, ht5, hc1, hwt, hst, hlt, heq)
      Equal.trans(Bool,
        KU.mem_fb(KU.extract_cols(ps, Feedback.feedback(w, s)),
                  KU.exact1_tuples(w, l, ps, S)),
        KU.mem_fb(KU.g_tup(t, ps), KU.exact1_tuples(w, l, ps, S)), True{},
        Equal.cong(+List<Feedback.Color>, Bool,
          z => KU.mem_fb(z, KU.exact1_tuples(w, l, ps, S)),
          KU.extract_cols(ps, Feedback.feedback(w, s)), KU.g_tup(t, ps), eex),
        KU.exact1_mem_g(w, l, ps, S, t, KU.filter_has_at(l, S, ps), hmf)),
    +hne =>
      +hgc0 = KU.gc_zero_5(l, w, s, ps, hw, hs, hcov, hne)
      +eex = KU.extract_eq_y1_tup(l, w, s, ps, hw, hs, hc1, hgc0, hlt, heq, hne)
      Equal.trans(Bool,
        KU.mem_fb(KU.extract_cols(ps, Feedback.feedback(w, s)),
                  KU.exact1_tuples(w, l, ps, S)),
        KU.mem_fb(KU.y1_tup(w, l, ps), KU.exact1_tuples(w, l, ps, S)), True{},
        Equal.cong(+List<Feedback.Color>, Bool,
          z => KU.mem_fb(z, KU.exact1_tuples(w, l, ps, S)),
          KU.extract_cols(ps, Feedback.feedback(w, s)), KU.y1_tup(w, l, ps), eex),
        KU.exact1_mem_y1(w, l, ps, s, S, KU.filter_has_at(l, S, ps), {==}, hm, hne)))

# --- Unified per-letter tuple cover `KU.letter_tuples` ---

def KU.letter_tuples(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +S: +List<+List<Nat>>) -> +List<+List<Feedback.Color>>:
  Feedback.Bool.case(+List<+List<Feedback.Color>>,
    Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)),
    KU.cart_pos(w, ps, S),
    KU.exact1_tuples(w, l, ps, S))

def KU.cls_norm_of_or(+cls: KU.Cls, +l: Nat, +S: +List<+List<Nat>>,
    +hor: {Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)) == True{} : Bool}) ->
  {KU.cls_norm(cls, l, S) == True{} : Bool}:
  match cls:
    case CUniq{}:
      {==}
    case CFirst{}:
      hor
    case CLater{}:
      {==}

def KU.all_cls_norm_of_or(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +S: +List<+List<Nat>>,
    +heq: {KU.all_eq_letter(w, l, ps) == True{} : Bool},
    +hor: {Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)) == True{} : Bool}) ->
  {KU.all_cls_norm(w, ps, S) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+i, +pt}:
      +hwi0 = Logic.Proof.and_true_l(Nat.is_eq(KU.nth(i, w), l),
                KU.all_eq_letter(w, l, pt), heq)
      +heqt = Logic.Proof.and_true_r(Nat.is_eq(KU.nth(i, w), l),
                KU.all_eq_letter(w, l, pt), heq)
      +hwi = NatProof.NatPrf.is_eq_true(KU.nth(i, w), l, hwi0)
      +hn0 : {KU.cls_norm(KU.cls_of(w, i), KU.nth(i, w), S) == True{} : Bool} =
        Equal.trans(Bool,
          KU.cls_norm(KU.cls_of(w, i), KU.nth(i, w), S),
          KU.cls_norm(KU.cls_of(w, i), l, S), True{},
          Equal.cong(Nat, Bool, z => KU.cls_norm(KU.cls_of(w, i), z, S),
            KU.nth(i, w), l, hwi),
          KU.cls_norm_of_or(KU.cls_of(w, i), l, S, hor))
      Logic.Proof.and_intro(
        KU.cls_norm(KU.cls_of(w, i), KU.nth(i, w), S),
        KU.all_cls_norm(w, pt, S),
        hn0, KU.all_cls_norm_of_or(w, l, pt, S, heqt, hor))

def KU.letter_tuples_len_le_go(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +S: +List<+List<Nat>>, b: Bool,
    +eb: {b == Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)) : Bool},
    +hS: {KU.all_len5(S) == True{} : Bool},
    +hnd: {KU.nat_nodup(ps) == True{} : Bool},
    +hlt: {KU.all_lt5(ps) == True{} : Bool},
    +heq: {KU.all_eq_letter(w, l, ps) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, +List<Feedback.Color>,
     Feedback.Bool.case(+List<+List<Feedback.Color>>, b,
       KU.cart_pos(w, ps, S), KU.exact1_tuples(w, l, ps, S))),
     KU.prod_pfct(w, ps, S)) == True{} : Bool}:
  match b:
    case True{}:
      KU.cart_pos_len_le(w, ps, S)
    case False{}:
      +hf = Equal.sym(Bool, False{}, Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)), eb)
      +hbu = KU.or_false_l(KU.has_absent(l, S), KU.has_dup(l, S), hf)
      +hcd = KU.or_false_r(KU.has_absent(l, S), KU.has_dup(l, S), hf)
      KU.exact1_tuples_len_le(w, l, ps, S, hS, hbu, hcd, hnd, hlt, heq)

def KU.letter_tuples_len_le(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +S: +List<+List<Nat>>,
    +hS: {KU.all_len5(S) == True{} : Bool},
    +hnd: {KU.nat_nodup(ps) == True{} : Bool},
    +hlt: {KU.all_lt5(ps) == True{} : Bool},
    +heq: {KU.all_eq_letter(w, l, ps) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, +List<Feedback.Color>, KU.letter_tuples(w, l, ps, S)),
             KU.prod_pfct(w, ps, S)) == True{} : Bool}:
  KU.letter_tuples_len_le_go(w, l, ps, S,
    Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)), {==}, hS, hnd, hlt, heq)

def KU.letter_tuples_mem_go(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +s: +List<Nat>, +S: +List<+List<Nat>>, b: Bool,
    +eb: {b == Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)) : Bool},
    +hw: {List.length(&2, Nat, w) == 5n : Nat},
    +hs: {List.length(&2, Nat, s) == 5n : Nat},
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hlt: {KU.all_lt5(ps) == True{} : Bool},
    +heq: {KU.all_eq_letter(w, l, ps) == True{} : Bool},
    +hcov: {KU.covers_letter(w, l, ps) == True{} : Bool}) ->
  {KU.mem_fb(KU.extract_cols(ps, Feedback.feedback(w, s)),
     Feedback.Bool.case(+List<+List<Feedback.Color>>, b,
       KU.cart_pos(w, ps, S), KU.exact1_tuples(w, l, ps, S))) == True{} : Bool}:
  match b:
    case True{}:
      +hor = Equal.sym(Bool, True{}, Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)), eb)
      KU.extract_in_cart_pos(w, ps, s, S, hw, hs, hlt, hm,
        KU.all_cls_norm_of_or(w, l, ps, S, heq, hor))
    case False{}:
      +hf = Equal.sym(Bool, False{}, Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)), eb)
      +hbu = KU.or_false_l(KU.has_absent(l, S), KU.has_dup(l, S), hf)
      +hcd = KU.or_false_r(KU.has_absent(l, S), KU.has_dup(l, S), hf)
      KU.exact1_tuples_mem(w, l, ps, s, S, hw, hs, hm, hbu, hcd, hlt, heq, hcov)

def KU.letter_tuples_mem(+w: +List<Nat>, +l: Nat, +ps: +List<Nat>,
    +s: +List<Nat>, +S: +List<+List<Nat>>,
    +hw: {List.length(&2, Nat, w) == 5n : Nat},
    +hs: {List.length(&2, Nat, s) == 5n : Nat},
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hlt: {KU.all_lt5(ps) == True{} : Bool},
    +heq: {KU.all_eq_letter(w, l, ps) == True{} : Bool},
    +hcov: {KU.covers_letter(w, l, ps) == True{} : Bool}) ->
  {KU.mem_fb(KU.extract_cols(ps, Feedback.feedback(w, s)),
             KU.letter_tuples(w, l, ps, S)) == True{} : Bool}:
  KU.letter_tuples_mem_go(w, l, ps, s, S,
    Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)), {==},
    hw, hs, hm, hlt, heq, hcov)

# --- Partitioning remaining positions by head letter: `KU.cover_go` ---

def KU.filter_eq(+w: +List<Nat>, +l: Nat, +xs: +List<Nat>) -> +List<Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+i, +t}:
      Feedback.Bool.case(+List<Nat>, Nat.is_eq(KU.nth(i, w), l),
        i <> KU.filter_eq(w, l, t), KU.filter_eq(w, l, t))

def KU.filter_ne(+w: +List<Nat>, +l: Nat, +xs: +List<Nat>) -> +List<Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+i, +t}:
      Feedback.Bool.case(+List<Nat>, Nat.is_eq(KU.nth(i, w), l),
        KU.filter_ne(w, l, t), i <> KU.filter_ne(w, l, t))

def KU.fb5_zero() -> +List<Feedback.Color>:
  Feedback.Gray{} <> (Feedback.Gray{} <> (Feedback.Gray{} <>
    (Feedback.Gray{} <> (Feedback.Gray{} <> Nil{}))))

def KU.cover_go(+fuel: Nat, +w: +List<Nat>, +S: +List<+List<Nat>>,
    +rem: +List<Nat>) -> +List<+List<Feedback.Color>>:
  match fuel:
    case 0n:
      KU.fb5_zero() <> Nil{}
    case 1n+fp:
      match rem:
        case Nil{}:
          KU.fb5_zero() <> Nil{}
        case Con{+i0, +rt}:
          +l = KU.nth(i0, w)
          +same = KU.filter_eq(w, l, i0 <> rt)
          +diff = KU.filter_ne(w, l, i0 <> rt)
          +T = KU.letter_tuples(w, l, same, S)
          +U = KU.cover_go(fp, w, S, diff)
          KU.extend_cover(same, T, U)

def KU.cover_all(+w: +List<Nat>, +S: +List<+List<Nat>>) -> +List<+List<Feedback.Color>>:
  KU.cover_go(5n, w, S, 0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))))

# --- Properties of `KU.filter_eq` and `KU.filter_ne` ---

def KU.filter_eq_all_eq_go(+w: +List<Nat>, +l: Nat, +i: Nat, +t: +List<Nat>,
    b: Bool, +eb: {b == Nat.is_eq(KU.nth(i, w), l) : Bool},
    +ih: {KU.all_eq_letter(w, l, KU.filter_eq(w, l, t)) == True{} : Bool}) ->
  {KU.all_eq_letter(w, l,
     Feedback.Bool.case(+List<Nat>, b, i <> KU.filter_eq(w, l, t),
       KU.filter_eq(w, l, t))) == True{} : Bool}:
  match b:
    case True{}:
      Logic.Proof.and_intro(Nat.is_eq(KU.nth(i, w), l),
        KU.all_eq_letter(w, l, KU.filter_eq(w, l, t)),
        Equal.sym(Bool, True{}, Nat.is_eq(KU.nth(i, w), l), eb), ih)
    case False{}:
      ih

def KU.filter_eq_all_eq(+w: +List<Nat>, +l: Nat, +xs: +List<Nat>) ->
  {KU.all_eq_letter(w, l, KU.filter_eq(w, l, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+i, +t}:
      KU.filter_eq_all_eq_go(w, l, i, t, Nat.is_eq(KU.nth(i, w), l), {==},
        KU.filter_eq_all_eq(w, l, t))

def KU.filter_eq_in_go(+x: Nat, +w: +List<Nat>, +l: Nat, +i: Nat, +t: +List<Nat>,
    b: Bool,
    +hm: {KU.mem_nat(x, Feedback.Bool.case(+List<Nat>, b,
            i <> KU.filter_eq(w, l, t), KU.filter_eq(w, l, t))) == True{} : Bool},
    ih: {KU.mem_nat(x, KU.filter_eq(w, l, t)) == True{} : Bool} ->
        {KU.mem_nat(x, t) == True{} : Bool}) ->
  {Bool.or(Nat.is_eq(x, i), KU.mem_nat(x, t)) == True{} : Bool}:
  match b:
    case True{}:
      KU.or_elim({Bool.or(Nat.is_eq(x, i), KU.mem_nat(x, t)) == True{} : Bool},
        Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_eq(w, l, t)), hm,
        hxi => KU.or_l(Nat.is_eq(x, i), KU.mem_nat(x, t), hxi),
        hft => KU.or_r(Nat.is_eq(x, i), KU.mem_nat(x, t), ih(hft)))
    case False{}:
      KU.or_r(Nat.is_eq(x, i), KU.mem_nat(x, t), ih(hm))

def KU.filter_eq_in(+x: Nat, +w: +List<Nat>, +l: Nat, +xs: +List<Nat>,
    +hm: {KU.mem_nat(x, KU.filter_eq(w, l, xs)) == True{} : Bool}) ->
  {KU.mem_nat(x, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+i, +t}:
      KU.filter_eq_in_go(x, w, l, i, t, Nat.is_eq(KU.nth(i, w), l), hm,
        hft => KU.filter_eq_in(x, w, l, t, hft))

def KU.filter_ne_in_go(+x: Nat, +w: +List<Nat>, +l: Nat, +i: Nat, +t: +List<Nat>,
    b: Bool,
    +hm: {KU.mem_nat(x, Feedback.Bool.case(+List<Nat>, b,
            KU.filter_ne(w, l, t), i <> KU.filter_ne(w, l, t))) == True{} : Bool},
    ih: {KU.mem_nat(x, KU.filter_ne(w, l, t)) == True{} : Bool} ->
        {KU.mem_nat(x, t) == True{} : Bool}) ->
  {Bool.or(Nat.is_eq(x, i), KU.mem_nat(x, t)) == True{} : Bool}:
  match b:
    case True{}:
      KU.or_r(Nat.is_eq(x, i), KU.mem_nat(x, t), ih(hm))
    case False{}:
      KU.or_elim({Bool.or(Nat.is_eq(x, i), KU.mem_nat(x, t)) == True{} : Bool},
        Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_ne(w, l, t)), hm,
        hxi => KU.or_l(Nat.is_eq(x, i), KU.mem_nat(x, t), hxi),
        hft => KU.or_r(Nat.is_eq(x, i), KU.mem_nat(x, t), ih(hft)))

def KU.filter_ne_in(+x: Nat, +w: +List<Nat>, +l: Nat, +xs: +List<Nat>,
    +hm: {KU.mem_nat(x, KU.filter_ne(w, l, xs)) == True{} : Bool}) ->
  {KU.mem_nat(x, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+i, +t}:
      KU.filter_ne_in_go(x, w, l, i, t, Nat.is_eq(KU.nth(i, w), l), hm,
        hft => KU.filter_ne_in(x, w, l, t, hft))

def KU.mem_filter_eq_go(+x: Nat, +w: +List<Nat>, +l: Nat, +i: Nat, +t: +List<Nat>,
    b: Bool, +eb: {b == Nat.is_eq(KU.nth(i, w), l) : Bool},
    +hm: {Bool.or(Nat.is_eq(x, i), KU.mem_nat(x, t)) == True{} : Bool},
    +hx: {Nat.is_eq(KU.nth(x, w), l) == True{} : Bool},
    ih: {KU.mem_nat(x, t) == True{} : Bool} ->
        {KU.mem_nat(x, KU.filter_eq(w, l, t)) == True{} : Bool}) ->
  {KU.mem_nat(x, Feedback.Bool.case(+List<Nat>, b,
     i <> KU.filter_eq(w, l, t), KU.filter_eq(w, l, t))) == True{} : Bool}:
  match b:
    case True{}:
      KU.or_elim(
        {Bool.or(Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_eq(w, l, t))) == True{} : Bool},
        Nat.is_eq(x, i), KU.mem_nat(x, t), hm,
        hxi => KU.or_l(Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_eq(w, l, t)), hxi),
        hmt => KU.or_r(Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_eq(w, l, t)), ih(hmt)))
    case False{}:
      +hfi = Equal.sym(Bool, False{}, Nat.is_eq(KU.nth(i, w), l), eb)
      KU.or_elim({KU.mem_nat(x, KU.filter_eq(w, l, t)) == True{} : Bool},
        Nat.is_eq(x, i), KU.mem_nat(x, t), hm,
        hxi =>
          +exi = NatProof.NatPrf.is_eq_true(x, i, hxi)
          +ht : {Nat.is_eq(KU.nth(i, w), l) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_eq(KU.nth(i, w), l), Nat.is_eq(KU.nth(x, w), l), True{},
              Equal.cong(Nat, Bool, z => Nat.is_eq(KU.nth(z, w), l), i, x,
                Equal.sym(Nat, x, i, exi)), hx)
          Empty.absurd({KU.mem_nat(x, KU.filter_eq(w, l, t)) == True{} : Bool},
            Logic.Proof.false_ne_true(
              Equal.trans(Bool, False{}, Nat.is_eq(KU.nth(i, w), l), True{},
                Equal.sym(Bool, Nat.is_eq(KU.nth(i, w), l), False{}, hfi), ht))),
        hmt => ih(hmt))

def KU.mem_filter_eq(+x: Nat, +w: +List<Nat>, +l: Nat, +xs: +List<Nat>,
    +hm: {KU.mem_nat(x, xs) == True{} : Bool},
    +hx: {Nat.is_eq(KU.nth(x, w), l) == True{} : Bool}) ->
  {KU.mem_nat(x, KU.filter_eq(w, l, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+i, +t}:
      KU.mem_filter_eq_go(x, w, l, i, t, Nat.is_eq(KU.nth(i, w), l), {==}, hm, hx,
        hmt => KU.mem_filter_eq(x, w, l, t, hmt, hx))

def KU.mem_filter_ne_go(+x: Nat, +w: +List<Nat>, +l: Nat, +i: Nat, +t: +List<Nat>,
    b: Bool, +eb: {b == Nat.is_eq(KU.nth(i, w), l) : Bool},
    +hm: {Bool.or(Nat.is_eq(x, i), KU.mem_nat(x, t)) == True{} : Bool},
    +hx: {Nat.is_eq(KU.nth(x, w), l) == False{} : Bool},
    ih: {KU.mem_nat(x, t) == True{} : Bool} ->
        {KU.mem_nat(x, KU.filter_ne(w, l, t)) == True{} : Bool}) ->
  {KU.mem_nat(x, Feedback.Bool.case(+List<Nat>, b,
     KU.filter_ne(w, l, t), i <> KU.filter_ne(w, l, t))) == True{} : Bool}:
  match b:
    case True{}:
      +hti = Equal.sym(Bool, True{}, Nat.is_eq(KU.nth(i, w), l), eb)
      KU.or_elim({KU.mem_nat(x, KU.filter_ne(w, l, t)) == True{} : Bool},
        Nat.is_eq(x, i), KU.mem_nat(x, t), hm,
        hxi =>
          +exi = NatProof.NatPrf.is_eq_true(x, i, hxi)
          +hf : {Nat.is_eq(KU.nth(i, w), l) == False{} : Bool} =
            Equal.trans(Bool, Nat.is_eq(KU.nth(i, w), l), Nat.is_eq(KU.nth(x, w), l), False{},
              Equal.cong(Nat, Bool, z => Nat.is_eq(KU.nth(z, w), l), i, x,
                Equal.sym(Nat, x, i, exi)), hx)
          Empty.absurd({KU.mem_nat(x, KU.filter_ne(w, l, t)) == True{} : Bool},
            Logic.Proof.false_ne_true(
              Equal.trans(Bool, False{}, Nat.is_eq(KU.nth(i, w), l), True{},
                Equal.sym(Bool, Nat.is_eq(KU.nth(i, w), l), False{}, hf), hti))),
        hmt => ih(hmt))
    case False{}:
      KU.or_elim(
        {Bool.or(Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_ne(w, l, t))) == True{} : Bool},
        Nat.is_eq(x, i), KU.mem_nat(x, t), hm,
        hxi => KU.or_l(Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_ne(w, l, t)), hxi),
        hmt => KU.or_r(Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_ne(w, l, t)), ih(hmt)))

def KU.mem_filter_ne(+x: Nat, +w: +List<Nat>, +l: Nat, +xs: +List<Nat>,
    +hm: {KU.mem_nat(x, xs) == True{} : Bool},
    +hx: {Nat.is_eq(KU.nth(x, w), l) == False{} : Bool}) ->
  {KU.mem_nat(x, KU.filter_ne(w, l, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Logic.Proof.false_ne_true(hm))
    case Con{+i, +t}:
      KU.mem_filter_ne_go(x, w, l, i, t, Nat.is_eq(KU.nth(i, w), l), {==}, hm, hx,
        hmt => KU.mem_filter_ne(x, w, l, t, hmt, hx))

def KU.filter_ne_prop_go(+x: Nat, +w: +List<Nat>, +l: Nat, +i: Nat, +t: +List<Nat>,
    b: Bool, +eb: {b == Nat.is_eq(KU.nth(i, w), l) : Bool},
    +hm: {KU.mem_nat(x, Feedback.Bool.case(+List<Nat>, b,
            KU.filter_ne(w, l, t), i <> KU.filter_ne(w, l, t))) == True{} : Bool},
    ih: {KU.mem_nat(x, KU.filter_ne(w, l, t)) == True{} : Bool} ->
        {Nat.is_eq(KU.nth(x, w), l) == False{} : Bool}) ->
  {Nat.is_eq(KU.nth(x, w), l) == False{} : Bool}:
  match b:
    case True{}:
      ih(hm)
    case False{}:
      +hfi = Equal.sym(Bool, False{}, Nat.is_eq(KU.nth(i, w), l), eb)
      KU.or_elim({Nat.is_eq(KU.nth(x, w), l) == False{} : Bool},
        Nat.is_eq(x, i), KU.mem_nat(x, KU.filter_ne(w, l, t)), hm,
        hxi =>
          +exi = NatProof.NatPrf.is_eq_true(x, i, hxi)
          Equal.trans(Bool, Nat.is_eq(KU.nth(x, w), l), Nat.is_eq(KU.nth(i, w), l), False{},
            Equal.cong(Nat, Bool, z => Nat.is_eq(KU.nth(z, w), l), x, i, exi), hfi),
        hft => ih(hft))

def KU.filter_ne_prop(+x: Nat, +w: +List<Nat>, +l: Nat, +xs: +List<Nat>,
    +hm: {KU.mem_nat(x, KU.filter_ne(w, l, xs)) == True{} : Bool}) ->
  {Nat.is_eq(KU.nth(x, w), l) == False{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({Nat.is_eq(KU.nth(x, w), l) == False{} : Bool},
        Logic.Proof.false_ne_true(hm))
    case Con{+i, +t}:
      KU.filter_ne_prop_go(x, w, l, i, t, Nat.is_eq(KU.nth(i, w), l), {==}, hm,
        hft => KU.filter_ne_prop(x, w, l, t, hft))

def KU.filter_eq_all_lt5_go(+w: +List<Nat>, +l: Nat, +i: Nat, +t: +List<Nat>,
    b: Bool, +hi: {Nat.is_lt(i, 5n) == True{} : Bool},
    +ih: {KU.all_lt5(KU.filter_eq(w, l, t)) == True{} : Bool}) ->
  {KU.all_lt5(Feedback.Bool.case(+List<Nat>, b,
     i <> KU.filter_eq(w, l, t), KU.filter_eq(w, l, t))) == True{} : Bool}:
  match b:
    case True{}:
      Logic.Proof.and_intro(Nat.is_lt(i, 5n), KU.all_lt5(KU.filter_eq(w, l, t)), hi, ih)
    case False{}:
      ih

def KU.filter_eq_all_lt5(+w: +List<Nat>, +l: Nat, +xs: +List<Nat>,
    +h: {KU.all_lt5(xs) == True{} : Bool}) ->
  {KU.all_lt5(KU.filter_eq(w, l, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+i, +t}:
      +hi = Logic.Proof.and_true_l(Nat.is_lt(i, 5n), KU.all_lt5(t), h)
      +ht = Logic.Proof.and_true_r(Nat.is_lt(i, 5n), KU.all_lt5(t), h)
      KU.filter_eq_all_lt5_go(w, l, i, t, Nat.is_eq(KU.nth(i, w), l), hi,
        KU.filter_eq_all_lt5(w, l, t, ht))

def KU.filter_ne_all_lt5_go(+w: +List<Nat>, +l: Nat, +i: Nat, +t: +List<Nat>,
    b: Bool, +hi: {Nat.is_lt(i, 5n) == True{} : Bool},
    +ih: {KU.all_lt5(KU.filter_ne(w, l, t)) == True{} : Bool}) ->
  {KU.all_lt5(Feedback.Bool.case(+List<Nat>, b,
     KU.filter_ne(w, l, t), i <> KU.filter_ne(w, l, t))) == True{} : Bool}:
  match b:
    case True{}:
      ih
    case False{}:
      Logic.Proof.and_intro(Nat.is_lt(i, 5n), KU.all_lt5(KU.filter_ne(w, l, t)), hi, ih)

def KU.filter_ne_all_lt5(+w: +List<Nat>, +l: Nat, +xs: +List<Nat>,
    +h: {KU.all_lt5(xs) == True{} : Bool}) ->
  {KU.all_lt5(KU.filter_ne(w, l, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+i, +t}:
      +hi = Logic.Proof.and_true_l(Nat.is_lt(i, 5n), KU.all_lt5(t), h)
      +ht = Logic.Proof.and_true_r(Nat.is_lt(i, 5n), KU.all_lt5(t), h)
      KU.filter_ne_all_lt5_go(w, l, i, t, Nat.is_eq(KU.nth(i, w), l), hi,
        KU.filter_ne_all_lt5(w, l, t, ht))

def KU.filter_eq_nodup_go(+w: +List<Nat>, +l: Nat, +i: Nat, +t: +List<Nat>,
    b: Bool, +hni: {KU.mem_nat(i, t) == False{} : Bool},
    +ih: {KU.nat_nodup(KU.filter_eq(w, l, t)) == True{} : Bool}) ->
  {KU.nat_nodup(Feedback.Bool.case(+List<Nat>, b,
     i <> KU.filter_eq(w, l, t), KU.filter_eq(w, l, t))) == True{} : Bool}:
  match b:
    case True{}:
      +hf : {KU.mem_nat(i, KU.filter_eq(w, l, t)) == False{} : Bool} =
        FbProof.BoolProof.false_of_not_true(KU.mem_nat(i, KU.filter_eq(w, l, t)),
          hm => Logic.Proof.false_ne_true(
                  Equal.trans(Bool, False{}, KU.mem_nat(i, t), True{},
                    Equal.sym(Bool, KU.mem_nat(i, t), False{}, hni),
                    KU.filter_eq_in(i, w, l, t, hm))))
      Logic.Proof.and_intro(
        Bool.not(KU.mem_nat(i, KU.filter_eq(w, l, t))),
        KU.nat_nodup(KU.filter_eq(w, l, t)),
        Equal.cong(Bool, Bool, x => Bool.not(x),
          KU.mem_nat(i, KU.filter_eq(w, l, t)), False{}, hf), ih)
    case False{}:
      ih

def KU.filter_eq_nodup(+w: +List<Nat>, +l: Nat, +xs: +List<Nat>,
    +h: {KU.nat_nodup(xs) == True{} : Bool}) ->
  {KU.nat_nodup(KU.filter_eq(w, l, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+i, +t}:
      +hni = KU.not_true_eq_false(KU.mem_nat(i, t),
               Logic.Proof.and_true_l(Bool.not(KU.mem_nat(i, t)), KU.nat_nodup(t), h))
      +ht = Logic.Proof.and_true_r(Bool.not(KU.mem_nat(i, t)), KU.nat_nodup(t), h)
      KU.filter_eq_nodup_go(w, l, i, t, Nat.is_eq(KU.nth(i, w), l), hni,
        KU.filter_eq_nodup(w, l, t, ht))

def KU.filter_ne_nodup_go(+w: +List<Nat>, +l: Nat, +i: Nat, +t: +List<Nat>,
    b: Bool, +hni: {KU.mem_nat(i, t) == False{} : Bool},
    +ih: {KU.nat_nodup(KU.filter_ne(w, l, t)) == True{} : Bool}) ->
  {KU.nat_nodup(Feedback.Bool.case(+List<Nat>, b,
     KU.filter_ne(w, l, t), i <> KU.filter_ne(w, l, t))) == True{} : Bool}:
  match b:
    case True{}:
      ih
    case False{}:
      +hf : {KU.mem_nat(i, KU.filter_ne(w, l, t)) == False{} : Bool} =
        FbProof.BoolProof.false_of_not_true(KU.mem_nat(i, KU.filter_ne(w, l, t)),
          hm => Logic.Proof.false_ne_true(
                  Equal.trans(Bool, False{}, KU.mem_nat(i, t), True{},
                    Equal.sym(Bool, KU.mem_nat(i, t), False{}, hni),
                    KU.filter_ne_in(i, w, l, t, hm))))
      Logic.Proof.and_intro(
        Bool.not(KU.mem_nat(i, KU.filter_ne(w, l, t))),
        KU.nat_nodup(KU.filter_ne(w, l, t)),
        Equal.cong(Bool, Bool, x => Bool.not(x),
          KU.mem_nat(i, KU.filter_ne(w, l, t)), False{}, hf), ih)

def KU.filter_ne_nodup(+w: +List<Nat>, +l: Nat, +xs: +List<Nat>,
    +h: {KU.nat_nodup(xs) == True{} : Bool}) ->
  {KU.nat_nodup(KU.filter_ne(w, l, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+i, +t}:
      +hni = KU.not_true_eq_false(KU.mem_nat(i, t),
               Logic.Proof.and_true_l(Bool.not(KU.mem_nat(i, t)), KU.nat_nodup(t), h))
      +ht = Logic.Proof.and_true_r(Bool.not(KU.mem_nat(i, t)), KU.nat_nodup(t), h)
      KU.filter_ne_nodup_go(w, l, i, t, Nat.is_eq(KU.nth(i, w), l), hni,
        KU.filter_ne_nodup(w, l, t, ht))

def KU.filter_ne_len_le_go(+w: +List<Nat>, +l: Nat, +i: Nat, +t: +List<Nat>,
    b: Bool,
    +ih: {Nat.is_le(List.length(&2, Nat, KU.filter_ne(w, l, t)),
                    List.length(&2, Nat, t)) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, Nat, Feedback.Bool.case(+List<Nat>, b,
     KU.filter_ne(w, l, t), i <> KU.filter_ne(w, l, t))),
     1n+List.length(&2, Nat, t)) == True{} : Bool}:
  match b:
    case True{}:
      NatProof.Nat.is_le_trans(List.length(&2, Nat, KU.filter_ne(w, l, t)),
        List.length(&2, Nat, t), 1n+List.length(&2, Nat, t), ih,
        NatProof.Nat.is_le_of_lt(List.length(&2, Nat, t), 1n+List.length(&2, Nat, t),
          NatProof.Nat.is_lt_succ_self(List.length(&2, Nat, t))))
    case False{}:
      ih

def KU.filter_ne_len_le(+w: +List<Nat>, +l: Nat, +xs: +List<Nat>) ->
  {Nat.is_le(List.length(&2, Nat, KU.filter_ne(w, l, xs)),
             List.length(&2, Nat, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+i, +t}:
      KU.filter_ne_len_le_go(w, l, i, t, Nat.is_eq(KU.nth(i, w), l),
        KU.filter_ne_len_le(w, l, t))

def KU.mul_assoc(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.mul(Nat.mul(a, b), c) == Nat.mul(a, Nat.mul(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      Equal.trans(Nat,
        Nat.mul(Nat.add(b, Nat.mul(ap, b)), c),
        Nat.add(Nat.mul(b, c), Nat.mul(Nat.mul(ap, b), c)),
        Nat.add(Nat.mul(b, c), Nat.mul(ap, Nat.mul(b, c))),
        CB.CB.mul_add_l(b, Nat.mul(ap, b), c),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(b, c), z),
          Nat.mul(Nat.mul(ap, b), c), Nat.mul(ap, Nat.mul(b, c)),
          KU.mul_assoc(ap, b, c)))

# `prod_pfct(diff) * prod_pfct(same) == prod_pfct(xs)`.
def KU.prod_pfct_split_go(+w: +List<Nat>, +l: Nat, +i: Nat, +t: +List<Nat>,
    +S: +List<+List<Nat>>, b: Bool,
    +ih: {Nat.mul(KU.prod_pfct(w, KU.filter_ne(w, l, t), S),
                  KU.prod_pfct(w, KU.filter_eq(w, l, t), S))
          == KU.prod_pfct(w, t, S) : Nat}) ->
  {Nat.mul(
     KU.prod_pfct(w, Feedback.Bool.case(+List<Nat>, b,
       KU.filter_ne(w, l, t), i <> KU.filter_ne(w, l, t)), S),
     KU.prod_pfct(w, Feedback.Bool.case(+List<Nat>, b,
       i <> KU.filter_eq(w, l, t), KU.filter_eq(w, l, t)), S))
   == Nat.mul(KU.pfct_at(w, i, S), KU.prod_pfct(w, t, S)) : Nat}:
  match b:
    case True{}:
      +f = KU.pfct_at(w, i, S)
      +dn = KU.prod_pfct(w, KU.filter_ne(w, l, t), S)
      +eq = KU.prod_pfct(w, KU.filter_eq(w, l, t), S)
      +e1 : {Nat.mul(dn, Nat.mul(f, eq)) == Nat.mul(Nat.mul(dn, f), eq) : Nat} =
        Equal.sym(Nat, Nat.mul(Nat.mul(dn, f), eq), Nat.mul(dn, Nat.mul(f, eq)),
          KU.mul_assoc(dn, f, eq))
      +e2 : {Nat.mul(Nat.mul(dn, f), eq) == Nat.mul(Nat.mul(f, dn), eq) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.mul(z, eq), Nat.mul(dn, f), Nat.mul(f, dn),
          CB.CB.mul_comm(dn, f))
      +e3 : {Nat.mul(Nat.mul(f, dn), eq) == Nat.mul(f, Nat.mul(dn, eq)) : Nat} =
        KU.mul_assoc(f, dn, eq)
      Equal.trans(Nat, Nat.mul(dn, Nat.mul(f, eq)), Nat.mul(f, Nat.mul(dn, eq)),
        Nat.mul(f, KU.prod_pfct(w, t, S)),
        Equal.trans(Nat, Nat.mul(dn, Nat.mul(f, eq)), Nat.mul(Nat.mul(dn, f), eq),
          Nat.mul(f, Nat.mul(dn, eq)), e1,
          Equal.trans(Nat, Nat.mul(Nat.mul(dn, f), eq), Nat.mul(Nat.mul(f, dn), eq),
            Nat.mul(f, Nat.mul(dn, eq)), e2, e3)),
        Equal.cong(Nat, Nat, z => Nat.mul(f, z), Nat.mul(dn, eq), KU.prod_pfct(w, t, S), ih))
    case False{}:
      +f = KU.pfct_at(w, i, S)
      +dn = KU.prod_pfct(w, KU.filter_ne(w, l, t), S)
      +eq = KU.prod_pfct(w, KU.filter_eq(w, l, t), S)
      Equal.trans(Nat, Nat.mul(Nat.mul(f, dn), eq), Nat.mul(f, Nat.mul(dn, eq)),
        Nat.mul(f, KU.prod_pfct(w, t, S)),
        KU.mul_assoc(f, dn, eq),
        Equal.cong(Nat, Nat, z => Nat.mul(f, z), Nat.mul(dn, eq), KU.prod_pfct(w, t, S), ih))

def KU.prod_pfct_split(+w: +List<Nat>, +l: Nat, +xs: +List<Nat>,
    +S: +List<+List<Nat>>) ->
  {Nat.mul(KU.prod_pfct(w, KU.filter_ne(w, l, xs), S),
           KU.prod_pfct(w, KU.filter_eq(w, l, xs), S))
   == KU.prod_pfct(w, xs, S) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+i, +t}:
      KU.prod_pfct_split_go(w, l, i, t, S, Nat.is_eq(KU.nth(i, w), l),
        KU.prod_pfct_split(w, l, t, S))

# Length bound of `KU.cover_go`.
def KU.cover_go_len_le(+fuel: Nat, +w: +List<Nat>, +S: +List<+List<Nat>>,
    +rem: +List<Nat>,
    +hS: {KU.all_len5(S) == True{} : Bool},
    +hnd: {KU.nat_nodup(rem) == True{} : Bool},
    +hlt: {KU.all_lt5(rem) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, +List<Feedback.Color>, KU.cover_go(fuel, w, S, rem)),
             KU.prod_pfct(w, rem, S)) == True{} : Bool}:
  match fuel:
    case 0n:
      KU.prod_pfct_ge1(w, rem, S)
    case 1n+fp:
      match rem:
        case Nil{}:
          {==}
        case Con{+i0, +rt}:
          +r : +List<Nat> = i0 <> rt
          +l = KU.nth(i0, w)
          +same = KU.filter_eq(w, l, r)
          +diff = KU.filter_ne(w, l, r)
          +T = KU.letter_tuples(w, l, same, S)
          +U = KU.cover_go(fp, w, S, diff)
          +hT : {Nat.is_le(List.length(&2, +List<Feedback.Color>, T),
                           KU.prod_pfct(w, same, S)) == True{} : Bool} =
            KU.letter_tuples_len_le(w, l, same, S, hS,
              KU.filter_eq_nodup(w, l, r, hnd),
              KU.filter_eq_all_lt5(w, l, r, hlt),
              KU.filter_eq_all_eq(w, l, r))
          +hU : {Nat.is_le(List.length(&2, +List<Feedback.Color>, U),
                           KU.prod_pfct(w, diff, S)) == True{} : Bool} =
            KU.cover_go_len_le(fp, w, S, diff, hS,
              KU.filter_ne_nodup(w, l, r, hnd),
              KU.filter_ne_all_lt5(w, l, r, hlt))
          +hmul : {Nat.is_le(
                     Nat.mul(List.length(&2, +List<Feedback.Color>, U),
                             List.length(&2, +List<Feedback.Color>, T)),
                     Nat.mul(KU.prod_pfct(w, diff, S), KU.prod_pfct(w, same, S)))
                   == True{} : Bool} =
            NatProof.Nat.is_le_trans(
              Nat.mul(List.length(&2, +List<Feedback.Color>, U),
                      List.length(&2, +List<Feedback.Color>, T)),
              Nat.mul(KU.prod_pfct(w, diff, S),
                      List.length(&2, +List<Feedback.Color>, T)),
              Nat.mul(KU.prod_pfct(w, diff, S), KU.prod_pfct(w, same, S)),
              CB.CB.is_le_mul_l(List.length(&2, +List<Feedback.Color>, U),
                KU.prod_pfct(w, diff, S),
                List.length(&2, +List<Feedback.Color>, T), hU),
              CB.CB.is_le_mul_r(List.length(&2, +List<Feedback.Color>, T),
                KU.prod_pfct(w, same, S), KU.prod_pfct(w, diff, S), hT))
          +h1 : {Nat.is_le(List.length(&2, +List<Feedback.Color>, KU.extend_cover(same, T, U)),
                           Nat.mul(KU.prod_pfct(w, diff, S), KU.prod_pfct(w, same, S)))
                 == True{} : Bool} =
            NatProof.Nat.is_le_eq_l(
              Nat.mul(KU.prod_pfct(w, diff, S), KU.prod_pfct(w, same, S)),
              Nat.mul(List.length(&2, +List<Feedback.Color>, U),
                      List.length(&2, +List<Feedback.Color>, T)),
              List.length(&2, +List<Feedback.Color>, KU.extend_cover(same, T, U)),
              Equal.sym(Nat,
                List.length(&2, +List<Feedback.Color>, KU.extend_cover(same, T, U)),
                Nat.mul(List.length(&2, +List<Feedback.Color>, U),
                        List.length(&2, +List<Feedback.Color>, T)),
                KU.extend_cover_len(same, T, U)), hmul)
          NatProof.Nat.is_le_eq_r(
            List.length(&2, +List<Feedback.Color>, KU.extend_cover(same, T, U)),
            Nat.mul(KU.prod_pfct(w, diff, S), KU.prod_pfct(w, same, S)),
            KU.prod_pfct(w, r, S),
            KU.prod_pfct_split(w, l, r, S), h1)

# --- Closure invariant & coverage proof for `KU.cover_go` ---

def KU.closed_in(+w: +List<Nat>, +xs: +List<Nat>, +all_rem: +List<Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+i, +t}:
      Bool.and(KU.covers_letter(w, KU.nth(i, w), all_rem),
               KU.closed_in(w, t, all_rem))

def KU.covers_letter_filter_eq_go(+w: +List<Nat>, +l: Nat, +rem: +List<Nat>,
    +p: Nat, b: Bool, +eb: {b == Nat.is_eq(KU.nth(p, w), l) : Bool},
    +hh: {Feedback.Bool.case(Bool, b, KU.mem_nat(p, rem), True{}) == True{} : Bool}) ->
  {Feedback.Bool.case(Bool, b, KU.mem_nat(p, KU.filter_eq(w, l, rem)), True{}) == True{} : Bool}:
  match b:
    case True{}:
      KU.mem_filter_eq(p, w, l, rem, hh, Equal.sym(Bool, True{}, Nat.is_eq(KU.nth(p, w), l), eb))
    case False{}:
      {==}

def KU.covers_letter_filter_eq(+w: +List<Nat>, +l: Nat, +rem: +List<Nat>, +k: Nat,
    +h: {KU.covers_letter_from(w, l, rem, k) == True{} : Bool}) ->
  {KU.covers_letter_from(w, l, KU.filter_eq(w, l, rem), k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +hh = Logic.Proof.and_true_l(
              Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(p, w), l), KU.mem_nat(p, rem), True{}),
              KU.covers_letter_from(w, l, rem, p), h)
      +ht = Logic.Proof.and_true_r(
              Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(p, w), l), KU.mem_nat(p, rem), True{}),
              KU.covers_letter_from(w, l, rem, p), h)
      Logic.Proof.and_intro(
        Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(p, w), l),
          KU.mem_nat(p, KU.filter_eq(w, l, rem)), True{}),
        KU.covers_letter_from(w, l, KU.filter_eq(w, l, rem), p),
        KU.covers_letter_filter_eq_go(w, l, rem, p, Nat.is_eq(KU.nth(p, w), l), {==}, hh),
        KU.covers_letter_filter_eq(w, l, rem, p, ht))

def KU.covers_letter_filter_ne_go(+w: +List<Nat>, +l: Nat, +l2: Nat, +rem: +List<Nat>,
    +p: Nat, b: Bool, +eb: {b == Nat.is_eq(KU.nth(p, w), l2) : Bool},
    +hne: {Nat.is_eq(l2, l) == False{} : Bool},
    +hh: {Feedback.Bool.case(Bool, b, KU.mem_nat(p, rem), True{}) == True{} : Bool}) ->
  {Feedback.Bool.case(Bool, b, KU.mem_nat(p, KU.filter_ne(w, l, rem)), True{}) == True{} : Bool}:
  match b:
    case True{}:
      +ep = NatProof.NatPrf.is_eq_true(KU.nth(p, w), l2,
              Equal.sym(Bool, True{}, Nat.is_eq(KU.nth(p, w), l2), eb))
      +hpne : {Nat.is_eq(KU.nth(p, w), l) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(KU.nth(p, w), l), Nat.is_eq(l2, l), False{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, l), KU.nth(p, w), l2, ep), hne)
      KU.mem_filter_ne(p, w, l, rem, hh, hpne)
    case False{}:
      {==}

def KU.covers_letter_filter_ne(+w: +List<Nat>, +l: Nat, +l2: Nat, +rem: +List<Nat>,
    +k: Nat, +hne: {Nat.is_eq(l2, l) == False{} : Bool},
    +h: {KU.covers_letter_from(w, l2, rem, k) == True{} : Bool}) ->
  {KU.covers_letter_from(w, l2, KU.filter_ne(w, l, rem), k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +hh = Logic.Proof.and_true_l(
              Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(p, w), l2), KU.mem_nat(p, rem), True{}),
              KU.covers_letter_from(w, l2, rem, p), h)
      +ht = Logic.Proof.and_true_r(
              Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(p, w), l2), KU.mem_nat(p, rem), True{}),
              KU.covers_letter_from(w, l2, rem, p), h)
      Logic.Proof.and_intro(
        Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(p, w), l2),
          KU.mem_nat(p, KU.filter_ne(w, l, rem)), True{}),
        KU.covers_letter_from(w, l2, KU.filter_ne(w, l, rem), p),
        KU.covers_letter_filter_ne_go(w, l, l2, rem, p, Nat.is_eq(KU.nth(p, w), l2), {==},
          hne, hh),
        KU.covers_letter_filter_ne(w, l, l2, rem, p, hne, ht))

def KU.closed_in_at(+w: +List<Nat>, +xs: +List<Nat>, +all_rem: +List<Nat>, +x: Nat,
    +hc: {KU.closed_in(w, xs, all_rem) == True{} : Bool},
    +hm: {KU.mem_nat(x, xs) == True{} : Bool}) ->
  {KU.covers_letter(w, KU.nth(x, w), all_rem) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({KU.covers_letter(w, KU.nth(x, w), all_rem) == True{} : Bool},
        Logic.Proof.false_ne_true(hm))
    case Con{+i, +t}:
      +hi = Logic.Proof.and_true_l(KU.covers_letter(w, KU.nth(i, w), all_rem),
              KU.closed_in(w, t, all_rem), hc)
      +ht = Logic.Proof.and_true_r(KU.covers_letter(w, KU.nth(i, w), all_rem),
              KU.closed_in(w, t, all_rem), hc)
      KU.or_elim({KU.covers_letter(w, KU.nth(x, w), all_rem) == True{} : Bool},
        Nat.is_eq(x, i), KU.mem_nat(x, t), hm,
        hxi =>
          +exi = NatProof.NatPrf.is_eq_true(x, i, hxi)
          Equal.trans(Bool, KU.covers_letter(w, KU.nth(x, w), all_rem),
            KU.covers_letter(w, KU.nth(i, w), all_rem), True{},
            Equal.cong(Nat, Bool, z => KU.covers_letter(w, KU.nth(z, w), all_rem),
              x, i, exi), hi),
        hmt => KU.closed_in_at(w, t, all_rem, x, ht, hmt))

def KU.all_in_nat(+xs: +List<Nat>, +ys: +List<Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+i, +t}:
      Bool.and(KU.mem_nat(i, ys), KU.all_in_nat(t, ys))

def KU.all_in_nat_cons_r(+xs: +List<Nat>, +a: Nat, +ys: +List<Nat>,
    +h: {KU.all_in_nat(xs, ys) == True{} : Bool}) ->
  {KU.all_in_nat(xs, a <> ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+i, +t}:
      +hi = Logic.Proof.and_true_l(KU.mem_nat(i, ys), KU.all_in_nat(t, ys), h)
      +ht = Logic.Proof.and_true_r(KU.mem_nat(i, ys), KU.all_in_nat(t, ys), h)
      Logic.Proof.and_intro(
        Bool.or(Nat.is_eq(i, a), KU.mem_nat(i, ys)),
        KU.all_in_nat(t, a <> ys),
        KU.or_r(Nat.is_eq(i, a), KU.mem_nat(i, ys), hi),
        KU.all_in_nat_cons_r(t, a, ys, ht))

def KU.all_in_nat_refl(+xs: +List<Nat>) ->
  {KU.all_in_nat(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+i, +t}:
      Logic.Proof.and_intro(
        Bool.or(Nat.is_eq(i, i), KU.mem_nat(i, t)),
        KU.all_in_nat(t, i <> t),
        KU.or_l(Nat.is_eq(i, i), KU.mem_nat(i, t), NatProof.NatPrf.is_eq_refl(i)),
        KU.all_in_nat_cons_r(t, i, t, KU.all_in_nat_refl(t)))

def KU.closed_in_filter_ne(+w: +List<Nat>, +l: Nat, +xs: +List<Nat>,
    +rem: +List<Nat>,
    +hsub: {KU.closed_in(w, rem, rem) == True{} : Bool},
    +hin: {KU.all_in_nat(xs, KU.filter_ne(w, l, rem)) == True{} : Bool}) ->
  {KU.closed_in(w, xs, KU.filter_ne(w, l, rem)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+i, +t}:
      +hi = Logic.Proof.and_true_l(KU.mem_nat(i, KU.filter_ne(w, l, rem)),
              KU.all_in_nat(t, KU.filter_ne(w, l, rem)), hin)
      +ht = Logic.Proof.and_true_r(KU.mem_nat(i, KU.filter_ne(w, l, rem)),
              KU.all_in_nat(t, KU.filter_ne(w, l, rem)), hin)
      +hrem = KU.filter_ne_in(i, w, l, rem, hi)
      +hne = KU.filter_ne_prop(i, w, l, rem, hi)
      +hcov = KU.closed_in_at(w, rem, rem, i, hsub, hrem)
      Logic.Proof.and_intro(
        KU.covers_letter(w, KU.nth(i, w), KU.filter_ne(w, l, rem)),
        KU.closed_in(w, t, KU.filter_ne(w, l, rem)),
        KU.covers_letter_filter_ne(w, l, KU.nth(i, w), rem, 5n, hne, hcov),
        KU.closed_in_filter_ne(w, l, t, rem, hsub, ht))

# --- Agreement and coverage of `KU.cover_go` ---

def KU.agrees_on(+ps: +List<Nat>, +u: +List<Feedback.Color>,
    +fb: +List<Feedback.Color>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{+j, +t}:
      Bool.and(Feedback.Color.eq(KU.nth_col(j, u), KU.nth_col(j, fb)),
               KU.agrees_on(t, u, fb))

def KU.agrees_at(+ps: +List<Nat>, +u: +List<Feedback.Color>,
    +fb: +List<Feedback.Color>, +j: Nat,
    +ha: {KU.agrees_on(ps, u, fb) == True{} : Bool},
    +hm: {KU.mem_nat(j, ps) == True{} : Bool}) ->
  {KU.nth_col(j, u) == KU.nth_col(j, fb) : Feedback.Color}:
  match ps:
    case Nil{}:
      Empty.absurd({KU.nth_col(j, u) == KU.nth_col(j, fb) : Feedback.Color},
        Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      +hh = Logic.Proof.and_true_l(
              Feedback.Color.eq(KU.nth_col(h, u), KU.nth_col(h, fb)),
              KU.agrees_on(t, u, fb), ha)
      +ht = Logic.Proof.and_true_r(
              Feedback.Color.eq(KU.nth_col(h, u), KU.nth_col(h, fb)),
              KU.agrees_on(t, u, fb), ha)
      KU.or_elim({KU.nth_col(j, u) == KU.nth_col(j, fb) : Feedback.Color},
        Nat.is_eq(j, h), KU.mem_nat(j, t), hm,
        hjh =>
          +ejh = NatProof.NatPrf.is_eq_true(j, h, hjh)
          Equal.trans(Feedback.Color, KU.nth_col(j, u), KU.nth_col(h, u), KU.nth_col(j, fb),
            Equal.cong(Nat, Feedback.Color, z => KU.nth_col(z, u), j, h, ejh),
            Equal.trans(Feedback.Color, KU.nth_col(h, u), KU.nth_col(h, fb), KU.nth_col(j, fb),
              KU.color_eq_true(KU.nth_col(h, u), KU.nth_col(h, fb), hh),
              Equal.cong(Nat, Feedback.Color, z => KU.nth_col(z, fb), h, j,
                Equal.sym(Nat, j, h, ejh)))),
        hmt => KU.agrees_at(t, u, fb, j, ht, hmt))

def KU.filter_ne_not_in_eq(+x: Nat, +w: +List<Nat>, +l: Nat, +rem: +List<Nat>,
    +hne: {Nat.is_eq(KU.nth(x, w), l) == False{} : Bool}) ->
  {KU.mem_nat(x, KU.filter_eq(w, l, rem)) == False{} : Bool}:
  FbProof.BoolProof.false_of_not_true(KU.mem_nat(x, KU.filter_eq(w, l, rem)),
    hm =>
      +ex = KU.eq_letter_of_mem(w, l, x, KU.filter_eq(w, l, rem),
              KU.filter_eq_all_eq(w, l, rem), hm)
      +et : {Nat.is_eq(KU.nth(x, w), l) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(KU.nth(x, w), l), Nat.is_eq(l, l), True{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, l), KU.nth(x, w), l, ex),
          NatProof.NatPrf.is_eq_refl(l))
      Logic.Proof.false_ne_true(
        Equal.trans(Bool, False{}, Nat.is_eq(KU.nth(x, w), l), True{},
          Equal.sym(Bool, Nat.is_eq(KU.nth(x, w), l), False{}, hne), et)))

def KU.agrees_step_at(+w: +List<Nat>, +l: Nat, +rem: +List<Nat>,
    +u: +List<Feedback.Color>, +fb: +List<Feedback.Color>, +j: Nat, b: Bool,
    +eb: {b == Nat.is_eq(KU.nth(j, w), l) : Bool},
    +hnd_s: {KU.nat_nodup(KU.filter_eq(w, l, rem)) == True{} : Bool},
    +hlt_s: {KU.all_lt5(KU.filter_eq(w, l, rem)) == True{} : Bool},
    +hulen: {List.length(&2, Feedback.Color, u) == 5n : Nat},
    +hm: {KU.mem_nat(j, rem) == True{} : Bool},
    +hag_d: {KU.agrees_on(KU.filter_ne(w, l, rem), u, fb) == True{} : Bool}) ->
  {Feedback.Color.eq(
     KU.nth_col(j, KU.apply_assign(KU.filter_eq(w, l, rem),
       KU.extract_cols(KU.filter_eq(w, l, rem), fb), u)),
     KU.nth_col(j, fb)) == True{} : Bool}:
  match b:
    case True{}:
      +heq = Equal.sym(Bool, True{}, Nat.is_eq(KU.nth(j, w), l), eb)
      +hms = KU.mem_filter_eq(j, w, l, rem, hm, heq)
      +ecol = KU.apply_extract_inside(KU.filter_eq(w, l, rem), fb, u, j,
                hnd_s, hlt_s, hulen, hms)
      Equal.trans(Bool,
        Feedback.Color.eq(
          KU.nth_col(j, KU.apply_assign(KU.filter_eq(w, l, rem),
            KU.extract_cols(KU.filter_eq(w, l, rem), fb), u)),
          KU.nth_col(j, fb)),
        Feedback.Color.eq(KU.nth_col(j, fb), KU.nth_col(j, fb)), True{},
        Equal.cong(Feedback.Color, Bool, c => Feedback.Color.eq(c, KU.nth_col(j, fb)),
          KU.nth_col(j, KU.apply_assign(KU.filter_eq(w, l, rem),
            KU.extract_cols(KU.filter_eq(w, l, rem), fb), u)),
          KU.nth_col(j, fb), ecol),
        KU.color_eq_refl(KU.nth_col(j, fb)))
    case False{}:
      +hne = Equal.sym(Bool, False{}, Nat.is_eq(KU.nth(j, w), l), eb)
      +hmd = KU.mem_filter_ne(j, w, l, rem, hm, hne)
      +hnot = KU.filter_ne_not_in_eq(j, w, l, rem, hne)
      +eout = KU.apply_assign_outside(KU.filter_eq(w, l, rem),
                KU.extract_cols(KU.filter_eq(w, l, rem), fb), u, j, hnot)
      +eag = KU.agrees_at(KU.filter_ne(w, l, rem), u, fb, j, hag_d, hmd)
      +ecol = Equal.trans(Feedback.Color,
                KU.nth_col(j, KU.apply_assign(KU.filter_eq(w, l, rem),
                  KU.extract_cols(KU.filter_eq(w, l, rem), fb), u)),
                KU.nth_col(j, u), KU.nth_col(j, fb), eout, eag)
      Equal.trans(Bool,
        Feedback.Color.eq(
          KU.nth_col(j, KU.apply_assign(KU.filter_eq(w, l, rem),
            KU.extract_cols(KU.filter_eq(w, l, rem), fb), u)),
          KU.nth_col(j, fb)),
        Feedback.Color.eq(KU.nth_col(j, fb), KU.nth_col(j, fb)), True{},
        Equal.cong(Feedback.Color, Bool, c => Feedback.Color.eq(c, KU.nth_col(j, fb)),
          KU.nth_col(j, KU.apply_assign(KU.filter_eq(w, l, rem),
            KU.extract_cols(KU.filter_eq(w, l, rem), fb), u)),
          KU.nth_col(j, fb), ecol),
        KU.color_eq_refl(KU.nth_col(j, fb)))

def KU.agrees_step_all(+w: +List<Nat>, +l: Nat, +xs: +List<Nat>, +rem: +List<Nat>,
    +u: +List<Feedback.Color>, +fb: +List<Feedback.Color>,
    +hnd_s: {KU.nat_nodup(KU.filter_eq(w, l, rem)) == True{} : Bool},
    +hlt_s: {KU.all_lt5(KU.filter_eq(w, l, rem)) == True{} : Bool},
    +hulen: {List.length(&2, Feedback.Color, u) == 5n : Nat},
    +hin: {KU.all_in_nat(xs, rem) == True{} : Bool},
    +hag_d: {KU.agrees_on(KU.filter_ne(w, l, rem), u, fb) == True{} : Bool}) ->
  {KU.agrees_on(xs, KU.apply_assign(KU.filter_eq(w, l, rem),
     KU.extract_cols(KU.filter_eq(w, l, rem), fb), u), fb) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+j, +t}:
      +hj = Logic.Proof.and_true_l(KU.mem_nat(j, rem), KU.all_in_nat(t, rem), hin)
      +ht = Logic.Proof.and_true_r(KU.mem_nat(j, rem), KU.all_in_nat(t, rem), hin)
      Logic.Proof.and_intro(
        Feedback.Color.eq(
          KU.nth_col(j, KU.apply_assign(KU.filter_eq(w, l, rem),
            KU.extract_cols(KU.filter_eq(w, l, rem), fb), u)),
          KU.nth_col(j, fb)),
        KU.agrees_on(t, KU.apply_assign(KU.filter_eq(w, l, rem),
          KU.extract_cols(KU.filter_eq(w, l, rem), fb), u), fb),
        KU.agrees_step_at(w, l, rem, u, fb, j, Nat.is_eq(KU.nth(j, w), l), {==},
          hnd_s, hlt_s, hulen, hj, hag_d),
        KU.agrees_step_all(w, l, t, rem, u, fb, hnd_s, hlt_s, hulen, ht, hag_d))

def KU.cover_step_sig(+w: +List<Nat>, +l: Nat, +r: +List<Nat>,
    +s: +List<Nat>, +S: +List<+List<Nat>>,
    +U: +List<+List<Feedback.Color>>,
    +hnd_s: {KU.nat_nodup(KU.filter_eq(w, l, r)) == True{} : Bool},
    +hlt_s: {KU.all_lt5(KU.filter_eq(w, l, r)) == True{} : Bool},
    +ht: {KU.mem_fb(KU.extract_cols(KU.filter_eq(w, l, r), Feedback.feedback(w, s)),
                    KU.letter_tuples(w, l, KU.filter_eq(w, l, r), S)) == True{} : Bool},
    sig: Sigma<&2, &2, +List<Feedback.Color>, u =>
      Arr.Arr.DPair<{KU.mem_fb(u, U) == True{} : Bool},
        Arr.Arr.DPair<{List.length(&2, Feedback.Color, u) == 5n : Nat},
          {KU.agrees_on(KU.filter_ne(w, l, r), u, Feedback.feedback(w, s)) == True{} : Bool}>>>) ->
  Sigma<&2, &2, +List<Feedback.Color>, u =>
    Arr.Arr.DPair<
      {KU.mem_fb(u, KU.extend_cover(KU.filter_eq(w, l, r),
         KU.letter_tuples(w, l, KU.filter_eq(w, l, r), S), U)) == True{} : Bool},
      Arr.Arr.DPair<{List.length(&2, Feedback.Color, u) == 5n : Nat},
        {KU.agrees_on(r, u, Feedback.feedback(w, s)) == True{} : Bool}>>>:
  (+u, +p) = sig
  Arr.DPair{+hmu, +p2} = p
  Arr.DPair{+hulen, +hag_d} = p2
  +same = KU.filter_eq(w, l, r)
  +fb = Feedback.feedback(w, s)
  +t = KU.extract_cols(same, fb)
  +u2 = KU.apply_assign(same, t, u)
  (u2, Arr.DPair{
    KU.mem_extend_cover(same, t, KU.letter_tuples(w, l, same, S), u, U, ht, hmu),
    Arr.DPair{
      Equal.trans(Nat, List.length(&2, Feedback.Color, u2),
        List.length(&2, Feedback.Color, u), 5n,
        KU.apply_assign_len(same, t, u), hulen),
      KU.agrees_step_all(w, l, r, r, u, fb, hnd_s, hlt_s, hulen,
        KU.all_in_nat_refl(r), hag_d)}})

def KU.cover_go_agrees(+fuel: Nat, +w: +List<Nat>, +S: +List<+List<Nat>>,
    +rem: +List<Nat>, +s: +List<Nat>,
    +hfuel: {Nat.is_le(List.length(&2, Nat, rem), fuel) == True{} : Bool},
    +hw: {List.length(&2, Nat, w) == 5n : Nat},
    +hs: {List.length(&2, Nat, s) == 5n : Nat},
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hnd: {KU.nat_nodup(rem) == True{} : Bool},
    +hlt: {KU.all_lt5(rem) == True{} : Bool},
    +hclo: {KU.closed_in(w, rem, rem) == True{} : Bool}) ->
  Sigma<&2, &2, +List<Feedback.Color>, u =>
    Arr.Arr.DPair<{KU.mem_fb(u, KU.cover_go(fuel, w, S, rem)) == True{} : Bool},
      Arr.Arr.DPair<{List.length(&2, Feedback.Color, u) == 5n : Nat},
        {KU.agrees_on(rem, u, Feedback.feedback(w, s)) == True{} : Bool}>>>:
  match fuel rem:
    case 0n Nil{}:
      (KU.fb5_zero(), Arr.DPair{
        KU.or_l(Feedback.feedback_eq(KU.fb5_zero(), KU.fb5_zero()), False{},
          KU.feedback_eq_refl(KU.fb5_zero())),
        Arr.DPair{{==}, {==}}})
    case 0n Con{+i0, +rt}:
      Empty.absurd(
        Sigma<&2, &2, +List<Feedback.Color>, u =>
          Arr.Arr.DPair<{KU.mem_fb(u, KU.fb5_zero() <> Nil{}) == True{} : Bool},
            Arr.Arr.DPair<{List.length(&2, Feedback.Color, u) == 5n : Nat},
              {KU.agrees_on(i0 <> rt, u, Feedback.feedback(w, s)) == True{} : Bool}>>>,
        Logic.Proof.false_ne_true(hfuel))
    case 1n+fp Nil{}:
      (KU.fb5_zero(), Arr.DPair{
        KU.or_l(Feedback.feedback_eq(KU.fb5_zero(), KU.fb5_zero()), False{},
          KU.feedback_eq_refl(KU.fb5_zero())),
        Arr.DPair{{==}, {==}}})
    case 1n+fp Con{+i0, +rt}:
      +r : +List<Nat> = i0 <> rt
      +l = KU.nth(i0, w)
      +same = KU.filter_eq(w, l, r)
      +diff = KU.filter_ne(w, l, r)
      +hcov_r = Logic.Proof.and_true_l(KU.covers_letter(w, l, r),
                  KU.closed_in(w, rt, r), hclo)
      +hcov_s = KU.covers_letter_filter_eq(w, l, r, 5n, hcov_r)
      +hnd_s = KU.filter_eq_nodup(w, l, r, hnd)
      +hlt_s = KU.filter_eq_all_lt5(w, l, r, hlt)
      +heq_s = KU.filter_eq_all_eq(w, l, r)
      +ht = KU.letter_tuples_mem(w, l, same, s, S, hw, hs, hm, hlt_s, heq_s, hcov_s)
      +ediff : {diff == KU.filter_ne(w, l, rt) : +List<Nat>} =
        Equal.cong(Bool, +List<Nat>,
          b => Feedback.Bool.case(+List<Nat>, b, KU.filter_ne(w, l, rt),
                 i0 <> KU.filter_ne(w, l, rt)),
          Nat.is_eq(l, l), True{}, NatProof.NatPrf.is_eq_refl(l))
      +hlen_d : {Nat.is_le(List.length(&2, Nat, diff), fp) == True{} : Bool} =
        NatProof.Nat.is_le_trans(List.length(&2, Nat, diff), List.length(&2, Nat, rt), fp,
          NatProof.Nat.is_le_eq_l(List.length(&2, Nat, rt),
            List.length(&2, Nat, KU.filter_ne(w, l, rt)), List.length(&2, Nat, diff),
            Equal.sym(Nat, List.length(&2, Nat, diff),
              List.length(&2, Nat, KU.filter_ne(w, l, rt)),
              Equal.cong(+List<Nat>, Nat, z => List.length(&2, Nat, z),
                diff, KU.filter_ne(w, l, rt), ediff)),
            KU.filter_ne_len_le(w, l, rt)),
          hfuel)
      +hclo_d = KU.closed_in_filter_ne(w, l, diff, r, hclo, KU.all_in_nat_refl(diff))
      KU.cover_step_sig(w, l, r, s, S, KU.cover_go(fp, w, S, diff), hnd_s, hlt_s, ht,
        KU.cover_go_agrees(fp, w, S, diff, s, hlen_d, hw, hs, hm,
          KU.filter_ne_nodup(w, l, r, hnd),
          KU.filter_ne_all_lt5(w, l, r, hlt), hclo_d))

# Destructure any length-5 feedback list into its five colors.
def KU.with_fb5(-R: Type, +xs: +List<Feedback.Color>,
    +h: {List.length(&2, Feedback.Color, xs) == 5n : Nat},
    k: @c0: Feedback.Color -> @c1: Feedback.Color -> @c2: Feedback.Color ->
       @c3: Feedback.Color -> @c4: Feedback.Color ->
       {xs == c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))) : +List<Feedback.Color>} -> R) -> R:
  match xs:
    case Con{+c0, Con{+c1, Con{+c2, Con{+c3, Con{+c4, Nil{}}}}}}:
      k(c0, c1, c2, c3, c4, {==})
    case Nil{}:
      Empty.absurd(R, NatProof.NatPrf.zero_ne_succ(4n, h))
    case Con{_, Nil{}}:
      Empty.absurd(R, NatProof.NatPrf.zero_ne_succ(3n,
        Equal.cong(Nat, Nat, NatProof.NatPrf.pred, 1n, 5n, h)))
    case Con{_, Con{_, Nil{}}}:
      Empty.absurd(R, NatProof.NatPrf.zero_ne_succ(2n,
        Equal.cong(Nat, Nat, x => NatProof.NatPrf.pred(NatProof.NatPrf.pred(x)), 2n, 5n, h)))
    case Con{_, Con{_, Con{_, Nil{}}}}:
      Empty.absurd(R, NatProof.NatPrf.zero_ne_succ(1n,
        Equal.cong(Nat, Nat,
          x => NatProof.NatPrf.pred(NatProof.NatPrf.pred(NatProof.NatPrf.pred(x))), 3n, 5n, h)))
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      Empty.absurd(R, NatProof.NatPrf.zero_ne_succ(0n,
        Equal.cong(Nat, Nat,
          x => NatProof.NatPrf.pred(NatProof.NatPrf.pred(
                 NatProof.NatPrf.pred(NatProof.NatPrf.pred(x)))), 4n, 5n, h)))
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, +r}}}}}}:
      +e1 = Equal.cong(Nat, Nat,
              x => NatProof.NatPrf.pred(NatProof.NatPrf.pred(
                     NatProof.NatPrf.pred(NatProof.NatPrf.pred(NatProof.NatPrf.pred(x))))),
              6n+List.length(&2, Feedback.Color, r), 5n, h)
      Empty.absurd(R, NatProof.NatPrf.zero_ne_succ(List.length(&2, Feedback.Color, r),
        Equal.sym(Nat, 1n+List.length(&2, Feedback.Color, r), 0n, e1)))

def KU.fb_eq_of_agrees5_lit(+a0: Feedback.Color, +a1: Feedback.Color,
    +a2: Feedback.Color, +a3: Feedback.Color, +a4: Feedback.Color,
    +b0: Feedback.Color, +b1: Feedback.Color, +b2: Feedback.Color,
    +b3: Feedback.Color, +b4: Feedback.Color,
    +ha: {KU.agrees_on(0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))),
            a0 <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{})))),
            b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{}))))) == True{} : Bool}) ->
  {a0 <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{}))))
   == b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{})))) : +List<Feedback.Color>}:
  +e0 = KU.color_eq_true(a0, b0,
          Logic.Proof.and_true_l(Feedback.Color.eq(a0, b0),
            Bool.and(Feedback.Color.eq(a1, b1),
              Bool.and(Feedback.Color.eq(a2, b2),
                Bool.and(Feedback.Color.eq(a3, b3),
                  Bool.and(Feedback.Color.eq(a4, b4), True{})))), ha))
  +r1 = Logic.Proof.and_true_r(Feedback.Color.eq(a0, b0),
          Bool.and(Feedback.Color.eq(a1, b1),
            Bool.and(Feedback.Color.eq(a2, b2),
              Bool.and(Feedback.Color.eq(a3, b3),
                Bool.and(Feedback.Color.eq(a4, b4), True{})))), ha)
  +e1 = KU.color_eq_true(a1, b1,
          Logic.Proof.and_true_l(Feedback.Color.eq(a1, b1),
            Bool.and(Feedback.Color.eq(a2, b2),
              Bool.and(Feedback.Color.eq(a3, b3),
                Bool.and(Feedback.Color.eq(a4, b4), True{}))), r1))
  +r2 = Logic.Proof.and_true_r(Feedback.Color.eq(a1, b1),
          Bool.and(Feedback.Color.eq(a2, b2),
            Bool.and(Feedback.Color.eq(a3, b3),
              Bool.and(Feedback.Color.eq(a4, b4), True{}))), r1)
  +e2 = KU.color_eq_true(a2, b2,
          Logic.Proof.and_true_l(Feedback.Color.eq(a2, b2),
            Bool.and(Feedback.Color.eq(a3, b3),
              Bool.and(Feedback.Color.eq(a4, b4), True{})), r2))
  +r3 = Logic.Proof.and_true_r(Feedback.Color.eq(a2, b2),
          Bool.and(Feedback.Color.eq(a3, b3),
            Bool.and(Feedback.Color.eq(a4, b4), True{})), r2)
  +e3 = KU.color_eq_true(a3, b3,
          Logic.Proof.and_true_l(Feedback.Color.eq(a3, b3),
            Bool.and(Feedback.Color.eq(a4, b4), True{}), r3))
  +r4 = Logic.Proof.and_true_r(Feedback.Color.eq(a3, b3),
          Bool.and(Feedback.Color.eq(a4, b4), True{}), r3)
  +e4 = KU.color_eq_true(a4, b4,
          Logic.Proof.and_true_l(Feedback.Color.eq(a4, b4), True{}, r4))
  +s4 : {a4 <> Nil{} == b4 <> Nil{} : +List<Feedback.Color>} =
    Equal.cong(Feedback.Color, +List<Feedback.Color>, c => c <> Nil{}, a4, b4, e4)
  +s3 : {a3 <> (a4 <> Nil{}) == b3 <> (b4 <> Nil{}) : +List<Feedback.Color>} =
    Equal.trans(+List<Feedback.Color>,
      a3 <> (a4 <> Nil{}), b3 <> (a4 <> Nil{}), b3 <> (b4 <> Nil{}),
      Equal.cong(Feedback.Color, +List<Feedback.Color>, c => c <> (a4 <> Nil{}), a3, b3, e3),
      Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>, r => b3 <> r,
        a4 <> Nil{}, b4 <> Nil{}, s4))
  +s2 : {a2 <> (a3 <> (a4 <> Nil{})) == b2 <> (b3 <> (b4 <> Nil{})) : +List<Feedback.Color>} =
    Equal.trans(+List<Feedback.Color>,
      a2 <> (a3 <> (a4 <> Nil{})), b2 <> (a3 <> (a4 <> Nil{})), b2 <> (b3 <> (b4 <> Nil{})),
      Equal.cong(Feedback.Color, +List<Feedback.Color>,
        c => c <> (a3 <> (a4 <> Nil{})), a2, b2, e2),
      Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>, r => b2 <> r,
        a3 <> (a4 <> Nil{}), b3 <> (b4 <> Nil{}), s3))
  +s1 : {a1 <> (a2 <> (a3 <> (a4 <> Nil{})))
         == b1 <> (b2 <> (b3 <> (b4 <> Nil{}))) : +List<Feedback.Color>} =
    Equal.trans(+List<Feedback.Color>,
      a1 <> (a2 <> (a3 <> (a4 <> Nil{}))), b1 <> (a2 <> (a3 <> (a4 <> Nil{}))),
      b1 <> (b2 <> (b3 <> (b4 <> Nil{}))),
      Equal.cong(Feedback.Color, +List<Feedback.Color>,
        c => c <> (a2 <> (a3 <> (a4 <> Nil{}))), a1, b1, e1),
      Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>, r => b1 <> r,
        a2 <> (a3 <> (a4 <> Nil{})), b2 <> (b3 <> (b4 <> Nil{})), s2))
  Equal.trans(+List<Feedback.Color>,
    a0 <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{})))),
    b0 <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{})))),
    b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{})))),
    Equal.cong(Feedback.Color, +List<Feedback.Color>,
      c => c <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{})))), a0, b0, e0),
    Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>, r => b0 <> r,
      a1 <> (a2 <> (a3 <> (a4 <> Nil{}))), b1 <> (b2 <> (b3 <> (b4 <> Nil{}))), s1))

def KU.fb_eq_of_agrees5(+u: +List<Feedback.Color>, +fb: +List<Feedback.Color>,
    +hu: {List.length(&2, Feedback.Color, u) == 5n : Nat},
    +hfb: {List.length(&2, Feedback.Color, fb) == 5n : Nat},
    +ha: {KU.agrees_on(0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))), u, fb) == True{} : Bool}) ->
  {u == fb : +List<Feedback.Color>}:
  KU.with_fb5({u == fb : +List<Feedback.Color>}, u, hu,
    +a0 => +a1 => +a2 => +a3 => +a4 => +eu =>
    KU.with_fb5({u == fb : +List<Feedback.Color>}, fb, hfb,
      +b0 => +b1 => +b2 => +b3 => +b4 => +efb =>
      +ha2 = Equal.trans(Bool,
               KU.agrees_on(0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))),
                 a0 <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{})))),
                 b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{}))))),
               KU.agrees_on(0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))), u, fb), True{},
               Equal.trans(Bool,
                 KU.agrees_on(0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))),
                   a0 <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{})))),
                   b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{}))))),
                 KU.agrees_on(0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))),
                   u, b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{}))))),
                 KU.agrees_on(0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))), u, fb),
                 Equal.cong(+List<Feedback.Color>, Bool,
                   z => KU.agrees_on(0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))),
                          z, b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{}))))),
                   a0 <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{})))), u,
                   Equal.sym(+List<Feedback.Color>, u,
                     a0 <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{})))), eu)),
                 Equal.cong(+List<Feedback.Color>, Bool,
                   z => KU.agrees_on(0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))), u, z),
                   b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{})))), fb,
                   Equal.sym(+List<Feedback.Color>, fb,
                     b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{})))), efb))),
               ha)
      Equal.trans(+List<Feedback.Color>, u,
        a0 <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{})))), fb, eu,
        Equal.trans(+List<Feedback.Color>,
          a0 <> (a1 <> (a2 <> (a3 <> (a4 <> Nil{})))),
          b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{})))), fb,
          KU.fb_eq_of_agrees5_lit(a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, ha2),
          Equal.sym(+List<Feedback.Color>, fb,
            b0 <> (b1 <> (b2 <> (b3 <> (b4 <> Nil{})))), efb)))))

def KU.covers_all5_case(b: Bool) ->
  {Feedback.Bool.case(Bool, b, True{}, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def KU.covers_letter_all5(+w: +List<Nat>, +l: Nat) ->
  {KU.covers_letter(w, l, 0n <> (1n <> (2n <> (3n <> (4n <> Nil{}))))) == True{} : Bool}:
  +c0 = KU.covers_all5_case(Nat.is_eq(KU.nth(0n, w), l))
  +c1 = KU.covers_all5_case(Nat.is_eq(KU.nth(1n, w), l))
  +c2 = KU.covers_all5_case(Nat.is_eq(KU.nth(2n, w), l))
  +c3 = KU.covers_all5_case(Nat.is_eq(KU.nth(3n, w), l))
  +c4 = KU.covers_all5_case(Nat.is_eq(KU.nth(4n, w), l))
  Logic.Proof.and_intro(
    Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(4n, w), l), True{}, True{}),
    Bool.and(Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(3n, w), l), True{}, True{}),
      Bool.and(Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(2n, w), l), True{}, True{}),
        Bool.and(Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(1n, w), l), True{}, True{}),
          Bool.and(Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(0n, w), l), True{}, True{}),
                   True{})))),
    c4,
    Logic.Proof.and_intro(
      Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(3n, w), l), True{}, True{}),
      Bool.and(Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(2n, w), l), True{}, True{}),
        Bool.and(Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(1n, w), l), True{}, True{}),
          Bool.and(Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(0n, w), l), True{}, True{}),
                   True{}))),
      c3,
      Logic.Proof.and_intro(
        Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(2n, w), l), True{}, True{}),
        Bool.and(Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(1n, w), l), True{}, True{}),
          Bool.and(Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(0n, w), l), True{}, True{}),
                   True{})),
        c2,
        Logic.Proof.and_intro(
          Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(1n, w), l), True{}, True{}),
          Bool.and(Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(0n, w), l), True{}, True{}),
                   True{}),
          c1,
          Logic.Proof.and_intro(
            Feedback.Bool.case(Bool, Nat.is_eq(KU.nth(0n, w), l), True{}, True{}),
            True{}, c0, {==})))))

def KU.closed_all5(+w: +List<Nat>) ->
  {KU.closed_in(w, 0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))),
                   0n <> (1n <> (2n <> (3n <> (4n <> Nil{}))))) == True{} : Bool}:
  +r : +List<Nat> = 0n <> (1n <> (2n <> (3n <> (4n <> Nil{}))))
  Logic.Proof.and_intro(KU.covers_letter(w, KU.nth(0n, w), r),
    KU.closed_in(w, 1n <> (2n <> (3n <> (4n <> Nil{}))), r),
    KU.covers_letter_all5(w, KU.nth(0n, w)),
    Logic.Proof.and_intro(KU.covers_letter(w, KU.nth(1n, w), r),
      KU.closed_in(w, 2n <> (3n <> (4n <> Nil{})), r),
      KU.covers_letter_all5(w, KU.nth(1n, w)),
      Logic.Proof.and_intro(KU.covers_letter(w, KU.nth(2n, w), r),
        KU.closed_in(w, 3n <> (4n <> Nil{}), r),
        KU.covers_letter_all5(w, KU.nth(2n, w)),
        Logic.Proof.and_intro(KU.covers_letter(w, KU.nth(3n, w), r),
          KU.closed_in(w, 4n <> Nil{}, r),
          KU.covers_letter_all5(w, KU.nth(3n, w)),
          Logic.Proof.and_intro(KU.covers_letter(w, KU.nth(4n, w), r), True{},
            KU.covers_letter_all5(w, KU.nth(4n, w)), {==})))))

def KU.fb_in_cover_all_go(+w: +List<Nat>, +s: +List<Nat>, +S: +List<+List<Nat>>,
    +hw: {List.length(&2, Nat, w) == 5n : Nat},
    sig: Sigma<&2, &2, +List<Feedback.Color>, u =>
      Arr.Arr.DPair<{KU.mem_fb(u, KU.cover_all(w, S)) == True{} : Bool},
        Arr.Arr.DPair<{List.length(&2, Feedback.Color, u) == 5n : Nat},
          {KU.agrees_on(0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))),
                        u, Feedback.feedback(w, s)) == True{} : Bool}>>>) ->
  {KU.mem_fb(Feedback.feedback(w, s), KU.cover_all(w, S)) == True{} : Bool}:
  (+u, +p) = sig
  Arr.DPair{+hmu, +p2} = p
  Arr.DPair{+hulen, +hag} = p2
  +hfb5 : {List.length(&2, Feedback.Color, Feedback.feedback(w, s)) == 5n : Nat} =
    Equal.trans(Nat, List.length(&2, Feedback.Color, Feedback.feedback(w, s)),
      List.length(&2, Nat, w), 5n, KU.feedback_length(w, s), hw)
  +euf : {u == Feedback.feedback(w, s) : +List<Feedback.Color>} =
    KU.fb_eq_of_agrees5(u, Feedback.feedback(w, s), hulen, hfb5, hag)
  Equal.trans(Bool,
    KU.mem_fb(Feedback.feedback(w, s), KU.cover_all(w, S)),
    KU.mem_fb(u, KU.cover_all(w, S)), True{},
    Equal.cong(+List<Feedback.Color>, Bool, z => KU.mem_fb(z, KU.cover_all(w, S)),
      Feedback.feedback(w, s), u,
      Equal.sym(+List<Feedback.Color>, u, Feedback.feedback(w, s), euf)), hmu)

def KU.map_fb_in_cover_all_go(+w: +List<Nat>, +S0: +List<+List<Nat>>,
    +S: +List<+List<Nat>>,
    +hw: {List.length(&2, Nat, w) == 5n : Nat},
    +hS: {KU.all_len5(S) == True{} : Bool},
    +hsub: {KU.word_subset(S0, S) == True{} : Bool}) ->
  {KU.fb_subset(KU.map_fb(w, S0), KU.cover_all(w, S)) == True{} : Bool}:
  match S0:
    case Nil{}:
      {==}
    case Con{+s, +t}:
      +hm = Logic.Proof.and_true_l(KU.mem_word(s, S), KU.word_subset(t, S), hsub)
      +ht = Logic.Proof.and_true_r(KU.mem_word(s, S), KU.word_subset(t, S), hsub)
      +hs5 = KU.len5_of_mem(s, S, hS, hm)
      +h1 = KU.fb_in_cover_all_go(w, s, S, hw,
              KU.cover_go_agrees(5n, w, S,
                0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))), s,
                {==}, hw, hs5, hm, {==}, {==}, KU.closed_all5(w)))
      Logic.Proof.and_intro(
        KU.mem_fb(Feedback.feedback(w, s), KU.cover_all(w, S)),
        KU.fb_subset(KU.map_fb(w, t), KU.cover_all(w, S)),
        h1, KU.map_fb_in_cover_all_go(w, t, S, hw, hS, ht))

def KU.word_subset_refl(+S: +List<+List<Nat>>) ->
  {KU.word_subset(S, S) == True{} : Bool}:
  match S:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Logic.Proof.and_intro(
        Bool.or(Feedback.word_eq(h, h), KU.mem_word(h, t)),
        KU.word_subset(t, h <> t),
        KU.or_l(Feedback.word_eq(h, h), KU.mem_word(h, t), KU.word_eq_refl(h)),
        KU.word_subset_cons_r(t, h, t, KU.word_subset_refl(t)))

# `prod_pfct(w, [0,1,2,3,4], S) == pfct_prod(w, S)` (reassociate 5 factors and drop `* 1`).
def KU.prod_pfct_5(+w: +List<Nat>, +S: +List<+List<Nat>>) ->
  {KU.prod_pfct(w, 0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))), S)
   == KU.pfct_prod(w, S) : Nat}:
  +f0 = KU.pfct_at(w, 0n, S)
  +f1 = KU.pfct_at(w, 1n, S)
  +f2 = KU.pfct_at(w, 2n, S)
  +f3 = KU.pfct_at(w, 3n, S)
  +f4 = KU.pfct_at(w, 4n, S)
  +e4 : {Nat.mul(f4, 1n) == f4 : Nat} = CB.CB.mul_one(f4)
  +e3 : {Nat.mul(f3, Nat.mul(f4, 1n)) == Nat.mul(f3, f4) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(f3, z), Nat.mul(f4, 1n), f4, e4)
  +e2 : {Nat.mul(f2, Nat.mul(f3, Nat.mul(f4, 1n))) == Nat.mul(f2, Nat.mul(f3, f4)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(f2, z),
      Nat.mul(f3, Nat.mul(f4, 1n)), Nat.mul(f3, f4), e3)
  +e1 : {Nat.mul(f1, Nat.mul(f2, Nat.mul(f3, Nat.mul(f4, 1n))))
         == Nat.mul(f1, Nat.mul(f2, Nat.mul(f3, f4))) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(f1, z),
      Nat.mul(f2, Nat.mul(f3, Nat.mul(f4, 1n))), Nat.mul(f2, Nat.mul(f3, f4)), e2)
  +e0 : {Nat.mul(f0, Nat.mul(f1, Nat.mul(f2, Nat.mul(f3, Nat.mul(f4, 1n)))))
         == Nat.mul(f0, Nat.mul(f1, Nat.mul(f2, Nat.mul(f3, f4)))) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(f0, z),
      Nat.mul(f1, Nat.mul(f2, Nat.mul(f3, Nat.mul(f4, 1n)))),
      Nat.mul(f1, Nat.mul(f2, Nat.mul(f3, f4))), e1)
  +ea1 : {Nat.mul(f0, Nat.mul(f1, Nat.mul(f2, Nat.mul(f3, f4))))
          == Nat.mul(Nat.mul(f0, f1), Nat.mul(f2, Nat.mul(f3, f4))) : Nat} =
    Equal.sym(Nat, Nat.mul(Nat.mul(f0, f1), Nat.mul(f2, Nat.mul(f3, f4))),
      Nat.mul(f0, Nat.mul(f1, Nat.mul(f2, Nat.mul(f3, f4)))),
      KU.mul_assoc(f0, f1, Nat.mul(f2, Nat.mul(f3, f4))))
  +ea2 : {Nat.mul(Nat.mul(f0, f1), Nat.mul(f2, Nat.mul(f3, f4)))
          == Nat.mul(Nat.mul(Nat.mul(f0, f1), f2), Nat.mul(f3, f4)) : Nat} =
    Equal.sym(Nat, Nat.mul(Nat.mul(Nat.mul(f0, f1), f2), Nat.mul(f3, f4)),
      Nat.mul(Nat.mul(f0, f1), Nat.mul(f2, Nat.mul(f3, f4))),
      KU.mul_assoc(Nat.mul(f0, f1), f2, Nat.mul(f3, f4)))
  +ea3 : {Nat.mul(Nat.mul(Nat.mul(f0, f1), f2), Nat.mul(f3, f4))
          == Nat.mul(Nat.mul(Nat.mul(Nat.mul(f0, f1), f2), f3), f4) : Nat} =
    Equal.sym(Nat, Nat.mul(Nat.mul(Nat.mul(Nat.mul(f0, f1), f2), f3), f4),
      Nat.mul(Nat.mul(Nat.mul(f0, f1), f2), Nat.mul(f3, f4)),
      KU.mul_assoc(Nat.mul(Nat.mul(f0, f1), f2), f3, f4))
  Equal.trans(Nat,
    KU.prod_pfct(w, 0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))), S),
    Nat.mul(f0, Nat.mul(f1, Nat.mul(f2, Nat.mul(f3, f4)))),
    KU.pfct_prod(w, S), e0,
    Equal.trans(Nat,
      Nat.mul(f0, Nat.mul(f1, Nat.mul(f2, Nat.mul(f3, f4)))),
      Nat.mul(Nat.mul(f0, f1), Nat.mul(f2, Nat.mul(f3, f4))),
      KU.pfct_prod(w, S), ea1,
      Equal.trans(Nat,
        Nat.mul(Nat.mul(f0, f1), Nat.mul(f2, Nat.mul(f3, f4))),
        Nat.mul(Nat.mul(Nat.mul(f0, f1), f2), Nat.mul(f3, f4)),
        KU.pfct_prod(w, S), ea2, ea3)))

# MAIN COMBINATORIAL THEOREM:
# For every 5-letter guess `w` and candidate list `S` of 5-letter words,
# `KU.classes(w, S) <= KU.pfct_prod(w, S)`.
def KU.classes_le_pfct_prod(+w: +List<Nat>, +S: +List<+List<Nat>>,
    +hw: {List.length(&2, Nat, w) == 5n : Nat},
    +hS: {KU.all_len5(S) == True{} : Bool}) ->
  {Nat.is_le(KU.classes(w, S), KU.pfct_prod(w, S)) == True{} : Bool}:
  +hcov = KU.classes_le_of_cover(w, S, KU.cover_all(w, S),
            KU.map_fb_in_cover_all_go(w, S, S, hw, hS, KU.word_subset_refl(S)))
  +hlen = KU.cover_go_len_le(5n, w, S,
            0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))), hS, {==}, {==})
  NatProof.Nat.is_le_eq_r(KU.classes(w, S),
    KU.prod_pfct(w, 0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))), S),
    KU.pfct_prod(w, S),
    KU.prod_pfct_5(w, S),
    NatProof.Nat.is_le_trans(KU.classes(w, S),
      List.length(&2, +List<Feedback.Color>, KU.cover_all(w, S)),
      KU.prod_pfct(w, 0n <> (1n <> (2n <> (3n <> (4n <> Nil{})))), S),
      hcov, hlen))


# ---------------------------------------------------------------------------
# Section 3a: Word/U32 bit lemmas, word mask bit formulas, and `K.brmask`
# ---------------------------------------------------------------------------

def KU.wbit(+n: Nat, +j: Nat, +w: Word(n)) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      match j:
        case 0n:
          match w:
            case WCon{b, t}:
              b
        case 1n+jp:
          match w:
            case WCon{b, t}:
              KU.wbit(p, jp, t)

def KU.ubit(+j: Nat, +u: U32) -> Bool:
  match u:
    case U32{w}:
      KU.wbit(32n, j, w)

def KU.wbit_zero(+n: Nat, +j: Nat) ->
  {KU.wbit(n, j, Word.zero(n)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match j:
        case 0n:
          {==}
        case 1n+jp:
          KU.wbit_zero(p, jp)

def KU.ubit_zero(+j: Nat) -> {KU.ubit(j, 0) == False{} : Bool}:
  KU.wbit_zero(32n, j)

def KU.wbit_or(+n: Nat, +j: Nat, +a: Word(n), +b: Word(n)) ->
  {KU.wbit(n, j, Word.or(n, a, b))
   == Bool.or(KU.wbit(n, j, a), KU.wbit(n, j, b)) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match j:
        case 0n:
          match a b:
            case WCon{ab, at} WCon{bb, bt}:
              {==}
        case 1n+jp:
          match a b:
            case WCon{ab, at} WCon{bb, bt}:
              KU.wbit_or(p, jp, at, bt)

def KU.ubit_or(+j: Nat, +a: U32, +b: U32) ->
  {KU.ubit(j, U32.or(a, b)) == Bool.or(KU.ubit(j, a), KU.ubit(j, b)) : Bool}:
  match a b:
    case U32{wa} U32{wb}:
      KU.wbit_or(32n, j, wa, wb)

def KU.wbit_and(+n: Nat, +j: Nat, +a: Word(n), +b: Word(n)) ->
  {KU.wbit(n, j, Word.and(n, a, b))
   == Bool.and(KU.wbit(n, j, a), KU.wbit(n, j, b)) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match j:
        case 0n:
          match a b:
            case WCon{ab, at} WCon{bb, bt}:
              {==}
        case 1n+jp:
          match a b:
            case WCon{ab, at} WCon{bb, bt}:
              KU.wbit_and(p, jp, at, bt)

def KU.ubit_and(+j: Nat, +a: U32, +b: U32) ->
  {KU.ubit(j, U32.and(a, b)) == Bool.and(KU.ubit(j, a), KU.ubit(j, b)) : Bool}:
  match a b:
    case U32{wa} U32{wb}:
      KU.wbit_and(32n, j, wa, wb)

def KU.wbit_xor(+n: Nat, +j: Nat, +a: Word(n), +b: Word(n)) ->
  {KU.wbit(n, j, Word.xor(n, a, b))
   == Bool.xor(KU.wbit(n, j, a), KU.wbit(n, j, b)) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match j:
        case 0n:
          match a b:
            case WCon{ab, at} WCon{bb, bt}:
              {==}
        case 1n+jp:
          match a b:
            case WCon{ab, at} WCon{bb, bt}:
              KU.wbit_xor(p, jp, at, bt)

def KU.ubit_xor(+j: Nat, +a: U32, +b: U32) ->
  {KU.ubit(j, U32.xor(a, b)) == Bool.xor(KU.ubit(j, a), KU.ubit(j, b)) : Bool}:
  match a b:
    case U32{wa} U32{wb}:
      KU.wbit_xor(32n, j, wa, wb)

def KU.word_ones(+n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, KU.word_ones(p)}

def KU.maxu_eq_ones() -> {K.maxu() == U32{KU.word_ones(32n)} : U32}:
  {==}

def KU.wbit_ones(+n: Nat, +j: Nat,
    +hj: {Nat.is_lt(j, n) == True{} : Bool}) ->
  {KU.wbit(n, j, KU.word_ones(n)) == True{} : Bool}:
  match n j:
    case 0n _:
      Empty.absurd({False{} == True{} : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{},
            Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, KU.nat_lt_zero_false(j)), hj)))
    case 1n+p 0n:
      {==}
    case 1n+p 1n+jp:
      KU.wbit_ones(p, jp, hj)

def KU.ubit_maxu(+j: Nat, +hj: {Nat.is_lt(j, 32n) == True{} : Bool}) ->
  {KU.ubit(j, K.maxu()) == True{} : Bool}:
  Equal.trans(Bool, KU.ubit(j, K.maxu()), KU.ubit(j, U32{KU.word_ones(32n)}), True{},
    Equal.cong(U32, Bool, u => KU.ubit(j, u), K.maxu(), U32{KU.word_ones(32n)},
      KU.maxu_eq_ones()),
    KU.wbit_ones(32n, j, hj))

def KU.bool_xor_true_r(b: Bool) -> {Bool.xor(b, True{}) == Bool.not(b) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def KU.ubit_not(+j: Nat, +a: U32, +hj: {Nat.is_lt(j, 32n) == True{} : Bool}) ->
  {KU.ubit(j, U32.xor(a, K.maxu())) == Bool.not(KU.ubit(j, a)) : Bool}:
  Equal.trans(Bool, KU.ubit(j, U32.xor(a, K.maxu())),
    Bool.xor(KU.ubit(j, a), KU.ubit(j, K.maxu())), Bool.not(KU.ubit(j, a)),
    KU.ubit_xor(j, a, K.maxu()),
    Equal.trans(Bool, Bool.xor(KU.ubit(j, a), KU.ubit(j, K.maxu())),
      Bool.xor(KU.ubit(j, a), True{}), Bool.not(KU.ubit(j, a)),
      Equal.cong(Bool, Bool, x => Bool.xor(KU.ubit(j, a), x),
        KU.ubit(j, K.maxu()), True{}, KU.ubit_maxu(j, hj)),
      KU.bool_xor_true_r(KU.ubit(j, a))))

# If any bit of `u` is `True`, then `u != 0` and `A.nz(u) == 1`.
def KU.u32_ne_zero_of_ubit(+j: Nat, +u: U32,
    +hb: {KU.ubit(j, u) == True{} : Bool}) ->
  {U32.is_eq(u, 0) == False{} : Bool}:
  FbProof.BoolProof.false_of_not_true(U32.is_eq(u, 0),
    heq =>
      +eu0 = Arr.Arr.u32_is_eq_true(u, 0, heq)
      Logic.Proof.false_ne_true(
        Equal.trans(Bool, False{}, KU.ubit(j, 0), True{},
          Equal.sym(Bool, KU.ubit(j, 0), False{}, KU.ubit_zero(j)),
          Equal.trans(Bool, KU.ubit(j, 0), KU.ubit(j, u), True{},
            Equal.cong(U32, Bool, z => KU.ubit(j, z), 0, u,
              Equal.sym(U32, u, 0, eu0)), hb))))

def KU.nz_eq1_of_ubit(+j: Nat, +u: U32,
    +hb: {KU.ubit(j, u) == True{} : Bool}) ->
  {A.nz(u) == 1 : U32}:
  +hne = KU.u32_ne_zero_of_ubit(j, u, hb)
  Equal.trans(U32, A.nz(u), FA.FA.b01(Bool.not(U32.is_eq(u, 0))), 1,
    FA.FA.nz_eq(u),
    Equal.cong(Bool, U32, x => FA.FA.b01(Bool.not(x)), U32.is_eq(u, 0), False{}, hne))

# --- Left-shift bit lemma and `T.lbit` ---

def KU.shl_spec(+n: Nat, +j: Nat, +c: Bool, +w: Word(n)) -> Bool:
  match j:
    case 0n:
      c
    case 1n+jp:
      KU.wbit(n, jp, w)

def KU.shl_spec_eq_wbit(+p: Nat, +jp: Nat, +b: Bool, +t: Word(p)) ->
  {KU.shl_spec(p, jp, b, t) == KU.wbit(1n+p, jp, WCon{b, t}) : Bool}:
  match jp:
    case 0n:
      {==}
    case 1n+jpp:
      {==}

def KU.wbit_shl_put(+n: Nat, +j: Nat, +c: Bool, +w: Word(n),
    +hj: {Nat.is_lt(j, n) == True{} : Bool}) ->
  {KU.wbit(n, j, Word.shl.put(n, c, w)) == KU.shl_spec(n, j, c, w) : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {False{} == KU.shl_spec(0n, j, c, w) : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{},
            Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, KU.nat_lt_zero_false(j)), hj)))
    case 1n+p:
      match j:
        case 0n:
          match w:
            case WCon{b, t}:
              {==}
        case 1n+jp:
          match w:
            case WCon{b, t}:
              Equal.trans(Bool, KU.wbit(p, jp, Word.shl.put(p, b, t)),
                KU.shl_spec(p, jp, b, t), KU.wbit(1n+p, jp, WCon{b, t}),
                KU.wbit_shl_put(p, jp, b, t, hj),
                KU.shl_spec_eq_wbit(p, jp, b, t))

def KU.wbit_shl(+n: Nat, +j: Nat, +w: Word(n),
    +hj: {Nat.is_lt(j, n) == True{} : Bool}) ->
  {KU.wbit(n, j, Word.shl(n, w)) == KU.shl_spec(n, j, False{}, w) : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {False{} == KU.shl_spec(0n, j, False{}, w) : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{},
            Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, KU.nat_lt_zero_false(j)), hj)))
    case 1n+p:
      match j:
        case 0n:
          match w:
            case WCon{b, t}:
              {==}
        case 1n+jp:
          match w:
            case WCon{b, t}:
              Equal.trans(Bool, KU.wbit(p, jp, Word.shl.put(p, b, t)),
                KU.shl_spec(p, jp, b, t), KU.wbit(1n+p, jp, WCon{b, t}),
                KU.wbit_shl_put(p, jp, b, t, hj),
                KU.shl_spec_eq_wbit(p, jp, b, t))

def KU.ubit_shl_spec(+j: Nat, +u: U32) -> Bool:
  match j:
    case 0n:
      False{}
    case 1n+jp:
      KU.ubit(jp, u)

def KU.ubit_shl(+j: Nat, +u: U32,
    +hj: {Nat.is_lt(j, 32n) == True{} : Bool}) ->
  {KU.ubit(j, U32.shl(u)) == KU.ubit_shl_spec(j, u) : Bool}:
  match j u:
    case 0n U32{w}:
      KU.wbit_shl(32n, 0n, w, hj)
    case 1n+jp U32{w}:
      KU.wbit_shl(32n, 1n+jp, w, hj)

def KU.ubit_one(+j: Nat) -> {KU.ubit(j, 1) == Nat.is_eq(j, 0n) : Bool}:
  match j:
    case 0n:
      {==}
    case 1n+jp:
      KU.wbit_zero(31n, jp)

def KU.ubit_shln1(+k: Nat, +j: Nat,
    +hj: {Nat.is_lt(j, 32n) == True{} : Bool}) ->
  {KU.ubit(j, U32.shln(1, k)) == Nat.is_eq(j, k) : Bool}:
  match k:
    case 0n:
      KU.ubit_one(j)
    case 1n+kp:
      match j:
        case 0n:
          KU.ubit_shl(0n, U32.shln(1, kp), hj)
        case 1n+jp:
          +e1 = KU.ubit_shl(1n+jp, U32.shln(1, kp), hj)
          +hjp : {Nat.is_lt(jp, 32n) == True{} : Bool} =
            NatProof.Nat.is_le_lt_trans(jp, 1n+jp, 32n,
              NatProof.Nat.is_le_of_lt(jp, 1n+jp, NatProof.Nat.is_lt_succ_self(jp)), hj)
          Equal.trans(Bool, KU.ubit(1n+jp, U32.shl(U32.shln(1, kp))),
            KU.ubit(jp, U32.shln(1, kp)), Nat.is_eq(jp, kp),
            e1, KU.ubit_shln1(kp, jp, hjp))

def KU.ubit_lbit(+u: U32, +j: Nat,
    +hj: {Nat.is_lt(j, 32n) == True{} : Bool}) ->
  {KU.ubit(j, T.lbit(u)) == Nat.is_eq(j, U32.to_nat(u)) : Bool}:
  KU.ubit_shln1(U32.to_nat(u), j, hj)

# --- 5-boolean identities for `lmask5` and `ldup5` ---

def KU.or5_ge1(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool) ->
  {Bool.or(Bool.or(b0, b1), Bool.or(Bool.or(b2, b3), b4))
   == Nat.is_le(1n, Nat.add(KU.b2n(b0),
                      Nat.add(KU.b2n(b1),
                        Nat.add(KU.b2n(b2),
                          Nat.add(KU.b2n(b3),
                            Nat.add(KU.b2n(b4), 0n)))))) : Bool}:
  match b0 b1 b2 b3 b4:
    case True{} _ _ _ _:
      Equal.sym(Bool, Nat.is_le(0n,
        Nat.add(KU.b2n(b1), Nat.add(KU.b2n(b2), Nat.add(KU.b2n(b3), Nat.add(KU.b2n(b4), 0n))))),
        True{},
        NatProof.Nat.is_le_zero_l(
          Nat.add(KU.b2n(b1), Nat.add(KU.b2n(b2), Nat.add(KU.b2n(b3), Nat.add(KU.b2n(b4), 0n))))))
    case False{} True{} _ _ _:
      Equal.sym(Bool, Nat.is_le(0n,
        Nat.add(KU.b2n(b2), Nat.add(KU.b2n(b3), Nat.add(KU.b2n(b4), 0n)))),
        True{},
        NatProof.Nat.is_le_zero_l(
          Nat.add(KU.b2n(b2), Nat.add(KU.b2n(b3), Nat.add(KU.b2n(b4), 0n)))))
    case False{} False{} True{} _ _:
      Equal.sym(Bool, Nat.is_le(0n, Nat.add(KU.b2n(b3), Nat.add(KU.b2n(b4), 0n))),
        True{}, NatProof.Nat.is_le_zero_l(Nat.add(KU.b2n(b3), Nat.add(KU.b2n(b4), 0n))))
    case False{} False{} False{} True{} _:
      Equal.sym(Bool, Nat.is_le(0n, Nat.add(KU.b2n(b4), 0n)),
        True{}, NatProof.Nat.is_le_zero_l(Nat.add(KU.b2n(b4), 0n)))
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

def KU.dup5_bool(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool) -> Bool:
  Bool.or(Bool.or(Bool.or(Bool.and(b0, b1), Bool.and(b0, b2)),
                  Bool.or(Bool.and(b0, b3), Bool.and(b0, b4))),
          Bool.or(Bool.or(Bool.or(Bool.and(b1, b2), Bool.and(b1, b3)),
                          Bool.or(Bool.and(b1, b4), Bool.and(b2, b3))),
                  Bool.or(Bool.and(b2, b4), Bool.and(b3, b4))))

def KU.dup5_ge2(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool) ->
  {KU.dup5_bool(b0, b1, b2, b3, b4)
   == Nat.is_le(2n, Nat.add(KU.b2n(b0),
                      Nat.add(KU.b2n(b1),
                        Nat.add(KU.b2n(b2),
                          Nat.add(KU.b2n(b3),
                            Nat.add(KU.b2n(b4), 0n)))))) : Bool}:
  match b0 b1 b2 b3 b4:
    case True{} True{} _ _ _:
      Equal.sym(Bool, Nat.is_le(0n,
        Nat.add(KU.b2n(b2), Nat.add(KU.b2n(b3), Nat.add(KU.b2n(b4), 0n)))),
        True{},
        NatProof.Nat.is_le_zero_l(
          Nat.add(KU.b2n(b2), Nat.add(KU.b2n(b3), Nat.add(KU.b2n(b4), 0n)))))
    case True{} False{} True{} _ _:
      Equal.sym(Bool, Nat.is_le(0n, Nat.add(KU.b2n(b3), Nat.add(KU.b2n(b4), 0n))),
        True{}, NatProof.Nat.is_le_zero_l(Nat.add(KU.b2n(b3), Nat.add(KU.b2n(b4), 0n))))
    case True{} False{} False{} True{} _:
      Equal.sym(Bool, Nat.is_le(0n, Nat.add(KU.b2n(b4), 0n)),
        True{}, NatProof.Nat.is_le_zero_l(Nat.add(KU.b2n(b4), 0n)))
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} _ _:
      Equal.sym(Bool, Nat.is_le(0n, Nat.add(KU.b2n(b3), Nat.add(KU.b2n(b4), 0n))),
        True{}, NatProof.Nat.is_le_zero_l(Nat.add(KU.b2n(b3), Nat.add(KU.b2n(b4), 0n))))
    case False{} True{} False{} True{} _:
      Equal.sym(Bool, Nat.is_le(0n, Nat.add(KU.b2n(b4), 0n)),
        True{}, NatProof.Nat.is_le_zero_l(Nat.add(KU.b2n(b4), 0n)))
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} _:
      Equal.sym(Bool, Nat.is_le(0n, Nat.add(KU.b2n(b4), 0n)),
        True{}, NatProof.Nat.is_le_zero_l(Nat.add(KU.b2n(b4), 0n)))
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

def KU.ubit_lmask5(+u0: U32, +u1: U32, +u2: U32, +u3: U32, +u4: U32, +l: Nat,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, T.lmask5(u0, u1, u2, u3, u4))
   == Nat.is_le(1n, KU.cnt(l,
        U32.to_nat(u0) <> (U32.to_nat(u1) <> (U32.to_nat(u2) <>
          (U32.to_nat(u3) <> (U32.to_nat(u4) <> Nil{})))))) : Bool}:
  +b0 = T.lbit(u0)
  +b1 = T.lbit(u1)
  +b2 = T.lbit(u2)
  +b3 = T.lbit(u3)
  +b4 = T.lbit(u4)
  +e0 = KU.ubit_lbit(u0, l, hl)
  +e1 = KU.ubit_lbit(u1, l, hl)
  +e2 = KU.ubit_lbit(u2, l, hl)
  +e3 = KU.ubit_lbit(u3, l, hl)
  +e4 = KU.ubit_lbit(u4, l, hl)
  +ea = Equal.trans(Bool, KU.ubit(l, U32.or(b0, b1)),
          Bool.or(KU.ubit(l, b0), KU.ubit(l, b1)),
          Bool.or(Nat.is_eq(l, U32.to_nat(u0)), Nat.is_eq(l, U32.to_nat(u1))),
          KU.ubit_or(l, b0, b1),
          Equal.trans(Bool, Bool.or(KU.ubit(l, b0), KU.ubit(l, b1)),
            Bool.or(Nat.is_eq(l, U32.to_nat(u0)), KU.ubit(l, b1)),
            Bool.or(Nat.is_eq(l, U32.to_nat(u0)), Nat.is_eq(l, U32.to_nat(u1))),
            Equal.cong(Bool, Bool, x => Bool.or(x, KU.ubit(l, b1)),
              KU.ubit(l, b0), Nat.is_eq(l, U32.to_nat(u0)), e0),
            Equal.cong(Bool, Bool, x => Bool.or(Nat.is_eq(l, U32.to_nat(u0)), x),
              KU.ubit(l, b1), Nat.is_eq(l, U32.to_nat(u1)), e1)))
  +eb23 = Equal.trans(Bool, KU.ubit(l, U32.or(b2, b3)),
            Bool.or(KU.ubit(l, b2), KU.ubit(l, b3)),
            Bool.or(Nat.is_eq(l, U32.to_nat(u2)), Nat.is_eq(l, U32.to_nat(u3))),
            KU.ubit_or(l, b2, b3),
            Equal.trans(Bool, Bool.or(KU.ubit(l, b2), KU.ubit(l, b3)),
              Bool.or(Nat.is_eq(l, U32.to_nat(u2)), KU.ubit(l, b3)),
              Bool.or(Nat.is_eq(l, U32.to_nat(u2)), Nat.is_eq(l, U32.to_nat(u3))),
              Equal.cong(Bool, Bool, x => Bool.or(x, KU.ubit(l, b3)),
                KU.ubit(l, b2), Nat.is_eq(l, U32.to_nat(u2)), e2),
              Equal.cong(Bool, Bool, x => Bool.or(Nat.is_eq(l, U32.to_nat(u2)), x),
                KU.ubit(l, b3), Nat.is_eq(l, U32.to_nat(u3)), e3)))
  +eb = Equal.trans(Bool, KU.ubit(l, U32.or(U32.or(b2, b3), b4)),
          Bool.or(KU.ubit(l, U32.or(b2, b3)), KU.ubit(l, b4)),
          Bool.or(Bool.or(Nat.is_eq(l, U32.to_nat(u2)), Nat.is_eq(l, U32.to_nat(u3))),
                  Nat.is_eq(l, U32.to_nat(u4))),
          KU.ubit_or(l, U32.or(b2, b3), b4),
          Equal.trans(Bool, Bool.or(KU.ubit(l, U32.or(b2, b3)), KU.ubit(l, b4)),
            Bool.or(Bool.or(Nat.is_eq(l, U32.to_nat(u2)), Nat.is_eq(l, U32.to_nat(u3))),
                    KU.ubit(l, b4)),
            Bool.or(Bool.or(Nat.is_eq(l, U32.to_nat(u2)), Nat.is_eq(l, U32.to_nat(u3))),
                    Nat.is_eq(l, U32.to_nat(u4))),
            Equal.cong(Bool, Bool, x => Bool.or(x, KU.ubit(l, b4)),
              KU.ubit(l, U32.or(b2, b3)),
              Bool.or(Nat.is_eq(l, U32.to_nat(u2)), Nat.is_eq(l, U32.to_nat(u3))), eb23),
            Equal.cong(Bool, Bool,
              x => Bool.or(Bool.or(Nat.is_eq(l, U32.to_nat(u2)), Nat.is_eq(l, U32.to_nat(u3))), x),
              KU.ubit(l, b4), Nat.is_eq(l, U32.to_nat(u4)), e4)))
  +eall = Equal.trans(Bool, KU.ubit(l, T.lmask5(u0, u1, u2, u3, u4)),
            Bool.or(KU.ubit(l, U32.or(b0, b1)), KU.ubit(l, U32.or(U32.or(b2, b3), b4))),
            Bool.or(Bool.or(Nat.is_eq(l, U32.to_nat(u0)), Nat.is_eq(l, U32.to_nat(u1))),
                    Bool.or(Bool.or(Nat.is_eq(l, U32.to_nat(u2)), Nat.is_eq(l, U32.to_nat(u3))),
                            Nat.is_eq(l, U32.to_nat(u4)))),
            KU.ubit_or(l, U32.or(b0, b1), U32.or(U32.or(b2, b3), b4)),
            Equal.trans(Bool,
              Bool.or(KU.ubit(l, U32.or(b0, b1)), KU.ubit(l, U32.or(U32.or(b2, b3), b4))),
              Bool.or(Bool.or(Nat.is_eq(l, U32.to_nat(u0)), Nat.is_eq(l, U32.to_nat(u1))),
                      KU.ubit(l, U32.or(U32.or(b2, b3), b4))),
              Bool.or(Bool.or(Nat.is_eq(l, U32.to_nat(u0)), Nat.is_eq(l, U32.to_nat(u1))),
                      Bool.or(Bool.or(Nat.is_eq(l, U32.to_nat(u2)), Nat.is_eq(l, U32.to_nat(u3))),
                              Nat.is_eq(l, U32.to_nat(u4)))),
              Equal.cong(Bool, Bool, x => Bool.or(x, KU.ubit(l, U32.or(U32.or(b2, b3), b4))),
                KU.ubit(l, U32.or(b0, b1)),
                Bool.or(Nat.is_eq(l, U32.to_nat(u0)), Nat.is_eq(l, U32.to_nat(u1))), ea),
              Equal.cong(Bool, Bool,
                x => Bool.or(Bool.or(Nat.is_eq(l, U32.to_nat(u0)), Nat.is_eq(l, U32.to_nat(u1))), x),
                KU.ubit(l, U32.or(U32.or(b2, b3), b4)),
                Bool.or(Bool.or(Nat.is_eq(l, U32.to_nat(u2)), Nat.is_eq(l, U32.to_nat(u3))),
                        Nat.is_eq(l, U32.to_nat(u4))), eb)))
  Equal.trans(Bool, KU.ubit(l, T.lmask5(u0, u1, u2, u3, u4)),
    Bool.or(Bool.or(Nat.is_eq(l, U32.to_nat(u0)), Nat.is_eq(l, U32.to_nat(u1))),
            Bool.or(Bool.or(Nat.is_eq(l, U32.to_nat(u2)), Nat.is_eq(l, U32.to_nat(u3))),
                    Nat.is_eq(l, U32.to_nat(u4)))),
    Nat.is_le(1n, KU.cnt(l,
      U32.to_nat(u0) <> (U32.to_nat(u1) <> (U32.to_nat(u2) <>
        (U32.to_nat(u3) <> (U32.to_nat(u4) <> Nil{})))))),
    eall,
    KU.or5_ge1(Nat.is_eq(l, U32.to_nat(u0)), Nat.is_eq(l, U32.to_nat(u1)),
      Nat.is_eq(l, U32.to_nat(u2)), Nat.is_eq(l, U32.to_nat(u3)),
      Nat.is_eq(l, U32.to_nat(u4))))

def KU.ubit_or_pair(+l: Nat, +x1: U32, +x2: U32, +b1: Bool, +b2: Bool,
    +e1: {KU.ubit(l, x1) == b1 : Bool}, +e2: {KU.ubit(l, x2) == b2 : Bool}) ->
  {KU.ubit(l, U32.or(x1, x2)) == Bool.or(b1, b2) : Bool}:
  Equal.trans(Bool, KU.ubit(l, U32.or(x1, x2)),
    Bool.or(KU.ubit(l, x1), KU.ubit(l, x2)), Bool.or(b1, b2),
    KU.ubit_or(l, x1, x2),
    Equal.trans(Bool, Bool.or(KU.ubit(l, x1), KU.ubit(l, x2)),
      Bool.or(b1, KU.ubit(l, x2)), Bool.or(b1, b2),
      Equal.cong(Bool, Bool, z => Bool.or(z, KU.ubit(l, x2)), KU.ubit(l, x1), b1, e1),
      Equal.cong(Bool, Bool, z => Bool.or(b1, z), KU.ubit(l, x2), b2, e2)))

def KU.ubit_and_pair(+l: Nat, +x1: U32, +x2: U32, +b1: Bool, +b2: Bool,
    +e1: {KU.ubit(l, x1) == b1 : Bool}, +e2: {KU.ubit(l, x2) == b2 : Bool}) ->
  {KU.ubit(l, U32.and(x1, x2)) == Bool.and(b1, b2) : Bool}:
  Equal.trans(Bool, KU.ubit(l, U32.and(x1, x2)),
    Bool.and(KU.ubit(l, x1), KU.ubit(l, x2)), Bool.and(b1, b2),
    KU.ubit_and(l, x1, x2),
    Equal.trans(Bool, Bool.and(KU.ubit(l, x1), KU.ubit(l, x2)),
      Bool.and(b1, KU.ubit(l, x2)), Bool.and(b1, b2),
      Equal.cong(Bool, Bool, z => Bool.and(z, KU.ubit(l, x2)), KU.ubit(l, x1), b1, e1),
      Equal.cong(Bool, Bool, z => Bool.and(b1, z), KU.ubit(l, x2), b2, e2)))

def KU.ubit_ldup5(+u0: U32, +u1: U32, +u2: U32, +u3: U32, +u4: U32, +l: Nat,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, T.ldup5(u0, u1, u2, u3, u4))
   == Nat.is_le(2n, KU.cnt(l,
        U32.to_nat(u0) <> (U32.to_nat(u1) <> (U32.to_nat(u2) <>
          (U32.to_nat(u3) <> (U32.to_nat(u4) <> Nil{})))))) : Bool}:
  +b0 = T.lbit(u0)
  +b1 = T.lbit(u1)
  +b2 = T.lbit(u2)
  +b3 = T.lbit(u3)
  +b4 = T.lbit(u4)
  +q0 = Nat.is_eq(l, U32.to_nat(u0))
  +q1 = Nat.is_eq(l, U32.to_nat(u1))
  +q2 = Nat.is_eq(l, U32.to_nat(u2))
  +q3 = Nat.is_eq(l, U32.to_nat(u3))
  +q4 = Nat.is_eq(l, U32.to_nat(u4))
  +e0 = KU.ubit_lbit(u0, l, hl)
  +e1 = KU.ubit_lbit(u1, l, hl)
  +e2 = KU.ubit_lbit(u2, l, hl)
  +e3 = KU.ubit_lbit(u3, l, hl)
  +e4 = KU.ubit_lbit(u4, l, hl)
  +p01 = KU.ubit_and_pair(l, b0, b1, q0, q1, e0, e1)
  +p02 = KU.ubit_and_pair(l, b0, b2, q0, q2, e0, e2)
  +p03 = KU.ubit_and_pair(l, b0, b3, q0, q3, e0, e3)
  +p04 = KU.ubit_and_pair(l, b0, b4, q0, q4, e0, e4)
  +p12 = KU.ubit_and_pair(l, b1, b2, q1, q2, e1, e2)
  +p13 = KU.ubit_and_pair(l, b1, b3, q1, q3, e1, e3)
  +p14 = KU.ubit_and_pair(l, b1, b4, q1, q4, e1, e4)
  +p23 = KU.ubit_and_pair(l, b2, b3, q2, q3, e2, e3)
  +p24 = KU.ubit_and_pair(l, b2, b4, q2, q4, e2, e4)
  +p34 = KU.ubit_and_pair(l, b3, b4, q3, q4, e3, e4)
  +g1 = KU.ubit_or_pair(l, U32.and(b0, b1), U32.and(b0, b2),
          Bool.and(q0, q1), Bool.and(q0, q2), p01, p02)
  +g2 = KU.ubit_or_pair(l, U32.and(b0, b3), U32.and(b0, b4),
          Bool.and(q0, q3), Bool.and(q0, q4), p03, p04)
  +g12 = KU.ubit_or_pair(l, U32.or(U32.and(b0, b1), U32.and(b0, b2)),
           U32.or(U32.and(b0, b3), U32.and(b0, b4)),
           Bool.or(Bool.and(q0, q1), Bool.and(q0, q2)),
           Bool.or(Bool.and(q0, q3), Bool.and(q0, q4)), g1, g2)
  +g3 = KU.ubit_or_pair(l, U32.and(b1, b2), U32.and(b1, b3),
          Bool.and(q1, q2), Bool.and(q1, q3), p12, p13)
  +g4 = KU.ubit_or_pair(l, U32.and(b1, b4), U32.and(b2, b3),
          Bool.and(q1, q4), Bool.and(q2, q3), p14, p23)
  +g34 = KU.ubit_or_pair(l, U32.or(U32.and(b1, b2), U32.and(b1, b3)),
           U32.or(U32.and(b1, b4), U32.and(b2, b3)),
           Bool.or(Bool.and(q1, q2), Bool.and(q1, q3)),
           Bool.or(Bool.and(q1, q4), Bool.and(q2, q3)), g3, g4)
  +g5 = KU.ubit_or_pair(l, U32.and(b2, b4), U32.and(b3, b4),
          Bool.and(q2, q4), Bool.and(q3, q4), p24, p34)
  +g345 = KU.ubit_or_pair(l,
            U32.or(U32.or(U32.and(b1, b2), U32.and(b1, b3)),
                   U32.or(U32.and(b1, b4), U32.and(b2, b3))),
            U32.or(U32.and(b2, b4), U32.and(b3, b4)),
            Bool.or(Bool.or(Bool.and(q1, q2), Bool.and(q1, q3)),
                    Bool.or(Bool.and(q1, q4), Bool.and(q2, q3))),
            Bool.or(Bool.and(q2, q4), Bool.and(q3, q4)), g34, g5)
  +gall = KU.ubit_or_pair(l,
            U32.or(U32.or(U32.and(b0, b1), U32.and(b0, b2)),
                   U32.or(U32.and(b0, b3), U32.and(b0, b4))),
            U32.or(U32.or(U32.or(U32.and(b1, b2), U32.and(b1, b3)),
                          U32.or(U32.and(b1, b4), U32.and(b2, b3))),
                   U32.or(U32.and(b2, b4), U32.and(b3, b4))),
            Bool.or(Bool.or(Bool.and(q0, q1), Bool.and(q0, q2)),
                    Bool.or(Bool.and(q0, q3), Bool.and(q0, q4))),
            Bool.or(Bool.or(Bool.or(Bool.and(q1, q2), Bool.and(q1, q3)),
                            Bool.or(Bool.and(q1, q4), Bool.and(q2, q3))),
                    Bool.or(Bool.and(q2, q4), Bool.and(q3, q4))), g12, g345)
  Equal.trans(Bool, KU.ubit(l, T.ldup5(u0, u1, u2, u3, u4)),
    KU.dup5_bool(q0, q1, q2, q3, q4),
    Nat.is_le(2n, KU.cnt(l,
      U32.to_nat(u0) <> (U32.to_nat(u1) <> (U32.to_nat(u2) <>
        (U32.to_nat(u3) <> (U32.to_nat(u4) <> Nil{})))))),
    gall, KU.dup5_ge2(q0, q1, q2, q3, q4))

# --- 2-bit word lemma for `K.brmask` ---

def KU.word_and_self(+n: Nat, +w: Word(n)) ->
  {Word.and(n, w, w) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x},
                Word.and(p, t, t), t, KU.word_and_self(p, t))
            case False{}:
              Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x},
                Word.and(p, t, t), t, KU.word_and_self(p, t))

# `Word.sub(1+p, WCon{False, t}, pow2_word(0, 1+p))` borrows into `t`:
# `Word.adc(1+p, WCon{False, t}, WCon{True, zero(p)}, True, True)
#   = WCon{True, Word.adc(p, t, zero(p), True, False)}`
# Wait: `Word.adc(p, t, zero(p), True, False)` is `t - 1` (`Word.sub(p, t, pow2_word(0, p))`)!
def KU.sub1_eq_borrow(+n: Nat, +w: Word(n)) ->
  {Word.adc(n, w, Word.zero(n), True{}, False{})
   == Word.adc(n, w, Arr.Arr.pow2_word(0n, n), True{}, True{}) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          match b:
            case True{}:
              {==}
            case False{}:
              {==}

def KU.word_tail(+m: Nat, w: Word(1n+m)) -> Word(m):
  match w:
    case WCon{_, r}:
      r

def KU.u32_word(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

def KU.two_bits_tail_zero(+m: Nat, +t: Word(m), +p: Nat, +q: Nat,
    +hne: {Nat.is_eq(p, q) == False{} : Bool},
    +hp: {KU.wbit(1n+m, p, WCon{True{}, t}) == True{} : Bool},
    +hq: {KU.wbit(1n+m, q, WCon{True{}, t}) == True{} : Bool},
    +et0: {t == Word.zero(m) : Word(m)}) -> Empty:
  match p q:
    case 0n 0n:
      Logic.Proof.true_ne_false(hne)
    case 0n 1n+qp:
      Logic.Proof.false_ne_true(
        Equal.trans(Bool, False{}, KU.wbit(m, qp, Word.zero(m)), True{},
          Equal.sym(Bool, KU.wbit(m, qp, Word.zero(m)), False{},
            KU.wbit_zero(m, qp)),
          Equal.trans(Bool, KU.wbit(m, qp, Word.zero(m)), KU.wbit(m, qp, t), True{},
            Equal.cong(Word(m), Bool, x => KU.wbit(m, qp, x),
              Word.zero(m), t, Equal.sym(Word(m), t, Word.zero(m), et0)), hq)))
    case 1n+pp _:
      Logic.Proof.false_ne_true(
        Equal.trans(Bool, False{}, KU.wbit(m, pp, Word.zero(m)), True{},
          Equal.sym(Bool, KU.wbit(m, pp, Word.zero(m)), False{},
            KU.wbit_zero(m, pp)),
          Equal.trans(Bool, KU.wbit(m, pp, Word.zero(m)), KU.wbit(m, pp, t), True{},
            Equal.cong(Word(m), Bool, x => KU.wbit(m, pp, x),
              Word.zero(m), t, Equal.sym(Word(m), t, Word.zero(m), et0)), hp)))

# If `w` has two distinct bits `p != q` set (`True`), then `w & (w - 1) != 0`.
def KU.two_bits_sub1_ne_zero(+n: Nat, +w: Word(n), +p: Nat, +q: Nat,
    +hne: {Nat.is_eq(p, q) == False{} : Bool},
    +hp: {KU.wbit(n, p, w) == True{} : Bool},
    +hq: {KU.wbit(n, q, w) == True{} : Bool},
    +hz: {Word.and(n, w, Word.sub(n, w, Arr.Arr.pow2_word(0n, n)))
          == Word.zero(n) : Word(n)}) -> Empty:
  match n:
    case 0n:
      Logic.Proof.false_ne_true(hp)
    case 1n+m:
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              +esub : {Word.adc(m, t, Word.zero(m), True{}, True{}) == t : Word(m)} =
                FA.FA.adc_zero(m, t)
              +et0 : {t == Word.zero(m) : Word(m)} =
                Equal.trans(Word(m), t, Word.and(m, t, t), Word.zero(m),
                  Equal.sym(Word(m), Word.and(m, t, t), t, KU.word_and_self(m, t)),
                  Equal.trans(Word(m), Word.and(m, t, t),
                    Word.and(m, t, Word.adc(m, t, Word.zero(m), True{}, True{})),
                    Word.zero(m),
                    Equal.cong(Word(m), Word(m), x => Word.and(m, t, x),
                      t, Word.adc(m, t, Word.zero(m), True{}, True{}),
                      Equal.sym(Word(m), Word.adc(m, t, Word.zero(m), True{}, True{}),
                        t, esub)),
                    Equal.cong(Word(1n+m), Word(m), x => KU.word_tail(m, x),
                      Word.and(1n+m, WCon{True{}, t},
                        Word.sub(1n+m, WCon{True{}, t}, Arr.Arr.pow2_word(0n, 1n+m))),
                      Word.zero(1n+m), hz)))
              KU.two_bits_tail_zero(m, t, p, q, hne, hp, hq, et0)
            case False{}:
              match p q:
                case 0n _:
                  Logic.Proof.false_ne_true(hp)
                case 1n+_ 0n:
                  Logic.Proof.false_ne_true(hq)
                case 1n+pp 1n+qp:
                  +htail : {Word.and(m, t, Word.adc(m, t, Word.zero(m), True{}, False{}))
                            == Word.zero(m) : Word(m)} =
                    Equal.cong(Word(1n+m), Word(m), x => KU.word_tail(m, x),
                      Word.and(1n+m, WCon{False{}, t},
                        Word.sub(1n+m, WCon{False{}, t}, Arr.Arr.pow2_word(0n, 1n+m))),
                      Word.zero(1n+m), hz)
                  +htz : {Word.and(m, t, Word.sub(m, t, Arr.Arr.pow2_word(0n, m)))
                          == Word.zero(m) : Word(m)} =
                    Equal.trans(Word(m),
                      Word.and(m, t, Word.sub(m, t, Arr.Arr.pow2_word(0n, m))),
                      Word.and(m, t, Word.adc(m, t, Word.zero(m), True{}, False{})),
                      Word.zero(m),
                      Equal.cong(Word(m), Word(m), x => Word.and(m, t, x),
                        Word.sub(m, t, Arr.Arr.pow2_word(0n, m)),
                        Word.adc(m, t, Word.zero(m), True{}, False{}),
                        Equal.sym(Word(m),
                          Word.adc(m, t, Word.zero(m), True{}, False{}),
                          Word.sub(m, t, Arr.Arr.pow2_word(0n, m)),
                          KU.sub1_eq_borrow(m, t))),
                      htail)
                  KU.two_bits_sub1_ne_zero(m, t, pp, qp, hne, hp, hq, htz)

def KU.two_bits_u32_absurd(+a: U32, +l: Nat, +l2: Nat,
    +hne: {Nat.is_eq(l, l2) == False{} : Bool},
    +h1: {KU.ubit(l, a) == True{} : Bool},
    +h2: {KU.ubit(l2, a) == True{} : Bool},
    +hz: {U32.and(a, U32.sub(a, 1)) == 0 : U32}) -> Empty:
  match a:
    case U32{wa}:
      KU.two_bits_sub1_ne_zero(32n, wa, l, l2, hne, h1, h2,
        Equal.cong(U32, Word(32n), KU.u32_word,
          U32.and(U32{wa}, U32.sub(U32{wa}, 1)), 0, hz))

def KU.ubit_brmask_go(+a: U32, +l: Nat, +l2: Nat, b: Bool,
    +eb: {b == U32.is_eq(U32.and(a, U32.sub(a, 1)), 0) : Bool},
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool},
    +hne: {Nat.is_eq(l, l2) == False{} : Bool},
    +h2: {KU.ubit(l2, a) == True{} : Bool}) ->
  {KU.ubit(l, A.sel(FA.FA.b01(b), U32.xor(a, K.maxu()), K.maxu())) == True{} : Bool}:
  match b:
    case False{}:
      +esf : {A.sel(0, U32.xor(a, K.maxu()), K.maxu()) == K.maxu() : U32} =
        FA.FA.sel_false(U32.xor(a, K.maxu()), K.maxu())
      Equal.trans(Bool, KU.ubit(l, A.sel(0, U32.xor(a, K.maxu()), K.maxu())),
        KU.ubit(l, K.maxu()), True{},
        Equal.cong(U32, Bool, u => KU.ubit(l, u),
          A.sel(0, U32.xor(a, K.maxu()), K.maxu()), K.maxu(), esf),
        KU.ubit_maxu(l, hl))
    case True{}:
      +hz : {U32.and(a, U32.sub(a, 1)) == 0 : U32} =
        Arr.Arr.u32_is_eq_true(U32.and(a, U32.sub(a, 1)), 0,
          Equal.sym(Bool, True{}, U32.is_eq(U32.and(a, U32.sub(a, 1)), 0), eb))
      +hf : {KU.ubit(l, a) == False{} : Bool} =
        FbProof.BoolProof.false_of_not_true(KU.ubit(l, a),
          h1 => KU.two_bits_u32_absurd(a, l, l2, hne, h1, h2, hz))
      +est : {A.sel(1, U32.xor(a, K.maxu()), K.maxu())
              == U32.xor(a, K.maxu()) : U32} =
        FA.FA.sel_true(U32.xor(a, K.maxu()), K.maxu())
      +econg : {KU.ubit(l, A.sel(1, U32.xor(a, K.maxu()), K.maxu()))
                == KU.ubit(l, U32.xor(a, K.maxu())) : Bool} =
        Equal.cong(U32, Bool, u => KU.ubit(l, u),
          A.sel(1, U32.xor(a, K.maxu()), K.maxu()), U32.xor(a, K.maxu()), est)
      Equal.trans(Bool,
        KU.ubit(l, A.sel(1, U32.xor(a, K.maxu()), K.maxu())),
        Bool.not(KU.ubit(l, a)), True{},
        Equal.trans(Bool,
          KU.ubit(l, A.sel(1, U32.xor(a, K.maxu()), K.maxu())),
          KU.ubit(l, U32.xor(a, K.maxu())), Bool.not(KU.ubit(l, a)),
          econg, KU.ubit_not(l, a, hl)),
        Equal.cong(Bool, Bool, x => Bool.not(x), KU.ubit(l, a), False{}, hf))

# If `a` has some bit `l2 != l` set (`True`), then bit `l` of `K.brmask(a)` is `True`!
def KU.ubit_brmask_of_other(+a: U32, +l: Nat, +l2: Nat,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool},
    +hne: {Nat.is_eq(l, l2) == False{} : Bool},
    +h2: {KU.ubit(l2, a) == True{} : Bool}) ->
  {KU.ubit(l, K.brmask(a)) == True{} : Bool}:
  +eeq : {A.eq01(U32.and(a, U32.sub(a, 1)), 0)
          == FA.FA.b01(U32.is_eq(U32.and(a, U32.sub(a, 1)), 0)) : U32} =
    FA.FA.eq01_eq(U32.and(a, U32.sub(a, 1)), 0)
  Equal.trans(Bool, KU.ubit(l, K.brmask(a)),
    KU.ubit(l, A.sel(FA.FA.b01(U32.is_eq(U32.and(a, U32.sub(a, 1)), 0)),
                     U32.xor(a, K.maxu()), K.maxu())),
    True{},
    Equal.cong(U32, Bool,
      f => KU.ubit(l, A.sel(f, U32.xor(a, K.maxu()), K.maxu())),
      A.eq01(U32.and(a, U32.sub(a, 1)), 0),
      FA.FA.b01(U32.is_eq(U32.and(a, U32.sub(a, 1)), 0)), eeq),
    KU.ubit_brmask_go(a, l, l2, U32.is_eq(U32.and(a, U32.sub(a, 1)), 0),
      {==}, hl, hne, h2))

# ---------------------------------------------------------------------------
# Section 3b: profile masks as Data functions of S, and per-letter bits
# ---------------------------------------------------------------------------

def KU.nbit(+l: Nat) -> U32:
  U32.shln(1, l)

def KU.ubit_nbit(+l: Nat, +h: Nat,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, KU.nbit(h)) == Nat.is_eq(l, h) : Bool}:
  KU.ubit_shln1(h, l, hl)

def KU.le1_succ(+c: Nat) ->
  {Nat.is_le(1n, Nat.add(1n, c)) == True{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+p:
      {==}

def KU.le1_add_b2n(q: Bool, +c: Nat) ->
  {Nat.is_le(1n, Nat.add(KU.b2n(q), c))
   == Bool.or(q, Nat.is_le(1n, c)) : Bool}:
  match q:
    case True{}:
      Equal.trans(Bool, Nat.is_le(1n, Nat.add(1n, c)), True{},
        Bool.or(True{}, Nat.is_le(1n, c)),
        KU.le1_succ(c),
        Equal.sym(Bool, Bool.or(True{}, Nat.is_le(1n, c)), True{}, {==}))
    case False{}:
      {==}

def KU.or_comm(a: Bool, b: Bool) ->
  {Bool.or(a, b) == Bool.or(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# Letters of a word, as a bit mask.
def KU.mask_of(+s: +List<Nat>) -> U32:
  match s:
    case Nil{}:
      0
    case Con{+h, +t}:
      U32.or(KU.mask_of(t), KU.nbit(h))

def KU.ubit_mask_of(+s: +List<Nat>, +l: Nat,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, KU.mask_of(s)) == Nat.is_le(1n, KU.cnt(l, s)) : Bool}:
  match s:
    case Nil{}:
      Equal.trans(Bool, KU.ubit(l, 0), False{}, Nat.is_le(1n, 0n),
        KU.ubit_zero(l), {==})
    case Con{+h, +t}:
      +ih = KU.ubit_mask_of(t, l, hl)
      +enb = KU.ubit_nbit(l, h, hl)
      +eor = KU.ubit_or(l, KU.mask_of(t), KU.nbit(h))
      +ec : {Bool.or(KU.ubit(l, KU.mask_of(t)), KU.ubit(l, KU.nbit(h)))
             == Bool.or(Nat.is_le(1n, KU.cnt(l, t)), Nat.is_eq(l, h)) : Bool} =
        Equal.trans(Bool,
          Bool.or(KU.ubit(l, KU.mask_of(t)), KU.ubit(l, KU.nbit(h))),
          Bool.or(Nat.is_le(1n, KU.cnt(l, t)), KU.ubit(l, KU.nbit(h))),
          Bool.or(Nat.is_le(1n, KU.cnt(l, t)), Nat.is_eq(l, h)),
          Equal.cong(Bool, Bool, z => Bool.or(z, KU.ubit(l, KU.nbit(h))),
            KU.ubit(l, KU.mask_of(t)), Nat.is_le(1n, KU.cnt(l, t)), ih),
          Equal.cong(Bool, Bool, z => Bool.or(Nat.is_le(1n, KU.cnt(l, t)), z),
            KU.ubit(l, KU.nbit(h)), Nat.is_eq(l, h), enb))
      +esw : {Bool.or(Nat.is_le(1n, KU.cnt(l, t)), Nat.is_eq(l, h))
              == Bool.or(Nat.is_eq(l, h), Nat.is_le(1n, KU.cnt(l, t))) : Bool} =
        KU.or_comm(Nat.is_le(1n, KU.cnt(l, t)), Nat.is_eq(l, h))
      +eb : {Bool.or(Nat.is_eq(l, h), Nat.is_le(1n, KU.cnt(l, t)))
             == Nat.is_le(1n, KU.cnt(l, h <> t)) : Bool} =
        Equal.sym(Bool, Nat.is_le(1n, KU.cnt(l, h <> t)),
          Bool.or(Nat.is_eq(l, h), Nat.is_le(1n, KU.cnt(l, t))),
          KU.le1_add_b2n(Nat.is_eq(l, h), KU.cnt(l, t)))
      Equal.trans(Bool, KU.ubit(l, KU.mask_of(h <> t)),
        Bool.or(Nat.is_le(1n, KU.cnt(l, t)), Nat.is_eq(l, h)),
        Nat.is_le(1n, KU.cnt(l, h <> t)),
        Equal.trans(Bool, KU.ubit(l, KU.mask_of(h <> t)),
          Bool.or(KU.ubit(l, KU.mask_of(t)), KU.ubit(l, KU.nbit(h))),
          Bool.or(Nat.is_le(1n, KU.cnt(l, t)), Nat.is_eq(l, h)),
          eor, ec),
        Equal.trans(Bool,
          Bool.or(Nat.is_le(1n, KU.cnt(l, t)), Nat.is_eq(l, h)),
          Bool.or(Nat.is_eq(l, h), Nat.is_le(1n, KU.cnt(l, t))),
          Nat.is_le(1n, KU.cnt(l, h <> t)), esw, eb))

# Per-position letter union, letter-elsewhere union, duplicate-elsewhere union.
def KU.prof_a(+i: Nat, +S: +List<+List<Nat>>) -> U32:
  match S:
    case Nil{}:
      0
    case Con{+s, +t}:
      U32.or(KU.prof_a(i, t), KU.nbit(KU.nth(i, s)))

def KU.ubit_prof_a(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, KU.prof_a(i, S)) == KU.has_at(i, l, S) : Bool}:
  match S:
    case Nil{}:
      Equal.trans(Bool, KU.ubit(l, 0), False{}, KU.has_at(i, l, Nil{}),
        KU.ubit_zero(l), {==})
    case Con{+s, +t}:
      +ih = KU.ubit_prof_a(i, l, t, hl)
      +enb = KU.ubit_nbit(l, KU.nth(i, s), hl)
      +eor = KU.ubit_or(l, KU.prof_a(i, t), KU.nbit(KU.nth(i, s)))
      +ec : {Bool.or(KU.ubit(l, KU.prof_a(i, t)),
                     KU.ubit(l, KU.nbit(KU.nth(i, s))))
             == Bool.or(KU.has_at(i, l, t), Nat.is_eq(l, KU.nth(i, s))) : Bool} =
        Equal.trans(Bool,
          Bool.or(KU.ubit(l, KU.prof_a(i, t)),
                  KU.ubit(l, KU.nbit(KU.nth(i, s)))),
          Bool.or(KU.has_at(i, l, t),
                  KU.ubit(l, KU.nbit(KU.nth(i, s)))),
          Bool.or(KU.has_at(i, l, t), Nat.is_eq(l, KU.nth(i, s))),
          Equal.cong(Bool, Bool,
            z => Bool.or(z, KU.ubit(l, KU.nbit(KU.nth(i, s)))),
            KU.ubit(l, KU.prof_a(i, t)), KU.has_at(i, l, t), ih),
          Equal.cong(Bool, Bool, z => Bool.or(KU.has_at(i, l, t), z),
            KU.ubit(l, KU.nbit(KU.nth(i, s))), Nat.is_eq(l, KU.nth(i, s)), enb))
      +esw : {Bool.or(KU.has_at(i, l, t), Nat.is_eq(l, KU.nth(i, s)))
              == Bool.or(Nat.is_eq(l, KU.nth(i, s)), KU.has_at(i, l, t)) : Bool} =
        KU.or_comm(KU.has_at(i, l, t), Nat.is_eq(l, KU.nth(i, s)))
      +esym : {Nat.is_eq(l, KU.nth(i, s)) == Nat.is_eq(KU.nth(i, s), l) : Bool} =
        KU.nat_eq_sym(l, KU.nth(i, s))
      +et : {Bool.or(Nat.is_eq(l, KU.nth(i, s)), KU.has_at(i, l, t))
             == KU.has_at(i, l, s <> t) : Bool} =
        Equal.cong(Bool, Bool, z => Bool.or(z, KU.has_at(i, l, t)),
          Nat.is_eq(l, KU.nth(i, s)), Nat.is_eq(KU.nth(i, s), l), esym)
      Equal.trans(Bool, KU.ubit(l, KU.prof_a(i, s <> t)),
        Bool.or(KU.has_at(i, l, t), Nat.is_eq(l, KU.nth(i, s))),
        KU.has_at(i, l, s <> t),
        Equal.trans(Bool, KU.ubit(l, KU.prof_a(i, s <> t)),
          Bool.or(KU.ubit(l, KU.prof_a(i, t)),
                  KU.ubit(l, KU.nbit(KU.nth(i, s)))),
          Bool.or(KU.has_at(i, l, t), Nat.is_eq(l, KU.nth(i, s))),
          eor, ec),
        Equal.trans(Bool,
          Bool.or(KU.has_at(i, l, t), Nat.is_eq(l, KU.nth(i, s))),
          Bool.or(Nat.is_eq(l, KU.nth(i, s)), KU.has_at(i, l, t)),
          KU.has_at(i, l, s <> t), esw, et))

def KU.and_true_r(a: Bool) -> {Bool.and(a, True{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def KU.or_false_eq(a: Bool) -> {Bool.or(a, False{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def KU.not_not(b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def KU.not_or_and(a: Bool, b: Bool) ->
  {Bool.not(Bool.or(a, b)) == Bool.and(Bool.not(b), Bool.not(a)) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def KU.not_and_or(a: Bool, b: Bool) ->
  {Bool.not(Bool.and(a, b)) == Bool.or(Bool.not(b), Bool.not(a)) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def KU.not_eq_zero(+c: Nat) ->
  {Bool.not(Nat.is_eq(c, 0n)) == Nat.is_le(1n, c) : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+p:
      match p:
        case 0n:
          {==}
        case 1n+q:
          {==}

def KU.or_le2_le1(+n: Nat) ->
  {Bool.or(Nat.is_le(2n, n), Nat.is_le(1n, n))
   == Nat.is_le(2n, Nat.add(1n, n)) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+0n:
      {==}
    case 1n+(1n+p):
      match p:
        case 0n:
          {==}
        case 1n+q:
          {==}

# Whether letter `h` occurs again in `t`; the letter's duplicate bit.
def KU.dup_cond(+h: Nat, +c: Bool) -> U32:
  Feedback.Bool.case(U32, c, KU.nbit(h), 0)

def KU.dup_letter(+h: Nat, +t: +List<Nat>) -> U32:
  KU.dup_cond(h, Nat.is_le(1n, KU.cnt(h, t)))

def KU.ubit_dup_cond(+h: Nat, +c: Bool, +l: Nat,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, KU.dup_cond(h, c))
   == Bool.and(c, Nat.is_eq(l, h)) : Bool}:
  match c:
    case True{}:
      Equal.trans(Bool, KU.ubit(l, KU.nbit(h)), Nat.is_eq(l, h),
        Bool.and(True{}, Nat.is_eq(l, h)), KU.ubit_nbit(l, h, hl), {==})
    case False{}:
      Equal.trans(Bool, KU.ubit(l, 0), False{},
        Bool.and(False{}, Nat.is_eq(l, h)), KU.ubit_zero(l), {==})

def KU.ubit_dup_letter(+h: Nat, +t: +List<Nat>, +l: Nat,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, KU.dup_letter(h, t))
   == Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h)) : Bool}:
  KU.ubit_dup_cond(h, Nat.is_le(1n, KU.cnt(h, t)), l, hl)

# Letters that occur at least twice in a word.
def KU.dup_of(+s: +List<Nat>) -> U32:
  match s:
    case Nil{}:
      0
    case Con{+h, +t}:
      U32.or(KU.dup_of(t), KU.dup_letter(h, t))

def KU.dup_cons_bit(+h: Nat, +t: +List<Nat>, +l: Nat, +q: Bool,
    +eq: {q == Nat.is_eq(l, h) : Bool}) ->
  {Bool.or(Nat.is_le(2n, KU.cnt(l, t)),
           Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h)))
   == Nat.is_le(2n, KU.cnt(l, h <> t)) : Bool}:
  match q:
    case True{}:
      +elh : {Nat.is_eq(l, h) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_eq(l, h), eq)
      +hen : {l == h : Nat} = NatProof.NatPrf.is_eq_true(l, h, elh)
      +ecnt : {KU.cnt(l, t) == KU.cnt(h, t) : Nat} =
        Equal.cong(Nat, Nat, z => KU.cnt(z, t), l, h, hen)
      +elhs : {Bool.or(Nat.is_le(2n, KU.cnt(l, t)),
                       Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h)))
               == Bool.or(Nat.is_le(2n, KU.cnt(h, t)),
                          Nat.is_le(1n, KU.cnt(h, t))) : Bool} =
        Equal.trans(Bool,
          Bool.or(Nat.is_le(2n, KU.cnt(l, t)),
                  Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h))),
          Bool.or(Nat.is_le(2n, KU.cnt(h, t)),
                  Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h))),
          Bool.or(Nat.is_le(2n, KU.cnt(h, t)),
                  Nat.is_le(1n, KU.cnt(h, t))),
          Equal.cong(Bool, Bool, z => Bool.or(z,
              Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h))),
            Nat.is_le(2n, KU.cnt(l, t)), Nat.is_le(2n, KU.cnt(h, t)),
            Equal.cong(Nat, Bool, z => Nat.is_le(2n, z),
              KU.cnt(l, t), KU.cnt(h, t), ecnt)),
          Equal.cong(Bool, Bool, z => Bool.or(Nat.is_le(2n, KU.cnt(h, t)), z),
            Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h)),
            Nat.is_le(1n, KU.cnt(h, t)),
            Equal.trans(Bool,
              Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h)),
              Bool.and(Nat.is_le(1n, KU.cnt(h, t)), True{}),
              Nat.is_le(1n, KU.cnt(h, t)),
              Equal.cong(Bool, Bool,
                z => Bool.and(Nat.is_le(1n, KU.cnt(h, t)), z),
                Nat.is_eq(l, h), True{}, elh),
              KU.and_true_r(Nat.is_le(1n, KU.cnt(h, t))))))
      +erhs : {Nat.is_le(2n, KU.cnt(l, h <> t))
               == Nat.is_le(2n, Nat.add(1n, KU.cnt(h, t))) : Bool} =
        Equal.trans(Bool, Nat.is_le(2n, KU.cnt(l, h <> t)),
          Nat.is_le(2n, Nat.add(KU.b2n(Nat.is_eq(l, h)), KU.cnt(l, t))),
          Nat.is_le(2n, Nat.add(1n, KU.cnt(h, t))),
          {==},
          Equal.trans(Bool,
            Nat.is_le(2n, Nat.add(KU.b2n(Nat.is_eq(l, h)), KU.cnt(l, t))),
            Nat.is_le(2n, Nat.add(1n, KU.cnt(l, t))),
            Nat.is_le(2n, Nat.add(1n, KU.cnt(h, t))),
            Equal.cong(Nat, Bool, z => Nat.is_le(2n, Nat.add(z, KU.cnt(l, t))),
              KU.b2n(Nat.is_eq(l, h)), 1n,
              Equal.trans(Nat, KU.b2n(Nat.is_eq(l, h)), KU.b2n(True{}), 1n,
                Equal.cong(Bool, Nat, KU.b2n, Nat.is_eq(l, h), True{}, elh),
                {==})),
            Equal.cong(Nat, Bool, z => Nat.is_le(2n, Nat.add(1n, z)),
              KU.cnt(l, t), KU.cnt(h, t), ecnt)))
      Equal.trans(Bool,
        Bool.or(Nat.is_le(2n, KU.cnt(l, t)),
                Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h))),
        Bool.or(Nat.is_le(2n, KU.cnt(h, t)), Nat.is_le(1n, KU.cnt(h, t))),
        Nat.is_le(2n, KU.cnt(l, h <> t)),
        elhs,
        Equal.trans(Bool,
          Bool.or(Nat.is_le(2n, KU.cnt(h, t)), Nat.is_le(1n, KU.cnt(h, t))),
          Nat.is_le(2n, Nat.add(1n, KU.cnt(h, t))),
          Nat.is_le(2n, KU.cnt(l, h <> t)),
          KU.or_le2_le1(KU.cnt(h, t)), Equal.sym(Bool,
            Nat.is_le(2n, KU.cnt(l, h <> t)),
            Nat.is_le(2n, Nat.add(1n, KU.cnt(h, t))), erhs)))
    case False{}:
      +ef : {Nat.is_eq(l, h) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_eq(l, h), eq)
      +elhs : {Bool.or(Nat.is_le(2n, KU.cnt(l, t)),
                       Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h)))
               == Nat.is_le(2n, KU.cnt(l, t)) : Bool} =
        Equal.trans(Bool,
          Bool.or(Nat.is_le(2n, KU.cnt(l, t)),
                  Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h))),
          Bool.or(Nat.is_le(2n, KU.cnt(l, t)), False{}),
          Nat.is_le(2n, KU.cnt(l, t)),
          Equal.cong(Bool, Bool, z => Bool.or(Nat.is_le(2n, KU.cnt(l, t)), z),
            Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h)), False{},
            Equal.trans(Bool,
              Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h)),
              Bool.and(Nat.is_le(1n, KU.cnt(h, t)), False{}), False{},
              Equal.cong(Bool, Bool,
                z => Bool.and(Nat.is_le(1n, KU.cnt(h, t)), z),
                Nat.is_eq(l, h), False{}, ef),
              KU.and_false_r(Nat.is_le(1n, KU.cnt(h, t))))),
          KU.or_false_eq(Nat.is_le(2n, KU.cnt(l, t))))
      +erhs : {Nat.is_le(2n, KU.cnt(l, h <> t))
               == Nat.is_le(2n, KU.cnt(l, t)) : Bool} =
        Equal.trans(Bool, Nat.is_le(2n, KU.cnt(l, h <> t)),
          Nat.is_le(2n, Nat.add(KU.b2n(Nat.is_eq(l, h)), KU.cnt(l, t))),
          Nat.is_le(2n, KU.cnt(l, t)),
          {==},
          Equal.trans(Bool,
            Nat.is_le(2n, Nat.add(KU.b2n(Nat.is_eq(l, h)), KU.cnt(l, t))),
            Nat.is_le(2n, Nat.add(0n, KU.cnt(l, t))),
            Nat.is_le(2n, KU.cnt(l, t)),
            Equal.cong(Nat, Bool, z => Nat.is_le(2n, Nat.add(z, KU.cnt(l, t))),
              KU.b2n(Nat.is_eq(l, h)), 0n,
              Equal.trans(Nat, KU.b2n(Nat.is_eq(l, h)), KU.b2n(False{}), 0n,
                Equal.cong(Bool, Nat, KU.b2n, Nat.is_eq(l, h), False{}, ef),
                {==})),
            {==}))
      Equal.trans(Bool,
        Bool.or(Nat.is_le(2n, KU.cnt(l, t)),
                Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h))),
        Nat.is_le(2n, KU.cnt(l, t)),
        Nat.is_le(2n, KU.cnt(l, h <> t)),
        elhs, Equal.sym(Bool, Nat.is_le(2n, KU.cnt(l, h <> t)),
          Nat.is_le(2n, KU.cnt(l, t)), erhs))

def KU.ubit_dup_of(+s: +List<Nat>, +l: Nat,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, KU.dup_of(s)) == Nat.is_le(2n, KU.cnt(l, s)) : Bool}:
  match s:
    case Nil{}:
      Equal.trans(Bool, KU.ubit(l, 0), False{}, Nat.is_le(2n, 0n),
        KU.ubit_zero(l), {==})
    case Con{+h, +t}:
      +ih = KU.ubit_dup_of(t, l, hl)
      +ub = KU.ubit_dup_letter(h, t, l, hl)
      +eor = KU.ubit_or(l, KU.dup_of(t), KU.dup_letter(h, t))
      +ec : {Bool.or(KU.ubit(l, KU.dup_of(t)), KU.ubit(l, KU.dup_letter(h, t)))
             == Bool.or(Nat.is_le(2n, KU.cnt(l, t)),
                        Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h))
                        ) : Bool} =
        Equal.trans(Bool,
          Bool.or(KU.ubit(l, KU.dup_of(t)), KU.ubit(l, KU.dup_letter(h, t))),
          Bool.or(Nat.is_le(2n, KU.cnt(l, t)), KU.ubit(l, KU.dup_letter(h, t))),
          Bool.or(Nat.is_le(2n, KU.cnt(l, t)),
                  Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h))),
          Equal.cong(Bool, Bool, z => Bool.or(z, KU.ubit(l, KU.dup_letter(h, t))),
            KU.ubit(l, KU.dup_of(t)), Nat.is_le(2n, KU.cnt(l, t)), ih),
          Equal.cong(Bool, Bool, z => Bool.or(Nat.is_le(2n, KU.cnt(l, t)), z),
            KU.ubit(l, KU.dup_letter(h, t)),
            Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h)), ub))
      Equal.trans(Bool, KU.ubit(l, KU.dup_of(h <> t)),
        Bool.or(Nat.is_le(2n, KU.cnt(l, t)),
                Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h))),
        Nat.is_le(2n, KU.cnt(l, h <> t)),
        Equal.trans(Bool, KU.ubit(l, KU.dup_of(h <> t)),
          Bool.or(KU.ubit(l, KU.dup_of(t)), KU.ubit(l, KU.dup_letter(h, t))),
          Bool.or(Nat.is_le(2n, KU.cnt(l, t)),
                  Bool.and(Nat.is_le(1n, KU.cnt(h, t)), Nat.is_eq(l, h))),
          eor, ec),
        KU.dup_cons_bit(h, t, l, Nat.is_eq(l, h), {==}))

def KU.ubit_and_notbit(+l: Nat, +x: U32, +y: U32,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, U32.and(x, U32.xor(y, K.maxu())))
   == Bool.and(KU.ubit(l, x), Bool.not(KU.ubit(l, y))) : Bool}:
  Equal.trans(Bool, KU.ubit(l, U32.and(x, U32.xor(y, K.maxu()))),
    Bool.and(KU.ubit(l, x), KU.ubit(l, U32.xor(y, K.maxu()))),
    Bool.and(KU.ubit(l, x), Bool.not(KU.ubit(l, y))),
    KU.ubit_and(l, x, U32.xor(y, K.maxu())),
    Equal.cong(Bool, Bool, z => Bool.and(KU.ubit(l, x), z),
      KU.ubit(l, U32.xor(y, K.maxu())), Bool.not(KU.ubit(l, y)),
      KU.ubit_not(l, y, hl)))

# Letters occurring in some candidate but not at position i of that candidate.
def KU.prof_e(+i: Nat, +S: +List<+List<Nat>>) -> U32:
  match S:
    case Nil{}:
      0
    case Con{+s, +t}:
      U32.or(KU.prof_e(i, t),
        U32.and(KU.mask_of(s), U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))

def KU.ubit_prof_e(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, KU.prof_e(i, S)) == KU.has_else(i, l, S) : Bool}:
  match S:
    case Nil{}:
      Equal.trans(Bool, KU.ubit(l, 0), False{}, KU.has_else(i, l, Nil{}),
        KU.ubit_zero(l), {==})
    case Con{+s, +t}:
      +ih = KU.ubit_prof_e(i, l, t, hl)
      +um = KU.ubit_mask_of(s, l, hl)
      +ub = KU.ubit_and_notbit(l, KU.mask_of(s), KU.nbit(KU.nth(i, s)), hl)
      +enb = KU.ubit_nbit(l, KU.nth(i, s), hl)
      +eterm : {KU.ubit(l, U32.and(KU.mask_of(s),
                    U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))
                == Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                            Bool.not(Nat.is_eq(l, KU.nth(i, s)))) : Bool} =
        Equal.trans(Bool,
          KU.ubit(l, U32.and(KU.mask_of(s),
            U32.xor(KU.nbit(KU.nth(i, s)), K.maxu()))),
          Bool.and(KU.ubit(l, KU.mask_of(s)),
                   Bool.not(KU.ubit(l, KU.nbit(KU.nth(i, s))))),
          Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                   Bool.not(Nat.is_eq(l, KU.nth(i, s)))),
          ub,
          Equal.trans(Bool,
            Bool.and(KU.ubit(l, KU.mask_of(s)),
                     Bool.not(KU.ubit(l, KU.nbit(KU.nth(i, s))))),
            Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                     Bool.not(KU.ubit(l, KU.nbit(KU.nth(i, s))))),
            Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                     Bool.not(Nat.is_eq(l, KU.nth(i, s)))),
            Equal.cong(Bool, Bool,
              z => Bool.and(z, Bool.not(KU.ubit(l, KU.nbit(KU.nth(i, s))))),
              KU.ubit(l, KU.mask_of(s)), Nat.is_le(1n, KU.cnt(l, s)), um),
            Equal.cong(Bool, Bool,
              z => Bool.and(Nat.is_le(1n, KU.cnt(l, s)), Bool.not(z)),
              KU.ubit(l, KU.nbit(KU.nth(i, s))), Nat.is_eq(l, KU.nth(i, s)),
              enb)))
      +esym : {Bool.not(Nat.is_eq(l, KU.nth(i, s)))
               == Bool.not(Nat.is_eq(KU.nth(i, s), l)) : Bool} =
        Equal.cong(Bool, Bool, Bool.not, Nat.is_eq(l, KU.nth(i, s)),
          Nat.is_eq(KU.nth(i, s), l), KU.nat_eq_sym(l, KU.nth(i, s)))
      +etarg : {Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                         Bool.not(Nat.is_eq(l, KU.nth(i, s))))
                == Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                            Bool.not(Nat.is_eq(KU.nth(i, s), l))) : Bool} =
        Equal.cong(Bool, Bool,
          z => Bool.and(Nat.is_le(1n, KU.cnt(l, s)), z),
          Bool.not(Nat.is_eq(l, KU.nth(i, s))),
          Bool.not(Nat.is_eq(KU.nth(i, s), l)), esym)
      +eor = KU.ubit_or(l, KU.prof_e(i, t),
        U32.and(KU.mask_of(s), U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))
      +ec : {Bool.or(KU.ubit(l, KU.prof_e(i, t)),
                     KU.ubit(l, U32.and(KU.mask_of(s),
                       U32.xor(KU.nbit(KU.nth(i, s)), K.maxu()))))
             == Bool.or(KU.has_else(i, l, t),
                  Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                           Bool.not(Nat.is_eq(KU.nth(i, s), l)))) : Bool} =
        Equal.trans(Bool,
          Bool.or(KU.ubit(l, KU.prof_e(i, t)),
                  KU.ubit(l, U32.and(KU.mask_of(s),
                    U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))),
          Bool.or(KU.has_else(i, l, t),
                  KU.ubit(l, U32.and(KU.mask_of(s),
                    U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))),
          Bool.or(KU.has_else(i, l, t),
                  Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                           Bool.not(Nat.is_eq(KU.nth(i, s), l)))),
          Equal.cong(Bool, Bool, z => Bool.or(z,
              KU.ubit(l, U32.and(KU.mask_of(s),
                U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))),
            KU.ubit(l, KU.prof_e(i, t)), KU.has_else(i, l, t), ih),
          Equal.cong(Bool, Bool, z => Bool.or(KU.has_else(i, l, t), z),
            KU.ubit(l, U32.and(KU.mask_of(s),
              U32.xor(KU.nbit(KU.nth(i, s)), K.maxu()))),
            Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                     Bool.not(Nat.is_eq(KU.nth(i, s), l))),
            Equal.trans(Bool,
              KU.ubit(l, U32.and(KU.mask_of(s),
                U32.xor(KU.nbit(KU.nth(i, s)), K.maxu()))),
              Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                       Bool.not(Nat.is_eq(l, KU.nth(i, s)))),
              Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                       Bool.not(Nat.is_eq(KU.nth(i, s), l))),
              eterm, etarg)))
      +esw : {Bool.or(KU.has_else(i, l, t),
                      Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                               Bool.not(Nat.is_eq(KU.nth(i, s), l))))
              == KU.has_else(i, l, s <> t) : Bool} =
        Equal.trans(Bool,
          Bool.or(KU.has_else(i, l, t),
                  Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                           Bool.not(Nat.is_eq(KU.nth(i, s), l)))),
          Bool.or(Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                           Bool.not(Nat.is_eq(KU.nth(i, s), l))),
                  KU.has_else(i, l, t)),
          KU.has_else(i, l, s <> t),
          KU.or_comm(KU.has_else(i, l, t),
            Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                     Bool.not(Nat.is_eq(KU.nth(i, s), l)))),
          {==})
      Equal.trans(Bool, KU.ubit(l, KU.prof_e(i, s <> t)),
        Bool.or(KU.has_else(i, l, t),
                Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                         Bool.not(Nat.is_eq(KU.nth(i, s), l)))),
        KU.has_else(i, l, s <> t),
        Equal.trans(Bool, KU.ubit(l, KU.prof_e(i, s <> t)),
          Bool.or(KU.ubit(l, KU.prof_e(i, t)),
                  KU.ubit(l, U32.and(KU.mask_of(s),
                    U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))),
          Bool.or(KU.has_else(i, l, t),
                  Bool.and(Nat.is_le(1n, KU.cnt(l, s)),
                           Bool.not(Nat.is_eq(KU.nth(i, s), l)))),
          eor, ec),
        esw)

# Letters duplicated in a candidate and not at position i of that candidate.
def KU.prof_d(+i: Nat, +S: +List<+List<Nat>>) -> U32:
  match S:
    case Nil{}:
      0
    case Con{+s, +t}:
      U32.or(KU.prof_d(i, t),
        U32.and(KU.dup_of(s), U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))

def KU.ubit_prof_d(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, KU.prof_d(i, S)) == KU.has_dup_else(i, l, S) : Bool}:
  match S:
    case Nil{}:
      Equal.trans(Bool, KU.ubit(l, 0), False{}, KU.has_dup_else(i, l, Nil{}),
        KU.ubit_zero(l), {==})
    case Con{+s, +t}:
      +ih = KU.ubit_prof_d(i, l, t, hl)
      +ud = KU.ubit_dup_of(s, l, hl)
      +ub = KU.ubit_and_notbit(l, KU.dup_of(s), KU.nbit(KU.nth(i, s)), hl)
      +enb = KU.ubit_nbit(l, KU.nth(i, s), hl)
      +eterm : {KU.ubit(l, U32.and(KU.dup_of(s),
                    U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))
                == Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                            Bool.not(Nat.is_eq(l, KU.nth(i, s)))) : Bool} =
        Equal.trans(Bool,
          KU.ubit(l, U32.and(KU.dup_of(s),
            U32.xor(KU.nbit(KU.nth(i, s)), K.maxu()))),
          Bool.and(KU.ubit(l, KU.dup_of(s)),
                   Bool.not(KU.ubit(l, KU.nbit(KU.nth(i, s))))),
          Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                   Bool.not(Nat.is_eq(l, KU.nth(i, s)))),
          ub,
          Equal.trans(Bool,
            Bool.and(KU.ubit(l, KU.dup_of(s)),
                     Bool.not(KU.ubit(l, KU.nbit(KU.nth(i, s))))),
            Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                     Bool.not(KU.ubit(l, KU.nbit(KU.nth(i, s))))),
            Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                     Bool.not(Nat.is_eq(l, KU.nth(i, s)))),
            Equal.cong(Bool, Bool,
              z => Bool.and(z, Bool.not(KU.ubit(l, KU.nbit(KU.nth(i, s))))),
              KU.ubit(l, KU.dup_of(s)), Nat.is_le(2n, KU.cnt(l, s)), ud),
            Equal.cong(Bool, Bool,
              z => Bool.and(Nat.is_le(2n, KU.cnt(l, s)), Bool.not(z)),
              KU.ubit(l, KU.nbit(KU.nth(i, s))), Nat.is_eq(l, KU.nth(i, s)),
              enb)))
      +esym : {Bool.not(Nat.is_eq(l, KU.nth(i, s)))
               == Bool.not(Nat.is_eq(KU.nth(i, s), l)) : Bool} =
        Equal.cong(Bool, Bool, Bool.not, Nat.is_eq(l, KU.nth(i, s)),
          Nat.is_eq(KU.nth(i, s), l), KU.nat_eq_sym(l, KU.nth(i, s)))
      +etarg : {Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                         Bool.not(Nat.is_eq(l, KU.nth(i, s))))
                == Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                            Bool.not(Nat.is_eq(KU.nth(i, s), l))) : Bool} =
        Equal.cong(Bool, Bool,
          z => Bool.and(Nat.is_le(2n, KU.cnt(l, s)), z),
          Bool.not(Nat.is_eq(l, KU.nth(i, s))),
          Bool.not(Nat.is_eq(KU.nth(i, s), l)), esym)
      +eor = KU.ubit_or(l, KU.prof_d(i, t),
        U32.and(KU.dup_of(s), U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))
      +ec : {Bool.or(KU.ubit(l, KU.prof_d(i, t)),
                     KU.ubit(l, U32.and(KU.dup_of(s),
                       U32.xor(KU.nbit(KU.nth(i, s)), K.maxu()))))
             == Bool.or(KU.has_dup_else(i, l, t),
                  Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                           Bool.not(Nat.is_eq(KU.nth(i, s), l)))) : Bool} =
        Equal.trans(Bool,
          Bool.or(KU.ubit(l, KU.prof_d(i, t)),
                  KU.ubit(l, U32.and(KU.dup_of(s),
                    U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))),
          Bool.or(KU.has_dup_else(i, l, t),
                  KU.ubit(l, U32.and(KU.dup_of(s),
                    U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))),
          Bool.or(KU.has_dup_else(i, l, t),
                  Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                           Bool.not(Nat.is_eq(KU.nth(i, s), l)))),
          Equal.cong(Bool, Bool, z => Bool.or(z,
              KU.ubit(l, U32.and(KU.dup_of(s),
                U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))),
            KU.ubit(l, KU.prof_d(i, t)), KU.has_dup_else(i, l, t), ih),
          Equal.cong(Bool, Bool, z => Bool.or(KU.has_dup_else(i, l, t), z),
            KU.ubit(l, U32.and(KU.dup_of(s),
              U32.xor(KU.nbit(KU.nth(i, s)), K.maxu()))),
            Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                     Bool.not(Nat.is_eq(KU.nth(i, s), l))),
            Equal.trans(Bool,
              KU.ubit(l, U32.and(KU.dup_of(s),
                U32.xor(KU.nbit(KU.nth(i, s)), K.maxu()))),
              Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                       Bool.not(Nat.is_eq(l, KU.nth(i, s)))),
              Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                       Bool.not(Nat.is_eq(KU.nth(i, s), l))),
              eterm, etarg)))
      +esw : {Bool.or(KU.has_dup_else(i, l, t),
                      Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                               Bool.not(Nat.is_eq(KU.nth(i, s), l))))
              == KU.has_dup_else(i, l, s <> t) : Bool} =
        Equal.trans(Bool,
          Bool.or(KU.has_dup_else(i, l, t),
                  Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                           Bool.not(Nat.is_eq(KU.nth(i, s), l)))),
          Bool.or(Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                           Bool.not(Nat.is_eq(KU.nth(i, s), l))),
                  KU.has_dup_else(i, l, t)),
          KU.has_dup_else(i, l, s <> t),
          KU.or_comm(KU.has_dup_else(i, l, t),
            Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                     Bool.not(Nat.is_eq(KU.nth(i, s), l)))),
          {==})
      Equal.trans(Bool, KU.ubit(l, KU.prof_d(i, s <> t)),
        Bool.or(KU.has_dup_else(i, l, t),
                Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                         Bool.not(Nat.is_eq(KU.nth(i, s), l)))),
        KU.has_dup_else(i, l, s <> t),
        Equal.trans(Bool, KU.ubit(l, KU.prof_d(i, s <> t)),
          Bool.or(KU.ubit(l, KU.prof_d(i, t)),
                  KU.ubit(l, U32.and(KU.dup_of(s),
                    U32.xor(KU.nbit(KU.nth(i, s)), K.maxu())))),
          Bool.or(KU.has_dup_else(i, l, t),
                  Bool.and(Nat.is_le(2n, KU.cnt(l, s)),
                           Bool.not(Nat.is_eq(KU.nth(i, s), l)))),
          eor, ec),
        esw)

# Intersection of the candidate letter masks (all ones on the empty list).
def KU.prof_ci(+S: +List<+List<Nat>>) -> U32:
  match S:
    case Nil{}:
      K.maxu()
    case Con{+s, +t}:
      U32.and(KU.prof_ci(t), KU.mask_of(s))

# Complement of the intersection: letters absent from some candidate.
def KU.prof_bu(+S: +List<+List<Nat>>) -> U32:
  U32.xor(KU.prof_ci(S), K.maxu())

def KU.ubit_prof_ci(+l: Nat, +S: +List<+List<Nat>>,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, KU.prof_ci(S)) == Bool.not(KU.has_absent(l, S)) : Bool}:
  match S:
    case Nil{}:
      Equal.trans(Bool, KU.ubit(l, K.maxu()), True{},
        Bool.not(KU.has_absent(l, Nil{})), KU.ubit_maxu(l, hl), {==})
    case Con{+s, +t}:
      +ih = KU.ubit_prof_ci(l, t, hl)
      +um = KU.ubit_mask_of(s, l, hl)
      +ua = KU.ubit_and(l, KU.prof_ci(t), KU.mask_of(s))
      +ec : {Bool.and(KU.ubit(l, KU.prof_ci(t)), KU.ubit(l, KU.mask_of(s)))
             == Bool.and(Bool.not(KU.has_absent(l, t)),
                         Nat.is_le(1n, KU.cnt(l, s))) : Bool} =
        Equal.trans(Bool,
          Bool.and(KU.ubit(l, KU.prof_ci(t)), KU.ubit(l, KU.mask_of(s))),
          Bool.and(Bool.not(KU.has_absent(l, t)), KU.ubit(l, KU.mask_of(s))),
          Bool.and(Bool.not(KU.has_absent(l, t)),
                    Nat.is_le(1n, KU.cnt(l, s))),
          Equal.cong(Bool, Bool, z => Bool.and(z, KU.ubit(l, KU.mask_of(s))),
            KU.ubit(l, KU.prof_ci(t)), Bool.not(KU.has_absent(l, t)), ih),
          Equal.cong(Bool, Bool, z => Bool.and(Bool.not(KU.has_absent(l, t)), z),
            KU.ubit(l, KU.mask_of(s)), Nat.is_le(1n, KU.cnt(l, s)), um))
      +ena : {Bool.not(Nat.is_eq(KU.cnt(l, s), 0n))
              == Nat.is_le(1n, KU.cnt(l, s)) : Bool} =
        KU.not_eq_zero(KU.cnt(l, s))
      +et : {Bool.and(Bool.not(KU.has_absent(l, t)),
                      Nat.is_le(1n, KU.cnt(l, s)))
             == Bool.not(KU.has_absent(l, s <> t)) : Bool} =
        Equal.trans(Bool,
          Bool.and(Bool.not(KU.has_absent(l, t)),
                   Nat.is_le(1n, KU.cnt(l, s))),
          Bool.and(Bool.not(KU.has_absent(l, t)),
                   Bool.not(Nat.is_eq(KU.cnt(l, s), 0n))),
          Bool.not(KU.has_absent(l, s <> t)),
          Equal.cong(Bool, Bool,
            z => Bool.and(Bool.not(KU.has_absent(l, t)), z),
            Nat.is_le(1n, KU.cnt(l, s)),
            Bool.not(Nat.is_eq(KU.cnt(l, s), 0n)), Equal.sym(Bool,
              Bool.not(Nat.is_eq(KU.cnt(l, s), 0n)),
              Nat.is_le(1n, KU.cnt(l, s)), ena)),
          Equal.sym(Bool, Bool.not(KU.has_absent(l, s <> t)),
            Bool.and(Bool.not(KU.has_absent(l, t)),
                     Bool.not(Nat.is_eq(KU.cnt(l, s), 0n))),
            KU.not_or_and(Nat.is_eq(KU.cnt(l, s), 0n), KU.has_absent(l, t))))
      Equal.trans(Bool, KU.ubit(l, KU.prof_ci(s <> t)),
        Bool.and(Bool.not(KU.has_absent(l, t)),
                 Nat.is_le(1n, KU.cnt(l, s))),
        Bool.not(KU.has_absent(l, s <> t)),
        Equal.trans(Bool, KU.ubit(l, KU.prof_ci(s <> t)),
          Bool.and(KU.ubit(l, KU.prof_ci(t)), KU.ubit(l, KU.mask_of(s))),
          Bool.and(Bool.not(KU.has_absent(l, t)),
                   Nat.is_le(1n, KU.cnt(l, s))),
          ua, ec),
        et)

def KU.ubit_prof_bu(+l: Nat, +S: +List<+List<Nat>>,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, KU.prof_bu(S)) == KU.has_absent(l, S) : Bool}:
  Equal.trans(Bool, KU.ubit(l, U32.xor(KU.prof_ci(S), K.maxu())),
    Bool.not(KU.ubit(l, KU.prof_ci(S))), KU.has_absent(l, S),
    KU.ubit_not(l, KU.prof_ci(S), hl),
    Equal.trans(Bool, Bool.not(KU.ubit(l, KU.prof_ci(S))),
      Bool.not(Bool.not(KU.has_absent(l, S))), KU.has_absent(l, S),
      Equal.cong(Bool, Bool, Bool.not, KU.ubit(l, KU.prof_ci(S)),
        Bool.not(KU.has_absent(l, S)), KU.ubit_prof_ci(l, S, hl)),
      KU.not_not(KU.has_absent(l, S))))

# Union of the candidate duplicate masks.
def KU.prof_cd(+S: +List<+List<Nat>>) -> U32:
  match S:
    case Nil{}:
      0
    case Con{+s, +t}:
      U32.or(KU.prof_cd(t), KU.dup_of(s))

def KU.ubit_prof_cd(+l: Nat, +S: +List<+List<Nat>>,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool}) ->
  {KU.ubit(l, KU.prof_cd(S)) == KU.has_dup(l, S) : Bool}:
  match S:
    case Nil{}:
      Equal.trans(Bool, KU.ubit(l, 0), False{}, KU.has_dup(l, Nil{}),
        KU.ubit_zero(l), {==})
    case Con{+s, +t}:
      +ih = KU.ubit_prof_cd(l, t, hl)
      +ud = KU.ubit_dup_of(s, l, hl)
      +eor = KU.ubit_or(l, KU.prof_cd(t), KU.dup_of(s))
      +ec : {Bool.or(KU.ubit(l, KU.prof_cd(t)), KU.ubit(l, KU.dup_of(s)))
             == Bool.or(KU.has_dup(l, t), Nat.is_le(2n, KU.cnt(l, s))) : Bool} =
        Equal.trans(Bool,
          Bool.or(KU.ubit(l, KU.prof_cd(t)), KU.ubit(l, KU.dup_of(s))),
          Bool.or(KU.has_dup(l, t), KU.ubit(l, KU.dup_of(s))),
          Bool.or(KU.has_dup(l, t), Nat.is_le(2n, KU.cnt(l, s))),
          Equal.cong(Bool, Bool, z => Bool.or(z, KU.ubit(l, KU.dup_of(s))),
            KU.ubit(l, KU.prof_cd(t)), KU.has_dup(l, t), ih),
          Equal.cong(Bool, Bool, z => Bool.or(KU.has_dup(l, t), z),
            KU.ubit(l, KU.dup_of(s)), Nat.is_le(2n, KU.cnt(l, s)), ud))
      +esw : {Bool.or(KU.has_dup(l, t), Nat.is_le(2n, KU.cnt(l, s)))
              == KU.has_dup(l, s <> t) : Bool} =
        KU.or_comm(KU.has_dup(l, t), Nat.is_le(2n, KU.cnt(l, s)))
      Equal.trans(Bool, KU.ubit(l, KU.prof_cd(s <> t)),
        Bool.or(KU.has_dup(l, t), Nat.is_le(2n, KU.cnt(l, s))),
        KU.has_dup(l, s <> t),
        Equal.trans(Bool, KU.ubit(l, KU.prof_cd(s <> t)),
          Bool.or(KU.ubit(l, KU.prof_cd(t)), KU.ubit(l, KU.dup_of(s))),
          Bool.or(KU.has_dup(l, t), Nat.is_le(2n, KU.cnt(l, s))),
          eor, ec),
        esw)

# ---------------------------------------------------------------------------
# Section 3c: the code factor `fct` dominates every per-letter color count
# ---------------------------------------------------------------------------

def KU.eq3m(+a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32) -> U32:
  +br = K.brmask(a)
  +b1 = U32.and(br, U32.or(bu, cd))
  +ae = U32.and(a, e)
  +aed = U32.and(a, du)
  U32.or(U32.or(U32.and(ae, bu), U32.and(ae, b1)), U32.and(aed, br))

def KU.ge2m(+a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32) -> U32:
  +br = K.brmask(a)
  +b1 = U32.and(br, U32.or(bu, cd))
  +ae = U32.and(a, e)
  +aoe = U32.or(a, e)
  +aed = U32.and(a, du)
  +aoed = U32.or(a, du)
  U32.or(U32.or(U32.or(ae, U32.and(aoe, bu)),
                U32.or(ae, U32.and(aoe, b1))),
        U32.or(aed, U32.and(aoed, br)))

def KU.b1m(+a: U32, +bu: U32, +cd: U32) -> U32:
  U32.and(K.brmask(a), U32.or(bu, cd))

def KU.fctm(+a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32) -> U32:
  A.sel(A.nz(KU.eq3m(a, e, du, bu, cd)), 3,
    A.sel(A.nz(KU.ge2m(a, e, du, bu, cd)), 2, 1))

def KU.fctm_eq_fct(+a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32) ->
  {KU.fctm(a, e, du, bu, cd) == K.fct(a, e, du, bu, cd) : U32}:
  {==}

def KU.fctm_rewrite(+a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32) ->
  {KU.fctm(a, e, du, bu, cd)
   == FA.FA.pick(Bool.not(U32.is_eq(KU.eq3m(a, e, du, bu, cd), 0)), 3,
        FA.FA.pick(Bool.not(U32.is_eq(KU.ge2m(a, e, du, bu, cd), 0)), 2, 1))
       : U32}:
  +q3 = Bool.not(U32.is_eq(KU.eq3m(a, e, du, bu, cd), 0))
  +q2 = Bool.not(U32.is_eq(KU.ge2m(a, e, du, bu, cd), 0))
  +i0 = A.sel(A.nz(KU.ge2m(a, e, du, bu, cd)), 2, 1)
  +e3 = FA.FA.nz_eq(KU.eq3m(a, e, du, bu, cd))
  +e2 = FA.FA.nz_eq(KU.ge2m(a, e, du, bu, cd))
  +o1 : {KU.fctm(a, e, du, bu, cd)
         == A.sel(FA.FA.b01(q3), 3, i0) : U32} =
    Equal.cong(U32, U32,
      f => A.sel(f, 3, i0),
      A.nz(KU.eq3m(a, e, du, bu, cd)), FA.FA.b01(q3), e3)
  +o2 : {A.sel(FA.FA.b01(q3), 3, i0)
         == A.sel(FA.FA.b01(q3), 3, FA.FA.pick(q2, 2, 1)) : U32} =
    Equal.cong(U32, U32, z => A.sel(FA.FA.b01(q3), 3, z),
      i0, FA.FA.pick(q2, 2, 1),
      Equal.trans(U32, i0, A.sel(FA.FA.b01(q2), 2, 1),
        FA.FA.pick(q2, 2, 1),
        Equal.cong(U32, U32, f => A.sel(f, 2, 1),
          A.nz(KU.ge2m(a, e, du, bu, cd)), FA.FA.b01(q2), e2),
        FA.FA.sel_b01(q2, 2, 1)))
  +o3 : {A.sel(FA.FA.b01(q3), 3, FA.FA.pick(q2, 2, 1))
         == FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1)) : U32} =
    FA.FA.sel_b01(q3, 3, FA.FA.pick(q2, 2, 1))
  Equal.trans(U32, KU.fctm(a, e, du, bu, cd),
    A.sel(FA.FA.b01(q3), 3, i0),
    FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1)),
    o1, Equal.trans(U32, A.sel(FA.FA.b01(q3), 3, i0),
      A.sel(FA.FA.b01(q3), 3, FA.FA.pick(q2, 2, 1)),
      FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1)), o2, o3))

def KU.pick321_ge1(q3: Bool, q2: Bool) ->
  {Nat.is_le(1n, U32.to_nat(FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1))))
   == True{} : Bool}:
  match q3 q2:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def KU.pick32_ge2(q3: Bool) ->
  {Nat.is_le(2n, U32.to_nat(FA.FA.pick(q3, 3, 2))) == True{} : Bool}:
  match q3:
    case True{}:
      {==}
    case False{}:
      {==}

def KU.fctm_ge1(+a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32) ->
  {Nat.is_le(1n, U32.to_nat(KU.fctm(a, e, du, bu, cd))) == True{} : Bool}:
  +q3 = Bool.not(U32.is_eq(KU.eq3m(a, e, du, bu, cd), 0))
  +q2 = Bool.not(U32.is_eq(KU.ge2m(a, e, du, bu, cd), 0))
  +ef = KU.fctm_rewrite(a, e, du, bu, cd)
  +etn : {U32.to_nat(KU.fctm(a, e, du, bu, cd))
          == U32.to_nat(FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1))) : Nat} =
    Equal.cong(U32, Nat, U32.to_nat, KU.fctm(a, e, du, bu, cd),
      FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1)), ef)
  +es : {Nat.is_le(1n, U32.to_nat(KU.fctm(a, e, du, bu, cd)))
         == Nat.is_le(1n, U32.to_nat(FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1))))
         : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_le(1n, z),
      U32.to_nat(KU.fctm(a, e, du, bu, cd)),
      U32.to_nat(FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1))), etn)
  +eb = KU.pick321_ge1(q3, q2)
  Equal.trans(Bool, Nat.is_le(1n, U32.to_nat(KU.fctm(a, e, du, bu, cd))),
    Nat.is_le(1n, U32.to_nat(FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1)))),
    True{}, es, eb)

def KU.fctm_ge2_of_bit(+a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32,
    +l: Nat, +hb: {KU.ubit(l, KU.ge2m(a, e, du, bu, cd)) == True{} : Bool}) ->
  {Nat.is_le(2n, U32.to_nat(KU.fctm(a, e, du, bu, cd))) == True{} : Bool}:
  +q3 = Bool.not(U32.is_eq(KU.eq3m(a, e, du, bu, cd), 0))
  +q2 = Bool.not(U32.is_eq(KU.ge2m(a, e, du, bu, cd), 0))
  +hne : {U32.is_eq(KU.ge2m(a, e, du, bu, cd), 0) == False{} : Bool} =
    KU.u32_ne_zero_of_ubit(l, KU.ge2m(a, e, du, bu, cd), hb)
  +hq2 : {q2 == True{} : Bool} =
    Equal.cong(Bool, Bool, Bool.not,
        U32.is_eq(KU.ge2m(a, e, du, bu, cd), 0), False{}, hne)
  +ef = KU.fctm_rewrite(a, e, du, bu, cd)
  +e1 : {FA.FA.pick(q2, 2, 1) == 2 : U32} =
    Equal.cong(Bool, U32, z => FA.FA.pick(z, 2, 1), q2, True{}, hq2)
  +etn : {U32.to_nat(KU.fctm(a, e, du, bu, cd))
          == U32.to_nat(FA.FA.pick(q3, 3, 2)) : Nat} =
    Equal.trans(Nat, U32.to_nat(KU.fctm(a, e, du, bu, cd)),
      U32.to_nat(FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1))),
      U32.to_nat(FA.FA.pick(q3, 3, 2)),
      Equal.cong(U32, Nat, U32.to_nat, KU.fctm(a, e, du, bu, cd),
        FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1)), ef),
      Equal.cong(U32, Nat, U32.to_nat,
        FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1)), FA.FA.pick(q3, 3, 2),
        Equal.cong(U32, U32, z => FA.FA.pick(q3, 3, z),
          FA.FA.pick(q2, 2, 1), 2, e1)))
  +es : {Nat.is_le(2n, U32.to_nat(KU.fctm(a, e, du, bu, cd)))
         == Nat.is_le(2n, U32.to_nat(FA.FA.pick(q3, 3, 2))) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_le(2n, z),
      U32.to_nat(KU.fctm(a, e, du, bu, cd)),
      U32.to_nat(FA.FA.pick(q3, 3, 2)), etn)
  +eb = KU.pick32_ge2(q3)
  Equal.trans(Bool, Nat.is_le(2n, U32.to_nat(KU.fctm(a, e, du, bu, cd))),
    Nat.is_le(2n, U32.to_nat(FA.FA.pick(q3, 3, 2))), True{}, es, eb)

def KU.fctm_eq3_of_bit(+a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32,
    +l: Nat, +hb: {KU.ubit(l, KU.eq3m(a, e, du, bu, cd)) == True{} : Bool}) ->
  {U32.to_nat(KU.fctm(a, e, du, bu, cd)) == 3n : Nat}:
  +q3 = Bool.not(U32.is_eq(KU.eq3m(a, e, du, bu, cd), 0))
  +q2 = Bool.not(U32.is_eq(KU.ge2m(a, e, du, bu, cd), 0))
  +i0 = FA.FA.pick(q2, 2, 1)
  +hne : {U32.is_eq(KU.eq3m(a, e, du, bu, cd), 0) == False{} : Bool} =
    KU.u32_ne_zero_of_ubit(l, KU.eq3m(a, e, du, bu, cd), hb)
  +hq3 : {q3 == True{} : Bool} =
    Equal.cong(Bool, Bool, Bool.not,
        U32.is_eq(KU.eq3m(a, e, du, bu, cd), 0), False{}, hne)
  +ef = KU.fctm_rewrite(a, e, du, bu, cd)
  +e1 : {U32.to_nat(KU.fctm(a, e, du, bu, cd))
         == U32.to_nat(FA.FA.pick(q3, 3, i0)) : Nat} =
    Equal.cong(U32, Nat, U32.to_nat, KU.fctm(a, e, du, bu, cd),
      FA.FA.pick(q3, 3, i0), ef)
  +e2 : {FA.FA.pick(q3, 3, i0) == 3 : U32} =
    Equal.trans(U32, FA.FA.pick(q3, 3, i0), FA.FA.pick(True{}, 3, i0), 3,
      Equal.cong(Bool, U32, z => FA.FA.pick(z, 3, i0), q3, True{}, hq3),
      {==})
  Equal.trans(Nat, U32.to_nat(KU.fctm(a, e, du, bu, cd)),
    U32.to_nat(FA.FA.pick(q3, 3, i0)), 3n, e1,
    Equal.trans(Nat, U32.to_nat(FA.FA.pick(q3, 3, i0)), U32.to_nat(3), 3n,
      Equal.cong(U32, Nat, U32.to_nat, FA.FA.pick(q3, 3, i0), 3, e2), {==}))

def KU.ubit_and_t(+l: Nat, +x: U32, +y: U32,
    +hx: {KU.ubit(l, x) == True{} : Bool},
    +hy: {KU.ubit(l, y) == True{} : Bool}) ->
  {KU.ubit(l, U32.and(x, y)) == True{} : Bool}:
  Equal.trans(Bool, KU.ubit(l, U32.and(x, y)),
    Bool.and(KU.ubit(l, x), KU.ubit(l, y)), True{},
    KU.ubit_and(l, x, y),
    Equal.trans(Bool, Bool.and(KU.ubit(l, x), KU.ubit(l, y)),
      Bool.and(True{}, True{}), True{},
      Equal.trans(Bool, Bool.and(KU.ubit(l, x), KU.ubit(l, y)),
        Bool.and(True{}, KU.ubit(l, y)), Bool.and(True{}, True{}),
        Equal.cong(Bool, Bool, z => Bool.and(z, KU.ubit(l, y)),
          KU.ubit(l, x), True{}, hx),
        Equal.cong(Bool, Bool, z => Bool.and(True{}, z),
          KU.ubit(l, y), True{}, hy)),
      {==}))

def KU.ubit_or_t(+l: Nat, +x: U32, +y: U32,
    +hx: {KU.ubit(l, x) == True{} : Bool},
    +hy: {KU.ubit(l, y) == True{} : Bool}) ->
  {KU.ubit(l, U32.or(x, y)) == True{} : Bool}:
  Equal.trans(Bool, KU.ubit(l, U32.or(x, y)),
    Bool.or(KU.ubit(l, x), KU.ubit(l, y)), True{},
    KU.ubit_or(l, x, y),
    Equal.trans(Bool, Bool.or(KU.ubit(l, x), KU.ubit(l, y)),
      Bool.or(True{}, True{}), True{},
      Equal.trans(Bool, Bool.or(KU.ubit(l, x), KU.ubit(l, y)),
        Bool.or(True{}, KU.ubit(l, y)), Bool.or(True{}, True{}),
        Equal.cong(Bool, Bool, z => Bool.or(z, KU.ubit(l, y)),
          KU.ubit(l, x), True{}, hx),
        Equal.cong(Bool, Bool, z => Bool.or(True{}, z),
          KU.ubit(l, y), True{}, hy)),
      {==}))

def KU.ubit_or_true_l(+l: Nat, +x: U32, +y: U32,
    +hx: {KU.ubit(l, x) == True{} : Bool}) ->
  {KU.ubit(l, U32.or(x, y)) == True{} : Bool}:
  Equal.trans(Bool, KU.ubit(l, U32.or(x, y)),
    Bool.or(KU.ubit(l, x), KU.ubit(l, y)), True{},
    KU.ubit_or(l, x, y), KU.or_l(KU.ubit(l, x), KU.ubit(l, y), hx))

def KU.ubit_or_true_r(+l: Nat, +x: U32, +y: U32,
    +hy: {KU.ubit(l, y) == True{} : Bool}) ->
  {KU.ubit(l, U32.or(x, y)) == True{} : Bool}:
  Equal.trans(Bool, KU.ubit(l, U32.or(x, y)),
    Bool.or(KU.ubit(l, x), KU.ubit(l, y)), True{},
    KU.ubit_or(l, x, y), KU.or_r(KU.ubit(l, x), KU.ubit(l, y), hy))

# Injections of one true disjunct into `eq3m` and `ge2m`.
def KU.eq3_A(+l: Nat, +a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32,
    +h: {KU.ubit(l, U32.and(U32.and(a, e), bu)) == True{} : Bool}) ->
  {KU.ubit(l, KU.eq3m(a, e, du, bu, cd)) == True{} : Bool}:
  +ab = U32.and(U32.and(a, e), bu)
  +bb = U32.and(U32.and(a, e), KU.b1m(a, bu, cd))
  +h1 = KU.ubit_or_true_l(l, ab, bb, h)
  KU.ubit_or_true_l(l, U32.or(ab, bb), U32.and(U32.and(a, du), K.brmask(a)), h1)

def KU.eq3_B(+l: Nat, +a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32,
    +h: {KU.ubit(l, U32.and(U32.and(a, e), KU.b1m(a, bu, cd)))
         == True{} : Bool}) ->
  {KU.ubit(l, KU.eq3m(a, e, du, bu, cd)) == True{} : Bool}:
  +ab = U32.and(U32.and(a, e), bu)
  +bb = U32.and(U32.and(a, e), KU.b1m(a, bu, cd))
  +h1 = KU.ubit_or_true_r(l, ab, bb, h)
  KU.ubit_or_true_l(l, U32.or(ab, bb), U32.and(U32.and(a, du), K.brmask(a)), h1)

def KU.eq3_C(+l: Nat, +a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32,
    +h: {KU.ubit(l, U32.and(U32.and(a, du), K.brmask(a))) == True{} : Bool}) ->
  {KU.ubit(l, KU.eq3m(a, e, du, bu, cd)) == True{} : Bool}:
  +ab = U32.and(U32.and(a, e), bu)
  +bb = U32.and(U32.and(a, e), KU.b1m(a, bu, cd))
  KU.ubit_or_true_r(l, U32.or(ab, bb),
    U32.and(U32.and(a, du), K.brmask(a)), h)

def KU.ge2_A(+l: Nat, +a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32,
    +h: {KU.ubit(l, U32.and(a, e)) == True{} : Bool}) ->
  {KU.ubit(l, KU.ge2m(a, e, du, bu, cd)) == True{} : Bool}:
  +ae = U32.and(a, e)
  +ao = U32.or(a, e)
  +h1 = KU.ubit_or_true_l(l, ae, U32.and(ao, bu), h)
  +h2 = KU.ubit_or_true_l(l, U32.or(ae, U32.and(ao, bu)),
          U32.or(ae, U32.and(ao, KU.b1m(a, bu, cd))), h1)
  KU.ubit_or_true_l(l,
    U32.or(U32.or(ae, U32.and(ao, bu)),
           U32.or(ae, U32.and(ao, KU.b1m(a, bu, cd)))),
    U32.or(U32.and(a, du), U32.and(U32.or(a, du), K.brmask(a))), h2)

def KU.ge2_D(+l: Nat, +a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32,
    +h: {KU.ubit(l, U32.and(U32.or(a, e), bu)) == True{} : Bool}) ->
  {KU.ubit(l, KU.ge2m(a, e, du, bu, cd)) == True{} : Bool}:
  +ae = U32.and(a, e)
  +ao = U32.or(a, e)
  +h1 = KU.ubit_or_true_r(l, ae, U32.and(ao, bu), h)
  +h2 = KU.ubit_or_true_l(l, U32.or(ae, U32.and(ao, bu)),
          U32.or(ae, U32.and(ao, KU.b1m(a, bu, cd))), h1)
  KU.ubit_or_true_l(l,
    U32.or(U32.or(ae, U32.and(ao, bu)),
           U32.or(ae, U32.and(ao, KU.b1m(a, bu, cd)))),
    U32.or(U32.and(a, du), U32.and(U32.or(a, du), K.brmask(a))), h2)

def KU.ge2_E(+l: Nat, +a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32,
    +h: {KU.ubit(l, U32.and(U32.or(a, e), KU.b1m(a, bu, cd)))
         == True{} : Bool}) ->
  {KU.ubit(l, KU.ge2m(a, e, du, bu, cd)) == True{} : Bool}:
  +ae = U32.and(a, e)
  +ao = U32.or(a, e)
  +h1 = KU.ubit_or_true_r(l, ae, U32.and(ao, KU.b1m(a, bu, cd)), h)
  +h2 = KU.ubit_or_true_r(l, U32.or(ae, U32.and(ao, bu)),
          U32.or(ae, U32.and(ao, KU.b1m(a, bu, cd))), h1)
  KU.ubit_or_true_l(l,
    U32.or(U32.or(ae, U32.and(ao, bu)),
           U32.or(ae, U32.and(ao, KU.b1m(a, bu, cd)))),
    U32.or(U32.and(a, du), U32.and(U32.or(a, du), K.brmask(a))), h2)

def KU.ge2_F(+l: Nat, +a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32,
    +h: {KU.ubit(l, U32.and(a, du)) == True{} : Bool}) ->
  {KU.ubit(l, KU.ge2m(a, e, du, bu, cd)) == True{} : Bool}:
  +ae = U32.and(a, e)
  +ao = U32.or(a, e)
  +h1 = KU.ubit_or_true_l(l, U32.and(a, du),
          U32.and(U32.or(a, du), K.brmask(a)), h)
  KU.ubit_or_true_r(l,
    U32.or(U32.or(ae, U32.and(ao, bu)),
           U32.or(ae, U32.and(ao, KU.b1m(a, bu, cd)))),
    U32.or(U32.and(a, du), U32.and(U32.or(a, du), K.brmask(a))), h1)

def KU.ge2_G(+l: Nat, +a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32,
    +h: {KU.ubit(l, U32.and(U32.or(a, du), K.brmask(a))) == True{} : Bool}) ->
  {KU.ubit(l, KU.ge2m(a, e, du, bu, cd)) == True{} : Bool}:
  +ae = U32.and(a, e)
  +ao = U32.or(a, e)
  +h1 = KU.ubit_or_true_r(l, U32.and(a, du),
          U32.and(U32.or(a, du), K.brmask(a)), h)
  KU.ubit_or_true_r(l,
    U32.or(U32.or(ae, U32.and(ao, bu)),
           U32.or(ae, U32.and(ao, KU.b1m(a, bu, cd)))),
    U32.or(U32.and(a, du), U32.and(U32.or(a, du), K.brmask(a))), h1)

def KU.le_of_to_nat_eq3(+u: U32, +e: {U32.to_nat(u) == 3n : Nat}) ->
  {Nat.is_le(3n, U32.to_nat(u)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(3n, U32.to_nat(u)), Nat.is_le(3n, 3n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(3n, z), U32.to_nat(u), 3n, e),
    NatProof.Nat.is_le_refl(3n))

def KU.fct_uniq(+a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32, +l: Nat,
    g: Bool, y: Bool, r: Bool,
    +hg: {KU.ubit(l, a) == g : Bool},
    +hy: {KU.ubit(l, e) == y : Bool},
    +hr: {KU.ubit(l, bu) == r : Bool}) ->
  {Nat.is_le(KU.fac3(g, y, r),
             U32.to_nat(KU.fctm(a, e, du, bu, cd))) == True{} : Bool}:
  match g y r:
    case True{} True{} True{}:
      +hab = KU.ubit_and_t(l, a, e, hg, hy)
      +h = KU.ubit_and_t(l, U32.and(a, e), bu, hab, hr)
      +hbit = KU.eq3_A(l, a, e, du, bu, cd, h)
      KU.le_of_to_nat_eq3(KU.fctm(a, e, du, bu, cd),
        KU.fctm_eq3_of_bit(a, e, du, bu, cd, l, hbit))
    case True{} True{} False{}:
      +hab = KU.ubit_and_t(l, a, e, hg, hy)
      KU.fctm_ge2_of_bit(a, e, du, bu, cd, l,
        KU.ge2_A(l, a, e, du, bu, cd, hab))
    case True{} False{} True{}:
      +hao = KU.ubit_or_true_l(l, a, e, hg)
      +h = KU.ubit_and_t(l, U32.or(a, e), bu, hao, hr)
      KU.fctm_ge2_of_bit(a, e, du, bu, cd, l,
        KU.ge2_D(l, a, e, du, bu, cd, h))
    case False{} True{} True{}:
      +hao = KU.ubit_or_true_r(l, a, e, hy)
      +h = KU.ubit_and_t(l, U32.or(a, e), bu, hao, hr)
      KU.fctm_ge2_of_bit(a, e, du, bu, cd, l,
        KU.ge2_D(l, a, e, du, bu, cd, h))
    case True{} False{} False{}:
      KU.fctm_ge1(a, e, du, bu, cd)
    case False{} True{} False{}:
      KU.fctm_ge1(a, e, du, bu, cd)
    case False{} False{} True{}:
      KU.fctm_ge1(a, e, du, bu, cd)
    case False{} False{} False{}:
      KU.fctm_ge1(a, e, du, bu, cd)

def KU.fct_first(+a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32, +l: Nat,
    g: Bool, y: Bool, r: Bool,
    +hg: {KU.ubit(l, a) == g : Bool},
    +hy: {KU.ubit(l, e) == y : Bool},
    hr: {r == True{} : Bool} -> {KU.ubit(l, KU.b1m(a, bu, cd)) == True{} : Bool}) ->
  {Nat.is_le(KU.fac3(g, y, r),
             U32.to_nat(KU.fctm(a, e, du, bu, cd))) == True{} : Bool}:
  match g y r:
    case True{} True{} True{}:
      +hab = KU.ubit_and_t(l, a, e, hg, hy)
      +hb1 = hr({==})
      +h = KU.ubit_and_t(l, U32.and(a, e), KU.b1m(a, bu, cd), hab, hb1)
      +hbit = KU.eq3_B(l, a, e, du, bu, cd, h)
      KU.le_of_to_nat_eq3(KU.fctm(a, e, du, bu, cd),
        KU.fctm_eq3_of_bit(a, e, du, bu, cd, l, hbit))
    case True{} True{} False{}:
      +hab = KU.ubit_and_t(l, a, e, hg, hy)
      KU.fctm_ge2_of_bit(a, e, du, bu, cd, l,
        KU.ge2_A(l, a, e, du, bu, cd, hab))
    case True{} False{} True{}:
      +hao = KU.ubit_or_true_l(l, a, e, hg)
      +h = KU.ubit_and_t(l, U32.or(a, e), KU.b1m(a, bu, cd), hao, hr({==}))
      KU.fctm_ge2_of_bit(a, e, du, bu, cd, l,
        KU.ge2_E(l, a, e, du, bu, cd, h))
    case False{} True{} True{}:
      +hao = KU.ubit_or_true_r(l, a, e, hy)
      +h = KU.ubit_and_t(l, U32.or(a, e), KU.b1m(a, bu, cd), hao, hr({==}))
      KU.fctm_ge2_of_bit(a, e, du, bu, cd, l,
        KU.ge2_E(l, a, e, du, bu, cd, h))
    case True{} False{} False{}:
      KU.fctm_ge1(a, e, du, bu, cd)
    case False{} True{} False{}:
      KU.fctm_ge1(a, e, du, bu, cd)
    case False{} False{} True{}:
      KU.fctm_ge1(a, e, du, bu, cd)
    case False{} False{} False{}:
      KU.fctm_ge1(a, e, du, bu, cd)

def KU.fct_later(+a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32, +l: Nat,
    g: Bool, y: Bool, r: Bool,
    +hg: {KU.ubit(l, a) == g : Bool},
    +hy: {KU.ubit(l, du) == y : Bool},
    hr: {r == True{} : Bool} -> {KU.ubit(l, K.brmask(a)) == True{} : Bool}) ->
  {Nat.is_le(KU.fac3(g, y, r),
             U32.to_nat(KU.fctm(a, e, du, bu, cd))) == True{} : Bool}:
  match g y r:
    case True{} True{} True{}:
      +had = KU.ubit_and_t(l, a, du, hg, hy)
      +h = KU.ubit_and_t(l, U32.and(a, du), K.brmask(a), had, hr({==}))
      +hbit = KU.eq3_C(l, a, e, du, bu, cd, h)
      KU.le_of_to_nat_eq3(KU.fctm(a, e, du, bu, cd),
        KU.fctm_eq3_of_bit(a, e, du, bu, cd, l, hbit))
    case True{} True{} False{}:
      +had = KU.ubit_and_t(l, a, du, hg, hy)
      KU.fctm_ge2_of_bit(a, e, du, bu, cd, l,
        KU.ge2_F(l, a, e, du, bu, cd, had))
    case True{} False{} True{}:
      +hao = KU.ubit_or_true_l(l, a, du, hg)
      +h = KU.ubit_and_t(l, U32.or(a, du), K.brmask(a), hao, hr({==}))
      KU.fctm_ge2_of_bit(a, e, du, bu, cd, l,
        KU.ge2_G(l, a, e, du, bu, cd, h))
    case False{} True{} True{}:
      +hao = KU.ubit_or_true_r(l, a, du, hy)
      +h = KU.ubit_and_t(l, U32.or(a, du), K.brmask(a), hao, hr({==}))
      KU.fctm_ge2_of_bit(a, e, du, bu, cd, l,
        KU.ge2_G(l, a, e, du, bu, cd, h))
    case True{} False{} False{}:
      KU.fctm_ge1(a, e, du, bu, cd)
    case False{} True{} False{}:
      KU.fctm_ge1(a, e, du, bu, cd)
    case False{} False{} True{}:
      KU.fctm_ge1(a, e, du, bu, cd)
    case False{} False{} False{}:
      KU.fctm_ge1(a, e, du, bu, cd)

# ---------------------------------------------------------------------------
# Section 3d: a concrete witness for `has_not_at`, and `brmask` at that bit
# ---------------------------------------------------------------------------

def KU.word_lt32(+s: +List<Nat>) -> Bool:
  match s:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(Nat.is_lt(h, 32n), KU.word_lt32(t))

def KU.all_lt32(+S: +List<+List<Nat>>) -> Bool:
  match S:
    case Nil{}:
      True{}
    case Con{+s, +t}:
      Bool.and(KU.word_lt32(s), KU.all_lt32(t))

def KU.nth_nil(+i: Nat) -> {KU.nth(i, Nil{}) == 0n : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      {==}

def KU.nth_lt32_word(+s: +List<Nat>, +i: Nat,
    +h: {KU.word_lt32(s) == True{} : Bool}) ->
  {Nat.is_lt(KU.nth(i, s), 32n) == True{} : Bool}:
  match s i:
    case Nil{} _:
      Equal.trans(Bool, Nat.is_lt(KU.nth(i, Nil{}), 32n),
        Nat.is_lt(0n, 32n), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), KU.nth(i, Nil{}), 0n,
          KU.nth_nil(i)), {==})
    case Con{+h0, +t0} 0n:
      Logic.Proof.and_true_l(Nat.is_lt(h0, 32n), KU.word_lt32(t0), h)
    case Con{+h0, +t0} 1n+p:
      KU.nth_lt32_word(t0, p,
        Logic.Proof.and_true_r(Nat.is_lt(h0, 32n), KU.word_lt32(t0), h))

def KU.nth_lt32_of_mem(+i: Nat, +s: +List<Nat>, +S: +List<+List<Nat>>,
    +hm: {KU.mem_word(s, S) == True{} : Bool},
    +hS: {KU.all_lt32(S) == True{} : Bool}) ->
  {Nat.is_lt(KU.nth(i, s), 32n) == True{} : Bool}:
  match S:
    case Nil{}:
      Empty.absurd({Nat.is_lt(KU.nth(i, s), 32n) == True{} : Bool},
        Logic.Proof.false_ne_true(hm))
    case Con{+h, +t}:
      +hh = Logic.Proof.and_true_l(KU.word_lt32(h), KU.all_lt32(t), hS)
      +ht = Logic.Proof.and_true_r(KU.word_lt32(h), KU.all_lt32(t), hS)
      KU.or_elim(
        {Nat.is_lt(KU.nth(i, s), 32n) == True{} : Bool},
        Feedback.word_eq(s, h), KU.mem_word(s, t), hm,
        hsh =>
          +esh = CoverList.Cover.word_eq_true(s, h, hsh)
          +eqn : {KU.nth(i, s) == KU.nth(i, h) : Nat} =
            Equal.cong(+List<Nat>, Nat, z => KU.nth(i, z), s, h, esh)
          Equal.trans(Bool, Nat.is_lt(KU.nth(i, s), 32n),
            Nat.is_lt(KU.nth(i, h), 32n), True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n),
              KU.nth(i, s), KU.nth(i, h), eqn),
            KU.nth_lt32_word(h, i, hh)),
        htt => KU.nth_lt32_of_mem(i, s, t, htt, ht))

def KU.mem_word_tail(+s: +List<Nat>, +h: +List<Nat>, +t: +List<+List<Nat>>,
    +hm: {KU.mem_word(s, t) == True{} : Bool}) ->
  {KU.mem_word(s, h <> t) == True{} : Bool}:
  KU.or_r(Feedback.word_eq(s, h), KU.mem_word(s, t), hm)

def KU.mem_word_head(+h: +List<Nat>, +t: +List<+List<Nat>>) ->
  {KU.mem_word(h, h <> t) == True{} : Bool}:
  KU.or_l(Feedback.word_eq(h, h), KU.mem_word(h, t), KU.word_eq_refl(h))

def KU.head_letter(+i: Nat, +l: Nat, +S: +List<+List<Nat>>) -> Nat:
  match S:
    case Nil{}:
      l
    case Con{+s, +t}:
      KU.nth(i, s)

def KU.first_diff(+i: Nat, +l: Nat, +S: +List<+List<Nat>>) -> Nat:
  match S:
    case Nil{}:
      l
    case Con{+s, +t}:
      Feedback.Bool.case(Nat, Nat.is_eq(KU.nth(i, s), l),
        KU.first_diff(i, l, t), KU.nth(i, s))

def KU.has_not_at_tail(+i: Nat, +l: Nat, +s: +List<Nat>,
    +t: +List<+List<Nat>>, q: Bool,
    +eq: {q == Nat.is_eq(KU.nth(i, s), l) : Bool},
    +hq: {q == True{} : Bool},
    +h: {Bool.or(Bool.not(Nat.is_eq(KU.nth(i, s), l)),
                 KU.has_not_at(i, l, t)) == True{} : Bool}) ->
  {KU.has_not_at(i, l, t) == True{} : Bool}:
  match q:
    case True{}:
      +he : {Nat.is_eq(KU.nth(i, s), l) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_eq(KU.nth(i, s), l), eq)
      +hnf : {Bool.not(Nat.is_eq(KU.nth(i, s), l)) == False{} : Bool} =
        Equal.cong(Bool, Bool, Bool.not, Nat.is_eq(KU.nth(i, s), l), True{}, he)
      Equal.trans(Bool, KU.has_not_at(i, l, t),
        Bool.or(False{}, KU.has_not_at(i, l, t)),
        True{}, Equal.sym(Bool, Bool.or(False{}, KU.has_not_at(i, l, t)),
          KU.has_not_at(i, l, t), {==}),
        Equal.trans(Bool,
          Bool.or(False{}, KU.has_not_at(i, l, t)),
          Bool.or(Bool.not(Nat.is_eq(KU.nth(i, s), l)), KU.has_not_at(i, l, t)),
          True{}, Equal.sym(Bool,
            Bool.or(Bool.not(Nat.is_eq(KU.nth(i, s), l)), KU.has_not_at(i, l, t)),
            Bool.or(False{}, KU.has_not_at(i, l, t)),
            Equal.cong(Bool, Bool,
              z => Bool.or(z, KU.has_not_at(i, l, t)),
              Bool.not(Nat.is_eq(KU.nth(i, s), l)), False{}, hnf)), h))
    case False{}:
      Empty.absurd({KU.has_not_at(i, l, t) == True{} : Bool},
        Logic.Proof.false_ne_true(hq))

def KU.first_diff_step_true(+i: Nat, +l: Nat, +s: +List<Nat>,
    +t: +List<+List<Nat>>,
    +he: {Nat.is_eq(KU.nth(i, s), l) == True{} : Bool}) ->
  {KU.first_diff(i, l, s <> t) == KU.first_diff(i, l, t) : Nat}:
  Equal.cong(Bool, Nat,
    z => Feedback.Bool.case(Nat, z, KU.first_diff(i, l, t), KU.nth(i, s)),
    Nat.is_eq(KU.nth(i, s), l), True{}, he)

def KU.first_diff_step_false(+i: Nat, +l: Nat, +s: +List<Nat>,
    +t: +List<+List<Nat>>,
    +he: {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool}) ->
  {KU.first_diff(i, l, s <> t) == KU.nth(i, s) : Nat}:
  Equal.cong(Bool, Nat,
    z => Feedback.Bool.case(Nat, z, KU.first_diff(i, l, t), KU.nth(i, s)),
    Nat.is_eq(KU.nth(i, s), l), False{}, he)

def KU.first_diff_ne_q(+i: Nat, +l: Nat, +S: +List<+List<Nat>>, q: Bool,
    +eq: {q == Nat.is_eq(KU.head_letter(i, l, S), l) : Bool},
    +h: {KU.has_not_at(i, l, S) == True{} : Bool}) ->
  {Nat.is_eq(KU.first_diff(i, l, S), l) == False{} : Bool}:
  match S:
    case Nil{}:
      Empty.absurd({Nat.is_eq(KU.first_diff(i, l, Nil{}), l) == False{} : Bool},
        Logic.Proof.false_ne_true(h))
    case Con{+s, +t}:
      match q:
        case True{}:
          +he : {Nat.is_eq(KU.nth(i, s), l) == True{} : Bool} =
            Equal.sym(Bool, True{}, Nat.is_eq(KU.nth(i, s), l), eq)
          +efd = KU.first_diff_step_true(i, l, s, t, he)
          Equal.trans(Bool, Nat.is_eq(KU.first_diff(i, l, s <> t), l),
            Nat.is_eq(KU.first_diff(i, l, t), l), False{},
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, l),
              KU.first_diff(i, l, s <> t), KU.first_diff(i, l, t), efd),
            KU.first_diff_ne_q(i, l, t,
              Nat.is_eq(KU.head_letter(i, l, t), l), {==},
              KU.has_not_at_tail(i, l, s, t, True{}, eq, {==}, h)))
        case False{}:
          +he : {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_eq(KU.nth(i, s), l), eq)
          +efd = KU.first_diff_step_false(i, l, s, t, he)
          Equal.trans(Bool, Nat.is_eq(KU.first_diff(i, l, s <> t), l),
            Nat.is_eq(KU.nth(i, s), l), False{},
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, l),
              KU.first_diff(i, l, s <> t), KU.nth(i, s), efd), he)

def KU.first_diff_ne(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +h: {KU.has_not_at(i, l, S) == True{} : Bool}) ->
  {Nat.is_eq(KU.first_diff(i, l, S), l) == False{} : Bool}:
  KU.first_diff_ne_q(i, l, S, Nat.is_eq(KU.head_letter(i, l, S), l), {==}, h)

def KU.first_diff_lt32_q(+i: Nat, +l: Nat, +S: +List<+List<Nat>>, q: Bool,
    +eq: {q == Nat.is_eq(KU.head_letter(i, l, S), l) : Bool},
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool},
    +hS: {KU.all_lt32(S) == True{} : Bool}) ->
  {Nat.is_lt(KU.first_diff(i, l, S), 32n) == True{} : Bool}:
  match S:
    case Nil{}:
      hl
    case Con{+s, +t}:
      match q:
        case True{}:
          +ht = Logic.Proof.and_true_r(KU.word_lt32(s), KU.all_lt32(t), hS)
          +he : {Nat.is_eq(KU.nth(i, s), l) == True{} : Bool} =
            Equal.sym(Bool, True{}, Nat.is_eq(KU.nth(i, s), l), eq)
          +efd = KU.first_diff_step_true(i, l, s, t, he)
          Equal.trans(Bool, Nat.is_lt(KU.first_diff(i, l, s <> t), 32n),
            Nat.is_lt(KU.first_diff(i, l, t), 32n), True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n),
              KU.first_diff(i, l, s <> t), KU.first_diff(i, l, t), efd),
            KU.first_diff_lt32_q(i, l, t,
              Nat.is_eq(KU.head_letter(i, l, t), l), {==}, hl, ht))
        case False{}:
          +hst = Logic.Proof.and_true_l(KU.word_lt32(s), KU.all_lt32(t), hS)
          +he : {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_eq(KU.nth(i, s), l), eq)
          +efd = KU.first_diff_step_false(i, l, s, t, he)
          Equal.trans(Bool, Nat.is_lt(KU.first_diff(i, l, s <> t), 32n),
            Nat.is_lt(KU.nth(i, s), 32n), True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n),
              KU.first_diff(i, l, s <> t), KU.nth(i, s), efd),
            KU.nth_lt32_word(s, i, hst))

def KU.first_diff_lt32(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool},
    +hS: {KU.all_lt32(S) == True{} : Bool}) ->
  {Nat.is_lt(KU.first_diff(i, l, S), 32n) == True{} : Bool}:
  KU.first_diff_lt32_q(i, l, S, Nat.is_eq(KU.head_letter(i, l, S), l), {==},
    hl, hS)

def KU.first_diff_has_at_q(+i: Nat, +l: Nat, +S: +List<+List<Nat>>, q: Bool,
    +eq: {q == Nat.is_eq(KU.head_letter(i, l, S), l) : Bool},
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool},
    +hS: {KU.all_lt32(S) == True{} : Bool},
    +h: {KU.has_not_at(i, l, S) == True{} : Bool}) ->
  {KU.has_at(i, KU.first_diff(i, l, S), S) == True{} : Bool}:
  match S:
    case Nil{}:
      Empty.absurd({KU.has_at(i, KU.first_diff(i, l, Nil{}), Nil{}) == True{}
                    : Bool}, Logic.Proof.false_ne_true(h))
    case Con{+s, +t}:
      match q:
        case True{}:
          +ht = Logic.Proof.and_true_r(KU.word_lt32(s), KU.all_lt32(t), hS)
          +he : {Nat.is_eq(KU.nth(i, s), l) == True{} : Bool} =
            Equal.sym(Bool, True{}, Nat.is_eq(KU.nth(i, s), l), eq)
          +efd = KU.first_diff_step_true(i, l, s, t, he)
          +hi = KU.first_diff_has_at_q(i, l, t,
            Nat.is_eq(KU.head_letter(i, l, t), l), {==}, hl, ht,
            KU.has_not_at_tail(i, l, s, t, True{}, eq, {==}, h))
          Equal.trans(Bool, KU.has_at(i, KU.first_diff(i, l, s <> t), s <> t),
            KU.has_at(i, KU.first_diff(i, l, t), s <> t), True{},
            Equal.cong(Nat, Bool, z => KU.has_at(i, z, s <> t),
              KU.first_diff(i, l, s <> t), KU.first_diff(i, l, t), efd),
            KU.or_r(Nat.is_eq(KU.nth(i, s), KU.first_diff(i, l, t)),
              KU.has_at(i, KU.first_diff(i, l, t), t), hi))
        case False{}:
          +he : {Nat.is_eq(KU.nth(i, s), l) == False{} : Bool} =
            Equal.sym(Bool, False{}, Nat.is_eq(KU.nth(i, s), l), eq)
          +efd = KU.first_diff_step_false(i, l, s, t, he)
          Equal.trans(Bool, KU.has_at(i, KU.first_diff(i, l, s <> t), s <> t),
            KU.has_at(i, KU.nth(i, s), s <> t), True{},
            Equal.cong(Nat, Bool, z => KU.has_at(i, z, s <> t),
              KU.first_diff(i, l, s <> t), KU.nth(i, s), efd),
            KU.or_l(Nat.is_eq(KU.nth(i, s), KU.nth(i, s)),
              KU.has_at(i, KU.nth(i, s), t),
              NatProof.NatPrf.is_eq_refl(KU.nth(i, s))))

def KU.first_diff_has_at(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool},
    +hS: {KU.all_lt32(S) == True{} : Bool},
    +h: {KU.has_not_at(i, l, S) == True{} : Bool}) ->
  {KU.has_at(i, KU.first_diff(i, l, S), S) == True{} : Bool}:
  KU.first_diff_has_at_q(i, l, S, Nat.is_eq(KU.head_letter(i, l, S), l), {==},
    hl, hS, h)

def KU.first_diff_bit(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool},
    +hS: {KU.all_lt32(S) == True{} : Bool},
    +h: {KU.has_not_at(i, l, S) == True{} : Bool}) ->
  {KU.ubit(KU.first_diff(i, l, S), KU.prof_a(i, S)) == True{} : Bool}:
  +hm = KU.first_diff_lt32(i, l, S, hl, hS)
  +ha = KU.first_diff_has_at(i, l, S, hl, hS, h)
  Equal.trans(Bool, KU.ubit(KU.first_diff(i, l, S), KU.prof_a(i, S)),
    KU.has_at(i, KU.first_diff(i, l, S), S), True{},
    KU.ubit_prof_a(i, KU.first_diff(i, l, S), S, hm), ha)

def KU.brmask_of_not_at(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool},
    +hS: {KU.all_lt32(S) == True{} : Bool},
    +h: {KU.has_not_at(i, l, S) == True{} : Bool}) ->
  {KU.ubit(l, K.brmask(KU.prof_a(i, S))) == True{} : Bool}:
  +hm : {Nat.is_eq(KU.first_diff(i, l, S), l) == False{} : Bool} =
    KU.first_diff_ne(i, l, S, h)
  +hne : {Nat.is_eq(l, KU.first_diff(i, l, S)) == False{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(l, KU.first_diff(i, l, S)),
      Nat.is_eq(KU.first_diff(i, l, S), l), False{},
      KU.nat_eq_sym(l, KU.first_diff(i, l, S)), hm)
  +hbit = KU.first_diff_bit(i, l, S, hl, hS, h)
  KU.ubit_brmask_of_other(KU.prof_a(i, S), l, KU.first_diff(i, l, S),
    hl, hne, hbit)

def KU.first_gray_bit(+i: Nat, +l: Nat, +S: +List<+List<Nat>>,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool},
    +hS: {KU.all_lt32(S) == True{} : Bool},
    +h: {Bool.and(KU.has_not_at(i, l, S),
                  Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)))
         == True{} : Bool}) ->
  {KU.ubit(l, KU.b1m(KU.prof_a(i, S), KU.prof_bu(S), KU.prof_cd(S)))
   == True{} : Bool}:
  +hnot = Logic.Proof.and_true_l(KU.has_not_at(i, l, S),
    Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)), h)
  +hor = Logic.Proof.and_true_r(KU.has_not_at(i, l, S),
    Bool.or(KU.has_absent(l, S), KU.has_dup(l, S)), h)
  +hbr = KU.brmask_of_not_at(i, l, S, hl, hS, hnot)
  +hbu = KU.ubit_prof_bu(l, S, hl)
  +hcd = KU.ubit_prof_cd(l, S, hl)
  +horbit : {KU.ubit(l, U32.or(KU.prof_bu(S), KU.prof_cd(S))) == True{}
             : Bool} =
    KU.or_elim(
      {KU.ubit(l, U32.or(KU.prof_bu(S), KU.prof_cd(S))) == True{} : Bool},
      KU.has_absent(l, S), KU.has_dup(l, S), hor,
      habs =>
        KU.ubit_or_true_l(l, KU.prof_bu(S), KU.prof_cd(S),
          Equal.trans(Bool, KU.ubit(l, KU.prof_bu(S)),
            KU.has_absent(l, S), True{}, hbu, habs)),
      hdup =>
        KU.ubit_or_true_r(l, KU.prof_bu(S), KU.prof_cd(S),
          Equal.trans(Bool, KU.ubit(l, KU.prof_cd(S)),
            KU.has_dup(l, S), True{}, hcd, hdup)))
  KU.ubit_and_t(l, K.brmask(KU.prof_a(i, S)),
    U32.or(KU.prof_bu(S), KU.prof_cd(S)), hbr, horbit)

def KU.pfct_le_fct(+i: Nat, +l: Nat, +cls: KU.Cls,
    +S: +List<+List<Nat>>,
    +hl: {Nat.is_lt(l, 32n) == True{} : Bool},
    +hS: {KU.all_lt32(S) == True{} : Bool}) ->
  {Nat.is_le(KU.pfct(i, l, cls, S),
     U32.to_nat(KU.fctm(KU.prof_a(i, S), KU.prof_e(i, S), KU.prof_d(i, S),
       KU.prof_bu(S), KU.prof_cd(S)))) == True{} : Bool}:
  match cls:
    case CUniq{}:
      KU.fct_uniq(KU.prof_a(i, S), KU.prof_e(i, S), KU.prof_d(i, S),
        KU.prof_bu(S), KU.prof_cd(S), l,
        KU.has_at(i, l, S), KU.has_else(i, l, S), KU.has_absent(l, S),
        KU.ubit_prof_a(i, l, S, hl), KU.ubit_prof_e(i, l, S, hl),
        KU.ubit_prof_bu(l, S, hl))
    case CFirst{}:
      KU.fct_first(KU.prof_a(i, S), KU.prof_e(i, S), KU.prof_d(i, S),
        KU.prof_bu(S), KU.prof_cd(S), l,
        KU.has_at(i, l, S), KU.has_else(i, l, S),
        Bool.and(KU.has_not_at(i, l, S),
          Bool.or(KU.has_absent(l, S), KU.has_dup(l, S))),
        KU.ubit_prof_a(i, l, S, hl), KU.ubit_prof_e(i, l, S, hl),
        h => KU.first_gray_bit(i, l, S, hl, hS, h))
    case CLater{}:
      KU.fct_later(KU.prof_a(i, S), KU.prof_e(i, S), KU.prof_d(i, S),
        KU.prof_bu(S), KU.prof_cd(S), l,
        KU.has_at(i, l, S), KU.has_dup_else(i, l, S),
        KU.has_not_at(i, l, S),
        KU.ubit_prof_a(i, l, S, hl), KU.ubit_prof_d(i, l, S, hl),
        h => KU.brmask_of_not_at(i, l, S, hl, hS, h))

def KU.pick321_zf2(q3: Bool, q2: Bool) ->
  {Arr.Arr.u32_zero_from(2n, FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1)))
   == True{} : Bool}:
  match q3 q2:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# `fctm` is at most 3, so its top 30 bits are zero (`2` bits suffice).
def KU.fctm_zf2(+a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32) ->
  {Arr.Arr.u32_zero_from(2n, KU.fctm(a, e, du, bu, cd)) == True{} : Bool}:
  +q3 = Bool.not(U32.is_eq(KU.eq3m(a, e, du, bu, cd), 0))
  +q2 = Bool.not(U32.is_eq(KU.ge2m(a, e, du, bu, cd), 0))
  +ef : {KU.fctm(a, e, du, bu, cd)
         == FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1)) : U32} =
    KU.fctm_rewrite(a, e, du, bu, cd)
  +ec : {Arr.Arr.u32_zero_from(2n, KU.fctm(a, e, du, bu, cd))
         == Arr.Arr.u32_zero_from(2n, FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1)))
         : Bool} =
    Equal.cong(U32, Bool, z => Arr.Arr.u32_zero_from(2n, z),
      KU.fctm(a, e, du, bu, cd),
      FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1)), ef)
  Equal.trans(Bool, Arr.Arr.u32_zero_from(2n, KU.fctm(a, e, du, bu, cd)),
    Arr.Arr.u32_zero_from(2n, FA.FA.pick(q3, 3, FA.FA.pick(q2, 2, 1))),
    True{}, ec, KU.pick321_zf2(q3, q2))

# `fctm` is at most 3.
def KU.fctm_le3(+a: U32, +e: U32, +du: U32, +bu: U32, +cd: U32) ->
  {Nat.is_le(U32.to_nat(KU.fctm(a, e, du, bu, cd)), 3n) == True{} : Bool}:
  +hz = KU.fctm_zf2(a, e, du, bu, cd)
  +hlt : {Nat.is_lt(U32.to_nat(KU.fctm(a, e, du, bu, cd)), FT.FT.pow2(2n))
          == True{} : Bool} =
    FT.FT.u32_to_nat_zero_from(2n, KU.fctm(a, e, du, bu, cd), hz)
  NatProof.Nat.is_le_of_lt_succ(U32.to_nat(KU.fctm(a, e, du, bu, cd)), 3n, hlt)

# Products of these one-digit factors stay below the next power of two.
def KU.mul_le9(+a: Nat, +b: Nat,
    +ha: {Nat.is_le(a, 3n) == True{} : Bool},
    +hb: {Nat.is_le(b, 3n) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(a, b), 9n) == True{} : Bool}:
  +h1 = CB.CB.is_le_mul_l(a, 3n, b, ha)
  +h2 = CB.CB.is_le_mul_r(b, 3n, 3n, hb)
  NatProof.Nat.is_le_eq_r(Nat.mul(a, b), Nat.mul(3n, 3n), 9n, {==},
    NatProof.Nat.is_le_trans(Nat.mul(a, b), Nat.mul(3n, b), Nat.mul(3n, 3n), h1, h2))

def KU.mul_le27(+a: Nat, +b: Nat,
    +ha: {Nat.is_le(a, 9n) == True{} : Bool},
    +hb: {Nat.is_le(b, 3n) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(a, b), 27n) == True{} : Bool}:
  +h1 = CB.CB.is_le_mul_l(a, 9n, b, ha)
  +h2 = CB.CB.is_le_mul_r(b, 3n, 9n, hb)
  NatProof.Nat.is_le_eq_r(Nat.mul(a, b), Nat.mul(9n, 3n), 27n, {==},
    NatProof.Nat.is_le_trans(Nat.mul(a, b), Nat.mul(9n, b), Nat.mul(9n, 3n), h1, h2))

def KU.mul_le81(+a: Nat, +b: Nat,
    +ha: {Nat.is_le(a, 27n) == True{} : Bool},
    +hb: {Nat.is_le(b, 3n) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(a, b), 81n) == True{} : Bool}:
  +h1 = CB.CB.is_le_mul_l(a, 27n, b, ha)
  +h2 = CB.CB.is_le_mul_r(b, 3n, 27n, hb)
  NatProof.Nat.is_le_eq_r(Nat.mul(a, b), Nat.mul(27n, 3n), 81n, {==},
    NatProof.Nat.is_le_trans(Nat.mul(a, b), Nat.mul(27n, b), Nat.mul(27n, 3n), h1, h2))

# Convert a two-bit bound into the Nat bound `<= 3`.
def KU.zf2_to_le3(+u: U32,
    +hz: {Arr.Arr.u32_zero_from(2n, u) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(u), 3n) == True{} : Bool}:
  +hlt : {Nat.is_lt(U32.to_nat(u), FT.FT.pow2(2n)) == True{} : Bool} =
    FT.FT.u32_to_nat_zero_from(2n, u, hz)
  NatProof.Nat.is_le_of_lt_succ(U32.to_nat(u), 3n, hlt)

# Transport a Nat value below a threshold to the wrapped value.
def KU.to_nat_lt_pow2(+u: U32, +b: Nat, +c: Nat, +k: Nat,
    +he: {U32.to_nat(u) == b : Nat},
    +hbc: {Nat.is_le(b, c) == True{} : Bool},
    +hck: {Nat.is_lt(c, FT.FT.pow2(k)) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(u), FT.FT.pow2(k)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(u), FT.FT.pow2(k)),
    Nat.is_lt(b, FT.FT.pow2(k)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(k)),
      U32.to_nat(u), b, he),
    NatProof.Nat.is_le_lt_trans(b, c, FT.FT.pow2(k), hbc, hck))

# Pointwise bounds multiply over the five positions.
def KU.prod5_le(+f0: Nat, +f1: Nat, +f2: Nat, +f3: Nat, +f4: Nat,
    +t0: Nat, +t1: Nat, +t2: Nat, +t3: Nat, +t4: Nat,
    +h0: {Nat.is_le(f0, t0) == True{} : Bool},
    +h1: {Nat.is_le(f1, t1) == True{} : Bool},
    +h2: {Nat.is_le(f2, t2) == True{} : Bool},
    +h3: {Nat.is_le(f3, t3) == True{} : Bool},
    +h4: {Nat.is_le(f4, t4) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(Nat.mul(Nat.mul(Nat.mul(f0, f1), f2), f3), f4),
             Nat.mul(Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3), t4))
   == True{} : Bool}:
  +b1 : {Nat.is_le(Nat.mul(f0, f1), Nat.mul(t0, t1)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.mul(f0, f1), Nat.mul(t0, f1),
      Nat.mul(t0, t1),
      CB.CB.is_le_mul_l(f0, t0, f1, h0),
      CB.CB.is_le_mul_r(f1, t1, t0, h1))
  +b2 : {Nat.is_le(Nat.mul(Nat.mul(f0, f1), f2),
                   Nat.mul(Nat.mul(t0, t1), t2)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.mul(Nat.mul(f0, f1), f2),
      Nat.mul(Nat.mul(t0, t1), f2), Nat.mul(Nat.mul(t0, t1), t2),
      CB.CB.is_le_mul_l(Nat.mul(f0, f1), Nat.mul(t0, t1), f2, b1),
      CB.CB.is_le_mul_r(f2, t2, Nat.mul(t0, t1), h2))
  +b3 : {Nat.is_le(Nat.mul(Nat.mul(Nat.mul(f0, f1), f2), f3),
                   Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3))
         == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.mul(Nat.mul(Nat.mul(f0, f1), f2), f3),
      Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), f3),
      Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3),
      CB.CB.is_le_mul_l(Nat.mul(Nat.mul(f0, f1), f2),
        Nat.mul(Nat.mul(t0, t1), t2), f3, b2),
      CB.CB.is_le_mul_r(f3, t3, Nat.mul(Nat.mul(t0, t1), t2), h3))
  NatProof.Nat.is_le_trans(Nat.mul(Nat.mul(Nat.mul(Nat.mul(f0, f1), f2), f3), f4),
    Nat.mul(Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3), f4),
    Nat.mul(Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3), t4),
    CB.CB.is_le_mul_l(Nat.mul(Nat.mul(Nat.mul(f0, f1), f2), f3),
      Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3), f4, b3),
    CB.CB.is_le_mul_r(f4, t4, Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3), h4))

# Five multiplications of two-bit values do not wrap: the Nat product of the
# five `to_nat` values is the `to_nat` of the nested `U32.mul`.
def KU.u32_prod5_nat(+v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32,
    +z0: {Arr.Arr.u32_zero_from(2n, v0) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(2n, v1) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(2n, v2) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(2n, v3) == True{} : Bool},
    +z4: {Arr.Arr.u32_zero_from(2n, v4) == True{} : Bool}) ->
  {U32.to_nat(U32.mul(U32.mul(U32.mul(U32.mul(v0, v1), v2), v3), v4))
   == Nat.mul(Nat.mul(Nat.mul(Nat.mul(U32.to_nat(v0), U32.to_nat(v1)),
        U32.to_nat(v2)), U32.to_nat(v3)), U32.to_nat(v4)) : Nat}:
  +t0 = U32.to_nat(v0)
  +t1 = U32.to_nat(v1)
  +t2 = U32.to_nat(v2)
  +t3 = U32.to_nat(v3)
  +t4 = U32.to_nat(v4)
  +l0 = KU.zf2_to_le3(v0, z0)
  +l1 = KU.zf2_to_le3(v1, z1)
  +l2 = KU.zf2_to_le3(v2, z2)
  +l3 = KU.zf2_to_le3(v3, z3)
  +l4 = KU.zf2_to_le3(v4, z4)
  +w1 = U32.mul(v0, v1)
  +e1 : {U32.to_nat(w1) == Nat.mul(t0, t1) : Nat} =
    FM.FM.u32_mul_nat(v0, v1, 2n, 2n, z0, z1, {==})
  +b1 : {Nat.is_le(Nat.mul(t0, t1), 9n) == True{} : Bool} =
    KU.mul_le9(t0, t1, l0, l1)
  +g1 : {Nat.is_lt(U32.to_nat(w1), FT.FT.pow2(4n)) == True{} : Bool} =
    KU.to_nat_lt_pow2(w1, Nat.mul(t0, t1), 9n, 4n, e1, b1, {==})
  +zw1 : {Arr.Arr.u32_zero_from(4n, w1) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(4n, w1, g1)
  +w2 = U32.mul(w1, v2)
  +e2a : {U32.to_nat(w2) == Nat.mul(U32.to_nat(w1), t2) : Nat} =
    FM.FM.u32_mul_nat(w1, v2, 4n, 2n, zw1, z2, {==})
  +e2 : {U32.to_nat(w2) == Nat.mul(Nat.mul(t0, t1), t2) : Nat} =
    Equal.trans(Nat, U32.to_nat(w2), Nat.mul(U32.to_nat(w1), t2),
      Nat.mul(Nat.mul(t0, t1), t2), e2a,
      Equal.cong(Nat, Nat, z => Nat.mul(z, t2), U32.to_nat(w1),
        Nat.mul(t0, t1), e1))
  +b2 : {Nat.is_le(Nat.mul(Nat.mul(t0, t1), t2), 27n) == True{} : Bool} =
    KU.mul_le27(Nat.mul(t0, t1), t2, b1, l2)
  +g2 : {Nat.is_lt(U32.to_nat(w2), FT.FT.pow2(6n)) == True{} : Bool} =
    KU.to_nat_lt_pow2(w2, Nat.mul(Nat.mul(t0, t1), t2), 27n, 6n, e2, b2, {==})
  +zw2 : {Arr.Arr.u32_zero_from(6n, w2) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(6n, w2, g2)
  +w3 = U32.mul(w2, v3)
  +e3a : {U32.to_nat(w3) == Nat.mul(U32.to_nat(w2), t3) : Nat} =
    FM.FM.u32_mul_nat(w2, v3, 6n, 2n, zw2, z3, {==})
  +e3 : {U32.to_nat(w3) == Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3) : Nat} =
    Equal.trans(Nat, U32.to_nat(w3), Nat.mul(U32.to_nat(w2), t3),
      Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3), e3a,
      Equal.cong(Nat, Nat, z => Nat.mul(z, t3), U32.to_nat(w2),
        Nat.mul(Nat.mul(t0, t1), t2), e2))
  +b3 : {Nat.is_le(Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3), 81n) == True{}
         : Bool} =
    KU.mul_le81(Nat.mul(Nat.mul(t0, t1), t2), t3, b2, l3)
  +g3 : {Nat.is_lt(U32.to_nat(w3), FT.FT.pow2(8n)) == True{} : Bool} =
    KU.to_nat_lt_pow2(w3, Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3),
      81n, 8n, e3, b3, {==})
  +zw3 : {Arr.Arr.u32_zero_from(8n, w3) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(8n, w3, g3)
  +w4 = U32.mul(w3, v4)
  +e4a : {U32.to_nat(w4) == Nat.mul(U32.to_nat(w3), t4) : Nat} =
    FM.FM.u32_mul_nat(w3, v4, 8n, 2n, zw3, z4, {==})
  Equal.trans(Nat, U32.to_nat(w4), Nat.mul(U32.to_nat(w3), t4),
    Nat.mul(Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3), t4), e4a,
    Equal.cong(Nat, Nat, z => Nat.mul(z, t4), U32.to_nat(w3),
      Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3), e3))

# A valid five-letter word has all letters below 32.
def KU.word_lt32_of_word5_ok(+w: +List<Nat>,
    +hw: {KU.word5_ok(w) == True{} : Bool}) ->
  {KU.word_lt32(w) == True{} : Bool}:
  match w:
    case Con{+l0, Con{+l1, Con{+l2, Con{+l3, Con{+l4, Nil{}}}}}}:
      +hrest0 = Bool.and(Nat.is_lt(l1, 26n),
        Bool.and(Nat.is_lt(l2, 26n),
          Bool.and(Nat.is_lt(l3, 26n), Nat.is_lt(l4, 26n))))
      +ha0 = Logic.Proof.and_true_l(Nat.is_lt(l0, 26n), hrest0, hw)
      +h10 = Logic.Proof.and_true_r(Nat.is_lt(l0, 26n), hrest0, hw)
      +hrest1 = Bool.and(Nat.is_lt(l2, 26n),
        Bool.and(Nat.is_lt(l3, 26n), Nat.is_lt(l4, 26n)))
      +ha1 = Logic.Proof.and_true_l(Nat.is_lt(l1, 26n), hrest1, h10)
      +h11 = Logic.Proof.and_true_r(Nat.is_lt(l1, 26n), hrest1, h10)
      +hrest2 = Bool.and(Nat.is_lt(l3, 26n), Nat.is_lt(l4, 26n))
      +ha2 = Logic.Proof.and_true_l(Nat.is_lt(l2, 26n), hrest2, h11)
      +h12 = Logic.Proof.and_true_r(Nat.is_lt(l2, 26n), hrest2, h11)
      +ha3 = Logic.Proof.and_true_l(Nat.is_lt(l3, 26n), Nat.is_lt(l4, 26n), h12)
      +ha4 = Logic.Proof.and_true_r(Nat.is_lt(l3, 26n), Nat.is_lt(l4, 26n), h12)
      +h0 = NatProof.Nat.is_lt_le_trans(l0, 26n, 32n, ha0, {==})
      +h1 = NatProof.Nat.is_lt_le_trans(l1, 26n, 32n, ha1, {==})
      +h2 = NatProof.Nat.is_lt_le_trans(l2, 26n, 32n, ha2, {==})
      +h3 = NatProof.Nat.is_lt_le_trans(l3, 26n, 32n, ha3, {==})
      +h4 = NatProof.Nat.is_lt_le_trans(l4, 26n, 32n, ha4, {==})
      +hb4 = Logic.Proof.and_intro(Nat.is_lt(l4, 32n), True{}, h4, {==})
      +hb3 = Logic.Proof.and_intro(Nat.is_lt(l3, 32n),
        Bool.and(Nat.is_lt(l4, 32n), True{}), h3, hb4)
      +hb2 = Logic.Proof.and_intro(Nat.is_lt(l2, 32n),
        Bool.and(Nat.is_lt(l3, 32n),
          Bool.and(Nat.is_lt(l4, 32n), True{})), h2, hb3)
      +hb1 = Logic.Proof.and_intro(Nat.is_lt(l1, 32n),
        Bool.and(Nat.is_lt(l2, 32n),
          Bool.and(Nat.is_lt(l3, 32n),
            Bool.and(Nat.is_lt(l4, 32n), True{}))), h1, hb2)
      Logic.Proof.and_intro(Nat.is_lt(l0, 32n),
        Bool.and(Nat.is_lt(l1, 32n),
          Bool.and(Nat.is_lt(l2, 32n),
            Bool.and(Nat.is_lt(l3, 32n),
              Bool.and(Nat.is_lt(l4, 32n), True{})))), h0, hb1)
    case Nil{}:
      {==}
    case Con{+h0, Nil{}}:
      Empty.absurd({KU.word_lt32(Con{h0, Nil{}}) == True{} : Bool},
        Logic.Proof.false_ne_true(hw))
    case Con{+h0, Con{+h1, Nil{}}}:
      Empty.absurd({KU.word_lt32(Con{h0, Con{h1, Nil{}}}) == True{} : Bool},
        Logic.Proof.false_ne_true(hw))
    case Con{+h0, Con{+h1, Con{+h2, Nil{}}}}:
      Empty.absurd({KU.word_lt32(Con{h0, Con{h1, Con{h2, Nil{}}}}) == True{}
                    : Bool}, Logic.Proof.false_ne_true(hw))
    case Con{+h0, Con{+h1, Con{+h2, Con{+h3, Nil{}}}}}:
      Empty.absurd({KU.word_lt32(Con{h0, Con{h1, Con{h2, Con{h3, Nil{}}}}})
                    == True{} : Bool}, Logic.Proof.false_ne_true(hw))
    case Con{+h0, Con{+h1, Con{+h2, Con{+h3, Con{+h4x, Con{+h5, +r}}}}}}:
      Empty.absurd({KU.word_lt32(
          Con{h0, Con{h1, Con{h2, Con{h3, Con{h4x, Con{h5, r}}}}}})
        == True{} : Bool}, Logic.Proof.false_ne_true(hw))

# Every position of a valid five-letter word is below 32.
def KU.nth_lt32_word5(+w: +List<Nat>, +i: Nat,
    +hw: {KU.word5_ok(w) == True{} : Bool}) ->
  {Nat.is_lt(KU.nth(i, w), 32n) == True{} : Bool}:
  KU.nth_lt32_word(w, i, KU.word_lt32_of_word5_ok(w, hw))

# Assemble the per-position bounds of `pfct` and of the five code factors into
# a bound of the product of `pfct`.
def KU.pfct_prod_le_p5_assembly(+w: +List<Nat>, +S: +List<+List<Nat>>,
    +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32,
    +h0: {Nat.is_le(KU.pfct_at(w, 0n, S), U32.to_nat(v0)) == True{} : Bool},
    +h1: {Nat.is_le(KU.pfct_at(w, 1n, S), U32.to_nat(v1)) == True{} : Bool},
    +h2: {Nat.is_le(KU.pfct_at(w, 2n, S), U32.to_nat(v2)) == True{} : Bool},
    +h3: {Nat.is_le(KU.pfct_at(w, 3n, S), U32.to_nat(v3)) == True{} : Bool},
    +h4: {Nat.is_le(KU.pfct_at(w, 4n, S), U32.to_nat(v4)) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(2n, v0) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(2n, v1) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(2n, v2) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(2n, v3) == True{} : Bool},
    +z4: {Arr.Arr.u32_zero_from(2n, v4) == True{} : Bool}) ->
  {Nat.is_le(KU.pfct_prod(w, S),
     U32.to_nat(U32.mul(U32.mul(U32.mul(U32.mul(v0, v1), v2), v3), v4)))
   == True{} : Bool}:
  +t0 = U32.to_nat(v0)
  +t1 = U32.to_nat(v1)
  +t2 = U32.to_nat(v2)
  +t3 = U32.to_nat(v3)
  +t4 = U32.to_nat(v4)
  +pf = Nat.mul(Nat.mul(Nat.mul(Nat.mul(
      KU.pfct_at(w, 0n, S), KU.pfct_at(w, 1n, S)),
      KU.pfct_at(w, 2n, S)), KU.pfct_at(w, 3n, S)), KU.pfct_at(w, 4n, S))
  +tf = Nat.mul(Nat.mul(Nat.mul(Nat.mul(t0, t1), t2), t3), t4)
  +hp : {Nat.is_le(pf, tf) == True{} : Bool} =
    KU.prod5_le(KU.pfct_at(w, 0n, S), KU.pfct_at(w, 1n, S),
      KU.pfct_at(w, 2n, S), KU.pfct_at(w, 3n, S), KU.pfct_at(w, 4n, S),
      t0, t1, t2, t3, t4, h0, h1, h2, h3, h4)
  +ep : {U32.to_nat(U32.mul(U32.mul(U32.mul(U32.mul(v0, v1), v2), v3), v4))
         == tf : Nat} =
    KU.u32_prod5_nat(v0, v1, v2, v3, v4, z0, z1, z2, z3, z4)
  +eg : {Nat.is_le(pf, U32.to_nat(
      U32.mul(U32.mul(U32.mul(U32.mul(v0, v1), v2), v3), v4)))
      == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(pf, tf,
      U32.to_nat(U32.mul(U32.mul(U32.mul(U32.mul(v0, v1), v2), v3), v4)),
      Equal.sym(Nat,
        U32.to_nat(U32.mul(U32.mul(U32.mul(U32.mul(v0, v1), v2), v3), v4)),
        tf, ep), hp)
  +epf : {KU.pfct_prod(w, S) == pf : Nat} = {==}
  NatProof.Nat.is_le_eq_l(
    U32.to_nat(U32.mul(U32.mul(U32.mul(U32.mul(v0, v1), v2), v3), v4)),
    pf, KU.pfct_prod(w, S),
    Equal.sym(Nat, KU.pfct_prod(w, S), pf, epf), eg)

# The per-position reference factors multiply to at most the product of the
# five code factors.
def KU.pfct_prod_le_p5(+w: +List<Nat>, +S: +List<+List<Nat>>,
    +hw: {KU.word5_ok(w) == True{} : Bool},
    +hS: {KU.all_lt32(S) == True{} : Bool}) ->
  {Nat.is_le(KU.pfct_prod(w, S),
     U32.to_nat(
       U32.mul(U32.mul(U32.mul(U32.mul(
         KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
         KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
         KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
         KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
         KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)))))
     == True{} : Bool}:
  +hl0 = KU.nth_lt32_word5(w, 0n, hw)
  +hl1 = KU.nth_lt32_word5(w, 1n, hw)
  +hl2 = KU.nth_lt32_word5(w, 2n, hw)
  +hl3 = KU.nth_lt32_word5(w, 3n, hw)
  +hl4 = KU.nth_lt32_word5(w, 4n, hw)
  +hf0 = KU.pfct_le_fct(0n, KU.nth(0n, w), KU.cls_of(w, 0n), S, hl0, hS)
  +hf1 = KU.pfct_le_fct(1n, KU.nth(1n, w), KU.cls_of(w, 1n), S, hl1, hS)
  +hf2 = KU.pfct_le_fct(2n, KU.nth(2n, w), KU.cls_of(w, 2n), S, hl2, hS)
  +hf3 = KU.pfct_le_fct(3n, KU.nth(3n, w), KU.cls_of(w, 3n), S, hl3, hS)
  +hf4 = KU.pfct_le_fct(4n, KU.nth(4n, w), KU.cls_of(w, 4n), S, hl4, hS)
  +z0 = KU.fctm_zf2(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S))
  +z1 = KU.fctm_zf2(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))
  +z2 = KU.fctm_zf2(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))
  +z3 = KU.fctm_zf2(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))
  +z4 = KU.fctm_zf2(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S))
  KU.pfct_prod_le_p5_assembly(w, S,
    KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
    KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S)),
    KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S)),
    KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S)),
    KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)),
    hf0, hf1, hf2, hf3, hf4, z0, z1, z2, z3, z4)

# `c` below both arguments is below their minimum.
def KU.le_min(+c: Nat, +a: Nat, +b: Nat,
    +hca: {Nat.is_le(c, a) == True{} : Bool},
    +hcb: {Nat.is_le(c, b) == True{} : Bool}) ->
  {Nat.is_le(c, Nat.min(a, b)) == True{} : Bool}:
  match c a b:
    case 0n +a +b:
      NatProof.Nat.is_le_zero_l(Nat.min(a, b))
    case 1n+cp 0n +b:
      Empty.absurd({Nat.is_le(1n+cp, Nat.min(0n, b)) == True{} : Bool},
        Logic.Proof.false_ne_true(hca))
    case 1n+cp 1n+ap 0n:
      Empty.absurd({Nat.is_le(1n+cp, Nat.min(1n+ap, 0n)) == True{} : Bool},
        Logic.Proof.false_ne_true(hcb))
    case 1n+cp 1n+ap 1n+bp:
      NatProof.Nat.is_le_succ(cp, Nat.min(ap, bp),
        KU.le_min(cp, ap, bp, hca, hcb))

# The reference class count is below the product of the five code factors.
def KU.classes_le_p5(+w: +List<Nat>, +S: +List<+List<Nat>>,
    +hw: {KU.word5_ok(w) == True{} : Bool},
    +hSa: {KU.all_lt32(S) == True{} : Bool},
    +hSl: {KU.all_len5(S) == True{} : Bool}) ->
  {Nat.is_le(KU.classes(w, S),
     U32.to_nat(
       U32.mul(U32.mul(U32.mul(U32.mul(
         KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
         KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
         KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
         KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
         KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)))))
     == True{} : Bool}:
  +hp = KU.classes_le_pfct_prod(w, S, KU.word5_len(w, hw), hSl)
  +hq = KU.pfct_prod_le_p5(w, S, hw, hSa)
  NatProof.Nat.is_le_trans(KU.classes(w, S), KU.pfct_prod(w, S),
    U32.to_nat(
      U32.mul(U32.mul(U32.mul(U32.mul(
        KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
        KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)))),
    hp, hq)

# The reference class count is below `min(min(product, k), 243)`.
def KU.classes_le_prod_min(+w: +List<Nat>, +S: +List<+List<Nat>>, +k: U32,
    +hw: {KU.word5_ok(w) == True{} : Bool},
    +hSa: {KU.all_lt32(S) == True{} : Bool},
    +hSl: {KU.all_len5(S) == True{} : Bool},
    +hk: {Nat.is_le(List.length(&2, +List<Nat>, S), U32.to_nat(k)) == True{}
         : Bool}) ->
  {Nat.is_le(KU.classes(w, S),
     Nat.min(Nat.min(
       U32.to_nat(
         U32.mul(U32.mul(U32.mul(U32.mul(
           KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
           KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
           KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
           KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
           KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)))),
       U32.to_nat(k)), 243n)) == True{} : Bool}:
  +h5 = KU.classes_le_p5(w, S, hw, hSa, hSl)
  +hlen = KU.classes_le_len(w, S)
  +hk2 = NatProof.Nat.is_le_trans(KU.classes(w, S),
    List.length(&2, +List<Nat>, S), U32.to_nat(k), hlen, hk)
  +hm1 = KU.le_min(KU.classes(w, S),
    U32.to_nat(
      U32.mul(U32.mul(U32.mul(U32.mul(
        KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
        KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)))),
    U32.to_nat(k), h5, hk2)
  +h243 = KU.classes_le_243(w, S, KU.word5_len(w, hw))
  KU.le_min(KU.classes(w, S),
    Nat.min(
      U32.to_nat(
        U32.mul(U32.mul(U32.mul(U32.mul(
          KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
          KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)))),
      U32.to_nat(k)), 243n, hm1, h243)

# The minimum is the left argument when it is smaller.
def KU.nat_min_eq_l_of_lt(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.min(a, b) == a : Nat}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.min(0n, 0n) == 0n : Nat},
        Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.min(1n+ap, 0n) == 1n+ap : Nat},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(ap, bp), ap,
        KU.nat_min_eq_l_of_lt(ap, bp, h))

# The minimum is the right argument when the left is not smaller.
def KU.nat_min_eq_r_of_not_lt(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == False{} : Bool}) ->
  {Nat.min(a, b) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      Empty.absurd({Nat.min(0n, 1n+bp) == 1n+bp : Nat},
        Logic.Proof.true_ne_false(h))
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(ap, bp), bp,
        KU.nat_min_eq_r_of_not_lt(ap, bp, h))

# `U32.min` picks the left argument when its comparison is true.
def KU.u32_min_true(+a: U32, +b: U32, q: Bool,
    +eu: {q == U32.is_lt(a, b) : Bool},
    +hq: {q == True{} : Bool}) ->
  {U32.min(a, b) == a : U32}:
  match a b:
    case U32{+x} U32{+y}:
      +h : {U32.is_lt(U32{x}, U32{y}) == True{} : Bool} =
        Equal.trans(Bool, U32.is_lt(U32{x}, U32{y}), q, True{},
          Equal.sym(Bool, q, U32.is_lt(U32{x}, U32{y}), eu), hq)
      Equal.trans(U32, U32.min(U32{x}, U32{y}),
        Bool.pick(U32, True{}, U32{x}, U32{y}), U32{x},
        Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32{x}, U32{y}),
          U32.is_lt(U32{x}, U32{y}), True{}, h), {==})

# `U32.min` picks the right argument when its comparison is false.
def KU.u32_min_false(+a: U32, +b: U32, q: Bool,
    +eu: {q == U32.is_lt(a, b) : Bool},
    +hq: {q == False{} : Bool}) ->
  {U32.min(a, b) == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      +h : {U32.is_lt(U32{x}, U32{y}) == False{} : Bool} =
        Equal.trans(Bool, U32.is_lt(U32{x}, U32{y}), q, False{},
          Equal.sym(Bool, q, U32.is_lt(U32{x}, U32{y}), eu), hq)
      Equal.trans(U32, U32.min(U32{x}, U32{y}),
        Bool.pick(U32, False{}, U32{x}, U32{y}), U32{y},
        Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32{x}, U32{y}),
          U32.is_lt(U32{x}, U32{y}), False{}, h), {==})

def KU.u32_min_nat_q(+a: U32, +b: U32, q: Bool,
    +eu: {q == U32.is_lt(a, b) : Bool},
    +en: {q == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}) ->
  {U32.to_nat(U32.min(a, b))
   == Nat.min(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match q:
    case True{}:
      +hlt : {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), q, True{},
          Equal.sym(Bool, q, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), en), {==})
      +hm = KU.nat_min_eq_l_of_lt(U32.to_nat(a), U32.to_nat(b), hlt)
      +em = KU.u32_min_true(a, b, q, eu, {==})
      Equal.trans(Nat, U32.to_nat(U32.min(a, b)), U32.to_nat(a),
        Nat.min(U32.to_nat(a), U32.to_nat(b)),
        Equal.cong(U32, Nat, U32.to_nat, U32.min(a, b), a, em),
        Equal.sym(Nat, Nat.min(U32.to_nat(a), U32.to_nat(b)),
          U32.to_nat(a), hm))
    case False{}:
      +hlt : {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), q, False{},
          Equal.sym(Bool, q, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), en), {==})
      +hm = KU.nat_min_eq_r_of_not_lt(U32.to_nat(a), U32.to_nat(b), hlt)
      +em = KU.u32_min_false(a, b, q, eu, {==})
      Equal.trans(Nat, U32.to_nat(U32.min(a, b)), U32.to_nat(b),
        Nat.min(U32.to_nat(a), U32.to_nat(b)),
        Equal.cong(U32, Nat, U32.to_nat, U32.min(a, b), b, em),
        Equal.sym(Nat, Nat.min(U32.to_nat(a), U32.to_nat(b)),
          U32.to_nat(b), hm))

# `U32.min` agrees with `Nat.min` through `to_nat`.
def KU.u32_min_nat(+a: U32, +b: U32) ->
  {U32.to_nat(U32.min(a, b))
   == Nat.min(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  KU.u32_min_nat_q(a, b, U32.is_lt(a, b), {==}, FU.FU.u32_is_lt_nat(a, b))

def KU.min_cong(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat,
    +ea: {a1 == a2 : Nat}, +eb: {b1 == b2 : Nat}) ->
  {Nat.min(a1, b1) == Nat.min(a2, b2) : Nat}:
  Equal.trans(Nat, Nat.min(a1, b1), Nat.min(a2, b1), Nat.min(a2, b2),
    Equal.cong(Nat, Nat, z => Nat.min(z, b1), a1, a2, ea),
    Equal.cong(Nat, Nat, z => Nat.min(a2, z), b1, b2, eb))

# The reference class count is below the value `k_upper` writes to its cell.
def KU.classes_le_code_min(+w: +List<Nat>, +S: +List<+List<Nat>>, +k: U32,
    +hw: {KU.word5_ok(w) == True{} : Bool},
    +hSa: {KU.all_lt32(S) == True{} : Bool},
    +hSl: {KU.all_len5(S) == True{} : Bool},
    +hk: {Nat.is_le(List.length(&2, +List<Nat>, S), U32.to_nat(k)) == True{}
         : Bool}) ->
  {Nat.is_le(KU.classes(w, S),
     U32.to_nat(U32.min(U32.min(
       U32.mul(U32.mul(U32.mul(U32.mul(
         KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
         KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
         KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
         KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
         KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S))),
       k), 243))) == True{} : Bool}:
  +h5 = KU.classes_le_p5(w, S, hw, hSa, hSl)
  +hlen = KU.classes_le_len(w, S)
  +hk2 = NatProof.Nat.is_le_trans(KU.classes(w, S),
    List.length(&2, +List<Nat>, S), U32.to_nat(k), hlen, hk)
  +hm1 = KU.le_min(KU.classes(w, S),
    U32.to_nat(
      U32.mul(U32.mul(U32.mul(U32.mul(
        KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
        KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)))),
    U32.to_nat(k), h5, hk2)
  +h243 = KU.classes_le_243(w, S, KU.word5_len(w, hw))
  +hm : {Nat.is_le(KU.classes(w, S),
      Nat.min(Nat.min(
        U32.to_nat(
          U32.mul(U32.mul(U32.mul(U32.mul(
            KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
            KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
            KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
            KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
            KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)))),
        U32.to_nat(k)), 243n)) == True{} : Bool} =
    KU.classes_le_prod_min(w, S, k, hw, hSa, hSl, hk)
  +e1 = KU.u32_min_nat(
    U32.mul(U32.mul(U32.mul(U32.mul(
      KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
      KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
      KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
      KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
      KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S))),
    k)
  +e2 = KU.u32_min_nat(
    U32.min(
      U32.mul(U32.mul(U32.mul(U32.mul(
        KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
        KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S))),
      k),
    243)
  +e243 : {U32.to_nat(243) == 243n : Nat} = {==}
  +eb : {Nat.min(U32.to_nat(U32.min(
        U32.mul(U32.mul(U32.mul(U32.mul(
          KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
          KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S))),
        k)), U32.to_nat(243))
      == Nat.min(Nat.min(
        U32.to_nat(
          U32.mul(U32.mul(U32.mul(U32.mul(
            KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
            KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
            KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
            KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
            KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)))),
        U32.to_nat(k)), 243n) : Nat} =
    KU.min_cong(U32.to_nat(U32.min(
        U32.mul(U32.mul(U32.mul(U32.mul(
          KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
          KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S))),
        k)),
      Nat.min(
        U32.to_nat(
          U32.mul(U32.mul(U32.mul(U32.mul(
            KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
            KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
            KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
            KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
            KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)))),
        U32.to_nat(k)),
      U32.to_nat(243), 243n, e1, e243)
  +efull = Equal.trans(Nat,
    U32.to_nat(U32.min(U32.min(
      U32.mul(U32.mul(U32.mul(U32.mul(
        KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
        KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S))),
      k), 243)),
    Nat.min(U32.to_nat(U32.min(
      U32.mul(U32.mul(U32.mul(U32.mul(
        KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
        KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S))),
      k)), U32.to_nat(243)),
    Nat.min(Nat.min(
      U32.to_nat(
        U32.mul(U32.mul(U32.mul(U32.mul(
          KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
          KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)))),
      U32.to_nat(k)), 243n),
    e2, eb)
  NatProof.Nat.is_le_eq_r(KU.classes(w, S),
    Nat.min(Nat.min(
      U32.to_nat(
        U32.mul(U32.mul(U32.mul(U32.mul(
          KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
          KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)))),
      U32.to_nat(k)), 243n),
    U32.to_nat(U32.min(U32.min(
      U32.mul(U32.mul(U32.mul(U32.mul(
        KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
        KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S))),
      k), 243)),
    Equal.sym(Nat,
      U32.to_nat(U32.min(U32.min(
        U32.mul(U32.mul(U32.mul(U32.mul(
          KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
          KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S))),
        k), 243)),
      Nat.min(Nat.min(
        U32.to_nat(
          U32.mul(U32.mul(U32.mul(U32.mul(
            KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),KU.prof_bu(S),KU.prof_cd(S)),
            KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),KU.prof_bu(S),KU.prof_cd(S))),
            KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),KU.prof_bu(S),KU.prof_cd(S))),
            KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),KU.prof_bu(S),KU.prof_cd(S))),
            KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),KU.prof_bu(S),KU.prof_cd(S)))),
        U32.to_nat(k)), 243n), efull),
    hm)

# ---------------------------------------------------------------------------
# Section 6: Bitwise algebra for the profile accumulators
# ---------------------------------------------------------------------------
#
# The reference profiles fold with `and`/`or`, while `kup` updates one
# accumulator at a time, so the append lemmas below need commutativity and
# associativity of the 32-bit operations. They are proven pointwise on words.

def KU.b_and_comm(a: Bool, b: Bool) ->
  {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def KU.b_and_assoc(a: Bool, b: Bool, c: Bool) ->
  {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def KU.b_or_comm(a: Bool, b: Bool) ->
  {Bool.or(a, b) == Bool.or(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def KU.b_or_assoc(a: Bool, b: Bool, c: Bool) ->
  {Bool.or(Bool.or(a, b), c) == Bool.or(a, Bool.or(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def KU.w_and_comm(+m: Nat, +a: Word(m), +b: Word(m)) ->
  {Word.and(m, a, b) == Word.and(m, b, a) : Word(m)}:
  match m:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          Equal.trans(Word(1n+p),
            WCon{Bool.and(ab, bb), Word.and(p, at, bt)},
            WCon{Bool.and(bb, ab), Word.and(p, at, bt)},
            WCon{Bool.and(bb, ab), Word.and(p, bt, at)},
            Equal.cong(Bool, Word(1n+p),
              x => WCon{x, Word.and(p, at, bt)},
              Bool.and(ab, bb), Bool.and(bb, ab), KU.b_and_comm(ab, bb)),
            Equal.cong(Word(p), Word(1n+p),
              x => WCon{Bool.and(bb, ab), x},
              Word.and(p, at, bt), Word.and(p, bt, at),
              KU.w_and_comm(p, at, bt)))

def KU.w_and_assoc(+m: Nat, +a: Word(m), +b: Word(m), +c: Word(m)) ->
  {Word.and(m, Word.and(m, a, b), c)
   == Word.and(m, a, Word.and(m, b, c)) : Word(m)}:
  match m:
    case 0n:
      match a b c:
        case WNil{} WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b c:
        case WCon{+ab, +at} WCon{+bb, +bt} WCon{+cb, +ct}:
          Equal.trans(Word(1n+p),
            WCon{Bool.and(Bool.and(ab, bb), cb),
                 Word.and(p, Word.and(p, at, bt), ct)},
            WCon{Bool.and(ab, Bool.and(bb, cb)),
                 Word.and(p, Word.and(p, at, bt), ct)},
            WCon{Bool.and(ab, Bool.and(bb, cb)),
                 Word.and(p, at, Word.and(p, bt, ct))},
            Equal.cong(Bool, Word(1n+p),
              x => WCon{x, Word.and(p, Word.and(p, at, bt), ct)},
              Bool.and(Bool.and(ab, bb), cb), Bool.and(ab, Bool.and(bb, cb)),
              KU.b_and_assoc(ab, bb, cb)),
            Equal.cong(Word(p), Word(1n+p),
              x => WCon{Bool.and(ab, Bool.and(bb, cb)), x},
              Word.and(p, Word.and(p, at, bt), ct),
              Word.and(p, at, Word.and(p, bt, ct)),
              KU.w_and_assoc(p, at, bt, ct)))

def KU.w_or_comm(+m: Nat, +a: Word(m), +b: Word(m)) ->
  {Word.or(m, a, b) == Word.or(m, b, a) : Word(m)}:
  match m:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          Equal.trans(Word(1n+p),
            WCon{Bool.or(ab, bb), Word.or(p, at, bt)},
            WCon{Bool.or(bb, ab), Word.or(p, at, bt)},
            WCon{Bool.or(bb, ab), Word.or(p, bt, at)},
            Equal.cong(Bool, Word(1n+p),
              x => WCon{x, Word.or(p, at, bt)},
              Bool.or(ab, bb), Bool.or(bb, ab), KU.b_or_comm(ab, bb)),
            Equal.cong(Word(p), Word(1n+p),
              x => WCon{Bool.or(bb, ab), x},
              Word.or(p, at, bt), Word.or(p, bt, at),
              KU.w_or_comm(p, at, bt)))

def KU.w_or_assoc(+m: Nat, +a: Word(m), +b: Word(m), +c: Word(m)) ->
  {Word.or(m, Word.or(m, a, b), c)
   == Word.or(m, a, Word.or(m, b, c)) : Word(m)}:
  match m:
    case 0n:
      match a b c:
        case WNil{} WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b c:
        case WCon{+ab, +at} WCon{+bb, +bt} WCon{+cb, +ct}:
          Equal.trans(Word(1n+p),
            WCon{Bool.or(Bool.or(ab, bb), cb),
                 Word.or(p, Word.or(p, at, bt), ct)},
            WCon{Bool.or(ab, Bool.or(bb, cb)),
                 Word.or(p, Word.or(p, at, bt), ct)},
            WCon{Bool.or(ab, Bool.or(bb, cb)),
                 Word.or(p, at, Word.or(p, bt, ct))},
            Equal.cong(Bool, Word(1n+p),
              x => WCon{x, Word.or(p, Word.or(p, at, bt), ct)},
              Bool.or(Bool.or(ab, bb), cb), Bool.or(ab, Bool.or(bb, cb)),
              KU.b_or_assoc(ab, bb, cb)),
            Equal.cong(Word(p), Word(1n+p),
              x => WCon{Bool.or(ab, Bool.or(bb, cb)), x},
              Word.or(p, Word.or(p, at, bt), ct),
              Word.or(p, at, Word.or(p, bt, ct)),
              KU.w_or_assoc(p, at, bt, ct)))

def KU.u32_and_comm(+a: U32, +b: U32) ->
  {U32.and(a, b) == U32.and(b, a) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.and(32n, wa, wb), Word.and(32n, wb, wa),
        KU.w_and_comm(32n, wa, wb))

def KU.u32_and_assoc(+a: U32, +b: U32, +c: U32) ->
  {U32.and(U32.and(a, b), c) == U32.and(a, U32.and(b, c)) : U32}:
  match a b c:
    case U32{+wa} U32{+wb} U32{+wc}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.and(32n, Word.and(32n, wa, wb), wc),
        Word.and(32n, wa, Word.and(32n, wb, wc)),
        KU.w_and_assoc(32n, wa, wb, wc))

def KU.u32_or_comm(+a: U32, +b: U32) ->
  {U32.or(a, b) == U32.or(b, a) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.or(32n, wa, wb), Word.or(32n, wb, wa),
        KU.w_or_comm(32n, wa, wb))

def KU.u32_or_assoc(+a: U32, +b: U32, +c: U32) ->
  {U32.or(U32.or(a, b), c) == U32.or(a, U32.or(b, c)) : U32}:
  match a b c:
    case U32{+wa} U32{+wb} U32{+wc}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.or(32n, Word.or(32n, wa, wb), wc),
        Word.or(32n, wa, Word.or(32n, wb, wc)),
        KU.w_or_assoc(32n, wa, wb, wc))

# ---------------------------------------------------------------------------
# Section 7: The scan state and its pure reference value
# ---------------------------------------------------------------------------

# An entry of the candidate scan: the id stored in the set cell and the word
# that id names (its five letters).
type KU.Entry is Data:
  Ent{id: U32, w: +List<Nat>}

def KU.eid(+e: KU.Entry) -> U32:
  match e:
    case Ent{u, _}:
      u

def KU.ew(+e: KU.Entry) -> +List<Nat>:
  match e:
    case Ent{_, +w}:
      w

# Words of an entry list, in scan order.
def KU.ewords(+es: +List<KU.Entry>) -> +List<+List<Nat>>:
  match es:
    case Nil{}:
      Nil{}
    case Con{+e, +t}:
      KU.ew(e) <> KU.ewords(t)

def KU.elent(+es: +List<KU.Entry>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{_, +t}:
      1n+KU.elent(t)

def KU.lenw(+ws: +List<+List<Nat>>) -> Nat:
  match ws:
    case Nil{}:
      0n
    case Con{_, +t}:
      1n+KU.lenw(t)

# The set cell and the three table cells of one remaining candidate, followed
# by the rest of the scan.
def KU.TblSeg(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32,
    +es: +List<KU.Entry>) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{+e, +t1}:
      +u = KU.eid(e)
      +w = KU.ew(e)
      +oa = U32.add(G.off_cat(c, gg), U32.mul(5, u))
      Arr.Arr.DPair<
        {EV.EV.vget(t, pos) == u : U32},
        Arr.Arr.DPair<
          {EV.EV.vget(t, U32.add(G.off_cmask(c, gg), u)) == KU.mask_of(w) : U32},
          Arr.Arr.DPair<
            {EV.EV.vget(t, U32.add(G.off_cdup(c, gg), u)) == KU.dup_of(w) : U32},
            Arr.Arr.DPair<
              {EV.EV.vget(t, oa) == KU.nbit(KU.nth(0n, w)) : U32},
              Arr.Arr.DPair<
                {EV.EV.vget(t, U32.add(oa, 1)) == KU.nbit(KU.nth(1n, w)) : U32},
                Arr.Arr.DPair<
                  {EV.EV.vget(t, U32.add(oa, 2)) == KU.nbit(KU.nth(2n, w)) : U32},
                  Arr.Arr.DPair<
                    {EV.EV.vget(t, U32.add(oa, 3)) == KU.nbit(KU.nth(3n, w)) : U32},
                    Arr.Arr.DPair<
                      {EV.EV.vget(t, U32.add(oa, 4)) == KU.nbit(KU.nth(4n, w)) : U32},
                      Arr.Arr.DPair<
                        {KU.word5_ok(w) == True{} : Bool},
                        KU.TblSeg(t, U32.inc(pos), c, gg, t1)>>>>>>>>>

# The 21 mutable U32 fields of `kup`.
type KU.St is Data:
  St{cand: U32, m: U32, dup: U32, cm: U32, ca: U32, cd: U32,
     a0: U32, a1: U32, a2: U32, a3: U32, a4: U32,
     e0: U32, e1: U32, e2: U32, e3: U32, e4: U32,
     d0: U32, d1: U32, d2: U32, d3: U32, d4: U32}

# The 18 profile fields, the part the reference profiles describe.
type KU.Pr is Data:
  Pr{cm: U32, ca: U32, cd: U32,
     a0: U32, a1: U32, a2: U32, a3: U32, a4: U32,
     e0: U32, e1: U32, e2: U32, e3: U32, e4: U32,
     d0: U32, d1: U32, d2: U32, d3: U32, d4: U32}

def KU.prj(s: KU.St) -> KU.Pr:
  match s:
    case St{cand, m, dup, +cm, +ca, +cd, +a0, +a1, +a2, +a3, +a4,
            +e0, +e1, +e2, +e3, +e4, +d0, +d1, +d2, +d3, +d4}:
      Pr{cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
         d0, d1, d2, d3, d4}

def KU.kupS(+fuel: Nat, +ph: U32, +j: U32, +o: U32, +k: U32, +c: U32,
    +gg: U32, s: KU.St, p: Array<U32> & U32) -> Array<U32>:
  match s:
    case St{+cand, +m, +dup, +cm, +ca, +cd, +a0, +a1, +a2, +a3, +a4,
            +e0, +e1, +e2, +e3, +e4, +d0, +d1, +d2, +d3, +d4}:
      K.kup(fuel, ph, j, o, k, cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4, c, gg, p)

# Or-union of the candidate masks.
def KU.prof_cm(+S: +List<+List<Nat>>) -> U32:
  match S:
    case Nil{}:
      0
    case Con{+s, +t}:
      U32.or(KU.prof_cm(t), KU.mask_of(s))

# The pure profile record of a processed candidate list.
def KU.PrOf(+S: +List<+List<Nat>>) -> KU.Pr:
  Pr{KU.prof_cm(S), KU.prof_ci(S), KU.prof_cd(S),
     KU.prof_a(0n, S), KU.prof_a(1n, S), KU.prof_a(2n, S),
     KU.prof_a(3n, S), KU.prof_a(4n, S),
     KU.prof_e(0n, S), KU.prof_e(1n, S), KU.prof_e(2n, S),
     KU.prof_e(3n, S), KU.prof_e(4n, S),
     KU.prof_d(0n, S), KU.prof_d(1n, S), KU.prof_d(2n, S),
     KU.prof_d(3n, S), KU.prof_d(4n, S)}

# The expected profile record in each phase. `P` is the processed prefix and
# `Q = P <> [w]` is the prefix extended by the candidate being read.
def KU.PrScan(+ph: U32, +P: +List<+List<Nat>>, +Q: +List<+List<Nat>>) -> KU.Pr:
  match ph:
    case 3:
      Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(P),
         KU.prof_a(0n, P), KU.prof_a(1n, P), KU.prof_a(2n, P),
         KU.prof_a(3n, P), KU.prof_a(4n, P),
         KU.prof_e(0n, P), KU.prof_e(1n, P), KU.prof_e(2n, P),
         KU.prof_e(3n, P), KU.prof_e(4n, P),
         KU.prof_d(0n, P), KU.prof_d(1n, P), KU.prof_d(2n, P),
         KU.prof_d(3n, P), KU.prof_d(4n, P)}
    case 4:
      Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q),
         KU.prof_a(0n, P), KU.prof_a(1n, P), KU.prof_a(2n, P),
         KU.prof_a(3n, P), KU.prof_a(4n, P),
         KU.prof_e(0n, P), KU.prof_e(1n, P), KU.prof_e(2n, P),
         KU.prof_e(3n, P), KU.prof_e(4n, P),
         KU.prof_d(0n, P), KU.prof_d(1n, P), KU.prof_d(2n, P),
         KU.prof_d(3n, P), KU.prof_d(4n, P)}
    case 5:
      Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q),
         KU.prof_a(0n, Q), KU.prof_a(1n, P), KU.prof_a(2n, P),
         KU.prof_a(3n, P), KU.prof_a(4n, P),
         KU.prof_e(0n, Q), KU.prof_e(1n, P), KU.prof_e(2n, P),
         KU.prof_e(3n, P), KU.prof_e(4n, P),
         KU.prof_d(0n, Q), KU.prof_d(1n, P), KU.prof_d(2n, P),
         KU.prof_d(3n, P), KU.prof_d(4n, P)}
    case 6:
      Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q),
         KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, P),
         KU.prof_a(3n, P), KU.prof_a(4n, P),
         KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, P),
         KU.prof_e(3n, P), KU.prof_e(4n, P),
         KU.prof_d(0n, Q), KU.prof_d(1n, Q), KU.prof_d(2n, P),
         KU.prof_d(3n, P), KU.prof_d(4n, P)}
    case 7:
      Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q),
         KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q),
         KU.prof_a(3n, P), KU.prof_a(4n, P),
         KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q),
         KU.prof_e(3n, P), KU.prof_e(4n, P),
         KU.prof_d(0n, Q), KU.prof_d(1n, Q), KU.prof_d(2n, Q),
         KU.prof_d(3n, P), KU.prof_d(4n, P)}
    case 8:
      Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q),
         KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q),
         KU.prof_a(3n, Q), KU.prof_a(4n, P),
         KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q),
         KU.prof_e(3n, Q), KU.prof_e(4n, P),
         KU.prof_d(0n, Q), KU.prof_d(1n, Q), KU.prof_d(2n, Q),
         KU.prof_d(3n, Q), KU.prof_d(4n, P)}
    case _:
      KU.PrOf(P)

# ---------------------------------------------------------------------------
# Section 8: Appending one candidate to a reference profile
# ---------------------------------------------------------------------------

def KU.or_swap3(+A: U32, +B: U32, +C: U32) ->
  {U32.or(U32.or(A, C), B) == U32.or(U32.or(A, B), C) : U32}:
  Equal.trans(U32, U32.or(U32.or(A, C), B), U32.or(A, U32.or(C, B)),
    U32.or(U32.or(A, B), C),
    KU.u32_or_assoc(A, C, B),
    Equal.trans(U32, U32.or(A, U32.or(C, B)), U32.or(A, U32.or(B, C)),
      U32.or(U32.or(A, B), C),
      Equal.cong(U32, U32, z => U32.or(A, z),
        U32.or(C, B), U32.or(B, C), KU.u32_or_comm(C, B)),
      Equal.sym(U32, U32.or(U32.or(A, B), C),
        U32.or(A, U32.or(B, C)), KU.u32_or_assoc(A, B, C))))

def KU.and_swap3(+A: U32, +B: U32, +C: U32) ->
  {U32.and(U32.and(A, C), B) == U32.and(U32.and(A, B), C) : U32}:
  Equal.trans(U32, U32.and(U32.and(A, C), B), U32.and(A, U32.and(C, B)),
    U32.and(U32.and(A, B), C),
    KU.u32_and_assoc(A, C, B),
    Equal.trans(U32, U32.and(A, U32.and(C, B)), U32.and(A, U32.and(B, C)),
      U32.and(U32.and(A, B), C),
      Equal.cong(U32, U32, z => U32.and(A, z),
        U32.and(C, B), U32.and(B, C), KU.u32_and_comm(C, B)),
      Equal.sym(U32, U32.and(U32.and(A, B), C),
        U32.and(A, U32.and(B, C)), KU.u32_and_assoc(A, B, C))))

def KU.prof_a_snoc(+i: Nat, +S: +List<+List<Nat>>, +w: +List<Nat>) ->
  {KU.prof_a(i, List.append(&2, +List<Nat>, S, w <> Nil{}))
   == U32.or(KU.prof_a(i, S), KU.nbit(KU.nth(i, w))) : U32}:
  match S:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +A : U32 = KU.prof_a(i, t)
      +B : U32 = KU.nbit(KU.nth(i, h))
      +C : U32 = KU.nbit(KU.nth(i, w))
      +ih : {KU.prof_a(i, List.append(&2, +List<Nat>, t, w <> Nil{}))
             == U32.or(A, C) : U32} = KU.prof_a_snoc(i, t, w)
      Equal.trans(U32,
        U32.or(KU.prof_a(i, List.append(&2, +List<Nat>, t, w <> Nil{})), B),
        U32.or(U32.or(A, C), B),
        U32.or(U32.or(A, B), C),
        Equal.cong(U32, U32, z => U32.or(z, B),
          KU.prof_a(i, List.append(&2, +List<Nat>, t, w <> Nil{})),
          U32.or(A, C), ih),
        KU.or_swap3(A, B, C))

def KU.prof_e_snoc(+i: Nat, +S: +List<+List<Nat>>, +w: +List<Nat>) ->
  {KU.prof_e(i, List.append(&2, +List<Nat>, S, w <> Nil{}))
   == U32.or(KU.prof_e(i, S),
        U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(i, w)), K.maxu())))
   : U32}:
  match S:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +A : U32 = KU.prof_e(i, t)
      +B : U32 = U32.and(KU.mask_of(h),
        U32.xor(KU.nbit(KU.nth(i, h)), K.maxu()))
      +C : U32 = U32.and(KU.mask_of(w),
        U32.xor(KU.nbit(KU.nth(i, w)), K.maxu()))
      +ih : {KU.prof_e(i, List.append(&2, +List<Nat>, t, w <> Nil{}))
             == U32.or(A, C) : U32} = KU.prof_e_snoc(i, t, w)
      Equal.trans(U32,
        U32.or(KU.prof_e(i, List.append(&2, +List<Nat>, t, w <> Nil{})), B),
        U32.or(U32.or(A, C), B),
        U32.or(U32.or(A, B), C),
        Equal.cong(U32, U32, z => U32.or(z, B),
          KU.prof_e(i, List.append(&2, +List<Nat>, t, w <> Nil{})),
          U32.or(A, C), ih),
        KU.or_swap3(A, B, C))

def KU.prof_d_snoc(+i: Nat, +S: +List<+List<Nat>>, +w: +List<Nat>) ->
  {KU.prof_d(i, List.append(&2, +List<Nat>, S, w <> Nil{}))
   == U32.or(KU.prof_d(i, S),
        U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(i, w)), K.maxu())))
   : U32}:
  match S:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +A : U32 = KU.prof_d(i, t)
      +B : U32 = U32.and(KU.dup_of(h),
        U32.xor(KU.nbit(KU.nth(i, h)), K.maxu()))
      +C : U32 = U32.and(KU.dup_of(w),
        U32.xor(KU.nbit(KU.nth(i, w)), K.maxu()))
      +ih : {KU.prof_d(i, List.append(&2, +List<Nat>, t, w <> Nil{}))
             == U32.or(A, C) : U32} = KU.prof_d_snoc(i, t, w)
      Equal.trans(U32,
        U32.or(KU.prof_d(i, List.append(&2, +List<Nat>, t, w <> Nil{})), B),
        U32.or(U32.or(A, C), B),
        U32.or(U32.or(A, B), C),
        Equal.cong(U32, U32, z => U32.or(z, B),
          KU.prof_d(i, List.append(&2, +List<Nat>, t, w <> Nil{})),
          U32.or(A, C), ih),
        KU.or_swap3(A, B, C))

def KU.prof_cm_snoc(+S: +List<+List<Nat>>, +w: +List<Nat>) ->
  {KU.prof_cm(List.append(&2, +List<Nat>, S, w <> Nil{}))
   == U32.or(KU.prof_cm(S), KU.mask_of(w)) : U32}:
  match S:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +A : U32 = KU.prof_cm(t)
      +B : U32 = KU.mask_of(h)
      +C : U32 = KU.mask_of(w)
      +ih : {KU.prof_cm(List.append(&2, +List<Nat>, t, w <> Nil{}))
             == U32.or(A, C) : U32} = KU.prof_cm_snoc(t, w)
      Equal.trans(U32,
        U32.or(KU.prof_cm(List.append(&2, +List<Nat>, t, w <> Nil{})), B),
        U32.or(U32.or(A, C), B),
        U32.or(U32.or(A, B), C),
        Equal.cong(U32, U32, z => U32.or(z, B),
          KU.prof_cm(List.append(&2, +List<Nat>, t, w <> Nil{})),
          U32.or(A, C), ih),
        KU.or_swap3(A, B, C))

def KU.prof_ci_snoc(+S: +List<+List<Nat>>, +w: +List<Nat>) ->
  {KU.prof_ci(List.append(&2, +List<Nat>, S, w <> Nil{}))
   == U32.and(KU.prof_ci(S), KU.mask_of(w)) : U32}:
  match S:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +A : U32 = KU.prof_ci(t)
      +B : U32 = KU.mask_of(h)
      +C : U32 = KU.mask_of(w)
      +ih : {KU.prof_ci(List.append(&2, +List<Nat>, t, w <> Nil{}))
             == U32.and(A, C) : U32} = KU.prof_ci_snoc(t, w)
      Equal.trans(U32,
        U32.and(KU.prof_ci(List.append(&2, +List<Nat>, t, w <> Nil{})), B),
        U32.and(U32.and(A, C), B),
        U32.and(U32.and(A, B), C),
        Equal.cong(U32, U32, z => U32.and(z, B),
          KU.prof_ci(List.append(&2, +List<Nat>, t, w <> Nil{})),
          U32.and(A, C), ih),
        KU.and_swap3(A, B, C))

def KU.prof_cd_snoc(+S: +List<+List<Nat>>, +w: +List<Nat>) ->
  {KU.prof_cd(List.append(&2, +List<Nat>, S, w <> Nil{}))
   == U32.or(KU.prof_cd(S), KU.dup_of(w)) : U32}:
  match S:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +A : U32 = KU.prof_cd(t)
      +B : U32 = KU.dup_of(h)
      +C : U32 = KU.dup_of(w)
      +ih : {KU.prof_cd(List.append(&2, +List<Nat>, t, w <> Nil{}))
             == U32.or(A, C) : U32} = KU.prof_cd_snoc(t, w)
      Equal.trans(U32,
        U32.or(KU.prof_cd(List.append(&2, +List<Nat>, t, w <> Nil{})), B),
        U32.or(U32.or(A, C), B),
        U32.or(U32.or(A, B), C),
        Equal.cong(U32, U32, z => U32.or(z, B),
          KU.prof_cd(List.append(&2, +List<Nat>, t, w <> Nil{})),
          U32.or(A, C), ih),
        KU.or_swap3(A, B, C))

# ---------------------------------------------------------------------------
# Section 9: The value `kup` writes to the result cell, as a pure function
# ---------------------------------------------------------------------------

def KU.resPr(pr: KU.Pr, +k: U32) -> U32:
  match pr:
    case Pr{+cm, +ca, +cd, +a0, +a1, +a2, +a3, +a4,
            +e0, +e1, +e2, +e3, +e4, +d0, +d1, +d2, +d3, +d4}:
      +bu = U32.xor(ca, K.maxu())
      U32.min(U32.min(U32.mul(U32.mul(U32.mul(U32.mul(
        KU.fctm(a0, e0, d0, bu, cd),
        KU.fctm(a1, e1, d1, bu, cd)),
        KU.fctm(a2, e2, d2, bu, cd)),
        KU.fctm(a3, e3, d3, bu, cd)),
        KU.fctm(a4, e4, d4, bu, cd)),
        k), 243)

def KU.resOfSt(s: KU.St, +k: U32) -> U32:
  match s:
    case St{cand, m, dup, +cm, +ca, +cd, +a0, +a1, +a2, +a3, +a4,
            +e0, +e1, +e2, +e3, +e4, +d0, +d1, +d2, +d3, +d4}:
      +bu = U32.xor(ca, K.maxu())
      U32.min(U32.min(U32.mul(U32.mul(U32.mul(U32.mul(
        KU.fctm(a0, e0, d0, bu, cd),
        KU.fctm(a1, e1, d1, bu, cd)),
        KU.fctm(a2, e2, d2, bu, cd)),
        KU.fctm(a3, e3, d3, bu, cd)),
        KU.fctm(a4, e4, d4, bu, cd)),
        k), 243)

def KU.resOfSt_eq(+s: KU.St, +k: U32) ->
  {KU.resOfSt(s, k) == KU.resPr(KU.prj(s), k) : U32}:
  match s:
    case St{cand, m, dup, +cm, +ca, +cd, +a0, +a1, +a2, +a3, +a4,
            +e0, +e1, +e2, +e3, +e4, +d0, +d1, +d2, +d3, +d4}:
      {==}

# The same expression in the shape `classes_le_code_min` uses.
def KU.resPrOf(+S: +List<+List<Nat>>, +k: U32) -> U32:
  KU.resPr(KU.PrOf(S), k)

def KU.resPrOf_unfold(+S: +List<+List<Nat>>, +k: U32) ->
  {KU.resPrOf(S, k)
   == U32.min(U32.min(
        U32.mul(U32.mul(U32.mul(U32.mul(
          KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),
            KU.prof_bu(S),KU.prof_cd(S)),
          KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
        k), 243) : U32}:
  {==}

# ---------------------------------------------------------------------------
# Section 10: The result cell lies below the profile region
# ---------------------------------------------------------------------------

def KU.kcell_lt_prof(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(K.kcell(c, gg)), U32.to_nat(G.off_prof(c, gg)))
   == True{} : Bool}:
  +hq : {U32.is_lt(G.off_qgen(c, gg), 1073741824) == True{} : Bool} =
    GL.GL.off_qgen_lt(c, gg, hlay)
  +eK : {U32.to_nat(K.kcell(c, gg))
         == Nat.add(U32.to_nat(G.off_qgen(c, gg)), 727n) : Nat} =
    GL.GL.add_nat(G.off_qgen(c, gg), 727, hq, {==})
  +eP : {U32.to_nat(G.off_prof(c, gg))
         == Nat.add(U32.to_nat(G.off_qgen(c, gg)), 768n) : Nat} =
    GL.GL.off_qgen_nat(c, gg, hlay)
  +hlt : {Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, gg)), 727n),
                   Nat.add(U32.to_nat(G.off_qgen(c, gg)), 768n))
          == True{} : Bool} =
    FT.FT.nat_lt_add_l(727n, 768n, U32.to_nat(G.off_qgen(c, gg)), {==})
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(K.kcell(c, gg)), U32.to_nat(G.off_prof(c, gg))),
    Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, gg)), 727n),
              Nat.add(U32.to_nat(G.off_qgen(c, gg)), 768n)),
    True{},
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(K.kcell(c, gg)), U32.to_nat(G.off_prof(c, gg))),
      Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, gg)), 727n),
                U32.to_nat(G.off_prof(c, gg))),
      Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, gg)), 727n),
                Nat.add(U32.to_nat(G.off_qgen(c, gg)), 768n)),
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(z, U32.to_nat(G.off_prof(c, gg))),
        U32.to_nat(K.kcell(c, gg)),
        Nat.add(U32.to_nat(G.off_qgen(c, gg)), 727n), eK),
      Equal.cong(Nat, Bool,
        y => Nat.is_lt(Nat.add(U32.to_nat(G.off_qgen(c, gg)), 727n), y),
        U32.to_nat(G.off_prof(c, gg)),
        Nat.add(U32.to_nat(G.off_qgen(c, gg)), 768n), eP)),
    hlt)

# A cell `pcell(c, gg, i, q)` is at or above the start of the profile region.
def KU.prof_le_pcell(+c: U32, +gg: U32, +i: U32, +q: U32,
    +hoff: {U32.is_lt(G.off_prof(c, gg), 1073741824) == True{} : Bool},
    +hmul: {U32.is_lt(U32.mul(i, 6), 1073741824) == True{} : Bool},
    +hprev: {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(i, 6)),
                       1073741824) == True{} : Bool},
    +hq: {U32.is_lt(q, 1073741824) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(G.off_prof(c, gg)),
             U32.to_nat(P.pcell(c, gg, i, q))) == True{} : Bool}:
  +e1 : {U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6)))
         == Nat.add(U32.to_nat(G.off_prof(c, gg)),
                    U32.to_nat(U32.mul(i, 6))) : Nat} =
    GL.GL.add_nat(G.off_prof(c, gg), U32.mul(i, 6), hoff, hmul)
  +e2 : {U32.to_nat(P.pcell(c, gg, i, q))
         == Nat.add(U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6))),
                    U32.to_nat(q)) : Nat} =
    GL.GL.add_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6)), q, hprev, hq)
  +e3 : {U32.to_nat(P.pcell(c, gg, i, q))
         == Nat.add(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                            U32.to_nat(U32.mul(i, 6))),
                    U32.to_nat(q)) : Nat} =
    Equal.trans(Nat, U32.to_nat(P.pcell(c, gg, i, q)),
      Nat.add(U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6))),
              U32.to_nat(q)),
      Nat.add(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                      U32.to_nat(U32.mul(i, 6))), U32.to_nat(q)),
      e2,
      Equal.cong(Nat, Nat,
        z => Nat.add(z, U32.to_nat(q)),
        U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6))),
        Nat.add(U32.to_nat(G.off_prof(c, gg)), U32.to_nat(U32.mul(i, 6))),
        e1))
  +e4 : {U32.to_nat(P.pcell(c, gg, i, q))
         == Nat.add(U32.to_nat(G.off_prof(c, gg)),
                    Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q))) : Nat} =
    Equal.trans(Nat, U32.to_nat(P.pcell(c, gg, i, q)),
      Nat.add(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                      U32.to_nat(U32.mul(i, 6))), U32.to_nat(q)),
      Nat.add(U32.to_nat(G.off_prof(c, gg)),
              Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q))),
      e3,
      NatProof.NatPrf.add_assoc(U32.to_nat(G.off_prof(c, gg)),
        U32.to_nat(U32.mul(i, 6)), U32.to_nat(q)))
  +hle : {Nat.is_le(U32.to_nat(G.off_prof(c, gg)),
        Nat.add(U32.to_nat(G.off_prof(c, gg)),
          Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q))))
        == True{} : Bool} =
    FT.FT.nat_le_add_l(U32.to_nat(G.off_prof(c, gg)),
      Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q)))
  NatProof.Nat.is_le_eq_r(U32.to_nat(G.off_prof(c, gg)),
    Nat.add(U32.to_nat(G.off_prof(c, gg)),
      Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q))),
    U32.to_nat(P.pcell(c, gg, i, q)), Equal.sym(Nat,
      U32.to_nat(P.pcell(c, gg, i, q)),
      Nat.add(U32.to_nat(G.off_prof(c, gg)),
        Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q))), e4),
    hle)

# The result cell and every profile cell are different cells.
def KU.kcell_neq_pcell(+c: U32, +gg: U32, +i: U32, +q: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hmul: {U32.is_lt(U32.mul(i, 6), 1073741824) == True{} : Bool},
    +hprev: {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(i, 6)),
                       1073741824) == True{} : Bool},
    +hq: {U32.is_lt(q, 1073741824) == True{} : Bool}) ->
  {U32.is_eq(K.kcell(c, gg), P.pcell(c, gg, i, q)) == False{} : Bool}:
  +hk : {Nat.is_lt(U32.to_nat(K.kcell(c, gg)),
                   U32.to_nat(G.off_prof(c, gg))) == True{} : Bool} =
    KU.kcell_lt_prof(c, gg, hlay)
  +hp : {Nat.is_le(U32.to_nat(G.off_prof(c, gg)),
                   U32.to_nat(P.pcell(c, gg, i, q))) == True{} : Bool} =
    KU.prof_le_pcell(c, gg, i, q, GL.GL.off_prof_lt(c, gg, hlay), hmul,
      hprev, hq)
  +hlt : {Nat.is_lt(U32.to_nat(K.kcell(c, gg)),
                   U32.to_nat(P.pcell(c, gg, i, q))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(K.kcell(c, gg)),
      U32.to_nat(G.off_prof(c, gg)), U32.to_nat(P.pcell(c, gg, i, q)), hk, hp)
  GL.GL.ne_idx(K.kcell(c, gg), P.pcell(c, gg, i, q), hlt)

# ---------------------------------------------------------------------------
# Section 11: lengths, list algebra, and position arithmetic for the scan
# ---------------------------------------------------------------------------

# All 32 bits zero: `u32_zero_from 32` holds trivially.
def KU.wzf_full(+m: Nat, +w: Word(m)) ->
  {Arr.Arr.word_zero_from(m, m, w) == True{} : Bool}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n++mp WCon{+b, +t}:
      KU.wzf_full(mp, t)

def KU.zf_full(+u: U32) ->
  {Arr.Arr.u32_zero_from(32n, u) == True{} : Bool}:
  match u:
    case U32{+w}:
      KU.wzf_full(32n, w)

# A U32 below 2^31 has bits 31 and above zero.
def KU.zf_of_lt(+u: U32,
    +h: {U32.is_lt(u, 2147483648) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(31n, u) == True{} : Bool}:
  +hp : {Arr.Arr.pow2_u32(31n) == 2147483648 : U32} = {==}
  +hlt : {U32.is_lt(u, Arr.Arr.pow2_u32(31n)) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(u, Arr.Arr.pow2_u32(31n)),
      U32.is_lt(u, 2147483648), True{},
      Equal.cong(U32, Bool, z => U32.is_lt(u, z), Arr.Arr.pow2_u32(31n),
        2147483648, hp), h)
  Arr.Arr.u32_zero_from_lt(31n, u, KU.zf_full(u), {==}, hlt)

# `inc u` as a Nat, for a U32 below 2^30.
def KU.inc_nat30(+u: U32,
    +hu: {U32.is_lt(u, 1073741824) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(u)) == Nat.add(1n, U32.to_nat(u)) : Nat}:
  +hu31 : {U32.is_lt(u, 2147483648) == True{} : Bool} =
    GL.GL.lt31_of_lt30(u, hu)
  FT.FT.u32_inc_to_nat(31n, u, {==}, KU.zf_of_lt(u, hu31))

def KU.one_nat() -> {U32.to_nat(1) == 1n : Nat}:
  {==}

# A Nat equality of two U32s below 2^32 is a U32 equality.
def KU.u32_eq_of_nat_eq(+x: U32, +y: U32,
    +h: {U32.to_nat(x) == U32.to_nat(y) : Nat}) -> {x == y : U32}:
  +hi : {Nat.is_eq(U32.to_nat(x), U32.to_nat(y)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(y)),
      Nat.is_eq(U32.to_nat(y), U32.to_nat(y)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_eq(z, U32.to_nat(y)),
        U32.to_nat(x), U32.to_nat(y), h),
      NatProof.NatPrf.is_eq_refl(U32.to_nat(y)))
  Arr.Arr.u32_is_eq_true(x, y,
    Equal.trans(Bool, U32.is_eq(x, y),
      Nat.is_eq(U32.to_nat(x), U32.to_nat(y)), True{},
      FU.FU.u32_is_eq_nat(x, y), hi))

# `a + (b + 1) == (a + b) + 1` for offsets that stay below 2^30.
def KU.add_inc_r(+a: U32, +b: U32,
    +ha: {U32.is_lt(a, 1073741824) == True{} : Bool},
    +hb: {U32.is_lt(b, 1073741824) == True{} : Bool},
    +hbi: {U32.is_lt(U32.inc(b), 1073741824) == True{} : Bool},
    +hab: {U32.is_lt(U32.add(a, b), 1073741824) == True{} : Bool}) ->
  {U32.add(a, U32.inc(b)) == U32.inc(U32.add(a, b)) : U32}:
  +hbn : {U32.to_nat(U32.inc(b)) == Nat.add(1n, U32.to_nat(b)) : Nat} =
    KU.inc_nat30(b, hb)
  +han : {U32.to_nat(U32.add(a, U32.inc(b)))
          == Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b))) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(a, U32.inc(b))),
      Nat.add(U32.to_nat(a), U32.to_nat(U32.inc(b))),
      Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b))),
      GL.GL.add_nat(a, U32.inc(b), ha, hbi),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(a), z),
        U32.to_nat(U32.inc(b)), Nat.add(1n, U32.to_nat(b)), hbn))
  +hay : {U32.to_nat(U32.inc(U32.add(a, b)))
          == Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.inc(U32.add(a, b))),
      Nat.add(1n, U32.to_nat(U32.add(a, b))),
      Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))),
      KU.inc_nat30(U32.add(a, b), hab),
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), U32.to_nat(U32.add(a, b)),
        Nat.add(U32.to_nat(a), U32.to_nat(b)),
        GL.GL.add_nat(a, b, ha, hb)))
  +hmid : {Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b)))
           == Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))) : Nat} =
    Equal.trans(Nat, Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b))),
      Nat.add(Nat.add(U32.to_nat(a), 1n), U32.to_nat(b)),
      Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))),
      Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(a), 1n), U32.to_nat(b)),
        Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b))),
        NatProof.NatPrf.add_assoc(U32.to_nat(a), 1n, U32.to_nat(b))),
      Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(a), 1n), U32.to_nat(b)),
        Nat.add(Nat.add(1n, U32.to_nat(a)), U32.to_nat(b)),
        Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))),
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(b)),
          Nat.add(U32.to_nat(a), 1n), Nat.add(1n, U32.to_nat(a)),
          NatProof.NatPrf.add_comm(U32.to_nat(a), 1n)),
        NatProof.NatPrf.add_assoc(1n, U32.to_nat(a), U32.to_nat(b))))
  KU.u32_eq_of_nat_eq(U32.add(a, U32.inc(b)), U32.inc(U32.add(a, b)),
    Equal.trans(Nat, U32.to_nat(U32.add(a, U32.inc(b))),
      Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b))),
      U32.to_nat(U32.inc(U32.add(a, b))), han,
      Equal.trans(Nat, Nat.add(U32.to_nat(a), Nat.add(1n, U32.to_nat(b))),
        Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))),
        U32.to_nat(U32.inc(U32.add(a, b))), hmid,
        Equal.sym(Nat, U32.to_nat(U32.inc(U32.add(a, b))),
          Nat.add(1n, Nat.add(U32.to_nat(a), U32.to_nat(b))), hay))))

# Associativity of list append for word lists.
def KU.list_append_assoc(+xs: +List<+List<Nat>>, +ys: +List<+List<Nat>>,
    +zs: +List<+List<Nat>>) ->
  {List.append(&2, +List<Nat>, List.append(&2, +List<Nat>, xs, ys), zs)
   == List.append(&2, +List<Nat>, xs, List.append(&2, +List<Nat>, ys, zs))
   : +List<+List<Nat>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(+List<+List<Nat>>, +List<+List<Nat>>, l => h <> l,
        List.append(&2, +List<Nat>, List.append(&2, +List<Nat>, t, ys), zs),
        List.append(&2, +List<Nat>, t, List.append(&2, +List<Nat>, ys, zs)),
        KU.list_append_assoc(t, ys, zs))

def KU.lenw_append(+A: +List<+List<Nat>>, +B: +List<+List<Nat>>) ->
  {KU.lenw(List.append(&2, +List<Nat>, A, B))
   == Nat.add(KU.lenw(A), KU.lenw(B)) : Nat}:
  match A:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +ih : {KU.lenw(List.append(&2, +List<Nat>, t, B))
             == Nat.add(KU.lenw(t), KU.lenw(B)) : Nat} =
        KU.lenw_append(t, B)
      Equal.trans(Nat, KU.lenw(List.append(&2, +List<Nat>, h <> t, B)),
        Nat.add(1n, Nat.add(KU.lenw(t), KU.lenw(B))),
        Nat.add(KU.lenw(h <> t), KU.lenw(B)),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z),
          KU.lenw(List.append(&2, +List<Nat>, t, B)),
          Nat.add(KU.lenw(t), KU.lenw(B)), ih),
        Equal.sym(Nat, Nat.add(KU.lenw(h <> t), KU.lenw(B)),
          Nat.add(1n, Nat.add(KU.lenw(t), KU.lenw(B))),
          NatProof.NatPrf.add_assoc(1n, KU.lenw(t), KU.lenw(B))))

# One appended word adds one to the length.
def KU.lenw_app_one(+A: +List<+List<Nat>>, +w: +List<Nat>) ->
  {KU.lenw(List.append(&2, +List<Nat>, A, w <> Nil{}))
   == Nat.add(KU.lenw(A), 1n) : Nat}:
  Equal.trans(Nat, KU.lenw(List.append(&2, +List<Nat>, A, w <> Nil{})),
    Nat.add(KU.lenw(A), KU.lenw(w <> Nil{})),
    Nat.add(KU.lenw(A), 1n),
    KU.lenw_append(A, w <> Nil{}),
    Equal.cong(Nat, Nat, z => Nat.add(KU.lenw(A), z),
      KU.lenw(w <> Nil{}), 1n, {==}))

def KU.lenw_ewords(+es: +List<KU.Entry>) ->
  {KU.lenw(KU.ewords(es)) == KU.elent(es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +t}:
      +ih : {KU.lenw(KU.ewords(t)) == KU.elent(t) : Nat} =
        KU.lenw_ewords(t)
      Equal.trans(Nat, KU.lenw(KU.ewords(Con{e, t})),
        Nat.add(KU.lenw(KU.ew(e) <> Nil{}), KU.lenw(KU.ewords(t))),
        1n+KU.elent(t),
        KU.lenw_append(KU.ew(e) <> Nil{}, KU.ewords(t)),
        Equal.trans(Nat,
          Nat.add(KU.lenw(KU.ew(e) <> Nil{}), KU.lenw(KU.ewords(t))),
          Nat.add(1n, KU.lenw(KU.ewords(t))),
          1n+KU.elent(t),
          Equal.cong(Nat, Nat, z => Nat.add(z, KU.lenw(KU.ewords(t))),
            KU.lenw(KU.ew(e) <> Nil{}), 1n, {==}),
          Equal.cong(Nat, Nat, z => Nat.add(1n, z),
            KU.lenw(KU.ewords(t)), KU.elent(t), ih)))

# ---------------------------------------------------------------------------
# Section 12: single-field updates of the reference profile record
# ---------------------------------------------------------------------------

def KU.pa(pr: KU.Pr, +i: Nat) -> U32:
  match pr:
    case Pr{cm,ca,cd,a0,a1,a2,a3,a4,e0,e1,e2,e3,e4,d0,d1,d2,d3,d4}:
      match i:
        case 0n:
          a0
        case 1n:
          a1
        case 2n:
          a2
        case 3n:
          a3
        case _:
          a4

def KU.pe(pr: KU.Pr, +i: Nat) -> U32:
  match pr:
    case Pr{cm,ca,cd,a0,a1,a2,a3,a4,e0,e1,e2,e3,e4,d0,d1,d2,d3,d4}:
      match i:
        case 0n:
          e0
        case 1n:
          e1
        case 2n:
          e2
        case 3n:
          e3
        case _:
          e4

def KU.pd(pr: KU.Pr, +i: Nat) -> U32:
  match pr:
    case Pr{cm,ca,cd,a0,a1,a2,a3,a4,e0,e1,e2,e3,e4,d0,d1,d2,d3,d4}:
      match i:
        case 0n:
          d0
        case 1n:
          d1
        case 2n:
          d2
        case 3n:
          d3
        case _:
          d4

def KU.setCm(pr: KU.Pr, +v: U32) -> KU.Pr:
  match pr:
    case Pr{cm,ca,cd,a0,a1,a2,a3,a4,e0,e1,e2,e3,e4,d0,d1,d2,d3,d4}:
      Pr{v, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
         d0, d1, d2, d3, d4}

def KU.setCa(pr: KU.Pr, +v: U32) -> KU.Pr:
  match pr:
    case Pr{cm,ca,cd,a0,a1,a2,a3,a4,e0,e1,e2,e3,e4,d0,d1,d2,d3,d4}:
      Pr{cm, v, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
         d0, d1, d2, d3, d4}

def KU.setCd(pr: KU.Pr, +v: U32) -> KU.Pr:
  match pr:
    case Pr{cm,ca,cd,a0,a1,a2,a3,a4,e0,e1,e2,e3,e4,d0,d1,d2,d3,d4}:
      Pr{cm, ca, v, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
         d0, d1, d2, d3, d4}

def KU.setA(pr: KU.Pr, +i: Nat, +v: U32) -> KU.Pr:
  match pr:
    case Pr{cm,ca,cd,a0,a1,a2,a3,a4,e0,e1,e2,e3,e4,d0,d1,d2,d3,d4}:
      match i:
        case 0n:
          Pr{cm, ca, cd, v, a1, a2, a3, a4, e0, e1, e2, e3, e4,
             d0, d1, d2, d3, d4}
        case 1n:
          Pr{cm, ca, cd, a0, v, a2, a3, a4, e0, e1, e2, e3, e4,
             d0, d1, d2, d3, d4}
        case 2n:
          Pr{cm, ca, cd, a0, a1, v, a3, a4, e0, e1, e2, e3, e4,
             d0, d1, d2, d3, d4}
        case 3n:
          Pr{cm, ca, cd, a0, a1, a2, v, a4, e0, e1, e2, e3, e4,
             d0, d1, d2, d3, d4}
        case _:
          Pr{cm, ca, cd, a0, a1, a2, a3, v, e0, e1, e2, e3, e4,
             d0, d1, d2, d3, d4}

def KU.setE(pr: KU.Pr, +i: Nat, +v: U32) -> KU.Pr:
  match pr:
    case Pr{cm,ca,cd,a0,a1,a2,a3,a4,e0,e1,e2,e3,e4,d0,d1,d2,d3,d4}:
      match i:
        case 0n:
          Pr{cm, ca, cd, a0, a1, a2, a3, a4, v, e1, e2, e3, e4,
             d0, d1, d2, d3, d4}
        case 1n:
          Pr{cm, ca, cd, a0, a1, a2, a3, a4, e0, v, e2, e3, e4,
             d0, d1, d2, d3, d4}
        case 2n:
          Pr{cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, v, e3, e4,
             d0, d1, d2, d3, d4}
        case 3n:
          Pr{cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, v, e4,
             d0, d1, d2, d3, d4}
        case _:
          Pr{cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, v,
             d0, d1, d2, d3, d4}

def KU.setD(pr: KU.Pr, +i: Nat, +v: U32) -> KU.Pr:
  match pr:
    case Pr{cm,ca,cd,a0,a1,a2,a3,a4,e0,e1,e2,e3,e4,d0,d1,d2,d3,d4}:
      match i:
        case 0n:
          Pr{cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
             v, d1, d2, d3, d4}
        case 1n:
          Pr{cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
             d0, v, d2, d3, d4}
        case 2n:
          Pr{cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
             d0, d1, v, d3, d4}
        case 3n:
          Pr{cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
             d0, d1, d2, v, d4}
        case _:
          Pr{cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
             d0, d1, d2, d3, v}

# One position's three accumulators appended to a profile record.
def KU.stp(+pr: KU.Pr, +i: Nat, +w: +List<Nat>) -> KU.Pr:
  +b = KU.nbit(KU.nth(i, w))
  +a = U32.or(KU.pa(pr, i), b)
  +e = U32.or(KU.pe(pr, i),
    U32.and(KU.mask_of(w), U32.xor(b, K.maxu())))
  +d = U32.or(KU.pd(pr, i),
    U32.and(KU.dup_of(w), U32.xor(b, K.maxu())))
  KU.setD(KU.setE(KU.setA(pr, i, a), i, e), i, d)

# ---------------------------------------------------------------------------
# Section 13: one scan phase appends one position to the reference profile
# ---------------------------------------------------------------------------

def KU.st4_prscan(+P: +List<+List<Nat>>, +Q: +List<+List<Nat>>, +w: +List<Nat>,
    +hQ: {Q == List.append(&2, +List<Nat>, P, w <> Nil{}) : +List<+List<Nat>>}) ->
  {KU.stp(KU.PrScan(4, P, Q), 0n, w) == KU.PrScan(5, P, Q) : KU.Pr}:
  +ha : {KU.prof_a(0n, Q)
        == U32.or(KU.prof_a(0n, P), KU.nbit(KU.nth(0n, w))) : U32} =
    Equal.trans(U32, KU.prof_a(0n, Q),
      KU.prof_a(0n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_a(0n, P), KU.nbit(KU.nth(0n, w))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_a(0n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_a_snoc(0n, P, w))
  +he : {KU.prof_e(0n, Q)
        == U32.or(KU.prof_e(0n, P),
             U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu())))
        : U32} =
    Equal.trans(U32, KU.prof_e(0n, Q),
      KU.prof_e(0n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_e(0n, P),
        U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu()))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_e(0n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_e_snoc(0n, P, w))
  +hd : {KU.prof_d(0n, Q)
        == U32.or(KU.prof_d(0n, P),
             U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu())))
        : U32} =
    Equal.trans(U32, KU.prof_d(0n, Q),
      KU.prof_d(0n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_d(0n, P),
        U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu()))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_d(0n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_d_snoc(0n, P, w))
  +r1 : KU.Pr =
    Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q),
       KU.prof_a(0n, Q), KU.prof_a(1n, P), KU.prof_a(2n, P),
       KU.prof_a(3n, P), KU.prof_a(4n, P),
       U32.or(KU.prof_e(0n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu()))),
       KU.prof_e(1n, P), KU.prof_e(2n, P), KU.prof_e(3n, P),
       KU.prof_e(4n, P),
       U32.or(KU.prof_d(0n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu()))),
       KU.prof_d(1n, P), KU.prof_d(2n, P), KU.prof_d(3n, P),
       KU.prof_d(4n, P)}
  +r2 : KU.Pr =
    Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q),
       KU.prof_a(0n, Q), KU.prof_a(1n, P), KU.prof_a(2n, P),
       KU.prof_a(3n, P), KU.prof_a(4n, P),
       KU.prof_e(0n, Q), KU.prof_e(1n, P), KU.prof_e(2n, P),
       KU.prof_e(3n, P), KU.prof_e(4n, P),
       U32.or(KU.prof_d(0n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu()))),
       KU.prof_d(1n, P), KU.prof_d(2n, P), KU.prof_d(3n, P),
       KU.prof_d(4n, P)}
  Equal.trans(KU.Pr, KU.stp(KU.PrScan(4, P, Q), 0n, w), r1,
    KU.PrScan(5, P, Q),
    Equal.cong(U32, KU.Pr,
      x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q),
              x, KU.prof_a(1n, P), KU.prof_a(2n, P), KU.prof_a(3n, P),
              KU.prof_a(4n, P),
              U32.or(KU.prof_e(0n, P),
                U32.and(KU.mask_of(w),
                  U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu()))),
              KU.prof_e(1n, P), KU.prof_e(2n, P), KU.prof_e(3n, P),
              KU.prof_e(4n, P),
              U32.or(KU.prof_d(0n, P),
                U32.and(KU.dup_of(w),
                  U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu()))),
              KU.prof_d(1n, P), KU.prof_d(2n, P), KU.prof_d(3n, P),
              KU.prof_d(4n, P)},
      U32.or(KU.prof_a(0n, P), KU.nbit(KU.nth(0n, w))), KU.prof_a(0n, Q),
      Equal.sym(U32, KU.prof_a(0n, Q),
        U32.or(KU.prof_a(0n, P), KU.nbit(KU.nth(0n, w))), ha)),
    Equal.trans(KU.Pr, r1, r2, KU.PrScan(5, P, Q),
      Equal.cong(U32, KU.Pr,
        x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q),
                KU.prof_a(0n, Q), KU.prof_a(1n, P), KU.prof_a(2n, P),
                KU.prof_a(3n, P), KU.prof_a(4n, P), x,
                KU.prof_e(1n, P), KU.prof_e(2n, P), KU.prof_e(3n, P),
                KU.prof_e(4n, P),
                U32.or(KU.prof_d(0n, P),
                  U32.and(KU.dup_of(w),
                    U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu()))),
                KU.prof_d(1n, P), KU.prof_d(2n, P), KU.prof_d(3n, P),
                KU.prof_d(4n, P)},
        U32.or(KU.prof_e(0n, P),
          U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu()))),
        KU.prof_e(0n, Q),
        Equal.sym(U32, KU.prof_e(0n, Q),
          U32.or(KU.prof_e(0n, P),
            U32.and(KU.mask_of(w),
              U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu()))), he)),
      Equal.cong(U32, KU.Pr,
        x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q),
                KU.prof_a(0n, Q), KU.prof_a(1n, P), KU.prof_a(2n, P),
                KU.prof_a(3n, P), KU.prof_a(4n, P),
                KU.prof_e(0n, Q), KU.prof_e(1n, P), KU.prof_e(2n, P),
                KU.prof_e(3n, P), KU.prof_e(4n, P), x,
                KU.prof_d(1n, P), KU.prof_d(2n, P), KU.prof_d(3n, P),
                KU.prof_d(4n, P)},
        U32.or(KU.prof_d(0n, P),
          U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu()))),
        KU.prof_d(0n, Q),
        Equal.sym(U32, KU.prof_d(0n, Q),
          U32.or(KU.prof_d(0n, P),
            U32.and(KU.dup_of(w),
              U32.xor(KU.nbit(KU.nth(0n, w)), K.maxu()))), hd))))

def KU.st6_prscan(+P: +List<+List<Nat>>, +Q: +List<+List<Nat>>, +w: +List<Nat>,
    +hQ: {Q == List.append(&2, +List<Nat>, P, w <> Nil{}) : +List<+List<Nat>>}) ->
  {KU.stp(KU.PrScan(5, P, Q), 1n, w) == KU.PrScan(6, P, Q) : KU.Pr}:
  +ha1 : {KU.prof_a(1n, Q)
        == U32.or(KU.prof_a(1n, P), KU.nbit(KU.nth(1n, w))) : U32} =
    Equal.trans(U32, KU.prof_a(1n, Q),
      KU.prof_a(1n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_a(1n, P), KU.nbit(KU.nth(1n, w))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_a(1n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_a_snoc(1n, P, w))
  +he1 : {KU.prof_e(1n, Q)
        == U32.or(KU.prof_e(1n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))) : U32} =
    Equal.trans(U32, KU.prof_e(1n, Q),
      KU.prof_e(1n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_e(1n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_e(1n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_e_snoc(1n, P, w))
  +hd1 : {KU.prof_d(1n, Q)
        == U32.or(KU.prof_d(1n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))) : U32} =
    Equal.trans(U32, KU.prof_d(1n, Q),
      KU.prof_d(1n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_d(1n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_d(1n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_d_snoc(1n, P, w))
  +r1 : KU.Pr = Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, P), KU.prof_a(3n, P), KU.prof_a(4n, P), KU.prof_e(0n, Q), U32.or(KU.prof_e(1n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))), KU.prof_e(2n, P), KU.prof_e(3n, P), KU.prof_e(4n, P), KU.prof_d(0n, Q), U32.or(KU.prof_d(1n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))), KU.prof_d(2n, P), KU.prof_d(3n, P), KU.prof_d(4n, P)}
  +r2 : KU.Pr = Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, P), KU.prof_a(3n, P), KU.prof_a(4n, P), KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, P), KU.prof_e(3n, P), KU.prof_e(4n, P), KU.prof_d(0n, Q), U32.or(KU.prof_d(1n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))), KU.prof_d(2n, P), KU.prof_d(3n, P), KU.prof_d(4n, P)}
  Equal.trans(KU.Pr, KU.stp(KU.PrScan(5, P, Q), 1n, w), r1,
    KU.PrScan(6, P, Q),
    Equal.cong(U32, KU.Pr, x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), x, KU.prof_a(2n, P), KU.prof_a(3n, P), KU.prof_a(4n, P), KU.prof_e(0n, Q), U32.or(KU.prof_e(1n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))), KU.prof_e(2n, P), KU.prof_e(3n, P), KU.prof_e(4n, P), KU.prof_d(0n, Q), U32.or(KU.prof_d(1n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))), KU.prof_d(2n, P), KU.prof_d(3n, P), KU.prof_d(4n, P)},
      U32.or(KU.prof_a(1n, P), KU.nbit(KU.nth(1n, w))), KU.prof_a(1n, Q), Equal.sym(U32, KU.prof_a(1n, Q), U32.or(KU.prof_a(1n, P), KU.nbit(KU.nth(1n, w))), ha1)),
    Equal.trans(KU.Pr, r1, r2, KU.PrScan(6, P, Q),
      Equal.cong(U32, KU.Pr, x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, P), KU.prof_a(3n, P), KU.prof_a(4n, P), KU.prof_e(0n, Q), x, KU.prof_e(2n, P), KU.prof_e(3n, P), KU.prof_e(4n, P), KU.prof_d(0n, Q), U32.or(KU.prof_d(1n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))), KU.prof_d(2n, P), KU.prof_d(3n, P), KU.prof_d(4n, P)},
        U32.or(KU.prof_e(1n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))), KU.prof_e(1n, Q), Equal.sym(U32, KU.prof_e(1n, Q), U32.or(KU.prof_e(1n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))), he1)),
      Equal.cong(U32, KU.Pr, x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, P), KU.prof_a(3n, P), KU.prof_a(4n, P), KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, P), KU.prof_e(3n, P), KU.prof_e(4n, P), KU.prof_d(0n, Q), x, KU.prof_d(2n, P), KU.prof_d(3n, P), KU.prof_d(4n, P)},
        U32.or(KU.prof_d(1n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))), KU.prof_d(1n, Q), Equal.sym(U32, KU.prof_d(1n, Q), U32.or(KU.prof_d(1n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(1n, w)), K.maxu()))), hd1))))

def KU.st7_prscan(+P: +List<+List<Nat>>, +Q: +List<+List<Nat>>, +w: +List<Nat>,
    +hQ: {Q == List.append(&2, +List<Nat>, P, w <> Nil{}) : +List<+List<Nat>>}) ->
  {KU.stp(KU.PrScan(6, P, Q), 2n, w) == KU.PrScan(7, P, Q) : KU.Pr}:
  +ha2 : {KU.prof_a(2n, Q)
        == U32.or(KU.prof_a(2n, P), KU.nbit(KU.nth(2n, w))) : U32} =
    Equal.trans(U32, KU.prof_a(2n, Q),
      KU.prof_a(2n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_a(2n, P), KU.nbit(KU.nth(2n, w))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_a(2n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_a_snoc(2n, P, w))
  +he2 : {KU.prof_e(2n, Q)
        == U32.or(KU.prof_e(2n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))) : U32} =
    Equal.trans(U32, KU.prof_e(2n, Q),
      KU.prof_e(2n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_e(2n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_e(2n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_e_snoc(2n, P, w))
  +hd2 : {KU.prof_d(2n, Q)
        == U32.or(KU.prof_d(2n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))) : U32} =
    Equal.trans(U32, KU.prof_d(2n, Q),
      KU.prof_d(2n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_d(2n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_d(2n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_d_snoc(2n, P, w))
  +r1 : KU.Pr = Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), KU.prof_a(3n, P), KU.prof_a(4n, P), KU.prof_e(0n, Q), KU.prof_e(1n, Q), U32.or(KU.prof_e(2n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))), KU.prof_e(3n, P), KU.prof_e(4n, P), KU.prof_d(0n, Q), KU.prof_d(1n, Q), U32.or(KU.prof_d(2n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))), KU.prof_d(3n, P), KU.prof_d(4n, P)}
  +r2 : KU.Pr = Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), KU.prof_a(3n, P), KU.prof_a(4n, P), KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q), KU.prof_e(3n, P), KU.prof_e(4n, P), KU.prof_d(0n, Q), KU.prof_d(1n, Q), U32.or(KU.prof_d(2n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))), KU.prof_d(3n, P), KU.prof_d(4n, P)}
  Equal.trans(KU.Pr, KU.stp(KU.PrScan(6, P, Q), 2n, w), r1,
    KU.PrScan(7, P, Q),
    Equal.cong(U32, KU.Pr, x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), x, KU.prof_a(3n, P), KU.prof_a(4n, P), KU.prof_e(0n, Q), KU.prof_e(1n, Q), U32.or(KU.prof_e(2n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))), KU.prof_e(3n, P), KU.prof_e(4n, P), KU.prof_d(0n, Q), KU.prof_d(1n, Q), U32.or(KU.prof_d(2n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))), KU.prof_d(3n, P), KU.prof_d(4n, P)},
      U32.or(KU.prof_a(2n, P), KU.nbit(KU.nth(2n, w))), KU.prof_a(2n, Q), Equal.sym(U32, KU.prof_a(2n, Q), U32.or(KU.prof_a(2n, P), KU.nbit(KU.nth(2n, w))), ha2)),
    Equal.trans(KU.Pr, r1, r2, KU.PrScan(7, P, Q),
      Equal.cong(U32, KU.Pr, x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), KU.prof_a(3n, P), KU.prof_a(4n, P), KU.prof_e(0n, Q), KU.prof_e(1n, Q), x, KU.prof_e(3n, P), KU.prof_e(4n, P), KU.prof_d(0n, Q), KU.prof_d(1n, Q), U32.or(KU.prof_d(2n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))), KU.prof_d(3n, P), KU.prof_d(4n, P)},
        U32.or(KU.prof_e(2n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))), KU.prof_e(2n, Q), Equal.sym(U32, KU.prof_e(2n, Q), U32.or(KU.prof_e(2n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))), he2)),
      Equal.cong(U32, KU.Pr, x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), KU.prof_a(3n, P), KU.prof_a(4n, P), KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q), KU.prof_e(3n, P), KU.prof_e(4n, P), KU.prof_d(0n, Q), KU.prof_d(1n, Q), x, KU.prof_d(3n, P), KU.prof_d(4n, P)},
        U32.or(KU.prof_d(2n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))), KU.prof_d(2n, Q), Equal.sym(U32, KU.prof_d(2n, Q), U32.or(KU.prof_d(2n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(2n, w)), K.maxu()))), hd2))))

def KU.st8_prscan(+P: +List<+List<Nat>>, +Q: +List<+List<Nat>>, +w: +List<Nat>,
    +hQ: {Q == List.append(&2, +List<Nat>, P, w <> Nil{}) : +List<+List<Nat>>}) ->
  {KU.stp(KU.PrScan(7, P, Q), 3n, w) == KU.PrScan(8, P, Q) : KU.Pr}:
  +ha3 : {KU.prof_a(3n, Q)
        == U32.or(KU.prof_a(3n, P), KU.nbit(KU.nth(3n, w))) : U32} =
    Equal.trans(U32, KU.prof_a(3n, Q),
      KU.prof_a(3n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_a(3n, P), KU.nbit(KU.nth(3n, w))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_a(3n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_a_snoc(3n, P, w))
  +he3 : {KU.prof_e(3n, Q)
        == U32.or(KU.prof_e(3n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))) : U32} =
    Equal.trans(U32, KU.prof_e(3n, Q),
      KU.prof_e(3n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_e(3n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_e(3n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_e_snoc(3n, P, w))
  +hd3 : {KU.prof_d(3n, Q)
        == U32.or(KU.prof_d(3n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))) : U32} =
    Equal.trans(U32, KU.prof_d(3n, Q),
      KU.prof_d(3n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_d(3n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_d(3n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_d_snoc(3n, P, w))
  +r1 : KU.Pr = Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), KU.prof_a(3n, Q), KU.prof_a(4n, P), KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q), U32.or(KU.prof_e(3n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))), KU.prof_e(4n, P), KU.prof_d(0n, Q), KU.prof_d(1n, Q), KU.prof_d(2n, Q), U32.or(KU.prof_d(3n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))), KU.prof_d(4n, P)}
  +r2 : KU.Pr = Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), KU.prof_a(3n, Q), KU.prof_a(4n, P), KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q), KU.prof_e(3n, Q), KU.prof_e(4n, P), KU.prof_d(0n, Q), KU.prof_d(1n, Q), KU.prof_d(2n, Q), U32.or(KU.prof_d(3n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))), KU.prof_d(4n, P)}
  Equal.trans(KU.Pr, KU.stp(KU.PrScan(7, P, Q), 3n, w), r1,
    KU.PrScan(8, P, Q),
    Equal.cong(U32, KU.Pr, x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), x, KU.prof_a(4n, P), KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q), U32.or(KU.prof_e(3n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))), KU.prof_e(4n, P), KU.prof_d(0n, Q), KU.prof_d(1n, Q), KU.prof_d(2n, Q), U32.or(KU.prof_d(3n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))), KU.prof_d(4n, P)},
      U32.or(KU.prof_a(3n, P), KU.nbit(KU.nth(3n, w))), KU.prof_a(3n, Q), Equal.sym(U32, KU.prof_a(3n, Q), U32.or(KU.prof_a(3n, P), KU.nbit(KU.nth(3n, w))), ha3)),
    Equal.trans(KU.Pr, r1, r2, KU.PrScan(8, P, Q),
      Equal.cong(U32, KU.Pr, x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), KU.prof_a(3n, Q), KU.prof_a(4n, P), KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q), x, KU.prof_e(4n, P), KU.prof_d(0n, Q), KU.prof_d(1n, Q), KU.prof_d(2n, Q), U32.or(KU.prof_d(3n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))), KU.prof_d(4n, P)},
        U32.or(KU.prof_e(3n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))), KU.prof_e(3n, Q), Equal.sym(U32, KU.prof_e(3n, Q), U32.or(KU.prof_e(3n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))), he3)),
      Equal.cong(U32, KU.Pr, x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), KU.prof_a(3n, Q), KU.prof_a(4n, P), KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q), KU.prof_e(3n, Q), KU.prof_e(4n, P), KU.prof_d(0n, Q), KU.prof_d(1n, Q), KU.prof_d(2n, Q), x, KU.prof_d(4n, P)},
        U32.or(KU.prof_d(3n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))), KU.prof_d(3n, Q), Equal.sym(U32, KU.prof_d(3n, Q), U32.or(KU.prof_d(3n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(3n, w)), K.maxu()))), hd3))))

def KU.st9_prscan(+P: +List<+List<Nat>>, +Q: +List<+List<Nat>>, +w: +List<Nat>,
    +hQ: {Q == List.append(&2, +List<Nat>, P, w <> Nil{}) : +List<+List<Nat>>}) ->
  {KU.stp(KU.PrScan(8, P, Q), 4n, w) == KU.PrOf(Q) : KU.Pr}:
  +ha4 : {KU.prof_a(4n, Q)
        == U32.or(KU.prof_a(4n, P), KU.nbit(KU.nth(4n, w))) : U32} =
    Equal.trans(U32, KU.prof_a(4n, Q),
      KU.prof_a(4n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_a(4n, P), KU.nbit(KU.nth(4n, w))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_a(4n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_a_snoc(4n, P, w))
  +he4 : {KU.prof_e(4n, Q)
        == U32.or(KU.prof_e(4n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu()))) : U32} =
    Equal.trans(U32, KU.prof_e(4n, Q),
      KU.prof_e(4n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_e(4n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu()))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_e(4n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_e_snoc(4n, P, w))
  +hd4 : {KU.prof_d(4n, Q)
        == U32.or(KU.prof_d(4n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu()))) : U32} =
    Equal.trans(U32, KU.prof_d(4n, Q),
      KU.prof_d(4n, List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_d(4n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu()))),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_d(4n, z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_d_snoc(4n, P, w))
  +r1 : KU.Pr = Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), KU.prof_a(3n, Q), KU.prof_a(4n, Q), KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q), KU.prof_e(3n, Q), U32.or(KU.prof_e(4n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu()))), KU.prof_d(0n, Q), KU.prof_d(1n, Q), KU.prof_d(2n, Q), KU.prof_d(3n, Q), U32.or(KU.prof_d(4n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu())))}
  +r2 : KU.Pr = Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), KU.prof_a(3n, Q), KU.prof_a(4n, Q), KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q), KU.prof_e(3n, Q), KU.prof_e(4n, Q), KU.prof_d(0n, Q), KU.prof_d(1n, Q), KU.prof_d(2n, Q), KU.prof_d(3n, Q), U32.or(KU.prof_d(4n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu())))}
  Equal.trans(KU.Pr, KU.stp(KU.PrScan(8, P, Q), 4n, w), r1,
    KU.PrOf(Q),
    Equal.cong(U32, KU.Pr, x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), KU.prof_a(3n, Q), x, KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q), KU.prof_e(3n, Q), U32.or(KU.prof_e(4n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu()))), KU.prof_d(0n, Q), KU.prof_d(1n, Q), KU.prof_d(2n, Q), KU.prof_d(3n, Q), U32.or(KU.prof_d(4n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu())))},
      U32.or(KU.prof_a(4n, P), KU.nbit(KU.nth(4n, w))), KU.prof_a(4n, Q), Equal.sym(U32, KU.prof_a(4n, Q), U32.or(KU.prof_a(4n, P), KU.nbit(KU.nth(4n, w))), ha4)),
    Equal.trans(KU.Pr, r1, r2, KU.PrOf(Q),
      Equal.cong(U32, KU.Pr, x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), KU.prof_a(3n, Q), KU.prof_a(4n, Q), KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q), KU.prof_e(3n, Q), x, KU.prof_d(0n, Q), KU.prof_d(1n, Q), KU.prof_d(2n, Q), KU.prof_d(3n, Q), U32.or(KU.prof_d(4n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu())))},
        U32.or(KU.prof_e(4n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu()))), KU.prof_e(4n, Q), Equal.sym(U32, KU.prof_e(4n, Q), U32.or(KU.prof_e(4n, P),
         U32.and(KU.mask_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu()))), he4)),
      Equal.cong(U32, KU.Pr, x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), KU.prof_cd(Q), KU.prof_a(0n, Q), KU.prof_a(1n, Q), KU.prof_a(2n, Q), KU.prof_a(3n, Q), KU.prof_a(4n, Q), KU.prof_e(0n, Q), KU.prof_e(1n, Q), KU.prof_e(2n, Q), KU.prof_e(3n, Q), KU.prof_e(4n, Q), KU.prof_d(0n, Q), KU.prof_d(1n, Q), KU.prof_d(2n, Q), KU.prof_d(3n, Q), x},
        U32.or(KU.prof_d(4n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu()))), KU.prof_d(4n, Q), Equal.sym(U32, KU.prof_d(4n, Q), U32.or(KU.prof_d(4n, P),
         U32.and(KU.dup_of(w), U32.xor(KU.nbit(KU.nth(4n, w)), K.maxu()))), hd4))))

def KU.pcm(pr: KU.Pr) -> U32:
  match pr:
    case Pr{cm,ca,cd,a0,a1,a2,a3,a4,e0,e1,e2,e3,e4,d0,d1,d2,d3,d4}:
      cm

def KU.pca(pr: KU.Pr) -> U32:
  match pr:
    case Pr{cm,ca,cd,a0,a1,a2,a3,a4,e0,e1,e2,e3,e4,d0,d1,d2,d3,d4}:
      ca

def KU.pcd(pr: KU.Pr) -> U32:
  match pr:
    case Pr{cm,ca,cd,a0,a1,a2,a3,a4,e0,e1,e2,e3,e4,d0,d1,d2,d3,d4}:
      cd

def KU.st2(+pr: KU.Pr, +w: +List<Nat>) -> KU.Pr:
  KU.setCa(KU.setCm(pr, U32.or(KU.pcm(pr), KU.mask_of(w))),
    U32.and(KU.pca(pr), KU.mask_of(w)))

def KU.st3(+pr: KU.Pr, +w: +List<Nat>) -> KU.Pr:
  KU.setCd(pr, U32.or(KU.pcd(pr), KU.dup_of(w)))

def KU.st3_prscan(+P: +List<+List<Nat>>, +Q: +List<+List<Nat>>, +w: +List<Nat>,
    +hQ: {Q == List.append(&2, +List<Nat>, P, w <> Nil{}) : +List<+List<Nat>>}) ->
  {KU.st2(KU.PrScan(2, P, Q), w) == KU.PrScan(3, P, Q) : KU.Pr}:
  +hcm : {KU.prof_cm(Q)
          == U32.or(KU.prof_cm(P), KU.mask_of(w)) : U32} =
    Equal.trans(U32, KU.prof_cm(Q),
      KU.prof_cm(List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_cm(P), KU.mask_of(w)),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_cm(z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_cm_snoc(P, w))
  +hci : {KU.prof_ci(Q)
          == U32.and(KU.prof_ci(P), KU.mask_of(w)) : U32} =
    Equal.trans(U32, KU.prof_ci(Q),
      KU.prof_ci(List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.and(KU.prof_ci(P), KU.mask_of(w)),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_ci(z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_ci_snoc(P, w))
  +r1 : KU.Pr =
    Pr{KU.prof_cm(Q), U32.and(KU.prof_ci(P), KU.mask_of(w)),
       KU.prof_cd(P),
       KU.prof_a(0n, P), KU.prof_a(1n, P), KU.prof_a(2n, P),
       KU.prof_a(3n, P), KU.prof_a(4n, P),
       KU.prof_e(0n, P), KU.prof_e(1n, P), KU.prof_e(2n, P),
       KU.prof_e(3n, P), KU.prof_e(4n, P),
       KU.prof_d(0n, P), KU.prof_d(1n, P), KU.prof_d(2n, P),
       KU.prof_d(3n, P), KU.prof_d(4n, P)}
  Equal.trans(KU.Pr, KU.st2(KU.PrScan(2, P, Q), w), r1,
    KU.PrScan(3, P, Q),
    Equal.cong(U32, KU.Pr,
      x => Pr{x, U32.and(KU.prof_ci(P), KU.mask_of(w)), KU.prof_cd(P),
              KU.prof_a(0n, P), KU.prof_a(1n, P), KU.prof_a(2n, P),
              KU.prof_a(3n, P), KU.prof_a(4n, P),
              KU.prof_e(0n, P), KU.prof_e(1n, P), KU.prof_e(2n, P),
              KU.prof_e(3n, P), KU.prof_e(4n, P),
              KU.prof_d(0n, P), KU.prof_d(1n, P), KU.prof_d(2n, P),
              KU.prof_d(3n, P), KU.prof_d(4n, P)},
      U32.or(KU.prof_cm(P), KU.mask_of(w)), KU.prof_cm(Q),
      Equal.sym(U32, KU.prof_cm(Q),
        U32.or(KU.prof_cm(P), KU.mask_of(w)), hcm)),
    Equal.cong(U32, KU.Pr,
      x => Pr{KU.prof_cm(Q), x, KU.prof_cd(P),
              KU.prof_a(0n, P), KU.prof_a(1n, P), KU.prof_a(2n, P),
              KU.prof_a(3n, P), KU.prof_a(4n, P),
              KU.prof_e(0n, P), KU.prof_e(1n, P), KU.prof_e(2n, P),
              KU.prof_e(3n, P), KU.prof_e(4n, P),
              KU.prof_d(0n, P), KU.prof_d(1n, P), KU.prof_d(2n, P),
              KU.prof_d(3n, P), KU.prof_d(4n, P)},
      U32.and(KU.prof_ci(P), KU.mask_of(w)), KU.prof_ci(Q),
      Equal.sym(U32, KU.prof_ci(Q),
        U32.and(KU.prof_ci(P), KU.mask_of(w)), hci)))

def KU.st_cd_prscan(+P: +List<+List<Nat>>, +Q: +List<+List<Nat>>, +w: +List<Nat>,
    +hQ: {Q == List.append(&2, +List<Nat>, P, w <> Nil{}) : +List<+List<Nat>>}) ->
  {KU.st3(KU.PrScan(3, P, Q), w) == KU.PrScan(4, P, Q) : KU.Pr}:
  +hcd : {KU.prof_cd(Q)
          == U32.or(KU.prof_cd(P), KU.dup_of(w)) : U32} =
    Equal.trans(U32, KU.prof_cd(Q),
      KU.prof_cd(List.append(&2, +List<Nat>, P, w <> Nil{})),
      U32.or(KU.prof_cd(P), KU.dup_of(w)),
      Equal.cong(+List<+List<Nat>>, U32, z => KU.prof_cd(z), Q,
        List.append(&2, +List<Nat>, P, w <> Nil{}), hQ),
      KU.prof_cd_snoc(P, w))
  Equal.cong(U32, KU.Pr,
    x => Pr{KU.prof_cm(Q), KU.prof_ci(Q), x,
            KU.prof_a(0n, P), KU.prof_a(1n, P), KU.prof_a(2n, P),
            KU.prof_a(3n, P), KU.prof_a(4n, P),
            KU.prof_e(0n, P), KU.prof_e(1n, P), KU.prof_e(2n, P),
            KU.prof_e(3n, P), KU.prof_e(4n, P),
            KU.prof_d(0n, P), KU.prof_d(1n, P), KU.prof_d(2n, P),
            KU.prof_d(3n, P), KU.prof_d(4n, P)},
    U32.or(KU.prof_cd(P), KU.dup_of(w)), KU.prof_cd(Q),
    Equal.sym(U32, KU.prof_cd(Q),
      U32.or(KU.prof_cd(P), KU.dup_of(w)), hcd))

# ---------------------------------------------------------------------------
# Section 14: the table facts at the head of the candidate scan
# ---------------------------------------------------------------------------

def KU.HeadFacts(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +id: U32,
    +w: +List<Nat>) -> Data:
  +oa = U32.add(G.off_cat(c, gg), U32.mul(5, id))
  Arr.Arr.DPair<
    {EV.EV.vget(t, pos) == id : U32},
    Arr.Arr.DPair<
      {EV.EV.vget(t, U32.add(G.off_cmask(c, gg), id)) == KU.mask_of(w) : U32},
      Arr.Arr.DPair<
        {EV.EV.vget(t, U32.add(G.off_cdup(c, gg), id)) == KU.dup_of(w) : U32},
        Arr.Arr.DPair<
          {EV.EV.vget(t, oa) == KU.nbit(KU.nth(0n, w)) : U32},
          Arr.Arr.DPair<
            {EV.EV.vget(t, U32.add(oa, 1)) == KU.nbit(KU.nth(1n, w)) : U32},
            Arr.Arr.DPair<
              {EV.EV.vget(t, U32.add(oa, 2)) == KU.nbit(KU.nth(2n, w)) : U32},
              Arr.Arr.DPair<
                {EV.EV.vget(t, U32.add(oa, 3)) == KU.nbit(KU.nth(3n, w)) : U32},
                Arr.Arr.DPair<
                  {EV.EV.vget(t, U32.add(oa, 4)) == KU.nbit(KU.nth(4n, w)) : U32},
                  {KU.word5_ok(w) == True{} : Bool}>>>>>>>>

def KU.TblOk(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32,
    +es: +List<KU.Entry>) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{+e, +t1}:
      +u = KU.eid(e)
      +w = KU.ew(e)
      Arr.Arr.DPair<
        KU.HeadFacts(t, pos, c, gg, u, w),
        KU.TblOk(t, U32.inc(pos), c, gg, t1)>

# Split the first entry off a table segment.
def KU.split_head(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32,
    +id: U32, +w: +List<Nat>, +R: +List<KU.Entry>,
    h: KU.TblOk(t, pos, c, gg, Con{Ent{id, w}, R})) ->
  Arr.Arr.DPair<KU.HeadFacts(t, pos, c, gg, id, w),
    KU.TblOk(t, U32.inc(pos), c, gg, R)>:
  h

def KU.ScanInv(+ph: U32, +j: U32, +o: U32, +k: U32, +c: U32, +gg: U32,
    +S: +List<+List<Nat>>, +P: +List<+List<Nat>>, +id: U32, +w: +List<Nat>,
    +R: +List<KU.Entry>, +t: EV.EV.Tr, s: KU.St, a: Array<U32>) -> Data:
  Arr.Arr.DPair<
    {EV.EV.view(a) == t : EV.EV.Tr},
    Arr.Arr.DPair<
      {List.append(&2, +List<Nat>, P, w <> KU.ewords(R)) == S
       : +List<+List<Nat>>},
      Arr.Arr.DPair<
        {U32.to_nat(j) == KU.lenw(P) : Nat},
        Arr.Arr.DPair<
          {U32.to_nat(k) == KU.lenw(S) : Nat},
          Arr.Arr.DPair<
            {KU.prj(s) == KU.PrScan(ph, P,
              List.append(&2, +List<Nat>, P, w <> Nil{})) : KU.Pr},
            Arr.Arr.DPair<
              KU.HeadFacts(t, U32.add(o, j), c, gg, id, w),
              KU.TblOk(t, U32.inc(U32.add(o, j)), c, gg, R)>>>>>>

# Work left from a scan phase, as a phase index: see `KU.need` in Section 17.

# ---------------------------------------------------------------------------
# Section 15: the six profile masks each post-scan phase writes
# ---------------------------------------------------------------------------

def KU.wq0(+pr: KU.Pr, +i: Nat) -> U32:
  +bu = U32.xor(KU.pca(pr), K.maxu())
  +a = KU.pa(pr, i)
  +e = KU.pe(pr, i)
  +ae = U32.and(a, e)
  +ao = U32.or(a, e)
  U32.or(ae, U32.and(ao, bu))

def KU.wq1(+pr: KU.Pr, +i: Nat) -> U32:
  +bu = U32.xor(KU.pca(pr), K.maxu())
  +a = KU.pa(pr, i)
  +e = KU.pe(pr, i)
  U32.and(U32.and(a, e), bu)

def KU.wq2(+pr: KU.Pr, +i: Nat) -> U32:
  +bu = U32.xor(KU.pca(pr), K.maxu())
  +b1b = U32.or(bu, KU.pcd(pr))
  +a = KU.pa(pr, i)
  +e = KU.pe(pr, i)
  +br = K.brmask(a)
  +b1 = U32.and(br, b1b)
  +ae = U32.and(a, e)
  +ao = U32.or(a, e)
  U32.or(ae, U32.and(ao, b1))

def KU.wq3(+pr: KU.Pr, +i: Nat) -> U32:
  +bu = U32.xor(KU.pca(pr), K.maxu())
  +b1b = U32.or(bu, KU.pcd(pr))
  +a = KU.pa(pr, i)
  +e = KU.pe(pr, i)
  +br = K.brmask(a)
  +b1 = U32.and(br, b1b)
  U32.and(U32.and(a, e), b1)

def KU.wq4(+pr: KU.Pr, +i: Nat) -> U32:
  +a = KU.pa(pr, i)
  +d = KU.pd(pr, i)
  +br = K.brmask(a)
  +ad = U32.and(a, d)
  +ado = U32.or(a, d)
  U32.or(ad, U32.and(ado, br))

def KU.wq5(+pr: KU.Pr, +i: Nat) -> U32:
  +a = KU.pa(pr, i)
  +d = KU.pd(pr, i)
  +br = K.brmask(a)
  U32.and(U32.and(a, d), br)

def KU.wq(+q: U32, +pr: KU.Pr, +i: Nat) -> U32:
  match q:
    case 0:
      KU.wq0(pr, i)
    case 1:
      KU.wq1(pr, i)
    case 2:
      KU.wq2(pr, i)
    case 3:
      KU.wq3(pr, i)
    case 4:
      KU.wq4(pr, i)
    case _:
      KU.wq5(pr, i)

def KU.rowSet(+t: EV.EV.Tr, +c: U32, +gg: U32, +i: U32, +pr: KU.Pr) ->
  EV.EV.Tr:
  EV.EV.vset(EV.EV.vset(EV.EV.vset(EV.EV.vset(EV.EV.vset(EV.EV.vset(t,
    P.pcell(c, gg, i, 0), KU.wq(0, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 1), KU.wq(1, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 2), KU.wq(2, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 3), KU.wq(3, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 4), KU.wq(4, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 5), KU.wq(5, pr, U32.to_nat(i)))

def KU.postView(+t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32, +k: U32) ->
  EV.EV.Tr:
  KU.rowSet(KU.rowSet(KU.rowSet(KU.rowSet(KU.rowSet(
    EV.EV.vset(t, K.kcell(c, gg), KU.resPr(pr, k)),
    c, gg, 0, pr), c, gg, 1, pr), c, gg, 2, pr), c, gg, 3, pr), c, gg, 4, pr)

def KU.FinishGoal(a: Array<U32>, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +k: U32) -> Data:
  {EV.EV.view(a) == KU.postView(t, pr, c, gg, k) : EV.EV.Tr}

# ---------------------------------------------------------------------------
# Section 16: the class bound follows from the result-cell value
# ---------------------------------------------------------------------------
#
# The remaining loop obligation is to show `k_upper` writes `KU.resPrOf(S, k)`.
# Once that cell value is known, the reference bound of Section 5 applies.

def KU.classes_le_of_res(+w: +List<Nat>, +S: +List<+List<Nat>>, +k: U32,
    +res: U32,
    +hw: {KU.word5_ok(w) == True{} : Bool},
    +hSa: {KU.all_lt32(S) == True{} : Bool},
    +hSl: {KU.all_len5(S) == True{} : Bool},
    +hk: {Nat.is_le(List.length(&2, +List<Nat>, S), U32.to_nat(k)) == True{}
         : Bool},
    +hres: {res == KU.resPrOf(S, k) : U32}) ->
  {Nat.is_le(KU.classes(w, S), U32.to_nat(res)) == True{} : Bool}:
  +hcode = KU.classes_le_code_min(w, S, k, hw, hSa, hSl, hk)
  +eunfold = KU.resPrOf_unfold(S, k)
  +ecode : {KU.resPrOf(S, k)
            == U32.min(U32.min(
                 U32.mul(U32.mul(U32.mul(U32.mul(
                   KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),
                     KU.prof_bu(S),KU.prof_cd(S)),
                   KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),
                     KU.prof_bu(S),KU.prof_cd(S))),
                   KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),
                     KU.prof_bu(S),KU.prof_cd(S))),
                   KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),
                     KU.prof_bu(S),KU.prof_cd(S))),
                   KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),
                     KU.prof_bu(S),KU.prof_cd(S))),
                 k), 243) : U32} =
    eunfold
  +eres : {res
           == U32.min(U32.min(
                U32.mul(U32.mul(U32.mul(U32.mul(
                  KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),
                    KU.prof_bu(S),KU.prof_cd(S)),
                  KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),
                    KU.prof_bu(S),KU.prof_cd(S))),
                  KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),
                    KU.prof_bu(S),KU.prof_cd(S))),
                  KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),
                    KU.prof_bu(S),KU.prof_cd(S))),
                  KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),
                    KU.prof_bu(S),KU.prof_cd(S))),
                k), 243) : U32} =
    Equal.trans(U32, res, KU.resPrOf(S, k),
      U32.min(U32.min(
        U32.mul(U32.mul(U32.mul(U32.mul(
          KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),
            KU.prof_bu(S),KU.prof_cd(S)),
          KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
        k), 243), hres, ecode)
  +etn : {U32.to_nat(res)
          == U32.to_nat(U32.min(U32.min(
               U32.mul(U32.mul(U32.mul(U32.mul(
                 KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),
                   KU.prof_bu(S),KU.prof_cd(S)),
                 KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),
                   KU.prof_bu(S),KU.prof_cd(S))),
                 KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),
                   KU.prof_bu(S),KU.prof_cd(S))),
                 KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),
                   KU.prof_bu(S),KU.prof_cd(S))),
                 KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),
                   KU.prof_bu(S),KU.prof_cd(S))),
               k), 243)) : Nat} =
    Equal.cong(U32, Nat, U32.to_nat, res,
      U32.min(U32.min(
        U32.mul(U32.mul(U32.mul(U32.mul(
          KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),
            KU.prof_bu(S),KU.prof_cd(S)),
          KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
        k), 243), eres)
  NatProof.Nat.is_le_eq_r(KU.classes(w, S),
    U32.to_nat(U32.min(U32.min(
      U32.mul(U32.mul(U32.mul(U32.mul(
        KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),
          KU.prof_bu(S),KU.prof_cd(S)),
        KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),
          KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),
          KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),
          KU.prof_bu(S),KU.prof_cd(S))),
        KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),
          KU.prof_bu(S),KU.prof_cd(S))),
      k), 243)), U32.to_nat(res), Equal.sym(Nat, U32.to_nat(res),
      U32.to_nat(U32.min(U32.min(
        U32.mul(U32.mul(U32.mul(U32.mul(
          KU.fctm(KU.prof_a(0n,S),KU.prof_e(0n,S),KU.prof_d(0n,S),
            KU.prof_bu(S),KU.prof_cd(S)),
          KU.fctm(KU.prof_a(1n,S),KU.prof_e(1n,S),KU.prof_d(1n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(2n,S),KU.prof_e(2n,S),KU.prof_d(2n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(3n,S),KU.prof_e(3n,S),KU.prof_d(3n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
          KU.fctm(KU.prof_a(4n,S),KU.prof_e(4n,S),KU.prof_d(4n,S),
            KU.prof_bu(S),KU.prof_cd(S))),
        k), 243)), etn), hcode)

# The shape of the final soundness statement, reduced to the result-cell
# equation the scan loop has to establish.
def KU.k_upper_sound_of_result(+w: +List<Nat>, +S: +List<+List<Nat>>, +k: U32,
    a: Array<U32>, +o: U32, +c: U32, +gg: U32,
    +hw: {KU.word5_ok(w) == True{} : Bool},
    +hSa: {KU.all_lt32(S) == True{} : Bool},
    +hSl: {KU.all_len5(S) == True{} : Bool},
    +hk: {Nat.is_le(List.length(&2, +List<Nat>, S), U32.to_nat(k)) == True{}
         : Bool},
    +hres: {EV.EV.vget(EV.EV.view(K.k_upper(a, o, k, c, gg)),
                      K.kcell(c, gg)) == KU.resPrOf(S, k) : U32}) ->
  {Nat.is_le(KU.classes(w, S),
     U32.to_nat(EV.EV.vget(EV.EV.view(K.k_upper(a, o, k, c, gg)),
       K.kcell(c, gg)))) == True{} : Bool}:
  +res : U32 = EV.EV.vget(EV.EV.view(K.k_upper(a, o, k, c, gg)),
    K.kcell(c, gg))
  KU.classes_le_of_res(w, S, k, res, hw, hSa, hSl, hk, hres)

# ---------------------------------------------------------------------------
# Section 17: the phase index of the loop, its fuel measure, and the invariant
# ---------------------------------------------------------------------------
#
# `k_upper` runs `kup` through the scan phases 0..8, the finish phases 9 and
# 17..20, and returns at phase 11. The phase is a `U32` inside the code, so the
# checker cannot open the recursion at a variable phase. The proofs therefore
# thread the phase as this enumeration; `KU.sph` is the `U32` the code passes,
# and a known constructor lets every step of the loop reduce by computation.

type KU.SPh is Data:
  K0{}
  K1{}
  K2{}
  K3{}
  K4{}
  K5{}
  K6{}
  K7{}
  K8{}
  F9{}
  F17{}
  F18{}
  F19{}
  F20{}
  FE{}

def KU.sph(p: KU.SPh) -> U32:
  match p:
    case K0{}:
      0
    case K1{}:
      1
    case K2{}:
      2
    case K3{}:
      3
    case K4{}:
      4
    case K5{}:
      5
    case K6{}:
      6
    case K7{}:
      7
    case K8{}:
      8
    case F9{}:
      9
    case F17{}:
      17
    case F18{}:
      18
    case F19{}:
      19
    case F20{}:
      20
    case FE{}:
      11

# Fuel still needed at phase `p` when `n` candidates follow the current one:
# `9 - ph` steps for the current candidate, nine per following candidate five
# steps for the finish (and `0 - ph` counts down through the finish as well).
def KU.needc(p: KU.SPh) -> Nat:
  match p:
    case K0{}:
      15n
    case K1{}:
      14n
    case K2{}:
      13n
    case K3{}:
      12n
    case K4{}:
      11n
    case K5{}:
      10n
    case K6{}:
      9n
    case K7{}:
      8n
    case K8{}:
      7n
    case F9{}:
      6n
    case F17{}:
      5n
    case F18{}:
      4n
    case F19{}:
      3n
    case F20{}:
      2n
    case FE{}:
      1n

# Nine per candidate, without multiplication (Nats are unary).
def KU.need9(+n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+r:
      Nat.add(9n, KU.need9(r))

def KU.need(p: KU.SPh, +R: +List<KU.Entry>) -> Nat:
  Nat.add(KU.needc(p), KU.need9(KU.elent(R)))

# `needc p <= need p R`.
def KU.needc_le_need(+p: KU.SPh, +R: +List<KU.Entry>) ->
  {Nat.is_le(KU.needc(p), KU.need(p, R)) == True{} : Bool}:
  NatProof.Nat.is_le_eq_r(KU.needc(p),
    Nat.add(KU.need9(KU.elent(R)), KU.needc(p)),
    KU.need(p, R),
    Equal.sym(Nat, Nat.add(KU.needc(p), KU.need9(KU.elent(R))),
      Nat.add(KU.need9(KU.elent(R)), KU.needc(p)),
      NatProof.NatPrf.add_comm(KU.needc(p), KU.need9(KU.elent(R)))),
    NatProof.Nat.is_le_add_self_l(KU.need9(KU.elent(R)), KU.needc(p)))

# Fuel 0 is impossible.
def KU.need_zero_absurd(+p: KU.SPh, +R: +List<KU.Entry>,
    +h: {Nat.is_le(KU.need(p, R), 0n) == True{} : Bool},
    +nz: {Nat.is_le(1n, KU.needc(p)) == True{} : Bool}) -> Empty:
  +h1 : {Nat.is_le(KU.needc(p), 0n) == True{} : Bool} =
    NatProof.Nat.is_le_trans(KU.needc(p), KU.need(p, R), 0n,
      KU.needc_le_need(p, R), h)
  +h2 : {Nat.is_le(1n, 0n) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, KU.needc(p), 0n, nz, h1)
  Logic.Proof.false_ne_true(h2)

# The prefix extended by the candidate being read.
def KU.pQ(+P: +List<+List<Nat>>, +w: +List<Nat>) -> +List<+List<Nat>>:
  List.append(&2, +List<Nat>, P, w <> Nil{})

# The profile record each phase has reached. The scan phases fold in the
# positions of `Q = P ++ [w]` in order; from phase 9 on the record is the
# whole candidate list's profile.
def KU.ProfS(p: KU.SPh, +P: +List<+List<Nat>>, +w: +List<Nat>,
    +S: +List<+List<Nat>>) -> KU.Pr:
  match p:
    case F9{}:
      KU.PrOf(S)
    case F17{}:
      KU.PrOf(S)
    case F18{}:
      KU.PrOf(S)
    case F19{}:
      KU.PrOf(S)
    case F20{}:
      KU.PrOf(S)
    case FE{}:
      KU.PrOf(S)
    case _:
      KU.PrScan(KU.sph(p), P, KU.pQ(P, w))

# The three non-profile fields the scan carries between phases.
def KU.eCand(s: KU.St) -> U32:
  match s:
    case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      cand

def KU.eM(s: KU.St) -> U32:
  match s:
    case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      m

def KU.eDup(s: KU.St) -> U32:
  match s:
    case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      dup

# The post-scan view after phase 9, 17, 18, 19 and 20 have written their rows.
# Each is `KU.postView`'s nesting truncated after the rows written so far, kept
# as one term so that unfolding it does not walk a chain of defs.
def KU.fv0(+t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32, +kn: U32) -> EV.EV.Tr:
  KU.rowSet(EV.EV.vset(t, K.kcell(c, gg), KU.resPr(pr, kn)), c, gg, 0, pr)

def KU.fv1(+t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32, +kn: U32) -> EV.EV.Tr:
  KU.rowSet(KU.rowSet(EV.EV.vset(t, K.kcell(c, gg), KU.resPr(pr, kn)),
    c, gg, 0, pr), c, gg, 1, pr)

def KU.fv2(+t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32, +kn: U32) -> EV.EV.Tr:
  KU.rowSet(KU.rowSet(KU.rowSet(EV.EV.vset(t, K.kcell(c, gg), KU.resPr(pr, kn)),
    c, gg, 0, pr), c, gg, 1, pr), c, gg, 2, pr)

def KU.fv3(+t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32, +kn: U32) -> EV.EV.Tr:
  KU.rowSet(KU.rowSet(KU.rowSet(KU.rowSet(
    EV.EV.vset(t, K.kcell(c, gg), KU.resPr(pr, kn)),
    c, gg, 0, pr), c, gg, 1, pr), c, gg, 2, pr), c, gg, 3, pr)

def KU.fv4(+t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32, +kn: U32) -> EV.EV.Tr:
  KU.rowSet(KU.rowSet(KU.rowSet(KU.rowSet(KU.rowSet(
    EV.EV.vset(t, K.kcell(c, gg), KU.resPr(pr, kn)),
    c, gg, 0, pr), c, gg, 1, pr), c, gg, 2, pr), c, gg, 3, pr), c, gg, 4, pr)

# The view read on entering each phase, from the view `t` on entering the loop.
# The post-scan views, one row at a time so that each phase compares with the
# next one by a single unfolding.
def KU.va0(+t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32, +kn: U32) -> EV.EV.Tr:
  KU.rowSet(EV.EV.vset(t, K.kcell(c, gg), KU.resPr(pr, kn)), c, gg, 0, pr)

def KU.va1(+t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32, +kn: U32) -> EV.EV.Tr:
  KU.rowSet(KU.va0(t, pr, c, gg, kn), c, gg, 1, pr)

def KU.va2(+t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32, +kn: U32) -> EV.EV.Tr:
  KU.rowSet(KU.va1(t, pr, c, gg, kn), c, gg, 2, pr)

def KU.va3(+t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32, +kn: U32) -> EV.EV.Tr:
  KU.rowSet(KU.va2(t, pr, c, gg, kn), c, gg, 3, pr)

def KU.va4(+t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32, +kn: U32) -> EV.EV.Tr:
  KU.rowSet(KU.va3(t, pr, c, gg, kn), c, gg, 4, pr)

# The post-scan view on entering each finish phase: the rows already written.
def KU.VAt(p: KU.SPh, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +kn: U32) -> EV.EV.Tr:
  match p:
    case F17{}:
      KU.va0(t, pr, c, gg, kn)
    case F18{}:
      KU.va1(t, pr, c, gg, kn)
    case F19{}:
      KU.va2(t, pr, c, gg, kn)
    case F20{}:
      KU.va3(t, pr, c, gg, kn)
    case FE{}:
      KU.va4(t, pr, c, gg, kn)
    case _:
      t

# Every phase needs at least one fuel unit.
def KU.needc_pos(p: KU.SPh) -> {Nat.is_le(1n, KU.needc(p)) == True{} : Bool}:
  match p:
    case K0{}:
      {==}
    case K1{}:
      {==}
    case K2{}:
      {==}
    case K3{}:
      {==}
    case K4{}:
      {==}
    case K5{}:
      {==}
    case K6{}:
      {==}
    case K7{}:
      {==}
    case K8{}:
      {==}
    case F9{}:
      {==}
    case F17{}:
      {==}
    case F18{}:
      {==}
    case F19{}:
      {==}
    case F20{}:
      {==}
    case FE{}:
      {==}

# The whole loop's goal: the view of the result is the post-scan record.
def KU.KFin(+t: EV.EV.Tr, +S: +List<+List<Nat>>, +c: U32, +gg: U32, +kn: U32,
    r: Array<U32>) -> Data:
  {EV.EV.view(r) == KU.va4(t, KU.PrOf(S), c, gg, kn) : EV.EV.Tr}

# `KU.G` is the loop's goal at a phase, as one type: the code's `kup` from here
# ends with the post-scan view. Written as a def so that the same goal can be
# named any number of times (a function parameter would be linear).
def KU.G(+t: EV.EV.Tr, +S: +List<+List<Nat>>, +c: U32, +gg: U32, +kn: U32,
    +fuel: Nat, +ph: U32, +j: U32, +o: U32, s: KU.St,
    rp: Array<U32> & U32) -> Data:
  KU.KFin(t, S, c, gg, kn, KU.kupS(fuel, ph, j, o, kn, c, gg, s, rp))

# The view `KU.rowSet` builds, cell by cell.
def KU.vrow(+t: EV.EV.Tr, +c: U32, +gg: U32, +i: U32, +pr: KU.Pr) -> EV.EV.Tr:
  KU.rowSet(t, c, gg, i, pr)

# Phase 11 hands the array back untouched.
def KU.kup_fe(s: KU.St, +fuel: Nat, +j: U32, +o: U32, +kn: U32, +c: U32,
    +gg: U32, rp: Array<U32> & U32) ->
  {KU.kupS(fuel, 11, j, o, kn, c, gg, s, rp)
   == Arr.Arr.fst(Array<U32>, U32, rp) : Array<U32>}:
  match s:
    case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      match fuel:
        case 0n:
          (a2p, +v) = rp
          {==}
        case 1n+f:
          (a2p, +v) = rp
          {==}

# The part of a profile row that is still to be written when cell `k` (and the
# cells after it) remain. `Array.set` applies its first write first, so the
# remaining writes nest to the right and each of these is its own term.
def KU.rest1(a: Array<U32>, +c: U32, +gg: U32, +i: U32, +pr: KU.Pr) ->
  Array<U32>:
  Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32,
    Array.set(U32, a, P.pcell(c, gg, i, 1), KU.wq(1, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 2), KU.wq(2, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 3), KU.wq(3, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 4), KU.wq(4, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 5), KU.wq(5, pr, U32.to_nat(i)))

def KU.rest2(a: Array<U32>, +c: U32, +gg: U32, +i: U32, +pr: KU.Pr) ->
  Array<U32>:
  Array.set(U32, Array.set(U32, Array.set(U32,
    Array.set(U32, a, P.pcell(c, gg, i, 2), KU.wq(2, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 3), KU.wq(3, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 4), KU.wq(4, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 5), KU.wq(5, pr, U32.to_nat(i)))

def KU.rest3(a: Array<U32>, +c: U32, +gg: U32, +i: U32, +pr: KU.Pr) ->
  Array<U32>:
  Array.set(U32, Array.set(U32,
    Array.set(U32, a, P.pcell(c, gg, i, 3), KU.wq(3, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 4), KU.wq(4, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 5), KU.wq(5, pr, U32.to_nat(i)))

def KU.rest4(a: Array<U32>, +c: U32, +gg: U32, +i: U32, +pr: KU.Pr) ->
  Array<U32>:
  Array.set(U32,
    Array.set(U32, a, P.pcell(c, gg, i, 4), KU.wq(4, pr, U32.to_nat(i))),
    P.pcell(c, gg, i, 5), KU.wq(5, pr, U32.to_nat(i)))

def KU.rest5(a: Array<U32>, +c: U32, +gg: U32, +i: U32, +pr: KU.Pr) ->
  Array<U32>:
  Array.set(U32, a, P.pcell(c, gg, i, 5), KU.wq(5, pr, U32.to_nat(i)))

# One whole profile row, the array the six `set_use` calls build.
def KU.rowArr(a: Array<U32>, +c: U32, +gg: U32, +i: U32, +pr: KU.Pr) ->
  Array<U32>:
  KU.rest1(Array.set(U32, a, P.pcell(c, gg, i, 0),
    KU.wq(0, pr, U32.to_nat(i))), c, gg, i, pr)

# The six row writes followed by the re-read of cell 0. The goal is the loop
# goal at the next phase with the read pair; the continuation receives the
# array after the row and its view, which is `KU.rowSet(m, ...)`.
def KU.row_read_use(+t: EV.EV.Tr, +S: +List<+List<Nat>>, +c: U32, +gg: U32,
    +kn: U32, +fuel: Nat, +ph: U32, +j: U32, +o: U32, s: KU.St,
    a: Array<U32>, +i: U32, +pr: KU.Pr, +m: EV.EV.Tr,
    +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> -> @w: U32 ->
       {EV.EV.view(b) == KU.rowSet(m, c, gg, i, pr) : EV.EV.Tr} ->
       KU.G(t, S, c, gg, kn, fuel, ph, j, o, s, (b, w))) ->
  KU.G(t, S, c, gg, kn, fuel, ph, j, o, s,
    Array.get(U32, KU.rowArr(a, c, gg, i, pr), 0)):
  TW.TW.set_use(
    b => KU.G(t, S, c, gg, kn, fuel, ph, j, o, s,
      Array.get(U32, KU.rest1(b, c, gg, i, pr), 0)),
    a, P.pcell(c, gg, i, 0), KU.wq(0, pr, U32.to_nat(i)), m, evm,
    b0 => e0 => ev0 =>
      TW.TW.set_use(
        b => KU.G(t, S, c, gg, kn, fuel, ph, j, o, s,
          Array.get(U32, KU.rest2(b, c, gg, i, pr), 0)),
        b0, P.pcell(c, gg, i, 1), KU.wq(1, pr, U32.to_nat(i)),
        EV.EV.vset(m, P.pcell(c, gg, i, 0), KU.wq(0, pr, U32.to_nat(i))),
        ev0,
        b1 => e1 => ev1 =>
          TW.TW.set_use(
            b => KU.G(t, S, c, gg, kn, fuel, ph, j, o, s,
              Array.get(U32, KU.rest3(b, c, gg, i, pr), 0)),
            b1, P.pcell(c, gg, i, 2), KU.wq(2, pr, U32.to_nat(i)),
            EV.EV.vset(
              EV.EV.vset(m, P.pcell(c, gg, i, 0), KU.wq(0, pr, U32.to_nat(i))),
              P.pcell(c, gg, i, 1), KU.wq(1, pr, U32.to_nat(i))),
            ev1,
            b2 => e2 => ev2 =>
              TW.TW.set_use(
                b => KU.G(t, S, c, gg, kn, fuel, ph, j, o, s,
                  Array.get(U32, KU.rest4(b, c, gg, i, pr), 0)),
                b2, P.pcell(c, gg, i, 3), KU.wq(3, pr, U32.to_nat(i)),
                EV.EV.vset(
                  EV.EV.vset(
                    EV.EV.vset(m, P.pcell(c, gg, i, 0),
                      KU.wq(0, pr, U32.to_nat(i))),
                    P.pcell(c, gg, i, 1), KU.wq(1, pr, U32.to_nat(i))),
                  P.pcell(c, gg, i, 2), KU.wq(2, pr, U32.to_nat(i))),
                ev2,
                b3 => e3 => ev3 =>
                  TW.TW.set_use(
                    b => KU.G(t, S, c, gg, kn, fuel, ph, j, o, s,
                      Array.get(U32, KU.rest5(b, c, gg, i, pr), 0)),
                    b3, P.pcell(c, gg, i, 4), KU.wq(4, pr, U32.to_nat(i)),
                    EV.EV.vset(
                      EV.EV.vset(
                        EV.EV.vset(
                          EV.EV.vset(m, P.pcell(c, gg, i, 0),
                            KU.wq(0, pr, U32.to_nat(i))),
                          P.pcell(c, gg, i, 1), KU.wq(1, pr, U32.to_nat(i))),
                        P.pcell(c, gg, i, 2), KU.wq(2, pr, U32.to_nat(i))),
                      P.pcell(c, gg, i, 3), KU.wq(3, pr, U32.to_nat(i))),
                    ev3,
                    b4 => e4 => ev4 =>
                      TW.TW.set_use(
                        b => KU.G(t, S, c, gg, kn, fuel, ph, j, o, s,
                          Array.get(U32, b, 0)),
                        b4, P.pcell(c, gg, i, 5), KU.wq(5, pr, U32.to_nat(i)),
                        EV.EV.vset(
                          EV.EV.vset(
                            EV.EV.vset(
                              EV.EV.vset(
                                EV.EV.vset(m, P.pcell(c, gg, i, 0),
                                  KU.wq(0, pr, U32.to_nat(i))),
                                P.pcell(c, gg, i, 1),
                                KU.wq(1, pr, U32.to_nat(i))),
                              P.pcell(c, gg, i, 2),
                              KU.wq(2, pr, U32.to_nat(i))),
                            P.pcell(c, gg, i, 3), KU.wq(3, pr, U32.to_nat(i))),
                          P.pcell(c, gg, i, 4), KU.wq(4, pr, U32.to_nat(i))),
                        ev4,
                        b5 => e5 => ev5 =>
                          TW.TW.read_use(
                            q => KU.G(t, S, c, gg, kn, fuel, ph, j, o, s, q),
                            b5, 0,
                            EV.EV.vset(
                              EV.EV.vset(
                                EV.EV.vset(
                                  EV.EV.vset(
                                    EV.EV.vset(
                                      EV.EV.vset(m, P.pcell(c, gg, i, 0),
                                        KU.wq(0, pr, U32.to_nat(i))),
                                      P.pcell(c, gg, i, 1),
                                      KU.wq(1, pr, U32.to_nat(i))),
                                    P.pcell(c, gg, i, 2),
                                    KU.wq(2, pr, U32.to_nat(i))),
                                  P.pcell(c, gg, i, 3),
                                  KU.wq(3, pr, U32.to_nat(i))),
                                P.pcell(c, gg, i, 4),
                                KU.wq(4, pr, U32.to_nat(i))),
                              P.pcell(c, gg, i, 5), KU.wq(5, pr, U32.to_nat(i))),
                            ev5,
                            b6 => +w6 => e6 => ev6 => ew6 => k(b6, w6, ev6))))))))

# Fuel 0 is impossible at every phase.
def KU.kup_zero(+p: KU.SPh, +j: U32, +o: U32, +kn: U32, +c: U32, +gg: U32,
    s: KU.St, rp: Array<U32> & U32, +R: +List<KU.Entry>, +t: EV.EV.Tr,
    +S: +List<+List<Nat>>,
    +hneed: {Nat.is_le(KU.need(p, R), 0n) == True{} : Bool}) ->
  KU.G(t, S, c, gg, kn, 0n, KU.sph(p), j, o, s, rp):
  match p:
    case K0{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 0, j, o, s, rp),
        KU.need_zero_absurd(K0{}, R, hneed, {==}))
    case K1{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 1, j, o, s, rp),
        KU.need_zero_absurd(K1{}, R, hneed, {==}))
    case K2{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 2, j, o, s, rp),
        KU.need_zero_absurd(K2{}, R, hneed, {==}))
    case K3{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 3, j, o, s, rp),
        KU.need_zero_absurd(K3{}, R, hneed, {==}))
    case K4{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 4, j, o, s, rp),
        KU.need_zero_absurd(K4{}, R, hneed, {==}))
    case K5{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 5, j, o, s, rp),
        KU.need_zero_absurd(K5{}, R, hneed, {==}))
    case K6{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 6, j, o, s, rp),
        KU.need_zero_absurd(K6{}, R, hneed, {==}))
    case K7{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 7, j, o, s, rp),
        KU.need_zero_absurd(K7{}, R, hneed, {==}))
    case K8{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 8, j, o, s, rp),
        KU.need_zero_absurd(K8{}, R, hneed, {==}))
    case F9{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 9, j, o, s, rp),
        KU.need_zero_absurd(F9{}, R, hneed, {==}))
    case F17{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 17, j, o, s, rp),
        KU.need_zero_absurd(F17{}, R, hneed, {==}))
    case F18{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 18, j, o, s, rp),
        KU.need_zero_absurd(F18{}, R, hneed, {==}))
    case F19{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 19, j, o, s, rp),
        KU.need_zero_absurd(F19{}, R, hneed, {==}))
    case F20{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 20, j, o, s, rp),
        KU.need_zero_absurd(F20{}, R, hneed, {==}))
    case FE{}:
      Empty.absurd(KU.G(t, S, c, gg, kn, 0n, 11, j, o, s, rp),
        KU.need_zero_absurd(FE{}, R, hneed, {==}))

# ---------------------------------------------------------------------------
# Section 18: the fuel induction over the fifteen phases of `kup`
# ---------------------------------------------------------------------------
#
# The loop carries the code's 21 registers as one `KU.St`, the phase as
# `KU.SPh`, and the reference prefix/scan invariant. `ecV`, `emV`, `edV` and
# `exV` name the value a register (or the read pair) must hold at each phase;
# their equations are the small per-phase facts the step bodies use.

def KU.ecV(p: KU.SPh, +id: U32, +cid: U32) -> U32:
  match p:
    case K2{}:
      id
    case K3{}:
      id
    case K4{}:
      id
    case K5{}:
      id
    case K6{}:
      id
    case K7{}:
      id
    case K8{}:
      id
    case F9{}:
      id
    case F17{}:
      id
    case F18{}:
      id
    case F19{}:
      id
    case F20{}:
      id
    case FE{}:
      id
    case _:
      cid

def KU.emV(p: KU.SPh, +w: +List<Nat>, +mw: U32) -> U32:
  match p:
    case K3{}:
      KU.mask_of(w)
    case K4{}:
      KU.mask_of(w)
    case K5{}:
      KU.mask_of(w)
    case K6{}:
      KU.mask_of(w)
    case K7{}:
      KU.mask_of(w)
    case K8{}:
      KU.mask_of(w)
    case F9{}:
      KU.mask_of(w)
    case F17{}:
      KU.mask_of(w)
    case F18{}:
      KU.mask_of(w)
    case F19{}:
      KU.mask_of(w)
    case F20{}:
      KU.mask_of(w)
    case FE{}:
      KU.mask_of(w)
    case _:
      mw

def KU.edV(p: KU.SPh, +w: +List<Nat>, +dw: U32) -> U32:
  match p:
    case K4{}:
      KU.dup_of(w)
    case K5{}:
      KU.dup_of(w)
    case K6{}:
      KU.dup_of(w)
    case K7{}:
      KU.dup_of(w)
    case K8{}:
      KU.dup_of(w)
    case F9{}:
      KU.dup_of(w)
    case F17{}:
      KU.dup_of(w)
    case F18{}:
      KU.dup_of(w)
    case F19{}:
      KU.dup_of(w)
    case F20{}:
      KU.dup_of(w)
    case FE{}:
      KU.dup_of(w)
    case _:
      dw

def KU.exV(p: KU.SPh, +id: U32, +w: +List<Nat>, +vid: U32) -> U32:
  match p:
    case K1{}:
      id
    case K2{}:
      KU.mask_of(w)
    case K3{}:
      KU.dup_of(w)
    case K4{}:
      KU.nbit(KU.nth(0n, w))
    case K5{}:
      KU.nbit(KU.nth(1n, w))
    case K6{}:
      KU.nbit(KU.nth(2n, w))
    case K7{}:
      KU.nbit(KU.nth(3n, w))
    case K8{}:
      KU.nbit(KU.nth(4n, w))
    case _:
      vid

def KU.setCmCaSt(s: KU.St, +v: U32) -> KU.St:
  match s:
    case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      St{cand, v, dup, U32.or(cm, v), U32.and(ca, v), cd,
         a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}

def KU.setCdSt(s: KU.St, +v: U32) -> KU.St:
  match s:
    case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      St{cand, m, v, cm, ca, U32.or(cd, v),
         a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}

def KU.setPos0(s: KU.St, +v: U32, +m: U32, +dup: U32) -> KU.St:
  match s:
    case St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      St{cand, m0, dup0, cm, ca, cd,
         U32.or(a0, v), a1, a2, a3, a4,
         U32.or(e0, U32.and(m, U32.xor(v, K.maxu()))), e1, e2, e3, e4,
         U32.or(d0, U32.and(dup, U32.xor(v, K.maxu()))), d1, d2, d3, d4}

def KU.setPos1(s: KU.St, +v: U32, +m: U32, +dup: U32) -> KU.St:
  match s:
    case St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      St{cand, m0, dup0, cm, ca, cd,
         a0, U32.or(a1, v), a2, a3, a4,
         e0, U32.or(e1, U32.and(m, U32.xor(v, K.maxu()))), e2, e3, e4,
         d0, U32.or(d1, U32.and(dup, U32.xor(v, K.maxu()))), d2, d3, d4}

def KU.setPos2(s: KU.St, +v: U32, +m: U32, +dup: U32) -> KU.St:
  match s:
    case St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      St{cand, m0, dup0, cm, ca, cd,
         a0, a1, U32.or(a2, v), a3, a4,
         e0, e1, U32.or(e2, U32.and(m, U32.xor(v, K.maxu()))), e3, e4,
         d0, d1, U32.or(d2, U32.and(dup, U32.xor(v, K.maxu()))), d3, d4}

def KU.setPos3(s: KU.St, +v: U32, +m: U32, +dup: U32) -> KU.St:
  match s:
    case St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      St{cand, m0, dup0, cm, ca, cd,
         a0, a1, a2, U32.or(a3, v), a4,
         e0, e1, e2, U32.or(e3, U32.and(m, U32.xor(v, K.maxu()))), e4,
         d0, d1, d2, U32.or(d3, U32.and(dup, U32.xor(v, K.maxu()))), d4}

def KU.setPos4(s: KU.St, +v: U32, +m: U32, +dup: U32) -> KU.St:
  match s:
    case St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      St{cand, m0, dup0, cm, ca, cd,
         a0, a1, a2, a3, U32.or(a4, v),
         e0, e1, e2, e3, U32.or(e4, U32.and(m, U32.xor(v, K.maxu()))),
         d0, d1, d2, d3, U32.or(d4, U32.and(dup, U32.xor(v, K.maxu())))}

def KU.st2_eq(+s: KU.St, +v: U32, +w: +List<Nat>,
    +hv: {v == KU.mask_of(w) : U32}) ->
  {KU.prj(KU.setCmCaSt(s, v)) == KU.st2(KU.prj(s), w) : KU.Pr}:
  match s:
    case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      +hv2 : {KU.mask_of(w) == v : U32} =
        Equal.sym(U32, v, KU.mask_of(w), hv)
      %hv2 : {KU.prj(KU.setCmCaSt(St{cand, m, dup, cm, ca, cd,
                        a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
                        d0, d1, d2, d3, d4}, _))
               == KU.st2(KU.prj(St{cand, m, dup, cm, ca, cd,
                        a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
                        d0, d1, d2, d3, d4}), w) : KU.Pr}
      {==}

def KU.st3_eq(+s: KU.St, +v: U32, +w: +List<Nat>,
    +hv: {v == KU.dup_of(w) : U32}) ->
  {KU.prj(KU.setCdSt(s, v)) == KU.st3(KU.prj(s), w) : KU.Pr}:
  match s:
    case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      +hv2 : {KU.dup_of(w) == v : U32} =
        Equal.sym(U32, v, KU.dup_of(w), hv)
      %hv2 : {KU.prj(KU.setCdSt(St{cand, m, dup, cm, ca, cd,
                        a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
                        d0, d1, d2, d3, d4}, _))
               == KU.st3(KU.prj(St{cand, m, dup, cm, ca, cd,
                        a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
                        d0, d1, d2, d3, d4}), w) : KU.Pr}
      {==}

def KU.stp0_eq(+s: KU.St, +v: U32, +m: U32, +dup: U32, +w: +List<Nat>,
    +hv: {v == KU.nbit(KU.nth(0n, w)) : U32},
    +hm: {m == KU.mask_of(w) : U32},
    +hd: {dup == KU.dup_of(w) : U32}) ->
  {KU.prj(KU.setPos0(s, v, m, dup)) == KU.stp(KU.prj(s), 0n, w) : KU.Pr}:
  match s:
    case St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      +hv2 : {KU.nbit(KU.nth(0n, w)) == v : U32} =
        Equal.sym(U32, v, KU.nbit(KU.nth(0n, w)), hv)
      +hm2 : {KU.mask_of(w) == m : U32} =
        Equal.sym(U32, m, KU.mask_of(w), hm)
      +hd2 : {KU.dup_of(w) == dup : U32} =
        Equal.sym(U32, dup, KU.dup_of(w), hd)
      %hv2 : {KU.prj(KU.setPos0(St{cand, m0, dup0, cm, ca, cd,
                        a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
                        d0, d1, d2, d3, d4}, _, m, dup))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd,
                        a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
                        d0, d1, d2, d3, d4}), 0n, w) : KU.Pr}
      %hm2 : {KU.prj(KU.setPos0(St{cand, m0, dup0, cm, ca, cd,
                        a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
                        d0, d1, d2, d3, d4}, KU.nbit(KU.nth(0n, w)), _, dup))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd,
                        a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
                        d0, d1, d2, d3, d4}), 0n, w) : KU.Pr}
      %hd2 : {KU.prj(KU.setPos0(St{cand, m0, dup0, cm, ca, cd,
                        a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
                        d0, d1, d2, d3, d4}, KU.nbit(KU.nth(0n, w)),
                        KU.mask_of(w), _))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd,
                        a0, a1, a2, a3, a4, e0, e1, e2, e3, e4,
                        d0, d1, d2, d3, d4}), 0n, w) : KU.Pr}
      {==}

def KU.stp1_eq(+s: KU.St, +v: U32, +m: U32, +dup: U32, +w: +List<Nat>,
    +hv: {v == KU.nbit(KU.nth(1n, w)) : U32},
    +hm: {m == KU.mask_of(w) : U32},
    +hd: {dup == KU.dup_of(w) : U32}) ->
  {KU.prj(KU.setPos1(s, v, m, dup)) == KU.stp(KU.prj(s), 1n, w) : KU.Pr}:
  match s:
    case St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      +hv2 : {KU.nbit(KU.nth(1n, w)) == v : U32} =
        Equal.sym(U32, v, KU.nbit(KU.nth(1n, w)), hv)
      +hm2 : {KU.mask_of(w) == m : U32} =
        Equal.sym(U32, m, KU.mask_of(w), hm)
      +hd2 : {KU.dup_of(w) == dup : U32} =
        Equal.sym(U32, dup, KU.dup_of(w), hd)
      %hv2 : {KU.prj(KU.setPos1(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, _, m, dup))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}), 1n, w) : KU.Pr}
      %hm2 : {KU.prj(KU.setPos1(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, KU.nbit(KU.nth(1n, w)), _, dup))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}), 1n, w) : KU.Pr}
      %hd2 : {KU.prj(KU.setPos1(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, KU.nbit(KU.nth(1n, w)), KU.mask_of(w), _))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}), 1n, w) : KU.Pr}
      {==}

def KU.stp2_eq(+s: KU.St, +v: U32, +m: U32, +dup: U32, +w: +List<Nat>,
    +hv: {v == KU.nbit(KU.nth(2n, w)) : U32},
    +hm: {m == KU.mask_of(w) : U32},
    +hd: {dup == KU.dup_of(w) : U32}) ->
  {KU.prj(KU.setPos2(s, v, m, dup)) == KU.stp(KU.prj(s), 2n, w) : KU.Pr}:
  match s:
    case St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      +hv2 : {KU.nbit(KU.nth(2n, w)) == v : U32} =
        Equal.sym(U32, v, KU.nbit(KU.nth(2n, w)), hv)
      +hm2 : {KU.mask_of(w) == m : U32} =
        Equal.sym(U32, m, KU.mask_of(w), hm)
      +hd2 : {KU.dup_of(w) == dup : U32} =
        Equal.sym(U32, dup, KU.dup_of(w), hd)
      %hv2 : {KU.prj(KU.setPos2(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, _, m, dup))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}), 2n, w) : KU.Pr}
      %hm2 : {KU.prj(KU.setPos2(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, KU.nbit(KU.nth(2n, w)), _, dup))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}), 2n, w) : KU.Pr}
      %hd2 : {KU.prj(KU.setPos2(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, KU.nbit(KU.nth(2n, w)), KU.mask_of(w), _))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}), 2n, w) : KU.Pr}
      {==}

def KU.stp3_eq(+s: KU.St, +v: U32, +m: U32, +dup: U32, +w: +List<Nat>,
    +hv: {v == KU.nbit(KU.nth(3n, w)) : U32},
    +hm: {m == KU.mask_of(w) : U32},
    +hd: {dup == KU.dup_of(w) : U32}) ->
  {KU.prj(KU.setPos3(s, v, m, dup)) == KU.stp(KU.prj(s), 3n, w) : KU.Pr}:
  match s:
    case St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      +hv2 : {KU.nbit(KU.nth(3n, w)) == v : U32} =
        Equal.sym(U32, v, KU.nbit(KU.nth(3n, w)), hv)
      +hm2 : {KU.mask_of(w) == m : U32} =
        Equal.sym(U32, m, KU.mask_of(w), hm)
      +hd2 : {KU.dup_of(w) == dup : U32} =
        Equal.sym(U32, dup, KU.dup_of(w), hd)
      %hv2 : {KU.prj(KU.setPos3(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, _, m, dup))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}), 3n, w) : KU.Pr}
      %hm2 : {KU.prj(KU.setPos3(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, KU.nbit(KU.nth(3n, w)), _, dup))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}), 3n, w) : KU.Pr}
      %hd2 : {KU.prj(KU.setPos3(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, KU.nbit(KU.nth(3n, w)), KU.mask_of(w), _))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}), 3n, w) : KU.Pr}
      {==}

def KU.stp4_eq(+s: KU.St, +v: U32, +m: U32, +dup: U32, +w: +List<Nat>,
    +hv: {v == KU.nbit(KU.nth(4n, w)) : U32},
    +hm: {m == KU.mask_of(w) : U32},
    +hd: {dup == KU.dup_of(w) : U32}) ->
  {KU.prj(KU.setPos4(s, v, m, dup)) == KU.stp(KU.prj(s), 4n, w) : KU.Pr}:
  match s:
    case St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      +hv2 : {KU.nbit(KU.nth(4n, w)) == v : U32} =
        Equal.sym(U32, v, KU.nbit(KU.nth(4n, w)), hv)
      +hm2 : {KU.mask_of(w) == m : U32} =
        Equal.sym(U32, m, KU.mask_of(w), hm)
      +hd2 : {KU.dup_of(w) == dup : U32} =
        Equal.sym(U32, dup, KU.dup_of(w), hd)
      %hv2 : {KU.prj(KU.setPos4(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, _, m, dup))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}), 4n, w) : KU.Pr}
      %hm2 : {KU.prj(KU.setPos4(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, KU.nbit(KU.nth(4n, w)), _, dup))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}), 4n, w) : KU.Pr}
      %hd2 : {KU.prj(KU.setPos4(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, KU.nbit(KU.nth(4n, w)), KU.mask_of(w), _))
               == KU.stp(KU.prj(St{cand, m0, dup0, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}), 4n, w) : KU.Pr}
      {==}

def KU.lt_add_succ(+n: Nat, +e: Nat) ->
  {Nat.is_lt(n, Nat.add(n, Nat.add(1n, e))) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      KU.lt_add_succ(np, e)

def KU.succ_add_pos(+n: Nat, +e: Nat,
    +h: {Nat.is_lt(n, Nat.add(n, e)) == True{} : Bool}) ->
  {Nat.is_lt(0n, e) == True{} : Bool}:
  match e:
    case 0n:
      +h0 : {Nat.is_lt(n, n) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(n, n), Nat.is_lt(n, Nat.add(n, 0n)),
          True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(n, z), n, Nat.add(n, 0n),
            Equal.sym(Nat, Nat.add(n, 0n), n, NatProof.NatPrf.add_zero(n))),
          h)
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        NatProof.Nat.not_lt_self(n, h0))
    case 1n+ep:
      {==}

def KU.succ_add_zero(+n: Nat, +e: Nat,
    +h: {Nat.is_lt(n, Nat.add(n, e)) == False{} : Bool}) ->
  {e == 0n : Nat}:
  match e:
    case 0n:
      {==}
    case 1n+ep:
      Empty.absurd({1n+ep == 0n : Nat},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{},
          Nat.is_lt(n, Nat.add(n, Nat.add(1n, ep))), True{},
          Equal.sym(Bool, Nat.is_lt(n, Nat.add(n, Nat.add(1n, ep))), False{},
            h),
          KU.lt_add_succ(n, ep))))

def KU.lenw_decomp(+P: +List<+List<Nat>>, +w: +List<Nat>, +R: +List<KU.Entry>,
    +S: +List<+List<Nat>>, +j: U32,
    +eS: {List.append(&2, +List<Nat>, P, w <> KU.ewords(R)) == S
          : +List<+List<Nat>>},
    +eJ: {U32.to_nat(j) == KU.lenw(P) : Nat},
    +hj: {U32.to_nat(U32.inc(j)) == Nat.add(1n, U32.to_nat(j)) : Nat}) ->
  {KU.lenw(S)
   == Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)) : Nat}:
  +eSlen : {KU.lenw(S)
            == KU.lenw(List.append(&2, +List<Nat>, P, w <> KU.ewords(R)))
            : Nat} =
    Equal.cong(+List<+List<Nat>>, Nat, z => KU.lenw(z),
      S, List.append(&2, +List<Nat>, P, w <> KU.ewords(R)),
      Equal.sym(+List<+List<Nat>>, List.append(&2, +List<Nat>, P,
        w <> KU.ewords(R)), S, eS))
  +e1 : {KU.lenw(List.append(&2, +List<Nat>, P, w <> KU.ewords(R)))
         == Nat.add(KU.lenw(P), KU.lenw(w <> KU.ewords(R))) : Nat} =
    KU.lenw_append(P, w <> KU.ewords(R))
  +et : {KU.lenw(w <> KU.ewords(R)) == Nat.add(1n, KU.elent(R)) : Nat} =
    Equal.trans(Nat, KU.lenw(w <> KU.ewords(R)),
      Nat.add(1n, KU.lenw(KU.ewords(R))), Nat.add(1n, KU.elent(R)),
      {==},
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), KU.lenw(KU.ewords(R)),
        KU.elent(R), KU.lenw_ewords(R)))
  +e2 : {KU.lenw(List.append(&2, +List<Nat>, P, w <> KU.ewords(R)))
         == Nat.add(U32.to_nat(j), Nat.add(1n, KU.elent(R))) : Nat} =
    Equal.trans(Nat,
      KU.lenw(List.append(&2, +List<Nat>, P, w <> KU.ewords(R))),
      Nat.add(KU.lenw(P), KU.lenw(w <> KU.ewords(R))),
      Nat.add(U32.to_nat(j), Nat.add(1n, KU.elent(R))),
      e1,
      Equal.trans(Nat, Nat.add(KU.lenw(P), KU.lenw(w <> KU.ewords(R))),
        Nat.add(U32.to_nat(j), KU.lenw(w <> KU.ewords(R))),
        Nat.add(U32.to_nat(j), Nat.add(1n, KU.elent(R))),
        Equal.cong(Nat, Nat, z => Nat.add(z, KU.lenw(w <> KU.ewords(R))),
          KU.lenw(P), U32.to_nat(j), Equal.sym(Nat, U32.to_nat(j),
            KU.lenw(P), eJ)),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(j), z),
          KU.lenw(w <> KU.ewords(R)), Nat.add(1n, KU.elent(R)), et)))
  +e3 : {Nat.add(U32.to_nat(j), Nat.add(1n, KU.elent(R)))
         == Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)) : Nat} =
    Equal.trans(Nat, Nat.add(U32.to_nat(j), Nat.add(1n, KU.elent(R))),
      Nat.add(Nat.add(U32.to_nat(j), 1n), KU.elent(R)),
      Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)),
      Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(j), 1n), KU.elent(R)),
        Nat.add(U32.to_nat(j), Nat.add(1n, KU.elent(R))),
        NatProof.NatPrf.add_assoc(U32.to_nat(j), 1n, KU.elent(R))),
      Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(j), 1n), KU.elent(R)),
        Nat.add(Nat.add(1n, U32.to_nat(j)), KU.elent(R)),
        Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)),
        Equal.cong(Nat, Nat, z => Nat.add(z, KU.elent(R)),
          Nat.add(U32.to_nat(j), 1n), Nat.add(1n, U32.to_nat(j)),
          NatProof.NatPrf.add_comm(U32.to_nat(j), 1n)),
        Equal.cong(Nat, Nat, z => Nat.add(z, KU.elent(R)),
          Nat.add(1n, U32.to_nat(j)), U32.to_nat(U32.inc(j)),
          Equal.sym(Nat, U32.to_nat(U32.inc(j)),
            Nat.add(1n, U32.to_nat(j)), hj))))
  Equal.trans(Nat, KU.lenw(S),
    Nat.add(U32.to_nat(j), Nat.add(1n, KU.elent(R))),
    Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)),
    Equal.trans(Nat, KU.lenw(S),
      KU.lenw(List.append(&2, +List<Nat>, P, w <> KU.ewords(R))),
      Nat.add(U32.to_nat(j), Nat.add(1n, KU.elent(R))), eSlen, e2),
    e3)

def KU.hok_nat(+o: U32, +kn: U32,
    +ho: {U32.is_lt(o, 1073741824) == True{} : Bool},
    +hkn: {U32.is_lt(kn, 1073741824) == True{} : Bool},
    +hok: {U32.is_lt(U32.add(o, kn), 1073741824) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(U32.to_nat(o), U32.to_nat(kn)),
             U32.to_nat(1073741824)) == True{} : Bool}:
  +hokN : {Nat.is_lt(U32.to_nat(U32.add(o, kn)),
                    U32.to_nat(1073741824)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.add(o, kn)),
        U32.to_nat(1073741824)), U32.is_lt(U32.add(o, kn), 1073741824),
      True{},
      Equal.sym(Bool, U32.is_lt(U32.add(o, kn), 1073741824),
        Nat.is_lt(U32.to_nat(U32.add(o, kn)), U32.to_nat(1073741824)),
        FU.FU.u32_is_lt_nat(U32.add(o, kn), 1073741824)),
      hok)
  +eadd : {U32.to_nat(U32.add(o, kn))
           == Nat.add(U32.to_nat(o), U32.to_nat(kn)) : Nat} =
    GL.GL.add_nat(o, kn, ho, hkn)
  Equal.trans(Bool,
    Nat.is_lt(Nat.add(U32.to_nat(o), U32.to_nat(kn)),
      U32.to_nat(1073741824)),
    Nat.is_lt(U32.to_nat(U32.add(o, kn)), U32.to_nat(1073741824)),
    True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(1073741824)),
      Nat.add(U32.to_nat(o), U32.to_nat(kn)),
      U32.to_nat(U32.add(o, kn)),
      Equal.sym(Nat, U32.to_nat(U32.add(o, kn)),
        Nat.add(U32.to_nat(o), U32.to_nat(kn)), eadd)),
    hokN)

def KU.bound_o(+o: U32, +kn: U32,
    +ho: {U32.is_lt(o, 1073741824) == True{} : Bool},
    +hkn: {U32.is_lt(kn, 1073741824) == True{} : Bool},
    +hok: {U32.is_lt(U32.add(o, kn), 1073741824) == True{} : Bool}) ->
  {U32.is_lt(o, 1073741824) == True{} : Bool}:
  +hokA =KU.hok_nat(o, kn, ho, hkn, hok)
  +hleO : {Nat.is_le(U32.to_nat(o),
             Nat.add(U32.to_nat(o), U32.to_nat(kn))) == True{} : Bool} =
    FT.FT.nat_le_add_l(U32.to_nat(o), U32.to_nat(kn))
  +holtO : {Nat.is_lt(U32.to_nat(o), U32.to_nat(1073741824))
            == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(U32.to_nat(o),
      Nat.add(U32.to_nat(o), U32.to_nat(kn)),
      U32.to_nat(1073741824), hleO, hokA)
  Equal.trans(Bool, U32.is_lt(o, 1073741824),
    Nat.is_lt(U32.to_nat(o), U32.to_nat(1073741824)), True{},
    FU.FU.u32_is_lt_nat(o, 1073741824), holtO)

def KU.bound_j(+j: U32, +kn: U32,
    +hkn: {U32.is_lt(kn, 1073741824) == True{} : Bool},
    +eJK: {U32.is_lt(j, kn) == True{} : Bool}) ->
  {U32.is_lt(j, 1073741824) == True{} : Bool}:
  +hjk : {Nat.is_lt(U32.to_nat(j), U32.to_nat(kn)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), U32.to_nat(kn)),
      U32.is_lt(j, kn), True{},
      Equal.sym(Bool, U32.is_lt(j, kn),
        Nat.is_lt(U32.to_nat(j), U32.to_nat(kn)),
        FU.FU.u32_is_lt_nat(j, kn)), eJK)
  +hknN : {Nat.is_lt(U32.to_nat(kn), U32.to_nat(1073741824))
           == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(kn), U32.to_nat(1073741824)),
      U32.is_lt(kn, 1073741824), True{},
      Equal.sym(Bool, U32.is_lt(kn, 1073741824),
        Nat.is_lt(U32.to_nat(kn), U32.to_nat(1073741824)),
        FU.FU.u32_is_lt_nat(kn, 1073741824)), hkn)
  +hknLe : {Nat.is_le(U32.to_nat(kn), U32.to_nat(1073741824))
            == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(U32.to_nat(kn), U32.to_nat(1073741824), hknN)
  +hjb : {Nat.is_lt(U32.to_nat(j), U32.to_nat(1073741824))
          == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(j), U32.to_nat(kn),
      U32.to_nat(1073741824), hjk, hknLe)
  Equal.trans(Bool, U32.is_lt(j, 1073741824),
    Nat.is_lt(U32.to_nat(j), U32.to_nat(1073741824)), True{},
    FU.FU.u32_is_lt_nat(j, 1073741824), hjb)

def KU.bound_inc(+j: U32, +kn: U32,
    +hkn: {U32.is_lt(kn, 1073741824) == True{} : Bool},
    +hinc: {U32.is_lt(U32.inc(j), kn) == True{} : Bool}) ->
  {U32.is_lt(U32.inc(j), 1073741824) == True{} : Bool}:
  GL.GL.lt_lt_trans(U32.inc(j), kn, 1073741824, hinc, hkn)
def KU.bound_add(+o: U32, +j: U32, +kn: U32,
    +ho: {U32.is_lt(o, 1073741824) == True{} : Bool},
    +hkn: {U32.is_lt(kn, 1073741824) == True{} : Bool},
    +hok: {U32.is_lt(U32.add(o, kn), 1073741824) == True{} : Bool},
    +hj: {U32.is_lt(j, 1073741824) == True{} : Bool},
    +eJK: {U32.is_lt(j, kn) == True{} : Bool}) ->
  {U32.is_lt(U32.add(o, j), 1073741824) == True{} : Bool}:
  +hokA =KU.hok_nat(o, kn, ho, hkn, hok)
  +hjk : {Nat.is_lt(U32.to_nat(j), U32.to_nat(kn)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), U32.to_nat(kn)),
      U32.is_lt(j, kn), True{},
      Equal.sym(Bool, U32.is_lt(j, kn),
        Nat.is_lt(U32.to_nat(j), U32.to_nat(kn)),
        FU.FU.u32_is_lt_nat(j, kn)), eJK)
  +hjkLe : {Nat.is_le(U32.to_nat(j), U32.to_nat(kn)) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(U32.to_nat(j), U32.to_nat(kn), hjk)
  +hadj : {U32.to_nat(U32.add(o, j))
           == Nat.add(U32.to_nat(o), U32.to_nat(j)) : Nat} =
    GL.GL.add_nat(o, j, ho, hj)
  +haddLe : {Nat.is_le(Nat.add(U32.to_nat(o), U32.to_nat(j)),
                       Nat.add(U32.to_nat(o), U32.to_nat(kn)))
             == True{} : Bool} =
    NatProof.Nat.is_le_add_l(U32.to_nat(j), U32.to_nat(kn), U32.to_nat(o),
      hjkLe)
  +haddLt : {Nat.is_lt(Nat.add(U32.to_nat(o), U32.to_nat(j)),
                       U32.to_nat(1073741824)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(o), U32.to_nat(j)),
      Nat.add(U32.to_nat(o), U32.to_nat(kn)),
      U32.to_nat(1073741824), haddLe, hokA)
  +haddNat : {Nat.is_lt(U32.to_nat(U32.add(o, j)),
                        U32.to_nat(1073741824)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.add(o, j)),
        U32.to_nat(1073741824)),
      Nat.is_lt(Nat.add(U32.to_nat(o), U32.to_nat(j)),
        U32.to_nat(1073741824)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(1073741824)),
        U32.to_nat(U32.add(o, j)),
        Nat.add(U32.to_nat(o), U32.to_nat(j)), hadj),
      haddLt)
  Equal.trans(Bool, U32.is_lt(U32.add(o, j), 1073741824),
    Nat.is_lt(U32.to_nat(U32.add(o, j)), U32.to_nat(1073741824)), True{},
    FU.FU.u32_is_lt_nat(U32.add(o, j), 1073741824), haddNat)

def KU.elent_pos_of_more(+P: +List<+List<Nat>>, +w: +List<Nat>,
    +R: +List<KU.Entry>, +S: +List<+List<Nat>>, +j: U32, +kn: U32,
    +eS: {List.append(&2, +List<Nat>, P, w <> KU.ewords(R)) == S
          : +List<+List<Nat>>},
    +eJ: {U32.to_nat(j) == KU.lenw(P) : Nat},
    +eK: {U32.to_nat(kn) == KU.lenw(S) : Nat},
    +hjinc: {U32.to_nat(U32.inc(j)) == Nat.add(1n, U32.to_nat(j)) : Nat},
    +hmore: {U32.is_lt(U32.inc(j), kn) == True{} : Bool}) ->
  {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}:
  +hmoreN : {Nat.is_lt(U32.to_nat(U32.inc(j)), U32.to_nat(kn))
             == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.inc(j)), U32.to_nat(kn)),
      U32.is_lt(U32.inc(j), kn), True{},
      Equal.sym(Bool, U32.is_lt(U32.inc(j), kn),
        Nat.is_lt(U32.to_nat(U32.inc(j)), U32.to_nat(kn)),
        FU.FU.u32_is_lt_nat(U32.inc(j), kn)), hmore)
  +edecomp =KU.lenw_decomp(P, w, R, S, j, eS, eJ, hjinc)
  +eK2 : {U32.to_nat(kn)
          == Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)) : Nat} =
    Equal.trans(Nat, U32.to_nat(kn), KU.lenw(S),
      Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)), eK, edecomp)
  +hmoreA : {Nat.is_lt(U32.to_nat(U32.inc(j)),
                       Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)))
             == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.inc(j)),
        Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R))),
      Nat.is_lt(U32.to_nat(U32.inc(j)), U32.to_nat(kn)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.inc(j)), z),
        Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)), U32.to_nat(kn),
        Equal.sym(Nat, U32.to_nat(kn),
          Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)), eK2)),
      hmoreN)
  KU.succ_add_pos(U32.to_nat(U32.inc(j)), KU.elent(R), hmoreA)

def KU.elent_zero_of_done(+P: +List<+List<Nat>>, +w: +List<Nat>,
    +R: +List<KU.Entry>, +S: +List<+List<Nat>>, +j: U32, +kn: U32,
    +eS: {List.append(&2, +List<Nat>, P, w <> KU.ewords(R)) == S
          : +List<+List<Nat>>},
    +eJ: {U32.to_nat(j) == KU.lenw(P) : Nat},
    +eK: {U32.to_nat(kn) == KU.lenw(S) : Nat},
    +hjinc: {U32.to_nat(U32.inc(j)) == Nat.add(1n, U32.to_nat(j)) : Nat},
    +hdone: {U32.is_lt(U32.inc(j), kn) == False{} : Bool}) ->
  {KU.elent(R) == 0n : Nat}:
  +hdoneN : {Nat.is_lt(U32.to_nat(U32.inc(j)), U32.to_nat(kn))
             == False{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.inc(j)), U32.to_nat(kn)),
      U32.is_lt(U32.inc(j), kn), False{},
      Equal.sym(Bool, U32.is_lt(U32.inc(j), kn),
        Nat.is_lt(U32.to_nat(U32.inc(j)), U32.to_nat(kn)),
        FU.FU.u32_is_lt_nat(U32.inc(j), kn)), hdone)
  +edecomp =KU.lenw_decomp(P, w, R, S, j, eS, eJ, hjinc)
  +eK2 : {U32.to_nat(kn)
          == Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)) : Nat} =
    Equal.trans(Nat, U32.to_nat(kn), KU.lenw(S),
      Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)), eK, edecomp)
  +hdoneA : {Nat.is_lt(U32.to_nat(U32.inc(j)),
                       Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)))
             == False{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.inc(j)),
        Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R))),
      Nat.is_lt(U32.to_nat(U32.inc(j)), U32.to_nat(kn)), False{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.inc(j)), z),
        Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)), U32.to_nat(kn),
        Equal.sym(Nat, U32.to_nat(kn),
          Nat.add(U32.to_nat(U32.inc(j)), KU.elent(R)), eK2)),
      hdoneN)
  KU.succ_add_zero(U32.to_nat(U32.inc(j)), KU.elent(R), hdoneA)

def KU.tbl_shift(+t: EV.EV.Tr, +c: U32, +gg: U32, +R: +List<KU.Entry>,
    +p1: U32, +p2: U32, +h: {p1 == p2 : U32},
    +e: KU.TblOk(t, p1, c, gg, R)) -> KU.TblOk(t, p2, c, gg, R):
  %h : KU.TblOk(t, _, c, gg, R)
  e

def KU.nat_eq_of_le_not_lt(+a: Nat, +b: Nat,
    +hle: {Nat.is_le(a, b) == True{} : Bool},
    +hlt: {Nat.is_lt(a, b) == False{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      Empty.absurd({0n == 1n+bp : Nat}, Logic.Proof.true_ne_false(hlt))
    case 1n+ap 0n:
      Empty.absurd({1n+ap == 0n : Nat}, Logic.Proof.false_ne_true(hle))
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, z => 1n+z, ap, bp,
        KU.nat_eq_of_le_not_lt(ap, bp, hle, hlt))

def KU.is_le_succ_of_lt(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n, a), b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_le(Nat.add(1n, 0n), 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      match bp:
        case 0n:
          {==}
        case 1n+bp2:
          {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_le(Nat.add(1n, 1n+ap), 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      KU.is_le_succ_of_lt(ap, bp, h)

def KU.hf_f1(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +id: U32,
    +w: +List<Nat>, +R: +List<KU.Entry>,
    +e: KU.TblOk(t, pos, c, gg, Con{Ent{id, w}, R})) -> {EV.EV.vget(t, pos) == id : U32}:
  match e:
    case Arr.DPair{+hf, +r0}:
      Arr.DPair{+h1, +hr} = hf
      h1

def KU.hf_f2(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +id: U32,
    +w: +List<Nat>, +R: +List<KU.Entry>,
    +e: KU.TblOk(t, pos, c, gg, Con{Ent{id, w}, R})) -> {EV.EV.vget(t, U32.add(G.off_cmask(c, gg), id)) == KU.mask_of(w) : U32}:
  match e:
    case Arr.DPair{+hf, +r0}:
      Arr.DPair{+h1, +r1} = hf
      Arr.DPair{+h2, +hr} = r1
      h2

def KU.hf_f3(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +id: U32,
    +w: +List<Nat>, +R: +List<KU.Entry>,
    +e: KU.TblOk(t, pos, c, gg, Con{Ent{id, w}, R})) -> {EV.EV.vget(t, U32.add(G.off_cdup(c, gg), id)) == KU.dup_of(w) : U32}:
  match e:
    case Arr.DPair{+hf, +r0}:
      Arr.DPair{+h1, +r1} = hf
      Arr.DPair{+h2, +r2} = r1
      Arr.DPair{+h3, +hr} = r2
      h3

def KU.hf_f4(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +id: U32,
    +w: +List<Nat>, +R: +List<KU.Entry>,
    +e: KU.TblOk(t, pos, c, gg, Con{Ent{id, w}, R})) -> {EV.EV.vget(t, U32.add(G.off_cat(c, gg), U32.mul(5, id))) == KU.nbit(KU.nth(0n, w)) : U32}:
  match e:
    case Arr.DPair{+hf, +r0}:
      Arr.DPair{+h1, +r1} = hf
      Arr.DPair{+h2, +r2} = r1
      Arr.DPair{+h3, +r3} = r2
      Arr.DPair{+h4, +hr} = r3
      h4

def KU.hf_f5(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +id: U32,
    +w: +List<Nat>, +R: +List<KU.Entry>,
    +e: KU.TblOk(t, pos, c, gg, Con{Ent{id, w}, R})) -> {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 1)) == KU.nbit(KU.nth(1n, w)) : U32}:
  match e:
    case Arr.DPair{+hf, +r0}:
      Arr.DPair{+h1, +r1} = hf
      Arr.DPair{+h2, +r2} = r1
      Arr.DPair{+h3, +r3} = r2
      Arr.DPair{+h4, +r4} = r3
      Arr.DPair{+h5, +hr} = r4
      h5

def KU.hf_f6(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +id: U32,
    +w: +List<Nat>, +R: +List<KU.Entry>,
    +e: KU.TblOk(t, pos, c, gg, Con{Ent{id, w}, R})) -> {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 2)) == KU.nbit(KU.nth(2n, w)) : U32}:
  match e:
    case Arr.DPair{+hf, +r0}:
      Arr.DPair{+h1, +r1} = hf
      Arr.DPair{+h2, +r2} = r1
      Arr.DPair{+h3, +r3} = r2
      Arr.DPair{+h4, +r4} = r3
      Arr.DPair{+h5, +r5} = r4
      Arr.DPair{+h6, +hr} = r5
      h6

def KU.hf_f7(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +id: U32,
    +w: +List<Nat>, +R: +List<KU.Entry>,
    +e: KU.TblOk(t, pos, c, gg, Con{Ent{id, w}, R})) -> {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 3)) == KU.nbit(KU.nth(3n, w)) : U32}:
  match e:
    case Arr.DPair{+hf, +r0}:
      Arr.DPair{+h1, +r1} = hf
      Arr.DPair{+h2, +r2} = r1
      Arr.DPair{+h3, +r3} = r2
      Arr.DPair{+h4, +r4} = r3
      Arr.DPair{+h5, +r5} = r4
      Arr.DPair{+h6, +r6} = r5
      Arr.DPair{+h7, +hr} = r6
      h7

def KU.hf_f8(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +id: U32,
    +w: +List<Nat>, +R: +List<KU.Entry>,
    +e: KU.TblOk(t, pos, c, gg, Con{Ent{id, w}, R})) -> {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 4)) == KU.nbit(KU.nth(4n, w)) : U32}:
  match e:
    case Arr.DPair{+hf, +r0}:
      Arr.DPair{+h1, +r1} = hf
      Arr.DPair{+h2, +r2} = r1
      Arr.DPair{+h3, +r3} = r2
      Arr.DPair{+h4, +r4} = r3
      Arr.DPair{+h5, +r5} = r4
      Arr.DPair{+h6, +r6} = r5
      Arr.DPair{+h7, +r7} = r6
      Arr.DPair{+h8, +hr} = r7
      h8

def KU.tbl_tail(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +id: U32,
    +w: +List<Nat>, +R: +List<KU.Entry>,
    +e: KU.TblOk(t, pos, c, gg, Con{Ent{id, w}, R})) ->
  KU.TblOk(t, U32.inc(pos), c, gg, R):
  match e:
    case Arr.DPair{+hf, +r}:
      r

def KU.head_id(+R: +List<KU.Entry>,
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) -> U32:
  match R:
    case Nil{}:
      Empty.absurd(U32, NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t}:
      KU.eid(e)

def KU.head_word(+R: +List<KU.Entry>,
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) -> +List<Nat>:
  match R:
    case Nil{}:
      Empty.absurd(+List<Nat>, NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t}:
      KU.ew(e)

def KU.tail_entries(+R: +List<KU.Entry>,
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) -> +List<KU.Entry>:
  match R:
    case Nil{}:
      Empty.absurd(+List<KU.Entry>, NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t}:
      t

def KU.nf1(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +R: +List<KU.Entry>,
    +eT: KU.TblOk(t, pos, c, gg, R),
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) ->
  {EV.EV.vget(t, pos) == KU.head_id(R, hpos) : U32}:
  match R:
    case Nil{}:
      Empty.absurd({EV.EV.vget(t, pos) == KU.head_id(Nil{}, hpos) : U32},
        NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t1}:
      match e:
        case Ent{id2, w2}:
          KU.hf_f1(t, pos, c, gg, id2, w2, t1, eT)

def KU.nf2(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +R: +List<KU.Entry>,
    +eT: KU.TblOk(t, pos, c, gg, R),
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) ->
  {EV.EV.vget(t, U32.add(G.off_cmask(c, gg), KU.head_id(R, hpos)))
   == KU.mask_of(KU.head_word(R, hpos)) : U32}:
  match R:
    case Nil{}:
      Empty.absurd({EV.EV.vget(t,
          U32.add(G.off_cmask(c, gg), KU.head_id(Nil{}, hpos)))
        == KU.mask_of(KU.head_word(Nil{}, hpos)) : U32},
        NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t1}:
      match e:
        case Ent{id2, w2}:
          KU.hf_f2(t, pos, c, gg, id2, w2, t1, eT)

def KU.nf3(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +R: +List<KU.Entry>,
    +eT: KU.TblOk(t, pos, c, gg, R),
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) ->
  {EV.EV.vget(t, U32.add(G.off_cdup(c, gg), KU.head_id(R, hpos)))
   == KU.dup_of(KU.head_word(R, hpos)) : U32}:
  match R:
    case Nil{}:
      Empty.absurd({EV.EV.vget(t,
          U32.add(G.off_cdup(c, gg), KU.head_id(Nil{}, hpos)))
        == KU.dup_of(KU.head_word(Nil{}, hpos)) : U32},
        NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t1}:
      match e:
        case Ent{id2, w2}:
          KU.hf_f3(t, pos, c, gg, id2, w2, t1, eT)

def KU.nf4(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +R: +List<KU.Entry>,
    +eT: KU.TblOk(t, pos, c, gg, R),
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) ->
  {EV.EV.vget(t, U32.add(G.off_cat(c, gg),
      U32.mul(5, KU.head_id(R, hpos))))
   == KU.nbit(KU.nth(0n, KU.head_word(R, hpos))) : U32}:
  match R:
    case Nil{}:
      Empty.absurd({EV.EV.vget(t, U32.add(G.off_cat(c, gg),
          U32.mul(5, KU.head_id(Nil{}, hpos))))
        == KU.nbit(KU.nth(0n, KU.head_word(Nil{}, hpos))) : U32},
        NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t1}:
      match e:
        case Ent{id2, w2}:
          KU.hf_f4(t, pos, c, gg, id2, w2, t1, eT)

def KU.nf5(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +R: +List<KU.Entry>,
    +eT: KU.TblOk(t, pos, c, gg, R),
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) ->
  {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg),
      U32.mul(5, KU.head_id(R, hpos))), 1))
   == KU.nbit(KU.nth(1n, KU.head_word(R, hpos))) : U32}:
  match R:
    case Nil{}:
      Empty.absurd({EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg),
          U32.mul(5, KU.head_id(Nil{}, hpos))), 1))
        == KU.nbit(KU.nth(1n, KU.head_word(Nil{}, hpos))) : U32},
        NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t1}:
      match e:
        case Ent{id2, w2}:
          KU.hf_f5(t, pos, c, gg, id2, w2, t1, eT)

def KU.nf6(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +R: +List<KU.Entry>,
    +eT: KU.TblOk(t, pos, c, gg, R),
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) ->
  {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg),
      U32.mul(5, KU.head_id(R, hpos))), 2))
   == KU.nbit(KU.nth(2n, KU.head_word(R, hpos))) : U32}:
  match R:
    case Nil{}:
      Empty.absurd({EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg),
          U32.mul(5, KU.head_id(Nil{}, hpos))), 2))
        == KU.nbit(KU.nth(2n, KU.head_word(Nil{}, hpos))) : U32},
        NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t1}:
      match e:
        case Ent{id2, w2}:
          KU.hf_f6(t, pos, c, gg, id2, w2, t1, eT)

def KU.nf7(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +R: +List<KU.Entry>,
    +eT: KU.TblOk(t, pos, c, gg, R),
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) ->
  {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg),
      U32.mul(5, KU.head_id(R, hpos))), 3))
   == KU.nbit(KU.nth(3n, KU.head_word(R, hpos))) : U32}:
  match R:
    case Nil{}:
      Empty.absurd({EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg),
          U32.mul(5, KU.head_id(Nil{}, hpos))), 3))
        == KU.nbit(KU.nth(3n, KU.head_word(Nil{}, hpos))) : U32},
        NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t1}:
      match e:
        case Ent{id2, w2}:
          KU.hf_f7(t, pos, c, gg, id2, w2, t1, eT)

def KU.nf8(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +R: +List<KU.Entry>,
    +eT: KU.TblOk(t, pos, c, gg, R),
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) ->
  {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg),
      U32.mul(5, KU.head_id(R, hpos))), 4))
   == KU.nbit(KU.nth(4n, KU.head_word(R, hpos))) : U32}:
  match R:
    case Nil{}:
      Empty.absurd({EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg),
          U32.mul(5, KU.head_id(Nil{}, hpos))), 4))
        == KU.nbit(KU.nth(4n, KU.head_word(Nil{}, hpos))) : U32},
        NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t1}:
      match e:
        case Ent{id2, w2}:
          KU.hf_f8(t, pos, c, gg, id2, w2, t1, eT)

def KU.ntbl(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +R: +List<KU.Entry>,
    +eT: KU.TblOk(t, pos, c, gg, R),
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) ->
  KU.TblOk(t, U32.inc(pos), c, gg, KU.tail_entries(R, hpos)):
  match R:
    case Nil{}:
      Empty.absurd(KU.TblOk(t, U32.inc(pos), c, gg,
          KU.tail_entries(Nil{}, hpos)),
        NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t1}:
      match e:
        case Ent{id2, w2}:
          KU.tbl_tail(t, pos, c, gg, id2, w2, t1, eT)

def KU.es_advance(+P: +List<+List<Nat>>, +w: +List<Nat>, +R: +List<KU.Entry>,
    +S: +List<+List<Nat>>,
    +eS: {List.append(&2, +List<Nat>, P, w <> KU.ewords(R)) == S
          : +List<+List<Nat>>},
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) ->
  {List.append(&2, +List<Nat>, KU.pQ(P, w),
     KU.head_word(R, hpos) <> KU.ewords(KU.tail_entries(R, hpos))) == S
   : +List<+List<Nat>>}:
  match R:
    case Nil{}:
      Empty.absurd({List.append(&2, +List<Nat>, KU.pQ(P, w),
          KU.head_word(Nil{}, hpos) <> KU.ewords(
            KU.tail_entries(Nil{}, hpos))) == S : +List<+List<Nat>>},
        NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t1}:
      match e:
        case Ent{id2, w2}:
          Equal.trans(+List<+List<Nat>>,
            List.append(&2, +List<Nat>, KU.pQ(P, w),
              w2 <> KU.ewords(t1)),
            List.append(&2, +List<Nat>, P,
              List.append(&2, +List<Nat>, w <> Nil{}, w2 <> KU.ewords(t1))),
            S,
            KU.list_append_assoc(P, w <> Nil{}, w2 <> KU.ewords(t1)),
            eS)

def KU.nil_of_elent_zero(+R: +List<KU.Entry>,
    +hz: {KU.elent(R) == 0n : Nat}) -> {R == Nil{} : +List<KU.Entry>}:
  match R:
    case Nil{}:
      {==}
    case Con{+e, +t1}:
      Empty.absurd({Con{e, t1} == Nil{} : +List<KU.Entry>},
        NatProof.NatPrf.zero_ne_succ(KU.elent(t1),
          Equal.sym(Nat, 1n+KU.elent(t1), 0n, hz)))

def KU.need_advance(+R: +List<KU.Entry>,
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool}) ->
  {KU.need(K8{}, R)
   == Nat.add(1n, KU.need(K0{}, KU.tail_entries(R, hpos))) : Nat}:
  match R:
    case Nil{}:
      Empty.absurd({KU.need(K8{}, Nil{})
          == Nat.add(1n, KU.need(K0{}, KU.tail_entries(Nil{}, hpos)))
          : Nat},
        NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t1}:
      {==}

def KU.need_done(+R: +List<KU.Entry>,
    +hR: {R == Nil{} : +List<KU.Entry>}) ->
  {KU.need(K8{}, R)
   == Nat.add(1n, KU.need(F9{}, Nil{})) : Nat}:
  +e1 : {KU.need(K8{}, R) == KU.need(K8{}, Nil{}) : Nat} =
    Equal.cong(+List<KU.Entry>, Nat, z => KU.need(K8{}, z), R, Nil{}, hR)
  Equal.trans(Nat, KU.need(K8{}, R), KU.need(K8{}, Nil{}),
    Nat.add(1n, KU.need(F9{}, Nil{})), e1, {==})

def KU.tbl_rew(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32,
    +R1: +List<KU.Entry>, +R2: +List<KU.Entry>,
    +h: {R1 == R2 : +List<KU.Entry>}, +e: KU.TblOk(t, pos, c, gg, R1)) ->
  KU.TblOk(t, pos, c, gg, R2):
  %h : KU.TblOk(t, pos, c, gg, _)
  e

# The table fact at a second name for the same position.
def KU.tbl_pos(+t: EV.EV.Tr, +p1: U32, +p2: U32, +c: U32, +gg: U32,
    +R: +List<KU.Entry>, +h: {p1 == p2 : U32},
    +e: KU.TblOk(t, p1, c, gg, R)) -> KU.TblOk(t, p2, c, gg, R):
  %h : KU.TblOk(t, _, c, gg, R)
  e

def KU.hneed_next(+R: +List<KU.Entry>, +f: Nat,
    +hpos: {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool},
    +hneed: {Nat.is_le(KU.need(K8{}, R), 1n+f) == True{} : Bool}) ->
  {Nat.is_le(KU.need(K0{}, KU.tail_entries(R, hpos)), f) == True{} : Bool}:
  match R:
    case Nil{}:
      Empty.absurd({Nat.is_le(KU.need(K0{},
          KU.tail_entries(Nil{}, hpos)), f) == True{} : Bool},
        NatProof.Nat.not_lt_self(0n, hpos))
    case Con{+e, +t1}:
      match e:
        case Ent{id2, w2}:
          # `need(K8, R) = 16 + 9m` and `need(K0, t1) = 15 + 9m`, so the
          # `K8` bound is the successor's bound shifted by one unit of fuel.
          +hadv : {KU.need(K8{}, Con{Ent{id2, w2}, t1})
                   == Nat.add(1n, KU.need(K0{}, t1)) : Nat} =
            KU.need_advance(Con{Ent{id2, w2}, t1}, hpos)
          +hs : {Nat.is_le(Nat.add(1n, KU.need(K0{}, t1)), 1n+f)
                 == True{} : Bool} =
            Equal.trans(Bool,
              Nat.is_le(Nat.add(1n, KU.need(K0{}, t1)), 1n+f),
              Nat.is_le(KU.need(K8{}, Con{Ent{id2, w2}, t1}), 1n+f),
              True{},
              Equal.cong(Nat, Bool, z => Nat.is_le(z, 1n+f),
                KU.need(K8{}, Con{Ent{id2, w2}, t1}),
                Nat.add(1n, KU.need(K0{}, t1)),
                Equal.sym(Nat, Nat.add(1n, KU.need(K0{}, t1)),
                  KU.need(K8{}, Con{Ent{id2, w2}, t1}), hadv)),
              hneed)
          NatProof.Nat.is_le_succ_inv(KU.need(K0{}, t1), f, hs)

def KU.hneed_done(+R: +List<KU.Entry>, +f: Nat,
    +hz: {KU.elent(R) == 0n : Nat},
    +hneed: {Nat.is_le(KU.need(K8{}, R), 1n+f) == True{} : Bool}) ->
  {Nat.is_le(KU.need(F9{}, Nil{}), f) == True{} : Bool}:
  match R:
    case Nil{}:
      NatProof.Nat.is_le_succ_inv(KU.need(F9{}, Nil{}), f, hneed)
    case Con{+e, +t1}:
      Empty.absurd({Nat.is_le(KU.need(F9{}, Nil{}), f) == True{} : Bool},
        NatProof.NatPrf.zero_ne_succ(KU.elent(t1),
          Equal.sym(Nat, 1n+KU.elent(t1), 0n, hz)))

def KU.step_f9(+t: EV.EV.Tr, +S: +List<+List<Nat>>, +c: U32, +gg: U32,
    +kn: U32, +f: Nat, +j: U32, +o: U32, s: KU.St,
    rp: Array<U32> & U32, +m: EV.EV.Tr,
    +eW: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, rp)) == m : EV.EV.Tr},
    next: @q: Array<U32> & U32 ->
      {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, q))
       == KU.rowSet(EV.EV.vset(m, K.kcell(c, gg),
            KU.resPr(KU.prj(s), kn)), c, gg, 0, KU.prj(s))
       : EV.EV.Tr} ->
      KU.G(t, S, c, gg, kn, f, 17, j, o, s, q)) ->
  KU.G(t, S, c, gg, kn, 1n+f, 9, j, o, s, rp):
  match s:
    case St{cand, m0, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      (a2p, vv) = rp
      +s0 : KU.St = St{cand, m0, dup, cm, ca, cd, a0, a1, a2, a3, a4,
        e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
      +pr : KU.Pr = KU.prj(s0)
      +ev : {EV.EV.view(a2p) == m : EV.EV.Tr} = eW
      TW.TW.set_use(
        b => KU.G(t, S, c, gg, kn, f, 17, j, o, s0,
          Array.get(U32, KU.rowArr(b, c, gg, 0, pr), 0)),
        a2p, K.kcell(c, gg), KU.resPr(pr, kn), m, eW,
        a3 => e3 => ev3 =>
          KU.row_read_use(t, S, c, gg, kn, f, 17, j, o, s0, a3, 0,
            pr, EV.EV.vset(m, K.kcell(c, gg), KU.resPr(pr, kn)), ev3,
            a10 => +v10 => ev10 => next((a10, v10), ev10)))

def KU.step_f17(+t: EV.EV.Tr, +S: +List<+List<Nat>>, +c: U32, +gg: U32,
    +kn: U32, +f: Nat, +j: U32, +o: U32, s: KU.St,
    rp: Array<U32> & U32, +m: EV.EV.Tr,
    +eW: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, rp)) == m : EV.EV.Tr},
    next: @q: Array<U32> & U32 ->
      {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, q))
       == KU.rowSet(m, c, gg, 1, KU.prj(s)) : EV.EV.Tr} ->
      KU.G(t, S, c, gg, kn, f, 18, j, o, s, q)) ->
  KU.G(t, S, c, gg, kn, 1n+f, 17, j, o, s, rp):
  match s:
    case St{cand, m0, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      (a2p, vv) = rp
      +s0 : KU.St = St{cand, m0, dup, cm, ca, cd, a0, a1, a2, a3, a4,
        e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
      KU.row_read_use(t, S, c, gg, kn, f, 18, j, o, s0, a2p, 1,
        KU.prj(s0), m, eW,
        a10 => +v10 => ev10 => next((a10, v10), ev10))

def KU.step_f18(+t: EV.EV.Tr, +S: +List<+List<Nat>>, +c: U32, +gg: U32,
    +kn: U32, +f: Nat, +j: U32, +o: U32, s: KU.St,
    rp: Array<U32> & U32, +m: EV.EV.Tr,
    +eW: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, rp)) == m : EV.EV.Tr},
    next: @q: Array<U32> & U32 ->
      {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, q))
       == KU.rowSet(m, c, gg, 2, KU.prj(s)) : EV.EV.Tr} ->
      KU.G(t, S, c, gg, kn, f, 19, j, o, s, q)) ->
  KU.G(t, S, c, gg, kn, 1n+f, 18, j, o, s, rp):
  match s:
    case St{cand, m0, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      (a2p, vv) = rp
      +s0 : KU.St = St{cand, m0, dup, cm, ca, cd, a0, a1, a2, a3, a4,
        e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
      KU.row_read_use(t, S, c, gg, kn, f, 19, j, o, s0, a2p, 2,
        KU.prj(s0), m, eW,
        a10 => +v10 => ev10 => next((a10, v10), ev10))

def KU.step_f19(+t: EV.EV.Tr, +S: +List<+List<Nat>>, +c: U32, +gg: U32,
    +kn: U32, +f: Nat, +j: U32, +o: U32, s: KU.St,
    rp: Array<U32> & U32, +m: EV.EV.Tr,
    +eW: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, rp)) == m : EV.EV.Tr},
    next: @q: Array<U32> & U32 ->
      {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, q))
       == KU.rowSet(m, c, gg, 3, KU.prj(s)) : EV.EV.Tr} ->
      KU.G(t, S, c, gg, kn, f, 20, j, o, s, q)) ->
  KU.G(t, S, c, gg, kn, 1n+f, 19, j, o, s, rp):
  match s:
    case St{cand, m0, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      (a2p, vv) = rp
      +s0 : KU.St = St{cand, m0, dup, cm, ca, cd, a0, a1, a2, a3, a4,
        e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
      KU.row_read_use(t, S, c, gg, kn, f, 20, j, o, s0, a2p, 3,
        KU.prj(s0), m, eW,
        a10 => +v10 => ev10 => next((a10, v10), ev10))

def KU.step_f20(+t: EV.EV.Tr, +S: +List<+List<Nat>>, +c: U32, +gg: U32,
    +kn: U32, +f: Nat, +j: U32, +o: U32, s: KU.St,
    rp: Array<U32> & U32, +m: EV.EV.Tr,
    +eW: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, rp)) == m : EV.EV.Tr},
    next: @q: Array<U32> & U32 ->
      {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, q))
       == KU.rowSet(m, c, gg, 4, KU.prj(s)) : EV.EV.Tr} ->
      KU.G(t, S, c, gg, kn, f, 11, j, o, s, q)) ->
  KU.G(t, S, c, gg, kn, 1n+f, 20, j, o, s, rp):
  match s:
    case St{cand, m0, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      (a2p, vv) = rp
      +s0 : KU.St = St{cand, m0, dup, cm, ca, cd, a0, a1, a2, a3, a4,
        e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
      KU.row_read_use(t, S, c, gg, kn, f, 11, j, o, s0, a2p, 4,
        KU.prj(s0), m, eW,
        a10 => +v10 => ev10 => next((a10, v10), ev10))

def KU.step_fe(+t: EV.EV.Tr, +S: +List<+List<Nat>>, +c: U32, +gg: U32,
    +kn: U32, +f: Nat, +j: U32, +o: U32, s: KU.St,
    rp: Array<U32> & U32, +m: EV.EV.Tr,
    +epr: {KU.prj(s) == KU.PrOf(S) : KU.Pr},
    +em: {m == KU.va3(t, KU.prj(s), c, gg, kn) : EV.EV.Tr},
    +eW: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, rp))
          == KU.rowSet(m, c, gg, 4, KU.prj(s)) : EV.EV.Tr}) ->
  KU.G(t, S, c, gg, kn, 1n+f, 11, j, o, s, rp):
  match s:
    case St{cand, m0, dup, cm, ca, cd, a0, a1, a2, a3, a4,
            e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
      +s0 : KU.St = St{cand, m0, dup, cm, ca, cd, a0, a1, a2, a3, a4,
        e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
      +pr : KU.Pr = KU.prj(s0)
      +e1 : {KU.kupS(1n+f, 11, j, o, kn, c, gg, s0, rp)
             == Arr.Arr.fst(Array<U32>, U32, rp) : Array<U32>} =
        KU.kup_fe(s0, 1n+f, j, o, kn, c, gg, rp)
      +e3 : {KU.va3(t, pr, c, gg, kn) == KU.va3(t, KU.PrOf(S), c, gg, kn)
             : EV.EV.Tr} =
        Equal.cong(KU.Pr, EV.EV.Tr, z => KU.va3(t, z, c, gg, kn), pr,
          KU.PrOf(S), epr)
      +eA : {KU.rowSet(m, c, gg, 4, pr)
             == KU.rowSet(KU.va3(t, pr, c, gg, kn), c, gg, 4, pr)
             : EV.EV.Tr} =
        Equal.cong(EV.EV.Tr, EV.EV.Tr, z => KU.rowSet(z, c, gg, 4, pr), m,
          KU.va3(t, pr, c, gg, kn), em)
      +eB1 : {KU.rowSet(KU.va3(t, pr, c, gg, kn), c, gg, 4, pr)
              == KU.rowSet(KU.va3(t, KU.PrOf(S), c, gg, kn), c, gg, 4, pr)
              : EV.EV.Tr} =
        Equal.cong(EV.EV.Tr, EV.EV.Tr, z => KU.rowSet(z, c, gg, 4, pr),
          KU.va3(t, pr, c, gg, kn), KU.va3(t, KU.PrOf(S), c, gg, kn), e3)
      +eB2 : {KU.rowSet(KU.va3(t, KU.PrOf(S), c, gg, kn), c, gg, 4, pr)
              == KU.rowSet(KU.va3(t, KU.PrOf(S), c, gg, kn), c, gg, 4,
                   KU.PrOf(S)) : EV.EV.Tr} =
        Equal.cong(KU.Pr, EV.EV.Tr,
          z => KU.rowSet(KU.va3(t, KU.PrOf(S), c, gg, kn), c, gg, 4, z),
          pr, KU.PrOf(S), epr)
      +eC : {KU.rowSet(KU.va3(t, KU.PrOf(S), c, gg, kn), c, gg, 4,
                 KU.PrOf(S)) == KU.va4(t, KU.PrOf(S), c, gg, kn)
             : EV.EV.Tr} =
        {==}
      Equal.trans(EV.EV.Tr,
        EV.EV.view(KU.kupS(1n+f, 11, j, o, kn, c, gg, s0, rp)),
        EV.EV.view(Arr.Arr.fst(Array<U32>, U32, rp)),
        KU.va4(t, KU.PrOf(S), c, gg, kn),
        Equal.cong(Array<U32>, EV.EV.Tr, z => EV.EV.view(z),
          KU.kupS(1n+f, 11, j, o, kn, c, gg, s0, rp),
          Arr.Arr.fst(Array<U32>, U32, rp), e1),
        Equal.trans(EV.EV.Tr,
          EV.EV.view(Arr.Arr.fst(Array<U32>, U32, rp)),
          KU.rowSet(m, c, gg, 4, pr),
          KU.va4(t, KU.PrOf(S), c, gg, kn), eW,
          Equal.trans(EV.EV.Tr, KU.rowSet(m, c, gg, 4, pr),
            KU.rowSet(KU.va3(t, pr, c, gg, kn), c, gg, 4, pr),
            KU.va4(t, KU.PrOf(S), c, gg, kn), eA,
            Equal.trans(EV.EV.Tr,
              KU.rowSet(KU.va3(t, pr, c, gg, kn), c, gg, 4, pr),
              KU.rowSet(KU.va3(t, KU.PrOf(S), c, gg, kn), c, gg, 4, pr),
              KU.va4(t, KU.PrOf(S), c, gg, kn), eB1,
              Equal.trans(EV.EV.Tr,
                KU.rowSet(KU.va3(t, KU.PrOf(S), c, gg, kn), c, gg, 4, pr),
                KU.rowSet(KU.va3(t, KU.PrOf(S), c, gg, kn), c, gg, 4,
                  KU.PrOf(S)),
                KU.va4(t, KU.PrOf(S), c, gg, kn), eB2, eC)))))

# The six phases the scan hands over to. They write the result cell and the
# five profile rows and read no candidate, so their invariant is the profile
# record and the view, with no positional facts at all.
type KU.FPh is Data:
  KF9{}
  KF17{}
  KF18{}
  KF19{}
  KF20{}
  KFE{}

def KU.fsp(p: KU.FPh) -> KU.SPh:
  match p:
    case KF9{}:
      F9{}
    case KF17{}:
      F17{}
    case KF18{}:
      F18{}
    case KF19{}:
      F19{}
    case KF20{}:
      F20{}
    case KFE{}:
      FE{}

# The view on entering each finish phase.
def KU.fva(p: KU.FPh, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +kn: U32) -> EV.EV.Tr:
  match p:
    case KF9{}:
      t
    case KF17{}:
      KU.va0(t, pr, c, gg, kn)
    case KF18{}:
      KU.va1(t, pr, c, gg, kn)
    case KF19{}:
      KU.va2(t, pr, c, gg, kn)
    case KF20{}:
      KU.va3(t, pr, c, gg, kn)
    case KFE{}:
      KU.va4(t, pr, c, gg, kn)

# The finish tail of the loop: phase 9 writes the result cell and row 0, then
# phases 17 to 20 write rows 1 to 4, and phase 11 returns the array. One fuel
# unit per phase; `j` and `o` are inert here and carried because the goal names
# them.
def KU.kup_fin(+fuel: Nat, +ph: KU.FPh, +j: U32, +o: U32, +kn: U32, +c: U32,
    +gg: U32, +S: +List<+List<Nat>>, +s: KU.St, rp: Array<U32> & U32,
    +t: EV.EV.Tr,
    +eP: {KU.prj(s) == KU.PrOf(S) : KU.Pr},
    +eW: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, rp))
          == KU.fva(ph, t, KU.prj(s), c, gg, kn) : EV.EV.Tr},
    +hneed: {Nat.is_le(KU.needc(KU.fsp(ph)), fuel) == True{} : Bool}) ->
  KU.G(t, S, c, gg, kn, fuel, KU.sph(KU.fsp(ph)), j, o, s, rp):
  match fuel:
    case 0n:
      Empty.absurd(
        KU.G(t, S, c, gg, kn, 0n, KU.sph(KU.fsp(ph)), j, o, s, rp),
        Logic.Proof.false_ne_true(
          NatProof.Nat.is_le_trans(1n, KU.needc(KU.fsp(ph)), 0n,
            KU.needc_pos(KU.fsp(ph)), hneed)))
    case 1n+f:
      match ph:
        case KF9{}:
          KU.step_f9(t, S, c, gg, kn, f, j, o, s, rp, t, eW,
            q => ew => KU.kup_fin(f, KF17{}, j, o, kn, c, gg, S,
              s, q, t, eP, ew,
              NatProof.Nat.is_le_succ_inv(5n, f, hneed)))
        case KF17{}:
          KU.step_f17(t, S, c, gg, kn, f, j, o, s, rp,
            KU.va0(t, KU.prj(s), c, gg, kn), eW,
            q => ew => KU.kup_fin(f, KF18{}, j, o, kn, c, gg, S,
              s, q, t, eP, ew,
              NatProof.Nat.is_le_succ_inv(4n, f, hneed)))
        case KF18{}:
          KU.step_f18(t, S, c, gg, kn, f, j, o, s, rp,
            KU.va1(t, KU.prj(s), c, gg, kn), eW,
            q => ew => KU.kup_fin(f, KF19{}, j, o, kn, c, gg, S,
              s, q, t, eP, ew,
              NatProof.Nat.is_le_succ_inv(3n, f, hneed)))
        case KF19{}:
          KU.step_f19(t, S, c, gg, kn, f, j, o, s, rp,
            KU.va2(t, KU.prj(s), c, gg, kn), eW,
            q => ew => KU.kup_fin(f, KF20{}, j, o, kn, c, gg, S,
              s, q, t, eP, ew,
              NatProof.Nat.is_le_succ_inv(2n, f, hneed)))
        case KF20{}:
          KU.step_f20(t, S, c, gg, kn, f, j, o, s, rp,
            KU.va3(t, KU.prj(s), c, gg, kn), eW,
            q => ew => KU.kup_fin(f, KFE{}, j, o, kn, c, gg, S,
              s, q, t, eP, ew,
              NatProof.Nat.is_le_succ_inv(1n, f, hneed)))
        case KFE{}:
          KU.step_fe(t, S, c, gg, kn, f, j, o, s, rp,
            KU.va3(t, KU.prj(s), c, gg, kn), eP, {==}, eW)

def KU.kup_go(+fuel: Nat, +p: KU.SPh, +j: U32, +o: U32, +kn: U32, +c: U32,
    +gg: U32, +S: +List<+List<Nat>>, +P: +List<+List<Nat>>, +w: +List<Nat>,
    +id: U32, +cid: U32, +vid: U32, +mw: U32, +dw: U32,
    +R: +List<KU.Entry>, +t: EV.EV.Tr, +b: Bool,
    +eb: {b == U32.is_lt(U32.inc(j), kn) : Bool},
    +ho: {U32.is_lt(o, 1073741824) == True{} : Bool},
    +hkn: {U32.is_lt(kn, 1073741824) == True{} : Bool},
    +hok: {U32.is_lt(U32.add(o, kn), 1073741824) == True{} : Bool},
    s: KU.St, rp: Array<U32> & U32,
    +eS: {List.append(&2, +List<Nat>, P, w <> KU.ewords(R)) == S
          : +List<+List<Nat>>},
    +eJ: {U32.to_nat(j) == KU.lenw(P) : Nat},
    +eK: {U32.to_nat(kn) == KU.lenw(S) : Nat},
    +eJK: {U32.is_lt(j, kn) == True{} : Bool},
    +eP: {KU.prj(s) == KU.ProfS(p, P, w, S) : KU.Pr},
    +eC: {KU.eCand(s) == KU.ecV(p, id, cid) : U32},
    +eM: {KU.eM(s) == KU.emV(p, w, mw) : U32},
    +eD: {KU.eDup(s) == KU.edV(p, w, dw) : U32},
    +eV: {Arr.Arr.snd(Array<U32>, U32, rp) == vid : U32},
    +eW: {EV.EV.view(Arr.Arr.fst(Array<U32>, U32, rp))
          == KU.VAt(p, t, KU.prj(s), c, gg, kn) : EV.EV.Tr},
    +eX: {KU.exV(p, id, w, vid) == vid : U32},
    +f1: {EV.EV.vget(t, U32.add(o, j)) == id : U32},
    +f2: {EV.EV.vget(t, U32.add(G.off_cmask(c, gg), id)) == KU.mask_of(w)
          : U32},
    +f3: {EV.EV.vget(t, U32.add(G.off_cdup(c, gg), id)) == KU.dup_of(w)
          : U32},
    +f4: {EV.EV.vget(t, U32.add(G.off_cat(c, gg), U32.mul(5, id)))
          == KU.nbit(KU.nth(0n, w)) : U32},
    +f5: {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 1))
          == KU.nbit(KU.nth(1n, w)) : U32},
    +f6: {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 2))
          == KU.nbit(KU.nth(2n, w)) : U32},
    +f7: {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 3))
          == KU.nbit(KU.nth(3n, w)) : U32},
    +f8: {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 4))
          == KU.nbit(KU.nth(4n, w)) : U32},
    +eT: KU.TblOk(t, U32.inc(U32.add(o, j)), c, gg, R),
    +hneed: {Nat.is_le(KU.need(p, R), fuel) == True{} : Bool}) ->
  KU.G(t, S, c, gg, kn, fuel, KU.sph(p), j, o, s, rp):
  match fuel:
    case 0n:
      KU.kup_zero(p, j, o, kn, c, gg, s, rp, R, t, S, hneed)
    case 1n+f:
      match p:
        case K0{}:
          match s:
            case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
                    e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
              (a2p, +v) = rp
              +hneed1 : {Nat.is_le(KU.need(K1{}, R), f) == True{} : Bool} =
                NatProof.Nat.is_le_succ_inv(KU.need(K1{}, R), f, hneed)
              +ewv : {EV.EV.view(a2p) == t : EV.EV.Tr} = eW
              TW.TW.read_use(
                q => KU.G(t, S, c, gg, kn, f, 1, j, o,
                  St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
                     e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, q),
                a2p, U32.add(o, j), t, ewv,
                a3n => +v3 => er => ev3 => ew3 =>
                  +evid : {v3 == id : U32} =
                    Equal.trans(U32, v3, EV.EV.vget(t, U32.add(o, j)), id,
                      ew3, f1)
                  KU.kup_go(f, K1{}, j, o, kn, c, gg, S, P, w, id, cid, id,
                    mw, dw, R, t, U32.is_lt(U32.inc(j), kn), {==}, ho, hkn,
                    hok,
                    St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
                       e0, e1, e2, e3, e4, d0, d1, d2, d3, d4},
                    (a3n, v3), eS, eJ, eK, eJK, eP, eC, eM, eD, evid, ev3,
                    {==}, f1, f2, f3, f4, f5, f6, f7, f8, eT, hneed1))
        case K1{}:
          match s:
            case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
                    e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
              (a2p, +v) = rp
              +hneed1 : {Nat.is_le(KU.need(K2{}, R), f) == True{} : Bool} =
                NatProof.Nat.is_le_succ_inv(KU.need(K2{}, R), f, hneed)
              +ewv : {EV.EV.view(a2p) == t : EV.EV.Tr} = eW
              +evi : {v == id : U32} =
                Equal.trans(U32, v, vid, id, eV,
                  Equal.sym(U32, id, vid, eX))
              +eidx : {U32.add(G.off_cmask(c, gg), v)
                       == U32.add(G.off_cmask(c, gg), id) : U32} =
                Equal.cong(U32, U32,
                  z => U32.add(G.off_cmask(c, gg), z), v, id, evi)
              TW.TW.read_use(
                q => KU.G(t, S, c, gg, kn, f, 2, j, o,
                  St{v, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
                     e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}, q),
                a2p, U32.add(G.off_cmask(c, gg), v), t, ewv,
                a3n => +v3 => er => ev3 => ew3 =>
                  +evm : {v3 == KU.mask_of(w) : U32} =
                    Equal.trans(U32, v3,
                      EV.EV.vget(t, U32.add(G.off_cmask(c, gg), v)),
                      KU.mask_of(w), ew3,
                      Equal.trans(U32,
                        EV.EV.vget(t, U32.add(G.off_cmask(c, gg), v)),
                        EV.EV.vget(t, U32.add(G.off_cmask(c, gg), id)),
                        KU.mask_of(w),
                        Equal.cong(U32, U32,
                          z => EV.EV.vget(t, U32.add(G.off_cmask(c, gg), z)),
                          v, id, evi),
                        f2))
                  KU.kup_go(f, K2{}, j, o, kn, c, gg, S, P, w, id, id, v3,
                    mw, dw, R, t, U32.is_lt(U32.inc(j), kn), {==}, ho, hkn,
                    hok,
                    St{v, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
                       e0, e1, e2, e3, e4, d0, d1, d2, d3, d4},
                    (a3n, v3), eS, eJ, eK, eJK, eP, evi, eM, eD, {==}, ev3,
                    Equal.sym(U32, v3, KU.mask_of(w), evm),
                    f1, f2, f3, f4, f5, f6, f7, f8, eT, hneed1))

        case K2{}:
          match s:
            case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
                    e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
              (a2p, +v) = rp
              +s0 : KU.St = St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
                e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
              +hneed1 : {Nat.is_le(KU.need(K3{}, R), f) == True{} : Bool} =
                NatProof.Nat.is_le_succ_inv(KU.need(K3{}, R), f, hneed)
              +ewv : {EV.EV.view(a2p) == t : EV.EV.Tr} = eW
              +hv : {v == KU.mask_of(w) : U32} =
                Equal.trans(U32, v, vid, KU.mask_of(w), eV,
                  Equal.sym(U32, KU.mask_of(w), vid, eX))
              +eidx : {U32.add(G.off_cdup(c, gg), KU.eCand(s0))
                       == U32.add(G.off_cdup(c, gg), id) : U32} =
                Equal.cong(U32, U32,
                  z => U32.add(G.off_cdup(c, gg), z), KU.eCand(s0), id, eC)
              +ep : {KU.prj(KU.setCmCaSt(s0, v))
                     == KU.ProfS(K3{}, P, w, S) : KU.Pr} =
                Equal.trans(KU.Pr,
                  KU.prj(KU.setCmCaSt(s0, v)),
                  KU.st2(KU.prj(s0), w),
                  KU.ProfS(K3{}, P, w, S),
                  KU.st2_eq(s0, v, w, hv),
                  Equal.trans(KU.Pr,
                    KU.st2(KU.prj(s0), w),
                    KU.st2(KU.ProfS(K2{}, P, w, S), w),
                    KU.ProfS(K3{}, P, w, S),
                    Equal.cong(KU.Pr, KU.Pr, z => KU.st2(z, w),
                      KU.prj(s0),
                      KU.ProfS(K2{}, P, w, S), eP),
                    KU.st3_prscan(P, KU.pQ(P, w), w, {==})))
              TW.TW.read_use(
                q => KU.G(t, S, c, gg, kn, f, 3, j, o,
                  KU.setCmCaSt(s0, v), q),
                a2p, U32.add(G.off_cdup(c, gg), KU.eCand(s0)), t, ewv,
                a3n => +v3 => er => ev3 => ew3 =>
                  +evd : {v3 == KU.dup_of(w) : U32} =
                    Equal.trans(U32, v3,
                      EV.EV.vget(t, U32.add(G.off_cdup(c, gg), KU.eCand(s0))),
                      KU.dup_of(w), ew3,
                      Equal.trans(U32,
                        EV.EV.vget(t, U32.add(G.off_cdup(c, gg), KU.eCand(s0))),
                        EV.EV.vget(t, U32.add(G.off_cdup(c, gg), id)),
                        KU.dup_of(w),
                        Equal.cong(U32, U32,
                          z => EV.EV.vget(t, U32.add(G.off_cdup(c, gg), z)),
                          KU.eCand(s0), id, eC),
                        f3))
                  KU.kup_go(f, K3{}, j, o, kn, c, gg, S, P, w, id, id, v3,
                    KU.mask_of(w), dw, R, t, U32.is_lt(U32.inc(j), kn), {==},
                    ho, hkn, hok,
                    KU.setCmCaSt(s0, v),
                    (a3n, v3), eS, eJ, eK, eJK, ep, eC, hv, eD, {==}, ev3,
                    Equal.sym(U32, v3, KU.dup_of(w), evd),
                    f1, f2, f3, f4, f5, f6, f7, f8, eT, hneed1))
        case K3{}:
          match s:
            case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
                    e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
              (a2p, +v) = rp
              +s0 : KU.St = St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
                e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
              +hneed1 : {Nat.is_le(KU.need(K4{}, R), f) == True{} : Bool} =
                NatProof.Nat.is_le_succ_inv(KU.need(K4{}, R), f, hneed)
              +ewv : {EV.EV.view(a2p) == t : EV.EV.Tr} = eW
              +hv : {v == KU.dup_of(w) : U32} =
                Equal.trans(U32, v, vid, KU.dup_of(w), eV,
                  Equal.sym(U32, KU.dup_of(w), vid, eX))
              +emul : {U32.mul(5, KU.eCand(s0)) == U32.mul(5, id) : U32} =
                Equal.cong(U32, U32, z => U32.mul(5, z), KU.eCand(s0), id, eC)
              +eoa : {U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0)))
                      == U32.add(G.off_cat(c, gg), U32.mul(5, id)) : U32} =
                Equal.cong(U32, U32,
                  z => U32.add(G.off_cat(c, gg), z),
                  U32.mul(5, KU.eCand(s0)), U32.mul(5, id), emul)
              +ep : {KU.prj(KU.setCdSt(s0, v))
                     == KU.ProfS(K4{}, P, w, S) : KU.Pr} =
                Equal.trans(KU.Pr, KU.prj(KU.setCdSt(s0, v)),
                  KU.st3(KU.prj(s0), w), KU.ProfS(K4{}, P, w, S),
                  KU.st3_eq(s0, v, w, hv),
                  Equal.trans(KU.Pr, KU.st3(KU.prj(s0), w),
                    KU.st3(KU.ProfS(K3{}, P, w, S), w),
                    KU.ProfS(K4{}, P, w, S),
                    Equal.cong(KU.Pr, KU.Pr, z => KU.st3(z, w),
                      KU.prj(s0), KU.ProfS(K3{}, P, w, S), eP),
                    KU.st_cd_prscan(P, KU.pQ(P, w), w, {==})))
              TW.TW.read_use(
                q => KU.G(t, S, c, gg, kn, f, 4, j, o,
                  KU.setCdSt(s0, v), q),
                a2p, U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))),
                t, ewv,
                a3n => +v3 => er => ev3 => ew3 =>
                  +evn : {v3 == KU.nbit(KU.nth(0n, w)) : U32} =
                    Equal.trans(U32, v3,
                      EV.EV.vget(t, U32.add(G.off_cat(c, gg),
                        U32.mul(5, KU.eCand(s0)))),
                      KU.nbit(KU.nth(0n, w)), ew3,
                      Equal.trans(U32,
                        EV.EV.vget(t, U32.add(G.off_cat(c, gg),
                          U32.mul(5, KU.eCand(s0)))),
                        EV.EV.vget(t, U32.add(G.off_cat(c, gg),
                          U32.mul(5, id))),
                        KU.nbit(KU.nth(0n, w)),
                        Equal.cong(U32, U32, z => EV.EV.vget(t, z),
                          U32.add(G.off_cat(c, gg),
                            U32.mul(5, KU.eCand(s0))),
                          U32.add(G.off_cat(c, gg), U32.mul(5, id)), eoa),
                        f4))
                  KU.kup_go(f, K4{}, j, o, kn, c, gg, S, P, w, id, id, v3,
                    KU.mask_of(w), KU.dup_of(w), R, t,
                    U32.is_lt(U32.inc(j), kn), {==}, ho, hkn, hok,
                    KU.setCdSt(s0, v), (a3n, v3), eS, eJ, eK, eJK, ep, eC, eM,
                    hv, {==}, ev3,
                    Equal.sym(U32, v3, KU.nbit(KU.nth(0n, w)), evn),
                    f1, f2, f3, f4, f5, f6, f7, f8, eT, hneed1))
        case K4{}:
          match s:
            case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
              (a2p, +v) = rp
              +s0 : KU.St = St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
              +hneed1 : {Nat.is_le(KU.need(K5{}, R), f) == True{} : Bool} =
                NatProof.Nat.is_le_succ_inv(KU.need(K5{}, R), f, hneed)
              +ewv : {EV.EV.view(a2p) == t : EV.EV.Tr} = eW
              +hv : {v == KU.nbit(KU.nth(0n, w)) : U32} =
                Equal.trans(U32, v, vid, KU.nbit(KU.nth(0n, w)), eV,
                  Equal.sym(U32, KU.nbit(KU.nth(0n, w)), vid, eX))
              +emul : {U32.mul(5, KU.eCand(s0)) == U32.mul(5, id) : U32} =
                Equal.cong(U32, U32, z => U32.mul(5, z), KU.eCand(s0), id, eC)
              +eoa : {U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0)))
                      == U32.add(G.off_cat(c, gg), U32.mul(5, id)) : U32} =
                Equal.cong(U32, U32,
                  z => U32.add(G.off_cat(c, gg), z),
                  U32.mul(5, KU.eCand(s0)), U32.mul(5, id), emul)
              +eidx : {U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 1) == U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 1) : U32} =
                Equal.cong(U32, U32, z => U32.add(z, 1), U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), U32.add(G.off_cat(c, gg), U32.mul(5, id)), eoa)
              +ep : {KU.prj(KU.setPos0(s0, v, KU.eM(s0), KU.eDup(s0)))
                     == KU.ProfS(K5{}, P, w, S) : KU.Pr} =
                Equal.trans(KU.Pr,
                  KU.prj(KU.setPos0(s0, v, KU.eM(s0), KU.eDup(s0))),
                  KU.stp(KU.prj(s0), 0n, w),
                  KU.ProfS(K5{}, P, w, S),
                  KU.stp0_eq(s0, v, KU.eM(s0), KU.eDup(s0), w, hv, eM, eD),
                  Equal.trans(KU.Pr,
                    KU.stp(KU.prj(s0), 0n, w),
                    KU.stp(KU.ProfS(K4{}, P, w, S), 0n, w),
                    KU.ProfS(K5{}, P, w, S),
                    Equal.cong(KU.Pr, KU.Pr, z => KU.stp(z, 0n, w),
                      KU.prj(s0), KU.ProfS(K4{}, P, w, S), eP),
                    KU.st4_prscan(P, KU.pQ(P, w), w, {==})))
              TW.TW.read_use(
                q => KU.G(t, S, c, gg, kn, f, 5, j, o,
                  KU.setPos0(s0, v, KU.eM(s0), KU.eDup(s0)), q),
                a2p, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 1), t, ewv,
                a3n => +v3 => er => ev3 => ew3 =>
                  +evn : {v3 == KU.nbit(KU.nth(1n, w)) : U32} =
                    Equal.trans(U32, v3, EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 1)),
                      KU.nbit(KU.nth(1n, w)), ew3,
                      Equal.trans(U32, EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 1)),
                        EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 1)),
                        KU.nbit(KU.nth(1n, w)),
                        Equal.cong(U32, U32, z => EV.EV.vget(t, z),
                          U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 1),
                          U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 1), eidx),
                        f5))
                  KU.kup_go(f, K5{}, j, o, kn, c, gg, S, P, w, id, id, v3,
                    KU.mask_of(w), KU.dup_of(w), R, t,
                    U32.is_lt(U32.inc(j), kn), {==}, ho, hkn, hok,
                    KU.setPos0(s0, v, KU.eM(s0), KU.eDup(s0)), (a3n, v3),
                    eS, eJ, eK, eJK, ep, eC, eM, eD, {==}, ev3,
                    Equal.sym(U32, v3, KU.nbit(KU.nth(1n, w)), evn),
                    f1, f2, f3, f4, f5, f6, f7, f8, eT, hneed1))
        case K5{}:
          match s:
            case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
              (a2p, +v) = rp
              +s0 : KU.St = St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
              +hneed1 : {Nat.is_le(KU.need(K6{}, R), f) == True{} : Bool} =
                NatProof.Nat.is_le_succ_inv(KU.need(K6{}, R), f, hneed)
              +ewv : {EV.EV.view(a2p) == t : EV.EV.Tr} = eW
              +hv : {v == KU.nbit(KU.nth(1n, w)) : U32} =
                Equal.trans(U32, v, vid, KU.nbit(KU.nth(1n, w)), eV,
                  Equal.sym(U32, KU.nbit(KU.nth(1n, w)), vid, eX))
              +emul : {U32.mul(5, KU.eCand(s0)) == U32.mul(5, id) : U32} =
                Equal.cong(U32, U32, z => U32.mul(5, z), KU.eCand(s0), id, eC)
              +eoa : {U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0)))
                      == U32.add(G.off_cat(c, gg), U32.mul(5, id)) : U32} =
                Equal.cong(U32, U32,
                  z => U32.add(G.off_cat(c, gg), z),
                  U32.mul(5, KU.eCand(s0)), U32.mul(5, id), emul)
              +eidx : {U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 2) == U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 2) : U32} =
                Equal.cong(U32, U32, z => U32.add(z, 2), U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), U32.add(G.off_cat(c, gg), U32.mul(5, id)), eoa)
              +ep : {KU.prj(KU.setPos1(s0, v, KU.eM(s0), KU.eDup(s0)))
                     == KU.ProfS(K6{}, P, w, S) : KU.Pr} =
                Equal.trans(KU.Pr,
                  KU.prj(KU.setPos1(s0, v, KU.eM(s0), KU.eDup(s0))),
                  KU.stp(KU.prj(s0), 1n, w),
                  KU.ProfS(K6{}, P, w, S),
                  KU.stp1_eq(s0, v, KU.eM(s0), KU.eDup(s0), w, hv, eM, eD),
                  Equal.trans(KU.Pr,
                    KU.stp(KU.prj(s0), 1n, w),
                    KU.stp(KU.ProfS(K5{}, P, w, S), 1n, w),
                    KU.ProfS(K6{}, P, w, S),
                    Equal.cong(KU.Pr, KU.Pr, z => KU.stp(z, 1n, w),
                      KU.prj(s0), KU.ProfS(K5{}, P, w, S), eP),
                    KU.st6_prscan(P, KU.pQ(P, w), w, {==})))
              TW.TW.read_use(
                q => KU.G(t, S, c, gg, kn, f, 6, j, o,
                  KU.setPos1(s0, v, KU.eM(s0), KU.eDup(s0)), q),
                a2p, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 2), t, ewv,
                a3n => +v3 => er => ev3 => ew3 =>
                  +evn : {v3 == KU.nbit(KU.nth(2n, w)) : U32} =
                    Equal.trans(U32, v3, EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 2)),
                      KU.nbit(KU.nth(2n, w)), ew3,
                      Equal.trans(U32, EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 2)),
                        EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 2)),
                        KU.nbit(KU.nth(2n, w)),
                        Equal.cong(U32, U32, z => EV.EV.vget(t, z),
                          U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 2),
                          U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 2), eidx),
                        f6))
                  KU.kup_go(f, K6{}, j, o, kn, c, gg, S, P, w, id, id, v3,
                    KU.mask_of(w), KU.dup_of(w), R, t,
                    U32.is_lt(U32.inc(j), kn), {==}, ho, hkn, hok,
                    KU.setPos1(s0, v, KU.eM(s0), KU.eDup(s0)), (a3n, v3),
                    eS, eJ, eK, eJK, ep, eC, eM, eD, {==}, ev3,
                    Equal.sym(U32, v3, KU.nbit(KU.nth(2n, w)), evn),
                    f1, f2, f3, f4, f5, f6, f7, f8, eT, hneed1))
        case K6{}:
          match s:
            case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
              (a2p, +v) = rp
              +s0 : KU.St = St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
              +hneed1 : {Nat.is_le(KU.need(K7{}, R), f) == True{} : Bool} =
                NatProof.Nat.is_le_succ_inv(KU.need(K7{}, R), f, hneed)
              +ewv : {EV.EV.view(a2p) == t : EV.EV.Tr} = eW
              +hv : {v == KU.nbit(KU.nth(2n, w)) : U32} =
                Equal.trans(U32, v, vid, KU.nbit(KU.nth(2n, w)), eV,
                  Equal.sym(U32, KU.nbit(KU.nth(2n, w)), vid, eX))
              +emul : {U32.mul(5, KU.eCand(s0)) == U32.mul(5, id) : U32} =
                Equal.cong(U32, U32, z => U32.mul(5, z), KU.eCand(s0), id, eC)
              +eoa : {U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0)))
                      == U32.add(G.off_cat(c, gg), U32.mul(5, id)) : U32} =
                Equal.cong(U32, U32,
                  z => U32.add(G.off_cat(c, gg), z),
                  U32.mul(5, KU.eCand(s0)), U32.mul(5, id), emul)
              +eidx : {U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 3) == U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 3) : U32} =
                Equal.cong(U32, U32, z => U32.add(z, 3), U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), U32.add(G.off_cat(c, gg), U32.mul(5, id)), eoa)
              +ep : {KU.prj(KU.setPos2(s0, v, KU.eM(s0), KU.eDup(s0)))
                     == KU.ProfS(K7{}, P, w, S) : KU.Pr} =
                Equal.trans(KU.Pr,
                  KU.prj(KU.setPos2(s0, v, KU.eM(s0), KU.eDup(s0))),
                  KU.stp(KU.prj(s0), 2n, w),
                  KU.ProfS(K7{}, P, w, S),
                  KU.stp2_eq(s0, v, KU.eM(s0), KU.eDup(s0), w, hv, eM, eD),
                  Equal.trans(KU.Pr,
                    KU.stp(KU.prj(s0), 2n, w),
                    KU.stp(KU.ProfS(K6{}, P, w, S), 2n, w),
                    KU.ProfS(K7{}, P, w, S),
                    Equal.cong(KU.Pr, KU.Pr, z => KU.stp(z, 2n, w),
                      KU.prj(s0), KU.ProfS(K6{}, P, w, S), eP),
                    KU.st7_prscan(P, KU.pQ(P, w), w, {==})))
              TW.TW.read_use(
                q => KU.G(t, S, c, gg, kn, f, 7, j, o,
                  KU.setPos2(s0, v, KU.eM(s0), KU.eDup(s0)), q),
                a2p, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 3), t, ewv,
                a3n => +v3 => er => ev3 => ew3 =>
                  +evn : {v3 == KU.nbit(KU.nth(3n, w)) : U32} =
                    Equal.trans(U32, v3, EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 3)),
                      KU.nbit(KU.nth(3n, w)), ew3,
                      Equal.trans(U32, EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 3)),
                        EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 3)),
                        KU.nbit(KU.nth(3n, w)),
                        Equal.cong(U32, U32, z => EV.EV.vget(t, z),
                          U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 3),
                          U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 3), eidx),
                        f7))
                  KU.kup_go(f, K7{}, j, o, kn, c, gg, S, P, w, id, id, v3,
                    KU.mask_of(w), KU.dup_of(w), R, t,
                    U32.is_lt(U32.inc(j), kn), {==}, ho, hkn, hok,
                    KU.setPos2(s0, v, KU.eM(s0), KU.eDup(s0)), (a3n, v3),
                    eS, eJ, eK, eJK, ep, eC, eM, eD, {==}, ev3,
                    Equal.sym(U32, v3, KU.nbit(KU.nth(3n, w)), evn),
                    f1, f2, f3, f4, f5, f6, f7, f8, eT, hneed1))
        case K7{}:
          match s:
            case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
              (a2p, +v) = rp
              +s0 : KU.St = St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
              +hneed1 : {Nat.is_le(KU.need(K8{}, R), f) == True{} : Bool} =
                NatProof.Nat.is_le_succ_inv(KU.need(K8{}, R), f, hneed)
              +ewv : {EV.EV.view(a2p) == t : EV.EV.Tr} = eW
              +hv : {v == KU.nbit(KU.nth(3n, w)) : U32} =
                Equal.trans(U32, v, vid, KU.nbit(KU.nth(3n, w)), eV,
                  Equal.sym(U32, KU.nbit(KU.nth(3n, w)), vid, eX))
              +emul : {U32.mul(5, KU.eCand(s0)) == U32.mul(5, id) : U32} =
                Equal.cong(U32, U32, z => U32.mul(5, z), KU.eCand(s0), id, eC)
              +eoa : {U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0)))
                      == U32.add(G.off_cat(c, gg), U32.mul(5, id)) : U32} =
                Equal.cong(U32, U32,
                  z => U32.add(G.off_cat(c, gg), z),
                  U32.mul(5, KU.eCand(s0)), U32.mul(5, id), emul)
              +eidx : {U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 4) == U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 4) : U32} =
                Equal.cong(U32, U32, z => U32.add(z, 4), U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), U32.add(G.off_cat(c, gg), U32.mul(5, id)), eoa)
              +ep : {KU.prj(KU.setPos3(s0, v, KU.eM(s0), KU.eDup(s0)))
                     == KU.ProfS(K8{}, P, w, S) : KU.Pr} =
                Equal.trans(KU.Pr,
                  KU.prj(KU.setPos3(s0, v, KU.eM(s0), KU.eDup(s0))),
                  KU.stp(KU.prj(s0), 3n, w),
                  KU.ProfS(K8{}, P, w, S),
                  KU.stp3_eq(s0, v, KU.eM(s0), KU.eDup(s0), w, hv, eM, eD),
                  Equal.trans(KU.Pr,
                    KU.stp(KU.prj(s0), 3n, w),
                    KU.stp(KU.ProfS(K7{}, P, w, S), 3n, w),
                    KU.ProfS(K8{}, P, w, S),
                    Equal.cong(KU.Pr, KU.Pr, z => KU.stp(z, 3n, w),
                      KU.prj(s0), KU.ProfS(K7{}, P, w, S), eP),
                    KU.st8_prscan(P, KU.pQ(P, w), w, {==})))
              TW.TW.read_use(
                q => KU.G(t, S, c, gg, kn, f, 8, j, o,
                  KU.setPos3(s0, v, KU.eM(s0), KU.eDup(s0)), q),
                a2p, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 4), t, ewv,
                a3n => +v3 => er => ev3 => ew3 =>
                  +evn : {v3 == KU.nbit(KU.nth(4n, w)) : U32} =
                    Equal.trans(U32, v3, EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 4)),
                      KU.nbit(KU.nth(4n, w)), ew3,
                      Equal.trans(U32, EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 4)),
                        EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 4)),
                        KU.nbit(KU.nth(4n, w)),
                        Equal.cong(U32, U32, z => EV.EV.vget(t, z),
                          U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, KU.eCand(s0))), 4),
                          U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id)), 4), eidx),
                        f8))
                  KU.kup_go(f, K8{}, j, o, kn, c, gg, S, P, w, id, id, v3,
                    KU.mask_of(w), KU.dup_of(w), R, t,
                    U32.is_lt(U32.inc(j), kn), {==}, ho, hkn, hok,
                    KU.setPos3(s0, v, KU.eM(s0), KU.eDup(s0)), (a3n, v3),
                    eS, eJ, eK, eJK, ep, eC, eM, eD, {==}, ev3,
                    Equal.sym(U32, v3, KU.nbit(KU.nth(4n, w)), evn),
                    f1, f2, f3, f4, f5, f6, f7, f8, eT, hneed1))
        case K8{}:
          match b:
            case True{}:
              match s:
                case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
                        e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
                  (a2p, +v) = rp
                  +s0 : KU.St = St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3,
                    a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
                  +newSt : KU.St =
                    KU.setPos4(s0, v, KU.eM(s0), KU.eDup(s0))
                  +j2 : U32 = U32.inc(j)
                  +more : U32 = A.lt01(j2, kn)
                  +idx : U32 = A.sel(more, U32.add(o, j2), 0)
                  +ewv : {EV.EV.view(a2p) == t : EV.EV.Tr} = eW
                  +hv : {v == KU.nbit(KU.nth(4n, w)) : U32} =
                    Equal.trans(U32, v, vid, KU.nbit(KU.nth(4n, w)), eV,
                      Equal.sym(U32, KU.nbit(KU.nth(4n, w)), vid, eX))
                  +epq : {KU.prj(newSt) == KU.PrOf(KU.pQ(P, w)) : KU.Pr} =
                    Equal.trans(KU.Pr, KU.prj(newSt),
                      KU.stp(KU.prj(s0), 4n, w), KU.PrOf(KU.pQ(P, w)),
                      KU.stp4_eq(s0, v, KU.eM(s0), KU.eDup(s0), w, hv, eM, eD),
                      Equal.trans(KU.Pr, KU.stp(KU.prj(s0), 4n, w),
                        KU.stp(KU.ProfS(K8{}, P, w, S), 4n, w),
                        KU.PrOf(KU.pQ(P, w)),
                        Equal.cong(KU.Pr, KU.Pr, z => KU.stp(z, 4n, w),
                          KU.prj(s0), KU.ProfS(K8{}, P, w, S), eP),
                        KU.st9_prscan(P, KU.pQ(P, w), w, {==})))
                  +hj : {U32.is_lt(j, 1073741824) == True{} : Bool} =
                    KU.bound_j(j, kn, hkn, eJK)
                  +hjinc : {U32.to_nat(U32.inc(j))
                            == Nat.add(1n, U32.to_nat(j)) : Nat} =
                    KU.inc_nat30(j, hj)
                  +hinc : {U32.is_lt(U32.inc(j), kn) == True{} : Bool} =
                    Equal.sym(Bool, True{}, U32.is_lt(U32.inc(j), kn), eb)
                  +hpos : {Nat.is_lt(0n, KU.elent(R)) == True{} : Bool} =
                    KU.elent_pos_of_more(P, w, R, S, j, kn, eS, eJ, eK,
                      hjinc, hinc)
                  +nid : U32 = KU.head_id(R, hpos)
                  +nw : +List<Nat> = KU.head_word(R, hpos)
                  +nt : +List<KU.Entry> = KU.tail_entries(R, hpos)
                  +hbi : {U32.is_lt(U32.inc(j), 1073741824) == True{} : Bool} =
                    KU.bound_inc(j, kn, hkn, hinc)
                  +hab : {U32.is_lt(U32.add(o, j), 1073741824) == True{}
                          : Bool} =
                    KU.bound_add(o, j, kn, ho, hkn, hok, hj, eJK)
                  +tpos : {U32.add(o, U32.inc(j)) == U32.inc(U32.add(o, j))
                           : U32} =
                    KU.add_inc_r(o, j, ho, hj, hbi, hab)
                  +eTp : KU.TblOk(t, U32.add(o, j2), c, gg, R) =
                    KU.tbl_pos(t, U32.inc(U32.add(o, j)), U32.add(o, j2),
                      c, gg, R,
                      Equal.sym(U32, U32.add(o, U32.inc(j)),
                        U32.inc(U32.add(o, j)), tpos), eT)
                  +h1 : {EV.EV.vget(t, U32.add(o, j2)) == nid : U32} =
                    KU.nf1(t, U32.add(o, j2), c, gg, R, eTp, hpos)
                  +h2 : {EV.EV.vget(t, U32.add(G.off_cmask(c, gg), nid))
                         == KU.mask_of(nw) : U32} =
                    KU.nf2(t, U32.add(o, j2), c, gg, R, eTp, hpos)
                  +h3 : {EV.EV.vget(t, U32.add(G.off_cdup(c, gg), nid))
                         == KU.dup_of(nw) : U32} =
                    KU.nf3(t, U32.add(o, j2), c, gg, R, eTp, hpos)
                  +h4 : {EV.EV.vget(t, U32.add(G.off_cat(c, gg),
                            U32.mul(5, nid)))
                         == KU.nbit(KU.nth(0n, nw)) : U32} =
                    KU.nf4(t, U32.add(o, j2), c, gg, R, eTp, hpos)
                  +h5 : {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg),
                            U32.mul(5, nid)), 1))
                         == KU.nbit(KU.nth(1n, nw)) : U32} =
                    KU.nf5(t, U32.add(o, j2), c, gg, R, eTp, hpos)
                  +h6 : {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg),
                            U32.mul(5, nid)), 2))
                         == KU.nbit(KU.nth(2n, nw)) : U32} =
                    KU.nf6(t, U32.add(o, j2), c, gg, R, eTp, hpos)
                  +h7 : {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg),
                            U32.mul(5, nid)), 3))
                         == KU.nbit(KU.nth(3n, nw)) : U32} =
                    KU.nf7(t, U32.add(o, j2), c, gg, R, eTp, hpos)
                  +h8 : {EV.EV.vget(t, U32.add(U32.add(G.off_cat(c, gg),
                            U32.mul(5, nid)), 4))
                         == KU.nbit(KU.nth(4n, nw)) : U32} =
                    KU.nf8(t, U32.add(o, j2), c, gg, R, eTp, hpos)
                  +eT2 : KU.TblOk(t, U32.inc(U32.add(o, j2)), c, gg, nt) =
                    KU.ntbl(t, U32.add(o, j2), c, gg, R, eTp, hpos)
                  +hneed1 : {Nat.is_le(KU.need(K0{}, nt), f) == True{}
                             : Bool} =
                    KU.hneed_next(R, f, hpos, hneed)
                  +eS2 : {List.append(&2, +List<Nat>, KU.pQ(P, w),
                            nw <> KU.ewords(nt)) == S : +List<+List<Nat>>} =
                    KU.es_advance(P, w, R, S, eS, hpos)
                  +eJ2 : {U32.to_nat(j2) == KU.lenw(KU.pQ(P, w)) : Nat} =
                    Equal.trans(Nat, U32.to_nat(j2),
                      Nat.add(1n, U32.to_nat(j)),
                      KU.lenw(KU.pQ(P, w)), hjinc,
                      Equal.trans(Nat, Nat.add(1n, U32.to_nat(j)),
                        Nat.add(U32.to_nat(j), 1n),
                        KU.lenw(KU.pQ(P, w)),
                        NatProof.NatPrf.add_comm(1n, U32.to_nat(j)),
                        Equal.trans(Nat, Nat.add(U32.to_nat(j), 1n),
                          Nat.add(KU.lenw(P), 1n),
                          KU.lenw(KU.pQ(P, w)),
                          Equal.cong(Nat, Nat, z => Nat.add(z, 1n),
                            U32.to_nat(j), KU.lenw(P), eJ),
                          Equal.sym(Nat, KU.lenw(KU.pQ(P, w)),
                            Nat.add(KU.lenw(P), 1n),
                            KU.lenw_app_one(P, w)))))
                  +hm1 : {more == 1 : U32} =
                    Equal.trans(U32, more,
                      FA.FA.b01(U32.is_lt(U32.inc(j), kn)), 1,
                      FA.FA.lt01_eq(j2, kn, GL.GL.lt31_of_lt30(j2, hbi),
                        GL.GL.lt31_of_lt30(kn, hkn)),
                      Equal.trans(U32,
                        FA.FA.b01(U32.is_lt(U32.inc(j), kn)),
                        FA.FA.b01(True{}), 1,
                        Equal.cong(Bool, U32, z => FA.FA.b01(z),
                          U32.is_lt(U32.inc(j), kn), True{}, hinc),
                        {==}))
                  +hsel : {0 == A.sel(more, 0, 9) : U32} =
                    Equal.trans(U32, 0, A.sel(1, 0, 9), A.sel(more, 0, 9),
                      Equal.sym(U32, A.sel(1, 0, 9), 0,
                        FA.FA.sel_true(0, 9)),
                      Equal.cong(U32, U32, z => A.sel(z, 0, 9), 1, more,
                        Equal.sym(U32, more, 1, hm1)))
                  TW.TW.read_use(
                    q => KU.G(t, S, c, gg, kn, f, A.sel(more, 0, 9), j2, o,
                      newSt, q),
                    a2p, idx, t, ewv,
                    a3n => +v3 => er => ev3 => ew3 =>
                      %hsel : KU.G(t, S, c, gg, kn, f, _, j2, o, newSt,
                        (a3n, v3))
                      KU.kup_go(f, K0{}, j2, o, kn, c, gg, S, KU.pQ(P, w),
                        nw, nid, id, v3, KU.mask_of(w), KU.dup_of(w), nt,
                        t, U32.is_lt(U32.inc(j2), kn), {==}, ho, hkn, hok,
                        newSt, (a3n, v3), eS2, eJ2, eK, hinc, epq, eC, eM,
                        eD, {==}, ev3, {==}, h1, h2, h3, h4, h5, h6, h7, h8,
                        eT2, hneed1))
            case False{}:
              match s:
                case St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3, a4,
                        e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}:
                  (a2p, +v) = rp
                  +s0 : KU.St = St{cand, m, dup, cm, ca, cd, a0, a1, a2, a3,
                    a4, e0, e1, e2, e3, e4, d0, d1, d2, d3, d4}
                  +newSt : KU.St =
                    KU.setPos4(s0, v, KU.eM(s0), KU.eDup(s0))
                  +j2 : U32 = U32.inc(j)
                  +more : U32 = A.lt01(j2, kn)
                  +idx : U32 = A.sel(more, U32.add(o, j2), 0)
                  +ewv : {EV.EV.view(a2p) == t : EV.EV.Tr} = eW
                  +hv : {v == KU.nbit(KU.nth(4n, w)) : U32} =
                    Equal.trans(U32, v, vid, KU.nbit(KU.nth(4n, w)), eV,
                      Equal.sym(U32, KU.nbit(KU.nth(4n, w)), vid, eX))
                  +epq : {KU.prj(newSt) == KU.PrOf(KU.pQ(P, w)) : KU.Pr} =
                    Equal.trans(KU.Pr, KU.prj(newSt),
                      KU.stp(KU.prj(s0), 4n, w), KU.PrOf(KU.pQ(P, w)),
                      KU.stp4_eq(s0, v, KU.eM(s0), KU.eDup(s0), w, hv, eM, eD),
                      Equal.trans(KU.Pr, KU.stp(KU.prj(s0), 4n, w),
                        KU.stp(KU.ProfS(K8{}, P, w, S), 4n, w),
                        KU.PrOf(KU.pQ(P, w)),
                        Equal.cong(KU.Pr, KU.Pr, z => KU.stp(z, 4n, w),
                          KU.prj(s0), KU.ProfS(K8{}, P, w, S), eP),
                        KU.st9_prscan(P, KU.pQ(P, w), w, {==})))
                  +hdone : {U32.is_lt(U32.inc(j), kn) == False{} : Bool} =
                    Equal.sym(Bool, False{}, U32.is_lt(U32.inc(j), kn), eb)
                  +hj : {U32.is_lt(j, 1073741824) == True{} : Bool} =
                    KU.bound_j(j, kn, hkn, eJK)
                  +hjinc : {U32.to_nat(U32.inc(j))
                            == Nat.add(1n, U32.to_nat(j)) : Nat} =
                    KU.inc_nat30(j, hj)
                  +hz : {KU.elent(R) == 0n : Nat} =
                    KU.elent_zero_of_done(P, w, R, S, j, kn, eS, eJ, eK,
                      hjinc, hdone)
                  +hR : {R == Nil{} : List<&2, KU.Entry>} =
                    KU.nil_of_elent_zero(R, hz)
                  +eN : {KU.ewords(Nil{}) == KU.ewords(R)
                         : List<&2, List<&2, Nat>>} =
                    Equal.cong(+List<KU.Entry>, +List<+List<Nat>>,
                      z => KU.ewords(z), Nil{}, R,
                      Equal.sym(+List<KU.Entry>, R, Nil{}, hR))
                  +eSnil : {List.append(&2, +List<Nat>, P,
                              w <> KU.ewords(Nil{})) == S
                            : +List<+List<Nat>>} =
                    Equal.trans(+List<+List<Nat>>,
                      List.append(&2, +List<Nat>, P, w <> KU.ewords(Nil{})),
                      List.append(&2, +List<Nat>, P, w <> KU.ewords(R)), S,
                      Equal.cong(+List<+List<Nat>>, +List<+List<Nat>>,
                        z => List.append(&2, +List<Nat>, P, w <> z),
                        KU.ewords(Nil{}), KU.ewords(R), eN),
                      eS)
                  +hneed1 : {Nat.is_le(KU.need(F9{}, Nil{}), f) == True{}
                             : Bool} =
                    KU.hneed_done(R, f, hz, hneed)
                  +hjk : {Nat.is_lt(U32.to_nat(j), U32.to_nat(kn))
                          == True{} : Bool} =
                    Equal.trans(Bool,
                      Nat.is_lt(U32.to_nat(j), U32.to_nat(kn)),
                      U32.is_lt(j, kn), True{},
                      Equal.sym(Bool, U32.is_lt(j, kn),
                        Nat.is_lt(U32.to_nat(j), U32.to_nat(kn)),
                        FU.FU.u32_is_lt_nat(j, kn)), eJK)
                  +hltN : {Nat.is_lt(U32.to_nat(U32.inc(j)), U32.to_nat(kn))
                           == False{} : Bool} =
                    Equal.trans(Bool,
                      Nat.is_lt(U32.to_nat(U32.inc(j)), U32.to_nat(kn)),
                      U32.is_lt(U32.inc(j), kn), False{},
                      Equal.sym(Bool, U32.is_lt(U32.inc(j), kn),
                        Nat.is_lt(U32.to_nat(U32.inc(j)), U32.to_nat(kn)),
                        FU.FU.u32_is_lt_nat(U32.inc(j), kn)), hdone)
                  +hlt2 : {Nat.is_lt(Nat.add(1n, U32.to_nat(j)),
                                     U32.to_nat(kn)) == False{} : Bool} =
                    Equal.trans(Bool,
                      Nat.is_lt(Nat.add(1n, U32.to_nat(j)),
                        U32.to_nat(kn)),
                      Nat.is_lt(U32.to_nat(U32.inc(j)), U32.to_nat(kn)),
                      False{},
                      Equal.sym(Bool,
                        Nat.is_lt(U32.to_nat(U32.inc(j)), U32.to_nat(kn)),
                        Nat.is_lt(Nat.add(1n, U32.to_nat(j)),
                          U32.to_nat(kn)),
                        Equal.cong(Nat, Bool,
                          z => Nat.is_lt(z, U32.to_nat(kn)),
                          U32.to_nat(U32.inc(j)),
                          Nat.add(1n, U32.to_nat(j)), hjinc)),
                      hltN)
                  +hle2 : {Nat.is_le(Nat.add(1n, U32.to_nat(j)),
                                     U32.to_nat(kn)) == True{} : Bool} =
                    KU.is_le_succ_of_lt(U32.to_nat(j), U32.to_nat(kn), hjk)
                  +heq : {Nat.add(1n, U32.to_nat(j)) == U32.to_nat(kn)
                          : Nat} =
                    KU.nat_eq_of_le_not_lt(Nat.add(1n, U32.to_nat(j)),
                      U32.to_nat(kn), hle2, hlt2)
                  +heqU : {U32.inc(j) == kn : U32} =
                    KU.u32_eq_of_nat_eq(U32.inc(j), kn,
                      Equal.trans(Nat, U32.to_nat(U32.inc(j)),
                        Nat.add(1n, U32.to_nat(j)), U32.to_nat(kn),
                        hjinc, heq))
                  +hbi30 : {U32.is_lt(U32.inc(j), 1073741824) == True{}
                            : Bool} =
                    Equal.trans(Bool, U32.is_lt(U32.inc(j), 1073741824),
                      U32.is_lt(kn, 1073741824), True{},
                      Equal.cong(U32, Bool, z => U32.is_lt(z, 1073741824),
                        U32.inc(j), kn, heqU), hkn)
                  +hm0 : {A.lt01(U32.inc(j), kn) == 0 : U32} =
                    Equal.trans(U32, A.lt01(U32.inc(j), kn),
                      FA.FA.b01(U32.is_lt(U32.inc(j), kn)), 0,
                      FA.FA.lt01_eq(U32.inc(j), kn,
                        GL.GL.lt31_of_lt30(U32.inc(j), hbi30),
                        GL.GL.lt31_of_lt30(kn, hkn)),
                      Equal.trans(U32,
                        FA.FA.b01(U32.is_lt(U32.inc(j), kn)),
                        FA.FA.b01(False{}), 0,
                        Equal.cong(Bool, U32, z => FA.FA.b01(z),
                          U32.is_lt(U32.inc(j), kn), False{}, hdone), {==}))
                  +hph : {A.sel(A.lt01(U32.inc(j), kn), 0, 9) == 9 : U32} =
                    Equal.trans(U32, A.sel(A.lt01(U32.inc(j), kn), 0, 9),
                      A.sel(0, 0, 9), 9,
                      Equal.cong(U32, U32, z => A.sel(z, 0, 9),
                        A.lt01(U32.inc(j), kn), 0, hm0),
                      FA.FA.sel_false(0, 9))
                  +hph9 : {9 == A.sel(A.lt01(U32.inc(j), kn), 0, 9) : U32} =
                    Equal.sym(U32, A.sel(A.lt01(U32.inc(j), kn), 0, 9), 9,
                      hph)
                  +eQS : {KU.pQ(P, w) == S : +List<+List<Nat>>} = eSnil
                  +ep : {KU.prj(newSt) == KU.ProfS(F9{}, P, w, S) : KU.Pr} =
                    Equal.trans(KU.Pr, KU.prj(newSt),
                      KU.PrOf(KU.pQ(P, w)), KU.ProfS(F9{}, P, w, S), epq,
                      Equal.cong(+List<+List<Nat>>, KU.Pr, z => KU.PrOf(z),
                        KU.pQ(P, w), S, eQS))
                  TW.TW.read_use(
                    q => KU.G(t, S, c, gg, kn, f,
                      A.sel(A.lt01(U32.inc(j), kn), 0, 9), j2, o, newSt, q),
                    a2p, idx, t, ewv,
                    a3n => +v3 => er => ev3 => ew3 =>
                      %hph9 : KU.G(t, S, c, gg, kn, f, _, j2, o, newSt,
                        (a3n, v3))
                      KU.kup_fin(f, KF9{}, j2, o, kn, c, gg, S, newSt,
                        (a3n, v3), t, ep, ev3,
                        NatProof.Nat.is_le_trans(KU.needc(F9{}),
                          KU.need(F9{}, Nil{}), f,
                          KU.needc_le_need(F9{}, Nil{}), hneed1)))
        case F9{}:
          KU.kup_fin(1n+f, KF9{}, j, o, kn, c, gg, S, s, rp, t, eP,
            eW, NatProof.Nat.is_le_trans(KU.needc(F9{}),
              KU.need(F9{}, R), 1n+f, KU.needc_le_need(F9{}, R),
              hneed))
        case F17{}:
          KU.kup_fin(1n+f, KF17{}, j, o, kn, c, gg, S, s, rp, t, eP,
            eW, NatProof.Nat.is_le_trans(KU.needc(F17{}),
              KU.need(F17{}, R), 1n+f, KU.needc_le_need(F17{}, R),
              hneed))
        case F18{}:
          KU.kup_fin(1n+f, KF18{}, j, o, kn, c, gg, S, s, rp, t, eP,
            eW, NatProof.Nat.is_le_trans(KU.needc(F18{}),
              KU.need(F18{}, R), 1n+f, KU.needc_le_need(F18{}, R),
              hneed))
        case F19{}:
          KU.kup_fin(1n+f, KF19{}, j, o, kn, c, gg, S, s, rp, t, eP,
            eW, NatProof.Nat.is_le_trans(KU.needc(F19{}),
              KU.need(F19{}, R), 1n+f, KU.needc_le_need(F19{}, R),
              hneed))
        case F20{}:
          KU.kup_fin(1n+f, KF20{}, j, o, kn, c, gg, S, s, rp, t, eP,
            eW, NatProof.Nat.is_le_trans(KU.needc(F20{}),
              KU.need(F20{}, R), 1n+f, KU.needc_le_need(F20{}, R),
              hneed))
        case FE{}:
          KU.kup_fin(1n+f, KFE{}, j, o, kn, c, gg, S, s, rp, t, eP,
            eW, NatProof.Nat.is_le_trans(KU.needc(FE{}),
              KU.need(FE{}, R), 1n+f, KU.needc_le_need(FE{}, R),
              hneed))

# ---------------------------------------------------------------------------
# Section 19: the per-candidate table segment as head facts
# ---------------------------------------------------------------------------
#
# `KU.TblSeg` is the entry-list form of the table hypothesis: one record of the
# set cell and the five table cells per remaining candidate, followed by the
# head word check. Its head is the same nine facts as `KU.HeadFacts`, with the
# recursive tail under the word check, so the two are related by one split of
# the last pair.

def KU.tblseg_head(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +id: U32,
    +w: +List<Nat>, +R: +List<KU.Entry>,
    +e: KU.TblSeg(t, pos, c, gg, Con{Ent{id, w}, R})) ->
  KU.HeadFacts(t, pos, c, gg, id, w):
  match e:
    case Arr.DPair{+h0, +r0}:
      Arr.DPair{+h1, +r1} = r0
      Arr.DPair{+h2, +r2} = r1
      Arr.DPair{+h3, +r3} = r2
      Arr.DPair{+h4, +r4} = r3
      Arr.DPair{+h5, +r5} = r4
      Arr.DPair{+h6, +r6} = r5
      Arr.DPair{+h7, +r7} = r6
      Arr.DPair{+h8, +tail} = r7
      Arr.DPair{h0, Arr.DPair{h1, Arr.DPair{h2, Arr.DPair{h3,
        Arr.DPair{h4, Arr.DPair{h5, Arr.DPair{h6,
          Arr.DPair{h7, h8}}}}}}}}

def KU.tblseg_tail(+t: EV.EV.Tr, +pos: U32, +c: U32, +gg: U32, +id: U32,
    +w: +List<Nat>, +R: +List<KU.Entry>,
    +e: KU.TblSeg(t, pos, c, gg, Con{Ent{id, w}, R})) ->
  KU.TblSeg(t, U32.inc(pos), c, gg, R):
  match e:
    case Arr.DPair{+h0, +r0}:
      Arr.DPair{+h1, +r1} = r0
      Arr.DPair{+h2, +r2} = r1
      Arr.DPair{+h3, +r3} = r2
      Arr.DPair{+h4, +r4} = r3
      Arr.DPair{+h5, +r5} = r4
      Arr.DPair{+h6, +r6} = r5
      Arr.DPair{+h7, +r7} = r6
      Arr.DPair{+h8, +tail} = r7
      tail

# A segment check gives the loop's table check, entry by entry.
def KU.tblseg_tblok(+t: EV.EV.Tr, +es: +List<KU.Entry>, +pos: U32, +c: U32,
    +gg: U32, +e: KU.TblSeg(t, pos, c, gg, es)) ->
  KU.TblOk(t, pos, c, gg, es):
  match es:
    case Nil{}:
      Unit{}
    case Con{+en, +rst}:
      match en:
        case Ent{id2, w2}:
          +eh = KU.tblseg_head(t, pos, c, gg, id2, w2, rst, e)
          +et = KU.tblseg_tail(t, pos, c, gg, id2, w2, rst, e)
          Arr.DPair{eh, KU.tblseg_tblok(t, rst, U32.inc(pos), c, gg, et)}

# ---------------------------------------------------------------------------
# Section 20: the result cell is untouched by the five profile rows
# ---------------------------------------------------------------------------
#
# The loop's post-scan view writes the result cell first and then five rows of
# six profile cells. Reading the result cell back therefore walks the writes
# from the outside in: every profile cell is a different cell, so the six
# `vset`s of a row are removed with `EV.vget_vset_diff`, and the innermost write
# is the one read with `EV.vget_vset_same`.
#
# The cell bounds come from the layout only: the result cell is below the
# profile region and every profile cell is below its end. The array depth `d`
# is a parameter, with the fit fact stated as a Nat bound to avoid normalising
# a power of two.

# `to_nat` of `2^k` is `FT.pow2(k)`, for a position inside the word.
def KU.to_nat_pow2_word(+k: Nat, +m: Nat,
    +hk: {Nat.is_lt(k, m) == True{} : Bool}) ->
  {Word.to_nat(m, Arr.Arr.pow2_word(k, m)) == FT.FT.pow2(k) : Nat}:
  match k m:
    case _ 0n:
      Empty.absurd(
        {Word.to_nat(0n, Arr.Arr.pow2_word(k, 0n)) == FT.FT.pow2(k) : Nat},
        Logic.Proof.false_ne_true(hk))
    case 0n 1n++mp:
      Equal.trans(Nat,
        Word.to_nat(1n+mp, Arr.Arr.pow2_word(0n, 1n+mp)),
        Nat.add(1n, Nat.double(Word.to_nat(mp, Word.zero(mp)))), 1n,
        {==},
        Equal.trans(Nat,
          Nat.add(1n, Nat.double(Word.to_nat(mp, Word.zero(mp)))),
          Nat.add(1n, Nat.double(0n)), 1n,
          Equal.cong(Nat, Nat, z => Nat.add(1n, Nat.double(z)),
            Word.to_nat(mp, Word.zero(mp)), 0n, FT.FT.word_to_nat_zero(mp)),
          {==}))
    case 1n++kp 1n++mp:
      +ih : {Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp)) == FT.FT.pow2(kp)
             : Nat} = KU.to_nat_pow2_word(kp, mp, hk)
      +ed : {Nat.double(Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp)))
             == Nat.add(Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp)),
                 Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp))) : Nat} =
        FT.FT.double_eq_add(Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp)))
      Equal.trans(Nat,
        Word.to_nat(1n+mp, Arr.Arr.pow2_word(1n+kp, 1n+mp)),
        Nat.double(Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp))),
        FT.FT.pow2(1n+kp),
        {==},
        Equal.trans(Nat,
          Nat.double(Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp))),
          Nat.add(Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp)),
            Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp))),
          FT.FT.pow2(1n+kp),
          ed,
          Equal.cong(Nat, Nat, z => Nat.add(z, z),
            Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp)), FT.FT.pow2(kp), ih)))

def KU.to_nat_pow2_u32(+k: Nat,
    +hk: {Nat.is_lt(k, 32n) == True{} : Bool}) ->
  {U32.to_nat(Arr.Arr.pow2_u32(k)) == FT.FT.pow2(k) : Nat}:
  KU.to_nat_pow2_word(k, 32n, hk)

# The sum of the profile offset and a small index stays below `2^30`, because
# the profile table's own end (`off_mtab`) does.
def KU.prof_add_lt30(+c: U32, +gg: U32, +i: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hmul31: {U32.is_lt(U32.mul(i, 6), 2147483648) == True{} : Bool},
    +hsmall: {Nat.is_lt(U32.to_nat(U32.mul(i, 6)),
                        U32.to_nat(G.prof_size())) == True{} : Bool}) ->
  {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(i, 6)), 1073741824)
   == True{} : Bool}:
  +hoff30 : {U32.is_lt(G.off_prof(c, gg), 1073741824) == True{} : Bool} =
    GL.GL.off_prof_lt(c, gg, hlay)
  +hoff31 : {U32.is_lt(G.off_prof(c, gg), 2147483648) == True{} : Bool} =
    GL.GL.lt31_of_lt30(G.off_prof(c, gg), hoff30)
  +hprof31 : {U32.is_lt(G.prof_size(), 2147483648) == True{} : Bool} = {==}
  +e1 : {U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6)))
         == Nat.add(U32.to_nat(G.off_prof(c, gg)),
                    U32.to_nat(U32.mul(i, 6))) : Nat} =
    FU.FU.u32_add_nat(G.off_prof(c, gg), U32.mul(i, 6), hoff31, hmul31)
  +e2 : {U32.to_nat(U32.add(G.off_prof(c, gg), G.prof_size()))
         == Nat.add(U32.to_nat(G.off_prof(c, gg)),
                    U32.to_nat(G.prof_size())) : Nat} =
    FU.FU.u32_add_nat(G.off_prof(c, gg), G.prof_size(), hoff31, hprof31)
  +hltn : {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                             U32.to_nat(U32.mul(i, 6))),
                     Nat.add(U32.to_nat(G.off_prof(c, gg)),
                             U32.to_nat(G.prof_size()))) == True{} : Bool} =
    FT.FT.nat_lt_add_l(U32.to_nat(U32.mul(i, 6)),
      U32.to_nat(G.prof_size()), U32.to_nat(G.off_prof(c, gg)), hsmall)
  +hltu : {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(i, 6)),
                     U32.add(G.off_prof(c, gg), G.prof_size())) == True{}
           : Bool} =
    Equal.trans(Bool,
      U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(i, 6)),
        U32.add(G.off_prof(c, gg), G.prof_size())),
      Nat.is_lt(U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6))),
        U32.to_nat(U32.add(G.off_prof(c, gg), G.prof_size()))),
      True{},
      FU.FU.u32_is_lt_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6)),
        U32.add(G.off_prof(c, gg), G.prof_size())),
      Equal.trans(Bool,
        Nat.is_lt(U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6))),
          U32.to_nat(U32.add(G.off_prof(c, gg), G.prof_size()))),
        Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                          U32.to_nat(U32.mul(i, 6))),
          Nat.add(U32.to_nat(G.off_prof(c, gg)),
                  U32.to_nat(G.prof_size()))),
        True{},
        Equal.trans(Bool,
          Nat.is_lt(U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6))),
            U32.to_nat(U32.add(G.off_prof(c, gg), G.prof_size()))),
          Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                            U32.to_nat(U32.mul(i, 6))),
            U32.to_nat(U32.add(G.off_prof(c, gg), G.prof_size()))),
          Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                            U32.to_nat(U32.mul(i, 6))),
            Nat.add(U32.to_nat(G.off_prof(c, gg)),
                    U32.to_nat(G.prof_size()))),
          Equal.cong(Nat, Bool,
            z => Nat.is_lt(z,
              U32.to_nat(U32.add(G.off_prof(c, gg), G.prof_size()))),
            U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6))),
            Nat.add(U32.to_nat(G.off_prof(c, gg)),
                    U32.to_nat(U32.mul(i, 6))), e1),
          Equal.cong(Nat, Bool,
            y => Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                                   U32.to_nat(U32.mul(i, 6))), y),
            U32.to_nat(U32.add(G.off_prof(c, gg), G.prof_size())),
            Nat.add(U32.to_nat(G.off_prof(c, gg)),
                    U32.to_nat(G.prof_size())), e2)),
        hltn))
  GL.GL.lt_lt_trans(U32.add(G.off_prof(c, gg), U32.mul(i, 6)),
    U32.add(G.off_prof(c, gg), G.prof_size()), 1073741824, hltu,
    GL.GL.off_mtab_lt(c, gg, hlay))

# A profile cell is below the end of the profile table.
def KU.pcell_lt_prof_end(+c: U32, +gg: U32, +i: U32, +q: U32,
    +hoff31: {U32.is_lt(G.off_prof(c, gg), 2147483648) == True{} : Bool},
    +hmul31: {U32.is_lt(U32.mul(i, 6), 2147483648) == True{} : Bool},
    +hprev31: {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(i, 6)),
                        2147483648) == True{} : Bool},
    +hq31: {U32.is_lt(q, 2147483648) == True{} : Bool},
    +hsmall: {Nat.is_lt(Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q)),
                        U32.to_nat(G.prof_size())) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(P.pcell(c, gg, i, q)),
             Nat.add(U32.to_nat(G.off_prof(c, gg)),
                     U32.to_nat(G.prof_size()))) == True{} : Bool}:
  +e1 : {U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6)))
         == Nat.add(U32.to_nat(G.off_prof(c, gg)),
                    U32.to_nat(U32.mul(i, 6))) : Nat} =
    FU.FU.u32_add_nat(G.off_prof(c, gg), U32.mul(i, 6), hoff31, hmul31)
  +e2 : {U32.to_nat(P.pcell(c, gg, i, q))
         == Nat.add(U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6))),
                    U32.to_nat(q)) : Nat} =
    FU.FU.u32_add_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6)), q,
      hprev31, hq31)
  +e3 : {U32.to_nat(P.pcell(c, gg, i, q))
         == Nat.add(U32.to_nat(G.off_prof(c, gg)),
                    Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q)))
         : Nat} =
    Equal.trans(Nat, U32.to_nat(P.pcell(c, gg, i, q)),
      Nat.add(U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6))),
        U32.to_nat(q)),
      Nat.add(U32.to_nat(G.off_prof(c, gg)),
        Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q))),
      e2,
      Equal.trans(Nat,
        Nat.add(U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6))),
          U32.to_nat(q)),
        Nat.add(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                        U32.to_nat(U32.mul(i, 6))), U32.to_nat(q)),
        Nat.add(U32.to_nat(G.off_prof(c, gg)),
          Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q))),
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(q)),
          U32.to_nat(U32.add(G.off_prof(c, gg), U32.mul(i, 6))),
          Nat.add(U32.to_nat(G.off_prof(c, gg)), U32.to_nat(U32.mul(i, 6))),
          e1),
        NatProof.NatPrf.add_assoc(U32.to_nat(G.off_prof(c, gg)),
          U32.to_nat(U32.mul(i, 6)), U32.to_nat(q))))
  +hltn : {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                             Nat.add(U32.to_nat(U32.mul(i, 6)),
                                     U32.to_nat(q))),
                     Nat.add(U32.to_nat(G.off_prof(c, gg)),
                             U32.to_nat(G.prof_size()))) == True{} : Bool} =
    FT.FT.nat_lt_add_l(Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q)),
      U32.to_nat(G.prof_size()), U32.to_nat(G.off_prof(c, gg)), hsmall)
  CB.CB.lt_eq_l(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                  U32.to_nat(G.prof_size())),
    Nat.add(U32.to_nat(G.off_prof(c, gg)),
      Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q))),
    U32.to_nat(P.pcell(c, gg, i, q)),
    Equal.sym(Nat, U32.to_nat(P.pcell(c, gg, i, q)),
      Nat.add(U32.to_nat(G.off_prof(c, gg)),
        Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q))), e3),
    hltn)

# One profile cell is zero from the array depth once the profile table fits.
def KU.pcell_zf(+d: Nat, +c: U32, +gg: U32, +i: U32, +q: U32,
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool},
    +hoff31: {U32.is_lt(G.off_prof(c, gg), 2147483648) == True{} : Bool},
    +hmul31: {U32.is_lt(U32.mul(i, 6), 2147483648) == True{} : Bool},
    +hprev31: {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(i, 6)),
                        2147483648) == True{} : Bool},
    +hq31: {U32.is_lt(q, 2147483648) == True{} : Bool},
    +hsmall: {Nat.is_lt(Nat.add(U32.to_nat(U32.mul(i, 6)), U32.to_nat(q)),
                        U32.to_nat(G.prof_size())) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, P.pcell(c, gg, i, q)) == True{} : Bool}:
  +hp : {Nat.is_lt(U32.to_nat(P.pcell(c, gg, i, q)),
                   Nat.add(U32.to_nat(G.off_prof(c, gg)),
                           U32.to_nat(G.prof_size()))) == True{} : Bool} =
    KU.pcell_lt_prof_end(c, gg, i, q, hoff31, hmul31, hprev31, hq31, hsmall)
  FT.FT.u32_zero_from_of_to_nat_lt(d, P.pcell(c, gg, i, q),
    NatProof.Nat.is_lt_le_trans(U32.to_nat(P.pcell(c, gg, i, q)),
      Nat.add(U32.to_nat(G.off_prof(c, gg)),
              U32.to_nat(G.prof_size())), FT.FT.pow2(d), hp,
      NatProof.Nat.is_le_of_lt(
        Nat.add(U32.to_nat(G.off_prof(c, gg)),
                U32.to_nat(G.prof_size())), FT.FT.pow2(d), hfit)))

# The result cell is zero from the array depth as well.
def KU.kcell_zf(+d: Nat, +c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, K.kcell(c, gg)) == True{} : Bool}:
  +hk : {Nat.is_lt(U32.to_nat(K.kcell(c, gg)),
                   U32.to_nat(G.off_prof(c, gg))) == True{} : Bool} =
    KU.kcell_lt_prof(c, gg, hlay)
  +hle : {Nat.is_le(U32.to_nat(G.off_prof(c, gg)),
                    Nat.add(U32.to_nat(G.off_prof(c, gg)),
                            U32.to_nat(G.prof_size()))) == True{} : Bool} =
    FT.FT.nat_le_add_l(U32.to_nat(G.off_prof(c, gg)),
      U32.to_nat(G.prof_size()))
  +h1 : {Nat.is_lt(U32.to_nat(K.kcell(c, gg)),
                   Nat.add(U32.to_nat(G.off_prof(c, gg)),
                           U32.to_nat(G.prof_size()))) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(K.kcell(c, gg)),
      U32.to_nat(G.off_prof(c, gg)),
      Nat.add(U32.to_nat(G.off_prof(c, gg)), U32.to_nat(G.prof_size())),
      hk, hle)
  FT.FT.u32_zero_from_of_to_nat_lt(d, K.kcell(c, gg),
    NatProof.Nat.is_lt_le_trans(U32.to_nat(K.kcell(c, gg)),
      Nat.add(U32.to_nat(G.off_prof(c, gg)), U32.to_nat(G.prof_size())),
      FT.FT.pow2(d), h1,
      NatProof.Nat.is_le_of_lt(
        Nat.add(U32.to_nat(G.off_prof(c, gg)), U32.to_nat(G.prof_size())),
        FT.FT.pow2(d), hfit)))

# The six cells of one profile row keep a cell outside them as it was.
def KU.vget_row_keep(+d: Nat, +t: EV.EV.Tr, +c: U32, +gg: U32, +i: U32,
    +pr: KU.Pr, +x: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +z0: {Arr.Arr.u32_zero_from(d, P.pcell(c, gg, i, 0)) == True{} : Bool},
    +z1: {Arr.Arr.u32_zero_from(d, P.pcell(c, gg, i, 1)) == True{} : Bool},
    +z2: {Arr.Arr.u32_zero_from(d, P.pcell(c, gg, i, 2)) == True{} : Bool},
    +z3: {Arr.Arr.u32_zero_from(d, P.pcell(c, gg, i, 3)) == True{} : Bool},
    +z4: {Arr.Arr.u32_zero_from(d, P.pcell(c, gg, i, 4)) == True{} : Bool},
    +z5: {Arr.Arr.u32_zero_from(d, P.pcell(c, gg, i, 5)) == True{} : Bool},
    +zx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +n0: {U32.is_eq(P.pcell(c, gg, i, 0), x) == False{} : Bool},
    +n1: {U32.is_eq(P.pcell(c, gg, i, 1), x) == False{} : Bool},
    +n2: {U32.is_eq(P.pcell(c, gg, i, 2), x) == False{} : Bool},
    +n3: {U32.is_eq(P.pcell(c, gg, i, 3), x) == False{} : Bool},
    +n4: {U32.is_eq(P.pcell(c, gg, i, 4), x) == False{} : Bool},
    +n5: {U32.is_eq(P.pcell(c, gg, i, 5), x) == False{} : Bool}) ->
  {EV.EV.vget(KU.rowSet(t, c, gg, i, pr), x) == EV.EV.vget(t, x) : U32}:
  +w0 = KU.wq(0, pr, U32.to_nat(i))
  +w1 = KU.wq(1, pr, U32.to_nat(i))
  +w2 = KU.wq(2, pr, U32.to_nat(i))
  +w3 = KU.wq(3, pr, U32.to_nat(i))
  +w4 = KU.wq(4, pr, U32.to_nat(i))
  +w5 = KU.wq(5, pr, U32.to_nat(i))
  +s1 = EV.EV.vset(t, P.pcell(c, gg, i, 0), w0)
  +s2 = EV.EV.vset(s1, P.pcell(c, gg, i, 1), w1)
  +s3 = EV.EV.vset(s2, P.pcell(c, gg, i, 2), w2)
  +s4 = EV.EV.vset(s3, P.pcell(c, gg, i, 3), w3)
  +s5 = EV.EV.vset(s4, P.pcell(c, gg, i, 4), w4)
  +s6 = EV.EV.vset(s5, P.pcell(c, gg, i, 5), w5)
  +hd1 : EV.EV.TDepth(d, s1) =
    EV.EV.tdepth_vset(d, t, P.pcell(c, gg, i, 0), w0, hd)
  +hd2 : EV.EV.TDepth(d, s2) =
    EV.EV.tdepth_vset(d, s1, P.pcell(c, gg, i, 1), w1, hd1)
  +hd3 : EV.EV.TDepth(d, s3) =
    EV.EV.tdepth_vset(d, s2, P.pcell(c, gg, i, 2), w2, hd2)
  +hd4 : EV.EV.TDepth(d, s4) =
    EV.EV.tdepth_vset(d, s3, P.pcell(c, gg, i, 3), w3, hd3)
  +hd5 : EV.EV.TDepth(d, s5) =
    EV.EV.tdepth_vset(d, s4, P.pcell(c, gg, i, 4), w4, hd4)
  Equal.trans(U32, EV.EV.vget(s6, x), EV.EV.vget(s5, x), EV.EV.vget(t, x),
    EV.EV.vget_vset_diff(d, s5, P.pcell(c, gg, i, 5), x, w5, hd5, hlt,
      z5, zx, n5),
    Equal.trans(U32, EV.EV.vget(s5, x), EV.EV.vget(s4, x), EV.EV.vget(t, x),
      EV.EV.vget_vset_diff(d, s4, P.pcell(c, gg, i, 4), x, w4, hd4, hlt,
        z4, zx, n4),
      Equal.trans(U32, EV.EV.vget(s4, x), EV.EV.vget(s3, x),
        EV.EV.vget(t, x),
        EV.EV.vget_vset_diff(d, s3, P.pcell(c, gg, i, 3), x, w3, hd3, hlt,
          z3, zx, n3),
        Equal.trans(U32, EV.EV.vget(s3, x), EV.EV.vget(s2, x),
          EV.EV.vget(t, x),
          EV.EV.vget_vset_diff(d, s2, P.pcell(c, gg, i, 2), x, w2, hd2, hlt,
            z2, zx, n2),
          Equal.trans(U32, EV.EV.vget(s2, x), EV.EV.vget(s1, x),
            EV.EV.vget(t, x),
            EV.EV.vget_vset_diff(d, s1, P.pcell(c, gg, i, 1), x, w1, hd1, hlt,
              z1, zx, n1),
            EV.EV.vget_vset_diff(d, t, P.pcell(c, gg, i, 0), x, w0, hd, hlt,
              z0, zx, n0))))))

# A row keeps the depth of its input.
def KU.rowSet_depth(+d: Nat, +t: EV.EV.Tr, +c: U32, +gg: U32, +i: U32,
    +pr: KU.Pr, +hd: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, KU.rowSet(t, c, gg, i, pr)):
  +w0 = KU.wq(0, pr, U32.to_nat(i))
  +w1 = KU.wq(1, pr, U32.to_nat(i))
  +w2 = KU.wq(2, pr, U32.to_nat(i))
  +w3 = KU.wq(3, pr, U32.to_nat(i))
  +w4 = KU.wq(4, pr, U32.to_nat(i))
  +w5 = KU.wq(5, pr, U32.to_nat(i))
  +s1 = EV.EV.vset(t, P.pcell(c, gg, i, 0), w0)
  +s2 = EV.EV.vset(s1, P.pcell(c, gg, i, 1), w1)
  +s3 = EV.EV.vset(s2, P.pcell(c, gg, i, 2), w2)
  +s4 = EV.EV.vset(s3, P.pcell(c, gg, i, 3), w3)
  +s5 = EV.EV.vset(s4, P.pcell(c, gg, i, 4), w4)
  +s6 = EV.EV.vset(s5, P.pcell(c, gg, i, 5), w5)
  +hd1 : EV.EV.TDepth(d, s1) =
    EV.EV.tdepth_vset(d, t, P.pcell(c, gg, i, 0), w0, hd)
  +hd2 : EV.EV.TDepth(d, s2) =
    EV.EV.tdepth_vset(d, s1, P.pcell(c, gg, i, 1), w1, hd1)
  +hd3 : EV.EV.TDepth(d, s3) =
    EV.EV.tdepth_vset(d, s2, P.pcell(c, gg, i, 2), w2, hd2)
  +hd4 : EV.EV.TDepth(d, s4) =
    EV.EV.tdepth_vset(d, s3, P.pcell(c, gg, i, 3), w3, hd3)
  +hd5 : EV.EV.TDepth(d, s5) =
    EV.EV.tdepth_vset(d, s4, P.pcell(c, gg, i, 4), w4, hd4)
  EV.EV.tdepth_vset(d, s5, P.pcell(c, gg, i, 5), w5, hd5)

# Equality of Nats is symmetric.
def KU.nat_is_eq_comm(+a: Nat, +b: Nat) ->
  {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      KU.nat_is_eq_comm(ap, bp)

def KU.u32_is_eq_sym(+a: U32, +b: U32,
    +h: {U32.is_eq(a, b) == False{} : Bool}) ->
  {U32.is_eq(b, a) == False{} : Bool}:
  +e1 : {U32.is_eq(b, a) == Nat.is_eq(U32.to_nat(b), U32.to_nat(a)) : Bool} =
    FU.FU.u32_is_eq_nat(b, a)
  +e2 : {Nat.is_eq(U32.to_nat(b), U32.to_nat(a))
         == Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) : Bool} =
    KU.nat_is_eq_comm(U32.to_nat(b), U32.to_nat(a))
  +e3 : {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), U32.is_eq(a, b),
      False{}, Equal.sym(Bool, U32.is_eq(a, b),
        Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_eq_nat(a, b)), h)
  Equal.trans(Bool, U32.is_eq(b, a), Nat.is_eq(U32.to_nat(b), U32.to_nat(a)),
    False{}, e1, Equal.trans(Bool, Nat.is_eq(U32.to_nat(b), U32.to_nat(a)),
      Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), False{}, e2, e3))

# The same distinctness in the order `vget_vset_diff` wants.
def KU.pcell_neq_kcell(+c: U32, +gg: U32, +i: U32, +q: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hmul: {U32.is_lt(U32.mul(i, 6), 1073741824) == True{} : Bool},
    +hprev: {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(i, 6)),
                       1073741824) == True{} : Bool},
    +hq: {U32.is_lt(q, 1073741824) == True{} : Bool}) ->
  {U32.is_eq(P.pcell(c, gg, i, q), K.kcell(c, gg)) == False{} : Bool}:
  KU.u32_is_eq_sym(K.kcell(c, gg), P.pcell(c, gg, i, q),
    KU.kcell_neq_pcell(c, gg, i, q, hlay, hmul, hprev, hq))

# The result cell survives all five profile rows: read it back from the
# post-scan view `KU.va4`.
def KU.row0(+d: Nat, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(KU.rowSet(t, c, gg, 0, pr), K.kcell(c, gg))
   == EV.EV.vget(t, K.kcell(c, gg)) : U32}:
  +hoff31 : {U32.is_lt(G.off_prof(c, gg), 2147483648) == True{} : Bool} =
    GL.GL.lt31_of_lt30(G.off_prof(c, gg), GL.GL.off_prof_lt(c, gg, hlay))
  +hzx : {Arr.Arr.u32_zero_from(d, K.kcell(c, gg)) == True{} : Bool} =
    KU.kcell_zf(d, c, gg, hlay, hfit)
  +hp : {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(0, 6)), 1073741824)
         == True{} : Bool} =
    KU.prof_add_lt30(c, gg, 0, hlay, {==}, {==})
  +hp31 : {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(0, 6)), 2147483648)
            == True{} : Bool} =
    GL.GL.lt31_of_lt30(U32.add(G.off_prof(c, gg), U32.mul(0, 6)), hp)
  +z0 = KU.pcell_zf(d, c, gg, 0, 0, hfit, hoff31, {==}, hp31, {==}, {==})
  +z1 = KU.pcell_zf(d, c, gg, 0, 1, hfit, hoff31, {==}, hp31, {==}, {==})
  +z2 = KU.pcell_zf(d, c, gg, 0, 2, hfit, hoff31, {==}, hp31, {==}, {==})
  +z3 = KU.pcell_zf(d, c, gg, 0, 3, hfit, hoff31, {==}, hp31, {==}, {==})
  +z4 = KU.pcell_zf(d, c, gg, 0, 4, hfit, hoff31, {==}, hp31, {==}, {==})
  +z5 = KU.pcell_zf(d, c, gg, 0, 5, hfit, hoff31, {==}, hp31, {==}, {==})
  +n0 = KU.pcell_neq_kcell(c, gg, 0, 0, hlay, {==}, hp, {==})
  +n1 = KU.pcell_neq_kcell(c, gg, 0, 1, hlay, {==}, hp, {==})
  +n2 = KU.pcell_neq_kcell(c, gg, 0, 2, hlay, {==}, hp, {==})
  +n3 = KU.pcell_neq_kcell(c, gg, 0, 3, hlay, {==}, hp, {==})
  +n4 = KU.pcell_neq_kcell(c, gg, 0, 4, hlay, {==}, hp, {==})
  +n5 = KU.pcell_neq_kcell(c, gg, 0, 5, hlay, {==}, hp, {==})
  KU.vget_row_keep(d, t, c, gg, 0, pr, K.kcell(c, gg), hd, hlt,
    z0, z1, z2, z3, z4, z5, hzx, n0, n1, n2, n3, n4, n5)

def KU.row1(+d: Nat, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(KU.rowSet(t, c, gg, 1, pr), K.kcell(c, gg))
   == EV.EV.vget(t, K.kcell(c, gg)) : U32}:
  +hoff31 : {U32.is_lt(G.off_prof(c, gg), 2147483648) == True{} : Bool} =
    GL.GL.lt31_of_lt30(G.off_prof(c, gg), GL.GL.off_prof_lt(c, gg, hlay))
  +hzx : {Arr.Arr.u32_zero_from(d, K.kcell(c, gg)) == True{} : Bool} =
    KU.kcell_zf(d, c, gg, hlay, hfit)
  +hp : {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(1, 6)), 1073741824)
         == True{} : Bool} =
    KU.prof_add_lt30(c, gg, 1, hlay, {==}, {==})
  +hp31 : {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(1, 6)), 2147483648)
            == True{} : Bool} =
    GL.GL.lt31_of_lt30(U32.add(G.off_prof(c, gg), U32.mul(1, 6)), hp)
  +z0 = KU.pcell_zf(d, c, gg, 1, 0, hfit, hoff31, {==}, hp31, {==}, {==})
  +z1 = KU.pcell_zf(d, c, gg, 1, 1, hfit, hoff31, {==}, hp31, {==}, {==})
  +z2 = KU.pcell_zf(d, c, gg, 1, 2, hfit, hoff31, {==}, hp31, {==}, {==})
  +z3 = KU.pcell_zf(d, c, gg, 1, 3, hfit, hoff31, {==}, hp31, {==}, {==})
  +z4 = KU.pcell_zf(d, c, gg, 1, 4, hfit, hoff31, {==}, hp31, {==}, {==})
  +z5 = KU.pcell_zf(d, c, gg, 1, 5, hfit, hoff31, {==}, hp31, {==}, {==})
  +n0 = KU.pcell_neq_kcell(c, gg, 1, 0, hlay, {==}, hp, {==})
  +n1 = KU.pcell_neq_kcell(c, gg, 1, 1, hlay, {==}, hp, {==})
  +n2 = KU.pcell_neq_kcell(c, gg, 1, 2, hlay, {==}, hp, {==})
  +n3 = KU.pcell_neq_kcell(c, gg, 1, 3, hlay, {==}, hp, {==})
  +n4 = KU.pcell_neq_kcell(c, gg, 1, 4, hlay, {==}, hp, {==})
  +n5 = KU.pcell_neq_kcell(c, gg, 1, 5, hlay, {==}, hp, {==})
  KU.vget_row_keep(d, t, c, gg, 1, pr, K.kcell(c, gg), hd, hlt,
    z0, z1, z2, z3, z4, z5, hzx, n0, n1, n2, n3, n4, n5)

def KU.row2(+d: Nat, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(KU.rowSet(t, c, gg, 2, pr), K.kcell(c, gg))
   == EV.EV.vget(t, K.kcell(c, gg)) : U32}:
  +hoff31 : {U32.is_lt(G.off_prof(c, gg), 2147483648) == True{} : Bool} =
    GL.GL.lt31_of_lt30(G.off_prof(c, gg), GL.GL.off_prof_lt(c, gg, hlay))
  +hzx : {Arr.Arr.u32_zero_from(d, K.kcell(c, gg)) == True{} : Bool} =
    KU.kcell_zf(d, c, gg, hlay, hfit)
  +hp : {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(2, 6)), 1073741824)
         == True{} : Bool} =
    KU.prof_add_lt30(c, gg, 2, hlay, {==}, {==})
  +hp31 : {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(2, 6)), 2147483648)
            == True{} : Bool} =
    GL.GL.lt31_of_lt30(U32.add(G.off_prof(c, gg), U32.mul(2, 6)), hp)
  +z0 = KU.pcell_zf(d, c, gg, 2, 0, hfit, hoff31, {==}, hp31, {==}, {==})
  +z1 = KU.pcell_zf(d, c, gg, 2, 1, hfit, hoff31, {==}, hp31, {==}, {==})
  +z2 = KU.pcell_zf(d, c, gg, 2, 2, hfit, hoff31, {==}, hp31, {==}, {==})
  +z3 = KU.pcell_zf(d, c, gg, 2, 3, hfit, hoff31, {==}, hp31, {==}, {==})
  +z4 = KU.pcell_zf(d, c, gg, 2, 4, hfit, hoff31, {==}, hp31, {==}, {==})
  +z5 = KU.pcell_zf(d, c, gg, 2, 5, hfit, hoff31, {==}, hp31, {==}, {==})
  +n0 = KU.pcell_neq_kcell(c, gg, 2, 0, hlay, {==}, hp, {==})
  +n1 = KU.pcell_neq_kcell(c, gg, 2, 1, hlay, {==}, hp, {==})
  +n2 = KU.pcell_neq_kcell(c, gg, 2, 2, hlay, {==}, hp, {==})
  +n3 = KU.pcell_neq_kcell(c, gg, 2, 3, hlay, {==}, hp, {==})
  +n4 = KU.pcell_neq_kcell(c, gg, 2, 4, hlay, {==}, hp, {==})
  +n5 = KU.pcell_neq_kcell(c, gg, 2, 5, hlay, {==}, hp, {==})
  KU.vget_row_keep(d, t, c, gg, 2, pr, K.kcell(c, gg), hd, hlt,
    z0, z1, z2, z3, z4, z5, hzx, n0, n1, n2, n3, n4, n5)

def KU.row3(+d: Nat, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(KU.rowSet(t, c, gg, 3, pr), K.kcell(c, gg))
   == EV.EV.vget(t, K.kcell(c, gg)) : U32}:
  +hoff31 : {U32.is_lt(G.off_prof(c, gg), 2147483648) == True{} : Bool} =
    GL.GL.lt31_of_lt30(G.off_prof(c, gg), GL.GL.off_prof_lt(c, gg, hlay))
  +hzx : {Arr.Arr.u32_zero_from(d, K.kcell(c, gg)) == True{} : Bool} =
    KU.kcell_zf(d, c, gg, hlay, hfit)
  +hp : {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(3, 6)), 1073741824)
         == True{} : Bool} =
    KU.prof_add_lt30(c, gg, 3, hlay, {==}, {==})
  +hp31 : {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(3, 6)), 2147483648)
            == True{} : Bool} =
    GL.GL.lt31_of_lt30(U32.add(G.off_prof(c, gg), U32.mul(3, 6)), hp)
  +z0 = KU.pcell_zf(d, c, gg, 3, 0, hfit, hoff31, {==}, hp31, {==}, {==})
  +z1 = KU.pcell_zf(d, c, gg, 3, 1, hfit, hoff31, {==}, hp31, {==}, {==})
  +z2 = KU.pcell_zf(d, c, gg, 3, 2, hfit, hoff31, {==}, hp31, {==}, {==})
  +z3 = KU.pcell_zf(d, c, gg, 3, 3, hfit, hoff31, {==}, hp31, {==}, {==})
  +z4 = KU.pcell_zf(d, c, gg, 3, 4, hfit, hoff31, {==}, hp31, {==}, {==})
  +z5 = KU.pcell_zf(d, c, gg, 3, 5, hfit, hoff31, {==}, hp31, {==}, {==})
  +n0 = KU.pcell_neq_kcell(c, gg, 3, 0, hlay, {==}, hp, {==})
  +n1 = KU.pcell_neq_kcell(c, gg, 3, 1, hlay, {==}, hp, {==})
  +n2 = KU.pcell_neq_kcell(c, gg, 3, 2, hlay, {==}, hp, {==})
  +n3 = KU.pcell_neq_kcell(c, gg, 3, 3, hlay, {==}, hp, {==})
  +n4 = KU.pcell_neq_kcell(c, gg, 3, 4, hlay, {==}, hp, {==})
  +n5 = KU.pcell_neq_kcell(c, gg, 3, 5, hlay, {==}, hp, {==})
  KU.vget_row_keep(d, t, c, gg, 3, pr, K.kcell(c, gg), hd, hlt,
    z0, z1, z2, z3, z4, z5, hzx, n0, n1, n2, n3, n4, n5)

def KU.row4(+d: Nat, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(KU.rowSet(t, c, gg, 4, pr), K.kcell(c, gg))
   == EV.EV.vget(t, K.kcell(c, gg)) : U32}:
  +hoff31 : {U32.is_lt(G.off_prof(c, gg), 2147483648) == True{} : Bool} =
    GL.GL.lt31_of_lt30(G.off_prof(c, gg), GL.GL.off_prof_lt(c, gg, hlay))
  +hzx : {Arr.Arr.u32_zero_from(d, K.kcell(c, gg)) == True{} : Bool} =
    KU.kcell_zf(d, c, gg, hlay, hfit)
  +hp : {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(4, 6)), 1073741824)
         == True{} : Bool} =
    KU.prof_add_lt30(c, gg, 4, hlay, {==}, {==})
  +hp31 : {U32.is_lt(U32.add(G.off_prof(c, gg), U32.mul(4, 6)), 2147483648)
            == True{} : Bool} =
    GL.GL.lt31_of_lt30(U32.add(G.off_prof(c, gg), U32.mul(4, 6)), hp)
  +z0 = KU.pcell_zf(d, c, gg, 4, 0, hfit, hoff31, {==}, hp31, {==}, {==})
  +z1 = KU.pcell_zf(d, c, gg, 4, 1, hfit, hoff31, {==}, hp31, {==}, {==})
  +z2 = KU.pcell_zf(d, c, gg, 4, 2, hfit, hoff31, {==}, hp31, {==}, {==})
  +z3 = KU.pcell_zf(d, c, gg, 4, 3, hfit, hoff31, {==}, hp31, {==}, {==})
  +z4 = KU.pcell_zf(d, c, gg, 4, 4, hfit, hoff31, {==}, hp31, {==}, {==})
  +z5 = KU.pcell_zf(d, c, gg, 4, 5, hfit, hoff31, {==}, hp31, {==}, {==})
  +n0 = KU.pcell_neq_kcell(c, gg, 4, 0, hlay, {==}, hp, {==})
  +n1 = KU.pcell_neq_kcell(c, gg, 4, 1, hlay, {==}, hp, {==})
  +n2 = KU.pcell_neq_kcell(c, gg, 4, 2, hlay, {==}, hp, {==})
  +n3 = KU.pcell_neq_kcell(c, gg, 4, 3, hlay, {==}, hp, {==})
  +n4 = KU.pcell_neq_kcell(c, gg, 4, 4, hlay, {==}, hp, {==})
  +n5 = KU.pcell_neq_kcell(c, gg, 4, 5, hlay, {==}, hp, {==})
  KU.vget_row_keep(d, t, c, gg, 4, pr, K.kcell(c, gg), hd, hlt,
    z0, z1, z2, z3, z4, z5, hzx, n0, n1, n2, n3, n4, n5)

# One row at a time, with the two views of the step named by the `va` ladder
# instead of a nesting of `rowSet`s: each of these states a single unfolding.
def KU.res0(+d: Nat, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +kn: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(KU.va0(t, pr, c, gg, kn), K.kcell(c, gg))
   == EV.EV.vget(EV.EV.vset(t, K.kcell(c, gg), KU.resPr(pr, kn)),
        K.kcell(c, gg)) : U32}:
  +s0 = EV.EV.vset(t, K.kcell(c, gg), KU.resPr(pr, kn))
  +hd0 : EV.EV.TDepth(d, s0) =
    EV.EV.tdepth_vset(d, t, K.kcell(c, gg), KU.resPr(pr, kn), hd)
  KU.row0(d, s0, pr, c, gg, hd0, hlt, hlay, hfit)

def KU.res1(+d: Nat, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +kn: U32,
    +hd0: EV.EV.TDepth(d, KU.va0(t, pr, c, gg, kn)),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(KU.va1(t, pr, c, gg, kn), K.kcell(c, gg))
   == EV.EV.vget(KU.va0(t, pr, c, gg, kn), K.kcell(c, gg)) : U32}:
  KU.row1(d, KU.va0(t, pr, c, gg, kn), pr, c, gg, hd0, hlt, hlay, hfit)

def KU.res2(+d: Nat, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +kn: U32,
    +hd1: EV.EV.TDepth(d, KU.va1(t, pr, c, gg, kn)),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(KU.va2(t, pr, c, gg, kn), K.kcell(c, gg))
   == EV.EV.vget(KU.va1(t, pr, c, gg, kn), K.kcell(c, gg)) : U32}:
  KU.row2(d, KU.va1(t, pr, c, gg, kn), pr, c, gg, hd1, hlt, hlay, hfit)

def KU.res3(+d: Nat, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +kn: U32,
    +hd2: EV.EV.TDepth(d, KU.va2(t, pr, c, gg, kn)),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(KU.va3(t, pr, c, gg, kn), K.kcell(c, gg))
   == EV.EV.vget(KU.va2(t, pr, c, gg, kn), K.kcell(c, gg)) : U32}:
  KU.row3(d, KU.va2(t, pr, c, gg, kn), pr, c, gg, hd2, hlt, hlay, hfit)

def KU.res4(+d: Nat, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +kn: U32,
    +hd3: EV.EV.TDepth(d, KU.va3(t, pr, c, gg, kn)),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(KU.va4(t, pr, c, gg, kn), K.kcell(c, gg))
   == EV.EV.vget(KU.va3(t, pr, c, gg, kn), K.kcell(c, gg)) : U32}:
  KU.row4(d, KU.va3(t, pr, c, gg, kn), pr, c, gg, hd3, hlt, hlay, hfit)

# The result cell survives all five profile rows: read it back from the
# post-scan view `KU.va4`, one `va` step at a time.
def KU.res_read(+d: Nat, +t: EV.EV.Tr, +pr: KU.Pr, +c: U32, +gg: U32,
    +kn: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool}) ->
  {EV.EV.vget(KU.va4(t, pr, c, gg, kn), K.kcell(c, gg))
   == KU.resPr(pr, kn) : U32}:
  +s0 = EV.EV.vset(t, K.kcell(c, gg), KU.resPr(pr, kn))
  +hd0 : EV.EV.TDepth(d, s0) =
    EV.EV.tdepth_vset(d, t, K.kcell(c, gg), KU.resPr(pr, kn), hd)
  +e0a : {EV.EV.vget(KU.va0(t, pr, c, gg, kn), K.kcell(c, gg))
          == EV.EV.vget(s0, K.kcell(c, gg)) : U32} =
    KU.res0(d, t, pr, c, gg, kn, hd, hlt, hlay, hfit)
  +e0b : {EV.EV.vget(s0, K.kcell(c, gg)) == KU.resPr(pr, kn) : U32} =
    EV.EV.vget_vset_same(d, t, K.kcell(c, gg), KU.resPr(pr, kn), hd)
  +e0 : {EV.EV.vget(KU.va0(t, pr, c, gg, kn), K.kcell(c, gg))
         == KU.resPr(pr, kn) : U32} =
    Equal.trans(U32, EV.EV.vget(KU.va0(t, pr, c, gg, kn), K.kcell(c, gg)),
      EV.EV.vget(s0, K.kcell(c, gg)), KU.resPr(pr, kn), e0a, e0b)
  +d0 : EV.EV.TDepth(d, KU.va0(t, pr, c, gg, kn)) =
    KU.rowSet_depth(d, s0, c, gg, 0, pr, hd0)
  +e1 : {EV.EV.vget(KU.va1(t, pr, c, gg, kn), K.kcell(c, gg))
         == KU.resPr(pr, kn) : U32} =
    Equal.trans(U32, EV.EV.vget(KU.va1(t, pr, c, gg, kn), K.kcell(c, gg)),
      EV.EV.vget(KU.va0(t, pr, c, gg, kn), K.kcell(c, gg)), KU.resPr(pr, kn),
      KU.res1(d, t, pr, c, gg, kn, d0, hlt, hlay, hfit), e0)
  +d1 : EV.EV.TDepth(d, KU.va1(t, pr, c, gg, kn)) =
    KU.rowSet_depth(d, KU.va0(t, pr, c, gg, kn), c, gg, 1, pr, d0)
  +e2 : {EV.EV.vget(KU.va2(t, pr, c, gg, kn), K.kcell(c, gg))
         == KU.resPr(pr, kn) : U32} =
    Equal.trans(U32, EV.EV.vget(KU.va2(t, pr, c, gg, kn), K.kcell(c, gg)),
      EV.EV.vget(KU.va1(t, pr, c, gg, kn), K.kcell(c, gg)), KU.resPr(pr, kn),
      KU.res2(d, t, pr, c, gg, kn, d1, hlt, hlay, hfit), e1)
  +d2 : EV.EV.TDepth(d, KU.va2(t, pr, c, gg, kn)) =
    KU.rowSet_depth(d, KU.va1(t, pr, c, gg, kn), c, gg, 2, pr, d1)
  +e3 : {EV.EV.vget(KU.va3(t, pr, c, gg, kn), K.kcell(c, gg))
         == KU.resPr(pr, kn) : U32} =
    Equal.trans(U32, EV.EV.vget(KU.va3(t, pr, c, gg, kn), K.kcell(c, gg)),
      EV.EV.vget(KU.va2(t, pr, c, gg, kn), K.kcell(c, gg)), KU.resPr(pr, kn),
      KU.res3(d, t, pr, c, gg, kn, d2, hlt, hlay, hfit), e2)
  +d3 : EV.EV.TDepth(d, KU.va3(t, pr, c, gg, kn)) =
    KU.rowSet_depth(d, KU.va2(t, pr, c, gg, kn), c, gg, 3, pr, d2)
  Equal.trans(U32, EV.EV.vget(KU.va4(t, pr, c, gg, kn), K.kcell(c, gg)),
    EV.EV.vget(KU.va3(t, pr, c, gg, kn), K.kcell(c, gg)), KU.resPr(pr, kn),
    KU.res4(d, t, pr, c, gg, kn, d3, hlt, hlay, hfit), e3)

# ---------------------------------------------------------------------------
# Section 21: the entry point of the loop and the final soundness statement
# ---------------------------------------------------------------------------
#
# `k_upper` starts `kup` at phase 0 with zeroed registers, the intersection
# cell at all ones, and the read pair `Array.get(a, o)`. One table segment at
# `o` gives the nine table facts of the head entry and the table check of the
# tail, so `KU.kup_go` applies at `K0` with `need(K0, R0) = 15 + 9 * elent(R0)`
# against the fuel `12 * k + 64`.

# Nine per candidate is nine times the number of remaining candidates.
def KU.need9_mul(+e: Nat) -> {KU.need9(e) == Nat.mul(e, 9n) : Nat}:
  match e:
    case 0n:
      {==}
    case 1n+p:
      +ih : {KU.need9(p) == Nat.mul(p, 9n) : Nat} = KU.need9_mul(p)
      Equal.cong(Nat, Nat, z => Nat.add(9n, z), KU.need9(p),
        Nat.mul(p, 9n), ih)

# The fuel of the entry state: `15 + 9e` steps fit in `12 * (1 + e) + 64`.
def KU.need_entry_le(+e: Nat) ->
  {Nat.is_le(Nat.add(15n, KU.need9(e)),
             Nat.add(Nat.mul(1n+e, 12n), 64n)) == True{} : Bool}:
  match e:
    case 0n:
      {==}
    case 1n+p:
      +ih : {Nat.is_le(Nat.add(15n, KU.need9(p)),
                       Nat.add(Nat.mul(1n+p, 12n), 64n)) == True{} : Bool} =
        KU.need_entry_le(p)
      +s1 : {Nat.is_le(Nat.add(9n, Nat.add(15n, KU.need9(p))),
                       Nat.add(9n, Nat.add(Nat.mul(1n+p, 12n), 64n)))
             == True{} : Bool} =
        NatProof.Nat.is_le_add_l(Nat.add(15n, KU.need9(p)),
          Nat.add(Nat.mul(1n+p, 12n), 64n), 9n, ih)
      +s2 : {Nat.is_le(Nat.add(9n, Nat.add(Nat.mul(1n+p, 12n), 64n)),
                       Nat.add(3n, Nat.add(9n,
                         Nat.add(Nat.mul(1n+p, 12n), 64n)))) == True{}
             : Bool} =
        NatProof.Nat.is_le_add_self_l(3n,
          Nat.add(9n, Nat.add(Nat.mul(1n+p, 12n), 64n)))
      NatProof.Nat.is_le_trans(Nat.add(9n, Nat.add(15n, KU.need9(p))),
        Nat.add(9n, Nat.add(Nat.mul(1n+p, 12n), 64n)),
        Nat.add(3n, Nat.add(9n, Nat.add(Nat.mul(1n+p, 12n), 64n))), s1, s2)

# The fuel expression of `k_upper` with `to_nat k` written as `1 + e`.
def KU.kup_fuel_eq(+k: U32, +e: Nat,
    +h: {U32.to_nat(k) == Nat.add(1n, e) : Nat}) ->
  {Nat.add(Nat.mul(U32.to_nat(k), 12n), 64n)
   == Nat.add(Nat.mul(1n+e, 12n), 64n) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, 12n), 64n),
    U32.to_nat(k), Nat.add(1n, e), h)

# The profile table ends below the array size.
def KU.prof_end_le_total(+c: U32, +gg: U32,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                     U32.to_nat(G.prof_size())),
             U32.to_nat(G.total_size(c, gg))) == True{} : Bool}:
  +h1 : {Nat.is_le(U32.to_nat(G.off_mtab(c, gg)),
                   U32.to_nat(G.off_greedy(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_mtab(c, gg), G.mtab_size(), G.off_greedy(c, gg),
      GL.GL.off_mtab_nat(c, gg, hlay))
  +h2 : {Nat.is_le(U32.to_nat(G.off_greedy(c, gg)),
                   U32.to_nat(G.off_wit(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_greedy(c, gg), G.greedy_size(c), G.off_wit(c, gg),
      GL.GL.off_greedy_nat(c, gg, hlay))
  +h3 : {Nat.is_le(U32.to_nat(G.off_wit(c, gg)),
                   U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
    GL.GL.le_next(G.off_wit(c, gg), G.wit_size(c), G.total_size(c, gg),
      GL.GL.off_wit_nat(c, gg, hlay))
  +h4 : {Nat.is_le(U32.to_nat(G.off_mtab(c, gg)),
                   U32.to_nat(G.off_wit(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_mtab(c, gg)),
      U32.to_nat(G.off_greedy(c, gg)), U32.to_nat(G.off_wit(c, gg)), h1, h2)
  +h5 : {Nat.is_le(U32.to_nat(G.off_mtab(c, gg)),
                   U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(U32.to_nat(G.off_mtab(c, gg)),
      U32.to_nat(G.off_wit(c, gg)), U32.to_nat(G.total_size(c, gg)), h4, h3)
  NatProof.Nat.is_le_eq_l(U32.to_nat(G.total_size(c, gg)),
    U32.to_nat(G.off_mtab(c, gg)),
    Nat.add(U32.to_nat(G.off_prof(c, gg)), U32.to_nat(G.prof_size())),
    GL.GL.off_prof_nat(c, gg, hlay), h5)

# The profile table fits the array depth.
def KU.prof_fit(+c: U32, +gg: U32, +d: Nat,
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d))
            == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                     U32.to_nat(G.prof_size())),
             FT.FT.pow2(d)) == True{} : Bool}:
  +hend : {Nat.is_le(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                             U32.to_nat(G.prof_size())),
                     U32.to_nat(G.total_size(c, gg))) == True{} : Bool} =
    KU.prof_end_le_total(c, gg, hlay)
  +hnat : {Nat.is_lt(U32.to_nat(G.total_size(c, gg)),
                     U32.to_nat(Arr.Arr.pow2_u32(d))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(G.total_size(c, gg)),
        U32.to_nat(Arr.Arr.pow2_u32(d))),
      U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d)), True{},
      Equal.sym(Bool, U32.is_lt(G.total_size(c, gg),
          Arr.Arr.pow2_u32(d)),
        Nat.is_lt(U32.to_nat(G.total_size(c, gg)),
          U32.to_nat(Arr.Arr.pow2_u32(d))),
        FU.FU.u32_is_lt_nat(G.total_size(c, gg), Arr.Arr.pow2_u32(d))),
      hfit)
  +htot : {Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d))
           == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(G.total_size(c, gg)), FT.FT.pow2(d)),
      Nat.is_lt(U32.to_nat(G.total_size(c, gg)),
        U32.to_nat(Arr.Arr.pow2_u32(d))), True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(U32.to_nat(G.total_size(c, gg)), z),
        FT.FT.pow2(d), U32.to_nat(Arr.Arr.pow2_u32(d)),
        Equal.sym(Nat, U32.to_nat(Arr.Arr.pow2_u32(d)), FT.FT.pow2(d),
          KU.to_nat_pow2_u32(d, hlt))),
      hnat)
  NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(G.off_prof(c, gg)),
      U32.to_nat(G.prof_size())), U32.to_nat(G.total_size(c, gg)),
    FT.FT.pow2(d), hend, htot)

# `a + 0` is `a`: the code starts the scan at index `o + 0`, the table at `o`.
def KU.u32_add_zero(+a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z},
        Word.adc(32n, w, Word.zero(32n), False{}, False{}), w,
        FA.FA.add_zero_r(32n, w))

# The entry state of the loop.
def KU.entry_st() -> KU.St:
  St{0, 0, 0, 0, K.maxu(), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}

# The fuel `k_upper` hands to the loop.
def KU.fuel_of(+k: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(k), 12n), 64n)

# `K.k_upper` reaches the post-scan view of the whole candidate list from one
# table segment at `o`. The initial read pair is `Array.get(a, o)`, so its
# facts come from `TW.read_use`, and the segment is stated on the read view.
def KU.kup_entry(+w: +List<Nat>, +S: +List<+List<Nat>>, +k: U32,
    a: Array<U32>, +o: U32, +c: U32, +gg: U32, +id0: U32, +w0: +List<Nat>,
    +R0: +List<KU.Entry>, +t: EV.EV.Tr,
    +evt: {EV.EV.view(a) == t : EV.EV.Tr},
    +ho: {U32.is_lt(o, 1073741824) == True{} : Bool},
    +hkn: {U32.is_lt(k, 1073741824) == True{} : Bool},
    +hok: {U32.is_lt(U32.add(o, k), 1073741824) == True{} : Bool},
    +hTbl: KU.TblSeg(t, o, c, gg, Con{Ent{id0, w0}, R0}),
    +hS: {KU.ewords(Con{Ent{id0, w0}, R0}) == S : +List<+List<Nat>>},
    +hK: {U32.to_nat(k) == KU.lenw(S) : Nat},
    +hkpos: {Nat.is_lt(0n, U32.to_nat(k)) == True{} : Bool}) ->
  {EV.EV.view(K.k_upper(a, o, k, c, gg))
   == KU.va4(t, KU.PrOf(S), c, gg, k) : EV.EV.Tr}:
  TW.TW.read_use(
    q => {EV.EV.view(KU.kupS(KU.fuel_of(k), 0, 0, o, k, c, gg,
            KU.entry_st(), q))
          == KU.va4(t, KU.PrOf(S), c, gg, k) : EV.EV.Tr},
    a, o, t, evt,
    a3 => +vv => e0 => e1 => e2 =>
      # The head entry's table facts and the tail's table check.
      +htk : KU.TblOk(t, o, c, gg, Con{Ent{id0, w0}, R0}) =
        KU.tblseg_tblok(t, Con{Ent{id0, w0}, R0}, o, c, gg, hTbl)
      +ez : {U32.add(o, 0) == o : U32} = KU.u32_add_zero(o)
      +einc : {U32.inc(o) == U32.inc(U32.add(o, 0)) : U32} =
        Equal.cong(U32, U32, z => U32.inc(z), o, U32.add(o, 0),
          Equal.sym(U32, U32.add(o, 0), o, ez))
      +eT : KU.TblOk(t, U32.inc(U32.add(o, 0)), c, gg, R0) =
        %einc : KU.TblOk(t, _, c, gg, R0)
        KU.tbl_tail(t, o, c, gg, id0, w0, R0, htk)
      +f1 : {EV.EV.vget(t, U32.add(o, 0)) == id0 : U32} =
        Equal.trans(U32, EV.EV.vget(t, U32.add(o, 0)), EV.EV.vget(t, o), id0,
          Equal.cong(U32, U32, z => EV.EV.vget(t, z), U32.add(o, 0), o, ez),
          KU.hf_f1(t, o, c, gg, id0, w0, R0, htk))
      +f2 : {EV.EV.vget(t, U32.add(G.off_cmask(c, gg), id0))
             == KU.mask_of(w0) : U32} =
        KU.hf_f2(t, o, c, gg, id0, w0, R0, htk)
      +f3 : {EV.EV.vget(t, U32.add(G.off_cdup(c, gg), id0))
             == KU.dup_of(w0) : U32} =
        KU.hf_f3(t, o, c, gg, id0, w0, R0, htk)
      +f4 : {EV.EV.vget(t, U32.add(G.off_cat(c, gg), U32.mul(5, id0)))
             == KU.nbit(KU.nth(0n, w0)) : U32} =
        KU.hf_f4(t, o, c, gg, id0, w0, R0, htk)
      +f5 : {EV.EV.vget(t,
              U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id0)), 1))
             == KU.nbit(KU.nth(1n, w0)) : U32} =
        KU.hf_f5(t, o, c, gg, id0, w0, R0, htk)
      +f6 : {EV.EV.vget(t,
              U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id0)), 2))
             == KU.nbit(KU.nth(2n, w0)) : U32} =
        KU.hf_f6(t, o, c, gg, id0, w0, R0, htk)
      +f7 : {EV.EV.vget(t,
              U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id0)), 3))
             == KU.nbit(KU.nth(3n, w0)) : U32} =
        KU.hf_f7(t, o, c, gg, id0, w0, R0, htk)
      +f8 : {EV.EV.vget(t,
              U32.add(U32.add(G.off_cat(c, gg), U32.mul(5, id0)), 4))
             == KU.nbit(KU.nth(4n, w0)) : U32} =
        KU.hf_f8(t, o, c, gg, id0, w0, R0, htk)
      # The remaining count is one less than the set size.
      +hSew : {KU.lenw(S) == KU.lenw(KU.ewords(Con{Ent{id0, w0}, R0}))
               : Nat} =
        Equal.cong(+List<+List<Nat>>, Nat, z => KU.lenw(z), S,
          KU.ewords(Con{Ent{id0, w0}, R0}),
          Equal.sym(+List<+List<Nat>>, KU.ewords(Con{Ent{id0, w0}, R0}), S,
            hS))
      +h1e : {U32.to_nat(k) == Nat.add(1n, KU.elent(R0)) : Nat} =
        Equal.trans(Nat, U32.to_nat(k), KU.lenw(S),
          Nat.add(1n, KU.elent(R0)), hK,
          Equal.trans(Nat, KU.lenw(S),
            KU.lenw(KU.ewords(Con{Ent{id0, w0}, R0})),
            Nat.add(1n, KU.elent(R0)), hSew,
            Equal.trans(Nat, KU.lenw(KU.ewords(Con{Ent{id0, w0}, R0})),
              KU.elent(Con{Ent{id0, w0}, R0}), Nat.add(1n, KU.elent(R0)),
              KU.lenw_ewords(Con{Ent{id0, w0}, R0}), {==})))
      +hneed : {Nat.is_le(KU.need(K0{}, R0), KU.fuel_of(k)) == True{}
                : Bool} =
        NatProof.Nat.is_le_eq_r(KU.need(K0{}, R0),
          Nat.add(Nat.mul(1n+KU.elent(R0), 12n), 64n), KU.fuel_of(k),
          Equal.sym(Nat, KU.fuel_of(k),
            Nat.add(Nat.mul(1n+KU.elent(R0), 12n), 64n),
            KU.kup_fuel_eq(k, KU.elent(R0), h1e)),
          KU.need_entry_le(KU.elent(R0)))
      +eJK : {U32.is_lt(0, k) == True{} : Bool} =
        Equal.trans(Bool, U32.is_lt(0, k),
          Nat.is_lt(U32.to_nat(0), U32.to_nat(k)), True{},
          FU.FU.u32_is_lt_nat(0, k), hkpos)
      KU.kup_go(KU.fuel_of(k), K0{}, 0, o, k, c, gg, S, Nil{}, w0, id0, 0, vv,
        0, 0, R0, t, U32.is_lt(U32.inc(0), k), {==}, ho, hkn, hok,
        KU.entry_st(), (a3, vv),
        hS, {==}, hK, eJK, {==}, {==}, {==}, {==},
        {==}, e1, {==}, f1, f2, f3, f4, f5, f6, f7, f8, eT, hneed))

# The result cell of `k_upper` holds the reference profile's value: the loop's
# view equation, read back at the result cell.
def KU.kup_cell(+w: +List<Nat>, +S: +List<+List<Nat>>, +k: U32,
    a: Array<U32>, +o: U32, +c: U32, +gg: U32, +d: Nat, +t: EV.EV.Tr,
    +id0: U32, +w0: +List<Nat>, +R0: +List<KU.Entry>,
    +evt: {EV.EV.view(a) == t : EV.EV.Tr},
    +ho: {U32.is_lt(o, 1073741824) == True{} : Bool},
    +hkn: {U32.is_lt(k, 1073741824) == True{} : Bool},
    +hok: {U32.is_lt(U32.add(o, k), 1073741824) == True{} : Bool},
    +hTbl: KU.TblSeg(t, o, c, gg, Con{Ent{id0, w0}, R0}),
    +hS: {KU.ewords(Con{Ent{id0, w0}, R0}) == S : +List<+List<Nat>>},
    +hK: {U32.to_nat(k) == KU.lenw(S) : Nat},
    +hkpos: {Nat.is_lt(0n, U32.to_nat(k)) == True{} : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d))
            == True{} : Bool}) ->
  {EV.EV.vget(EV.EV.view(K.k_upper(a, o, k, c, gg)), K.kcell(c, gg))
   == KU.resPr(KU.PrOf(S), k) : U32}:
  +evw : {EV.EV.view(K.k_upper(a, o, k, c, gg))
          == KU.va4(t, KU.PrOf(S), c, gg, k) : EV.EV.Tr} =
    KU.kup_entry(w, S, k, a, o, c, gg, id0, w0, R0, t, evt, ho, hkn, hok,
      hTbl, hS, hK, hkpos)
  +hfitn : {Nat.is_lt(Nat.add(U32.to_nat(G.off_prof(c, gg)),
                              U32.to_nat(G.prof_size())),
                      FT.FT.pow2(d)) == True{} : Bool} =
    KU.prof_fit(c, gg, d, hlay, hlt, hfit)
  +eres : {EV.EV.vget(KU.va4(t, KU.PrOf(S), c, gg, k), K.kcell(c, gg))
           == KU.resPr(KU.PrOf(S), k) : U32} =
    KU.res_read(d, t, KU.PrOf(S), c, gg, k, hd, hlt, hlay, hfitn)
  Equal.trans(U32,
    EV.EV.vget(EV.EV.view(K.k_upper(a, o, k, c, gg)), K.kcell(c, gg)),
    EV.EV.vget(KU.va4(t, KU.PrOf(S), c, gg, k), K.kcell(c, gg)),
    KU.resPr(KU.PrOf(S), k),
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, K.kcell(c, gg)),
      EV.EV.view(K.k_upper(a, o, k, c, gg)),
      KU.va4(t, KU.PrOf(S), c, gg, k), evw),
    eres)

# The branching-factor upper bound is sound: the number of feedback classes any
# guess separates the candidate set into is at most the value `k_upper` stores.
def KU.k_upper_sound(+w: +List<Nat>, +S: +List<+List<Nat>>, +k: U32,
    a: Array<U32>, +o: U32, +c: U32, +gg: U32, +d: Nat, +t: EV.EV.Tr,
    +id0: U32, +w0: +List<Nat>, +R0: +List<KU.Entry>,
    +evt: {EV.EV.view(a) == t : EV.EV.Tr},
    +hw: {KU.word5_ok(w) == True{} : Bool},
    +hSa: {KU.all_lt32(S) == True{} : Bool},
    +hSl: {KU.all_len5(S) == True{} : Bool},
    +hk: {Nat.is_le(List.length(&2, +List<Nat>, S), U32.to_nat(k)) == True{}
         : Bool},
    +hK: {U32.to_nat(k) == KU.lenw(S) : Nat},
    +hkpos: {Nat.is_lt(0n, U32.to_nat(k)) == True{} : Bool},
    +hlay: {G.layout_ok(c, gg) == True{} : Bool},
    +ho: {U32.is_lt(o, 1073741824) == True{} : Bool},
    +hkn: {U32.is_lt(k, 1073741824) == True{} : Bool},
    +hok: {U32.is_lt(U32.add(o, k), 1073741824) == True{} : Bool},
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hfit: {U32.is_lt(G.total_size(c, gg), Arr.Arr.pow2_u32(d))
            == True{} : Bool},
    +hTbl: KU.TblSeg(t, o, c, gg, Con{Ent{id0, w0}, R0}),
    +hS: {KU.ewords(Con{Ent{id0, w0}, R0}) == S : +List<+List<Nat>>}) ->
  {Nat.is_le(KU.classes(w, S),
     U32.to_nat(EV.EV.vget(EV.EV.view(K.k_upper(a, o, k, c, gg)),
       K.kcell(c, gg)))) == True{} : Bool}:
  +hcell : {EV.EV.vget(EV.EV.view(K.k_upper(a, o, k, c, gg)),
                       K.kcell(c, gg))
            == KU.resPr(KU.PrOf(S), k) : U32} =
    KU.kup_cell(w, S, k, a, o, c, gg, d, t, id0, w0, R0, evt, ho, hkn, hok,
      hTbl, hS, hK, hkpos, hlay, hd, hlt, hfit)
  +hcs : {KU.resPr(KU.PrOf(S), k)
          == EV.EV.vget(EV.EV.view(K.k_upper(a, o, k, c, gg)),
               K.kcell(c, gg)) : U32} =
    Equal.sym(U32, EV.EV.vget(EV.EV.view(K.k_upper(a, o, k, c, gg)),
      K.kcell(c, gg)), KU.resPr(KU.PrOf(S), k), hcell)
  %hcs : {Nat.is_le(KU.classes(w, S), U32.to_nat(_)) == True{} : Bool}
  KU.classes_le_of_res(w, S, k, KU.resPr(KU.PrOf(S), k), hw, hSa, hSl, hk,
    {==})
