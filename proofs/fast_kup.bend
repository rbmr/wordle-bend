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
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./feedback.bend as FbProof
import ./groupsdistinct.bend as GD
import ./cover_list.bend as CoverList
import ./classbound_nat.bend as CB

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
    case _ Nil{}:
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
