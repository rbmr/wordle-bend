# The bridge from the count machine's distinct-code list to the number of
# distinct feedbacks.
#
# The machine proves (`R4.dcount_spec`) that the result is `nlen(tl)` where
# `tl = passL(selN, Nil)`.  This file adds the two pure lemmas that connect that
# number to the specification:
#
#   * `CC.passL_len`: the first-occurrence list has the same length as
#     `CNL.dedup`, i.e. `passL` really counts distinct values;
#   * `CC.base3_inj`: the five-digit base-3 code is injective on feedbacks;
#   * `CC.feedback_count` (in `core_dcount.bend`): the distinct-code count is
#     the number of distinct `Feedback.feedback(G[g], C[ci])`.
#
# Nothing here touches the runtime machine.  Lists and `Nat` live only in the
# ghost predicates, exactly as in the rest of the core proofs.
import Base
import ./core_list.bend as CS
import ./core_natlist.bend as CNL
import ./core_region.bend as CR
import ./core_distinct.bend as DD
import ./core_bound.bend as BD
import ./core_dcount.bend as DC
import ./core_nat.bend as CN
import ./nat.bend as NatProof
import ./logic.bend as Logic
import ./cover_list.bend as Cover
import ../src/feedback.bend as Feedback

# ---------------------------------------------------------------------------
# Inclusion of ghost `Nat` lists
# ---------------------------------------------------------------------------

def CC.Incl(+xs: +List<Nat>, +ys: +List<Nat>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      +Sigma<{CR.CR.mem(x, ys) == True{} : Bool}, _ => CC.Incl(rest, ys)>

def CC.incl_head(+x: Nat, +rest: +List<Nat>, +ys: +List<Nat>,
    h: CC.Incl(x <> rest, ys)) ->
  {CR.CR.mem(x, ys) == True{} : Bool}:
  (hh, _) = h
  hh

def CC.incl_tail(+x: Nat, +rest: +List<Nat>, +ys: +List<Nat>,
    h: CC.Incl(x <> rest, ys)) -> CC.Incl(rest, ys):
  (_, ht) = h
  ht

# A member of the smaller list is a member of `y :: ys`.
def CC.incl_cons_r_go(+xs: +List<Nat>, +y: Nat, +ys: +List<Nat>,
    h: CC.Incl(xs, ys)) -> CC.Incl(xs, y <> ys):
  match xs:
    case Nil{}:
      Unit{}
    case Con{x, rest}:
      (hh, ht) = h
      +hm : {CR.CR.mem(x, y <> ys) == True{} : Bool} =
        Equal.trans(Bool, CR.CR.mem(x, y <> ys),
          Bool.or(Nat.is_eq(x, y), CR.CR.mem(x, ys)),
          True{},
          {==},
          Equal.trans(Bool, Bool.or(Nat.is_eq(x, y), CR.CR.mem(x, ys)),
            Bool.or(Nat.is_eq(x, y), True{}), True{},
            Equal.cong(Bool, Bool, z => Bool.or(Nat.is_eq(x, y), z),
              CR.CR.mem(x, ys), True{}, hh),
            CR.CR.or_true(Nat.is_eq(x, y))))
      (hm, CC.incl_cons_r_go(rest, y, ys, ht))

def CC.incl_snoc(+c: Nat, +xs: +List<Nat>, +ys: +List<Nat>,
    h: CC.Incl(xs, ys),
    +hc: {CR.CR.mem(c, ys) == True{} : Bool}) ->
  CC.Incl(CR.CR.snoc(c, xs), ys):
  match xs:
    case Nil{}:
      (hc, Unit{})
    case Con{x, rest}:
      (hh, ht) = h
      (hh, CC.incl_snoc(c, rest, ys, ht, hc))

# `add` only adds its head, so an inclusion of the accumulator extends to the
# accumulator after one addition.
def CC.incl_add_go(b: Bool, +c: Nat, +tl: +List<Nat>, +ys: +List<Nat>,
    +hb: {b == CR.CR.mem(c, tl) : Bool},
    h: CC.Incl(tl, ys),
    +hc: {CR.CR.mem(c, ys) == True{} : Bool}) ->
  CC.Incl(DD.DD.add_go(b, c, tl, hb), ys):
  match b:
    case True{}:
      h
    case False{}:
      CC.incl_snoc(c, tl, ys, h, hc)

def CC.incl_add(+c: Nat, +tl: +List<Nat>, +ys: +List<Nat>,
    h: CC.Incl(tl, ys),
    +hc: {CR.CR.mem(c, ys) == True{} : Bool}) ->
  CC.Incl(DD.DD.add(c, tl), ys):
  CC.incl_add_go(CR.CR.mem(c, tl), c, tl, ys, {==}, h, hc)

# The first-occurrence pass over `xs` keeps every member of `xs` and of the
# accumulator inside `ys`.
def CC.incl_passL(+xs: +List<Nat>, +tl: +List<Nat>, +ys: +List<Nat>,
    hx: CC.Incl(xs, ys), ht: CC.Incl(tl, ys)) ->
  CC.Incl(DD.DD.passL(xs, tl), ys):
  match xs:
    case Nil{}:
      ht
    case Con{x, rest}:
      (hh, ht2) = hx
      +hacc : CC.Incl(DD.DD.add(x, tl), ys) = CC.incl_add(x, tl, ys, ht, hh)
      CC.incl_passL(rest, DD.DD.add(x, tl), ys, ht2, hacc)

# Every element of `xs` is in `passL(xs, tl)`.
def CC.incl_passL_self(+xs: +List<Nat>, +tl: +List<Nat>) ->
  CC.Incl(xs, DD.DD.passL(xs, tl)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{x, rest}:
      +hx : {CR.CR.mem(x, x <> rest) == True{} : Bool} =
        CR.CR.mem_head_same(x, rest)
      +hm : {CR.CR.mem(x, DD.DD.passL(x <> rest, tl)) == True{} : Bool} =
        Equal.trans(Bool, CR.CR.mem(x, DD.DD.passL(x <> rest, tl)),
          Bool.or(CR.CR.mem(x, tl), CR.CR.mem(x, x <> rest)),
          True{},
          DD.DD.passL_mem(x, x <> rest, tl),
          Equal.trans(Bool,
            Bool.or(CR.CR.mem(x, tl), CR.CR.mem(x, x <> rest)),
            Bool.or(CR.CR.mem(x, tl), True{}), True{},
            Equal.cong(Bool, Bool, z => Bool.or(CR.CR.mem(x, tl), z),
              CR.CR.mem(x, x <> rest), True{}, hx),
            CR.CR.or_true(CR.CR.mem(x, tl))))
      (hm, CC.incl_passL_self(rest, DD.DD.add(x, tl)))

# ---------------------------------------------------------------------------
# `dedup` and membership
# ---------------------------------------------------------------------------

def CC.mem_dedup_go(+x: Nat, +y: Nat, +rest: +List<Nat>, b: Bool,
    +hb: {b == CR.CR.mem(y, rest) : Bool},
    +ih: {CR.CR.mem(x, CNL.CNL.dedup(rest)) == CR.CR.mem(x, rest) : Bool}) ->
  {CR.CR.mem(x, CNL.CNL.dedup_cons(y, b, CNL.CNL.dedup(rest)))
   == CR.CR.mem(x, y <> rest) : Bool}:
  match b:
    case True{}:
      +hm : {CR.CR.mem(y, rest) == True{} : Bool} =
        Equal.sym(Bool, True{}, CR.CR.mem(y, rest), hb)
      +he : {CR.CR.mem(x, rest)
             == CR.CR.mem(x, y <> rest) : Bool} =
        DD.DD.mem_add_true_go(x, y, rest, hm, Nat.is_eq(x, y), {==})
      Equal.trans(Bool, CR.CR.mem(x, CNL.CNL.dedup(rest)),
        CR.CR.mem(x, rest), CR.CR.mem(x, y <> rest), ih, he)
    case False{}:
      Equal.cong(Bool, Bool, z => Bool.or(Nat.is_eq(x, y), z),
        CR.CR.mem(x, CNL.CNL.dedup(rest)), CR.CR.mem(x, rest), ih)

def CC.mem_dedup(+x: Nat, +xs: +List<Nat>) ->
  {CR.CR.mem(x, CNL.CNL.dedup(xs)) == CR.CR.mem(x, xs) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      CC.mem_dedup_go(x, y, rest, CR.CR.mem(y, rest), {==},
        CC.mem_dedup(x, rest))

def CC.dedup_distinct_go(+x: Nat, +rest: +List<Nat>, b: Bool,
    +hb: {b == CR.CR.mem(x, rest) : Bool},
    +ih: {DD.DD.distinctB(CNL.CNL.dedup(rest)) == True{} : Bool}) ->
  {DD.DD.distinctB(CNL.CNL.dedup_cons(x, b, CNL.CNL.dedup(rest)))
   == True{} : Bool}:
  match b:
    case True{}:
      ih
    case False{}:
      +hm : {CR.CR.mem(x, rest) == False{} : Bool} =
        Equal.sym(Bool, False{}, CR.CR.mem(x, rest), hb)
      +hmd : {CR.CR.mem(x, CNL.CNL.dedup(rest)) == False{} : Bool} =
        Equal.trans(Bool, CR.CR.mem(x, CNL.CNL.dedup(rest)),
          CR.CR.mem(x, rest), False{}, CC.mem_dedup(x, rest), hm)
      Logic.Proof.and_intro(
        Bool.not(CR.CR.mem(x, CNL.CNL.dedup(rest))),
        DD.DD.distinctB(CNL.CNL.dedup(rest)),
        DD.DD.not_of_false(CR.CR.mem(x, CNL.CNL.dedup(rest)), hmd), ih)

def CC.dedup_distinct(+xs: +List<Nat>) ->
  {DD.DD.distinctB(CNL.CNL.dedup(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      CC.dedup_distinct_go(x, rest, CR.CR.mem(x, rest), {==},
        CC.dedup_distinct(rest))

# ---------------------------------------------------------------------------
# Inclusion and `dedup`
# ---------------------------------------------------------------------------

def CC.incl_self_dedup_go(+x: Nat, +rest: +List<Nat>, b: Bool,
    +hb: {b == CR.CR.mem(x, rest) : Bool},
    +ih: CC.Incl(rest, CNL.CNL.dedup(rest))) ->
  CC.Incl(x <> rest, CNL.CNL.dedup_cons(x, b, CNL.CNL.dedup(rest))):
  match b:
    case True{}:
      +hm : {CR.CR.mem(x, CNL.CNL.dedup(rest)) == True{} : Bool} =
        Equal.trans(Bool, CR.CR.mem(x, CNL.CNL.dedup(rest)),
          CR.CR.mem(x, rest), True{},
          CC.mem_dedup(x, rest),
          Equal.sym(Bool, True{}, CR.CR.mem(x, rest), hb))
      (hm, ih)
    case False{}:
      +hm : {CR.CR.mem(x, x <> CNL.CNL.dedup(rest)) == True{} : Bool} =
        CR.CR.mem_head_same(x, CNL.CNL.dedup(rest))
      (hm, CC.incl_cons_r_go(rest, x, CNL.CNL.dedup(rest), ih))

def CC.incl_self_dedup(+xs: +List<Nat>) ->
  CC.Incl(xs, CNL.CNL.dedup(xs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{x, rest}:
      CC.incl_self_dedup_go(x, rest, CR.CR.mem(x, rest), {==},
        CC.incl_self_dedup(rest))

def CC.incl_dedup_go(+x: Nat, +rest: +List<Nat>, +ys: +List<Nat>, b: Bool,
    +hb: {b == CR.CR.mem(x, rest) : Bool},
    +hh: {CR.CR.mem(x, ys) == True{} : Bool},
    +ih: CC.Incl(CNL.CNL.dedup(rest), ys)) ->
  CC.Incl(CNL.CNL.dedup_cons(x, b, CNL.CNL.dedup(rest)), ys):
  match b:
    case True{}:
      ih
    case False{}:
      (hh, ih)

def CC.incl_dedup(+xs: +List<Nat>, +ys: +List<Nat>, h: CC.Incl(xs, ys)) ->
  CC.Incl(CNL.CNL.dedup(xs), ys):
  match xs:
    case Nil{}:
      Unit{}
    case Con{x, rest}:
      (hh, ht) = h
      CC.incl_dedup_go(x, rest, ys, CR.CR.mem(x, rest), {==}, hh,
        CC.incl_dedup(rest, ys, ht))

# ---------------------------------------------------------------------------
# Inclusion implies a length bound (the counting lemma)
# ---------------------------------------------------------------------------

# Removing `x` from `rest` keeps the members of `rest` inside `rem_all x ys`.
def CC.incl_rem(+x: Nat, +xs: +List<Nat>, +ys: +List<Nat>,
    +hx: {CR.CR.mem(x, xs) == False{} : Bool},
    h: CC.Incl(xs, ys)) -> CC.Incl(xs, CR.CR.rem_all(x, ys)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{y, rest}:
      (hy, ht) = h
      +hxy : {Nat.is_eq(x, y) == False{} : Bool} =
        CR.CR.or_false_l(Nat.is_eq(x, y), CR.CR.mem(x, rest), hx)
      +hyx : {Nat.is_eq(y, x) == False{} : Bool} =
        CNL.CNL.is_eq_sym_false(x, y, hxy)
      +hxr : {CR.CR.mem(x, rest) == False{} : Bool} =
        CR.CR.or_false_r(Nat.is_eq(x, y), CR.CR.mem(x, rest), hx)
      +hym : {CR.CR.mem(y, CR.CR.rem_all(x, ys)) == True{} : Bool} =
        Equal.trans(Bool, CR.CR.mem(y, CR.CR.rem_all(x, ys)),
          CR.CR.mem(y, ys), True{},
          CR.CR.mem_rem_all_ne(y, x, ys, hyx), hy)
      (hym, CC.incl_rem(x, rest, ys, hxr, ht))

def CC.incl_length(+xs: +List<Nat>, +ys: +List<Nat>,
    +hdx: {DD.DD.distinctB(xs) == True{} : Bool},
    +hdy: {DD.DD.distinctB(ys) == True{} : Bool},
    h: CC.Incl(xs, ys)) ->
  {Nat.is_le(CR.CR.nlen(xs), CR.CR.nlen(ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      NatProof.Nat.is_le_zero_l(CR.CR.nlen(ys))
    case Con{x, rest}:
      (hh, ht) = h
      +hm : {CR.CR.mem(x, ys) == True{} : Bool} = hh
      +hxr : {CR.CR.mem(x, rest) == False{} : Bool} =
        DD.DD.distinctB_head(x, rest, hdx)
      +hdr : {DD.DD.distinctB(rest) == True{} : Bool} =
        DD.DD.distinctB_tail(x, rest, hdx)
      +hrem : {DD.DD.distinctB(CR.CR.rem_all(x, ys)) == True{} : Bool} =
        BD.BD.distinct_rem_all(x, ys, hdy)
      +hinc : CC.Incl(rest, CR.CR.rem_all(x, ys)) =
        CC.incl_rem(x, rest, ys, hxr, ht)
      +ih : {Nat.is_le(CR.CR.nlen(rest),
                       CR.CR.nlen(CR.CR.rem_all(x, ys))) == True{} : Bool} =
        CC.incl_length(rest, CR.CR.rem_all(x, ys), hdr, hrem, hinc)
      +hle : {Nat.is_le(Nat.add(1n, CR.CR.nlen(rest)),
                        Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(x, ys))))
              == True{} : Bool} =
        NatProof.Nat.is_le_add_l(CR.CR.nlen(rest),
          CR.CR.nlen(CR.CR.rem_all(x, ys)), 1n, ih)
      +hlen : {CR.CR.nlen(ys)
               == Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(x, ys))) : Nat} =
        BD.BD.nlen_rem_all_mem(x, ys, hm, hdy)
      Equal.trans(Bool,
        Nat.is_le(Nat.add(1n, CR.CR.nlen(rest)), CR.CR.nlen(ys)),
        Nat.is_le(Nat.add(1n, CR.CR.nlen(rest)),
          Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(x, ys)))),
        True{},
        Equal.sym(Bool,
          Nat.is_le(Nat.add(1n, CR.CR.nlen(rest)),
            Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(x, ys)))),
          Nat.is_le(Nat.add(1n, CR.CR.nlen(rest)), CR.CR.nlen(ys)),
          Equal.cong(Nat, Bool,
            z => Nat.is_le(Nat.add(1n, CR.CR.nlen(rest)), z),
            Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(x, ys))),
            CR.CR.nlen(ys), Equal.sym(Nat, CR.CR.nlen(ys),
              Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(x, ys))), hlen))),
        hle)

# ---------------------------------------------------------------------------
# `passL` counts distinct values
# ---------------------------------------------------------------------------

def CC.passL_len(+xs: +List<Nat>) ->
  {CR.CR.nlen(DD.DD.passL(xs, Nil{}))
   == CR.CR.nlen(CNL.CNL.dedup(xs)) : Nat}:
  +hdl : {DD.DD.distinctB(CNL.CNL.dedup(xs)) == True{} : Bool} =
    CC.dedup_distinct(xs)
  +hpl : {DD.DD.distinctB(DD.DD.passL(xs, Nil{})) == True{} : Bool} =
    DD.DD.passL_distinct(xs, Nil{}, DD.DD.distinct_nil())
  +hinc1 : CC.Incl(DD.DD.passL(xs, Nil{}), CNL.CNL.dedup(xs)) =
    CC.incl_passL(xs, Nil{}, CNL.CNL.dedup(xs),
      CC.incl_self_dedup(xs), Unit{})
  +hinc2 : CC.Incl(CNL.CNL.dedup(xs), DD.DD.passL(xs, Nil{})) =
    CC.incl_dedup(xs, DD.DD.passL(xs, Nil{}),
      CC.incl_passL_self(xs, Nil{}))
  +hle1 : {Nat.is_le(CR.CR.nlen(DD.DD.passL(xs, Nil{})),
                     CR.CR.nlen(CNL.CNL.dedup(xs))) == True{} : Bool} =
    CC.incl_length(DD.DD.passL(xs, Nil{}), CNL.CNL.dedup(xs),
      hpl, hdl, hinc1)
  +hle2 : {Nat.is_le(CR.CR.nlen(CNL.CNL.dedup(xs)),
                     CR.CR.nlen(DD.DD.passL(xs, Nil{}))) == True{} : Bool} =
    CC.incl_length(CNL.CNL.dedup(xs), DD.DD.passL(xs, Nil{}),
      hdl, hpl, hinc2)
  Cover.Cover.is_le_antisym(CR.CR.nlen(DD.DD.passL(xs, Nil{})),
    CR.CR.nlen(CNL.CNL.dedup(xs)), hle1, hle2)

# ---------------------------------------------------------------------------
# The five-digit base-3 code is injective
# ---------------------------------------------------------------------------

def CC.mod3(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n: 1n
    case 2n: 2n
    case 3n+p: CC.mod3(p)

def CC.div3(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n: 0n
    case 2n: 0n
    case 3n+p: Nat.add(1n, CC.div3(p))

# `mod3(d + times3(q)) = d` for each digit `d`; the successor form of `times3`
# is literally `3 + ...`, so the step is one reduction after an associativity
# rewrite of the addition.
def CC.mod3_add_times3_0(+q: Nat) ->
  {CC.mod3(Nat.add(0n, DC.DC.times3(q))) == 0n : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      CC.mod3_add_times3_0(p)

def CC.mod3_add_times3_1(+q: Nat) ->
  {CC.mod3(Nat.add(1n, DC.DC.times3(q))) == 1n : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      +e : {Nat.add(1n, DC.DC.times3(1n+p))
            == Nat.add(3n, Nat.add(1n, DC.DC.times3(p))) : Nat} = {==}
      Equal.trans(Nat, CC.mod3(Nat.add(1n, DC.DC.times3(1n+p))),
        CC.mod3(Nat.add(3n, Nat.add(1n, DC.DC.times3(p)))),
        1n,
        Equal.cong(Nat, Nat, z => CC.mod3(z),
          Nat.add(1n, DC.DC.times3(1n+p)),
          Nat.add(3n, Nat.add(1n, DC.DC.times3(p))), e),
        CC.mod3_add_times3_1(p))

def CC.mod3_add_times3_2(+q: Nat) ->
  {CC.mod3(Nat.add(2n, DC.DC.times3(q))) == 2n : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      +e : {Nat.add(2n, DC.DC.times3(1n+p))
            == Nat.add(3n, Nat.add(1n, Nat.add(1n, DC.DC.times3(p)))) : Nat} = {==}
      +e2 : {Nat.add(1n, Nat.add(1n, DC.DC.times3(p)))
             == Nat.add(2n, DC.DC.times3(p)) : Nat} = {==}
      Equal.trans(Nat, CC.mod3(Nat.add(2n, DC.DC.times3(1n+p))),
        CC.mod3(Nat.add(3n, Nat.add(2n, DC.DC.times3(p)))),
        2n,
        Equal.trans(Nat, CC.mod3(Nat.add(2n, DC.DC.times3(1n+p))),
          CC.mod3(Nat.add(3n, Nat.add(1n, Nat.add(1n, DC.DC.times3(p))))),
          CC.mod3(Nat.add(3n, Nat.add(2n, DC.DC.times3(p)))),
          Equal.cong(Nat, Nat, z => CC.mod3(z),
            Nat.add(2n, DC.DC.times3(1n+p)),
            Nat.add(3n, Nat.add(1n, Nat.add(1n, DC.DC.times3(p)))), e),
          Equal.cong(Nat, Nat, z => CC.mod3(Nat.add(3n, z)),
            Nat.add(1n, Nat.add(1n, DC.DC.times3(p))),
            Nat.add(2n, DC.DC.times3(p)), e2)),
        CC.mod3_add_times3_2(p))

def CC.div3_add_times3_0(+q: Nat) ->
  {CC.div3(Nat.add(0n, DC.DC.times3(q))) == q : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.add(1n, z),
        CC.div3(Nat.add(0n, DC.DC.times3(p))), p,
        CC.div3_add_times3_0(p))

def CC.div3_add_times3_1(+q: Nat) ->
  {CC.div3(Nat.add(1n, DC.DC.times3(q))) == q : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      +e : {Nat.add(1n, DC.DC.times3(1n+p))
            == Nat.add(3n, Nat.add(1n, DC.DC.times3(p))) : Nat} = {==}
      Equal.trans(Nat, CC.div3(Nat.add(1n, DC.DC.times3(1n+p))),
        Nat.add(1n, CC.div3(Nat.add(1n, DC.DC.times3(p)))),
        1n+p,
        Equal.cong(Nat, Nat, z => CC.div3(z),
          Nat.add(1n, DC.DC.times3(1n+p)),
          Nat.add(3n, Nat.add(1n, DC.DC.times3(p))), e),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z),
          CC.div3(Nat.add(1n, DC.DC.times3(p))), p,
          CC.div3_add_times3_1(p)))

def CC.div3_add_times3_2(+q: Nat) ->
  {CC.div3(Nat.add(2n, DC.DC.times3(q))) == q : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      +e : {Nat.add(2n, DC.DC.times3(1n+p))
            == Nat.add(3n, Nat.add(2n, DC.DC.times3(p))) : Nat} = {==}
      +e2 : {Nat.add(1n, Nat.add(1n, DC.DC.times3(p)))
             == Nat.add(2n, DC.DC.times3(p)) : Nat} = {==}
      Equal.trans(Nat, CC.div3(Nat.add(2n, DC.DC.times3(1n+p))),
        Nat.add(1n, CC.div3(Nat.add(2n, DC.DC.times3(p)))),
        1n+p,
        Equal.trans(Nat, CC.div3(Nat.add(2n, DC.DC.times3(1n+p))),
          CC.div3(Nat.add(3n, Nat.add(2n, DC.DC.times3(p)))),
          Nat.add(1n, CC.div3(Nat.add(2n, DC.DC.times3(p)))),
          Equal.cong(Nat, Nat, z => CC.div3(z),
            Nat.add(2n, DC.DC.times3(1n+p)),
            Nat.add(3n, Nat.add(2n, DC.DC.times3(p))), e),
          Equal.cong(Nat, Nat, z => CC.div3(Nat.add(3n, z)),
            Nat.add(2n, DC.DC.times3(p)),
            Nat.add(1n, Nat.add(1n, DC.DC.times3(p))),
            Equal.sym(Nat, Nat.add(1n, Nat.add(1n, DC.DC.times3(p))),
              Nat.add(2n, DC.DC.times3(p)), e2))),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z),
          CC.div3(Nat.add(2n, DC.DC.times3(p))), p,
          CC.div3_add_times3_2(p)))

def CC.flen(+xs: +List<Feedback.Color>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{c, rest}:
      Nat.add(1n, CC.flen(rest))

# Injection of the base-3 code, for any two same-length feedback lists.  This
# is the form the induction wants; the five-digit wrapper is below.
# Injection of the base-3 code, for any two same-length feedback lists.  This
# is the form the induction wants; the five-digit wrapper is below.
def CC.base3_inj(+f1: +List<Feedback.Color>, +f2: +List<Feedback.Color>,
    +he: {CC.flen(f1) == CC.flen(f2) : Nat},
    +e: {DC.DC.base3(f1) == DC.DC.base3(f2) : Nat}) ->
  {f1 == f2 : +List<Feedback.Color>}:
  match f1 f2:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{d, r2}:
      Empty.absurd({Nil{} == d <> r2 : +List<Feedback.Color>},
        NatProof.NatPrf.zero_ne_succ(CC.flen(r2), he))
    case Con{c, r1} Nil{}:
      Empty.absurd({c <> r1 == Nil{} : +List<Feedback.Color>},
        NatProof.NatPrf.zero_ne_succ(CC.flen(r1),
          Equal.sym(Nat, Nat.add(1n, CC.flen(r1)), 0n, he)))
    case Con{Feedback.Gray{}, r1} Con{Feedback.Gray{}, r2}:
      +he2 : {CC.flen(r1) == CC.flen(r2) : Nat} =
        NatProof.NatPrf.pred_succ(CC.flen(r1), CC.flen(r2), he)
      +hc : {CC.div3(DC.DC.base3(Feedback.Gray{} <> r1))
                 == CC.div3(DC.DC.base3(Feedback.Gray{} <> r2)) : Nat} =
        Equal.cong(Nat, Nat, z => CC.div3(z),
          DC.DC.base3(Feedback.Gray{} <> r1),
          DC.DC.base3(Feedback.Gray{} <> r2), e)
      +hl : {CC.div3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r1))))
             == DC.DC.base3(r1) : Nat} = CC.div3_add_times3_0(DC.DC.base3(r1))
      +hr : {CC.div3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r2))))
             == DC.DC.base3(r2) : Nat} = CC.div3_add_times3_0(DC.DC.base3(r2))
      +hq : {DC.DC.base3(r1) == DC.DC.base3(r2) : Nat} =
        Equal.trans(Nat, DC.DC.base3(r1),
          CC.div3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r1)))),
          DC.DC.base3(r2),
          Equal.sym(Nat, CC.div3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r1)))),
            DC.DC.base3(r1), hl),
          Equal.trans(Nat,
            CC.div3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r1)))),
            CC.div3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r2)))),
            DC.DC.base3(r2), hc, hr))
      +hrest : {r1 == r2 : +List<Feedback.Color>} =
        CC.base3_inj(r1, r2, he2, hq)
      Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>,
        z => Feedback.Gray{} <> z, r1, r2, hrest)
    case Con{Feedback.Gray{}, r1} Con{Feedback.Green{}, r2}:
      +he2 : {CC.flen(r1) == CC.flen(r2) : Nat} =
        NatProof.NatPrf.pred_succ(CC.flen(r1), CC.flen(r2), he)
      +hc : {CC.mod3(DC.DC.base3(Feedback.Gray{} <> r1))
                 == CC.mod3(DC.DC.base3(Feedback.Green{} <> r2)) : Nat} =
        Equal.cong(Nat, Nat, z => CC.mod3(z),
          DC.DC.base3(Feedback.Gray{} <> r1),
          DC.DC.base3(Feedback.Green{} <> r2), e)
      +hl : {CC.mod3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r1)))) == 0n : Nat} =
        CC.mod3_add_times3_0(DC.DC.base3(r1))
      +hr : {CC.mod3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r2)))) == 1n : Nat} =
        CC.mod3_add_times3_1(DC.DC.base3(r2))
      +hbad : {0n == 1n : Nat} =
        Equal.trans(Nat, 0n,
          CC.mod3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r1)))),
          1n,
          Equal.sym(Nat, CC.mod3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r1)))),
            0n, hl),
          Equal.trans(Nat,
            CC.mod3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r1)))),
            CC.mod3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r2)))),
            1n, hc, hr))
      Empty.absurd(
        {Feedback.Gray{} <> r1 == Feedback.Green{} <> r2
         : +List<Feedback.Color>},
        NatProof.NatPrf.zero_ne_succ(0n, hbad))
    case Con{Feedback.Gray{}, r1} Con{Feedback.Yellow{}, r2}:
      +he2 : {CC.flen(r1) == CC.flen(r2) : Nat} =
        NatProof.NatPrf.pred_succ(CC.flen(r1), CC.flen(r2), he)
      +hc : {CC.mod3(DC.DC.base3(Feedback.Gray{} <> r1))
                 == CC.mod3(DC.DC.base3(Feedback.Yellow{} <> r2)) : Nat} =
        Equal.cong(Nat, Nat, z => CC.mod3(z),
          DC.DC.base3(Feedback.Gray{} <> r1),
          DC.DC.base3(Feedback.Yellow{} <> r2), e)
      +hl : {CC.mod3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r1)))) == 0n : Nat} =
        CC.mod3_add_times3_0(DC.DC.base3(r1))
      +hr : {CC.mod3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r2)))) == 2n : Nat} =
        CC.mod3_add_times3_2(DC.DC.base3(r2))
      +hbad : {0n == 2n : Nat} =
        Equal.trans(Nat, 0n,
          CC.mod3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r1)))),
          2n,
          Equal.sym(Nat, CC.mod3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r1)))),
            0n, hl),
          Equal.trans(Nat,
            CC.mod3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r1)))),
            CC.mod3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r2)))),
            2n, hc, hr))
      Empty.absurd(
        {Feedback.Gray{} <> r1 == Feedback.Yellow{} <> r2
         : +List<Feedback.Color>},
        NatProof.NatPrf.zero_ne_succ(1n, hbad))
    case Con{Feedback.Green{}, r1} Con{Feedback.Gray{}, r2}:
      +he2 : {CC.flen(r1) == CC.flen(r2) : Nat} =
        NatProof.NatPrf.pred_succ(CC.flen(r1), CC.flen(r2), he)
      +hc : {CC.mod3(DC.DC.base3(Feedback.Green{} <> r1))
                 == CC.mod3(DC.DC.base3(Feedback.Gray{} <> r2)) : Nat} =
        Equal.cong(Nat, Nat, z => CC.mod3(z),
          DC.DC.base3(Feedback.Green{} <> r1),
          DC.DC.base3(Feedback.Gray{} <> r2), e)
      +hl : {CC.mod3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r1)))) == 1n : Nat} =
        CC.mod3_add_times3_1(DC.DC.base3(r1))
      +hr : {CC.mod3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r2)))) == 0n : Nat} =
        CC.mod3_add_times3_0(DC.DC.base3(r2))
      +hbad : {1n == 0n : Nat} =
        Equal.trans(Nat, 1n,
          CC.mod3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r1)))),
          0n,
          Equal.sym(Nat, CC.mod3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r1)))),
            1n, hl),
          Equal.trans(Nat,
            CC.mod3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r1)))),
            CC.mod3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r2)))),
            0n, hc, hr))
      Empty.absurd(
        {Feedback.Green{} <> r1 == Feedback.Gray{} <> r2
         : +List<Feedback.Color>},
        NatProof.NatPrf.zero_ne_succ(0n, Equal.sym(Nat, 1n, 0n, hbad)))
    case Con{Feedback.Green{}, r1} Con{Feedback.Green{}, r2}:
      +he2 : {CC.flen(r1) == CC.flen(r2) : Nat} =
        NatProof.NatPrf.pred_succ(CC.flen(r1), CC.flen(r2), he)
      +hc : {CC.div3(DC.DC.base3(Feedback.Green{} <> r1))
                 == CC.div3(DC.DC.base3(Feedback.Green{} <> r2)) : Nat} =
        Equal.cong(Nat, Nat, z => CC.div3(z),
          DC.DC.base3(Feedback.Green{} <> r1),
          DC.DC.base3(Feedback.Green{} <> r2), e)
      +hl : {CC.div3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r1))))
             == DC.DC.base3(r1) : Nat} = CC.div3_add_times3_1(DC.DC.base3(r1))
      +hr : {CC.div3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r2))))
             == DC.DC.base3(r2) : Nat} = CC.div3_add_times3_1(DC.DC.base3(r2))
      +hq : {DC.DC.base3(r1) == DC.DC.base3(r2) : Nat} =
        Equal.trans(Nat, DC.DC.base3(r1),
          CC.div3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r1)))),
          DC.DC.base3(r2),
          Equal.sym(Nat, CC.div3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r1)))),
            DC.DC.base3(r1), hl),
          Equal.trans(Nat,
            CC.div3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r1)))),
            CC.div3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r2)))),
            DC.DC.base3(r2), hc, hr))
      +hrest : {r1 == r2 : +List<Feedback.Color>} =
        CC.base3_inj(r1, r2, he2, hq)
      Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>,
        z => Feedback.Green{} <> z, r1, r2, hrest)
    case Con{Feedback.Green{}, r1} Con{Feedback.Yellow{}, r2}:
      +he2 : {CC.flen(r1) == CC.flen(r2) : Nat} =
        NatProof.NatPrf.pred_succ(CC.flen(r1), CC.flen(r2), he)
      +hc : {CC.mod3(DC.DC.base3(Feedback.Green{} <> r1))
                 == CC.mod3(DC.DC.base3(Feedback.Yellow{} <> r2)) : Nat} =
        Equal.cong(Nat, Nat, z => CC.mod3(z),
          DC.DC.base3(Feedback.Green{} <> r1),
          DC.DC.base3(Feedback.Yellow{} <> r2), e)
      +hl : {CC.mod3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r1)))) == 1n : Nat} =
        CC.mod3_add_times3_1(DC.DC.base3(r1))
      +hr : {CC.mod3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r2)))) == 2n : Nat} =
        CC.mod3_add_times3_2(DC.DC.base3(r2))
      +hbad : {1n == 2n : Nat} =
        Equal.trans(Nat, 1n,
          CC.mod3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r1)))),
          2n,
          Equal.sym(Nat, CC.mod3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r1)))),
            1n, hl),
          Equal.trans(Nat,
            CC.mod3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r1)))),
            CC.mod3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r2)))),
            2n, hc, hr))
      Empty.absurd(
        {Feedback.Green{} <> r1 == Feedback.Yellow{} <> r2
         : +List<Feedback.Color>},
        NatProof.NatPrf.zero_ne_succ(0n, NatProof.NatPrf.pred_succ(0n, 1n, hbad)))
    case Con{Feedback.Yellow{}, r1} Con{Feedback.Gray{}, r2}:
      +he2 : {CC.flen(r1) == CC.flen(r2) : Nat} =
        NatProof.NatPrf.pred_succ(CC.flen(r1), CC.flen(r2), he)
      +hc : {CC.mod3(DC.DC.base3(Feedback.Yellow{} <> r1))
                 == CC.mod3(DC.DC.base3(Feedback.Gray{} <> r2)) : Nat} =
        Equal.cong(Nat, Nat, z => CC.mod3(z),
          DC.DC.base3(Feedback.Yellow{} <> r1),
          DC.DC.base3(Feedback.Gray{} <> r2), e)
      +hl : {CC.mod3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r1)))) == 2n : Nat} =
        CC.mod3_add_times3_2(DC.DC.base3(r1))
      +hr : {CC.mod3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r2)))) == 0n : Nat} =
        CC.mod3_add_times3_0(DC.DC.base3(r2))
      +hbad : {2n == 0n : Nat} =
        Equal.trans(Nat, 2n,
          CC.mod3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r1)))),
          0n,
          Equal.sym(Nat, CC.mod3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r1)))),
            2n, hl),
          Equal.trans(Nat,
            CC.mod3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r1)))),
            CC.mod3(Nat.add(0n, DC.DC.times3(DC.DC.base3(r2)))),
            0n, hc, hr))
      Empty.absurd(
        {Feedback.Yellow{} <> r1 == Feedback.Gray{} <> r2
         : +List<Feedback.Color>},
        NatProof.NatPrf.zero_ne_succ(1n, Equal.sym(Nat, 2n, 0n, hbad)))
    case Con{Feedback.Yellow{}, r1} Con{Feedback.Green{}, r2}:
      +he2 : {CC.flen(r1) == CC.flen(r2) : Nat} =
        NatProof.NatPrf.pred_succ(CC.flen(r1), CC.flen(r2), he)
      +hc : {CC.mod3(DC.DC.base3(Feedback.Yellow{} <> r1))
                 == CC.mod3(DC.DC.base3(Feedback.Green{} <> r2)) : Nat} =
        Equal.cong(Nat, Nat, z => CC.mod3(z),
          DC.DC.base3(Feedback.Yellow{} <> r1),
          DC.DC.base3(Feedback.Green{} <> r2), e)
      +hl : {CC.mod3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r1)))) == 2n : Nat} =
        CC.mod3_add_times3_2(DC.DC.base3(r1))
      +hr : {CC.mod3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r2)))) == 1n : Nat} =
        CC.mod3_add_times3_1(DC.DC.base3(r2))
      +hbad : {2n == 1n : Nat} =
        Equal.trans(Nat, 2n,
          CC.mod3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r1)))),
          1n,
          Equal.sym(Nat, CC.mod3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r1)))),
            2n, hl),
          Equal.trans(Nat,
            CC.mod3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r1)))),
            CC.mod3(Nat.add(1n, DC.DC.times3(DC.DC.base3(r2)))),
            1n, hc, hr))
      Empty.absurd(
        {Feedback.Yellow{} <> r1 == Feedback.Green{} <> r2
         : +List<Feedback.Color>},
        NatProof.NatPrf.zero_ne_succ(0n, NatProof.NatPrf.pred_succ(0n, 1n, Equal.sym(Nat, 2n, 1n, hbad))))
    case Con{Feedback.Yellow{}, r1} Con{Feedback.Yellow{}, r2}:
      +he2 : {CC.flen(r1) == CC.flen(r2) : Nat} =
        NatProof.NatPrf.pred_succ(CC.flen(r1), CC.flen(r2), he)
      +hc : {CC.div3(DC.DC.base3(Feedback.Yellow{} <> r1))
                 == CC.div3(DC.DC.base3(Feedback.Yellow{} <> r2)) : Nat} =
        Equal.cong(Nat, Nat, z => CC.div3(z),
          DC.DC.base3(Feedback.Yellow{} <> r1),
          DC.DC.base3(Feedback.Yellow{} <> r2), e)
      +hl : {CC.div3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r1))))
             == DC.DC.base3(r1) : Nat} = CC.div3_add_times3_2(DC.DC.base3(r1))
      +hr : {CC.div3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r2))))
             == DC.DC.base3(r2) : Nat} = CC.div3_add_times3_2(DC.DC.base3(r2))
      +hq : {DC.DC.base3(r1) == DC.DC.base3(r2) : Nat} =
        Equal.trans(Nat, DC.DC.base3(r1),
          CC.div3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r1)))),
          DC.DC.base3(r2),
          Equal.sym(Nat, CC.div3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r1)))),
            DC.DC.base3(r1), hl),
          Equal.trans(Nat,
            CC.div3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r1)))),
            CC.div3(Nat.add(2n, DC.DC.times3(DC.DC.base3(r2)))),
            DC.DC.base3(r2), hc, hr))
      +hrest : {r1 == r2 : +List<Feedback.Color>} =
        CC.base3_inj(r1, r2, he2, hq)
      Equal.cong(+List<Feedback.Color>, +List<Feedback.Color>,
        z => Feedback.Yellow{} <> z, r1, r2, hrest)

# The task's five-digit form.
def CC.base3_inj5(+f1: +List<Feedback.Color>, +f2: +List<Feedback.Color>,
    +h1: {CC.flen(f1) == 5n : Nat},
    +h2: {CC.flen(f2) == 5n : Nat},
    +e: {DC.DC.base3(f1) == DC.DC.base3(f2) : Nat}) ->
  {f1 == f2 : +List<Feedback.Color>}:
  +he : {CC.flen(f1) == CC.flen(f2) : Nat} =
    Equal.trans(Nat, CC.flen(f1), 5n, CC.flen(f2),
      h1, Equal.sym(Nat, CC.flen(f2), 5n, h2))
  CC.base3_inj(f1, f2, he, e)
