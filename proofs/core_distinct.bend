# The ghost distinct-code list of the count machine.
#
# The certified machine keeps a count cell per response code and a touched list
# of first occurrences.  Over the proof the two are one ghost list `tl`: every
# code seen, in first-occurrence order, without duplicates.  A count cell is
# `to_u32(mem(code, tl))` (`CR.Count`) and the machine's `t` is `nlen(tl)`.
#
# `DD.distinctB` is a *boolean* predicate, so a distinctness proof is `Data`
# and can be used several times (the same pattern as `CBK.distinctB` in the
# solver proofs).  That matters in `add_distinct`: the head proof is needed in
# the append branch and the tail proof to build the induction hypothesis.
#
# This file proves the list algebra only; it does not touch `src/`, and the
# runtime layout and machine are unchanged.
import Base
import ./core_region.bend as CR
import ./core_natlist.bend as CNL
import ./core_list.bend as CS
import ./nat.bend as NatProof
import ./logic.bend as Logic
import ./array.bend as Arr

# ---------------------------------------------------------------------------
# Bool helpers
# ---------------------------------------------------------------------------

def DD.or_false_r(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def DD.or_swap(a: Bool, b: Bool, c: Bool) ->
  {Bool.or(a, Bool.or(b, c)) == Bool.or(b, Bool.or(a, c)) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}
def DD.or_assoc(a: Bool, b: Bool, c: Bool) ->
  {Bool.or(Bool.or(a, b), c) == Bool.or(a, Bool.or(b, c)) : Bool}:
  match a b c:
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


# `Bool.not` of a known `False` is `True`, and conversely.
def DD.not_of_false(b: Bool, e: {b == False{} : Bool}) ->
  {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({Bool.not(True{}) == True{} : Bool},
        Logic.Proof.true_ne_false(e))
    case False{}:
      {==}

def DD.not_of_true(b: Bool, e: {b == True{} : Bool}) ->
  {Bool.not(b) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({Bool.not(False{}) == False{} : Bool},
        Logic.Proof.false_ne_true(e))

# ---------------------------------------------------------------------------
# `distinctB` and its two projections
# ---------------------------------------------------------------------------

def DD.distinctB(+xs: +List<Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.and(Bool.not(CR.CR.mem(x, rest)), DD.distinctB(rest))

def DD.distinctB_head(+x: Nat, +rest: +List<Nat>,
    +h: {DD.distinctB(x <> rest) == True{} : Bool}) ->
  {CR.CR.mem(x, rest) == False{} : Bool}:
  +hn : {Bool.not(CR.CR.mem(x, rest)) == True{} : Bool} =
    Logic.Proof.and_true_l(Bool.not(CR.CR.mem(x, rest)),
      DD.distinctB(rest), h)
  Arr.Arr.bool_not_true(CR.CR.mem(x, rest), hn)

def DD.distinctB_tail(+x: Nat, +rest: +List<Nat>,
    +h: {DD.distinctB(x <> rest) == True{} : Bool}) ->
  {DD.distinctB(rest) == True{} : Bool}:
  Logic.Proof.and_true_r(Bool.not(CR.CR.mem(x, rest)),
    DD.distinctB(rest), h)

# ---------------------------------------------------------------------------
# Membership of `snoc` and `add`
# ---------------------------------------------------------------------------

def DD.mem_snoc_eq(+x: Nat, +c: Nat, +tl: +List<Nat>) ->
  {CR.CR.mem(x, CR.CR.snoc(c, tl))
   == Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, tl)) : Bool}:
  match tl:
    case Nil{}:
      {==}
    case Con{d, rest}:
      +ih : {CR.CR.mem(x, CR.CR.snoc(c, rest))
             == Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, rest)) : Bool} =
        DD.mem_snoc_eq(x, c, rest)
      +e1 : {Bool.or(Nat.is_eq(x, d), CR.CR.mem(x, CR.CR.snoc(c, rest)))
             == Bool.or(Nat.is_eq(x, d),
                  Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, rest))) : Bool} =
        Equal.cong(Bool, Bool, b => Bool.or(Nat.is_eq(x, d), b),
          CR.CR.mem(x, CR.CR.snoc(c, rest)),
          Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, rest)), ih)
      +e2 : {Bool.or(Nat.is_eq(x, d),
                  Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, rest)))
             == Bool.or(Nat.is_eq(x, c),
                  Bool.or(Nat.is_eq(x, d), CR.CR.mem(x, rest))) : Bool} =
        DD.or_swap(Nat.is_eq(x, d), Nat.is_eq(x, c), CR.CR.mem(x, rest))
      Equal.trans(Bool,
        Bool.or(Nat.is_eq(x, d), CR.CR.mem(x, CR.CR.snoc(c, rest))),
        Bool.or(Nat.is_eq(x, d),
          Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, rest))),
        Bool.or(Nat.is_eq(x, c),
          Bool.or(Nat.is_eq(x, d), CR.CR.mem(x, rest))),
        e1, e2)

def DD.mem_snoc_self(+x: Nat, +tl: +List<Nat>) ->
  {CR.CR.mem(x, CR.CR.snoc(x, tl)) == True{} : Bool}:
  +e : {CR.CR.mem(x, CR.CR.snoc(x, tl))
        == Bool.or(Nat.is_eq(x, x), CR.CR.mem(x, tl)) : Bool} =
    DD.mem_snoc_eq(x, x, tl)
  Equal.trans(Bool, CR.CR.mem(x, CR.CR.snoc(x, tl)),
    Bool.or(Nat.is_eq(x, x), CR.CR.mem(x, tl)), True{},
    e,
    Equal.cong(Bool, Bool, b => Bool.or(b, CR.CR.mem(x, tl)),
      Nat.is_eq(x, x), True{}, NatProof.NatPrf.is_eq_refl(x)))

def DD.mem_snoc_ne(+x: Nat, +c: Nat, +tl: +List<Nat>,
    +hne: {Nat.is_eq(x, c) == False{} : Bool}) ->
  {CR.CR.mem(x, CR.CR.snoc(c, tl)) == CR.CR.mem(x, tl) : Bool}:
  Equal.trans(Bool, CR.CR.mem(x, CR.CR.snoc(c, tl)),
    Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, tl)), CR.CR.mem(x, tl),
    DD.mem_snoc_eq(x, c, tl),
    Equal.cong(Bool, Bool, b => Bool.or(b, CR.CR.mem(x, tl)),
      Nat.is_eq(x, c), False{}, hne))

def DD.mem_add_true_go(+x: Nat, +c: Nat, +tl: +List<Nat>,
    +hmc: {CR.CR.mem(c, tl) == True{} : Bool}, d: Bool,
    +hd: {d == Nat.is_eq(x, c) : Bool}) ->
  {CR.CR.mem(x, tl) == Bool.or(d, CR.CR.mem(x, tl)) : Bool}:
  match d:
    case True{}:
      +hex : {x == c : Nat} =
        NatProof.NatPrf.is_eq_true(x, c,
          Equal.sym(Bool, True{}, Nat.is_eq(x, c), hd))
      +hmt : {CR.CR.mem(x, tl) == True{} : Bool} =
        Equal.trans(Bool, CR.CR.mem(x, tl), CR.CR.mem(c, tl), True{},
          Equal.cong(Nat, Bool, z => CR.CR.mem(z, tl), x, c, hex), hmc)
      Equal.trans(Bool, CR.CR.mem(x, tl), True{},
        Bool.or(True{}, CR.CR.mem(x, tl)), hmt, {==})
    case False{}:
      {==}

def DD.add_go(b: Bool, +c: Nat, +tl: +List<Nat>,
    +hb: {b == CR.CR.mem(c, tl) : Bool}) -> +List<Nat>:
  match b:
    case True{}:
      tl
    case False{}:
      CR.CR.snoc(c, tl)

def DD.add(+c: Nat, +tl: +List<Nat>) -> +List<Nat>:
  DD.add_go(CR.CR.mem(c, tl), c, tl, {==})

def DD.mem_add_go(b: Bool, +x: Nat, +c: Nat, +tl: +List<Nat>,
    +hb: {b == CR.CR.mem(c, tl) : Bool}, d: Bool,
    +hd: {d == Nat.is_eq(x, c) : Bool}) ->
  {CR.CR.mem(x, DD.add_go(b, c, tl, hb))
   == Bool.or(d, CR.CR.mem(x, tl)) : Bool}:
  match b:
    case True{}:
      DD.mem_add_true_go(x, c, tl,
        Equal.sym(Bool, True{}, CR.CR.mem(c, tl), hb), d, hd)
    case False{}:
      Equal.trans(Bool, CR.CR.mem(x, CR.CR.snoc(c, tl)),
        Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, tl)),
        Bool.or(d, CR.CR.mem(x, tl)),
        DD.mem_snoc_eq(x, c, tl),
        Equal.cong(Bool, Bool, z => Bool.or(z, CR.CR.mem(x, tl)),
          Nat.is_eq(x, c), d, Equal.sym(Bool, d, Nat.is_eq(x, c), hd)))

def DD.mem_add(+x: Nat, +c: Nat, +tl: +List<Nat>) ->
  {CR.CR.mem(x, DD.add(c, tl))
   == Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, tl)) : Bool}:
  DD.mem_add_go(CR.CR.mem(c, tl), x, c, tl, {==}, Nat.is_eq(x, c), {==})

def DD.mem_add_self(+c: Nat, +tl: +List<Nat>) ->
  {CR.CR.mem(c, DD.add(c, tl)) == True{} : Bool}:
  Equal.trans(Bool, CR.CR.mem(c, DD.add(c, tl)),
    Bool.or(Nat.is_eq(c, c), CR.CR.mem(c, tl)), True{},
    DD.mem_add(c, c, tl),
    Equal.cong(Bool, Bool, b => Bool.or(b, CR.CR.mem(c, tl)),
      Nat.is_eq(c, c), True{}, NatProof.NatPrf.is_eq_refl(c)))

def DD.mem_add_ne(+x: Nat, +c: Nat, +tl: +List<Nat>,
    +hne: {Nat.is_eq(x, c) == False{} : Bool}) ->
  {CR.CR.mem(x, DD.add(c, tl)) == CR.CR.mem(x, tl) : Bool}:
  Equal.trans(Bool, CR.CR.mem(x, DD.add(c, tl)),
    Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, tl)), CR.CR.mem(x, tl),
    DD.mem_add(x, c, tl),
    Equal.cong(Bool, Bool, b => Bool.or(b, CR.CR.mem(x, tl)),
      Nat.is_eq(x, c), False{}, hne))

# When `add` really appends, it is `snoc`.
def DD.add_false_go(b: Bool, +c: Nat, +tl: +List<Nat>,
    +hb: {b == CR.CR.mem(c, tl) : Bool},
    +h: {b == False{} : Bool}) ->
  {DD.add_go(b, c, tl, hb) == CR.CR.snoc(c, tl) : +List<Nat>}:
  match b:
    case True{}:
      Empty.absurd({DD.add_go(True{}, c, tl, hb) == CR.CR.snoc(c, tl)
                    : +List<Nat>},
        Logic.Proof.true_ne_false(h))
    case False{}:
      {==}

def DD.add_false(+c: Nat, +tl: +List<Nat>,
    +h: {CR.CR.mem(c, tl) == False{} : Bool}) ->
  {DD.add(c, tl) == CR.CR.snoc(c, tl) : +List<Nat>}:
  DD.add_false_go(CR.CR.mem(c, tl), c, tl, {==}, h)

# ---------------------------------------------------------------------------
# `snoc` preserves distinctness
# ---------------------------------------------------------------------------

def DD.not_mem_snoc(+x: Nat, +c: Nat, +rest: +List<Nat>,
    +hx: {CR.CR.mem(x, rest) == False{} : Bool},
    +hxc: {Nat.is_eq(x, c) == False{} : Bool}) ->
  {CR.CR.mem(x, CR.CR.snoc(c, rest)) == False{} : Bool}:
  +e1 : {Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, rest))
         == Bool.or(False{}, CR.CR.mem(x, rest)) : Bool} =
    Equal.cong(Bool, Bool, z => Bool.or(z, CR.CR.mem(x, rest)),
      Nat.is_eq(x, c), False{}, hxc)
  +e2 : {Bool.or(False{}, CR.CR.mem(x, rest))
         == Bool.or(False{}, False{}) : Bool} =
    Equal.cong(Bool, Bool, z => Bool.or(False{}, z),
      CR.CR.mem(x, rest), False{}, hx)
  +e3 : {Bool.or(False{}, False{}) == False{} : Bool} = {==}
  Equal.trans(Bool, CR.CR.mem(x, CR.CR.snoc(c, rest)),
    Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, rest)), False{},
    DD.mem_snoc_eq(x, c, rest),
    Equal.trans(Bool,
      Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, rest)),
      Bool.or(False{}, CR.CR.mem(x, rest)), False{},
      e1,
      Equal.trans(Bool, Bool.or(False{}, CR.CR.mem(x, rest)),
        Bool.or(False{}, False{}), False{}, e2, e3)))

# Main `snoc` lemma, by induction on the list.  `hm : mem(c,rest) = False`;
# the head `d` of `rest` is then different from `c`, so the new cell `c` is
# absent from every head-absence fact and `snoc` keeps distinctness.
def DD.distinctB_snoc(+c: Nat, +rest: +List<Nat>,
    +ht: {DD.distinctB(rest) == True{} : Bool},
    +hm: {CR.CR.mem(c, rest) == False{} : Bool}) ->
  {DD.distinctB(CR.CR.snoc(c, rest)) == True{} : Bool}:
  match rest:
    case Nil{}:
      {==}
    case Con{d, tail}:
      +hd_rest : {CR.CR.mem(d, tail) == False{} : Bool} =
        DD.distinctB_head(d, tail, ht)
      +htail : {DD.distinctB(tail) == True{} : Bool} =
        DD.distinctB_tail(d, tail, ht)
      +hcd : {Nat.is_eq(c, d) == False{} : Bool} =
        CR.CR.or_false_l(Nat.is_eq(c, d), CR.CR.mem(c, tail), hm)
      +hdc : {Nat.is_eq(d, c) == False{} : Bool} =
        CNL.CNL.is_eq_sym_false(c, d, hcd)
      +hm2 : {CR.CR.mem(c, tail) == False{} : Bool} =
        CR.CR.or_false_r(Nat.is_eq(c, d), CR.CR.mem(c, tail), hm)
      +hds : {CR.CR.mem(d, CR.CR.snoc(c, tail)) == False{} : Bool} =
        DD.not_mem_snoc(d, c, tail, hd_rest, hdc)
      +ih : {DD.distinctB(CR.CR.snoc(c, tail)) == True{} : Bool} =
        DD.distinctB_snoc(c, tail, htail, hm2)
      Logic.Proof.and_intro(Bool.not(CR.CR.mem(d, CR.CR.snoc(c, tail))),
        DD.distinctB(CR.CR.snoc(c, tail)),
        DD.not_of_false(CR.CR.mem(d, CR.CR.snoc(c, tail)), hds), ih)

# `add` preserves distinctness.
def DD.add_distinct_go(b: Bool, +c: Nat, +x: Nat, +rest: +List<Nat>,
    +hb: {b == CR.CR.mem(c, x <> rest) : Bool},
    +hfull: {DD.distinctB(x <> rest) == True{} : Bool}) ->
  {DD.distinctB(DD.add_go(b, c, x <> rest, hb)) == True{} : Bool}:
  match b:
    case True{}:
      hfull
    case False{}:
      +hx : {CR.CR.mem(x, rest) == False{} : Bool} =
        DD.distinctB_head(x, rest, hfull)
      +ht : {DD.distinctB(rest) == True{} : Bool} =
        DD.distinctB_tail(x, rest, hfull)
      +hcx : {Nat.is_eq(c, x) == False{} : Bool} =
        CR.CR.or_false_l(Nat.is_eq(c, x), CR.CR.mem(c, rest),
          Equal.sym(Bool, False{},
            Bool.or(Nat.is_eq(c, x), CR.CR.mem(c, rest)), hb))
      +hxc : {Nat.is_eq(x, c) == False{} : Bool} =
        CNL.CNL.is_eq_sym_false(c, x, hcx)
      +hmc : {CR.CR.mem(c, rest) == False{} : Bool} =
        CR.CR.or_false_r(Nat.is_eq(c, x), CR.CR.mem(c, rest),
          Equal.sym(Bool, False{},
            Bool.or(Nat.is_eq(c, x), CR.CR.mem(c, rest)), hb))
      +hxt : {CR.CR.mem(x, CR.CR.snoc(c, rest)) == False{} : Bool} =
        DD.not_mem_snoc(x, c, rest, hx, hxc)
      +ih : {DD.distinctB(CR.CR.snoc(c, rest)) == True{} : Bool} =
        DD.distinctB_snoc(c, rest, ht, hmc)
      Logic.Proof.and_intro(Bool.not(CR.CR.mem(x, CR.CR.snoc(c, rest))),
        DD.distinctB(CR.CR.snoc(c, rest)),
        DD.not_of_false(CR.CR.mem(x, CR.CR.snoc(c, rest)), hxt), ih)

def DD.add_distinct(+c: Nat, +tl: +List<Nat>,
    +h: {DD.distinctB(tl) == True{} : Bool}) ->
  {DD.distinctB(DD.add(c, tl)) == True{} : Bool}:
  match tl:
    case Nil{}:
      {==}
    case Con{x, rest}:
      DD.add_distinct_go(CR.CR.mem(c, x <> rest), c, x, rest, {==}, h)

# ---------------------------------------------------------------------------
# The counter equation
# ---------------------------------------------------------------------------

# `nlen(add c tl) = nlen tl + (1 - mem c tl)` on a distinct list.  The added
# term is exactly the machine's phase-3 `new = U32.sub(1, v)` when the count
# cell is `v = to_u32(mem c tl)`.
def DD.nlen_add_go(b: Bool, +c: Nat, +tl: +List<Nat>,
    +hb: {b == CR.CR.mem(c, tl) : Bool}) ->
  {CR.CR.nlen(DD.add_go(b, c, tl, hb))
   == Nat.add(CR.CR.nlen(tl),
        U32.to_nat(U32.sub(1, Bool.to_u32(b)))) : Nat}:
  match b:
    case True{}:
      +en : {U32.to_nat(U32.sub(1, Bool.to_u32(True{}))) == 0n : Nat} = {==}
      +ea : {Nat.add(CR.CR.nlen(tl),
                     U32.to_nat(U32.sub(1, Bool.to_u32(True{}))))
             == CR.CR.nlen(tl) : Nat} =
        Equal.trans(Nat,
          Nat.add(CR.CR.nlen(tl),
            U32.to_nat(U32.sub(1, Bool.to_u32(True{})))),
          Nat.add(CR.CR.nlen(tl), 0n), CR.CR.nlen(tl),
          Equal.cong(Nat, Nat, z => Nat.add(CR.CR.nlen(tl), z),
            U32.to_nat(U32.sub(1, Bool.to_u32(True{}))), 0n, en),
          NatProof.NatPrf.add_zero(CR.CR.nlen(tl)))
      Equal.sym(Nat, Nat.add(CR.CR.nlen(tl), 0n), CR.CR.nlen(tl), ea)
    case False{}:
      +en : {U32.to_nat(U32.sub(1, Bool.to_u32(False{}))) == 1n : Nat} = {==}
      +es : {CR.CR.nlen(CR.CR.snoc(c, tl))
             == Nat.add(1n, CR.CR.nlen(tl)) : Nat} =
        CNL.CNL.nlen_snoc(c, tl)
      Equal.trans(Nat, CR.CR.nlen(CR.CR.snoc(c, tl)),
        Nat.add(1n, CR.CR.nlen(tl)),
        Nat.add(CR.CR.nlen(tl),
          U32.to_nat(U32.sub(1, Bool.to_u32(False{})))),
        es,
        Equal.trans(Nat, Nat.add(1n, CR.CR.nlen(tl)),
          Nat.add(CR.CR.nlen(tl), 1n),
          Nat.add(CR.CR.nlen(tl),
            U32.to_nat(U32.sub(1, Bool.to_u32(False{})))),
          NatProof.NatPrf.add_comm(1n, CR.CR.nlen(tl)),
          Equal.cong(Nat, Nat, z => Nat.add(CR.CR.nlen(tl), z), 1n,
            U32.to_nat(U32.sub(1, Bool.to_u32(False{}))),
            Equal.sym(Nat,
              U32.to_nat(U32.sub(1, Bool.to_u32(False{}))), 1n, en))))

def DD.nlen_add(+c: Nat, +tl: +List<Nat>) ->
  {CR.CR.nlen(DD.add(c, tl))
   == Nat.add(CR.CR.nlen(tl),
        U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(c, tl))))) : Nat}:
  DD.nlen_add_go(CR.CR.mem(c, tl), c, tl, {==})

# ---------------------------------------------------------------------------
# `ndrop` (the clear pass's ghost list) preserves distinctness
# ---------------------------------------------------------------------------

def DD.distinctB_ndrop(+j: Nat, +tl: +List<Nat>,
    +h: {DD.distinctB(tl) == True{} : Bool}) ->
  {DD.distinctB(CR.CR.ndrop(j, tl)) == True{} : Bool}:
  match j:
    case 0n:
      h
    case 1n+p:
      match tl:
        case Nil{}:
          {==}
        case Con{x, rest}:
          +ht : {DD.distinctB(rest) == True{} : Bool} =
            DD.distinctB_tail(x, rest, h)
          DD.distinctB_ndrop(p, rest, ht)

# ---------------------------------------------------------------------------
# The pure candidate pass
# ---------------------------------------------------------------------------

# Process `n` candidates starting at position `i` of the ghost code list
# `codes`, adding each code to the distinct list in first-occurrence order.
def DD.pass(+n: Nat, +i: Nat, +tl: +List<Nat>, +codes: +List<Nat>) ->
  +List<Nat>:
  match n:
    case 0n:
      tl
    case 1n+p:
      DD.pass(p, Nat.add(1n, i), DD.add(CR.CR.nnth(codes, i), tl), codes)

def DD.pass_distinct(+n: Nat, +i: Nat, +tl: +List<Nat>, +codes: +List<Nat>,
    +h: {DD.distinctB(tl) == True{} : Bool}) ->
  {DD.distinctB(DD.pass(n, i, tl, codes)) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+p:
      +h2 : {DD.distinctB(DD.add(CR.CR.nnth(codes, i), tl)) == True{} : Bool} =
        DD.add_distinct(CR.CR.nnth(codes, i), tl, h)
      DD.pass_distinct(p, Nat.add(1n, i),
        DD.add(CR.CR.nnth(codes, i), tl), codes, h2)

# The initial list is empty and distinct.
def DD.distinct_nil() -> {DD.distinctB(Nil{}) == True{} : Bool}:
  {==}

# ---------------------------------------------------------------------------
# Count region after a mark: `c <> tl` and `add c tl` agree cell by cell
# ---------------------------------------------------------------------------

# `mem(x, c <> tl) = mem(x, add c tl)`.
def DD.mem_cons_add(+x: Nat, +c: Nat, +tl: +List<Nat>) ->
  {CR.CR.mem(x, c <> tl) == CR.CR.mem(x, DD.add(c, tl)) : Bool}:
  Equal.sym(Bool, CR.CR.mem(x, DD.add(c, tl)), CR.CR.mem(x, c <> tl),
    Equal.trans(Bool, CR.CR.mem(x, DD.add(c, tl)),
      Bool.or(Nat.is_eq(x, c), CR.CR.mem(x, tl)),
      CR.CR.mem(x, c <> tl),
      DD.mem_add(x, c, tl), {==}))

# The count region written by phase 3 (`Count(..., c <> tl)`) is the region of
# the distinct list `add c tl`.  The proof inducts over the cells and uses the
# membership equation at the current index; no function argument is needed.
def DD.count_cons_add(+n: Nat, +i: Nat, +xs: +List<U32>, +c: Nat,
    +tl: +List<Nat>, hc: CR.CR.Count(i, n, xs, c <> tl)) ->
  CR.CR.Count(i, n, xs, DD.add(c, tl)):
  match n:
    case 0n:
      Unit{}
    case 1n+np:
      (hh, ht) = hc
      +hm : {CR.CR.mem(i, c <> tl) == CR.CR.mem(i, DD.add(c, tl)) : Bool} =
        DD.mem_cons_add(i, c, tl)
      +hh2 : {CS.CS.nth(xs, i)
              == Bool.to_u32(CR.CR.mem(i, DD.add(c, tl))) : U32} =
        Equal.trans(U32, CS.CS.nth(xs, i),
          Bool.to_u32(CR.CR.mem(i, c <> tl)),
          Bool.to_u32(CR.CR.mem(i, DD.add(c, tl))), hh,
          Equal.cong(Bool, U32, b => Bool.to_u32(b),
            CR.CR.mem(i, c <> tl), CR.CR.mem(i, DD.add(c, tl)), hm))
      (hh2, DD.count_cons_add(np, Nat.add(1n, i), xs, c, tl, ht))

# ---------------------------------------------------------------------------
# The clear cursor's list: `ndrop j tl` starts with the code at position j
# ---------------------------------------------------------------------------

# For `j < len tl`, the dropped prefix peels off exactly its next code:
# `ndrop j tl = nth(tl,j) <> ndrop (1+j) tl`.  The clear pass advances the
# cursor by one and removes that code from the count region.
def DD.ndrop_cons(+j: Nat, +tl: +List<Nat>,
    +h: {Nat.is_lt(j, CR.CR.nlen(tl)) == True{} : Bool}) ->
  {CR.CR.ndrop(j, tl)
   == CR.CR.nnth(tl, j) <> CR.CR.ndrop(Nat.add(1n, j), tl) : +List<Nat>}:
  match j:
    case 0n:
      match tl:
        case Nil{}:
          Empty.absurd(
            {CR.CR.ndrop(0n, Nil{})
             == CR.CR.nnth(Nil{}, 0n) <> CR.CR.ndrop(1n, Nil{}) : +List<Nat>},
            NatProof.Nat.not_lt_zero(0n, h))
        case Con{x, rest}:
          {==}
    case 1n+p:
      match tl:
        case Nil{}:
          Empty.absurd(
            {CR.CR.ndrop(1n+p, Nil{})
             == CR.CR.nnth(Nil{}, 1n+p)
                <> CR.CR.ndrop(Nat.add(1n, 1n+p), Nil{}) : +List<Nat>},
            NatProof.Nat.not_lt_zero(1n+p, h))
        case Con{x, rest}:
          DD.ndrop_cons(p, rest, h)

# The code at the clear cursor is absent from the rest of the touched list.
def DD.ndrop_self_absent(+j: Nat, +tl: +List<Nat>,
    +hd: {DD.distinctB(tl) == True{} : Bool},
    +h: {Nat.is_lt(j, CR.CR.nlen(tl)) == True{} : Bool}) ->
  {CR.CR.mem(CR.CR.nnth(tl, j), CR.CR.ndrop(Nat.add(1n, j), tl))
   == False{} : Bool}:
  match j:
    case 0n:
      match tl:
        case Nil{}:
          Empty.absurd(
            {CR.CR.mem(0n, CR.CR.ndrop(1n, Nil{})) == False{} : Bool},
            NatProof.Nat.not_lt_zero(0n, h))
        case Con{x, rest}:
          DD.distinctB_head(x, rest, hd)
    case 1n+p:
      match tl:
        case Nil{}:
          Empty.absurd(
            {CR.CR.mem(0n, CR.CR.ndrop(Nat.add(1n, 1n+p), Nil{}))
             == False{} : Bool},
            NatProof.Nat.not_lt_zero(1n+p, h))
        case Con{x, rest}:
          +ht : {DD.distinctB(rest) == True{} : Bool} =
            DD.distinctB_tail(x, rest, hd)
          DD.ndrop_self_absent(p, rest, ht, h)

# Clearing the cursor's code from `ndrop j tl` is exactly the next drop: this
# is the clear pass's ghost step, in the form `CR.count_clear` produces.
def DD.clear_ndrop(+j: Nat, +tl: +List<Nat>,
    +hd: {DD.distinctB(tl) == True{} : Bool},
    +h: {Nat.is_lt(j, CR.CR.nlen(tl)) == True{} : Bool}) ->
  {CR.CR.rem_all(CR.CR.nnth(tl, j), CR.CR.ndrop(j, tl))
   == CR.CR.ndrop(Nat.add(1n, j), tl) : +List<Nat>}:
  +e : {CR.CR.ndrop(j, tl)
        == CR.CR.nnth(tl, j) <> CR.CR.ndrop(Nat.add(1n, j), tl)
        : +List<Nat>} = DD.ndrop_cons(j, tl, h)
  +ha : {CR.CR.mem(CR.CR.nnth(tl, j), CR.CR.ndrop(Nat.add(1n, j), tl))
         == False{} : Bool} = DD.ndrop_self_absent(j, tl, hd, h)
  Equal.trans(+List<Nat>, CR.CR.rem_all(CR.CR.nnth(tl, j), CR.CR.ndrop(j, tl)),
    CR.CR.rem_all(CR.CR.nnth(tl, j),
      CR.CR.nnth(tl, j) <> CR.CR.ndrop(Nat.add(1n, j), tl)),
    CR.CR.ndrop(Nat.add(1n, j), tl),
    Equal.cong(+List<Nat>, +List<Nat>,
      z => CR.CR.rem_all(CR.CR.nnth(tl, j), z),
      CR.CR.ndrop(j, tl),
      CR.CR.nnth(tl, j) <> CR.CR.ndrop(Nat.add(1n, j), tl), e),
    CR.CR.rem_all_head_cons(CR.CR.nnth(tl, j),
      CR.CR.ndrop(Nat.add(1n, j), tl), ha))

# --------------------------------------------- the duplicate branch of a mark -
#
# When the code is already in the ghost list, adding it again changes no
# membership: `mem(x, c <> tl) = mem(x, tl)`.  This is the branch-explicit
# counterpart of `add` (whose Bool argument is stuck for a symbolic `mem`), so
# the machine's own first-occurrence flag can drive the proof.
def DD.is_eq_false_of_mem_ne(+x: Nat, +c: Nat, +tl: +List<Nat>,
    hx: {CR.CR.mem(x, tl) == False{} : Bool},
    hc: {CR.CR.mem(c, tl) == True{} : Bool}, d: Bool,
    +hd: {d == Nat.is_eq(x, c) : Bool}) -> {d == False{} : Bool}:
  match d:
    case True{}:
      +hex : {x == c : Nat} =
        NatProof.NatPrf.is_eq_true(x, c,
          Equal.sym(Bool, True{}, Nat.is_eq(x, c), hd))
      +hmx : {CR.CR.mem(x, tl) == True{} : Bool} =
        Equal.trans(Bool, CR.CR.mem(x, tl), CR.CR.mem(c, tl), True{},
          Equal.cong(Nat, Bool, z => CR.CR.mem(z, tl), x, c, hex), hc)
      +hcontra : {True{} == False{} : Bool} =
        Equal.trans(Bool, True{}, CR.CR.mem(x, tl), False{},
          Equal.sym(Bool, CR.CR.mem(x, tl), True{}, hmx), hx)
      Empty.absurd({d == False{} : Bool}, Logic.Proof.true_ne_false(hcontra))
    case False{}:
      {==}

def DD.mem_cons_true_go(+x: Nat, +c: Nat, +tl: +List<Nat>, d: Bool,
    +hd: {d == Nat.is_eq(x, c) : Bool}, b: Bool,
    +hb: {b == CR.CR.mem(x, tl) : Bool},
    +hc: {CR.CR.mem(c, tl) == True{} : Bool}) ->
  {CR.CR.mem(x, c <> tl) == CR.CR.mem(x, tl) : Bool}:
  match b:
    case True{}:
      +e0 : {CR.CR.mem(x, c <> tl)
             == Bool.or(d, CR.CR.mem(x, tl)) : Bool} =
        Equal.cong(Bool, Bool, z => Bool.or(z, CR.CR.mem(x, tl)),
          Nat.is_eq(x, c), d, Equal.sym(Bool, d, Nat.is_eq(x, c), hd))
      +h1 : {Bool.or(d, CR.CR.mem(x, tl)) == Bool.or(d, True{}) : Bool} =
        Equal.cong(Bool, Bool, z => Bool.or(d, z), CR.CR.mem(x, tl), True{},
          Equal.sym(Bool, True{}, CR.CR.mem(x, tl), hb))
      +h2 : {Bool.or(d, True{}) == True{} : Bool} = CR.CR.or_true(d)
      +h3 : {Bool.or(d, CR.CR.mem(x, tl)) == True{} : Bool} =
        Equal.trans(Bool, Bool.or(d, CR.CR.mem(x, tl)), Bool.or(d, True{}),
          True{}, h1, h2)
      Equal.trans(Bool, CR.CR.mem(x, c <> tl),
        Bool.or(d, CR.CR.mem(x, tl)), CR.CR.mem(x, tl), e0,
        Equal.trans(Bool, Bool.or(d, CR.CR.mem(x, tl)), True{},
          CR.CR.mem(x, tl), h3, hb))
    case False{}:
      +e0 : {CR.CR.mem(x, c <> tl)
             == Bool.or(d, CR.CR.mem(x, tl)) : Bool} =
        Equal.cong(Bool, Bool, z => Bool.or(z, CR.CR.mem(x, tl)),
          Nat.is_eq(x, c), d, Equal.sym(Bool, d, Nat.is_eq(x, c), hd))
      +hx : {CR.CR.mem(x, tl) == False{} : Bool} =
        Equal.sym(Bool, False{}, CR.CR.mem(x, tl), hb)
      +hd2 : {d == False{} : Bool} =
        DD.is_eq_false_of_mem_ne(x, c, tl, hx, hc, d, hd)
      +h1 : {Bool.or(d, CR.CR.mem(x, tl)) == Bool.or(False{}, False{}) : Bool} =
        Equal.trans(Bool, Bool.or(d, CR.CR.mem(x, tl)),
          Bool.or(False{}, CR.CR.mem(x, tl)), Bool.or(False{}, False{}),
          Equal.cong(Bool, Bool, z => Bool.or(z, CR.CR.mem(x, tl)), d, False{},
            hd2),
          Equal.cong(Bool, Bool, z => Bool.or(False{}, z), CR.CR.mem(x, tl),
            False{}, hx))
      +h2 : {Bool.or(False{}, False{}) == False{} : Bool} = {==}
      Equal.trans(Bool, CR.CR.mem(x, c <> tl),
        Bool.or(d, CR.CR.mem(x, tl)), CR.CR.mem(x, tl), e0,
        Equal.trans(Bool, Bool.or(d, CR.CR.mem(x, tl)), False{},
          CR.CR.mem(x, tl), h1, Equal.trans(Bool, Bool.or(False{}, False{}),
            False{}, CR.CR.mem(x, tl), h2,
            Equal.sym(Bool, CR.CR.mem(x, tl), False{}, hx))))

def DD.mem_cons_true(+x: Nat, +c: Nat, +tl: +List<Nat>,
    +hc: {CR.CR.mem(c, tl) == True{} : Bool}) ->
  {CR.CR.mem(x, c <> tl) == CR.CR.mem(x, tl) : Bool}:
  DD.mem_cons_true_go(x, c, tl, Nat.is_eq(x, c), {==}, CR.CR.mem(x, tl), {==},
    hc)

# The count region after a duplicate mark: `Count(..., c<>tl)` is
# `Count(..., tl)`, cell by cell.
def DD.count_cons_true(+n: Nat, +i: Nat, xs: +List<U32>, +c: Nat,
    +tl: +List<Nat>, +hc: {CR.CR.mem(c, tl) == True{} : Bool},
    h: CR.CR.Count(i, n, xs, c <> tl)) -> CR.CR.Count(i, n, xs, tl):
  match n:
    case 0n:
      Unit{}
    case 1n+np:
      (hhead, htail) = h
      +hm : {CR.CR.mem(i, c <> tl) == CR.CR.mem(i, tl) : Bool} =
        DD.mem_cons_true(i, c, tl, hc)
      +hh : {Bool.to_u32(CR.CR.mem(i, c <> tl))
             == Bool.to_u32(CR.CR.mem(i, tl)) : U32} =
        Equal.cong(Bool, U32, b => Bool.to_u32(b), CR.CR.mem(i, c <> tl),
          CR.CR.mem(i, tl), hm)
      (Equal.trans(U32, CS.CS.nth(xs, i), Bool.to_u32(CR.CR.mem(i, c <> tl)),
         Bool.to_u32(CR.CR.mem(i, tl)), hhead, hh),
       DD.count_cons_true(np, Nat.add(1n, i), xs, c, tl, hc, htail))

# The same for the first-occurrence branch: `add` really appends, so the
# existing `add_false` equation moves the region.
def DD.count_add_snoc(+n: Nat, +i: Nat, xs: +List<U32>, +c: Nat,
    +tl: +List<Nat>, +hm: {CR.CR.mem(c, tl) == False{} : Bool},
    h: CR.CR.Count(i, n, xs, DD.add(c, tl))) ->
  CR.CR.Count(i, n, xs, CR.CR.snoc(c, tl)):
  CR.CR.count_eq(n, i, xs, DD.add(c, tl), CR.CR.snoc(c, tl),
    DD.add_false(c, tl, hm), h)

# ---------------------------------------------------------------------------
# The processed-code list `nl` and the first-occurrence list `tl`
# ---------------------------------------------------------------------------
#
# The loop carries the codes it has processed as an ordered list `nl`
# (`nl = take(ni, selN)`) and the touched list as the first-occurrence pass
# (`tl = pass(ni, 0, Nil, selN)`).  The two lemmas below are what the loop
# needs: the machine appends the current code to `tl` exactly as `pass` does,
# and the machine's first-occurrence flag `mem(c, tl)` is `mem(c, nl)`.
# Keeping `nl` is what supplies the final `nlen(dedup selN) = nlen tl` through
# the existing `CNL` counter lemma, with no `dedup`-length induction.

# `add` on a present code does not change the list.
def DD.add_true_go(b: Bool, +c: Nat, +tl: +List<Nat>,
    +hb: {b == CR.CR.mem(c, tl) : Bool},
    +h: {b == True{} : Bool}) ->
  {DD.add_go(b, c, tl, hb) == tl : +List<Nat>}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({DD.add_go(False{}, c, tl, hb) == tl : +List<Nat>},
        Logic.Proof.false_ne_true(h))

def DD.add_true(+c: Nat, +tl: +List<Nat>,
    +h: {CR.CR.mem(c, tl) == True{} : Bool}) ->
  {DD.add(c, tl) == tl : +List<Nat>}:
  DD.add_true_go(CR.CR.mem(c, tl), c, tl, {==}, h)

# Prefix of `n` elements (in order), and dropping `i` elements.
def DD.take(+n: Nat, +xs: +List<Nat>) -> +List<Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      match xs:
        case Nil{}:
          Nil{}
        case Con{x, rest}:
          x <> DD.take(p, rest)

def DD.ddrop(+i: Nat, +xs: +List<Nat>) -> +List<Nat>:
  match i:
    case 0n:
      xs
    case 1n+p:
      match xs:
        case Nil{}:
          Nil{}
        case Con{_, rest}:
          DD.ddrop(p, rest)

# The first `n` codes from position `i`.
def DD.slice(+n: Nat, +i: Nat, +xs: +List<Nat>) -> +List<Nat>:
  DD.take(n, DD.ddrop(i, xs))

# Dropping one code from a non-empty list.
def DD.ddrop_cons(+i: Nat, +xs: +List<Nat>,
    +h: {Nat.is_lt(i, CR.CR.nlen(xs)) == True{} : Bool}) ->
  {DD.ddrop(i, xs)
   == CR.CR.nnth(xs, i) <> DD.ddrop(1n+i, xs) : +List<Nat>}:
  match i:
    case 0n:
      match xs:
        case Nil{}:
          Empty.absurd(
            {DD.ddrop(0n, Nil{})
             == CR.CR.nnth(Nil{}, 0n) <> DD.ddrop(1n+0n, Nil{})
             : +List<Nat>},
            NatProof.Nat.not_lt_zero(0n, h))
        case Con{x, rest}:
          {==}
    case 1n+p:
      match xs:
        case Nil{}:
          Empty.absurd(
            {DD.ddrop(1n+p, Nil{})
             == CR.CR.nnth(Nil{}, 1n+p) <> DD.ddrop(1n+(1n+p), Nil{})
             : +List<Nat>},
            NatProof.Nat.not_lt_zero(1n+p, h))
        case Con{x, rest}:
          DD.ddrop_cons(p, rest, h)

# `take` of the full list is the list.
def DD.take_nlen(+xs: +List<Nat>) ->
  {DD.take(CR.CR.nlen(xs), xs) == xs : +List<Nat>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(+List<Nat>, +List<Nat>, z => x <> z,
        DD.take(CR.CR.nlen(rest), rest), rest, DD.take_nlen(rest))

# `take` grows by appending the next code, in first-occurrence order.
def DD.take_snoc(+n: Nat, +xs: +List<Nat>,
    +h: {Nat.is_lt(n, CR.CR.nlen(xs)) == True{} : Bool}) ->
  {DD.take(1n+n, xs)
   == CR.CR.snoc(CR.CR.nnth(xs, n), DD.take(n, xs)) : +List<Nat>}:
  match n:
    case 0n:
      match xs:
        case Nil{}:
          Empty.absurd(
            {DD.take(1n+0n, Nil{})
             == CR.CR.snoc(CR.CR.nnth(Nil{}, 0n), DD.take(0n, Nil{}))
             : +List<Nat>},
            NatProof.Nat.not_lt_zero(0n, h))
        case Con{x, rest}:
          {==}
    case 1n+p:
      match xs:
        case Nil{}:
          Empty.absurd(
            {DD.take(1n+(1n+p), Nil{})
             == CR.CR.snoc(CR.CR.nnth(Nil{}, 1n+p),
                  DD.take(1n+p, Nil{})) : +List<Nat>},
            NatProof.Nat.not_lt_zero(1n+p, h))
        case Con{x, rest}:
          +ih : {DD.take(1n+p, rest)
                 == CR.CR.snoc(CR.CR.nnth(rest, p), DD.take(p, rest))
                 : +List<Nat>} =
            DD.take_snoc(p, rest, h)
          Equal.cong(+List<Nat>, +List<Nat>, z => x <> z,
            DD.take(1n+p, rest),
            CR.CR.snoc(CR.CR.nnth(rest, p), DD.take(p, rest)), ih)

# The machine's phase-3 append is the next `pass` step.
def DD.pass_step(+n: Nat, +i: Nat, +tl: +List<Nat>, +codes: +List<Nat>) ->
  {DD.pass(1n+n, i, tl, codes)
   == DD.add(CR.CR.nnth(codes, Nat.add(i, n)),
        DD.pass(n, i, tl, codes)) : +List<Nat>}:
  match n:
    case 0n:
      +e : {DD.pass(1n+0n, i, tl, codes)
            == DD.add(CR.CR.nnth(codes, i), tl) : +List<Nat>} = {==}
      Equal.trans(+List<Nat>, DD.pass(1n+0n, i, tl, codes),
        DD.add(CR.CR.nnth(codes, i), tl),
        DD.add(CR.CR.nnth(codes, Nat.add(i, 0n)), DD.pass(0n, i, tl, codes)),
        e,
        Equal.cong(Nat, +List<Nat>,
          z => DD.add(CR.CR.nnth(codes, z), DD.pass(0n, i, tl, codes)),
          i, Nat.add(i, 0n),
          Equal.sym(Nat, Nat.add(i, 0n), i,
            NatProof.NatPrf.add_zero(i))))
    case 1n+p:
      +ih : {DD.pass(1n+p, 1n+i,
                DD.add(CR.CR.nnth(codes, i), tl), codes)
             == DD.add(CR.CR.nnth(codes, Nat.add(1n+i, p)),
                  DD.pass(p, 1n+i,
                    DD.add(CR.CR.nnth(codes, i), tl), codes))
             : +List<Nat>} =
        DD.pass_step(p, 1n+i, DD.add(CR.CR.nnth(codes, i), tl), codes)
      +e3 : {Nat.add(Nat.add(i, p), 1n) == Nat.add(i, 1n+p) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(i, p), 1n),
          Nat.add(i, Nat.add(p, 1n)), Nat.add(i, 1n+p),
          NatProof.NatPrf.add_assoc(i, p, 1n),
          Equal.cong(Nat, Nat, z => Nat.add(i, z),
            Nat.add(p, 1n), 1n+p, NatProof.NatPrf.add_comm(p, 1n)))
      +eidx : {Nat.add(1n+i, p) == Nat.add(i, 1n+p) : Nat} =
        Equal.trans(Nat, Nat.add(1n+i, p),
          Nat.add(1n, Nat.add(i, p)), Nat.add(i, 1n+p),
          NatProof.NatPrf.add_assoc(1n, i, p),
          Equal.trans(Nat, Nat.add(1n, Nat.add(i, p)),
            Nat.add(Nat.add(i, p), 1n), Nat.add(i, 1n+p),
            NatProof.NatPrf.add_comm(1n, Nat.add(i, p)), e3))
      Equal.trans(+List<Nat>,
        DD.pass(1n+(1n+p), i, tl, codes),
        DD.add(CR.CR.nnth(codes, Nat.add(1n+i, p)),
          DD.pass(p, 1n+i, DD.add(CR.CR.nnth(codes, i), tl), codes)),
        DD.add(CR.CR.nnth(codes, Nat.add(i, 1n+p)),
          DD.pass(1n+p, i, tl, codes)),
        ih,
        Equal.cong(Nat, +List<Nat>,
          z => DD.add(CR.CR.nnth(codes, z), DD.pass(1n+p, i, tl, codes)),
          Nat.add(1n+i, p), Nat.add(i, 1n+p), eidx))


# The pure first-occurrence pass on a list, with an accumulator.  The loop
# invariant uses this form (`passL(take(ni, selN), Nil)`) rather than the
# index-driven `pass`: updating it at phase 3 is `passL_snoc`, a structural
# list induction with no index arithmetic and no function-valued hypothesis.
def DD.passL(+xs: +List<Nat>, +tl: +List<Nat>) -> +List<Nat>:
  match xs:
    case Nil{}:
      tl
    case Con{x, rest}:
      DD.passL(rest, DD.add(x, tl))

# Appending one code is one `add` at the end.
def DD.passL_snoc(+c: Nat, +prefix: +List<Nat>, +tl: +List<Nat>) ->
  {DD.passL(CR.CR.snoc(c, prefix), tl)
   == DD.add(c, DD.passL(prefix, tl)) : +List<Nat>}:
  match prefix:
    case Nil{}:
      {==}
    case Con{x, rest}:
      +ih : {DD.passL(CR.CR.snoc(c, rest), DD.add(x, tl))
             == DD.add(c, DD.passL(rest, DD.add(x, tl))) : +List<Nat>} =
        DD.passL_snoc(c, rest, DD.add(x, tl))
      ih

# Membership: the accumulator plus the list that was consumed.
def DD.passL_mem(+x: Nat, +xs: +List<Nat>, +tl: +List<Nat>) ->
  {CR.CR.mem(x, DD.passL(xs, tl))
   == Bool.or(CR.CR.mem(x, tl), CR.CR.mem(x, xs)) : Bool}:
  match xs:
    case Nil{}:
      +e : {Bool.or(CR.CR.mem(x, tl), False{}) == CR.CR.mem(x, tl) : Bool} =
        DD.or_false_r(CR.CR.mem(x, tl))
      Equal.sym(Bool, Bool.or(CR.CR.mem(x, tl), CR.CR.mem(x, Nil{})),
        CR.CR.mem(x, tl), e)
    case Con{y, rest}:
      +ih : {CR.CR.mem(x, DD.passL(rest, DD.add(y, tl)))
             == Bool.or(CR.CR.mem(x, DD.add(y, tl)),
                  CR.CR.mem(x, rest)) : Bool} =
        DD.passL_mem(x, rest, DD.add(y, tl))
      +hm : {CR.CR.mem(x, DD.add(y, tl))
             == Bool.or(Nat.is_eq(x, y), CR.CR.mem(x, tl)) : Bool} =
        DD.mem_add(x, y, tl)
      +e1 : {Bool.or(CR.CR.mem(x, DD.add(y, tl)), CR.CR.mem(x, rest))
             == Bool.or(Bool.or(Nat.is_eq(x, y), CR.CR.mem(x, tl)),
                  CR.CR.mem(x, rest)) : Bool} =
        Equal.cong(Bool, Bool, z => Bool.or(z, CR.CR.mem(x, rest)),
          CR.CR.mem(x, DD.add(y, tl)),
          Bool.or(Nat.is_eq(x, y), CR.CR.mem(x, tl)), hm)
      +e2 : {Bool.or(Bool.or(Nat.is_eq(x, y), CR.CR.mem(x, tl)),
                  CR.CR.mem(x, rest))
             == Bool.or(CR.CR.mem(x, tl),
                  Bool.or(Nat.is_eq(x, y), CR.CR.mem(x, rest))) : Bool} =
        Equal.trans(Bool,
          Bool.or(Bool.or(Nat.is_eq(x, y), CR.CR.mem(x, tl)),
            CR.CR.mem(x, rest)),
          Bool.or(Nat.is_eq(x, y), Bool.or(CR.CR.mem(x, tl),
            CR.CR.mem(x, rest))),
          Bool.or(CR.CR.mem(x, tl),
            Bool.or(Nat.is_eq(x, y), CR.CR.mem(x, rest))),
          DD.or_assoc(Nat.is_eq(x, y), CR.CR.mem(x, tl), CR.CR.mem(x, rest)),
          DD.or_swap(Nat.is_eq(x, y), CR.CR.mem(x, tl), CR.CR.mem(x, rest)))
      Equal.trans(Bool, CR.CR.mem(x, DD.passL(y <> rest, tl)),
        Bool.or(CR.CR.mem(x, DD.add(y, tl)), CR.CR.mem(x, rest)),
        Bool.or(CR.CR.mem(x, tl), CR.CR.mem(x, y <> rest)),
        ih, Equal.trans(Bool,
          Bool.or(CR.CR.mem(x, DD.add(y, tl)), CR.CR.mem(x, rest)),
          Bool.or(Bool.or(Nat.is_eq(x, y), CR.CR.mem(x, tl)),
            CR.CR.mem(x, rest)),
          Bool.or(CR.CR.mem(x, tl), CR.CR.mem(x, y <> rest)),
          e1, e2))

# The structural first-occurrence pass preserves distinctness: starting from a
# duplicate-free accumulator, every appended code is new to it.
def DD.passL_distinct(+xs: +List<Nat>, +tl: +List<Nat>,
    +h: {DD.distinctB(tl) == True{} : Bool}) ->
  {DD.distinctB(DD.passL(xs, tl)) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{x, rest}:
      +h2 : {DD.distinctB(DD.add(x, tl)) == True{} : Bool} =
        DD.add_distinct(x, tl, h)
      DD.passL_distinct(rest, DD.add(x, tl), h2)
