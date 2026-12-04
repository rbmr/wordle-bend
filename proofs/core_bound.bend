# The touched-region capacity bound for the count machine.
#
# The machine appends a response code to the touched list at cell `256 + t`
# and must not reach the packed table (cells from 768 on).  Every code is a
# byte below 256, so a duplicate-free touched list holds at most 256 codes;
# `nlen tl <= 256` gives `256 + nlen tl <= 512 < 768`, which is the bound the
# region lemmas need (`CMm.write_touch_region` takes it as `htle`).
#
# `AllLt(xs, b)` is the CodeSmall-style side condition: every element of the
# ghost list is below `b`.  It is `Data`, so a proof of it can be reused, and
# it is preserved by the machine's append (`allLt_snoc`) because the appended
# code is a table byte whose small bound is a conjunct of `DC.TblAt`.
#
# `nlen_le` is the pigeonhole: a duplicate-free list of naturals below `b` has
# at most `b` elements.  It is proved by induction on `b`, splitting on whether
# `b-1` occurs in the list.
import Base
import ./core_list.bend as CS
import ./core_nat.bend as CN
import ./core_natlist.bend as CNL
import ./core_region.bend as CR
import ./core_distinct.bend as DD
import ./nat.bend as NatProof
import ./logic.bend as Logic

# Every element of the list is strictly below `b`.
def BD.AllLt(+xs: +List<Nat>, +b: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      +Sigma<{Nat.is_lt(x, b) == True{} : Bool}, _ => BD.AllLt(rest, b)>

def BD.allLt_head(+x: Nat, +rest: +List<Nat>, +b: Nat,
    h: BD.AllLt(x <> rest, b)) -> {Nat.is_lt(x, b) == True{} : Bool}:
  (hh, _) = h
  hh

def BD.allLt_tail(+x: Nat, +rest: +List<Nat>, +b: Nat,
    h: BD.AllLt(x <> rest, b)) -> BD.AllLt(rest, b):
  (_, ht) = h
  ht

# The machine's append: one more code below `b` keeps `AllLt`.
def BD.allLt_snoc(+c: Nat, +xs: +List<Nat>, +b: Nat,
    h: BD.AllLt(xs, b),
    +hc: {Nat.is_lt(c, b) == True{} : Bool}) -> BD.AllLt(CR.CR.snoc(c, xs), b):
  match xs:
    case Nil{}:
      (hc, Unit{})
    case Con{x, rest}:
      (hh, ht) = h
      (hh, BD.allLt_snoc(c, rest, b, ht, hc))

# `a <= b` with `a != b` is `a < b`.  (`Nat.cmp` replaces `<=` by `<` once the
# equality has been excluded.)
def BD.lt_of_le_ne(a: Nat, b: Nat,
    hle: {Nat.is_le(a, b) == True{} : Bool},
    hne: {Nat.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        Logic.Proof.true_ne_false(hne))
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_lt(1n+ap, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(hle))
    case 1n+ap 1n+bp:
      BD.lt_of_le_ne(ap, bp, hle, hne)

# The head of a list that does not contain `b` is not equal to `b`.
def BD.is_eq_false_of_mem_false(+b: Nat, +y: Nat, +rest: +List<Nat>,
    +h: {CR.CR.mem(b, y <> rest) == False{} : Bool}) ->
  {Nat.is_eq(y, b) == False{} : Bool}:
  +hl : {Nat.is_eq(b, y) == False{} : Bool} =
    CR.CR.or_false_l(Nat.is_eq(b, y), CR.CR.mem(b, rest), h)
  CNL.CNL.is_eq_sym_false(b, y, hl)

# `AllLt(xs, 1+p)` and `p` absent from `xs` give `AllLt(xs, p)`.
def BD.allLt_of_mem_false(+p: Nat, +xs: +List<Nat>,
    +h: BD.AllLt(xs, 1n+p),
    +hm: {CR.CR.mem(p, xs) == False{} : Bool}) -> BD.AllLt(xs, p):
  match xs:
    case Nil{}:
      Unit{}
    case Con{y, rest}:
      +hy : {Nat.is_lt(y, 1n+p) == True{} : Bool} =
        BD.allLt_head(y, rest, 1n+p, h)
      ht = BD.allLt_tail(y, rest, 1n+p, h)
      +hne : {Nat.is_eq(y, p) == False{} : Bool} =
        BD.is_eq_false_of_mem_false(p, y, rest, hm)
      +hle : {Nat.is_le(y, p) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt_succ(y, p, hy)
      +hlt : {Nat.is_lt(y, p) == True{} : Bool} = BD.lt_of_le_ne(y, p, hle, hne)
      +hm2 : {CR.CR.mem(p, rest) == False{} : Bool} =
        CR.CR.or_false_r(Nat.is_eq(p, y), CR.CR.mem(p, rest), hm)
      (hlt, BD.allLt_of_mem_false(p, rest, ht, hm2))

# Removing `p` from a list below `1+p` leaves a list below `p`.
def BD.allLt_rem_step(b: Bool, +p: Nat, +y: Nat, +rest: +List<Nat>,
    +hb: {b == Nat.is_eq(p, y) : Bool},
    +hy: {Nat.is_lt(y, 1n+p) == True{} : Bool},
    hr: BD.AllLt(CR.CR.rem_all(p, rest), p)) ->
  BD.AllLt(CR.CR.rem_cons(b, y, CR.CR.rem_all(p, rest)), p):
  match b:
    case True{}:
      hr
    case False{}:
      +hl : {Nat.is_eq(p, y) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_eq(p, y), hb)
      +hne : {Nat.is_eq(y, p) == False{} : Bool} = CNL.CNL.is_eq_sym_false(p, y, hl)
      +hle : {Nat.is_le(y, p) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt_succ(y, p, hy)
      +hlt : {Nat.is_lt(y, p) == True{} : Bool} = BD.lt_of_le_ne(y, p, hle, hne)
      (hlt, hr)

def BD.allLt_rem_all_self(+p: Nat, +xs: +List<Nat>,
    +h: BD.AllLt(xs, 1n+p)) -> BD.AllLt(CR.CR.rem_all(p, xs), p):
  match xs:
    case Nil{}:
      Unit{}
    case Con{y, rest}:
      +hy : {Nat.is_lt(y, 1n+p) == True{} : Bool} =
        BD.allLt_head(y, rest, 1n+p, h)
      +ht : BD.AllLt(rest, 1n+p) = BD.allLt_tail(y, rest, 1n+p, h)
      BD.allLt_rem_step(Nat.is_eq(p, y), p, y, rest, {==}, hy,
        BD.allLt_rem_all_self(p, rest, ht))

# Removing codes keeps a duplicate-free list duplicate-free.
def BD.distinct_rem_go(b: Bool, +c: Nat, +y: Nat, +rest: +List<Nat>,
    +hb: {b == Nat.is_eq(c, y) : Bool},
    +hy: {CR.CR.mem(y, rest) == False{} : Bool},
    hrr: {DD.DD.distinctB(CR.CR.rem_all(c, rest)) == True{} : Bool}) ->
  {DD.DD.distinctB(CR.CR.rem_cons(b, y, CR.CR.rem_all(c, rest))) == True{} : Bool}:
  match b:
    case True{}:
      hrr
    case False{}:
      +hl : {Nat.is_eq(c, y) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_eq(c, y), hb)
      +hne : {Nat.is_eq(y, c) == False{} : Bool} = CNL.CNL.is_eq_sym_false(c, y, hl)
      +hm : {CR.CR.mem(y, CR.CR.rem_all(c, rest)) == CR.CR.mem(y, rest) : Bool} =
        CR.CR.mem_rem_all_ne(y, c, rest, hne)
      +hm2 : {CR.CR.mem(y, CR.CR.rem_all(c, rest)) == False{} : Bool} =
        Equal.trans(Bool, CR.CR.mem(y, CR.CR.rem_all(c, rest)), CR.CR.mem(y, rest),
          False{}, hm, hy)
      Logic.Proof.and_intro(Bool.not(CR.CR.mem(y, CR.CR.rem_all(c, rest))),
        DD.DD.distinctB(CR.CR.rem_all(c, rest)),
        DD.DD.not_of_false(CR.CR.mem(y, CR.CR.rem_all(c, rest)), hm2), hrr)

def BD.distinct_rem_all(+c: Nat, +xs: +List<Nat>,
    +h: {DD.DD.distinctB(xs) == True{} : Bool}) ->
  {DD.DD.distinctB(CR.CR.rem_all(c, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      +hy : {CR.CR.mem(y, rest) == False{} : Bool} = DD.DD.distinctB_head(y, rest, h)
      +hr : {DD.DD.distinctB(rest) == True{} : Bool} = DD.DD.distinctB_tail(y, rest, h)
      BD.distinct_rem_go(Nat.is_eq(c, y), c, y, rest, {==}, hy,
        BD.distinct_rem_all(c, rest, hr))

# ------------------------------------------- how often a code occurs ---
#
# `rem_all` removes every copy of a code, so the length identity is
# `nlen xs = nlen(rem_all(c,xs)) + copies(c,xs)`; a duplicate-free list has
# `copies <= 1`, which turns a member into exactly one removed element.  Both
# statements are proved with an *unconditional* recursive call (the branch on
# `Nat.is_eq` happens in a non-recursive helper), which is what keeps them
# inside Bend's no-mutual-recursion rule.

def BD.b01(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

def BD.copies_go(b: Bool, +r: Nat) -> Nat:
  match b:
    case True{}:
      Nat.add(1n, r)
    case False{}:
      r

def BD.copies(+c: Nat, +xs: +List<Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{y, rest}:
      BD.copies_go(Nat.is_eq(c, y), BD.copies(c, rest))

def BD.copies_ok_go(b: Bool, +c0: Nat, +y0: Nat, +rest0: +List<Nat>,
    +m: Bool, +cr: Nat,
    +hb: {b == Nat.is_eq(c0, y0) : Bool},
    +hm: {m == Bool.or(b, CR.CR.mem(c0, rest0)) : Bool},
    +hr: {cr == BD.b01(CR.CR.mem(c0, rest0)) : Nat},
    +hh: {CR.CR.mem(y0, rest0) == False{} : Bool}) ->
  {BD.copies_go(b, cr) == BD.b01(m) : Nat}:
  match b:
    case True{}:
      +e1 : {m == True{} : Bool} =
        Equal.trans(Bool, m, Bool.or(True{}, CR.CR.mem(c0, rest0)), True{},
          hm, {==})
      +heq : {Nat.is_eq(c0, y0) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_eq(c0, y0), hb)
      +ecy : {c0 == y0 : Nat} = NatProof.NatPrf.is_eq_true(c0, y0, heq)
      +emr : {CR.CR.mem(c0, rest0) == CR.CR.mem(y0, rest0) : Bool} =
        Equal.cong(Nat, Bool, z => CR.CR.mem(z, rest0), c0, y0, ecy)
      +emf : {CR.CR.mem(c0, rest0) == False{} : Bool} =
        Equal.trans(Bool, CR.CR.mem(c0, rest0), CR.CR.mem(y0, rest0), False{},
          emr, hh)
      +ecr : {cr == 0n : Nat} =
        Equal.trans(Nat, cr, BD.b01(CR.CR.mem(c0, rest0)), 0n, hr,
          Equal.cong(Bool, Nat, z => BD.b01(z), CR.CR.mem(c0, rest0), False{},
            emf))
      +ez : {BD.copies_go(True{}, cr) == Nat.add(1n, 0n) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(1n, z), cr, 0n, ecr)
      +eone : {Nat.add(1n, 0n) == 1n : Nat} = NatProof.NatPrf.add_zero(1n)
      +etrue : {BD.b01(m) == 1n : Nat} =
        Equal.cong(Bool, Nat, z => BD.b01(z), m, True{}, e1)
      Equal.trans(Nat, BD.copies_go(True{}, cr), Nat.add(1n, 0n), BD.b01(m),
        ez, Equal.trans(Nat, Nat.add(1n, 0n), 1n, BD.b01(m), eone,
          Equal.sym(Nat, BD.b01(m), 1n, etrue)))
    case False{}:
      +e1 : {m == CR.CR.mem(c0, rest0) : Bool} =
        Equal.trans(Bool, m, Bool.or(False{}, CR.CR.mem(c0, rest0)),
          CR.CR.mem(c0, rest0), hm, {==})
      Equal.trans(Nat, BD.copies_go(False{}, cr), cr, BD.b01(m), {==},
        Equal.trans(Nat, cr, BD.b01(CR.CR.mem(c0, rest0)), BD.b01(m), hr,
          Equal.sym(Nat, BD.b01(m), BD.b01(CR.CR.mem(c0, rest0)),
            Equal.cong(Bool, Nat, z => BD.b01(z), m, CR.CR.mem(c0, rest0),
              e1))))

def BD.copies_ok(+c: Nat, +xs: +List<Nat>, +m: Bool,
    +hm: {m == CR.CR.mem(c, xs) : Bool},
    +hd: {DD.DD.distinctB(xs) == True{} : Bool}) ->
  {BD.copies(c, xs) == BD.b01(m) : Nat}:
  match xs:
    case Nil{}:
      +em : {m == False{} : Bool} = hm
      Equal.sym(Nat, BD.b01(m), 0n,
        Equal.cong(Bool, Nat, z => BD.b01(z), m, False{}, em))
    case Con{y, rest}:
      +hdh : {CR.CR.mem(y, rest) == False{} : Bool} = DD.DD.distinctB_head(y, rest, hd)
      +hdr : {DD.DD.distinctB(rest) == True{} : Bool} =
        DD.DD.distinctB_tail(y, rest, hd)
      +ih : {BD.copies(c, rest) == BD.b01(CR.CR.mem(c, rest)) : Nat} =
        BD.copies_ok(c, rest, CR.CR.mem(c, rest), {==}, hdr)
      +hmeq : {CR.CR.mem(c, y <> rest)
               == Bool.or(Nat.is_eq(c, y), CR.CR.mem(c, rest)) : Bool} = {==}
      +hm2 : {m == Bool.or(Nat.is_eq(c, y), CR.CR.mem(c, rest)) : Bool} =
        Equal.trans(Bool, m, CR.CR.mem(c, y <> rest),
          Bool.or(Nat.is_eq(c, y), CR.CR.mem(c, rest)), hm, hmeq)
      BD.copies_ok_go(Nat.is_eq(c, y), c, y, rest, m, BD.copies(c, rest),
        {==}, hm2, ih, hdh)

def BD.copies_one(+c: Nat, +xs: +List<Nat>,
    +hm: {CR.CR.mem(c, xs) == True{} : Bool},
    +hd: {DD.DD.distinctB(xs) == True{} : Bool}) ->
  {BD.copies(c, xs) == 1n : Nat}:
  +hok : {BD.copies(c, xs) == BD.b01(CR.CR.mem(c, xs)) : Nat} =
    BD.copies_ok(c, xs, CR.CR.mem(c, xs), {==}, hd)
  Equal.trans(Nat, BD.copies(c, xs), BD.b01(CR.CR.mem(c, xs)), 1n, hok,
    Equal.cong(Bool, Nat, z => BD.b01(z), CR.CR.mem(c, xs), True{}, hm))

# `nlen xs = nlen(rem_all c xs) + copies c xs`, with no distinctness needed.
def BD.nlen_rem_eq_go(b: Bool, +c: Nat, +y: Nat, +rest: +List<Nat>,
    +ih: {CR.CR.nlen(rest)
          == Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)), BD.copies(c, rest))
          : Nat}) ->
  {CR.CR.nlen(y <> rest)
   == Nat.add(CR.CR.nlen(CR.CR.rem_cons(b, y, CR.CR.rem_all(c, rest))),
        BD.copies_go(b, BD.copies(c, rest))) : Nat}:
  match b:
    case True{}:
      +e1 : {Nat.add(1n, CR.CR.nlen(rest))
             == Nat.add(1n, Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
                  BD.copies(c, rest))) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(1n, z), CR.CR.nlen(rest),
          Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)), BD.copies(c, rest)), ih)
      +e2 : {Nat.add(1n, Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
                  BD.copies(c, rest)))
             == Nat.add(Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(c, rest))),
                  BD.copies(c, rest)) : Nat} =
        Equal.sym(Nat,
          Nat.add(Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(c, rest))),
            BD.copies(c, rest)),
          Nat.add(1n, Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
            BD.copies(c, rest))),
          NatProof.NatPrf.add_assoc(1n, CR.CR.nlen(CR.CR.rem_all(c, rest)),
            BD.copies(c, rest)))
      +e3 : {Nat.add(Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(c, rest))),
                  BD.copies(c, rest))
             == Nat.add(Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)), 1n),
                  BD.copies(c, rest)) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(z, BD.copies(c, rest)),
          Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(c, rest))),
          Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)), 1n),
          NatProof.NatPrf.add_comm(1n, CR.CR.nlen(CR.CR.rem_all(c, rest))))
      +e4 : {Nat.add(Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)), 1n),
                  BD.copies(c, rest))
             == Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
                  Nat.add(1n, BD.copies(c, rest))) : Nat} =
        NatProof.NatPrf.add_assoc(CR.CR.nlen(CR.CR.rem_all(c, rest)), 1n,
          BD.copies(c, rest))
      Equal.trans(Nat, CR.CR.nlen(y <> rest), Nat.add(1n, CR.CR.nlen(rest)),
        Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
          Nat.add(1n, BD.copies(c, rest))),
        {==},
        Equal.trans(Nat, Nat.add(1n, CR.CR.nlen(rest)),
          Nat.add(1n, Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
            BD.copies(c, rest))),
          Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
            Nat.add(1n, BD.copies(c, rest))),
          e1, Equal.trans(Nat,
            Nat.add(1n, Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
              BD.copies(c, rest))),
            Nat.add(Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(c, rest))),
              BD.copies(c, rest)),
            Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
              Nat.add(1n, BD.copies(c, rest))),
            e2, Equal.trans(Nat,
              Nat.add(Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(c, rest))),
                BD.copies(c, rest)),
              Nat.add(Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)), 1n),
                BD.copies(c, rest)),
              Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
                Nat.add(1n, BD.copies(c, rest))),
              e3, e4))))
    case False{}:
      +e1 : {Nat.add(1n, CR.CR.nlen(rest))
             == Nat.add(1n, Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
                  BD.copies(c, rest))) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(1n, z), CR.CR.nlen(rest),
          Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)), BD.copies(c, rest)), ih)
      +e2 : {Nat.add(1n, Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
                  BD.copies(c, rest)))
             == Nat.add(Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(c, rest))),
                  BD.copies(c, rest)) : Nat} =
        Equal.sym(Nat,
          Nat.add(Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(c, rest))),
            BD.copies(c, rest)),
          Nat.add(1n, Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
            BD.copies(c, rest))),
          NatProof.NatPrf.add_assoc(1n, CR.CR.nlen(CR.CR.rem_all(c, rest)),
            BD.copies(c, rest)))
      Equal.trans(Nat, CR.CR.nlen(y <> rest), Nat.add(1n, CR.CR.nlen(rest)),
        Nat.add(Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(c, rest))),
          BD.copies(c, rest)), {==}, Equal.trans(Nat,
          Nat.add(1n, CR.CR.nlen(rest)),
          Nat.add(1n, Nat.add(CR.CR.nlen(CR.CR.rem_all(c, rest)),
            BD.copies(c, rest))),
          Nat.add(Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(c, rest))),
            BD.copies(c, rest)), e1, e2))

def BD.nlen_rem_eq(+c: Nat, +xs: +List<Nat>) ->
  {CR.CR.nlen(xs) == Nat.add(CR.CR.nlen(CR.CR.rem_all(c, xs)), BD.copies(c, xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      BD.nlen_rem_eq_go(Nat.is_eq(c, y), c, y, rest,
        BD.nlen_rem_eq(c, rest))

# A member of a duplicate-free list is removed exactly once.
def BD.nlen_rem_all_mem(+c: Nat, +xs: +List<Nat>,
    +hm: {CR.CR.mem(c, xs) == True{} : Bool},
    +hd: {DD.DD.distinctB(xs) == True{} : Bool}) ->
  {CR.CR.nlen(xs) == Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(c, xs))) : Nat}:
  +heq : {CR.CR.nlen(xs)
          == Nat.add(CR.CR.nlen(CR.CR.rem_all(c, xs)), BD.copies(c, xs)) : Nat} =
    BD.nlen_rem_eq(c, xs)
  +hc : {BD.copies(c, xs) == 1n : Nat} = BD.copies_one(c, xs, hm, hd)
  +eN : {CR.CR.nlen(xs)
         == Nat.add(CR.CR.nlen(CR.CR.rem_all(c, xs)), 1n) : Nat} =
    Equal.trans(Nat, CR.CR.nlen(xs),
      Nat.add(CR.CR.nlen(CR.CR.rem_all(c, xs)), BD.copies(c, xs)),
      Nat.add(CR.CR.nlen(CR.CR.rem_all(c, xs)), 1n),
      heq, Equal.cong(Nat, Nat, z => Nat.add(CR.CR.nlen(CR.CR.rem_all(c, xs)), z),
        BD.copies(c, xs), 1n, hc))
  Equal.trans(Nat, CR.CR.nlen(xs),
    Nat.add(CR.CR.nlen(CR.CR.rem_all(c, xs)), 1n),
    Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(c, xs))),
    eN, NatProof.NatPrf.add_comm(CR.CR.nlen(CR.CR.rem_all(c, xs)), 1n))

# --------------------------------------------------------- the pigeonhole ---
#
# A duplicate-free list of naturals below `b` has at most `b` elements.  The
# induction is on `b`; the step splits on whether `b-1` occurs.  Both branches
# recurse at `rem_all(p, xs)`, which is computed unconditionally, so the
# recursive call never sits under the Bool match (Bend has no mutual
# recursion and a helper cannot call the def it belongs to).

def BD.nlen_le_zero(+xs: +List<Nat>, h: BD.AllLt(xs, 0n)) ->
  {Nat.is_le(CR.CR.nlen(xs), 0n) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Empty.absurd(
        {Nat.is_le(CR.CR.nlen(x <> rest), 0n) == True{} : Bool},
        NatProof.Nat.not_lt_zero(x, BD.allLt_head(x, rest, 0n, h)))

# `nlen xs <= 1+p` from the IH at `rem_all(p,xs)` (<= p), the length identity
# `nlen xs = nlen(rem_all) + copies` and `copies = b01(mem p xs)`.
def BD.nlen_le_split(+p: Nat, +xs: +List<Nat>, +b: Bool,
    +hb: {b == CR.CR.mem(p, xs) : Bool},
    +ih: {Nat.is_le(CR.CR.nlen(CR.CR.rem_all(p, xs)), p) == True{} : Bool},
    +heq: {CR.CR.nlen(xs)
           == Nat.add(CR.CR.nlen(CR.CR.rem_all(p, xs)),
                BD.copies(p, xs)) : Nat},
    +hc: {BD.copies(p, xs) == BD.b01(CR.CR.mem(p, xs)) : Nat}) ->
  {Nat.is_le(CR.CR.nlen(xs), 1n+p) == True{} : Bool}:
  match b:
    case True{}:
      +hm : {CR.CR.mem(p, xs) == True{} : Bool} =
        Equal.sym(Bool, True{}, CR.CR.mem(p, xs), hb)
      +e1 : {BD.b01(CR.CR.mem(p, xs)) == 1n : Nat} =
        Equal.cong(Bool, Nat, z => BD.b01(z), CR.CR.mem(p, xs), True{}, hm)
      +ec : {BD.copies(p, xs) == 1n : Nat} =
        Equal.trans(Nat, BD.copies(p, xs), BD.b01(CR.CR.mem(p, xs)), 1n, hc, e1)
      +e2 : {CR.CR.nlen(xs)
             == Nat.add(CR.CR.nlen(CR.CR.rem_all(p, xs)), 1n) : Nat} =
        Equal.trans(Nat, CR.CR.nlen(xs),
          Nat.add(CR.CR.nlen(CR.CR.rem_all(p, xs)), BD.copies(p, xs)),
          Nat.add(CR.CR.nlen(CR.CR.rem_all(p, xs)), 1n), heq,
          Equal.cong(Nat, Nat, z => Nat.add(CR.CR.nlen(CR.CR.rem_all(p, xs)), z),
            BD.copies(p, xs), 1n, ec))
      +e3 : {CR.CR.nlen(xs)
             == Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(p, xs))) : Nat} =
        Equal.trans(Nat, CR.CR.nlen(xs),
          Nat.add(CR.CR.nlen(CR.CR.rem_all(p, xs)), 1n),
          Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(p, xs))), e2,
          NatProof.NatPrf.add_comm(CR.CR.nlen(CR.CR.rem_all(p, xs)), 1n))
      +e4 : {Nat.is_le(Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(p, xs))),
                        1n+p) == True{} : Bool} =
        NatProof.Nat.is_le_succ(CR.CR.nlen(CR.CR.rem_all(p, xs)), p, ih)
      NatProof.Nat.is_le_eq_l(1n+p,
        Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(p, xs))), CR.CR.nlen(xs),
        Equal.sym(Nat, CR.CR.nlen(xs),
          Nat.add(1n, CR.CR.nlen(CR.CR.rem_all(p, xs))), e3), e4)
    case False{}:
      +hm : {CR.CR.mem(p, xs) == False{} : Bool} =
        Equal.sym(Bool, False{}, CR.CR.mem(p, xs), hb)
      +e1 : {BD.b01(CR.CR.mem(p, xs)) == 0n : Nat} =
        Equal.cong(Bool, Nat, z => BD.b01(z), CR.CR.mem(p, xs), False{}, hm)
      +ec : {BD.copies(p, xs) == 0n : Nat} =
        Equal.trans(Nat, BD.copies(p, xs), BD.b01(CR.CR.mem(p, xs)), 0n, hc, e1)
      +e2 : {CR.CR.nlen(xs)
             == Nat.add(CR.CR.nlen(CR.CR.rem_all(p, xs)), 0n) : Nat} =
        Equal.trans(Nat, CR.CR.nlen(xs),
          Nat.add(CR.CR.nlen(CR.CR.rem_all(p, xs)), BD.copies(p, xs)),
          Nat.add(CR.CR.nlen(CR.CR.rem_all(p, xs)), 0n), heq,
          Equal.cong(Nat, Nat, z => Nat.add(CR.CR.nlen(CR.CR.rem_all(p, xs)), z),
            BD.copies(p, xs), 0n, ec))
      +e3 : {CR.CR.nlen(xs)
             == CR.CR.nlen(CR.CR.rem_all(p, xs)) : Nat} =
        Equal.trans(Nat, CR.CR.nlen(xs),
          Nat.add(CR.CR.nlen(CR.CR.rem_all(p, xs)), 0n),
          CR.CR.nlen(CR.CR.rem_all(p, xs)), e2,
          NatProof.NatPrf.add_zero(CR.CR.nlen(CR.CR.rem_all(p, xs))))
      +e4 : {Nat.is_le(CR.CR.nlen(CR.CR.rem_all(p, xs)), p) == True{} : Bool} =
        ih
      +e5 : {Nat.is_lt(CR.CR.nlen(CR.CR.rem_all(p, xs)), 1n+p)
             == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(CR.CR.nlen(CR.CR.rem_all(p, xs)), p, e4)
      +e6 : {Nat.is_le(CR.CR.nlen(CR.CR.rem_all(p, xs)), 1n+p)
             == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(CR.CR.nlen(CR.CR.rem_all(p, xs)), 1n+p, e5)
      NatProof.Nat.is_le_eq_l(1n+p, CR.CR.nlen(CR.CR.rem_all(p, xs)),
        CR.CR.nlen(xs),
        Equal.sym(Nat, CR.CR.nlen(xs),
          CR.CR.nlen(CR.CR.rem_all(p, xs)), e3), e6)

def BD.nlen_le(+b: Nat, +xs: +List<Nat>, +h: BD.AllLt(xs, b),
    +hd: {DD.DD.distinctB(xs) == True{} : Bool}) ->
  {Nat.is_le(CR.CR.nlen(xs), b) == True{} : Bool}:
  match b:
    case 0n:
      BD.nlen_le_zero(xs, h)
    case 1n+p:
      +hall : BD.AllLt(CR.CR.rem_all(p, xs), p) = BD.allLt_rem_all_self(p, xs, h)
      +hdis : {DD.DD.distinctB(CR.CR.rem_all(p, xs)) == True{} : Bool} =
        BD.distinct_rem_all(p, xs, hd)
      BD.nlen_le_split(p, xs, CR.CR.mem(p, xs), {==},
        BD.nlen_le(p, CR.CR.rem_all(p, xs), hall, hdis),
        BD.nlen_rem_eq(p, xs),
        BD.copies_ok(p, xs, CR.CR.mem(p, xs), {==}, hd))

# The bound the machine's touched write needs: `256 + nlen tl < 768`, i.e. the
# append point stays clear of the packed table.
def BD.touch_bound(+xs: +List<Nat>, +h: BD.AllLt(xs, 256n),
    +hd: {DD.DD.distinctB(xs) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(256n, CR.CR.nlen(xs)), 768n) == True{} : Bool}:
  +hle : {Nat.is_le(CR.CR.nlen(xs), 256n) == True{} : Bool} =
    BD.nlen_le(256n, xs, h, hd)
  +hadd : {Nat.is_le(Nat.add(256n, CR.CR.nlen(xs)), Nat.add(256n, 256n))
           == True{} : Bool} =
    NatProof.Nat.is_le_add_l(CR.CR.nlen(xs), 256n, 256n, hle)
  +h512 : {Nat.add(256n, 256n) == 512n : Nat} = {==}
  +hle2 : {Nat.is_le(Nat.add(256n, CR.CR.nlen(xs)), 512n) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(256n, CR.CR.nlen(xs)), Nat.add(256n, 256n),
      512n, h512, hadd)
  NatProof.Nat.is_le_lt_trans(Nat.add(256n, CR.CR.nlen(xs)), 512n, 768n, hle2,
    {==})

# The bound the machine's touch write needs when the code space is the base-3
# one (five digits): a duplicate-free list of codes below 243 has at most 243
# entries, so `256 + nlen tl <= 499 < 512` and the append point stays below the
# result cell.
def BD.touch_512(+xs: +List<Nat>, +h: BD.AllLt(xs, 243n),
    +hd: {DD.DD.distinctB(xs) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(256n, CR.CR.nlen(xs)), 512n) == True{} : Bool}:
  +hle : {Nat.is_le(CR.CR.nlen(xs), 243n) == True{} : Bool} =
    BD.nlen_le(243n, xs, h, hd)
  +hadd : {Nat.is_le(Nat.add(256n, CR.CR.nlen(xs)), Nat.add(256n, 243n))
           == True{} : Bool} =
    NatProof.Nat.is_le_add_l(CR.CR.nlen(xs), 243n, 256n, hle)
  +h499 : {Nat.add(256n, 243n) == 499n : Nat} = {==}
  +hle2 : {Nat.is_le(Nat.add(256n, CR.CR.nlen(xs)), 499n) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(256n, CR.CR.nlen(xs)), Nat.add(256n, 243n),
      499n, h499, hadd)
  NatProof.Nat.is_le_lt_trans(Nat.add(256n, CR.CR.nlen(xs)), 499n, 512n, hle2,
    {==})

# The invariant of the initial empty touched list.
def BD.allLt_nil(+b: Nat) -> BD.AllLt(Nil{}, b):
  Unit{}

# `a < b` lifts to `c + a < c + b` (`Nat.add` recurses on `c`).
def BD.is_lt_add_l(a: Nat, b: Nat, +c: Nat,
    h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(c, a), Nat.add(c, b)) == True{} : Bool}:
  match c:
    case 0n:
      h
    case 1n+cp:
      BD.is_lt_add_l(a, b, cp, h)

# The element at a position of an `AllLt` list is below the bound.  The
# clear-pass cursor reaches `nnth(tl, cj)` this way, so the write index's
# code-space bound is not a side condition.
def BD.allLt_nnth(+tl: +List<Nat>, +b: Nat, +d: Nat, h: BD.AllLt(tl, b),
    +hd: {Nat.is_lt(d, CR.CR.nlen(tl)) == True{} : Bool}) ->
  {Nat.is_lt(CR.CR.nnth(tl, d), b) == True{} : Bool}:
  match tl:
    case Nil{}:
      Empty.absurd(
        {Nat.is_lt(CR.CR.nnth(Nil{}, d), b) == True{} : Bool},
        NatProof.Nat.not_lt_zero(d, hd))
    case Con{c, rest}:
      match d:
        case 0n:
          BD.allLt_head(c, rest, b, h)
        case 1n+dp:
          +ht : BD.AllLt(rest, b) = BD.allLt_tail(c, rest, b, h)
          BD.allLt_nnth(rest, b, dp, ht, hd)
