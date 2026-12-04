# The first-occurrence count of the candidate pass.
#
# The count machine's answer `t` is `nlen(tl)` with `tl = passL(selN, Nil)`, the
# list of first occurrences of the candidate codes.  This file proves that this
# length is the number of *distinct* codes,
# `nlen(CNL.dedup(selN))`, which is the statement item 1 of the 2026-12-04
# slice needs for the bridge from codes to feedbacks.
#
# The proof is a small pure `List<Nat>` development:
#   * `PC.plen(xs, tl)` is the length recursion of `passL` (append the element
#     unless it is already in the accumulator),
#   * `PC.diff(xs, tl)` drops the elements of `xs` that occur in `tl`,
#   * `PC.without(x, xs)` drops every `x` from `xs`,
#   and the main claim is `plen(xs, tl) = nlen(dedup(diff(xs, tl)))`.  At
# `tl = Nil` the filter is the identity, which gives `passL_len`.
#
# Proof only: no runtime code uses any of this.
import Base
import ./core_region.bend as CR
import ./core_natlist.bend as CNL
import ./core_distinct.bend as DD
import ./nat.bend as NatProof
import ./logic.bend as Logic

# --------------------------------------------------------------- Nat helpers ---

def PC.sub_zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def PC.sub_succ_succ(a: Nat, b: Nat) ->
  {Nat.sub(1n+a, 1n+b) == Nat.sub(a, b) : Nat}:
  {==}

def PC.sub_succ_one(+a: Nat) -> {Nat.sub(1n+a, 1n) == a : Nat}:
  Equal.trans(Nat, Nat.sub(1n+a, 1n), Nat.sub(a, 0n), a,
    PC.sub_succ_succ(a, 0n), PC.sub_zero(a))

def PC.add_zero_r(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  NatProof.NatPrf.add_zero(a)

def PC.add_assoc(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  NatProof.NatPrf.add_assoc(a, b, c)

def PC.add_comm(+a: Nat, +b: Nat) ->
  {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  NatProof.NatPrf.add_comm(a, b)

# ------------------------------------------------------- the `passL` length ---

def PC.plen(+xs: +List<Nat>, +tl: +List<Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      Nat.add(U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, tl)))),
              PC.plen(rest, DD.DD.add(x, tl)))

def PC.nlen_passL(+xs: +List<Nat>, +tl: +List<Nat>) ->
  {CR.CR.nlen(DD.DD.passL(xs, tl))
   == Nat.add(CR.CR.nlen(tl), PC.plen(xs, tl)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(CR.CR.nlen(tl), 0n), CR.CR.nlen(tl),
        PC.add_zero_r(CR.CR.nlen(tl)))
    case Con{+x, rest}:
      +ih : {CR.CR.nlen(DD.DD.passL(rest, DD.DD.add(x, tl)))
             == Nat.add(CR.CR.nlen(DD.DD.add(x, tl)),
                  PC.plen(rest, DD.DD.add(x, tl))) : Nat} =
        PC.nlen_passL(rest, DD.DD.add(x, tl))
      +eadd : {CR.CR.nlen(DD.DD.add(x, tl))
               == Nat.add(CR.CR.nlen(tl),
                    U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, tl)))))
               : Nat} =
        DD.DD.nlen_add(x, tl)
      +e1 : {CR.CR.nlen(DD.DD.passL(x <> rest, tl))
             == Nat.add(CR.CR.nlen(DD.DD.add(x, tl)),
                  PC.plen(rest, DD.DD.add(x, tl))) : Nat} = ih
      +e2 : {Nat.add(CR.CR.nlen(DD.DD.add(x, tl)),
                  PC.plen(rest, DD.DD.add(x, tl)))
             == Nat.add(
                  Nat.add(CR.CR.nlen(tl),
                    U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, tl))))),
                  PC.plen(rest, DD.DD.add(x, tl))) : Nat} =
        Equal.cong(Nat, Nat,
          z => Nat.add(z, PC.plen(rest, DD.DD.add(x, tl))),
          CR.CR.nlen(DD.DD.add(x, tl)), Nat.add(CR.CR.nlen(tl),
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, tl))))), eadd)
      +e3 : {Nat.add(
               Nat.add(CR.CR.nlen(tl),
                 U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, tl))))),
               PC.plen(rest, DD.DD.add(x, tl)))
             == Nat.add(CR.CR.nlen(tl),
                  Nat.add(U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, tl)))),
                    PC.plen(rest, DD.DD.add(x, tl)))) : Nat} =
        PC.add_assoc(CR.CR.nlen(tl),
          U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, tl)))),
          PC.plen(rest, DD.DD.add(x, tl)))
      Equal.trans(Nat, CR.CR.nlen(DD.DD.passL(x <> rest, tl)),
        Nat.add(CR.CR.nlen(DD.DD.add(x, tl)),
          PC.plen(rest, DD.DD.add(x, tl))),
        Nat.add(CR.CR.nlen(tl),
          Nat.add(U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, tl)))),
            PC.plen(rest, DD.DD.add(x, tl)))),
        e1, Equal.trans(Nat,
          Nat.add(CR.CR.nlen(DD.DD.add(x, tl)),
            PC.plen(rest, DD.DD.add(x, tl))),
          Nat.add(Nat.add(CR.CR.nlen(tl),
              U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, tl))))),
            PC.plen(rest, DD.DD.add(x, tl))),
          Nat.add(CR.CR.nlen(tl),
            Nat.add(U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, tl)))),
              PC.plen(rest, DD.DD.add(x, tl)))),
          e2, e3))

# ------------------------------------------------------- membership helpers ---

def PC.mem_cons_true(+x: Nat, +y: Nat, +rest: +List<Nat>,
    +h: {Nat.is_eq(x, y) == True{} : Bool}) ->
  {CR.CR.mem(x, y <> rest) == True{} : Bool}:
  Equal.trans(Bool, CR.CR.mem(x, y <> rest),
    Bool.or(Nat.is_eq(x, y), CR.CR.mem(x, rest)), True{},
    {==},
    Equal.trans(Bool, Bool.or(Nat.is_eq(x, y), CR.CR.mem(x, rest)),
      Bool.or(True{}, CR.CR.mem(x, rest)), True{},
      Equal.cong(Bool, Bool, z => Bool.or(z, CR.CR.mem(x, rest)),
        Nat.is_eq(x, y), True{}, h),
      {==}))

def PC.mem_cons_false(+x: Nat, +y: Nat, +rest: +List<Nat>,
    +h: {Nat.is_eq(x, y) == False{} : Bool}) ->
  {CR.CR.mem(x, y <> rest) == CR.CR.mem(x, rest) : Bool}:
  Equal.trans(Bool, CR.CR.mem(x, y <> rest),
    Bool.or(Nat.is_eq(x, y), CR.CR.mem(x, rest)), CR.CR.mem(x, rest),
    {==},
    Equal.cong(Bool, Bool, z => Bool.or(z, CR.CR.mem(x, rest)),
      Nat.is_eq(x, y), False{}, h))

# `mem` transfers along an equality of the tested value.
def PC.mem_eq_l(+x: Nat, +y: Nat, +xs: +List<Nat>, +h: {x == y : Nat}) ->
  {CR.CR.mem(x, xs) == CR.CR.mem(y, xs) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{z, rest}:
      +ih : {CR.CR.mem(x, rest) == CR.CR.mem(y, rest) : Bool} =
        PC.mem_eq_l(x, y, rest, h)
      +e1 : {Nat.is_eq(x, z) == Nat.is_eq(y, z) : Bool} =
        Equal.cong(Nat, Bool, zz => Nat.is_eq(zz, z), x, y, h)
      +e2 : {Bool.or(Nat.is_eq(x, z), CR.CR.mem(x, rest))
             == Bool.or(Nat.is_eq(y, z), CR.CR.mem(y, rest)) : Bool} =
        Equal.trans(Bool, Bool.or(Nat.is_eq(x, z), CR.CR.mem(x, rest)),
          Bool.or(Nat.is_eq(y, z), CR.CR.mem(x, rest)),
          Bool.or(Nat.is_eq(y, z), CR.CR.mem(y, rest)),
          Equal.cong(Bool, Bool, zz => Bool.or(zz, CR.CR.mem(x, rest)),
            Nat.is_eq(x, z), Nat.is_eq(y, z), e1),
          Equal.cong(Bool, Bool, zz => Bool.or(Nat.is_eq(y, z), zz),
            CR.CR.mem(x, rest), CR.CR.mem(y, rest), ih))
      e2

# ------------------------------------------------------- removing one code ---

# The non-recursive step of `without`: keep `y` unless it is the removed code.
def PC.without_cons(b: Bool, +x: Nat, +y: Nat, +ir: +List<Nat>,
    +hb: {b == Nat.is_eq(x, y) : Bool}) -> +List<Nat>:
  match b:
    case True{}:
      ir
    case False{}:
      y <> ir

# `PC.without(x, xs)` is `xs` with every occurrence of `x` removed.  The
# recursive call is unconditional (Bend has no helper-calls-parent form); the
# Bool split lives in `without_cons`.
def PC.without(+x: Nat, +xs: +List<Nat>) -> +List<Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{y, rest}:
      +ir = PC.without(x, rest)
      +b = Nat.is_eq(x, y)
      PC.without_cons(b, x, y, ir, {==})

def PC.mem_without_self_go(b: Bool, +x: Nat, +y: Nat, +rest: +List<Nat>,
    +hb: {b == Nat.is_eq(x, y) : Bool},
    +ih: {CR.CR.mem(x, PC.without(x, rest)) == False{} : Bool}) ->
  {CR.CR.mem(x, PC.without_cons(b, x, y, PC.without(x, rest), hb)) == False{} : Bool}:
  match b:
    case True{}:
      ih
    case False{}:
      +hne : {Nat.is_eq(x, y) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_eq(x, y), hb)
      Equal.trans(Bool, CR.CR.mem(x, PC.without_cons(False{}, x, y, PC.without(x, rest), hb)),
        CR.CR.mem(x, PC.without(x, rest)), False{},
        PC.mem_cons_false(x, y, PC.without(x, rest), hne),
        ih)

def PC.mem_without_self(+x: Nat, +xs: +List<Nat>) ->
  {CR.CR.mem(x, PC.without(x, xs)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      +ih : {CR.CR.mem(x, PC.without(x, rest)) == False{} : Bool} =
        PC.mem_without_self(x, rest)
      PC.mem_without_self_go(Nat.is_eq(x, y), x, y, rest, {==}, ih)

def PC.mem_without_ne_go(b: Bool, +z: Nat, +x: Nat, +y: Nat,
    +rest: +List<Nat>, +hb: {b == Nat.is_eq(x, y) : Bool},
    +hzx: {Nat.is_eq(z, x) == False{} : Bool},
    +ih: {CR.CR.mem(z, PC.without(x, rest)) == CR.CR.mem(z, rest) : Bool}) ->
  {CR.CR.mem(z, PC.without_cons(b, x, y, PC.without(x, rest), hb))
   == CR.CR.mem(z, y <> rest) : Bool}:
  match b:
    case True{}:
      +heq : {y == x : Nat} =
        Equal.sym(Nat, x, y, NatProof.NatPrf.is_eq_true(x, y,
          Equal.sym(Bool, True{}, Nat.is_eq(x, y), hb)))
      +e1 : {CR.CR.mem(z, y <> rest) == CR.CR.mem(z, x <> rest) : Bool} =
        Equal.cong(Nat, Bool, zz => CR.CR.mem(z, zz <> rest), y, x, heq)
      +e2 : {CR.CR.mem(z, x <> rest) == CR.CR.mem(z, rest) : Bool} =
        PC.mem_cons_false(z, x, rest, hzx)
      Equal.trans(Bool, CR.CR.mem(z, PC.without(x, rest)),
        CR.CR.mem(z, rest), CR.CR.mem(z, y <> rest), ih,
        Equal.sym(Bool, CR.CR.mem(z, y <> rest), CR.CR.mem(z, rest),
          Equal.trans(Bool, CR.CR.mem(z, y <> rest),
            CR.CR.mem(z, x <> rest), CR.CR.mem(z, rest), e1, e2)))
    case False{}:
      Equal.cong(Bool, Bool, zz => Bool.or(Nat.is_eq(z, y), zz),
        CR.CR.mem(z, PC.without(x, rest)), CR.CR.mem(z, rest), ih)

def PC.mem_without_ne(+z: Nat, +x: Nat, +xs: +List<Nat>,
    +hzx: {Nat.is_eq(z, x) == False{} : Bool}) ->
  {CR.CR.mem(z, PC.without(x, xs)) == CR.CR.mem(z, xs) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      +ih : {CR.CR.mem(z, PC.without(x, rest)) == CR.CR.mem(z, rest) : Bool} =
        PC.mem_without_ne(z, x, rest, hzx)
      PC.mem_without_ne_go(Nat.is_eq(x, y), z, x, y, rest, {==}, hzx, ih)

# `(a + b) + c = (a + c) + b`.
def PC.add_swap(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(a, c), b) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)),
    Nat.add(Nat.add(a, c), b),
    PC.add_assoc(a, b, c),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(a, Nat.add(c, b)),
      Nat.add(Nat.add(a, c), b),
      Equal.cong(Nat, Nat, zz => Nat.add(a, zz), Nat.add(b, c),
        Nat.add(c, b), PC.add_comm(b, c)),
      Equal.sym(Nat, Nat.add(Nat.add(a, c), b), Nat.add(a, Nat.add(c, b)),
        PC.add_assoc(a, c, b))))

# `1 - to_u32(b)` and `to_u32(not b)` are the same `0/1` indicator.
def PC.ind_eq(+b: Bool) ->
  {U32.to_nat(U32.sub(1, Bool.to_u32(b)))
   == U32.to_nat(Bool.to_u32(Bool.not(b))) : Nat}:
  Equal.cong(U32, Nat, zz => U32.to_nat(zz),
    U32.sub(1, Bool.to_u32(b)), Bool.to_u32(Bool.not(b)),
    CR.CR.count_new(b, Bool.to_u32(b), {==}))

# `(M + m) + (1 - m) = M + 1` for the `0/1` indicator `m`.
def PC.add_ind(M: Nat, b: Bool) ->
  {Nat.add(Nat.add(M, U32.to_nat(Bool.to_u32(b))),
     U32.to_nat(U32.sub(1, Bool.to_u32(b)))) == Nat.add(M, 1n) : Nat}:
  match b:
    case True{}:
      PC.add_zero_r(Nat.add(M, 1n))
    case False{}:
      Equal.cong(Nat, Nat, zz => Nat.add(zz, 1n),
        Nat.add(M, 0n), M, PC.add_zero_r(M))

# `nlen(dedup xs) = nlen(dedup(without(x, xs))) + mem(x, xs)`, with the
# membership written as the `0/1` Nat `U32.to_nat(Bool.to_u32(..))`.
def PC.len_dedup_without_go(b: Bool, +x: Nat, +y: Nat, +rest: +List<Nat>,
    +hb: {b == Nat.is_eq(x, y) : Bool},
    +ih: {CR.CR.nlen(CNL.CNL.dedup(rest))
           == Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))) : Nat}) ->
  {CR.CR.nlen(CNL.CNL.dedup(y <> rest))
   == Nat.add(
        CR.CR.nlen(CNL.CNL.dedup(PC.without_cons(b, x, y, PC.without(x, rest), hb))),
        U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))) : Nat}:
  match b:
    case True{}:
      +hbt : {Nat.is_eq(x, y) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_eq(x, y), hb)
      +heq : {y == x : Nat} = Equal.sym(Nat, x, y,
        NatProof.NatPrf.is_eq_true(x, y, hbt))
      +em : {CR.CR.mem(x, y <> rest) == True{} : Bool} =
        PC.mem_cons_true(x, y, rest, hbt)
      +eind : {U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))
               == U32.to_nat(Bool.to_u32(True{})) : Nat} =
        Equal.cong(Bool, Nat, zz => U32.to_nat(Bool.to_u32(zz)),
          CR.CR.mem(x, y <> rest), True{}, em)
      +eR : {Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))), 1n)
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                  U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))) : Nat} =
        Equal.cong(Nat, Nat,
          zz => Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))), zz),
          1n, U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest))),
          Equal.sym(Nat, U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest))),
            1n, eind))
      +e1 : {CR.CR.nlen(CNL.CNL.dedup(y <> rest))
             == CR.CR.nlen(CNL.CNL.dedup(x <> rest)) : Nat} =
        Equal.cong(Nat, Nat, zz => CR.CR.nlen(CNL.CNL.dedup(zz <> rest)),
          y, x, heq)
      +e2a : {CR.CR.nlen(CNL.CNL.dedup(x <> rest))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
                  U32.to_nat(Bool.to_u32(Bool.not(CR.CR.mem(x, rest)))))
             : Nat} =
        CNL.CNL.len_ndedup_add(x, rest)
      +e2b : {Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
                  U32.to_nat(Bool.to_u32(Bool.not(CR.CR.mem(x, rest)))))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
                  U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, rest)))))
             : Nat} =
        Equal.cong(Nat, Nat,
          zz => Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)), zz),
          U32.to_nat(Bool.to_u32(Bool.not(CR.CR.mem(x, rest)))),
          U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, rest)))),
          Equal.sym(Nat,
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, rest)))),
            U32.to_nat(Bool.to_u32(Bool.not(CR.CR.mem(x, rest)))),
            PC.ind_eq(CR.CR.mem(x, rest))))
      +e2 : {CR.CR.nlen(CNL.CNL.dedup(x <> rest))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
                  U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, rest)))))
             : Nat} =
        Equal.trans(Nat, CR.CR.nlen(CNL.CNL.dedup(x <> rest)),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
            U32.to_nat(Bool.to_u32(Bool.not(CR.CR.mem(x, rest))))),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, rest))))),
          e2a, e2b)
      +e3 : {Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
                  U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, rest)))))
             == Nat.add(
                  Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                    U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
                  U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, rest)))))
             : Nat} =
        Equal.cong(Nat, Nat,
          zz => Nat.add(zz,
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, rest))))),
          CR.CR.nlen(CNL.CNL.dedup(rest)),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
            U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))), ih)
      +e4 : {Nat.add(
               Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                 U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
               U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, rest)))))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))), 1n)
             : Nat} =
        PC.add_ind(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
          CR.CR.mem(x, rest))
      Equal.trans(Nat, CR.CR.nlen(CNL.CNL.dedup(y <> rest)),
        CR.CR.nlen(CNL.CNL.dedup(x <> rest)),
        Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
          U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))),
        e1,
        Equal.trans(Nat, CR.CR.nlen(CNL.CNL.dedup(x <> rest)),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, rest))))),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
            U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))),
          e2,
          Equal.trans(Nat,
            Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
              U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, rest))))),
            Nat.add(
              Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
              U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, rest))))),
            Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
              U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))),
            e3,
            Equal.trans(Nat,
              Nat.add(
                Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                  U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
                U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(x, rest))))),
              Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))), 1n),
              Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))),
              e4, eR))))
    case False{}:
      +eh : {Nat.is_eq(x, y) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_eq(x, y), hb)
      +ehy : {Nat.is_eq(y, x) == False{} : Bool} =
        CNL.CNL.is_eq_sym_false(x, y, eh)
      +emy : {CR.CR.mem(y, PC.without(x, rest)) == CR.CR.mem(y, rest) : Bool} =
        PC.mem_without_ne(y, x, rest, ehy)
      +emx : {CR.CR.mem(x, y <> rest) == CR.CR.mem(x, rest) : Bool} =
        PC.mem_cons_false(x, y, rest, eh)
      +esW : {U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, PC.without(x, rest)))))
              == U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest)))) : Nat} =
        Equal.cong(Bool, Nat,
          zz => U32.to_nat(U32.sub(1, Bool.to_u32(zz))),
          CR.CR.mem(y, PC.without(x, rest)), CR.CR.mem(y, rest), emy)
      +esx : {U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))
              == U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest))) : Nat} =
        Equal.cong(Bool, Nat, zz => U32.to_nat(Bool.to_u32(zz)),
          CR.CR.mem(x, y <> rest), CR.CR.mem(x, rest), emx)
      +eba : {CR.CR.nlen(CNL.CNL.dedup(y <> rest))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
                  U32.to_nat(Bool.to_u32(Bool.not(CR.CR.mem(y, rest)))))
             : Nat} =
        CNL.CNL.len_ndedup_add(y, rest)
      +ebb : {Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
                  U32.to_nat(Bool.to_u32(Bool.not(CR.CR.mem(y, rest)))))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
                  U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest)))))
             : Nat} =
        Equal.cong(Nat, Nat,
          zz => Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)), zz),
          U32.to_nat(Bool.to_u32(Bool.not(CR.CR.mem(y, rest)))),
          U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest)))),
          Equal.sym(Nat,
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest)))),
            U32.to_nat(Bool.to_u32(Bool.not(CR.CR.mem(y, rest)))),
            PC.ind_eq(CR.CR.mem(y, rest))))
      +eb : {CR.CR.nlen(CNL.CNL.dedup(y <> rest))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
                  U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest)))))
             : Nat} =
        Equal.trans(Nat, CR.CR.nlen(CNL.CNL.dedup(y <> rest)),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
            U32.to_nat(Bool.to_u32(Bool.not(CR.CR.mem(y, rest))))),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest))))),
          eba, ebb)
      +ewa : {CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest)))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                  U32.to_nat(Bool.to_u32(
                    Bool.not(CR.CR.mem(y, PC.without(x, rest)))))) : Nat} =
        CNL.CNL.len_ndedup_add(y, PC.without(x, rest))
      +ewb : {Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                  U32.to_nat(Bool.to_u32(
                    Bool.not(CR.CR.mem(y, PC.without(x, rest))))))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                  U32.to_nat(U32.sub(1,
                    Bool.to_u32(CR.CR.mem(y, PC.without(x, rest)))))) : Nat} =
        Equal.cong(Nat, Nat,
          zz => Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))), zz),
          U32.to_nat(Bool.to_u32(Bool.not(CR.CR.mem(y, PC.without(x, rest))))),
          U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, PC.without(x, rest))))),
          Equal.sym(Nat,
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, PC.without(x, rest))))),
            U32.to_nat(Bool.to_u32(Bool.not(CR.CR.mem(y, PC.without(x, rest))))),
            PC.ind_eq(CR.CR.mem(y, PC.without(x, rest)))))
      +ew : {CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest)))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                  U32.to_nat(U32.sub(1,
                    Bool.to_u32(CR.CR.mem(y, PC.without(x, rest)))))) : Nat} =
        Equal.trans(Nat, CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest))),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
            U32.to_nat(Bool.to_u32(Bool.not(CR.CR.mem(y, PC.without(x, rest)))))),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, PC.without(x, rest)))))),
          ewa, ewb)
      +el1 : {Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
                  U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest)))))
              == Nat.add(
                   Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                     U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
                   U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest)))))
              : Nat} =
        Equal.cong(Nat, Nat,
          zz => Nat.add(zz,
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest))))),
          CR.CR.nlen(CNL.CNL.dedup(rest)),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
            U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))), ih)
      +el2 : {Nat.add(
                Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                  U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
                U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest)))))
              == Nat.add(
                   Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                     U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest))))),
                   U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))) : Nat} =
        PC.add_swap(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
          U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest))),
          U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest)))))
      +el3 : {Nat.add(
                Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                  U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest))))),
                U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest))))
              == Nat.add(
                   Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                     U32.to_nat(U32.sub(1,
                       Bool.to_u32(CR.CR.mem(y, PC.without(x, rest)))))),
                   U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))) : Nat} =
        Equal.cong(Nat, Nat,
          zz => Nat.add(zz, U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest))))),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
            U32.to_nat(U32.sub(1,
              Bool.to_u32(CR.CR.mem(y, PC.without(x, rest)))))),
          Equal.cong(Nat, Nat,
            zz => Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))), zz),
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest)))),
            U32.to_nat(U32.sub(1,
              Bool.to_u32(CR.CR.mem(y, PC.without(x, rest))))), Equal.sym(Nat,
              U32.to_nat(U32.sub(1,
                Bool.to_u32(CR.CR.mem(y, PC.without(x, rest))))),
              U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest)))), esW)))
      +el4 : {Nat.add(
                Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                  U32.to_nat(U32.sub(1,
                    Bool.to_u32(CR.CR.mem(y, PC.without(x, rest)))))),
                U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest))))
              == Nat.add(
                   CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest))),
                   U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))) : Nat} =
        Equal.cong(Nat, Nat,
          zz => Nat.add(zz, U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
            U32.to_nat(U32.sub(1,
              Bool.to_u32(CR.CR.mem(y, PC.without(x, rest)))))),
          CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest))),
          Equal.sym(Nat,
            CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest))),
            Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
              U32.to_nat(U32.sub(1,
                Bool.to_u32(CR.CR.mem(y, PC.without(x, rest)))))),
            ew))
      +el5 : {Nat.add(
                CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest))),
                U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest))))
              == Nat.add(
                   CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest))),
                   U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))) : Nat} =
        Equal.cong(Nat, Nat,
          zz => Nat.add(CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest))), zz),
          U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest))),
          U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest))), Equal.sym(Nat,
            U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest))),
            U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest))), esx))
      Equal.trans(Nat, CR.CR.nlen(CNL.CNL.dedup(y <> rest)),
        Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
          U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest))))),
        Nat.add(CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest))),
          U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))),
        eb,
        Equal.trans(Nat,
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(rest)),
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest))))),
          Nat.add(
            Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
              U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
            U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest))))),
          Nat.add(CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest))),
            U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))),
          el1,
          Equal.trans(Nat,
            Nat.add(
              Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
              U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest))))),
            Nat.add(
              Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest))))),
              U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
            Nat.add(CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest))),
              U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))),
            el2,
            Equal.trans(Nat,
              Nat.add(
                Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                  U32.to_nat(U32.sub(1, Bool.to_u32(CR.CR.mem(y, rest))))),
                U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
              Nat.add(
                Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                  U32.to_nat(U32.sub(1,
                    Bool.to_u32(CR.CR.mem(y, PC.without(x, rest)))))),
                U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
              Nat.add(CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest))),
                U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))),
              el3,
              Equal.trans(Nat,
                Nat.add(
                  Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                    U32.to_nat(U32.sub(1,
                      Bool.to_u32(CR.CR.mem(y, PC.without(x, rest)))))),
                  U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
                Nat.add(CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest))),
                  U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))),
                Nat.add(CR.CR.nlen(CNL.CNL.dedup(y <> PC.without(x, rest))),
                  U32.to_nat(Bool.to_u32(CR.CR.mem(x, y <> rest)))),
                el4, el5)))))

def PC.len_dedup_without(+x: Nat, +xs: +List<Nat>) ->
  {CR.CR.nlen(CNL.CNL.dedup(xs))
   == Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, xs))),
        U32.to_nat(Bool.to_u32(CR.CR.mem(x, xs)))) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      +ih : {CR.CR.nlen(CNL.CNL.dedup(rest))
             == Nat.add(CR.CR.nlen(CNL.CNL.dedup(PC.without(x, rest))),
                  U32.to_nat(Bool.to_u32(CR.CR.mem(x, rest)))) : Nat} =
        PC.len_dedup_without(x, rest)
      +b = Nat.is_eq(x, y)
      PC.len_dedup_without_go(b, x, y, rest, {==}, ih)

# ------------------------------------------------------- dropping a prefix ---

def PC.diff_cons(b: Bool, +x: Nat, +ir: +List<Nat>) -> +List<Nat>:
  match b:
    case True{}:
      ir
    case False{}:
      x <> ir

# `diff(xs, tl)` is `xs` without the elements that occur in `tl`.
def PC.diff(+xs: +List<Nat>, +tl: +List<Nat>) -> +List<Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      +ir = PC.diff(rest, tl)
      PC.diff_cons(CR.CR.mem(x, tl), x, ir)

def PC.diff_cons_true(b: Bool, +x: Nat, +ir: +List<Nat>,
    +h: {b == True{} : Bool}) -> {PC.diff_cons(b, x, ir) == ir : +List<Nat>}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({PC.diff_cons(False{}, x, ir) == ir : +List<Nat>},
        Logic.Proof.false_ne_true(h))

def PC.diff_cons_false(b: Bool, +x: Nat, +ir: +List<Nat>,
    +h: {b == False{} : Bool}) ->
  {PC.diff_cons(b, x, ir) == x <> ir : +List<Nat>}:
  match b:
    case True{}:
      Empty.absurd({PC.diff_cons(True{}, x, ir) == x <> ir : +List<Nat>},
        Logic.Proof.true_ne_false(h))
    case False{}:
      {==}

# `diff` at the empty exclusion list keeps every cell.
def PC.diff_nil(+xs: +List<Nat>) ->
  {PC.diff(xs, Nil{}) == xs : +List<Nat>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(+List<Nat>, +List<Nat>, zz => x <> zz,
        PC.diff(rest, Nil{}), rest, PC.diff_nil(rest))

# `without(z, z <> Q) = without(z, Q)`: the head is the removed code.
def PC.without_cons_true(b: Bool, +x: Nat, +y: Nat, +ir: +List<Nat>,
    +hb: {b == Nat.is_eq(x, y) : Bool}, +h: {b == True{} : Bool}) ->
  {PC.without_cons(b, x, y, ir, hb) == ir : +List<Nat>}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({PC.without_cons(False{}, x, y, ir, hb) == ir : +List<Nat>},
        Logic.Proof.false_ne_true(h))

def PC.without_head(+z: Nat, +q: +List<Nat>) ->
  {PC.without(z, z <> q) == PC.without(z, q) : +List<Nat>}:
  +ir = PC.without(z, q)
  +b = Nat.is_eq(z, z)
  +hbt : {b == True{} : Bool} = NatProof.NatPrf.is_eq_refl(z)
  PC.without_cons_true(b, z, z, ir, {==}, hbt)

# The `m1 = False` half of the head case of `diff` commuting with `without`.
# `e` is the test `is_eq(x,z)` and `hm2e : m2 == e`.
def PC.diff_head_false(m2: Bool, e: Bool, +x: Nat, +z: Nat, +q: +List<Nat>,
    +hm2e: {m2 == e : Bool},
    +he: {e == Nat.is_eq(x, z) : Bool}) ->
  {PC.diff_cons(m2, x, PC.without(z, q))
   == PC.without(z, PC.diff_cons(False{}, x, q)) : +List<Nat>}:
  match e:
    case True{}:
      +hxt : {Nat.is_eq(x, z) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_eq(x, z), he)
      +hexz : {x == z : Nat} =
        NatProof.NatPrf.is_eq_true(x, z, hxt)
      +hm2t : {m2 == True{} : Bool} =
        Equal.trans(Bool, m2, e, True{}, hm2e, {==})
      +eL : {PC.diff_cons(m2, x, PC.without(z, q)) == PC.without(z, q)
             : +List<Nat>} =
        PC.diff_cons_true(m2, x, PC.without(z, q), hm2t)
      +e1 : {PC.without(z, x <> q) == PC.without(z, z <> q) : +List<Nat>} =
        Equal.cong(Nat, +List<Nat>, zz => PC.without(z, zz <> q),
          x, z, hexz)
      +e2 : {PC.without(z, z <> q) == PC.without(z, q) : +List<Nat>} =
        PC.without_head(z, q)
      +eR : {PC.without(z, PC.diff_cons(False{}, x, q))
             == PC.without(z, q) : +List<Nat>} =
        Equal.trans(+List<Nat>, PC.without(z, PC.diff_cons(False{}, x, q)),
          PC.without(z, x <> q), PC.without(z, q),
          Equal.cong(+List<Nat>, +List<Nat>, zz => PC.without(z, zz),
            PC.diff_cons(False{}, x, q), x <> q,
            PC.diff_cons_false(False{}, x, q, {==})),
          Equal.trans(+List<Nat>, PC.without(z, x <> q),
            PC.without(z, z <> q), PC.without(z, q), e1, e2))
      Equal.trans(+List<Nat>, PC.diff_cons(m2, x, PC.without(z, q)),
        PC.without(z, q), PC.without(z, PC.diff_cons(False{}, x, q)),
        eL, Equal.sym(+List<Nat>, PC.without(z, PC.diff_cons(False{}, x, q)),
          PC.without(z, q), eR))
    case False{}:
      +hxf : {Nat.is_eq(x, z) == False{} : Bool} =
        Equal.sym(Bool, False{}, Nat.is_eq(x, z), he)
      +hzxf : {Nat.is_eq(z, x) == False{} : Bool} =
        CNL.CNL.is_eq_sym_false(x, z, hxf)
      +hm2f : {m2 == False{} : Bool} =
        Equal.trans(Bool, m2, e, False{}, hm2e, {==})
      +eL : {PC.diff_cons(m2, x, PC.without(z, q))
             == x <> PC.without(z, q) : +List<Nat>} =
        PC.diff_cons_false(m2, x, PC.without(z, q), hm2f)
      +hbf : {False{} == Nat.is_eq(z, x) : Bool} =
        Equal.sym(Bool, Nat.is_eq(z, x), False{}, hzxf)
      +eR0 : {PC.without(z, x <> q)
              == PC.without_cons(Nat.is_eq(z, x), z, x, PC.without(z, q),
                   {==}) : +List<Nat>} = {==}
      +eR1 : {PC.without_cons(Nat.is_eq(z, x), z, x, PC.without(z, q), {==})
              == PC.without_cons(False{}, z, x, PC.without(z, q), hbf)
              : +List<Nat>} =
        Equal.cong(Bool, +List<Nat>,
          bb => PC.without_cons(bb, z, x, PC.without(z, q), hbf),
          Nat.is_eq(z, x), False{}, hzxf)
      +eR2 : {PC.without_cons(False{}, z, x, PC.without(z, q), hbf)
              == x <> PC.without(z, q) : +List<Nat>} = {==}
      +eR : {PC.without(z, PC.diff_cons(False{}, x, q))
             == x <> PC.without(z, q) : +List<Nat>} =
        Equal.trans(+List<Nat>, PC.without(z, PC.diff_cons(False{}, x, q)),
          PC.without(z, x <> q), x <> PC.without(z, q),
          Equal.cong(+List<Nat>, +List<Nat>, zz => PC.without(z, zz),
            PC.diff_cons(False{}, x, q), x <> q,
            PC.diff_cons_false(False{}, x, q, {==})),
          Equal.trans(+List<Nat>, PC.without(z, x <> q),
            PC.without_cons(Nat.is_eq(z, x), z, x, PC.without(z, q), {==}),
            x <> PC.without(z, q), eR0,
            Equal.trans(+List<Nat>,
              PC.without_cons(Nat.is_eq(z, x), z, x, PC.without(z, q), {==}),
              PC.without_cons(False{}, z, x, PC.without(z, q), {==}),
              x <> PC.without(z, q), eR1, eR2)))
      Equal.trans(+List<Nat>, PC.diff_cons(m2, x, PC.without(z, q)),
        x <> PC.without(z, q), PC.without(z, PC.diff_cons(False{}, x, q)),
        eL, Equal.sym(+List<Nat>, PC.without(z, PC.diff_cons(False{}, x, q)),
          x <> PC.without(z, q), eR))

# The head case of `diff` commuting with `without`: with `m1` the cell's
# membership in `tl`, `m2` its membership in `snoc(z,tl)` and `e` the test
# `is_eq(x,z)`, the two sides agree.  `hm2` is `mem x (snoc z tl)` (from
# `DD.mem_snoc_eq`); every branch below is a constructor case of `m1`/`e`.
def PC.diff_head(m1: Bool, m2: Bool, e: Bool, +x: Nat, +z: Nat,
    +q: +List<Nat>,
    +hm2: {m2 == Bool.or(e, m1) : Bool},
    +he: {e == Nat.is_eq(x, z) : Bool}) ->
  {PC.diff_cons(m2, x, PC.without(z, q))
   == PC.without(z, PC.diff_cons(m1, x, q)) : +List<Nat>}:
  match m1:
    case True{}:
      +hm2t : {m2 == True{} : Bool} =
        Equal.trans(Bool, m2, Bool.or(e, True{}), True{}, hm2, {==})
      +eL : {PC.diff_cons(m2, x, PC.without(z, q)) == PC.without(z, q)
             : +List<Nat>} =
        PC.diff_cons_true(m2, x, PC.without(z, q), hm2t)
      +eR0 : {PC.diff_cons(True{}, x, q) == q : +List<Nat>} =
        PC.diff_cons_true(True{}, x, q, {==})
      +eR : {PC.without(z, PC.diff_cons(True{}, x, q)) == PC.without(z, q)
             : +List<Nat>} =
        Equal.cong(+List<Nat>, +List<Nat>, zz => PC.without(z, zz),
          PC.diff_cons(True{}, x, q), q, eR0)
      Equal.trans(+List<Nat>, PC.diff_cons(m2, x, PC.without(z, q)),
        PC.without(z, q), PC.without(z, PC.diff_cons(True{}, x, q)),
        eL, Equal.sym(+List<Nat>, PC.without(z, PC.diff_cons(True{}, x, q)),
          PC.without(z, q), eR))
    case False{}:
      +hm2e : {m2 == e : Bool} =
        Equal.trans(Bool, m2, Bool.or(e, False{}), e, hm2, DD.DD.or_false_r(e))
      PC.diff_head_false(m2, e, x, z, q, hm2e, he)

# `diff` is insensitive to how the exclusion list was built up, so it commutes
# with appending one code: `diff(xs, snoc(z,tl)) = without(z, diff(xs,tl))`.
def PC.diff_snoc(+xs: +List<Nat>, +z: Nat, +tl: +List<Nat>) ->
  {PC.diff(xs, CR.CR.snoc(z, tl))
   == PC.without(z, PC.diff(xs, tl)) : +List<Nat>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      +ih : {PC.diff(rest, CR.CR.snoc(z, tl))
             == PC.without(z, PC.diff(rest, tl)) : +List<Nat>} =
        PC.diff_snoc(rest, z, tl)
      +m1 : Bool = CR.CR.mem(x, tl)
      +m2 : Bool = CR.CR.mem(x, CR.CR.snoc(z, tl))
      +e : Bool = Nat.is_eq(x, z)
      +hm2 : {m2 == Bool.or(e, m1) : Bool} = DD.DD.mem_snoc_eq(x, z, tl)
      +he : {e == Nat.is_eq(x, z) : Bool} = {==}
      +eL : {PC.diff(x <> rest, CR.CR.snoc(z, tl))
             == PC.diff_cons(m2, x, PC.without(z, PC.diff(rest, tl)))
             : +List<Nat>} =
        Equal.cong(+List<Nat>, +List<Nat>,
          zz => PC.diff_cons(m2, x, zz),
          PC.diff(rest, CR.CR.snoc(z, tl)), PC.without(z, PC.diff(rest, tl)), ih)
      +eR : {PC.diff_cons(m2, x, PC.without(z, PC.diff(rest, tl)))
             == PC.without(z, PC.diff_cons(m1, x, PC.diff(rest, tl)))
             : +List<Nat>} =
        PC.diff_head(m1, m2, e, x, z, PC.diff(rest, tl), hm2, he)
      Equal.trans(+List<Nat>, PC.diff(x <> rest, CR.CR.snoc(z, tl)),
        PC.diff_cons(m2, x, PC.without(z, PC.diff(rest, tl))),
        PC.without(z, PC.diff(x <> rest, tl)), eL,
        Equal.trans(+List<Nat>,
          PC.diff_cons(m2, x, PC.without(z, PC.diff(rest, tl))),
          PC.without(z, PC.diff_cons(m1, x, PC.diff(rest, tl))),
          PC.without(z, PC.diff(x <> rest, tl)), eR,
          Equal.cong(+List<Nat>, +List<Nat>, zz => PC.without(z, zz),
            PC.diff_cons(m1, x, PC.diff(rest, tl)),
            PC.diff(x <> rest, tl), {==})))
