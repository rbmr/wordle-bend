# The tuple insertion sort of `src/fast/p12.bend` (`sort3`, `ins_go`,
# `sort_go`) and the copy `cpt`.
#
# A tuple is three consecutive cells (lb, exp, g) and `tgt` is the
# lexicographic "greater" on the three keys. This module starts from the data
# side: a triple of U32 keys, the same lexicographic order as a decision, a
# list view of the tuple buffer and a pure insertion sort that mirrors the
# code. The loop lemmas then relate the phase machine to the pure sort.
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_u32.bend as FU
import ./fast_arith.bend as FA
import ./fast_geo.bend as GL
import ./fast_view.bend as EV
import ../src/fast/p12.bend as P
import ../src/fast/arith.bend as A

# ---------------------------------------------------------------------------
# Key triples and the lexicographic order
# ---------------------------------------------------------------------------

# A tuple: the lower bound, the expected value and the guess index.
type PS.Tri is Data:
  T{p: U32, e: U32, g: U32}

# The three keys as a list, so one lexicographic recursion covers the whole
# tuple and the componentwise case analysis rests on Nat comparisons, which
# reduce on their constructors.
def PS.keys(x: PS.Tri) -> +List<Nat>:
  match x:
    case T{p, e, g}:
      U32.to_nat(p) <> (U32.to_nat(e) <> (U32.to_nat(g) <> Nil{}))

# Lexicographic compare as a decision: the first non-equal component decides.
def PS.cmpp(c: Cmp, d: Cmp, e: Cmp) -> Cmp:
  match c:
    case LT{}:
      LT{}
    case GT{}:
      GT{}
    case EQ{}:
      match d:
        case LT{}:
          LT{}
        case GT{}:
          GT{}
        case EQ{}:
          e

# Lexicographic compare of two key lists. A shorter list is smaller; the code
# always compares lists of the same length.
def PS.llex(xs: +List<Nat>, ys: +List<Nat>) -> Cmp:
  match xs ys:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} Con{k, u}:
      LT{}
    case Con{h, t} Nil{}:
      GT{}
    case Con{h, t} Con{k, u}:
      PS.cmpp(Nat.cmp(h, k), PS.llex(t, u), EQ{})

# `tgt_b(x, y)`: the tuple x is strictly greater by (lb, exp, g).
def PS.tgt_b(x: PS.Tri, y: PS.Tri) -> Bool:
  Cmp.is_gt(PS.llex(PS.keys(x), PS.keys(y)))

# `le(x, y)`: x is smaller or equal, the negation of `tgt_b`.
def PS.le(x: PS.Tri, y: PS.Tri) -> Bool:
  Cmp.is_le(PS.llex(PS.keys(x), PS.keys(y)))

# ---------------------------------------------------------------------------
# Cmp algebra
# ---------------------------------------------------------------------------

def PS.is_le_not_gt(c: Cmp) ->
  {Cmp.is_le(c) == Bool.not(Cmp.is_gt(c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# `le` gives "not greater".
def PS.not_gt_of_le(c: Cmp, +h: {Cmp.is_le(c) == True{} : Bool}) ->
  {Cmp.is_gt(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({Cmp.is_gt(GT{}) == False{} : Bool},
        Logic.Proof.false_ne_true(h))

# "not greater" gives `le`.
def PS.le_of_not_gt(c: Cmp, +h: {Cmp.is_gt(c) == False{} : Bool}) ->
  {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({Cmp.is_le(GT{}) == True{} : Bool},
        Logic.Proof.true_ne_false(h))

# A greater comparison excludes `le`.
def PS.not_le_of_gt(c: Cmp, +h: {Cmp.is_gt(c) == True{} : Bool}) ->
  {Cmp.is_le(c) == False{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({Cmp.is_le(LT{}) == False{} : Bool},
        Logic.Proof.false_ne_true(h))
    case EQ{}:
      Empty.absurd({Cmp.is_le(EQ{}) == False{} : Bool},
        Logic.Proof.false_ne_true(h))
    case GT{}:
      {==}

# The comparison of the tails of two lists.
def PS.llex_tail(xs: +List<Nat>, ys: +List<Nat>) -> Cmp:
  match xs ys:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} Con{k, u}:
      LT{}
    case Con{h, t} Nil{}:
      GT{}
    case Con{h, t} Con{k, u}:
      PS.llex(t, u)

# ---------------------------------------------------------------------------
# Nat comparisons as values
# ---------------------------------------------------------------------------
#
# The lexicographic recursion matches the components as Nats, so it asks for
# the comparison of two components as a `Cmp` parameter and recovers the Nat
# relation from the parameter's own shape.

# `a == b` from a comparison value `EQ`.
def PS.ncmp_eq(a: Nat, b: Nat,
    +h: {Cmp.is_eq(Nat.cmp(a, b)) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      Empty.absurd({0n == 1n+bp : Nat}, Logic.Proof.false_ne_true(h))
    case 1n+ap 0n:
      Empty.absurd({1n+ap == 0n : Nat}, Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, x => 1n+x, ap, bp,
        PS.ncmp_eq(ap, bp, h))

# `a < b` from a comparison value `LT`.
def PS.ncmp_lt(a: Nat, b: Nat,
    +h: {Cmp.is_lt(Nat.cmp(a, b)) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  h

# `a <= b` from a comparison value `LT` or `EQ`.
def PS.ncmp_le(a: Nat, b: Nat,
    +h: {Cmp.is_le(Nat.cmp(a, b)) == True{} : Bool}) ->
  {Nat.is_le(a, b) == True{} : Bool}:
  h

# A comparison value that is `LT` is `LT`.
def PS.cmp_lt_val(c: Cmp, +h: {Cmp.is_lt(c) == True{} : Bool}) ->
  {c == LT{} : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({EQ{} == LT{} : Cmp}, Logic.Proof.false_ne_true(h))
    case GT{}:
      Empty.absurd({GT{} == LT{} : Cmp}, Logic.Proof.false_ne_true(h))

# A comparison value that is `EQ` is `EQ`.
def PS.cmp_eq_val(c: Cmp, +h: {Cmp.is_eq(c) == True{} : Bool}) ->
  {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      Empty.absurd({LT{} == EQ{} : Cmp}, Logic.Proof.false_ne_true(h))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({GT{} == EQ{} : Cmp}, Logic.Proof.false_ne_true(h))

# The comparison of a component with itself is `EQ`.
def PS.ncmp_self(a: Nat) -> {Nat.cmp(a, a) == EQ{} : Cmp}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      PS.ncmp_self(ap)

# The comparison with its arguments swapped.
def PS.cswap(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

def PS.ncmp_swap(a: Nat, b: Nat) ->
  {Nat.cmp(b, a) == PS.cswap(Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      PS.ncmp_swap(ap, bp)

def PS.cmpp_swap(c: Cmp, d: Cmp, e: Cmp) ->
  {PS.cmpp(PS.cswap(c), PS.cswap(d), PS.cswap(e))
   == PS.cswap(PS.cmpp(c, d, e)) : Cmp}:
  match c:
    case LT{}:
      {==}
    case GT{}:
      {==}
    case EQ{}:
      match d:
        case LT{}:
          {==}
        case GT{}:
          {==}
        case EQ{}:
          {==}

# Swapping the two lists swaps the decision.
def PS.llex_swap(xs: +List<Nat>, ys: +List<Nat>) ->
  {PS.llex(ys, xs) == PS.cswap(PS.llex(xs, ys)) : Cmp}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{k, u}:
      {==}
    case Con{h, t} Nil{}:
      {==}
    case Con{+h, +t} Con{+k, +u}:
      +e1 : {Nat.cmp(k, h) == PS.cswap(Nat.cmp(h, k)) : Cmp} =
        PS.ncmp_swap(h, k)
      +e2 : {PS.llex(u, t) == PS.cswap(PS.llex(t, u)) : Cmp} =
        PS.llex_swap(t, u)
      Equal.trans(Cmp,
        PS.cmpp(Nat.cmp(k, h), PS.llex(u, t), EQ{}),
        PS.cmpp(PS.cswap(Nat.cmp(h, k)), PS.cswap(PS.llex(t, u)), EQ{}),
        PS.cswap(PS.cmpp(Nat.cmp(h, k), PS.llex(t, u), EQ{})),
        Equal.trans(Cmp,
          PS.cmpp(Nat.cmp(k, h), PS.llex(u, t), EQ{}),
          PS.cmpp(PS.cswap(Nat.cmp(h, k)), PS.llex(u, t), EQ{}),
          PS.cmpp(PS.cswap(Nat.cmp(h, k)), PS.cswap(PS.llex(t, u)), EQ{}),
          Equal.cong(Cmp, Cmp, x => PS.cmpp(x, PS.llex(u, t), EQ{}),
            Nat.cmp(k, h), PS.cswap(Nat.cmp(h, k)), e1),
          Equal.cong(Cmp, Cmp,
            x => PS.cmpp(PS.cswap(Nat.cmp(h, k)), x, EQ{}),
            PS.llex(u, t), PS.cswap(PS.llex(t, u)), e2)),
        PS.cmpp_swap(Nat.cmp(h, k), PS.llex(t, u), EQ{}))
