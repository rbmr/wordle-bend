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
import ./fast_tbl.bend as FT
import ./fast_mul.bend as FM
import ./classbound_nat.bend as CB
import ./fast_geo.bend as GL
import ./fast_view.bend as EV
import ./fast_ttw.bend as TW
import ./fast_wcopy.bend as WC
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

# `cmpp` with an `EQ` head and an `EQ` filler is the identity.
def PS.cmpp_id(d: Cmp) -> {PS.cmpp(EQ{}, d, EQ{}) == d : Cmp}:
  match d:
    case LT{}:
      {==}
    case GT{}:
      {==}
    case EQ{}:
      {==}

# The first key of a list, zero for the empty list.
def PS.hd(xs: +List<Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      h

# `a < b` from the comparison value and its flag.
def PS.nlt_val(+a: Nat, +b: Nat, c: Cmp, +e: {Nat.cmp(a, b) == c : Cmp},
    +h: {Cmp.is_lt(c) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, b), Cmp.is_lt(c), True{},
    Equal.cong(Cmp, Bool, Cmp.is_lt, Nat.cmp(a, b), c, e), h)

# `a <= b` from the comparison value and its flag.
def PS.nle_val(+a: Nat, +b: Nat, c: Cmp, +e: {Nat.cmp(a, b) == c : Cmp},
    +h: {Cmp.is_le(c) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(a, b), Cmp.is_le(c), True{},
    Equal.cong(Cmp, Bool, Cmp.is_le, Nat.cmp(a, b), c, e), h)

# `a == b` from the comparison value and its flag.
def PS.neq_val(+a: Nat, +b: Nat, c: Cmp, +e: {Nat.cmp(a, b) == c : Cmp},
    +h: {Cmp.is_eq(c) == True{} : Bool}) -> {a == b : Nat}:
  PS.ncmp_eq(a, b,
    Equal.trans(Bool, Cmp.is_eq(Nat.cmp(a, b)), Cmp.is_eq(c), True{},
      Equal.cong(Cmp, Bool, Cmp.is_eq, Nat.cmp(a, b), c, e), h))

# `a < c` from `a < b` and `b == c`.
def PS.nlt_snd(+a: Nat, +b: Nat, +c: Nat, +e: {b == c : Nat},
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, c), Nat.is_lt(a, b), True{},
    Equal.sym(Bool, Nat.is_lt(a, b), Nat.is_lt(a, c),
      Equal.cong(Nat, Bool, x => Nat.is_lt(a, x), b, c, e)), h)

# `a < c` from `a == b` and `b < c`.
def PS.nlt_fst(+a: Nat, +b: Nat, +c: Nat, +e: {a == b : Nat},
    +h: {Nat.is_lt(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, c), Nat.is_lt(b, c), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, c), a, b, e), h)

# `cmp(a, b) == EQ` from `a == b`.
def PS.ncmp_eq_of(+a: Nat, +b: Nat, +e: {a == b : Nat}) ->
  {Nat.cmp(a, b) == EQ{} : Cmp}:
  Equal.trans(Cmp, Nat.cmp(a, b), Nat.cmp(a, a), EQ{},
    Equal.cong(Nat, Cmp, x => Nat.cmp(a, x), b, a, Equal.sym(Nat, a, b, e)),
    PS.ncmp_self(a))

# A comparison already in the head is the whole decision.
def PS.le_cmpp_fst(ab: Cmp, c: Cmp, +e: {ab == c : Cmp}, d: Cmp, f: Cmp,
    +h: {Cmp.is_le(PS.cmpp(ab, d, f)) == True{} : Bool}) ->
  {Cmp.is_le(PS.cmpp(c, d, f)) == True{} : Bool}:
  Equal.trans(Bool, Cmp.is_le(PS.cmpp(c, d, f)),
    Cmp.is_le(PS.cmpp(ab, d, f)), True{},
    Equal.sym(Bool, Cmp.is_le(PS.cmpp(ab, d, f)),
      Cmp.is_le(PS.cmpp(c, d, f)),
      Equal.cong(Cmp, Bool, x => Cmp.is_le(PS.cmpp(x, d, f)), ab, c, e)), h)

# The strict-order leaf: `cmp(h, z) == LT` from the two head facts.
def PS.lt_leaf(+h: Nat, +z: Nat, +t: +List<Nat>, +w: +List<Nat>,
    g: Cmp, +eg: {Nat.cmp(h, z) == g : Cmp},
    +hz: {Nat.is_lt(h, z) == True{} : Bool}) ->
  {Cmp.is_le(PS.cmpp(Nat.cmp(h, z), PS.llex(t, w), EQ{})) == True{} : Bool}:
  +gl : {Cmp.is_lt(g) == True{} : Bool} =
    Equal.trans(Bool, Cmp.is_lt(g), Nat.is_lt(h, z), True{},
      Equal.sym(Bool, Nat.is_lt(h, z), Cmp.is_lt(g),
        Equal.cong(Cmp, Bool, Cmp.is_lt, Nat.cmp(h, z), g, eg)), hz)
  +gv : {Nat.cmp(h, z) == LT{} : Cmp} =
    Equal.trans(Cmp, Nat.cmp(h, z), g, LT{}, eg, PS.cmp_lt_val(g, gl))
  Equal.trans(Bool, Cmp.is_le(PS.cmpp(Nat.cmp(h, z), PS.llex(t, w), EQ{})),
    Cmp.is_le(PS.cmpp(LT{}, PS.llex(t, w), EQ{})), True{},
    Equal.cong(Cmp, Bool, x => Cmp.is_le(PS.cmpp(x, PS.llex(t, w), EQ{})),
      Nat.cmp(h, z), LT{}, gv),
    {==})

# Lexicographic `<=` is transitive. The three head comparisons are parameters,
# so the `Nat` components can be matched as constructors and the leaves reduce.
def PS.llex_le_trans(xs: +List<Nat>, ys: +List<Nat>, zs: +List<Nat>,
    c: Cmp, +ec: {Nat.cmp(PS.hd(xs), PS.hd(ys)) == c : Cmp},
    f: Cmp, +ef: {Nat.cmp(PS.hd(ys), PS.hd(zs)) == f : Cmp},
    g: Cmp, +eg: {Nat.cmp(PS.hd(xs), PS.hd(zs)) == g : Cmp},
    +h1: {Cmp.is_le(PS.llex(xs, ys)) == True{} : Bool},
    +h2: {Cmp.is_le(PS.llex(ys, zs)) == True{} : Bool}) ->
  {Cmp.is_le(PS.llex(xs, zs)) == True{} : Bool}:
  match xs ys zs:
    case Nil{} Nil{} Nil{}:
      {==}
    case Nil{} Nil{} Con{z, w}:
      {==}
    case Nil{} Con{k, u} Nil{}:
      {==}
    case Nil{} Con{k, u} Con{z, w}:
      {==}
    case Con{h, t} Nil{} Nil{}:
      Empty.absurd({Cmp.is_le(PS.llex(Con{h, t}, Nil{})) == True{} : Bool},
        Logic.Proof.false_ne_true(h1))
    case Con{h, t} Nil{} Con{z, w}:
      Empty.absurd({Cmp.is_le(PS.llex(Con{h, t}, Con{z, w})) == True{} : Bool},
        Logic.Proof.false_ne_true(h1))
    case Con{h, t} Con{k, u} Nil{}:
      Empty.absurd({Cmp.is_le(PS.llex(Con{h, t}, Nil{})) == True{} : Bool},
        Logic.Proof.false_ne_true(h2))
    case Con{+h, +t} Con{+k, +u} Con{+z, +w}:
      match c:
        case GT{}:
          Empty.absurd(
            {Cmp.is_le(PS.cmpp(Nat.cmp(h, z), PS.llex(t, w), EQ{})) == True{}
             : Bool},
            Logic.Proof.false_ne_true(
              PS.le_cmpp_fst(Nat.cmp(h, k), c, ec, PS.llex(t, u), EQ{}, h1)))
        case LT{}:
          match f:
            case GT{}:
              Empty.absurd(
                {Cmp.is_le(PS.cmpp(Nat.cmp(h, z), PS.llex(t, w), EQ{})) == True{}
                 : Bool},
                Logic.Proof.false_ne_true(
                  PS.le_cmpp_fst(Nat.cmp(k, z), f, ef, PS.llex(u, w), EQ{}, h2)))
            case LT{}:
              PS.lt_leaf(h, z, t, w, g, eg,
                NatProof.Nat.is_lt_le_trans(h, k, z,
                  PS.nlt_val(h, k, c, ec, {==}),
                  NatProof.Nat.is_le_of_lt(k, z,
                    PS.nlt_val(k, z, f, ef, {==}))))
            case EQ{}:
              PS.lt_leaf(h, z, t, w, g, eg,
                PS.nlt_snd(h, k, z, PS.neq_val(k, z, f, ef, {==}),
                  PS.nlt_val(h, k, c, ec, {==})))
        case EQ{}:
          match f:
            case GT{}:
              Empty.absurd(
                {Cmp.is_le(PS.cmpp(Nat.cmp(h, z), PS.llex(t, w), EQ{})) == True{}
                 : Bool},
                Logic.Proof.false_ne_true(
                  PS.le_cmpp_fst(Nat.cmp(k, z), f, ef, PS.llex(u, w), EQ{}, h2)))
            case LT{}:
              PS.lt_leaf(h, z, t, w, g, eg,
                PS.nlt_fst(h, k, z, PS.neq_val(h, k, c, ec, {==}),
                  PS.nlt_val(k, z, f, ef, {==})))
            case EQ{}:
              +ehk : {h == k : Nat} = PS.neq_val(h, k, c, ec, {==})
              +ekz : {k == z : Nat} = PS.neq_val(k, z, f, ef, {==})
              +ehz : {h == z : Nat} = Equal.trans(Nat, h, k, z, ehk, ekz)
              +hz0 : {Nat.cmp(h, z) == EQ{} : Cmp} =
                PS.ncmp_eq_of(h, z, ehz)
              +h1r : {Cmp.is_le(PS.cmpp(EQ{}, PS.llex(t, u), EQ{})) == True{}
                      : Bool} =
                PS.le_cmpp_fst(Nat.cmp(h, k), c, ec, PS.llex(t, u), EQ{}, h1)
              +h2r : {Cmp.is_le(PS.cmpp(EQ{}, PS.llex(u, w), EQ{})) == True{}
                      : Bool} =
                PS.le_cmpp_fst(Nat.cmp(k, z), f, ef, PS.llex(u, w), EQ{}, h2)
              +h1x : {Cmp.is_le(PS.llex(t, u)) == True{} : Bool} =
                Equal.trans(Bool, Cmp.is_le(PS.llex(t, u)),
                  Cmp.is_le(PS.cmpp(EQ{}, PS.llex(t, u), EQ{})), True{},
                  Equal.sym(Bool, Cmp.is_le(PS.cmpp(EQ{}, PS.llex(t, u), EQ{})),
                    Cmp.is_le(PS.llex(t, u)), Equal.cong(Cmp, Bool, Cmp.is_le,
                      PS.cmpp(EQ{}, PS.llex(t, u), EQ{}), PS.llex(t, u),
                      PS.cmpp_id(PS.llex(t, u)))),
                  h1r)
              +h2x : {Cmp.is_le(PS.llex(u, w)) == True{} : Bool} =
                Equal.trans(Bool, Cmp.is_le(PS.llex(u, w)),
                  Cmp.is_le(PS.cmpp(EQ{}, PS.llex(u, w), EQ{})), True{},
                  Equal.sym(Bool, Cmp.is_le(PS.cmpp(EQ{}, PS.llex(u, w), EQ{})),
                    Cmp.is_le(PS.llex(u, w)), Equal.cong(Cmp, Bool, Cmp.is_le,
                      PS.cmpp(EQ{}, PS.llex(u, w), EQ{}), PS.llex(u, w),
                      PS.cmpp_id(PS.llex(u, w)))),
                  h2r)
              Equal.trans(Bool,
                Cmp.is_le(PS.cmpp(Nat.cmp(h, z), PS.llex(t, w), EQ{})),
                Cmp.is_le(PS.cmpp(EQ{}, PS.llex(t, w), EQ{})), True{},
                Equal.cong(Cmp, Bool,
                  x => Cmp.is_le(PS.cmpp(x, PS.llex(t, w), EQ{})),
                  Nat.cmp(h, z), EQ{}, hz0),
                Equal.trans(Bool,
                  Cmp.is_le(PS.cmpp(EQ{}, PS.llex(t, w), EQ{})),
                  Cmp.is_le(PS.llex(t, w)), True{},
                  Equal.cong(Cmp, Bool, Cmp.is_le,
                    PS.cmpp(EQ{}, PS.llex(t, w), EQ{}), PS.llex(t, w),
                    PS.cmpp_id(PS.llex(t, w))),
                  PS.llex_le_trans(t, u, w,
                    Nat.cmp(PS.hd(t), PS.hd(u)), {==},
                    Nat.cmp(PS.hd(u), PS.hd(w)), {==},
                    Nat.cmp(PS.hd(t), PS.hd(w)), {==}, h1x, h2x)))

# ---------------------------------------------------------------------------
# The order on triples
# ---------------------------------------------------------------------------

# `a < c` from `a < b` and `b <= c` on the key lists.
def PS.le_trans(+a: PS.Tri, +b: PS.Tri, +d: PS.Tri,
    +h1: {PS.le(a, b) == True{} : Bool},
    +h2: {PS.le(b, d) == True{} : Bool}) ->
  {PS.le(a, d) == True{} : Bool}:
  PS.llex_le_trans(PS.keys(a), PS.keys(b), PS.keys(d),
    Nat.cmp(PS.hd(PS.keys(a)), PS.hd(PS.keys(b))), {==},
    Nat.cmp(PS.hd(PS.keys(b)), PS.hd(PS.keys(d))), {==},
    Nat.cmp(PS.hd(PS.keys(a)), PS.hd(PS.keys(d))), {==}, h1, h2)

# `is_gt` of the swapped decision is `is_lt`.
def PS.is_gt_swap(c: Cmp) -> {Cmp.is_gt(PS.cswap(c)) == Cmp.is_lt(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# A decision that is `GT` is not `LT`.
def PS.is_lt_false_of_gt(c: Cmp, +h: {Cmp.is_gt(c) == True{} : Bool}) ->
  {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({Cmp.is_lt(LT{}) == False{} : Bool},
        Logic.Proof.false_ne_true(h))
    case EQ{}:
      Empty.absurd({Cmp.is_lt(EQ{}) == False{} : Bool},
        Logic.Proof.false_ne_true(h))
    case GT{}:
      {==}

# Two tuples compare the same way as their swapped key lists.
def PS.tgt_swap_false(+x: PS.Tri, +y: PS.Tri,
    +h: {PS.tgt_b(x, y) == True{} : Bool}) ->
  {PS.tgt_b(y, x) == False{} : Bool}:
  +c0 : Cmp = PS.llex(PS.keys(x), PS.keys(y))
  Equal.trans(Bool, PS.tgt_b(y, x),
    Cmp.is_gt(PS.cswap(c0)), False{},
    Equal.cong(Cmp, Bool, Cmp.is_gt, PS.llex(PS.keys(y), PS.keys(x)),
      PS.cswap(c0), PS.llex_swap(PS.keys(x), PS.keys(y))),
    Equal.trans(Bool, Cmp.is_gt(PS.cswap(c0)), Cmp.is_lt(c0), False{},
      PS.is_gt_swap(c0),
      PS.is_lt_false_of_gt(c0,
        Equal.trans(Bool, Cmp.is_gt(c0), PS.tgt_b(x, y), True{},
          Equal.cong(Cmp, Bool, Cmp.is_gt, c0,
            PS.llex(PS.keys(x), PS.keys(y)), {==}),
          h))))

# A tuple below another is at most it.
def PS.le_of_tgt(+x: PS.Tri, +y: PS.Tri,
    +h: {PS.tgt_b(y, x) == True{} : Bool}) -> {PS.le(x, y) == True{} : Bool}:
  PS.le_of_not_gt(PS.llex(PS.keys(x), PS.keys(y)),
    Equal.trans(Bool, Cmp.is_gt(PS.llex(PS.keys(x), PS.keys(y))),
      PS.tgt_b(x, y), False{},
      {==}, PS.tgt_swap_false(y, x, h)))

# ---------------------------------------------------------------------------
# Sortedness, counting and the pure insertion sort
# ---------------------------------------------------------------------------

# No adjacent pair is out of order.
def PS.SortedT(t: +List<PS.Tri>, h: PS.Tri) -> Bool:
  match t:
    case Nil{}:
      True{}
    case Con{+k, u}:
      Bool.and(PS.le(h, k), PS.SortedT(u, k))

def PS.Sorted(xs: +List<PS.Tri>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      PS.SortedT(t, h)

# Equality of two tuples.
def PS.eq3(x: PS.Tri, y: PS.Tri) -> Bool:
  Cmp.is_eq(PS.llex(PS.keys(x), PS.keys(y)))

# The head decision of an insertion, `False` for the empty list.
def PS.gt_hd(xs: +List<PS.Tri>, x: PS.Tri) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      PS.tgt_b(h, x)

# A list conditional, so the insertion can branch on a computed decision.
def PS.ifl(x: +List<PS.Tri>, b: Bool, y: +List<PS.Tri>) -> +List<PS.Tri>:
  match b:
    case True{}:
      x
    case False{}:
      y

# Insert x into xs, moving left while the previous tuple is greater.
def PS.ins(+x: PS.Tri, xs: +List<PS.Tri>) -> +List<PS.Tri>:
  match xs:
    case Nil{}:
      x <> Nil{}
    case Con{+h, +t}:
      PS.ifl(x <> (h <> t), PS.tgt_b(h, x), h <> PS.ins(x, t))

# The one-step unfolding of `PS.ins` at a head decision.
def PS.ins_step(+x: PS.Tri, +h: PS.Tri, +t: +List<PS.Tri>, b: Bool,
    +eb: {PS.tgt_b(h, x) == b : Bool}) ->
  {PS.ins(x, Con{h, t})
   == PS.ifl(x <> (h <> t), b, h <> PS.ins(x, t)) : +List<PS.Tri>}:
  Equal.cong(Bool, +List<PS.Tri>,
    y => PS.ifl(x <> (h <> t), y, h <> PS.ins(x, t)),
    PS.tgt_b(h, x), b, eb)

# Number of occurrences of x.
def PS.cnt(+x: PS.Tri, xs: +List<PS.Tri>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, +t}:
      Nat.add(FU.FU.b2n(PS.eq3(h, x)), PS.cnt(x, t))

# Length.
def PS.len(xs: +List<PS.Tri>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      Nat.add(1n, PS.len(t))

# Left fold of the insertion: the pure sort.
def PS.fold(xs: +List<PS.Tri>, acc: +List<PS.Tri>) -> +List<PS.Tri>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      PS.fold(t, PS.ins(h, acc))

def PS.isort(xs: +List<PS.Tri>) -> +List<PS.Tri>:
  PS.fold(xs, Nil{})

# ---------------------------------------------------------------------------
# The pure sort: sortedness
# ---------------------------------------------------------------------------

# Inserting below the prefix keeps the prefix's sortedness. `b` is the decision
# at the head of the tail, passed as a parameter so it can be cased.
def PS.ins_pre(xs: +List<PS.Tri>, +x: PS.Tri, +h: PS.Tri, b: Bool,
    +eb: {PS.gt_hd(xs, x) == b : Bool},
    +hl: {PS.SortedT(xs, h) == True{} : Bool},
    +hx: {PS.le(h, x) == True{} : Bool}) ->
  {PS.SortedT(PS.ins(x, xs), h) == True{} : Bool}:
  match xs b:
    case Nil{} _:
      Logic.Proof.and_intro(PS.le(h, x), True{}, hx, {==})
    case Con{+k, +u} True{}:
      +e0 : {PS.ins(x, Con{k, u})
             == PS.ifl(x <> (k <> u), True{}, k <> PS.ins(x, u))
             : +List<PS.Tri>} =
        PS.ins_step(x, k, u, True{}, eb)
      Equal.trans(Bool, PS.SortedT(PS.ins(x, Con{k, u}), h),
        PS.SortedT(x <> (k <> u), h), True{},
        Equal.cong(+List<PS.Tri>, Bool, y => PS.SortedT(y, h),
          PS.ins(x, Con{k, u}),
          PS.ifl(x <> (k <> u), True{}, k <> PS.ins(x, u)), e0),
        Logic.Proof.and_intro(PS.le(h, x), PS.SortedT(Con{k, u}, x), hx,
          Logic.Proof.and_intro(PS.le(x, k), PS.SortedT(u, k),
            PS.le_of_tgt(x, k, eb),
            Logic.Proof.and_true_r(PS.le(h, k), PS.SortedT(u, k), hl))))
    case Con{+k, +u} False{}:
      +e0 : {PS.ins(x, Con{k, u})
             == PS.ifl(x <> (k <> u), False{}, k <> PS.ins(x, u))
             : +List<PS.Tri>} =
        PS.ins_step(x, k, u, False{}, eb)
      Equal.trans(Bool, PS.SortedT(PS.ins(x, Con{k, u}), h),
        PS.SortedT(k <> PS.ins(x, u), h), True{},
        Equal.cong(+List<PS.Tri>, Bool, y => PS.SortedT(y, h),
          PS.ins(x, Con{k, u}),
          PS.ifl(x <> (k <> u), False{}, k <> PS.ins(x, u)), e0),
        Logic.Proof.and_intro(PS.le(h, k), PS.SortedT(PS.ins(x, u), k),
          Logic.Proof.and_true_l(PS.le(h, k), PS.SortedT(u, k), hl),
          PS.ins_pre(u, x, k, PS.gt_hd(u, x), {==},
            Logic.Proof.and_true_r(PS.le(h, k), PS.SortedT(u, k), hl),
            PS.le_of_not_gt(PS.llex(PS.keys(k), PS.keys(x)), eb))))

# Sortedness of one insertion at the head of a list.
def PS.ins_top(+x: PS.Tri, +k: PS.Tri, +t: +List<PS.Tri>, b: Bool,
    +eb: {PS.tgt_b(k, x) == b : Bool},
    +hs: {PS.SortedT(t, k) == True{} : Bool}) ->
  {PS.Sorted(PS.ins(x, Con{k, t})) == True{} : Bool}:
  match b:
    case True{}:
      +e0 : {PS.ins(x, Con{k, t})
             == PS.ifl(x <> (k <> t), True{}, k <> PS.ins(x, t))
             : +List<PS.Tri>} =
        PS.ins_step(x, k, t, True{}, eb)
      Equal.trans(Bool, PS.Sorted(PS.ins(x, Con{k, t})),
        PS.Sorted(x <> (k <> t)), True{},
        Equal.cong(+List<PS.Tri>, Bool, y => PS.Sorted(y),
          PS.ins(x, Con{k, t}),
          PS.ifl(x <> (k <> t), True{}, k <> PS.ins(x, t)), e0),
        Logic.Proof.and_intro(PS.le(x, k), PS.SortedT(t, k),
          PS.le_of_tgt(x, k, eb), hs))
    case False{}:
      +e0 : {PS.ins(x, Con{k, t})
             == PS.ifl(x <> (k <> t), False{}, k <> PS.ins(x, t))
             : +List<PS.Tri>} =
        PS.ins_step(x, k, t, False{}, eb)
      Equal.trans(Bool, PS.Sorted(PS.ins(x, Con{k, t})),
        PS.Sorted(k <> PS.ins(x, t)), True{},
        Equal.cong(+List<PS.Tri>, Bool, y => PS.Sorted(y),
          PS.ins(x, Con{k, t}),
          PS.ifl(x <> (k <> t), False{}, k <> PS.ins(x, t)), e0),
        PS.ins_pre(t, x, k, PS.gt_hd(t, x), {==}, hs,
          PS.le_of_not_gt(PS.llex(PS.keys(k), PS.keys(x)), eb)))

# Insertion keeps a list sorted.
def PS.ins_sorted(+x: PS.Tri, +xs: +List<PS.Tri>,
    +hs: {PS.Sorted(xs) == True{} : Bool}) ->
  {PS.Sorted(PS.ins(x, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{k, t}:
      PS.ins_top(x, k, t, PS.tgt_b(k, x), {==}, hs)

# The fold keeps a sorted accumulator sorted.
def PS.fold_sorted(+xs: +List<PS.Tri>, +acc: +List<PS.Tri>,
    +ha: {PS.Sorted(acc) == True{} : Bool}) ->
  {PS.Sorted(PS.fold(xs, acc)) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{h, t}:
      PS.fold_sorted(t, PS.ins(h, acc), PS.ins_sorted(h, acc, ha))

def PS.isort_sorted(+xs: +List<PS.Tri>) ->
  {PS.Sorted(PS.isort(xs)) == True{} : Bool}:
  PS.fold_sorted(xs, Nil{}, {==})

# ---------------------------------------------------------------------------
# The pure sort: length and element counts
# ---------------------------------------------------------------------------

def PS.ins_len_c(x: PS.Tri, k: PS.Tri, t: +List<PS.Tri>, b: Bool,
    +eb: {PS.tgt_b(k, x) == b : Bool},
    +ih: {PS.len(PS.ins(x, t)) == Nat.add(1n, PS.len(t)) : Nat}) ->
  {PS.len(PS.ins(x, Con{k, t})) == Nat.add(1n, PS.len(Con{k, t})) : Nat}:
  match b:
    case True{}:
      Equal.cong(+List<PS.Tri>, Nat, y => PS.len(y), PS.ins(x, Con{k, t}),
        PS.ifl(x <> (k <> t), True{}, k <> PS.ins(x, t)),
        PS.ins_step(x, k, t, True{}, eb))
    case False{}:
      Equal.trans(Nat, PS.len(PS.ins(x, Con{k, t})),
        PS.len(PS.ifl(x <> (k <> t), False{}, k <> PS.ins(x, t))),
        Nat.add(1n, PS.len(Con{k, t})),
        Equal.cong(+List<PS.Tri>, Nat, y => PS.len(y), PS.ins(x, Con{k, t}),
          PS.ifl(x <> (k <> t), False{}, k <> PS.ins(x, t)),
          PS.ins_step(x, k, t, False{}, eb)),
        Equal.trans(Nat, PS.len(k <> PS.ins(x, t)), Nat.add(1n, PS.len(PS.ins(x, t))),
          Nat.add(1n, PS.len(Con{k, t})),
          {==},
          Equal.cong(Nat, Nat, z => Nat.add(1n, z), PS.len(PS.ins(x, t)),
            Nat.add(1n, PS.len(t)), ih)))

def PS.ins_len(+xs: +List<PS.Tri>, +x: PS.Tri) ->
  {PS.len(PS.ins(x, xs)) == Nat.add(1n, PS.len(xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{k, t}:
      PS.ins_len_c(x, k, t, PS.tgt_b(k, x), {==}, PS.ins_len(t, x))

def PS.fold_len(+xs: +List<PS.Tri>, +acc: +List<PS.Tri>) ->
  {PS.len(PS.fold(xs, acc)) == Nat.add(PS.len(acc), PS.len(xs)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(PS.len(acc), 0n), PS.len(acc),
        NatProof.NatPrf.add_zero(PS.len(acc)))
    case Con{h, t}:
      +ih : {PS.len(PS.fold(t, PS.ins(h, acc)))
             == Nat.add(PS.len(PS.ins(h, acc)), PS.len(t)) : Nat} =
        PS.fold_len(t, PS.ins(h, acc))
      +e1 : {Nat.add(PS.len(PS.ins(h, acc)), PS.len(t))
             == Nat.add(Nat.add(PS.len(acc), 1n), PS.len(t)) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(z, PS.len(t)),
          PS.len(PS.ins(h, acc)), Nat.add(PS.len(acc), 1n),
          Equal.trans(Nat, PS.len(PS.ins(h, acc)), Nat.add(1n, PS.len(acc)),
            Nat.add(PS.len(acc), 1n), PS.ins_len(acc, h),
            NatProof.NatPrf.add_comm(1n, PS.len(acc))))
      +e2 : {Nat.add(Nat.add(PS.len(acc), 1n), PS.len(t))
             == Nat.add(PS.len(acc), Nat.add(1n, PS.len(t))) : Nat} =
        NatProof.NatPrf.add_assoc(PS.len(acc), 1n, PS.len(t))
      Equal.trans(Nat, PS.len(PS.fold(t, PS.ins(h, acc))),
        Nat.add(PS.len(PS.ins(h, acc)), PS.len(t)),
        Nat.add(PS.len(acc), Nat.add(1n, PS.len(t))),
        ih, Equal.trans(Nat, Nat.add(PS.len(PS.ins(h, acc)), PS.len(t)),
          Nat.add(Nat.add(PS.len(acc), 1n), PS.len(t)),
          Nat.add(PS.len(acc), Nat.add(1n, PS.len(t))), e1, e2))

def PS.isort_len(+xs: +List<PS.Tri>) ->
  {PS.len(PS.isort(xs)) == PS.len(xs) : Nat}:
  Equal.trans(Nat, PS.len(PS.fold(xs, Nil{})),
    Nat.add(PS.len(Nil{}), PS.len(xs)), PS.len(xs),
    PS.fold_len(xs, Nil{}), {==})

# Nat addition: rotate the first two summands.
def PS.add_rot(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c),
    Nat.add(b, Nat.add(a, c)),
    Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)),
      NatProof.NatPrf.add_assoc(a, b, c)),
    Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(b, a), c),
      Nat.add(b, Nat.add(a, c)),
      Equal.cong(Nat, Nat, z => Nat.add(z, c), Nat.add(a, b), Nat.add(b, a),
        NatProof.NatPrf.add_comm(a, b)),
      NatProof.NatPrf.add_assoc(b, a, c)))

# Nat addition: `(a + b) + c == b + (a + c)`.
def PS.add_rot2(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.add(Nat.add(a, b), c) == Nat.add(b, Nat.add(a, c)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)),
    Nat.add(b, Nat.add(a, c)),
    NatProof.NatPrf.add_assoc(a, b, c), PS.add_rot(a, b, c))

# Number of occurrences of each tuple: the insertion adds one `x`.
def PS.ins_cnt_c(+x: PS.Tri, +y: PS.Tri, +k: PS.Tri, +t: +List<PS.Tri>, b: Bool,
    +eb: {PS.tgt_b(k, x) == b : Bool},
    +ih: {PS.cnt(y, PS.ins(x, t)) == PS.cnt(y, x <> t) : Nat}) ->
  {PS.cnt(y, PS.ins(x, Con{k, t})) == PS.cnt(y, x <> Con{k, t}) : Nat}:
  match b:
    case True{}:
      Equal.cong(+List<PS.Tri>, Nat, z => PS.cnt(y, z), PS.ins(x, Con{k, t}),
        PS.ifl(x <> (k <> t), True{}, k <> PS.ins(x, t)),
        PS.ins_step(x, k, t, True{}, eb))
    case False{}:
      +dh : Nat = FU.FU.b2n(PS.eq3(k, y))
      +dx : Nat = FU.FU.b2n(PS.eq3(x, y))
      Equal.trans(Nat, PS.cnt(y, PS.ins(x, Con{k, t})),
        PS.cnt(y, PS.ifl(x <> (k <> t), False{}, k <> PS.ins(x, t))),
        PS.cnt(y, x <> Con{k, t}),
        Equal.cong(+List<PS.Tri>, Nat, z => PS.cnt(y, z), PS.ins(x, Con{k, t}),
          PS.ifl(x <> (k <> t), False{}, k <> PS.ins(x, t)),
          PS.ins_step(x, k, t, False{}, eb)),
        Equal.trans(Nat,
          Nat.add(dh, PS.cnt(y, PS.ins(x, t))),
          Nat.add(dh, Nat.add(dx, PS.cnt(y, t))),
          Nat.add(dx, Nat.add(dh, PS.cnt(y, t))),
          Equal.cong(Nat, Nat, z => Nat.add(dh, z), PS.cnt(y, PS.ins(x, t)),
            PS.cnt(y, x <> t), ih),
          PS.add_rot(dh, dx, PS.cnt(y, t))))

def PS.ins_cnt(+xs: +List<PS.Tri>, +x: PS.Tri, +y: PS.Tri) ->
  {PS.cnt(y, PS.ins(x, xs)) == PS.cnt(y, x <> xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{k, t}:
      PS.ins_cnt_c(x, y, k, t, PS.tgt_b(k, x), {==}, PS.ins_cnt(t, x, y))

def PS.fold_cnt(+xs: +List<PS.Tri>, +acc: +List<PS.Tri>, +y: PS.Tri) ->
  {PS.cnt(y, PS.fold(xs, acc))
   == Nat.add(PS.cnt(y, acc), PS.cnt(y, xs)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(PS.cnt(y, acc), 0n), PS.cnt(y, acc),
        NatProof.NatPrf.add_zero(PS.cnt(y, acc)))
    case Con{h, t}:
      +dh : Nat = FU.FU.b2n(PS.eq3(h, y))
      +ih : {PS.cnt(y, PS.fold(t, PS.ins(h, acc)))
             == Nat.add(PS.cnt(y, PS.ins(h, acc)), PS.cnt(y, t)) : Nat} =
        PS.fold_cnt(t, PS.ins(h, acc), y)
      +e1 : {Nat.add(PS.cnt(y, PS.ins(h, acc)), PS.cnt(y, t))
             == Nat.add(Nat.add(dh, PS.cnt(y, acc)), PS.cnt(y, t)) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(z, PS.cnt(y, t)),
          PS.cnt(y, PS.ins(h, acc)), Nat.add(dh, PS.cnt(y, acc)),
          PS.ins_cnt(acc, h, y))
      +e2 : {Nat.add(Nat.add(dh, PS.cnt(y, acc)), PS.cnt(y, t))
             == Nat.add(PS.cnt(y, acc), Nat.add(dh, PS.cnt(y, t))) : Nat} =
        PS.add_rot2(dh, PS.cnt(y, acc), PS.cnt(y, t))
      Equal.trans(Nat, PS.cnt(y, PS.fold(t, PS.ins(h, acc))),
        Nat.add(PS.cnt(y, PS.ins(h, acc)), PS.cnt(y, t)),
        Nat.add(PS.cnt(y, acc), Nat.add(dh, PS.cnt(y, t))),
        ih, Equal.trans(Nat, Nat.add(PS.cnt(y, PS.ins(h, acc)), PS.cnt(y, t)),
          Nat.add(Nat.add(dh, PS.cnt(y, acc)), PS.cnt(y, t)),
          Nat.add(PS.cnt(y, acc), Nat.add(dh, PS.cnt(y, t))), e1, e2))

def PS.isort_cnt(+xs: +List<PS.Tri>, +y: PS.Tri) ->
  {PS.cnt(y, PS.isort(xs)) == PS.cnt(y, xs) : Nat}:
  Equal.trans(Nat, PS.cnt(y, PS.fold(xs, Nil{})),
    Nat.add(PS.cnt(y, Nil{}), PS.cnt(y, xs)), PS.cnt(y, xs),
    PS.fold_cnt(xs, Nil{}, y), {==})

# ---------------------------------------------------------------------------
# The buffer as a list of tuples
# ---------------------------------------------------------------------------

# The three keys of a tuple.
def PS.lb(x: PS.Tri) -> U32:
  match x:
    case T{p, e, g}:
      p

def PS.xp(x: PS.Tri) -> U32:
  match x:
    case T{p, e, g}:
      e

def PS.gi(x: PS.Tri) -> U32:
  match x:
    case T{p, e, g}:
      g

# The tuple whose three cells start at `base + 3j`.
def PS.tri_at(+m: EV.EV.Tr, +base: U32, +j: U32) -> PS.Tri:
  T{EV.EV.vget(m, U32.add(base, U32.mul(j, 3))),
    EV.EV.vget(m, U32.add(U32.add(base, U32.mul(j, 3)), 1)),
    EV.EV.vget(m, U32.add(U32.add(base, U32.mul(j, 3)), 2))}

# Append one tuple on the right.
def PS.snoc(xs: +List<PS.Tri>, x: PS.Tri) -> +List<PS.Tri>:
  match xs:
    case Nil{}:
      x <> Nil{}
    case Con{h, t}:
      h <> PS.snoc(t, x)

# The `count` tuples at `base`, in slot order.
def PS.tris(+m: EV.EV.Tr, +base: U32, count: Nat) -> +List<PS.Tri>:
  match count:
    case 0n:
      Nil{}
    case 1n++c:
      PS.snoc(PS.tris(m, base, c), PS.tri_at(m, base, U32.from_nat(c)))

# The tuple at slot j is the three cells the code reads.
def PS.tri_lb_get(a: Array<U32>, +base: U32, +j: U32) ->
  {PS.lb(PS.tri_at(EV.EV.view(a), base, j))
   == Arr.Arr.snd(Array<U32>, U32,
        Array.get(U32, a, U32.add(base, U32.mul(j, 3)))) : U32}:
  EV.EV.vget_view(a, U32.add(base, U32.mul(j, 3)))

def PS.tri_xp_get(a: Array<U32>, +base: U32, +j: U32) ->
  {PS.xp(PS.tri_at(EV.EV.view(a), base, j))
   == Arr.Arr.snd(Array<U32>, U32,
        Array.get(U32, a, U32.add(U32.add(base, U32.mul(j, 3)), 1))) : U32}:
  EV.EV.vget_view(a, U32.add(U32.add(base, U32.mul(j, 3)), 1))

def PS.tri_gi_get(a: Array<U32>, +base: U32, +j: U32) ->
  {PS.gi(PS.tri_at(EV.EV.view(a), base, j))
   == Arr.Arr.snd(Array<U32>, U32,
        Array.get(U32, a, U32.add(U32.add(base, U32.mul(j, 3)), 2))) : U32}:
  EV.EV.vget_view(a, U32.add(U32.add(base, U32.mul(j, 3)), 2))

# Appending one tuple adds one to the length.
def PS.snoc_len(xs: +List<PS.Tri>, x: PS.Tri) ->
  {PS.len(PS.snoc(xs, x)) == Nat.add(1n, PS.len(xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.trans(Nat, PS.len(h <> PS.snoc(t, x)),
        Nat.add(1n, PS.len(PS.snoc(t, x))), Nat.add(1n, PS.len(Con{h, t})),
        {==},
        Equal.cong(Nat, Nat, z => Nat.add(1n, z), PS.len(PS.snoc(t, x)),
          Nat.add(1n, PS.len(t)), PS.snoc_len(t, x)))

def PS.tris_len(+m: EV.EV.Tr, +base: U32, count: Nat) ->
  {PS.len(PS.tris(m, base, count)) == count : Nat}:
  match count:
    case 0n:
      {==}
    case 1n++c:
      Equal.trans(Nat, PS.len(PS.tris(m, base, 1n+c)),
        Nat.add(1n, PS.len(PS.tris(m, base, c))), 1n+c,
        PS.snoc_len(PS.tris(m, base, c), PS.tri_at(m, base, U32.from_nat(c))),
        Equal.cong(Nat, Nat, z => Nat.add(1n, z), PS.len(PS.tris(m, base, c)), c,
          PS.tris_len(m, base, c)))

# ---------------------------------------------------------------------------
# The code's `tgt` is the decision `PS.tgt_b`
# ---------------------------------------------------------------------------
#
# `A.tgt` composes the 0/1 predicates with `max` and `mul`; on 0/1 values
# those are `or` and `and` of the underlying Bools.

def PS.max01(a: Bool, b: Bool) ->
  {U32.max(FA.FA.b01(a), FA.FA.b01(b)) == FA.FA.b01(Bool.or(a, b)) : U32}:
  match a:
    case True{}:
      match b:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      match b:
        case True{}:
          {==}
        case False{}:
          {==}

def PS.mul01(a: Bool, b: Bool) ->
  {U32.mul(FA.FA.b01(a), FA.FA.b01(b)) == FA.FA.b01(Bool.and(a, b)) : U32}:
  match a:
    case True{}:
      match b:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      match b:
        case True{}:
          {==}
        case False{}:
          {==}

def PS.mul_cong(+x1: U32, +x2: U32, +y1: U32, +y2: U32,
    +e1: {x1 == x2 : U32}, +e2: {y1 == y2 : U32}) ->
  {U32.mul(x1, y1) == U32.mul(x2, y2) : U32}:
  Equal.trans(U32, U32.mul(x1, y1), U32.mul(x2, y1), U32.mul(x2, y2),
    Equal.cong(U32, U32, z => U32.mul(z, y1), x1, x2, e1),
    Equal.cong(U32, U32, z => U32.mul(x2, z), y1, y2, e2))

def PS.max_cong(+x1: U32, +x2: U32, +y1: U32, +y2: U32,
    +e1: {x1 == x2 : U32}, +e2: {y1 == y2 : U32}) ->
  {U32.max(x1, y1) == U32.max(x2, y2) : U32}:
  Equal.trans(U32, U32.max(x1, y1), U32.max(x2, y1), U32.max(x2, y2),
    Equal.cong(U32, U32, z => U32.max(z, y1), x1, x2, e1),
    Equal.cong(U32, U32, z => U32.max(x2, z), y1, y2, e2))

def PS.lexb(c1: Cmp, c2: Cmp, c3: Cmp) ->
  {Bool.or(Cmp.is_gt(c1),
           Bool.and(Cmp.is_eq(c1),
             Bool.or(Cmp.is_gt(c2),
               Bool.and(Cmp.is_eq(c2), Cmp.is_gt(c3)))))
   == Cmp.is_gt(PS.cmpp(c1, c2, c3)) : Bool}:
  match c1:
    case LT{}:
      {==}
    case GT{}:
      {==}
    case EQ{}:
      match c2:
        case LT{}:
          {==}
        case GT{}:
          {==}
        case EQ{}:
          match c3:
            case LT{}:
              {==}
            case EQ{}:
              {==}
            case GT{}:
              {==}

# The nested `cmpp` of the three keys is the flat one.
def PS.cmpp3(+c1: Cmp, +c2: Cmp, +c3: Cmp) ->
  {PS.cmpp(c1, PS.cmpp(c2, c3, EQ{}), EQ{}) == PS.cmpp(c1, c2, c3) : Cmp}:
  match c1:
    case LT{}:
      {==}
    case GT{}:
      {==}
    case EQ{}:
      match c2:
        case LT{}:
          {==}
        case GT{}:
          {==}
        case EQ{}:
          Equal.trans(Cmp, PS.cmpp(EQ{}, PS.cmpp(EQ{}, c3, EQ{}), EQ{}),
            PS.cmpp(EQ{}, c3, EQ{}), c3,
            PS.cmpp_id(PS.cmpp(EQ{}, c3, EQ{})), PS.cmpp_id(c3))

# The code's `tgt` on the six keys is the 0/1 form of the decision.
def PS.tgteq6(+a1: U32, +a2: U32, +a3: U32, +b1: U32, +b2: U32, +b3: U32,
    +ha1: {U32.is_lt(a1, 2147483648) == True{} : Bool},
    +ha2: {U32.is_lt(a2, 2147483648) == True{} : Bool},
    +ha3: {U32.is_lt(a3, 2147483648) == True{} : Bool},
    +hb1: {U32.is_lt(b1, 2147483648) == True{} : Bool},
    +hb2: {U32.is_lt(b2, 2147483648) == True{} : Bool},
    +hb3: {U32.is_lt(b3, 2147483648) == True{} : Bool}) ->
  {P.tgt(a1, a2, a3, b1, b2, b3)
   == FA.FA.b01(Cmp.is_gt(PS.cmpp(U32.cmp(a1, b1), U32.cmp(a2, b2),
                                 U32.cmp(a3, b3)))) : U32}:
  +g1 : {A.gt01b(a1, b1) == FA.FA.b01(Cmp.is_gt(U32.cmp(a1, b1))) : U32} =
    FA.FA.gt01b_eq(a1, b1, ha1, hb1)
  +q1 : {A.eq01(a1, b1) == FA.FA.b01(Cmp.is_eq(U32.cmp(a1, b1))) : U32} =
    FA.FA.eq01_eq(a1, b1)
  +g2 : {A.gt01b(a2, b2) == FA.FA.b01(Cmp.is_gt(U32.cmp(a2, b2))) : U32} =
    FA.FA.gt01b_eq(a2, b2, ha2, hb2)
  +q2 : {A.eq01(a2, b2) == FA.FA.b01(Cmp.is_eq(U32.cmp(a2, b2))) : U32} =
    FA.FA.eq01_eq(a2, b2)
  +g3 : {A.gt01b(a3, b3) == FA.FA.b01(Cmp.is_gt(U32.cmp(a3, b3))) : U32} =
    FA.FA.gt01b_eq(a3, b3, ha3, hb3)
  +t1 : {U32.mul(A.eq01(a2, b2), A.gt01b(a3, b3))
         == FA.FA.b01(Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                               Cmp.is_gt(U32.cmp(a3, b3)))) : U32} =
    Equal.trans(U32, U32.mul(A.eq01(a2, b2), A.gt01b(a3, b3)),
      U32.mul(FA.FA.b01(Cmp.is_eq(U32.cmp(a2, b2))),
        FA.FA.b01(Cmp.is_gt(U32.cmp(a3, b3)))),
      FA.FA.b01(Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                         Cmp.is_gt(U32.cmp(a3, b3)))),
      PS.mul_cong(A.eq01(a2, b2), FA.FA.b01(Cmp.is_eq(U32.cmp(a2, b2))),
        A.gt01b(a3, b3), FA.FA.b01(Cmp.is_gt(U32.cmp(a3, b3))), q2, g3),
      PS.mul01(Cmp.is_eq(U32.cmp(a2, b2)), Cmp.is_gt(U32.cmp(a3, b3))))
  +t2 : {U32.max(A.gt01b(a2, b2), U32.mul(A.eq01(a2, b2), A.gt01b(a3, b3)))
         == FA.FA.b01(Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
                              Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                                       Cmp.is_gt(U32.cmp(a3, b3))))) : U32} =
    Equal.trans(U32,
      U32.max(A.gt01b(a2, b2), U32.mul(A.eq01(a2, b2), A.gt01b(a3, b3))),
      U32.max(FA.FA.b01(Cmp.is_gt(U32.cmp(a2, b2))),
        FA.FA.b01(Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                           Cmp.is_gt(U32.cmp(a3, b3))))),
      FA.FA.b01(Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
                        Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                                 Cmp.is_gt(U32.cmp(a3, b3))))),
      PS.max_cong(A.gt01b(a2, b2), FA.FA.b01(Cmp.is_gt(U32.cmp(a2, b2))),
        U32.mul(A.eq01(a2, b2), A.gt01b(a3, b3)),
        FA.FA.b01(Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                           Cmp.is_gt(U32.cmp(a3, b3)))), g2, t1),
      PS.max01(Cmp.is_gt(U32.cmp(a2, b2)),
        Bool.and(Cmp.is_eq(U32.cmp(a2, b2)), Cmp.is_gt(U32.cmp(a3, b3)))))
  +t3 : {U32.mul(A.eq01(a1, b1),
            U32.max(A.gt01b(a2, b2), U32.mul(A.eq01(a2, b2), A.gt01b(a3, b3))))
         == FA.FA.b01(Bool.and(Cmp.is_eq(U32.cmp(a1, b1)),
                              Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
                                Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                                  Cmp.is_gt(U32.cmp(a3, b3)))))) : U32} =
    Equal.trans(U32,
      U32.mul(A.eq01(a1, b1),
        U32.max(A.gt01b(a2, b2), U32.mul(A.eq01(a2, b2), A.gt01b(a3, b3)))),
      U32.mul(FA.FA.b01(Cmp.is_eq(U32.cmp(a1, b1))),
        FA.FA.b01(Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
                          Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                                   Cmp.is_gt(U32.cmp(a3, b3)))))),
      FA.FA.b01(Bool.and(Cmp.is_eq(U32.cmp(a1, b1)),
                        Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
                          Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                            Cmp.is_gt(U32.cmp(a3, b3)))))),
      PS.mul_cong(A.eq01(a1, b1), FA.FA.b01(Cmp.is_eq(U32.cmp(a1, b1))),
        U32.max(A.gt01b(a2, b2), U32.mul(A.eq01(a2, b2), A.gt01b(a3, b3))),
        FA.FA.b01(Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
                          Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                                   Cmp.is_gt(U32.cmp(a3, b3))))), q1, t2),
      PS.mul01(Cmp.is_eq(U32.cmp(a1, b1)),
        Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
          Bool.and(Cmp.is_eq(U32.cmp(a2, b2)), Cmp.is_gt(U32.cmp(a3, b3))))))
  +t4 : {U32.max(A.gt01b(a1, b1),
            U32.mul(A.eq01(a1, b1),
              U32.max(A.gt01b(a2, b2),
                U32.mul(A.eq01(a2, b2), A.gt01b(a3, b3)))))
         == FA.FA.b01(Bool.or(Cmp.is_gt(U32.cmp(a1, b1)),
              Bool.and(Cmp.is_eq(U32.cmp(a1, b1)),
                Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
                  Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                    Cmp.is_gt(U32.cmp(a3, b3))))))) : U32} =
    Equal.trans(U32,
      U32.max(A.gt01b(a1, b1),
        U32.mul(A.eq01(a1, b1),
          U32.max(A.gt01b(a2, b2), U32.mul(A.eq01(a2, b2), A.gt01b(a3, b3))))),
      U32.max(FA.FA.b01(Cmp.is_gt(U32.cmp(a1, b1))),
        FA.FA.b01(Bool.and(Cmp.is_eq(U32.cmp(a1, b1)),
                           Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
                             Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                               Cmp.is_gt(U32.cmp(a3, b3))))))),
      FA.FA.b01(Bool.or(Cmp.is_gt(U32.cmp(a1, b1)),
                  Bool.and(Cmp.is_eq(U32.cmp(a1, b1)),
                    Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
                      Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                        Cmp.is_gt(U32.cmp(a3, b3))))))),
      PS.max_cong(A.gt01b(a1, b1), FA.FA.b01(Cmp.is_gt(U32.cmp(a1, b1))),
        U32.mul(A.eq01(a1, b1),
          U32.max(A.gt01b(a2, b2), U32.mul(A.eq01(a2, b2), A.gt01b(a3, b3)))),
        FA.FA.b01(Bool.and(Cmp.is_eq(U32.cmp(a1, b1)),
                           Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
                             Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                               Cmp.is_gt(U32.cmp(a3, b3)))))), g1, t3),
      PS.max01(Cmp.is_gt(U32.cmp(a1, b1)),
        Bool.and(Cmp.is_eq(U32.cmp(a1, b1)),
          Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
            Bool.and(Cmp.is_eq(U32.cmp(a2, b2)), Cmp.is_gt(U32.cmp(a3, b3)))))))
  Equal.trans(U32,
    P.tgt(a1, a2, a3, b1, b2, b3),
    FA.FA.b01(Bool.or(Cmp.is_gt(U32.cmp(a1, b1)),
                Bool.and(Cmp.is_eq(U32.cmp(a1, b1)),
                  Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
                    Bool.and(Cmp.is_eq(U32.cmp(a2, b2)),
                      Cmp.is_gt(U32.cmp(a3, b3))))))),
    FA.FA.b01(Cmp.is_gt(PS.cmpp(U32.cmp(a1, b1), U32.cmp(a2, b2),
                                U32.cmp(a3, b3)))),
    t4,
    Equal.cong(Bool, U32, FA.FA.b01,
      Bool.or(Cmp.is_gt(U32.cmp(a1, b1)),
        Bool.and(Cmp.is_eq(U32.cmp(a1, b1)),
          Bool.or(Cmp.is_gt(U32.cmp(a2, b2)),
            Bool.and(Cmp.is_eq(U32.cmp(a2, b2)), Cmp.is_gt(U32.cmp(a3, b3)))))),
      Cmp.is_gt(PS.cmpp(U32.cmp(a1, b1), U32.cmp(a2, b2), U32.cmp(a3, b3))),
      PS.lexb(U32.cmp(a1, b1), U32.cmp(a2, b2), U32.cmp(a3, b3))))

# The key-list decision is the component decision.
def PS.tgt_b_cmp(+x: PS.Tri, +y: PS.Tri) ->
  {PS.tgt_b(x, y)
   == Cmp.is_gt(PS.cmpp(U32.cmp(PS.lb(x), PS.lb(y)),
                        U32.cmp(PS.xp(x), PS.xp(y)),
                        U32.cmp(PS.gi(x), PS.gi(y)))) : Bool}:
  match x y:
    case T{a1, a2, a3} T{b1, b2, b3}:
      +i1 : Cmp = Nat.cmp(U32.to_nat(a1), U32.to_nat(b1))
      +i2 : Cmp = Nat.cmp(U32.to_nat(a2), U32.to_nat(b2))
      +i3 : Cmp = Nat.cmp(U32.to_nat(a3), U32.to_nat(b3))
      +d0 : {PS.llex(PS.keys(x), PS.keys(y))
             == PS.cmpp(i1, PS.cmpp(i2, PS.cmpp(i3, EQ{}, EQ{}), EQ{}), EQ{})
             : Cmp} =
        {==}
      +d1 : {PS.cmpp(i2, PS.cmpp(i3, EQ{}, EQ{}), EQ{})
             == PS.cmpp(i2, i3, EQ{}) : Cmp} =
        PS.cmpp3(i2, i3, EQ{})
      +d2 : {PS.cmpp(i1, PS.cmpp(i2, PS.cmpp(i3, EQ{}, EQ{}), EQ{}), EQ{})
             == PS.cmpp(i1, i2, i3) : Cmp} =
        Equal.trans(Cmp,
          PS.cmpp(i1, PS.cmpp(i2, PS.cmpp(i3, EQ{}, EQ{}), EQ{}), EQ{}),
          PS.cmpp(i1, PS.cmpp(i2, i3, EQ{}), EQ{}), PS.cmpp(i1, i2, i3),
          Equal.cong(Cmp, Cmp, z => PS.cmpp(i1, z, EQ{}),
            PS.cmpp(i2, PS.cmpp(i3, EQ{}, EQ{}), EQ{}),
            PS.cmpp(i2, i3, EQ{}), d1),
          PS.cmpp3(i1, i2, i3))
      +u1 : {i1 == U32.cmp(a1, b1) : Cmp} =
        Equal.sym(Cmp, U32.cmp(a1, b1), i1, FU.FU.u32_cmp_nat(a1, b1))
      +u2 : {i2 == U32.cmp(a2, b2) : Cmp} =
        Equal.sym(Cmp, U32.cmp(a2, b2), i2, FU.FU.u32_cmp_nat(a2, b2))
      +u3 : {i3 == U32.cmp(a3, b3) : Cmp} =
        Equal.sym(Cmp, U32.cmp(a3, b3), i3, FU.FU.u32_cmp_nat(a3, b3))
      +d3 : {PS.cmpp(i1, i2, i3)
             == PS.cmpp(U32.cmp(a1, b1), U32.cmp(a2, b2), U32.cmp(a3, b3))
             : Cmp} =
        Equal.trans(Cmp, PS.cmpp(i1, i2, i3),
          PS.cmpp(U32.cmp(a1, b1), U32.cmp(a2, b2), i3),
          PS.cmpp(U32.cmp(a1, b1), U32.cmp(a2, b2), U32.cmp(a3, b3)),
          Equal.trans(Cmp, PS.cmpp(i1, i2, i3),
            PS.cmpp(U32.cmp(a1, b1), i2, i3),
            PS.cmpp(U32.cmp(a1, b1), U32.cmp(a2, b2), i3),
            Equal.cong(Cmp, Cmp, z => PS.cmpp(z, i2, i3),
              i1, U32.cmp(a1, b1), u1),
            Equal.cong(Cmp, Cmp, z => PS.cmpp(U32.cmp(a1, b1), z, i3),
              i2, U32.cmp(a2, b2), u2)),
          Equal.cong(Cmp, Cmp,
            z => PS.cmpp(U32.cmp(a1, b1), U32.cmp(a2, b2), z),
            i3, U32.cmp(a3, b3), u3))
      Equal.trans(Bool, PS.tgt_b(x, y),
        Cmp.is_gt(PS.cmpp(i1, i2, i3)),
        Cmp.is_gt(PS.cmpp(U32.cmp(a1, b1), U32.cmp(a2, b2),
                          U32.cmp(a3, b3))),
        Equal.trans(Bool, Cmp.is_gt(PS.llex(PS.keys(x), PS.keys(y))),
          Cmp.is_gt(PS.cmpp(i1, PS.cmpp(i2, PS.cmpp(i3, EQ{}, EQ{}), EQ{}), EQ{})),
          Cmp.is_gt(PS.cmpp(i1, i2, i3)),
          Equal.cong(Cmp, Bool, Cmp.is_gt,
            PS.llex(PS.keys(x), PS.keys(y)),
            PS.cmpp(i1, PS.cmpp(i2, PS.cmpp(i3, EQ{}, EQ{}), EQ{}), EQ{}), d0),
          Equal.cong(Cmp, Bool, Cmp.is_gt,
            PS.cmpp(i1, PS.cmpp(i2, PS.cmpp(i3, EQ{}, EQ{}), EQ{}), EQ{}),
            PS.cmpp(i1, i2, i3), d2)),
        Equal.cong(Cmp, Bool, Cmp.is_gt, PS.cmpp(i1, i2, i3),
          PS.cmpp(U32.cmp(a1, b1), U32.cmp(a2, b2), U32.cmp(a3, b3)), d3))

# The code's `tgt` on a tuple pair is the 0/1 form of `PS.tgt_b`.
def PS.tgt_b_code(+x: PS.Tri, +y: PS.Tri,
    +ha1: {U32.is_lt(PS.lb(x), 2147483648) == True{} : Bool},
    +ha2: {U32.is_lt(PS.xp(x), 2147483648) == True{} : Bool},
    +ha3: {U32.is_lt(PS.gi(x), 2147483648) == True{} : Bool},
    +hb1: {U32.is_lt(PS.lb(y), 2147483648) == True{} : Bool},
    +hb2: {U32.is_lt(PS.xp(y), 2147483648) == True{} : Bool},
    +hb3: {U32.is_lt(PS.gi(y), 2147483648) == True{} : Bool}) ->
  {P.tgt(PS.lb(x), PS.xp(x), PS.gi(x), PS.lb(y), PS.xp(y), PS.gi(y))
   == FA.FA.b01(PS.tgt_b(x, y)) : U32}:
  Equal.trans(U32,
    P.tgt(PS.lb(x), PS.xp(x), PS.gi(x), PS.lb(y), PS.xp(y), PS.gi(y)),
    FA.FA.b01(Cmp.is_gt(PS.cmpp(U32.cmp(PS.lb(x), PS.lb(y)),
                                U32.cmp(PS.xp(x), PS.xp(y)),
                                U32.cmp(PS.gi(x), PS.gi(y))))),
    FA.FA.b01(PS.tgt_b(x, y)),
    PS.tgteq6(PS.lb(x), PS.xp(x), PS.gi(x), PS.lb(y), PS.xp(y), PS.gi(y),
      ha1, ha2, ha3, hb1, hb2, hb3),
    Equal.cong(Bool, U32, FA.FA.b01,
      Cmp.is_gt(PS.cmpp(U32.cmp(PS.lb(x), PS.lb(y)),
                        U32.cmp(PS.xp(x), PS.xp(y)),
                        U32.cmp(PS.gi(x), PS.gi(y)))),
      PS.tgt_b(x, y), Equal.sym(Bool, PS.tgt_b(x, y),
        Cmp.is_gt(PS.cmpp(U32.cmp(PS.lb(x), PS.lb(y)),
                          U32.cmp(PS.xp(x), PS.xp(y)),
                          U32.cmp(PS.gi(x), PS.gi(y)))), PS.tgt_b_cmp(x, y))))

# The phase decision of the insertion is the tuple decision.
def PS.sel_tgt(+x: PS.Tri, +y: PS.Tri,
    +ha1: {U32.is_lt(PS.lb(x), 2147483648) == True{} : Bool},
    +ha2: {U32.is_lt(PS.xp(x), 2147483648) == True{} : Bool},
    +ha3: {U32.is_lt(PS.gi(x), 2147483648) == True{} : Bool},
    +hb1: {U32.is_lt(PS.lb(y), 2147483648) == True{} : Bool},
    +hb2: {U32.is_lt(PS.xp(y), 2147483648) == True{} : Bool},
    +hb3: {U32.is_lt(PS.gi(y), 2147483648) == True{} : Bool}) ->
  {A.sel(P.tgt(PS.lb(x), PS.xp(x), PS.gi(x), PS.lb(y), PS.xp(y), PS.gi(y)),
         4, 5)
   == FA.FA.pick(PS.tgt_b(x, y), 4, 5) : U32}:
  Equal.trans(U32,
    A.sel(P.tgt(PS.lb(x), PS.xp(x), PS.gi(x), PS.lb(y), PS.xp(y), PS.gi(y)),
      4, 5),
    A.sel(FA.FA.b01(PS.tgt_b(x, y)), 4, 5),
    FA.FA.pick(PS.tgt_b(x, y), 4, 5),
    Equal.cong(U32, U32, z => A.sel(z, 4, 5),
      P.tgt(PS.lb(x), PS.xp(x), PS.gi(x), PS.lb(y), PS.xp(y), PS.gi(y)),
      FA.FA.b01(PS.tgt_b(x, y)),
      PS.tgt_b_code(x, y, ha1, ha2, ha3, hb1, hb2, hb3)),
    FA.FA.sel_b01(PS.tgt_b(x, y), 4, 5))

# ---------------------------------------------------------------------------
# The insertion point
# ---------------------------------------------------------------------------
#
# `ins_go` stops when the tuple before the current slot is at most the key, so
# the pure insertion of a list that is sorted up to that point is a split:
# the prefix, the key, then the shifted suffix.

def PS.app(xs: +List<PS.Tri>, ys: +List<PS.Tri>) -> +List<PS.Tri>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      h <> PS.app(t, ys)

def PS.tak(k: Nat, xs: +List<PS.Tri>) -> +List<PS.Tri>:
  match k xs:
    case 0n _:
      Nil{}
    case 1n++j Nil{}:
      Nil{}
    case 1n++j Con{h, t}:
      h <> PS.tak(j, t)

def PS.drp(k: Nat, xs: +List<PS.Tri>) -> +List<PS.Tri>:
  match k xs:
    case 0n _:
      xs
    case 1n++j Nil{}:
      Nil{}
    case 1n++j Con{h, t}:
      PS.drp(j, t)

# Every tuple of the list is at most x.
def PS.le_all(+x: PS.Tri, xs: +List<PS.Tri>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.and(PS.le(h, x), PS.le_all(x, t))

# Every tuple of the list is greater than x.
def PS.gt_all(+x: PS.Tri, xs: +List<PS.Tri>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.and(PS.tgt_b(h, x), PS.gt_all(x, t))

def PS.ins_at(+xs: +List<PS.Tri>, +x: PS.Tri, k: Nat,
    c: Bool, +ec: {PS.gt_hd(xs, x) == c : Bool},
    +hl: {PS.le_all(x, PS.tak(k, xs)) == True{} : Bool},
    +hg: {PS.gt_all(x, PS.drp(k, xs)) == True{} : Bool}) ->
  {PS.ins(x, xs) == PS.app(PS.tak(k, xs), x <> PS.drp(k, xs))
   : +List<PS.Tri>}:
  match xs k:
    case Nil{} 0n:
      {==}
    case Nil{} 1n++j:
      {==}
    case Con{+h, +t} 0n:
      match c:
        case True{}:
          Equal.cong(List<&2, PS.Tri>, List<&2, PS.Tri>, z => z,
            PS.ins(x, Con{h, t}),
            PS.ifl(x <> (h <> t), True{}, h <> PS.ins(x, t)),
            PS.ins_step(x, h, t, True{}, ec))
        case False{}:
          Empty.absurd(
            {PS.ins(x, Con{h, t})
             == PS.app(PS.tak(0n, Con{h, t}), x <> PS.drp(0n, Con{h, t}))
             : +List<PS.Tri>},
            Logic.Proof.true_ne_false(
              Equal.trans(Bool, True{}, PS.tgt_b(h, x), False{},
                Equal.sym(Bool, PS.tgt_b(h, x), True{},
                  Logic.Proof.and_true_l(PS.tgt_b(h, x), PS.gt_all(x, t), hg)),
                ec)))
    case Con{+h, +t} 1n++j:
      match c:
        case True{}:
          Empty.absurd(
            {PS.ins(x, Con{h, t})
             == PS.app(PS.tak(1n+j, Con{h, t}), x <> PS.drp(1n+j, Con{h, t}))
             : +List<PS.Tri>},
            Logic.Proof.false_ne_true(
              Equal.trans(Bool, False{}, PS.tgt_b(h, x), True{},
                Equal.sym(Bool, PS.tgt_b(h, x), False{},
                  PS.not_gt_of_le(PS.llex(PS.keys(h), PS.keys(x)),
                    Logic.Proof.and_true_l(PS.le(h, x), PS.le_all(x, PS.tak(j, t)),
                      hl))),
                ec)))
        case False{}:
          Equal.trans(List<&2, PS.Tri>, PS.ins(x, Con{h, t}),
            PS.ifl(x <> (h <> t), False{}, h <> PS.ins(x, t)),
            PS.app(PS.tak(1n+j, Con{h, t}), x <> PS.drp(1n+j, Con{h, t})),
            PS.ins_step(x, h, t, False{}, ec),
            Equal.cong(List<&2, PS.Tri>, List<&2, PS.Tri>, z => h <> z,
              PS.ins(x, t),
              PS.app(PS.tak(j, t), x <> PS.drp(j, t)),
              PS.ins_at(t, x, j, PS.gt_hd(t, x), {==},
                Logic.Proof.and_true_r(PS.le(h, x), PS.le_all(x, PS.tak(j, t)), hl),
                hg)))

# ---------------------------------------------------------------------------
# Lists of tuples: positions, prefixes and suffixes
# ---------------------------------------------------------------------------
#
# The loop lemmas read the tuple at a slot and write it back. These are the
# pure list facts those steps rest on: the tuple at a position, the prefix and
# suffix of the insertion point, and how the pure sort of a list grows by one
# tuple on the right.

def PS.nth(j: Nat, xs: +List<PS.Tri>) -> PS.Tri:
  match j xs:
    case 0n Nil{}:
      T{0, 0, 0}
    case 0n Con{h, t}:
      h
    case 1n+jp Nil{}:
      T{0, 0, 0}
    case 1n+jp Con{h, t}:
      PS.nth(jp, t)

def PS.nzero() -> {PS.nth(0n, Nil{}) == T{0, 0, 0} : PS.Tri}:
  {==}

# A tuple position below a length is in range: `lt` of a successor is `lt`.
def PS.lt_succ(a: Nat, b: Nat, +h: {Nat.is_lt(1n+a, 1n+b) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  h

# No Nat is below zero.
def PS.lt_zero_false(j: Nat) -> {Nat.is_lt(j, 0n) == False{} : Bool}:
  match j:
    case 0n:
      {==}
    case 1n+jp:
      {==}

# A position below zero is impossible.
def PS.lt_zero(j: Nat, +h: {Nat.is_lt(j, 0n) == True{} : Bool}) -> Empty:
  Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{},
    Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, PS.lt_zero_false(j)), h))

# The head of the suffix after the first j tuples is the tuple at j.
def PS.nth0_drp(j: Nat, xs: +List<PS.Tri>) ->
  {PS.nth(0n, PS.drp(j, xs)) == PS.nth(j, xs) : PS.Tri}:
  match j xs:
    case 0n _:
      {==}
    case 1n+jp Nil{}:
      {==}
    case 1n+jp Con{h, t}:
      PS.nth0_drp(jp, t)

# The first c tuples contain the tuple at a position below c.
def PS.nth_tak(c: Nat, j: Nat, xs: +List<PS.Tri>,
    +hj: {Nat.is_lt(j, c) == True{} : Bool}) ->
  {PS.nth(j, PS.tak(c, xs)) == PS.nth(j, xs) : PS.Tri}:
  match c j xs:
    case 0n _ _:
      Empty.absurd({PS.nth(j, PS.tak(0n, xs)) == PS.nth(j, xs) : PS.Tri},
        PS.lt_zero(j, hj))
    case 1n++cp 0n Nil{}:
      {==}
    case 1n++cp 0n Con{+h, +t}:
      {==}
    case 1n++cp 1n++jp Nil{}:
      {==}
    case 1n++cp 1n++jp Con{+h, +t}:
      PS.nth_tak(cp, jp, t, PS.lt_succ(jp, cp, hj))

# The prefix of the first c tuples of a list of at least c tuples holds c.
def PS.len_tak(c: Nat, xs: +List<PS.Tri>,
    +hc: {Nat.is_le(c, PS.len(xs)) == True{} : Bool}) ->
  {PS.len(PS.tak(c, xs)) == c : Nat}:
  match c xs:
    case 0n _:
      {==}
    case 1n++cp Nil{}:
      Empty.absurd({PS.len(PS.tak(1n+cp, Nil{})) == 1n+cp : Nat},
        Logic.Proof.false_ne_true(hc))
    case 1n++cp Con{+h, +t}:
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), PS.len(PS.tak(cp, t)),
        cp, PS.len_tak(cp, t, hc))

# The position of a tuple past the first `len xs` of an append.
def PS.nth_app_ge(xs: +List<PS.Tri>, ys: +List<PS.Tri>, i: Nat) ->
  {PS.nth(Nat.add(PS.len(xs), i), PS.app(xs, ys)) == PS.nth(i, ys)
   : PS.Tri}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      PS.nth_app_ge(t, ys, i)

# A position inside the first list of an append.
def PS.nth_app_lt(xs: +List<PS.Tri>, ys: +List<PS.Tri>, j: Nat,
    +hj: {Nat.is_lt(j, PS.len(xs)) == True{} : Bool}) ->
  {PS.nth(j, PS.app(xs, ys)) == PS.nth(j, xs) : PS.Tri}:
  match xs j:
    case Nil{} _:
      Empty.absurd({PS.nth(j, PS.app(Nil{}, ys)) == PS.nth(j, Nil{})
                    : PS.Tri}, PS.lt_zero(j, hj))
    case Con{+h, +t} 0n:
      {==}
    case Con{+h, +t} 1n++jp:
      PS.nth_app_lt(t, ys, jp, hj)

# An append puts no tuple before the ones already there.
def PS.nth_snoc_lt(xs: +List<PS.Tri>, x: PS.Tri, j: Nat,
    +hj: {Nat.is_lt(j, PS.len(xs)) == True{} : Bool}) ->
  {PS.nth(j, PS.snoc(xs, x)) == PS.nth(j, xs) : PS.Tri}:
  match xs j:
    case Nil{} _:
      Empty.absurd({PS.nth(j, PS.snoc(Nil{}, x)) == PS.nth(j, Nil{})
                    : PS.Tri}, PS.lt_zero(j, hj))
    case Con{+h, +t} 0n:
      {==}
    case Con{+h, +t} 1n++jp:
      PS.nth_snoc_lt(t, x, jp, hj)

# The tuple an append puts last is the one at the length of the input.
def PS.nth_snoc_end(xs: +List<PS.Tri>, x: PS.Tri) ->
  {PS.nth(PS.len(xs), PS.snoc(xs, x)) == x : PS.Tri}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      PS.nth_snoc_end(t, x)

# A tuple of a list all of whose tuples are at most x is at most x.
def PS.nth_le_all(+x: PS.Tri, ys: +List<PS.Tri>, i: Nat,
    +hl: {PS.le_all(x, ys) == True{} : Bool},
    +hi: {Nat.is_lt(i, PS.len(ys)) == True{} : Bool}) ->
  {PS.le(PS.nth(i, ys), x) == True{} : Bool}:
  match ys i:
    case Nil{} _:
      Empty.absurd({PS.le(PS.nth(i, Nil{}), x) == True{} : Bool},
        PS.lt_zero(i, hi))
    case Con{+h, +t} 0n:
      Logic.Proof.and_true_l(PS.le(h, x), PS.le_all(x, t), hl)
    case Con{+h, +t} 1n++ip:
      PS.nth_le_all(x, t, ip, Logic.Proof.and_true_r(PS.le(h, x),
        PS.le_all(x, t), hl), hi)

# A tuple of a list all of whose tuples are greater than x is greater than x.
def PS.nth_gt_all(+x: PS.Tri, ys: +List<PS.Tri>, i: Nat,
    +hg: {PS.gt_all(x, ys) == True{} : Bool},
    +hi: {Nat.is_lt(i, PS.len(ys)) == True{} : Bool}) ->
  {PS.tgt_b(PS.nth(i, ys), x) == True{} : Bool}:
  match ys i:
    case Nil{} _:
      Empty.absurd({PS.tgt_b(PS.nth(i, Nil{}), x) == True{} : Bool},
        PS.lt_zero(i, hi))
    case Con{+h, +t} 0n:
      Logic.Proof.and_true_l(PS.tgt_b(h, x), PS.gt_all(x, t), hg)
    case Con{+h, +t} 1n++ip:
      PS.nth_gt_all(x, t, ip, Logic.Proof.and_true_r(PS.tgt_b(h, x),
        PS.gt_all(x, t), hg), hi)

# Position j replaced by x; past the end the list is unchanged.
def PS.upd(j: Nat, x: PS.Tri, xs: +List<PS.Tri>) -> +List<PS.Tri>:
  match j xs:
    case 0n Nil{}:
      Nil{}
    case 0n Con{h, t}:
      x <> t
    case 1n+jp Nil{}:
      Nil{}
    case 1n+jp Con{h, t}:
      h <> PS.upd(jp, x, t)

# The prefix and the suffix put together are the list itself.
def PS.app_tak_drp(c: Nat, xs: +List<PS.Tri>) ->
  {PS.app(PS.tak(c, xs), PS.drp(c, xs)) == xs : +List<PS.Tri>}:
  match c xs:
    case 0n _:
      {==}
    case 1n++cp Nil{}:
      {==}
    case 1n++cp Con{+h, +t}:
      Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => h <> z,
        PS.app(PS.tak(cp, t), PS.drp(cp, t)), t, PS.app_tak_drp(cp, t))

# Replacing the tuple at the insertion point, in the split form the code builds.
def PS.upd_at(k: Nat, xs: +List<PS.Tri>, y0: PS.Tri, y: PS.Tri,
    +hk: {Nat.is_le(k, PS.len(xs)) == True{} : Bool}) ->
  {PS.upd(k, y, PS.app(PS.tak(k, xs), y0 <> PS.drp(k, xs)))
   == PS.app(PS.tak(k, xs), y <> PS.drp(k, xs)) : +List<PS.Tri>}:
  match k xs:
    case 0n Nil{}:
      {==}
    case 0n Con{+h, +t}:
      {==}
    case 1n++kp Nil{}:
      Empty.absurd({PS.upd(1n+kp, y, PS.app(PS.tak(1n+kp, Nil{}),
                     y0 <> PS.drp(1n+kp, Nil{})))
                    == PS.app(PS.tak(1n+kp, Nil{}),
                         y <> PS.drp(1n+kp, Nil{})) : +List<PS.Tri>},
        Logic.Proof.false_ne_true(hk))
    case 1n++kp Con{+h, +t}:
      Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => h <> z,
        PS.upd(kp, y, PS.app(PS.tak(kp, t), y0 <> PS.drp(kp, t))),
        PS.app(PS.tak(kp, t), y <> PS.drp(kp, t)),
        PS.upd_at(kp, t, y0, y, hk))

# A shift moves the tuple at the insertion point one place right, so the split
# at k and the split at k-1 hold the same tuples.
def PS.shift_id(j: Nat, xs: +List<PS.Tri>, w: PS.Tri,
    +hw: {w == PS.nth(j, xs) : PS.Tri},
    +hj: {Nat.is_lt(j, PS.len(xs)) == True{} : Bool}) ->
  {PS.app(PS.tak(1n+j, xs), w <> PS.drp(1n+j, xs))
   == PS.app(PS.tak(j, xs), w <> PS.drp(j, xs)) : +List<PS.Tri>}:
  match j xs:
    case 0n Nil{}:
      Empty.absurd({PS.app(PS.tak(1n, Nil{}), w <> PS.drp(1n, Nil{}))
                    == PS.app(PS.tak(0n, Nil{}),
                         w <> PS.drp(0n, Nil{})) : +List<PS.Tri>},
        PS.lt_zero(0n, hj))
    case 0n Con{+h, +t}:
      +e1 : {h <> (w <> t) == h <> (h <> t) : +List<PS.Tri>} =
        Equal.cong(PS.Tri, +List<PS.Tri>, z => h <> (z <> t), w, h, hw)
      +e2 : {w <> (h <> t) == h <> (h <> t) : +List<PS.Tri>} =
        Equal.cong(PS.Tri, +List<PS.Tri>, z => z <> (h <> t), w, h, hw)
      Equal.trans(+List<PS.Tri>, h <> (w <> t), h <> (h <> t), w <> (h <> t),
        e1, Equal.sym(+List<PS.Tri>, w <> (h <> t), h <> (h <> t), e2))
    case 1n++jp Nil{}:
      Empty.absurd({PS.app(PS.tak(1n+1n+jp, Nil{}),
                     w <> PS.drp(1n+1n+jp, Nil{}))
                    == PS.app(PS.tak(1n+jp, Nil{}),
                         w <> PS.drp(1n+jp, Nil{})) : +List<PS.Tri>},
        PS.lt_zero(1n+jp, hj))
    case 1n++jp Con{+h, +t}:
      Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => h <> z,
        PS.app(PS.tak(1n+jp, t), w <> PS.drp(1n+jp, t)),
        PS.app(PS.tak(jp, t), w <> PS.drp(jp, t)),
        PS.shift_id(jp, t, w, hw, hj))

# The prefix of length j and the tuple at j make the prefix of length j+1.
def PS.tak_snoc(j: Nat, xs: +List<PS.Tri>,
    +hj: {Nat.is_lt(j, PS.len(xs)) == True{} : Bool}) ->
  {PS.tak(1n+j, xs) == PS.app(PS.tak(j, xs), PS.nth(j, xs) <> Nil{})
   : +List<PS.Tri>}:
  match j xs:
    case 0n Nil{}:
      Empty.absurd({PS.tak(1n, Nil{}) == PS.app(PS.tak(0n, Nil{}),
                    PS.nth(0n, Nil{}) <> Nil{}) : +List<PS.Tri>},
        PS.lt_zero(0n, hj))
    case 0n Con{+h, +t}:
      {==}
    case 1n++jp Nil{}:
      Empty.absurd({PS.tak(1n+1n+jp, Nil{})
                    == PS.app(PS.tak(1n+jp, Nil{}),
                         PS.nth(1n+jp, Nil{}) <> Nil{}) : +List<PS.Tri>},
        PS.lt_zero(1n+jp, hj))
    case 1n++jp Con{+h, +t}:
      Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => h <> z,
        PS.tak(1n+jp, t),
        PS.app(PS.tak(jp, t), PS.nth(jp, t) <> Nil{}),
        PS.tak_snoc(jp, t, hj))

# Every tuple of a prefix is a tuple of the list, in order.
def PS.le_all_tak(c: Nat, xs: +List<PS.Tri>, +x: PS.Tri,
    +h: {PS.le_all(x, xs) == True{} : Bool}) ->
  {PS.le_all(x, PS.tak(c, xs)) == True{} : Bool}:
  match c xs:
    case 0n _:
      {==}
    case 1n++cp Nil{}:
      {==}
    case 1n++cp Con{+h2, +t}:
      Logic.Proof.and_intro(PS.le(h2, x), PS.le_all(x, PS.tak(cp, t)),
        Logic.Proof.and_true_l(PS.le(h2, x), PS.le_all(x, t), h),
        PS.le_all_tak(cp, t, x, Logic.Proof.and_true_r(PS.le(h2, x),
          PS.le_all(x, t), h)))

# Every tuple of a suffix is a tuple of the list.
def PS.gt_all_drp(c: Nat, xs: +List<PS.Tri>, +x: PS.Tri,
    +h: {PS.gt_all(x, xs) == True{} : Bool}) ->
  {PS.gt_all(x, PS.drp(c, xs)) == True{} : Bool}:
  match c xs:
    case 0n _:
      h
    case 1n++cp Nil{}:
      {==}
    case 1n++cp Con{+h2, +t}:
      PS.gt_all_drp(cp, t, x, Logic.Proof.and_true_r(PS.tgt_b(h2, x),
        PS.gt_all(x, t), h))

# A tuple greater than x and a list of such tuples make such a list.
def PS.gt_all_cons(ys: +List<PS.Tri>, +x: PS.Tri, +y: PS.Tri,
    +hy: {PS.tgt_b(y, x) == True{} : Bool},
    +h: {PS.gt_all(x, ys) == True{} : Bool}) ->
  {PS.gt_all(x, y <> ys) == True{} : Bool}:
  Logic.Proof.and_intro(PS.tgt_b(y, x), PS.gt_all(x, ys), hy, h)

# The fold of an append of one tuple inserts it.
def PS.fold_app1(xs: +List<PS.Tri>, acc: +List<PS.Tri>, +x: PS.Tri) ->
  {PS.fold(PS.app(xs, x <> Nil{}), acc)
   == PS.ins(x, PS.fold(xs, acc)) : +List<PS.Tri>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      PS.fold_app1(t, PS.ins(h, acc), x)

# The pure sort of an append of one tuple is its insertion at the end.
def PS.isort_app1(xs: +List<PS.Tri>, +x: PS.Tri) ->
  {PS.isort(PS.app(xs, x <> Nil{}))
   == PS.ins(x, PS.isort(xs)) : +List<PS.Tri>}:
  PS.fold_app1(xs, Nil{}, x)

# The sort's own ordering agrees with itself, so a bound and the sortedness of
# a list give the bound on its prefix: this is what the insertion needs to see
# that every tuple before the insertion point is at most the key.

# The tail of a sorted list is sorted.
def PS.sorted_tl(xs: +List<PS.Tri>,
    +h: {PS.Sorted(xs) == True{} : Bool}) ->
  {PS.Sorted(PS.drp(1n, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{k, t}:
      match t:
        case Nil{}:
          {==}
        case Con{+k2, +u}:
          Logic.Proof.and_true_r(PS.le(k, k2), PS.SortedT(u, k2), h)

def PS.cmpp_self(c: Cmp, d: Cmp, +ec: {c == EQ{} : Cmp},
    +ed: {d == EQ{} : Cmp}) -> {PS.cmpp(c, d, EQ{}) == EQ{} : Cmp}:
  Equal.trans(Cmp, PS.cmpp(c, d, EQ{}), PS.cmpp(EQ{}, EQ{}, EQ{}), EQ{},
    Equal.trans(Cmp, PS.cmpp(c, d, EQ{}), PS.cmpp(EQ{}, d, EQ{}),
      PS.cmpp(EQ{}, EQ{}, EQ{}),
      Equal.cong(Cmp, Cmp, z => PS.cmpp(z, d, EQ{}), c, EQ{}, ec),
      Equal.cong(Cmp, Cmp, z => PS.cmpp(EQ{}, z, EQ{}), d, EQ{}, ed)),
    {==})

# A list compared with itself is equal.
def PS.llex_self(xs: +List<Nat>) -> {PS.llex(xs, xs) == EQ{} : Cmp}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Cmp, PS.cmpp(Nat.cmp(h, h), PS.llex(t, t), EQ{}),
        PS.cmpp(EQ{}, EQ{}, EQ{}), EQ{},
        PS.cmpp_self(Nat.cmp(h, h), PS.llex(t, t), PS.ncmp_self(h),
          PS.llex_self(t)),
        {==})

# A tuple is at most itself.
def PS.le_refl(+x: PS.Tri) -> {PS.le(x, x) == True{} : Bool}:
  Equal.trans(Bool, PS.le(x, x), Cmp.is_le(EQ{}), True{},
    Equal.cong(Cmp, Bool, Cmp.is_le, PS.llex(PS.keys(x), PS.keys(x)),
      EQ{}, PS.llex_self(PS.keys(x))),
    {==})

# Every tuple of the list is at least x.
def PS.ge_all(+x: PS.Tri, xs: +List<PS.Tri>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.and(PS.le(x, h), PS.ge_all(x, t))

# A bound at most the head of a tail bounds the whole tail from below.
def PS.sortedT_ge_all(t: +List<PS.Tri>, +k: PS.Tri,
    +k2: PS.Tri,
    +hle: {PS.le(k, k2) == True{} : Bool},
    +h: {PS.SortedT(t, k2) == True{} : Bool}) ->
  {PS.ge_all(k, t) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+k3, +u}:
      +hk23 : {PS.le(k2, k3) == True{} : Bool} =
        Logic.Proof.and_true_l(PS.le(k2, k3), PS.SortedT(u, k3), h)
      +hk3 : {PS.le(k, k3) == True{} : Bool} =
        PS.le_trans(k, k2, k3, hle, hk23)
      Logic.Proof.and_intro(PS.le(k, k3), PS.ge_all(k, u), hk3,
        PS.sortedT_ge_all(u, k, k3, hk3,
          Logic.Proof.and_true_r(PS.le(k2, k3), PS.SortedT(u, k3), h)))

# The head of a sorted tail is below every tuple of it.
def PS.sortedT_ge_hd(t: +List<PS.Tri>, +k: PS.Tri,
    +h: {PS.SortedT(t, k) == True{} : Bool}) ->
  {PS.ge_all(k, t) == True{} : Bool}:
  PS.sortedT_ge_all(t, k, k, PS.le_refl(k), h)

# A tuple at least every tuple of a list is at least every tuple of a prefix.
def PS.ge_all_nth(+x: PS.Tri, t: +List<PS.Tri>, i: Nat,
    +hg: {PS.ge_all(x, t) == True{} : Bool},
    +hi: {Nat.is_lt(i, PS.len(t)) == True{} : Bool}) ->
  {PS.le(x, PS.nth(i, t)) == True{} : Bool}:
  match t i:
    case Nil{} _:
      Empty.absurd({PS.le(x, PS.nth(i, Nil{})) == True{} : Bool},
        PS.lt_zero(i, hi))
    case Con{+h, +u} 0n:
      Logic.Proof.and_true_l(PS.le(x, h), PS.ge_all(x, u), hg)
    case Con{+h, +u} 1n++ip:
      PS.ge_all_nth(x, u, ip,
        Logic.Proof.and_true_r(PS.le(x, h), PS.ge_all(x, u), hg), hi)

# Every tuple before position j of a sorted list is at most the tuple at j.
def PS.sorted_le_all_tak(j: Nat, xs: +List<PS.Tri>,
    +hs: {PS.Sorted(xs) == True{} : Bool},
    +hj: {Nat.is_lt(j, PS.len(xs)) == True{} : Bool}) ->
  {PS.le_all(PS.nth(j, xs), PS.tak(j, xs)) == True{} : Bool}:
  match j xs:
    case 0n _:
      {==}
    case 1n++jp Nil{}:
      Empty.absurd({PS.le_all(PS.nth(1n+jp, Nil{}),
                    PS.tak(1n+jp, Nil{})) == True{} : Bool},
        PS.lt_zero(1n+jp, hj))
    case 1n++jp Con{+k, +t}:
      match t:
        case Nil{}:
          Empty.absurd({PS.le_all(PS.nth(1n+jp, Con{k, Nil{}}),
                        PS.tak(1n+jp, Con{k, Nil{}})) == True{} : Bool},
            PS.lt_zero(jp, hj))
        case Con{+k2, +u}:
          +htl : {PS.Sorted(Con{k2, u}) == True{} : Bool} =
            PS.sorted_tl(Con{k, Con{k2, u}}, hs)
          +hbelow : {PS.ge_all(k, Con{k2, u}) == True{} : Bool} =
            PS.sortedT_ge_hd(Con{k2, u}, k, hs)
          +hj2 : {Nat.is_lt(jp, PS.len(Con{k2, u})) == True{} : Bool} = hj
          +ih : {PS.le_all(PS.nth(jp, Con{k2, u}),
                   PS.tak(jp, Con{k2, u})) == True{} : Bool} =
            PS.sorted_le_all_tak(jp, Con{k2, u}, htl, hj2)
          +hh : {PS.le(k, PS.nth(jp, Con{k2, u})) == True{} : Bool} =
            PS.ge_all_nth(k, Con{k2, u}, jp, hbelow, hj2)
          Logic.Proof.and_intro(PS.le(k, PS.nth(jp, Con{k2, u})),
            PS.le_all(PS.nth(jp, Con{k2, u}),
              PS.tak(jp, Con{k2, u})), hh, ih)

# A bound that holds for every tuple of a list holds for every prefix of it.
def PS.le_all_mono(c: Nat, xs: +List<PS.Tri>, +y: PS.Tri,
    +x: PS.Tri,
    +hxy: {PS.le(y, x) == True{} : Bool},
    +h: {PS.le_all(y, PS.tak(c, xs)) == True{} : Bool}) ->
  {PS.le_all(x, PS.tak(c, xs)) == True{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n++cp:
      match xs:
        case Nil{}:
          {==}
        case Con{+k, +t}:
          Logic.Proof.and_intro(PS.le(k, x),
            PS.le_all(x, PS.tak(cp, t)),
            PS.le_trans(k, y, x,
              Logic.Proof.and_true_l(PS.le(k, y),
                PS.le_all(y, PS.tak(cp, t)), h), hxy),
            PS.le_all_mono(cp, t, y, x, hxy,
              Logic.Proof.and_true_r(PS.le(k, y),
                PS.le_all(y, PS.tak(cp, t)), h)))

# ---------------------------------------------------------------------------
# Cell indexes on the Nat side
# ---------------------------------------------------------------------------
#
# The code walks the tuple buffer with `base + 3j`, so every read and write of
# a slot is an index built with `U32.add` and `U32.from_nat`. The facts below
# turn such an index into its Nat value, which is how the slot bounds and the
# cell distinctness of the writes are stated.

# Addition of a 32-bit word is commutative.
def PS.add_comm_u32(+a: U32, +b: U32) ->
  {U32.add(a, b) == U32.add(b, a) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.adc(32n, wa, wb, False{}, False{}),
        Word.adc(32n, wb, wa, False{}, False{}),
        Word.add_comm(32n, wa, wb))

# Adding zero on the right.
def PS.add_zero_r(+a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{+wa}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.adc(32n, wa, Word.zero(32n), False{}, False{}), wa,
        FA.FA.add_zero_r(32n, wa))

# Adding an incremented value is the increment of the sum, on the left.
def PS.add_inc_l(+a: U32, +b: U32) ->
  {U32.add(U32.inc(a), b) == U32.inc(U32.add(a, b)) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, x => U32{x},
        Word.adc(32n, Word.inc(32n, wa), wb, False{}, False{}),
        Word.inc(32n, Word.adc(32n, wa, wb, False{}, False{})),
        Equal.trans(Word(32n),
          Word.adc(32n, Word.inc(32n, wa), wb, False{}, False{}),
          Word.adc(32n, wa, wb, False{}, True{}),
          Word.inc(32n, Word.adc(32n, wa, wb, False{}, False{})),
          FT.FT.word_adc_inc_l(32n, wa, wb),
          FT.FT.word_adc_carry_eq_inc(32n, wa, wb)))

# Adding one on the right is the increment.
def PS.add_inc_r(+a: U32, +b: U32) ->
  {U32.add(a, U32.inc(b)) == U32.inc(U32.add(a, b)) : U32}:
  Equal.trans(U32, U32.add(a, U32.inc(b)), U32.add(U32.inc(b), a),
    U32.inc(U32.add(a, b)),
    PS.add_comm_u32(a, U32.inc(b)),
    Equal.trans(U32, U32.add(U32.inc(b), a), U32.inc(U32.add(b, a)),
      U32.inc(U32.add(a, b)),
      PS.add_inc_l(b, a),
      Equal.cong(U32, U32, x => U32.inc(x), U32.add(b, a), U32.add(a, b),
        PS.add_comm_u32(b, a))))

# A smaller number stays below a bound.
def PS.lt_succ_r(+j: Nat, +P: Nat,
    +h: {Nat.is_lt(1n+j, P) == True{} : Bool}) ->
  {Nat.is_lt(j, P) == True{} : Bool}:
  NatProof.Nat.is_lt_le_trans(j, 1n+j, P,
    NatProof.Nat.is_lt_succ_self(j), NatProof.Nat.is_le_of_lt(1n+j, P, h))

# A number at most a number below a bound is below the bound.
def PS.lt_of_le(+a: Nat, +b: Nat, +P: Nat,
    +hab: {Nat.is_le(a, b) == True{} : Bool},
    +hb: {Nat.is_lt(b, P) == True{} : Bool}) ->
  {Nat.is_lt(a, P) == True{} : Bool}:
  NatProof.Nat.is_le_lt_trans(a, b, P, hab, hb)

# An index `a + k` in Nat terms, from the two cells staying below `2^d`.
def PS.idx_nat(+d: Nat, +a: U32, k: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hza: {Arr.Arr.u32_zero_from(d, a) == True{} : Bool},
    +hk: {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(a), k), FT.FT.pow2(d)) == True{}
         : Bool}) ->
  {U32.to_nat(U32.add(a, U32.from_nat(k))) == Nat.add(U32.to_nat(a), k) : Nat}:
  match k:
    case 0n:
      Equal.trans(Nat, U32.to_nat(U32.add(a, U32.from_nat(0n))), U32.to_nat(a),
        Nat.add(U32.to_nat(a), 0n),
        Equal.cong(U32, Nat, x => U32.to_nat(x), U32.add(a, 0), a,
          PS.add_zero_r(a)),
        Equal.sym(Nat, Nat.add(U32.to_nat(a), 0n), U32.to_nat(a),
          NatProof.NatPrf.add_zero(U32.to_nat(a))))
    case 1n++j:
      +hj : {Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool} =
        PS.lt_succ_r(j, FT.FT.pow2(d), hk)
      +haj : {Nat.is_lt(Nat.add(U32.to_nat(a), j), FT.FT.pow2(d))
              == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(a), j),
          Nat.add(U32.to_nat(a), 1n+j), FT.FT.pow2(d),
          NatProof.Nat.is_le_add_l(j, 1n+j, U32.to_nat(a),
            NatProof.Nat.is_le_of_lt(j, 1n+j, NatProof.Nat.is_lt_succ_self(j))),
          hb)
      +ih : {U32.to_nat(U32.add(a, U32.from_nat(j)))
             == Nat.add(U32.to_nat(a), j) : Nat} =
        PS.idx_nat(d, a, j, hd, hza, hj, haj)
      +hzj : {Arr.Arr.u32_zero_from(d, U32.from_nat(j)) == True{} : Bool} =
        FT.FT.u32_zero_from_from_nat(d, j, hd, hj)
      +hzsum : {Arr.Arr.u32_zero_from(d, U32.add(a, U32.from_nat(j)))
                == True{} : Bool} =
        FT.FT.u32_zero_from_of_to_nat_lt(d, U32.add(a, U32.from_nat(j)),
          Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.add(a, U32.from_nat(j))),
              FT.FT.pow2(d)),
            Nat.is_lt(Nat.add(U32.to_nat(a), j), FT.FT.pow2(d)), True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
              U32.to_nat(U32.add(a, U32.from_nat(j))),
              Nat.add(U32.to_nat(a), j), ih),
            haj))
      +einc : {U32.to_nat(U32.inc(U32.add(a, U32.from_nat(j))))
               == Nat.add(1n, Nat.add(U32.to_nat(a), j)) : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.inc(U32.add(a, U32.from_nat(j)))),
          Nat.add(1n, U32.to_nat(U32.add(a, U32.from_nat(j)))),
          Nat.add(1n, Nat.add(U32.to_nat(a), j)),
          FT.FT.u32_inc_to_nat(d, U32.add(a, U32.from_nat(j)), hd, hzsum),
          Equal.cong(Nat, Nat, z => Nat.add(1n, z),
            U32.to_nat(U32.add(a, U32.from_nat(j))), Nat.add(U32.to_nat(a), j),
            ih))
      Equal.trans(Nat,
        U32.to_nat(U32.add(a, U32.from_nat(1n+j))),
        U32.to_nat(U32.inc(U32.add(a, U32.from_nat(j)))),
        Nat.add(U32.to_nat(a), 1n+j),
        Equal.cong(U32, Nat, x => U32.to_nat(x),
          U32.add(a, U32.from_nat(1n+j)),
          U32.inc(U32.add(a, U32.from_nat(j))), PS.add_inc_r(a, U32.from_nat(j))),
        Equal.trans(Nat,
          U32.to_nat(U32.inc(U32.add(a, U32.from_nat(j)))),
          Nat.add(1n, Nat.add(U32.to_nat(a), j)), Nat.add(U32.to_nat(a), 1n+j),
          einc,
          Equal.trans(Nat, Nat.add(1n, Nat.add(U32.to_nat(a), j)),
            Nat.add(Nat.add(1n, U32.to_nat(a)), j), Nat.add(U32.to_nat(a), 1n+j),
            Equal.sym(Nat, Nat.add(Nat.add(1n, U32.to_nat(a)), j),
              Nat.add(1n, Nat.add(U32.to_nat(a), j)),
              NatProof.NatPrf.add_assoc(1n, U32.to_nat(a), j)),
          Equal.trans(Nat, Nat.add(Nat.add(1n, U32.to_nat(a)), j),
            Nat.add(Nat.add(U32.to_nat(a), 1n), j), Nat.add(U32.to_nat(a), 1n+j),
            Equal.cong(Nat, Nat, z => Nat.add(z, j), Nat.add(1n, U32.to_nat(a)),
              Nat.add(U32.to_nat(a), 1n),
              NatProof.NatPrf.add_comm(1n, U32.to_nat(a))),
            NatProof.NatPrf.add_assoc(U32.to_nat(a), 1n, j)))))

# ---------------------------------------------------------------------------
# The copy of the tuple list (`cpt`)
# ---------------------------------------------------------------------------
#
# `cpt` walks the source and the destination of a copy one cell at a time. The
# target is stated as a view built by the same walk: `PS.cpy` writes the first
# k source cells over the first k destination cells, so a step of the code is
# one step of `PS.cpy` and a cell outside the destination range is untouched.

# The view after copying the first k cells of s at src to dst.
def PS.cpy(+t: EV.EV.Tr, +s: EV.EV.Tr, +src: U32, +dst: U32, k: Nat) -> EV.EV.Tr:
  match k:
    case 0n:
      t
    case 1n++j:
      EV.EV.vset(PS.cpy(t, s, src, dst, j), U32.add(dst, U32.from_nat(j)),
        EV.EV.vget(s, U32.add(src, U32.from_nat(j))))

# Writing cells keeps the depth of the view.
def PS.cpy_depth(+d: Nat, +t: EV.EV.Tr, +s: EV.EV.Tr, +src: U32, +dst: U32,
    +k: Nat, +hd: EV.EV.TDepth(d, t)) ->
  EV.EV.TDepth(d, PS.cpy(t, s, src, dst, k)):
  match k:
    case 0n:
      hd
    case 1n++j:
      EV.EV.tdepth_vset(d, PS.cpy(t, s, src, dst, j),
        U32.add(dst, U32.from_nat(j)),
        EV.EV.vget(s, U32.add(src, U32.from_nat(j))),
        PS.cpy_depth(d, t, s, src, dst, j, hd))

# The copied cell holds its source cell.
def PS.cpy_cell(+d: Nat, +t: EV.EV.Tr, +s: EV.EV.Tr, +src: U32, +dst: U32,
    +j: Nat, +hd: EV.EV.TDepth(d, t)) ->
  {EV.EV.vget(PS.cpy(t, s, src, dst, 1n+j), U32.add(dst, U32.from_nat(j)))
   == EV.EV.vget(s, U32.add(src, U32.from_nat(j))) : U32}:
  EV.EV.vget_vset_same(d, PS.cpy(t, s, src, dst, j),
    U32.add(dst, U32.from_nat(j)),
    EV.EV.vget(s, U32.add(src, U32.from_nat(j))),
    PS.cpy_depth(d, t, s, src, dst, j, hd))

# A bound below `b` is below the successor of `b`.
def PS.le_succ_r(a: Nat, +b: Nat,
    +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      NatProof.Nat.is_le_zero_l(1n+b)
    case 1n++ap 0n:
      Empty.absurd({Nat.is_le(1n+ap, 1n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n++ap 1n++bp:
      PS.le_succ_r(ap, bp, h)

# A sum is below the same sum with a larger second summand.
def PS.lt_add_succ_r(+a: Nat, +j: Nat) ->
  {Nat.is_lt(Nat.add(a, j), Nat.add(a, 1n+j)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(a, j), Nat.add(a, 1n+j)),
    Nat.is_lt(Nat.add(a, j), 1n+Nat.add(a, j)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(a, j), z),
      Nat.add(a, 1n+j), Nat.add(1n, Nat.add(a, j)),
      NatProof.NatPrf.add_succ(a, j)),
    NatProof.Nat.is_lt_succ_self(Nat.add(a, j)))

# A number is at most itself plus a number.
def PS.le_add_r(+a: Nat, j: Nat) -> {Nat.is_le(a, Nat.add(a, j)) == True{} : Bool}:
  match j:
    case 0n:
      Equal.trans(Bool, Nat.is_le(a, Nat.add(a, 0n)), Nat.is_le(a, a), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(a, z), Nat.add(a, 0n), a,
          NatProof.NatPrf.add_zero(a)),
        NatProof.Nat.is_le_refl(a))
    case 1n++jp:
      Equal.trans(Bool, Nat.is_le(a, Nat.add(a, 1n+jp)),
        Nat.is_le(a, 1n+Nat.add(a, jp)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(a, z), Nat.add(a, 1n+jp),
          Nat.add(1n, Nat.add(a, jp)), NatProof.NatPrf.add_succ(a, jp)),
        PS.le_succ_r(a, Nat.add(a, jp), PS.le_add_r(a, jp)))

# A sum with a smaller second summand stays below a bound.
def PS.lt_add_succ(+D: Nat, +j: Nat, +P: Nat,
    +h: {Nat.is_lt(Nat.add(D, 1n+j), P) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(D, j), P) == True{} : Bool}:
  NatProof.Nat.is_le_lt_trans(Nat.add(D, j), Nat.add(D, 1n+j), P,
    NatProof.Nat.is_le_add_l(j, 1n+j, D,
      NatProof.Nat.is_le_of_lt(j, 1n+j, NatProof.Nat.is_lt_succ_self(j))), h)

# Replacing the right disjunct of an or by a weaker one.
def PS.or_second(+a: Bool, +b1: Bool, +b2: Bool,
    hbb: {b1 == True{} : Bool} -> {b2 == True{} : Bool},
    +h: {Bool.or(a, b1) == True{} : Bool}) -> {Bool.or(a, b2) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      hbb(h)

# Eliminate a Bool-or into a Type-valued branch.
def PS.or_elim(-T: Type, +a: Bool, +b: Bool,
    h: {Bool.or(a, b) == True{} : Bool},
    kt: {a == True{} : Bool} -> T, kf: {b == True{} : Bool} -> T) -> T:
  match a:
    case True{}:
      kt({==})
    case False{}:
      match b:
        case True{}:
          kf({==})
        case False{}:
          Empty.absurd(T, Logic.Proof.false_ne_true(h))

# A cell outside the copied range keeps its value.
def PS.cpy_frame(+d: Nat, +t: EV.EV.Tr, +s: EV.EV.Tr, +src: U32, +dst: U32,
    +k: Nat, +x: U32,
    +hd: EV.EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hzd: {Arr.Arr.u32_zero_from(d, dst) == True{} : Bool},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(dst), k), FT.FT.pow2(d)) == True{}
         : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hout: {Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
                    Nat.is_le(Nat.add(U32.to_nat(dst), k), U32.to_nat(x)))
            == True{} : Bool}) ->
  {EV.EV.vget(PS.cpy(t, s, src, dst, k), x) == EV.EV.vget(t, x) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      +hbj : {Nat.is_lt(Nat.add(U32.to_nat(dst), j), FT.FT.pow2(d))
              == True{} : Bool} =
        PS.lt_add_succ(U32.to_nat(dst), j, FT.FT.pow2(d), hb)
      +hj : {Nat.is_lt(j, FT.FT.pow2(d)) == True{} : Bool} =
        NatProof.Nat.is_le_lt_trans(j, Nat.add(U32.to_nat(dst), j),
          FT.FT.pow2(d), NatProof.Nat.is_le_add_self_l(U32.to_nat(dst), j),
          hbj)
      +ecell : {U32.to_nat(U32.add(dst, U32.from_nat(j)))
                == Nat.add(U32.to_nat(dst), j) : Nat} =
        PS.idx_nat(d, dst, j, hlt, hzd, hj, hbj)
      +hzcell : {Arr.Arr.u32_zero_from(d, U32.add(dst, U32.from_nat(j)))
                 == True{} : Bool} =
        FT.FT.u32_zero_from_of_to_nat_lt(d, U32.add(dst, U32.from_nat(j)),
          Equal.trans(Bool,
            Nat.is_lt(U32.to_nat(U32.add(dst, U32.from_nat(j))), FT.FT.pow2(d)),
            Nat.is_lt(Nat.add(U32.to_nat(dst), j), FT.FT.pow2(d)), True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
              U32.to_nat(U32.add(dst, U32.from_nat(j))),
              Nat.add(U32.to_nat(dst), j), ecell),
            hbj))
      +hneq : {U32.is_eq(U32.add(dst, U32.from_nat(j)), x) == False{} : Bool} =
        PS.or_elim({U32.is_eq(U32.add(dst, U32.from_nat(j)), x) == False{}
                    : Bool},
          Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
          Nat.is_le(Nat.add(U32.to_nat(dst), 1n+j), U32.to_nat(x)),
          hout,
          ha => GL.GL.ne_idx_sym(U32.add(dst, U32.from_nat(j)), x,
            Equal.trans(Bool,
              Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.add(dst, U32.from_nat(j)))),
              Nat.is_lt(U32.to_nat(x), Nat.add(U32.to_nat(dst), j)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z),
                U32.to_nat(U32.add(dst, U32.from_nat(j))),
                Nat.add(U32.to_nat(dst), j), ecell),
              NatProof.Nat.is_lt_le_trans(U32.to_nat(x), U32.to_nat(dst),
                Nat.add(U32.to_nat(dst), j), ha,
                PS.le_add_r(U32.to_nat(dst), j)))),
          hb2 => GL.GL.ne_idx(U32.add(dst, U32.from_nat(j)), x,
            Equal.trans(Bool,
              Nat.is_lt(U32.to_nat(U32.add(dst, U32.from_nat(j))),
                U32.to_nat(x)),
              Nat.is_lt(Nat.add(U32.to_nat(dst), j), U32.to_nat(x)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(x)),
                U32.to_nat(U32.add(dst, U32.from_nat(j))),
                Nat.add(U32.to_nat(dst), j), ecell),
              NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dst), j),
                Nat.add(U32.to_nat(dst), 1n+j), U32.to_nat(x),
                PS.lt_add_succ_r(U32.to_nat(dst), j), hb2))))
      +ecellw : {EV.EV.vget(
                  EV.EV.vset(PS.cpy(t, s, src, dst, j),
                    U32.add(dst, U32.from_nat(j)),
                    EV.EV.vget(s, U32.add(src, U32.from_nat(j)))), x)
                == EV.EV.vget(PS.cpy(t, s, src, dst, j), x) : U32} =
        EV.EV.vget_vset_diff(d, PS.cpy(t, s, src, dst, j),
          U32.add(dst, U32.from_nat(j)), x,
          EV.EV.vget(s, U32.add(src, U32.from_nat(j))),
          PS.cpy_depth(d, t, s, src, dst, j, hd), hlt, hzcell, hzx, hneq)
      +ih : {EV.EV.vget(PS.cpy(t, s, src, dst, j), x) == EV.EV.vget(t, x) : U32} =
        PS.cpy_frame(d, t, s, src, dst, j, x, hd, hlt, hzd, hbj, hzx,
          PS.or_second(Nat.is_lt(U32.to_nat(x), U32.to_nat(dst)),
            Nat.is_le(Nat.add(U32.to_nat(dst), 1n+j), U32.to_nat(x)),
            Nat.is_le(Nat.add(U32.to_nat(dst), j), U32.to_nat(x)),
            hb2 => NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(dst), j),
              Nat.add(U32.to_nat(dst), 1n+j), U32.to_nat(x),
              NatProof.Nat.is_le_add_l(j, 1n+j, U32.to_nat(dst),
                NatProof.Nat.is_le_of_lt(j, 1n+j,
                  NatProof.Nat.is_lt_succ_self(j))), hb2),
            hout))
      Equal.trans(U32, EV.EV.vget(PS.cpy(t, s, src, dst, 1n+j), x),
        EV.EV.vget(PS.cpy(t, s, src, dst, j), x), EV.EV.vget(t, x), ecellw, ih)

# ---------------------------------------------------------------------------
# Cell bounds and powers of two
# ---------------------------------------------------------------------------
#
# The loops decide their branch with `A.ge01` on 32-bit cells, but the bounds
# they carry are Nat bounds on those cells. The facts below are the bridge: a
# Nat bound below `2^d` is the 32-bit comparison against `pow2_u32(d)`, and for
# `d <= 30` that is a comparison against the literal `2^30` the layout uses.

# A Bool that is both true and false.
def PS.contra(b: Bool, +h: {b == True{} : Bool},
    +hf: {b == False{} : Bool}) -> Empty:
  Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, b, True{},
    Equal.sym(Bool, b, False{}, hf), h))

# `to_nat` of `2^k` is `FT.pow2(k)`, for a position inside the word.
def PS.to_nat_pow2_word(+k: Nat, +m: Nat,
    +hk: {Nat.is_lt(k, m) == True{} : Bool}) ->
  {Word.to_nat(m, Arr.Arr.pow2_word(k, m)) == FT.FT.pow2(k) : Nat}:
  match k m:
    case _ 0n:
      Empty.absurd(
        {Word.to_nat(0n, Arr.Arr.pow2_word(k, 0n)) == FT.FT.pow2(k) : Nat},
        PS.contra(Nat.is_lt(k, 0n), hk, FT.FT.nat_lt_zero_false(k)))
    case 0n 1n++mp:
      Equal.trans(Nat,
        Word.to_nat(1n+mp, Arr.Arr.pow2_word(0n, 1n+mp)),
        Nat.add(1n, Nat.double(Word.to_nat(mp, Word.zero(mp)))),
        1n,
        {==},
        Equal.trans(Nat,
          Nat.add(1n, Nat.double(Word.to_nat(mp, Word.zero(mp)))),
          Nat.add(1n, Nat.double(0n)),
          1n,
          Equal.cong(Nat, Nat, z => Nat.add(1n, Nat.double(z)),
            Word.to_nat(mp, Word.zero(mp)), 0n, FT.FT.word_to_nat_zero(mp)),
          {==}))
    case 1n++kp 1n++mp:
      +ih : {Word.to_nat(mp, Arr.Arr.pow2_word(kp, mp)) == FT.FT.pow2(kp)
             : Nat} =
        PS.to_nat_pow2_word(kp, mp, hk)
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

def PS.to_nat_pow2_u32(+k: Nat, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}) ->
  {U32.to_nat(Arr.Arr.pow2_u32(k)) == FT.FT.pow2(k) : Nat}:
  PS.to_nat_pow2_word(k, 32n, hk)

# `2^k <= 2^j` grows with the exponent.
def PS.pow2_le(+k: Nat, +j: Nat,
    +h: {Nat.is_le(k, j) == True{} : Bool}) ->
  {Nat.is_le(FT.FT.pow2(k), FT.FT.pow2(j)) == True{} : Bool}:
  match k j:
    case 0n 0n:
      NatProof.Nat.is_le_refl(1n)
    case 0n 1n+jp:
      NatProof.Nat.is_le_trans(1n, FT.FT.pow2(jp),
        Nat.add(FT.FT.pow2(jp), FT.FT.pow2(jp)), FT.FT.pow2_pos(jp),
        FT.FT.nat_le_add_l(FT.FT.pow2(jp), FT.FT.pow2(jp)))
    case 1n+kp 0n:
      Empty.absurd({Nat.is_le(FT.FT.pow2(1n+kp), 1n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+kp 1n+jp:
      +hi : {Nat.is_le(FT.FT.pow2(kp), FT.FT.pow2(jp)) == True{} : Bool} =
        PS.pow2_le(kp, jp, NatProof.Nat.is_le_succ_inv(kp, jp, h))
      FT.FT.nat_add_le_add(FT.FT.pow2(kp), FT.FT.pow2(jp),
        FT.FT.pow2(kp), FT.FT.pow2(jp), hi, hi)

# `2^30` in the 32-bit form is the literal the layout bounds use.
def PS.pow2_u32_30() -> {Arr.Arr.pow2_u32(30n) == 1073741824 : U32}:
  {==}

# A comparison below `2^30` written with the power of two is below the literal.
def PS.lt30_f(+u: U32,
    +h: {U32.is_lt(u, Arr.Arr.pow2_u32(30n)) == True{} : Bool}) ->
  {U32.is_lt(u, 1073741824) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(u, 1073741824),
    U32.is_lt(u, Arr.Arr.pow2_u32(30n)), True{},
    Equal.cong(U32, Bool, z => U32.is_lt(u, z), Arr.Arr.pow2_u32(30n),
      1073741824, PS.pow2_u32_30()),
    h)

# A Nat bound below `2^d` and a U32 word naming `2^d` give the U32 comparison.
def PS.lt_pow2_u32(+d: Nat, +u: U32, +p: U32,
    +ep: {U32.to_nat(p) == FT.FT.pow2(d) : Nat},
    +h: {Nat.is_lt(U32.to_nat(u), FT.FT.pow2(d)) == True{} : Bool}) ->
  {U32.is_lt(u, p) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(u, p), Nat.is_lt(U32.to_nat(u), U32.to_nat(p)),
    True{},
    FU.FU.u32_is_lt_nat(u, p),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(u), U32.to_nat(p)),
      Nat.is_lt(U32.to_nat(u), FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(u), z),
        U32.to_nat(p), FT.FT.pow2(d), ep),
      h))

# The 32-bit `2^d` for `d <= 30` is at most `2^30`.
def PS.pow2_u32_le30(+d: Nat,
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}) ->
  {U32.is_le(Arr.Arr.pow2_u32(d), 1073741824) == True{} : Bool}:
  +hle : {Nat.is_le(FT.FT.pow2(d), FT.FT.pow2(30n)) == True{} : Bool} =
    PS.pow2_le(d, 30n, hd30)
  +e2 : {U32.to_nat(Arr.Arr.pow2_u32(30n)) == FT.FT.pow2(30n) : Nat} =
    PS.to_nat_pow2_u32(30n, {==})
  +r1 : {Nat.is_le(U32.to_nat(Arr.Arr.pow2_u32(d)),
                   U32.to_nat(Arr.Arr.pow2_u32(30n)))
         == Nat.is_le(FT.FT.pow2(d), U32.to_nat(Arr.Arr.pow2_u32(30n)))
         : Bool} =
    Equal.cong(Nat, Bool,
      z => Nat.is_le(z, U32.to_nat(Arr.Arr.pow2_u32(30n))),
      U32.to_nat(Arr.Arr.pow2_u32(d)), FT.FT.pow2(d),
      PS.to_nat_pow2_u32(d, hd))
  +r2 : {Nat.is_le(FT.FT.pow2(d), U32.to_nat(Arr.Arr.pow2_u32(30n)))
         == Nat.is_le(FT.FT.pow2(d), FT.FT.pow2(30n)) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_le(FT.FT.pow2(d), z),
      U32.to_nat(Arr.Arr.pow2_u32(30n)), FT.FT.pow2(30n), e2)
  +hn : {Nat.is_le(U32.to_nat(Arr.Arr.pow2_u32(d)),
                   U32.to_nat(Arr.Arr.pow2_u32(30n))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_le(U32.to_nat(Arr.Arr.pow2_u32(d)),
        U32.to_nat(Arr.Arr.pow2_u32(30n))),
      Nat.is_le(FT.FT.pow2(d), U32.to_nat(Arr.Arr.pow2_u32(30n))),
      True{}, r1,
      Equal.trans(Bool,
        Nat.is_le(FT.FT.pow2(d), U32.to_nat(Arr.Arr.pow2_u32(30n))),
        Nat.is_le(FT.FT.pow2(d), FT.FT.pow2(30n)), True{}, r2, hle))
  Equal.trans(Bool,
    U32.is_le(Arr.Arr.pow2_u32(d), 1073741824),
    U32.is_le(Arr.Arr.pow2_u32(d), Arr.Arr.pow2_u32(30n)), True{},
    Equal.cong(U32, Bool, z => U32.is_le(Arr.Arr.pow2_u32(d), z),
      Arr.Arr.pow2_u32(30n), 1073741824, PS.pow2_u32_30()),
    Equal.trans(Bool,
      U32.is_le(Arr.Arr.pow2_u32(d), Arr.Arr.pow2_u32(30n)),
      Nat.is_le(U32.to_nat(Arr.Arr.pow2_u32(d)),
        U32.to_nat(Arr.Arr.pow2_u32(30n))), True{},
      FU.FU.u32_is_le_nat(Arr.Arr.pow2_u32(d), Arr.Arr.pow2_u32(30n)), hn))

# A cell below `2^d` is below `2^30` in the 32-bit comparison.
def PS.u32_lt30_of_nat(+d: Nat, +u: U32,
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +h: {Nat.is_lt(U32.to_nat(u), FT.FT.pow2(d)) == True{} : Bool}) ->
  {U32.is_lt(u, 1073741824) == True{} : Bool}:
  +hpu : {U32.is_lt(u, Arr.Arr.pow2_u32(d)) == True{} : Bool} =
    PS.lt_pow2_u32(d, u, Arr.Arr.pow2_u32(d), PS.to_nat_pow2_u32(d, hd), h)
  GL.GL.lt_le_trans(u, Arr.Arr.pow2_u32(d), 1073741824, hpu,
    PS.pow2_u32_le30(d, hd30, hd))

# A Nat inequality gives a Nat apartness, decided by matching the `is_eq`.
def PS.nat_ne_of_lt(+a: Nat, +b: Nat,
    +hlt: {Nat.is_lt(a, b) == True{} : Bool},
    eq: Bool, +eeq: {eq == Nat.is_eq(a, b) : Bool}) ->
  {Nat.is_eq(a, b) == False{} : Bool}:
  match eq:
    case False{}:
      Equal.sym(Bool, False{}, Nat.is_eq(a, b), eeq)
    case True{}:
      +eab : {a == b : Nat} =
        NatProof.NatPrf.is_eq_true(a, b,
          Equal.sym(Bool, True{}, Nat.is_eq(a, b), eeq))
      +hself : {Nat.is_lt(b, b) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(b, b), Nat.is_lt(a, b), True{},
          Equal.cong(Nat, Bool, x => Nat.is_lt(x, b), b, a,
            Equal.sym(Nat, a, b, eab)), hlt)
      Empty.absurd({Nat.is_eq(a, b) == False{} : Bool},
        NatProof.Nat.not_lt_self(b, hself))

# The same apartness from an order in the other direction.
def PS.nat_ne_of_gt(+a: Nat, +b: Nat,
    +hlt: {Nat.is_lt(b, a) == True{} : Bool},
    eq: Bool, +eeq: {eq == Nat.is_eq(a, b) : Bool}) ->
  {Nat.is_eq(a, b) == False{} : Bool}:
  match eq:
    case False{}:
      Equal.sym(Bool, False{}, Nat.is_eq(a, b), eeq)
    case True{}:
      +eab : {a == b : Nat} =
        NatProof.NatPrf.is_eq_true(a, b,
          Equal.sym(Bool, True{}, Nat.is_eq(a, b), eeq))
      +hself : {Nat.is_lt(b, b) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(b, b), Nat.is_lt(b, a), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(b, z), b, a,
            Equal.sym(Nat, a, b, eab)), hlt)
      Empty.absurd({Nat.is_eq(a, b) == False{} : Bool},
        NatProof.Nat.not_lt_self(b, hself))

# Two 32-bit cells are apart when their Nat indexes are apart.
def PS.u32_ne_of_nat_ne(+x: U32, +y: U32,
    +h: {Nat.is_eq(U32.to_nat(x), U32.to_nat(y)) == False{} : Bool}) ->
  {U32.is_eq(x, y) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(x, y),
    Nat.is_eq(U32.to_nat(x), U32.to_nat(y)), False{}, FU.FU.u32_is_eq_nat(x, y),
    h)

# Cells in increasing Nat order are different cells.
def PS.u32_ne_of_lt(+x: U32, +y: U32,
    +h: {Nat.is_lt(U32.to_nat(x), U32.to_nat(y)) == True{} : Bool}) ->
  {U32.is_eq(x, y) == False{} : Bool}:
  PS.u32_ne_of_nat_ne(x, y,
    PS.nat_ne_of_lt(U32.to_nat(x), U32.to_nat(y), h, Nat.is_eq(U32.to_nat(x),
      U32.to_nat(y)), {==}))

# The same for the order the other way.
def PS.u32_ne_of_gt(+x: U32, +y: U32,
    +h: {Nat.is_lt(U32.to_nat(y), U32.to_nat(x)) == True{} : Bool}) ->
  {U32.is_eq(x, y) == False{} : Bool}:
  PS.u32_ne_of_nat_ne(x, y,
    PS.nat_ne_of_gt(U32.to_nat(x), U32.to_nat(y), h, Nat.is_eq(U32.to_nat(x),
      U32.to_nat(y)), {==}))

# ---------------------------------------------------------------------------
# The copy loop (`cpt`)
# ---------------------------------------------------------------------------
#
# `cpt` copies `m` cells from `src` to `dst` and reads `src` once before the
# loop starts. The loop walks the two ranges upward: after `n` steps the view is
# `PS.cpy` of the first `n` cells and the value in hand is the source cell the
# next step writes. The destination range lies below the source range, so a
# write never touches a cell the loop still has to read.

# A cell whose word has bits from `k` up clear is below `2^30` for `k <= 30`.
def PS.lt30_of_zf(+k: Nat, +u: U32,
    +hk30: {Nat.is_le(k, 30n) == True{} : Bool},
    +hk32: {Nat.is_lt(k, 32n) == True{} : Bool},
    +hz: {Arr.Arr.u32_zero_from(k, u) == True{} : Bool}) ->
  {U32.is_lt(u, 1073741824) == True{} : Bool}:
  PS.u32_lt30_of_nat(k, u, hk30, hk32, FT.FT.u32_to_nat_zero_from(k, u, hz))

# The index `a + k` keeps its high bits clear when the Nat sum is below `2^d`.
def PS.zf_idx(+d: Nat, +a: U32, +k: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hza: {Arr.Arr.u32_zero_from(d, a) == True{} : Bool},
    +hk: {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool},
    +hsum: {Nat.is_lt(Nat.add(U32.to_nat(a), k), FT.FT.pow2(d)) == True{}
           : Bool}) ->
  {Arr.Arr.u32_zero_from(d, U32.add(a, U32.from_nat(k))) == True{} : Bool}:
  +e : {U32.to_nat(U32.add(a, U32.from_nat(k)))
        == Nat.add(U32.to_nat(a), k) : Nat} =
    PS.idx_nat(d, a, k, hd, hza, hk, hsum)
  FT.FT.u32_zero_from_of_to_nat_lt(d, U32.add(a, U32.from_nat(k)),
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(a, U32.from_nat(k))), FT.FT.pow2(d)),
      Nat.is_lt(Nat.add(U32.to_nat(a), k), FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
        U32.to_nat(U32.add(a, U32.from_nat(k))), Nat.add(U32.to_nat(a), k), e),
      hsum))

# `a <= a + b`.
def PS.nle_add_l(+a: Nat, +b: Nat) ->
  {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(a, Nat.add(a, b)),
    Nat.is_le(a, Nat.add(b, a)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(a, z), Nat.add(a, b), Nat.add(b, a),
      NatProof.NatPrf.add_comm(a, b)),
    NatProof.Nat.is_le_add_self_l(b, a))

# `1 + n <= n + (1 + j)`.
def PS.nle_succ_add(+n: Nat, +j: Nat) ->
  {Nat.is_le(1n+n, Nat.add(n, 1n+j)) == True{} : Bool}:
  NatProof.Nat.is_le_eq_l(Nat.add(n, 1n+j), Nat.add(n, 1n), 1n+n,
    NatProof.NatPrf.add_comm(n, 1n),
    NatProof.Nat.is_le_eq_r(Nat.add(n, 1n), Nat.add(Nat.add(n, 1n), j),
      Nat.add(n, 1n+j),
      NatProof.NatPrf.add_assoc(n, 1n, j),
      PS.nle_add_l(Nat.add(n, 1n), j)))

# `n < n + (1 + j)`.
def PS.nlt_add_succ(+n: Nat, +j: Nat) ->
  {Nat.is_lt(n, Nat.add(n, 1n+j)) == True{} : Bool}:
  NatProof.Nat.is_lt_le_trans(n, 1n+n, Nat.add(n, 1n+j),
    NatProof.Nat.is_lt_succ_self(n), PS.nle_succ_add(n, j))

# `n + (1 + j) == (1 + n) + j`.
def PS.add_succ_shift(+n: Nat, +j: Nat) ->
  {Nat.add(n, 1n+j) == Nat.add(1n+n, j) : Nat}:
  Equal.trans(Nat, Nat.add(n, 1n+j), Nat.add(Nat.add(n, 1n), j),
    Nat.add(1n+n, j),
    Equal.sym(Nat, Nat.add(Nat.add(n, 1n), j), Nat.add(n, 1n+j),
      NatProof.NatPrf.add_assoc(n, 1n, j)),
    Equal.cong(Nat, Nat, z => Nat.add(z, j), Nat.add(n, 1n), Nat.add(1n, n),
      NatProof.NatPrf.add_comm(n, 1n)))

# A positive number is above zero.
def PS.nlt_zero_of_pos(+x: Nat,
    +h: {Nat.is_le(1n, x) == True{} : Bool}) ->
  {Nat.is_lt(0n, x) == True{} : Bool}:
  match x:
    case 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+xp:
      {==}

# `a < b` and `b <= a` cannot both hold.
def PS.lt_le_absurd(a: Nat, b: Nat,
    +h1: {Nat.is_lt(a, b) == True{} : Bool},
    +h2: {Nat.is_le(b, a) == True{} : Bool}) -> Empty:
  match a b:
    case 0n 0n:
      Logic.Proof.false_ne_true(h1)
    case 0n 1n+bp:
      Logic.Proof.false_ne_true(h2)
    case 1n+ap 0n:
      Logic.Proof.false_ne_true(h1)
    case 1n+ap 1n+bp:
      PS.lt_le_absurd(ap, bp, h1, h2)

# `1 + a <= b` and `b <= a` cannot both hold.
def PS.le_succ_absurd(a: Nat, b: Nat,
    +h1: {Nat.is_le(1n+a, b) == True{} : Bool},
    +h2: {Nat.is_le(b, a) == True{} : Bool}) -> Empty:
  match a b:
    case 0n 0n:
      Logic.Proof.false_ne_true(h1)
    case 0n 1n+bp:
      Logic.Proof.false_ne_true(h2)
    case 1n+ap 0n:
      Logic.Proof.false_ne_true(h1)
    case 1n+ap 1n+bp:
      PS.le_succ_absurd(ap, bp, h1, h2)

# An or with a true left disjunct.
def PS.bool_or_l(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}) ->
  {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({Bool.or(False{}, b) == True{} : Bool},
        Logic.Proof.false_ne_true(ha))

# The read cursor stays outside the written range in both layouts of the copy:
# with `dst + m <= src` it is beyond it, with `src + m <= dst` it is below it
# (the engine copies the phase-1 tuples up into the phase-2 region). Either way
# the pending read is untouched and the cell is a different cell.
def PS.cpt_away(+dst: U32, +m: U32, +src: U32, +n: Nat, +x2: U32, +dnf: U32,
    +hdisj: {Bool.or(
        Nat.is_le(Nat.add(U32.to_nat(dst), U32.to_nat(m)), U32.to_nat(src)),
        Nat.is_le(Nat.add(U32.to_nat(src), U32.to_nat(m)), U32.to_nat(dst)))
      == True{} : Bool},
    +hnm: {Nat.is_lt(n, U32.to_nat(m)) == True{} : Bool},
    +h1m: {Nat.is_lt(1n+n, U32.to_nat(m)) == True{} : Bool},
    +hxn: {U32.to_nat(x2) == Nat.add(U32.to_nat(src), 1n+n) : Nat},
    +hden: {U32.to_nat(dnf) == Nat.add(U32.to_nat(dst), n) : Nat}) ->
  Arr.Arr.DPair<
    {Bool.or(Nat.is_lt(U32.to_nat(x2), U32.to_nat(dst)),
             Nat.is_le(Nat.add(U32.to_nat(dst), n), U32.to_nat(x2))) == True{}
     : Bool},
    {U32.is_eq(dnf, x2) == False{} : Bool}>:
  PS.or_elim(
    Arr.Arr.DPair<
      {Bool.or(Nat.is_lt(U32.to_nat(x2), U32.to_nat(dst)),
               Nat.is_le(Nat.add(U32.to_nat(dst), n), U32.to_nat(x2)))
       == True{} : Bool},
      {U32.is_eq(dnf, x2) == False{} : Bool}>,
    Nat.is_le(Nat.add(U32.to_nat(dst), U32.to_nat(m)), U32.to_nat(src)),
    Nat.is_le(Nat.add(U32.to_nat(src), U32.to_nat(m)), U32.to_nat(dst)),
    hdisj,
    hd =>
      +hlt : {Nat.is_lt(Nat.add(U32.to_nat(dst), n),
          Nat.add(U32.to_nat(dst), U32.to_nat(m))) == True{} : Bool} =
        FT.FT.nat_lt_add_l(n, U32.to_nat(m), U32.to_nat(dst), hnm)
      +hsrc_le : {Nat.is_le(U32.to_nat(src), U32.to_nat(x2)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(U32.to_nat(src), U32.to_nat(x2)),
          Nat.is_le(U32.to_nat(src), Nat.add(U32.to_nat(src), 1n+n)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(U32.to_nat(src), z),
            U32.to_nat(x2), Nat.add(U32.to_nat(src), 1n+n), hxn),
          PS.le_add_r(U32.to_nat(src), 1n+n))
      +hm_le : {Nat.is_le(Nat.add(U32.to_nat(dst), U32.to_nat(m)),
          U32.to_nat(x2)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(dst), U32.to_nat(m)),
          U32.to_nat(src), U32.to_nat(x2), hd, hsrc_le)
      +hltx : {Nat.is_lt(Nat.add(U32.to_nat(dst), n), U32.to_nat(x2))
               == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dst), n),
          Nat.add(U32.to_nat(dst), U32.to_nat(m)), U32.to_nat(x2), hlt, hm_le)
      +hle : {Nat.is_le(Nat.add(U32.to_nat(dst), n), U32.to_nat(x2))
              == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(dst), n), U32.to_nat(x2),
          hltx)
      +hdn_lt : {Nat.is_lt(U32.to_nat(dnf), U32.to_nat(x2)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(dnf), U32.to_nat(x2)),
          Nat.is_lt(Nat.add(U32.to_nat(dst), n), U32.to_nat(x2)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(x2)),
            U32.to_nat(dnf), Nat.add(U32.to_nat(dst), n), hden),
          hltx)
      Arr.DPair{
        FT.FT.bool_or_r(Nat.is_lt(U32.to_nat(x2), U32.to_nat(dst)),
          Nat.is_le(Nat.add(U32.to_nat(dst), n), U32.to_nat(x2)), hle),
        PS.u32_ne_of_lt(dnf, x2, hdn_lt)},
    hu =>
      +hlt : {Nat.is_lt(Nat.add(U32.to_nat(src), 1n+n),
          Nat.add(U32.to_nat(src), U32.to_nat(m))) == True{} : Bool} =
        FT.FT.nat_lt_add_l(1n+n, U32.to_nat(m), U32.to_nat(src), h1m)
      +hx_lt_dst : {Nat.is_lt(U32.to_nat(x2), U32.to_nat(dst)) == True{}
                   : Bool} =
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(x2), U32.to_nat(dst)),
          Nat.is_lt(Nat.add(U32.to_nat(src), 1n+n), U32.to_nat(dst)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(dst)),
            U32.to_nat(x2), Nat.add(U32.to_nat(src), 1n+n), hxn),
          NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(src), 1n+n),
            Nat.add(U32.to_nat(src), U32.to_nat(m)), U32.to_nat(dst), hlt, hu))
      +hdst_le : {Nat.is_le(U32.to_nat(dst), U32.to_nat(dnf)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(U32.to_nat(dst), U32.to_nat(dnf)),
          Nat.is_le(U32.to_nat(dst), Nat.add(U32.to_nat(dst), n)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(U32.to_nat(dst), z),
            U32.to_nat(dnf), Nat.add(U32.to_nat(dst), n), hden),
          PS.le_add_r(U32.to_nat(dst), n))
      +hx_lt_dnf : {Nat.is_lt(U32.to_nat(x2), U32.to_nat(dnf)) == True{}
                   : Bool} =
        NatProof.Nat.is_lt_le_trans(U32.to_nat(x2), U32.to_nat(dst),
          U32.to_nat(dnf), hx_lt_dst, hdst_le)
      Arr.DPair{
        PS.bool_or_l(Nat.is_lt(U32.to_nat(x2), U32.to_nat(dst)),
          Nat.is_le(Nat.add(U32.to_nat(dst), n), U32.to_nat(x2)), hx_lt_dst),
        PS.u32_ne_of_gt(dnf, x2, hx_lt_dnf)})

# The loop's state: the copied prefix, the counter, the source cell in hand and
# the two `2^31` bounds the 32-bit comparisons need.
def PS.cpt_inv(+i: U32, +src: U32, +dst: U32, +n: Nat, +m0: EV.EV.Tr,
    -a2: Array<U32>, +v: U32) -> Data:
  Arr.Arr.DPair<{EV.EV.view(a2) == PS.cpy(m0, m0, src, dst, n) : EV.EV.Tr},
    Arr.Arr.DPair<{i == U32.from_nat(n) : U32},
      Arr.Arr.DPair<{v == EV.EV.vget(m0, U32.add(src, U32.from_nat(n))) : U32},
        Arr.Arr.DPair<{Arr.Arr.u32_zero_from(31n, i) == True{} : Bool},
          {U32.is_lt(U32.inc(i), 2147483648) == True{} : Bool}>>>>


# The loop, one step at a time. `j + 1` steps remain, so one write happens; the
# counter is either below the end of the range, where the read continues the
# loop, or at it, where the loop halts after this write.
def PS.cpt_pos(+j: Nat, +i: U32, +m: U32, +src: U32, +dst: U32, +n: Nat,
    +d: Nat, +m0: EV.EV.Tr, +hdm: EV.EV.TDepth(d, m0),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzd: {Arr.Arr.u32_zero_from(d, dst) == True{} : Bool},
    +hzs: {Arr.Arr.u32_zero_from(d, src) == True{} : Bool},
    +hdpow: {Nat.is_lt(Nat.add(U32.to_nat(dst), U32.to_nat(m)), FT.FT.pow2(d))
             == True{} : Bool},
    +hspow: {Nat.is_lt(Nat.add(U32.to_nat(src), U32.to_nat(m)), FT.FT.pow2(d))
             == True{} : Bool},
    +hdisj: {Bool.or(
        Nat.is_le(Nat.add(U32.to_nat(dst), U32.to_nat(m)), U32.to_nat(src)),
        Nat.is_le(Nat.add(U32.to_nat(src), U32.to_nat(m)), U32.to_nat(dst)))
      == True{} : Bool},
    +hnk: {Nat.add(n, 1n+j) == U32.to_nat(m) : Nat},
    +hnpow: {Nat.is_lt(n, FT.FT.pow2(d)) == True{} : Bool},
    a2: Array<U32>, +v: U32, b: Bool,
    +eb: {b == U32.is_ge(U32.inc(i), m) : Bool},
    inv: PS.cpt_inv(i, src, dst, n, m0, a2, v)) ->
  Sigma<&1, &1, Array<U32>, r =>
    {EV.EV.view(r) == PS.cpy(m0, m0, src, dst, U32.to_nat(m)) : EV.EV.Tr}>:
  match j:
    case 0n:
      match b:
        case True{}:
          Arr.DPair{+evn, +r1} = inv
          Arr.DPair{+ei, +r2} = r1
          Arr.DPair{+hv, +r3} = r2
          +dn : U32 = U32.add(dst, i)
          +dnf : U32 = U32.add(dst, U32.from_nat(n))
          +xk : U32 = U32.add(src, U32.from_nat(n))
          +mv : EV.EV.Tr = PS.cpy(m0, m0, src, dst, n)
          +edn : {dn == dnf : U32} =
            Equal.cong(U32, U32, x => U32.add(dst, x), i, U32.from_nat(n), ei)
          +enw : {EV.EV.vset(mv, dn, v)
                  == PS.cpy(m0, m0, src, dst, 1n+n) : EV.EV.Tr} =
            Equal.trans(EV.EV.Tr, EV.EV.vset(mv, dn, v),
              EV.EV.vset(mv, dnf, EV.EV.vget(m0, xk)),
              PS.cpy(m0, m0, src, dst, 1n+n),
              Equal.trans(EV.EV.Tr, EV.EV.vset(mv, dn, v),
                EV.EV.vset(mv, dnf, v),
                EV.EV.vset(mv, dnf, EV.EV.vget(m0, xk)),
                Equal.cong(U32, EV.EV.Tr, z => EV.EV.vset(mv, z, v), dn, dnf,
                  edn),
                Equal.cong(U32, EV.EV.Tr, z => EV.EV.vset(mv, dnf, z), v,
                  EV.EV.vget(m0, xk), hv)),
              {==})
          +enj : {Nat.add(1n, n) == U32.to_nat(m) : Nat} =
            Equal.trans(Nat, Nat.add(1n, n), Nat.add(n, 1n), U32.to_nat(m),
              NatProof.NatPrf.add_comm(1n, n), hnk)
          +ecp : {PS.cpy(m0, m0, src, dst, 1n+n)
                  == PS.cpy(m0, m0, src, dst, U32.to_nat(m)) : EV.EV.Tr} =
            Equal.cong(Nat, EV.EV.Tr, z => PS.cpy(m0, m0, src, dst, z), 1n+n,
              U32.to_nat(m), enj)
          TW.TW.set_use(
            q => Sigma<&1, &1, Array<U32>, r =>
              {EV.EV.view(r) == PS.cpy(m0, m0, src, dst, U32.to_nat(m))
               : EV.EV.Tr}>,
            a2, dn, v, mv, evn,
            b3 => e3 => ev3 =>
              TW.TW.read_use(
                q => Sigma<&1, &1, Array<U32>, r =>
                  {EV.EV.view(r) == PS.cpy(m0, m0, src, dst, U32.to_nat(m))
                   : EV.EV.Tr}>,
                b3, 0, EV.EV.vset(mv, dn, v), ev3,
                a4 => w => e4 => ev4 => ew =>
                  (a4, Equal.trans(EV.EV.Tr, EV.EV.view(a4),
                    EV.EV.vset(mv, dn, v),
                    PS.cpy(m0, m0, src, dst, U32.to_nat(m)), ev4,
                    Equal.trans(EV.EV.Tr, EV.EV.vset(mv, dn, v),
                      PS.cpy(m0, m0, src, dst, 1n+n),
                      PS.cpy(m0, m0, src, dst, U32.to_nat(m)), enw, ecp)))))
        case False{}:
          Arr.DPair{+evn, +r1} = inv
          Arr.DPair{+ei, +r2} = r1
          Arr.DPair{+ei0, +r3} = r2
          Arr.DPair{+hzi, +hib} = r3
          +ek : {U32.to_nat(i) == n : Nat} =
            Equal.trans(Nat, U32.to_nat(i), U32.to_nat(U32.from_nat(n)), n,
              Equal.cong(U32, Nat, x => U32.to_nat(x), i, U32.from_nat(n), ei),
              FT.FT.u32_to_nat_from_nat(d, n, hlt, hnpow))
          +eiK : {U32.to_nat(U32.inc(i)) == 1n+n : Nat} =
            Equal.trans(Nat, U32.to_nat(U32.inc(i)),
              Nat.add(1n, U32.to_nat(i)), 1n+n,
              FT.FT.u32_inc_to_nat(31n, i, {==}, hzi),
              Equal.cong(Nat, Nat, x => Nat.add(1n, x), U32.to_nat(i), n, ek))
          +ehge : {U32.is_ge(U32.inc(i), m) == False{} : Bool} =
            Equal.trans(Bool, U32.is_ge(U32.inc(i), m), b, False{},
              Equal.sym(Bool, b, U32.is_ge(U32.inc(i), m), eb), {==})
          +ehlt : {U32.is_lt(U32.inc(i), m) == True{} : Bool} =
            TW.TW.u32_not_ge_lt(U32.inc(i), m, ehge)
          +ehltn : {Nat.is_lt(1n+n, U32.to_nat(m)) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_lt(1n+n, U32.to_nat(m)),
              Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(m)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(m)), 1n+n,
                U32.to_nat(U32.inc(i)),
                Equal.sym(Nat, U32.to_nat(U32.inc(i)), 1n+n, eiK)),
              Equal.trans(Bool,
                Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(m)),
                U32.is_lt(U32.inc(i), m), True{},
                Equal.sym(Bool, U32.is_lt(U32.inc(i), m),
                  Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(m)),
                  FU.FU.u32_is_lt_nat(U32.inc(i), m)), ehlt))
          Empty.absurd(
            Sigma<&1, &1, Array<U32>, r =>
              {EV.EV.view(r) == PS.cpy(m0, m0, src, dst, U32.to_nat(m))
               : EV.EV.Tr}>,
            NatProof.Nat.not_lt_self(1n+n,
              Equal.trans(Bool, Nat.is_lt(1n+n, 1n+n),
                Nat.is_lt(1n+n, U32.to_nat(m)), True{},
                Equal.sym(Bool, Nat.is_lt(1n+n, U32.to_nat(m)),
                  Nat.is_lt(1n+n, 1n+n),
                  Equal.cong(Nat, Bool, z => Nat.is_lt(1n+n, z), U32.to_nat(m),
                    1n+n,
                    Equal.trans(Nat, U32.to_nat(m), Nat.add(n, 1n), 1n+n,
                      Equal.sym(Nat, Nat.add(n, 1n), U32.to_nat(m), hnk),
                      NatProof.NatPrf.add_comm(n, 1n)))),
                ehltn)))
    case 1n+jp:
      match b:
        case True{}:
          Arr.DPair{+ei0, +r1} = inv
          Arr.DPair{+ei, +r2} = r1
          Arr.DPair{+hv0, +r3} = r2
          Arr.DPair{+hzi, +hib0} = r3
          +ehge : {U32.is_ge(U32.inc(i), m) == True{} : Bool} =
            Equal.trans(Bool, U32.is_ge(U32.inc(i), m), b, True{},
              Equal.sym(Bool, b, U32.is_ge(U32.inc(i), m), eb), {==})
          +ehgen : {Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(m))
                    == True{} : Bool} =
            Equal.trans(Bool,
              Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(m)),
              U32.is_ge(U32.inc(i), m), True{},
              Equal.sym(Bool, U32.is_ge(U32.inc(i), m),
                Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(m)),
                FU.FU.u32_is_ge_nat(U32.inc(i), m)), ehge)
          +ek : {U32.to_nat(i) == n : Nat} =
            Equal.trans(Nat, U32.to_nat(i), U32.to_nat(U32.from_nat(n)), n,
              Equal.cong(U32, Nat, x => U32.to_nat(x), i, U32.from_nat(n), ei),
              FT.FT.u32_to_nat_from_nat(d, n, hlt, hnpow))
          +eiK : {U32.to_nat(U32.inc(i)) == 1n+n : Nat} =
            Equal.trans(Nat, U32.to_nat(U32.inc(i)),
              Nat.add(1n, U32.to_nat(i)), 1n+n,
              FT.FT.u32_inc_to_nat(31n, i, {==}, hzi),
              Equal.cong(Nat, Nat, x => Nat.add(1n, x), U32.to_nat(i), n, ek))
          +hgen : {Nat.is_le(U32.to_nat(m), 1n+n) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_le(U32.to_nat(m), 1n+n),
              Nat.is_le(U32.to_nat(m), U32.to_nat(U32.inc(i))), True{},
              Equal.cong(Nat, Bool, z => Nat.is_le(U32.to_nat(m), z), 1n+n,
                U32.to_nat(U32.inc(i)),
                Equal.sym(Nat, U32.to_nat(U32.inc(i)), 1n+n, eiK)),
              Equal.trans(Bool,
                Nat.is_le(U32.to_nat(m), U32.to_nat(U32.inc(i))),
                Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(m)), True{},
                Equal.sym(Bool,
                  Nat.is_ge(U32.to_nat(U32.inc(i)), U32.to_nat(m)),
                  Nat.is_le(U32.to_nat(m), U32.to_nat(U32.inc(i))),
                  TW.TW.ge_le(U32.to_nat(U32.inc(i)), U32.to_nat(m))),
                ehgen))
          +eqm : {Nat.add(1n+n, 1n+jp) == U32.to_nat(m) : Nat} =
            Equal.trans(Nat, Nat.add(1n+n, 1n+jp), Nat.add(n, 1n+(1n+jp)),
              U32.to_nat(m),
              Equal.sym(Nat, Nat.add(n, 1n+(1n+jp)), Nat.add(1n+n, 1n+jp),
                PS.add_succ_shift(n, 1n+jp)), hnk)
          Empty.absurd(
            Sigma<&1, &1, Array<U32>, r =>
              {EV.EV.view(r) == PS.cpy(m0, m0, src, dst, U32.to_nat(m))
               : EV.EV.Tr}>,
            PS.le_succ_absurd(1n+n, 1n+n,
              NatProof.Nat.is_le_trans(1n+(1n+n), U32.to_nat(m), 1n+n,
                NatProof.Nat.is_le_eq_r(1n+(1n+n), Nat.add(1n+n, 1n+jp),
                  U32.to_nat(m), eqm, PS.nle_succ_add(1n+n, jp)),
                hgen),
              NatProof.Nat.is_le_refl(1n+n)))
        case False{}:
          Arr.DPair{+evn, +r1} = inv
          Arr.DPair{+ei, +r2} = r1
          Arr.DPair{+hv, +r3} = r2
          Arr.DPair{+hzi, +hib} = r3
          +dn : U32 = U32.add(dst, i)
          +dnf : U32 = U32.add(dst, U32.from_nat(n))
          +xk : U32 = U32.add(src, U32.from_nat(n))
          +x2 : U32 = U32.add(src, U32.from_nat(1n+n))
          +mv : EV.EV.Tr = PS.cpy(m0, m0, src, dst, n)
          +ek : {U32.to_nat(i) == n : Nat} =
            Equal.trans(Nat, U32.to_nat(i), U32.to_nat(U32.from_nat(n)), n,
              Equal.cong(U32, Nat, x => U32.to_nat(x), i, U32.from_nat(n), ei),
              FT.FT.u32_to_nat_from_nat(d, n, hlt, hnpow))
          +ei2 : {U32.inc(i) == U32.from_nat(1n+n) : U32} =
            Equal.cong(U32, U32, x => U32.inc(x), i, U32.from_nat(n), ei)
          +eiK : {U32.to_nat(U32.inc(i)) == 1n+n : Nat} =
            Equal.trans(Nat, U32.to_nat(U32.inc(i)),
              Nat.add(1n, U32.to_nat(i)), 1n+n,
              FT.FT.u32_inc_to_nat(31n, i, {==}, hzi),
              Equal.cong(Nat, Nat, x => Nat.add(1n, x), U32.to_nat(i), n, ek))
          +edn : {dn == dnf : U32} =
            Equal.cong(U32, U32, x => U32.add(dst, x), i, U32.from_nat(n), ei)
          +enw : {EV.EV.vset(mv, dn, v)
                  == PS.cpy(m0, m0, src, dst, 1n+n) : EV.EV.Tr} =
            Equal.trans(EV.EV.Tr, EV.EV.vset(mv, dn, v),
              EV.EV.vset(mv, dnf, EV.EV.vget(m0, xk)),
              PS.cpy(m0, m0, src, dst, 1n+n),
              Equal.trans(EV.EV.Tr, EV.EV.vset(mv, dn, v),
                EV.EV.vset(mv, dnf, v),
                EV.EV.vset(mv, dnf, EV.EV.vget(m0, xk)),
                Equal.cong(U32, EV.EV.Tr, z => EV.EV.vset(mv, z, v), dn, dnf,
                  edn),
                Equal.cong(U32, EV.EV.Tr, z => EV.EV.vset(mv, dnf, z), v,
                  EV.EV.vget(m0, xk), hv)),
              {==})
          +ehge : {U32.is_ge(U32.inc(i), m) == False{} : Bool} =
            Equal.trans(Bool, U32.is_ge(U32.inc(i), m), b, False{},
              Equal.sym(Bool, b, U32.is_ge(U32.inc(i), m), eb), {==})
          +ehlt : {U32.is_lt(U32.inc(i), m) == True{} : Bool} =
            TW.TW.u32_not_ge_lt(U32.inc(i), m, ehge)
          +ehltn : {Nat.is_lt(1n+n, U32.to_nat(m)) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_lt(1n+n, U32.to_nat(m)),
              Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(m)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(m)), 1n+n,
                U32.to_nat(U32.inc(i)),
                Equal.sym(Nat, U32.to_nat(U32.inc(i)), 1n+n, eiK)),
              Equal.trans(Bool,
                Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(m)),
                U32.is_lt(U32.inc(i), m), True{},
                Equal.sym(Bool, U32.is_lt(U32.inc(i), m),
                  Nat.is_lt(U32.to_nat(U32.inc(i)), U32.to_nat(m)),
                  FU.FU.u32_is_lt_nat(U32.inc(i), m)), ehlt))
          +hnm_lt : {Nat.is_lt(n, U32.to_nat(m)) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_lt(n, U32.to_nat(m)),
              Nat.is_lt(n, Nat.add(n, 1n+j)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_lt(n, z), U32.to_nat(m),
                Nat.add(n, 1n+j),
                Equal.sym(Nat, Nat.add(n, 1n+j), U32.to_nat(m), hnk)),
              PS.nlt_add_succ(n, j))
          +h1n_le : {Nat.is_le(1n+n, U32.to_nat(m)) == True{} : Bool} =
            NatProof.Nat.is_le_of_lt(1n+n, U32.to_nat(m), ehltn)
          +hnm_le : {Nat.is_le(n, U32.to_nat(m)) == True{} : Bool} =
            NatProof.Nat.is_le_of_lt(n, U32.to_nat(m), hnm_lt)
          +hnd : {Nat.is_lt(Nat.add(U32.to_nat(dst), n), FT.FT.pow2(d))
                  == True{} : Bool} =
            NatProof.Nat.is_lt_le_trans(Nat.add(U32.to_nat(dst), n),
              Nat.add(U32.to_nat(dst), U32.to_nat(m)), FT.FT.pow2(d),
              FT.FT.nat_lt_add_l(n, U32.to_nat(m), U32.to_nat(dst), hnm_lt),
              NatProof.Nat.is_le_of_lt(Nat.add(U32.to_nat(dst), U32.to_nat(m)),
                FT.FT.pow2(d), hdpow))
          +hm_pow : {Nat.is_lt(U32.to_nat(m), FT.FT.pow2(d)) == True{} : Bool} =
            NatProof.Nat.is_le_lt_trans(U32.to_nat(m),
              Nat.add(U32.to_nat(dst), U32.to_nat(m)), FT.FT.pow2(d),
              NatProof.Nat.is_le_add_self_l(U32.to_nat(dst), U32.to_nat(m)),
              hdpow)
          +hm30 : {U32.is_lt(m, 1073741824) == True{} : Bool} =
            PS.u32_lt30_of_nat(d, m, hd30, hlt, hm_pow)
          +hm31 : {U32.is_lt(m, 2147483648) == True{} : Bool} =
            GL.GL.lt31_of_lt30(m, hm30)
          +h1n_pow : {Nat.is_lt(1n+n, FT.FT.pow2(d)) == True{} : Bool} =
            NatProof.Nat.is_le_lt_trans(1n+n, U32.to_nat(m), FT.FT.pow2(d),
              h1n_le, hm_pow)
          +hsum_s : {Nat.is_lt(Nat.add(U32.to_nat(src), 1n+n), FT.FT.pow2(d))
                     == True{} : Bool} =
            NatProof.Nat.is_le_lt_trans(Nat.add(U32.to_nat(src), 1n+n),
              Nat.add(U32.to_nat(src), U32.to_nat(m)), FT.FT.pow2(d),
              NatProof.Nat.is_le_add_l(1n+n, U32.to_nat(m), U32.to_nat(src),
                h1n_le), hspow)
          +hx2z : {Arr.Arr.u32_zero_from(d, x2) == True{} : Bool} =
            PS.zf_idx(d, src, 1n+n, hlt, hzs, h1n_pow, hsum_s)
          +hxn : {U32.to_nat(x2) == Nat.add(U32.to_nat(src), 1n+n) : Nat} =
            PS.idx_nat(d, src, 1n+n, hlt, hzs, h1n_pow, hsum_s)
          +hden : {U32.to_nat(dnf) == Nat.add(U32.to_nat(dst), n) : Nat} =
            PS.idx_nat(d, dst, n, hlt, hzd, hnpow, hnd)
          +hdnz : {Arr.Arr.u32_zero_from(d, dnf) == True{} : Bool} =
            PS.zf_idx(d, dst, n, hlt, hzd, hnpow, hnd)
          +eaw : Arr.Arr.DPair<
              {Bool.or(Nat.is_lt(U32.to_nat(x2), U32.to_nat(dst)),
                       Nat.is_le(Nat.add(U32.to_nat(dst), n), U32.to_nat(x2)))
               == True{} : Bool},
              {U32.is_eq(dnf, x2) == False{} : Bool}> =
            PS.cpt_away(dst, m, src, n, x2, dnf, hdisj, hnm_lt, ehltn, hxn,
              hden)
          +hor : {Bool.or(Nat.is_lt(U32.to_nat(x2), U32.to_nat(dst)),
                          Nat.is_le(Nat.add(U32.to_nat(dst), n), U32.to_nat(x2)))
                  == True{} : Bool} =
            Arr.Arr.dpair_l(
              {Bool.or(Nat.is_lt(U32.to_nat(x2), U32.to_nat(dst)),
                       Nat.is_le(Nat.add(U32.to_nat(dst), n), U32.to_nat(x2)))
               == True{} : Bool},
              {U32.is_eq(dnf, x2) == False{} : Bool}, eaw)
          +hne : {U32.is_eq(dnf, x2) == False{} : Bool} =
            Arr.Arr.dpair_r(
              {Bool.or(Nat.is_lt(U32.to_nat(x2), U32.to_nat(dst)),
                       Nat.is_le(Nat.add(U32.to_nat(dst), n), U32.to_nat(x2)))
               == True{} : Bool},
              {U32.is_eq(dnf, x2) == False{} : Bool}, eaw)
          +evd : {EV.EV.vget(EV.EV.vset(mv, dnf, v), x2) == EV.EV.vget(mv, x2)
                  : U32} =
            EV.EV.vget_vset_diff(d, mv, dnf, x2, v,
              PS.cpy_depth(d, m0, m0, src, dst, n, hdm), hlt, hdnz, hx2z, hne)
          +evf : {EV.EV.vget(mv, x2) == EV.EV.vget(m0, x2) : U32} =
            PS.cpy_frame(d, m0, m0, src, dst, n, x2, hdm, hlt, hzd, hnd, hx2z,
              hor)
          +hv2 : {EV.EV.vget(EV.EV.vset(mv, dn, v), x2) == EV.EV.vget(m0, x2)
                  : U32} =
            Equal.trans(U32, EV.EV.vget(EV.EV.vset(mv, dn, v), x2),
              EV.EV.vget(EV.EV.vset(mv, dnf, v), x2), EV.EV.vget(m0, x2),
              Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x2),
                EV.EV.vset(mv, dn, v), EV.EV.vset(mv, dnf, v),
                Equal.cong(U32, EV.EV.Tr, z => EV.EV.vset(mv, z, v), dn, dnf,
                  edn)),
              Equal.trans(U32, EV.EV.vget(EV.EV.vset(mv, dnf, v), x2),
                EV.EV.vget(mv, x2), EV.EV.vget(m0, x2), evd, evf))
          TW.TW.set_use(
            q => Sigma<&1, &1, Array<U32>, r =>
              {EV.EV.view(r) == PS.cpy(m0, m0, src, dst, U32.to_nat(m))
               : EV.EV.Tr}>,
            a2, dn, v, mv, evn,
            b3 => e3 => ev3 =>
              TW.TW.read_use(
                q => Sigma<&1, &1, Array<U32>, r =>
                  {EV.EV.view(r) == PS.cpy(m0, m0, src, dst, U32.to_nat(m))
                   : EV.EV.Tr}>,
                b3, x2, EV.EV.vset(mv, dn, v), ev3,
                a4 => w => e4 => ev4 => ew =>
                  +hnk2 : {Nat.add(1n+n, 1n+jp) == U32.to_nat(m) : Nat} =
                    Equal.trans(Nat, Nat.add(1n+n, 1n+jp),
                      Nat.add(n, 1n+(1n+jp)), U32.to_nat(m),
                      Equal.sym(Nat, Nat.add(n, 1n+(1n+jp)),
                        Nat.add(1n+n, 1n+jp), PS.add_succ_shift(n, 1n+jp)),
                      hnk)
                  +hzi2 : {Arr.Arr.u32_zero_from(31n, U32.inc(i)) == True{}
                           : Bool} =
                    TW.TW.zf_of_lt(U32.inc(i), hib)
                  +hib2 : {U32.is_lt(U32.inc(U32.inc(i)), 2147483648)
                           == True{} : Bool} =
                    TW.TW.inc_lt31(U32.inc(i), m, hm31, hzi2, ehlt)
                  +hv2b : {w == EV.EV.vget(m0, x2) : U32} =
                    Equal.trans(U32, w, EV.EV.vget(EV.EV.vset(mv, dn, v), x2),
                      EV.EV.vget(m0, x2), ew, hv2)
                  +evk : {EV.EV.view(a4) == PS.cpy(m0, m0, src, dst, 1n+n)
                          : EV.EV.Tr} =
                    Equal.trans(EV.EV.Tr, EV.EV.view(a4),
                      EV.EV.vset(mv, dn, v), PS.cpy(m0, m0, src, dst, 1n+n),
                      ev4, enw)
                  +inv2 : PS.cpt_inv(U32.inc(i), src, dst, 1n+n, m0, a4, w) =
                    Arr.DPair{evk, Arr.DPair{ei2, Arr.DPair{hv2b,
                      Arr.DPair{hzi2, hib2}}}}
                  PS.cpt_pos(jp, U32.inc(i), m, src, dst, 1n+n, d, m0, hdm, hlt,
                    hd30, hzd, hzs, hdpow, hspow, hdisj, hnk2, h1n_pow, a4, w,
                    U32.is_ge(U32.inc(U32.inc(i)), m), {==}, inv2)))

# The loop from a state `K` steps before the end. `K` is a parameter so the
# checker can split it: the fuel of `cpt` is `U32.to_nat(m)`, which is opaque,
# so the top-level lemma carries it and this one matches it.
def PS.cpt_go_all(+K: Nat, +i: U32, +m: U32, +src: U32, +dst: U32, +n: Nat,
    +d: Nat, +m0: EV.EV.Tr, +hdm: EV.EV.TDepth(d, m0),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzd: {Arr.Arr.u32_zero_from(d, dst) == True{} : Bool},
    +hzs: {Arr.Arr.u32_zero_from(d, src) == True{} : Bool},
    +hdpow: {Nat.is_lt(Nat.add(U32.to_nat(dst), U32.to_nat(m)), FT.FT.pow2(d))
             == True{} : Bool},
    +hspow: {Nat.is_lt(Nat.add(U32.to_nat(src), U32.to_nat(m)), FT.FT.pow2(d))
             == True{} : Bool},
    +hdisj: {Bool.or(
        Nat.is_le(Nat.add(U32.to_nat(dst), U32.to_nat(m)), U32.to_nat(src)),
        Nat.is_le(Nat.add(U32.to_nat(src), U32.to_nat(m)), U32.to_nat(dst)))
      == True{} : Bool},
    +hnk: {Nat.add(n, K) == U32.to_nat(m) : Nat},
    +hnpow: {Nat.is_lt(n, FT.FT.pow2(d)) == True{} : Bool},
    a2: Array<U32>, +v: U32, b: Bool,
    +eb: {b == U32.is_ge(U32.inc(i), m) : Bool},
    inv: PS.cpt_inv(i, src, dst, n, m0, a2, v)) ->
  Sigma<&1, &1, Array<U32>, r =>
    {EV.EV.view(r) == PS.cpy(m0, m0, src, dst, U32.to_nat(m)) : EV.EV.Tr}>:
  match K:
    case 0n:
      Arr.DPair{+evn, +r1} = inv
      Arr.DPair{+ei, +r2} = r1
      +enm : {n == U32.to_nat(m) : Nat} =
        Equal.trans(Nat, n, Nat.add(n, 0n), U32.to_nat(m),
          Equal.sym(Nat, Nat.add(n, 0n), n, NatProof.NatPrf.add_zero(n)), hnk)
      +ecp : {PS.cpy(m0, m0, src, dst, n)
              == PS.cpy(m0, m0, src, dst, U32.to_nat(m)) : EV.EV.Tr} =
        Equal.cong(Nat, EV.EV.Tr, z => PS.cpy(m0, m0, src, dst, z), n,
          U32.to_nat(m), enm)
      (a2, Equal.trans(EV.EV.Tr, EV.EV.view(a2), PS.cpy(m0, m0, src, dst, n),
        PS.cpy(m0, m0, src, dst, U32.to_nat(m)), evn, ecp))
    case 1n+j:
      PS.cpt_pos(j, i, m, src, dst, n, d, m0, hdm, hlt, hd30, hzd, hzs, hdpow,
        hspow, hdisj, hnk, hnpow, a2, v, b, eb, inv)

# `cpt` itself: the first cell is read before the loop, then the loop copies the
# rest. The result's view is the whole range.
def PS.cpt_ok(a: Array<U32>, +src: U32, +dst: U32, +m: U32, +d: Nat,
    +m0: EV.EV.Tr, +hdm: EV.EV.TDepth(d, m0),
    +hev: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzd: {Arr.Arr.u32_zero_from(d, dst) == True{} : Bool},
    +hzs: {Arr.Arr.u32_zero_from(d, src) == True{} : Bool},
    +hdpow: {Nat.is_lt(Nat.add(U32.to_nat(dst), U32.to_nat(m)), FT.FT.pow2(d))
             == True{} : Bool},
    +hspow: {Nat.is_lt(Nat.add(U32.to_nat(src), U32.to_nat(m)), FT.FT.pow2(d))
             == True{} : Bool},
    +hdisj: {Nat.is_le(Nat.add(U32.to_nat(dst), U32.to_nat(m)), U32.to_nat(src))
             == True{} : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    {EV.EV.view(r) == PS.cpy(m0, m0, src, dst, U32.to_nat(m)) : EV.EV.Tr}>:
  TW.TW.read_use(
    q => Sigma<&1, &1, Array<U32>, r =>
      {EV.EV.view(r) == PS.cpy(m0, m0, src, dst, U32.to_nat(m)) : EV.EV.Tr}>,
    a, src, m0, hev,
    a2 => w => e0 => evw => ew =>
      +ev0 : {EV.EV.view(a2) == PS.cpy(m0, m0, src, dst, 0n) : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr, EV.EV.view(a2), m0, PS.cpy(m0, m0, src, dst, 0n),
          evw, {==})
      +ev1 : {w == EV.EV.vget(m0, U32.add(src, U32.from_nat(0n))) : U32} =
        Equal.trans(U32, w, EV.EV.vget(m0, src),
          EV.EV.vget(m0, U32.add(src, U32.from_nat(0n))), ew,
          Equal.cong(U32, U32, z => EV.EV.vget(m0, z), src,
            U32.add(src, U32.from_nat(0n)),
            Equal.sym(U32, U32.add(src, U32.from_nat(0n)), src,
              PS.add_zero_r(src))))
      +inv0 : PS.cpt_inv(0, src, dst, 0n, m0, a2, w) =
        Arr.DPair{ev0, Arr.DPair{{==}, Arr.DPair{ev1, Arr.DPair{{==}, {==}}}}}
      +hnk0 : {Nat.add(0n, U32.to_nat(m)) == U32.to_nat(m) : Nat} = {==}
      +hnpow0 : {Nat.is_lt(0n, FT.FT.pow2(d)) == True{} : Bool} =
        PS.nlt_zero_of_pos(FT.FT.pow2(d), FT.FT.pow2_pos(d))
      PS.cpt_go_all(U32.to_nat(m), 0, m, src, dst, 0n, d, m0, hdm, hlt, hd30,
        hzd, hzs, hdpow, hspow,
        PS.bool_or_l(Nat.is_le(Nat.add(U32.to_nat(dst), U32.to_nat(m)),
            U32.to_nat(src)),
          Nat.is_le(Nat.add(U32.to_nat(src), U32.to_nat(m)), U32.to_nat(dst)),
          hdisj),
        hnk0, hnpow0, a2, w,
        U32.is_ge(U32.inc(0), m), {==}, inv0))

# The same copy when the destination lies above the source, the direction the
# engine uses when it moves the phase-1 tuples into the phase-2 region: every
# write lands above every pending read, so the copy still walks one cell at a
# time.
def PS.cpt_ok_up(a: Array<U32>, +src: U32, +dst: U32, +m: U32, +d: Nat,
    +m0: EV.EV.Tr, +hdm: EV.EV.TDepth(d, m0),
    +hev: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzd: {Arr.Arr.u32_zero_from(d, dst) == True{} : Bool},
    +hzs: {Arr.Arr.u32_zero_from(d, src) == True{} : Bool},
    +hdpow: {Nat.is_lt(Nat.add(U32.to_nat(dst), U32.to_nat(m)), FT.FT.pow2(d))
             == True{} : Bool},
    +hspow: {Nat.is_lt(Nat.add(U32.to_nat(src), U32.to_nat(m)), FT.FT.pow2(d))
             == True{} : Bool},
    +hdisj: {Nat.is_le(Nat.add(U32.to_nat(src), U32.to_nat(m)), U32.to_nat(dst))
             == True{} : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    {EV.EV.view(r) == PS.cpy(m0, m0, src, dst, U32.to_nat(m)) : EV.EV.Tr}>:
  TW.TW.read_use(
    q => Sigma<&1, &1, Array<U32>, r =>
      {EV.EV.view(r) == PS.cpy(m0, m0, src, dst, U32.to_nat(m)) : EV.EV.Tr}>,
    a, src, m0, hev,
    a2 => w => e0 => evw => ew =>
      +ev0 : {EV.EV.view(a2) == PS.cpy(m0, m0, src, dst, 0n) : EV.EV.Tr} =
        Equal.trans(EV.EV.Tr, EV.EV.view(a2), m0, PS.cpy(m0, m0, src, dst, 0n),
          evw, {==})
      +ev1 : {w == EV.EV.vget(m0, U32.add(src, U32.from_nat(0n))) : U32} =
        Equal.trans(U32, w, EV.EV.vget(m0, src),
          EV.EV.vget(m0, U32.add(src, U32.from_nat(0n))), ew,
          Equal.cong(U32, U32, z => EV.EV.vget(m0, z), src,
            U32.add(src, U32.from_nat(0n)),
            Equal.sym(U32, U32.add(src, U32.from_nat(0n)), src,
              PS.add_zero_r(src))))
      +inv0 : PS.cpt_inv(0, src, dst, 0n, m0, a2, w) =
        Arr.DPair{ev0, Arr.DPair{{==}, Arr.DPair{ev1, Arr.DPair{{==}, {==}}}}}
      +hnk0 : {Nat.add(0n, U32.to_nat(m)) == U32.to_nat(m) : Nat} = {==}
      +hnpow0 : {Nat.is_lt(0n, FT.FT.pow2(d)) == True{} : Bool} =
        PS.nlt_zero_of_pos(FT.FT.pow2(d), FT.FT.pow2_pos(d))
      PS.cpt_go_all(U32.to_nat(m), 0, m, src, dst, 0n, d, m0, hdm, hlt, hd30,
        hzd, hzs, hdpow, hspow,
        FT.FT.bool_or_r(Nat.is_le(Nat.add(U32.to_nat(dst), U32.to_nat(m)),
            U32.to_nat(src)),
          Nat.is_le(Nat.add(U32.to_nat(src), U32.to_nat(m)), U32.to_nat(dst)),
          hdisj),
        hnk0, hnpow0, a2, w,
        U32.is_ge(U32.inc(0), m), {==}, inv0))

# ---------------------------------------------------------------------------
# Writing one tuple back into the buffer
# ---------------------------------------------------------------------------
#
# A shift and the final write put the three keys of a tuple into the three
# cells of a slot, in the code's order: `lb` first, then `exp`, then `g`. The
# facts below read them back.

# Write the three cells of a tuple at `i`.
def PS.vset3(+m: EV.EV.Tr, +i: U32, +y: PS.Tri) -> EV.EV.Tr:
  EV.EV.vset(EV.EV.vset(EV.EV.vset(m, i, PS.lb(y)), U32.inc(i), PS.xp(y)),
    U32.inc(U32.inc(i)), PS.gi(y))

# The first two of the three writes.
def PS.vset2(+m: EV.EV.Tr, +i: U32, +y: PS.Tri) -> EV.EV.Tr:
  EV.EV.vset(EV.EV.vset(m, i, PS.lb(y)), U32.inc(i), PS.xp(y))

def PS.vset2_depth(+d: Nat, +m: EV.EV.Tr, +i: U32, +y: PS.Tri,
    +hd: EV.EV.TDepth(d, m)) -> EV.EV.TDepth(d, PS.vset2(m, i, y)):
  EV.EV.tdepth_vset(d, EV.EV.vset(m, i, PS.lb(y)), U32.inc(i), PS.xp(y),
    EV.EV.tdepth_vset(d, m, i, PS.lb(y), hd))

def PS.vset3_depth(+d: Nat, +m: EV.EV.Tr, +i: U32, +y: PS.Tri,
    +hd: EV.EV.TDepth(d, m)) -> EV.EV.TDepth(d, PS.vset3(m, i, y)):
  EV.EV.tdepth_vset(d, PS.vset2(m, i, y), U32.inc(U32.inc(i)), PS.gi(y),
    PS.vset2_depth(d, m, i, y, hd))

# A counter below `2^31` is below its own successor.
def PS.ne_lt_inc(+x: U32,
    +hz: {Arr.Arr.u32_zero_from(31n, x) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.inc(x))) == True{} : Bool}:
  +e : {U32.to_nat(U32.inc(x)) == Nat.add(1n, U32.to_nat(x)) : Nat} =
    FT.FT.u32_inc_to_nat(31n, x, {==}, hz)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.inc(x))),
    Nat.is_lt(U32.to_nat(x), Nat.add(1n, U32.to_nat(x))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z),
      U32.to_nat(U32.inc(x)), Nat.add(1n, U32.to_nat(x)), e),
    NatProof.Nat.is_lt_succ_self(U32.to_nat(x)))

# The next cell of a counter is a different cell.
def PS.ne_inc(+x: U32,
    +hz: {Arr.Arr.u32_zero_from(31n, x) == True{} : Bool}) ->
  {U32.is_eq(x, U32.inc(x)) == False{} : Bool}:
  PS.u32_ne_of_lt(x, U32.inc(x), PS.ne_lt_inc(x, hz))

# The cell after the next one is above the counter.
def PS.lt_inc2(+x: U32,
    +hz: {Arr.Arr.u32_zero_from(31n, x) == True{} : Bool},
    +hz1: {Arr.Arr.u32_zero_from(31n, U32.inc(x)) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.inc(U32.inc(x)))) == True{}
   : Bool}:
  +e1 : {U32.to_nat(U32.inc(U32.inc(x))) == Nat.add(1n, U32.to_nat(U32.inc(x)))
         : Nat} =
    FT.FT.u32_inc_to_nat(31n, U32.inc(x), {==}, hz1)
  Equal.trans(Bool,
    Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.inc(U32.inc(x)))),
    Nat.is_lt(U32.to_nat(x), Nat.add(1n, U32.to_nat(U32.inc(x)))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z),
      U32.to_nat(U32.inc(U32.inc(x))), Nat.add(1n, U32.to_nat(U32.inc(x))), e1),
    NatProof.Nat.is_lt_le_trans(U32.to_nat(x), U32.to_nat(U32.inc(x)),
      Nat.add(1n, U32.to_nat(U32.inc(x))), PS.ne_lt_inc(x, hz),
      NatProof.Nat.is_le_add_self_l(1n, U32.to_nat(U32.inc(x)))))

# The last of the three writes holds the tuple's guess index.
def PS.vset3_gi(+d: Nat, +m: EV.EV.Tr, +i: U32, +y: PS.Tri,
    +hd: EV.EV.TDepth(d, m)) ->
  {EV.EV.vget(PS.vset3(m, i, y), U32.inc(U32.inc(i))) == PS.gi(y) : U32}:
  EV.EV.vget_vset_same(d, PS.vset2(m, i, y), U32.inc(U32.inc(i)), PS.gi(y),
    PS.vset2_depth(d, m, i, y, hd))

# The second write holds the tuple's expected value.
def PS.vset3_xp(+d: Nat, +m: EV.EV.Tr, +i: U32, +y: PS.Tri,
    +hd: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hzi1: {Arr.Arr.u32_zero_from(31n, U32.inc(i)) == True{} : Bool},
    +hzd1: {Arr.Arr.u32_zero_from(d, U32.inc(i)) == True{} : Bool},
    +hzd2: {Arr.Arr.u32_zero_from(d, U32.inc(U32.inc(i))) == True{} : Bool}) ->
  {EV.EV.vget(PS.vset3(m, i, y), U32.inc(i)) == PS.xp(y) : U32}:
  Equal.trans(U32, EV.EV.vget(PS.vset3(m, i, y), U32.inc(i)),
    EV.EV.vget(PS.vset2(m, i, y), U32.inc(i)), PS.xp(y),
    EV.EV.vget_vset_diff(d, PS.vset2(m, i, y), U32.inc(U32.inc(i)), U32.inc(i),
      PS.gi(y), PS.vset2_depth(d, m, i, y, hd), hlt, hzd2, hzd1,
      PS.u32_ne_of_gt(U32.inc(U32.inc(i)), U32.inc(i),
        PS.ne_lt_inc(U32.inc(i), hzi1))),
    EV.EV.vget_vset_same(d, EV.EV.vset(m, i, PS.lb(y)), U32.inc(i), PS.xp(y),
      EV.EV.tdepth_vset(d, m, i, PS.lb(y), hd)))

# The first write holds the tuple's lower bound.
def PS.vset3_lb(+d: Nat, +m: EV.EV.Tr, +i: U32, +y: PS.Tri,
    +hd: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hzi: {Arr.Arr.u32_zero_from(31n, i) == True{} : Bool},
    +hzi1: {Arr.Arr.u32_zero_from(31n, U32.inc(i)) == True{} : Bool},
    +hzd0: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +hzd1: {Arr.Arr.u32_zero_from(d, U32.inc(i)) == True{} : Bool},
    +hzd2: {Arr.Arr.u32_zero_from(d, U32.inc(U32.inc(i))) == True{} : Bool}) ->
  {EV.EV.vget(PS.vset3(m, i, y), i) == PS.lb(y) : U32}:
  Equal.trans(U32, EV.EV.vget(PS.vset3(m, i, y), i),
    EV.EV.vget(PS.vset2(m, i, y), i), PS.lb(y),
    EV.EV.vget_vset_diff(d, PS.vset2(m, i, y), U32.inc(U32.inc(i)), i, PS.gi(y),
      PS.vset2_depth(d, m, i, y, hd), hlt, hzd2, hzd0,
        PS.u32_ne_of_gt(U32.inc(U32.inc(i)), i, PS.lt_inc2(i, hzi, hzi1))),
    Equal.trans(U32, EV.EV.vget(PS.vset2(m, i, y), i),
      EV.EV.vget(EV.EV.vset(m, i, PS.lb(y)), i), PS.lb(y),
      EV.EV.vget_vset_diff(d, EV.EV.vset(m, i, PS.lb(y)), U32.inc(i), i,
        PS.xp(y), EV.EV.tdepth_vset(d, m, i, PS.lb(y), hd), hlt, hzd1, hzd0,
        PS.u32_ne_of_gt(U32.inc(i), i, PS.ne_lt_inc(i, hzi))),
      EV.EV.vget_vset_same(d, m, i, PS.lb(y), hd)))

# ---------------------------------------------------------------------------
# The tuple list of a buffer: replacing one slot
# ---------------------------------------------------------------------------
#
# The loops write the three cells of one slot, so the tuple list changes at that
# slot only. The two facts below are the list side of that write.

# Replacing a position below the length of an append.
def PS.upd_snoc_lt(xs: +List<PS.Tri>, x: PS.Tri, k: Nat, +y: PS.Tri,
    +hk: {Nat.is_lt(k, PS.len(xs)) == True{} : Bool}) ->
  {PS.upd(k, y, PS.snoc(xs, x)) == PS.snoc(PS.upd(k, y, xs), x)
   : +List<PS.Tri>}:
  match xs k:
    case Nil{} _:
      Empty.absurd({PS.upd(k, y, PS.snoc(Nil{}, x))
                    == PS.snoc(PS.upd(k, y, Nil{}), x) : +List<PS.Tri>},
        PS.lt_zero(k, hk))
    case Con{+h, +t} 0n:
      {==}
    case Con{+h, +t} 1n++kp:
      Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => h <> z,
        PS.upd(kp, y, PS.snoc(t, x)), PS.snoc(PS.upd(kp, y, t), x),
        PS.upd_snoc_lt(t, x, kp, y, PS.lt_succ(kp, PS.len(t), hk)))

# Replacing the last position of an append.
def PS.upd_snoc_end(xs: +List<PS.Tri>, x: PS.Tri, +y: PS.Tri) ->
  {PS.upd(PS.len(xs), y, PS.snoc(xs, x)) == PS.snoc(xs, y) : +List<PS.Tri>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => h <> z,
        PS.upd(PS.len(t), y, PS.snoc(t, x)), PS.snoc(t, y),
        PS.upd_snoc_end(t, x, y))

# The tuple list of a buffer holds as many tuples as the slot count.
def PS.upd_len(k: Nat, +y: PS.Tri, xs: +List<PS.Tri>,
    +hk: {Nat.is_lt(k, PS.len(xs)) == True{} : Bool}) ->
  {PS.len(PS.upd(k, y, xs)) == PS.len(xs) : Nat}:
  match k xs:
    case 0n Nil{}:
      Empty.absurd({PS.len(PS.upd(0n, y, Nil{})) == PS.len(Nil{}) : Nat},
        PS.lt_zero(0n, hk))
    case 0n Con{+h, +t}:
      {==}
    case 1n++kp Nil{}:
      Empty.absurd({PS.len(PS.upd(1n+kp, y, Nil{})) == PS.len(Nil{}) : Nat},
        PS.lt_zero(1n+kp, hk))
    case 1n++kp Con{+h, +t}:
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), PS.len(PS.upd(kp, y, t)),
        PS.len(t), PS.upd_len(kp, y, t, PS.lt_succ(kp, PS.len(t), hk)))

# Adding one is the increment.
def PS.add_one(+x: U32) -> {U32.add(x, 1) == U32.inc(x) : U32}:
  Equal.trans(U32, U32.add(x, 1), U32.inc(U32.add(x, 0)), U32.inc(x),
    PS.add_inc_r(x, 0),
    Equal.cong(U32, U32, z => U32.inc(z), U32.add(x, 0), x, PS.add_zero_r(x)))

# Adding two is the double increment.
def PS.add_two(+x: U32) -> {U32.add(x, 2) == U32.inc(U32.inc(x)) : U32}:
  Equal.trans(U32, U32.add(x, 2), U32.inc(U32.add(x, 1)), U32.inc(U32.inc(x)),
    PS.add_inc_r(x, 1),
    Equal.cong(U32, U32, z => U32.inc(z), U32.add(x, 1), U32.inc(x),
      PS.add_one(x)))

# The three cells of a slot are the tuple's three keys.
def PS.tri_at_concat(+a: U32, +b: U32, +c: U32, +p: U32, +e: U32, +g: U32,
    +ha: {a == p : U32}, +hb: {b == e : U32}, +hg: {c == g : U32}) ->
  {T{a, b, c} == T{p, e, g} : PS.Tri}:
  Equal.trans(PS.Tri, T{a, b, c}, T{p, b, c}, T{p, e, g},
    Equal.cong(U32, PS.Tri, z => T{z, b, c}, a, p, ha),
    Equal.trans(PS.Tri, T{p, b, c}, T{p, e, c}, T{p, e, g},
      Equal.cong(U32, PS.Tri, z => T{p, z, c}, b, e, hb),
      Equal.cong(U32, PS.Tri, z => T{p, e, z}, c, g, hg)))

# A tuple is its three keys.
def PS.tri_eta(+x: PS.Tri) -> {T{PS.lb(x), PS.xp(x), PS.gi(x)} == x : PS.Tri}:
  match x:
    case T{p, e, g}:
      {==}

# A tuple read back from the slot it was written to is the tuple. The slot's
# first cell is the write index, so the other two cells are its successors.
def PS.tri_at_vset3_same(+d: Nat, +m: EV.EV.Tr, +i: U32, +base: U32, +j: U32,
    +y: PS.Tri, +hd: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hzi: {Arr.Arr.u32_zero_from(31n, i) == True{} : Bool},
    +hzi1: {Arr.Arr.u32_zero_from(31n, U32.inc(i)) == True{} : Bool},
    +hzd0: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +hzd1: {Arr.Arr.u32_zero_from(d, U32.inc(i)) == True{} : Bool},
    +hzd2: {Arr.Arr.u32_zero_from(d, U32.inc(U32.inc(i))) == True{} : Bool},
    +hi: {U32.add(base, U32.mul(j, 3)) == i : U32}) ->
  {PS.tri_at(PS.vset3(m, i, y), base, j) == y : PS.Tri}:
  +e1 : {U32.add(U32.add(base, U32.mul(j, 3)), 1) == U32.inc(i) : U32} =
    Equal.trans(U32, U32.add(U32.add(base, U32.mul(j, 3)), 1),
      U32.inc(U32.add(base, U32.mul(j, 3))), U32.inc(i),
      PS.add_one(U32.add(base, U32.mul(j, 3))),
      Equal.cong(U32, U32, z => U32.inc(z), U32.add(base, U32.mul(j, 3)), i, hi))
  +e2 : {U32.add(U32.add(base, U32.mul(j, 3)), 2) == U32.inc(U32.inc(i))
         : U32} =
    Equal.trans(U32, U32.add(U32.add(base, U32.mul(j, 3)), 2),
      U32.inc(U32.inc(U32.add(base, U32.mul(j, 3)))), U32.inc(U32.inc(i)),
      PS.add_two(U32.add(base, U32.mul(j, 3))),
      Equal.cong(U32, U32, z => U32.inc(U32.inc(z)),
        U32.add(base, U32.mul(j, 3)), i, hi))
  +ea : {EV.EV.vget(PS.vset3(m, i, y), U32.add(base, U32.mul(j, 3)))
         == PS.lb(y) : U32} =
    Equal.trans(U32, EV.EV.vget(PS.vset3(m, i, y), U32.add(base, U32.mul(j, 3))),
      EV.EV.vget(PS.vset3(m, i, y), i), PS.lb(y),
      Equal.cong(U32, U32, z => EV.EV.vget(PS.vset3(m, i, y), z),
        U32.add(base, U32.mul(j, 3)), i, hi),
      PS.vset3_lb(d, m, i, y, hd, hlt, hzi, hzi1, hzd0, hzd1, hzd2))
  +eb : {EV.EV.vget(PS.vset3(m, i, y),
            U32.add(U32.add(base, U32.mul(j, 3)), 1)) == PS.xp(y) : U32} =
    Equal.trans(U32,
      EV.EV.vget(PS.vset3(m, i, y), U32.add(U32.add(base, U32.mul(j, 3)), 1)),
      EV.EV.vget(PS.vset3(m, i, y), U32.inc(i)), PS.xp(y),
      Equal.cong(U32, U32, z => EV.EV.vget(PS.vset3(m, i, y), z),
        U32.add(U32.add(base, U32.mul(j, 3)), 1), U32.inc(i), e1),
      PS.vset3_xp(d, m, i, y, hd, hlt, hzi1, hzd1, hzd2))
  +eg : {EV.EV.vget(PS.vset3(m, i, y),
            U32.add(U32.add(base, U32.mul(j, 3)), 2)) == PS.gi(y) : U32} =
    Equal.trans(U32,
      EV.EV.vget(PS.vset3(m, i, y), U32.add(U32.add(base, U32.mul(j, 3)), 2)),
      EV.EV.vget(PS.vset3(m, i, y), U32.inc(U32.inc(i))), PS.gi(y),
      Equal.cong(U32, U32, z => EV.EV.vget(PS.vset3(m, i, y), z),
        U32.add(U32.add(base, U32.mul(j, 3)), 2), U32.inc(U32.inc(i)), e2),
      PS.vset3_gi(d, m, i, y, hd))
  Equal.trans(PS.Tri, PS.tri_at(PS.vset3(m, i, y), base, j),
    T{PS.lb(y), PS.xp(y), PS.gi(y)}, y,
    PS.tri_at_concat(
      EV.EV.vget(PS.vset3(m, i, y), U32.add(base, U32.mul(j, 3))),
      EV.EV.vget(PS.vset3(m, i, y), U32.add(U32.add(base, U32.mul(j, 3)), 1)),
      EV.EV.vget(PS.vset3(m, i, y), U32.add(U32.add(base, U32.mul(j, 3)), 2)),
      PS.lb(y), PS.xp(y), PS.gi(y), ea, eb, eg), PS.tri_eta(y))

# ---------------------------------------------------------------------------
# Slot indexes and the tuple list
# ---------------------------------------------------------------------------
#
# The loops address a slot as `base + 3j`. The list facts below compare slots
# on the Nat side, where the three cells of one slot and the three cells of
# another either are the same slot or are two apart, and they read a written
# slot back. `PS.off u A` is the value of the `u`-th cell of a slot whose first
# cell has value `A`.

def PS.off(u: Nat, +A: Nat) -> Nat:
  match u:
    case 0n:
      A
    case 1n+up:
      Nat.add(1n, PS.off(up, A))

# A cell of a slot is at most its first cell plus the offset.
def PS.off_le(+A: Nat, u: Nat) ->
  {Nat.is_le(PS.off(u, A), Nat.add(A, u)) == True{} : Bool}:
  match u:
    case 0n:
      Equal.trans(Bool, Nat.is_le(PS.off(0n, A), Nat.add(A, 0n)),
        Nat.is_le(A, A), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(A, z), Nat.add(A, 0n), A,
          NatProof.NatPrf.add_zero(A)),
        NatProof.Nat.is_le_refl(A))
    case 1n++up:
      Equal.trans(Bool,
        Nat.is_le(PS.off(1n+up, A), Nat.add(A, 1n+up)),
        Nat.is_le(Nat.add(1n, PS.off(up, A)), Nat.add(1n, Nat.add(A, up))),
        True{},
        Equal.cong(Nat, Bool,
          z => Nat.is_le(Nat.add(1n, PS.off(up, A)), z),
          Nat.add(A, 1n+up), Nat.add(1n, Nat.add(A, up)),
          NatProof.NatPrf.add_succ(A, up)),
        NatProof.Nat.is_le_add_l(PS.off(up, A), Nat.add(A, up), 1n,
          PS.off_le(A, up)))

# A slot's cells from its first cell on are at or above it.
def PS.off_ge(+A: Nat, u: Nat) ->
  {Nat.is_le(A, PS.off(u, A)) == True{} : Bool}:
  match u:
    case 0n:
      NatProof.Nat.is_le_refl(A)
    case 1n++up:
      +h1 : {Nat.is_le(PS.off(up, A), Nat.add(PS.off(up, A), 1n))
             == True{} : Bool} =
        CB.CB.is_le_add_self_r(PS.off(up, A), 1n)
      Equal.trans(Bool, Nat.is_le(A, Nat.add(1n, PS.off(up, A))),
        Nat.is_le(A, Nat.add(PS.off(up, A), 1n)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(A, z), Nat.add(1n, PS.off(up, A)),
          Nat.add(PS.off(up, A), 1n),
          NatProof.NatPrf.add_comm(1n, PS.off(up, A))),
        NatProof.Nat.is_le_trans(A, PS.off(up, A),
          Nat.add(PS.off(up, A), 1n), PS.off_ge(A, up), h1))

# The offset of one of the three cells of a slot is at most two.
def PS.off_le2(+A: Nat, +u: Nat,
    +hu: {Nat.is_le(u, 2n) == True{} : Bool}) ->
  {Nat.is_le(PS.off(u, A), Nat.add(A, 2n)) == True{} : Bool}:
  NatProof.Nat.is_le_trans(PS.off(u, A), Nat.add(A, u), Nat.add(A, 2n),
    PS.off_le(A, u), NatProof.Nat.is_le_add_l(u, 2n, A, hu))

# `p` is below 32 when `p + 2 <= 31`.
def PS.p_lt32(+p: Nat, +h: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool}) ->
  {Nat.is_lt(p, 32n) == True{} : Bool}:
  PS.lt_of_le(p, Nat.add(p, 2n), 32n, CB.CB.is_le_add_self_r(p, 2n),
    NatProof.Nat.is_le_lt_trans(Nat.add(p, 2n), 31n, 32n, h, {==}))

# The literal three needs two bits.
def PS.zf3() -> {Arr.Arr.u32_zero_from(2n, 3) == True{} : Bool}:
  {==}

# A value that fits in `d` bits with `d <= 30` is below `2^30`.
def PS.lt30_zf(+d: Nat, +z: U32,
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hz: {Arr.Arr.u32_zero_from(d, z) == True{} : Bool}) ->
  {U32.is_lt(z, 1073741824) == True{} : Bool}:
  PS.u32_lt30_of_nat(d, z, hd30, hd, FT.FT.u32_to_nat_zero_from(d, z, hz))

# Two slots two apart leave the three cells of the lower one below the start of
# the higher one: from `k < j` the value `3k + 2` is below `3j`.
def PS.mul3_gap(+k: Nat, +j: Nat,
    +h: {Nat.is_lt(k, j) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.mul(k, 3n), 2n), Nat.mul(j, 3n)) == True{} : Bool}:
  +hle : {Nat.is_le(1n+k, j) == True{} : Bool} = TW.TW.succ_le_of_lt(k, j, h)
  +hml : {Nat.is_le(Nat.mul(1n+k, 3n), Nat.mul(j, 3n)) == True{} : Bool} =
    CB.CB.is_le_mul_l(1n+k, j, 3n, hle)
  +e3 : {Nat.mul(1n+k, 3n) == Nat.add(3n, Nat.mul(k, 3n)) : Nat} =
    CB.CB.mul_add_l(1n, k, 3n)
  +e3b : {Nat.mul(1n+k, 3n) == Nat.add(Nat.mul(k, 3n), 3n) : Nat} =
    Equal.trans(Nat, Nat.mul(1n+k, 3n), Nat.add(3n, Nat.mul(k, 3n)),
      Nat.add(Nat.mul(k, 3n), 3n), e3,
      NatProof.NatPrf.add_comm(3n, Nat.mul(k, 3n)))
  +hml2 : {Nat.is_le(Nat.add(Nat.mul(k, 3n), 3n), Nat.mul(j, 3n))
           == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.add(Nat.mul(k, 3n), 3n), Nat.mul(j, 3n)),
      Nat.is_le(Nat.mul(1n+k, 3n), Nat.mul(j, 3n)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.mul(j, 3n)),
        Nat.add(Nat.mul(k, 3n), 3n), Nat.mul(1n+k, 3n),
        Equal.sym(Nat, Nat.mul(1n+k, 3n), Nat.add(Nat.mul(k, 3n), 3n), e3b)),
      hml)
  +hlt23 : {Nat.is_lt(Nat.add(Nat.mul(k, 3n), 2n),
      Nat.add(Nat.mul(k, 3n), 3n)) == True{} : Bool} =
    FT.FT.nat_lt_add_l(2n, 3n, Nat.mul(k, 3n), {==})
  NatProof.Nat.is_lt_le_trans(Nat.add(Nat.mul(k, 3n), 2n),
    Nat.add(Nat.mul(k, 3n), 3n), Nat.mul(j, 3n), hlt23, hml2)

# The literal one and two are below `2^30`.
def PS.lt30_1() -> {U32.is_lt(1, 1073741824) == True{} : Bool}:
  {==}

def PS.lt30_2() -> {U32.is_lt(2, 1073741824) == True{} : Bool}:
  {==}

# The value of a slot's first cell, `base + 3j`, on the Nat side. The product
# `3j` is the 32-bit multiplication of the code; it stays below `2^30` by the
# bound the caller carries.
def PS.slot_val(+d: Nat, +base: U32, +j: U32, +p: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hj: {Nat.is_lt(U32.to_nat(j), FT.FT.pow2(p)) == True{} : Bool},
    +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hm: {Nat.is_lt(Nat.mul(U32.to_nat(j), 3n), FT.FT.pow2(d)) == True{}
         : Bool}) ->
  {U32.to_nat(U32.add(base, U32.mul(j, 3)))
   == Nat.add(U32.to_nat(base), Nat.mul(U32.to_nat(j), 3n)) : Nat}:
  +hzj : {Arr.Arr.u32_zero_from(p, j) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(p, j, hj)
  +em : {U32.to_nat(U32.mul(j, 3))
         == Nat.mul(U32.to_nat(j), 3n) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.mul(j, 3)),
      Nat.mul(U32.to_nat(j), U32.to_nat(3)),
      Nat.mul(U32.to_nat(j), 3n),
      FM.FM.u32_mul_nat(j, 3, p, 2n, hzj, PS.zf3(), hp),
      Equal.cong(Nat, Nat, z => Nat.mul(U32.to_nat(j), z),
        U32.to_nat(3), 3n, {==}))
  +hm2 : {Nat.is_lt(U32.to_nat(U32.mul(j, 3)), FT.FT.pow2(d))
          == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.mul(j, 3)), FT.FT.pow2(d)),
      Nat.is_lt(Nat.mul(U32.to_nat(j), 3n), FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
        U32.to_nat(U32.mul(j, 3)), Nat.mul(U32.to_nat(j), 3n), em),
      hm)
  +hzm : {Arr.Arr.u32_zero_from(d, U32.mul(j, 3)) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d, U32.mul(j, 3), hm2)
  Equal.trans(Nat, U32.to_nat(U32.add(base, U32.mul(j, 3))),
    Nat.add(U32.to_nat(base), U32.to_nat(U32.mul(j, 3))),
    Nat.add(U32.to_nat(base), Nat.mul(U32.to_nat(j), 3n)),
    GL.GL.add_nat(base, U32.mul(j, 3),
      PS.lt30_zf(d, base, hd30, hd, hzb),
      PS.lt30_zf(d, U32.mul(j, 3), hd30, hd, hzm)),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(base), z),
      U32.to_nat(U32.mul(j, 3)), Nat.mul(U32.to_nat(j), 3n), em))

# The next cell of a counter.
def PS.slot_inc(+d: Nat, +x: U32, +k: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hz: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +ex: {U32.to_nat(x) == k : Nat}) ->
  {U32.to_nat(U32.inc(x)) == Nat.add(1n, k) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.inc(x)), Nat.add(1n, U32.to_nat(x)),
    Nat.add(1n, k), FT.FT.u32_inc_to_nat(d, x, hd, hz),
    Equal.cong(Nat, Nat, z => Nat.add(1n, z), U32.to_nat(x), k, ex))

# The cell one to the right of a slot cell.
def PS.slot_add1(+d: Nat, +x: U32, +k: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hz: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +ex: {U32.to_nat(x) == k : Nat}) ->
  {U32.to_nat(U32.add(x, 1)) == Nat.add(k, 1n) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.add(x, 1)),
    Nat.add(U32.to_nat(x), U32.to_nat(1)), Nat.add(k, 1n),
    GL.GL.add_nat(x, 1, PS.lt30_zf(d, x, hd30, hd, hz), PS.lt30_1()),
    Equal.trans(Nat, Nat.add(U32.to_nat(x), U32.to_nat(1)),
      Nat.add(k, U32.to_nat(1)), Nat.add(k, 1n),
      Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(1)), U32.to_nat(x), k,
        ex),
      Equal.cong(Nat, Nat, z => Nat.add(k, z), U32.to_nat(1), 1n, {==})))

# The cell two to the right of a slot cell.
def PS.slot_add2(+d: Nat, +x: U32, +k: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hz: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +ex: {U32.to_nat(x) == k : Nat}) ->
  {U32.to_nat(U32.add(x, 2)) == Nat.add(k, 2n) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.add(x, 2)),
    Nat.add(U32.to_nat(x), U32.to_nat(2)), Nat.add(k, 2n),
    GL.GL.add_nat(x, 2, PS.lt30_zf(d, x, hd30, hd, hz), PS.lt30_2()),
    Equal.trans(Nat, Nat.add(U32.to_nat(x), U32.to_nat(2)),
      Nat.add(k, U32.to_nat(2)), Nat.add(k, 2n),
      Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(2)), U32.to_nat(x), k,
        ex),
      Equal.cong(Nat, Nat, z => Nat.add(k, z), U32.to_nat(2), 2n, {==})))

# Writing the three cells of a slot leaves a cell outside them as it was. The
# caller supplies the bit bounds of the four indexes and the three inequalities.
def PS.vset3_frame(+d: Nat, +m: EV.EV.Tr, +i: U32, +y: PS.Tri, +x: U32,
    +hd: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hzd0: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +hzd1: {Arr.Arr.u32_zero_from(d, U32.inc(i)) == True{} : Bool},
    +hzd2: {Arr.Arr.u32_zero_from(d, U32.inc(U32.inc(i))) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +n0: {U32.is_eq(i, x) == False{} : Bool},
    +n1: {U32.is_eq(U32.inc(i), x) == False{} : Bool},
    +n2: {U32.is_eq(U32.inc(U32.inc(i)), x) == False{} : Bool}) ->
  {EV.EV.vget(PS.vset3(m, i, y), x) == EV.EV.vget(m, x) : U32}:
  Equal.trans(U32, EV.EV.vget(PS.vset3(m, i, y), x),
    EV.EV.vget(PS.vset2(m, i, y), x), EV.EV.vget(m, x),
    EV.EV.vget_vset_diff(d, PS.vset2(m, i, y), U32.inc(U32.inc(i)), x,
      PS.gi(y), PS.vset2_depth(d, m, i, y, hd), hlt, hzd2, hzx, n2),
    Equal.trans(U32, EV.EV.vget(PS.vset2(m, i, y), x),
      EV.EV.vget(EV.EV.vset(m, i, PS.lb(y)), x), EV.EV.vget(m, x),
      EV.EV.vget_vset_diff(d, EV.EV.vset(m, i, PS.lb(y)), U32.inc(i), x,
        PS.xp(y), EV.EV.tdepth_vset(d, m, i, PS.lb(y), hd), hlt, hzd1, hzx, n1),
      EV.EV.vget_vset_diff(d, m, i, x, PS.lb(y), hd, hlt, hzd0, hzx, n0)))

# A read cell below the write start is a different cell from the three written
# cells.
def PS.ne_lo(+r: U32, +w: U32, +A: Nat, +B: Nat, +v: Nat, +u: Nat,
    +er: {U32.to_nat(r) == PS.off(v, A) : Nat},
    +ew: {U32.to_nat(w) == PS.off(u, B) : Nat},
    +hv: {Nat.is_le(v, 2n) == True{} : Bool},
    +hu: {Nat.is_le(u, 2n) == True{} : Bool},
    +hsep: {Nat.is_lt(Nat.add(A, 2n), B) == True{} : Bool}) ->
  {U32.is_eq(w, r) == False{} : Bool}:
  +hlo : {Nat.is_le(PS.off(v, A), Nat.add(A, 2n)) == True{} : Bool} =
    PS.off_le2(A, v, hv)
  +hB : {Nat.is_lt(Nat.add(A, 2n), PS.off(u, B)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(A, 2n), B, PS.off(u, B), hsep,
      PS.off_ge(B, u))
  +hlt : {Nat.is_lt(PS.off(v, A), PS.off(u, B)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(PS.off(v, A), Nat.add(A, 2n), PS.off(u, B),
      hlo, hB)
  +e1 : {Nat.is_lt(U32.to_nat(r), U32.to_nat(w))
         == Nat.is_lt(PS.off(v, A), U32.to_nat(w)) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(w)), U32.to_nat(r),
      PS.off(v, A), er)
  +e2 : {Nat.is_lt(PS.off(v, A), U32.to_nat(w))
         == Nat.is_lt(PS.off(v, A), PS.off(u, B)) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_lt(PS.off(v, A), z), U32.to_nat(w),
      PS.off(u, B), ew)
  +hx : {Nat.is_lt(U32.to_nat(r), U32.to_nat(w))
         == Nat.is_lt(PS.off(v, A), PS.off(u, B)) : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(r), U32.to_nat(w)),
      Nat.is_lt(PS.off(v, A), U32.to_nat(w)),
      Nat.is_lt(PS.off(v, A), PS.off(u, B)), e1, e2)
  PS.u32_ne_of_gt(w, r,
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(r), U32.to_nat(w)),
      Nat.is_lt(PS.off(v, A), PS.off(u, B)), True{}, hx, hlt))

# A read cell above the written cells is a different cell from them.
def PS.ne_hi(+r: U32, +w: U32, +A: Nat, +B: Nat, +v: Nat, +u: Nat,
    +er: {U32.to_nat(r) == PS.off(v, A) : Nat},
    +ew: {U32.to_nat(w) == PS.off(u, B) : Nat},
    +hv: {Nat.is_le(v, 2n) == True{} : Bool},
    +hu: {Nat.is_le(u, 2n) == True{} : Bool},
    +hsep: {Nat.is_lt(Nat.add(B, 2n), A) == True{} : Bool}) ->
  {U32.is_eq(w, r) == False{} : Bool}:
  +hlo : {Nat.is_le(PS.off(u, B), Nat.add(B, 2n)) == True{} : Bool} =
    PS.off_le2(B, u, hu)
  +hA : {Nat.is_lt(Nat.add(B, 2n), PS.off(v, A)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(B, 2n), A, PS.off(v, A), hsep,
      PS.off_ge(A, v))
  +hlt : {Nat.is_lt(PS.off(u, B), PS.off(v, A)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(PS.off(u, B), Nat.add(B, 2n), PS.off(v, A),
      hlo, hA)
  +e1 : {Nat.is_lt(U32.to_nat(w), U32.to_nat(r))
         == Nat.is_lt(PS.off(u, B), U32.to_nat(r)) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(r)), U32.to_nat(w),
      PS.off(u, B), ew)
  +e2 : {Nat.is_lt(PS.off(u, B), U32.to_nat(r))
         == Nat.is_lt(PS.off(u, B), PS.off(v, A)) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_lt(PS.off(u, B), z), U32.to_nat(r),
      PS.off(v, A), er)
  +hx : {Nat.is_lt(U32.to_nat(w), U32.to_nat(r))
         == Nat.is_lt(PS.off(u, B), PS.off(v, A)) : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(w), U32.to_nat(r)),
      Nat.is_lt(PS.off(u, B), U32.to_nat(r)),
      Nat.is_lt(PS.off(u, B), PS.off(v, A)), e1, e2)
  PS.u32_ne_of_lt(w, r,
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(w), U32.to_nat(r)),
      Nat.is_lt(PS.off(u, B), PS.off(v, A)), True{}, hx, hlt))

# Rewriting a Nat bound on either side.
def PS.lt_eq_l(+a1: Nat, +a2: Nat, +b: Nat, +e: {a1 == a2 : Nat},
    +h: {Nat.is_lt(a2, b) == True{} : Bool}) ->
  {Nat.is_lt(a1, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a1, b), Nat.is_lt(a2, b), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, b), a1, a2, e), h)

def PS.lt_eq_r(+a: Nat, +b1: Nat, +b2: Nat, +e: {b1 == b2 : Nat},
    +h: {Nat.is_lt(a, b1) == True{} : Bool}) ->
  {Nat.is_lt(a, b2) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, b2), Nat.is_lt(a, b1), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(a, z), b2, b1,
      Equal.sym(Nat, b1, b2, e)), h)

# A value with a bit bound fits in `d` bits.
def PS.zf_val(+d: Nat, +z: U32, +A: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +ez: {U32.to_nat(z) == A : Nat},
    +hb: {Nat.is_lt(A, FT.FT.pow2(d)) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, z) == True{} : Bool}:
  FT.FT.u32_zero_from_of_to_nat_lt(d, z,
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(z), FT.FT.pow2(d)),
      Nat.is_lt(A, FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool, zz => Nat.is_lt(zz, FT.FT.pow2(d)), U32.to_nat(z),
        A, ez),
      hb))

# Writing a slot below the one being read leaves that slot's tuple as it was.
# The read slot's cell values and bit bounds are derived from its first cell.
def PS.tri_at_vset3_lo(+d: Nat, +m: EV.EV.Tr, +i: U32, +base: U32, +k: U32,
    +y: PS.Tri, +p: Nat, +B: Nat,
    +hd: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +ei: {U32.to_nat(i) == B : Nat},
    +hwb: {Nat.is_lt(Nat.add(B, 2n), FT.FT.pow2(d)) == True{} : Bool},
    +hkj: {Nat.is_lt(U32.to_nat(k), FT.FT.pow2(p)) == True{} : Bool},
    +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hkm: {Nat.is_lt(Nat.mul(U32.to_nat(k), 3n), FT.FT.pow2(d)) == True{}
           : Bool},
    +hrb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
              Nat.mul(U32.to_nat(k), 3n)), 2n), FT.FT.pow2(d)) == True{}
           : Bool},
    +hsep: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
              Nat.mul(U32.to_nat(k), 3n)), 2n), B) == True{} : Bool}) ->
  {PS.tri_at(PS.vset3(m, i, y), base, k) == PS.tri_at(m, base, k) : PS.Tri}:
  +r0 : U32 = U32.add(base, U32.mul(k, 3))
  +r1 : U32 = U32.add(r0, 1)
  +r2 : U32 = U32.add(r0, 2)
  +A : Nat = Nat.add(U32.to_nat(base), Nat.mul(U32.to_nat(k), 3n))
  +er0 : {U32.to_nat(r0) == A : Nat} =
    PS.slot_val(d, base, k, p, hlt, hd30, hzb, hkj, hp, hkm)
  +hAb : {Nat.is_lt(A, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(A, Nat.add(A, 2n), FT.FT.pow2(d),
      CB.CB.is_le_add_self_r(A, 2n), hrb)
  +hzr0 : {Arr.Arr.u32_zero_from(d, r0) == True{} : Bool} =
    PS.zf_val(d, r0, A, hlt, er0, hAb)
  +e2 : {Nat.add(A, 2n) == Nat.add(1n, Nat.add(1n, A)) : Nat} =
    Equal.trans(Nat, Nat.add(A, 2n), Nat.add(1n, Nat.add(A, 1n)),
      Nat.add(1n, Nat.add(1n, A)),
      NatProof.NatPrf.add_succ(A, 1n),
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(A, 1n),
        Nat.add(1n, A), NatProof.NatPrf.add_comm(A, 1n)))
  +er1 : {U32.to_nat(r1) == PS.off(1n, A) : Nat} =
    Equal.trans(Nat, U32.to_nat(r1), Nat.add(A, 1n), Nat.add(1n, A),
      PS.slot_add1(d, r0, A, hlt, hd30, hzr0, er0),
      NatProof.NatPrf.add_comm(A, 1n))
  +hA1b : {Nat.is_lt(Nat.add(1n, A), FT.FT.pow2(d)) == True{} : Bool} =
    PS.lt_eq_l(Nat.add(1n, A), Nat.add(A, 1n), FT.FT.pow2(d),
      NatProof.NatPrf.add_comm(1n, A),
      NatProof.Nat.is_lt_le_trans(Nat.add(A, 1n), Nat.add(A, 2n),
        FT.FT.pow2(d), FT.FT.nat_lt_add_l(1n, 2n, A, {==}),
        NatProof.Nat.is_le_of_lt(Nat.add(A, 2n), FT.FT.pow2(d), hrb)))
  +hzr1 : {Arr.Arr.u32_zero_from(d, r1) == True{} : Bool} =
    PS.zf_val(d, r1, Nat.add(1n, A), hlt, er1, hA1b)
  +er2 : {U32.to_nat(r2) == PS.off(2n, A) : Nat} =
    Equal.trans(Nat, U32.to_nat(r2), Nat.add(A, 2n),
      Nat.add(1n, Nat.add(1n, A)),
      PS.slot_add2(d, r0, A, hlt, hd30, hzr0, er0), e2)
  +hzr2 : {Arr.Arr.u32_zero_from(d, r2) == True{} : Bool} =
    PS.zf_val(d, r2, Nat.add(1n, Nat.add(1n, A)), hlt, er2,
      PS.lt_eq_l(Nat.add(1n, Nat.add(1n, A)), Nat.add(A, 2n), FT.FT.pow2(d),
        Equal.sym(Nat, Nat.add(A, 2n), Nat.add(1n, Nat.add(1n, A)), e2), hrb))
  +hB1b : {Nat.is_lt(Nat.add(1n, B), FT.FT.pow2(d)) == True{} : Bool} =
    PS.lt_eq_l(Nat.add(1n, B), Nat.add(B, 1n), FT.FT.pow2(d),
      NatProof.NatPrf.add_comm(1n, B),
      NatProof.Nat.is_lt_le_trans(Nat.add(B, 1n), Nat.add(B, 2n),
        FT.FT.pow2(d), FT.FT.nat_lt_add_l(1n, 2n, B, {==}),
        NatProof.Nat.is_le_of_lt(Nat.add(B, 2n), FT.FT.pow2(d), hwb)))
  +hB2b : {Nat.is_lt(Nat.add(1n, Nat.add(1n, B)), FT.FT.pow2(d))
           == True{} : Bool} =
    PS.lt_eq_l(Nat.add(1n, Nat.add(1n, B)), Nat.add(B, 2n), FT.FT.pow2(d),
      Equal.sym(Nat, Nat.add(B, 2n), Nat.add(1n, Nat.add(1n, B)),
        Equal.trans(Nat, Nat.add(B, 2n), Nat.add(1n, Nat.add(B, 1n)),
          Nat.add(1n, Nat.add(1n, B)), NatProof.NatPrf.add_succ(B, 1n),
          Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(B, 1n),
            Nat.add(1n, B), NatProof.NatPrf.add_comm(B, 1n)))),
      hwb)
  +hzd0 : {Arr.Arr.u32_zero_from(d, i) == True{} : Bool} =
    PS.zf_val(d, i, B, hlt, ei,
      NatProof.Nat.is_le_lt_trans(B, Nat.add(B, 2n), FT.FT.pow2(d),
        CB.CB.is_le_add_self_r(B, 2n), hwb))
  +hzd1 : {Arr.Arr.u32_zero_from(d, U32.inc(i)) == True{} : Bool} =
    PS.zf_val(d, U32.inc(i), Nat.add(1n, B), hlt,
      PS.slot_inc(d, i, B, hlt, hzd0, ei), hB1b)
  +hzd2 : {Arr.Arr.u32_zero_from(d, U32.inc(U32.inc(i))) == True{} : Bool} =
    PS.zf_val(d, U32.inc(U32.inc(i)), Nat.add(1n, Nat.add(1n, B)), hlt,
      PS.slot_inc(d, U32.inc(i), Nat.add(1n, B), hlt, hzd1,
        PS.slot_inc(d, i, B, hlt, hzd0, ei)),
      hB2b)
  +ei1 : {U32.to_nat(U32.inc(i)) == PS.off(1n, B) : Nat} =
    PS.slot_inc(d, i, B, hlt, hzd0, ei)
  +ei2 : {U32.to_nat(U32.inc(U32.inc(i))) == PS.off(2n, B) : Nat} =
    PS.slot_inc(d, U32.inc(i), Nat.add(1n, B), hlt, hzd1,
      PS.slot_inc(d, i, B, hlt, hzd0, ei))
  +n00 : {U32.is_eq(i, r0) == False{} : Bool} =
    PS.ne_lo(r0, i, A, B, 0n, 0n, er0, ei, {==}, {==}, hsep)
  +n10 : {U32.is_eq(U32.inc(i), r0) == False{} : Bool} =
    PS.ne_lo(r0, U32.inc(i), A, B, 0n, 1n, er0, ei1, {==}, {==}, hsep)
  +n20 : {U32.is_eq(U32.inc(U32.inc(i)), r0) == False{} : Bool} =
    PS.ne_lo(r0, U32.inc(U32.inc(i)), A, B, 0n, 2n, er0, ei2, {==}, {==},
      hsep)
  +n01 : {U32.is_eq(i, r1) == False{} : Bool} =
    PS.ne_lo(r1, i, A, B, 1n, 0n, er1, ei, {==}, {==}, hsep)
  +n11 : {U32.is_eq(U32.inc(i), r1) == False{} : Bool} =
    PS.ne_lo(r1, U32.inc(i), A, B, 1n, 1n, er1, ei1, {==}, {==}, hsep)
  +n21 : {U32.is_eq(U32.inc(U32.inc(i)), r1) == False{} : Bool} =
    PS.ne_lo(r1, U32.inc(U32.inc(i)), A, B, 1n, 2n, er1, ei2, {==}, {==},
      hsep)
  +n02 : {U32.is_eq(i, r2) == False{} : Bool} =
    PS.ne_lo(r2, i, A, B, 2n, 0n, er2, ei, {==}, {==}, hsep)
  +n12 : {U32.is_eq(U32.inc(i), r2) == False{} : Bool} =
    PS.ne_lo(r2, U32.inc(i), A, B, 2n, 1n, er2, ei1, {==}, {==}, hsep)
  +n22 : {U32.is_eq(U32.inc(U32.inc(i)), r2) == False{} : Bool} =
    PS.ne_lo(r2, U32.inc(U32.inc(i)), A, B, 2n, 2n, er2, ei2, {==}, {==},
      hsep)
  +f0 : {EV.EV.vget(PS.vset3(m, i, y), r0) == EV.EV.vget(m, r0) : U32} =
    PS.vset3_frame(d, m, i, y, r0, hd, hlt, hzd0, hzd1, hzd2, hzr0, n00, n10,
      n20)
  +f1 : {EV.EV.vget(PS.vset3(m, i, y), r1) == EV.EV.vget(m, r1) : U32} =
    PS.vset3_frame(d, m, i, y, r1, hd, hlt, hzd0, hzd1, hzd2, hzr1, n01, n11,
      n21)
  +f2 : {EV.EV.vget(PS.vset3(m, i, y), r2) == EV.EV.vget(m, r2) : U32} =
    PS.vset3_frame(d, m, i, y, r2, hd, hlt, hzd0, hzd1, hzd2, hzr2, n02, n12,
      n22)
  Equal.trans(PS.Tri, PS.tri_at(PS.vset3(m, i, y), base, k),
    T{EV.EV.vget(PS.vset3(m, i, y), r0), EV.EV.vget(PS.vset3(m, i, y), r1),
      EV.EV.vget(PS.vset3(m, i, y), r2)},
    PS.tri_at(m, base, k), {==},
    Equal.trans(PS.Tri,
      T{EV.EV.vget(PS.vset3(m, i, y), r0),
        EV.EV.vget(PS.vset3(m, i, y), r1),
        EV.EV.vget(PS.vset3(m, i, y), r2)},
      T{EV.EV.vget(m, r0), EV.EV.vget(m, r1), EV.EV.vget(m, r2)},
      PS.tri_at(m, base, k),
      PS.tri_at_concat(EV.EV.vget(PS.vset3(m, i, y), r0),
        EV.EV.vget(PS.vset3(m, i, y), r1),
        EV.EV.vget(PS.vset3(m, i, y), r2),
        EV.EV.vget(m, r0), EV.EV.vget(m, r1), EV.EV.vget(m, r2), f0, f1, f2),
      Equal.sym(PS.Tri, PS.tri_at(m, base, k),
        T{EV.EV.vget(m, r0), EV.EV.vget(m, r1), EV.EV.vget(m, r2)}, {==})))
# Writing a slot above the one being read leaves that slot's tuple as it was.
def PS.tri_at_vset3_hi(+d: Nat, +m: EV.EV.Tr, +i: U32, +base: U32, +k: U32,
    +y: PS.Tri, +p: Nat, +B: Nat,
    +hd: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +ei: {U32.to_nat(i) == B : Nat},
    +hwb: {Nat.is_lt(Nat.add(B, 2n), FT.FT.pow2(d)) == True{} : Bool},
    +hkj: {Nat.is_lt(U32.to_nat(k), FT.FT.pow2(p)) == True{} : Bool},
    +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hkm: {Nat.is_lt(Nat.mul(U32.to_nat(k), 3n), FT.FT.pow2(d)) == True{}
           : Bool},
    +hrb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
              Nat.mul(U32.to_nat(k), 3n)), 2n), FT.FT.pow2(d)) == True{}
           : Bool},
    +hsep: {Nat.is_lt(Nat.add(B, 2n), Nat.add(U32.to_nat(base),
              Nat.mul(U32.to_nat(k), 3n))) == True{} : Bool}) ->
  {PS.tri_at(PS.vset3(m, i, y), base, k) == PS.tri_at(m, base, k) : PS.Tri}:
  +r0 : U32 = U32.add(base, U32.mul(k, 3))
  +r1 : U32 = U32.add(r0, 1)
  +r2 : U32 = U32.add(r0, 2)
  +A : Nat = Nat.add(U32.to_nat(base), Nat.mul(U32.to_nat(k), 3n))
  +er0 : {U32.to_nat(r0) == A : Nat} =
    PS.slot_val(d, base, k, p, hlt, hd30, hzb, hkj, hp, hkm)
  +hAb : {Nat.is_lt(A, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(A, Nat.add(A, 2n), FT.FT.pow2(d),
      CB.CB.is_le_add_self_r(A, 2n), hrb)
  +hzr0 : {Arr.Arr.u32_zero_from(d, r0) == True{} : Bool} =
    PS.zf_val(d, r0, A, hlt, er0, hAb)
  +e2 : {Nat.add(A, 2n) == Nat.add(1n, Nat.add(1n, A)) : Nat} =
    Equal.trans(Nat, Nat.add(A, 2n), Nat.add(1n, Nat.add(A, 1n)),
      Nat.add(1n, Nat.add(1n, A)),
      NatProof.NatPrf.add_succ(A, 1n),
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(A, 1n),
        Nat.add(1n, A), NatProof.NatPrf.add_comm(A, 1n)))
  +er1 : {U32.to_nat(r1) == PS.off(1n, A) : Nat} =
    Equal.trans(Nat, U32.to_nat(r1), Nat.add(A, 1n), Nat.add(1n, A),
      PS.slot_add1(d, r0, A, hlt, hd30, hzr0, er0),
      NatProof.NatPrf.add_comm(A, 1n))
  +hA1b : {Nat.is_lt(Nat.add(1n, A), FT.FT.pow2(d)) == True{} : Bool} =
    PS.lt_eq_l(Nat.add(1n, A), Nat.add(A, 1n), FT.FT.pow2(d),
      NatProof.NatPrf.add_comm(1n, A),
      NatProof.Nat.is_lt_le_trans(Nat.add(A, 1n), Nat.add(A, 2n),
        FT.FT.pow2(d), FT.FT.nat_lt_add_l(1n, 2n, A, {==}),
        NatProof.Nat.is_le_of_lt(Nat.add(A, 2n), FT.FT.pow2(d), hrb)))
  +hzr1 : {Arr.Arr.u32_zero_from(d, r1) == True{} : Bool} =
    PS.zf_val(d, r1, Nat.add(1n, A), hlt, er1, hA1b)
  +er2 : {U32.to_nat(r2) == PS.off(2n, A) : Nat} =
    Equal.trans(Nat, U32.to_nat(r2), Nat.add(A, 2n),
      Nat.add(1n, Nat.add(1n, A)),
      PS.slot_add2(d, r0, A, hlt, hd30, hzr0, er0), e2)
  +hzr2 : {Arr.Arr.u32_zero_from(d, r2) == True{} : Bool} =
    PS.zf_val(d, r2, Nat.add(1n, Nat.add(1n, A)), hlt, er2,
      PS.lt_eq_l(Nat.add(1n, Nat.add(1n, A)), Nat.add(A, 2n), FT.FT.pow2(d),
        Equal.sym(Nat, Nat.add(A, 2n), Nat.add(1n, Nat.add(1n, A)), e2), hrb))
  +hB1b : {Nat.is_lt(Nat.add(1n, B), FT.FT.pow2(d)) == True{} : Bool} =
    PS.lt_eq_l(Nat.add(1n, B), Nat.add(B, 1n), FT.FT.pow2(d),
      NatProof.NatPrf.add_comm(1n, B),
      NatProof.Nat.is_lt_le_trans(Nat.add(B, 1n), Nat.add(B, 2n),
        FT.FT.pow2(d), FT.FT.nat_lt_add_l(1n, 2n, B, {==}),
        NatProof.Nat.is_le_of_lt(Nat.add(B, 2n), FT.FT.pow2(d), hwb)))
  +hB2b : {Nat.is_lt(Nat.add(1n, Nat.add(1n, B)), FT.FT.pow2(d))
           == True{} : Bool} =
    PS.lt_eq_l(Nat.add(1n, Nat.add(1n, B)), Nat.add(B, 2n), FT.FT.pow2(d),
      Equal.sym(Nat, Nat.add(B, 2n), Nat.add(1n, Nat.add(1n, B)),
        Equal.trans(Nat, Nat.add(B, 2n), Nat.add(1n, Nat.add(B, 1n)),
          Nat.add(1n, Nat.add(1n, B)), NatProof.NatPrf.add_succ(B, 1n),
          Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(B, 1n),
            Nat.add(1n, B), NatProof.NatPrf.add_comm(B, 1n)))),
      hwb)
  +hzd0 : {Arr.Arr.u32_zero_from(d, i) == True{} : Bool} =
    PS.zf_val(d, i, B, hlt, ei,
      NatProof.Nat.is_le_lt_trans(B, Nat.add(B, 2n), FT.FT.pow2(d),
        CB.CB.is_le_add_self_r(B, 2n), hwb))
  +hzd1 : {Arr.Arr.u32_zero_from(d, U32.inc(i)) == True{} : Bool} =
    PS.zf_val(d, U32.inc(i), Nat.add(1n, B), hlt,
      PS.slot_inc(d, i, B, hlt, hzd0, ei), hB1b)
  +hzd2 : {Arr.Arr.u32_zero_from(d, U32.inc(U32.inc(i))) == True{} : Bool} =
    PS.zf_val(d, U32.inc(U32.inc(i)), Nat.add(1n, Nat.add(1n, B)), hlt,
      PS.slot_inc(d, U32.inc(i), Nat.add(1n, B), hlt, hzd1,
        PS.slot_inc(d, i, B, hlt, hzd0, ei)),
      hB2b)
  +ei1 : {U32.to_nat(U32.inc(i)) == PS.off(1n, B) : Nat} =
    PS.slot_inc(d, i, B, hlt, hzd0, ei)
  +ei2 : {U32.to_nat(U32.inc(U32.inc(i))) == PS.off(2n, B) : Nat} =
    PS.slot_inc(d, U32.inc(i), Nat.add(1n, B), hlt, hzd1,
      PS.slot_inc(d, i, B, hlt, hzd0, ei))
  +n00 : {U32.is_eq(i, r0) == False{} : Bool} =
    PS.ne_hi(r0, i, A, B, 0n, 0n, er0, ei, {==}, {==}, hsep)
  +n10 : {U32.is_eq(U32.inc(i), r0) == False{} : Bool} =
    PS.ne_hi(r0, U32.inc(i), A, B, 0n, 1n, er0, ei1, {==}, {==}, hsep)
  +n20 : {U32.is_eq(U32.inc(U32.inc(i)), r0) == False{} : Bool} =
    PS.ne_hi(r0, U32.inc(U32.inc(i)), A, B, 0n, 2n, er0, ei2, {==}, {==},
      hsep)
  +n01 : {U32.is_eq(i, r1) == False{} : Bool} =
    PS.ne_hi(r1, i, A, B, 1n, 0n, er1, ei, {==}, {==}, hsep)
  +n11 : {U32.is_eq(U32.inc(i), r1) == False{} : Bool} =
    PS.ne_hi(r1, U32.inc(i), A, B, 1n, 1n, er1, ei1, {==}, {==}, hsep)
  +n21 : {U32.is_eq(U32.inc(U32.inc(i)), r1) == False{} : Bool} =
    PS.ne_hi(r1, U32.inc(U32.inc(i)), A, B, 1n, 2n, er1, ei2, {==}, {==},
      hsep)
  +n02 : {U32.is_eq(i, r2) == False{} : Bool} =
    PS.ne_hi(r2, i, A, B, 2n, 0n, er2, ei, {==}, {==}, hsep)
  +n12 : {U32.is_eq(U32.inc(i), r2) == False{} : Bool} =
    PS.ne_hi(r2, U32.inc(i), A, B, 2n, 1n, er2, ei1, {==}, {==}, hsep)
  +n22 : {U32.is_eq(U32.inc(U32.inc(i)), r2) == False{} : Bool} =
    PS.ne_hi(r2, U32.inc(U32.inc(i)), A, B, 2n, 2n, er2, ei2, {==}, {==},
      hsep)
  +f0 : {EV.EV.vget(PS.vset3(m, i, y), r0) == EV.EV.vget(m, r0) : U32} =
    PS.vset3_frame(d, m, i, y, r0, hd, hlt, hzd0, hzd1, hzd2, hzr0, n00, n10,
      n20)
  +f1 : {EV.EV.vget(PS.vset3(m, i, y), r1) == EV.EV.vget(m, r1) : U32} =
    PS.vset3_frame(d, m, i, y, r1, hd, hlt, hzd0, hzd1, hzd2, hzr1, n01, n11,
      n21)
  +f2 : {EV.EV.vget(PS.vset3(m, i, y), r2) == EV.EV.vget(m, r2) : U32} =
    PS.vset3_frame(d, m, i, y, r2, hd, hlt, hzd0, hzd1, hzd2, hzr2, n02, n12,
      n22)
  Equal.trans(PS.Tri, PS.tri_at(PS.vset3(m, i, y), base, k),
    T{EV.EV.vget(PS.vset3(m, i, y), r0), EV.EV.vget(PS.vset3(m, i, y), r1),
      EV.EV.vget(PS.vset3(m, i, y), r2)},
    PS.tri_at(m, base, k), {==},
    Equal.trans(PS.Tri,
      T{EV.EV.vget(PS.vset3(m, i, y), r0),
        EV.EV.vget(PS.vset3(m, i, y), r1),
        EV.EV.vget(PS.vset3(m, i, y), r2)},
      T{EV.EV.vget(m, r0), EV.EV.vget(m, r1), EV.EV.vget(m, r2)},
      PS.tri_at(m, base, k),
      PS.tri_at_concat(EV.EV.vget(PS.vset3(m, i, y), r0),
        EV.EV.vget(PS.vset3(m, i, y), r1),
        EV.EV.vget(PS.vset3(m, i, y), r2),
        EV.EV.vget(m, r0), EV.EV.vget(m, r1), EV.EV.vget(m, r2), f0, f1, f2),
      Equal.sym(PS.Tri, PS.tri_at(m, base, k),
        T{EV.EV.vget(m, r0), EV.EV.vget(m, r1), EV.EV.vget(m, r2)}, {==})))

# The list of tuples of a buffer is unchanged by a write to a slot at or above
# its length: every read slot is two or more positions below the written one.
# The three cells of the slot after the prefix stay below the word bound.
def PS.tf_mul(+d: Nat, +j: Nat, +k: U32,
    +hj: {U32.to_nat(k) == 1n+j : Nat},
    +h: {Nat.is_lt(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool}) ->
  {Nat.is_lt(Nat.mul(U32.to_nat(k), 3n), FT.FT.pow2(d)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.mul(U32.to_nat(k), 3n), FT.FT.pow2(d)),
    Nat.is_lt(Nat.mul(1n+j, 3n), FT.FT.pow2(d)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.mul(z, 3n), FT.FT.pow2(d)),
      U32.to_nat(k), 1n+j, hj), h)

# The last cell of the slot after the prefix stays below the word bound.
def PS.tf_slot(+d: Nat, +base: U32, +j: Nat, +k: U32,
    +hj: {U32.to_nat(k) == 1n+j : Nat},
    +h: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)), 2n),
                    FT.FT.pow2(d)) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(U32.to_nat(k), 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool}:
  +e1 : {Nat.add(Nat.add(U32.to_nat(base), Nat.mul(U32.to_nat(k), 3n)), 2n)
         == Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)), 2n) : Nat} =
    Equal.cong(Nat, Nat,
      z => Nat.add(Nat.add(U32.to_nat(base), Nat.mul(z, 3n)), 2n),
      U32.to_nat(k), 1n+j, hj)
  Equal.trans(Bool,
    Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(U32.to_nat(k), 3n)),
      2n), FT.FT.pow2(d)),
    Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)), 2n),
      FT.FT.pow2(d)), True{},
    Equal.cong(Nat, Bool,
      z => Nat.is_lt(z, FT.FT.pow2(d)),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(U32.to_nat(k), 3n)), 2n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)), 2n), e1), h)

# The write cell's end is below the first cell of the slot after the prefix.
def PS.tf_sep(+base: U32, +j: Nat, +B: Nat, +kn: Nat,
    +hB : {B == Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)) : Nat},
    +hknx: {Nat.is_lt(kn, 1n+j) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(B, 2n), Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)))
   == True{} : Bool}:
  +hgap : {Nat.is_lt(Nat.add(Nat.mul(kn, 3n), 2n), Nat.mul(1n+j, 3n))
           == True{} : Bool} =
    PS.mul3_gap(kn, 1n+j, hknx)
  +h1 : {Nat.is_lt(Nat.add(U32.to_nat(base), Nat.add(Nat.mul(kn, 3n), 2n)),
      Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n))) == True{} : Bool} =
    FT.FT.nat_lt_add_l(Nat.add(Nat.mul(kn, 3n), 2n), Nat.mul(1n+j, 3n),
      U32.to_nat(base), hgap)
  +e2 : {Nat.add(B, 2n)
         == Nat.add(U32.to_nat(base), Nat.add(Nat.mul(kn, 3n), 2n)) : Nat} =
    Equal.trans(Nat, Nat.add(B, 2n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
      Nat.add(U32.to_nat(base), Nat.add(Nat.mul(kn, 3n), 2n)),
      Equal.cong(Nat, Nat, z => Nat.add(z, 2n), B,
        Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), hB),
      NatProof.NatPrf.add_assoc(U32.to_nat(base), Nat.mul(kn, 3n), 2n))
  Equal.trans(Bool,
    Nat.is_lt(Nat.add(B, 2n), Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n))),
    Nat.is_lt(Nat.add(U32.to_nat(base), Nat.add(Nat.mul(kn, 3n), 2n)),
      Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n))), True{},
    Equal.cong(Nat, Bool,
      z => Nat.is_lt(z, Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n))),
      Nat.add(B, 2n), Nat.add(U32.to_nat(base), Nat.add(Nat.mul(kn, 3n), 2n)),
      e2),
    h1)

# The write cell's end stays below the word bound.
def PS.tf_wb(+d: Nat, +base: U32, +kn: Nat, +B: Nat,
    +hB : {B == Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)) : Nat},
    +h: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
                   FT.FT.pow2(d)) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(B, 2n), FT.FT.pow2(d)) == True{} : Bool}:
  +e1 : {Nat.add(B, 2n)
         == Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(z, 2n), B,
      Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), hB)
  Equal.trans(Bool, Nat.is_lt(Nat.add(B, 2n), FT.FT.pow2(d)),
    Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
      FT.FT.pow2(d)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
      Nat.add(B, 2n), Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
      e1), h)

# A write below the slot after the prefix leaves that slot's tuple as it was.
def PS.tf_hi(+d: Nat, +m: EV.EV.Tr, +base: U32, +j: Nat, +kn: Nat, +dst: U32,
    +y: PS.Tri, +p: Nat, +B: Nat,
    +hd: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hcnt: {Nat.is_lt(1n+j, FT.FT.pow2(p)) == True{} : Bool},
    +h3n: {Nat.is_lt(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbn: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)), 2n),
                    FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
                    FT.FT.pow2(d)) == True{} : Bool},
    +ei: {U32.to_nat(dst) == B : Nat},
    +hB : {B == Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)) : Nat},
    +hknx: {Nat.is_lt(kn, 1n+j) == True{} : Bool}) ->
  {PS.tri_at(PS.vset3(m, dst, y), base, U32.from_nat(1n+j))
   == PS.tri_at(m, base, U32.from_nat(1n+j)) : PS.Tri}:
  +hdp : {Nat.is_lt(p, 32n) == True{} : Bool} = PS.p_lt32(p, hp)
  +ej : {U32.to_nat(U32.from_nat(1n+j)) == 1n+j : Nat} =
    FT.FT.u32_to_nat_from_nat(p, 1n+j, hdp, hcnt)
  +hkj : {Nat.is_lt(U32.to_nat(U32.from_nat(1n+j)), FT.FT.pow2(p))
          == True{} : Bool} =
    PS.lt_eq_l(U32.to_nat(U32.from_nat(1n+j)), 1n+j, FT.FT.pow2(p), ej, hcnt)
  +hkm : {Nat.is_lt(Nat.mul(U32.to_nat(U32.from_nat(1n+j)), 3n),
                    FT.FT.pow2(d)) == True{} : Bool} =
    PS.tf_mul(d, j, U32.from_nat(1n+j), ej, h3n)
  +hrb : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
              Nat.mul(U32.to_nat(U32.from_nat(1n+j)), 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool} =
    PS.tf_slot(d, base, j, U32.from_nat(1n+j), ej, hbn)
  +hwb : {Nat.is_lt(Nat.add(B, 2n), FT.FT.pow2(d)) == True{} : Bool} =
    PS.tf_wb(d, base, kn, B, hB, hkb)
  +hsep0 : {Nat.is_lt(Nat.add(B, 2n), Nat.add(U32.to_nat(base),
               Nat.mul(1n+j, 3n))) == True{} : Bool} =
    PS.tf_sep(base, j, B, kn, hB, hknx)
  +hsep : {Nat.is_lt(Nat.add(B, 2n), Nat.add(U32.to_nat(base),
              Nat.mul(U32.to_nat(U32.from_nat(1n+j)), 3n))) == True{}
           : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(B, 2n), Nat.add(U32.to_nat(base),
        Nat.mul(U32.to_nat(U32.from_nat(1n+j)), 3n))),
      Nat.is_lt(Nat.add(B, 2n), Nat.add(U32.to_nat(base),
        Nat.mul(1n+j, 3n))), True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(Nat.add(B, 2n), Nat.add(U32.to_nat(base),
          Nat.mul(z, 3n))),
        U32.to_nat(U32.from_nat(1n+j)), 1n+j, ej),
      hsep0)
  PS.tri_at_vset3_hi(d, m, dst, base, U32.from_nat(1n+j), y, p, B, hd, hlt,
    hd30, hzb, ei, hwb, hkj, hp, hkm, hrb, hsep)

def PS.tris_vset3_far(+d: Nat, +m: EV.EV.Tr, +base: U32, +kn: Nat, +y: PS.Tri,
    cnt: Nat,
    +hd: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +p: Nat,
    +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hcnt: {Nat.is_lt(cnt, FT.FT.pow2(p)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(cnt, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(cnt, 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +hle: {Nat.is_le(cnt, kn) == True{} : Bool},
    +hkn: {Nat.is_lt(kn, FT.FT.pow2(p)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(kn, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool}) ->
  {PS.tris(PS.vset3(m, U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
    cnt)
   == PS.tris(m, base, cnt) : +List<PS.Tri>}:
  match cnt:
    case 0n:
      {==}
    case 1n++c:
      +hdp : {Nat.is_lt(p, 32n) == True{} : Bool} = PS.p_lt32(p, hp)
      +hcp : {Nat.is_lt(c, FT.FT.pow2(p)) == True{} : Bool} =
        PS.lt_succ_r(c, FT.FT.pow2(p), hcnt)
      +heqc : {U32.to_nat(U32.from_nat(c)) == c : Nat} =
        FT.FT.u32_to_nat_from_nat(p, c, hdp, hcp)
      +hkjc : {Nat.is_lt(U32.to_nat(U32.from_nat(c)), FT.FT.pow2(p))
               == True{} : Bool} =
        PS.lt_eq_l(U32.to_nat(U32.from_nat(c)), c, FT.FT.pow2(p), heqc, hcp)
      +hcc : {Nat.is_lt(c, kn) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(c, 1n+c, kn,
          NatProof.Nat.is_lt_succ_self(c), hle)
      +hgap : {Nat.is_lt(Nat.add(Nat.mul(c, 3n), 2n), Nat.mul(1n+c, 3n))
               == True{} : Bool} =
        PS.mul3_gap(c, 1n+c, NatProof.Nat.is_lt_succ_self(c))
      +h3lt : {Nat.is_lt(Nat.mul(c, 3n), Nat.add(Nat.mul(c, 3n), 2n))
               == True{} : Bool} =
        PS.lt_eq_l(Nat.mul(c, 3n), Nat.add(Nat.mul(c, 3n), 0n),
          Nat.add(Nat.mul(c, 3n), 2n),
          Equal.sym(Nat, Nat.add(Nat.mul(c, 3n), 0n), Nat.mul(c, 3n),
            NatProof.NatPrf.add_zero(Nat.mul(c, 3n))),
          FT.FT.nat_lt_add_l(0n, 2n, Nat.mul(c, 3n), {==}))
      +hkmc : {Nat.is_lt(Nat.mul(c, 3n), FT.FT.pow2(d)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(Nat.mul(c, 3n), Nat.mul(1n+c, 3n),
          FT.FT.pow2(d),
          NatProof.Nat.is_lt_le_trans(Nat.mul(c, 3n),
            Nat.add(Nat.mul(c, 3n), 2n), Nat.mul(1n+c, 3n), h3lt,
            NatProof.Nat.is_le_of_lt(Nat.add(Nat.mul(c, 3n), 2n),
              Nat.mul(1n+c, 3n), hgap)), h3d)
      +hassl : {Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n)
                == Nat.add(U32.to_nat(base), Nat.add(Nat.mul(c, 3n), 2n))
                : Nat} =
        NatProof.NatPrf.add_assoc(U32.to_nat(base), Nat.mul(c, 3n), 2n)
      +hsub : {Nat.is_lt(Nat.add(U32.to_nat(base), Nat.add(Nat.mul(c, 3n), 2n)),
          FT.FT.pow2(d)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(
          Nat.add(U32.to_nat(base), Nat.add(Nat.mul(c, 3n), 2n)),
          Nat.add(U32.to_nat(base), Nat.mul(1n+c, 3n)), FT.FT.pow2(d),
          FT.FT.nat_lt_add_l(Nat.add(Nat.mul(c, 3n), 2n), Nat.mul(1n+c, 3n),
            U32.to_nat(base), hgap),
          hbd)
      +hrbc : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)),
            2n), FT.FT.pow2(d)) == True{} : Bool} =
        PS.lt_eq_l(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n),
          Nat.add(U32.to_nat(base), Nat.add(Nat.mul(c, 3n), 2n)),
          FT.FT.pow2(d), hassl, hsub)
      +hknc : {U32.to_nat(U32.from_nat(kn)) == kn : Nat} =
        FT.FT.u32_to_nat_from_nat(p, kn, hdp, hkn)
      +hkjkn : {Nat.is_lt(U32.to_nat(U32.from_nat(kn)), FT.FT.pow2(p))
                == True{} : Bool} =
        PS.lt_eq_l(U32.to_nat(U32.from_nat(kn)), kn, FT.FT.pow2(p), hknc, hkn)
      +hkmc2 : {Nat.is_lt(Nat.mul(U32.to_nat(U32.from_nat(c)), 3n),
          FT.FT.pow2(d)) == True{} : Bool} =
        PS.lt_eq_l(Nat.mul(U32.to_nat(U32.from_nat(c)), 3n), Nat.mul(c, 3n),
          FT.FT.pow2(d),
          Equal.cong(Nat, Nat, z => Nat.mul(z, 3n), U32.to_nat(U32.from_nat(c)),
            c, heqc), hkmc)
      +hA : {U32.to_nat(U32.add(base, U32.mul(U32.from_nat(c), 3)))
             == Nat.add(U32.to_nat(base), Nat.mul(c, 3n)) : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.add(base, U32.mul(U32.from_nat(c), 3))),
          Nat.add(U32.to_nat(base), Nat.mul(U32.to_nat(U32.from_nat(c)), 3n)),
          Nat.add(U32.to_nat(base), Nat.mul(c, 3n)),
          PS.slot_val(d, base, U32.from_nat(c), p, hlt, hd30, hzb, hkjc, hp,
            hkmc2),
          Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(base), z), Nat.mul(
            U32.to_nat(U32.from_nat(c)), 3n), Nat.mul(c, 3n),
            Equal.cong(Nat, Nat, z => Nat.mul(z, 3n),
              U32.to_nat(U32.from_nat(c)), c, heqc)))
      +hk32 : {Nat.is_lt(Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n),
          FT.FT.pow2(d)) == True{} : Bool} =
        PS.lt_eq_l(Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n), Nat.mul(kn, 3n),
          FT.FT.pow2(d),
          Equal.cong(Nat, Nat, z => Nat.mul(z, 3n),
            U32.to_nat(U32.from_nat(kn)), kn, hknc), hk3)
      +hB : {U32.to_nat(U32.add(base, U32.mul(U32.from_nat(kn), 3)))
             == Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)) : Nat} =
        Equal.trans(Nat,
          U32.to_nat(U32.add(base, U32.mul(U32.from_nat(kn), 3))),
          Nat.add(U32.to_nat(base), Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n)),
          Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)),
          PS.slot_val(d, base, U32.from_nat(kn), p, hlt, hd30, hzb, hkjkn, hp,
            hk32),
          Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(base), z), Nat.mul(
            U32.to_nat(U32.from_nat(kn)), 3n), Nat.mul(kn, 3n),
            Equal.cong(Nat, Nat, z => Nat.mul(z, 3n),
              U32.to_nat(U32.from_nat(kn)), kn, hknc)))
      +hL : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n),
          Nat.add(U32.to_nat(base), Nat.mul(kn, 3n))) == True{} : Bool} =
        PS.lt_eq_l(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n),
          Nat.add(U32.to_nat(base), Nat.add(Nat.mul(c, 3n), 2n)),
          Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), hassl,
          FT.FT.nat_lt_add_l(Nat.add(Nat.mul(c, 3n), 2n), Nat.mul(kn, 3n),
            U32.to_nat(base), PS.mul3_gap(c, kn, hcc)))
      +emulc : {Nat.mul(U32.to_nat(U32.from_nat(c)), 3n) == Nat.mul(c, 3n)
                : Nat} =
        Equal.cong(Nat, Nat, z => Nat.mul(z, 3n), U32.to_nat(U32.from_nat(c)),
          c, heqc)
      +ecell : {Nat.add(Nat.add(U32.to_nat(base),
            Nat.mul(U32.to_nat(U32.from_nat(c)), 3n)), 2n)
                == Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n)
                : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(z, 2n),
          Nat.add(U32.to_nat(base), Nat.mul(U32.to_nat(U32.from_nat(c)), 3n)),
          Nat.add(U32.to_nat(base), Nat.mul(c, 3n)),
          Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(base), z),
            Nat.mul(U32.to_nat(U32.from_nat(c)), 3n), Nat.mul(c, 3n), emulc))
      +hrbc0 : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
            Nat.mul(U32.to_nat(U32.from_nat(c)), 3n)), 2n), FT.FT.pow2(d))
                == True{} : Bool} =
        PS.lt_eq_l(Nat.add(Nat.add(U32.to_nat(base),
            Nat.mul(U32.to_nat(U32.from_nat(c)), 3n)), 2n),
          Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n),
          FT.FT.pow2(d), ecell, hrbc)
      +hL0 : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
            Nat.mul(U32.to_nat(U32.from_nat(c)), 3n)), 2n),
          Nat.add(U32.to_nat(base), Nat.mul(kn, 3n))) == True{} : Bool} =
        PS.lt_eq_l(Nat.add(Nat.add(U32.to_nat(base),
            Nat.mul(U32.to_nat(U32.from_nat(c)), 3n)), 2n),
          Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n),
          Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), ecell, hL)
      +hw : {PS.tri_at(PS.vset3(m,
            U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
            U32.from_nat(c))
             == PS.tri_at(m, base, U32.from_nat(c)) : PS.Tri} =
        PS.tri_at_vset3_lo(d, m,
          U32.add(base, U32.mul(U32.from_nat(kn), 3)), base, U32.from_nat(c), y,
          p, Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), hd, hlt, hd30, hzb, hB,
          hkb, hkjc, hp, hkmc2, hrbc0, hL0)
      +h3c : {Nat.is_le(Nat.mul(c, 3n), FT.FT.pow2(d)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.mul(c, 3n), Nat.mul(1n+c, 3n),
          FT.FT.pow2(d),
          CB.CB.is_le_mul_l(c, 1n+c, 3n,
            NatProof.Nat.is_le_of_lt(c, 1n+c,
              NatProof.Nat.is_lt_succ_self(c))), h3d)
      +hbc : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)),
          FT.FT.pow2(d)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)),
          Nat.add(U32.to_nat(base), Nat.mul(1n+c, 3n)), FT.FT.pow2(d),
          NatProof.Nat.is_le_add_l(Nat.mul(c, 3n), Nat.mul(1n+c, 3n),
            U32.to_nat(base),
            CB.CB.is_le_mul_l(c, 1n+c, 3n,
              NatProof.Nat.is_le_of_lt(c, 1n+c,
                NatProof.Nat.is_lt_succ_self(c)))), hbd)
      +hic : {PS.tris(PS.vset3(m,
            U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, c)
              == PS.tris(m, base, c) : +List<PS.Tri>} =
        PS.tris_vset3_far(d, m, base, kn, y, c, hd, hlt, hd30, hzb, p, hp, hcp,
          h3c, hbc, NatProof.Nat.is_le_of_lt(c, kn, hcc), hkn, hk3, hkb)
      +e1 : {PS.tris(PS.vset3(m,
            U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, 1n+c)
              == PS.snoc(PS.tris(m, base, c),
                   PS.tri_at(PS.vset3(m,
                     U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                     U32.from_nat(c))) : +List<PS.Tri>} =
        Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
          z => PS.snoc(z, PS.tri_at(PS.vset3(m,
              U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
              U32.from_nat(c))),
          PS.tris(PS.vset3(m,
            U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, c),
          PS.tris(m, base, c), hic)
      Equal.trans(+List<PS.Tri>, PS.tris(PS.vset3(m,
          U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, 1n+c),
        PS.snoc(PS.tris(m, base, c),
          PS.tri_at(PS.vset3(m,
            U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
            U32.from_nat(c))),
        PS.tris(m, base, 1n+c), e1,
        Equal.cong(PS.Tri, +List<PS.Tri>,
          z => PS.snoc(PS.tris(m, base, c), z),
          PS.tri_at(PS.vset3(m,
            U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
            U32.from_nat(c)),
          PS.tri_at(m, base, U32.from_nat(c)), hw))

# The three cases of a Nat comparison, each with the order it certifies.
def PS.cmp_elim(-T: Type, +a: Nat, +b: Nat, q: Cmp,
    +eq: {Nat.cmp(a, b) == q : Cmp},
    kt: {Nat.is_lt(a, b) == True{} : Bool} -> T,
    ke: {a == b : Nat} -> T,
    kg: {Nat.is_lt(b, a) == True{} : Bool} -> T) -> T:
  match q:
    case LT{}:
      kt(Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Nat.cmp(a, b), q, eq))
    case EQ{}:
      ke(PS.ncmp_eq(a, b,
        Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), Nat.cmp(a, b), q, eq)))
    case GT{}:
      kg(Equal.trans(Bool, Nat.is_lt(b, a),
        Cmp.is_lt(PS.cswap(Nat.cmp(a, b))), Cmp.is_lt(PS.cswap(q)),
        Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Nat.cmp(b, a),
          PS.cswap(Nat.cmp(a, b)), PS.ncmp_swap(a, b)),
        Equal.cong(Cmp, Bool, z => Cmp.is_lt(PS.cswap(z)), Nat.cmp(a, b), q,
          eq)))

# ---------------------------------------------------------------------------
# The tuple list after a slot write
# ---------------------------------------------------------------------------
#
# A slot write replaces the tuple at that slot and leaves the rest of the list
# as it was. The last slot is the direct write; a slot below the last one is
# reached by the induction on the list length, with the last slot's tuple kept
# by the three-cell gap of `PS.tri_at_vset3_lo`. The comparison that decides
# the branch is taken as a value with its equation, so no branch reduces it.

def PS.tris_vset3_at_go(+d: Nat, +m: EV.EV.Tr, +base: U32, +kn: Nat,
    +y: PS.Tri, cnt: Nat, q: Cmp,
    +hq: {Nat.cmp(kn, NatProof.NatPrf.pred(cnt)) == q : Cmp},
    +hd: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +p: Nat,
    +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hcnt: {Nat.is_lt(cnt, FT.FT.pow2(p)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(cnt, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(cnt, 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +hkn: {Nat.is_lt(kn, cnt) == True{} : Bool},
    +hknp: {Nat.is_lt(kn, FT.FT.pow2(p)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(kn, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool}) ->
  {PS.tris(PS.vset3(m, U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
    cnt)
   == PS.upd(kn, y, PS.tris(m, base, cnt)) : +List<PS.Tri>}:
  match cnt:
    case 0n:
      Empty.absurd(
        {PS.tris(PS.vset3(m, U32.add(base, U32.mul(U32.from_nat(kn), 3)), y),
           base, 0n)
         == PS.upd(kn, y, PS.tris(m, base, 0n)) : +List<PS.Tri>},
        PS.lt_zero(kn, hkn))
    case 1n++c:
      match q:
        case LT{}:
          +hdp : {Nat.is_lt(p, 32n) == True{} : Bool} = PS.p_lt32(p, hp)
          +hcp : {Nat.is_lt(c, FT.FT.pow2(p)) == True{} : Bool} =
            PS.lt_succ_r(c, FT.FT.pow2(p), hcnt)
          +hknc : {Nat.is_lt(kn, c) == True{} : Bool} =
            PS.nlt_val(kn, c, LT{}, hq, {==})
          +h3c : {Nat.is_le(Nat.mul(c, 3n), FT.FT.pow2(d)) == True{} : Bool} =
            NatProof.Nat.is_le_trans(Nat.mul(c, 3n), Nat.mul(1n+c, 3n),
              FT.FT.pow2(d),
              CB.CB.is_le_mul_l(c, 1n+c, 3n,
                NatProof.Nat.is_le_of_lt(c, 1n+c,
                  NatProof.Nat.is_lt_succ_self(c))), h3d)
          +hbc : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)),
              FT.FT.pow2(d)) == True{} : Bool} =
            NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)),
              Nat.add(U32.to_nat(base), Nat.mul(1n+c, 3n)), FT.FT.pow2(d),
              NatProof.Nat.is_le_add_l(Nat.mul(c, 3n), Nat.mul(1n+c, 3n),
                U32.to_nat(base),
                CB.CB.is_le_mul_l(c, 1n+c, 3n,
                  NatProof.Nat.is_le_of_lt(c, 1n+c,
                    NatProof.Nat.is_lt_succ_self(c)))), hbd)
          +hlenc : {Nat.is_lt(kn, PS.len(PS.tris(m, base, c))) == True{}
                   : Bool} =
            PS.lt_eq_r(kn, c, PS.len(PS.tris(m, base, c)),
              Equal.sym(Nat, PS.len(PS.tris(m, base, c)), c,
                PS.tris_len(m, base, c)), hknc)
          +ih : {PS.tris(PS.vset3(m,
                U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, c)
                 == PS.upd(kn, y, PS.tris(m, base, c)) : +List<PS.Tri>} =
            PS.tris_vset3_at_go(d, m, base, kn, y, c,
              Nat.cmp(kn, NatProof.NatPrf.pred(c)), {==}, hd, hlt, hd30, hzb,
              p, hp, hcp, h3c, hbc, hknc, hknp, hk3, hkb)
          +h3lt : {Nat.is_lt(Nat.mul(c, 3n), Nat.add(Nat.mul(c, 3n), 2n))
                  == True{} : Bool} =
            PS.lt_eq_l(Nat.mul(c, 3n), Nat.add(Nat.mul(c, 3n), 0n),
              Nat.add(Nat.mul(c, 3n), 2n),
              Equal.sym(Nat, Nat.add(Nat.mul(c, 3n), 0n), Nat.mul(c, 3n),
                NatProof.NatPrf.add_zero(Nat.mul(c, 3n))),
              FT.FT.nat_lt_add_l(0n, 2n, Nat.mul(c, 3n), {==}))
          +hgap : {Nat.is_lt(Nat.add(Nat.mul(c, 3n), 2n), Nat.mul(1n+c, 3n))
                   == True{} : Bool} =
            PS.mul3_gap(c, 1n+c, NatProof.Nat.is_lt_succ_self(c))
          +hkmc : {Nat.is_lt(Nat.mul(c, 3n), FT.FT.pow2(d)) == True{} : Bool} =
            NatProof.Nat.is_lt_le_trans(Nat.mul(c, 3n), Nat.mul(1n+c, 3n),
              FT.FT.pow2(d),
              NatProof.Nat.is_lt_le_trans(Nat.mul(c, 3n),
                Nat.add(Nat.mul(c, 3n), 2n), Nat.mul(1n+c, 3n), h3lt,
                NatProof.Nat.is_le_of_lt(Nat.add(Nat.mul(c, 3n), 2n),
                  Nat.mul(1n+c, 3n), hgap)), h3d)
          +hkjc : {Nat.is_lt(U32.to_nat(U32.from_nat(c)), FT.FT.pow2(p))
                  == True{} : Bool} =
            PS.lt_eq_l(U32.to_nat(U32.from_nat(c)), c, FT.FT.pow2(p),
              FT.FT.u32_to_nat_from_nat(p, c, hdp, hcp), hcp)
          +hkmc2 : {Nat.is_lt(Nat.mul(U32.to_nat(U32.from_nat(c)), 3n),
              FT.FT.pow2(d)) == True{} : Bool} =
            PS.lt_eq_l(Nat.mul(U32.to_nat(U32.from_nat(c)), 3n),
              Nat.mul(c, 3n), FT.FT.pow2(d),
              Equal.cong(Nat, Nat, z => Nat.mul(z, 3n),
                U32.to_nat(U32.from_nat(c)), c,
                FT.FT.u32_to_nat_from_nat(p, c, hdp, hcp)), hkmc)
          +hknv : {U32.to_nat(U32.from_nat(kn)) == kn : Nat} =
            FT.FT.u32_to_nat_from_nat(p, kn, hdp, hknp)
          +hkjkn : {Nat.is_lt(U32.to_nat(U32.from_nat(kn)), FT.FT.pow2(p))
                   == True{} : Bool} =
            PS.lt_eq_l(U32.to_nat(U32.from_nat(kn)), kn, FT.FT.pow2(p),
              hknv, hknp)
          +hk32 : {Nat.is_lt(Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n),
              FT.FT.pow2(d)) == True{} : Bool} =
            PS.lt_eq_l(Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n),
              Nat.mul(kn, 3n), FT.FT.pow2(d),
              Equal.cong(Nat, Nat, z => Nat.mul(z, 3n),
                U32.to_nat(U32.from_nat(kn)), kn, hknv), hk3)
          +hB : {U32.to_nat(U32.add(base, U32.mul(U32.from_nat(kn), 3)))
                 == Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)) : Nat} =
            Equal.trans(Nat,
              U32.to_nat(U32.add(base, U32.mul(U32.from_nat(kn), 3))),
              Nat.add(U32.to_nat(base),
                Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n)),
              Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)),
              PS.slot_val(d, base, U32.from_nat(kn), p, hlt, hd30, hzb, hkjkn,
                hp, hk32),
              Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(base), z),
                Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n), Nat.mul(kn, 3n),
                Equal.cong(Nat, Nat, z => Nat.mul(z, 3n),
                  U32.to_nat(U32.from_nat(kn)), kn, hknv)))
          +hassl : {Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n)
                    == Nat.add(U32.to_nat(base), Nat.add(Nat.mul(kn, 3n), 2n))
                    : Nat} =
            NatProof.NatPrf.add_assoc(U32.to_nat(base), Nat.mul(kn, 3n), 2n)
          +emulc : {Nat.mul(U32.to_nat(U32.from_nat(c)), 3n) == Nat.mul(c, 3n)
                    : Nat} =
            Equal.cong(Nat, Nat, z => Nat.mul(z, 3n),
              U32.to_nat(U32.from_nat(c)), c,
              FT.FT.u32_to_nat_from_nat(p, c, hdp, hcp))
          +hsep0 : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
                Nat.mul(kn, 3n)), 2n),
              Nat.add(U32.to_nat(base), Nat.mul(c, 3n))) == True{} : Bool} =
            PS.lt_eq_l(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
              Nat.add(U32.to_nat(base), Nat.add(Nat.mul(kn, 3n), 2n)),
              Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), hassl,
              FT.FT.nat_lt_add_l(Nat.add(Nat.mul(kn, 3n), 2n),
                Nat.mul(c, 3n), U32.to_nat(base),
                PS.mul3_gap(kn, c, hknc)))
          +hsep : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
                Nat.mul(kn, 3n)), 2n),
              Nat.add(U32.to_nat(base),
                Nat.mul(U32.to_nat(U32.from_nat(c)), 3n))) == True{} : Bool} =
            PS.lt_eq_r(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
              Nat.add(U32.to_nat(base), Nat.mul(c, 3n)),
              Nat.add(U32.to_nat(base),
                Nat.mul(U32.to_nat(U32.from_nat(c)), 3n)),
              Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(base), z),
                Nat.mul(c, 3n), Nat.mul(U32.to_nat(U32.from_nat(c)), 3n),
                Equal.sym(Nat, Nat.mul(U32.to_nat(U32.from_nat(c)), 3n),
                  Nat.mul(c, 3n), emulc)),
              hsep0)
          +hassl2 : {Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n)
                     == Nat.add(U32.to_nat(base),
                          Nat.add(Nat.mul(c, 3n), 2n)) : Nat} =
            NatProof.NatPrf.add_assoc(U32.to_nat(base), Nat.mul(c, 3n), 2n)
          +hsub : {Nat.is_lt(Nat.add(U32.to_nat(base),
              Nat.add(Nat.mul(c, 3n), 2n)), FT.FT.pow2(d)) == True{} : Bool} =
            NatProof.Nat.is_lt_le_trans(
              Nat.add(U32.to_nat(base), Nat.add(Nat.mul(c, 3n), 2n)),
              Nat.add(U32.to_nat(base), Nat.mul(1n+c, 3n)), FT.FT.pow2(d),
              FT.FT.nat_lt_add_l(Nat.add(Nat.mul(c, 3n), 2n),
                Nat.mul(1n+c, 3n), U32.to_nat(base), hgap), hbd)
          +hrbc : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
                Nat.mul(c, 3n)), 2n), FT.FT.pow2(d)) == True{} : Bool} =
            PS.lt_eq_l(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n),
              Nat.add(U32.to_nat(base), Nat.add(Nat.mul(c, 3n), 2n)),
              FT.FT.pow2(d), hassl2, hsub)
          +ecell : {Nat.add(Nat.add(U32.to_nat(base),
                Nat.mul(U32.to_nat(U32.from_nat(c)), 3n)), 2n)
                    == Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n)
                    : Nat} =
            Equal.cong(Nat, Nat, z => Nat.add(z, 2n),
              Nat.add(U32.to_nat(base),
                Nat.mul(U32.to_nat(U32.from_nat(c)), 3n)),
              Nat.add(U32.to_nat(base), Nat.mul(c, 3n)),
              Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(base), z),
                Nat.mul(U32.to_nat(U32.from_nat(c)), 3n), Nat.mul(c, 3n),
                emulc))
          +hrbc0 : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
                Nat.mul(U32.to_nat(U32.from_nat(c)), 3n)), 2n),
              FT.FT.pow2(d)) == True{} : Bool} =
            PS.lt_eq_l(Nat.add(Nat.add(U32.to_nat(base),
                Nat.mul(U32.to_nat(U32.from_nat(c)), 3n)), 2n),
              Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n),
              FT.FT.pow2(d), ecell, hrbc)
          +hw : {PS.tri_at(PS.vset3(m,
                U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                U32.from_nat(c))
                 == PS.tri_at(m, base, U32.from_nat(c)) : PS.Tri} =
            PS.tri_at_vset3_hi(d, m,
              U32.add(base, U32.mul(U32.from_nat(kn), 3)), base,
              U32.from_nat(c), y, p, Nat.add(U32.to_nat(base),
                Nat.mul(kn, 3n)), hd, hlt, hd30, hzb, hB, hkb, hkjc, hp,
              hkmc2, hrbc0, hsep)
          +etris : {PS.tris(m, base, 1n+c)
                    == PS.snoc(PS.tris(m, base, c),
                         PS.tri_at(m, base, U32.from_nat(c)))
                    : +List<PS.Tri>} = {==}
          +hu : {PS.upd(kn, y, PS.tris(m, base, 1n+c))
                 == PS.snoc(PS.upd(kn, y, PS.tris(m, base, c)),
                      PS.tri_at(m, base, U32.from_nat(c)))
                 : +List<PS.Tri>} =
            Equal.trans(+List<PS.Tri>, PS.upd(kn, y, PS.tris(m, base, 1n+c)),
              PS.upd(kn, y, PS.snoc(PS.tris(m, base, c),
                PS.tri_at(m, base, U32.from_nat(c)))),
              PS.snoc(PS.upd(kn, y, PS.tris(m, base, c)),
                PS.tri_at(m, base, U32.from_nat(c))),
              Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
                z => PS.upd(kn, y, z), PS.tris(m, base, 1n+c),
                PS.snoc(PS.tris(m, base, c),
                  PS.tri_at(m, base, U32.from_nat(c))), etris),
              PS.upd_snoc_lt(PS.tris(m, base, c),
                PS.tri_at(m, base, U32.from_nat(c)), kn, y, hlenc))
          +e1 : {PS.tris(PS.vset3(m,
                  U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, 1n+c)
                 == PS.snoc(PS.tris(PS.vset3(m,
                      U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                      c),
                      PS.tri_at(PS.vset3(m,
                        U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                        U32.from_nat(c)))
                 : +List<PS.Tri>} = {==}
          +e2 : {PS.snoc(PS.tris(PS.vset3(m,
                        U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                        c),
                      PS.tri_at(PS.vset3(m,
                        U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                        U32.from_nat(c)))
                 == PS.snoc(PS.upd(kn, y, PS.tris(m, base, c)),
                      PS.tri_at(PS.vset3(m,
                        U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                        U32.from_nat(c)))
                 : +List<PS.Tri>} =
            Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
              z => PS.snoc(z, PS.tri_at(PS.vset3(m,
                  U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                  U32.from_nat(c))),
              PS.tris(PS.vset3(m,
                U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, c),
              PS.upd(kn, y, PS.tris(m, base, c)), ih)
          +e3 : {PS.snoc(PS.upd(kn, y, PS.tris(m, base, c)),
                        PS.tri_at(PS.vset3(m,
                          U32.add(base, U32.mul(U32.from_nat(kn), 3)), y),
                          base, U32.from_nat(c)))
                 == PS.snoc(PS.upd(kn, y, PS.tris(m, base, c)),
                      PS.tri_at(m, base, U32.from_nat(c)))
                 : +List<PS.Tri>} =
            Equal.cong(PS.Tri, +List<PS.Tri>,
              z => PS.snoc(PS.upd(kn, y, PS.tris(m, base, c)), z),
              PS.tri_at(PS.vset3(m,
                U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                U32.from_nat(c)),
              PS.tri_at(m, base, U32.from_nat(c)), hw)
          Equal.trans(+List<PS.Tri>,
            PS.tris(PS.vset3(m,
              U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, 1n+c),
            PS.snoc(PS.tris(PS.vset3(m,
                U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, c),
              PS.tri_at(PS.vset3(m,
                U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                U32.from_nat(c))),
            PS.upd(kn, y, PS.tris(m, base, 1n+c)),
            e1,
            Equal.trans(+List<PS.Tri>,
              PS.snoc(PS.tris(PS.vset3(m,
                  U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, c),
                PS.tri_at(PS.vset3(m,
                  U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                  U32.from_nat(c))),
              PS.snoc(PS.upd(kn, y, PS.tris(m, base, c)),
                PS.tri_at(m, base, U32.from_nat(c))),
              PS.upd(kn, y, PS.tris(m, base, 1n+c)),
              Equal.trans(+List<PS.Tri>,
                PS.snoc(PS.tris(PS.vset3(m,
                    U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, c),
                  PS.tri_at(PS.vset3(m,
                    U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                    U32.from_nat(c))),
                PS.snoc(PS.upd(kn, y, PS.tris(m, base, c)),
                  PS.tri_at(PS.vset3(m,
                    U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                    U32.from_nat(c))),
                PS.snoc(PS.upd(kn, y, PS.tris(m, base, c)),
                  PS.tri_at(m, base, U32.from_nat(c))), e2, e3),
              Equal.sym(+List<PS.Tri>,
                PS.upd(kn, y, PS.tris(m, base, 1n+c)),
                PS.snoc(PS.upd(kn, y, PS.tris(m, base, c)),
                  PS.tri_at(m, base, U32.from_nat(c))), hu)))
        case EQ{}:
          +ekn : {kn == c : Nat} = PS.neq_val(kn, c, EQ{}, hq, {==})
          +hdp : {Nat.is_lt(p, 32n) == True{} : Bool} = PS.p_lt32(p, hp)
          +hcp : {Nat.is_lt(c, FT.FT.pow2(p)) == True{} : Bool} =
            PS.lt_succ_r(c, FT.FT.pow2(p), hcnt)
          +h3c : {Nat.is_le(Nat.mul(c, 3n), FT.FT.pow2(d)) == True{} : Bool} =
            NatProof.Nat.is_le_trans(Nat.mul(c, 3n), Nat.mul(1n+c, 3n),
              FT.FT.pow2(d),
              CB.CB.is_le_mul_l(c, 1n+c, 3n,
                NatProof.Nat.is_le_of_lt(c, 1n+c,
                  NatProof.Nat.is_lt_succ_self(c))), h3d)
          +hbc : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)),
              FT.FT.pow2(d)) == True{} : Bool} =
            NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)),
              Nat.add(U32.to_nat(base), Nat.mul(1n+c, 3n)), FT.FT.pow2(d),
              NatProof.Nat.is_le_add_l(Nat.mul(c, 3n), Nat.mul(1n+c, 3n),
                U32.to_nat(base),
                CB.CB.is_le_mul_l(c, 1n+c, 3n,
                  NatProof.Nat.is_le_of_lt(c, 1n+c,
                    NatProof.Nat.is_lt_succ_self(c)))), hbd)
          +hle : {Nat.is_le(c, kn) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_le(c, kn), Nat.is_le(c, c), True{},
              Equal.cong(Nat, Bool, z => Nat.is_le(c, z), kn, c, ekn),
              NatProof.Nat.is_le_refl(c))
          +hfar : {PS.tris(PS.vset3(m,
                U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, c)
                 == PS.tris(m, base, c) : +List<PS.Tri>} =
            PS.tris_vset3_far(d, m, base, kn, y, c, hd, hlt, hd30, hzb, p, hp,
              hcp, h3c, hbc, hle, hknp, hk3, hkb)
          +hknv : {U32.to_nat(U32.from_nat(kn)) == kn : Nat} =
            FT.FT.u32_to_nat_from_nat(p, kn, hdp, hknp)
          +hkjkn : {Nat.is_lt(U32.to_nat(U32.from_nat(kn)), FT.FT.pow2(p))
                   == True{} : Bool} =
            PS.lt_eq_l(U32.to_nat(U32.from_nat(kn)), kn, FT.FT.pow2(p),
              hknv, hknp)
          +hk32 : {Nat.is_lt(Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n),
              FT.FT.pow2(d)) == True{} : Bool} =
            PS.lt_eq_l(Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n),
              Nat.mul(kn, 3n), FT.FT.pow2(d),
              Equal.cong(Nat, Nat, z => Nat.mul(z, 3n),
                U32.to_nat(U32.from_nat(kn)), kn, hknv), hk3)
          +hB : {U32.to_nat(U32.add(base, U32.mul(U32.from_nat(kn), 3)))
                 == Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)) : Nat} =
            Equal.trans(Nat,
              U32.to_nat(U32.add(base, U32.mul(U32.from_nat(kn), 3))),
              Nat.add(U32.to_nat(base),
                Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n)),
              Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)),
              PS.slot_val(d, base, U32.from_nat(kn), p, hlt, hd30, hzb, hkjkn,
                hp, hk32),
              Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(base), z),
                Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n), Nat.mul(kn, 3n),
                Equal.cong(Nat, Nat, z => Nat.mul(z, 3n),
                  U32.to_nat(U32.from_nat(kn)), kn, hknv)))
          +hAb : {Nat.is_lt(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)),
              FT.FT.pow2(d)) == True{} : Bool} =
            NatProof.Nat.is_le_lt_trans(
              Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)),
              Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
              FT.FT.pow2(d),
              CB.CB.is_le_add_self_r(
                Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n), hkb)
          +hB1b : {Nat.is_lt(Nat.add(1n, Nat.add(U32.to_nat(base),
                Nat.mul(kn, 3n))), FT.FT.pow2(d)) == True{} : Bool} =
            PS.lt_eq_l(Nat.add(1n, Nat.add(U32.to_nat(base),
                Nat.mul(kn, 3n))),
              Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 1n),
              FT.FT.pow2(d),
              NatProof.NatPrf.add_comm(1n,
                Nat.add(U32.to_nat(base), Nat.mul(kn, 3n))),
              NatProof.Nat.is_lt_le_trans(
                Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 1n),
                Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
                FT.FT.pow2(d),
                FT.FT.nat_lt_add_l(1n, 2n,
                  Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), {==}),
                NatProof.Nat.is_le_of_lt(
                  Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
                  FT.FT.pow2(d), hkb)))
          +hB2b : {Nat.is_lt(Nat.add(1n, Nat.add(1n, Nat.add(U32.to_nat(base),
                Nat.mul(kn, 3n)))), FT.FT.pow2(d)) == True{} : Bool} =
            PS.lt_eq_l(Nat.add(1n, Nat.add(1n, Nat.add(U32.to_nat(base),
                Nat.mul(kn, 3n)))),
              Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
              FT.FT.pow2(d),
              Equal.sym(Nat,
                Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
                Nat.add(1n, Nat.add(1n, Nat.add(U32.to_nat(base),
                  Nat.mul(kn, 3n)))),
                Equal.trans(Nat,
                  Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
                  Nat.add(1n, Nat.add(Nat.add(U32.to_nat(base),
                    Nat.mul(kn, 3n)), 1n)),
                  Nat.add(1n, Nat.add(1n, Nat.add(U32.to_nat(base),
                    Nat.mul(kn, 3n)))),
                  NatProof.NatPrf.add_succ(
                    Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 1n),
                  Equal.cong(Nat, Nat, z => Nat.add(1n, z),
                    Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 1n),
                    Nat.add(1n, Nat.add(U32.to_nat(base), Nat.mul(kn, 3n))),
                    NatProof.NatPrf.add_comm(
                      Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 1n)))),
              hkb)
          +hzd0 : {Arr.Arr.u32_zero_from(d,
              U32.add(base, U32.mul(U32.from_nat(kn), 3))) == True{} : Bool} =
            PS.zf_val(d, U32.add(base, U32.mul(U32.from_nat(kn), 3)),
              Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), hlt, hB, hAb)
          +hzd1 : {Arr.Arr.u32_zero_from(d,
              U32.inc(U32.add(base, U32.mul(U32.from_nat(kn), 3))))
              == True{} : Bool} =
            PS.zf_val(d,
              U32.inc(U32.add(base, U32.mul(U32.from_nat(kn), 3))),
              Nat.add(1n, Nat.add(U32.to_nat(base), Nat.mul(kn, 3n))), hlt,
              PS.slot_inc(d, U32.add(base, U32.mul(U32.from_nat(kn), 3)),
                Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), hlt, hzd0, hB),
              hB1b)
          +hzd2 : {Arr.Arr.u32_zero_from(d,
              U32.inc(U32.inc(U32.add(base, U32.mul(U32.from_nat(kn), 3)))))
              == True{} : Bool} =
            PS.zf_val(d,
              U32.inc(U32.inc(U32.add(base, U32.mul(U32.from_nat(kn), 3)))),
              Nat.add(1n, Nat.add(1n, Nat.add(U32.to_nat(base),
                Nat.mul(kn, 3n)))), hlt,
              PS.slot_inc(d,
                U32.inc(U32.add(base, U32.mul(U32.from_nat(kn), 3))),
                Nat.add(1n, Nat.add(U32.to_nat(base), Nat.mul(kn, 3n))), hlt,
                hzd1,
                PS.slot_inc(d,
                  U32.add(base, U32.mul(U32.from_nat(kn), 3)),
                  Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), hlt, hzd0, hB)),
              hB2b)
          +hlt30i : {U32.is_lt(U32.add(base, U32.mul(U32.from_nat(kn), 3)),
              1073741824) == True{} : Bool} =
            PS.u32_lt30_of_nat(d,
              U32.add(base, U32.mul(U32.from_nat(kn), 3)), hd30, hlt,
              PS.lt_eq_l(U32.to_nat(U32.add(base,
                  U32.mul(U32.from_nat(kn), 3))),
                Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), FT.FT.pow2(d), hB,
                hAb))
          +hlt31i : {U32.is_lt(U32.add(base, U32.mul(U32.from_nat(kn), 3)),
              2147483648) == True{} : Bool} =
            GL.GL.lt31_of_lt30(U32.add(base, U32.mul(U32.from_nat(kn), 3)),
              hlt30i)
          +hzi : {Arr.Arr.u32_zero_from(31n,
              U32.add(base, U32.mul(U32.from_nat(kn), 3))) == True{} : Bool} =
            TW.TW.zf_of_lt(U32.add(base, U32.mul(U32.from_nat(kn), 3)),
              hlt31i)
          +hzi1 : {Arr.Arr.u32_zero_from(31n,
              U32.inc(U32.add(base, U32.mul(U32.from_nat(kn), 3))))
              == True{} : Bool} =
            TW.TW.zf_of_lt(
              U32.inc(U32.add(base, U32.mul(U32.from_nat(kn), 3))),
              GL.GL.lt31_of_lt30(
                U32.inc(U32.add(base, U32.mul(U32.from_nat(kn), 3))),
                PS.u32_lt30_of_nat(d,
                  U32.inc(U32.add(base, U32.mul(U32.from_nat(kn), 3))),
                  hd30, hlt,
                  PS.lt_eq_l(U32.to_nat(U32.inc(U32.add(base,
                        U32.mul(U32.from_nat(kn), 3)))),
                    Nat.add(1n, Nat.add(U32.to_nat(base), Nat.mul(kn, 3n))),
                    FT.FT.pow2(d),
                    PS.slot_inc(d,
                      U32.add(base, U32.mul(U32.from_nat(kn), 3)),
                      Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), hlt, hzd0,
                      hB),
                    hB1b))))
          +hi : {U32.add(base, U32.mul(U32.from_nat(c), 3))
                 == U32.add(base, U32.mul(U32.from_nat(kn), 3)) : U32} =
            Equal.cong(U32, U32, z => U32.add(base, z),
              U32.mul(U32.from_nat(c), 3), U32.mul(U32.from_nat(kn), 3),
              Equal.cong(U32, U32, z => U32.mul(z, 3), U32.from_nat(c),
                U32.from_nat(kn),
                Equal.sym(U32, U32.from_nat(kn), U32.from_nat(c),
                  Equal.cong(Nat, U32, z => U32.from_nat(z), kn, c, ekn))))
          +hsame : {PS.tri_at(PS.vset3(m,
                U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                U32.from_nat(c)) == y : PS.Tri} =
            PS.tri_at_vset3_same(d, m,
              U32.add(base, U32.mul(U32.from_nat(kn), 3)), base,
              U32.from_nat(c), y, hd, hlt, hzi, hzi1, hzd0, hzd1, hzd2, hi)
          +etris : {PS.tris(m, base, 1n+c)
                    == PS.snoc(PS.tris(m, base, c),
                         PS.tri_at(m, base, U32.from_nat(c)))
                    : +List<PS.Tri>} = {==}
          +hupd : {PS.upd(kn, y, PS.tris(m, base, 1n+c))
                   == PS.snoc(PS.tris(m, base, c), y) : +List<PS.Tri>} =
            Equal.trans(+List<PS.Tri>,
              PS.upd(kn, y, PS.tris(m, base, 1n+c)),
              PS.upd(c, y, PS.tris(m, base, 1n+c)),
              PS.snoc(PS.tris(m, base, c), y),
              Equal.cong(Nat, +List<PS.Tri>,
                z => PS.upd(z, y, PS.tris(m, base, 1n+c)), kn, c, ekn),
              Equal.trans(+List<PS.Tri>,
                PS.upd(c, y, PS.tris(m, base, 1n+c)),
                PS.upd(PS.len(PS.tris(m, base, c)), y, PS.tris(m, base, 1n+c)),
                PS.snoc(PS.tris(m, base, c), y),
                Equal.cong(Nat, +List<PS.Tri>,
                  z => PS.upd(z, y, PS.tris(m, base, 1n+c)), c,
                  PS.len(PS.tris(m, base, c)),
                  Equal.sym(Nat, PS.len(PS.tris(m, base, c)), c,
                    PS.tris_len(m, base, c))),
                Equal.trans(+List<PS.Tri>,
                  PS.upd(PS.len(PS.tris(m, base, c)), y,
                    PS.tris(m, base, 1n+c)),
                  PS.upd(PS.len(PS.tris(m, base, c)), y,
                    PS.snoc(PS.tris(m, base, c),
                      PS.tri_at(m, base, U32.from_nat(c)))),
                  PS.snoc(PS.tris(m, base, c), y),
                  Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
                    z => PS.upd(PS.len(PS.tris(m, base, c)), y, z),
                    PS.tris(m, base, 1n+c),
                    PS.snoc(PS.tris(m, base, c),
                      PS.tri_at(m, base, U32.from_nat(c))), etris),
                  PS.upd_snoc_end(PS.tris(m, base, c),
                    PS.tri_at(m, base, U32.from_nat(c)), y))))
          +e1 : {PS.tris(PS.vset3(m,
                  U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, 1n+c)
                 == PS.snoc(PS.tris(PS.vset3(m,
                      U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                      c),
                      PS.tri_at(PS.vset3(m,
                        U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                        U32.from_nat(c)))
                 : +List<PS.Tri>} = {==}
          +e2 : {PS.snoc(PS.tris(PS.vset3(m,
                        U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                        c),
                      PS.tri_at(PS.vset3(m,
                        U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                        U32.from_nat(c)))
                 == PS.snoc(PS.tris(m, base, c),
                      PS.tri_at(PS.vset3(m,
                        U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                        U32.from_nat(c)))
                 : +List<PS.Tri>} =
            Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
              z => PS.snoc(z, PS.tri_at(PS.vset3(m,
                  U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                  U32.from_nat(c))),
              PS.tris(PS.vset3(m,
                U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, c),
              PS.tris(m, base, c), hfar)
          +e3 : {PS.snoc(PS.tris(m, base, c),
                        PS.tri_at(PS.vset3(m,
                          U32.add(base, U32.mul(U32.from_nat(kn), 3)), y),
                          base, U32.from_nat(c)))
                 == PS.snoc(PS.tris(m, base, c), y) : +List<PS.Tri>} =
            Equal.cong(PS.Tri, +List<PS.Tri>,
              z => PS.snoc(PS.tris(m, base, c), z),
              PS.tri_at(PS.vset3(m,
                U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                U32.from_nat(c)), y, hsame)
          Equal.trans(+List<PS.Tri>,
            PS.tris(PS.vset3(m,
              U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, 1n+c),
            PS.snoc(PS.tris(PS.vset3(m,
                U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, c),
              PS.tri_at(PS.vset3(m,
                U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                U32.from_nat(c))),
            PS.upd(kn, y, PS.tris(m, base, 1n+c)),
            e1,
            Equal.trans(+List<PS.Tri>,
              PS.snoc(PS.tris(PS.vset3(m,
                  U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, c),
                PS.tri_at(PS.vset3(m,
                  U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                  U32.from_nat(c))),
              PS.snoc(PS.tris(m, base, c), y),
              PS.upd(kn, y, PS.tris(m, base, 1n+c)),
              Equal.trans(+List<PS.Tri>,
                PS.snoc(PS.tris(PS.vset3(m,
                    U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, c),
                  PS.tri_at(PS.vset3(m,
                    U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                    U32.from_nat(c))),
                PS.snoc(PS.tris(m, base, c),
                  PS.tri_at(PS.vset3(m,
                    U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
                    U32.from_nat(c))),
                PS.snoc(PS.tris(m, base, c), y), e2, e3),
              Equal.sym(+List<PS.Tri>,
                PS.upd(kn, y, PS.tris(m, base, 1n+c)),
                PS.snoc(PS.tris(m, base, c), y), hupd)))
        case GT{}:
          +hgt : {Nat.is_lt(c, kn) == True{} : Bool} =
            PS.nlt_val(c, kn, LT{},
              Equal.trans(Cmp, Nat.cmp(c, kn),
                PS.cswap(Nat.cmp(kn, c)), LT{}, PS.ncmp_swap(kn, c),
                Equal.cong(Cmp, Cmp, PS.cswap, Nat.cmp(kn, c), GT{}, hq)),
              {==})
          +hknle : {Nat.is_le(kn, c) == True{} : Bool} =
            NatProof.Nat.is_le_of_lt_succ(kn, c, hkn)
          Empty.absurd(
            {PS.tris(PS.vset3(m,
                U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base, 1n+c)
             == PS.upd(kn, y, PS.tris(m, base, 1n+c)) : +List<PS.Tri>},
            PS.lt_le_absurd(c, kn, hgt, hknle))

# The slot write on the tuple list, with the comparison hidden.
def PS.tris_vset3_at(+d: Nat, +m: EV.EV.Tr, +base: U32, +kn: Nat, +y: PS.Tri,
    +cnt: Nat,
    +hd: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +p: Nat,
    +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hcnt: {Nat.is_lt(cnt, FT.FT.pow2(p)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(cnt, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(cnt, 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +hkn: {Nat.is_lt(kn, cnt) == True{} : Bool},
    +hknp: {Nat.is_lt(kn, FT.FT.pow2(p)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(kn, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool}) ->
  {PS.tris(PS.vset3(m, U32.add(base, U32.mul(U32.from_nat(kn), 3)), y), base,
    cnt)
   == PS.upd(kn, y, PS.tris(m, base, cnt)) : +List<PS.Tri>}:
  PS.tris_vset3_at_go(d, m, base, kn, y, cnt,
    Nat.cmp(kn, NatProof.NatPrf.pred(cnt)), {==}, hd, hlt, hd30, hzb, p, hp,
    hcnt, h3d, hbd, hkn, hknp, hk3, hkb)

# ---------------------------------------------------------------------------
# A slot of the tuple list
# ---------------------------------------------------------------------------
#
# The loops read and write slots by index. The facts below identify a slot of
# the buffer with its position in `PS.tris` and describe the list after a
# write: the tuple at slot j below the length is the j-th tuple of the list.

# The tuple at a position below the length of the list.
def PS.nth_tris_go(+m: EV.EV.Tr, +base: U32, +c: Nat, +j: Nat, q: Cmp,
    +hq: {Nat.cmp(j, NatProof.NatPrf.pred(c)) == q : Cmp},
    +hj: {Nat.is_lt(j, c) == True{} : Bool}) ->
  {PS.nth(j, PS.tris(m, base, c))
   == PS.tri_at(m, base, U32.from_nat(j)) : PS.Tri}:
  match c:
    case 0n:
      Empty.absurd(
        {PS.nth(j, PS.tris(m, base, 0n))
         == PS.tri_at(m, base, U32.from_nat(j)) : PS.Tri},
        PS.lt_zero(j, hj))
    case 1n++c2:
      match q:
        case LT{}:
          +hjc : {Nat.is_lt(j, c2) == True{} : Bool} =
            PS.nlt_val(j, c2, LT{}, hq, {==})
          +hlenc : {Nat.is_lt(j, PS.len(PS.tris(m, base, c2))) == True{}
                   : Bool} =
            PS.lt_eq_r(j, c2, PS.len(PS.tris(m, base, c2)),
              Equal.sym(Nat, PS.len(PS.tris(m, base, c2)), c2,
                PS.tris_len(m, base, c2)), hjc)
          +ih : {PS.nth(j, PS.tris(m, base, c2))
                 == PS.tri_at(m, base, U32.from_nat(j)) : PS.Tri} =
            PS.nth_tris_go(m, base, c2, j,
              Nat.cmp(j, NatProof.NatPrf.pred(c2)), {==}, hjc)
          Equal.trans(PS.Tri, PS.nth(j, PS.tris(m, base, 1n+c2)),
            PS.nth(j, PS.tris(m, base, c2)),
            PS.tri_at(m, base, U32.from_nat(j)),
            Equal.trans(PS.Tri, PS.nth(j, PS.tris(m, base, 1n+c2)),
              PS.nth(j, PS.snoc(PS.tris(m, base, c2),
                PS.tri_at(m, base, U32.from_nat(c2)))),
              PS.nth(j, PS.tris(m, base, c2)), {==},
              PS.nth_snoc_lt(PS.tris(m, base, c2),
                PS.tri_at(m, base, U32.from_nat(c2)), j, hlenc)),
            ih)
        case EQ{}:
          +ejc : {j == c2 : Nat} = PS.neq_val(j, c2, EQ{}, hq, {==})
          +esym : {U32.from_nat(c2) == U32.from_nat(j) : U32} =
            Equal.cong(Nat, U32, z => U32.from_nat(z), c2, j,
              Equal.sym(Nat, j, c2, ejc))
          +etl : {PS.len(PS.tris(m, base, c2)) == c2 : Nat} =
            PS.tris_len(m, base, c2)
          Equal.trans(PS.Tri, PS.nth(j, PS.tris(m, base, 1n+c2)),
            PS.tri_at(m, base, U32.from_nat(c2)),
            PS.tri_at(m, base, U32.from_nat(j)),
            Equal.trans(PS.Tri, PS.nth(j, PS.tris(m, base, 1n+c2)),
              PS.nth(c2, PS.tris(m, base, 1n+c2)),
              PS.tri_at(m, base, U32.from_nat(c2)),
              Equal.cong(Nat, PS.Tri,
                z => PS.nth(z, PS.tris(m, base, 1n+c2)), j, c2, ejc),
              Equal.trans(PS.Tri, PS.nth(c2, PS.tris(m, base, 1n+c2)),
                PS.nth(c2, PS.snoc(PS.tris(m, base, c2),
                  PS.tri_at(m, base, U32.from_nat(c2)))),
                PS.tri_at(m, base, U32.from_nat(c2)), {==},
                Equal.trans(PS.Tri,
                  PS.nth(c2, PS.snoc(PS.tris(m, base, c2),
                    PS.tri_at(m, base, U32.from_nat(c2)))),
                  PS.nth(PS.len(PS.tris(m, base, c2)),
                    PS.snoc(PS.tris(m, base, c2),
                      PS.tri_at(m, base, U32.from_nat(c2)))),
                  PS.tri_at(m, base, U32.from_nat(c2)),
                  Equal.cong(Nat, PS.Tri,
                    z => PS.nth(z, PS.snoc(PS.tris(m, base, c2),
                      PS.tri_at(m, base, U32.from_nat(c2)))),
                    c2, PS.len(PS.tris(m, base, c2)),
                    Equal.sym(Nat, PS.len(PS.tris(m, base, c2)), c2, etl)),
                  PS.nth_snoc_end(PS.tris(m, base, c2),
                    PS.tri_at(m, base, U32.from_nat(c2)))))),
            Equal.cong(U32, PS.Tri, u => PS.tri_at(m, base, u),
              U32.from_nat(c2), U32.from_nat(j), esym))
        case GT{}:
          +hgt : {Nat.is_lt(c2, j) == True{} : Bool} =
            PS.nlt_val(c2, j, LT{},
              Equal.trans(Cmp, Nat.cmp(c2, j),
                PS.cswap(Nat.cmp(j, c2)), LT{}, PS.ncmp_swap(j, c2),
                Equal.cong(Cmp, Cmp, PS.cswap, Nat.cmp(j, c2), GT{}, hq)),
              {==})
          +hjle : {Nat.is_le(j, c2) == True{} : Bool} =
            NatProof.Nat.is_le_of_lt_succ(j, c2, hj)
          Empty.absurd(
            {PS.nth(j, PS.tris(m, base, 1n+c2))
             == PS.tri_at(m, base, U32.from_nat(j)) : PS.Tri},
            PS.lt_le_absurd(c2, j, hgt, hjle))

# The tuple at slot j is the tuple at position j of the list.
def PS.nth_tris(+m: EV.EV.Tr, +base: U32, +c: Nat, +j: Nat,
    +hj: {Nat.is_lt(j, c) == True{} : Bool}) ->
  {PS.nth(j, PS.tris(m, base, c))
   == PS.tri_at(m, base, U32.from_nat(j)) : PS.Tri}:
  PS.nth_tris_go(m, base, c, j, Nat.cmp(j, NatProof.NatPrf.pred(c)), {==}, hj)

# The suffix of a list starts with the tuple at the cut.
def PS.drp_cons(+j: Nat, xs: +List<PS.Tri>,
    +hj: {Nat.is_lt(j, PS.len(xs)) == True{} : Bool}) ->
  {PS.drp(j, xs) == PS.nth(j, xs) <> PS.drp(1n+j, xs) : +List<PS.Tri>}:
  match j xs:
    case 0n Nil{}:
      Empty.absurd({PS.drp(0n, Nil{}) == PS.nth(0n, Nil{}) <> PS.drp(1n, Nil{})
                    : +List<PS.Tri>}, PS.lt_zero(0n, hj))
    case 0n Con{+h, +t}:
      {==}
    case 1n++jp Nil{}:
      Empty.absurd({PS.drp(1n+jp, Nil{})
                    == PS.nth(1n+jp, Nil{}) <> PS.drp(1n+(1n+jp), Nil{})
                    : +List<PS.Tri>}, PS.lt_zero(1n+jp, hj))
    case 1n++jp Con{+h, +t}:
      PS.drp_cons(jp, t, hj)

# Appending one tuple is the same as appending a one-element list.
def PS.app_one(xs: +List<PS.Tri>, +x: PS.Tri) ->
  {PS.app(xs, x <> Nil{}) == PS.snoc(xs, x) : +List<PS.Tri>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => h <> z,
        PS.app(t, x <> Nil{}), PS.snoc(t, x), PS.app_one(t, x))

# Appending one tuple keeps a bound on the list.
def PS.le_all_snoc(xs: +List<PS.Tri>, +x: PS.Tri, +key: PS.Tri,
    +h: {PS.le_all(key, xs) == True{} : Bool},
    +hx: {PS.le(x, key) == True{} : Bool}) ->
  {PS.le_all(key, PS.snoc(xs, x)) == True{} : Bool}:
  match xs:
    case Nil{}:
      Logic.Proof.and_intro(PS.le(x, key), True{}, hx, {==})
    case Con{+h2, +t}:
      Logic.Proof.and_intro(PS.le(h2, key),
        PS.le_all(key, PS.snoc(t, x)),
        Logic.Proof.and_true_l(PS.le(h2, key), PS.le_all(key, t), h),
        PS.le_all_snoc(t, x, key, Logic.Proof.and_true_r(PS.le(h2, key),
          PS.le_all(key, t), h), hx))

# A bound at the tuple before a cut, together with sortedness, bounds the
# prefix up to the cut: this is what the insertion knows when it stops.
def PS.le_all_tak_succ(+j: Nat, +xs: +List<PS.Tri>, +key: PS.Tri,
    +hs: {PS.Sorted(xs) == True{} : Bool},
    +hj: {Nat.is_lt(j, PS.len(xs)) == True{} : Bool},
    +hle: {PS.le(PS.nth(j, xs), key) == True{} : Bool}) ->
  {PS.le_all(key, PS.tak(1n+j, xs)) == True{} : Bool}:
  +hbelow : {PS.le_all(PS.nth(j, xs), PS.tak(j, xs)) == True{} : Bool} =
    PS.sorted_le_all_tak(j, xs, hs, hj)
  +hmono : {PS.le_all(key, PS.tak(j, xs)) == True{} : Bool} =
    PS.le_all_mono(j, xs, PS.nth(j, xs), key, hle, hbelow)
  +e1 : {PS.tak(1n+j, xs) == PS.snoc(PS.tak(j, xs), PS.nth(j, xs))
          : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>,
      PS.tak(1n+j, xs),
      PS.app(PS.tak(j, xs), PS.nth(j, xs) <> Nil{}),
      PS.snoc(PS.tak(j, xs), PS.nth(j, xs)),
      PS.tak_snoc(j, xs, hj), PS.app_one(PS.tak(j, xs), PS.nth(j, xs)))
  Equal.trans(Bool, PS.le_all(key, PS.tak(1n+j, xs)),
    PS.le_all(key, PS.snoc(PS.tak(j, xs), PS.nth(j, xs))), True{},
    Equal.cong(+List<PS.Tri>, Bool, z => PS.le_all(key, z),
      PS.tak(1n+j, xs), PS.snoc(PS.tak(j, xs), PS.nth(j, xs)), e1),
    PS.le_all_snoc(PS.tak(j, xs), PS.nth(j, xs), key, hmono, hle))

# ---------------------------------------------------------------------------
# The last write of the insertion
# ---------------------------------------------------------------------------
#
# Phase 5 writes the key into the slot the loop stopped at. The list before the
# write is the original prefix with the key's slot duplicated; the bounds the
# loop carries say that every tuple before the slot is at most the key and
# every tuple from the slot on is greater, so the write is the insertion.

def PS.ins_write5(+d: Nat, +m: EV.EV.Tr, +base: U32, +j: Nat, +kn: Nat,
    +y: PS.Tri, +key: PS.Tri, +xs: +List<PS.Tri>,
    +hd: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +p: Nat,
    +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +h1j: {Nat.is_lt(1n+j, FT.FT.pow2(p)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +hkn: {Nat.is_lt(kn, 1n+j) == True{} : Bool},
    +hknp: {Nat.is_lt(kn, FT.FT.pow2(p)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(kn, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hcontent: {PS.tris(m, base, 1n+j)
                == PS.app(PS.tak(kn, xs), y <> PS.drp(kn, xs))
                : +List<PS.Tri>},
    +hg: {PS.gt_all(key, PS.drp(kn, xs)) == True{} : Bool},
    +hl: {PS.le_all(key, PS.tak(kn, xs)) == True{} : Bool},
    +hlen: {PS.len(xs) == j : Nat}) ->
  {PS.tris(PS.vset3(m, U32.add(base, U32.mul(U32.from_nat(kn), 3)), key),
     base, 1n+j)
   == PS.ins(key, xs) : +List<PS.Tri>}:
  +hklen : {Nat.is_le(kn, PS.len(xs)) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(kn, j, PS.len(xs),
      Equal.sym(Nat, PS.len(xs), j, hlen),
      NatProof.Nat.is_le_of_lt_succ(kn, j, hkn))
  +eupd : {PS.tris(PS.vset3(m, U32.add(base, U32.mul(U32.from_nat(kn), 3)),
        key), base, 1n+j)
           == PS.upd(kn, key, PS.tris(m, base, 1n+j)) : +List<PS.Tri>} =
    PS.tris_vset3_at(d, m, base, kn, key, 1n+j, hd, hlt, hd30, hzb, p, hp,
      h1j, h3d, hbd, hkn, hknp, hk3, hkb)
  +eu2 : {PS.upd(kn, key, PS.tris(m, base, 1n+j))
          == PS.upd(kn, key, PS.app(PS.tak(kn, xs),
               y <> PS.drp(kn, xs))) : +List<PS.Tri>} =
    Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => PS.upd(kn, key, z),
      PS.tris(m, base, 1n+j),
      PS.app(PS.tak(kn, xs), y <> PS.drp(kn, xs)), hcontent)
  +eu3 : {PS.upd(kn, key, PS.app(PS.tak(kn, xs), y <> PS.drp(kn, xs)))
          == PS.app(PS.tak(kn, xs), key <> PS.drp(kn, xs))
          : +List<PS.Tri>} =
    PS.upd_at(kn, xs, y, key, hklen)
  +eins : {PS.ins(key, xs)
           == PS.app(PS.tak(kn, xs), key <> PS.drp(kn, xs))
           : +List<PS.Tri>} =
    PS.ins_at(xs, key, kn, PS.gt_hd(xs, key), {==}, hl, hg)
  Equal.trans(+List<PS.Tri>,
    PS.tris(PS.vset3(m, U32.add(base, U32.mul(U32.from_nat(kn), 3)), key),
      base, 1n+j),
    PS.upd(kn, key, PS.tris(m, base, 1n+j)),
    PS.ins(key, xs), eupd,
    Equal.trans(+List<PS.Tri>,
      PS.upd(kn, key, PS.tris(m, base, 1n+j)),
      PS.app(PS.tak(kn, xs), key <> PS.drp(kn, xs)),
      PS.ins(key, xs),
      Equal.trans(+List<PS.Tri>,
        PS.upd(kn, key, PS.tris(m, base, 1n+j)),
        PS.upd(kn, key, PS.app(PS.tak(kn, xs), y <> PS.drp(kn, xs))),
        PS.app(PS.tak(kn, xs), key <> PS.drp(kn, xs)), eu2, eu3),
      Equal.sym(+List<PS.Tri>, PS.ins(key, xs),
        PS.app(PS.tak(kn, xs), key <> PS.drp(kn, xs)), eins)))

# ---------------------------------------------------------------------------
# The loop's slot indexes and reads
# ---------------------------------------------------------------------------
#
# The insertion walks one slot left at a time with `U32.sub(k, 1)`. When the
# counter is the successor of `c`, that part is `c`, and a read of a slot is a
# read of the list's tuple at that position.

# The predecessor of a successor.
def PS.sub_one_from_nat(+c: Nat) ->
  {U32.sub(U32.from_nat(1n+c), 1) == U32.from_nat(c) : U32}:
  WC.WC.inc_sub_one(U32.from_nat(c))

# The same when the counter is a named cell.
def PS.sub_one_of(+k: U32, +c: Nat,
    +ek: {k == U32.from_nat(1n+c) : U32}) ->
  {U32.sub(k, 1) == U32.from_nat(c) : U32}:
  Equal.trans(U32, U32.sub(k, 1), U32.sub(U32.from_nat(1n+c), 1),
    U32.from_nat(c),
    Equal.cong(U32, U32, z => U32.sub(z, 1), k, U32.from_nat(1n+c), ek),
    PS.sub_one_from_nat(c))

# The slot of the predecessor is the slot of `c`.
def PS.slot_pred(+base: U32, +c: Nat) ->
  {U32.add(base, U32.mul(U32.sub(U32.from_nat(1n+c), 1), 3))
   == U32.add(base, U32.mul(U32.from_nat(c), 3)) : U32}:
  Equal.cong(U32, U32, u => U32.add(base, U32.mul(u, 3)),
    U32.sub(U32.from_nat(1n+c), 1), U32.from_nat(c), PS.sub_one_from_nat(c))

# The first cell of a slot is the lower bound of the tuple at its position.
def PS.read_lb(+m: EV.EV.Tr, +base: U32, c: Nat, +j: Nat,
    +hj: {Nat.is_lt(j, c) == True{} : Bool}) ->
  {EV.EV.vget(m, U32.add(base, U32.mul(U32.from_nat(j), 3)))
   == PS.lb(PS.nth(j, PS.tris(m, base, c))) : U32}:
  Equal.trans(U32,
    EV.EV.vget(m, U32.add(base, U32.mul(U32.from_nat(j), 3))),
    PS.lb(PS.tri_at(m, base, U32.from_nat(j))),
    PS.lb(PS.nth(j, PS.tris(m, base, c))), {==},
    Equal.sym(U32, PS.lb(PS.nth(j, PS.tris(m, base, c))),
      PS.lb(PS.tri_at(m, base, U32.from_nat(j))),
      Equal.cong(PS.Tri, U32, PS.lb,
        PS.nth(j, PS.tris(m, base, c)),
        PS.tri_at(m, base, U32.from_nat(j)), PS.nth_tris(m, base, c, j, hj))))

# The second cell of a slot is the expected value of its tuple.
def PS.read_xp(+m: EV.EV.Tr, +base: U32, c: Nat, +j: Nat,
    +hj: {Nat.is_lt(j, c) == True{} : Bool}) ->
  {EV.EV.vget(m, U32.add(U32.add(base, U32.mul(U32.from_nat(j), 3)), 1))
   == PS.xp(PS.nth(j, PS.tris(m, base, c))) : U32}:
  Equal.trans(U32,
    EV.EV.vget(m, U32.add(U32.add(base, U32.mul(U32.from_nat(j), 3)), 1)),
    PS.xp(PS.tri_at(m, base, U32.from_nat(j))),
    PS.xp(PS.nth(j, PS.tris(m, base, c))), {==},
    Equal.sym(U32, PS.xp(PS.nth(j, PS.tris(m, base, c))),
      PS.xp(PS.tri_at(m, base, U32.from_nat(j))),
      Equal.cong(PS.Tri, U32, PS.xp,
        PS.nth(j, PS.tris(m, base, c)),
        PS.tri_at(m, base, U32.from_nat(j)), PS.nth_tris(m, base, c, j, hj))))

# The third cell of a slot is the guess index of its tuple.
def PS.read_gi(+m: EV.EV.Tr, +base: U32, c: Nat, +j: Nat,
    +hj: {Nat.is_lt(j, c) == True{} : Bool}) ->
  {EV.EV.vget(m, U32.add(U32.add(base, U32.mul(U32.from_nat(j), 3)), 2))
   == PS.gi(PS.nth(j, PS.tris(m, base, c))) : U32}:
  Equal.trans(U32,
    EV.EV.vget(m, U32.add(U32.add(base, U32.mul(U32.from_nat(j), 3)), 2)),
    PS.gi(PS.tri_at(m, base, U32.from_nat(j))),
    PS.gi(PS.nth(j, PS.tris(m, base, c))), {==},
    Equal.sym(U32, PS.gi(PS.nth(j, PS.tris(m, base, c))),
      PS.gi(PS.tri_at(m, base, U32.from_nat(j))),
      Equal.cong(PS.Tri, U32, PS.gi,
        PS.nth(j, PS.tris(m, base, c)),
        PS.tri_at(m, base, U32.from_nat(j)), PS.nth_tris(m, base, c, j, hj))))

# The tuple before the key's slot, in the split form of the loop's content.
def PS.nth_prev_content(+c: Nat, +xs: +List<PS.Tri>, +y: PS.Tri,
    +hlen: {Nat.is_le(1n+c, PS.len(xs)) == True{} : Bool}) ->
  {PS.nth(c, PS.app(PS.tak(1n+c, xs), y <> PS.drp(1n+c, xs)))
   == PS.nth(c, xs) : PS.Tri}:
  +etl : {PS.len(PS.tak(1n+c, xs)) == 1n+c : Nat} =
    PS.len_tak(1n+c, xs, hlen)
  +hlt : {Nat.is_lt(c, PS.len(PS.tak(1n+c, xs))) == True{} : Bool} =
    PS.lt_eq_r(c, 1n+c, PS.len(PS.tak(1n+c, xs)),
      Equal.sym(Nat, PS.len(PS.tak(1n+c, xs)), 1n+c, etl),
      NatProof.Nat.is_lt_succ_self(c))
  Equal.trans(PS.Tri,
    PS.nth(c, PS.app(PS.tak(1n+c, xs), y <> PS.drp(1n+c, xs))),
    PS.nth(c, PS.tak(1n+c, xs)), PS.nth(c, xs),
    PS.nth_app_lt(PS.tak(1n+c, xs), y <> PS.drp(1n+c, xs), c, hlt),
    PS.nth_tak(1n+c, c, xs, NatProof.Nat.is_lt_succ_self(c)))

# Appending one tuple and then appending a list.
def PS.app_snoc(xs: +List<PS.Tri>, +x: PS.Tri, ys: +List<PS.Tri>) ->
  {PS.app(PS.snoc(xs, x), ys) == PS.app(xs, x <> ys) : +List<PS.Tri>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => h <> z,
        PS.app(PS.snoc(t, x), ys), PS.app(t, x <> ys), PS.app_snoc(t, x, ys))

# A shift to the left: replacing the hole at the key's slot by the tuple before
# it duplicates that tuple one position to the left, which is exactly the split
# form the loop moves to.
def PS.upd_shift(+c: Nat, +xs: +List<PS.Tri>, +y: PS.Tri, +prev: PS.Tri,
    +hp: {prev == PS.nth(c, xs) : PS.Tri},
    +hle: {Nat.is_le(1n+c, PS.len(xs)) == True{} : Bool}) ->
  {PS.upd(1n+c, prev, PS.app(PS.tak(1n+c, xs), y <> PS.drp(1n+c, xs)))
   == PS.app(PS.tak(c, xs), prev <> PS.drp(c, xs)) : +List<PS.Tri>}:
  +hc : {Nat.is_lt(c, PS.len(xs)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(c, 1n+c, PS.len(xs),
      NatProof.Nat.is_lt_succ_self(c), hle)
  +eupd : {PS.upd(1n+c, prev, PS.app(PS.tak(1n+c, xs), y <> PS.drp(1n+c, xs)))
           == PS.app(PS.tak(1n+c, xs), prev <> PS.drp(1n+c, xs))
           : +List<PS.Tri>} =
    PS.upd_at(1n+c, xs, y, prev, hle)
  +eapp : {PS.tak(1n+c, xs) == PS.snoc(PS.tak(c, xs), PS.nth(c, xs))
           : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>, PS.tak(1n+c, xs),
      PS.app(PS.tak(c, xs), PS.nth(c, xs) <> Nil{}),
      PS.snoc(PS.tak(c, xs), PS.nth(c, xs)),
      PS.tak_snoc(c, xs, hc), PS.app_one(PS.tak(c, xs), PS.nth(c, xs)))
  +eA : {PS.tak(1n+c, xs) == PS.snoc(PS.tak(c, xs), prev)
         : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>, PS.tak(1n+c, xs),
      PS.snoc(PS.tak(c, xs), PS.nth(c, xs)),
      PS.snoc(PS.tak(c, xs), prev), eapp,
      Equal.cong(PS.Tri, +List<PS.Tri>,
        z => PS.snoc(PS.tak(c, xs), z), PS.nth(c, xs), prev,
        Equal.sym(PS.Tri, prev, PS.nth(c, xs), hp)))
  +edrp : {PS.drp(c, xs) == PS.nth(c, xs) <> PS.drp(1n+c, xs)
           : +List<PS.Tri>} =
    PS.drp_cons(c, xs, hc)
  +eB : {PS.drp(c, xs) == prev <> PS.drp(1n+c, xs) : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>, PS.drp(c, xs),
      PS.nth(c, xs) <> PS.drp(1n+c, xs), prev <> PS.drp(1n+c, xs), edrp,
      Equal.cong(PS.Tri, +List<PS.Tri>, z => z <> PS.drp(1n+c, xs),
        PS.nth(c, xs), prev, Equal.sym(PS.Tri, prev, PS.nth(c, xs), hp)))
  +eL : {PS.upd(1n+c, prev,
        PS.app(PS.tak(1n+c, xs), y <> PS.drp(1n+c, xs)))
         == PS.app(PS.tak(c, xs),
              prev <> (prev <> PS.drp(1n+c, xs))) : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>,
      PS.upd(1n+c, prev, PS.app(PS.tak(1n+c, xs), y <> PS.drp(1n+c, xs))),
      PS.app(PS.tak(1n+c, xs), prev <> PS.drp(1n+c, xs)),
      PS.app(PS.tak(c, xs), prev <> (prev <> PS.drp(1n+c, xs))),
      eupd,
      Equal.trans(+List<PS.Tri>,
        PS.app(PS.tak(1n+c, xs), prev <> PS.drp(1n+c, xs)),
        PS.app(PS.snoc(PS.tak(c, xs), prev), prev <> PS.drp(1n+c, xs)),
        PS.app(PS.tak(c, xs), prev <> (prev <> PS.drp(1n+c, xs))),
        Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
          z => PS.app(z, prev <> PS.drp(1n+c, xs)),
          PS.tak(1n+c, xs), PS.snoc(PS.tak(c, xs), prev), eA),
        PS.app_snoc(PS.tak(c, xs), prev, prev <> PS.drp(1n+c, xs))))
  +eR : {PS.app(PS.tak(c, xs), prev <> PS.drp(c, xs))
         == PS.app(PS.tak(c, xs), prev <> (prev <> PS.drp(1n+c, xs)))
         : +List<PS.Tri>} =
    Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
      z => PS.app(PS.tak(c, xs), prev <> z), PS.drp(c, xs),
      prev <> PS.drp(1n+c, xs), eB)
  Equal.trans(+List<PS.Tri>,
    PS.upd(1n+c, prev, PS.app(PS.tak(1n+c, xs), y <> PS.drp(1n+c, xs))),
    PS.app(PS.tak(c, xs), prev <> (prev <> PS.drp(1n+c, xs))),
    PS.app(PS.tak(c, xs), prev <> PS.drp(c, xs)),
    eL, Equal.sym(+List<PS.Tri>,
      PS.app(PS.tak(c, xs), prev <> PS.drp(c, xs)),
      PS.app(PS.tak(c, xs), prev <> (prev <> PS.drp(1n+c, xs))), eR))

# ---------------------------------------------------------------------------
# The insertion's fuel and result
# ---------------------------------------------------------------------------
#
# The run lemma below is an induction on the number of remaining steps. The
# result it produces is the tuple list of the buffer after the insertion and
# the frame at one outside cell `x`; the cell is a parameter, so the frame is a
# plain equality of U32s that the induction can use repeatedly.

# The three cells of a tuple fit in `d` bits.
def PS.zf3d(+d: Nat, x: PS.Tri) -> Bool:
  match x:
    case T{p, e, g}:
      Bool.and(Arr.Arr.u32_zero_from(d, p),
        Bool.and(Arr.Arr.u32_zero_from(d, e), Arr.Arr.u32_zero_from(d, g)))

# Every tuple of the list fits in `d` bits.
def PS.zfall(+d: Nat, xs: +List<PS.Tri>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.and(PS.zf3d(d, h), PS.zfall(d, t))

# The three cells of a tuple with a bit bound fit in `d` bits.
def PS.zf3_lb(+d: Nat, +x: PS.Tri,
    +hz: {PS.zf3d(d, x) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, PS.lb(x)) == True{} : Bool}:
  match x:
    case T{p, e, g}:
      Logic.Proof.and_true_l(Arr.Arr.u32_zero_from(d, p),
        Bool.and(Arr.Arr.u32_zero_from(d, e), Arr.Arr.u32_zero_from(d, g)), hz)

def PS.zf3_xp(+d: Nat, +x: PS.Tri,
    +hz: {PS.zf3d(d, x) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, PS.xp(x)) == True{} : Bool}:
  match x:
    case T{p, e, g}:
      Logic.Proof.and_true_l(Arr.Arr.u32_zero_from(d, e),
        Arr.Arr.u32_zero_from(d, g),
        Logic.Proof.and_true_r(Arr.Arr.u32_zero_from(d, p),
          Bool.and(Arr.Arr.u32_zero_from(d, e), Arr.Arr.u32_zero_from(d, g)), hz))

def PS.zf3_gi(+d: Nat, +x: PS.Tri,
    +hz: {PS.zf3d(d, x) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, PS.gi(x)) == True{} : Bool}:
  match x:
    case T{p, e, g}:
      Logic.Proof.and_true_r(Arr.Arr.u32_zero_from(d, e),
        Arr.Arr.u32_zero_from(d, g),
        Logic.Proof.and_true_r(Arr.Arr.u32_zero_from(d, p),
          Bool.and(Arr.Arr.u32_zero_from(d, e), Arr.Arr.u32_zero_from(d, g)), hz))

# A tuple of a list all of whose tuples fit in `d` bits fits in `d` bits.
def PS.zfall_nth(+d: Nat, +ys: +List<PS.Tri>, i: Nat,
    +hz: {PS.zfall(d, ys) == True{} : Bool},
    +hi: {Nat.is_lt(i, PS.len(ys)) == True{} : Bool}) ->
  {PS.zf3d(d, PS.nth(i, ys)) == True{} : Bool}:
  match ys i:
    case Nil{} _:
      Empty.absurd({PS.zf3d(d, PS.nth(i, Nil{})) == True{} : Bool},
        PS.lt_zero(i, hi))
    case Con{+h, +t} 0n:
      Logic.Proof.and_true_l(PS.zf3d(d, h), PS.zfall(d, t), hz)
    case Con{+h, +t} 1n++ip:
      PS.zfall_nth(d, t, ip,
        Logic.Proof.and_true_r(PS.zf3d(d, h), PS.zfall(d, t), hz), hi)

# The cells of a tuple below `2^30` are below `2^31`, the bound the code's
# `tgt` needs.
def PS.lt31_lb(+d: Nat, +x: PS.Tri,
    +hz: {PS.zf3d(d, x) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool}) ->
  {U32.is_lt(PS.lb(x), 2147483648) == True{} : Bool}:
  GL.GL.lt31_of_lt30(PS.lb(x), PS.lt30_zf(d, PS.lb(x), hd30, hd, PS.zf3_lb(d, x, hz)))

def PS.lt31_xp(+d: Nat, +x: PS.Tri,
    +hz: {PS.zf3d(d, x) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool}) ->
  {U32.is_lt(PS.xp(x), 2147483648) == True{} : Bool}:
  GL.GL.lt31_of_lt30(PS.xp(x), PS.lt30_zf(d, PS.xp(x), hd30, hd, PS.zf3_xp(d, x, hz)))

def PS.lt31_gi(+d: Nat, +x: PS.Tri,
    +hz: {PS.zf3d(d, x) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool}) ->
  {U32.is_lt(PS.gi(x), 2147483648) == True{} : Bool}:
  GL.GL.lt31_of_lt30(PS.gi(x), PS.lt30_zf(d, PS.gi(x), hd30, hd, PS.zf3_gi(d, x, hz)))

# A cell outside the tuple region of `cnt` tuples at `base`.
def PS.outside(+x: U32, +base: U32, cnt: Nat) -> Bool:
  Bool.or(Nat.is_lt(U32.to_nat(x), U32.to_nat(base)),
    Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(cnt, 3n)), U32.to_nat(x)))

# The result of the insertion: the tuple list of the first `1+j` tuples is the
# pure insertion, the outside cell `x` is unchanged, the tuple of the slot
# after those tuples is the one the run started from, and the view keeps the
# depth it started with (a turn of the sort loop writes the buffer, so the
# depth fact has to come out of the run).
def PS.InsRes(+d: Nat, +j: Nat, +xs: +List<PS.Tri>, +klb: U32, +kex: U32,
    +kg: U32, +base: U32, +x: U32, +m0: EV.EV.Tr, r: Array<U32>) -> Type:
  {PS.tris(EV.EV.view(r), base, 1n+j) == PS.ins(T{klb, kex, kg}, xs)
   : +List<PS.Tri>} &
  {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m0, x) : U32} &
  {PS.tri_at(EV.EV.view(r), base, U32.from_nat(1n+j))
   == PS.tri_at(m0, base, U32.from_nat(1n+j)) : PS.Tri} &
  EV.EV.TDepth(d, EV.EV.view(r))

# ---------------------------------------------------------------------------
# The three cells of one slot
# ---------------------------------------------------------------------------
#
# A write addresses the three cells of a slot. The facts below turn the bit
# bound of the slot's first cell into the bounds of all three cells.

# `B < B + 2`.
def PS.lt_add2(+B: Nat) -> {Nat.is_lt(B, Nat.add(B, 2n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(B, Nat.add(B, 2n)),
    Nat.is_lt(Nat.add(B, 0n), Nat.add(B, 2n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(B, 2n)), B, Nat.add(B, 0n),
      Equal.sym(Nat, Nat.add(B, 0n), B, NatProof.NatPrf.add_zero(B))),
    FT.FT.nat_lt_add_l(0n, 2n, B, {==}))

# The first cell.
def PS.slot0_zf(+d: Nat, +i: U32, +B: Nat,
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +ei: {U32.to_nat(i) == B : Nat},
    +hwb: {Nat.is_lt(Nat.add(B, 2n), FT.FT.pow2(d)) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, i) == True{} : Bool}:
  +hb : {Nat.is_lt(B, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(B, Nat.add(B, 2n), FT.FT.pow2(d),
      PS.lt_add2(B), NatProof.Nat.is_le_of_lt(Nat.add(B, 2n), FT.FT.pow2(d), hwb))
  PS.zf_val(d, i, B, hlt, ei, hb)

# The next cell of the slot.
def PS.slot1_nat(+d: Nat, +i: U32, +B: Nat,
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hz0: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +ei: {U32.to_nat(i) == B : Nat}) ->
  {U32.to_nat(U32.inc(i)) == Nat.add(1n, B) : Nat}:
  PS.slot_inc(d, i, B, hlt, hz0, ei)

def PS.slot1_zf(+d: Nat, +i: U32, +B: Nat,
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hz0: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +ei: {U32.to_nat(i) == B : Nat},
    +hwb: {Nat.is_lt(Nat.add(B, 2n), FT.FT.pow2(d)) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, U32.inc(i)) == True{} : Bool}:
  +e1 : {U32.to_nat(U32.inc(i)) == Nat.add(1n, B) : Nat} =
    PS.slot1_nat(d, i, B, hlt, hz0, ei)
  +hb : {Nat.is_lt(Nat.add(1n, B), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(1n, B), Nat.add(B, 2n), FT.FT.pow2(d),
      Equal.trans(Bool, Nat.is_lt(Nat.add(1n, B), Nat.add(B, 2n)),
        Nat.is_lt(Nat.add(B, 1n), Nat.add(B, 2n)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(B, 2n)),
          Nat.add(1n, B), Nat.add(B, 1n), NatProof.NatPrf.add_comm(1n, B)),
        FT.FT.nat_lt_add_l(1n, 2n, B, {==})),
      NatProof.Nat.is_le_of_lt(Nat.add(B, 2n), FT.FT.pow2(d), hwb))
  PS.zf_val(d, U32.inc(i), Nat.add(1n, B), hlt, e1, hb)

# The third cell of the slot.
def PS.slot2_nat(+d: Nat, +i: U32, +B: Nat,
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hz0: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +ei: {U32.to_nat(i) == B : Nat}) ->
  {U32.to_nat(U32.inc(U32.inc(i))) == Nat.add(B, 2n) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.inc(U32.inc(i))),
    U32.to_nat(U32.add(i, 2)), Nat.add(B, 2n),
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.inc(U32.inc(i)),
      U32.add(i, 2), Equal.sym(U32, U32.add(i, 2), U32.inc(U32.inc(i)),
        PS.add_two(i))),
    PS.slot_add2(d, i, B, hlt, hd30, hz0, ei))

def PS.slot2_zf(+d: Nat, +i: U32, +B: Nat,
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hz0: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +ei: {U32.to_nat(i) == B : Nat},
    +hwb: {Nat.is_lt(Nat.add(B, 2n), FT.FT.pow2(d)) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(d, U32.inc(U32.inc(i))) == True{} : Bool}:
  +e2 : {U32.to_nat(U32.inc(U32.inc(i))) == Nat.add(B, 2n) : Nat} =
    PS.slot2_nat(d, i, B, hlt, hd30, hz0, ei)
  PS.zf_val(d, U32.inc(U32.inc(i)), Nat.add(B, 2n), hlt, e2, hwb)

# The slot value `base + 3kn` on the Nat side.
def PS.dst_nat(+d: Nat, +base: U32, +kn: Nat, +p: Nat,
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hknp: {Nat.is_lt(kn, FT.FT.pow2(p)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(kn, 3n), FT.FT.pow2(d)) == True{} : Bool}) ->
  {U32.to_nat(U32.add(base, U32.mul(U32.from_nat(kn), 3)))
   == Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)) : Nat}:
  +hdp : {Nat.is_lt(p, 32n) == True{} : Bool} = PS.p_lt32(p, hp)
  +ekn : {U32.to_nat(U32.from_nat(kn)) == kn : Nat} =
    FT.FT.u32_to_nat_from_nat(p, kn, hdp, hknp)
  +hj : {Nat.is_lt(U32.to_nat(U32.from_nat(kn)), FT.FT.pow2(p))
         == True{} : Bool} =
    PS.lt_eq_l(U32.to_nat(U32.from_nat(kn)), kn, FT.FT.pow2(p), ekn, hknp)
  +hm : {Nat.is_lt(Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n), FT.FT.pow2(d))
         == True{} : Bool} =
    PS.lt_eq_l(Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n), Nat.mul(kn, 3n),
      FT.FT.pow2(d),
      Equal.cong(Nat, Nat, z => Nat.mul(z, 3n), U32.to_nat(U32.from_nat(kn)),
        kn, ekn), hk3)
  Equal.trans(Nat, U32.to_nat(U32.add(base, U32.mul(U32.from_nat(kn), 3))),
    Nat.add(U32.to_nat(base), Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n)),
    Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)),
    PS.slot_val(d, base, U32.from_nat(kn), p, hlt, hd30, hzb, hj, hp, hm),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(base), z),
      Nat.mul(U32.to_nat(U32.from_nat(kn)), 3n), Nat.mul(kn, 3n),
      Equal.cong(Nat, Nat, z => Nat.mul(z, 3n), U32.to_nat(U32.from_nat(kn)),
        kn, ekn)))

# A cell below the region is not any of the three cells of a slot inside it.
def PS.out_ne_lo(+d: Nat, +base: U32, +i: U32, +B: Nat, +bn: Nat, +x: U32,
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hz0: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +ei: {U32.to_nat(i) == B : Nat},
    +ebn: {U32.to_nat(base) == bn : Nat},
    +hlo: {Nat.is_lt(U32.to_nat(x), U32.to_nat(base)) == True{} : Bool},
    +hBge: {Nat.is_le(bn, B) == True{} : Bool},
    +hB2: {Nat.is_lt(B, Nat.add(B, 2n)) == True{} : Bool},
    +hB1: {Nat.is_lt(Nat.add(1n, B), Nat.add(B, 2n)) == True{} : Bool},
    +e1: {U32.to_nat(U32.inc(i)) == Nat.add(1n, B) : Nat},
    +e2: {U32.to_nat(U32.inc(U32.inc(i))) == Nat.add(B, 2n) : Nat}) ->
  {U32.is_eq(i, x) == False{} : Bool} &
  ({U32.is_eq(U32.inc(i), x) == False{} : Bool} &
   {U32.is_eq(U32.inc(U32.inc(i)), x) == False{} : Bool}):
  +hxb : {Nat.is_lt(U32.to_nat(x), bn) == True{} : Bool} =
    PS.lt_eq_r(U32.to_nat(x), U32.to_nat(base), bn, ebn, hlo)
  +hx0 : {Nat.is_lt(U32.to_nat(x), B) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(x), bn, B, hxb, hBge)
  +hx1 : {Nat.is_lt(U32.to_nat(x), Nat.add(1n, B)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(x), B, Nat.add(1n, B), hx0,
      NatProof.Nat.is_le_add_self_l(1n, B))
  +hx2 : {Nat.is_lt(U32.to_nat(x), Nat.add(B, 2n)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(x), B, Nat.add(B, 2n), hx0,
      NatProof.Nat.is_le_of_lt(B, Nat.add(B, 2n), hB2))
  (GL.GL.ne_idx_sym(i, x,
     PS.lt_eq_r(U32.to_nat(x), B, U32.to_nat(i),
       Equal.sym(Nat, U32.to_nat(i), B, ei), hx0)),
   (GL.GL.ne_idx_sym(U32.inc(i), x,
      PS.lt_eq_r(U32.to_nat(x), Nat.add(1n, B), U32.to_nat(U32.inc(i)),
        Equal.sym(Nat, U32.to_nat(U32.inc(i)), Nat.add(1n, B), e1), hx1)),
    GL.GL.ne_idx_sym(U32.inc(U32.inc(i)), x,
      PS.lt_eq_r(U32.to_nat(x), Nat.add(B, 2n),
        U32.to_nat(U32.inc(U32.inc(i))),
        Equal.sym(Nat, U32.to_nat(U32.inc(U32.inc(i))), Nat.add(B, 2n), e2),
        hx2))))

# A cell above the region is not any of the three cells of a slot inside it.
def PS.out_ne_hi(+d: Nat, +base: U32, +i: U32, +B: Nat, +bn: Nat, +cnt: Nat, +kn: Nat,
    +x: U32,
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hz0: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +ei: {U32.to_nat(i) == B : Nat},
    +ebn: {U32.to_nat(base) == bn : Nat},
    +hhi: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(cnt, 3n)),
             U32.to_nat(x)) == True{} : Bool},
    +hsep: {Nat.is_lt(Nat.add(B, 2n), Nat.add(bn, Nat.mul(cnt, 3n)))
            == True{} : Bool},
    +hB2: {Nat.is_lt(B, Nat.add(B, 2n)) == True{} : Bool},
    +hB1: {Nat.is_lt(Nat.add(1n, B), Nat.add(B, 2n)) == True{} : Bool},
    +e1: {U32.to_nat(U32.inc(i)) == Nat.add(1n, B) : Nat},
    +e2: {U32.to_nat(U32.inc(U32.inc(i))) == Nat.add(B, 2n) : Nat}) ->
  {U32.is_eq(i, x) == False{} : Bool} &
  ({U32.is_eq(U32.inc(i), x) == False{} : Bool} &
   {U32.is_eq(U32.inc(U32.inc(i)), x) == False{} : Bool}):
  +hhiB : {Nat.is_le(Nat.add(bn, Nat.mul(cnt, 3n)), U32.to_nat(x))
           == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(U32.to_nat(x),
      Nat.add(U32.to_nat(base), Nat.mul(cnt, 3n)),
      Nat.add(bn, Nat.mul(cnt, 3n)),
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(cnt, 3n)), U32.to_nat(base),
        bn, ebn), hhi)
  +hbx : {Nat.is_lt(B, U32.to_nat(x)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(B, Nat.add(bn, Nat.mul(cnt, 3n)), U32.to_nat(x),
      NatProof.Nat.is_lt_le_trans(B, Nat.add(B, 2n),
        Nat.add(bn, Nat.mul(cnt, 3n)), hB2,
        NatProof.Nat.is_le_of_lt(Nat.add(B, 2n),
          Nat.add(bn, Nat.mul(cnt, 3n)), hsep)), hhiB)
  +h1x : {Nat.is_lt(Nat.add(1n, B), U32.to_nat(x)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(1n, B), Nat.add(bn, Nat.mul(cnt, 3n)),
      U32.to_nat(x),
      NatProof.Nat.is_lt_le_trans(Nat.add(1n, B), Nat.add(B, 2n),
        Nat.add(bn, Nat.mul(cnt, 3n)), hB1,
        NatProof.Nat.is_le_of_lt(Nat.add(B, 2n),
          Nat.add(bn, Nat.mul(cnt, 3n)), hsep)), hhiB)
  +h2x : {Nat.is_lt(Nat.add(B, 2n), U32.to_nat(x)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(B, 2n), Nat.add(bn, Nat.mul(cnt, 3n)),
      U32.to_nat(x), hsep, hhiB)
  (GL.GL.ne_idx(i, x,
     PS.lt_eq_l(U32.to_nat(i), B, U32.to_nat(x), ei, hbx)),
   (GL.GL.ne_idx(U32.inc(i), x,
      PS.lt_eq_l(U32.to_nat(U32.inc(i)), Nat.add(1n, B), U32.to_nat(x), e1,
        h1x)),
    GL.GL.ne_idx(U32.inc(U32.inc(i)), x,
      PS.lt_eq_l(U32.to_nat(U32.inc(U32.inc(i))), Nat.add(B, 2n),
        U32.to_nat(x), e2, h2x))))

# A cell outside the region cannot be one of the three cells of a slot inside
# it.
def PS.out_ne(+d: Nat, +base: U32, +cnt: Nat, +kn: Nat, +i: U32, +B: Nat,
    +bn: Nat, +x: U32,
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hz0: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +ei: {U32.to_nat(i) == B : Nat},
    +ebn: {U32.to_nat(base) == bn : Nat},
    +hkn: {Nat.is_lt(kn, cnt) == True{} : Bool},
    +hB: {B == Nat.add(bn, Nat.mul(kn, 3n)) : Nat},
    +hout: {PS.outside(x, base, cnt) == True{} : Bool}) ->
  {U32.is_eq(i, x) == False{} : Bool} &
  ({U32.is_eq(U32.inc(i), x) == False{} : Bool} &
   {U32.is_eq(U32.inc(U32.inc(i)), x) == False{} : Bool}):
  +e1 : {U32.to_nat(U32.inc(i)) == Nat.add(1n, B) : Nat} =
    PS.slot1_nat(d, i, B, hlt, hz0, ei)
  +e2 : {U32.to_nat(U32.inc(U32.inc(i))) == Nat.add(B, 2n) : Nat} =
    PS.slot2_nat(d, i, B, hlt, hd30, hz0, ei)
  +hBge : {Nat.is_le(bn, B) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(bn, B),
      Nat.is_le(bn, Nat.add(bn, Nat.mul(kn, 3n))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(bn, z), B,
        Nat.add(bn, Nat.mul(kn, 3n)), hB),
      FT.FT.nat_le_add_l(bn, Nat.mul(kn, 3n)))
  +hB2 : {Nat.is_lt(B, Nat.add(B, 2n)) == True{} : Bool} = PS.lt_add2(B)
  +hB1 : {Nat.is_lt(Nat.add(1n, B), Nat.add(B, 2n)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(Nat.add(1n, B), Nat.add(B, 2n)),
      Nat.is_lt(Nat.add(B, 1n), Nat.add(B, 2n)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(B, 2n)),
        Nat.add(1n, B), Nat.add(B, 1n), NatProof.NatPrf.add_comm(1n, B)),
      FT.FT.nat_lt_add_l(1n, 2n, B, {==}))
  +hsep0 : {Nat.is_lt(Nat.add(Nat.mul(kn, 3n), 2n), Nat.mul(cnt, 3n))
            == True{} : Bool} =
    PS.mul3_gap(kn, cnt, hkn)
  +hsep1 : {Nat.is_lt(Nat.add(bn, Nat.add(Nat.mul(kn, 3n), 2n)),
      Nat.add(bn, Nat.mul(cnt, 3n))) == True{} : Bool} =
    FT.FT.nat_lt_add_l(Nat.add(Nat.mul(kn, 3n), 2n), Nat.mul(cnt, 3n), bn,
      hsep0)
  +hsepB : {Nat.is_lt(Nat.add(Nat.add(bn, Nat.mul(kn, 3n)), 2n),
      Nat.add(bn, Nat.mul(cnt, 3n))) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(Nat.add(Nat.add(bn, Nat.mul(kn, 3n)), 2n),
        Nat.add(bn, Nat.mul(cnt, 3n))),
      Nat.is_lt(Nat.add(bn, Nat.add(Nat.mul(kn, 3n), 2n)),
        Nat.add(bn, Nat.mul(cnt, 3n))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(bn, Nat.mul(cnt, 3n))),
        Nat.add(Nat.add(bn, Nat.mul(kn, 3n)), 2n),
        Nat.add(bn, Nat.add(Nat.mul(kn, 3n), 2n)),
        NatProof.NatPrf.add_assoc(bn, Nat.mul(kn, 3n), 2n)),
      hsep1)
  +hsep : {Nat.is_lt(Nat.add(B, 2n), Nat.add(bn, Nat.mul(cnt, 3n)))
           == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(Nat.add(B, 2n), Nat.add(bn, Nat.mul(cnt, 3n))),
      Nat.is_lt(Nat.add(Nat.add(bn, Nat.mul(kn, 3n)), 2n),
        Nat.add(bn, Nat.mul(cnt, 3n))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(bn, Nat.mul(cnt, 3n))),
        Nat.add(B, 2n), Nat.add(Nat.add(bn, Nat.mul(kn, 3n)), 2n),
        Equal.cong(Nat, Nat, z => Nat.add(z, 2n), B,
          Nat.add(bn, Nat.mul(kn, 3n)), hB)),
      hsepB)
  PS.or_elim({U32.is_eq(i, x) == False{} : Bool} &
      ({U32.is_eq(U32.inc(i), x) == False{} : Bool} &
       {U32.is_eq(U32.inc(U32.inc(i)), x) == False{} : Bool}),
    Nat.is_lt(U32.to_nat(x), U32.to_nat(base)),
    Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(cnt, 3n)), U32.to_nat(x)),
    hout,
    hlo => PS.out_ne_lo(d, base, i, B, bn, x, hlt, hd30, hz0, ei, ebn, hlo, hBge,
      hB2, hB1, e1, e2),
    hhi => PS.out_ne_hi(d, base, i, B, bn, cnt, kn, x, hlt, hd30, hz0, ei, ebn,
      hhi, hsep, hB2, hB1, e1, e2))

# ---------------------------------------------------------------------------
# The insertion's last write
# ---------------------------------------------------------------------------
#
# Phase 5 writes the key into the slot the loop stopped at. The lemma below is
# the whole phase: three writes of the tuple's cells, the tuple list result of
# `PS.ins_write5` and the frame at one outside cell.

# The result type of the insertion, as a named type family over the array.
def PS.InsSigma(+d: Nat, +j: Nat, +xs: +List<PS.Tri>, +klb: U32, +kex: U32,
    +kg: U32, +base: U32, +x: U32, +m0: EV.EV.Tr) -> Type:
  Sigma<&1, &1, Array<U32>, r =>
    PS.InsRes(d, j, xs, klb, kex, kg, base, x, m0, r)>

# Write a whole tuple with three writes, handing back the view equality.
def PS.set3_use(-ResT: Type, a: Array<U32>, +i: U32, +y: PS.Tri,
    +m: EV.EV.Tr, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    k: @b: Array<U32> ->
       {EV.EV.view(b) == PS.vset3(m, i, y) : EV.EV.Tr} -> ResT) -> ResT:
  TW.TW.set_use(
    q => ResT,
    a, i, PS.lb(y), m, evm,
    b1 => e1 => ev1 =>
      TW.TW.set_use(
        q => ResT,
        b1, U32.inc(i), PS.xp(y), EV.EV.vset(m, i, PS.lb(y)), ev1,
        b2 => e2 => ev2 =>
          TW.TW.set_use(
            q => ResT,
            b2, U32.inc(U32.inc(i)), PS.gi(y),
            EV.EV.vset(EV.EV.vset(m, i, PS.lb(y)), U32.inc(i), PS.xp(y)), ev2,
            b3 => e3 => ev3 =>
              k(b3, Equal.trans(EV.EV.Tr, EV.EV.view(b3),
                EV.EV.vset(EV.EV.vset(EV.EV.vset(m, i, PS.lb(y)),
                  U32.inc(i), PS.xp(y)), U32.inc(U32.inc(i)), PS.gi(y)),
                PS.vset3(m, i, y), ev3, {==})))))

def PS.mkInsRes(+d: Nat, +j: Nat, +xs: +List<PS.Tri>, +klb: U32, +kex: U32,
    +kg: U32, +base: U32, +x: U32, +m0: EV.EV.Tr, r: Array<U32>,
    el: {PS.tris(EV.EV.view(r), base, 1n+j) == PS.ins(T{klb, kex, kg}, xs)
         : +List<PS.Tri>},
    ef: {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m0, x) : U32},
    et: {PS.tri_at(EV.EV.view(r), base, U32.from_nat(1n+j))
         == PS.tri_at(m0, base, U32.from_nat(1n+j)) : PS.Tri},
    ht: EV.EV.TDepth(d, EV.EV.view(r))) ->
  Sigma<&1, &1, Array<U32>, q =>
    PS.InsRes(d, j, xs, klb, kex, kg, base, x, m0, q)>:
  (r, (el, (ef, (et, ht))))

def PS.ins_p5(+d: Nat, +m: EV.EV.Tr, +hd: EV.EV.TDepth(d, m),
    a: Array<U32>, +ev: {EV.EV.view(a) == m : EV.EV.Tr}, +v: U32,
    +base: U32, +klb: U32, +kex: U32, +kg: U32,
    +x: U32, +m0: EV.EV.Tr, +fr: {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32},
    +j: Nat, +xs: +List<PS.Tri>, +ht: PS.Tri, +kn: Nat,
    +hlen: {PS.len(xs) == j : Nat},
    +hknj: {Nat.is_le(kn, j) == True{} : Bool},
    +hcontent: {PS.tris(m, base, 1n+j)
                == PS.app(PS.tak(kn, xs), ht <> PS.drp(kn, xs))
                : +List<PS.Tri>},
    +hg: {PS.gt_all(T{klb, kex, kg}, PS.drp(kn, xs)) == True{} : Bool},
    +hl: {PS.le_all(T{klb, kex, kg}, PS.tak(kn, xs)) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +p: Nat, +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hcnt: {Nat.is_lt(1n+j, FT.FT.pow2(p)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +h3n: {Nat.is_lt(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbn: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)), 2n),
                    FT.FT.pow2(d)) == True{} : Bool},
    +hknp: {Nat.is_lt(kn, FT.FT.pow2(p)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(kn, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hknx: {Nat.is_lt(kn, 1n+j) == True{} : Bool},
    +etf: {PS.tri_at(m, base, U32.from_nat(1n+j))
           == PS.tri_at(m0, base, U32.from_nat(1n+j)) : PS.Tri},
    +n0: {U32.is_eq(U32.add(base, U32.mul(U32.from_nat(kn), 3)), x) == False{}
         : Bool},
    +n1: {U32.is_eq(U32.inc(U32.add(base, U32.mul(U32.from_nat(kn), 3))), x)
          == False{} : Bool},
    +n2: {U32.is_eq(U32.inc(U32.inc(U32.add(base, U32.mul(U32.from_nat(kn), 3)))),
          x) == False{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    PS.InsRes(d, j, xs, klb, kex, kg, base, x, m0, r)>:
  +key : PS.Tri = T{klb, kex, kg}
  +dst : U32 = U32.add(base, U32.mul(U32.from_nat(kn), 3))
  +B : Nat = Nat.add(U32.to_nat(base), Nat.mul(kn, 3n))
  +ei : {U32.to_nat(dst) == B : Nat} =
    PS.dst_nat(d, base, kn, p, hlt, hd30, hzb, hp, hknp, hk3)
  +hz0 : {Arr.Arr.u32_zero_from(d, dst) == True{} : Bool} =
    PS.slot0_zf(d, dst, B, hlt, ei, hkb)
  +hz1 : {Arr.Arr.u32_zero_from(d, U32.inc(dst)) == True{} : Bool} =
    PS.slot1_zf(d, dst, B, hlt, hz0, ei, hkb)
  +hz2 : {Arr.Arr.u32_zero_from(d, U32.inc(U32.inc(dst))) == True{} : Bool} =
    PS.slot2_zf(d, dst, B, hlt, hd30, hz0, ei, hkb)
  +hknlt : {Nat.is_lt(kn, 1n+j) == True{} : Bool} =
    hknx
  PS.set3_use(PS.InsSigma(d, j, xs, klb, kex, kg, base, x, m0),
    a, dst, key, m, ev,
    b3 => evk =>
      +ekk : {EV.EV.view(b3) == PS.vset3(m, dst, key) : EV.EV.Tr} = evk
      +el : {PS.tris(PS.vset3(m, dst, key), base, 1n+j)
             == PS.ins(key, xs) : +List<PS.Tri>} =
        PS.ins_write5(d, m, base, j, kn, ht, key, xs, hd, hlt, hd30,
          hzb, p, hp, hcnt, h3d, hbd, hknlt, hknp, hk3, hkb, hcontent,
          hg, hl, hlen)
      +el2 : {PS.tris(EV.EV.view(b3), base, 1n+j)
              == PS.ins(key, xs) : +List<PS.Tri>} =
        Equal.trans(+List<PS.Tri>,
          PS.tris(EV.EV.view(b3), base, 1n+j),
          PS.tris(PS.vset3(m, dst, key), base, 1n+j), PS.ins(key, xs),
          Equal.cong(EV.EV.Tr, +List<PS.Tri>,
            z => PS.tris(z, base, 1n+j), EV.EV.view(b3),
            PS.vset3(m, dst, key), ekk), el)
      +nf : {EV.EV.vget(PS.vset3(m, dst, key), x) == EV.EV.vget(m, x) : U32} =
        PS.vset3_frame(d, m, dst, key, x, hd, hlt, hz0, hz1, hz2, hzx,
          n0, n1, n2)
      +ef : {EV.EV.vget(EV.EV.view(b3), x) == EV.EV.vget(m0, x) : U32} =
        Equal.trans(U32, EV.EV.vget(EV.EV.view(b3), x),
          EV.EV.vget(PS.vset3(m, dst, key), x), EV.EV.vget(m0, x),
          Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x),
            EV.EV.view(b3), PS.vset3(m, dst, key), ekk),
          Equal.trans(U32, EV.EV.vget(PS.vset3(m, dst, key), x),
            EV.EV.vget(m, x), EV.EV.vget(m0, x), nf, fr))
      +etf : {PS.tri_at(EV.EV.view(b3), base, U32.from_nat(1n+j))
              == PS.tri_at(m0, base, U32.from_nat(1n+j)) : PS.Tri} =
        Equal.trans(PS.Tri,
          PS.tri_at(EV.EV.view(b3), base, U32.from_nat(1n+j)),
          PS.tri_at(PS.vset3(m, dst, key), base, U32.from_nat(1n+j)),
          PS.tri_at(m0, base, U32.from_nat(1n+j)),
          Equal.cong(EV.EV.Tr, PS.Tri,
            z => PS.tri_at(z, base, U32.from_nat(1n+j)), EV.EV.view(b3),
            PS.vset3(m, dst, key), ekk),
          Equal.trans(PS.Tri,
            PS.tri_at(PS.vset3(m, dst, key), base, U32.from_nat(1n+j)),
            PS.tri_at(m, base, U32.from_nat(1n+j)),
            PS.tri_at(m0, base, U32.from_nat(1n+j)),
            PS.tf_hi(d, m, base, j, kn, dst, key, p, B, hd, hlt, hd30, hzb,
              hp, hcnt, h3n, hbn, hkb, ei, {==}, hknx),
            etf))
      +htf : EV.EV.TDepth(d, EV.EV.view(b3)) =
        %Equal.sym(EV.EV.Tr, EV.EV.view(b3), PS.vset3(m, dst, key), ekk)
          : EV.EV.TDepth(d, _)
        PS.vset3_depth(d, m, dst, key, hd)
      res = PS.mkInsRes(d, j, xs, klb, kex, kg, base, x, m0, b3, el2, ef,
        etf, htf)
      res)

# The result type of a read: the array pair together with the insertion result.
def PS.InsPR(+d: Nat, +j: Nat, +xs: +List<PS.Tri>, +klb: U32, +kex: U32,
    +kg: U32, +base: U32, +x: U32, +m0: EV.EV.Tr) ->
    (Array<U32> & U32) -> Type:
  q => PS.InsSigma(d, j, xs, klb, kex, kg, base, x, m0)

# A position below the written one is unchanged by `PS.upd`.
def PS.nth_upd_lt(k: Nat, xs: +List<PS.Tri>, +y: PS.Tri, i: Nat,
    +hi: {Nat.is_lt(i, k) == True{} : Bool}) ->
  {PS.nth(i, PS.upd(k, y, xs)) == PS.nth(i, xs) : PS.Tri}:
  match k xs:
    case 0n _:
      Empty.absurd({PS.nth(i, PS.upd(0n, y, xs)) == PS.nth(i, xs) : PS.Tri},
        PS.lt_zero(i, hi))
    case 1n++kp Nil{}:
      {==}
    case 1n++kp Con{+h, +t}:
      match i:
        case 0n:
          {==}
        case 1n++ip:
          PS.nth_upd_lt(kp, t, y, ip, hi)

# The bounds of the predecessor slot.
def PS.hknp_pred(+kp: Nat, +p: Nat,
    +h: {Nat.is_lt(1n+kp, FT.FT.pow2(p)) == True{} : Bool},
    +hd: {Nat.is_lt(p, 32n) == True{} : Bool}) ->
  {Nat.is_lt(kp, FT.FT.pow2(p)) == True{} : Bool}:
  NatProof.Nat.is_lt_le_trans(kp, 1n+kp, FT.FT.pow2(p),
    NatProof.Nat.is_lt_succ_self(kp),
    NatProof.Nat.is_le_of_lt(1n+kp, FT.FT.pow2(p), h))

def PS.hk3_pred(+kp: Nat, +d: Nat,
    +h: {Nat.is_lt(Nat.mul(1n+kp, 3n), FT.FT.pow2(d)) == True{} : Bool}) ->
  {Nat.is_lt(Nat.mul(kp, 3n), FT.FT.pow2(d)) == True{} : Bool}:
  NatProof.Nat.is_le_lt_trans(Nat.mul(kp, 3n), Nat.mul(1n+kp, 3n),
    FT.FT.pow2(d),
    CB.CB.is_le_mul_l(kp, 1n+kp, 3n,
      NatProof.Nat.is_le_of_lt(kp, 1n+kp,
        NatProof.Nat.is_lt_succ_self(kp))), h)

def PS.hkb_pred(+kp: Nat, +base: U32, +d: Nat,
    +h: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+kp, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kp, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool}:
  +hle : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kp, 3n)), 2n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+kp, 3n)), 2n))
          == True{} : Bool} =
    NatProof.Nat.is_le_add_r(Nat.add(U32.to_nat(base), Nat.mul(kp, 3n)),
      Nat.add(U32.to_nat(base), Nat.mul(1n+kp, 3n)), 2n,
      NatProof.Nat.is_le_add_l(Nat.mul(kp, 3n), Nat.mul(1n+kp, 3n),
        U32.to_nat(base),
        CB.CB.is_le_mul_l(kp, 1n+kp, 3n,
          NatProof.Nat.is_le_of_lt(kp, 1n+kp,
            NatProof.Nat.is_lt_succ_self(kp)))))
  NatProof.Nat.is_le_lt_trans(
    Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kp, 3n)), 2n),
    Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+kp, 3n)), 2n),
    FT.FT.pow2(d), hle, h)

# The fuel after four phases: the bound weakens to the predecessor.
def PS.hb_rec(+kp: Nat, +fuel: Nat,
    +h: {Nat.is_le(Nat.add(Nat.mul(1n+kp, 8n), 20n), fuel) == True{}
         : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(kp, 8n), 20n), fuel) == True{} : Bool}:
  +hle : {Nat.is_le(Nat.add(Nat.mul(kp, 8n), 20n),
      Nat.add(Nat.mul(1n+kp, 8n), 20n)) == True{} : Bool} =
    NatProof.Nat.is_le_add_r(Nat.mul(kp, 8n), Nat.mul(1n+kp, 8n), 20n,
      CB.CB.is_le_mul_l(kp, 1n+kp, 8n,
        NatProof.Nat.is_le_of_lt(kp, 1n+kp,
          NatProof.Nat.is_lt_succ_self(kp))))
  NatProof.Nat.is_le_trans(Nat.add(Nat.mul(kp, 8n), 20n),
    Nat.add(Nat.mul(1n+kp, 8n), 20n), fuel, hle, h)

# ---------------------------------------------------------------------------
# The insertion loop, by induction on the hole
# ---------------------------------------------------------------------------
#
# From phase 1 with `kn = 1+kp` the code reads the three cells of the tuple
# before the hole, compares it with the key and either shifts it right and
# recurses at `kp` or stops and writes the key. Fuel is passed as the amount
# left *after* the four phases, so the recursive call keeps the same fuel.


# ---------------------------------------------------------------------------
# The insertion loop as a phase machine
# ---------------------------------------------------------------------------
#
# `P.ins_go` picks its next phase arithmetically, so at a call site the phase
# is an arbitrary `U32` term and the checker cannot open the recursion. The
# proofs thread the phase as a small enumeration instead: `PS.ph` is the `U32`
# the code passes, and a known constructor lets `P.ins_go` reduce.

type PS.Ph is Data:
  P0{}
  P1{}
  P2{}
  P3{}
  P4{}
  P5{}

def PS.ph(p: PS.Ph) -> U32:
  match p:
    case P0{}:
      0
    case P1{}:
      1
    case P2{}:
      2
    case P3{}:
      3
    case P4{}:
      4
    case P5{}:
      5

# The fuel a run needs from a phase with `kn` slots still to walk: four phases
# per slot plus the shift itself, and an entry in the middle of a shift needs
# the rest of that shift. `PS.sneed(P0{}, kn)` is the `8*kn + 32` the code
# hands to a whole insertion.
def PS.sneed(p: PS.Ph, kn: Nat) -> Nat:
  match p:
    case P0{}:
      Nat.add(Nat.mul(kn, 8n), 32n)
    case P1{}:
      Nat.add(Nat.mul(kn, 8n), 31n)
    case P2{}:
      Nat.add(Nat.mul(kn, 8n), 30n)
    case P3{}:
      Nat.add(Nat.mul(kn, 8n), 29n)
    case P4{}:
      Nat.add(Nat.mul(kn, 8n), 28n)
    case P5{}:
      Nat.add(Nat.mul(kn, 8n), 27n)

# What a run of the phase machine hands back: the array is the code's, and the
# tuple list and the outside cell are the insertion's.
def PS.InsG(+fuel: Nat, +p: PS.Ph, +k: U32, +klb: U32, +kex: U32, +kg: U32,
    +base: U32, +plb: U32, +pex: U32, +pg: U32, -rp: Array<U32> & U32,
    r: Array<U32>, +j: Nat, +xs: +List<PS.Tri>, +x: U32,
    +m0: EV.EV.Tr, +d: Nat) -> Type:
  {r == P.ins_go(fuel, PS.ph(p), k, klb, kex, kg, base, plb, pex, pg, rp)
   : Array<U32>} &
  PS.InsRes(d, j, xs, klb, kex, kg, base, x, m0, r)

# The same statement over the array the run hands back.
def PS.GenS(+fuel: Nat, +p: PS.Ph, +k: U32, +klb: U32, +kex: U32, +kg: U32,
    +base: U32, +plb: U32, +pex: U32, +pg: U32, -rp: Array<U32> & U32,
    +j: Nat, +xs: +List<PS.Tri>, +x: U32, +m0: EV.EV.Tr, +d: Nat) -> Type:
  Sigma<&1, &1, Array<U32>, r =>
    PS.InsG(fuel, p, k, klb, kex, kg, base, plb, pex, pg, rp, r, j, xs, x,
      m0, d)>

# The slot before the key's, as a Nat: `kn - 1` with the zero saturating. It is
# a def so that a `kn` known to be a successor reduces to its predecessor.
def PS.kpred(kn: Nat) -> Nat:
  match kn:
    case 0n:
      0n
    case 1n+kp:
      kp

# The facts the loop carries at each phase: the array is the view `m`, the
# values the code read so far are the keys of the tuple before the hole, at the
# write the tuples before the hole are at most the key (derived there from the
# sorted list and the comparison that stopped the loop), and the tuple after
# the hole's region is still the one the run started from.
def PS.InsInv(p: PS.Ph, +kn: Nat, +xs: +List<PS.Tri>, +m: EV.EV.Tr,
    -a: Array<U32>, +v: U32, +plb: U32, +pex: U32, +pg: U32,
    +key: PS.Tri, +base: U32, +m0: EV.EV.Tr, +j: Nat) -> Data:
  match p:
    case P0{}:
      Arr.Arr.DPair<{EV.EV.view(a) == m : EV.EV.Tr},
        {PS.tri_at(m, base, U32.from_nat(1n+j))
         == PS.tri_at(m0, base, U32.from_nat(1n+j)) : PS.Tri}>
    case P1{}:
      Arr.Arr.DPair<{EV.EV.view(a) == m : EV.EV.Tr},
        Arr.Arr.DPair<{v == PS.lb(PS.nth(PS.kpred(kn), xs)) : U32},
          {PS.tri_at(m, base, U32.from_nat(1n+j))
         == PS.tri_at(m0, base, U32.from_nat(1n+j)) : PS.Tri}>>
    case P2{}:
      Arr.Arr.DPair<{EV.EV.view(a) == m : EV.EV.Tr},
        Arr.Arr.DPair<{plb == PS.lb(PS.nth(PS.kpred(kn), xs)) : U32},
          Arr.Arr.DPair<{v == PS.xp(PS.nth(PS.kpred(kn), xs)) : U32},
            {PS.tri_at(m, base, U32.from_nat(1n+j))
         == PS.tri_at(m0, base, U32.from_nat(1n+j)) : PS.Tri}>>>
    case P3{}:
      Arr.Arr.DPair<{EV.EV.view(a) == m : EV.EV.Tr},
        Arr.Arr.DPair<{plb == PS.lb(PS.nth(PS.kpred(kn), xs)) : U32},
          Arr.Arr.DPair<{pex == PS.xp(PS.nth(PS.kpred(kn), xs)) : U32},
            Arr.Arr.DPair<{v == PS.gi(PS.nth(PS.kpred(kn), xs)) : U32},
              {PS.tri_at(m, base, U32.from_nat(1n+j))
         == PS.tri_at(m0, base, U32.from_nat(1n+j)) : PS.Tri}>>>>
    case P4{}:
      Arr.Arr.DPair<{EV.EV.view(a) == m : EV.EV.Tr},
        Arr.Arr.DPair<{plb == PS.lb(PS.nth(PS.kpred(kn), xs)) : U32},
          Arr.Arr.DPair<{pex == PS.xp(PS.nth(PS.kpred(kn), xs)) : U32},
            Arr.Arr.DPair<{pg == PS.gi(PS.nth(PS.kpred(kn), xs)) : U32},
              {PS.tri_at(m, base, U32.from_nat(1n+j))
         == PS.tri_at(m0, base, U32.from_nat(1n+j)) : PS.Tri}>>>>
    case P5{}:
      Arr.Arr.DPair<{EV.EV.view(a) == m : EV.EV.Tr},
        Arr.Arr.DPair<{PS.le_all(key, PS.tak(kn, xs)) == True{} : Bool},
          {PS.tri_at(m, base, U32.from_nat(1n+j))
         == PS.tri_at(m0, base, U32.from_nat(1n+j)) : PS.Tri}>>

# ---------------------------------------------------------------------------
# The fuel of one phase
# ---------------------------------------------------------------------------
#
# The fuel is `1 + f` at every entry, so a step needs the next phase to be
# strictly cheaper than the current one. Four phases keep the slot and one
# shift drops it, and `PS.sneed` is arranged so that both are a strict drop.

# One phase later at the same slot: the fuel drops by one.
def PS.need_lt(+kn: Nat, +a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.mul(kn, 8n), a), Nat.add(Nat.mul(kn, 8n), b))
   == True{} : Bool}:
  FT.FT.nat_lt_add_l(a, b, Nat.mul(kn, 8n), h)

# The shift at phase 4 hands the loop to phase 1 one slot nearer the start.
def PS.need_shift(+kp: Nat) ->
  {Nat.is_lt(Nat.add(Nat.mul(kp, 8n), 31n),
             Nat.add(Nat.mul(1n+kp, 8n), 28n)) == True{} : Bool}:
  +em : {Nat.mul(1n+kp, 8n) == Nat.add(8n, Nat.mul(kp, 8n)) : Nat} =
    FT.FT.nat_mul_succ(kp, 8n)
  +e36 : {Nat.add(Nat.mul(1n+kp, 8n), 28n)
          == Nat.add(Nat.mul(kp, 8n), 36n) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(1n+kp, 8n), 28n),
      Nat.add(Nat.add(8n, Nat.mul(kp, 8n)), 28n),
      Nat.add(Nat.mul(kp, 8n), 36n),
      Equal.cong(Nat, Nat, z => Nat.add(z, 28n), Nat.mul(1n+kp, 8n),
        Nat.add(8n, Nat.mul(kp, 8n)), em),
      Equal.trans(Nat, Nat.add(Nat.add(8n, Nat.mul(kp, 8n)), 28n),
        Nat.add(8n, Nat.add(Nat.mul(kp, 8n), 28n)),
        Nat.add(Nat.mul(kp, 8n), 36n),
        NatProof.NatPrf.add_assoc(8n, Nat.mul(kp, 8n), 28n),
        Equal.trans(Nat, Nat.add(8n, Nat.add(Nat.mul(kp, 8n), 28n)),
          Nat.add(8n, Nat.add(28n, Nat.mul(kp, 8n))),
          Nat.add(Nat.mul(kp, 8n), 36n),
          Equal.cong(Nat, Nat, z => Nat.add(8n, z),
            Nat.add(Nat.mul(kp, 8n), 28n), Nat.add(28n, Nat.mul(kp, 8n)),
            NatProof.NatPrf.add_comm(Nat.mul(kp, 8n), 28n)),
          Equal.trans(Nat, Nat.add(8n, Nat.add(28n, Nat.mul(kp, 8n))),
            Nat.add(Nat.add(8n, 28n), Nat.mul(kp, 8n)),
            Nat.add(Nat.mul(kp, 8n), 36n),
            Equal.sym(Nat, Nat.add(Nat.add(8n, 28n), Nat.mul(kp, 8n)),
              Nat.add(8n, Nat.add(28n, Nat.mul(kp, 8n))),
              NatProof.NatPrf.add_assoc(8n, 28n, Nat.mul(kp, 8n))),
            NatProof.NatPrf.add_comm(Nat.add(8n, 28n), Nat.mul(kp, 8n))))))
  Equal.trans(Bool,
    Nat.is_lt(Nat.add(Nat.mul(kp, 8n), 31n),
      Nat.add(Nat.mul(1n+kp, 8n), 28n)),
    Nat.is_lt(Nat.add(Nat.mul(kp, 8n), 31n),
      Nat.add(Nat.mul(kp, 8n), 36n)),
    True{},
    Equal.cong(Nat, Bool,
      z => Nat.is_lt(Nat.add(Nat.mul(kp, 8n), 31n), z),
      Nat.add(Nat.mul(1n+kp, 8n), 28n), Nat.add(Nat.mul(kp, 8n), 36n), e36),
    FT.FT.nat_lt_add_l(31n, 36n, Nat.mul(kp, 8n), {==}))

# A counter below `2^p` that is a successor is not zero, so the zero test of
# phase 0 hands the loop to phase 1.
def PS.eq01_pos(+p: Nat, +kn: Nat, +k: U32,
    +hdp: {Nat.is_lt(p, 32n) == True{} : Bool},
    +hknp: {Nat.is_lt(kn, FT.FT.pow2(p)) == True{} : Bool},
    +hk: {k == U32.from_nat(kn) : U32},
    +hpos: {Nat.is_lt(0n, kn) == True{} : Bool}) ->
  {A.eq01(k, 0) == 0 : U32}:
  +etn : {U32.to_nat(k) == kn : Nat} =
    Equal.trans(Nat, U32.to_nat(k), U32.to_nat(U32.from_nat(kn)), kn,
      Equal.cong(U32, Nat, z => U32.to_nat(z), k, U32.from_nat(kn), hk),
      FT.FT.u32_to_nat_from_nat(p, kn, hdp, hknp))
  +hlt0 : {Nat.is_lt(U32.to_nat(0), U32.to_nat(k)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(0), U32.to_nat(k)),
      Nat.is_lt(0n, U32.to_nat(k)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(k)), U32.to_nat(0), 0n,
        {==}),
      Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(k)), Nat.is_lt(0n, kn), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat(k), kn, etn),
        hpos))
  +hne : {U32.is_eq(k, 0) == False{} : Bool} = PS.u32_ne_of_gt(k, 0, hlt0)
  Equal.trans(U32, A.eq01(k, 0), FA.FA.b01(U32.is_eq(k, 0)), 0,
    FA.FA.eq01_eq(k, 0),
    Equal.cong(Bool, U32, FA.FA.b01, U32.is_eq(k, 0), False{}, hne))

# The zero test at slot 0 picks phase 5.
def PS.eq01_zero() -> {A.eq01(0, 0) == 1 : U32}:
  Equal.trans(U32, A.eq01(0, 0), FA.FA.b01(U32.is_eq(0, 0)), 1,
    FA.FA.eq01_eq(0, 0), {==})

# The same for any counter known to be zero.
def PS.eq01_of_zero(+u: U32, +e: {u == 0 : U32}) ->
  {A.eq01(u, 0) == 1 : U32}:
  Equal.trans(U32, A.eq01(u, 0), A.eq01(0, 0), 1,
    Equal.cong(U32, U32, z => A.eq01(z, 0), u, 0, e), PS.eq01_zero())

# Each phase's bound is at least one Nat of fuel, so a run cut to nothing
# cannot be stopped in a phase.
def PS.pos_add(+kn: Nat, +c: Nat, +hc: {Nat.is_le(1n, c) == True{} : Bool}) ->
  {Nat.is_lt(0n, Nat.add(Nat.mul(kn, 8n), c)) == True{} : Bool}:
  +h1 : {Nat.is_le(1n, Nat.add(Nat.mul(kn, 8n), c)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, c, Nat.add(Nat.mul(kn, 8n), c), hc,
      NatProof.Nat.is_le_add_self_l(Nat.mul(kn, 8n), c))
  NatProof.Nat.is_lt_le_trans(0n, 1n, Nat.add(Nat.mul(kn, 8n), c), {==}, h1)

def PS.need_pos(p: PS.Ph, +kn: Nat) ->
  {Nat.is_lt(0n, PS.sneed(p, kn)) == True{} : Bool}:
  match p:
    case P0{}:
      PS.pos_add(kn, 32n, {==})
    case P1{}:
      PS.pos_add(kn, 31n, {==})
    case P2{}:
      PS.pos_add(kn, 30n, {==})
    case P3{}:
      PS.pos_add(kn, 29n, {==})
    case P4{}:
      PS.pos_add(kn, 28n, {==})
    case P5{}:
      PS.pos_add(kn, 27n, {==})

# Fuel 0: the loop hands its array back untouched, and no phase of the loop can
# be reached with the fuel its bound asks for.
def PS.ins_halt(+p: PS.Ph, +k: U32, +klb: U32, +kex: U32, +kg: U32,
    +base: U32, +plb: U32, +pex: U32, +pg: U32, a: Array<U32>, +v: U32,
    +j: Nat, +xs: +List<PS.Tri>, +x: U32, +m0: EV.EV.Tr, +kn: Nat,
    +hb: {Nat.is_le(PS.sneed(p, kn), 0n) == True{} : Bool}, +d: Nat) ->
  PS.GenS(0n, p, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x, m0, d):
  +e0 : {PS.sneed(p, kn) == 0n : Nat} =
    NatProof.Nat.eq_zero_of_le_zero(PS.sneed(p, kn), hb)
  +hp : {Nat.is_lt(0n, PS.sneed(p, kn)) == True{} : Bool} = PS.need_pos(p, kn)
  +hz : {Nat.is_lt(0n, 0n) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(0n, 0n), Nat.is_lt(0n, PS.sneed(p, kn)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), 0n, PS.sneed(p, kn),
        Equal.sym(Nat, PS.sneed(p, kn), 0n, e0)),
      hp)
  Empty.absurd(
    PS.GenS(0n, p, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x, m0, d),
    Logic.Proof.false_ne_true(hz))

# The frame of a tuple write, with the three apartness facts in the shape
# `PS.out_ne` returns them.
def PS.frame3(+d: Nat, +m: EV.EV.Tr, +i: U32, +y: PS.Tri, +x: U32,
    +hd: EV.EV.TDepth(d, m),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hz0: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +hz1: {Arr.Arr.u32_zero_from(d, U32.inc(i)) == True{} : Bool},
    +hz2: {Arr.Arr.u32_zero_from(d, U32.inc(U32.inc(i))) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    hne: {U32.is_eq(i, x) == False{} : Bool} &
         ({U32.is_eq(U32.inc(i), x) == False{} : Bool} &
          {U32.is_eq(U32.inc(U32.inc(i)), x) == False{} : Bool})) ->
  {EV.EV.vget(PS.vset3(m, i, y), x) == EV.EV.vget(m, x) : U32}:
  (n0, r12) = hne
  (n1, n2) = r12
  PS.vset3_frame(d, m, i, y, x, hd, hlt, hz0, hz1, hz2, hzx, n0, n1, n2)

# ---------------------------------------------------------------------------
# Phase 5: the key's slot
# ---------------------------------------------------------------------------
#
# The last phase writes the three cells of the key into the slot the loop
# stopped at and hands the array back. `PS.ins_write5` says the tuple list is
# the insertion, the frame at the outside cell is `PS.vset3_frame`, and the
# array is the code's own three-write chain.

def PS.p5_code(+f: Nat, +k: U32, +klb: U32, +kex: U32, +kg: U32,
    +base: U32, +plb: U32, +pex: U32, +pg: U32, a: Array<U32>, +v: U32,
    +d: Nat, +m: EV.EV.Tr, +hd: EV.EV.TDepth(d, m),
    +x: U32, +m0: EV.EV.Tr,
    +fr: {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32},
    +j: Nat, +xs: +List<PS.Tri>, +ht: PS.Tri, +kn: Nat,
    inv: PS.InsInv(P5{}, kn, xs, m, a, v, plb, pex, pg, T{klb, kex, kg}, base, m0, j),
    +hk: {k == U32.from_nat(kn) : U32},
    +hlen: {PS.len(xs) == j : Nat},
    +hknj: {Nat.is_le(kn, j) == True{} : Bool},
    +hcontent: {PS.tris(m, base, 1n+j)
                == PS.app(PS.tak(kn, xs), ht <> PS.drp(kn, xs))
                : +List<PS.Tri>},
    +hg: {PS.gt_all(T{klb, kex, kg}, PS.drp(kn, xs)) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +p: Nat, +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hcnt: {Nat.is_lt(1n+j, FT.FT.pow2(p)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +h3n: {Nat.is_lt(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbn: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)), 2n),
                    FT.FT.pow2(d)) == True{} : Bool},
    +hknp: {Nat.is_lt(kn, FT.FT.pow2(p)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(kn, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hknx: {Nat.is_lt(kn, 1n+j) == True{} : Bool},
    +hout: {PS.outside(x, base, 1n+j) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool}) ->
  PS.GenS(1n+f, P5{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x,
    m0, d):
  Arr.DPair{+ev, +r1} = inv
  Arr.DPair{+hl, +etf} = r1
  +key : PS.Tri = T{klb, kex, kg}
  +dst : U32 = U32.add(base, U32.mul(k, 3))
  +dstn : U32 = U32.add(base, U32.mul(U32.from_nat(kn), 3))
  +edst : {dst == dstn : U32} =
    Equal.cong(U32, U32, z => U32.add(base, U32.mul(z, 3)), k, U32.from_nat(kn),
      hk)
  +B : Nat = Nat.add(U32.to_nat(base), Nat.mul(kn, 3n))
  +ei : {U32.to_nat(dst) == B : Nat} =
    Equal.trans(Nat, U32.to_nat(dst), U32.to_nat(dstn), B,
      Equal.cong(U32, Nat, z => U32.to_nat(z), dst, dstn, edst),
      PS.dst_nat(d, base, kn, p, hlt, hd30, hzb, hp, hknp, hk3))
  +hz0 : {Arr.Arr.u32_zero_from(d, dst) == True{} : Bool} =
    PS.slot0_zf(d, dst, B, hlt, ei, hkb)
  +hz1 : {Arr.Arr.u32_zero_from(d, U32.inc(dst)) == True{} : Bool} =
    PS.slot1_zf(d, dst, B, hlt, hz0, ei, hkb)
  +hz2 : {Arr.Arr.u32_zero_from(d, U32.inc(U32.inc(dst))) == True{} : Bool} =
    PS.slot2_zf(d, dst, B, hlt, hd30, hz0, ei, hkb)
  hne : {U32.is_eq(dst, x) == False{} : Bool} &
      ({U32.is_eq(U32.inc(dst), x) == False{} : Bool} &
       {U32.is_eq(U32.inc(U32.inc(dst)), x) == False{} : Bool}) =
    PS.out_ne(d, base, 1n+j, kn, dst, B, U32.to_nat(base), x, hlt, hd30, hz0, ei,
      {==}, hknx, {==}, hout)
  TW.TW.set_use(
    q => PS.GenS(1n+f, P5{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j,
      xs, x, m0, d),
    a, dst, klb, m, ev,
    b1 => e1 => ev1 =>
      TW.TW.set_use(
        q => PS.GenS(1n+f, P5{}, k, klb, kex, kg, base, plb, pex, pg, (a, v),
          j, xs, x, m0, d),
        b1, U32.inc(dst), kex, EV.EV.vset(m, dst, klb), ev1,
        b2 => e2 => ev2 =>
          TW.TW.set_use(
            q => PS.GenS(1n+f, P5{}, k, klb, kex, kg, base, plb, pex, pg,
              (a, v), j, xs, x, m0, d),
            b2, U32.inc(U32.inc(dst)), kg,
            EV.EV.vset(EV.EV.vset(m, dst, klb), U32.inc(dst), kex), ev2,
            b3 => e3 => ev3 =>
              +evk : {EV.EV.view(b3) == PS.vset3(m, dst, key) : EV.EV.Tr} = ev3
              +el : {PS.tris(PS.vset3(m, dst, key), base, 1n+j)
                     == PS.ins(key, xs) : +List<PS.Tri>} =
                Equal.trans(+List<PS.Tri>,
                  PS.tris(PS.vset3(m, dst, key), base, 1n+j),
                  PS.tris(PS.vset3(m, dstn, key), base, 1n+j), PS.ins(key, xs),
                  Equal.cong(EV.EV.Tr, +List<PS.Tri>,
                    z => PS.tris(z, base, 1n+j), PS.vset3(m, dst, key),
                    PS.vset3(m, dstn, key),
                    Equal.cong(U32, EV.EV.Tr, z => PS.vset3(m, z, key), dst,
                      dstn, edst)),
                  PS.ins_write5(d, m, base, j, kn, ht, key, xs, hd, hlt, hd30,
                    hzb, p, hp, hcnt, h3d, hbd, hknx, hknp, hk3, hkb, hcontent,
                    hg, hl, hlen))
              +el2 : {PS.tris(EV.EV.view(b3), base, 1n+j) == PS.ins(key, xs)
                      : +List<PS.Tri>} =
                Equal.trans(+List<PS.Tri>, PS.tris(EV.EV.view(b3), base, 1n+j),
                  PS.tris(PS.vset3(m, dst, key), base, 1n+j), PS.ins(key, xs),
                  Equal.cong(EV.EV.Tr, +List<PS.Tri>,
                    z => PS.tris(z, base, 1n+j), EV.EV.view(b3),
                    PS.vset3(m, dst, key), evk), el)
              +nf : {EV.EV.vget(PS.vset3(m, dst, key), x) == EV.EV.vget(m, x)
                     : U32} =
                PS.frame3(d, m, dst, key, x, hd, hlt, hz0, hz1, hz2, hzx, hne)
              +ef : {EV.EV.vget(EV.EV.view(b3), x) == EV.EV.vget(m0, x) : U32} =
                Equal.trans(U32, EV.EV.vget(EV.EV.view(b3), x),
                  EV.EV.vget(PS.vset3(m, dst, key), x), EV.EV.vget(m0, x),
                  Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x),
                    EV.EV.view(b3), PS.vset3(m, dst, key), evk),
                  Equal.trans(U32, EV.EV.vget(PS.vset3(m, dst, key), x),
                    EV.EV.vget(m, x), EV.EV.vget(m0, x), nf, fr))
              +ec3 : {b3 == Array.set(U32, b2, U32.inc(U32.inc(dst)), kg)
                      : Array<U32>} = e3
              +ec2 : {Array.set(U32, b2, U32.inc(U32.inc(dst)), kg)
                      == Array.set(U32,
                           Array.set(U32, b1, U32.inc(dst), kex),
                           U32.inc(U32.inc(dst)), kg) : Array<U32>} =
                Equal.cong(Array<U32>, Array<U32>,
                  z => Array.set(U32, z, U32.inc(U32.inc(dst)), kg), b2,
                  Array.set(U32, b1, U32.inc(dst), kex), e2)
              +ec1 : {Array.set(U32, Array.set(U32, b1, U32.inc(dst), kex),
                        U32.inc(U32.inc(dst)), kg)
                      == Array.set(U32,
                           Array.set(U32, Array.set(U32, a, dst, klb),
                             U32.inc(dst), kex),
                           U32.inc(U32.inc(dst)), kg) : Array<U32>} =
                Equal.cong(Array<U32>, Array<U32>,
                  z => Array.set(U32, z, U32.inc(U32.inc(dst)), kg),
                  Array.set(U32, b1, U32.inc(dst), kex),
                  Array.set(U32, Array.set(U32, a, dst, klb), U32.inc(dst), kex),
                  Equal.cong(Array<U32>, Array<U32>,
                    z => Array.set(U32, z, U32.inc(dst), kex), b1,
                    Array.set(U32, a, dst, klb), e1))
              +ecode : {b3 == P.ins_go(1n+f, 5, k, klb, kex, kg, base, plb,
                          pex, pg, (a, v)) : Array<U32>} =
                Equal.trans(Array<U32>, b3,
                  Array.set(U32, b2, U32.inc(U32.inc(dst)), kg),
                  P.ins_go(1n+f, 5, k, klb, kex, kg, base, plb, pex, pg, (a, v)),
                  ec3,
                  Equal.trans(Array<U32>,
                    Array.set(U32, b2, U32.inc(U32.inc(dst)), kg),
                    Array.set(U32, Array.set(U32, b1, U32.inc(dst), kex),
                      U32.inc(U32.inc(dst)), kg),
                    P.ins_go(1n+f, 5, k, klb, kex, kg, base, plb, pex, pg,
                      (a, v)),
                    ec2, ec1))
              +etf2 : {PS.tri_at(EV.EV.view(b3), base, U32.from_nat(1n+j))
                       == PS.tri_at(m0, base, U32.from_nat(1n+j)) : PS.Tri} =
                Equal.trans(PS.Tri,
                  PS.tri_at(EV.EV.view(b3), base, U32.from_nat(1n+j)),
                  PS.tri_at(PS.vset3(m, dst, key), base, U32.from_nat(1n+j)),
                  PS.tri_at(m0, base, U32.from_nat(1n+j)),
                  Equal.cong(EV.EV.Tr, PS.Tri,
                    z => PS.tri_at(z, base, U32.from_nat(1n+j)),
                    EV.EV.view(b3), PS.vset3(m, dst, key), evk),
                  Equal.trans(PS.Tri,
                    PS.tri_at(PS.vset3(m, dst, key), base, U32.from_nat(1n+j)),
                    PS.tri_at(m, base, U32.from_nat(1n+j)),
                    PS.tri_at(m0, base, U32.from_nat(1n+j)),
                    PS.tf_hi(d, m, base, j, kn, dst, key, p, B, hd, hlt, hd30,
                      hzb, hp, hcnt, h3n, hbn, hkb, ei, {==}, hknx),
                    etf))
              +htf2 : EV.EV.TDepth(d, EV.EV.view(b3)) =
                %Equal.sym(EV.EV.Tr, EV.EV.view(b3),
                  PS.vset3(m, dst, key), evk) : EV.EV.TDepth(d, _)
                PS.vset3_depth(d, m, dst, key, hd)
              (b3, (ecode, (el2, (ef, (etf2, htf2))))))))

# ---------------------------------------------------------------------------
# Steps of the phase machine
# ---------------------------------------------------------------------------
#
# Each phase is one lemma: it does the code's step through the array
# continuations, then hands the next phase to a continuation. The continuation
# is the recursive call of `PS.ins_gen`, so a step never mentions the machine.

# A step's result, carried from the call the read leads to back to the call the
# phase's own code makes.
def PS.recode(+j: Nat, +xs: +List<PS.Tri>, +klb: U32, +kex: U32, +kg: U32,
    +base: U32, +x: U32, +m0: EV.EV.Tr, +d: Nat, -sn: Array<U32>,
    -sc: Array<U32>, +e: {sn == sc : Array<U32>},
    s: Sigma<&1, &1, Array<U32>, r =>
        {r == sn : Array<U32>} &
        PS.InsRes(d, j, xs, klb, kex, kg, base, x, m0, r)>) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == sc : Array<U32>} &
    PS.InsRes(d, j, xs, klb, kex, kg, base, x, m0, r)>:
  (r, facts) = s
  (e1, e2) = facts
  (r, (Equal.trans(Array<U32>, r, sn, sc, e1, e), e2))

# The code's next call is the call the step's read leads to: the phase the code
# selects, and the pair the read hands back.
def PS.code_next(+f: Nat, +k: U32, +klb: U32, +kex: U32, +kg: U32, +base: U32,
    +plb: U32, +pex: U32, +pg: U32, +hs: U32, +hr: U32,
    +esel: {hs == hr : U32}, -qc: Array<U32> & U32, -qn: Array<U32> & U32,
    +eqp: {qn == qc : Array<U32> & U32}) ->
  {P.ins_go(f, hs, k, klb, kex, kg, base, plb, pex, pg, qc)
   == P.ins_go(f, hr, k, klb, kex, kg, base, plb, pex, pg, qn) : Array<U32>}:
  Equal.trans(Array<U32>,
    P.ins_go(f, hs, k, klb, kex, kg, base, plb, pex, pg, qc),
    P.ins_go(f, hr, k, klb, kex, kg, base, plb, pex, pg, qc),
    P.ins_go(f, hr, k, klb, kex, kg, base, plb, pex, pg, qn),
    Equal.cong(U32, Array<U32>,
      z => P.ins_go(f, z, k, klb, kex, kg, base, plb, pex, pg, qc), hs, hr,
      esel),
    Equal.cong(Array<U32> & U32, Array<U32>,
      z => P.ins_go(f, hr, k, klb, kex, kg, base, plb, pex, pg, z), qc, qn,
      Equal.sym(Array<U32> & U32, qn, qc, eqp)))

# ---------------------------------------------------------------------------
# Phase 3: the comparison
# ---------------------------------------------------------------------------
#
# Phase 3 compares the tuple before the hole with the key. The code turns the
# comparison into a `U32` that selects phase 4 (shift) or 5 (write), so the
# decision arrives as a `Bool` with its equation and the two cases of the
# decision run the phase with their own continuation. The decision is the first
# parameter so the checker may split on it.

def PS.p3_step(dec: Bool, +f: Nat, +k: U32, +klb: U32, +kex: U32, +kg: U32,
    +base: U32, +plb: U32, +pex: U32, +pg: U32, a: Array<U32>, +v: U32,
    +d: Nat, +m: EV.EV.Tr, +x: U32, +m0: EV.EV.Tr,
    +j: Nat, +xs: +List<PS.Tri>, +kn: Nat,
    +hk: {k == U32.from_nat(kn) : U32},
    +hlen: {PS.len(xs) == j : Nat},
    +hknj: {Nat.is_le(kn, j) == True{} : Bool},
    +hzxs: {PS.zfall(d, xs) == True{} : Bool},
    +hzkey: {PS.zf3d(d, T{klb, kex, kg}) == True{} : Bool},
    +hs: {PS.Sorted(xs) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +edec: {dec == PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}) : Bool},
    +hpos: {Nat.is_lt(0n, kn) == True{} : Bool},
    +hb: {Nat.is_le(PS.sneed(P3{}, kn), 1n+f) == True{} : Bool},
    inv: PS.InsInv(P3{}, kn, xs, m, a, v, plb, pex, pg, T{klb, kex, kg}, base, m0, j),
    c4: (@b: Array<U32> -> @w: U32 ->
         {PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}) == True{} : Bool} ->
         PS.InsInv(P4{}, kn, xs, m, b, w, plb, pex, v, T{klb, kex, kg}, base, m0, j) ->
         {Nat.is_le(PS.sneed(P4{}, kn), f) == True{} : Bool} ->
         PS.GenS(f, P4{}, k, klb, kex, kg, base, plb, pex, v, (b, w), j, xs,
           x, m0, d)),
    c5: (@b: Array<U32> -> @w: U32 ->
         PS.InsInv(P5{}, kn, xs, m, b, w, plb, pex, v, T{klb, kex, kg}, base, m0, j) ->
         {Nat.is_le(PS.sneed(P5{}, kn), f) == True{} : Bool} ->
         PS.GenS(f, P5{}, k, klb, kex, kg, base, plb, pex, v, (b, w), j, xs,
           x, m0, d))) ->
  PS.GenS(1n+f, P3{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x, m0, d):
  match dec:
        case True{}:
          match kn:
            case 0n:
              Empty.absurd(
                PS.GenS(1n+f, P3{}, k, klb, kex, kg, base, plb, pex, pg, (a, v),
                  j, xs, x, m0, d),
                Logic.Proof.false_ne_true(hpos))
            case 1n+kp:
      Arr.DPair{+evm, +r1} = inv
      Arr.DPair{+eplb, +r2} = r1
      Arr.DPair{+epex, +r3} = r2
      Arr.DPair{+epg, +etf} = r3
      +prev : PS.Tri = PS.nth(kp, xs)
      +hin : {Nat.is_le(1n+kp, PS.len(xs)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(1n+kp, PS.len(xs)), Nat.is_le(1n+kp, j),
          True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(1n+kp, z), PS.len(xs), j, hlen),
          hknj)
      +hkplen : {Nat.is_lt(kp, PS.len(xs)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(kp, 1n+kp, PS.len(xs),
          NatProof.Nat.is_lt_succ_self(kp), hin)
      +ezp : {PS.zf3d(d, prev) == True{} : Bool} =
        PS.zfall_nth(d, xs, kp, hzxs, hkplen)
      +hplb : {U32.is_lt(PS.lb(prev), 2147483648) == True{} : Bool} =
        PS.lt31_lb(d, prev, ezp, hlt, hd30)
      +hpex : {U32.is_lt(PS.xp(prev), 2147483648) == True{} : Bool} =
        PS.lt31_xp(d, prev, ezp, hlt, hd30)
      +hpg : {U32.is_lt(PS.gi(prev), 2147483648) == True{} : Bool} =
        PS.lt31_gi(d, prev, ezp, hlt, hd30)
      +hklb : {U32.is_lt(klb, 2147483648) == True{} : Bool} =
        PS.lt31_lb(d, T{klb, kex, kg}, hzkey, hlt, hd30)
      +hkex : {U32.is_lt(kex, 2147483648) == True{} : Bool} =
        PS.lt31_xp(d, T{klb, kex, kg}, hzkey, hlt, hd30)
      +hkg : {U32.is_lt(kg, 2147483648) == True{} : Bool} =
        PS.lt31_gi(d, T{klb, kex, kg}, hzkey, hlt, hd30)
      +hplb2 : {U32.is_lt(plb, 2147483648) == True{} : Bool} =
        Equal.trans(Bool, U32.is_lt(plb, 2147483648),
          U32.is_lt(PS.lb(prev), 2147483648), True{},
          Equal.cong(U32, Bool, z => U32.is_lt(z, 2147483648), plb,
            PS.lb(prev), eplb), hplb)
      +hpex2 : {U32.is_lt(pex, 2147483648) == True{} : Bool} =
        Equal.trans(Bool, U32.is_lt(pex, 2147483648),
          U32.is_lt(PS.xp(prev), 2147483648), True{},
          Equal.cong(U32, Bool, z => U32.is_lt(z, 2147483648), pex,
            PS.xp(prev), epex), hpex)
      +hpg2 : {U32.is_lt(v, 2147483648) == True{} : Bool} =
        Equal.trans(Bool, U32.is_lt(v, 2147483648),
          U32.is_lt(PS.gi(prev), 2147483648), True{},
          Equal.cong(U32, Bool, z => U32.is_lt(z, 2147483648), v, PS.gi(prev),
            epg), hpg)
      +esel : {A.sel(P.tgt(plb, pex, v, klb, kex, kg), 4, 5)
               == FA.FA.pick(PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}), 4, 5)
               : U32} =
        PS.sel_tgt(T{plb, pex, v}, T{klb, kex, kg}, hplb2, hpex2, hpg2, hklb,
          hkex, hkg)
      +idx : U32 = U32.add(base, U32.mul(k, 3))
          +hd4 : {Nat.is_le(PS.sneed(P4{}, kn), f) == True{} : Bool} =
            NatProof.Nat.le_fuel(PS.sneed(P4{}, kn), PS.sneed(P3{}, kn), f,
              PS.need_lt(kn, 28n, 29n, {==}), hb)
          +dT : {PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}) == True{}
                 : Bool} =
            Equal.sym(Bool, dec, PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}),
              edec)
          +eph4 : {A.sel(P.tgt(plb, pex, v, klb, kex, kg), 4, 5) == 4 : U32} =
            Equal.trans(U32, A.sel(P.tgt(plb, pex, v, klb, kex, kg), 4, 5),
              FA.FA.pick(PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}), 4, 5),
              4, esel,
              Equal.trans(U32,
                FA.FA.pick(PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}), 4, 5),
                FA.FA.pick(True{}, 4, 5), 4,
                Equal.cong(Bool, U32, z => FA.FA.pick(z, 4, 5),
                  PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}), True{}, dT),
                {==}))
          TW.TW.read_use(
            q => PS.GenS(1n+f, P3{}, k, klb, kex, kg, base, plb, pex, pg,
              (a, v), j, xs, x, m0, d),
            a, idx, m, evm,
            a4 => w3 => e03 => ev4 => ew4 =>
              +inv4 : PS.InsInv(P4{}, 1n+kp, xs, m, a4, w3, plb, pex,
                v, T{klb, kex, kg}, base, m0, j) = Arr.DPair{ev4, Arr.DPair{eplb, Arr.DPair{epex, Arr.DPair{epg, etf}}}}
              PS.recode(j, xs, klb, kex, kg, base, x, m0, d,
                P.ins_go(f, 4, k, klb, kex, kg, base, plb, pex, v, (a4, w3)),
                P.ins_go(1n+f, 3, k, klb, kex, kg, base, plb, pex, pg, (a, v)),
                Equal.sym(Array<U32>,
                  P.ins_go(f, A.sel(P.tgt(plb, pex, v, klb, kex, kg), 4, 5), k,
                    klb, kex, kg, base, plb, pex, v, Array.get(U32, a, idx)),
                  P.ins_go(f, 4, k, klb, kex, kg, base, plb, pex, v, (a4, w3)),
                  PS.code_next(f, k, klb, kex, kg, base, plb, pex, v,
                    A.sel(P.tgt(plb, pex, v, klb, kex, kg), 4, 5), 4, eph4,
                    Array.get(U32, a, idx), (a4, w3), e03)),
                c4(a4, w3, dT, inv4, hd4)))
        case False{}:
          match kn:
            case 0n:
              Empty.absurd(
                PS.GenS(1n+f, P3{}, k, klb, kex, kg, base, plb, pex, pg, (a, v),
                  j, xs, x, m0, d),
                Logic.Proof.false_ne_true(hpos))
            case 1n+kp:
      Arr.DPair{+evm, +r1} = inv
      Arr.DPair{+eplb, +r2} = r1
      Arr.DPair{+epex, +r3} = r2
      Arr.DPair{+epg, +etf} = r3
      +prev : PS.Tri = PS.nth(kp, xs)
      +hin : {Nat.is_le(1n+kp, PS.len(xs)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(1n+kp, PS.len(xs)), Nat.is_le(1n+kp, j),
          True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(1n+kp, z), PS.len(xs), j, hlen),
          hknj)
      +hkplen : {Nat.is_lt(kp, PS.len(xs)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(kp, 1n+kp, PS.len(xs),
          NatProof.Nat.is_lt_succ_self(kp), hin)
      +ezp : {PS.zf3d(d, prev) == True{} : Bool} =
        PS.zfall_nth(d, xs, kp, hzxs, hkplen)
      +hplb : {U32.is_lt(PS.lb(prev), 2147483648) == True{} : Bool} =
        PS.lt31_lb(d, prev, ezp, hlt, hd30)
      +hpex : {U32.is_lt(PS.xp(prev), 2147483648) == True{} : Bool} =
        PS.lt31_xp(d, prev, ezp, hlt, hd30)
      +hpg : {U32.is_lt(PS.gi(prev), 2147483648) == True{} : Bool} =
        PS.lt31_gi(d, prev, ezp, hlt, hd30)
      +hklb : {U32.is_lt(klb, 2147483648) == True{} : Bool} =
        PS.lt31_lb(d, T{klb, kex, kg}, hzkey, hlt, hd30)
      +hkex : {U32.is_lt(kex, 2147483648) == True{} : Bool} =
        PS.lt31_xp(d, T{klb, kex, kg}, hzkey, hlt, hd30)
      +hkg : {U32.is_lt(kg, 2147483648) == True{} : Bool} =
        PS.lt31_gi(d, T{klb, kex, kg}, hzkey, hlt, hd30)
      +hplb2 : {U32.is_lt(plb, 2147483648) == True{} : Bool} =
        Equal.trans(Bool, U32.is_lt(plb, 2147483648),
          U32.is_lt(PS.lb(prev), 2147483648), True{},
          Equal.cong(U32, Bool, z => U32.is_lt(z, 2147483648), plb,
            PS.lb(prev), eplb), hplb)
      +hpex2 : {U32.is_lt(pex, 2147483648) == True{} : Bool} =
        Equal.trans(Bool, U32.is_lt(pex, 2147483648),
          U32.is_lt(PS.xp(prev), 2147483648), True{},
          Equal.cong(U32, Bool, z => U32.is_lt(z, 2147483648), pex,
            PS.xp(prev), epex), hpex)
      +hpg2 : {U32.is_lt(v, 2147483648) == True{} : Bool} =
        Equal.trans(Bool, U32.is_lt(v, 2147483648),
          U32.is_lt(PS.gi(prev), 2147483648), True{},
          Equal.cong(U32, Bool, z => U32.is_lt(z, 2147483648), v, PS.gi(prev),
            epg), hpg)
      +esel : {A.sel(P.tgt(plb, pex, v, klb, kex, kg), 4, 5)
               == FA.FA.pick(PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}), 4, 5)
               : U32} =
        PS.sel_tgt(T{plb, pex, v}, T{klb, kex, kg}, hplb2, hpex2, hpg2, hklb,
          hkex, hkg)
      +idx : U32 = U32.add(base, U32.mul(k, 3))
          +dF : {PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}) == False{}
                 : Bool} =
            Equal.sym(Bool, dec, PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}),
              edec)
          +hd5 : {Nat.is_le(PS.sneed(P5{}, kn), f) == True{} : Bool} =
            NatProof.Nat.le_fuel(PS.sneed(P5{}, kn), PS.sneed(P3{}, kn), f,
              PS.need_lt(kn, 27n, 29n, {==}), hb)
          +eph5 : {A.sel(P.tgt(plb, pex, v, klb, kex, kg), 4, 5) == 5 : U32} =
            Equal.trans(U32, A.sel(P.tgt(plb, pex, v, klb, kex, kg), 4, 5),
              FA.FA.pick(PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}), 4, 5),
              5, esel,
              Equal.trans(U32,
                FA.FA.pick(PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}), 4, 5),
                FA.FA.pick(False{}, 4, 5), 5,
                Equal.cong(Bool, U32, z => FA.FA.pick(z, 4, 5),
                  PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}), False{}, dF),
                {==}))
          TW.TW.read_use(
            q => PS.GenS(1n+f, P3{}, k, klb, kex, kg, base, plb, pex, pg,
              (a, v), j, xs, x, m0, d),
            a, idx, m, evm,
            a4 => w3 => e03 => ev4 => ew4 =>
              +eprev : {T{plb, pex, v} == prev : PS.Tri} =
                Equal.trans(PS.Tri, T{plb, pex, v},
                  T{PS.lb(prev), PS.xp(prev), PS.gi(prev)}, prev,
                  Equal.trans(PS.Tri, T{plb, pex, v}, T{PS.lb(prev), pex, v},
                    T{PS.lb(prev), PS.xp(prev), PS.gi(prev)},
                    Equal.cong(U32, PS.Tri, z => T{z, pex, v}, plb,
                      PS.lb(prev), eplb),
                    Equal.trans(PS.Tri, T{PS.lb(prev), pex, v},
                      T{PS.lb(prev), PS.xp(prev), v},
                      T{PS.lb(prev), PS.xp(prev), PS.gi(prev)},
                      Equal.cong(U32, PS.Tri, z => T{PS.lb(prev), z, v}, pex,
                        PS.xp(prev), epex),
                      Equal.cong(U32, PS.Tri,
                        z => T{PS.lb(prev), PS.xp(prev), z}, v, PS.gi(prev),
                        epg))),
                  PS.tri_eta(prev))
              +hle5 : {PS.le(prev, T{klb, kex, kg}) == True{} : Bool} =
                Equal.trans(Bool, PS.le(prev, T{klb, kex, kg}),
                  PS.le(T{plb, pex, v}, T{klb, kex, kg}), True{},
                  Equal.cong(PS.Tri, Bool, z => PS.le(z, T{klb, kex, kg}),
                    prev, T{plb, pex, v}, Equal.sym(PS.Tri, T{plb, pex, v},
                      prev, eprev)),
                  PS.le_of_not_gt(
                    PS.llex(PS.keys(T{plb, pex, v}), PS.keys(T{klb, kex, kg})),
                    dF))
              +hl5 : {PS.le_all(T{klb, kex, kg}, PS.tak(1n+kp, xs))
                      == True{} : Bool} =
                PS.le_all_tak_succ(kp, xs, T{klb, kex, kg}, hs, hkplen, hle5)
              +inv5 : PS.InsInv(P5{}, 1n+kp, xs, m, a4, w3, plb, pex,
                v, T{klb, kex, kg}, base, m0, j) = Arr.DPair{ev4, Arr.DPair{hl5, etf}}
              PS.recode(j, xs, klb, kex, kg, base, x, m0, d,
                P.ins_go(f, 5, k, klb, kex, kg, base, plb, pex, v, (a4, w3)),
                P.ins_go(1n+f, 3, k, klb, kex, kg, base, plb, pex, pg, (a, v)),
                Equal.sym(Array<U32>,
                  P.ins_go(f, A.sel(P.tgt(plb, pex, v, klb, kex, kg), 4, 5), k,
                    klb, kex, kg, base, plb, pex, v, Array.get(U32, a, idx)),
                  P.ins_go(f, 5, k, klb, kex, kg, base, plb, pex, v, (a4, w3)),
                  PS.code_next(f, k, klb, kex, kg, base, plb, pex, v,
                    A.sel(P.tgt(plb, pex, v, klb, kex, kg), 4, 5), 5, eph5,
                    Array.get(U32, a, idx), (a4, w3), e03)),
                c5(a4, w3, inv5, hd5)))

# ---------------------------------------------------------------------------
# Phases 0, 1 and 2: the three reads
# ---------------------------------------------------------------------------
#
# The loop reads the three cells of the tuple before the hole, one phase each,
# and never writes. Fuel is the only thing that changes, so the step hands the
# next phase the value it read and the part of the tuple it has so far.

def PS.p0_step(+f: Nat, +k: U32, +klb: U32, +kex: U32, +kg: U32, +base: U32,
    +plb: U32, +pex: U32, +pg: U32, a: Array<U32>, +v: U32,
    +d: Nat, +m: EV.EV.Tr, +x: U32, +m0: EV.EV.Tr,
    +j: Nat, +xs: +List<PS.Tri>, +ht: PS.Tri, +kn: Nat,
    +hk: {k == U32.from_nat(kn) : U32},
    +hlen: {PS.len(xs) == j : Nat},
    +hknj: {Nat.is_le(kn, j) == True{} : Bool},
    +hcontent: {PS.tris(m, base, 1n+j)
                == PS.app(PS.tak(kn, xs), ht <> PS.drp(kn, xs))
                : +List<PS.Tri>},
    +hpos: {Nat.is_lt(0n, kn) == True{} : Bool},
    +p: Nat, +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hknp: {Nat.is_lt(kn, FT.FT.pow2(p)) == True{} : Bool},
    +hb: {Nat.is_le(PS.sneed(P0{}, kn), 1n+f) == True{} : Bool},
    inv: PS.InsInv(P0{}, kn, xs, m, a, v, plb, pex, pg, T{klb, kex, kg}, base, m0, j),
    c1: (@b: Array<U32> -> @w: U32 ->
         PS.InsInv(P1{}, kn, xs, m, b, w, 0, 0, 0, T{klb, kex, kg}, base, m0, j) ->
         {Nat.is_le(PS.sneed(P1{}, kn), f) == True{} : Bool} ->
         PS.GenS(f, P1{}, k, klb, kex, kg, base, 0, 0, 0, (b, w), j, xs, x,
           m0, d))) ->
  PS.GenS(1n+f, P0{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x,
    m0, d):
  match kn:
    case 0n:
      Empty.absurd(
        PS.GenS(1n+f, P0{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j,
          xs, x, m0, d),
        Logic.Proof.false_ne_true(hpos))
    case 1n+kp:
      Arr.DPair{+evm, +etf} = inv
      +prev : PS.Tri = PS.nth(kp, xs)
      +hin : {Nat.is_le(1n+kp, PS.len(xs)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(1n+kp, PS.len(xs)), Nat.is_le(1n+kp, j),
          True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(1n+kp, z), PS.len(xs), j, hlen),
          hknj)
      +hkplen : {Nat.is_lt(kp, PS.len(xs)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(kp, 1n+kp, PS.len(xs),
          NatProof.Nat.is_lt_succ_self(kp), hin)
      +en : {PS.nth(kp, PS.tris(m, base, 1n+j)) == prev : PS.Tri} =
        Equal.trans(PS.Tri, PS.nth(kp, PS.tris(m, base, 1n+j)),
          PS.nth(kp, PS.app(PS.tak(1n+kp, xs), ht <> PS.drp(1n+kp, xs))), prev,
          Equal.cong(+List<PS.Tri>, PS.Tri, z => PS.nth(kp, z),
            PS.tris(m, base, 1n+j),
            PS.app(PS.tak(1n+kp, xs), ht <> PS.drp(1n+kp, xs)), hcontent),
          PS.nth_prev_content(kp, xs, ht, hin))
      +hkle : {Nat.is_le(kp, j) == True{} : Bool} =
        NatProof.Nat.is_le_trans(kp, 1n+kp, j,
          NatProof.Nat.is_le_of_lt(kp, 1n+kp,
            NatProof.Nat.is_lt_succ_self(kp)), hknj)
      +hkp : {Nat.is_lt(kp, 1n+j) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(kp, j, hkle)
      +ek1 : {U32.sub(k, 1) == U32.from_nat(kp) : U32} =
        PS.sub_one_of(k, kp, hk)
      +i0 : U32 = U32.add(base, U32.mul(U32.sub(k, 1), 3))
      +i0v : U32 = U32.add(base, U32.mul(U32.from_nat(kp), 3))
      +ei0 : {i0 == i0v : U32} =
        Equal.cong(U32, U32, z => U32.add(base, U32.mul(z, 3)), U32.sub(k, 1),
          U32.from_nat(kp), ek1)
      +ezero : {A.eq01(k, 0) == 0 : U32} =
        PS.eq01_pos(p, kn, k, PS.p_lt32(p, hp), hknp, hk, hpos)
      +esel : {A.sel(A.eq01(k, 0), 5, 1) == 1 : U32} =
        Equal.trans(U32, A.sel(A.eq01(k, 0), 5, 1), A.sel(0, 5, 1), 1,
          Equal.cong(U32, U32, z => A.sel(z, 5, 1), A.eq01(k, 0), 0, ezero),
          FA.FA.sel_false(5, 1))
      +hbf : {Nat.is_le(PS.sneed(P1{}, kn), f) == True{} : Bool} =
        NatProof.Nat.le_fuel(PS.sneed(P1{}, kn), PS.sneed(P0{}, kn), f,
          PS.need_lt(kn, 31n, 32n, {==}), hb)
      TW.TW.read_use(
        q => PS.GenS(1n+f, P0{}, k, klb, kex, kg, base, plb, pex, pg, (a, v),
          j, xs, x, m0, d),
        a, i0, m, evm,
        a1 => wv => e01 => ev1 => ew1 =>
          +w : U32 = wv
              +e1 : {w == EV.EV.vget(m, i0v) : U32} =
                Equal.trans(U32, w, EV.EV.vget(m, i0), EV.EV.vget(m, i0v), ew1,
                  Equal.cong(U32, U32, z => EV.EV.vget(m, z), i0, i0v, ei0))
              +e2 : {EV.EV.vget(m, i0v)
                      == PS.lb(PS.nth(kp, PS.tris(m, base, 1n+j))) : U32} =
                PS.read_lb(m, base, 1n+j, kp, hkp)
              +hw : {w == PS.lb(prev) : U32} =
                Equal.trans(U32, w, EV.EV.vget(m, i0v), PS.lb(prev), e1,
                  Equal.trans(U32, EV.EV.vget(m, i0v),
                    PS.lb(PS.nth(kp, PS.tris(m, base, 1n+j))),
                    PS.lb(prev), e2,
                    Equal.cong(PS.Tri, U32, PS.lb,
                      PS.nth(kp, PS.tris(m, base, 1n+j)), prev, en)))
              +inv1 : PS.InsInv(P1{}, 1n+kp, xs, m, a1, w, 0, 0, 0, T{klb, kex, kg}, base, m0, j) =
                Arr.DPair{ev1, Arr.DPair{hw, etf}}
              PS.recode(j, xs, klb, kex, kg, base, x, m0, d,
                P.ins_go(f, 1, k, klb, kex, kg, base, 0, 0, 0, (a1, w)),
                P.ins_go(1n+f, 0, k, klb, kex, kg, base, plb, pex, pg, (a, v)),
                Equal.sym(Array<U32>,
                  P.ins_go(f, A.sel(A.eq01(k, 0), 5, 1), k, klb, kex, kg, base,
                    0, 0, 0, Array.get(U32, a, i0)),
                  P.ins_go(f, 1, k, klb, kex, kg, base, 0, 0, 0, (a1, w)),
                  PS.code_next(f, k, klb, kex, kg, base, 0, 0, 0,
                    A.sel(A.eq01(k, 0), 5, 1), 1, esel, Array.get(U32, a, i0),
                    (a1, w), e01)),
                c1(a1, w, inv1, hbf)))
def PS.p1_step(+f: Nat, +k: U32, +klb: U32, +kex: U32, +kg: U32, +base: U32,
    +plb: U32, +pex: U32, +pg: U32, a: Array<U32>, +v: U32,
    +d: Nat, +m: EV.EV.Tr, +x: U32, +m0: EV.EV.Tr,
    +j: Nat, +xs: +List<PS.Tri>, +ht: PS.Tri, +kn: Nat,
    +hk: {k == U32.from_nat(kn) : U32},
    +hlen: {PS.len(xs) == j : Nat},
    +hknj: {Nat.is_le(kn, j) == True{} : Bool},
    +hcontent: {PS.tris(m, base, 1n+j)
                == PS.app(PS.tak(kn, xs), ht <> PS.drp(kn, xs))
                : +List<PS.Tri>},
    +hpos: {Nat.is_lt(0n, kn) == True{} : Bool},
    +hb: {Nat.is_le(PS.sneed(P1{}, kn), 1n+f) == True{} : Bool},
    inv: PS.InsInv(P1{}, kn, xs, m, a, v, plb, pex, pg, T{klb, kex, kg}, base, m0, j),
    c2: (@b: Array<U32> -> @w: U32 ->
         PS.InsInv(P2{}, kn, xs, m, b, w, v, 0, 0, T{klb, kex, kg}, base, m0, j) ->
         {Nat.is_le(PS.sneed(P2{}, kn), f) == True{} : Bool} ->
         PS.GenS(f, P2{}, k, klb, kex, kg, base, v, 0, 0, (b, w), j, xs, x,
           m0, d))) ->
  PS.GenS(1n+f, P1{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x,
    m0, d):
  match kn:
    case 0n:
      Empty.absurd(
        PS.GenS(1n+f, P1{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j,
          xs, x, m0, d),
        Logic.Proof.false_ne_true(hpos))
    case 1n+kp:
      Arr.DPair{+evm, +r1} = inv
      Arr.DPair{+eplb, +etf} = r1
      +prev : PS.Tri = PS.nth(kp, xs)
      +hin : {Nat.is_le(1n+kp, PS.len(xs)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(1n+kp, PS.len(xs)), Nat.is_le(1n+kp, j),
          True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(1n+kp, z), PS.len(xs), j, hlen),
          hknj)
      +hkplen : {Nat.is_lt(kp, PS.len(xs)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(kp, 1n+kp, PS.len(xs),
          NatProof.Nat.is_lt_succ_self(kp), hin)
      +en : {PS.nth(kp, PS.tris(m, base, 1n+j)) == prev : PS.Tri} =
        Equal.trans(PS.Tri, PS.nth(kp, PS.tris(m, base, 1n+j)),
          PS.nth(kp, PS.app(PS.tak(1n+kp, xs), ht <> PS.drp(1n+kp, xs))), prev,
          Equal.cong(+List<PS.Tri>, PS.Tri, z => PS.nth(kp, z),
            PS.tris(m, base, 1n+j),
            PS.app(PS.tak(1n+kp, xs), ht <> PS.drp(1n+kp, xs)), hcontent),
          PS.nth_prev_content(kp, xs, ht, hin))
      +hkle : {Nat.is_le(kp, j) == True{} : Bool} =
        NatProof.Nat.is_le_trans(kp, 1n+kp, j,
          NatProof.Nat.is_le_of_lt(kp, 1n+kp,
            NatProof.Nat.is_lt_succ_self(kp)), hknj)
      +hkp : {Nat.is_lt(kp, 1n+j) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(kp, j, hkle)
      +ek1 : {U32.sub(k, 1) == U32.from_nat(kp) : U32} =
        PS.sub_one_of(k, kp, hk)
      +i0 : U32 = U32.add(base, U32.mul(U32.sub(k, 1), 3))
      +i0v : U32 = U32.add(base, U32.mul(U32.from_nat(kp), 3))
      +ei0 : {i0 == i0v : U32} =
        Equal.cong(U32, U32, z => U32.add(base, U32.mul(z, 3)), U32.sub(k, 1),
          U32.from_nat(kp), ek1)
      +i1 : U32 = U32.add(i0, 1)
      +i1v : U32 = U32.add(i0v, 1)
      +ei1 : {i1 == i1v : U32} =
        Equal.cong(U32, U32, z => U32.add(z, 1), i0, i0v, ei0)
      +hbf : {Nat.is_le(PS.sneed(P2{}, kn), f) == True{} : Bool} =
        NatProof.Nat.le_fuel(PS.sneed(P2{}, kn), PS.sneed(P1{}, kn), f,
          PS.need_lt(kn, 30n, 31n, {==}), hb)
      TW.TW.read_use(
        q => PS.GenS(1n+f, P1{}, k, klb, kex, kg, base, plb, pex, pg, (a, v),
          j, xs, x, m0, d),
        a, i1, m, evm,
        a1 => wv => e01 => ev1 => ew1 =>
          +w : U32 = wv
          +e1 : {w == EV.EV.vget(m, i1v) : U32} =
            Equal.trans(U32, w, EV.EV.vget(m, i1), EV.EV.vget(m, i1v), ew1,
              Equal.cong(U32, U32, z => EV.EV.vget(m, z), i1, i1v, ei1))
          +e2 : {EV.EV.vget(m, i1v)
                  == PS.xp(PS.nth(kp, PS.tris(m, base, 1n+j))) : U32} =
            PS.read_xp(m, base, 1n+j, kp, hkp)
          +hw : {w == PS.xp(prev) : U32} =
            Equal.trans(U32, w, EV.EV.vget(m, i1v), PS.xp(prev), e1,
              Equal.trans(U32, EV.EV.vget(m, i1v),
                PS.xp(PS.nth(kp, PS.tris(m, base, 1n+j))), PS.xp(prev),
                e2,
                Equal.cong(PS.Tri, U32, PS.xp,
                  PS.nth(kp, PS.tris(m, base, 1n+j)), prev, en)))
          +inv2 : PS.InsInv(P2{}, 1n+kp, xs, m, a1, w, v, 0, 0, T{klb, kex, kg}, base, m0, j) =
            Arr.DPair{ev1, Arr.DPair{eplb, Arr.DPair{hw, etf}}}
          PS.recode(j, xs, klb, kex, kg, base, x, m0, d,
            P.ins_go(f, 2, k, klb, kex, kg, base, v, 0, 0, (a1, w)),
            P.ins_go(1n+f, 1, k, klb, kex, kg, base, plb, pex, pg, (a, v)),
            Equal.sym(Array<U32>,
              P.ins_go(f, 2, k, klb, kex, kg, base, v, 0, 0,
                Array.get(U32, a, i1)),
              P.ins_go(f, 2, k, klb, kex, kg, base, v, 0, 0, (a1, w)),
              PS.code_next(f, k, klb, kex, kg, base, v, 0, 0, 2, 2, {==},
                Array.get(U32, a, i1), (a1, w), e01)),
            c2(a1, w, inv2, hbf)))
def PS.p2_step(+f: Nat, +k: U32, +klb: U32, +kex: U32, +kg: U32, +base: U32,
    +plb: U32, +pex: U32, +pg: U32, a: Array<U32>, +v: U32,
    +d: Nat, +m: EV.EV.Tr, +x: U32, +m0: EV.EV.Tr,
    +j: Nat, +xs: +List<PS.Tri>, +ht: PS.Tri, +kn: Nat,
    +hk: {k == U32.from_nat(kn) : U32},
    +hlen: {PS.len(xs) == j : Nat},
    +hknj: {Nat.is_le(kn, j) == True{} : Bool},
    +hcontent: {PS.tris(m, base, 1n+j)
                == PS.app(PS.tak(kn, xs), ht <> PS.drp(kn, xs))
                : +List<PS.Tri>},
    +hpos: {Nat.is_lt(0n, kn) == True{} : Bool},
    +hb: {Nat.is_le(PS.sneed(P2{}, kn), 1n+f) == True{} : Bool},
    inv: PS.InsInv(P2{}, kn, xs, m, a, v, plb, pex, pg, T{klb, kex, kg}, base, m0, j),
    c3: (@b: Array<U32> -> @w: U32 ->
         PS.InsInv(P3{}, kn, xs, m, b, w, plb, v, 0, T{klb, kex, kg}, base, m0, j) ->
         @dec: Bool ->
         {dec == PS.tgt_b(T{plb, v, w}, T{klb, kex, kg}) : Bool} ->
         {Nat.is_le(PS.sneed(P3{}, kn), f) == True{} : Bool} ->
         PS.GenS(f, P3{}, k, klb, kex, kg, base, plb, v, 0, (b, w), j, xs, x,
           m0, d))) ->
  PS.GenS(1n+f, P2{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x,
    m0, d):
  match kn:
    case 0n:
      Empty.absurd(
        PS.GenS(1n+f, P2{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j,
          xs, x, m0, d),
        Logic.Proof.false_ne_true(hpos))
    case 1n+kp:
      Arr.DPair{+evm, +r1} = inv
      Arr.DPair{+eplb, +r2} = r1
      Arr.DPair{+epex, +etf} = r2
      +prev : PS.Tri = PS.nth(kp, xs)
      +hin : {Nat.is_le(1n+kp, PS.len(xs)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(1n+kp, PS.len(xs)), Nat.is_le(1n+kp, j),
          True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(1n+kp, z), PS.len(xs), j, hlen),
          hknj)
      +hkplen : {Nat.is_lt(kp, PS.len(xs)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(kp, 1n+kp, PS.len(xs),
          NatProof.Nat.is_lt_succ_self(kp), hin)
      +en : {PS.nth(kp, PS.tris(m, base, 1n+j)) == prev : PS.Tri} =
        Equal.trans(PS.Tri, PS.nth(kp, PS.tris(m, base, 1n+j)),
          PS.nth(kp, PS.app(PS.tak(1n+kp, xs), ht <> PS.drp(1n+kp, xs))), prev,
          Equal.cong(+List<PS.Tri>, PS.Tri, z => PS.nth(kp, z),
            PS.tris(m, base, 1n+j),
            PS.app(PS.tak(1n+kp, xs), ht <> PS.drp(1n+kp, xs)), hcontent),
          PS.nth_prev_content(kp, xs, ht, hin))
      +hkle : {Nat.is_le(kp, j) == True{} : Bool} =
        NatProof.Nat.is_le_trans(kp, 1n+kp, j,
          NatProof.Nat.is_le_of_lt(kp, 1n+kp,
            NatProof.Nat.is_lt_succ_self(kp)), hknj)
      +hkp : {Nat.is_lt(kp, 1n+j) == True{} : Bool} =
        NatProof.Nat.is_lt_succ_of_le(kp, j, hkle)
      +ek1 : {U32.sub(k, 1) == U32.from_nat(kp) : U32} =
        PS.sub_one_of(k, kp, hk)
      +i0 : U32 = U32.add(base, U32.mul(U32.sub(k, 1), 3))
      +i0v : U32 = U32.add(base, U32.mul(U32.from_nat(kp), 3))
      +ei0 : {i0 == i0v : U32} =
        Equal.cong(U32, U32, z => U32.add(base, U32.mul(z, 3)), U32.sub(k, 1),
          U32.from_nat(kp), ek1)
      +i2 : U32 = U32.add(U32.add(base, U32.mul(U32.sub(k, 1), 3)), 2)
      +i2v : U32 = U32.add(i0v, 2)
      +ei2 : {i2 == i2v : U32} =
        Equal.trans(U32, i2, U32.add(i0, 2), i2v,
          {==},
          Equal.cong(U32, U32, z => U32.add(z, 2), i0, i0v, ei0))
      +hbf : {Nat.is_le(PS.sneed(P3{}, kn), f) == True{} : Bool} =
        NatProof.Nat.le_fuel(PS.sneed(P3{}, kn), PS.sneed(P2{}, kn), f,
          PS.need_lt(kn, 29n, 30n, {==}), hb)
      TW.TW.read_use(
        q => PS.GenS(1n+f, P2{}, k, klb, kex, kg, base, plb, pex, pg, (a, v),
          j, xs, x, m0, d),
        a, i2, m, evm,
        a1 => wv => e01 => ev1 => ew1 =>
          +w : U32 = wv
          +e1 : {w == EV.EV.vget(m, i2v) : U32} =
            Equal.trans(U32, w, EV.EV.vget(m, i2), EV.EV.vget(m, i2v), ew1,
              Equal.cong(U32, U32, z => EV.EV.vget(m, z), i2, i2v, ei2))
          +e2 : {EV.EV.vget(m, i2v)
                  == PS.gi(PS.nth(kp, PS.tris(m, base, 1n+j))) : U32} =
            PS.read_gi(m, base, 1n+j, kp, hkp)
          +hw : {w == PS.gi(prev) : U32} =
            Equal.trans(U32, w, EV.EV.vget(m, i2v), PS.gi(prev), e1,
              Equal.trans(U32, EV.EV.vget(m, i2v),
                PS.gi(PS.nth(kp, PS.tris(m, base, 1n+j))), PS.gi(prev),
                e2,
                Equal.cong(PS.Tri, U32, PS.gi,
                  PS.nth(kp, PS.tris(m, base, 1n+j)), prev, en)))
          +inv3 : PS.InsInv(P3{}, 1n+kp, xs, m, a1, w, plb, v, 0, T{klb, kex, kg}, base, m0, j) =
            Arr.DPair{ev1, Arr.DPair{eplb, Arr.DPair{epex, Arr.DPair{hw, etf}}}}
          PS.recode(j, xs, klb, kex, kg, base, x, m0, d,
            P.ins_go(f, 3, k, klb, kex, kg, base, plb, v, 0, (a1, w)),
            P.ins_go(1n+f, 2, k, klb, kex, kg, base, plb, pex, pg, (a, v)),
            Equal.sym(Array<U32>,
              P.ins_go(f, 3, k, klb, kex, kg, base, plb, v, 0,
                Array.get(U32, a, i2)),
              P.ins_go(f, 3, k, klb, kex, kg, base, plb, v, 0, (a1, w)),
              PS.code_next(f, k, klb, kex, kg, base, plb, v, 0, 3, 3, {==},
                Array.get(U32, a, i2), (a1, w), e01)),
            c3(a1, w, inv3, PS.tgt_b(T{plb, v, w}, T{klb, kex, kg}), {==},
              hbf)))

# The fuel of the last shift: phase 4 with one slot to go hands the loop to
# phase 5 with none.
def PS.need_last() ->
  {Nat.is_lt(Nat.add(Nat.mul(0n, 8n), 27n),
             Nat.add(Nat.mul(1n+0n, 8n), 28n)) == True{} : Bool}:
  Equal.trans(Bool,
    Nat.is_lt(Nat.add(Nat.mul(0n, 8n), 27n),
      Nat.add(Nat.mul(1n+0n, 8n), 28n)),
    Nat.is_lt(27n, 36n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(27n, z),
      Nat.add(Nat.add(8n, 0n), 28n), Nat.add(8n, 28n),
      Equal.cong(Nat, Nat, z => Nat.add(z, 28n), Nat.add(8n, 0n), 8n,
        NatProof.NatPrf.add_zero(8n))),
    {==})

# A cell below `2^d` is above zero.
def PS.pow2_pos(+d: Nat) -> {Nat.is_lt(0n, FT.FT.pow2(d)) == True{} : Bool}:
  NatProof.Nat.is_lt_le_trans(0n, 1n, FT.FT.pow2(d), {==}, FT.FT.pow2_pos(d))

# The slot bound at slot 0 follows from the bound at any slot.
def PS.hkb_zero(+kn: Nat, +base: U32, +d: Nat,
    +h: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(0n, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool}:
  +h1 : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(0n, 3n)),
      Nat.add(U32.to_nat(base), Nat.mul(kn, 3n))) == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.mul(0n, 3n), Nat.mul(kn, 3n), U32.to_nat(base),
      NatProof.Nat.is_le_zero_l(Nat.mul(kn, 3n)))
  +h2 : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(0n, 3n)), 2n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n))
          == True{} : Bool} =
    NatProof.Nat.is_le_add_r(Nat.add(U32.to_nat(base), Nat.mul(0n, 3n)),
      Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n, h1)
  NatProof.Nat.is_le_lt_trans(
    Nat.add(Nat.add(U32.to_nat(base), Nat.mul(0n, 3n)), 2n),
    Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n), FT.FT.pow2(d), h2,
    h)

# The comparison the code makes at phase 3, in the same shape: only that phase
# carries the decision.
def PS.Dec(p: PS.Ph, +dec: Bool, +klb: U32, +kex: U32, +kg: U32, +plb: U32,
    +pex: U32, +pg: U32, +v: U32) -> Data:
  match p:
    case P3{}:
      {dec == PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}) : Bool}
    case P0{}:
      Unit
    case P1{}:
      Unit
    case P2{}:
      Unit
    case P4{}:
      Unit
    case P5{}:
      Unit

# The predecessor of a positive counter, and the strict order that says so.
def PS.succ_kpred(+kn: Nat, +hpos: {Nat.is_lt(0n, kn) == True{} : Bool}) ->
  {Nat.add(1n, PS.kpred(kn)) == kn : Nat}:
  match kn:
    case 0n:
      Empty.absurd({Nat.add(1n, PS.kpred(0n)) == 0n : Nat},
        Logic.Proof.false_ne_true(hpos))
    case 1n+kp:
      {==}

def PS.lt_kpred(+kn: Nat, +hpos: {Nat.is_lt(0n, kn) == True{} : Bool}) ->
  {Nat.is_lt(PS.kpred(kn), kn) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(PS.kpred(kn), kn),
    Nat.is_lt(PS.kpred(kn), Nat.add(1n, PS.kpred(kn))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(PS.kpred(kn), z), kn,
      Nat.add(1n, PS.kpred(kn)),
      Equal.sym(Nat, Nat.add(1n, PS.kpred(kn)), kn, PS.succ_kpred(kn, hpos))),
    NatProof.Nat.is_lt_succ_self(PS.kpred(kn)))

# The positivity of the counter, in the same shape: phase 5 runs at slot 0.
def PS.Pos(p: PS.Ph, kn: Nat) -> Data:
  match p:
    case P5{}:
      Unit
    case P0{}:
      {Nat.is_lt(0n, kn) == True{} : Bool}
    case P1{}:
      {Nat.is_lt(0n, kn) == True{} : Bool}
    case P2{}:
      {Nat.is_lt(0n, kn) == True{} : Bool}
    case P3{}:
      {Nat.is_lt(0n, kn) == True{} : Bool}
    case P4{}:
      {Nat.is_lt(0n, kn) == True{} : Bool}

# The shift condition, in the shape the phase machine carries it: only phase 4
# has one, every other phase carries the unit.
def PS.Shift(p: PS.Ph, +klb: U32, +kex: U32, +kg: U32, +plb: U32, +pex: U32,
    +pg: U32) -> Data:
  match p:
    case P4{}:
      {PS.tgt_b(T{plb, pex, pg}, T{klb, kex, kg}) == True{} : Bool}
    case P0{}:
      Unit
    case P1{}:
      Unit
    case P2{}:
      Unit
    case P3{}:
      Unit
    case P5{}:
      Unit

# ---------------------------------------------------------------------------
# Phase 4: the shift
# ---------------------------------------------------------------------------
#
# Phase 4 writes the tuple before the hole into the key's slot and reads the
# next tuple's first cell. Whether the loop then writes the key (the hole was
# the first slot) or reads again is the zero test of the new slot, so the two
# cases of the hole run the next phase with their own continuation.

def PS.p4_step(+f: Nat, +k: U32, +klb: U32, +kex: U32, +kg: U32, +base: U32,
    +plb: U32, +pex: U32, +pg: U32, a: Array<U32>, +v: U32,
    +d: Nat, +m: EV.EV.Tr, +hd: EV.EV.TDepth(d, m), +x: U32, +m0: EV.EV.Tr,
    +fr: {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32},
    +j: Nat, +xs: +List<PS.Tri>, +ht: PS.Tri, +kn: Nat,
    +hk: {k == U32.from_nat(kn) : U32},
    +hlen: {PS.len(xs) == j : Nat},
    +hknj: {Nat.is_le(kn, j) == True{} : Bool},
    +hg: {PS.gt_all(T{klb, kex, kg}, PS.drp(kn, xs)) == True{} : Bool},
    +hcontent: {PS.tris(m, base, 1n+j)
                == PS.app(PS.tak(kn, xs), ht <> PS.drp(kn, xs))
                : +List<PS.Tri>},
    +hgt: {PS.tgt_b(T{plb, pex, pg}, T{klb, kex, kg}) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +p: Nat, +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hcnt: {Nat.is_lt(1n+j, FT.FT.pow2(p)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +h3n: {Nat.is_lt(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbn: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)), 2n),
                    FT.FT.pow2(d)) == True{} : Bool},
    +hknp: {Nat.is_lt(kn, FT.FT.pow2(p)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(kn, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hknx: {Nat.is_lt(kn, 1n+j) == True{} : Bool},
    +hout: {PS.outside(x, base, 1n+j) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, kn) == True{} : Bool},
    +hb: {Nat.is_le(PS.sneed(P4{}, kn), 1n+f) == True{} : Bool},
    inv: PS.InsInv(P4{}, kn, xs, m, a, v, plb, pex, pg, T{klb, kex, kg}, base, m0, j),
    c1: (@b: Array<U32> -> @w: U32 ->
         {EV.EV.vget(PS.vset3(m, U32.add(base, U32.mul(k, 3)), T{plb, pex, pg}),
                     x) == EV.EV.vget(m0, x) : U32} ->
         PS.InsInv(P1{}, PS.kpred(kn), xs,
           PS.vset3(m, U32.add(base, U32.mul(k, 3)), T{plb, pex, pg}), b, w, 0,
           0, 0, T{klb, kex, kg}, base, m0, j) ->
         {Nat.is_le(PS.kpred(kn), j) == True{} : Bool} ->
         {U32.sub(k, 1) == U32.from_nat(PS.kpred(kn)) : U32} ->
         {PS.gt_all(T{klb, kex, kg}, PS.drp(PS.kpred(kn), xs)) == True{}
           : Bool} ->
         {PS.tris(PS.vset3(m, U32.add(base, U32.mul(k, 3)), T{plb, pex, pg}),
                   base, 1n+j)
           == PS.app(PS.tak(PS.kpred(kn), xs),
                PS.nth(PS.kpred(kn), xs) <> PS.drp(PS.kpred(kn), xs))
           : +List<PS.Tri>} ->
         {Nat.is_lt(0n, PS.kpred(kn)) == True{} : Bool} ->
         {Nat.is_le(PS.sneed(P1{}, PS.kpred(kn)), f) == True{} : Bool} ->
         PS.GenS(f, P1{}, U32.sub(k, 1), klb, kex, kg, base, 0, 0, 0, (b, w), j,
           xs, x, m0, d)),
    c5: (@b: Array<U32> -> @w: U32 ->
         {EV.EV.vget(PS.vset3(m, U32.add(base, U32.mul(k, 3)), T{plb, pex, pg}),
                     x) == EV.EV.vget(m0, x) : U32} ->
         PS.InsInv(P5{}, PS.kpred(kn), xs,
           PS.vset3(m, U32.add(base, U32.mul(k, 3)), T{plb, pex, pg}), b, w, 0,
           0, 0, T{klb, kex, kg}, base, m0, j) ->
         {U32.sub(k, 1) == U32.from_nat(PS.kpred(kn)) : U32} ->
         {Nat.is_le(PS.kpred(kn), j) == True{} : Bool} ->
         {PS.gt_all(T{klb, kex, kg}, PS.drp(PS.kpred(kn), xs)) == True{}
           : Bool} ->
         {PS.tris(PS.vset3(m, U32.add(base, U32.mul(k, 3)), T{plb, pex, pg}),
                   base, 1n+j)
           == PS.app(PS.tak(PS.kpred(kn), xs),
                PS.nth(PS.kpred(kn), xs) <> PS.drp(PS.kpred(kn), xs))
           : +List<PS.Tri>} ->
         {Nat.is_lt(PS.kpred(kn), FT.FT.pow2(p)) == True{} : Bool} ->
         {Nat.is_lt(Nat.mul(PS.kpred(kn), 3n), FT.FT.pow2(d)) == True{}
           : Bool} ->
         {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
                     Nat.mul(PS.kpred(kn), 3n)), 2n), FT.FT.pow2(d))
           == True{} : Bool} ->
         {Nat.is_lt(PS.kpred(kn), 1n+j) == True{} : Bool} ->
         {Nat.is_le(PS.sneed(P5{}, PS.kpred(kn)), f) == True{} : Bool} ->
         PS.GenS(f, P5{}, U32.sub(k, 1), klb, kex, kg, base, 0, 0, 0, (b, w), j,
           xs, x, m0, d))) ->
  PS.GenS(1n+f, P4{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x,
    m0, d):
  match kn:
    case 0n:
      Empty.absurd(
        PS.GenS(1n+f, P4{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j,
          xs, x, m0, d),
        Logic.Proof.false_ne_true(hpos))
    case 1n+kp:
      match kp:
        case 0n:
      Arr.DPair{+evm, +r1} = inv
      Arr.DPair{+eplb, +r2} = r1
      Arr.DPair{+epex, +r3} = r2
      Arr.DPair{+epg, +etf} = r3
      +prev : PS.Tri = PS.nth(kp, xs)
      +ekey : {T{plb, pex, pg} == prev : PS.Tri} =
        Equal.trans(PS.Tri, T{plb, pex, pg},
          T{PS.lb(prev), PS.xp(prev), PS.gi(prev)}, prev,
          Equal.trans(PS.Tri, T{plb, pex, pg}, T{PS.lb(prev), pex, pg},
            T{PS.lb(prev), PS.xp(prev), PS.gi(prev)},
            Equal.cong(U32, PS.Tri, z => T{z, pex, pg}, plb, PS.lb(prev), eplb),
            Equal.trans(PS.Tri, T{PS.lb(prev), pex, pg},
              T{PS.lb(prev), PS.xp(prev), pg},
              T{PS.lb(prev), PS.xp(prev), PS.gi(prev)},
              Equal.cong(U32, PS.Tri, z => T{PS.lb(prev), z, pg}, pex,
                PS.xp(prev), epex),
              Equal.cong(U32, PS.Tri, z => T{PS.lb(prev), PS.xp(prev), z}, pg,
                PS.gi(prev), epg))),
          PS.tri_eta(prev))
      +hin : {Nat.is_le(1n+kp, PS.len(xs)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(1n+kp, PS.len(xs)), Nat.is_le(1n+kp, j),
          True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(1n+kp, z), PS.len(xs), j, hlen),
          hknj)
      +hkplen : {Nat.is_lt(kp, PS.len(xs)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(kp, 1n+kp, PS.len(xs),
          NatProof.Nat.is_lt_succ_self(kp), hin)
      +dst : U32 = U32.add(base, U32.mul(k, 3))
      +dstn : U32 = U32.add(base, U32.mul(U32.from_nat(kn), 3))
      +edst : {dst == dstn : U32} =
        Equal.cong(U32, U32, z => U32.add(base, U32.mul(z, 3)), k,
          U32.from_nat(kn), hk)
      +B : Nat = Nat.add(U32.to_nat(base), Nat.mul(kn, 3n))
      +ei : {U32.to_nat(dst) == B : Nat} =
        Equal.trans(Nat, U32.to_nat(dst), U32.to_nat(dstn), B,
          Equal.cong(U32, Nat, z => U32.to_nat(z), dst, dstn, edst),
          PS.dst_nat(d, base, kn, p, hlt, hd30, hzb, hp, hknp, hk3))
      +hz0 : {Arr.Arr.u32_zero_from(d, dst) == True{} : Bool} =
        PS.slot0_zf(d, dst, B, hlt, ei, hkb)
      +hz1 : {Arr.Arr.u32_zero_from(d, U32.inc(dst)) == True{} : Bool} =
        PS.slot1_zf(d, dst, B, hlt, hz0, ei, hkb)
      +hz2 : {Arr.Arr.u32_zero_from(d, U32.inc(U32.inc(dst))) == True{} : Bool} =
        PS.slot2_zf(d, dst, B, hlt, hd30, hz0, ei, hkb)
      hne : {U32.is_eq(dst, x) == False{} : Bool} &
          ({U32.is_eq(U32.inc(dst), x) == False{} : Bool} &
           {U32.is_eq(U32.inc(U32.inc(dst)), x) == False{} : Bool}) =
        PS.out_ne(d, base, 1n+j, kn, dst, B, U32.to_nat(base), x, hlt, hd30,
          hz0, ei, {==}, hknx, {==}, hout)
      +eupd0 : {PS.tris(PS.vset3(m, dstn, T{plb, pex, pg}), base, 1n+j)
                == PS.upd(kn, T{plb, pex, pg}, PS.tris(m, base, 1n+j))
                : +List<PS.Tri>} =
        PS.tris_vset3_at(d, m, base, kn, T{plb, pex, pg}, 1n+j, hd, hlt, hd30,
          hzb, p, hp, hcnt, h3d, hbd, hknx, hknp, hk3, hkb)
      +eview : {PS.vset3(m, dst, T{plb, pex, pg})
                == PS.vset3(m, dstn, T{plb, pex, pg}) : EV.EV.Tr} =
        Equal.cong(U32, EV.EV.Tr, z => PS.vset3(m, z, T{plb, pex, pg}), dst,
          dstn, edst)
      +eupd : {PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j)
               == PS.upd(kn, T{plb, pex, pg}, PS.tris(m, base, 1n+j))
               : +List<PS.Tri>} =
        Equal.trans(+List<PS.Tri>,
          PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j),
          PS.tris(PS.vset3(m, dstn, T{plb, pex, pg}), base, 1n+j),
          PS.upd(kn, T{plb, pex, pg}, PS.tris(m, base, 1n+j)),
          Equal.cong(EV.EV.Tr, +List<PS.Tri>, z => PS.tris(z, base, 1n+j),
            PS.vset3(m, dst, T{plb, pex, pg}),
            PS.vset3(m, dstn, T{plb, pex, pg}), eview), eupd0)
      +eu1 : {PS.upd(kn, T{plb, pex, pg}, PS.tris(m, base, 1n+j))
              == PS.upd(kn, prev, PS.tris(m, base, 1n+j)) : +List<PS.Tri>} =
        Equal.cong(PS.Tri, +List<PS.Tri>,
          z => PS.upd(kn, z, PS.tris(m, base, 1n+j)), T{plb, pex, pg}, prev,
          ekey)
      +eu2 : {PS.upd(kn, prev, PS.tris(m, base, 1n+j))
              == PS.upd(kn, prev, PS.app(PS.tak(kn, xs),
                   ht <> PS.drp(kn, xs))) : +List<PS.Tri>} =
        Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => PS.upd(kn, prev, z),
          PS.tris(m, base, 1n+j),
          PS.app(PS.tak(kn, xs), ht <> PS.drp(kn, xs)), hcontent)
      +eu3 : {PS.upd(1n+kp, prev, PS.app(PS.tak(1n+kp, xs),
                 ht <> PS.drp(1n+kp, xs)))
              == PS.app(PS.tak(kp, xs), prev <> PS.drp(kp, xs))
              : +List<PS.Tri>} =
        PS.upd_shift(kp, xs, ht, prev, {==}, hin)
      +eupdp : {PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j)
                == PS.upd(kn, prev, PS.tris(m, base, 1n+j))
                : +List<PS.Tri>} =
        Equal.trans(+List<PS.Tri>,
          PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j),
          PS.upd(kn, T{plb, pex, pg}, PS.tris(m, base, 1n+j)),
          PS.upd(kn, prev, PS.tris(m, base, 1n+j)), eupd, eu1)
      +econt : {PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j)
                == PS.app(PS.tak(kp, xs), prev <> PS.drp(kp, xs))
                : +List<PS.Tri>} =
        Equal.trans(+List<PS.Tri>,
          PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j),
          PS.upd(kn, prev, PS.tris(m, base, 1n+j)),
          PS.app(PS.tak(kp, xs), prev <> PS.drp(kp, xs)), eupdp,
          Equal.trans(+List<PS.Tri>,
            PS.upd(kn, prev, PS.tris(m, base, 1n+j)),
            PS.upd(kn, prev, PS.app(PS.tak(kn, xs), ht <> PS.drp(kn, xs))),
            PS.app(PS.tak(kp, xs), prev <> PS.drp(kp, xs)), eu2, eu3))
      +hgp : {PS.tgt_b(prev, T{klb, kex, kg}) == True{} : Bool} =
        Equal.trans(Bool, PS.tgt_b(prev, T{klb, kex, kg}),
          PS.tgt_b(T{plb, pex, pg}, T{klb, kex, kg}), True{},
          Equal.cong(PS.Tri, Bool, z => PS.tgt_b(z, T{klb, kex, kg}), prev,
            T{plb, pex, pg}, Equal.sym(PS.Tri, T{plb, pex, pg}, prev, ekey)),
          hgt)
      +hg2 : {PS.gt_all(T{klb, kex, kg}, prev <> PS.drp(kn, xs)) == True{}
              : Bool} =
        PS.gt_all_cons(PS.drp(kn, xs), T{klb, kex, kg}, prev, hgp, hg)
      +edr : {PS.drp(kp, xs) == prev <> PS.drp(kn, xs) : +List<PS.Tri>} =
        PS.drp_cons(kp, xs, hkplen)
      +hg3 : {PS.gt_all(T{klb, kex, kg}, PS.drp(kp, xs)) == True{} : Bool} =
        Equal.trans(Bool, PS.gt_all(T{klb, kex, kg}, PS.drp(kp, xs)),
          PS.gt_all(T{klb, kex, kg}, prev <> PS.drp(kn, xs)), True{},
          Equal.cong(+List<PS.Tri>, Bool,
            z => PS.gt_all(T{klb, kex, kg}, z), PS.drp(kp, xs),
            prev <> PS.drp(kn, xs), edr), hg2)
      +k2 : U32 = U32.sub(k, 1)
      +ek2 : {k2 == U32.from_nat(kp) : U32} = PS.sub_one_of(k, kp, hk)
      +i4 : U32 = U32.add(base, U32.mul(U32.sub(k2, 1), 3))
                  TW.TW.set_use(
                    q => PS.GenS(1n+f, P4{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x, m0, d),
                    a, dst, plb, m, evm,
                    b1 => e1 => ev1 =>
                      TW.TW.set_use(
                        q => PS.GenS(1n+f, P4{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x, m0, d),
                        b1, U32.inc(dst), pex, EV.EV.vset(m, dst, plb), ev1,
                        b2 => e2 => ev2 =>
                          TW.TW.set_use(
                            q => PS.GenS(1n+f, P4{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x, m0, d),
                            b2, U32.inc(U32.inc(dst)), pg,
                            EV.EV.vset(EV.EV.vset(m, dst, plb), U32.inc(dst), pex),
                            ev2,
                            b3 => e3 => ev3 =>
                  +ec3 : {b3 == Array.set(U32, b2, U32.inc(U32.inc(dst)), pg)
                          : Array<U32>} = e3
                  +ec2 : {Array.set(U32, b2, U32.inc(U32.inc(dst)), pg)
                          == Array.set(U32,
                               Array.set(U32, b1, U32.inc(dst), pex),
                               U32.inc(U32.inc(dst)), pg) : Array<U32>} =
                    Equal.cong(Array<U32>, Array<U32>,
                      z => Array.set(U32, z, U32.inc(U32.inc(dst)), pg), b2,
                      Array.set(U32, b1, U32.inc(dst), pex), e2)
                  +ec1 : {Array.set(U32, Array.set(U32, b1, U32.inc(dst), pex),
                            U32.inc(U32.inc(dst)), pg)
                          == Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg) : Array<U32>} =
                    Equal.cong(Array<U32>, Array<U32>,
                      z => Array.set(U32, z, U32.inc(U32.inc(dst)), pg),
                      Array.set(U32, b1, U32.inc(dst), pex),
                      Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst),
                        pex),
                      Equal.cong(Array<U32>, Array<U32>,
                        z => Array.set(U32, z, U32.inc(dst), pex), b1,
                        Array.set(U32, a, dst, plb), e1))
                  +earr : {b3 == Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg) : Array<U32>} =
                    Equal.trans(Array<U32>, b3,
                      Array.set(U32, b2, U32.inc(U32.inc(dst)), pg), Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg),
                      ec3,
                      Equal.trans(Array<U32>,
                        Array.set(U32, b2, U32.inc(U32.inc(dst)), pg),
                        Array.set(U32, Array.set(U32, b1, U32.inc(dst), pex),
                          U32.inc(U32.inc(dst)), pg),
                        Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg), ec2, ec1))
                  +hf3 : {EV.EV.vget(PS.vset3(m, dst, T{plb, pex, pg}), x) == EV.EV.vget(m, x) : U32} =
                    PS.frame3(d, m, dst, T{plb, pex, pg}, x, hd, hlt, hz0, hz1,
                      hz2, hzx, hne)
                  +hd3 : EV.EV.TDepth(d, PS.vset3(m, dst, T{plb, pex, pg})) =
                    PS.vset3_depth(d, m, dst, T{plb, pex, pg}, hd)
                  +hfr5 : {EV.EV.vget(PS.vset3(m, dst, T{plb, pex, pg}), x)
                           == EV.EV.vget(m0, x) : U32} =
                    Equal.trans(U32, EV.EV.vget(PS.vset3(m, dst, T{plb, pex, pg}), x),
                      EV.EV.vget(m, x), EV.EV.vget(m0, x), hf3, fr)
                  TW.TW.read_use(
                    q => PS.GenS(1n+f, P4{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x, m0, d),
                    b3, i4, PS.vset3(m, dst, T{plb, pex, pg}), ev3,
                    a5 => w5 => e04 => ev5 => ew5 =>
                      +hl0 : {PS.le_all(T{klb, kex, kg},
                                PS.tak(PS.kpred(kn), xs)) == True{} : Bool} =
                        {==}
                      +etf5 : {PS.tri_at(PS.vset3(m, dst, T{plb, pex, pg}), base,
                                  U32.from_nat(1n+j))
                               == PS.tri_at(m0, base, U32.from_nat(1n+j))
                               : PS.Tri} =
                        Equal.trans(PS.Tri,
                          PS.tri_at(PS.vset3(m, dst, T{plb, pex, pg}), base,
                            U32.from_nat(1n+j)),
                          PS.tri_at(m, base, U32.from_nat(1n+j)),
                          PS.tri_at(m0, base, U32.from_nat(1n+j)),
                          PS.tf_hi(d, m, base, j, kn, dst, T{plb, pex, pg}, p,
                            B, hd, hlt, hd30, hzb, hp, hcnt, h3n, hbn, hkb, ei,
                            {==}, hknx),
                          etf)
                      +inv5 : PS.InsInv(P5{}, PS.kpred(kn), xs, PS.vset3(m, dst, T{plb, pex, pg}), a5, w5, 0,
                        0, 0, T{klb, kex, kg}, base, m0, j) = Arr.DPair{ev5, Arr.DPair{hl0, etf5}}
                      +kz : {k2 == 0 : U32} =
                        Equal.trans(U32, k2, U32.from_nat(kp), 0, ek2, {==})
                      +esel : {A.sel(A.eq01(k2, 0), 5, 1) == 5 : U32} =
                        Equal.trans(U32, A.sel(A.eq01(k2, 0), 5, 1),
                          A.sel(1, 5, 1), 5,
                          Equal.cong(U32, U32, z => A.sel(z, 5, 1),
                            A.eq01(k2, 0), 1, PS.eq01_of_zero(k2, kz)),
                          FA.FA.sel_true(5, 1))
                      +hknj0 : {Nat.is_le(PS.kpred(kn), j) == True{} : Bool} =
                        NatProof.Nat.is_le_zero_l(j)
                      +hd50 : {Nat.is_le(PS.sneed(P5{}, PS.kpred(kn)), f)
                                == True{} : Bool} =
                        NatProof.Nat.le_fuel(PS.sneed(P5{}, PS.kpred(kn)),
                          PS.sneed(P4{}, kn), f, PS.need_last(), hb)
                      +hl0 : {PS.le_all(T{klb, kex, kg},
                                PS.tak(PS.kpred(kn), xs)) == True{} : Bool} =
                        {==}
                      +hkx0 : {Nat.is_lt(PS.kpred(kn), 1n+j) == True{}
                                : Bool} = {==}
                                        PS.recode(j, xs, klb, kex, kg, base, x, m0, d,
                    P.ins_go(f, 5, k2, klb, kex, kg, base, 0, 0, 0, (a5, w5)),
                    P.ins_go(1n+f, 4, k, klb, kex, kg, base, plb, pex, pg, (a, v)),
                    Equal.sym(Array<U32>,
                      P.ins_go(f, A.sel(A.eq01(k2, 0), 5, 1), k2, klb, kex, kg,
                        base, 0, 0, 0, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg), i4)),
                      P.ins_go(f, 5, k2, klb, kex, kg, base, 0, 0, 0,
                        (a5, w5)),
                      PS.code_next(f, k2, klb, kex, kg, base, 0, 0, 0,
                        A.sel(A.eq01(k2, 0), 5, 1), 5, esel,
                        Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg), i4), (a5, w5),
                        Equal.trans(Array<U32> & U32, (a5, w5),
                          Array.get(U32, b3, i4), Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg), i4),
                          e04,
                          Equal.cong(Array<U32>, Array<U32> & U32,
                            z => Array.get(U32, z, i4), b3, Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg), earr)))),
                    c5(a5, w5, hfr5, inv5, ek2, hknj0, hg3, econt, PS.pow2_pos(p), PS.pow2_pos(d), PS.hkb_zero(kn, base, d, hkb), hkx0, hd50))))))
        case 1n+kq:
      Arr.DPair{+evm, +r1} = inv
      Arr.DPair{+eplb, +r2} = r1
      Arr.DPair{+epex, +r3} = r2
      Arr.DPair{+epg, +etf} = r3
      +prev : PS.Tri = PS.nth(kp, xs)
      +ekey : {T{plb, pex, pg} == prev : PS.Tri} =
        Equal.trans(PS.Tri, T{plb, pex, pg},
          T{PS.lb(prev), PS.xp(prev), PS.gi(prev)}, prev,
          Equal.trans(PS.Tri, T{plb, pex, pg}, T{PS.lb(prev), pex, pg},
            T{PS.lb(prev), PS.xp(prev), PS.gi(prev)},
            Equal.cong(U32, PS.Tri, z => T{z, pex, pg}, plb, PS.lb(prev), eplb),
            Equal.trans(PS.Tri, T{PS.lb(prev), pex, pg},
              T{PS.lb(prev), PS.xp(prev), pg},
              T{PS.lb(prev), PS.xp(prev), PS.gi(prev)},
              Equal.cong(U32, PS.Tri, z => T{PS.lb(prev), z, pg}, pex,
                PS.xp(prev), epex),
              Equal.cong(U32, PS.Tri, z => T{PS.lb(prev), PS.xp(prev), z}, pg,
                PS.gi(prev), epg))),
          PS.tri_eta(prev))
      +hin : {Nat.is_le(1n+kp, PS.len(xs)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(1n+kp, PS.len(xs)), Nat.is_le(1n+kp, j),
          True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(1n+kp, z), PS.len(xs), j, hlen),
          hknj)
      +hkplen : {Nat.is_lt(kp, PS.len(xs)) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(kp, 1n+kp, PS.len(xs),
          NatProof.Nat.is_lt_succ_self(kp), hin)
      +dst : U32 = U32.add(base, U32.mul(k, 3))
      +dstn : U32 = U32.add(base, U32.mul(U32.from_nat(kn), 3))
      +edst : {dst == dstn : U32} =
        Equal.cong(U32, U32, z => U32.add(base, U32.mul(z, 3)), k,
          U32.from_nat(kn), hk)
      +B : Nat = Nat.add(U32.to_nat(base), Nat.mul(kn, 3n))
      +ei : {U32.to_nat(dst) == B : Nat} =
        Equal.trans(Nat, U32.to_nat(dst), U32.to_nat(dstn), B,
          Equal.cong(U32, Nat, z => U32.to_nat(z), dst, dstn, edst),
          PS.dst_nat(d, base, kn, p, hlt, hd30, hzb, hp, hknp, hk3))
      +hz0 : {Arr.Arr.u32_zero_from(d, dst) == True{} : Bool} =
        PS.slot0_zf(d, dst, B, hlt, ei, hkb)
      +hz1 : {Arr.Arr.u32_zero_from(d, U32.inc(dst)) == True{} : Bool} =
        PS.slot1_zf(d, dst, B, hlt, hz0, ei, hkb)
      +hz2 : {Arr.Arr.u32_zero_from(d, U32.inc(U32.inc(dst))) == True{} : Bool} =
        PS.slot2_zf(d, dst, B, hlt, hd30, hz0, ei, hkb)
      hne : {U32.is_eq(dst, x) == False{} : Bool} &
          ({U32.is_eq(U32.inc(dst), x) == False{} : Bool} &
           {U32.is_eq(U32.inc(U32.inc(dst)), x) == False{} : Bool}) =
        PS.out_ne(d, base, 1n+j, kn, dst, B, U32.to_nat(base), x, hlt, hd30,
          hz0, ei, {==}, hknx, {==}, hout)
      +eupd0 : {PS.tris(PS.vset3(m, dstn, T{plb, pex, pg}), base, 1n+j)
                == PS.upd(kn, T{plb, pex, pg}, PS.tris(m, base, 1n+j))
                : +List<PS.Tri>} =
        PS.tris_vset3_at(d, m, base, kn, T{plb, pex, pg}, 1n+j, hd, hlt, hd30,
          hzb, p, hp, hcnt, h3d, hbd, hknx, hknp, hk3, hkb)
      +eview : {PS.vset3(m, dst, T{plb, pex, pg})
                == PS.vset3(m, dstn, T{plb, pex, pg}) : EV.EV.Tr} =
        Equal.cong(U32, EV.EV.Tr, z => PS.vset3(m, z, T{plb, pex, pg}), dst,
          dstn, edst)
      +eupd : {PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j)
               == PS.upd(kn, T{plb, pex, pg}, PS.tris(m, base, 1n+j))
               : +List<PS.Tri>} =
        Equal.trans(+List<PS.Tri>,
          PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j),
          PS.tris(PS.vset3(m, dstn, T{plb, pex, pg}), base, 1n+j),
          PS.upd(kn, T{plb, pex, pg}, PS.tris(m, base, 1n+j)),
          Equal.cong(EV.EV.Tr, +List<PS.Tri>, z => PS.tris(z, base, 1n+j),
            PS.vset3(m, dst, T{plb, pex, pg}),
            PS.vset3(m, dstn, T{plb, pex, pg}), eview), eupd0)
      +eu1 : {PS.upd(kn, T{plb, pex, pg}, PS.tris(m, base, 1n+j))
              == PS.upd(kn, prev, PS.tris(m, base, 1n+j)) : +List<PS.Tri>} =
        Equal.cong(PS.Tri, +List<PS.Tri>,
          z => PS.upd(kn, z, PS.tris(m, base, 1n+j)), T{plb, pex, pg}, prev,
          ekey)
      +eu2 : {PS.upd(kn, prev, PS.tris(m, base, 1n+j))
              == PS.upd(kn, prev, PS.app(PS.tak(kn, xs),
                   ht <> PS.drp(kn, xs))) : +List<PS.Tri>} =
        Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => PS.upd(kn, prev, z),
          PS.tris(m, base, 1n+j),
          PS.app(PS.tak(kn, xs), ht <> PS.drp(kn, xs)), hcontent)
      +eu3 : {PS.upd(1n+kp, prev, PS.app(PS.tak(1n+kp, xs),
                 ht <> PS.drp(1n+kp, xs)))
              == PS.app(PS.tak(kp, xs), prev <> PS.drp(kp, xs))
              : +List<PS.Tri>} =
        PS.upd_shift(kp, xs, ht, prev, {==}, hin)
      +eupdp : {PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j)
                == PS.upd(kn, prev, PS.tris(m, base, 1n+j))
                : +List<PS.Tri>} =
        Equal.trans(+List<PS.Tri>,
          PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j),
          PS.upd(kn, T{plb, pex, pg}, PS.tris(m, base, 1n+j)),
          PS.upd(kn, prev, PS.tris(m, base, 1n+j)), eupd, eu1)
      +econt : {PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j)
                == PS.app(PS.tak(kp, xs), prev <> PS.drp(kp, xs))
                : +List<PS.Tri>} =
        Equal.trans(+List<PS.Tri>,
          PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j),
          PS.upd(kn, prev, PS.tris(m, base, 1n+j)),
          PS.app(PS.tak(kp, xs), prev <> PS.drp(kp, xs)), eupdp,
          Equal.trans(+List<PS.Tri>,
            PS.upd(kn, prev, PS.tris(m, base, 1n+j)),
            PS.upd(kn, prev, PS.app(PS.tak(kn, xs), ht <> PS.drp(kn, xs))),
            PS.app(PS.tak(kp, xs), prev <> PS.drp(kp, xs)), eu2, eu3))
      +hgp : {PS.tgt_b(prev, T{klb, kex, kg}) == True{} : Bool} =
        Equal.trans(Bool, PS.tgt_b(prev, T{klb, kex, kg}),
          PS.tgt_b(T{plb, pex, pg}, T{klb, kex, kg}), True{},
          Equal.cong(PS.Tri, Bool, z => PS.tgt_b(z, T{klb, kex, kg}), prev,
            T{plb, pex, pg}, Equal.sym(PS.Tri, T{plb, pex, pg}, prev, ekey)),
          hgt)
      +hg2 : {PS.gt_all(T{klb, kex, kg}, prev <> PS.drp(kn, xs)) == True{}
              : Bool} =
        PS.gt_all_cons(PS.drp(kn, xs), T{klb, kex, kg}, prev, hgp, hg)
      +edr : {PS.drp(kp, xs) == prev <> PS.drp(kn, xs) : +List<PS.Tri>} =
        PS.drp_cons(kp, xs, hkplen)
      +hg3 : {PS.gt_all(T{klb, kex, kg}, PS.drp(kp, xs)) == True{} : Bool} =
        Equal.trans(Bool, PS.gt_all(T{klb, kex, kg}, PS.drp(kp, xs)),
          PS.gt_all(T{klb, kex, kg}, prev <> PS.drp(kn, xs)), True{},
          Equal.cong(+List<PS.Tri>, Bool,
            z => PS.gt_all(T{klb, kex, kg}, z), PS.drp(kp, xs),
            prev <> PS.drp(kn, xs), edr), hg2)
      +k2 : U32 = U32.sub(k, 1)
      +ek2 : {k2 == U32.from_nat(kp) : U32} = PS.sub_one_of(k, kp, hk)
      +i4 : U32 = U32.add(base, U32.mul(U32.sub(k2, 1), 3))
                  TW.TW.set_use(
                    q => PS.GenS(1n+f, P4{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x, m0, d),
                    a, dst, plb, m, evm,
                    b1 => e1 => ev1 =>
                      TW.TW.set_use(
                        q => PS.GenS(1n+f, P4{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x, m0, d),
                        b1, U32.inc(dst), pex, EV.EV.vset(m, dst, plb), ev1,
                        b2 => e2 => ev2 =>
                          TW.TW.set_use(
                            q => PS.GenS(1n+f, P4{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x, m0, d),
                            b2, U32.inc(U32.inc(dst)), pg,
                            EV.EV.vset(EV.EV.vset(m, dst, plb), U32.inc(dst), pex),
                            ev2,
                            b3 => e3 => ev3 =>
                  +ec3 : {b3 == Array.set(U32, b2, U32.inc(U32.inc(dst)), pg)
                          : Array<U32>} = e3
                  +ec2 : {Array.set(U32, b2, U32.inc(U32.inc(dst)), pg)
                          == Array.set(U32,
                               Array.set(U32, b1, U32.inc(dst), pex),
                               U32.inc(U32.inc(dst)), pg) : Array<U32>} =
                    Equal.cong(Array<U32>, Array<U32>,
                      z => Array.set(U32, z, U32.inc(U32.inc(dst)), pg), b2,
                      Array.set(U32, b1, U32.inc(dst), pex), e2)
                  +ec1 : {Array.set(U32, Array.set(U32, b1, U32.inc(dst), pex),
                            U32.inc(U32.inc(dst)), pg)
                          == Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg) : Array<U32>} =
                    Equal.cong(Array<U32>, Array<U32>,
                      z => Array.set(U32, z, U32.inc(U32.inc(dst)), pg),
                      Array.set(U32, b1, U32.inc(dst), pex),
                      Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst),
                        pex),
                      Equal.cong(Array<U32>, Array<U32>,
                        z => Array.set(U32, z, U32.inc(dst), pex), b1,
                        Array.set(U32, a, dst, plb), e1))
                  +earr : {b3 == Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg) : Array<U32>} =
                    Equal.trans(Array<U32>, b3,
                      Array.set(U32, b2, U32.inc(U32.inc(dst)), pg), Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg),
                      ec3,
                      Equal.trans(Array<U32>,
                        Array.set(U32, b2, U32.inc(U32.inc(dst)), pg),
                        Array.set(U32, Array.set(U32, b1, U32.inc(dst), pex),
                          U32.inc(U32.inc(dst)), pg),
                        Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg), ec2, ec1))
                  +hf3 : {EV.EV.vget(PS.vset3(m, dst, T{plb, pex, pg}), x) == EV.EV.vget(m, x) : U32} =
                    PS.frame3(d, m, dst, T{plb, pex, pg}, x, hd, hlt, hz0, hz1,
                      hz2, hzx, hne)
                  +hd3 : EV.EV.TDepth(d, PS.vset3(m, dst, T{plb, pex, pg})) =
                    PS.vset3_depth(d, m, dst, T{plb, pex, pg}, hd)
                  +hfr5 : {EV.EV.vget(PS.vset3(m, dst, T{plb, pex, pg}), x)
                           == EV.EV.vget(m0, x) : U32} =
                    Equal.trans(U32, EV.EV.vget(PS.vset3(m, dst, T{plb, pex, pg}), x),
                      EV.EV.vget(m, x), EV.EV.vget(m0, x), hf3, fr)
                  +ek2b : {k2 == U32.from_nat(1n+kq) : U32} = ek2
                  +ekq : {U32.sub(k2, 1) == U32.from_nat(kq) : U32} =
                    PS.sub_one_of(k2, kq, ek2b)
                  +i4v : U32 = U32.add(base, U32.mul(U32.from_nat(kq), 3))
                  +ei4 : {i4 == i4v : U32} =
                    Equal.cong(U32, U32, z => U32.add(base, U32.mul(z, 3)),
                      U32.sub(k2, 1), U32.from_nat(kq), ekq)
                  +hkle : {Nat.is_le(kp, j) == True{} : Bool} =
                    NatProof.Nat.is_le_trans(kp, 1n+kp, j,
                      NatProof.Nat.is_le_of_lt(kp, 1n+kp,
                        NatProof.Nat.is_lt_succ_self(kp)), hknj)
                  +hkq : {Nat.is_lt(kq, 1n+j) == True{} : Bool} =
                    NatProof.Nat.is_lt_le_trans(kq, 1n+kq, 1n+j,
                      NatProof.Nat.is_lt_succ_self(kq),
                      NatProof.Nat.is_le_of_lt(1n+kq, 1n+j,
                        NatProof.Nat.is_lt_succ_of_le(kp, j, hkle)))
                  +hin2 : {Nat.is_le(1n+kq, PS.len(xs)) == True{} : Bool} =
                    NatProof.Nat.is_le_trans(1n+kq, 1n+kp, PS.len(xs),
                      NatProof.Nat.is_le_of_lt(1n+kq, 1n+kp,
                        NatProof.Nat.is_lt_succ_self(1n+kq)), hin)
                  +hkqkp : {Nat.is_lt(kq, 1n+kp) == True{} : Bool} =
                    NatProof.Nat.is_lt_le_trans(kq, 1n+kq, 1n+kp,
                      NatProof.Nat.is_lt_succ_self(kq),
                      NatProof.Nat.is_le_of_lt(1n+kq, 1n+kp,
                        NatProof.Nat.is_lt_succ_self(1n+kq)))
                  TW.TW.read_use(
                    q => PS.GenS(1n+f, P4{}, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x, m0, d),
                    b3, i4, PS.vset3(m, dst, T{plb, pex, pg}), ev3,
                    a5 => w5 => e04 => ev5 => ew5 =>
                      +e1r : {w5 == EV.EV.vget(PS.vset3(m, dst, T{plb, pex, pg}), i4v) : U32} =
                        Equal.trans(U32, w5, EV.EV.vget(PS.vset3(m, dst, T{plb, pex, pg}), i4),
                          EV.EV.vget(PS.vset3(m, dst, T{plb, pex, pg}), i4v), ew5,
                          Equal.cong(U32, U32, z => EV.EV.vget(PS.vset3(m, dst, T{plb, pex, pg}), z), i4,
                            i4v, ei4))
                      +e2r : {EV.EV.vget(PS.vset3(m, dst, T{plb, pex, pg}), i4v)
                              == PS.lb(PS.nth(kq, PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j)))
                              : U32} =
                        PS.read_lb(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j, kq, hkq)
                      +hlenk : {PS.len(PS.tak(kn, xs)) == kn : Nat} =
                    PS.len_tak(kn, xs, hin)
                  +hkqt : {Nat.is_lt(kq, PS.len(PS.tak(kn, xs))) == True{}
                           : Bool} =
                    Equal.trans(Bool,
                      Nat.is_lt(kq, PS.len(PS.tak(kn, xs))),
                      Nat.is_lt(kq, kn), True{},
                      Equal.cong(Nat, Bool, z => Nat.is_lt(kq, z),
                        PS.len(PS.tak(kn, xs)), kn, hlenk), hkqkp)
                  +en4 : {PS.nth(kq, PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j))
                              == PS.nth(kq, xs) : PS.Tri} =
                        Equal.trans(PS.Tri,
                          PS.nth(kq, PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j)),
                          PS.nth(kq, PS.upd(1n+kp, prev,
                            PS.tris(m, base, 1n+j))),
                          PS.nth(kq, xs),
                          Equal.cong(+List<PS.Tri>, PS.Tri, z => PS.nth(kq, z),
                            PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base, 1n+j),
                            PS.upd(1n+kp, prev, PS.tris(m, base, 1n+j)), eupdp),
                          Equal.trans(PS.Tri,
                            PS.nth(kq, PS.upd(1n+kp, prev,
                              PS.tris(m, base, 1n+j))),
                            PS.nth(kq, PS.tris(m, base, 1n+j)),
                            PS.nth(kq, xs),
                            PS.nth_upd_lt(1n+kp, PS.tris(m, base, 1n+j), prev,
                              kq, hkqkp),
                            Equal.trans(PS.Tri,
                              PS.nth(kq, PS.tris(m, base, 1n+j)),
                              PS.nth(kq, PS.app(PS.tak(kn, xs),
                                ht <> PS.drp(kn, xs))),
                              PS.nth(kq, xs),
                              Equal.cong(+List<PS.Tri>, PS.Tri,
                                z => PS.nth(kq, z), PS.tris(m, base, 1n+j),
                                PS.app(PS.tak(kn, xs), ht <> PS.drp(kn, xs)),
                                hcontent),
                              Equal.trans(PS.Tri,
                                PS.nth(kq, PS.app(PS.tak(kn, xs),
                                  ht <> PS.drp(kn, xs))),
                                PS.nth(kq, PS.tak(kn, xs)),
                                PS.nth(kq, xs),
                                PS.nth_app_lt(PS.tak(kn, xs),
                                  ht <> PS.drp(kn, xs), kq, hkqt),
                                PS.nth_tak(kn, kq, xs, hkqkp)))))
                      +hw5 : {w5 == PS.lb(PS.nth(kq, xs)) : U32} =
                        Equal.trans(U32, w5,
                          EV.EV.vget(PS.vset3(m, dst, T{plb, pex, pg}), i4v),
                          PS.lb(PS.nth(kq, xs)), e1r,
                          Equal.trans(U32,
                            EV.EV.vget(PS.vset3(m, dst, T{plb, pex, pg}), i4v),
                            PS.lb(PS.nth(kq,
                              PS.tris(PS.vset3(m, dst, T{plb, pex, pg}), base,
                                1n+j))),
                            PS.lb(PS.nth(kq, xs)), e2r,
                            Equal.cong(PS.Tri, U32, PS.lb,
                              PS.nth(kq,
                                PS.tris(PS.vset3(m, dst, T{plb, pex, pg}),
                                  base, 1n+j)), PS.nth(kq, xs), en4)))
                      +etf5 : {PS.tri_at(PS.vset3(m, dst, T{plb, pex, pg}), base,
                                  U32.from_nat(1n+j))
                               == PS.tri_at(m0, base, U32.from_nat(1n+j))
                               : PS.Tri} =
                        Equal.trans(PS.Tri,
                          PS.tri_at(PS.vset3(m, dst, T{plb, pex, pg}), base,
                            U32.from_nat(1n+j)),
                          PS.tri_at(m, base, U32.from_nat(1n+j)),
                          PS.tri_at(m0, base, U32.from_nat(1n+j)),
                          PS.tf_hi(d, m, base, j, kn, dst, T{plb, pex, pg}, p,
                            B, hd, hlt, hd30, hzb, hp, hcnt, h3n, hbn, hkb, ei,
                            {==}, hknx),
                          etf)
                      +inv5 : PS.InsInv(P1{}, PS.kpred(kn), xs, PS.vset3(m, dst, T{plb, pex, pg}), a5, w5, 0,
                        0, 0, T{klb, kex, kg}, base, m0, j) = Arr.DPair{ev5, Arr.DPair{hw5, etf5}}
                      +ezero : {A.eq01(k2, 0) == 0 : U32} =
                        PS.eq01_pos(p, 1n+kq, k2, PS.p_lt32(p, hp),
                          PS.hknp_pred(kp, p, hknp, PS.p_lt32(p, hp)), ek2b,
                          {==})
                      +esel : {A.sel(A.eq01(k2, 0), 5, 1) == 1 : U32} =
                        Equal.trans(U32, A.sel(A.eq01(k2, 0), 5, 1),
                          A.sel(0, 5, 1), 1,
                          Equal.cong(U32, U32, z => A.sel(z, 5, 1),
                            A.eq01(k2, 0), 0, ezero), FA.FA.sel_false(5, 1))
                      +hkle2 : {Nat.is_le(kp, j) == True{} : Bool} = hkle
                      +hd51 : {Nat.is_le(PS.sneed(P1{}, PS.kpred(kn)), f)
                                == True{} : Bool} =
                        NatProof.Nat.le_fuel(PS.sneed(P1{}, PS.kpred(kn)),
                          PS.sneed(P4{}, kn), f, PS.need_shift(kp), hb)
                                        PS.recode(j, xs, klb, kex, kg, base, x, m0, d,
                    P.ins_go(f, 1, k2, klb, kex, kg, base, 0, 0, 0, (a5, w5)),
                    P.ins_go(1n+f, 4, k, klb, kex, kg, base, plb, pex, pg, (a, v)),
                    Equal.sym(Array<U32>,
                      P.ins_go(f, A.sel(A.eq01(k2, 0), 5, 1), k2, klb, kex, kg,
                        base, 0, 0, 0, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg), i4)),
                      P.ins_go(f, 1, k2, klb, kex, kg, base, 0, 0, 0,
                        (a5, w5)),
                      PS.code_next(f, k2, klb, kex, kg, base, 0, 0, 0,
                        A.sel(A.eq01(k2, 0), 5, 1), 1, esel,
                        Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg), i4), (a5, w5),
                        Equal.trans(Array<U32> & U32, (a5, w5),
                          Array.get(U32, b3, i4), Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg), i4),
                          e04,
                          Equal.cong(Array<U32>, Array<U32> & U32,
                            z => Array.get(U32, z, i4), b3, Array.set(U32, Array.set(U32, Array.set(U32, a, dst, plb), U32.inc(dst), pex), U32.inc(U32.inc(dst)), pg), earr)))),
                    c1(a5, w5, hfr5, inv5, hkle2, ek2, hg3, econt, {==}, hd51))))))

# A list bounded by a key has every prefix bounded by it.
def PS.le_all_prefix(+key: PS.Tri, xs: +List<PS.Tri>, +ys: +List<PS.Tri>,
    +h: {PS.le_all(key, PS.app(xs, ys)) == True{} : Bool}) ->
  {PS.le_all(key, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+hd, +tl}:
      Logic.Proof.and_intro(PS.le(hd, key), PS.le_all(key, tl),
        Logic.Proof.and_true_l(PS.le(hd, key), PS.le_all(key, PS.app(tl, ys)),
          h),
        PS.le_all_prefix(key, tl, ys,
          Logic.Proof.and_true_r(PS.le(hd, key),
            PS.le_all(key, PS.app(tl, ys)), h)))

# ---------------------------------------------------------------------------
# The insertion loop
# ---------------------------------------------------------------------------
#
# The machine: fuel first and then the phase, one branch per phase. Every
# branch is a step lemma, and the recursive call is the continuation the step
# hands its read to. The fuel hypothesis says the phase's bound is met, so a
# run never stops before its write.

def PS.ins_gen(+fuel: Nat, +ph: PS.Ph, +k: U32, +klb: U32, +kex: U32,
    +kg: U32, +base: U32, +plb: U32, +pex: U32, +pg: U32, a: Array<U32>,
    +v: U32, +d: Nat, +m: EV.EV.Tr, +hd: EV.EV.TDepth(d, m), +x: U32,
    +m0: EV.EV.Tr, +fr: {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32},
    +j: Nat, +xs: +List<PS.Tri>, +ht: PS.Tri, +kn: Nat,
    +hk: {k == U32.from_nat(kn) : U32},
    +hlen: {PS.len(xs) == j : Nat},
    +hknj: {Nat.is_le(kn, j) == True{} : Bool},
    +hs: {PS.Sorted(xs) == True{} : Bool},
    +hg: {PS.gt_all(T{klb, kex, kg}, PS.drp(kn, xs)) == True{} : Bool},
    +hcontent: {PS.tris(m, base, 1n+j)
                == PS.app(PS.tak(kn, xs), ht <> PS.drp(kn, xs))
                : +List<PS.Tri>},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +p: Nat, +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hcnt: {Nat.is_lt(1n+j, FT.FT.pow2(p)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +h3n: {Nat.is_lt(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbn: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)), 2n),
                    FT.FT.pow2(d)) == True{} : Bool},
    +hknp: {Nat.is_lt(kn, FT.FT.pow2(p)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(kn, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hknx: {Nat.is_lt(kn, 1n+j) == True{} : Bool},
    +hout: {PS.outside(x, base, 1n+j) == True{} : Bool},
    +hzxs: {PS.zfall(d, xs) == True{} : Bool},
    +hzkey: {PS.zf3d(d, T{klb, kex, kg}) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hpos: PS.Pos(ph, kn),
    +dec: Bool,
    +edec: PS.Dec(ph, dec, klb, kex, kg, plb, pex, pg, v),
    +sh: PS.Shift(ph, klb, kex, kg, plb, pex, pg),
    +hb: {Nat.is_le(PS.sneed(ph, kn), fuel) == True{} : Bool},
    inv: PS.InsInv(ph, kn, xs, m, a, v, plb, pex, pg, T{klb, kex, kg}, base, m0, j)) ->
  PS.GenS(fuel, ph, k, klb, kex, kg, base, plb, pex, pg, (a, v), j, xs, x, m0, d):
  match fuel:
    case 0n:
      PS.ins_halt(ph, k, klb, kex, kg, base, plb, pex, pg, a, v, j, xs, x, m0,
        kn, hb, d)
    case 1n+f:
      match ph:
        case P0{}:
          PS.p0_step(f, k, klb, kex, kg, base, plb, pex, pg, a, v, d, m, x, m0,
            j, xs, ht, kn, hk, hlen, hknj, hcontent, hpos, p, hp, hknp, hb,
            inv,
            b => w => inv1 => hb1 =>
              +w : U32 = w
              PS.ins_gen(f, P1{}, k, klb, kex, kg, base, 0, 0, 0, b, w,
                d, m, hd, x, m0, fr, j, xs, ht, kn, hk, hlen, hknj,
                hs, hg, hcontent, hlt, hd30, hzb, p, hp, hcnt, h3d, hbd, h3n, hbn,
                hknp, hk3, hkb, hknx, hout, hzxs, hzkey, hzx, hpos,
                PS.tgt_b(T{0, 0, w}, T{klb, kex, kg}), Unit{}, Unit{}, hb1, inv1))
        case P1{}:
          PS.p1_step(f, k, klb, kex, kg, base, plb, pex, pg, a, v, d, m, x, m0,
            j, xs, ht, kn, hk, hlen, hknj, hcontent, hpos, hb, inv,
            b => w => inv2 => hb2 =>
              +w : U32 = w
              PS.ins_gen(f, P2{}, k, klb, kex, kg, base, v, 0, 0, b, w,
                d, m, hd, x, m0, fr, j, xs, ht, kn, hk, hlen, hknj,
                hs, hg, hcontent, hlt, hd30, hzb, p, hp, hcnt, h3d, hbd, h3n, hbn,
                hknp, hk3, hkb, hknx, hout, hzxs, hzkey, hzx, hpos,
                PS.tgt_b(T{v, 0, w}, T{klb, kex, kg}), Unit{}, Unit{}, hb2, inv2))
        case P2{}:
          PS.p2_step(f, k, klb, kex, kg, base, plb, pex, pg, a, v, d, m, x, m0,
            j, xs, ht, kn, hk, hlen, hknj, hcontent, hpos, hb, inv,
            b => w => inv3 => dec3 => edec3 => hb3 =>
              +w : U32 = w
              PS.ins_gen(f, P3{}, k, klb, kex, kg, base, plb, v, 0, b, w,
                d, m, hd, x, m0, fr, j, xs, ht, kn, hk, hlen, hknj,
                hs, hg, hcontent, hlt, hd30, hzb, p, hp, hcnt, h3d, hbd, h3n, hbn,
                hknp, hk3, hkb, hknx, hout, hzxs, hzkey, hzx, hpos,
                dec3, edec3, Unit{}, hb3, inv3))
        case P3{}:
          PS.p3_step(dec, f, k, klb, kex, kg, base, plb, pex, pg, a, v, d, m, x,
            m0, j, xs, kn, hk, hlen, hknj, hzxs, hzkey, hs, hlt, hd30, edec, hpos,
            hb, inv,
            b => w => hgt4 => inv4 => hb4 =>
              +w : U32 = w
              PS.ins_gen(f, P4{}, k, klb, kex, kg, base, plb, pex, v, b, w,
                d, m, hd, x, m0, fr, j, xs, ht, kn, hk, hlen, hknj,
                hs, hg, hcontent, hlt, hd30, hzb, p, hp, hcnt, h3d, hbd, h3n, hbn,
                hknp, hk3, hkb, hknx, hout, hzxs, hzkey, hzx, hpos,
                PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}), Unit{}, hgt4, hb4, inv4),
            b => w => inv5 => hb5 =>
              +w : U32 = w
              PS.ins_gen(f, P5{}, k, klb, kex, kg, base, plb, pex, v, b, w,
                d, m, hd, x, m0, fr, j, xs, ht, kn, hk, hlen, hknj,
                hs, hg, hcontent, hlt, hd30, hzb, p, hp, hcnt, h3d, hbd, h3n, hbn,
                hknp, hk3, hkb, hknx, hout, hzxs, hzkey, hzx, Unit{},
                PS.tgt_b(T{plb, pex, v}, T{klb, kex, kg}), Unit{}, Unit{}, hb5, inv5))
        case P4{}:
          PS.p4_step(f, k, klb, kex, kg, base, plb, pex, pg, a, v, d, m, hd, x,
            m0, fr, j, xs, ht, kn, hk, hlen, hknj, hg, hcontent, sh, hlt, hd30,
            hzb, p, hp, hcnt, h3d, hbd, h3n, hbn, hknp, hk3, hkb, hknx, hout, hzx,
            hpos, hb, inv,
            b => w => hfr1 => inv1 => hnj1 => hk1 => hg1 => hc1 => hp1 =>
              hb1 =>
              +w : U32 = w
              +hp0 : {Nat.is_lt(0n, kn) == True{} : Bool} = hpos
              +esk : {Nat.add(1n, PS.kpred(kn)) == kn : Nat} =
                PS.succ_kpred(kn, hp0)
              +hknp1 : {Nat.is_lt(Nat.add(1n, PS.kpred(kn)), FT.FT.pow2(p))
                        == True{} : Bool} =
                Equal.trans(Bool,
                  Nat.is_lt(Nat.add(1n, PS.kpred(kn)), FT.FT.pow2(p)),
                  Nat.is_lt(kn, FT.FT.pow2(p)), True{},
                  Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(p)),
                    Nat.add(1n, PS.kpred(kn)), kn, esk), hknp)
              +hk31 : {Nat.is_lt(Nat.mul(Nat.add(1n, PS.kpred(kn)), 3n),
                         FT.FT.pow2(d)) == True{} : Bool} =
                Equal.trans(Bool,
                  Nat.is_lt(Nat.mul(Nat.add(1n, PS.kpred(kn)), 3n),
                    FT.FT.pow2(d)),
                  Nat.is_lt(Nat.mul(kn, 3n), FT.FT.pow2(d)), True{},
                  Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.mul(z, 3n),
                      FT.FT.pow2(d)), Nat.add(1n, PS.kpred(kn)), kn, esk), hk3)
              +hkb1 : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
                          Nat.mul(Nat.add(1n, PS.kpred(kn)), 3n)), 2n),
                         FT.FT.pow2(d)) == True{} : Bool} =
                Equal.trans(Bool,
                  Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
                      Nat.mul(Nat.add(1n, PS.kpred(kn)), 3n)), 2n),
                    FT.FT.pow2(d)),
                  Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(kn, 3n)),
                    2n), FT.FT.pow2(d)), True{},
                  Equal.cong(Nat, Bool,
                    z => Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
                        Nat.mul(z, 3n)), 2n), FT.FT.pow2(d)),
                    Nat.add(1n, PS.kpred(kn)), kn, esk), hkb)
              +hkj : {Nat.is_lt(PS.kpred(kn), j) == True{} : Bool} =
                NatProof.Nat.is_lt_le_trans(PS.kpred(kn), kn, j,
                  PS.lt_kpred(kn, hp0), hknj)
              +hkplen : {Nat.is_lt(PS.kpred(kn), PS.len(xs)) == True{}
                          : Bool} =
                PS.lt_eq_r(PS.kpred(kn), j, PS.len(xs),
                  Equal.sym(Nat, PS.len(xs), j, hlen), hkj)
              +etak : {PS.tak(kn, xs)
                        == PS.app(PS.tak(PS.kpred(kn), xs),
                             PS.nth(PS.kpred(kn), xs) <> Nil{})
                        : +List<PS.Tri>} =
                Equal.trans(+List<PS.Tri>, PS.tak(kn, xs),
                  PS.tak(Nat.add(1n, PS.kpred(kn)), xs),
                  PS.app(PS.tak(PS.kpred(kn), xs),
                    PS.nth(PS.kpred(kn), xs) <> Nil{}),
                  Equal.cong(Nat, +List<PS.Tri>, z => PS.tak(z, xs), kn,
                    Nat.add(1n, PS.kpred(kn)),
                    Equal.sym(Nat, Nat.add(1n, PS.kpred(kn)), kn, esk)),
                  PS.tak_snoc(PS.kpred(kn), xs, hkplen))
              +hknxp : {Nat.is_lt(PS.kpred(kn), 1n+j) == True{} : Bool} =
                NatProof.Nat.is_lt_le_trans(PS.kpred(kn), kn, 1n+j,
                  PS.lt_kpred(kn, hp0),
                  NatProof.Nat.is_le_of_lt(kn, 1n+j, hknx))
              +hdp : {Nat.is_lt(p, 32n) == True{} : Bool} = PS.p_lt32(p, hp)
              PS.ins_gen(f, P1{}, U32.sub(k, 1), klb, kex, kg, base,
                  0, 0, 0, b, w, d, PS.vset3(m, U32.add(base, U32.mul(k, 3)), T{plb, pex, pg}), PS.vset3_depth(d, m, U32.add(base, U32.mul(k, 3)), T{plb, pex, pg}, hd), x, m0, hfr1, j, xs,
                  PS.nth(PS.kpred(kn), xs), PS.kpred(kn), hk1, hlen, hnj1, hs, hg1, hc1, hlt,
                  hd30, hzb, p, hp, hcnt, h3d, hbd, h3n, hbn, PS.hknp_pred(PS.kpred(kn), p, hknp1, hdp), PS.hk3_pred(PS.kpred(kn), d, hk31), PS.hkb_pred(PS.kpred(kn), base, d, hkb1),
                  hknxp, hout, hzxs, hzkey, hzx, hp1, PS.tgt_b(T{0, 0, w}, T{klb, kex, kg}), Unit{}, Unit{},
                  hb1, inv1),
            b => w => hfr5 => inv5 => hk5 => hnj5 => hg5 => hc5 =>
              hnp5 => hk35 => hkb5 => hkx5 => hb5 =>
              +w : U32 = w
              PS.ins_gen(f, P5{}, U32.sub(k, 1), klb, kex, kg, base,
                  0, 0, 0, b, w, d, PS.vset3(m, U32.add(base, U32.mul(k, 3)), T{plb, pex, pg}), PS.vset3_depth(d, m, U32.add(base, U32.mul(k, 3)), T{plb, pex, pg}, hd), x, m0, hfr5, j, xs,
                  PS.nth(PS.kpred(kn), xs), PS.kpred(kn), hk5, hlen, hnj5, hs, hg5, hc5, hlt,
                  hd30, hzb, p, hp, hcnt, h3d, hbd, h3n, hbn, hnp5, hk35, hkb5,
                  hkx5, hout, hzxs, hzkey, hzx, Unit{}, PS.tgt_b(T{0, 0, w}, T{klb, kex, kg}), Unit{}, Unit{},
                  hb5, inv5))
        case P5{}:
          PS.p5_code(f, k, klb, kex, kg, base, plb, pex, pg, a, v, d, m, hd,
            x, m0, fr, j, xs, ht, kn, inv, hk, hlen, hknj, hcontent, hg, hlt,
            hd30, hzb, p, hp, hcnt, h3d, hbd, h3n, hbn, hknp, hk3, hkb, hknx, hout, hzx)

# ---------------------------------------------------------------------------
# The sort loop
# ---------------------------------------------------------------------------
#
# `P.sort_go` walks j = 1..count-1. At turn j it reads the tuple at slot j,
# inserts it into the sorted prefix before it with `ins_go`, and moves on. The
# machine below threads that as a phase enumeration over the sort's own phases
# 0..4 and 9, and its state is the prefix list, the key's cells read so far and
# the tuple at the slot the next turn will read.

def PS.tak_len(xs: +List<PS.Tri>) ->
  {PS.tak(PS.len(xs), xs) == xs : +List<PS.Tri>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => h <> z,
        PS.tak(PS.len(t), t), t, PS.tak_len(t))

def PS.drp_len(xs: +List<PS.Tri>) ->
  {PS.drp(PS.len(xs), xs) == Nil{} : +List<PS.Tri>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, +t}:
      PS.drp_len(t)

# The prefix read of a buffer's first `jn` tuples is the prefix itself.
def PS.tak_tris(+m: EV.EV.Tr, +base: U32, +jn: Nat) ->
  {PS.tak(jn, PS.tris(m, base, jn)) == PS.tris(m, base, jn) : +List<PS.Tri>}:
  Equal.trans(+List<PS.Tri>, PS.tak(jn, PS.tris(m, base, jn)),
    PS.tak(PS.len(PS.tris(m, base, jn)), PS.tris(m, base, jn)),
    PS.tris(m, base, jn),
    Equal.cong(Nat, +List<PS.Tri>, z => PS.tak(z, PS.tris(m, base, jn)), jn,
      PS.len(PS.tris(m, base, jn)),
      Equal.sym(Nat, PS.len(PS.tris(m, base, jn)), jn,
        PS.tris_len(m, base, jn))),
    PS.tak_len(PS.tris(m, base, jn)))

def PS.drp_tris(+m: EV.EV.Tr, +base: U32, +jn: Nat) ->
  {PS.drp(jn, PS.tris(m, base, jn)) == Nil{} : +List<PS.Tri>}:
  Equal.trans(+List<PS.Tri>, PS.drp(jn, PS.tris(m, base, jn)),
    PS.drp(PS.len(PS.tris(m, base, jn)), PS.tris(m, base, jn)), Nil{},
    Equal.cong(Nat, +List<PS.Tri>, z => PS.drp(z, PS.tris(m, base, jn)), jn,
      PS.len(PS.tris(m, base, jn)),
      Equal.sym(Nat, PS.len(PS.tris(m, base, jn)), jn,
        PS.tris_len(m, base, jn))),
    PS.drp_len(PS.tris(m, base, jn)))

# One more tuple of a prefix: the pure sort of `jn+1` tuples is the key at that
# position inserted into the sort of the first `jn`.
def PS.isort_step(+xs: +List<PS.Tri>, +jn: Nat,
    +hjn: {Nat.is_lt(jn, PS.len(xs)) == True{} : Bool}) ->
  {PS.isort(PS.tak(1n+jn, xs))
   == PS.ins(PS.nth(jn, xs), PS.isort(PS.tak(jn, xs))) : +List<PS.Tri>}:
  +e1 : {PS.tak(1n+jn, xs)
         == PS.app(PS.tak(jn, xs), PS.nth(jn, xs) <> Nil{})
         : +List<PS.Tri>} =
    PS.tak_snoc(jn, xs, hjn)
  Equal.trans(+List<PS.Tri>, PS.isort(PS.tak(1n+jn, xs)),
    PS.isort(PS.app(PS.tak(jn, xs), PS.nth(jn, xs) <> Nil{})),
    PS.ins(PS.nth(jn, xs), PS.isort(PS.tak(jn, xs))),
    Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => PS.isort(z),
      PS.tak(1n+jn, xs),
      PS.app(PS.tak(jn, xs), PS.nth(jn, xs) <> Nil{}), e1),
    PS.isort_app1(PS.tak(jn, xs), PS.nth(jn, xs)))

# The content form the insertion reads at a hole at the end of the prefix: the
# first `jn+1` tuples are that prefix with the key read from slot `jn` at the
# end.
def PS.ins_content(+m: EV.EV.Tr, +base: U32, +jn: Nat) ->
  {PS.tris(m, base, 1n+jn)
   == PS.app(PS.tak(jn, PS.tris(m, base, jn)),
        PS.tri_at(m, base, U32.from_nat(jn))
        <> PS.drp(jn, PS.tris(m, base, jn))) : +List<PS.Tri>}:
  +etk : {PS.tak(jn, PS.tris(m, base, jn)) == PS.tris(m, base, jn)
          : +List<PS.Tri>} =
    PS.tak_tris(m, base, jn)
  +edr : {PS.drp(jn, PS.tris(m, base, jn)) == Nil{} : +List<PS.Tri>} =
    PS.drp_tris(m, base, jn)
  +e1 : {PS.tris(m, base, jn) == PS.tak(jn, PS.tris(m, base, jn))
         : +List<PS.Tri>} =
    Equal.sym(+List<PS.Tri>, PS.tak(jn, PS.tris(m, base, jn)),
      PS.tris(m, base, jn), etk)
  +e2 : {PS.tri_at(m, base, U32.from_nat(jn)) <> Nil{}
         == PS.tri_at(m, base, U32.from_nat(jn))
            <> PS.drp(jn, PS.tris(m, base, jn)) : +List<PS.Tri>} =
    Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
      y => PS.tri_at(m, base, U32.from_nat(jn)) <> y, Nil{},
      PS.drp(jn, PS.tris(m, base, jn)),
      Equal.sym(+List<PS.Tri>, PS.drp(jn, PS.tris(m, base, jn)), Nil{}, edr))
  +e3 : {PS.app(PS.tris(m, base, jn),
            PS.tri_at(m, base, U32.from_nat(jn)) <> Nil{})
         == PS.app(PS.tak(jn, PS.tris(m, base, jn)),
            PS.tri_at(m, base, U32.from_nat(jn)) <> Nil{})
         : +List<PS.Tri>} =
    Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
      y => PS.app(y, PS.tri_at(m, base, U32.from_nat(jn)) <> Nil{}),
      PS.tris(m, base, jn), PS.tak(jn, PS.tris(m, base, jn)), e1)
  +e4 : {PS.app(PS.tak(jn, PS.tris(m, base, jn)),
            PS.tri_at(m, base, U32.from_nat(jn)) <> Nil{})
         == PS.app(PS.tak(jn, PS.tris(m, base, jn)),
            PS.tri_at(m, base, U32.from_nat(jn))
            <> PS.drp(jn, PS.tris(m, base, jn))) : +List<PS.Tri>} =
    Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
      y => PS.app(PS.tak(jn, PS.tris(m, base, jn)), y),
      PS.tri_at(m, base, U32.from_nat(jn)) <> Nil{},
      PS.tri_at(m, base, U32.from_nat(jn))
      <> PS.drp(jn, PS.tris(m, base, jn)), e2)
  +e5 : {PS.snoc(PS.tris(m, base, jn), PS.tri_at(m, base, U32.from_nat(jn)))
         == PS.app(PS.tris(m, base, jn),
            PS.tri_at(m, base, U32.from_nat(jn)) <> Nil{})
         : +List<PS.Tri>} =
    Equal.sym(+List<PS.Tri>,
      PS.app(PS.tris(m, base, jn),
        PS.tri_at(m, base, U32.from_nat(jn)) <> Nil{}),
      PS.snoc(PS.tris(m, base, jn), PS.tri_at(m, base, U32.from_nat(jn))),
      PS.app_one(PS.tris(m, base, jn), PS.tri_at(m, base, U32.from_nat(jn))))
  Equal.trans(+List<PS.Tri>, PS.tris(m, base, 1n+jn),
    PS.snoc(PS.tris(m, base, jn), PS.tri_at(m, base, U32.from_nat(jn))),
    PS.app(PS.tak(jn, PS.tris(m, base, jn)),
      PS.tri_at(m, base, U32.from_nat(jn))
      <> PS.drp(jn, PS.tris(m, base, jn))),
    {==},
    Equal.trans(+List<PS.Tri>,
      PS.snoc(PS.tris(m, base, jn), PS.tri_at(m, base, U32.from_nat(jn))),
      PS.app(PS.tris(m, base, jn),
        PS.tri_at(m, base, U32.from_nat(jn)) <> Nil{}),
      PS.app(PS.tak(jn, PS.tris(m, base, jn)),
        PS.tri_at(m, base, U32.from_nat(jn))
        <> PS.drp(jn, PS.tris(m, base, jn))),
      e5,
      Equal.trans(+List<PS.Tri>,
        PS.app(PS.tris(m, base, jn),
          PS.tri_at(m, base, U32.from_nat(jn)) <> Nil{}),
        PS.app(PS.tak(jn, PS.tris(m, base, jn)),
          PS.tri_at(m, base, U32.from_nat(jn)) <> Nil{}),
        PS.app(PS.tak(jn, PS.tris(m, base, jn)),
          PS.tri_at(m, base, U32.from_nat(jn))
          <> PS.drp(jn, PS.tris(m, base, jn))),
        e3, e4)))

# The sort's phases: the five of a turn and the halt.
type PS.SPh is Data:
  S0{}
  S1{}
  S2{}
  S3{}
  S4{}
  S9{}

def PS.sph(p: PS.SPh) -> U32:
  match p:
    case S0{}:
      0
    case S1{}:
      1
    case S2{}:
      2
    case S3{}:
      3
    case S4{}:
      4
    case S9{}:
      9

# The fuel a run of the sort needs from a phase with `r` turns left: a turn is
# five phases, and the halt needs one.
def PS.sneed2(p: PS.SPh, r: Nat) -> Nat:
  match p:
    case S0{}:
      Nat.add(Nat.mul(r, 5n), 32n)
    case S1{}:
      Nat.add(Nat.mul(r, 5n), 31n)
    case S2{}:
      Nat.add(Nat.mul(r, 5n), 30n)
    case S3{}:
      Nat.add(Nat.mul(r, 5n), 29n)
    case S4{}:
      Nat.add(Nat.mul(r, 5n), 28n)
    case S9{}:
      1n

# One phase later at the same turn: the fuel drops by one.
def PS.need2_lt(+r: Nat, +a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.mul(r, 5n), a), Nat.add(Nat.mul(r, 5n), b))
   == True{} : Bool}:
  FT.FT.nat_lt_add_l(a, b, Nat.mul(r, 5n), h)

# The turn's last phase hands the loop back to phase 0 one turn nearer the end.
def PS.need2_turn(+r: Nat, +hpos: {Nat.is_lt(0n, r) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.mul(PS.kpred(r), 5n), 32n),
             Nat.add(Nat.mul(r, 5n), 28n)) == True{} : Bool}:
  match r:
    case 0n:
      Empty.absurd(
        {Nat.is_lt(Nat.add(Nat.mul(PS.kpred(0n), 5n), 32n),
                   Nat.add(Nat.mul(0n, 5n), 28n)) == True{} : Bool},
        Logic.Proof.false_ne_true(hpos))
    case 1n+rp:
      +em : {Nat.mul(1n+rp, 5n) == Nat.add(5n, Nat.mul(rp, 5n)) : Nat} =
        FT.FT.nat_mul_succ(rp, 5n)
      +e : {Nat.add(Nat.mul(1n+rp, 5n), 28n)
            == Nat.add(Nat.mul(rp, 5n), 33n) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.mul(1n+rp, 5n), 28n),
          Nat.add(Nat.add(5n, Nat.mul(rp, 5n)), 28n),
          Nat.add(Nat.mul(rp, 5n), 33n),
          Equal.cong(Nat, Nat, z => Nat.add(z, 28n), Nat.mul(1n+rp, 5n),
            Nat.add(5n, Nat.mul(rp, 5n)), em),
          Equal.trans(Nat, Nat.add(Nat.add(5n, Nat.mul(rp, 5n)), 28n),
            Nat.add(5n, Nat.add(Nat.mul(rp, 5n), 28n)),
            Nat.add(Nat.mul(rp, 5n), 33n),
            NatProof.NatPrf.add_assoc(5n, Nat.mul(rp, 5n), 28n),
            Equal.trans(Nat, Nat.add(5n, Nat.add(Nat.mul(rp, 5n), 28n)),
              Nat.add(5n, Nat.add(28n, Nat.mul(rp, 5n))),
              Nat.add(Nat.mul(rp, 5n), 33n),
              Equal.cong(Nat, Nat, z => Nat.add(5n, z),
                Nat.add(Nat.mul(rp, 5n), 28n), Nat.add(28n, Nat.mul(rp, 5n)),
                NatProof.NatPrf.add_comm(Nat.mul(rp, 5n), 28n)),
              Equal.trans(Nat, Nat.add(5n, Nat.add(28n, Nat.mul(rp, 5n))),
                Nat.add(Nat.add(5n, 28n), Nat.mul(rp, 5n)),
                Nat.add(Nat.mul(rp, 5n), 33n),
                Equal.sym(Nat, Nat.add(Nat.add(5n, 28n), Nat.mul(rp, 5n)),
                  Nat.add(5n, Nat.add(28n, Nat.mul(rp, 5n))),
                  NatProof.NatPrf.add_assoc(5n, 28n, Nat.mul(rp, 5n))),
                NatProof.NatPrf.add_comm(Nat.add(5n, 28n),
                  Nat.mul(rp, 5n))))))
      Equal.trans(Bool,
        Nat.is_lt(Nat.add(Nat.mul(PS.kpred(r), 5n), 32n),
          Nat.add(Nat.mul(r, 5n), 28n)),
        Nat.is_lt(Nat.add(Nat.mul(rp, 5n), 32n),
          Nat.add(Nat.mul(rp, 5n), 33n)), True{},
        Equal.cong(Nat, Bool,
          z => Nat.is_lt(Nat.add(Nat.mul(rp, 5n), 32n), z),
          Nat.add(Nat.mul(r, 5n), 28n), Nat.add(Nat.mul(rp, 5n), 33n), e),
        PS.need2_lt(rp, 32n, 33n, {==}))

# Each phase's bound is at least one Nat of fuel.
def PS.pos2_add(+r: Nat, +m: Nat, +c: Nat,
    +hc: {Nat.is_le(1n, c) == True{} : Bool}) ->
  {Nat.is_lt(0n, Nat.add(Nat.mul(r, m), c)) == True{} : Bool}:
  +h1 : {Nat.is_le(1n, Nat.add(Nat.mul(r, m), c)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(1n, c, Nat.add(Nat.mul(r, m), c), hc,
      NatProof.Nat.is_le_add_self_l(Nat.mul(r, m), c))
  NatProof.Nat.is_lt_le_trans(0n, 1n, Nat.add(Nat.mul(r, m), c), {==}, h1)

def PS.need2_pos(p: PS.SPh, +r: Nat) ->
  {Nat.is_lt(0n, PS.sneed2(p, r)) == True{} : Bool}:
  match p:
    case S0{}:
      PS.pos2_add(r, 5n, 32n, {==})
    case S1{}:
      PS.pos2_add(r, 5n, 31n, {==})
    case S2{}:
      PS.pos2_add(r, 5n, 30n, {==})
    case S3{}:
      PS.pos2_add(r, 5n, 29n, {==})
    case S4{}:
      PS.pos2_add(r, 5n, 28n, {==})
    case S9{}:
      {==}

# The facts a run of the sort carries: the array is the view `m`, the prefix of
# `jn` tuples is the pure sort of the original list's prefix, the tuple at slot
# `jn` is that list's next tuple, the cells the code read so far are that
# tuple's, and the outside cell is unchanged.
def PS.SrtInv(p: PS.SPh, +jn: Nat, +count: Nat, +m: EV.EV.Tr, +m0: EV.EV.Tr,
    +base: U32,
    +x: U32, -a: Array<U32>, +v: U32, +klb: U32, +kex: U32, +kg: U32) -> Data:
  match p:
    case S0{}:
      Arr.Arr.DPair<{EV.EV.view(a) == m : EV.EV.Tr},
        Arr.Arr.DPair<{PS.tris(m, base, jn) == PS.isort(PS.tak(jn, PS.tris(m0, base, count)))
         : +List<PS.Tri>},
        Arr.Arr.DPair<{PS.tri_at(m, base, U32.from_nat(jn))
         == PS.nth(jn, PS.tris(m0, base, count)) : PS.Tri},
        {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32}>>>
    case S1{}:
      Arr.Arr.DPair<{EV.EV.view(a) == m : EV.EV.Tr},
        Arr.Arr.DPair<{PS.tris(m, base, jn) == PS.isort(PS.tak(jn, PS.tris(m0, base, count)))
         : +List<PS.Tri>},
        Arr.Arr.DPair<{PS.tri_at(m, base, U32.from_nat(jn))
         == PS.nth(jn, PS.tris(m0, base, count)) : PS.Tri},
        Arr.Arr.DPair<{v == PS.lb(PS.nth(jn, PS.tris(m0, base, count))) : U32},
        {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32}>>>>
    case S2{}:
      Arr.Arr.DPair<{EV.EV.view(a) == m : EV.EV.Tr},
        Arr.Arr.DPair<{PS.tris(m, base, jn) == PS.isort(PS.tak(jn, PS.tris(m0, base, count)))
         : +List<PS.Tri>},
        Arr.Arr.DPair<{PS.tri_at(m, base, U32.from_nat(jn))
         == PS.nth(jn, PS.tris(m0, base, count)) : PS.Tri},
        Arr.Arr.DPair<{klb == PS.lb(PS.nth(jn, PS.tris(m0, base, count))) : U32},
        Arr.Arr.DPair<{v == PS.xp(PS.nth(jn, PS.tris(m0, base, count))) : U32},
        {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32}>>>>>
    case S3{}:
      Arr.Arr.DPair<{EV.EV.view(a) == m : EV.EV.Tr},
        Arr.Arr.DPair<{PS.tris(m, base, jn) == PS.isort(PS.tak(jn, PS.tris(m0, base, count)))
         : +List<PS.Tri>},
        Arr.Arr.DPair<{PS.tri_at(m, base, U32.from_nat(jn))
         == PS.nth(jn, PS.tris(m0, base, count)) : PS.Tri},
        Arr.Arr.DPair<{klb == PS.lb(PS.nth(jn, PS.tris(m0, base, count))) : U32},
        Arr.Arr.DPair<{kex == PS.xp(PS.nth(jn, PS.tris(m0, base, count))) : U32},
        Arr.Arr.DPair<{v == PS.gi(PS.nth(jn, PS.tris(m0, base, count))) : U32},
        {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32}>>>>>>
    case S4{}:
      Arr.Arr.DPair<{EV.EV.view(a) == m : EV.EV.Tr},
        Arr.Arr.DPair<{PS.tris(m, base, jn) == PS.isort(PS.tak(jn, PS.tris(m0, base, count)))
         : +List<PS.Tri>},
        Arr.Arr.DPair<{PS.tri_at(m, base, U32.from_nat(jn))
         == PS.nth(jn, PS.tris(m0, base, count)) : PS.Tri},
        Arr.Arr.DPair<{klb == PS.lb(PS.nth(jn, PS.tris(m0, base, count))) : U32},
        Arr.Arr.DPair<{kex == PS.xp(PS.nth(jn, PS.tris(m0, base, count))) : U32},
        Arr.Arr.DPair<{kg == PS.gi(PS.nth(jn, PS.tris(m0, base, count))) : U32},
        {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32}>>>>>>
    case S9{}:
      Arr.Arr.DPair<{EV.EV.view(a) == m : EV.EV.Tr},
        Arr.Arr.DPair<{PS.tris(m, base, count) == PS.isort(PS.tris(m0, base, count))
         : +List<PS.Tri>},
        {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32}>>

# What a run of the sort hands back: the whole region's tuple list is the pure
# sort of the list it started with, and the outside cell is unchanged.
def PS.SrtRes(+count: Nat, +m0: EV.EV.Tr, +base: U32, +x: U32,
    r: Array<U32>) -> Type:
  {PS.tris(EV.EV.view(r), base, count) == PS.isort(PS.tris(m0, base, count))
   : +List<PS.Tri>} &
  {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m0, x) : U32}

# The code's call and the result, in the shape the step lemmas hand over.
def PS.SrtG(+fuel: Nat, +p: PS.SPh, +k: U32, +cnt: U32, +count: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32, klb: U32, kex: U32, kg: U32,
    -rp: Array<U32> & U32, r: Array<U32>) -> Type:
  {r == P.sort_go(fuel, PS.sph(p), k, cnt, base, klb, kex, kg, rp)
   : Array<U32>} &
  PS.SrtRes(count, m0, base, x, r)

def PS.SrtSigma(+fuel: Nat, +p: PS.SPh, +k: U32, +cnt: U32, +count: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32, klb: U32, kex: U32, kg: U32,
    rp: Array<U32> & U32) -> Type:
  Sigma<&1, &1, Array<U32>, r =>
    PS.SrtG(fuel, p, k, cnt, count, m0, base, x, klb, kex, kg, rp, r)>

# Fuel 0: the loop hands its array back untouched, and no phase of the loop can
# be reached with the fuel its bound asks for.
def PS.sort_halt(+p: PS.SPh, +k: U32, +cnt: U32, +count: Nat, +m0: EV.EV.Tr,
    +base: U32, +x: U32, a: Array<U32>, +v: U32, +klb: U32, +kex: U32,
    +kg: U32, +r: Nat,
    +hb: {Nat.is_le(PS.sneed2(p, r), 0n) == True{} : Bool}) ->
  PS.SrtSigma(0n, p, k, cnt, count, m0, base, x, klb, kex, kg, (a, v)):
  +e0 : {PS.sneed2(p, r) == 0n : Nat} =
    NatProof.Nat.eq_zero_of_le_zero(PS.sneed2(p, r), hb)
  +hp : {Nat.is_lt(0n, PS.sneed2(p, r)) == True{} : Bool} =
    PS.need2_pos(p, r)
  +hz : {Nat.is_lt(0n, 0n) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(0n, 0n), Nat.is_lt(0n, PS.sneed2(p, r)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), 0n, PS.sneed2(p, r),
        Equal.sym(Nat, PS.sneed2(p, r), 0n, e0)),
      hp)
  Empty.absurd(
    PS.SrtSigma(0n, p, k, cnt, count, m0, base, x, klb, kex, kg, (a, v)),
    Logic.Proof.false_ne_true(hz))

# ---------------------------------------------------------------------------
# The sort loop's prefix
# ---------------------------------------------------------------------------
#
# `P.sort_go` walks j = 1..count-1 and inserts the tuple at slot j into the
# sorted prefix before it, so its invariant is `app(isort(tak(j, xs)), drp(j,
# xs))` over the buffer's tuple list. The lemmas below are the list arithmetic
# of that invariant and of the fuel of one turn of the loop.

# The fuel one turn of the loop drops: phase 4 with one turn to go hands the
# loop back to phase 0 with one turn fewer.
def PS.need_shift0(+k: Nat) ->
  {Nat.is_lt(Nat.add(Nat.mul(k, 8n), 32n),
             Nat.add(Nat.mul(1n+k, 8n), 28n)) == True{} : Bool}:
  +em : {Nat.mul(1n+k, 8n) == Nat.add(8n, Nat.mul(k, 8n)) : Nat} =
    FT.FT.nat_mul_succ(k, 8n)
  +e36 : {Nat.add(Nat.mul(1n+k, 8n), 28n)
          == Nat.add(Nat.mul(k, 8n), 36n) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.mul(1n+k, 8n), 28n),
      Nat.add(Nat.add(8n, Nat.mul(k, 8n)), 28n),
      Nat.add(Nat.mul(k, 8n), 36n),
      Equal.cong(Nat, Nat, z => Nat.add(z, 28n), Nat.mul(1n+k, 8n),
        Nat.add(8n, Nat.mul(k, 8n)), em),
      Equal.trans(Nat, Nat.add(Nat.add(8n, Nat.mul(k, 8n)), 28n),
        Nat.add(8n, Nat.add(Nat.mul(k, 8n), 28n)),
        Nat.add(Nat.mul(k, 8n), 36n),
        NatProof.NatPrf.add_assoc(8n, Nat.mul(k, 8n), 28n),
        Equal.trans(Nat, Nat.add(8n, Nat.add(Nat.mul(k, 8n), 28n)),
          Nat.add(8n, Nat.add(28n, Nat.mul(k, 8n))),
          Nat.add(Nat.mul(k, 8n), 36n),
          Equal.cong(Nat, Nat, z => Nat.add(8n, z),
            Nat.add(Nat.mul(k, 8n), 28n), Nat.add(28n, Nat.mul(k, 8n)),
            NatProof.NatPrf.add_comm(Nat.mul(k, 8n), 28n)),
          Equal.trans(Nat, Nat.add(8n, Nat.add(28n, Nat.mul(k, 8n))),
            Nat.add(Nat.add(8n, 28n), Nat.mul(k, 8n)),
            Nat.add(Nat.mul(k, 8n), 36n),
            Equal.sym(Nat, Nat.add(Nat.add(8n, 28n), Nat.mul(k, 8n)),
              Nat.add(8n, Nat.add(28n, Nat.mul(k, 8n))),
              NatProof.NatPrf.add_assoc(8n, 28n, Nat.mul(k, 8n))),
            NatProof.NatPrf.add_comm(Nat.add(8n, 28n), Nat.mul(k, 8n))))))
  Equal.trans(Bool,
    Nat.is_lt(Nat.add(Nat.mul(k, 8n), 32n),
      Nat.add(Nat.mul(1n+k, 8n), 28n)),
    Nat.is_lt(Nat.add(Nat.mul(k, 8n), 32n),
      Nat.add(Nat.mul(k, 8n), 36n)),
    True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.mul(k, 8n), 32n), z),
      Nat.add(Nat.mul(1n+k, 8n), 28n), Nat.add(Nat.mul(k, 8n), 36n), e36),
    FT.FT.nat_lt_add_l(32n, 36n, Nat.mul(k, 8n), {==}))

# One more tuple of a prefix: the prefix of a list appended to another keeps
# one tuple of the second list.
def PS.tak_app1(xs: +List<PS.Tri>, ys: +List<PS.Tri>) ->
  {PS.tak(1n+PS.len(xs), PS.app(xs, ys))
   == PS.app(xs, PS.tak(1n, ys)) : +List<PS.Tri>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+hd, +tl}:
      Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => hd <> z,
        PS.tak(1n+PS.len(tl), PS.app(tl, ys)), PS.app(tl, PS.tak(1n, ys)),
        PS.tak_app1(tl, ys))

# ---------------------------------------------------------------------------
# The sort loop's turns: list and bound helpers
# ---------------------------------------------------------------------------
#
# A turn moves the loop from slot jn to jn+1, and the fuel drops by a turn.
# The helpers below are the list arithmetic of the prefix at that move: taking
# at least the whole list is the list, a list of at most one tuple is its own
# sort, and the bit bound of the buffer's tuples survives both the sort of a
# prefix and the insertion of one tuple.

def PS.band_comm(a: Bool, b: Bool) ->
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

def PS.band_assoc(a: Bool, b: Bool, c: Bool) ->
  {Bool.and(a, Bool.and(b, c)) == Bool.and(Bool.and(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# A true second disjunct makes the disjunction true.
def PS.bool_or_r(+a: Bool, +b: Bool,
    +hb: {b == True{} : Bool}) ->
  {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      hb

# Taking at least the whole list is the list.
def PS.tak_all(+c: Nat, +xs: +List<PS.Tri>,
    +h: {Nat.is_le(PS.len(xs), c) == True{} : Bool}) ->
  {PS.tak(c, xs) == xs : +List<PS.Tri>}:
  match c xs:
    case 0n Nil{}:
      {==}
    case 0n Con{+hd, +tl}:
      Empty.absurd({PS.tak(0n, Con{hd, tl}) == Con{hd, tl} : +List<PS.Tri>},
        Logic.Proof.false_ne_true(h))
    case 1n++cp Nil{}:
      {==}
    case 1n++cp Con{+hd, +tl}:
      Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => hd <> z,
        PS.tak(cp, tl), tl,
        PS.tak_all(cp, tl, NatProof.Nat.is_le_succ_inv(PS.len(tl), cp, h)))

# The sort of the first tuple of a non-empty list is that tuple.
def PS.isort_one(+xs: +List<PS.Tri>,
    +h: {Nat.is_le(1n, PS.len(xs)) == True{} : Bool}) ->
  {PS.isort(PS.tak(1n, xs)) == PS.nth(0n, xs) <> Nil{} : +List<PS.Tri>}:
  match xs:
    case Nil{}:
      Empty.absurd(
        {PS.isort(PS.tak(1n, Nil{})) == PS.nth(0n, Nil{}) <> Nil{}
         : +List<PS.Tri>}, Logic.Proof.false_ne_true(h))
    case Con{+hd, +tl}:
      {==}

# A list of length zero is empty.
def PS.len_nil(xs: +List<PS.Tri>,
    +h: {Nat.is_le(PS.len(xs), 0n) == True{} : Bool}) ->
  {xs == Nil{} : +List<PS.Tri>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+hd, +tl}:
      Empty.absurd({Con{hd, tl} == Nil{} : +List<PS.Tri>},
        Logic.Proof.false_ne_true(h))

# A list of at most one tuple is its own sort.
def PS.isort_le1(+xs: +List<PS.Tri>,
    +h: {Nat.is_le(PS.len(xs), 1n) == True{} : Bool}) ->
  {PS.isort(xs) == xs : +List<PS.Tri>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+hd, +tl}:
      +hn : {tl == Nil{} : +List<PS.Tri>} =
        PS.len_nil(tl, NatProof.Nat.is_le_succ_inv(PS.len(tl), 0n, h))
      Equal.trans(+List<PS.Tri>, PS.isort(Con{hd, tl}),
        PS.fold(Nil{}, hd <> Nil{}), Con{hd, tl},
        Equal.trans(+List<PS.Tri>, PS.isort(Con{hd, tl}),
          PS.fold(tl, hd <> Nil{}), PS.fold(Nil{}, hd <> Nil{}),
          {==},
          Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
            z => PS.fold(z, hd <> Nil{}), tl, Nil{}, hn)),
        Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => hd <> z, Nil{}, tl,
          Equal.sym(+List<PS.Tri>, tl, Nil{}, hn)))

# Every tuple of a list inside the bit bound keeps the bound at the insertion.
def PS.zfall_ins(+xs: +List<PS.Tri>, +x: PS.Tri, b: Bool,
    +eb: {PS.gt_hd(xs, x) == b : Bool}, +d: Nat,
    +hz: {PS.zfall(d, xs) == True{} : Bool},
    +hx: {PS.zf3d(d, x) == True{} : Bool}) ->
  {PS.zfall(d, PS.ins(x, xs)) == True{} : Bool}:
  match xs b:
    case Nil{} _:
      Equal.trans(Bool, PS.zfall(d, x <> Nil{}), PS.zf3d(d, x), True{},
        Arr.Arr.bool_and_true_r(PS.zf3d(d, x)), hx)
    case Con{+k, +u} True{}:
      +e0 : {PS.ins(x, Con{k, u})
             == PS.ifl(x <> (k <> u), True{}, k <> PS.ins(x, u))
             : +List<PS.Tri>} =
        PS.ins_step(x, k, u, True{}, eb)
      Equal.trans(Bool, PS.zfall(d, PS.ins(x, Con{k, u})),
        PS.zfall(d, x <> (k <> u)), True{},
        Equal.cong(+List<PS.Tri>, Bool, y => PS.zfall(d, y),
          PS.ins(x, Con{k, u}),
          PS.ifl(x <> (k <> u), True{}, k <> PS.ins(x, u)), e0),
        Logic.Proof.and_intro(PS.zf3d(d, x), PS.zfall(d, Con{k, u}), hx, hz))
    case Con{+k, +u} False{}:
      +e0 : {PS.ins(x, Con{k, u})
             == PS.ifl(x <> (k <> u), False{}, k <> PS.ins(x, u))
             : +List<PS.Tri>} =
        PS.ins_step(x, k, u, False{}, eb)
      Equal.trans(Bool, PS.zfall(d, PS.ins(x, Con{k, u})),
        PS.zfall(d, k <> PS.ins(x, u)), True{},
        Equal.cong(+List<PS.Tri>, Bool, y => PS.zfall(d, y),
          PS.ins(x, Con{k, u}),
          PS.ifl(x <> (k <> u), False{}, k <> PS.ins(x, u)), e0),
        Logic.Proof.and_intro(PS.zf3d(d, k), PS.zfall(d, PS.ins(x, u)),
          Logic.Proof.and_true_l(PS.zf3d(d, k), PS.zfall(d, u), hz),
          PS.zfall_ins(u, x, PS.gt_hd(u, x), {==}, d,
            Logic.Proof.and_true_r(PS.zf3d(d, k), PS.zfall(d, u), hz), hx)))

# The fold of the insertion keeps the bound.
def PS.zfall_fold(+xs: +List<PS.Tri>, +acc: +List<PS.Tri>, +d: Nat,
    +ha: {PS.zfall(d, acc) == True{} : Bool},
    +hx: {PS.zfall(d, xs) == True{} : Bool}) ->
  {PS.zfall(d, PS.fold(xs, acc)) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+hd, +tl}:
      PS.zfall_fold(tl, PS.ins(hd, acc), d,
        PS.zfall_ins(acc, hd, PS.gt_hd(acc, hd), {==}, d, ha,
          Logic.Proof.and_true_l(PS.zf3d(d, hd), PS.zfall(d, tl), hx)),
        Logic.Proof.and_true_r(PS.zf3d(d, hd), PS.zfall(d, tl), hx))

# The pure sort keeps the bound.
def PS.zfall_isort(+xs: +List<PS.Tri>, +d: Nat,
    +hx: {PS.zfall(d, xs) == True{} : Bool}) ->
  {PS.zfall(d, PS.isort(xs)) == True{} : Bool}:
  PS.zfall_fold(xs, Nil{}, d, {==}, hx)

# A prefix keeps the bound.
def PS.zfall_tak(c: Nat, +xs: +List<PS.Tri>, +d: Nat,
    +hx: {PS.zfall(d, xs) == True{} : Bool}) ->
  {PS.zfall(d, PS.tak(c, xs)) == True{} : Bool}:
  match c xs:
    case 0n _:
      {==}
    case 1n++cp Nil{}:
      {==}
    case 1n++cp Con{+hd, +tl}:
      Logic.Proof.and_intro(PS.zf3d(d, hd), PS.zfall(d, PS.tak(cp, tl)),
        Logic.Proof.and_true_l(PS.zf3d(d, hd), PS.zfall(d, tl), hx),
        PS.zfall_tak(cp, tl, d,
          Logic.Proof.and_true_r(PS.zf3d(d, hd), PS.zfall(d, tl), hx)))

# A cell outside a region is outside every smaller region at the same start.
def PS.outside_shrink(+x: U32, +base: U32, +c1: Nat, +c2: Nat,
    +hc: {Nat.is_le(c2, c1) == True{} : Bool},
    +ho: {PS.outside(x, base, c1) == True{} : Bool}) ->
  {PS.outside(x, base, c2) == True{} : Bool}:
  +hml : {Nat.is_le(Nat.mul(c2, 3n), Nat.mul(c1, 3n)) == True{} : Bool} =
    CB.CB.is_le_mul_l(c2, c1, 3n, hc)
  +had : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(c2, 3n)),
                  Nat.add(U32.to_nat(base), Nat.mul(c1, 3n)))
          == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.mul(c2, 3n), Nat.mul(c1, 3n),
      U32.to_nat(base), hml)
  PS.or_elim({PS.outside(x, base, c2) == True{} : Bool},
    Nat.is_lt(U32.to_nat(x), U32.to_nat(base)),
    Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(c1, 3n)), U32.to_nat(x)),
    ho,
    hl => PS.bool_or_l(Nat.is_lt(U32.to_nat(x), U32.to_nat(base)),
      Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(c2, 3n)), U32.to_nat(x)), hl),
    hr => PS.bool_or_r(Nat.is_lt(U32.to_nat(x), U32.to_nat(base)),
      Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(c2, 3n)), U32.to_nat(x)),
      NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(base), Nat.mul(c2, 3n)),
        Nat.add(U32.to_nat(base), Nat.mul(c1, 3n)), U32.to_nat(x), had, hr)))

# A run's result transported to the code's own call.
def PS.srec(+count: Nat, +m0: EV.EV.Tr, +base: U32, +x: U32,
    -sn: Array<U32>, -sc: Array<U32>, +e: {sn == sc : Array<U32>},
    s: Sigma<&1, &1, Array<U32>, r =>
        {r == sn : Array<U32>} & PS.SrtRes(count, m0, base, x, r)>) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == sc : Array<U32>} & PS.SrtRes(count, m0, base, x, r)>:
  (r, facts) = s
  (e1, e2) = facts
  (r, (Equal.trans(Array<U32>, r, sn, sc, e1, e), e2))

# Phases 1, 2 and 3 read the three cells of the tuple at slot jn. The array is
# the same afterwards, so only the value and one key cell move.

def PS.s1_step(+f: Nat, +k: U32, +cnt: U32, +jn: Nat, +count: Nat, +rr: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32,
    a: Array<U32>, +v: U32, +m: EV.EV.Tr, +klb: U32, +kex: U32, +kg: U32,
    +d: Nat, +hd: EV.EV.TDepth(d, m),
    +hk: {k == U32.from_nat(jn) : U32},
    +hb: {Nat.is_le(PS.sneed2(S1{}, rr), 1n+f) == True{} : Bool},
    inv: PS.SrtInv(S1{}, jn, count, m, m0, base, x, a, v, klb, kex, kg),
    c2: (@b: Array<U32> -> @w: U32 ->
         EV.EV.TDepth(d, m) ->
         PS.SrtInv(S2{}, jn, count, m, m0, base, x, b, w, v, kex, kg) ->
         {Nat.is_le(PS.sneed2(S2{}, rr), f) == True{} : Bool} ->
         PS.SrtSigma(f, S2{}, k, cnt, count, m0, base, x, v, kex, kg,
           (b, w)))) ->
  PS.SrtSigma(1n+f, S1{}, k, cnt, count, m0, base, x, klb, kex, kg, (a, v)):
  Arr.DPair{+ev, +r1} = inv
  Arr.DPair{+etl, +r2} = r1
  Arr.DPair{+eta, +r3} = r2
  Arr.DPair{+evb, +efr} = r3
  +idx : U32 = U32.add(U32.add(base, U32.mul(k, 3)), 1)
  +idxv : U32 = U32.add(U32.add(base, U32.mul(U32.from_nat(jn), 3)), 1)
  +eidx : {idx == idxv : U32} =
    Equal.cong(U32, U32, z => U32.add(U32.add(base, U32.mul(z, 3)), 1), k,
      U32.from_nat(jn), hk)
  +hb2 : {Nat.is_le(PS.sneed2(S2{}, rr), f) == True{} : Bool} =
    NatProof.Nat.le_fuel(PS.sneed2(S2{}, rr), PS.sneed2(S1{}, rr), f,
      PS.need2_lt(rr, 30n, 31n, {==}), hb)
  TW.TW.read_use(
    q => PS.SrtSigma(f, S2{}, k, cnt, count, m0, base, x, v, kex, kg, q),
    a, idx, m, ev,
    a1 => w1 => e01 => ev1 => ew1 =>
      +w : U32 = w1
      +ew : {w == EV.EV.vget(m, idxv) : U32} =
        Equal.trans(U32, w, EV.EV.vget(m, idx), EV.EV.vget(m, idxv), ew1,
          Equal.cong(U32, U32, z => EV.EV.vget(m, z), idx, idxv, eidx))
      +hw0 : {w == PS.xp(PS.tri_at(m, base, U32.from_nat(jn))) : U32} = ew
      +hw : {w == PS.xp(PS.nth(jn, PS.tris(m0, base, count))) : U32} =
        Equal.trans(U32, w, PS.xp(PS.tri_at(m, base, U32.from_nat(jn))),
          PS.xp(PS.nth(jn, PS.tris(m0, base, count))), hw0,
          Equal.cong(PS.Tri, U32, PS.xp,
            PS.tri_at(m, base, U32.from_nat(jn)),
            PS.nth(jn, PS.tris(m0, base, count)), eta))
      +inv2 : PS.SrtInv(S2{}, jn, count, m, m0, base, x, a1, w, v, kex, kg) =
        Arr.DPair{ev1, Arr.DPair{etl, Arr.DPair{eta,
          Arr.DPair{evb, Arr.DPair{hw, efr}}}}}
      c2(a1, w, hd, inv2, hb2))

def PS.s2_step(+f: Nat, +k: U32, +cnt: U32, +jn: Nat, +count: Nat, +rr: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32,
    a: Array<U32>, +v: U32, +m: EV.EV.Tr, +klb: U32, +kex: U32, +kg: U32,
    +d: Nat, +hd: EV.EV.TDepth(d, m),
    +hk: {k == U32.from_nat(jn) : U32},
    +hb: {Nat.is_le(PS.sneed2(S2{}, rr), 1n+f) == True{} : Bool},
    inv: PS.SrtInv(S2{}, jn, count, m, m0, base, x, a, v, klb, kex, kg),
    c3: (@b: Array<U32> -> @w: U32 ->
         EV.EV.TDepth(d, m) ->
         PS.SrtInv(S3{}, jn, count, m, m0, base, x, b, w, klb, v, kg) ->
         {Nat.is_le(PS.sneed2(S3{}, rr), f) == True{} : Bool} ->
         PS.SrtSigma(f, S3{}, k, cnt, count, m0, base, x, klb, v, kg,
           (b, w)))) ->
  PS.SrtSigma(1n+f, S2{}, k, cnt, count, m0, base, x, klb, kex, kg, (a, v)):
  Arr.DPair{+ev, +r1} = inv
  Arr.DPair{+etl, +r2} = r1
  Arr.DPair{+eta, +r3} = r2
  Arr.DPair{+evb, +r4} = r3
  Arr.DPair{+evg, +efr} = r4
  +idx : U32 = U32.add(U32.add(base, U32.mul(k, 3)), 2)
  +idxv : U32 = U32.add(U32.add(base, U32.mul(U32.from_nat(jn), 3)), 2)
  +eidx : {idx == idxv : U32} =
    Equal.cong(U32, U32, z => U32.add(U32.add(base, U32.mul(z, 3)), 2), k,
      U32.from_nat(jn), hk)
  +hb3 : {Nat.is_le(PS.sneed2(S3{}, rr), f) == True{} : Bool} =
    NatProof.Nat.le_fuel(PS.sneed2(S3{}, rr), PS.sneed2(S2{}, rr), f,
      PS.need2_lt(rr, 29n, 30n, {==}), hb)
  TW.TW.read_use(
    q => PS.SrtSigma(f, S3{}, k, cnt, count, m0, base, x, klb, v, kg, q),
    a, idx, m, ev,
    a1 => w1 => e01 => ev1 => ew1 =>
      +w : U32 = w1
      +ew : {w == EV.EV.vget(m, idxv) : U32} =
        Equal.trans(U32, w, EV.EV.vget(m, idx), EV.EV.vget(m, idxv), ew1,
          Equal.cong(U32, U32, z => EV.EV.vget(m, z), idx, idxv, eidx))
      +hw0 : {w == PS.gi(PS.tri_at(m, base, U32.from_nat(jn))) : U32} = ew
      +hw : {w == PS.gi(PS.nth(jn, PS.tris(m0, base, count))) : U32} =
        Equal.trans(U32, w, PS.gi(PS.tri_at(m, base, U32.from_nat(jn))),
          PS.gi(PS.nth(jn, PS.tris(m0, base, count))), hw0,
          Equal.cong(PS.Tri, U32, PS.gi,
            PS.tri_at(m, base, U32.from_nat(jn)),
            PS.nth(jn, PS.tris(m0, base, count)), eta))
      +inv3 : PS.SrtInv(S3{}, jn, count, m, m0, base, x, a1, w, klb, v, kg) =
        Arr.DPair{ev1, Arr.DPair{etl, Arr.DPair{eta,
          Arr.DPair{evb, Arr.DPair{evg, Arr.DPair{hw, efr}}}}}}
      c3(a1, w, hd, inv3, hb3))

def PS.s3_step(+f: Nat, +k: U32, +cnt: U32, +jn: Nat, +count: Nat, +rr: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32,
    a: Array<U32>, +v: U32, +m: EV.EV.Tr, +klb: U32, +kex: U32, +kg: U32,
    +d: Nat, +hd: EV.EV.TDepth(d, m),
    +hk: {k == U32.from_nat(jn) : U32},
    +hb: {Nat.is_le(PS.sneed2(S3{}, rr), 1n+f) == True{} : Bool},
    inv: PS.SrtInv(S3{}, jn, count, m, m0, base, x, a, v, klb, kex, kg),
    c4: (@b: Array<U32> -> @w: U32 ->
         EV.EV.TDepth(d, m) ->
         PS.SrtInv(S4{}, jn, count, m, m0, base, x, b, w, klb, kex, v) ->
         {Nat.is_le(PS.sneed2(S4{}, rr), f) == True{} : Bool} ->
         PS.SrtSigma(f, S4{}, k, cnt, count, m0, base, x, klb, kex, v,
           (b, w)))) ->
  PS.SrtSigma(1n+f, S3{}, k, cnt, count, m0, base, x, klb, kex, kg, (a, v)):
  Arr.DPair{+ev, +r1} = inv
  Arr.DPair{+etl, +r2} = r1
  Arr.DPair{+eta, +r3} = r2
  Arr.DPair{+evb, +r4} = r3
  Arr.DPair{+evex, +r5} = r4
  Arr.DPair{+evg, +efr} = r5
  +idx : U32 = U32.add(base, U32.mul(k, 3))
  +idxv : U32 = U32.add(base, U32.mul(U32.from_nat(jn), 3))
  +eidx : {idx == idxv : U32} =
    Equal.cong(U32, U32, z => U32.add(base, U32.mul(z, 3)), k,
      U32.from_nat(jn), hk)
  +hb4 : {Nat.is_le(PS.sneed2(S4{}, rr), f) == True{} : Bool} =
    NatProof.Nat.le_fuel(PS.sneed2(S4{}, rr), PS.sneed2(S3{}, rr), f,
      PS.need2_lt(rr, 28n, 29n, {==}), hb)
  TW.TW.read_use(
    q => PS.SrtSigma(f, S4{}, k, cnt, count, m0, base, x, klb, kex, v, q),
    a, idx, m, ev,
    a1 => w1 => e01 => ev1 => ew1 =>
      +w : U32 = w1
      +ew : {w == EV.EV.vget(m, idxv) : U32} =
        Equal.trans(U32, w, EV.EV.vget(m, idx), EV.EV.vget(m, idxv), ew1,
          Equal.cong(U32, U32, z => EV.EV.vget(m, z), idx, idxv, eidx))
      +hw0 : {w == PS.lb(PS.tri_at(m, base, U32.from_nat(jn))) : U32} = ew
      +hw : {w == PS.lb(PS.nth(jn, PS.tris(m0, base, count))) : U32} =
        Equal.trans(U32, w, PS.lb(PS.tri_at(m, base, U32.from_nat(jn))),
          PS.lb(PS.nth(jn, PS.tris(m0, base, count))), hw0,
          Equal.cong(PS.Tri, U32, PS.lb,
            PS.tri_at(m, base, U32.from_nat(jn)),
            PS.nth(jn, PS.tris(m0, base, count)), eta))
      +inv4 : PS.SrtInv(S4{}, jn, count, m, m0, base, x, a1, w, klb, kex, v) =
        Arr.DPair{ev1, Arr.DPair{etl, Arr.DPair{eta,
          Arr.DPair{evb, Arr.DPair{evex, Arr.DPair{evg, efr}}}}}}
      c4(a1, w, hd, inv4, hb4))

# A comparison below `<=` both ways is an equality.
def PS.nat_le_antisym(a: Nat, b: Nat,
    +hab: {Nat.is_le(a, b) == True{} : Bool},
    +hba: {Nat.is_le(b, a) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      Empty.absurd({0n == 1n+bp : Nat}, Logic.Proof.false_ne_true(hba))
    case 1n+ap 0n:
      Empty.absurd({1n+ap == 0n : Nat}, Logic.Proof.false_ne_true(hab))
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, z => 1n+z, ap, bp,
        PS.nat_le_antisym(ap, bp, hab, hba))

# The code's next call is the call a step's decision leads to: the phase the
# code selects, and the pair the read hands back.
def PS.sort_next(+f: Nat, +j: U32, +cnt: U32, +base: U32,
    +klb: U32, +kex: U32, +kg: U32, +hs: U32, +hr: U32,
    +esel: {hs == hr : U32}, -qc: Array<U32> & U32, -qn: Array<U32> & U32,
    +eqp: {qn == qc : Array<U32> & U32}) ->
  {P.sort_go(f, hs, j, cnt, base, klb, kex, kg, qc)
   == P.sort_go(f, hr, j, cnt, base, klb, kex, kg, qn) : Array<U32>}:
  Equal.trans(Array<U32>,
    P.sort_go(f, hs, j, cnt, base, klb, kex, kg, qc),
    P.sort_go(f, hr, j, cnt, base, klb, kex, kg, qc),
    P.sort_go(f, hr, j, cnt, base, klb, kex, kg, qn),
    Equal.cong(U32, Array<U32>,
      z => P.sort_go(f, z, j, cnt, base, klb, kex, kg, qc), hs, hr, esel),
    Equal.cong(Array<U32> & U32, Array<U32>,
      z => P.sort_go(f, hr, j, cnt, base, klb, kex, kg, z), qc, qn,
      Equal.sym(Array<U32> & U32, qn, qc, eqp)))

# Phase 0 reads the tuple at slot jn and decides whether the loop is done. The
# read happens either way: a done loop hands phase 9 the whole buffer, a
# continuing one hands phase 1 the key's first cell and its slot.
# The halt phase's bound is below every phase's bound after a read.
def PS.need2_nine(+rr: Nat) ->
  {Nat.is_lt(1n, Nat.add(Nat.mul(rr, 5n), 32n)) == True{} : Bool}:
  NatProof.Nat.is_le_lt_trans(1n, Nat.add(Nat.mul(rr, 5n), 1n),
    Nat.add(Nat.mul(rr, 5n), 32n),
    NatProof.Nat.is_le_add_self_l(Nat.mul(rr, 5n), 1n),
    PS.need2_lt(rr, 1n, 32n, {==}))

def PS.s0_done(+f: Nat, +k: U32, +cnt: U32, +jn: Nat, +count: Nat, +rr: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32,
    a: Array<U32>, +v: U32, +m: EV.EV.Tr, +klb: U32, +kex: U32, +kg: U32,
    +hk: {k == U32.from_nat(jn) : U32},
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hjn: {Nat.is_le(jn, count) == True{} : Bool},
    +hk31: {U32.is_lt(k, 2147483648) == True{} : Bool},
    +hc31: {U32.is_lt(cnt, 2147483648) == True{} : Bool},
    +d: Nat,
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hge: {U32.is_ge(k, cnt) == True{} : Bool},
    +hb: {Nat.is_le(PS.sneed2(S0{}, rr), 1n+f) == True{} : Bool},
    inv: PS.SrtInv(S0{}, jn, count, m, m0, base, x, a, v, klb, kex, kg),
    c9: (@b: Array<U32> -> @w: U32 ->
         EV.EV.TDepth(d, m) ->
         PS.SrtInv(S9{}, jn, count, m, m0, base, x, b, w, 0, 0, 0) ->
         {Nat.is_le(PS.sneed2(S9{}, rr), f) == True{} : Bool} ->
         PS.SrtSigma(f, S9{}, k, cnt, count, m0, base, x, 0, 0, 0, (b, w)))) ->
  PS.SrtSigma(1n+f, S0{}, k, cnt, count, m0, base, x, klb, kex, kg, (a, v)):
  Arr.DPair{+ev, +r1} = inv
  Arr.DPair{+etl, +r2} = r1
  Arr.DPair{+eta, +efr} = r2
  +idx : U32 = U32.add(base, U32.mul(k, 3))
  +hnge : {Nat.is_ge(U32.to_nat(k), U32.to_nat(cnt)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_ge(U32.to_nat(k), U32.to_nat(cnt)),
      U32.is_ge(k, cnt), True{},
      Equal.sym(Bool, U32.is_ge(k, cnt),
        Nat.is_ge(U32.to_nat(k), U32.to_nat(cnt)),
        FU.FU.u32_is_ge_nat(k, cnt)), hge)
  +hle1 : {Nat.is_le(U32.to_nat(cnt), U32.to_nat(k)) == True{} : Bool} =
    CB.CB.is_le_of_ge(U32.to_nat(k), U32.to_nat(cnt), hnge)
  +hnp : {Nat.is_lt(jn, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(jn, count, FT.FT.pow2(d), hjn, hcd)
  +ekn : {U32.to_nat(k) == jn : Nat} =
    Equal.trans(Nat, U32.to_nat(k), U32.to_nat(U32.from_nat(jn)), jn,
      Equal.cong(U32, Nat, U32.to_nat, k, U32.from_nat(jn), hk),
      FT.FT.u32_to_nat_from_nat(d, jn, hlt, hnp))
  +ecn : {U32.to_nat(cnt) == count : Nat} =
    Equal.trans(Nat, U32.to_nat(cnt), U32.to_nat(U32.from_nat(count)), count,
      Equal.cong(U32, Nat, U32.to_nat, cnt, U32.from_nat(count), hcnt),
      FT.FT.u32_to_nat_from_nat(d, count, hlt, hcd))
  +hcount : {Nat.is_le(count, jn) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(count, jn),
      Nat.is_le(U32.to_nat(cnt), jn), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(z, jn), count, U32.to_nat(cnt),
        Equal.sym(Nat, U32.to_nat(cnt), count, ecn)),
      Equal.trans(Bool, Nat.is_le(U32.to_nat(cnt), jn),
        Nat.is_le(U32.to_nat(cnt), U32.to_nat(k)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(U32.to_nat(cnt), z), jn,
          U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), jn, ekn)),
        hle1))
  +hjn_eq : {jn == count : Nat} = PS.nat_le_antisym(jn, count, hjn, hcount)
  +hlj : {Nat.is_le(PS.len(PS.tris(m0, base, count)), jn) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(PS.len(PS.tris(m0, base, count)), jn),
      Nat.is_le(count, jn), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(z, jn),
        PS.len(PS.tris(m0, base, count)), count, PS.tris_len(m0, base, count)),
      hcount)
  +etak : {PS.tak(jn, PS.tris(m0, base, count)) == PS.tris(m0, base, count)
           : +List<PS.Tri>} =
    PS.tak_all(jn, PS.tris(m0, base, count), hlj)
  +etk2 : {PS.tak(count, PS.tris(m0, base, count)) == PS.tris(m0, base, count)
           : +List<PS.Tri>} =
    PS.tak_tris(m0, base, count)
  +ej : {PS.tris(m, base, count) == PS.tris(m, base, jn) : +List<PS.Tri>} =
    Equal.sym(+List<PS.Tri>, PS.tris(m, base, jn), PS.tris(m, base, count),
      Equal.cong(Nat, +List<PS.Tri>, z => PS.tris(m, base, z), jn, count,
        hjn_eq))
  +ei2 : {PS.isort(PS.tak(jn, PS.tris(m0, base, count)))
          == PS.isort(PS.tris(m0, base, count)) : +List<PS.Tri>} =
    Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => PS.isort(z),
      PS.tak(jn, PS.tris(m0, base, count)), PS.tris(m0, base, count), etak)
  +ei3 : {PS.isort(PS.tris(m0, base, count))
          == PS.isort(PS.tak(count, PS.tris(m0, base, count)))
          : +List<PS.Tri>} =
    Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => PS.isort(z),
      PS.tris(m0, base, count), PS.tak(count, PS.tris(m0, base, count)),
      Equal.sym(+List<PS.Tri>, PS.tak(count, PS.tris(m0, base, count)),
        PS.tris(m0, base, count), etk2))
  +einv : {PS.tris(m, base, count) == PS.isort(PS.tris(m0, base, count))
           : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>, PS.tris(m, base, count), PS.tris(m, base, jn),
      PS.isort(PS.tris(m0, base, count)), ej,
      Equal.trans(+List<PS.Tri>, PS.tris(m, base, jn),
        PS.isort(PS.tak(jn, PS.tris(m0, base, count))),
        PS.isort(PS.tris(m0, base, count)), etl, ei2))
  +hb9 : {Nat.is_le(PS.sneed2(S9{}, rr), f) == True{} : Bool} =
    NatProof.Nat.le_fuel(PS.sneed2(S9{}, rr), PS.sneed2(S0{}, rr), f,
      PS.need2_nine(rr), hb)
  +e01 : {A.ge01(k, cnt) == 1 : U32} =
    Equal.trans(U32, A.ge01(k, cnt), FA.FA.b01(U32.is_ge(k, cnt)), 1,
      FA.FA.ge01_eq(k, cnt, hk31, hc31),
      Equal.cong(Bool, U32, FA.FA.b01, U32.is_ge(k, cnt), True{}, hge))
  +eph : {A.sel(A.ge01(k, cnt), 9, 1) == 9 : U32} =
    Equal.trans(U32, A.sel(A.ge01(k, cnt), 9, 1), A.sel(1, 9, 1), 9,
      Equal.cong(U32, U32, z => A.sel(z, 9, 1), A.ge01(k, cnt), 1, e01),
      FA.FA.sel_true(9, 1))
  PS.srec(count, m0, base, x,
    P.sort_go(f, 9, k, cnt, base, 0, 0, 0, Array.get(U32, a, idx)),
    P.sort_go(1n+f, 0, k, cnt, base, klb, kex, kg, (a, v)),
    PS.sort_next(f, k, cnt, base, 0, 0, 0, 9,
        A.sel(A.ge01(k, cnt), 9, 1), Equal.sym(U32,
          A.sel(A.ge01(k, cnt), 9, 1), 9, eph),
        Array.get(U32, a, idx), Array.get(U32, a, idx), {==}),
    TW.TW.read_use(
      q => PS.SrtSigma(f, S9{}, k, cnt, count, m0, base, x, 0, 0, 0, q),
      a, idx, m, ev,
      a1 => w1 => e01r => ev1 => ew1 =>
        +inv9 : PS.SrtInv(S9{}, jn, count, m, m0, base, x, a1, w1, 0, 0, 0) =
          Arr.DPair{ev1, Arr.DPair{einv, efr}}
        c9(a1, w1, hd, inv9, hb9)))

def PS.s0_cont(+f: Nat, +k: U32, +cnt: U32, +jn: Nat, +count: Nat, +rr: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32,
    a: Array<U32>, +v: U32, +m: EV.EV.Tr, +klb: U32, +kex: U32, +kg: U32,
    +hk: {k == U32.from_nat(jn) : U32},
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hjn: {Nat.is_le(jn, count) == True{} : Bool},
    +hgf: {U32.is_ge(k, cnt) == False{} : Bool},
    +hk31: {U32.is_lt(k, 2147483648) == True{} : Bool},
    +hc31: {U32.is_lt(cnt, 2147483648) == True{} : Bool},
    +d: Nat,
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +hd: EV.EV.TDepth(d, m),
    +hb: {Nat.is_le(PS.sneed2(S0{}, rr), 1n+f) == True{} : Bool},
    inv: PS.SrtInv(S0{}, jn, count, m, m0, base, x, a, v, klb, kex, kg),
    c1: (@b: Array<U32> -> @w: U32 ->
         EV.EV.TDepth(d, m) ->
         PS.SrtInv(S1{}, jn, count, m, m0, base, x, b, w, 0, 0, 0) ->
         {Nat.is_le(PS.sneed2(S1{}, rr), f) == True{} : Bool} ->
         PS.SrtSigma(f, S1{}, k, cnt, count, m0, base, x, 0, 0, 0, (b, w)))) ->
  PS.SrtSigma(1n+f, S0{}, k, cnt, count, m0, base, x, klb, kex, kg, (a, v)):
  Arr.DPair{+ev, +r1} = inv
  Arr.DPair{+etl, +r2} = r1
  Arr.DPair{+eta, +efr} = r2
  +idx : U32 = U32.add(base, U32.mul(k, 3))
  +idxv : U32 = U32.add(base, U32.mul(U32.from_nat(jn), 3))
  +eidx : {idx == idxv : U32} =
    Equal.cong(U32, U32, z => U32.add(base, U32.mul(z, 3)), k,
      U32.from_nat(jn), hk)
  +hlt1 : {U32.is_lt(k, cnt) == True{} : Bool} =
    TW.TW.u32_not_ge_lt(k, cnt, hgf)
  +hnlt : {Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)),
      U32.is_lt(k, cnt), True{},
      Equal.sym(Bool, U32.is_lt(k, cnt),
        Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)), FU.FU.u32_is_lt_nat(k, cnt)),
      hlt1)
  +hnp : {Nat.is_lt(jn, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(jn, count, FT.FT.pow2(d), hjn, hcd)
  +ekn : {U32.to_nat(k) == jn : Nat} =
    Equal.trans(Nat, U32.to_nat(k), U32.to_nat(U32.from_nat(jn)), jn,
      Equal.cong(U32, Nat, U32.to_nat, k, U32.from_nat(jn), hk),
      FT.FT.u32_to_nat_from_nat(d, jn, hlt, hnp))
  +ecn : {U32.to_nat(cnt) == count : Nat} =
    Equal.trans(Nat, U32.to_nat(cnt), U32.to_nat(U32.from_nat(count)), count,
      Equal.cong(U32, Nat, U32.to_nat, cnt, U32.from_nat(count), hcnt),
      FT.FT.u32_to_nat_from_nat(d, count, hlt, hcd))
  +hjlt : {Nat.is_lt(jn, count) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(jn, count),
      Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)), True{},
      Equal.trans(Bool, Nat.is_lt(jn, count), Nat.is_lt(jn, U32.to_nat(cnt)),
        Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)),
        Equal.cong(Nat, Bool, z => Nat.is_lt(jn, z), count, U32.to_nat(cnt),
          Equal.sym(Nat, U32.to_nat(cnt), count, ecn)),
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(cnt)), jn,
          U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), jn, ekn))),
      hnlt)
  +hb1 : {Nat.is_le(PS.sneed2(S1{}, rr), f) == True{} : Bool} =
    NatProof.Nat.le_fuel(PS.sneed2(S1{}, rr), PS.sneed2(S0{}, rr), f,
      PS.need2_lt(rr, 31n, 32n, {==}), hb)
  +e00 : {A.ge01(k, cnt) == 0 : U32} =
    Equal.trans(U32, A.ge01(k, cnt), FA.FA.b01(U32.is_ge(k, cnt)), 0,
      FA.FA.ge01_eq(k, cnt, hk31, hc31),
      Equal.cong(Bool, U32, FA.FA.b01, U32.is_ge(k, cnt), False{}, hgf))
  +eph : {A.sel(A.ge01(k, cnt), 9, 1) == 1 : U32} =
    Equal.trans(U32, A.sel(A.ge01(k, cnt), 9, 1), A.sel(0, 9, 1), 1,
      Equal.cong(U32, U32, z => A.sel(z, 9, 1), A.ge01(k, cnt), 0, e00),
      FA.FA.sel_false(9, 1))
  PS.srec(count, m0, base, x,
    P.sort_go(f, 1, k, cnt, base, 0, 0, 0, Array.get(U32, a, idx)),
    P.sort_go(1n+f, 0, k, cnt, base, klb, kex, kg, (a, v)),
    PS.sort_next(f, k, cnt, base, 0, 0, 0, 1,
      A.sel(A.ge01(k, cnt), 9, 1), Equal.sym(U32,
        A.sel(A.ge01(k, cnt), 9, 1), 1, eph),
      Array.get(U32, a, idx), Array.get(U32, a, idx), {==}),
    TW.TW.read_use(
      q => PS.SrtSigma(f, S1{}, k, cnt, count, m0, base, x, 0, 0, 0, q),
      a, idx, m, ev,
      a1 => w1 => e01r => ev1 => ew1 =>
        +w : U32 = w1
        +ew : {w == EV.EV.vget(m, idxv) : U32} =
          Equal.trans(U32, w, EV.EV.vget(m, idx), EV.EV.vget(m, idxv), ew1,
            Equal.cong(U32, U32, z => EV.EV.vget(m, z), idx, idxv, eidx))
        +hw0 : {w == PS.lb(PS.tri_at(m, base, U32.from_nat(jn))) : U32} = ew
        +hw : {w == PS.lb(PS.nth(jn, PS.tris(m0, base, count))) : U32} =
          Equal.trans(U32, w, PS.lb(PS.tri_at(m, base, U32.from_nat(jn))),
            PS.lb(PS.nth(jn, PS.tris(m0, base, count))), hw0,
            Equal.cong(PS.Tri, U32, PS.lb,
              PS.tri_at(m, base, U32.from_nat(jn)),
              PS.nth(jn, PS.tris(m0, base, count)), eta))
        +inv1 : PS.SrtInv(S1{}, jn, count, m, m0, base, x, a1, w, 0, 0, 0) =
          Arr.DPair{ev1, Arr.DPair{etl, Arr.DPair{eta, Arr.DPair{hw, efr}}}}
        c1(a1, w, hd, inv1, hb1)))

# ---------------------------------------------------------------------------
# The depth of the view through one insertion
# ---------------------------------------------------------------------------
#
# The loop's turns write the buffer, so the depth fact of the view has to
# survive an insertion: every write keeps the shape of the tree
# (`EV.tdepth_vset`), and a read keeps the array. The lemma below is the same
# unfolding of `P.ins_go` the machine does, so the phase is a parameter and the
# read phases go through a continuation.

def PS.read_dp(+d: Nat, a: Array<U32>, +i: U32, +m: EV.EV.Tr,
    +evm: {EV.EV.view(a) == m : EV.EV.Tr}, hd: EV.EV.TDepth(d, m)) ->
  EV.EV.TDepth(d,
    EV.EV.view(Arr.Arr.fst(Array<U32>, U32, Array.get(U32, a, i)))):
  TW.TW.read_use(
    q => EV.EV.TDepth(d, EV.EV.view(Arr.Arr.fst(Array<U32>, U32, q))),
    a, i, m, evm,
    a3 => w => e0 => ev3 => ew3 =>
      %Equal.sym(EV.EV.Tr, EV.EV.view(a3), m, ev3) : EV.EV.TDepth(d, _)
      hd)


# ---------------------------------------------------------------------------
# The insertion's frame past its region
# ---------------------------------------------------------------------------
#
# A turn of the sort loop inserts the key at slot `j` and writes only the
# slots up to `j`, so every slot from `1+j` on keeps its tuple. The insertion's
# result reports the first of those slots; the whole suffix needs the frame at
# the three cells of each later slot, which is the generic cell frame of
# `PS.ins_gen` instantiated per cell. The lemmas below build that suffix.

# A suffix past the end of a list is empty.
def PS.drp_ge_len(k: Nat, xs: +List<PS.Tri>,
    +h: {Nat.is_le(PS.len(xs), k) == True{} : Bool}) ->
  {PS.drp(k, xs) == Nil{} : +List<PS.Tri>}:
  match k xs:
    case 0n Nil{}:
      {==}
    case 0n Con{+h2, +t2}:
      Empty.absurd({PS.drp(0n, Con{h2, t2}) == Nil{} : +List<PS.Tri>},
        Logic.Proof.false_ne_true(h))
    case 1n++kp Nil{}:
      {==}
    case 1n++kp Con{+h2, +t2}:
      PS.drp_ge_len(kp, t2, NatProof.Nat.is_le_succ_inv(PS.len(t2), kp, h))

# Dropping a prefix of a list with one tuple appended drops it from the inner
# list, as long as the prefix is inside the inner list.
def PS.drp_snoc(+k: Nat, xs: +List<PS.Tri>, +y: PS.Tri,
    +h: {Nat.is_le(k, PS.len(xs)) == True{} : Bool}) ->
  {PS.drp(k, PS.snoc(xs, y)) == PS.snoc(PS.drp(k, xs), y) : +List<PS.Tri>}:
  match k xs:
    case 0n _:
      {==}
    case 1n++kp Nil{}:
      Empty.absurd(
        {PS.drp(1n+kp, PS.snoc(Nil{}, y)) == PS.snoc(PS.drp(1n+kp, Nil{}), y)
         : +List<PS.Tri>},
        Logic.Proof.false_ne_true(h))
    case 1n++kp Con{+h2, +t2}:
      PS.drp_snoc(kp, t2, y, NatProof.Nat.is_le_succ_inv(kp, PS.len(t2), h))

# A truncated slot is not longer than the whole one.
def PS.mul3_le(+i: Nat, +c: Nat,
    +h: {Nat.is_le(i, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(i, 3n), Nat.mul(c, 3n)) == True{} : Bool}:
  CB.CB.is_le_mul_l(i, c, 3n, h)

# The buffer's cell bound at a smaller slot.
def PS.buf_lt(+dd: Nat, +base: U32, +c: Nat, +i: Nat,
    +hci: {Nat.is_le(i, c) == True{} : Bool},
    +hbuf: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n),
            FT.FT.pow2(dd)) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(i, 3n)), 2n),
            FT.FT.pow2(dd)) == True{} : Bool}:
  NatProof.Nat.is_le_lt_trans(
    Nat.add(Nat.add(U32.to_nat(base), Nat.mul(i, 3n)), 2n),
    Nat.add(Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n),
    FT.FT.pow2(dd),
    NatProof.Nat.is_le_add_r(
      Nat.add(U32.to_nat(base), Nat.mul(i, 3n)),
      Nat.add(U32.to_nat(base), Nat.mul(c, 3n)), 2n,
      NatProof.Nat.is_le_add_l(Nat.mul(i, 3n), Nat.mul(c, 3n),
        U32.to_nat(base), PS.mul3_le(i, c, hci))),
    hbuf)

# The frame of one machine run at its cell, on the code's own array.
def PS.ins_frame_of(+d: Nat, +j: Nat, +xs: +List<PS.Tri>, +klb: U32,
    +kex: U32, +kg: U32, +base: U32, +x: U32, +v: U32, +m: EV.EV.Tr,
    k: U32, -a: Array<U32>, r: Array<U32>,
    +er: {r == P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb,
            kex, kg, base, 0, 0, 0, (a, v)) : Array<U32>},
    s: Sigma<&1, &1, Array<U32>, r1 =>
        PS.InsG(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), P0{}, k, klb, kex,
          kg, base, 0, 0, 0, (a, v), r1, j, xs, x, m, d)>) ->
  {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m, x) : U32}:
  (r1, q1) = s
  (e1, q2) = q1
  (el1, q3) = q2
  (ef1, q4) = q3
  (et1, ht1) = q4
  +er1 : {r1 == r : Array<U32>} =
    Equal.trans(Array<U32>, r1,
      P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
        base, 0, 0, 0, (a, v)), r, e1,
      Equal.sym(Array<U32>, r,
        P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
          base, 0, 0, 0, (a, v)), er))
  Equal.trans(U32, EV.EV.vget(EV.EV.view(r), x),
    EV.EV.vget(EV.EV.view(r1), x), EV.EV.vget(m, x),
    Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x), EV.EV.view(r),
      EV.EV.view(r1),
      Equal.sym(EV.EV.Tr, EV.EV.view(r1), EV.EV.view(r),
        Equal.cong(Array<U32>, EV.EV.Tr, EV.EV.view, r1, r, er1))),
    ef1)

# One cell of the insertion's frame: the generic cell frame of the machine at a
# chosen cell, put on the array the code's own call hands back.
def PS.ins_cell_frame(+d: Nat, +j: Nat, +xs: +List<PS.Tri>, +klb: U32,
    +kex: U32, +kg: U32, +base: U32, +v: U32, +m: EV.EV.Tr,
    +hd: EV.EV.TDepth(d, m), +x: U32,
    +hout: {PS.outside(x, base, 1n+j) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +k: U32, a: Array<U32>, +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +hk: {k == U32.from_nat(j) : U32},
    +hlen: {PS.len(xs) == j : Nat},
    +hs: {PS.Sorted(xs) == True{} : Bool},
    +hg: {PS.gt_all(T{klb, kex, kg}, PS.drp(j, xs)) == True{} : Bool},
    +hcontent: {PS.tris(m, base, 1n+j)
                == PS.app(PS.tak(j, xs), T{klb, kex, kg} <> PS.drp(j, xs))
                : +List<PS.Tri>},
    +hzxs: {PS.zfall(d, xs) == True{} : Bool},
    +hzkey: {PS.zf3d(d, T{klb, kex, kg}) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, j) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +p: Nat, +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hcnt: {Nat.is_lt(1n+j, FT.FT.pow2(p)) == True{} : Bool},
    +hknp: {Nat.is_lt(j, FT.FT.pow2(p)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +h3n: {Nat.is_lt(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbn: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(j, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +dec: Bool, +edec: PS.Dec(P0{}, dec, klb, kex, kg, 0, 0, 0, v),
    +sh: PS.Shift(P0{}, klb, kex, kg, 0, 0, 0),
    r: Array<U32>,
    +er: {r == P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb,
            kex, kg, base, 0, 0, 0, (a, v)) : Array<U32>}) ->
  {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m, x) : U32}:
  +hknj : {Nat.is_le(j, j) == True{} : Bool} = NatProof.Nat.is_le_refl(j)
  +hknx : {Nat.is_lt(j, 1n+j) == True{} : Bool} =
    NatProof.Nat.is_lt_succ_self(j)
  +hdp : {Nat.is_lt(p, 32n) == True{} : Bool} = PS.p_lt32(p, hp)
  +hknp0 : {Nat.is_lt(j, FT.FT.pow2(p)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(j, 1n+j, FT.FT.pow2(p), hknx,
      NatProof.Nat.is_le_of_lt(1n+j, FT.FT.pow2(p), hcnt))
  +ekn : {U32.to_nat(k) == j : Nat} =
    Equal.trans(Nat, U32.to_nat(k), U32.to_nat(U32.from_nat(j)), j,
      Equal.cong(U32, Nat, U32.to_nat, k, U32.from_nat(j), hk),
      FT.FT.u32_to_nat_from_nat(p, j, hdp, hknp0))
  +emul : {Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n)
           == Nat.add(Nat.mul(j, 8n), 32n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, 8n), 32n), U32.to_nat(k), j,
      ekn)
  +hb : {Nat.is_le(PS.sneed(P0{}, j),
                   Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.add(Nat.mul(j, 8n), 32n),
        Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n)),
      Nat.is_le(Nat.add(Nat.mul(j, 8n), 32n), Nat.add(Nat.mul(j, 8n), 32n)),
      True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_le(Nat.add(Nat.mul(j, 8n), 32n), z),
        Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
        Nat.add(Nat.mul(j, 8n), 32n), emul),
      NatProof.Nat.is_le_refl(Nat.add(Nat.mul(j, 8n), 32n)))
  +inv : PS.InsInv(P0{}, j, xs, m, a, v, 0, 0, 0, T{klb, kex, kg}, base, m, j) =
    Arr.DPair{evm, {==}}
  PS.ins_frame_of(d, j, xs, klb, kex, kg, base, x, v, m, k, a, r, er,
    PS.ins_gen(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), P0{}, k, klb, kex,
      kg, base, 0, 0, 0, a, v, d, m, hd, x, m, {==}, j, xs, T{klb, kex, kg}, j,
      hk, hlen, hknj, hs, hg, hcontent, hlt, hd30, hzb, p, hp, hcnt, h3d, hbd,
      h3n, hbn, hknp, hk3, hkb, hknx, hout, hzxs, hzkey, hzx, hpos, dec, edec,
      sh, hb, inv))

# A cell at or past the region's start is outside the region.
def PS.outside_of(+base: U32, +cnt: Nat, +x: U32, +xx: Nat,
    +ex: {U32.to_nat(x) == xx : Nat},
    +h: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(cnt, 3n)), xx) == True{}
        : Bool}) ->
  {PS.outside(x, base, cnt) == True{} : Bool}:
  +h2 : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(cnt, 3n)), U32.to_nat(x))
         == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(U32.to_nat(base), Nat.mul(cnt, 3n)), xx,
      U32.to_nat(x), Equal.sym(Nat, U32.to_nat(x), xx, ex), h)
  PS.bool_or_r(Nat.is_lt(U32.to_nat(x), U32.to_nat(base)),
    Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(cnt, 3n)), U32.to_nat(x)), h2)

# A view rebuilds its own array: the proof side can take as many fresh arrays
# as it needs out of a `Data` view.
def PS.unview_view(a: Array<U32>) -> {EV.EV.unview(EV.EV.view(a)) == a : Array<U32>}:
  match a:
    case ALeaf{+x}:
      {==}
    case ANode{xs, ys}:
      Equal.trans(Array<U32>, EV.EV.unview(EV.EV.view(ANode{xs, ys})),
        ANode{EV.EV.unview(EV.EV.view(xs)), EV.EV.unview(EV.EV.view(ys))},
        ANode{xs, ys}, {==},
        Equal.trans(Array<U32>,
          ANode{EV.EV.unview(EV.EV.view(xs)), EV.EV.unview(EV.EV.view(ys))},
          ANode{xs, EV.EV.unview(EV.EV.view(ys))}, ANode{xs, ys},
          Equal.cong(Array<U32>, Array<U32>,
            z => ANode{z, EV.EV.unview(EV.EV.view(ys))},
            EV.EV.unview(EV.EV.view(xs)), xs, PS.unview_view(xs)),
          Equal.cong(Array<U32>, Array<U32>, z => ANode{xs, z},
            EV.EV.unview(EV.EV.view(ys)), ys, PS.unview_view(ys))))

# The fuel the code hands the insertion is the bound of its first phase.
def PS.ins_sneed_hb(+j: Nat, +k: U32, +hk: {k == U32.from_nat(j) : U32},
    +p: Nat, +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hcnt: {Nat.is_lt(1n+j, FT.FT.pow2(p)) == True{} : Bool}) ->
  {Nat.is_le(PS.sneed(P0{}, j),
             Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n)) == True{} : Bool}:
  +hdp : {Nat.is_lt(p, 32n) == True{} : Bool} = PS.p_lt32(p, hp)
  +hknp0 : {Nat.is_lt(j, FT.FT.pow2(p)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(j, 1n+j, FT.FT.pow2(p),
      NatProof.Nat.is_lt_succ_self(j),
      NatProof.Nat.is_le_of_lt(1n+j, FT.FT.pow2(p), hcnt))
  +ekn : {U32.to_nat(k) == j : Nat} =
    Equal.trans(Nat, U32.to_nat(k), U32.to_nat(U32.from_nat(j)), j,
      Equal.cong(U32, Nat, U32.to_nat, k, U32.from_nat(j), hk),
      FT.FT.u32_to_nat_from_nat(p, j, hdp, hknp0))
  +emul : {Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n)
           == Nat.add(Nat.mul(j, 8n), 32n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, 8n), 32n), U32.to_nat(k), j,
      ekn)
  Equal.trans(Bool, Nat.is_le(Nat.add(Nat.mul(j, 8n), 32n),
      Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n)),
    Nat.is_le(Nat.add(Nat.mul(j, 8n), 32n), Nat.add(Nat.mul(j, 8n), 32n)),
    True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(Nat.mul(j, 8n), 32n), z),
      Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
      Nat.add(Nat.mul(j, 8n), 32n), emul),
    NatProof.Nat.is_le_refl(Nat.add(Nat.mul(j, 8n), 32n)))

# The same frame with the array rebuilt from the view: the run reads the view,
# so the code term it belongs to is the code's call on `EV.unview(m)`, and the
# fact is a statement about the view alone.
def PS.ins_cell_at(+d: Nat, +j: Nat, +xs: +List<PS.Tri>, +klb: U32,
    +kex: U32, +kg: U32, +base: U32, +v: U32, +m: EV.EV.Tr,
    +hd: EV.EV.TDepth(d, m), +x: U32,
    +hout: {PS.outside(x, base, 1n+j) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +k: U32,
    +hk: {k == U32.from_nat(j) : U32},
    +hlen: {PS.len(xs) == j : Nat},
    +hs: {PS.Sorted(xs) == True{} : Bool},
    +hg: {PS.gt_all(T{klb, kex, kg}, PS.drp(j, xs)) == True{} : Bool},
    +hcontent: {PS.tris(m, base, 1n+j)
                == PS.app(PS.tak(j, xs), T{klb, kex, kg} <> PS.drp(j, xs))
                : +List<PS.Tri>},
    +hzxs: {PS.zfall(d, xs) == True{} : Bool},
    +hzkey: {PS.zf3d(d, T{klb, kex, kg}) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, j) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +p: Nat, +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +hcnt: {Nat.is_lt(1n+j, FT.FT.pow2(p)) == True{} : Bool},
    +hknp: {Nat.is_lt(j, FT.FT.pow2(p)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +h3n: {Nat.is_lt(Nat.mul(1n+j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hbn: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(1n+j, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(j, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(j, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +dec: Bool, +edec: PS.Dec(P0{}, dec, klb, kex, kg, 0, 0, 0, v),
    +sh: PS.Shift(P0{}, klb, kex, kg, 0, 0, 0)) ->
  {EV.EV.vget(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0,
      k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), x)
   == EV.EV.vget(m, x) : U32}:
  PS.ins_frame_of(d, j, xs, klb, kex, kg, base, x, v, m, k,
    EV.EV.unview(m),
    P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
      base, 0, 0, 0, (EV.EV.unview(m), v)),
    {==},
    PS.ins_gen(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), P0{}, k, klb, kex,
      kg, base, 0, 0, 0, EV.EV.unview(m), v, d, m, hd, x, m, {==}, j, xs,
      T{klb, kex, kg}, j, hk, hlen,
      NatProof.Nat.is_le_refl(j), hs, hg, hcontent, hlt, hd30, hzb, p, hp,
      hcnt, h3d, hbd, h3n, hbn, hknp, hk3, hkb,
      NatProof.Nat.is_lt_succ_self(j), hout, hzxs, hzkey, hzx, hpos, dec,
      edec, sh, PS.ins_sneed_hb(j, k, hk, p, hp, hcnt), Arr.DPair{
        EV.EV.view_unview(m), {==}}))

# Every slot from `1+j` on keeps its tuple: the three cells of the slot are
# outside the insertion's region, so each of them is the one the view had
# before the insertion.
def PS.slot_after_ins(+d: Nat, +j: Nat, +xs: +List<PS.Tri>, +klb: U32,
    +kex: U32, +kg: U32, +base: U32, +v: U32, +m: EV.EV.Tr,
    +hd: EV.EV.TDepth(d, m), +i: Nat, +count: Nat, +p: Nat,
    +hi: {Nat.is_le(Nat.add(1n, j), i) == True{} : Bool},
    +hic: {Nat.is_lt(i, count) == True{} : Bool},
    +hcntp: {Nat.is_lt(count, FT.FT.pow2(p)) == True{} : Bool},
    +hbuf: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +k: U32,
    +hk: {k == U32.from_nat(j) : U32},
    +hlen: {PS.len(xs) == j : Nat},
    +hs: {PS.Sorted(xs) == True{} : Bool},
    +hg: {PS.gt_all(T{klb, kex, kg}, PS.drp(j, xs)) == True{} : Bool},
    +hcontent: {PS.tris(m, base, 1n+j)
                == PS.app(PS.tak(j, xs), T{klb, kex, kg} <> PS.drp(j, xs))
                : +List<PS.Tri>},
    +hzxs: {PS.zfall(d, xs) == True{} : Bool},
    +hzkey: {PS.zf3d(d, T{klb, kex, kg}) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, j) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +dec: Bool, +edec: PS.Dec(P0{}, dec, klb, kex, kg, 0, 0, 0, v),
    +sh: PS.Shift(P0{}, klb, kex, kg, 0, 0, 0)) ->
  {PS.tri_at(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0,
      k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base,
      U32.from_nat(i))
   == PS.tri_at(m, base, U32.from_nat(i)) : PS.Tri}:
  +hdp : {Nat.is_lt(p, 32n) == True{} : Bool} = PS.p_lt32(p, hp)
  +hlc : {Nat.is_le(i, count) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(i, count, hic)
  +hip : {Nat.is_lt(i, FT.FT.pow2(p)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(i, count, FT.FT.pow2(p), hic,
      NatProof.Nat.is_le_of_lt(count, FT.FT.pow2(p), hcntp))
  +ej : {U32.to_nat(U32.from_nat(i)) == i : Nat} =
    FT.FT.u32_to_nat_from_nat(p, i, hdp, hip)
  +hj : {Nat.is_lt(U32.to_nat(U32.from_nat(i)), FT.FT.pow2(p)) == True{}
         : Bool} =
    PS.lt_eq_l(U32.to_nat(U32.from_nat(i)), i, FT.FT.pow2(p), ej, hip)
  +h2a : {Nat.is_le(Nat.mul(count, 3n),
      Nat.add(U32.to_nat(base), Nat.mul(count, 3n))) == True{} : Bool} =
    NatProof.Nat.is_le_add_self_l(U32.to_nat(base), Nat.mul(count, 3n))
  +h2b : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n)) == True{}
      : Bool} =
    CB.CB.is_le_add_self_r(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n)
  +h2c : {Nat.is_le(Nat.mul(count, 3n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n)) == True{}
      : Bool} =
    NatProof.Nat.is_le_trans(Nat.mul(count, 3n),
      Nat.add(U32.to_nat(base), Nat.mul(count, 3n)),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n), h2a, h2b)
  +h2 : {Nat.is_lt(Nat.mul(count, 3n), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.mul(count, 3n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
      FT.FT.pow2(d), h2c, hbuf)
  +h3i : {Nat.is_lt(Nat.mul(i, 3n), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.mul(i, 3n), Nat.mul(count, 3n),
      FT.FT.pow2(d), PS.mul3_le(i, count, hlc), h2)
  +hm : {Nat.is_lt(Nat.mul(U32.to_nat(U32.from_nat(i)), 3n), FT.FT.pow2(d))
         == True{} : Bool} =
    PS.lt_eq_l(Nat.mul(U32.to_nat(U32.from_nat(i)), 3n), Nat.mul(i, 3n),
      FT.FT.pow2(d),
      Equal.cong(Nat, Nat, z => Nat.mul(z, 3n), U32.to_nat(U32.from_nat(i)),
        i, ej), h3i)
  +B : Nat = Nat.add(U32.to_nat(base), Nat.mul(i, 3n))
  +ei : {U32.to_nat(U32.add(base, U32.mul(U32.from_nat(i), 3))) == B : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(base, U32.mul(U32.from_nat(i), 3))),
      Nat.add(U32.to_nat(base), Nat.mul(U32.to_nat(U32.from_nat(i)), 3n)), B,
      PS.slot_val(d, base, U32.from_nat(i), p, hlt, hd30, hzb, hj, hp, hm),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(base), Nat.mul(z, 3n)),
        U32.to_nat(U32.from_nat(i)), i, ej))
  +hwb : {Nat.is_lt(Nat.add(B, 2n), FT.FT.pow2(d)) == True{} : Bool} =
    PS.buf_lt(d, base, count, i, hlc, hbuf)
  +hB2 : {Nat.is_lt(B, Nat.add(B, 2n)) == True{} : Bool} = PS.lt_add2(B)
  +hB : {Nat.is_lt(B, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(B, Nat.add(B, 2n), FT.FT.pow2(d), hB2,
      NatProof.Nat.is_le_of_lt(Nat.add(B, 2n), FT.FT.pow2(d), hwb))
  +hz0 : {Arr.Arr.u32_zero_from(d,
            U32.add(base, U32.mul(U32.from_nat(i), 3))) == True{} : Bool} =
    PS.zf_val(d, U32.add(base, U32.mul(U32.from_nat(i), 3)), B, hlt, ei, hB)
  +e1 : {U32.to_nat(U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 1))
         == Nat.add(B, 1n) : Nat} =
    PS.slot_add1(d, U32.add(base, U32.mul(U32.from_nat(i), 3)), B, hlt, hd30,
      hz0, ei)
  +hB1 : {Nat.is_lt(Nat.add(B, 1n), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(B, 1n), Nat.add(B, 2n),
      FT.FT.pow2(d), FT.FT.nat_lt_add_l(1n, 2n, B, {==}),
      NatProof.Nat.is_le_of_lt(Nat.add(B, 2n), FT.FT.pow2(d), hwb))
  +hz1 : {Arr.Arr.u32_zero_from(d,
            U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 1))
          == True{} : Bool} =
    PS.zf_val(d, U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 1),
      Nat.add(B, 1n), hlt, e1, hB1)
  +e2 : {U32.to_nat(U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 2))
         == Nat.add(B, 2n) : Nat} =
    PS.slot_add2(d, U32.add(base, U32.mul(U32.from_nat(i), 3)), B, hlt, hd30,
      hz0, ei)
  +hz2 : {Arr.Arr.u32_zero_from(d,
            U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 2))
          == True{} : Bool} =
    PS.zf_val(d, U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 2),
      Nat.add(B, 2n), hlt, e2, hwb)
  +hle : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, j), 3n)), B)
          == True{} : Bool} =
    NatProof.Nat.is_le_add_l(Nat.mul(Nat.add(1n, j), 3n), Nat.mul(i, 3n),
      U32.to_nat(base), PS.mul3_le(Nat.add(1n, j), i, hi))
  +hout0 : {PS.outside(U32.add(base, U32.mul(U32.from_nat(i), 3)), base, 1n+j)
            == True{} : Bool} =
    PS.outside_of(base, 1n+j, U32.add(base, U32.mul(U32.from_nat(i), 3)), B,
      ei, hle)
  +hle1 : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, j), 3n)),
      Nat.add(B, 1n)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(base),
        Nat.mul(Nat.add(1n, j), 3n)), B, Nat.add(B, 1n), hle,
      CB.CB.is_le_add_self_r(B, 1n))
  +hout1 : {PS.outside(U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 1),
      base, 1n+j) == True{} : Bool} =
    PS.outside_of(base, 1n+j,
      U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 1), Nat.add(B, 1n),
      e1, hle1)
  +hle2 : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, j), 3n)),
      Nat.add(B, 2n)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(base),
        Nat.mul(Nat.add(1n, j), 3n)), B, Nat.add(B, 2n), hle,
      CB.CB.is_le_add_self_r(B, 2n))
  +hout2 : {PS.outside(U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 2),
      base, 1n+j) == True{} : Bool} =
    PS.outside_of(base, 1n+j,
      U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 2), Nat.add(B, 2n),
      e2, hle2)
  +hcnt : {Nat.is_lt(Nat.add(1n, j), FT.FT.pow2(p)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(1n, j), count, FT.FT.pow2(p),
      NatProof.Nat.is_le_lt_trans(Nat.add(1n, j), i, count, hi, hic),
      NatProof.Nat.is_le_of_lt(count, FT.FT.pow2(p), hcntp))
  +hknp : {Nat.is_lt(j, FT.FT.pow2(p)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(j, Nat.add(1n, j), FT.FT.pow2(p),
      NatProof.Nat.is_lt_succ_self(j),
      NatProof.Nat.is_le_of_lt(Nat.add(1n, j), FT.FT.pow2(p), hcnt))
  +hlj : {Nat.is_le(Nat.add(1n, j), count) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(Nat.add(1n, j), count,
      NatProof.Nat.is_le_lt_trans(Nat.add(1n, j), i, count, hi, hic))
  +hcnj : {Nat.is_le(Nat.mul(Nat.add(1n, j), 3n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n)) == True{}
      : Bool} =
    NatProof.Nat.is_le_trans(Nat.mul(Nat.add(1n, j), 3n),
      Nat.mul(count, 3n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
      PS.mul3_le(Nat.add(1n, j), count, hlj), h2c)
  +h3d : {Nat.is_le(Nat.mul(Nat.add(1n, j), 3n), FT.FT.pow2(d)) == True{}
          : Bool} =
    NatProof.Nat.is_le_trans(Nat.mul(Nat.add(1n, j), 3n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
      FT.FT.pow2(d), hcnj, NatProof.Nat.is_le_of_lt(
        Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
        FT.FT.pow2(d), hbuf))
  +hbd : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, j), 3n)),
      FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(
      Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, j), 3n)),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
      FT.FT.pow2(d),
      NatProof.Nat.is_le_trans(
        Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, j), 3n)),
        Nat.add(U32.to_nat(base), Nat.mul(count, 3n)),
        Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
        NatProof.Nat.is_le_add_l(Nat.mul(Nat.add(1n, j), 3n),
          Nat.mul(count, 3n), U32.to_nat(base),
          PS.mul3_le(Nat.add(1n, j), count, hlj)),
        h2b),
      NatProof.Nat.is_le_of_lt(
        Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
        FT.FT.pow2(d), hbuf))
  +h3n : {Nat.is_lt(Nat.mul(Nat.add(1n, j), 3n), FT.FT.pow2(d)) == True{}
          : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.mul(Nat.add(1n, j), 3n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
      FT.FT.pow2(d), hcnj, hbuf)
  +hbn : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
        Nat.mul(Nat.add(1n, j), 3n)), 2n), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, j), 3n)), 2n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
      FT.FT.pow2(d),
      NatProof.Nat.is_le_add_r(
        Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, j), 3n)),
        Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n,
        NatProof.Nat.is_le_add_l(Nat.mul(Nat.add(1n, j), 3n),
          Nat.mul(count, 3n), U32.to_nat(base),
          PS.mul3_le(Nat.add(1n, j), count, hlj))),
      hbuf)
  +hk3 : {Nat.is_lt(Nat.mul(j, 3n), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.mul(j, 3n),
      Nat.mul(Nat.add(1n, j), 3n), FT.FT.pow2(d),
      PS.mul3_le(j, Nat.add(1n, j),
        NatProof.Nat.is_le_of_lt(j, Nat.add(1n, j),
          NatProof.Nat.is_lt_succ_self(j))), h3n)
  +hkb : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(j, 3n)), 2n),
          FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(j, 3n)), 2n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, j), 3n)), 2n),
      FT.FT.pow2(d),
      NatProof.Nat.is_le_add_r(
        Nat.add(U32.to_nat(base), Nat.mul(j, 3n)),
        Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, j), 3n)), 2n,
        NatProof.Nat.is_le_add_l(Nat.mul(j, 3n),
          Nat.mul(Nat.add(1n, j), 3n), U32.to_nat(base),
          PS.mul3_le(j, Nat.add(1n, j),
            NatProof.Nat.is_le_of_lt(j, Nat.add(1n, j),
              NatProof.Nat.is_lt_succ_self(j))))),
      hbn)
  +f0 : {EV.EV.vget(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
        32n), 0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))),
      U32.add(base, U32.mul(U32.from_nat(i), 3)))
      == EV.EV.vget(m, U32.add(base, U32.mul(U32.from_nat(i), 3))) : U32} =
    PS.ins_cell_at(d, j, xs, klb, kex, kg, base, v, m, hd,
      U32.add(base, U32.mul(U32.from_nat(i), 3)), hout0, hz0, k, hk, hlen, hs,
      hg, hcontent, hzxs, hzkey, hpos, hlt, hd30, hzb, p, hp, hcnt, hknp, h3d,
      hbd, h3n, hbn, hk3, hkb, dec, edec, sh)
  +f1 : {EV.EV.vget(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
        32n), 0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))),
      U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 1))
      == EV.EV.vget(m, U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 1))
      : U32} =
    PS.ins_cell_at(d, j, xs, klb, kex, kg, base, v, m, hd,
      U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 1), hout1, hz1, k, hk,
      hlen, hs, hg, hcontent, hzxs, hzkey, hpos, hlt, hd30, hzb, p, hp, hcnt,
      hknp, h3d, hbd, h3n, hbn, hk3, hkb, dec, edec, sh)
  +f2 : {EV.EV.vget(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
        32n), 0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))),
      U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 2))
      == EV.EV.vget(m, U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 2))
      : U32} =
    PS.ins_cell_at(d, j, xs, klb, kex, kg, base, v, m, hd,
      U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 2), hout2, hz2, k, hk,
      hlen, hs, hg, hcontent, hzxs, hzkey, hpos, hlt, hd30, hzb, p, hp, hcnt,
      hknp, h3d, hbd, h3n, hbn, hk3, hkb, dec, edec, sh)
  +C0 : U32 = U32.add(base, U32.mul(U32.from_nat(i), 3))
  +C1 : U32 = U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 1)
  +C2 : U32 = U32.add(U32.add(base, U32.mul(U32.from_nat(i), 3)), 2)
  PS.tri_at_concat(
    EV.EV.vget(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
      0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), C0),
    EV.EV.vget(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
      0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), C1),
    EV.EV.vget(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
      0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), C2),
    EV.EV.vget(m, C0), EV.EV.vget(m, C1), EV.EV.vget(m, C2), f0, f1, f2)

# One more slot of the suffix: the tuples from `1+j` on are unchanged once the
# tuples of the shorter list and the next slot's tuple are.
def PS.ins_suf_step(+j: Nat, +base: U32, +k: U32, +klb: U32, +kex: U32,
    +kg: U32, +v: U32, +m: EV.EV.Tr, +cp: Nat,
    +hle: {Nat.is_le(Nat.add(1n, j), cp) == True{} : Bool},
    +ih: {PS.drp(Nat.add(1n, j),
            PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
              32n), 0, k, klb, kex, kg, base, 0, 0, 0,
              (EV.EV.unview(m), v))), base, cp))
         == PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)) : +List<PS.Tri>},
    +hs: {PS.tri_at(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
            32n), 0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))),
          base, U32.from_nat(cp))
         == PS.tri_at(m, base, U32.from_nat(cp)) : PS.Tri}) ->
  {PS.drp(Nat.add(1n, j),
     PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0,
       k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base, 1n+cp))
   == PS.drp(Nat.add(1n, j), PS.tris(m, base, 1n+cp)) : +List<PS.Tri>}:
  +e1 : {PS.drp(Nat.add(1n, j),
      PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0,
        k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base, 1n+cp))
      == PS.snoc(PS.drp(Nat.add(1n, j),
        PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
          0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base, cp)),
        PS.tri_at(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
          32n), 0, k, klb, kex, kg, base, 0, 0, 0,
          (EV.EV.unview(m), v))), base, U32.from_nat(cp)))
      : +List<PS.Tri>} =
    PS.drp_snoc(Nat.add(1n, j),
      PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0,
        k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base, cp),
      PS.tri_at(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
        0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base,
        U32.from_nat(cp)),
      NatProof.Nat.is_le_eq_r(Nat.add(1n, j), cp,
        PS.len(PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
          32n), 0, k, klb, kex, kg, base, 0, 0, 0,
          (EV.EV.unview(m), v))), base, cp)),
        Equal.sym(Nat,
          PS.len(PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k),
            8n), 32n), 0, k, klb, kex, kg, base, 0, 0, 0,
            (EV.EV.unview(m), v))), base, cp)), cp,
          PS.tris_len(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
            32n), 0, k, klb, kex, kg, base, 0, 0, 0,
            (EV.EV.unview(m), v))), base, cp)), hle))
  +e2 : {PS.drp(Nat.add(1n, j), PS.tris(m, base, 1n+cp))
      == PS.snoc(PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)),
        PS.tri_at(m, base, U32.from_nat(cp))) : +List<PS.Tri>} =
    PS.drp_snoc(Nat.add(1n, j), PS.tris(m, base, cp),
      PS.tri_at(m, base, U32.from_nat(cp)),
      NatProof.Nat.is_le_eq_r(Nat.add(1n, j), cp,
        PS.len(PS.tris(m, base, cp)),
        Equal.sym(Nat, PS.len(PS.tris(m, base, cp)), cp,
          PS.tris_len(m, base, cp)), hle))
  +e3 : {PS.snoc(PS.drp(Nat.add(1n, j),
        PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
          0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base, cp)),
        PS.tri_at(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
          32n), 0, k, klb, kex, kg, base, 0, 0, 0,
          (EV.EV.unview(m), v))), base, U32.from_nat(cp)))
      == PS.snoc(PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)),
        PS.tri_at(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
          32n), 0, k, klb, kex, kg, base, 0, 0, 0,
          (EV.EV.unview(m), v))), base, U32.from_nat(cp)))
      : +List<PS.Tri>} =
    Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
      z => PS.snoc(z, PS.tri_at(EV.EV.view(P.ins_go(Nat.add(
        Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg, base, 0, 0, 0,
        (EV.EV.unview(m), v))), base, U32.from_nat(cp))),
      PS.drp(Nat.add(1n, j),
        PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
          0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base, cp)),
      PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)), ih)
  +e4 : {PS.snoc(PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)),
        PS.tri_at(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
          32n), 0, k, klb, kex, kg, base, 0, 0, 0,
          (EV.EV.unview(m), v))), base, U32.from_nat(cp)))
      == PS.snoc(PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)),
        PS.tri_at(m, base, U32.from_nat(cp))) : +List<PS.Tri>} =
    Equal.cong(PS.Tri, +List<PS.Tri>,
      z => PS.snoc(PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)), z),
      PS.tri_at(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
        0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base,
        U32.from_nat(cp)),
      PS.tri_at(m, base, U32.from_nat(cp)), hs)
  Equal.trans(+List<PS.Tri>,
    PS.drp(Nat.add(1n, j),
      PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0,
        k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base, 1n+cp)),
    PS.snoc(PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)),
      PS.tri_at(m, base, U32.from_nat(cp))),
    PS.drp(Nat.add(1n, j), PS.tris(m, base, 1n+cp)),
    Equal.trans(+List<PS.Tri>,
      PS.drp(Nat.add(1n, j),
        PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
          0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base,
          1n+cp)),
      PS.snoc(PS.drp(Nat.add(1n, j),
        PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
          0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base, cp)),
        PS.tri_at(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
          32n), 0, k, klb, kex, kg, base, 0, 0, 0,
          (EV.EV.unview(m), v))), base, U32.from_nat(cp))),
      PS.snoc(PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)),
        PS.tri_at(m, base, U32.from_nat(cp))),
      e1,
      Equal.trans(+List<PS.Tri>,
        PS.snoc(PS.drp(Nat.add(1n, j),
          PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
            32n), 0, k, klb, kex, kg, base, 0, 0, 0,
            (EV.EV.unview(m), v))), base, cp)),
          PS.tri_at(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
            32n), 0, k, klb, kex, kg, base, 0, 0, 0,
            (EV.EV.unview(m), v))), base, U32.from_nat(cp))),
        PS.snoc(PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)),
          PS.tri_at(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
            32n), 0, k, klb, kex, kg, base, 0, 0, 0,
            (EV.EV.unview(m), v))), base, U32.from_nat(cp))),
        PS.snoc(PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)),
          PS.tri_at(m, base, U32.from_nat(cp))),
        e3, e4)),
    Equal.sym(+List<PS.Tri>, PS.drp(Nat.add(1n, j), PS.tris(m, base, 1n+cp)),
      PS.snoc(PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)),
        PS.tri_at(m, base, U32.from_nat(cp))), e2))

# The tuples from `1+j` on are the ones the view had: the list of the first
# `c` tuples of the code's result has the same suffix as the list before the
# insertion.
def PS.ins_suf(+d: Nat, +j: Nat, +xs: +List<PS.Tri>, +klb: U32, +kex: U32,
    +kg: U32, +base: U32, +v: U32, +m: EV.EV.Tr, +hd: EV.EV.TDepth(d, m),
    +count: Nat, +p: Nat, c: Nat,
    +hc: {Nat.is_le(Nat.add(1n, j), c) == True{} : Bool},
    +hcc: {Nat.is_le(c, count) == True{} : Bool},
    +hcntp: {Nat.is_lt(count, FT.FT.pow2(p)) == True{} : Bool},
    +hbuf: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +k: U32,
    +hk: {k == U32.from_nat(j) : U32},
    +hlen: {PS.len(xs) == j : Nat},
    +hs: {PS.Sorted(xs) == True{} : Bool},
    +hg: {PS.gt_all(T{klb, kex, kg}, PS.drp(j, xs)) == True{} : Bool},
    +hcontent: {PS.tris(m, base, 1n+j)
                == PS.app(PS.tak(j, xs), T{klb, kex, kg} <> PS.drp(j, xs))
                : +List<PS.Tri>},
    +hzxs: {PS.zfall(d, xs) == True{} : Bool},
    +hzkey: {PS.zf3d(d, T{klb, kex, kg}) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, j) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +dec: Bool, +edec: PS.Dec(P0{}, dec, klb, kex, kg, 0, 0, 0, v),
    +sh: PS.Shift(P0{}, klb, kex, kg, 0, 0, 0),
    q: Cmp, +hq: {Nat.cmp(Nat.add(1n, j), NatProof.NatPrf.pred(c)) == q : Cmp}) ->
  {PS.drp(Nat.add(1n, j),
     PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0,
       k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base, c))
   == PS.drp(Nat.add(1n, j), PS.tris(m, base, c)) : +List<PS.Tri>}:
  match c:
    case 0n:
      +e0 : {Nat.add(1n, j) == 0n : Nat} =
        NatProof.Nat.eq_zero_of_le_zero(Nat.add(1n, j), hc)
      Empty.absurd(
        {PS.drp(Nat.add(1n, j),
           PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
             32n), 0, k, klb, kex, kg, base, 0, 0, 0,
             (EV.EV.unview(m), v))), base, 0n))
         == PS.drp(Nat.add(1n, j), PS.tris(m, base, 0n)) : +List<PS.Tri>},
        NatProof.NatPrf.zero_ne_succ(j,
          Equal.sym(Nat, Nat.add(1n, j), 0n, e0)))
    case 1n++cp:
      match q:
        case LT{}:
          +hlt1 : {Nat.is_lt(Nat.add(1n, j), cp) == True{} : Bool} =
            PS.nlt_val(Nat.add(1n, j), cp, LT{}, hq, {==})
          +hle1 : {Nat.is_le(Nat.add(1n, j), cp) == True{} : Bool} =
            NatProof.Nat.is_le_of_lt(Nat.add(1n, j), cp, hlt1)
          +hlc1 : {Nat.is_le(cp, count) == True{} : Bool} =
            NatProof.Nat.is_le_trans(cp, 1n+cp, count,
              NatProof.Nat.is_le_of_lt(cp, 1n+cp,
                NatProof.Nat.is_lt_succ_self(cp)), hcc)
          +hlj1 : {Nat.is_lt(cp, count) == True{} : Bool} =
            NatProof.Nat.is_lt_le_trans(cp, 1n+cp, count,
              NatProof.Nat.is_lt_succ_self(cp), hcc)
          +ih1 : {PS.drp(Nat.add(1n, j),
              PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
                32n), 0, k, klb, kex, kg, base, 0, 0, 0,
                (EV.EV.unview(m), v))), base, cp))
              == PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)) : +List<PS.Tri>} =
            PS.ins_suf(d, j, xs, klb, kex, kg, base, v, m, hd, count, p, cp,
              hle1, hlc1, hcntp, hbuf, k, hk, hlen, hs, hg, hcontent, hzxs,
              hzkey, hpos, hlt, hd30, hzb, hp, dec, edec, sh,
              Nat.cmp(Nat.add(1n, j), NatProof.NatPrf.pred(cp)), {==})
          +hsl1 : {PS.tri_at(EV.EV.view(P.ins_go(Nat.add(Nat.mul(
                U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg, base, 0, 0, 0,
                (EV.EV.unview(m), v))), base, U32.from_nat(cp))
              == PS.tri_at(m, base, U32.from_nat(cp)) : PS.Tri} =
            PS.slot_after_ins(d, j, xs, klb, kex, kg, base, v, m, hd, cp,
              count, p, hle1, hlj1, hcntp, hbuf, k, hk, hlen, hs, hg,
              hcontent, hzxs, hzkey, hpos, hlt, hd30, hzb, hp, dec, edec, sh)
          PS.ins_suf_step(j, base, k, klb, kex, kg, v, m, cp, hle1, ih1, hsl1)
        case EQ{}:
          +heq : {Nat.add(1n, j) == cp : Nat} =
            PS.neq_val(Nat.add(1n, j), cp, EQ{}, hq, {==})
          +hle2 : {Nat.is_le(Nat.add(1n, j), cp) == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(Nat.add(1n, j), Nat.add(1n, j), cp, heq,
              NatProof.Nat.is_le_refl(Nat.add(1n, j)))
          +ec2 : {Nat.add(1n, cp) == Nat.add(1n, Nat.add(1n, j)) : Nat} =
            Equal.cong(Nat, Nat, z => Nat.add(1n, z), cp, Nat.add(1n, j),
              Equal.sym(Nat, Nat.add(1n, j), cp, heq))
          +hlj2 : {Nat.is_lt(Nat.add(1n, j), count) == True{} : Bool} =
            NatProof.Nat.is_lt_le_trans(Nat.add(1n, j), 1n+cp, count,
              Equal.trans(Bool,
                Nat.is_lt(Nat.add(1n, j), Nat.add(1n, cp)),
                Nat.is_lt(Nat.add(1n, j), Nat.add(1n, Nat.add(1n, j))),
                True{},
                Equal.cong(Nat, Bool,
                  z => Nat.is_lt(Nat.add(1n, j), z), Nat.add(1n, cp),
                  Nat.add(1n, Nat.add(1n, j)), ec2),
                NatProof.Nat.is_lt_succ_self(Nat.add(1n, j))),
              hcc)
          +eA2 : {PS.drp(Nat.add(1n, j),
              PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
                32n), 0, k, klb, kex, kg, base, 0, 0, 0,
                (EV.EV.unview(m), v))), base, cp)) == Nil{} : +List<PS.Tri>} =
            Equal.trans(+List<PS.Tri>,
              PS.drp(Nat.add(1n, j),
                PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k),
                  8n), 32n), 0, k, klb, kex, kg, base, 0, 0, 0,
                  (EV.EV.unview(m), v))), base, cp)),
              PS.drp(Nat.add(1n, j),
                PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k),
                  8n), 32n), 0, k, klb, kex, kg, base, 0, 0, 0,
                  (EV.EV.unview(m), v))), base, Nat.add(1n, j))),
              Nil{},
              Equal.cong(Nat, +List<PS.Tri>,
                z => PS.drp(Nat.add(1n, j),
                  PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(
                    U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg, base, 0, 0,
                    0, (EV.EV.unview(m), v))), base, z)),
                cp, Nat.add(1n, j), Equal.sym(Nat, Nat.add(1n, j), cp, heq)),
              PS.drp_tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(
                U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg, base, 0, 0, 0,
                (EV.EV.unview(m), v))), base, Nat.add(1n, j)))
          +eB2 : {PS.drp(Nat.add(1n, j), PS.tris(m, base, cp))
                  == Nil{} : +List<PS.Tri>} =
            Equal.trans(+List<PS.Tri>,
              PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)),
              PS.drp(Nat.add(1n, j), PS.tris(m, base, Nat.add(1n, j))), Nil{},
              Equal.cong(Nat, +List<PS.Tri>,
                z => PS.drp(Nat.add(1n, j), PS.tris(m, base, z)),
                cp, Nat.add(1n, j), Equal.sym(Nat, Nat.add(1n, j), cp, heq)),
              PS.drp_tris(m, base, Nat.add(1n, j)))
          +ih2 : {PS.drp(Nat.add(1n, j),
              PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
                32n), 0, k, klb, kex, kg, base, 0, 0, 0,
                (EV.EV.unview(m), v))), base, cp))
              == PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)) : +List<PS.Tri>} =
            Equal.trans(+List<PS.Tri>,
              PS.drp(Nat.add(1n, j),
                PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k),
                  8n), 32n), 0, k, klb, kex, kg, base, 0, 0, 0,
                  (EV.EV.unview(m), v))), base, cp)),
              Nil{}, PS.drp(Nat.add(1n, j), PS.tris(m, base, cp)), eA2,
              Equal.sym(+List<PS.Tri>, PS.drp(Nat.add(1n, j),
                PS.tris(m, base, cp)), Nil{}, eB2))
          +hlj2b : {Nat.is_lt(cp, count) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_lt(cp, count),
              Nat.is_lt(Nat.add(1n, j), count), True{},
              Equal.cong(Nat, Bool, z => Nat.is_lt(z, count), cp,
                Nat.add(1n, j), Equal.sym(Nat, Nat.add(1n, j), cp, heq)),
              hlj2)
          +hsl2 : {PS.tri_at(EV.EV.view(P.ins_go(Nat.add(Nat.mul(
                U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg, base, 0, 0, 0,
                (EV.EV.unview(m), v))), base, U32.from_nat(cp))
              == PS.tri_at(m, base, U32.from_nat(cp)) : PS.Tri} =
            PS.slot_after_ins(d, j, xs, klb, kex, kg, base, v, m, hd, cp,
              count, p, hle2, hlj2b, hcntp, hbuf, k, hk, hlen, hs, hg,
              hcontent, hzxs, hzkey, hpos, hlt, hd30, hzb, hp, dec, edec, sh)
          PS.ins_suf_step(j, base, k, klb, kex, kg, v, m, cp, hle2, ih2, hsl2)
        case GT{}:
          +hgt1 : {Nat.is_lt(cp, Nat.add(1n, j)) == True{} : Bool} =
            PS.nlt_val(cp, Nat.add(1n, j), LT{},
              Equal.trans(Cmp, Nat.cmp(cp, Nat.add(1n, j)),
                PS.cswap(Nat.cmp(Nat.add(1n, j), cp)), LT{},
                PS.ncmp_swap(Nat.add(1n, j), cp),
                Equal.cong(Cmp, Cmp, PS.cswap, Nat.cmp(Nat.add(1n, j), cp),
                  GT{}, hq)),
              {==})
          +hcle1 : {Nat.is_le(Nat.add(1n, cp), Nat.add(1n, j)) == True{}
                    : Bool} =
            TW.TW.succ_le_of_lt(cp, Nat.add(1n, j), hgt1)
          +eA3 : {PS.drp(Nat.add(1n, j),
              PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n),
                32n), 0, k, klb, kex, kg, base, 0, 0, 0,
                (EV.EV.unview(m), v))), base, 1n+cp)) == Nil{}
              : +List<PS.Tri>} =
            PS.drp_ge_len(Nat.add(1n, j),
              PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k),
                8n), 32n), 0, k, klb, kex, kg, base, 0, 0, 0,
                (EV.EV.unview(m), v))), base, 1n+cp),
              NatProof.Nat.is_le_eq_l(Nat.add(1n, j), Nat.add(1n, cp),
                PS.len(PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(
                  U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg, base, 0, 0, 0,
                  (EV.EV.unview(m), v))), base, 1n+cp)),
                Equal.sym(Nat, PS.len(PS.tris(EV.EV.view(P.ins_go(Nat.add(
                  Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg, base,
                  0, 0, 0, (EV.EV.unview(m), v))), base, 1n+cp)), Nat.add(1n, cp),
                  PS.tris_len(EV.EV.view(P.ins_go(Nat.add(Nat.mul(
                    U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg, base, 0, 0,
                    0, (EV.EV.unview(m), v))), base, 1n+cp)), hcle1))
          +eB3 : {PS.drp(Nat.add(1n, j), PS.tris(m, base, 1n+cp)) == Nil{}
                  : +List<PS.Tri>} =
            PS.drp_ge_len(Nat.add(1n, j), PS.tris(m, base, 1n+cp),
              NatProof.Nat.is_le_eq_l(Nat.add(1n, j), Nat.add(1n, cp),
                PS.len(PS.tris(m, base, 1n+cp)),
                Equal.sym(Nat, PS.len(PS.tris(m, base, 1n+cp)),
                  Nat.add(1n, cp), PS.tris_len(m, base, 1n+cp)), hcle1))
          Equal.trans(+List<PS.Tri>,
            PS.drp(Nat.add(1n, j),
              PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k),
                8n), 32n), 0, k, klb, kex, kg, base, 0, 0, 0,
                (EV.EV.unview(m), v))), base, 1n+cp)),
            Nil{}, PS.drp(Nat.add(1n, j), PS.tris(m, base, 1n+cp)), eA3,
            Equal.sym(+List<PS.Tri>, PS.drp(Nat.add(1n, j),
              PS.tris(m, base, 1n+cp)), Nil{}, eB3))

# ---------------------------------------------------------------------------
# The turn's suffix, on the array the code hands the insertion
# ---------------------------------------------------------------------------
#
# A turn's insertion runs on the pair the loop's phase-4 read hands it, so the
# suffix facts of the insertion have to be read off that array rather than off
# the array a view rebuilds. The two list lemmas below move the suffix of the
# invariant one position on, and the view's array comes back from `PS.unview_view`
# on a duplicate of the run's array.

# The tuple after position `j` is the second tuple of the suffix at `j`.
def PS.nth1_drp(j: Nat, xs: +List<PS.Tri>) ->
  {PS.nth(Nat.add(1n, j), xs) == PS.nth(1n, PS.drp(j, xs)) : PS.Tri}:
  match j xs:
    case 0n _:
      {==}
    case 1n+jp Nil{}:
      {==}
    case 1n+jp Con{h, t}:
      PS.nth1_drp(jp, t)

# The suffix one position later is one tuple shorter.
def PS.drp_succ(j: Nat, xs: +List<PS.Tri>) ->
  {PS.drp(Nat.add(1n, j), xs) == PS.drp(1n, PS.drp(j, xs)) : +List<PS.Tri>}:
  match j xs:
    case 0n _:
      {==}
    case 1n+jp Nil{}:
      {==}
    case 1n+jp Con{h, t}:
      PS.drp_succ(jp, t)

# The tuples from `1+j` on are the ones the view had, for the array the code
# hands the insertion: the run's array is related to the array the view names
# through a duplicate of it, so the frame of `PS.ins_suf` moves to the code's
# own result.
def PS.ins_suf_at(-a: Array<U32>, +v: U32, +base: U32, +klb: U32, +kex: U32,
    +kg: U32, +k: U32, +j: Nat, +xs: +List<PS.Tri>, +m: EV.EV.Tr,
    +evm: {EV.EV.view(a) == m : EV.EV.Tr}, +d: Nat, +hd: EV.EV.TDepth(d, m),
    +count: Nat, +p: Nat,
    +hc: {Nat.is_le(Nat.add(1n, j), count) == True{} : Bool},
    +hcntp: {Nat.is_lt(count, FT.FT.pow2(p)) == True{} : Bool},
    +hbuf: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hk: {k == U32.from_nat(j) : U32},
    +hlen: {PS.len(xs) == j : Nat},
    +hs: {PS.Sorted(xs) == True{} : Bool},
    +hg: {PS.gt_all(T{klb, kex, kg}, PS.drp(j, xs)) == True{} : Bool},
    +hcontent: {PS.tris(m, base, 1n+j)
                == PS.app(PS.tak(j, xs), T{klb, kex, kg} <> PS.drp(j, xs))
                : +List<PS.Tri>},
    +hzxs: {PS.zfall(d, xs) == True{} : Bool},
    +hzkey: {PS.zf3d(d, T{klb, kex, kg}) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, j) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hp: {Nat.is_le(Nat.add(p, 2n), 31n) == True{} : Bool},
    +dec: Bool, +edec: PS.Dec(P0{}, dec, klb, kex, kg, 0, 0, 0, v),
    +sh: PS.Shift(P0{}, klb, kex, kg, 0, 0, 0),
    -r: Array<U32>,
    +er: {r == P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex,
            kg, base, 0, 0, 0, (a, v)) : Array<U32>},
    dp: &a1: Array<U32> -> &a2: Array<U32> ->
        {a1 == a : Array<U32>} & {a2 == a1 : Array<U32>}) ->
  {PS.drp(Nat.add(1n, j), PS.tris(EV.EV.view(r), base, count))
   == PS.drp(Nat.add(1n, j), PS.tris(m, base, count)) : +List<PS.Tri>}:
  (a1, q) = dp
  (a2, pe) = q
  (+e1, +e2) = pe
  +ev2 : {EV.EV.view(a2) == m : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(a2), EV.EV.view(a), m,
      Equal.cong(Array<U32>, EV.EV.Tr, EV.EV.view, a2, a,
        Equal.trans(Array<U32>, a2, a1, a, e2, e1)), evm)
  +eu : {a2 == EV.EV.unview(m) : Array<U32>} =
    Equal.trans(Array<U32>, a2, EV.EV.unview(EV.EV.view(a2)), EV.EV.unview(m),
      Equal.sym(Array<U32>, EV.EV.unview(EV.EV.view(a2)), a2, PS.unview_view(a2)),
      Equal.cong(EV.EV.Tr, Array<U32>, z => EV.EV.unview(z), EV.EV.view(a2), m,
        ev2))
  +ea : {a == EV.EV.unview(m) : Array<U32>} =
    Equal.trans(Array<U32>, a, a2, EV.EV.unview(m),
      Equal.sym(Array<U32>, a2, a,
        Equal.trans(Array<U32>, a2, a1, a, e2, e1)), eu)
  +epair : {(a, v) == (EV.EV.unview(m), v) : Array<U32> & U32} =
    Equal.cong(Array<U32>, Array<U32> & U32, z => (z, v), a, EV.EV.unview(m), ea)
  +erun : {P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
             base, 0, 0, 0, (a, v))
           == P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex,
             kg, base, 0, 0, 0, (EV.EV.unview(m), v)) : Array<U32>} =
    Equal.cong(Array<U32> & U32, Array<U32>,
      z => P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
        base, 0, 0, 0, z), (a, v), (EV.EV.unview(m), v), epair)
  +evr : {EV.EV.view(r)
          == EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k,
               klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))) : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(r),
      EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb,
        kex, kg, base, 0, 0, 0, (a, v))),
      EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb,
        kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))),
      Equal.cong(Array<U32>, EV.EV.Tr, EV.EV.view, r,
        P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
          base, 0, 0, 0, (a, v)), er),
      Equal.cong(Array<U32>, EV.EV.Tr, EV.EV.view,
        P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
          base, 0, 0, 0, (a, v)),
        P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
          base, 0, 0, 0, (EV.EV.unview(m), v)), erun))
  +got : {PS.drp(Nat.add(1n, j),
            PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
                0, k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base,
              count))
          == PS.drp(Nat.add(1n, j), PS.tris(m, base, count)) : +List<PS.Tri>} =
    PS.ins_suf(d, j, xs, klb, kex, kg, base, v, m, hd, count, p, count, hc,
      NatProof.Nat.is_le_refl(count), hcntp, hbuf, k, hk, hlen, hs, hg, hcontent,
      hzxs, hzkey, hpos, hlt, hd30, hzb, hp, dec, edec, sh,
      Nat.cmp(Nat.add(1n, j), NatProof.NatPrf.pred(count)), {==})
  Equal.trans(+List<PS.Tri>,
    PS.drp(Nat.add(1n, j), PS.tris(EV.EV.view(r), base, count)),
    PS.drp(Nat.add(1n, j),
      PS.tris(EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0,
          k, klb, kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), base, count)),
    PS.drp(Nat.add(1n, j), PS.tris(m, base, count)),
    Equal.cong(EV.EV.Tr, +List<PS.Tri>,
      z => PS.drp(Nat.add(1n, j), PS.tris(z, base, count)), EV.EV.view(r),
      EV.EV.view(P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb,
        kex, kg, base, 0, 0, 0, (EV.EV.unview(m), v))), evr),
    got)

# The depth fact follows an equality of views.
def PS.td_transport(+d: Nat, -t1: EV.EV.Tr, -t2: EV.EV.Tr,
    +e: {t1 == t2 : EV.EV.Tr}, +h: EV.EV.TDepth(d, t1)) ->
  EV.EV.TDepth(d, t2):
  %e : EV.EV.TDepth(d, _)
  h

# The slot one position past the turn's insertion still holds the original
# tuple: the turn's suffix equality covers it, and both views read it at the
# same place in `PS.tris`.
def PS.tri_at_succ_cong(+m: EV.EV.Tr, +m0: EV.EV.Tr, +base: U32, +jn: Nat,
    +count: Nat, +h1jl: {Nat.is_lt(Nat.add(1n, jn), count) == True{} : Bool},
    +suf: {PS.drp(jn, PS.tris(m, base, count))
          == PS.drp(jn, PS.tris(m0, base, count)) : +List<PS.Tri>}) ->
  {PS.tri_at(m, base, U32.from_nat(Nat.add(1n, jn)))
   == PS.tri_at(m0, base, U32.from_nat(Nat.add(1n, jn))) : PS.Tri}:
  Equal.trans(PS.Tri,
    PS.tri_at(m, base, U32.from_nat(Nat.add(1n, jn))),
    PS.nth(Nat.add(1n, jn), PS.tris(m, base, count)),
    PS.tri_at(m0, base, U32.from_nat(Nat.add(1n, jn))),
    Equal.sym(PS.Tri,
      PS.nth(Nat.add(1n, jn), PS.tris(m, base, count)),
      PS.tri_at(m, base, U32.from_nat(Nat.add(1n, jn))),
      PS.nth_tris(m, base, count, Nat.add(1n, jn), h1jl)),
    Equal.trans(PS.Tri,
      PS.nth(Nat.add(1n, jn), PS.tris(m, base, count)),
      PS.nth(1n, PS.drp(jn, PS.tris(m, base, count))),
      PS.tri_at(m0, base, U32.from_nat(Nat.add(1n, jn))),
      PS.nth1_drp(jn, PS.tris(m, base, count)),
      Equal.trans(PS.Tri,
        PS.nth(1n, PS.drp(jn, PS.tris(m, base, count))),
        PS.nth(1n, PS.drp(jn, PS.tris(m0, base, count))),
        PS.tri_at(m0, base, U32.from_nat(Nat.add(1n, jn))),
        Equal.cong(+List<PS.Tri>, PS.Tri, z => PS.nth(1n, z),
          PS.drp(jn, PS.tris(m, base, count)),
          PS.drp(jn, PS.tris(m0, base, count)), suf),
        Equal.trans(PS.Tri,
          PS.nth(1n, PS.drp(jn, PS.tris(m0, base, count))),
          PS.nth(Nat.add(1n, jn), PS.tris(m0, base, count)),
          PS.tri_at(m0, base, U32.from_nat(Nat.add(1n, jn))),
          Equal.sym(PS.Tri,
            PS.nth(Nat.add(1n, jn), PS.tris(m0, base, count)),
            PS.nth(1n, PS.drp(jn, PS.tris(m0, base, count))),
            PS.nth1_drp(jn, PS.tris(m0, base, count))),
          PS.nth_tris(m0, base, count, Nat.add(1n, jn), h1jl)))))

# Phase 9 of the loop returns the array of the pair it is handed.
def PS.s9_fst(+f: Nat, +k2: U32, +cnt: U32, +base: U32, -a: Array<U32>,
    +v: U32) ->
  {a == P.sort_go(f, 9, k2, cnt, base, 0, 0, 0, (a, v)) : Array<U32>}:
  match f:
    case 0n:
      {==}
    case 1n+g:
      {==}

# Phase 4 of the loop once the insertion's decision says the run is
# done: the result, the suffix past it and the halt phase that follows.
def PS.s4_ins9(+f: Nat, +k: U32, +cnt: U32, +jn: Nat, +count: Nat, +rr: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32,
    -a1: Array<U32>, +w: U32, +m: EV.EV.Tr, +klb: U32, +kex: U32, +kg: U32,
    +d: Nat, +hd: EV.EV.TDepth(d, m), -a0: Array<U32>, +v: U32,
    +hk: {k == U32.from_nat(jn) : U32},
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hjn: {Nat.is_le(jn, count) == True{} : Bool},
    +hgf: {U32.is_ge(k, cnt) == False{} : Bool},
    +hk31: {U32.is_lt(k, 2147483648) == True{} : Bool},
    +hc31: {U32.is_lt(cnt, 2147483648) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +hd2: {Nat.is_le(Nat.add(d, 2n), 31n) == True{} : Bool},
    +hbuf: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hzo: {PS.outside(x, base, count) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hz0: {PS.zfall(d, PS.tris(m0, base, count)) == True{} : Bool},
    +hjpos: {Nat.is_lt(0n, jn) == True{} : Bool},
    +hrr: {Nat.is_lt(0n, rr) == True{} : Bool},
    +suf: {PS.drp(jn, PS.tris(m, base, count))
           == PS.drp(jn, PS.tris(m0, base, count)) : +List<PS.Tri>},
    +ed2: {True{} == U32.is_ge(U32.inc(k), cnt) : Bool},
    +hb: {Nat.is_le(PS.sneed2(S4{}, rr), 1n+f) == True{} : Bool},
    +ev1: {EV.EV.view(a1) == m : EV.EV.Tr},
    +epq: {(a1, w) == Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))
           : Array<U32> & U32},
    +efr: {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32},
    +hc: {Nat.is_le(Nat.add(1n, jn), count) == True{} : Bool},
    +hjlt: {Nat.is_lt(jn, count) == True{} : Bool},
    +hlen: {PS.len(PS.tris(m, base, jn)) == jn : Nat},
    +hs: {PS.Sorted(PS.tris(m, base, jn)) == True{} : Bool},
    +hg: {PS.gt_all(T{klb, kex, kg}, PS.drp(jn, PS.tris(m, base, jn)))
         == True{} : Bool},
    +hcontent: {PS.tris(m, base, Nat.add(1n, jn))
                == PS.app(PS.tak(jn, PS.tris(m, base, jn)),
                     T{klb, kex, kg} <> PS.drp(jn, PS.tris(m, base, jn)))
                : +List<PS.Tri>},
    +hzxs: {PS.zfall(d, PS.tris(m, base, jn)) == True{} : Bool},
    +hzkey: {PS.zf3d(d, T{klb, kex, kg}) == True{} : Bool},
    +hcnt_ins: {Nat.is_lt(Nat.add(1n, jn), FT.FT.pow2(d)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(Nat.add(1n, jn), 3n), FT.FT.pow2(d)) == True{}
           : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, jn), 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +h3n: {Nat.is_lt(Nat.mul(Nat.add(1n, jn), 3n), FT.FT.pow2(d)) == True{}
           : Bool},
    +hbn: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
            Nat.mul(Nat.add(1n, jn), 3n)), 2n), FT.FT.pow2(d)) == True{} : Bool},
    +hknp: {Nat.is_lt(jn, FT.FT.pow2(d)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(jn, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(jn, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hout: {PS.outside(x, base, Nat.add(1n, jn)) == True{} : Bool},
    +eklb: {klb == PS.lb(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +ekex: {kex == PS.xp(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +ekg: {kg == PS.gi(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +etl: {PS.tris(m, base, jn)
           == PS.isort(PS.tak(jn, PS.tris(m0, base, count))) : +List<PS.Tri>},
    +eta: {PS.tri_at(m, base, U32.from_nat(jn))
           == PS.nth(jn, PS.tris(m0, base, count)) : PS.Tri},
    -r: Array<U32>,
    +er1: {r == P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb,
            kex, kg, base, 0, 0, 0, (a1, w)) : Array<U32>},
    +el: {PS.tris(EV.EV.view(r), base, 1n+jn)
          == PS.ins(T{klb, kex, kg}, PS.tris(m, base, jn)) : +List<PS.Tri>},
    +ef: {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m0, x) : U32},
    +ht: EV.EV.TDepth(d, EV.EV.view(r)),
    dp: &c1: Array<U32> -> &c2: Array<U32> ->
        {c1 == r : Array<U32>} & {c2 == c1 : Array<U32>},
    dp3: &c1: Array<U32> -> &c2: Array<U32> ->
        {c1 == a1 : Array<U32>} & {c2 == c1 : Array<U32>},
    c0: (@b: Array<U32> -> @nw: U32 -> @mm: EV.EV.Tr ->
         EV.EV.TDepth(d, mm) ->
         PS.SrtInv(S0{}, Nat.add(1n, jn), count, mm, m0, base, x, b, nw, 0, 0, 0) ->
         {PS.drp(Nat.add(1n, jn), PS.tris(mm, base, count))
          == PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)) : +List<PS.Tri>} ->
         {U32.inc(k) == U32.from_nat(Nat.add(1n, jn)) : U32} ->
         {Nat.is_le(Nat.add(1n, jn), count) == True{} : Bool} ->
         {U32.is_lt(U32.inc(k), 2147483648) == True{} : Bool} ->
         {Nat.is_le(PS.sneed2(S0{}, PS.kpred(rr)), f) == True{} : Bool} ->
         {U32.is_ge(U32.inc(k), cnt) == False{} : Bool} ->
         PS.SrtSigma(f, S0{}, U32.inc(k), cnt, count, m0, base, x, 0, 0, 0,
           (b, nw)))) ->
  PS.SrtSigma(1n+f, S4{}, k, cnt, count, m0, base, x, klb, kex, kg, (a0, v)):
  (r1, qd) = dp
  (r2, pd) = qd
  (+edp1, +edp2) = pd
  +vr : EV.EV.Tr = EV.EV.view(r1)
  +evr : {vr == EV.EV.view(r) : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, vr, EV.EV.view(r1), EV.EV.view(r),
      {==}, Equal.cong(Array<U32>, EV.EV.Tr, EV.EV.view, r1, r, edp1))
  +er2 : {r2 == P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb,
            kex, kg, base, 0, 0, 0, (a1, w)) : Array<U32>} =
    Equal.trans(Array<U32>, r2, r1,
      P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
        base, 0, 0, 0, (a1, w)), edp2,
      Equal.trans(Array<U32>, r1, r,
        P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
          base, 0, 0, 0, (a1, w)), edp1, er1))
  +elv : {PS.tris(vr, base, 1n+jn)
          == PS.ins(T{klb, kex, kg}, PS.tris(m, base, jn)) : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>, PS.tris(vr, base, 1n+jn),
      PS.tris(EV.EV.view(r), base, 1n+jn),
      PS.ins(T{klb, kex, kg}, PS.tris(m, base, jn)),
      Equal.cong(EV.EV.Tr, +List<PS.Tri>, z => PS.tris(z, base, 1n+jn),
        vr, EV.EV.view(r), evr), el)
  +efv0 : {EV.EV.vget(vr, x) == EV.EV.vget(m0, x) : U32} =
    Equal.trans(U32, EV.EV.vget(vr, x), EV.EV.vget(EV.EV.view(r), x),
      EV.EV.vget(m0, x),
      Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x), vr, EV.EV.view(r), evr),
      ef)
  +j2 : U32 = U32.inc(k)
  +idx2 : U32 = U32.add(base, U32.mul(j2, 3))
  +sufr0 : {PS.drp(Nat.add(1n, jn), PS.tris(EV.EV.view(r), base, count))
            == PS.drp(Nat.add(1n, jn), PS.tris(m, base, count))
            : +List<PS.Tri>} =
    PS.ins_suf_at(a1, w, base, klb, kex, kg, k, jn, PS.tris(m, base, jn), m, ev1,
      d, hd, count, d, hc, hcd, hbuf, hk, hlen, hs, hg, hcontent, hzxs, hzkey,
      hjpos, hlt, hd30, hzb, hd2, True{}, Unit{}, Unit{}, r, er1, dp3)
  +sufr : {PS.drp(Nat.add(1n, jn), PS.tris(vr, base, count))
           == PS.drp(Nat.add(1n, jn), PS.tris(m, base, count)) : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>,
      PS.drp(Nat.add(1n, jn), PS.tris(vr, base, count)),
      PS.drp(Nat.add(1n, jn), PS.tris(EV.EV.view(r), base, count)),
      PS.drp(Nat.add(1n, jn), PS.tris(m, base, count)),
      Equal.cong(EV.EV.Tr, +List<PS.Tri>,
        z => PS.drp(Nat.add(1n, jn), PS.tris(z, base, count)),
        vr, EV.EV.view(r), evr), sufr0)
  +suf2 : {PS.drp(Nat.add(1n, jn), PS.tris(vr, base, count))
           == PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)) : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>,
      PS.drp(Nat.add(1n, jn), PS.tris(vr, base, count)),
      PS.drp(Nat.add(1n, jn), PS.tris(m, base, count)),
      PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)), sufr,
      Equal.trans(+List<PS.Tri>,
        PS.drp(Nat.add(1n, jn), PS.tris(m, base, count)),
        PS.drp(1n, PS.drp(jn, PS.tris(m, base, count))),
        PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)),
        PS.drp_succ(jn, PS.tris(m, base, count)),
        Equal.trans(+List<PS.Tri>,
          PS.drp(1n, PS.drp(jn, PS.tris(m, base, count))),
          PS.drp(1n, PS.drp(jn, PS.tris(m0, base, count))),
          PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)),
          Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => PS.drp(1n, z),
            PS.drp(jn, PS.tris(m, base, count)),
            PS.drp(jn, PS.tris(m0, base, count)), suf),
          Equal.sym(+List<PS.Tri>,
            PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)),
            PS.drp(1n, PS.drp(jn, PS.tris(m0, base, count))),
            PS.drp_succ(jn, PS.tris(m0, base, count))))))
  +hk2 : {U32.inc(k) == U32.from_nat(Nat.add(1n, jn)) : U32} =
    Equal.trans(U32, U32.inc(k), U32.add(k, 1),
      U32.from_nat(Nat.add(1n, jn)),
      Equal.sym(U32, U32.add(k, 1), U32.inc(k), PS.add_one(k)),
      Equal.trans(U32, U32.add(k, 1), U32.add(U32.from_nat(jn), 1),
        U32.from_nat(Nat.add(1n, jn)),
        Equal.cong(U32, U32, z => U32.add(z, 1), k, U32.from_nat(jn), hk),
        Equal.trans(U32, U32.add(U32.from_nat(jn), 1),
          U32.add(1, U32.from_nat(jn)), U32.from_nat(Nat.add(1n, jn)),
          PS.add_comm_u32(U32.from_nat(jn), 1),
          FT.FT.u32_add_from_nat(1n, jn))))
  +hb2 : {Nat.is_le(PS.sneed2(S0{}, PS.kpred(rr)), f) == True{} : Bool} =
    NatProof.Nat.le_fuel(PS.sneed2(S0{}, PS.kpred(rr)), PS.sneed2(S4{}, rr), f,
      PS.need2_turn(rr, hrr), hb)
  +hlt1 : {U32.is_lt(k, cnt) == True{} : Bool} =
    TW.TW.u32_not_ge_lt(k, cnt, hgf)
  +hk31n : {U32.is_lt(U32.inc(k), 2147483648) == True{} : Bool} =
    TW.TW.inc_lt31(k, cnt, hc31, TW.TW.zf_of_lt(k, hk31), hlt1)
  +hjlen : {Nat.is_lt(jn, PS.len(PS.tris(m0, base, count))) == True{} : Bool} =
    PS.lt_eq_r(jn, count, PS.len(PS.tris(m0, base, count)),
      Equal.sym(Nat, PS.len(PS.tris(m0, base, count)), count,
        PS.tris_len(m0, base, count)), hjlt)
  +hstep : {PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count)))
            == PS.ins(PS.nth(jn, PS.tris(m0, base, count)),
                 PS.isort(PS.tak(jn, PS.tris(m0, base, count))))
            : +List<PS.Tri>} =
    PS.isort_step(PS.tris(m0, base, count), jn, hjlen)
  +etak : {T{klb, kex, kg} == PS.nth(jn, PS.tris(m0, base, count)) : PS.Tri} =
    Equal.trans(PS.Tri, T{klb, kex, kg},
      T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
        PS.xp(PS.nth(jn, PS.tris(m0, base, count))),
        PS.gi(PS.nth(jn, PS.tris(m0, base, count)))},
      PS.nth(jn, PS.tris(m0, base, count)),
      Equal.trans(PS.Tri, T{klb, kex, kg},
        T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))), kex, kg},
        T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
          PS.xp(PS.nth(jn, PS.tris(m0, base, count))),
          PS.gi(PS.nth(jn, PS.tris(m0, base, count)))},
        Equal.cong(U32, PS.Tri, z => T{z, kex, kg}, klb,
          PS.lb(PS.nth(jn, PS.tris(m0, base, count))), eklb),
        Equal.trans(PS.Tri,
          T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))), kex, kg},
          T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
            PS.xp(PS.nth(jn, PS.tris(m0, base, count))), kg},
          T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
            PS.xp(PS.nth(jn, PS.tris(m0, base, count))),
            PS.gi(PS.nth(jn, PS.tris(m0, base, count)))},
          Equal.cong(U32, PS.Tri,
            z => T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))), z, kg}, kex,
            PS.xp(PS.nth(jn, PS.tris(m0, base, count))), ekex),
          Equal.trans(PS.Tri,
            T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
              PS.xp(PS.nth(jn, PS.tris(m0, base, count))), kg},
            T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
              PS.xp(PS.nth(jn, PS.tris(m0, base, count))), kg},
            T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
              PS.xp(PS.nth(jn, PS.tris(m0, base, count))),
              PS.gi(PS.nth(jn, PS.tris(m0, base, count)))},
            {==},
            Equal.cong(U32, PS.Tri,
              z => T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
                PS.xp(PS.nth(jn, PS.tris(m0, base, count))), z}, kg,
              PS.gi(PS.nth(jn, PS.tris(m0, base, count))), ekg)))),
      PS.tri_eta(PS.nth(jn, PS.tris(m0, base, count))))
  +etl2 : {PS.tris(vr, base, Nat.add(1n, jn))
           == PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count)))
           : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>, PS.tris(vr, base, Nat.add(1n, jn)),
      PS.ins(T{klb, kex, kg}, PS.tris(m, base, jn)),
      PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count))), elv,
      Equal.trans(+List<PS.Tri>, PS.ins(T{klb, kex, kg}, PS.tris(m, base, jn)),
        PS.ins(PS.nth(jn, PS.tris(m0, base, count)), PS.tris(m, base, jn)),
        PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count))),
        Equal.cong(PS.Tri, +List<PS.Tri>,
          z => PS.ins(z, PS.tris(m, base, jn)), T{klb, kex, kg},
          PS.nth(jn, PS.tris(m0, base, count)), etak),
        Equal.trans(+List<PS.Tri>,
          PS.ins(PS.nth(jn, PS.tris(m0, base, count)), PS.tris(m, base, jn)),
          PS.ins(PS.nth(jn, PS.tris(m0, base, count)),
            PS.isort(PS.tak(jn, PS.tris(m0, base, count)))),
          PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count))),
          Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
            z => PS.ins(PS.nth(jn, PS.tris(m0, base, count)), z),
            PS.tris(m, base, jn),
            PS.isort(PS.tak(jn, PS.tris(m0, base, count))), etl),
          Equal.sym(+List<PS.Tri>,
            PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count))),
            PS.ins(PS.nth(jn, PS.tris(m0, base, count)),
              PS.isort(PS.tak(jn, PS.tris(m0, base, count)))), hstep))))
  +ef2 : {EV.EV.vget(vr, x) == EV.EV.vget(m0, x) : U32} = efv0
  +earr : {Array.get(U32, r2, idx2)
           == Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
                0, k, klb, kex, kg, base, 0, 0, 0, Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))),
               idx2) : Array<U32> & U32} =
    Equal.trans(Array<U32> & U32, Array.get(U32, r2, idx2),
      Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k,
        klb, kex, kg, base, 0, 0, 0, (a1, w)), idx2),
      Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k,
        klb, kex, kg, base, 0, 0, 0, Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))), idx2),
      Equal.cong(Array<U32>, Array<U32> & U32, z => Array.get(U32, z, idx2),
        r2, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
          base, 0, 0, 0, (a1, w)), er2),
      Equal.cong(Array<U32> & U32, Array<U32> & U32,
        z => Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
          0, k, klb, kex, kg, base, 0, 0, 0, z), idx2),
        (a1, w), Array.get(U32, a0, U32.add(base, U32.mul(k, 3))), epq))
  +e01 : {A.ge01(U32.inc(k), cnt) == 1 : U32} =
    Equal.trans(U32, A.ge01(U32.inc(k), cnt),
      FA.FA.b01(U32.is_ge(U32.inc(k), cnt)), 1,
      FA.FA.ge01_eq(U32.inc(k), cnt, hk31n, hc31),
      Equal.cong(Bool, U32, FA.FA.b01, U32.is_ge(U32.inc(k), cnt), True{},
        Equal.sym(Bool, True{}, U32.is_ge(U32.inc(k), cnt), ed2)))
  +esel : {A.sel(A.ge01(U32.inc(k), cnt), 9, 0) == 9 : U32} =
    Equal.trans(U32, A.sel(A.ge01(U32.inc(k), cnt), 9, 0), A.sel(1, 9, 0), 9,
      Equal.cong(U32, U32, z => A.sel(z, 9, 0), A.ge01(U32.inc(k), cnt), 1,
        e01),
      FA.FA.sel_true(9, 0))
  +hnge : {Nat.is_ge(U32.to_nat(U32.inc(k)), U32.to_nat(cnt)) == True{}
           : Bool} =
    Equal.trans(Bool, Nat.is_ge(U32.to_nat(U32.inc(k)), U32.to_nat(cnt)),
      U32.is_ge(U32.inc(k), cnt), True{},
      Equal.sym(Bool, U32.is_ge(U32.inc(k), cnt),
        Nat.is_ge(U32.to_nat(U32.inc(k)), U32.to_nat(cnt)),
        FU.FU.u32_is_ge_nat(U32.inc(k), cnt)),
      Equal.sym(Bool, True{}, U32.is_ge(U32.inc(k), cnt), ed2))
  +etj : {U32.to_nat(U32.inc(k)) == Nat.add(1n, jn) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.inc(k)),
      U32.to_nat(U32.from_nat(Nat.add(1n, jn))), Nat.add(1n, jn),
      Equal.cong(U32, Nat, U32.to_nat, U32.inc(k),
        U32.from_nat(Nat.add(1n, jn)), hk2),
      FT.FT.u32_to_nat_from_nat(d, Nat.add(1n, jn), hlt, hcnt_ins))
  +ecn : {U32.to_nat(cnt) == count : Nat} =
    Equal.trans(Nat, U32.to_nat(cnt), U32.to_nat(U32.from_nat(count)), count,
      Equal.cong(U32, Nat, U32.to_nat, cnt, U32.from_nat(count), hcnt),
      FT.FT.u32_to_nat_from_nat(d, count, hlt, hcd))
  +hle2 : {Nat.is_le(count, Nat.add(1n, jn)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(count, Nat.add(1n, jn)),
      Nat.is_le(U32.to_nat(cnt), U32.to_nat(U32.inc(k))), True{},
      Equal.trans(Bool, Nat.is_le(count, Nat.add(1n, jn)),
        Nat.is_le(U32.to_nat(cnt), Nat.add(1n, jn)),
        Nat.is_le(U32.to_nat(cnt), U32.to_nat(U32.inc(k))),
        Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.add(1n, jn)), count,
          U32.to_nat(cnt), Equal.sym(Nat, U32.to_nat(cnt), count, ecn)),
        Equal.cong(Nat, Bool, z => Nat.is_le(U32.to_nat(cnt), z),
          Nat.add(1n, jn), U32.to_nat(U32.inc(k)),
          Equal.sym(Nat, U32.to_nat(U32.inc(k)), Nat.add(1n, jn), etj))),
      CB.CB.is_le_of_ge(U32.to_nat(U32.inc(k)), U32.to_nat(cnt), hnge))
  +hjeq : {Nat.add(1n, jn) == count : Nat} =
    PS.nat_le_antisym(Nat.add(1n, jn), count, hc, hle2)
  +e9 : {PS.tris(vr, base, count)
         == PS.isort(PS.tris(m0, base, count)) : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>, PS.tris(vr, base, count),
      PS.tris(vr, base, Nat.add(1n, jn)),
      PS.isort(PS.tris(m0, base, count)),
      Equal.cong(Nat, +List<PS.Tri>,
        z => PS.tris(vr, base, z), count, Nat.add(1n, jn),
        Equal.sym(Nat, Nat.add(1n, jn), count, hjeq)),
      Equal.trans(+List<PS.Tri>,
        PS.tris(vr, base, Nat.add(1n, jn)),
        PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count))),
        PS.isort(PS.tris(m0, base, count)), etl2,
        Equal.trans(+List<PS.Tri>,
          PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count))),
          PS.isort(PS.tak(count, PS.tris(m0, base, count))),
          PS.isort(PS.tris(m0, base, count)),
          Equal.cong(Nat, +List<PS.Tri>,
            z => PS.isort(PS.tak(z, PS.tris(m0, base, count))),
            Nat.add(1n, jn), count, hjeq),
          Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => PS.isort(z),
            PS.tak(count, PS.tris(m0, base, count)),
            PS.tris(m0, base, count),
            PS.tak_tris(m0, base, count)))))
  PS.srec(count, m0, base, x,
    P.sort_go(f, 9, j2, cnt, base, 0, 0, 0, Array.get(U32, r2, idx2)),
    P.sort_go(1n+f, 4, k, cnt, base, klb, kex, kg, (a0, v)),
    Equal.trans(Array<U32>,
      P.sort_go(f, 9, j2, cnt, base, 0, 0, 0, Array.get(U32, r2, idx2)),
      P.sort_go(f, A.sel(A.ge01(j2, cnt), 9, 0), j2, cnt, base, 0, 0, 0,
        Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
          0, k, klb, kex, kg, base, 0, 0, 0,
          Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))), idx2)),
      P.sort_go(1n+f, 4, k, cnt, base, klb, kex, kg, (a0, v)),
      PS.sort_next(f, j2, cnt, base, 0, 0, 0,
        9, A.sel(A.ge01(j2, cnt), 9, 0),
        Equal.sym(U32, A.sel(A.ge01(j2, cnt), 9, 0), 9, esel),
        Array.get(U32, r2, idx2),
        Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
          0, k, klb, kex, kg, base, 0, 0, 0,
          Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))), idx2),
        Equal.sym(Array<U32> & U32, Array.get(U32, r2, idx2),
          Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
            0, k, klb, kex, kg, base, 0, 0, 0,
            Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))), idx2), earr)),
      {==}),
    TW.TW.read_use(
      q => PS.SrtSigma(f, S9{}, j2, cnt, count, m0, base, x, 0, 0, 0, q),
      r2, idx2, vr,
      Equal.trans(EV.EV.Tr, EV.EV.view(r2), EV.EV.view(r1), vr,
        Equal.cong(Array<U32>, EV.EV.Tr, EV.EV.view, r2, r1, edp2), {==}),
      a4 => w4 => e4 => ev4 => ew4 =>
        +ev4b : {EV.EV.view(a4) == vr : EV.EV.Tr} = ev4
        +e9v : {PS.tris(EV.EV.view(a4), base, count)
                == PS.isort(PS.tris(m0, base, count)) : +List<PS.Tri>} =
          Equal.trans(+List<PS.Tri>, PS.tris(EV.EV.view(a4), base, count),
            PS.tris(vr, base, count),
            PS.isort(PS.tris(m0, base, count)),
            Equal.cong(EV.EV.Tr, +List<PS.Tri>,
              z => PS.tris(z, base, count), EV.EV.view(a4),
              vr, ev4b), e9)
        +efv : {EV.EV.vget(EV.EV.view(a4), x) == EV.EV.vget(m0, x) : U32} =
          Equal.trans(U32, EV.EV.vget(EV.EV.view(a4), x),
            EV.EV.vget(vr, x), EV.EV.vget(m0, x),
            Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x), EV.EV.view(a4),
              vr, ev4b), ef2)
        +er9 : {a4 == P.sort_go(f, 9, j2, cnt, base, 0, 0, 0, (a4, w4))
                : Array<U32>} =
          PS.s9_fst(f, j2, cnt, base, a4, w4)
        (a4, (er9, (e9v, efv)))))

# The same decision still open: the loop moves to the turn after this
# slot, with the refreshed suffix and the row it read.
def PS.s4_ins0(+f: Nat, +k: U32, +cnt: U32, +jn: Nat, +count: Nat, +rr: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32,
    -a1: Array<U32>, +w: U32, +m: EV.EV.Tr, +klb: U32, +kex: U32, +kg: U32,
    +d: Nat, +hd: EV.EV.TDepth(d, m), -a0: Array<U32>, +v: U32,
    +hk: {k == U32.from_nat(jn) : U32},
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hjn: {Nat.is_le(jn, count) == True{} : Bool},
    +hgf: {U32.is_ge(k, cnt) == False{} : Bool},
    +hk31: {U32.is_lt(k, 2147483648) == True{} : Bool},
    +hc31: {U32.is_lt(cnt, 2147483648) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +hd2: {Nat.is_le(Nat.add(d, 2n), 31n) == True{} : Bool},
    +hbuf: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hzo: {PS.outside(x, base, count) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hz0: {PS.zfall(d, PS.tris(m0, base, count)) == True{} : Bool},
    +hjpos: {Nat.is_lt(0n, jn) == True{} : Bool},
    +hrr: {Nat.is_lt(0n, rr) == True{} : Bool},
    +suf: {PS.drp(jn, PS.tris(m, base, count))
           == PS.drp(jn, PS.tris(m0, base, count)) : +List<PS.Tri>},
    +ed2: {False{} == U32.is_ge(U32.inc(k), cnt) : Bool},
    +hb: {Nat.is_le(PS.sneed2(S4{}, rr), 1n+f) == True{} : Bool},
    +ev1: {EV.EV.view(a1) == m : EV.EV.Tr},
    +epq: {(a1, w) == Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))
           : Array<U32> & U32},
    +efr: {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32},
    +hc: {Nat.is_le(Nat.add(1n, jn), count) == True{} : Bool},
    +hjlt: {Nat.is_lt(jn, count) == True{} : Bool},
    +hlen: {PS.len(PS.tris(m, base, jn)) == jn : Nat},
    +hs: {PS.Sorted(PS.tris(m, base, jn)) == True{} : Bool},
    +hg: {PS.gt_all(T{klb, kex, kg}, PS.drp(jn, PS.tris(m, base, jn)))
         == True{} : Bool},
    +hcontent: {PS.tris(m, base, Nat.add(1n, jn))
                == PS.app(PS.tak(jn, PS.tris(m, base, jn)),
                     T{klb, kex, kg} <> PS.drp(jn, PS.tris(m, base, jn)))
                : +List<PS.Tri>},
    +hzxs: {PS.zfall(d, PS.tris(m, base, jn)) == True{} : Bool},
    +hzkey: {PS.zf3d(d, T{klb, kex, kg}) == True{} : Bool},
    +hcnt_ins: {Nat.is_lt(Nat.add(1n, jn), FT.FT.pow2(d)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(Nat.add(1n, jn), 3n), FT.FT.pow2(d)) == True{}
           : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, jn), 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +h3n: {Nat.is_lt(Nat.mul(Nat.add(1n, jn), 3n), FT.FT.pow2(d)) == True{}
           : Bool},
    +hbn: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
            Nat.mul(Nat.add(1n, jn), 3n)), 2n), FT.FT.pow2(d)) == True{} : Bool},
    +hknp: {Nat.is_lt(jn, FT.FT.pow2(d)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(jn, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(jn, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hout: {PS.outside(x, base, Nat.add(1n, jn)) == True{} : Bool},
    +eklb: {klb == PS.lb(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +ekex: {kex == PS.xp(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +ekg: {kg == PS.gi(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +etl: {PS.tris(m, base, jn)
           == PS.isort(PS.tak(jn, PS.tris(m0, base, count))) : +List<PS.Tri>},
    +eta: {PS.tri_at(m, base, U32.from_nat(jn))
           == PS.nth(jn, PS.tris(m0, base, count)) : PS.Tri},
    -r: Array<U32>,
    +er1: {r == P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb,
            kex, kg, base, 0, 0, 0, (a1, w)) : Array<U32>},
    +el: {PS.tris(EV.EV.view(r), base, 1n+jn)
          == PS.ins(T{klb, kex, kg}, PS.tris(m, base, jn)) : +List<PS.Tri>},
    +ef: {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m0, x) : U32},
    +et0: {PS.tri_at(EV.EV.view(r), base, U32.from_nat(1n+jn))
           == PS.tri_at(m, base, U32.from_nat(1n+jn)) : PS.Tri},
    +ht: EV.EV.TDepth(d, EV.EV.view(r)),
    dp: &c1: Array<U32> -> &c2: Array<U32> ->
        {c1 == r : Array<U32>} & {c2 == c1 : Array<U32>},
    dp3: &c1: Array<U32> -> &c2: Array<U32> ->
        {c1 == a1 : Array<U32>} & {c2 == c1 : Array<U32>},
    c0: (@b: Array<U32> -> @nw: U32 -> @mm: EV.EV.Tr ->
         EV.EV.TDepth(d, mm) ->
         PS.SrtInv(S0{}, Nat.add(1n, jn), count, mm, m0, base, x, b, nw, 0, 0, 0) ->
         {PS.drp(Nat.add(1n, jn), PS.tris(mm, base, count))
          == PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)) : +List<PS.Tri>} ->
         {U32.inc(k) == U32.from_nat(Nat.add(1n, jn)) : U32} ->
         {Nat.is_le(Nat.add(1n, jn), count) == True{} : Bool} ->
         {U32.is_lt(U32.inc(k), 2147483648) == True{} : Bool} ->
         {Nat.is_le(PS.sneed2(S0{}, PS.kpred(rr)), f) == True{} : Bool} ->
         {U32.is_ge(U32.inc(k), cnt) == False{} : Bool} ->
         PS.SrtSigma(f, S0{}, U32.inc(k), cnt, count, m0, base, x, 0, 0, 0,
           (b, nw)))) ->
  PS.SrtSigma(1n+f, S4{}, k, cnt, count, m0, base, x, klb, kex, kg, (a0, v)):
  (r1, qd) = dp
  (r2, pd) = qd
  (+edp1, +edp2) = pd
  +vr : EV.EV.Tr = EV.EV.view(r1)
  +evr : {vr == EV.EV.view(r) : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, vr, EV.EV.view(r1), EV.EV.view(r),
      {==}, Equal.cong(Array<U32>, EV.EV.Tr, EV.EV.view, r1, r, edp1))
  +er2 : {r2 == P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb,
            kex, kg, base, 0, 0, 0, (a1, w)) : Array<U32>} =
    Equal.trans(Array<U32>, r2, r1,
      P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
        base, 0, 0, 0, (a1, w)), edp2,
      Equal.trans(Array<U32>, r1, r,
        P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
          base, 0, 0, 0, (a1, w)), edp1, er1))
  +elv : {PS.tris(vr, base, 1n+jn)
          == PS.ins(T{klb, kex, kg}, PS.tris(m, base, jn)) : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>, PS.tris(vr, base, 1n+jn),
      PS.tris(EV.EV.view(r), base, 1n+jn),
      PS.ins(T{klb, kex, kg}, PS.tris(m, base, jn)),
      Equal.cong(EV.EV.Tr, +List<PS.Tri>, z => PS.tris(z, base, 1n+jn),
        vr, EV.EV.view(r), evr), el)
  +efv0 : {EV.EV.vget(vr, x) == EV.EV.vget(m0, x) : U32} =
    Equal.trans(U32, EV.EV.vget(vr, x), EV.EV.vget(EV.EV.view(r), x),
      EV.EV.vget(m0, x),
      Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x), vr, EV.EV.view(r), evr),
      ef)
  +j2 : U32 = U32.inc(k)
  +idx2 : U32 = U32.add(base, U32.mul(j2, 3))
  +sufr0 : {PS.drp(Nat.add(1n, jn), PS.tris(EV.EV.view(r), base, count))
            == PS.drp(Nat.add(1n, jn), PS.tris(m, base, count))
            : +List<PS.Tri>} =
    PS.ins_suf_at(a1, w, base, klb, kex, kg, k, jn, PS.tris(m, base, jn), m, ev1,
      d, hd, count, d, hc, hcd, hbuf, hk, hlen, hs, hg, hcontent, hzxs, hzkey,
      hjpos, hlt, hd30, hzb, hd2, True{}, Unit{}, Unit{}, r, er1, dp3)
  +sufr : {PS.drp(Nat.add(1n, jn), PS.tris(vr, base, count))
           == PS.drp(Nat.add(1n, jn), PS.tris(m, base, count)) : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>,
      PS.drp(Nat.add(1n, jn), PS.tris(vr, base, count)),
      PS.drp(Nat.add(1n, jn), PS.tris(EV.EV.view(r), base, count)),
      PS.drp(Nat.add(1n, jn), PS.tris(m, base, count)),
      Equal.cong(EV.EV.Tr, +List<PS.Tri>,
        z => PS.drp(Nat.add(1n, jn), PS.tris(z, base, count)),
        vr, EV.EV.view(r), evr), sufr0)
  +suf2 : {PS.drp(Nat.add(1n, jn), PS.tris(vr, base, count))
           == PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)) : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>,
      PS.drp(Nat.add(1n, jn), PS.tris(vr, base, count)),
      PS.drp(Nat.add(1n, jn), PS.tris(m, base, count)),
      PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)), sufr,
      Equal.trans(+List<PS.Tri>,
        PS.drp(Nat.add(1n, jn), PS.tris(m, base, count)),
        PS.drp(1n, PS.drp(jn, PS.tris(m, base, count))),
        PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)),
        PS.drp_succ(jn, PS.tris(m, base, count)),
        Equal.trans(+List<PS.Tri>,
          PS.drp(1n, PS.drp(jn, PS.tris(m, base, count))),
          PS.drp(1n, PS.drp(jn, PS.tris(m0, base, count))),
          PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)),
          Equal.cong(+List<PS.Tri>, +List<PS.Tri>, z => PS.drp(1n, z),
            PS.drp(jn, PS.tris(m, base, count)),
            PS.drp(jn, PS.tris(m0, base, count)), suf),
          Equal.sym(+List<PS.Tri>,
            PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)),
            PS.drp(1n, PS.drp(jn, PS.tris(m0, base, count))),
            PS.drp_succ(jn, PS.tris(m0, base, count))))))
  +hk2 : {U32.inc(k) == U32.from_nat(Nat.add(1n, jn)) : U32} =
    Equal.trans(U32, U32.inc(k), U32.add(k, 1),
      U32.from_nat(Nat.add(1n, jn)),
      Equal.sym(U32, U32.add(k, 1), U32.inc(k), PS.add_one(k)),
      Equal.trans(U32, U32.add(k, 1), U32.add(U32.from_nat(jn), 1),
        U32.from_nat(Nat.add(1n, jn)),
        Equal.cong(U32, U32, z => U32.add(z, 1), k, U32.from_nat(jn), hk),
        Equal.trans(U32, U32.add(U32.from_nat(jn), 1),
          U32.add(1, U32.from_nat(jn)), U32.from_nat(Nat.add(1n, jn)),
          PS.add_comm_u32(U32.from_nat(jn), 1),
          FT.FT.u32_add_from_nat(1n, jn))))
  +hb2 : {Nat.is_le(PS.sneed2(S0{}, PS.kpred(rr)), f) == True{} : Bool} =
    NatProof.Nat.le_fuel(PS.sneed2(S0{}, PS.kpred(rr)), PS.sneed2(S4{}, rr), f,
      PS.need2_turn(rr, hrr), hb)
  +hlt1 : {U32.is_lt(k, cnt) == True{} : Bool} =
    TW.TW.u32_not_ge_lt(k, cnt, hgf)
  +hk31n : {U32.is_lt(U32.inc(k), 2147483648) == True{} : Bool} =
    TW.TW.inc_lt31(k, cnt, hc31, TW.TW.zf_of_lt(k, hk31), hlt1)
  +hjlen : {Nat.is_lt(jn, PS.len(PS.tris(m0, base, count))) == True{} : Bool} =
    PS.lt_eq_r(jn, count, PS.len(PS.tris(m0, base, count)),
      Equal.sym(Nat, PS.len(PS.tris(m0, base, count)), count,
        PS.tris_len(m0, base, count)), hjlt)
  +hstep : {PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count)))
            == PS.ins(PS.nth(jn, PS.tris(m0, base, count)),
                 PS.isort(PS.tak(jn, PS.tris(m0, base, count))))
            : +List<PS.Tri>} =
    PS.isort_step(PS.tris(m0, base, count), jn, hjlen)
  +etak : {T{klb, kex, kg} == PS.nth(jn, PS.tris(m0, base, count)) : PS.Tri} =
    Equal.trans(PS.Tri, T{klb, kex, kg},
      T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
        PS.xp(PS.nth(jn, PS.tris(m0, base, count))),
        PS.gi(PS.nth(jn, PS.tris(m0, base, count)))},
      PS.nth(jn, PS.tris(m0, base, count)),
      Equal.trans(PS.Tri, T{klb, kex, kg},
        T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))), kex, kg},
        T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
          PS.xp(PS.nth(jn, PS.tris(m0, base, count))),
          PS.gi(PS.nth(jn, PS.tris(m0, base, count)))},
        Equal.cong(U32, PS.Tri, z => T{z, kex, kg}, klb,
          PS.lb(PS.nth(jn, PS.tris(m0, base, count))), eklb),
        Equal.trans(PS.Tri,
          T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))), kex, kg},
          T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
            PS.xp(PS.nth(jn, PS.tris(m0, base, count))), kg},
          T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
            PS.xp(PS.nth(jn, PS.tris(m0, base, count))),
            PS.gi(PS.nth(jn, PS.tris(m0, base, count)))},
          Equal.cong(U32, PS.Tri,
            z => T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))), z, kg}, kex,
            PS.xp(PS.nth(jn, PS.tris(m0, base, count))), ekex),
          Equal.trans(PS.Tri,
            T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
              PS.xp(PS.nth(jn, PS.tris(m0, base, count))), kg},
            T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
              PS.xp(PS.nth(jn, PS.tris(m0, base, count))), kg},
            T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
              PS.xp(PS.nth(jn, PS.tris(m0, base, count))),
              PS.gi(PS.nth(jn, PS.tris(m0, base, count)))},
            {==},
            Equal.cong(U32, PS.Tri,
              z => T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
                PS.xp(PS.nth(jn, PS.tris(m0, base, count))), z}, kg,
              PS.gi(PS.nth(jn, PS.tris(m0, base, count))), ekg)))),
      PS.tri_eta(PS.nth(jn, PS.tris(m0, base, count))))
  +etl2 : {PS.tris(vr, base, Nat.add(1n, jn))
           == PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count)))
           : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>, PS.tris(vr, base, Nat.add(1n, jn)),
      PS.ins(T{klb, kex, kg}, PS.tris(m, base, jn)),
      PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count))), elv,
      Equal.trans(+List<PS.Tri>, PS.ins(T{klb, kex, kg}, PS.tris(m, base, jn)),
        PS.ins(PS.nth(jn, PS.tris(m0, base, count)), PS.tris(m, base, jn)),
        PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count))),
        Equal.cong(PS.Tri, +List<PS.Tri>,
          z => PS.ins(z, PS.tris(m, base, jn)), T{klb, kex, kg},
          PS.nth(jn, PS.tris(m0, base, count)), etak),
        Equal.trans(+List<PS.Tri>,
          PS.ins(PS.nth(jn, PS.tris(m0, base, count)), PS.tris(m, base, jn)),
          PS.ins(PS.nth(jn, PS.tris(m0, base, count)),
            PS.isort(PS.tak(jn, PS.tris(m0, base, count)))),
          PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count))),
          Equal.cong(+List<PS.Tri>, +List<PS.Tri>,
            z => PS.ins(PS.nth(jn, PS.tris(m0, base, count)), z),
            PS.tris(m, base, jn),
            PS.isort(PS.tak(jn, PS.tris(m0, base, count))), etl),
          Equal.sym(+List<PS.Tri>,
            PS.isort(PS.tak(Nat.add(1n, jn), PS.tris(m0, base, count))),
            PS.ins(PS.nth(jn, PS.tris(m0, base, count)),
              PS.isort(PS.tak(jn, PS.tris(m0, base, count)))), hstep))))
  +ef2 : {EV.EV.vget(vr, x) == EV.EV.vget(m0, x) : U32} = efv0
  +earr : {Array.get(U32, r2, idx2)
           == Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
                0, k, klb, kex, kg, base, 0, 0, 0, Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))),
               idx2) : Array<U32> & U32} =
    Equal.trans(Array<U32> & U32, Array.get(U32, r2, idx2),
      Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k,
        klb, kex, kg, base, 0, 0, 0, (a1, w)), idx2),
      Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k,
        klb, kex, kg, base, 0, 0, 0, Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))), idx2),
      Equal.cong(Array<U32>, Array<U32> & U32, z => Array.get(U32, z, idx2),
        r2, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb, kex, kg,
          base, 0, 0, 0, (a1, w)), er2),
      Equal.cong(Array<U32> & U32, Array<U32> & U32,
        z => Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
          0, k, klb, kex, kg, base, 0, 0, 0, z), idx2),
        (a1, w), Array.get(U32, a0, U32.add(base, U32.mul(k, 3))), epq))
  +hgf2 : {U32.is_ge(U32.inc(k), cnt) == False{} : Bool} =
    Equal.sym(Bool, False{}, U32.is_ge(U32.inc(k), cnt), ed2)
  +hilt : {U32.is_lt(U32.inc(k), cnt) == True{} : Bool} =
    TW.TW.u32_not_ge_lt(U32.inc(k), cnt, hgf2)
  +hiltn : {Nat.is_lt(U32.to_nat(U32.inc(k)), U32.to_nat(cnt)) == True{}
            : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.inc(k)), U32.to_nat(cnt)),
      U32.is_lt(U32.inc(k), cnt), True{},
      Equal.sym(Bool, U32.is_lt(U32.inc(k), cnt),
        Nat.is_lt(U32.to_nat(U32.inc(k)), U32.to_nat(cnt)),
        FU.FU.u32_is_lt_nat(U32.inc(k), cnt)), hilt)
  +etj0 : {U32.to_nat(U32.inc(k)) == Nat.add(1n, jn) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.inc(k)),
      U32.to_nat(U32.from_nat(Nat.add(1n, jn))), Nat.add(1n, jn),
      Equal.cong(U32, Nat, U32.to_nat, U32.inc(k),
        U32.from_nat(Nat.add(1n, jn)), hk2),
      FT.FT.u32_to_nat_from_nat(d, Nat.add(1n, jn), hlt, hcnt_ins))
  +ecn0 : {U32.to_nat(cnt) == count : Nat} =
    Equal.trans(Nat, U32.to_nat(cnt), U32.to_nat(U32.from_nat(count)), count,
      Equal.cong(U32, Nat, U32.to_nat, cnt, U32.from_nat(count), hcnt),
      FT.FT.u32_to_nat_from_nat(d, count, hlt, hcd))
  +h1jl : {Nat.is_lt(Nat.add(1n, jn), count) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(Nat.add(1n, jn), count),
      Nat.is_lt(U32.to_nat(U32.inc(k)), U32.to_nat(cnt)), True{},
      Equal.trans(Bool, Nat.is_lt(Nat.add(1n, jn), count),
        Nat.is_lt(Nat.add(1n, jn), U32.to_nat(cnt)),
        Nat.is_lt(U32.to_nat(U32.inc(k)), U32.to_nat(cnt)),
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(1n, jn), z), count,
          U32.to_nat(cnt), Equal.sym(Nat, U32.to_nat(cnt), count, ecn0)),
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(cnt)),
          Nat.add(1n, jn), U32.to_nat(U32.inc(k)),
          Equal.sym(Nat, U32.to_nat(U32.inc(k)), Nat.add(1n, jn), etj0))),
      hiltn)
  +etri : {PS.tri_at(m, base, U32.from_nat(Nat.add(1n, jn)))
           == PS.tri_at(m0, base, U32.from_nat(Nat.add(1n, jn))) : PS.Tri} =
    PS.tri_at_succ_cong(m, m0, base, jn, count, h1jl, suf)
  +etv : {PS.tri_at(vr, base, U32.from_nat(1n+jn))
          == PS.tri_at(m0, base, U32.from_nat(1n+jn)) : PS.Tri} =
    Equal.trans(PS.Tri, PS.tri_at(vr, base, U32.from_nat(1n+jn)),
      PS.tri_at(EV.EV.view(r), base, U32.from_nat(1n+jn)),
      PS.tri_at(m0, base, U32.from_nat(1n+jn)),
      Equal.cong(EV.EV.Tr, PS.Tri, z => PS.tri_at(z, base, U32.from_nat(1n+jn)),
        vr, EV.EV.view(r), evr),
      Equal.trans(PS.Tri,
        PS.tri_at(EV.EV.view(r), base, U32.from_nat(1n+jn)),
        PS.tri_at(m, base, U32.from_nat(1n+jn)),
        PS.tri_at(m0, base, U32.from_nat(1n+jn)), et0, etri))
  +eta2 : {PS.tri_at(vr, base, U32.from_nat(Nat.add(1n, jn)))
           == PS.nth(Nat.add(1n, jn), PS.tris(m0, base, count)) : PS.Tri} =
    Equal.trans(PS.Tri,
      PS.tri_at(vr, base, U32.from_nat(Nat.add(1n, jn))),
      PS.tri_at(m0, base, U32.from_nat(Nat.add(1n, jn))),
      PS.nth(Nat.add(1n, jn), PS.tris(m0, base, count)), etv,
      Equal.sym(PS.Tri,
        PS.nth(Nat.add(1n, jn), PS.tris(m0, base, count)),
        PS.tri_at(m0, base, U32.from_nat(Nat.add(1n, jn))),
        PS.nth_tris(m0, base, count, Nat.add(1n, jn), h1jl)))
      +e00 : {A.ge01(U32.inc(k), cnt) == 0 : U32} =
        Equal.trans(U32, A.ge01(U32.inc(k), cnt),
          FA.FA.b01(U32.is_ge(U32.inc(k), cnt)), 0,
          FA.FA.ge01_eq(U32.inc(k), cnt, hk31n, hc31),
          Equal.cong(Bool, U32, FA.FA.b01, U32.is_ge(U32.inc(k), cnt), False{},
            Equal.sym(Bool, False{}, U32.is_ge(U32.inc(k), cnt), ed2)))
      +esel : {A.sel(A.ge01(U32.inc(k), cnt), 9, 0) == 0 : U32} =
        Equal.trans(U32, A.sel(A.ge01(U32.inc(k), cnt), 9, 0), A.sel(0, 9, 0), 0,
          Equal.cong(U32, U32, z => A.sel(z, 9, 0), A.ge01(U32.inc(k), cnt), 0,
            e00),
          FA.FA.sel_false(9, 0))
      PS.srec(count, m0, base, x,
        P.sort_go(f, 0, j2, cnt, base, 0, 0, 0, Array.get(U32, r2, idx2)),
        P.sort_go(1n+f, 4, k, cnt, base, klb, kex, kg, (a0, v)),
        Equal.trans(Array<U32>,
          P.sort_go(f, 0, j2, cnt, base, 0, 0, 0, Array.get(U32, r2, idx2)),
          P.sort_go(f, A.sel(A.ge01(j2, cnt), 9, 0), j2, cnt, base, 0, 0, 0,
            Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
              0, k, klb, kex, kg, base, 0, 0, 0,
              Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))), idx2)),
          P.sort_go(1n+f, 4, k, cnt, base, klb, kex, kg, (a0, v)),
          PS.sort_next(f, j2, cnt, base, 0, 0, 0,
            0, A.sel(A.ge01(j2, cnt), 9, 0),
            Equal.sym(U32, A.sel(A.ge01(j2, cnt), 9, 0), 0, esel),
            Array.get(U32, r2, idx2),
            Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
              0, k, klb, kex, kg, base, 0, 0, 0,
              Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))), idx2),
            Equal.sym(Array<U32> & U32, Array.get(U32, r2, idx2),
              Array.get(U32, P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n),
                0, k, klb, kex, kg, base, 0, 0, 0,
                Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))), idx2), earr)),
          {==}),
        TW.TW.read_use(
          q => PS.SrtSigma(f, S0{}, j2, cnt, count, m0, base, x, 0, 0, 0, q),
          r2, idx2, vr,
          Equal.trans(EV.EV.Tr, EV.EV.view(r2), EV.EV.view(r1), vr,
            Equal.cong(Array<U32>, EV.EV.Tr, EV.EV.view, r2, r1, edp2), {==}),
          a4 => w4 => e4 => ev4 => ew4 =>
            +ev4b : {EV.EV.view(a4) == vr : EV.EV.Tr} = ev4
            +inv0 : PS.SrtInv(S0{}, Nat.add(1n, jn), count, vr, m0,
                base, x, a4, w4, 0, 0, 0) =
              Arr.DPair{ev4b, Arr.DPair{etl2, Arr.DPair{eta2, ef2}}}
            c0(a4, w4, vr,
              PS.td_transport(d, EV.EV.view(r), vr,
                Equal.sym(EV.EV.Tr, vr, EV.EV.view(r), evr), ht),
              inv0, suf2, hk2, hc, hk31n, hb2, hgf2)))


# Phase 4 decides before any shared fact is unpacked, so the decision is
# the first thing the def matches on.
def PS.s4_ins(+f: Nat, +k: U32, +cnt: U32, +jn: Nat, +count: Nat, +rr: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32,
    -a1: Array<U32>, +w: U32, +m: EV.EV.Tr, +klb: U32, +kex: U32, +kg: U32,
    +d: Nat, +hd: EV.EV.TDepth(d, m), -a0: Array<U32>, +v: U32,
    +hk: {k == U32.from_nat(jn) : U32},
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hjn: {Nat.is_le(jn, count) == True{} : Bool},
    +hgf: {U32.is_ge(k, cnt) == False{} : Bool},
    +hk31: {U32.is_lt(k, 2147483648) == True{} : Bool},
    +hc31: {U32.is_lt(cnt, 2147483648) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +hd2: {Nat.is_le(Nat.add(d, 2n), 31n) == True{} : Bool},
    +hbuf: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hzo: {PS.outside(x, base, count) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hz0: {PS.zfall(d, PS.tris(m0, base, count)) == True{} : Bool},
    +hjpos: {Nat.is_lt(0n, jn) == True{} : Bool},
    +hrr: {Nat.is_lt(0n, rr) == True{} : Bool},
    +suf: {PS.drp(jn, PS.tris(m, base, count))
           == PS.drp(jn, PS.tris(m0, base, count)) : +List<PS.Tri>},
    +d2: Bool, +ed2: {d2 == U32.is_ge(U32.inc(k), cnt) : Bool},
    +hb: {Nat.is_le(PS.sneed2(S4{}, rr), 1n+f) == True{} : Bool},
    +ev1: {EV.EV.view(a1) == m : EV.EV.Tr},
    +epq: {(a1, w) == Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))
           : Array<U32> & U32},
    +efr: {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32},
    +hc: {Nat.is_le(Nat.add(1n, jn), count) == True{} : Bool},
    +hjlt: {Nat.is_lt(jn, count) == True{} : Bool},
    +hlen: {PS.len(PS.tris(m, base, jn)) == jn : Nat},
    +hs: {PS.Sorted(PS.tris(m, base, jn)) == True{} : Bool},
    +hg: {PS.gt_all(T{klb, kex, kg}, PS.drp(jn, PS.tris(m, base, jn)))
         == True{} : Bool},
    +hcontent: {PS.tris(m, base, Nat.add(1n, jn))
                == PS.app(PS.tak(jn, PS.tris(m, base, jn)),
                     T{klb, kex, kg} <> PS.drp(jn, PS.tris(m, base, jn)))
                : +List<PS.Tri>},
    +hzxs: {PS.zfall(d, PS.tris(m, base, jn)) == True{} : Bool},
    +hzkey: {PS.zf3d(d, T{klb, kex, kg}) == True{} : Bool},
    +hcnt_ins: {Nat.is_lt(Nat.add(1n, jn), FT.FT.pow2(d)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(Nat.add(1n, jn), 3n), FT.FT.pow2(d)) == True{}
           : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, jn), 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +h3n: {Nat.is_lt(Nat.mul(Nat.add(1n, jn), 3n), FT.FT.pow2(d)) == True{}
           : Bool},
    +hbn: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
            Nat.mul(Nat.add(1n, jn), 3n)), 2n), FT.FT.pow2(d)) == True{} : Bool},
    +hknp: {Nat.is_lt(jn, FT.FT.pow2(d)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(jn, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(jn, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hout: {PS.outside(x, base, Nat.add(1n, jn)) == True{} : Bool},
    +eklb: {klb == PS.lb(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +ekex: {kex == PS.xp(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +ekg: {kg == PS.gi(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +etl: {PS.tris(m, base, jn)
           == PS.isort(PS.tak(jn, PS.tris(m0, base, count))) : +List<PS.Tri>},
    +eta: {PS.tri_at(m, base, U32.from_nat(jn))
           == PS.nth(jn, PS.tris(m0, base, count)) : PS.Tri},
    -r: Array<U32>,
    +er1: {r == P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb,
            kex, kg, base, 0, 0, 0, (a1, w)) : Array<U32>},
    +el: {PS.tris(EV.EV.view(r), base, 1n+jn)
          == PS.ins(T{klb, kex, kg}, PS.tris(m, base, jn)) : +List<PS.Tri>},
    +ef: {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m0, x) : U32},
    +et0: {PS.tri_at(EV.EV.view(r), base, U32.from_nat(1n+jn))
           == PS.tri_at(m, base, U32.from_nat(1n+jn)) : PS.Tri},
    +ht: EV.EV.TDepth(d, EV.EV.view(r)),
    dp: &c1: Array<U32> -> &c2: Array<U32> ->
        {c1 == r : Array<U32>} & {c2 == c1 : Array<U32>},
    dp3: &c1: Array<U32> -> &c2: Array<U32> ->
        {c1 == a1 : Array<U32>} & {c2 == c1 : Array<U32>},
    c0: (@b: Array<U32> -> @nw: U32 -> @mm: EV.EV.Tr ->
         EV.EV.TDepth(d, mm) ->
         PS.SrtInv(S0{}, Nat.add(1n, jn), count, mm, m0, base, x, b, nw, 0, 0, 0) ->
         {PS.drp(Nat.add(1n, jn), PS.tris(mm, base, count))
          == PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)) : +List<PS.Tri>} ->
         {U32.inc(k) == U32.from_nat(Nat.add(1n, jn)) : U32} ->
         {Nat.is_le(Nat.add(1n, jn), count) == True{} : Bool} ->
         {U32.is_lt(U32.inc(k), 2147483648) == True{} : Bool} ->
         {Nat.is_le(PS.sneed2(S0{}, PS.kpred(rr)), f) == True{} : Bool} ->
         {U32.is_ge(U32.inc(k), cnt) == False{} : Bool} ->
         PS.SrtSigma(f, S0{}, U32.inc(k), cnt, count, m0, base, x, 0, 0, 0,
           (b, nw)))) ->
  PS.SrtSigma(1n+f, S4{}, k, cnt, count, m0, base, x, klb, kex, kg, (a0, v)):
  match d2:
    case True{}:
      PS.s4_ins9(f, k, cnt, jn, count, rr, m0, base, x, a1, w, m, klb, kex, kg, d,
        hd, a0, v, hk, hcnt, hjn, hgf, hk31, hc31, hlt, hd30, hcd,
        hd2, hbuf, hzb, hzo, hzx, hz0, hjpos, hrr, suf, ed2, hb, ev1,
        epq, efr, hc, hjlt, hlen, hs, hg, hcontent, hzxs, hzkey,
        hcnt_ins, h3d, hbd, h3n, hbn, hknp, hk3, hkb, hout, eklb, ekex, ekg,
        etl, eta, r, er1, el, ef, ht, dp, dp3, c0)
    case False{}:
      PS.s4_ins0(f, k, cnt, jn, count, rr, m0, base, x, a1, w, m, klb, kex, kg, d,
        hd, a0, v, hk, hcnt, hjn, hgf, hk31, hc31, hlt, hd30, hcd,
        hd2, hbuf, hzb, hzo, hzx, hz0, hjpos, hrr, suf, ed2, hb, ev1,
        epq, efr, hc, hjlt, hlen, hs, hg, hcontent, hzxs, hzkey,
        hcnt_ins, h3d, hbd, h3n, hbn, hknp, hk3, hkb, hout, eklb, ekex, ekg,
        etl, eta, r, er1, el, ef, et0, ht, dp, dp3, c0)


# The tuple a run's insertion left at that slot, stated as the next turn's
# invariant wants it.
def PS.eta_next(+m: EV.EV.Tr, +m0: EV.EV.Tr, +base: U32, +jn: Nat,
    +count: Nat, +h1jl: {Nat.is_lt(Nat.add(1n, jn), count) == True{} : Bool},
    +et: {PS.tri_at(m, base, U32.from_nat(Nat.add(1n, jn)))
         == PS.tri_at(m0, base, U32.from_nat(Nat.add(1n, jn))) : PS.Tri}) ->
  {PS.tri_at(m, base, U32.from_nat(Nat.add(1n, jn)))
   == PS.nth(Nat.add(1n, jn), PS.tris(m0, base, count)) : PS.Tri}:
  Equal.trans(PS.Tri,
    PS.tri_at(m, base, U32.from_nat(Nat.add(1n, jn))),
    PS.tri_at(m0, base, U32.from_nat(Nat.add(1n, jn))),
    PS.nth(Nat.add(1n, jn), PS.tris(m0, base, count)), et,
    Equal.sym(PS.Tri,
      PS.nth(Nat.add(1n, jn), PS.tris(m0, base, count)),
      PS.tri_at(m0, base, U32.from_nat(Nat.add(1n, jn))),
      PS.nth_tris(m0, base, count, Nat.add(1n, jn), h1jl)))

# The insertion's result unpacked: the run's array, its tuple list at the next
# slot, the frame at the turn's outside cell, the slot past the insertion and
# the depth follow the list the insertion was handed.
def PS.s4_unpack(+f: Nat, +k: U32, +cnt: U32, +jn: Nat, +count: Nat, +rr: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32,
    -a1: Array<U32>, +w: U32, +m: EV.EV.Tr, +klb: U32, +kex: U32, +kg: U32,
    +d: Nat, +hd: EV.EV.TDepth(d, m), -a0: Array<U32>, +v: U32,
    +hk: {k == U32.from_nat(jn) : U32},
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hjn: {Nat.is_le(jn, count) == True{} : Bool},
    +hgf: {U32.is_ge(k, cnt) == False{} : Bool},
    +hk31: {U32.is_lt(k, 2147483648) == True{} : Bool},
    +hc31: {U32.is_lt(cnt, 2147483648) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +hd2: {Nat.is_le(Nat.add(d, 2n), 31n) == True{} : Bool},
    +hbuf: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hzo: {PS.outside(x, base, count) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hz0: {PS.zfall(d, PS.tris(m0, base, count)) == True{} : Bool},
    +hjpos: {Nat.is_lt(0n, jn) == True{} : Bool},
    +hrr: {Nat.is_lt(0n, rr) == True{} : Bool},
    +suf: {PS.drp(jn, PS.tris(m, base, count))
           == PS.drp(jn, PS.tris(m0, base, count)) : +List<PS.Tri>},
    +d2: Bool, +ed2: {d2 == U32.is_ge(U32.inc(k), cnt) : Bool},
    +hb: {Nat.is_le(PS.sneed2(S4{}, rr), 1n+f) == True{} : Bool},
    +ev1: {EV.EV.view(a1) == m : EV.EV.Tr},
    +epq: {(a1, w) == Array.get(U32, a0, U32.add(base, U32.mul(k, 3)))
           : Array<U32> & U32},
    +efr: {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32},
    +hc: {Nat.is_le(Nat.add(1n, jn), count) == True{} : Bool},
    +hjlt: {Nat.is_lt(jn, count) == True{} : Bool},
    +hlen: {PS.len(PS.tris(m, base, jn)) == jn : Nat},
    +hs: {PS.Sorted(PS.tris(m, base, jn)) == True{} : Bool},
    +hg: {PS.gt_all(T{klb, kex, kg}, PS.drp(jn, PS.tris(m, base, jn)))
         == True{} : Bool},
    +hcontent: {PS.tris(m, base, Nat.add(1n, jn))
                == PS.app(PS.tak(jn, PS.tris(m, base, jn)),
                     T{klb, kex, kg} <> PS.drp(jn, PS.tris(m, base, jn)))
                : +List<PS.Tri>},
    +hzxs: {PS.zfall(d, PS.tris(m, base, jn)) == True{} : Bool},
    +hzkey: {PS.zf3d(d, T{klb, kex, kg}) == True{} : Bool},
    +hcnt_ins: {Nat.is_lt(Nat.add(1n, jn), FT.FT.pow2(d)) == True{} : Bool},
    +h3d: {Nat.is_le(Nat.mul(Nat.add(1n, jn), 3n), FT.FT.pow2(d)) == True{}
           : Bool},
    +hbd: {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, jn), 3n)),
            FT.FT.pow2(d)) == True{} : Bool},
    +h3n: {Nat.is_lt(Nat.mul(Nat.add(1n, jn), 3n), FT.FT.pow2(d)) == True{}
           : Bool},
    +hbn: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
            Nat.mul(Nat.add(1n, jn), 3n)), 2n), FT.FT.pow2(d)) == True{} : Bool},
    +hknp: {Nat.is_lt(jn, FT.FT.pow2(d)) == True{} : Bool},
    +hk3: {Nat.is_lt(Nat.mul(jn, 3n), FT.FT.pow2(d)) == True{} : Bool},
    +hkb: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(jn, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hout: {PS.outside(x, base, Nat.add(1n, jn)) == True{} : Bool},
    +eklb: {klb == PS.lb(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +ekex: {kex == PS.xp(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +ekg: {kg == PS.gi(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +etl: {PS.tris(m, base, jn)
           == PS.isort(PS.tak(jn, PS.tris(m0, base, count))) : +List<PS.Tri>},
    +eta: {PS.tri_at(m, base, U32.from_nat(jn))
           == PS.nth(jn, PS.tris(m0, base, count)) : PS.Tri},
    -a2: Array<U32>, +ea2: {a2 == a1 : Array<U32>},
    dp3: &c1: Array<U32> -> &c2: Array<U32> ->
        {c1 == a2 : Array<U32>} & {c2 == c1 : Array<U32>},
    s: Sigma<&1, &1, Array<U32>, r =>
        {r == P.ins_go(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), 0, k, klb,
            kex, kg, base, 0, 0, 0, (a1, w)) : Array<U32>} &
        PS.InsRes(d, jn, PS.tris(m, base, jn), klb, kex, kg, base, x, m, r)>,
    c0: (@b: Array<U32> -> @nw: U32 -> @mm: EV.EV.Tr ->
         EV.EV.TDepth(d, mm) ->
         PS.SrtInv(S0{}, Nat.add(1n, jn), count, mm, m0, base, x, b, nw, 0, 0, 0) ->
         {PS.drp(Nat.add(1n, jn), PS.tris(mm, base, count))
          == PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)) : +List<PS.Tri>} ->
         {U32.inc(k) == U32.from_nat(Nat.add(1n, jn)) : U32} ->
         {Nat.is_le(Nat.add(1n, jn), count) == True{} : Bool} ->
         {U32.is_lt(U32.inc(k), 2147483648) == True{} : Bool} ->
         {Nat.is_le(PS.sneed2(S0{}, PS.kpred(rr)), f) == True{} : Bool} ->
         {U32.is_ge(U32.inc(k), cnt) == False{} : Bool} ->
         PS.SrtSigma(f, S0{}, U32.inc(k), cnt, count, m0, base, x, 0, 0, 0,
           (b, nw)))) ->
  PS.SrtSigma(1n+f, S4{}, k, cnt, count, m0, base, x, klb, kex, kg, (a0, v)):
  (c1, qc) = dp3
  (c2, qe) = qc
  (+ec1, +ec2) = qe
  (r, q1) = s
  (er1, ir) = q1
  (el, q2) = ir
  (ef0, q3) = q2
  (et0, ht) = q3
  +ef : {EV.EV.vget(EV.EV.view(r), x) == EV.EV.vget(m0, x) : U32} =
    Equal.trans(U32, EV.EV.vget(EV.EV.view(r), x), EV.EV.vget(m, x),
      EV.EV.vget(m0, x), ef0, efr)
  +ec1a : {c1 == a1 : Array<U32>} =
    Equal.trans(Array<U32>, c1, a2, a1, ec1, ea2)
  PS.s4_ins(f, k, cnt, jn, count, rr, m0, base, x, a1, w, m, klb, kex, kg, d, hd,
    a0, v, hk, hcnt, hjn, hgf, hk31, hc31, hlt, hd30, hcd, hd2, hbuf, hzb,
    hzo, hzx, hz0, hjpos, hrr, suf, d2, ed2, hb, ev1, epq, efr, hc, hjlt, hlen,
    hs, hg, hcontent, hzxs, hzkey, hcnt_ins, h3d, hbd, h3n, hbn, hknp, hk3, hkb,
    hout, eklb, ekex, ekg, etl, eta, r, er1, el, ef, et0, ht,
    Arr.Arr.dup(U32, r), (c1, (c2, (ec1a, ec2))), c0)


def PS.s4_dup(+f: Nat, +k: U32, +cnt: U32, +jn: Nat, +count: Nat, +rr: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32,
    -a: Array<U32>, +w: U32, +m: EV.EV.Tr, +klb: U32, +kex: U32, +kg: U32,
    +d: Nat, +hd: EV.EV.TDepth(d, m), -a0: Array<U32>, +v: U32,
    +hk: {k == U32.from_nat(jn) : U32},
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hjn: {Nat.is_le(jn, count) == True{} : Bool},
    +hgf: {U32.is_ge(k, cnt) == False{} : Bool},
    +hk31: {U32.is_lt(k, 2147483648) == True{} : Bool},
    +hc31: {U32.is_lt(cnt, 2147483648) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +hd2: {Nat.is_le(Nat.add(d, 2n), 31n) == True{} : Bool},
    +hbuf: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hzo: {PS.outside(x, base, count) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hz0: {PS.zfall(d, PS.tris(m0, base, count)) == True{} : Bool},
    +hjpos: {Nat.is_lt(0n, jn) == True{} : Bool},
    +hrr: {Nat.is_lt(0n, rr) == True{} : Bool},
    +suf: {PS.drp(jn, PS.tris(m, base, count))
           == PS.drp(jn, PS.tris(m0, base, count)) : +List<PS.Tri>},
    +d2: Bool, +ed2: {d2 == U32.is_ge(U32.inc(k), cnt) : Bool},
    +hb: {Nat.is_le(PS.sneed2(S4{}, rr), 1n+f) == True{} : Bool},
    +evm: {EV.EV.view(a) == m : EV.EV.Tr},
    +epq0: {(a, w) == Array.get(U32, a0, U32.add(base, U32.mul(k, 3))) : Array<U32> & U32},
    +etl: {PS.tris(m, base, jn)
           == PS.isort(PS.tak(jn, PS.tris(m0, base, count))) : +List<PS.Tri>},
    +eta: {PS.tri_at(m, base, U32.from_nat(jn))
           == PS.nth(jn, PS.tris(m0, base, count)) : PS.Tri},
    +eklb: {klb == PS.lb(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +ekex: {kex == PS.xp(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +ekg: {kg == PS.gi(PS.nth(jn, PS.tris(m0, base, count))) : U32},
    +efr: {EV.EV.vget(m, x) == EV.EV.vget(m0, x) : U32},
    dp: &a1: Array<U32> -> &a2: Array<U32> ->
        {a1 == a : Array<U32>} & {a2 == a1 : Array<U32>},
    c0: (@b: Array<U32> -> @nw: U32 -> @mm: EV.EV.Tr ->
         EV.EV.TDepth(d, mm) ->
         PS.SrtInv(S0{}, Nat.add(1n, jn), count, mm, m0, base, x, b, nw, 0, 0, 0) ->
         {PS.drp(Nat.add(1n, jn), PS.tris(mm, base, count))
          == PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)) : +List<PS.Tri>} ->
         {U32.inc(k) == U32.from_nat(Nat.add(1n, jn)) : U32} ->
         {Nat.is_le(Nat.add(1n, jn), count) == True{} : Bool} ->
         {U32.is_lt(U32.inc(k), 2147483648) == True{} : Bool} ->
         {Nat.is_le(PS.sneed2(S0{}, PS.kpred(rr)), f) == True{} : Bool} ->
         {U32.is_ge(U32.inc(k), cnt) == False{} : Bool} ->
         PS.SrtSigma(f, S0{}, U32.inc(k), cnt, count, m0, base, x, 0, 0, 0,
           (b, nw)))) ->
  PS.SrtSigma(1n+f, S4{}, k, cnt, count, m0, base, x, klb, kex, kg, (a0, v)):
  (a1, q) = dp
  (a2, pe) = q
  (+ea1, +ea2) = pe
  +ev1 : {EV.EV.view(a1) == m : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(a1), EV.EV.view(a), m,
      Equal.cong(Array<U32>, EV.EV.Tr, EV.EV.view, a1, a, ea1), evm)
  +ev2 : {EV.EV.view(a2) == m : EV.EV.Tr} =
    Equal.trans(EV.EV.Tr, EV.EV.view(a2), EV.EV.view(a), m,
      Equal.cong(Array<U32>, EV.EV.Tr, EV.EV.view, a2, a,
        Equal.trans(Array<U32>, a2, a1, a, ea2, ea1)), evm)
  +epq1 : {(a1, w) == Array.get(U32, a0, U32.add(base, U32.mul(k, 3))) : Array<U32> & U32} =
    Equal.trans(Array<U32> & U32, (a1, w), (a, w),
      Array.get(U32, a0, U32.add(base, U32.mul(k, 3))),
      Equal.cong(Array<U32>, Array<U32> & U32, z => (z, w), a1, a, ea1),
      epq0)
  +hlt1 : {U32.is_lt(k, cnt) == True{} : Bool} =
    TW.TW.u32_not_ge_lt(k, cnt, hgf)
  +hnlt : {Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)),
      U32.is_lt(k, cnt), True{},
      Equal.sym(Bool, U32.is_lt(k, cnt),
        Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)),
        FU.FU.u32_is_lt_nat(k, cnt)), hlt1)
  +hnp : {Nat.is_lt(jn, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(jn, count, FT.FT.pow2(d), hjn, hcd)
  +ekn : {U32.to_nat(k) == jn : Nat} =
    Equal.trans(Nat, U32.to_nat(k), U32.to_nat(U32.from_nat(jn)), jn,
      Equal.cong(U32, Nat, U32.to_nat, k, U32.from_nat(jn), hk),
      FT.FT.u32_to_nat_from_nat(d, jn, hlt, hnp))
  +ecn : {U32.to_nat(cnt) == count : Nat} =
    Equal.trans(Nat, U32.to_nat(cnt), U32.to_nat(U32.from_nat(count)), count,
      Equal.cong(U32, Nat, U32.to_nat, cnt, U32.from_nat(count), hcnt),
      FT.FT.u32_to_nat_from_nat(d, count, hlt, hcd))
  +hjlt : {Nat.is_lt(jn, count) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(jn, count),
      Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)), True{},
      Equal.trans(Bool, Nat.is_lt(jn, count), Nat.is_lt(jn, U32.to_nat(cnt)),
        Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)),
        Equal.cong(Nat, Bool, z => Nat.is_lt(jn, z), count, U32.to_nat(cnt),
          Equal.sym(Nat, U32.to_nat(cnt), count, ecn)),
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(cnt)), jn,
          U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), jn, ekn))),
      hnlt)
  +hle1 : {Nat.is_le(Nat.add(1n, jn), count) == True{} : Bool} =
    TW.TW.succ_le_of_lt(jn, count, hjlt)
  +hlecd : {Nat.is_le(count, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(count, FT.FT.pow2(d), hcd)
  +hknp : {Nat.is_lt(jn, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(jn, count, FT.FT.pow2(d), hjlt, hlecd)
  +hcnt_ins : {Nat.is_lt(Nat.add(1n, jn), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(1n, jn), count, FT.FT.pow2(d), hle1, hcd)
  +hml : {Nat.is_le(Nat.mul(Nat.add(1n, jn), 3n), Nat.mul(count, 3n)) == True{}
          : Bool} =
    PS.mul3_le(Nat.add(1n, jn), count, hle1)
  +h2b : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)),
                   Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n))
          == True{} : Bool} =
    CB.CB.is_le_add_self_r(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n)
  +hsum : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, jn), 3n)),
                    Nat.add(U32.to_nat(base), Nat.mul(count, 3n))) == True{}
          : Bool} =
    NatProof.Nat.is_le_add_l(Nat.mul(Nat.add(1n, jn), 3n), Nat.mul(count, 3n),
      U32.to_nat(base), hml)
  +hbd2 : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, jn), 3n)),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n)) == True{}
          : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(base),
        Nat.mul(Nat.add(1n, jn), 3n)), Nat.add(U32.to_nat(base),
        Nat.mul(count, 3n)), Nat.add(Nat.add(U32.to_nat(base),
          Nat.mul(count, 3n)), 2n), hsum, h2b)
  +hbufle : {Nat.is_le(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
             FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(Nat.add(Nat.add(U32.to_nat(base),
      Nat.mul(count, 3n)), 2n), FT.FT.pow2(d), hbuf)
  +hbd : {Nat.is_le(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, jn), 3n)),
      FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.add(U32.to_nat(base),
        Nat.mul(Nat.add(1n, jn), 3n)), Nat.add(Nat.add(U32.to_nat(base),
        Nat.mul(count, 3n)), 2n), FT.FT.pow2(d), hbd2, hbufle)
  +h3a : {Nat.is_le(Nat.mul(count, 3n),
      Nat.add(U32.to_nat(base), Nat.mul(count, 3n))) == True{} : Bool} =
    NatProof.Nat.is_le_add_self_l(U32.to_nat(base), Nat.mul(count, 3n))
  +h3b : {Nat.is_le(Nat.mul(Nat.add(1n, jn), 3n),
      Nat.add(U32.to_nat(base), Nat.mul(count, 3n))) == True{} : Bool} =
    NatProof.Nat.is_le_trans(Nat.mul(Nat.add(1n, jn), 3n), Nat.mul(count, 3n),
      Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), hml, h3a)
  +h3c : {Nat.is_le(Nat.mul(Nat.add(1n, jn), 3n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n)) == True{}
          : Bool} =
    NatProof.Nat.is_le_trans(Nat.mul(Nat.add(1n, jn), 3n),
      Nat.add(U32.to_nat(base), Nat.mul(count, 3n)),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n), h3b, h2b)
  +h3d : {Nat.is_le(Nat.mul(Nat.add(1n, jn), 3n), FT.FT.pow2(d)) == True{}
          : Bool} =
    NatProof.Nat.is_le_trans(Nat.mul(Nat.add(1n, jn), 3n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
      FT.FT.pow2(d), h3c, hbufle)
  +h3n : {Nat.is_lt(Nat.mul(Nat.add(1n, jn), 3n), FT.FT.pow2(d)) == True{}
          : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.mul(Nat.add(1n, jn), 3n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
      FT.FT.pow2(d), h3c, hbuf)
  +hbn : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base),
        Nat.mul(Nat.add(1n, jn), 3n)), 2n), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, jn), 3n)), 2n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
      FT.FT.pow2(d),
      NatProof.Nat.is_le_add_r(Nat.add(U32.to_nat(base),
        Nat.mul(Nat.add(1n, jn), 3n)), Nat.add(U32.to_nat(base),
        Nat.mul(count, 3n)), 2n, hsum), hbuf)
  +hjle : {Nat.is_le(jn, Nat.add(1n, jn)) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(jn, Nat.add(1n, jn),
      NatProof.Nat.is_lt_succ_self(jn))
  +hmj : {Nat.is_le(Nat.mul(jn, 3n), Nat.mul(Nat.add(1n, jn), 3n)) == True{}
          : Bool} =
    PS.mul3_le(jn, Nat.add(1n, jn), hjle)
  +hk3 : {Nat.is_lt(Nat.mul(jn, 3n), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.mul(jn, 3n),
      Nat.mul(Nat.add(1n, jn), 3n), FT.FT.pow2(d), hmj, h3n)
  +hkb : {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(jn, 3n)), 2n),
          FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(jn, 3n)), 2n),
      Nat.add(Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, jn), 3n)), 2n),
      FT.FT.pow2(d),
      NatProof.Nat.is_le_add_r(Nat.add(U32.to_nat(base), Nat.mul(jn, 3n)),
        Nat.add(U32.to_nat(base), Nat.mul(Nat.add(1n, jn), 3n)), 2n,
        NatProof.Nat.is_le_add_l(Nat.mul(jn, 3n),
          Nat.mul(Nat.add(1n, jn), 3n), U32.to_nat(base), hmj)), hbn)
  +hout : {PS.outside(x, base, Nat.add(1n, jn)) == True{} : Bool} =
    PS.outside_shrink(x, base, count, Nat.add(1n, jn), hle1, hzo)
  +hs : {PS.Sorted(PS.tris(m, base, jn)) == True{} : Bool} =
    Equal.trans(Bool, PS.Sorted(PS.tris(m, base, jn)),
      PS.Sorted(PS.isort(PS.tak(jn, PS.tris(m0, base, count)))), True{},
      Equal.cong(+List<PS.Tri>, Bool, z => PS.Sorted(z), PS.tris(m, base, jn),
        PS.isort(PS.tak(jn, PS.tris(m0, base, count))), etl),
      PS.isort_sorted(PS.tak(jn, PS.tris(m0, base, count))))
  +hzxs : {PS.zfall(d, PS.tris(m, base, jn)) == True{} : Bool} =
    Equal.trans(Bool, PS.zfall(d, PS.tris(m, base, jn)),
      PS.zfall(d, PS.isort(PS.tak(jn, PS.tris(m0, base, count)))), True{},
      Equal.cong(+List<PS.Tri>, Bool, z => PS.zfall(d, z), PS.tris(m, base, jn),
        PS.isort(PS.tak(jn, PS.tris(m0, base, count))), etl),
      PS.zfall_isort(PS.tak(jn, PS.tris(m0, base, count)), d,
        PS.zfall_tak(jn, PS.tris(m0, base, count), d, hz0)))
  +edr : {PS.drp(jn, PS.tris(m, base, jn)) == Nil{} : +List<PS.Tri>} =
    PS.drp_tris(m, base, jn)
  +hg : {PS.gt_all(T{klb, kex, kg}, PS.drp(jn, PS.tris(m, base, jn)))
         == True{} : Bool} =
    Equal.trans(Bool,
      PS.gt_all(T{klb, kex, kg}, PS.drp(jn, PS.tris(m, base, jn))),
      PS.gt_all(T{klb, kex, kg}, Nil{}), True{},
      Equal.cong(+List<PS.Tri>, Bool,
        z => PS.gt_all(T{klb, kex, kg}, z), PS.drp(jn, PS.tris(m, base, jn)),
        Nil{}, edr), {==})
  +hjnlen : {Nat.is_lt(jn, PS.len(PS.tris(m0, base, count))) == True{} : Bool} =
    PS.lt_eq_r(jn, count, PS.len(PS.tris(m0, base, count)),
      Equal.sym(Nat, PS.len(PS.tris(m0, base, count)), count,
        PS.tris_len(m0, base, count)), hjlt)
  +hzn : {PS.zf3d(d, PS.nth(jn, PS.tris(m0, base, count))) == True{} : Bool} =
    PS.zfall_nth(d, PS.tris(m0, base, count), jn, hz0, hjnlen)
  +etak : {T{klb, kex, kg} == PS.nth(jn, PS.tris(m0, base, count)) : PS.Tri} =
    Equal.trans(PS.Tri, T{klb, kex, kg},
      T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
        PS.xp(PS.nth(jn, PS.tris(m0, base, count))),
        PS.gi(PS.nth(jn, PS.tris(m0, base, count)))},
      PS.nth(jn, PS.tris(m0, base, count)),
      Equal.trans(PS.Tri, T{klb, kex, kg},
        T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))), kex, kg},
        T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
          PS.xp(PS.nth(jn, PS.tris(m0, base, count))),
          PS.gi(PS.nth(jn, PS.tris(m0, base, count)))},
        Equal.cong(U32, PS.Tri, z => T{z, kex, kg}, klb,
          PS.lb(PS.nth(jn, PS.tris(m0, base, count))), eklb),
        Equal.trans(PS.Tri,
          T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))), kex, kg},
          T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
            PS.xp(PS.nth(jn, PS.tris(m0, base, count))), kg},
          T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
            PS.xp(PS.nth(jn, PS.tris(m0, base, count))),
            PS.gi(PS.nth(jn, PS.tris(m0, base, count)))},
          Equal.cong(U32, PS.Tri,
            z => T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))), z, kg}, kex,
            PS.xp(PS.nth(jn, PS.tris(m0, base, count))), ekex),
          Equal.trans(PS.Tri,
            T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
              PS.xp(PS.nth(jn, PS.tris(m0, base, count))), kg},
            T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
              PS.xp(PS.nth(jn, PS.tris(m0, base, count))), kg},
            T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
              PS.xp(PS.nth(jn, PS.tris(m0, base, count))),
              PS.gi(PS.nth(jn, PS.tris(m0, base, count)))},
            {==},
            Equal.cong(U32, PS.Tri,
              z => T{PS.lb(PS.nth(jn, PS.tris(m0, base, count))),
                PS.xp(PS.nth(jn, PS.tris(m0, base, count))), z}, kg,
              PS.gi(PS.nth(jn, PS.tris(m0, base, count))), ekg)))),
      PS.tri_eta(PS.nth(jn, PS.tris(m0, base, count))))
  +hzkey : {PS.zf3d(d, T{klb, kex, kg}) == True{} : Bool} =
    Equal.trans(Bool, PS.zf3d(d, T{klb, kex, kg}),
      PS.zf3d(d, PS.nth(jn, PS.tris(m0, base, count))), True{},
      Equal.cong(PS.Tri, Bool, z => PS.zf3d(d, z), T{klb, kex, kg},
        PS.nth(jn, PS.tris(m0, base, count)), etak), hzn)
  +etk : {PS.tri_at(m, base, U32.from_nat(jn)) == T{klb, kex, kg} : PS.Tri} =
    Equal.trans(PS.Tri, PS.tri_at(m, base, U32.from_nat(jn)),
      PS.nth(jn, PS.tris(m0, base, count)), T{klb, kex, kg}, eta,
      Equal.sym(PS.Tri, T{klb, kex, kg},
        PS.nth(jn, PS.tris(m0, base, count)), etak))
  +hcontent : {PS.tris(m, base, Nat.add(1n, jn))
               == PS.app(PS.tak(jn, PS.tris(m, base, jn)),
                    T{klb, kex, kg} <> PS.drp(jn, PS.tris(m, base, jn)))
               : +List<PS.Tri>} =
    Equal.trans(+List<PS.Tri>, PS.tris(m, base, Nat.add(1n, jn)),
      PS.app(PS.tak(jn, PS.tris(m, base, jn)),
        PS.tri_at(m, base, U32.from_nat(jn))
        <> PS.drp(jn, PS.tris(m, base, jn))),
      PS.app(PS.tak(jn, PS.tris(m, base, jn)),
        T{klb, kex, kg} <> PS.drp(jn, PS.tris(m, base, jn))),
      PS.ins_content(m, base, jn),
      Equal.cong(PS.Tri, +List<PS.Tri>,
        z => PS.app(PS.tak(jn, PS.tris(m, base, jn)),
          z <> PS.drp(jn, PS.tris(m, base, jn))),
        PS.tri_at(m, base, U32.from_nat(jn)), T{klb, kex, kg}, etk))
  +hb_ins : {Nat.is_le(PS.sneed(P0{}, jn),
      Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n)) == True{} : Bool} =
    PS.ins_sneed_hb(jn, k, hk, d, hd2, hcnt_ins)
  PS.s4_unpack(f, k, cnt, jn, count, rr, m0, base, x, a1, w, m, klb, kex, kg,
    d, hd, a0, v, hk, hcnt, hjn, hgf, hk31, hc31, hlt, hd30, hcd, hd2, hbuf,
    hzb, hzo, hzx, hz0, hjpos, hrr, suf, d2, ed2, hb, ev1, epq1, efr, hle1,
    hjlt, PS.tris_len(m, base, jn), hs, hg, hcontent, hzxs, hzkey, hcnt_ins, h3d,
    hbd, h3n, hbn, hknp, hk3, hkb, hout, eklb, ekex, ekg, etl, eta,
    a2, ea2, Arr.Arr.dup(U32, a2),
    PS.ins_gen(Nat.add(Nat.mul(U32.to_nat(k), 8n), 32n), P0{}, k, klb, kex, kg,
      base, 0, 0, 0, a1, w, d, m, hd, x, m, {==}, jn, PS.tris(m, base, jn),
      T{klb, kex, kg}, jn, hk, PS.tris_len(m, base, jn),
      NatProof.Nat.is_le_refl(jn), hs, hg, hcontent, hlt, hd30, hzb, d, hd2,
      hcnt_ins, h3d, hbd, h3n, hbn, hknp, hk3, hkb,
      NatProof.Nat.is_lt_succ_self(jn), hout, hzxs, hzkey, hzx, hjpos, True{},
      Unit{}, Unit{}, hb_ins, Arr.DPair{ev1, {==}}),
    c0)

def PS.s4_step(+f: Nat, +k: U32, +cnt: U32, +jn: Nat, +count: Nat, +rr: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32,
    a: Array<U32>, +v: U32, +m: EV.EV.Tr, +klb: U32, +kex: U32, +kg: U32,
    +d: Nat, +hd: EV.EV.TDepth(d, m),
    +hk: {k == U32.from_nat(jn) : U32},
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hjn: {Nat.is_le(jn, count) == True{} : Bool},
    +hgf: {U32.is_ge(k, cnt) == False{} : Bool},
    +hk31: {U32.is_lt(k, 2147483648) == True{} : Bool},
    +hc31: {U32.is_lt(cnt, 2147483648) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +hd2: {Nat.is_le(Nat.add(d, 2n), 31n) == True{} : Bool},
    +hbuf: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hzo: {PS.outside(x, base, count) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hz0: {PS.zfall(d, PS.tris(m0, base, count)) == True{} : Bool},
    +hjpos: {Nat.is_lt(0n, jn) == True{} : Bool},
    +hrr: {Nat.is_lt(0n, rr) == True{} : Bool},
    +suf: {PS.drp(jn, PS.tris(m, base, count))
           == PS.drp(jn, PS.tris(m0, base, count)) : +List<PS.Tri>},
    +d2: Bool, +ed2: {d2 == U32.is_ge(U32.inc(k), cnt) : Bool},
    +hb: {Nat.is_le(PS.sneed2(S4{}, rr), 1n+f) == True{} : Bool},
    inv: PS.SrtInv(S4{}, jn, count, m, m0, base, x, a, v, klb, kex, kg),
    c0: (@b: Array<U32> -> @nw: U32 -> @mm: EV.EV.Tr ->
         EV.EV.TDepth(d, mm) ->
         PS.SrtInv(S0{}, Nat.add(1n, jn), count, mm, m0, base, x, b, nw, 0, 0, 0) ->
         {PS.drp(Nat.add(1n, jn), PS.tris(mm, base, count))
          == PS.drp(Nat.add(1n, jn), PS.tris(m0, base, count)) : +List<PS.Tri>} ->
         {U32.inc(k) == U32.from_nat(Nat.add(1n, jn)) : U32} ->
         {Nat.is_le(Nat.add(1n, jn), count) == True{} : Bool} ->
         {U32.is_lt(U32.inc(k), 2147483648) == True{} : Bool} ->
         {Nat.is_le(PS.sneed2(S0{}, PS.kpred(rr)), f) == True{} : Bool} ->
         {U32.is_ge(U32.inc(k), cnt) == False{} : Bool} ->
         PS.SrtSigma(f, S0{}, U32.inc(k), cnt, count, m0, base, x, 0, 0, 0,
           (b, nw)))) ->
  PS.SrtSigma(1n+f, S4{}, k, cnt, count, m0, base, x, klb, kex, kg, (a, v)):
  Arr.DPair{+ev, +r1} = inv
  Arr.DPair{+etl, +r2} = r1
  Arr.DPair{+eta, +r3} = r2
  Arr.DPair{+eklb, +r4} = r3
  Arr.DPair{+ekex, +r5} = r4
  Arr.DPair{+ekg, +efr} = r5
  TW.TW.read_use(
    q => PS.SrtSigma(1n+f, S4{}, k, cnt, count, m0, base, x, klb, kex, kg,
      (a, v)),
    a, U32.add(base, U32.mul(k, 3)), m, ev,
    a3 => w => e0 => ev3 => ew3 =>
      PS.s4_dup(f, k, cnt, jn, count, rr, m0, base, x, a3, w, m, klb, kex, kg, d,
        hd, a, v, hk, hcnt, hjn, hgf, hk31, hc31, hlt, hd30, hcd, hd2, hbuf,
        hzb, hzo, hzx, hz0, hjpos, hrr, suf, d2, ed2, hb, ev3, e0, etl, eta,
        eklb, ekex, ekg, efr, Arr.Arr.dup(U32, a3), c0))

# The turns left at a turn: the invariant `jn + rr = count` makes `rr` the
# number of slots still to insert, so a turn is reached only with fuel for one.
def PS.kpos(+jn: Nat, +rr: Nat, +count: Nat,
    +hjr: {Nat.add(jn, rr) == count : Nat},
    +hjlt: {Nat.is_lt(jn, count) == True{} : Bool}) ->
  {Nat.is_lt(0n, rr) == True{} : Bool}:
  match rr:
    case 0n:
      +e0 : {Nat.add(jn, 0n) == jn : Nat} = NatProof.NatPrf.add_zero(jn)
      +ec : {jn == count : Nat} =
        Equal.trans(Nat, jn, Nat.add(jn, 0n), count,
          Equal.sym(Nat, Nat.add(jn, 0n), jn, e0), hjr)
      +ef : {Nat.is_lt(jn, count) == Nat.is_lt(count, count) : Bool} =
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, count), jn, count, ec)
      +hf : {Nat.is_lt(count, count) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(count, count), Nat.is_lt(jn, count), True{},
          Equal.sym(Bool, Nat.is_lt(jn, count), Nat.is_lt(count, count), ef),
          hjlt)
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        NatProof.Nat.not_lt_self(count, hf))
    case 1n+rp:
      {==}

# One turn later the slots still to insert are one fewer.
def PS.kjsucc(+jn: Nat, +rr: Nat, +count: Nat,
    +hjr: {Nat.add(jn, rr) == count : Nat},
    +hrr: {Nat.is_lt(0n, rr) == True{} : Bool}) ->
  {Nat.add(Nat.add(1n, jn), PS.kpred(rr)) == count : Nat}:
  match rr:
    case 0n:
      Empty.absurd(
        {Nat.add(Nat.add(1n, jn), PS.kpred(0n)) == count : Nat},
        Logic.Proof.false_ne_true(hrr))
    case 1n+rp:
      +e1 : {Nat.add(Nat.add(1n, jn), rp) == Nat.add(1n, Nat.add(jn, rp))
             : Nat} =
        NatProof.NatPrf.add_assoc(1n, jn, rp)
      +e2 : {Nat.add(1n, Nat.add(jn, rp)) == Nat.add(Nat.add(jn, rp), 1n)
             : Nat} =
        NatProof.NatPrf.add_comm(1n, Nat.add(jn, rp))
      +e3 : {Nat.add(Nat.add(jn, rp), 1n) == Nat.add(jn, Nat.add(rp, 1n))
             : Nat} =
        NatProof.NatPrf.add_assoc(jn, rp, 1n)
      +e4 : {Nat.add(jn, Nat.add(rp, 1n)) == Nat.add(jn, Nat.add(1n, rp))
             : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(jn, z), Nat.add(rp, 1n),
          Nat.add(1n, rp), NatProof.NatPrf.add_comm(rp, 1n))
      Equal.trans(Nat, Nat.add(Nat.add(1n, jn), rp), Nat.add(1n, Nat.add(jn, rp)),
        count, e1,
        Equal.trans(Nat, Nat.add(1n, Nat.add(jn, rp)),
          Nat.add(Nat.add(jn, rp), 1n), count, e2,
          Equal.trans(Nat, Nat.add(Nat.add(jn, rp), 1n),
            Nat.add(jn, Nat.add(rp, 1n)), count, e3,
            Equal.trans(Nat, Nat.add(jn, Nat.add(rp, 1n)),
              Nat.add(jn, Nat.add(1n, rp)), count, e4, hjr))))

# Phase 9 at any fuel hands the pair's array back: the loop is over.
def PS.sort_s9(+fuel: Nat, +k: U32, +cnt: U32, +count: Nat, +jn: Nat, +rr: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32,
    a: Array<U32>, +v: U32, +m: EV.EV.Tr,
    +hb: {Nat.is_le(PS.sneed2(S9{}, rr), fuel) == True{} : Bool},
    inv: PS.SrtInv(S9{}, jn, count, m, m0, base, x, a, v, 0, 0, 0)) ->
  PS.SrtSigma(fuel, S9{}, k, cnt, count, m0, base, x, 0, 0, 0, (a, v)):
  match fuel:
    case 0n:
      PS.sort_halt(S9{}, k, cnt, count, m0, base, x, a, v, 0, 0, 0, rr, hb)
    case 1n+f:
      Arr.DPair{+ev, +r1} = inv
      Arr.DPair{+etl, +ef} = r1
      +etr : {PS.tris(EV.EV.view(a), base, count)
              == PS.isort(PS.tris(m0, base, count)) : +List<PS.Tri>} =
        Equal.trans(+List<PS.Tri>, PS.tris(EV.EV.view(a), base, count),
          PS.tris(m, base, count), PS.isort(PS.tris(m0, base, count)),
          Equal.cong(EV.EV.Tr, +List<PS.Tri>, z => PS.tris(z, base, count),
            EV.EV.view(a), m, ev), etl)
      +efr2 : {EV.EV.vget(EV.EV.view(a), x) == EV.EV.vget(m0, x) : U32} =
        Equal.trans(U32, EV.EV.vget(EV.EV.view(a), x), EV.EV.vget(m, x),
          EV.EV.vget(m0, x),
          Equal.cong(EV.EV.Tr, U32, z => EV.EV.vget(z, x), EV.EV.view(a), m, ev),
          ef)
      (a, ({==}, (etr, efr2)))

# Phase 0 with the loop done: the pair is read and phase 9 hands the array back.
def PS.sort_d0(+f: Nat, +k: U32, +cnt: U32, +count: Nat, +jn: Nat, +rr: Nat,
    +m0: EV.EV.Tr, +base: U32, +x: U32,
    a: Array<U32>, +v: U32, +m: EV.EV.Tr, +klb: U32, +kex: U32, +kg: U32,
    +d: Nat, +hd: EV.EV.TDepth(d, m),
    +hk: {k == U32.from_nat(jn) : U32},
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hjn: {Nat.is_le(jn, count) == True{} : Bool},
    +hk31: {U32.is_lt(k, 2147483648) == True{} : Bool},
    +hc31: {U32.is_lt(cnt, 2147483648) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +hge: {U32.is_ge(k, cnt) == True{} : Bool},
    +hb: {Nat.is_le(PS.sneed2(S0{}, rr), 1n+f) == True{} : Bool},
    inv: PS.SrtInv(S0{}, jn, count, m, m0, base, x, a, v, klb, kex, kg)) ->
  PS.SrtSigma(1n+f, S0{}, k, cnt, count, m0, base, x, klb, kex, kg, (a, v)):
  PS.s0_done(f, k, cnt, jn, count, rr, m0, base, x, a, v, m, klb, kex, kg,
    hk, hcnt, hjn, hk31, hc31, d, hlt, hcd, hd, hge, hb, inv,
    b => nw => hd9 => inv9 => hb9 =>
      PS.sort_s9(f, k, cnt, count, jn, rr, m0, base, x, b, nw, m, hb9, inv9))

# The loop: every live phase of `P.sort_go` is one step of the phase machine,
# and a turn moves `jn` one slot on with one fewer turn of fuel.
def PS.sort_gen(+fuel: Nat, +p: PS.SPh, +k: U32, +cnt: U32, +count: Nat,
    +jn: Nat, +rr: Nat, +m0: EV.EV.Tr, +base: U32, +x: U32,
    a: Array<U32>, +v: U32, +m: EV.EV.Tr, +klb: U32, +kex: U32, +kg: U32,
    +d: Nat, +hd: EV.EV.TDepth(d, m),
    +hk: {k == U32.from_nat(jn) : U32},
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hjn: {Nat.is_le(jn, count) == True{} : Bool},
    +hjr: {Nat.add(jn, rr) == count : Nat},
    +hgf: {U32.is_ge(k, cnt) == False{} : Bool},
    +hk31: {U32.is_lt(k, 2147483648) == True{} : Bool},
    +hc31: {U32.is_lt(cnt, 2147483648) == True{} : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +hd2: {Nat.is_le(Nat.add(d, 2n), 31n) == True{} : Bool},
    +hbuf: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hzo: {PS.outside(x, base, count) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hz0: {PS.zfall(d, PS.tris(m0, base, count)) == True{} : Bool},
    +hjpos: {Nat.is_lt(0n, jn) == True{} : Bool},
    +suf: {PS.drp(jn, PS.tris(m, base, count))
           == PS.drp(jn, PS.tris(m0, base, count)) : +List<PS.Tri>},
    +hb: {Nat.is_le(PS.sneed2(p, rr), fuel) == True{} : Bool},
    inv: PS.SrtInv(p, jn, count, m, m0, base, x, a, v, klb, kex, kg)) ->
  PS.SrtSigma(fuel, p, k, cnt, count, m0, base, x, klb, kex, kg, (a, v)):
  match fuel:
    case 0n:
      PS.sort_halt(p, k, cnt, count, m0, base, x, a, v, klb, kex, kg, rr, hb)
    case 1n+f:
      match p:
        case S0{}:
          PS.s0_cont(f, k, cnt, jn, count, rr, m0, base, x, a, v, m, klb, kex, kg,
            hk, hcnt, hjn, hgf, hk31, hc31, d, hlt, hcd, hd, hb, inv,
            b => w => hd1 => inv1 => hb1 =>
              PS.sort_gen(f, S1{}, k, cnt, count, jn, rr, m0, base, x, b, w, m,
                0, 0, 0, d, hd1, hk, hcnt, hjn, hjr, hgf, hk31, hc31, hlt,
                hd30, hcd, hd2, hbuf, hzb, hzo, hzx, hz0, hjpos, suf, hb1, inv1))
        case S1{}:
          PS.s1_step(f, k, cnt, jn, count, rr, m0, base, x, a, v, m, klb, kex,
            kg, d, hd, hk, hb, inv,
            b => w => hd2b => inv2 => hb2 =>
              PS.sort_gen(f, S2{}, k, cnt, count, jn, rr, m0, base, x, b, w, m,
                v, kex, kg, d, hd2b, hk, hcnt, hjn, hjr, hgf, hk31, hc31, hlt,
                hd30, hcd, hd2, hbuf, hzb, hzo, hzx, hz0, hjpos, suf, hb2, inv2))
        case S2{}:
          PS.s2_step(f, k, cnt, jn, count, rr, m0, base, x, a, v, m, klb, kex,
            kg, d, hd, hk, hb, inv,
            b => w => hd3b => inv3 => hb3 =>
              PS.sort_gen(f, S3{}, k, cnt, count, jn, rr, m0, base, x, b, w, m,
                klb, v, kg, d, hd3b, hk, hcnt, hjn, hjr, hgf, hk31, hc31, hlt,
                hd30, hcd, hd2, hbuf, hzb, hzo, hzx, hz0, hjpos, suf, hb3, inv3))
        case S3{}:
          PS.s3_step(f, k, cnt, jn, count, rr, m0, base, x, a, v, m, klb, kex,
            kg, d, hd, hk, hb, inv,
            b => w => hd4b => inv4 => hb4 =>
              PS.sort_gen(f, S4{}, k, cnt, count, jn, rr, m0, base, x, b, w, m,
                klb, kex, v, d, hd4b, hk, hcnt, hjn, hjr, hgf, hk31, hc31, hlt,
                hd30, hcd, hd2, hbuf, hzb, hzo, hzx, hz0, hjpos, suf, hb4, inv4))
        case S4{}:
          +ekn : {U32.to_nat(k) == jn : Nat} =
            Equal.trans(Nat, U32.to_nat(k), U32.to_nat(U32.from_nat(jn)), jn,
              Equal.cong(U32, Nat, U32.to_nat, k, U32.from_nat(jn), hk),
              FT.FT.u32_to_nat_from_nat(d, jn, hlt,
                NatProof.Nat.is_le_lt_trans(jn, count, FT.FT.pow2(d), hjn, hcd)))
          +ecn : {U32.to_nat(cnt) == count : Nat} =
            Equal.trans(Nat, U32.to_nat(cnt), U32.to_nat(U32.from_nat(count)),
              count,
              Equal.cong(U32, Nat, U32.to_nat, cnt, U32.from_nat(count), hcnt),
              FT.FT.u32_to_nat_from_nat(d, count, hlt, hcd))
          +hnlt : {Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)),
              U32.is_lt(k, cnt), True{},
              Equal.sym(Bool, U32.is_lt(k, cnt),
                Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)),
                FU.FU.u32_is_lt_nat(k, cnt)),
              TW.TW.u32_not_ge_lt(k, cnt, hgf))
          +hjlt : {Nat.is_lt(jn, count) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_lt(jn, count),
              Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)), True{},
              Equal.trans(Bool, Nat.is_lt(jn, count),
                Nat.is_lt(jn, U32.to_nat(cnt)),
                Nat.is_lt(U32.to_nat(k), U32.to_nat(cnt)),
                Equal.cong(Nat, Bool, z => Nat.is_lt(jn, z), count,
                  U32.to_nat(cnt), Equal.sym(Nat, U32.to_nat(cnt), count, ecn)),
                Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(cnt)), jn,
                  U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), jn, ekn))),
              hnlt)
          +hrr : {Nat.is_lt(0n, rr) == True{} : Bool} =
            PS.kpos(jn, rr, count, hjr, hjlt)
          PS.s4_step(f, k, cnt, jn, count, rr, m0, base, x, a, v, m, klb, kex,
            kg, d, hd, hk, hcnt, hjn, hgf, hk31, hc31, hlt, hd30, hcd, hd2,
            hbuf, hzb, hzo, hzx, hz0, hjpos, hrr, suf,
            U32.is_ge(U32.inc(k), cnt), {==}, hb, inv,
            b => nw => mm => hd0 => inv0 => suf0 => hk2 => hc0 => hk31n =>
            hb0 => hgf2 =>
              +hjr2 : {Nat.add(Nat.add(1n, jn), PS.kpred(rr)) == count : Nat} =
                PS.kjsucc(jn, rr, count, hjr, hrr)
              +hjpos2 : {Nat.is_lt(0n, Nat.add(1n, jn)) == True{} : Bool} =
                {==}
              PS.sort_gen(f, S0{}, U32.inc(k), cnt, count, Nat.add(1n, jn),
                PS.kpred(rr), m0, base, x, b, nw, mm, 0, 0, 0, d, hd0, hk2, hcnt,
                hc0, hjr2, hgf2, hk31n, hc31, hlt, hd30, hcd, hd2, hbuf, hzb,
                hzo, hzx, hz0, hjpos2, suf0, hb0, inv0))
        case S9{}:
          PS.sort_s9(1n+f, k, cnt, count, jn, rr, m0, base, x, a, v, m, hb, inv)

# The code's fuel for `count` tuples covers phase 0 with `count - 1` turns to
# go: `5 * (count - 1) + 32 <= count * (count * 8) + 64`.
def PS.sneed_s0_count(+c: Nat, +h1: {Nat.is_le(1n, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(PS.kpred(c), 5n), 32n),
             Nat.add(Nat.mul(c, Nat.mul(c, 8n)), 64n)) == True{} : Bool}:
  match c:
    case 0n:
      Empty.absurd(
        {Nat.is_le(Nat.add(Nat.mul(PS.kpred(0n), 5n), 32n),
                   Nat.add(Nat.mul(0n, Nat.mul(0n, 8n)), 64n)) == True{} : Bool},
        Logic.Proof.false_ne_true(h1))
    case 1n+rp:
      +eA : {Nat.is_le(Nat.mul(rp, 5n), Nat.mul(1n+rp, 5n)) == True{} : Bool} =
        CB.CB.is_le_mul_l(rp, Nat.add(1n, rp), 5n,
          NatProof.Nat.is_le_of_lt(rp, Nat.add(1n, rp),
            NatProof.Nat.is_lt_succ_self(rp)))
      +eB : {Nat.is_le(Nat.mul(1n+rp, 5n), Nat.mul(1n+rp, 8n)) == True{}
             : Bool} =
        CB.CB.is_le_mul_r(5n, 8n, Nat.add(1n, rp), {==})
      +e8a : {Nat.is_le(8n, Nat.add(Nat.mul(rp, 8n), 8n)) == True{} : Bool} =
        NatProof.Nat.is_le_add_self_l(Nat.mul(rp, 8n), 8n)
      +e8b : {Nat.add(Nat.mul(rp, 8n), 8n) == Nat.mul(1n+rp, 8n) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.mul(rp, 8n), 8n),
          Nat.add(8n, Nat.mul(rp, 8n)), Nat.mul(1n+rp, 8n),
          NatProof.NatPrf.add_comm(Nat.mul(rp, 8n), 8n),
          Equal.sym(Nat, Nat.mul(1n+rp, 8n), Nat.add(8n, Nat.mul(rp, 8n)),
            FT.FT.nat_mul_succ(rp, 8n)))
      +e8 : {Nat.is_le(8n, Nat.mul(1n+rp, 8n)) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_le(8n, Nat.mul(1n+rp, 8n)),
          Nat.is_le(8n, Nat.add(Nat.mul(rp, 8n), 8n)), True{},
          Equal.sym(Bool, Nat.is_le(8n, Nat.add(Nat.mul(rp, 8n), 8n)),
            Nat.is_le(8n, Nat.mul(1n+rp, 8n)),
            Equal.cong(Nat, Bool, z => Nat.is_le(8n, z),
              Nat.add(Nat.mul(rp, 8n), 8n), Nat.mul(1n+rp, 8n), e8b)), e8a)
      +eC : {Nat.is_le(Nat.mul(1n+rp, 8n),
                       Nat.mul(1n+rp, Nat.mul(1n+rp, 8n))) == True{} : Bool} =
        CB.CB.is_le_mul_r(8n, Nat.mul(1n+rp, 8n), Nat.add(1n, rp), e8)
      +eBC : {Nat.is_le(Nat.mul(1n+rp, 5n),
                        Nat.mul(1n+rp, Nat.mul(1n+rp, 8n))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.mul(1n+rp, 5n), Nat.mul(1n+rp, 8n),
          Nat.mul(1n+rp, Nat.mul(1n+rp, 8n)), eB, eC)
      +eAC : {Nat.is_le(Nat.mul(rp, 5n),
                        Nat.mul(1n+rp, Nat.mul(1n+rp, 8n))) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Nat.mul(rp, 5n), Nat.mul(1n+rp, 5n),
          Nat.mul(1n+rp, Nat.mul(1n+rp, 8n)), eA, eBC)
      CB.CB.is_le_add(Nat.mul(rp, 5n), Nat.mul(1n+rp, Nat.mul(1n+rp, 8n)),
        32n, 64n, eAC, {==})

# The count's Nat value reads the code's fuel as `count * (count * 8) + 64`.
def PS.fuel_cnt(+d: Nat, +cnt: U32, +count: Nat,
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool}) ->
  {Nat.add(Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n)), 64n)
   == Nat.add(Nat.mul(count, Nat.mul(count, 8n)), 64n) : Nat}:
  +ecn : {U32.to_nat(cnt) == count : Nat} =
    Equal.trans(Nat, U32.to_nat(cnt), U32.to_nat(U32.from_nat(count)), count,
      Equal.cong(U32, Nat, U32.to_nat, cnt, U32.from_nat(count), hcnt),
      FT.FT.u32_to_nat_from_nat(d, count, hlt, hcd))
  +einn : {Nat.mul(U32.to_nat(cnt), 8n) == Nat.mul(count, 8n) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(z, 8n), U32.to_nat(cnt), count, ecn)
  +e1 : {Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n))
         == Nat.mul(count, Nat.mul(U32.to_nat(cnt), 8n)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(z, Nat.mul(U32.to_nat(cnt), 8n)),
      U32.to_nat(cnt), count, ecn)
  +e2 : {Nat.mul(count, Nat.mul(U32.to_nat(cnt), 8n))
         == Nat.mul(count, Nat.mul(count, 8n)) : Nat} =
    Equal.cong(Nat, Nat, z => Nat.mul(count, z), Nat.mul(U32.to_nat(cnt), 8n),
      Nat.mul(count, 8n), einn)
  +emul : {Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n))
           == Nat.mul(count, Nat.mul(count, 8n)) : Nat} =
    Equal.trans(Nat, Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n)),
      Nat.mul(count, Nat.mul(U32.to_nat(cnt), 8n)),
      Nat.mul(count, Nat.mul(count, 8n)), e1, e2)
  Equal.cong(Nat, Nat, z => Nat.add(z, 64n),
    Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n)),
    Nat.mul(count, Nat.mul(count, 8n)), emul)

# The code's fuel is at least one step.
def PS.fuel_ge1(+u: U32) ->
  {Nat.is_le(1n, Nat.add(Nat.mul(U32.to_nat(u), Nat.mul(U32.to_nat(u), 8n)),
                         64n)) == True{} : Bool}:
  NatProof.Nat.is_le_trans(1n, 64n,
    Nat.add(Nat.mul(U32.to_nat(u), Nat.mul(U32.to_nat(u), 8n)), 64n), {==},
    NatProof.Nat.is_le_add_self_l(
      Nat.mul(U32.to_nat(u), Nat.mul(U32.to_nat(u), 8n)), 64n))

# An impossible guard at one tuple: `not (1 >= count)` is `1 < count`.
def PS.gt1_of_neg(+count: Nat,
    +eg: {Nat.is_ge(1n, count) == False{} : Bool}) ->
  {Nat.is_lt(1n, count) == True{} : Bool}:
  match count:
    case 0n:
      +ht : {Nat.is_ge(1n, 0n) == True{} : Bool} = {==}
      Empty.absurd({Nat.is_lt(1n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_ge(1n, 0n), True{},
            Equal.sym(Bool, Nat.is_ge(1n, 0n), False{}, eg), ht)))
    case 1n+rp:
      match rp:
        case 0n:
          +ht : {Nat.is_ge(1n, 1n) == True{} : Bool} = {==}
          Empty.absurd({Nat.is_lt(1n, 1n) == True{} : Bool},
            Logic.Proof.false_ne_true(
              Equal.trans(Bool, False{}, Nat.is_ge(1n, 1n), True{},
                Equal.sym(Bool, Nat.is_ge(1n, 1n), False{}, eg), ht)))
        case 1n+rp2:
          {==}

# At most one tuple: phase 9 hands the array back.
def PS.sort3_one(+d: Nat, a: Array<U32>, +base: U32, +cnt: U32, +count: Nat,
    +x: U32, +m0: EV.EV.Tr, +evm: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hc31: {U32.is_lt(cnt, 2147483648) == True{} : Bool},
    +hle1: {Nat.is_le(count, 1n) == True{} : Bool},
    +eg1: {True{} == U32.is_ge(1, cnt) : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == P.sort3(a, base, cnt) : Array<U32>} &
    PS.SrtRes(count, m0, base, x, r)>:
  TW.TW.read_use(
    q => Sigma<&1, &1, Array<U32>, r =>
      {r == P.sort3(a, base, cnt) : Array<U32>} &
      PS.SrtRes(count, m0, base, x, r)>,
    a, U32.add(base, 3), m0, evm,
    a3 => w3 => e0 => ev3 => ew3 =>
      +hln : {Nat.is_le(PS.len(PS.tris(m0, base, count)), 1n) == True{}
              : Bool} =
        Equal.trans(Bool, Nat.is_le(PS.len(PS.tris(m0, base, count)), 1n),
          Nat.is_le(count, 1n), True{},
          Equal.cong(Nat, Bool, z => Nat.is_le(z, 1n),
            PS.len(PS.tris(m0, base, count)), count,
            PS.tris_len(m0, base, count)), hle1)
      +eis : {PS.isort(PS.tris(m0, base, count)) == PS.tris(m0, base, count)
              : +List<PS.Tri>} =
        PS.isort_le1(PS.tris(m0, base, count), hln)
      +inv9 : PS.SrtInv(S9{}, 1n, count, m0, m0, base, x, a3, w3, 0, 0, 0) =
        Arr.DPair{ev3, Arr.DPair{
          Equal.sym(+List<PS.Tri>, PS.isort(PS.tris(m0, base, count)),
            PS.tris(m0, base, count), eis), {==}}}
      +h31 : {U32.is_lt(1, 2147483648) == True{} : Bool} = {==}
      +e01 : {A.ge01(1, cnt) == 1 : U32} =
        Equal.trans(U32, A.ge01(1, cnt), FA.FA.b01(U32.is_ge(1, cnt)), 1,
          FA.FA.ge01_eq(1, cnt, h31, hc31),
          Equal.cong(Bool, U32, FA.FA.b01, U32.is_ge(1, cnt), True{},
            Equal.sym(Bool, True{}, U32.is_ge(1, cnt), eg1)))
      +esel : {9 == A.sel(A.ge01(1, cnt), 9, 0) : U32} =
        Equal.sym(U32, A.sel(A.ge01(1, cnt), 9, 0), 9,
          Equal.trans(U32, A.sel(A.ge01(1, cnt), 9, 0), A.sel(1, 9, 0), 9,
            Equal.cong(U32, U32, z => A.sel(z, 9, 0), A.ge01(1, cnt), 1, e01),
            FA.FA.sel_true(9, 0)))
      PS.srec(count, m0, base, x,
        P.sort_go(
          Nat.add(Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n)), 64n),
          9, 1, cnt, base, 0, 0, 0, (a3, w3)),
        P.sort3(a, base, cnt),
        PS.sort_next(
          Nat.add(Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n)), 64n),
          1, cnt, base, 0, 0, 0, 9, A.sel(A.ge01(1, cnt), 9, 0), esel,
          (a3, w3), Array.get(U32, a, U32.add(base, 3)),
          Equal.sym(Array<U32> & U32, (a3, w3),
            Array.get(U32, a, U32.add(base, 3)), e0)),
        PS.sort_s9(
          Nat.add(Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n)), 64n),
          1, cnt, count, 1n, 0n, m0, base, x, a3, w3, m0, PS.fuel_ge1(cnt),
          inv9)))

# More than one tuple: the loop starts at slot 1 with `count - 1` turns to go.
def PS.sort3_many(+d: Nat, a: Array<U32>, +base: U32, +cnt: U32, +count: Nat,
    +x: U32, +m0: EV.EV.Tr, +evm: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hd: EV.EV.TDepth(d, m0),
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +hd2: {Nat.is_le(Nat.add(d, 2n), 31n) == True{} : Bool},
    +hbuf: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hzo: {PS.outside(x, base, count) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hz0: {PS.zfall(d, PS.tris(m0, base, count)) == True{} : Bool},
    +hc31: {U32.is_lt(cnt, 2147483648) == True{} : Bool},
    +hgt1: {Nat.is_lt(1n, count) == True{} : Bool},
    +eg1: {False{} == U32.is_ge(1, cnt) : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == P.sort3(a, base, cnt) : Array<U32>} &
    PS.SrtRes(count, m0, base, x, r)>:
  TW.TW.read_use(
    q => Sigma<&1, &1, Array<U32>, r =>
      {r == P.sort3(a, base, cnt) : Array<U32>} &
      PS.SrtRes(count, m0, base, x, r)>,
    a, U32.add(base, 3), m0, evm,
    a3 => w3 => e0 => ev3 => ew3 =>
      +h1le : {Nat.is_le(1n, count) == True{} : Bool} =
        NatProof.Nat.is_le_of_lt(1n, count, hgt1)
      +h0lt : {Nat.is_lt(0n, count) == True{} : Bool} =
        NatProof.Nat.is_lt_le_trans(0n, 1n, count, {==}, h1le)
      +h0len : {Nat.is_lt(0n, PS.len(PS.tris(m0, base, count))) == True{}
                : Bool} =
        Equal.trans(Bool, Nat.is_lt(0n, PS.len(PS.tris(m0, base, count))),
          Nat.is_lt(0n, count), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z),
            PS.len(PS.tris(m0, base, count)), count,
            PS.tris_len(m0, base, count)), h0lt)
      +estep : {PS.isort(PS.tak(1n+0n, PS.tris(m0, base, count)))
                == PS.ins(PS.nth(0n, PS.tris(m0, base, count)),
                     PS.isort(PS.tak(0n, PS.tris(m0, base, count))))
                : +List<PS.Tri>} =
        PS.isort_step(PS.tris(m0, base, count), 0n, h0len)
      +enth : {PS.nth(0n, PS.tris(m0, base, count))
               == PS.tri_at(m0, base, U32.from_nat(0n)) : PS.Tri} =
        PS.nth_tris(m0, base, count, 0n, h0lt)
      +e2 : {PS.ins(PS.nth(0n, PS.tris(m0, base, count)),
                    PS.isort(PS.tak(0n, PS.tris(m0, base, count))))
             == PS.tri_at(m0, base, U32.from_nat(0n)) <> Nil{}
             : +List<PS.Tri>} =
        Equal.trans(+List<PS.Tri>,
          PS.ins(PS.nth(0n, PS.tris(m0, base, count)),
            PS.isort(PS.tak(0n, PS.tris(m0, base, count)))),
          PS.nth(0n, PS.tris(m0, base, count)) <> Nil{},
          PS.tri_at(m0, base, U32.from_nat(0n)) <> Nil{}, {==},
          Equal.cong(PS.Tri, +List<PS.Tri>, z => z <> Nil{},
            PS.nth(0n, PS.tris(m0, base, count)),
            PS.tri_at(m0, base, U32.from_nat(0n)), enth))
      +etl0 : {PS.tris(m0, base, 1n)
               == PS.isort(PS.tak(1n, PS.tris(m0, base, count)))
               : +List<PS.Tri>} =
        Equal.trans(+List<PS.Tri>, PS.tris(m0, base, 1n),
          PS.tri_at(m0, base, U32.from_nat(0n)) <> Nil{},
          PS.isort(PS.tak(1n, PS.tris(m0, base, count))), {==},
          Equal.sym(+List<PS.Tri>,
            PS.isort(PS.tak(1n, PS.tris(m0, base, count))),
            PS.tri_at(m0, base, U32.from_nat(0n)) <> Nil{},
            Equal.trans(+List<PS.Tri>,
              PS.isort(PS.tak(1n, PS.tris(m0, base, count))),
              PS.ins(PS.nth(0n, PS.tris(m0, base, count)),
                PS.isort(PS.tak(0n, PS.tris(m0, base, count)))),
              PS.tri_at(m0, base, U32.from_nat(0n)) <> Nil{}, estep, e2)))
      +eta0 : {PS.tri_at(m0, base, U32.from_nat(1n))
               == PS.nth(1n, PS.tris(m0, base, count)) : PS.Tri} =
        Equal.sym(PS.Tri, PS.nth(1n, PS.tris(m0, base, count)),
          PS.tri_at(m0, base, U32.from_nat(1n)),
          PS.nth_tris(m0, base, count, 1n, hgt1))
      +inv0 : PS.SrtInv(S0{}, 1n, count, m0, m0, base, x, a3, w3, 0, 0, 0) =
        Arr.DPair{ev3, Arr.DPair{etl0, Arr.DPair{eta0, {==}}}}
      +hb0 : {Nat.is_le(Nat.add(Nat.mul(PS.kpred(count), 5n), 32n),
              Nat.add(Nat.mul(count, Nat.mul(count, 8n)), 64n)) == True{}
              : Bool} =
        PS.sneed_s0_count(count, h1le)
      +hfuel : {Nat.add(Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n)),
                       64n)
                == Nat.add(Nat.mul(count, Nat.mul(count, 8n)), 64n) : Nat} =
        PS.fuel_cnt(d, cnt, count, hcnt, hlt, hcd)
      +hb : {Nat.is_le(Nat.add(Nat.mul(PS.kpred(count), 5n), 32n),
              Nat.add(Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n)),
                      64n)) == True{} : Bool} =
        Equal.trans(Bool,
          Nat.is_le(Nat.add(Nat.mul(PS.kpred(count), 5n), 32n),
            Nat.add(Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n)),
              64n)),
          Nat.is_le(Nat.add(Nat.mul(PS.kpred(count), 5n), 32n),
            Nat.add(Nat.mul(count, Nat.mul(count, 8n)), 64n)), True{},
          Equal.cong(Nat, Bool,
            z => Nat.is_le(Nat.add(Nat.mul(PS.kpred(count), 5n), 32n), z),
            Nat.add(Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n)),
              64n),
            Nat.add(Nat.mul(count, Nat.mul(count, 8n)), 64n), hfuel),
          hb0)
      +hjr : {Nat.add(1n, PS.kpred(count)) == count : Nat} =
        PS.succ_kpred(count, h0lt)
      +hgf : {U32.is_ge(1, cnt) == False{} : Bool} =
        Equal.sym(Bool, False{}, U32.is_ge(1, cnt), eg1)
      +hk : {1 == U32.from_nat(1n) : U32} = {==}
      +hk31 : {U32.is_lt(1, 2147483648) == True{} : Bool} = {==}
      +hjpos : {Nat.is_lt(0n, 1n) == True{} : Bool} = {==}
      +suf0 : {PS.drp(1n, PS.tris(m0, base, count))
               == PS.drp(1n, PS.tris(m0, base, count)) : +List<PS.Tri>} = {==}
      PS.srec(count, m0, base, x,
        P.sort_go(
          Nat.add(Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n)), 64n),
          0, 1, cnt, base, 0, 0, 0, (a3, w3)),
        P.sort3(a, base, cnt),
        PS.sort_next(
            Nat.add(Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n)),
              64n),
            1, cnt, base, 0, 0, 0, 0, A.sel(A.ge01(1, cnt), 9, 0),
            Equal.trans(U32, 0, A.sel(0, 9, 0), A.sel(A.ge01(1, cnt), 9, 0),
              Equal.sym(U32, A.sel(0, 9, 0), 0, FA.FA.sel_false(9, 0)),
              Equal.sym(U32, A.sel(A.ge01(1, cnt), 9, 0), A.sel(0, 9, 0),
                Equal.cong(U32, U32, z => A.sel(z, 9, 0), A.ge01(1, cnt), 0,
                  Equal.trans(U32, A.ge01(1, cnt),
                    FA.FA.b01(U32.is_ge(1, cnt)), 0,
                    FA.FA.ge01_eq(1, cnt, hk31, hc31),
                    Equal.cong(Bool, U32, FA.FA.b01, U32.is_ge(1, cnt), False{},
                      hgf))))),
            (a3, w3), Array.get(U32, a, U32.add(base, 3)),
            Equal.sym(Array<U32> & U32, (a3, w3),
              Array.get(U32, a, U32.add(base, 3)), e0)),
        PS.sort_gen(
          Nat.add(Nat.mul(U32.to_nat(cnt), Nat.mul(U32.to_nat(cnt), 8n)), 64n),
          S0{}, 1, cnt, count, 1n, PS.kpred(count), m0, base, x, a3, w3, m0,
          0, 0, 0, d, hd, hk, hcnt, h1le, hjr, hgf, hk31, hc31, hlt, hd30, hcd,
          hd2, hbuf, hzb, hzo, hzx, hz0, hjpos, suf0, hb, inv0)))

# A true first guard is at most one tuple.
def PS.le1_of_g1(+d: Nat, +cnt: U32, +count: Nat,
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +eg1: {True{} == U32.is_ge(1, cnt) : Bool}) ->
  {Nat.is_le(count, 1n) == True{} : Bool}:
  +ecn : {U32.to_nat(cnt) == count : Nat} =
    Equal.trans(Nat, U32.to_nat(cnt), U32.to_nat(U32.from_nat(count)), count,
      Equal.cong(U32, Nat, U32.to_nat, cnt, U32.from_nat(count), hcnt),
      FT.FT.u32_to_nat_from_nat(d, count, hlt, hcd))
  +egn : {Nat.is_ge(U32.to_nat(1), U32.to_nat(cnt)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_ge(U32.to_nat(1), U32.to_nat(cnt)),
      U32.is_ge(1, cnt), True{},
      Equal.sym(Bool, U32.is_ge(1, cnt),
        Nat.is_ge(U32.to_nat(1), U32.to_nat(cnt)),
        FU.FU.u32_is_ge_nat(1, cnt)),
      Equal.sym(Bool, True{}, U32.is_ge(1, cnt), eg1))
  +e1 : {Nat.is_ge(U32.to_nat(1), count) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_ge(U32.to_nat(1), count),
      Nat.is_ge(U32.to_nat(1), U32.to_nat(cnt)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_ge(U32.to_nat(1), z), count,
        U32.to_nat(cnt), Equal.sym(Nat, U32.to_nat(cnt), count, ecn)), egn)
  +e2 : {Nat.is_ge(1n, count) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_ge(1n, count), Nat.is_ge(U32.to_nat(1), count),
      True{},
      Equal.cong(Nat, Bool, z => Nat.is_ge(z, count), 1n, U32.to_nat(1), {==}),
      e1)
  CB.CB.is_le_of_ge(1n, count, e2)

# A false first guard is more than one tuple.
def PS.gt1_of_g1(+d: Nat, +cnt: U32, +count: Nat,
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +eg1: {False{} == U32.is_ge(1, cnt) : Bool}) ->
  {Nat.is_lt(1n, count) == True{} : Bool}:
  +ecn : {U32.to_nat(cnt) == count : Nat} =
    Equal.trans(Nat, U32.to_nat(cnt), U32.to_nat(U32.from_nat(count)), count,
      Equal.cong(U32, Nat, U32.to_nat, cnt, U32.from_nat(count), hcnt),
      FT.FT.u32_to_nat_from_nat(d, count, hlt, hcd))
  +egn : {Nat.is_ge(U32.to_nat(1), U32.to_nat(cnt)) == False{} : Bool} =
    Equal.trans(Bool, Nat.is_ge(U32.to_nat(1), U32.to_nat(cnt)),
      U32.is_ge(1, cnt), False{},
      Equal.sym(Bool, U32.is_ge(1, cnt),
        Nat.is_ge(U32.to_nat(1), U32.to_nat(cnt)),
        FU.FU.u32_is_ge_nat(1, cnt)),
      Equal.sym(Bool, False{}, U32.is_ge(1, cnt), eg1))
  +e1 : {Nat.is_ge(U32.to_nat(1), count) == False{} : Bool} =
    Equal.trans(Bool, Nat.is_ge(U32.to_nat(1), count),
      Nat.is_ge(U32.to_nat(1), U32.to_nat(cnt)), False{},
      Equal.cong(Nat, Bool, z => Nat.is_ge(U32.to_nat(1), z), count,
        U32.to_nat(cnt), Equal.sym(Nat, U32.to_nat(cnt), count, ecn)), egn)
  +e2 : {Nat.is_ge(1n, count) == False{} : Bool} =
    Equal.trans(Bool, Nat.is_ge(1n, count), Nat.is_ge(U32.to_nat(1), count),
      False{},
      Equal.cong(Nat, Bool, z => Nat.is_ge(z, count), 1n, U32.to_nat(1), {==}),
      e1)
  PS.gt1_of_neg(count, e2)

# The whole sort: the first guard picks phase 9 or the loop at slot 1.
def PS.sort3_gen(+d: Nat, a: Array<U32>, +base: U32, +cnt: U32, +count: Nat,
    +x: U32, +m0: EV.EV.Tr, +evm: {EV.EV.view(a) == m0 : EV.EV.Tr},
    +hd: EV.EV.TDepth(d, m0),
    +hcnt: {cnt == U32.from_nat(count) : U32},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hd30: {Nat.is_le(d, 30n) == True{} : Bool},
    +hcd: {Nat.is_lt(count, FT.FT.pow2(d)) == True{} : Bool},
    +hd2: {Nat.is_le(Nat.add(d, 2n), 31n) == True{} : Bool},
    +hbuf: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(base), Nat.mul(count, 3n)), 2n),
            FT.FT.pow2(d)) == True{} : Bool},
    +hzb: {Arr.Arr.u32_zero_from(d, base) == True{} : Bool},
    +hzo: {PS.outside(x, base, count) == True{} : Bool},
    +hzx: {Arr.Arr.u32_zero_from(d, x) == True{} : Bool},
    +hz0: {PS.zfall(d, PS.tris(m0, base, count)) == True{} : Bool},
    +hc31: {U32.is_lt(cnt, 2147483648) == True{} : Bool},
    +g1: Bool, +eg1: {g1 == U32.is_ge(1, cnt) : Bool}) ->
  Sigma<&1, &1, Array<U32>, r =>
    {r == P.sort3(a, base, cnt) : Array<U32>} &
    PS.SrtRes(count, m0, base, x, r)>:
  match g1:
    case True{}:
      +egt : {True{} == U32.is_ge(1, cnt) : Bool} = eg1
      +hle1 : {Nat.is_le(count, 1n) == True{} : Bool} =
        PS.le1_of_g1(d, cnt, count, hcnt, hlt, hcd, egt)
      PS.sort3_one(d, a, base, cnt, count, x, m0, evm, hcnt, hlt, hc31, hle1,
        egt)
    case False{}:
      +egf : {False{} == U32.is_ge(1, cnt) : Bool} = eg1
      +hgt1 : {Nat.is_lt(1n, count) == True{} : Bool} =
        PS.gt1_of_g1(d, cnt, count, hcnt, hlt, hcd, egf)
      PS.sort3_many(d, a, base, cnt, count, x, m0, evm, hd, hcnt, hlt, hd30,
        hcd, hd2, hbuf, hzb, hzo, hzx, hz0, hc31, hgt1, egf)

# The result list is the pure sort of the original list, stated about the
# code's own call.
def PS.sort3_lists(+cnt: U32, +count: Nat, a: Array<U32>, +base: U32,
    +x: U32, +m0: EV.EV.Tr,
    s: Sigma<&1, &1, Array<U32>, r =>
        {r == P.sort3(a, base, cnt) : Array<U32>} &
        PS.SrtRes(count, m0, base, x, r)>) ->
  {PS.tris(EV.EV.view(P.sort3(a, base, cnt)), base, count)
   == PS.isort(PS.tris(m0, base, count)) : +List<PS.Tri>}:
  (r, facts) = s
  (eq, res) = facts
  (etl, ef) = res
  Equal.trans(+List<PS.Tri>,
    PS.tris(EV.EV.view(P.sort3(a, base, cnt)), base, count),
    PS.tris(EV.EV.view(r), base, count), PS.isort(PS.tris(m0, base, count)),
    Equal.cong(Array<U32>, +List<PS.Tri>, z => PS.tris(EV.EV.view(z), base, count),
      P.sort3(a, base, cnt), r, Equal.sym(Array<U32>, r, P.sort3(a, base, cnt), eq)),
    etl)

# The result list is sorted.
def PS.sort3_sorted(+cnt: U32, +count: Nat, a: Array<U32>, +base: U32,
    +x: U32, +m0: EV.EV.Tr,
    s: Sigma<&1, &1, Array<U32>, r =>
        {r == P.sort3(a, base, cnt) : Array<U32>} &
        PS.SrtRes(count, m0, base, x, r)>) ->
  {PS.Sorted(PS.tris(EV.EV.view(P.sort3(a, base, cnt)), base, count))
   == True{} : Bool}:
  +el : {PS.tris(EV.EV.view(P.sort3(a, base, cnt)), base, count)
         == PS.isort(PS.tris(m0, base, count)) : +List<PS.Tri>} =
    PS.sort3_lists(cnt, count, a, base, x, m0, s)
  Equal.trans(Bool,
    PS.Sorted(PS.tris(EV.EV.view(P.sort3(a, base, cnt)), base, count)),
    PS.Sorted(PS.isort(PS.tris(m0, base, count))), True{},
    Equal.cong(+List<PS.Tri>, Bool, z => PS.Sorted(z),
      PS.tris(EV.EV.view(P.sort3(a, base, cnt)), base, count),
      PS.isort(PS.tris(m0, base, count)), el),
    PS.isort_sorted(PS.tris(m0, base, count)))

# The result list is a permutation of the original one: every tuple's count is
# the same.
def PS.sort3_perm(+cnt: U32, +count: Nat, a: Array<U32>, +base: U32,
    +x: U32, +m0: EV.EV.Tr, +y: PS.Tri,
    s: Sigma<&1, &1, Array<U32>, r =>
        {r == P.sort3(a, base, cnt) : Array<U32>} &
        PS.SrtRes(count, m0, base, x, r)>) ->
  {PS.cnt(y, PS.tris(EV.EV.view(P.sort3(a, base, cnt)), base, count))
   == PS.cnt(y, PS.tris(m0, base, count)) : Nat}:
  +el : {PS.tris(EV.EV.view(P.sort3(a, base, cnt)), base, count)
         == PS.isort(PS.tris(m0, base, count)) : +List<PS.Tri>} =
    PS.sort3_lists(cnt, count, a, base, x, m0, s)
  Equal.trans(Nat,
    PS.cnt(y, PS.tris(EV.EV.view(P.sort3(a, base, cnt)), base, count)),
    PS.cnt(y, PS.isort(PS.tris(m0, base, count))),
    PS.cnt(y, PS.tris(m0, base, count)),
    Equal.cong(+List<PS.Tri>, Nat, z => PS.cnt(y, z),
      PS.tris(EV.EV.view(P.sort3(a, base, cnt)), base, count),
      PS.isort(PS.tris(m0, base, count)), el),
    PS.isort_cnt(PS.tris(m0, base, count), y))

# The cells outside the tuple region keep their values.
def PS.sort3_frame(+cnt: U32, +count: Nat, a: Array<U32>, +base: U32,
    +x: U32, +m0: EV.EV.Tr,
    s: Sigma<&1, &1, Array<U32>, r =>
        {r == P.sort3(a, base, cnt) : Array<U32>} &
        PS.SrtRes(count, m0, base, x, r)>) ->
  {EV.EV.vget(EV.EV.view(P.sort3(a, base, cnt)), x) == EV.EV.vget(m0, x)
   : U32}:
  (r, facts) = s
  (eq, res) = facts
  (etl, ef) = res
  Equal.trans(U32, EV.EV.vget(EV.EV.view(P.sort3(a, base, cnt)), x),
    EV.EV.vget(EV.EV.view(r), x), EV.EV.vget(m0, x),
    Equal.cong(Array<U32>, U32, z => EV.EV.vget(EV.EV.view(z), x),
      P.sort3(a, base, cnt), r,
      Equal.sym(Array<U32>, r, P.sort3(a, base, cnt), eq)),
    ef)
