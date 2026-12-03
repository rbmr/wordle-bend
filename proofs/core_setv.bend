# A write that returns both the new array and its model.
#
# `CW.store_set` proves the model `Store(d,0,Array.set(a,i,v),xs')` but consumes
# `a`; because `Array` is affine, the caller cannot also name the new array as a
# value.  Threading a live array through the count machine's phase 3 therefore
# needs one operation that produces the new array *and* the model.  `Array.swap.go`
# is exactly such an operation at the value level, so the lemma below mirrors it
# and returns the whole pair `q = swap.go(a,n,i,v,z)` inside an `Exists` whose
# second component is the `Store` of `fst q` and the equation `q` is that swap.
#
# The `Exists` carrier is a pair type, not `Array`: an `Array` is not `Data`, but
# `Sigma`/`Exists` is defined over any `Kind`, so a dependent pair with an array
# (or pair) as its first component is constructible.  The family is
#   q => Store(d, base, fst q, set(xs, base+|i|, v)) & {q == swap.go(a,n,i,v,z)}.
# No array equality is reused: each recursive step only uses the child's pair
# equation once, in one `Equal.cong` at the parent.
import Base
import ./array.bend as Arr
import ./fast_tbl.bend as FT
import ./nat.bend as NatProof
import ./core_list.bend as CS
import ./core_store.bend as CM
import ./core_write.bend as CW
import ./core_nat.bend as CN

# The same "return the array" trick for a write *outside* a subtree's range:
# `CW.store_before`/`store_after` consume the array, so the untouched child of a
# recursive write needs its value back.  `beforev` mirrors `store_before` and
# returns `(b, Store(b), b == a)`; `afterv` mirrors `store_after`.
#
# What remains for the write-that-returns-its-array (`swapv`): the touched child
# is fine (its recursive result carries the child value and its model), but the
# parent's value equation `b == Array.set(a,i,v)` needs the *original* untouched
# child `y` on the right-hand side while the model needs a `Store(y, set(xs,w,v))`
# which `store_before` only produces by consuming `y`.  `beforev` returns a
# duplicate `y3` and `{y3 == y}`, so the value uses `y3`; the remaining equation
# `{ANode{bchild,y3} == Array.set(ANode{x,y},...)}` then needs `{y3 == y}`, but
# the same leg was already spent transporting the untouched Store to `y3`.  The
# smallest shape of that subproblem is
#   def bad(a: Array<U32>, +e: {a == b : Array<U32>}) -> Unit:
#     +e1 = e          # rejected: an Array equality is not Data
#     +e2 = e
# i.e. one array equality cannot be used twice, and the affine pair/dup tree has
# no spare leg for both the model transport and the value equation.  A complete
# `swapv` therefore needs either a dependent eliminator for `Array.swap.lo/hi`
# that keeps the untouched child's *value* and its *model* in one pass, or a
# Store predicate whose model update below the touched child is expressed as a
# suffix equality (so `store_before` is not needed at all).  Neither is assumed
# here; only the two `before/after` half-lemmas are claimed.
def W.beforev_node(+p: Nat, +base: Nat, -x: Array<U32>, -y: Array<U32>,
    +xs: +List<U32>, +w: Nat, +v: U32,
    r1: Exists(Array<U32>, b =>
      CM.CM.Store(p, base, b, CS.CS.set(xs, w, v)) & {b == x : Array<U32>}),
    r2: Exists(Array<U32>, b =>
      CM.CM.Store(p, Nat.add(base, FT.FT.pow2(p)), b, CS.CS.set(xs, w, v))
      & {b == y : Array<U32>})) ->
  Exists(Array<U32>, b =>
    CM.CM.Store(1n+p, base, b, CS.CS.set(xs, w, v))
    & {b == ANode{x, y} : Array<U32>}):
  (x2, h1) = r1
  (hx2, eqx) = h1
  (y2, h2) = r2
  (hy2, eqy) = h2
  +hp : CM.CM.Store(1n+p, base, ANode{x2, y2}, CS.CS.set(xs, w, v)) =
    Arr.DPair{hx2, hy2}
  +eq : {ANode{x2, y2} == ANode{x, y} : Array<U32>} =
    Equal.trans(Array<U32>, ANode{x2, y2}, ANode{x, y2}, ANode{x, y},
      Equal.cong(Array<U32>, Array<U32>, l => ANode{l, y2}, x2, x, eqx),
      Equal.cong(Array<U32>, Array<U32>, r => ANode{x, r}, y2, y, eqy))
  Tuple{ANode{x2, y2}, (hp, eq)}

def W.beforev(+d: Nat, +base: Nat, a: Array<U32>, +xs: +List<U32>,
    +w: Nat, +v: U32,
    +h: {Nat.is_lt(w, base) == True{} : Bool},
    +hs: CM.CM.Store(d, base, a, xs)) ->
  Exists(Array<U32>, b =>
    CM.CM.Store(d, base, b, CS.CS.set(xs, w, v))
    & {b == a : Array<U32>}):
  match d:
    case 0n:
      match a:
        case ALeaf{+x}:
          +hne : {Nat.is_eq(w, base) == False{} : Bool} =
            CN.core_nat_eq_false_of_lt(w, base, h)
          +hp : CM.CM.Store(0n, base, ALeaf{x}, CS.CS.set(xs, w, v)) =
            Equal.trans(U32, x, CS.CS.nth(xs, base),
              CS.CS.nth(CS.CS.set(xs, w, v), base), hs,
              Equal.sym(U32, CS.CS.nth(CS.CS.set(xs, w, v), base),
                CS.CS.nth(xs, base),
                CS.CS.nth_set_diff(xs, w, base, v, hne)))
          Tuple{ALeaf{x}, (hp, {==})}
        case ANode{x, y}:
          Empty.absurd(
            Exists(Array<U32>, b => CM.CM.Store(0n, base, b,
              CS.CS.set(xs, w, v)) & {b == ANode{x, y} : Array<U32>}), hs)
    case 1n+p:
      match a:
        case ALeaf{x}:
          Empty.absurd(
            Exists(Array<U32>, b => CM.CM.Store(1n+p, base, b,
              CS.CS.set(xs, w, v)) & {b == ALeaf{x} : Array<U32>}), hs)
        case ANode{x, y}:
          Arr.DPair{+hx, +hy} = hs
          +hb : {Nat.is_lt(w, Nat.add(base, FT.FT.pow2(p))) == True{} : Bool} =
            NatProof.Nat.is_lt_le_trans(w, base, Nat.add(base, FT.FT.pow2(p)),
              h, CW.CW.le_add_r(base, FT.FT.pow2(p)))
          W.beforev_node(p, base, x, y, xs, w, v,
            W.beforev(p, base, x, xs, w, v, h, hx),
            W.beforev(p, Nat.add(base, FT.FT.pow2(p)), y, xs, w, v, hb, hy))

def W.afterv_node(+p: Nat, +base: Nat, -x: Array<U32>, -y: Array<U32>,
    +xs: +List<U32>, +w: Nat, +v: U32,
    r1: Exists(Array<U32>, b =>
      CM.CM.Store(p, base, b, CS.CS.set(xs, w, v)) & {b == x : Array<U32>}),
    r2: Exists(Array<U32>, b =>
      CM.CM.Store(p, Nat.add(base, FT.FT.pow2(p)), b, CS.CS.set(xs, w, v))
      & {b == y : Array<U32>})) ->
  Exists(Array<U32>, b =>
    CM.CM.Store(1n+p, base, b, CS.CS.set(xs, w, v))
    & {b == ANode{x, y} : Array<U32>}):
  (x2, h1) = r1
  (hx2, eqx) = h1
  (y2, h2) = r2
  (hy2, eqy) = h2
  +hp : CM.CM.Store(1n+p, base, ANode{x2, y2}, CS.CS.set(xs, w, v)) =
    Arr.DPair{hx2, hy2}
  +eq : {ANode{x2, y2} == ANode{x, y} : Array<U32>} =
    Equal.trans(Array<U32>, ANode{x2, y2}, ANode{x, y2}, ANode{x, y},
      Equal.cong(Array<U32>, Array<U32>, l => ANode{l, y2}, x2, x, eqx),
      Equal.cong(Array<U32>, Array<U32>, r => ANode{x, r}, y2, y, eqy))
  Tuple{ANode{x2, y2}, (hp, eq)}

def W.afterv(+d: Nat, +base: Nat, a: Array<U32>, +xs: +List<U32>,
    +w: Nat, +v: U32,
    +h: {Nat.is_le(Nat.add(base, FT.FT.pow2(d)), w) == True{} : Bool},
    +hs: CM.CM.Store(d, base, a, xs)) ->
  Exists(Array<U32>, b =>
    CM.CM.Store(d, base, b, CS.CS.set(xs, w, v))
    & {b == a : Array<U32>}):
  match d:
    case 0n:
      match a:
        case ALeaf{+x}:
          +hlt : {Nat.is_lt(base, w) == True{} : Bool} =
            CN.core_nat_lt_of_le_succ(base, w,
              Equal.trans(Bool, Nat.is_le(1n+base, w),
                Nat.is_le(Nat.add(base, 1n), w), True{},
                Equal.cong(Nat, Bool, z => Nat.is_le(z, w),
                  1n+base, Nat.add(base, 1n),
                  Equal.sym(Nat, Nat.add(base, 1n), 1n+base,
                    NatProof.NatPrf.add_comm(base, 1n))),
                h))
          +hne : {Nat.is_eq(w, base) == False{} : Bool} =
            CN.core_nat_eq_false_sym(base, w,
              CN.core_nat_eq_false_of_lt(base, w, hlt))
          +hp : CM.CM.Store(0n, base, ALeaf{x}, CS.CS.set(xs, w, v)) =
            Equal.trans(U32, x, CS.CS.nth(xs, base),
              CS.CS.nth(CS.CS.set(xs, w, v), base), hs,
              Equal.sym(U32, CS.CS.nth(CS.CS.set(xs, w, v), base),
                CS.CS.nth(xs, base),
                CS.CS.nth_set_diff(xs, w, base, v, hne)))
          Tuple{ALeaf{x}, (hp, {==})}
        case ANode{x, y}:
          Empty.absurd(
            Exists(Array<U32>, b => CM.CM.Store(0n, base, b,
              CS.CS.set(xs, w, v)) & {b == ANode{x, y} : Array<U32>}), hs)
    case 1n+p:
      match a:
        case ALeaf{x}:
          Empty.absurd(
            Exists(Array<U32>, b => CM.CM.Store(1n+p, base, b,
              CS.CS.set(xs, w, v)) & {b == ALeaf{x} : Array<U32>}), hs)
        case ANode{x, y}:
          Arr.DPair{+hx, +hy} = hs
          +hge : {Nat.is_le(Nat.add(Nat.add(base, FT.FT.pow2(p)),
                       FT.FT.pow2(p)), w) == True{} : Bool} =
            Equal.trans(Bool,
              Nat.is_le(Nat.add(Nat.add(base, FT.FT.pow2(p)), FT.FT.pow2(p)),
                w),
              Nat.is_le(Nat.add(base, Nat.add(FT.FT.pow2(p), FT.FT.pow2(p))),
                w),
              True{},
              Equal.cong(Nat, Bool, z => Nat.is_le(z, w),
                Nat.add(Nat.add(base, FT.FT.pow2(p)), FT.FT.pow2(p)),
                Nat.add(base, Nat.add(FT.FT.pow2(p), FT.FT.pow2(p))),
                NatProof.NatPrf.add_assoc(base, FT.FT.pow2(p),
                  FT.FT.pow2(p))),
              h)
          W.afterv_node(p, base, x, y, xs, w, v,
            W.afterv(p, base, x, xs, w, v,
              NatProof.Nat.is_le_trans(Nat.add(base, FT.FT.pow2(p)),
                Nat.add(Nat.add(base, FT.FT.pow2(p)), FT.FT.pow2(p)), w,
                CW.CW.le_add_r(Nat.add(base, FT.FT.pow2(p)), FT.FT.pow2(p)), hge),
              hx),
            W.afterv(p, Nat.add(base, FT.FT.pow2(p)), y, xs, w, v, hge, hy))
