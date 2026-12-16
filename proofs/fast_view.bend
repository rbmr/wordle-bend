# A reusable (Data) view of the search array, and read/write primitives that
# return their result together with its meaning in the view.
#
# Bend arrays are linear: a proof can consume an array once, exactly like the
# code. The search reads and writes one Array<U32> on every step, and its
# invariants need many facts about the same array state. So the invariants
# speak about EV.view(a), a plain tree of U32 that can be used any number of
# times, and every primitive the code calls has a twin here that computes the
# same result from the same array (consuming it once) and also proves what the
# result is in terms of the view.
import Base
import ./array.bend as Arr

type EV.Tr is Data:
  VL{x: U32}
  VN{l: EV.Tr, r: EV.Tr}

def EV.view(a: Array<U32>) -> EV.Tr:
  match a:
    case ALeaf{+x}:
      VL{x}
    case ANode{xs, ys}:
      VN{EV.view(xs), EV.view(ys)}

# Array.size on the view.
def EV.vsize(t: EV.Tr) -> U32:
  match t:
    case VL{x}:
      1
    case VN{l, r}:
      U32.shl(EV.vsize(l))

# Array.get.go on the view.
def EV.vget_go(t: EV.Tr, n: U32, +i: U32, z: Bool) -> U32:
  match t z:
    case VL{+x} _:
      x
    case VN{l, r} True{}:
      +h = U32.shr(n)
      EV.vget_go(l, h, i, U32.is_lt(i, U32.shr(h)))
    case VN{l, r} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      EV.vget_go(r, h, j, U32.is_lt(j, U32.shr(h)))

def EV.vget(+t: EV.Tr, +i: U32) -> U32:
  +n = EV.vsize(t)
  +j = U32.and(i, U32.sub(n, 1))
  EV.vget_go(t, n, j, U32.is_lt(j, U32.shr(n)))

# ---------------------------------------------------------------------------
# Array.size
# ---------------------------------------------------------------------------

def EV.SizeOk(-a: Array<U32>, r: Array<U32> & U32) -> Type:
  {r == Array.size(U32, a) : Array<U32> & U32} &
  {EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == EV.view(a) : EV.Tr} &
  {Arr.Arr.snd(Array<U32>, U32, r) == EV.vsize(EV.view(a)) : U32}

def EV.size_node_go(-xs: Array<U32>, ys: Array<U32>, rx: Array<U32> & U32,
    facts: EV.SizeOk(xs, rx)) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.SizeOk(ANode{xs, ys}, r)>:
  (xs2, +n) = rx
  (e0, f12) = facts
  (e1, e2) = f12
  ((ANode{xs2, ys}, U32.shl(n)),
   (Equal.cong(Array<U32> & U32, Array<U32> & U32,
      q => Array.size.node(U32, ys, q), (xs2, n), Array.size(U32, xs), e0),
    (Equal.cong(EV.Tr, EV.Tr, l => VN{l, EV.view(ys)},
       EV.view(xs2), EV.view(xs), e1),
     Equal.cong(U32, U32, u => U32.shl(u), n, EV.vsize(EV.view(xs)), e2))))

def EV.size_node(-xs: Array<U32>, ys: Array<U32>,
    sub: Sigma<&1, &1, Array<U32> & U32, r => EV.SizeOk(xs, r)>) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.SizeOk(ANode{xs, ys}, r)>:
  (rx, facts) = sub
  EV.size_node_go(xs, ys, rx, facts)

def EV.size_ok(a: Array<U32>) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.SizeOk(a, r)>:
  match a:
    case ALeaf{+x}:
      ((ALeaf{x}, 1), ({==}, ({==}, {==})))
    case ANode{xs, ys}:
      EV.size_node(xs, ys, EV.size_ok(xs))

# ---------------------------------------------------------------------------
# Array.get
# ---------------------------------------------------------------------------

def EV.GoOk(-a: Array<U32>, -n: U32, -i: U32, -z: Bool, r: Array<U32> & U32) -> Type:
  {r == Array.get.go(U32, a, n, i, z) : Array<U32> & U32} &
  {EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == EV.view(a) : EV.Tr} &
  {Arr.Arr.snd(Array<U32>, U32, r) == EV.vget_go(EV.view(a), n, i, z) : U32}

def EV.get_lo(-xs: Array<U32>, ys: Array<U32>, -n: U32, -i: U32,
    rx: Array<U32> & U32,
    facts: EV.GoOk(xs, U32.shr(n), i, U32.is_lt(i, U32.shr(U32.shr(n))), rx)) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.GoOk(ANode{xs, ys}, n, i, True{}, r)>:
  (xs2, +v) = rx
  (e0, f12) = facts
  (e1, e2) = f12
  ((ANode{xs2, ys}, v),
   (Equal.cong(Array<U32> & U32, Array<U32> & U32,
      q => Array.swap.lo(U32, ys, q), (xs2, v),
      Array.get.go(U32, xs, U32.shr(n), i, U32.is_lt(i, U32.shr(U32.shr(n)))), e0),
    (Equal.cong(EV.Tr, EV.Tr, l => VN{l, EV.view(ys)},
       EV.view(xs2), EV.view(xs), e1),
     e2)))

def EV.get_hi(xs: Array<U32>, -ys: Array<U32>, -n: U32, -i: U32,
    ry: Array<U32> & U32,
    facts: EV.GoOk(ys, U32.shr(n), U32.sub(i, U32.shr(n)),
      U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))), ry)) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.GoOk(ANode{xs, ys}, n, i, False{}, r)>:
  (ys2, +v) = ry
  (e0, f12) = facts
  (e1, e2) = f12
  ((ANode{xs, ys2}, v),
   (Equal.cong(Array<U32> & U32, Array<U32> & U32,
      q => Array.swap.hi(U32, xs, q), (ys2, v),
      Array.get.go(U32, ys, U32.shr(n), U32.sub(i, U32.shr(n)),
        U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))), e0),
    (Equal.cong(EV.Tr, EV.Tr, r => VN{EV.view(xs), r},
       EV.view(ys2), EV.view(ys), e1),
     e2)))

def EV.get_lo_s(-xs: Array<U32>, ys: Array<U32>, -n: U32, -i: U32,
    sub: Sigma<&1, &1, Array<U32> & U32, r =>
      EV.GoOk(xs, U32.shr(n), i, U32.is_lt(i, U32.shr(U32.shr(n))), r)>) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.GoOk(ANode{xs, ys}, n, i, True{}, r)>:
  (rx, facts) = sub
  EV.get_lo(xs, ys, n, i, rx, facts)

def EV.get_hi_s(xs: Array<U32>, -ys: Array<U32>, -n: U32, -i: U32,
    sub: Sigma<&1, &1, Array<U32> & U32, r =>
      EV.GoOk(ys, U32.shr(n), U32.sub(i, U32.shr(n)),
        U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))), r)>) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.GoOk(ANode{xs, ys}, n, i, False{}, r)>:
  (ry, facts) = sub
  EV.get_hi(xs, ys, n, i, ry, facts)

def EV.get_go_ok(a: Array<U32>, +n: U32, +i: U32, z: Bool) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.GoOk(a, n, i, z, r)>:
  match a z:
    case ALeaf{+x} _:
      ((ALeaf{x}, x), ({==}, ({==}, {==})))
    case ANode{xs, ys} True{}:
      +h = U32.shr(n)
      EV.get_lo_s(xs, ys, n, i,
        EV.get_go_ok(xs, h, i, U32.is_lt(i, U32.shr(h))))
    case ANode{xs, ys} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      EV.get_hi_s(xs, ys, n, i,
        EV.get_go_ok(ys, h, j, U32.is_lt(j, U32.shr(h))))

def EV.GetOk(-a: Array<U32>, -i: U32, r: Array<U32> & U32) -> Type:
  {r == Array.get(U32, a, i) : Array<U32> & U32} &
  {EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == EV.view(a) : EV.Tr} &
  {Arr.Arr.snd(Array<U32>, U32, r) == EV.vget(EV.view(a), i) : U32}

def EV.vget_at(+t: EV.Tr, +i: U32, +n: U32) -> U32:
  EV.vget_go(t, n, U32.and(i, U32.sub(n, 1)),
    U32.is_lt(U32.and(i, U32.sub(n, 1)), U32.shr(n)))

def EV.get_fin(-a: Array<U32>, -a2: Array<U32>, -i: U32, -n: U32,
    +e0: {(a2, n) == Array.size(U32, a) : Array<U32> & U32},
    +e1: {EV.view(a2) == EV.view(a) : EV.Tr},
    +e2: {n == EV.vsize(EV.view(a)) : U32},
    sub: Sigma<&1, &1, Array<U32> & U32, r =>
      EV.GoOk(a2, n, U32.and(i, U32.sub(n, 1)),
        U32.is_lt(U32.and(i, U32.sub(n, 1)), U32.shr(n)), r)>) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.GetOk(a, i, r)>:
  (r, facts) = sub
  (g0, g12) = facts
  (g1, g2) = g12
  (r,
   (Equal.trans(Array<U32> & U32, r, Array.get.at(U32, i, (a2, n)),
      Array.get(U32, a, i), g0,
      Equal.cong(Array<U32> & U32, Array<U32> & U32,
        q => Array.get.at(U32, i, q), (a2, n), Array.size(U32, a), e0)),
    (Equal.trans(EV.Tr, EV.view(Arr.Arr.fst(Array<U32>, U32, r)), EV.view(a2),
       EV.view(a), g1, e1),
     Equal.trans(U32, Arr.Arr.snd(Array<U32>, U32, r),
       EV.vget_at(EV.view(a2), i, n), EV.vget(EV.view(a), i), g2,
       Equal.trans(U32, EV.vget_at(EV.view(a2), i, n),
         EV.vget_at(EV.view(a), i, n), EV.vget(EV.view(a), i),
         Equal.cong(EV.Tr, U32, t => EV.vget_at(t, i, n),
           EV.view(a2), EV.view(a), e1),
         Equal.cong(U32, U32, m => EV.vget_at(EV.view(a), i, m),
           n, EV.vsize(EV.view(a)), e2))))))

def EV.get_at2(-a: Array<U32>, +i: U32, an: Array<U32> & U32,
    facts: EV.SizeOk(a, an)) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.GetOk(a, i, r)>:
  (a2, +n) = an
  (e0, f12) = facts
  (e1, e2) = f12
  +j = U32.and(i, U32.sub(n, 1))
  EV.get_fin(a, a2, i, n, e0, e1, e2,
    EV.get_go_ok(a2, n, j, U32.is_lt(j, U32.shr(n))))

def EV.get_at(-a: Array<U32>, +i: U32,
    sz: Sigma<&1, &1, Array<U32> & U32, r => EV.SizeOk(a, r)>) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.GetOk(a, i, r)>:
  (an, facts) = sz
  EV.get_at2(a, i, an, facts)

# Read cell i: the result is exactly Array.get(U32, a, i), the array keeps its
# view, and the value is the view's cell i.
def EV.get_ok(a: Array<U32>, +i: U32) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.GetOk(a, i, r)>:
  EV.get_at(a, i, EV.size_ok(a))

# ---------------------------------------------------------------------------
# Array.set
# ---------------------------------------------------------------------------

# Array.swap.go on the view (the new tree).
def EV.vset_go(t: EV.Tr, n: U32, +i: U32, +v: U32, z: Bool) -> EV.Tr:
  match t z:
    case VL{x} _:
      VL{v}
    case VN{l, r} True{}:
      +h = U32.shr(n)
      VN{EV.vset_go(l, h, i, v, U32.is_lt(i, U32.shr(h))), r}
    case VN{l, r} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      VN{l, EV.vset_go(r, h, j, v, U32.is_lt(j, U32.shr(h)))}

def EV.vset_at(+t: EV.Tr, +i: U32, +v: U32, +n: U32) -> EV.Tr:
  EV.vset_go(t, n, U32.and(i, U32.sub(n, 1)), v,
    U32.is_lt(U32.and(i, U32.sub(n, 1)), U32.shr(n)))

def EV.vset(+t: EV.Tr, +i: U32, +v: U32) -> EV.Tr:
  EV.vset_at(t, i, v, EV.vsize(t))

def EV.SwOk(-a: Array<U32>, -n: U32, -i: U32, -v: U32, -z: Bool,
    r: Array<U32> & U32) -> Type:
  {r == Array.swap.go(U32, a, n, i, v, z) : Array<U32> & U32} &
  {EV.view(Arr.Arr.fst(Array<U32>, U32, r)) == EV.vset_go(EV.view(a), n, i, v, z)
   : EV.Tr}

def EV.sw_lo(-xs: Array<U32>, ys: Array<U32>, -n: U32, -i: U32, -v: U32,
    sub: Sigma<&1, &1, Array<U32> & U32, r =>
      EV.SwOk(xs, U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n))), r)>) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.SwOk(ANode{xs, ys}, n, i, v, True{}, r)>:
  (rx, facts) = sub
  (xs2, +old) = rx
  (e0, e1) = facts
  ((ANode{xs2, ys}, old),
   (Equal.cong(Array<U32> & U32, Array<U32> & U32,
      q => Array.swap.lo(U32, ys, q), (xs2, old),
      Array.swap.go(U32, xs, U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n)))),
      e0),
    Equal.cong(EV.Tr, EV.Tr, l => VN{l, EV.view(ys)}, EV.view(xs2),
      EV.vset_go(EV.view(xs), U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n)))),
      e1)))

def EV.sw_hi(xs: Array<U32>, -ys: Array<U32>, -n: U32, -i: U32, -v: U32,
    sub: Sigma<&1, &1, Array<U32> & U32, r =>
      EV.SwOk(ys, U32.shr(n), U32.sub(i, U32.shr(n)), v,
        U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))), r)>) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.SwOk(ANode{xs, ys}, n, i, v, False{}, r)>:
  (ry, facts) = sub
  (ys2, +old) = ry
  (e0, e1) = facts
  ((ANode{xs, ys2}, old),
   (Equal.cong(Array<U32> & U32, Array<U32> & U32,
      q => Array.swap.hi(U32, xs, q), (ys2, old),
      Array.swap.go(U32, ys, U32.shr(n), U32.sub(i, U32.shr(n)), v,
        U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))),
      e0),
    Equal.cong(EV.Tr, EV.Tr, r => VN{EV.view(xs), r}, EV.view(ys2),
      EV.vset_go(EV.view(ys), U32.shr(n), U32.sub(i, U32.shr(n)), v,
        U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))),
      e1)))

def EV.sw_go_ok(a: Array<U32>, +n: U32, +i: U32, +v: U32, z: Bool) ->
  Sigma<&1, &1, Array<U32> & U32, r => EV.SwOk(a, n, i, v, z, r)>:
  match a z:
    case ALeaf{+x} _:
      ((ALeaf{v}, x), ({==}, {==}))
    case ANode{xs, ys} True{}:
      +h = U32.shr(n)
      EV.sw_lo(xs, ys, n, i, v, EV.sw_go_ok(xs, h, i, v, U32.is_lt(i, U32.shr(h))))
    case ANode{xs, ys} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      EV.sw_hi(xs, ys, n, i, v, EV.sw_go_ok(ys, h, j, v, U32.is_lt(j, U32.shr(h))))

def EV.SetOk(-a: Array<U32>, -i: U32, -v: U32, b: Array<U32>) -> Type:
  {b == Array.set(U32, a, i, v) : Array<U32>} &
  {EV.view(b) == EV.vset(EV.view(a), i, v) : EV.Tr}

def EV.set_fin(-a: Array<U32>, -a2: Array<U32>, -i: U32, -v: U32, -n: U32,
    e0: {(a2, n) == Array.size(U32, a) : Array<U32> & U32},
    e1: {EV.view(a2) == EV.view(a) : EV.Tr},
    e2: {n == EV.vsize(EV.view(a)) : U32},
    r: Array<U32> & U32,
    facts: EV.SwOk(a2, n, U32.and(i, U32.sub(n, 1)), v,
      U32.is_lt(U32.and(i, U32.sub(n, 1)), U32.shr(n)), r)) ->
  Sigma<&1, &1, Array<U32>, b => EV.SetOk(a, i, v, b)>:
  (a3, +old) = r
  (g0, g1) = facts
  (a3,
   (Equal.trans(Array<U32>, a3,
      Array.set.fin(U32, Array.swap.at(U32, i, v, (a2, n))),
      Array.set(U32, a, i, v),
      Equal.cong(Array<U32> & U32, Array<U32>, q => Array.set.fin(U32, q),
        (a3, old), Array.swap.at(U32, i, v, (a2, n)), g0),
      Equal.cong(Array<U32> & U32, Array<U32>,
        q => Array.set.fin(U32, Array.swap.at(U32, i, v, q)),
        (a2, n), Array.size(U32, a), e0)),
    Equal.trans(EV.Tr, EV.view(a3), EV.vset_at(EV.view(a2), i, v, n),
      EV.vset(EV.view(a), i, v), g1,
      Equal.trans(EV.Tr, EV.vset_at(EV.view(a2), i, v, n),
        EV.vset_at(EV.view(a), i, v, n), EV.vset(EV.view(a), i, v),
        Equal.cong(EV.Tr, EV.Tr, t => EV.vset_at(t, i, v, n),
          EV.view(a2), EV.view(a), e1),
        Equal.cong(U32, EV.Tr, m => EV.vset_at(EV.view(a), i, v, m),
          n, EV.vsize(EV.view(a)), e2)))))

def EV.set_fin_s(-a: Array<U32>, -a2: Array<U32>, -i: U32, -v: U32, -n: U32,
    e0: {(a2, n) == Array.size(U32, a) : Array<U32> & U32},
    e1: {EV.view(a2) == EV.view(a) : EV.Tr},
    e2: {n == EV.vsize(EV.view(a)) : U32},
    sub: Sigma<&1, &1, Array<U32> & U32, r =>
      EV.SwOk(a2, n, U32.and(i, U32.sub(n, 1)), v,
        U32.is_lt(U32.and(i, U32.sub(n, 1)), U32.shr(n)), r)>) ->
  Sigma<&1, &1, Array<U32>, b => EV.SetOk(a, i, v, b)>:
  (r, facts) = sub
  EV.set_fin(a, a2, i, v, n, e0, e1, e2, r, facts)

def EV.set_at2(-a: Array<U32>, +i: U32, +v: U32, an: Array<U32> & U32,
    facts: EV.SizeOk(a, an)) ->
  Sigma<&1, &1, Array<U32>, b => EV.SetOk(a, i, v, b)>:
  (a2, +n) = an
  (e0, f12) = facts
  (e1, e2) = f12
  +j = U32.and(i, U32.sub(n, 1))
  EV.set_fin_s(a, a2, i, v, n, e0, e1, e2,
    EV.sw_go_ok(a2, n, j, v, U32.is_lt(j, U32.shr(n))))

def EV.set_at(-a: Array<U32>, +i: U32, +v: U32,
    sz: Sigma<&1, &1, Array<U32> & U32, r => EV.SizeOk(a, r)>) ->
  Sigma<&1, &1, Array<U32>, b => EV.SetOk(a, i, v, b)>:
  (an, facts) = sz
  EV.set_at2(a, i, v, an, facts)

# Write v at cell i: the result is exactly Array.set(U32, a, i, v) and its view
# is the view with cell i replaced.
def EV.set_ok(a: Array<U32>, +i: U32, +v: U32) ->
  Sigma<&1, &1, Array<U32>, b => EV.SetOk(a, i, v, b)>:
  EV.set_at(a, i, v, EV.size_ok(a))

# ---------------------------------------------------------------------------
# Read/write laws on the view
# ---------------------------------------------------------------------------
#
# The view is Data, so a proof can rebuild a fresh array from it as often as
# it likes (EV.unview) and use the array laws of array.bend on that array.

def EV.unview(t: EV.Tr) -> Array<U32>:
  match t:
    case VL{+x}:
      ALeaf{x}
    case VN{l, r}:
      ANode{EV.unview(l), EV.unview(r)}

def EV.view_unview(+t: EV.Tr) -> {EV.view(EV.unview(t)) == t : EV.Tr}:
  match t:
    case VL{+x}:
      {==}
    case VN{+l, +r}:
      Equal.trans(EV.Tr, VN{EV.view(EV.unview(l)), EV.view(EV.unview(r))},
        VN{l, EV.view(EV.unview(r))}, VN{l, r},
        Equal.cong(EV.Tr, EV.Tr, x => VN{x, EV.view(EV.unview(r))},
          EV.view(EV.unview(l)), l, EV.view_unview(l)),
        Equal.cong(EV.Tr, EV.Tr, x => VN{l, x},
          EV.view(EV.unview(r)), r, EV.view_unview(r)))

# A view of depth d: a full binary tree with 2^d leaves.
def EV.TDepth(d: Nat, t: EV.Tr) -> Data:
  match d t:
    case 0n VL{_}:
      Unit
    case 1n++p VN{l, r}:
      Arr.Arr.DPair<EV.TDepth(p, l), EV.TDepth(p, r)>
    case _ _:
      Empty

def EV.depth_unview(+d: Nat, +t: EV.Tr, +h: EV.TDepth(d, t)) ->
  Arr.Arr.Depth(U32, d, EV.unview(t)):
  match d t:
    case 0n VL{+x}:
      Unit{}
    case 1n++p VN{+l, +r}:
      Arr.DPair{+hl, +hr} = h
      Arr.DPair{EV.depth_unview(p, l, hl), EV.depth_unview(p, r, hr)}
    case 0n VN{+l, +r}:
      Empty.absurd(Arr.Arr.Depth(U32, 0n, EV.unview(VN{l, r})), h)
    case 1n++p VL{+x}:
      Empty.absurd(Arr.Arr.Depth(U32, 1n+p, EV.unview(VL{x})), h)

def EV.vget_view_go(-a: Array<U32>, -i: U32, r: Array<U32> & U32,
    facts: EV.GetOk(a, i, r)) ->
  {EV.vget(EV.view(a), i) == Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a, i))
   : U32}:
  (g0, g12) = facts
  (g1, g2) = g12
  Equal.trans(U32, EV.vget(EV.view(a), i), Arr.Arr.snd(Array<U32>, U32, r),
    Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a, i)),
    Equal.sym(U32, Arr.Arr.snd(Array<U32>, U32, r), EV.vget(EV.view(a), i), g2),
    Equal.cong(Array<U32> & U32, U32, q => Arr.Arr.snd(Array<U32>, U32, q),
      r, Array.get(U32, a, i), g0))

def EV.vget_view_s(-a: Array<U32>, -i: U32,
    s: Sigma<&1, &1, Array<U32> & U32, r => EV.GetOk(a, i, r)>) ->
  {EV.vget(EV.view(a), i) == Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a, i))
   : U32}:
  (r, facts) = s
  EV.vget_view_go(a, i, r, facts)

# The view's cell i is what Array.get reads.
def EV.vget_view(a: Array<U32>, +i: U32) ->
  {EV.vget(EV.view(a), i) == Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a, i))
   : U32}:
  EV.vget_view_s(a, i, EV.get_ok(a, i))

def EV.vset_view_s(-a: Array<U32>, -i: U32, -v: U32,
    s: Sigma<&1, &1, Array<U32>, b => EV.SetOk(a, i, v, b)>) ->
  {EV.vset(EV.view(a), i, v) == EV.view(Array.set(U32, a, i, v)) : EV.Tr}:
  (b, facts) = s
  (s0, s1) = facts
  Equal.trans(EV.Tr, EV.vset(EV.view(a), i, v), EV.view(b),
    EV.view(Array.set(U32, a, i, v)),
    Equal.sym(EV.Tr, EV.view(b), EV.vset(EV.view(a), i, v), s1),
    Equal.cong(Array<U32>, EV.Tr, x => EV.view(x), b, Array.set(U32, a, i, v), s0))

# Writing to the view is writing to the array.
def EV.vset_view(a: Array<U32>, +i: U32, +v: U32) ->
  {EV.vset(EV.view(a), i, v) == EV.view(Array.set(U32, a, i, v)) : EV.Tr}:
  EV.vset_view_s(a, i, v, EV.set_ok(a, i, v))

# vset then vget at the same cell.
def EV.vget_vset_same(+d: Nat, +t: EV.Tr, +i: U32, +v: U32, +hd: EV.TDepth(d, t)) ->
  {EV.vget(EV.vset(t, i, v), i) == v : U32}:
  +e1 : {EV.vset(t, i, v) == EV.view(Array.set(U32, EV.unview(t), i, v)) : EV.Tr} =
    Equal.trans(EV.Tr, EV.vset(t, i, v), EV.vset(EV.view(EV.unview(t)), i, v),
      EV.view(Array.set(U32, EV.unview(t), i, v)),
      Equal.cong(EV.Tr, EV.Tr, y => EV.vset(y, i, v), t, EV.view(EV.unview(t)),
        Equal.sym(EV.Tr, EV.view(EV.unview(t)), t, EV.view_unview(t))),
      EV.vset_view(EV.unview(t), i, v))
  Equal.trans(U32, EV.vget(EV.vset(t, i, v), i),
    EV.vget(EV.view(Array.set(U32, EV.unview(t), i, v)), i), v,
    Equal.cong(EV.Tr, U32, y => EV.vget(y, i), EV.vset(t, i, v),
      EV.view(Array.set(U32, EV.unview(t), i, v)), e1),
    Equal.trans(U32, EV.vget(EV.view(Array.set(U32, EV.unview(t), i, v)), i),
      Arr.Arr.snd(Array<U32>, U32,
        Array.get(U32, Array.set(U32, EV.unview(t), i, v), i)), v,
      EV.vget_view(Array.set(U32, EV.unview(t), i, v), i),
      Arr.Arr.get_set_same(U32, d, EV.unview(t), i, v,
        EV.depth_unview(d, t, hd))))

def EV.vset_unview(+t: EV.Tr, +i: U32, +v: U32) ->
  {EV.vset(t, i, v) == EV.view(Array.set(U32, EV.unview(t), i, v)) : EV.Tr}:
  Equal.trans(EV.Tr, EV.vset(t, i, v), EV.vset(EV.view(EV.unview(t)), i, v),
    EV.view(Array.set(U32, EV.unview(t), i, v)),
    Equal.cong(EV.Tr, EV.Tr, y => EV.vset(y, i, v), t, EV.view(EV.unview(t)),
      Equal.sym(EV.Tr, EV.view(EV.unview(t)), t, EV.view_unview(t))),
    EV.vset_view(EV.unview(t), i, v))

# vset at i leaves every other in-range cell j as it was.
def EV.vget_vset_diff(+d: Nat, +t: EV.Tr, +i: U32, +j: U32, +v: U32,
    +hd: EV.TDepth(d, t),
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +zi: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +zj: {Arr.Arr.u32_zero_from(d, j) == True{} : Bool},
    +neq: {U32.is_eq(i, j) == False{} : Bool}) ->
  {EV.vget(EV.vset(t, i, v), j) == EV.vget(t, j) : U32}:
  Equal.trans(U32, EV.vget(EV.vset(t, i, v), j),
    EV.vget(EV.view(Array.set(U32, EV.unview(t), i, v)), j), EV.vget(t, j),
    Equal.cong(EV.Tr, U32, y => EV.vget(y, j), EV.vset(t, i, v),
      EV.view(Array.set(U32, EV.unview(t), i, v)), EV.vset_unview(t, i, v)),
    Equal.trans(U32, EV.vget(EV.view(Array.set(U32, EV.unview(t), i, v)), j),
      Arr.Arr.snd(Array<U32>, U32,
        Array.get(U32, Array.set(U32, EV.unview(t), i, v), j)),
      EV.vget(t, j),
      EV.vget_view(Array.set(U32, EV.unview(t), i, v), j),
      Equal.trans(U32,
        Arr.Arr.snd(Array<U32>, U32,
          Array.get(U32, Array.set(U32, EV.unview(t), i, v), j)),
        Arr.Arr.snd(Array<U32>, U32, Array.get(U32, EV.unview(t), j)),
        EV.vget(t, j),
        Arr.Arr.get_set_diff(U32, d, EV.unview(t), i, j, v,
          EV.depth_unview(d, t, hd), hlt, zi, zj, neq),
        Equal.trans(U32,
          Arr.Arr.snd(Array<U32>, U32, Array.get(U32, EV.unview(t), j)),
          EV.vget(EV.view(EV.unview(t)), j), EV.vget(t, j),
          Equal.sym(U32, EV.vget(EV.view(EV.unview(t)), j),
            Arr.Arr.snd(Array<U32>, U32, Array.get(U32, EV.unview(t), j)),
            EV.vget_view(EV.unview(t), j)),
          Equal.cong(EV.Tr, U32, y => EV.vget(y, j), EV.view(EV.unview(t)), t,
            EV.view_unview(t))))))

# A depth fact about an array is one about its view.
def EV.tdepth_view(+d: Nat, a: Array<U32>, +hd: Arr.Arr.Depth(U32, d, a)) ->
  EV.TDepth(d, EV.view(a)):
  match d a:
    case 0n ALeaf{+x}:
      Unit{}
    case 1n++p ANode{xs, ys}:
      Arr.DPair{+hx, +hy} = hd
      Arr.DPair{EV.tdepth_view(p, xs, hx), EV.tdepth_view(p, ys, hy)}
    case 0n ANode{xs, ys}:
      Empty.absurd(EV.TDepth(0n, EV.view(ANode{xs, ys})), hd)
    case 1n++p ALeaf{+x}:
      Empty.absurd(EV.TDepth(1n+p, EV.view(ALeaf{x})), hd)

# Writing keeps the depth.
def EV.tdepth_vset(+d: Nat, +t: EV.Tr, +i: U32, +v: U32, +hd: EV.TDepth(d, t)) ->
  EV.TDepth(d, EV.vset(t, i, v)):
  %Equal.sym(EV.Tr, EV.vset(t, i, v), EV.view(Array.set(U32, EV.unview(t), i, v)),
    EV.vset_unview(t, i, v)) : EV.TDepth(d, _)
  EV.tdepth_view(d, Array.set(U32, EV.unview(t), i, v),
    Arr.Arr.depth_set(U32, d, EV.unview(t), i, v, EV.depth_unview(d, t, hd)))
