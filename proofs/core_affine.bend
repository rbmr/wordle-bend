# Affine array plumbing for the count machine's reads.
#
# `Array.get` returns the array together with the value, and the runtime
# machine threads that pair into the next phase, so a proof about the machine
# needs the *pair* equality `Array.get(a, i) == (a, nth(xs, i))`.  The existing
# `CM.store_read` and `CM.store_fst` prove the two projections separately and
# each consumes an array copy; this file proves the pair directly, so a machine
# step needs one Copy of the array instead of a projection per phase.
#
# `Array<T>` is not `Data`, so an array equality cannot be a copyable `+`.
# The two transports below (`AF.move_pair`, `AF.move_go_idx`,
# `AF.move_go_pair`) take the arrays as *erased* (`-`) parameters: the caller
# keeps them and the equality proof moves a read fact between copies without
# consuming any array.
import Base
import ./core_store.bend as CM
import ./array.bend as Arr
import ./core_list.bend as CS
import ./fast_tbl.bend as FT

# `Array.size(a) = (a, 2^d)` for an array of depth `d`, as a pair.  The two
# projections exist (`Arr.size_fst`, `Arr.size_of_depth`); this is the pair the
# read needs, proved by one induction over the depth.
def AF.size_pair(-T: Data, +d: Nat, a: Array<T>, +hd: Arr.Arr.Depth(T, d, a)) ->
  {Array.size(T, a) == (a, Arr.Arr.pow2_u32(d)) : Array<T> & U32}:
  match d a:
    case 0n ALeaf{x}:
      {==}
    case 1n++p ANode{xs, ys}:
      Arr.DPair{+hdx, +hdy} = hd
      +ih = AF.size_pair(T, p, xs, hdx)
      +e1 = Equal.cong(Array<T> & U32, Array<T> & U32,
        r => Array.size.node(T, ys, r),
        Array.size(T, xs), (xs, Arr.Arr.pow2_u32(p)), ih)
      +e2 = Equal.cong(U32, Array<T> & U32,
        n => (ANode{xs, ys}, n),
        U32.shl(Arr.Arr.pow2_u32(p)), Arr.Arr.pow2_u32(1n+p),
        Arr.Arr.u32_shl_pow2(p))
      Equal.trans(Array<T> & U32,
        Array.size(T, ANode{xs, ys}),
        Array.size.node(T, ys, Array.size(T, xs)),
        (ANode{xs, ys}, Arr.Arr.pow2_u32(1n+p)),
        {==},
        Equal.trans(Array<T> & U32,
          Array.size.node(T, ys, Array.size(T, xs)),
          Array.size.node(T, ys, (xs, Arr.Arr.pow2_u32(p))),
          (ANode{xs, ys}, Arr.Arr.pow2_u32(1n+p)), e1, e2))
    case 0n ANode{xs, ys}:
      Empty.absurd(
        {Array.size(T, ANode{xs, ys}) == (ANode{xs, ys}, Arr.Arr.pow2_u32(0n))
         : Array<T> & U32}, hd)
    case 1n++p ALeaf{x}:
      Empty.absurd(
        {Array.size(T, ALeaf{x}) == (ALeaf{x}, Arr.Arr.pow2_u32(1n+p))
         : Array<T> & U32}, hd)

def AF.get_pair(-T: Data, +d: Nat, a: Array<T>, +i: U32,
    +hd: Arr.Arr.Depth(T, d, a)) ->
  {Array.get(T, a, i)
   == Array.get.go(T, a, Arr.Arr.pow2_u32(d),
        U32.and(i, U32.sub(Arr.Arr.pow2_u32(d), 1)),
        U32.is_lt(U32.and(i, U32.sub(Arr.Arr.pow2_u32(d), 1)),
          U32.shr(Arr.Arr.pow2_u32(d)))) : Array<T> & T}:
  +es = AF.size_pair(T, d, a, hd)
  Equal.cong(Array<T> & U32, Array<T> & T,
    s => Array.get.at(T, i, s),
    Array.size(T, a), (a, Arr.Arr.pow2_u32(d)), es)

def AF.go_arr(-a1: Array<U32>, -a2: Array<U32>, +d: Nat, +i: U32, +z: Bool,
    +e: {a1 == a2 : Array<U32>}) ->
  {Array.get.go(U32, a1, Arr.Arr.pow2_u32(d), i, z)
   == Array.get.go(U32, a2, Arr.Arr.pow2_u32(d), i, z) : Array<U32> & U32}:
  Equal.cong(Array<U32>, Array<U32> & U32,
    arr => Array.get.go(U32, arr, Arr.Arr.pow2_u32(d), i, z), a1, a2, e)

def AF.move_pair(-a1: Array<U32>, -a2: Array<U32>, +i: U32, +j: U32,
    +e: {a1 == a2 : Array<U32>},
    h: {Array.get(U32, a1, i) == (a1, j) : Array<U32> & U32}) ->
  {Array.get(U32, a2, i) == (a2, j) : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32,
    Array.get(U32, a2, i), Array.get(U32, a1, i), (a2, j),
    Equal.sym(Array<U32> & U32, Array.get(U32, a1, i), Array.get(U32, a2, i),
      Equal.cong(Array<U32>, Array<U32> & U32,
        arr => Array.get(U32, arr, i), a1, a2, e)),
    Equal.trans(Array<U32> & U32,
      Array.get(U32, a1, i), (a1, j), (a2, j),
      h,
      Equal.sym(Array<U32> & U32, (a2, j), (a1, j),
        Equal.cong(Array<U32>, Array<U32> & U32, arr => (arr, j), a2, a1,
          Equal.sym(Array<U32>, a1, a2, e)))))

def AF.move_go_idx(-a1: Array<U32>, -a2: Array<U32>, +d: Nat, +m: U32, +i: U32,
    +z1: Bool, +z2: Bool, +e: {a1 == a2 : Array<U32>},
    h: {Array.get.go(U32, a1, Arr.Arr.pow2_u32(d), m, z1)
        == Array.get.go(U32, a1, Arr.Arr.pow2_u32(d), i, z2)
        : Array<U32> & U32}) ->
  {Array.get.go(U32, a2, Arr.Arr.pow2_u32(d), m, z1)
   == Array.get.go(U32, a2, Arr.Arr.pow2_u32(d), i, z2)
   : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32,
    Array.get.go(U32, a2, Arr.Arr.pow2_u32(d), m, z1),
    Array.get.go(U32, a1, Arr.Arr.pow2_u32(d), m, z1),
    Array.get.go(U32, a2, Arr.Arr.pow2_u32(d), i, z2),
    Equal.sym(Array<U32> & U32,
      Array.get.go(U32, a1, Arr.Arr.pow2_u32(d), m, z1),
      Array.get.go(U32, a2, Arr.Arr.pow2_u32(d), m, z1),
      AF.go_arr(a1, a2, d, m, z1, e)),
    Equal.trans(Array<U32> & U32,
      Array.get.go(U32, a1, Arr.Arr.pow2_u32(d), m, z1),
      Array.get.go(U32, a1, Arr.Arr.pow2_u32(d), i, z2),
      Array.get.go(U32, a2, Arr.Arr.pow2_u32(d), i, z2),
      h,
      AF.go_arr(a1, a2, d, i, z2, e)))

def AF.move_go_pair(-a1: Array<U32>, -a2: Array<U32>, +d: Nat, +i: U32,
    +z: Bool, +j: U32, +e: {a1 == a2 : Array<U32>},
    h: {Array.get.go(U32, a1, Arr.Arr.pow2_u32(d), i, z) == (a1, j)
        : Array<U32> & U32}) ->
  {Array.get.go(U32, a2, Arr.Arr.pow2_u32(d), i, z) == (a2, j)
   : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32,
    Array.get.go(U32, a2, Arr.Arr.pow2_u32(d), i, z),
    Array.get.go(U32, a1, Arr.Arr.pow2_u32(d), i, z),
    (a2, j),
    Equal.sym(Array<U32> & U32,
      Array.get.go(U32, a1, Arr.Arr.pow2_u32(d), i, z),
      Array.get.go(U32, a2, Arr.Arr.pow2_u32(d), i, z),
      AF.go_arr(a1, a2, d, i, z, e)),
    Equal.trans(Array<U32> & U32,
      Array.get.go(U32, a1, Arr.Arr.pow2_u32(d), i, z),
      (a1, j),
      (a2, j),
      h,
      Equal.sym(Array<U32> & U32, (a2, j), (a1, j),
        Equal.cong(Array<U32>, Array<U32> & U32, arr => (arr, j), a2, a1,
          Equal.sym(Array<U32>, a1, a2, e)))))

def AF.read_pair_body(+d: Nat, +base: Nat, -a: Array<U32>, +xs: +List<U32>,
    +i: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +zi: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +hs: CM.CM.Store(d, base, a, xs),
    a1: Array<U32>, a2: Array<U32>, a3: Array<U32>, a4: Array<U32>,
    p1: {a1 == a : Array<U32>} & {a2 == a1 : Array<U32>},
    p2: {a3 == a2 : Array<U32>} & {a4 == a3 : Array<U32>}) ->
  {Array.get(U32, a, i)
   == (a, CS.CS.nth(xs, Nat.add(base, U32.to_nat(i)))) : Array<U32> & U32}:
  (+ea1, +ea2) = p1
  (+ea3, +ea4) = p2
  hs1 = CM.CM.store_transport(d, base, a, a1, xs,
    Equal.sym(Array<U32>, a1, a, ea1), hs)
  hd1 = CM.CM.store_depth(d, base, a1, xs, hs1)
  hs4 = CM.CM.store_transport(d, base, a, a4, xs,
    Equal.sym(Array<U32>, a4, a,
      Equal.trans(Array<U32>, a4, a3, a, ea4,
        Equal.trans(Array<U32>, a3, a2, a, ea3,
          Equal.trans(Array<U32>, a2, a1, a, ea2, ea1)))), hs)
  hd2 = Arr.Arr.depth_transport(U32, d, a1, a2, Equal.sym(Array<U32>, a2, a1, ea2), hd1)
  gp2 = AF.get_pair(U32, d, a2, i, hd2)
  +gm3 : {Array.get.go(U32, a3, Arr.Arr.pow2_u32(d),
             U32.and(i, U32.sub(Arr.Arr.pow2_u32(d), 1)),
             U32.is_lt(U32.and(i, U32.sub(Arr.Arr.pow2_u32(d), 1)),
               U32.shr(Arr.Arr.pow2_u32(d))))
          == Array.get.go(U32, a3, Arr.Arr.pow2_u32(d), i,
               U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d)))) : Array<U32> & U32} =
    Equal.cong(U32, Array<U32> & U32,
      m => Array.get.go(U32, a3, Arr.Arr.pow2_u32(d), m,
        U32.is_lt(m, U32.shr(Arr.Arr.pow2_u32(d)))),
      U32.and(i, U32.sub(Arr.Arr.pow2_u32(d), 1)), i,
      Arr.Arr.u32_and_mask(d, i, zi))
  sr4 = CM.CM.store_read_go(d, base, a4, xs, i,
    U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))), {==}, hd, zi, hs4)
  gm2 = AF.move_go_idx(a3, a2, d,
    U32.and(i, U32.sub(Arr.Arr.pow2_u32(d), 1)), i,
    U32.is_lt(U32.and(i, U32.sub(Arr.Arr.pow2_u32(d), 1)),
      U32.shr(Arr.Arr.pow2_u32(d))),
    U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))),
    ea3, gm3)
  sr2 = AF.move_go_pair(a4, a2, d, i,
    U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))),
    CS.CS.nth(xs, Nat.add(base, U32.to_nat(i))),
    Equal.sym(Array<U32>, a2, a4, Equal.trans(Array<U32>, a2, a3, a4, Equal.sym(Array<U32>, a3, a2, ea3), Equal.sym(Array<U32>, a4, a3, ea4))), sr4)
  +chain2 : {Array.get(U32, a2, i)
             == (a2, CS.CS.nth(xs, Nat.add(base, U32.to_nat(i))))
             : Array<U32> & U32} =
    Equal.trans(Array<U32> & U32, Array.get(U32, a2, i),
      Array.get.go(U32, a2, Arr.Arr.pow2_u32(d), i,
        U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d)))),
      (a2, CS.CS.nth(xs, Nat.add(base, U32.to_nat(i)))),
      Equal.trans(Array<U32> & U32, Array.get(U32, a2, i),
        Array.get.go(U32, a2, Arr.Arr.pow2_u32(d),
          U32.and(i, U32.sub(Arr.Arr.pow2_u32(d), 1)),
          U32.is_lt(U32.and(i, U32.sub(Arr.Arr.pow2_u32(d), 1)),
            U32.shr(Arr.Arr.pow2_u32(d)))),
        Array.get.go(U32, a2, Arr.Arr.pow2_u32(d), i,
          U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d)))),
        gp2, gm2),
      sr2)
  AF.move_pair(a2, a, i, CS.CS.nth(xs, Nat.add(base, U32.to_nat(i))),
    Equal.trans(Array<U32>, a2, a1, a, ea2, ea1), chain2)

def AF.read_pair_u(+d: Nat, +base: Nat, -a: Array<U32>, +xs: +List<U32>,
    +i: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +zi: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +hs: CM.CM.Store(d, base, a, xs),
    dp: &a1: Array<U32> -> &a2: Array<U32> -> &a3: Array<U32> ->
        &a4: Array<U32> ->
        ({a1 == a : Array<U32>} & {a2 == a1 : Array<U32>})
        & ({a3 == a2 : Array<U32>} & {a4 == a3 : Array<U32>})) ->
  {Array.get(U32, a, i)
   == (a, CS.CS.nth(xs, Nat.add(base, U32.to_nat(i)))) : Array<U32> & U32}:
  (a1, r1) = dp
  (a2, r2) = r1
  (a3, r3) = r2
  (a4, px) = r3
  (p1, p2) = px
  AF.read_pair_body(d, base, a, xs, i, hd, zi, hs, a1, a2, a3, a4, p1, p2)

# Rewrite the ghost index of a proven pair read.  The array is erased, so this
# moves the value-level index equation `to_nat(from_nat k) = k` (or any other)
# without a second array consumption.
def AF.reindex(-a: Array<U32>, +i: U32, +base: Nat, +m: Nat, +k: Nat,
    +xs: +List<U32>, +e: {m == k : Nat},
    h: {Array.get(U32, a, i) == (a, CS.CS.nth(xs, Nat.add(base, m)))
        : Array<U32> & U32}) ->
  {Array.get(U32, a, i) == (a, CS.CS.nth(xs, Nat.add(base, k)))
   : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32,
    Array.get(U32, a, i),
    (a, CS.CS.nth(xs, Nat.add(base, m))),
    (a, CS.CS.nth(xs, Nat.add(base, k))),
    h,
    Equal.cong(Nat, Array<U32> & U32,
      z => (a, CS.CS.nth(xs, Nat.add(base, z))), m, k, e))

# The `from_nat k` read the machine's count-cell step uses.
def AF.read_pair(+d: Nat, +base: Nat, -a: Array<U32>, +xs: +List<U32>,
    +k: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk: {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool},
    +hs: CM.CM.Store(d, base, a, xs),
    dp: &a1: Array<U32> -> &a2: Array<U32> -> &a3: Array<U32> ->
        &a4: Array<U32> ->
        ({a1 == a : Array<U32>} & {a2 == a1 : Array<U32>})
        & ({a3 == a2 : Array<U32>} & {a4 == a3 : Array<U32>})) ->
  {Array.get(U32, a, U32.from_nat(k))
   == (a, CS.CS.nth(xs, Nat.add(base, k))) : Array<U32> & U32}:
  +hraw = AF.read_pair_u(d, base, a, xs, U32.from_nat(k), hd,
    FT.FT.u32_zero_from_from_nat(d, k, hd, hk), hs, dp)
  AF.reindex(a, U32.from_nat(k), base,
    U32.to_nat(U32.from_nat(k)), k, xs,
    FT.FT.u32_to_nat_from_nat(d, k, hd, hk), hraw)

# Replace the read value by any propositionally equal term.  The array is
# erased, so this is free for the caller.
def AF.revalue(-a: Array<U32>, +i: U32, +v: U32, +w: U32,
    +e: {v == w : U32},
    h: {Array.get(U32, a, i) == (a, v) : Array<U32> & U32}) ->
  {Array.get(U32, a, i) == (a, w) : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32, Array.get(U32, a, i), (a, v), (a, w), h,
    Equal.cong(U32, Array<U32> & U32, z => (a, z), v, w, e))
