# The write that returns its array.
#
# `CW.store_swap_go` proves the cell model of `fst(Array.swap.go(...))` but only
# returns the model, because `Array` is affine: consuming it to match the tree
# leaves the caller without the new array value.  The count machine's hot loop
# needs both -- the store model to read the next cells, and the new array as the
# live value the next step threads -- and an Array equality cannot be copied, so
# a separate equality between a rebuilt value and the machine term cannot serve
# both.  This file mirrors `store_swap_go` and returns the new pair `q` *and* its
# model, with the value equation `q == Array.swap.go(...)` proved by construction
# at each node.  The untouched child is duplicated: one copy is the value in the
# rebuilt node, the other is consumed by `store_before`/`store_after`.  The two
# copies' equalities are therefore used once each (one for the value equation,
# one for the model), which is exactly what an affine array allows.
import Base
import ./array.bend as Arr
import ./fast_tbl.bend as FT
import ./nat.bend as NatProof
import ./core_list.bend as CS
import ./core_store.bend as CM
import ./core_write.bend as CW
import ./core_nat.bend as CN
import ./core_setv.bend as WX
import ./core_cells.bend as CC

# A write into the left child.  `r` is the recursive result for `x`:
# `q` is the new child pair, its model is over `fst q`, and `heq` says `q` is the
# recursive swap.  The untouched `y` is duplicated (one copy in the node, one
# consumed by `store_before`).
def X.swapv_lo_node(+p: Nat, +base: Nat, -x: Array<U32>, -y: Array<U32>,
    +xs: +List<U32>, +n: U32, +i: U32, +v: U32,
    +hy: CM.CM.Store(p, Nat.add(base, FT.FT.pow2(p)), y, xs),
    +hw: {Nat.is_lt(Nat.add(base, U32.to_nat(i)),
            Nat.add(base, FT.FT.pow2(p))) == True{} : Bool},
    r: Exists(Array<U32> & U32, q =>
      CM.CM.Store(p, base, Arr.Arr.fst(Array<U32>, U32, q),
        CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v))
      & {q == Array.swap.go(U32, x, U32.shr(n), i, v,
             U32.is_lt(i, U32.shr(U32.shr(n)))) : Array<U32> & U32}),
    r2: Exists(Array<U32>, b =>
      CM.CM.Store(p, Nat.add(base, FT.FT.pow2(p)), b,
        CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v))
      & {b == y : Array<U32>})) ->
  Exists(Array<U32> & U32, q =>
    CM.CM.Store(1n+p, base, Arr.Arr.fst(Array<U32>, U32, q),
      CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v))
    & {q == Array.swap.go(U32, ANode{x, y}, n, i, v, True{})
       : Array<U32> & U32}):
  ((qa, qb), rest) = r
  (hstore, heq) = rest
  (y2, r2b) = r2
  (hy2, ey2) = r2b
  +hp : CM.CM.Store(1n+p, base, ANode{qa, y2},
          CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v)) =
    Arr.DPair{hstore, hy2}
  +eq : {Array.swap.lo(U32, y2, (qa, qb))
         == Array.swap.go(U32, ANode{x, y}, n, i, v, True{})
         : Array<U32> & U32} =
    Equal.trans(Array<U32> & U32,
      Array.swap.lo(U32, y2, (qa, qb)),
      Array.swap.lo(U32, y, (qa, qb)),
      Array.swap.go(U32, ANode{x, y}, n, i, v, True{}),
      Equal.cong(Array<U32>, Array<U32> & U32,
        z2 => Array.swap.lo(U32, z2, (qa, qb)), y2, y, ey2),
      Equal.trans(Array<U32> & U32,
        Array.swap.lo(U32, y, (qa, qb)),
        Array.swap.lo(U32, y,
          Array.swap.go(U32, x, U32.shr(n), i, v,
            U32.is_lt(i, U32.shr(U32.shr(n))))),
        Array.swap.go(U32, ANode{x, y}, n, i, v, True{}),
        Equal.cong(Array<U32> & U32, Array<U32> & U32,
          z2 => Array.swap.lo(U32, y, z2), (qa, qb),
          Array.swap.go(U32, x, U32.shr(n), i, v,
            U32.is_lt(i, U32.shr(U32.shr(n)))), heq),
        {==}))
  Tuple{Array.swap.lo(U32, y2, (qa, qb)), (hp, eq)}

def X.swapv_hi_node(+p: Nat, +base: Nat, -x: Array<U32>, -y: Array<U32>,
    +xs: +List<U32>, +n: U32, +i: U32, +ip: U32, +v: U32,
    +hx: CM.CM.Store(p, base, x, xs),
    +hw: {Nat.is_le(Nat.add(base, FT.FT.pow2(p)),
            Nat.add(base, U32.to_nat(i))) == True{} : Bool},
    +eidx: {Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip))
            == Nat.add(base, U32.to_nat(i)) : Nat},
    +eshr: {U32.shr(n) == Arr.Arr.pow2_u32(p) : U32},
    +eip: {U32.sub(i, Arr.Arr.pow2_u32(p)) == ip : U32},
    r: Exists(Array<U32> & U32, q =>
      CM.CM.Store(p, Nat.add(base, FT.FT.pow2(p)),
        Arr.Arr.fst(Array<U32>, U32, q),
        CS.CS.set(xs, Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip)), v))
      & {q == Array.swap.go(U32, y, U32.shr(n), ip, v,
             U32.is_lt(ip, U32.shr(U32.shr(n)))) : Array<U32> & U32}),
    r2: Exists(Array<U32>, b =>
      CM.CM.Store(p, base, b, CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v))
      & {b == x : Array<U32>})) ->
  Exists(Array<U32> & U32, q =>
    CM.CM.Store(1n+p, base, Arr.Arr.fst(Array<U32>, U32, q),
      CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v))
    & {q == Array.swap.go(U32, ANode{x, y}, n, i, v, False{})
       : Array<U32> & U32}):
  ((qa, qb), rest) = r
  (hstore0, heq) = rest
  (x2, r2b) = r2
  (hx2, ex2) = r2b
  +esetidx : {CS.CS.set(xs, Nat.add(Nat.add(base, FT.FT.pow2(p)),
      U32.to_nat(ip)), v)
    == CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v) : +List<U32>} =
    Equal.cong(Nat, +List<U32>, z2 => CS.CS.set(xs, z2, v),
      Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip)),
      Nat.add(base, U32.to_nat(i)), eidx)
  +esubshr : {U32.sub(i, U32.shr(n)) == U32.sub(i, Arr.Arr.pow2_u32(p))
              : U32} =
    Equal.cong(U32, U32, z2 => U32.sub(i, z2), U32.shr(n),
      Arr.Arr.pow2_u32(p), eshr)
  +eips : {U32.sub(i, U32.shr(n)) == ip : U32} =
    Equal.trans(U32, U32.sub(i, U32.shr(n)),
      U32.sub(i, Arr.Arr.pow2_u32(p)), ip, esubshr, eip)
  +hstore : CM.CM.Store(p, Nat.add(base, FT.FT.pow2(p)), qa,
      CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v)) =
    CW.CW.store_ghost(p, Nat.add(base, FT.FT.pow2(p)), qa,
      CS.CS.set(xs, Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip)), v),
      CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v), esetidx, hstore0)
  +hp : CM.CM.Store(1n+p, base, ANode{x2, qa},
          CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v)) =
    Arr.DPair{hx2, hstore}
  +eq : {Array.swap.hi(U32, x2, (qa, qb))
         == Array.swap.go(U32, ANode{x, y}, n, i, v, False{})
         : Array<U32> & U32} =
    Equal.trans(Array<U32> & U32,
      Array.swap.hi(U32, x2, (qa, qb)),
      Array.swap.hi(U32, x, (qa, qb)),
      Array.swap.go(U32, ANode{x, y}, n, i, v, False{}),
      Equal.cong(Array<U32>, Array<U32> & U32,
        z2 => Array.swap.hi(U32, z2, (qa, qb)), x2, x, ex2),
      Equal.trans(Array<U32> & U32,
        Array.swap.hi(U32, x, (qa, qb)),
        Array.swap.hi(U32, x,
          Array.swap.go(U32, y, U32.shr(n), ip, v,
            U32.is_lt(ip, U32.shr(U32.shr(n))))),
        Array.swap.go(U32, ANode{x, y}, n, i, v, False{}),
        Equal.cong(Array<U32> & U32, Array<U32> & U32,
          z2 => Array.swap.hi(U32, x, z2), (qa, qb),
          Array.swap.go(U32, y, U32.shr(n), ip, v,
            U32.is_lt(ip, U32.shr(U32.shr(n)))), heq),
        Equal.cong(U32, Array<U32> & U32,
          z2 => Array.swap.hi(U32, x, Array.swap.go(U32, y, U32.shr(n), z2, v,
            U32.is_lt(z2, U32.shr(U32.shr(n))))),
          ip, U32.sub(i, U32.shr(n)),
          Equal.sym(U32, U32.sub(i, U32.shr(n)), ip, eips))))
  Tuple{Array.swap.hi(U32, x2, (qa, qb)), (hp, eq)}

def X.swapv(+d: Nat, +base: Nat, a: Array<U32>, +xs: +List<U32>,
    +n: U32, +i: U32, +v: U32, z: Bool,
    +en: {n == Arr.Arr.pow2_u32(d) : U32},
    +ez: {z == U32.is_lt(i, U32.shr(n)) : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +zi: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +hs: CM.CM.Store(d, base, a, xs),
    +hlen: {Nat.is_le(Nat.add(base, FT.FT.pow2(d)), CS.CS.len(xs))
            == True{} : Bool}) ->
  Exists(Array<U32> & U32, q =>
    CM.CM.Store(d, base, Arr.Arr.fst(Array<U32>, U32, q),
      CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v))
    & {q == Array.swap.go(U32, a, n, i, v, z) : Array<U32> & U32}):
  match d:
    case 0n:
      match a:
        case ALeaf{x}:
          +ei0 : {i == 0 : U32} = Arr.Arr.u32_eq_zero(i, zi)
          +etn : {U32.to_nat(i) == 0n : Nat} =
            Equal.cong(U32, Nat, U32.to_nat, i, 0, ei0)
          +eidx : {Nat.add(base, U32.to_nat(i)) == base : Nat} =
            Equal.trans(Nat, Nat.add(base, U32.to_nat(i)), Nat.add(base, 0n),
              base,
              Equal.cong(Nat, Nat, z2 => Nat.add(base, z2), U32.to_nat(i), 0n,
                etn),
              NatProof.NatPrf.add_zero(base))
          +hs1 : {Nat.is_le(1n+base, CS.CS.len(xs)) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_le(1n+base, CS.CS.len(xs)),
              Nat.is_le(Nat.add(base, 1n), CS.CS.len(xs)), True{},
              Equal.cong(Nat, Bool, z2 => Nat.is_le(z2, CS.CS.len(xs)),
                1n+base, Nat.add(base, 1n),
                Equal.sym(Nat, Nat.add(base, 1n), 1n+base,
                  NatProof.NatPrf.add_comm(base, 1n))),
              hlen)
          +hblt : {Nat.is_lt(base, CS.CS.len(xs)) == True{} : Bool} =
            CN.core_nat_lt_of_le_succ(base, CS.CS.len(xs), hs1)
          +hset : {CS.CS.nth(CS.CS.set(xs, base, v), base) == v : U32} =
            CS.CS.nth_set_same(xs, base, v, hblt)
          +eset : {CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v)
                   == CS.CS.set(xs, base, v) : +List<U32>} =
            Equal.cong(Nat, +List<U32>, z2 => CS.CS.set(xs, z2, v),
              Nat.add(base, U32.to_nat(i)), base, eidx)
          +hset2 : {CS.CS.nth(CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v),
                     base) == v : U32} =
            Equal.trans(U32,
              CS.CS.nth(CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v), base),
              CS.CS.nth(CS.CS.set(xs, base, v), base),
              v,
              Equal.cong(+List<U32>, U32, l => CS.CS.nth(l, base),
                CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v),
                CS.CS.set(xs, base, v), eset),
              hset)
          +hstore : CM.CM.Store(0n, base, ALeaf{v},
              CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v)) =
            Equal.sym(U32, CS.CS.nth(CS.CS.set(xs,
              Nat.add(base, U32.to_nat(i)), v), base), v, hset2)
          Tuple{(ALeaf{v}, x), (hstore, {==})}
        case ANode{x2, y2}:
          Empty.absurd(
            Exists(Array<U32> & U32, q =>
              CM.CM.Store(0n, base, Arr.Arr.fst(Array<U32>, U32, q),
                CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v))
              & {q == Array.swap.go(U32, ANode{x2, y2}, n, i, v, z)
                  : Array<U32> & U32}), hs)
    case 1n++p:
      match a:
        case ALeaf{x}:
          Empty.absurd(
            Exists(Array<U32> & U32, q =>
              CM.CM.Store(1n+p, base, Arr.Arr.fst(Array<U32>, U32, q),
                CS.CS.set(xs, Nat.add(base, U32.to_nat(i)), v))
              & {q == Array.swap.go(U32, ALeaf{x}, n, i, v, z)
                  : Array<U32> & U32}), hs)
        case ANode{x, y}:
          match z:
            case True{}:
              Arr.DPair{+hx, +hy} = hs
              +plt : {Nat.is_lt(p, 32n) == True{} : Bool} =
                NatProof.Nat.is_le_lt_trans(p, 1n+p, 32n,
                  NatProof.Nat.is_le_of_lt(p, 1n+p,
                    NatProof.Nat.is_lt_succ_self(p)), hlt)
              +eshr : {U32.shr(n) == Arr.Arr.pow2_u32(p) : U32} =
                Equal.trans(U32, U32.shr(n),
                  U32.shr(Arr.Arr.pow2_u32(1n+p)), Arr.Arr.pow2_u32(p),
                  Equal.cong(U32, U32, z2 => U32.shr(z2), n,
                    Arr.Arr.pow2_u32(1n+p), en),
                  Arr.Arr.u32_shr_pow2(p, hlt))
              +ilt : {U32.is_lt(i, Arr.Arr.pow2_u32(p)) == True{} : Bool} =
                Equal.trans(Bool, U32.is_lt(i, Arr.Arr.pow2_u32(p)),
                  U32.is_lt(i, U32.shr(n)), True{},
                  Equal.cong(U32, Bool, z2 => U32.is_lt(i, z2),
                    Arr.Arr.pow2_u32(p), U32.shr(n),
                    Equal.sym(U32, U32.shr(n), Arr.Arr.pow2_u32(p), eshr)),
                  Equal.sym(Bool, True{}, U32.is_lt(i, U32.shr(n)), ez))
              +zip : {Arr.Arr.u32_zero_from(p, i) == True{} : Bool} =
                Arr.Arr.u32_zero_from_lt(p, i, zi, plt, ilt)
              +hinat : {Nat.is_lt(U32.to_nat(i), FT.FT.pow2(p))
                        == True{} : Bool} =
                FT.FT.u32_to_nat_zero_from(p, i, zip)
              +hw : {Nat.is_lt(Nat.add(base, U32.to_nat(i)),
                       Nat.add(base, FT.FT.pow2(p))) == True{} : Bool} =
                FT.FT.nat_lt_add_l(U32.to_nat(i), FT.FT.pow2(p), base, hinat)
              X.swapv_lo_node(p, base, x, y, xs, n, i, v, hy, hw,
                X.swapv(p, base, x, xs, U32.shr(n), i, v,
                  U32.is_lt(i, U32.shr(U32.shr(n))), eshr, {==}, plt, zip, hx,
                  CW.CW.sub_node_l(p, base, xs, hlen)),
                WX.W.beforev(p, Nat.add(base, FT.FT.pow2(p)), y, xs,
                  Nat.add(base, U32.to_nat(i)), v, hw, hy))
            case False{}:
              Arr.DPair{+hx, +hy} = hs
              +plt : {Nat.is_lt(p, 32n) == True{} : Bool} =
                NatProof.Nat.is_le_lt_trans(p, 1n+p, 32n,
                  NatProof.Nat.is_le_of_lt(p, 1n+p,
                    NatProof.Nat.is_lt_succ_self(p)), hlt)
              +eshr : {U32.shr(n) == Arr.Arr.pow2_u32(p) : U32} =
                Equal.trans(U32, U32.shr(n),
                  U32.shr(Arr.Arr.pow2_u32(1n+p)), Arr.Arr.pow2_u32(p),
                  Equal.cong(U32, U32, z2 => U32.shr(z2), n,
                    Arr.Arr.pow2_u32(1n+p), en),
                  Arr.Arr.u32_shr_pow2(p, hlt))
              +ige : {U32.is_lt(i, Arr.Arr.pow2_u32(p)) == False{} : Bool} =
                Equal.trans(Bool, U32.is_lt(i, Arr.Arr.pow2_u32(p)),
                  U32.is_lt(i, U32.shr(n)), False{},
                  Equal.cong(U32, Bool, z2 => U32.is_lt(i, z2),
                    Arr.Arr.pow2_u32(p), U32.shr(n),
                    Equal.sym(U32, U32.shr(n), Arr.Arr.pow2_u32(p), eshr)),
                  Equal.sym(Bool, False{}, U32.is_lt(i, U32.shr(n)), ez))
              +ip = U32.sub(i, U32.shr(n))
              +zip : {Arr.Arr.u32_zero_from(p, ip) == True{} : Bool} =
                Equal.trans(Bool, Arr.Arr.u32_zero_from(p, ip),
                  Arr.Arr.u32_zero_from(p, U32.sub(i, Arr.Arr.pow2_u32(p))),
                  True{},
                  Equal.cong(U32, Bool, z2 => Arr.Arr.u32_zero_from(p, z2),
                    U32.sub(i, U32.shr(n)),
                    U32.sub(i, Arr.Arr.pow2_u32(p)),
                    Equal.cong(U32, U32, z2 => U32.sub(i, z2),
                      U32.shr(n), Arr.Arr.pow2_u32(p), eshr)),
                  Arr.Arr.u32_zero_from_ge(p, i, zi, plt, ige))
              +eip : {U32.sub(i, Arr.Arr.pow2_u32(p)) == ip : U32} =
                Equal.cong(U32, U32, z2 => U32.sub(i, z2),
                  Arr.Arr.pow2_u32(p), U32.shr(n),
                  Equal.sym(U32, U32.shr(n), Arr.Arr.pow2_u32(p), eshr))
              +esub0 : {Nat.add(FT.FT.pow2(p),
                          U32.to_nat(U32.sub(i, Arr.Arr.pow2_u32(p))))
                        == U32.to_nat(i) : Nat} =
                FT.FT.u32_to_nat_sub_pow2(p, i, zi, plt, ige)
              +esub : {Nat.add(FT.FT.pow2(p), U32.to_nat(ip)) == U32.to_nat(i)
                       : Nat} =
                Equal.trans(Nat,
                  Nat.add(FT.FT.pow2(p), U32.to_nat(ip)),
                  Nat.add(FT.FT.pow2(p),
                    U32.to_nat(U32.sub(i, Arr.Arr.pow2_u32(p)))),
                  U32.to_nat(i),
                  Equal.cong(U32, Nat,
                    z2 => Nat.add(FT.FT.pow2(p), U32.to_nat(z2)),
                    ip, U32.sub(i, Arr.Arr.pow2_u32(p)),
                    Equal.sym(U32, U32.sub(i, Arr.Arr.pow2_u32(p)), ip, eip)),
                  esub0)
              +eidx : {Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip))
                       == Nat.add(base, U32.to_nat(i)) : Nat} =
                Equal.trans(Nat,
                  Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip)),
                  Nat.add(base, Nat.add(FT.FT.pow2(p), U32.to_nat(ip))),
                  Nat.add(base, U32.to_nat(i)),
                  NatProof.NatPrf.add_assoc(base, FT.FT.pow2(p),
                    U32.to_nat(ip)),
                  Equal.cong(Nat, Nat, z2 => Nat.add(base, z2),
                    Nat.add(FT.FT.pow2(p), U32.to_nat(ip)), U32.to_nat(i),
                    esub))
              +hle : {Nat.is_le(FT.FT.pow2(p), U32.to_nat(i)) == True{}
                      : Bool} =
                Equal.trans(Bool,
                  Nat.is_le(FT.FT.pow2(p), U32.to_nat(i)),
                  Nat.is_le(FT.FT.pow2(p), Nat.add(FT.FT.pow2(p),
                    U32.to_nat(ip))),
                  True{},
                  Equal.sym(Bool,
                    Nat.is_le(FT.FT.pow2(p), Nat.add(FT.FT.pow2(p),
                      U32.to_nat(ip))),
                    Nat.is_le(FT.FT.pow2(p), U32.to_nat(i)),
                    Equal.cong(Nat, Bool,
                      z2 => Nat.is_le(FT.FT.pow2(p), z2),
                      Nat.add(FT.FT.pow2(p), U32.to_nat(ip)), U32.to_nat(i),
                      esub)),
                  CW.CW.le_add_r(FT.FT.pow2(p), U32.to_nat(ip)))
              +hw : {Nat.is_le(Nat.add(base, FT.FT.pow2(p)),
                       Nat.add(base, U32.to_nat(i))) == True{} : Bool} =
                NatProof.Nat.is_le_add_l(FT.FT.pow2(p), U32.to_nat(i), base,
                  hle)
              X.swapv_hi_node(p, base, x, y, xs, n, i, ip, v, hx, hw, eidx,
                eshr, eip,
                X.swapv(p, Nat.add(base, FT.FT.pow2(p)), y, xs, U32.shr(n), ip,
                  v, U32.is_lt(ip, U32.shr(U32.shr(n))), eshr, {==}, plt, zip,
                  hy, CW.CW.sub_node_r(p, base, xs, hlen)),
                WX.W.afterv(p, base, x, xs, Nat.add(base, U32.to_nat(i)), v,
                  hw, hx))

# The `Array.set` form of the write that returns its array.  The count machine's
# phase-3 term names `Array.set(U32, a, index, value)` twice (mark, then touch
# append), while `X.swapv` returns the `swap.go`-shaped pair.  This wrapper
# builds the value the machine names: `CW.store_set` proves the model on one
# copy, the returned value is `Array.set` on the second copy, and the two copy
# equalities are used once each (one for the model, one for the value equation).
def X.setv_dp(+d: Nat, -a: Array<U32>, +xs: +List<U32>, +k: Nat, +v: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk: {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool},
    +hs: CM.CM.Store(d, 0n, a, xs),
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs))
            == True{} : Bool},
    dp: &a1: Array<U32> -> &a2: Array<U32> ->
        ({a1 == a : Array<U32>} & {a2 == a1 : Array<U32>})) ->
  Exists(Array<U32>, b =>
    CM.CM.Store(d, 0n, b, CS.CS.set(xs, k, v))
    & {b == Array.set(U32, a, U32.from_nat(k), v) : Array<U32>}):
  (a1, r) = dp
  (a2, pe) = r
  (+e1, +e2) = pe
  +hs1 : CM.CM.Store(d, 0n, a1, xs) =
    CM.CM.store_transport(d, 0n, a, a1, xs,
      Equal.sym(Array<U32>, a1, a, e1), hs)
  +store1 : CM.CM.Store(d, 0n, Array.set(U32, a1, U32.from_nat(k), v),
      CS.CS.set(xs, k, v)) =
    CW.CW.store_set(d, a1, xs, k, v, hd, hk, hs1, hlen)
  b = Array.set(U32, a2, U32.from_nat(k), v)
  +esame : {Array.set(U32, a1, U32.from_nat(k), v) == b : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      z => Array.set(U32, z, U32.from_nat(k), v), a1, a2,
      Equal.sym(Array<U32>, a2, a1, e2))
  +storeb : CM.CM.Store(d, 0n, b, CS.CS.set(xs, k, v)) =
    CM.CM.store_transport(d, 0n, Array.set(U32, a1, U32.from_nat(k), v), b,
      CS.CS.set(xs, k, v), esame, store1)
  +eb : {b == Array.set(U32, a, U32.from_nat(k), v) : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      z => Array.set(U32, z, U32.from_nat(k), v), a2, a,
      Equal.trans(Array<U32>, a2, a1, a, e2, e1))
  Tuple{b, (storeb, eb)}

def X.setv(+d: Nat, a: Array<U32>, +xs: +List<U32>, +k: Nat, +v: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk: {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool},
    +hs: CM.CM.Store(d, 0n, a, xs),
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs))
            == True{} : Bool}) ->
  Exists(Array<U32>, b =>
    CM.CM.Store(d, 0n, b, CS.CS.set(xs, k, v))
    & {b == Array.set(U32, a, U32.from_nat(k), v) : Array<U32>}):
  X.setv_dp(d, a, xs, k, v, hd, hk, hs, hlen, Arr.Arr.dup(U32, a))

# ------------------------------------------------ set = fst(swap.go) ---
#
# The `Array.set` of a variable array is the first component of the structural
# write, with the *explicit* block size `2^d` (no `Array.size` term, so the
# equation is stable in a type annotation).  This is the value half of
# `CW.store_set_body`'s `esw`, exposed as its own lemma: `X.swapv` can then
# build the written value with a model, and this lemma names it as the machine's
# `Array.set` term.
def X.set_eq_body(+d: Nat, -aL: Array<U32>, +xs: +List<U32>, +i: U32, +v: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +zi: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +hs: CM.CM.Store(d, 0n, aL, xs),
    a1: Array<U32>, b1: Array<U32>, c1: Array<U32>, c2: Array<U32>,
    p1: {a1 == aL : Array<U32>} & {b1 == a1 : Array<U32>},
    p2: {c1 == b1 : Array<U32>} & {c2 == c1 : Array<U32>}) ->
  {Array.set(U32, aL, i, v)
   == Arr.Arr.fst(Array<U32>, U32,
        Array.swap.go(U32, aL, Arr.Arr.pow2_u32(d), i, v,
          U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))))) : Array<U32>}:
  (+e1, +e2) = p1
  (+e3, +e4) = p2
  +ec2_a1 : {c2 == a1 : Array<U32>} =
    Equal.trans(Array<U32>, c2, c1, a1,
      e4, Equal.trans(Array<U32>, c1, b1, a1, e3, e2))
  +ea1_L : {a1 == aL : Array<U32>} = e1
  +ec2_L : {c2 == aL : Array<U32>} =
    Equal.trans(Array<U32>, c2, a1, aL, ec2_a1, ea1_L)
  +em : {U32.and(i, U32.sub(Arr.Arr.pow2_u32(d), 1)) == i : U32} =
    Arr.Arr.u32_and_mask(d, i, zi)
  +hs_b1 : CM.CM.Store(d, 0n, b1, xs) =
    CM.CM.store_transport(d, 0n, aL, b1, xs,
      Equal.sym(Array<U32>, b1, aL,
        Equal.trans(Array<U32>, b1, a1, aL, e2, e1)), hs)
  +hd_b1 : Arr.Arr.Depth(U32, d, b1) =
    CM.CM.store_depth(d, 0n, b1, xs, hs_b1)
  +hd_c2 : Arr.Arr.Depth(U32, d, c2) =
    Arr.Arr.depth_transport(U32, d, b1, c2,
      Equal.sym(Array<U32>, c2, b1,
        Equal.trans(Array<U32>, c2, c1, b1, e4, e3)), hd_b1)
  +eset_c2 : {Array.set(U32, c2, i, v)
              == Arr.Arr.fst(Array<U32>, U32, Array.swap(U32, c2, i, v))
              : Array<U32>} =
    Equal.trans(Array<U32>,
      Array.set(U32, c2, i, v),
      Array.set(U32, c1, i, v),
      Arr.Arr.fst(Array<U32>, U32, Array.swap(U32, c2, i, v)),
      Equal.cong(Array<U32>, Array<U32>, x => Array.set(U32, x, i, v),
        c2, c1, e4),
      Equal.trans(Array<U32>,
        Array.set(U32, c1, i, v),
        Arr.Arr.fst(Array<U32>, U32, Array.swap(U32, c1, i, v)),
        Arr.Arr.fst(Array<U32>, U32, Array.swap(U32, c2, i, v)),
        Arr.Arr.set_eq(U32, c1, i, v),
        Equal.cong(Array<U32>, Array<U32>,
          x => Arr.Arr.fst(Array<U32>, U32, Array.swap(U32, x, i, v)),
          c1, c2, Equal.sym(Array<U32>, c2, c1, e4))))
  +esw : {Array.set(U32, c2, i, v)
          == Arr.Arr.fst(Array<U32>, U32,
               Array.swap.go(U32, c2, Arr.Arr.pow2_u32(d), i, v,
                 U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d)))))
          : Array<U32>} =
    Equal.trans(Array<U32>,
      Array.set(U32, c2, i, v),
      Arr.Arr.fst(Array<U32>, U32, Array.swap(U32, c2, i, v)),
      Arr.Arr.fst(Array<U32>, U32,
        Array.swap.go(U32, c2, Arr.Arr.pow2_u32(d), i, v,
          U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))))),
      eset_c2,
      Equal.trans(Array<U32>,
        Arr.Arr.fst(Array<U32>, U32, Array.swap(U32, c2, i, v)),
        Arr.Arr.fst(Array<U32>, U32,
          Array.swap.go(U32, c2, Arr.Arr.pow2_u32(d),
            U32.and(i, U32.sub(Arr.Arr.pow2_u32(d), 1)), v,
            U32.is_lt(U32.and(i, U32.sub(Arr.Arr.pow2_u32(d), 1)),
              U32.shr(Arr.Arr.pow2_u32(d))))),
        Arr.Arr.fst(Array<U32>, U32,
          Array.swap.go(U32, c2, Arr.Arr.pow2_u32(d), i, v,
            U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))))),
        Arr.Arr.swap_depth(U32, d, c2, i, v, hd_c2),
        Equal.cong(U32, Array<U32>,
          j => Arr.Arr.fst(Array<U32>, U32,
                 Array.swap.go(U32, c2, Arr.Arr.pow2_u32(d), j, v,
                   U32.is_lt(j, U32.shr(Arr.Arr.pow2_u32(d))))),
          U32.and(i, U32.sub(Arr.Arr.pow2_u32(d), 1)), i, em)))
  +eB_A : {Array.set(U32, aL, i, v) == Array.set(U32, c2, i, v)
           : Array<U32>} =
    Equal.sym(Array<U32>, Array.set(U32, c2, i, v),
      Array.set(U32, aL, i, v),
      Equal.cong(Array<U32>, Array<U32>, x => Array.set(U32, x, i, v),
        c2, aL, ec2_L))
  +eC_D : {Arr.Arr.fst(Array<U32>, U32,
              Array.swap.go(U32, c2, Arr.Arr.pow2_u32(d), i, v,
                U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d)))))
            == Arr.Arr.fst(Array<U32>, U32,
                 Array.swap.go(U32, aL, Arr.Arr.pow2_u32(d), i, v,
                   U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d)))))
            : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      x => Arr.Arr.fst(Array<U32>, U32,
             Array.swap.go(U32, x, Arr.Arr.pow2_u32(d), i, v,
               U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))))),
      c2, aL, ec2_L)
  Equal.trans(Array<U32>,
    Array.set(U32, aL, i, v),
    Array.set(U32, c2, i, v),
    Arr.Arr.fst(Array<U32>, U32,
      Array.swap.go(U32, aL, Arr.Arr.pow2_u32(d), i, v,
        U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))))),
    eB_A,
    Equal.trans(Array<U32>,
      Array.set(U32, c2, i, v),
      Arr.Arr.fst(Array<U32>, U32,
        Array.swap.go(U32, c2, Arr.Arr.pow2_u32(d), i, v,
          U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))))),
      Arr.Arr.fst(Array<U32>, U32,
        Array.swap.go(U32, aL, Arr.Arr.pow2_u32(d), i, v,
          U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))))),
      esw, eC_D))

def X.set_eq_dp(+d: Nat, -aL: Array<U32>, +xs: +List<U32>, +i: U32, +v: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +zi: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +hs: CM.CM.Store(d, 0n, aL, xs),
    dp: &x1: Array<U32> -> &x2: Array<U32> -> &x3: Array<U32> ->
        &x4: Array<U32> ->
        ({x1 == aL : Array<U32>} & {x2 == x1 : Array<U32>})
        & ({x3 == x2 : Array<U32>} & {x4 == x3 : Array<U32>})) ->
  {Array.set(U32, aL, i, v)
   == Arr.Arr.fst(Array<U32>, U32,
        Array.swap.go(U32, aL, Arr.Arr.pow2_u32(d), i, v,
          U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))))) : Array<U32>}:
  (x1, r1) = dp
  (x2, r2) = r1
  (x3, r3) = r2
  (x4, px) = r3
  (p1, p2) = px
  X.set_eq_body(d, aL, xs, i, v, hd, zi, hs, x1, x2, x3, x4, p1, p2)

def X.set_eq_go(+d: Nat, aL: Array<U32>, +xs: +List<U32>, +i: U32, +v: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +zi: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +hs: CM.CM.Store(d, 0n, aL, xs)) ->
  {Array.set(U32, aL, i, v)
   == Arr.Arr.fst(Array<U32>, U32,
        Array.swap.go(U32, aL, Arr.Arr.pow2_u32(d), i, v,
          U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))))) : Array<U32>}:
  X.set_eq_dp(d, aL, xs, i, v, hd, zi, hs, CC.CC.dup4(U32, aL))

# ------------------------------------- the write, as the machine names it ---
#
# `X.setv2n(d,a,xs,k,v)` is the count machine's next-array primitive: it writes
# `v` at `from_nat k`, returns the written array as a value, its `Store` model
# over `set(xs,k,v)`, and the equation `Array.set(U32,a,from_nat k,v) == b`.
# The value is `fst q` from `X.swapv` (so the model comes for free), and the
# equation is `X.set_eq_go` plus the two copy equalities's functor images.
def X.setv2n_go2(+d: Nat, -a: Array<U32>, -a1: Array<U32>, a2: Array<U32>,
    +e1: {a1 == a : Array<U32>},
    +e2: {a2 == a : Array<U32>},
    qq: Array<U32> & U32, +xs: +List<U32>, +k: Nat, +v: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk: {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool},
    +hs2: CM.CM.Store(d, 0n, a2, xs),
    storeq: CM.CM.Store(d, 0n, Arr.Arr.fst(Array<U32>, U32, qq),
      CS.CS.set(xs, Nat.add(0n, U32.to_nat(U32.from_nat(k))), v)),
    eqq: {qq == Array.swap.go(U32, a1, Arr.Arr.pow2_u32(d),
             U32.from_nat(k), v,
             U32.is_lt(U32.from_nat(k), U32.shr(Arr.Arr.pow2_u32(d))))
         : Array<U32> & U32}) ->
  Exists(Array<U32>, b =>
    CM.CM.Store(d, 0n, b, CS.CS.set(xs, k, v))
    & {Array.set(U32, a, U32.from_nat(k), v) == b : Array<U32>}):
  (b, old) = qq
  +zi : {Arr.Arr.u32_zero_from(d, U32.from_nat(k)) == True{} : Bool} =
    FT.FT.u32_zero_from_from_nat(d, k, hd, hk)
  +esetq : {Array.set(U32, a2, U32.from_nat(k), v)
            == Arr.Arr.fst(Array<U32>, U32,
                 Array.swap.go(U32, a2, Arr.Arr.pow2_u32(d),
                   U32.from_nat(k), v,
                   U32.is_lt(U32.from_nat(k), U32.shr(Arr.Arr.pow2_u32(d)))))
            : Array<U32>} =
    X.set_eq_go(d, a2, xs, U32.from_nat(k), v, hd, zi, hs2)
  +efst : {b
           == Arr.Arr.fst(Array<U32>, U32,
                Array.swap.go(U32, a1, Arr.Arr.pow2_u32(d),
                  U32.from_nat(k), v,
                  U32.is_lt(U32.from_nat(k), U32.shr(Arr.Arr.pow2_u32(d)))))
           : Array<U32>} =
    Equal.cong(Array<U32> & U32, Array<U32>,
      zz => Arr.Arr.fst(Array<U32>, U32, zz), qq,
      Array.swap.go(U32, a1, Arr.Arr.pow2_u32(d), U32.from_nat(k), v,
        U32.is_lt(U32.from_nat(k), U32.shr(Arr.Arr.pow2_u32(d)))), eqq)
  +eA_A2 : {Array.set(U32, a, U32.from_nat(k), v)
            == Array.set(U32, a2, U32.from_nat(k), v) : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      zz => Array.set(U32, zz, U32.from_nat(k), v), a, a2,
      Equal.sym(Array<U32>, a2, a, e2))
  +eS2_S1 : {Arr.Arr.fst(Array<U32>, U32,
                Array.swap.go(U32, a2, Arr.Arr.pow2_u32(d),
                  U32.from_nat(k), v,
                  U32.is_lt(U32.from_nat(k), U32.shr(Arr.Arr.pow2_u32(d)))))
             == Arr.Arr.fst(Array<U32>, U32,
                  Array.swap.go(U32, a1, Arr.Arr.pow2_u32(d),
                    U32.from_nat(k), v,
                    U32.is_lt(U32.from_nat(k), U32.shr(Arr.Arr.pow2_u32(d)))))
             : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      zz => Arr.Arr.fst(Array<U32>, U32,
              Array.swap.go(U32, zz, Arr.Arr.pow2_u32(d), U32.from_nat(k), v,
                U32.is_lt(U32.from_nat(k), U32.shr(Arr.Arr.pow2_u32(d))))),
      a2, a1,
      Equal.trans(Array<U32>, a2, a, a1, e2, Equal.sym(Array<U32>, a1, a, e1)))
  +etn : {U32.to_nat(U32.from_nat(k)) == k : Nat} =
    FT.FT.u32_to_nat_from_nat(d, k, hd, hk)
  +e0 : {Nat.add(0n, U32.to_nat(U32.from_nat(k))) == k : Nat} =
    Equal.trans(Nat, Nat.add(0n, U32.to_nat(U32.from_nat(k))),
      U32.to_nat(U32.from_nat(k)), k, {==}, etn)
  +eg : {CS.CS.set(xs, Nat.add(0n, U32.to_nat(U32.from_nat(k))), v)
         == CS.CS.set(xs, k, v) : +List<U32>} =
    Equal.cong(Nat, +List<U32>, zz => CS.CS.set(xs, zz, v),
      Nat.add(0n, U32.to_nat(U32.from_nat(k))), k, e0)
  +storeb : CM.CM.Store(d, 0n, b, CS.CS.set(xs, k, v)) =
    CW.CW.store_ghost(d, 0n, b,
      CS.CS.set(xs, Nat.add(0n, U32.to_nat(U32.from_nat(k))), v),
      CS.CS.set(xs, k, v), eg, storeq)
  +echain : {Array.set(U32, a, U32.from_nat(k), v) == b : Array<U32>} =
    Equal.trans(Array<U32>,
      Array.set(U32, a, U32.from_nat(k), v),
      Array.set(U32, a2, U32.from_nat(k), v),
      b, eA_A2,
      Equal.trans(Array<U32>,
        Array.set(U32, a2, U32.from_nat(k), v),
        Arr.Arr.fst(Array<U32>, U32,
          Array.swap.go(U32, a2, Arr.Arr.pow2_u32(d), U32.from_nat(k), v,
            U32.is_lt(U32.from_nat(k), U32.shr(Arr.Arr.pow2_u32(d))))),
        b, esetq,
        Equal.trans(Array<U32>,
          Arr.Arr.fst(Array<U32>, U32,
            Array.swap.go(U32, a2, Arr.Arr.pow2_u32(d), U32.from_nat(k), v,
              U32.is_lt(U32.from_nat(k), U32.shr(Arr.Arr.pow2_u32(d))))),
          Arr.Arr.fst(Array<U32>, U32,
            Array.swap.go(U32, a1, Arr.Arr.pow2_u32(d), U32.from_nat(k), v,
              U32.is_lt(U32.from_nat(k), U32.shr(Arr.Arr.pow2_u32(d))))),
          b, eS2_S1,
          Equal.sym(Array<U32>, b,
            Arr.Arr.fst(Array<U32>, U32,
              Array.swap.go(U32, a1, Arr.Arr.pow2_u32(d), U32.from_nat(k), v,
                U32.is_lt(U32.from_nat(k), U32.shr(Arr.Arr.pow2_u32(d))))),
            efst))))
  Tuple{b, (storeb, echain)}

def X.setv2n_go(+d: Nat, -a: Array<U32>, -a1: Array<U32>, a2: Array<U32>,
    +e1: {a1 == a : Array<U32>},
    +e2: {a2 == a : Array<U32>},
    +xs: +List<U32>, +k: Nat, +v: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk: {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool},
    +hs2: CM.CM.Store(d, 0n, a2, xs),
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
            : Bool},
    q: Exists(Array<U32> & U32, qq =>
      CM.CM.Store(d, 0n, Arr.Arr.fst(Array<U32>, U32, qq),
        CS.CS.set(xs, Nat.add(0n, U32.to_nat(U32.from_nat(k))), v))
      & {qq == Array.swap.go(U32, a1, Arr.Arr.pow2_u32(d),
             U32.from_nat(k), v,
             U32.is_lt(U32.from_nat(k), U32.shr(Arr.Arr.pow2_u32(d))))
         : Array<U32> & U32})) ->
  Exists(Array<U32>, b =>
    CM.CM.Store(d, 0n, b, CS.CS.set(xs, k, v))
    & {Array.set(U32, a, U32.from_nat(k), v) == b : Array<U32>}):
  (qq, rest) = q
  (storeq, eqq) = rest
  X.setv2n_go2(d, a, a1, a2, e1, e2, qq, xs, k, v, hd, hk, hs2, storeq, eqq)

def X.setv2n_dp(+d: Nat, -a: Array<U32>, +xs: +List<U32>, +k: Nat, +v: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk: {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool},
    +hs: CM.CM.Store(d, 0n, a, xs),
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
            : Bool},
    dp: &a1: Array<U32> -> &a2: Array<U32> ->
        ({a1 == a : Array<U32>} & {a2 == a1 : Array<U32>})) ->
  Exists(Array<U32>, b =>
    CM.CM.Store(d, 0n, b, CS.CS.set(xs, k, v))
    & {Array.set(U32, a, U32.from_nat(k), v) == b : Array<U32>}):
  (a1, r) = dp
  (a2, pe) = r
  (+e1, +e2) = pe
  +e2a : {a2 == a : Array<U32>} =
    Equal.trans(Array<U32>, a2, a1, a, e2, e1)
  +hs1 : CM.CM.Store(d, 0n, a1, xs) =
    CM.CM.store_transport(d, 0n, a, a1, xs,
      Equal.sym(Array<U32>, a1, a, e1), hs)
  +hs2 : CM.CM.Store(d, 0n, a2, xs) =
    CM.CM.store_transport(d, 0n, a, a2, xs,
      Equal.sym(Array<U32>, a2, a, e2a), hs)
  +zi : {Arr.Arr.u32_zero_from(d, U32.from_nat(k)) == True{} : Bool} =
    FT.FT.u32_zero_from_from_nat(d, k, hd, hk)
  X.setv2n_go(d, a, a1, a2, e1, e2a, xs, k, v, hd, hk, hs2, hlen,
    X.swapv(d, 0n, a1, xs, Arr.Arr.pow2_u32(d), U32.from_nat(k), v,
      U32.is_lt(U32.from_nat(k), U32.shr(Arr.Arr.pow2_u32(d))),
      {==}, {==}, hd, zi, hs1, hlen))

def X.setv2n(+d: Nat, a: Array<U32>, +xs: +List<U32>, +k: Nat, +v: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk: {Nat.is_lt(k, FT.FT.pow2(d)) == True{} : Bool},
    +hs: CM.CM.Store(d, 0n, a, xs),
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
            : Bool}) ->
  Exists(Array<U32>, b =>
    CM.CM.Store(d, 0n, b, CS.CS.set(xs, k, v))
    & {Array.set(U32, a, U32.from_nat(k), v) == b : Array<U32>}):
  X.setv2n_dp(d, a, xs, k, v, hd, hk, hs, hlen, Arr.Arr.dup(U32, a))
