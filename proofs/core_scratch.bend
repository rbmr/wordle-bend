# Proof library for a flat `Array<U32>` scratch region modelled by a ghost
# `List<U32>`.
#
# The array side is the balanced tree of `Arr.Arr.Depth` / `Array.swap.go`; the
# ghost side is a list indexed by an absolute Nat.  `SN.nth` reads the ghost,
# `SN.set` writes it, and `SC.ScratchTree` ties the two together: every leaf at
# absolute index `base` that lies below `upto` stores `SN.nth(base, xs)`.
#
# Proved here:
# - `SN.nth` / `SN.set` / `SN.inb` / `SN.len` read, write, and bound the ghost
#   list.  `nth` is `0` past the end and `set` is the identity there, which is
#   unreachable in use but makes both total.
# - `SN.nth_set_same`: reading back the written index.  It needs the cell to
#   exist (`SN.inb`), because `nth` of a short list is `0`, not the value.
# - `SN.nth_set_diff`: reading any other index (no length side condition).
# - `SC.ScratchTree`, `SC.scratch_tree_transport`, `SC.scratch_tree_depth`,
#   `SC.scratch_tree_new`: the depth-indexed model, and the initial tree over
#   `Array.new(U32, d, 0)` with the all-zero ghost list.
# - `SC.get`: `Array.get.go` returns `SN.nth` of the ghost at the read cell.
# - `SC.other_lt` / `SC.other_ge`: a write outside a subtree's range leaves
#   that subtree's model alone.  The two directions of "outside" are separate
#   defs, so callers split the disjunction by picking one.
# - `SC.set`: writing one cell of `Array.swap.go` sets that cell of the ghost
#   list.  It is stated for `Array.swap.go`; `Array.set` is `fst(Array.swap)`,
#   so callers rewrite with `Arr.Arr.set_eq` (as `FT.tbl_tree_set` does).
#   `+hlen` says the ghost list is long enough for the whole region, which the
#   leaf needs to know the written cell exists.
import Base
import ../src/feedback.bend as Feedback
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_tbl.bend as FT

# ---------------------------------------------------------------------------
# Section 1: ghost list (`SN.nth`, `SN.set`, `SN.inb`) and its read/write laws
# ---------------------------------------------------------------------------

def SN.nth(+i: Nat, +xs: +List<U32>) -> U32:
  match i:
    case 0n:
      match xs:
        case Nil{}:
          0
        case Con{+x, +rest}:
          x
    case 1n+p:
      match xs:
        case Nil{}:
          0
        case Con{+x, +rest}:
          SN.nth(p, rest)

def SN.set(+i: Nat, +v: U32, +xs: +List<U32>) -> +List<U32>:
  match i:
    case 0n:
      match xs:
        case Nil{}:
          Nil{}
        case Con{+x, +rest}:
          Con{v, rest}
    case 1n+p:
      match xs:
        case Nil{}:
          Nil{}
        case Con{+x, +rest}:
          Con{x, SN.set(p, v, rest)}

def SN.inb(+i: Nat, +xs: +List<U32>) -> Bool:
  match i:
    case 0n:
      match xs:
        case Nil{}:
          False{}
        case Con{+x, +rest}:
          True{}
    case 1n+p:
      match xs:
        case Nil{}:
          False{}
        case Con{+x, +rest}:
          SN.inb(p, rest)

def SN.nat_lt_irrefl(+a: Nat) -> {Nat.is_lt(a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      SN.nat_lt_irrefl(p)

def SN.absurd_of_lt_self(+a: Nat,
    +h: {Nat.is_lt(a, a) == True{} : Bool}) -> Empty:
  Logic.Proof.false_ne_true(
    Equal.trans(Bool, False{}, Nat.is_lt(a, a), True{},
      Equal.sym(Bool, Nat.is_lt(a, a), False{}, SN.nat_lt_irrefl(a)), h))

def SN.empty_of_is_eq_self_false(+a: Nat,
    +h: {Nat.is_eq(a, a) == False{} : Bool}) -> Empty:
  Logic.Proof.false_ne_true(
    Equal.trans(Bool, False{}, Nat.is_eq(a, a), True{},
      Equal.sym(Bool, Nat.is_eq(a, a), False{}, h),
      NatProof.NatPrf.is_eq_refl(a)))

def SN.is_eq_false_of_lt_go(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}, b2: Bool,
    +e2: {b2 == Nat.is_eq(a, b) : Bool}) -> {b2 == False{} : Bool}:
  match b2:
    case False{}:
      {==}
    case True{}:
      +eq : {a == b : Nat} =
        NatProof.NatPrf.is_eq_true(a, b,
          Equal.sym(Bool, True{}, Nat.is_eq(a, b), e2))
      +eh : {Nat.is_lt(a, a) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(a, a), Nat.is_lt(a, b), True{},
          Equal.cong(Nat, Bool, x => Nat.is_lt(a, x), a, b, eq),
          h)
      Empty.absurd({True{} == False{} : Bool},
        SN.absurd_of_lt_self(a, eh))

def SN.nat_is_eq_false_of_lt(+a: Nat, +b: Nat,
    +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_eq(a, b) == False{} : Bool}:
  SN.is_eq_false_of_lt_go(a, b, h, Nat.is_eq(a, b), {==})

def SN.nat_is_eq_succ_false_go(+a: Nat, +b: Nat,
    +h: {Nat.is_eq(1n+a, 1n+b) == False{} : Bool}, b2: Bool,
    +e2: {b2 == Nat.is_eq(a, b) : Bool}) -> {b2 == False{} : Bool}:
  match b2:
    case False{}:
      {==}
    case True{}:
      +eq : {a == b : Nat} =
        NatProof.NatPrf.is_eq_true(a, b,
          Equal.sym(Bool, True{}, Nat.is_eq(a, b), e2))
      +eab : {1n+a == 1n+b : Nat} = Equal.cong(Nat, Nat, x => 1n+x, a, b, eq)
      +et : {Nat.is_eq(1n+a, 1n+b) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(1n+a, 1n+b), Nat.is_eq(1n+a, 1n+a), True{},
          Equal.cong(Nat, Bool, x => Nat.is_eq(1n+a, x), 1n+b, 1n+a,
            Equal.sym(Nat, 1n+a, 1n+b, eab)),
          NatProof.NatPrf.is_eq_refl(1n+a))
      Empty.absurd({True{} == False{} : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_eq(1n+a, 1n+b), True{},
            Equal.sym(Bool, Nat.is_eq(1n+a, 1n+b), False{}, h), et)))

def SN.nat_is_eq_succ_false(+a: Nat, +b: Nat,
    +h: {Nat.is_eq(1n+a, 1n+b) == False{} : Bool}) ->
  {Nat.is_eq(a, b) == False{} : Bool}:
  SN.nat_is_eq_succ_false_go(a, b, h, Nat.is_eq(a, b), {==})

def SN.nth_set_same(+i: Nat, +v: U32, +xs: +List<U32>,
    +hin: {SN.inb(i, xs) == True{} : Bool}) ->
  {SN.nth(i, SN.set(i, v, xs)) == v : U32}:
  match i:
    case 0n:
      match xs:
        case Nil{}:
          Empty.absurd({SN.nth(0n, SN.set(0n, v, Nil{})) == v : U32},
            Logic.Proof.false_ne_true(hin))
        case Con{+x, +rest}:
          {==}
    case 1n+p:
      match xs:
        case Nil{}:
          Empty.absurd({SN.nth(1n+p, SN.set(1n+p, v, Nil{})) == v : U32},
            Logic.Proof.false_ne_true(hin))
        case Con{+x, +rest}:
          SN.nth_set_same(p, v, rest, hin)

def SN.nth_set_diff(+i: Nat, +j: Nat, +v: U32, +xs: +List<U32>,
    +hne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {SN.nth(j, SN.set(i, v, xs)) == SN.nth(j, xs) : U32}:
  match i:
    case 0n:
      match j:
        case 0n:
          match xs:
            case Nil{}:
              {==}
            case Con{+x, +rest}:
              Empty.absurd({SN.nth(0n, SN.set(0n, v, Con{x, rest}))
                            == SN.nth(0n, Con{x, rest}) : U32},
                SN.empty_of_is_eq_self_false(0n, hne))
        case 1n+p:
          match xs:
            case Nil{}:
              {==}
            case Con{+x, +rest}:
              {==}
    case 1n+q:
      match j:
        case 0n:
          match xs:
            case Nil{}:
              {==}
            case Con{+x, +rest}:
              {==}
        case 1n+p:
          match xs:
            case Nil{}:
              {==}
            case Con{+x, +rest}:
              SN.nth_set_diff(q, p, v, rest,
                SN.nat_is_eq_succ_false(q, p, hne))

# ---------------------------------------------------------------------------
# Section 2: the all-zero ghost list
# ---------------------------------------------------------------------------

def SC.zero_list(n: Nat) -> +List<U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{0, SC.zero_list(p)}

def SN.zeros_nth(+k: Nat, +n: Nat,
    +h: {Nat.is_lt(k, n) == True{} : Bool}) ->
  {SN.nth(k, SC.zero_list(n)) == 0 : U32}:
  match k:
    case 0n:
      match n:
        case 0n:
          Empty.absurd({SN.nth(0n, SC.zero_list(0n)) == 0 : U32},
            Logic.Proof.false_ne_true(h))
        case 1n+p:
          {==}
    case 1n+q:
      match n:
        case 0n:
          Empty.absurd({SN.nth(1n+q, SC.zero_list(0n)) == 0 : U32},
            Logic.Proof.false_ne_true(h))
        case 1n+p:
          SN.zeros_nth(q, p, h)

# ---------------------------------------------------------------------------
# Section 3: `SC.ScratchTree`, transport, depth, and the initial tree
# ---------------------------------------------------------------------------

def SC.ScratchTree(+d: Nat, +base: Nat, a: Array<U32>, +xs: +List<U32>,
    +upto: Nat) -> Data:
  match d:
    case 0n:
      match a:
        case ALeaf{v}:
          Feedback.Bool.case(Data, Nat.is_lt(base, upto),
            {v == SN.nth(base, xs) : U32}, Unit)
        case ANode{l, r}:
          Empty
    case 1n++p:
      match a:
        case ALeaf{v}:
          Empty
        case ANode{l, r}:
          Arr.Arr.DPair<
            SC.ScratchTree(p, base, l, xs, upto),
            SC.ScratchTree(p, Nat.add(base, FT.FT.pow2(p)), r, xs, upto)>

def SC.scratch_tree_transport(+d: Nat, +base: Nat, -a1: Array<U32>,
    -a2: Array<U32>, +xs: +List<U32>, +upto: Nat,
    +ea: {a1 == a2 : Array<U32>},
    +ht: SC.ScratchTree(d, base, a1, xs, upto)) ->
  SC.ScratchTree(d, base, a2, xs, upto):
  %ea : SC.ScratchTree(d, base, _, xs, upto)
  ht

def SC.scratch_tree_depth(+d: Nat, +base: Nat, a: Array<U32>,
    +xs: +List<U32>, +upto: Nat,
    +ht: SC.ScratchTree(d, base, a, xs, upto)) -> Arr.Arr.Depth(U32, d, a):
  match d:
    case 0n:
      match a:
        case ALeaf{v}:
          Unit{}
        case ANode{l, r}:
          ht
    case 1n++p:
      match a:
        case ALeaf{v}:
          ht
        case ANode{l, r}:
          +hxs = Arr.Arr.dpair_l(
                   SC.ScratchTree(p, base, l, xs, upto),
                   SC.ScratchTree(p, Nat.add(base, FT.FT.pow2(p)), r, xs, upto),
                   ht)
          +hys = Arr.Arr.dpair_r(
                   SC.ScratchTree(p, base, l, xs, upto),
                   SC.ScratchTree(p, Nat.add(base, FT.FT.pow2(p)), r, xs, upto),
                   ht)
          Arr.DPair{
            SC.scratch_tree_depth(p, base, l, xs, upto, hxs),
            SC.scratch_tree_depth(p, Nat.add(base, FT.FT.pow2(p)), r, xs, upto,
              hys)}

# A depth-`0` leaf of `Array.new` holds `0`, i.e. `SN.nth` of the zero list.
def SC.new_leaf_go(+base: Nat, +upto: Nat, b: Bool,
    +eb: {b == Nat.is_lt(base, upto) : Bool}) ->
  Feedback.Bool.case(Data, b,
    {0 == SN.nth(base, SC.zero_list(upto)) : U32}, Unit):
  match b:
    case True{}:
      Equal.sym(U32, SN.nth(base, SC.zero_list(upto)), 0,
        SN.zeros_nth(base, upto,
          Equal.sym(Bool, True{}, Nat.is_lt(base, upto), eb)))
    case False{}:
      Unit{}

def SC.scratch_tree_new(+d: Nat, +base: Nat, +upto: Nat) ->
  SC.ScratchTree(d, base, Array.new(U32, d, 0), SC.zero_list(upto), upto):
  match d:
    case 0n:
      SC.new_leaf_go(base, upto, Nat.is_lt(base, upto), {==})
    case 1n++p:
      Arr.DPair{
        SC.scratch_tree_new(p, base, upto),
        SC.scratch_tree_new(p, Nat.add(base, FT.FT.pow2(p)), upto)}

# ---------------------------------------------------------------------------
# Section 4: the list is long enough, and index arithmetic for the siblings
# ---------------------------------------------------------------------------

def SN.len(+xs: +List<U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      Nat.add(1n, SN.len(rest))

def SN.inb_of_lt_len(+xs: +List<U32>, +i: Nat,
    +h: {Nat.is_lt(i, SN.len(xs)) == True{} : Bool}) ->
  {SN.inb(i, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({SN.inb(i, Nil{}) == True{} : Bool},
        NatProof.Nat.not_lt_zero(i, h))
    case Con{+x, +rest}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          SN.inb_of_lt_len(rest, p, h)

def SN.le_add_r(+x: Nat, +y: Nat) ->
  {Nat.is_le(x, Nat.add(x, y)) == True{} : Bool}:
  +h1 : {Nat.is_le(x, Nat.add(y, x)) == True{} : Bool} =
    NatProof.Nat.is_le_add_self_l(y, x)
  Equal.trans(Bool, Nat.is_le(x, Nat.add(x, y)), Nat.is_le(x, Nat.add(y, x)),
    True{},
    Equal.sym(Bool, Nat.is_le(x, Nat.add(y, x)), Nat.is_le(x, Nat.add(x, y)),
      Equal.cong(Nat, Bool, z => Nat.is_le(x, z), Nat.add(y, x),
        Nat.add(x, y), NatProof.NatPrf.add_comm(y, x))),
    h1)

def SN.nat_lt_of_le_succ(+a: Nat, +b: Nat,
    +h: {Nat.is_le(1n+a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_lt(1n+ap, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+ap 1n+bp:
      SN.nat_lt_of_le_succ(ap, bp, h)

def SN.nat_ne_sym(+a: Nat, +b: Nat, eqb: Bool,
    +he: {eqb == Nat.is_eq(b, a) : Bool},
    +h: {Nat.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_eq(b, a) == False{} : Bool}:
  match eqb:
    case False{}:
      Equal.sym(Bool, False{}, Nat.is_eq(b, a), he)
    case True{}:
      +et : {Nat.is_eq(b, a) == True{} : Bool} =
        Equal.sym(Bool, True{}, Nat.is_eq(b, a), he)
      +es : {Nat.is_eq(a, b) == True{} : Bool} =
        NatProof.NatPrf.is_eq_sym(b, a, et)
      Empty.absurd({Nat.is_eq(b, a) == False{} : Bool},
        Logic.Proof.false_ne_true(
          Equal.trans(Bool, False{}, Nat.is_eq(a, b), True{},
            Equal.sym(Bool, Nat.is_eq(a, b), False{}, h), es)))

def SN.nat_eq_false_sym(+a: Nat, +b: Nat,
    +h: {Nat.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_eq(b, a) == False{} : Bool}:
  SN.nat_ne_sym(a, b, Nat.is_eq(b, a), {==}, h)

# ---------------------------------------------------------------------------
# Section 5: writes outside a subtree's range leave its model alone
# ---------------------------------------------------------------------------

# Rewriting the ghost list of a tree whose cells did not change.
def SC.scratch_tree_ghost(+d: Nat, +base: Nat, -a: Array<U32>,
    +xs1: +List<U32>, +xs2: +List<U32>, +upto: Nat,
    +e: {xs1 == xs2 : +List<U32>},
    +ht: SC.ScratchTree(d, base, a, xs1, upto)) ->
  SC.ScratchTree(d, base, a, xs2, upto):
  %e : SC.ScratchTree(d, base, a, _, upto)
  ht

# The leaf of the "outside" lemmas: the old cell value is still the ghost
# entry at `base` because the write lands elsewhere.
def SC.other_leaf(+base: Nat, +upto: Nat, +w: Nat, +v: U32, +xs: +List<U32>,
    +old: U32, +hne: {Nat.is_eq(w, base) == False{} : Bool}, b: Bool,
    +ht: Feedback.Bool.case(Data, b, {old == SN.nth(base, xs) : U32}, Unit)) ->
  Feedback.Bool.case(Data, b,
    {old == SN.nth(base, SN.set(w, v, xs)) : U32}, Unit):
  match b:
    case True{}:
      %Equal.sym(U32, SN.nth(base, SN.set(w, v, xs)), SN.nth(base, xs),
        SN.nth_set_diff(w, base, v, xs, hne)) : {old == _ : U32}
      ht
    case False{}:
      ht

def SC.other_lt(+d: Nat, +base: Nat, a: Array<U32>, +xs: +List<U32>,
    +upto: Nat, +w: Nat, +v: U32,
    +h: {Nat.is_lt(w, base) == True{} : Bool},
    +ht: SC.ScratchTree(d, base, a, xs, upto)) ->
  SC.ScratchTree(d, base, a, SN.set(w, v, xs), upto):
  match d:
    case 0n:
      match a:
        case ALeaf{+old}:
          SC.other_leaf(base, upto, w, v, xs, old,
            SN.nat_is_eq_false_of_lt(w, base, h), Nat.is_lt(base, upto), ht)
        case ANode{l, r}:
          ht
    case 1n++p:
      match a:
        case ALeaf{+old}:
          ht
        case ANode{l, r}:
          Arr.DPair{+hx, +hy} = ht
          +hb : {Nat.is_lt(w, Nat.add(base, FT.FT.pow2(p))) == True{} : Bool} =
            NatProof.Nat.is_lt_le_trans(w, base, Nat.add(base, FT.FT.pow2(p)),
              h, SN.le_add_r(base, FT.FT.pow2(p)))
          Arr.DPair{
            SC.other_lt(p, base, l, xs, upto, w, v, h, hx),
            SC.other_lt(p, Nat.add(base, FT.FT.pow2(p)), r, xs, upto, w, v,
              hb, hy)}

def SC.other_ge(+d: Nat, +base: Nat, a: Array<U32>, +xs: +List<U32>,
    +upto: Nat, +w: Nat, +v: U32,
    +h: {Nat.is_le(Nat.add(base, FT.FT.pow2(d)), w) == True{} : Bool},
    +ht: SC.ScratchTree(d, base, a, xs, upto)) ->
  SC.ScratchTree(d, base, a, SN.set(w, v, xs), upto):
  match d:
    case 0n:
      match a:
        case ALeaf{+old}:
          +hlt : {Nat.is_lt(base, w) == True{} : Bool} =
            SN.nat_lt_of_le_succ(base, w,
              Equal.trans(Bool, Nat.is_le(1n+base, w),
                Nat.is_le(Nat.add(base, 1n), w), True{},
                Equal.cong(Nat, Bool, z => Nat.is_le(z, w),
                  1n+base, Nat.add(base, 1n),
                  Equal.sym(Nat, Nat.add(base, 1n), 1n+base,
                    NatProof.NatPrf.add_comm(base, 1n))),
                h))
          SC.other_leaf(base, upto, w, v, xs, old,
            SN.nat_eq_false_sym(base, w,
              SN.nat_is_eq_false_of_lt(base, w, hlt)),
            Nat.is_lt(base, upto), ht)
        case ANode{l, r}:
          ht
    case 1n++p:
      match a:
        case ALeaf{+old}:
          ht
        case ANode{l, r}:
          Arr.DPair{+hx, +hy} = ht
          +hge : {Nat.is_le(Nat.add(Nat.add(base, FT.FT.pow2(p)),
                       FT.FT.pow2(p)), w) == True{} : Bool} =
            Equal.trans(Bool,
              Nat.is_le(Nat.add(Nat.add(base, FT.FT.pow2(p)), FT.FT.pow2(p)), w),
              Nat.is_le(Nat.add(base, Nat.add(FT.FT.pow2(p), FT.FT.pow2(p))), w),
              True{},
              Equal.cong(Nat, Bool, z => Nat.is_le(z, w),
                Nat.add(Nat.add(base, FT.FT.pow2(p)), FT.FT.pow2(p)),
                Nat.add(base, Nat.add(FT.FT.pow2(p), FT.FT.pow2(p))),
                NatProof.NatPrf.add_assoc(base, FT.FT.pow2(p),
                  FT.FT.pow2(p))),
              h)
          Arr.DPair{
            SC.other_ge(p, base, l, xs, upto, w, v,
              NatProof.Nat.is_le_trans(Nat.add(base, FT.FT.pow2(p)),
                Nat.add(Nat.add(base, FT.FT.pow2(p)), FT.FT.pow2(p)), w,
                SN.le_add_r(Nat.add(base, FT.FT.pow2(p)), FT.FT.pow2(p)),
                hge), hx),
            SC.other_ge(p, Nat.add(base, FT.FT.pow2(p)), r, xs, upto, w, v,
              hge, hy)}

# ---------------------------------------------------------------------------
# Section 6: reading a cell
# ---------------------------------------------------------------------------

def SC.get_lo(-y: Array<U32>, r: Array<U32> & U32, +xs: +List<U32>,
    +k: Nat,
    +hr: {Arr.Arr.snd(Array<U32>, U32, r) == SN.nth(k, xs) : U32}) ->
  {Arr.Arr.snd(Array<U32>, U32, Array.swap.lo(U32, y, r))
   == SN.nth(k, xs) : U32}:
  (a2, +v) = r
  hr

def SC.get_hi(-x: Array<U32>, r: Array<U32> & U32, +xs: +List<U32>,
    +k: Nat,
    +hr: {Arr.Arr.snd(Array<U32>, U32, r) == SN.nth(k, xs) : U32}) ->
  {Arr.Arr.snd(Array<U32>, U32, Array.swap.hi(U32, x, r))
   == SN.nth(k, xs) : U32}:
  (a2, +v) = r
  hr

def SC.get_lo_go(+p: Nat, +base: Nat, -x: Array<U32>, -y: Array<U32>,
    +xs: +List<U32>, +upto: Nat, +i: U32,
    +eshr: {U32.shr(Arr.Arr.pow2_u32(1n+p)) == Arr.Arr.pow2_u32(p) : U32},
    +hx: SC.ScratchTree(p, base, x, xs, upto),
    d: &a1: Array<U32> -> &a2: Array<U32> ->
       {a1 == x : Array<U32>} & {a2 == a1 : Array<U32>},
    ih: @x2: Array<U32> -> SC.ScratchTree(p, base, x2, xs, upto) ->
        {Arr.Arr.snd(Array<U32>, U32,
           Array.get.go(U32, x2, Arr.Arr.pow2_u32(p), i,
             U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p)))))
         == SN.nth(Nat.add(base, U32.to_nat(i)), xs) : U32}) ->
  {Arr.Arr.snd(Array<U32>, U32,
     Array.get.go(U32, ANode{x, y}, Arr.Arr.pow2_u32(1n+p), i, True{}))
   == SN.nth(Nat.add(base, U32.to_nat(i)), xs) : U32}:
  (x1, d2) = d
  (x2, pe) = d2
  (+ex1, +ex2) = pe
  +hx2 = SC.scratch_tree_transport(p, base, x, x2, xs, upto,
            Equal.sym(Array<U32>, x2, x,
              Equal.trans(Array<U32>, x2, x1, x, ex2, ex1)), hx)
  +h2 = ih(x2, hx2)
  +h1 : {Arr.Arr.snd(Array<U32>, U32,
           Array.get.go(U32, x1, Arr.Arr.pow2_u32(p), i,
             U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p)))))
         == SN.nth(Nat.add(base, U32.to_nat(i)), xs) : U32} =
    Equal.trans(U32,
      Arr.Arr.snd(Array<U32>, U32,
        Array.get.go(U32, x1, Arr.Arr.pow2_u32(p), i,
          U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))))),
      Arr.Arr.snd(Array<U32>, U32,
        Array.get.go(U32, x2, Arr.Arr.pow2_u32(p), i,
          U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))))),
      SN.nth(Nat.add(base, U32.to_nat(i)), xs),
      Equal.cong(Array<U32>, U32,
        z => Arr.Arr.snd(Array<U32>, U32,
               Array.get.go(U32, z, Arr.Arr.pow2_u32(p), i,
                 U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))))),
        x1, x2, Equal.sym(Array<U32>, x2, x1, ex2)),
      h2)
  %ex1 : {Arr.Arr.snd(Array<U32>, U32,
            Array.get.go(U32, ANode{_, y}, Arr.Arr.pow2_u32(1n+p), i, True{}))
          == SN.nth(Nat.add(base, U32.to_nat(i)), xs) : U32}
  %Equal.sym(U32, U32.shr(Arr.Arr.pow2_u32(1n+p)), Arr.Arr.pow2_u32(p), eshr) :
    {Arr.Arr.snd(Array<U32>, U32,
       Array.swap.lo(U32, y,
         Array.get.go(U32, x1, _, i, U32.is_lt(i, U32.shr(_)))))
     == SN.nth(Nat.add(base, U32.to_nat(i)), xs) : U32}
  SC.get_lo(y,
    Array.get.go(U32, x1, Arr.Arr.pow2_u32(p), i,
      U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p)))),
    xs, Nat.add(base, U32.to_nat(i)), h1)

def SC.get_hi_go(+p: Nat, +base: Nat, -x: Array<U32>, -y: Array<U32>,
    +xs: +List<U32>, +upto: Nat, +i: U32,
    +eshr: {U32.shr(Arr.Arr.pow2_u32(1n+p)) == Arr.Arr.pow2_u32(p) : U32},
    +eidx: {Nat.add(Nat.add(base, FT.FT.pow2(p)),
              U32.to_nat(U32.sub(i, Arr.Arr.pow2_u32(p))))
            == Nat.add(base, U32.to_nat(i)) : Nat},
    +hy: SC.ScratchTree(p, Nat.add(base, FT.FT.pow2(p)), y, xs, upto),
    d: &a1: Array<U32> -> &a2: Array<U32> ->
       {a1 == y : Array<U32>} & {a2 == a1 : Array<U32>},
    ih: @y2: Array<U32> ->
        SC.ScratchTree(p, Nat.add(base, FT.FT.pow2(p)), y2, xs, upto) ->
        {Arr.Arr.snd(Array<U32>, U32,
           Array.get.go(U32, y2, Arr.Arr.pow2_u32(p),
             U32.sub(i, Arr.Arr.pow2_u32(p)),
             U32.is_lt(U32.sub(i, Arr.Arr.pow2_u32(p)),
               U32.shr(Arr.Arr.pow2_u32(p)))))
         == SN.nth(Nat.add(Nat.add(base, FT.FT.pow2(p)),
              U32.to_nat(U32.sub(i, Arr.Arr.pow2_u32(p)))), xs) : U32}) ->
  {Arr.Arr.snd(Array<U32>, U32,
     Array.get.go(U32, ANode{x, y}, Arr.Arr.pow2_u32(1n+p), i, False{}))
   == SN.nth(Nat.add(base, U32.to_nat(i)), xs) : U32}:
  (y1, d2) = d
  (y2, pe) = d2
  (+ey1, +ey2) = pe
  +base2 = Nat.add(base, FT.FT.pow2(p))
  +ip = U32.sub(i, Arr.Arr.pow2_u32(p))
  +hy2 = SC.scratch_tree_transport(p, base2, y, y2, xs, upto,
            Equal.sym(Array<U32>, y2, y,
              Equal.trans(Array<U32>, y2, y1, y, ey2, ey1)), hy)
  +h2 = ih(y2, hy2)
  +h1 : {Arr.Arr.snd(Array<U32>, U32,
           Array.get.go(U32, y1, Arr.Arr.pow2_u32(p), ip,
             U32.is_lt(ip, U32.shr(Arr.Arr.pow2_u32(p)))))
         == SN.nth(Nat.add(base, U32.to_nat(i)), xs) : U32} =
    Equal.trans(U32,
      Arr.Arr.snd(Array<U32>, U32,
        Array.get.go(U32, y1, Arr.Arr.pow2_u32(p), ip,
          U32.is_lt(ip, U32.shr(Arr.Arr.pow2_u32(p))))),
      SN.nth(Nat.add(base2, U32.to_nat(ip)), xs),
      SN.nth(Nat.add(base, U32.to_nat(i)), xs),
      Equal.trans(U32,
        Arr.Arr.snd(Array<U32>, U32,
          Array.get.go(U32, y1, Arr.Arr.pow2_u32(p), ip,
            U32.is_lt(ip, U32.shr(Arr.Arr.pow2_u32(p))))),
        Arr.Arr.snd(Array<U32>, U32,
          Array.get.go(U32, y2, Arr.Arr.pow2_u32(p), ip,
            U32.is_lt(ip, U32.shr(Arr.Arr.pow2_u32(p))))),
        SN.nth(Nat.add(base2, U32.to_nat(ip)), xs),
        Equal.cong(Array<U32>, U32,
          z => Arr.Arr.snd(Array<U32>, U32,
                 Array.get.go(U32, z, Arr.Arr.pow2_u32(p), ip,
                   U32.is_lt(ip, U32.shr(Arr.Arr.pow2_u32(p))))),
          y1, y2, Equal.sym(Array<U32>, y2, y1, ey2)),
        h2),
      Equal.cong(Nat, U32, x2 => SN.nth(x2, xs),
        Nat.add(base2, U32.to_nat(ip)), Nat.add(base, U32.to_nat(i)), eidx))
  %ey1 : {Arr.Arr.snd(Array<U32>, U32,
            Array.get.go(U32, ANode{x, _}, Arr.Arr.pow2_u32(1n+p), i, False{}))
          == SN.nth(Nat.add(base, U32.to_nat(i)), xs) : U32}
  %Equal.sym(U32, U32.shr(Arr.Arr.pow2_u32(1n+p)), Arr.Arr.pow2_u32(p), eshr) :
    {Arr.Arr.snd(Array<U32>, U32,
       Array.swap.hi(U32, x,
         Array.get.go(U32, y1, _, U32.sub(i, _),
           U32.is_lt(U32.sub(i, _), U32.shr(_)))))
     == SN.nth(Nat.add(base, U32.to_nat(i)), xs) : U32}
  SC.get_hi(x,
    Array.get.go(U32, y1, Arr.Arr.pow2_u32(p), ip,
      U32.is_lt(ip, U32.shr(Arr.Arr.pow2_u32(p)))),
    xs, Nat.add(base, U32.to_nat(i)), h1)

def SC.get(+d: Nat, +base: Nat, a: Array<U32>, +xs: +List<U32>,
    +upto: Nat, +i: U32, z: Bool,
    +ez: {z == U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))) : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +zi: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +ht: SC.ScratchTree(d, base, a, xs, upto),
    +hi: {Nat.is_lt(Nat.add(base, U32.to_nat(i)), upto) == True{} : Bool}) ->
  {Arr.Arr.snd(Array<U32>, U32,
     Array.get.go(U32, a, Arr.Arr.pow2_u32(d), i, z))
   == SN.nth(Nat.add(base, U32.to_nat(i)), xs) : U32}:
  match d:
    case 0n:
      match a:
        case ALeaf{+v}:
          +ei0 : {i == 0 : U32} = Arr.Arr.u32_eq_zero(i, zi)
          +ezero : {U32.to_nat(i) == 0n : Nat} =
            Equal.cong(U32, Nat, U32.to_nat, i, 0, ei0)
          +eb : {Nat.add(base, U32.to_nat(i)) == base : Nat} =
            Equal.trans(Nat, Nat.add(base, U32.to_nat(i)), Nat.add(base, 0n),
              base,
              Equal.cong(Nat, Nat, x2 => Nat.add(base, x2), U32.to_nat(i), 0n,
                ezero),
              NatProof.NatPrf.add_zero(base))
          +hltb : {Nat.is_lt(base, upto) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_lt(base, upto),
              Nat.is_lt(Nat.add(base, U32.to_nat(i)), upto), True{},
              Equal.cong(Nat, Bool, x2 => Nat.is_lt(x2, upto), base,
                Nat.add(base, U32.to_nat(i)),
                Equal.sym(Nat, Nat.add(base, U32.to_nat(i)), base, eb)),
              hi)
          +eqv : {v == SN.nth(base, xs) : U32} =
            %hltb : Feedback.Bool.case(Data, _,
              {v == SN.nth(base, xs) : U32}, Unit)
            ht
          Equal.trans(U32, v, SN.nth(base, xs),
            SN.nth(Nat.add(base, U32.to_nat(i)), xs), eqv,
            Equal.cong(Nat, U32, x2 => SN.nth(x2, xs), base,
              Nat.add(base, U32.to_nat(i)),
              Equal.sym(Nat, Nat.add(base, U32.to_nat(i)), base, eb)))
        case ANode{x2, y2}:
          Empty.absurd(
            {Arr.Arr.snd(Array<U32>, U32,
               Array.get.go(U32, ANode{x2, y2}, Arr.Arr.pow2_u32(0n), i, z))
             == SN.nth(Nat.add(base, U32.to_nat(i)), xs) : U32}, ht)
    case 1n++p:
      match a:
        case ALeaf{v}:
          Empty.absurd(
            {Arr.Arr.snd(Array<U32>, U32,
               Array.get.go(U32, ALeaf{v}, Arr.Arr.pow2_u32(1n+p), i, z))
             == SN.nth(Nat.add(base, U32.to_nat(i)), xs) : U32}, ht)
        case ANode{x, y}:
          match z:
            case True{}:
              +hx = Arr.Arr.dpair_l(SC.ScratchTree(p, base, x, xs, upto),
                       SC.ScratchTree(p, Nat.add(base, FT.FT.pow2(p)), y, xs,
                         upto), ht)
              +plt : {Nat.is_lt(p, 32n) == True{} : Bool} =
                NatProof.Nat.is_le_lt_trans(p, 1n+p, 32n,
                  NatProof.Nat.is_le_of_lt(p, 1n+p,
                    NatProof.Nat.is_lt_succ_self(p)), hlt)
              +eshr : {U32.shr(Arr.Arr.pow2_u32(1n+p)) == Arr.Arr.pow2_u32(p)
                       : U32} =
                Arr.Arr.u32_shr_pow2(p, hlt)
              +ilt : {U32.is_lt(i, Arr.Arr.pow2_u32(p)) == True{} : Bool} =
                Equal.trans(Bool,
                  U32.is_lt(i, Arr.Arr.pow2_u32(p)),
                  U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(1n+p))), True{},
                  Equal.cong(U32, Bool, x2 => U32.is_lt(i, x2),
                    Arr.Arr.pow2_u32(p), U32.shr(Arr.Arr.pow2_u32(1n+p)),
                    Equal.sym(U32, U32.shr(Arr.Arr.pow2_u32(1n+p)),
                      Arr.Arr.pow2_u32(p), eshr)),
                  Equal.sym(Bool, True{},
                    U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(1n+p))), ez))
              +zip : {Arr.Arr.u32_zero_from(p, i) == True{} : Bool} =
                Arr.Arr.u32_zero_from_lt(p, i, zi, plt, ilt)
              SC.get_lo_go(p, base, x, y, xs, upto, i, eshr, hx,
                Arr.Arr.dup(U32, x),
                x2 => hx2 =>
                  SC.get(p, base, x2, xs, upto, i,
                    U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))), {==},
                    plt, zip, hx2, hi))
            case False{}:
              +hy = Arr.Arr.dpair_r(SC.ScratchTree(p, base, x, xs, upto),
                       SC.ScratchTree(p, Nat.add(base, FT.FT.pow2(p)), y, xs,
                         upto), ht)
              +plt : {Nat.is_lt(p, 32n) == True{} : Bool} =
                NatProof.Nat.is_le_lt_trans(p, 1n+p, 32n,
                  NatProof.Nat.is_le_of_lt(p, 1n+p,
                    NatProof.Nat.is_lt_succ_self(p)), hlt)
              +eshr : {U32.shr(Arr.Arr.pow2_u32(1n+p)) == Arr.Arr.pow2_u32(p)
                       : U32} =
                Arr.Arr.u32_shr_pow2(p, hlt)
              +ige : {U32.is_lt(i, Arr.Arr.pow2_u32(p)) == False{} : Bool} =
                Equal.trans(Bool,
                  U32.is_lt(i, Arr.Arr.pow2_u32(p)),
                  U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(1n+p))), False{},
                  Equal.cong(U32, Bool, x2 => U32.is_lt(i, x2),
                    Arr.Arr.pow2_u32(p), U32.shr(Arr.Arr.pow2_u32(1n+p)),
                    Equal.sym(U32, U32.shr(Arr.Arr.pow2_u32(1n+p)),
                      Arr.Arr.pow2_u32(p), eshr)),
                  Equal.sym(Bool, False{},
                    U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(1n+p))), ez))
              +ip = U32.sub(i, Arr.Arr.pow2_u32(p))
              +zip : {Arr.Arr.u32_zero_from(p, ip) == True{} : Bool} =
                Arr.Arr.u32_zero_from_ge(p, i, zi, plt, ige)
              +esub : {Nat.add(FT.FT.pow2(p), U32.to_nat(ip)) == U32.to_nat(i)
                       : Nat} =
                FT.FT.u32_to_nat_sub_pow2(p, i, zi, plt, ige)
              +eidx : {Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip))
                       == Nat.add(base, U32.to_nat(i)) : Nat} =
                Equal.trans(Nat,
                  Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip)),
                  Nat.add(base, Nat.add(FT.FT.pow2(p), U32.to_nat(ip))),
                  Nat.add(base, U32.to_nat(i)),
                  NatProof.NatPrf.add_assoc(base, FT.FT.pow2(p),
                    U32.to_nat(ip)),
                  Equal.cong(Nat, Nat, x2 => Nat.add(base, x2),
                    Nat.add(FT.FT.pow2(p), U32.to_nat(ip)), U32.to_nat(i),
                    esub))
              +hin2 : {Nat.is_lt(Nat.add(Nat.add(base, FT.FT.pow2(p)),
                         U32.to_nat(ip)), upto) == True{} : Bool} =
                Equal.trans(Bool,
                  Nat.is_lt(Nat.add(Nat.add(base, FT.FT.pow2(p)),
                    U32.to_nat(ip)), upto),
                  Nat.is_lt(Nat.add(base, U32.to_nat(i)), upto), True{},
                  Equal.cong(Nat, Bool, x2 => Nat.is_lt(x2, upto),
                    Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip)),
                    Nat.add(base, U32.to_nat(i)), eidx),
                  hi)
              SC.get_hi_go(p, base, x, y, xs, upto, i, eshr, eidx, hy,
                Arr.Arr.dup(U32, y),
                y2 => hy2 =>
                  SC.get(p, Nat.add(base, FT.FT.pow2(p)), y2, xs, upto, ip,
                    U32.is_lt(ip, U32.shr(Arr.Arr.pow2_u32(p))), {==},
                    plt, zip, hy2, hin2))

# ---------------------------------------------------------------------------
# Section 7: writing a cell
# ---------------------------------------------------------------------------

# The leaf of the write lemma: the cell just written is the ghost entry set.
def SC.set_leaf(+base: Nat, +upto: Nat, +xs: +List<U32>, +idx: Nat, +v: U32,
    +old: U32, +eidx: {idx == base : Nat},
    +hinb: {SN.inb(base, xs) == True{} : Bool}, b: Bool,
    +hs: Feedback.Bool.case(Data, b, {old == SN.nth(base, xs) : U32}, Unit)) ->
  Feedback.Bool.case(Data, b,
    {v == SN.nth(base, SN.set(idx, v, xs)) : U32}, Unit):
  match b:
    case True{}:
      +eset : {SN.set(idx, v, xs) == SN.set(base, v, xs) : +List<U32>} =
        Equal.cong(Nat, +List<U32>, z => SN.set(z, v, xs), idx, base, eidx)
      +hset : {SN.nth(base, SN.set(base, v, xs)) == v : U32} =
        SN.nth_set_same(base, v, xs, hinb)
      +hset2 : {SN.nth(base, SN.set(idx, v, xs)) == v : U32} =
        Equal.trans(U32,
          SN.nth(base, SN.set(idx, v, xs)),
          SN.nth(base, SN.set(base, v, xs)),
          v,
          Equal.cong(+List<U32>, U32, l => SN.nth(base, l),
            SN.set(idx, v, xs), SN.set(base, v, xs), eset),
          hset)
      Equal.sym(U32, SN.nth(base, SN.set(idx, v, xs)), v, hset2)
    case False{}:
      Unit{}

def SC.set_lo(+p: Nat, +base: Nat, -y: Array<U32>, r: Array<U32> & U32,
    +xs: +List<U32>, +upto: Nat, +idx: Nat, +v: U32,
    +hr: SC.ScratchTree(p, base, Arr.Arr.fst(Array<U32>, U32, r),
           SN.set(idx, v, xs), upto),
    +hy: SC.ScratchTree(p, Nat.add(base, FT.FT.pow2(p)), y,
           SN.set(idx, v, xs), upto)) ->
  SC.ScratchTree(1n+p, base,
    Arr.Arr.fst(Array<U32>, U32, Array.swap.lo(U32, y, r)),
    SN.set(idx, v, xs), upto):
  (a2, res) = r
  Arr.DPair{hr, hy}

def SC.set_hi(+p: Nat, +base: Nat, -x: Array<U32>, r: Array<U32> & U32,
    +xs: +List<U32>, +upto: Nat, +idx: Nat, +v: U32,
    +hx: SC.ScratchTree(p, base, x, SN.set(idx, v, xs), upto),
    +hr: SC.ScratchTree(p, Nat.add(base, FT.FT.pow2(p)),
           Arr.Arr.fst(Array<U32>, U32, r), SN.set(idx, v, xs), upto)) ->
  SC.ScratchTree(1n+p, base,
    Arr.Arr.fst(Array<U32>, U32, Array.swap.hi(U32, x, r)),
    SN.set(idx, v, xs), upto):
  (a2, res) = r
  Arr.DPair{hx, hr}

def SC.set_lo_core(+p: Nat, +base: Nat, -x: Array<U32>, -y: Array<U32>,
    +xs: +List<U32>, +upto: Nat, +n: U32, +i: U32, +v: U32,
    +hx: SC.ScratchTree(p, base, x, xs, upto),
    +hy: SC.ScratchTree(p, Nat.add(base, FT.FT.pow2(p)), y, xs, upto),
    +hw: {Nat.is_lt(Nat.add(base, U32.to_nat(i)),
            Nat.add(base, FT.FT.pow2(p))) == True{} : Bool},
    dx: &x1: Array<U32> -> &x2: Array<U32> ->
        {x1 == x : Array<U32>} & {x2 == x1 : Array<U32>},
    dy: &y1: Array<U32> -> &y2: Array<U32> ->
        {y1 == y : Array<U32>} & {y2 == y1 : Array<U32>},
    ih: @x3: Array<U32> -> SC.ScratchTree(p, base, x3, xs, upto) ->
        SC.ScratchTree(p, base,
          Arr.Arr.fst(Array<U32>, U32,
            Array.swap.go(U32, x3, U32.shr(n), i, v,
              U32.is_lt(i, U32.shr(U32.shr(n))))),
          SN.set(Nat.add(base, U32.to_nat(i)), v, xs), upto)) ->
  SC.ScratchTree(1n+p, base,
    Arr.Arr.fst(Array<U32>, U32,
      Array.swap.lo(U32, y,
        Array.swap.go(U32, x, U32.shr(n), i, v,
          U32.is_lt(i, U32.shr(U32.shr(n)))))),
    SN.set(Nat.add(base, U32.to_nat(i)), v, xs), upto):
  (x1, d2) = dx
  (x2, pe) = d2
  (+ex1, +ex2) = pe
  (y1, e2) = dy
  (y2, qe) = e2
  (+ey1, +ey2) = qe
  +ex2x : {x2 == x : Array<U32>} =
    Equal.trans(Array<U32>, x2, x1, x, ex2, ex1)
  +hx2 = SC.scratch_tree_transport(p, base, x, x2, xs, upto,
            Equal.sym(Array<U32>, x2, x, ex2x), hx)
  +hr2 = ih(x2, hx2)
  +hy1 = SC.scratch_tree_transport(p, Nat.add(base, FT.FT.pow2(p)), y, y1, xs,
            upto, Equal.sym(Array<U32>, y1, y, ey1), hy)
  +hpr1 = SC.other_lt(p, Nat.add(base, FT.FT.pow2(p)), y1, xs, upto,
             Nat.add(base, U32.to_nat(i)), v, hw, hy1)
  +earr : {Arr.Arr.fst(Array<U32>, U32,
             Array.swap.go(U32, x2, U32.shr(n), i, v,
               U32.is_lt(i, U32.shr(U32.shr(n)))))
           == Arr.Arr.fst(Array<U32>, U32,
                Array.swap.go(U32, x1, U32.shr(n), i, v,
                  U32.is_lt(i, U32.shr(U32.shr(n))))) : Array<U32>} =
    Equal.cong(Array<U32> & U32, Array<U32>,
      q => Arr.Arr.fst(Array<U32>, U32, q),
      Array.swap.go(U32, x2, U32.shr(n), i, v,
        U32.is_lt(i, U32.shr(U32.shr(n)))),
      Array.swap.go(U32, x1, U32.shr(n), i, v,
        U32.is_lt(i, U32.shr(U32.shr(n)))),
      Equal.cong(Array<U32>, Array<U32> & U32,
        z => Array.swap.go(U32, z, U32.shr(n), i, v,
               U32.is_lt(i, U32.shr(U32.shr(n)))),
        x2, x1, ex2))
  +hr1 = SC.scratch_tree_transport(p, base,
             Arr.Arr.fst(Array<U32>, U32,
               Array.swap.go(U32, x2, U32.shr(n), i, v,
                 U32.is_lt(i, U32.shr(U32.shr(n))))),
             Arr.Arr.fst(Array<U32>, U32,
               Array.swap.go(U32, x1, U32.shr(n), i, v,
                 U32.is_lt(i, U32.shr(U32.shr(n))))),
             SN.set(Nat.add(base, U32.to_nat(i)), v, xs), upto, earr, hr2)
  +hp1 = SC.set_lo(p, base, y1,
             Array.swap.go(U32, x1, U32.shr(n), i, v,
               U32.is_lt(i, U32.shr(U32.shr(n)))),
             xs, upto, Nat.add(base, U32.to_nat(i)), v, hr1, hpr1)
  +ey = Equal.cong(Array<U32>, Array<U32>,
      q => Arr.Arr.fst(Array<U32>, U32,
             Array.swap.lo(U32, q,
               Array.swap.go(U32, x1, U32.shr(n), i, v,
                 U32.is_lt(i, U32.shr(U32.shr(n)))))),
      y1, y, ey1)
  +ex = Equal.cong(Array<U32> & U32, Array<U32>,
      p2 => Arr.Arr.fst(Array<U32>, U32, Array.swap.lo(U32, y, p2)),
      Array.swap.go(U32, x1, U32.shr(n), i, v,
        U32.is_lt(i, U32.shr(U32.shr(n)))),
      Array.swap.go(U32, x, U32.shr(n), i, v,
        U32.is_lt(i, U32.shr(U32.shr(n)))),
      Equal.cong(Array<U32>, Array<U32> & U32,
        z => Array.swap.go(U32, z, U32.shr(n), i, v,
               U32.is_lt(i, U32.shr(U32.shr(n)))),
        x1, x, ex1))
  SC.scratch_tree_transport(1n+p, base,
    Arr.Arr.fst(Array<U32>, U32,
      Array.swap.lo(U32, y1,
        Array.swap.go(U32, x1, U32.shr(n), i, v,
          U32.is_lt(i, U32.shr(U32.shr(n)))))),
    Arr.Arr.fst(Array<U32>, U32,
      Array.swap.lo(U32, y,
        Array.swap.go(U32, x, U32.shr(n), i, v,
          U32.is_lt(i, U32.shr(U32.shr(n)))))),
    SN.set(Nat.add(base, U32.to_nat(i)), v, xs), upto,
    Equal.trans(Array<U32>,
      Arr.Arr.fst(Array<U32>, U32,
        Array.swap.lo(U32, y1,
          Array.swap.go(U32, x1, U32.shr(n), i, v,
            U32.is_lt(i, U32.shr(U32.shr(n)))))),
      Arr.Arr.fst(Array<U32>, U32,
        Array.swap.lo(U32, y,
          Array.swap.go(U32, x1, U32.shr(n), i, v,
            U32.is_lt(i, U32.shr(U32.shr(n)))))),
      Arr.Arr.fst(Array<U32>, U32,
        Array.swap.lo(U32, y,
          Array.swap.go(U32, x, U32.shr(n), i, v,
            U32.is_lt(i, U32.shr(U32.shr(n)))))),
      ey, ex),
    hp1)

def SC.set_hi_core(+p: Nat, +base: Nat, -x: Array<U32>, -y: Array<U32>,
    +xs: +List<U32>, +upto: Nat, +n: U32, +i: U32, +ip: U32, +v: U32,
    +hx: SC.ScratchTree(p, base, x, xs, upto),
    +hy: SC.ScratchTree(p, Nat.add(base, FT.FT.pow2(p)), y, xs, upto),
    +hw: {Nat.is_le(Nat.add(base, FT.FT.pow2(p)),
            Nat.add(base, U32.to_nat(i))) == True{} : Bool},
    +eidx: {Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip))
            == Nat.add(base, U32.to_nat(i)) : Nat},
    dx: &x1: Array<U32> -> &x2: Array<U32> ->
        {x1 == x : Array<U32>} & {x2 == x1 : Array<U32>},
    dy: &y1: Array<U32> -> &y2: Array<U32> ->
        {y1 == y : Array<U32>} & {y2 == y1 : Array<U32>},
    ih: @y3: Array<U32> -> SC.ScratchTree(p, Nat.add(base, FT.FT.pow2(p)),
          y3, xs, upto) ->
        SC.ScratchTree(p, Nat.add(base, FT.FT.pow2(p)),
          Arr.Arr.fst(Array<U32>, U32,
            Array.swap.go(U32, y3, U32.shr(n), ip, v,
              U32.is_lt(ip, U32.shr(U32.shr(n))))),
          SN.set(Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip)), v, xs),
          upto)) ->
  SC.ScratchTree(1n+p, base,
    Arr.Arr.fst(Array<U32>, U32,
      Array.swap.hi(U32, x,
        Array.swap.go(U32, y, U32.shr(n), ip, v,
          U32.is_lt(ip, U32.shr(U32.shr(n)))))),
    SN.set(Nat.add(base, U32.to_nat(i)), v, xs), upto):
  (x1, d2) = dx
  (x2, pe) = d2
  (+ex1, +ex2) = pe
  (y1, e2) = dy
  (y2, qe) = e2
  (+ey1, +ey2) = qe
  +ey2y : {y2 == y : Array<U32>} =
    Equal.trans(Array<U32>, y2, y1, y, ey2, ey1)
  +hy2 = SC.scratch_tree_transport(p, Nat.add(base, FT.FT.pow2(p)), y, y2, xs,
            upto, Equal.sym(Array<U32>, y2, y, ey2y), hy)
  +hr2 = ih(y2, hy2)
  +hx1 = SC.scratch_tree_transport(p, base, x, x1, xs, upto,
            Equal.sym(Array<U32>, x1, x, ex1), hx)
  +hpl1 = SC.other_ge(p, base, x1, xs, upto, Nat.add(base, U32.to_nat(i)), v,
             hw, hx1)
  +earr = Equal.cong(Array<U32> & U32, Array<U32>,
      q => Arr.Arr.fst(Array<U32>, U32, q),
      Array.swap.go(U32, y2, U32.shr(n), ip, v,
        U32.is_lt(ip, U32.shr(U32.shr(n)))),
      Array.swap.go(U32, y1, U32.shr(n), ip, v,
        U32.is_lt(ip, U32.shr(U32.shr(n)))),
      Equal.cong(Array<U32>, Array<U32> & U32,
        z => Array.swap.go(U32, z, U32.shr(n), ip, v,
               U32.is_lt(ip, U32.shr(U32.shr(n)))),
        y2, y1, ey2))
  +hr1 = SC.scratch_tree_transport(p, Nat.add(base, FT.FT.pow2(p)),
             Arr.Arr.fst(Array<U32>, U32,
               Array.swap.go(U32, y2, U32.shr(n), ip, v,
                 U32.is_lt(ip, U32.shr(U32.shr(n))))),
             Arr.Arr.fst(Array<U32>, U32,
               Array.swap.go(U32, y1, U32.shr(n), ip, v,
                 U32.is_lt(ip, U32.shr(U32.shr(n))))),
             SN.set(Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip)), v,
               xs),
             upto, earr, hr2)
  +eg : {SN.set(Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip)), v, xs)
         == SN.set(Nat.add(base, U32.to_nat(i)), v, xs) : +List<U32>} =
    Equal.cong(Nat, +List<U32>, z => SN.set(z, v, xs),
      Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip)),
      Nat.add(base, U32.to_nat(i)), eidx)
  +hr = SC.scratch_tree_ghost(p, Nat.add(base, FT.FT.pow2(p)),
           Arr.Arr.fst(Array<U32>, U32,
             Array.swap.go(U32, y1, U32.shr(n), ip, v,
               U32.is_lt(ip, U32.shr(U32.shr(n))))),
           SN.set(Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip)), v, xs),
           SN.set(Nat.add(base, U32.to_nat(i)), v, xs), upto, eg, hr1)
  +hp1 = SC.set_hi(p, base, x1,
             Array.swap.go(U32, y1, U32.shr(n), ip, v,
               U32.is_lt(ip, U32.shr(U32.shr(n)))),
             xs, upto, Nat.add(base, U32.to_nat(i)), v, hpl1, hr)
  +ey = Equal.cong(Array<U32>, Array<U32>,
      q => Arr.Arr.fst(Array<U32>, U32,
             Array.swap.hi(U32, x1,
               Array.swap.go(U32, q, U32.shr(n), ip, v,
                 U32.is_lt(ip, U32.shr(U32.shr(n)))))),
      y1, y, ey1)
  +ex = Equal.cong(Array<U32>, Array<U32>,
      q => Arr.Arr.fst(Array<U32>, U32,
             Array.swap.hi(U32, q,
               Array.swap.go(U32, y, U32.shr(n), ip, v,
                 U32.is_lt(ip, U32.shr(U32.shr(n)))))),
      x1, x, ex1)
  SC.scratch_tree_transport(1n+p, base,
    Arr.Arr.fst(Array<U32>, U32,
      Array.swap.hi(U32, x1,
        Array.swap.go(U32, y1, U32.shr(n), ip, v,
          U32.is_lt(ip, U32.shr(U32.shr(n)))))),
    Arr.Arr.fst(Array<U32>, U32,
      Array.swap.hi(U32, x,
        Array.swap.go(U32, y, U32.shr(n), ip, v,
          U32.is_lt(ip, U32.shr(U32.shr(n)))))),
    SN.set(Nat.add(base, U32.to_nat(i)), v, xs), upto,
    Equal.trans(Array<U32>,
      Arr.Arr.fst(Array<U32>, U32,
        Array.swap.hi(U32, x1,
          Array.swap.go(U32, y1, U32.shr(n), ip, v,
            U32.is_lt(ip, U32.shr(U32.shr(n)))))),
      Arr.Arr.fst(Array<U32>, U32,
        Array.swap.hi(U32, x1,
          Array.swap.go(U32, y, U32.shr(n), ip, v,
            U32.is_lt(ip, U32.shr(U32.shr(n)))))),
      Arr.Arr.fst(Array<U32>, U32,
        Array.swap.hi(U32, x,
          Array.swap.go(U32, y, U32.shr(n), ip, v,
            U32.is_lt(ip, U32.shr(U32.shr(n)))))),
      ey, ex),
    hp1)

# The recursive write, mirroring `Array.swap.go`.  `n` is the runtime block size
# the caller passes down and `en` records `n == 2^d`; `hlen` says the ghost list
# is long enough for the whole region, which the leaf needs to know the written
# cell exists in the list.
def SC.set_go(+d: Nat, +base: Nat, a: Array<U32>, +xs: +List<U32>,
    +upto: Nat, +n: U32, +i: U32, +v: U32, z: Bool,
    +en: {n == Arr.Arr.pow2_u32(d) : U32},
    +ez: {z == U32.is_lt(i, U32.shr(n)) : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +zi: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +ht: SC.ScratchTree(d, base, a, xs, upto),
    +hi: {Nat.is_lt(Nat.add(base, U32.to_nat(i)), upto) == True{} : Bool},
    +hlen: {Nat.is_le(upto, SN.len(xs)) == True{} : Bool}) ->
  SC.ScratchTree(d, base,
    Arr.Arr.fst(Array<U32>, U32, Array.swap.go(U32, a, n, i, v, z)),
    SN.set(Nat.add(base, U32.to_nat(i)), v, xs), upto):
  match d:
    case 0n:
      match a:
        case ALeaf{old}:
          +ei0 : {i == 0 : U32} = Arr.Arr.u32_eq_zero(i, zi)
          +etn : {U32.to_nat(i) == 0n : Nat} =
            Equal.cong(U32, Nat, U32.to_nat, i, 0, ei0)
          +eidx : {Nat.add(base, U32.to_nat(i)) == base : Nat} =
            Equal.trans(Nat, Nat.add(base, U32.to_nat(i)), Nat.add(base, 0n),
              base,
              Equal.cong(Nat, Nat, z2 => Nat.add(base, z2), U32.to_nat(i), 0n,
                etn),
              NatProof.NatPrf.add_zero(base))
          +hbase : {Nat.is_lt(base, upto) == True{} : Bool} =
            Equal.trans(Bool, Nat.is_lt(base, upto),
              Nat.is_lt(Nat.add(base, U32.to_nat(i)), upto), True{},
              Equal.cong(Nat, Bool, z2 => Nat.is_lt(z2, upto), base,
                Nat.add(base, U32.to_nat(i)),
                Equal.sym(Nat, Nat.add(base, U32.to_nat(i)), base, eidx)),
              hi)
          +hlenlt : {Nat.is_lt(base, SN.len(xs)) == True{} : Bool} =
            NatProof.Nat.is_lt_le_trans(base, upto, SN.len(xs), hbase, hlen)
          +hinb : {SN.inb(base, xs) == True{} : Bool} =
            SN.inb_of_lt_len(xs, base, hlenlt)
          SC.set_leaf(base, upto, xs, Nat.add(base, U32.to_nat(i)), v, old,
            eidx, hinb, Nat.is_lt(base, upto), ht)
        case ANode{x2, y2}:
          Empty.absurd(
            SC.ScratchTree(0n, base,
              Arr.Arr.fst(Array<U32>, U32,
                Array.swap.go(U32, ANode{x2, y2}, n, i, v, z)),
              SN.set(Nat.add(base, U32.to_nat(i)), v, xs), upto), ht)
    case 1n++p:
      match a:
        case ALeaf{v0}:
          Empty.absurd(
            SC.ScratchTree(1n+p, base,
              Arr.Arr.fst(Array<U32>, U32,
                Array.swap.go(U32, ALeaf{v0}, n, i, v, z)),
              SN.set(Nat.add(base, U32.to_nat(i)), v, xs), upto), ht)
        case ANode{x, y}:
          match z:
            case True{}:
              Arr.DPair{+hx, +hy} = ht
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
              SC.set_lo_core(p, base, x, y, xs, upto, n, i, v, hx, hy, hw,
                Arr.Arr.dup(U32, x), Arr.Arr.dup(U32, y),
                x3 => hx3 =>
                  SC.set_go(p, base, x3, xs, upto, U32.shr(n), i, v,
                    U32.is_lt(i, U32.shr(U32.shr(n))), eshr, {==}, plt,
                    zip, hx3, hi, hlen))
            case False{}:
              Arr.DPair{+hx, +hy} = ht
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
                  SN.le_add_r(FT.FT.pow2(p), U32.to_nat(ip)))
              +hw : {Nat.is_le(Nat.add(base, FT.FT.pow2(p)),
                       Nat.add(base, U32.to_nat(i))) == True{} : Bool} =
                NatProof.Nat.is_le_add_l(FT.FT.pow2(p), U32.to_nat(i), base,
                  hle)
              +hin2 : {Nat.is_lt(Nat.add(Nat.add(base, FT.FT.pow2(p)),
                         U32.to_nat(ip)), upto) == True{} : Bool} =
                Equal.trans(Bool,
                  Nat.is_lt(Nat.add(Nat.add(base, FT.FT.pow2(p)),
                    U32.to_nat(ip)), upto),
                  Nat.is_lt(Nat.add(base, U32.to_nat(i)), upto), True{},
                  Equal.cong(Nat, Bool, z2 => Nat.is_lt(z2, upto),
                    Nat.add(Nat.add(base, FT.FT.pow2(p)), U32.to_nat(ip)),
                    Nat.add(base, U32.to_nat(i)), eidx),
                  hi)
              SC.set_hi_core(p, base, x, y, xs, upto, n, i, ip, v, hx, hy,
                hw, eidx, Arr.Arr.dup(U32, x), Arr.Arr.dup(U32, y),
                y3 => hy3 =>
                  SC.set_go(p, Nat.add(base, FT.FT.pow2(p)), y3, xs, upto,
                    U32.shr(n), ip, v,
                    U32.is_lt(ip, U32.shr(U32.shr(n))), eshr, {==}, plt,
                    zip, hy3, hin2, hlen))

def SC.set(+d: Nat, +base: Nat, a: Array<U32>, +xs: +List<U32>,
    +upto: Nat, +i: U32, +v: U32, z: Bool,
    +ez: {z == U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))) : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +zi: {Arr.Arr.u32_zero_from(d, i) == True{} : Bool},
    +ht: SC.ScratchTree(d, base, a, xs, upto),
    +hi: {Nat.is_lt(Nat.add(base, U32.to_nat(i)), upto) == True{} : Bool},
    +hlen: {Nat.is_le(upto, SN.len(xs)) == True{} : Bool}) ->
  SC.ScratchTree(d, base,
    Arr.Arr.fst(Array<U32>, U32,
      Array.swap.go(U32, a, Arr.Arr.pow2_u32(d), i, v, z)),
    SN.set(Nat.add(base, U32.to_nat(i)), v, xs), upto):
  SC.set_go(d, base, a, xs, upto, Arr.Arr.pow2_u32(d), i, v, z,
    {==}, ez, hlt, zi, ht, hi, hlen)
