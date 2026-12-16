# Meaning of the search array for the lower-bound proof of the fast search.
#
# The search keeps everything in one Array<U32>. This module says what its
# cells mean (which candidate ids a set region holds, what a transposition
# table entry claims) and proves the facts that let a lookup reuse a stored
# lower bound. See design notes in docs/proofs.md ("Fast path").
#
# Arrays are linear in Bend, so the predicates speak about the array's Data
# view (proofs/fast_view.bend), which can be used any number of times.
import Base
import ../src/tree.bend as Tree
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_view.bend as EV
import ./fast_glue.bend as FG
import ../src/fast/geo.bend as Geo

# The value at index i of the array's view (EV.view of the search array).
def EP.rd(+a: EV.EV.Tr, +i: U32) -> U32:
  EV.EV.vget(a, i)

# Index off + j.
def EP.at(+off: U32, +j: Nat) -> U32:
  U32.add(off, U32.from_nat(j))

# The cells off + j, off + j + 1, ... hold the ids xs.
def EP.CellsFrom(+a: EV.EV.Tr, +off: U32, +j: Nat, xs: +List<U32>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, +t}:
      {EP.rd(a, EP.at(off, j)) == x : U32} & EP.CellsFrom(a, off, 1n+j, t)

# Candidate id -> word, and a whole id list -> word list.
def EP.word_of(+C: +List<+List<Nat>>, +id: U32) -> Maybe<&2, +List<Nat>>:
  List.get(&2, +List<Nat>, C, U32.to_nat(id))

def EP.decode_cons(mw: Maybe<&2, +List<Nat>>, mr: Maybe<&2, +List<+List<Nat>>>) ->
  Maybe<&2, +List<+List<Nat>>>:
  match mw:
    case None{}:
      None{}
    case Some{+w}:
      match mr:
        case None{}:
          None{}
        case Some{+r}:
          Some{w <> r}

def EP.decode(+C: +List<+List<Nat>>, ids: +List<U32>) ->
  Maybe<&2, +List<+List<Nat>>>:
  match ids:
    case Nil{}:
      Some{Nil{}}
    case Con{+id, +t}:
      EP.decode_cons(EP.word_of(C, id), EP.decode(C, t))

# ---------------------------------------------------------------------------
# Cells determine the id list
# ---------------------------------------------------------------------------

def EP.cells_unique(+a: EV.EV.Tr, -off: U32,
    +xs: +List<U32>, +ys: +List<U32>, -j: Nat,
    hx: EP.CellsFrom(a, off, j, xs), hy: EP.CellsFrom(a, off, j, ys),
    +hl: {List.length(&2, U32, xs) == List.length(&2, U32, ys) : Nat}) ->
  {xs == ys : +List<U32>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +yt}:
      Empty.absurd({Nil{} == y <> yt : +List<U32>},
        NatProof.NatPrf.zero_ne_succ(List.length(&2, U32, yt), hl))
    case Con{+x, +xt} Nil{}:
      Empty.absurd({x <> xt == Nil{} : +List<U32>},
        NatProof.NatPrf.zero_ne_succ(List.length(&2, U32, xt),
          Equal.sym(Nat, List.length(&2, U32, x <> xt), 0n, hl)))
    case Con{+x, +xt} Con{+y, +yt}:
      (ex, hxt) = hx
      (ey, hyt) = hy
      +exy : {x == y : U32} =
        Equal.trans(U32, x, EP.rd(a, EP.at(off, j)), y,
          Equal.sym(U32, EP.rd(a, EP.at(off, j)), x, ex), ey)
      +et : {xt == yt : +List<U32>} =
        EP.cells_unique(a, off, xt, yt, 1n+j, hxt, hyt,
          NatProof.NatPrf.pred_succ(List.length(&2, U32, xt),
            List.length(&2, U32, yt), hl))
      Equal.trans(+List<U32>, x <> xt, y <> xt, y <> yt,
        Equal.cong(U32, +List<U32>, z => z <> xt, x, y, exy),
        Equal.cong(+List<U32>, +List<U32>, z => y <> z, xt, yt, et))

# ---------------------------------------------------------------------------
# Small Nat order facts
# ---------------------------------------------------------------------------

def EP.lt_of_succ_le(+x: Nat, +n: Nat,
    +h: {Nat.is_le(1n+x, n) == True{} : Bool}) ->
  {Nat.is_lt(x, n) == True{} : Bool}:
  match x n:
    case 0n 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 0n 1n+np:
      {==}
    case 1n+xp 0n:
      Empty.absurd({Nat.is_lt(1n+xp, 0n) == True{} : Bool},
        Logic.Proof.false_ne_true(h))
    case 1n+xp 1n+np:
      EP.lt_of_succ_le(xp, np, h)

def EP.le_add(+j: Nat, +l: Nat) -> {Nat.is_le(j, Nat.add(j, l)) == True{} : Bool}:
  match j:
    case 0n:
      NatProof.Nat.is_le_zero_l(l)
    case 1n+jp:
      EP.le_add(jp, l)

# ---------------------------------------------------------------------------
# Equal cells carry an id list from one region to another
# ---------------------------------------------------------------------------

# Cells ss + j .. ss + j + k - 1 equal run + j .. run + j + k - 1.
def EP.EqFrom(+a: EV.EV.Tr, -ss: U32, -run: U32, -j: Nat, k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+kp:
      {EP.rd(a, EP.at(ss, j)) == EP.rd(a, EP.at(run, j)) : U32} &
      EP.EqFrom(a, ss, run, 1n+j, kp)

def EP.cells_transfer(+a: EV.EV.Tr, -ss: U32, -run: U32, +xs: +List<U32>,
    -j: Nat, hx: EP.CellsFrom(a, run, j, xs),
    he: EP.EqFrom(a, ss, run, j, List.length(&2, U32, xs))) ->
  EP.CellsFrom(a, ss, j, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (ex, ht) = hx
      (e0, et) = he
      (Equal.trans(U32, EP.rd(a, EP.at(ss, j)), EP.rd(a, EP.at(run, j)), x,
         e0, ex),
       EP.cells_transfer(a, ss, run, t, 1n+j, ht, et))

def EP.unsome(m: Maybe<&2, +List<+List<Nat>>>) -> +List<+List<Nat>>:
  match m:
    case None{}:
      Nil{}
    case Some{+x}:
      x

# A table hit: the stored run equals the current set cell by cell, so the
# stored lower bound for the run's words is one for the current set.
def EP.hit_lb(+a: EV.EV.Tr, -ss: U32, -run: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    -S: +List<+List<Nat>>, -W: +List<+List<Nat>>,
    +ids_s: +List<U32>, +ids_w: +List<U32>, -v: Nat,
    hs: EP.CellsFrom(a, ss, 0n, ids_s), hw: EP.CellsFrom(a, run, 0n, ids_w),
    +hl: {List.length(&2, U32, ids_s) == List.length(&2, U32, ids_w) : Nat},
    he: EP.EqFrom(a, ss, run, 0n, List.length(&2, U32, ids_w)),
    +hds: {EP.decode(C, ids_s) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    +hdw: {EP.decode(C, ids_w) == Some{W} : Maybe<&2, +List<+List<Nat>>>},
    lbw: FG.FG.LB(G, W, v)) ->
  FG.FG.LB(G, S, v):
  +eids : {ids_s == ids_w : +List<U32>} =
    EP.cells_unique(a, ss, ids_s, ids_w, 0n, hs,
      EP.cells_transfer(a, ss, run, ids_w, 0n, hw, he), hl)
  +esw : {Some{S} == Some{W} : Maybe<&2, +List<+List<Nat>>>} =
    Equal.trans(Maybe<&2, +List<+List<Nat>>>, Some{S}, EP.decode(C, ids_s), Some{W},
      Equal.sym(Maybe<&2, +List<+List<Nat>>>, EP.decode(C, ids_s), Some{S}, hds),
      Equal.trans(Maybe<&2, +List<+List<Nat>>>, EP.decode(C, ids_s),
        EP.decode(C, ids_w), Some{W},
        Equal.cong(+List<U32>, Maybe<&2, +List<+List<Nat>>>, x => EP.decode(C, x),
          ids_s, ids_w, eids),
        hdw))
  +ews : {W == S : +List<+List<Nat>>} =
    Equal.sym(+List<+List<Nat>>, S, W,
      Equal.cong(Maybe<&2, +List<+List<Nat>>>, +List<+List<Nat>>, EP.unsome,
        Some{S}, Some{W}, esw))
  %ews : FG.FG.LB(G, _, v)
  lbw

# ---------------------------------------------------------------------------
# Transposition table entries
# ---------------------------------------------------------------------------
#
# A bucket is 8 cells at off_tt + 8 b: two slots of [key 1, key 2, packed,
# witness]. packed = value (bits 0..17) | exact (bit 18) | n << 19. A nonzero
# witness w names the run of n candidate ids at off_wit + w - 1 that produced
# the entry. Keys are not part of the meaning: a lookup uses an entry only
# after comparing the run with its own set.

def EP.pk_n(+pk: U32) -> Nat:
  U32.to_nat(U32.shrn(pk, 19n))

def EP.pk_val(+pk: U32) -> Nat:
  U32.to_nat(U32.and(pk, 262143))

def EP.run_off(+woff: U32, +w: U32) -> U32:
  U32.sub(U32.add(woff, w), 1)

# What a slot at cell s claims, when its witness is nonzero: its run decodes
# to a set W of n words, and no valid tree for W costs less than its value.
def EP.SlotOk(+a: EV.EV.Tr, -s: U32, -woff: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>) -> Type:
  @hw: {U32.is_eq(EP.rd(a, U32.add(s, 3)), 0) == False{} : Bool} ->
  Sigma<&2, &1, +List<U32>, ids =>
    EP.CellsFrom(a, EP.run_off(woff, EP.rd(a, U32.add(s, 3))), 0n, ids) &
    {List.length(&2, U32, ids) == EP.pk_n(EP.rd(a, U32.add(s, 2))) : Nat} &
    Sigma<&2, &1, +List<+List<Nat>>, W =>
      {EP.decode(C, ids) == Some{W} : Maybe<&2, +List<+List<Nat>>>} &
      FG.FG.LB(G, W, EP.pk_val(EP.rd(a, U32.add(s, 2))))>>

def EP.bucket(+c: U32, +gg: U32, +b: U32) -> U32:
  U32.add(Geo.off_tt(c, gg), U32.mul(b, 8))

# Every slot of every bucket keeps its claim.
def EP.TTOk(+a: EV.EV.Tr, -c: U32, -gg: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>) -> Type:
  @b: U32 -> {U32.is_lt(b, Geo.ttb(c)) == True{} : Bool} ->
    EP.SlotOk(a, EP.bucket(c, gg, b), Geo.off_wit(c, gg), G, C) &
    EP.SlotOk(a, U32.add(EP.bucket(c, gg, b), 4), Geo.off_wit(c, gg), G, C)

def EP.eqfrom_len(+a: EV.EV.Tr, -ss: U32, -run: U32, -k1: Nat, -k2: Nat,
    +e: {k1 == k2 : Nat}, he: EP.EqFrom(a, ss, run, 0n, k1)) ->
  EP.EqFrom(a, ss, run, 0n, k2):
  %e : EP.EqFrom(a, ss, run, 0n, _)
  he

def EP.slot_hit_w(+a: EV.EV.Tr, -ss: U32, -run: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    -S: +List<+List<Nat>>, +ids_s: +List<U32>, +ids_w: +List<U32>,
    -v: Nat, hs: EP.CellsFrom(a, ss, 0n, ids_s), hw: EP.CellsFrom(a, run, 0n, ids_w),
    +hl: {List.length(&2, U32, ids_s) == List.length(&2, U32, ids_w) : Nat},
    he: EP.EqFrom(a, ss, run, 0n, List.length(&2, U32, ids_w)),
    +hds: {EP.decode(C, ids_s) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    sig: Sigma<&2, &1, +List<+List<Nat>>, W =>
      {EP.decode(C, ids_w) == Some{W} : Maybe<&2, +List<+List<Nat>>>} &
      FG.FG.LB(G, W, v)>) ->
  FG.FG.LB(G, S, v):
  (W, rest) = sig
  (hdw, lbw) = rest
  EP.hit_lb(a, ss, run, G, C, S, W, ids_s, ids_w, v, hs, hw, hl, he, hds, hdw,
    lbw)

def EP.slot_hit_rest(+a: EV.EV.Tr, -ss: U32, -run: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    -S: +List<+List<Nat>>, +ids_s: +List<U32>, +ids_w: +List<U32>,
    -n: Nat, -v: Nat,
    hs: EP.CellsFrom(a, ss, 0n, ids_s),
    +hls: {List.length(&2, U32, ids_s) == n : Nat},
    +hds: {EP.decode(C, ids_s) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    he: EP.EqFrom(a, ss, run, 0n, n),
    rest: EP.CellsFrom(a, run, 0n, ids_w) &
      {List.length(&2, U32, ids_w) == n : Nat} &
      Sigma<&2, &1, +List<+List<Nat>>, W =>
        {EP.decode(C, ids_w) == Some{W} : Maybe<&2, +List<+List<Nat>>>} &
        FG.FG.LB(G, W, v)>) ->
  FG.FG.LB(G, S, v):
  (hw, rest2) = rest
  (+hlw, sig) = rest2
  +hl : {List.length(&2, U32, ids_s) == List.length(&2, U32, ids_w) : Nat} =
    Equal.trans(Nat, List.length(&2, U32, ids_s), n, List.length(&2, U32, ids_w),
      hls, Equal.sym(Nat, List.length(&2, U32, ids_w), n, hlw))
  EP.slot_hit_w(a, ss, run, G, C, S, ids_s, ids_w, v, hs, hw, hl,
    EP.eqfrom_len(a, ss, run, n, List.length(&2, U32, ids_w),
      Equal.sym(Nat, List.length(&2, U32, ids_w), n, hlw), he),
    hds, sig)

# A slot hit for the current set S (cells ss, ids ids_s): the slot's witness
# is nonzero, its n is |S|, and the run equals the set cell by cell.
def EP.slot_hit_go(+a: EV.EV.Tr, -ss: U32, -run: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    -S: +List<+List<Nat>>, +ids_s: +List<U32>, -n: Nat, -v: Nat,
    hs: EP.CellsFrom(a, ss, 0n, ids_s),
    +hls: {List.length(&2, U32, ids_s) == n : Nat},
    +hds: {EP.decode(C, ids_s) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    he: EP.EqFrom(a, ss, run, 0n, n),
    sig: Sigma<&2, &1, +List<U32>, ids =>
      EP.CellsFrom(a, run, 0n, ids) &
      {List.length(&2, U32, ids) == n : Nat} &
      Sigma<&2, &1, +List<+List<Nat>>, W =>
        {EP.decode(C, ids) == Some{W} : Maybe<&2, +List<+List<Nat>>>} &
        FG.FG.LB(G, W, v)>>) ->
  FG.FG.LB(G, S, v):
  (ids_w, rest) = sig
  EP.slot_hit_rest(a, ss, run, G, C, S, ids_s, ids_w, n, v, hs, hls, hds, he,
    rest)

# A probe that finds a slot with a nonzero witness, the right n, and a run
# equal to the current set gets the slot's value as a lower bound for the set.
def EP.slot_hit(+a: EV.EV.Tr, -s: U32, -woff: U32, -ss: U32,
    -G: +List<+List<Nat>>, -C: +List<+List<Nat>>,
    -S: +List<+List<Nat>>, +ids_s: +List<U32>,
    ok: EP.SlotOk(a, s, woff, G, C),
    +hw: {U32.is_eq(EP.rd(a, U32.add(s, 3)), 0) == False{} : Bool},
    hs: EP.CellsFrom(a, ss, 0n, ids_s),
    +hls: {List.length(&2, U32, ids_s) == EP.pk_n(EP.rd(a, U32.add(s, 2))) : Nat},
    +hds: {EP.decode(C, ids_s) == Some{S} : Maybe<&2, +List<+List<Nat>>>},
    he: EP.EqFrom(a, ss, EP.run_off(woff, EP.rd(a, U32.add(s, 3))), 0n,
          EP.pk_n(EP.rd(a, U32.add(s, 2))))) ->
  FG.FG.LB(G, S, EP.pk_val(EP.rd(a, U32.add(s, 2)))):
  EP.slot_hit_go(a, ss, EP.run_off(woff, EP.rd(a, U32.add(s, 3))), G, C, S,
    ids_s, EP.pk_n(EP.rd(a, U32.add(s, 2))), EP.pk_val(EP.rd(a, U32.add(s, 2))),
    hs, hls, hds, he, ok(hw))
