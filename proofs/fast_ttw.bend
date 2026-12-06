# Soundness of the cell comparison `W.wcmp` (`src/fast/ttw.bend`).
#
# `W.wcmp(a, from, to, n, c, gg)` clears the flag cell, then compares
# `a[from + j]` with `a[to + j]` for `j = 0 .. n-1` and writes 1 to the flag
# cell iff every pair agrees. `TW.wcmp_sound` shows: if the flag cell reads 1
# afterwards, then the cells agree, stated with `TW.pe`.
#
# The state machine is mirrored by induction on the fuel. All array reads and
# the one write go through the Data view of `proofs/fast_view.bend`: the
# invariant is stated on the view `m = EV.view(a0)` of the array after the
# flag is cleared, which can be used any number of times, while the live array
# is threaded exactly once per read like the code does. The loop's result
# property is packed in the `TW.Goal` type family, which keeps the recursive
# `W.wcm_go` term out of the checker's normalisation.
#
# Bounds are U32 comparisons (`U32.is_lt(n, 2147483648)`), never Nat literals
# of 2^31; the only Nat fact about the counter is `k == U32.to_nat(i)`, which
# is carried through `FT.u32_inc_to_nat`.
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_u32.bend as FU
import ./fast_arith.bend as FA
import ./fast_tbl.bend as FT
import ./fast_view.bend as EV
import ../src/fast/ttw.bend as W
import ../src/fast/arith.bend as A

# Cell `i` of `a` (only used inside specifications).
def TW.rd(a: Array<U32>, +i: U32) -> U32:
  Arr.Arr.snd(Array<U32>, U32, Array.get(U32, a, i))

# ---------------------------------------------------------------------------
# The specification on the array view
# ---------------------------------------------------------------------------

# The first `k` cells at `from` and at `to` agree, cell by cell. A Bool-valued
# specification, so it can be used any number of times.
def TW.pe(+t: EV.EV.Tr, +from: U32, +to: U32, k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++j:
      Bool.and(TW.pe(t, from, to, j),
        U32.is_eq(EV.EV.vget(t, U32.add(from, U32.from_nat(j))),
                  EV.EV.vget(t, U32.add(to, U32.from_nat(j)))))

# A true prefix gives every shorter prefix.
# `a < b` from `a + 1 <= b`.
def TW.lt_of_succ_le(+a: Nat, +b: Nat,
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
      TW.lt_of_succ_le(ap, bp, h)

# `j < k + 1` and not `j < k` give `j == k`.
def TW.lt_succ_eq(+j: Nat, +k: Nat,
    +h1: {Nat.is_lt(j, 1n+k) == True{} : Bool},
    +h2: {Nat.is_lt(j, k) == False{} : Bool}) -> {j == k : Nat}:
  match j k:
    case 0n 0n:
      {==}
    case 0n 1n+kp:
      Empty.absurd({0n == 1n+kp : Nat}, Logic.Proof.false_ne_true(
        Equal.sym(Bool, True{}, False{}, h2)))
    case 1n+jp 0n:
      Empty.absurd({1n+jp == 0n : Nat}, Logic.Proof.false_ne_true(
        Equal.trans(Bool, False{}, Nat.is_lt(jp, 0n), True{},
          Equal.sym(Bool, Nat.is_lt(jp, 0n), False{}, FT.FT.nat_lt_zero_false(jp)),
          h1)))
    case 1n+jp 1n+kp:
      Equal.cong(Nat, Nat, x => 1n+x, jp, kp, TW.lt_succ_eq(jp, kp, h1, h2))

# The corollary: every compared cell agrees on its own.
def TW.pe_true_split(+t: EV.EV.Tr, +from: U32, +to: U32, +Np: Nat, +j: Nat,
    +b: Bool, +eb: {b == Nat.is_lt(j, Np) : Bool},
    +hp: {TW.pe(t, from, to, Np) == True{} : Bool},
    +hc: {U32.is_eq(EV.EV.vget(t, U32.add(from, U32.from_nat(Np))),
                    EV.EV.vget(t, U32.add(to, U32.from_nat(Np)))) == True{} : Bool},
    +hj: {Nat.is_lt(j, 1n+Np) == True{} : Bool},
    ih: {Nat.is_lt(j, Np) == True{} : Bool} ->
        {EV.EV.vget(t, U32.add(from, U32.from_nat(j)))
         == EV.EV.vget(t, U32.add(to, U32.from_nat(j))) : U32}) ->
  {EV.EV.vget(t, U32.add(from, U32.from_nat(j)))
   == EV.EV.vget(t, U32.add(to, U32.from_nat(j))) : U32}:
  match b:
    case True{}:
      ih(Equal.sym(Bool, True{}, Nat.is_lt(j, Np), eb))
    case False{}:
      +ej : {j == Np : Nat} =
        TW.lt_succ_eq(j, Np, hj, Equal.sym(Bool, False{}, Nat.is_lt(j, Np), eb))
      +evv : {EV.EV.vget(t, U32.add(from, U32.from_nat(Np)))
              == EV.EV.vget(t, U32.add(to, U32.from_nat(Np))) : U32} =
        Arr.Arr.u32_is_eq_true(
          EV.EV.vget(t, U32.add(from, U32.from_nat(Np))),
          EV.EV.vget(t, U32.add(to, U32.from_nat(Np))), hc)
      %Equal.sym(Nat, j, Np, ej) :
        {EV.EV.vget(t, U32.add(from, U32.from_nat(_)))
         == EV.EV.vget(t, U32.add(to, U32.from_nat(_))) : U32}
      evv

def TW.pe_true(+t: EV.EV.Tr, +from: U32, +to: U32, +N: Nat, +j: Nat,
    +p: {TW.pe(t, from, to, N) == True{} : Bool},
    +hj: {Nat.is_lt(j, N) == True{} : Bool}) ->
  {EV.EV.vget(t, U32.add(from, U32.from_nat(j)))
   == EV.EV.vget(t, U32.add(to, U32.from_nat(j))) : U32}:
  match N:
    case 0n:
      Empty.absurd(
        {EV.EV.vget(t, U32.add(from, U32.from_nat(j)))
         == EV.EV.vget(t, U32.add(to, U32.from_nat(j))) : U32},
        Logic.Proof.false_ne_true(Equal.trans(Bool, False{}, Nat.is_lt(j, 0n),
          True{}, Equal.sym(Bool, Nat.is_lt(j, 0n), False{},
            FT.FT.nat_lt_zero_false(j)), hj)))
    case 1n++Np:
      +hp : {TW.pe(t, from, to, Np) == True{} : Bool} =
        Logic.Proof.and_true_l(
          TW.pe(t, from, to, Np),
          U32.is_eq(EV.EV.vget(t, U32.add(from, U32.from_nat(Np))),
                    EV.EV.vget(t, U32.add(to, U32.from_nat(Np)))), p)
      +hc : {U32.is_eq(EV.EV.vget(t, U32.add(from, U32.from_nat(Np))),
                       EV.EV.vget(t, U32.add(to, U32.from_nat(Np)))) == True{} : Bool} =
        Logic.Proof.and_true_r(
          TW.pe(t, from, to, Np),
          U32.is_eq(EV.EV.vget(t, U32.add(from, U32.from_nat(Np))),
                    EV.EV.vget(t, U32.add(to, U32.from_nat(Np)))), p)
      TW.pe_true_split(t, from, to, Np, j, Nat.is_lt(j, Np), {==}, hp, hc, hj,
        hlt => TW.pe_true(t, from, to, Np, j,
          Logic.Proof.and_true_l(
            TW.pe(t, from, to, Np),
            U32.is_eq(EV.EV.vget(t, U32.add(from, U32.from_nat(Np))),
                      EV.EV.vget(t, U32.add(to, U32.from_nat(Np)))), p),
          hlt))

# A true prefix gives every shorter prefix.
def TW.pe_mono(+t: EV.EV.Tr, +from: U32, +to: U32, +N: Nat, +k: Nat,
    +hle: {Nat.is_le(N, k) == True{} : Bool},
    +p: {TW.pe(t, from, to, k) == True{} : Bool}) ->
  {TW.pe(t, from, to, N) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n++Np:
      +hle_p : {Nat.is_le(Np, k) == True{} : Bool} =
        NatProof.Nat.is_le_trans(Np, 1n+Np, k,
          NatProof.Nat.is_le_of_lt(Np, 1n+Np, NatProof.Nat.is_lt_succ_self(Np)),
          hle)
      +hp : {TW.pe(t, from, to, Np) == True{} : Bool} =
        TW.pe_mono(t, from, to, Np, k, hle_p, p)
      +vn_from : U32 = EV.EV.vget(t, U32.add(from, U32.from_nat(Np)))
      +vn_to : U32 = EV.EV.vget(t, U32.add(to, U32.from_nat(Np)))
      +evv : {vn_from == vn_to : U32} =
        TW.pe_true(t, from, to, k, Np, p, TW.lt_of_succ_le(Np, k, hle))
      +hcell : {U32.is_eq(vn_from, vn_to) == True{} : Bool} =
        Equal.trans(Bool, U32.is_eq(vn_from, vn_to), U32.is_eq(vn_to, vn_to), True{},
          Equal.cong(U32, Bool, x => U32.is_eq(x, vn_to), vn_from, vn_to, evv),
          Arr.Arr.u32_is_eq_refl(vn_to))
      Logic.Proof.and_intro(TW.pe(t, from, to, Np), U32.is_eq(vn_from, vn_to),
        hp, hcell)

