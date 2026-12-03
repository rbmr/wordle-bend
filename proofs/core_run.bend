# The count machine's phase transitions, as equalities the fuel induction
# composes.
#
# `dc_go` is one def with a phase parameter, and the kernel only reduces it when
# the fuel is a successor, the phase is a literal and the threaded pair is a
# constructor.  Each lemma below is exactly one such reduction, with the read
# of the phase rewritten to the pair the machine actually passes on (using
# `AF.AF.read_pair_u`), so the next phase's reduction is available to the fuel
# induction.  No runtime code is involved and no theorem is claimed here yet;
# these are the step equalities the bisimulation consumes.
import Base
import ../src/core/dcount.bend as DCount
import ./core_affine.bend as AF
import ./core_store.bend as CM
import ./core_region.bend as CR
import ./core_cells.bend as CC
import ./array.bend as Arr
import ./fast_tbl.bend as FT
import ./core_list.bend as CS

# Phase 0: read the candidate-set cell at `o + i`.  The value is the candidate
# index at position `ni` of the ghost set list `idxs`, and the array is
# unchanged (`Array.get` returns it).  The hypothesis `aL == a` supplies the one
# live array copy each read needs; the fact is moved back to `a` with an erased
# transport.
def CMm.phase0(+f: Nat, +rem: Nat, +crem: Nat, +cj: U32, +fb: U32, +o: U32,
    +t: U32, +code: U32, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>}, +xs: +List<U32>,
    +k: Nat, +idxs: +List<Nat>, +i: U32, +ni: Nat, +no: Nat, +d: Nat,
    +ho: {o == U32.from_nat(no) : U32},
    +hi: {i == U32.from_nat(ni) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk: {Nat.is_lt(Nat.add(no, ni), FT.FT.pow2(d)) == True{} : Bool},
    +hs: CM.CM.Store(d, 0n, a, xs),
    hset: CR.CR.Set(no, k, 0n, xs, idxs),
    +he: {Nat.is_lt(ni, k) == True{} : Bool}) ->
  {DCount.dc_go(1n+f, 0, i, rem, crem, cj, fb, o, t, code, (a, 0))
   == DCount.dc_go(f, 1, i, rem, crem, cj, fb, o, t, code,
        (a, U32.from_nat(CR.CR.nnth(idxs, ni)))) : Array<U32>}:
  +eidx : {U32.add(o, i) == U32.from_nat(Nat.add(no, ni)) : U32} =
    Equal.trans(U32, U32.add(o, i), U32.add(U32.from_nat(no), U32.from_nat(ni)),
      U32.from_nat(Nat.add(no, ni)),
      Equal.trans(U32, U32.add(o, i), U32.add(U32.from_nat(no), i),
        U32.add(U32.from_nat(no), U32.from_nat(ni)),
        Equal.cong(U32, U32, z => U32.add(z, i), o, U32.from_nat(no), ho),
        Equal.cong(U32, U32, z => U32.add(U32.from_nat(no), z), i,
          U32.from_nat(ni), hi)),
      FT.FT.u32_add_from_nat(no, ni))
  +etn : {U32.to_nat(U32.add(o, i)) == Nat.add(no, ni) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(o, i)),
      U32.to_nat(U32.from_nat(Nat.add(no, ni))), Nat.add(no, ni),
      Equal.cong(U32, Nat, U32.to_nat, U32.add(o, i),
        U32.from_nat(Nat.add(no, ni)), eidx),
      FT.FT.u32_to_nat_from_nat(d, Nat.add(no, ni), hd, hk))
  +hlt : {Nat.is_lt(U32.to_nat(U32.add(o, i)), FT.FT.pow2(d)) == True{}
          : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.add(o, i)), FT.FT.pow2(d)),
      Nat.is_lt(Nat.add(no, ni), FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
        U32.to_nat(U32.add(o, i)), Nat.add(no, ni), etn),
      hk)
  +zi : {Arr.Arr.u32_zero_from(d, U32.add(o, i)) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d, U32.add(o, i), hlt)
  +hsL = CM.CM.store_transport(d, 0n, a, aL, xs,
    Equal.sym(Array<U32>, aL, a, eaL), hs)
  +hrawL = AF.AF.read_pair_u(d, 0n, aL, xs, U32.add(o, i), hd, zi, hsL,
    CC.CC.dup4(U32, aL))
  +hraw = AF.AF.move_pair(aL, a, U32.add(o, i),
    CS.CS.nth(xs, Nat.add(0n, U32.to_nat(U32.add(o, i)))), eaL, hrawL)
  +hp1 = AF.AF.reindex(a, U32.add(o, i), 0n, U32.to_nat(U32.add(o, i)),
    Nat.add(no, ni), xs, etn, hraw)
  +hsetv : {CS.CS.nth(xs, Nat.add(no, Nat.add(0n, ni)))
            == U32.from_nat(CR.CR.nnth(idxs, ni)) : U32} =
    CR.CR.set_get(no, k, 0n, ni, xs, idxs, hset, he)
  +e0 : {Nat.add(0n, ni) == ni : Nat} = {==}
  +hsetv2 : {CS.CS.nth(xs, Nat.add(no, ni))
             == U32.from_nat(CR.CR.nnth(idxs, ni)) : U32} =
    Equal.trans(U32, CS.CS.nth(xs, Nat.add(no, ni)),
      CS.CS.nth(xs, Nat.add(no, Nat.add(0n, ni))),
      U32.from_nat(CR.CR.nnth(idxs, ni)),
      Equal.cong(Nat, U32, z => CS.CS.nth(xs, z),
        Nat.add(no, ni), Nat.add(no, Nat.add(0n, ni)),
        Equal.sym(Nat, Nat.add(no, Nat.add(0n, ni)), Nat.add(no, ni),
          Equal.cong(Nat, Nat, z => Nat.add(no, z),
            Nat.add(0n, ni), ni, e0))),
      hsetv)
  +hp = AF.AF.revalue(a, U32.add(o, i), CS.CS.nth(xs, Nat.add(no, ni)),
    U32.from_nat(CR.CR.nnth(idxs, ni)), hsetv2, hp1)
  Equal.trans(Array<U32>,
    DCount.dc_go(1n+f, 0, i, rem, crem, cj, fb, o, t, code, (a, 0)),
    DCount.dc_go(f, 1, i, rem, crem, cj, fb, o, t, code,
      Array.get(U32, a, U32.add(o, i))),
    DCount.dc_go(f, 1, i, rem, crem, cj, fb, o, t, code,
      (a, U32.from_nat(CR.CR.nnth(idxs, ni)))),
    {==},
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => DCount.dc_go(f, 1, i, rem, crem, cj, fb, o, t, code, p),
      Array.get(U32, a, U32.add(o, i)),
      (a, U32.from_nat(CR.CR.nnth(idxs, ni))), hp))

# Phase 6: write the result cell.  The machine returns the array with `t` at
# cell 512 and does not recurse, so this reduction is definitional.
def CMm.phase6_done(+f: Nat, +i: U32, +rem: Nat, +crem: Nat, +cj: U32,
    +fb: U32, +o: U32, +t: U32, +code: U32, a: Array<U32>, +v: U32) ->
  {DCount.dc_go(1n+f, 6, i, rem, crem, cj, fb, o, t, code, (a, v))
   == Array.set(U32, a, 512, t) : Array<U32>}:
  {==}
