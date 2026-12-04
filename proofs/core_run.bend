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
import ../src/core/packed.bend as Packed
import ./core_affine.bend as AF
import ./core_store.bend as CM
import ./core_region.bend as CR
import ./core_cells.bend as CC
import ./array.bend as Arr
import ./fast_tbl.bend as FT
import ./core_list.bend as CS
import ./nat.bend as NatProof
import ./core_dcount.bend as CoreDC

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

def CMm.phase0_any(+f: Nat, +rem: Nat, +crem: Nat, +cj: U32, +fb: U32, +o: U32,
    +t: U32, +code: U32, +v: U32, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>}, +xs: +List<U32>,
    +k: Nat, +idxs: +List<Nat>, +i: U32, +ni: Nat, +no: Nat, +d: Nat,
    +ho: {o == U32.from_nat(no) : U32},
    +hi: {i == U32.from_nat(ni) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk: {Nat.is_lt(Nat.add(no, ni), FT.FT.pow2(d)) == True{} : Bool},
    +hs: CM.CM.Store(d, 0n, a, xs),
    hset: CR.CR.Set(no, k, 0n, xs, idxs),
    +he: {Nat.is_lt(ni, k) == True{} : Bool}) ->
  {DCount.dc_go(1n+f, 0, i, rem, crem, cj, fb, o, t, code, (a, v))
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
    DCount.dc_go(1n+f, 0, i, rem, crem, cj, fb, o, t, code, (a, v)),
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
    +fb: U32, +o: U32, +t: U32, +code: U32, -a: Array<U32>, +v: U32) ->
  {DCount.dc_go(1n+f, 6, i, rem, crem, cj, fb, o, t, code, (a, v))
   == Array.set(U32, a, 512, t) : Array<U32>}:
  {==}

# Phase 1: read the packed table word at `(fb + ci) >> 2`.  `TblOkU`'s bound
# plus the model length `len xs = 2^d` gives the index's `u32_zero_from`, and
# the pair read returns the packed word as the ghost cell value.
def CMm.phase1(+f: Nat, +rem: Nat, +crem: Nat, +cj: U32, +fb: U32, +o: U32,
    +t: U32, +code: U32, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>}, +xs: +List<U32>,
    +idxs: +List<Nat>, +ks: +List<Nat>, +i: U32, +ni: Nat, +no: Nat,
    +d: Nat, +ci: U32,
    +hci: {ci == U32.from_nat(CR.CR.nnth(idxs, ni)) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen : {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hs: CM.CM.Store(d, 0n, a, xs),
    htbl: CoreDC.DC.TblOkU(fb, xs, idxs, ks),
    +hn: {Nat.is_lt(ni, CR.CR.nlen(idxs)) == True{} : Bool}) ->
  {DCount.dc_go(1n+f, 1, i, rem, crem, cj, fb, o, t, code, (a, ci))
   == DCount.dc_go(f, 2, i, rem, crem, cj, fb, o, t,
        U32.and(U32.add(fb, ci), 3),
        (a, CS.CS.nth(xs,
          U32.to_nat(U32.shrn(U32.add(fb, ci), 2n))))) : Array<U32>}:
  ht = CoreDC.DC.tbl_get(fb, xs, idxs, ks, ni, htbl, hn)
  hbound = CoreDC.DC.tbl_at_bound(fb, xs, CR.CR.nnth(idxs, ni),
    CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), ht)
  +efi : {U32.add(fb, ci) == U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni)))
          : U32} =
    Equal.cong(U32, U32, z => U32.add(fb, z), ci,
      U32.from_nat(CR.CR.nnth(idxs, ni)), hci)
  +ebound : {Nat.is_lt(
               U32.to_nat(U32.shrn(U32.add(fb, ci), 2n)),
               CS.CS.len(xs)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, ci), 2n)), CS.CS.len(xs)),
      Nat.is_lt(
        U32.to_nat(U32.shrn(
          U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n)),
        CS.CS.len(xs)),
      True{},
      Equal.cong(U32, Bool,
        z => Nat.is_lt(U32.to_nat(U32.shrn(z, 2n)), CS.CS.len(xs)),
        U32.add(fb, ci),
        U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), efi),
      hbound)
  +hlt : {Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, ci), 2n)),
            FT.FT.pow2(d)) == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, ci), 2n)), FT.FT.pow2(d)),
      Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, ci), 2n)), CS.CS.len(xs)),
      True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_lt(U32.to_nat(U32.shrn(U32.add(fb, ci), 2n)), z),
        FT.FT.pow2(d), CS.CS.len(xs),
        Equal.sym(Nat, CS.CS.len(xs), FT.FT.pow2(d), hlen)),
      ebound)
  +zi : {Arr.Arr.u32_zero_from(d,
           U32.shrn(U32.add(fb, ci), 2n)) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d,
      U32.shrn(U32.add(fb, ci), 2n), hlt)
  +hsL = CM.CM.store_transport(d, 0n, a, aL, xs,
    Equal.sym(Array<U32>, aL, a, eaL), hs)
  +hrawL = AF.AF.read_pair_u(d, 0n, aL, xs,
    U32.shrn(U32.add(fb, ci), 2n), hd, zi, hsL, CC.CC.dup4(U32, aL))
  +hraw = AF.AF.move_pair(aL, a, U32.shrn(U32.add(fb, ci), 2n),
    CS.CS.nth(xs, Nat.add(0n,
      U32.to_nat(U32.shrn(U32.add(fb, ci), 2n)))), eaL, hrawL)
  Equal.trans(Array<U32>,
    DCount.dc_go(1n+f, 1, i, rem, crem, cj, fb, o, t, code, (a, ci)),
    DCount.dc_go(f, 2, i, rem, crem, cj, fb, o, t,
      U32.and(U32.add(fb, ci), 3),
      Array.get(U32, a, U32.shrn(U32.add(fb, ci), 2n))),
    DCount.dc_go(f, 2, i, rem, crem, cj, fb, o, t,
      U32.and(U32.add(fb, ci), 3),
      (a, CS.CS.nth(xs,
        U32.to_nat(U32.shrn(U32.add(fb, ci), 2n))))),
    {==},
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => DCount.dc_go(f, 2, i, rem, crem, cj, fb, o, t,
        U32.and(U32.add(fb, ci), 3), p),
      Array.get(U32, a, U32.shrn(U32.add(fb, ci), 2n)),
      (a, CS.CS.nth(xs, U32.to_nat(U32.shrn(U32.add(fb, ci), 2n)))), hraw))

# Phase 2: extract the response byte and read its count cell.  The byte is
# `Packed.byte(w, code)` by definition; `TblOkU` says that byte is
# `from_nat(codeN)`, and the count cell at `codeN` holds
# `to_u32(mem(codeN, cl))`.
def CMm.phase2(+f: Nat, +rem: Nat, +crem: Nat, +cj: U32, +fb: U32, +o: U32,
    +t: U32, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>}, +xs: +List<U32>,
    +idxs: +List<Nat>, +ks: +List<Nat>, +cl: +List<Nat>,
    +i: U32, +ni: Nat, +d: Nat, +ci: U32, +w: U32, +code: U32,
    +hw: {w == CS.CS.nth(xs,
            U32.to_nat(U32.shrn(U32.add(fb, ci), 2n))) : U32},
    +hcode: {code == U32.and(U32.add(fb, ci), 3) : U32},
    +hci: {ci == U32.from_nat(CR.CR.nnth(idxs, ni)) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen : {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hs: CM.CM.Store(d, 0n, a, xs),
    hcount: CR.CR.Count(0n, 256n, xs, cl),
    htbl: CoreDC.DC.TblOkU(fb, xs, idxs, ks),
    +hn: {Nat.is_lt(ni, CR.CR.nlen(idxs)) == True{} : Bool},
    +hdp : {Nat.is_lt(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)),
             FT.FT.pow2(d)) == True{} : Bool}) ->
  {DCount.dc_go(1n+f, 2, i, rem, crem, cj, fb, o, t, code, (a, w))
   == DCount.dc_go(f, 3, i, rem, crem, cj, fb, o, t,
        Packed.byte(w, code),
        (a, CS.CS.nth(xs, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)))))
   : Array<U32>}:
  kn = CoreDC.DC.tbl_get(fb, xs, idxs, ks, ni, htbl, hn)
  hbyte = CoreDC.DC.tbl_at_byte(fb, xs, CR.CR.nnth(idxs, ni),
    CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), kn)
  +efi : {U32.add(fb, ci) == U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni)))
          : U32} =
    Equal.cong(U32, U32, z => U32.add(fb, z), ci,
      U32.from_nat(CR.CR.nnth(idxs, ni)), hci)
  +ecode : {code == U32.and(
              U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 3) : U32} =
    Equal.trans(U32, code, U32.and(U32.add(fb, ci), 3),
      U32.and(U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 3), hcode,
      Equal.cong(U32, U32, z => U32.and(z, 3), U32.add(fb, ci),
        U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), efi))
  +ew : {w == CS.CS.nth(xs,
            U32.to_nat(U32.shrn(
              U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))) : U32} =
    Equal.trans(U32, w, CS.CS.nth(xs,
        U32.to_nat(U32.shrn(U32.add(fb, ci), 2n))),
      CS.CS.nth(xs, U32.to_nat(U32.shrn(
        U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))), hw,
      Equal.cong(U32, U32, z => CS.CS.nth(xs, U32.to_nat(U32.shrn(z, 2n))),
        U32.add(fb, ci),
        U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), efi))
  +eb1 : {Packed.byte(w, code) == Packed.byte(
            CS.CS.nth(xs, U32.to_nat(U32.shrn(
              U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))),
            code) : U32} =
    Equal.cong(U32, U32, z => Packed.byte(z, code), w,
      CS.CS.nth(xs, U32.to_nat(U32.shrn(
        U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))), ew)
  +eb2 : {Packed.byte(
            CS.CS.nth(xs, U32.to_nat(U32.shrn(
              U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))),
            code)
          == Packed.byte(
            CS.CS.nth(xs, U32.to_nat(U32.shrn(
              U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))),
            U32.and(U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 3))
          : U32} =
    Equal.cong(U32, U32,
      z => Packed.byte(CS.CS.nth(xs, U32.to_nat(U32.shrn(
        U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))), z),
      code, U32.and(U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 3), ecode)
  +eb : {Packed.byte(w, code)
          == U32.from_nat(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))) : U32} =
    Equal.trans(U32, Packed.byte(w, code),
      Packed.byte(
        CS.CS.nth(xs, U32.to_nat(U32.shrn(
          U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))),
        code),
      U32.from_nat(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))), eb1,
      Equal.trans(U32,
        Packed.byte(
          CS.CS.nth(xs, U32.to_nat(U32.shrn(
            U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))),
          code),
        Packed.byte(
          CS.CS.nth(xs, U32.to_nat(U32.shrn(
            U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))),
          U32.and(U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 3)),
        U32.from_nat(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))), eb2, hbyte))
  +etn : {U32.to_nat(Packed.byte(w, code))
          == CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)) : Nat} =
    Equal.trans(Nat, U32.to_nat(Packed.byte(w, code)),
      U32.to_nat(U32.from_nat(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)))),
      CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)),
      Equal.cong(U32, Nat, U32.to_nat, Packed.byte(w, code),
        U32.from_nat(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))), eb),
      FT.FT.u32_to_nat_from_nat(d, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)),
        hd, hdp))
  +hlt : {Nat.is_lt(U32.to_nat(Packed.byte(w, code)), FT.FT.pow2(d))
          == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(Packed.byte(w, code)), FT.FT.pow2(d)),
      Nat.is_lt(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
        U32.to_nat(Packed.byte(w, code)),
        CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), etn),
      hdp)
  +zi : {Arr.Arr.u32_zero_from(d, Packed.byte(w, code)) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d, Packed.byte(w, code), hlt)
  +hsL = CM.CM.store_transport(d, 0n, a, aL, xs,
    Equal.sym(Array<U32>, aL, a, eaL), hs)
  +hrawL = AF.AF.read_pair_u(d, 0n, aL, xs, Packed.byte(w, code), hd, zi, hsL,
    CC.CC.dup4(U32, aL))
  +hraw = AF.AF.move_pair(aL, a, Packed.byte(w, code),
    CS.CS.nth(xs, Nat.add(0n, U32.to_nat(Packed.byte(w, code)))), eaL, hrawL)
  +hp1 = AF.AF.reindex(a, Packed.byte(w, code), 0n,
    U32.to_nat(Packed.byte(w, code)),
    CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), xs, etn, hraw)
  Equal.trans(Array<U32>,
    DCount.dc_go(1n+f, 2, i, rem, crem, cj, fb, o, t, code, (a, w)),
    DCount.dc_go(f, 3, i, rem, crem, cj, fb, o, t, Packed.byte(w, code),
      Array.get(U32, a, Packed.byte(w, code))),
    DCount.dc_go(f, 3, i, rem, crem, cj, fb, o, t, Packed.byte(w, code),
      (a, CS.CS.nth(xs, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))))),
    {==},
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => DCount.dc_go(f, 3, i, rem, crem, cj, fb, o, t,
        Packed.byte(w, code), p),
      Array.get(U32, a, Packed.byte(w, code)),
      (a, CS.CS.nth(xs, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)))), hp1))

# Phase 3 reductions (the two writes and the counter), both `rem` cases.  The
# ghost consequences of the writes are `CMm.mark_touch_go` + the distinct-list
# lemmas; these are the state equalities the fuel induction rewrites with.
def CMm.phase3_last(+f: Nat, +i: U32, +crem: Nat, +cj: U32, +fb: U32,
    +o: U32, +t: U32, +code: U32, -a: Array<U32>, +v: U32) ->
  {DCount.dc_go(1n+f, 3, i, 0n, crem, cj, fb, o, t, code, (a, v))
   == DCount.dc_go(f, 4, i, 0n,
        U32.to_nat(U32.add(t, U32.sub(1, v))), 0, fb, o,
        U32.add(t, U32.sub(1, v)), 0,
        (Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
         0)) : Array<U32>}:
  {==}

def CMm.phase3_more(+f: Nat, +i: U32, +rm: Nat, +crem: Nat, +cj: U32,
    +fb: U32, +o: U32, +t: U32, +code: U32, -a: Array<U32>, +v: U32) ->
  {DCount.dc_go(1n+f, 3, i, 1n+rm, crem, cj, fb, o, t, code, (a, v))
   == DCount.dc_go(f, 0, U32.inc(i), rm, crem, cj, fb, o,
        U32.add(t, U32.sub(1, v)), 0,
        Array.get(U32,
          Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
          U32.add(o, U32.inc(i)))) : Array<U32>}:
  {==}

def CMm.phase4_done(+f: Nat, +i: U32, +rem: Nat, +cj: U32, +fb: U32,
    +o: U32, +t: U32, +code: U32, -a: Array<U32>, +v: U32) ->
  {DCount.dc_go(1n+f, 4, i, rem, 0n, cj, fb, o, t, code, (a, v))
   == DCount.dc_go(f, 6, i, rem, 0n, cj, fb, o, t, code, (a, v))
   : Array<U32>}:
  {==}

def CMm.phase5_step(+f: Nat, +i: U32, +rem: Nat, +crem: Nat, +cj: U32,
    +fb: U32, +o: U32, +t: U32, +code: U32, -a: Array<U32>, +tc: U32) ->
  {DCount.dc_go(1n+f, 5, i, rem, crem, cj, fb, o, t, code, (a, tc))
   == DCount.dc_go(f, 4, i, rem, crem, U32.inc(cj), fb, o, t, code,
        (Array.set(U32, a, tc, 0), 0)) : Array<U32>}:
  {==}

# Phase 4: read the touched-list cell at `256 + cj`.  This is the clear pass's
# cursor read; the value is the code at position `nj` of the ghost touched list.
def CMm.phase4_read(+f: Nat, +i: U32, +rem: Nat, +cr: Nat, +cj: U32,
    +fb: U32, +o: U32, +t: U32, +code: U32, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>}, +xs: +List<U32>, +tl: +List<Nat>,
    +nj: Nat, +d: Nat,
    +hcj: {cj == U32.from_nat(nj) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen : {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hs: CM.CM.Store(d, 0n, a, xs),
    htouch: CR.CR.Touch(0n, xs, tl),
    +hnj: {Nat.is_lt(nj, CR.CR.nlen(tl)) == True{} : Bool},
    +hdp: {Nat.is_lt(Nat.add(256n, nj), FT.FT.pow2(d)) == True{} : Bool}) ->
  {DCount.dc_go(1n+f, 4, i, rem, 1n+cr, cj, fb, o, t, code, (a, 0))
   == DCount.dc_go(f, 5, i, rem, cr, cj, fb, o, t, code,
        (a, U32.from_nat(CR.CR.nnth(tl, nj)))) : Array<U32>}:
  +eidx : {U32.add(256, cj) == U32.from_nat(Nat.add(256n, nj)) : U32} =
    Equal.trans(U32, U32.add(256, cj), U32.add(256, U32.from_nat(nj)),
      U32.from_nat(Nat.add(256n, nj)),
      Equal.cong(U32, U32, z => U32.add(256, z), cj, U32.from_nat(nj), hcj),
      FT.FT.u32_add_from_nat(256n, nj))
  +etn : {U32.to_nat(U32.add(256, cj)) == Nat.add(256n, nj) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(256, cj)),
      U32.to_nat(U32.from_nat(Nat.add(256n, nj))), Nat.add(256n, nj),
      Equal.cong(U32, Nat, U32.to_nat, U32.add(256, cj),
        U32.from_nat(Nat.add(256n, nj)), eidx),
      FT.FT.u32_to_nat_from_nat(d, Nat.add(256n, nj), hd, hdp))
  +hlt : {Nat.is_lt(U32.to_nat(U32.add(256, cj)), FT.FT.pow2(d)) == True{}
          : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.add(256, cj)), FT.FT.pow2(d)),
      Nat.is_lt(Nat.add(256n, nj), FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
        U32.to_nat(U32.add(256, cj)), Nat.add(256n, nj), etn),
      hdp)
  +zi : {Arr.Arr.u32_zero_from(d, U32.add(256, cj)) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d, U32.add(256, cj), hlt)
  +hsL = CM.CM.store_transport(d, 0n, a, aL, xs,
    Equal.sym(Array<U32>, aL, a, eaL), hs)
  +hrawL = AF.AF.read_pair_u(d, 0n, aL, xs, U32.add(256, cj), hd, zi, hsL,
    CC.CC.dup4(U32, aL))
  +hraw = AF.AF.move_pair(aL, a, U32.add(256, cj),
    CS.CS.nth(xs, Nat.add(0n, U32.to_nat(U32.add(256, cj)))), eaL, hrawL)
  +hp1 = AF.AF.reindex(a, U32.add(256, cj), 0n,
    U32.to_nat(U32.add(256, cj)), Nat.add(256n, nj), xs, etn, hraw)
  +htv : {CS.CS.nth(xs, Nat.add(256n, Nat.add(0n, nj)))
          == U32.from_nat(CR.CR.nnth(tl, nj)) : U32} =
    CR.CR.touch_get(tl, 0n, nj, xs, htouch, hnj)
  +e0 : {Nat.add(0n, nj) == nj : Nat} = {==}
  +htv2 : {CS.CS.nth(xs, Nat.add(256n, nj))
           == U32.from_nat(CR.CR.nnth(tl, nj)) : U32} =
    Equal.trans(U32, CS.CS.nth(xs, Nat.add(256n, nj)),
      CS.CS.nth(xs, Nat.add(256n, Nat.add(0n, nj))),
      U32.from_nat(CR.CR.nnth(tl, nj)),
      Equal.cong(Nat, U32, z => CS.CS.nth(xs, z),
        Nat.add(256n, nj), Nat.add(256n, Nat.add(0n, nj)),
        Equal.sym(Nat, Nat.add(256n, Nat.add(0n, nj)), Nat.add(256n, nj),
          Equal.cong(Nat, Nat, z => Nat.add(256n, z),
            Nat.add(0n, nj), nj, e0))),
      htv)
  +hp = AF.AF.revalue(a, U32.add(256, cj), CS.CS.nth(xs, Nat.add(256n, nj)),
    U32.from_nat(CR.CR.nnth(tl, nj)), htv2, hp1)
  Equal.trans(Array<U32>,
    DCount.dc_go(1n+f, 4, i, rem, 1n+cr, cj, fb, o, t, code, (a, 0)),
    DCount.dc_go(f, 5, i, rem, cr, cj, fb, o, t, code,
      Array.get(U32, a, U32.add(256, cj))),
    DCount.dc_go(f, 5, i, rem, cr, cj, fb, o, t, code,
      (a, U32.from_nat(CR.CR.nnth(tl, nj)))),
    {==},
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => DCount.dc_go(f, 5, i, rem, cr, cj, fb, o, t, code, p),
      Array.get(U32, a, U32.add(256, cj)),
      (a, U32.from_nat(CR.CR.nnth(tl, nj))), hp))
