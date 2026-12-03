# The count machine's loop layer.
#
# `proofs/core_run.bend` proves the state equality of every phase reduction and
# `proofs/core_machine.bend` every array/region step.  This file packages them
# into the invariant the fuel induction threads, one phase at a time.
#
# The ghost state of the loop is `(cl, tl)`:
#   * `tl` is the distinct list of codes seen so far, in first-occurrence order
#     (the touched list `CR.Touch`);
#   * `cl` is the count region's list.  It is propositionally equal to
#     `CR.ndrop(cj, tl)`: `tl` while the candidate pass runs (`cj = 0`) and the
#     clear pass's remaining suffix afterwards.
# The equation is carried separately (`hq`) because it is a list equality
# (Data): every phase updates the two lists and re-derives it with a
# congruence, so no `Type`-valued predicate is ever transported along it.  The
# one place a `Type` transport is needed is the end of the clear pass
# (`ndrop(nlen tl, tl) = Nil`); that is `CR.count_eq`.
import Base
import ../src/core/dcount.bend as DCount
import ../src/core/packed.bend as Packed
import ./core_list.bend as CS
import ./core_nat.bend as CN
import ./core_natlist.bend as CNL
import ./core_arith.bend as CA
import ./core_store.bend as CMem
import ./core_write.bend as CWrite
import ./core_region.bend as CR
import ./core_distinct.bend as DD
import ./core_dcount.bend as CoreDC
import ./core_cells.bend as CC
import ./core_machine.bend as CMm
import ./core_run.bend as CRun
import ./array.bend as Arr
import ./fast_tbl.bend as FT
import ./nat.bend as NatProof
import ./logic.bend as Logic

# ------------------------------------------------------- phase 5: clear ---
#
# The machine reads the touched cell at `cj`, gets the code `tc`, and writes 0
# into that code's count cell.  In the ghost state the count list loses exactly
# the cursor's code: `rem_all(c, cl)` where `c = nnth(tl, cj)`, and that is
# `ndrop(1+cj, tl)` (`DD.clear_ndrop`).  The touched list and every other region
# are untouched (the write is at `c < 256`).
def LP.invd_clear(+d: Nat, a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +c: Nat, +tc: U32, +cj: Nat,
    +htc: {tc == U32.from_nat(c) : U32},
    +hcn: {c == CR.CR.nnth(tl, cj) : Nat},
    +hq: {cl == CR.CR.ndrop(cj, tl) : +List<Nat>},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hkc: {Nat.is_lt(c, FT.FT.pow2(d)) == True{} : Bool},
    +hke: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
           : Bool},
    +hc256: {Nat.is_lt(c, 256n) == True{} : Bool},
    +hend: {Nat.is_lt(Nat.add(0n, 256n), CS.CS.len(xs)) == True{} : Bool},
    +hlt: {Nat.is_lt(cj, CR.CR.nlen(tl)) == True{} : Bool},
    +ho: {Nat.is_le(768n, o) == True{} : Bool},
    h: CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs)) ->
  CMm.CMm.InvD(d, Array.set(U32, a, tc, 0), CS.CS.set(xs, c, 0), xs0,
    CR.CR.rem_all(c, cl), tl, o, k, idxs)
  & {CR.CR.rem_all(c, cl) == CR.CR.ndrop(Nat.add(1n, cj), tl) : +List<Nat>}:
  (hs, (hcount, (htouch, (hdist, (ha, hset))))) = h
  +hdist2 : {DD.DD.distinctB(tl) == True{} : Bool} = hdist
  ea : {Array.set(U32, a, tc, 0) == Array.set(U32, a, U32.from_nat(c), 0)
         : Array<U32>} =
    Equal.cong(U32, Array<U32>, z => Array.set(U32, a, z, 0), tc,
      U32.from_nat(c), htc)
  hs2 : CMem.CM.Store(d, 0n, Array.set(U32, a, U32.from_nat(c), 0),
           CS.CS.set(xs, c, 0)) =
    CWrite.CW.store_set(d, a, xs, c, 0, hd, hkc, hs, hke)
  hs3 : CMem.CM.Store(d, 0n, Array.set(U32, a, tc, 0), CS.CS.set(xs, c, 0)) =
    CMem.CM.store_transport(d, 0n, Array.set(U32, a, U32.from_nat(c), 0),
      Array.set(U32, a, tc, 0), CS.CS.set(xs, c, 0),
      Equal.sym(Array<U32>, Array.set(U32, a, tc, 0),
        Array.set(U32, a, U32.from_nat(c), 0), ea), hs2)
  hcount2 : CR.CR.Count(0n, 256n, CS.CS.set(xs, c, 0), CR.CR.rem_all(c, cl)) =
    CR.CR.count_clear(256n, 0n, c, xs, cl, hcount, hc256, hend)
  htouch2 : CR.CR.Touch(0n, CS.CS.set(xs, c, 0), tl) =
    CR.CR.touch_set_below(tl, 0n, c, xs, 0, htouch, hc256)
  +hlt768 : {Nat.is_lt(c, 768n) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(c, 256n, 768n, hc256, {==})
  ha2 : CR.CR.Agree(CS.CS.set(xs, c, 0), xs0) =
    CR.CR.agree_after_set(xs, xs0, c, 0, ha, hlt768)
  +hco : {Nat.is_lt(c, o) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(c, 256n, o, hc256,
      NatProof.Nat.is_le_trans(256n, 768n, o, {==}, ho))
  hset2 : CR.CR.Set(o, k, 0n, CS.CS.set(xs, c, 0), idxs) =
    CMm.CMm.set_scratch(o, k, c, 0, xs, idxs, hset, hco)
  +e1 : {CR.CR.rem_all(c, cl) == CR.CR.rem_all(c, CR.CR.ndrop(cj, tl))
         : +List<Nat>} =
    Equal.cong(+List<Nat>, +List<Nat>, z => CR.CR.rem_all(c, z), cl,
      CR.CR.ndrop(cj, tl), hq)
  +e2 : {CR.CR.rem_all(c, CR.CR.ndrop(cj, tl))
         == CR.CR.rem_all(CR.CR.nnth(tl, cj), CR.CR.ndrop(cj, tl))
         : +List<Nat>} =
    Equal.cong(Nat, +List<Nat>,
      z => CR.CR.rem_all(z, CR.CR.ndrop(cj, tl)), c, CR.CR.nnth(tl, cj), hcn)
  +e3 : {CR.CR.rem_all(CR.CR.nnth(tl, cj), CR.CR.ndrop(cj, tl))
         == CR.CR.ndrop(Nat.add(1n, cj), tl) : +List<Nat>} =
    DD.DD.clear_ndrop(cj, tl, hdist2, hlt)
  +hq2 : {CR.CR.rem_all(c, cl) == CR.CR.ndrop(Nat.add(1n, cj), tl)
          : +List<Nat>} = Equal.trans(+List<Nat>, CR.CR.rem_all(c, cl),
    CR.CR.rem_all(c, CR.CR.ndrop(cj, tl)),
    CR.CR.ndrop(Nat.add(1n, cj), tl), e1,
    Equal.trans(+List<Nat>,
      CR.CR.rem_all(c, CR.CR.ndrop(cj, tl)),
      CR.CR.rem_all(CR.CR.nnth(tl, cj), CR.CR.ndrop(cj, tl)),
      CR.CR.ndrop(Nat.add(1n, cj), tl), e2, e3))
  ((hs3, (hcount2, (htouch2, (hdist2, (ha2, hset2))))), hq2)

# ------------------------------------------------------- phase 6: result ---
#
# The last step writes the count into cell 512.  The loop conclusion is stated
# about the machine's own term `dc_go(...)`, never about a separate array value:
# `CMm.phase6` produces the store model for `Array.set(a,512,tu)`, and
# `CMm.phase6_done` (with its array argument erased) rewrites the machine term to
# that same `Array.set`, so one `store_transport` moves the model across.  This
# is what keeps the array affine: no array value is named twice, and the final
# `Array.get` is one read on the returned term in a separate lemma.
def LP.result_go(+d: Nat, -a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +cl: +List<Nat>, +tl: +List<Nat>, +idxs: +List<Nat>, +ks: +List<Nat>,
    +tu: U32, +f: Nat, +i: U32, +rem: Nat, +crem: Nat,
    +cj: U32, +fb: U32, +ou: U32, +code: U32, +v: U32,
    +hcl: {cl == Nil{} : +List<Nat>},
    +ht: {tu == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hcnt: {CR.CR.nlen(CNL.CNL.dedup(CoreDC.DC.selN(idxs, ks)))
            == CR.CR.nlen(tl) : Nat},
    +hdist: {DD.DD.distinctB(tl) == True{} : Bool},
    r6: CMem.CM.Store(d, 0n, Array.set(U32, a, 512, tu),
          CS.CS.set(xs, 512n, tu))
        & (CR.CR.Res(CS.CS.set(xs, 512n, tu), tu)
           & (CR.CR.Count(0n, 256n, CS.CS.set(xs, 512n, tu), cl)
              & (CR.CR.Touch(0n, CS.CS.set(xs, 512n, tu), tl)
                 & CR.CR.Agree(CS.CS.set(xs, 512n, tu), xs0))))) ->
  CMem.CM.Store(d, 0n,
    DCount.dc_go(1n+f, 6, i, rem, crem, cj, fb, ou, tu, code, (a, v)),
    CS.CS.set(xs, 512n, tu))
  & (CR.CR.Res(CS.CS.set(xs, 512n, tu), tu)
     & (CR.CR.Count(0n, 256n, CS.CS.set(xs, 512n, tu), Nil{})
        & ({CR.CR.nlen(CNL.CNL.dedup(CoreDC.DC.selN(idxs, ks)))
             == CR.CR.nlen(tl) : Nat}
           & (CR.CR.Touch(0n, CS.CS.set(xs, 512n, tu), tl)
              & ({DD.DD.distinctB(tl) == True{} : Bool}
                 & CR.CR.Agree(CS.CS.set(xs, 512n, tu), xs0)))))):
  (hs2, (hres, (hcount2, (htouch2, ha2)))) = r6
  +hcl2 : {cl == Nil{} : +List<Nat>} = hcl
  hzero : CR.CR.Count(0n, 256n, CS.CS.set(xs, 512n, tu), Nil{}) =
    CR.CR.count_eq(256n, 0n, CS.CS.set(xs, 512n, tu), cl, Nil{}, hcl2,
      hcount2)
  +edone : {DCount.dc_go(1n+f, 6, i, rem, crem, cj, fb, ou, tu, code, (a, v))
            == Array.set(U32, a, 512, tu) : Array<U32>} =
    CRun.CMm.phase6_done(f, i, rem, crem, cj, fb, ou, tu, code, a, v)
  hsE : CMem.CM.Store(d, 0n,
          DCount.dc_go(1n+f, 6, i, rem, crem, cj, fb, ou, tu, code, (a, v)),
          CS.CS.set(xs, 512n, tu)) =
    CMem.CM.store_transport(d, 0n, Array.set(U32, a, 512, tu),
      DCount.dc_go(1n+f, 6, i, rem, crem, cj, fb, ou, tu, code, (a, v)),
      CS.CS.set(xs, 512n, tu), Equal.sym(Array<U32>,
        DCount.dc_go(1n+f, 6, i, rem, crem, cj, fb, ou, tu, code, (a, v)),
        Array.set(U32, a, 512, tu), edone), hs2)
  (hsE,
   (hres, (hzero, (hcnt, (htouch2, (hdist, ha2))))))

def LP.invd_result(+d: Nat, a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +ks: +List<Nat>, +tu: U32, +f: Nat, +i: U32, +rem: Nat, +crem: Nat,
    +cj: U32, +fb: U32, +ou: U32, +code: U32, +v: U32,
    +hcl: {cl == Nil{} : +List<Nat>},
    +ht: {tu == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hcnt: {CR.CR.nlen(CNL.CNL.dedup(CoreDC.DC.selN(idxs, ks)))
            == CR.CR.nlen(tl) : Nat},
    +hdist: {DD.DD.distinctB(tl) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk512: {Nat.is_lt(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
            : Bool},
    +hi512: {Nat.is_lt(512n, CS.CS.len(xs)) == True{} : Bool},
    +htle: {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), 512n) == True{} : Bool},
    h: CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs)) ->
  CMem.CM.Store(d, 0n,
    DCount.dc_go(1n+f, 6, i, rem, crem, cj, fb, ou, tu, code, (a, v)),
    CS.CS.set(xs, 512n, tu))
  & (CR.CR.Res(CS.CS.set(xs, 512n, tu), tu)
     & (CR.CR.Count(0n, 256n, CS.CS.set(xs, 512n, tu), Nil{})
        & ({CR.CR.nlen(CNL.CNL.dedup(CoreDC.DC.selN(idxs, ks)))
             == CR.CR.nlen(tl) : Nat}
           & (CR.CR.Touch(0n, CS.CS.set(xs, 512n, tu), tl)
              & ({DD.DD.distinctB(tl) == True{} : Bool}
                 & CR.CR.Agree(CS.CS.set(xs, 512n, tu), xs0)))))):
  (hs, (hcount, (htouch, (hrdist, (ha, _))))) = h
  r6 = CMm.CMm.phase6(d, a, xs, xs0, tu, cl, tl, hd, hk512, hlen, hs, hcount,
    htouch, htle, hi512, ha)
  LP.result_go(d, a, xs, xs0, cl, tl, idxs, ks, tu, f, i, rem, crem, cj, fb,
    ou, code, v, hcl, ht, hcnt, hdist, r6)
