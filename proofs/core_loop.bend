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
import ./core_affine.bend as AF
import ./core_write.bend as CWrite
import ./core_region.bend as CR
import ./core_distinct.bend as DD
import ./core_dcount.bend as CoreDC
import ./core_cells.bend as CC
import ./core_machine.bend as CMm
import ./core_run.bend as CRun
import ./core_pass.bend as CP
import ./core_bound.bend as BD
import ./core_swapv.bend as XS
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

# ------------------------------------------------- phase 3: first occurrence ---
#
# The candidate pass writes the marked code's count cell and appends the code to
# the touched list.  Over the distinct invariant `InvD` the two branches differ
# only in the ghost lists: `snoc` both on a first occurrence, both unchanged on
# a duplicate.  `r2` is the result of `CMm.mark_touch_go` with the count list
# `c <> cl`; the repack moves that region to `add`/`snoc` and derives
# distinctness from the machine's own first-occurrence fact.

def LP.phase3_new_pack(+d: Nat, -a: Array<U32>, +xs: +List<U32>,
    +xs0: +List<U32>, +c: Nat, +code: U32, +t: U32, +cl: +List<Nat>,
    +tl: +List<Nat>, +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +hm: {CR.CR.mem(c, cl) == False{} : Bool},
    +hcl: {cl == tl : +List<Nat>},
    +hdist: {DD.DD.distinctB(tl) == True{} : Bool},
    hset2: CR.CR.Set(o, k, 0n,
             CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
               U32.from_nat(c)), idxs),
    r2: CMem.CM.Store(d, 0n,
          Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
          CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
            U32.from_nat(c)))
        & (CR.CR.Count(0n, 256n,
             CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
               U32.from_nat(c)), c <> cl)
           & (CR.CR.Touch(0n,
                CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
                  U32.from_nat(c)), CR.CR.snoc(c, tl))
              & CR.CR.Agree(
                  CS.CS.set(CS.CS.set(xs, c, 1),
                    Nat.add(256n, CR.CR.nlen(tl)), U32.from_nat(c)),
                  xs0)))) ->
  CMm.CMm.InvD(d,
    Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
    CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
      U32.from_nat(c)),
    xs0, CR.CR.snoc(c, cl), CR.CR.snoc(c, tl), o, k, idxs):
  (hs, (hc, (hto, ha))) = r2
  hc1 : CR.CR.Count(0n, 256n,
          CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
            U32.from_nat(c)), DD.DD.add(c, cl)) =
    DD.DD.count_cons_add(256n, 0n,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)), c, cl, hc)
  hc2 : CR.CR.Count(0n, 256n,
          CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
            U32.from_nat(c)), CR.CR.snoc(c, cl)) =
    DD.DD.count_add_snoc(256n, 0n,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)), c, cl, hm, hc1)
  +emm : {CR.CR.mem(c, cl) == CR.CR.mem(c, tl) : Bool} =
    Equal.cong(+List<Nat>, Bool, z => CR.CR.mem(c, z), cl, tl, hcl)
  +hmtl : {CR.CR.mem(c, tl) == False{} : Bool} =
    Equal.trans(Bool, CR.CR.mem(c, tl), CR.CR.mem(c, cl), False{},
      Equal.sym(Bool, CR.CR.mem(c, cl), CR.CR.mem(c, tl), emm), hm)
  +hd2 : {DD.DD.distinctB(CR.CR.snoc(c, tl)) == True{} : Bool} =
    DD.DD.distinctB_snoc(c, tl, hdist, hmtl)
  (hs, (hc2, (hto, (hd2, (ha, hset2)))))

def LP.phase3_new(+d: Nat, a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +c: Nat, +code: U32, +t: U32, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +hm: {CR.CR.mem(c, cl) == False{} : Bool},
    +hcl: {cl == tl : +List<Nat>},
    +hcode: {code == U32.from_nat(c) : U32},
    +htn: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hc256: {Nat.is_lt(c, 256n) == True{} : Bool},
    +hkc: {Nat.is_lt(c, FT.FT.pow2(d)) == True{} : Bool},
    +hend: {Nat.is_lt(Nat.add(0n, 256n), CS.CS.len(xs)) == True{} : Bool},
    +htle: {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), 512n) == True{} : Bool},
    +ho: {Nat.is_le(768n, o) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk2: {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), FT.FT.pow2(d))
           == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
            : Bool},
    r1: CMem.CM.Store(d, 0n, Array.set(U32, a, code, 1),
          CS.CS.set(xs, c, 1))
        & (CR.CR.Count(0n, 256n, CS.CS.set(xs, c, 1), c <> cl)
           & (CR.CR.Touch(0n, CS.CS.set(xs, c, 1), tl)
              & CR.CR.Agree(CS.CS.set(xs, c, 1), xs0))),
    h: CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs)) ->
  CMm.CMm.InvD(d,
    Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
    CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
      U32.from_nat(c)),
    xs0, CR.CR.snoc(c, cl), CR.CR.snoc(c, tl), o, k, idxs):
  (hs, (hcount, (htouch, (hdist, (ha, hset))))) = h
  +ho256 : {Nat.is_le(256n, o) == True{} : Bool} =
    NatProof.Nat.is_le_trans(256n, 768n, o, {==}, ho)
  +ho512 : {Nat.is_le(512n, o) == True{} : Bool} =
    NatProof.Nat.is_le_trans(512n, 768n, o, {==}, ho)
  +hco : {Nat.is_lt(c, o) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(c, 256n, o, hc256, ho256)
  +hto : {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), o) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(256n, CR.CR.nlen(tl)), 512n, o, htle,
      ho512)
  hset1 = CMm.CMm.set_scratch(o, k, c, 1, xs, idxs, hset, hco)
  hset2 = CMm.CMm.set_scratch(o, k, Nat.add(256n, CR.CR.nlen(tl)),
    U32.from_nat(c), CS.CS.set(xs, c, 1), idxs, hset1, hto)
  +els : {CS.CS.len(CS.CS.set(xs, c, 1)) == CS.CS.len(xs) : Nat} =
    CS.CS.len_set(xs, c, 1)
  +heen : {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)),
            CS.CS.len(CS.CS.set(xs, c, 1)))
           == Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), z),
      CS.CS.len(CS.CS.set(xs, c, 1)), CS.CS.len(xs), els)
  +hlen2 : {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)),
             CS.CS.len(CS.CS.set(xs, c, 1))) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.add(0n, FT.FT.pow2(d)),
        CS.CS.len(CS.CS.set(xs, c, 1))),
      Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)), True{}, heen, hlen)
  LP.phase3_new_pack(d, a, xs, xs0, c, code, t, cl, tl, o, k, idxs, hm, hcl,
    hdist, hset2,
    CMm.CMm.mark_touch_go(d, a, xs, xs0, c, code, t, cl, tl, hcode, htn, hd,
      hk2, hlen, htle, r1))

# ----------------------------------------------------- phase 3: duplicate ---

def LP.phase3_dup_pack(+d: Nat, -a: Array<U32>, +xs: +List<U32>,
    +xs0: +List<U32>, +c: Nat, +code: U32, +t: U32, +cl: +List<Nat>,
    +tl: +List<Nat>, +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +hm: {CR.CR.mem(c, cl) == True{} : Bool},
    +hdist: {DD.DD.distinctB(tl) == True{} : Bool},
    hset2: CR.CR.Set(o, k, 0n,
             CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
               U32.from_nat(c)), idxs),
    r2: CMem.CM.Store(d, 0n,
          Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
          CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
            U32.from_nat(c)))
        & (CR.CR.Count(0n, 256n,
             CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
               U32.from_nat(c)), c <> cl)
           & (CR.CR.Touch(0n,
                CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
                  U32.from_nat(c)), CR.CR.snoc(c, tl))
              & CR.CR.Agree(
                  CS.CS.set(CS.CS.set(xs, c, 1),
                    Nat.add(256n, CR.CR.nlen(tl)), U32.from_nat(c)),
                  xs0)))) ->
  CMm.CMm.InvD(d,
    Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
    CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
      U32.from_nat(c)),
    xs0, cl, tl, o, k, idxs):
  (hs, (hc, (hto, ha))) = r2
  hc2 : CR.CR.Count(0n, 256n,
          CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
            U32.from_nat(c)), cl) =
    DD.DD.count_cons_true(256n, 0n,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)), c, cl, hm, hc)
  hto2 : CR.CR.Touch(0n,
           CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
             U32.from_nat(c)), tl) =
    CR.CR.touch_prefix(tl, 0n,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)), c, hto)
  (hs, (hc2, (hto2, (hdist, (ha, hset2)))))

def LP.phase3_dup(+d: Nat, a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +c: Nat, +code: U32, +t: U32, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +hm: {CR.CR.mem(c, cl) == True{} : Bool},
    +hcode: {code == U32.from_nat(c) : U32},
    +htn: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hc256: {Nat.is_lt(c, 256n) == True{} : Bool},
    +hkc: {Nat.is_lt(c, FT.FT.pow2(d)) == True{} : Bool},
    +hend: {Nat.is_lt(Nat.add(0n, 256n), CS.CS.len(xs)) == True{} : Bool},
    +htle: {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), 512n) == True{} : Bool},
    +ho: {Nat.is_le(768n, o) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk2: {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), FT.FT.pow2(d))
           == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
            : Bool},
    r1: CMem.CM.Store(d, 0n, Array.set(U32, a, code, 1),
          CS.CS.set(xs, c, 1))
        & (CR.CR.Count(0n, 256n, CS.CS.set(xs, c, 1), c <> cl)
           & (CR.CR.Touch(0n, CS.CS.set(xs, c, 1), tl)
              & CR.CR.Agree(CS.CS.set(xs, c, 1), xs0))),
    h: CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs)) ->
  CMm.CMm.InvD(d,
    Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
    CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
      U32.from_nat(c)),
    xs0, cl, tl, o, k, idxs):
  (hs, (hcount, (htouch, (hdist, (ha, hset))))) = h
  +ho256 : {Nat.is_le(256n, o) == True{} : Bool} =
    NatProof.Nat.is_le_trans(256n, 768n, o, {==}, ho)
  +ho512 : {Nat.is_le(512n, o) == True{} : Bool} =
    NatProof.Nat.is_le_trans(512n, 768n, o, {==}, ho)
  +hco : {Nat.is_lt(c, o) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(c, 256n, o, hc256, ho256)
  +hto : {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), o) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(256n, CR.CR.nlen(tl)), 512n, o, htle,
      ho512)
  hset1 = CMm.CMm.set_scratch(o, k, c, 1, xs, idxs, hset, hco)
  hset2 = CMm.CMm.set_scratch(o, k, Nat.add(256n, CR.CR.nlen(tl)),
    U32.from_nat(c), CS.CS.set(xs, c, 1), idxs, hset1, hto)
  +els : {CS.CS.len(CS.CS.set(xs, c, 1)) == CS.CS.len(xs) : Nat} =
    CS.CS.len_set(xs, c, 1)
  +heen : {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)),
            CS.CS.len(CS.CS.set(xs, c, 1)))
           == Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), z),
      CS.CS.len(CS.CS.set(xs, c, 1)), CS.CS.len(xs), els)
  +hlen2 : {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)),
             CS.CS.len(CS.CS.set(xs, c, 1))) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.add(0n, FT.FT.pow2(d)),
        CS.CS.len(CS.CS.set(xs, c, 1))),
      Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)), True{}, heen, hlen)
  LP.phase3_dup_pack(d, a, xs, xs0, c, code, t, cl, tl, o, k, idxs, hm, hdist,
    hset2,
    CMm.CMm.mark_touch_go(d, a, xs, xs0, c, code, t, cl, tl, hcode, htn, hd,
      hk2, hlen, htle, r1))

# --------------------------------------------------- the loop invariants ---
#
# `CInv` is the candidate pass (phases 0-3): the count region and the touched
# list are the same distinct list `tl`, which is the first-occurrence pass over
# the processed prefix `take(ni, selN)`.  `t` is its length, `i` is the Nat
# cursor, and `k = ni + (1 + rem)` counts the current and remaining candidates.
# `rem` is the machine's remaining-candidates measure.
def LP.CInv(+d: Nat, a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +selN: +List<Nat>, +ni: Nat, +rem: Nat, +t: U32, +i: U32) -> Type:
  CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs)
  & ({cl == tl : +List<Nat>}
     & ({tl == DD.DD.passL(DD.DD.take(ni, selN), Nil{}) : +List<Nat>}
        & ({t == U32.from_nat(CR.CR.nlen(tl)) : U32}
           & ({i == U32.from_nat(ni) : U32}
              & {k == Nat.add(ni, 1n+rem) : Nat}))))

# `FInv` is the clear pass (phases 4-5): the count region has already lost the
# `cj` cleared codes (`cl == ndrop(cj,tl)`), `tl` is the full first-occurrence
# list, `t` is its length, and the cursor plus the remaining clear count is that
# length.  `ni`/`i` are kept only so the same state tuple can be reused.
def LP.FInv(+d: Nat, a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +selN: +List<Nat>, +cj: Nat, +crem: Nat, +t: U32) -> Type:
  CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs)
  & ({cl == CR.CR.ndrop(cj, tl) : +List<Nat>}
     & ({tl == DD.DD.passL(selN, Nil{}) : +List<Nat>}
        & ({t == U32.from_nat(CR.CR.nlen(tl)) : U32}
           & {CR.CR.nlen(tl) == Nat.add(cj, crem) : Nat})))

def LP.cinv_invd(+d: Nat, a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +selN: +List<Nat>, +ni: Nat, +rem: Nat, +t: U32, +i: U32,
    h: LP.CInv(d, a, xs, xs0, cl, tl, o, k, idxs, selN, ni, rem, t, i)) ->
  CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs):
  (hinv, _) = h
  hinv

def LP.finv_invd(+d: Nat, a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +selN: +List<Nat>, +cj: Nat, +crem: Nat, +t: U32,
    h: LP.FInv(d, a, xs, xs0, cl, tl, o, k, idxs, selN, cj, crem, t)) ->
  CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs):
  (hinv, _) = h
  hinv

# ------------------------------------------- the candidate step's ghost state ---
#
# One candidate step (phases 0-3) advances the processed prefix by `snoc` of the
# code at the cursor.  These two defs assemble the next `CInv` from the `InvD`
# that `LP.phase3_new` / `LP.phase3_dup` produce; they contain no machine term,
# so they compose with either `phase3_more` (next candidate) or a later block.
def LP.next_new(+d: Nat, -a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +c: Nat, +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat,
    +idxs: +List<Nat>, +selN: +List<Nat>, +ni: Nat, +rm: Nat,
    +t: U32, +i: U32, +v: U32,
    +hc: {c == CR.CR.nnth(selN, ni) : Nat},
    +hn: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +hcl: {cl == tl : +List<Nat>},
    +hpass: {tl == DD.DD.passL(DD.DD.take(ni, selN), Nil{}) : +List<Nat>},
    +ht: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hni: {i == U32.from_nat(ni) : U32},
    +hk: {k == Nat.add(ni, 1n+Nat.add(1n, rm)) : Nat},
    +hm: {CR.CR.mem(c, cl) == False{} : Bool},
    +hv: {v == Bool.to_u32(CR.CR.mem(c, cl)) : U32},
    h: CMm.CMm.InvD(d, a, xs, xs0, CR.CR.snoc(c, cl), CR.CR.snoc(c, tl),
         o, k, idxs)) ->
  LP.CInv(d, a, xs, xs0, CR.CR.snoc(c, cl), CR.CR.snoc(c, tl), o, k, idxs,
    selN, Nat.add(1n, ni), rm, U32.add(t, U32.sub(1, v)), U32.inc(i)):
  +emm : {CR.CR.mem(c, cl) == CR.CR.mem(c, tl) : Bool} =
    Equal.cong(+List<Nat>, Bool, z => CR.CR.mem(c, z), cl, tl, hcl)
  +hmtl : {CR.CR.mem(c, tl) == False{} : Bool} =
    Equal.trans(Bool, CR.CR.mem(c, tl), CR.CR.mem(c, cl), False{},
      Equal.sym(Bool, CR.CR.mem(c, cl), CR.CR.mem(c, tl), emm), hm)
  +ecl : {CR.CR.snoc(c, cl) == CR.CR.snoc(c, tl) : +List<Nat>} =
    Equal.cong(+List<Nat>, +List<Nat>, z => CR.CR.snoc(c, z), cl, tl, hcl)
  +etake : {DD.DD.add(c, tl)
            == DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{})
            : +List<Nat>} = CP.LP.take_pass(c, ni, selN, tl, hc, hpass, hn)
  +esnoc : {DD.DD.add(c, tl) == CR.CR.snoc(c, tl) : +List<Nat>} =
    DD.DD.add_false(c, tl, hmtl)
  +epass : {CR.CR.snoc(c, tl)
            == DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{})
            : +List<Nat>} =
    Equal.trans(+List<Nat>, CR.CR.snoc(c, tl), DD.DD.add(c, tl),
      DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}),
      Equal.sym(+List<Nat>, DD.DD.add(c, tl), CR.CR.snoc(c, tl), esnoc), etake)
  +et : {U32.add(t, U32.sub(1, v))
         == U32.from_nat(CR.CR.nlen(CR.CR.snoc(c, cl))) : U32} =
    CP.LP.t_new(c, cl, t, v, hm, hv,
      Equal.trans(U32, t, U32.from_nat(CR.CR.nlen(tl)),
        U32.from_nat(CR.CR.nlen(cl)), ht,
        Equal.cong(Nat, U32, U32.from_nat, CR.CR.nlen(tl),
          CR.CR.nlen(cl),
          Equal.cong(+List<Nat>, Nat, z => CR.CR.nlen(z), tl, cl,
            Equal.sym(+List<Nat>, cl, tl, hcl)))))
  +eln : {CR.CR.nlen(CR.CR.snoc(c, cl)) == CR.CR.nlen(CR.CR.snoc(c, tl)) : Nat} =
    Equal.cong(+List<Nat>, Nat, z => CR.CR.nlen(z), CR.CR.snoc(c, cl),
      CR.CR.snoc(c, tl), ecl)
  +et2 : {U32.add(t, U32.sub(1, v))
          == U32.from_nat(CR.CR.nlen(CR.CR.snoc(c, tl))) : U32} =
    Equal.trans(U32, U32.add(t, U32.sub(1, v)),
      U32.from_nat(CR.CR.nlen(CR.CR.snoc(c, cl))),
      U32.from_nat(CR.CR.nlen(CR.CR.snoc(c, tl))), et,
      Equal.cong(Nat, U32, U32.from_nat, CR.CR.nlen(CR.CR.snoc(c, cl)),
        CR.CR.nlen(CR.CR.snoc(c, tl)), eln))
  +ei : {U32.inc(i) == U32.from_nat(Nat.add(1n, ni)) : U32} =
    Equal.trans(U32, U32.inc(i), U32.inc(U32.from_nat(ni)),
      U32.from_nat(Nat.add(1n, ni)),
      Equal.cong(U32, U32, z => U32.inc(z), i, U32.from_nat(ni), hni),
      CA.CA.u32_inc_from_nat(ni))
  +ek : {k == Nat.add(Nat.add(1n, ni), Nat.add(1n, rm)) : Nat} =
    Equal.trans(Nat, k, Nat.add(ni, 1n+Nat.add(1n, rm)),
      Nat.add(Nat.add(1n, ni), Nat.add(1n, rm)), hk,
      NatProof.NatPrf.add_succ(ni, Nat.add(1n, rm)))
  (h, (ecl, (epass, (et2, (ei, ek)))))

def LP.next_dup(+d: Nat, -a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +c: Nat, +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat,
    +idxs: +List<Nat>, +selN: +List<Nat>, +ni: Nat, +rm: Nat,
    +t: U32, +i: U32, +v: U32,
    +hc: {c == CR.CR.nnth(selN, ni) : Nat},
    +hn: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +hcl: {cl == tl : +List<Nat>},
    +hpass: {tl == DD.DD.passL(DD.DD.take(ni, selN), Nil{}) : +List<Nat>},
    +ht: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hni: {i == U32.from_nat(ni) : U32},
    +hk: {k == Nat.add(ni, 1n+Nat.add(1n, rm)) : Nat},
    +hm: {CR.CR.mem(c, cl) == True{} : Bool},
    +hv: {v == Bool.to_u32(CR.CR.mem(c, cl)) : U32},
    h: CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs)) ->
  LP.CInv(d, a, xs, xs0, cl, tl, o, k, idxs, selN, Nat.add(1n, ni), rm,
    U32.add(t, U32.sub(1, v)), U32.inc(i)):
  +et : {U32.add(t, U32.sub(1, v))
         == U32.from_nat(CR.CR.nlen(cl)) : U32} =
    CP.LP.t_dup(c, cl, t, v, hm, hv,
      Equal.trans(U32, t, U32.from_nat(CR.CR.nlen(tl)),
        U32.from_nat(CR.CR.nlen(cl)), ht,
        Equal.cong(Nat, U32, U32.from_nat, CR.CR.nlen(tl),
          CR.CR.nlen(cl),
          Equal.cong(+List<Nat>, Nat, z => CR.CR.nlen(z), tl, cl,
            Equal.sym(+List<Nat>, cl, tl, hcl)))))
  +eln : {CR.CR.nlen(cl) == CR.CR.nlen(tl) : Nat} =
    Equal.cong(+List<Nat>, Nat, z => CR.CR.nlen(z), cl, tl, hcl)
  +et2 : {U32.add(t, U32.sub(1, v))
          == U32.from_nat(CR.CR.nlen(tl)) : U32} =
    Equal.trans(U32, U32.add(t, U32.sub(1, v)),
      U32.from_nat(CR.CR.nlen(cl)), U32.from_nat(CR.CR.nlen(tl)), et,
      Equal.cong(Nat, U32, U32.from_nat, CR.CR.nlen(cl),
        CR.CR.nlen(tl), eln))
  +ei : {U32.inc(i) == U32.from_nat(Nat.add(1n, ni)) : U32} =
    Equal.trans(U32, U32.inc(i), U32.inc(U32.from_nat(ni)),
      U32.from_nat(Nat.add(1n, ni)),
      Equal.cong(U32, U32, z => U32.inc(z), i, U32.from_nat(ni), hni),
      CA.CA.u32_inc_from_nat(ni))
  +ek : {k == Nat.add(Nat.add(1n, ni), Nat.add(1n, rm)) : Nat} =
    Equal.trans(Nat, k, Nat.add(ni, 1n+Nat.add(1n, rm)),
      Nat.add(Nat.add(1n, ni), Nat.add(1n, rm)), hk,
      NatProof.NatPrf.add_succ(ni, Nat.add(1n, rm)))
  +emm : {CR.CR.mem(c, cl) == CR.CR.mem(c, tl) : Bool} =
    Equal.cong(+List<Nat>, Bool, z => CR.CR.mem(c, z), cl, tl, hcl)
  +hmtl : {CR.CR.mem(c, tl) == True{} : Bool} =
    Equal.trans(Bool, CR.CR.mem(c, tl), CR.CR.mem(c, cl), True{},
      Equal.sym(Bool, CR.CR.mem(c, cl), CR.CR.mem(c, tl), emm), hm)
  +etake : {DD.DD.add(c, tl)
            == DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{})
            : +List<Nat>} = CP.LP.take_pass(c, ni, selN, tl, hc, hpass, hn)
  +eadd : {DD.DD.add(c, tl) == tl : +List<Nat>} =
    DD.DD.add_true(c, tl, hmtl)
  +epass : {tl == DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{})
            : +List<Nat>} =
    Equal.sym(+List<Nat>, DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}),
      tl, Equal.trans(+List<Nat>,
        DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}),
        DD.DD.add(c, tl), tl,
        Equal.sym(+List<Nat>, DD.DD.add(c, tl),
          DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}), etake),
        eadd))
  (h, (hcl, (epass, (et2, (ei, ek)))))

# ---------------------------------------- the next candidate-set read ---
#
# Phase 3's successor case (`rem = 1+rm`) leaves `Array.get(a4, o + inc i)` as
# the pair for the next phase 0.  This reads it as a constructor pair, so the
# fuel induction can continue with a literal state.  The value is the candidate
# index at position `1+ni` of the ghost set.
def LP.read_next(+d: Nat, a: Array<U32>, +xs: +List<U32>, +o: U32,
    +no: Nat, +i: U32, +ni: Nat, +k: Nat, +idxs: +List<Nat>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hko: {Nat.is_lt(Nat.add(no, Nat.add(1n, ni)), FT.FT.pow2(d)) == True{}
           : Bool},
    +ho: {o == U32.from_nat(no) : U32},
    +hi: {i == U32.from_nat(ni) : U32},
    +hs: CMem.CM.Store(d, 0n, a, xs),
    hset: CR.CR.Set(no, k, 0n, xs, idxs),
    +he: {Nat.is_lt(Nat.add(1n, ni), k) == True{} : Bool}) ->
  {Array.get(U32, a, U32.add(o, U32.inc(i)))
   == (a, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))) : Array<U32> & U32}:
  +eadd : {U32.add(o, U32.inc(i))
           == U32.from_nat(Nat.add(no, Nat.add(1n, ni))) : U32} =
    Equal.trans(U32, U32.add(o, U32.inc(i)),
      U32.add(U32.from_nat(no), U32.from_nat(Nat.add(1n, ni))),
      U32.from_nat(Nat.add(no, Nat.add(1n, ni))),
      Equal.trans(U32, U32.add(o, U32.inc(i)),
        U32.add(o, U32.from_nat(Nat.add(1n, ni))),
        U32.add(U32.from_nat(no), U32.from_nat(Nat.add(1n, ni))),
        Equal.cong(U32, U32, z => U32.add(o, z), U32.inc(i),
          U32.from_nat(Nat.add(1n, ni)),
          Equal.trans(U32, U32.inc(i), U32.inc(U32.from_nat(ni)),
            U32.from_nat(Nat.add(1n, ni)),
            Equal.cong(U32, U32, z => U32.inc(z), i, U32.from_nat(ni), hi),
            CA.CA.u32_inc_from_nat(ni))),
        Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(Nat.add(1n, ni))),
          o, U32.from_nat(no), ho)),
      FT.FT.u32_add_from_nat(no, Nat.add(1n, ni)))
  +etn : {U32.to_nat(U32.add(o, U32.inc(i)))
          == Nat.add(no, Nat.add(1n, ni)) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(o, U32.inc(i))),
      U32.to_nat(U32.from_nat(Nat.add(no, Nat.add(1n, ni)))),
      Nat.add(no, Nat.add(1n, ni)),
      Equal.cong(U32, Nat, U32.to_nat, U32.add(o, U32.inc(i)),
        U32.from_nat(Nat.add(no, Nat.add(1n, ni))), eadd),
      FT.FT.u32_to_nat_from_nat(d, Nat.add(no, Nat.add(1n, ni)), hd, hko))
  +hlt : {Nat.is_lt(U32.to_nat(U32.add(o, U32.inc(i))), FT.FT.pow2(d))
          == True{} : Bool} =
    Equal.trans(Bool,
      Nat.is_lt(U32.to_nat(U32.add(o, U32.inc(i))), FT.FT.pow2(d)),
      Nat.is_lt(Nat.add(no, Nat.add(1n, ni)), FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, FT.FT.pow2(d)),
        U32.to_nat(U32.add(o, U32.inc(i))),
        Nat.add(no, Nat.add(1n, ni)), etn), hko)
  +zi : {Arr.Arr.u32_zero_from(d, U32.add(o, U32.inc(i))) == True{} : Bool} =
    FT.FT.u32_zero_from_of_to_nat_lt(d, U32.add(o, U32.inc(i)), hlt)
  +hraw : {Array.get(U32, a, U32.add(o, U32.inc(i)))
           == (a, CS.CS.nth(xs, Nat.add(0n, U32.to_nat(U32.add(o, U32.inc(i))))))
           : Array<U32> & U32} =
    AF.AF.read_pair_u(d, 0n, a, xs, U32.add(o, U32.inc(i)), hd, zi,
      hs, CC.CC.dup4(U32, a))
  +hp1 : {Array.get(U32, a, U32.add(o, U32.inc(i)))
          == (a, CS.CS.nth(xs, Nat.add(no, Nat.add(1n, ni))))
          : Array<U32> & U32} =
    AF.AF.reindex(a, U32.add(o, U32.inc(i)), 0n,
      U32.to_nat(U32.add(o, U32.inc(i))), Nat.add(no, Nat.add(1n, ni)), xs,
      etn, hraw)
  +hsv : {CS.CS.nth(xs, Nat.add(no, Nat.add(0n, Nat.add(1n, ni))))
          == U32.from_nat(CR.CR.nnth(idxs, Nat.add(0n, Nat.add(1n, ni))))
          : U32} =
    CR.CR.set_get(no, k, 0n, Nat.add(1n, ni), xs, idxs, hset, he)
  +e0 : {Nat.add(0n, Nat.add(1n, ni)) == Nat.add(1n, ni) : Nat} = {==}
  +hsv2 : {CS.CS.nth(xs, Nat.add(no, Nat.add(1n, ni)))
           == U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni))) : U32} =
    Equal.trans(U32, CS.CS.nth(xs, Nat.add(no, Nat.add(1n, ni))),
      CS.CS.nth(xs, Nat.add(no, Nat.add(0n, Nat.add(1n, ni)))),
      U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni))),
      Equal.cong(Nat, U32, z => CS.CS.nth(xs, z),
        Nat.add(no, Nat.add(1n, ni)),
        Nat.add(no, Nat.add(0n, Nat.add(1n, ni))),
        Equal.sym(Nat, Nat.add(no, Nat.add(0n, Nat.add(1n, ni))),
          Nat.add(no, Nat.add(1n, ni)),
          Equal.cong(Nat, Nat, z => Nat.add(no, z),
            Nat.add(0n, Nat.add(1n, ni)), Nat.add(1n, ni), e0))),
      Equal.trans(U32,
        CS.CS.nth(xs, Nat.add(no, Nat.add(0n, Nat.add(1n, ni)))),
        U32.from_nat(CR.CR.nnth(idxs, Nat.add(0n, Nat.add(1n, ni)))),
        U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni))), hsv,
        Equal.cong(Nat, U32,
          z => U32.from_nat(CR.CR.nnth(idxs, z)),
          Nat.add(0n, Nat.add(1n, ni)), Nat.add(1n, ni), e0)))
  AF.AF.revalue(a, U32.add(o, U32.inc(i)),
    CS.CS.nth(xs, Nat.add(no, Nat.add(1n, ni))),
    U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni))), hsv2, hp1)

# ---------------------------------------------- the candidate pass's reads ---
#
# One candidate's three reads: the set cell (phase 0), the packed table word
# (phase 1) and the response code's count cell (phase 2).  The three steps are
# chained as one equality, so the writes of phase 3 can start from a literal
# phase-3 state.  Each read consumes one live copy of the array (`c1`..`c3`,
# all propositionally equal to the machine's `a`, which is erased); the reads
# leave the array unchanged, so no copy is returned and the composite needs no
# array work of its own.
def LP.cand_reads(+f: Nat, -a: Array<U32>, -aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    dp: &c1: Array<U32> -> &c2: Array<U32> -> &c3: Array<U32> ->
        &c4: Array<U32> ->
        ({c1 == aL : Array<U32>} & {c2 == c1 : Array<U32>})
        & ({c3 == c2 : Array<U32>} & {c4 == c3 : Array<U32>}),
    +xs: +List<U32>, +o: U32, +no: Nat, +i: U32, +ni: Nat, +k: Nat,
    +idxs: +List<Nat>, +ks: +List<Nat>, +fb: U32, +d: Nat, +rem: Nat,
    +crem: Nat, +cj: U32, +t: U32, +code: U32, +v: U32,
    +cl: +List<Nat>,
    +ho: {o == U32.from_nat(no) : U32},
    +hi: {i == U32.from_nat(ni) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +hnk: {Nat.is_lt(ni, k) == True{} : Bool},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hs: CMem.CM.Store(d, 0n, a, xs),
    hset: CR.CR.Set(no, k, 0n, xs, idxs),
    +htbl: CoreDC.DC.TblOkU(fb, xs, idxs, ks),
    hcount: CR.CR.Count(0n, 256n, xs, cl)) ->
  {DCount.dc_go(3n+f, 0, i, rem, crem, cj, fb, o, t, code, (a, v))
   == DCount.dc_go(f, 3, i, rem, crem, cj, fb, o, t,
        Packed.byte(
          CS.CS.nth(xs, U32.to_nat(U32.shrn(
            U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))),
          U32.and(U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 3)),
        (a, CS.CS.nth(xs, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)))))
   : Array<U32>}:
  (c1, r1) = dp
  (c2, r2) = r1
  (c3, r3) = r2
  (c4, px) = r3
  ((u1, u2), (u3, u4)) = px
  +e1 : {c1 == a : Array<U32>} =
    Equal.trans(Array<U32>, c1, aL, a, u1, eaL)
  +e2 : {c2 == a : Array<U32>} =
    Equal.trans(Array<U32>, c2, c1, a, u2, e1)
  +e3 : {c3 == a : Array<U32>} =
    Equal.trans(Array<U32>, c3, c2, a, u3, e2)
  +hnidx : {Nat.is_lt(ni, CR.CR.nlen(idxs)) == True{} : Bool} =
    CR.CR.lt_rewrite_r(ni, k, CR.CR.nlen(idxs),
      Equal.sym(Nat, CR.CR.nlen(idxs), k, hidxlen), hnk)
  +hnk2 : {Nat.is_lt(Nat.add(no, ni), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(no, ni), Nat.add(no, k), FT.FT.pow2(d),
      BD.BD.is_lt_add_l(ni, k, no, hnk), hfit)
  +hkn : {Nat.is_lt(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), 256n)
          == True{} : Bool} =
    CoreDC.DC.tbl_at_small(fb, xs, CR.CR.nnth(idxs, ni),
      CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)),
      CoreDC.DC.tbl_get(fb, xs, idxs, ks, ni, htbl, hnidx))
  +hdp : {Nat.is_lt(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), FT.FT.pow2(d))
          == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), 256n,
      FT.FT.pow2(d), hkn, hcap)
  +e01 = CRun.CMm.phase0_any(2n+f, rem, crem, cj, fb, o, t, code, v, a, c1, e1, xs,
    k, idxs, i, ni, no, d, ho, hi, hd, hnk2, hs, hset, hnk)
  +e12 = CRun.CMm.phase1(1n+f, rem, crem, cj, fb, o, t, code, a, c2, e2, xs, idxs,
    ks, i, ni, no, d, U32.from_nat(CR.CR.nnth(idxs, ni)), {==}, hd, hlen, hs,
    htbl, hnidx)
  Equal.trans(Array<U32>,
    DCount.dc_go(3n+f, 0, i, rem, crem, cj, fb, o, t, code, (a, v)),
    DCount.dc_go(2n+f, 1, i, rem, crem, cj, fb, o, t, code,
      (a, U32.from_nat(CR.CR.nnth(idxs, ni)))),
    DCount.dc_go(f, 3, i, rem, crem, cj, fb, o, t,
      Packed.byte(
        CS.CS.nth(xs, U32.to_nat(U32.shrn(
          U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))),
        U32.and(U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 3)),
      (a, CS.CS.nth(xs, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))))),
    e01,
    Equal.trans(Array<U32>,
      DCount.dc_go(2n+f, 1, i, rem, crem, cj, fb, o, t, code,
        (a, U32.from_nat(CR.CR.nnth(idxs, ni)))),
      DCount.dc_go(1n+f, 2, i, rem, crem, cj, fb, o, t,
        U32.and(U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 3),
        (a, CS.CS.nth(xs, U32.to_nat(U32.shrn(
          U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))))),
      DCount.dc_go(f, 3, i, rem, crem, cj, fb, o, t,
        Packed.byte(
          CS.CS.nth(xs, U32.to_nat(U32.shrn(
            U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))),
          U32.and(U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 3)),
        (a, CS.CS.nth(xs, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))))),
      e12,
      CRun.CMm.phase2(f, rem, crem, cj, fb, o, t, a, c3, e3, xs, idxs, ks, cl,
        i, ni, d, U32.from_nat(CR.CR.nnth(idxs, ni)),
        CS.CS.nth(xs, U32.to_nat(U32.shrn(
          U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))),
        U32.and(U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 3),
        {==}, {==}, {==}, hd, hlen, hs, hcount, htbl, hnidx, hdp)))

# ------------------------------------------ phase-3 dispatch on the flag ---
#
# The candidate step must choose `phase3_new` or `phase3_dup` from the machine's
# own first-occurrence flag.  `match` is only allowed at the top of a def, so the
# two branch calls live in their own defs and the result type names the
# branch-selected lists through `clnext` / `tlnext`; after the match these
# selectors reduce to the branch's list.
def LP.clnext(+b: Bool, +c: Nat, +cl: +List<Nat>) -> +List<Nat>:
  match b:
    case True{}:
      cl
    case False{}:
      CR.CR.snoc(c, cl)

def LP.tlnext(+b: Bool, +c: Nat, +tl: +List<Nat>) -> +List<Nat>:
  match b:
    case True{}:
      tl
    case False{}:
      CR.CR.snoc(c, tl)

def LP.mark_bridge(+d: Nat, -a1: Array<U32>, -a2: Array<U32>,
    +xs: +List<U32>, +xs0: +List<U32>, +c: Nat, +code: U32,
    +nl: +List<Nat>, +tl: +List<Nat>,
    +e: {a1 == a2 : Array<U32>},
    r: CMem.CM.Store(d, 0n, Array.set(U32, a1, code, 1), CS.CS.set(xs, c, 1))
       & (CR.CR.Count(0n, 256n, CS.CS.set(xs, c, 1), c <> nl)
          & (CR.CR.Touch(0n, CS.CS.set(xs, c, 1), tl)
             & CR.CR.Agree(CS.CS.set(xs, c, 1), xs0)))) ->
  CMem.CM.Store(d, 0n, Array.set(U32, a2, code, 1), CS.CS.set(xs, c, 1))
  & (CR.CR.Count(0n, 256n, CS.CS.set(xs, c, 1), c <> nl)
     & (CR.CR.Touch(0n, CS.CS.set(xs, c, 1), tl)
        & CR.CR.Agree(CS.CS.set(xs, c, 1), xs0))):
  (hs, rest) = r
  +es : {Array.set(U32, a1, code, 1) == Array.set(U32, a2, code, 1)
         : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>, z => Array.set(U32, z, code, 1), a1, a2, e)
  (CMem.CM.store_transport(d, 0n, Array.set(U32, a1, code, 1),
     Array.set(U32, a2, code, 1), CS.CS.set(xs, c, 1), es, hs), rest)

def LP.phase3_any(+d: Nat, a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +c: Nat, +code: U32, +t: U32, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: Nat, +k: Nat, +idxs: +List<Nat>, +b: Bool,
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +hcl: {cl == tl : +List<Nat>},
    +hcode: {code == U32.from_nat(c) : U32},
    +htn: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hc256: {Nat.is_lt(c, 256n) == True{} : Bool},
    +hkc: {Nat.is_lt(c, FT.FT.pow2(d)) == True{} : Bool},
    +hend: {Nat.is_lt(Nat.add(0n, 256n), CS.CS.len(xs)) == True{} : Bool},
    +htle: {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), 512n) == True{} : Bool},
    +ho: {Nat.is_le(768n, o) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk2: {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), FT.FT.pow2(d))
           == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
            : Bool},
    r1: CMem.CM.Store(d, 0n, Array.set(U32, a, code, 1), CS.CS.set(xs, c, 1))
        & (CR.CR.Count(0n, 256n, CS.CS.set(xs, c, 1), c <> cl)
           & (CR.CR.Touch(0n, CS.CS.set(xs, c, 1), tl)
              & CR.CR.Agree(CS.CS.set(xs, c, 1), xs0))),
    h: CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs)) ->
  CMm.CMm.InvD(d,
    Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
    CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
      U32.from_nat(c)),
    xs0, LP.clnext(b, c, cl), LP.tlnext(b, c, tl), o, k, idxs):
  match b:
    case True{}:
      LP.phase3_dup(d, a, xs, xs0, c, code, t, cl, tl, o, k, idxs,
        Equal.sym(Bool, True{}, CR.CR.mem(c, cl), hb), hcode, htn, hc256, hkc,
        hend, htle, ho, hd, hk2, hlen, r1, h)
    case False{}:
      LP.phase3_new(d, a, xs, xs0, c, code, t, cl, tl, o, k, idxs,
        Equal.sym(Bool, False{}, CR.CR.mem(c, cl), hb), hcl, hcode, htn, hc256,
        hkc, hend, htle, ho, hd, hk2, hlen, r1, h)

# The next loop invariant, dispatched on the same flag.  `next_new` and
# `next_dup` differ only in the two ghost lists, which the selectors name.
def LP.next_any(+d: Nat, -a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +c: Nat, +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat,
    +idxs: +List<Nat>, +selN: +List<Nat>, +ni: Nat, +rm: Nat,
    +t: U32, +i: U32, +v: U32, +b: Bool,
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +hc: {c == CR.CR.nnth(selN, ni) : Nat},
    +hn: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +hcl: {cl == tl : +List<Nat>},
    +hpass: {tl == DD.DD.passL(DD.DD.take(ni, selN), Nil{}) : +List<Nat>},
    +ht: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hni: {i == U32.from_nat(ni) : U32},
    +hk: {k == Nat.add(ni, 1n+Nat.add(1n, rm)) : Nat},
    +hv: {v == Bool.to_u32(CR.CR.mem(c, cl)) : U32},
    h: CMm.CMm.InvD(d, a, xs, xs0, LP.clnext(b, c, cl),
         LP.tlnext(b, c, tl), o, k, idxs)) ->
  LP.CInv(d, a, xs, xs0, LP.clnext(b, c, cl), LP.tlnext(b, c, tl), o, k, idxs,
    selN, Nat.add(1n, ni), rm, U32.add(t, U32.sub(1, v)), U32.inc(i)):
  match b:
    case True{}:
      LP.next_dup(d, a, xs, xs0, c, cl, tl, o, k, idxs, selN, ni, rm, t, i, v,
        hc, hn, hcl, hpass, ht, hni, hk,
        Equal.sym(Bool, True{}, CR.CR.mem(c, cl), hb), hv, h)
    case False{}:
      LP.next_new(d, a, xs, xs0, c, cl, tl, o, k, idxs, selN, ni, rm, t, i, v,
        hc, hn, hcl, hpass, ht, hni, hk,
        Equal.sym(Bool, False{}, CR.CR.mem(c, cl), hb), hv, h)

# Repack the six invariant components.  The components are parameters (so the
# Sigma is built from linear binders); a caller holding copyable components can
# pass the copies it still has.  Building the pair directly from `+`-bound
# binders is rejected ("an annotated term (cannot infer)") when the last
# component is a Data predicate, which is why this def exists.
def LP.mk_invd(+d: Nat, -a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat, +idxs: +List<Nat>,
    hs: CMem.CM.Store(d, 0n, a, xs),
    hc: CR.CR.Count(0n, 256n, xs, cl),
    hto: CR.CR.Touch(0n, xs, tl),
    hdis: {DD.DD.distinctB(tl) == True{} : Bool},
    ha: CR.CR.Agree(xs, xs0),
    hset: CR.CR.Set(o, k, 0n, xs, idxs)) ->
  CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs):
  (hs, (hc, (hto, (hdis, (ha, hset)))))

# A two-way copy of a proof or model value.  A `+` binder inside a nested
# `&` destructure cannot be annotated in Bend, so a value needed twice is
# copied through this function value and destructured in the consumer.
def LP.ddup(-T: Data, +x: T) -> &y1: T -> &y2: T -> Unit:
  (x, (x, Unit{}))

def LP.ddup5(-T1: Data, -T2: Data, -T3: Data, -T4: Data, -T5: Data,
    +a: T1, +b: T2, +c: T3, +d: T4, +e: T5) ->
  &a1: T1 -> &a2: T1 -> &b1: T2 -> &b2: T2 ->
  &c1: T3 -> &c2: T3 -> &d1: T4 -> &d2: T4 -> &e1: T5 -> &e2: T5 -> Unit:
  (a, (a, (b, (b, (c, (c, (d, (d, (e, (e, Unit{}))))))))))

def LP.ddup4(-T1: Data, -T2: Data, -T3: Data, -T4: Data,
    +a: T1, +b: T2, +c: T3, +d: T4) ->
  &a1: T1 -> &a2: T1 -> &b1: T2 -> &b2: T2 ->
  &c1: T3 -> &c2: T3 -> &d1: T4 -> &d2: T4 -> Unit:
  (a, (a, (b, (b, (c, (c, (d, (d, Unit{}))))))))

# ------------------------------------------ the phase-3 pair of writes ---
#
# The machine's phase-3 term is
#   Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code).
# `X.setv2n` twice builds the same value as a live array with its model: the
# mark (index `c`, value 1) and the touched append (index `256+nlen tl`, value
# `code`).  The second store lives over the ghost list with `code` at the append
# cell; one `store_ghost` moves it to the phase-3 list, which uses
# `U32.from_nat c` (equal to `code`).  Result: the live array, its model over
# the exact phase-3 ghost list, and the equation between the machine-shaped
# term and the value.
def LP.writes2_go2a(+d: Nat, -aW: Array<U32>, -b1: Array<U32>,
    -x1: Array<U32>, +e1: {x1 == b1 : Array<U32>},
    +xs: +List<U32>, +c: Nat, +code: U32, +t: U32, +tl: +List<Nat>,
    +hcode: {code == U32.from_nat(c) : U32},
    +eb1: {Array.set(U32, aW, U32.from_nat(c), 1) == b1 : Array<U32>},
    r2: Exists(Array<U32>, b =>
      CMem.CM.Store(d, 0n, b,
        CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)), code))
      & {Array.set(U32, x1,
             U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code) == b
         : Array<U32>})) ->
  Exists(Array<U32>, b2 =>
    CMem.CM.Store(d, 0n, b2,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)))
    & {Array.set(U32, Array.set(U32, aW, U32.from_nat(c), 1),
         U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code) == b2
       : Array<U32>}):
  (b2, rest) = r2
  (store2raw, eb2x) = rest
  +eg : {CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
           code)
         == CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
              U32.from_nat(c)) : +List<U32>} =
    Equal.cong(U32, +List<U32>,
      z => CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)), z),
      code, U32.from_nat(c), hcode)
  +store2 : CMem.CM.Store(d, 0n, b2,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c))) =
    CWrite.CW.store_ghost(d, 0n, b2,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)), code),
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)), eg, store2raw)
  +eb2b : {Array.set(U32, b1,
              U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code) == b2
           : Array<U32>} =
    Equal.trans(Array<U32>,
      Array.set(U32, b1, U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code),
      Array.set(U32, x1, U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code),
      b2,
      Equal.cong(Array<U32>, Array<U32>,
        z => Array.set(U32, z,
               U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code),
        b1, x1, Equal.sym(Array<U32>, x1, b1, e1)),
      eb2x)
  +eb1s : {Array.set(U32, Array.set(U32, aW, U32.from_nat(c), 1),
             U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code)
           == Array.set(U32, b1,
                U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code)
           : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      z => Array.set(U32, z,
             U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code),
      Array.set(U32, aW, U32.from_nat(c), 1), b1, eb1)
  +echain : {Array.set(U32, Array.set(U32, aW, U32.from_nat(c), 1),
               U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code)
             == b2 : Array<U32>} =
    Equal.trans(Array<U32>,
      Array.set(U32, Array.set(U32, aW, U32.from_nat(c), 1),
        U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code),
      Array.set(U32, b1,
        U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code),
      b2, eb1s, eb2b)
  Tuple{b2, (store2, echain)}

def LP.writes2_split2(+d: Nat, -aW: Array<U32>, -b1: Array<U32>,
    +xs: +List<U32>, +c: Nat, +code: U32, +t: U32, +tl: +List<Nat>,
    +hcode: {code == U32.from_nat(c) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk2: {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), FT.FT.pow2(d))
           == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
            : Bool},
    +eb1: {Array.set(U32, aW, U32.from_nat(c), 1) == b1 : Array<U32>},
    store1: CMem.CM.Store(d, 0n, b1, CS.CS.set(xs, c, 1)),
    dp: &x1: Array<U32> -> &x2: Array<U32> ->
        ({x1 == b1 : Array<U32>} & {x2 == x1 : Array<U32>})) ->
  Exists(Array<U32>, b2 =>
    CMem.CM.Store(d, 0n, b2,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)))
    & {Array.set(U32, Array.set(U32, aW, U32.from_nat(c), 1),
         U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code) == b2
       : Array<U32>}):
  (x1, r) = dp
  (x2, pe) = r
  (+e1, +e2) = pe
  +els : {CS.CS.len(CS.CS.set(xs, c, 1)) == CS.CS.len(xs) : Nat} =
    CS.CS.len_set(xs, c, 1)
  +heen : {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)),
            CS.CS.len(CS.CS.set(xs, c, 1)))
           == Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), z),
      CS.CS.len(CS.CS.set(xs, c, 1)), CS.CS.len(xs), els)
  +hlen1 : {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)),
             CS.CS.len(CS.CS.set(xs, c, 1))) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(Nat.add(0n, FT.FT.pow2(d)),
        CS.CS.len(CS.CS.set(xs, c, 1))),
      Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)), True{}, heen, hlen)
  +es1 : CMem.CM.Store(d, 0n, x1, CS.CS.set(xs, c, 1)) =
    CMem.CM.store_transport(d, 0n, b1, x1, CS.CS.set(xs, c, 1),
      Equal.sym(Array<U32>, x1, b1, e1), store1)
  LP.writes2_go2a(d, aW, b1, x1, e1, xs, c, code, t, tl, hcode, eb1,
    XS.X.setv2n(d, x1, CS.CS.set(xs, c, 1),
      Nat.add(256n, CR.CR.nlen(tl)), code, hd, hk2, es1, hlen1))

def LP.writes2_split(+d: Nat, -aW: Array<U32>, +xs: +List<U32>, +c: Nat,
    +code: U32, +t: U32, +tl: +List<Nat>,
    +hcode: {code == U32.from_nat(c) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk2: {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), FT.FT.pow2(d))
           == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
            : Bool},
    r1: Exists(Array<U32>, b =>
      CMem.CM.Store(d, 0n, b, CS.CS.set(xs, c, 1))
      & {Array.set(U32, aW, U32.from_nat(c), 1) == b : Array<U32>})) ->
  Exists(Array<U32>, b2 =>
    CMem.CM.Store(d, 0n, b2,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)))
    & {Array.set(U32, Array.set(U32, aW, U32.from_nat(c), 1),
         U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code) == b2
       : Array<U32>}):
  (b1, rest) = r1
  (store1, eb1) = rest
  LP.writes2_split2(d, aW, b1, xs, c, code, t, tl, hcode, hd, hk2, hlen, eb1,
    store1, Arr.Arr.dup(U32, b1))

def LP.writes2(+d: Nat, aW: Array<U32>, +xs: +List<U32>, +c: Nat,
    +code: U32, +t: U32, +tl: +List<Nat>,
    +hcode: {code == U32.from_nat(c) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hkc: {Nat.is_lt(c, FT.FT.pow2(d)) == True{} : Bool},
    +hk2: {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), FT.FT.pow2(d))
           == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
            : Bool},
    hs: CMem.CM.Store(d, 0n, aW, xs)) ->
  Exists(Array<U32>, b =>
    CMem.CM.Store(d, 0n, b,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)))
    & {Array.set(U32, Array.set(U32, aW, U32.from_nat(c), 1),
         U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code) == b
       : Array<U32>}):
  LP.writes2_split(d, aW, xs, c, code, t, tl, hcode, hd, hk2, hlen,
    XS.X.setv2n(d, aW, xs, c, 1, hd, hkc, hs, hlen))

# ---------------------------------------- the candidate block's bookkeeping ---

# The `AllLt` side condition after a phase-3 step.
def LP.allLt_next(+b: Bool, +c: Nat, +tl: +List<Nat>,
    hall: BD.BD.AllLt(tl, 243n),
    +hc: {Nat.is_lt(c, 243n) == True{} : Bool}) ->
  BD.BD.AllLt(LP.tlnext(b, c, tl), 243n):
  match b:
    case True{}:
      hall
    case False{}:
      BD.BD.allLt_snoc(c, tl, 243n, hall, hc)

# Move an `InvD` along a propositionally equal array.  Only the `Store`
# component depends on the array; the region predicates are about the ghost
# list.
def LP.invd_move(+d: Nat, -a1: Array<U32>, -a2: Array<U32>,
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +e: {a1 == a2 : Array<U32>},
    h: CMm.CMm.InvD(d, a1, xs, xs0, cl, tl, o, k, idxs)) ->
  CMm.CMm.InvD(d, a2, xs, xs0, cl, tl, o, k, idxs):
  (hs, (hc, (hto, (hdis, (ha, hset))))) = h
  +hs2 : CMem.CM.Store(d, 0n, a2, xs) =
    CMem.CM.store_transport(d, 0n, a1, a2, xs, e, hs)
  LP.mk_invd(d, a2, xs, xs0, cl, tl, o, k, idxs, hs2, hc, hto, hdis, ha, hset)

# ------------------------------------------ the last candidate step ---
#
# The base case `rem = 0`: the same four phases, but phase 3 takes the machine's
# `phase3_last` branch and the block ends in the clear pass (`FInv`) with
# `cj = 0` and `crem = to_nat(t2)`.  The ghost list facts are the same as
# `next_new` / `next_dup`; only the end of the candidate prefix needs the
# `take(k, selN) = selN` rewrite.

def LP.take_end(+selN: +List<Nat>, +ni: Nat, +k: Nat,
    +hkE: {Nat.add(1n, ni) == k : Nat},
    +hnsel: {CR.CR.nlen(selN) == k : Nat}) ->
  {DD.DD.take(Nat.add(1n, ni), selN) == selN : +List<Nat>}:
  +hsel : {CR.CR.nlen(selN) == Nat.add(1n, ni) : Nat} =
    Equal.trans(Nat, CR.CR.nlen(selN), k, Nat.add(1n, ni), hnsel,
      Equal.sym(Nat, Nat.add(1n, ni), k, hkE))
  Equal.trans(+List<Nat>, DD.DD.take(Nat.add(1n, ni), selN),
    DD.DD.take(CR.CR.nlen(selN), selN), selN,
    Equal.cong(Nat, +List<Nat>, z => DD.DD.take(z, selN),
      Nat.add(1n, ni), CR.CR.nlen(selN),
      Equal.sym(Nat, CR.CR.nlen(selN), Nat.add(1n, ni), hsel)),
    DD.DD.take_nlen(selN))

# Assemble the clear-pass invariant from an `InvD`, its ghost list equations and
# the code-space bound.  `t` is the candidate count `nlen tl`; the round trip
# `to_nat(from_nat(nlen tl)) = nlen tl` needs the pigeonhole bound.
def LP.finv_pack(+d: Nat, -a: Array<U32>, +xs: +List<U32>, +xs0: +List<U32>,
    +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +selN: +List<Nat>, +t: U32,
    +hall: BD.BD.AllLt(tl, 243n),
    +hdist: {DD.DD.distinctB(tl) == True{} : Bool},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hnd: {cl == CR.CR.ndrop(0n, tl) : +List<Nat>},
    +hpass: {tl == DD.DD.passL(selN, Nil{}) : +List<Nat>},
    +ht: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    h: CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs)) ->
  LP.FInv(d, a, xs, xs0, cl, tl, o, k, idxs, selN, 0n, U32.to_nat(t), t):
  +hnle : {Nat.is_le(CR.CR.nlen(tl), 243n) == True{} : Bool} =
    BD.BD.nlen_le(243n, tl, hall, hdist)
  +h243 : {Nat.is_lt(243n, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(243n, 256n, FT.FT.pow2(d), {==}, hcap)
  +hbnd : {Nat.is_lt(CR.CR.nlen(tl), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(CR.CR.nlen(tl), 243n, FT.FT.pow2(d), hnle, h243)
  +htn : {U32.to_nat(t) == CR.CR.nlen(tl) : Nat} =
    Equal.trans(Nat, U32.to_nat(t),
      U32.to_nat(U32.from_nat(CR.CR.nlen(tl))), CR.CR.nlen(tl),
      Equal.cong(U32, Nat, U32.to_nat, t, U32.from_nat(CR.CR.nlen(tl)), ht),
      FT.FT.u32_to_nat_from_nat(d, CR.CR.nlen(tl), hd, hbnd))
  +hz : {Nat.add(0n, U32.to_nat(t)) == U32.to_nat(t) : Nat} = {==}
  +hcrem : {CR.CR.nlen(tl) == Nat.add(0n, U32.to_nat(t)) : Nat} =
    Equal.trans(Nat, CR.CR.nlen(tl), U32.to_nat(t),
      Nat.add(0n, U32.to_nat(t)), Equal.sym(Nat, U32.to_nat(t),
        CR.CR.nlen(tl), htn), Equal.sym(Nat, Nat.add(0n, U32.to_nat(t)),
        U32.to_nat(t), hz))
  (h, (hnd, (hpass, (ht, hcrem))))

def LP.finv_move(+d: Nat, -a1: Array<U32>, -a2: Array<U32>,
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +cj: Nat, +crem: Nat, +t: U32,
    +e: {a1 == a2 : Array<U32>},
    h: LP.FInv(d, a1, xs, xs0, cl, tl, o, k, idxs, selN, cj, crem, t)) ->
  LP.FInv(d, a2, xs, xs0, cl, tl, o, k, idxs, selN, cj, crem, t):
  (hinv, rest) = h
  (LP.invd_move(d, a1, a2, xs, xs0, cl, tl, o, k, idxs, e, hinv), rest)

def LP.finv_shift(+d: Nat, -a: Array<U32>, -a0: Array<U32>,
    +ea: {a == a0 : Array<U32>}, +xs: +List<U32>, +xs0: +List<U32>,
    +cl: +List<Nat>, +tl: +List<Nat>, +xt: +List<Nat>, +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +selN: +List<Nat>, +c: Nat, +code: U32, +t: U32, +t2: U32,
    h: LP.FInv(d,
      Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(xt)),
        U32.from_nat(c)),
      xs0, cl, tl, o, k, idxs, selN, 0n, U32.to_nat(t2), t2)) ->
  LP.FInv(d,
    Array.set(U32, Array.set(U32, a0, code, 1), U32.add(256, t), code),
    CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(xt)),
      U32.from_nat(c)),
    xs0, cl, tl, o, k, idxs, selN, 0n, U32.to_nat(t2), t2):
  +eIn : {Array.set(U32, a, code, 1) == Array.set(U32, a0, code, 1) : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>, z => Array.set(U32, z, code, 1), a, a0, ea)
  +eA : {Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code)
         == Array.set(U32, Array.set(U32, a0, code, 1), U32.add(256, t), code)
         : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      z => Array.set(U32, z, U32.add(256, t), code),
      Array.set(U32, a, code, 1), Array.set(U32, a0, code, 1), eIn)
  LP.finv_move(d,
    Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
    Array.set(U32, Array.set(U32, a0, code, 1), U32.add(256, t), code),
    CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(xt)),
      U32.from_nat(c)),
    xs0, cl, tl, o, k, idxs, selN, 0n, U32.to_nat(t2), t2, eA, h)

def LP.last_new(+d: Nat, -a: Array<U32>, -a0: Array<U32>,
    +ea: {a == a0 : Array<U32>}, +xs: +List<U32>, +xs0: +List<U32>,
    +c: Nat, +code: U32, +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat,
    +idxs: +List<Nat>, +selN: +List<Nat>, +ni: Nat,
    +t: U32, +i: U32, +v: U32,
    +hc: {c == CR.CR.nnth(selN, ni) : Nat},
    +hn: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +hcl: {cl == tl : +List<Nat>},
    +hpass: {tl == DD.DD.passL(DD.DD.take(ni, selN), Nil{}) : +List<Nat>},
    +ht: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hni: {i == U32.from_nat(ni) : U32},
    +hk: {k == Nat.add(ni, 1n) : Nat},
    +hnsel: {CR.CR.nlen(selN) == k : Nat},
    +hm: {CR.CR.mem(c, cl) == False{} : Bool},
    +hv: {v == Bool.to_u32(CR.CR.mem(c, cl)) : U32},
    +hall: BD.BD.AllLt(tl, 243n),
    +hdist: {DD.DD.distinctB(tl) == True{} : Bool},
    +hc243: {Nat.is_lt(c, 243n) == True{} : Bool},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    h: CMm.CMm.InvD(d,
         Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
         CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
           U32.from_nat(c)),
         xs0, CR.CR.snoc(c, cl), CR.CR.snoc(c, tl), o, k, idxs)) ->
  LP.FInv(d,
    Array.set(U32, Array.set(U32, a0, code, 1), U32.add(256, t), code),
    CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
      U32.from_nat(c)),
    xs0, CR.CR.snoc(c, cl), CR.CR.snoc(c, tl), o, k, idxs, selN, 0n,
    U32.to_nat(U32.add(t, U32.sub(1, v))), U32.add(t, U32.sub(1, v))):
  +emm : {CR.CR.mem(c, cl) == CR.CR.mem(c, tl) : Bool} =
    Equal.cong(+List<Nat>, Bool, z => CR.CR.mem(c, z), cl, tl, hcl)
  +hmtl : {CR.CR.mem(c, tl) == False{} : Bool} =
    Equal.trans(Bool, CR.CR.mem(c, tl), CR.CR.mem(c, cl), False{},
      Equal.sym(Bool, CR.CR.mem(c, cl), CR.CR.mem(c, tl), emm), hm)
  +ecl : {CR.CR.snoc(c, cl) == CR.CR.snoc(c, tl) : +List<Nat>} =
    Equal.cong(+List<Nat>, +List<Nat>, z => CR.CR.snoc(c, z), cl, tl, hcl)
  +etake : {DD.DD.add(c, tl)
            == DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{})
            : +List<Nat>} = CP.LP.take_pass(c, ni, selN, tl, hc, hpass, hn)
  +esnoc : {DD.DD.add(c, tl) == CR.CR.snoc(c, tl) : +List<Nat>} =
    DD.DD.add_false(c, tl, hmtl)
  +epass0 : {CR.CR.snoc(c, tl)
             == DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{})
             : +List<Nat>} =
    Equal.trans(+List<Nat>, CR.CR.snoc(c, tl), DD.DD.add(c, tl),
      DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}),
      Equal.sym(+List<Nat>, DD.DD.add(c, tl), CR.CR.snoc(c, tl), esnoc), etake)
  +hcomm : {Nat.add(ni, 1n) == Nat.add(1n, ni) : Nat} =
    NatProof.NatPrf.add_comm(ni, 1n)
  +hkE : {Nat.add(1n, ni) == k : Nat} =
    Equal.trans(Nat, Nat.add(1n, ni), Nat.add(ni, 1n), k,
      Equal.sym(Nat, Nat.add(ni, 1n), Nat.add(1n, ni), hcomm),
      Equal.sym(Nat, k, Nat.add(ni, 1n), hk))
  +htake : {DD.DD.take(Nat.add(1n, ni), selN) == selN : +List<Nat>} =
    LP.take_end(selN, ni, k, hkE, hnsel)
  +epass : {CR.CR.snoc(c, tl) == DD.DD.passL(selN, Nil{}) : +List<Nat>} =
    Equal.trans(+List<Nat>, CR.CR.snoc(c, tl),
      DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}),
      DD.DD.passL(selN, Nil{}), epass0,
      Equal.cong(+List<Nat>, +List<Nat>, z => DD.DD.passL(z, Nil{}),
        DD.DD.take(Nat.add(1n, ni), selN), selN, htake))
  +et : {U32.add(t, U32.sub(1, v))
         == U32.from_nat(CR.CR.nlen(CR.CR.snoc(c, cl))) : U32} =
    CP.LP.t_new(c, cl, t, v, hm, hv,
      Equal.trans(U32, t, U32.from_nat(CR.CR.nlen(tl)),
        U32.from_nat(CR.CR.nlen(cl)), ht,
        Equal.cong(Nat, U32, U32.from_nat, CR.CR.nlen(tl),
          CR.CR.nlen(cl),
          Equal.cong(+List<Nat>, Nat, z => CR.CR.nlen(z), tl, cl,
            Equal.sym(+List<Nat>, cl, tl, hcl)))))
  +eln : {CR.CR.nlen(CR.CR.snoc(c, cl)) == CR.CR.nlen(CR.CR.snoc(c, tl)) : Nat} =
    Equal.cong(+List<Nat>, Nat, z => CR.CR.nlen(z), CR.CR.snoc(c, cl),
      CR.CR.snoc(c, tl), ecl)
  +et2 : {U32.add(t, U32.sub(1, v))
          == U32.from_nat(CR.CR.nlen(CR.CR.snoc(c, tl))) : U32} =
    Equal.trans(U32, U32.add(t, U32.sub(1, v)),
      U32.from_nat(CR.CR.nlen(CR.CR.snoc(c, cl))),
      U32.from_nat(CR.CR.nlen(CR.CR.snoc(c, tl))), et,
      Equal.cong(Nat, U32, U32.from_nat, CR.CR.nlen(CR.CR.snoc(c, cl)),
        CR.CR.nlen(CR.CR.snoc(c, tl)), eln))
  +hall2 : BD.BD.AllLt(CR.CR.snoc(c, tl), 243n) =
    BD.BD.allLt_snoc(c, tl, 243n, hall, hc243)
  +hdist2 : {DD.DD.distinctB(CR.CR.snoc(c, tl)) == True{} : Bool} =
    DD.DD.distinctB_snoc(c, tl, hdist, hmtl)
  +hnd : {CR.CR.snoc(c, cl) == CR.CR.ndrop(0n, CR.CR.snoc(c, tl)) : +List<Nat>} =
    Equal.trans(+List<Nat>, CR.CR.snoc(c, cl), CR.CR.snoc(c, tl),
      CR.CR.ndrop(0n, CR.CR.snoc(c, tl)), ecl,
      Equal.sym(+List<Nat>, CR.CR.ndrop(0n, CR.CR.snoc(c, tl)),
        CR.CR.snoc(c, tl), CR.CR.ndrop_zero(CR.CR.snoc(c, tl))))
  LP.finv_shift(d, a, a0, ea, xs, xs0, CR.CR.snoc(c, cl), CR.CR.snoc(c, tl), tl, o, k,
    idxs, selN, c, code, t, U32.add(t, U32.sub(1, v)),
    LP.finv_pack(d,
      Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)),
      xs0, CR.CR.snoc(c, cl), CR.CR.snoc(c, tl), o, k,
      idxs, selN, U32.add(t, U32.sub(1, v)), hall2, hdist2, hcap, hd, hnd,
      epass, et2, h))

def LP.last_dup(+d: Nat, -a: Array<U32>, -a0: Array<U32>,
    +ea: {a == a0 : Array<U32>}, +xs: +List<U32>, +xs0: +List<U32>,
    +c: Nat, +code: U32, +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat,
    +idxs: +List<Nat>, +selN: +List<Nat>, +ni: Nat,
    +t: U32, +i: U32, +v: U32,
    +hc: {c == CR.CR.nnth(selN, ni) : Nat},
    +hn: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +hcl: {cl == tl : +List<Nat>},
    +hpass: {tl == DD.DD.passL(DD.DD.take(ni, selN), Nil{}) : +List<Nat>},
    +ht: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hni: {i == U32.from_nat(ni) : U32},
    +hk: {k == Nat.add(ni, 1n) : Nat},
    +hnsel: {CR.CR.nlen(selN) == k : Nat},
    +hm: {CR.CR.mem(c, cl) == True{} : Bool},
    +hv: {v == Bool.to_u32(CR.CR.mem(c, cl)) : U32},
    +hall: BD.BD.AllLt(tl, 243n),
    +hdist: {DD.DD.distinctB(tl) == True{} : Bool},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    h: CMm.CMm.InvD(d,
         Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
         CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
           U32.from_nat(c)),
         xs0, cl, tl, o, k, idxs)) ->
  LP.FInv(d,
    Array.set(U32, Array.set(U32, a0, code, 1), U32.add(256, t), code),
    CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
      U32.from_nat(c)),
    xs0, cl, tl, o, k, idxs, selN, 0n,
    U32.to_nat(U32.add(t, U32.sub(1, v))), U32.add(t, U32.sub(1, v))):
  +et : {U32.add(t, U32.sub(1, v))
         == U32.from_nat(CR.CR.nlen(cl)) : U32} =
    CP.LP.t_dup(c, cl, t, v, hm, hv,
      Equal.trans(U32, t, U32.from_nat(CR.CR.nlen(tl)),
        U32.from_nat(CR.CR.nlen(cl)), ht,
        Equal.cong(Nat, U32, U32.from_nat, CR.CR.nlen(tl),
          CR.CR.nlen(cl),
          Equal.cong(+List<Nat>, Nat, z => CR.CR.nlen(z), tl, cl,
            Equal.sym(+List<Nat>, cl, tl, hcl)))))
  +eln : {CR.CR.nlen(cl) == CR.CR.nlen(tl) : Nat} =
    Equal.cong(+List<Nat>, Nat, z => CR.CR.nlen(z), cl, tl, hcl)
  +et2 : {U32.add(t, U32.sub(1, v))
          == U32.from_nat(CR.CR.nlen(tl)) : U32} =
    Equal.trans(U32, U32.add(t, U32.sub(1, v)),
      U32.from_nat(CR.CR.nlen(cl)), U32.from_nat(CR.CR.nlen(tl)), et,
      Equal.cong(Nat, U32, U32.from_nat, CR.CR.nlen(cl),
        CR.CR.nlen(tl), eln))
  +emm : {CR.CR.mem(c, cl) == CR.CR.mem(c, tl) : Bool} =
    Equal.cong(+List<Nat>, Bool, z => CR.CR.mem(c, z), cl, tl, hcl)
  +hmtl : {CR.CR.mem(c, tl) == True{} : Bool} =
    Equal.trans(Bool, CR.CR.mem(c, tl), CR.CR.mem(c, cl), True{},
      Equal.sym(Bool, CR.CR.mem(c, cl), CR.CR.mem(c, tl), emm), hm)
  +etake : {DD.DD.add(c, tl)
            == DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{})
            : +List<Nat>} = CP.LP.take_pass(c, ni, selN, tl, hc, hpass, hn)
  +eadd : {DD.DD.add(c, tl) == tl : +List<Nat>} =
    DD.DD.add_true(c, tl, hmtl)
  +epass0 : {tl == DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{})
             : +List<Nat>} =
    Equal.sym(+List<Nat>,
      DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}), tl,
      Equal.trans(+List<Nat>,
        DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}),
        DD.DD.add(c, tl), tl,
        Equal.sym(+List<Nat>, DD.DD.add(c, tl),
          DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}), etake),
        eadd))
  +hcomm : {Nat.add(ni, 1n) == Nat.add(1n, ni) : Nat} =
    NatProof.NatPrf.add_comm(ni, 1n)
  +hkE : {Nat.add(1n, ni) == k : Nat} =
    Equal.trans(Nat, Nat.add(1n, ni), Nat.add(ni, 1n), k,
      Equal.sym(Nat, Nat.add(ni, 1n), Nat.add(1n, ni), hcomm),
      Equal.sym(Nat, k, Nat.add(ni, 1n), hk))
  +htake : {DD.DD.take(Nat.add(1n, ni), selN) == selN : +List<Nat>} =
    LP.take_end(selN, ni, k, hkE, hnsel)
  +epass : {tl == DD.DD.passL(selN, Nil{}) : +List<Nat>} =
    Equal.trans(+List<Nat>, tl,
      DD.DD.passL(DD.DD.take(Nat.add(1n, ni), selN), Nil{}),
      DD.DD.passL(selN, Nil{}), epass0,
      Equal.cong(+List<Nat>, +List<Nat>, z => DD.DD.passL(z, Nil{}),
        DD.DD.take(Nat.add(1n, ni), selN), selN, htake))
  +hnd : {cl == CR.CR.ndrop(0n, tl) : +List<Nat>} =
    Equal.trans(+List<Nat>, cl, tl, CR.CR.ndrop(0n, tl), hcl,
      Equal.sym(+List<Nat>, CR.CR.ndrop(0n, tl), tl, CR.CR.ndrop_zero(tl)))
  LP.finv_shift(d, a, a0, ea, xs, xs0, cl, tl, tl, o, k, idxs, selN, c, code, t,
    U32.add(t, U32.sub(1, v)),
    LP.finv_pack(d,
      Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)),
      xs0, cl, tl, o, k, idxs, selN,
      U32.add(t, U32.sub(1, v)), hall, hdist, hcap, hd, hnd, epass, et2, h))

# The clear-pass invariant, selected by the machine's first-occurrence flag.
# A `Type`-valued match reduces in the expected type of a branch, which the
# list selectors cannot do when the dependent invariant is the whole goal.
def LP.finv_branch(+b: Bool, +d: Nat, a: Array<U32>, +xs: +List<U32>,
    +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat,
    +idxs: +List<Nat>, +selN: +List<Nat>, +c: Nat, +t: U32) -> Type:
  match b:
    case True{}:
      LP.FInv(d, a, xs, xs0, cl, tl, o, k, idxs, selN, 0n, U32.to_nat(t), t)
    case False{}:
      LP.FInv(d, a, xs, xs0, CR.CR.snoc(c, cl), CR.CR.snoc(c, tl), o, k,
        idxs, selN, 0n, U32.to_nat(t), t)

def LP.last_any(+d: Nat, a: Array<U32>, -a0: Array<U32>,
    +ea: {a == a0 : Array<U32>}, +xs: +List<U32>, +xs0: +List<U32>,
    +c: Nat, +code: U32, +cl: +List<Nat>, +tl: +List<Nat>, +o: Nat, +k: Nat,
    +idxs: +List<Nat>, +selN: +List<Nat>, +ni: Nat, +t: U32, +i: U32,
    +v: U32, +b: Bool,
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +hc: {c == CR.CR.nnth(selN, ni) : Nat},
    +hn: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +hcl: {cl == tl : +List<Nat>},
    +hpass: {tl == DD.DD.passL(DD.DD.take(ni, selN), Nil{}) : +List<Nat>},
    +ht: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hni: {i == U32.from_nat(ni) : U32},
    +hk: {k == Nat.add(ni, 1n) : Nat},
    +hnsel: {CR.CR.nlen(selN) == k : Nat},
    +hv: {v == Bool.to_u32(CR.CR.mem(c, cl)) : U32},
    +hall: BD.BD.AllLt(tl, 243n),
    +hdist: {DD.DD.distinctB(tl) == True{} : Bool},
    +hc243: {Nat.is_lt(c, 243n) == True{} : Bool},
    +hcode: {code == U32.from_nat(c) : U32},
    +hc256: {Nat.is_lt(c, 256n) == True{} : Bool},
    +hkc: {Nat.is_lt(c, FT.FT.pow2(d)) == True{} : Bool},
    +hend: {Nat.is_lt(Nat.add(0n, 256n), CS.CS.len(xs)) == True{} : Bool},
    +htle: {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), 512n) == True{} : Bool},
    +ho: {Nat.is_le(768n, o) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk2: {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), FT.FT.pow2(d))
           == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
            : Bool},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    r1: CMem.CM.Store(d, 0n, Array.set(U32, a, code, 1), CS.CS.set(xs, c, 1))
        & (CR.CR.Count(0n, 256n, CS.CS.set(xs, c, 1), c <> cl)
           & (CR.CR.Touch(0n, CS.CS.set(xs, c, 1), tl)
              & CR.CR.Agree(CS.CS.set(xs, c, 1), xs0))),
    h: CMm.CMm.InvD(d, a, xs, xs0, cl, tl, o, k, idxs)) ->
  LP.finv_branch(b, d,
    Array.set(U32, Array.set(U32, a0, code, 1), U32.add(256, t), code),
    CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
      U32.from_nat(c)),
    xs0, cl, tl, o, k, idxs, selN, c, U32.add(t, U32.sub(1, v))):
  match b:
    case True{}:
      LP.last_dup(d, a, a0, ea, xs, xs0, c, code, cl, tl, o, k, idxs, selN, ni, t,
        i, v, hc, hn, hcl, hpass, ht, hni, hk, hnsel,
        Equal.sym(Bool, True{}, CR.CR.mem(c, cl), hb), hv, hall, hdist, hcap,
        hd,
        LP.phase3_dup(d, a, xs, xs0, c, code, t, cl, tl, o, k, idxs,
          Equal.sym(Bool, True{}, CR.CR.mem(c, cl), hb), hcode, ht, hc256, hkc,
          hend, htle, ho, hd, hk2, hlen, r1, h))
    case False{}:
      LP.last_new(d, a, a0, ea, xs, xs0, c, code, cl, tl, o, k, idxs, selN, ni, t,
        i, v, hc, hn, hcl, hpass, ht, hni, hk, hnsel,
        Equal.sym(Bool, False{}, CR.CR.mem(c, cl), hb), hv, hall, hdist, hc243,
        hcap, hd,
        LP.phase3_new(d, a, xs, xs0, c, code, t, cl, tl, o, k, idxs,
          Equal.sym(Bool, False{}, CR.CR.mem(c, cl), hb), hcl, hcode, ht, hc256,
          hkc, hend, htle, ho, hd, hk2, hlen, r1, h))

# The pack of one candidate block.  It receives the two write results
# (`writes2` and `phase3_any`) as parameters, duplicates the candidate range
# proof, and produces the next live array, the next loop invariant and the
# machine equality.  The two copies of the array (`bR` for the next read,
# `bOut` for the returned value) come from one `Arr.dup`.
def LP.cand_pack2(+f: Nat, +d: Nat, -a: Array<U32>, -b2: Array<U32>,
    dpB: &bR: Array<U32> -> &bOut: Array<U32> ->
        ({bR == b2 : Array<U32>} & {bOut == bR : Array<U32>}),
    -cWrite: Array<U32>, +eCW: {cWrite == a : Array<U32>},
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: U32, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ni: Nat, +rm: Nat, +t: U32, +i: U32, +v0: U32, +v: U32, +c: Nat,
    +fb: U32, +crem: Nat, +cj: U32, +b: Bool, +code: U32,
    +hcsel: {c == CR.CR.nnth(selN, ni) : Nat},
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +hiC: {i == U32.from_nat(ni) : U32},
    +he: {Nat.is_lt(Nat.add(1n, ni), k) == True{} : Bool},
    +he1: {Nat.is_lt(Nat.add(no, Nat.add(1n, ni)), FT.FT.pow2(d))
           == True{} : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    +hlen: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +ho: {o == U32.from_nat(no) : U32},
    +hnsel: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +hkC: {k == Nat.add(ni, 1n+Nat.add(1n, rm)) : Nat},
    +hcl: {cl == tl : +List<Nat>},
    +hpass: {tl == DD.DD.passL(DD.DD.take(ni, selN), Nil{}) : +List<Nat>},
    +ht: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hv: {v == Bool.to_u32(CR.CR.mem(c, cl)) : U32},
    +hcode: {code == U32.from_nat(c) : U32},
    +hread: {DCount.dc_go(4n+f, 0, i, 1n+rm, crem, cj, fb, o, t, 0, (a, v0))
              == DCount.dc_go(1n+f, 3, i, 1n+rm, crem, cj, fb, o, t, code,
                   (a, v)) : Array<U32>},
    hallout: BD.BD.AllLt(LP.tlnext(b, c, tl), 243n),
    dpSet: &hsetA: CR.CR.Set(no, k, 0n,
        CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
          U32.from_nat(c)), idxs) ->
      &hsetB: CR.CR.Set(no, k, 0n,
        CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
          U32.from_nat(c)), idxs) -> Unit,
    +storeB2: CMem.CM.Store(d, 0n, b2,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c))),
    +eAset: {Array.set(U32, Array.set(U32, cWrite, U32.from_nat(c), 1),
               U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code) == b2
             : Array<U32>},
    hc3: CR.CR.Count(0n, 256n,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)), LP.clnext(b, c, cl)),
    hto3: CR.CR.Touch(0n,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)), LP.tlnext(b, c, tl)),
    +hdis3: {DD.DD.distinctB(LP.tlnext(b, c, tl)) == True{} : Bool},
    ha3: CR.CR.Agree(
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)), xs0)) ->
  Exists(Array<U32>, bOut =>
    LP.CInv(d, bOut,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)),
      xs0, LP.clnext(b, c, cl), LP.tlnext(b, c, tl), no, k, idxs, selN,
      Nat.add(1n, ni), rm, U32.add(t, U32.sub(1, v)), U32.inc(i))
    & (BD.BD.AllLt(LP.tlnext(b, c, tl), 243n)
       & {DCount.dc_go(4n+f, 0, i, 1n+rm, crem, cj, fb, o, t, 0, (a, v0))
          == DCount.dc_go(f, 0, U32.inc(i), rm, crem, cj, fb, o,
               U32.add(t, U32.sub(1, v)), 0,
               (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))))
          : Array<U32>})):
  (bR, pr) = dpB
  (bOut, px) = pr
  (+eR, +eO) = px
  (hsetA, ps) = dpSet
  (hsetB, _) = ps
  +eBO : {b2 == bOut : Array<U32>} =
    Equal.sym(Array<U32>, bOut, b2,
      Equal.trans(Array<U32>, bOut, bR, b2, eO, eR))
  +hsBR : CMem.CM.Store(d, 0n, bR,
            CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
              U32.from_nat(c))) =
    CMem.CM.store_transport(d, 0n, b2, bR,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)), Equal.sym(Array<U32>, bR, b2, eR), storeB2)
  +hsBO : CMem.CM.Store(d, 0n, bOut,
            CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
              U32.from_nat(c))) =
    CMem.CM.store_transport(d, 0n, b2, bOut,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)), eBO, storeB2)
  hInv : CMm.CMm.InvD(d, bOut,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)),
      xs0, LP.clnext(b, c, cl), LP.tlnext(b, c, tl), no, k, idxs) =
    LP.mk_invd(d, bOut,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)),
      xs0, LP.clnext(b, c, cl), LP.tlnext(b, c, tl), no, k, idxs,
      hsBO, hc3, hto3, hdis3, ha3, hsetA)
  hcinv : LP.CInv(d, bOut,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)),
      xs0, LP.clnext(b, c, cl), LP.tlnext(b, c, tl), no, k, idxs, selN,
      Nat.add(1n, ni), rm, U32.add(t, U32.sub(1, v)), U32.inc(i)) =
    LP.next_any(d, bOut,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)),
      xs0, c, cl, tl, no, k, idxs, selN, ni, rm, t, i, v, b, hb, hcsel, hnsel,
      hcl, hpass, ht, hiC, hkC, hv, hInv)
  hpair : {Array.get(U32, bR, U32.add(o, U32.inc(i)))
            == (bR, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni))))
            : Array<U32> & U32} =
    LP.read_next(d, bR,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)), o, no, i, ni, k, idxs, hd, he1, ho, hiC, hsBR,
      hsetB, he)
  +eIn1 : {Array.set(U32, a, code, 1)
           == Array.set(U32, cWrite, code, 1) : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>, z => Array.set(U32, z, code, 1),
      a, cWrite, Equal.sym(Array<U32>, cWrite, a, eCW))
  +eIn2 : {Array.set(U32, cWrite, code, 1)
           == Array.set(U32, cWrite, U32.from_nat(c), 1) : Array<U32>} =
    Equal.cong(U32, Array<U32>, z => Array.set(U32, cWrite, z, 1),
      code, U32.from_nat(c), hcode)
  +eInner : {Array.set(U32, a, code, 1)
             == Array.set(U32, cWrite, U32.from_nat(c), 1) : Array<U32>} =
    Equal.trans(Array<U32>, Array.set(U32, a, code, 1),
      Array.set(U32, cWrite, code, 1),
      Array.set(U32, cWrite, U32.from_nat(c), 1), eIn1, eIn2)
  +eIdx1 : {U32.add(256, t) == U32.add(256, U32.from_nat(CR.CR.nlen(tl)))
            : U32} =
    Equal.cong(U32, U32, z => U32.add(256, z), t,
      U32.from_nat(CR.CR.nlen(tl)), ht)
  +eIdx : {U32.add(256, t)
           == U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))) : U32} =
    Equal.trans(U32, U32.add(256, t),
      U32.add(256, U32.from_nat(CR.CR.nlen(tl))),
      U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), eIdx1,
      FT.FT.u32_add_from_nat(256n, CR.CR.nlen(tl)))
  +eA1 : {Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code)
          == Array.set(U32, Array.set(U32, cWrite, U32.from_nat(c), 1),
               U32.add(256, t), code) : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      z => Array.set(U32, z, U32.add(256, t), code),
      Array.set(U32, a, code, 1),
      Array.set(U32, cWrite, U32.from_nat(c), 1), eInner)
  +eA2 : {Array.set(U32, Array.set(U32, cWrite, U32.from_nat(c), 1),
             U32.add(256, t), code)
          == Array.set(U32, Array.set(U32, cWrite, U32.from_nat(c), 1),
               U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code)
          : Array<U32>} =
    Equal.cong(U32, Array<U32>,
      z => Array.set(U32, Array.set(U32, cWrite, U32.from_nat(c), 1), z, code),
      U32.add(256, t), U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), eIdx)
  +eA4Aset : {Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code)
              == Array.set(U32, Array.set(U32, cWrite, U32.from_nat(c), 1),
                   U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code)
              : Array<U32>} =
    Equal.trans(Array<U32>,
      Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
      Array.set(U32, Array.set(U32, cWrite, U32.from_nat(c), 1),
        U32.add(256, t), code),
      Array.set(U32, Array.set(U32, cWrite, U32.from_nat(c), 1),
        U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code),
      eA1, eA2)
  +eA4b2 : {Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code)
            == b2 : Array<U32>} =
    Equal.trans(Array<U32>,
      Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
      Array.set(U32, Array.set(U32, cWrite, U32.from_nat(c), 1),
        U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code),
      b2, eA4Aset, eAset)
  +eA4bR : {Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code)
            == bR : Array<U32>} =
    Equal.trans(Array<U32>,
      Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
      b2, bR, eA4b2, Equal.sym(Array<U32>, bR, b2, eR))
  +eLpair : {Array.get(U32,
               Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t),
                 code), U32.add(o, U32.inc(i)))
             == Array.get(U32, bR, U32.add(o, U32.inc(i)))
             : Array<U32> & U32} =
    Equal.cong(Array<U32>, Array<U32> & U32,
      z => Array.get(U32, z, U32.add(o, U32.inc(i))),
      Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
      bR, eA4bR)
  +eRHS : {(bR, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni))))
           == (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni))))
           : Array<U32> & U32} =
    Equal.cong(Array<U32>, Array<U32> & U32,
      z => (z, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))),
      bR, bOut, Equal.sym(Array<U32>, bOut, bR, eO))
  +ePair : {Array.get(U32,
               Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t),
                 code), U32.add(o, U32.inc(i)))
            == (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni))))
            : Array<U32> & U32} =
    Equal.trans(Array<U32> & U32,
      Array.get(U32,
        Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
        U32.add(o, U32.inc(i))),
      Array.get(U32, bR, U32.add(o, U32.inc(i))),
      (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))),
      eLpair, Equal.trans(Array<U32> & U32,
        Array.get(U32, bR, U32.add(o, U32.inc(i))),
        (bR, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))),
        (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))), hpair, eRHS))
  +h3 : {DCount.dc_go(1n+f, 3, i, 1n+rm, crem, cj, fb, o, t, code, (a, v))
         == DCount.dc_go(f, 0, U32.inc(i), rm, crem, cj, fb, o,
              U32.add(t, U32.sub(1, v)), 0,
              Array.get(U32,
                Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t),
                  code), U32.add(o, U32.inc(i)))) : Array<U32>} =
    CRun.CMm.phase3_more(f, i, rm, crem, cj, fb, o, t, code, a, v)
  +hmachine : {DCount.dc_go(4n+f, 0, i, 1n+rm, crem, cj, fb, o, t, 0, (a, v0))
               == DCount.dc_go(f, 0, U32.inc(i), rm, crem, cj, fb, o,
                    U32.add(t, U32.sub(1, v)), 0,
                    (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))))
               : Array<U32>} =
    Equal.trans(Array<U32>,
      DCount.dc_go(4n+f, 0, i, 1n+rm, crem, cj, fb, o, t, 0, (a, v0)),
      DCount.dc_go(f, 0, U32.inc(i), rm, crem, cj, fb, o,
        U32.add(t, U32.sub(1, v)), 0,
        Array.get(U32,
          Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
          U32.add(o, U32.inc(i)))),
      DCount.dc_go(f, 0, U32.inc(i), rm, crem, cj, fb, o,
        U32.add(t, U32.sub(1, v)), 0,
        (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni))))),
      Equal.trans(Array<U32>,
        DCount.dc_go(4n+f, 0, i, 1n+rm, crem, cj, fb, o, t, 0, (a, v0)),
        DCount.dc_go(1n+f, 3, i, 1n+rm, crem, cj, fb, o, t, code, (a, v)),
        DCount.dc_go(f, 0, U32.inc(i), rm, crem, cj, fb, o,
          U32.add(t, U32.sub(1, v)), 0,
          Array.get(U32,
            Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
            U32.add(o, U32.inc(i)))),
        hread, h3),
      Equal.cong(Array<U32> & U32, Array<U32>,
        p => DCount.dc_go(f, 0, U32.inc(i), rm, crem, cj, fb, o,
          U32.add(t, U32.sub(1, v)), 0, p),
        Array.get(U32,
          Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
          U32.add(o, U32.inc(i))),
        (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))), ePair))
  Tuple{bOut, (hcinv, (hallout, hmachine))}

# Destructure the two write results and dispatch to the pack.
def LP.cand_pack(+f: Nat, +d: Nat, -a: Array<U32>, -a3: Array<U32>,
    -cWrite: Array<U32>, +eWr: {cWrite == a : Array<U32>},
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: U32, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ni: Nat, +rm: Nat, +t: U32, +i: U32, +v0: U32, +v: U32, +c: Nat,
    +fb: U32, +crem: Nat, +cj: U32, +b: Bool, +code: U32,
    +hcsel: {c == CR.CR.nnth(selN, ni) : Nat},
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +hiC: {i == U32.from_nat(ni) : U32},
    +he: {Nat.is_lt(Nat.add(1n, ni), k) == True{} : Bool},
    +he1: {Nat.is_lt(Nat.add(no, Nat.add(1n, ni)), FT.FT.pow2(d))
           == True{} : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    +hlen: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +ho: {o == U32.from_nat(no) : U32},
    +hnsel: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +hkC: {k == Nat.add(ni, 1n+Nat.add(1n, rm)) : Nat},
    +hcl: {cl == tl : +List<Nat>},
    +hpass: {tl == DD.DD.passL(DD.DD.take(ni, selN), Nil{}) : +List<Nat>},
    +ht: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hv: {v == Bool.to_u32(CR.CR.mem(c, cl)) : U32},
    +hcode: {code == U32.from_nat(c) : U32},
    +hread: {DCount.dc_go(4n+f, 0, i, 1n+rm, crem, cj, fb, o, t, 0, (a, v0))
              == DCount.dc_go(1n+f, 3, i, 1n+rm, crem, cj, fb, o, t, code,
                   (a, v)) : Array<U32>},
    hall: BD.BD.AllLt(tl, 243n),
    +hc243: {Nat.is_lt(c, 243n) == True{} : Bool},
    r3: CMm.CMm.InvD(d,
          Array.set(U32, Array.set(U32, a3, code, 1), U32.add(256, t), code),
          CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
            U32.from_nat(c)),
          xs0, LP.clnext(b, c, cl), LP.tlnext(b, c, tl), no, k, idxs),
    rw: Exists(Array<U32>, z =>
          CMem.CM.Store(d, 0n, z,
            CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
              U32.from_nat(c)))
          & {Array.set(U32, Array.set(U32, cWrite, U32.from_nat(c), 1),
               U32.from_nat(Nat.add(256n, CR.CR.nlen(tl))), code) == z
             : Array<U32>})) ->
  Exists(Array<U32>, bOut =>
    LP.CInv(d, bOut,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)),
      xs0, LP.clnext(b, c, cl), LP.tlnext(b, c, tl), no, k, idxs, selN,
      Nat.add(1n, ni), rm, U32.add(t, U32.sub(1, v)), U32.inc(i))
    & (BD.BD.AllLt(LP.tlnext(b, c, tl), 243n)
       & {DCount.dc_go(4n+f, 0, i, 1n+rm, crem, cj, fb, o, t, 0, (a, v0))
          == DCount.dc_go(f, 0, U32.inc(i), rm, crem, cj, fb, o,
               U32.add(t, U32.sub(1, v)), 0,
               (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))))
          : Array<U32>})):
  (hs3, (hc3, (hto3, (hdis3, (ha3, hset3))))) = r3
  (b2, rw2) = rw
  (storeB2, eAset) = rw2
  +hallout : BD.BD.AllLt(LP.tlnext(b, c, tl), 243n) =
    LP.allLt_next(b, c, tl, hall, hc243)
  dpSet = LP.ddup(CR.CR.Set(no, k, 0n,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)), idxs), hset3)
  LP.cand_pack2(f, d, a, b2, Arr.Arr.dup(U32, b2), cWrite, eWr, xs, xs0, cl,
    tl, o, no, k, idxs, selN, ni, rm, t, i, v0, v, c, fb, crem, cj, b, code,
    hcsel, hb, hiC, he, he1, hd256, hlen, hd, ho, hnsel, hkC, hcl, hpass, ht,
    hv, hcode, hread, hallout, dpSet, storeB2, eAset, hc3, hto3, hdis3, ha3)

# The candidate block.  Three small layers thread the affine array copies
# (`Arr.dup` of the live copy, then `CC.dup4` of the write copy) because a match
# cannot scrutinise a computed value; the last layer holds the four writes and
# the ghost bookkeeping.
def LP.cand_final(+f: Nat, +d: Nat, -a: Array<U32>, -aL: Array<U32>,
    rL: Array<U32>, -wL: Array<U32>, cMark: Array<U32>, cReg: Array<U32>,
    cWrite: Array<U32>,
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: U32, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ks: +List<Nat>, +ni: Nat, +rm: Nat, +t: U32, +i: U32, +v0: U32,
    +c: Nat, +fb: U32, +crem: Nat, +cj: U32, +b: Bool,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hnsel: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +he: {Nat.is_lt(Nat.add(1n, ni), k) == True{} : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    +hclt: CoreDC.DC.CodeLt(idxs, ks),
    +hcsel: {c == CR.CR.nnth(selN, ni) : Nat},
    +hcselK: {c == CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)) : Nat},
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +ho: {o == U32.from_nat(no) : U32},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hi: {i == U32.from_nat(ni) : U32},
    +hall: BD.BD.AllLt(tl, 243n),
    +eRL: {rL == aL : Array<U32>}, +eWL: {wL == rL : Array<U32>},
    +eM1: {cMark == wL : Array<U32>}, +eR12: {cReg == cMark : Array<U32>},
    +eC12: {cWrite == cReg : Array<U32>}, +eaL: {aL == a : Array<U32>},
    +hs: CMem.CM.Store(d, 0n, aL, xs),
    +hcount: CR.CR.Count(0n, 256n, xs, cl),
    +htouch: CR.CR.Touch(0n, xs, tl),
    +hdist: {DD.DD.distinctB(tl) == True{} : Bool},
    +ha: CR.CR.Agree(xs, xs0),
    +hset: CR.CR.Set(no, k, 0n, xs, idxs),
    +hcl: {cl == tl : +List<Nat>},
    +hpass: {tl == DD.DD.passL(DD.DD.take(ni, selN), Nil{}) : +List<Nat>},
    +ht: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hiC: {i == U32.from_nat(ni) : U32},
    +hkC: {k == Nat.add(ni, 1n+Nat.add(1n, rm)) : Nat},
    +htbl: CoreDC.DC.TblOkU(fb, xs, idxs, ks)) ->
  Exists(Array<U32>, bOut =>
    LP.CInv(d, bOut,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)),
      xs0, LP.clnext(b, c, cl), LP.tlnext(b, c, tl), no, k, idxs, selN,
      Nat.add(1n, ni), rm, U32.add(t, U32.sub(1, CS.CS.nth(xs,
        CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))))),
      U32.inc(i))
    & (BD.BD.AllLt(LP.tlnext(b, c, tl), 243n)
       & {DCount.dc_go(4n+f, 0, i, 1n+rm, crem, cj, fb, o, t, 0, (a, v0))
          == DCount.dc_go(f, 0, U32.inc(i), rm, crem, cj, fb, o,
               U32.add(t, U32.sub(1, CS.CS.nth(xs,
                 CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))))), 0,
               (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))))
          : Array<U32>})):
  +hnk : {Nat.is_lt(ni, k) == True{} : Bool} =
    CR.CR.lt_rewrite_r(ni, Nat.add(ni, 1n+Nat.add(1n, rm)), k,
      Equal.sym(Nat, k, Nat.add(ni, 1n+Nat.add(1n, rm)), hkC),
      CR.CR.lt_add_succ(ni, 1n+rm))
  +hnidx : {Nat.is_lt(ni, CR.CR.nlen(idxs)) == True{} : Bool} =
    CR.CR.lt_rewrite_r(ni, k, CR.CR.nlen(idxs),
      Equal.sym(Nat, CR.CR.nlen(idxs), k, hidxlen), hnk)
  +hkn : {Nat.is_lt(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), 256n)
          == True{} : Bool} =
    CoreDC.DC.tbl_at_small(fb, xs, CR.CR.nnth(idxs, ni),
      CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)),
      CoreDC.DC.tbl_get(fb, xs, idxs, ks, ni, htbl, hnidx))
  +hc256 : {Nat.is_lt(c, 256n) == True{} : Bool} =
    CR.CR.is_lt_rewrite(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), c, 256n,
      Equal.sym(Nat, c, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), hcselK), hkn)
  +h243 : {Nat.is_lt(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), 243n)
           == True{} : Bool} =
    CoreDC.DC.code_lt_get(idxs, ks, ni, hclt, hnidx)
  +hc243 : {Nat.is_lt(c, 243n) == True{} : Bool} =
    CR.CR.is_lt_rewrite(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), c, 243n,
      Equal.sym(Nat, c, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), hcselK), h243)
  +hkc : {Nat.is_lt(c, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(c, 256n, FT.FT.pow2(d), hc256, hcap)
  +htle : {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), 512n) == True{} : Bool} =
    BD.BD.touch_512(tl, hall, hdist)
  +hk2 : {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), FT.FT.pow2(d))
          == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(256n, CR.CR.nlen(tl)), 512n,
      FT.FT.pow2(d), htle, h512)
  +he1 : {Nat.is_lt(Nat.add(no, Nat.add(1n, ni)), FT.FT.pow2(d))
           == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(no, Nat.add(1n, ni)),
      Nat.add(no, k), FT.FT.pow2(d),
      BD.BD.is_lt_add_l(Nat.add(1n, ni), k, no, he), hfit)
  +hi2 : {U32.inc(i) == U32.from_nat(Nat.add(1n, ni)) : U32} =
    Equal.trans(U32, U32.inc(i), U32.inc(U32.from_nat(ni)),
      U32.from_nat(Nat.add(1n, ni)),
      Equal.cong(U32, U32, z => U32.inc(z), i, U32.from_nat(ni), hi),
      CA.CA.u32_inc_from_nat(ni))
  +eRLa : {rL == a : Array<U32>} = Equal.trans(Array<U32>, rL, aL, a, eRL, eaL)
  +eWa : {wL == a : Array<U32>} =
    Equal.trans(Array<U32>, wL, aL, a, Equal.trans(Array<U32>, wL, rL, aL,
      eWL, eRL), eaL)
  +eCa : {cMark == a : Array<U32>} =
    Equal.trans(Array<U32>, cMark, wL, a, eM1, eWa)
  +eWr : {cWrite == a : Array<U32>} =
    Equal.trans(Array<U32>, cWrite, cReg, a, eC12,
      Equal.trans(Array<U32>, cReg, cMark, a, eR12, eCa))
  +hlenle : {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
             : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)),
      Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), z),
        CS.CS.len(xs), FT.FT.pow2(d), hlen),
      NatProof.Nat.is_le_refl(Nat.add(0n, FT.FT.pow2(d))))
  +hsA : CMem.CM.Store(d, 0n, a, xs) =
    CMem.CM.store_transport(d, 0n, aL, a, xs, eaL, hs)
  +hsW : CMem.CM.Store(d, 0n, wL, xs) =
    CMem.CM.store_transport(d, 0n, aL, wL, xs,
      Equal.sym(Array<U32>, wL, aL, Equal.trans(Array<U32>, wL, rL, aL,
        eWL, eRL)), hs)
  +hsMark : CMem.CM.Store(d, 0n, cMark, xs) =
    CMem.CM.store_transport(d, 0n, aL, cMark, xs,
      Equal.sym(Array<U32>, cMark, aL, Equal.trans(Array<U32>, cMark, wL, aL,
        eM1, Equal.trans(Array<U32>, wL, rL, aL, eWL, eRL))), hs)
  +hsCW : CMem.CM.Store(d, 0n, cWrite, xs) =
    CMem.CM.store_transport(d, 0n, aL, cWrite, xs,
      Equal.sym(Array<U32>, cWrite, aL,
        Equal.trans(Array<U32>, cWrite, a, aL, eWr,
          Equal.sym(Array<U32>, aL, a, eaL))), hs)
  +hsReg : CMem.CM.Store(d, 0n, cReg, xs) =
    CMem.CM.store_transport(d, 0n, aL, cReg, xs,
      Equal.sym(Array<U32>, cReg, aL, Equal.trans(Array<U32>, cReg, cMark, aL,
        eR12, Equal.trans(Array<U32>, cMark, wL, aL, eM1,
          Equal.trans(Array<U32>, wL, rL, aL, eWL, eRL)))), hs)
  hthin : CMm.CMm.InvD(d, cReg, xs, xs0, cl, tl, no, k, idxs) =
    LP.mk_invd(d, cReg, xs, xs0, cl, tl, no, k, idxs, hsReg, hcount, htouch,
      hdist, ha, hset)
  +code : U32 = Packed.byte(
    CS.CS.nth(xs, U32.to_nat(U32.shrn(
      U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))),
    U32.and(U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 3))
  +vv : U32 = CS.CS.nth(xs, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)))
  +hread : {DCount.dc_go(4n+f, 0, i, 1n+rm, crem, cj, fb, o, t, 0, (a, v0))
             == DCount.dc_go(1n+f, 3, i, 1n+rm, crem, cj, fb, o, t, code,
                  (a, vv)) : Array<U32>} =
    LP.cand_reads(1n+f, a, rL, eRLa, CC.CC.dup4(U32, rL), xs, o, no, i, ni, k,
      idxs, ks, fb, d, 1n+rm, crem, cj, t, 0, v0, cl, ho, hi, hd, hlen, hcap,
      hfit, hnk, hidxlen, hsA, hset, htbl, hcount)
  +hcode : {code == U32.from_nat(c) : U32} =
    Equal.trans(U32, code,
      U32.from_nat(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))),
      U32.from_nat(c),
      CoreDC.DC.tbl_at_byte(fb, xs, CR.CR.nnth(idxs, ni),
        CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)),
        CoreDC.DC.tbl_get(fb, xs, idxs, ks, ni, htbl, hnidx)),
      Equal.cong(Nat, U32, U32.from_nat,
        CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), c,
        Equal.sym(Nat, c, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), hcselK)))
  +eadd0 : {Nat.add(c, 0n) == c : Nat} = NatProof.NatPrf.add_zero(c)
  +hg0 : {CS.CS.nth(xs, Nat.add(c, 0n))
          == Bool.to_u32(CR.CR.mem(Nat.add(c, 0n), cl)) : U32} =
    CR.CR.count_get(256n, c, 0n, xs, cl, hcount, hc256)
  +hgL : {CS.CS.nth(xs, c) == CS.CS.nth(xs, Nat.add(c, 0n)) : U32} =
    Equal.cong(Nat, U32, z => CS.CS.nth(xs, z), c, Nat.add(c, 0n),
      Equal.sym(Nat, Nat.add(c, 0n), c, eadd0))
  +hgR : {Bool.to_u32(CR.CR.mem(Nat.add(c, 0n), cl))
          == Bool.to_u32(CR.CR.mem(c, cl)) : U32} =
    Equal.cong(Nat, U32, z => Bool.to_u32(CR.CR.mem(z, cl)),
      Nat.add(c, 0n), c, eadd0)
  +hv : {vv == Bool.to_u32(CR.CR.mem(c, cl)) : U32} =
    Equal.trans(U32, vv, CS.CS.nth(xs, c),
      Bool.to_u32(CR.CR.mem(c, cl)),
      Equal.cong(Nat, U32, z => CS.CS.nth(xs, z),
        CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), c,
        Equal.sym(Nat, c, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), hcselK)),
      Equal.trans(U32, CS.CS.nth(xs, c), CS.CS.nth(xs, Nat.add(c, 0n)),
        Bool.to_u32(CR.CR.mem(c, cl)), hgL,
        Equal.trans(U32, CS.CS.nth(xs, Nat.add(c, 0n)),
          Bool.to_u32(CR.CR.mem(Nat.add(c, 0n), cl)),
          Bool.to_u32(CR.CR.mem(c, cl)), hg0, hgR)))
  r1 : CMem.CM.Store(d, 0n, Array.set(U32, cMark, code, 1),
          CS.CS.set(xs, c, 1))
       & (CR.CR.Count(0n, 256n, CS.CS.set(xs, c, 1), c <> cl)
          & (CR.CR.Touch(0n, CS.CS.set(xs, c, 1), tl)
             & CR.CR.Agree(CS.CS.set(xs, c, 1), xs0))) =
    CMm.CMm.mark_code(d, cMark, xs, xs0, c, code, cl, tl, hcode, hd, hkc,
      hlenle, hsMark, hcount, htouch, ha, hc256, hd256)
  r1b = LP.mark_bridge(d, cMark, cReg, xs, xs0, c, code, cl, tl,
    Equal.sym(Array<U32>, cReg, cMark, eR12), r1)
  r3 = LP.phase3_any(d, cReg, xs, xs0, c, code, t, cl, tl, no, k, idxs, b, hb,
    hcl, hcode, ht, hc256, hkc, hd256, htle, hno, hd, hk2, hlenle, r1b, hthin)
  rw = LP.writes2(d, cWrite, xs, c, code, t, tl, hcode, hd, hkc, hk2, hlenle,
    hsCW)
  LP.cand_pack(f, d, a, cReg, cWrite, eWr, xs, xs0, cl, tl, o, no, k, idxs,
    selN, ni, rm, t, i, v0, vv, c, fb, crem, cj, b, code, hcsel, hb, hiC, he,
    he1, hd256, hlen, hd, ho, hnsel, hkC, hcl, hpass, ht, hv, hcode, hread,
    hall, hc243, r3, rw)

def LP.cand_d2(+f: Nat, +d: Nat, -a: Array<U32>, -aL: Array<U32>,
    rL: Array<U32>, -wL: Array<U32>,
    +eRL: {rL == aL : Array<U32>}, +eWL: {wL == rL : Array<U32>},
    +eaL: {aL == a : Array<U32>},
    dpW: &cMark: Array<U32> -> &cReg: Array<U32> -> &cWrite: Array<U32> ->
        &cSpare: Array<U32> ->
        ({cMark == wL : Array<U32>} & {cReg == cMark : Array<U32>})
        & ({cWrite == cReg : Array<U32>} & {cSpare == cWrite : Array<U32>}),
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: U32, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ks: +List<Nat>, +ni: Nat, +rm: Nat, +t: U32, +i: U32, +v0: U32,
    +c: Nat, +fb: U32, +crem: Nat, +cj: U32, +b: Bool,
    +hcsel: {c == CR.CR.nnth(selN, ni) : Nat},
    +hcselK: {c == CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)) : Nat},
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +ho: {o == U32.from_nat(no) : U32},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hi: {i == U32.from_nat(ni) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hnsel: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +he: {Nat.is_lt(Nat.add(1n, ni), k) == True{} : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    htbl: CoreDC.DC.TblOkU(fb, xs, idxs, ks),
    hclt: CoreDC.DC.CodeLt(idxs, ks),
    hall: BD.BD.AllLt(tl, 243n),
    h: LP.CInv(d, aL, xs, xs0, cl, tl, no, k, idxs, selN, ni, 1n+rm, t, i)) ->
  Exists(Array<U32>, bOut =>
    LP.CInv(d, bOut,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)),
      xs0, LP.clnext(b, c, cl), LP.tlnext(b, c, tl), no, k, idxs, selN,
      Nat.add(1n, ni), rm, U32.add(t, U32.sub(1, CS.CS.nth(xs,
        CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))))),
      U32.inc(i))
    & (BD.BD.AllLt(LP.tlnext(b, c, tl), 243n)
       & {DCount.dc_go(4n+f, 0, i, 1n+rm, crem, cj, fb, o, t, 0, (a, v0))
          == DCount.dc_go(f, 0, U32.inc(i), rm, crem, cj, fb, o,
               U32.add(t, U32.sub(1, CS.CS.nth(xs,
                 CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))))), 0,
               (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))))
          : Array<U32>})):
  (cMark, q1) = dpW
  (cReg, q2) = q1
  (cWrite, q3) = q2
  (cSpare, q4) = q3
  ((eM1, eR12), (eC12, eS12)) = q4
  ((hs, (hcount, (htouch, (hdist, (ha, hset))))),
   (hcl, (hpass, (ht, (hiC, hkC))))) = h
  LP.cand_final(f, d, a, aL, rL, wL, cMark, cReg, cWrite, xs, xs0, cl, tl, o,
    no, k, idxs, selN, ks, ni, rm, t, i, v0, c, fb, crem, cj, b, hd, hlen,
    hcap, h512, hfit, hidxlen, hnsel, he, hd256, hclt, hcsel, hcselK, hb, ho,
    hno, hi, hall, eRL, eWL, eM1, eR12, eC12, eaL, hs, hcount, htouch, hdist,
    ha, hset, hcl, hpass, ht, hiC, hkC, htbl)

def LP.cand_d1(+f: Nat, +d: Nat, -a: Array<U32>, -aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    dpA: &rL: Array<U32> -> &wL: Array<U32> ->
        ({rL == aL : Array<U32>} & {wL == rL : Array<U32>}),
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: U32, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ks: +List<Nat>, +ni: Nat, +rm: Nat, +t: U32, +i: U32, +v0: U32,
    +c: Nat, +fb: U32, +crem: Nat, +cj: U32, +b: Bool,
    +hcsel: {c == CR.CR.nnth(selN, ni) : Nat},
    +hcselK: {c == CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)) : Nat},
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +ho: {o == U32.from_nat(no) : U32},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hi: {i == U32.from_nat(ni) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hnsel: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +he: {Nat.is_lt(Nat.add(1n, ni), k) == True{} : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    htbl: CoreDC.DC.TblOkU(fb, xs, idxs, ks),
    hclt: CoreDC.DC.CodeLt(idxs, ks),
    hall: BD.BD.AllLt(tl, 243n),
    h: LP.CInv(d, aL, xs, xs0, cl, tl, no, k, idxs, selN, ni, 1n+rm, t, i)) ->
  Exists(Array<U32>, bOut =>
    LP.CInv(d, bOut,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)),
      xs0, LP.clnext(b, c, cl), LP.tlnext(b, c, tl), no, k, idxs, selN,
      Nat.add(1n, ni), rm, U32.add(t, U32.sub(1, CS.CS.nth(xs,
        CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))))),
      U32.inc(i))
    & (BD.BD.AllLt(LP.tlnext(b, c, tl), 243n)
       & {DCount.dc_go(4n+f, 0, i, 1n+rm, crem, cj, fb, o, t, 0, (a, v0))
          == DCount.dc_go(f, 0, U32.inc(i), rm, crem, cj, fb, o,
               U32.add(t, U32.sub(1, CS.CS.nth(xs,
                 CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))))), 0,
               (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))))
          : Array<U32>})):
  (rL, p1) = dpA
  (wL, p2) = p1
  (+eRL, +eWL) = p2
  LP.cand_d2(f, d, a, aL, rL, wL, eRL, eWL, eaL, CC.CC.dup4(U32, wL), xs, xs0, cl,
    tl, o, no, k, idxs, selN, ks, ni, rm, t, i, v0, c, fb, crem, cj, b, hcsel,
    hcselK, hb, ho, hno, hi, hd, hlen, hcap, h512, hfit, hidxlen, hnsel, he,
    hd256, htbl, hclt, hall, h)

def LP.cand_more(+f: Nat, +d: Nat, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: U32, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ks: +List<Nat>, +ni: Nat, +rm: Nat, +t: U32, +i: U32, +v0: U32,
    +c: Nat, +fb: U32, +crem: Nat, +cj: U32, +b: Bool,
    +hcsel: {c == CR.CR.nnth(selN, ni) : Nat},
    +hcselK: {c == CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)) : Nat},
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +ho: {o == U32.from_nat(no) : U32},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hi: {i == U32.from_nat(ni) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hnsel: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +he: {Nat.is_lt(Nat.add(1n, ni), k) == True{} : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    htbl: CoreDC.DC.TblOkU(fb, xs, idxs, ks),
    hclt: CoreDC.DC.CodeLt(idxs, ks),
    hall: BD.BD.AllLt(tl, 243n),
    h: LP.CInv(d, aL, xs, xs0, cl, tl, no, k, idxs, selN, ni, 1n+rm, t, i)) ->
  Exists(Array<U32>, bOut =>
    LP.CInv(d, bOut,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)),
      xs0, LP.clnext(b, c, cl), LP.tlnext(b, c, tl), no, k, idxs, selN,
      Nat.add(1n, ni), rm, U32.add(t, U32.sub(1, CS.CS.nth(xs,
        CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))))),
      U32.inc(i))
    & (BD.BD.AllLt(LP.tlnext(b, c, tl), 243n)
       & {DCount.dc_go(4n+f, 0, i, 1n+rm, crem, cj, fb, o, t, 0, (a, v0))
          == DCount.dc_go(f, 0, U32.inc(i), rm, crem, cj, fb, o,
               U32.add(t, U32.sub(1, CS.CS.nth(xs,
                 CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))))), 0,
               (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))))
          : Array<U32>})):
  LP.cand_d1(f, d, a, aL, eaL, Arr.Arr.dup(U32, aL), xs, xs0, cl, tl, o, no,
    k, idxs, selN, ks, ni, rm, t, i, v0, c, fb, crem, cj, b, hcsel, hcselK,
    hb, ho, hno, hi, hd, hlen, hcap, h512, hfit, hidxlen, hnsel, he, hd256,
    htbl, hclt, hall, h)
def LP.last_out(+f: Nat, +d: Nat, a: Array<U32>, +xs: +List<U32>,
    +xs0: +List<U32>, +c: Nat, +code: U32, +vv: U32, +cl: +List<Nat>,
    +tl: +List<Nat>, +o: Nat, +no: Nat, +k: Nat, +idxs: +List<Nat>,
    +selN: +List<Nat>, +t: U32, +b: Bool) -> Type:
  LP.finv_branch(b, d,
    Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
    CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
      U32.from_nat(c)),
    xs0, cl, tl, no, k, idxs, selN, c, U32.add(t, U32.sub(1, vv)))

def LP.ccode(+fb: U32, +xs: +List<U32>, +idxs: +List<Nat>, +ni: Nat) -> U32:
  Packed.byte(
    CS.CS.nth(xs, U32.to_nat(U32.shrn(
      U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))),
    U32.and(U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 3))

def LP.cvv(+xs: +List<U32>, +ks: +List<Nat>, +idxs: +List<Nat>,
    +ni: Nat) -> U32:
  CS.CS.nth(xs, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)))

def LP.cand_final_last(+f: Nat, +d: Nat, -a: Array<U32>, -aL: Array<U32>,
    rL: Array<U32>, -wL: Array<U32>, cMark: Array<U32>, cReg: Array<U32>,
    cWrite: Array<U32>,
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: U32, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ks: +List<Nat>, +ni: Nat, +rm: Nat, +t: U32, +i: U32, +v0: U32,
    +c: Nat, +fb: U32, +crem: Nat, +cj: U32, +b: Bool,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hns: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +hnsel: {CR.CR.nlen(selN) == k : Nat},
    +he: {Nat.is_lt(Nat.add(1n, ni), k) == True{} : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    +hclt: CoreDC.DC.CodeLt(idxs, ks),
    +hcsel: {c == CR.CR.nnth(selN, ni) : Nat},
    +hcselK: {c == CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)) : Nat},
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +ho: {o == U32.from_nat(no) : U32},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hi: {i == U32.from_nat(ni) : U32},
    +hall: BD.BD.AllLt(tl, 243n),
    +eRL: {rL == aL : Array<U32>}, +eWL: {wL == rL : Array<U32>},
    +eM1: {cMark == wL : Array<U32>}, +eR12: {cReg == cMark : Array<U32>},
    +eC12: {cWrite == cReg : Array<U32>}, +eaL: {aL == a : Array<U32>},
    +hs: CMem.CM.Store(d, 0n, aL, xs),
    +hcount: CR.CR.Count(0n, 256n, xs, cl),
    +htouch: CR.CR.Touch(0n, xs, tl),
    +hdist: {DD.DD.distinctB(tl) == True{} : Bool},
    +ha: CR.CR.Agree(xs, xs0),
    +hset: CR.CR.Set(no, k, 0n, xs, idxs),
    +hcl: {cl == tl : +List<Nat>},
    +hpass: {tl == DD.DD.passL(DD.DD.take(ni, selN), Nil{}) : +List<Nat>},
    +ht: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hiC: {i == U32.from_nat(ni) : U32},
    +hkC: {k == Nat.add(ni, 1n) : Nat},
    +htbl: CoreDC.DC.TblOkU(fb, xs, idxs, ks)) ->
  LP.finv_branch(b, d,
    Array.set(U32, Array.set(U32, a, LP.ccode(fb, xs, idxs, ni), 1),
      U32.add(256, t), LP.ccode(fb, xs, idxs, ni)),
    CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
      U32.from_nat(c)),
    xs0, cl, tl, no, k, idxs, selN, c,
    U32.add(t, U32.sub(1, LP.cvv(xs, ks, idxs, ni))))
  & {DCount.dc_go(4n+f, 0, i, 0n, crem, cj, fb, o, t, 0, (a, v0))
     == DCount.dc_go(f, 4, i, 0n,
          U32.to_nat(U32.add(t, U32.sub(1, LP.cvv(xs, ks, idxs, ni)))), 0,
          fb, o, U32.add(t, U32.sub(1, LP.cvv(xs, ks, idxs, ni))), 0,
          (Array.set(U32, Array.set(U32, a, LP.ccode(fb, xs, idxs, ni), 1),
             U32.add(256, t), LP.ccode(fb, xs, idxs, ni)), 0))
        : Array<U32>}:
  +hnk : {Nat.is_lt(ni, k) == True{} : Bool} =
    CR.CR.lt_rewrite_r(ni, Nat.add(ni, 1n), k,
      Equal.sym(Nat, k, Nat.add(ni, 1n), hkC),
      CR.CR.lt_add_succ(ni, 0n))
  +hnidx : {Nat.is_lt(ni, CR.CR.nlen(idxs)) == True{} : Bool} =
    CR.CR.lt_rewrite_r(ni, k, CR.CR.nlen(idxs),
      Equal.sym(Nat, CR.CR.nlen(idxs), k, hidxlen), hnk)
  +hkn : {Nat.is_lt(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), 256n)
          == True{} : Bool} =
    CoreDC.DC.tbl_at_small(fb, xs, CR.CR.nnth(idxs, ni),
      CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)),
      CoreDC.DC.tbl_get(fb, xs, idxs, ks, ni, htbl, hnidx))
  +hc256 : {Nat.is_lt(c, 256n) == True{} : Bool} =
    CR.CR.is_lt_rewrite(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), c, 256n,
      Equal.sym(Nat, c, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), hcselK), hkn)
  +h243 : {Nat.is_lt(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), 243n)
           == True{} : Bool} =
    CoreDC.DC.code_lt_get(idxs, ks, ni, hclt, hnidx)
  +hc243 : {Nat.is_lt(c, 243n) == True{} : Bool} =
    CR.CR.is_lt_rewrite(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), c, 243n,
      Equal.sym(Nat, c, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), hcselK), h243)
  +hkc : {Nat.is_lt(c, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(c, 256n, FT.FT.pow2(d), hc256, hcap)
  +htle : {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), 512n) == True{} : Bool} =
    BD.BD.touch_512(tl, hall, hdist)
  +hk2 : {Nat.is_lt(Nat.add(256n, CR.CR.nlen(tl)), FT.FT.pow2(d))
          == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(256n, CR.CR.nlen(tl)), 512n,
      FT.FT.pow2(d), htle, h512)
  +he1 : {Nat.is_lt(Nat.add(no, Nat.add(1n, ni)), FT.FT.pow2(d))
           == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(no, Nat.add(1n, ni)),
      Nat.add(no, k), FT.FT.pow2(d),
      BD.BD.is_lt_add_l(Nat.add(1n, ni), k, no, he), hfit)
  +hi2 : {U32.inc(i) == U32.from_nat(Nat.add(1n, ni)) : U32} =
    Equal.trans(U32, U32.inc(i), U32.inc(U32.from_nat(ni)),
      U32.from_nat(Nat.add(1n, ni)),
      Equal.cong(U32, U32, z => U32.inc(z), i, U32.from_nat(ni), hi),
      CA.CA.u32_inc_from_nat(ni))
  +eRLa : {rL == a : Array<U32>} = Equal.trans(Array<U32>, rL, aL, a, eRL, eaL)
  +eWa : {wL == a : Array<U32>} =
    Equal.trans(Array<U32>, wL, aL, a, Equal.trans(Array<U32>, wL, rL, aL,
      eWL, eRL), eaL)
  +eCa : {cMark == a : Array<U32>} =
    Equal.trans(Array<U32>, cMark, wL, a, eM1, eWa)
  +eWr : {cWrite == a : Array<U32>} =
    Equal.trans(Array<U32>, cWrite, cReg, a, eC12,
      Equal.trans(Array<U32>, cReg, cMark, a, eR12, eCa))
  +hlenle : {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
             : Bool} =
    Equal.trans(Bool,
      Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)),
      Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), FT.FT.pow2(d)), True{},
      Equal.cong(Nat, Bool,
        z => Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), z),
        CS.CS.len(xs), FT.FT.pow2(d), hlen),
      NatProof.Nat.is_le_refl(Nat.add(0n, FT.FT.pow2(d))))
  +hsA : CMem.CM.Store(d, 0n, a, xs) =
    CMem.CM.store_transport(d, 0n, aL, a, xs, eaL, hs)
  +hsW : CMem.CM.Store(d, 0n, wL, xs) =
    CMem.CM.store_transport(d, 0n, aL, wL, xs,
      Equal.sym(Array<U32>, wL, aL, Equal.trans(Array<U32>, wL, rL, aL,
        eWL, eRL)), hs)
  +hsMark : CMem.CM.Store(d, 0n, cMark, xs) =
    CMem.CM.store_transport(d, 0n, aL, cMark, xs,
      Equal.sym(Array<U32>, cMark, aL, Equal.trans(Array<U32>, cMark, wL, aL,
        eM1, Equal.trans(Array<U32>, wL, rL, aL, eWL, eRL))), hs)
  +hsCW : CMem.CM.Store(d, 0n, cWrite, xs) =
    CMem.CM.store_transport(d, 0n, aL, cWrite, xs,
      Equal.sym(Array<U32>, cWrite, aL,
        Equal.trans(Array<U32>, cWrite, a, aL, eWr,
          Equal.sym(Array<U32>, aL, a, eaL))), hs)
  +hsReg : CMem.CM.Store(d, 0n, cReg, xs) =
    CMem.CM.store_transport(d, 0n, aL, cReg, xs,
      Equal.sym(Array<U32>, cReg, aL, Equal.trans(Array<U32>, cReg, cMark, aL,
        eR12, Equal.trans(Array<U32>, cMark, wL, aL, eM1,
          Equal.trans(Array<U32>, wL, rL, aL, eWL, eRL)))), hs)
  hthin : CMm.CMm.InvD(d, cReg, xs, xs0, cl, tl, no, k, idxs) =
    LP.mk_invd(d, cReg, xs, xs0, cl, tl, no, k, idxs, hsReg, hcount, htouch,
      hdist, ha, hset)
  +code : U32 = Packed.byte(
    CS.CS.nth(xs, U32.to_nat(U32.shrn(
      U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 2n))),
    U32.and(U32.add(fb, U32.from_nat(CR.CR.nnth(idxs, ni))), 3))
  +vv : U32 = CS.CS.nth(xs, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)))
  +hread : {DCount.dc_go(4n+f, 0, i, 0n, crem, cj, fb, o, t, 0, (a, v0))
             == DCount.dc_go(1n+f, 3, i, 0n, crem, cj, fb, o, t, code,
                  (a, vv)) : Array<U32>} =
    LP.cand_reads(1n+f, a, rL, eRLa, CC.CC.dup4(U32, rL), xs, o, no, i, ni, k,
      idxs, ks, fb, d, 0n, crem, cj, t, 0, v0, cl, ho, hi, hd, hlen, hcap,
      hfit, hnk, hidxlen, hsA, hset, htbl, hcount)
  +hcode : {code == U32.from_nat(c) : U32} =
    Equal.trans(U32, code,
      U32.from_nat(CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))),
      U32.from_nat(c),
      CoreDC.DC.tbl_at_byte(fb, xs, CR.CR.nnth(idxs, ni),
        CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)),
        CoreDC.DC.tbl_get(fb, xs, idxs, ks, ni, htbl, hnidx)),
      Equal.cong(Nat, U32, U32.from_nat,
        CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), c,
        Equal.sym(Nat, c, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), hcselK)))
  +eadd0 : {Nat.add(c, 0n) == c : Nat} = NatProof.NatPrf.add_zero(c)
  +hg0 : {CS.CS.nth(xs, Nat.add(c, 0n))
          == Bool.to_u32(CR.CR.mem(Nat.add(c, 0n), cl)) : U32} =
    CR.CR.count_get(256n, c, 0n, xs, cl, hcount, hc256)
  +hgL : {CS.CS.nth(xs, c) == CS.CS.nth(xs, Nat.add(c, 0n)) : U32} =
    Equal.cong(Nat, U32, z => CS.CS.nth(xs, z), c, Nat.add(c, 0n),
      Equal.sym(Nat, Nat.add(c, 0n), c, eadd0))
  +hgR : {Bool.to_u32(CR.CR.mem(Nat.add(c, 0n), cl))
          == Bool.to_u32(CR.CR.mem(c, cl)) : U32} =
    Equal.cong(Nat, U32, z => Bool.to_u32(CR.CR.mem(z, cl)),
      Nat.add(c, 0n), c, eadd0)
  +hv : {vv == Bool.to_u32(CR.CR.mem(c, cl)) : U32} =
    Equal.trans(U32, vv, CS.CS.nth(xs, c),
      Bool.to_u32(CR.CR.mem(c, cl)),
      Equal.cong(Nat, U32, z => CS.CS.nth(xs, z),
        CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), c,
        Equal.sym(Nat, c, CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)), hcselK)),
      Equal.trans(U32, CS.CS.nth(xs, c), CS.CS.nth(xs, Nat.add(c, 0n)),
        Bool.to_u32(CR.CR.mem(c, cl)), hgL,
        Equal.trans(U32, CS.CS.nth(xs, Nat.add(c, 0n)),
          Bool.to_u32(CR.CR.mem(Nat.add(c, 0n), cl)),
          Bool.to_u32(CR.CR.mem(c, cl)), hg0, hgR)))
  r1 : CMem.CM.Store(d, 0n, Array.set(U32, cMark, code, 1),
          CS.CS.set(xs, c, 1))
       & (CR.CR.Count(0n, 256n, CS.CS.set(xs, c, 1), c <> cl)
          & (CR.CR.Touch(0n, CS.CS.set(xs, c, 1), tl)
             & CR.CR.Agree(CS.CS.set(xs, c, 1), xs0))) =
    CMm.CMm.mark_code(d, cMark, xs, xs0, c, code, cl, tl, hcode, hd, hkc,
      hlenle, hsMark, hcount, htouch, ha, hc256, hd256)
  r1b = LP.mark_bridge(d, cMark, cReg, xs, xs0, c, code, cl, tl,
    Equal.sym(Array<U32>, cReg, cMark, eR12), r1)
  +eRegA : {cReg == a : Array<U32>} =
    Equal.trans(Array<U32>, cReg, cMark, a, eR12, eCa)
  hfin = LP.last_any(d, cReg, a, eRegA, xs, xs0, c, code, cl, tl, no, k,
    idxs, selN, ni, t, i, vv, b, hb, hcsel, hns, hcl, hpass, ht, hiC, hkC,
    hnsel, hv, hall, hdist, hc243, hcode, hc256, hkc, hd256, htle, hno, hd,
    hk2, hlenle, hcap, r1b, hthin)
  (hfin,
   Equal.trans(Array<U32>,
     DCount.dc_go(4n+f, 0, i, 0n, crem, cj, fb, o, t, 0, (a, v0)),
     DCount.dc_go(1n+f, 3, i, 0n, crem, cj, fb, o, t, code, (a, vv)),
     DCount.dc_go(f, 4, i, 0n, U32.to_nat(U32.add(t, U32.sub(1, vv))), 0,
       fb, o, U32.add(t, U32.sub(1, vv)), 0,
       (Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code),
        0)),
     hread,
     CRun.CMm.phase3_last(f, i, crem, cj, fb, o, t, code, a, vv)))


def LP.cand_last_d2(+f: Nat, +d: Nat, -a: Array<U32>, -aL: Array<U32>,
    rL: Array<U32>, -wL: Array<U32>,
    +eRL: {rL == aL : Array<U32>}, +eWL: {wL == rL : Array<U32>},
    +eaL: {aL == a : Array<U32>},
    dpW: &cMark: Array<U32> -> &cReg: Array<U32> -> &cWrite: Array<U32> ->
        &cSpare: Array<U32> ->
        ({cMark == wL : Array<U32>} & {cReg == cMark : Array<U32>})
        & ({cWrite == cReg : Array<U32>} & {cSpare == cWrite : Array<U32>}),
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: U32, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ks: +List<Nat>, +ni: Nat, +rm: Nat, +t: U32, +i: U32, +v0: U32,
    +c: Nat, +fb: U32, +crem: Nat, +cj: U32, +b: Bool,
    +hcsel: {c == CR.CR.nnth(selN, ni) : Nat},
    +hcselK: {c == CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)) : Nat},
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +ho: {o == U32.from_nat(no) : U32},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hi: {i == U32.from_nat(ni) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hns: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +hnlk: {CR.CR.nlen(selN) == k : Nat},
    +he: {Nat.is_lt(Nat.add(1n, ni), k) == True{} : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    htbl: CoreDC.DC.TblOkU(fb, xs, idxs, ks),
    hclt: CoreDC.DC.CodeLt(idxs, ks),
    hall: BD.BD.AllLt(tl, 243n),
    h: LP.CInv(d, aL, xs, xs0, cl, tl, no, k, idxs, selN, ni, 0n, t, i)) ->
  LP.last_out(f, d, a, xs, xs0, c, LP.ccode(fb, xs, idxs, ni),
    LP.cvv(xs, ks, idxs, ni), cl, tl, no, no, k, idxs, selN, t, b)
  & {DCount.dc_go(4n+f, 0, i, 0n, crem, cj, fb, o, t, 0, (a, v0))
     == DCount.dc_go(f, 4, i, 0n,
          U32.to_nat(U32.add(t, U32.sub(1, LP.cvv(xs, ks, idxs, ni)))), 0,
          fb, o, U32.add(t, U32.sub(1, LP.cvv(xs, ks, idxs, ni))), 0,
          (Array.set(U32, Array.set(U32, a, LP.ccode(fb, xs, idxs, ni), 1),
             U32.add(256, t), LP.ccode(fb, xs, idxs, ni)), 0))
        : Array<U32>}:
  (cMark, q1) = dpW
  (cReg, q2) = q1
  (cWrite, q3) = q2
  (cSpare, q4) = q3
  ((eM1, eR12), (eC12, eS12)) = q4
  ((hs, (hcount, (htouch, (hdist, (ha, hset))))),
   (hcl, (hpass, (ht, (hiC, hkC))))) = h
  LP.cand_final_last(f, d, a, aL, rL, wL, cMark, cReg, cWrite, xs, xs0, cl, tl, o,
    no, k, idxs, selN, ks, ni, rm, t, i, v0, c, fb, crem, cj, b, hd, hlen,
    hcap, h512, hfit, hidxlen, hns, hnlk, he, hd256, hclt, hcsel, hcselK, hb, ho,
    hno, hi, hall, eRL, eWL, eM1, eR12, eC12, eaL, hs, hcount, htouch, hdist,
    ha, hset, hcl, hpass, ht, hiC, hkC, htbl)


def LP.cand_last_d1(+f: Nat, +d: Nat, -a: Array<U32>, -aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    dpA: &rL: Array<U32> -> &wL: Array<U32> ->
        ({rL == aL : Array<U32>} & {wL == rL : Array<U32>}),
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: U32, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ks: +List<Nat>, +ni: Nat, +rm: Nat, +t: U32, +i: U32, +v0: U32,
    +c: Nat, +fb: U32, +crem: Nat, +cj: U32, +b: Bool,
    +hcsel: {c == CR.CR.nnth(selN, ni) : Nat},
    +hcselK: {c == CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)) : Nat},
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +ho: {o == U32.from_nat(no) : U32},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hi: {i == U32.from_nat(ni) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hns: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +hnlk: {CR.CR.nlen(selN) == k : Nat},
    +he: {Nat.is_lt(Nat.add(1n, ni), k) == True{} : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    htbl: CoreDC.DC.TblOkU(fb, xs, idxs, ks),
    hclt: CoreDC.DC.CodeLt(idxs, ks),
    hall: BD.BD.AllLt(tl, 243n),
    h: LP.CInv(d, aL, xs, xs0, cl, tl, no, k, idxs, selN, ni, 0n, t, i)) ->
  LP.last_out(f, d, a, xs, xs0, c, LP.ccode(fb, xs, idxs, ni),
    LP.cvv(xs, ks, idxs, ni), cl, tl, no, no, k, idxs, selN, t, b)
  & {DCount.dc_go(4n+f, 0, i, 0n, crem, cj, fb, o, t, 0, (a, v0))
     == DCount.dc_go(f, 4, i, 0n,
          U32.to_nat(U32.add(t, U32.sub(1, LP.cvv(xs, ks, idxs, ni)))), 0,
          fb, o, U32.add(t, U32.sub(1, LP.cvv(xs, ks, idxs, ni))), 0,
          (Array.set(U32, Array.set(U32, a, LP.ccode(fb, xs, idxs, ni), 1),
             U32.add(256, t), LP.ccode(fb, xs, idxs, ni)), 0))
        : Array<U32>}:
  (rL, p1) = dpA
  (wL, p2) = p1
  (+eRL, +eWL) = p2
  LP.cand_last_d2(f, d, a, aL, rL, wL, eRL, eWL, eaL, CC.CC.dup4(U32, wL), xs, xs0, cl,
    tl, o, no, k, idxs, selN, ks, ni, rm, t, i, v0, c, fb, crem, cj, b, hcsel,
    hcselK, hb, ho, hno, hi, hd, hlen, hcap, h512, hfit, hidxlen, hns, hnlk, he,
    hd256, htbl, hclt, hall, h)


def LP.cand_last(+f: Nat, +d: Nat, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: U32, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ks: +List<Nat>, +ni: Nat, +rm: Nat, +t: U32, +i: U32, +v0: U32,
    +c: Nat, +fb: U32, +crem: Nat, +cj: U32, +b: Bool,
    +hcsel: {c == CR.CR.nnth(selN, ni) : Nat},
    +hcselK: {c == CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)) : Nat},
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +ho: {o == U32.from_nat(no) : U32},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hi: {i == U32.from_nat(ni) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hns: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +hnlk: {CR.CR.nlen(selN) == k : Nat},
    +he: {Nat.is_lt(Nat.add(1n, ni), k) == True{} : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    htbl: CoreDC.DC.TblOkU(fb, xs, idxs, ks),
    hclt: CoreDC.DC.CodeLt(idxs, ks),
    hall: BD.BD.AllLt(tl, 243n),
    h: LP.CInv(d, aL, xs, xs0, cl, tl, no, k, idxs, selN, ni, 0n, t, i)) ->
  LP.last_out(f, d, a, xs, xs0, c, LP.ccode(fb, xs, idxs, ni),
    LP.cvv(xs, ks, idxs, ni), cl, tl, no, no, k, idxs, selN, t, b)
  & {DCount.dc_go(4n+f, 0, i, 0n, crem, cj, fb, o, t, 0, (a, v0))
     == DCount.dc_go(f, 4, i, 0n,
          U32.to_nat(U32.add(t, U32.sub(1, LP.cvv(xs, ks, idxs, ni)))), 0,
          fb, o, U32.add(t, U32.sub(1, LP.cvv(xs, ks, idxs, ni))), 0,
          (Array.set(U32, Array.set(U32, a, LP.ccode(fb, xs, idxs, ni), 1),
             U32.add(256, t), LP.ccode(fb, xs, idxs, ni)), 0))
        : Array<U32>}:
  LP.cand_last_d1(f, d, a, aL, eaL, Arr.Arr.dup(U32, aL), xs, xs0, cl, tl, o, no,
    k, idxs, selN, ks, ni, rm, t, i, v0, c, fb, crem, cj, b, hcsel, hcselK,
    hb, ho, hno, hi, hd, hlen, hcap, h512, hfit, hidxlen, hns, hnlk, he, hd256,
    htbl, hclt, hall, h)
