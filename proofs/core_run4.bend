# The clear-pass run of the count machine (`FN.run4`).
#
# `proofs/core_finish.bend` states the fuel measure, the final predicate and the
# phase-6 leaf.  This file threads the clear pass (phases 4-5) through the fuel
# induction: each clear step reads the touched cell, writes the count cell to 0,
# advances the cursor, and keeps the invariant over a live array copy.  The
# candidate pass (`FN.run0`) and the final assembly follow in the same file.
import Base
import ../src/core/dcount.bend as DCount
import ./array.bend as Arr
import ./core_list.bend as CS
import ./core_cells.bend as CC
import ./core_region.bend as CR
import ./core_distinct.bend as DD
import ./core_machine.bend as CMm
import ./core_run.bend as CRun
import ./core_loop.bend as LP
import ./core_pass.bend as CP
import ./core_store.bend as CM
import ./core_bound.bend as BD
import ./core_arith.bend as CA
import ./core_dcount.bend as DC
import ./core_finish.bend as FIN
import ./fast_tbl.bend as FT
import ./nat.bend as NatProof
import ./logic.bend as Logic

# The last clear step: `crem = 0`.  One machine step goes to phase 6, and the
# phase-6 leaf closes.  The live array is `aL`; the machine term names the
# erased `a`, and the two are related by `eaL`.
def R4.run4_last(+q: Nat, +d: Nat, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ni: Nat, +rem: Nat, +cj: Nat, +cjU: U32, +t: U32, +i: U32,
    +fb: U32, +ou: U32, +code: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hk512: {Nat.is_lt(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hlen: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
            : Bool},
    +hi512: {Nat.is_lt(512n, CS.CS.len(xs)) == True{} : Bool},
    +hall: BD.BD.AllLt(tl, 243n),
    h: FIN.FN.SInv(4, d, a, xs, xs0, cl, tl, o, k, idxs, selN, ni, rem, 0n,
      cj, cjU, t, i)) ->
  FIN.FN.POut(d,
    DCount.dc_go(1n+(1n+q), 4, i, rem, 0n, cjU, fb, ou, t, code, (a, 0)),
    xs0, selN):
  (((hs, (hcount, (htouch, (hdist, (ha, hset))))),
    (hq, (hpass, (ht, hlenF)))), hcjU) = h
  +hsL : CM.CM.Store(d, 0n, aL, xs) =
    CM.CM.store_transport(d, 0n, a, aL, xs,
      Equal.sym(Array<U32>, aL, a, eaL), hs)
  invL : CMm.CMm.InvD(d, aL, xs, xs0, cl, tl, o, k, idxs) =
    LP.LP.mk_invd(d, aL, xs, xs0, cl, tl, o, k, idxs, hsL, hcount, htouch,
      hdist, ha, hset)
  h6 : FIN.FN.SInv(6, d, aL, xs, xs0, cl, tl, o, k, idxs, selN, ni, rem, 0n,
        cj, cjU, t, i) =
    ((invL, (hq, (hpass, (ht, hlenF)))), hcjU)
  hfin = FIN.FN.finish(q, d, aL, xs, xs0, cl, tl, o, k, idxs, selN, ni, rem,
    cj, cjU, t, i, 0n, fb, ou, code, 0, hd, hk512, hlen, hi512, hall, h6)
  +ep : {(aL, 0) == (a, 0) : Array<U32> & U32} =
    Equal.cong(Array<U32>, Array<U32> & U32, z => (z, 0), aL, a, eaL)
  +e6L : {DCount.dc_go(1n+q, 6, i, rem, 0n, cjU, fb, ou, t, code, (aL, 0))
          == DCount.dc_go(1n+q, 6, i, rem, 0n, cjU, fb, ou, t, code, (a, 0))
          : Array<U32>} =
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => DCount.dc_go(1n+q, 6, i, rem, 0n, cjU, fb, ou, t, code, p),
      (aL, 0), (a, 0), ep)
  +edone : {DCount.dc_go(1n+(1n+q), 4, i, rem, 0n, cjU, fb, ou, t, code,
             (a, 0))
            == DCount.dc_go(1n+q, 6, i, rem, 0n, cjU, fb, ou, t, code, (a, 0))
            : Array<U32>} =
    CRun.CMm.phase4_done(1n+q, i, rem, cjU, fb, ou, t, code, a, 0)
  +e : {DCount.dc_go(1n+q, 6, i, rem, 0n, cjU, fb, ou, t, code, (aL, 0))
        == DCount.dc_go(1n+(1n+q), 4, i, rem, 0n, cjU, fb, ou, t, code,
             (a, 0)) : Array<U32>} =
    Equal.trans(Array<U32>,
      DCount.dc_go(1n+q, 6, i, rem, 0n, cjU, fb, ou, t, code, (aL, 0)),
      DCount.dc_go(1n+q, 6, i, rem, 0n, cjU, fb, ou, t, code, (a, 0)),
      DCount.dc_go(1n+(1n+q), 4, i, rem, 0n, cjU, fb, ou, t, code, (a, 0)),
      e6L,
      Equal.sym(Array<U32>,
        DCount.dc_go(1n+(1n+q), 4, i, rem, 0n, cjU, fb, ou, t, code, (a, 0)),
        DCount.dc_go(1n+q, 6, i, rem, 0n, cjU, fb, ou, t, code, (a, 0)),
        edone))
  FIN.FN.pout_transport(d,
    DCount.dc_go(1n+q, 6, i, rem, 0n, cjU, fb, ou, t, code, (aL, 0)),
    DCount.dc_go(1n+(1n+q), 4, i, rem, 0n, cjU, fb, ou, t, code, (a, 0)),
    e, xs0, selN, hfin)

# ------------------------------------------------------- one clear step ---
#
# One clear step consumes two machine steps (the cursor read and the clear
# write) and returns the next live array, the next phase-4 invariant and the
# composed machine equality.  The array copies come from `CC.dup4`; the model
# update is `LP.invd_clear` at the machine's own indices.
def R4.clear_pack(+q: Nat, +cr: Nat, +d: Nat, -a: Array<U32>, b: Array<U32>,
    +c: Nat, +tc: U32,
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ni: Nat, +rem: Nat, +cj: Nat, +cjU: U32, +t: U32, +i: U32,
    +fb: U32, +ou: U32, +code: U32,
    +eall: {DCount.dc_go(1n+(1n+q), 4, i, rem, 1n+cr, cjU, fb, ou, t, code,
              (a, 0))
            == DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
              (b, 0)) : Array<U32>},
    +hpass: {tl == DD.DD.passL(selN, Nil{}) : +List<Nat>},
    +ht: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hlenF: {CR.CR.nlen(tl) == Nat.add(cj, 1n+cr) : Nat},
    +hcjU: {cjU == U32.from_nat(cj) : U32},
    rclear: CMm.CMm.InvD(d, b, CS.CS.set(xs, c, 0), xs0,
        CR.CR.rem_all(c, cl), tl, o, k, idxs)
      & {CR.CR.rem_all(c, cl) == CR.CR.ndrop(Nat.add(1n, cj), tl)
         : +List<Nat>}) ->
  Exists(Array<U32>, b2 =>
    FIN.FN.SInv(4, d, b2, CS.CS.set(xs, c, 0), xs0, CR.CR.rem_all(c, cl),
      tl, o, k, idxs, selN, ni, rem, cr, Nat.add(1n, cj), U32.inc(cjU), t, i)
    & {DCount.dc_go(1n+(1n+q), 4, i, rem, 1n+cr, cjU, fb, ou, t, code,
        (a, 0))
       == DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
         (b2, 0)) : Array<U32>}):
  (hinv, hq2) = rclear
  +eqn : {CR.CR.nlen(tl) == Nat.add(1n+cj, cr) : Nat} =
    Equal.trans(Nat, CR.CR.nlen(tl), Nat.add(cj, 1n+cr),
      Nat.add(1n+cj, cr), hlenF, FIN.FN.add_shift(cj, cr))
  +ecj : {U32.inc(cjU) == U32.from_nat(1n+cj) : U32} =
    Equal.trans(U32, U32.inc(cjU), U32.inc(U32.from_nat(cj)),
      U32.from_nat(1n+cj),
      Equal.cong(U32, U32, z => U32.inc(z), cjU, U32.from_nat(cj), hcjU),
      CA.CA.u32_inc_from_nat(cj))
  hnext : FIN.FN.SInv(4, d, b, CS.CS.set(xs, c, 0), xs0,
      CR.CR.rem_all(c, cl), tl, o, k, idxs, selN, ni, rem, cr,
      Nat.add(1n, cj), U32.inc(cjU), t, i) =
    ((hinv, (hq2, (hpass, (ht, eqn)))), ecj)
  Tuple{b, Tuple{hnext, eall}}

def R4.clear_more(+q: Nat, +cr: Nat, +d: Nat, -a: Array<U32>, -aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    dp: &c1: Array<U32> -> &c2: Array<U32> -> &c3: Array<U32> ->
        &c4: Array<U32> ->
        ({c1 == aL : Array<U32>} & {c2 == c1 : Array<U32>})
        & ({c3 == c2 : Array<U32>} & {c4 == c3 : Array<U32>}),
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: Nat, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ni: Nat, +rem: Nat, +cj: Nat, +cjU: U32, +t: U32, +i: U32,
    +fb: U32, +ou: U32, +code: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlenEq: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hke: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
           : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    +hno: {Nat.is_le(768n, o) == True{} : Bool},
    +hall: BD.BD.AllLt(tl, 243n),
    +hs: CM.CM.Store(d, 0n, a, xs),
    hcount: CR.CR.Count(0n, 256n, xs, cl),
    +htouch: CR.CR.Touch(0n, xs, tl),
    +hdist: {DD.DD.distinctB(tl) == True{} : Bool},
    ha: CR.CR.Agree(xs, xs0),
    hset: CR.CR.Set(o, k, 0n, xs, idxs),
    +hq: {cl == CR.CR.ndrop(cj, tl) : +List<Nat>},
    +hpass: {tl == DD.DD.passL(selN, Nil{}) : +List<Nat>},
    +ht: {t == U32.from_nat(CR.CR.nlen(tl)) : U32},
    +hlenF: {CR.CR.nlen(tl) == Nat.add(cj, 1n+cr) : Nat},
    +hcjU: {cjU == U32.from_nat(cj) : U32}) ->
  Exists(Array<U32>, b =>
    FIN.FN.SInv(4, d, b, CS.CS.set(xs, CR.CR.nnth(tl, cj), 0), xs0,
      CR.CR.rem_all(CR.CR.nnth(tl, cj), cl), tl, o, k, idxs, selN, ni, rem,
      cr, Nat.add(1n, cj), U32.inc(cjU), t, i)
    & {DCount.dc_go(1n+(1n+q), 4, i, rem, 1n+cr, cjU, fb, ou, t, code,
        (a, 0))
       == DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
         (b, 0)) : Array<U32>}):
  (c1, p1) = dp
  (c2, p2) = p1
  (c3, p3) = p2
  (c4, pe) = p3
  ((e1, e2), (e3, e4)) = pe
  +e1a : {c1 == a : Array<U32>} =
    Equal.trans(Array<U32>, c1, aL, a, e1, eaL)
  +e2a : {c2 == a : Array<U32>} =
    Equal.trans(Array<U32>, c2, c1, a, e2, e1a)
  +e3a : {c3 == a : Array<U32>} =
    Equal.trans(Array<U32>, c3, c2, a, e3, e2a)
  +c : Nat = CR.CR.nnth(tl, cj)
  +tc : U32 = U32.from_nat(c)
  +hlt : {Nat.is_lt(cj, CR.CR.nlen(tl)) == True{} : Bool} =
    CR.CR.is_lt_rewrite_r(cj, Nat.add(cj, 1n+cr), CR.CR.nlen(tl),
      Equal.sym(Nat, CR.CR.nlen(tl), Nat.add(cj, 1n+cr), hlenF),
      CR.CR.lt_add_succ(cj, cr))
  +hc243 : {Nat.is_lt(c, 243n) == True{} : Bool} =
    BD.BD.allLt_nnth(tl, 243n, cj, hall, hlt)
  +hc256 : {Nat.is_lt(c, 256n) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(c, 243n, 256n, hc243, {==})
  +hkc : {Nat.is_lt(c, FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(c, 256n, FT.FT.pow2(d), hc256, hcap)
  +hle : {Nat.is_le(cj, CR.CR.nlen(tl)) == True{} : Bool} =
    NatProof.Nat.is_le_of_lt(cj, CR.CR.nlen(tl), hlt)
  +hadd : {Nat.is_le(Nat.add(256n, cj), Nat.add(256n, CR.CR.nlen(tl)))
           == True{} : Bool} =
    NatProof.Nat.is_le_add_l(cj, CR.CR.nlen(tl), 256n, hle)
  +h512c : {Nat.is_lt(Nat.add(256n, cj), 512n) == True{} : Bool} =
    NatProof.Nat.is_le_lt_trans(Nat.add(256n, cj),
      Nat.add(256n, CR.CR.nlen(tl)), 512n, hadd,
      BD.BD.touch_512(tl, hall, hdist))
  +hdp : {Nat.is_lt(Nat.add(256n, cj), FT.FT.pow2(d)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(Nat.add(256n, cj), 512n, FT.FT.pow2(d),
      h512c, h512)
  +hs2 : CM.CM.Store(d, 0n, c2, xs) =
    CM.CM.store_transport(d, 0n, a, c2, xs,
      Equal.sym(Array<U32>, c2, a, e2a), hs)
  invC2 : CMm.CMm.InvD(d, c2, xs, xs0, cl, tl, o, k, idxs) =
    LP.LP.mk_invd(d, c2, xs, xs0, cl, tl, o, k, idxs, hs2, hcount, htouch,
      hdist, ha, hset)
  +er : {DCount.dc_go(1n+(1n+q), 4, i, rem, 1n+cr, cjU, fb, ou, t, code,
          (a, 0))
         == DCount.dc_go(1n+q, 5, i, rem, cr, cjU, fb, ou, t, code,
           (a, tc)) : Array<U32>} =
    CRun.CMm.phase4_read(1n+q, i, rem, cr, cjU, fb, ou, t, code, a, c1,
      e1a, xs, tl, cj, d, hcjU, hd, hlenEq, hs, htouch, hlt, hdp)
  +es : {DCount.dc_go(1n+q, 5, i, rem, cr, cjU, fb, ou, t, code,
          (a, tc))
         == DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
           (Array.set(U32, a, tc, 0), 0)) : Array<U32>} =
    CRun.CMm.phase5_step(q, i, rem, cr, cjU, fb, ou, t, code, a, tc)
  b = Array.set(U32, c3, tc, 0)
  +eb : {b == Array.set(U32, a, tc, 0) : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>, z => Array.set(U32, z, tc, 0),
      c3, a, e3a)
  +e32 : {c3 == c2 : Array<U32>} =
    Equal.trans(Array<U32>, c3, a, c2, e3a,
      Equal.sym(Array<U32>, c2, a, e2a))
  +eb2 : {b == Array.set(U32, c2, tc, 0) : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>, z => Array.set(U32, z, tc, 0),
      c3, c2, e32)
  +econg : {DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
              (b, 0))
            == DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
              (Array.set(U32, a, tc, 0), 0)) : Array<U32>} =
    Equal.cong(Array<U32> & U32, Array<U32>,
      p => DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code, p),
      (b, 0), (Array.set(U32, a, tc, 0), 0),
      Equal.cong(Array<U32>, Array<U32> & U32, z => (z, 0),
        b, Array.set(U32, a, tc, 0), eb))
  +e2m : {DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
            (Array.set(U32, a, tc, 0), 0))
          == DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
            (b, 0)) : Array<U32>} =
    Equal.sym(Array<U32>,
      DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code, (b, 0)),
      DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
        (Array.set(U32, a, tc, 0), 0)), econg)
  +eall : {DCount.dc_go(1n+(1n+q), 4, i, rem, 1n+cr, cjU, fb, ou, t, code,
             (a, 0))
           == DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
             (b, 0)) : Array<U32>} =
    Equal.trans(Array<U32>, DCount.dc_go(1n+(1n+q), 4, i, rem, 1n+cr, cjU,
        fb, ou, t, code, (a, 0)),
      DCount.dc_go(1n+q, 5, i, rem, cr, cjU, fb, ou, t, code, (a, tc)),
      DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code, (b, 0)),
      er,
      Equal.trans(Array<U32>, DCount.dc_go(1n+q, 5, i, rem, cr, cjU, fb, ou,
          t, code, (a, tc)),
        DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
          (Array.set(U32, a, tc, 0), 0)),
        DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
          (b, 0)), es, e2m))
  R4.clear_pack(q, cr, d, a, b, c, tc, xs, xs0, cl, tl, o, k, idxs, selN,
    ni, rem, cj, cjU, t, i, fb, ou, code, eall, hpass, ht, hlenF, hcjU,
    LP.LP.invd_clear(d, c2, b, c, tc, eb2, xs, xs0, cl, tl, o, k, idxs, cj,
      {==}, {==}, hq, hd, hkc, hke, hc256, hd256, hlt, hno, invC2))

# The caller of `R4.clear_more`: it is the only place the phase-4 invariant is
# destructured, and it supplies the `CC.dup4` chain.  `aL` is consumed by the
# duplication; `eaL` relates it to the machine term.
def R4.run4_more(+q: Nat, +cr: Nat, +d: Nat, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: Nat, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ni: Nat, +rem: Nat, +cj: Nat, +cjU: U32, +t: U32, +i: U32,
    +fb: U32, +ou: U32, +code: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlenEq: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hke: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
           : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    +hno: {Nat.is_le(768n, o) == True{} : Bool},
    +hall: BD.BD.AllLt(tl, 243n),
    h: FIN.FN.SInv(4, d, a, xs, xs0, cl, tl, o, k, idxs, selN, ni, rem,
      1n+cr, cj, cjU, t, i)) ->
  Exists(Array<U32>, b =>
    FIN.FN.SInv(4, d, b, CS.CS.set(xs, CR.CR.nnth(tl, cj), 0), xs0,
      CR.CR.rem_all(CR.CR.nnth(tl, cj), cl), tl, o, k, idxs, selN, ni, rem,
      cr, Nat.add(1n, cj), U32.inc(cjU), t, i)
    & {DCount.dc_go(1n+(1n+q), 4, i, rem, 1n+cr, cjU, fb, ou, t, code,
        (a, 0))
       == DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
         (b, 0)) : Array<U32>}):
  (((hs, (hcount, (htouch, (hdist, (ha, hset))))),
    (hq, (hpass, (ht, hlenF)))), hcjU) = h
  R4.clear_more(q, cr, d, a, aL, eaL, CC.CC.dup4(U32, aL), xs, xs0, cl, tl,
    o, no, k, idxs, selN, ni, rem, cj, cjU, t, i, fb, ou, code, hd, hlenEq,
    hcap, h512, hke, hd256, hno, hall, hs, hcount, htouch, hdist, ha, hset,
    hq, hpass, ht, hlenF, hcjU)

# The continuation eliminator for one clear step's `Exists` result.  It is
# defined before the recursive run so the continuation (written inside the run)
# may call the run again.
def R4.clear_elim(+q: Nat, +d: Nat, +xs0: +List<U32>,
    +xsN: +List<U32>, +clN: +List<Nat>, +tl: +List<Nat>,
    +o: Nat, +kc: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ni: Nat, +rem: Nat, +cr: Nat, +cj: Nat, +cjU: U32, +t: U32, +i: U32,
    -a: Array<U32>, +fb: U32, +ou: U32, +code: U32,
    r: Exists(Array<U32>, b =>
      FIN.FN.SInv(4, d, b, xsN, xs0, clN, tl, o, kc, idxs, selN, ni, rem,
        cr, Nat.add(1n, cj), U32.inc(cjU), t, i)
      & {DCount.dc_go(1n+(1n+q), 4, i, rem, 1n+cr, cjU, fb, ou, t, code,
          (a, 0))
         == DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
           (b, 0)) : Array<U32>}),
    cont: @b: Array<U32> ->
      FIN.FN.SInv(4, d, b, xsN, xs0, clN, tl, o, kc, idxs, selN, ni, rem,
        cr, Nat.add(1n, cj), U32.inc(cjU), t, i) ->
      {DCount.dc_go(1n+(1n+q), 4, i, rem, 1n+cr, cjU, fb, ou, t, code,
        (a, 0))
       == DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t, code,
         (b, 0)) : Array<U32>} ->
      FIN.FN.POut(d,
        DCount.dc_go(1n+(1n+q), 4, i, rem, 1n+cr, cjU, fb, ou, t, code,
          (a, 0)), xs0, selN)) ->
  FIN.FN.POut(d,
    DCount.dc_go(1n+(1n+q), 4, i, rem, 1n+cr, cjU, fb, ou, t, code, (a, 0)),
    xs0, selN):
  (b, rest) = r
  (inv, eq) = rest
  cont(b, inv, eq)

# The clear-pass run.  `f` is the machine fuel and `crem` the touched codes
# left to clear; the measure gives `w4(crem) <= f`.  Phases 4 and 5 are the only
# reachable ones, so the recursion is on `f` and `crem` alone.
def R4.run4(+f: Nat, +crem: Nat, +d: Nat, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +o: Nat, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ni: Nat, +rem: Nat, +cj: Nat, +cjU: U32, +t: U32, +i: U32,
    +fb: U32, +ou: U32, +code: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlenEq: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hk512: {Nat.is_lt(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hke: {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs)) == True{}
           : Bool},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    +hi512: {Nat.is_lt(512n, CS.CS.len(xs)) == True{} : Bool},
    +hno: {Nat.is_le(768n, o) == True{} : Bool},
    +hf: {Nat.is_le(FIN.FN.w4(crem), f) == True{} : Bool},
    +hall: BD.BD.AllLt(tl, 243n),
    h: FIN.FN.SInv(4, d, a, xs, xs0, cl, tl, o, k, idxs, selN, ni, rem,
      crem, cj, cjU, t, i)) ->
  FIN.FN.POut(d,
    DCount.dc_go(f, 4, i, rem, crem, cjU, fb, ou, t, code, (a, 0)),
    xs0, selN):
  match f:
    case 0n:
      +hl : {Nat.is_le(2n, 0n) == True{} : Bool} =
        NatProof.Nat.is_le_trans(2n, FIN.FN.w4(crem), 0n,
          FIN.FN.w4_ge2(crem), hf)
      Empty.absurd(
        FIN.FN.POut(d,
          DCount.dc_go(0n, 4, i, rem, crem, cjU, fb, ou, t, code, (a, 0)),
          xs0, selN),
        Logic.Proof.false_ne_true(hl))
    case 1n+0n:
      +hl : {Nat.is_le(2n, 1n) == True{} : Bool} =
        NatProof.Nat.is_le_trans(2n, FIN.FN.w4(crem), 1n,
          FIN.FN.w4_ge2(crem), hf)
      Empty.absurd(
        FIN.FN.POut(d,
          DCount.dc_go(1n, 4, i, rem, crem, cjU, fb, ou, t, code, (a, 0)),
          xs0, selN),
        Logic.Proof.false_ne_true(hl))
    case 1n+(1n+q):
      match crem:
        case 0n:
          R4.run4_last(q, d, a, aL, eaL, xs, xs0, cl, tl, o, k, idxs, selN,
            ni, rem, cj, cjU, t, i, fb, ou, code, hd, hk512, hke, hi512,
            hall, h)
        case 1n+cr:
          +heq : {FIN.FN.w4(1n+cr) == 1n+(1n+FIN.FN.w4(cr)) : Nat} = {==}
          +h1 : {Nat.is_le(1n+(1n+FIN.FN.w4(cr)), 1n+(1n+q)) == True{}
                 : Bool} =
            NatProof.Nat.is_le_eq_l(1n+(1n+q), FIN.FN.w4(1n+cr),
              1n+(1n+FIN.FN.w4(cr)), heq, hf)
          +h2 : {Nat.is_le(1n+FIN.FN.w4(cr), 1n+q) == True{} : Bool} =
            NatProof.Nat.is_le_succ_inv(1n+FIN.FN.w4(cr), 1n+q, h1)
          +hf2 : {Nat.is_le(FIN.FN.w4(cr), q) == True{} : Bool} =
            NatProof.Nat.is_le_succ_inv(FIN.FN.w4(cr), q, h2)
          +eLen : {CS.CS.len(CS.CS.set(xs, CR.CR.nnth(tl, cj), 0))
                   == CS.CS.len(xs) : Nat} =
            CS.CS.len_set(xs, CR.CR.nnth(tl, cj), 0)
          +hlenN : {CS.CS.len(CS.CS.set(xs, CR.CR.nnth(tl, cj), 0))
                    == FT.FT.pow2(d) : Nat} =
            Equal.trans(Nat, CS.CS.len(CS.CS.set(xs, CR.CR.nnth(tl, cj), 0)),
              CS.CS.len(xs), FT.FT.pow2(d), eLen, hlenEq)
          +hkeN : {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)),
                    CS.CS.len(CS.CS.set(xs, CR.CR.nnth(tl, cj), 0)))
                   == True{} : Bool} =
            NatProof.Nat.is_le_eq_r(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs),
              CS.CS.len(CS.CS.set(xs, CR.CR.nnth(tl, cj), 0)),
              Equal.sym(Nat, CS.CS.len(CS.CS.set(xs, CR.CR.nnth(tl, cj), 0)),
                CS.CS.len(xs), eLen), hke)
          +hd256N : {Nat.is_lt(256n,
                     CS.CS.len(CS.CS.set(xs, CR.CR.nnth(tl, cj), 0)))
                   == True{} : Bool} =
            CR.CR.is_lt_rewrite_r(256n, CS.CS.len(xs),
              CS.CS.len(CS.CS.set(xs, CR.CR.nnth(tl, cj), 0)),
              Equal.sym(Nat, CS.CS.len(CS.CS.set(xs, CR.CR.nnth(tl, cj), 0)),
                CS.CS.len(xs), eLen), hd256)
          +hi512N : {Nat.is_lt(512n,
                     CS.CS.len(CS.CS.set(xs, CR.CR.nnth(tl, cj), 0)))
                   == True{} : Bool} =
            CR.CR.is_lt_rewrite_r(512n, CS.CS.len(xs),
              CS.CS.len(CS.CS.set(xs, CR.CR.nnth(tl, cj), 0)),
              Equal.sym(Nat, CS.CS.len(CS.CS.set(xs, CR.CR.nnth(tl, cj), 0)),
                CS.CS.len(xs), eLen), hi512)
          R4.clear_elim(q, d, xs0,
            CS.CS.set(xs, CR.CR.nnth(tl, cj), 0),
            CR.CR.rem_all(CR.CR.nnth(tl, cj), cl), tl, o, k, idxs, selN,
            ni, rem, cr, cj, cjU, t, i, a, fb, ou, code,
            R4.run4_more(q, cr, d, a, aL, eaL, xs, xs0, cl, tl, o, no, k,
              idxs, selN, ni, rem, cj, cjU, t, i, fb, ou, code, hd, hlenEq,
              hcap, h512, hke, hd256, hno, hall, h),
            b => inv => eq =>
              FIN.FN.pout_transport(d,
                DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t,
                  code, (b, 0)),
                DCount.dc_go(1n+(1n+q), 4, i, rem, 1n+cr, cjU, fb, ou, t,
                  code, (a, 0)),
                Equal.sym(Array<U32>,
                  DCount.dc_go(1n+(1n+q), 4, i, rem, 1n+cr, cjU, fb, ou, t,
                    code, (a, 0)),
                  DCount.dc_go(q, 4, i, rem, cr, U32.inc(cjU), fb, ou, t,
                    code, (b, 0)), eq),
                xs0, selN,
                R4.run4(q, cr, d, b, b, {==},
                  CS.CS.set(xs, CR.CR.nnth(tl, cj), 0), xs0,
                  CR.CR.rem_all(CR.CR.nnth(tl, cj), cl), tl, o, no, k, idxs,
                  selN, ni, rem, Nat.add(1n, cj), U32.inc(cjU), t, i, fb, ou,
                  code, hd, hlenN, hcap, h512, hk512, hkeN, hd256N, hi512N,
                  hno, hf2, hall, inv)))

# --------------------------------------------------- candidate-pass steps ---
#
# One non-last candidate consumes four fuel (`LP.cand_more`).  The step wrapper
# only supplies the loop's terms; the eliminator below unpacks its `Exists`.
def R4.run0_more(+f4: Nat, +d: Nat, -a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +oU: U32, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ks: +List<Nat>, +ni: Nat, +rm: Nat, +t: U32, +i: U32, +v0: U32,
    +c: Nat, +fb: U32, +crem: Nat, +cj: U32, +b: Bool,
    +hcsel: {c == CR.CR.nnth(selN, ni) : Nat},
    +hcselK: {c == CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)) : Nat},
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +ho: {oU == U32.from_nat(no) : U32},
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
    htbl: DC.DC.TblOkU(fb, xs, idxs, ks),
    hclt: DC.DC.CodeLt(idxs, ks),
    hall: BD.BD.AllLt(tl, 243n),
    h: LP.LP.CInv(d, aL, xs, xs0, cl, tl, no, k, idxs, selN, ni, 1n+rm, t,
      i)) ->
  Exists(Array<U32>, bOut =>
    LP.LP.CInv(d, bOut,
      CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
        U32.from_nat(c)),
      xs0, LP.LP.clnext(b, c, cl), LP.LP.tlnext(b, c, tl), no, k, idxs,
      selN, Nat.add(1n, ni), rm,
      U32.add(t, U32.sub(1, CS.CS.nth(xs,
        CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))))),
      U32.inc(i))
    & (BD.BD.AllLt(LP.LP.tlnext(b, c, tl), 243n)
       & {DCount.dc_go(4n+f4, 0, i, 1n+rm, crem, cj, fb, oU, t, 0, (a, v0))
          == DCount.dc_go(f4, 0, U32.inc(i), rm, crem, cj, fb, oU,
               U32.add(t, U32.sub(1, CS.CS.nth(xs,
                 CR.CR.nnth(ks, CR.CR.nnth(idxs, ni))))), 0,
               (bOut, U32.from_nat(CR.CR.nnth(idxs, Nat.add(1n, ni)))))
          : Array<U32>})):
  LP.LP.cand_more(f4, d, a, aL, eaL, xs, xs0, cl, tl, oU, no, k, idxs, selN,
    ks, ni, rm, t, i, v0, c, fb, crem, cj, b, hcsel, hcselK, hb, ho, hno,
    hi, hd, hlen, hcap, h512, hfit, hidxlen, hnsel, he, hd256, htbl, hclt,
    hall, h)

# The continuation eliminator for one non-last candidate step.  The predicate
# is exactly `R4.run0_more`'s result.  The continuation receives the `CInv`
# components separately, so the recursive run can be written without matching
# a hypothesis (Bend forbids matching a parameter after a match on fuel).
def R4.more_elim(+f4: Nat, +d: Nat, +xs0: +List<U32>, +xsN: +List<U32>,
    +clN: +List<Nat>, +tlN: +List<Nat>, +o: Nat, +k: Nat, +idxs: +List<Nat>,
    +selN: +List<Nat>, +niN: Nat, +rm: Nat, +tN: U32, +iN: U32, +vN: U32,
    +crem: Nat, +cj: U32, +fb: U32, +oU: U32, +t0: U32, +i0: U32,
    +v0: U32, -a: Array<U32>,
    r: Exists(Array<U32>, bOut =>
      LP.LP.CInv(d, bOut, xsN, xs0, clN, tlN, o, k, idxs, selN, niN, rm, tN,
        iN)
      & (BD.BD.AllLt(tlN, 243n)
         & {DCount.dc_go(4n+f4, 0, i0, 1n+rm, crem, cj, fb, oU, t0, 0,
              (a, v0))
            == DCount.dc_go(f4, 0, iN, rm, crem, cj, fb, oU, tN, 0,
              (bOut, vN)) : Array<U32>})),
    cont: @bOut: Array<U32> ->
      CM.CM.Store(d, 0n, bOut, xsN) ->
      CR.CR.Count(0n, 256n, xsN, clN) ->
      CR.CR.Touch(0n, xsN, tlN) ->
      {DD.DD.distinctB(tlN) == True{} : Bool} ->
      CR.CR.Agree(xsN, xs0) ->
      CR.CR.Set(o, k, 0n, xsN, idxs) ->
      {clN == tlN : +List<Nat>} ->
      {tlN == DD.DD.passL(DD.DD.take(niN, selN), Nil{}) : +List<Nat>} ->
      {tN == U32.from_nat(CR.CR.nlen(tlN)) : U32} ->
      {iN == U32.from_nat(niN) : U32} ->
      {k == Nat.add(niN, 1n+rm) : Nat} ->
      BD.BD.AllLt(tlN, 243n) ->
      {DCount.dc_go(4n+f4, 0, i0, 1n+rm, crem, cj, fb, oU, t0, 0, (a, v0))
       == DCount.dc_go(f4, 0, iN, rm, crem, cj, fb, oU, tN, 0,
         (bOut, vN)) : Array<U32>} ->
      FIN.FN.POut(d,
        DCount.dc_go(4n+f4, 0, i0, 1n+rm, crem, cj, fb, oU, t0, 0, (a, v0)),
        xs0, selN)) ->
  FIN.FN.POut(d,
    DCount.dc_go(4n+f4, 0, i0, 1n+rm, crem, cj, fb, oU, t0, 0, (a, v0)),
    xs0, selN):
  (bOut, ((((hs, (hcount, (htouch, (hdist, (ha, hset))))),
            (hcl, (hpass, (ht, (hi, hk))))), (hall2, eq)))) = r
  cont(bOut, hs, hcount, htouch, hdist, ha, hset, hcl, hpass, ht, hi, hk,
    hall2, eq)

# ------------------------------------------------- candidate-pass measure ---
def R4.w0(+rem: Nat) -> Nat:
  match rem:
    case 0n:
      492n
    case 1n+rm:
      Nat.add(4n, R4.w0(rm))

def R4.w0_ge4(+rem: Nat) ->
  {Nat.is_le(4n, R4.w0(rem)) == True{} : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n+rm:
      +h : {Nat.is_le(Nat.add(4n, 0n), Nat.add(4n, R4.w0(rm))) == True{}
            : Bool} =
        NatProof.Nat.is_le_add_l(0n, R4.w0(rm), 4n,
          NatProof.Nat.is_le_zero_l(R4.w0(rm)))
      h

def R4.w0_le(+rem: Nat) ->
  {Nat.is_le(R4.w0(rem), Nat.add(Nat.mul(rem, 4n), 512n)) == True{}
   : Bool}:
  match rem:
    case 0n:
      {==}
    case 1n+rm:
      +ih : {Nat.is_le(R4.w0(rm),
              Nat.add(Nat.mul(rm, 4n), 512n)) == True{} : Bool} =
        R4.w0_le(rm)
      +h1 : {Nat.is_le(Nat.add(4n, R4.w0(rm)),
               Nat.add(4n, Nat.add(Nat.mul(rm, 4n), 512n))) == True{}
             : Bool} =
        NatProof.Nat.is_le_add_l(R4.w0(rm),
          Nat.add(Nat.mul(rm, 4n), 512n), 4n, ih)
      +e : {Nat.add(Nat.mul(1n+rm, 4n), 512n)
            == Nat.add(4n, Nat.add(Nat.mul(rm, 4n), 512n)) : Nat} =
        Equal.sym(Nat, Nat.add(4n, Nat.add(Nat.mul(rm, 4n), 512n)),
          Nat.add(Nat.add(4n, Nat.mul(rm, 4n)), 512n),
          NatProof.NatPrf.add_assoc(4n, Nat.mul(rm, 4n), 512n))
      NatProof.Nat.is_le_eq_r(Nat.add(4n, R4.w0(rm)),
        Nat.add(4n, Nat.add(Nat.mul(rm, 4n), 512n)),
        Nat.add(Nat.mul(1n+rm, 4n), 512n), e, h1)

def R4.w0_init(+k: Nat,
    +hk: {Nat.is_lt(0n, k) == True{} : Bool}) ->
  {Nat.is_le(R4.w0(Nat.sub(k, 1n)), Nat.add(Nat.mul(k, 4n), 512n))
   == True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {Nat.is_le(R4.w0(Nat.sub(0n, 1n)),
           Nat.add(Nat.mul(0n, 4n), 512n)) == True{} : Bool},
        NatProof.Nat.not_lt_zero(0n, hk))
    case 1n+kp:
      +h : {Nat.is_le(R4.w0(kp),
             Nat.add(Nat.mul(kp, 4n), 512n)) == True{} : Bool} =
        R4.w0_le(kp)
      +hle : {Nat.is_le(Nat.add(Nat.mul(kp, 4n), 512n),
                Nat.add(4n, Nat.add(Nat.mul(kp, 4n), 512n))) == True{}
              : Bool} =
        NatProof.Nat.is_le_add_self_l(4n, Nat.add(Nat.mul(kp, 4n), 512n))
      +e : {Nat.add(4n, Nat.add(Nat.mul(kp, 4n), 512n))
            == Nat.add(Nat.mul(1n+kp, 4n), 512n) : Nat} =
        Equal.sym(Nat, Nat.add(Nat.mul(1n+kp, 4n), 512n),
          Nat.add(Nat.add(4n, Nat.mul(kp, 4n)), 512n),
          NatProof.NatPrf.add_assoc(4n, Nat.mul(kp, 4n), 512n))
      +hle2 : {Nat.is_le(Nat.add(Nat.mul(kp, 4n), 512n),
                 Nat.add(Nat.mul(1n+kp, 4n), 512n)) == True{} : Bool} =
        NatProof.Nat.is_le_eq_r(Nat.add(Nat.mul(kp, 4n), 512n),
          Nat.add(4n, Nat.add(Nat.mul(kp, 4n), 512n)),
          Nat.add(Nat.mul(1n+kp, 4n), 512n), e, hle)
      +hres : {Nat.is_le(R4.w0(kp),
                 Nat.add(Nat.mul(1n+kp, 4n), 512n)) == True{} : Bool} =
        NatProof.Nat.is_le_trans(R4.w0(kp),
          Nat.add(Nat.mul(kp, 4n), 512n),
          Nat.add(Nat.mul(1n+kp, 4n), 512n), h, hle2)
      +esub : {Nat.sub(kp, 0n) == kp : Nat} = FIN.FN.sub_zero(kp)
      +ew : {R4.w0(kp) == R4.w0(Nat.sub(kp, 0n)) : Nat} =
        Equal.sym(Nat, R4.w0(Nat.sub(kp, 0n)), R4.w0(kp),
          Equal.cong(Nat, Nat, z => R4.w0(z), Nat.sub(kp, 0n), kp, esub))
      NatProof.Nat.is_le_eq_l(Nat.add(Nat.mul(1n+kp, 4n), 512n),
        R4.w0(kp), R4.w0(Nat.sub(kp, 0n)), ew, hres)

def R4.le_four_inv(+a: Nat, +b: Nat,
    +h: {Nat.is_le(Nat.add(4n, a), Nat.add(4n, b)) == True{} : Bool}) ->
  {Nat.is_le(a, b) == True{} : Bool}:
  NatProof.Nat.is_le_succ_inv(1n+(1n+(1n+a)), 1n+(1n+(1n+b)),
    NatProof.Nat.is_le_succ_inv(1n+(1n+a), 1n+(1n+b),
      NatProof.Nat.is_le_succ_inv(1n+a, 1n+b,
        NatProof.Nat.is_le_succ_inv(a, b, h))))

def R4.clnext_eq(+b: Bool, +c: Nat, +cl: +List<Nat>, +tl: +List<Nat>,
    +h: {cl == tl : +List<Nat>}) ->
  {LP.LP.clnext(b, c, cl) == LP.LP.tlnext(b, c, tl) : +List<Nat>}:
  match b:
    case True{}:
      h
    case False{}:
      Equal.cong(+List<Nat>, +List<Nat>, z => CR.CR.snoc(c, z), cl, tl, h)

def R4.len_set2(+xs: +List<U32>, +c: Nat, +w: Nat, +v: U32) ->
  {CS.CS.len(CS.CS.set(CS.CS.set(xs, c, 1), w, v)) == CS.CS.len(xs)
   : Nat}:
  +e1 : {CS.CS.len(CS.CS.set(xs, c, 1)) == CS.CS.len(xs) : Nat} =
    CS.CS.len_set(xs, c, 1)
  +e2 : {CS.CS.len(CS.CS.set(CS.CS.set(xs, c, 1), w, v))
          == CS.CS.len(CS.CS.set(xs, c, 1)) : Nat} =
    CS.CS.len_set(CS.CS.set(xs, c, 1), w, v)
  Equal.trans(Nat, CS.CS.len(CS.CS.set(CS.CS.set(xs, c, 1), w, v)),
    CS.CS.len(CS.CS.set(xs, c, 1)), CS.CS.len(xs), e2, e1)

# -------------------------------------------------- the last candidate step ---
#
# Consume the last candidate's phase-3 result.  `a4` is the machine's written
# array term, `xs4`/`cl4`/`tl4` the branch-selected ghost lists, `t2` the new
# count.  The clear pass then runs with `crem = to_nat t2`; the 488 bound
# (`2*243+2`) is exactly what `hf488` provides.
def R4.last_go2(+f4: Nat, +d: Nat, -a: Array<U32>, a4: Array<U32>,
    +xs4: +List<U32>, +xs0: +List<U32>, +cl4: +List<Nat>, +tl4: +List<Nat>,
    +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ni: Nat, +t: U32, +i: U32, +t2: U32,
    +fb: U32, +ou: U32, +crem: Nat, +cj: U32, +v0: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {CS.CS.len(xs4) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hk512: {Nat.is_lt(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hf488: {Nat.is_le(488n, f4) == True{} : Bool},
    +hall4: BD.BD.AllLt(tl4, 243n),
    hs: CM.CM.Store(d, 0n, a4, xs4),
    hcount: CR.CR.Count(0n, 256n, xs4, cl4),
    htouch: CR.CR.Touch(0n, xs4, tl4),
    ha: CR.CR.Agree(xs4, xs0),
    hset: CR.CR.Set(no, k, 0n, xs4, idxs),
    hcl: {cl4 == CR.CR.ndrop(0n, tl4) : +List<Nat>},
    hpass: {tl4 == DD.DD.passL(selN, Nil{}) : +List<Nat>},
    ht: {t2 == U32.from_nat(CR.CR.nlen(tl4)) : U32},
    +hdist: {DD.DD.distinctB(tl4) == True{} : Bool},
    +hlenF: {CR.CR.nlen(tl4) == U32.to_nat(t2) : Nat},
    eq: {DCount.dc_go(4n+f4, 0, i, 0n, crem, cj, fb, ou, t, 0, (a, v0))
         == DCount.dc_go(f4, 4, i, 0n, U32.to_nat(t2), 0, fb, ou, t2, 0,
           (a4, 0)) : Array<U32>}) ->
  FIN.FN.POut(d,
    DCount.dc_go(4n+f4, 0, i, 0n, crem, cj, fb, ou, t, 0, (a, v0)),
    xs0, selN):
  +hle243 : {Nat.is_le(CR.CR.nlen(tl4), 243n) == True{} : Bool} =
    BD.BD.nlen_le(243n, tl4, hall4, hdist)
  +hle243u : {Nat.is_le(U32.to_nat(t2), 243n) == True{} : Bool} =
    NatProof.Nat.is_le_eq_l(243n, CR.CR.nlen(tl4), U32.to_nat(t2), hlenF,
      hle243)
  +hw1 : {Nat.is_le(FIN.FN.w4(U32.to_nat(t2)), FIN.FN.w4(243n)) == True{}
          : Bool} =
    FIN.FN.w4_le(U32.to_nat(t2), 243n, hle243u)
  +hw2 : {Nat.is_le(FIN.FN.w4(U32.to_nat(t2)), 488n) == True{} : Bool} =
    NatProof.Nat.is_le_eq_r(FIN.FN.w4(U32.to_nat(t2)), FIN.FN.w4(243n), 488n,
      FIN.FN.w4_243(), hw1)
  +hf4 : {Nat.is_le(FIN.FN.w4(U32.to_nat(t2)), f4) == True{} : Bool} =
    NatProof.Nat.is_le_trans(FIN.FN.w4(U32.to_nat(t2)), 488n, f4, hw2, hf488)
  +hke4 : {Nat.is_le(Nat.add(0n, FT.FT.pow2(d)), CS.CS.len(xs4)) == True{}
           : Bool} =
    NatProof.Nat.is_le_eq_r(Nat.add(0n, FT.FT.pow2(d)), FT.FT.pow2(d),
      CS.CS.len(xs4), Equal.sym(Nat, CS.CS.len(xs4), FT.FT.pow2(d), hlen),
      NatProof.Nat.is_le_refl(Nat.add(0n, FT.FT.pow2(d))))
  +hd2564 : {Nat.is_lt(256n, CS.CS.len(xs4)) == True{} : Bool} =
    CR.CR.is_lt_rewrite_r(256n, FT.FT.pow2(d), CS.CS.len(xs4),
      Equal.sym(Nat, CS.CS.len(xs4), FT.FT.pow2(d), hlen),
      NatProof.Nat.is_lt_le_trans(256n, 512n, FT.FT.pow2(d), {==}, h512))
  +hi5124 : {Nat.is_lt(512n, CS.CS.len(xs4)) == True{} : Bool} =
    CR.CR.is_lt_rewrite_r(512n, FT.FT.pow2(d), CS.CS.len(xs4),
      Equal.sym(Nat, CS.CS.len(xs4), FT.FT.pow2(d), hlen), hk512)
  inv4 : FIN.FN.SInv(4, d, a4, xs4, xs0, cl4, tl4, no, k, idxs, selN, ni, 0n,
      U32.to_nat(t2), 0n, 0, t2, i) =
    (((hs, (hcount, (htouch, (hdist, (ha, hset))))),
      (hcl, (hpass, (ht, hlenF)))),
     {==})
  hout = R4.run4(f4, U32.to_nat(t2), d, a4, a4, {==}, xs4, xs0, cl4, tl4, no,
    no, k, idxs, selN, ni, 0n, 0n, 0, t2, i, fb, ou, 0, hd, hlen, hcap, h512,
    hk512, hke4, hd2564, hi5124, hno, hf4, hall4, inv4)
  FIN.FN.pout_transport(d,
    DCount.dc_go(f4, 4, i, 0n, U32.to_nat(t2), 0, fb, ou, t2, 0, (a4, 0)),
    DCount.dc_go(4n+f4, 0, i, 0n, crem, cj, fb, ou, t, 0, (a, v0)),
    Equal.sym(Array<U32>,
      DCount.dc_go(4n+f4, 0, i, 0n, crem, cj, fb, ou, t, 0, (a, v0)),
      DCount.dc_go(f4, 4, i, 0n, U32.to_nat(t2), 0, fb, ou, t2, 0, (a4, 0)),
      eq),
    xs0, selN, hout)

# Consume the last candidate's phase-3 result.  `a4` is the machine's written
# array term, `xs4`/`cl4`/`tl4` the branch-selected ghost lists, `t2` the new
# count.  The clear pass then runs with `crem = to_nat t2`; the 488 bound
# (`2*243+2`) is exactly what `hf488` provides.  This wrapper only destructures
# the pair; `last_go2` uses the two copyable equalities more than once.
def R4.last_go(+f4: Nat, +d: Nat, -a: Array<U32>, a4: Array<U32>,
    +xs4: +List<U32>, +xs0: +List<U32>, +cl4: +List<Nat>, +tl4: +List<Nat>,
    +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ni: Nat, +t: U32, +i: U32, +t2: U32,
    +fb: U32, +ou: U32, +crem: Nat, +cj: U32, +v0: U32,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {CS.CS.len(xs4) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hk512: {Nat.is_lt(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hf488: {Nat.is_le(488n, f4) == True{} : Bool},
    +hall4: BD.BD.AllLt(tl4, 243n),
    r: LP.LP.FInv(d, a4, xs4, xs0, cl4, tl4, no, k, idxs, selN, 0n,
         U32.to_nat(t2), t2)
       & {DCount.dc_go(4n+f4, 0, i, 0n, crem, cj, fb, ou, t, 0, (a, v0))
          == DCount.dc_go(f4, 4, i, 0n, U32.to_nat(t2), 0, fb, ou, t2, 0,
            (a4, 0)) : Array<U32>}) ->
  FIN.FN.POut(d,
    DCount.dc_go(4n+f4, 0, i, 0n, crem, cj, fb, ou, t, 0, (a, v0)),
    xs0, selN):
  (((hs, (hcount, (htouch, (hdist, (ha, hset))))),
    (hcl, (hpass, (ht, hlenF)))), eq) = r
  R4.last_go2(f4, d, a, a4, xs4, xs0, cl4, tl4, no, k, idxs, selN, ni, t, i,
    t2, fb, ou, crem, cj, v0, hd, hlen, hcap, h512, hk512, hno, hf488, hall4,
    hs, hcount, htouch, ha, hset, hcl, hpass, ht, hdist, hlenF, eq)

def R4.run0_last(+b: Bool, +f4: Nat, +d: Nat, a: Array<U32>, aL: Array<U32>,
    +eaL: {aL == a : Array<U32>},
    +xs: +List<U32>, +xs0: +List<U32>, +cl: +List<Nat>, +tl: +List<Nat>,
    +oU: U32, +no: Nat, +k: Nat, +idxs: +List<Nat>, +selN: +List<Nat>,
    +ks: +List<Nat>, +ni: Nat, +rm: Nat, +t: U32, +i: U32, +v0: U32,
    +c: Nat, +fb: U32, +crem: Nat, +cj: U32,
    +hb: {b == CR.CR.mem(c, cl) : Bool},
    +hcsel: {c == CR.CR.nnth(selN, ni) : Nat},
    +hcselK: {c == CR.CR.nnth(ks, CR.CR.nnth(idxs, ni)) : Nat},
    +ho: {oU == U32.from_nat(no) : U32},
    +hno: {Nat.is_le(768n, no) == True{} : Bool},
    +hi: {i == U32.from_nat(ni) : U32},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen: {CS.CS.len(xs) == FT.FT.pow2(d) : Nat},
    +hcap: {Nat.is_le(256n, FT.FT.pow2(d)) == True{} : Bool},
    +h512: {Nat.is_le(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hk512: {Nat.is_lt(512n, FT.FT.pow2(d)) == True{} : Bool},
    +hfit: {Nat.is_le(Nat.add(no, k), FT.FT.pow2(d)) == True{} : Bool},
    +hidxlen: {CR.CR.nlen(idxs) == k : Nat},
    +hns: {Nat.is_lt(ni, CR.CR.nlen(selN)) == True{} : Bool},
    +hnlk: {CR.CR.nlen(selN) == k : Nat},
    +hd256: {Nat.is_lt(256n, CS.CS.len(xs)) == True{} : Bool},
    +hf488: {Nat.is_le(488n, f4) == True{} : Bool},
    htbl: DC.DC.TblOkU(fb, xs, idxs, ks),
    hclt: DC.DC.CodeLt(idxs, ks),
    +hall: BD.BD.AllLt(tl, 243n),
    +hc243: {Nat.is_lt(c, 243n) == True{} : Bool},
    h: LP.LP.CInv(d, aL, xs, xs0, cl, tl, no, k, idxs, selN, ni, 0n, t, i)) ->
  FIN.FN.POut(d,
    DCount.dc_go(4n+f4, 0, i, 0n, crem, cj, fb, oU, t, 0, (a, v0)),
    xs0, selN):
  match b:
    case True{}:
      +code : U32 = LP.LP.ccode(fb, xs, idxs, ni)
      +vv : U32 = LP.LP.cvv(xs, ks, idxs, ni)
      +t2 : U32 = U32.add(t, U32.sub(1, vv))
      +xs4 : +List<U32> =
        CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
          U32.from_nat(c))
      a4 : Array<U32> =
        Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code)
      +eLen : {CS.CS.len(xs4) == CS.CS.len(xs) : Nat} =
        R4.len_set2(xs, c, Nat.add(256n, CR.CR.nlen(tl)), U32.from_nat(c))
      +hlen4 : {CS.CS.len(xs4) == FT.FT.pow2(d) : Nat} =
        Equal.trans(Nat, CS.CS.len(xs4), CS.CS.len(xs), FT.FT.pow2(d), eLen,
          hlen)
      R4.last_go(f4, d, a, a4, xs4, xs0, cl, tl, no, k, idxs, selN, ni, t, i,
        t2, fb, oU, crem, cj, v0, hd, hlen4, hcap, h512, hk512, hno, hf488,
        hall,
        LP.LP.cand_last(f4, d, a, aL, eaL, xs, xs0, cl, tl, oU, no, k, idxs,
          selN, ks, ni, rm, t, i, v0, c, fb, crem, cj, True{}, hcsel, hcselK,
          hb, ho, hno, hi, hd, hlen, hcap, h512, hfit, hidxlen, hns,
          hnlk, hd256, htbl, hclt, hall, h))
    case False{}:
      +code : U32 = LP.LP.ccode(fb, xs, idxs, ni)
      +vv : U32 = LP.LP.cvv(xs, ks, idxs, ni)
      +t2 : U32 = U32.add(t, U32.sub(1, vv))
      +xs4 : +List<U32> =
        CS.CS.set(CS.CS.set(xs, c, 1), Nat.add(256n, CR.CR.nlen(tl)),
          U32.from_nat(c))
      a4 : Array<U32> =
        Array.set(U32, Array.set(U32, a, code, 1), U32.add(256, t), code)
      +eLen : {CS.CS.len(xs4) == CS.CS.len(xs) : Nat} =
        R4.len_set2(xs, c, Nat.add(256n, CR.CR.nlen(tl)), U32.from_nat(c))
      +hlen4 : {CS.CS.len(xs4) == FT.FT.pow2(d) : Nat} =
        Equal.trans(Nat, CS.CS.len(xs4), CS.CS.len(xs), FT.FT.pow2(d), eLen,
          hlen)
      +hall2 : BD.BD.AllLt(CR.CR.snoc(c, tl), 243n) =
        BD.BD.allLt_snoc(c, tl, 243n, hall, hc243)
      R4.last_go(f4, d, a, a4, xs4, xs0, CR.CR.snoc(c, cl),
        CR.CR.snoc(c, tl), no, k, idxs, selN, ni, t, i, t2, fb, oU, crem, cj,
        v0, hd, hlen4, hcap, h512, hk512, hno, hf488, hall2,
        LP.LP.cand_last(f4, d, a, aL, eaL, xs, xs0, cl, tl, oU, no, k, idxs,
          selN, ks, ni, rm, t, i, v0, c, fb, crem, cj, False{}, hcsel, hcselK,
          hb, ho, hno, hi, hd, hlen, hcap, h512, hfit, hidxlen, hns,
          hnlk, hd256, htbl, hclt, hall, h))

# The candidate-pass run.  `f` is the machine fuel, `rem` the candidates after
# the current one, and `hf` says the fuel covers `w0 rem`.  The recursion is on
# `f`: four literal successor steps per candidate, then `cand_more` or
# `cand_last`, with the next state's `CInv`/`FInv` threaded through the
# continuation eliminators.
