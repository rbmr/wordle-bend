# Layout arithmetic for the flat search array.
#
# `src/fast/geo.bend` lays the array out as consecutive regions: every offset
# is the previous offset plus the previous region's size, and `layout_items`
# lists every offset and size in chain order. The fast search runs only when
# `layout_ok` holds, that is, when every item of that list is below 2^30.
#
# This module turns the boolean check into facts a proof can use:
#
# * the representation of "every item is below 2^30" is one lemma per distinct
#   offset and size expression of the layout, named after the region
#   (`GL.off_tt_lt`, `GL.cap_size_lt`, ...). Each reads its position from
#   `layout_ok` through the `GL.skip_k` chain, and the `GL.small_k` names keep
#   the types short for the checker. Duplicated expressions (`c` is a size of
#   several regions) share one lemma.
# * `GL.add_nat` lifts a bound to `U32.add`: a region offset plus its size is
#   Nat addition, so every next offset is the running sum of the sizes.
# * `GL.Links`/`GL.links_last` are the generic monotone-chain lemma: a start
#   below consecutive offsets is below the last one. The concrete corollaries
#   below restate that order as a running Nat sum, which keeps the checker away
#   from normalizing a large first argument.
# * `GL.ne_idx` and `GL.in_region` supply what `EV.vget_vset_diff` needs for
#   disjoint cells: different indexes are unequal, and a cell inside a region
#   is the offset plus the index and stays below offset plus size.
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_tbl.bend as FT
import ./fast_u32.bend as FU
import ../src/fast/geo.bend as G
# ---------------------------------------------------------------------------
# The tails of `layout_items`
# ---------------------------------------------------------------------------

# Each tail gets a `GL.small_k` name so the proofs below carry short types:
# the checker only unfolds the one or two levels it needs.

def GL.tail1(+c: U32, +g: U32) -> List<U32>:
  [
   c,
   G.off_z2(c, g),
   c,
   G.off_cmask(c, g),
   c,
   G.off_cat(c, g),
   U32.mul(5, c),
   G.off_cdup(c, g),
   c,
   G.off_c2g(c, g),
   c,
   G.off_gmask(c, g),
   g,
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail2(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_z2(c, g),
   c,
   G.off_cmask(c, g),
   c,
   G.off_cat(c, g),
   U32.mul(5, c),
   G.off_cdup(c, g),
   c,
   G.off_c2g(c, g),
   c,
   G.off_gmask(c, g),
   g,
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail3(+c: U32, +g: U32) -> List<U32>:
  [
   c,
   G.off_cmask(c, g),
   c,
   G.off_cat(c, g),
   U32.mul(5, c),
   G.off_cdup(c, g),
   c,
   G.off_c2g(c, g),
   c,
   G.off_gmask(c, g),
   g,
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail4(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_cmask(c, g),
   c,
   G.off_cat(c, g),
   U32.mul(5, c),
   G.off_cdup(c, g),
   c,
   G.off_c2g(c, g),
   c,
   G.off_gmask(c, g),
   g,
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail5(+c: U32, +g: U32) -> List<U32>:
  [
   c,
   G.off_cat(c, g),
   U32.mul(5, c),
   G.off_cdup(c, g),
   c,
   G.off_c2g(c, g),
   c,
   G.off_gmask(c, g),
   g,
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail6(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_cat(c, g),
   U32.mul(5, c),
   G.off_cdup(c, g),
   c,
   G.off_c2g(c, g),
   c,
   G.off_gmask(c, g),
   g,
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail7(+c: U32, +g: U32) -> List<U32>:
  [
   U32.mul(5, c),
   G.off_cdup(c, g),
   c,
   G.off_c2g(c, g),
   c,
   G.off_gmask(c, g),
   g,
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail8(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_cdup(c, g),
   c,
   G.off_c2g(c, g),
   c,
   G.off_gmask(c, g),
   g,
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail9(+c: U32, +g: U32) -> List<U32>:
  [
   c,
   G.off_c2g(c, g),
   c,
   G.off_gmask(c, g),
   g,
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail10(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_c2g(c, g),
   c,
   G.off_gmask(c, g),
   g,
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail11(+c: U32, +g: U32) -> List<U32>:
  [
   c,
   G.off_gmask(c, g),
   g,
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail12(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_gmask(c, g),
   g,
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail13(+c: U32, +g: U32) -> List<U32>:
  [
   g,
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail14(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_gpack(c, g),
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail15(+c: U32, +g: U32) -> List<U32>:
  [
   g,
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail16(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_cpack(c, g),
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail17(+c: U32, +g: U32) -> List<U32>:
  [
   c,
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail18(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_gcls(c, g),
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail19(+c: U32, +g: U32) -> List<U32>:
  [
   g,
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail20(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_hh(c, g),
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail21(+c: U32, +g: U32) -> List<U32>:
  [
   G.hh_size(),
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail22(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_cap(c, g),
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail23(+c: U32, +g: U32) -> List<U32>:
  [
   G.cap_size(c),
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail24(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_tt(c, g),
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail25(+c: U32, +g: U32) -> List<U32>:
  [
   G.tt_size(c),
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail26(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_sets(c, g),
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail27(+c: U32, +g: U32) -> List<U32>:
  [
   U32.mul(G.depths(), c),
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail28(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_cnt(c, g),
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail29(+c: U32, +g: U32) -> List<U32>:
  [
   U32.mul(G.depths(), 256),
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail30(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_off(c, g),
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail31(+c: U32, +g: U32) -> List<U32>:
  [
   U32.mul(G.depths(), 256),
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail32(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_h1(c, g),
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail33(+c: U32, +g: U32) -> List<U32>:
  [
   U32.mul(G.depths(), 256),
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail34(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_h2(c, g),
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail35(+c: U32, +g: U32) -> List<U32>:
  [
   U32.mul(G.depths(), 256),
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail36(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_ent(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail37(+c: U32, +g: U32) -> List<U32>:
  [
   U32.mul(G.depths(), G.entn()),
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail38(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_plb(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail39(+c: U32, +g: U32) -> List<U32>:
  [
   U32.mul(G.depths(), G.entn()),
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail40(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_cmk(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail41(+c: U32, +g: U32) -> List<U32>:
  [
   U32.mul(G.depths(), G.entn()),
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail42(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_flg(c, g),
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail43(+c: U32, +g: U32) -> List<U32>:
  [
   U32.mul(G.depths(), G.entn()),
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail44(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_p1t(c, g),
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail45(+c: U32, +g: U32) -> List<U32>:
  [
   U32.mul(G.depths(), U32.mul(c, 3)),
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail46(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_p2t(c, g),
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail47(+c: U32, +g: U32) -> List<U32>:
  [
   U32.mul(G.depths(), U32.mul(g, 3)),
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail48(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_sset(c, g),
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail49(+c: U32, +g: U32) -> List<U32>:
  [
   U32.mul(G.depths(), g),
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail50(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_gset(c, g),
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail51(+c: U32, +g: U32) -> List<U32>:
  [
   G.gset_size(c),
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail52(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_gstk(c, g),
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail53(+c: U32, +g: U32) -> List<U32>:
  [
   G.gstk_size(),
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail54(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_qcnt(c, g),
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail55(+c: U32, +g: U32) -> List<U32>:
  [
   256,
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail56(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_qgen(c, g),
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail57(+c: U32, +g: U32) -> List<U32>:
  [
   768,
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail58(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_prof(c, g),
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail59(+c: U32, +g: U32) -> List<U32>:
  [
   G.prof_size(),
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail60(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_mtab(c, g),
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail61(+c: U32, +g: U32) -> List<U32>:
  [
   G.mtab_size(),
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail62(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_greedy(c, g),
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail63(+c: U32, +g: U32) -> List<U32>:
  [
   G.greedy_size(c),
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail64(+c: U32, +g: U32) -> List<U32>:
  [
   G.off_wit(c, g),
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail65(+c: U32, +g: U32) -> List<U32>:
  [
   G.wit_size(c),
   G.total_size(c, g)]

def GL.tail66(+c: U32, +g: U32) -> List<U32>:
  [
   G.total_size(c, g)]

def GL.small1(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail1(c, g))

def GL.small2(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail2(c, g))

def GL.small3(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail3(c, g))

def GL.small4(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail4(c, g))

def GL.small5(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail5(c, g))

def GL.small6(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail6(c, g))

def GL.small7(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail7(c, g))

def GL.small8(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail8(c, g))

def GL.small9(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail9(c, g))

def GL.small10(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail10(c, g))

def GL.small11(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail11(c, g))

def GL.small12(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail12(c, g))

def GL.small13(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail13(c, g))

def GL.small14(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail14(c, g))

def GL.small15(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail15(c, g))

def GL.small16(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail16(c, g))

def GL.small17(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail17(c, g))

def GL.small18(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail18(c, g))

def GL.small19(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail19(c, g))

def GL.small20(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail20(c, g))

def GL.small21(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail21(c, g))

def GL.small22(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail22(c, g))

def GL.small23(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail23(c, g))

def GL.small24(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail24(c, g))

def GL.small25(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail25(c, g))

def GL.small26(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail26(c, g))

def GL.small27(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail27(c, g))

def GL.small28(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail28(c, g))

def GL.small29(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail29(c, g))

def GL.small30(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail30(c, g))

def GL.small31(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail31(c, g))

def GL.small32(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail32(c, g))

def GL.small33(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail33(c, g))

def GL.small34(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail34(c, g))

def GL.small35(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail35(c, g))

def GL.small36(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail36(c, g))

def GL.small37(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail37(c, g))

def GL.small38(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail38(c, g))

def GL.small39(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail39(c, g))

def GL.small40(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail40(c, g))

def GL.small41(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail41(c, g))

def GL.small42(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail42(c, g))

def GL.small43(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail43(c, g))

def GL.small44(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail44(c, g))

def GL.small45(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail45(c, g))

def GL.small46(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail46(c, g))

def GL.small47(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail47(c, g))

def GL.small48(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail48(c, g))

def GL.small49(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail49(c, g))

def GL.small50(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail50(c, g))

def GL.small51(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail51(c, g))

def GL.small52(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail52(c, g))

def GL.small53(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail53(c, g))

def GL.small54(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail54(c, g))

def GL.small55(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail55(c, g))

def GL.small56(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail56(c, g))

def GL.small57(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail57(c, g))

def GL.small58(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail58(c, g))

def GL.small59(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail59(c, g))

def GL.small60(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail60(c, g))

def GL.small61(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail61(c, g))

def GL.small62(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail62(c, g))

def GL.small63(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail63(c, g))

def GL.small64(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail64(c, g))

def GL.small65(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail65(c, g))

def GL.small66(+c: U32, +g: U32) -> Bool:
  G.all_small(GL.tail66(c, g))

def GL.small67(+c: U32, +g: U32) -> Bool:
  G.all_small([])

# The all_small proof of each tail, from the layout check.

def GL.skip1(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small1(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_z1(c, g), 1073741824),
    GL.small1(c, g), h)

def GL.skip2(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small2(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(c, 1073741824),
    GL.small2(c, g), GL.skip1(c, g, h))

def GL.skip3(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small3(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_z2(c, g), 1073741824),
    GL.small3(c, g), GL.skip2(c, g, h))

def GL.skip4(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small4(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(c, 1073741824),
    GL.small4(c, g), GL.skip3(c, g, h))

def GL.skip5(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small5(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_cmask(c, g), 1073741824),
    GL.small5(c, g), GL.skip4(c, g, h))

def GL.skip6(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small6(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(c, 1073741824),
    GL.small6(c, g), GL.skip5(c, g, h))

def GL.skip7(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small7(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_cat(c, g), 1073741824),
    GL.small7(c, g), GL.skip6(c, g, h))

def GL.skip8(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small8(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(U32.mul(5, c), 1073741824),
    GL.small8(c, g), GL.skip7(c, g, h))

def GL.skip9(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small9(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_cdup(c, g), 1073741824),
    GL.small9(c, g), GL.skip8(c, g, h))

def GL.skip10(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small10(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(c, 1073741824),
    GL.small10(c, g), GL.skip9(c, g, h))

def GL.skip11(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small11(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_c2g(c, g), 1073741824),
    GL.small11(c, g), GL.skip10(c, g, h))

def GL.skip12(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small12(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(c, 1073741824),
    GL.small12(c, g), GL.skip11(c, g, h))

def GL.skip13(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small13(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_gmask(c, g), 1073741824),
    GL.small13(c, g), GL.skip12(c, g, h))

def GL.skip14(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small14(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(g, 1073741824),
    GL.small14(c, g), GL.skip13(c, g, h))

def GL.skip15(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small15(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_gpack(c, g), 1073741824),
    GL.small15(c, g), GL.skip14(c, g, h))

def GL.skip16(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small16(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(g, 1073741824),
    GL.small16(c, g), GL.skip15(c, g, h))

def GL.skip17(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small17(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_cpack(c, g), 1073741824),
    GL.small17(c, g), GL.skip16(c, g, h))

def GL.skip18(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small18(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(c, 1073741824),
    GL.small18(c, g), GL.skip17(c, g, h))

def GL.skip19(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small19(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_gcls(c, g), 1073741824),
    GL.small19(c, g), GL.skip18(c, g, h))

def GL.skip20(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small20(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(g, 1073741824),
    GL.small20(c, g), GL.skip19(c, g, h))

def GL.skip21(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small21(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_hh(c, g), 1073741824),
    GL.small21(c, g), GL.skip20(c, g, h))

def GL.skip22(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small22(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.hh_size(), 1073741824),
    GL.small22(c, g), GL.skip21(c, g, h))

def GL.skip23(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small23(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_cap(c, g), 1073741824),
    GL.small23(c, g), GL.skip22(c, g, h))

def GL.skip24(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small24(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.cap_size(c), 1073741824),
    GL.small24(c, g), GL.skip23(c, g, h))

def GL.skip25(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small25(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_tt(c, g), 1073741824),
    GL.small25(c, g), GL.skip24(c, g, h))

def GL.skip26(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small26(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.tt_size(c), 1073741824),
    GL.small26(c, g), GL.skip25(c, g, h))

def GL.skip27(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small27(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_sets(c, g), 1073741824),
    GL.small27(c, g), GL.skip26(c, g, h))

def GL.skip28(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small28(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(U32.mul(G.depths(), c), 1073741824),
    GL.small28(c, g), GL.skip27(c, g, h))

def GL.skip29(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small29(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_cnt(c, g), 1073741824),
    GL.small29(c, g), GL.skip28(c, g, h))

def GL.skip30(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small30(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(U32.mul(G.depths(), 256), 1073741824),
    GL.small30(c, g), GL.skip29(c, g, h))

def GL.skip31(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small31(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_off(c, g), 1073741824),
    GL.small31(c, g), GL.skip30(c, g, h))

def GL.skip32(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small32(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(U32.mul(G.depths(), 256), 1073741824),
    GL.small32(c, g), GL.skip31(c, g, h))

def GL.skip33(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small33(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_h1(c, g), 1073741824),
    GL.small33(c, g), GL.skip32(c, g, h))

def GL.skip34(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small34(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(U32.mul(G.depths(), 256), 1073741824),
    GL.small34(c, g), GL.skip33(c, g, h))

def GL.skip35(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small35(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_h2(c, g), 1073741824),
    GL.small35(c, g), GL.skip34(c, g, h))

def GL.skip36(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small36(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(U32.mul(G.depths(), 256), 1073741824),
    GL.small36(c, g), GL.skip35(c, g, h))

def GL.skip37(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small37(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_ent(c, g), 1073741824),
    GL.small37(c, g), GL.skip36(c, g, h))

def GL.skip38(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small38(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(U32.mul(G.depths(), G.entn()), 1073741824),
    GL.small38(c, g), GL.skip37(c, g, h))

def GL.skip39(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small39(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_plb(c, g), 1073741824),
    GL.small39(c, g), GL.skip38(c, g, h))

def GL.skip40(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small40(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(U32.mul(G.depths(), G.entn()), 1073741824),
    GL.small40(c, g), GL.skip39(c, g, h))

def GL.skip41(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small41(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_cmk(c, g), 1073741824),
    GL.small41(c, g), GL.skip40(c, g, h))

def GL.skip42(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small42(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(U32.mul(G.depths(), G.entn()), 1073741824),
    GL.small42(c, g), GL.skip41(c, g, h))

def GL.skip43(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small43(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_flg(c, g), 1073741824),
    GL.small43(c, g), GL.skip42(c, g, h))

def GL.skip44(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small44(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(U32.mul(G.depths(), G.entn()), 1073741824),
    GL.small44(c, g), GL.skip43(c, g, h))

def GL.skip45(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small45(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_p1t(c, g), 1073741824),
    GL.small45(c, g), GL.skip44(c, g, h))

def GL.skip46(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small46(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(U32.mul(G.depths(), U32.mul(c, 3)), 1073741824),
    GL.small46(c, g), GL.skip45(c, g, h))

def GL.skip47(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small47(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_p2t(c, g), 1073741824),
    GL.small47(c, g), GL.skip46(c, g, h))

def GL.skip48(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small48(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(U32.mul(G.depths(), U32.mul(g, 3)), 1073741824),
    GL.small48(c, g), GL.skip47(c, g, h))

def GL.skip49(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small49(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_sset(c, g), 1073741824),
    GL.small49(c, g), GL.skip48(c, g, h))

def GL.skip50(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small50(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(U32.mul(G.depths(), g), 1073741824),
    GL.small50(c, g), GL.skip49(c, g, h))

def GL.skip51(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small51(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_gset(c, g), 1073741824),
    GL.small51(c, g), GL.skip50(c, g, h))

def GL.skip52(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small52(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.gset_size(c), 1073741824),
    GL.small52(c, g), GL.skip51(c, g, h))

def GL.skip53(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small53(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_gstk(c, g), 1073741824),
    GL.small53(c, g), GL.skip52(c, g, h))

def GL.skip54(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small54(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.gstk_size(), 1073741824),
    GL.small54(c, g), GL.skip53(c, g, h))

def GL.skip55(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small55(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_qcnt(c, g), 1073741824),
    GL.small55(c, g), GL.skip54(c, g, h))

def GL.skip56(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small56(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(256, 1073741824),
    GL.small56(c, g), GL.skip55(c, g, h))

def GL.skip57(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small57(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_qgen(c, g), 1073741824),
    GL.small57(c, g), GL.skip56(c, g, h))

def GL.skip58(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small58(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(768, 1073741824),
    GL.small58(c, g), GL.skip57(c, g, h))

def GL.skip59(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small59(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_prof(c, g), 1073741824),
    GL.small59(c, g), GL.skip58(c, g, h))

def GL.skip60(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small60(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.prof_size(), 1073741824),
    GL.small60(c, g), GL.skip59(c, g, h))

def GL.skip61(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small61(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_mtab(c, g), 1073741824),
    GL.small61(c, g), GL.skip60(c, g, h))

def GL.skip62(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small62(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.mtab_size(), 1073741824),
    GL.small62(c, g), GL.skip61(c, g, h))

def GL.skip63(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small63(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_greedy(c, g), 1073741824),
    GL.small63(c, g), GL.skip62(c, g, h))

def GL.skip64(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small64(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.greedy_size(c), 1073741824),
    GL.small64(c, g), GL.skip63(c, g, h))

def GL.skip65(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small65(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.off_wit(c, g), 1073741824),
    GL.small65(c, g), GL.skip64(c, g, h))

def GL.skip66(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {GL.small66(c, g) == True{} : Bool}:
  Logic.Proof.and_true_r(U32.is_lt(G.wit_size(c), 1073741824),
    GL.small66(c, g), GL.skip65(c, g, h))

# The bound of the first occurrence of every distinct item.

def GL.off_z1_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_z1(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_z1(c, g), 1073741824),
    GL.small1(c, g), h)

def GL.c_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(c, 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(c, 1073741824),
    GL.small2(c, g), GL.skip1(c, g, h))

def GL.off_z2_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_z2(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_z2(c, g), 1073741824),
    GL.small3(c, g), GL.skip2(c, g, h))

def GL.off_cmask_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_cmask(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_cmask(c, g), 1073741824),
    GL.small5(c, g), GL.skip4(c, g, h))

def GL.off_cat_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_cat(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_cat(c, g), 1073741824),
    GL.small7(c, g), GL.skip6(c, g, h))

def GL.mul5c_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(U32.mul(5, c), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(U32.mul(5, c), 1073741824),
    GL.small8(c, g), GL.skip7(c, g, h))

def GL.off_cdup_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_cdup(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_cdup(c, g), 1073741824),
    GL.small9(c, g), GL.skip8(c, g, h))

def GL.off_c2g_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_c2g(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_c2g(c, g), 1073741824),
    GL.small11(c, g), GL.skip10(c, g, h))

def GL.off_gmask_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_gmask(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_gmask(c, g), 1073741824),
    GL.small13(c, g), GL.skip12(c, g, h))

def GL.g_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(g, 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(g, 1073741824),
    GL.small14(c, g), GL.skip13(c, g, h))

def GL.off_gpack_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_gpack(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_gpack(c, g), 1073741824),
    GL.small15(c, g), GL.skip14(c, g, h))

def GL.off_cpack_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_cpack(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_cpack(c, g), 1073741824),
    GL.small17(c, g), GL.skip16(c, g, h))

def GL.off_gcls_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_gcls(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_gcls(c, g), 1073741824),
    GL.small19(c, g), GL.skip18(c, g, h))

def GL.off_hh_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_hh(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_hh(c, g), 1073741824),
    GL.small21(c, g), GL.skip20(c, g, h))

def GL.hh_size_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.hh_size(), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.hh_size(), 1073741824),
    GL.small22(c, g), GL.skip21(c, g, h))

def GL.off_cap_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_cap(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_cap(c, g), 1073741824),
    GL.small23(c, g), GL.skip22(c, g, h))

def GL.cap_size_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.cap_size(c), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.cap_size(c), 1073741824),
    GL.small24(c, g), GL.skip23(c, g, h))

def GL.off_tt_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_tt(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_tt(c, g), 1073741824),
    GL.small25(c, g), GL.skip24(c, g, h))

def GL.tt_size_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.tt_size(c), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.tt_size(c), 1073741824),
    GL.small26(c, g), GL.skip25(c, g, h))

def GL.off_sets_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_sets(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_sets(c, g), 1073741824),
    GL.small27(c, g), GL.skip26(c, g, h))

def GL.depths_c_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(U32.mul(G.depths(), c), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(U32.mul(G.depths(), c), 1073741824),
    GL.small28(c, g), GL.skip27(c, g, h))

def GL.off_cnt_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_cnt(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_cnt(c, g), 1073741824),
    GL.small29(c, g), GL.skip28(c, g, h))

def GL.depths_256_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(U32.mul(G.depths(), 256), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(U32.mul(G.depths(), 256), 1073741824),
    GL.small30(c, g), GL.skip29(c, g, h))

def GL.off_off_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_off(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_off(c, g), 1073741824),
    GL.small31(c, g), GL.skip30(c, g, h))

def GL.off_h1_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_h1(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_h1(c, g), 1073741824),
    GL.small33(c, g), GL.skip32(c, g, h))

def GL.off_h2_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_h2(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_h2(c, g), 1073741824),
    GL.small35(c, g), GL.skip34(c, g, h))

def GL.off_ent_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_ent(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_ent(c, g), 1073741824),
    GL.small37(c, g), GL.skip36(c, g, h))

def GL.depths_entn_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(U32.mul(G.depths(), G.entn()), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(U32.mul(G.depths(), G.entn()), 1073741824),
    GL.small38(c, g), GL.skip37(c, g, h))

def GL.off_plb_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_plb(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_plb(c, g), 1073741824),
    GL.small39(c, g), GL.skip38(c, g, h))

def GL.off_cmk_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_cmk(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_cmk(c, g), 1073741824),
    GL.small41(c, g), GL.skip40(c, g, h))

def GL.off_flg_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_flg(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_flg(c, g), 1073741824),
    GL.small43(c, g), GL.skip42(c, g, h))

def GL.off_p1t_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_p1t(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_p1t(c, g), 1073741824),
    GL.small45(c, g), GL.skip44(c, g, h))

def GL.depths_c3_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(U32.mul(G.depths(), U32.mul(c, 3)), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(U32.mul(G.depths(), U32.mul(c, 3)), 1073741824),
    GL.small46(c, g), GL.skip45(c, g, h))

def GL.off_p2t_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_p2t(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_p2t(c, g), 1073741824),
    GL.small47(c, g), GL.skip46(c, g, h))

def GL.depths_g3_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(U32.mul(G.depths(), U32.mul(g, 3)), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(U32.mul(G.depths(), U32.mul(g, 3)), 1073741824),
    GL.small48(c, g), GL.skip47(c, g, h))

def GL.off_sset_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_sset(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_sset(c, g), 1073741824),
    GL.small49(c, g), GL.skip48(c, g, h))

def GL.depths_g_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(U32.mul(G.depths(), g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(U32.mul(G.depths(), g), 1073741824),
    GL.small50(c, g), GL.skip49(c, g, h))

def GL.off_gset_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_gset(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_gset(c, g), 1073741824),
    GL.small51(c, g), GL.skip50(c, g, h))

def GL.gset_size_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.gset_size(c), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.gset_size(c), 1073741824),
    GL.small52(c, g), GL.skip51(c, g, h))

def GL.off_gstk_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_gstk(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_gstk(c, g), 1073741824),
    GL.small53(c, g), GL.skip52(c, g, h))

def GL.gstk_size_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.gstk_size(), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.gstk_size(), 1073741824),
    GL.small54(c, g), GL.skip53(c, g, h))

def GL.off_qcnt_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_qcnt(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_qcnt(c, g), 1073741824),
    GL.small55(c, g), GL.skip54(c, g, h))

def GL.k256_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(256, 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(256, 1073741824),
    GL.small56(c, g), GL.skip55(c, g, h))

def GL.off_qgen_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_qgen(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_qgen(c, g), 1073741824),
    GL.small57(c, g), GL.skip56(c, g, h))

def GL.k768_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(768, 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(768, 1073741824),
    GL.small58(c, g), GL.skip57(c, g, h))

def GL.off_prof_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_prof(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_prof(c, g), 1073741824),
    GL.small59(c, g), GL.skip58(c, g, h))

def GL.prof_size_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.prof_size(), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.prof_size(), 1073741824),
    GL.small60(c, g), GL.skip59(c, g, h))

def GL.off_mtab_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_mtab(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_mtab(c, g), 1073741824),
    GL.small61(c, g), GL.skip60(c, g, h))

def GL.mtab_size_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.mtab_size(), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.mtab_size(), 1073741824),
    GL.small62(c, g), GL.skip61(c, g, h))

def GL.off_greedy_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_greedy(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_greedy(c, g), 1073741824),
    GL.small63(c, g), GL.skip62(c, g, h))

def GL.greedy_size_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.greedy_size(c), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.greedy_size(c), 1073741824),
    GL.small64(c, g), GL.skip63(c, g, h))

def GL.off_wit_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.off_wit(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.off_wit(c, g), 1073741824),
    GL.small65(c, g), GL.skip64(c, g, h))

def GL.wit_size_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.wit_size(c), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.wit_size(c), 1073741824),
    GL.small66(c, g), GL.skip65(c, g, h))

def GL.total_size_lt(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.is_lt(G.total_size(c, g), 1073741824) == True{} : Bool}:
  Logic.Proof.and_true_l(U32.is_lt(G.total_size(c, g), 1073741824),
    GL.small67(c, g), GL.skip66(c, g, h))
# ---------------------------------------------------------------------------
# Lifting the bounds to arithmetic
# ---------------------------------------------------------------------------

# `is_lt` is transitive on U32.
def GL.lt_lt_trans(+a: U32, +b: U32, +c: U32,
    hab: {U32.is_lt(a, b) == True{} : Bool},
    hbc: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  +nab : {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)),
      U32.is_lt(a, b), True{},
      Equal.sym(Bool, U32.is_lt(a, b),
        Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_lt_nat(a, b)),
      hab)
  +nbc : {Nat.is_lt(U32.to_nat(b), U32.to_nat(c)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), U32.to_nat(c)),
      U32.is_lt(b, c), True{},
      Equal.sym(Bool, U32.is_lt(b, c),
        Nat.is_lt(U32.to_nat(b), U32.to_nat(c)), FU.FU.u32_is_lt_nat(b, c)),
      hbc)
  +nac : {Nat.is_lt(U32.to_nat(a), U32.to_nat(c)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
      nab, NatProof.Nat.is_le_of_lt(U32.to_nat(b), U32.to_nat(c), nbc))
  Equal.trans(Bool, U32.is_lt(a, c),
    Nat.is_lt(U32.to_nat(a), U32.to_nat(c)), True{},
    FU.FU.u32_is_lt_nat(a, c), nac)

# `is_lt` and `is_le` are transitive on U32.
def GL.lt_le_trans(+a: U32, +b: U32, +c: U32,
    hab: {U32.is_lt(a, b) == True{} : Bool},
    hbc: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  +nab : {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)),
      U32.is_lt(a, b), True{},
      Equal.sym(Bool, U32.is_lt(a, b),
        Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), FU.FU.u32_is_lt_nat(a, b)),
      hab)
  +nbc : {Nat.is_le(U32.to_nat(b), U32.to_nat(c)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(U32.to_nat(b), U32.to_nat(c)),
      U32.is_le(b, c), True{},
      Equal.sym(Bool, U32.is_le(b, c),
        Nat.is_le(U32.to_nat(b), U32.to_nat(c)), FU.FU.u32_is_le_nat(b, c)),
      hbc)
  +nac : {Nat.is_lt(U32.to_nat(a), U32.to_nat(c)) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
      nab, nbc)
  Equal.trans(Bool, U32.is_lt(a, c),
    Nat.is_lt(U32.to_nat(a), U32.to_nat(c)), True{},
    FU.FU.u32_is_lt_nat(a, c), nac)

# Below 2^30 is below 2^31, the bound `FU.u32_add_nat` needs.
def GL.lt31_of_lt30(+x: U32,
    h: {U32.is_lt(x, 1073741824) == True{} : Bool}) ->
  {U32.is_lt(x, 2147483648) == True{} : Bool}:
  GL.lt_le_trans(x, 1073741824, 2147483648, h, {==})

# U32 addition of two values below 2^30 is Nat addition.
def GL.add_nat(+a: U32, +b: U32,
    ha: {U32.is_lt(a, 1073741824) == True{} : Bool},
    hb: {U32.is_lt(b, 1073741824) == True{} : Bool}) ->
  {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  FU.FU.u32_add_nat(a, b, GL.lt31_of_lt30(a, ha), GL.lt31_of_lt30(b, hb))

# Both bounds of one region from one consumption of the layout check.
def GL.pair_head(+a: Bool, +b: Bool, +c: Bool,
    p: {a == True{} : Bool} & {Bool.and(b, c) == True{} : Bool}) ->
  {a == True{} : Bool} & {b == True{} : Bool}:
  (ha, hbc) = p
  split : {b == True{} : Bool} & {c == True{} : Bool} =
    Logic.Proof.and_split(b, c, hbc)
  (ha, Arr.Arr.fst({b == True{} : Bool}, {c == True{} : Bool}, split))

# Addition of the two bounded operands of one region.
def GL.add_two(+a: U32, +b: U32,
    p: {U32.is_lt(a, 1073741824) == True{} : Bool}
       & {U32.is_lt(b, 1073741824) == True{} : Bool}) ->
  {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  (ha, hb) = p
  GL.add_nat(a, b, ha, hb)
# ---------------------------------------------------------------------------
# Exact offsets
# ---------------------------------------------------------------------------

# For every region the next offset is the Nat sum of this offset and this
# region's size. `GL.pair_head` reads both bounds from one layout check.

def GL.off_z1_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_z2(c, g))
   == Nat.add(U32.to_nat(G.off_z1(c, g)), U32.to_nat(c)) : Nat}:
  +eq : {U32.to_nat(G.off_z2(c, g))
          == U32.to_nat(U32.add(G.off_z1(c, g), c)) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_z2(c, g)),
    U32.to_nat(U32.add(G.off_z1(c, g), c)),
    Nat.add(U32.to_nat(G.off_z1(c, g)), U32.to_nat(c)), eq,
    GL.add_two(G.off_z1(c, g), c,
      GL.pair_head(U32.is_lt(G.off_z1(c, g), 1073741824),
        U32.is_lt(c, 1073741824),
        GL.small2(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_z1(c, g), 1073741824),
          GL.small1(c, g), h))))

def GL.off_z2_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_cmask(c, g))
   == Nat.add(U32.to_nat(G.off_z2(c, g)), U32.to_nat(c)) : Nat}:
  +eq : {U32.to_nat(G.off_cmask(c, g))
          == U32.to_nat(U32.add(G.off_z2(c, g), c)) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_cmask(c, g)),
    U32.to_nat(U32.add(G.off_z2(c, g), c)),
    Nat.add(U32.to_nat(G.off_z2(c, g)), U32.to_nat(c)), eq,
    GL.add_two(G.off_z2(c, g), c,
      GL.pair_head(U32.is_lt(G.off_z2(c, g), 1073741824),
        U32.is_lt(c, 1073741824),
        GL.small4(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_z2(c, g), 1073741824),
          GL.small3(c, g), GL.skip2(c, g, h)))))

def GL.off_cmask_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_cat(c, g))
   == Nat.add(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(c)) : Nat}:
  +eq : {U32.to_nat(G.off_cat(c, g))
          == U32.to_nat(U32.add(G.off_cmask(c, g), c)) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_cat(c, g)),
    U32.to_nat(U32.add(G.off_cmask(c, g), c)),
    Nat.add(U32.to_nat(G.off_cmask(c, g)), U32.to_nat(c)), eq,
    GL.add_two(G.off_cmask(c, g), c,
      GL.pair_head(U32.is_lt(G.off_cmask(c, g), 1073741824),
        U32.is_lt(c, 1073741824),
        GL.small6(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_cmask(c, g), 1073741824),
          GL.small5(c, g), GL.skip4(c, g, h)))))

def GL.off_cat_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_cdup(c, g))
   == Nat.add(U32.to_nat(G.off_cat(c, g)), U32.to_nat(U32.mul(5, c))) : Nat}:
  +eq : {U32.to_nat(G.off_cdup(c, g))
          == U32.to_nat(U32.add(G.off_cat(c, g), U32.mul(5, c))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_cdup(c, g)),
    U32.to_nat(U32.add(G.off_cat(c, g), U32.mul(5, c))),
    Nat.add(U32.to_nat(G.off_cat(c, g)), U32.to_nat(U32.mul(5, c))), eq,
    GL.add_two(G.off_cat(c, g), U32.mul(5, c),
      GL.pair_head(U32.is_lt(G.off_cat(c, g), 1073741824),
        U32.is_lt(U32.mul(5, c), 1073741824),
        GL.small8(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_cat(c, g), 1073741824),
          GL.small7(c, g), GL.skip6(c, g, h)))))

def GL.off_cdup_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_c2g(c, g))
   == Nat.add(U32.to_nat(G.off_cdup(c, g)), U32.to_nat(c)) : Nat}:
  +eq : {U32.to_nat(G.off_c2g(c, g))
          == U32.to_nat(U32.add(G.off_cdup(c, g), c)) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_c2g(c, g)),
    U32.to_nat(U32.add(G.off_cdup(c, g), c)),
    Nat.add(U32.to_nat(G.off_cdup(c, g)), U32.to_nat(c)), eq,
    GL.add_two(G.off_cdup(c, g), c,
      GL.pair_head(U32.is_lt(G.off_cdup(c, g), 1073741824),
        U32.is_lt(c, 1073741824),
        GL.small10(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_cdup(c, g), 1073741824),
          GL.small9(c, g), GL.skip8(c, g, h)))))

def GL.off_c2g_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_gmask(c, g))
   == Nat.add(U32.to_nat(G.off_c2g(c, g)), U32.to_nat(c)) : Nat}:
  +eq : {U32.to_nat(G.off_gmask(c, g))
          == U32.to_nat(U32.add(G.off_c2g(c, g), c)) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_gmask(c, g)),
    U32.to_nat(U32.add(G.off_c2g(c, g), c)),
    Nat.add(U32.to_nat(G.off_c2g(c, g)), U32.to_nat(c)), eq,
    GL.add_two(G.off_c2g(c, g), c,
      GL.pair_head(U32.is_lt(G.off_c2g(c, g), 1073741824),
        U32.is_lt(c, 1073741824),
        GL.small12(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_c2g(c, g), 1073741824),
          GL.small11(c, g), GL.skip10(c, g, h)))))

def GL.off_gmask_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_gpack(c, g))
   == Nat.add(U32.to_nat(G.off_gmask(c, g)), U32.to_nat(g)) : Nat}:
  +eq : {U32.to_nat(G.off_gpack(c, g))
          == U32.to_nat(U32.add(G.off_gmask(c, g), g)) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_gpack(c, g)),
    U32.to_nat(U32.add(G.off_gmask(c, g), g)),
    Nat.add(U32.to_nat(G.off_gmask(c, g)), U32.to_nat(g)), eq,
    GL.add_two(G.off_gmask(c, g), g,
      GL.pair_head(U32.is_lt(G.off_gmask(c, g), 1073741824),
        U32.is_lt(g, 1073741824),
        GL.small14(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_gmask(c, g), 1073741824),
          GL.small13(c, g), GL.skip12(c, g, h)))))

def GL.off_gpack_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_cpack(c, g))
   == Nat.add(U32.to_nat(G.off_gpack(c, g)), U32.to_nat(g)) : Nat}:
  +eq : {U32.to_nat(G.off_cpack(c, g))
          == U32.to_nat(U32.add(G.off_gpack(c, g), g)) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_cpack(c, g)),
    U32.to_nat(U32.add(G.off_gpack(c, g), g)),
    Nat.add(U32.to_nat(G.off_gpack(c, g)), U32.to_nat(g)), eq,
    GL.add_two(G.off_gpack(c, g), g,
      GL.pair_head(U32.is_lt(G.off_gpack(c, g), 1073741824),
        U32.is_lt(g, 1073741824),
        GL.small16(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_gpack(c, g), 1073741824),
          GL.small15(c, g), GL.skip14(c, g, h)))))

def GL.off_cpack_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_gcls(c, g))
   == Nat.add(U32.to_nat(G.off_cpack(c, g)), U32.to_nat(c)) : Nat}:
  +eq : {U32.to_nat(G.off_gcls(c, g))
          == U32.to_nat(U32.add(G.off_cpack(c, g), c)) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_gcls(c, g)),
    U32.to_nat(U32.add(G.off_cpack(c, g), c)),
    Nat.add(U32.to_nat(G.off_cpack(c, g)), U32.to_nat(c)), eq,
    GL.add_two(G.off_cpack(c, g), c,
      GL.pair_head(U32.is_lt(G.off_cpack(c, g), 1073741824),
        U32.is_lt(c, 1073741824),
        GL.small18(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_cpack(c, g), 1073741824),
          GL.small17(c, g), GL.skip16(c, g, h)))))

def GL.off_gcls_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_hh(c, g))
   == Nat.add(U32.to_nat(G.off_gcls(c, g)), U32.to_nat(g)) : Nat}:
  +eq : {U32.to_nat(G.off_hh(c, g))
          == U32.to_nat(U32.add(G.off_gcls(c, g), g)) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_hh(c, g)),
    U32.to_nat(U32.add(G.off_gcls(c, g), g)),
    Nat.add(U32.to_nat(G.off_gcls(c, g)), U32.to_nat(g)), eq,
    GL.add_two(G.off_gcls(c, g), g,
      GL.pair_head(U32.is_lt(G.off_gcls(c, g), 1073741824),
        U32.is_lt(g, 1073741824),
        GL.small20(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_gcls(c, g), 1073741824),
          GL.small19(c, g), GL.skip18(c, g, h)))))

def GL.off_hh_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_cap(c, g))
   == Nat.add(U32.to_nat(G.off_hh(c, g)), U32.to_nat(G.hh_size())) : Nat}:
  +eq : {U32.to_nat(G.off_cap(c, g))
          == U32.to_nat(U32.add(G.off_hh(c, g), G.hh_size())) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_cap(c, g)),
    U32.to_nat(U32.add(G.off_hh(c, g), G.hh_size())),
    Nat.add(U32.to_nat(G.off_hh(c, g)), U32.to_nat(G.hh_size())), eq,
    GL.add_two(G.off_hh(c, g), G.hh_size(),
      GL.pair_head(U32.is_lt(G.off_hh(c, g), 1073741824),
        U32.is_lt(G.hh_size(), 1073741824),
        GL.small22(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_hh(c, g), 1073741824),
          GL.small21(c, g), GL.skip20(c, g, h)))))

def GL.off_cap_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_tt(c, g))
   == Nat.add(U32.to_nat(G.off_cap(c, g)), U32.to_nat(G.cap_size(c))) : Nat}:
  +eq : {U32.to_nat(G.off_tt(c, g))
          == U32.to_nat(U32.add(G.off_cap(c, g), G.cap_size(c))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_tt(c, g)),
    U32.to_nat(U32.add(G.off_cap(c, g), G.cap_size(c))),
    Nat.add(U32.to_nat(G.off_cap(c, g)), U32.to_nat(G.cap_size(c))), eq,
    GL.add_two(G.off_cap(c, g), G.cap_size(c),
      GL.pair_head(U32.is_lt(G.off_cap(c, g), 1073741824),
        U32.is_lt(G.cap_size(c), 1073741824),
        GL.small24(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_cap(c, g), 1073741824),
          GL.small23(c, g), GL.skip22(c, g, h)))))

def GL.off_tt_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_sets(c, g))
   == Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))) : Nat}:
  +eq : {U32.to_nat(G.off_sets(c, g))
          == U32.to_nat(U32.add(G.off_tt(c, g), G.tt_size(c))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_sets(c, g)),
    U32.to_nat(U32.add(G.off_tt(c, g), G.tt_size(c))),
    Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), eq,
    GL.add_two(G.off_tt(c, g), G.tt_size(c),
      GL.pair_head(U32.is_lt(G.off_tt(c, g), 1073741824),
        U32.is_lt(G.tt_size(c), 1073741824),
        GL.small26(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_tt(c, g), 1073741824),
          GL.small25(c, g), GL.skip24(c, g, h)))))

def GL.off_sets_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_cnt(c, g))
   == Nat.add(U32.to_nat(G.off_sets(c, g)), U32.to_nat(U32.mul(G.depths(), c))) : Nat}:
  +eq : {U32.to_nat(G.off_cnt(c, g))
          == U32.to_nat(U32.add(G.off_sets(c, g), U32.mul(G.depths(), c))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_cnt(c, g)),
    U32.to_nat(U32.add(G.off_sets(c, g), U32.mul(G.depths(), c))),
    Nat.add(U32.to_nat(G.off_sets(c, g)), U32.to_nat(U32.mul(G.depths(), c))), eq,
    GL.add_two(G.off_sets(c, g), U32.mul(G.depths(), c),
      GL.pair_head(U32.is_lt(G.off_sets(c, g), 1073741824),
        U32.is_lt(U32.mul(G.depths(), c), 1073741824),
        GL.small28(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_sets(c, g), 1073741824),
          GL.small27(c, g), GL.skip26(c, g, h)))))

def GL.off_cnt_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_off(c, g))
   == Nat.add(U32.to_nat(G.off_cnt(c, g)), U32.to_nat(U32.mul(G.depths(), 256))) : Nat}:
  +eq : {U32.to_nat(G.off_off(c, g))
          == U32.to_nat(U32.add(G.off_cnt(c, g), U32.mul(G.depths(), 256))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_off(c, g)),
    U32.to_nat(U32.add(G.off_cnt(c, g), U32.mul(G.depths(), 256))),
    Nat.add(U32.to_nat(G.off_cnt(c, g)), U32.to_nat(U32.mul(G.depths(), 256))), eq,
    GL.add_two(G.off_cnt(c, g), U32.mul(G.depths(), 256),
      GL.pair_head(U32.is_lt(G.off_cnt(c, g), 1073741824),
        U32.is_lt(U32.mul(G.depths(), 256), 1073741824),
        GL.small30(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_cnt(c, g), 1073741824),
          GL.small29(c, g), GL.skip28(c, g, h)))))

def GL.off_off_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_h1(c, g))
   == Nat.add(U32.to_nat(G.off_off(c, g)), U32.to_nat(U32.mul(G.depths(), 256))) : Nat}:
  +eq : {U32.to_nat(G.off_h1(c, g))
          == U32.to_nat(U32.add(G.off_off(c, g), U32.mul(G.depths(), 256))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_h1(c, g)),
    U32.to_nat(U32.add(G.off_off(c, g), U32.mul(G.depths(), 256))),
    Nat.add(U32.to_nat(G.off_off(c, g)), U32.to_nat(U32.mul(G.depths(), 256))), eq,
    GL.add_two(G.off_off(c, g), U32.mul(G.depths(), 256),
      GL.pair_head(U32.is_lt(G.off_off(c, g), 1073741824),
        U32.is_lt(U32.mul(G.depths(), 256), 1073741824),
        GL.small32(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_off(c, g), 1073741824),
          GL.small31(c, g), GL.skip30(c, g, h)))))

def GL.off_h1_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_h2(c, g))
   == Nat.add(U32.to_nat(G.off_h1(c, g)), U32.to_nat(U32.mul(G.depths(), 256))) : Nat}:
  +eq : {U32.to_nat(G.off_h2(c, g))
          == U32.to_nat(U32.add(G.off_h1(c, g), U32.mul(G.depths(), 256))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_h2(c, g)),
    U32.to_nat(U32.add(G.off_h1(c, g), U32.mul(G.depths(), 256))),
    Nat.add(U32.to_nat(G.off_h1(c, g)), U32.to_nat(U32.mul(G.depths(), 256))), eq,
    GL.add_two(G.off_h1(c, g), U32.mul(G.depths(), 256),
      GL.pair_head(U32.is_lt(G.off_h1(c, g), 1073741824),
        U32.is_lt(U32.mul(G.depths(), 256), 1073741824),
        GL.small34(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_h1(c, g), 1073741824),
          GL.small33(c, g), GL.skip32(c, g, h)))))

def GL.off_h2_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_ent(c, g))
   == Nat.add(U32.to_nat(G.off_h2(c, g)), U32.to_nat(U32.mul(G.depths(), 256))) : Nat}:
  +eq : {U32.to_nat(G.off_ent(c, g))
          == U32.to_nat(U32.add(G.off_h2(c, g), U32.mul(G.depths(), 256))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_ent(c, g)),
    U32.to_nat(U32.add(G.off_h2(c, g), U32.mul(G.depths(), 256))),
    Nat.add(U32.to_nat(G.off_h2(c, g)), U32.to_nat(U32.mul(G.depths(), 256))), eq,
    GL.add_two(G.off_h2(c, g), U32.mul(G.depths(), 256),
      GL.pair_head(U32.is_lt(G.off_h2(c, g), 1073741824),
        U32.is_lt(U32.mul(G.depths(), 256), 1073741824),
        GL.small36(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_h2(c, g), 1073741824),
          GL.small35(c, g), GL.skip34(c, g, h)))))

def GL.off_ent_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_plb(c, g))
   == Nat.add(U32.to_nat(G.off_ent(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))) : Nat}:
  +eq : {U32.to_nat(G.off_plb(c, g))
          == U32.to_nat(U32.add(G.off_ent(c, g), U32.mul(G.depths(), G.entn()))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_plb(c, g)),
    U32.to_nat(U32.add(G.off_ent(c, g), U32.mul(G.depths(), G.entn()))),
    Nat.add(U32.to_nat(G.off_ent(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))), eq,
    GL.add_two(G.off_ent(c, g), U32.mul(G.depths(), G.entn()),
      GL.pair_head(U32.is_lt(G.off_ent(c, g), 1073741824),
        U32.is_lt(U32.mul(G.depths(), G.entn()), 1073741824),
        GL.small38(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_ent(c, g), 1073741824),
          GL.small37(c, g), GL.skip36(c, g, h)))))

def GL.off_plb_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_cmk(c, g))
   == Nat.add(U32.to_nat(G.off_plb(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))) : Nat}:
  +eq : {U32.to_nat(G.off_cmk(c, g))
          == U32.to_nat(U32.add(G.off_plb(c, g), U32.mul(G.depths(), G.entn()))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_cmk(c, g)),
    U32.to_nat(U32.add(G.off_plb(c, g), U32.mul(G.depths(), G.entn()))),
    Nat.add(U32.to_nat(G.off_plb(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))), eq,
    GL.add_two(G.off_plb(c, g), U32.mul(G.depths(), G.entn()),
      GL.pair_head(U32.is_lt(G.off_plb(c, g), 1073741824),
        U32.is_lt(U32.mul(G.depths(), G.entn()), 1073741824),
        GL.small40(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_plb(c, g), 1073741824),
          GL.small39(c, g), GL.skip38(c, g, h)))))

def GL.off_cmk_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_flg(c, g))
   == Nat.add(U32.to_nat(G.off_cmk(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))) : Nat}:
  +eq : {U32.to_nat(G.off_flg(c, g))
          == U32.to_nat(U32.add(G.off_cmk(c, g), U32.mul(G.depths(), G.entn()))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_flg(c, g)),
    U32.to_nat(U32.add(G.off_cmk(c, g), U32.mul(G.depths(), G.entn()))),
    Nat.add(U32.to_nat(G.off_cmk(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))), eq,
    GL.add_two(G.off_cmk(c, g), U32.mul(G.depths(), G.entn()),
      GL.pair_head(U32.is_lt(G.off_cmk(c, g), 1073741824),
        U32.is_lt(U32.mul(G.depths(), G.entn()), 1073741824),
        GL.small42(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_cmk(c, g), 1073741824),
          GL.small41(c, g), GL.skip40(c, g, h)))))

def GL.off_flg_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_p1t(c, g))
   == Nat.add(U32.to_nat(G.off_flg(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))) : Nat}:
  +eq : {U32.to_nat(G.off_p1t(c, g))
          == U32.to_nat(U32.add(G.off_flg(c, g), U32.mul(G.depths(), G.entn()))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_p1t(c, g)),
    U32.to_nat(U32.add(G.off_flg(c, g), U32.mul(G.depths(), G.entn()))),
    Nat.add(U32.to_nat(G.off_flg(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))), eq,
    GL.add_two(G.off_flg(c, g), U32.mul(G.depths(), G.entn()),
      GL.pair_head(U32.is_lt(G.off_flg(c, g), 1073741824),
        U32.is_lt(U32.mul(G.depths(), G.entn()), 1073741824),
        GL.small44(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_flg(c, g), 1073741824),
          GL.small43(c, g), GL.skip42(c, g, h)))))

def GL.off_p1t_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_p2t(c, g))
   == Nat.add(U32.to_nat(G.off_p1t(c, g)), U32.to_nat(U32.mul(G.depths(), U32.mul(c, 3)))) : Nat}:
  +eq : {U32.to_nat(G.off_p2t(c, g))
          == U32.to_nat(U32.add(G.off_p1t(c, g), U32.mul(G.depths(), U32.mul(c, 3)))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_p2t(c, g)),
    U32.to_nat(U32.add(G.off_p1t(c, g), U32.mul(G.depths(), U32.mul(c, 3)))),
    Nat.add(U32.to_nat(G.off_p1t(c, g)), U32.to_nat(U32.mul(G.depths(), U32.mul(c, 3)))), eq,
    GL.add_two(G.off_p1t(c, g), U32.mul(G.depths(), U32.mul(c, 3)),
      GL.pair_head(U32.is_lt(G.off_p1t(c, g), 1073741824),
        U32.is_lt(U32.mul(G.depths(), U32.mul(c, 3)), 1073741824),
        GL.small46(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_p1t(c, g), 1073741824),
          GL.small45(c, g), GL.skip44(c, g, h)))))

def GL.off_p2t_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_sset(c, g))
   == Nat.add(U32.to_nat(G.off_p2t(c, g)), U32.to_nat(U32.mul(G.depths(), U32.mul(g, 3)))) : Nat}:
  +eq : {U32.to_nat(G.off_sset(c, g))
          == U32.to_nat(U32.add(G.off_p2t(c, g), U32.mul(G.depths(), U32.mul(g, 3)))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_sset(c, g)),
    U32.to_nat(U32.add(G.off_p2t(c, g), U32.mul(G.depths(), U32.mul(g, 3)))),
    Nat.add(U32.to_nat(G.off_p2t(c, g)), U32.to_nat(U32.mul(G.depths(), U32.mul(g, 3)))), eq,
    GL.add_two(G.off_p2t(c, g), U32.mul(G.depths(), U32.mul(g, 3)),
      GL.pair_head(U32.is_lt(G.off_p2t(c, g), 1073741824),
        U32.is_lt(U32.mul(G.depths(), U32.mul(g, 3)), 1073741824),
        GL.small48(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_p2t(c, g), 1073741824),
          GL.small47(c, g), GL.skip46(c, g, h)))))

def GL.off_sset_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_gset(c, g))
   == Nat.add(U32.to_nat(G.off_sset(c, g)), U32.to_nat(U32.mul(G.depths(), g))) : Nat}:
  +eq : {U32.to_nat(G.off_gset(c, g))
          == U32.to_nat(U32.add(G.off_sset(c, g), U32.mul(G.depths(), g))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_gset(c, g)),
    U32.to_nat(U32.add(G.off_sset(c, g), U32.mul(G.depths(), g))),
    Nat.add(U32.to_nat(G.off_sset(c, g)), U32.to_nat(U32.mul(G.depths(), g))), eq,
    GL.add_two(G.off_sset(c, g), U32.mul(G.depths(), g),
      GL.pair_head(U32.is_lt(G.off_sset(c, g), 1073741824),
        U32.is_lt(U32.mul(G.depths(), g), 1073741824),
        GL.small50(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_sset(c, g), 1073741824),
          GL.small49(c, g), GL.skip48(c, g, h)))))

def GL.off_gset_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_gstk(c, g))
   == Nat.add(U32.to_nat(G.off_gset(c, g)), U32.to_nat(G.gset_size(c))) : Nat}:
  +eq : {U32.to_nat(G.off_gstk(c, g))
          == U32.to_nat(U32.add(G.off_gset(c, g), G.gset_size(c))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_gstk(c, g)),
    U32.to_nat(U32.add(G.off_gset(c, g), G.gset_size(c))),
    Nat.add(U32.to_nat(G.off_gset(c, g)), U32.to_nat(G.gset_size(c))), eq,
    GL.add_two(G.off_gset(c, g), G.gset_size(c),
      GL.pair_head(U32.is_lt(G.off_gset(c, g), 1073741824),
        U32.is_lt(G.gset_size(c), 1073741824),
        GL.small52(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_gset(c, g), 1073741824),
          GL.small51(c, g), GL.skip50(c, g, h)))))

def GL.off_gstk_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_qcnt(c, g))
   == Nat.add(U32.to_nat(G.off_gstk(c, g)), U32.to_nat(G.gstk_size())) : Nat}:
  +eq : {U32.to_nat(G.off_qcnt(c, g))
          == U32.to_nat(U32.add(G.off_gstk(c, g), G.gstk_size())) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_qcnt(c, g)),
    U32.to_nat(U32.add(G.off_gstk(c, g), G.gstk_size())),
    Nat.add(U32.to_nat(G.off_gstk(c, g)), U32.to_nat(G.gstk_size())), eq,
    GL.add_two(G.off_gstk(c, g), G.gstk_size(),
      GL.pair_head(U32.is_lt(G.off_gstk(c, g), 1073741824),
        U32.is_lt(G.gstk_size(), 1073741824),
        GL.small54(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_gstk(c, g), 1073741824),
          GL.small53(c, g), GL.skip52(c, g, h)))))

def GL.off_qcnt_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_qgen(c, g))
   == Nat.add(U32.to_nat(G.off_qcnt(c, g)), U32.to_nat(256)) : Nat}:
  +eq : {U32.to_nat(G.off_qgen(c, g))
          == U32.to_nat(U32.add(G.off_qcnt(c, g), 256)) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_qgen(c, g)),
    U32.to_nat(U32.add(G.off_qcnt(c, g), 256)),
    Nat.add(U32.to_nat(G.off_qcnt(c, g)), U32.to_nat(256)), eq,
    GL.add_two(G.off_qcnt(c, g), 256,
      GL.pair_head(U32.is_lt(G.off_qcnt(c, g), 1073741824),
        U32.is_lt(256, 1073741824),
        GL.small56(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_qcnt(c, g), 1073741824),
          GL.small55(c, g), GL.skip54(c, g, h)))))

def GL.off_qgen_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_prof(c, g))
   == Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)) : Nat}:
  +eq : {U32.to_nat(G.off_prof(c, g))
          == U32.to_nat(U32.add(G.off_qgen(c, g), 768)) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_prof(c, g)),
    U32.to_nat(U32.add(G.off_qgen(c, g), 768)),
    Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)), eq,
    GL.add_two(G.off_qgen(c, g), 768,
      GL.pair_head(U32.is_lt(G.off_qgen(c, g), 1073741824),
        U32.is_lt(768, 1073741824),
        GL.small58(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_qgen(c, g), 1073741824),
          GL.small57(c, g), GL.skip56(c, g, h)))))

def GL.off_prof_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_mtab(c, g))
   == Nat.add(U32.to_nat(G.off_prof(c, g)), U32.to_nat(G.prof_size())) : Nat}:
  +eq : {U32.to_nat(G.off_mtab(c, g))
          == U32.to_nat(U32.add(G.off_prof(c, g), G.prof_size())) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_mtab(c, g)),
    U32.to_nat(U32.add(G.off_prof(c, g), G.prof_size())),
    Nat.add(U32.to_nat(G.off_prof(c, g)), U32.to_nat(G.prof_size())), eq,
    GL.add_two(G.off_prof(c, g), G.prof_size(),
      GL.pair_head(U32.is_lt(G.off_prof(c, g), 1073741824),
        U32.is_lt(G.prof_size(), 1073741824),
        GL.small60(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_prof(c, g), 1073741824),
          GL.small59(c, g), GL.skip58(c, g, h)))))

def GL.off_mtab_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_greedy(c, g))
   == Nat.add(U32.to_nat(G.off_mtab(c, g)), U32.to_nat(G.mtab_size())) : Nat}:
  +eq : {U32.to_nat(G.off_greedy(c, g))
          == U32.to_nat(U32.add(G.off_mtab(c, g), G.mtab_size())) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_greedy(c, g)),
    U32.to_nat(U32.add(G.off_mtab(c, g), G.mtab_size())),
    Nat.add(U32.to_nat(G.off_mtab(c, g)), U32.to_nat(G.mtab_size())), eq,
    GL.add_two(G.off_mtab(c, g), G.mtab_size(),
      GL.pair_head(U32.is_lt(G.off_mtab(c, g), 1073741824),
        U32.is_lt(G.mtab_size(), 1073741824),
        GL.small62(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_mtab(c, g), 1073741824),
          GL.small61(c, g), GL.skip60(c, g, h)))))

def GL.off_greedy_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.off_wit(c, g))
   == Nat.add(U32.to_nat(G.off_greedy(c, g)), U32.to_nat(G.greedy_size(c))) : Nat}:
  +eq : {U32.to_nat(G.off_wit(c, g))
          == U32.to_nat(U32.add(G.off_greedy(c, g), G.greedy_size(c))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.off_wit(c, g)),
    U32.to_nat(U32.add(G.off_greedy(c, g), G.greedy_size(c))),
    Nat.add(U32.to_nat(G.off_greedy(c, g)), U32.to_nat(G.greedy_size(c))), eq,
    GL.add_two(G.off_greedy(c, g), G.greedy_size(c),
      GL.pair_head(U32.is_lt(G.off_greedy(c, g), 1073741824),
        U32.is_lt(G.greedy_size(c), 1073741824),
        GL.small64(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_greedy(c, g), 1073741824),
          GL.small63(c, g), GL.skip62(c, g, h)))))

def GL.off_wit_nat(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {U32.to_nat(G.total_size(c, g))
   == Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c))) : Nat}:
  +eq : {U32.to_nat(G.total_size(c, g))
          == U32.to_nat(U32.add(G.off_wit(c, g), G.wit_size(c))) : Nat} = {==}
  Equal.trans(Nat, U32.to_nat(G.total_size(c, g)),
    U32.to_nat(U32.add(G.off_wit(c, g), G.wit_size(c))),
    Nat.add(U32.to_nat(G.off_wit(c, g)), U32.to_nat(G.wit_size(c))), eq,
    GL.add_two(G.off_wit(c, g), G.wit_size(c),
      GL.pair_head(U32.is_lt(G.off_wit(c, g), 1073741824),
        U32.is_lt(G.wit_size(c), 1073741824),
        GL.small66(c, g),
        Logic.Proof.and_split(U32.is_lt(G.off_wit(c, g), 1073741824),
          GL.small65(c, g), GL.skip64(c, g, h)))))
# ---------------------------------------------------------------------------
# Order along the chain
# ---------------------------------------------------------------------------

# Last element of a Nat list, or `d` for the empty list.
def GL.last(+xs: +List<Nat>, d: Nat) -> Nat:
  match xs:
    case Nil{}:
      d
    case Con{x, t}:
      GL.last(t, x)

# A chain of consecutive `is_le` facts, starting at `n`. This is the reusable
# shape of "A is before B in the chain": each element is the next offset.
def GL.Links(+n: Nat, +xs: +List<Nat>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{x, t}:
      {Nat.is_le(n, x) == True{} : Bool} & GL.Links(x, t)

# The start of a nondecreasing chain is below every element, in particular the
# last one.
def GL.links_last(+xs: +List<Nat>, +n: Nat, l: GL.Links(n, xs)) ->
  {Nat.is_le(n, GL.last(xs, n)) == True{} : Bool}:
  match xs:
    case Nil{}:
      NatProof.Nat.is_le_refl(n)
    case Con{x, t}:
      (hx, ht) = l
      NatProof.Nat.is_le_trans(n, x, GL.last(t, x), hx,
        GL.links_last(t, x, ht))

# One step: an offset is below its next offset, as soon as the next offset is
# the Nat sum with this region's size.
def GL.le_next(+o: U32, +s: U32, +n: U32,
    he: {U32.to_nat(n) == Nat.add(U32.to_nat(o), U32.to_nat(s)) : Nat}) ->
  {Nat.is_le(U32.to_nat(o), U32.to_nat(n)) == True{} : Bool}:
  +base : {Nat.is_le(U32.to_nat(o),
             Nat.add(U32.to_nat(o), U32.to_nat(s))) == True{} : Bool} =
    FT.FT.nat_le_add_l(U32.to_nat(o), U32.to_nat(s))
  Equal.trans(Bool,
    Nat.is_le(U32.to_nat(o), U32.to_nat(n)),
    Nat.is_le(U32.to_nat(o), Nat.add(U32.to_nat(o), U32.to_nat(s))),
    True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(U32.to_nat(o), z),
      U32.to_nat(n), Nat.add(U32.to_nat(o), U32.to_nat(s)), he),
    base)

# The running sum form the corollaries build: the last offset is the start plus
# the sizes in between. `acc_zero` opens the sum and `acc_cons` extends it.
def GL.acc_zero(+n: Nat, +base: Nat, e: {n == base : Nat}) ->
  {n == Nat.add(base, 0n) : Nat}:
  Equal.trans(Nat, n, base, Nat.add(base, 0n), e,
    Equal.sym(Nat, Nat.add(base, 0n), base, NatProof.NatPrf.add_zero(base)))

def GL.acc_cons(+base: Nat, +p: Nat, +s: Nat, +o: U32, +n: U32,
    acc: {U32.to_nat(o) == Nat.add(base, p) : Nat},
    e: {U32.to_nat(n) == Nat.add(U32.to_nat(o), s) : Nat}) ->
  {U32.to_nat(n) == Nat.add(base, Nat.add(p, s)) : Nat}:
  +t1 : {U32.to_nat(n) == Nat.add(Nat.add(base, p), s) : Nat} =
    Equal.trans(Nat, U32.to_nat(n), Nat.add(U32.to_nat(o), s),
      Nat.add(Nat.add(base, p), s), e,
      Equal.cong(Nat, Nat, z => Nat.add(z, s),
        U32.to_nat(o), Nat.add(base, p), acc))
  +t2 : {Nat.add(Nat.add(base, p), s) == Nat.add(base, Nat.add(p, s)) : Nat} =
    NatProof.NatPrf.add_assoc(base, p, s)
  Equal.trans(Nat, U32.to_nat(n), Nat.add(Nat.add(base, p), s),
    Nat.add(base, Nat.add(p, s)), t1, t2)

# The accumulated equality is the order fact the chain corollaries state.
def GL.le_of_acc(+base: Nat, +p: Nat, +n: Nat,
    acc: {n == Nat.add(base, p) : Nat}) ->
  {Nat.is_le(base, n) == True{} : Bool}:
  +base_le : {Nat.is_le(base, Nat.add(base, p)) == True{} : Bool} =
    FT.FT.nat_le_add_l(base, p)
  NatProof.Nat.is_le_eq_r(base, Nat.add(base, p), n,
    Equal.sym(Nat, n, Nat.add(base, p), acc), base_le)

# Split the layout check into 3 independent conjunct proofs so every
# region of a chain can be read from its own copy.
def GL.with3(-T: Type, b: Bool, h: {b == True{} : Bool},
    k: {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> T) -> T:
  match b:
    case True{}:
      k({==}, {==}, {==})
    case False{}:
      Empty.absurd(T, Logic.Proof.false_ne_true(h))

# Split the layout check into 5 independent conjunct proofs so every
# region of a chain can be read from its own copy.
def GL.with5(-T: Type, b: Bool, h: {b == True{} : Bool},
    k: {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> T) -> T:
  match b:
    case True{}:
      k({==}, {==}, {==}, {==}, {==})
    case False{}:
      Empty.absurd(T, Logic.Proof.false_ne_true(h))

# Split the layout check into 20 independent conjunct proofs so every
# region of a chain can be read from its own copy.
def GL.with20(-T: Type, b: Bool, h: {b == True{} : Bool},
    k: {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> {b == True{} : Bool} -> T) -> T:
  match b:
    case True{}:
      k({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case False{}:
      Empty.absurd(T, Logic.Proof.false_ne_true(h))

# Region `tt` is before region `wit` in the chain.
def GL.order_tt_wit(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
            U32.to_nat(G.off_wit(c, g))) == True{} : Bool}:
  GL.with20({Nat.is_le(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))),
            U32.to_nat(G.off_wit(c, g))) == True{} : Bool},
    G.layout_ok(c, g), h,
    h0 => h1 => h2 => h3 => h4 => h5 => h6 => h7 => h8 => h9 => h10 => h11 => h12 => h13 => h14 => h15 => h16 => h17 => h18 => h19 =>
      GL.le_of_acc(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), U32.mul(c, 3)))), U32.to_nat(U32.mul(G.depths(), U32.mul(g, 3)))), U32.to_nat(U32.mul(G.depths(), g))), U32.to_nat(G.gset_size(c))), U32.to_nat(G.gstk_size())), U32.to_nat(256)), U32.to_nat(768)), U32.to_nat(G.prof_size())), U32.to_nat(G.mtab_size())), U32.to_nat(G.greedy_size(c))), U32.to_nat(G.off_wit(c, g)),
    GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), U32.mul(c, 3)))), U32.to_nat(U32.mul(G.depths(), U32.mul(g, 3)))), U32.to_nat(U32.mul(G.depths(), g))), U32.to_nat(G.gset_size(c))), U32.to_nat(G.gstk_size())), U32.to_nat(256)), U32.to_nat(768)), U32.to_nat(G.prof_size())), U32.to_nat(G.mtab_size())), U32.to_nat(G.greedy_size(c)), G.off_greedy(c, g), G.off_wit(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), U32.mul(c, 3)))), U32.to_nat(U32.mul(G.depths(), U32.mul(g, 3)))), U32.to_nat(U32.mul(G.depths(), g))), U32.to_nat(G.gset_size(c))), U32.to_nat(G.gstk_size())), U32.to_nat(256)), U32.to_nat(768)), U32.to_nat(G.prof_size())), U32.to_nat(G.mtab_size()), G.off_mtab(c, g), G.off_greedy(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), U32.mul(c, 3)))), U32.to_nat(U32.mul(G.depths(), U32.mul(g, 3)))), U32.to_nat(U32.mul(G.depths(), g))), U32.to_nat(G.gset_size(c))), U32.to_nat(G.gstk_size())), U32.to_nat(256)), U32.to_nat(768)), U32.to_nat(G.prof_size()), G.off_prof(c, g), G.off_mtab(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), U32.mul(c, 3)))), U32.to_nat(U32.mul(G.depths(), U32.mul(g, 3)))), U32.to_nat(U32.mul(G.depths(), g))), U32.to_nat(G.gset_size(c))), U32.to_nat(G.gstk_size())), U32.to_nat(256)), U32.to_nat(768), G.off_qgen(c, g), G.off_prof(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), U32.mul(c, 3)))), U32.to_nat(U32.mul(G.depths(), U32.mul(g, 3)))), U32.to_nat(U32.mul(G.depths(), g))), U32.to_nat(G.gset_size(c))), U32.to_nat(G.gstk_size())), U32.to_nat(256), G.off_qcnt(c, g), G.off_qgen(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), U32.mul(c, 3)))), U32.to_nat(U32.mul(G.depths(), U32.mul(g, 3)))), U32.to_nat(U32.mul(G.depths(), g))), U32.to_nat(G.gset_size(c))), U32.to_nat(G.gstk_size()), G.off_gstk(c, g), G.off_qcnt(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), U32.mul(c, 3)))), U32.to_nat(U32.mul(G.depths(), U32.mul(g, 3)))), U32.to_nat(U32.mul(G.depths(), g))), U32.to_nat(G.gset_size(c)), G.off_gset(c, g), G.off_gstk(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), U32.mul(c, 3)))), U32.to_nat(U32.mul(G.depths(), U32.mul(g, 3)))), U32.to_nat(U32.mul(G.depths(), g)), G.off_sset(c, g), G.off_gset(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), U32.mul(c, 3)))), U32.to_nat(U32.mul(G.depths(), U32.mul(g, 3))), G.off_p2t(c, g), G.off_sset(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), U32.mul(c, 3))), G.off_p1t(c, g), G.off_p2t(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn())), G.off_flg(c, g), G.off_p1t(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn())), G.off_cmk(c, g), G.off_flg(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn())), G.off_plb(c, g), G.off_cmk(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), G.entn())), G.off_ent(c, g), G.off_plb(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256)), G.off_h2(c, g), G.off_ent(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256)), G.off_h1(c, g), G.off_h2(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256)), G.off_off(c, g), G.off_h1(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), Nat.add(0n, U32.to_nat(U32.mul(G.depths(), c))), U32.to_nat(U32.mul(G.depths(), 256)), G.off_cnt(c, g), G.off_off(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), 0n, U32.to_nat(U32.mul(G.depths(), c)), G.off_sets(c, g), G.off_cnt(c, g),
      GL.acc_zero(U32.to_nat(G.off_sets(c, g)), Nat.add(U32.to_nat(G.off_tt(c, g)), U32.to_nat(G.tt_size(c))), GL.off_tt_nat(c, g, h0)),
      GL.off_sets_nat(c, g, h1)),
      GL.off_cnt_nat(c, g, h2)),
      GL.off_off_nat(c, g, h3)),
      GL.off_h1_nat(c, g, h4)),
      GL.off_h2_nat(c, g, h5)),
      GL.off_ent_nat(c, g, h6)),
      GL.off_plb_nat(c, g, h7)),
      GL.off_cmk_nat(c, g, h8)),
      GL.off_flg_nat(c, g, h9)),
      GL.off_p1t_nat(c, g, h10)),
      GL.off_p2t_nat(c, g, h11)),
      GL.off_sset_nat(c, g, h12)),
      GL.off_gset_nat(c, g, h13)),
      GL.off_gstk_nat(c, g, h14)),
      GL.off_qcnt_nat(c, g, h15)),
      GL.off_qgen_nat(c, g, h16)),
      GL.off_prof_nat(c, g, h17)),
      GL.off_mtab_nat(c, g, h18)),
      GL.off_greedy_nat(c, g, h19))))

# Region `sets` is before region `ent` in the chain.
def GL.order_sets_ent(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(U32.to_nat(G.off_sets(c, g)), U32.to_nat(U32.mul(G.depths(), c))),
            U32.to_nat(G.off_ent(c, g))) == True{} : Bool}:
  GL.with5({Nat.is_le(Nat.add(U32.to_nat(G.off_sets(c, g)), U32.to_nat(U32.mul(G.depths(), c))),
            U32.to_nat(G.off_ent(c, g))) == True{} : Bool},
    G.layout_ok(c, g), h,
    h0 => h1 => h2 => h3 => h4 =>
      GL.le_of_acc(Nat.add(U32.to_nat(G.off_sets(c, g)), U32.to_nat(U32.mul(G.depths(), c))), Nat.add(Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(G.off_ent(c, g)),
    GL.acc_cons(Nat.add(U32.to_nat(G.off_sets(c, g)), U32.to_nat(U32.mul(G.depths(), c))), Nat.add(Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256)), G.off_h2(c, g), G.off_ent(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_sets(c, g)), U32.to_nat(U32.mul(G.depths(), c))), Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256)), G.off_h1(c, g), G.off_h2(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_sets(c, g)), U32.to_nat(U32.mul(G.depths(), c))), Nat.add(0n, U32.to_nat(U32.mul(G.depths(), 256))), U32.to_nat(U32.mul(G.depths(), 256)), G.off_off(c, g), G.off_h1(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_sets(c, g)), U32.to_nat(U32.mul(G.depths(), c))), 0n, U32.to_nat(U32.mul(G.depths(), 256)), G.off_cnt(c, g), G.off_off(c, g),
      GL.acc_zero(U32.to_nat(G.off_cnt(c, g)), Nat.add(U32.to_nat(G.off_sets(c, g)), U32.to_nat(U32.mul(G.depths(), c))), GL.off_sets_nat(c, g, h0)),
      GL.off_cnt_nat(c, g, h1)),
      GL.off_off_nat(c, g, h2)),
      GL.off_h1_nat(c, g, h3)),
      GL.off_h2_nat(c, g, h4))))

# Region `ent` is before region `flg` in the chain.
def GL.order_ent_flg(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(U32.to_nat(G.off_ent(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))),
            U32.to_nat(G.off_flg(c, g))) == True{} : Bool}:
  GL.with3({Nat.is_le(Nat.add(U32.to_nat(G.off_ent(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))),
            U32.to_nat(G.off_flg(c, g))) == True{} : Bool},
    G.layout_ok(c, g), h,
    h0 => h1 => h2 =>
      GL.le_of_acc(Nat.add(U32.to_nat(G.off_ent(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))), Nat.add(Nat.add(0n, U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(G.off_flg(c, g)),
    GL.acc_cons(Nat.add(U32.to_nat(G.off_ent(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))), Nat.add(0n, U32.to_nat(U32.mul(G.depths(), G.entn()))), U32.to_nat(U32.mul(G.depths(), G.entn())), G.off_cmk(c, g), G.off_flg(c, g),
      GL.acc_cons(Nat.add(U32.to_nat(G.off_ent(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))), 0n, U32.to_nat(U32.mul(G.depths(), G.entn())), G.off_plb(c, g), G.off_cmk(c, g),
      GL.acc_zero(U32.to_nat(G.off_plb(c, g)), Nat.add(U32.to_nat(G.off_ent(c, g)), U32.to_nat(U32.mul(G.depths(), G.entn()))), GL.off_ent_nat(c, g, h0)),
      GL.off_plb_nat(c, g, h1)),
      GL.off_cmk_nat(c, g, h2))))

# Region `qgen` is before region `prof` in the chain.
def GL.order_qgen_prof(+c: U32, +g: U32,
    h: {G.layout_ok(c, g) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)),
            U32.to_nat(G.off_prof(c, g))) == True{} : Bool}:
  GL.le_of_acc(Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)), 0n, U32.to_nat(G.off_prof(c, g)),
    GL.acc_zero(U32.to_nat(G.off_prof(c, g)), Nat.add(U32.to_nat(G.off_qgen(c, g)), U32.to_nat(768)), GL.off_qgen_nat(c, g, h)))
# ---------------------------------------------------------------------------
# Disjoint cells
# ---------------------------------------------------------------------------

# A strict order forbids equality.
def GL.is_eq_false_of_lt(a: Nat, b: Nat,
    h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_eq(0n, 0n) == False{} : Bool},
        NatProof.Nat.not_lt_self(0n, h))
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_eq(1n+ap, 0n) == False{} : Bool},
        NatProof.Nat.not_lt_zero(1n+ap, h))
    case 1n+ap 1n+bp:
      GL.is_eq_false_of_lt(ap, bp, h)

# The same for a strict order in the other direction.
def GL.is_eq_false_of_gt(a: Nat, b: Nat,
    h: {Nat.is_lt(b, a) == True{} : Bool}) ->
  {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({Nat.is_eq(0n, 0n) == False{} : Bool},
        NatProof.Nat.not_lt_self(0n, h))
    case 0n 1n+bp:
      Empty.absurd({Nat.is_eq(0n, 1n+bp) == False{} : Bool},
        NatProof.Nat.not_lt_zero(1n+bp, h))
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      GL.is_eq_false_of_gt(ap, bp, h)

# Cells with Nat indexes in increasing order are different cells. This is the
# hypothesis `EV.vget_vset_diff` needs.
def GL.ne_idx(+i: U32, +j: U32,
    h: {Nat.is_lt(U32.to_nat(i), U32.to_nat(j)) == True{} : Bool}) ->
  {U32.is_eq(i, j) == False{} : Bool}:
  +he : {Nat.is_eq(U32.to_nat(i), U32.to_nat(j)) == False{} : Bool} =
    GL.is_eq_false_of_lt(U32.to_nat(i), U32.to_nat(j), h)
  Equal.trans(Bool, U32.is_eq(i, j),
    Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), False{},
    FU.FU.u32_is_eq_nat(i, j), he)

# The symmetric form.
def GL.ne_idx_sym(+i: U32, +j: U32,
    h: {Nat.is_lt(U32.to_nat(j), U32.to_nat(i)) == True{} : Bool}) ->
  {U32.is_eq(i, j) == False{} : Bool}:
  +he : {Nat.is_eq(U32.to_nat(i), U32.to_nat(j)) == False{} : Bool} =
    GL.is_eq_false_of_gt(U32.to_nat(i), U32.to_nat(j), h)
  Equal.trans(Bool, U32.is_eq(i, j),
    Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), False{},
    FU.FU.u32_is_eq_nat(i, j), he)

# Read one boolean fact twice by matching the boolean.
def GL.with2(-T: Type, b: Bool, h: {b == True{} : Bool},
    k: {b == True{} : Bool} -> {b == True{} : Bool} -> T) -> T:
  match b:
    case True{}:
      k({==}, {==})
    case False{}:
      Empty.absurd(T, Logic.Proof.false_ne_true(h))

# A cell inside a region: the index adds to the offset without wrap, and the
# sum stays below offset plus the region size. The index bound is used twice
# (once for the add, once for the upper bound).
def GL.in_region_go(+off: U32, +size: U32, +k: U32,
    hoff: {U32.is_lt(off, 1073741824) == True{} : Bool},
    hsize: {U32.is_lt(size, 1073741824) == True{} : Bool},
    hk: {U32.is_lt(k, size) == True{} : Bool},
    hk2: {U32.is_lt(k, size) == True{} : Bool}) ->
  {U32.to_nat(U32.add(off, k))
   == Nat.add(U32.to_nat(off), U32.to_nat(k)) : Nat}
  & {Nat.is_lt(U32.to_nat(U32.add(off, k)),
       Nat.add(U32.to_nat(off), U32.to_nat(size))) == True{} : Bool}:
  +hk30 : {U32.is_lt(k, 1073741824) == True{} : Bool} =
    GL.lt_lt_trans(k, size, 1073741824, hk, hsize)
  +hadd : {U32.to_nat(U32.add(off, k))
           == Nat.add(U32.to_nat(off), U32.to_nat(k)) : Nat} =
    GL.add_nat(off, k, hoff, hk30)
  +hk_nat : {Nat.is_lt(U32.to_nat(k), U32.to_nat(size)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), U32.to_nat(size)),
      U32.is_lt(k, size), True{},
      Equal.sym(Bool, U32.is_lt(k, size),
        Nat.is_lt(U32.to_nat(k), U32.to_nat(size)), FU.FU.u32_is_lt_nat(k, size)),
      hk2)
  +hup : {Nat.is_lt(Nat.add(U32.to_nat(off), U32.to_nat(k)),
            Nat.add(U32.to_nat(off), U32.to_nat(size))) == True{} : Bool} =
    FT.FT.nat_lt_add_l(U32.to_nat(k), U32.to_nat(size), U32.to_nat(off), hk_nat)
  (hadd,
   Equal.trans(Bool,
     Nat.is_lt(U32.to_nat(U32.add(off, k)),
       Nat.add(U32.to_nat(off), U32.to_nat(size))),
     Nat.is_lt(Nat.add(U32.to_nat(off), U32.to_nat(k)),
       Nat.add(U32.to_nat(off), U32.to_nat(size))),
     True{},
     Equal.sym(Bool,
       Nat.is_lt(Nat.add(U32.to_nat(off), U32.to_nat(k)),
         Nat.add(U32.to_nat(off), U32.to_nat(size))),
       Nat.is_lt(U32.to_nat(U32.add(off, k)),
         Nat.add(U32.to_nat(off), U32.to_nat(size))),
       Equal.cong(Nat, Bool,
         z => Nat.is_lt(z, Nat.add(U32.to_nat(off), U32.to_nat(size))),
         Nat.add(U32.to_nat(off), U32.to_nat(k)),
         U32.to_nat(U32.add(off, k)), Equal.sym(Nat,
           U32.to_nat(U32.add(off, k)),
           Nat.add(U32.to_nat(off), U32.to_nat(k)), hadd))),
     hup))

def GL.in_region(+off: U32, +size: U32, +k: U32,
    hoff: {U32.is_lt(off, 1073741824) == True{} : Bool},
    hsize: {U32.is_lt(size, 1073741824) == True{} : Bool},
    hk: {U32.is_lt(k, size) == True{} : Bool}) ->
  {U32.to_nat(U32.add(off, k))
   == Nat.add(U32.to_nat(off), U32.to_nat(k)) : Nat}
  & {Nat.is_lt(U32.to_nat(U32.add(off, k)),
       Nat.add(U32.to_nat(off), U32.to_nat(size))) == True{} : Bool}:
  GL.with2(
    {U32.to_nat(U32.add(off, k))
     == Nat.add(U32.to_nat(off), U32.to_nat(k)) : Nat}
    & {Nat.is_lt(U32.to_nat(U32.add(off, k)),
         Nat.add(U32.to_nat(off), U32.to_nat(size))) == True{} : Bool},
    U32.is_lt(k, size), hk,
    hk1 => hk2 => GL.in_region_go(off, size, k, hoff, hsize, hk1, hk2))
