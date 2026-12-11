# Table building for the flat-array search prototype.
#
# One flat `Array<U32>` holds every table and every scratch region; the region
# offsets are pure functions of the candidate count `c` and the guess count `g`
# (see G.bend). Every offset is the previous region's offset plus its size.
import Base
import ./arith.bend as A

# CAPROWS is a fixed upper bound on the root branching factor; a larger root
# branching factor than this is reported and the run stops.
def caprows() -> U32:
  256

def depths() -> U32:
  128

def entn() -> U32:
  1024

def ttb(+c: U32) -> U32:
  # Rust sizes its cache by input: 2^16 buckets up to 32 candidates, 2^20 up
  # to 1024, and 64 M above. A bucket here is two four-cell slots (key pair,
  # packed value, witness word), so mirror that policy with 2^20 up to 1024
  # candidates and 2^23 above: small inputs keep the old table (and the old
  # allocation cost) while a large search gets eight times the slots instead of
  # thrashing at 2^20. Above 1024 candidates 2^22 buckets (8 M slots) are
  # enough for the few million entries one lane stores; the cells saved go to
  # the witness arena (wit_size), so the arena does not wrap: a wrap clears the
  # table and with it the cached best guesses the tree assembly follows.
  A.sel(A.ge01(c, 1025), 4194304, 1048576)

# ---------------------------------------------------------------- layout ----
def off_z1(+c: U32, +g: U32) -> U32:
  U32.mul(g, c)

def off_z2(+c: U32, +g: U32) -> U32:
  U32.add(off_z1(c, g), c)

def off_cmask(+c: U32, +g: U32) -> U32:
  U32.add(off_z2(c, g), c)

def off_cat(+c: U32, +g: U32) -> U32:
  U32.add(off_cmask(c, g), c)

def off_cdup(+c: U32, +g: U32) -> U32:
  U32.add(off_cat(c, g), U32.mul(5, c))

def off_c2g(+c: U32, +g: U32) -> U32:
  U32.add(off_cdup(c, g), c)

def off_gmask(+c: U32, +g: U32) -> U32:
  U32.add(off_c2g(c, g), c)

def off_gpack(+c: U32, +g: U32) -> U32:
  U32.add(off_gmask(c, g), g)

def off_cpack(+c: U32, +g: U32) -> U32:
  U32.add(off_gpack(c, g), g)

# Per-guess letter classes (2 bits per position, 10 bits used): Rust's
# guess_profile_chars class, which selects one of the three m_tab planes.
def off_gcls(+c: U32, +g: U32) -> U32:
  U32.add(off_cpack(c, g), c)

def hh_size() -> U32:
  131072

def off_hh(+c: U32, +g: U32) -> U32:
  U32.add(off_gcls(c, g), g)

def cap_size(+c: U32) -> U32:
  U32.mul(caprows(), U32.inc(c))

def off_cap(+c: U32, +g: U32) -> U32:
  U32.add(off_hh(c, g), hh_size())

def off_tt(+c: U32, +g: U32) -> U32:
  U32.add(off_cap(c, g), cap_size(c))

# Each slot is four cells: key word 1, key word 2, the packed value (value,
# exact bit, set size) and the witness offset of the set it was computed from.
def tt_size(+c: U32) -> U32:
  U32.mul(8, ttb(c))

def off_sets(+c: U32, +g: U32) -> U32:
  U32.add(off_tt(c, g), tt_size(c))

def off_cnt(+c: U32, +g: U32) -> U32:
  U32.add(off_sets(c, g), U32.mul(depths(), c))

def off_off(+c: U32, +g: U32) -> U32:
  U32.add(off_cnt(c, g), U32.mul(depths(), 256))

def off_h1(+c: U32, +g: U32) -> U32:
  U32.add(off_off(c, g), U32.mul(depths(), 256))

def off_h2(+c: U32, +g: U32) -> U32:
  U32.add(off_h1(c, g), U32.mul(depths(), 256))

def off_ent(+c: U32, +g: U32) -> U32:
  U32.add(off_h2(c, g), U32.mul(depths(), 256))

def off_plb(+c: U32, +g: U32) -> U32:
  U32.add(off_ent(c, g), U32.mul(depths(), entn()))

def off_cmk(+c: U32, +g: U32) -> U32:
  U32.add(off_plb(c, g), U32.mul(depths(), entn()))

def off_flg(+c: U32, +g: U32) -> U32:
  U32.add(off_cmk(c, g), U32.mul(depths(), entn()))

def off_p1t(+c: U32, +g: U32) -> U32:
  U32.add(off_flg(c, g), U32.mul(depths(), entn()))

def off_p2t(+c: U32, +g: U32) -> U32:
  U32.add(off_p1t(c, g), U32.mul(depths(), U32.mul(c, 3)))

# Phase 2 can append one tuple per guess, so its buffer is depths*g*3.
def off_sset(+c: U32, +g: U32) -> U32:
  U32.add(off_p2t(c, g), U32.mul(depths(), U32.mul(g, 3)))

def off_gset(+c: U32, +g: U32) -> U32:
  U32.add(off_sset(c, g), U32.mul(depths(), g))

def gset_size(+c: U32) -> U32:
  U32.mul(8, c)

def off_gstk(+c: U32, +g: U32) -> U32:
  U32.add(off_gset(c, g), gset_size(c))

def gstk_size() -> U32:
  U32.mul(4, 4096)

def off_gcnt(+c: U32, +g: U32) -> U32:
  U32.add(off_gstk(c, g), gstk_size())

# The first `depths()` cells of the unused gstk region hold the best-guess
# hint of the active state at each depth. The search copies it beside a TT
# witness (ttw.bend), and the rebuild reads it back from the witness.
def hintcell(+dep: U32, +c: U32, +g: U32) -> U32:
  U32.add(off_gstk(c, g), dep)

# MISC: 0..255 quick/k_cand count cells, 256..511 greedy count cells.
def off_qcnt(+c: U32, +g: U32) -> U32:
  off_gcnt(c, g)

def off_qgen(+c: U32, +g: U32) -> U32:
  U32.add(off_qcnt(c, g), 256)

# Letter-profile scratch for the branching-factor scan (see prof.bend): 30
# per-position masks, the active letter mask, the 5x32 factor table, and the
# distinct-count walk's count and touched cells.
def prof_size() -> U32:
  1024

def off_prof(+c: U32, +g: U32) -> U32:
  U32.add(off_qgen(c, g), 768)

# Rust's m_tab is [[1u8; 96]; 8]: five positions x three class planes x 32
# letters; the guess's profile class at position i selects the plane.
def mtab_size() -> U32:
  480

def off_mtab(+c: U32, +g: U32) -> U32:
  U32.add(off_prof(c, g), prof_size())

# Greedy-bound arena (greedy.bend): 256 depths of (set c, counts 256,
# offsets 257, scatter cursors 256, touched list 256).
def greedy_depth_slot(+c: U32) -> U32:
  U32.add(c, 1280)

def off_greedy(+c: U32, +g: U32) -> U32:
  U32.add(off_mtab(c, g), mtab_size())

def greedy_size(+c: U32) -> U32:
  U32.mul(256, greedy_depth_slot(c))

# Append-only witness arena for the transposition table (see ttw.bend): every
# cached entry names a copy of its set, and a hit must compare against it. When
# the arena fills, the table is cleared and the arena starts over, so the size
# only controls how often that happens. It stays at 8 Mi cells: at 500
# candidates the whole array (33.5 M cells) just fits in 2^25, and any larger
# arena would double the allocation for every lane copy.
# 8 Mi cells up to 1024 candidates (at 500 the whole array then just fits in
# 2^25 cells); 48 Mi above, which keeps the full list (2340 candidates) below
# 2^27 cells per lane copy with the 2^22-bucket table.
def wit_size(+c: U32) -> U32:
  A.sel(A.ge01(c, 1025), 50331648, 8388608)

def off_wit(+c: U32, +g: U32) -> U32:
  U32.add(off_greedy(c, g), greedy_size(c))

def total_size(+c: U32, +g: U32) -> U32:
  U32.add(off_wit(c, g), wit_size(c))

# ------------------------------------------------------------- small ops ----

def sat_sub(+a: U32, +b: U32) -> U32:
  U32.sub(a, U32.min(a, b))

# 1 when b, else 0.
def b2u(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

def pick(+cond: Bool, +a: U32, +b: U32) -> U32:
  match cond:
    case True{}:
      a
    case False{}:
      b

# ------------------------------------------------------------ layout check --
#
# Every offset of the chain above and every region size, as computed by the
# defs. The fast path runs only when all of them are below 2^30: then no
# offset addition wraps, so a proof can turn every offset into the Nat sum of
# the sizes before it and show that the regions do not overlap.
def layout_items(+c: U32, +g: U32) -> List<U32>:
  [off_z1(c, g),
   c,
   off_z2(c, g),
   c,
   off_cmask(c, g),
   c,
   off_cat(c, g),
   U32.mul(5, c),
   off_cdup(c, g),
   c,
   off_c2g(c, g),
   c,
   off_gmask(c, g),
   g,
   off_gpack(c, g),
   g,
   off_cpack(c, g),
   c,
   off_gcls(c, g),
   g,
   off_hh(c, g),
   hh_size(),
   off_cap(c, g),
   cap_size(c),
   off_tt(c, g),
   tt_size(c),
   off_sets(c, g),
   U32.mul(depths(), c),
   off_cnt(c, g),
   U32.mul(depths(), 256),
   off_off(c, g),
   U32.mul(depths(), 256),
   off_h1(c, g),
   U32.mul(depths(), 256),
   off_h2(c, g),
   U32.mul(depths(), 256),
   off_ent(c, g),
   U32.mul(depths(), entn()),
   off_plb(c, g),
   U32.mul(depths(), entn()),
   off_cmk(c, g),
   U32.mul(depths(), entn()),
   off_flg(c, g),
   U32.mul(depths(), entn()),
   off_p1t(c, g),
   U32.mul(depths(), U32.mul(c, 3)),
   off_p2t(c, g),
   U32.mul(depths(), U32.mul(g, 3)),
   off_sset(c, g),
   U32.mul(depths(), g),
   off_gset(c, g),
   gset_size(c),
   off_gstk(c, g),
   gstk_size(),
   off_qcnt(c, g),
   256,
   off_qgen(c, g),
   768,
   off_prof(c, g),
   prof_size(),
   off_mtab(c, g),
   mtab_size(),
   off_greedy(c, g),
   greedy_size(c),
   off_wit(c, g),
   wit_size(c),
   total_size(c, g)]

def all_small(xs: List<U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      Bool.and(U32.is_lt(x, 1073741824), all_small(t))

def layout_ok(+c: U32, +g: U32) -> Bool:
  all_small(layout_items(c, g))
