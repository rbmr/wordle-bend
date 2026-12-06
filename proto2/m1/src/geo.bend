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
  # thrashing at 2^20. Above 1024 candidates the whole array stays near 0.5 GB,
  # well under the 1.5 GB per-copy limit.
  A.sel(A.ge01(c, 1025), 8388608, 1048576)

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
# only controls how often that happens. It is 8 Mi - 256 Ki cells: at 500
# candidates the whole array (33.4 M cells with the active-guess regions) then
# fits in 2^25, and anything larger doubles the allocation for every lane copy.
def wit_size() -> U32:
  8126464

def off_wit(+c: U32, +g: U32) -> U32:
  U32.add(off_greedy(c, g), greedy_size(c))

# --------------------------------------------------- active guesses ----------
#
# One bitset per depth row over all guesses (bit g of row d). Row 0 is the
# parent of the root, all guesses; the state at depth d reads row d and writes
# its own active set to row d+1, and the guess nodes it enters read row d+1 for
# their k_max_seq scan. The extra row keeps every set depth usable.
def act_words(+g: U32) -> U32:
  U32.add(U32.shrn(g, 5n), A.nz(U32.and(g, 31)))

def act_rows() -> U32:
  U32.add(depths(), 1)

def act_size(+c: U32, +g: U32) -> U32:
  U32.mul(act_rows(), act_words(g))

def off_act(+c: U32, +g: U32) -> U32:
  U32.add(off_wit(c, g), wit_size())

def act_at(+d: U32, +c: U32, +g: U32) -> U32:
  U32.add(off_act(c, g), U32.mul(d, act_words(g)))

# Scratch for computing one active set: 32 bit masks, an open-addressing table
# of 2-cell slots (column hash, representative+1) with `ah_slots` = the next
# power of two at least 2*g, and the list of slot indices to clear afterwards.
def ah_slots(+g: U32) -> U32:
  U32.shln(1, Nat.add(U32.log2(U32.sub(U32.mul(2, g), 1)), 1n))

def ah_size(+g: U32) -> U32:
  U32.add(32, U32.add(U32.mul(2, ah_slots(g)), g))

def off_ah(+c: U32, +g: U32) -> U32:
  U32.add(off_act(c, g), act_size(c, g))

def ah_tab(+c: U32, +g: U32) -> U32:
  U32.add(off_ah(c, g), 32)

def ah_lst(+c: U32, +g: U32) -> U32:
  U32.add(ah_tab(c, g), U32.mul(2, ah_slots(g)))

# Cell of row d holding the word with guess g0's bit, and the cell of the
# 32-entry bit-mask table (index g0 & 31).
def abcell(+d: U32, +g0: U32, +c: U32, +g: U32) -> U32:
  U32.add(act_at(d, c, g), U32.shrn(g0, 5n))

def amcell(+g0: U32, +c: U32, +g: U32) -> U32:
  U32.add(off_ah(c, g), U32.and(g0, 31))

# Effective active row per depth: aeff(d) holds the row index whose bitset is
# valid for the state at depth d-1's children (its own row d when it computed
# one, else the nearest ancestor's row). A superset's active set is sound for
# every subset, so a reader may always use an ancestor row.
def off_aeff(+c: U32, +g: U32) -> U32:
  U32.add(off_ah(c, g), ah_size(g))

def aeff(+d: U32, +c: U32, +g: U32) -> U32:
  U32.add(off_aeff(c, g), d)

# De Bruijn table for the lowest set bit of an active-row word: cell
# (b * 0x077CB531) >> 27 of the 32 holds log2(b) for b = 1 << i.
def off_adb(+c: U32, +g: U32) -> U32:
  U32.add(off_aeff(c, g), act_rows())

def adbcell(+h: U32, +c: U32, +g: U32) -> U32:
  U32.add(off_adb(c, g), h)

def total_size(+c: U32, +g: U32) -> U32:
  U32.add(off_adb(c, g), 32)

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
