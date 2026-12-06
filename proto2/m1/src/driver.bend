# Search driver: build the tables, compute the root maximum branching factor,
# fill the capacity table, hash the root set, run the step machine and print the
# cost with the counters. Used by src/main.bend (the pc2 entry point) and by
# search_main.bend (local experiments with an explicit beta).
import Base
import ./geo.bend as G
import ./tab.bend as T
import ./heur.bend as H
import ./sec.bend as S
import ./engine.bend as E
import ./greedy.bend as R
import ./arith.bend as A

def setdep() -> U32:
  127

# DEBUG: dump the root bucket trace (0 = absent).
# Sum of the first `n` cells (a debug check of the feedback table).
def mxcell(+c: U32, +gg: U32) -> U32:
  U32.add(G.off_qgen(c, gg), 620)

def prn(r: Array<U32> & U32, +tag: String) -> IO(Array<U32>):
  (a, v) = r
  do IO<Array<U32>>:
    Unit <- IO.print(tag ++ " " ++ U32.show(v))
    IO.pure(Array<U32>, a)


def depth_for(+size: U32) -> Nat:
  Nat.add(U32.log2(U32.sub(size, 1)), 1n)

def fill_ids(+fuel: Nat, +i: U32, +base: U32, a: Array<U32>) -> Array<U32>:
  match fuel:
    case 0n:
      a
    case 1n+p:
      fill_ids(p, U32.inc(i), base, Array.set(U32, a, U32.add(base, i), i))

# One pass over every guess on the root set: max distinct responses (Rust's
# compute_max_branching_factor) and the smallest sum of squares (the greedy
# guess choice). Both are packed into one cell: mx | minsq << 8.
# ph 0: over check. 1: count. 2: done. 3: pk read. 4: sum-of-squares read.
def maxk_go(+fuel: Nat, +ph: U32, +g: U32, +mx: U32, +gen: U32, +c: U32,
            +gg: U32, +sq: U32, r: Array<U32> & U32) -> Array<U32>:
  match fuel:
    case 0n:
      (a2, _) = r
      Array.set(U32, a2, mxcell(c, gg), mx)
    case 1n+f:
      match ph:
        case 0:
          (a2, _) = r
          +over = A.ge01(g, gg)
          maxk_go(f, A.sel(over, 2, 1), g, mx, gen, c, gg, sq,
                  Array.get(U32, a2, 0))
        case 1:
          (a2, _) = r
          +sb = S.set_at(setdep(), c, gg)
          a1 = S.cnt(g, sb, c, 4294967295, setdep(), c, gg, a2)
          maxk_go(f, 3, g, mx, gen, c, gg, sq,
                  Array.get(U32, a1, S.pkcell(c, gg)))
        case 2:
          (a2, _) = r
          Array.set(U32, a2, mxcell(c, gg), U32.add(mx, U32.mul(sq, 256)))
        case 3:
          (a2, +v) = r
          maxk_go(f, 4, g, U32.max(mx, U32.and(v, 4095)), gen, c, gg, sq,
                  Array.get(U32, a2, S.sqcell(c, gg)))
        case _:
          (a2, +v) = r
          maxk_go(f, 0, U32.inc(g), mx, gen, c, gg,
                  U32.min(U32.max(sq, 1), U32.max(v, 1)),
                  Array.get(U32, a2, 0))

def maxk(+c: U32, +gg: U32, a: Array<U32>) -> Array<U32>:
  +sb = S.set_at(setdep(), c, gg)
  a1 = fill_ids(U32.to_nat(c), 0, sb, a)
  maxk_go(Nat.add(Nat.mul(U32.to_nat(gg), Nat.mul(U32.to_nat(c), 8n)),
                  Nat.mul(U32.to_nat(gg), 512n)),
          0, 0, 0, 0, c, gg, 65535, Array.get(U32, a1, 0))

# maxk writes its result into a scratch cell; `after_max` reads it and runs the
# search. (A read can only be destructured by a callee whose parameter it is.)

# ---------------------------------------------------------- parallel root ---
#
# Rust's solve_parallel_depth2 splits the buckets of the root guess across
# threads with a shared atomic beta. Safe Bend has no shared writable array, so
# the shared state is replaced by copies: the probe stops the state after the
# phase-2 tuple sort, four copies walk one quarter of the tuples each with the
# same beta, and the results are merged (min for the value, sum for the
# counters). No bound is shared, so each lane prunes less than the sequential
# search would; the value is still exact because a lane returns the exact value
# whenever it finds one below beta, and the other lanes return only bounds.
#
# The lane encoding lives in `mode`: bit 2 marks a parallel worker, bits 3.. its
# lane, low two bits the scan (1 = phase 1, 2 = phase 2). A sequential state has
# mode 1/2 and therefore no filter.

def fuel_for(+c: U32, +gg: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(c), 65536n), Nat.mul(U32.to_nat(gg), 16384n))

# wp packs the witness prefix W (bits 0..7) and the round size R (bits 8..);
# a lane's mode carries W in bits 8..15 and its round limit in bits 16..31.
def lane_mode(+lane: U32, +w: U32, +rl: U32) -> U32:
  U32.add(U32.add(U32.add(6, U32.mul(8, lane)), U32.mul(256, w)),
          U32.mul(65536, rl))

# One lane worker: resume the probe state at the tuple walk.
def runlane(+lane: U32, +c: U32, +gg: U32, +ss: U32, +beta: U32,
            +pmk: U32, +gen: U32, +wp: U32, a: Array<U32>) -> Array<U32>:
  E.step(fuel_for(c, gg), c, gg, 0, 190, ss, c, beta, pmk, 0, beta, 0, 0, 0,
         0, 4294967295, 0, 0, lane_mode(lane, U32.and(wp, 255), 65535), 0, 0, 0, 0, 0, beta, gen, 0,
         0, 0, 0, 0, Nil{}, Array.get(U32, a, 0))

# Cell of the worker result block: 609 cost, 610..613 the four counters.
def rescell(+i: U32, +c: U32, +gg: U32) -> U32:
  U32.add(U32.add(G.off_qgen(c, gg), 609), i)

# Result index used by the merge: 0 cost, 1..4 the four counters, 5 the
# active-filter counter (748, outside the 609..613 block).
def resc(+i: U32, +c: U32, +gg: U32) -> U32:
  +base = U32.add(G.off_qgen(c, gg), 609)
  A.sel(A.eq01(i, 5), U32.add(G.off_qgen(c, gg), 748), U32.add(base, i))

# End-of-run diagnostics for the witness arena (see ttw.bend): cell 747 counts
# arena wraps and cell 614 is the last cursor. Both are free to read here.

# Probe counters, written by phase 178 into cells the workers never touch.
def basecell(+i: U32, +c: U32, +gg: U32) -> U32:
  U32.add(U32.add(G.off_qgen(c, gg), 738), i)

# mg_go folds five worker result cells of the source array into the destination:
# the cost (i = 0) by min, the counters (i = 1..4) by sum. The pair alternates
# between a source cell and a destination cell; `o` is the other array, which is
# the one the *next* phase reads. ph 0: pair = src[i], o = dst. ph 1: pair =
# dst[i], o = src. The terminal phase returns `o`, which is the destination.
def mg_go(+fuel: Nat, +ph: U32, +i: U32, +acc: U32, +c: U32, +gg: U32,
          o: Array<U32>, p: Array<U32> & U32) -> Array<U32>:
  match fuel:
    case 0n:
      (a2, _) = p
      a2
    case 1n+f:
      match ph:
        case 0:
          (s2, +v) = p
          mg_go(f, 1, i, v, c, gg, s2, Array.get(U32, o, resc(i, c, gg)))
        case 1:
          (d2, +old) = p
          +idx = resc(i, c, gg)
          +is0 = A.eq01(i, 0)
          +sum = U32.add(old, acc)
          +mn = A.sel(A.lt01(acc, old), acc, old)
          a3 = Array.set(U32, d2, idx, A.sel(is0, mn, sum))
          +i2 = U32.inc(i)
          +done = A.ge01(i2, 6)
          mg_go(f, A.sel(done, 9, 0), i2, 0, c, gg, a3,
                Array.get(U32, o, A.sel(done, 0, resc(i2, c, gg))))
        case _:
          (a2, _) = p
          o

def fold5(dst: Array<U32>, src: Array<U32>, +c: U32, +gg: U32) -> Array<U32>:
  mg_go(Nat.add(Nat.mul(6n, 8n), 8n), 0, 0, 0, c, gg, dst,
        Array.get(U32, src, resc(0, c, gg)))

# Add the probe counters (738..741) to the counter cells 610..613. The workers
# start their counters at zero, so lane 0's own counters are already there and
# the base has to be added rather than written over them. ph 0 reads base[i],
# ph 1 reads dst[i+1] and writes the sum.
def ini_go(+fuel: Nat, +ph: U32, +i: U32, +acc: U32, +c: U32, +gg: U32,
           p: Array<U32> & U32) -> Array<U32>:
  match fuel:
    case 0n:
      (a2, _) = p
      a2
    case 1n+f:
      match ph:
        case 0:
          (a2, +v) = p
          ini_go(f, 1, i, v, c, gg,
                 Array.get(U32, a2, rescell(U32.inc(i), c, gg)))
        case 1:
          (a2, +old) = p
          a3 = Array.set(U32, a2, rescell(U32.inc(i), c, gg),
                         U32.add(old, acc))
          +i2 = U32.inc(i)
          +done = A.ge01(i2, 4)
          ini_go(f, A.sel(done, 9, 0), i2, 0, c, gg,
                 Array.get(U32, a3, A.sel(done, 0, basecell(i2, c, gg))))
        case _:
          (a2, _) = p
          a2

def initcnt(a: Array<U32>, +c: U32, +gg: U32) -> Array<U32>:
  ini_go(16n, 0, 0, 0, c, gg, Array.get(U32, a, basecell(0, c, gg)))

def merge(a1: Array<U32>, a2: Array<U32>, a3: Array<U32>, a4: Array<U32>,
          +c: U32, +gg: U32) -> Array<U32>:
  b1 = initcnt(a1, c, gg)
  b2 = fold5(b1, a2, c, gg)
  b3 = fold5(b2, a3, c, gg)
  fold5(b3, a4, c, gg)

def merge5(a1: Array<U32>, a2: Array<U32>, a3: Array<U32>, a4: Array<U32>,
           a5: Array<U32>, +c: U32, +gg: U32) -> Array<U32>:
  b1 = initcnt(a1, c, gg)
  b2 = fold5(b1, a2, c, gg)
  b3 = fold5(b2, a3, c, gg)
  b4 = fold5(b3, a4, c, gg)
  fold5(b4, a5, c, gg)

# ------------------------------------------------------------ lane rounds ---
#
# Bulk-synchronous rounds: in round k each lane walks its tuples up to the
# limit W + 4*R*(k+1) (R = 0: no limit), saves its position and stops; the
# driver then writes the minimum best of the four lanes into each lane's
# pr_best and starts the next round, so a bound found by one lane prunes the
# others from the next round on. A lane that finished its walk is not run
# again (pr_more = 0). Each lane keeps its own array and table across rounds.

def runr2(p: Array<U32> & U32, +lane: U32, +rl: U32, +c: U32, +gg: U32,
          +ss: U32, +beta: U32, +pmk: U32, +gen: U32,
          +w: U32) -> Array<U32>:
  (a, +more) = p
  match more:
    case 0:
      a
    case _:
      a2 = Array.set(U32, a, E.pr_more(c, gg), 0)
      E.step(fuel_for(c, gg), c, gg, 0, 190, ss, c, beta, pmk, 0, beta, 0, 0,
             0, 0, 4294967295, 0, 0, lane_mode(lane, w, rl), 0, 0, 0, 0, 0,
             beta, gen, 0, 0, 0, 0, 0, Nil{}, Array.get(U32, a2, 0))

def runr(+lane: U32, +rl: U32, +c: U32, +gg: U32, +ss: U32, +beta: U32,
         +pmk: U32, +gen: U32, +w: U32, a: Array<U32>) -> Array<U32>:
  runr2(Array.get(U32, a, E.pr_more(c, gg)), lane, rl, c, gg, ss, beta, pmk,
        gen, w)

def add2(p: Array<U32> & U32, +to: U32, +old: U32) -> Array<U32>:
  (a, +v) = p
  Array.set(U32, a, to, U32.add(old, v))

def add1(p: Array<U32> & U32, +from: U32, +to: U32) -> Array<U32>:
  (a, +old) = p
  add2(Array.get(U32, a, from), to, old)

def addcell(a: Array<U32>, +from: U32, +to: U32) -> Array<U32>:
  add1(Array.get(U32, a, to), from, to)

# Fold a lane's earlier rounds' counters (pr_acc) into its result counters.
def accfold(a: Array<U32>, +c: U32, +gg: U32) -> Array<U32>:
  b1 = addcell(a, E.pr_acc(0, c, gg), rescell(1, c, gg))
  b2 = addcell(b1, E.pr_acc(1, c, gg), rescell(2, c, gg))
  b3 = addcell(b2, E.pr_acc(2, c, gg), rescell(3, c, gg))
  addcell(b3, E.pr_acc(3, c, gg), rescell(4, c, gg))

# Fuel: each round takes 10 steps and there are at most 65536/4 rounds, so the
# 2^20 budget never runs out; if it did, the merge would see unfinished lanes
# (the proof-ready version must fall back there instead).
# ph 0: run the four lanes (p's array is lane 1, x/y/z lanes 2..4) and read
#       lane 1's more flag;
# ph 1..8: per lane, read the more flag (odd) and the result value (even),
#       then rotate the lanes (p <- x <- y <- z <- p) so after four lanes the
#       order is back;
# ph 9: another round when any lane has more, else fold and merge.
def rnd_go(+fuel: Nat, +ph: U32, +k: U32, +ms: U32, +bm: U32, +c: U32,
           +gg: U32, +ss: U32, +beta: U32, +pmk: U32, +gen: U32, +wp: U32,
           a1: Array<U32>, x: Array<U32>, y: Array<U32>, z: Array<U32>,
           p: Array<U32> & U32) -> Array<U32>:
  match fuel:
    case 0n:
      (a, _) = p
      merge5(a1, a, x, y, z, c, gg)
    case 1n+f:
      match ph:
        case 0:
          (a, _) = p
          +w = U32.and(wp, 255)
          +rr = U32.shrn(wp, 8n)
          +lim = U32.add(w, U32.mul(U32.mul(4, rr), U32.inc(k)))
          +rl = A.sel(A.eq01(rr, 0), 65535, U32.min(lim, 65535))
          r1 r2 r3 r4 = runr(1, rl, c, gg, ss, beta, pmk, gen, w, a) runr(2, rl, c, gg, ss, beta, pmk, gen, w, x) runr(3, rl, c, gg, ss, beta, pmk, gen, w, y) runr(4, rl, c, gg, ss, beta, pmk, gen, w, z)
          rnd_go(f, 1, k, 0, 4294967295, c, gg, ss, beta, pmk, gen, wp, a1,
                 r2, r3, r4, Array.get(U32, r1, E.pr_more(c, gg)))
        case 9:
          # no lane has more: fold each lane's round counters and merge
          (a, _) = p
          b1 = accfold(a, c, gg)
          b2 = accfold(x, c, gg)
          b3 = accfold(y, c, gg)
          b4 = accfold(z, c, gg)
          merge5(a1, b1, b2, b3, b4, c, gg)
        case 10:
          # another round: every lane starts from the minimum best
          (a, _) = p
          +pb = E.pr_best(c, gg)
          b1 = Array.set(U32, a, pb, bm)
          b2 = Array.set(U32, x, pb, bm)
          b3 = Array.set(U32, y, pb, bm)
          b4 = Array.set(U32, z, pb, bm)
          rnd_go(f, 0, U32.inc(k), 0, 4294967295, c, gg, ss, beta, pmk, gen, wp,
                 a1, b2, b3, b4, Array.get(U32, b1, 0))
        case 1:
          # lane's more flag -> read its result value
          (a, +v) = p
          rnd_go(f, 2, k, U32.add(ms, A.nz(v)), bm, c, gg, ss, beta, pmk,
                 gen, wp, a1, x, y, z, Array.get(U32, a, rescell(0, c, gg)))
        case 2:
          # lane's value -> rotate (p <- x <- y <- z <- p)
          (a, +v) = p
          rnd_go(f, 3, k, ms, U32.min(bm, v), c, gg, ss, beta, pmk, gen,
                 wp, a1, y, z, a, Array.get(U32, x, E.pr_more(c, gg)))
        case 3:
          # lane's more flag -> read its result value
          (a, +v) = p
          rnd_go(f, 4, k, U32.add(ms, A.nz(v)), bm, c, gg, ss, beta, pmk,
                 gen, wp, a1, x, y, z, Array.get(U32, a, rescell(0, c, gg)))
        case 4:
          # lane's value -> rotate (p <- x <- y <- z <- p)
          (a, +v) = p
          rnd_go(f, 5, k, ms, U32.min(bm, v), c, gg, ss, beta, pmk, gen,
                 wp, a1, y, z, a, Array.get(U32, x, E.pr_more(c, gg)))
        case 5:
          # lane's more flag -> read its result value
          (a, +v) = p
          rnd_go(f, 6, k, U32.add(ms, A.nz(v)), bm, c, gg, ss, beta, pmk,
                 gen, wp, a1, x, y, z, Array.get(U32, a, rescell(0, c, gg)))
        case 6:
          # lane's value -> rotate (p <- x <- y <- z <- p)
          (a, +v) = p
          rnd_go(f, 7, k, ms, U32.min(bm, v), c, gg, ss, beta, pmk, gen,
                 wp, a1, y, z, a, Array.get(U32, x, E.pr_more(c, gg)))
        case 7:
          # lane's more flag -> read its result value
          (a, +v) = p
          rnd_go(f, 8, k, U32.add(ms, A.nz(v)), bm, c, gg, ss, beta, pmk,
                 gen, wp, a1, x, y, z, Array.get(U32, a, rescell(0, c, gg)))
        case 8:
          # lane's value -> rotate (p <- x <- y <- z <- p)
          (a, +v) = p
          rnd_go(f, A.sel(A.eq01(ms, 0), 9, 10), k, ms, U32.min(bm, v), c, gg,
                 ss, beta, pmk, gen, wp, a1, y, z, a, Array.get(U32, x, 0))
        case _:
          (a, _) = p
          merge5(a1, a, x, y, z, c, gg)

# Sequential witness: run lane 0 alone, then start the other four lanes from
# its value. This is the only bound sharing safe Bend allows without a shared
# writable array: a finished lane's value is a valid lower bound for the others'
# starting best. The four remaining lanes run on clones of the witness array,
# so all four cores work during the parallel stage.
def c3e(p: Array<U32> & Array<U32>, x1: Array<U32>, x2: Array<U32>,
        x3: Array<U32>, +c: U32, +gg: U32, +ss: U32, +beta: U32, +pmk: U32,
        +gen: U32, +wp: U32) -> Array<U32>:
  (a1, x4) = p
  # The clones carry the probe's and lane 0's skip counter (748); zero it so
  # the merge sum counts it once (from a1).
  +sk = U32.add(G.off_qgen(c, gg), 748)
  y1 = Array.set(U32, x1, sk, 0)
  y2 = Array.set(U32, x2, sk, 0)
  y3 = Array.set(U32, x3, sk, 0)
  y4 = Array.set(U32, x4, sk, 0)
  +more = E.pr_more(c, gg)
  z1 = Array.set(U32, y1, more, 1)
  z2 = Array.set(U32, y2, more, 1)
  z3 = Array.set(U32, y3, more, 1)
  z4 = Array.set(U32, y4, more, 1)
  rnd_go(1048576n, 0, 0, 0, 4294967295, c, gg, ss, beta, pmk, gen, wp, a1, z2,
         z3, z4, Array.get(U32, z1, 0))

def c3d(p: Array<U32> & Array<U32>, x1: Array<U32>, x2: Array<U32>,
        +c: U32, +gg: U32, +ss: U32, +beta: U32, +pmk: U32,
        +gen: U32, +wp: U32) -> Array<U32>:
  (a1, x3) = p
  c3e(Array.clone(U32, a1), x1, x2, x3, c, gg, ss, beta, pmk, gen, wp)

def c3c(p: Array<U32> & Array<U32>, x1: Array<U32>, +c: U32, +gg: U32,
        +ss: U32, +beta: U32, +pmk: U32, +gen: U32, +wp: U32) -> Array<U32>:
  (a1, x2) = p
  c3d(Array.clone(U32, a1), x1, x2, c, gg, ss, beta, pmk, gen, wp)

def c3b(p: Array<U32> & Array<U32>, +c: U32, +gg: U32, +ss: U32,
        +beta: U32, +pmk: U32, +gen: U32, +wp: U32) -> Array<U32>:
  (a1, x1) = p
  c3c(Array.clone(U32, a1), x1, c, gg, ss, beta, pmk, gen, wp)

# w1 receives the witness array with the witness value as the read value; it
# lowers the probe best to min(probe_best, witness) before cloning.
def w1b(p: Array<U32> & U32, +c: U32, +gg: U32, +ss: U32, +beta: U32,
        +pmk: U32, +gen: U32, +w: U32, +wp: U32) -> Array<U32>:
  (a, +pb) = p
  a1 = Array.set(U32, a, E.pr_best(c, gg), U32.min(pb, w))
  c3b(Array.clone(U32, a1), c, gg, ss, beta, pmk, gen, wp)

def w1(p: Array<U32> & U32, +c: U32, +gg: U32, +ss: U32, +beta: U32,
       +pmk: U32, +gen: U32, +wp: U32) -> Array<U32>:
  (a, +w) = p
  w1b(Array.get(U32, a, E.pr_best(c, gg)), c, gg, ss, beta, pmk, gen, w, wp)

# `par2` sees the probe's sentinel cell: MAXU means the probe never reached the
# phase-2 sort (it finished the small search itself), so its own result stands.
def par2(p: Array<U32> & U32, +c: U32, +gg: U32, +ss: U32, +beta: U32,
         +pmk: U32, +gen: U32, +wp: U32) -> Array<U32>:
  (a2, +v) = p
  match v:
    case 4294967295:
      a2
    case _:
      w1(Array.get(U32, runlane(0, c, gg, ss, beta, pmk, gen, wp, a2),
                   rescell(0, c, gg)),
         c, gg, ss, beta, pmk, gen, wp)

def par(a: Array<U32>, +c: U32, +gg: U32, +ss: U32, +beta: U32,
        +pmk: U32, +gen: U32, +wp: U32) -> Array<U32>:
  par2(Array.get(U32, a, E.pr_best(c, gg)), c, gg, ss, beta, pmk, gen, wp)

# Sequential search: one state machine over the whole candidate set.
def seq_search(a: Array<U32>, +c: U32, +gg: U32, +beta: U32, +pmk: U32,
               +sb: U32) -> Array<U32>:
  E.step(fuel_for(c, gg), c, gg, 0, 0, sb, c, beta, pmk, 0, beta, 0, 0, 0, 0,
         4294967295, 0, 0, 0, 0, 0, 0, 0, 0, beta, U32.mul(gg, 1024), 0, 0, 0,
         0, 0, Nil{}, Array.get(U32, a, 0))

# Parallel root: the probe stops the root state after the phase-2 tuple sort,
# then four lane workers on cloned arrays walk contiguous quarters of the tuple
# list and the merge keeps the minimum value and the summed counters.
def par_search(a: Array<U32>, +c: U32, +gg: U32, +beta: U32, +pmk: U32,
               +sb: U32, +wp: U32) -> Array<U32>:
  a0 = Array.set(U32, a, E.pr_best(c, gg), 4294967295)
  a1 = Array.set(U32, a0, E.pr_flag(c, gg), 1)
  a2 = E.step(fuel_for(c, gg), c, gg, 0, 180, sb, c, beta, pmk, 0, beta, 0, 0,
              0, 0, 4294967295, 0, 0, 0, 0, 0, 0, 0, 0, beta,
              U32.mul(gg, 1024), 0, 0, 0, 0, 0, Nil{}, Array.get(U32, a1, 0))
  par(a2, c, gg, sb, beta, pmk, U32.mul(gg, 1024), wp)

def choose(+par: U32, a: Array<U32>, +c: U32, +gg: U32, +beta: U32,
           +pmk: U32, +sb: U32) -> Array<U32>:
  # par = 0: sequential; otherwise parallel root with witness prefix par - 1.
  match par:
    case 0:
      seq_search(a, c, gg, beta, pmk, sb)
    case _:
      par_search(a, c, gg, beta, pmk, sb, U32.sub(par, 1))

def after_greedy(p: Array<U32> & U32, +c: U32, +gg: U32, +mx: U32,
                 +beta0: U32, +par: U32) -> IO(Unit):
  (a, +gb) = p
  +beta = A.sel(A.eq01(gb, 4294967295), beta0, U32.min(gb, beta0))
  do IO<Unit>:
    Unit <- IO.print("greedy=" ++ U32.show(gb) ++ " beta=" ++ U32.show(beta))
    +sb : U32 = S.set_at(0, c, gg)
    +pmk : U32 = U32.max(mx, 2)
    a3 : Array<U32> = choose(par, a, c, gg, beta, pmk, sb)
    +cm : U32 = G.off_qgen(c, gg)
    a4 : Array<U32> <- prn(Array.get(U32, a3, U32.add(cm, 609)), "cost")
    a4b : Array<U32> <- prn(Array.get(U32, a4, U32.add(cm, 610)), "states")
    a5 : Array<U32> <- prn(Array.get(U32, a4b, U32.add(cm, 611)), "guesses")
    a6 : Array<U32> <- prn(Array.get(U32, a5, U32.add(cm, 612)), "hits")
    a7 : Array<U32> <- prn(Array.get(U32, a6, U32.add(cm, 613)), "pruned")
    a7b : Array<U32> <- prn(Array.get(U32, a7, U32.add(cm, 748)), "skipped")
    a7c : Array<U32> <- prn(Array.get(U32, a7b, U32.add(cm, 749)), "actn")
    a7d : Array<U32> <- prn(Array.get(U32, a7c, U32.add(cm, 738)), "pstates")
    a7e : Array<U32> <- prn(Array.get(U32, a7d, U32.add(cm, 739)), "pguesses")
    a8 : Array<U32> <- prn(Array.get(U32, a7e, U32.add(cm, 747)), "wwrap")
    a9 : Array<U32> <- prn(Array.get(U32, a8, U32.add(cm, 614)), "wcur")
    IO.pure(Unit, Unit{})

def after_max(p: Array<U32> & U32, +c: U32, +gg: U32, +beta0: U32,
              +dbg: U32, +par: U32) -> IO(Unit):
  (a, +pk) = p
  +mx = U32.and(pk, 255)
  +sq = U32.shrn(pk, 8n)
  +ub = U32.add(c, U32.div(U32.add(sq, c), 2))
  +beta1 = U32.max(beta0, U32.mul(c, U32.inc(c)))
  +beta2 = U32.min(beta1, ub)
  do IO<Unit>:
    Unit <- IO.print("C=" ++ U32.show(c) ++ " G=" ++ U32.show(gg)
                     ++ " maxk=" ++ U32.show(mx) ++ " ub=" ++ U32.show(ub)
                     ++ " beta=" ++ U32.show(beta2))
    +sb : U32 = S.set_at(0, c, gg)
    a2 : Array<U32> = fill_ids(U32.to_nat(c), 0, sb,
                               H.cap_fill(U32.max(mx, 2), c, gg, a))
    a2h : Array<U32> = S.hset(a2, sb, c, E.hsh1(0, c, gg), E.hsh2(0, c, gg),
                              c, gg)
    a3 : Array<U32> = R.greedy(a2h, c, gg)
    Unit <- after_greedy(Array.get(U32, a3, R.rescell(c, gg)), c, gg, mx,
                         beta2, par)
    IO.pure(Unit, Unit{})

def run(+c: U32, +gg: U32, +beta0: U32, a: Array<U32>, +par: U32) -> IO(Unit):
  after_max(Array.get(U32, maxk(c, gg, a), mxcell(c, gg)), c, gg, beta0, 1,
            par)

