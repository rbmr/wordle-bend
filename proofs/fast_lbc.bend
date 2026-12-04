# Array and list lemmas for the sibling-class lower-bound cache
# (`SolveFast.lbc`, `SolveFast.lb_lookup`, `SolveFast.lb_store`).
#
# Proves:
# - reading and writing one bucket of an `FH.FH.LbcTree` preserves the invariant,
# - `cwords_eq == True{}` gives equal word lists, so a cached entry transfers to
#   the looked-up class,
# - `lb_store` keeps every entry's `LB2.clb_ok_b` fact,
# - a cached hit yields `LB2.clb_ok_b` for the class that was looked up.
import Base
import ../src/solve_fast.bend as SolveFast
import ../src/feedback.bend as Feedback
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./array.bend as Arr
import ./fast_groups.bend as FG
import ./fast_lb2.bend as LB2
import ./fast_hist5.bend as FH
import ./cover_list.bend as CoverList

# ---------------------------------------------------------------------------
# Lifting the leaf fact through reads and writes
# ---------------------------------------------------------------------------

def FLbc.list_ok_transport(+G: +List<+List<Nat>>, +nodup: Bool,
    -v1: +List<SolveFast.LbEntry>, -v2: +List<SolveFast.LbEntry>,
    +ev: {v1 == v2 : +List<SolveFast.LbEntry>},
    +h: {FH.FH.LbcListOk(G, nodup, v1) == True{} : Bool}) ->
  {FH.FH.LbcListOk(G, nodup, v2) == True{} : Bool}:
  %ev : {FH.FH.LbcListOk(G, nodup, _) == True{} : Bool}
  h

def FLbc.get_lo(+G: +List<+List<Nat>>, +nodup: Bool,
    -ys: Array<+List<SolveFast.LbEntry>>,
    r: Array<+List<SolveFast.LbEntry>> & +List<SolveFast.LbEntry>,
    +h: {FH.FH.LbcListOk(G, nodup, Arr.Arr.snd(
           Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>, r))
         == True{} : Bool}) ->
  {FH.FH.LbcListOk(G, nodup, Arr.Arr.snd(
     Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
     Array.swap.lo(+List<SolveFast.LbEntry>, ys, r))) == True{} : Bool}:
  +ev = Arr.Arr.snd_lo(+List<SolveFast.LbEntry>, ys, r,
          Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
            +List<SolveFast.LbEntry>, r), {==})
  FLbc.list_ok_transport(G, nodup,
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
      +List<SolveFast.LbEntry>, r),
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
      +List<SolveFast.LbEntry>,
      Array.swap.lo(+List<SolveFast.LbEntry>, ys, r)),
    Equal.sym(+List<SolveFast.LbEntry>,
      Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
        +List<SolveFast.LbEntry>,
        Array.swap.lo(+List<SolveFast.LbEntry>, ys, r)),
      Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
        +List<SolveFast.LbEntry>, r), ev), h)

def FLbc.get_hi(+G: +List<+List<Nat>>, +nodup: Bool,
    -xs: Array<+List<SolveFast.LbEntry>>,
    r: Array<+List<SolveFast.LbEntry>> & +List<SolveFast.LbEntry>,
    +h: {FH.FH.LbcListOk(G, nodup, Arr.Arr.snd(
           Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>, r))
         == True{} : Bool}) ->
  {FH.FH.LbcListOk(G, nodup, Arr.Arr.snd(
     Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
     Array.swap.hi(+List<SolveFast.LbEntry>, xs, r))) == True{} : Bool}:
  +ev = Arr.Arr.snd_hi(+List<SolveFast.LbEntry>, xs, r,
          Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
            +List<SolveFast.LbEntry>, r), {==})
  FLbc.list_ok_transport(G, nodup,
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
      +List<SolveFast.LbEntry>, r),
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
      +List<SolveFast.LbEntry>,
      Array.swap.hi(+List<SolveFast.LbEntry>, xs, r)),
    Equal.sym(+List<SolveFast.LbEntry>,
      Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
        +List<SolveFast.LbEntry>,
        Array.swap.hi(+List<SolveFast.LbEntry>, xs, r)),
      Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
        +List<SolveFast.LbEntry>, r), ev), h)

def FLbc.get_go_lo(+G: +List<+List<Nat>>, +nodup: Bool, +p: Nat,
    -xs: Array<+List<SolveFast.LbEntry>>,
    -ys: Array<+List<SolveFast.LbEntry>>, +n: U32, +i: U32,
    +eshr: {U32.shr(n) == Arr.Arr.pow2_u32(p) : U32},
    +hxs: FH.FH.LbcTree(G, nodup, p, xs),
    +hys: FH.FH.LbcTree(G, nodup, p, ys),
    d: &a1: Array<+List<SolveFast.LbEntry>> ->
       &a2: Array<+List<SolveFast.LbEntry>> ->
       {a1 == xs : Array<+List<SolveFast.LbEntry>>}
       & {a2 == a1 : Array<+List<SolveFast.LbEntry>>},
    ih: @xs2: Array<+List<SolveFast.LbEntry>> ->
        FH.FH.LbcTree(G, nodup, p, xs2) ->
        {FH.FH.LbcListOk(G, nodup,
           Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.get.go(+List<SolveFast.LbEntry>, xs2, U32.shr(n), i,
               U32.is_lt(i, U32.shr(U32.shr(n)))))) == True{} : Bool}) ->
  {FH.FH.LbcListOk(G, nodup,
     Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
       Array.get.go(+List<SolveFast.LbEntry>, ANode{xs, ys}, n, i, True{})))
   == True{} : Bool}:
  (xs1, d2) = d
  (xs2, pe) = d2
  (+ex1, +ex2) = pe
  +hxs2 = FH.FH.lbc_tree_transport(G, nodup, p, xs, xs2,
            Equal.sym(Array<+List<SolveFast.LbEntry>>, xs2, xs,
              Equal.trans(Array<+List<SolveFast.LbEntry>>, xs2, xs1, xs,
                ex2, ex1)), hxs)
  +h2 = ih(xs2, hxs2)
  +h2p = FLbc.list_ok_transport(G, nodup,
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.get.go(+List<SolveFast.LbEntry>, xs2, U32.shr(n), i,
        U32.is_lt(i, U32.shr(U32.shr(n))))),
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.get.go(+List<SolveFast.LbEntry>, xs2, Arr.Arr.pow2_u32(p), i,
        U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))))),
    Equal.cong(U32, +List<SolveFast.LbEntry>,
      m => Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.get.go(+List<SolveFast.LbEntry>, xs2, m, i,
               U32.is_lt(i, U32.shr(m)))),
      U32.shr(n), Arr.Arr.pow2_u32(p), eshr), h2)
  +h2x = FLbc.list_ok_transport(G, nodup,
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.get.go(+List<SolveFast.LbEntry>, xs2, Arr.Arr.pow2_u32(p), i,
        U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))))),
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.get.go(+List<SolveFast.LbEntry>, xs1, Arr.Arr.pow2_u32(p), i,
        U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))))),
    Equal.cong(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      x => Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.get.go(+List<SolveFast.LbEntry>, x, Arr.Arr.pow2_u32(p), i,
               U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))))),
      xs2, xs1, ex2), h2p)
  %ex1 : {FH.FH.LbcListOk(G, nodup,
     Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
       Array.get.go(+List<SolveFast.LbEntry>, ANode{_, ys}, n, i, True{})))
     == True{} : Bool}
  %Equal.sym(U32, U32.shr(n), Arr.Arr.pow2_u32(p), eshr) :
    {FH.FH.LbcListOk(G, nodup,
       Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
         Array.swap.lo(+List<SolveFast.LbEntry>, ys,
           Array.get.go(+List<SolveFast.LbEntry>, xs1, _,
             i, U32.is_lt(i, U32.shr(_)))))) == True{} : Bool}
  FLbc.get_lo(G, nodup, ys,
    Array.get.go(+List<SolveFast.LbEntry>, xs1, Arr.Arr.pow2_u32(p), i,
      U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p)))), h2x)

def FLbc.get_go_hi(+G: +List<+List<Nat>>, +nodup: Bool, +p: Nat,
    -xs: Array<+List<SolveFast.LbEntry>>,
    -ys: Array<+List<SolveFast.LbEntry>>, +n: U32, +i: U32,
    +eshr: {U32.shr(n) == Arr.Arr.pow2_u32(p) : U32},
    +hys: FH.FH.LbcTree(G, nodup, p, ys),
    +hxs: FH.FH.LbcTree(G, nodup, p, xs),
    d: &a1: Array<+List<SolveFast.LbEntry>> ->
       &a2: Array<+List<SolveFast.LbEntry>> ->
       {a1 == ys : Array<+List<SolveFast.LbEntry>>}
       & {a2 == a1 : Array<+List<SolveFast.LbEntry>>},
    ih: @ys2: Array<+List<SolveFast.LbEntry>> ->
        FH.FH.LbcTree(G, nodup, p, ys2) ->
        {FH.FH.LbcListOk(G, nodup,
           Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.get.go(+List<SolveFast.LbEntry>, ys2, U32.shr(n),
               U32.sub(i, U32.shr(n)),
               U32.is_lt(U32.sub(i, U32.shr(n)),
                 U32.shr(U32.shr(n)))))) == True{} : Bool}) ->
  {FH.FH.LbcListOk(G, nodup,
     Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
       Array.get.go(+List<SolveFast.LbEntry>, ANode{xs, ys}, n, i, False{})))
   == True{} : Bool}:
  (ys1, d2) = d
  (ys2, pe) = d2
  (+ey1, +ey2) = pe
  +hys2 = FH.FH.lbc_tree_transport(G, nodup, p, ys, ys2,
            Equal.sym(Array<+List<SolveFast.LbEntry>>, ys2, ys,
              Equal.trans(Array<+List<SolveFast.LbEntry>>, ys2, ys1, ys,
                ey2, ey1)), hys)
  +h2 = ih(ys2, hys2)
  +h2p = FLbc.list_ok_transport(G, nodup,
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.get.go(+List<SolveFast.LbEntry>, ys2, U32.shr(n),
        U32.sub(i, U32.shr(n)),
        U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))))),
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.get.go(+List<SolveFast.LbEntry>, ys2, Arr.Arr.pow2_u32(p),
        U32.sub(i, Arr.Arr.pow2_u32(p)),
        U32.is_lt(U32.sub(i, Arr.Arr.pow2_u32(p)),
          U32.shr(Arr.Arr.pow2_u32(p))))),
    Equal.cong(U32, +List<SolveFast.LbEntry>,
      m => Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.get.go(+List<SolveFast.LbEntry>, ys2, m,
               U32.sub(i, m), U32.is_lt(U32.sub(i, m), U32.shr(m)))),
      U32.shr(n), Arr.Arr.pow2_u32(p), eshr), h2)
  +h2x = FLbc.list_ok_transport(G, nodup,
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.get.go(+List<SolveFast.LbEntry>, ys2, Arr.Arr.pow2_u32(p),
        U32.sub(i, Arr.Arr.pow2_u32(p)),
        U32.is_lt(U32.sub(i, Arr.Arr.pow2_u32(p)),
          U32.shr(Arr.Arr.pow2_u32(p))))),
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.get.go(+List<SolveFast.LbEntry>, ys1, Arr.Arr.pow2_u32(p),
        U32.sub(i, Arr.Arr.pow2_u32(p)),
        U32.is_lt(U32.sub(i, Arr.Arr.pow2_u32(p)),
          U32.shr(Arr.Arr.pow2_u32(p))))),
    Equal.cong(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      x => Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.get.go(+List<SolveFast.LbEntry>, x, Arr.Arr.pow2_u32(p),
               U32.sub(i, Arr.Arr.pow2_u32(p)),
               U32.is_lt(U32.sub(i, Arr.Arr.pow2_u32(p)),
                 U32.shr(Arr.Arr.pow2_u32(p))))),
      ys2, ys1, ey2), h2p)
  %ey1 : {FH.FH.LbcListOk(G, nodup,
     Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
       Array.get.go(+List<SolveFast.LbEntry>, ANode{xs, _}, n, i, False{})))
     == True{} : Bool}
  %Equal.sym(U32, U32.shr(n), Arr.Arr.pow2_u32(p), eshr) :
    {FH.FH.LbcListOk(G, nodup,
       Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
         Array.swap.hi(+List<SolveFast.LbEntry>, xs,
           Array.get.go(+List<SolveFast.LbEntry>, ys1, _,
             U32.sub(i, _), U32.is_lt(U32.sub(i, _), U32.shr(_))))))
     == True{} : Bool}
  FLbc.get_hi(G, nodup, xs,
    Array.get.go(+List<SolveFast.LbEntry>, ys1, Arr.Arr.pow2_u32(p),
      U32.sub(i, Arr.Arr.pow2_u32(p)),
      U32.is_lt(U32.sub(i, Arr.Arr.pow2_u32(p)),
        U32.shr(Arr.Arr.pow2_u32(p)))), h2x)

def FLbc.get_go(+G: +List<+List<Nat>>, +nodup: Bool, +d: Nat,
    a: Array<+List<SolveFast.LbEntry>>, +i: U32, z: Bool,
    +ez: {z == U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))) : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hb: FH.FH.LbcTree(G, nodup, d, a)) ->
  {FH.FH.LbcListOk(G, nodup,
     Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
       Array.get.go(+List<SolveFast.LbEntry>, a, Arr.Arr.pow2_u32(d), i, z)))
   == True{} : Bool}:
  match d:
    case 0n:
      match a:
        case ALeaf{+v}:
          hb
        case ANode{xs, ys}:
          Empty.absurd(
            {FH.FH.LbcListOk(G, nodup,
               Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
                 +List<SolveFast.LbEntry>,
                 Array.get.go(+List<SolveFast.LbEntry>, ANode{xs, ys},
                   Arr.Arr.pow2_u32(0n), i, z))) == True{} : Bool}, hb)
    case 1n++p:
      match a:
        case ALeaf{+v}:
          Empty.absurd(
            {FH.FH.LbcListOk(G, nodup,
               Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
                 +List<SolveFast.LbEntry>,
                 Array.get.go(+List<SolveFast.LbEntry>, ALeaf{v},
                   Arr.Arr.pow2_u32(1n+p), i, z))) == True{} : Bool}, hb)
        case ANode{xs, ys}:
          match z:
            case True{}:
              +hxs = Arr.Arr.dpair_l(FH.FH.LbcTree(G, nodup, p, xs),
                       FH.FH.LbcTree(G, nodup, p, ys), hb)
              +hys = Arr.Arr.dpair_r(FH.FH.LbcTree(G, nodup, p, xs),
                       FH.FH.LbcTree(G, nodup, p, ys), hb)
              +plt : {Nat.is_lt(p, 32n) == True{} : Bool} =
                NatProof.Nat.is_le_lt_trans(p, 1n+p, 32n,
                  NatProof.Nat.is_le_of_lt(p, 1n+p,
                    NatProof.Nat.is_lt_succ_self(p)), hlt)
              +eshr : {U32.shr(Arr.Arr.pow2_u32(1n+p)) == Arr.Arr.pow2_u32(p)
                       : U32} =
                Arr.Arr.u32_shr_pow2(p, hlt)
              FLbc.get_go_lo(G, nodup, p, xs, ys, Arr.Arr.pow2_u32(1n+p), i,
                eshr, hxs, hys, Arr.Arr.dup(+List<SolveFast.LbEntry>, xs),
                xs2 => hxs2 =>
                  %Equal.sym(U32, U32.shr(Arr.Arr.pow2_u32(1n+p)),
                    Arr.Arr.pow2_u32(p), eshr) :
                    {FH.FH.LbcListOk(G, nodup,
                       Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
                         +List<SolveFast.LbEntry>,
                         Array.get.go(+List<SolveFast.LbEntry>, xs2, _, i,
                           U32.is_lt(i, U32.shr(_))))) == True{} : Bool}
                  FLbc.get_go(G, nodup, p, xs2, i,
                    U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))), {==}, plt,
                    hxs2))
            case False{}:
              +hxs2 = Arr.Arr.dpair_l(FH.FH.LbcTree(G, nodup, p, xs),
                        FH.FH.LbcTree(G, nodup, p, ys), hb)
              +hys2 = Arr.Arr.dpair_r(FH.FH.LbcTree(G, nodup, p, xs),
                        FH.FH.LbcTree(G, nodup, p, ys), hb)
              +plt2 : {Nat.is_lt(p, 32n) == True{} : Bool} =
                NatProof.Nat.is_le_lt_trans(p, 1n+p, 32n,
                  NatProof.Nat.is_le_of_lt(p, 1n+p,
                    NatProof.Nat.is_lt_succ_self(p)), hlt)
              +eshr2 : {U32.shr(Arr.Arr.pow2_u32(1n+p)) == Arr.Arr.pow2_u32(p)
                        : U32} =
                Arr.Arr.u32_shr_pow2(p, hlt)
              FLbc.get_go_hi(G, nodup, p, xs, ys, Arr.Arr.pow2_u32(1n+p), i,
                eshr2, hys2, hxs2,
                Arr.Arr.dup(+List<SolveFast.LbEntry>, ys),
                ys3 => hys3 =>
                  %Equal.sym(U32, U32.shr(Arr.Arr.pow2_u32(1n+p)),
                    Arr.Arr.pow2_u32(p), eshr2) :
                    {FH.FH.LbcListOk(G, nodup,
                       Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
                         +List<SolveFast.LbEntry>,
                         Array.get.go(+List<SolveFast.LbEntry>, ys3, _,
                           U32.sub(i, _),
                           U32.is_lt(U32.sub(i, _), U32.shr(_)))))
                     == True{} : Bool}
                  FLbc.get_go(G, nodup, p, ys3,
                    U32.sub(i, Arr.Arr.pow2_u32(p)),
                    U32.is_lt(U32.sub(i, Arr.Arr.pow2_u32(p)),
                      U32.shr(Arr.Arr.pow2_u32(p))), {==}, plt2, hys3))

def FLbc.tree_depth(+G: +List<+List<Nat>>, +nodup: Bool, +d: Nat,
    a: Array<+List<SolveFast.LbEntry>>,
    +hb: FH.FH.LbcTree(G, nodup, d, a)) ->
  Arr.Arr.Depth(+List<SolveFast.LbEntry>, d, a):
  match d:
    case 0n:
      match a:
        case ALeaf{v}:
          Unit{}
        case ANode{xs, ys}:
          hb
    case 1n++p:
      match a:
        case ALeaf{v}:
          hb
        case ANode{xs, ys}:
          +hxs = Arr.Arr.dpair_l(FH.FH.LbcTree(G, nodup, p, xs),
                   FH.FH.LbcTree(G, nodup, p, ys), hb)
          +hys = Arr.Arr.dpair_r(FH.FH.LbcTree(G, nodup, p, xs),
                   FH.FH.LbcTree(G, nodup, p, ys), hb)
          Arr.DPair{
            FLbc.tree_depth(G, nodup, p, xs, hxs),
            FLbc.tree_depth(G, nodup, p, ys, hys)}

def FLbc.mask_zero_go(+k: Nat, +m: Nat, +w: Word(m)) ->
  {Arr.Arr.word_zero_from(k, m,
     Word.and(m, w, Arr.Arr.mask_word(k, m))) == True{} : Bool}:
  match k m:
    case _ 0n:
      {==}
    case 0n 1n++mp:
      match w:
        case WCon{b, t}:
          %Equal.sym(Word(1n+mp),
            Word.and(1n+mp, WCon{b, t}, Word.zero(1n+mp)),
            Word.zero(1n+mp),
            Arr.Arr.word_and_zero_r(1n+mp, WCon{b, t})) :
            {Arr.Arr.word_zero_from(0n, 1n+mp, _) == True{} : Bool}
          Arr.Arr.word_zero_from_zero(1n+mp)
    case 1n++kp 1n++mp:
      match w:
        case WCon{b, t}:
          FLbc.mask_zero_go(kp, mp, t)

def FLbc.mask10_zero(+x: U32) ->
  {Arr.Arr.u32_zero_from(10n, U32.and(x, 1023)) == True{} : Bool}:
  match x:
    case U32{w}:
      FLbc.mask_zero_go(10n, 32n, w)

def FLbc.get_dup(+G: +List<+List<Nat>>, +nodup: Bool,
    -a: Array<+List<SolveFast.LbEntry>>, +i: U32,
    +hc: {Arr.Arr.u32_zero_from(10n, i) == True{} : Bool},
    +hb: FH.FH.LbcTree(G, nodup, 10n, a),
    +hd: Arr.Arr.Depth(+List<SolveFast.LbEntry>, 10n, a),
    d: &a1: Array<+List<SolveFast.LbEntry>> ->
       &a2: Array<+List<SolveFast.LbEntry>> ->
       {a1 == a : Array<+List<SolveFast.LbEntry>>}
       & {a2 == a1 : Array<+List<SolveFast.LbEntry>>}) ->
  {FH.FH.LbcListOk(G, nodup,
     Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
       Array.get(+List<SolveFast.LbEntry>, a, i))) == True{} : Bool}:
  (a1, d2) = d
  (a2, pe) = d2
  (+e1, +e2) = pe
  +hd1 = Arr.Arr.depth_transport(+List<SolveFast.LbEntry>, 10n, a, a1,
            Equal.sym(Array<+List<SolveFast.LbEntry>>, a1, a, e1), hd)
  +ed = Arr.Arr.get_depth(+List<SolveFast.LbEntry>, 10n, a1, i, hd1)
  +em : {U32.and(i, U32.sub(Arr.Arr.pow2_u32(10n), 1)) == i : U32} =
    Arr.Arr.u32_and_mask(10n, i, hc)
  +ec1 = Equal.cong(U32, +List<SolveFast.LbEntry>,
      x => Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.get.go(+List<SolveFast.LbEntry>, a1,
               Arr.Arr.pow2_u32(10n), x,
               U32.is_lt(x, U32.shr(Arr.Arr.pow2_u32(10n))))),
      U32.and(i, U32.sub(Arr.Arr.pow2_u32(10n), 1)), i, em)
  +hv = FLbc.get_go(G, nodup, 10n, a2, i,
          U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))), {==}, {==},
          FH.FH.lbc_tree_transport(G, nodup, 10n, a, a2,
            Equal.sym(Array<+List<SolveFast.LbEntry>>, a2, a,
              Equal.trans(Array<+List<SolveFast.LbEntry>>, a2, a1, a, e2, e1)),
            hb))
  +ec2 = Equal.cong(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      x => Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.get.go(+List<SolveFast.LbEntry>, x, Arr.Arr.pow2_u32(10n), i,
               U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
      a1, a2, Equal.sym(Array<+List<SolveFast.LbEntry>>, a2, a1, e2))
  +ea = Equal.cong(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      x => Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>, Array.get(+List<SolveFast.LbEntry>, x, i)),
      a, a1, Equal.sym(Array<+List<SolveFast.LbEntry>>, a1, a, e1))
  FLbc.list_ok_transport(G, nodup,
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.get.go(+List<SolveFast.LbEntry>, a2, Arr.Arr.pow2_u32(10n), i,
        U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
    Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.get(+List<SolveFast.LbEntry>, a, i)),
    Equal.sym(+List<SolveFast.LbEntry>,
      Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
        Array.get(+List<SolveFast.LbEntry>, a, i)),
      Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
        Array.get.go(+List<SolveFast.LbEntry>, a2, Arr.Arr.pow2_u32(10n), i,
          U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
      Equal.trans(+List<SolveFast.LbEntry>,
        Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
          Array.get(+List<SolveFast.LbEntry>, a, i)),
        Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
          Array.get(+List<SolveFast.LbEntry>, a1, i)),
        Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
          Array.get.go(+List<SolveFast.LbEntry>, a2, Arr.Arr.pow2_u32(10n), i,
            U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
        ea,
        Equal.trans(+List<SolveFast.LbEntry>,
          Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
            Array.get(+List<SolveFast.LbEntry>, a1, i)),
          Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
            Array.get.go(+List<SolveFast.LbEntry>, a1, Arr.Arr.pow2_u32(10n),
              U32.and(i, U32.sub(Arr.Arr.pow2_u32(10n), 1)),
              U32.is_lt(U32.and(i, U32.sub(Arr.Arr.pow2_u32(10n), 1)),
                U32.shr(Arr.Arr.pow2_u32(10n))))),
          Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
            Array.get.go(+List<SolveFast.LbEntry>, a2, Arr.Arr.pow2_u32(10n), i,
              U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
          ed,
          Equal.trans(+List<SolveFast.LbEntry>,
            Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
              +List<SolveFast.LbEntry>,
              Array.get.go(+List<SolveFast.LbEntry>, a1, Arr.Arr.pow2_u32(10n),
                U32.and(i, U32.sub(Arr.Arr.pow2_u32(10n), 1)),
                U32.is_lt(U32.and(i, U32.sub(Arr.Arr.pow2_u32(10n), 1)),
                  U32.shr(Arr.Arr.pow2_u32(10n))))),
            Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
              +List<SolveFast.LbEntry>,
              Array.get.go(+List<SolveFast.LbEntry>, a1, Arr.Arr.pow2_u32(10n),
                i, U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
            Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
              +List<SolveFast.LbEntry>,
              Array.get.go(+List<SolveFast.LbEntry>, a2, Arr.Arr.pow2_u32(10n),
                i, U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
            ec1, ec2)))), hv)

def FLbc.get(+G: +List<+List<Nat>>, +nodup: Bool,
    a: Array<+List<SolveFast.LbEntry>>, +i: U32,
    +hc: {Arr.Arr.u32_zero_from(10n, i) == True{} : Bool},
    +hb: FH.FH.LbcTree(G, nodup, 10n, a),
    +hd: Arr.Arr.Depth(+List<SolveFast.LbEntry>, 10n, a)) ->
  {FH.FH.LbcListOk(G, nodup,
     Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
       Array.get(+List<SolveFast.LbEntry>, a, i))) == True{} : Bool}:
  FLbc.get_dup(G, nodup, a, i, hc, hb, hd, Arr.Arr.dup(+List<SolveFast.LbEntry>, a))

# ---------------------------------------------------------------------------
# Writing one bucket: `Array.swap` keeps `FH.LbcTree`
# ---------------------------------------------------------------------------

def FLbc.swap_lo(+G: +List<+List<Nat>>, +nodup: Bool, +p: Nat,
    -ys: Array<+List<SolveFast.LbEntry>>,
    r: Array<+List<SolveFast.LbEntry>> & +List<SolveFast.LbEntry>,
    +hr: FH.FH.LbcTree(G, nodup, p,
           Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>, r)),
    +hy: FH.FH.LbcTree(G, nodup, p, ys)) ->
  FH.FH.LbcTree(G, nodup, 1n+p,
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.lo(+List<SolveFast.LbEntry>, ys, r))):
  (a, +v) = r
  Arr.DPair{hr, hy}

def FLbc.swap_hi(+G: +List<+List<Nat>>, +nodup: Bool, +p: Nat,
    -xs: Array<+List<SolveFast.LbEntry>>,
    r: Array<+List<SolveFast.LbEntry>> & +List<SolveFast.LbEntry>,
    +hx: FH.FH.LbcTree(G, nodup, p, xs),
    +hr: FH.FH.LbcTree(G, nodup, p,
           Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>, r))) ->
  FH.FH.LbcTree(G, nodup, 1n+p,
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.hi(+List<SolveFast.LbEntry>, xs, r))):
  (a, +v) = r
  Arr.DPair{hx, hr}

def FLbc.swap_go_lo(+G: +List<+List<Nat>>, +nodup: Bool, +p: Nat,
    -xs: Array<+List<SolveFast.LbEntry>>,
    -ys: Array<+List<SolveFast.LbEntry>>, +n: U32, +i: U32,
    +v: +List<SolveFast.LbEntry>,
    +eshr: {U32.shr(n) == Arr.Arr.pow2_u32(p) : U32},
    +hxs: FH.FH.LbcTree(G, nodup, p, xs),
    +hys: FH.FH.LbcTree(G, nodup, p, ys),
    +hv: {FH.FH.LbcListOk(G, nodup, v) == True{} : Bool},
    d: &a1: Array<+List<SolveFast.LbEntry>> ->
       &a2: Array<+List<SolveFast.LbEntry>> ->
       {a1 == xs : Array<+List<SolveFast.LbEntry>>}
       & {a2 == a1 : Array<+List<SolveFast.LbEntry>>},
    ih: @xs2: Array<+List<SolveFast.LbEntry>> ->
        FH.FH.LbcTree(G, nodup, p, xs2) ->
        FH.FH.LbcTree(G, nodup, p,
          Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
            +List<SolveFast.LbEntry>,
            Array.swap.go(+List<SolveFast.LbEntry>, xs2, U32.shr(n), i, v,
              U32.is_lt(i, U32.shr(U32.shr(n))))))) ->
  FH.FH.LbcTree(G, nodup, 1n+p,
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.go(+List<SolveFast.LbEntry>, ANode{xs, ys}, n, i, v, True{}))):
  (xs1, d2) = d
  (xs2, pe) = d2
  (+ex1, +ex2) = pe
  +hxs2 = FH.FH.lbc_tree_transport(G, nodup, p, xs, xs2,
            Equal.sym(Array<+List<SolveFast.LbEntry>>, xs2, xs,
              Equal.trans(Array<+List<SolveFast.LbEntry>>, xs2, xs1, xs,
                ex2, ex1)), hxs)
  +h2 = ih(xs2, hxs2)
  +h2p = FH.FH.lbc_tree_transport(G, nodup, p,
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.go(+List<SolveFast.LbEntry>, xs2, U32.shr(n), i, v,
        U32.is_lt(i, U32.shr(U32.shr(n))))),
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.go(+List<SolveFast.LbEntry>, xs2, Arr.Arr.pow2_u32(p), i, v,
        U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))))),
    Equal.cong(U32, Array<+List<SolveFast.LbEntry>>,
      m => Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.swap.go(+List<SolveFast.LbEntry>, xs2, m, i, v,
               U32.is_lt(i, U32.shr(m)))),
      U32.shr(n), Arr.Arr.pow2_u32(p), eshr), h2)
  +h2x = FH.FH.lbc_tree_transport(G, nodup, p,
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.go(+List<SolveFast.LbEntry>, xs2, Arr.Arr.pow2_u32(p), i, v,
        U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))))),
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.go(+List<SolveFast.LbEntry>, xs1, Arr.Arr.pow2_u32(p), i, v,
        U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))))),
    Equal.cong(Array<+List<SolveFast.LbEntry>>, Array<+List<SolveFast.LbEntry>>,
      x => Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.swap.go(+List<SolveFast.LbEntry>, x, Arr.Arr.pow2_u32(p),
               i, v, U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))))),
      xs2, xs1, ex2), h2p)
  %ex1 : FH.FH.LbcTree(G, nodup, 1n+p,
     Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
       Array.swap.go(+List<SolveFast.LbEntry>, ANode{_, ys}, n, i, v, True{})))
  %Equal.sym(U32, U32.shr(n), Arr.Arr.pow2_u32(p), eshr) :
    FH.FH.LbcTree(G, nodup, 1n+p,
      Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
        Array.swap.lo(+List<SolveFast.LbEntry>, ys,
          Array.swap.go(+List<SolveFast.LbEntry>, xs1, _,
            i, v, U32.is_lt(i, U32.shr(_))))))
  FLbc.swap_lo(G, nodup, p, ys,
    Array.swap.go(+List<SolveFast.LbEntry>, xs1, Arr.Arr.pow2_u32(p), i, v,
      U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p)))), h2x, hys)

def FLbc.swap_go_hi(+G: +List<+List<Nat>>, +nodup: Bool, +p: Nat,
    -xs: Array<+List<SolveFast.LbEntry>>,
    -ys: Array<+List<SolveFast.LbEntry>>, +n: U32, +i: U32,
    +v: +List<SolveFast.LbEntry>,
    +eshr: {U32.shr(n) == Arr.Arr.pow2_u32(p) : U32},
    +hxs: FH.FH.LbcTree(G, nodup, p, xs),
    +hys: FH.FH.LbcTree(G, nodup, p, ys),
    +hv: {FH.FH.LbcListOk(G, nodup, v) == True{} : Bool},
    d: &a1: Array<+List<SolveFast.LbEntry>> ->
       &a2: Array<+List<SolveFast.LbEntry>> ->
       {a1 == ys : Array<+List<SolveFast.LbEntry>>}
       & {a2 == a1 : Array<+List<SolveFast.LbEntry>>},
    ih: @ys2: Array<+List<SolveFast.LbEntry>> ->
        FH.FH.LbcTree(G, nodup, p, ys2) ->
        FH.FH.LbcTree(G, nodup, p,
          Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
            +List<SolveFast.LbEntry>,
            Array.swap.go(+List<SolveFast.LbEntry>, ys2, U32.shr(n),
              U32.sub(i, U32.shr(n)), v,
              U32.is_lt(U32.sub(i, U32.shr(n)),
                U32.shr(U32.shr(n))))))) ->
  FH.FH.LbcTree(G, nodup, 1n+p,
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.go(+List<SolveFast.LbEntry>, ANode{xs, ys}, n, i, v, False{}))):
  (ys1, d2) = d
  (ys2, pe) = d2
  (+ey1, +ey2) = pe
  +hys2 = FH.FH.lbc_tree_transport(G, nodup, p, ys, ys2,
            Equal.sym(Array<+List<SolveFast.LbEntry>>, ys2, ys,
              Equal.trans(Array<+List<SolveFast.LbEntry>>, ys2, ys1, ys,
                ey2, ey1)), hys)
  +h2 = ih(ys2, hys2)
  +h2p = FH.FH.lbc_tree_transport(G, nodup, p,
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.go(+List<SolveFast.LbEntry>, ys2, U32.shr(n),
        U32.sub(i, U32.shr(n)), v,
        U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))))),
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.go(+List<SolveFast.LbEntry>, ys2, Arr.Arr.pow2_u32(p),
        U32.sub(i, Arr.Arr.pow2_u32(p)), v,
        U32.is_lt(U32.sub(i, Arr.Arr.pow2_u32(p)),
          U32.shr(Arr.Arr.pow2_u32(p))))),
    Equal.cong(U32, Array<+List<SolveFast.LbEntry>>,
      m => Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.swap.go(+List<SolveFast.LbEntry>, ys2, m,
               U32.sub(i, m), v, U32.is_lt(U32.sub(i, m), U32.shr(m)))),
      U32.shr(n), Arr.Arr.pow2_u32(p), eshr), h2)
  +h2x = FH.FH.lbc_tree_transport(G, nodup, p,
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.go(+List<SolveFast.LbEntry>, ys2, Arr.Arr.pow2_u32(p),
        U32.sub(i, Arr.Arr.pow2_u32(p)), v,
        U32.is_lt(U32.sub(i, Arr.Arr.pow2_u32(p)),
          U32.shr(Arr.Arr.pow2_u32(p))))),
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.go(+List<SolveFast.LbEntry>, ys1, Arr.Arr.pow2_u32(p),
        U32.sub(i, Arr.Arr.pow2_u32(p)), v,
        U32.is_lt(U32.sub(i, Arr.Arr.pow2_u32(p)),
          U32.shr(Arr.Arr.pow2_u32(p))))),
    Equal.cong(Array<+List<SolveFast.LbEntry>>, Array<+List<SolveFast.LbEntry>>,
      y => Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.swap.go(+List<SolveFast.LbEntry>, y, Arr.Arr.pow2_u32(p),
               U32.sub(i, Arr.Arr.pow2_u32(p)), v,
               U32.is_lt(U32.sub(i, Arr.Arr.pow2_u32(p)),
                 U32.shr(Arr.Arr.pow2_u32(p))))),
      ys2, ys1, ey2), h2p)
  %ey1 : FH.FH.LbcTree(G, nodup, 1n+p,
     Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
       Array.swap.go(+List<SolveFast.LbEntry>, ANode{xs, _}, n, i, v, False{})))
  %Equal.sym(U32, U32.shr(n), Arr.Arr.pow2_u32(p), eshr) :
    FH.FH.LbcTree(G, nodup, 1n+p,
      Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
        Array.swap.hi(+List<SolveFast.LbEntry>, xs,
          Array.swap.go(+List<SolveFast.LbEntry>, ys1, _,
            U32.sub(i, _), v, U32.is_lt(U32.sub(i, _), U32.shr(_))))))
  FLbc.swap_hi(G, nodup, p, xs,
    Array.swap.go(+List<SolveFast.LbEntry>, ys1, Arr.Arr.pow2_u32(p),
      U32.sub(i, Arr.Arr.pow2_u32(p)), v,
      U32.is_lt(U32.sub(i, Arr.Arr.pow2_u32(p)),
        U32.shr(Arr.Arr.pow2_u32(p)))), hxs, h2x)

def FLbc.swap_go(+G: +List<+List<Nat>>, +nodup: Bool, +d: Nat,
    a: Array<+List<SolveFast.LbEntry>>, +i: U32,
    +v: +List<SolveFast.LbEntry>, z: Bool,
    +ez: {z == U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(d))) : Bool},
    +hlt: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hb: FH.FH.LbcTree(G, nodup, d, a),
    +hv: {FH.FH.LbcListOk(G, nodup, v) == True{} : Bool}) ->
  FH.FH.LbcTree(G, nodup, d,
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.go(+List<SolveFast.LbEntry>, a, Arr.Arr.pow2_u32(d), i, v, z))):
  match d:
    case 0n:
      match a:
        case ALeaf{+old}:
          hv
        case ANode{xs, ys}:
          Empty.absurd(
            FH.FH.LbcTree(G, nodup, 0n,
              Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
                +List<SolveFast.LbEntry>,
                Array.swap.go(+List<SolveFast.LbEntry>, ANode{xs, ys},
                  Arr.Arr.pow2_u32(0n), i, v, z))), hb)
    case 1n++p:
      match a:
        case ALeaf{+old}:
          Empty.absurd(
            FH.FH.LbcTree(G, nodup, 1n+p,
              Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
                +List<SolveFast.LbEntry>,
                Array.swap.go(+List<SolveFast.LbEntry>, ALeaf{old},
                  Arr.Arr.pow2_u32(1n+p), i, v, z))), hb)
        case ANode{xs, ys}:
          match z:
            case True{}:
              +hxs = Arr.Arr.dpair_l(FH.FH.LbcTree(G, nodup, p, xs),
                       FH.FH.LbcTree(G, nodup, p, ys), hb)
              +hys = Arr.Arr.dpair_r(FH.FH.LbcTree(G, nodup, p, xs),
                       FH.FH.LbcTree(G, nodup, p, ys), hb)
              +plt : {Nat.is_lt(p, 32n) == True{} : Bool} =
                NatProof.Nat.is_le_lt_trans(p, 1n+p, 32n,
                  NatProof.Nat.is_le_of_lt(p, 1n+p,
                    NatProof.Nat.is_lt_succ_self(p)), hlt)
              +eshr : {U32.shr(Arr.Arr.pow2_u32(1n+p)) == Arr.Arr.pow2_u32(p)
                       : U32} =
                Arr.Arr.u32_shr_pow2(p, hlt)
              FLbc.swap_go_lo(G, nodup, p, xs, ys, Arr.Arr.pow2_u32(1n+p), i,
                v, eshr, hxs, hys, hv,
                Arr.Arr.dup(+List<SolveFast.LbEntry>, xs),
                xs2 => hxs2 =>
                  %Equal.sym(U32, U32.shr(Arr.Arr.pow2_u32(1n+p)),
                    Arr.Arr.pow2_u32(p), eshr) :
                    FH.FH.LbcTree(G, nodup, p,
                      Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
                        +List<SolveFast.LbEntry>,
                        Array.swap.go(+List<SolveFast.LbEntry>, xs2, _,
                          i, v, U32.is_lt(i, U32.shr(_)))))
                  FLbc.swap_go(G, nodup, p, xs2, i, v,
                    U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(p))), {==}, plt,
                    hxs2, hv))
            case False{}:
              +hxs = Arr.Arr.dpair_l(FH.FH.LbcTree(G, nodup, p, xs),
                       FH.FH.LbcTree(G, nodup, p, ys), hb)
              +hys = Arr.Arr.dpair_r(FH.FH.LbcTree(G, nodup, p, xs),
                       FH.FH.LbcTree(G, nodup, p, ys), hb)
              +plt : {Nat.is_lt(p, 32n) == True{} : Bool} =
                NatProof.Nat.is_le_lt_trans(p, 1n+p, 32n,
                  NatProof.Nat.is_le_of_lt(p, 1n+p,
                    NatProof.Nat.is_lt_succ_self(p)), hlt)
              +eshr : {U32.shr(Arr.Arr.pow2_u32(1n+p)) == Arr.Arr.pow2_u32(p)
                       : U32} =
                Arr.Arr.u32_shr_pow2(p, hlt)
              FLbc.swap_go_hi(G, nodup, p, xs, ys, Arr.Arr.pow2_u32(1n+p), i,
                v, eshr, hxs, hys, hv,
                Arr.Arr.dup(+List<SolveFast.LbEntry>, ys),
                ys2 => hys2 =>
                  %Equal.sym(U32, U32.shr(Arr.Arr.pow2_u32(1n+p)),
                    Arr.Arr.pow2_u32(p), eshr) :
                    FH.FH.LbcTree(G, nodup, p,
                      Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
                        +List<SolveFast.LbEntry>,
                        Array.swap.go(+List<SolveFast.LbEntry>, ys2, _,
                          U32.sub(i, _), v, U32.is_lt(U32.sub(i, _), U32.shr(_)))))
                  FLbc.swap_go(G, nodup, p, ys2,
                    U32.sub(i, Arr.Arr.pow2_u32(p)), v,
                    U32.is_lt(U32.sub(i, Arr.Arr.pow2_u32(p)),
                      U32.shr(Arr.Arr.pow2_u32(p))), {==}, plt, hys2, hv))

def FLbc.set_dup(+G: +List<+List<Nat>>, +nodup: Bool,
    -a: Array<+List<SolveFast.LbEntry>>, +i: U32,
    +v: +List<SolveFast.LbEntry>,
    +hc: {Arr.Arr.u32_zero_from(10n, i) == True{} : Bool},
    +hd: Arr.Arr.Depth(+List<SolveFast.LbEntry>, 10n, a),
    +hb: FH.FH.LbcTree(G, nodup, 10n, a),
    +hv: {FH.FH.LbcListOk(G, nodup, v) == True{} : Bool},
    d: &a1: Array<+List<SolveFast.LbEntry>> ->
       &a2: Array<+List<SolveFast.LbEntry>> ->
       {a1 == a : Array<+List<SolveFast.LbEntry>>}
       & {a2 == a1 : Array<+List<SolveFast.LbEntry>>}) ->
  FH.FH.LbcTree(G, nodup, 10n,
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap(+List<SolveFast.LbEntry>, a, i, v))):
  (a1, d2) = d
  (a2, pe) = d2
  (+e1, +e2) = pe
  +hd2 = Arr.Arr.depth_transport(+List<SolveFast.LbEntry>, 10n, a, a2,
            Equal.sym(Array<+List<SolveFast.LbEntry>>, a2, a,
              Equal.trans(Array<+List<SolveFast.LbEntry>>, a2, a1, a, e2, e1)),
            hd)
  +hb1 = FH.FH.lbc_tree_transport(G, nodup, 10n, a, a1,
            Equal.sym(Array<+List<SolveFast.LbEntry>>, a1, a, e1), hb)
  +hsw = FLbc.swap_go(G, nodup, 10n, a1, i, v,
           U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))), {==}, {==}, hb1, hv)
  +esw = Arr.Arr.swap_depth(+List<SolveFast.LbEntry>, 10n, a2, i, v, hd2)
  +em : {U32.and(i, U32.sub(Arr.Arr.pow2_u32(10n), 1)) == i : U32} =
    Arr.Arr.u32_and_mask(10n, i, hc)
  +ec1 = Equal.cong(U32, Array<+List<SolveFast.LbEntry>>,
      x => Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.swap.go(+List<SolveFast.LbEntry>, a2,
               Arr.Arr.pow2_u32(10n), x, v,
               U32.is_lt(x, U32.shr(Arr.Arr.pow2_u32(10n))))),
      U32.and(i, U32.sub(Arr.Arr.pow2_u32(10n), 1)), i, em)
  +ec2 = Equal.cong(Array<+List<SolveFast.LbEntry>>, Array<+List<SolveFast.LbEntry>>,
      x => Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.swap.go(+List<SolveFast.LbEntry>, x, Arr.Arr.pow2_u32(10n),
               i, v, U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
      a2, a1, e2)
  +ea = Equal.cong(Array<+List<SolveFast.LbEntry>>, Array<+List<SolveFast.LbEntry>>,
      x => Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>, Array.swap(+List<SolveFast.LbEntry>, x, i, v)),
      a, a2, Equal.sym(Array<+List<SolveFast.LbEntry>>, a2, a,
        Equal.trans(Array<+List<SolveFast.LbEntry>>, a2, a1, a, e2, e1)))
  FH.FH.lbc_tree_transport(G, nodup, 10n,
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap.go(+List<SolveFast.LbEntry>, a1, Arr.Arr.pow2_u32(10n), i, v,
        U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap(+List<SolveFast.LbEntry>, a, i, v)),
    Equal.sym(Array<+List<SolveFast.LbEntry>>,
      Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
        Array.swap(+List<SolveFast.LbEntry>, a, i, v)),
      Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
        Array.swap.go(+List<SolveFast.LbEntry>, a1, Arr.Arr.pow2_u32(10n), i, v,
          U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
      Equal.trans(Array<+List<SolveFast.LbEntry>>,
        Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
          Array.swap(+List<SolveFast.LbEntry>, a, i, v)),
        Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
          Array.swap(+List<SolveFast.LbEntry>, a2, i, v)),
        Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
          Array.swap.go(+List<SolveFast.LbEntry>, a1, Arr.Arr.pow2_u32(10n), i, v,
            U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
        ea,
        Equal.trans(Array<+List<SolveFast.LbEntry>>,
          Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
            Array.swap(+List<SolveFast.LbEntry>, a2, i, v)),
          Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
            Array.swap.go(+List<SolveFast.LbEntry>, a2, Arr.Arr.pow2_u32(10n),
              U32.and(i, U32.sub(Arr.Arr.pow2_u32(10n), 1)), v,
              U32.is_lt(U32.and(i, U32.sub(Arr.Arr.pow2_u32(10n), 1)),
                U32.shr(Arr.Arr.pow2_u32(10n))))),
          Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
            Array.swap.go(+List<SolveFast.LbEntry>, a1, Arr.Arr.pow2_u32(10n), i, v,
              U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
          esw,
          Equal.trans(Array<+List<SolveFast.LbEntry>>,
            Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
              +List<SolveFast.LbEntry>,
              Array.swap.go(+List<SolveFast.LbEntry>, a2, Arr.Arr.pow2_u32(10n),
                U32.and(i, U32.sub(Arr.Arr.pow2_u32(10n), 1)), v,
                U32.is_lt(U32.and(i, U32.sub(Arr.Arr.pow2_u32(10n), 1)),
                  U32.shr(Arr.Arr.pow2_u32(10n))))),
            Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
              +List<SolveFast.LbEntry>,
              Array.swap.go(+List<SolveFast.LbEntry>, a2, Arr.Arr.pow2_u32(10n),
                i, v, U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
            Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
              +List<SolveFast.LbEntry>,
              Array.swap.go(+List<SolveFast.LbEntry>, a1, Arr.Arr.pow2_u32(10n),
                i, v, U32.is_lt(i, U32.shr(Arr.Arr.pow2_u32(10n))))),
            ec1, ec2)))), hsw)

def FLbc.set(+G: +List<+List<Nat>>, +nodup: Bool,
    a: Array<+List<SolveFast.LbEntry>>, +i: U32,
    +v: +List<SolveFast.LbEntry>,
    +hc: {Arr.Arr.u32_zero_from(10n, i) == True{} : Bool},
    +hd: Arr.Arr.Depth(+List<SolveFast.LbEntry>, 10n, a),
    +hb: FH.FH.LbcTree(G, nodup, 10n, a),
    +hv: {FH.FH.LbcListOk(G, nodup, v) == True{} : Bool}) ->
  FH.FH.LbcTree(G, nodup, 10n,
    Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
      Array.swap(+List<SolveFast.LbEntry>, a, i, v))):
  FLbc.set_dup(G, nodup, a, i, v, hc, hd, hb, hv,
    Arr.Arr.dup(+List<SolveFast.LbEntry>, a))

# ---------------------------------------------------------------------------
# Equality and store/lookup soundness
# ---------------------------------------------------------------------------

def FLbc.word_eq_go_sound(+a: +List<Nat>, +b: +List<Nat>, +same: Bool,
    +hsame: {same == Feedback.next_same(a, b) : Bool},
    +h: {SolveFast.word_eq_go(a, b, same) == True{} : Bool}) ->
  {a == b : +List<Nat>}:
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          {==}
        case Con{hb, tb}:
          Empty.absurd({Nil{} == hb <> tb : +List<Nat>},
            Logic.Proof.false_ne_true(h))
    case Con{ha, ta}:
      match b:
        case Nil{}:
          Empty.absurd({ha <> ta == Nil{} : +List<Nat>},
            Logic.Proof.false_ne_true(h))
        case Con{hb, tb}:
          match same:
            case False{}:
              Empty.absurd({ha <> ta == hb <> tb : +List<Nat>},
                Logic.Proof.false_ne_true(h))
            case True{}:
              +hnext : {Feedback.next_same(Con{ha, ta}, Con{hb, tb})
                        == True{} : Bool} =
                Equal.sym(Bool, True{},
                  Feedback.next_same(Con{ha, ta}, Con{hb, tb}), hsame)
              +eab : {ha == hb : Nat} =
                NatProof.NatPrf.is_eq_true(ha, hb, hnext)
              +et : {ta == tb : +List<Nat>} =
                FLbc.word_eq_go_sound(ta, tb, Feedback.next_same(ta, tb), {==}, h)
              Equal.trans(+List<Nat>, Con{ha, ta}, Con{hb, ta}, Con{hb, tb},
                Equal.cong(Nat, +List<Nat>, x => Con{x, ta}, ha, hb, eab),
                Equal.cong(+List<Nat>, +List<Nat>, x => Con{hb, x}, ta, tb, et))

def FLbc.word_eq_fast_sound(+a: +List<Nat>, +b: +List<Nat>,
    +h: {SolveFast.word_eq_fast(a, b) == True{} : Bool}) ->
  {a == b : +List<Nat>}:
  +e : {Feedback.word_eq(a, b) == True{} : Bool} =
    Equal.trans(Bool, Feedback.word_eq(a, b), SolveFast.word_eq_fast(a, b),
      True{},
      Equal.sym(Bool, SolveFast.word_eq_fast(a, b), Feedback.word_eq(a, b),
        FG.FG.word_eq_fast_eq(a, b)),
      h)
  CoverList.Cover.word_eq_true(a, b, e)

def FLbc.cword_same_words(a: SolveFast.CWord, b: SolveFast.CWord,
    +h: {SolveFast.cword_same(a, b) == True{} : Bool}) ->
  {SolveFast.cword_w(a) == SolveFast.cword_w(b) : +List<Nat>}:
  match a:
    case SolveFast.CWord{ci, grow, +wa}:
      match b:
        case SolveFast.CWord{ci2, grow2, +wb}:
          +hw : {SolveFast.word_eq_fast(wa, wb) == True{} : Bool} =
            Logic.Proof.and_true_r(U32.is_eq(ci, ci2),
              SolveFast.word_eq_fast(wa, wb), h)
          FLbc.word_eq_fast_sound(wa, wb, hw)

def FLbc.cwords_eq_words(+a: +List<SolveFast.CWord>,
    +b: +List<SolveFast.CWord>,
    +h: {SolveFast.cwords_eq(a, b) == True{} : Bool}) ->
  {SolveFast.cwords_words(a) == SolveFast.cwords_words(b)
   : +List<+List<Nat>>}:
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          {==}
        case Con{cb, tb}:
          Empty.absurd(
            {SolveFast.cwords_words(Nil{})
             == SolveFast.cwords_words(Con{cb, tb}) : +List<+List<Nat>>},
            Logic.Proof.false_ne_true(h))
    case Con{ca, ta}:
      match ca:
        case SolveFast.CWord{cia, ga, +wa}:
          match b:
            case Nil{}:
              Empty.absurd(
                {SolveFast.cwords_words(Con{ca, ta})
                 == SolveFast.cwords_words(Nil{}) : +List<+List<Nat>>},
                Logic.Proof.false_ne_true(h))
            case Con{cb, tb}:
              match cb:
                case SolveFast.CWord{cib, gb, +wb}:
                  +hh : {SolveFast.cword_same(ca, cb) == True{} : Bool} =
                    Logic.Proof.and_true_l(SolveFast.cword_same(ca, cb),
                      SolveFast.cwords_eq(ta, tb), h)
                  +ht : {SolveFast.cwords_eq(ta, tb) == True{} : Bool} =
                    Logic.Proof.and_true_r(SolveFast.cword_same(ca, cb),
                      SolveFast.cwords_eq(ta, tb), h)
                  +eh : {wa == wb : +List<Nat>} =
                    FLbc.cword_same_words(ca, cb, hh)
                  +et : {SolveFast.cwords_words(ta) == SolveFast.cwords_words(tb)
                         : +List<+List<Nat>>} =
                    FLbc.cwords_eq_words(ta, tb, ht)
                  Equal.trans(+List<+List<Nat>>,
                    wa <> SolveFast.cwords_words(ta),
                    wb <> SolveFast.cwords_words(ta),
                    wb <> SolveFast.cwords_words(tb),
                    Equal.cong(+List<Nat>, +List<+List<Nat>>,
                      l => l <> SolveFast.cwords_words(ta), wa, wb, eh),
                    Equal.cong(+List<+List<Nat>>, +List<+List<Nat>>,
                      r => wb <> r,
                      SolveFast.cwords_words(ta), SolveFast.cwords_words(tb), et))

def FLbc.hit_code(m: SolveFast.LbHit) -> Nat:
  match m:
    case SolveFast.LbMiss{}:
      0n
    case SolveFast.LbCached{clb}:
      1n+clb

def FLbc.hit_disc(m: SolveFast.LbHit) -> Type:
  match m:
    case SolveFast.LbMiss{}:
      Unit
    case SolveFast.LbCached{clb}:
      Empty

def FLbc.miss_ne_cached(+clb: Nat,
    +e: {SolveFast.LbMiss{} == SolveFast.LbCached{clb} : SolveFast.LbHit}) ->
  Empty:
  %e : FLbc.hit_disc(_)
  Unit{}

def FLbc.cached_clb_eq(+a: Nat, +b: Nat,
    +e: {SolveFast.LbCached{a} == SolveFast.LbCached{b} : SolveFast.LbHit}) ->
  {a == b : Nat}:
  NatProof.NatPrf.pred_succ(a, b,
    Equal.cong(SolveFast.LbHit, Nat, FLbc.hit_code,
      SolveFast.LbCached{a}, SolveFast.LbCached{b}, e))

def FLbc.cached_cap_eq(le: Bool, +clb0: Nat, +clb: Nat,
    +e: {SolveFast.lb_cached_cap(le, clb0) == SolveFast.LbCached{clb}
         : SolveFast.LbHit}) ->
  {clb0 == clb : Nat}:
  match le:
    case True{}:
      FLbc.cached_clb_eq(clb0, clb, e)
    case False{}:
      Empty.absurd({clb0 == clb : Nat}, FLbc.miss_ne_cached(clb, e))

def FLbc.cached_if_eq(exact: Bool, +cap: Nat, +clb0: Nat, +clb: Nat,
    +e: {SolveFast.lb_cached_if(exact, cap, clb0) == SolveFast.LbCached{clb}
         : SolveFast.LbHit}) ->
  {clb0 == clb : Nat}:
  match exact:
    case True{}:
      FLbc.cached_clb_eq(clb0, clb, e)
    case False{}:
      FLbc.cached_cap_eq(Nat.is_le(cap, clb0), clb0, clb, e)

def FLbc.cwords_and_clb_transport(+G: +List<+List<Nat>>, +nodup: Bool,
    +ws: +List<SolveFast.CWord>, +ews: +List<SolveFast.CWord>,
    +clb0: Nat, +clb: Nat,
    +ew: {SolveFast.cwords_words(ws) == SolveFast.cwords_words(ews)
          : +List<+List<Nat>>},
    +ec: {clb0 == clb : Nat},
    +h: {LB2.LB2.clb_ok_b(G, nodup, SolveFast.cwords_words(ews), clb0)
         == True{} : Bool}) ->
  {LB2.LB2.clb_ok_b(G, nodup, SolveFast.cwords_words(ws), clb)
   == True{} : Bool}:
  +e1 = Equal.cong(Nat, Bool,
    c => LB2.LB2.clb_ok_b(G, nodup, SolveFast.cwords_words(ws), c),
    clb, clb0, Equal.sym(Nat, clb0, clb, ec))
  +e2 = Equal.cong(+List<+List<Nat>>, Bool,
    w => LB2.LB2.clb_ok_b(G, nodup, w, clb0),
    SolveFast.cwords_words(ws), SolveFast.cwords_words(ews), ew)
  Equal.trans(Bool,
    LB2.LB2.clb_ok_b(G, nodup, SolveFast.cwords_words(ws), clb),
    LB2.LB2.clb_ok_b(G, nodup, SolveFast.cwords_words(ws), clb0),
    True{},
    e1,
    Equal.trans(Bool,
      LB2.LB2.clb_ok_b(G, nodup, SolveFast.cwords_words(ws), clb0),
      LB2.LB2.clb_ok_b(G, nodup, SolveFast.cwords_words(ews), clb0),
      True{}, e2, h))

def FLbc.miss_cons_ok(eq: Bool, +G: +List<+List<Nat>>, +nodup: Bool,
    +ws: +List<SolveFast.CWord>, +ews: +List<SolveFast.CWord>,
    +clb0: Nat, +exact: Bool, +cap: Nat, +clb: Nat,
    +rest: +List<SolveFast.LbEntry>,
    +eec: {eq == SolveFast.cwords_eq(ws, ews) : Bool},
    +he: {FH.FH.LbEntryOk(G, nodup,
            SolveFast.LbEntry{ews, clb0, exact}) == True{} : Bool},
    k: {SolveFast.lb_lookup_miss(ws, rest, cap)
        == SolveFast.LbCached{clb} : SolveFast.LbHit} ->
       {LB2.LB2.clb_ok_b(G, nodup, SolveFast.cwords_words(ws), clb)
        == True{} : Bool},
    +heq: {SolveFast.lb_choose(eq,
             SolveFast.lb_cached_if(exact, cap, clb0),
             SolveFast.lb_lookup_miss(ws, rest, cap))
           == SolveFast.LbCached{clb} : SolveFast.LbHit}) ->
  {LB2.LB2.clb_ok_b(G, nodup, SolveFast.cwords_words(ws), clb)
   == True{} : Bool}:
  match eq:
    case True{}:
      +ec = FLbc.cached_if_eq(exact, cap, clb0, clb, heq)
      +ew = FLbc.cwords_eq_words(ws, ews,
              Equal.sym(Bool, True{}, SolveFast.cwords_eq(ws, ews), eec))
      FLbc.cwords_and_clb_transport(G, nodup, ws, ews, clb0, clb, ew, ec, he)
    case False{}:
      k(heq)

def FLbc.miss_ok(+G: +List<+List<Nat>>, +nodup: Bool,
    +ws: +List<SolveFast.CWord>, +es: +List<SolveFast.LbEntry>,
    +cap: Nat, +clb: Nat,
    +hl: {FH.FH.LbcListOk(G, nodup, es) == True{} : Bool},
    +heq: {SolveFast.lb_lookup_miss(ws, es, cap)
           == SolveFast.LbCached{clb} : SolveFast.LbHit}) ->
  {LB2.LB2.clb_ok_b(G, nodup, SolveFast.cwords_words(ws), clb)
   == True{} : Bool}:
  match es:
    case Nil{}:
      Empty.absurd(
        {LB2.LB2.clb_ok_b(G, nodup, SolveFast.cwords_words(ws), clb)
         == True{} : Bool}, FLbc.miss_ne_cached(clb, heq))
    case Con{e, rest}:
      match e:
        case SolveFast.LbEntry{ews, clb0, exact}:
          +he : {FH.FH.LbEntryOk(G, nodup,
                   SolveFast.LbEntry{ews, clb0, exact}) == True{} : Bool} =
            Logic.Proof.and_true_l(
              FH.FH.LbEntryOk(G, nodup, SolveFast.LbEntry{ews, clb0, exact}),
              FH.FH.LbcListOk(G, nodup, rest), hl)
          +hrest : {FH.FH.LbcListOk(G, nodup, rest) == True{} : Bool} =
            Logic.Proof.and_true_r(
              FH.FH.LbEntryOk(G, nodup, SolveFast.LbEntry{ews, clb0, exact}),
              FH.FH.LbcListOk(G, nodup, rest), hl)
          FLbc.miss_cons_ok(SolveFast.cwords_eq(ws, ews), G, nodup, ws, ews,
            clb0, exact, cap, clb, rest, {==}, he,
            e2 => FLbc.miss_ok(G, nodup, ws, rest, cap, clb, hrest, e2), heq)

def FLbc.lookup_ok(+G: +List<+List<Nat>>, +nodup: Bool,
    +ws: +List<SolveFast.CWord>, +es: +List<SolveFast.LbEntry>,
    +cap: Nat, +clb: Nat,
    +hl: {FH.FH.LbcListOk(G, nodup, es) == True{} : Bool},
    +heq: {SolveFast.lb_lookup(ws, es, cap)
           == SolveFast.LbCached{clb} : SolveFast.LbHit}) ->
  {LB2.LB2.clb_ok_b(G, nodup, SolveFast.cwords_words(ws), clb)
   == True{} : Bool}:
  FLbc.miss_ok(G, nodup, ws, es, cap, clb, hl, heq)

def FLbc.store_entry_ok(eq: Bool, +G: +List<+List<Nat>>, +nodup: Bool,
    +ws: +List<SolveFast.CWord>, +clb: Nat, +exact: Bool,
    +ews: +List<SolveFast.CWord>, +clb0: Nat, +exact0: Bool,
    +rest: +List<SolveFast.LbEntry>,
    k: Unit -> +List<SolveFast.LbEntry>,
    +hnew: {FH.FH.LbEntryOk(G, nodup,
              SolveFast.LbEntry{ws, clb, exact}) == True{} : Bool},
    +he: {FH.FH.LbEntryOk(G, nodup,
            SolveFast.LbEntry{ews, clb0, exact0}) == True{} : Bool},
    +hk: {FH.FH.LbcListOk(G, nodup, k(Unit{})) == True{} : Bool},
    +hrest: {FH.FH.LbcListOk(G, nodup, rest) == True{} : Bool}) ->
  {FH.FH.LbcListOk(G, nodup,
     SolveFast.lb_store_entry(eq, ws, clb, exact, ews, clb0, exact0, rest, k))
   == True{} : Bool}:
  match eq:
    case True{}:
      FH.FH.bool_and_intro(FH.FH.LbEntryOk(G, nodup,
          SolveFast.LbEntry{ws, clb, exact}),
        FH.FH.LbcListOk(G, nodup, rest), hnew, hrest)
    case False{}:
      FH.FH.bool_and_intro(FH.FH.LbEntryOk(G, nodup,
          SolveFast.LbEntry{ews, clb0, exact0}),
        FH.FH.LbcListOk(G, nodup, k(Unit{})), he, hk)

def FLbc.store_ok(+G: +List<+List<Nat>>, +nodup: Bool,
    +ws: +List<SolveFast.CWord>, +clb: Nat, +exact: Bool,
    +es: +List<SolveFast.LbEntry>,
    +hnew: {FH.FH.LbEntryOk(G, nodup,
              SolveFast.LbEntry{ws, clb, exact}) == True{} : Bool},
    +hold: {FH.FH.LbcListOk(G, nodup, es) == True{} : Bool}) ->
  {FH.FH.LbcListOk(G, nodup,
     SolveFast.lb_store(ws, clb, exact, es)) == True{} : Bool}:
  match es:
    case Nil{}:
      FH.FH.bool_and_intro(FH.FH.LbEntryOk(G, nodup,
          SolveFast.LbEntry{ws, clb, exact}),
        FH.FH.LbcListOk(G, nodup, Nil{}), hnew, {==})
    case Con{e, rest}:
      match e:
        case SolveFast.LbEntry{ews, clb0, exact0}:
          +he : {FH.FH.LbEntryOk(G, nodup,
                   SolveFast.LbEntry{ews, clb0, exact0}) == True{} : Bool} =
            Logic.Proof.and_true_l(
              FH.FH.LbEntryOk(G, nodup, SolveFast.LbEntry{ews, clb0, exact0}),
              FH.FH.LbcListOk(G, nodup, rest), hold)
          +hrest : {FH.FH.LbcListOk(G, nodup, rest) == True{} : Bool} =
            Logic.Proof.and_true_r(
              FH.FH.LbEntryOk(G, nodup, SolveFast.LbEntry{ews, clb0, exact0}),
              FH.FH.LbcListOk(G, nodup, rest), hold)
          FLbc.store_entry_ok(SolveFast.cwords_eq(ws, ews), G, nodup, ws, clb,
            exact, ews, clb0, exact0, rest,
            _ => SolveFast.lb_store(ws, clb, exact, rest), hnew, he,
            FLbc.store_ok(G, nodup, ws, clb, exact, rest, hnew, hrest), hrest)

def FLbc.set_ok_d(+G: +List<+List<Nat>>, +nodup: Bool, +d: Nat,
    a: Array<+List<SolveFast.LbEntry>>, +n: U32, +i: U32,
    +v: +List<SolveFast.LbEntry>, z: Bool,
    +h: Arr.Arr.DPair<FH.FH.LbcTree(G, nodup, d, a),
           Arr.Arr.Depth(+List<SolveFast.LbEntry>, d, a)>,
    +hv: {FH.FH.LbcListOk(G, nodup, v) == True{} : Bool}) ->
  Arr.Arr.DPair<
    FH.FH.LbcTree(G, nodup, d, SolveFast.lb_write_at(a, n, i, v, z)),
    Arr.Arr.Depth(+List<SolveFast.LbEntry>, d,
      SolveFast.lb_write_at(a, n, i, v, z))>:
  match d a z:
    case 0n ALeaf{old} _:
      Arr.DPair{hv, Unit{}}
    case 1n++p ANode{xs, ys} True{}:
      +lt = Arr.Arr.dpair_l(FH.FH.LbcTree(G, nodup, 1n+p, ANode{xs, ys}),
              Arr.Arr.Depth(+List<SolveFast.LbEntry>, 1n+p, ANode{xs, ys}), h)
      +dt = Arr.Arr.dpair_r(FH.FH.LbcTree(G, nodup, 1n+p, ANode{xs, ys}),
              Arr.Arr.Depth(+List<SolveFast.LbEntry>, 1n+p, ANode{xs, ys}), h)
      +hx = Arr.Arr.dpair_l(FH.FH.LbcTree(G, nodup, p, xs),
              FH.FH.LbcTree(G, nodup, p, ys), lt)
      +hy = Arr.Arr.dpair_r(FH.FH.LbcTree(G, nodup, p, xs),
              FH.FH.LbcTree(G, nodup, p, ys), lt)
      +dx = Arr.Arr.dpair_l(Arr.Arr.Depth(+List<SolveFast.LbEntry>, p, xs),
              Arr.Arr.Depth(+List<SolveFast.LbEntry>, p, ys), dt)
      +dy = Arr.Arr.dpair_r(Arr.Arr.Depth(+List<SolveFast.LbEntry>, p, xs),
              Arr.Arr.Depth(+List<SolveFast.LbEntry>, p, ys), dt)
      +sub = FLbc.set_ok_d(G, nodup, p, xs, U32.shr(n), i, v,
               U32.is_lt(i, U32.shr(U32.shr(n))), Arr.DPair{hx, dx}, hv)
      Arr.DPair{
        Arr.DPair{
          Arr.Arr.dpair_l(
            FH.FH.LbcTree(G, nodup, p,
              SolveFast.lb_write_at(xs, U32.shr(n), i, v,
                U32.is_lt(i, U32.shr(U32.shr(n))))),
            Arr.Arr.Depth(+List<SolveFast.LbEntry>, p,
              SolveFast.lb_write_at(xs, U32.shr(n), i, v,
                U32.is_lt(i, U32.shr(U32.shr(n))))), sub),
          hy},
        Arr.DPair{
          Arr.Arr.dpair_r(
            FH.FH.LbcTree(G, nodup, p,
              SolveFast.lb_write_at(xs, U32.shr(n), i, v,
                U32.is_lt(i, U32.shr(U32.shr(n))))),
            Arr.Arr.Depth(+List<SolveFast.LbEntry>, p,
              SolveFast.lb_write_at(xs, U32.shr(n), i, v,
                U32.is_lt(i, U32.shr(U32.shr(n))))), sub),
          dy}}
    case 1n++p ANode{xs, ys} False{}:
      +lt = Arr.Arr.dpair_l(FH.FH.LbcTree(G, nodup, 1n+p, ANode{xs, ys}),
              Arr.Arr.Depth(+List<SolveFast.LbEntry>, 1n+p, ANode{xs, ys}), h)
      +dt = Arr.Arr.dpair_r(FH.FH.LbcTree(G, nodup, 1n+p, ANode{xs, ys}),
              Arr.Arr.Depth(+List<SolveFast.LbEntry>, 1n+p, ANode{xs, ys}), h)
      +hx = Arr.Arr.dpair_l(FH.FH.LbcTree(G, nodup, p, xs),
              FH.FH.LbcTree(G, nodup, p, ys), lt)
      +hy = Arr.Arr.dpair_r(FH.FH.LbcTree(G, nodup, p, xs),
              FH.FH.LbcTree(G, nodup, p, ys), lt)
      +dx = Arr.Arr.dpair_l(Arr.Arr.Depth(+List<SolveFast.LbEntry>, p, xs),
              Arr.Arr.Depth(+List<SolveFast.LbEntry>, p, ys), dt)
      +dy = Arr.Arr.dpair_r(Arr.Arr.Depth(+List<SolveFast.LbEntry>, p, xs),
              Arr.Arr.Depth(+List<SolveFast.LbEntry>, p, ys), dt)
      +sub = FLbc.set_ok_d(G, nodup, p, ys, U32.shr(n), U32.sub(i, U32.shr(n)),
               v, U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))),
               Arr.DPair{hy, dy}, hv)
      Arr.DPair{
        Arr.DPair{
          hx,
          Arr.Arr.dpair_l(
            FH.FH.LbcTree(G, nodup, p,
              SolveFast.lb_write_at(ys, U32.shr(n), U32.sub(i, U32.shr(n)), v,
                U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))))),
            Arr.Arr.Depth(+List<SolveFast.LbEntry>, p,
              SolveFast.lb_write_at(ys, U32.shr(n), U32.sub(i, U32.shr(n)), v,
                U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))))),
            sub)},
        Arr.DPair{
          dx,
          Arr.Arr.dpair_r(
            FH.FH.LbcTree(G, nodup, p,
              SolveFast.lb_write_at(ys, U32.shr(n), U32.sub(i, U32.shr(n)), v,
                U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))))),
            Arr.Arr.Depth(+List<SolveFast.LbEntry>, p,
              SolveFast.lb_write_at(ys, U32.shr(n), U32.sub(i, U32.shr(n)), v,
                U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))))),
            sub)}}
    case 0n ANode{xs, ys} _:
      Empty.absurd(
        Arr.Arr.DPair<
          FH.FH.LbcTree(G, nodup, 0n,
            SolveFast.lb_write_at(ANode{xs, ys}, n, i, v, z)),
          Arr.Arr.Depth(+List<SolveFast.LbEntry>, 0n,
            SolveFast.lb_write_at(ANode{xs, ys}, n, i, v, z))>,
        Arr.Arr.dpair_r(FH.FH.LbcTree(G, nodup, 0n, ANode{xs, ys}),
          Arr.Arr.Depth(+List<SolveFast.LbEntry>, 0n, ANode{xs, ys}), h))
    case 1n++p ALeaf{old} _:
      Empty.absurd(
        Arr.Arr.DPair<
          FH.FH.LbcTree(G, nodup, 1n+p,
            SolveFast.lb_write_at(ALeaf{old}, n, i, v, z)),
          Arr.Arr.Depth(+List<SolveFast.LbEntry>, 1n+p,
            SolveFast.lb_write_at(ALeaf{old}, n, i, v, z))>,
        Arr.Arr.dpair_l(FH.FH.LbcTree(G, nodup, 1n+p, ALeaf{old}),
          Arr.Arr.Depth(+List<SolveFast.LbEntry>, 1n+p, ALeaf{old}), h))

def FLbc.write_ok(+G: +List<+List<Nat>>, +nodup: Bool,
    a: Array<+List<SolveFast.LbEntry>>, +i: U32,
    +v: +List<SolveFast.LbEntry>,
    +h: FH.FH.LbcOk(G, nodup, a),
    +hv: {FH.FH.LbcListOk(G, nodup, v) == True{} : Bool}) ->
  FH.FH.LbcOk(G, nodup, SolveFast.lb_write(a, i, v)):
  FLbc.set_ok_d(G, nodup, 10n, a, 1024, i, v, U32.is_lt(i, 512), h, hv)

def FLbc.lbc_ok_tree10(+G: +List<+List<Nat>>, +nodup: Bool,
    -a: Array<+List<SolveFast.LbEntry>>, +h: FH.FH.LbcOk(G, nodup, a)) ->
  FH.FH.LbcTree(G, nodup, 10n, a):
  FH.FH.lbc_ok_tree(G, nodup, a, h)

def FLbc.lbc_ok_depth10(+G: +List<+List<Nat>>, +nodup: Bool,
    -a: Array<+List<SolveFast.LbEntry>>, +h: FH.FH.LbcOk(G, nodup, a)) ->
  Arr.Arr.Depth(+List<SolveFast.LbEntry>, 10n, a):
  FH.FH.lbc_ok_depth(G, nodup, a, h)

def FLbc.lbc_ok_get(+G: +List<+List<Nat>>, +nodup: Bool,
    -a: Array<+List<SolveFast.LbEntry>>, +i: U32,
    +hc: {Arr.Arr.u32_zero_from(10n, i) == True{} : Bool},
    +h: FH.FH.LbcOk(G, nodup, a),
    dp: &a1: Array<+List<SolveFast.LbEntry>> ->
        &a2: Array<+List<SolveFast.LbEntry>> ->
        {a1 == a : Array<+List<SolveFast.LbEntry>>}
        & {a2 == a1 : Array<+List<SolveFast.LbEntry>>}) ->
  Arr.Arr.DPair<
    {FH.FH.LbcListOk(G, nodup,
       Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
         +List<SolveFast.LbEntry>,
         Array.get(+List<SolveFast.LbEntry>, a, i))) == True{} : Bool},
    FH.FH.LbcOk(G, nodup,
      Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
        +List<SolveFast.LbEntry>,
        Array.get(+List<SolveFast.LbEntry>, a, i)))>:
  (a1, dp2) = dp
  (a2, pe) = dp2
  (+ea1, +ea2) = pe
  +htree = FLbc.lbc_ok_tree10(G, nodup, a, h)
  +hd = FLbc.lbc_ok_depth10(G, nodup, a, h)
  +htree1 = FH.FH.lbc_tree_transport(G, nodup, 10n, a, a1,
              Equal.sym(Array<+List<SolveFast.LbEntry>>, a1, a, ea1), htree)
  +hd1 = Arr.Arr.depth_transport(+List<SolveFast.LbEntry>, 10n, a, a1,
           Equal.sym(Array<+List<SolveFast.LbEntry>>, a1, a, ea1), hd)
  +hd2 = Arr.Arr.depth_transport(+List<SolveFast.LbEntry>, 10n, a1, a2,
           Equal.sym(Array<+List<SolveFast.LbEntry>>, a2, a1, ea2), hd1)
  +hbucket = FLbc.get(G, nodup, a1, i, hc, htree1, hd1)
  +egf = Arr.Arr.get_fst(+List<SolveFast.LbEntry>, 10n, a2, i, hd2)
  +ea2a : {a2 == a : Array<+List<SolveFast.LbEntry>>} =
    Equal.trans(Array<+List<SolveFast.LbEntry>>, a2, a1, a, ea2, ea1)
  +haa2 : {a == a2 : Array<+List<SolveFast.LbEntry>>} =
    Equal.sym(Array<+List<SolveFast.LbEntry>>, a2, a, ea2a)
  +htree2 = FH.FH.lbc_tree_transport(G, nodup, 10n, a, a2, haa2, htree)
  +htree2g = FH.FH.lbc_tree_transport(G, nodup, 10n, a2,
               Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
                 +List<SolveFast.LbEntry>,
                 Array.get(+List<SolveFast.LbEntry>, a2, i)),
               Equal.sym(Array<+List<SolveFast.LbEntry>>,
                 Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
                   +List<SolveFast.LbEntry>,
                   Array.get(+List<SolveFast.LbEntry>, a2, i)), a2, egf),
               htree2)
  +hg2 = Arr.Arr.depth_transport(+List<SolveFast.LbEntry>, 10n, a2,
           Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.get(+List<SolveFast.LbEntry>, a2, i)),
           Equal.sym(Array<+List<SolveFast.LbEntry>>,
             Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
               +List<SolveFast.LbEntry>,
               Array.get(+List<SolveFast.LbEntry>, a2, i)), a2, egf),
           Arr.Arr.depth_transport(+List<SolveFast.LbEntry>, 10n, a, a2,
             haa2, hd))
  +econg : {Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
              +List<SolveFast.LbEntry>,
              Array.get(+List<SolveFast.LbEntry>, a2, i))
            == Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
                 +List<SolveFast.LbEntry>,
                 Array.get(+List<SolveFast.LbEntry>, a, i))
            : Array<+List<SolveFast.LbEntry>>} =
    Equal.cong(Array<+List<SolveFast.LbEntry>>,
      Array<+List<SolveFast.LbEntry>>,
      x => Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
             +List<SolveFast.LbEntry>,
             Array.get(+List<SolveFast.LbEntry>, x, i)),
      a2, a, ea2a)
  +hb_t : {FH.FH.LbcListOk(G, nodup,
             Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
               +List<SolveFast.LbEntry>,
               Array.get(+List<SolveFast.LbEntry>, a, i))) == True{} : Bool} =
    FLbc.list_ok_transport(G, nodup,
      Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
        Array.get(+List<SolveFast.LbEntry>, a1, i)),
      Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
        Array.get(+List<SolveFast.LbEntry>, a, i)),
      Equal.cong(Array<+List<SolveFast.LbEntry>>, +List<SolveFast.LbEntry>,
        x => Arr.Arr.snd(Array<+List<SolveFast.LbEntry>>,
               +List<SolveFast.LbEntry>,
               Array.get(+List<SolveFast.LbEntry>, x, i)),
        a1, a, ea1), hbucket)
  Arr.DPair{hb_t,
    Arr.DPair{
      FH.FH.lbc_tree_transport(G, nodup, 10n,
        Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
          +List<SolveFast.LbEntry>,
          Array.get(+List<SolveFast.LbEntry>, a2, i)),
        Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
          +List<SolveFast.LbEntry>,
          Array.get(+List<SolveFast.LbEntry>, a, i)),
        econg, htree2g),
      Arr.Arr.depth_transport(+List<SolveFast.LbEntry>, 10n,
        Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
          +List<SolveFast.LbEntry>,
          Array.get(+List<SolveFast.LbEntry>, a2, i)),
        Arr.Arr.fst(Array<+List<SolveFast.LbEntry>>,
          +List<SolveFast.LbEntry>,
          Array.get(+List<SolveFast.LbEntry>, a, i)),
        econg, hg2)}}
