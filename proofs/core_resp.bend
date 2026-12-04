# The response-cell fill: correctness of `src/core/resp.bend`.
#
# The response cells of one guess row hold `base3(Feedback.feedback(G[g],
# C[ci]))`, the base-3 code the count machine's packed table stores in a byte.
# `RS.resp_of` computes that code from the certified 2-bit feedback encoder
# (`SolveFast.feedback_code5`), so the proof has two layers:
#
# 1. the digit arithmetic: the 2-bit fields of the encoder, mapped to the
#    prototype's base-3 digits (gray 0, green 1, yellow 2) and folded with
#    additions only, equal `DC.base3` of the feedback list;
# 2. the fill loop: it writes those codes at the flat slots `4*tb + ci` and
#    zeros the padding of the last word, so every response cell is a byte and
#    the table's `PT.RspCells`/`PT.AllBytes` input contract holds.
import Base
import ../src/core/resp.bend as RS
import ../src/feedback.bend as Feedback
import ../src/solve_fast.bend as SolveFast
import ./core_dcount.bend as DCD
import ./core_list.bend as CS
import ./core_nat.bend as CN
import ./core_fill.bend as FL
import ./core_store.bend as CM
import ./core_write.bend as CW
import ./core_swapv.bend as X
import ./core_pack_tbl.bend as PT
import ./core_region.bend as CR
import ./core_bound.bend as BD
import ./core_index.bend as IX
import ./core_natlist.bend as CNL
import ./fast_fb5.bend as FF5
import ./fast_tbl.bend as FT
import ./nat.bend as NatProof
import ./logic.bend as Logic
import ./array.bend as Arr
import ./classbound_nat.bend as CB
import ./cover.bend as Cover

# ---------------------------------------------------------------------------
# `times3` is `q + (q + q)`
# ---------------------------------------------------------------------------
#
# `DC.times3` is the structural `3 + times3(p)` recursion the spec uses;
# `RS.mul3` is `q + (q + q)`, the shape the runtime adds with.  The two agree.

def RP.times3_add3(+q: Nat) ->
  {DCD.DC.times3(q) == Nat.add(q, Nat.add(q, q)) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      +ih : {DCD.DC.times3(p) == Nat.add(p, Nat.add(p, p)) : Nat} =
        RP.times3_add3(p)
      +e1 : {DCD.DC.times3(1n+p)
             == Nat.add(3n, Nat.add(p, Nat.add(p, p))) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(3n, z), DCD.DC.times3(p),
          Nat.add(p, Nat.add(p, p)), ih)
      +e2 : {Nat.add(3n, Nat.add(p, Nat.add(p, p)))
             == Nat.add(1n, Nat.add(1n, Nat.add(1n,
                  Nat.add(p, Nat.add(p, p))))) : Nat} =
        {==}
      +eA : {Nat.add(1n+p, 1n+p)
             == Nat.add(1n, Nat.add(1n, Nat.add(p, p))) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.add(p, 1n+p),
          Nat.add(1n, Nat.add(p, p)), NatProof.NatPrf.add_succ(p, p))
      +eB : {Nat.add(1n+p, Nat.add(1n+p, 1n+p))
             == Nat.add(1n, Nat.add(p, Nat.add(1n,
                  Nat.add(1n, Nat.add(p, p))))) : Nat} =
        Equal.trans(Nat,
          Nat.add(1n+p, Nat.add(1n+p, 1n+p)),
          Nat.add(1n, Nat.add(p, Nat.add(1n+p, 1n+p))),
          Nat.add(1n, Nat.add(p, Nat.add(1n, Nat.add(1n, Nat.add(p, p))))),
          {==},
          Equal.cong(Nat, Nat, z => Nat.add(1n, Nat.add(p, z)),
            Nat.add(1n+p, 1n+p), Nat.add(1n, Nat.add(1n, Nat.add(p, p))),
            eA))
      +eC : {Nat.add(p, Nat.add(1n, Nat.add(1n, Nat.add(p, p))))
             == Nat.add(1n, Nat.add(p, Nat.add(1n, Nat.add(p, p)))) : Nat} =
        NatProof.NatPrf.add_succ(p, Nat.add(1n, Nat.add(p, p)))
      +eD : {Nat.add(p, Nat.add(1n, Nat.add(p, p)))
             == Nat.add(1n, Nat.add(p, Nat.add(p, p))) : Nat} =
        NatProof.NatPrf.add_succ(p, Nat.add(p, p))
      +eE : {Nat.add(1n+p, Nat.add(1n+p, 1n+p))
             == Nat.add(1n, Nat.add(1n, Nat.add(1n,
                  Nat.add(p, Nat.add(p, p))))) : Nat} =
        Equal.trans(Nat,
          Nat.add(1n+p, Nat.add(1n+p, 1n+p)),
          Nat.add(1n, Nat.add(p, Nat.add(1n, Nat.add(1n, Nat.add(p, p))))),
          Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(p, Nat.add(p, p))))),
          eB,
          Equal.trans(Nat,
            Nat.add(1n, Nat.add(p, Nat.add(1n, Nat.add(1n, Nat.add(p, p))))),
            Nat.add(1n, Nat.add(1n, Nat.add(p, Nat.add(1n, Nat.add(p, p))))),
            Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(p, Nat.add(p, p))))),
            Equal.cong(Nat, Nat, z => Nat.add(1n, z),
              Nat.add(p, Nat.add(1n, Nat.add(1n, Nat.add(p, p)))),
              Nat.add(1n, Nat.add(p, Nat.add(1n, Nat.add(p, p)))), eC),
            Equal.cong(Nat, Nat, z => Nat.add(1n, Nat.add(1n, z)),
              Nat.add(p, Nat.add(1n, Nat.add(p, p))),
              Nat.add(1n, Nat.add(p, Nat.add(p, p))), eD)))
      Equal.trans(Nat, DCD.DC.times3(1n+p),
        Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(p, Nat.add(p, p))))),
        Nat.add(1n+p, Nat.add(1n+p, 1n+p)),
        Equal.trans(Nat, DCD.DC.times3(1n+p),
          Nat.add(3n, Nat.add(p, Nat.add(p, p))),
          Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(p, Nat.add(p, p))))),
          e1, e2),
        Equal.sym(Nat, Nat.add(1n+p, Nat.add(1n+p, 1n+p)),
          Nat.add(1n, Nat.add(1n, Nat.add(1n, Nat.add(p, Nat.add(p, p))))),
          eE))

# `mul3` on a `from_nat` value.
def RP.mul3_from_nat(+q: Nat) ->
  {RS.mul3(U32.from_nat(q)) == U32.from_nat(Nat.add(q, Nat.add(q, q))) : U32}:
  Equal.trans(U32,
    RS.mul3(U32.from_nat(q)),
    U32.add(U32.from_nat(q), U32.from_nat(Nat.add(q, q))),
    U32.from_nat(Nat.add(q, Nat.add(q, q))),
    Equal.cong(U32, U32, z => U32.add(U32.from_nat(q), z),
      U32.add(U32.from_nat(q), U32.from_nat(q)),
      U32.from_nat(Nat.add(q, q)),
      FT.FT.u32_add_from_nat(q, q)),
    FT.FT.u32_add_from_nat(q, Nat.add(q, q)))

# ---------------------------------------------------------------------------
# The five 2-bit fields, mapped to the base-3 digits
# ---------------------------------------------------------------------------
#
# `FF5.encode_and_slotj` extracts field `j` of `encode_fb5` with the mask of
# the other fields; with the field's own mask it *is* the field.  After the
# colour case split the digit map and the extract are closed computations.

def RP.dig0(+c0: Feedback.Color, +c1: Feedback.Color,
    +c2: Feedback.Color, +c3: Feedback.Color, +c4: Feedback.Color) ->
  {RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3))
   == U32.from_nat(DCD.DC.fbnum(c0)) : U32}:
  match c0:
    case Feedback.Gray{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3) == U32.and(SolveFast.col_u32(c0, 1, 2), 3) : U32} =
        FF5.FF5.encode_and_slot0(c0, c1, c2, c3, c4, 3,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(z), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3), U32.and(SolveFast.col_u32(c0, 1, 2), 3), e)
    case Feedback.Yellow{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3) == U32.and(SolveFast.col_u32(c0, 1, 2), 3) : U32} =
        FF5.FF5.encode_and_slot0(c0, c1, c2, c3, c4, 3,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(z), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3), U32.and(SolveFast.col_u32(c0, 1, 2), 3), e)
    case Feedback.Green{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3) == U32.and(SolveFast.col_u32(c0, 1, 2), 3) : U32} =
        FF5.FF5.encode_and_slot0(c0, c1, c2, c3, c4, 3,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(z), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3), U32.and(SolveFast.col_u32(c0, 1, 2), 3), e)

def RP.dig1(+c0: Feedback.Color, +c1: Feedback.Color,
    +c2: Feedback.Color, +c3: Feedback.Color, +c4: Feedback.Color) ->
  {RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n))
   == U32.from_nat(DCD.DC.fbnum(c1)) : U32}:
  match c1:
    case Feedback.Gray{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12) == U32.and(SolveFast.col_u32(c1, 4, 8), 12) : U32} =
        FF5.FF5.encode_and_slot1(c0, c1, c2, c3, c4, 12,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(U32.shrn(z, 2n)), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), U32.and(SolveFast.col_u32(c1, 4, 8), 12), e)
    case Feedback.Yellow{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12) == U32.and(SolveFast.col_u32(c1, 4, 8), 12) : U32} =
        FF5.FF5.encode_and_slot1(c0, c1, c2, c3, c4, 12,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(U32.shrn(z, 2n)), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), U32.and(SolveFast.col_u32(c1, 4, 8), 12), e)
    case Feedback.Green{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12) == U32.and(SolveFast.col_u32(c1, 4, 8), 12) : U32} =
        FF5.FF5.encode_and_slot1(c0, c1, c2, c3, c4, 12,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(U32.shrn(z, 2n)), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), U32.and(SolveFast.col_u32(c1, 4, 8), 12), e)

def RP.dig2(+c0: Feedback.Color, +c1: Feedback.Color,
    +c2: Feedback.Color, +c3: Feedback.Color, +c4: Feedback.Color) ->
  {RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n))
   == U32.from_nat(DCD.DC.fbnum(c2)) : U32}:
  match c2:
    case Feedback.Gray{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48) == U32.and(SolveFast.col_u32(c2, 16, 32), 48) : U32} =
        FF5.FF5.encode_and_slot2(c0, c1, c2, c3, c4, 48,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(U32.shrn(z, 4n)), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), U32.and(SolveFast.col_u32(c2, 16, 32), 48), e)
    case Feedback.Yellow{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48) == U32.and(SolveFast.col_u32(c2, 16, 32), 48) : U32} =
        FF5.FF5.encode_and_slot2(c0, c1, c2, c3, c4, 48,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(U32.shrn(z, 4n)), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), U32.and(SolveFast.col_u32(c2, 16, 32), 48), e)
    case Feedback.Green{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48) == U32.and(SolveFast.col_u32(c2, 16, 32), 48) : U32} =
        FF5.FF5.encode_and_slot2(c0, c1, c2, c3, c4, 48,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(U32.shrn(z, 4n)), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), U32.and(SolveFast.col_u32(c2, 16, 32), 48), e)

def RP.dig3(+c0: Feedback.Color, +c1: Feedback.Color,
    +c2: Feedback.Color, +c3: Feedback.Color, +c4: Feedback.Color) ->
  {RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192), 6n))
   == U32.from_nat(DCD.DC.fbnum(c3)) : U32}:
  match c3:
    case Feedback.Gray{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192) == U32.and(SolveFast.col_u32(c3, 64, 128), 192) : U32} =
        FF5.FF5.encode_and_slot3(c0, c1, c2, c3, c4, 192,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(U32.shrn(z, 6n)), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192), U32.and(SolveFast.col_u32(c3, 64, 128), 192), e)
    case Feedback.Yellow{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192) == U32.and(SolveFast.col_u32(c3, 64, 128), 192) : U32} =
        FF5.FF5.encode_and_slot3(c0, c1, c2, c3, c4, 192,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(U32.shrn(z, 6n)), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192), U32.and(SolveFast.col_u32(c3, 64, 128), 192), e)
    case Feedback.Green{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192) == U32.and(SolveFast.col_u32(c3, 64, 128), 192) : U32} =
        FF5.FF5.encode_and_slot3(c0, c1, c2, c3, c4, 192,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(U32.shrn(z, 6n)), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192), U32.and(SolveFast.col_u32(c3, 64, 128), 192), e)

def RP.dig4(+c0: Feedback.Color, +c1: Feedback.Color,
    +c2: Feedback.Color, +c3: Feedback.Color, +c4: Feedback.Color) ->
  {RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 768), 8n))
   == U32.from_nat(DCD.DC.fbnum(c4)) : U32}:
  match c4:
    case Feedback.Gray{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 768) == U32.and(SolveFast.col_u32(c4, 256, 512), 768) : U32} =
        FF5.FF5.encode_and_slot4(c0, c1, c2, c3, c4, 768,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(U32.shrn(z, 8n)), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 768), U32.and(SolveFast.col_u32(c4, 256, 512), 768), e)
    case Feedback.Yellow{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 768) == U32.and(SolveFast.col_u32(c4, 256, 512), 768) : U32} =
        FF5.FF5.encode_and_slot4(c0, c1, c2, c3, c4, 768,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(U32.shrn(z, 8n)), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 768), U32.and(SolveFast.col_u32(c4, 256, 512), 768), e)
    case Feedback.Green{}:
      +e : {U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 768) == U32.and(SolveFast.col_u32(c4, 256, 512), 768) : U32} =
        FF5.FF5.encode_and_slot4(c0, c1, c2, c3, c4, 768,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
      Equal.cong(U32, U32, z => RS.dig(U32.shrn(z, 8n)), U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 768), U32.and(SolveFast.col_u32(c4, 256, 512), 768), e)


# ---------------------------------------------------------------------------
# The Horner fold over five Nat digits
# ---------------------------------------------------------------------------

def RP.T(+x: Nat) -> Nat:
  Nat.add(x, Nat.add(x, x))

def RP.W4(+n4: Nat) -> Nat:
  RP.T(n4)

def RP.W3(+n3: Nat, +n4: Nat) -> Nat:
  RP.T(Nat.add(n3, RP.W4(n4)))

def RP.W2(+n2: Nat, +n3: Nat, +n4: Nat) -> Nat:
  RP.T(Nat.add(n2, RP.W3(n3, n4)))

def RP.W1(+n1: Nat, +n2: Nat, +n3: Nat, +n4: Nat) -> Nat:
  RP.T(Nat.add(n1, RP.W2(n2, n3, n4)))

def RP.H(+n0: Nat, +n1: Nat, +n2: Nat, +n3: Nat, +n4: Nat) -> Nat:
  Nat.add(n0, RP.W1(n1, n2, n3, n4))

# `code3_of` on five `from_nat` digits is `from_nat` of the Nat fold.  Each
# level is one addition law (`FT.u32_add_from_nat`) and one `mul3` law.
def RP.code3_of_from_nat(+n0: Nat, +n1: Nat, +n2: Nat, +n3: Nat, +n4: Nat) ->
  {RS.code3_of(U32.from_nat(n0), U32.from_nat(n1), U32.from_nat(n2),
     U32.from_nat(n3), U32.from_nat(n4))
   == U32.from_nat(RP.H(n0, n1, n2, n3, n4)) : U32}:
  +m4 : {RS.mul3(U32.from_nat(n4)) == U32.from_nat(RP.W4(n4)) : U32} =
    RP.mul3_from_nat(n4)
  +b3 : {U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4)))
         == U32.from_nat(Nat.add(n3, RP.W4(n4))) : U32} =
    Equal.trans(U32,
      U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4))),
      U32.add(U32.from_nat(n3), U32.from_nat(RP.W4(n4))),
      U32.from_nat(Nat.add(n3, RP.W4(n4))),
      Equal.cong(U32, U32, z => U32.add(U32.from_nat(n3), z),
        RS.mul3(U32.from_nat(n4)), U32.from_nat(RP.W4(n4)), m4),
      FT.FT.u32_add_from_nat(n3, RP.W4(n4)))
  +m3 : {RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4)))) == U32.from_nat(RP.W3(n3, n4)) : U32} =
    Equal.trans(U32,
      RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4)))),
      RS.mul3(U32.from_nat(Nat.add(n3, RP.W4(n4)))),
      U32.from_nat(RP.W3(n3, n4)),
      Equal.cong(U32, U32, z => RS.mul3(z),
        U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4))),
        U32.from_nat(Nat.add(n3, RP.W4(n4))), b3),
      RP.mul3_from_nat(Nat.add(n3, RP.W4(n4))))
  +b2 : {U32.add(U32.from_nat(n2), RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4)))))
         == U32.from_nat(Nat.add(n2, RP.W3(n3, n4))) : U32} =
    Equal.trans(U32,
      U32.add(U32.from_nat(n2), RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4))))),
      U32.add(U32.from_nat(n2), U32.from_nat(RP.W3(n3, n4))),
      U32.from_nat(Nat.add(n2, RP.W3(n3, n4))),
      Equal.cong(U32, U32, z => U32.add(U32.from_nat(n2), z),
        RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4)))), U32.from_nat(RP.W3(n3, n4)), m3),
      FT.FT.u32_add_from_nat(n2, RP.W3(n3, n4)))
  +m2 : {RS.mul3(U32.add(U32.from_nat(n2), RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4)))))) == U32.from_nat(RP.W2(n2, n3, n4)) : U32} =
    Equal.trans(U32,
      RS.mul3(U32.add(U32.from_nat(n2), RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4)))))),
      RS.mul3(U32.from_nat(Nat.add(n2, RP.W3(n3, n4)))),
      U32.from_nat(RP.W2(n2, n3, n4)),
      Equal.cong(U32, U32, z => RS.mul3(z),
        U32.add(U32.from_nat(n2), RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4))))),
        U32.from_nat(Nat.add(n2, RP.W3(n3, n4))), b2),
      RP.mul3_from_nat(Nat.add(n2, RP.W3(n3, n4))))
  +b1 : {U32.add(U32.from_nat(n1), RS.mul3(U32.add(U32.from_nat(n2), RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4)))))))
         == U32.from_nat(Nat.add(n1, RP.W2(n2, n3, n4))) : U32} =
    Equal.trans(U32,
      U32.add(U32.from_nat(n1), RS.mul3(U32.add(U32.from_nat(n2), RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4))))))),
      U32.add(U32.from_nat(n1), U32.from_nat(RP.W2(n2, n3, n4))),
      U32.from_nat(Nat.add(n1, RP.W2(n2, n3, n4))),
      Equal.cong(U32, U32, z => U32.add(U32.from_nat(n1), z),
        RS.mul3(U32.add(U32.from_nat(n2), RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4)))))), U32.from_nat(RP.W2(n2, n3, n4)), m2),
      FT.FT.u32_add_from_nat(n1, RP.W2(n2, n3, n4)))
  +m1 : {RS.mul3(U32.add(U32.from_nat(n1), RS.mul3(U32.add(U32.from_nat(n2), RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4)))))))) == U32.from_nat(RP.W1(n1, n2, n3, n4)) : U32} =
    Equal.trans(U32,
      RS.mul3(U32.add(U32.from_nat(n1), RS.mul3(U32.add(U32.from_nat(n2), RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4)))))))),
      RS.mul3(U32.from_nat(Nat.add(n1, RP.W2(n2, n3, n4)))),
      U32.from_nat(RP.W1(n1, n2, n3, n4)),
      Equal.cong(U32, U32, z => RS.mul3(z),
        U32.add(U32.from_nat(n1), RS.mul3(U32.add(U32.from_nat(n2), RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4))))))),
        U32.from_nat(Nat.add(n1, RP.W2(n2, n3, n4))), b1),
      RP.mul3_from_nat(Nat.add(n1, RP.W2(n2, n3, n4))))
  Equal.trans(U32,
    RS.code3_of(U32.from_nat(n0), U32.from_nat(n1), U32.from_nat(n2),
      U32.from_nat(n3), U32.from_nat(n4)),
    U32.add(U32.from_nat(n0), U32.from_nat(RP.W1(n1, n2, n3, n4))),
    U32.from_nat(RP.H(n0, n1, n2, n3, n4)),
    Equal.cong(U32, U32, z => U32.add(U32.from_nat(n0), z),
      RS.mul3(U32.add(U32.from_nat(n1), RS.mul3(U32.add(U32.from_nat(n2), RS.mul3(U32.add(U32.from_nat(n3), RS.mul3(U32.from_nat(n4)))))))), U32.from_nat(RP.W1(n1, n2, n3, n4)), m1),
    FT.FT.u32_add_from_nat(n0, RP.W1(n1, n2, n3, n4)))

# `base3` of a five-colour feedback is the `RP.H` fold of its digits.  The
# recursion is bottom up: `times3` at each level is `RP.times3_add3`, and the
# innermost digit needs `Nat.add(n, 0) = n`.
def RP.base3_H(+c0: Feedback.Color, +c1: Feedback.Color, +c2: Feedback.Color,
    +c3: Feedback.Color, +c4: Feedback.Color) ->
  {DCD.DC.base3(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))))
   == RP.H(DCD.DC.fbnum(c0), DCD.DC.fbnum(c1), DCD.DC.fbnum(c2),
        DCD.DC.fbnum(c3), DCD.DC.fbnum(c4)) : Nat}:
  +n0 = DCD.DC.fbnum(c0)
  +n1 = DCD.DC.fbnum(c1)
  +n2 = DCD.DC.fbnum(c2)
  +n3 = DCD.DC.fbnum(c3)
  +n4 = DCD.DC.fbnum(c4)
  +t4 : {DCD.DC.times3(DCD.DC.base3(c4 <> Nil{})) == RP.W4(n4) : Nat} =
    Equal.trans(Nat,
      DCD.DC.times3(DCD.DC.base3(c4 <> Nil{})),
      DCD.DC.times3(n4),
      RP.W4(n4),
      Equal.cong(Nat, Nat, z => DCD.DC.times3(z),
        DCD.DC.base3(c4 <> Nil{}), n4, NatProof.NatPrf.add_zero(n4)),
      RP.times3_add3(n4))
  +t3 : {DCD.DC.times3(DCD.DC.base3(c3 <> (c4 <> Nil{}))) == RP.W3(n3, n4) : Nat} =
    Equal.trans(Nat,
      DCD.DC.times3(DCD.DC.base3(c3 <> (c4 <> Nil{}))),
      DCD.DC.times3(Nat.add(n3, RP.W4(n4))),
      RP.W3(n3, n4),
      Equal.cong(Nat, Nat, z => DCD.DC.times3(z),
        DCD.DC.base3(c3 <> (c4 <> Nil{})), Nat.add(n3, RP.W4(n4)),
        Equal.cong(Nat, Nat, z => Nat.add(n3, z),
          DCD.DC.times3(DCD.DC.base3(c4 <> Nil{})), RP.W4(n4), t4)),
      RP.times3_add3(Nat.add(n3, RP.W4(n4))))
  +t2 : {DCD.DC.times3(DCD.DC.base3(c2 <> (c3 <> (c4 <> Nil{}))))
         == RP.W2(n2, n3, n4) : Nat} =
    Equal.trans(Nat,
      DCD.DC.times3(DCD.DC.base3(c2 <> (c3 <> (c4 <> Nil{})))),
      DCD.DC.times3(Nat.add(n2, RP.W3(n3, n4))),
      RP.W2(n2, n3, n4),
      Equal.cong(Nat, Nat, z => DCD.DC.times3(z),
        DCD.DC.base3(c2 <> (c3 <> (c4 <> Nil{}))),
        Nat.add(n2, RP.W3(n3, n4)),
        Equal.cong(Nat, Nat, z => Nat.add(n2, z),
          DCD.DC.times3(DCD.DC.base3(c3 <> (c4 <> Nil{}))),
          RP.W3(n3, n4), t3)),
      RP.times3_add3(Nat.add(n2, RP.W3(n3, n4))))
  +t1 : {DCD.DC.times3(DCD.DC.base3(c1 <> (c2 <> (c3 <> (c4 <> Nil{})))))
         == RP.W1(n1, n2, n3, n4) : Nat} =
    Equal.trans(Nat,
      DCD.DC.times3(DCD.DC.base3(c1 <> (c2 <> (c3 <> (c4 <> Nil{}))))),
      DCD.DC.times3(Nat.add(n1, RP.W2(n2, n3, n4))),
      RP.W1(n1, n2, n3, n4),
      Equal.cong(Nat, Nat, z => DCD.DC.times3(z),
        DCD.DC.base3(c1 <> (c2 <> (c3 <> (c4 <> Nil{})))),
        Nat.add(n1, RP.W2(n2, n3, n4)),
        Equal.cong(Nat, Nat, z => Nat.add(n1, z),
          DCD.DC.times3(DCD.DC.base3(c2 <> (c3 <> (c4 <> Nil{})))),
          RP.W2(n2, n3, n4), t2)),
      RP.times3_add3(Nat.add(n1, RP.W2(n2, n3, n4))))
  Equal.cong(Nat, Nat, z => Nat.add(n0, z),
    DCD.DC.times3(DCD.DC.base3(c1 <> (c2 <> (c3 <> (c4 <> Nil{}))))),
    RP.W1(n1, n2, n3, n4), t1)


# ---------------------------------------------------------------------------
# The base-3 code of a five-colour feedback
# ---------------------------------------------------------------------------

def RP.code3_five(+c0: Feedback.Color, +c1: Feedback.Color,
    +c2: Feedback.Color, +c3: Feedback.Color, +c4: Feedback.Color) ->
  {RS.code3(FF5.FF5.encode_fb5_list(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{}))))))
   == U32.from_nat(DCD.DC.base3(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))))) : U32}:
  +g4 : {RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192), 6n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 768), 8n)))
         == RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192), 6n)), U32.from_nat(DCD.DC.fbnum(c4))) : U32} =
    Equal.cong(U32, U32, z => RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192), 6n)), z), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 768), 8n)), U32.from_nat(DCD.DC.fbnum(c4)), RP.dig4(c0, c1, c2, c3, c4))
  +g3 : {RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192), 6n)), U32.from_nat(DCD.DC.fbnum(c4)))
         == RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))) : U32} =
    Equal.cong(U32, U32, z => RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n)), z, U32.from_nat(DCD.DC.fbnum(c4))), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192), 6n)), U32.from_nat(DCD.DC.fbnum(c3)), RP.dig3(c0, c1, c2, c3, c4))
  +g2 : {RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4)))
         == RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))) : U32} =
    Equal.cong(U32, U32, z => RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), z, U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n)), U32.from_nat(DCD.DC.fbnum(c2)), RP.dig2(c0, c1, c2, c3, c4))
  +g1 : {RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4)))
         == RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), U32.from_nat(DCD.DC.fbnum(c1)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))) : U32} =
    Equal.cong(U32, U32, z => RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), z, U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), U32.from_nat(DCD.DC.fbnum(c1)), RP.dig1(c0, c1, c2, c3, c4))
  +g0 : {RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), U32.from_nat(DCD.DC.fbnum(c1)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4)))
         == RS.code3_of(U32.from_nat(DCD.DC.fbnum(c0)), U32.from_nat(DCD.DC.fbnum(c1)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))) : U32} =
    Equal.cong(U32, U32, z => RS.code3_of(z, U32.from_nat(DCD.DC.fbnum(c1)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))), RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), U32.from_nat(DCD.DC.fbnum(c0)), RP.dig0(c0, c1, c2, c3, c4))
  Equal.trans(U32,
    RS.code3(FF5.FF5.encode_fb5_list(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))))),
    U32.from_nat(RP.H(DCD.DC.fbnum(c0), DCD.DC.fbnum(c1), DCD.DC.fbnum(c2),
      DCD.DC.fbnum(c3), DCD.DC.fbnum(c4))),
    U32.from_nat(DCD.DC.base3(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))))),
    Equal.trans(U32,
      RS.code3(FF5.FF5.encode_fb5_list(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{})))))),
      RS.code3_of(U32.from_nat(DCD.DC.fbnum(c0)), U32.from_nat(DCD.DC.fbnum(c1)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))),
      U32.from_nat(RP.H(DCD.DC.fbnum(c0), DCD.DC.fbnum(c1), DCD.DC.fbnum(c2),
        DCD.DC.fbnum(c3), DCD.DC.fbnum(c4))),
      Equal.trans(U32,
      RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192), 6n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 768), 8n))),
      RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192), 6n)), U32.from_nat(DCD.DC.fbnum(c4))),
      RS.code3_of(U32.from_nat(DCD.DC.fbnum(c0)), U32.from_nat(DCD.DC.fbnum(c1)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))),
      g4,
      Equal.trans(U32,
      RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 192), 6n)), U32.from_nat(DCD.DC.fbnum(c4))),
      RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))),
      RS.code3_of(U32.from_nat(DCD.DC.fbnum(c0)), U32.from_nat(DCD.DC.fbnum(c1)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))),
      g3,
      Equal.trans(U32,
      RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 48), 4n)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))),
      RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))),
      RS.code3_of(U32.from_nat(DCD.DC.fbnum(c0)), U32.from_nat(DCD.DC.fbnum(c1)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))),
      g2,
      Equal.trans(U32,
      RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), RS.dig(U32.shrn(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 12), 2n)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))),
      RS.code3_of(RS.dig(U32.and(SolveFast.encode_fb5(c0, c1, c2, c3, c4), 3)), U32.from_nat(DCD.DC.fbnum(c1)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))),
      RS.code3_of(U32.from_nat(DCD.DC.fbnum(c0)), U32.from_nat(DCD.DC.fbnum(c1)), U32.from_nat(DCD.DC.fbnum(c2)), U32.from_nat(DCD.DC.fbnum(c3)), U32.from_nat(DCD.DC.fbnum(c4))),
      g1,
      g0)))),
      RP.code3_of_from_nat(DCD.DC.fbnum(c0), DCD.DC.fbnum(c1),
        DCD.DC.fbnum(c2), DCD.DC.fbnum(c3), DCD.DC.fbnum(c4))),
    Equal.cong(Nat, U32, z => U32.from_nat(z),
      RP.H(DCD.DC.fbnum(c0), DCD.DC.fbnum(c1), DCD.DC.fbnum(c2),
        DCD.DC.fbnum(c3), DCD.DC.fbnum(c4)),
      DCD.DC.base3(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{}))))),
      Equal.sym(Nat, DCD.DC.base3(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{}))))),
        RP.H(DCD.DC.fbnum(c0), DCD.DC.fbnum(c1), DCD.DC.fbnum(c2),
          DCD.DC.fbnum(c3), DCD.DC.fbnum(c4)),
        RP.base3_H(c0, c1, c2, c3, c4))))

# The same statement for an arbitrary five-letter feedback list.
def RP.code3_list(+fb: +List<Feedback.Color>,
    +h5: {FF5.FF5.is_fb5(fb) == True{} : Bool}) ->
  {RS.code3(FF5.FF5.encode_fb5_list(fb))
   == U32.from_nat(DCD.DC.base3(fb)) : U32}:
  match fb:
    case Nil{}:
      Empty.absurd(
        {RS.code3(FF5.FF5.encode_fb5_list(Nil{}))
         == U32.from_nat(DCD.DC.base3(Nil{})) : U32},
        Logic.Proof.false_ne_true(h5))
    case Con{+c0, +t1}:
      match t1:
        case Nil{}:
          Empty.absurd(
            {RS.code3(FF5.FF5.encode_fb5_list(c0 <> Nil{}))
             == U32.from_nat(DCD.DC.base3(c0 <> Nil{})) : U32},
            Logic.Proof.false_ne_true(h5))
        case Con{+c1, +t2}:
          match t2:
            case Nil{}:
              Empty.absurd(
                {RS.code3(FF5.FF5.encode_fb5_list(c0 <> (c1 <> Nil{})))
                 == U32.from_nat(DCD.DC.base3(c0 <> (c1 <> Nil{}))) : U32},
                Logic.Proof.false_ne_true(h5))
            case Con{+c2, +t3}:
              match t3:
                case Nil{}:
                  Empty.absurd(
                    {RS.code3(FF5.FF5.encode_fb5_list(
                        c0 <> (c1 <> (c2 <> Nil{}))))
                     == U32.from_nat(DCD.DC.base3(
                          c0 <> (c1 <> (c2 <> Nil{})))) : U32},
                    Logic.Proof.false_ne_true(h5))
                case Con{+c3, +t4}:
                  match t4:
                    case Nil{}:
                      Empty.absurd(
                        {RS.code3(FF5.FF5.encode_fb5_list(
                            c0 <> (c1 <> (c2 <> (c3 <> Nil{})))))
                         == U32.from_nat(DCD.DC.base3(
                              c0 <> (c1 <> (c2 <> (c3 <> Nil{}))))) : U32},
                        Logic.Proof.false_ne_true(h5))
                    case Con{+c4, +t5}:
                      match t5:
                        case Nil{}:
                          RP.code3_five(c0, c1, c2, c3, c4)
                        case Con{+c5, +t6}:
                          Empty.absurd(
                            {RS.code3(FF5.FF5.encode_fb5_list(
                                c0 <> (c1 <> (c2 <> (c3 <> (c4 <> (c5 <> t6)))))))
                             == U32.from_nat(DCD.DC.base3(
                                  c0 <> (c1 <> (c2 <> (c3 <> (c4 <> (c5 <> t6)))))))
                             : U32},
                            Logic.Proof.false_ne_true(h5))

# The base-3 code of one guess/candidate pair is `DC.base3` of the feedback.
def RP.resp_of_spec(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +w0: Nat, +w1: Nat, +w2: Nat, +w3: Nat, +w4: Nat) ->
  {RS.resp_of(g0, g1, g2, g3, g4, w0, w1, w2, w3, w4)
   == U32.from_nat(DCD.DC.base3(
        Feedback.feedback(
          g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
          w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{}))))))) : U32}:
  +gw : +List<Nat> = g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{}))))
  +aw : +List<Nat> = w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{}))))
  +e2 : {RS.code3(SolveFast.feedback_code5(g0, g1, g2, g3, g4,
              w0, w1, w2, w3, w4))
         == RS.code3(FF5.FF5.encode_fb5_list(Feedback.feedback(gw, aw)))
         : U32} =
    Equal.cong(U32, U32, z => RS.code3(z),
      SolveFast.feedback_code5(g0, g1, g2, g3, g4, w0, w1, w2, w3, w4),
      FF5.FF5.encode_fb5_list(Feedback.feedback(gw, aw)),
      FF5.FF5.feedback_code5_eq(g0, g1, g2, g3, g4, w0, w1, w2, w3, w4))
  Equal.trans(U32,
    RS.resp_of(g0, g1, g2, g3, g4, w0, w1, w2, w3, w4),
    RS.code3(FF5.FF5.encode_fb5_list(Feedback.feedback(gw, aw))),
    U32.from_nat(DCD.DC.base3(Feedback.feedback(gw, aw))),
    e2,
    RP.code3_list(Feedback.feedback(gw, aw),
      FF5.FF5.feedback_len5(g0, g1, g2, g3, g4, w0, w1, w2, w3, w4)))

# ---------------------------------------------------------------------------
# The code space: a five-digit base-3 code is below 243
# ---------------------------------------------------------------------------
#
# `fbnum` is 0, 1 or 2, and the fold is `n0 + T(n1 + T(n2 + T(n3 + T(n4))))`
# with `T(x) = x + x + x`, so the value is at most
# `2 + 3*(2 + 3*(2 + 3*(2 + 3*2))) = 242`.

def RP.fbnum_le2(+c: Feedback.Color) ->
  {Nat.is_le(DCD.DC.fbnum(c), 2n) == True{} : Bool}:
  match c:
    case Feedback.Gray{}:
      {==}
    case Feedback.Yellow{}:
      {==}
    case Feedback.Green{}:
      {==}

def RP.T_le(+x: Nat, +b: Nat,
    +h: {Nat.is_le(x, b) == True{} : Bool}) ->
  {Nat.is_le(RP.T(x), Nat.add(b, Nat.add(b, b))) == True{} : Bool}:
  +e : {Nat.is_le(Nat.add(x, x), Nat.add(b, b)) == True{} : Bool} =
    CB.CB.is_le_add(x, b, x, b, h, h)
  CB.CB.is_le_add(x, b, Nat.add(x, x), Nat.add(b, b), h, e)

def RP.base3_le_five(+c0: Feedback.Color, +c1: Feedback.Color,
    +c2: Feedback.Color, +c3: Feedback.Color, +c4: Feedback.Color) ->
  {Nat.is_le(DCD.DC.base3(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{}))))),
     242n) == True{} : Bool}:
  +n0 = DCD.DC.fbnum(c0)
  +n1 = DCD.DC.fbnum(c1)
  +n2 = DCD.DC.fbnum(c2)
  +n3 = DCD.DC.fbnum(c3)
  +n4 = DCD.DC.fbnum(c4)
  +h0 = RP.fbnum_le2(c0)
  +h1 = RP.fbnum_le2(c1)
  +h2 = RP.fbnum_le2(c2)
  +h3 = RP.fbnum_le2(c3)
  +h4 = RP.fbnum_le2(c4)
  +t4 : {Nat.is_le(RP.T(n4), 6n) == True{} : Bool} = RP.T_le(n4, 2n, h4)
  +a3 : {Nat.is_le(Nat.add(n3, RP.T(n4)), 8n) == True{} : Bool} =
    CB.CB.is_le_add(n3, 2n, RP.T(n4), 6n, h3, t4)
  +t3 : {Nat.is_le(RP.T(Nat.add(n3, RP.T(n4))), 24n) == True{} : Bool} =
    RP.T_le(Nat.add(n3, RP.T(n4)), 8n, a3)
  +a2 : {Nat.is_le(Nat.add(n2, RP.T(Nat.add(n3, RP.T(n4)))), 26n)
         == True{} : Bool} =
    CB.CB.is_le_add(n2, 2n, RP.T(Nat.add(n3, RP.T(n4))), 24n, h2, t3)
  +t2 : {Nat.is_le(RP.T(Nat.add(n2, RP.T(Nat.add(n3, RP.T(n4))))), 78n)
         == True{} : Bool} =
    RP.T_le(Nat.add(n2, RP.T(Nat.add(n3, RP.T(n4)))), 26n, a2)
  +a1 : {Nat.is_le(Nat.add(n1,
           RP.T(Nat.add(n2, RP.T(Nat.add(n3, RP.T(n4)))))), 80n)
         == True{} : Bool} =
    CB.CB.is_le_add(n1, 2n,
      RP.T(Nat.add(n2, RP.T(Nat.add(n3, RP.T(n4))))), 78n, h1, t2)
  +t1 : {Nat.is_le(RP.T(Nat.add(n1,
           RP.T(Nat.add(n2, RP.T(Nat.add(n3, RP.T(n4))))))), 240n)
         == True{} : Bool} =
    RP.T_le(Nat.add(n1, RP.T(Nat.add(n2, RP.T(Nat.add(n3, RP.T(n4)))))), 80n,
      a1)
  +a0 : {Nat.is_le(Nat.add(n0, RP.T(Nat.add(n1,
           RP.T(Nat.add(n2, RP.T(Nat.add(n3, RP.T(n4)))))))), 242n)
         == True{} : Bool} =
    CB.CB.is_le_add(n0, 2n,
      RP.T(Nat.add(n1, RP.T(Nat.add(n2, RP.T(Nat.add(n3, RP.T(n4))))))),
      240n, h0, t1)
  +eb : {Nat.is_le(DCD.DC.base3(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{}))))),
           242n)
         == Nat.is_le(RP.H(n0, n1, n2, n3, n4), 242n) : Bool} =
    Equal.cong(Nat, Bool, z => Nat.is_le(z, 242n),
      DCD.DC.base3(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{}))))),
      RP.H(n0, n1, n2, n3, n4), RP.base3_H(c0, c1, c2, c3, c4))
  Equal.trans(Bool,
    Nat.is_le(DCD.DC.base3(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{}))))), 242n),
    Nat.is_le(RP.H(n0, n1, n2, n3, n4), 242n),
    True{}, eb, a0)

def RP.base3_lt_five(+c0: Feedback.Color, +c1: Feedback.Color,
    +c2: Feedback.Color, +c3: Feedback.Color, +c4: Feedback.Color) ->
  {Nat.is_lt(DCD.DC.base3(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{}))))),
     243n) == True{} : Bool}:
  NatProof.Nat.is_le_lt_trans(
    DCD.DC.base3(c0 <> (c1 <> (c2 <> (c3 <> (c4 <> Nil{}))))),
    242n, 243n, RP.base3_le_five(c0, c1, c2, c3, c4), {==})

def RP.base3_lt_list(+fb: +List<Feedback.Color>,
    +h5: {FF5.FF5.is_fb5(fb) == True{} : Bool}) ->
  {Nat.is_lt(DCD.DC.base3(fb), 243n) == True{} : Bool}:
  match fb:
    case Nil{}:
      Empty.absurd({Nat.is_lt(DCD.DC.base3(Nil{}), 243n) == True{} : Bool},
        Logic.Proof.false_ne_true(h5))
    case Con{+c0, +t1}:
      match t1:
        case Nil{}:
          Empty.absurd(
            {Nat.is_lt(DCD.DC.base3(c0 <> Nil{}), 243n) == True{} : Bool},
            Logic.Proof.false_ne_true(h5))
        case Con{+c1, +t2}:
          match t2:
            case Nil{}:
              Empty.absurd(
                {Nat.is_lt(DCD.DC.base3(c0 <> (c1 <> Nil{})), 243n)
                 == True{} : Bool},
                Logic.Proof.false_ne_true(h5))
            case Con{+c2, +t3}:
              match t3:
                case Nil{}:
                  Empty.absurd(
                    {Nat.is_lt(DCD.DC.base3(c0 <> (c1 <> (c2 <> Nil{}))), 243n)
                     == True{} : Bool},
                    Logic.Proof.false_ne_true(h5))
                case Con{+c3, +t4}:
                  match t4:
                    case Nil{}:
                      Empty.absurd(
                        {Nat.is_lt(DCD.DC.base3(
                            c0 <> (c1 <> (c2 <> (c3 <> Nil{})))), 243n)
                         == True{} : Bool},
                        Logic.Proof.false_ne_true(h5))
                    case Con{+c4, +t5}:
                      match t5:
                        case Nil{}:
                          RP.base3_lt_five(c0, c1, c2, c3, c4)
                        case Con{+c5, +t6}:
                          Empty.absurd(
                            {Nat.is_lt(DCD.DC.base3(
                                c0 <> (c1 <> (c2 <> (c3 <> (c4 <> (c5 <> t6)))))), 243n)
                             == True{} : Bool},
                            Logic.Proof.false_ne_true(h5))

# A five-digit base-3 code is a byte.
def RP.code_zero8(+fb: +List<Feedback.Color>,
    +h5: {FF5.FF5.is_fb5(fb) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(8n, U32.from_nat(DCD.DC.base3(fb))) == True{}
   : Bool}:
  +hlt : {Nat.is_lt(DCD.DC.base3(fb), 256n) == True{} : Bool} =
    NatProof.Nat.is_lt_le_trans(DCD.DC.base3(fb), 243n, 256n,
      RP.base3_lt_list(fb, h5), {==})
  FT.FT.u32_zero_from_from_nat(8n, DCD.DC.base3(fb), {==}, hlt)

# ---------------------------------------------------------------------------
# The fill loop
# ---------------------------------------------------------------------------
#
# `RP.rows(y, rest, g0..g4, C, rs)` is the ghost list the fill produces: the
# next `rest` flat slots from `y` up get the candidate codes (zero once `C` is
# exhausted), exactly `fill_go`'s write sequence.


# The code of a five-letter candidate word.
def RP.code_of_spec(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +w0: Nat, +w1: Nat, +w2: Nat, +w3: Nat, +w4: Nat) ->
  {RS.code_of(g0, g1, g2, g3, g4,
     w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{})))))
   == U32.from_nat(DCD.DC.base3(
        Feedback.feedback(
          g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
          w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{}))))))) : U32}:
  RP.resp_of_spec(g0, g1, g2, g3, g4, w0, w1, w2, w3, w4)

# ---------------------------------------------------------------------------
# The fill loop
# ---------------------------------------------------------------------------
#
# `RP.rows(rest, y, g0..g4, C, rs)` is the ghost list the fill produces: the
# next `rest` flat slots from `y` up get the candidate codes (zero once `C` is
# exhausted), exactly `fill_go`'s write sequence.

def RP.rows(+rest: Nat, +y: Nat, +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat,
    +g4: Nat, +C: +List<+List<Nat>>, +rs: +List<U32>) -> +List<U32>:
  match rest:
    case 0n:
      rs
    case 1n+r:
      match C:
        case Nil{}:
          RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3, g4, Nil{},
            CS.CS.set(rs, y, 0))
        case Con{w, more}:
          RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
            CS.CS.set(rs, y, RS.code_of(g0, g1, g2, g3, g4, w)))

# The counter shift for the loop's write window.
def RP.shift(+a: Nat, +b: Nat) ->
  {Nat.add(a, Nat.add(1n, b)) == Nat.add(Nat.add(1n, a), b) : Nat}:
  Equal.trans(Nat,
    Nat.add(a, Nat.add(1n, b)),
    Nat.add(Nat.add(1n, a), b),
    Nat.add(Nat.add(1n, a), b),
    NatProof.NatPrf.add_succ(a, b), {==})

# The ghost list's length is unchanged by a cell write, so the array-model
# length bound survives the loop's writes.
def RP.hlen_set(+p: Nat, +rs: +List<U32>, +y: Nat, +v: U32,
    +h: {Nat.is_le(p, CS.CS.len(rs)) == True{} : Bool}) ->
  {Nat.is_le(p, CS.CS.len(CS.CS.set(rs, y, v))) == True{} : Bool}:
  +e : {CS.CS.len(CS.CS.set(rs, y, v)) == CS.CS.len(rs) : Nat} =
    CS.CS.len_set(rs, y, v)
  Equal.trans(Bool,
    Nat.is_le(p, CS.CS.len(CS.CS.set(rs, y, v))),
    Nat.is_le(p, CS.CS.len(rs)),
    True{},
    Equal.sym(Bool, Nat.is_le(p, CS.CS.len(rs)),
      Nat.is_le(p, CS.CS.len(CS.CS.set(rs, y, v))),
      Equal.cong(Nat, Bool, z => Nat.is_le(p, z), CS.CS.len(rs),
        CS.CS.len(CS.CS.set(rs, y, v)),
        Equal.sym(Nat, CS.CS.len(CS.CS.set(rs, y, v)), CS.CS.len(rs), e))),
    h)

# One slot's write, eliminated: the continuation receives the written array,
# its model and the loop-term equation and continues on the candidate tail.
def RP.fill_elim(+rest: Nat, +d: Nat, -a: Array<U32>, +rs: +List<U32>,
    +y: Nat, +v: U32, +more: +List<+List<Nat>>,
    +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    r: Exists(Array<U32>, b =>
      CM.CM.Store(d, 0n, b, CS.CS.set(rs, y, v))
      & {Array.set(U32, a, U32.from_nat(y), v) == b : Array<U32>}),
    cont: @b: Array<U32> -> CM.CM.Store(d, 0n, b, CS.CS.set(rs, y, v)) ->
      {RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
         Array.set(U32, a, U32.from_nat(y), v))
       == RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more, b)
       : Array<U32>} ->
      CM.CM.Store(d, 0n,
        RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
          Array.set(U32, a, U32.from_nat(y), v)),
        RP.rows(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
          CS.CS.set(rs, y, v)))) ->
  CM.CM.Store(d, 0n,
    RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
      Array.set(U32, a, U32.from_nat(y), v)),
    RP.rows(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
      CS.CS.set(rs, y, v))):
  (b, p) = r
  (hb, eq) = p
  +e : {RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
         Array.set(U32, a, U32.from_nat(y), v))
        == RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more, b)
        : Array<U32>} =
    Equal.cong(Array<U32>, Array<U32>,
      z => RS.fill_go(rest, Nat.add(1n, y), g0, g1, g2, g3, g4, more, z),
      Array.set(U32, a, U32.from_nat(y), v), b, eq)
  cont(b, hb, e)

# The shift of the slot bound `y + (1+r) <= 2^d` to the next window
# `(1+y) + r <= 2^d`.
def RP.next_bound(+d: Nat, +y: Nat, +r: Nat,
    +hy: {Nat.is_le(Nat.add(y, Nat.add(1n, r)), FT.FT.pow2(d)) == True{}
          : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(1n, y), r), FT.FT.pow2(d)) == True{} : Bool}:
  Equal.trans(Bool,
    Nat.is_le(Nat.add(Nat.add(1n, y), r), FT.FT.pow2(d)),
    Nat.is_le(Nat.add(y, Nat.add(1n, r)), FT.FT.pow2(d)),
    True{},
    Equal.sym(Bool, Nat.is_le(Nat.add(y, Nat.add(1n, r)), FT.FT.pow2(d)),
      Nat.is_le(Nat.add(Nat.add(1n, y), r), FT.FT.pow2(d)),
      Equal.cong(Nat, Bool, z => Nat.is_le(z, FT.FT.pow2(d)),
        Nat.add(y, Nat.add(1n, r)), Nat.add(Nat.add(1n, y), r),
        RP.shift(y, r))),
    hy)

# The loop: from a modelled array and `rest` slots starting at `y`, the fill
# reaches `RP.rows`.  `y` is the machine's absolute flat slot.  Each write goes
# through `X.setv2n`; its continuation is the recursive call.
def RP.fill_go_spec(+rest: Nat, +d: Nat, a: Array<U32>, +rs: +List<U32>,
    +y: Nat, +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    C: +List<+List<Nat>>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hy: {Nat.is_le(Nat.add(y, rest), FT.FT.pow2(d)) == True{} : Bool},
    +hlen: {Nat.is_le(FT.FT.pow2(d), CS.CS.len(rs)) == True{} : Bool},
    hs: CM.CM.Store(d, 0n, a, rs)) ->
  CM.CM.Store(d, 0n, RS.fill_go(rest, y, g0, g1, g2, g3, g4, C, a),
    RP.rows(rest, y, g0, g1, g2, g3, g4, C, rs)):
  match rest:
    case 0n:
      hs
    case 1n+r:
      match C:
        case Nil{}:
          +hylt : {Nat.is_lt(y, FT.FT.pow2(d)) == True{} : Bool} =
            NatProof.Nat.is_lt_le_trans(y, Nat.add(y, Nat.add(1n, r)),
              FT.FT.pow2(d), CR.CR.lt_add_succ(y, r), hy)
          +hnext = RP.next_bound(d, y, r, hy)
          RP.fill_elim(r, d, a, rs, y, 0, Nil{}, g0, g1, g2, g3, g4,
            X.X.setv2n(d, a, rs, y, 0, hd, hylt, hs, hlen),
            b => hb => e =>
              CM.CM.store_transport(d, 0n,
                RS.fill_go(r, Nat.add(1n, y), g0, g1, g2, g3, g4, Nil{}, b),
                RS.fill_go(r, Nat.add(1n, y), g0, g1, g2, g3, g4, Nil{},
                  Array.set(U32, a, U32.from_nat(y), 0)),
                RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3, g4, Nil{},
                  CS.CS.set(rs, y, 0)),
                Equal.sym(Array<U32>,
                  RS.fill_go(r, Nat.add(1n, y), g0, g1, g2, g3, g4, Nil{},
                    Array.set(U32, a, U32.from_nat(y), 0)),
                  RS.fill_go(r, Nat.add(1n, y), g0, g1, g2, g3, g4, Nil{}, b),
                  e),
                RP.fill_go_spec(r, d, b, CS.CS.set(rs, y, 0), Nat.add(1n, y),
                  g0, g1, g2, g3, g4, Nil{}, hd, hnext,
                  RP.hlen_set(FT.FT.pow2(d), rs, y, 0, hlen), hb)))
        case Con{w, +more}:
          +v = RS.code_of(g0, g1, g2, g3, g4, w)
          +hylt : {Nat.is_lt(y, FT.FT.pow2(d)) == True{} : Bool} =
            NatProof.Nat.is_lt_le_trans(y, Nat.add(y, Nat.add(1n, r)),
              FT.FT.pow2(d), CR.CR.lt_add_succ(y, r), hy)
          +hnext = RP.next_bound(d, y, r, hy)
          RP.fill_elim(r, d, a, rs, y, v, more, g0, g1, g2, g3, g4,
            X.X.setv2n(d, a, rs, y, v, hd, hylt, hs, hlen),
            b => hb => e =>
              CM.CM.store_transport(d, 0n,
                RS.fill_go(r, Nat.add(1n, y), g0, g1, g2, g3, g4, more, b),
                RS.fill_go(r, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
                  Array.set(U32, a, U32.from_nat(y), v)),
                RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
                  CS.CS.set(rs, y, v)),
                Equal.sym(Array<U32>,
                  RS.fill_go(r, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
                    Array.set(U32, a, U32.from_nat(y), v)),
                  RS.fill_go(r, Nat.add(1n, y), g0, g1, g2, g3, g4, more, b),
                  e),
                RP.fill_go_spec(r, d, b, CS.CS.set(rs, y, v), Nat.add(1n, y),
                  g0, g1, g2, g3, g4, more, hd, hnext,
                  RP.hlen_set(FT.FT.pow2(d), rs, y, v, hlen), hb)))

# The length of the candidate-word list.
def RP.wlen(+C: +List<+List<Nat>>) -> Nat:
  match C:
    case Nil{}:
      0n
    case Con{_, rest}:
      Nat.add(1n, RP.wlen(rest))

# Cells below the fill window are unchanged.
def RP.rows_lt(+rest: Nat, +y: Nat, +j: Nat, +g0: Nat, +g1: Nat, +g2: Nat,
    +g3: Nat, +g4: Nat, +C: +List<+List<Nat>>, +rs: +List<U32>,
    +hj: {Nat.is_lt(j, y) == True{} : Bool}) ->
  {CS.CS.nth(RP.rows(rest, y, g0, g1, g2, g3, g4, C, rs), j)
   == CS.CS.nth(rs, j) : U32}:
  match rest:
    case 0n:
      {==}
    case 1n+r:
      match C:
        case Nil{}:
          +hj2 : {Nat.is_lt(j, Nat.add(1n, y)) == True{} : Bool} =
            NatProof.Nat.is_lt_succ_of_le(j, y,
              NatProof.Nat.is_le_of_lt(j, y, hj))
          +hne : {Nat.is_eq(j, y) == False{} : Bool} =
            CN.core_nat_eq_false_of_lt(j, y, hj)
          Equal.trans(U32,
            CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs), j),
            CS.CS.nth(CS.CS.set(rs, y, 0), j),
            CS.CS.nth(rs, j),
            RP.rows_lt(r, Nat.add(1n, y), j, g0, g1, g2, g3, g4, Nil{},
              CS.CS.set(rs, y, 0), hj2),
            CS.CS.nth_set_diff(rs, y, j, 0, CN.core_nat_ne_sym(j, y, Nat.is_eq(y, j), {==}, hne)))
        case Con{w, more}:
          +v = RS.code_of(g0, g1, g2, g3, g4, w)
          +hj2 : {Nat.is_lt(j, Nat.add(1n, y)) == True{} : Bool} =
            NatProof.Nat.is_lt_succ_of_le(j, y,
              NatProof.Nat.is_le_of_lt(j, y, hj))
          +hne : {Nat.is_eq(j, y) == False{} : Bool} =
            CN.core_nat_eq_false_of_lt(j, y, hj)
          Equal.trans(U32,
            CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
              Con{w, more}, rs), j),
            CS.CS.nth(CS.CS.set(rs, y, v), j),
            CS.CS.nth(rs, j),
            RP.rows_lt(r, Nat.add(1n, y), j, g0, g1, g2, g3, g4, more,
              CS.CS.set(rs, y, v), hj2),
            CS.CS.nth_set_diff(rs, y, j, v, CN.core_nat_ne_sym(j, y, Nat.is_eq(y, j), {==}, hne)))

# The cell the fill writes for candidate position `d`: slot `y+d` holds that
# candidate's code.
def RP.rows_nth(+rest: Nat, +y: Nat, +d: Nat, +g0: Nat, +g1: Nat, +g2: Nat,
    +g3: Nat, +g4: Nat, +C: +List<+List<Nat>>, +rs: +List<U32>, +d2: Nat,
    +hd: {Nat.is_lt(d, rest) == True{} : Bool},
    +hc: {Nat.is_lt(d, RP.wlen(C)) == True{} : Bool},
    +hlen: {Nat.is_le(FT.FT.pow2(d2), CS.CS.len(rs)) == True{} : Bool},
    +hy: {Nat.is_le(Nat.add(y, rest), FT.FT.pow2(d2)) == True{} : Bool}) ->
  {CS.CS.nth(RP.rows(rest, y, g0, g1, g2, g3, g4, C, rs), Nat.add(y, d))
   == RS.code_of(g0, g1, g2, g3, g4, DCD.DC.nth_word(C, d)) : U32}:
  match rest:
    case 0n:
      Empty.absurd(
        {CS.CS.nth(RP.rows(0n, y, g0, g1, g2, g3, g4, C, rs), Nat.add(y, d))
         == RS.code_of(g0, g1, g2, g3, g4, DCD.DC.nth_word(C, d)) : U32},
        NatProof.Nat.not_lt_zero(d, hd))
    case 1n+r:
      match d:
        case 0n:
          match C:
            case Nil{}:
              Empty.absurd(
                {CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs),
                   Nat.add(y, 0n))
                 == RS.code_of(g0, g1, g2, g3, g4, DCD.DC.nth_word(Nil{}, 0n))
                 : U32},
                NatProof.Nat.not_lt_zero(0n, hc))
            case Con{w, more}:
              +v = RS.code_of(g0, g1, g2, g3, g4, w)
              +hyltR : {Nat.is_lt(y, CS.CS.len(rs)) == True{} : Bool} =
                NatProof.Nat.is_lt_le_trans(y, FT.FT.pow2(d2), CS.CS.len(rs),
                  NatProof.Nat.is_lt_le_trans(y, Nat.add(y, rest),
                    FT.FT.pow2(d2), CR.CR.lt_add_succ(y, r), hy),
                  hlen)
              +hys : {Nat.is_lt(y, Nat.add(1n, y)) == True{} : Bool} =
                NatProof.Nat.is_lt_succ_self(y)
              +r0 = RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
                CS.CS.set(rs, y, v))
              Equal.trans(U32,
                CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
                    Con{w, more}, rs), Nat.add(y, 0n)),
                CS.CS.nth(r0, Nat.add(y, 0n)),
                RS.code_of(g0, g1, g2, g3, g4,
                  DCD.DC.nth_word(Con{w, more}, 0n)),
                {==},
                Equal.trans(U32,
                  CS.CS.nth(r0, Nat.add(y, 0n)),
                  CS.CS.nth(r0, y),
                  RS.code_of(g0, g1, g2, g3, g4,
                    DCD.DC.nth_word(Con{w, more}, 0n)),
                  Equal.cong(Nat, U32, z => CS.CS.nth(r0, z),
                    Nat.add(y, 0n), y, NatProof.NatPrf.add_zero(y)),
                  Equal.trans(U32,
                    CS.CS.nth(r0, y),
                    CS.CS.nth(CS.CS.set(rs, y, v), y),
                    v,
                    RP.rows_lt(r, Nat.add(1n, y), y, g0, g1, g2, g3, g4,
                      more, CS.CS.set(rs, y, v), hys),
                    CS.CS.nth_set_same(rs, y, v, hyltR))))
        case 1n+dp:
          match C:
            case Nil{}:
              Empty.absurd(
                {CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs),
                   Nat.add(y, Nat.add(1n, dp)))
                 == RS.code_of(g0, g1, g2, g3, g4,
                      DCD.DC.nth_word(Nil{}, Nat.add(1n, dp))) : U32},
                Logic.Proof.false_ne_true(hc))
            case Con{w, more}:
              +hd2 : {Nat.is_lt(dp, r) == True{} : Bool} =
                PT.PT.lt_succ_inv(dp, r, hd)
              +hc2 : {Nat.is_lt(dp, RP.wlen(more)) == True{} : Bool} =
                PT.PT.lt_succ_inv(dp, RP.wlen(more), hc)
              +v = RS.code_of(g0, g1, g2, g3, g4, w)
              +ih : {CS.CS.nth(RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3, g4,
                        more, CS.CS.set(rs, y, v)),
                      Nat.add(Nat.add(1n, y), dp))
                     == RS.code_of(g0, g1, g2, g3, g4,
                          DCD.DC.nth_word(more, dp)) : U32} =
                RP.rows_nth(r, Nat.add(1n, y), dp, g0, g1, g2, g3, g4, more,
                  CS.CS.set(rs, y, v), d2, hd2, hc2,
                  RP.hlen_set(FT.FT.pow2(d2), rs, y, v, hlen),
                  RP.next_bound(d2, y, r, hy))
              Equal.trans(U32,
                CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
                    Con{w, more}, rs), Nat.add(y, Nat.add(1n, dp))),
                CS.CS.nth(RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3, g4,
                    more, CS.CS.set(rs, y, v)),
                  Nat.add(Nat.add(1n, y), dp)),
                RS.code_of(g0, g1, g2, g3, g4,
                  DCD.DC.nth_word(Con{w, more}, Nat.add(1n, dp))),
                Equal.cong(Nat, U32,
                  z => CS.CS.nth(RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3,
                    g4, more, CS.CS.set(rs, y, v)), z),
                  Nat.add(y, Nat.add(1n, dp)), Nat.add(Nat.add(1n, y), dp),
                  RP.shift(y, dp)),
                ih)

# ---------------------------------------------------------------------------
# The response window is all bytes
# ---------------------------------------------------------------------------
#
# Five-letter candidate words.  `RP.W5` is a Bool test, `RP.C5` the list
# predicate, so a proof is Data and can be reused.

def RP.w5(+w: +List<Nat>) -> Bool:
  match w:
    case Nil{}:
      False{}
    case Con{_, t1}:
      match t1:
        case Nil{}:
          False{}
        case Con{_, t2}:
          match t2:
            case Nil{}:
              False{}
            case Con{_, t3}:
              match t3:
                case Nil{}:
                  False{}
                case Con{_, t4}:
                  match t4:
                    case Nil{}:
                      False{}
                    case Con{_, t5}:
                      match t5:
                        case Nil{}:
                          True{}
                        case Con{_, _}:
                          False{}

def RP.c5(+C: +List<+List<Nat>>) -> Data:
  match C:
    case Nil{}:
      Unit
    case Con{w, more}:
      +Sigma<{RP.w5(w) == True{} : Bool}, _ => RP.c5(more)>

# The code of a five-letter word is a byte.
def RP.code_small5(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +w: +List<Nat>, +h5: {RP.w5(w) == True{} : Bool}) ->
  {Arr.Arr.u32_zero_from(8n, RS.code_of(g0, g1, g2, g3, g4, w)) == True{}
   : Bool}:
  match w:
    case Nil{}:
      Empty.absurd(
        {Arr.Arr.u32_zero_from(8n, RS.code_of(g0, g1, g2, g3, g4, Nil{}))
         == True{} : Bool},
        Logic.Proof.false_ne_true(h5))
    case Con{w0, t1}:
      match t1:
        case Nil{}:
          Empty.absurd(
            {Arr.Arr.u32_zero_from(8n,
               RS.code_of(g0, g1, g2, g3, g4, w0 <> Nil{})) == True{}
             : Bool},
            Logic.Proof.false_ne_true(h5))
        case Con{w1, t2}:
          match t2:
            case Nil{}:
              Empty.absurd(
                {Arr.Arr.u32_zero_from(8n,
                   RS.code_of(g0, g1, g2, g3, g4, w0 <> (w1 <> Nil{})))
                 == True{} : Bool},
                Logic.Proof.false_ne_true(h5))
            case Con{w2, t3}:
              match t3:
                case Nil{}:
                  Empty.absurd(
                    {Arr.Arr.u32_zero_from(8n,
                       RS.code_of(g0, g1, g2, g3, g4,
                         w0 <> (w1 <> (w2 <> Nil{})))) == True{} : Bool},
                    Logic.Proof.false_ne_true(h5))
                case Con{w3, t4}:
                  match t4:
                    case Nil{}:
                      Empty.absurd(
                        {Arr.Arr.u32_zero_from(8n,
                           RS.code_of(g0, g1, g2, g3, g4,
                             w0 <> (w1 <> (w2 <> (w3 <> Nil{})))))
                         == True{} : Bool},
                        Logic.Proof.false_ne_true(h5))
                    case Con{w4, t5}:
                      match t5:
                        case Nil{}:
                          +gw : +List<Nat> = g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{}))))
                          +wv : +List<Nat> = w0 <> (w1 <> (w2 <> (w3 <> (w4 <> Nil{}))))
                          +ef : {RS.code_of(g0, g1, g2, g3, g4, wv)
                                 == U32.from_nat(DCD.DC.base3(
                                      Feedback.feedback(gw, wv))) : U32} =
                            RP.code_of_spec(g0, g1, g2, g3, g4, w0, w1, w2, w3, w4)
                          +ez : {Arr.Arr.u32_zero_from(8n,
                                     U32.from_nat(DCD.DC.base3(
                                       Feedback.feedback(gw, wv)))) == True{}
                                 : Bool} =
                            RP.code_zero8(Feedback.feedback(gw, wv),
                              FF5.FF5.feedback_len5(g0, g1, g2, g3, g4,
                                w0, w1, w2, w3, w4))
                          Equal.trans(Bool,
                            Arr.Arr.u32_zero_from(8n,
                              RS.code_of(g0, g1, g2, g3, g4, wv)),
                            Arr.Arr.u32_zero_from(8n,
                              U32.from_nat(DCD.DC.base3(
                                Feedback.feedback(gw, wv)))),
                            True{},
                            Equal.cong(U32, Bool,
                              z => Arr.Arr.u32_zero_from(8n, z),
                              RS.code_of(g0, g1, g2, g3, g4, wv),
                              U32.from_nat(DCD.DC.base3(
                                Feedback.feedback(gw, wv))),
                              ef),
                            ez)
                        case Con{_, _}:
                          Empty.absurd(
                            {Arr.Arr.u32_zero_from(8n,
                               RS.code_of(g0, g1, g2, g3, g4,
                                 w0 <> (w1 <> (w2 <> (w3 <> (w4 <> t5))))))
                             == True{} : Bool},
                            Logic.Proof.false_ne_true(h5))

# `u32_zero_from` of 0.
def RP.zero_small() ->
  {Arr.Arr.u32_zero_from(8n, 0) == True{} : Bool}:
  {==}

# Padding cells (past the candidate list) are zero.
def RP.rows_pad(+rest: Nat, +y: Nat, +d: Nat, +g0: Nat, +g1: Nat, +g2: Nat,
    +g3: Nat, +g4: Nat, +C: +List<+List<Nat>>, +rs: +List<U32>, +d2: Nat,
    +hd: {Nat.is_lt(d, rest) == True{} : Bool},
    +hc: {Nat.is_le(RP.wlen(C), d) == True{} : Bool},
    +hlen: {Nat.is_le(FT.FT.pow2(d2), CS.CS.len(rs)) == True{} : Bool},
    +hy: {Nat.is_le(Nat.add(y, rest), FT.FT.pow2(d2)) == True{} : Bool}) ->
  {CS.CS.nth(RP.rows(rest, y, g0, g1, g2, g3, g4, C, rs), Nat.add(y, d))
   == 0 : U32}:
  match rest:
    case 0n:
      Empty.absurd(
        {CS.CS.nth(RP.rows(0n, y, g0, g1, g2, g3, g4, C, rs), Nat.add(y, d))
         == 0 : U32},
        NatProof.Nat.not_lt_zero(d, hd))
    case 1n+r:
      match d:
        case 0n:
          match C:
            case Nil{}:
              +hyltR : {Nat.is_lt(y, CS.CS.len(rs)) == True{} : Bool} =
                NatProof.Nat.is_lt_le_trans(y, FT.FT.pow2(d2), CS.CS.len(rs),
                  NatProof.Nat.is_lt_le_trans(y, Nat.add(y, rest),
                    FT.FT.pow2(d2), CR.CR.lt_add_succ(y, r), hy), hlen)
              +hys : {Nat.is_lt(y, Nat.add(1n, y)) == True{} : Bool} =
                NatProof.Nat.is_lt_succ_self(y)
              +r0 = RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3, g4, Nil{},
                CS.CS.set(rs, y, 0))
              Equal.trans(U32,
                CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs),
                  Nat.add(y, 0n)),
                CS.CS.nth(r0, Nat.add(y, 0n)),
                0,
                {==},
                Equal.trans(U32,
                  CS.CS.nth(r0, Nat.add(y, 0n)),
                  CS.CS.nth(r0, y),
                  0,
                  Equal.cong(Nat, U32, z => CS.CS.nth(r0, z),
                    Nat.add(y, 0n), y, NatProof.NatPrf.add_zero(y)),
                  Equal.trans(U32,
                    CS.CS.nth(r0, y),
                    CS.CS.nth(CS.CS.set(rs, y, 0), y),
                    0,
                    RP.rows_lt(r, Nat.add(1n, y), y, g0, g1, g2, g3, g4, Nil{},
                      CS.CS.set(rs, y, 0), hys),
                    CS.CS.nth_set_same(rs, y, 0, hyltR))))
            case Con{w, more}:
              Empty.absurd(
                {CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
                    Con{w, more}, rs), Nat.add(y, 0n)) == 0 : U32},
                Logic.Proof.false_ne_true(hc))
        case 1n+dp:
          match C:
            case Nil{}:
              +hd2 : {Nat.is_lt(dp, r) == True{} : Bool} =
                PT.PT.lt_succ_inv(dp, r, hd)
              +hc2 : {Nat.is_le(RP.wlen(Nil{}), dp) == True{} : Bool} =
                NatProof.Nat.is_le_zero_l(dp)
              Equal.trans(U32,
                CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs),
                  Nat.add(y, Nat.add(1n, dp))),
                CS.CS.nth(RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3, g4,
                    Nil{}, CS.CS.set(rs, y, 0)),
                  Nat.add(Nat.add(1n, y), dp)),
                0,
                Equal.cong(Nat, U32,
                  z => CS.CS.nth(RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3,
                    g4, Nil{}, CS.CS.set(rs, y, 0)), z),
                  Nat.add(y, Nat.add(1n, dp)), Nat.add(Nat.add(1n, y), dp),
                  RP.shift(y, dp)),
                RP.rows_pad(r, Nat.add(1n, y), dp, g0, g1, g2, g3, g4, Nil{},
                  CS.CS.set(rs, y, 0), d2, hd2, hc2,
                  RP.hlen_set(FT.FT.pow2(d2), rs, y, 0, hlen),
                  RP.next_bound(d2, y, r, hy)))
            case Con{w, more}:
              +hd2 : {Nat.is_lt(dp, r) == True{} : Bool} =
                PT.PT.lt_succ_inv(dp, r, hd)
              +hc2 : {Nat.is_le(RP.wlen(more), dp) == True{} : Bool} =
                NatProof.Nat.is_le_succ_inv(RP.wlen(more), dp, hc)
              +v = RS.code_of(g0, g1, g2, g3, g4, w)
              Equal.trans(U32,
                CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
                  Con{w, more}, rs), Nat.add(y, Nat.add(1n, dp))),
                CS.CS.nth(RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3, g4,
                    more, CS.CS.set(rs, y, v)),
                  Nat.add(Nat.add(1n, y), dp)),
                0,
                Equal.cong(Nat, U32,
                  z => CS.CS.nth(RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3,
                    g4, more, CS.CS.set(rs, y, v)), z),
                  Nat.add(y, Nat.add(1n, dp)), Nat.add(Nat.add(1n, y), dp),
                  RP.shift(y, dp)),
                RP.rows_pad(r, Nat.add(1n, y), dp, g0, g1, g2, g3, g4, more,
                  CS.CS.set(rs, y, v), d2, hd2, hc2,
                  RP.hlen_set(FT.FT.pow2(d2), rs, y, v, hlen),
                  RP.next_bound(d2, y, r, hy)))

# Every word of a five-letter candidate list is five letters.
def RP.c5_nth(+C: +List<+List<Nat>>, +ci: Nat, h: RP.c5(C),
    +hc: {Nat.is_lt(ci, RP.wlen(C)) == True{} : Bool}) ->
  {RP.w5(DCD.DC.nth_word(C, ci)) == True{} : Bool}:
  match C:
    case Nil{}:
      Empty.absurd({RP.w5(DCD.DC.nth_word(Nil{}, ci)) == True{} : Bool},
        NatProof.Nat.not_lt_zero(ci, hc))
    case Con{w, more}:
      match ci:
        case 0n:
          (hw, ht) = h
          hw
        case 1n+cp:
          (hw, ht) = h
          RP.c5_nth(more, cp, ht, PT.PT.lt_succ_inv(cp, RP.wlen(more), hc))

# The whole response window is bytes.
def RP.rows_small(+rest: Nat, +y: Nat, +g0: Nat, +g1: Nat, +g2: Nat,
    +g3: Nat, +g4: Nat, +C: +List<+List<Nat>>, +rs: +List<U32>,
    +h5: RP.c5(C), +d2: Nat,
    +hlen: {Nat.is_le(FT.FT.pow2(d2), CS.CS.len(rs)) == True{} : Bool},
    +hy: {Nat.is_le(Nat.add(y, rest), FT.FT.pow2(d2)) == True{} : Bool}) ->
  PT.PT.SmallFrom(y, rest, RP.rows(rest, y, g0, g1, g2, g3, g4, C, rs)):
  match rest:
    case 0n:
      Unit{}
    case 1n+r:
      match C:
        case Nil{}:
          +r0 = RP.rows(r, Nat.add(1n, y), g0, g1, g2, g3, g4, Nil{},
            CS.CS.set(rs, y, 0))
          +hpad : {CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs),
                      Nat.add(y, 0n)) == 0 : U32} =
            RP.rows_pad(1n+r, y, 0n, g0, g1, g2, g3, g4, Nil{}, rs, d2,
              NatProof.Nat.is_lt_succ_self(0n), NatProof.Nat.is_le_zero_l(0n),
              hlen, hy)
          +hcell : {CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs),
                      y) == 0 : U32} =
            Equal.trans(U32,
              CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs), y),
              CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs),
                Nat.add(y, 0n)),
              0,
              Equal.sym(U32,
                CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs),
                  Nat.add(y, 0n)),
                CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs), y),
                Equal.cong(Nat, U32,
                  z => CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{},
                    rs), z),
                  Nat.add(y, 0n), y, NatProof.NatPrf.add_zero(y))),
              hpad)
          +hsmall : {Arr.Arr.u32_zero_from(8n,
                       CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{},
                         rs), y)) == True{} : Bool} =
            Equal.cong(U32, Bool, z => Arr.Arr.u32_zero_from(8n, z),
              CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs), y),
              0, hcell)
          (Equal.trans(Bool,
             Arr.Arr.u32_zero_from(8n,
               CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs), y)),
             Arr.Arr.u32_zero_from(8n, 0),
             True{}, hsmall, RP.zero_small()),
           RP.rows_small(r, Nat.add(1n, y), g0, g1, g2, g3, g4, Nil{},
             CS.CS.set(rs, y, 0), Unit{}, d2,
             RP.hlen_set(FT.FT.pow2(d2), rs, y, 0, hlen),
             RP.next_bound(d2, y, r, hy)))
        case Con{w, +more}:
          (hw5, ht5) = h5
          +v = RS.code_of(g0, g1, g2, g3, g4, w)
          +hn : {CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
                      Con{w, more}, rs), Nat.add(y, 0n)) == v : U32} =
            RP.rows_nth(1n+r, y, 0n, g0, g1, g2, g3, g4, Con{w, more}, rs,
              d2, NatProof.Nat.is_lt_succ_self(0n),
              NatProof.Nat.is_le_of_lt(0n, Nat.add(1n, RP.wlen(more)),
                NatProof.Nat.is_lt_succ_self(0n)),
              hlen, hy)
          +hcell : {CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
                        Con{w, more}, rs), y) == v : U32} =
            Equal.trans(U32,
              CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
                Con{w, more}, rs), y),
              CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
                Con{w, more}, rs), Nat.add(y, 0n)),
              v,
              Equal.sym(U32,
                CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
                  Con{w, more}, rs), Nat.add(y, 0n)),
                CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
                  Con{w, more}, rs), y),
                Equal.cong(Nat, U32,
                  z => CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
                    Con{w, more}, rs), z),
                  Nat.add(y, 0n), y, NatProof.NatPrf.add_zero(y))),
              hn)
          +hsmall : {Arr.Arr.u32_zero_from(8n, v) == True{} : Bool} =
            RP.code_small5(g0, g1, g2, g3, g4, w, hw5)
          (Equal.trans(Bool,
             Arr.Arr.u32_zero_from(8n,
               CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
                 Con{w, more}, rs), y)),
             Arr.Arr.u32_zero_from(8n, v),
             True{}, Equal.cong(U32, Bool, z => Arr.Arr.u32_zero_from(8n, z),
               CS.CS.nth(RP.rows(1n+r, y, g0, g1, g2, g3, g4,
                 Con{w, more}, rs), y), v, hcell),
             hsmall),
           RP.rows_small(r, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
             CS.CS.set(rs, y, v), ht5, d2,
             RP.hlen_set(FT.FT.pow2(d2), rs, y, v, hlen),
             RP.next_bound(d2, y, r, hy)))


# `feedback` of a five-letter word is a five-letter feedback.
def RP.feedback5_list(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +w: +List<Nat>, +h5: {RP.w5(w) == True{} : Bool}) ->
  {FF5.FF5.is_fb5(Feedback.feedback(
     g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))), w)) == True{} : Bool}:
  match w:
    case Nil{}:
      Empty.absurd(
        {FF5.FF5.is_fb5(Feedback.feedback(
           g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))), Nil{})) == True{}
         : Bool},
        Logic.Proof.false_ne_true(h5))
    case Con{w0, t1}:
      match t1:
        case Nil{}:
          Empty.absurd(
            {FF5.FF5.is_fb5(Feedback.feedback(
               g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
               w0 <> Nil{})) == True{} : Bool},
            Logic.Proof.false_ne_true(h5))
        case Con{w1, t2}:
          match t2:
            case Nil{}:
              Empty.absurd(
                {FF5.FF5.is_fb5(Feedback.feedback(
                   g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                   w0 <> (w1 <> Nil{}))) == True{} : Bool},
                Logic.Proof.false_ne_true(h5))
            case Con{w2, t3}:
              match t3:
                case Nil{}:
                  Empty.absurd(
                    {FF5.FF5.is_fb5(Feedback.feedback(
                       g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                       w0 <> (w1 <> (w2 <> Nil{})))) == True{} : Bool},
                    Logic.Proof.false_ne_true(h5))
                case Con{w3, t4}:
                  match t4:
                    case Nil{}:
                      Empty.absurd(
                        {FF5.FF5.is_fb5(Feedback.feedback(
                           g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                           w0 <> (w1 <> (w2 <> (w3 <> Nil{}))))) == True{}
                         : Bool},
                        Logic.Proof.false_ne_true(h5))
                    case Con{w4, t5}:
                      match t5:
                        case Nil{}:
                          FF5.FF5.feedback_len5(g0, g1, g2, g3, g4,
                            w0, w1, w2, w3, w4)
                        case Con{_, _}:
                          Empty.absurd(
                            {FF5.FF5.is_fb5(Feedback.feedback(
                               g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                               w0 <> (w1 <> (w2 <> (w3 <> (w4 <> t5))))))
                             == True{} : Bool},
                            Logic.Proof.false_ne_true(h5))

# The code of a five-letter word is `from_nat` of the base-3 feedback code.
def RP.code_of_list(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +w: +List<Nat>, +h5: {RP.w5(w) == True{} : Bool}) ->
  {RS.code_of(g0, g1, g2, g3, g4, w)
   == U32.from_nat(DCD.DC.base3(
        Feedback.feedback(
          g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))), w))) : U32}:
  match w:
    case Nil{}:
      Empty.absurd(
        {RS.code_of(g0, g1, g2, g3, g4, Nil{})
         == U32.from_nat(DCD.DC.base3(Feedback.feedback(
              g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))), Nil{}))) : U32},
        Logic.Proof.false_ne_true(h5))
    case Con{w0, t1}:
      match t1:
        case Nil{}:
          Empty.absurd(
            {RS.code_of(g0, g1, g2, g3, g4, w0 <> Nil{})
             == U32.from_nat(DCD.DC.base3(Feedback.feedback(
                  g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                  w0 <> Nil{}))) : U32},
            Logic.Proof.false_ne_true(h5))
        case Con{w1, t2}:
          match t2:
            case Nil{}:
              Empty.absurd(
                {RS.code_of(g0, g1, g2, g3, g4, w0 <> (w1 <> Nil{}))
                 == U32.from_nat(DCD.DC.base3(Feedback.feedback(
                      g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                      w0 <> (w1 <> Nil{})))) : U32},
                Logic.Proof.false_ne_true(h5))
            case Con{w2, t3}:
              match t3:
                case Nil{}:
                  Empty.absurd(
                    {RS.code_of(g0, g1, g2, g3, g4, w0 <> (w1 <> (w2 <> Nil{})))
                     == U32.from_nat(DCD.DC.base3(Feedback.feedback(
                          g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                          w0 <> (w1 <> (w2 <> Nil{}))))) : U32},
                    Logic.Proof.false_ne_true(h5))
                case Con{w3, t4}:
                  match t4:
                    case Nil{}:
                      Empty.absurd(
                        {RS.code_of(g0, g1, g2, g3, g4,
                           w0 <> (w1 <> (w2 <> (w3 <> Nil{}))))
                         == U32.from_nat(DCD.DC.base3(Feedback.feedback(
                              g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                              w0 <> (w1 <> (w2 <> (w3 <> Nil{})))))) : U32},
                        Logic.Proof.false_ne_true(h5))
                    case Con{w4, t5}:
                      match t5:
                        case Nil{}:
                          RP.code_of_spec(g0, g1, g2, g3, g4, w0, w1, w2, w3,
                            w4)
                        case Con{_, _}:
                          Empty.absurd(
                            {RS.code_of(g0, g1, g2, g3, g4,
                               w0 <> (w1 <> (w2 <> (w3 <> (w4 <> t5)))))
                             == U32.from_nat(DCD.DC.base3(Feedback.feedback(
                                  g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
                                  w0 <> (w1 <> (w2 <> (w3 <> (w4 <> t5)))))))
                             : U32},
                            Logic.Proof.false_ne_true(h5))

# The fill preserves the ghost list's length.
def RP.rows_len(+rest: Nat, +y: Nat, +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat,
    +g4: Nat, +C: +List<+List<Nat>>, +rs: +List<U32>) ->
  {CS.CS.len(RP.rows(rest, y, g0, g1, g2, g3, g4, C, rs)) == CS.CS.len(rs)
   : Nat}:
  match rest:
    case 0n:
      {==}
    case 1n+r:
      match C:
        case Nil{}:
          Equal.trans(Nat,
            CS.CS.len(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Nil{}, rs)),
            CS.CS.len(CS.CS.set(rs, y, 0)),
            CS.CS.len(rs),
            RP.rows_len(r, Nat.add(1n, y), g0, g1, g2, g3, g4, Nil{},
              CS.CS.set(rs, y, 0)),
            CS.CS.len_set(rs, y, 0))
        case Con{w, more}:
          +v = RS.code_of(g0, g1, g2, g3, g4, w)
          Equal.trans(Nat,
            CS.CS.len(RP.rows(1n+r, y, g0, g1, g2, g3, g4, Con{w, more}, rs)),
            CS.CS.len(CS.CS.set(rs, y, v)),
            CS.CS.len(rs),
            RP.rows_len(r, Nat.add(1n, y), g0, g1, g2, g3, g4, more,
              CS.CS.set(rs, y, v)),
            CS.CS.len_set(rs, y, v))

# Every candidate index of the set is below `n`.
def RP.IdxLt(+idxs: +List<Nat>, +n: Nat) -> Data:
  match idxs:
    case Nil{}:
      Unit
    case Con{ci, rest}:
      +Sigma<{Nat.is_lt(ci, n) == True{} : Bool}, _ => RP.IdxLt(rest, n)>

# The layout bounds `PT.RspCells` carries per candidate.
def RP.Lay(+tb: Nat, +words: Nat, +d: Nat, +idxs: +List<Nat>) -> Data:
  match idxs:
    case Nil{}:
      Unit
    case Con{ci, rest}:
      +Sigma<{Nat.is_lt(IX.IX.half(IX.IX.half(ci)), words) == True{} : Bool},
        _ => +Sigma<{Nat.is_lt(Nat.add(Nat.mul(4n, tb), ci), FT.FT.pow2(d))
                     == True{} : Bool},
          _ => RP.Lay(tb, words, d, rest)>>

def RP.idx_lt_le(+a: Nat, +n: Nat, +m: Nat,
    +h: {Nat.is_lt(a, n) == True{} : Bool},
    +hn: {Nat.is_le(n, m) == True{} : Bool}) ->
  {Nat.is_lt(a, m) == True{} : Bool}:
  NatProof.Nat.is_lt_le_trans(a, n, m, h, hn)

# `PT.RspCells` for the filled window, from the candidate list and the codes.
def RP.rsp_cells(+tb: Nat, +words: Nat, +d: Nat, +rs0: +List<U32>,
    +idxs: +List<Nat>, +ks: +List<Nat>, +C: +List<+List<Nat>>,
    +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +G: +List<+List<Nat>>, +g: Nat,
    +h5: RP.c5(C), +hcf: DCD.DC.NatCodesFromFeedback(G, C, g, idxs, ks),
    +hsize: {Nat.is_le(RP.wlen(C), Nat.mul(words, 4n)) == True{} : Bool},
    +hidx: RP.IdxLt(idxs, RP.wlen(C)),
    +hlay: RP.Lay(tb, words, d, idxs),
    +hg: {DCD.DC.nth_word(G, g)
          == g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))) : +List<Nat>},
    +hlen: {Nat.is_le(FT.FT.pow2(d), CS.CS.len(rs0)) == True{} : Bool},
    +hfitrow: {Nat.is_le(Nat.add(Nat.mul(4n, tb), Nat.mul(words, 4n)),
                FT.FT.pow2(d)) == True{} : Bool}) ->
  PT.PT.RspCells(tb, words, d,
    RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C, rs0),
    idxs, ks):
  match idxs:
    case Nil{}:
      Unit{}
    case Con{ci, rest}:
      (hc1, hct) = hcf
      (hi1, hit) = hidx
      (hl1, hlt1) = hlay
      (hl2, hlt2) = hlt1
      +hc1b : {CR.CR.nnth(ks, ci)
               == DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
                    DCD.DC.nth_word(C, ci))) : Nat} = hc1
    +hci : {Nat.is_lt(ci, Nat.mul(words, 4n)) == True{} : Bool} =
      RP.idx_lt_le(ci, RP.wlen(C), Nat.mul(words, 4n), hi1, hsize)
    +hcell : {CS.CS.nth(RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1,
                  g2, g3, g4, C, rs0), Nat.add(Nat.mul(4n, tb), ci))
              == RS.code_of(g0, g1, g2, g3, g4, DCD.DC.nth_word(C, ci)) : U32} =
      RP.rows_nth(Nat.mul(words, 4n), Nat.mul(4n, tb), ci, g0, g1, g2, g3, g4,
        C, rs0, d, hci, hi1, hlen, hfitrow)
    +h5w : {RP.w5(DCD.DC.nth_word(C, ci)) == True{} : Bool} =
      RP.c5_nth(C, ci, h5, hi1)
    +ecode : {RS.code_of(g0, g1, g2, g3, g4, DCD.DC.nth_word(C, ci))
              == U32.from_nat(DCD.DC.base3(Feedback.feedback(
                   DCD.DC.nth_word(G, g), DCD.DC.nth_word(C, ci)))) : U32} =
      Equal.trans(U32,
        RS.code_of(g0, g1, g2, g3, g4, DCD.DC.nth_word(C, ci)),
        U32.from_nat(DCD.DC.base3(Feedback.feedback(
          g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
          DCD.DC.nth_word(C, ci)))),
        U32.from_nat(DCD.DC.base3(Feedback.feedback(
          DCD.DC.nth_word(G, g), DCD.DC.nth_word(C, ci)))),
        RP.code_of_list(g0, g1, g2, g3, g4, DCD.DC.nth_word(C, ci), h5w),
        Equal.cong(+List<Feedback.Color>, U32,
          z => U32.from_nat(DCD.DC.base3(z)),
          Feedback.feedback(g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
            DCD.DC.nth_word(C, ci)),
          Feedback.feedback(DCD.DC.nth_word(G, g), DCD.DC.nth_word(C, ci)),
          Equal.cong(+List<Nat>, +List<Feedback.Color>,
            z => Feedback.feedback(z, DCD.DC.nth_word(C, ci)),
            g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
            DCD.DC.nth_word(G, g),
            Equal.sym(+List<Nat>, DCD.DC.nth_word(G, g),
              g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))), hg))))
    +hcode : {CS.CS.nth(RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1,
                  g2, g3, g4, C, rs0), Nat.add(Nat.mul(4n, tb), ci))
              == U32.from_nat(CR.CR.nnth(ks, ci)) : U32} =
      Equal.trans(U32,
        CS.CS.nth(RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3,
          g4, C, rs0), Nat.add(Nat.mul(4n, tb), ci)),
        RS.code_of(g0, g1, g2, g3, g4, DCD.DC.nth_word(C, ci)),
        U32.from_nat(CR.CR.nnth(ks, ci)),
        hcell,
        Equal.trans(U32,
          RS.code_of(g0, g1, g2, g3, g4, DCD.DC.nth_word(C, ci)),
          U32.from_nat(DCD.DC.base3(Feedback.feedback(
            DCD.DC.nth_word(G, g), DCD.DC.nth_word(C, ci)))),
          U32.from_nat(CR.CR.nnth(ks, ci)),
          ecode,
          Equal.cong(Nat, U32, z => U32.from_nat(z),
            DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
              DCD.DC.nth_word(C, ci))),
            CR.CR.nnth(ks, ci),
            Equal.sym(Nat, CR.CR.nnth(ks, ci),
              DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
                DCD.DC.nth_word(C, ci))), hc1b))))
    +hsmall : {Nat.is_lt(CR.CR.nnth(ks, ci), 243n) == True{} : Bool} =
      Equal.trans(Bool,
        Nat.is_lt(CR.CR.nnth(ks, ci), 243n),
        Nat.is_lt(DCD.DC.base3(Feedback.feedback(
          g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
          DCD.DC.nth_word(C, ci))), 243n),
        True{},
        Equal.trans(Bool,
          Nat.is_lt(CR.CR.nnth(ks, ci), 243n),
          Nat.is_lt(DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
            DCD.DC.nth_word(C, ci))), 243n),
          Nat.is_lt(DCD.DC.base3(Feedback.feedback(
            g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
            DCD.DC.nth_word(C, ci))), 243n),
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, 243n),
            CR.CR.nnth(ks, ci),
            DCD.DC.base3(Feedback.feedback(DCD.DC.nth_word(G, g),
              DCD.DC.nth_word(C, ci))), hc1),
          Equal.cong(+List<Feedback.Color>, Bool,
            z => Nat.is_lt(DCD.DC.base3(z), 243n),
            Feedback.feedback(DCD.DC.nth_word(G, g), DCD.DC.nth_word(C, ci)),
            Feedback.feedback(
              g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
              DCD.DC.nth_word(C, ci)),
            Equal.cong(+List<Nat>, +List<Feedback.Color>,
              z => Feedback.feedback(z, DCD.DC.nth_word(C, ci)),
              DCD.DC.nth_word(G, g),
              g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))), hg))),
        RP.base3_lt_list(Feedback.feedback(
          g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))),
          DCD.DC.nth_word(C, ci)),
          RP.feedback5_list(g0, g1, g2, g3, g4, DCD.DC.nth_word(C, ci), h5w)))
    (hcode,
     (hsmall,
      (hl1,
       (hl2,
        RP.rsp_cells(tb, words, d, rs0, rest, ks, C, g0, g1, g2, g3, g4, G, g,
          h5, hct, hsize, hit, hlt2, hg, hlen, hfitrow)))))

# The response fill's own contract: the written array's model is `rows`, every
# response cell is a byte and `PT.RspCells` holds.
def RP.fill_spec(+d: Nat, a: Array<U32>, +rs0: +List<U32>, +tb: Nat,
    +words: Nat, +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
    +C: +List<+List<Nat>>, +idxs: +List<Nat>, +ks: +List<Nat>,
    +G: +List<+List<Nat>>, +g: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
    +hlen0: {Nat.is_le(FT.FT.pow2(d), CS.CS.len(rs0)) == True{} : Bool},
    +hfitrow: {Nat.is_le(Nat.add(Nat.mul(4n, tb), Nat.mul(words, 4n)),
                FT.FT.pow2(d)) == True{} : Bool},
    +h5: RP.c5(C),
    +hcf: DCD.DC.NatCodesFromFeedback(G, C, g, idxs, ks),
    +hsize: {Nat.is_le(RP.wlen(C), Nat.mul(words, 4n)) == True{} : Bool},
    +hidx: RP.IdxLt(idxs, RP.wlen(C)),
    +hlay: RP.Lay(tb, words, d, idxs),
    +hg: {DCD.DC.nth_word(G, g)
          == g0 <> (g1 <> (g2 <> (g3 <> (g4 <> Nil{})))) : +List<Nat>},
    hs: CM.CM.Store(d, 0n, a, rs0)) ->
  CM.CM.Store(d, 0n,
    RS.fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C, a),
    RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C, rs0))
  & (PT.PT.AllBytes(tb, words,
       RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
         rs0))
     & PT.PT.RspCells(tb, words, d,
         RP.rows(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
           rs0),
         idxs, ks)):
  (RP.fill_go_spec(Nat.mul(words, 4n), d, a, rs0, Nat.mul(4n, tb), g0, g1, g2,
     g3, g4, C, hd, hfitrow, hlen0, hs),
   (RP.rows_small(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C,
      rs0, h5, d, hlen0, hfitrow),
    RP.rsp_cells(tb, words, d, rs0, idxs, ks, C, g0, g1, g2, g3, g4, G, g, h5,
      hcf, hsize, hidx, hlay, hg, hlen0, hfitrow)))
