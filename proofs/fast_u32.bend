# U32 comparisons are Nat comparisons of the values.
#
# `U32.cmp` compares two 32-bit words from the most significant bit down
# (`Word.cmp` recurses on the tail, which holds the higher bits, and lets the
# head decide only on a tie). `U32.to_nat` reads the word as a binary number,
# least significant bit first. FU.u32_cmp_nat ties the two together, so every
# U32 comparison in the solver can be reasoned about with Nat lemmas.
import Base

# Doubling keeps the order, and an odd number sits between two even ones.
def FU.cmp_dd(+x: Nat, +y: Nat) ->
  {Nat.cmp(Nat.double(x), Nat.double(y))
   == Word.cmp.fin(False{}, False{}, Nat.cmp(x, y)) : Cmp}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+yp:
      {==}
    case 1n+xp 0n:
      {==}
    case 1n+xp 1n+yp:
      FU.cmp_dd(xp, yp)

def FU.cmp_od(+x: Nat, +y: Nat) ->
  {Nat.cmp(1n+Nat.double(x), Nat.double(y))
   == Word.cmp.fin(True{}, False{}, Nat.cmp(x, y)) : Cmp}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+yp:
      {==}
    case 1n+xp 0n:
      {==}
    case 1n+xp 1n+yp:
      FU.cmp_od(xp, yp)

def FU.cmp_do(+x: Nat, +y: Nat) ->
  {Nat.cmp(Nat.double(x), 1n+Nat.double(y))
   == Word.cmp.fin(False{}, True{}, Nat.cmp(x, y)) : Cmp}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+yp:
      {==}
    case 1n+xp 0n:
      {==}
    case 1n+xp 1n+yp:
      FU.cmp_do(xp, yp)

def FU.cmp_oo(+x: Nat, +y: Nat) ->
  {Nat.cmp(1n+Nat.double(x), 1n+Nat.double(y))
   == Word.cmp.fin(True{}, True{}, Nat.cmp(x, y)) : Cmp}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+yp:
      {==}
    case 1n+xp 0n:
      {==}
    case 1n+xp 1n+yp:
      FU.cmp_oo(xp, yp)

def FU.word_cmp_step(+ab: Bool, +bb: Bool, +p: Nat, +at: Word(p), +bt: Word(p),
    +ih: {Word.cmp(p, at, bt)
          == Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)) : Cmp}) ->
  {Word.cmp.fin(ab, bb, Word.cmp(p, at, bt))
   == Nat.cmp(Word.to_nat(1n+p, WCon{ab, at}), Word.to_nat(1n+p, WCon{bb, bt}))
   : Cmp}:
  match ab bb:
    case False{} False{}:
      Equal.trans(Cmp,
        Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt)),
        Word.cmp.fin(False{}, False{},
          Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt))),
        Nat.cmp(Nat.double(Word.to_nat(p, at)), Nat.double(Word.to_nat(p, bt))),
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(False{}, False{}, c),
          Word.cmp(p, at, bt),
          Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)), ih),
        Equal.sym(Cmp,
          Nat.cmp(Nat.double(Word.to_nat(p, at)), Nat.double(Word.to_nat(p, bt))),
          Word.cmp.fin(False{}, False{},
            Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt))),
          FU.cmp_dd(Word.to_nat(p, at), Word.to_nat(p, bt))))
    case True{} False{}:
      Equal.trans(Cmp,
        Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt)),
        Word.cmp.fin(True{}, False{},
          Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt))),
        Nat.cmp(1n+Nat.double(Word.to_nat(p, at)), Nat.double(Word.to_nat(p, bt))),
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(True{}, False{}, c),
          Word.cmp(p, at, bt),
          Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)), ih),
        Equal.sym(Cmp,
          Nat.cmp(1n+Nat.double(Word.to_nat(p, at)), Nat.double(Word.to_nat(p, bt))),
          Word.cmp.fin(True{}, False{},
            Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt))),
          FU.cmp_od(Word.to_nat(p, at), Word.to_nat(p, bt))))
    case False{} True{}:
      Equal.trans(Cmp,
        Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt)),
        Word.cmp.fin(False{}, True{},
          Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt))),
        Nat.cmp(Nat.double(Word.to_nat(p, at)), 1n+Nat.double(Word.to_nat(p, bt))),
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(False{}, True{}, c),
          Word.cmp(p, at, bt),
          Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)), ih),
        Equal.sym(Cmp,
          Nat.cmp(Nat.double(Word.to_nat(p, at)), 1n+Nat.double(Word.to_nat(p, bt))),
          Word.cmp.fin(False{}, True{},
            Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt))),
          FU.cmp_do(Word.to_nat(p, at), Word.to_nat(p, bt))))
    case True{} True{}:
      Equal.trans(Cmp,
        Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt)),
        Word.cmp.fin(True{}, True{},
          Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt))),
        Nat.cmp(1n+Nat.double(Word.to_nat(p, at)),
                1n+Nat.double(Word.to_nat(p, bt))),
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(True{}, True{}, c),
          Word.cmp(p, at, bt),
          Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)), ih),
        Equal.sym(Cmp,
          Nat.cmp(1n+Nat.double(Word.to_nat(p, at)),
                  1n+Nat.double(Word.to_nat(p, bt))),
          Word.cmp.fin(True{}, True{},
            Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt))),
          FU.cmp_oo(Word.to_nat(p, at), Word.to_nat(p, bt))))

def FU.word_cmp_nat(+m: Nat, +a: Word(m), +b: Word(m)) ->
  {Word.cmp(m, a, b) == Nat.cmp(Word.to_nat(m, a), Word.to_nat(m, b)) : Cmp}:
  match m:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          FU.word_cmp_step(ab, bb, p, at, bt, FU.word_cmp_nat(p, at, bt))

def FU.u32_cmp_nat(+a: U32, +b: U32) ->
  {U32.cmp(a, b) == Nat.cmp(U32.to_nat(a), U32.to_nat(b)) : Cmp}:
  match a b:
    case U32{+wa} U32{+wb}:
      FU.word_cmp_nat(32n, wa, wb)

def FU.u32_is_lt_nat(+a: U32, +b: U32) ->
  {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(a, b),
    Nat.cmp(U32.to_nat(a), U32.to_nat(b)), FU.u32_cmp_nat(a, b))

def FU.u32_is_le_nat(+a: U32, +b: U32) ->
  {U32.is_le(a, b) == Nat.is_le(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(a, b),
    Nat.cmp(U32.to_nat(a), U32.to_nat(b)), FU.u32_cmp_nat(a, b))

def FU.u32_is_gt_nat(+a: U32, +b: U32) ->
  {U32.is_gt(a, b) == Nat.is_gt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), U32.cmp(a, b),
    Nat.cmp(U32.to_nat(a), U32.to_nat(b)), FU.u32_cmp_nat(a, b))

def FU.u32_is_ge_nat(+a: U32, +b: U32) ->
  {U32.is_ge(a, b) == Nat.is_ge(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(a, b),
    Nat.cmp(U32.to_nat(a), U32.to_nat(b)), FU.u32_cmp_nat(a, b))

def FU.u32_is_eq_nat(+a: U32, +b: U32) ->
  {U32.is_eq(a, b) == Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b),
    Nat.cmp(U32.to_nat(a), U32.to_nat(b)), FU.u32_cmp_nat(a, b))
