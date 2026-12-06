# U32 comparisons are Nat comparisons of the values.
#
# `U32.cmp` compares two 32-bit words from the most significant bit down
# (`Word.cmp` recurses on the tail, which holds the higher bits, and lets the
# head decide only on a tie). `U32.to_nat` reads the word as a binary number,
# least significant bit first. FU.u32_cmp_nat ties the two together, so every
# U32 comparison in the solver can be reasoned about with Nat lemmas.
import Base
import ./logic.bend as Logic
import ./nat.bend as NatProof
import ./fast_arith.bend as FA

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

# ---------------------------------------------------------------------------
# Addition without overflow is Nat addition
# ---------------------------------------------------------------------------

def FU.b2n(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

# 2^m with doubling, the shape Word.to_nat recurses with.
def FU.pw(m: Nat) -> Nat:
  match m:
    case 0n:
      1n
    case 1n+p:
      Nat.double(FU.pw(p))

def FU.double_add(+x: Nat, +y: Nat) ->
  {Nat.double(Nat.add(x, y)) == Nat.add(Nat.double(x), Nat.double(y)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+xp:
      Equal.cong(Nat, Nat, z => 2n+z,
        Nat.double(Nat.add(xp, y)), Nat.add(Nat.double(xp), Nat.double(y)),
        FU.double_add(xp, y))

# ((x + p) + (y + q)) + z = ((x + y) + z) + (p + q)
def FU.rearr1(+x: Nat, +p: Nat, +y: Nat, +q: Nat, +z: Nat) ->
  {Nat.add(Nat.add(Nat.add(x, p), Nat.add(y, q)), z)
   == Nat.add(Nat.add(Nat.add(x, y), z), Nat.add(p, q)) : Nat}:
  +xy : Nat = Nat.add(x, y)
  +pq : Nat = Nat.add(p, q)
  Equal.trans(Nat,
    Nat.add(Nat.add(Nat.add(x, p), Nat.add(y, q)), z),
    Nat.add(Nat.add(xy, pq), z),
    Nat.add(Nat.add(xy, z), pq),
    Equal.cong(Nat, Nat, w => Nat.add(w, z),
      Nat.add(Nat.add(x, p), Nat.add(y, q)), Nat.add(xy, pq),
      NatProof.NatPrf.add4(x, p, y, q)),
    Equal.trans(Nat,
      Nat.add(Nat.add(xy, pq), z),
      Nat.add(xy, Nat.add(pq, z)),
      Nat.add(Nat.add(xy, z), pq),
      NatProof.NatPrf.add_assoc(xy, pq, z),
      Equal.trans(Nat,
        Nat.add(xy, Nat.add(pq, z)),
        Nat.add(xy, Nat.add(z, pq)),
        Nat.add(Nat.add(xy, z), pq),
        Equal.cong(Nat, Nat, w => Nat.add(xy, w),
          Nat.add(pq, z), Nat.add(z, pq), NatProof.NatPrf.add_comm(pq, z)),
        Equal.sym(Nat, Nat.add(Nat.add(xy, z), pq), Nat.add(xy, Nat.add(z, pq)),
          NatProof.NatPrf.add_assoc(xy, z, pq)))))

# s + (D + K) = (s + K) + D
def FU.rearr2(+s: Nat, +d: Nat, +k: Nat) ->
  {Nat.add(s, Nat.add(d, k)) == Nat.add(Nat.add(s, k), d) : Nat}:
  Equal.trans(Nat,
    Nat.add(s, Nat.add(d, k)),
    Nat.add(s, Nat.add(k, d)),
    Nat.add(Nat.add(s, k), d),
    Equal.cong(Nat, Nat, w => Nat.add(s, w), Nat.add(d, k), Nat.add(k, d),
      NatProof.NatPrf.add_comm(d, k)),
    Equal.sym(Nat, Nat.add(Nat.add(s, k), d), Nat.add(s, Nat.add(k, d)),
      NatProof.NatPrf.add_assoc(s, k, d)))

# One digit of a binary sum: if the three input bits add up to s + 2k, then
# the full sums agree.
def FU.digit(+x: Nat, +y: Nat, +z: Nat, +s: Nat, +k: Nat, +a: Nat, +b: Nat,
    +hd: {Nat.add(Nat.add(x, y), z) == Nat.add(s, Nat.double(k)) : Nat}) ->
  {Nat.add(Nat.add(Nat.add(x, Nat.double(a)), Nat.add(y, Nat.double(b))), z)
   == Nat.add(s, Nat.double(Nat.add(Nat.add(a, b), k))) : Nat}:
  +da : Nat = Nat.double(a)
  +db : Nat = Nat.double(b)
  +dk : Nat = Nat.double(k)
  +l1 : {Nat.add(Nat.add(Nat.add(x, da), Nat.add(y, db)), z)
         == Nat.add(Nat.add(s, dk), Nat.add(da, db)) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(Nat.add(x, da), Nat.add(y, db)), z),
      Nat.add(Nat.add(Nat.add(x, y), z), Nat.add(da, db)),
      Nat.add(Nat.add(s, dk), Nat.add(da, db)),
      FU.rearr1(x, da, y, db, z),
      Equal.cong(Nat, Nat, w => Nat.add(w, Nat.add(da, db)),
        Nat.add(Nat.add(x, y), z), Nat.add(s, dk), hd))
  +r1 : {Nat.double(Nat.add(Nat.add(a, b), k))
         == Nat.add(Nat.add(da, db), dk) : Nat} =
    Equal.trans(Nat,
      Nat.double(Nat.add(Nat.add(a, b), k)),
      Nat.add(Nat.double(Nat.add(a, b)), dk),
      Nat.add(Nat.add(da, db), dk),
      FU.double_add(Nat.add(a, b), k),
      Equal.cong(Nat, Nat, w => Nat.add(w, dk),
        Nat.double(Nat.add(a, b)), Nat.add(da, db), FU.double_add(a, b)))
  +r2 : {Nat.add(s, Nat.double(Nat.add(Nat.add(a, b), k)))
         == Nat.add(Nat.add(s, dk), Nat.add(da, db)) : Nat} =
    Equal.trans(Nat,
      Nat.add(s, Nat.double(Nat.add(Nat.add(a, b), k))),
      Nat.add(s, Nat.add(Nat.add(da, db), dk)),
      Nat.add(Nat.add(s, dk), Nat.add(da, db)),
      Equal.cong(Nat, Nat, w => Nat.add(s, w),
        Nat.double(Nat.add(Nat.add(a, b), k)), Nat.add(Nat.add(da, db), dk), r1),
      FU.rearr2(s, Nat.add(da, db), dk))
  Equal.trans(Nat,
    Nat.add(Nat.add(Nat.add(x, da), Nat.add(y, db)), z),
    Nat.add(Nat.add(s, dk), Nat.add(da, db)),
    Nat.add(s, Nat.double(Nat.add(Nat.add(a, b), k))),
    l1,
    Equal.sym(Nat, Nat.add(s, Nat.double(Nat.add(Nat.add(a, b), k))),
      Nat.add(Nat.add(s, dk), Nat.add(da, db)), r2))

# One bit position of Word.adc: the recursive result closes the digit.
def FU.adc_step(+x: Nat, +y: Nat, +z: Bool, +s: Bool, +k: Bool, +p: Nat,
    +at: Word(p), +bt: Word(p),
    +hd: {Nat.add(Nat.add(x, y), FU.b2n(z))
          == Nat.add(FU.b2n(s), Nat.double(FU.b2n(k))) : Nat},
    +ih: {Word.to_nat(p, Word.adc(p, at, bt, False{}, k))
          == Nat.add(Nat.add(Word.to_nat(p, at), Word.to_nat(p, bt)), FU.b2n(k))
          : Nat}) ->
  {Nat.add(FU.b2n(s), Nat.double(Word.to_nat(p, Word.adc(p, at, bt, False{}, k))))
   == Nat.add(Nat.add(Nat.add(x, Nat.double(Word.to_nat(p, at))),
                      Nat.add(y, Nat.double(Word.to_nat(p, bt)))),
              FU.b2n(z)) : Nat}:
  +va : Nat = Word.to_nat(p, at)
  +vb : Nat = Word.to_nat(p, bt)
  +xx : Nat = Nat.add(Nat.add(va, vb), FU.b2n(k))
  +sum : Nat = Nat.add(Nat.add(Nat.add(x, Nat.double(va)),
                               Nat.add(y, Nat.double(vb))), FU.b2n(z))
  Equal.trans(Nat,
    Nat.add(FU.b2n(s), Nat.double(Word.to_nat(p, Word.adc(p, at, bt, False{}, k)))),
    Nat.add(FU.b2n(s), Nat.double(xx)),
    sum,
    Equal.cong(Nat, Nat, w => Nat.add(FU.b2n(s), Nat.double(w)),
      Word.to_nat(p, Word.adc(p, at, bt, False{}, k)), xx, ih),
    Equal.sym(Nat, sum, Nat.add(FU.b2n(s), Nat.double(xx)),
      FU.digit(x, y, FU.b2n(z), FU.b2n(s), FU.b2n(k), va, vb, hd)))

# The top bit of a non-empty tail does not depend on the bit below it.
def FU.top_tail(+q: Nat, +d: Bool, +w: Word(1n+q),
    +h: {FA.FA.msb(1n+q, d, w) == False{} : Bool}) ->
  {FA.FA.msb(1n+q, False{}, w) == False{} : Bool}:
  match w:
    case WCon{+b, +t}:
      h

# Word addition with carry-in c is Nat addition when both top bits are 0
# (the true sum is then below 2^m, so nothing is lost).
def FU.adc_top(+p: Nat, +a: Word(1n+p), +b: Word(1n+p), +c: Bool,
    +ha: {FA.FA.msb(1n+p, False{}, a) == False{} : Bool},
    +hb: {FA.FA.msb(1n+p, False{}, b) == False{} : Bool}) ->
  {Word.to_nat(1n+p, Word.adc(1n+p, a, b, False{}, c))
   == Nat.add(Nat.add(Word.to_nat(1n+p, a), Word.to_nat(1n+p, b)), FU.b2n(c))
   : Nat}:
  match p:
    case 0n:
      match a b c:
        case WCon{False{}, WNil{}} WCon{False{}, WNil{}} False{}:
          {==}
        case WCon{False{}, WNil{}} WCon{False{}, WNil{}} True{}:
          {==}
        case WCon{False{}, WNil{}} WCon{True{}, WNil{}} False{}:
          Empty.absurd({Word.to_nat(1n, Word.adc(1n, WCon{False{}, WNil{}}, WCon{True{}, WNil{}}, False{}, False{})) == Nat.add(Nat.add(Word.to_nat(1n, WCon{False{}, WNil{}}), Word.to_nat(1n, WCon{True{}, WNil{}})), FU.b2n(False{})) : Nat},
            Logic.Proof.false_ne_true(Equal.sym(Bool, True{}, False{}, hb)))
        case WCon{False{}, WNil{}} WCon{True{}, WNil{}} True{}:
          Empty.absurd({Word.to_nat(1n, Word.adc(1n, WCon{False{}, WNil{}}, WCon{True{}, WNil{}}, False{}, True{})) == Nat.add(Nat.add(Word.to_nat(1n, WCon{False{}, WNil{}}), Word.to_nat(1n, WCon{True{}, WNil{}})), FU.b2n(True{})) : Nat},
            Logic.Proof.false_ne_true(Equal.sym(Bool, True{}, False{}, hb)))
        case WCon{True{}, WNil{}} WCon{+bb, WNil{}} +cc:
          Empty.absurd({Word.to_nat(1n, Word.adc(1n, WCon{True{}, WNil{}}, WCon{bb, WNil{}}, False{}, cc)) == Nat.add(Nat.add(Word.to_nat(1n, WCon{True{}, WNil{}}), Word.to_nat(1n, WCon{bb, WNil{}})), FU.b2n(cc)) : Nat},
            Logic.Proof.false_ne_true(Equal.sym(Bool, True{}, False{}, ha)))
    case 1n+q:
      match a b c:
        case WCon{False{}, +at} WCon{False{}, +bt} False{}:
          FU.adc_step(0n, 0n, False{}, False{}, False{}, 1n+q, at, bt, {==},
            FU.adc_top(q, at, bt, False{},
              FU.top_tail(q, False{}, at, ha), FU.top_tail(q, False{}, bt, hb)))
        case WCon{False{}, +at} WCon{False{}, +bt} True{}:
          FU.adc_step(0n, 0n, True{}, True{}, False{}, 1n+q, at, bt, {==},
            FU.adc_top(q, at, bt, False{},
              FU.top_tail(q, False{}, at, ha), FU.top_tail(q, False{}, bt, hb)))
        case WCon{False{}, +at} WCon{True{}, +bt} False{}:
          FU.adc_step(0n, 1n, False{}, True{}, False{}, 1n+q, at, bt, {==},
            FU.adc_top(q, at, bt, False{},
              FU.top_tail(q, False{}, at, ha), FU.top_tail(q, True{}, bt, hb)))
        case WCon{False{}, +at} WCon{True{}, +bt} True{}:
          FU.adc_step(0n, 1n, True{}, False{}, True{}, 1n+q, at, bt, {==},
            FU.adc_top(q, at, bt, True{},
              FU.top_tail(q, False{}, at, ha), FU.top_tail(q, True{}, bt, hb)))
        case WCon{True{}, +at} WCon{False{}, +bt} False{}:
          FU.adc_step(1n, 0n, False{}, True{}, False{}, 1n+q, at, bt, {==},
            FU.adc_top(q, at, bt, False{},
              FU.top_tail(q, True{}, at, ha), FU.top_tail(q, False{}, bt, hb)))
        case WCon{True{}, +at} WCon{False{}, +bt} True{}:
          FU.adc_step(1n, 0n, True{}, False{}, True{}, 1n+q, at, bt, {==},
            FU.adc_top(q, at, bt, True{},
              FU.top_tail(q, True{}, at, ha), FU.top_tail(q, False{}, bt, hb)))
        case WCon{True{}, +at} WCon{True{}, +bt} False{}:
          FU.adc_step(1n, 1n, False{}, False{}, True{}, 1n+q, at, bt, {==},
            FU.adc_top(q, at, bt, True{},
              FU.top_tail(q, True{}, at, ha), FU.top_tail(q, True{}, bt, hb)))
        case WCon{True{}, +at} WCon{True{}, +bt} True{}:
          FU.adc_step(1n, 1n, True{}, True{}, True{}, 1n+q, at, bt, {==},
            FU.adc_top(q, at, bt, True{},
              FU.top_tail(q, True{}, at, ha), FU.top_tail(q, True{}, bt, hb)))

# U32 addition of two values below 2^31 is Nat addition.
def FU.u32_add_nat(+a: U32, +b: U32,
    +ha: {U32.is_lt(a, 2147483648) == True{} : Bool},
    +hb: {U32.is_lt(b, 2147483648) == True{} : Bool}) ->
  {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.trans(Nat,
        Word.to_nat(32n, Word.adc(32n, wa, wb, False{}, False{})),
        Nat.add(Nat.add(Word.to_nat(32n, wa), Word.to_nat(32n, wb)), 0n),
        Nat.add(Word.to_nat(32n, wa), Word.to_nat(32n, wb)),
        FU.adc_top(31n, wa, wb, False{}, FA.FA.lt_hyp(wa, ha), FA.FA.lt_hyp(wb, hb)),
        NatProof.NatPrf.add_zero(Nat.add(Word.to_nat(32n, wa), Word.to_nat(32n, wb))))
