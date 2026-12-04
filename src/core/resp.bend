# Response-cell fill for the packed feedback table.
#
# The count machine reads the packed table with `fb = 4*tb`: slot `fb + ci` is
# byte `ci & 3` of word `tb + ci/4`, and the byte is a base-3 response code
# (digit order gray 0, green 1, yellow 2, position 0 least significant).  This
# file writes those response codes: slot `4*tb + x` gets the code of candidate
# `x` for `x` below the candidate count and 0 for the padding up to `4*words`.
#
# The code of a pair is computed with the certified solver's
# `SolveFast.feedback_code5` (a 2-bit-per-colour code, `Gray = 0`,
# `Yellow = 1`, `Green = 2`) and converted to the base-3 digit order the table
# uses.  The conversion is five field extracts (constant shifts and masks) and
# a Horner fold with additions only, so no list, `Nat` buffer or record is built
# per pair.  This is a once-per-table build, not the count loop.
import Base
import ../solve_fast.bend as SolveFast
import ./arith.bend as A

# Base-3 digit of a 2-bit colour field: gray 0 -> 0, yellow 1 -> 2,
# green 2 -> 1.  (The prototype's `resp` digit order, not `Color.num`.)
# Branchless: `eq01 f 0` is 1 exactly on gray, so the digit is
# `(1 - eq01) * (3 - f)`, i.e. 0, 2 or 1.
def dig(+f: U32) -> U32:
  U32.mul(U32.sub(1, A.eq01(f, 0)), U32.sub(3, f))

# Three times a value with additions only (`U32.mul` recurses on the bits of
# its first argument, so the proof side would need a multiplication law; the
# Horner fold only ever needs `3*h`).
def mul3(+h: U32) -> U32:
  U32.add(h, U32.add(h, h))

# Little-endian base-3 value of five digits, most significant outermost.
def code3_of(+d0: U32, +d1: U32, +d2: U32, +d3: U32, +d4: U32) -> U32:
  U32.add(d0,
    mul3(U32.add(d1,
      mul3(U32.add(d2,
        mul3(U32.add(d3, mul3(d4))))))))

# The base-3 code of a 2-bit-per-colour response code.  Field `i` sits at bits
# `2i..2i+1`, so `and(code, 3<<2i)` keeps it and `shrn` by `2i` brings it down.
def code3(+code: U32) -> U32:
  code3_of(dig(U32.and(code, 3)),
    dig(U32.shrn(U32.and(code, 12), 2n)),
    dig(U32.shrn(U32.and(code, 48), 4n)),
    dig(U32.shrn(U32.and(code, 192), 6n)),
    dig(U32.shrn(U32.and(code, 768), 8n)))

# The base-3 response code of guess word `g0..g4` against candidate word
# `w0..w4`.
def resp_of(+g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
            +w0: Nat, +w1: Nat, +w2: Nat, +w3: Nat, +w4: Nat) -> U32:
  code3(SolveFast.feedback_code5(g0, g1, g2, g3, g4, w0, w1, w2, w3, w4))

# Write `rest` response slots starting at flat slot `4*tb + x`.  The candidate
# list is consumed one word per slot; once it is exhausted the remaining slots
# get 0, so every cell of the response region holds a byte and the pack's byte
# extraction needs no stale-cell assumption.  A word that is not five letters
# stops the fill (the caller guarantees five-letter words).
def fill_go(+rest: Nat, +y: Nat,
            +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
            C: +List<+List<Nat>>, a: Array<U32>) -> Array<U32>:
  match rest:
    case 0n:
      a
    case 1n+r:
      match C:
        case Nil{}:
          fill_go(r, Nat.add(1n, y), g0, g1, g2, g3, g4, Nil{},
            Array.set(U32, a, U32.from_nat(y), 0))
        case Con{w, more}:
          match w:
            case Nil{}:
              a
            case Con{w0, t1}:
              match t1:
                case Nil{}:
                  a
                case Con{w1, t2}:
                  match t2:
                    case Nil{}:
                      a
                    case Con{w2, t3}:
                      match t3:
                        case Nil{}:
                          a
                        case Con{w3, t4}:
                          match t4:
                            case Nil{}:
                              a
                            case Con{w4, t5}:
                              match t5:
                                case Nil{}:
                                  fill_go(r, Nat.add(1n, y),
                                    g0, g1, g2, g3, g4, more,
                                    Array.set(U32, a, U32.from_nat(y),
                                      resp_of(g0, g1, g2, g3, g4,
                                        w0, w1, w2, w3, w4)))
                                case Con{_, _}:
                                  a

# Fill the response cells of one guess row: `words` packed words, i.e.
# `4*words` flat slots, starting at absolute slot `4*tb`.
def fill_row(a: Array<U32>, +tb: Nat, +words: Nat,
             +g0: Nat, +g1: Nat, +g2: Nat, +g3: Nat, +g4: Nat,
             C: +List<+List<Nat>>) -> Array<U32>:
  fill_go(Nat.mul(words, 4n), Nat.mul(4n, tb), g0, g1, g2, g3, g4, C, a)
