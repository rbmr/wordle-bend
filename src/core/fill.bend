# Packed feedback-table fill.
#
# The response table is a flat `Array<U32>` of base-3 response codes, four
# codes per cell, exactly the layout `src/core/packed.bend` reads and the
# prototype's `tab.pack_fb` builds:
#
#   word `k` = pack4(cells[4k], cells[4k+1], cells[4k+2], cells[4k+3])
#
# with the bytes little-endian (`code 0` in the low byte).  Packing is in
# place and ascending.  Ascending order is safe: when word `k` is written the
# only cells already overwritten are `0..k-1`, all strictly below the four
# sources `4k..4k+3`, so no source word has been clobbered.
#
# `pack` is a once-per-table build, not part of the search loop; it uses the
# natural-number cursor so the proof can talk about the four source cells with
# `Nat` indices.  The state machine mirrors the prototype's `pack_go`: four
# reads accumulate the word, the fifth step writes it.  The read pair is
# threaded through `p`, so the kernel never has to destructure a computed
# `Array.get` result.
import Base

# Four response codes in one 32-bit word, little byte first.  This is the same
# expression the prototype's `pack_go` phase 4 writes and the proof-side
# `FL.pack4` names.
def pack4(+c0: U32, +c1: U32, +c2: U32, +c3: U32) -> U32:
  U32.or(U32.or(U32.or(c0, U32.shln(c1, 8n)), U32.shln(c2, 16n)),
         U32.shln(c3, 24n))

# `rest` words left, current word `k`, phase 0..3: `p` is the source cell just
# read (byte 0..3 of the word); phase 4: `acc` is the finished word and `p` is
# the array returned by the write.  `acc` is the partially packed word.
def pack_go(+fuel: Nat, +ph: U32, +rest: Nat, +k: Nat, +acc: U32,
            p: Array<U32> & U32) -> Array<U32>:
  match fuel:
    case 0n:
      (a0, _) = p
      a0
    case 1n+f:
      match ph:
        case 0:
          (a1, +v) = p
          +b = Nat.mul(4n, k)
          pack_go(f, 1, rest, k, v,
            Array.get(U32, a1, U32.from_nat(Nat.add(b, 1n))))
        case 1:
          (a1, +v) = p
          +b = Nat.mul(4n, k)
          pack_go(f, 2, rest, k, U32.or(acc, U32.shln(v, 8n)),
            Array.get(U32, a1, U32.from_nat(Nat.add(b, 2n))))
        case 2:
          (a1, +v) = p
          +b = Nat.mul(4n, k)
          pack_go(f, 3, rest, k, U32.or(acc, U32.shln(v, 16n)),
            Array.get(U32, a1, U32.from_nat(Nat.add(b, 3n))))
        case 3:
          (a1, +v) = p
          +w = U32.or(acc, U32.shln(v, 24n))
          a2 = Array.set(U32, a1, U32.from_nat(k), w)
          pack_go(f, 4, rest, k, 0, (a2, 0))
        case 4:
          match rest:
            case 0n:
              (a1, _) = p
              a1
            case 1n+rm:
              (a1, _) = p
              +k2 = Nat.add(1n, k)
              +b2 = Nat.mul(4n, k2)
              pack_go(f, 0, rm, k2, 0,
                Array.get(U32, a1, U32.from_nat(b2)))
        case _:
          (a1, _) = p
          a1

# Pack the first `words` words of the response table in place.  Fuel is five
# steps per word: four reads and one write.  The first source cell is read
# here so phase 0 receives it as its pair.
def pack(a: Array<U32>, +words: Nat) -> Array<U32>:
  pack_go(Nat.add(Nat.mul(words, 5n), 1n), 0, words, 0n, 0,
    Array.get(U32, a, U32.from_nat(0n)))
