# Command-line entry point for the proof-ready fast solver.
#
#   fast <guesses> <candidates> [mode] [--tree FILE]
#
# mode 70000 runs the parallel root. The guards below decline inputs the flat
# layout cannot represent; in that case, and whenever the tree rebuild or its
# runtime check fails, the proven solver src/solve_k.bend produces the tree.
import Base
import ./geo.bend as G
import ./tab.bend as T
import ./driver.bend as D
import ./engine.bend as E
import ./rebuild.bend as R
import ./check.bend as Check
import ../tree.bend as Tree
import ../json.bend as Json
import ../solve_k.bend as SolveK
import ../feedback.bend as F

# ------------------------------------------------------------------- input ---

def chunk_size() -> U32:
  1000000

def max_chunks() -> Nat:
  1000n

def open_result(path: String, opened: Result<&1, &1, U32 & String, File>) -> IO(File):
  match opened:
    case Done{file}:
      IO.pure(File, file)
    case Fail{e}:
      (code, message) = e
      IO.die(File, 1, "error: cannot open " ++ path ++ ": " ++ message)

def close_then_die(file: File, +message: String) -> IO(List<&2, String>):
  do IO<List<&2, String>>:
    Unit <- File.close(file)
    IO.die(List<&2, String>, 1, message)

type Reading is Type:
  NeedRead{file: File}
  HaveChunk{pair: File & Result<&1, &1, U32 & String, String>}

def read_loop(fuel: Nat, +acc: List<&2, String>, +path: String,
              state: Reading) -> IO(List<&2, String>):
  match fuel:
    case 0n:
      IO.die(List<&2, String>, 1, "error: " ++ path ++ " is too large to read")
    case 1n+rest:
      match state:
        case NeedRead{file}:
          IO.bind(File & Result<&1, &1, U32 & String, String>, List<&2, String>,
                  File.read(file, chunk_size()),
                  pair => read_loop(rest, acc, path, HaveChunk{pair}))
        case HaveChunk{pair}:
          (file, result) = pair
          match result:
            case Fail{e}:
              (code, message) = e
              close_then_die(file, "error: cannot read " ++ path ++ ": " ++ message)
            case Done{+text}:
              match text:
                case SNil{}:
                  do IO<List<&2, String>>:
                    Unit <- File.close(file)
                    IO.pure(List<&2, String>, acc)
                case SCon{h, t}:
                  read_loop(rest, SCon{h, t} <> acc, path, NeedRead{file})

def read_file(+path: String) -> IO(String):
  do IO<String>:
    opened : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    file : File <- open_result(path, opened)
    chunks : List<&2, String> <- read_loop(max_chunks(), Nil{}, path, NeedRead{file})
    return String.concat(List.reverse(&2, String, chunks))

def word_of_string(s: String) -> +List<Nat>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{c}, t}:
      U32.to_nat(c) <> word_of_string(t)

def keep_line(word: String, +rest: List<&2, String>) -> List<&2, String>:
  match word:
    case SNil{}:
      rest
    case SCon{h, t}:
      SCon{h, t} <> rest

def trimmed_lines(lines: +List<String>) -> +List<String>:
  match lines:
    case Nil{}:
      Nil{}
    case Con{line, rest}:
      keep_line(String.trim(line), trimmed_lines(rest))

def words_of_lines(lines: +List<String>) -> +List<+List<Nat>>:
  match lines:
    case Nil{}:
      Nil{}
    case Con{line, rest}:
      word_of_string(line) <> words_of_lines(rest)

def words_of_text(text: String) -> +List<+List<Nat>>:
  words_of_lines(trimmed_lines(String.lines(text)))

# ------------------------------------------------------------------ guards ---

def len_words(+ws: +List<+List<Nat>>) -> Nat:
  match ws:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+len_words(rest)

def member_word(+w: +List<Nat>, +G: +List<+List<Nat>>) -> Bool:
  match G:
    case Nil{}:
      False{}
    case Con{+h, rest}:
      F.Bool.case(Bool, F.word_eq(w, h), True{}, member_word(w, rest))

def has_dup(+ws: +List<+List<Nat>>) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{+h, +rest}:
      Bool.or(member_word(h, rest), has_dup(rest))

def all_in(+C: +List<+List<Nat>>, +G: +List<+List<Nat>>) -> Bool:
  match C:
    case Nil{}:
      True{}
    case Con{+h, +rest}:
      Bool.and(member_word(h, G), all_in(rest, G))

def guard_m(member: Bool) -> U32:
  match member:
    case True{}:
      0
    case False{}:
      4

def guard_d(dups: Bool, member: Bool) -> U32:
  match dups:
    case True{}:
      1
    case False{}:
      guard_m(member)

def guard_g(gok: Bool, dups: Bool, member: Bool) -> U32:
  match gok:
    case True{}:
      guard_d(dups, member)
    case False{}:
      3

def guard_cards(cok: Bool, gok: Bool, dups: Bool, member: Bool) -> U32:
  match cok:
    case True{}:
      guard_g(gok, dups, member)
    case False{}:
      2

# Packed-word versions of the two guards (same answers, see check.bend):
# every candidate in G, and no candidate twice (a word that does not pack
# sends the duplicate test back to the word lists).
def all_in_f(+C: +List<+List<Nat>>, +G: +List<+List<Nat>>,
             +PG: +List<U32>) -> Bool:
  match C:
    case Nil{}:
      True{}
    case Con{+h, +rest}:
      Bool.and(Check.member_fast(h, G, PG), all_in_f(rest, G, PG))

def has_dup_u(+ps: +List<U32>) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{+h, +t}:
      Bool.or(Check.member_u(h, t), has_dup_u(t))

def hd2(m: Bool, +C: +List<+List<Nat>>, +PC: +List<U32>) -> Bool:
  match m:
    case True{}:
      has_dup(C)
    case False{}:
      has_dup_u(PC)

def has_dup_f(+C: +List<+List<Nat>>, +PC: +List<U32>) -> Bool:
  hd2(Check.member_u(4294967295, PC), C, PC)

def guard_reason(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>) -> U32:
  guard_cards(Nat.is_le(len_words(C), 4096n),
              Nat.is_le(len_words(G), 65535n),
              has_dup_f(C, Check.pack_words(C)),
              all_in_f(C, G, Check.pack_words(G)))

# ----------------------------------------------------------------- options ---

type Opts is Type:
  Opts{mode: U32, tree: String}

# mode 0xFFFFFFFF means absent; tree "" means absent. At most a mode and a
# trailing "--tree FILE" are accepted, in either order.
def mode_of(a: String) -> U32:
  Maybe.default(&2, U32, U32.read(a), 4294967295)

def set_mode(a: String, opts: Opts) -> Opts:
  match opts:
    case Opts{mode, tree}:
      Opts{mode_of(a), tree}

def set_tree(f: String, opts: Opts) -> Opts:
  match opts:
    case Opts{mode, tree}:
      Opts{mode, f}

def parse_one(a: String, opts: Opts, is_tree: Bool) -> Opts:
  match is_tree:
    case True{}:
      opts
    case False{}:
      set_mode(a, opts)

def parse_two(a: String, b: String, opts: Opts, is_tree: Bool) -> Opts:
  match is_tree:
    case True{}:
      set_tree(b, opts)
    case False{}:
      set_mode(a, opts)

def parse_three(a: String, b: String, c: String, opts: Opts,
                is_tree: Bool) -> Opts:
  match is_tree:
    case True{}:
      set_tree(c, set_mode(a, opts))
    case False{}:
      opts

def parse_extra(rest: List<String>, opts: Opts) -> Opts:
  match rest:
    case Nil{}:
      opts
    case Con{+a, more}:
      match more:
        case Nil{}:
          parse_one(a, opts, String.eq(a, "--tree"))
        case Con{+b, more2}:
          match more2:
            case Nil{}:
              parse_two(a, b, opts, String.eq(a, "--tree"))
            case Con{c, Nil{}}:
              parse_three(a, b, c, opts, String.eq(b, "--tree"))
            case _:
              opts

# ------------------------------------------------------------------- tables ---

def depth_for(+size: U32) -> Nat:
  Nat.add(U32.log2(U32.sub(size, 1)), 1n)

def build_all(+c: U32, +gg: U32, +gtext: String, +ctext: String,
              a: Array<U32>) -> Array<U32>:
  a1 = T.fill_g(gtext, c, gg, a)
  a2 = T.fill_c(ctext, c, gg, a1)
  a3 = T.fill_zob(c, gg, a2)
  a4 = T.fill_hh_init(c, gg, a3)
  a5 = T.fill_hh(c, gg, a4)
  a6 = T.fill_c2g(c, gg, a5)
  a7 = T.fill_fb(c, gg, a6)
  T.pack_fb(c, gg, a7)

# ------------------------------------------------------------------ output ---

def close_write(p: File & Result<&1, &1, U32 & String, Unit>) -> IO(Unit):
  (file, r) = p
  do IO<Unit>:
    Unit <- File.close(file)
    IO.pure(Unit, Unit{})

def write_if(empty: Bool, +path: String, +t: Tree.Tree) -> IO(Unit):
  match empty:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      do IO<Unit>:
        opened : Result<&1, &1, U32 & String, File> <- File.open(path, "w")
        file : File <- open_result(path, opened)
        pair : File & Result<&1, &1, U32 & String, Unit> <-
          File.write(file, Json.print(t))
        close_write(pair)

def maybe_tree(+path: String, +t: Tree.Tree) -> IO(Unit):
  write_if(String.eq(path, ""), path, t)

def cost_line(+t: Tree.Tree, +C: +List<+List<Nat>>) -> IO(Unit):
  IO.print("cost " ++ U32.show(U32.from_nat(Tree.cost(t, C))))

def maybe_solved(m: Maybe<Tree.Tree>, +C: +List<+List<Nat>>,
                 +path: String) -> IO(Unit):
  match m:
    case None{}:
      IO.die(Unit, 1, "error: solve returned no tree")
    case Some{+t}:
      do IO<Unit>:
        Unit <- cost_line(t, C)
        maybe_tree(path, t)

def fallback(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +path: String,
             +reason: String) -> IO(Unit):
  do IO<Unit>:
    Unit <- IO.print("fast: fallback " ++ reason)
    maybe_solved(SolveK.solve_k(G, C, 1n), C, path)

def decline(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +path: String,
            +reason: String) -> IO(Unit):
  do IO<Unit>:
    Unit <- IO.print("fast: declined " ++ reason)
    maybe_solved(SolveK.solve_k(G, C, 1n), C, path)

# --------------------------------------------------------------- fast path ---

def after_check(a: Array<U32>, +t: Tree.Tree, +v: U32,
                +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +path: String,
                ok: Bool) -> IO(Unit):
  match ok:
    case True{}:
      do IO<Unit>:
        Unit <- maybe_tree(path, t)
        IO.print("rebuild ok")
    case False{}:
      fallback(G, C, path, "check failed")

def after_rebuild_m(m: Maybe<Tree.Tree>, +v: U32,
                    +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
                    +path: String) -> IO(Unit):
  match m:
    case None{}:
      fallback(G, C, path, "rebuild none")
    case Some{+t}:
      after_check(Array.new(U32, 0n, 0), t, v, G, C, path,
                  Check.ok(t, G, C, v))

def after_rebuild(p: Array<U32> & Maybe<Tree.Tree>, +v: U32, +c: U32,
                  +gg: U32, +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
                  +path: String) -> IO(Unit):
  (a, m) = p
  do IO<Unit>:
    Unit <- IO.print(R.count_line(a, c, gg))
    after_rebuild_m(m, v, G, C, path)

def after_mx(p: Array<U32> & U32, +v: U32, +c: U32, +gg: U32,
             +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +path: String) ->
             IO(Unit):
  (a, +pk) = p
  +mx = U32.and(pk, 255)
  +pmk = U32.max(mx, 2)
  after_rebuild(R.rebuild(a, c, gg, pmk, v, G, C), v, c, gg, G, C, path)

def after_hint(p: Array<U32> & U32, +v: U32, +c: U32, +gg: U32,
               +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +path: String) ->
               IO(Unit):
  (a, +h) = p
  after_mx(Array.get(U32, a, D.mxcell(c, gg)), v, c, gg, G, C, path)

def after_val(p: Array<U32> & U32, +c: U32, +gg: U32,
              +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +path: String) ->
              IO(Unit):
  (a, +v) = p
  after_hint(Array.get(U32, a, G.hintcell(0, c, gg)), v, c, gg, G, C, path)

def run_fast(+gtext: String, +ctext: String, +c: U32, +gg: U32, +par: U32,
             +G: +List<+List<Nat>>, +C: +List<+List<Nat>>, +path: String) ->
             IO(Unit):
  do IO<Unit>:
    +total : U32 = G.total_size(c, gg)
    a : Array<U32> = Array.new(U32, depth_for(total), 0)
    a1 : Array<U32> = build_all(c, gg, gtext, ctext, a)
    a2 : Array<U32> <- D.run(c, gg, U32.mul(c, U32.inc(c)), a1, par)
    after_val(Array.get(U32, a2, E.cell_val(c, gg)), c, gg, G, C, path)

# -------------------------------------------------------------------- main ---

def reason_text(r: U32) -> String:
  match r:
    case 1:
      "duplicate candidates"
    case 2:
      "too many candidates"
    case 3:
      "too many guesses"
    case 4:
      "candidate not in guess list"
    case _:
      "unknown"

def mode_to_par(mode: U32) -> U32:
  # The driver reads par - 1 as the witness prefix: 9 = parallel root with the
  # first eight tuples as the witness (the reference's default).
  match mode:
    case 70000:
      9
    case _:
      0

def dispatch_guard(r: U32, +G: +List<+List<Nat>>, +C: +List<+List<Nat>>,
                   gtext: String, ctext: String, c: U32, gg: U32, mode: U32,
                   tree: String) -> IO(Unit):
  match r:
    case 0:
      run_fast(gtext, ctext, c, gg, mode_to_par(mode), G, C, tree)
    case _:
      decline(G, C, tree, reason_text(r))

def dispatch(+G: +List<+List<Nat>>, +C: +List<+List<Nat>>, gtext: String,
             ctext: String, c: U32, gg: U32, opts: Opts) -> IO(Unit):
  match opts:
    case Opts{mode, tree}:
      dispatch_guard(guard_reason(G, C), G, C, gtext, ctext, c, gg, mode, tree)

def solve_files(+gtext: String, +ctext: String, opts: Opts) -> IO(Unit):
  do IO<Unit>:
    +gg : U32 = T.word_count(gtext)
    +c : U32 = T.word_count(ctext)
    G : +List<+List<Nat>> = words_of_text(gtext)
    C : +List<+List<Nat>> = words_of_text(ctext)
    dispatch(G, C, gtext, ctext, c, gg, opts)

def go3(rest: List<String>, +gtext: String) -> IO(Unit):
  match rest:
    case Nil{}:
      IO.print("usage: fast <guesses> <candidates> [mode] [--tree FILE]")
    case Con{cpath, more}:
      do IO<Unit>:
        +ctext : String <- read_file(cpath)
        solve_files(gtext, ctext, parse_extra(more, Opts{4294967295, ""}))

def go2(rest: List<String>) -> IO(Unit):
  match rest:
    case Nil{}:
      IO.print("usage: fast <guesses> <candidates> [mode] [--tree FILE]")
    case Con{gpath, more}:
      do IO<Unit>:
        +gtext : String <- read_file(gpath)
        go3(more, gtext)

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go2(List.tail(&1, String, args))
