# Architecture

## Shape of the problem

The solver takes two lists of words:

- the **guesses list**: the words that may be played as a guess;
- the **candidates list**: the words that may be the answer.

Words are arbitrary over some alphabet. A letter is a `Nat` (its code point), a word is a
`List<Nat>`, and all words in a run have the same length. Each guess against a candidate produces a
`Feedback`: one `Color` per guess letter, either Gray, Yellow or Green. A strategy is a decision
tree: each node is a guess, and each child edge carries a feedback pattern toward the next node.

The objective is to minimise the total number of guesses over all candidates. This is a sum over
candidates, not a worst case, so the optimal tree can favour a guess that resolves many likely
candidates quickly over one that shortens the worst branch.

## Components

### `words/`

The bundled candidates and guesses lists. Their provenance is recorded in
[licenses.md](licenses.md). The CLI reads paths given on the command line, so other lists can be
used without changing the code.

### `src/feedback.bend`

`Color` is `Gray`, `Yellow` or `Green`. `feedback(guess, answer)` is total on every pair of words.
It marks equal positions Green, then scans the remaining positions left to right. A non-green
position is Yellow when the guess letter still has an unconsumed occurrence among the answer's
non-green positions, and Gray otherwise. A position past the end of the answer is Gray. The result
always has one colour per guess letter.

The module also provides `word_eq`, `feedback_eq`, `non_green` and the `AllGreen` predicate used by
the laws.

### `src/tree.bend`

`Tree` is a node holding a guess and a list of `Child` values. A `Child` pairs a feedback with a
subtree. `lookup` finds the child for a feedback. `depth` follows the tree for a candidate and
returns `Maybe<Nat>`, or `None` when a feedback has no child. `cost` sums the depths over the
candidate list, counting duplicates. `Valid` is a type-level proposition: every guess in the tree is
in the guesses list, and every candidate has a `Some` depth.

The depth walk searches the child list directly, with the list as the recursion argument, so Bend's
structural termination check accepts it without `@unsafe`.

### `src/groups.bend`

`groups_build(guess, candidates)` partitions a candidate list into feedback classes, one per
distinct feedback pattern. A `Group` holds the pattern and its candidates in input order. The
candidate equal to the guess is not put in a class: it ends at the node that guessed it. The
first occurrence of a pattern fixes the child order.

`groups_smaller` checks that every class is strictly shorter than the candidate list. A guess that
fails the check does not make progress on some class, so the solver skips it. This is also the fact
that lets each child search use less fuel.

### `src/solve_ref.bend`

The exact reference solver. For a candidate list `S` and a guess `g`, the tree is
`Node(g, kids)`: candidates equal to `g` end at the node with depth one, and every other candidate
is partitioned by feedback into one child per class. A guess is used only when every class is
strictly smaller than `S`. Among the usable guesses the solver keeps the cheapest tree, and ties go
to the guess that appears first in the guesses list.

The empty candidate list produces `Node(g0, [])` for the first guess `g0`, at cost zero, or `None`
when the guess list is empty. A cost of infinity marks a class with no valid tree, and a guess whose
classes sum to infinity is unusable.

The implementation is deliberately simple rather than fast. The recursion is fused into one
definition, `step`, driven by a flat schedule of `Begin`, `ClassItem`, `Add` and `End` items. `step`
shrinks the schedule on every step and descends into a class's own search with one less fuel, which
is why the initial fuel, the candidate count, is enough. The result is exponential in the candidate
count and is intended as the correctness reference, not the final fast path. See
[performance.md](performance.md).

### `src/greedy.bend`

Root preparation for 5-letter duplicate-free runs (`root_prepare`). Given the root feedback-table
buffer (`Buf5`), it makes one Pass-1 histogram sweep over the root guesses, drops unusable guesses,
and bucket-sorts the usable root guesses in ascending order of their Pass-1 depth-two lower bound
(`n + 2*m - k`, offset from the root floor `2*n - 1`). It then runs up to five table-backed
`greedy(lb)` rollouts starting at the lowest-bound root guesses to seed a valid initial upper bound
`b0` before exact search begins. Non-5-letter or duplicate-candidate runs (`NoBuf`) fall back to
the unsorted guess list and neutral infinity bound.

### `src/solve_k.bend`

The solver with a pure chunk count. For candidate lists of at least three words, `solve_k(guesses,
candidates, k)` first runs `Greedy.root_prepare` on a single root buffer to obtain the sorted root
guess queue `rgs` and seeded valid upper bound `b0`. When `k <= 1` (`d = 0`), it evaluates `rgs`
directly on that root buffer from `b0`. When `k >= 2` (`d >= 1`), it first deals `rgs`
round-robin (`deal_even` / `deal_odd`) `d` times into a tree of `2^d <= k` balanced chunk lists, so
every chunk sees the same mix of low-bound and high-bound guesses, and only then forks the tree:
inner nodes just fork, leaves run one chunk each from the shared seeded bound `b0` with its own
scratch buffer while every child node still sees the whole guess list. The chunk results are folded
with `SolveRef.better`. Dealing before the first fork keeps the scheduler from running two chunks
back to back on one worker. The chunk count is the number of threads the runtime was started with
(`IO.thread_count`), so the split follows the machine; one thread keeps a single chunk. See
[cli.md](cli.md).

### `src/solve.bend`

The entry point the laws talk about. It is the `k = 1` instance of `src/solve_k.bend`, running
root preparation (`src/greedy.bend`) followed by the bound-pruned solver (`src/solve_fast.bend`)
on the root buffer; `src/solve_ref.bend` stays in the tree as the reference specification.

### `src/solve_fast.bend`

The bound-pruned solver, proved directly valid and optimal (`Laws.solve_valid` and `Laws.solve_optimal` in `PROOF.bend` via `proofs/fast_valid.bend` and `proofs/fast_opt.bend`). It uses a precomputed `|G| x |C|` `Array<U32>` feedback table (for 5-letter duplicate-free runs) with candidate-index/row wrappers (`CWord`), a single root-threaded `Buf5` buffer across recursive calls (avoiding per-node array allocation), depth-two lower bounds (`2 * |ws| - max_mult(ws)`), sibling-level depth-two lookahead tightening (`tighten_bigs_go` / `scan_lb2_step`, tightening large classes `|ws| >= 8` before searching any child and pruning the parent guess as soon as the combined lower bound reaches `best_cost`), tight recursive cutoff propagation, O(1) resolution of singleton (`OneItem`), duplicate-free two-word (`TwoItem`), and three-word (`DoneItem`, via `solve_three_tbl`) classes, largest-class-first child ordering, candidate-first staged search (`GList`: try `S` before `G`, raise the early-exit floor from `2 * |S| - 1` to `2 * |S|` after `S`, and skip guesses equal to a candidate during stage 2), and mid-histogram collision-budget early abort. Because correctness is proved directly via validity and optimality rather than tree-for-tree equality with `src/solve_ref.bend`, the solver is free to reorder guesses and classes and return any optimal tree. `src/solve_ref.bend` stays in the tree as the specification (`Ref.solve_valid` and `Ref.solve_optimal` in `PROOF.bend`).

### `src/solve_par.bend`

Parallel evaluation of the root guess list, proved equal to the reference solver. Each guess is
evaluated by the reference machine from the neutral accumulator, so a guess's result does not
depend on the other guesses. The root list is split in halves down to a small grain, the halves are
evaluated in parallel, and the per-guess results are folded with the reference `better`. That fold
keeps the first strictly cheapest result, which is the reference's tie-breaking, so the tree is
the same tree `src/solve_ref.bend` returns. `PROOF.bend` states and proves the equality as
`Par.solve_eq`.

### `src/json.bend`

Prints a tree as a JSON array. The encoding is:

```text
tree     = [ guess, kids ]
guess    = [ letter, ... ]
kids     = [ child, ... ]
child    = [ feedback, tree ]
feedback = [ colour, ... ]
```

A colour is `0` (Gray), `1` (Yellow) or `2` (Green). A letter is its decimal code point, printed
as an ordinary decimal numeral: `97` for `a`, `0` for code point zero, and no leading zeros.
`Json.parse` reads each run of digits back to its value and accepts exactly this grammar,
rejecting anything else, including trailing text.

### `src/spec_json.bend`

An independent specification of the same text: `render` is a direct translation of the documented
format, and `well_formed` is a recogniser for the JSON subset it uses. It shares no helper with the
printer, so laws 7 and 8 compare two implementations rather than one implementation with itself.

### `LAWS.bend`, `PROOF.bend` and `proofs/`

`LAWS.bend` states the eight claims. All eight are proved: `PROOF.bend` defines
`def Laws.<name>` for each law and imports the helper lemmas in `proofs/`. `PENDING_LAWS` is empty.
See [laws.md](laws.md) for each proof strategy and [proofs.md](proofs.md) for a map of the proof
modules.

### `src/main.bend`

The command-line entry point:

```sh
bend src/main.bend -o wordle-bend
./wordle-bend --guesses words/guesses.txt --candidates words/candidates.txt
```

It reads the two files named by `--guesses` and `--candidates`, maps letters to `Nat` by code
point, calls `solve`, and prints the JSON tree on stdout. The whole of each file is read, in
chunks, so a list is never truncated. Leading and trailing whitespace on a line is ignored, which
handles CRLF files and blank lines, and letters are left exactly as they are, so any alphabet
works. `--help` prints the usage. Every error, including a missing or unknown flag, an unreadable
file, an empty list and a `None` from `solve`, prints one line on stderr and exits non-zero. See
[cli.md](cli.md) for the full command-line contract.

### `bench/`

The benchmark harness. It builds the CLI once, samples fixed subsets of the bundled candidate list
with a deterministic PRNG, runs each input several times, and appends rows to
`bench/results.csv`. See [benchmarking.md](benchmarking.md) for the protocol and
[performance.md](performance.md) for the current baseline.

### `scripts/check-proofs.sh`

The proof gate. It checks that every law has a proof, except laws named in `PENDING_LAWS`, and then
runs Bend's checker and, when the pending list is empty, the Lean kernel recheck. CI runs the same
script. See [proofs.md](proofs.md) and [testing.md](testing.md).

## Data flow

```text
guesses file, candidates file
          │
          ▼
     src/main.bend  ──►  src/solve.bend  ──►  src/solve_fast.bend
          │                                       │  proved valid & optimal directly
          │                                       ▼  (src/solve_ref.bend stays as spec)
          │                                 Tree (Maybe)
          │                                       │
          ▼                                       ▼
   error on stderr                   src/json.bend ──► JSON on stdout

LAWS.bend ── checked by PROOF.bend and proofs/ ──► validity and optimality claims
```

## Current limits

- The exact solver handles hundreds of candidates in seconds, but the full bundled lists in `words/`
  still need tighter interior lower bounds and deeper move ordering. Planned work and the rule that
  every optimisation must keep the laws proved are in [performance.md](performance.md).
- All eight laws are proved, including validity and optimality for every input. There are no open
  laws in `PENDING_LAWS`.
