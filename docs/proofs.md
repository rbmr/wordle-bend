# Proofs

All eight laws in `LAWS.bend` are proved. `PROOF.bend` imports the solver modules and the helper
modules under `proofs/`, then defines one `def Laws.<name>` for each law. `PENDING_LAWS` is empty,
so no law is allowed to be open.

This document maps the proof modules, explains the gate, and records the local commands and the
Bend restrictions that shaped the proofs. The laws themselves, with their proof strategies, are in
[laws.md](laws.md).

## Map of `proofs/`

Each module has a header comment with the exact statement it proves. The groups below follow the
purpose of the proof work, not the import order.

### Feedback

| File | What it proves |
| --- | --- |
| `feedback.bend` | Feedback equality is symmetric, from the component-wise symmetry of colour equality. This aligns `lookup`, which tests the feedbacks in one order, with `depth`, which tests them in the other. |
| `depth.bend` | `lookup` and `depth.go` scan a child list in the same way, so the child found by one is the child found by the other. This bridges `Valid`, which is defined with `depth`, and trees selected with `lookup`. |

### JSON

| File | What it proves |
| --- | --- |
| `decimal.bend` | The arithmetic of decimal numerals: the printer's least-significant-first digit list, its value, and the canonical decimal form used by the independent renderer. |
| `json_spec.bend` | The digit bridge and the renderer induction behind `print_matches_render`, plus the recogniser lemmas for decimal letters, guess arrays, feedback arrays, kids arrays and whole trees behind `tree_json_wellformed`. |

### Grouping

| File | What it proves |
| --- | --- |
| `groups.bend` | The membership half of the feedback partition: every candidate other than the guess lies in some group built by `groups_build`. |
| `groupsdistinct.bend` | The groups built for one guess have pairwise different feedback patterns, so a child list has at most one child per feedback. |
| `groupsmeasure.bend` | Turns the `groups_smaller` boolean into a proof-carrying list with one size bound per group, so the validity induction can read the bound for the group it is looking at. |
| `depthgroups.bend` | A candidate in a group is found by the `depth` scan over the group children. The lemma threads the feedbacks still above the candidate in one traversal, so the membership fact is not needed twice. |
| `children.bend` | Names the children of a guess in group order, proves that the accumulator inside the evaluator is their reverse, and that reversing twice is the identity. |
| `kids.bend` | The child that `lookup` finds for a group's feedback is valid for that group, transported from facts about the `Maybe` result without using the lookup equation twice. |

### Cost arithmetic

| File | What it proves |
| --- | --- |
| `logic.bend` | Small logical helpers used across the proofs, including the type family that turns a boolean equality into `Empty` or `Unit`. |
| `nat.bend` | The `Nat` order and arithmetic lemmas the solver needs. Base provides `Nat.cmp` and the comparisons but proves very little about them. |
| `maybe.bend` | `Maybe Nat` costs with `None` as infinity: saturating addition, comparison, and minimum with `None` as the identity. |
| `min.bend` | The minimum of a list is below its accumulator, below every member, and is either the accumulator or a member. This is the guess-selection fold. |
| `sat.bend` | Saturating addition: a finite accumulated guess cost means every part is finite, which turns a finite guess cost into finite, valid child costs. |
| `nodecost.bend` | The cost of `Node(g, kids)` over a candidate list is the number of candidates plus the children's costs, one per non-guess candidate. |
| `groupcost.bend` | The total child cost over a group list, and how it grows when one word is added to a group. |
| `classbound_nat.bend` | The multiplication lemmas behind the class bound: distributivity, commutativity, monotonicity, and a fold over a multiplied list. |
| `classbound_sum.bend` | A saturating sum that stays below infinity is the plain sum of its parts, and the `Maybe` fold agrees with that sum. It returns both facts from one traversal. |
| `classbound.bend` | The partition arithmetic: class sizes sum to at most `|S|`, so with a cost bound of `m*m` per class the node cost fits `|S|*|S|`, which is below the solver's infinity. |
| `classbound_kids.bend` | The finished guess's node cost splits into the candidate count plus the class costs, and the stored cost agrees with the cost of the tree it carries. |
| `optimalvalue.bend` | The value of a search result as a `Maybe` cost, its correspondence with the saturating sum, associativity of `MAdd`, and monotonicity of `MMin`. |
| `optsum.bend` | The class sums of one guess in plain `Nat` order: the folded sum is below the children's total when every class result is below its child's cost. |

### Cover lemma

| File | What it proves |
| --- | --- |
| `cover.bend` | The cover lemma: a valid tree costs at least the per-class oracle's minimum for its root. A usable root splits into feedback classes; an unusable root has one class holding all candidates and descends on the same list. |
| `cover_groups.bend` | A class is a subsequence of the candidate list, a class at least as long as the list is the list itself, and a full class exists when `groups_smaller` is false. |
| `cover_kids.bend` | Turns a valid node's depth evidence into `GroupKids`: for every class, the child found by `lookup` is a valid tree for that class. |
| `cover_list.bend` | List and equality helpers for the cover argument: syntactic word equality reflects to propositional equality, a subsequence is no longer than its supersequence, and a same-length subsequence is the list itself. |
| `cover_maybe.bend` | The copyable `Maybe<&2, Nat>` used for oracle costs, with its own arithmetic and order lemmas so the oracle can copy entries freely. |
| `cover_oracle.bend` | The per-class optimality oracle, the value it gives a guess, the minimum over guesses, and the order lemmas the cover induction uses. |

### Validity

| File | What it proves |
| --- | --- |
| `spec.bend` | The proof-carrying outcome of the solver: a tree with validity and optimality proofs, or a proof that no valid tree exists. |
| `eval.bend` | A recursive specification evaluator for the flat schedule: the class fold, the guess fold and the guess-list fold, with equations showing that `step` is exactly that computation. |
| `stepsched.bend` | A datatype mirror of the flat schedule. Inducting on it is inducting on the schedule the solver actually runs, while `items` erases the proof-only context back to the list `step` consumes. |
| `best_nil.bend` | The zero-fuel base case: an empty candidate list has a valid tree of cost zero, or no valid tree when the guess list is empty. |
| `bestok.bend` | The invariant that the stored result is either absent or a valid tree, and that `better` and the zero-fuel fold preserve it. |
| `nodevalid.bend` | A node built from a guess and its group children is valid: the guess is in the input list, every non-guess candidate is in a class, and each class child gives its candidates a depth. |
| `validbag.bend` | Flattens the per-word depth facts of the classes into one linear bag, then strings them back together in candidate order for the node. |
| `solvevalid.bend` | The arithmetic and fold plumbing for validity, and the node step that recovers each candidate's depth from its feedback class. |
| `stepvalid.bend` | Every finite result of `step` is a valid tree, by induction on fuel together with a loop invariant over the schedule and the accumulated children. |
| `mainvalid.bend` | The validity invariant at every fuel for the whole fused search, ending in `Laws.solve_valid`. |

### Optimality
| File | What it proves |
| --- | --- |
| `optnode.bend` | The node step of the optimality induction: for a usable root, the node cost splits into one guess per candidate plus the class costs, and the class results are below the children's costs. |
| `optfold.bend` | `better` keeps the cheaper result, so the folded guess cost is below every candidate cost the fold produced. The facts are `Bool` equalities so they can be reused. |
| `optguess.bend` | The guess fold reaches the cost of the guess a valid tree uses: that guess is in the list, and the fold only lowers the cost from there. |
| `optind.bend` | The fuel induction of the lower bound: the stored cost is at most the cost of any valid tree, with every class of every guess handed its own obligation at the smaller fuel. |
| `optcost.bend` | When the stored cost is finite it is the cost of the tree the search returns, because the saturating sum is then a plain sum and the returned tree is the node of class results. |
| `optcomplete.bend` | Completeness: if a valid tree exists, the stored cost is below infinity and fits the square of the candidate count, by the same fuel induction over the classes of the given tree. |
| `optstrong.bend` | Merges the optimality and completeness walks: one traversal of the given tree produces both the cost comparison and the class size and cost bounds, ending in `Laws.solve_optimal`. |


### Lower bounds

Standalone facts about the cost of an arbitrary valid tree, stated about `Tree.cost` only.
They are what a pruning rule needs to discard a guess or a class before searching it.

| File | What it proves |
| --- | --- |
| `lb_size.bend` | Every depth the tree produces is absent or at least one, so a valid tree costs at least the number of candidates: `cost(T, S) >= |S|`. |
| `lb_twice.bend` | Only the root guess can end a candidate at depth one, so `2|S| <= cost(T, S) + mult(root, S)`, with `mult` the number of candidates equal to the root guess. This is exact with duplicates; `mult <= maxMult(S)` and the duplicate-free `2|S| - 1` bound follow. |
| `lb_nodup.bend` | Duplicate-freeness of a candidate list, stated as `maxMult(S) <= 1`, and the fact it gives the capacity argument: every word occurs at most once, so the root guess's multiplicity is at most one. The predicate is a boolean equality, so a proof of it can be reused across the per-class recursion. |
| `lb_classes.bend` | The first-match partition of a candidate list over a node's children: each child takes the words not yet taken whose feedback is the child's feedback, so a repeated feedback gets an empty class. The class sizes plus the leftover length are the candidate count, and neither filter raises a word's multiplicity or the largest multiplicity of the list, which is how duplicate-freeness reaches every class. |
| `lb_decomp.bend` | The node cost splits over the first-match classes: `cost(Node(g, kids), S) >= |S| + sum over the classes of cost(child, words)`, given that each class's words are non-guess words with the child's feedback and the child list looks up the class's own child. Each class cost can then be bounded on its own; the words no child takes only make the inequality weaker. |
| `lb_adsplit.bend` | The depth facts of a candidate list split over a child's two filters: `AllHaveDepth(t, S)` gives `AllHaveDepth(t, kept)` and `AllHaveDepth(t, dropped)`. This is how a node's validity reaches the classes in the capacity induction, one traversal per node. |
| `lb_capacity.bend` | The capacity bound function `capbound(n, k) = n + sum over j of (n - (1 + k + ... + k^(j-1)))+`, with the facts a pruning rule needs about the bound itself: it is monotone in `n`, its capacity sequence grows by at least one per level, and it is at least the depth bound `2n - 1`. |
| `lb_capacity_sound.bend` | The capacity bound is a lower bound: a valid tree whose nodes have at most `k` children costs at least `capbound(|S|, k)` on a candidate list without duplicates. `LB.capbound_sound(t, G, S, k, w, v, nd)` takes the width proof `w: LBS.Wid(t, k)` ("every node of `t` has at most `k` children"), the validity proof `v: Tree.Valid(t, G, S)` and the duplicate-freeness proof `nd: maxMult(S) <= 1`. |

`lb_capacity_sound.bend` proves the soundness statement for the capacity bound, that a valid tree with no duplicate candidates whose nodes have at most `k` children costs at least `capbound(|S|, k)`. The induction runs over the tree with a capacity sequence of its own: a node can hold at most its own guess's candidates below depth one plus the candidates its classes hold one level further down, which is why the bound is stated with the per-node class sizes rather than with `k` alone. The proof splits the node cost into one guess per candidate plus the class costs, bounds each class by the induction hypothesis on that class's own words, and closes with the level shift `capSum(n, k, n, 1) <= sum over the class sizes of capbound(size, k)`. The partition in `lb_classes.bend`, the depth split in `lb_adsplit.bend` and the duplicate-freeness of the classes in `lb_nodup.bend` supply the class facts.

### Bound-pruned search

| File | What it proves |
| --- | --- |
| `fast_step.bend` | Computation lemmas for the pruned state machine in `src/solve_fast.bend`: early exit on `done`, popping the next guess from `GList` (`GTry` / `GThen` / `GEnd`), unpacking a `GuessRes` on `phase = 1n`, one step per item kind (`Begin`, `ClassItem`, `OneItem`, `TwoItem`, `DoneItem`, `Add`, `End`), recursive child search from an arbitrary cutoff accumulator, and the dead-block lemma when a guess is pruned mid-block. |
| `fast_better.bend` | The skip lemma: `better` replaces only on a strictly lower cost, so a guess whose candidate cost is at least a bound `lb` leaves any accumulator with cost at most `lb` unchanged. |
| `fast_groups.bend` | The single-pass `word_eq_fast` and `feedback_eq_fast` and the non-duplicating `non_green_fast`, `consume_color_fast`, `consume_pool_fast`, `feedback_go_fast`, and `feedback_fast` in `src/solve_fast.bend` return the exact same booleans and feedback lists as the reference definitions in `src/feedback.bend`. |
| `fast_lb.bend` | Soundness of the pre-grouping lower bound `pre_lb(|S|, g, S) = |S| + keep_fast(g, S)` (`lb_size.bend`, `classbound.bend`) and of `sum + lower_bound(|S|, groups)` for any suffix `groups` of the reference class fold starting from `(kids, sum)`: when the candidate cost is finite, every remaining class cost is finite, valid (`mainvalid.bend`), equals its tree's cost (`optcost.bend`), and is at least both `|ws|` and `2 * |ws| - max_mult(ws)` (`lb_twice.bend`, `lb_capacity.bend`); when the candidate cost is at least infinity, `better` also keeps any accumulator below or at infinity. |
| `fast_cutoff.bend` | Soundness of recursive child cutoff propagation: `SolveRef.better` is associative with exact tie-breaking, so starting `Eval.guesses` from `dummy_inf(cutoff)` (where `cutoff = best_cost(best) - (sum + tail_lb)`) returns the exact reference child whenever its cost is strictly below `cutoff`, and otherwise returns `dummy_inf(cutoff)` so `Add` prunes the remaining classes of the guess while the reference accumulator is also unchanged. |
| `fast_one.bend` | Soundness of the root candidate-membership check `all_in_fast(C, G)` and O(1) singleton leaf resolution (`OneItem{fb, w}`): if any candidate is absent from `G`, no valid tree exists (`mainvalid.bend`) and `SolveRef.solve` returns `None{}`; if every candidate is in `G`, every feedback class preserves membership (`cover_groups.bend`) and every singleton class `[w]` at positive fuel with `1 < inf` equals `SolveRef.Best{Tree.Node{w, Nil{}}, 1n}` in the reference search. |
| `fast_nodup.bend` | Soundness of the root duplicate-free check `no_dup_fast(C)`, subsequence preservation of duplicate-freedom (`cover_groups.bend`), O(1) `class_lb_fast` (`2*|ws| - 1`), `2*|S| - 1` node-level early exit, fast duplicate-free pre-bound filtering, and O(1)-prepend `FGroup` grouping (`fgroups_build_fast`, `fgroups_smaller`, `fgroups_lb`, `fgroup_items_build`). |
| `array.bend` | General-purpose reasoning library for `Base.Array`: depth invariant `Arr.Depth`, affine duplication `Arr.dup`, 32-bit power-of-two and bit-masking helpers, and read/write specifications (`Arr.get_depth`, `Arr.swap_depth`, `Arr.swap_old`, `Arr.set_eq`, `Arr.get_fst`, `Arr.get_new`, `Arr.get_swap_same`, `Arr.get_swap_diff`). |
| `fast_fb5.bend` | Exact equivalence of the zero-allocation 10-bit 5-letter feedback encoder (`feedback_code5`) and decoder (`decode_fb5`) with `Feedback.feedback` and `Feedback.word_eq`, including 10-bit range bounds and all-green code `682` reflection. |
| `fast_perm.bend` | Explicit permutation witnesses (`FP.Perm`, `FP.PermOk`) over `List<Groups.Group>` preserving `allNe`, `distinctB`, feedback-group membership, `total`, `lower_bound`, `groups_smaller`, `all_in_jobs_b`, `nodup_ok_jobs`, `MV.Bounds`, and `ks_cost` — used to justify largest-class-first child ordering. |
| `fast_tbl.bend` | Exact specification of the precomputed `|G| x |C|` `Array<U32>` feedback table (`FT.TblOk`, `FT.mk_tbl_ok_go`, `FT.tbl_get_use`), candidate index/row wrappers (`CWord`, `FT.build_cwords_ok`), and row-annotated guess lists (`FT.RowWord`, `FT.guesses_to_rws_ok`, `FT.cwords_to_rws_ok`), proving every table lookup equals `feedback_code5`. |
| `fast_three.bend` | O(1) resolution of 3-candidate classes (`solve_three_tbl`, emitted as `DoneItem{fb, tree, cost}` with cost 5 or 6): proves `tree` is valid for `(G, ws)`, `Tree.cost(tree, ws) <= cost`, and `cost <= cost(SolveRef)` by checking via the feedback table whether one of the three candidates splits the other two (cost 5) or else falls back to a 2-step split (cost 6). |
| `fast_lb2.bend` | Soundness of sibling-level depth-two lookahead bounds: defines `LB2.all_usable_ge(G, ws, lb)` and `LB2.clb_ok_b(G, nodup, ws, clb)`, proves by structural induction over valid trees that `LB2.valid_tree_cost_ge` forces `lb <= Tree.cost(T, ws)` (and hence `clb <= child_cost` in `LB2.child_lb_le_ref`), and proves floor early-exit soundness (`LB2.all_usable_ge_of_le_floor`, `LB2.all_usable_ge_of_le_2n`) for the staged lookahead scan. |
| `fast_hist5.bend` | Exact correctness of the root-threaded `Buf5` buffer (reusable 1024-entry `seen`/`bkts` arrays, the precomputed `tbl`, and the 1024-bucket sibling-class cache `lbc` with its `FH.LbcTree`/`FH.LbcOk` invariant), table-backed histogramming (`hist5_tbl_go`, including mid-pass collision-budget early abort and stage-2 `skip_self` detection), two-pass bucketing (`fill5_tbl_go`, `drain5_go`) with largest-class-first ordering and O(1) 3-word `DoneItem` resolution, the certified body lower-bound predicate `FH.tail_lb_ok_b`, and the 6-case semantic specification `FH.GuessSpec` (`GCSkipSelf`, `GCSkipUnusable`, `GCSkipPre`, `GCSkipLb`, `GCSkipBody`, `GCLive`) while preserving `FH.BufOk`. |
| `fast_lbc.bend` | Soundness of the sibling-class lower-bound cache: proves that reading one bucket of the 1024-leaf bucket `Array` (`Array.get`) gives a bucket whose entries are all sound and leaves the array well formed (`FH.LbcTree` at depth 10), that writing one bucket (`lb_write`, the array after the swap traversal) preserves `FH.LbcTree` and the array's depth, that `cwords_eq` implies equal candidate lists, and that a cached hit yields `LB2.clb_ok_b` for the class that was looked up. |
| `fast_tight.bend` | Soundness of sibling-level depth-two lookahead tightening (`scan_lb2_step`, `tighten_bigs_go`, `finish_drain5_tight`, `run_drain5_tight`, and `guess_items_buf`): proves `FTight.scan_lb2_full` establishes `LB2.all_usable_ge(G, ws, new_clb)` unconditionally for any cap, `FTight.tighten_bigs_go_spec` preserves `FH.bigs_ok_b`, `FH.bigs_groups`, and the running lower-bound sum (producing a valid witness list on prune), and `FTight.guess_items_buf_spec` satisfies the 6-case `FH.GuessSpec` and preserves `FH.BufOk`. |
| `fast_valid.bend` | Direct validity and cost-accounting primitives for `SolveFast`: boolean validity `FV.valid_b` with reflection to `Tree.Valid`, accumulator invariant `FV.best_ok_b`, O(1) validity/cost/lower-bound proofs for `OneItem` and `TwoItem` (`two_tree`), `Eval.guesses` monotonicity, permutation-aware finished-node validity and cost reconstruction (`FV.end_node_ok_perm`), and soundness of the `2*|S| - 1` initial floor and `2*|S|` post-candidate floor (`FV.after_s_floor_le`). |
| `fast_opt.bend` | Fuel induction over the staged `GList` search proving directly that for every candidate subset `S`, cutoff `best0`, and valid root-threaded buffer `buf0`, `SolveFast` satisfies `FV.best_ok_b`, never worsens `best0`, achieves cost at most `SolveRef` (including tightened `ClassItem` bounds and `GCSkipBody` sibling-tightening prunes via `FOpt.body_lb_le_ks_cost`), and returns a valid `FH.BufOk` buffer. Chained with `optstrong.bend` and `lb_size.bend`, this proves validity and optimality for the sequential search, which is `Solve.solve` at one chunk. |

### Root preparation and parallel root

| File | What it proves |
| --- | --- |
| `greedy.bend` | Soundness of `src/greedy.bend`: every `GreedyOk` returned by table-backed `greedy(lb)` rollouts (`GR.greedy_phase1_ok`, `GR.gjobs_ok`) is a valid decision tree whose true cost is at most its reported cost while preserving `FH.BufOk`; Pass-1 root bucket sorting (`GR.rsort_fill_ok`, `GR.bkt_ok_push`, `GR.drain_tree_ok`, `GR.drain_tree_push_sub`) produces valid, usable `RootGuess` entries containing every usable guess from `G`; and `GR.root_prepare_spec` combines both phases (plus the `NoBuf{}` fallback) into an acceptable initial bound `b0`, a covering root queue `rgs`, and a valid `Buf5`. |
| `par_list.bend` | `take` and `drop` put a guess list back together, so the two parallel halves cover every guess exactly once, and appending two chunks' result lists is the result list of the appended chunks. |
| `par_elt.bend` | Replaying one guess's independently computed result on a running accumulator is the guess's own step. The result carries the candidate and the comparison with the accumulator is exactly `better`'s, including the neutral result at infinity. |
| `par_fold.bend` | Folding the per-guess results is the reference guess fold, the parallel split produces the same result list as the sequential one, and `SolvePar.solve` returns exactly `SolveRef.solve`'s tree. `PROOF.bend` states the last step as `Par.solve_eq`. |
| `par_chunk.bend` | The seeded, presorted, chunked root of `src/solve_k.bend`. A chunk job specification whose third conjunct bounds a result by the reference fold over the chunk's own guesses; `P.chunk_best_rgs` lifting `P.chunk_direct` to any valid `RootGuess` list and valid initial bound `b0`; round-robin splitting (`P.deal_even_ok`, `P.deal_odd_ok`, `P.deal_mem`); `P.par_chunks_ok` and `P.par_chunks_cand_le` proving every chunk result is valid and that folding the chunks beats every usable guess in `rgs`; pointwise optimality (`P.guesses_fixed_of_rgs_bound`, `P.guesses_fixed_of_par_chunks`, `P.fixed_le_evals`) proving that both the direct `d = 0` root path and the chunked `d >= 1` path cost at most the reference solver over `G`; and `P.solve_k_valid` / `P.solve_k_optimal` chaining `GR.root_prepare_spec` into `OQStrong.F2.optimal_and_finite` for every chunk count `k`, used by the laws at `k = 1`. |

### Fast path

| File | What it proves |
| --- | --- |
| `fast_check.bend` | Soundness of `src/fast/check.bend`, the test the fast path applies to its assembled tree before returning it. The element-wise `nat_eq` and `col_eq` equal `Feedback.word_eq` and `Feedback.feedback_eq`; the stopping scan `member_fast` equals `Tree.member_word`; the input guards `all_in_f` and `has_dup_f` equal `FO.all_in_ref` and `Bool.not(FN.no_dup_ref)`; the lazy depth walk `depth_f` equals `Tree.depth` whenever it returns a depth (its fuel only turns a depth into `None`); and `FC.ok_sound`: `Check.ok(t, G, S, v) == True` gives `Tree.Valid(t, G, S)` and `Tree.cost(t, S) <= v`. A tree that fails the check is replaced by the proven solver's answer. |
| `fast_glue.bend` | The one obligation left for the fast path. `FG.LB(G, S, v)` says no valid tree costs less than `v`; `FG.optimal_of_check` turns a passed check plus `FG.LB(G, C, V)` into `Tree.Valid` and `Spec.Optimal` for the returned tree. Everything else in the fast path only affects whether the check passes, never the answer. |
| `fast_u32.bend` | `U32.cmp(a, b)` is `Nat.cmp` of `U32.to_nat a` and `U32.to_nat b` (`FU.u32_cmp_nat`), with the `is_lt`, `is_le`, `is_gt`, `is_ge` and `is_eq` corollaries, so U32 comparisons in the search can be argued with Nat lemmas; and `FU.u32_add_nat`: adding two values below 2^31 is Nat addition (no wrap). |
| `fast_mul.bend` | `U32.mul(a, b)` of two values whose bit bounds add up to at most 31 is `Nat.mul` of `U32.to_nat` (`FM.u32_mul_nat`): the bit-walking `Word.mul.go` loop's invariant (`FM.go_inv`) says the accumulator plus the remaining first operand times the current second operand is the whole product, and the operands and the accumulator stay below 2^31, so 32-bit addition and left shifts are exact (`FM.word_add_nat`, `FM.shl_val`) and nothing wraps. |
| `fast_geo.bend` | The flat array layout of `src/fast/geo.bend`. `GL.skip_k`/`GL.small_k` read the `layout_ok` conjunction, and one bound lemma per distinct offset and size expression says it is below 2^30. `GL.off_<region>_nat`: under `layout_ok`, every region's next offset is the Nat sum of its offset and its size (`GL.add_nat`, via `FU.u32_add_nat`), so offsets are running sums. `GL.Links`/`GL.links_last` are the monotone-chain lemma, with corollaries `GL.order_tt_wit`, `GL.order_sets_ent`, `GL.order_ent_flg`, `GL.order_qgen_prof`: a region's offset plus its size is at most a later region's offset. `GL.ne_idx` and `GL.ne_idx_sym` turn a strict Nat order of indexes into `U32.is_eq i j == False`, the side condition of `EV.vget_vset_diff`; `GL.in_region` shows a cell inside a region is `offset + index` without wrap and below `offset + size`. |
| `fast_arith.bend` | The branchless 0/1 predicates of `src/fast/arith.bend` equal their Bool references: `eq01`, `ne01` and `nz` for all inputs, `lt01`, `ge01` and `gt01b` for operands below 2^31, and `sel(b01(c), x, y)` picks `x` or `y`. |
| `fast_ep.bend` | What the search array means, for the lower-bound proof of the search. `EP.CellsFrom` (cells hold an id list), `EP.decode` (ids to candidate words), `EP.SlotOk` / `EP.TTOk` (every transposition-table slot with a nonzero witness names a run of ids whose words have the slot's value as a lower bound). `EP.slot_hit`: a slot whose run equals the current set cell by cell gives its value as a lower bound for the current set. |
| `fast_ttw.bend` | Soundness of the cell comparison `W.wcmp` of `src/fast/ttw.bend`: `TW.wcmp_sound` proves that a flag of 1 after `wcmp` means the compared cells agree, and `TW.pe_true` is the cell corollary of that specification. `TW.pe` states the agreement on the array view and is monotone in the compared length; `TW.loop` mirrors `W.wcm_go` by induction on its fuel, one code path per phase, with the phase threaded as the four-constructor enumeration `TW.Ph` so the recursive call reduces and the arithmetic phase of the code recovered by the `{==}` step lemmas. The loop invariant carries the running `ok` as `TW.OkSp`, the counter `U32.to_nat(i) == k` and the still-zero flag, so a run cut short by fuel is sound too. Every read and the flag write go through `EV.get_ok` / `EV.set_ok` in continuation form (`TW.read_use`, `TW.set_use`), because a linear array, and any pair holding one, can only be opened when it is a parameter. |
| `fast_wcopy.bend` | Infrastructure for the witness copy `W.wcopy` of `src/fast/ttw.bend`. Proved here: the U32 identities the copy uses (`WC.add_one` for `a + 1 == inc a`, `WC.add_sub_cancel`/`WC.add_sub_cancel_r` for `(a + b) - a` and `(a + b) - b`, which turn the stored `dst - off_wit + 1` back into the cursor, and `WC.inc_sub_one`); the layout order facts that put the three qgen cursor cells below `off_wit` and the whole layout below 2^30 (`WC.qgen_cell_lt_wit`, `WC.qgen_cell_lt`, `WC.off_wit_lt_total`, `WC.zf_of_total`), the distinctness and range of the three cursor cells (`WC.wc_ne_wr`, `WC.wc_ne_ww`, `WC.wr_ne_ww`, `WC.wc_lt_wit`, `WC.wr_lt_wit`, `WC.ww_lt_wit`); the U32/Nat bridges; the copy statement on the array view (`WC.pe`, `WC.cpyv`, `WC.cpyv_cell`, `WC.cpyv_depth`); the copy destination arithmetic for the `j`-th copied cell (`WC.dcell`, `WC.add_from_nat`, `WC.zf_cell`); the frame of the copy range (`WC.cpyv_frame`, `WC.cpyv_wit`: a cell below `dst` or at or above `dst + k`, in particular every cell below the arena, keeps its value) and its restriction to every prefix length (`WC.pd_le`, `WC.ps_le`, `WC.src_lt_wit`); the destination and finished view (`WC.dst`, `WC.nwv`), the result cell of the finished view (`WC.nwv_wr`) and the positivity of an incremented cursor (`WC.inc_ne_zero`); the table clear on the view (`WC.tclrv`, `WC.tclr_view`, `WC.tclrv_depth`); the shape of the finished-copy statement (`WC.CopySpec`, `WC.final`, and `WC.Sound`, which guards it with the nonzero result cell); and the no-wrap loop specification (`WC.Ph`, `WC.NInv`, `WC.NRes`, which states that a run either finishes with view `WC.nwv` and a nonzero result or stops with result 0, so no fuel bound is needed). The run itself is proved: `WC.nw_halt` is the empty-fuel case (the result cell is still 0, so nothing is claimed), `WC.nw_p1`-style steps are inlined in `WC.nw_go`, which mirrors `W.wcp_go` from phase 1 by induction on its fuel -- one branch per phase, phase 1 copying one cell and reading the next source cell or the cursor, phase 3 making the three cursor writes (with `WC.add_sub_cancel` for the stored offset) and phases 4 and 5 handing the array back -- and `WC.nw_p0` performs the two reads of phase 0 and reduces the code's selected phase, destination and cursor to those of the loop, so a run whose cursor leaves room for `n + 1` cells ends with view `WC.nwv` and a nonzero result. The finished view is then read back cell by cell (`WC.nwv_depth`, `WC.nwv_cell`, `WC.nwv_hint`, `WC.nwv_cur`, `WC.nwv_fit`) and framed below and above the arena (`WC.nwv_below_wit`, `WC.nwv_above_total`, `WC.nwv_frame`); `WC.nw_hint`, `WC.nw_cur`, `WC.nw_cell` and `WC.nw_frame_res` lift those reads to any result array whose view is `WC.nwv`. `WC.wcopy_sound` assembles the no-wrap run of `W.wcopy`: it takes the state after the initial result-cell write (`a0`, `m0`, their depth and the two cursor reads), the phase-0 no-wrap equation `A.ge01(cur + n + 1, inc(wit_size)) == 0`, and the arena-fit tuple, and returns `WC.Run`, a Sigma holding the result array, the equation to `W.wcopy` and the guarded view equation. `WC.wcopy_cell` and `WC.wcopy_rest` are the resulting posts 1 and 2 on `EV.view(W.wcopy(...))`: every copied cell, the hint cell, the arena fit and the new cursor. The phase-0 equation is passed through unchanged by `WC.wcp0_ignore`, and the fuel arithmetic is `WC.fuel_succ`. The table clear is proved on the view: `WC.tclrv_frame` (a cell outside the walked run keeps its value) and `WC.tclrv_zero` (a cell inside it is zero), both by induction on its fuel with the run measured in Nats, and `WC.tt_end_le_qgen` puts the table before the qgen block. `WC.cwv` is the view after the wrap's clear and its two cursor writes, and its laws are `WC.cwv_zero` (table cells are zero), `WC.cwv_above` (every other cell above the table keeps its value), `WC.cwv_cur`, `WC.cwv_wrap` and `WC.cwv_res`. The wrap branch is proved: with `cur + n + 1 >= inc(wit_size)` the run reads the wrap counter and the cursor (`WC.wrap_p0`), opens phase 2 (`WC.wrap_p2`), clears the table and resets the cursor and the counter (`WC.wrap_p8`) and retries at cursor 0 (`WC.wrap_retry` over `WC.p0_pair`), so a Sigma over `WC.WG2` gives the result array, the equation to the code's run and the guarded finished view `WC.nwv(cwv(m0, ...), ..., 0)`; the array is threaded through the clear by `WC.tclr_use`/`WC.tclear_use`. `WC.wcopy_full` case-splits the code's `U32.is_ge(cur + n + 1, inc(wit_size))` (`WC.room_of_ge`, `WC.room_of_notge` from `FA.ge01_eq`), takes the no-wrap path through `WC.wcopy_sound` and the wrap path through `WC.wrap_p0`, and returns the result array, its equation to `W.wcopy` and the guarded finished view `WC.fv(m0, ..., b)`: `WC.nwv` at the cursor on one side and `WC.nwv(cwv(...))` at the first arena cell on the other; `WC.post_view` moves that to `EV.view(W.wcopy(...))`. `WC.wcopy_post` states the three posts on `EV.view(W.wcopy(...))`, under the run's set-up facts and the hypothesis `0 < N` (the arena's `N + 1 <= to_nat(wit_size)` is only an input of the wrap branch): the copied cells, the hint, the arena fit and the new cursor, all named by the stored offset `off_wit + (result - 1)`; the frame of every cell outside the table, outside the arena and different from the three cursor cells; and the wrap disjunction, no wrap keeping the table and the arena below the destination while a wrap leaves every table cell zero. The two `2^31` bounds the fit test needs are derived at the U32 level: `WC.add_add_succ_lt` puts `(x + y) + 1` below `k + k` for `x, y < k`, `WC.two31_nat` reads `to_nat(2147483648)` as `2^30 + 2^30` through `FU.u32_add_nat` without ever forming a power of two as a Nat, and `WC.sum_inc_lt31`/`WC.inc_lt31` turn the `2^30` range of the cursor, the copy length and the arena size into the `2^31` bounds `FA.ge01_eq` wants. The retry's room equation is derived from `N + 1 <= to_nat(wit_size)` by `WC.room0`, and the source run starts below the arena by `WC.src_lt_offwit`. The two branches of the wrap test are unified by the branch cursor `WC.bcur` and array `WC.fbm`: `WC.fv_eq` reads the finished view `WC.fv` as `WC.nwv` at that cursor and array, and the branch's depth, cursor and destination bounds and arena-fit tuple follow by matching the test (`WC.bdepth`, `WC.bcur30`, `WC.bdst30`, `WC.bpd`, `WC.bsd`). The posts are proved once per branch on that view: `WC.pcell`, `WC.phint`, `WC.pfit` and `WC.pcur` read the copied cells, the hint, the fit and the cursor through the stored offset (`WC.pR` and `WC.dstR`), `WC.pframe` composes the finished-copy frame with the clear's frame outside the table (`WC.cwv_out`), and `WC.pwrap` gives post 3, using `WC.nwv_below_dst` for the arena below the destination and `WC.cwv_zero` for the cleared table; the wrap branch also transports the source cells through the clear (`WC.cwv_src`, `WC.bsd`). The posts are collected by `WC.post_sound`, which turns the guarded view equation into the guarded posts, and exposed as `WC.P1`, `WC.P2` and `WC.P3` by `WC.wcopy_post`. The packaged statement takes neither the destination's fit tuple nor its range: each branch derives them, the no-wrap branch from the code's own fit test (`WC.ge_false_of_room`, `WC.room_nat`, `WC.pd_nowrap`, `WC.dst_fit_lt30`) and the wrap branch from the retry's room (`WC.pd_wrap`, `WC.dst0_lt30`, `WC.room0`). The fuel count is analysed separately: `WC.nw_fin` mirrors the loop with an explicit lower bound `N + 3 <= k + fuel` in the invariant and finishes every phase in the nonzero result cell, `WC.nw_fin_p0` adds phase 0, and `WC.fuel_base`, `WC.fuel_wrap`, `WC.fuel_nw` and `WC.fuel_eq` bound `16 * n + 64` and write it as four successors over `16 * n + 60`. The unguarded packaging that consumes those bounds is complete: `WC.wrap_fin_p8` carries the result cell through the clear and the two cursor writes (`WC.tclear_use` and `WC.cwv_res`, which keeps the zero because the result cell is outside the table) and applies `WC.nw_fin_p0` at cursor 0, `WC.wrap_fin_p2` reads the wrap counter first and `WC.wrap_fin_p0` is phase 0 with the pair in hand, so the wrap prefix reaches the retry with `16 * n + 60` steps; `WC.nw_fin_p0_pair` is the no-wrap phase 0 from the pair in hand, and `WC.wrap_fin_p0_a0` starts the wrap prefix from the array the copy is handed (the cursor read). `WC.wcopy_nonzero` (over `WC.wcopy_fin_b`) then proves the result cell is never zero on either branch, `WC.le_deep` and `WC.fz_fuel` move the four-successor fuel bound to `16 * n + 64`, and `WC.fz_pair`/`WC.fz_wcopy` move the fact from the pair the run starts with to `W.wcopy`. `WC.wcopy_nonzero` discharges the guard of the posts, so `WC.P1u`, `WC.P2u` and `WC.P3u` state them without it and `WC.posts2_apply` applies it; `WC.wcopy_post2` states the copy, hint, fit and cursor cells, the frame and the wrap disjunction with no guard, under the run's set-up facts alone. The two analyses consume different arrays: the run analysis the array the copy starts from (`WC.p0_pair`/`WC.wrap_p0`, through `WC.run_of_pair`) and the fuel analysis the array before the result cell is cleared (`WC.nw_fin_p0`/`WC.wrap_fin_p0_a0`), which is why the copy, hint and frame posts and the nonzero result are available together. The degenerate `n = 0` start remains covered by `0 < N`. The finished view is also available as a reusable Data equality: `WC.wcopy_view2` states `EV.view(W.wcopy(...)) == WC.fv(m0, ..., b)` under the set-up facts of `WC.wcopy_post2`, through `WC.wcopy_view2_split` and the two guarded-run readers `WC.runw_view`/`WC.run_view`, which apply the run's guarded view equation to the never-zero result cell; `WC.fv_cell`, `WC.fv_below` and `WC.fv_zero` then read one copied cell, one cell below the destination and one table cell of the wrap branch of `EV.view(W.wcopy(...))`, so later modules read single cells of the copy through the view equality. |
| `fast_ins.bend` | Infrastructure for the transposition-table insert of `src/fast/engine.bend` (phases 100-141). Proved here: the bit-level facts about the packed cell, `pack_val(v, beta, n) = (v & 2^18 - 1) + lt01(v, beta) * 2^18 + (n << 19)` — bit `j` of a word (`bit_and`, `bit_shl0`, `bit_shl_succ`, `bit_shr`, `bit_pad`, `bit_oob`), the low-zero and high-zero predicates `EI.lz` and their transfer to bits (`bit_lz`, `zf_bit`), the AND with the low mask (`mask_bit_lt`, `mask_bit_ge`, `and_mask_zf`), the carry chain of `Word.adc` for the low bits (`add_head_false`, `bit_add_low`) and the high bits (`bit_add_hi`) — the shift iterations (`wshl`, `wshr`, `shln_wshl`, `shrn_wshr`) with their low bits false (`wshl_lz`), the value of the low `k` bits (`lowv`, `to_nat_and_mask`, `lowv_add`) and the low-18-bit decoding `EI.pk_val_pack_low`: the value the lookup reads back through `pk_val` is the value that was stored. Also the multiply-by-flag facts (`mul_zero_left`, `mul_one_left`, `lt01_eq`), `to_nat` of a power of two, the masked bucket index of the table (`and_mask_lt_pow2`, `bucket_mask`, `bucket_mask22`), and the insert invariant `EI.WitSlot` / `EI.WitBelow` / `EI.Inv`: every slot's run and hint cell lie below the cursor. Also the cell geometry of a slot: `cell_nat`, `cell_ge`, `cell_lt` place every cell of a bucket's two slots inside `[off_tt, off_tt + tt_size)` below `2^30`, `cell_ne` (from `idx_halves`/`idx_buckets`) proves two cells of different slots are different cells, and `bucket_mask0` reads the masked bucket index without a hypothesis on the bucket count (`ttb` is `2^20` or `2^22`). The depth arithmetic (`pow2_le`, `pow2_u32_le30`, `u32_lt30_of_nat`, `at_nat`) turns a `to_nat(x) < 2^d` bound into the 32-bit comparisons the index arithmetic needs, and the view side of the insert is built up in `EI.vset1`..`EI.vset4` with four writes, `EI.vset4_get_diff` for a cell outside them, `EI.CellsSame`/`EI.cells_from_same` for a block of equal cells, `EI.Kept`/`EI.Copied` plus `kept_same`/`copied_from` for such a block as a reusable `== True` fact, and the two slot steps: `EI.slotok_new` gives a written slot the claim its packed value names (`pk_n` reads the size back, `pk_val` the value, the copied run is the set) and `EI.slotok_keep` keeps an untouched slot's claim, while `EI.witslot_new`/`EI.witslot_keep` place the written and the untouched run below the new cursor. The view side of the insert is prepared: `EI.u32_eq_of_nat_eq` turns an equality of two 32-bit values below `2^30` into a cell equality (through `U32.is_eq` and the Nat comparison), `EI.add_inc_r` gives `a + inc b == inc (a + b)` on such values, and `EI.run_off_inc` reads the witness word `inc w` back as the copy's destination (`run_off(off_wit, inc w) == off_wit + w`); `EI.fv_res` names the finished view's result cell `inc (WC.bcur v b)`; `EI.vset4_below` keeps a cell below the four written cells of a slot, and `EI.at_shift`/`EI.at_zero` shift the Nat index of a run cell. The cell apartness `EV.vget_vset_diff` asks for comes from `EI.u32_ne_of_lt`/`EI.u32_ne_of_gt`, which read `U32.is_eq` through `Nat.is_eq` with `EI.nat_ne_of_lt`/`EI.nat_ne_of_gt` (matched on the `is_eq` Bool, as in `fast_hist5.bend`). The invariant is also carried in one value per bucket (`EI.JSlot`, `EI.BucketOk`, `EI.InvJ`), because keeping a slot's claim needs that slot's run bound, and `EI.inv_to_joint`/`EI.inv_get` move between the two forms. One joint step covers a slot the insert did not move: `EI.nw_keep_jslot` rebuilds both halves from one reading of the old bounds (`EI.nw_keep_jslot_go`, over `EI.kept_fold` and the two slot steps), while `EI.zero_jslot` and `EI.new_jslot` cover a slot whose witness cell is zero and the slot the insert wrote. The two steps are then applied per slot and per bucket: `EI.nw_keep_slot` carries a slot the copy did not move into the new view from one reading of its two read cells (`EI.side2`/`EI.side3` name them outside the written slot), `EI.wr_zero_slot` gives a slot of a wrapping copy no claim because the clear left its witness cell zero, `EI.nw_bucket_keep`/`EI.wr_bucket_keep` combine the two slots of a bucket, and `EI.nw_bucket_lt`/`EI.nw_bucket_gt`/`EI.wr_bucket_lt`/`EI.wr_bucket_gt` derive the side, table and zero bounds of both slots of a bucket below or above the target's from the eight-cell bucket stride (`EI.cell_lt`/`EI.cell_ge`/`EI.bh_lt30`/`EI.tbl_zf` at the slot's own cell), with `EI.add0_l`, `EI.ult_cong`, `EI.lt_cong_l`/`EI.lt_cong_r` and `EI.le_cong_l`/`EI.le_cong_r` moving a bound between the bucket-offset spelling the cell lemmas use and the slot's own. `EI.jslot_ok_of`/`EI.jslot_ws_of` read the two halves of a joint claim (`EI.pair_fst`/`EI.pair_snd` read a computed pair once), `EI.bucket_tt`/`EI.invj_tt` give the claim table from the joint one, and `EI.inv_of_parts` reads the invariant off a joint table and the witness half; the joint form is the one a step can rebuild, because a table invariant is a function of the bucket index and a function value cannot be copied. The per-bucket results are assembled into the whole table: `EI.nw_bucket_new` keeps or replaces the target bucket's two slots after a no-wrap copy and `EI.wr_bucket_new_hi`/`EI.wr_bucket_new_lo` write one of them after a wrap, `EI.nw_bkt`/`EI.wr_bkt` dispatch every other bucket by its order against the target, `EI.nw_joint`/`EI.wr_joint` rebuild the joint table and `EI.nw_wbt_hi`/`EI.nw_wbt_lo`/`EI.wr_wbt_hi`/`EI.wr_wbt_lo` rebuild the witness half. `EI.insert_nw` and `EI.insert_wr` turn those pieces into `EI.Inv` for a no-wrap and a wrapping insert, and `EI.insert_ok` states the step on the copy's finished view `WC.fv` with the wrap test as a parameter, so `EI.Inv` is preserved by an insert. |
| `fast_view.bend` | A reusable Data view of the search array (`EV.view`, a U32 tree mirroring `ALeaf`/`ANode`). `EV.get_ok` and `EV.set_ok` compute exactly `Array.get` / `Array.set` (consuming the array once, like the code) and prove the result's meaning in the view; `EV.vget_vset_same`, `EV.vget_vset_diff` and `EV.tdepth_vset` are the read/write laws on the view. Proofs about the search state its invariants on the view, which can be used any number of times. |
| `fast_cap.bend` | Correctness of the capacity table fill `H.cap_fill` (`src/fast/heur.bend`) and reader index `S.cap_at` (`src/fast/sec.bend`) on the Data view `EV.view`. Under `G.layout_ok(c, gg)`, `maxk < 256`, `c < 65536` and array depth fit `G.total_size(c, gg) < 2^d` (`d < 32`), `CT.cap_fill_view` mirrors `H.cap_n` into the pure view loop `CT.capv`, `CT.cap_fill_cell` proves every `(k, n)` with `2 <= k <= maxk` and `n <= c` at `off_cap + (k * (c + 1) + n)` holds `U32.from_nat(B.capacity_bound(to_nat n, to_nat k))`, and `CT.cap_fill_frame` proves every in-range cell outside `[off_cap, off_cap + cap_size(c))` is unchanged. `CT.cap_at_eq` proves `S.cap_at(k, n, c, gg)` equals `off_cap + (k * (c + 1) + n)`, `CT.cap_fill_at` combines both to read the filled table via `S.cap_at`, and `CT.capacity_bound_le` (`B.capacity_bound(n, k) <= 33 * n`) yields `CT.capacity_bound_to_nat` and `CT.cap_fill_at_nat`, proving `U32.to_nat` of the stored cell equals `B.capacity_bound(to_nat n, to_nat k)` without overflow. |
| `fast_tab.bend` | Correctness of the fast solver's feedback table (`src/fast/tab.bend`). Proves the 5-bit letter packing round-trip `T.fld(T.pack5(l0..l4), sh) == l_i` for letters below 32 (`TB.fld_pack5_0`..`TB.fld_pack5_4`); exact correctness of the branchless base-3 response `TB.resp_words(gp, sp)` against `TB.encode_b3_list(Feedback.feedback(...))` (`Gray=0`, `Green=1`, `Yellow=2`, position 0 least significant, all-green = 121) via per-position letter-count lemmas (`TB.d0_eq`..`TB.d4_eq`, `TB.resp_words_eq`, `TB.resp_pack5`, `TB.resp_nat_words`); base-3 decoding (`TB.decode_b3`, `TB.resp_decode_eq`), the `< 243` range bound (`TB.resp_lt_243`), all-green `121` reflection to `Feedback.word_eq` (`TB.resp_is_121_eq`), and the exact mutual-inverse translation (`TB.b3_of_fb5` / `TB.fb5_of_b3`) to the 10-bit encoding of `fast_fb5.bend` (`TB.resp_eq_b3_of_fb5`, `TB.fb5_of_b3_resp`, `TB.b3_eq_iff_fb_eq`); and soundness of the table-building loop `T.fill_fb`/`T.fb_go` via the pure view model `TB.fb_rows` (`TB.fill_fb_view`), proving cell `g*c + i` holds `TB.resp_words` (and the base-3 reference feedback) of `gpack[g]` and `cpack[i]` for every `g < gg` and `i < c` (`TB.fill_fb_cell`, `TB.fill_fb_feedback`) while every in-range cell at or above `off_z1` is framed (`TB.fill_fb_frame`). |

## How the gate works

`scripts/check-proofs.sh` is the gate. CI runs it, and contributors run the same script locally.

- It reads the law names from the `law <name>:` lines in `LAWS.bend` and the proved names from the
  `def Laws.<name>(` lines in `PROOF.bend`.
- Every law must have a proof def, unless it is named in `PENDING_LAWS`.
- Every name in `PENDING_LAWS` must be a law in `LAWS.bend` and must not have a proof def. A stale
  or misspelled entry fails the gate.

`PENDING_LAWS` is a plain text file at the repository root, one law name per line. Blank lines and
`#` comments are ignored. It exists so that a law can be stated before its implementation and still
pass the gate. It is not a place for broken proofs.

When the pending list is empty, the gate requires `bend PROOF.bend` to exit 0 and print
`ALL PROOFS CHECK`, then runs `bend PROOF.bend --verdict` and requires the same. An empty list means
that no law is allowed to be open: every law has a proof and the whole development must pass both
Bend's checker and the kernel recheck. It also prints the summary, currently:

```text
check-proofs: 8 of 8 law(s) proved, 0 pending
```

When the pending list is non-empty, the gate instead requires `bend PROOF.bend` to exit 1 with
`SOME PROOFS FAIL` and exactly one error, `Error: N TODOs found.`, where `N` is the number of
pending laws. Any other error fails the gate, so a pending law means "not attempted", never
"broken". In that mode `--verdict` is skipped, because the kernel needs every proof to be present.

## Running the checks locally

From the repository root:

```sh
bend PROOF.bend
bend PROOF.bend --verdict
scripts/check-proofs.sh
```

- `bend PROOF.bend` checks and proves the development with Bend's own checker. Success is
  `ALL PROOFS CHECK` and exit 0.
- `bend PROOF.bend --verdict` checks it again with the proven kernel. Success is the same line.
- `scripts/check-proofs.sh` runs both, after checking the law and pending lists.

To type-check the law statements alone, without proving them, run
`bend LAWS.bend --check-only`. Open laws appear there as TODOs.

The checks need the toolchain pinned in `.github/workflows/proofs.yml`:

| Tool | Version |
| --- | --- |
| Bend | 2.0.40 |
| elan | 4.4.0 |
| Lean | `leanprover/lean4:v4.34.0` |

CI also sets `BEND_NO_TELEMETRY=1` and caches the Lean toolchain and the kernel under
`~/.bend/bendtt`. A toolchain bump changes what the proofs accept, so it belongs in its own pull
request.

## What the Lean kernel recheck is

Bend's normal check is its own type checker. `--verdict` additionally translates the development to
BendTT and rechecks it with the proven kernel, which runs on Lean. The two checks are independent:
a proof that Bend accepts but the kernel rejects fails the gate. That is why the verdict run needs
elan and the pinned Lean toolchain, and why the gate only runs it when every law has a proof.

## Bend limitations that shaped the proofs

The proofs are written around three restrictions in Bend. They explain the shape of the modules,
not just their content.

**No mutual recursion and no forward references.** A definition can only use definitions that
appear before it, and two definitions cannot call each other. The proofs are therefore split into
small modules with a linear import order: a lemma lives in an earlier file than every proof that
uses it. It also means a useful lemma shape is sometimes written twice for two types rather than
shared through a mutual definition, as `maybe.bend` and `cover_maybe.bend` do for the two `Maybe`
cost types.

**Proof values are affine.** A hypothesis or proof value is consumed when it is matched, so a proof
cannot use the same fact twice in two branches. Two techniques avoid that:

- State the fact as a `Bool` equality (`{... == True{} : Bool}`). A boolean equality is `Data`, so
  it can be copied and used in several places. `optfold.bend`, `optind.bend` and `classbound_kids.bend`
  rely on this.
- Prove both facts in one traversal and return them together. `classbound_sum.bend` returns the
  plain sum and the `Maybe` fold together, `depthgroups.bend` threads the feedbacks still above the
  candidate in one list, and `optstrong.bend` merges the optimality and completeness walks so the
  same class subtrees are read once.

**Recursion must be structural.** The solver's recursion is fused into one definition, `step`,
driven by a flat schedule and a fuel argument, because that is the form whose termination Bend
accepts. The proofs follow the same structure: they induct on the fuel, on the schedule datatype in
`stepsched.bend`, or on the candidate list, and the class results are handed to the next level as a
single conjunction rather than fetched again from an induction hypothesis.
