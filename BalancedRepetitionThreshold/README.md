# `BalancedRepetitionThreshold`: Pure-Kernel Lean 4 Formalization of `RTB(7) = 6/5`, `RTB(9) = 8/7`, and `RTB(10) = 9/8`

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization proving unconditionally that the balanced repetition threshold satisfies

$$\mathrm{RTB}(7) = \frac{6}{5} < \frac{5}{4}, \qquad \mathrm{RTB}(9) = \frac{8}{7} < \frac{7}{6}, \qquad \mathrm{RTB}(10) = \frac{9}{8} < \frac{8}{7},$$

each attained as a maximum by an explicit balanced sequence using all $d$ letters (`v7`, `v9`, `v10`), refuting three of the six values $(d - 2)/(d - 3)$ printed as known for $5 \le d \le 10$ across five papers (Rampersad–Shallit–Vandomme 2018, arXiv:1801.05334, *Theoret. Comput. Sci.* 777 (2019); Dolce–Dvořáková–Pelantová 2021, arXiv:2108.07503; Dvořáková–Pelantová–Opočenská–Shur 2021, arXiv:2112.02854, *Theoret. Comput. Sci.* 922 (2022); Dvořáková–Opočenská–Pelantová 2022, arXiv:2208.00366; Dvořáková–Pelantová 2023, arXiv:2309.00988).

**Credits & provenance:** The periodic colourings of `v7` and `v9` are the `x_7` and `x_9` colourings of Rampersad–Shallit–Vandomme (2018, Table 1 of arXiv:1801.05334, up to letter renaming), paired with modified characteristic Sturmian slopes; `v10` instantiates the `x_{2δ}` colouring family of Dvořáková–Pelantová–Opočenská–Shur (2021, Theorem 19 of arXiv:2112.02854) at `δ = 5`. Generated and checked by AI systems. No human mathematician has yet refereed the proof.

The `200` explicitly listed library `theorem`/`lemma` declarations audited in `Verify.lean` (alongside `BalancedRepetitionThreshold.lean`, `Defs.lean`, `LowerBoundEngine.lean`, `LowerBound7.lean`, `LowerBound9.lean`, `LowerBound10.lean`, `Sturmian.lean`, `RotationEngine.lean`, `WitnessV7.lean`, `WitnessV9.lean`, `WitnessV10.lean`, `Main.lean`, `Recurrence.lean`, `Sanity.lean`, and `Verify.lean`) compile cleanly with **zero `sorry`**, **zero custom axioms**, **zero `set_option` overrides**, **zero warnings**, and **zero `native_decide`** (`allow_native_decide: false`). Every proof depends solely on Lean's three standard kernel axioms `{propext, Classical.choice, Quot.sound}` (see [`axioms.out`](axioms.out) and [`receipt.json`](receipt.json)).

## Claim-by-Claim Coverage Summary (G11)

- **Main results and proved claims:** the companion working draft's **6 of 6 main results and 15 of 15 abstract claims** are proved in the pure Lean 4 kernel and stated for Palomar Comparator through the 27 theorems listed in `comparator.json`. The 13 rows below group the proved declarations: `3 of 3` universal lower bounds (`d = 7, 9, 10`), `3 of 3` witness constructions with balance, full alphabet usage, and exact attainment (`v7, v9, v10`), `3 of 3` all-periods critical-exponent upper bounds (`p ≥ 1` to infinity for `v7, v9, v10`), and `3 of 3` exact threshold equalities (`RTB(d) = RTB_strict(d) = (d - 1)/(d - 2)`) with strict refutations of the printed values `5/4, 7/6, 8/7`, plus the combined headline theorem and the aperiodicity and uniform-recurrence result (Proposition 19, `prop_recurrence`).
- **Outside scope of this formalization:** The unchanged printed values `RTB(5) = 3/2`, `RTB(6) = 4/3`, `RTB(8) = 6/5`; why the unpublished 2018 backtracking program stopped at `k = 9` and `k = 7`; the companion odd-alphabet family; and Dvořáková–Pelantová–Opočenská–Shur Conjecture 25 for general odd `d ≥ 13`.

| # | English Result | Status | Lean Declaration(s) | Module |
|---|---|---|---|---|
| 1 | **Faithful definitions & equivalence:** 1-balance (`IsBalanced`), all-letters condition (`UsesAllLetters`), critical exponent (`critExp`), equivalence of minimal-period, all-period, and match-run definitions, and `RTB d ≤ RTB_strict d`. | Proved in Lean 4 kernel | `sSup_minPeriodExponentSet_eq_critExp`, `sSup_unrestrictedExponentSet_eq_critExp`, `critExp_le_of_run_bound`, `attains_critExp_of_period`, `RTB_le_RTB_strict` | `Defs.lean` |
| 2 | **Lower bound `d = 7` (`RTB(7) ≥ 6/5`):** every 1-balanced sequence over `Fin 7` has `critExp w ≥ 6/5` (pure-kernel 905-node exhaustive refutation tree, 19 `decide` chunks). | Proved in Lean 4 kernel | `isRefuted_7`, `critExp_ge_7`, `rtb_ge_7` | `LowerBoundEngine.lean`, `LowerBound7.lean` |
| 3 | **Lower bound `d = 9` (`RTB(9) ≥ 8/7`):** every 1-balanced sequence over `Fin 9` has `critExp w ≥ 8/7` (pure-kernel 2,941-node exhaustive refutation tree, 82 `decide` chunks). | Proved in Lean 4 kernel | `isRefuted_9`, `critExp_ge_9`, `rtb_ge_9` | `LowerBoundEngine.lean`, `LowerBound9.lean` |
| 4 | **Lower bound `d = 10` (`RTB(10) ≥ 9/8`):** every 1-balanced sequence over `Fin 10` has `critExp w ≥ 9/8` (pure-kernel 4,868-node exhaustive refutation tree, 169 `decide` chunks). | Proved in Lean 4 kernel | `isRefuted_10`, `critExp_ge_10`, `rtb_ge_10` | `LowerBoundEngine.lean`, `LowerBound10.lean` |
| 5 | **Witness `v7` structure & attainment:** `v7 = colour (sturmian α7) y7 y'7` with `α7 = (11 - √10)/37 = [0; 4, 1, (2, 1, 1)]`, `y7 = (6 7)^ω`, `y'7 = (1 2 3 4 1 5 3 2 1 4 3 5)^ω` (0-indexed in Lean) is 1-balanced, uses all 7 letters, and attains `6/5` on its length-6 prefix (`1 2 3 6 4 1`, period 5). | Proved in Lean 4 kernel | `v7_isBalanced`, `v7_usesAllLetters`, `v7_attains` | `Sturmian.lean`, `WitnessV7.lean` |
| 6 | **Witness `v7` all-periods upper bound & exact exponent:** every period `p ≥ 1` has `r * 5 ≤ p` (`1 ≤ p < 20` by cut-partition kernel check; `p ≥ 20` by circle-rotation three-gap + period-12 continued-fraction level analysis), giving `critExp v7 = 6/5` attained in `minPeriodExponentSet v7`. | Proved in Lean 4 kernel | `v7_small_periods`, `v7_large_periods`, `v7_run_bound`, `v7_critExp_le`, `v7_critExp_eq` | `RotationEngine.lean`, `WitnessV7.lean` |
| 7 | **Witness `v9` structure & attainment:** `v9 = colour (sturmian α9) y9 y'9` with `α9 = (41 - 2√2)/239 = [0; 6, 3, (1, 4)]`, `y9 = (1 2)^ω`, `y'9` the 24-periodic interleaving of `(3 4 5)` and `(6 7 8 9)` is 1-balanced, uses all 9 letters, and attains `8/7` on its length-8 prefix (`3 6 4 7 5 1 8 3`, period 7). | Proved in Lean 4 kernel | `v9_isBalanced`, `v9_usesAllLetters`, `v9_attains` | `Sturmian.lean`, `WitnessV9.lean` |
| 8 | **Witness `v9` all-periods upper bound & exact exponent:** every period `p ≥ 1` has `r * 7 ≤ p` (`1 ≤ p < 42` by 6-slice cut-partition kernel check; `p ≥ 42` by three-gap + period-8 level analysis), giving `critExp v9 = 8/7` attained in `minPeriodExponentSet v9`. | Proved in Lean 4 kernel | `v9_small_periods`, `v9_large_periods`, `v9_run_bound`, `v9_critExp_le`, `v9_critExp_eq` | `RotationEngine.lean`, `WitnessV9.lean` |
| 9 | **Witness `v10` structure & attainment:** `v10 = colour (sturmian α10) y10 y'10` with `α10 = (7 + √5)/22 = [0; 2, 2, (1)]`, `y10 = (1 2 3 4 5)^ω`, `y'10 = (6 7 8 9 10)^ω` is 1-balanced, uses all 10 letters, and attains `9/8` at factor index 4 (`8 9 3 10 4 6 5 7 8`, length 9, period 8). | Proved in Lean 4 kernel | `v10_isBalanced`, `v10_usesAllLetters`, `v10_attains` | `Sturmian.lean`, `WitnessV10.lean` |
| 10 | **Witness `v10` all-periods upper bound & exact exponent:** every period `p ≥ 1` has `r * 8 ≤ p` (`1 ≤ p < 16` by cut-partition kernel check; `p ≥ 16` by three-gap + period-20 level analysis using `q_k ≤ 2 q_{k-1}` from tail partial quotients `= 1`), giving `critExp v10 = 9/8` attained in `minPeriodExponentSet v10`. | Proved in Lean 4 kernel | `v10_small_periods`, `v10_large_periods`, `v10_run_bound`, `v10_critExp_le`, `v10_critExp_eq` | `RotationEngine.lean`, `WitnessV10.lean` |
| 11 | **Exact thresholds & refutations (`d = 7, 9, 10`):** `RTB 7 = RTB_strict 7 = 6/5 < 5/4`, `RTB 9 = RTB_strict 9 = 8/7 < 7/6`, `RTB 10 = RTB_strict 10 = 9/8 < 8/7`. | Proved in Lean 4 kernel | `rtb_7_eq`, `rtb_strict_7_eq`, `rtb_7_lt_printed`, `rtb_9_eq`, `rtb_strict_9_eq`, `rtb_9_lt_printed`, `rtb_10_eq`, `rtb_strict_10_eq`, `rtb_10_lt_printed` | `Main.lean` |
| 12 | **Combined headline theorem:** bundles all three exact threshold equalities, strict variants, refutations of printed values, and attained balanced all-letter witnesses in one theorem. | Proved in Lean 4 kernel | `rtb_7_9_10_main` | `Main.lean` |
| 13 | **Aperiodicity and uniform recurrence (Proposition 19):** `v7`, `v9`, `v10` are not eventually periodic and are uniformly recurrent, so the thresholds restricted to recurrent and to uniformly recurrent balanced sequences both equal `RTB d` for `d = 7, 9, 10`. | Proved in Lean 4 kernel | `isRecurrent_of_isUniformlyRecurrent`, `not_isEventuallyPeriodic_of_critExp_le`, `isUniformlyRecurrent_colour_sturmian`, `v7_aperiodic_and_recurrence`, `v9_aperiodic_and_recurrence`, `v10_aperiodic_and_recurrence`, `prop_recurrence` | `Recurrence.lean` |

## Detailed English-to-Lean Map for Core Engines

| Mathematical Component | Lean Declaration(s) | Module |
|---|---|---|
| Lower-bound prefix-tree certificate soundness (`LowerCert`, symmetry-reduced branching + balance/repetition leaf pruning) | `checkLowerCert_sound`, `isRefuted_split1`, `isRefuted_split2`, `rtb_ge_of_refuted` | `LowerBoundEngine.lean` |
| Sturmian word balance & modular constant-gap colouring balance (direct proof of the easy direction of Hubert's theorem) | `sturmian_interval_countTrue_bounds`, `sturmian_interval_countFalse_bounds`, `colour_isBalanced_of_constantGap`, `sturmian_interval_countTrue_eq`, `countFalse_interval` | `Sturmian.lean` |
| Unconditional two-sided ℤ-orbit three-gap return-time bound for Sturmian match runs (`p * α - m` approximation) | `sturmian_three_gap_run_bound`, `sturmian_three_gap_run_bound_sym`, `sturmian_match_counts_of_small_dist` | `RotationEngine.lean` |
| Continued-fraction convergents `(p_k, q_k)`, Cassini/approximation errors `η_k = |q_k α - p_k|`, level decomposition, periodic error ratios `θ_r`, and modular convergent periodicity | `convP`, `convQ`, `eta`, `eta_recurrence`, `eta_periodic_ratio`, `eta_level_exists`, `convModState_periodic`, `convQ_le_two_prev_of_tail_one` | `RotationEngine.lean` |
| Pure-kernel rational-enclosure level verifier (`checkLevelClass`, `.unit` / `.half` / `.exact` ratio modes) | `checkLevelClass`, `LevelBoundMode.Holds`, `checkLevelClass_sound` | `RotationEngine.lean` |
| Pure-kernel Sturmian cut-partition factor enumerator & small-period verifier (`checkCutPartition`, `checkSmallPeriods`) | `sturmian_factor_mem_cutWords`, `checkSmallPeriods_sound` | `RotationEngine.lean` |

## Pure-Kernel Certificate Architecture & Measured Timings

All lower-bound refutation trees, small-period factor/phase checks, and continued-fraction level enclosures replay completely inside the Lean 4 C++ kernel via `decide`, with **zero `native_decide`** and **zero `set_option` overrides**. Measured cold compilation timings (`lake build <Module>`, macOS arm64, Lean `v4.35.0`):

### Lower-Bound Exhaustive Witness Trees

| `d` | Bound `(d-1)/(d-2)` | Non-empty words (max len) | Cert nodes | Pure-kernel `decide` chunks (max nodes/chunk) | Cold build timing (`real` / `user`) | Module |
|---|---|---|---|---|---|---|
| `7` | `6/5` | `454` (len `38`) | `905` | `19` (max `133`) | `28.96 s` real / `8.04 s` user | `LowerBound7.lean` |
| `9` | `8/7` | `1,473` | `2,941` | `82` (max `137`) | `24.29 s` real / `22.69 s` user | `LowerBound9.lean` |
| `10` | `9/8` | `2,437` | `4,868` | `169` (max `139`) | `36.37 s` real / `42.55 s` user | `LowerBound10.lean` |

### All-Periods Witness Upper-Bound Certificates

| Witness | Slope `α` | Small-period box (`1 ≤ p < P`, cut len `L`) | CF tail period `T` / mod state period `L_per` | Level classes checked (`mode`) | Cold build timing (`real` / `user`) | Module |
|---|---|---|---|---|---|---|
| `v7` | `(11 - √10)/37 = [0; 4, 1, (2, 1, 1)]` | `P = 20`, `L = 23` (`1` chunk) | `T = 3`, `L_per = 12` | `k = 1, 2` (`.exact`) + `12` tail (`.unit`) | `31.17 s` real / `23.47 s` user | `WitnessV7.lean` |
| `v9` | `(41 - 2√2)/239 = [0; 6, 3, (1, 4)]` | `P = 42`, `L = 47` (`6` slices of 8 cuts) | `T = 2`, `L_per = 8` | `k = 1, 2` (`.exact`) + `8` tail (`.unit`) | `73.02 s` real / `106.71 s` user | `WitnessV9.lean` |
| `v10` | `(7 + √5)/22 = [0; 2, 2, (1)]` | `P = 16`, `L = 17` (`1` chunk) | `T = 1`, `L_per = 20` | `k = 1, 2` (`.exact`) + `20` tail (`.half`) | `25.88 s` real / `16.77 s` user | `WitnessV10.lean` |

## File Layout

- `BalancedRepetitionThreshold.lean` — Root library exporting all implementation modules. `Sanity.lean` is built as a separate module that imports only `Challenge`.
- `BalancedRepetitionThreshold/Defs.lean` — Literal `IsBalanced`, `UsesAllLetters`, `HasPeriod`, `minPeriodExponentSet`, `critExp`, `RTB`, `RTB_strict`, and equivalence lemmas (`285` lines, `15` public theorems/lemmas).
- `BalancedRepetitionThreshold/LowerBoundEngine.lean` — General pure-kernel finite-tree refutation engine (`LowerCert`, `checkLowerCert`, `IsRefuted`, `checkLowerCert_sound`, `rtb_ge_of_refuted`) (`553` lines, `17` public theorems/lemmas).
- `BalancedRepetitionThreshold/LowerBound7.lean` — Pure-kernel 905-node refutation tree proving `isRefuted_7`, `critExp_ge_7`, `rtb_ge_7` (`277` lines, `3` public theorems).
- `BalancedRepetitionThreshold/LowerBound9.lean` — Pure-kernel 2,941-node refutation tree proving `isRefuted_9`, `critExp_ge_9`, `rtb_ge_9` (`1,039` lines, `3` public theorems).
- `BalancedRepetitionThreshold/LowerBound10.lean` — Pure-kernel 4,868-node refutation tree proving `isRefuted_10`, `critExp_ge_10`, `rtb_ge_10` (`2,086` lines, `3` public theorems).
- `BalancedRepetitionThreshold/Sturmian.lean` — Characteristic Sturmian word `sturmian α`, counting formulas, colouring `colour u y y'`, and direct proof of 1-balance for constant-gap colourings (`642` lines, `23` public theorems/lemmas).
- `BalancedRepetitionThreshold/RotationEngine.lean` — Circle-rotation match-count & unconditional two-sided three-gap return-time engine, continued-fraction convergent & periodic ratio theory, rational-enclosure level verifier (`checkLevelClass_sound`), and cut-partition small-period verifier (`checkSmallPeriods_sound`) (`1,960` lines, `40` public theorems/lemmas).
- `BalancedRepetitionThreshold/WitnessV7.lean` — Unconditional proof for `v7`: balance, all 7 letters, attainment `6/5`, small & large periods (`∀ p ≥ 1`), and `critExp v7 = 6/5` (`509` lines, `24` public theorems/lemmas).
- `BalancedRepetitionThreshold/WitnessV9.lean` — Unconditional proof for `v9`: balance, all 9 letters, attainment `8/7`, small & large periods (`∀ p ≥ 1`), and `critExp v9 = 8/7` (`566` lines, `24` public theorems/lemmas).
- `BalancedRepetitionThreshold/WitnessV10.lean` — Unconditional proof for `v10`: balance, all 10 letters, attainment `9/8`, small & large periods (`∀ p ≥ 1`), and `critExp v10 = 9/8` (`451` lines, `25` public theorems/lemmas).
- `BalancedRepetitionThreshold/Main.lean` — Headline theorems `rtb_7_eq`, `rtb_9_eq`, `rtb_10_eq`, strict all-letter variants, printed-value refutations, and combined `rtb_7_9_10_main`.
- `BalancedRepetitionThreshold/Recurrence.lean` — Aperiodicity and uniform recurrence of `v7`, `v9`, `v10`, and `prop_recurrence` (Proposition 19: the recurrent and uniformly recurrent thresholds equal `RTB d` for `d = 7, 9, 10`) (`523` lines, `7` public theorems).
- `BalancedRepetitionThreshold/Sanity.lean` — Kernel sanity file: affirmative and negative concrete tests for every Challenge definition and hypothesis-satisfiability witnesses for the quantified Challenge theorems.
- `BalancedRepetitionThreshold/Verify.lean` — `#print axioms` audit covering the `200` explicitly listed library `theorem`/`lemma` declarations (excluding `Sanity.lean`; `missing = []`, `extra = []`, `dups = []`).
- `BalancedRepetitionThreshold/axioms.out` — Recorded stdout of `lake env lean BalancedRepetitionThreshold/Verify.lean` (see `receipt.json` for its SHA-256).
- `BalancedRepetitionThreshold/receipt.json` — Kernel verification receipt for a clean build of this package (declaration count, axioms, source-file hashes, and the SHA-256 of `axioms.out`).

## Reproduction Commands

From the `lean/` directory:

```sh
lake build BalancedRepetitionThreshold Challenge Solution
lake env lean BalancedRepetitionThreshold/Sanity.lean
lake env lean BalancedRepetitionThreshold/Verify.lean > BalancedRepetitionThreshold/axioms.out
```

## Trust Boundary

1. **Zero external hypotheses, zero custom axioms, zero `native_decide`:** Every theorem in `BalancedRepetitionThreshold` is proved unconditionally inside Lean `v4.35.0` + Mathlib `v4.35.0` under `autoImplicit = false`, `relaxedAutoImplicit = false`, and default `maxHeartbeats` / `maxRecDepth`, with zero `sorry`, `admit`, custom `axiom`, `unsafe`, `implemented_by`, `@[extern]`, `opaque`, `partial`, `native_decide`, or `set_option` overrides. All 200 explicitly listed theorems audited in `BalancedRepetitionThreshold/Verify.lean` (excluding `Sanity.lean`) depend exclusively on `{propext, Classical.choice, Quot.sound}`.
2. **Faithful mathematical definitions:** `IsBalanced` formalizes literal 1-balance over `Fin d` (every letter, every pair of equal-length factors), `critExp` formalizes the supremum of factor length divided by period (proved equal to both minimal-period and unrestricted-period definitions in `Defs.lean`), and `RTB d` / `RTB_strict d` formalize the infimum over all 1-balanced infinite sequences (respectively all 1-balanced infinite sequences using every letter of `Fin d`). Every published theorem cited by the prose proof (the easy direction of Hubert's theorem, the required half of the three-gap theorem, continued-fraction convergent theory, and all three finite exhaustive lower-bound trees) is proved from scratch inside Lean rather than assumed.
3. **Human review status:** This formalization was authored and mechanically checked by AI systems. No human mathematician has yet refereed the proof.
