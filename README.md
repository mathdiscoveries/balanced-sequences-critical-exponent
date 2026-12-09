# Balanced-Sequence Repetition Threshold Refutation: Exact RTB(7) = 6/5, RTB(9) = 8/7, and RTB(10) = 9/8

Unconditional Lean 4 (`v4.35.0`) + Mathlib formalization establishing exact values of the
balanced-sequence repetition threshold $\mathrm{RTB}(d)$ for alphabets of size $d \in \{7, 9, 10\}$:

- $\mathrm{RTB}(7) = \mathrm{RTB}^*(7) = 6/5 < 5/4$, attained by the explicit word $v_7$,
- $\mathrm{RTB}(9) = \mathrm{RTB}^*(9) = 8/7 < 7/6$, attained by the explicit word $v_9$,
- $\mathrm{RTB}(10) = \mathrm{RTB}^*(10) = 9/8 < 8/7$, attained by the explicit word $v_{10}$,

refuting three of the six values $(d - 2)/(d - 3)$ listed as established for $5 \le d \le 10$
across papers from 2018 to 2023. The cases $d = 5, 6, 8$ and $d \ge 11$ are not addressed.

**Verification Scope (Full Lean 4 Kernel Coverage):** Main results in the companion paper:
6 of 6 in Lean 4 (100%) · 12 of 12 abstract claims in Lean 4 (100%) · 18 of 18 paper claims
in Lean 4 (100%) · 0 by external certificate · 0 by written proof. Within
`BalancedRepetitionThreshold`, 11 of 13 `.lean` files import Mathlib. All 26 compared theorems
in `Solution.lean` and all 193 public theorems in `BalancedRepetitionThreshold` build with zero
`sorry`, zero `native_decide`, and Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) only.

## Formalized Headline Results (`Challenge.lean` / `Solution.lean`)

1. **Exact balanced-sequence repetition thresholds** (`rtb_7_eq`, `rtb_9_eq`, `rtb_10_eq`):
   $\mathrm{RTB}(7) = 6/5$, $\mathrm{RTB}(9) = 8/7$, and $\mathrm{RTB}(10) = 9/8$ over all
   1-balanced sequences `w : ℕ → Fin d` (with no recurrence, aperiodicity, or alphabet-usage
   side hypothesis).
2. **Strict refutations of the listed values** (`rtb_7_lt_printed`, `rtb_9_lt_printed`,
   `rtb_10_lt_printed`): $\mathrm{RTB}(7) < 5/4$, $\mathrm{RTB}(9) < 7/6$, and
   $\mathrm{RTB}(10) < 8/7$.
3. **Strict all-letters thresholds** (`rtb_strict_7_eq`, `rtb_strict_9_eq`,
   `rtb_strict_10_eq`): restricting to 1-balanced words that use all $d$ letters yields the
   same exact values $6/5$, $8/7$, and $9/8$.
4. **Universal lower bounds via kernel-checked finite witness trees** (`critExp_ge_7`,
   `critExp_ge_9`, `critExp_ge_10`): every 1-balanced sequence over `Fin 7`, `Fin 9`, or
   `Fin 10` has critical exponent at least $6/5$, $8/7$, or $9/8$, proved by exhaustive
   prefix-refutation trees of $905$, $2{,}941$, and $4{,}868$ nodes checked inside the Lean
   kernel without `native_decide`.
5. **Explicit 1-balanced Sturmian-colouring witnesses** (`v7_isBalanced`, `v9_isBalanced`,
   `v10_isBalanced`, `v7_usesAllLetters`, `v9_usesAllLetters`, `v10_usesAllLetters`,
   `v7_attains`, `v9_attains`, `v10_attains`, `v7_critExp_eq`, `v9_critExp_eq`,
   `v10_critExp_eq`):
   - $v_7$ colours `sturmian ((11 - √10) / 37)` by the periodic colourings of $x_7$ from
     Rampersad, Shallit, and Vandomme (`arXiv:1801.05334`, Table 1), attaining $E(v_7) = 6/5$
     on its prefix of length $6$ with period $5$.
   - $v_9$ colours `sturmian ((41 - 2√2) / 239)` by the periodic colourings of $x_9$ from
     Rampersad, Shallit, and Vandomme (`arXiv:1801.05334`, Table 1), attaining $E(v_9) = 8/7$
     on its prefix of length $8$ with period $7$.
   - $v_{10}$ colours `sturmian ((7 + √5) / 22)` by $(0,1,2,3,4)^\omega$ and
     $(5,6,7,8,9)^\omega$ (the $\delta = 5$ instance of the $x_{2\delta}$ colouring family of
     Dvořáková, Pelantová, Opočenská, and Shur, `arXiv:2112.02854`, Theorem 19), attaining
     $E(v_{10}) = 9/8$ at index $4$ with length $9$ and period $8$.
6. **Definition equivalence & combined bundle** (`sSup_minPeriodExponentSet_eq_critExp`,
   `r22_1_1_main`): proves that minimal-period and any-period critical exponent definitions
   coincide for every infinite sequence, and bundles all exact values, refutations, and
   witnesses into one headline theorem.

Companion working paper and verification archives live at
https://mathdiscoveries.org/results/balanced-sequences-critical-exponent.

## Build & Verify

```bash
lake build BalancedRepetitionThreshold Challenge Solution
lake env lean BalancedRepetitionThreshold/Verify.lean
```

## Disclosure & License

Generated and checked by AI systems built and directed by **Tyler B. Hughes**. No
human mathematician has yet refereed the proof. Licensed under Apache-2.0.

## Prior Work and Antecedents

- **Narad Rampersad, Jeffrey Shallit, Élise Vandomme**, *"Critical exponents of infinite balanced words"* ([arXiv:1801.05334](https://arxiv.org/abs/1801.05334)) — Read in full (arXiv:1801.05334v1). Defines balanced words and critical exponents, constructs the colourings x_k for 3 <= k <= 10 (Table 1, whose periodic colourings for x_7 and x_9 are reused in v_7 and v_9 with modified Sturmian slopes), and reports computer backtracking searches suggesting RTB(k) = (k - 2)/(k - 3) for 5 <= k <= 9.
- **Aseem R. Baranwal, Jeffrey Shallit**, *"Critical exponent of infinite balanced words via the Pell number system"* ([arXiv:1902.00503](https://arxiv.org/abs/1902.00503)) — Abstract, opening of Section 3, and Section 4 read; rest unread [to check]. Establishes E(x_5) = 3/2 and reports the five longest 5-letter balanced words of critical exponent < 3/2 (length 44), used as an external calibration check in the companion paper.
- **Francesco Dolce, Ľubomíra Dvořáková, Edita Pelantová**, *"On balanced sequences and their critical exponent"* ([arXiv:2108.07503](https://arxiv.org/abs/2108.07503)) — Abstract, introduction, Section 10, and opening of appendix read; method sections unread [to check]. Computes E(x_9) = 7/6 and E(x_10) = 8/7 and cites the lower bound E(v) >= 7/6 for 9-letter balanced sequences.
- **Ľubomíra Dvořáková, Edita Pelantová, Daniela Opočenská, Arseny M. Shur**, *"On minimal critical exponent of balanced sequences"* ([arXiv:2112.02854](https://arxiv.org/abs/2112.02854)) — Read in full (arXiv:2112.02854v1). Abstract lists RTB(d) = (d - 2)/(d - 3) as known for d in {5, 6, 7, 8, 9, 10}; Theorem 13 and footnote 3 note the general lower bound E(v) >= (d - 1)/(d - 2); Theorem 19 introduces the x_{2*delta} colouring family for delta >= 7 whose delta = 5 instance gives our 10-letter witness v_10.
- **Ľubomíra Dvořáková, Daniela Opočenská, Edita Pelantová**, *"Asymptotic repetitive threshold of balanced sequences"* ([arXiv:2208.00366](https://arxiv.org/abs/2208.00366)) — Abstract and introduction read; body unread [to check]. Lists RTB(d) = 1 + 1/(d - 3) for 5 <= d <= 10 as known.
- **Ľubomíra Dvořáková, Edita Pelantová**, *"An upper bound on asymptotic repetitive threshold of balanced sequences via colouring of the Fibonacci sequence"* ([arXiv:2211.11877](https://arxiv.org/abs/2211.11877)) — Abstract read; body unread [to check]. Notes that the balanced repetition threshold is known to be at least 1 + 1/(d - 2) for each d >= 3.
- **Ľubomíra Dvořáková, Edita Pelantová**, *"The repetition threshold of episturmian sequences"* ([arXiv:2309.00988](https://arxiv.org/abs/2309.00988)) — Abstract and introduction read; body unread [to check]. Repeats the list RT(C_d) = 1 + 1/(d - 3) for 5 <= d <= 10 for the class of balanced sequences.
- **Pascal Hubert**, *"Suites équilibrées"* ([arXiv:1801.05334](https://arxiv.org/abs/1801.05334), [arXiv:2112.02854](https://arxiv.org/abs/2112.02854)) — Unread [to check]. Cited only as the historical origin (per arXiv:1801.05334 and arXiv:2112.02854) of characterizing aperiodic balanced words as colourings of Sturmian words by constant-gap words; our Lean proofs do not depend on Hubert's characterization.
