/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Sanity Checks for the `BalancedRepetitionThreshold` Challenge

Literal-mode tests against `Challenge.lean`: affirmative and negative tests for every
definition, and a hypothesis-satisfiability witness (or binder-inhabitation check where no hypothesis binders are present) for every quantified theorem.
-/

@[expose] public section

namespace BalancedRepetitionThresholdChallenge

/-- The constant sequence `0` over `Fin d` (for `0 < d`). -/
def constZero (d : ℕ) [NeZero d] : ℕ → Fin d := fun _ => 0

/-- The sequence `0, 0, 1, 1, 1, ...` over `Fin 2`. -/
def twoZeros : ℕ → Fin 2 := fun n => if n < 2 then 0 else 1

/-- The sequence `0, 1, 1, 1, ...` over `Fin 2`. -/
def oneZero : ℕ → Fin 2 := fun n => if n = 0 then 0 else 1

/-! ## `factor` -/

theorem sanity_factor_pos : factor (fun n : ℕ => n) 2 3 = [2, 3, 4] := by decide
theorem sanity_factor_neg : factor (fun n : ℕ => n) 2 3 ≠ [2, 3] := by decide

/-! ## `IsBalanced` -/

theorem sanity_IsBalanced_pos (d : ℕ) [NeZero d] : IsBalanced (constZero d) := by
  intro a L i j
  have : factor (constZero d) i L = factor (constZero d) j L := by simp [factor, constZero]
  rw [this, sub_self, abs_zero]
  exact zero_le_one

theorem sanity_IsBalanced_neg : ¬ IsBalanced twoZeros := by
  intro h
  have := h 0 2 0 2
  revert this
  decide

/-! ## `UsesAllLetters` -/

theorem sanity_UsesAllLetters_pos : UsesAllLetters oneZero := by
  intro a
  fin_cases a
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

theorem sanity_UsesAllLetters_neg : ¬ UsesAllLetters (constZero 2) := by
  intro h
  obtain ⟨i, hi⟩ := h 1
  exact absurd hi (by simp [constZero])

/-! ## `HasPeriod`, `IsMinPeriod` -/

theorem sanity_HasPeriod_pos : HasPeriod (fun n : ℕ => n % 2) 0 4 2 :=
  ⟨by decide, by decide, fun k _ => by simp only; omega⟩

theorem sanity_HasPeriod_neg : ¬ HasPeriod (fun n : ℕ => n) 0 4 2 := by
  rintro ⟨-, -, h⟩
  have := h 0 (by decide)
  simp at this

/-- Every factor of a constant sequence has period `1`. -/
theorem constZero_hasPeriod_one (d : ℕ) [NeZero d] (i L : ℕ) (hL : 1 ≤ L) :
    HasPeriod (constZero d) i L 1 :=
  ⟨by decide, hL, fun _ _ => rfl⟩

theorem sanity_IsMinPeriod_pos : IsMinPeriod (constZero 2) 0 3 1 :=
  ⟨constZero_hasPeriod_one 2 0 3 (by decide), fun _ hq => hq.1⟩

theorem sanity_IsMinPeriod_neg : ¬ IsMinPeriod (constZero 2) 0 3 2 := by
  rintro ⟨-, h⟩
  have := h 1 (constZero_hasPeriod_one 2 0 3 (by decide))
  omega

/-! ## `exponentSet`, `minPeriodExponentSet`, `critExp` -/

/-- Every exponent is at least `1`, because every period is at most the factor length. -/
theorem one_le_of_hasPeriod {α : Type*} {w : ℕ → α} {i L p : ℕ} (h : HasPeriod w i L p) :
    (1 : ℝ) ≤ (L : ℝ) / (p : ℝ) := by
  obtain ⟨hp, hpL, -⟩ := h
  rw [one_le_div (by exact_mod_cast hp)]
  exact_mod_cast hpL

theorem sanity_exponentSet_pos :
    (((3 : ℝ) / (1 : ℝ) : ℝ) : EReal) ∈ exponentSet (constZero 2) :=
  ⟨0, 3, 1, constZero_hasPeriod_one 2 0 3 (by decide), by norm_num⟩

theorem sanity_exponentSet_neg :
    (((1 : ℝ) / (2 : ℝ) : ℝ) : EReal) ∉ exponentSet (constZero 2) := by
  rintro ⟨i, L, p, h, he⟩
  have h1 := one_le_of_hasPeriod h
  have he' : (1 : ℝ) / 2 = (L : ℝ) / (p : ℝ) := EReal.coe_injective he
  rw [← he'] at h1
  norm_num at h1

theorem sanity_minPeriodExponentSet_pos :
    (((3 : ℝ) / (1 : ℝ) : ℝ) : EReal) ∈ minPeriodExponentSet (constZero 2) :=
  ⟨0, 3, 1, ⟨constZero_hasPeriod_one 2 0 3 (by decide), fun _ hq => hq.1⟩, by norm_num⟩

theorem sanity_minPeriodExponentSet_neg :
    (((3 : ℝ) / (2 : ℝ) : ℝ) : EReal) ∉ minPeriodExponentSet (constZero 2) := by
  rintro ⟨i, L, p, ⟨hP, hmin⟩, he⟩
  have hp1 : p ≤ 1 := hmin 1 (constZero_hasPeriod_one 2 i L (hP.1.trans_le hP.2.1))
  have hp : p = 1 := le_antisymm hp1 hP.1
  subst hp
  have he' : (3 : ℝ) / 2 = (L : ℝ) / ((1 : ℕ) : ℝ) := EReal.coe_injective he
  have : (3 : ℝ) = 2 * L := by
    rw [Nat.cast_one, div_one] at he'
    linarith [he']
  have h2 : (3 : ℤ) = 2 * L := by exact_mod_cast this
  omega

theorem sanity_critExp_pos :
    (((3 : ℝ) / (1 : ℝ) : ℝ) : EReal) ≤ critExp (constZero 2) :=
  le_sSup sanity_exponentSet_pos

theorem sanity_critExp_neg :
    critExp (constZero 2) ≠ (((1 : ℝ) / (1 : ℝ) : ℝ) : EReal) := by
  intro h
  have := sanity_critExp_pos
  rw [h, EReal.coe_le_coe_iff] at this
  norm_num at this

/-! ## `RTB`, `RTB_strict` -/

/-- Every sequence over the one-letter alphabet has critical exponent at least `3`. -/
theorem three_le_critExp_fin_one (w : ℕ → Fin 1) :
    (((3 : ℝ) / (1 : ℝ) : ℝ) : EReal) ≤ critExp w :=
  le_sSup ⟨0, 3, 1, ⟨by decide, by decide, fun _ _ => Subsingleton.elim _ _⟩, by norm_num⟩

theorem sanity_RTB_pos : (((3 : ℝ) / (1 : ℝ) : ℝ) : EReal) ≤ RTB 1 := by
  apply le_sInf
  rintro e ⟨w, -, rfl⟩
  exact three_le_critExp_fin_one w

theorem sanity_RTB_neg : ¬ RTB 1 ≤ (((2 : ℝ) / (1 : ℝ) : ℝ) : EReal) := by
  intro h
  have := sanity_RTB_pos.trans h
  rw [EReal.coe_le_coe_iff] at this
  norm_num at this

theorem sanity_RTB_strict_pos : (((3 : ℝ) / (1 : ℝ) : ℝ) : EReal) ≤ RTB_strict 1 := by
  apply le_sInf
  rintro e ⟨w, -, -, rfl⟩
  exact three_le_critExp_fin_one w

theorem sanity_RTB_strict_neg : ¬ RTB_strict 1 ≤ (((2 : ℝ) / (1 : ℝ) : ℝ) : EReal) := by
  intro h
  have := sanity_RTB_strict_pos.trans h
  rw [EReal.coe_le_coe_iff] at this
  norm_num at this

/-- `RTB_strict` only ranges over sequences using all letters: `RTB_strict 1 ≤ critExp`
of the constant sequence. -/
theorem sanity_RTB_strict_le : RTB_strict 1 ≤ critExp (constZero 1) :=
  sInf_le ⟨constZero 1, sanity_IsBalanced_pos 1, fun _ => ⟨0, Subsingleton.elim _ _⟩, rfl⟩

/-! ## `IsEventuallyPeriodic`, `IsRecurrent`, `IsUniformlyRecurrent`, `RTB_recurrent`, `RTB_uniformlyRecurrent` -/

theorem sanity_IsEventuallyPeriodic_pos : IsEventuallyPeriodic (constZero 2) :=
  ⟨0, 1, by decide, fun _ _ => rfl⟩

theorem sanity_IsEventuallyPeriodic_neg : ¬ IsEventuallyPeriodic (fun n : ℕ => n) := by
  rintro ⟨N, p, hp, h⟩
  have := h N le_rfl
  dsimp only at this
  omega

theorem sanity_IsRecurrent_pos : IsRecurrent (constZero 2) :=
  fun i L => ⟨i + 1, by omega, by simp [factor, constZero]⟩

theorem sanity_IsRecurrent_neg : ¬ IsRecurrent oneZero := by
  intro h
  obtain ⟨j, hj, hfac⟩ := h 0 1
  simp [factor, oneZero, show j ≠ 0 by omega] at hfac

theorem sanity_IsUniformlyRecurrent_pos : IsUniformlyRecurrent (constZero 2) :=
  fun i L => ⟨0, fun m => ⟨m, le_rfl, by omega, by simp [factor, constZero]⟩⟩

theorem sanity_IsUniformlyRecurrent_neg : ¬ IsUniformlyRecurrent oneZero := by
  intro h
  obtain ⟨B, hB⟩ := h 0 1
  obtain ⟨j, hj, -, hfac⟩ := hB 1
  simp [factor, oneZero, show j ≠ 0 by omega] at hfac

theorem sanity_RTB_recurrent_pos : (((3 : ℝ) / (1 : ℝ) : ℝ) : EReal) ≤ RTB_recurrent 1 := by
  apply le_sInf
  rintro e ⟨w, -, -, rfl⟩
  exact three_le_critExp_fin_one w

theorem sanity_RTB_recurrent_neg : ¬ RTB_recurrent 1 ≤ (((2 : ℝ) / (1 : ℝ) : ℝ) : EReal) := by
  intro h
  have := sanity_RTB_recurrent_pos.trans h
  rw [EReal.coe_le_coe_iff] at this
  norm_num at this

theorem sanity_RTB_uniformlyRecurrent_pos :
    (((3 : ℝ) / (1 : ℝ) : ℝ) : EReal) ≤ RTB_uniformlyRecurrent 1 := by
  apply le_sInf
  rintro e ⟨w, -, -, rfl⟩
  exact three_le_critExp_fin_one w

theorem sanity_RTB_uniformlyRecurrent_neg :
    ¬ RTB_uniformlyRecurrent 1 ≤ (((2 : ℝ) / (1 : ℝ) : ℝ) : EReal) := by
  intro h
  have := sanity_RTB_uniformlyRecurrent_pos.trans h
  rw [EReal.coe_le_coe_iff] at this
  norm_num at this

/-! ## `sturmian` -/

theorem sanity_sturmian_pos : sturmian (1 / 2) 0 = true := by
  have h1 : ⌊((0 + 2 : ℕ) : ℝ) * (1 / 2)⌋ = 1 := by norm_num
  have h2 : ⌊((0 + 1 : ℕ) : ℝ) * (1 / 2)⌋ = 0 := by
    rw [Int.floor_eq_iff]; norm_num
  unfold sturmian; rw [h1, h2]; decide

theorem sanity_sturmian_neg : sturmian (1 / 2) 1 ≠ true := by
  have h1 : ⌊((1 + 2 : ℕ) : ℝ) * (1 / 2)⌋ = 1 := by
    rw [Int.floor_eq_iff]; norm_num
  have h2 : ⌊((1 + 1 : ℕ) : ℝ) * (1 / 2)⌋ = 1 := by norm_num
  unfold sturmian; rw [h1, h2]; decide

/-- For `0 ≤ α < 1/2` the first letter of `sturmian α` is the frequent letter. -/
theorem sturmian_zero_eq_false {α : ℝ} (h0 : 0 ≤ α) (h : α < 1 / 2) :
    sturmian α 0 = false := by
  have h1 : ⌊((0 + 2 : ℕ) : ℝ) * α⌋ = 0 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have h2 : ⌊((0 + 1 : ℕ) : ℝ) * α⌋ = 0 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  unfold sturmian; rw [h1, h2]; decide

/-! ## `countTrue`, `countFalse`, `colour` -/

theorem sanity_countTrue_pos : countTrue (fun n => decide (n % 2 = 0)) 5 = 3 := by decide
theorem sanity_countTrue_neg : countTrue (fun n => decide (n % 2 = 0)) 5 ≠ 2 := by decide
theorem sanity_countFalse_pos : countFalse (fun n => decide (n % 2 = 0)) 5 = 2 := by decide
theorem sanity_countFalse_neg : countFalse (fun n => decide (n % 2 = 0)) 5 ≠ 3 := by decide

theorem sanity_colour_pos :
    colour (fun n => decide (n % 2 = 0)) (fun _ => (0 : Fin 3))
      (fun k => if k = 0 then 1 else 2) 3 = 2 := by decide

theorem sanity_colour_neg :
    colour (fun n => decide (n % 2 = 0)) (fun _ => (0 : Fin 3))
      (fun k => if k = 0 then 1 else 2) 3 ≠ 1 := by decide

/-! ## The frequencies `α7`, `α9`, `α10` -/

theorem sanity_α7_pos : 1 / 5 < α7 ∧ α7 < 1 / 4 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
  have hn := Real.sqrt_nonneg 10
  unfold α7
  constructor <;> nlinarith

theorem sanity_α7_neg : ¬ α7 ≤ 1 / 5 := not_le.mpr sanity_α7_pos.1

theorem sanity_α9_pos : 3 / 20 < α9 ∧ α9 < 1 / 6 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  unfold α9
  constructor <;> nlinarith

theorem sanity_α9_neg : ¬ 1 / 6 ≤ α9 := not_le.mpr sanity_α9_pos.2

theorem sanity_α10_pos : 2 / 5 < α10 ∧ α10 < 1 / 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  unfold α10
  constructor <;> nlinarith

theorem sanity_α10_neg : ¬ α10 ≤ 2 / 5 := not_le.mpr sanity_α10_pos.1

/-! ## The colour sequences -/

theorem sanity_y7_pos : y7 0 = 5 ∧ y7 3 = 6 := by decide
theorem sanity_y7_neg : y7 2 ≠ 6 := by decide
theorem sanity_y'7_pos : y'7 5 = 4 ∧ y'7 17 = 4 := by decide
theorem sanity_y'7_neg : y'7 4 ≠ 4 := by decide
theorem sanity_y9_pos : y9 0 = 0 ∧ y9 3 = 1 := by decide
theorem sanity_y9_neg : y9 2 ≠ 1 := by decide
theorem sanity_y'9_pos : y'9 7 = 8 ∧ y'9 31 = 8 := by decide
theorem sanity_y'9_neg : y'9 6 ≠ 8 := by decide
theorem sanity_y10_pos : y10 3 = 3 ∧ y10 13 = 3 := by decide
theorem sanity_y10_neg : y10 5 ≠ 5 := by decide
theorem sanity_y'10_pos : y'10 3 = 8 ∧ y'10 13 = 8 := by decide
theorem sanity_y'10_neg : y'10 5 ≠ 0 := by decide

/-! ## The witnesses `v7`, `v9`, `v10` -/

theorem countFalse_zero (u : ℕ → Bool) : countFalse u 0 = 0 := by simp [countFalse]

theorem sanity_v7_pos : v7 0 = 0 := by
  have h := sturmian_zero_eq_false (by linarith [sanity_α7_pos.1])
    (by linarith [sanity_α7_pos.2])
  simp [v7, colour, h, countFalse_zero, y'7]

theorem sanity_v7_neg : v7 0 ≠ 5 := by rw [sanity_v7_pos]; decide

theorem sanity_v9_pos : v9 0 = 2 := by
  have h := sturmian_zero_eq_false (by linarith [sanity_α9_pos.1])
    (by linarith [sanity_α9_pos.2])
  simp [v9, colour, h, countFalse_zero, y'9]

theorem sanity_v9_neg : v9 0 ≠ 0 := by rw [sanity_v9_pos]; decide

theorem sanity_v10_pos : v10 0 = 5 := by
  have h := sturmian_zero_eq_false (by linarith [sanity_α10_pos.1]) sanity_α10_pos.2
  simp [v10, colour, h, countFalse_zero, y'10]

theorem sanity_v10_neg : v10 0 ≠ 0 := by rw [sanity_v10_pos]; decide

/-! ## Hypothesis-satisfiability witnesses and binder-inhabitation checks -/

theorem critExp_ge_7_nonvacuous : ∃ (w : ℕ → Fin 7) (_ : IsBalanced w), True :=
  ⟨constZero 7, sanity_IsBalanced_pos 7, trivial⟩

theorem critExp_ge_9_nonvacuous : ∃ (w : ℕ → Fin 9) (_ : IsBalanced w), True :=
  ⟨constZero 9, sanity_IsBalanced_pos 9, trivial⟩

theorem critExp_ge_10_nonvacuous : ∃ (w : ℕ → Fin 10) (_ : IsBalanced w), True :=
  ⟨constZero 10, sanity_IsBalanced_pos 10, trivial⟩

theorem sSup_minPeriodExponentSet_eq_critExp_nonvacuous :
    ∃ (d : ℕ) (_ : ℕ → Fin d), True :=
  ⟨1, constZero 1, trivial⟩

/-! The kernel unfolds `IsBalanced v` to `∀ a L i j, …` and
`UsesAllLetters v` to `∀ a, …`, so these statements have binders too. Their
binder types are inhabited, so the universal statements are not vacuous. -/

theorem v7_isBalanced_nonvacuous : ∃ (_ : Fin 7) (_ : ℕ) (_ : ℕ) (_ : ℕ), True :=
  ⟨0, 0, 0, 0, trivial⟩

theorem v9_isBalanced_nonvacuous : ∃ (_ : Fin 9) (_ : ℕ) (_ : ℕ) (_ : ℕ), True :=
  ⟨0, 0, 0, 0, trivial⟩

theorem v10_isBalanced_nonvacuous :
    ∃ (_ : Fin 10) (_ : ℕ) (_ : ℕ) (_ : ℕ), True :=
  ⟨0, 0, 0, 0, trivial⟩

theorem v7_usesAllLetters_nonvacuous : ∃ (_ : Fin 7), True := ⟨0, trivial⟩

theorem v9_usesAllLetters_nonvacuous : ∃ (_ : Fin 9), True := ⟨0, trivial⟩

theorem v10_usesAllLetters_nonvacuous : ∃ (_ : Fin 10), True := ⟨0, trivial⟩

end BalancedRepetitionThresholdChallenge
