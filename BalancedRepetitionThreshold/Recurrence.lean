/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BalancedRepetitionThreshold.Main

import Mathlib.Tactic.Common
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Relation.Symm
import Mathlib.Tactic.Ring

/-!
# Aperiodicity and Uniform Recurrence of `v7`, `v9`, and `v10` (Proposition 19)

Formalizes Proposition 19 (`prop:recurrence`) 100% unconditionally in pure-kernel Lean 4:
1. Defines `IsEventuallyPeriodic`, `IsRecurrent`, `IsUniformlyRecurrent`, `RTB_recurrent`,
   and `RTB_uniformlyRecurrent`.
2. Proves that any infinite word with finite critical exponent is not eventually periodic
   (`not_isEventuallyPeriodic_of_critExp_le`).
3. Proves via elementary pigeonhole and step-wrapping arithmetic (no topological dynamics)
   that any periodic colouring `colour (sturmian α) y y'` of an irrational Sturmian sequence
   is uniformly recurrent (`isUniformlyRecurrent_colour_sturmian`).
4. Concludes for `d ∈ {7, 9, 10}` that `v_d` is not eventually periodic, is uniformly
   recurrent, and `RTB_recurrent d = RTB d` and `RTB_uniformlyRecurrent d = RTB d`
   (`v7_aperiodic_and_recurrence`, `v9_aperiodic_and_recurrence`,
   `v10_aperiodic_and_recurrence`, and combined `prop_recurrence`).
-/

@[expose] public section

namespace BalancedRepetitionThreshold

/-! ## Core Definitions -/

/-- An infinite sequence `w` is eventually periodic if it has a positive period from some
index `N` onward. -/
def IsEventuallyPeriodic {α : Type*} (w : ℕ → α) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → w (n + p) = w n

/-- An infinite sequence `w` is recurrent if every factor occurs again strictly to the right. -/
def IsRecurrent {α : Type*} (w : ℕ → α) : Prop :=
  ∀ i L : ℕ, ∃ j : ℕ, i < j ∧ factor w j L = factor w i L

/-- An infinite sequence `w` is uniformly recurrent if every factor occurs within a bounded
distance `B` of every position `m`. -/
def IsUniformlyRecurrent {α : Type*} (w : ℕ → α) : Prop :=
  ∀ i L : ℕ, ∃ B : ℕ, ∀ m : ℕ, ∃ j : ℕ, m ≤ j ∧ j ≤ m + B ∧ factor w j L = factor w i L

/-- Repetition threshold restricted to recurrent balanced words on `Fin d`. -/
noncomputable def RTB_recurrent (d : ℕ) : EReal :=
  sInf { e : EReal | ∃ w : ℕ → Fin d, IsBalanced w ∧ IsRecurrent w ∧ critExp w = e }

/-- Repetition threshold restricted to uniformly recurrent balanced words on `Fin d`. -/
noncomputable def RTB_uniformlyRecurrent (d : ℕ) : EReal :=
  sInf { e : EReal | ∃ w : ℕ → Fin d, IsBalanced w ∧ IsUniformlyRecurrent w ∧ critExp w = e }

/-- Every uniformly recurrent word is recurrent. -/
theorem isRecurrent_of_isUniformlyRecurrent {α : Type*} {w : ℕ → α}
    (h : IsUniformlyRecurrent w) : IsRecurrent w := by
  intro i L
  obtain ⟨B, hB⟩ := h i L
  obtain ⟨j, hj1, _, hfac⟩ := hB (i + 1)
  exact ⟨j, by omega, hfac⟩

/-! ## Part (a): Finite Critical Exponent Implies Aperiodicity -/

/-- Any word whose critical exponent is bounded above by a real number `B` is not eventually
periodic. -/
theorem not_isEventuallyPeriodic_of_critExp_le {d : ℕ} {w : ℕ → Fin d} {B : ℝ}
    (hE : critExp w ≤ (B : EReal)) : ¬ IsEventuallyPeriodic w := by
  rintro ⟨N, p, hp, hper⟩
  obtain ⟨k, hk⟩ := exists_nat_gt B
  let L : ℕ := (k + 1) * p
  have hhas : HasPeriod w N L p := by
    refine ⟨hp, ?_, ?_⟩
    · dsimp only [L]; nlinarith
    · intro j _
      have h1 : N ≤ N + j := by omega
      exact (hper (N + j) h1).symm
  have hmem : (((L : ℝ) / (p : ℝ) : ℝ) : EReal) ∈ exponentSet w := ⟨N, L, p, hhas, rfl⟩
  have hle : (((L : ℝ) / (p : ℝ) : ℝ) : EReal) ≤ (B : EReal) :=
    le_trans (le_sSup hmem) hE
  rw [EReal.coe_le_coe_iff] at hle
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hdiv : (L : ℝ) / (p : ℝ) = (k : ℝ) + 1 := by
    dsimp only [L]
    push_cast
    field_simp
  linarith

/-! ## Part (b): Elementary Bounded-Gap Irrational Rotation & Uniform Recurrence -/

private lemma fract_add_of_lt_one {x y : ℝ} (h : Int.fract x + Int.fract y < 1) :
    Int.fract (x + y) = Int.fract x + Int.fract y := by
  rw [Int.fract_eq_iff]
  refine ⟨by linarith [Int.fract_nonneg x, Int.fract_nonneg y], h, ⟨⌊x⌋ + ⌊y⌋, ?_⟩⟩
  have hx := Int.floor_add_fract x
  have hy := Int.floor_add_fract y
  push_cast
  linarith

private lemma fract_add_of_ge_one {x y : ℝ} (h : 1 ≤ Int.fract x + Int.fract y) :
    Int.fract (x + y) = Int.fract x + Int.fract y - 1 := by
  rw [Int.fract_eq_iff]
  refine ⟨by linarith, by linarith [Int.fract_lt_one x, Int.fract_lt_one y], ⟨⌊x⌋ + ⌊y⌋ + 1, ?_⟩⟩
  have hx := Int.floor_add_fract x
  have hy := Int.floor_add_fract y
  push_cast
  linarith

private lemma fract_nat_mul_pos_of_irr {α : ℝ}
    (hα_irr : ∀ {u v : ℤ}, u ≠ 0 → (u : ℝ) * α ≠ (v : ℝ)) {r : ℕ} (hr : 0 < r) :
    0 < Int.fract ((r : ℝ) * α) := by
  have hge := Int.fract_nonneg ((r : ℝ) * α)
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact hlt
  · exfalso
    have hfl := Int.floor_add_fract ((r : ℝ) * α)
    rw [← heq, add_zero] at hfl
    have hneq := hα_irr (u := (r : ℤ)) (v := ⌊(r : ℝ) * α⌋) (by omega)
    push_cast at hneq
    exact hneq hfl.symm

private lemma exists_small_rotation_step {α δ : ℝ}
    (hα_irr : ∀ {u v : ℤ}, u ≠ 0 → (u : ℝ) * α ≠ (v : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ r : ℕ, 0 < r ∧ (Int.fract ((r : ℝ) * α) < δ ∨ 1 - δ < Int.fract ((r : ℝ) * α)) := by
  let M : ℕ := Nat.ceil (1 / δ) + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMlt : 1 / (M : ℝ) < δ := by
    have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have h2 : 1 / δ < (M : ℝ) := by
      dsimp only [M]; push_cast; linarith
    rw [div_lt_iff₀ hMpos]
    rw [div_lt_iff₀ hδ0] at h2
    linarith
  let f : Fin (M + 1) → Fin M := fun k =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((k.val : ℝ) * α)), by
      have h1 : (M : ℝ) * Int.fract ((k.val : ℝ) * α) < (M : ℝ) := by
        nlinarith [Int.fract_lt_one ((k.val : ℝ) * α)]
      exact (Nat.floor_lt (by positivity)).mpr h1⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hclose : ∀ x y : Fin (M + 1), x.val < y.val → f x = f y →
      ∃ r : ℕ, 0 < r ∧ (Int.fract ((r : ℝ) * α) < δ ∨ 1 - δ < Int.fract ((r : ℝ) * α)) := by
    intro x y hxy hfxy
    have hfl_eq : Nat.floor ((M : ℝ) * Int.fract ((x.val : ℝ) * α)) =
        Nat.floor ((M : ℝ) * Int.fract ((y.val : ℝ) * α)) := by
      exact congrArg Fin.val hfxy
    have hx_lo : (Nat.floor ((M : ℝ) * Int.fract ((x.val : ℝ) * α)) : ℝ) ≤
        (M : ℝ) * Int.fract ((x.val : ℝ) * α) := Nat.floor_le (by positivity)
    have hx_hi : (M : ℝ) * Int.fract ((x.val : ℝ) * α) <
        (Nat.floor ((M : ℝ) * Int.fract ((x.val : ℝ) * α)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hy_lo : (Nat.floor ((M : ℝ) * Int.fract ((y.val : ℝ) * α)) : ℝ) ≤
        (M : ℝ) * Int.fract ((y.val : ℝ) * α) := Nat.floor_le (by positivity)
    have hy_hi : (M : ℝ) * Int.fract ((y.val : ℝ) * α) <
        (Nat.floor ((M : ℝ) * Int.fract ((y.val : ℝ) * α)) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hfl_eq] at hx_lo hx_hi
    have hdiff_lt : Int.fract ((y.val : ℝ) * α) - Int.fract ((x.val : ℝ) * α) < δ := by
      have : (M : ℝ) * (Int.fract ((y.val : ℝ) * α) - Int.fract ((x.val : ℝ) * α)) < 1 := by linarith
      have : Int.fract ((y.val : ℝ) * α) - Int.fract ((x.val : ℝ) * α) < 1 / (M : ℝ) := by
        rw [lt_div_iff₀ hMpos]; linarith
      linarith
    have hdiff_gt : -δ < Int.fract ((y.val : ℝ) * α) - Int.fract ((x.val : ℝ) * α) := by
      have : (M : ℝ) * (Int.fract ((x.val : ℝ) * α) - Int.fract ((y.val : ℝ) * α)) < 1 := by linarith
      have : Int.fract ((x.val : ℝ) * α) - Int.fract ((y.val : ℝ) * α) < 1 / (M : ℝ) := by
        rw [lt_div_iff₀ hMpos]; linarith
      linarith
    let r : ℕ := y.val - x.val
    refine ⟨r, by omega, ?_⟩
    have hr_eq : (r : ℝ) * α = (y.val : ℝ) * α - (x.val : ℝ) * α := by
      have hcast : (r : ℝ) = (y.val : ℝ) - (x.val : ℝ) := by
        dsimp only [r]; rw [Nat.cast_sub (le_of_lt hxy)]
      rw [hcast]; ring
    have hfx := Int.floor_add_fract ((x.val : ℝ) * α)
    have hfy := Int.floor_add_fract ((y.val : ℝ) * α)
    by_cases hle : Int.fract ((x.val : ℝ) * α) ≤ Int.fract ((y.val : ℝ) * α)
    · left
      have hfr : Int.fract ((r : ℝ) * α) =
          Int.fract ((y.val : ℝ) * α) - Int.fract ((x.val : ℝ) * α) := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, ⟨⌊(y.val : ℝ) * α⌋ - ⌊(x.val : ℝ) * α⌋, ?_⟩⟩
        push_cast; linarith
      linarith
    · right
      have hfr : Int.fract ((r : ℝ) * α) =
          1 + Int.fract ((y.val : ℝ) * α) - Int.fract ((x.val : ℝ) * α) := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, ⟨⌊(y.val : ℝ) * α⌋ - ⌊(x.val : ℝ) * α⌋ - 1, ?_⟩⟩
        push_cast; linarith
      linarith
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · exact hclose a b hlt hfab
  · exact hclose b a hgt hfab.symm

private lemma exists_syndetic_small_fract {α δ : ℝ}
    (hα_irr : ∀ {u v : ℤ}, u ≠ 0 → (u : ℝ) * α ≠ (v : ℝ))
    (hδ0 : 0 < δ) :
    ∃ B : ℕ, ∀ m : ℕ, ∃ t : ℕ, m ≤ t ∧ t ≤ m + B ∧ Int.fract ((t : ℝ) * α) < δ := by
  let δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ0 (by norm_num)
  have hδ'1 : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'le : δ' ≤ δ := min_le_left _ _
  obtain ⟨r, hr_pos, hstep⟩ := exists_small_rotation_step hα_irr hδ'0 hδ'1
  rcases hstep with hsmall | hlarge
  · let ε : ℝ := Int.fract ((r : ℝ) * α)
    have hε0 : 0 < ε := fract_nat_mul_pos_of_irr hα_irr hr_pos
    let K : ℕ := Nat.ceil (1 / ε) + 1
    have hKε : 1 < (K : ℝ) * ε := by
      have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have h2 : 1 / ε < (K : ℝ) := by dsimp only [K]; push_cast; linarith
      rw [div_lt_iff₀ hε0] at h2
      linarith
    refine ⟨K * r, fun m => ?_⟩
    by_cases hex : ∃ k < K, 1 ≤ Int.fract (((m + k * r : ℕ) : ℝ) * α) + ε
    · obtain ⟨k, hk, hwrap⟩ := hex
      refine ⟨m + (k + 1) * r, by omega, ?_, ?_⟩
      · have : (k + 1) * r ≤ K * r := Nat.mul_le_mul_right r (by omega)
        omega
      · have hcast : ((m + (k + 1) * r : ℕ) : ℝ) * α =
            ((m + k * r : ℕ) : ℝ) * α + (r : ℝ) * α := by push_cast; ring
        rw [hcast, fract_add_of_ge_one hwrap]
        have hlt1 := Int.fract_lt_one (((m + k * r : ℕ) : ℝ) * α)
        linarith
    · exfalso
      push_neg at hex
      have hind : ∀ k ≤ K, Int.fract (((m + k * r : ℕ) : ℝ) * α) =
          Int.fract ((m : ℝ) * α) + (k : ℝ) * ε := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hcast : ((m + (k + 1) * r : ℕ) : ℝ) * α =
              ((m + k * r : ℕ) : ℝ) * α + (r : ℝ) * α := by push_cast; ring
          rw [hcast, fract_add_of_lt_one (hex k (by omega)), ih (by omega)]
          push_cast; ring
      have hK_eq := hind K (le_refl K)
      have hlt1 := Int.fract_lt_one (((m + K * r : ℕ) : ℝ) * α)
      have hge0 := Int.fract_nonneg ((m : ℝ) * α)
      linarith
  · let ε : ℝ := 1 - Int.fract ((r : ℝ) * α)
    have hε0 : 0 < ε := by linarith [Int.fract_lt_one ((r : ℝ) * α)]
    have hε_lt : ε < δ' := by dsimp only [ε]; linarith
    let K : ℕ := Nat.ceil (1 / ε) + 1
    have hKε : 1 < (K : ℝ) * ε := by
      have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have h2 : 1 / ε < (K : ℝ) := by dsimp only [K]; push_cast; linarith
      rw [div_lt_iff₀ hε0] at h2
      linarith
    refine ⟨K * r, fun m => ?_⟩
    by_cases hex : ∃ k < K, Int.fract (((m + k * r : ℕ) : ℝ) * α) < ε
    · obtain ⟨k, hk, hlt⟩ := hex
      refine ⟨m + k * r, by omega, ?_, by linarith⟩
      have : k * r ≤ K * r := Nat.mul_le_mul_right r (by omega)
      omega
    · exfalso
      push_neg at hex
      have hind : ∀ k ≤ K, Int.fract (((m + k * r : ℕ) : ℝ) * α) =
          Int.fract ((m : ℝ) * α) - (k : ℝ) * ε := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hcast : ((m + (k + 1) * r : ℕ) : ℝ) * α =
              ((m + k * r : ℕ) : ℝ) * α + (r : ℝ) * α := by push_cast; ring
          have hge1 : 1 ≤ Int.fract (((m + k * r : ℕ) : ℝ) * α) + Int.fract ((r : ℝ) * α) := by
            have := hex k (by omega)
            dsimp only [ε] at this
            linarith
          rw [hcast, fract_add_of_ge_one hge1, ih (by omega)]
          dsimp only [ε]; push_cast; ring
      have hK_eq := hind K (le_refl K)
      have hge0 := Int.fract_nonneg (((m + K * r : ℕ) : ℝ) * α)
      have hlt1 := Int.fract_lt_one ((m : ℝ) * α)
      linarith

/-- Any periodic colouring `colour (sturmian α) y y'` of an irrational Sturmian sequence
(`0 < α < 1`, common period `q > 0`) is uniformly recurrent. -/
theorem isUniformlyRecurrent_colour_sturmian {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hα_irr : ∀ {u v : ℤ}, u ≠ 0 → (u : ℝ) * α ≠ (v : ℝ))
    {y y' : ℕ → Fin d} {q : ℕ} (hq : 0 < q)
    (hy : ∀ k : ℕ, y (k + q) = y k) (hy' : ∀ k : ℕ, y' (k + q) = y' k) :
    IsUniformlyRecurrent (colour (sturmian α) y y') := by
  have hy_mod : ∀ a b : ℕ, a % q = b % q → y a = y b := by
    have hmul : ∀ n r : ℕ, y (r + q * n) = y r := by
      intro n r
      induction n with
      | zero => simp
      | succ n ih =>
        have : r + q * (n + 1) = (r + q * n) + q := by ring
        rw [this, hy, ih]
    intro a b hab
    have ha := (Nat.mod_add_div a q).symm
    have hb := (Nat.mod_add_div b q).symm
    rw [ha, hb, hmul, hmul, hab]
  have hy'_mod : ∀ a b : ℕ, a % q = b % q → y' a = y' b := by
    have hmul : ∀ n r : ℕ, y' (r + q * n) = y' r := by
      intro n r
      induction n with
      | zero => simp
      | succ n ih =>
        have : r + q * (n + 1) = (r + q * n) + q := by ring
        rw [this, hy', ih]
    intro a b hab
    have ha := (Nat.mod_add_div a q).symm
    have hb := (Nat.mod_add_div b q).symm
    rw [ha, hb, hmul, hmul, hab]
  intro i L
  let S : Finset ℕ := Finset.range (L + 1)
  have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let gap : ℕ → ℝ := fun k => 1 - Int.fract (((i + k + 1 : ℕ) : ℝ) * α)
  let η : ℝ := S.inf' hSne gap
  have hη_pos : 0 < η := by
    rw [Finset.lt_inf'_iff]
    intro k _
    dsimp only [gap]
    linarith [Int.fract_lt_one (((i + k + 1 : ℕ) : ℝ) * α)]
  have hη_le : ∀ k ≤ L, η ≤ 1 - Int.fract (((i + k + 1 : ℕ) : ℝ) * α) := by
    intro k hk
    exact Finset.inf'_le gap (Finset.mem_range.mpr (by omega))
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨B0, hB0⟩ := exists_syndetic_small_fract hα_irr (div_pos hη_pos hqR)
  refine ⟨i + q + B0 * q, fun m => ?_⟩
  by_cases hmi : m ≤ i
  · exact ⟨i, hmi, by omega, rfl⟩
  · let m0 : ℕ := (m - i + q - 1) / q
    obtain ⟨t, ht1, ht2, hfract⟩ := hB0 m0
    let s : ℕ := t * q
    let j : ℕ := i + s
    have hm_le_j : m ≤ j := by
      dsimp only [j, s, m0]
      have h1 : m - i ≤ ((m - i + q - 1) / q) * q := by
        have hdiv := Nat.div_add_mod (m - i + q - 1) q
        have hmod := Nat.mod_lt (m - i + q - 1) hq
        rw [Nat.mul_comm] at hdiv
        omega
      have h2 : ((m - i + q - 1) / q) * q ≤ t * q := Nat.mul_le_mul_right q ht1
      omega
    have hj_le : j ≤ m + (i + q + B0 * q) := by
      dsimp only [j, s, m0]
      have h1 : ((m - i + q - 1) / q) * q ≤ m - i + q - 1 := Nat.div_mul_le_self _ _
      have h2 : t * q ≤ (m0 + B0) * q := Nat.mul_le_mul_right q ht2
      dsimp only [m0] at h2
      rw [Nat.add_mul] at h2
      omega
    refine ⟨j, hm_le_j, hj_le, ?_⟩
    -- Show factor w j L = factor w i L entrywise
    have hKnonneg : (0 : ℤ) ≤ ⌊(t : ℝ) * α⌋ :=
      Int.floor_nonneg.mpr (by positivity)
    let K : ℤ := (q : ℤ) * ⌊(t : ℝ) * α⌋
    let eps : ℝ := (q : ℝ) * Int.fract ((t : ℝ) * α)
    have heps0 : 0 ≤ eps := by dsimp only [eps]; positivity
    have heps_lt : eps < η := by
      dsimp only [eps]
      rw [lt_div_iff₀ hqR] at hfract
      linarith
    have hsα : (s : ℝ) * α = (K : ℝ) + eps := by
      dsimp only [s, K, eps]
      have hfl := Int.floor_add_fract ((t : ℝ) * α)
      push_cast
      nlinarith
    have hfloor_shift : ∀ k ≤ L,
        ⌊((j + k + 1 : ℕ) : ℝ) * α⌋ = ⌊((i + k + 1 : ℕ) : ℝ) * α⌋ + K := by
      intro k hk
      have harg : ((j + k + 1 : ℕ) : ℝ) * α =
          (((⌊((i + k + 1 : ℕ) : ℝ) * α⌋ + K : ℤ) : ℝ)) +
            (Int.fract (((i + k + 1 : ℕ) : ℝ) * α) + eps) := by
        have hjcast : ((j + k + 1 : ℕ) : ℝ) * α = ((i + k + 1 : ℕ) : ℝ) * α + (s : ℝ) * α := by
          dsimp only [j]; push_cast; ring
        have hfl := Int.floor_add_fract (((i + k + 1 : ℕ) : ℝ) * α)
        rw [hjcast, hsα]
        push_cast at hfl ⊢
        linarith
      rw [harg, Int.floor_intCast_add]
      have hfr0 : 0 ≤ Int.fract (((i + k + 1 : ℕ) : ℝ) * α) + eps := by
        linarith [Int.fract_nonneg (((i + k + 1 : ℕ) : ℝ) * α)]
      have hfr1 : Int.fract (((i + k + 1 : ℕ) : ℝ) * α) + eps < 1 := by
        linarith [hη_le k hk]
      have hfl0 : ⌊Int.fract (((i + k + 1 : ℕ) : ℝ) * α) + eps⌋ = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨hfr0, hfr1⟩
      omega
    apply List.ext_getElem
    · simp [factor]
    · intro k hk1 hk2
      rw [length_factor] at hk1
      simp only [factor, List.getElem_map, List.getElem_range]
      have hsturm : sturmian α (j + k) = sturmian α (i + k) := by
        unfold sturmian
        have h1 := hfloor_shift k (by omega)
        have h2 := hfloor_shift (k + 1) (by omega)
        have hja : j + k + 2 = j + (k + 1) + 1 := by omega
        have hia : i + k + 2 = i + (k + 1) + 1 := by omega
        rw [hja, hia, h1, h2, add_sub_add_right_eq_sub]
      have hct_eq : (countTrue (sturmian α) (j + k) : ℤ) =
          (countTrue (sturmian α) (i + k) : ℤ) + K := by
        rw [sturmian_countTrue_eq_floor hα0 hα1 (j + k),
            sturmian_countTrue_eq_floor hα0 hα1 (i + k),
            hfloor_shift k (by omega)]
      have hKnat : K = ((q * ⌊(t : ℝ) * α⌋.toNat : ℕ) : ℤ) := by
        dsimp only [K]
        have hto : (⌊(t : ℝ) * α⌋.toNat : ℤ) = ⌊(t : ℝ) * α⌋ := Int.toNat_of_nonneg hKnonneg
        push_cast [hto]
        rfl
      have hct_nat : countTrue (sturmian α) (j + k) =
          countTrue (sturmian α) (i + k) + q * ⌊(t : ℝ) * α⌋.toNat := by
        omega
      have hcf_nat : countFalse (sturmian α) (j + k) + q * ⌊(t : ℝ) * α⌋.toNat =
          countFalse (sturmian α) (i + k) + t * q := by
        have h1 := countTrue_add_countFalse (sturmian α) (j + k)
        have h2 := countTrue_add_countFalse (sturmian α) (i + k)
        have hjk : j + k = i + k + t * q := by dsimp only [j, s]; omega
        omega
      have hct_mod : countTrue (sturmian α) (j + k) % q = countTrue (sturmian α) (i + k) % q := by
        rw [hct_nat, Nat.add_mul_mod_self_left]
      have hcf_mod : countFalse (sturmian α) (j + k) % q = countFalse (sturmian α) (i + k) % q := by
        have h1 := congrArg (· % q) hcf_nat
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_right] at h1
        exact h1
      unfold colour
      rw [hsturm]
      cases sturmian α (i + k)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hy'_mod _ _ hcf_mod
      · simp only [↓reduceIte]
        exact hy_mod _ _ hct_mod

/-! ## Part (c): Instantiation for `v7`, `v9`, and `v10` (Proposition 19) -/

private lemma rtb_recurrent_and_ur_eq {d : ℕ} {w : ℕ → Fin d} {B : EReal}
    (hRTB : RTB d = B) (hbal : IsBalanced w) (hur : IsUniformlyRecurrent w)
    (hE : critExp w = B) :
    RTB_recurrent d = RTB d ∧ RTB_uniformlyRecurrent d = RTB d := by
  have hrec : IsRecurrent w := isRecurrent_of_isUniformlyRecurrent hur
  have h1 : RTB d ≤ RTB_recurrent d := by
    apply le_sInf
    rintro e ⟨u, hbu, _, rfl⟩
    exact sInf_le ⟨u, hbu, rfl⟩
  have h2 : RTB_recurrent d ≤ RTB_uniformlyRecurrent d := by
    apply le_sInf
    rintro e ⟨u, hbu, huru, rfl⟩
    exact sInf_le ⟨u, hbu, isRecurrent_of_isUniformlyRecurrent huru, rfl⟩
  have h3 : RTB_uniformlyRecurrent d ≤ RTB d := by
    rw [hRTB]
    exact le_trans (sInf_le ⟨w, hbal, hur, rfl⟩) (le_of_eq hE)
  exact ⟨le_antisymm (le_trans h2 h3) h1, le_antisymm h3 (le_trans h1 h2)⟩

/-- **Proposition 19 for `d = 7`**: `v7` is not eventually periodic and is uniformly recurrent;
the recurrent and uniformly recurrent balanced thresholds equal `RTB(7)`. -/
theorem v7_aperiodic_and_recurrence :
    ¬ IsEventuallyPeriodic v7 ∧
    IsUniformlyRecurrent v7 ∧
    RTB_recurrent 7 = RTB 7 ∧
    RTB_uniformlyRecurrent 7 = RTB 7 := by
  have hnotper : ¬ IsEventuallyPeriodic v7 :=
    not_isEventuallyPeriodic_of_critExp_le v7_critExp_le
  have hy : ∀ k : ℕ, y7 (k + 12) = y7 k := by
    intro k; unfold y7; congr 1
    have : (k + 12) % 2 = k % 2 := by omega
    rw [this]
  have hy' : ∀ k : ℕ, y'7 (k + 12) = y'7 k := by
    intro k; unfold y'7; congr 1
    rw [Nat.add_mod_right]
  have hur : IsUniformlyRecurrent v7 :=
    isUniformlyRecurrent_colour_sturmian α7_pos α7_lt_one α7_irrational (q := 12) (by omega) hy hy'
  have heqs := rtb_recurrent_and_ur_eq rtb_7_eq v7_isBalanced hur v7_critExp_eq.1
  exact ⟨hnotper, hur, heqs.1, heqs.2⟩

/-- **Proposition 19 for `d = 9`**: `v9` is not eventually periodic and is uniformly recurrent;
the recurrent and uniformly recurrent balanced thresholds equal `RTB(9)`. -/
theorem v9_aperiodic_and_recurrence :
    ¬ IsEventuallyPeriodic v9 ∧
    IsUniformlyRecurrent v9 ∧
    RTB_recurrent 9 = RTB 9 ∧
    RTB_uniformlyRecurrent 9 = RTB 9 := by
  have hnotper : ¬ IsEventuallyPeriodic v9 :=
    not_isEventuallyPeriodic_of_critExp_le v9_critExp_le
  have hy : ∀ k : ℕ, y9 (k + 24) = y9 k := by
    intro k; unfold y9; congr 1
    have : (k + 24) % 2 = k % 2 := by omega
    rw [this]
  have hy' : ∀ k : ℕ, y'9 (k + 24) = y'9 k := by
    intro k; unfold y'9; congr 1
    rw [Nat.add_mod_right]
  have hur : IsUniformlyRecurrent v9 :=
    isUniformlyRecurrent_colour_sturmian α9_pos α9_lt_one α9_irrational (q := 24) (by omega) hy hy'
  have heqs := rtb_recurrent_and_ur_eq rtb_9_eq v9_isBalanced hur v9_critExp_eq.1
  exact ⟨hnotper, hur, heqs.1, heqs.2⟩

/-- **Proposition 19 for `d = 10`**: `v10` is not eventually periodic and is uniformly recurrent;
the recurrent and uniformly recurrent balanced thresholds equal `RTB(10)`. -/
theorem v10_aperiodic_and_recurrence :
    ¬ IsEventuallyPeriodic v10 ∧
    IsUniformlyRecurrent v10 ∧
    RTB_recurrent 10 = RTB 10 ∧
    RTB_uniformlyRecurrent 10 = RTB 10 := by
  have hnotper : ¬ IsEventuallyPeriodic v10 :=
    not_isEventuallyPeriodic_of_critExp_le v10_critExp_le
  have hy : ∀ k : ℕ, y10 (k + 5) = y10 k := by
    intro k; unfold y10; congr 1
    rw [Nat.add_mod_right]
  have hy' : ∀ k : ℕ, y'10 (k + 5) = y'10 k := by
    intro k; unfold y'10; congr 1
    rw [Nat.add_mod_right]
  have hur : IsUniformlyRecurrent v10 :=
    isUniformlyRecurrent_colour_sturmian α10_pos α10_lt_one α10_irrational (q := 5) (by omega) hy hy'
  have heqs := rtb_recurrent_and_ur_eq rtb_10_eq v10_isBalanced hur v10_critExp_eq.1
  exact ⟨hnotper, hur, heqs.1, heqs.2⟩

/-- **Combined Proposition 19 (`prop_recurrence`)**:
For each `d ∈ {7, 9, 10}`, `v_d` is not eventually periodic and is uniformly recurrent,
so the infima of `critExp` over recurrent balanced words and over uniformly recurrent
balanced words both equal `RTB d`. -/
theorem prop_recurrence :
    (¬ IsEventuallyPeriodic v7 ∧ IsUniformlyRecurrent v7 ∧
      RTB_recurrent 7 = RTB 7 ∧ RTB_uniformlyRecurrent 7 = RTB 7) ∧
    (¬ IsEventuallyPeriodic v9 ∧ IsUniformlyRecurrent v9 ∧
      RTB_recurrent 9 = RTB 9 ∧ RTB_uniformlyRecurrent 9 = RTB 9) ∧
    (¬ IsEventuallyPeriodic v10 ∧ IsUniformlyRecurrent v10 ∧
      RTB_recurrent 10 = RTB 10 ∧ RTB_uniformlyRecurrent 10 = RTB 10) :=
  ⟨v7_aperiodic_and_recurrence, v9_aperiodic_and_recurrence, v10_aperiodic_and_recurrence⟩

end BalancedRepetitionThreshold
