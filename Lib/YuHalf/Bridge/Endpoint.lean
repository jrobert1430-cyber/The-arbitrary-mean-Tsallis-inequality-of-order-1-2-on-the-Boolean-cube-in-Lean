/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Lib.YuHalf.Spec
import Lib.QStab.Spec
import Lib.QStab.Fourier.Basic

/-!
# `YuHalf.Bridge.Endpoint`: Stage H0 (`|ρ| = 1`) and High-Correlation Boolean Contract (`9/10 ≤ ρ < 1`)

This file proves:
1. Definitional equalities connecting standalone `YuHalf.Spec` to `QStab.Spec` / `QStab` (all `rfl` on
   `Fin N → Bool`).
2. **Stage H0 (`yuHalfEndpointOne : YuHalf.Spec.YuHalfEndpointOne`)** with zero `sorry`: for every `N ≥ 0`,
   balanced bounded `f`, and `|ρ| = 1`, `0 ≤ deficit ρ f` and `deficit ρ f = 0 ↔ IsBoolean f`.
3. Reductions from the single positive-correlation Boolean contract `HighRhoBooleanPosContract`
   (`9/10 ≤ ρ < 1`) to the high-correlation Boolean headlines (`H1a` and `H1b`).
   (`nine_tenths_lt_R_old`, `highRhoBounded*_of_pos`, and `full*_of_pos` are omitted here because
   `Lib.QStab.Stage2.Assembly` is not ported into `strong_grh`.)
-/

namespace YuHalf.Bridge

open YuHalf.Spec

/-! ## Definitional Bridges `YuHalf.Spec` ↔ `QStab.Spec` -/

theorem expect_eq_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect f = QStab.Spec.expect f := rfl

theorem isBalanced_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBalanced f ↔ QStab.Spec.IsBalanced f := Iff.rfl

theorem isBoolean_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBoolean f ↔ QStab.IsBoolean f := Iff.rfl

theorem isBounded_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ QStab.Spec.IsBounded f := Iff.rfl

theorem isBounded_iff_qstab_internal {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ QStab.IsBounded f := Iff.rfl

theorem isDictator_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsDictator f ↔ QStab.Spec.IsDictator f := Iff.rfl

theorem noiseOp_eq_qstab {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    noiseOp ρ f = QStab.Spec.noiseOp ρ f := rfl

theorem D_eq_qstab (t : ℝ) : D t = QStab.Spec.D t := rfl

theorem deficit_eq_qstab {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    deficit ρ f = QStab.Spec.deficit ρ f := rfl

theorem isBounded_of_isBoolean {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsBoolean f) :
    IsBounded f := by
  intro x
  rcases hf x with h | h <;> rw [h] <;> norm_num

private theorem E_D_T_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (ρ : ℝ) :
    QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) =
      QStab.E (fun x => QStab.Spec.D (QStab.T |ρ| f x)) := by
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    have hT : ∀ x, QStab.T ρ f x = QStab.T (-ρ) f (fun i => !x i) := by
      intro x
      have := QStab.T_neg (-ρ) f x
      rwa [neg_neg] at this
    simp_rw [hT]
    exact QStab.E_comp_not (fun y => QStab.Spec.D (QStab.T (-ρ) f y))

/-- Sign symmetry of the half-order deficit: `deficit ρ f = deficit |ρ| f` for all `ρ ∈ ℝ`. -/
theorem deficit_abs {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    deficit ρ f = deficit |ρ| f := by
  rw [deficit, deficit, abs_abs, expect_eq_qstab, expect_eq_qstab,
    QStab.spec_expect_eq, QStab.spec_expect_eq]
  congr 1
  simp_rw [D_eq_qstab, noiseOp_eq_qstab, QStab.spec_noiseOp_eq]
  exact E_D_T_abs f ρ

/-! ## Inlined Elementary `D` and Dictator Helpers (from `YuHalf.SpecSanity`) -/

private theorem one_le_D (t : ℝ) : 1 ≤ D t := by
  unfold D
  calc (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ ≤ Real.sqrt (1 + Real.sqrt (1 - t ^ 2)) :=
        Real.sqrt_le_sqrt (by linarith [Real.sqrt_nonneg (1 - t ^ 2)])

private theorem D_gt_one {t : ℝ} (ht : |t| < 1) : 1 < D t := by
  have ht' := abs_lt.mp ht
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  have hsq : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr hpos
  unfold D
  rw [Real.lt_sqrt (by norm_num)]
  linarith

private theorem D_eq_one_iff {t : ℝ} (ht : |t| ≤ 1) : D t = 1 ↔ (t = 1 ∨ t = -1) := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    have hlt : |t| < 1 := lt_of_le_of_ne ht (fun habs => by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | h2
      · exact hne.1 h1
      · exact hne.2 h2)
    exact (D_gt_one hlt).ne' h
  · rintro (rfl | rfl) <;> norm_num [D]

private theorem deficit_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsDictator f)
    {ρ : ℝ} (_hρ : |ρ| ≤ 1) : deficit ρ f = 0 := by
  rw [deficit_eq_qstab, QStab.Spec.deficit, QStab.spec_expect_eq]
  simp_rw [QStab.spec_noiseOp_eq]
  have hfQ : QStab.IsDictator f := (QStab.spec_isDictator_iff f).mp ((isDictator_iff_qstab f).mp hf)
  have key : ∀ x, QStab.Spec.D (QStab.T ρ f x) = QStab.Spec.D |ρ| := by
    intro x
    obtain ⟨i, hi | hi⟩ := hfQ
    · have hfe : f = fun y => QStab.sgn (y i) := funext hi
      rw [hfe, QStab.T_sgn]
      unfold QStab.Spec.D
      congr 2
      rw [sq_abs]
      cases x i <;> simp [QStab.sgn] <;> ring
    · have hfe : f = fun y => (-1) * QStab.sgn (y i) := funext fun y => by rw [hi]; ring
      rw [hfe, QStab.T_smul, QStab.T_sgn]
      unfold QStab.Spec.D
      congr 2
      rw [sq_abs]
      cases x i <;> simp [QStab.sgn] <;> ring
  simp_rw [key]
  rw [QStab.E_const, sub_self]

/-! ## Stage H0: Endpoint Characterization (`|ρ| = 1`) -/

/-- At `ρ = 1`, `noiseOp 1 f = f`. -/
theorem noiseOp_one {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp 1 f x = f x := by
  unfold noiseOp noiseKernel
  rw [Finset.sum_eq_single x]
  · have hk1 : (∏ i : Fin N, if x i = x i then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2) = 1 := by
      apply Finset.prod_eq_one
      intro i _; simp
    rw [hk1, one_mul]
  · intro y _ hyx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      apply hyx
      funext j
      exact (not_not.mp (not_exists.mp h j)).symm
    have hk0 : (∏ j : Fin N, if x j = y j then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
    rw [hk0, zero_mul]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- **Stage H0 (`YuHalfEndpointOne`):** At `|ρ| = 1`, every balanced bounded `f : {-1,1}^N → [-1,1]`
satisfies `0 ≤ deficit ρ f`, with `deficit ρ f = 0 ↔ IsBoolean f`. -/
theorem yuHalfEndpointOne : YuHalfEndpointOne := by
  intro N f ρ _hbal hbd hρ1
  rw [deficit_abs, hρ1]
  have hD1 : D |(1 : ℝ)| = 1 := by norm_num [D]
  have hcard : ∑ _x : Fin N → Bool, (1 : ℝ) = 2 ^ N := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hdef : deficit 1 f = (∑ x : Fin N → Bool, (D (f x) - 1)) / 2 ^ N := by
    unfold deficit expect
    rw [hD1]
    simp_rw [noiseOp_one, Finset.sum_sub_distrib, hcard]
    field_simp
  rw [hdef]
  have hpt_nn : ∀ x : Fin N → Bool, 0 ≤ D (f x) - 1 := fun x => by
    linarith [one_le_D (f x)]
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => hpt_nn x) h2N.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left h2N.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hpt_nn x)]
  simp only [Finset.mem_univ, true_implies, sub_eq_zero]
  exact ⟨fun h x => (D_eq_one_iff (hbd x)).mp (h x),
    fun h x => (D_eq_one_iff (hbd x)).mpr (h x)⟩

/-! ## Core Positive-Correlation Boolean Contract (`9/10 ≤ ρ < 1`) and Headline Combinators -/

/-- Single core analytical contract proved by the Geometric-Mean / Cauchy–Schwarz duality modules:
for every `N ≥ 0`, balanced Boolean `f`, and `ρ ∈ [9/10, 1)`, `0 ≤ deficit ρ f`, and equality holds
only for dictators. -/
def HighRhoBooleanPosContract : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 9 / 10 ≤ ρ → ρ < 1 →
      0 ≤ deficit ρ f ∧ (deficit ρ f = 0 → IsDictator f)

/-- Reduction to **H1a (`YuHalfHighRhoBoolean`)**. -/
theorem highRhoBoolean_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfHighRhoBoolean := by
  intro N f ρ hbal hB h90 h1
  rcases h1.lt_or_eq with hlt | heq
  · rw [deficit_abs]
    exact (hGM N f |ρ| hbal hB h90 hlt).1
  · exact (yuHalfEndpointOne N f ρ hbal (isBounded_of_isBoolean hB) heq).1

/-- Reduction to **H1b (`YuHalfHighRhoBooleanEq`)**. -/
theorem highRhoBooleanEq_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfHighRhoBooleanEq := by
  intro N f ρ hbal hB h90 hlt
  refine ⟨fun hdef => ?_, fun hd => deficit_dictator hd hlt.le⟩
  rw [deficit_abs] at hdef
  exact (hGM N f |ρ| hbal hB h90 hlt).2 hdef

end YuHalf.Bridge
