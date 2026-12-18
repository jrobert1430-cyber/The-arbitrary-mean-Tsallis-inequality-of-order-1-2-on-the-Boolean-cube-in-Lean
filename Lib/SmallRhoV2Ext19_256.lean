/-
  Independent Extension Slab for Conjecture 3.9 (`MflConj39.Conj39At n ρ`)
  on the radius interval `1/16 ≤ |ρ| ≤ 19/256`.

  Design:
  - Kept completely independent of `SmallRhoV2{Core,Moments,Zone1,Zone2,Zone3}.lean`
    so the existing `|ρ| ≤ 1/16` proof stays untouched.
  - Composes with `SmallRhoV2Core.conj39At_smallRhoV2` (`0 < |ρ| ≤ 1/16`)
    to cover `|ρ| ≤ 19/256`.
-/

import Lib.Conj39Statement
import Lib.SmallRhoV2Core

namespace SmallRhoV2Ext19_256

open QStab SmallRhoV2Core

/-! ## 1. Foundational Lemma: Exact Signed-Cubic Algebraic Identity (`u ≤ 0`) -/

/-- Exact pointwise polynomial identity for `t = √(1 - u)`:
    `128 * (u/2 + u^2/8 + u^3/16 + 5*u^4/128 - (1 - √(1-u))) = (t-1)^5 * (5*t^3 + 25*t^2 + 47*t + 35)`. -/
theorem one_sub_sqrt_quartic_poly_id {u : ℝ} (hu : u ≤ 1) :
    let t := Real.sqrt (1 - u)
    128 * (u / 2 + u ^ 2 / 8 + u ^ 3 / 16 + 5 * u ^ 4 / 128 - (1 - t)) =
      (t - 1) ^ 5 * (5 * t ^ 3 + 25 * t ^ 2 + 47 * t + 35) := by
  intro t
  have ht_sq : t ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hu_eq : u = 1 - t ^ 2 := by linarith
  rw [hu_eq]
  ring

/-- For `u ≤ 0`, `t = √(1 - u) ≥ 1`, so the signed cubic and quartic terms are retained:
    `1 - √(1 - u) ≤ u / 2 + u^2 / 8 + u^3 / 16 + 5 * u^4 / 128`. -/
theorem one_sub_sqrt_le_quartic_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    1 - Real.sqrt (1 - u) ≤ u / 2 + u ^ 2 / 8 + u ^ 3 / 16 + 5 * u ^ 4 / 128 := by
  set t := Real.sqrt (1 - u)
  have ht_ge : (1 : ℝ) ≤ t := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 - u) := Real.sqrt_le_sqrt (by linarith)
  have hid := one_sub_sqrt_quartic_poly_id (u := u) (by linarith)
  have hfac1 : 0 ≤ (t - 1) ^ 5 := pow_nonneg (by linarith) 5
  have hfac2 : 0 ≤ 5 * t ^ 3 + 25 * t ^ 2 + 47 * t + 35 := by positivity
  have hprod : 0 ≤ (t - 1) ^ 5 * (5 * t ^ 3 + 25 * t ^ 2 + 47 * t + 35) :=
    mul_nonneg hfac1 hfac2
  dsimp only at hid
  linarith

/-! ## 2. Foundational Lemma: Empty Zone 3a Collar for `ρ ≥ 1/16` -/

/-- For `1/16 ≤ ρ` and `29/64 ≤ c ≤ 1/2`, the Zone 3a collar `(29/64, 1/2 - 12*ρ^2)` is empty,
    and `|2*c - 1| ≤ min (3/32) (24 * ρ^2)` holds uniformly across Zone 3. -/
theorem zone3_collar_empty_of_ge_one_sixteenth {ρ c : ℝ}
    (hρ : (1 / 16 : ℝ) ≤ ρ) (hc0 : 29 / 64 ≤ c) (hc1 : c ≤ 1 / 2) :
    1 / 2 - 12 * ρ ^ 2 ≤ c ∧ |2 * c - 1| ≤ 3 / 32 ∧ |2 * c - 1| ≤ 24 * ρ ^ 2 := by
  have hρ2 : (1 / 256 : ℝ) ≤ ρ ^ 2 := by nlinarith
  have hcollar : 1 / 2 - 12 * ρ ^ 2 ≤ 29 / 64 := by linarith
  have hle_c : 1 / 2 - 12 * ρ ^ 2 ≤ c := le_trans hcollar hc0
  have habs_eq : |2 * c - 1| = 1 - 2 * c := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have h332 : |2 * c - 1| ≤ 3 / 32 := by rw [habs_eq]; linarith
  have h24r2 : |2 * c - 1| ≤ 24 * ρ ^ 2 := by
    rw [habs_eq]
    linarith
  exact ⟨hle_c, h332, h24r2⟩

/-! ## 3. Blueprint / Interface for Composing `[0, 1/16]` + `[1/16, 19/256]` -/

/-- Composition blueprint: once the independent slab `1/16 ≤ ρ ≤ 19/256` proves `Conj39At n ρ`,
    combining it with `SmallRhoV2Core.conj39At_smallRhoV2` (`0 < |ρ| ≤ 1/16`) and
    `MflConj39.conj39At_zero` (`ρ = 0`) covers all `|ρ| ≤ 19/256`. -/
theorem conj39At_le_19_256_of_slab
    (hslab : ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 1 / 16 ≤ r → r ≤ 19 / 256 → MflConj39.Conj39At n r)
    {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : |ρ| ≤ 19 / 256) :
    MflConj39.Conj39At n ρ := by
  rcases eq_or_lt_of_le (abs_nonneg ρ) with h0 | hpos
  · have hρ0 : ρ = 0 := abs_eq_zero.mp h0.symm
    subst hρ0
    exact MflConj39.conj39At_zero n
  · rcases le_or_gt |ρ| (1 / 16) with hlo | hhi
    · exact SmallRhoV2Core.conj39At_smallRhoV2 hn hpos hlo
    · have habs_slab : MflConj39.Conj39At n |ρ| := hslab n hn |ρ| hhi.le hρ
      rcases le_or_gt 0 ρ with hnn | hneg
      · rwa [abs_of_nonneg hnn] at habs_slab
      · rw [abs_of_neg hneg] at habs_slab
        exact (MflConj39.conj39At_neg_iff n ρ).mp habs_slab

end SmallRhoV2Ext19_256
