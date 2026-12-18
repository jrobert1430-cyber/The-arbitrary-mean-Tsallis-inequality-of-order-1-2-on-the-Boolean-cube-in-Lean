/-
  Milestone 1b-3a: Unified Small-Rho v2 Core Theorem (`SmallRhoV2Core`)
  for ALL `1 ≤ n` and `0 < |ρ| ≤ 1/16`:
    - Zone 1 (`0 < c ≤ 533/10000`)
    - Zone 2a (`533/10000 ≤ c ≤ 35/100`)
    - Zone 2b (`35/100 ≤ c ≤ 29/64`)
    - Zone 3a Collar (`29/64 ≤ c < 1/2 - 12 ρ^2`)
    - Zone 3b Dictator (`a = 1`)
    - Zone 3c Near-Dictator (`9/10 < a < 1`, `|μ| ≤ 24 ρ^2`)
    - Zone 3d Bulk (`a ≤ 9/10`, `|μ| ≤ 24 ρ^2`)
  plus `c ↔ 1 - c` symmetry and `ρ ↔ -ρ` symmetry, yielding `MflConj39.Conj39At n ρ`.
-/

import Lib.Conj39Statement
import Lib.Conj39QStabBridge
import Lib.SmallRhoV2Zone1
import Lib.SmallRhoV2Zone2
import Lib.SmallRhoV2Zone3
import Lib.SmallRhoV2Moments

namespace SmallRhoV2Core

open QStab SmallRhoV2HC SmallRhoV2FKN SmallRhoV2Bellman
open SmallRhoV2Zone1 SmallRhoV2Zone2 SmallRhoV2Zone3 SmallRhoV2Moments
open MflConj39 MflConj39Bridge

/-! ## 1. Elementary Normalization & Helper Lemmas -/

private lemma T_zeroOne_eq_half_signed {n : ℕ} (ρ : ℝ) (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    T ρ g x = (1 + T ρ (fun y => 2 * g y - 1) x) / 2 := by
  have hfun : g = fun y => (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (2 * g y - 1) := by
    funext y; ring
  conv_lhs => rw [hfun, T_add, T_smul, T_smul, T_const]
  ring

private lemma T_zeroOne_bounds {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (x : Fin n → Bool) :
    0 ≤ T ρ g x ∧ T ρ g x ≤ 1 := by
  have hf : IsBoolean (fun y => 2 * g y - 1) := isBoolean_two_mul_sub_one hg
  have hfb : IsBounded (fun y => 2 * g y - 1) := fun y => by
    rcases hf y with h | h <;> simp [h]
  have hT := abs_le.mp (abs_T_le_one hρ hfb x)
  rw [T_zeroOne_eq_half_signed]
  exact ⟨by linarith, by linarith⟩

private lemma E_T_sub_E_zero {n : ℕ} (ρ : ℝ) (h : (Fin n → Bool) → ℝ) :
    E (fun x => T ρ h x - E h) = 0 := by
  have hfun : (fun x => T ρ h x - E h) = fun x => T ρ h x + (-E h) * 1 := by
    funext x; ring
  rw [hfun, E_add, E_smul, E_const, E_T]
  ring

private lemma s1_eq_D_sub_one_of_zeroOne {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    SmallRhoV2Zone2.s1 c = Spec.D (2 * c - 1) - 1 := by
  have hμ : |2 * c - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := s1_eq_D_sub_one hμ
  have heq1 : (1 + (2 * c - 1)) / 2 = c := by ring
  have heq2 : (1 - (2 * c - 1)) / 2 = 1 - c := by ring
  rw [heq1, heq2] at h
  exact h

private lemma s1_diff_eq_D_diff {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) :
    let c := E g
    let f := fun y => 2 * g y - 1
    SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
      Spec.D (E f) - E (fun x => Spec.D (T ρ f x)) := by
  intro c f
  have hc0 : 0 ≤ c := by
    dsimp [c]
    rw [← E_const (ι := Fin n) 0]
    exact E_mono fun x => (isUnitInterval_of_isZeroOne hg x).1
  have hc1 : c ≤ 1 := by
    dsimp [c]
    rw [← E_const (ι := Fin n) 1]
    exact E_mono fun x => (isUnitInterval_of_isZeroOne hg x).2
  have hEf : E f = 2 * c - 1 := by
    have hfun : f = fun y => 2 * g y + (-1) * 1 := by funext y; dsimp [f]; ring
    rw [hfun, E_add, E_smul, E_const]
    dsimp [c]; ring
  have hT_eq : ∀ x, SmallRhoV2Zone2.s1 (T ρ g x) = Spec.D (T ρ f x) - 1 := by
    intro x
    have hTb := T_zeroOne_bounds hρ hg x
    have hD := s1_eq_D_sub_one_of_zeroOne hTb.1 hTb.2
    have h2 : 2 * T ρ g x - 1 = T ρ f x := by
      rw [T_zeroOne_eq_half_signed]; dsimp [f]; ring
    rwa [h2] at hD
  have hE_s1 : E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
      E (fun x => Spec.D (T ρ f x)) - 1 := by
    have hfun : (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
        fun x => Spec.D (T ρ f x) + (-1 : ℝ) * 1 := by
      funext x; rw [hT_eq x]; ring
    rw [hfun, E_add, E_smul, E_const]; ring
  rw [s1_eq_D_sub_one_of_zeroOne hc0 hc1, hEf, hE_s1]
  ring

private lemma rhs_eq_sqrt2_sub_D {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) =
      Real.sqrt 2 - Spec.D ρ := by
  rw [D_eq_add_sqrt hρ]
  ring

/-! ## 2. Zone 1 (`0 < c ≤ 533/10000`) -/

private lemma sqrt_one_sub_taylor_ub {c u : ℝ} (hc1 : c < 1) (hu1 : u ≤ 1) :
    Real.sqrt (1 - c) - Real.sqrt (1 - u) - (u - c) / (2 * Real.sqrt (1 - c)) ≤
      (u - c) ^ 2 / (2 * (1 - c) ^ ((3 : ℝ) / 2)) := by
  have homc_pos : 0 < 1 - c := sub_pos.mpr hc1
  have homu_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  set r := Real.sqrt (1 - c)
  set s := Real.sqrt (1 - u)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr homc_pos
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - c := Real.sq_sqrt homc_pos.le
  have hs2 : s ^ 2 = 1 - u := Real.sq_sqrt homu_nn
  have huc : u - c = r ^ 2 - s ^ 2 := by linarith
  have hlhs : r - s - (u - c) / (2 * r) = (r - s) ^ 2 / (2 * r) := by
    rw [huc]
    field_simp [hr_pos.ne']
    ring
  have hsq_le : (r - s) ^ 2 ≤ (u - c) ^ 2 / (1 - c) := by
    have hrs_pos : 0 < r + s := by linarith
    have heq : (r - s) ^ 2 * (r + s) ^ 2 = (u - c) ^ 2 := by
      rw [huc]; ring
    have hden : 1 - c ≤ (r + s) ^ 2 := by
      nlinarith [sq_nonneg s, mul_nonneg hr_pos.le hs_nn]
    rw [le_div_iff₀ homc_pos]
    calc (r - s) ^ 2 * (1 - c) ≤ (r - s) ^ 2 * (r + s) ^ 2 :=
          mul_le_mul_of_nonneg_left hden (sq_nonneg _)
      _ = (u - c) ^ 2 := heq
  have hrpow : (1 - c) ^ ((3 : ℝ) / 2) = (1 - c) * r := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add homc_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hlhs, hrpow]
  calc (r - s) ^ 2 / (2 * r)
      ≤ ((u - c) ^ 2 / (1 - c)) / (2 * r) :=
        div_le_div_of_nonneg_right hsq_le (by positivity)
    _ = (u - c) ^ 2 / (2 * ((1 - c) * r)) := by rw [div_div]; ring

private theorem zone1_core {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 0 < E g) (hc1 : E g ≤ 533 / 10000) :
    SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set c := E g
  have hc_lt1 : c < 1 := by linarith
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrhc := borell_rhc_sqrt_deficit hρ0 hρ1 hg hc0
  have hv1 := E_T_sub_E_sq_le_v1 hrho_abs hg
  set v1 := ρ ^ 2 * ((1 - ρ ^ 2) * (psiAlg c) ^ 2 + ρ ^ 2 * c * (1 - c))
  have hpt : ∀ x, Real.sqrt (1 - c) - Real.sqrt (1 - T ρ g x) -
      (T ρ g x - c) / (2 * Real.sqrt (1 - c)) ≤
      (T ρ g x - c) ^ 2 / (2 * (1 - c) ^ ((3 : ℝ) / 2)) := by
    intro x
    exact sqrt_one_sub_taylor_ub hc_lt1 (T_zeroOne_bounds hrho_abs hg x).2
  have hE_pt := E_mono hpt
  have hEZ : E (fun x => T ρ g x - c) = 0 := E_T_sub_E_zero ρ g
  have hE_lhs : E (fun x => Real.sqrt (1 - c) - Real.sqrt (1 - T ρ g x) -
      (T ρ g x - c) / (2 * Real.sqrt (1 - c))) =
      Real.sqrt (1 - c) - E (fun x => Real.sqrt (1 - T ρ g x)) := by
    have hfun : (fun x => Real.sqrt (1 - c) - Real.sqrt (1 - T ρ g x) -
        (T ρ g x - c) / (2 * Real.sqrt (1 - c))) =
        fun x => Real.sqrt (1 - c) + (-1 : ℝ) * Real.sqrt (1 - T ρ g x) +
          (-(1 / (2 * Real.sqrt (1 - c)))) * (T ρ g x - c) := by
      funext x; ring
    rw [hfun, E_add, E_add, E_const, E_smul, E_smul, hEZ]
    ring
  have hE_rhs : E (fun x => (T ρ g x - c) ^ 2 / (2 * (1 - c) ^ ((3 : ℝ) / 2))) =
      E (fun x => (T ρ g x - c) ^ 2) / (2 * (1 - c) ^ ((3 : ℝ) / 2)) := by
    have hfun : (fun x => (T ρ g x - c) ^ 2 / (2 * (1 - c) ^ ((3 : ℝ) / 2))) =
        fun x => (1 / (2 * (1 - c) ^ ((3 : ℝ) / 2))) * (T ρ g x - c) ^ 2 := by
      funext x; ring
    rw [hfun, E_smul]; ring
  rw [hE_lhs, hE_rhs] at hE_pt
  have hden_pos : 0 < 2 * (1 - c) ^ ((3 : ℝ) / 2) := by
    have : 0 < 1 - c := sub_pos.mpr hc_lt1
    positivity
  have homc_le : Real.sqrt (1 - c) - E (fun x => Real.sqrt (1 - T ρ g x)) ≤
      v1 / (2 * (1 - c) ^ ((3 : ℝ) / 2)) :=
    le_trans hE_pt (div_le_div_of_nonneg_right hv1 hden_pos.le)
  have hs1_split : SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
      (Real.sqrt c - E (fun x => Real.sqrt (T ρ g x))) +
        (Real.sqrt (1 - c) - E (fun x => Real.sqrt (1 - T ρ g x))) := by
    have hfun : (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
        fun x => Real.sqrt (T ρ g x) + Real.sqrt (1 - T ρ g x) + (-1 : ℝ) * 1 := by
      funext x; unfold SmallRhoV2Zone2.s1; ring
    rw [hfun, E_add, E_add, E_smul, E_const]
    unfold SmallRhoV2Zone2.s1
    ring
  have hclose := zone1_scalar_closure hρ0 hρ1 hc0 hc1
  dsimp only at hclose
  linarith

/-! ## 3. Zone 2a (`533/10000 ≤ c ≤ 35/100`) & Zone 2b (`35/100 ≤ c ≤ 29/64`) -/

private lemma abs_pow3_split (z : ℝ) :
    max (-z) 0 ^ 3 + max z 0 ^ 3 = |z| ^ 3 := by
  rcases le_total z 0 with hz | hz
  · rw [max_eq_left (by linarith), max_eq_right hz, abs_of_nonpos hz]; ring
  · rw [max_eq_right (by linarith), max_eq_left hz, abs_of_nonneg hz]; ring

private lemma pow4_split (z : ℝ) :
    max (-z) 0 ^ 4 + max z 0 ^ 4 = z ^ 4 := by
  rcases le_total z 0 with hz | hz
  · rw [max_eq_left (by linarith), max_eq_right hz]; ring
  · rw [max_eq_right (by linarith), max_eq_left hz]; ring

private theorem zone2a_core {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100) :
    SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set c := E g
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc_pos : 0 < c := by linarith
  have hc_le_half : c ≤ 1 / 2 := by linarith
  have hc_le_omc : c ≤ 1 - c := by linarith
  set Z : (Fin n → Bool) → ℝ := fun x => T ρ g x - c
  set Zn : (Fin n → Bool) → ℝ := fun x => max (-Z x) 0
  set Zp : (Fin n → Bool) → ℝ := fun x => max (Z x) 0
  have hpt : ∀ x, SmallRhoV2Zone2.s1 c - SmallRhoV2Zone2.s1 (T ρ g x) + s1Deriv c * Z x ≤
      zone2A2 c * Z x ^ 2 +
      (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) * Zn x ^ 3 + (1 - c) ^ (-(5 : ℝ) / 2) * Zp x ^ 3) +
      (5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) * Zn x ^ 4 + (1 - c) ^ (-(7 : ℝ) / 2) * Zp x ^ 4) +
      (7 / 256 : ℝ) * (c ^ (-(9 : ℝ) / 2) * Zn x ^ 5 + (1 - c) ^ (-(9 : ℝ) / 2) * Zp x ^ 5) +
      (1 / 40 : ℝ) * (c ^ (-(11 : ℝ) / 2) * Zn x ^ 6 + (1 - c) ^ (-(11 : ℝ) / 2) * Zp x ^ 6) +
      (283 / 1280 : ℝ) * (c ^ (-(15 : ℝ) / 2) * Zn x ^ 8 + (1 - c) ^ (-(15 : ℝ) / 2) * Zp x ^ 8) := by
    intro x
    have hTb := T_zeroOne_bounds hrho_abs hg x
    have hZ_eq : c + Z x = T ρ g x := by dsimp [Z]; ring
    have hm := zone2a_s1_majorant hc_pos hc_le_half (Z := Z x) (by dsimp [Z]; linarith) (by dsimp [Z]; linarith)
    dsimp only at hm
    rw [hZ_eq] at hm
    dsimp only [Zn, Zp]
    linarith
  have hE_pt := E_mono hpt
  have hEZ : E Z = 0 := E_T_sub_E_zero ρ g
  have hE_lhs : E (fun x => SmallRhoV2Zone2.s1 c - SmallRhoV2Zone2.s1 (T ρ g x) + s1Deriv c * Z x) =
      SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) := by
    have hfun : (fun x => SmallRhoV2Zone2.s1 c - SmallRhoV2Zone2.s1 (T ρ g x) + s1Deriv c * Z x) =
        fun x => SmallRhoV2Zone2.s1 c + (-1 : ℝ) * SmallRhoV2Zone2.s1 (T ρ g x) + s1Deriv c * Z x := by
      funext x; ring
    rw [hfun, E_add, E_add, E_const, E_smul, E_smul, hEZ]
    ring
  rw [hE_lhs] at hE_pt
  -- Distribute `E` over the RHS using `E_add` and `E_smul`
  simp only [E_add, E_smul] at hE_pt
  have hV1 := E_Z_sq_le_zone2V1 hρ0 hρ1 hg
  have hM3 := E_abs_Z_cube_le_zone2M3 hρ0 hρ1 hg hc0 (by linarith)
  have hM4 := E_Z_pow4_le_zone2M4 hρ0 hρ1 hg hc0 (by linarith)
  have hm3n := E_Zn_pow3_le_zone2m3Half hρ0 hρ1 hg hc0 hc1
  have hm4n := E_Zn_pow4_le_zone2m4Half hρ0 hρ1 hg hc0 hc1
  have hm5n := E_Zn_pow5_le_zone2m5Half hρ0 hρ1 hg hc0 hc1
  have hm5p := E_Zp_pow5_le_zone2m5Half hρ0 hρ1 hg hc0 hc1
  have hm6n := E_Zn_pow6_le_zone2m6Half hρ0 hρ1 hg hc0 hc1
  have hm6p := E_Zp_pow6_le_zone2m6Half hρ0 hρ1 hg hc0 hc1
  have hm8n := E_Zn_pow8_le_zone2m8Neg hρ0 hρ1 hg hc0 hc1
  have hm8p := E_Zp_pow8_le_zone2m8Pos hρ0 hρ1 hg hc0 hc1
  have h3_split : E (fun x => Zn x ^ 3) + E (fun x => Zp x ^ 3) = E (fun x => |Z x| ^ 3) := by
    rw [← E_add]
    congr 1; funext x; exact abs_pow3_split (Z x)
  have h4_split : E (fun x => Zn x ^ 4) + E (fun x => Zp x ^ 4) = E (fun x => Z x ^ 4) := by
    rw [← E_add]
    congr 1; funext x; exact pow4_split (Z x)
  have hc5_diff_nn : 0 ≤ c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hc_pos hc_le_omc (by norm_num))
  have hc7_diff_nn : 0 ≤ c ^ (-(7 : ℝ) / 2) - (1 - c) ^ (-(7 : ℝ) / 2) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hc_pos hc_le_omc (by norm_num))
  have h1c_pos : 0 < 1 - c := by linarith
  have hA2_nn : 0 ≤ zone2A2 c := by
    unfold zone2A2
    exact mul_nonneg (by norm_num) (add_nonneg (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg h1c_pos.le _))
  have ht2_le : zone2A2 c * E (fun x => Z x ^ 2) ≤ zone2A2 c * zone2V1 ρ c :=
    mul_le_mul_of_nonneg_left hV1 hA2_nn
  have ht3_le : (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) * E (fun x => Zn x ^ 3) +
      (1 - c) ^ (-(5 : ℝ) / 2) * E (fun x => Zp x ^ 3)) ≤
      (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) * zone2m3Half ρ c +
      (1 / 16 : ℝ) * (1 - c) ^ (-(5 : ℝ) / 2) * zone2M3 ρ c := by
    have heq : (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) * E (fun x => Zn x ^ 3) +
        (1 - c) ^ (-(5 : ℝ) / 2) * E (fun x => Zp x ^ 3)) =
        (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) * E (fun x => Zn x ^ 3) +
        (1 / 16 : ℝ) * (1 - c) ^ (-(5 : ℝ) / 2) * (E (fun x => Zn x ^ 3) + E (fun x => Zp x ^ 3)) := by
      ring
    rw [heq, h3_split]
    change E (fun x => Zn x ^ 3) ≤ zone2m3Half ρ c at hm3n
    change E (fun x => |Z x| ^ 3) ≤ zone2M3 ρ c at hM3
    have h1 := mul_le_mul_of_nonneg_left hm3n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) hc5_diff_nn)
    have h2 := mul_le_mul_of_nonneg_left hM3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) (Real.rpow_nonneg h1c_pos.le (-(5 : ℝ) / 2)))
    linarith only [h1, h2]
  have ht4_le : (5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) * E (fun x => Zn x ^ 4) +
      (1 - c) ^ (-(7 : ℝ) / 2) * E (fun x => Zp x ^ 4)) ≤
      (5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) - (1 - c) ^ (-(7 : ℝ) / 2)) * zone2m4Half ρ c +
      (5 / 128 : ℝ) * (1 - c) ^ (-(7 : ℝ) / 2) * zone2M4 ρ c := by
    have heq : (5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) * E (fun x => Zn x ^ 4) +
        (1 - c) ^ (-(7 : ℝ) / 2) * E (fun x => Zp x ^ 4)) =
        (5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) - (1 - c) ^ (-(7 : ℝ) / 2)) * E (fun x => Zn x ^ 4) +
        (5 / 128 : ℝ) * (1 - c) ^ (-(7 : ℝ) / 2) * (E (fun x => Zn x ^ 4) + E (fun x => Zp x ^ 4)) := by
      ring
    rw [heq, h4_split]
    change E (fun x => Zn x ^ 4) ≤ zone2m4Half ρ c at hm4n
    change E (fun x => Z x ^ 4) ≤ zone2M4 ρ c at hM4
    have h1 := mul_le_mul_of_nonneg_left hm4n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 128) hc7_diff_nn)
    have h2 := mul_le_mul_of_nonneg_left hM4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 128) (Real.rpow_nonneg h1c_pos.le (-(7 : ℝ) / 2)))
    linarith only [h1, h2]
  have ht5_le : (7 / 256 : ℝ) * (c ^ (-(9 : ℝ) / 2) * E (fun x => Zn x ^ 5) +
      (1 - c) ^ (-(9 : ℝ) / 2) * E (fun x => Zp x ^ 5)) ≤
      (7 / 256 : ℝ) * (c ^ (-(9 : ℝ) / 2) + (1 - c) ^ (-(9 : ℝ) / 2)) * zone2m5Half ρ c := by
    have h1 := mul_le_mul_of_nonneg_left hm5n (Real.rpow_nonneg hc_pos.le (-(9 : ℝ) / 2))
    have h2 := mul_le_mul_of_nonneg_left hm5p (Real.rpow_nonneg h1c_pos.le (-(9 : ℝ) / 2))
    linarith only [h1, h2]
  have ht6_le : (1 / 40 : ℝ) * (c ^ (-(11 : ℝ) / 2) * E (fun x => Zn x ^ 6) +
      (1 - c) ^ (-(11 : ℝ) / 2) * E (fun x => Zp x ^ 6)) ≤
      (1 / 40 : ℝ) * (c ^ (-(11 : ℝ) / 2) + (1 - c) ^ (-(11 : ℝ) / 2)) * zone2m6Half ρ c := by
    have h1 := mul_le_mul_of_nonneg_left hm6n (Real.rpow_nonneg hc_pos.le (-(11 : ℝ) / 2))
    have h2 := mul_le_mul_of_nonneg_left hm6p (Real.rpow_nonneg h1c_pos.le (-(11 : ℝ) / 2))
    linarith only [h1, h2]
  have ht8_le : (283 / 1280 : ℝ) * (c ^ (-(15 : ℝ) / 2) * E (fun x => Zn x ^ 8) +
      (1 - c) ^ (-(15 : ℝ) / 2) * E (fun x => Zp x ^ 8)) ≤
      (283 / 1280 : ℝ) * (c ^ (-(15 : ℝ) / 2) * zone2m8Neg ρ c +
        (1 - c) ^ (-(15 : ℝ) / 2) * zone2m8Pos ρ c) := by
    have h1 := mul_le_mul_of_nonneg_left hm8n (Real.rpow_nonneg hc_pos.le (-(15 : ℝ) / 2))
    have h2 := mul_le_mul_of_nonneg_left hm8p (Real.rpow_nonneg h1c_pos.le (-(15 : ℝ) / 2))
    linarith only [h1, h2]
  have hclose := zone2a_scalar_closure hρ0 hρ1 hc0 hc1
  dsimp only at hclose
  linarith only [hE_pt, ht2_le, ht3_le, ht4_le, ht5_le, ht6_le, ht8_le, hclose]

private lemma zone2B4_nonneg {c : ℝ} (hc0 : 35 / 100 ≤ c) (hc1 : c ≤ 1 / 2) :
    0 ≤ zone2B4 c := by
  have hc_pos : 0 < c := by linarith
  have homc_pos : 0 < 1 - c := by linarith
  have hc_le_omc : c ≤ 1 - c := by linarith
  set sc := Real.sqrt c
  set s1c := Real.sqrt (1 - c)
  have hsc_pos : 0 < sc := Real.sqrt_pos.mpr hc_pos
  have hs1c_pos : 0 < s1c := Real.sqrt_pos.mpr homc_pos
  have hsc_sq : sc ^ 2 = c := Real.sq_sqrt hc_pos.le
  have hs1c_sq : s1c ^ 2 = 1 - c := Real.sq_sqrt homc_pos.le
  have hsc_le_s1c : sc ≤ s1c := Real.sqrt_le_sqrt hc_le_omc
  have hA2_eq : zone2A2 c = 1 / (8 * c * sc) + 1 / (8 * (1 - c) * s1c) := by
    unfold zone2A2
    have ha : c ^ (-(3 : ℝ) / 2) = 1 / (c * sc) := by
      rw [show -(3 : ℝ) / 2 = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hc_pos.le,
        Real.rpow_add hc_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    have hb : (1 - c) ^ (-(3 : ℝ) / 2) = 1 / ((1 - c) * s1c) := by
      rw [show -(3 : ℝ) / 2 = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg homc_pos.le,
        Real.rpow_add homc_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    rw [ha, hb]; field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
  have hB3_eq : zone2B3 c = 1 / (16 * c ^ 2 * sc) - 1 / (16 * (1 - c) ^ 2 * s1c) := by
    unfold zone2B3
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hc_pos hc_le_omc (by norm_num)))]
    have ha : c ^ (-(5 : ℝ) / 2) = 1 / (c ^ 2 * sc) := by
      rw [show -(5 : ℝ) / 2 = -((2 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hc_pos.le,
        Real.rpow_add hc_pos, ← Real.sqrt_eq_rpow, show (2 : ℝ) = (2 : ℕ) by norm_num,
        Real.rpow_natCast, one_div]
    have hb : (1 - c) ^ (-(5 : ℝ) / 2) = 1 / ((1 - c) ^ 2 * s1c) := by
      rw [show -(5 : ℝ) / 2 = -((2 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg homc_pos.le,
        Real.rpow_add homc_pos, ← Real.sqrt_eq_rpow, show (2 : ℝ) = (2 : ℕ) by norm_num,
        Real.rpow_natCast, one_div]
    rw [ha, hb]; field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
  have hden_pos : 0 < 16 * c ^ 4 * (1 - c) ^ 2 * sc * s1c := by positivity
  have hid : (16 * c ^ 4 * (1 - c) ^ 2 * sc * s1c) * zone2B4 c =
      (1 - c) ^ 2 * (8 * sc * (1 - s1c) ^ 2) +
        c * (5 * (1 - c) ^ 2 * s1c - c * (2 - 3 * c) * sc) := by
    unfold zone2B4 SmallRhoV2Zone2.s1 s1Deriv
    rw [hA2_eq, hB3_eq, show Real.sqrt c = sc from rfl, show Real.sqrt (1 - c) = s1c from rfl]
    field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
    ring_nf
    simp only [hsc_sq, hs1c_sq]
    ring
  have ht1 : 0 ≤ (1 - c) ^ 2 * (8 * sc * (1 - s1c) ^ 2) := by positivity
  have ht2 : c * (2 - 3 * c) ≤ 5 * (1 - c) ^ 2 := by nlinarith
  have ht3 : c * (2 - 3 * c) * sc ≤ 5 * (1 - c) ^ 2 * s1c := by
    calc c * (2 - 3 * c) * sc ≤ 5 * (1 - c) ^ 2 * sc :=
          mul_le_mul_of_nonneg_right ht2 hsc_pos.le
      _ ≤ 5 * (1 - c) ^ 2 * s1c :=
          mul_le_mul_of_nonneg_left hsc_le_s1c (by positivity)
  have hprod_nn : 0 ≤ (16 * c ^ 4 * (1 - c) ^ 2 * sc * s1c) * zone2B4 c := by
    rw [hid]
    exact add_nonneg ht1 (mul_nonneg hc_pos.le (sub_nonneg.mpr ht3))
  exact nonneg_of_mul_nonneg_right hprod_nn hden_pos

private theorem zone2b_core {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 35 / 100 ≤ E g) (hc1 : E g ≤ 29 / 64) :
    SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set c := E g
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  set Z : (Fin n → Bool) → ℝ := fun x => T ρ g x - c
  have hpt : ∀ x, SmallRhoV2Zone2.s1 c - SmallRhoV2Zone2.s1 (T ρ g x) + s1Deriv c * Z x -
      zone2A2 c * Z x ^ 2 ≤ zone2B3 c * |Z x| ^ 3 + zone2B4 c * Z x ^ 4 := by
    intro x
    have hTb := T_zeroOne_bounds hrho_abs hg x
    have hZ_eq : c + Z x = T ρ g x := by dsimp [Z]; ring
    have hm := zone2b_quartic_majorant hc0 (by linarith : c ≤ 1 / 2) (Z := Z x)
      (by dsimp [Z]; linarith) (by dsimp [Z]; linarith)
    rwa [hZ_eq] at hm
  have hE_pt := E_mono hpt
  have hEZ : E Z = 0 := E_T_sub_E_zero ρ g
  have hE_lhs : E (fun x => SmallRhoV2Zone2.s1 c - SmallRhoV2Zone2.s1 (T ρ g x) +
      s1Deriv c * Z x - zone2A2 c * Z x ^ 2) =
      SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) -
        zone2A2 c * E (fun x => Z x ^ 2) := by
    have hfun : (fun x => SmallRhoV2Zone2.s1 c - SmallRhoV2Zone2.s1 (T ρ g x) +
        s1Deriv c * Z x - zone2A2 c * Z x ^ 2) =
        fun x => SmallRhoV2Zone2.s1 c + (-1 : ℝ) * SmallRhoV2Zone2.s1 (T ρ g x) +
          s1Deriv c * Z x + (-zone2A2 c) * Z x ^ 2 := by
      funext x; ring
    rw [hfun, E_add, E_add, E_add, E_const, E_smul, E_smul, E_smul, hEZ]
    ring
  rw [hE_lhs, E_add, E_smul, E_smul] at hE_pt
  have hV1 := E_Z_sq_le_zone2V1 hρ0 hρ1 hg
  have hM3 := E_abs_Z_cube_le_zone2M3 hρ0 hρ1 hg (by linarith) hc1
  have hM4 := E_Z_pow4_le_zone2M4 hρ0 hρ1 hg (by linarith) hc1
  have hc_pos : 0 < c := by linarith
  have h1c_pos : 0 < 1 - c := by linarith
  have hA2_nn : 0 ≤ zone2A2 c := by
    unfold zone2A2
    exact mul_nonneg (by norm_num) (add_nonneg (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg h1c_pos.le _))
  have hB3_nn : 0 ≤ zone2B3 c := by unfold zone2B3; positivity
  have hB4_nn : 0 ≤ zone2B4 c := zone2B4_nonneg hc0 (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hV1 hA2_nn
  have h2 := mul_le_mul_of_nonneg_left hM3 hB3_nn
  have h3 := mul_le_mul_of_nonneg_left hM4 hB4_nn
  have hclose := zone2b_scalar_closure hρ0 hρ1 hc0 hc1
  linarith

/-! ## 4. Zone 3a Collar (`29/64 ≤ c < 1/2 - 12 ρ^2`, `24 ρ^2 < |μ| ≤ 3/32`) -/

private lemma f1Real_le_linear_top {t : ℝ} (ht0 : 0 ≤ t) :
    f1Real t ≤ (3 + t) / 4 := by
  set u := t ^ ((1 : ℝ) / 4)
  have hu0 : 0 ≤ u := Real.rpow_nonneg ht0 _
  have hu4 : u ^ 4 = t := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
    norm_num
  have hpoly : 0 ≤ (1 - u) ^ 2 *
      (15 + 30 * u + 45 * u ^ 2 + 32 * u ^ 3 + 24 * u ^ 4 + 16 * u ^ 5 + 8 * u ^ 6) := by
    positivity
  have hid : 20 * ((3 + u ^ 4) / 4 - ((7 / 5 : ℝ) * u ^ 3 - (2 / 5 : ℝ) * u ^ 8)) =
      (1 - u) ^ 2 *
        (15 + 30 * u + 45 * u ^ 2 + 32 * u ^ 3 + 24 * u ^ 4 + 16 * u ^ 5 + 8 * u ^ 6) := by
    ring
  have hf1 : f1Real t = (7 / 5 : ℝ) * u ^ 3 - (2 / 5 : ℝ) * u ^ 8 := by
    unfold f1Real
    have h34 : t ^ ((3 : ℝ) / 4) = u ^ 3 := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
    have h2 : t ^ 2 = u ^ 8 := by rw [← hu4]; ring
    rw [h34, h2]
  rw [hf1, ← hu4]
  linarith

private lemma psiAlg_sq_collar_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
    (psiAlg c) ^ 2 ≤ (1 / 4 : ℝ) * (1 - (1 - 2 * c) / 2 + (1 - 2 * c) ^ 2 / 16) := by
  have hle1 : psiAlg c ≤ psiAlg1 c := min_le_left _ _
  have hpsi_nn : 0 ≤ psiAlg c := psiAlg_nonneg hc0 (by linarith)
  have hps1_eq : psiAlg1 c = (1 / 2 : ℝ) * f1Real (2 * c) := by
    unfold psiAlg1
    rw [min_eq_left (by linarith)]
  have hf1 : f1Real (2 * c) ≤ 1 - (1 - 2 * c) / 4 := by
    have h := f1Real_le_linear_top (by linarith : 0 ≤ 2 * c)
    linarith
  have hf1_nn : 0 ≤ psiAlg1 c := by
    rw [hps1_eq]
    have := f1Real_nonneg (by linarith : 0 ≤ 2 * c) (by linarith : 2 * c ≤ 1)
    linarith
  have hsq : (psiAlg c) ^ 2 ≤ (psiAlg1 c) ^ 2 := pow_le_pow_left₀ hpsi_nn hle1 2
  have hsq2 : (psiAlg1 c) ^ 2 ≤ ((1 / 2 : ℝ) * (1 - (1 - 2 * c) / 4)) ^ 2 := by
    rw [hps1_eq]
    exact pow_le_pow_left₀ (by rw [← hps1_eq]; exact hf1_nn) (by linarith) 2
  calc (psiAlg c) ^ 2 ≤ ((1 / 2 : ℝ) * (1 - (1 - 2 * c) / 4)) ^ 2 := le_trans hsq hsq2
    _ = (1 / 4 : ℝ) * (1 - (1 - 2 * c) / 2 + (1 - 2 * c) ^ 2 / 16) := by ring

private lemma zone2A2_collar_ub {c : ℝ} (hc0 : 29 / 64 ≤ c) (hc1 : c ≤ 1 / 2) :
    zone2A2 c ≤ (Real.sqrt 2 / 2) * (1 + (3 / 16 : ℝ) * (1 - 2 * c)) := by
  set m := 1 - 2 * c
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ 3 / 32 := by dsimp [m]; linarith
  have hc_pos : 0 < c := by linarith
  have homc_pos : 0 < 1 - c := by linarith
  have hc_eq : c = (1 - m) / 2 := by dsimp [m]; ring
  have homc_eq : 1 - c = (1 + m) / 2 := by dsimp [m]; ring
  have hsc_lo : (1 - m / 2 - m ^ 2 / 7) ≤ Real.sqrt (1 - m) := by
    rw [Real.le_sqrt (by nlinarith) (by linarith)]
    have hrem : 0 ≤ m ^ 2 * (1 / 28 - m / 7 - m ^ 2 / 49) :=
      mul_nonneg (sq_nonneg m) (by nlinarith [sq_nonneg m])
    have hid : (1 - m / 2 - m ^ 2 / 7) ^ 2 = 1 - m - m ^ 2 * (1 / 28 - m / 7 - m ^ 2 / 49) := by ring
    linarith
  have hs1c_lo : (1 + m / 2 - m ^ 2 / 8) ≤ Real.sqrt (1 + m) := by
    rw [Real.le_sqrt (by nlinarith) (by linarith)]
    have hrem : 0 ≤ m ^ 3 * (1 / 8 - m / 64) :=
      mul_nonneg (pow_nonneg hm0 3) (by linarith)
    have hid : (1 + m / 2 - m ^ 2 / 8) ^ 2 = 1 + m - m ^ 3 * (1 / 8 - m / 64) := by ring
    linarith
  have hsum_inv : (1 - m) ^ (-(3 : ℝ) / 2) + (1 + m) ^ (-(3 : ℝ) / 2) ≤
      2 + (3 / 8 : ℝ) * m := by
    have h1mm_pos : 0 < 1 - m := by linarith
    have h1pm_pos : 0 < 1 + m := by linarith
    have ha : (1 - m) ^ (-(3 : ℝ) / 2) = 1 / ((1 - m) * Real.sqrt (1 - m)) := by
      rw [show -(3 : ℝ) / 2 = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg h1mm_pos.le,
        Real.rpow_add h1mm_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    have hb : (1 + m) ^ (-(3 : ℝ) / 2) = 1 / ((1 + m) * Real.sqrt (1 + m)) := by
      rw [show -(3 : ℝ) / 2 = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg h1pm_pos.le,
        Real.rpow_add h1pm_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    have ha_ub : 1 / ((1 - m) * Real.sqrt (1 - m)) ≤ 1 + (3 / 2 : ℝ) * m + (212 / 100 : ℝ) * m ^ 2 := by
      rw [div_le_iff₀ (mul_pos h1mm_pos (Real.sqrt_pos.mpr h1mm_pos))]
      have hmul : (1 - m) * (1 - m / 2 - m ^ 2 / 7) ≤ (1 - m) * Real.sqrt (1 - m) :=
        mul_le_mul_of_nonneg_left hsc_lo h1mm_pos.le
      have hpoly : 1 ≤ (1 + (3 / 2 : ℝ) * m + (212 / 100 : ℝ) * m ^ 2) * ((1 - m) * (1 - m / 2 - m ^ 2 / 7)) := by
        have hquad : 0 ≤ (159 : ℝ) - 1751 * m + 680 * m ^ 2 := by
          have hfac : (159 : ℝ) - 1751 * m + 680 * m ^ 2 =
              ((159 : ℝ) - 1751 * (3 / 32) + 680 * (3 / 32) ^ 2) +
                (3 / 32 - m) * (1751 - 680 * (3 / 32 + m)) := by ring
          have h1 : 0 ≤ (159 : ℝ) - 1751 * (3 / 32) + 680 * (3 / 32) ^ 2 := by norm_num
          have h2 : 0 ≤ (3 / 32 - m) * (1751 - 680 * (3 / 32 + m)) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        have hm3 : 0 ≤ m ^ 3 := pow_nonneg hm0 3
        have hrem : 0 ≤ m ^ 2 * ((159 / 700 : ℝ) - (1751 / 700) * m + (34 / 35) * m ^ 2 + (53 / 175) * m ^ 3) :=
          mul_nonneg (sq_nonneg m) (by linarith)
        have hid : (1 + (3 / 2 : ℝ) * m + (212 / 100 : ℝ) * m ^ 2) * ((1 - m) * (1 - m / 2 - m ^ 2 / 7)) - 1 =
            m ^ 2 * ((159 / 700 : ℝ) - (1751 / 700) * m + (34 / 35) * m ^ 2 + (53 / 175) * m ^ 3) := by ring
        linarith
      have hpos_fac : 0 ≤ 1 + (3 / 2 : ℝ) * m + (212 / 100 : ℝ) * m ^ 2 := by positivity
      exact le_trans hpoly (mul_le_mul_of_nonneg_left hmul hpos_fac)
    have hb_ub : 1 / ((1 + m) * Real.sqrt (1 + m)) ≤ 1 - (3 / 2 : ℝ) * m + (188 / 100 : ℝ) * m ^ 2 := by
      rw [div_le_iff₀ (mul_pos h1pm_pos (Real.sqrt_pos.mpr h1pm_pos))]
      have hmul : (1 + m) * (1 + m / 2 - m ^ 2 / 8) ≤ (1 + m) * Real.sqrt (1 + m) :=
        mul_le_mul_of_nonneg_left hs1c_lo h1pm_pos.le
      have hpoly : 1 ≤ (1 - (3 / 2 : ℝ) * m + (188 / 100 : ℝ) * m ^ 2) * ((1 + m) * (1 + m / 2 - m ^ 2 / 8)) := by
        have hm2_le : m ^ 2 ≤ 1 := by nlinarith
        have hrem : 0 ≤ m ^ 2 * ((1 / 200 : ℝ) + (853 / 400) * m + (357 / 400) * m ^ 2 - (47 / 200) * m ^ 3) :=
          mul_nonneg (sq_nonneg m) (by nlinarith [pow_nonneg hm0 3])
        have hid : (1 - (3 / 2 : ℝ) * m + (188 / 100 : ℝ) * m ^ 2) * ((1 + m) * (1 + m / 2 - m ^ 2 / 8)) - 1 =
            m ^ 2 * ((1 / 200 : ℝ) + (853 / 400) * m + (357 / 400) * m ^ 2 - (47 / 200) * m ^ 3) := by ring
        linarith
      have hpos_fac : 0 ≤ 1 - (3 / 2 : ℝ) * m + (188 / 100 : ℝ) * m ^ 2 := by nlinarith
      exact le_trans hpoly (mul_le_mul_of_nonneg_left hmul hpos_fac)
    rw [ha, hb]
    have hm2_le : m ^ 2 ≤ (3 / 32 : ℝ) * m := by nlinarith
    linarith
  have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h2pow_neg : (2 : ℝ) ^ (-(3 : ℝ) / 2) = 1 / (2 * Real.sqrt 2) := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num), h2pow, one_div]
  have hA2_rw : zone2A2 c = (Real.sqrt 2 / 4) * ((1 - m) ^ (-(3 : ℝ) / 2) + (1 + m) ^ (-(3 : ℝ) / 2)) := by
    unfold zone2A2
    rw [homc_eq, hc_eq, Real.div_rpow (by linarith) (by norm_num),
      Real.div_rpow (by linarith) (by norm_num), h2pow_neg]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hs2_pos.ne']
    ring
  rw [hA2_rw]
  nlinarith [Real.sqrt_nonneg 2]

private lemma zone2B3_collar_ub {c : ℝ} (hc0 : 29 / 64 ≤ c) (hc1 : c ≤ 1 / 2) :
    zone2B3 c ≤ 2 * (1 - 2 * c) := by
  set m := 1 - 2 * c
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ 3 / 32 := by dsimp [m]; linarith
  have hc_pos : 0 < c := by linarith
  have hc_le_omc : c ≤ 1 - c := by linarith
  have hc_eq : c = (1 - m) / 2 := by dsimp [m]; ring
  have homc_eq : 1 - c = (1 + m) / 2 := by dsimp [m]; ring
  have h1mm_pos : 0 < 1 - m := by linarith
  have h1pm_pos : 0 < 1 + m := by linarith
  have hsc_lo : (1 - m / 2 - m ^ 2 / 6) ≤ Real.sqrt (1 - m) := by
    rw [Real.le_sqrt (by nlinarith) (by linarith)]
    have hrem : 0 ≤ m ^ 2 * (1 / 12 - m / 6 - m ^ 2 / 36) :=
      mul_nonneg (sq_nonneg m) (by nlinarith [sq_nonneg m])
    have hid : (1 - m / 2 - m ^ 2 / 6) ^ 2 = 1 - m - m ^ 2 * (1 / 12 - m / 6 - m ^ 2 / 36) := by ring
    linarith
  have hs1c_hi : Real.sqrt (1 + m) ≤ 1 + m / 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith [sq_nonneg m]
  have ha : (1 - m) ^ (-(5 : ℝ) / 2) = 1 / ((1 - m) ^ 2 * Real.sqrt (1 - m)) := by
    rw [show -(5 : ℝ) / 2 = -((2 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg h1mm_pos.le,
      Real.rpow_add h1mm_pos, ← Real.sqrt_eq_rpow, show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast, one_div]
  have hb : (1 + m) ^ (-(5 : ℝ) / 2) = 1 / ((1 + m) ^ 2 * Real.sqrt (1 + m)) := by
    rw [show -(5 : ℝ) / 2 = -((2 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg h1pm_pos.le,
      Real.rpow_add h1pm_pos, ← Real.sqrt_eq_rpow, show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast, one_div]
  have ha_ub : (1 - m) ^ (-(5 : ℝ) / 2) ≤ 1 + 3 * m := by
    rw [ha, div_le_iff₀ (mul_pos (pow_pos h1mm_pos 2) (Real.sqrt_pos.mpr h1mm_pos))]
    have hmul : (1 - m) ^ 2 * (1 - m / 2 - m ^ 2 / 6) ≤ (1 - m) ^ 2 * Real.sqrt (1 - m) :=
      mul_le_mul_of_nonneg_left hsc_lo (sq_nonneg _)
    have hpoly : 1 ≤ (1 + 3 * m) * ((1 - m) ^ 2 * (1 - m / 2 - m ^ 2 / 6)) := by
      have hquad : 0 ≤ (1 / 2 : ℝ) - (17 / 3) * m + (16 / 3) * m ^ 2 := by
        have hfac : (1 / 2 : ℝ) - (17 / 3) * m + (16 / 3) * m ^ 2 =
            ((1 / 2 : ℝ) - (17 / 3) * (3 / 32) + (16 / 3) * (3 / 32) ^ 2) +
              (3 / 32 - m) * (17 / 3 - (16 / 3) * (3 / 32 + m)) := by ring
        have h1 : 0 ≤ (1 / 2 : ℝ) - (17 / 3) * (3 / 32) + (16 / 3) * (3 / 32) ^ 2 := by norm_num
        have h2 : 0 ≤ (3 / 32 - m) * (17 / 3 - (16 / 3) * (3 / 32 + m)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hm3_nn : 0 ≤ m ^ 3 := pow_nonneg hm0 3
      have hm4_nn : 0 ≤ m ^ 4 := pow_nonneg hm0 4
      have hrem : 0 ≤ m * ((1 / 2 : ℝ) - (17 / 3) * m + (16 / 3) * m ^ 2 - (2 / 3) * m ^ 3 - (1 / 2) * m ^ 4) :=
        mul_nonneg hm0 (by nlinarith)
      have hid : (1 + 3 * m) * ((1 - m) ^ 2 * (1 - m / 2 - m ^ 2 / 6)) - 1 =
          m * ((1 / 2 : ℝ) - (17 / 3) * m + (16 / 3) * m ^ 2 - (2 / 3) * m ^ 3 - (1 / 2) * m ^ 4) := by ring
      linarith
    exact le_trans hpoly (mul_le_mul_of_nonneg_left hmul (by positivity))
  have hb_lb : 1 - (5 / 2 : ℝ) * m ≤ (1 + m) ^ (-(5 : ℝ) / 2) := by
    rw [hb, le_div_iff₀ (mul_pos (pow_pos h1pm_pos 2) (Real.sqrt_pos.mpr h1pm_pos))]
    have hmul : (1 + m) ^ 2 * Real.sqrt (1 + m) ≤ (1 + m) ^ 2 * (1 + m / 2) :=
      mul_le_mul_of_nonneg_left hs1c_hi (sq_nonneg _)
    nlinarith [sq_nonneg m]
  have h2pow : (2 : ℝ) ^ ((5 : ℝ) / 2) = 4 * Real.sqrt 2 := by
    rw [show ((5 : ℝ) / 2) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      ← Real.sqrt_eq_rpow, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have h2pow_neg : (2 : ℝ) ^ (-(5 : ℝ) / 2) = 1 / (4 * Real.sqrt 2) := by
    rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num), h2pow, one_div]
  have hB3_rw : zone2B3 c = (Real.sqrt 2 / 4) * ((1 - m) ^ (-(5 : ℝ) / 2) - (1 + m) ^ (-(5 : ℝ) / 2)) := by
    unfold zone2B3
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hc_pos hc_le_omc (by norm_num))),
      homc_eq, hc_eq, Real.div_rpow (by linarith) (by norm_num),
      Real.div_rpow (by linarith) (by norm_num), h2pow_neg]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2_ne]
    ring
  have hs2_ub : Real.sqrt 2 ≤ 142 / 100 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  rw [hB3_rw]
  have hdiff : (1 - m) ^ (-(5 : ℝ) / 2) - (1 + m) ^ (-(5 : ℝ) / 2) ≤ (11 / 2 : ℝ) * m := by linarith
  calc (Real.sqrt 2 / 4) * ((1 - m) ^ (-(5 : ℝ) / 2) - (1 + m) ^ (-(5 : ℝ) / 2))
      ≤ ((142 / 100 : ℝ) / 4) * ((11 / 2 : ℝ) * m) := by nlinarith [Real.sqrt_nonneg 2]
    _ ≤ 2 * m := by linarith

private noncomputable def collarMajR (s : ℝ) : ℝ :=
  (5 + 4 * s + s ^ 2) / (16 * (1 + s) ^ 4)

private lemma collarMajR_id {u : ℝ} (hu : u ≤ 1) :
    1 - Real.sqrt (1 - u) - u / 2 - u ^ 2 / 8 - u ^ 3 / 16 =
      u ^ 4 * collarMajR (Real.sqrt (1 - u)) := by
  set s := Real.sqrt (1 - u)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - u := Real.sq_sqrt (sub_nonneg.mpr hu)
  have hu_eq : u = 1 - s ^ 2 := by linarith
  have hpos : 0 < 1 + s := by linarith
  unfold collarMajR
  rw [hu_eq]
  field_simp [hpos.ne']
  ring

private lemma collarMajR_anti {s₁ s₂ : ℝ} (hs1 : 0 ≤ s₁) (hs12 : s₁ ≤ s₂) :
    collarMajR s₂ ≤ collarMajR s₁ := by
  have h1 : 0 < 1 + s₁ := by linarith
  have h2 : 0 < 1 + s₂ := by linarith
  have hid : ∀ s : ℝ, 0 < 1 + s →
      collarMajR s = (2 / (1 + s) ^ 4 + 2 / (1 + s) ^ 3 + 1 / (1 + s) ^ 2) / 16 := by
    intro s hs
    unfold collarMajR
    field_simp [hs.ne']
    ring
  rw [hid s₁ h1, hid s₂ h2]
  have hinv : 1 / (1 + s₂) ≤ 1 / (1 + s₁) := one_div_le_one_div_of_le h1 (by linarith)
  have hinv_nn : 0 ≤ 1 / (1 + s₂) := by positivity
  have hp2 : (1 / (1 + s₂)) ^ 2 ≤ (1 / (1 + s₁)) ^ 2 := pow_le_pow_left₀ hinv_nn hinv 2
  have hp3 : (1 / (1 + s₂)) ^ 3 ≤ (1 / (1 + s₁)) ^ 3 := pow_le_pow_left₀ hinv_nn hinv 3
  have hp4 : (1 / (1 + s₂)) ^ 4 ≤ (1 / (1 + s₁)) ^ 4 := pow_le_pow_left₀ hinv_nn hinv 4
  have h24 : 2 / (1 + s₂) ^ 4 ≤ 2 / (1 + s₁) ^ 4 := by
    simpa [div_eq_mul_inv, one_div] using mul_le_mul_of_nonneg_left hp4 (by norm_num : (0 : ℝ) ≤ 2)
  have h23 : 2 / (1 + s₂) ^ 3 ≤ 2 / (1 + s₁) ^ 3 := by
    simpa [div_eq_mul_inv, one_div] using mul_le_mul_of_nonneg_left hp3 (by norm_num : (0 : ℝ) ≤ 2)
  have h12 : 1 / (1 + s₂) ^ 2 ≤ 1 / (1 + s₁) ^ 2 := by
    simpa [div_eq_mul_inv, one_div] using hp2
  linarith

private lemma collar_quartic_split_id {c z : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hzc : -c ≤ z) (hz1c : z ≤ 1 - c) :
    SmallRhoV2Zone2.s1 c - SmallRhoV2Zone2.s1 (c + z) + s1Deriv c * z - zone2A2 c * z ^ 2 =
      -((1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2))) * z ^ 3 +
        (c ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 + z / c)) +
          (1 - c) ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 - z / (1 - c)))) * z ^ 4 := by
  have homc_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hs1c_pos : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr homc_pos
  have hsc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
  have hs1c_sq : Real.sqrt (1 - c) ^ 2 = 1 - c := Real.sq_sqrt homc_pos.le
  have hu1 : -z / c ≤ 1 := by rw [div_le_one hc0]; linarith
  have hu2 : z / (1 - c) ≤ 1 := by rw [div_le_one homc_pos]; linarith
  have hr1 : Real.sqrt c * Real.sqrt (1 - -z / c) = Real.sqrt (c + z) := by
    rw [← Real.sqrt_mul hc0.le]; congr 1; field_simp [hc0.ne']; ring
  have hr2 : Real.sqrt (1 - c) * Real.sqrt (1 - z / (1 - c)) = Real.sqrt (1 - (c + z)) := by
    rw [← Real.sqrt_mul homc_pos.le]; congr 1; field_simp [homc_pos.ne']; ring
  have h3c : c ^ (-(3 : ℝ) / 2) = 1 / (c * Real.sqrt c) := by
    rw [show -(3 : ℝ) / 2 = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hc0.le,
      Real.rpow_add hc0, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  have h3om : (1 - c) ^ (-(3 : ℝ) / 2) = 1 / ((1 - c) * Real.sqrt (1 - c)) := by
    rw [show -(3 : ℝ) / 2 = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg homc_pos.le,
      Real.rpow_add homc_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  have h5c : c ^ (-(5 : ℝ) / 2) = 1 / (c ^ 2 * Real.sqrt c) := by
    rw [show -(5 : ℝ) / 2 = -((2 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hc0.le,
      Real.rpow_add hc0, ← Real.sqrt_eq_rpow, show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast, one_div]
  have h5om : (1 - c) ^ (-(5 : ℝ) / 2) = 1 / ((1 - c) ^ 2 * Real.sqrt (1 - c)) := by
    rw [show -(5 : ℝ) / 2 = -((2 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg homc_pos.le,
      Real.rpow_add homc_pos, ← Real.sqrt_eq_rpow, show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast, one_div]
  have h7c : c ^ (-(7 : ℝ) / 2) = 1 / (c ^ 3 * Real.sqrt c) := by
    rw [show -(7 : ℝ) / 2 = -((3 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hc0.le,
      Real.rpow_add hc0, ← Real.sqrt_eq_rpow, show (3 : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast, one_div]
  have h7om : (1 - c) ^ (-(7 : ℝ) / 2) = 1 / ((1 - c) ^ 3 * Real.sqrt (1 - c)) := by
    rw [show -(7 : ℝ) / 2 = -((3 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg homc_pos.le,
      Real.rpow_add homc_pos, ← Real.sqrt_eq_rpow, show (3 : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast, one_div]
  have hm1 := collarMajR_id hu1
  have hm2 := collarMajR_id hu2
  rw [show 1 - -z / c = 1 + z / c by ring] at hm1 hr1
  have hsqrt1 : Real.sqrt (1 + z / c) = 1 - (-z / c) / 2 - (-z / c) ^ 2 / 8 - (-z / c) ^ 3 / 16 -
      (-z / c) ^ 4 * collarMajR (Real.sqrt (1 + z / c)) := by linarith [hm1]
  have hsqrt2 : Real.sqrt (1 - z / (1 - c)) = 1 - (z / (1 - c)) / 2 - (z / (1 - c)) ^ 2 / 8 -
      (z / (1 - c)) ^ 3 / 16 - (z / (1 - c)) ^ 4 * collarMajR (Real.sqrt (1 - z / (1 - c))) := by
    linarith [hm2]
  unfold SmallRhoV2Zone2.s1 s1Deriv zone2A2
  conv_lhs => rw [← hr1, ← hr2, hsqrt1, hsqrt2]
  generalize collarMajR (Real.sqrt (1 + z / c)) = R1
  generalize collarMajR (Real.sqrt (1 - z / (1 - c))) = R2
  rw [h3c, h3om, h5c, h5om, h7c, h7om]
  field_simp [hc0.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
  ring_nf
  simp only [hsc_sq, hs1c_sq]
  ring

private lemma half_rpow_neg_seven_halves : (1 / 2 : ℝ) ^ (-(7 : ℝ) / 2) = 8 * Real.sqrt 2 := by
  rw [show -(7 : ℝ) / 2 = -(3 + 1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow, show (3 : ℝ) = (3 : ℕ) by norm_num,
    Real.rpow_natCast]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, div_eq_div_iff hs2_pos.ne' (by norm_num),
      one_mul, ← sq, hs2]
  rw [hsq]
  field_simp [hs2_pos.ne']
  rw [hs2]
  norm_num

private lemma zone2B4_collar_ub {c : ℝ} (hc0 : 29 / 64 ≤ c) (hc1 : c ≤ 1 / 2) :
    zone2B4 c ≤ 6 := by
  have hc_pos : 0 < c := by linarith
  have hc_lt1 : c < 1 := by linarith
  have homc_pos : 0 < 1 - c := by linarith
  have hc_le_omc : c ≤ 1 - c := by linarith
  have hid := collar_quartic_split_id hc_pos hc_lt1 (le_refl (-c)) (by linarith)
  have hs10 : SmallRhoV2Zone2.s1 (c + -c) = 0 := by
    rw [add_neg_cancel]; unfold SmallRhoV2Zone2.s1; norm_num
  rw [hs10] at hid
  have hB3_eq : zone2B3 c = (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) := by
    unfold zone2B3
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hc_pos hc_le_omc (by norm_num)))]
  have hB4_eq : zone2B4 c =
      c ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 + (-c) / c)) +
        (1 - c) ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 - (-c) / (1 - c))) := by
    have hmc : SmallRhoV2Zone2.s1 c - c * s1Deriv c - zone2A2 c * c ^ 2 =
        zone2B3 c * c ^ 3 +
          (c ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 + (-c) / c)) +
            (1 - c) ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 - (-c) / (1 - c)))) * c ^ 4 := by
      rw [hB3_eq]
      calc SmallRhoV2Zone2.s1 c - c * s1Deriv c - zone2A2 c * c ^ 2
          = SmallRhoV2Zone2.s1 c - 0 + s1Deriv c * (-c) - zone2A2 c * (-c) ^ 2 := by ring
        _ = -((1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2))) * (-c) ^ 3 +
            (c ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 + (-c) / c)) +
              (1 - c) ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 - (-c) / (1 - c)))) * (-c) ^ 4 := hid
        _ = (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) * c ^ 3 +
            (c ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 + (-c) / c)) +
              (1 - c) ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 - (-c) / (1 - c)))) * c ^ 4 := by ring
    unfold zone2B4
    rw [hmc]
    field_simp [hc_pos.ne']
    ring
  rw [hB4_eq]
  have h1c_eq : 1 + (-c) / c = 0 := by field_simp [hc_pos.ne']; ring
  have hR0 : collarMajR (Real.sqrt (1 + (-c) / c)) = 5 / 16 := by
    rw [h1c_eq, Real.sqrt_zero]; unfold collarMajR; norm_num
  have hs2_ge : 1 ≤ Real.sqrt (1 - (-c) / (1 - c)) := by
    rw [Real.one_le_sqrt]
    have : 0 ≤ -((-c) / (1 - c)) := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) homc_pos.le)
    linarith
  have hR2_le : collarMajR (Real.sqrt (1 - (-c) / (1 - c))) ≤ 5 / 128 := by
    have h := collarMajR_anti (by norm_num) hs2_ge
    have hv : collarMajR 1 = 5 / 128 := by unfold collarMajR; norm_num
    linarith
  have hc7_le : c ^ (-(7 : ℝ) / 2) ≤ (29 / 64 : ℝ) ^ (-(7 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hc0 (by norm_num)
  have hc7_29 : (29 / 64 : ℝ) ^ (-(7 : ℝ) / 2) ≤ 17 := by
    have hsc : (67 / 100 : ℝ) ≤ Real.sqrt (29 / 64) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h7 : (29 / 64 : ℝ) ^ (-(7 : ℝ) / 2) = 1 / ((29 / 64 : ℝ) ^ 3 * Real.sqrt (29 / 64)) := by
      rw [show -(7 : ℝ) / 2 = -((3 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow, show (3 : ℝ) = (3 : ℕ) by norm_num,
        Real.rpow_natCast, one_div]
    rw [h7, div_le_iff₀ (by positivity)]
    have : (29 / 64 : ℝ) ^ 3 * (67 / 100) ≤ (29 / 64 : ℝ) ^ 3 * Real.sqrt (29 / 64) :=
      mul_le_mul_of_nonneg_left hsc (by positivity)
    linarith
  have homc7_le : (1 - c) ^ (-(7 : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (-(7 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
  have homc7_2 : (1 / 2 : ℝ) ^ (-(7 : ℝ) / 2) ≤ 12 := by
    have h2 : (1 / 2 : ℝ) ^ (-(7 : ℝ) / 2) = 8 * Real.sqrt 2 := half_rpow_neg_seven_halves
    have hs2_ub : Real.sqrt 2 ≤ 15 / 10 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  have hterm1 : c ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 + (-c) / c)) ≤ 17 * (5 / 16) := by
    rw [hR0]
    exact mul_le_mul_of_nonneg_right (le_trans hc7_le hc7_29) (by norm_num)
  have hterm2 : (1 - c) ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 - (-c) / (1 - c))) ≤ 12 * (5 / 128) :=
    mul_le_mul (le_trans homc7_le homc7_2) hR2_le (by unfold collarMajR; positivity) (by norm_num)
  linarith

private lemma zone2b_quartic_majorant_local {c z : ℝ} (hc0 : 29 / 64 ≤ c) (hc1 : c ≤ 1 / 2)
    (hz0 : -1 / 4 ≤ z) (hz1 : z ≤ 1 / 4) :
    SmallRhoV2Zone2.s1 c - SmallRhoV2Zone2.s1 (c + z) + s1Deriv c * z - zone2A2 c * z ^ 2 ≤
      zone2B3 c * |z| ^ 3 + (9 / 5 : ℝ) * z ^ 4 := by
  have hc_pos : 0 < c := by linarith
  have hc_lt1 : c < 1 := by linarith
  have homc_pos : 0 < 1 - c := by linarith
  have hc_le_omc : c ≤ 1 - c := by linarith
  have hid := collar_quartic_split_id hc_pos hc_lt1 (by linarith) (by linarith)
  have hB3_eq : zone2B3 c = (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) := by
    unfold zone2B3
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hc_pos hc_le_omc (by norm_num)))]
  have hB3_nn : 0 ≤ zone2B3 c := by unfold zone2B3; positivity
  have hcub : -zone2B3 c * z ^ 3 ≤ zone2B3 c * |z| ^ 3 := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]; nlinarith [pow_nonneg hz 3]
    · rw [abs_of_nonpos hz]; linarith
  have hs1_lb : (2 / 3 : ℝ) ≤ Real.sqrt (1 + z / c) := by
    have h1zc : 0 ≤ 1 + z / c := by
      rw [one_add_div hc_pos.ne']
      exact div_nonneg (by linarith) hc_pos.le
    rw [Real.le_sqrt (by norm_num) h1zc]
    have hzc1 : (-1 / 4 : ℝ) / c ≤ z / c := div_le_div_of_nonneg_right hz0 hc_pos.le
    have hzc2 : (-1 / 4 : ℝ) / (29 / 64) ≤ (-1 / 4 : ℝ) / c := by
      rw [div_le_div_iff₀ (by norm_num) hc_pos]; linarith
    linarith
  have hs2_lb : (2 / 3 : ℝ) ≤ Real.sqrt (1 - z / (1 - c)) := by
    have hz_div : z / (1 - c) ≤ (1 / 4) / (1 / 2) := by
      rw [div_le_div_iff₀ homc_pos (by norm_num)]
      linarith
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hR_23 : collarMajR (2 / 3 : ℝ) ≤ 657 / 10000 := by
    unfold collarMajR; norm_num
  have hR1_ub : collarMajR (Real.sqrt (1 + z / c)) ≤ 657 / 10000 :=
    le_trans (collarMajR_anti (by norm_num) hs1_lb) hR_23
  have hR2_ub : collarMajR (Real.sqrt (1 - z / (1 - c))) ≤ 657 / 10000 :=
    le_trans (collarMajR_anti (by norm_num) hs2_lb) hR_23
  have hc7_le : c ^ (-(7 : ℝ) / 2) ≤ 16 := by
    have h1 : c ^ (-(7 : ℝ) / 2) ≤ (29 / 64 : ℝ) ^ (-(7 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hc0 (by norm_num)
    have hsc : (673 / 1000 : ℝ) ≤ Real.sqrt (29 / 64) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h7 : (29 / 64 : ℝ) ^ (-(7 : ℝ) / 2) = 1 / ((29 / 64 : ℝ) ^ 3 * Real.sqrt (29 / 64)) := by
      rw [show -(7 : ℝ) / 2 = -((3 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow, show (3 : ℝ) = (3 : ℕ) by norm_num,
        Real.rpow_natCast, one_div]
    have h2 : (29 / 64 : ℝ) ^ (-(7 : ℝ) / 2) ≤ 16 := by
      rw [h7, div_le_iff₀ (by positivity)]
      have : (29 / 64 : ℝ) ^ 3 * (673 / 1000) ≤ (29 / 64 : ℝ) ^ 3 * Real.sqrt (29 / 64) :=
        mul_le_mul_of_nonneg_left hsc (by positivity)
      linarith
    exact le_trans h1 h2
  have homc7_le : (1 - c) ^ (-(7 : ℝ) / 2) ≤ 1132 / 100 := by
    have h1 : (1 - c) ^ (-(7 : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (-(7 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
    have h2 : (1 / 2 : ℝ) ^ (-(7 : ℝ) / 2) = 8 * Real.sqrt 2 := half_rpow_neg_seven_halves
    have hs2_ub : Real.sqrt 2 ≤ 1415 / 1000 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  have hK_ub : c ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 + z / c)) +
      (1 - c) ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 - z / (1 - c))) ≤ 9 / 5 := by
    have ht1 : c ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 + z / c)) ≤ 16 * (657 / 10000) :=
      mul_le_mul hc7_le hR1_ub (by unfold collarMajR; positivity) (by norm_num)
    have ht2 : (1 - c) ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 - z / (1 - c))) ≤
        (1132 / 100) * (657 / 10000) :=
      mul_le_mul homc7_le hR2_ub (by unfold collarMajR; positivity) (by norm_num)
    calc c ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 + z / c)) +
          (1 - c) ^ (-(7 : ℝ) / 2) * collarMajR (Real.sqrt (1 - z / (1 - c)))
        ≤ 16 * (657 / 10000) + (1132 / 100) * (657 / 10000) := add_le_add ht1 ht2
      _ ≤ 9 / 5 := by norm_num
  rw [hid, ← hB3_eq]
  have hz4_nn : 0 ≤ z ^ 4 := pow_nonneg (abs_nonneg z) 4 |> fun _ => by positivity
  have hq := mul_le_mul_of_nonneg_right hK_ub (by positivity : 0 ≤ z ^ 4)
  linarith

private lemma E_Z_pow4_collar_ub {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) :
    E (fun x => (T ρ g x - E g) ^ 4) ≤ (1 / 5 : ℝ) * ρ ^ 4 := by
  set f : (Fin n → Bool) → ℝ := fun y => 2 * g y - 1
  have hf : IsBoolean f := isBoolean_two_mul_sub_one hg
  have hU4 := E_T_sub_E_pow4_le hρ0 hρ1 hf
  have hZ_eq : ∀ x, T ρ g x - E g = (T ρ f x - E f) / 2 := by
    intro x
    have hEf : E f = 2 * E g - 1 := by
      have hfun : f = fun y => 2 * g y + (-1) * 1 := by funext y; dsimp [f]; ring
      rw [hfun, E_add, E_smul, E_const]; ring
    rw [T_zeroOne_eq_half_signed, hEf]; dsimp [f]; ring
  have hE_Z4 : E (fun x => (T ρ g x - E g) ^ 4) =
      (1 / 16 : ℝ) * E (fun x => (T ρ f x - E f) ^ 4) := by
    have hfun : (fun x => (T ρ g x - E g) ^ 4) =
        fun x => (1 / 16 : ℝ) * (T ρ f x - E f) ^ 4 := by
      funext x; rw [hZ_eq x]; ring
    rw [hfun, E_smul]
  have hW_nn : 0 ≤ W1 f := W1_nonneg f
  have hW_le : W1 f ≤ 1 := by linarith [(a_sq_le_W1 hf).2, sq_nonneg (E f)]
  have hdel_nn : 0 ≤ remEnergy f := remEnergy_nonneg f
  have hdel_le : remEnergy f ≤ 1 := by
    rw [remEnergy_of_isBoolean hf]; linarith [sq_nonneg (E f)]
  have hdel_eq : zone3DeltaRem (W1 f) |E f| = remEnergy f := by
    unfold zone3DeltaRem
    rw [sq_abs, ← remEnergy_of_isBoolean hf]
    exact max_eq_right hdel_nn
  have hP2_le : zone3P2 ρ (maxFc1 f) (W1 f) |E f| ≤ 32 / 10 := by
    unfold zone3P2 zone3E2
    rw [hdel_eq]
    have ha_nn : 0 ≤ maxFc1 f := maxFc1_nonneg f
    have hdel_le_w : remEnergy f ≤ 1 - W1 f := by
      rw [remEnergy_of_isBoolean hf]; linarith [sq_nonneg (E f)]
    have hW_sq_le : W1 f ^ 2 ≤ W1 f := by nlinarith
    have hE2_le : max 0 (3 * W1 f ^ 2 - 2 * maxFc1 f ^ 4) ≤ 3 * W1 f :=
      max_le (by linarith) (by nlinarith [pow_nonneg ha_nn 4])
    have hsqW : Real.sqrt (W1 f) ≤ 1 := by rw [Real.sqrt_le_one]; exact hW_le
    have hsqdel : Real.sqrt (remEnergy f) ≤ 1 := by rw [Real.sqrt_le_one]; exact hdel_le
    have hs6 : Real.sqrt 6 ≤ 25 / 10 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hss3 : Real.sqrt (Real.sqrt 3) ≤ 14 / 10 := by
      rw [Real.sqrt_le_iff]; constructor
      · norm_num
      · rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hell2 : Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 f) ≤ 14 / 10 := by
      calc Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 f) ≤ (14 / 10) * 1 :=
            mul_le_mul hss3 hsqW (Real.sqrt_nonneg _) (by norm_num)
        _ = 14 / 10 := by ring
    have hrk2 : 3 * ρ * Real.sqrt (remEnergy f) ≤ 3 / 16 := by
      calc 3 * ρ * Real.sqrt (remEnergy f) ≤ 3 * (1 / 16) * 1 :=
            mul_le_mul (by linarith) hsqdel (Real.sqrt_nonneg _) (by positivity)
        _ = 3 / 16 := by ring
    have hell2_nn : 0 ≤ Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 f) := by positivity
    have hrk2_nn : 0 ≤ 3 * ρ * Real.sqrt (remEnergy f) := by positivity
    have hrk2_sq : (3 * ρ * Real.sqrt (remEnergy f)) ^ 2 ≤ 9 * (1 / 16 : ℝ) ^ 2 * remEnergy f := by
      have heq : (3 * ρ * Real.sqrt (remEnergy f)) ^ 2 = 9 * ρ ^ 2 * Real.sqrt (remEnergy f) ^ 2 := by ring
      rw [heq, Real.sq_sqrt hdel_nn]
      have hr2 : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hρ0.le hρ1 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 (by norm_num)) hdel_nn
    have hterm2 : 4 * ρ ^ 2 * (Real.sqrt 6 * W1 f * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) ≤
        4 * (1 / 16 : ℝ) ^ 2 * (25 / 10) := by
      have h1 : Real.sqrt 6 * W1 f * Real.sqrt (W1 f) * Real.sqrt (remEnergy f) ≤ 25 / 10 := by
        calc Real.sqrt 6 * W1 f * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)
            ≤ (25 / 10) * 1 * 1 * 1 := by
              refine mul_le_mul (mul_le_mul (mul_le_mul hs6 hW_le hW_nn (by norm_num))
                hsqW (Real.sqrt_nonneg _) (by norm_num)) hsqdel (Real.sqrt_nonneg _) (by norm_num)
          _ = 25 / 10 := by ring
      have hr2 : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hρ0.le hρ1 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr2 (by norm_num)) h1 (by positivity) (by positivity)
    have hterm3 : 6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 f)) ^ 2 *
        (3 * ρ * Real.sqrt (remEnergy f)) ^ 2 ≤ 6 * (14 / 10 : ℝ) ^ 2 * (9 * (1 / 16 : ℝ) ^ 2) * remEnergy f := by
      have ha : (Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 f)) ^ 2 ≤ (14 / 10 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hell2_nn hell2 2
      have h1 : 6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 f)) ^ 2 * (3 * ρ * Real.sqrt (remEnergy f)) ^ 2 ≤
          6 * (14 / 10 : ℝ) ^ 2 * (9 * (1 / 16 : ℝ) ^ 2 * remEnergy f) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hrk2_sq (sq_nonneg _) (by positivity)
      linarith
    have hterm4 : 4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 f)) *
        (3 * ρ * Real.sqrt (remEnergy f)) ^ 3 ≤ 4 * (14 / 10 : ℝ) * (9 * (1 / 16 : ℝ) ^ 2 * (3 / 16)) * remEnergy f := by
      have hb : (3 * ρ * Real.sqrt (remEnergy f)) ^ 3 ≤ (9 * (1 / 16 : ℝ) ^ 2 * (3 / 16)) * remEnergy f := by
        calc (3 * ρ * Real.sqrt (remEnergy f)) ^ 3
            = (3 * ρ * Real.sqrt (remEnergy f)) ^ 2 * (3 * ρ * Real.sqrt (remEnergy f)) := by ring
          _ ≤ (9 * (1 / 16 : ℝ) ^ 2 * remEnergy f) * (3 / 16) :=
              mul_le_mul hrk2_sq hrk2 hrk2_nn (by positivity)
          _ = (9 * (1 / 16 : ℝ) ^ 2 * (3 / 16)) * remEnergy f := by ring
      have h1 : 4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 f)) * (3 * ρ * Real.sqrt (remEnergy f)) ^ 3 ≤
          4 * (14 / 10 : ℝ) * ((9 * (1 / 16 : ℝ) ^ 2 * (3 / 16)) * remEnergy f) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hell2 (by norm_num)) hb (pow_nonneg hrk2_nn 3) (by norm_num)
      linarith
    have hterm5 : (3 * ρ * Real.sqrt (remEnergy f)) ^ 4 ≤ (9 * (1 / 16 : ℝ) ^ 2) ^ 2 * remEnergy f := by
      have h1 : (3 * ρ * Real.sqrt (remEnergy f)) ^ 4 ≤ (9 * (1 / 16 : ℝ) ^ 2 * remEnergy f) ^ 2 := by
        rw [show (3 * ρ * Real.sqrt (remEnergy f)) ^ 4 = ((3 * ρ * Real.sqrt (remEnergy f)) ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) hrk2_sq 2
      have h2 : remEnergy f ^ 2 ≤ remEnergy f := by nlinarith
      calc (3 * ρ * Real.sqrt (remEnergy f)) ^ 4
          ≤ (9 * (1 / 16 : ℝ) ^ 2) ^ 2 * remEnergy f ^ 2 := by linarith
        _ ≤ (9 * (1 / 16 : ℝ) ^ 2) ^ 2 * remEnergy f :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    dsimp only
    linarith
  have hEu4_le : zone3Eu4R2 ρ (maxFc1 f) (W1 f) |E f| ≤ (32 / 10 : ℝ) * ρ ^ 2 := by
    unfold zone3Eu4R2
    linarith [mul_le_mul_of_nonneg_left hP2_le (sq_nonneg ρ)]
  rw [hE_Z4]
  calc (1 / 16 : ℝ) * E (fun x => (T ρ f x - E f) ^ 4)
      ≤ (1 / 16 : ℝ) * (ρ ^ 2 * ((32 / 10 : ℝ) * ρ ^ 2)) := by
        have h1 : E (fun x => (T ρ f x - E f) ^ 4) ≤ ρ ^ 2 * ((32 / 10 : ℝ) * ρ ^ 2) :=
          le_trans hU4 (mul_le_mul_of_nonneg_left hEu4_le (sq_nonneg ρ))
        linarith
    _ = (1 / 5 : ℝ) * ρ ^ 4 := by ring

private lemma E_Z_pow6_collar_ub {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) :
    E (fun x => (T ρ g x - E g) ^ 6) ≤ (7 / 16 : ℝ) * ρ ^ 6 := by
  set f : (Fin n → Bool) → ℝ := fun y => 2 * g y - 1
  have hf : IsBoolean f := isBoolean_two_mul_sub_one hg
  have hU6 := E_T_sub_E_pow6_le hρ0 hρ1 hf
  have hZ_eq : ∀ x, T ρ g x - E g = (T ρ f x - E f) / 2 := by
    intro x
    have hEf : E f = 2 * E g - 1 := by
      have hfun : f = fun y => 2 * g y + (-1) * 1 := by funext y; dsimp [f]; ring
      rw [hfun, E_add, E_smul, E_const]; ring
    rw [T_zeroOne_eq_half_signed, hEf]; dsimp [f]; ring
  have hE_Z6 : E (fun x => (T ρ g x - E g) ^ 6) =
      (1 / 64 : ℝ) * E (fun x => (T ρ f x - E f) ^ 6) := by
    have hfun : (fun x => (T ρ g x - E g) ^ 6) =
        fun x => (1 / 64 : ℝ) * (T ρ f x - E f) ^ 6 := by
      funext x; rw [hZ_eq x]; ring
    rw [hfun, E_smul]
  have hW_nn : 0 ≤ W1 f := W1_nonneg f
  have hW_le : W1 f ≤ 1 := by linarith [(a_sq_le_W1 hf).2, sq_nonneg (E f)]
  have hdel_nn : 0 ≤ remEnergy f := remEnergy_nonneg f
  have hdel_le : remEnergy f ≤ 1 := by
    rw [remEnergy_of_isBoolean hf]; linarith [sq_nonneg (E f)]
  have hdel_eq : zone3DeltaRem (W1 f) |E f| = remEnergy f := by
    unfold zone3DeltaRem
    rw [sq_abs, ← remEnergy_of_isBoolean hf]
    exact max_eq_right hdel_nn
  have hP3_le : zone3P3 ρ (maxFc1 f) (W1 f) |E f| ≤ 28 := by
    unfold zone3P3 zone3E3
    rw [hdel_eq]
    have ha_nn : 0 ≤ maxFc1 f := maxFc1_nonneg f
    have ha2_le_W : maxFc1 f ^ 2 ≤ W1 f := (a_sq_le_W1 hf).1
    have ha4_le_W2 : maxFc1 f ^ 4 ≤ W1 f ^ 2 := by
      calc maxFc1 f ^ 4 = (maxFc1 f ^ 2) ^ 2 := by ring
        _ ≤ W1 f ^ 2 := pow_le_pow_left₀ (sq_nonneg _) ha2_le_W 2
    have ha6_le : maxFc1 f ^ 6 ≤ W1 f * maxFc1 f ^ 4 := by
      calc maxFc1 f ^ 6 = maxFc1 f ^ 2 * maxFc1 f ^ 4 := by ring
        _ ≤ W1 f * maxFc1 f ^ 4 := mul_le_mul_of_nonneg_right ha2_le_W (pow_nonneg ha_nn 4)
    have hW_pow3 : W1 f ^ 3 ≤ 1 := pow_le_one₀ hW_nn hW_le
    have hW_pow2 : W1 f ^ 2 ≤ 1 := pow_le_one₀ hW_nn hW_le
    have hE3_le : max 0 (15 * W1 f ^ 3 - 30 * W1 f * maxFc1 f ^ 4 + 16 * maxFc1 f ^ 6) ≤ 15 := by
      have hWa4_nn : 0 ≤ W1 f * maxFc1 f ^ 4 := by positivity
      exact max_le (by norm_num) (by linarith)
    have hsqW : Real.sqrt (W1 f) ≤ 1 := by rw [Real.sqrt_le_one]; exact hW_le
    have hsqdel : Real.sqrt (remEnergy f) ≤ 1 := by rw [Real.sqrt_le_one]; exact hdel_le
    have hell3 : (1571 / 1000 : ℝ) * Real.sqrt (W1 f) ≤ 1571 / 1000 := by
      linarith [mul_le_mul_of_nonneg_left hsqW (by norm_num : (0 : ℝ) ≤ 1571 / 1000)]
    have hrk3 : 5 * ρ * Real.sqrt (remEnergy f) ≤ 5 / 16 := by
      calc 5 * ρ * Real.sqrt (remEnergy f) ≤ 5 * (1 / 16) * 1 :=
            mul_le_mul (by linarith) hsqdel (Real.sqrt_nonneg _) (by positivity)
        _ = 5 / 16 := by ring
    have hell3_nn : 0 ≤ (1571 / 1000 : ℝ) * Real.sqrt (W1 f) := by positivity
    have hrk3_nn : 0 ≤ 5 * ρ * Real.sqrt (remEnergy f) := by positivity
    have hr2_le : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hρ0.le hρ1 2
    have ht1 : 6 * ρ ^ 2 * (25 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) ≤
        6 * (1 / 16 : ℝ) ^ 2 * 25 := by
      have h1 : 25 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f) ≤ 25 := by
        have : W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f) ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul hW_pow2 hsqW (Real.sqrt_nonneg _) (by norm_num))
            hsqdel (Real.sqrt_nonneg _) (by norm_num)
        linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr2_le (by norm_num)) h1 (by positivity) (by positivity)
    have ht2 : 15 * ((1571 / 1000 : ℝ) * Real.sqrt (W1 f)) ^ 4 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 2 ≤
        15 * (1571 / 1000 : ℝ) ^ 4 * (5 / 16 : ℝ) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell3_nn hell3 4) (by norm_num))
        (pow_le_pow_left₀ hrk3_nn hrk3 2) (by positivity) (by positivity)
    have ht3 : 20 * ((1571 / 1000 : ℝ) * Real.sqrt (W1 f)) ^ 3 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 3 ≤
        20 * (1571 / 1000 : ℝ) ^ 3 * (5 / 16 : ℝ) ^ 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell3_nn hell3 3) (by norm_num))
        (pow_le_pow_left₀ hrk3_nn hrk3 3) (by positivity) (by positivity)
    have ht4 : 15 * ((1571 / 1000 : ℝ) * Real.sqrt (W1 f)) ^ 2 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 4 ≤
        15 * (1571 / 1000 : ℝ) ^ 2 * (5 / 16 : ℝ) ^ 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell3_nn hell3 2) (by norm_num))
        (pow_le_pow_left₀ hrk3_nn hrk3 4) (by positivity) (by positivity)
    have ht5 : 6 * ((1571 / 1000 : ℝ) * Real.sqrt (W1 f)) * (5 * ρ * Real.sqrt (remEnergy f)) ^ 5 ≤
        6 * (1571 / 1000 : ℝ) * (5 / 16 : ℝ) ^ 5 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hell3 (by norm_num))
        (pow_le_pow_left₀ hrk3_nn hrk3 5) (by positivity) (by positivity)
    have ht6 : (5 * ρ * Real.sqrt (remEnergy f)) ^ 6 ≤ (5 / 16 : ℝ) ^ 6 :=
      pow_le_pow_left₀ hrk3_nn hrk3 6
    dsimp only
    linarith
  have hEu6_le : zone3Eu6R2 ρ (maxFc1 f) (W1 f) |E f| ≤ 28 * ρ ^ 4 := by
    unfold zone3Eu6R2
    rw [mul_comm (ρ ^ 4)]
    exact mul_le_mul_of_nonneg_right hP3_le (pow_nonneg hρ0.le 4)
  rw [hE_Z6]
  calc (1 / 64 : ℝ) * E (fun x => (T ρ f x - E f) ^ 6)
      ≤ (1 / 64 : ℝ) * (ρ ^ 2 * (28 * ρ ^ 4)) := by
        have h1 : E (fun x => (T ρ f x - E f) ^ 6) ≤ ρ ^ 2 * (28 * ρ ^ 4) :=
          le_trans hU6 (mul_le_mul_of_nonneg_left hEu6_le (sq_nonneg ρ))
        linarith
    _ = (7 / 16 : ℝ) * ρ ^ 6 := by ring

private theorem zone3a_collar_core {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 29 / 64 ≤ E g) (hc_lt : E g < 1 / 2 - 12 * ρ ^ 2) :
    SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set c := E g
  set m := 1 - 2 * c
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm_gt : 24 * ρ ^ 2 < m := by dsimp [m]; linarith
  have hm_ub : m ≤ 3 / 32 := by dsimp [m]; linarith
  have hc_le_half : c ≤ 1 / 2 := by linarith [sq_nonneg ρ]
  set Z : (Fin n → Bool) → ℝ := fun x => T ρ g x - c
  have hB4_ub := zone2B4_collar_ub hc0 hc_le_half
  have hpt : ∀ x, SmallRhoV2Zone2.s1 c - SmallRhoV2Zone2.s1 (T ρ g x) + s1Deriv c * Z x -
      zone2A2 c * Z x ^ 2 ≤ zone2B3 c * |Z x| ^ 3 + (9 / 5 : ℝ) * Z x ^ 4 + 96 * Z x ^ 6 := by
    intro x
    have hTb := T_zeroOne_bounds hrho_abs hg x
    have hZ_eq : c + Z x = T ρ g x := by dsimp [Z]; ring
    rcases le_total (|Z x|) (1 / 4) with hz_le | hz_gt
    · have hz_b := abs_le.mp hz_le
      have hm := zone2b_quartic_majorant_local hc0 hc_le_half (by linarith [hz_b.1]) hz_b.2
      rw [hZ_eq] at hm
      have hz6 : 0 ≤ 96 * Z x ^ 6 := by positivity
      linarith
    · have hm := zone2b_quartic_majorant (by linarith : 35 / 100 ≤ c) hc_le_half (Z := Z x)
        (by dsimp [Z]; linarith) (by dsimp [Z]; linarith)
      rw [hZ_eq] at hm
      have hz2 : (1 / 16 : ℝ) ≤ Z x ^ 2 := by
        rw [← sq_abs (Z x)]
        nlinarith [abs_nonneg (Z x)]
      have hz4_nn : 0 ≤ Z x ^ 4 := pow_nonneg (abs_nonneg (Z x)) 4 |> fun _ => by positivity
      have h1 : zone2B4 c * Z x ^ 4 ≤ 6 * Z x ^ 4 := mul_le_mul_of_nonneg_right hB4_ub hz4_nn
      have h2 : (6 : ℝ) * Z x ^ 4 ≤ 96 * Z x ^ 6 := by nlinarith
      have h3 : 0 ≤ (9 / 5 : ℝ) * Z x ^ 4 := by positivity
      linarith
  have hE_pt := E_mono hpt
  have hEZ : E Z = 0 := E_T_sub_E_zero ρ g
  have hE_lhs : E (fun x => SmallRhoV2Zone2.s1 c - SmallRhoV2Zone2.s1 (T ρ g x) +
      s1Deriv c * Z x - zone2A2 c * Z x ^ 2) =
      SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) -
        zone2A2 c * E (fun x => Z x ^ 2) := by
    have hfun : (fun x => SmallRhoV2Zone2.s1 c - SmallRhoV2Zone2.s1 (T ρ g x) +
        s1Deriv c * Z x - zone2A2 c * Z x ^ 2) =
        fun x => SmallRhoV2Zone2.s1 c + (-1 : ℝ) * SmallRhoV2Zone2.s1 (T ρ g x) +
          s1Deriv c * Z x + (-zone2A2 c) * Z x ^ 2 := by
      funext x; ring
    rw [hfun, E_add, E_add, E_add, E_const, E_smul, E_smul, E_smul, hEZ]
    ring
  rw [hE_lhs, E_add, E_add, E_smul, E_smul, E_smul] at hE_pt
  -- Bound `E[Z^2]`, `E[|Z|^3]`, `E[Z^4]`, `E[Z^6]`
  have hZ2_v1 := E_T_sub_E_sq_le_v1 hrho_abs hg
  have hpsi_le := psiAlg_sq_collar_le (by linarith : 0 ≤ c) hc_le_half
  have hc_omc : c * (1 - c) = (1 - m ^ 2) / 4 := by dsimp [m]; ring
  have h1mr2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith only [hρ0, hρ1]
  have hZ2_ub : E (fun x => Z x ^ 2) ≤ (ρ ^ 2 / 4) * (1 - (49 / 100 : ℝ) * m) := by
    have hr2_le : ρ ^ 2 ≤ 1 / 256 := by nlinarith only [hρ0, hρ1]
    have hm_sq : m ^ 2 ≤ (3 / 32) * m := by
      have hm_nn : 0 ≤ m := by linarith only [hm_gt, sq_nonneg ρ]
      nlinarith only [hm_nn, hm_ub]
    have hinner : (1 - ρ ^ 2) * (psiAlg c) ^ 2 + ρ ^ 2 * c * (1 - c) ≤
        (1 / 4 : ℝ) * (1 - (49 / 100 : ℝ) * m) := by
      rw [mul_assoc (ρ ^ 2) c (1 - c), hc_omc]
      have h1 : (1 - ρ ^ 2) * (psiAlg c) ^ 2 ≤
          (1 - ρ ^ 2) * ((1 / 4 : ℝ) * (1 - m / 2 + m ^ 2 / 16)) :=
        mul_le_mul_of_nonneg_left hpsi_le h1mr2
      have hm_nn : 0 ≤ m := by linarith only [hm_gt, sq_nonneg ρ]
      have hr2_nn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
      have h2 : (1 - ρ ^ 2) * ((1 / 4 : ℝ) * (1 - m / 2 + m ^ 2 / 16)) + ρ ^ 2 * ((1 - m ^ 2) / 4) ≤
          (1 / 4 : ℝ) * (1 - (49 / 100 : ℝ) * m) := by
        have h_m : (1 - ρ ^ 2) * (m / 2) ≥ (1 - 1 / 256) * (m / 2) := by nlinarith only [hr2_le, hm_nn]
        have h_m2 : (1 - ρ ^ 2) * (m ^ 2 / 16) ≤ m ^ 2 / 16 := by nlinarith only [hr2_nn, sq_nonneg m]
        have h_r2m2 : 0 ≤ ρ ^ 2 * m ^ 2 := mul_nonneg hr2_nn (sq_nonneg m)
        nlinarith only [h1mr2, hr2_le, hr2_nn, hm_nn, hm_sq, h_m, h_m2, h_r2m2, sq_nonneg m]
      linarith only [h1, h2]
    exact le_trans hZ2_v1 (by
      have hmul := mul_le_mul_of_nonneg_left hinner (sq_nonneg ρ)
      linarith only [hmul])
  have hZ2_coarse : E (fun x => Z x ^ 2) ≤ ρ ^ 2 / 4 := by
    have hm_nn : 0 ≤ m := by linarith only [hm_gt, sq_nonneg ρ]
    nlinarith only [hZ2_ub, hm_nn, sq_nonneg ρ]
  have hZ4_ub : E (fun x => Z x ^ 4) ≤ (1 / 5 : ℝ) * ρ ^ 4 := E_Z_pow4_collar_ub hρ0 hρ1 hg
  have hZ6_ub : E (fun x => Z x ^ 6) ≤ (7 / 16 : ℝ) * ρ ^ 6 := E_Z_pow6_collar_ub hρ0 hρ1 hg
  have hZ3_ub : E (fun x => |Z x| ^ 3) ≤ (23 / 100 : ℝ) * ρ ^ 3 := by
    have hcs : E (fun x => |Z x| ^ 3) ^ 2 ≤ E (fun x => Z x ^ 2) * E (fun x => Z x ^ 4) := by
      have h := E_mul_sq_le (fun x => |Z x|) (fun x => Z x ^ 2)
      have h1 : (fun x => |Z x| * Z x ^ 2) = fun x => |Z x| ^ 3 := by
        funext x; rw [← sq_abs (Z x)]; ring
      have h2 : (fun x => |Z x| ^ 2) = fun x => Z x ^ 2 := by funext x; rw [sq_abs]
      have h3 : (fun x => (Z x ^ 2) ^ 2) = fun x => Z x ^ 4 := by funext x; ring
      rwa [h1, h2, h3] at h
    have hnn : 0 ≤ E (fun x => |Z x| ^ 3) := by
      rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity
    have hsq : E (fun x => |Z x| ^ 3) ^ 2 ≤ ((23 / 100 : ℝ) * ρ ^ 3) ^ 2 := by
      have hprod : E (fun x => Z x ^ 2) * E (fun x => Z x ^ 4) ≤ (ρ ^ 2 / 4) * ((1 / 5 : ℝ) * ρ ^ 4) :=
        mul_le_mul hZ2_coarse hZ4_ub (by rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity)
          (by positivity)
      have hr6_nn : 0 ≤ ρ ^ 6 := pow_nonneg hρ0.le 6
      have hnum : (ρ ^ 2 / 4) * ((1 / 5 : ℝ) * ρ ^ 4) ≤ ((23 / 100 : ℝ) * ρ ^ 3) ^ 2 := by
        have heq1 : (ρ ^ 2 / 4) * ((1 / 5 : ℝ) * ρ ^ 4) = (1 / 20 : ℝ) * ρ ^ 6 := by ring
        have heq2 : ((23 / 100 : ℝ) * ρ ^ 3) ^ 2 = (529 / 10000 : ℝ) * ρ ^ 6 := by ring
        linarith only [heq1, heq2, hr6_nn]
      exact le_trans hcs (le_trans hprod hnum)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
  have hc_pos : 0 < c := by linarith only [hc0]
  have homc_pos : 0 < 1 - c := by linarith only [hc_le_half]
  have hm0 : 0 ≤ m := by linarith only [hm_gt, sq_nonneg ρ]
  have hA2_ub := zone2A2_collar_ub hc0 hc_le_half
  have hB3_ub := zone2B3_collar_ub hc0 hc_le_half
  have hA2_nn : 0 ≤ zone2A2 c := by
    unfold zone2A2
    exact mul_nonneg (by norm_num) (add_nonneg (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg homc_pos.le _))
  have hB3_nn : 0 ≤ zone2B3 c := by unfold zone2B3; positivity
  have hZ2_nn : 0 ≤ E (fun x => Z x ^ 2) := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
  have hZ3_nn : 0 ≤ E (fun x => |Z x| ^ 3) := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity
  have ht2 : zone2A2 c * E (fun x => Z x ^ 2) ≤
      (Real.sqrt 2 / 2) * (1 + (3 / 16 : ℝ) * m) * ((ρ ^ 2 / 4) * (1 - (49 / 100 : ℝ) * m)) :=
    mul_le_mul hA2_ub hZ2_ub hZ2_nn (by positivity)
  have ht3 : zone2B3 c * E (fun x => |Z x| ^ 3) ≤ (2 * m) * ((23 / 100 : ℝ) * ρ ^ 3) :=
    mul_le_mul hB3_ub hZ3_ub hZ3_nn (by positivity)
  have ht4 : (9 / 5 : ℝ) * E (fun x => Z x ^ 4) ≤ (9 / 5 : ℝ) * ((1 / 5 : ℝ) * ρ ^ 4) :=
    mul_le_mul_of_nonneg_left hZ4_ub (by norm_num)
  have ht6 : 96 * E (fun x => Z x ^ 6) ≤ 96 * ((7 / 16 : ℝ) * ρ ^ 6) :=
    mul_le_mul_of_nonneg_left hZ6_ub (by norm_num)
  have hs2_lo : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have ht2' : (Real.sqrt 2 / 2) * (1 + (3 / 16 : ℝ) * m) * ((ρ ^ 2 / 4) * (1 - (49 / 100 : ℝ) * m)) ≤
      (Real.sqrt 2 / 8) * ρ ^ 2 - (53 / 1000 : ℝ) * m * ρ ^ 2 := by
    have hprod_m : (1 + (3 / 16 : ℝ) * m) * (1 - (49 / 100 : ℝ) * m) ≤ 1 - (3 / 10 : ℝ) * m := by
      have hid : (1 + (3 / 16 : ℝ) * m) * (1 - (49 / 100 : ℝ) * m) =
          1 - (121 / 400 : ℝ) * m - (147 / 1600 : ℝ) * m ^ 2 := by ring
      have hm2_nn : 0 ≤ m ^ 2 := sq_nonneg m
      linarith only [hid, hm0, hm2_nn]
    have hr2_nn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    have hmul : (Real.sqrt 2 / 8) * ρ ^ 2 * ((1 + (3 / 16 : ℝ) * m) * (1 - (49 / 100 : ℝ) * m)) ≤
        (Real.sqrt 2 / 8) * ρ ^ 2 * (1 - (3 / 10 : ℝ) * m) :=
      mul_le_mul_of_nonneg_left hprod_m (by positivity)
    have hcoeff : (53 / 1000 : ℝ) ≤ (Real.sqrt 2 / 8) * (3 / 10) := by linarith only [hs2_lo]
    have hcoeff_m : (53 / 1000 : ℝ) * (m * ρ ^ 2) ≤ (Real.sqrt 2 / 8) * (3 / 10) * (m * ρ ^ 2) :=
      mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hm0 hr2_nn)
    have heq1 : (Real.sqrt 2 / 2) * (1 + (3 / 16 : ℝ) * m) * ((ρ ^ 2 / 4) * (1 - (49 / 100 : ℝ) * m)) =
        (Real.sqrt 2 / 8) * ρ ^ 2 * ((1 + (3 / 16 : ℝ) * m) * (1 - (49 / 100 : ℝ) * m)) := by ring
    have heq2 : (Real.sqrt 2 / 8) * ρ ^ 2 * (1 - (3 / 10 : ℝ) * m) =
        (Real.sqrt 2 / 8) * ρ ^ 2 - (Real.sqrt 2 / 8) * (3 / 10) * (m * ρ ^ 2) := by ring
    linarith only [heq1, heq2, hmul, hcoeff_m]
  have ht3' : (2 * m) * ((23 / 100 : ℝ) * ρ ^ 3) ≤ (29 / 1000 : ℝ) * m * ρ ^ 2 := by
    have h1 : 2 * (23 / 100 : ℝ) * ρ ≤ 29 / 1000 := by linarith only [hρ1]
    have hmr2 : 0 ≤ m * ρ ^ 2 := mul_nonneg hm0 (sq_nonneg ρ)
    calc (2 * m) * ((23 / 100 : ℝ) * ρ ^ 3)
        = (2 * (23 / 100 : ℝ) * ρ) * (m * ρ ^ 2) := by ring
      _ ≤ (29 / 1000 : ℝ) * (m * ρ ^ 2) := mul_le_mul_of_nonneg_right h1 hmr2
      _ = (29 / 1000 : ℝ) * m * ρ ^ 2 := by ring
  have ht46 : (9 / 5 : ℝ) * ((1 / 5 : ℝ) * ρ ^ 4) + 96 * ((7 / 16 : ℝ) * ρ ^ 6) ≤ (53 / 100 : ℝ) * ρ ^ 4 := by
    have hr2_le : ρ ^ 2 ≤ 1 / 256 := by nlinarith only [hρ0, hρ1]
    have hr4_nn : 0 ≤ ρ ^ 4 := pow_nonneg hρ0.le 4
    have h64 : ρ ^ 6 ≤ (1 / 256 : ℝ) * ρ ^ 4 := by
      calc ρ ^ 6 = ρ ^ 2 * ρ ^ 4 := by ring
        _ ≤ (1 / 256 : ℝ) * ρ ^ 4 := mul_le_mul_of_nonneg_right hr2_le hr4_nn
    linarith only [h64, hr4_nn]
  have hLHS_lt : SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
      (Real.sqrt 2 / 8) * ρ ^ 2 := by
    have hm_gain : (53 / 100 : ℝ) * ρ ^ 4 < (53 / 1000 - 29 / 1000 : ℝ) * m * ρ ^ 2 := by
      have hr2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
      have h1 : (23 / 1000 : ℝ) * (24 * ρ ^ 2) < (53 / 1000 - 29 / 1000 : ℝ) * m := by
        linarith only [hm_gt, hm0]
      have h2 : (23 / 1000 : ℝ) * (24 * ρ ^ 2) * ρ ^ 2 < (53 / 1000 - 29 / 1000 : ℝ) * m * ρ ^ 2 :=
        mul_lt_mul_of_pos_right h1 hr2_pos
      have heq : (23 / 1000 : ℝ) * (24 * ρ ^ 2) * ρ ^ 2 = (552 / 1000 : ℝ) * ρ ^ 4 := by ring
      have hr4_nn : 0 ≤ ρ ^ 4 := pow_nonneg hρ0.le 4
      linarith only [h2, heq, hr4_nn]
    linarith only [hE_pt, ht2, ht2', ht3, ht3', ht4, ht6, ht46, hm_gain]
  have hrhs_lb : (Real.sqrt 2 / 8) * ρ ^ 2 ≤
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
    rw [rhs_eq_sqrt2_sub_D hrho_abs]
    have hphi := phi_ge_partial hrho_abs
    have hD_phi : Real.sqrt 2 - Spec.D ρ = Real.sqrt 2 * phi ρ := by
      unfold phi
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs2]
    rw [hD_phi]
    have hc1_eq : (c1 : ℝ) * ρ ^ 2 ≤ phi ρ := by
      have hc2_nn : 0 ≤ (c2 : ℝ) * ρ ^ 4 := by unfold c2; positivity
      have hc3_nn : 0 ≤ (c3 : ℝ) * ρ ^ 6 := by unfold c3; positivity
      linarith only [hphi, hc2_nn, hc3_nn]
    have hc1_val : (c1 : ℝ) = 1 / 8 := by unfold c1; norm_num
    rw [hc1_val] at hc1_eq
    nlinarith only [hc1_eq, Real.sqrt_nonneg 2]
  linarith only [hLHS_lt, hrhs_lb]

/-! ## 5. Zone 3b Dictator (`a = 1`), Zone 3c Near-Dictator (`9/10 < a < 1`), & Zone 3d Bulk (`a ≤ 9/10`) -/

private theorem zone3b_dictator_of_maxFc1_eq_one {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (ha : maxFc1 f = 1) :
    IsDictator f := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_maxFc1 f
  rw [ha] at hi₀
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hi₀.symm with hpos | hneg
  · exact ⟨i₀, Or.inl (eq_sgn_of_fc_singleton_eq_one hf hpos)⟩
  · have hnf : IsBoolean (fun x => -f x) := fun x => by
      rcases hf x with h | h <;> simp [h]
    have hfc_neg : fc (fun x => -f x) {i₀} = 1 := by
      unfold fc
      have hfun : (fun x => -f x * chi {i₀} x) = fun x => (-1 : ℝ) * (f x * chi {i₀} x) := by
        funext x; ring
      rw [hfun, E_smul]
      change (-1 : ℝ) * fc f {i₀} = 1
      rw [hneg]; norm_num
    have heq := eq_sgn_of_fc_singleton_eq_one hnf hfc_neg
    refine ⟨i₀, Or.inr fun x => ?_⟩
    linarith [heq x]

private theorem dictator_equality {n : ℕ} (ρ : ℝ) {f : (Fin n → Bool) → ℝ} (hf : IsDictator f) :
    E f = 0 ∧ E (fun x => Spec.D (T ρ f x)) = Spec.D ρ := by
  obtain ⟨_, hbal⟩ := hf.isBoolean_and_balanced
  refine ⟨hbal, ?_⟩
  have hT : ∀ x, Spec.D (T ρ f x) = Spec.D ρ := by
    intro x
    obtain ⟨i, hi | hi⟩ := hf
    · have hfe : f = fun y => sgn (y i) := funext hi
      rw [hfe, T_sgn]
      rcases sgn_eq_or (x i) with hxi | hxi <;> simp [hxi, D_neg]
    · have hfe : f = fun y => (-1 : ℝ) * sgn (y i) := by ext y; rw [hi y]; ring
      rw [hfe, T_smul, T_sgn]
      rcases sgn_eq_or (x i) with hxi | hxi <;> simp [hxi, D_neg]
  simp_rw [hT]
  exact E_const _

private theorem zone3c_near_dictator_core {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hmu_le : |2 * E g - 1| ≤ 24 * ρ ^ 2)
    (ha_gt : 9 / 10 < maxFc1 (fun y => 2 * g y - 1))
    (ha_lt : maxFc1 (fun y => 2 * g y - 1) < 1) :
    SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set f : (Fin n → Bool) → ℝ := fun y => 2 * g y - 1
  have hf : IsBoolean f := isBoolean_two_mul_sub_one hg
  have hfb : IsBounded f := fun y => by rcases hf y with h | h <;> simp [h]
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hEf : E f = 2 * E g - 1 := by
    have hfun : f = fun y => 2 * g y + (-1) * 1 := by funext y; dsimp [f]; ring
    rw [hfun, E_add, E_smul, E_const]; ring
  set μ := E f
  have hμ_rho : |μ| ≤ 24 * ρ ^ 2 := by rwa [hEf]
  set α := 1 - maxFc1 f
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α ≤ 1 / 10 := by dsimp [α]; linarith
  obtain ⟨hμ_α, ⟨δ, hδ, hm2_le, hm2_nn⟩, hvar⟩ :=
    near_dictator_delta_and_varU2 hn hρ0 hρ1 hf ha_gt ha_lt
  set m2Ub := μ ^ 2 + ρ ^ 2 - ρ ^ 2 * (1 - ρ ^ 2) * δ
  set varU2 :=
    2 * (3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2))) ^ 2 +
      8 * ρ ^ 6 * α + 4 * ρ ^ 2 * μ ^ 2 + 4 * ρ ^ 4 * α
  have hcert := zone3_near_dictator_cert_sound hρ0 hρ1 hα0 hα1 hμ_rho hμ_α hδ hm2_nn
  dsimp only at hcert
  set m := E (fun x => T ρ f x ^ 2)
  have hm0 : 0 ≤ m := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
  have hm2Ub_ub : m2Ub ≤ 1 / 16 := by
    have hμ_ub : |μ| ≤ 3 / 32 := by nlinarith
    have hμ2 : μ ^ 2 ≤ (3 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg μ) hμ_ub 2
    have hr2 : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hρ0.le hρ1 2
    have h1mr2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    have hξ : 0 ≤ 2 - α - Real.sqrt (3 * α) := by
      have hs : Real.sqrt (3 * α) ≤ 6 / 10 := by
        rw [Real.sqrt_le_iff]; constructor <;> linarith
      linarith
    have hδ0 : 0 ≤ δ := le_trans (mul_nonneg hα0.le hξ) hδ
    have : 0 ≤ ρ ^ 2 * (1 - ρ ^ 2) * δ := by positivity
    dsimp [m2Ub]; linarith
  have hm_le_ub : m ≤ m2Ub := hm2_le
  have hm16 : m ≤ 1 / 16 := le_trans hm_le_ub hm2Ub_ub
  have hpt : ∀ x, omega m + omegaDeriv m * (T ρ f x ^ 2 - m) -
      27 / 100 * (T ρ f x ^ 2 - m) ^ 2 ≤ Spec.D (T ρ f x) := by
    intro x
    have hT := abs_T_le_one hrho_abs hfb x
    have hT2_ub : T ρ f x ^ 2 ≤ 1 := by
      rw [← sq_abs (T ρ f x)]
      simpa using pow_le_pow_left₀ (abs_nonneg _) hT 2
    rw [D_eq_omega_sq]
    exact omega_quadratic_minorant hm0 hm16 (sq_nonneg _) hT2_ub
  have hE_pt := E_mono hpt
  have hE_diff : E (fun x => T ρ f x ^ 2 - m) = 0 := by
    have hfun : (fun x => T ρ f x ^ 2 - m) = fun x => T ρ f x ^ 2 + (-m) * 1 := by
      funext x; ring
    rw [hfun, E_add, E_smul, E_const]; dsimp [m]; ring
  have hE_lhs : E (fun x => omega m + omegaDeriv m * (T ρ f x ^ 2 - m) -
      27 / 100 * (T ρ f x ^ 2 - m) ^ 2) =
      omega m - (27 / 100 : ℝ) * Var (fun x => T ρ f x ^ 2) := by
    have hfun : (fun x => omega m + omegaDeriv m * (T ρ f x ^ 2 - m) -
        27 / 100 * (T ρ f x ^ 2 - m) ^ 2) =
        fun x => omega m + omegaDeriv m * (T ρ f x ^ 2 - m) +
          (-(27 / 100 : ℝ)) * (T ρ f x ^ 2 - m) ^ 2 := by
      funext x; ring
    have hvar_eq : E (fun x => (T ρ f x ^ 2 - m) ^ 2) = Var (fun x => T ρ f x ^ 2) := by
      have hsq : (fun x => (T ρ f x ^ 2 - m) ^ 2) =
          fun x => (T ρ f x ^ 2) ^ 2 + (-2 * m) * T ρ f x ^ 2 + m ^ 2 * 1 := by
        funext x; ring
      rw [hsq, E_add, E_add, E_smul, E_smul, E_const]
      unfold Var
      dsimp [m]
      ring
    rw [hfun, E_add, E_add, E_const, E_smul, E_smul, hE_diff, hvar_eq]
    ring
  rw [hE_lhs] at hE_pt
  have hm_omega : omega m2Ub ≤ omega m := by
    have hsub := omega_sub_ge hm0 hm_le_ub (by linarith)
    have hden_pos : 0 ≤ (m2Ub - m) / (4 * Real.sqrt 2) :=
      div_nonneg (sub_nonneg.mpr hm_le_ub) (by positivity)
    linarith
  have hD_lb : omega m2Ub - (27 / 100 : ℝ) * varU2 ≤ E (fun x => Spec.D (T ρ f x)) := by
    linarith
  rw [s1_diff_eq_D_diff hrho_abs hg, rhs_eq_sqrt2_sub_D hrho_abs]
  change Spec.D μ - E (fun x => Spec.D (T ρ f x)) < Real.sqrt 2 - Spec.D ρ
  rw [D_eq_omega_sq μ, D_eq_omega_sq ρ]
  linarith

private theorem zone3d_bulk_core {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hmu_le : |2 * E g - 1| ≤ 24 * ρ ^ 2)
    (ha_le : maxFc1 (fun y => 2 * g y - 1) ≤ 9 / 10) :
    SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set f : (Fin n → Bool) → ℝ := fun y => 2 * g y - 1
  have hf : IsBoolean f := isBoolean_two_mul_sub_one hg
  have hfb : IsBounded f := fun y => by rcases hf y with h | h <;> simp [h]
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hEf : E f = 2 * E g - 1 := by
    have hfun : f = fun y => 2 * g y + (-1) * 1 := by funext y; dsimp [f]; ring
    rw [hfun, E_add, E_smul, E_const]; ring
  set μ := E f
  set W := W1 f
  set a := maxFc1 f
  have hμ_rho : |μ| ≤ 24 * ρ ^ 2 := by rwa [hEf]
  have ha0 : 0 ≤ a := maxFc1_nonneg f
  have hW0 : 0 ≤ W := W1_nonneg f
  have hWa := a_sq_le_W1 hf
  have hW1 : W ≤ 1 := by linarith [sq_nonneg μ]
  have hW_sec := W1_le_one_sub_a_add_a_sq hn hf
  have hW_sqrt3 := W1_le_a_sq_add_sqrt3 hn hf
  dsimp only at hWa hW_sec hW_sqrt3
  have hcert := zone3_bulk_mono_closure a W ha0 ha_le hW0 hW1
  have hscalar : (5 / 128 : ℝ) * zone3Eu4MR2 ρ a W |μ| +
      (21 / 1024 : ℝ) * zone3Eu6MR2 ρ a W |μ| +
      tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|) <
      zone3BulkGainExact ρ a W |μ| := by
    rcases hcert with h1 | h2 | h3 | ⟨h4a, h4b⟩ | h5
    · exfalso; linarith [hWa.1]
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith [fkn_bulk_lb hn hf ha_le h4a]
    · exact h5 ρ μ hρ0 hρ1 hμ_rho
  -- Relate `zone3DeltaRemEff` to `1 - W`
  have hdel_eff_le : zone3DeltaRemEff a W |μ| ≤ 1 - W := by
    unfold zone3DeltaRemEff zone3DeltaRem zone3FknLb
    refine max_le (max_le (by linarith) (by nlinarith [sq_nonneg μ])) ?_
    rcases le_or_gt W (a ^ 2) with hWa_le | hWa_lt
    · rw [max_eq_left (by linarith)]
      linarith
    · rw [max_eq_right (by linarith)]
      exact fkn_bulk_lb hn hf ha_le hWa_lt
  have hT2_le : E (fun x => T ρ f x ^ 2) - μ ^ 2 - ρ ^ 2 ≤
      -ρ ^ 2 * ((1 - ρ ^ 2) * zone3DeltaRemEff a W |μ| + ρ ^ 2 * μ ^ 2) := by
    have hU2_var : E (fun x => (T ρ f x - μ) ^ 2) = E (fun x => T ρ f x ^ 2) - μ ^ 2 := by
      have hfun : (fun x => (T ρ f x - μ) ^ 2) =
          fun x => T ρ f x ^ 2 + (-2 * μ) * T ρ f x + μ ^ 2 * 1 := by
        funext x; ring
      rw [hfun, E_add, E_add, E_smul, E_smul, E_const, E_T]
      dsimp [μ]; ring
    have hU2_le := E_T_sub_E_sq_le hrho_abs f
    rw [remEnergy_of_isBoolean hf] at hU2_le
    have h1mr2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    calc E (fun x => T ρ f x ^ 2) - μ ^ 2 - ρ ^ 2
        = E (fun x => (T ρ f x - μ) ^ 2) - ρ ^ 2 := by rw [hU2_var]
      _ ≤ ρ ^ 2 * (W + ρ ^ 2 * (1 - μ ^ 2 - W)) - ρ ^ 2 := by linarith
      _ = -ρ ^ 2 * ((1 - ρ ^ 2) * (1 - W) + ρ ^ 2 * μ ^ 2) := by ring
      _ ≤ -ρ ^ 2 * ((1 - ρ ^ 2) * zone3DeltaRemEff a W |μ| + ρ ^ 2 * μ ^ 2) := by
          have h1 : (1 - ρ ^ 2) * zone3DeltaRemEff a W |μ| ≤ (1 - ρ ^ 2) * (1 - W) :=
            mul_le_mul_of_nonneg_left hdel_eff_le h1mr2
          have h2 : (1 - ρ ^ 2) * zone3DeltaRemEff a W |μ| + ρ ^ 2 * μ ^ 2 ≤
              (1 - ρ ^ 2) * (1 - W) + ρ ^ 2 * μ ^ 2 := by linarith only [h1]
          have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ρ)
          linarith only [h3]
  have hE_phi_ub : E (fun x => phi (T ρ f x)) ≤
      (c1 : ℝ) * E (fun x => T ρ f x ^ 2) + c2 * E (fun x => T ρ f x ^ 4) +
        c3 * E (fun x => T ρ f x ^ 6) + tau3 * E (fun x => T ρ f x ^ 6) := by
    have hpt : ∀ x, phi (T ρ f x) ≤
        (c1 : ℝ) * T ρ f x ^ 2 + c2 * T ρ f x ^ 4 + c3 * T ρ f x ^ 6 + tau3 * T ρ f x ^ 6 :=
      fun x => phi_le_partial_add_tail (abs_T_le_one hrho_abs hfb x)
    have h := E_mono hpt
    simp only [E_add, E_smul] at h
    exact h
  have hμ_abs_le : |μ| ≤ 1 := by
    have : |E f| ≤ 1 := by
      have : E f ^ 2 ≤ 1 := by linarith [hWa.2]
      rw [← sq_abs] at this
      nlinarith [abs_nonneg (E f)]
    exact this
  have hphi_μ := phi_ge_partial hμ_abs_le
  have hphi_ρ := phi_ge_partial hrho_abs
  have hT4_le := E_T_pow4_sub_mu4_le hρ0 hρ1 hf
  have hT6_le := E_T_pow6_sub_mu6_le hρ0 hρ1 hf
  dsimp only at hT4_le hT6_le
  have hc1_eq : (c1 : ℝ) = 1 / 8 := by unfold c1; norm_num
  have hc2_eq : (c2 : ℝ) = 5 / 128 := by unfold c2; norm_num
  have hc3_eq : (c3 : ℝ) = 21 / 1024 := by unfold c3; norm_num
  have htau0 : 0 ≤ tau3 := tau3_nonneg_le_tauU.1
  have hr2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hnet_lt : E (fun x => phi (T ρ f x)) - phi μ - phi ρ < 0 := by
    have hc1_term : (c1 : ℝ) * (E (fun x => T ρ f x ^ 2) - μ ^ 2 - ρ ^ 2) ≤
        -ρ ^ 2 * zone3BulkGainExact ρ a W |μ| := by
      rw [hc1_eq]
      unfold zone3BulkGainExact
      rw [sq_abs]
      linarith only [hT2_le]
    have hc2_term : (c2 : ℝ) * (E (fun x => T ρ f x ^ 4) - μ ^ 4) ≤
        ρ ^ 2 * ((5 / 128 : ℝ) * zone3Eu4MR2 ρ a W |μ|) := by
      rw [hc2_eq]
      change (E fun x => T ρ f x ^ 4) - μ ^ 4 ≤ ρ ^ 2 * zone3Eu4MR2 ρ a W |μ| at hT4_le
      have h1 := mul_le_mul_of_nonneg_left hT4_le (by norm_num : (0 : ℝ) ≤ 5 / 128)
      linarith only [h1]
    have hc3_term : (c3 : ℝ) * (E (fun x => T ρ f x ^ 6) - μ ^ 6) ≤
        ρ ^ 2 * ((21 / 1024 : ℝ) * zone3Eu6MR2 ρ a W |μ|) := by
      rw [hc3_eq]
      change (E fun x => T ρ f x ^ 6) - μ ^ 6 ≤ ρ ^ 2 * zone3Eu6MR2 ρ a W |μ| at hT6_le
      have h1 := mul_le_mul_of_nonneg_left hT6_le (by norm_num : (0 : ℝ) ≤ 21 / 1024)
      linarith only [h1]
    have htau_term : tau3 * E (fun x => T ρ f x ^ 6) ≤
        ρ ^ 2 * (tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|)) := by
      change (E fun x => T ρ f x ^ 6) - μ ^ 6 ≤ ρ ^ 2 * zone3Eu6MR2 ρ a W |μ| at hT6_le
      have h1 : E (fun x => T ρ f x ^ 6) ≤ μ ^ 6 + ρ ^ 2 * zone3Eu6MR2 ρ a W |μ| := by
        linarith only [hT6_le]
      have h2 : tau3 * E (fun x => T ρ f x ^ 6) ≤
          tau3 * (μ ^ 6 + ρ ^ 2 * zone3Eu6MR2 ρ a W |μ|) := mul_le_mul_of_nonneg_left h1 htau0
      have heq : tau3 * (μ ^ 6 + ρ ^ 2 * zone3Eu6MR2 ρ a W |μ|) =
          ρ ^ 2 * (tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|)) := by
        field_simp [hr2_pos.ne']
      linarith only [h2, heq]
    have hc2_drop : 0 ≤ (c2 : ℝ) * ρ ^ 4 := by rw [hc2_eq]; positivity
    have hc3_drop : 0 ≤ (c3 : ℝ) * ρ ^ 6 := by rw [hc3_eq]; positivity
    have hcomb : E (fun x => phi (T ρ f x)) - phi μ - phi ρ ≤
        ρ ^ 2 * ((5 / 128 : ℝ) * zone3Eu4MR2 ρ a W |μ| +
          (21 / 1024 : ℝ) * zone3Eu6MR2 ρ a W |μ| +
          tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|) -
          zone3BulkGainExact ρ a W |μ|) := by
      linarith only [hE_phi_ub, hphi_μ, hphi_ρ, hc1_term, hc2_term, hc3_term, htau_term, hc2_drop, hc3_drop]
    have hrhs_neg : ρ ^ 2 * ((5 / 128 : ℝ) * zone3Eu4MR2 ρ a W |μ| +
        (21 / 1024 : ℝ) * zone3Eu6MR2 ρ a W |μ| +
        tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|) -
        zone3BulkGainExact ρ a W |μ|) < 0 :=
      mul_neg_of_pos_of_neg hr2_pos (sub_neg.mpr hscalar)
    linarith only [hcomb, hrhs_neg]
  -- Convert `phi` inequality back to `Spec.D` and `s1`
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hD_phi : ∀ t, Spec.D t = Real.sqrt 2 * (1 - phi t) := by
    intro t; unfold phi; field_simp [hs2_pos.ne']; ring
  have hED_phi : E (fun x => Spec.D (T ρ f x)) =
      Real.sqrt 2 * (1 - E (fun x => phi (T ρ f x))) := by
    have hfun : (fun x => Spec.D (T ρ f x)) =
        fun x => Real.sqrt 2 * 1 + (-Real.sqrt 2) * phi (T ρ f x) := by
      funext x; rw [hD_phi]; ring
    rw [hfun, E_add, E_smul, E_smul, E_const]
    ring
  rw [s1_diff_eq_D_diff hrho_abs hg, rhs_eq_sqrt2_sub_D hrho_abs]
  change Spec.D μ - E (fun x => Spec.D (T ρ f x)) < Real.sqrt 2 - Spec.D ρ
  rw [hD_phi μ, hD_phi ρ, hED_phi]
  have h1 := mul_lt_mul_of_pos_left hnet_lt hs2_pos
  linarith only [h1]

/-! ## 6. Unified `IsZeroOne` Core Theorem & `MflConj39.Conj39At` Export -/

/-- Core inequality for `{0, 1}`-valued functions with `0 < E g ≤ 1/2` and `0 < ρ ≤ 1/16`:
    `s₁(E g) - E[s₁(T_ρ g)] ≤ √2 - (√((1-ρ)/2) + √((1+ρ)/2))`,
    with equality if and only if `2 g - 1` is a dictator. -/
theorem smallRhoV2_zeroOne_core {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 0 < E g) (hc1 : E g ≤ 1 / 2) :
    (SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) ≤
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2))) ∧
    (SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) ↔
      IsDictator (fun y => 2 * g y - 1)) := by
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hstrict_to_pair :
      SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
        Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) →
      (SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) ≤
        Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2))) ∧
      (SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
        Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) ↔
        IsDictator (fun y => 2 * g y - 1)) := by
    intro hlt
    refine ⟨hlt.le, ⟨fun heq => absurd heq hlt.ne, fun hdict => ?_⟩⟩
    obtain ⟨hbal, hET⟩ := dictator_equality ρ hdict
    have hdiff := s1_diff_eq_D_diff hrho_abs hg
    have hrhs := rhs_eq_sqrt2_sub_D hrho_abs
    dsimp only at hdiff
    rw [hbal, D_zero, hET] at hdiff
    linarith
  rcases le_or_gt (E g) (533 / 10000) with hZ1 | hgtZ1
  · exact hstrict_to_pair (zone1_core hρ0 hρ1 hg hc0 hZ1)
  · rcases le_or_gt (E g) (35 / 100) with hZ2a | hgtZ2a
    · exact hstrict_to_pair (zone2a_core hρ0 hρ1 hg hgtZ1.le hZ2a)
    · rcases le_or_gt (E g) (29 / 64) with hZ2b | hgtZ2b
      · exact hstrict_to_pair (zone2b_core hρ0 hρ1 hg hgtZ2a.le hZ2b)
      · rcases lt_or_ge (E g) (1 / 2 - 12 * ρ ^ 2) with hZ3a | hZ3bcd
        · exact hstrict_to_pair (zone3a_collar_core hρ0 hρ1 hg hgtZ2b.le hZ3a)
        · have hmu_le : |2 * E g - 1| ≤ 24 * ρ ^ 2 :=
            (zone3_c_mu_collar hρ0 hρ1 hgtZ2b.le hc1).1.mpr hZ3bcd
          set f : (Fin n → Bool) → ℝ := fun y => 2 * g y - 1
          have hf : IsBoolean f := isBoolean_two_mul_sub_one hg
          have ha_le1 : maxFc1 f ≤ 1 := by
            have h := (a_sq_le_W1 hf).1
            have hW := (a_sq_le_W1 hf).2
            nlinarith [maxFc1_nonneg f, sq_nonneg (E f)]
          rcases eq_or_lt_of_le ha_le1 with ha_eq1 | ha_lt1
          · have hdict : IsDictator f := zone3b_dictator_of_maxFc1_eq_one hn hf ha_eq1
            obtain ⟨hbal, hET⟩ := dictator_equality ρ hdict
            have hdiff := s1_diff_eq_D_diff hrho_abs hg
            have hrhs := rhs_eq_sqrt2_sub_D hrho_abs
            dsimp only at hdiff
            rw [hbal, D_zero, hET] at hdiff
            have heq : SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
                Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
              linarith
            exact ⟨heq.le, ⟨fun _ => hdict, fun _ => heq⟩⟩
          · rcases lt_or_ge (9 / 10 : ℝ) (maxFc1 f) with hZ3c | hZ3d
            · exact hstrict_to_pair (zone3c_near_dictator_core hn hρ0 hρ1 hg hmu_le hZ3c ha_lt1)
            · exact hstrict_to_pair (zone3d_bulk_core hn hρ0 hρ1 hg hmu_le hZ3d)

/-- Signed `QStab.Spec.D` form of the Small-Rho v2 core theorem for `0 < ρ ≤ 1/16`, `1 ≤ n`,
    `IsZeroOne g`, `0 < E g ≤ 1/2`:
    `Spec.D ρ - E[Spec.D(T_ρ (2g - 1))] ≤ √2 - Spec.D(E (2g - 1))`,
    with equality iff `2g - 1` is a dictator. -/
theorem smallRhoV2_core_ineq {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 0 < E g) (hc1 : E g ≤ 1 / 2) :
    (Spec.D ρ - E (fun x => Spec.D (T ρ (fun y => 2 * g y - 1) x)) ≤
      Real.sqrt 2 - Spec.D (E (fun y => 2 * g y - 1))) ∧
    (Spec.D ρ - E (fun x => Spec.D (T ρ (fun y => 2 * g y - 1) x)) =
      Real.sqrt 2 - Spec.D (E (fun y => 2 * g y - 1)) ↔
      IsDictator (fun y => 2 * g y - 1)) := by
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcore := smallRhoV2_zeroOne_core hn hρ0 hρ1 hg hc0 hc1
  rw [s1_diff_eq_D_diff hrho_abs hg, rhs_eq_sqrt2_sub_D hrho_abs] at hcore
  rcases hcore with ⟨hle, heq⟩
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h; exact heq.mp (by linarith)
  · intro h; linarith [heq.mpr h]

/-- Full Conjecture 3.9 (`MflConj39.Conj39At n ρ`) for `1 ≤ n` and `0 < |ρ| ≤ 1/16`. -/
theorem conj39At_smallRhoV2 {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| ≤ 1 / 16) :
    MflConj39.Conj39At n ρ := by
  suffices hpos : ∀ r : ℝ, 0 < r → r ≤ 1 / 16 → MflConj39.Conj39At n r by
    rcases le_or_gt 0 ρ with h0 | h0
    · rw [abs_of_nonneg h0] at hρ0 hρ1
      exact hpos ρ hρ0 hρ1
    · rw [abs_of_neg h0] at hρ0 hρ1
      exact (MflConj39.conj39At_neg_iff n ρ).mp (hpos (-ρ) hρ0 hρ1)
  intro r hr0 hr1
  have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_r : |r| = r := abs_of_pos hr0
  have hrhs_pos : 0 < bFun (1 / 2) - bFun ((1 - |r|) / 2) := by
    rw [bFun_half_eq, bFun_one_sub_abs_div_two hr_abs, habs_r]
    have hlt := D_lt_sqrt_two (t := r) (by rw [habs_r]; exact hr0) hr_abs
    linarith
  have hmain : ∀ g : (Fin n → Bool) → Bool,
      tsallisHalfMI r g ≤ bFun (1 / 2) - bFun ((1 - |r|) / 2) ∧
      (tsallisHalfMI r g = bFun (1 / 2) - bFun ((1 - |r|) / 2) →
        isDictator g ∨ isAntiDictator g) := by
    intro g
    set gr : (Fin n → Bool) → ℝ := MflConj39.boolToReal g
    have hgr_zo : IsZeroOne gr := fun x => MflConj39.boolToReal_zero_or_one g x
    have hgr_nn : 0 ≤ E gr := by
      rw [← E_const (ι := Fin n) 0]
      exact E_mono fun x => (isUnitInterval_of_isZeroOne hgr_zo x).1
    have hgr_le1 : E gr ≤ 1 := by
      rw [← E_const (ι := Fin n) 1]
      exact E_mono fun x => (isUnitInterval_of_isZeroOne hgr_zo x).2
    have hmi_eq : tsallisHalfMI r g =
        2 * (SmallRhoV2Zone2.s1 (E gr) - E (fun x => SmallRhoV2Zone2.s1 (T r gr x))) := by
      unfold tsallisHalfMI
      simp_rw [← E_eq_boolExpect, ← T_eq_noiseOp]
      have hsub1 : bFun (E gr) = 2 * SmallRhoV2Zone2.s1 (E gr) := rfl
      have hsub2 : E (fun x => bFun (T r gr x)) = 2 * E (fun x => SmallRhoV2Zone2.s1 (T r gr x)) := by
        have hfun : (fun x => bFun (T r gr x)) = fun x => 2 * SmallRhoV2Zone2.s1 (T r gr x) := rfl
        rw [hfun, E_smul]
      rw [hsub1, hsub2]
      ring
    have hrhs_eq : bFun (1 / 2) - bFun ((1 - |r|) / 2) =
        2 * (Real.sqrt 2 - (Real.sqrt ((1 - r) / 2) + Real.sqrt ((1 + r) / 2))) := by
      rw [bFun_half_eq, bFun_one_sub_abs_div_two hr_abs, habs_r, D_eq_add_sqrt hr_abs]
      ring
    have hzero_case : E gr = 0 ∨ E gr = 1 →
        tsallisHalfMI r g ≤ bFun (1 / 2) - bFun ((1 - |r|) / 2) ∧
        (tsallisHalfMI r g = bFun (1 / 2) - bFun ((1 - |r|) / 2) →
          isDictator g ∨ isAntiDictator g) := by
      intro h01
      have hmi0 : tsallisHalfMI r g = 0 := by
        rw [hmi_eq]
        rcases h01 with h0 | h1
        · have hz : ∀ y, gr y = 0 := fun y => by
            rcases hgr_zo y with hy | hy
            · exact hy
            · exfalso
              have hlt := E_lt_of_le_of_lt (f := fun _ => (0 : ℝ)) (g := gr)
                (fun z => (isUnitInterval_of_isZeroOne hgr_zo z).1) y (by linarith)
              rw [E_const] at hlt
              linarith
          have hT0 : ∀ x, T r gr x = 0 := fun x => by
            have heq : gr = fun _ => (0 : ℝ) := funext hz
            rw [heq, T_const]
          simp [h0, hT0, SmallRhoV2Zone2.s1, E_const]
        · have ho : ∀ y, gr y = 1 := fun y => by
            rcases hgr_zo y with hy | hy
            · exfalso
              have hlt := E_lt_of_le_of_lt (f := gr) (g := fun _ => (1 : ℝ))
                (fun z => (isUnitInterval_of_isZeroOne hgr_zo z).2) y (by linarith)
              rw [E_const] at hlt
              linarith
            · exact hy
          have hT1 : ∀ x, T r gr x = 1 := fun x => by
            have heq : gr = fun _ => (1 : ℝ) := funext ho
            rw [heq, T_const]
          simp [h1, hT1, SmallRhoV2Zone2.s1, E_const]
      rw [hmi0]
      exact ⟨hrhs_pos.le, fun heq => absurd heq hrhs_pos.ne⟩
    have hs1_symm : ∀ p : ℝ, SmallRhoV2Zone2.s1 (1 - p) = SmallRhoV2Zone2.s1 p := by
      intro p; unfold SmallRhoV2Zone2.s1; rw [sub_sub_cancel]; ring
    have h2g_eq : (fun y => 2 * gr y - 1) = boolToSigned g := by
      funext y; exact (boolToSigned_eq_real g y).symm
    rcases eq_or_lt_of_le hgr_nn with h0 | hpos0
    · exact hzero_case (Or.inl h0.symm)
    · rcases eq_or_lt_of_le hgr_le1 with h1 | hlt1
      · exact hzero_case (Or.inr h1)
      · rcases le_or_gt (E gr) (1 / 2) with hle_half | hgt_half
        · obtain ⟨hle, heq_iff⟩ := smallRhoV2_zeroOne_core hn hr0 hr1 hgr_zo hpos0 hle_half
          rw [h2g_eq, ← isDictator_iff_qstab] at heq_iff
          rw [hmi_eq, hrhs_eq]
          refine ⟨by linarith, fun heq => heq_iff.mp (by linarith)⟩
        · set gr' : (Fin n → Bool) → ℝ := fun x => 1 - gr x
          have hgr'_zo : IsZeroOne gr' := fun x => by
            rcases hgr_zo x with h | h <;> [right; left] <;> dsimp [gr'] <;> linarith
          have hE_gr' : E gr' = 1 - E gr := by
            have hfun : gr' = fun x => (1 : ℝ) + (-1 : ℝ) * gr x := by
              funext x; dsimp [gr']; ring
            rw [hfun, E_add, E_const, E_smul]; ring
          have hpos' : 0 < E gr' := by linarith
          have hle_half' : E gr' ≤ 1 / 2 := by linarith
          have hT_gr' : ∀ x, T r gr' x = 1 - T r gr x := by
            intro x
            have hfun : gr' = fun y => (1 : ℝ) + (-1 : ℝ) * gr y := by
              funext y; dsimp [gr']; ring
            rw [hfun, T_add, T_const, T_smul]; ring
          have hdiff_symm : SmallRhoV2Zone2.s1 (E gr) - E (fun x => SmallRhoV2Zone2.s1 (T r gr x)) =
              SmallRhoV2Zone2.s1 (E gr') - E (fun x => SmallRhoV2Zone2.s1 (T r gr' x)) := by
            rw [← hs1_symm (E gr), ← hE_gr']
            congr 2
            funext x
            rw [hT_gr' x, hs1_symm]
          obtain ⟨hle, heq_iff⟩ := smallRhoV2_zeroOne_core hn hr0 hr1 hgr'_zo hpos' hle_half'
          have hneg_dict : IsDictator (fun y => 2 * gr' y - 1) ↔ IsDictator (boolToSigned g) := by
            have heq_neg : (fun y => 2 * gr' y - 1) = fun y => -boolToSigned g y := by
              funext y; dsimp [gr']; rw [← h2g_eq]; ring
            rw [heq_neg]
            constructor
            · rintro ⟨i, hi | hi⟩
              · exact ⟨i, Or.inr fun x => by linarith [hi x]⟩
              · exact ⟨i, Or.inl fun x => by linarith [hi x]⟩
            · rintro ⟨i, hi | hi⟩
              · exact ⟨i, Or.inr fun x => by linarith [hi x]⟩
              · exact ⟨i, Or.inl fun x => by linarith [hi x]⟩
          rw [hneg_dict, ← isDictator_iff_qstab] at heq_iff
          rw [hmi_eq, hdiff_symm, hrhs_eq]
          refine ⟨by linarith, fun heq => heq_iff.mp (by linarith)⟩
  refine ⟨fun g => (hmain g).1, fun _ _ _ g => ⟨(hmain g).2, fun hdict => ?_⟩⟩
  have hf_dict : IsDictator (boolToSigned g) := (isDictator_iff_qstab g).mp hdict
  obtain ⟨hbal, hET⟩ := dictator_equality r hf_dict
  have hgap := conj39_gap_eq_D hr_abs g
  rw [hET, hbal, D_zero, habs_r] at hgap
  rw [habs_r]
  linarith

end SmallRhoV2Core
