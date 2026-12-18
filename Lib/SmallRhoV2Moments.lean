/-
  Moment bounds for Conjecture 3.9 Door 3 v2 (`SmallRhoV2Moments`)
  covering Zone 3 (`E[(T_ρ f - μ)^4]`, `E[(T_ρ f - μ)^6]`, `E[(T_ρ f)^4] - μ^4`,
  `E[(T_ρ f)^6] - μ^6`) and Zone 2 (`zone2V1`, `zone2M3`, `zone2M4`, `zone2m3Half`,
  `zone2m4Half`, `zone2m5Half`, `zone2m6Half`, `zone2m8Neg`, `zone2m8Pos`)
  for all `0 < ρ ≤ 1/16`.
-/

import Lib.SmallRhoV2HC
import Lib.SmallRhoV2FKN
import Lib.SmallRhoV2Zone2
import Lib.SmallRhoV2Zone3
import Lib.SmallRhoV2Cross

namespace SmallRhoV2Moments

open QStab SmallRhoV2HC SmallRhoV2FKN SmallRhoV2Bellman SmallRhoV2Zone2 SmallRhoV2Zone3 SmallRhoV2Cross Finset

/-! ## 3. General `T_ρ f - E f` 4th and 6th Moment Bounds & Zone 3 Moments -/

section Zone3Moments

private lemma E_T_sub_E_pow4_gen {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (f : (Fin n → Bool) → ℝ) :
    let W := W1 f
    let del := remEnergy f
    let ell2 := Real.sqrt (Real.sqrt 3) * Real.sqrt W
    let rk2 := 3 * ρ * Real.sqrt del
    E (fun x => (T ρ f x - E f) ^ 4) ≤
      ρ ^ 4 * (E (fun x => deg1Part f x ^ 4) +
        4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
        6 * ell2 ^ 2 * rk2 ^ 2 +
        4 * ell2 * rk2 ^ 3 +
        rk2 ^ 4) := by
  intro W del ell2 rk2
  set L1 : (Fin n → Bool) → ℝ := deg1Part f
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have hdiff : ∀ x, T ρ f x - E f = ρ * L1 x + R x := fun x => by
    have := T_decomp_fourier ρ f x
    linarith only [this]
  have hexp : E (fun x => (T ρ f x - E f) ^ 4) =
      ρ ^ 4 * E (fun x => L1 x ^ 4) +
        4 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x) +
        6 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 2) +
        4 * ρ * E (fun x => L1 x * R x ^ 3) +
        E (fun x => R x ^ 4) := by
    have hfun : (fun x => (T ρ f x - E f) ^ 4) =
        fun x => ρ ^ 4 * L1 x ^ 4 + 4 * ρ ^ 3 * (L1 x ^ 3 * R x) +
          6 * ρ ^ 2 * (L1 x ^ 2 * R x ^ 2) + 4 * ρ * (L1 x * R x ^ 3) + R x ^ 4 := by
      funext x; rw [hdiff x]; ring
    rw [hfun, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul]
  have hrho3 : 3 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hL4 : E (fun x => |L1 x| ^ 4) ≤ ell2 ^ 4 := by
    have h4 := (E_deg1Part_pow4_le f).2.2
    have heq : (fun x => |L1 x| ^ 4) = fun x => L1 x ^ 4 := by
      funext x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hW_nn : 0 ≤ W := W1_nonneg f
    have hell2 : ell2 ^ 4 = 3 * W ^ 2 := by
      dsimp [ell2]
      rw [mul_pow, show Real.sqrt (Real.sqrt 3) ^ 4 = (Real.sqrt (Real.sqrt 3) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
          show Real.sqrt W ^ 4 = (Real.sqrt W ^ 2) ^ 2 by ring, Real.sq_sqrt hW_nn]
    rw [heq, hell2]; exact h4
  have hR4 : E (fun x => |R x| ^ 4) ≤ (ρ * rk2) ^ 4 := by
    have h4 := E_T_hiDegPart_pow4_le hrho3 f
    have heq : (fun x => |R x| ^ 4) = fun x => R x ^ 4 := by
      funext x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hdel_nn : 0 ≤ del := remEnergy_nonneg f
    have hrk2 : (ρ * rk2) ^ 4 = (3 * ρ ^ 2) ^ 4 * del ^ 2 := by
      dsimp [rk2]
      rw [show ρ * (3 * ρ * Real.sqrt del) = (3 * ρ ^ 2) * Real.sqrt del by ring,
          mul_pow, show Real.sqrt del ^ 4 = (Real.sqrt del ^ 2) ^ 2 by ring,
          Real.sq_sqrt hdel_nn]
    rw [heq, hrk2]; exact h4
  have ⟨h22, _, h13⟩ := E_pow4_cross_le (fun x => abs_nonneg (L1 x)) (fun x => abs_nonneg (R x))
    (by positivity) (by positivity) hL4 hR4
  have hL2R2 : E (fun x => L1 x ^ 2 * R x ^ 2) ≤ ρ ^ 2 * ell2 ^ 2 * rk2 ^ 2 := by
    have heq : (fun x => L1 x ^ 2 * R x ^ 2) = fun x => |L1 x| ^ 2 * |R x| ^ 2 := by
      funext x; rw [sq_abs, sq_abs]
    rw [heq]
    calc E (fun x => |L1 x| ^ 2 * |R x| ^ 2) ≤ ell2 ^ 2 * (ρ * rk2) ^ 2 := h22
      _ = ρ ^ 2 * ell2 ^ 2 * rk2 ^ 2 := by ring
  have hL1R3 : |E (fun x => L1 x * R x ^ 3)| ≤ ρ ^ 3 * ell2 * rk2 ^ 3 := by
    calc |E (fun x => L1 x * R x ^ 3)|
        ≤ E (fun x => |L1 x * R x ^ 3|) := E_abs_le_E_abs _
      _ = E (fun x => |L1 x| * |R x| ^ 3) := by
          congr 1; funext x; rw [abs_mul, abs_pow]
      _ ≤ ell2 * (ρ * rk2) ^ 3 := h13
      _ = ρ ^ 3 * ell2 * rk2 ^ 3 := by ring
  have hL3R : |E (fun x => L1 x ^ 3 * R x)| ≤
      ρ ^ 3 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) := by
    have h := E_deg1Part_cube_mul_T_hiDegPart_le ρ f
    rwa [abs_of_pos hρ0] at h
  have hR4_bound : E (fun x => R x ^ 4) ≤ ρ ^ 4 * rk2 ^ 4 := by
    have heq : (fun x => |R x| ^ 4) = fun x => R x ^ 4 := by
      funext x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [← heq]
    linarith [hR4, show (ρ * rk2) ^ 4 = ρ ^ 4 * rk2 ^ 4 by ring]
  have h2_b : 4 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x) ≤
      4 * ρ ^ 6 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) := by
    have hle := le_trans (le_abs_self _) hL3R
    calc 4 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x)
        ≤ 4 * ρ ^ 3 * (ρ ^ 3 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 4 * ρ ^ 6 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) := by ring
  have h4_b : 4 * ρ * E (fun x => L1 x * R x ^ 3) ≤ 4 * ρ ^ 4 * ell2 * rk2 ^ 3 := by
    have hle := le_trans (le_abs_self _) hL1R3
    calc 4 * ρ * E (fun x => L1 x * R x ^ 3)
        ≤ 4 * ρ * (ρ ^ 3 * ell2 * rk2 ^ 3) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 4 * ρ ^ 4 * ell2 * rk2 ^ 3 := by ring
  rw [hexp]
  linarith [h2_b, hL2R2, h4_b, hR4_bound,
    show 6 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 2) ≤ 6 * ρ ^ 4 * ell2 ^ 2 * rk2 ^ 2 by nlinarith [sq_nonneg ρ],
    show ρ ^ 4 * (E (fun x => L1 x ^ 4) +
        4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
        6 * ell2 ^ 2 * rk2 ^ 2 + 4 * ell2 * rk2 ^ 3 + rk2 ^ 4) =
      ρ ^ 4 * E (fun x => L1 x ^ 4) +
        4 * ρ ^ 6 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
        6 * ρ ^ 4 * ell2 ^ 2 * rk2 ^ 2 + 4 * ρ ^ 4 * ell2 * rk2 ^ 3 + ρ ^ 4 * rk2 ^ 4 by ring]

private lemma E_T_sub_E_pow6_gen {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (f : (Fin n → Bool) → ℝ) :
    let W := W1 f
    let del := remEnergy f
    let ell3 := (1571 / 1000 : ℝ) * Real.sqrt W
    let rk3 := 5 * ρ * Real.sqrt del
    E (fun x => (T ρ f x - E f) ^ 6) ≤
      ρ ^ 6 * (E (fun x => deg1Part f x ^ 6) +
        6 * ρ ^ 2 * ((25 : ℝ) * W ^ 2 * Real.sqrt W * Real.sqrt del) +
        15 * ell3 ^ 4 * rk3 ^ 2 +
        20 * ell3 ^ 3 * rk3 ^ 3 +
        15 * ell3 ^ 2 * rk3 ^ 4 +
        6 * ell3 * rk3 ^ 5 +
        rk3 ^ 6) := by
  intro W del ell3 rk3
  set L1 : (Fin n → Bool) → ℝ := deg1Part f
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have hdiff : ∀ x, T ρ f x - E f = ρ * L1 x + R x := fun x => by
    have := T_decomp_fourier ρ f x
    linarith only [this]
  have hexp : E (fun x => (T ρ f x - E f) ^ 6) =
      ρ ^ 6 * E (fun x => L1 x ^ 6) +
        6 * ρ ^ 5 * E (fun x => L1 x ^ 5 * R x) +
        15 * ρ ^ 4 * E (fun x => L1 x ^ 4 * R x ^ 2) +
        20 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x ^ 3) +
        15 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 4) +
        6 * ρ * E (fun x => L1 x * R x ^ 5) +
        E (fun x => R x ^ 6) := by
    have hfun : (fun x => (T ρ f x - E f) ^ 6) =
        fun x => ρ ^ 6 * L1 x ^ 6 + 6 * ρ ^ 5 * (L1 x ^ 5 * R x) +
          15 * ρ ^ 4 * (L1 x ^ 4 * R x ^ 2) + 20 * ρ ^ 3 * (L1 x ^ 3 * R x ^ 3) +
          15 * ρ ^ 2 * (L1 x ^ 2 * R x ^ 4) + 6 * ρ * (L1 x * R x ^ 5) + R x ^ 6 := by
      funext x; rw [hdiff x]; ring
    rw [hfun, E_add, E_add, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul, E_smul, E_smul]
  have hrho5 : 5 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hW_nn : 0 ≤ W := W1_nonneg f
  have hdel_nn : 0 ≤ del := remEnergy_nonneg f
  have hL6 : E (fun x => |L1 x| ^ 6) ≤ ell3 ^ 6 := by
    have h6 := (E_deg1Part_pow6_le f).2.2
    have heq : (fun x => |L1 x| ^ 6) = fun x => L1 x ^ 6 := by
      funext x; rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
    have hell3 : ell3 ^ 6 = (1571 / 1000 : ℝ) ^ 6 * W ^ 3 := by
      dsimp [ell3]
      rw [mul_pow, show Real.sqrt W ^ 6 = (Real.sqrt W ^ 2) ^ 3 by ring, Real.sq_sqrt hW_nn]
    rw [heq, hell3]; exact h6
  have hR6 : E (fun x => |R x| ^ 6) ≤ (ρ * rk3) ^ 6 := by
    have h6 := E_T_hiDegPart_pow6_le hrho5 f
    have heq : (fun x => |R x| ^ 6) = fun x => R x ^ 6 := by
      funext x; rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
    have hrk3 : (ρ * rk3) ^ 6 = (5 * ρ ^ 2) ^ 6 * del ^ 3 := by
      dsimp [rk3]
      rw [show ρ * (5 * ρ * Real.sqrt del) = (5 * ρ ^ 2) * Real.sqrt del by ring,
          mul_pow, show Real.sqrt del ^ 6 = (Real.sqrt del ^ 2) ^ 3 by ring, Real.sq_sqrt hdel_nn]
    rw [heq, hrk3]; exact h6
  have ⟨h42, h33, h24, h15⟩ := E_pow6_cross_le (fun x => abs_nonneg (L1 x)) (fun x => abs_nonneg (R x))
    (by positivity) (by positivity) hL6 hR6
  have hL4R2 : E (fun x => L1 x ^ 4 * R x ^ 2) ≤ ρ ^ 2 * ell3 ^ 4 * rk3 ^ 2 := by
    have heq : (fun x => L1 x ^ 4 * R x ^ 2) = fun x => |L1 x| ^ 4 * |R x| ^ 2 := by
      funext x
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs, sq_abs]
    rw [heq]
    calc E (fun x => |L1 x| ^ 4 * |R x| ^ 2) ≤ ell3 ^ 4 * (ρ * rk3) ^ 2 := h42
      _ = ρ ^ 2 * ell3 ^ 4 * rk3 ^ 2 := by ring
  have hL3R3 : |E (fun x => L1 x ^ 3 * R x ^ 3)| ≤ ρ ^ 3 * ell3 ^ 3 * rk3 ^ 3 := by
    calc |E (fun x => L1 x ^ 3 * R x ^ 3)|
        ≤ E (fun x => |L1 x ^ 3 * R x ^ 3|) := E_abs_le_E_abs _
      _ = E (fun x => |L1 x| ^ 3 * |R x| ^ 3) := by
          congr 1; funext x; rw [abs_mul, abs_pow, abs_pow]
      _ ≤ ell3 ^ 3 * (ρ * rk3) ^ 3 := h33
      _ = ρ ^ 3 * ell3 ^ 3 * rk3 ^ 3 := by ring
  have hL2R4 : E (fun x => L1 x ^ 2 * R x ^ 4) ≤ ρ ^ 4 * ell3 ^ 2 * rk3 ^ 4 := by
    have heq : (fun x => L1 x ^ 2 * R x ^ 4) = fun x => |L1 x| ^ 2 * |R x| ^ 4 := by
      funext x
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs, sq_abs]
    rw [heq]
    calc E (fun x => |L1 x| ^ 2 * |R x| ^ 4) ≤ ell3 ^ 2 * (ρ * rk3) ^ 4 := h24
      _ = ρ ^ 4 * ell3 ^ 2 * rk3 ^ 4 := by ring
  have hL1R5 : |E (fun x => L1 x * R x ^ 5)| ≤ ρ ^ 5 * ell3 * rk3 ^ 5 := by
    calc |E (fun x => L1 x * R x ^ 5)|
        ≤ E (fun x => |L1 x * R x ^ 5|) := E_abs_le_E_abs _
      _ = E (fun x => |L1 x| * |R x| ^ 5) := by
          congr 1; funext x; rw [abs_mul, abs_pow]
      _ ≤ ell3 * (ρ * rk3) ^ 5 := h15
      _ = ρ ^ 5 * ell3 * rk3 ^ 5 := by ring
  have hL5R : |E (fun x => L1 x ^ 5 * R x)| ≤
      ρ ^ 3 * (25 * W ^ 2 * Real.sqrt W * Real.sqrt del) :=
    E_deg1Part_pow5_mul_T_hiDegPart_le hρ0 hρ1 f
  have hR6_bound : E (fun x => R x ^ 6) ≤ ρ ^ 6 * rk3 ^ 6 := by
    have heq : (fun x => |R x| ^ 6) = fun x => R x ^ 6 := by
      funext x; rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
    rw [← heq]
    linarith [hR6, show (ρ * rk3) ^ 6 = ρ ^ 6 * rk3 ^ 6 by ring]
  have hb51 : 6 * ρ ^ 5 * E (fun x => L1 x ^ 5 * R x) ≤
      6 * ρ ^ 8 * (25 * W ^ 2 * Real.sqrt W * Real.sqrt del) := by
    have hle := le_trans (le_abs_self _) hL5R
    calc 6 * ρ ^ 5 * E (fun x => L1 x ^ 5 * R x)
        ≤ 6 * ρ ^ 5 * (ρ ^ 3 * (25 * W ^ 2 * Real.sqrt W * Real.sqrt del)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 6 * ρ ^ 8 * (25 * W ^ 2 * Real.sqrt W * Real.sqrt del) := by ring
  have hb33 : 20 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x ^ 3) ≤ 20 * ρ ^ 6 * ell3 ^ 3 * rk3 ^ 3 := by
    have hle := le_trans (le_abs_self _) hL3R3
    calc 20 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x ^ 3)
        ≤ 20 * ρ ^ 3 * (ρ ^ 3 * ell3 ^ 3 * rk3 ^ 3) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 20 * ρ ^ 6 * ell3 ^ 3 * rk3 ^ 3 := by ring
  have hb15 : 6 * ρ * E (fun x => L1 x * R x ^ 5) ≤ 6 * ρ ^ 6 * ell3 * rk3 ^ 5 := by
    have hle := le_trans (le_abs_self _) hL1R5
    calc 6 * ρ * E (fun x => L1 x * R x ^ 5)
        ≤ 6 * ρ * (ρ ^ 5 * ell3 * rk3 ^ 5) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 6 * ρ ^ 6 * ell3 * rk3 ^ 5 := by ring
  have hb42 : 15 * ρ ^ 4 * E (fun x => L1 x ^ 4 * R x ^ 2) ≤ 15 * ρ ^ 6 * ell3 ^ 4 * rk3 ^ 2 := by
    calc 15 * ρ ^ 4 * E (fun x => L1 x ^ 4 * R x ^ 2)
        ≤ 15 * ρ ^ 4 * (ρ ^ 2 * ell3 ^ 4 * rk3 ^ 2) := mul_le_mul_of_nonneg_left hL4R2 (by positivity)
      _ = 15 * ρ ^ 6 * ell3 ^ 4 * rk3 ^ 2 := by ring
  have hb24 : 15 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 4) ≤ 15 * ρ ^ 6 * ell3 ^ 2 * rk3 ^ 4 := by
    calc 15 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 4)
        ≤ 15 * ρ ^ 2 * (ρ ^ 4 * ell3 ^ 2 * rk3 ^ 4) := mul_le_mul_of_nonneg_left hL2R4 (by positivity)
      _ = 15 * ρ ^ 6 * ell3 ^ 2 * rk3 ^ 4 := by ring
  rw [hexp]
  linarith [hb51, hb42, hb33, hb24, hb15, hR6_bound,
    show ρ ^ 6 * (E (fun x => L1 x ^ 6) +
        6 * ρ ^ 2 * ((25 : ℝ) * W ^ 2 * Real.sqrt W * Real.sqrt del) +
        15 * ell3 ^ 4 * rk3 ^ 2 + 20 * ell3 ^ 3 * rk3 ^ 3 +
        15 * ell3 ^ 2 * rk3 ^ 4 + 6 * ell3 * rk3 ^ 5 + rk3 ^ 6) =
      ρ ^ 6 * E (fun x => L1 x ^ 6) +
        6 * ρ ^ 8 * (25 * W ^ 2 * Real.sqrt W * Real.sqrt del) +
        15 * ρ ^ 6 * ell3 ^ 4 * rk3 ^ 2 + 20 * ρ ^ 6 * ell3 ^ 3 * rk3 ^ 3 +
        15 * ρ ^ 6 * ell3 ^ 2 * rk3 ^ 4 + 6 * ρ ^ 6 * ell3 * rk3 ^ 5 + ρ ^ 6 * rk3 ^ 6 by ring]

private lemma zone3DeltaRem_abs_eq {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    zone3DeltaRem (W1 f) |E f| = remEnergy f := by
  unfold zone3DeltaRem
  rw [sq_abs, ← remEnergy_of_isBoolean hf]
  exact max_eq_right (remEnergy_nonneg f)

theorem E_T_sub_E_pow4_le {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let μ := E f
    let W := W1 f
    let a := maxFc1 f
    E (fun x => (T ρ f x - μ) ^ 4) ≤ ρ ^ 2 * zone3Eu4R2 ρ a W |μ| := by
  intro μ W a
  have hgen := E_T_sub_E_pow4_gen hρ0 hρ1 f
  have hL4 := (E_deg1Part_pow4_le f).2.1
  have hdel : zone3DeltaRem W |μ| = remEnergy f := zone3DeltaRem_abs_eq hf
  unfold zone3Eu4R2 zone3P2
  dsimp only
  rw [hdel]
  set tail4 :=
    4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt (remEnergy f)) +
      6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) ^ 2 * (3 * ρ * Real.sqrt (remEnergy f)) ^ 2 +
      4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) * (3 * ρ * Real.sqrt (remEnergy f)) ^ 3 +
      (3 * ρ * Real.sqrt (remEnergy f)) ^ 4
  have hstep : E (fun x => (T ρ f x - μ) ^ 4) ≤ ρ ^ 4 * (zone3E2 a W + tail4) := by
    have hgen' : E (fun x => (T ρ f x - μ) ^ 4) ≤ ρ ^ 4 * (E (fun x => deg1Part f x ^ 4) + tail4) := by
      simpa only [add_assoc, tail4] using hgen
    exact le_trans hgen' (mul_le_mul_of_nonneg_left (add_le_add hL4 le_rfl) (pow_nonneg hρ0.le 4))
  calc E (fun x => (T ρ f x - μ) ^ 4)
      ≤ ρ ^ 4 * (zone3E2 a W + tail4) := hstep
    _ = ρ ^ 2 * (ρ ^ 2 * (zone3E2 a W +
          4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt (remEnergy f)) +
          6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) ^ 2 * (3 * ρ * Real.sqrt (remEnergy f)) ^ 2 +
          4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) * (3 * ρ * Real.sqrt (remEnergy f)) ^ 3 +
          (3 * ρ * Real.sqrt (remEnergy f)) ^ 4)) := by dsimp [tail4]; ring

theorem E_T_sub_E_pow6_le {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let μ := E f
    let W := W1 f
    let a := maxFc1 f
    E (fun x => (T ρ f x - μ) ^ 6) ≤ ρ ^ 2 * zone3Eu6R2 ρ a W |μ| := by
  intro μ W a
  have hgen := E_T_sub_E_pow6_gen hρ0 hρ1 f
  have hL6 := (E_deg1Part_pow6_le f).2.1
  have hdel : zone3DeltaRem W |μ| = remEnergy f := zone3DeltaRem_abs_eq hf
  unfold zone3Eu6R2 zone3P3
  dsimp only
  rw [hdel]
  set tail6 :=
    6 * ρ ^ 2 * ((25 : ℝ) * W ^ 2 * Real.sqrt W * Real.sqrt (remEnergy f)) +
      15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 4 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 2 +
      20 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 3 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 3 +
      15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 2 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 4 +
      6 * ((1571 / 1000 : ℝ) * Real.sqrt W) * (5 * ρ * Real.sqrt (remEnergy f)) ^ 5 +
      (5 * ρ * Real.sqrt (remEnergy f)) ^ 6
  have hstep : E (fun x => (T ρ f x - μ) ^ 6) ≤ ρ ^ 6 * (zone3E3 a W + tail6) := by
    have hgen' : E (fun x => (T ρ f x - μ) ^ 6) ≤ ρ ^ 6 * (E (fun x => deg1Part f x ^ 6) + tail6) := by
      simpa only [add_assoc, tail6] using hgen
    exact le_trans hgen' (mul_le_mul_of_nonneg_left (add_le_add hL6 le_rfl) (pow_nonneg hρ0.le 6))
  calc E (fun x => (T ρ f x - μ) ^ 6)
      ≤ ρ ^ 6 * (zone3E3 a W + tail6) := hstep
    _ = ρ ^ 2 * (ρ ^ 4 * (zone3E3 a W +
          6 * ρ ^ 2 * ((25 : ℝ) * W ^ 2 * Real.sqrt W * Real.sqrt (remEnergy f)) +
          15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 4 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 2 +
          20 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 3 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 3 +
          15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 2 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 4 +
          6 * ((1571 / 1000 : ℝ) * Real.sqrt W) * (5 * ρ * Real.sqrt (remEnergy f)) ^ 5 +
          (5 * ρ * Real.sqrt (remEnergy f)) ^ 6)) := by dsimp [tail6]; ring

private lemma E_T_sub_E_eq_zero {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    E (fun x => T ρ f x - E f) = 0 := by
  have hfun : (fun x => T ρ f x - E f) = fun x => ρ * deg1Part f x + T ρ (hiDegPart f) x := by
    funext x; have := T_decomp_fourier ρ f x; linarith
  rw [hfun, E_add, E_smul, E_deg1Part]
  have hR : E (T ρ (hiDegPart f)) = 0 := by
    have h0 : E (T ρ (hiDegPart f)) = fc (T ρ (hiDegPart f)) ∅ := by
      unfold fc; simp [chi_empty]
    rw [h0, fc_T, fc_hiDegPart]
    simp
  rw [hR]; ring

private lemma zone3Eu2R2_nonneg (r W μ : ℝ) (_hW : 0 ≤ W) : 0 ≤ zone3Eu2R2 r W μ := by
  unfold zone3Eu2R2 zone3DeltaRem
  positivity

private lemma zone3P2_nonneg (r a W μ : ℝ) (hr : 0 ≤ r) (hW : 0 ≤ W) : 0 ≤ zone3P2 r a W μ := by
  unfold zone3P2 zone3E2 zone3DeltaRem
  dsimp only
  positivity

private lemma zone3P3_nonneg (r a W μ : ℝ) (hr : 0 ≤ r) (_hW : 0 ≤ W) : 0 ≤ zone3P3 r a W μ := by
  unfold zone3P3 zone3E3 zone3DeltaRem
  dsimp only
  positivity

private lemma E_T_sub_E_sq_le_zone3 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    E (fun x => (T ρ f x - E f) ^ 2) ≤ ρ ^ 2 * zone3Eu2R2 ρ (W1 f) |E f| := by
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq := E_T_sub_E_sq_le hrho_abs f
  rw [zone3Eu2R2, zone3DeltaRem_abs_eq hf]
  exact hsq

private lemma E_T_sub_E_pow3_le_abs_mu {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    |E (fun x => (T ρ f x - E f) ^ 3)| ≤ ρ ^ 2 * zone3Eu3R2 ρ (maxFc1 f) (W1 f) |E f| := by
  have h3 := E_T_sub_E_pow3_le hρ0 hρ1 hf
  have hdel : zone3DeltaRem (W1 f) |E f| = zone3DeltaRem (W1 f) (E f) := by
    unfold zone3DeltaRem; rw [sq_abs]
  unfold zone3Eu3R2
  dsimp only
  rw [hdel]
  exact h3

private lemma E_T_sub_E_abs_pow5_le {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    |E (fun x => (T ρ f x - E f) ^ 5)| ≤ ρ ^ 2 * zone3Eu5R2 ρ (maxFc1 f) (W1 f) |E f| := by
  set U : (Fin n → Bool) → ℝ := fun x => T ρ f x - E f
  have hU4 := E_T_sub_E_pow4_le hρ0 hρ1 hf
  have hU6 := E_T_sub_E_pow6_le hρ0 hρ1 hf
  have hcs : E (fun x => U x ^ 2 * |U x| ^ 3) ^ 2 ≤ E (fun x => U x ^ 4) * E (fun x => U x ^ 6) := by
    have h := E_mul_sq_le (fun x => U x ^ 2) (fun x => |U x| ^ 3)
    have h1 : (fun x => (U x ^ 2) ^ 2) = fun x => U x ^ 4 := by funext x; ring
    have h2 : (fun x => (|U x| ^ 3) ^ 2) = fun x => U x ^ 6 := by
      funext x; rw [show (|U x| ^ 3) ^ 2 = (|U x| ^ 2) ^ 3 by ring, sq_abs]; ring
    rwa [h1, h2] at h
  have hnn : 0 ≤ E (fun x => U x ^ 2 * |U x| ^ 3) := E_nonneg_of_nonneg fun x => by positivity
  have hP2_nn : 0 ≤ zone3P2 ρ (maxFc1 f) (W1 f) |E f| := zone3P2_nonneg _ _ _ _ hρ0.le (W1_nonneg f)
  have hP3_nn : 0 ≤ zone3P3 ρ (maxFc1 f) (W1 f) |E f| := zone3P3_nonneg _ _ _ _ hρ0.le (W1_nonneg f)
  have hEu4_nn : 0 ≤ ρ ^ 2 * zone3Eu4R2 ρ (maxFc1 f) (W1 f) |E f| := by
    unfold zone3Eu4R2; positivity
  have hEu5_nn : 0 ≤ ρ ^ 2 * zone3Eu5R2 ρ (maxFc1 f) (W1 f) |E f| := by
    unfold zone3Eu5R2; positivity
  have hbound : E (fun x => U x ^ 2 * |U x| ^ 3) ≤ ρ ^ 2 * zone3Eu5R2 ρ (maxFc1 f) (W1 f) |E f| := by
    apply le_of_pow_le_pow (k := 2) (by norm_num) hnn hEu5_nn
    have hrhs_sq : (ρ ^ 2 * zone3Eu5R2 ρ (maxFc1 f) (W1 f) |E f|) ^ 2 =
        (ρ ^ 2 * zone3Eu4R2 ρ (maxFc1 f) (W1 f) |E f|) *
        (ρ ^ 2 * zone3Eu6R2 ρ (maxFc1 f) (W1 f) |E f|) := by
      unfold zone3Eu5R2 zone3Eu4R2 zone3Eu6R2
      rw [show (ρ ^ 2 * (ρ ^ 3 * Real.sqrt (zone3P2 ρ (maxFc1 f) (W1 f) |E f|) *
          Real.sqrt (zone3P3 ρ (maxFc1 f) (W1 f) |E f|))) ^ 2 =
          ρ ^ 10 * Real.sqrt (zone3P2 ρ (maxFc1 f) (W1 f) |E f|) ^ 2 *
          Real.sqrt (zone3P3 ρ (maxFc1 f) (W1 f) |E f|) ^ 2 by ring,
        Real.sq_sqrt hP2_nn, Real.sq_sqrt hP3_nn]
      ring
    rw [hrhs_sq]
    exact le_trans hcs (mul_le_mul hU4 hU6 (E_nonneg_of_nonneg fun _ => by positivity) hEu4_nn)
  calc |E (fun x => U x ^ 5)|
      ≤ E (fun x => |U x ^ 5|) := E_abs_le_E_abs _
    _ = E (fun x => U x ^ 2 * |U x| ^ 3) := by
        congr 1; funext x; rw [abs_pow, show |U x| ^ 5 = |U x| ^ 2 * |U x| ^ 3 by ring, sq_abs]
    _ ≤ ρ ^ 2 * zone3Eu5R2 ρ (maxFc1 f) (W1 f) |E f| := hbound

theorem E_T_pow4_sub_mu4_le {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let μ := E f
    let W := W1 f
    let a := maxFc1 f
    E (fun x => T ρ f x ^ 4) - μ ^ 4 ≤ ρ ^ 2 * zone3Eu4MR2 ρ a W |μ| := by
  intro μ W a
  set U : (Fin n → Bool) → ℝ := fun x => T ρ f x - μ
  have hT_eq : ∀ x, T ρ f x = μ + U x := fun x => by dsimp [U]; ring
  have hexp : E (fun x => T ρ f x ^ 4) - μ ^ 4 =
      6 * μ ^ 2 * E (fun x => U x ^ 2) + 4 * μ * E (fun x => U x ^ 3) + E (fun x => U x ^ 4) := by
    have hfun : (fun x => T ρ f x ^ 4) =
        fun x => μ ^ 4 + 4 * μ ^ 3 * U x + 6 * μ ^ 2 * U x ^ 2 + 4 * μ * U x ^ 3 + U x ^ 4 := by
      funext x; rw [hT_eq x]; ring
    rw [hfun, E_add, E_add, E_add, E_add, E_const, E_smul, E_smul, E_smul,
        E_T_sub_E_eq_zero ρ f]
    ring
  have hU2 := E_T_sub_E_sq_le_zone3 hρ0 hρ1 hf
  have hU3 := E_T_sub_E_pow3_le_abs_mu hρ0 hρ1 hf
  have hU4 := E_T_sub_E_pow4_le hρ0 hρ1 hf
  have hm3 : 4 * μ * E (fun x => U x ^ 3) ≤ 4 * |μ| * (ρ ^ 2 * zone3Eu3R2 ρ a W |μ|) := by
    have hle := le_abs_self (4 * μ * E (fun x => U x ^ 3))
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left hU3 (by positivity))
  have hm2 : 6 * μ ^ 2 * E (fun x => U x ^ 2) ≤ 6 * |μ| ^ 2 * (ρ ^ 2 * zone3Eu2R2 ρ W |μ|) := by
    rw [← sq_abs μ]
    exact mul_le_mul_of_nonneg_left hU2 (by positivity)
  rw [hexp]
  unfold zone3Eu4MR2
  linarith [hm2, hm3, hU4]

theorem E_T_pow6_sub_mu6_le {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let μ := E f
    let W := W1 f
    let a := maxFc1 f
    E (fun x => T ρ f x ^ 6) - μ ^ 6 ≤ ρ ^ 2 * zone3Eu6MR2 ρ a W |μ| := by
  intro μ W a
  set U : (Fin n → Bool) → ℝ := fun x => T ρ f x - μ
  have hT_eq : ∀ x, T ρ f x = μ + U x := fun x => by dsimp [U]; ring
  have hexp : E (fun x => T ρ f x ^ 6) - μ ^ 6 =
      15 * μ ^ 4 * E (fun x => U x ^ 2) + 20 * μ ^ 3 * E (fun x => U x ^ 3) +
        15 * μ ^ 2 * E (fun x => U x ^ 4) + 6 * μ * E (fun x => U x ^ 5) + E (fun x => U x ^ 6) := by
    have hfun : (fun x => T ρ f x ^ 6) =
        fun x => μ ^ 6 + 6 * μ ^ 5 * U x + 15 * μ ^ 4 * U x ^ 2 + 20 * μ ^ 3 * U x ^ 3 +
          15 * μ ^ 2 * U x ^ 4 + 6 * μ * U x ^ 5 + U x ^ 6 := by
      funext x; rw [hT_eq x]; ring
    rw [hfun, E_add, E_add, E_add, E_add, E_add, E_add, E_const,
        E_smul, E_smul, E_smul, E_smul, E_smul, E_T_sub_E_eq_zero ρ f]
    ring
  have hU2 := E_T_sub_E_sq_le_zone3 hρ0 hρ1 hf
  have hU3 := E_T_sub_E_pow3_le_abs_mu hρ0 hρ1 hf
  have hU4 := E_T_sub_E_pow4_le hρ0 hρ1 hf
  have hU5 := E_T_sub_E_abs_pow5_le hρ0 hρ1 hf
  have hU6 := E_T_sub_E_pow6_le hρ0 hρ1 hf
  have hm2 : 15 * μ ^ 4 * E (fun x => U x ^ 2) ≤ 15 * |μ| ^ 4 * (ρ ^ 2 * zone3Eu2R2 ρ W |μ|) := by
    rw [show μ ^ 4 = |μ| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    exact mul_le_mul_of_nonneg_left hU2 (by positivity)
  have hm3 : 20 * μ ^ 3 * E (fun x => U x ^ 3) ≤ 20 * |μ| ^ 3 * (ρ ^ 2 * zone3Eu3R2 ρ a W |μ|) := by
    have hle := le_abs_self (20 * μ ^ 3 * E (fun x => U x ^ 3))
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20), abs_pow] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left hU3 (by positivity))
  have hm4 : 15 * μ ^ 2 * E (fun x => U x ^ 4) ≤ 15 * |μ| ^ 2 * (ρ ^ 2 * zone3Eu4R2 ρ a W |μ|) := by
    rw [← sq_abs μ]
    exact mul_le_mul_of_nonneg_left hU4 (by positivity)
  have hm5 : 6 * μ * E (fun x => U x ^ 5) ≤ 6 * |μ| * (ρ ^ 2 * zone3Eu5R2 ρ a W |μ|) := by
    have hle := le_abs_self (6 * μ * E (fun x => U x ^ 5))
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left hU5 (by positivity))
  rw [hexp]
  unfold zone3Eu6MR2
  linarith [hm2, hm3, hm4, hm5, hU6]

end Zone3Moments

/-! ## 4. `psiAlg` Ratio Bounds & Zone 2 Monotonicity in `W₁` -/

section Zone2Mono

private lemma poly_7a_sub_2a6_le (a : ℝ) (ha : 0 ≤ a) :
    7 * a - 2 * a ^ 6 ≤ 524 / 100 := by
  have h1 : 0 ≤ (a - 89781 / 100000) ^ 2 *
      (2 * a ^ 4 + 4 * (89781 / 100000 : ℝ) * a ^ 3 + 6 * (89781 / 100000 : ℝ) ^ 2 * a ^ 2 +
        8 * (89781 / 100000 : ℝ) ^ 3 * a + 10 * (89781 / 100000 : ℝ) ^ 4) := by positivity
  have heq : 2 * a ^ 6 + 10 * (89781 / 100000 : ℝ) ^ 6 - 12 * (89781 / 100000 : ℝ) ^ 5 * a =
      (a - 89781 / 100000) ^ 2 *
        (2 * a ^ 4 + 4 * (89781 / 100000 : ℝ) * a ^ 3 + 6 * (89781 / 100000 : ℝ) ^ 2 * a ^ 2 +
          8 * (89781 / 100000 : ℝ) ^ 3 * a + 10 * (89781 / 100000 : ℝ) ^ 4) := by ring
  have h12 : (7 : ℝ) ≤ 12 * (89781 / 100000 : ℝ) ^ 5 := by norm_num
  have h10 : 10 * (89781 / 100000 : ℝ) ^ 6 ≤ 524 / 100 := by norm_num
  have h7a : 7 * a ≤ 12 * (89781 / 100000 : ℝ) ^ 5 * a := mul_le_mul_of_nonneg_right h12 ha
  linarith [h1, heq, h10, h7a]

private lemma poly_7a_sub_2a6_anti {a b : ℝ} (hb : 945 / 1000 ≤ b) (hba : b ≤ a) :
    7 * a - 2 * a ^ 6 ≤ 7 * b - 2 * b ^ 6 := by
  have heq : (7 * b - 2 * b ^ 6) - (7 * a - 2 * a ^ 6) =
      (a - b) * (2 * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) - 7) := by
    ring
  have ha : 945 / 1000 ≤ a := le_trans hb hba
  have h5 : (945 / 1000 : ℝ) ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ (by norm_num) hb 5
  have ha5 : (945 / 1000 : ℝ) ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ (by norm_num) ha 5
  have h41 : (945 / 1000 : ℝ) ^ 5 ≤ a ^ 4 * b := by
    have : (945 / 1000 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha 4
    nlinarith
  have h32 : (945 / 1000 : ℝ) ^ 5 ≤ a ^ 3 * b ^ 2 := by
    have h1 : (945 / 1000 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha 3
    have h2 : (945 / 1000 : ℝ) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by norm_num) hb 2
    nlinarith
  have h23 : (945 / 1000 : ℝ) ^ 5 ≤ a ^ 2 * b ^ 3 := by
    have h1 : (945 / 1000 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha 2
    have h2 : (945 / 1000 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hb 3
    nlinarith
  have h14 : (945 / 1000 : ℝ) ^ 5 ≤ a * b ^ 4 := by
    have h2 : (945 / 1000 : ℝ) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by norm_num) hb 4
    nlinarith
  have hnum : (7 : ℝ) ≤ 12 * (945 / 1000 : ℝ) ^ 5 := by norm_num
  have hpos : 0 ≤ 2 * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) - 7 := by
    linarith
  linarith [mul_nonneg (sub_nonneg.mpr hba) hpos]

private lemma psiAlg_sq_le_zone2M4 {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 29 / 64) :
    (psiAlg c) ^ 2 ≤ (24 / 25 : ℝ) * (c * (1 - c)) := by
  have hle1 : (psiAlg c) ^ 2 ≤ (psiAlg1 c) ^ 2 :=
    pow_le_pow_left₀ (psiAlg_nonneg hc0 (by linarith)) (min_le_left _ _) 2
  suffices h1 : (psiAlg1 c) ^ 2 ≤ (24 / 25 : ℝ) * (c * (1 - c)) from hle1.trans h1
  unfold psiAlg1
  rw [min_eq_left (by linarith)]
  set t := 2 * c
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 29 / 32 := by dsimp [t]; linarith
  set a := t ^ ((1 : ℝ) / 4)
  have ha0 : 0 ≤ a := Real.rpow_nonneg ht0 _
  have ha4_eq : a ^ 4 = t := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
  have ha4_le : a ^ 4 ≤ 29 / 32 := ha4_eq.symm ▸ ht1
  have hf_eq : f1Real t = a ^ 2 * ((7 / 5 : ℝ) * a - (2 / 5 : ℝ) * a ^ 6) := by
    conv_lhs => rw [← ha4_eq]
    rw [f1Real_pow4 ha0]
    ring
  have hmain : (7 * a - 2 * a ^ 6) ^ 2 + 24 * a ^ 4 ≤ 48 := by
    by_cases h1 : a ≤ 4 / 5
    · have h0 : 0 ≤ 7 * a - 2 * a ^ 6 := by
        have : a ^ 5 ≤ (4 / 5 : ℝ) ^ 5 := pow_le_pow_left₀ ha0 h1 5
        nlinarith [pow_nonneg ha0 5]
      have hsq : (7 * a - 2 * a ^ 6) ^ 2 ≤ (28 / 5 : ℝ) ^ 2 := by
        have : 7 * a - 2 * a ^ 6 ≤ 28 / 5 := by nlinarith [pow_nonneg ha0 6]
        exact pow_le_pow_left₀ h0 this 2
      have ha4 : a ^ 4 ≤ (4 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ ha0 h1 4
      linarith
    · push Not at h1
      have h0 : 0 ≤ 7 * a - 2 * a ^ 6 := by
        have ha1 : a ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have : 1 < a ^ 4 := one_lt_pow₀ hgt (by norm_num)
          linarith
        have : a ^ 5 ≤ 1 := pow_le_one₀ ha0 ha1
        nlinarith
      by_cases h2 : a ≤ 945 / 1000
      · have hup : 7 * a - 2 * a ^ 6 ≤ 524 / 100 := poly_7a_sub_2a6_le a ha0
        have hsq : (7 * a - 2 * a ^ 6) ^ 2 ≤ (524 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ h0 hup 2
        have ha4 : a ^ 4 ≤ (945 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ ha0 h2 4
        linarith
      · push Not at h2
        by_cases h3 : a ≤ 962 / 1000
        · have hup : 7 * a - 2 * a ^ 6 ≤ 7 * (945 / 1000 : ℝ) - 2 * (945 / 1000 : ℝ) ^ 6 :=
            poly_7a_sub_2a6_anti (by norm_num) h2.le
          have hsq : (7 * a - 2 * a ^ 6) ^ 2 ≤ (5195 / 1000 : ℝ) ^ 2 :=
            pow_le_pow_left₀ h0 (by linarith) 2
          have ha4 : a ^ 4 ≤ (962 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ ha0 h3 4
          linarith
        · push Not at h3
          by_cases h4 : a ≤ 971 / 1000
          · have hup : 7 * a - 2 * a ^ 6 ≤ 7 * (962 / 1000 : ℝ) - 2 * (962 / 1000 : ℝ) ^ 6 :=
              poly_7a_sub_2a6_anti (by norm_num) h3.le
            have hsq : (7 * a - 2 * a ^ 6) ^ 2 ≤ (515 / 100 : ℝ) ^ 2 :=
              pow_le_pow_left₀ h0 (by linarith) 2
            have ha4 : a ^ 4 ≤ (971 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ ha0 h4 4
            linarith
          · push Not at h4
            have hup : 7 * a - 2 * a ^ 6 ≤ 7 * (971 / 1000 : ℝ) - 2 * (971 / 1000 : ℝ) ^ 6 :=
              poly_7a_sub_2a6_anti (by norm_num) h4.le
            have hsq : (7 * a - 2 * a ^ 6) ^ 2 ≤ (5121 / 1000 : ℝ) ^ 2 :=
              pow_le_pow_left₀ h0 (by linarith) 2
            linarith
  have hc_var : c * (1 - c) = a ^ 4 * (2 - a ^ 4) / 4 := by
    have : 2 * c = a ^ 4 := ha4_eq.symm
    linarith [show a ^ 4 * (2 - a ^ 4) / 4 = (2 * c) * (2 - 2 * c) / 4 by rw [this]]
  rw [hf_eq, hc_var]
  have hprod : 0 ≤ a ^ 4 * (48 - 24 * a ^ 4 - (7 * a - 2 * a ^ 6) ^ 2) :=
    mul_nonneg (pow_nonneg ha0 4) (by linarith)
  linarith

private lemma psiAlg_sq_le_zone2a {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 35 / 100) :
    (psiAlg c) ^ 2 ≤ (17 / 20 : ℝ) * (c * (1 - c)) := by
  have hle1 : (psiAlg c) ^ 2 ≤ (psiAlg1 c) ^ 2 :=
    pow_le_pow_left₀ (psiAlg_nonneg hc0 (by linarith)) (min_le_left _ _) 2
  suffices h1 : (psiAlg1 c) ^ 2 ≤ (17 / 20 : ℝ) * (c * (1 - c)) from hle1.trans h1
  unfold psiAlg1
  rw [min_eq_left (by linarith)]
  set t := 2 * c
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 7 / 10 := by dsimp [t]; linarith
  set a := t ^ ((1 : ℝ) / 4)
  have ha0 : 0 ≤ a := Real.rpow_nonneg ht0 _
  have ha4_eq : a ^ 4 = t := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
  have ha4_le : a ^ 4 ≤ 7 / 10 := ha4_eq.symm ▸ ht1
  have hf_eq : f1Real t = a ^ 2 * ((7 / 5 : ℝ) * a - (2 / 5 : ℝ) * a ^ 6) := by
    conv_lhs => rw [← ha4_eq]
    rw [f1Real_pow4 ha0]
    ring
  have hmain : (7 * a - 2 * a ^ 6) ^ 2 + (85 / 4 : ℝ) * a ^ 4 ≤ 85 / 2 := by
    by_cases h1 : a ≤ 4 / 5
    · have h0 : 0 ≤ 7 * a - 2 * a ^ 6 := by
        have : a ^ 5 ≤ (4 / 5 : ℝ) ^ 5 := pow_le_pow_left₀ ha0 h1 5
        nlinarith [pow_nonneg ha0 5]
      have hsq : (7 * a - 2 * a ^ 6) ^ 2 ≤ (28 / 5 : ℝ) ^ 2 := by
        have : 7 * a - 2 * a ^ 6 ≤ 28 / 5 := by nlinarith [pow_nonneg ha0 6]
        exact pow_le_pow_left₀ h0 this 2
      have ha4 : a ^ 4 ≤ (4 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ ha0 h1 4
      linarith
    · push Not at h1
      have ha1 : a ≤ 1 := by
        by_contra hgt; push Not at hgt
        have : 1 < a ^ 4 := one_lt_pow₀ hgt (by norm_num)
        linarith
      have h0 : 0 ≤ 7 * a - 2 * a ^ 6 := by
        have : a ^ 5 ≤ 1 := pow_le_one₀ ha0 ha1; nlinarith
      have hup : 7 * a - 2 * a ^ 6 ≤ 524 / 100 := poly_7a_sub_2a6_le a ha0
      have hsq : (7 * a - 2 * a ^ 6) ^ 2 ≤ (524 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ h0 hup 2
      linarith
  have hc_var : c * (1 - c) = a ^ 4 * (2 - a ^ 4) / 4 := by
    have : 2 * c = a ^ 4 := ha4_eq.symm
    linarith [show a ^ 4 * (2 - a ^ 4) / 4 = (2 * c) * (2 - 2 * c) / 4 by rw [this]]
  rw [hf_eq, hc_var]
  have hprod : 0 ≤ a ^ 4 * (85 / 2 - (85 / 4 : ℝ) * a ^ 4 - (7 * a - 2 * a ^ 6) ^ 2) :=
    mul_nonneg (pow_nonneg ha0 4) (by linarith)
  linarith

private lemma quarter_var_le_psiAlg_sq {c : ℝ} (hc0 : 533 / 10000 ≤ c) (hc1 : c ≤ 29 / 64) :
    (1 / 4 : ℝ) * (c * (1 - c)) ≤ (psiAlg c) ^ 2 := by
  unfold psiAlg
  suffices hboth : (1 / 4 : ℝ) * (c * (1 - c)) ≤ min (psiAlg1 c) (psiAlg2 c) ^ 2 from hboth
  have h1_nn : 0 ≤ psiAlg1 c := psiAlg1_nonneg (by linarith) (by linarith)
  have h2_nn : 0 ≤ psiAlg2 c := psiAlg2_nonneg (by linarith) (by linarith)
  have hmin_sq : min (psiAlg1 c) (psiAlg2 c) ^ 2 = min (psiAlg1 c ^ 2) (psiAlg2 c ^ 2) := by
    rcases le_total (psiAlg1 c) (psiAlg2 c) with h | h
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ h1_nn h 2)]
    · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ h2_nn h 2)]
  rw [hmin_sq]
  refine le_min ?_ ?_
  · -- `psiAlg1` lower bound
    unfold psiAlg1
    rw [min_eq_left (by linarith)]
    set t := 2 * c
    have ht0 : 1066 / 10000 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 29 / 32 := by dsimp [t]; linarith
    set a := t ^ ((1 : ℝ) / 4)
    have ha0 : 0 ≤ a := Real.rpow_nonneg (by linarith) _
    have ha4_eq : a ^ 4 = t := by
      dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have ha_lo : 57 / 100 ≤ a := by
      by_contra hlt; push Not at hlt
      have : a ^ 4 < (57 / 100 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt ha0 (by norm_num)
      linarith
    have ha_hi : a ≤ 1 := by
      by_contra hgt; push Not at hgt
      have : 1 < a ^ 4 := one_lt_pow₀ hgt (by norm_num)
      linarith
    have h7a : 36 / 10 ≤ 7 * a - 2 * a ^ 6 := by
      by_cases h1 : a ≤ 75 / 100
      · have : a ^ 6 ≤ (75 / 100 : ℝ) ^ 6 := pow_le_pow_left₀ ha0 h1 6
        linarith
      · push Not at h1
        by_cases h2 : a ≤ 88 / 100
        · have : a ^ 6 ≤ (88 / 100 : ℝ) ^ 6 := pow_le_pow_left₀ ha0 h2 6
          linarith
        · push Not at h2
          have : a ^ 6 ≤ 1 := pow_le_one₀ ha0 ha_hi
          linarith
    have hf_eq : f1Real t = a ^ 2 * ((7 / 5 : ℝ) * a - (2 / 5 : ℝ) * a ^ 6) := by
      conv_lhs => rw [← ha4_eq]
      rw [f1Real_pow4 ha0]; ring
    have hsq : (36 / 10 : ℝ) ^ 2 ≤ (7 * a - 2 * a ^ 6) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h7a 2
    have hrem : (2 - a ^ 4) ≤ 2 := by nlinarith [pow_nonneg ha0 4]
    have hc_var : c * (1 - c) = a ^ 4 * (2 - a ^ 4) / 4 := by
      have : 2 * c = a ^ 4 := ha4_eq.symm
      linarith [show a ^ 4 * (2 - a ^ 4) / 4 = (2 * c) * (2 - 2 * c) / 4 by rw [this]]
    rw [hf_eq, hc_var]
    have hprod : 0 ≤ a ^ 4 * ((7 * a - 2 * a ^ 6) ^ 2 - (25 / 4 : ℝ) * (2 - a ^ 4)) :=
      mul_nonneg (pow_nonneg ha0 4) (by linarith)
    linarith
  · -- `psiAlg2` lower bound
    unfold psiAlg2
    rw [min_eq_left (by linarith)]
    set t := 2 * c
    have ht0 : 1066 / 10000 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 29 / 32 := by dsimp [t]; linarith
    set b := t ^ ((1 : ℝ) / 8)
    have hb0 : 0 ≤ b := Real.rpow_nonneg (by linarith) _
    have hb8_eq : b ^ 8 = t := by
      dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hb_lo : 755 / 1000 ≤ b := by
      by_contra hlt; push Not at hlt
      have : b ^ 8 < (755 / 1000 : ℝ) ^ 8 := pow_lt_pow_left₀ hlt hb0 (by norm_num)
      linarith
    have hb_hi : b ≤ 1 := by
      by_contra hgt; push Not at hgt
      have : 1 < b ^ 8 := one_lt_pow₀ hgt (by norm_num)
      linarith
    have hf2_eq : SmallRhoV2F2Bellman.f2Real t =
        b ^ 4 * ((37 / 20 : ℝ) * b ^ 3 - (18 / 25 : ℝ) * b ^ 8 - (13 / 100 : ℝ) * b ^ 12) := by
      have ht_b : t = b ^ 8 := hb8_eq.symm
      have hr78 : t ^ ((7 : ℝ) / 8) = b ^ 7 := by
        rw [ht_b, ← Real.rpow_natCast, ← Real.rpow_mul hb0]; norm_num
      have hr32 : t ^ ((3 : ℝ) / 2) = b ^ 12 := by
        rw [ht_b, ← Real.rpow_natCast, ← Real.rpow_mul hb0]; norm_num
      unfold SmallRhoV2F2Bellman.f2Real
      rw [hr78, hr32, ht_b]
      ring
    have hpoly : 69 / 100 ≤
        (37 / 20 : ℝ) * b ^ 3 - (18 / 25 : ℝ) * b ^ 8 - (13 / 100 : ℝ) * b ^ 12 := by
      have hsub : ∀ {lo hi : ℝ}, 0 ≤ lo → lo ≤ b → b ≤ hi →
          69 / 100 ≤ (37 / 20 : ℝ) * lo ^ 3 - (18 / 25 : ℝ) * hi ^ 8 - (13 / 100 : ℝ) * hi ^ 12 →
          69 / 100 ≤ (37 / 20 : ℝ) * b ^ 3 - (18 / 25 : ℝ) * b ^ 8 - (13 / 100 : ℝ) * b ^ 12 := by
        intro lo hi hlo hlob hbhi hval
        have h3 := pow_le_pow_left₀ hlo hlob 3
        have h8 := pow_le_pow_left₀ hb0 hbhi 8
        have h12 := pow_le_pow_left₀ hb0 hbhi 12
        linarith
      by_cases h1 : b ≤ 775 / 1000
      · exact hsub (by norm_num) hb_lo h1 (by norm_num)
      · push Not at h1
        by_cases h2 : b ≤ 80 / 100
        · exact hsub (by norm_num) h1.le h2 (by norm_num)
        · push Not at h2
          by_cases h3 : b ≤ 83 / 100
          · exact hsub (by norm_num) h2.le h3 (by norm_num)
          · push Not at h3
            by_cases h4 : b ≤ 87 / 100
            · exact hsub (by norm_num) h3.le h4 (by norm_num)
            · push Not at h4
              by_cases h5 : b ≤ 91 / 100
              · exact hsub (by norm_num) h4.le h5 (by norm_num)
              · push Not at h5
                by_cases h6 : b ≤ 95 / 100
                · exact hsub (by norm_num) h5.le h6 (by norm_num)
                · push Not at h6
                  exact hsub (by norm_num) h6.le hb_hi (by norm_num)
    have hsq : (69 / 100 : ℝ) ^ 2 ≤
        ((37 / 20 : ℝ) * b ^ 3 - (18 / 25 : ℝ) * b ^ 8 - (13 / 100 : ℝ) * b ^ 12) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hpoly 2
    have hb8_ge : 1066 / 10000 ≤ b ^ 8 := hb8_eq.symm ▸ ht0
    have hc_var : c * (1 - c) = b ^ 8 * (2 - b ^ 8) / 4 := by
      have : 2 * c = b ^ 8 := hb8_eq.symm
      linarith [show b ^ 8 * (2 - b ^ 8) / 4 = (2 * c) * (2 - 2 * c) / 4 by rw [this]]
    rw [hf2_eq, hc_var]
    have hprod : 0 ≤ b ^ 8 *
        (((37 / 20 : ℝ) * b ^ 3 - (18 / 25 : ℝ) * b ^ 8 - (13 / 100 : ℝ) * b ^ 12) ^ 2 -
          (2 - b ^ 8) / 4) :=
      mul_nonneg (pow_nonneg hb0 8) (by linarith)
    linarith

private lemma sqrt_linear_combo_mono {A B W w1 V : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hW0 : 0 ≤ W) (hWw1 : W ≤ w1) (hw1V : w1 ≤ V)
    (hcrit : B ^ 2 * w1 ≤ A ^ 2 * (V - w1)) :
    A * Real.sqrt W + B * Real.sqrt (V - W) ≤ A * Real.sqrt w1 + B * Real.sqrt (V - w1) := by
  rcases eq_or_lt_of_le hWw1 with rfl | hlt
  · exact le_rfl
  have hw1_pos : 0 < w1 := lt_of_le_of_lt hW0 hlt
  have hrem_nn : 0 ≤ V - w1 := sub_nonneg.mpr hw1V
  have hdel_nn : 0 ≤ V - W := by linarith
  have hmul1 : (Real.sqrt (V - W) - Real.sqrt (V - w1)) * (Real.sqrt (V - W) + Real.sqrt (V - w1)) = w1 - W := by
    nlinarith [Real.sq_sqrt hdel_nn, Real.sq_sqrt hrem_nn]
  have hmul2 : (Real.sqrt w1 - Real.sqrt W) * (Real.sqrt w1 + Real.sqrt W) = w1 - W := by
    nlinarith [Real.sq_sqrt hw1_pos.le, Real.sq_sqrt hW0]
  have hBA : B * Real.sqrt w1 ≤ A * Real.sqrt (V - w1) := by
    apply le_of_pow_le_pow (k := 2) (by norm_num) (by positivity) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hw1_pos.le, Real.sq_sqrt hrem_nn]
    exact hcrit
  have hs1_pos : 0 < Real.sqrt w1 + Real.sqrt W := by
    have : 0 < Real.sqrt w1 := Real.sqrt_pos.mpr hw1_pos
    linarith [Real.sqrt_nonneg W]
  have hs2_ge : 2 * Real.sqrt (V - w1) ≤ Real.sqrt (V - W) + Real.sqrt (V - w1) := by
    have : Real.sqrt (V - w1) ≤ Real.sqrt (V - W) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hs1_le : Real.sqrt w1 + Real.sqrt W ≤ 2 * Real.sqrt w1 := by
    have : Real.sqrt W ≤ Real.sqrt w1 := Real.sqrt_le_sqrt hWw1
    linarith
  have hcomp : B * (Real.sqrt w1 + Real.sqrt W) ≤ A * (Real.sqrt (V - W) + Real.sqrt (V - w1)) := by
    calc B * (Real.sqrt w1 + Real.sqrt W)
        ≤ B * (2 * Real.sqrt w1) := mul_le_mul_of_nonneg_left hs1_le hB
      _ = 2 * (B * Real.sqrt w1) := by ring
      _ ≤ 2 * (A * Real.sqrt (V - w1)) := by linarith
      _ = A * (2 * Real.sqrt (V - w1)) := by ring
      _ ≤ A * (Real.sqrt (V - W) + Real.sqrt (V - w1)) := mul_le_mul_of_nonneg_left hs2_ge hA.le
  have hprod_le :
      B * (Real.sqrt (V - W) - Real.sqrt (V - w1)) *
        ((Real.sqrt (V - W) + Real.sqrt (V - w1)) * (Real.sqrt w1 + Real.sqrt W)) ≤
      A * (Real.sqrt w1 - Real.sqrt W) *
        ((Real.sqrt (V - W) + Real.sqrt (V - w1)) * (Real.sqrt w1 + Real.sqrt W)) := by
    have hlhs : B * (Real.sqrt (V - W) - Real.sqrt (V - w1)) *
        ((Real.sqrt (V - W) + Real.sqrt (V - w1)) * (Real.sqrt w1 + Real.sqrt W)) =
        (w1 - W) * (B * (Real.sqrt w1 + Real.sqrt W)) := by
      calc B * (Real.sqrt (V - W) - Real.sqrt (V - w1)) *
            ((Real.sqrt (V - W) + Real.sqrt (V - w1)) * (Real.sqrt w1 + Real.sqrt W))
          = B * ((Real.sqrt (V - W) - Real.sqrt (V - w1)) *
              (Real.sqrt (V - W) + Real.sqrt (V - w1))) * (Real.sqrt w1 + Real.sqrt W) := by ring
        _ = B * (w1 - W) * (Real.sqrt w1 + Real.sqrt W) := by rw [hmul1]
        _ = (w1 - W) * (B * (Real.sqrt w1 + Real.sqrt W)) := by ring
    have hrhs : A * (Real.sqrt w1 - Real.sqrt W) *
        ((Real.sqrt (V - W) + Real.sqrt (V - w1)) * (Real.sqrt w1 + Real.sqrt W)) =
        (w1 - W) * (A * (Real.sqrt (V - W) + Real.sqrt (V - w1))) := by
      calc A * (Real.sqrt w1 - Real.sqrt W) *
            ((Real.sqrt (V - W) + Real.sqrt (V - w1)) * (Real.sqrt w1 + Real.sqrt W))
          = A * ((Real.sqrt w1 - Real.sqrt W) * (Real.sqrt w1 + Real.sqrt W)) *
              (Real.sqrt (V - W) + Real.sqrt (V - w1)) := by ring
        _ = A * (w1 - W) * (Real.sqrt (V - W) + Real.sqrt (V - w1)) := by rw [hmul2]
        _ = (w1 - W) * (A * (Real.sqrt (V - W) + Real.sqrt (V - w1))) := by ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hcomp (by linarith)
  have hden_pos : 0 < (Real.sqrt (V - W) + Real.sqrt (V - w1)) * (Real.sqrt w1 + Real.sqrt W) := by
    have hsum_pos : 0 < Real.sqrt (V - W) + Real.sqrt (V - w1) := by
      have : 0 < Real.sqrt (V - W) := Real.sqrt_pos.mpr (by linarith)
      linarith [Real.sqrt_nonneg (V - w1)]
    exact mul_pos hsum_pos hs1_pos
  have hcancel : B * (Real.sqrt (V - W) - Real.sqrt (V - w1)) ≤ A * (Real.sqrt w1 - Real.sqrt W) :=
    le_of_mul_le_mul_right hprod_le hden_pos
  linarith

private lemma zone2M4_W_mono_ht4 {ρ V w1 W rem del : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 16) (_hW0 : 0 ≤ W) (hWw1 : W ≤ w1)
    (hw1_pos : 0 < w1) (hV_pos : 0 ≤ V) (hV_le : V ≤ 4 * w1)
    (hrem_pos : 0 < rem) (hdel_ge : rem ≤ del) (hdel_le_V : del ≤ V)
    (hdel_eq : del = rem + (w1 - W)) :
    let d := w1 - W
    let l2 := Real.sqrt (Real.sqrt 3) * Real.sqrt W
    let l2w := Real.sqrt (Real.sqrt 3) * Real.sqrt w1
    let r2L := 3 * ρ * Real.sqrt del
    let r2Lw := 3 * ρ * Real.sqrt rem
    4 * l2 * r2L ^ 3 - 4 * l2w * r2Lw ^ 3 ≤ (1 / 2 : ℝ) * d * w1 := by
  intro d l2 l2w r2L r2Lw
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hWw1
  have hdel_nn : 0 ≤ del := le_trans hrem_pos.le hdel_ge
  have hl2_le : l2 ≤ l2w := by dsimp [l2, l2w]; gcongr
  have hdel32 : del * Real.sqrt del - rem * Real.sqrt rem ≤ (3 / 2 : ℝ) * Real.sqrt V * d := by
    have hnum : (del * Real.sqrt del - rem * Real.sqrt rem) * (Real.sqrt del + Real.sqrt rem) =
        d * (del + Real.sqrt del * Real.sqrt rem + rem) := by
      calc (del * Real.sqrt del - rem * Real.sqrt rem) * (Real.sqrt del + Real.sqrt rem)
          = del * Real.sqrt del ^ 2 + del * Real.sqrt del * Real.sqrt rem -
              rem * Real.sqrt del * Real.sqrt rem - rem * Real.sqrt rem ^ 2 := by ring
        _ = del ^ 2 - rem ^ 2 + (del - rem) * (Real.sqrt del * Real.sqrt rem) := by
            rw [Real.sq_sqrt hdel_nn, Real.sq_sqrt hrem_pos.le]; ring
        _ = (del - rem) * (del + Real.sqrt del * Real.sqrt rem + rem) := by ring
        _ = d * (del + Real.sqrt del * Real.sqrt rem + rem) := by rw [hdel_eq]; ring
    have hmid : del + Real.sqrt del * Real.sqrt rem + rem ≤
        (3 / 2 : ℝ) * Real.sqrt V * (Real.sqrt del + Real.sqrt rem) := by
      have h1 : Real.sqrt del ≤ Real.sqrt V := Real.sqrt_le_sqrt hdel_le_V
      have h2 : Real.sqrt rem ≤ Real.sqrt del := Real.sqrt_le_sqrt hdel_ge
      have h3 : del = Real.sqrt del * Real.sqrt del := (Real.mul_self_sqrt hdel_nn).symm
      have h4 : rem ≤ Real.sqrt del * Real.sqrt rem := by
        calc rem = Real.sqrt rem * Real.sqrt rem := (Real.mul_self_sqrt hrem_pos.le).symm
          _ ≤ Real.sqrt del * Real.sqrt rem := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      have h2m : Real.sqrt del * Real.sqrt rem ≤ Real.sqrt del * Real.sqrt del :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg del)
      have hmid1 : del + Real.sqrt del * Real.sqrt rem + rem ≤
          (3 / 2 : ℝ) * (Real.sqrt del * Real.sqrt del + Real.sqrt del * Real.sqrt rem) := by
        linarith [h3, h4, h2m]
      calc del + Real.sqrt del * Real.sqrt rem + rem
          ≤ (3 / 2 : ℝ) * (Real.sqrt del * Real.sqrt del + Real.sqrt del * Real.sqrt rem) := hmid1
        _ = (3 / 2 : ℝ) * Real.sqrt del * (Real.sqrt del + Real.sqrt rem) := by ring
        _ ≤ (3 / 2 : ℝ) * Real.sqrt V * (Real.sqrt del + Real.sqrt rem) := by gcongr
    have hden_pos : 0 < Real.sqrt del + Real.sqrt rem := by
      have : 0 < Real.sqrt rem := Real.sqrt_pos.mpr hrem_pos
      linarith [Real.sqrt_nonneg del]
    have hmul_le : (del * Real.sqrt del - rem * Real.sqrt rem) * (Real.sqrt del + Real.sqrt rem) ≤
        ((3 / 2 : ℝ) * Real.sqrt V * d) * (Real.sqrt del + Real.sqrt rem) := by
      rw [hnum]
      calc d * (del + Real.sqrt del * Real.sqrt rem + rem)
          ≤ d * ((3 / 2 : ℝ) * Real.sqrt V * (Real.sqrt del + Real.sqrt rem)) :=
            mul_le_mul_of_nonneg_left hmid hd_nn
        _ = ((3 / 2 : ℝ) * Real.sqrt V * d) * (Real.sqrt del + Real.sqrt rem) := by ring
    exact le_of_mul_le_mul_right hmul_le hden_pos
  have hr3_eq : r2L ^ 3 - r2Lw ^ 3 = 27 * ρ ^ 3 * (del * Real.sqrt del - rem * Real.sqrt rem) := by
    dsimp [r2L, r2Lw]
    have h1 : Real.sqrt del ^ 3 = del * Real.sqrt del := by rw [pow_succ, Real.sq_sqrt hdel_nn]
    have h2 : Real.sqrt rem ^ 3 = rem * Real.sqrt rem := by rw [pow_succ, Real.sq_sqrt hrem_pos.le]
    calc (3 * ρ * Real.sqrt del) ^ 3 - (3 * ρ * Real.sqrt rem) ^ 3
        = 27 * ρ ^ 3 * (Real.sqrt del ^ 3 - Real.sqrt rem ^ 3) := by ring
      _ = 27 * ρ ^ 3 * (del * Real.sqrt del - rem * Real.sqrt rem) := by rw [h1, h2]
  have hss3 : Real.sqrt (Real.sqrt 3) ≤ 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> [norm_num; exact (by rw [Real.sqrt_le_iff]; constructor <;> norm_num)]
  have hsqVw1 : Real.sqrt w1 * Real.sqrt V ≤ 2 * w1 := by
    have : Real.sqrt V ≤ 2 * Real.sqrt w1 := by
      apply le_of_pow_le_pow (k := 2) (by norm_num) (Real.sqrt_nonneg _) (by positivity)
      rw [mul_pow, Real.sq_sqrt hV_pos, Real.sq_sqrt hw1_pos.le]
      linarith
    calc Real.sqrt w1 * Real.sqrt V ≤ Real.sqrt w1 * (2 * Real.sqrt w1) :=
          mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt w1 * Real.sqrt w1) := by ring
      _ = 2 * w1 := by rw [Real.mul_self_sqrt hw1_pos.le]
  have hr3 : ρ ^ 3 ≤ (1 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ hρ0 hρ1 3
  have hr2L_nn : 0 ≤ r2L ^ 3 := by dsimp [r2L]; positivity
  have hl2_r2L : 4 * l2 * r2L ^ 3 ≤ 4 * l2w * r2L ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2_le (by norm_num)) hr2L_nn
  calc 4 * l2 * r2L ^ 3 - 4 * l2w * r2Lw ^ 3
      ≤ 4 * l2w * (r2L ^ 3 - r2Lw ^ 3) := by linarith
    _ = 108 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt w1 * (del * Real.sqrt del - rem * Real.sqrt rem) := by
        rw [hr3_eq]; dsimp [l2w]; ring
    _ ≤ 108 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt w1 * ((3 / 2 : ℝ) * Real.sqrt V * d) := by
        gcongr
    _ = 162 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * (Real.sqrt w1 * Real.sqrt V) * d := by ring
    _ ≤ 162 * 2 * (1 / 16 : ℝ) ^ 3 * (2 * w1) * d := by
        have h1 : 162 * Real.sqrt (Real.sqrt 3) ≤ 162 * 2 := mul_le_mul_of_nonneg_left hss3 (by norm_num)
        have h2 : 162 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 ≤ 162 * 2 * (1 / 16 : ℝ) ^ 3 :=
          mul_le_mul h1 hr3 (by positivity) (by norm_num)
        have h3 : 162 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * (Real.sqrt w1 * Real.sqrt V) ≤
            162 * 2 * (1 / 16 : ℝ) ^ 3 * (2 * w1) :=
          mul_le_mul h2 hsqVw1 (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_right h3 hd_nn
    _ = (324 / 2048 : ℝ) * (w1 * d) := by ring
    _ ≤ (1 / 2 : ℝ) * (w1 * d) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hw1_pos.le hd_nn)
    _ = (1 / 2 : ℝ) * d * w1 := by ring

private lemma zone2M4_W_mono_ht5 {ρ V w1 W rem del : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 16) (hWw1 : W ≤ w1)
    (hw1_pos : 0 < w1) (hV_le : V ≤ 4 * w1)
    (hrem_pos : 0 ≤ rem) (hdel_ge : rem ≤ del) (hdel_le_V : del ≤ V)
    (hdel_eq : del = rem + (w1 - W)) :
    let d := w1 - W
    let r2L := 3 * ρ * Real.sqrt del
    let r2Lw := 3 * ρ * Real.sqrt rem
    r2L ^ 4 - r2Lw ^ 4 ≤ (1 / 10 : ℝ) * d * w1 := by
  intro d r2L r2Lw
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hWw1
  have hdel_nn : 0 ≤ del := le_trans hrem_pos hdel_ge
  have hr4_eq : r2L ^ 4 = 81 * ρ ^ 4 * del ^ 2 := by
    dsimp [r2L]; rw [mul_pow, mul_pow, show Real.sqrt del ^ 4 = (Real.sqrt del ^ 2) ^ 2 by ring, Real.sq_sqrt hdel_nn]; ring
  have hr4w_eq : r2Lw ^ 4 = 81 * ρ ^ 4 * rem ^ 2 := by
    dsimp [r2Lw]; rw [mul_pow, mul_pow, show Real.sqrt rem ^ 4 = (Real.sqrt rem ^ 2) ^ 2 by ring, Real.sq_sqrt hrem_pos]; ring
  rw [hr4_eq, hr4w_eq]
  have hr4 : ρ ^ 4 ≤ (1 / 16 : ℝ) ^ 4 := pow_le_pow_left₀ hρ0 hρ1 4
  have hdiff2 : del ^ 2 - rem ^ 2 ≤ 2 * V * d := by
    have hfac : del ^ 2 - rem ^ 2 = (del + rem) * d := by rw [hdel_eq]; ring
    have hadd : del + rem ≤ 2 * V := by linarith [hdel_le_V, hrem_pos]
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hadd hd_nn
  have hV_nn : 0 ≤ V := le_trans hrem_pos (le_trans hdel_ge hdel_le_V)
  calc 81 * ρ ^ 4 * del ^ 2 - 81 * ρ ^ 4 * rem ^ 2
      = 81 * ρ ^ 4 * (del ^ 2 - rem ^ 2) := by ring
    _ ≤ 81 * ρ ^ 4 * (2 * V * d) := mul_le_mul_of_nonneg_left hdiff2 (by positivity)
    _ ≤ 81 * (1 / 16 : ℝ) ^ 4 * (2 * (4 * w1) * d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr4 (by norm_num))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV_le (by norm_num)) hd_nn)
          (mul_nonneg (mul_nonneg (by norm_num) hV_nn) hd_nn) (by norm_num)
    _ = (648 / 65536 : ℝ) * (w1 * d) := by ring
    _ ≤ (1 / 10 : ℝ) * (w1 * d) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hw1_pos.le hd_nn)
    _ = (1 / 10 : ℝ) * d * w1 := by ring

private lemma zone2M4_W_mono {ρ c W : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hc0 : 533 / 10000 ≤ c) (hc1 : c ≤ 29 / 64)
    (hW0 : 0 ≤ W) (hWw1 : W ≤ (psiAlg c) ^ 2) :
    let del := c * (1 - c) - W
    let l2 := Real.sqrt (Real.sqrt 3) * Real.sqrt W
    let r2L := 3 * ρ * Real.sqrt del
    ρ ^ 4 * (3 * W ^ 2 + 4 * ρ ^ 2 * Real.sqrt (6 * W ^ 3 * del) +
      6 * l2 ^ 2 * r2L ^ 2 + 4 * l2 * r2L ^ 3 + r2L ^ 4) ≤ zone2M4 ρ c := by
  intro del l2 r2L
  set V := c * (1 - c)
  set w1 := (psiAlg c) ^ 2
  set rem := zone2Rem c
  have hrem_eq : rem = V - w1 := by
    dsimp [rem, V, w1]
    unfold zone2Rem
    exact max_eq_right (sub_nonneg.mpr (psiAlg_sq_le (by linarith) (by linarith)))
  have hw1_upper : w1 ≤ (24 / 25 : ℝ) * V := psiAlg_sq_le_zone2M4 (by linarith) hc1
  have hw1_lower : (1 / 4 : ℝ) * V ≤ w1 := quarter_var_le_psiAlg_sq hc0 hc1
  have hV_pos : 0 < V := by dsimp [V]; nlinarith
  have hw1_pos : 0 < w1 := by linarith
  have hrem_pos : 0 < rem := by rw [hrem_eq]; linarith
  have hrem_ge : w1 ≤ 24 * rem := by rw [hrem_eq]; linarith
  have hV_le : V ≤ 4 * w1 := by linarith
  have hdel_ge : rem ≤ del := by dsimp [del]; rw [hrem_eq]; linarith
  have hdel_le_V : del ≤ V := by dsimp [del, V]; linarith
  have hdel_nn : 0 ≤ del := le_trans hrem_pos.le hdel_ge
  set d := w1 - W
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hWw1
  have hdel_eq : del = rem + d := by dsimp [del, d]; rw [hrem_eq]; ring
  -- Term 1 gain: `3 * w1^2 - 3 * W^2 = 3 * d * (w1 + W) ≥ 3 * d * w1`
  have hgain : 3 * d * w1 ≤ 3 * w1 ^ 2 - 3 * W ^ 2 := by
    have : 3 * w1 ^ 2 - 3 * W ^ 2 = 3 * d * (w1 + W) := by dsimp [d]; ring
    nlinarith
  -- Term 2: `4 * ρ^2 * (sqrt(6 W^3 del) - sqrt(6 w1^3 rem)) ≤ 0.1 * d * w1`
  have ht2 : 4 * ρ ^ 2 * Real.sqrt (6 * W ^ 3 * del) - 4 * ρ ^ 2 * Real.sqrt (6 * w1 ^ 3 * rem) ≤
      (1 / 10 : ℝ) * d * w1 := by
    have hW3 : W ^ 3 ≤ w1 ^ 3 := pow_le_pow_left₀ hW0 hWw1 3
    have hsq_step : Real.sqrt (6 * W ^ 3 * del) ≤ Real.sqrt (6 * w1 ^ 3 * del) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hdel_nn)
    have hmul_c : Real.sqrt (6 * w1 ^ 3 * del) - Real.sqrt (6 * w1 ^ 3 * rem) =
        Real.sqrt (6 * w1 ^ 3) * (Real.sqrt del - Real.sqrt rem) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 6 * w1 ^ 3),
        Real.sqrt_mul (by positivity : 0 ≤ 6 * w1 ^ 3)]
      ring
    have hconj : (Real.sqrt del - Real.sqrt rem) * (2 * Real.sqrt rem) ≤ d := by
      have h1 : Real.sqrt del - Real.sqrt rem ≥ 0 := sub_nonneg.mpr (Real.sqrt_le_sqrt hdel_ge)
      have h2 : 2 * Real.sqrt rem ≤ Real.sqrt del + Real.sqrt rem := by
        linarith [Real.sqrt_le_sqrt hdel_ge]
      calc (Real.sqrt del - Real.sqrt rem) * (2 * Real.sqrt rem)
          ≤ (Real.sqrt del - Real.sqrt rem) * (Real.sqrt del + Real.sqrt rem) :=
            mul_le_mul_of_nonneg_left h2 h1
        _ = del - rem := by nlinarith [Real.sq_sqrt hdel_nn, Real.sq_sqrt hrem_pos.le]
        _ = d := by rw [hdel_eq]; ring
    have hs6 : Real.sqrt (6 * w1 ^ 3) = w1 * Real.sqrt (6 * w1) := by
      rw [show 6 * w1 ^ 3 = w1 ^ 2 * (6 * w1) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw1_pos.le]
    have hsqrt_ratio : Real.sqrt (6 * w1) ≤ 12 * Real.sqrt rem := by
      apply le_of_pow_le_pow (k := 2) (by norm_num) (Real.sqrt_nonneg _) (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hrem_pos.le]
      linarith
    have hr2 : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := sq_le_sq' (by linarith) hρ1
    have hprod_d : 2 * Real.sqrt rem * (4 * ρ ^ 2 * (Real.sqrt (6 * w1 ^ 3) * (Real.sqrt del - Real.sqrt rem))) ≤
        2 * Real.sqrt rem * ((1 / 10 : ℝ) * d * w1) := by
      calc 2 * Real.sqrt rem * (4 * ρ ^ 2 * (Real.sqrt (6 * w1 ^ 3) * (Real.sqrt del - Real.sqrt rem)))
          = 4 * ρ ^ 2 * Real.sqrt (6 * w1 ^ 3) * ((Real.sqrt del - Real.sqrt rem) * (2 * Real.sqrt rem)) := by ring
        _ ≤ 4 * ρ ^ 2 * Real.sqrt (6 * w1 ^ 3) * d :=
            mul_le_mul_of_nonneg_left hconj (by positivity)
        _ = 4 * ρ ^ 2 * (w1 * Real.sqrt (6 * w1)) * d := by rw [hs6]
        _ ≤ 4 * (1 / 16 : ℝ) ^ 2 * (w1 * (12 * Real.sqrt rem)) * d := by gcongr
        _ = 2 * Real.sqrt rem * ((24 / 256 : ℝ) * d * w1) := by ring
        _ ≤ 2 * Real.sqrt rem * ((1 / 10 : ℝ) * d * w1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith [mul_nonneg hd_nn hw1_pos.le]
    have hdiff_le := le_of_mul_le_mul_left hprod_d (by positivity : 0 < 2 * Real.sqrt rem)
    calc 4 * ρ ^ 2 * Real.sqrt (6 * W ^ 3 * del) - 4 * ρ ^ 2 * Real.sqrt (6 * w1 ^ 3 * rem)
        ≤ 4 * ρ ^ 2 * (Real.sqrt (6 * w1 ^ 3 * del) - Real.sqrt (6 * w1 ^ 3 * rem)) := by
          have := mul_le_mul_of_nonneg_left hsq_step (by positivity : 0 ≤ 4 * ρ ^ 2)
          linarith
      _ = 4 * ρ ^ 2 * (Real.sqrt (6 * w1 ^ 3) * (Real.sqrt del - Real.sqrt rem)) := by rw [hmul_c]
      _ ≤ (1 / 10 : ℝ) * d * w1 := hdiff_le
  -- Term 3: `6 * l2^2 * r2L^2 - 6 * l2_w1^2 * r2L_w1^2 ≤ 1 * d * w1`
  have hl2_sq : l2 ^ 2 = Real.sqrt 3 * W := by
    dsimp [l2]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hW0]
  have hr2L_sq : r2L ^ 2 = 9 * ρ ^ 2 * del := by
    dsimp [r2L]; rw [mul_pow, mul_pow, Real.sq_sqrt hdel_nn]; ring
  set l2w := Real.sqrt (Real.sqrt 3) * Real.sqrt w1
  set r2Lw := 3 * ρ * Real.sqrt rem
  have hl2w_sq : l2w ^ 2 = Real.sqrt 3 * w1 := by
    dsimp [l2w]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hw1_pos.le]
  have hr2Lw_sq : r2Lw ^ 2 = 9 * ρ ^ 2 * rem := by
    dsimp [r2Lw]; rw [mul_pow, mul_pow, Real.sq_sqrt hrem_pos.le]; ring
  have ht3 : 6 * l2 ^ 2 * r2L ^ 2 - 6 * l2w ^ 2 * r2Lw ^ 2 ≤ d * w1 := by
    rw [hl2_sq, hr2L_sq, hl2w_sq, hr2Lw_sq]
    have hs3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hr2 : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := sq_le_sq' (by linarith) hρ1
    have hW_rem : W * del - w1 * rem ≤ W * d := by rw [hdel_eq]; nlinarith [hrem_pos.le]
    have hcoeff : 54 * Real.sqrt 3 * ρ ^ 2 ≤ 54 * 2 * (1 / 16 : ℝ) ^ 2 := by
      have h1 : 54 * Real.sqrt 3 * ρ ^ 2 ≤ 54 * 2 * ρ ^ 2 := by nlinarith [sq_nonneg ρ]
      have h2 : 54 * 2 * ρ ^ 2 ≤ 54 * 2 * (1 / 16 : ℝ) ^ 2 := by nlinarith
      exact h1.trans h2
    have hWd : W * d ≤ w1 * d := mul_le_mul_of_nonneg_right hWw1 hd_nn
    calc 6 * (Real.sqrt 3 * W) * (9 * ρ ^ 2 * del) - 6 * (Real.sqrt 3 * w1) * (9 * ρ ^ 2 * rem)
        = 54 * Real.sqrt 3 * ρ ^ 2 * (W * del - w1 * rem) := by ring
      _ ≤ 54 * Real.sqrt 3 * ρ ^ 2 * (W * d) := mul_le_mul_of_nonneg_left hW_rem (by positivity)
      _ ≤ 54 * 2 * (1 / 16 : ℝ) ^ 2 * (w1 * d) :=
          mul_le_mul hcoeff hWd (mul_nonneg hW0 hd_nn) (by positivity)
      _ = (108 / 256 : ℝ) * (w1 * d) := by ring
      _ ≤ 1 * (w1 * d) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hw1_pos.le hd_nn)
      _ = d * w1 := by ring
  -- Term 4: `4 * l2 * r2L^3 - 4 * l2w * r2Lw^3 ≤ (1/2) * d * w1`
  have ht4 : 4 * l2 * r2L ^ 3 - 4 * l2w * r2Lw ^ 3 ≤ (1 / 2 : ℝ) * d * w1 :=
    zone2M4_W_mono_ht4 hρ0.le hρ1 hW0 hWw1 hw1_pos hV_pos.le hV_le hrem_pos hdel_ge hdel_le_V hdel_eq
  -- Term 5: `r2L^4 - r2Lw^4 ≤ (1/10) * d * w1`
  have ht5 : r2L ^ 4 - r2Lw ^ 4 ≤ (1 / 10 : ℝ) * d * w1 :=
    zone2M4_W_mono_ht5 hρ0.le hρ1 hWw1 hw1_pos hV_le hrem_pos.le hdel_ge hdel_le_V hdel_eq
  have hdw_nn : 0 ≤ d * w1 := mul_nonneg hd_nn hw1_pos.le
  have hinner_le :
      3 * W ^ 2 + 4 * ρ ^ 2 * Real.sqrt (6 * W ^ 3 * del) +
        6 * l2 ^ 2 * r2L ^ 2 + 4 * l2 * r2L ^ 3 + r2L ^ 4 ≤
      3 * w1 ^ 2 + 4 * ρ ^ 2 * Real.sqrt (6 * w1 ^ 3 * rem) +
        6 * l2w ^ 2 * r2Lw ^ 2 + 4 * l2w * r2Lw ^ 3 + r2Lw ^ 4 := by
    linarith [hgain, ht2, ht3, ht4, ht5, hdw_nn]
  have hl2w_eq : l2w = Real.sqrt (Real.sqrt 3) * psiAlg c := by
    dsimp [l2w, w1]
    rw [Real.sqrt_sq (psiAlg_nonneg (by linarith) (by linarith))]
  rw [hl2w_eq] at hinner_le
  unfold zone2M4
  dsimp only
  exact mul_le_mul_of_nonneg_left hinner_le (pow_nonneg hρ0.le 4)

end Zone2Mono

/-! ## 5. Zone 2 Moments (`E_Z_*`) -/

section Zone2Moments

private lemma T_zeroOne_bounds {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (x : Fin n → Bool) :
    0 ≤ T ρ g x ∧ T ρ g x ≤ 1 := by
  have hk_nn : ∀ y : Fin n → Bool, 0 ≤ ∏ i : Fin n, kfac ρ (x i) (y i) := by
    intro y
    refine Finset.prod_nonneg fun i _ => ?_
    cases x i <;> cases y i <;> simp [kfac] <;> linarith
  have hg_bounds : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => by
    rcases hg y with h | h <;> simp [h]
  constructor
  · unfold T
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hk_nn y) (hg_bounds y).1
  · calc T ρ g x = ∑ y : Fin n → Bool, (∏ i, kfac ρ (x i) (y i)) * g y := rfl
      _ ≤ ∑ y : Fin n → Bool, (∏ i, kfac ρ (x i) (y i)) * 1 := by
          refine Finset.sum_le_sum fun y _ => ?_
          exact mul_le_mul_of_nonneg_left (hg_bounds y).2 (hk_nn y)
      _ = 1 := by simp only [mul_one, kernel_sum_one]

theorem E_Z_sq_le_zone2V1 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) :
    E (fun x => (T ρ g x - E g) ^ 2) ≤ zone2V1 ρ (E g) := by
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 := E_T_sub_E_sq_le_v1 hrho_abs hg
  have hW := W1_le_psiAlg_sq (isUnitInterval_of_isZeroOne hg)
  have hrem_le : E g * (1 - E g) - (psiAlg (E g)) ^ 2 ≤ zone2Rem (E g) := le_max_right _ _
  have hstep : (1 - ρ ^ 2) * (psiAlg (E g)) ^ 2 + ρ ^ 2 * E g * (1 - E g) ≤
      (psiAlg (E g)) ^ 2 + ρ ^ 2 * zone2Rem (E g) := by
    have hr2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    nlinarith
  unfold zone2V1
  exact le_trans h1 (mul_le_mul_of_nonneg_left hstep (sq_nonneg ρ))

theorem E_Z_pow4_le_zone2M4 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 29 / 64) :
    E (fun x => (T ρ g x - E g) ^ 4) ≤ zone2M4 ρ (E g) := by
  have hgen := E_T_sub_E_pow4_gen hρ0 hρ1 g
  have hL4 := (E_deg1Part_pow4_le g).2.2
  have hrem : remEnergy g = E g * (1 - E g) - W1 g := remEnergy_of_isZeroOne hg
  have hW_nn : 0 ≤ W1 g := W1_nonneg g
  have hW_le : W1 g ≤ (psiAlg (E g)) ^ 2 := W1_le_psiAlg_sq (isUnitInterval_of_isZeroOne hg)
  have hmono := zone2M4_W_mono hρ0 hρ1 hc0 hc1 hW_nn hW_le
  dsimp only at hgen hmono
  rw [hrem] at hgen
  have hle_gen : E (fun x => (T ρ g x - E g) ^ 4) ≤
      ρ ^ 4 * (3 * W1 g ^ 2 +
        4 * ρ ^ 2 * Real.sqrt (6 * W1 g ^ 3 * (E g * (1 - E g) - W1 g)) +
        6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 g)) ^ 2 *
          (3 * ρ * Real.sqrt (E g * (1 - E g) - W1 g)) ^ 2 +
        4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 g)) *
          (3 * ρ * Real.sqrt (E g * (1 - E g) - W1 g)) ^ 3 +
        (3 * ρ * Real.sqrt (E g * (1 - E g) - W1 g)) ^ 4) := by
    have hsq_rw : Real.sqrt 6 * W1 g * Real.sqrt (W1 g) * Real.sqrt (E g * (1 - E g) - W1 g) =
        Real.sqrt (6 * W1 g ^ 3 * (E g * (1 - E g) - W1 g)) := by
      have hdel_nn : 0 ≤ E g * (1 - E g) - W1 g := hrem ▸ remEnergy_nonneg g
      rw [show 6 * W1 g ^ 3 * (E g * (1 - E g) - W1 g) =
          6 * W1 g ^ 2 * W1 g * (E g * (1 - E g) - W1 g) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hW_nn]
    set tail4 :=
      4 * ρ ^ 2 * (Real.sqrt 6 * W1 g * Real.sqrt (W1 g) * Real.sqrt (E g * (1 - E g) - W1 g)) +
        6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 g)) ^ 2 *
          (3 * ρ * Real.sqrt (E g * (1 - E g) - W1 g)) ^ 2 +
        4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 g)) *
          (3 * ρ * Real.sqrt (E g * (1 - E g) - W1 g)) ^ 3 +
        (3 * ρ * Real.sqrt (E g * (1 - E g) - W1 g)) ^ 4
    have hgen' : E (fun x => (T ρ g x - E g) ^ 4) ≤
        ρ ^ 4 * (E (fun x => deg1Part g x ^ 4) + tail4) := by
      simpa only [add_assoc, tail4] using hgen
    have hstep4 : E (fun x => (T ρ g x - E g) ^ 4) ≤ ρ ^ 4 * (3 * W1 g ^ 2 + tail4) :=
      le_trans hgen' (mul_le_mul_of_nonneg_left (add_le_add hL4 le_rfl) (pow_nonneg hρ0.le 4))
    calc E (fun x => (T ρ g x - E g) ^ 4)
        ≤ ρ ^ 4 * (3 * W1 g ^ 2 + tail4) := hstep4
      _ = ρ ^ 4 * (3 * W1 g ^ 2 +
            4 * ρ ^ 2 * Real.sqrt (6 * W1 g ^ 3 * (E g * (1 - E g) - W1 g)) +
            6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 g)) ^ 2 *
              (3 * ρ * Real.sqrt (E g * (1 - E g) - W1 g)) ^ 2 +
            4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt (W1 g)) *
              (3 * ρ * Real.sqrt (E g * (1 - E g) - W1 g)) ^ 3 +
            (3 * ρ * Real.sqrt (E g * (1 - E g) - W1 g)) ^ 4) := by
          dsimp [tail4]; rw [hsq_rw]; ring
  exact le_trans hle_gen hmono

theorem E_abs_Z_cube_le_zone2M3 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 29 / 64) :
    E (fun x => |T ρ g x - E g| ^ 3) ≤ zone2M3 ρ (E g) := by
  set Z : (Fin n → Bool) → ℝ := fun x => T ρ g x - E g
  have h2 := E_Z_sq_le_zone2V1 hρ0 hρ1 hg
  have h4 := E_Z_pow4_le_zone2M4 hρ0 hρ1 hg hc0 hc1
  have hcs : E (fun x => |Z x| ^ 3) ^ 2 ≤ E (fun x => Z x ^ 2) * E (fun x => Z x ^ 4) := by
    have h := E_mul_sq_le (fun x => |Z x|) (fun x => Z x ^ 2)
    have h1 : (fun x => |Z x| * Z x ^ 2) = fun x => |Z x| ^ 3 := by
      funext x; rw [show Z x ^ 2 = |Z x| ^ 2 by rw [sq_abs]]; ring
    have h2' : (fun x => |Z x| ^ 2) = fun x => Z x ^ 2 := by funext x; rw [sq_abs]
    have h3 : (fun x => (Z x ^ 2) ^ 2) = fun x => Z x ^ 4 := by funext x; ring
    rwa [h1, h2', h3] at h
  have hnn : 0 ≤ E (fun x => |Z x| ^ 3) := E_nonneg_of_nonneg fun x => by positivity
  have hV1_nn : 0 ≤ zone2V1 ρ (E g) := by
    unfold zone2V1 zone2Rem
    have hpsi := psiAlg_nonneg (by linarith : 0 ≤ E g) (by linarith : E g ≤ 1)
    positivity
  have hM4_nn : 0 ≤ zone2M4 ρ (E g) := by
    unfold zone2M4 zone2Rem
    have hpsi := psiAlg_nonneg (by linarith : 0 ≤ E g) (by linarith : E g ≤ 1)
    positivity
  have hM3_nn : 0 ≤ zone2M3 ρ (E g) := Real.sqrt_nonneg _
  apply le_of_pow_le_pow (k := 2) (by norm_num) hnn hM3_nn
  unfold zone2M3
  rw [Real.sq_sqrt (mul_nonneg hV1_nn hM4_nn)]
  exact le_trans hcs (mul_le_mul h2 h4 (E_nonneg_of_nonneg fun _ => by positivity) hV1_nn)

private lemma E_negPart_deg1Part_pow {n : ℕ} (g : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≠ 0) :
    E (fun x => max (-deg1Part g x) 0 ^ k) = (1 / 2 : ℝ) * E (fun x => |deg1Part g x| ^ k) := by
  have hr := E_negPart_deg1Part_rpow g (p := (k : ℝ)) (Nat.cast_ne_zero.mpr hk)
  have h1 : (fun x => max (-deg1Part g x) 0 ^ k) = fun x => max (-deg1Part g x) 0 ^ (k : ℝ) := by
    funext x; rw [Real.rpow_natCast]
  have h2 : (fun x => |deg1Part g x| ^ k) = fun x => |deg1Part g x| ^ (k : ℝ) := by
    funext x; rw [Real.rpow_natCast]
  rw [h1, h2, hr]

private lemma E_posPart_deg1Part_pow {n : ℕ} (g : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≠ 0) :
    E (fun x => max (deg1Part g x) 0 ^ k) = (1 / 2 : ℝ) * E (fun x => |deg1Part g x| ^ k) := by
  have hcomp : E (fun x => max (deg1Part g x) 0 ^ k) =
      E (fun x => max (deg1Part g (fun i => !x i)) 0 ^ k) :=
    (E_comp_not (fun x => max (deg1Part g x) 0 ^ k)).symm
  have hneg : (fun x : Fin n → Bool => max (deg1Part g (fun i => !x i)) 0 ^ k) =
      fun x => max (-deg1Part g x) 0 ^ k := by
    funext x; rw [deg1Part_comp_not]
  rw [hcomp, hneg]
  exact E_negPart_deg1Part_pow g k hk

private lemma zone2Rem_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    zone2Rem c = c * (1 - c) - (psiAlg c) ^ 2 := by
  unfold zone2Rem
  exact max_eq_right (sub_nonneg.mpr (psiAlg_sq_le hc0 hc1))

private lemma zone2Rem_nonneg (c : ℝ) : 0 ≤ zone2Rem c :=
  le_max_left _ _

private lemma zone2M4_nonneg {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ zone2M4 ρ c := by
  unfold zone2M4
  have hpsi := psiAlg_nonneg hc0 hc1
  have hrem := zone2Rem_nonneg c
  positivity

private lemma zone2m4Half_nonneg {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ zone2m4Half ρ c := by
  unfold zone2m4Half
  exact le_min (by positivity) (zone2M4_nonneg hρ hc0 hc1)

private lemma zone2m6Half_nonneg {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ zone2m6Half ρ c := by
  unfold zone2m6Half
  have hpsi := psiAlg_nonneg hc0 hc1
  have hrem := zone2Rem_nonneg c
  exact le_min (by positivity) (mul_nonneg (sq_nonneg c) (zone2m4Half_nonneg hρ hc0 hc1))

private lemma half_moment_helper_pow4 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100)
    (u : (Fin n → Bool) → ℝ) (hu_nn : ∀ x, 0 ≤ u x) (hu_abs : ∀ x, u x ≤ |T ρ g x - E g|)
    (hu_le : (∀ x, u x ≤ ρ * max (-deg1Part g x) 0 + |T ρ (hiDegPart g) x|) ∨
      (∀ x, u x ≤ ρ * max (deg1Part g x) 0 + |T ρ (hiDegPart g) x|)) :
    E (fun x => u x ^ 4) ≤ zone2m4Half ρ (E g) := by
  unfold zone2m4Half
  refine le_min ?_ ?_
  · set c := E g
    set V := c * (1 - c)
    set w1 := (psiAlg c) ^ 2
    set W := W1 g
    set del := remEnergy g
    set rem := zone2Rem c
    have hrem : del = V - W := remEnergy_of_isZeroOne hg
    have hrem_c : rem = V - w1 := zone2Rem_eq (by linarith) (by linarith)
    have hW_nn : 0 ≤ W := W1_nonneg g
    have hW_le : W ≤ w1 := W1_le_psiAlg_sq (isUnitInterval_of_isZeroOne hg)
    have hw1_le_V : w1 ≤ V := psiAlg_sq_le (by linarith) (by linarith)
    have hw1_upper : w1 ≤ (24 / 25 : ℝ) * V := psiAlg_sq_le_zone2M4 (by linarith) (by linarith)
    have hrem_ge : w1 ≤ 24 * rem := by rw [hrem_c]; linarith
    set R : (Fin n → Bool) → ℝ := fun x => |T ρ (hiDegPart g) x|
    have hrho3 : 3 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
    have hR4 : E (fun x => R x ^ 4) ≤ (ρ * (3 * ρ * Real.sqrt del)) ^ 4 := by
      have h4 := E_T_hiDegPart_pow4_le hrho3 g
      have heq : (fun x => R x ^ 4) = fun x => T ρ (hiDegPart g) x ^ 4 := by
        funext x; dsimp [R]; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      have hdel_nn : 0 ≤ del := remEnergy_nonneg g
      have hrhs : (ρ * (3 * ρ * Real.sqrt del)) ^ 4 = (3 * ρ ^ 2) ^ 4 * del ^ 2 := by
        rw [show ρ * (3 * ρ * Real.sqrt del) = (3 * ρ ^ 2) * Real.sqrt del by ring,
          mul_pow, show Real.sqrt del ^ 4 = (Real.sqrt del ^ 2) ^ 2 by ring, Real.sq_sqrt hdel_nn]
      rw [heq, hrhs]; exact h4
    set MA := ρ * Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * W ^ 2))
    set MB := ρ * (3 * ρ * Real.sqrt del)
    have hL4_all : E (fun x => deg1Part g x ^ 4) ≤ 3 * W ^ 2 := (E_deg1Part_pow4_le g).2.2
    have hL4_abs : E (fun x => |deg1Part g x| ^ 4) ≤ 3 * W ^ 2 := by
      have heq : (fun x => |deg1Part g x| ^ 4) = fun x => deg1Part g x ^ 4 := by
        funext x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [heq]; exact hL4_all
    have hMA4 : MA ^ 4 = ρ ^ 4 * ((3 / 2 : ℝ) * W ^ 2) := by
      dsimp [MA]
      rw [mul_pow, show Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * W ^ 2)) ^ 4 =
          (Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * W ^ 2)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hadd4 : ∀ (A : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ A x) →
        (∀ x, u x ≤ A x + R x) → E (fun x => A x ^ 4) ≤ MA ^ 4 →
        E (fun x => u x ^ 4) ≤ (MA + MB) ^ 4 := fun A hA huAR hEA =>
      E_add_pow4_le hu_nn huAR hA (fun x => abs_nonneg _) (by positivity) (by positivity) hEA hR4
    have hu_bound : E (fun x => u x ^ 4) ≤ (MA + MB) ^ 4 := by
      rcases hu_le with hneg | hpos
      · refine hadd4 (fun x => ρ * max (-deg1Part g x) 0) (fun x => by positivity) hneg ?_
        have hfun : (fun x => (ρ * max (-deg1Part g x) 0) ^ 4) =
            fun x => ρ ^ 4 * (max (-deg1Part g x) 0 ^ 4) := by funext x; ring
        rw [hfun, E_smul, E_negPart_deg1Part_pow g 4 (by norm_num), hMA4]
        linarith [mul_le_mul_of_nonneg_left hL4_abs (by positivity : 0 ≤ ρ ^ 4 * (1 / 2 : ℝ))]
      · refine hadd4 (fun x => ρ * max (deg1Part g x) 0) (fun x => by positivity) hpos ?_
        have hfun : (fun x => (ρ * max (deg1Part g x) 0) ^ 4) =
            fun x => ρ ^ 4 * (max (deg1Part g x) 0 ^ 4) := by funext x; ring
        rw [hfun, E_smul, E_posPart_deg1Part_pow g 4 (by norm_num), hMA4]
        linarith [mul_le_mul_of_nonneg_left hL4_abs (by positivity : 0 ≤ ρ ^ 4 * (1 / 2 : ℝ))]
    have hA_sqrt : Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * W ^ 2)) =
        Real.sqrt (Real.sqrt (3 / 2)) * Real.sqrt W := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hW_nn, Real.sqrt_mul (by positivity)]
    have hA_c : Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * w1 ^ 2)) =
        Real.sqrt (Real.sqrt (3 / 2)) * Real.sqrt w1 := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (sq_nonneg _), Real.sqrt_mul (by positivity)]
    have hcrit : (3 * ρ) ^ 2 * w1 ≤ (Real.sqrt (Real.sqrt (3 / 2))) ^ 2 * (V - w1) := by
      have hr2 : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := sq_le_sq' (by linarith) hρ1
      have hsq32 : (1 : ℝ) ≤ (Real.sqrt (Real.sqrt (3 / 2))) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), Real.le_sqrt' (by norm_num)]
        norm_num
      have hrem_nn : 0 ≤ rem := zone2Rem_nonneg c
      have h1 : (3 * ρ) ^ 2 * w1 ≤ (9 / 256 : ℝ) * (24 * rem) := by
        have h9 : (3 * ρ) ^ 2 ≤ 9 * (1 / 16 : ℝ) ^ 2 := by nlinarith
        calc (3 * ρ) ^ 2 * w1 ≤ (9 * (1 / 16 : ℝ) ^ 2) * (24 * rem) :=
              mul_le_mul h9 hrem_ge (sq_nonneg _) (by positivity)
          _ = (9 / 256 : ℝ) * (24 * rem) := by ring
      have h2 : (9 / 256 : ℝ) * (24 * rem) ≤ 1 * rem := by linarith
      have h3 : 1 * rem ≤ (Real.sqrt (Real.sqrt (3 / 2))) ^ 2 * rem :=
        mul_le_mul_of_nonneg_right hsq32 hrem_nn
      rw [← hrem_c]; linarith
    have hmono_base := sqrt_linear_combo_mono (by positivity : 0 < Real.sqrt (Real.sqrt (3 / 2)))
      (by positivity : 0 ≤ 3 * ρ) hW_nn hW_le hw1_le_V hcrit
    have hbase_le : Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * W ^ 2)) + 3 * ρ * Real.sqrt del ≤
        Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * w1 ^ 2)) + 3 * ρ * Real.sqrt rem := by
      rw [hA_sqrt, hA_c, hrem, hrem_c]
      exact hmono_base
    have hM_le : MA + MB ≤ ρ * (Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * w1 ^ 2)) + 3 * ρ * Real.sqrt rem) := by
      dsimp [MA, MB]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hbase_le hρ0.le
    calc E (fun x => u x ^ 4) ≤ (MA + MB) ^ 4 := hu_bound
      _ ≤ (ρ * (Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * w1 ^ 2)) + 3 * ρ * Real.sqrt rem)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hM_le 4
      _ = ρ ^ 4 * (Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * w1 ^ 2)) + 3 * ρ * Real.sqrt rem) ^ 4 := by ring
  · have hmono : E (fun x => u x ^ 4) ≤ E (fun x => (T ρ g x - E g) ^ 4) := by
      refine E_mono fun x => ?_
      have heq : (T ρ g x - E g) ^ 4 = |T ρ g x - E g| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [heq]
      exact pow_le_pow_left₀ (hu_nn x) (hu_abs x) 4
    exact le_trans hmono (E_Z_pow4_le_zone2M4 hρ0 hρ1 hg hc0 (by linarith))

private lemma half_moment_helper_pow3 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100)
    (u : (Fin n → Bool) → ℝ) (hu_nn : ∀ x, 0 ≤ u x) (hu_abs : ∀ x, u x ≤ |T ρ g x - E g|)
    (hu_le : (∀ x, u x ≤ ρ * max (-deg1Part g x) 0 + |T ρ (hiDegPart g) x|) ∨
      (∀ x, u x ≤ ρ * max (deg1Part g x) 0 + |T ρ (hiDegPart g) x|)) :
    E (fun x => u x ^ 3) ≤ zone2m3Half ρ (E g) := by
  unfold zone2m3Half
  refine le_min ?_ ?_
  · set c := E g
    set V := c * (1 - c)
    set w1 := (psiAlg c) ^ 2
    set W := W1 g
    set del := remEnergy g
    set rem := zone2Rem c
    have hrem : del = V - W := remEnergy_of_isZeroOne hg
    have hrem_c : rem = V - w1 := zone2Rem_eq (by linarith) (by linarith)
    have hW_nn : 0 ≤ W := W1_nonneg g
    have hW_le : W ≤ w1 := W1_le_psiAlg_sq (isUnitInterval_of_isZeroOne hg)
    have hw1_le_V : w1 ≤ V := psiAlg_sq_le (by linarith) (by linarith)
    have hw1_upper : w1 ≤ (24 / 25 : ℝ) * V := psiAlg_sq_le_zone2M4 (by linarith) (by linarith)
    have hrem_ge : w1 ≤ 24 * rem := by rw [hrem_c]; linarith
    set R : (Fin n → Bool) → ℝ := fun x => |T ρ (hiDegPart g) x|
    have hrho2 : 2 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
    have hR3 : E (fun x => R x ^ 3) ≤ (ρ * (2 * ρ * Real.sqrt del)) ^ 3 := by
      have h3 := E_T_hiDegPart_abs_pow3_le hrho2 g
      simpa [R, del, show ρ * (2 * ρ * Real.sqrt (remEnergy g)) = 2 * ρ ^ 2 * Real.sqrt (remEnergy g) by ring] using h3
    have hL3 : E (fun x => |deg1Part g x| ^ 3) ≤ Real.sqrt 3 * W * Real.sqrt W := by
      have hcs : E (fun x => |deg1Part g x| ^ 3) ^ 2 ≤
          E (fun x => deg1Part g x ^ 2) * E (fun x => deg1Part g x ^ 4) := by
        have h := E_mul_sq_le (fun x => |deg1Part g x|) (fun x => deg1Part g x ^ 2)
        have h1 : (fun x => |deg1Part g x| * deg1Part g x ^ 2) = fun x => |deg1Part g x| ^ 3 := by
          funext x; rw [show deg1Part g x ^ 2 = |deg1Part g x| ^ 2 by rw [sq_abs]]; ring
        have h2 : (fun x => |deg1Part g x| ^ 2) = fun x => deg1Part g x ^ 2 := by funext x; rw [sq_abs]
        have h3 : (fun x => (deg1Part g x ^ 2) ^ 2) = fun x => deg1Part g x ^ 4 := by funext x; ring
        rwa [h1, h2, h3] at h
      have hL2 : E (fun x => deg1Part g x ^ 2) = W := E_deg1Part_sq g
      have hL4 : E (fun x => deg1Part g x ^ 4) ≤ 3 * W ^ 2 := (E_deg1Part_pow4_le g).2.2
      have hnn3 : 0 ≤ E (fun x => |deg1Part g x| ^ 3) := E_nonneg_of_nonneg fun _ => by positivity
      apply le_of_pow_le_pow (k := 2) (by norm_num) hnn3 (by positivity)
      have hrhs : (Real.sqrt 3 * W * Real.sqrt W) ^ 2 = 3 * W ^ 3 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hW_nn]; ring
      rw [hrhs]
      calc E (fun x => |deg1Part g x| ^ 3) ^ 2
          ≤ W * E (fun x => deg1Part g x ^ 4) := by rwa [hL2] at hcs
        _ ≤ W * (3 * W ^ 2) := mul_le_mul_of_nonneg_left hL4 hW_nn
        _ = 3 * W ^ 3 := by ring
    have hconst3 : Real.sqrt 3 / 2 ≤ (9532 / 10000 : ℝ) ^ 3 := by
      apply le_of_pow_le_pow (k := 2) (by norm_num) (by positivity) (by positivity)
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    set MA := ρ * ((9532 / 10000 : ℝ) * Real.sqrt W)
    set MB := ρ * (2 * ρ * Real.sqrt del)
    have hL3_half : (1 / 2 : ℝ) * E (fun x => |deg1Part g x| ^ 3) ≤
        ((9532 / 10000 : ℝ) * Real.sqrt W) ^ 3 := by
      have hW3 : W * Real.sqrt W = Real.sqrt W ^ 3 := by
        rw [pow_succ, Real.sq_sqrt hW_nn]
      calc (1 / 2 : ℝ) * E (fun x => |deg1Part g x| ^ 3)
          ≤ (1 / 2 : ℝ) * (Real.sqrt 3 * W * Real.sqrt W) :=
            mul_le_mul_of_nonneg_left hL3 (by norm_num)
        _ = (Real.sqrt 3 / 2) * Real.sqrt W ^ 3 := by rw [mul_assoc (Real.sqrt 3), hW3]; ring
        _ ≤ (9532 / 10000 : ℝ) ^ 3 * Real.sqrt W ^ 3 :=
            mul_le_mul_of_nonneg_right hconst3 (pow_nonneg (Real.sqrt_nonneg _) 3)
        _ = ((9532 / 10000 : ℝ) * Real.sqrt W) ^ 3 := by ring
    have hadd3 : ∀ (A : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ A x) →
        (∀ x, u x ≤ A x + R x) → E (fun x => A x ^ 3) ≤ MA ^ 3 →
        E (fun x => u x ^ 3) ≤ (MA + MB) ^ 3 := fun A hA huAR hEA =>
      E_add_pow3_le hu_nn huAR hA (fun x => abs_nonneg _) (by positivity) (by positivity) hEA hR3
    have hu_bound : E (fun x => u x ^ 3) ≤ (MA + MB) ^ 3 := by
      rcases hu_le with hneg | hpos
      · refine hadd3 (fun x => ρ * max (-deg1Part g x) 0) (fun x => by positivity) hneg ?_
        have hfun : (fun x => (ρ * max (-deg1Part g x) 0) ^ 3) =
            fun x => ρ ^ 3 * (max (-deg1Part g x) 0 ^ 3) := by funext x; ring
        rw [hfun, E_smul, E_negPart_deg1Part_pow g 3 (by norm_num)]
        calc ρ ^ 3 * ((1 / 2 : ℝ) * E (fun x => |deg1Part g x| ^ 3))
            ≤ ρ ^ 3 * ((9532 / 10000 : ℝ) * Real.sqrt W) ^ 3 :=
              mul_le_mul_of_nonneg_left hL3_half (by positivity)
          _ = MA ^ 3 := by dsimp [MA]; ring
      · refine hadd3 (fun x => ρ * max (deg1Part g x) 0) (fun x => by positivity) hpos ?_
        have hfun : (fun x => (ρ * max (deg1Part g x) 0) ^ 3) =
            fun x => ρ ^ 3 * (max (deg1Part g x) 0 ^ 3) := by funext x; ring
        rw [hfun, E_smul, E_posPart_deg1Part_pow g 3 (by norm_num)]
        calc ρ ^ 3 * ((1 / 2 : ℝ) * E (fun x => |deg1Part g x| ^ 3))
            ≤ ρ ^ 3 * ((9532 / 10000 : ℝ) * Real.sqrt W) ^ 3 :=
              mul_le_mul_of_nonneg_left hL3_half (by positivity)
          _ = MA ^ 3 := by dsimp [MA]; ring
    have hcrit : (2 * ρ) ^ 2 * w1 ≤ (9532 / 10000 : ℝ) ^ 2 * (V - w1) := by
      have hr2 : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := sq_le_sq' (by linarith) hρ1
      have hrem_nn : 0 ≤ rem := zone2Rem_nonneg c
      have h1 : (2 * ρ) ^ 2 * w1 ≤ (4 / 256 : ℝ) * (24 * rem) := by
        have h4 : (2 * ρ) ^ 2 ≤ 4 * (1 / 16 : ℝ) ^ 2 := by nlinarith
        calc (2 * ρ) ^ 2 * w1 ≤ (4 * (1 / 16 : ℝ) ^ 2) * (24 * rem) :=
              mul_le_mul h4 hrem_ge (sq_nonneg _) (by positivity)
          _ = (4 / 256 : ℝ) * (24 * rem) := by ring
      rw [← hrem_c]; linarith
    have hmono_base := sqrt_linear_combo_mono (by norm_num : (0 : ℝ) < 9532 / 10000)
      (by positivity : 0 ≤ 2 * ρ) hW_nn hW_le hw1_le_V hcrit
    have hbase_le : (9532 / 10000 : ℝ) * Real.sqrt W + 2 * ρ * Real.sqrt del ≤
        (9532 / 10000 : ℝ) * psiAlg c + 2 * ρ * Real.sqrt rem := by
      have hpsi_sq : Real.sqrt w1 = psiAlg c := Real.sqrt_sq (psiAlg_nonneg (by linarith) (by linarith))
      rw [hrem, hrem_c]
      simpa [hpsi_sq] using hmono_base
    have hM_le : MA + MB ≤ ρ * ((9532 / 10000 : ℝ) * psiAlg c + 2 * ρ * Real.sqrt rem) := by
      dsimp [MA, MB]; rw [← mul_add]; exact mul_le_mul_of_nonneg_left hbase_le hρ0.le
    calc E (fun x => u x ^ 3) ≤ (MA + MB) ^ 3 := hu_bound
      _ ≤ (ρ * ((9532 / 10000 : ℝ) * psiAlg c + 2 * ρ * Real.sqrt rem)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hM_le 3
      _ = ρ ^ 3 * ((9532 / 10000 : ℝ) * psiAlg c + 2 * ρ * Real.sqrt rem) ^ 3 := by ring
  · have hmono : E (fun x => u x ^ 3) ≤ E (fun x => |T ρ g x - E g| ^ 3) :=
      E_mono fun x => pow_le_pow_left₀ (hu_nn x) (hu_abs x) 3
    exact le_trans hmono (E_abs_Z_cube_le_zone2M3 hρ0 hρ1 hg hc0 (by linarith))

private lemma half_moment_helper_pow6_base {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (_hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100)
    (u : (Fin n → Bool) → ℝ) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_le : (∀ x, u x ≤ ρ * max (-deg1Part g x) 0 + |T ρ (hiDegPart g) x|) ∨
      (∀ x, u x ≤ ρ * max (deg1Part g x) 0 + |T ρ (hiDegPart g) x|)) :
    E (fun x => u x ^ 6) ≤ ρ ^ 6 * ((7 / 5 : ℝ) * psiAlg (E g) + 5 * ρ * Real.sqrt (zone2Rem (E g))) ^ 6 := by
  set c := E g
  set V := c * (1 - c)
  set w1 := (psiAlg c) ^ 2
  set W := W1 g
  set del := remEnergy g
  set rem := zone2Rem c
  have hrem : del = V - W := remEnergy_of_isZeroOne hg
  have hrem_c : rem = V - w1 := zone2Rem_eq (by linarith) (by linarith)
  have hW_nn : 0 ≤ W := W1_nonneg g
  have hW_le : W ≤ w1 := W1_le_psiAlg_sq (isUnitInterval_of_isZeroOne hg)
  have hw1_le_V : w1 ≤ V := psiAlg_sq_le (by linarith) (by linarith)
  have hw1_upper : w1 ≤ (17 / 20 : ℝ) * V := psiAlg_sq_le_zone2a (by linarith) hc1
  have hrem_ge : 3 * w1 ≤ 17 * rem := by rw [hrem_c]; linarith
  set R : (Fin n → Bool) → ℝ := fun x => |T ρ (hiDegPart g) x|
  have hrho5 : 5 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hR6 : E (fun x => R x ^ 6) ≤ (ρ * (5 * ρ * Real.sqrt del)) ^ 6 := by
    have h6 := E_T_hiDegPart_pow6_le hrho5 g
    have heq : (fun x => R x ^ 6) = fun x => T ρ (hiDegPart g) x ^ 6 := by
      funext x; dsimp [R]; rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
    have hdel_nn : 0 ≤ del := remEnergy_nonneg g
    have hrhs : (ρ * (5 * ρ * Real.sqrt del)) ^ 6 = (5 * ρ ^ 2) ^ 6 * del ^ 3 := by
      rw [show ρ * (5 * ρ * Real.sqrt del) = (5 * ρ ^ 2) * Real.sqrt del by ring,
        mul_pow, show Real.sqrt del ^ 6 = (Real.sqrt del ^ 2) ^ 3 by ring, Real.sq_sqrt hdel_nn]
    rw [heq, hrhs]; exact h6
  have hL6_all : E (fun x => deg1Part g x ^ 6) ≤ 15 * W ^ 3 := by
    have h6 := (E_deg1Part_pow6_le g).1
    have ha2_le_W : maxFc1 g ^ 2 ≤ W := by
      by_cases hn : 0 < n
      · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        obtain ⟨i₀, hi₀⟩ := exists_eq_maxFc1 g
        rw [show maxFc1 g ^ 2 = fc g {i₀} ^ 2 by rw [hi₀, sq_abs]]
        exact Finset.single_le_sum (f := fun j => fc g {j} ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i₀)
      · have hn0 : n = 0 := by omega
        subst hn0; simp [maxFc1, W, W1]
    have ha4_nn : 0 ≤ maxFc1 g ^ 4 := by positivity
    have h15 : 15 * W ^ 3 - 30 * W * maxFc1 g ^ 4 + 16 * maxFc1 g ^ 6 ≤ 15 * W ^ 3 := by
      have : 16 * maxFc1 g ^ 6 = 16 * maxFc1 g ^ 2 * maxFc1 g ^ 4 := by ring
      nlinarith
    exact le_trans h6 h15
  have hL6_abs : E (fun x => |deg1Part g x| ^ 6) ≤ 15 * W ^ 3 := by
    have heq : (fun x => |deg1Part g x| ^ 6) = fun x => deg1Part g x ^ 6 := by
      funext x; rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
    rw [heq]; exact hL6_all
  set MA := ρ * ((7 / 5 : ℝ) * Real.sqrt W)
  set MB := ρ * (5 * ρ * Real.sqrt del)
  have hL6_half : (1 / 2 : ℝ) * E (fun x => |deg1Part g x| ^ 6) ≤
      ((7 / 5 : ℝ) * Real.sqrt W) ^ 6 := by
    have hW3 : W ^ 3 = Real.sqrt W ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt hW_nn]
    have hcoeff : (15 / 2 : ℝ) ≤ (7 / 5 : ℝ) ^ 6 := by norm_num
    calc (1 / 2 : ℝ) * E (fun x => |deg1Part g x| ^ 6)
        ≤ (1 / 2 : ℝ) * (15 * W ^ 3) := mul_le_mul_of_nonneg_left hL6_abs (by norm_num)
      _ = (15 / 2 : ℝ) * Real.sqrt W ^ 6 := by rw [hW3]; ring
      _ ≤ (7 / 5 : ℝ) ^ 6 * Real.sqrt W ^ 6 :=
          mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (Real.sqrt_nonneg _) 6)
      _ = ((7 / 5 : ℝ) * Real.sqrt W) ^ 6 := by ring
  have hadd6 : ∀ (A : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ A x) →
      (∀ x, u x ≤ A x + R x) → E (fun x => A x ^ 6) ≤ MA ^ 6 →
      E (fun x => u x ^ 6) ≤ (MA + MB) ^ 6 := fun A hA huAR hEA =>
    E_add_pow6_le hu_nn huAR hA (fun x => abs_nonneg _) (by positivity) (by positivity) hEA hR6
  have hu_bound : E (fun x => u x ^ 6) ≤ (MA + MB) ^ 6 := by
    rcases hu_le with hneg | hpos
    · refine hadd6 (fun x => ρ * max (-deg1Part g x) 0) (fun x => by positivity) hneg ?_
      have hfun : (fun x => (ρ * max (-deg1Part g x) 0) ^ 6) =
          fun x => ρ ^ 6 * (max (-deg1Part g x) 0 ^ 6) := by funext x; ring
      rw [hfun, E_smul, E_negPart_deg1Part_pow g 6 (by norm_num)]
      calc ρ ^ 6 * ((1 / 2 : ℝ) * E (fun x => |deg1Part g x| ^ 6))
          ≤ ρ ^ 6 * ((7 / 5 : ℝ) * Real.sqrt W) ^ 6 :=
            mul_le_mul_of_nonneg_left hL6_half (by positivity)
        _ = MA ^ 6 := by dsimp [MA]; ring
    · refine hadd6 (fun x => ρ * max (deg1Part g x) 0) (fun x => by positivity) hpos ?_
      have hfun : (fun x => (ρ * max (deg1Part g x) 0) ^ 6) =
          fun x => ρ ^ 6 * (max (deg1Part g x) 0 ^ 6) := by funext x; ring
      rw [hfun, E_smul, E_posPart_deg1Part_pow g 6 (by norm_num)]
      calc ρ ^ 6 * ((1 / 2 : ℝ) * E (fun x => |deg1Part g x| ^ 6))
          ≤ ρ ^ 6 * ((7 / 5 : ℝ) * Real.sqrt W) ^ 6 :=
            mul_le_mul_of_nonneg_left hL6_half (by positivity)
        _ = MA ^ 6 := by dsimp [MA]; ring
  have hcrit : (5 * ρ) ^ 2 * w1 ≤ (7 / 5 : ℝ) ^ 2 * (V - w1) := by
    have hr2 : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := sq_le_sq' (by linarith) hρ1
    have hrem_nn : 0 ≤ rem := zone2Rem_nonneg c
    have h1 : (5 * ρ) ^ 2 * (3 * w1) ≤ (25 / 256 : ℝ) * (17 * rem) := by
      have h25 : (5 * ρ) ^ 2 ≤ 25 * (1 / 16 : ℝ) ^ 2 := by nlinarith
      calc (5 * ρ) ^ 2 * (3 * w1) ≤ (25 * (1 / 16 : ℝ) ^ 2) * (17 * rem) :=
            mul_le_mul h25 hrem_ge (by positivity) (by positivity)
        _ = (25 / 256 : ℝ) * (17 * rem) := by ring
    rw [← hrem_c]; linarith
  have hmono_base := sqrt_linear_combo_mono (by norm_num : (0 : ℝ) < 7 / 5)
    (by positivity : 0 ≤ 5 * ρ) hW_nn hW_le hw1_le_V hcrit
  have hbase_le : (7 / 5 : ℝ) * Real.sqrt W + 5 * ρ * Real.sqrt del ≤
      (7 / 5 : ℝ) * psiAlg c + 5 * ρ * Real.sqrt rem := by
    have hpsi_sq : Real.sqrt w1 = psiAlg c := Real.sqrt_sq (psiAlg_nonneg (by linarith) (by linarith))
    rw [hrem, hrem_c]
    simpa [hpsi_sq] using hmono_base
  have hM_le : MA + MB ≤ ρ * ((7 / 5 : ℝ) * psiAlg c + 5 * ρ * Real.sqrt rem) := by
    dsimp [MA, MB]; rw [← mul_add]; exact mul_le_mul_of_nonneg_left hbase_le hρ0.le
  calc E (fun x => u x ^ 6) ≤ (MA + MB) ^ 6 := hu_bound
    _ ≤ (ρ * ((7 / 5 : ℝ) * psiAlg c + 5 * ρ * Real.sqrt rem)) ^ 6 :=
        pow_le_pow_left₀ (by positivity) hM_le 6
    _ = ρ ^ 6 * ((7 / 5 : ℝ) * psiAlg c + 5 * ρ * Real.sqrt rem) ^ 6 := by ring

private lemma zone2m6Half_first_le_second {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hc0 : 533 / 10000 ≤ c) (hc1 : c ≤ 35 / 100) :
    let rem := zone2Rem c
    let m6Base := (7 / 5 : ℝ) * psiAlg c + 5 * ρ * Real.sqrt rem
    ρ ^ 6 * m6Base ^ 6 ≤ c ^ 2 * zone2m4Half ρ c := by
  intro rem m6Base
  set w1 := (psiAlg c) ^ 2
  set m4Base := Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * w1 ^ 2)) + 3 * ρ * Real.sqrt rem
  have hpsi_nn : 0 ≤ psiAlg c := psiAlg_nonneg (by linarith) (by linarith)
  have hrem_nn : 0 ≤ rem := zone2Rem_nonneg c
  have hrem_eq : rem = c * (1 - c) - w1 := zone2Rem_eq (by linarith) (by linarith)
  have hw1_lb : (1 / 4 : ℝ) * (c * (1 - c)) ≤ w1 := quarter_var_le_psiAlg_sq hc0 (by linarith)
  have hpsi_ub : psiAlg c ≤ (7 / 10 : ℝ) * (2 * c) ^ ((3 : ℝ) / 4) := by
    have hle1 : psiAlg c ≤ psiAlg1 c := min_le_left _ _
    have h1 : psiAlg1 c = (1 / 2 : ℝ) * f1Real (2 * c) := by
      unfold psiAlg1; rw [min_eq_left (by linarith)]
    have h2 : f1Real (2 * c) ≤ (7 / 5 : ℝ) * (2 * c) ^ ((3 : ℝ) / 4) := f1Real_le_upper (by linarith)
    linarith
  unfold zone2m4Half
  dsimp only
  change ρ ^ 6 * m6Base ^ 6 ≤ c ^ 2 * min (ρ ^ 4 * m4Base ^ 4) (zone2M4 ρ c)
  rcases min_cases (ρ ^ 4 * m4Base ^ 4) (zone2M4 ρ c) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]
    have hm4_eq : Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * w1 ^ 2)) =
        Real.sqrt (Real.sqrt (3 / 2)) * psiAlg c := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (sq_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hpsi_nn]
    have hk_lb : (7 / 5 : ℝ) ≤ (5 / 3 : ℝ) * Real.sqrt (Real.sqrt (3 / 2)) := by
      have h1 : (21 / 25 : ℝ) ≤ Real.sqrt (Real.sqrt (3 / 2)) := by
        apply le_of_pow_le_pow (k := 4) (by norm_num) (by norm_num) (by positivity)
        rw [show (Real.sqrt (Real.sqrt (3 / 2))) ^ 4 = ((Real.sqrt (Real.sqrt (3 / 2))) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    have hm6_le_m4 : m6Base ≤ (5 / 3 : ℝ) * m4Base := by
      dsimp [m6Base, m4Base]
      rw [hm4_eq]
      have h1 : (7 / 5 : ℝ) * psiAlg c ≤ (5 / 3 : ℝ) * Real.sqrt (Real.sqrt (3 / 2)) * psiAlg c :=
        mul_le_mul_of_nonneg_right hk_lb hpsi_nn
      linarith
    have hk_ub : Real.sqrt (Real.sqrt (3 / 2)) ≤ 1107 / 1000 := by
      apply le_of_pow_le_pow (k := 4) (by norm_num) (by positivity) (by norm_num)
      rw [show (Real.sqrt (Real.sqrt (3 / 2))) ^ 4 = ((Real.sqrt (Real.sqrt (3 / 2))) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
      norm_num
    set s := c ^ ((1 : ℝ) / 4)
    have hs0 : 0 ≤ s := Real.rpow_nonneg (by linarith) _
    have hs4 : s ^ 4 = c := by
      dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hs_lo : 4804 / 10000 ≤ s := by
      by_contra hlt; push Not at hlt
      have : s ^ 4 < (4804 / 10000 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hs0 (by norm_num)
      linarith
    have h2c34 : (2 * c) ^ ((3 : ℝ) / 4) ≤ (1682 / 1000 : ℝ) * s ^ 3 := by
      have h2_34 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 1682 / 1000 := by
        apply le_of_pow_le_pow (k := 4) (by norm_num) (by positivity) (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show ((3 : ℝ) / 4) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      have hcs3 : c ^ ((3 : ℝ) / 4) = s ^ 3 := by
        dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rw [Real.mul_rpow (by norm_num) (by linarith), hcs3]
      exact mul_le_mul_of_nonneg_right h2_34 (pow_nonneg hs0 3)
    have hrem_ub : rem ≤ (3 / 4 : ℝ) * s ^ 4 := by
      have h1 : rem ≤ (3 / 4 : ℝ) * (c * (1 - c)) := by rw [hrem_eq]; linarith
      have h2 : c * (1 - c) ≤ c := by nlinarith
      rw [hs4]; linarith
    have hsqrt_rem : Real.sqrt rem ≤ (867 / 1000 : ℝ) * s ^ 2 := by
      apply le_of_pow_le_pow (k := 2) (by norm_num) (Real.sqrt_nonneg _) (by positivity)
      rw [Real.sq_sqrt hrem_nn, mul_pow]
      have hconst : (3 / 4 : ℝ) ≤ (867 / 1000 : ℝ) ^ 2 := by norm_num
      calc rem ≤ (3 / 4 : ℝ) * s ^ 4 := hrem_ub
        _ ≤ (867 / 1000 : ℝ) ^ 2 * (s ^ 2) ^ 2 := by
            rw [show (s ^ 2) ^ 2 = s ^ 4 by ring]
            exact mul_le_mul_of_nonneg_right hconst (pow_nonneg hs0 4)
    have hm4_ub : m4Base ≤ (1107 / 1000 : ℝ) * ((7 / 10 : ℝ) * ((1682 / 1000 : ℝ) * s ^ 3)) +
        3 * (1 / 16 : ℝ) * ((867 / 1000 : ℝ) * s ^ 2) := by
      dsimp [m4Base]
      rw [hm4_eq]
      have h1 : Real.sqrt (Real.sqrt (3 / 2)) * psiAlg c ≤
          (1107 / 1000 : ℝ) * ((7 / 10 : ℝ) * ((1682 / 1000 : ℝ) * s ^ 3)) :=
        mul_le_mul hk_ub (le_trans hpsi_ub (mul_le_mul_of_nonneg_left h2c34 (by norm_num)))
          hpsi_nn (by norm_num)
      have h2 : 3 * ρ * Real.sqrt rem ≤ 3 * (1 / 16 : ℝ) * ((867 / 1000 : ℝ) * s ^ 2) :=
        mul_le_mul (by linarith) hsqrt_rem (Real.sqrt_nonneg _) (by norm_num)
      linarith
    set L : ℝ := (5 / 3 : ℝ) ^ 3 * (1 / 16 : ℝ) * ((1107 / 1000 : ℝ) * (7 / 10 : ℝ) * (1682 / 1000 : ℝ))
    set C : ℝ := (5 / 3 : ℝ) ^ 3 * (1 / 16 : ℝ) * (3 * (1 / 16 : ℝ) * (867 / 1000 : ℝ))
    have hquad : L * s + C ≤ s ^ 2 := by
      have hfac : s ^ 2 - (L * s + C) =
          (s - 4804 / 10000) * (s + 4804 / 10000 - L) +
            ((4804 / 10000 : ℝ) ^ 2 - L * (4804 / 10000) - C) := by ring
      have h1 : 0 ≤ s - 4804 / 10000 := sub_nonneg.mpr hs_lo
      have h2 : 0 ≤ s + 4804 / 10000 - L := by dsimp [L]; linarith
      have h3 : 0 ≤ (4804 / 10000 : ℝ) ^ 2 - L * (4804 / 10000) - C := by dsimp [L, C]; norm_num
      have hge : 0 ≤ s ^ 2 - (L * s + C) := by
        rw [hfac]; exact add_nonneg (mul_nonneg h1 h2) h3
      exact sub_nonneg.mp hge
    have hlin : (5 / 3 : ℝ) ^ 3 * ρ * m4Base ≤ c := by
      have hm4_nn : 0 ≤ m4Base := by dsimp [m4Base]; positivity
      calc (5 / 3 : ℝ) ^ 3 * ρ * m4Base
          ≤ (5 / 3 : ℝ) ^ 3 * (1 / 16 : ℝ) *
              ((1107 / 1000 : ℝ) * ((7 / 10 : ℝ) * ((1682 / 1000 : ℝ) * s ^ 3)) +
                3 * (1 / 16 : ℝ) * ((867 / 1000 : ℝ) * s ^ 2)) :=
            mul_le_mul (by linarith) hm4_ub hm4_nn (by positivity)
        _ = s ^ 2 * (L * s + C) := by dsimp [L, C]; ring
        _ ≤ s ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left hquad (sq_nonneg s)
        _ = c := by rw [← hs4]; ring
    have hm6_nn : 0 ≤ m6Base := by dsimp [m6Base]; positivity
    calc ρ ^ 6 * m6Base ^ 6
        ≤ ρ ^ 6 * ((5 / 3 : ℝ) * m4Base) ^ 6 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm6_nn hm6_le_m4 6) (by positivity)
      _ = ((5 / 3 : ℝ) ^ 3 * ρ * m4Base) ^ 2 * (ρ ^ 4 * m4Base ^ 4) := by ring
      _ ≤ c ^ 2 * (ρ ^ 4 * m4Base ^ 4) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlin 2) (by positivity)
  · rw [hmin]
    have hrem_3w : rem ≤ 3 * w1 := by rw [hrem_eq]; linarith
    have hsqrt_rem : Real.sqrt rem ≤ (1733 / 1000 : ℝ) * psiAlg c := by
      apply le_of_pow_le_pow (k := 2) (by norm_num) (Real.sqrt_nonneg _) (by positivity)
      rw [Real.sq_sqrt hrem_nn, mul_pow]
      have hconst : (3 : ℝ) ≤ (1733 / 1000 : ℝ) ^ 2 := by norm_num
      calc rem ≤ 3 * w1 := hrem_3w
        _ ≤ (1733 / 1000 : ℝ) ^ 2 * psiAlg c ^ 2 :=
            mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
    have hm6_2psi : m6Base ≤ 2 * psiAlg c := by
      dsimp [m6Base]
      have h1 : 5 * ρ * Real.sqrt rem ≤ 5 * (1 / 16 : ℝ) * ((1733 / 1000 : ℝ) * psiAlg c) :=
        mul_le_mul (by linarith) hsqrt_rem (Real.sqrt_nonneg _) (by norm_num)
      linarith
    have hm6_nn : 0 ≤ m6Base := by dsimp [m6Base]; positivity
    have h2c_sq : (2 * c) ^ ((3 : ℝ) / 2) ≤ 3 * c * Real.sqrt c := by
      have h2_32 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
        apply le_of_pow_le_pow (k := 2) (by norm_num) (by positivity) (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      have hc32 : c ^ ((3 : ℝ) / 2) = c * Real.sqrt c := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
          Real.rpow_one, Real.sqrt_eq_rpow]
      rw [Real.mul_rpow (by norm_num) (by linarith), hc32]
      have := mul_le_mul_of_nonneg_right h2_32 (mul_nonneg (by linarith : 0 ≤ c) (Real.sqrt_nonneg c))
      linarith
    have hw1_ub : w1 ≤ (147 / 100 : ℝ) * c * Real.sqrt c := by
      have hsq : w1 ≤ ((7 / 10 : ℝ) * (2 * c) ^ ((3 : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ hpsi_nn hpsi_ub 2
      have hrp : ((2 * c) ^ ((3 : ℝ) / 4)) ^ 2 = (2 * c) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rw [mul_pow, hrp] at hsq
      linarith [h2c_sq]
    have hcoeff_c : 64 * ρ ^ 2 * w1 ≤ 3 * c ^ 2 := by
      have hr2 : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := sq_le_sq' (by linarith) hρ1
      have hc_sqrt : (147 : ℝ) * Real.sqrt c ≤ 1200 * c := by
        apply le_of_pow_le_pow (k := 2) (by norm_num) (by positivity) (by positivity)
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        nlinarith [show (0 : ℝ) ≤ c by linarith]
      calc 64 * ρ ^ 2 * w1
          ≤ 64 * (1 / 16 : ℝ) ^ 2 * ((147 / 100 : ℝ) * c * Real.sqrt c) :=
            mul_le_mul (by linarith) hw1_ub (sq_nonneg _) (by positivity)
        _ = (147 / 400 : ℝ) * c * Real.sqrt c := by ring
        _ ≤ (3 : ℝ) * c ^ 2 := by nlinarith [show (0 : ℝ) ≤ c by linarith]
    have hM4_lb : ρ ^ 4 * (3 * w1 ^ 2) ≤ zone2M4 ρ c := by
      unfold zone2M4
      dsimp only
      have : 0 ≤ 4 * ρ ^ 2 * Real.sqrt (6 * w1 ^ 3 * rem) +
          6 * (Real.sqrt (Real.sqrt 3) * psiAlg c) ^ 2 * (3 * ρ * Real.sqrt rem) ^ 2 +
          4 * (Real.sqrt (Real.sqrt 3) * psiAlg c) * (3 * ρ * Real.sqrt rem) ^ 3 +
          (3 * ρ * Real.sqrt rem) ^ 4 := by positivity
      linarith [mul_le_mul_of_nonneg_left (show 3 * w1 ^ 2 ≤ 3 * w1 ^ 2 +
          4 * ρ ^ 2 * Real.sqrt (6 * w1 ^ 3 * rem) +
          6 * (Real.sqrt (Real.sqrt 3) * psiAlg c) ^ 2 * (3 * ρ * Real.sqrt rem) ^ 2 +
          4 * (Real.sqrt (Real.sqrt 3) * psiAlg c) * (3 * ρ * Real.sqrt rem) ^ 3 +
          (3 * ρ * Real.sqrt rem) ^ 4 by linarith) (pow_nonneg hρ0.le 4)]
    calc ρ ^ 6 * m6Base ^ 6
        ≤ ρ ^ 6 * (2 * psiAlg c) ^ 6 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm6_nn hm6_2psi 6) (by positivity)
      _ = (64 * ρ ^ 2 * w1) * (ρ ^ 4 * w1 ^ 2) := by dsimp [w1]; ring
      _ ≤ (3 * c ^ 2) * (ρ ^ 4 * w1 ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff_c (by positivity)
      _ = c ^ 2 * (ρ ^ 4 * (3 * w1 ^ 2)) := by ring
      _ ≤ c ^ 2 * zone2M4 ρ c := mul_le_mul_of_nonneg_left hM4_lb (sq_nonneg c)

private lemma half_moment_helper_pow6 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100)
    (u : (Fin n → Bool) → ℝ) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_le : (∀ x, u x ≤ ρ * max (-deg1Part g x) 0 + |T ρ (hiDegPart g) x|) ∨
      (∀ x, u x ≤ ρ * max (deg1Part g x) 0 + |T ρ (hiDegPart g) x|)) :
    E (fun x => u x ^ 6) ≤ zone2m6Half ρ (E g) := by
  have h1 := half_moment_helper_pow6_base hρ0 hρ1 hg hc0 hc1 u hu_nn hu_le
  have h2 := zone2m6Half_first_le_second hρ0 hρ1 hc0 hc1
  unfold zone2m6Half
  exact le_min h1 (le_trans h1 h2)

private lemma half_moment_helper_pow5 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100)
    (u : (Fin n → Bool) → ℝ) (hu_nn : ∀ x, 0 ≤ u x) (hu_abs : ∀ x, u x ≤ |T ρ g x - E g|)
    (hu_le : (∀ x, u x ≤ ρ * max (-deg1Part g x) 0 + |T ρ (hiDegPart g) x|) ∨
      (∀ x, u x ≤ ρ * max (deg1Part g x) 0 + |T ρ (hiDegPart g) x|)) :
    E (fun x => u x ^ 5) ≤ zone2m5Half ρ (E g) := by
  have h4 := half_moment_helper_pow4 hρ0 hρ1 hg hc0 hc1 u hu_nn hu_abs hu_le
  have h6 := half_moment_helper_pow6 hρ0 hρ1 hg hc0 hc1 u hu_nn hu_le
  have hcs : E (fun x => u x ^ 5) ^ 2 ≤ E (fun x => u x ^ 4) * E (fun x => u x ^ 6) := by
    have h := E_mul_sq_le (fun x => u x ^ 2) (fun x => u x ^ 3)
    have h1 : (fun x => u x ^ 2 * u x ^ 3) = fun x => u x ^ 5 := by funext x; ring
    have h2 : (fun x => (u x ^ 2) ^ 2) = fun x => u x ^ 4 := by funext x; ring
    have h3 : (fun x => (u x ^ 3) ^ 2) = fun x => u x ^ 6 := by funext x; ring
    rwa [h1, h2, h3] at h
  have hnn5 : 0 ≤ E (fun x => u x ^ 5) := E_nonneg_of_nonneg fun x => pow_nonneg (hu_nn x) 5
  have hm4_nn : 0 ≤ zone2m4Half ρ (E g) := zone2m4Half_nonneg hρ0.le (by linarith) (by linarith)
  have hm6_nn : 0 ≤ zone2m6Half ρ (E g) := zone2m6Half_nonneg hρ0.le (by linarith) (by linarith)
  have hm5_nn : 0 ≤ zone2m5Half ρ (E g) := Real.sqrt_nonneg _
  apply le_of_pow_le_pow (k := 2) (by norm_num) hnn5 hm5_nn
  unfold zone2m5Half
  rw [Real.sq_sqrt (mul_nonneg hm4_nn hm6_nn)]
  exact le_trans hcs (mul_le_mul h4 h6 (E_nonneg_of_nonneg fun x => pow_nonneg (hu_nn x) 6) hm4_nn)

private lemma Zn_le_decomp {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    max (-(T ρ g x - E g)) 0 ≤ ρ * max (-deg1Part g x) 0 + |T ρ (hiDegPart g) x| := by
  have hT := T_decomp_fourier ρ g x
  have h1 : -(T ρ g x - E g) = ρ * (-deg1Part g x) + (-T ρ (hiDegPart g) x) := by linarith
  rw [h1]
  refine max_le ?_ (by positivity)
  have ha : ρ * (-deg1Part g x) ≤ ρ * max (-deg1Part g x) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hρ
  have hb : -T ρ (hiDegPart g) x ≤ |T ρ (hiDegPart g) x| := neg_le_abs _
  linarith

private lemma Zp_le_decomp {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    max (T ρ g x - E g) 0 ≤ ρ * max (deg1Part g x) 0 + |T ρ (hiDegPart g) x| := by
  have hT := T_decomp_fourier ρ g x
  have h1 : T ρ g x - E g = ρ * deg1Part g x + T ρ (hiDegPart g) x := by linarith
  rw [h1]
  refine max_le ?_ (by positivity)
  have ha : ρ * deg1Part g x ≤ ρ * max (deg1Part g x) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hρ
  have hb : T ρ (hiDegPart g) x ≤ |T ρ (hiDegPart g) x| := le_abs_self _
  linarith

theorem E_Zn_pow4_le_zone2m4Half {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100) :
    E (fun x => max (-(T ρ g x - E g)) 0 ^ 4) ≤ zone2m4Half ρ (E g) :=
  half_moment_helper_pow4 hρ0 hρ1 hg hc0 hc1 _ (fun _ => le_max_right _ _)
    (fun _ => max_le (neg_le_abs _) (abs_nonneg _)) (Or.inl (Zn_le_decomp hρ0.le g))

theorem E_Zp_pow4_le_zone2m4Half {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100) :
    E (fun x => max (T ρ g x - E g) 0 ^ 4) ≤ zone2m4Half ρ (E g) :=
  half_moment_helper_pow4 hρ0 hρ1 hg hc0 hc1 _ (fun _ => le_max_right _ _)
    (fun _ => max_le (le_abs_self _) (abs_nonneg _)) (Or.inr (Zp_le_decomp hρ0.le g))

theorem E_Zn_pow3_le_zone2m3Half {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100) :
    E (fun x => max (-(T ρ g x - E g)) 0 ^ 3) ≤ zone2m3Half ρ (E g) :=
  half_moment_helper_pow3 hρ0 hρ1 hg hc0 hc1 _ (fun _ => le_max_right _ _)
    (fun _ => max_le (neg_le_abs _) (abs_nonneg _)) (Or.inl (Zn_le_decomp hρ0.le g))

theorem E_Zp_pow3_le_zone2m3Half {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100) :
    E (fun x => max (T ρ g x - E g) 0 ^ 3) ≤ zone2m3Half ρ (E g) :=
  half_moment_helper_pow3 hρ0 hρ1 hg hc0 hc1 _ (fun _ => le_max_right _ _)
    (fun _ => max_le (le_abs_self _) (abs_nonneg _)) (Or.inr (Zp_le_decomp hρ0.le g))

theorem E_Zn_pow6_le_zone2m6Half {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100) :
    E (fun x => max (-(T ρ g x - E g)) 0 ^ 6) ≤ zone2m6Half ρ (E g) :=
  half_moment_helper_pow6 hρ0 hρ1 hg hc0 hc1 _ (fun _ => le_max_right _ _)
    (Or.inl (Zn_le_decomp hρ0.le g))

theorem E_Zp_pow6_le_zone2m6Half {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100) :
    E (fun x => max (T ρ g x - E g) 0 ^ 6) ≤ zone2m6Half ρ (E g) :=
  half_moment_helper_pow6 hρ0 hρ1 hg hc0 hc1 _ (fun _ => le_max_right _ _)
    (Or.inr (Zp_le_decomp hρ0.le g))

theorem E_Zn_pow5_le_zone2m5Half {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100) :
    E (fun x => max (-(T ρ g x - E g)) 0 ^ 5) ≤ zone2m5Half ρ (E g) :=
  half_moment_helper_pow5 hρ0 hρ1 hg hc0 hc1 _ (fun _ => le_max_right _ _)
    (fun _ => max_le (neg_le_abs _) (abs_nonneg _)) (Or.inl (Zn_le_decomp hρ0.le g))

theorem E_Zp_pow5_le_zone2m5Half {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100) :
    E (fun x => max (T ρ g x - E g) 0 ^ 5) ≤ zone2m5Half ρ (E g) :=
  half_moment_helper_pow5 hρ0 hρ1 hg hc0 hc1 _ (fun _ => le_max_right _ _)
    (fun _ => max_le (le_abs_self _) (abs_nonneg _)) (Or.inr (Zp_le_decomp hρ0.le g))

theorem E_Zn_pow8_le_zone2m8Neg {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100) :
    E (fun x => max (-(T ρ g x - E g)) 0 ^ 8) ≤ zone2m8Neg ρ (E g) := by
  have h6 := E_Zn_pow6_le_zone2m6Half hρ0 hρ1 hg hc0 hc1
  have hpt : E (fun x => max (-(T ρ g x - E g)) 0 ^ 8) ≤
      E (fun x => E g ^ 2 * max (-(T ρ g x - E g)) 0 ^ 6) := by
    refine E_mono fun x => ?_
    have hT := T_zeroOne_bounds hρ0.le (by linarith) hg x
    have hZn_nn : 0 ≤ max (-(T ρ g x - E g)) 0 := le_max_right _ _
    have hZn_ub : max (-(T ρ g x - E g)) 0 ≤ E g := max_le (by linarith) (by linarith)
    have hsq : max (-(T ρ g x - E g)) 0 ^ 2 ≤ E g ^ 2 := pow_le_pow_left₀ hZn_nn hZn_ub 2
    calc max (-(T ρ g x - E g)) 0 ^ 8
        = max (-(T ρ g x - E g)) 0 ^ 2 * max (-(T ρ g x - E g)) 0 ^ 6 := by ring
      _ ≤ E g ^ 2 * max (-(T ρ g x - E g)) 0 ^ 6 :=
          mul_le_mul_of_nonneg_right hsq (pow_nonneg hZn_nn 6)
  rw [E_smul] at hpt
  unfold zone2m8Neg
  exact le_trans hpt (mul_le_mul_of_nonneg_left h6 (sq_nonneg _))

theorem E_Zp_pow8_le_zone2m8Pos {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 35 / 100) :
    E (fun x => max (T ρ g x - E g) 0 ^ 8) ≤ zone2m8Pos ρ (E g) := by
  have h6 := E_Zp_pow6_le_zone2m6Half hρ0 hρ1 hg hc0 hc1
  have hpt : E (fun x => max (T ρ g x - E g) 0 ^ 8) ≤
      E (fun x => (1 - E g) ^ 2 * max (T ρ g x - E g) 0 ^ 6) := by
    refine E_mono fun x => ?_
    have hT := T_zeroOne_bounds hρ0.le (by linarith) hg x
    have hZp_nn : 0 ≤ max (T ρ g x - E g) 0 := le_max_right _ _
    have hZp_ub : max (T ρ g x - E g) 0 ≤ 1 - E g := max_le (by linarith) (by linarith)
    have hsq : max (T ρ g x - E g) 0 ^ 2 ≤ (1 - E g) ^ 2 := pow_le_pow_left₀ hZp_nn hZp_ub 2
    calc max (T ρ g x - E g) 0 ^ 8
        = max (T ρ g x - E g) 0 ^ 2 * max (T ρ g x - E g) 0 ^ 6 := by ring
      _ ≤ (1 - E g) ^ 2 * max (T ρ g x - E g) 0 ^ 6 :=
          mul_le_mul_of_nonneg_right hsq (pow_nonneg hZp_nn 6)
  rw [E_smul] at hpt
  unfold zone2m8Pos
  exact le_trans hpt (mul_le_mul_of_nonneg_left h6 (sq_nonneg _))

end Zone2Moments

end SmallRhoV2Moments
