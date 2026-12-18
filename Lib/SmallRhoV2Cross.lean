/-
  Elementary moment helpers & degree-1 odd-power Fourier cross-moments (`SmallRhoV2Cross`)
  for Conjecture 3.9 Door 3 v2 (`E[L_1^3 H_rho]` and `E[L_1^5 H_rho]`) for all `0 < rho <= 1/16`.
-/

import Lib.SmallRhoV2HC
import Lib.SmallRhoV2FKN
import Lib.SmallRhoV2Zone2
import Lib.SmallRhoV2Zone3

namespace SmallRhoV2Cross

open QStab SmallRhoV2HC SmallRhoV2FKN SmallRhoV2Bellman SmallRhoV2Zone2 SmallRhoV2Zone3 Finset

/-! ## 1. Elementary Expectation and Cauchy-Schwarz / Holder Helpers -/

section Helpers

lemma E_abs_le_E_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) : |E g| ≤ E (fun x => |g x|) := by
  unfold E
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card ι)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

lemma E_nonneg_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ E g := by
  rw [← E_const (ι := ι) 0]
  exact E_mono hg

lemma le_of_pow_le_pow {x M : ℝ} {k : ℕ} (hk : k ≠ 0) (hx : 0 ≤ x) (hM : 0 ≤ M)
    (h : x ^ k ≤ M ^ k) : x ≤ M := by
  by_contra hlt
  push Not at hlt
  have hlt_k := pow_lt_pow_left₀ hlt hM hk
  linarith

lemma E_pow4_cross_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : (ι → Bool) → ℝ} {MA MB : ℝ}
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hEA : E (fun x => A x ^ 4) ≤ MA ^ 4) (hEB : E (fun x => B x ^ 4) ≤ MB ^ 4) :
    E (fun x => A x ^ 2 * B x ^ 2) ≤ MA ^ 2 * MB ^ 2 ∧
      E (fun x => A x ^ 3 * B x) ≤ MA ^ 3 * MB ∧
      E (fun x => A x * B x ^ 3) ≤ MA * MB ^ 3 := by
  have hnn22 : 0 ≤ E (fun x => A x ^ 2 * B x ^ 2) := E_nonneg_of_nonneg fun x => by positivity
  have hnn31 : 0 ≤ E (fun x => A x ^ 3 * B x) :=
    E_nonneg_of_nonneg fun x => mul_nonneg (pow_nonneg (hA x) 3) (hB x)
  have hnn13 : 0 ≤ E (fun x => A x * B x ^ 3) :=
    E_nonneg_of_nonneg fun x => mul_nonneg (hA x) (pow_nonneg (hB x) 3)
  have hcs22 : E (fun x => A x ^ 2 * B x ^ 2) ^ 2 ≤ E (fun x => A x ^ 4) * E (fun x => B x ^ 4) := by
    have h := E_mul_sq_le (fun x => A x ^ 2) (fun x => B x ^ 2)
    have h1 : (fun x => (A x ^ 2) ^ 2) = fun x => A x ^ 4 := by funext x; ring
    have h2 : (fun x => (B x ^ 2) ^ 2) = fun x => B x ^ 4 := by funext x; ring
    rwa [h1, h2] at h
  have h22 : E (fun x => A x ^ 2 * B x ^ 2) ≤ MA ^ 2 * MB ^ 2 := by
    apply le_of_pow_le_pow (k := 2) (by norm_num) hnn22 (by positivity)
    calc E (fun x => A x ^ 2 * B x ^ 2) ^ 2
        ≤ E (fun x => A x ^ 4) * E (fun x => B x ^ 4) := hcs22
      _ ≤ MA ^ 4 * MB ^ 4 := mul_le_mul hEA hEB (E_nonneg_of_nonneg fun _ => by positivity) (by positivity)
      _ = (MA ^ 2 * MB ^ 2) ^ 2 := by ring
  have hcs31 : E (fun x => A x ^ 3 * B x) ^ 2 ≤
      E (fun x => A x ^ 4) * E (fun x => A x ^ 2 * B x ^ 2) := by
    have h := E_mul_sq_le (fun x => A x ^ 2) (fun x => A x * B x)
    have h1 : (fun x => A x ^ 2 * (A x * B x)) = fun x => A x ^ 3 * B x := by funext x; ring
    have h2 : (fun x => (A x ^ 2) ^ 2) = fun x => A x ^ 4 := by funext x; ring
    have h3 : (fun x => (A x * B x) ^ 2) = fun x => A x ^ 2 * B x ^ 2 := by funext x; ring
    rwa [h1, h2, h3] at h
  have h31 : E (fun x => A x ^ 3 * B x) ≤ MA ^ 3 * MB := by
    apply le_of_pow_le_pow (k := 2) (by norm_num) hnn31 (by positivity)
    calc E (fun x => A x ^ 3 * B x) ^ 2
        ≤ E (fun x => A x ^ 4) * E (fun x => A x ^ 2 * B x ^ 2) := hcs31
      _ ≤ MA ^ 4 * (MA ^ 2 * MB ^ 2) := mul_le_mul hEA h22 hnn22 (by positivity)
      _ = (MA ^ 3 * MB) ^ 2 := by ring
  have hcs13 : E (fun x => A x * B x ^ 3) ^ 2 ≤
      E (fun x => A x ^ 2 * B x ^ 2) * E (fun x => B x ^ 4) := by
    have h := E_mul_sq_le (fun x => A x * B x) (fun x => B x ^ 2)
    have h1 : (fun x => (A x * B x) * B x ^ 2) = fun x => A x * B x ^ 3 := by funext x; ring
    have h2 : (fun x => (A x * B x) ^ 2) = fun x => A x ^ 2 * B x ^ 2 := by funext x; ring
    have h3 : (fun x => (B x ^ 2) ^ 2) = fun x => B x ^ 4 := by funext x; ring
    rwa [h1, h2, h3] at h
  have h13 : E (fun x => A x * B x ^ 3) ≤ MA * MB ^ 3 := by
    apply le_of_pow_le_pow (k := 2) (by norm_num) hnn13 (by positivity)
    calc E (fun x => A x * B x ^ 3) ^ 2
        ≤ E (fun x => A x ^ 2 * B x ^ 2) * E (fun x => B x ^ 4) := hcs13
      _ ≤ (MA ^ 2 * MB ^ 2) * MB ^ 4 := mul_le_mul h22 hEB (E_nonneg_of_nonneg fun _ => by positivity) (by positivity)
      _ = (MA * MB ^ 3) ^ 2 := by ring
  exact ⟨h22, h31, h13⟩

lemma E_pow6_cross_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : (ι → Bool) → ℝ} {MA MB : ℝ}
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hEA : E (fun x => A x ^ 6) ≤ MA ^ 6) (hEB : E (fun x => B x ^ 6) ≤ MB ^ 6) :
    E (fun x => A x ^ 4 * B x ^ 2) ≤ MA ^ 4 * MB ^ 2 ∧
      E (fun x => A x ^ 3 * B x ^ 3) ≤ MA ^ 3 * MB ^ 3 ∧
      E (fun x => A x ^ 2 * B x ^ 4) ≤ MA ^ 2 * MB ^ 4 ∧
      E (fun x => A x * B x ^ 5) ≤ MA * MB ^ 5 := by
  have hnn42 : 0 ≤ E (fun x => A x ^ 4 * B x ^ 2) := E_nonneg_of_nonneg fun x => by positivity
  have hnn33 : 0 ≤ E (fun x => A x ^ 3 * B x ^ 3) :=
    E_nonneg_of_nonneg fun x => mul_nonneg (pow_nonneg (hA x) 3) (pow_nonneg (hB x) 3)
  have hnn24 : 0 ≤ E (fun x => A x ^ 2 * B x ^ 4) := E_nonneg_of_nonneg fun x => by positivity
  have hnn15 : 0 ≤ E (fun x => A x * B x ^ 5) :=
    E_nonneg_of_nonneg fun x => mul_nonneg (hA x) (pow_nonneg (hB x) 5)
  have hnnA6 : 0 ≤ E (fun x => A x ^ 6) := E_nonneg_of_nonneg fun x => by positivity
  have hnnB6 : 0 ≤ E (fun x => B x ^ 6) := E_nonneg_of_nonneg fun x => by positivity
  have h33 : E (fun x => A x ^ 3 * B x ^ 3) ≤ MA ^ 3 * MB ^ 3 := by
    have hcs := E_mul_sq_le (fun x => A x ^ 3) (fun x => B x ^ 3)
    have h1 : (fun x => (A x ^ 3) ^ 2) = fun x => A x ^ 6 := by funext x; ring
    have h2 : (fun x => (B x ^ 3) ^ 2) = fun x => B x ^ 6 := by funext x; ring
    rw [h1, h2] at hcs
    apply le_of_pow_le_pow (k := 2) (by norm_num) hnn33 (by positivity)
    calc E (fun x => A x ^ 3 * B x ^ 3) ^ 2
        ≤ E (fun x => A x ^ 6) * E (fun x => B x ^ 6) := hcs
      _ ≤ MA ^ 6 * MB ^ 6 := mul_le_mul hEA hEB hnnB6 (by positivity)
      _ = (MA ^ 3 * MB ^ 3) ^ 2 := by ring
  have hcs42 : E (fun x => A x ^ 4 * B x ^ 2) ^ 2 ≤
      E (fun x => A x ^ 6) * E (fun x => A x ^ 2 * B x ^ 4) := by
    have h := E_mul_sq_le (fun x => A x ^ 3) (fun x => A x * B x ^ 2)
    have h1 : (fun x => A x ^ 3 * (A x * B x ^ 2)) = fun x => A x ^ 4 * B x ^ 2 := by funext x; ring
    have h2 : (fun x => (A x ^ 3) ^ 2) = fun x => A x ^ 6 := by funext x; ring
    have h3 : (fun x => (A x * B x ^ 2) ^ 2) = fun x => A x ^ 2 * B x ^ 4 := by funext x; ring
    rwa [h1, h2, h3] at h
  have hcs24 : E (fun x => A x ^ 2 * B x ^ 4) ^ 2 ≤
      E (fun x => A x ^ 4 * B x ^ 2) * E (fun x => B x ^ 6) := by
    have h := E_mul_sq_le (fun x => A x ^ 2 * B x) (fun x => B x ^ 3)
    have h1 : (fun x => (A x ^ 2 * B x) * B x ^ 3) = fun x => A x ^ 2 * B x ^ 4 := by funext x; ring
    have h2 : (fun x => (A x ^ 2 * B x) ^ 2) = fun x => A x ^ 4 * B x ^ 2 := by funext x; ring
    have h3 : (fun x => (B x ^ 3) ^ 2) = fun x => B x ^ 6 := by funext x; ring
    rwa [h1, h2, h3] at h
  have h42 : E (fun x => A x ^ 4 * B x ^ 2) ≤ MA ^ 4 * MB ^ 2 := by
    by_cases h0 : E (fun x => A x ^ 4 * B x ^ 2) = 0
    · rw [h0]; positivity
    · have hpos : 0 < E (fun x => A x ^ 4 * B x ^ 2) := lt_of_le_of_ne hnn42 (Ne.symm h0)
      have hpow4 : E (fun x => A x ^ 4 * B x ^ 2) ^ 4 ≤
          E (fun x => A x ^ 4 * B x ^ 2) * (E (fun x => A x ^ 6) ^ 2 * E (fun x => B x ^ 6)) := by
        calc E (fun x => A x ^ 4 * B x ^ 2) ^ 4
            = (E (fun x => A x ^ 4 * B x ^ 2) ^ 2) ^ 2 := by ring
          _ ≤ (E (fun x => A x ^ 6) * E (fun x => A x ^ 2 * B x ^ 4)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hcs42 2
          _ = E (fun x => A x ^ 6) ^ 2 * E (fun x => A x ^ 2 * B x ^ 4) ^ 2 := by ring
          _ ≤ E (fun x => A x ^ 6) ^ 2 * (E (fun x => A x ^ 4 * B x ^ 2) * E (fun x => B x ^ 6)) :=
              mul_le_mul_of_nonneg_left hcs24 (by positivity)
          _ = E (fun x => A x ^ 4 * B x ^ 2) * (E (fun x => A x ^ 6) ^ 2 * E (fun x => B x ^ 6)) := by ring
      have hpow3 : E (fun x => A x ^ 4 * B x ^ 2) ^ 3 ≤
          E (fun x => A x ^ 6) ^ 2 * E (fun x => B x ^ 6) := by
        have hmul : E (fun x => A x ^ 4 * B x ^ 2) * E (fun x => A x ^ 4 * B x ^ 2) ^ 3 ≤
            E (fun x => A x ^ 4 * B x ^ 2) * (E (fun x => A x ^ 6) ^ 2 * E (fun x => B x ^ 6)) := by
          linarith [show E (fun x => A x ^ 4 * B x ^ 2) ^ 4 =
              E (fun x => A x ^ 4 * B x ^ 2) * E (fun x => A x ^ 4 * B x ^ 2) ^ 3 by ring]
        exact le_of_mul_le_mul_left hmul hpos
      apply le_of_pow_le_pow (k := 3) (by norm_num) hnn42 (by positivity)
      calc E (fun x => A x ^ 4 * B x ^ 2) ^ 3
          ≤ E (fun x => A x ^ 6) ^ 2 * E (fun x => B x ^ 6) := hpow3
        _ ≤ (MA ^ 6) ^ 2 * MB ^ 6 :=
            mul_le_mul (pow_le_pow_left₀ hnnA6 hEA 2) hEB hnnB6 (by positivity)
        _ = (MA ^ 4 * MB ^ 2) ^ 3 := by ring
  have h24 : E (fun x => A x ^ 2 * B x ^ 4) ≤ MA ^ 2 * MB ^ 4 := by
    apply le_of_pow_le_pow (k := 2) (by norm_num) hnn24 (by positivity)
    calc E (fun x => A x ^ 2 * B x ^ 4) ^ 2
        ≤ E (fun x => A x ^ 4 * B x ^ 2) * E (fun x => B x ^ 6) := hcs24
      _ ≤ (MA ^ 4 * MB ^ 2) * MB ^ 6 := mul_le_mul h42 hEB hnnB6 (by positivity)
      _ = (MA ^ 2 * MB ^ 4) ^ 2 := by ring
  have h15 : E (fun x => A x * B x ^ 5) ≤ MA * MB ^ 5 := by
    have hcs15 : E (fun x => A x * B x ^ 5) ^ 2 ≤
        E (fun x => A x ^ 2 * B x ^ 4) * E (fun x => B x ^ 6) := by
      have h := E_mul_sq_le (fun x => A x * B x ^ 2) (fun x => B x ^ 3)
      have h1 : (fun x => (A x * B x ^ 2) * B x ^ 3) = fun x => A x * B x ^ 5 := by funext x; ring
      have h2 : (fun x => (A x * B x ^ 2) ^ 2) = fun x => A x ^ 2 * B x ^ 4 := by funext x; ring
      have h3 : (fun x => (B x ^ 3) ^ 2) = fun x => B x ^ 6 := by funext x; ring
      rwa [h1, h2, h3] at h
    apply le_of_pow_le_pow (k := 2) (by norm_num) hnn15 (by positivity)
    calc E (fun x => A x * B x ^ 5) ^ 2
        ≤ E (fun x => A x ^ 2 * B x ^ 4) * E (fun x => B x ^ 6) := hcs15
      _ ≤ (MA ^ 2 * MB ^ 4) * MB ^ 6 := mul_le_mul h24 hEB hnnB6 (by positivity)
      _ = (MA * MB ^ 5) ^ 2 := by ring
  exact ⟨h42, h33, h24, h15⟩

lemma E_pow3_cross_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : (ι → Bool) → ℝ} {MA MB : ℝ}
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hEA : E (fun x => A x ^ 3) ≤ MA ^ 3) (hEB : E (fun x => B x ^ 3) ≤ MB ^ 3) :
    E (fun x => A x ^ 2 * B x) ≤ MA ^ 2 * MB ∧
      E (fun x => A x * B x ^ 2) ≤ MA * MB ^ 2 := by
  have hnn21 : 0 ≤ E (fun x => A x ^ 2 * B x) :=
    E_nonneg_of_nonneg fun x => mul_nonneg (sq_nonneg (A x)) (hB x)
  have hnn12 : 0 ≤ E (fun x => A x * B x ^ 2) :=
    E_nonneg_of_nonneg fun x => mul_nonneg (hA x) (sq_nonneg (B x))
  have hnnA3 : 0 ≤ E (fun x => A x ^ 3) :=
    E_nonneg_of_nonneg fun x => pow_nonneg (hA x) 3
  have hnnB3 : 0 ≤ E (fun x => B x ^ 3) :=
    E_nonneg_of_nonneg fun x => pow_nonneg (hB x) 3
  have hcs21 : E (fun x => A x ^ 2 * B x) ^ 2 ≤
      E (fun x => A x ^ 3) * E (fun x => A x * B x ^ 2) := by
    have h := E_mul_sq_le (fun x => A x ^ (3 / 2 : ℝ)) (fun x => A x ^ (1 / 2 : ℝ) * B x)
    have h1 : (fun x => A x ^ (3 / 2 : ℝ) * (A x ^ (1 / 2 : ℝ) * B x)) =
        fun x => A x ^ 2 * B x := by
      funext x
      rw [← mul_assoc, ← Real.rpow_add' (hA x) (by norm_num)]
      norm_num
    have h2 : (fun x => (A x ^ (3 / 2 : ℝ)) ^ 2) = fun x => A x ^ 3 := by
      funext x
      rw [← Real.rpow_natCast (A x ^ (3 / 2 : ℝ)), ← Real.rpow_mul (hA x)]
      norm_num
    have h3 : (fun x => (A x ^ (1 / 2 : ℝ) * B x) ^ 2) = fun x => A x * B x ^ 2 := by
      funext x
      rw [mul_pow, ← Real.rpow_natCast (A x ^ (1 / 2 : ℝ)), ← Real.rpow_mul (hA x)]
      norm_num
    rwa [h1, h2, h3] at h
  have hcs12 : E (fun x => A x * B x ^ 2) ^ 2 ≤
      E (fun x => A x ^ 2 * B x) * E (fun x => B x ^ 3) := by
    have h := E_mul_sq_le (fun x => A x * B x ^ (1 / 2 : ℝ)) (fun x => B x ^ (3 / 2 : ℝ))
    have h1 : (fun x => (A x * B x ^ (1 / 2 : ℝ)) * B x ^ (3 / 2 : ℝ)) =
        fun x => A x * B x ^ 2 := by
      funext x
      rw [mul_assoc, ← Real.rpow_add' (hB x) (by norm_num)]
      norm_num
    have h2 : (fun x => (A x * B x ^ (1 / 2 : ℝ)) ^ 2) = fun x => A x ^ 2 * B x := by
      funext x
      rw [mul_pow, ← Real.rpow_natCast (B x ^ (1 / 2 : ℝ)), ← Real.rpow_mul (hB x)]
      norm_num
    have h3 : (fun x => (B x ^ (3 / 2 : ℝ)) ^ 2) = fun x => B x ^ 3 := by
      funext x
      rw [← Real.rpow_natCast (B x ^ (3 / 2 : ℝ)), ← Real.rpow_mul (hB x)]
      norm_num
    rwa [h1, h2, h3] at h
  have h21 : E (fun x => A x ^ 2 * B x) ≤ MA ^ 2 * MB := by
    by_cases h0 : E (fun x => A x ^ 2 * B x) = 0
    · rw [h0]; positivity
    · have hpos : 0 < E (fun x => A x ^ 2 * B x) := lt_of_le_of_ne hnn21 (Ne.symm h0)
      have hpow4 : E (fun x => A x ^ 2 * B x) ^ 4 ≤
          E (fun x => A x ^ 2 * B x) * (E (fun x => A x ^ 3) ^ 2 * E (fun x => B x ^ 3)) := by
        calc E (fun x => A x ^ 2 * B x) ^ 4
            = (E (fun x => A x ^ 2 * B x) ^ 2) ^ 2 := by ring
          _ ≤ (E (fun x => A x ^ 3) * E (fun x => A x * B x ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hcs21 2
          _ = E (fun x => A x ^ 3) ^ 2 * E (fun x => A x * B x ^ 2) ^ 2 := by ring
          _ ≤ E (fun x => A x ^ 3) ^ 2 * (E (fun x => A x ^ 2 * B x) * E (fun x => B x ^ 3)) :=
              mul_le_mul_of_nonneg_left hcs12 (by positivity)
          _ = E (fun x => A x ^ 2 * B x) * (E (fun x => A x ^ 3) ^ 2 * E (fun x => B x ^ 3)) := by ring
      have hpow3 : E (fun x => A x ^ 2 * B x) ^ 3 ≤ E (fun x => A x ^ 3) ^ 2 * E (fun x => B x ^ 3) := by
        have hmul : E (fun x => A x ^ 2 * B x) * E (fun x => A x ^ 2 * B x) ^ 3 ≤
            E (fun x => A x ^ 2 * B x) * (E (fun x => A x ^ 3) ^ 2 * E (fun x => B x ^ 3)) := by
          linarith [show E (fun x => A x ^ 2 * B x) ^ 4 =
              E (fun x => A x ^ 2 * B x) * E (fun x => A x ^ 2 * B x) ^ 3 by ring]
        exact le_of_mul_le_mul_left hmul hpos
      apply le_of_pow_le_pow (k := 3) (by norm_num) hnn21 (by positivity)
      calc E (fun x => A x ^ 2 * B x) ^ 3
          ≤ E (fun x => A x ^ 3) ^ 2 * E (fun x => B x ^ 3) := hpow3
        _ ≤ (MA ^ 3) ^ 2 * MB ^ 3 :=
            mul_le_mul (pow_le_pow_left₀ hnnA3 hEA 2) hEB hnnB3 (by positivity)
        _ = (MA ^ 2 * MB) ^ 3 := by ring
  have h12 : E (fun x => A x * B x ^ 2) ≤ MA * MB ^ 2 := by
    apply le_of_pow_le_pow (k := 2) (by norm_num) hnn12 (by positivity)
    calc E (fun x => A x * B x ^ 2) ^ 2
        ≤ E (fun x => A x ^ 2 * B x) * E (fun x => B x ^ 3) := hcs12
      _ ≤ (MA ^ 2 * MB) * MB ^ 3 := mul_le_mul h21 hEB hnnB3 (by positivity)
      _ = (MA * MB ^ 2) ^ 2 := by ring
  exact ⟨h21, h12⟩

lemma E_add_pow3_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u A B : (ι → Bool) → ℝ} {MA MB : ℝ}
    (hu : ∀ x, 0 ≤ u x) (huAB : ∀ x, u x ≤ A x + B x)
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hEA : E (fun x => A x ^ 3) ≤ MA ^ 3) (hEB : E (fun x => B x ^ 3) ≤ MB ^ 3) :
    E (fun x => u x ^ 3) ≤ (MA + MB) ^ 3 := by
  have ⟨h21, h12⟩ := E_pow3_cross_le hA hB hMA hMB hEA hEB
  have hmono : E (fun x => u x ^ 3) ≤ E (fun x => (A x + B x) ^ 3) :=
    E_mono fun x => pow_le_pow_left₀ (hu x) (huAB x) 3
  have hexp : E (fun x => (A x + B x) ^ 3) =
      E (fun x => A x ^ 3) + 3 * E (fun x => A x ^ 2 * B x) +
        3 * E (fun x => A x * B x ^ 2) + E (fun x => B x ^ 3) := by
    have hfun : (fun x => (A x + B x) ^ 3) =
        fun x => A x ^ 3 + 3 * (A x ^ 2 * B x) + 3 * (A x * B x ^ 2) + B x ^ 3 := by
      funext x; ring
    rw [hfun, E_add, E_add, E_add, E_smul, E_smul]
  linarith

lemma E_add_pow4_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u A B : (ι → Bool) → ℝ} {MA MB : ℝ}
    (hu : ∀ x, 0 ≤ u x) (huAB : ∀ x, u x ≤ A x + B x)
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hEA : E (fun x => A x ^ 4) ≤ MA ^ 4) (hEB : E (fun x => B x ^ 4) ≤ MB ^ 4) :
    E (fun x => u x ^ 4) ≤ (MA + MB) ^ 4 := by
  have ⟨h22, h31, h13⟩ := E_pow4_cross_le hA hB hMA hMB hEA hEB
  have hmono : E (fun x => u x ^ 4) ≤ E (fun x => (A x + B x) ^ 4) :=
    E_mono fun x => pow_le_pow_left₀ (hu x) (huAB x) 4
  have hexp : E (fun x => (A x + B x) ^ 4) =
      E (fun x => A x ^ 4) + 4 * E (fun x => A x ^ 3 * B x) +
        6 * E (fun x => A x ^ 2 * B x ^ 2) + 4 * E (fun x => A x * B x ^ 3) +
        E (fun x => B x ^ 4) := by
    have hfun : (fun x => (A x + B x) ^ 4) =
        fun x => A x ^ 4 + 4 * (A x ^ 3 * B x) + 6 * (A x ^ 2 * B x ^ 2) +
          4 * (A x * B x ^ 3) + B x ^ 4 := by
      funext x; ring
    rw [hfun, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul]
  linarith

lemma E_add_pow6_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u A B : (ι → Bool) → ℝ} {MA MB : ℝ}
    (hu : ∀ x, 0 ≤ u x) (huAB : ∀ x, u x ≤ A x + B x)
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hEA : E (fun x => A x ^ 6) ≤ MA ^ 6) (hEB : E (fun x => B x ^ 6) ≤ MB ^ 6) :
    E (fun x => u x ^ 6) ≤ (MA + MB) ^ 6 := by
  have ⟨h42, h33, h24, h15⟩ := E_pow6_cross_le hA hB hMA hMB hEA hEB
  have h51 : E (fun x => A x ^ 5 * B x) ≤ MA ^ 5 * MB := by
    have hcs : E (fun x => A x ^ 5 * B x) ^ 2 ≤
        E (fun x => A x ^ 6) * E (fun x => A x ^ 4 * B x ^ 2) := by
      have h := E_mul_sq_le (fun x => A x ^ 3) (fun x => A x ^ 2 * B x)
      have h1 : (fun x => A x ^ 3 * (A x ^ 2 * B x)) = fun x => A x ^ 5 * B x := by funext x; ring
      have h2 : (fun x => (A x ^ 3) ^ 2) = fun x => A x ^ 6 := by funext x; ring
      have h3 : (fun x => (A x ^ 2 * B x) ^ 2) = fun x => A x ^ 4 * B x ^ 2 := by funext x; ring
      rwa [h1, h2, h3] at h
    apply le_of_pow_le_pow (k := 2) (by norm_num)
      (E_nonneg_of_nonneg fun x => mul_nonneg (pow_nonneg (hA x) 5) (hB x)) (by positivity)
    calc E (fun x => A x ^ 5 * B x) ^ 2
        ≤ E (fun x => A x ^ 6) * E (fun x => A x ^ 4 * B x ^ 2) := hcs
      _ ≤ MA ^ 6 * (MA ^ 4 * MB ^ 2) :=
          mul_le_mul hEA h42 (E_nonneg_of_nonneg fun _ => by positivity) (by positivity)
      _ = (MA ^ 5 * MB) ^ 2 := by ring
  have hmono : E (fun x => u x ^ 6) ≤ E (fun x => (A x + B x) ^ 6) :=
    E_mono fun x => pow_le_pow_left₀ (hu x) (huAB x) 6
  have hexp : E (fun x => (A x + B x) ^ 6) =
      E (fun x => A x ^ 6) + 6 * E (fun x => A x ^ 5 * B x) +
        15 * E (fun x => A x ^ 4 * B x ^ 2) + 20 * E (fun x => A x ^ 3 * B x ^ 3) +
        15 * E (fun x => A x ^ 2 * B x ^ 4) + 6 * E (fun x => A x * B x ^ 5) +
        E (fun x => B x ^ 6) := by
    have hfun : (fun x => (A x + B x) ^ 6) =
        fun x => A x ^ 6 + 6 * (A x ^ 5 * B x) + 15 * (A x ^ 4 * B x ^ 2) +
          20 * (A x ^ 3 * B x ^ 3) + 15 * (A x ^ 2 * B x ^ 4) + 6 * (A x * B x ^ 5) + B x ^ 6 := by
      funext x; ring
    rw [hfun, E_add, E_add, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul, E_smul]
  linarith

end Helpers

/-! ## 2. Degree-1 Odd-Power Fourier Cross-Moments (`E[L₁³ H_ρ]` and `E[L₁⁵ H_ρ]`) -/

section OddDeg1Cross

private lemma chi_mul_chi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Finset ι) (x : ι → Bool) :
    chi A x * chi B x = chi (symmDiff A B) x := by
  rw [chi_eq_prod_univ, chi_eq_prod_univ, chi_eq_prod_univ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB, symmDiff_def]
  rcases sgn_eq_or (x i) with h | h <;> simp [h]

private lemma fc_mul_chi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (A S : Finset ι) :
    fc (fun x => g x * chi A x) S = fc g (symmDiff A S) := by
  unfold fc
  refine congrArg E (funext fun x => ?_)
  rw [mul_assoc, chi_mul_chi]

private lemma deg1Part_sq_decomp {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    deg1Part f x ^ 2 =
      W1 f + ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        (2 * ∏ i ∈ A, fc f {i}) * chi A x := by
  have hexp : deg1Part f x ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) := by
    unfold deg1Part
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexp]
  have hdiag : ∀ i : Fin n,
      ∑ j : Fin n, fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) =
        fc f {i} ^ 2 + ∑ j ∈ Finset.univ.erase i,
          fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ (fun j => fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)))
      (Finset.mem_univ i)]
    have hsgn : sgn (x i) * sgn (x i) = 1 := by
      rcases sgn_eq_or (x i) with h | h <;> simp [h]
    rw [hsgn, mul_one, show fc f {i} * fc f {i} = fc f {i} ^ 2 by ring]
  simp_rw [hdiag, Finset.sum_add_distrib]
  have hW1 : ∑ i : Fin n, fc f {i} ^ 2 = W1 f := rfl
  rw [hW1]
  congr 1
  have hoff :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        (2 * ∏ m ∈ A, fc f {m}) * chi A x := by
    have hterm : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
        fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) =
          ((∏ m ∈ ({i, j} : Finset (Fin n)), fc f {m}) * chi ({i, j} : Finset (Fin n)) x) := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [Finset.prod_pair hij]
      have hchi : chi ({i, j} : Finset (Fin n)) x = sgn (x i) * sgn (x j) := by
        simp [chi, Finset.prod_pair hij]
      rw [hchi]
    have hsum_ij :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) =
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            if ({i, j} : Finset (Fin n)) = A then
              (∏ m ∈ A, fc f {m}) * chi A x
            else 0 := by
      have : ∀ i : Fin n,
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            ∑ j ∈ Finset.univ.erase i,
              if ({i, j} : Finset (Fin n)) = A then
                (∏ m ∈ A, fc f {m}) * chi A x else 0) =
          ∑ j ∈ Finset.univ.erase i,
            fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) := by
        intro i
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hcard : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hij
        have heq_A : (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            if ({i, j} : Finset (Fin n)) = A then (∏ m ∈ A, fc f {m}) * chi A x else 0) =
            ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              if A = {i, j} then (∏ m ∈ ({i, j} : Finset (Fin n)), fc f {m}) * chi {i, j} x else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          by_cases hAij : A = {i, j}
          · subst hAij; simp
          · simp [hAij, Ne.symm hAij]
        rw [heq_A, Finset.sum_ite_eq']
        simp only [Finset.mem_filter, Finset.mem_univ, hcard, and_self, ite_true]
        exact (hterm i j hj).symm
      calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            fc f {i} * fc f {j} * (sgn (x i) * sgn (x j))
          = ∑ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              ∑ j ∈ Finset.univ.erase i,
                if ({i, j} : Finset (Fin n)) = A then
                  (∏ m ∈ A, fc f {m}) * chi A x else 0 :=
            Finset.sum_congr rfl fun i _ => (this i).symm
        _ = _ := Finset.sum_comm
    rw [hsum_ij]
    refine Finset.sum_congr rfl fun A hA => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
    have hinner :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (if ({i, j} : Finset (Fin n)) = {a, b} then
            (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) =
        2 * ((∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x) := by
      have hcount :
          ∀ i : Fin n,
            (∑ j ∈ Finset.univ.erase i,
              if ({i, j} : Finset (Fin n)) = {a, b} then
                (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) =
            if i = a then (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x
            else if i = b then (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x
            else 0 := by
        intro i
        by_cases hia : i = a
        · subst hia
          rw [if_pos rfl]
          have hsub : ∀ j ∈ Finset.univ.erase i,
              (({i, j} : Finset (Fin n)) = {i, b}) ↔ j = b := by
            intro j hj
            have hij : j ≠ i := (Finset.mem_erase.mp hj).1
            constructor
            · intro heq
              have hmem : j ∈ ({i, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
              simpa [hij] using hmem
            · intro hjb; subst hjb; rfl
          calc ∑ j ∈ Finset.univ.erase i,
                (if ({i, j} : Finset (Fin n)) = {i, b} then _ else 0)
              = ∑ j ∈ Finset.univ.erase i,
                  (if j = b then (∏ m ∈ ({i, b} : Finset (Fin n)), fc f {m}) * chi {i, b} x else 0) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                by_cases hjb : j = b
                · have heq : ({i, j} : Finset (Fin n)) = {i, b} := (hsub j hj).mpr hjb
                  simp [hjb, heq]
                · have hne : ({i, j} : Finset (Fin n)) ≠ {i, b} := fun h => hjb ((hsub j hj).mp h)
                  simp [hjb, hne]
            _ = _ := by
                rw [Finset.sum_ite_eq']
                have hbmem : b ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
                simp [hbmem]
        · rw [if_neg hia]
          by_cases hib : i = b
          · subst hib
            rw [if_pos rfl]
            have hsub : ∀ j ∈ Finset.univ.erase i,
                (({i, j} : Finset (Fin n)) = {a, i}) ↔ j = a := by
              intro j hj
              have hij : j ≠ i := (Finset.mem_erase.mp hj).1
              constructor
              · intro heq
                have hmem : j ∈ ({a, i} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
                simpa [hij] using hmem
              · intro hja; rw [hja, Finset.pair_comm]
            calc ∑ j ∈ Finset.univ.erase i,
                  (if ({i, j} : Finset (Fin n)) = {a, i} then _ else 0)
                = ∑ j ∈ Finset.univ.erase i,
                    (if j = a then (∏ m ∈ ({a, i} : Finset (Fin n)), fc f {m}) * chi {a, i} x else 0) := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  by_cases hja : j = a
                  · have heq : ({i, j} : Finset (Fin n)) = {a, i} := (hsub j hj).mpr hja
                    rw [if_pos heq, if_pos hja]
                  · have hne : ({i, j} : Finset (Fin n)) ≠ {a, i} := fun h => hja ((hsub j hj).mp h)
                    simp [hne, hja]
              _ = _ := by
                  rw [Finset.sum_ite_eq']
                  have hamem : a ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
                  simp [hamem]
          · rw [if_neg hib]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : ({i, j} : Finset (Fin n)) ≠ {a, b} := by
              intro heq
              have hmem : i ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i _
              simp [hia, hib] at hmem
            rw [if_neg hne]
      simp_rw [hcount]
      have hs1 : (∑ i : Fin n, if i = a then
          (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) =
          (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x := by
        simp
      have hs2 : (∑ i : Fin n, if i = a then (0 : ℝ) else if i = b then
          (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) =
          (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x := by
        have : ∀ i : Fin n,
            (if i = a then (0 : ℝ) else if i = b then
              (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) =
            if i = b then (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0 := by
          intro i
          by_cases hia : i = a
          · subst hia; simp [hab]
          · simp [hia]
        simp_rw [this]
        simp
      have hsplit : (∑ i : Fin n,
          if i = a then (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x
          else if i = b then (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x
          else 0) =
          (∑ i : Fin n, if i = a then
            (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) +
          (∑ i : Fin n, if i = a then (0 : ℝ) else if i = b then
            (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hsplit, hs1, hs2]
      ring
    rw [hinner]
    ring
  exact hoff

private lemma deg1Part_cube_decomp {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    deg1Part f x ^ 3 =
      (∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * sgn (x i)) +
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
        (6 * ∏ m ∈ B, fc f {m}) * chi B x := by
  have hL13 : deg1Part f x ^ 3 = deg1Part f x ^ 2 * deg1Part f x := by ring
  rw [hL13, deg1Part_sq_decomp]
  have h1 : (W1 f + ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
      (2 * ∏ m ∈ A, fc f {m}) * chi A x) * deg1Part f x =
      W1 f * deg1Part f x +
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∑ k : Fin n, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) := by
    rw [add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    unfold deg1Part
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  have hsplit_Ak :
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∑ k : Fin n, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∑ k ∈ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k))) +
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∑ k ∈ Finset.univ \ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_union disjoint_sdiff_self_right]
    have hun : A ∪ (Finset.univ \ A) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    rw [hun]
  rw [hsplit_Ak]
  have hdeg1_term :
      W1 f * deg1Part f x +
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∑ k ∈ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
      ∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * sgn (x i) := by
    have hA_in :
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ∑ k ∈ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
        ∑ j : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          if j ∈ A then (2 * ∏ m ∈ A, fc f {m}) * fc f {j} * (chi A x * sgn (x j)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp) fun _ _ => rfl
    have h_inner_A :
        ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ∀ k ∈ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
            ∑ i ∈ A.erase k, 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) := by
      intro A hA k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      have hAer : (A.erase k).card = 1 := by
        rw [Finset.card_erase_of_mem hk, hA]
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hAer
      have hA_eq : A = insert k {i} := by
        rw [← hi, Finset.insert_erase hk]
      have hki : k ≠ i := by
        intro heq
        subst heq
        have : k ∈ A.erase k := hi ▸ Finset.mem_singleton_self k
        exact (Finset.notMem_erase k A) this
      have hprod : ∏ m ∈ A, fc f {m} = fc f {k} * fc f {i} := by
        rw [hA_eq, Finset.prod_insert (by simp [hki]), Finset.prod_singleton]
      have hchi : chi A x * sgn (x k) = sgn (x i) := by
        rw [hA_eq]
        have : chi (insert k {i}) x = sgn (x k) * sgn (x i) := by
          rw [chi, Finset.prod_insert (Finset.notMem_singleton.mpr hki), Finset.prod_singleton]
        rw [this]
        have hsgn : sgn (x k) * sgn (x k) = 1 := by
          rcases sgn_eq_or (x k) with h | h <;> simp [h]
        calc (sgn (x k) * sgn (x i)) * sgn (x k)
            = (sgn (x k) * sgn (x k)) * sgn (x i) := by ring
          _ = sgn (x i) := by rw [hsgn, one_mul]
      rw [hi, Finset.sum_singleton, hprod, hchi]
      ring
    have hsum_k :
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ∑ k ∈ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
        ∑ i : Fin n, (2 * (W1 f - fc f {i} ^ 2)) * fc f {i} * sgn (x i) := by
      calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            ∑ k ∈ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k))
          = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              ∑ k ∈ A, ∑ i ∈ A.erase k, 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) := by
            refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun k hk => h_inner_A A hA k hk
        _ = ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
              2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) := by
            have hswap :
                ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                  (∑ k ∈ A, ∑ i ∈ A.erase k, 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i)) =
                  ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
                    if ({i, k} : Finset (Fin n)) = A then 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0 := by
              intro A hA
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
              obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
              have ha_er : ({a, b} : Finset (Fin n)).erase a = {b} := by
                ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                by_cases hzb : z = b <;> simp [hzb, hab.symm]
              have hb_er : ({a, b} : Finset (Fin n)).erase b = {a} := by
                ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                by_cases hza : z = a <;> simp [hza, hab]
              rw [Finset.sum_pair hab, ha_er, hb_er, Finset.sum_singleton, Finset.sum_singleton]
              have hrhs :
                  ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
                    (if ({i, k} : Finset (Fin n)) = {a, b} then
                      2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0) =
                  2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) +
                    2 * fc f {b} ^ 2 * fc f {a} * sgn (x a) := by
                have h_i : ∀ i : Fin n,
                    (∑ k ∈ Finset.univ.erase i,
                      if ({i, k} : Finset (Fin n)) = {a, b} then
                        2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0) =
                    if i = a then 2 * fc f {b} ^ 2 * fc f {a} * sgn (x a)
                    else if i = b then 2 * fc f {a} ^ 2 * fc f {b} * sgn (x b)
                    else 0 := by
                  intro i
                  by_cases hia : i = a
                  · subst hia; rw [if_pos rfl]
                    calc ∑ k ∈ Finset.univ.erase i,
                          (if ({i, k} : Finset (Fin n)) = {i, b} then _ else 0)
                        = ∑ k ∈ Finset.univ.erase i,
                            (if k = b then 2 * fc f {b} ^ 2 * fc f {i} * sgn (x i) else 0) := by
                          refine Finset.sum_congr rfl fun k hk => ?_
                          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
                          by_cases hkb : k = b
                          · subst hkb; simp
                          · have hne : ({i, k} : Finset (Fin n)) ≠ {i, b} := by
                              intro heq
                              have : k ∈ ({i, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
                              simp [hki, hkb] at this
                            simp [hkb, hne]
                      _ = _ := by
                          rw [Finset.sum_ite_eq']
                          simp [Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩]
                  · rw [if_neg hia]
                    by_cases hib : i = b
                    · subst hib; rw [if_pos rfl]
                      calc ∑ k ∈ Finset.univ.erase i,
                            (if ({i, k} : Finset (Fin n)) = {a, i} then _ else 0)
                          = ∑ k ∈ Finset.univ.erase i,
                              (if k = a then 2 * fc f {a} ^ 2 * fc f {i} * sgn (x i) else 0) := by
                            refine Finset.sum_congr rfl fun k hk => ?_
                            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
                            by_cases hka : k = a
                            · subst hka; simp [Finset.pair_comm]
                            · have hne : ({i, k} : Finset (Fin n)) ≠ {a, i} := by
                                intro heq
                                have : k ∈ ({a, i} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
                                simp [hki, hka] at this
                              simp [hka, hne]
                        _ = _ := by
                            rw [Finset.sum_ite_eq']
                            simp [Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩]
                    · rw [if_neg hib]
                      refine Finset.sum_eq_zero fun k _ => ?_
                      have hne : ({i, k} : Finset (Fin n)) ≠ {a, b} := by
                        intro heq
                        have : i ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i _
                        simp [hia, hib] at this
                      rw [if_neg hne]
                simp_rw [h_i]
                have ha_b : (∑ i : Fin n,
                    if i = a then 2 * fc f {b} ^ 2 * fc f {a} * sgn (x a)
                    else if i = b then 2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) else 0) =
                    (∑ i : Fin n, if i = a then 2 * fc f {b} ^ 2 * fc f {a} * sgn (x a) else 0) +
                    (∑ i : Fin n, if i = a then 0 else if i = b then 2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) else 0) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  split_ifs <;> ring
                rw [ha_b]
                have hsum_a : (∑ i : Fin n, if i = a then 2 * fc f {b} ^ 2 * fc f {a} * sgn (x a) else 0) =
                    2 * fc f {b} ^ 2 * fc f {a} * sgn (x a) := by simp
                have hsum_b : (∑ i : Fin n, if i = a then 0 else if i = b then 2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) else 0) =
                    2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) := by
                  have hsub : ∀ i : Fin n,
                      (if i = a then (0 : ℝ) else if i = b then 2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) else 0) =
                      if i = b then 2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) else 0 := by
                    intro i
                    by_cases hia : i = a
                    · subst hia; simp [hab]
                    · simp [hia]
                  simp_rw [hsub]; simp
                rw [hsum_a, hsum_b]; ring
              rw [hrhs]
            calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                  ∑ k ∈ A, ∑ i ∈ A.erase k, 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i)
                = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                    ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
                      if ({i, k} : Finset (Fin n)) = A then 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0 :=
                  Finset.sum_congr rfl hswap
              _ = ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
                    ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                      if ({i, k} : Finset (Fin n)) = A then 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0 := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
                    2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_
                  have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
                  have heq_ite : (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                      if ({i, k} : Finset (Fin n)) = A then 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0) =
                      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                        if A = {i, k} then 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0 := by
                    refine Finset.sum_congr rfl fun A _ => ?_
                    by_cases hAik : A = {i, k}
                    · simp [hAik]
                    · simp [hAik, Ne.symm hAik]
                  rw [heq_ite, Finset.sum_ite_eq']
                  simp [Finset.card_pair hki]
        _ = ∑ i : Fin n, (2 * (W1 f - fc f {i} ^ 2)) * fc f {i} * sgn (x i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hsum_er : ∑ k ∈ Finset.univ.erase i, fc f {k} ^ 2 = W1 f - fc f {i} ^ 2 := by
              unfold W1
              have := Finset.add_sum_erase Finset.univ (fun k => fc f {k} ^ 2) (Finset.mem_univ i)
              linarith
            calc ∑ k ∈ Finset.univ.erase i, 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i)
                = (2 * ∑ k ∈ Finset.univ.erase i, fc f {k} ^ 2) * fc f {i} * sgn (x i) := by
                  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              _ = (2 * (W1 f - fc f {i} ^ 2)) * fc f {i} * sgn (x i) := by rw [hsum_er]
    rw [hsum_k]
    unfold deg1Part
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hdeg3_term :
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∑ k ∈ Finset.univ \ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
        (6 * ∏ m ∈ B, fc f {m}) * chi B x := by
    have hterm_B : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∀ k ∈ Finset.univ \ A,
          (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
            (2 * ∏ m ∈ insert k A, fc f {m}) * chi (insert k A) x := by
      intro A _ k hk
      have hkA : k ∉ A := (Finset.mem_sdiff.mp hk).2
      rw [Finset.prod_insert hkA]
      have hchi : chi (insert k A) x = sgn (x k) * chi A x := by
        simp [chi, Finset.prod_insert hkA]
      rw [hchi]; ring
    have hsum_ins :
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ∑ k ∈ Finset.univ \ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            ∑ k ∈ Finset.univ \ A,
              if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0 := by
      have hsub : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            ∑ k ∈ Finset.univ \ A,
              if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) =
          ∑ k ∈ Finset.univ \ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) := by
        intro A hA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkA : k ∉ A := (Finset.mem_sdiff.mp hk).2
        have hcard : (insert k A).card = 3 := by rw [Finset.card_insert_of_notMem hkA, hA]
        have heq_ite : (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) =
            ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
              if B = insert k A then (2 * ∏ m ∈ insert k A, fc f {m}) * chi (insert k A) x else 0 := by
          refine Finset.sum_congr rfl fun B _ => ?_
          by_cases hB : B = insert k A
          · subst hB; simp
          · simp [hB, Ne.symm hB]
        rw [heq_ite, Finset.sum_ite_eq']
        simp only [Finset.mem_filter, Finset.mem_univ, hcard, and_self, ite_true]
        exact (hterm_B A (by simpa using hA) k hk).symm
      calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            ∑ k ∈ Finset.univ \ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k))
          = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
                ∑ k ∈ Finset.univ \ A,
                  if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0 :=
            Finset.sum_congr rfl fun A hA => (hsub A hA).symm
        _ = _ := Finset.sum_comm
    rw [hsum_ins]
    refine Finset.sum_congr rfl fun B hB => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    have hcount :
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ∑ k ∈ Finset.univ \ A,
            (if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) =
        ∑ k ∈ B, (2 * ∏ m ∈ B, fc f {m}) * chi B x := by
      have hswap :
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            ∑ k ∈ Finset.univ \ A,
              if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) =
          ∑ k : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            if k ∉ A ∧ insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0 := by
        calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              ∑ k ∈ Finset.univ \ A,
                (if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0)
            = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                ∑ k : Fin n,
                  if k ∉ A ∧ insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0 := by
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [← Finset.sum_filter]
              have hf1 : (Finset.univ \ A).filter (fun k => insert k A = B) =
                  Finset.univ.filter (fun k => k ∉ A ∧ insert k A = B) := by
                ext k; simp [and_comm]
              rw [Finset.sum_filter]
              have hf2 :
                  (∑ k ∈ Finset.univ \ A,
                    if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) =
                  ∑ k ∈ (Finset.univ \ A).filter (fun k => insert k A = B),
                    (2 * ∏ m ∈ B, fc f {m}) * chi B x := by
                rw [Finset.sum_filter]
              rw [hf2, hf1, Finset.sum_filter]
          _ = _ := Finset.sum_comm
      rw [hswap]
      have h_each : ∀ k : Fin n,
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            if k ∉ A ∧ insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) =
          if k ∈ B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0 := by
        intro k
        by_cases hkB : k ∈ B
        · rw [if_pos hkB]
          have huniq : ∀ A : Finset (Fin n),
              (k ∉ A ∧ insert k A = B) ↔ A = B.erase k := by
            intro A
            constructor
            · rintro ⟨hkA, rfl⟩
              exact (Finset.erase_insert hkA).symm
            · rintro rfl
              exact ⟨Finset.notMem_erase k B, Finset.insert_erase hkB⟩
          have hcard_er : (B.erase k).card = 2 := by
            rw [Finset.card_erase_of_mem hkB, hB]
          calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                (if k ∉ A ∧ insert k A = B then _ else 0)
              = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                  (if A = B.erase k then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) := by
                refine Finset.sum_congr rfl fun A _ => ?_
                by_cases hAe : A = B.erase k
                · have hkA : k ∉ A ∧ insert k A = B := (huniq A).mpr hAe
                  rw [if_pos hkA, if_pos hAe]
                · have hne : ¬ (k ∉ A ∧ insert k A = B) := fun h => hAe ((huniq A).mp h)
                  rw [if_neg hne, if_neg hAe]
            _ = _ := by
                rw [Finset.sum_ite_eq']
                simp [hcard_er]
        · rw [if_neg hkB]
          refine Finset.sum_eq_zero fun A _ => ?_
          have hne : ¬ (k ∉ A ∧ insert k A = B) := by
            rintro ⟨_, heq⟩
            exact hkB (heq ▸ Finset.mem_insert_self k A)
          rw [if_neg hne]
      simp_rw [h_each, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext k; simp) fun _ _ => rfl
    rw [hcount, Finset.sum_const, hB, nsmul_eq_mul]
    push_cast
    ring
  rw [← add_assoc, hdeg1_term, hdeg3_term]

private lemma sum_prod_card3_le {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    6 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3), ∏ m ∈ S, w m ≤
      (∑ i : Fin n, w i) ^ 3 := by
  have hsum3 : (∑ i : Fin n, w i) ^ 3 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, w i * w j * w k := by
    simp only [pow_three, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [hsum3]
  have hsub :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        (6 * ∏ m ∈ S, w m) ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if ({i, j, k} : Finset (Fin n)) = S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then w i * w j * w k else 0 := by
    refine Finset.sum_le_sum fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
    have hprod : ∏ m ∈ ({a, b, c} : Finset (Fin n)), w m = w a * w b * w c := by
      rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
      ring
    -- Sum over all (i,j,k) is >= the 6 explicit permutations of (a,b,c)
    let T : Finset (Fin n × Fin n × Fin n) :=
      Finset.univ.filter (fun p =>
        ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = {a, b, c} ∧
          p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)
    let perms : Finset (Fin n × Fin n × Fin n) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hperms_sub : perms ⊆ T := by
      intro p hp
      simp only [perms, Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, hab, hac, hbc⟩
      · exact ⟨by ext z; simp; tauto, hac, hab, hbc.symm⟩
      · exact ⟨by ext z; simp; tauto, hab.symm, hbc, hac⟩
      · exact ⟨by ext z; simp; tauto, hbc, hab.symm, hac.symm⟩
      · exact ⟨by ext z; simp; tauto, hac.symm, hbc.symm, hab⟩
      · exact ⟨by ext z; simp; tauto, hbc.symm, hac.symm, hab.symm⟩
    have hperms_card : perms.card = 6 := by
      dsimp [perms]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    have hsum_perms : ∑ p ∈ perms, w p.1 * w p.2.1 * w p.2.2 = 6 * (w a * w b * w c) := by
      dsimp [perms]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
          Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] <;>
        simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm] <;> ring
    have hle_T : ∑ p ∈ perms, w p.1 * w p.2.1 * w p.2.2 ≤ ∑ p ∈ T, w p.1 * w p.2.1 * w p.2.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hperms_sub fun p _ _ =>
        mul_nonneg (mul_nonneg (hw p.1) (hw p.2.1)) (hw p.2.2)
    have hT_eq : ∑ p ∈ T, w p.1 * w p.2.1 * w p.2.2 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if ({i, j, k} : Finset (Fin n)) = {a, b, c} ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
            w i * w j * w k else 0 := by
      dsimp [T]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
    linarith [hprod, hsum_perms, hle_T, hT_eq]
  have hswap :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (if ({i, j, k} : Finset (Fin n)) = S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
            w i * w j * w k else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, w i * w j * w k := by
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (if ({i, j, k} : Finset (Fin n)) = S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
              w i * w j * w k else 0)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
              (if ({i, j, k} : Finset (Fin n)) = S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
                w i * w j * w k else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, w i * w j * w k := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => ?_
          by_cases hdist : i ≠ j ∧ i ≠ k ∧ j ≠ k
          · have hcard : ({i, j, k} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.1]),
                  Finset.card_pair hdist.2.2]
            have heq : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
                if ({i, j, k} : Finset (Fin n)) = S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
                  w i * w j * w k else 0) =
                ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
                  if S = {i, j, k} then w i * w j * w k else 0 := by
              refine Finset.sum_congr rfl fun S _ => ?_
              by_cases hS : S = {i, j, k}
              · simp [hS, hdist]
              · simp [hS, Ne.symm hS]
            rw [heq, Finset.sum_ite_eq']
            simp [hcard]
          · have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
                (if ({i, j, k} : Finset (Fin n)) = S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
                  w i * w j * w k else 0) = 0 := by
              refine Finset.sum_eq_zero fun S _ => ?_
              simp [hdist]
            rw [h0]
            exact mul_nonneg (mul_nonneg (hw i) (hw j)) (hw k)
  rw [Finset.mul_sum]
  exact le_trans hsub hswap

private lemma sum_prod_card5_le {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    120 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5), ∏ m ∈ S, w m ≤
      (∑ i : Fin n, w i) ^ 5 := by
  -- Use `Finset.univ.filter (card = 5)` via choosing a 5-element ordered tuple
  -- Notice `S.card = 5` implies `120 * ∏ m ∈ S, w m ≤ ∑ a ∈ S, ∑ b ∈ S.erase a, ...`
  have h120_S : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
      120 * ∏ m ∈ S, w m =
        ∑ i₁ ∈ S, ∑ i₂ ∈ S.erase i₁, ∑ i₃ ∈ (S.erase i₁).erase i₂,
          ∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
            ∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄,
              w i₁ * w i₂ * w i₃ * w i₄ * w i₅ := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hprod_eq : ∀ i₁ ∈ S, ∀ i₂ ∈ S.erase i₁, ∀ i₃ ∈ (S.erase i₁).erase i₂,
        ∀ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
        ∀ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄,
          w i₁ * w i₂ * w i₃ * w i₄ * w i₅ = ∏ m ∈ S, w m := by
      intro i₁ h1 i₂ h2 i₃ h3 i₄ h4 i₅ h5
      have h5' := h5
      have hS5 : ((((S.erase i₁).erase i₂).erase i₃).erase i₄).card = 1 := by
        rw [Finset.card_erase_of_mem h4, Finset.card_erase_of_mem h3,
            Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, hS]
      have hS5_eq : (((S.erase i₁).erase i₂).erase i₃).erase i₄ = {i₅} := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hS5
        rw [hz] at h5'
        rw [Finset.mem_singleton] at h5'
        rw [hz, h5']
      have h12 : i₁ ≠ i₂ := (Finset.mem_erase.mp h2).1.symm
      have h13 : i₁ ≠ i₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp h3).2).1.symm
      have h23 : i₂ ≠ i₃ := (Finset.mem_erase.mp h3).1.symm
      have h14 : i₁ ≠ i₄ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h4).2).2).1.symm
      have h24 : i₂ ≠ i₄ := (Finset.mem_erase.mp (Finset.mem_erase.mp h4).2).1.symm
      have h34 : i₃ ≠ i₄ := (Finset.mem_erase.mp h4).1.symm
      have h15 : i₁ ≠ i₅ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h5).2).2).2).1.symm
      have h25 : i₂ ≠ i₅ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h5).2).2).1.symm
      have h35 : i₃ ≠ i₅ := (Finset.mem_erase.mp (Finset.mem_erase.mp h5).2).1.symm
      have h45 : i₄ ≠ i₅ := (Finset.mem_erase.mp h5).1.symm
      have hS_ins : S = insert i₁ (insert i₂ (insert i₃ (insert i₄ {i₅}))) := by
        rw [← hS5_eq, Finset.insert_erase h4, Finset.insert_erase h3,
            Finset.insert_erase h2, Finset.insert_erase h1]
      conv_rhs => rw [hS_ins]
      rw [Finset.prod_insert (by simp [h12, h13, h14, h15]),
          Finset.prod_insert (by simp [h23, h24, h25]),
          Finset.prod_insert (by simp [h34, h35]),
          Finset.prod_insert (by simp [h45]),
          Finset.prod_singleton]
      ring
    have hstep5 : ∀ i₁ ∈ S, ∀ i₂ ∈ S.erase i₁, ∀ i₃ ∈ (S.erase i₁).erase i₂,
        ∀ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
        (∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄,
          w i₁ * w i₂ * w i₃ * w i₄ * w i₅) = ∏ m ∈ S, w m := by
      intro i₁ h1 i₂ h2 i₃ h3 i₄ h4
      have hcard5 : ((((S.erase i₁).erase i₂).erase i₃).erase i₄).card = 1 := by
        rw [Finset.card_erase_of_mem h4, Finset.card_erase_of_mem h3,
            Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, hS]
      calc ∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄, w i₁ * w i₂ * w i₃ * w i₄ * w i₅
          = ∑ _i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄, ∏ m ∈ S, w m :=
            Finset.sum_congr rfl fun i₅ h5 => hprod_eq i₁ h1 i₂ h2 i₃ h3 i₄ h4 i₅ h5
        _ = ∏ m ∈ S, w m := by rw [Finset.sum_const, hcard5, one_nsmul]
    have hstep4 : ∀ i₁ ∈ S, ∀ i₂ ∈ S.erase i₁, ∀ i₃ ∈ (S.erase i₁).erase i₂,
        (∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
          ∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄,
            w i₁ * w i₂ * w i₃ * w i₄ * w i₅) = 2 * ∏ m ∈ S, w m := by
      intro i₁ h1 i₂ h2 i₃ h3
      have hcard4 : (((S.erase i₁).erase i₂).erase i₃).card = 2 := by
        rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, hS]
      calc ∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃, _
          = ∑ _i₄ ∈ ((S.erase i₁).erase i₂).erase i₃, ∏ m ∈ S, w m :=
            Finset.sum_congr rfl fun i₄ h4 => hstep5 i₁ h1 i₂ h2 i₃ h3 i₄ h4
        _ = 2 * ∏ m ∈ S, w m := by rw [Finset.sum_const, hcard4, nsmul_eq_mul]; norm_num
    have hstep3 : ∀ i₁ ∈ S, ∀ i₂ ∈ S.erase i₁,
        (∑ i₃ ∈ (S.erase i₁).erase i₂,
          ∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
            ∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄,
              w i₁ * w i₂ * w i₃ * w i₄ * w i₅) = 6 * ∏ m ∈ S, w m := by
      intro i₁ h1 i₂ h2
      have hcard3 : ((S.erase i₁).erase i₂).card = 3 := by
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, hS]
      calc ∑ i₃ ∈ (S.erase i₁).erase i₂, _
          = ∑ _i₃ ∈ (S.erase i₁).erase i₂, (2 * ∏ m ∈ S, w m) :=
            Finset.sum_congr rfl fun i₃ h3 => hstep4 i₁ h1 i₂ h2 i₃ h3
        _ = 6 * ∏ m ∈ S, w m := by rw [Finset.sum_const, hcard3, nsmul_eq_mul]; ring
    have hstep2 : ∀ i₁ ∈ S,
        (∑ i₂ ∈ S.erase i₁, ∑ i₃ ∈ (S.erase i₁).erase i₂,
          ∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
            ∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄,
              w i₁ * w i₂ * w i₃ * w i₄ * w i₅) = 24 * ∏ m ∈ S, w m := by
      intro i₁ h1
      have hcard2 : (S.erase i₁).card = 4 := by rw [Finset.card_erase_of_mem h1, hS]
      calc ∑ i₂ ∈ S.erase i₁, _
          = ∑ _i₂ ∈ S.erase i₁, (6 * ∏ m ∈ S, w m) :=
            Finset.sum_congr rfl fun i₂ h2 => hstep3 i₁ h1 i₂ h2
        _ = 24 * ∏ m ∈ S, w m := by rw [Finset.sum_const, hcard2, nsmul_eq_mul]; ring
    calc 120 * ∏ m ∈ S, w m
        = 5 * (24 * ∏ m ∈ S, w m) := by ring
      _ = ∑ _i₁ ∈ S, (24 * ∏ m ∈ S, w m) := by rw [Finset.sum_const, hS, nsmul_eq_mul]; norm_num
      _ = ∑ i₁ ∈ S, _ := Finset.sum_congr rfl fun i₁ h1 => (hstep2 i₁ h1).symm
  rw [Finset.mul_sum]
  have hsum_rewrite :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5), 120 * ∏ m ∈ S, w m ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
          if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then
            w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 := by
    refine Finset.sum_le_sum fun S hS => ?_
    rw [h120_S S hS]
    -- Each tuple in the nested erase belongs to `Finset.univ` and has `{i₁,i₂,i₃,i₄,i₅} = S`
    have hS5 := (Finset.mem_filter.mp hS).2
    have hle1 : ∀ i₁ ∈ S, ∀ i₂ ∈ S.erase i₁, ∀ i₃ ∈ (S.erase i₁).erase i₂,
        ∀ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
        (∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄, w i₁ * w i₂ * w i₃ * w i₄ * w i₅) ≤
        ∑ i₅ : Fin n,
          if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 := by
      intro i₁ h1 i₂ h2 i₃ h3 i₄ h4
      have hcard5 : ((((S.erase i₁).erase i₂).erase i₃).erase i₄).card = 1 := by
        rw [Finset.card_erase_of_mem h4, Finset.card_erase_of_mem h3,
            Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, hS5]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard5
      have hz_mem : z ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄ := hz ▸ Finset.mem_singleton_self z
      have hS_ins : S = insert i₁ (insert i₂ (insert i₃ (insert i₄ {z}))) := by
        rw [← hz, Finset.insert_erase h4, Finset.insert_erase h3, Finset.insert_erase h2, Finset.insert_erase h1]
      have heq_set : ({i₁, i₂, i₃, i₄, z} : Finset (Fin n)) = S := hS_ins.symm
      rw [hz, Finset.sum_singleton]
      exact Finset.single_le_sum (f := fun i₅ =>
        if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0)
        (fun i₅ _ => by split_ifs <;> positivity [hw i₁, hw i₂, hw i₃, hw i₄, hw i₅])
        (Finset.mem_univ z) |>.trans_eq' (by simp [heq_set])
    have hif_nn : ∀ a b c d e : Fin n,
        0 ≤ if ({a, b, c, d, e} : Finset (Fin n)) = S then w a * w b * w c * w d * w e else 0 :=
      fun a b c d e => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw a) (hw b)) (hw c)) (hw d)) (hw e)
        · exact le_rfl
    calc ∑ i₁ ∈ S, ∑ i₂ ∈ S.erase i₁, ∑ i₃ ∈ (S.erase i₁).erase i₂,
          ∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
            ∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄, w i₁ * w i₂ * w i₃ * w i₄ * w i₅
        ≤ ∑ i₁ ∈ S, ∑ i₂ ∈ S.erase i₁, ∑ i₃ ∈ (S.erase i₁).erase i₂,
            ∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃, ∑ i₅ : Fin n,
              if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 :=
          Finset.sum_le_sum fun i₁ h1 => Finset.sum_le_sum fun i₂ h2 =>
            Finset.sum_le_sum fun i₃ h3 => Finset.sum_le_sum fun i₄ h4 => hle1 i₁ h1 i₂ h2 i₃ h3 i₄ h4
      _ ≤ ∑ i₁ ∈ S, ∑ i₂ ∈ S.erase i₁, ∑ i₃ ∈ (S.erase i₁).erase i₂,
            ∑ i₄ : Fin n, ∑ i₅ : Fin n,
              if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 :=
          Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ _ =>
            Finset.sum_le_sum fun i₃ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => hif_nn _ _ _ _ _)
      _ ≤ ∑ i₁ ∈ S, ∑ i₂ ∈ S.erase i₁, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
            if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 :=
          Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hif_nn _ _ _ _ _)
      _ ≤ ∑ i₁ ∈ S, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
            if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 :=
          Finset.sum_le_sum fun i₁ _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => hif_nn _ _ _ _ _)
      _ ≤ ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
            if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hif_nn _ _ _ _ _)
  have hswap :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
          (if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then
            w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0) ≤
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
        w i₁ * w i₂ * w i₃ * w i₄ * w i₅ := by
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
          ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
            (if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then
              w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0)
        = ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
              (if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then
                w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₃ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₄ _ => Finset.sum_comm
      _ ≤ ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
            w i₁ * w i₂ * w i₃ * w i₄ * w i₅ := by
          refine Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ _ =>
            Finset.sum_le_sum fun i₃ _ => Finset.sum_le_sum fun i₄ _ => Finset.sum_le_sum fun i₅ _ => ?_
          by_cases hc : ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)).card = 5
          · have heq : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
                if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then
                  w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0) =
                ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
                  if S = {i₁, i₂, i₃, i₄, i₅} then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 := by
              refine Finset.sum_congr rfl fun S _ => ?_
              by_cases hS : S = {i₁, i₂, i₃, i₄, i₅}
              · simp [hS]
              · simp [hS, Ne.symm hS]
            rw [heq, Finset.sum_ite_eq']
            simp [hc]
          · have h0 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
                if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then
                  w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0) = 0 := by
              refine Finset.sum_eq_zero fun S hS => ?_
              have hS5 := (Finset.mem_filter.mp hS).2
              have hne : ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) ≠ S := fun h => hc (h ▸ hS5)
              rw [if_neg hne]
            rw [h0]
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw i₁) (hw i₂)) (hw i₃)) (hw i₄)) (hw i₅)
  have hsum5 : (∑ i : Fin n, w i) ^ 5 =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
        w i₁ * w i₂ * w i₃ * w i₄ * w i₅ := by
    simp only [show (5 : ℕ) = 4 + 1 by rfl, pow_succ, pow_two, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
      Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₄ _ =>
        Finset.sum_congr rfl fun i₅ _ => by ring
  rw [hsum5]
  exact le_trans hsum_rewrite hswap

theorem E_deg1Part_cube_mul_T_hiDegPart_le {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    |E (fun x => deg1Part f x ^ 3 * T ρ (hiDegPart f) x)| ≤
      |ρ| ^ 3 * (Real.sqrt 6 * W1 f * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) := by
  set L1 : (Fin n → Bool) → ℝ := deg1Part f
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have hfcL13 : ∀ S : Finset (Fin n),
      fc (fun x => L1 x ^ 3) S =
        if S.card = 1 then (3 * W1 f - 2 * ∑ i ∈ S, fc f {i} ^ 2) * ∑ i ∈ S, fc f {i}
        else if S.card = 3 then 6 * ∏ m ∈ S, fc f {m}
        else 0 := by
    intro S
    have hfun : (fun x => L1 x ^ 3) =
        fun x => (∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * chi {i} x) +
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            (6 * ∏ m ∈ B, fc f {m}) * chi B x := by
      funext x
      rw [deg1Part_cube_decomp f x]
      simp_rw [chi_singleton]
    have hfc_eq : fc (fun x => L1 x ^ 3) S =
        (∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * fc (chi {i}) S) +
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            (6 * ∏ m ∈ B, fc f {m}) * fc (chi B) S := by
      have hfc_add : ∀ g1 g2 : (Fin n → Bool) → ℝ,
          fc (fun x => g1 x + g2 x) S = fc g1 S + fc g2 S := by
        intro g1 g2; simp only [fc, add_mul, E_add]
      rw [hfun, hfc_add]
      congr 1
      · change E (fun x => (∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * chi {i} x) * chi S x) = _
        rw [show (fun x => (∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * chi {i} x) * chi S x) =
            fun x => ∑ i : Fin n, ((3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i}) * (chi {i} x * chi S x) by
          funext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring]
        rw [E_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [E_smul]; rfl
      · change E (fun x => (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            (6 * ∏ m ∈ B, fc f {m}) * chi B x) * chi S x) = _
        rw [show (fun x => (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            (6 * ∏ m ∈ B, fc f {m}) * chi B x) * chi S x) =
            fun x => ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
              (6 * ∏ m ∈ B, fc f {m}) * (chi B x * chi S x) by
          funext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun B _ => by ring]
        rw [E_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [E_smul]; rfl
    rw [hfc_eq]
    simp_rw [fc_chi]
    by_cases h1 : S.card = 1
    · rw [if_pos h1]
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hs1 : (∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} *
          (if ({i} : Finset (Fin n)) = {a} then 1 else 0)) =
          (3 * W1 f - 2 * fc f {a} ^ 2) * fc f {a} := by
        have : ∀ i : Fin n,
            (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (if ({i} : Finset (Fin n)) = {a} then 1 else 0) =
            if i = a then (3 * W1 f - 2 * fc f {a} ^ 2) * fc f {a} else 0 := by
          intro i
          by_cases hia : i = a
          · subst hia; simp
          · have hne : ({i} : Finset (Fin n)) ≠ {a} := by simpa using hia
            simp [hia, hne]
        simp_rw [this]; simp
      have hs3 : (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          (6 * ∏ m ∈ B, fc f {m}) * (if B = {a} then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun B hB => ?_
        have hB3 := (Finset.mem_filter.mp hB).2
        have hne : B ≠ {a} := fun h => by rw [h] at hB3; simp at hB3
        simp [hne]
      rw [hs1, hs3, add_zero, Finset.sum_singleton, Finset.sum_singleton]
    · rw [if_neg h1]
      have hs1 : (∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} *
          (if ({i} : Finset (Fin n)) = S then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : ({i} : Finset (Fin n)) ≠ S := fun h => h1 (h ▸ Finset.card_singleton i)
        simp [hne]
      rw [hs1, zero_add]
      by_cases h3 : S.card = 3
      · rw [if_pos h3]
        have heq : (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            (6 * ∏ m ∈ B, fc f {m}) * (if B = S then 1 else 0)) =
            ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
              if B = S then 6 * ∏ m ∈ S, fc f {m} else 0 := by
          refine Finset.sum_congr rfl fun B _ => ?_
          split_ifs with hBS
          · subst hBS; ring
          · ring
        rw [heq, Finset.sum_ite_eq']
        simp [h3]
      · rw [if_neg h3]
        refine Finset.sum_eq_zero fun B hB => ?_
        have hB3 := (Finset.mem_filter.mp hB).2
        have hne : B ≠ S := fun h => h3 (h ▸ hB3)
        simp [hne]
  have hE_eq : E (fun x => L1 x ^ 3 * R x) =
      ρ ^ 3 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        (6 * ∏ m ∈ S, fc f {m}) * fc f S := by
    rw [plancherel]
    have hterm : ∀ S : Finset (Fin n),
        fc (fun x => L1 x ^ 3) S * fc R S =
          if S.card = 3 then ρ ^ 3 * ((6 * ∏ m ∈ S, fc f {m}) * fc f S) else 0 := by
      intro S
      rw [hfcL13 S]
      have hfcR : fc R S = if 2 ≤ S.card then ρ ^ S.card * fc f S else 0 := by
        dsimp [R]; rw [fc_T, fc_hiDegPart]; split_ifs <;> simp
      rw [hfcR]
      by_cases h3 : S.card = 3
      · have h1 : S.card ≠ 1 := by omega
        rw [if_neg h1, if_pos h3, if_pos h3, if_pos (by omega), h3]
        ring
      · rw [if_neg h3]
        by_cases h1 : S.card = 1
        · have hnot2 : ¬ (2 ≤ S.card) := by omega
          simp [h1, hnot2]
        · rw [if_neg h1, if_neg h3, zero_mul]
    simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  rw [hE_eq, abs_mul, abs_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3))
    (fun S => 6 * ∏ m ∈ S, fc f {m}) (fun S => fc f S)
  have hsum1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
      (6 * ∏ m ∈ S, fc f {m}) ^ 2 ≤ 6 * W1 f ^ 3 := by
    have hsq : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        (6 * ∏ m ∈ S, fc f {m}) ^ 2 =
        36 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          ∏ m ∈ S, fc f {m} ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [mul_pow, Finset.prod_pow]
      ring
    rw [hsq]
    have h6 := sum_prod_card3_le (fun i => fc f {i} ^ 2) (fun i => sq_nonneg _)
    have hW : ∑ i : Fin n, fc f {i} ^ 2 = W1 f := rfl
    rw [hW] at h6
    linarith
  have hsum2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
      fc f S ^ 2 ≤ remEnergy f := by
    unfold remEnergy
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    omega
  have habs_sum : |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
      (6 * ∏ m ∈ S, fc f {m}) * fc f S| ≤
      Real.sqrt 6 * W1 f * Real.sqrt (W1 f) * Real.sqrt (remEnergy f) := by
    have hW_nn : 0 ≤ W1 f := W1_nonneg f
    have hrem_nn : 0 ≤ remEnergy f := remEnergy_nonneg f
    rw [← Real.sqrt_sq_eq_abs]
    have hsq_le : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        (6 * ∏ m ∈ S, fc f {m}) * fc f S) ^ 2 ≤
        6 * W1 f ^ 3 * remEnergy f :=
      le_trans hcs (mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (by norm_num) (pow_nonneg hW_nn 3)))
    have hrhs_sq : (Real.sqrt 6 * W1 f * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) ^ 2 =
        6 * W1 f ^ 3 * remEnergy f := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hW_nn,
          Real.sq_sqrt hrem_nn]
      ring
    calc Real.sqrt ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          (6 * ∏ m ∈ S, fc f {m}) * fc f S) ^ 2)
        ≤ Real.sqrt (6 * W1 f ^ 3 * remEnergy f) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt ((Real.sqrt 6 * W1 f * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) ^ 2) := by
          rw [hrhs_sq]
      _ = Real.sqrt 6 * W1 f * Real.sqrt (W1 f) * Real.sqrt (remEnergy f) :=
          Real.sqrt_sq (by positivity)
  exact mul_le_mul_of_nonneg_left habs_sum (by positivity)

private lemma deg1Part_pow5_fc_support {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (∀ S : Finset (Fin n), S.card ≠ 1 → S.card ≠ 3 → S.card ≠ 5 →
      fc (fun x => deg1Part f x ^ 5) S = 0) ∧
    (∀ S : Finset (Fin n), S.card = 3 →
      |fc (fun x => deg1Part f x ^ 5) S| ≤ 60 * W1 f * |∏ m ∈ S, fc f {m}|) ∧
    (∀ S : Finset (Fin n), S.card = 5 →
      |fc (fun x => deg1Part f x ^ 5) S| ≤ 120 * |∏ m ∈ S, fc f {m}|) := by
  -- Use `L1^5 = L1^3 * L1^2 = (D1 + D3) * (W + Q2)`
  let D1 : (Fin n → Bool) → ℝ := fun x => ∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * chi {i} x
  let D3 : (Fin n → Bool) → ℝ := fun x =>
    ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3), (6 * ∏ m ∈ B, fc f {m}) * chi B x
  let Q2 : (Fin n → Bool) → ℝ := fun x =>
    ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2), (2 * ∏ m ∈ A, fc f {m}) * chi A x
  have hL15 : (fun x => deg1Part f x ^ 5) =
      fun x => W1 f * D1 x + W1 f * D3 x + D1 x * Q2 x + D3 x * Q2 x := by
    funext x
    have hL13 : deg1Part f x ^ 3 = D1 x + D3 x := by
      dsimp [D1, D3]
      rw [deg1Part_cube_decomp f x]
      simp_rw [chi_singleton]
    have hL12 : deg1Part f x ^ 2 = W1 f + Q2 x := by
      dsimp [Q2]
      exact deg1Part_sq_decomp f x
    calc deg1Part f x ^ 5 = deg1Part f x ^ 3 * deg1Part f x ^ 2 := by ring
      _ = (D1 x + D3 x) * (W1 f + Q2 x) := by rw [hL13, hL12]
      _ = W1 f * D1 x + W1 f * D3 x + D1 x * Q2 x + D3 x * Q2 x := by ring
  have hfc_WD1 : ∀ S : Finset (Fin n), S.card ≠ 1 → fc (fun x => W1 f * D1 x) S = 0 := by
    intro S hS1
    unfold fc; dsimp [D1]
    simp_rw [Finset.mul_sum, Finset.sum_mul, E_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : E (fun x => chi {i} x * chi S x) = 0 := by
      rw [E_chi_mul_chi]; simp [show ({i} : Finset (Fin n)) ≠ S from fun h => hS1 (h ▸ Finset.card_singleton i)]
    have hmul : E (fun x => W1 f * ((3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * chi {i} x) * chi S x) =
        W1 f * ((3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i}) * E (fun x => chi {i} x * chi S x) := by
      rw [← E_smul]
      congr 1; funext x; ring
    rw [hmul, h0, mul_zero]
  have hfc_WD3 : ∀ S : Finset (Fin n),
      fc (fun x => W1 f * D3 x) S = if S.card = 3 then 6 * W1 f * ∏ m ∈ S, fc f {m} else 0 := by
    intro S
    change E (fun x => (W1 f * D3 x) * chi S x) = _
    dsimp [D3]
    have hsum : E (fun x => W1 f * (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
        (6 * ∏ m ∈ B, fc f {m}) * chi B x) * chi S x) =
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          W1 f * (6 * ∏ m ∈ B, fc f {m}) * E (fun x => chi B x * chi S x) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, E_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [← E_smul]
      congr 1; funext x; ring
    rw [hsum]
    by_cases h3 : S.card = 3
    · rw [if_pos h3]
      have heq : (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          W1 f * (6 * ∏ m ∈ B, fc f {m}) * E (fun x => chi B x * chi S x)) =
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            if B = S then 6 * W1 f * ∏ m ∈ S, fc f {m} else 0 := by
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [E_chi_mul_chi]
        by_cases hBS : B = S
        · subst hBS; simp; ring
        · rw [if_neg hBS, mul_zero, if_neg hBS]
      rw [heq, Finset.sum_ite_eq']
      simp [h3]
    · rw [if_neg h3]
      refine Finset.sum_eq_zero fun B hB => ?_
      have hB3 := (Finset.mem_filter.mp hB).2
      have hne : B ≠ S := fun h => h3 (h ▸ hB3)
      rw [E_chi_mul_chi, if_neg hne, mul_zero]
  have hsymm_card : ∀ (A B : Finset (Fin n)),
      (symmDiff A B).card = A.card + B.card - 2 * (A ∩ B).card := by
    intro A B
    have := Finset.card_sdiff_add_card_inter A B
    have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := symmDiff_def A B
    have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
    rw [hsd, Finset.card_union_of_disjoint hdisj]
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at h2
    omega
  have hfc_D1Q2 : ∀ S : Finset (Fin n),
      fc (fun x => D1 x * Q2 x) S =
        ∑ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          if symmDiff {i} A = S then
            (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
    intro S
    change E (fun x => (D1 x * Q2 x) * chi S x) = _
    dsimp [D1, Q2]
    have hexp : (fun x => (∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * chi {i} x) *
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          (2 * ∏ m ∈ A, fc f {m}) * chi A x) * chi S x) =
        fun x => ∑ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ((3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ A, fc f {m})) *
            (chi (symmDiff {i} A) x * chi S x) := by
      funext x
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← chi_mul_chi]
      ring
    rw [hexp, E_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [E_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [E_smul, E_chi_mul_chi]
    by_cases hEq : symmDiff {i} A = S
    · rw [if_pos hEq, if_pos hEq, mul_one]
    · rw [if_neg hEq, if_neg hEq, mul_zero]
  have hfc_D3Q2 : ∀ S : Finset (Fin n),
      fc (fun x => D3 x * Q2 x) S =
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            if symmDiff B A = S then
              (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
    intro S
    change E (fun x => (D3 x * Q2 x) * chi S x) = _
    dsimp [D3, Q2]
    have hexp : (fun x => (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          (6 * ∏ m ∈ B, fc f {m}) * chi B x) *
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          (2 * ∏ m ∈ A, fc f {m}) * chi A x) * chi S x) =
        fun x => ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            ((6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m})) *
              (chi (symmDiff B A) x * chi S x) := by
      funext x
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← chi_mul_chi]
      ring
    rw [hexp, E_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [E_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [E_smul, E_chi_mul_chi]
    by_cases hEq : symmDiff B A = S
    · rw [if_pos hEq, if_pos hEq, mul_one]
    · rw [if_neg hEq, if_neg hEq, mul_zero]
  have hfc_all : ∀ S : Finset (Fin n),
      fc (fun x => deg1Part f x ^ 5) S =
        fc (fun x => W1 f * D1 x) S + fc (fun x => W1 f * D3 x) S +
          fc (fun x => D1 x * Q2 x) S + fc (fun x => D3 x * Q2 x) S := by
    intro S
    rw [hL15]
    simp only [fc, add_mul, E_add]
  refine ⟨?_, ?_, ?_⟩
  · intro S hS1 hS3 hS5
    rw [hfc_all S, hfc_WD1 S hS1, hfc_WD3 S, if_neg hS3, hfc_D1Q2 S, hfc_D3Q2 S]
    have hd1q2 : ∑ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        (if symmDiff {i} A = S then
          (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ A, fc f {m}) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun A hA => ?_
      have hA2 := (Finset.mem_filter.mp hA).2
      have hne : symmDiff {i} A ≠ S := by
        intro heq
        have hc := hsymm_card {i} A
        rw [heq, Finset.card_singleton, hA2] at hc
        have hinter : ({i} ∩ A).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.card_singleton i)
        omega
      rw [if_neg hne]
    have hd3q2 : ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          (if symmDiff B A = S then
            (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) = 0 := by
      refine Finset.sum_eq_zero fun B hB => Finset.sum_eq_zero fun A hA => ?_
      have hB3 := (Finset.mem_filter.mp hB).2
      have hA2 := (Finset.mem_filter.mp hA).2
      have hne : symmDiff B A ≠ S := by
        intro heq
        have hc := hsymm_card B A
        rw [heq, hB3, hA2] at hc
        have hinter : (B ∩ A).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans_eq hA2
        omega
      rw [if_neg hne]
    rw [hd1q2, hd3q2]; ring
  · intro S hS3
    rw [hfc_all S, hfc_WD1 S (by omega), hfc_WD3 S, if_pos hS3, hfc_D1Q2 S, hfc_D3Q2 S, zero_add]
    have hd1q2 :
        ∑ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          (if symmDiff {i} A = S then
            (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ A, fc f {m}) else 0) =
        ∑ i ∈ S, 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} := by
      have h1 : ∀ i : Fin n,
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            if symmDiff {i} A = S then
              (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ A, fc f {m}) else 0) =
          if i ∈ S then 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} else 0 := by
        intro i
        by_cases hiS : i ∈ S
        · rw [if_pos hiS]
          have huniq : ∀ A : Finset (Fin n), A.card = 2 →
              (symmDiff {i} A = S ↔ A = S.erase i) := by
            intro A hA2
            constructor
            · intro heq
              have hcard := hsymm_card {i} A
              rw [heq, hS3, Finset.card_singleton, hA2] at hcard
              have hinter0 : ({i} ∩ A).card = 0 := by
                have := (Finset.card_le_card (@Finset.inter_subset_left _ _ {i} A)).trans_eq (Finset.card_singleton i)
                omega
              have hiA : i ∉ A := by
                intro hmem
                have : i ∈ {i} ∩ A := Finset.mem_inter.mpr ⟨Finset.mem_singleton_self i, hmem⟩
                rw [Finset.card_eq_zero.mp hinter0] at this
                exact absurd this (Finset.notMem_empty i)
              have hS_ins : S = insert i A := by
                rw [← heq, symmDiff_def]
                ext z
                simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
                by_cases hzi : z = i <;> simp [hzi, hiA]
              rw [hS_ins, Finset.erase_insert hiA]
            · rintro rfl
              rw [symmDiff_def]
              ext z
              simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
              by_cases hzi : z = i <;> simp [hzi, hiS]
          have hcard_er : (S.erase i).card = 2 := by rw [Finset.card_erase_of_mem hiS, hS3]
          have hprod_er : fc f {i} * ∏ m ∈ S.erase i, fc f {m} = ∏ m ∈ S, fc f {m} := by
            conv_rhs => rw [← Finset.insert_erase hiS, Finset.prod_insert (Finset.notMem_erase i S)]
          calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                (if symmDiff {i} A = S then _ else 0)
              = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                  if A = S.erase i then 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} else 0 := by
                refine Finset.sum_congr rfl fun A hA => ?_
                have hA2 := (Finset.mem_filter.mp hA).2
                by_cases hAe : A = S.erase i
                · have heq := (huniq A hA2).mpr hAe
                  rw [if_pos heq, if_pos hAe, hAe]
                  calc (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ S.erase i, fc f {m})
                      = 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * (fc f {i} * ∏ m ∈ S.erase i, fc f {m}) := by ring
                    _ = 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} := by rw [hprod_er]
                · have hne : symmDiff {i} A ≠ S := fun h => hAe ((huniq A hA2).mp h)
                  rw [if_neg hne, if_neg hAe]
            _ = _ := by rw [Finset.sum_ite_eq']; simp [hcard_er]
        · rw [if_neg hiS]
          refine Finset.sum_eq_zero fun A hA => ?_
          have hA2 := (Finset.mem_filter.mp hA).2
          have hne : symmDiff {i} A ≠ S := by
            intro heq
            have hc := hsymm_card {i} A
            rw [heq, hS3, Finset.card_singleton, hA2] at hc
            have hinter : ({i} ∩ A).card = 0 := by
              have := (Finset.card_le_card (@Finset.inter_subset_left _ _ {i} A)).trans_eq (Finset.card_singleton i)
              omega
            have hiA : i ∉ A := fun hmem => by
              have : i ∈ {i} ∩ A := Finset.mem_inter.mpr ⟨Finset.mem_singleton_self i, hmem⟩
              rw [Finset.card_eq_zero.mp hinter] at this
              exact absurd this (Finset.notMem_empty i)
            have him : i ∈ symmDiff {i} A := by simp [symmDiff_def, hiA]
            exact hiS (heq ▸ him)
          rw [if_neg hne]
      simp_rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
    have hd3q2 :
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            (if symmDiff B A = S then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
        ∑ u ∈ S, ∑ d ∈ Finset.univ \ S, 12 * fc f {d} ^ 2 * ∏ m ∈ S, fc f {m} := by
      -- `symmDiff B A = S` with `|B|=3, |A|=2, |S|=3` iff `|B ∩ A|=1`: `u ∈ S, d ∉ S, B = insert d (S.erase u), A = {u, d}`
      have hchar : ∀ B : Finset (Fin n), B.card = 3 → ∀ A : Finset (Fin n), A.card = 2 →
          symmDiff B A = S →
          ∃ u ∈ S, ∃ d ∈ Finset.univ \ S, B = insert d (S.erase u) ∧ A = {u, d} := by
        intro B hB3 A hA2 heq
        have hc := hsymm_card B A
        rw [heq, hS3, hB3, hA2] at hc
        have hBA1 : (B ∩ A).card = 1 := by omega
        obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hBA1
        have hdBA : d ∈ B ∩ A := hd_eq ▸ Finset.mem_singleton_self d
        have hdB : d ∈ B := (Finset.mem_inter.mp hdBA).1
        have hdA : d ∈ A := (Finset.mem_inter.mp hdBA).2
        have hdS : d ∉ S := by
          rw [← heq, symmDiff_def]
          simp [hdB, hdA]
        have hAer : (A.erase d).card = 1 := by rw [Finset.card_erase_of_mem hdA, hA2]
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hAer
        have huA : u ∈ A := Finset.erase_subset d A (hu_eq ▸ Finset.mem_singleton_self u)
        have hud : u ≠ d := by
          have := hu_eq ▸ Finset.mem_singleton_self u
          exact (Finset.mem_erase.mp this).1
        have huB : u ∉ B := by
          intro huB
          have : u ∈ B ∩ A := Finset.mem_inter.mpr ⟨huB, huA⟩
          rw [hd_eq, Finset.mem_singleton] at this
          exact hud this
        have huS : u ∈ S := by
          rw [← heq, symmDiff_def]
          simp [huA, huB]
        have hA_eq : A = {u, d} := by
          conv_lhs => rw [← Finset.insert_erase hdA, hu_eq]
          exact Finset.pair_comm d u
        have hB_eq : B = insert d (S.erase u) := by
          have hsub : insert d (S.erase u) ⊆ B := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_erase] at hz
            rcases hz with rfl | ⟨hzu, hzS⟩
            · exact hdB
            · rw [← heq, symmDiff_def] at hzS
              rcases Finset.mem_union.mp hzS with hzBA | hzAB
              · exact (Finset.mem_sdiff.mp hzBA).1
              · have hzA := (Finset.mem_sdiff.mp hzAB).1
                rw [hA_eq] at hzA
                simp [hzu] at hzA
                subst hzA
                exfalso
                exact (Finset.mem_sdiff.mp hzAB).2 hdB
          have hcard_eq : (insert d (S.erase u)).card = B.card := by
            have hd_not_er : d ∉ S.erase u := fun h => hdS (Finset.erase_subset u S h)
            rw [Finset.card_insert_of_notMem hd_not_er, Finset.card_erase_of_mem huS, hS3, hB3]
          exact (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge).symm
        exact ⟨u, huS, d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hdS⟩, hB_eq, hA_eq⟩
      have hterm_val : ∀ u ∈ S, ∀ d ∈ Finset.univ \ S,
          (6 * ∏ m ∈ insert d (S.erase u), fc f {m}) * (2 * ∏ m ∈ ({u, d} : Finset (Fin n)), fc f {m}) =
            12 * fc f {d} ^ 2 * ∏ m ∈ S, fc f {m} := by
        intro u hu d hd
        have hdS : d ∉ S := (Finset.mem_sdiff.mp hd).2
        have hd_er : d ∉ S.erase u := fun h => hdS (Finset.erase_subset u S h)
        have hud : u ≠ d := fun h => hdS (h ▸ hu)
        rw [Finset.prod_insert hd_er, Finset.prod_pair hud]
        have hprodS : fc f {u} * ∏ m ∈ S.erase u, fc f {m} = ∏ m ∈ S, fc f {m} := by
          conv_rhs => rw [← Finset.insert_erase hu, Finset.prod_insert (Finset.notMem_erase u S)]
        calc (6 * (fc f {d} * ∏ m ∈ S.erase u, fc f {m})) * (2 * (fc f {u} * fc f {d}))
            = 12 * fc f {d} ^ 2 * (fc f {u} * ∏ m ∈ S.erase u, fc f {m}) := by ring
          _ = 12 * fc f {d} ^ 2 * ∏ m ∈ S, fc f {m} := by rw [hprodS]
      -- Swap to sum over `(u, d) ∈ S × (univ \ S)`
      have huniq_pair : ∀ u₁ ∈ S, ∀ d₁ ∈ Finset.univ \ S, ∀ u₂ ∈ S, ∀ d₂ ∈ Finset.univ \ S,
          insert d₁ (S.erase u₁) = insert d₂ (S.erase u₂) → ({u₁, d₁} : Finset (Fin n)) = {u₂, d₂} →
          u₁ = u₂ ∧ d₁ = d₂ := by
        intro u₁ hu₁ d₁ hd₁ u₂ hu₂ d₂ hd₂ hB hA
        have hd₁S : d₁ ∉ S := (Finset.mem_sdiff.mp hd₁).2
        have hd₂S : d₂ ∉ S := (Finset.mem_sdiff.mp hd₂).2
        have hd₁_in : d₁ ∈ ({u₂, d₂} : Finset (Fin n)) := hA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d₁)
        have hd₁_eq : d₁ = d₂ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁_in
          rcases hd₁_in with rfl | rfl
          · exfalso; exact hd₁S hu₂
          · rfl
        subst hd₁_eq
        have hu₁_in : u₁ ∈ ({u₂, d₁} : Finset (Fin n)) := hA ▸ Finset.mem_insert_self u₁ _
        have hu₁_eq : u₁ = u₂ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_in
          rcases hu₁_in with rfl | rfl
          · rfl
          · exfalso; exact hd₁S hu₁
        exact ⟨hu₁_eq, rfl⟩
      have hsymm_pair : ∀ u ∈ S, ∀ d ∈ Finset.univ \ S,
          (insert d (S.erase u)).card = 3 ∧ ({u, d} : Finset (Fin n)).card = 2 ∧
            symmDiff (insert d (S.erase u)) {u, d} = S := by
        intro u hu d hd
        have hdS : d ∉ S := (Finset.mem_sdiff.mp hd).2
        have hd_er : d ∉ S.erase u := fun h => hdS (Finset.erase_subset u S h)
        have hud : u ≠ d := fun h => hdS (h ▸ hu)
        refine ⟨by rw [Finset.card_insert_of_notMem hd_er, Finset.card_erase_of_mem hu, hS3],
            Finset.card_pair hud, ?_⟩
        rw [symmDiff_def]
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_singleton]
        by_cases hzd : z = d
        · subst hzd; simp [hdS]
        · by_cases hzu : z = u
          · subst hzu; simp [hu, hud]
          · simp [hzd, hzu]
      -- Match each valid `(B, A)` with unique `(u, d)`
      have hsum_eq :
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              (if symmDiff B A = S then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
          ∑ u ∈ S, ∑ d ∈ Finset.univ \ S,
            ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
              ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                if B = insert d (S.erase u) ∧ A = {u, d} then
                  (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
        have hswap_all :
            ∑ u ∈ S, ∑ d ∈ Finset.univ \ S,
              ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
                ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                  (if B = insert d (S.erase u) ∧ A = {u, d} then
                    (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
            ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
              ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                ∑ u ∈ S, ∑ d ∈ Finset.univ \ S,
                  if B = insert d (S.erase u) ∧ A = {u, d} then
                    (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
          simp_rw [Finset.sum_comm (s := Finset.univ \ S)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ => ?_
          exact Finset.sum_comm
        rw [hswap_all]
        refine Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun A hA => ?_
        have hB3 := (Finset.mem_filter.mp hB).2
        have hA2 := (Finset.mem_filter.mp hA).2
        by_cases heq : symmDiff B A = S
        · rw [if_pos heq]
          obtain ⟨u₀, hu₀, d₀, hd₀, hB_eq, hA_eq⟩ := hchar B hB3 A hA2 heq
          have hsingle :
              (∑ u ∈ S, ∑ d ∈ Finset.univ \ S,
                if B = insert d (S.erase u) ∧ A = {u, d} then
                  (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
              ∑ u ∈ S, ∑ d ∈ Finset.univ \ S,
                if u = u₀ ∧ d = d₀ then
                  (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
            refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun d hd => ?_
            by_cases hud : u = u₀ ∧ d = d₀
            · rcases hud with ⟨rfl, rfl⟩
              simp [hB_eq, hA_eq]
            · have hne : ¬ (B = insert d (S.erase u) ∧ A = {u, d}) := by
                rintro ⟨h1, h2⟩
                exact hud (huniq_pair u hu d hd u₀ hu₀ d₀ hd₀ (h1.symm.trans hB_eq) (h2.symm.trans hA_eq))
              simp [hud, hne]
          rw [hsingle]
          have hsum_ud : (∑ u ∈ S, ∑ d ∈ Finset.univ \ S,
              if u = u₀ ∧ d = d₀ then
                (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
              (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) := by
            have hinner : ∀ u ∈ S,
                (∑ d ∈ Finset.univ \ S,
                  if u = u₀ ∧ d = d₀ then
                    (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
                if u = u₀ then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
              intro u _
              by_cases huu : u = u₀
              · subst huu; rw [if_pos rfl]
                have : ∀ d ∈ Finset.univ \ S,
                    (if u = u ∧ d = d₀ then
                      (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
                    if d = d₀ then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
                  intro d _; simp
                rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
                simp [hd₀]
              · rw [if_neg huu]
                exact Finset.sum_eq_zero fun d _ => by simp [huu]
            rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
            simp [hu₀]
          exact hsum_ud.symm
        · rw [if_neg heq]
          symm
          refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun d hd => ?_
          have hne : ¬ (B = insert d (S.erase u) ∧ A = {u, d}) := by
            rintro ⟨rfl, rfl⟩
            exact heq (hsymm_pair u hu d hd).2.2
          rw [if_neg hne]
      rw [hsum_eq]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hB3', hA2', _⟩ := hsymm_pair u hu d hd
      have hinner :
          (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              if B = insert d (S.erase u) ∧ A = {u, d} then
                (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
          (6 * ∏ m ∈ insert d (S.erase u), fc f {m}) * (2 * ∏ m ∈ ({u, d} : Finset (Fin n)), fc f {m}) := by
        have h1 : ∀ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              if B = insert d (S.erase u) ∧ A = {u, d} then
                (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
            if B = insert d (S.erase u) then
              (6 * ∏ m ∈ insert d (S.erase u), fc f {m}) * (2 * ∏ m ∈ ({u, d} : Finset (Fin n)), fc f {m})
            else 0 := by
          intro B _
          by_cases hBe : B = insert d (S.erase u)
          · subst hBe; rw [if_pos rfl]
            have : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                (if insert d (S.erase u) = insert d (S.erase u) ∧ A = {u, d} then
                  (6 * ∏ m ∈ insert d (S.erase u), fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
                if A = {u, d} then
                  (6 * ∏ m ∈ insert d (S.erase u), fc f {m}) * (2 * ∏ m ∈ ({u, d} : Finset (Fin n)), fc f {m})
                else 0 := by
              intro A _
              by_cases hAe : A = {u, d}
              · subst hAe; simp
              · simp [hAe]
            rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
            simp [hA2']
          · rw [if_neg hBe]
            exact Finset.sum_eq_zero fun A _ => by simp [hBe]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
        simp [hB3']
      rw [hinner, hterm_val u hu d hd]
    rw [hd1q2, hd3q2]
    -- Combine: `6 W1 + sum_{i ∈ S} 2 (3 W1 - 2 c_i^2) + sum_{u ∈ S} sum_{d ∉ S} 12 c_d^2`
    have hcomb :
        6 * W1 f * (∏ m ∈ S, fc f {m}) +
          (∑ i ∈ S, 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m}) +
          ∑ _u ∈ S, ∑ d ∈ Finset.univ \ S, 12 * fc f {d} ^ 2 * ∏ m ∈ S, fc f {m} =
        (60 * W1 f - 40 * ∑ i ∈ S, fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} := by
      have hS_c : ∑ _u ∈ S, (∑ d ∈ Finset.univ \ S, fc f {d} ^ 2) =
          3 * (W1 f - ∑ i ∈ S, fc f {i} ^ 2) := by
        have hW_split : W1 f = (∑ i ∈ S, fc f {i} ^ 2) + ∑ d ∈ Finset.univ \ S, fc f {d} ^ 2 := by
          unfold W1
          rw [← Finset.sum_union disjoint_sdiff_self_right,
              Finset.union_sdiff_of_subset (Finset.subset_univ S)]
        rw [Finset.sum_const, hS3, nsmul_eq_mul]
        push_cast
        linarith
      have hsum1 : ∑ i ∈ S, 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} =
          (18 * W1 f - 4 * ∑ i ∈ S, fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} := by
        have hex : ∀ i ∈ S, 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} =
            (6 * W1 f * ∏ m ∈ S, fc f {m}) - 4 * fc f {i} ^ 2 * ∏ m ∈ S, fc f {m} := fun i _ => by ring
        rw [Finset.sum_congr rfl hex, Finset.sum_sub_distrib, Finset.sum_const, hS3, nsmul_eq_mul]
        push_cast
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      have hsum2 : ∑ u ∈ S, ∑ d ∈ Finset.univ \ S, 12 * fc f {d} ^ 2 * ∏ m ∈ S, fc f {m} =
          (36 * W1 f - 36 * ∑ i ∈ S, fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} := by
        have hfac : ∑ u ∈ S, ∑ d ∈ Finset.univ \ S, 12 * fc f {d} ^ 2 * ∏ m ∈ S, fc f {m} =
            12 * (∑ u ∈ S, ∑ d ∈ Finset.univ \ S, fc f {d} ^ 2) * ∏ m ∈ S, fc f {m} := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfac, hS_c]
        ring
      rw [hsum1, hsum2]
      ring
    rw [hcomb, abs_mul]
    have hcoeff_bd : |60 * W1 f - 40 * ∑ i ∈ S, fc f {i} ^ 2| ≤ 60 * W1 f := by
      have hS_nn : 0 ≤ ∑ i ∈ S, fc f {i} ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hS_le : ∑ i ∈ S, fc f {i} ^ 2 ≤ W1 f := by
        unfold W1
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_mul_of_nonneg_right hcoeff_bd (abs_nonneg _)
  · intro S hS5
    rw [hfc_all S, hfc_WD1 S (by omega), hfc_WD3 S, if_neg (by omega), hfc_D1Q2 S, hfc_D3Q2 S]
    have hd1q2 :
        ∑ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          (if symmDiff {i} A = S then
            (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ A, fc f {m}) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun A hA => ?_
      have hA2 := (Finset.mem_filter.mp hA).2
      have hne : symmDiff {i} A ≠ S := by
        intro heq
        have hc := hsymm_card {i} A
        rw [heq, hS5, Finset.card_singleton, hA2] at hc
        omega
      rw [if_neg hne]
    rw [hd1q2, zero_add, zero_add, zero_add]
    -- `symmDiff B A = S` with `|B|=3, |A|=2, |S|=5` iff `B ⊆ S, A = S \ B`!
    have hchar5 : ∀ B : Finset (Fin n), B.card = 3 → ∀ A : Finset (Fin n), A.card = 2 →
        (symmDiff B A = S ↔ B ⊆ S ∧ A = S \ B) := by
      intro B hB3 A hA2
      constructor
      · intro heq
        have hc := hsymm_card B A
        rw [heq, hS5, hB3, hA2] at hc
        have hdisj : B ∩ A = ∅ := Finset.card_eq_zero.mp (by omega)
        have hBA : Disjoint B A := Finset.disjoint_iff_inter_eq_empty.mpr hdisj
        have hS_eq : B ∪ A = S := by
          rw [← heq, symmDiff_def, Finset.sdiff_eq_self_of_disjoint hBA,
              Finset.sdiff_eq_self_of_disjoint hBA.symm]
        refine ⟨hS_eq ▸ Finset.subset_union_left, ?_⟩
        rw [← hS_eq, Finset.union_sdiff_cancel_left hBA]
      · rintro ⟨hBS, rfl⟩
        rw [symmDiff_def]
        have hdisj : Disjoint B (S \ B) := disjoint_sdiff_self_right
        rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
            Finset.union_sdiff_of_subset hBS]
    have hterm5 : ∀ B : Finset (Fin n), B ⊆ S →
        (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ S \ B, fc f {m}) = 12 * ∏ m ∈ S, fc f {m} := by
      intro B hBS
      have hprod : (∏ m ∈ B, fc f {m}) * (∏ m ∈ S \ B, fc f {m}) = ∏ m ∈ S, fc f {m} := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hBS]
      calc (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ S \ B, fc f {m})
          = 12 * ((∏ m ∈ B, fc f {m}) * (∏ m ∈ S \ B, fc f {m})) := by ring
        _ = 12 * ∏ m ∈ S, fc f {m} := by rw [hprod]
    have hsum_B :
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            (if symmDiff B A = S then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
        ((S.powersetCard 3).card : ℝ) * (12 * ∏ m ∈ S, fc f {m}) := by
      have hinner : ∀ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            if symmDiff B A = S then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
          if B ∈ S.powersetCard 3 then 12 * ∏ m ∈ S, fc f {m} else 0 := by
        intro B hB
        have hB3 := (Finset.mem_filter.mp hB).2
        by_cases hBS : B ⊆ S
        · have hB_ps : B ∈ S.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨hBS, hB3⟩
          rw [if_pos hB_ps]
          have hSB2 : (S \ B).card = 2 := by
            have hcs := Finset.card_sdiff_add_card_inter S B
            rw [Finset.inter_eq_right.mpr hBS, hS5, hB3] at hcs
            omega
          have hcond : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              (if symmDiff B A = S then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
              if A = S \ B then 12 * ∏ m ∈ S, fc f {m} else 0 := by
            intro A hA
            have hA2 := (Finset.mem_filter.mp hA).2
            by_cases hAe : A = S \ B
            · have heq := (hchar5 B hB3 A hA2).mpr ⟨hBS, hAe⟩
              rw [if_pos heq, if_pos hAe, hAe, hterm5 B hBS]
            · have hne : symmDiff B A ≠ S := fun h => hAe ((hchar5 B hB3 A hA2).mp h).2
              rw [if_neg hne, if_neg hAe]
          rw [Finset.sum_congr rfl hcond, Finset.sum_ite_eq']
          simp [hSB2]
        · have hB_nps : B ∉ S.powersetCard 3 := fun h => hBS (Finset.mem_powersetCard.mp h).1
          rw [if_neg hB_nps]
          refine Finset.sum_eq_zero fun A hA => ?_
          have hA2 := (Finset.mem_filter.mp hA).2
          have hne : symmDiff B A ≠ S := fun h => hBS ((hchar5 B hB3 A hA2).mp h).1
          rw [if_neg hne]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      have hf_eq : (Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3)).filter
          (fun B => B ∈ S.powersetCard 3) = S.powersetCard 3 := by
        ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
        tauto
      rw [hf_eq, Finset.sum_const, nsmul_eq_mul]
    have hps_card : (S.powersetCard 3).card = 10 := by
      rw [Finset.card_powersetCard, hS5]
      decide
    rw [hsum_B, hps_card]
    push_cast
    rw [show (10 : ℝ) * (12 * ∏ m ∈ S, fc f {m}) = 120 * ∏ m ∈ S, fc f {m} by ring, abs_mul,
        abs_of_nonneg (by norm_num)]

theorem E_deg1Part_pow5_mul_T_hiDegPart_le {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (f : (Fin n → Bool) → ℝ) :
    |E (fun x => deg1Part f x ^ 5 * T ρ (hiDegPart f) x)| ≤
      ρ ^ 3 * (25 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) := by
  set L1 : (Fin n → Bool) → ℝ := deg1Part f
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have ⟨hsupp0, hsupp3, hsupp5⟩ := deg1Part_pow5_fc_support f
  have hfcR : ∀ S : Finset (Fin n),
      fc R S = if 2 ≤ S.card then ρ ^ S.card * fc f S else 0 := fun S => by
    dsimp [R]; rw [fc_T, fc_hiDegPart]; split_ifs <;> simp
  have hE_eq : E (fun x => L1 x ^ 5 * R x) =
      ρ ^ 3 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        fc (fun x => L1 x ^ 5) S * fc f S) +
      ρ ^ 5 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
        fc (fun x => L1 x ^ 5) S * fc f S) := by
    rw [plancherel]
    have hterm : ∀ S : Finset (Fin n),
        fc (fun x => L1 x ^ 5) S * fc R S =
          (if S.card = 3 then ρ ^ 3 * (fc (fun x => L1 x ^ 5) S * fc f S) else 0) +
          (if S.card = 5 then ρ ^ 5 * (fc (fun x => L1 x ^ 5) S * fc f S) else 0) := by
      intro S
      rw [hfcR S]
      by_cases h3 : S.card = 3
      · rw [if_pos (by omega), if_pos h3, if_neg (by omega), add_zero, h3]; ring
      · by_cases h5 : S.card = 5
        · rw [if_pos (by omega), if_neg h3, if_pos h5, zero_add, h5]; ring
        · rw [if_neg h3, if_neg h5, add_zero]
          by_cases h1 : S.card = 1
          · rw [if_neg (by omega), mul_zero]
          · rw [hsupp0 S h1 h3 h5, zero_mul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
  have hW_nn : 0 ≤ W1 f := W1_nonneg f
  have hrem_nn : 0 ≤ remEnergy f := remEnergy_nonneg f
  have hterm3 : |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
      fc (fun x => L1 x ^ 5) S * fc f S| ≤
      10 * Real.sqrt 6 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3))
      (fun S => fc (fun x => L1 x ^ 5) S) (fun S => fc f S)
    have hsum1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        fc (fun x => L1 x ^ 5) S ^ 2 ≤ 600 * W1 f ^ 5 := by
      have hpt : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          fc (fun x => L1 x ^ 5) S ^ 2 ≤ 3600 * W1 f ^ 2 * ∏ m ∈ S, fc f {m} ^ 2 := by
        intro S hS
        have hS3 := (Finset.mem_filter.mp hS).2
        have hab := hsupp3 S hS3
        calc fc (fun x => L1 x ^ 5) S ^ 2
            = |fc (fun x => L1 x ^ 5) S| ^ 2 := (sq_abs _).symm
          _ ≤ (60 * W1 f * |∏ m ∈ S, fc f {m}|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
          _ = 3600 * W1 f ^ 2 * (∏ m ∈ S, fc f {m}) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
          _ = 3600 * W1 f ^ 2 * ∏ m ∈ S, fc f {m} ^ 2 := by rw [Finset.prod_pow]
      have hle := Finset.sum_le_sum hpt
      rw [← Finset.mul_sum] at hle
      have h6 := sum_prod_card3_le (fun i => fc f {i} ^ 2) (fun i => sq_nonneg _)
      have hW : ∑ i : Fin n, fc f {i} ^ 2 = W1 f := rfl
      rw [hW] at h6
      nlinarith [sq_nonneg (W1 f)]
    have hsum2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        fc f S ^ 2 ≤ remEnergy f := by
      unfold remEnergy
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      omega
    have hsq_le : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        fc (fun x => L1 x ^ 5) S * fc f S) ^ 2 ≤ 600 * W1 f ^ 5 * remEnergy f :=
      le_trans hcs (mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hrhs_sq : (10 * Real.sqrt 6 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) ^ 2 =
        600 * W1 f ^ 5 * remEnergy f := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt hW_nn, Real.sq_sqrt hrem_nn]
      ring
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          fc (fun x => L1 x ^ 5) S * fc f S) ^ 2)
        ≤ Real.sqrt (600 * W1 f ^ 5 * remEnergy f) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt ((10 * Real.sqrt 6 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) ^ 2) := by
          rw [hrhs_sq]
      _ = 10 * Real.sqrt 6 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f) :=
          Real.sqrt_sq (by positivity)
  have hterm5 : |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
      fc (fun x => L1 x ^ 5) S * fc f S| ≤
      Real.sqrt 120 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5))
      (fun S => fc (fun x => L1 x ^ 5) S) (fun S => fc f S)
    have hsum1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
        fc (fun x => L1 x ^ 5) S ^ 2 ≤ 120 * W1 f ^ 5 := by
      have hpt : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
          fc (fun x => L1 x ^ 5) S ^ 2 ≤ 14400 * ∏ m ∈ S, fc f {m} ^ 2 := by
        intro S hS
        have hS5 := (Finset.mem_filter.mp hS).2
        have hab := hsupp5 S hS5
        calc fc (fun x => L1 x ^ 5) S ^ 2
            = |fc (fun x => L1 x ^ 5) S| ^ 2 := (sq_abs _).symm
          _ ≤ (120 * |∏ m ∈ S, fc f {m}|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
          _ = 14400 * (∏ m ∈ S, fc f {m}) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
          _ = 14400 * ∏ m ∈ S, fc f {m} ^ 2 := by rw [Finset.prod_pow]
      have hle := Finset.sum_le_sum hpt
      rw [← Finset.mul_sum] at hle
      have h120 := sum_prod_card5_le (fun i => fc f {i} ^ 2) (fun i => sq_nonneg _)
      have hW : ∑ i : Fin n, fc f {i} ^ 2 = W1 f := rfl
      rw [hW] at h120
      linarith
    have hsum2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
        fc f S ^ 2 ≤ remEnergy f := by
      unfold remEnergy
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      omega
    have hsq_le : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
        fc (fun x => L1 x ^ 5) S * fc f S) ^ 2 ≤ 120 * W1 f ^ 5 * remEnergy f :=
      le_trans hcs (mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hrhs_sq : (Real.sqrt 120 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) ^ 2 =
        120 * W1 f ^ 5 * remEnergy f := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt hW_nn, Real.sq_sqrt hrem_nn]
      ring
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
          fc (fun x => L1 x ^ 5) S * fc f S) ^ 2)
        ≤ Real.sqrt (120 * W1 f ^ 5 * remEnergy f) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt ((Real.sqrt 120 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) ^ 2) := by
          rw [hrhs_sq]
      _ = Real.sqrt 120 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f) :=
          Real.sqrt_sq (by positivity)
  have hnum : 10 * Real.sqrt 6 + ρ ^ 2 * Real.sqrt 120 ≤ 25 := by
    have hs6 : Real.sqrt 6 ≤ 249 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hs120 : Real.sqrt 120 ≤ 11 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hr2 : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := sq_le_sq' (by linarith) hρ1
    nlinarith [sq_nonneg ρ]
  rw [hE_eq]
  calc |ρ ^ 3 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          fc (fun x => L1 x ^ 5) S * fc f S) +
        ρ ^ 5 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
          fc (fun x => L1 x ^ 5) S * fc f S)|
      ≤ |ρ ^ 3 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          fc (fun x => L1 x ^ 5) S * fc f S)| +
        |ρ ^ 5 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
          fc (fun x => L1 x ^ 5) S * fc f S)| := abs_add_le _ _
    _ = ρ ^ 3 * |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          fc (fun x => L1 x ^ 5) S * fc f S| +
        ρ ^ 5 * |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
          fc (fun x => L1 x ^ 5) S * fc f S| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ0.le 3), abs_of_nonneg (pow_nonneg hρ0.le 5)]
    _ ≤ ρ ^ 3 * (10 * Real.sqrt 6 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) +
        ρ ^ 5 * (Real.sqrt 120 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) := by
        gcongr
    _ = ρ ^ 3 * ((10 * Real.sqrt 6 + ρ ^ 2 * Real.sqrt 120) *
          (W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f))) := by ring
    _ ≤ ρ ^ 3 * (25 * (W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f))) := by
        gcongr
    _ = ρ ^ 3 * (25 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) := by ring

end OddDeg1Cross

end SmallRhoV2Cross
