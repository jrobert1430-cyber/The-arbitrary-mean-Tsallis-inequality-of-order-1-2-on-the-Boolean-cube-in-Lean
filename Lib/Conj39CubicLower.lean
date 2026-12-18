/-
  Milestone C3: Simplified one-sided signed cubic lower bound, Bellman transfer,
  and endpoint monotonicity helper for the [1/16, 5/64] Conjecture 3.9 slab.
-/
import Lib.SmallRhoV2FKN

namespace Conj39CubicLower
open QStab SmallRhoV2HC SmallRhoV2FKN Finset

-- Local copies of private SmallRhoV2FKN helpers so the probe can run independently.
-- The two residual estimates only require 3ρ² ≤ 1 and |ρ| ≤ 1.
private lemma E_deg1Part_pow3_eq_zero {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    E (fun x => deg1Part f x ^ 3) = 0 := by
  have h1 : E (fun x => deg1Part f x ^ 3) = E (fun x => deg1Part f (fun i => !x i) ^ 3) :=
    (E_comp_not (fun x => deg1Part f x ^ 3)).symm
  have h2 : (fun x : Fin n → Bool => deg1Part f (fun i => !x i) ^ 3) =
      fun x => -1 * (deg1Part f x ^ 3) := by
    funext x
    rw [deg1Part_comp_not]
    ring
  rw [h2, E_smul] at h1
  linarith

private lemma fc_deg1Part_sq_of_three_le {n : ℕ} (f : (Fin n → Bool) → ℝ)
    {S : Finset (Fin n)} (hS : 3 ≤ S.card) :
    fc (fun x => deg1Part f x ^ 2) S = 0 := by
  unfold fc
  have hexp : (fun x => deg1Part f x ^ 2 * chi S x) =
      fun x => ∑ i : Fin n, ∑ j : Fin n,
        (fc f {i} * fc f {j}) * ((sgn (x i) * sgn (x j)) * chi S x) := by
    funext x
    unfold deg1Part
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, E_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [E_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [E_smul]
  have hij : E (fun x => (sgn (x i) * sgn (x j)) * chi S x) = 0 := by
    by_cases heq : i = j
    · subst heq
      have hsq : ∀ x : Fin n → Bool, sgn (x i) * sgn (x i) = chi ∅ x := fun x => by
        rcases sgn_eq_or (x i) with h | h <;> simp [chi, h]
      simp_rw [hsq]
      rw [E_chi_mul_chi]
      have hne : (∅ : Finset (Fin n)) ≠ S := by
        intro h; rw [← h] at hS; simp at hS
      simp [hne]
    · have hpair : ∀ x : Fin n → Bool, sgn (x i) * sgn (x j) = chi {i, j} x := fun x => by
        simp [chi, Finset.prod_pair heq]
      simp_rw [hpair]
      rw [E_chi_mul_chi]
      have hne : ({i, j} : Finset (Fin n)) ≠ S := by
        intro h
        have hc := congrArg Finset.card h
        have h2 : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair heq
        omega
      simp [hne]
  rw [hij, mul_zero]

private lemma E_abs_le_E_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) : |E g| ≤ E (fun x => |g x|) := by
  unfold E
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card ι)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private lemma E_T_sub_E_pow3_term2 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (f : (Fin n → Bool) → ℝ) :
    |3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2)| ≤
      ρ ^ 2 * (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f) := by
  set L1 : (Fin n → Bool) → ℝ := deg1Part f
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have hrho3 : 3 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0, hρ1], by linarith only [hρ0, hρ1]⟩
  have hR4 := E_T_hiDegPart_pow4_le hrho3 f
  have hR2 := E_T_hiDegPart_sq_le hrho_abs f
  have hL4 := (E_deg1Part_pow4_le f).2.2
  have hE_abs : |E (fun x => L1 x * R x ^ 2)| ≤ E (fun x => |L1 x| * R x ^ 2) := by
    calc |E (fun x => L1 x * R x ^ 2)|
        ≤ E (fun x => |L1 x * R x ^ 2|) := E_abs_le_E_abs _
      _ = E (fun x => |L1 x| * R x ^ 2) := by
          congr 1; funext x; rw [abs_mul, abs_sq]
  have hcs1 : E (fun x => |L1 x| * R x ^ 2) ^ 2 ≤
      E (fun x => L1 x ^ 2 * R x ^ 2) * E (fun x => R x ^ 2) := by
    have h := E_mul_sq_le (fun x => |L1 x| * R x) R
    have heq1 : (fun x => (|L1 x| * R x) * R x) = fun x => |L1 x| * R x ^ 2 := by
      funext x; ring
    have heq2 : (fun x => (|L1 x| * R x) ^ 2) = fun x => L1 x ^ 2 * R x ^ 2 := by
      funext x; rw [mul_pow, sq_abs]
    rwa [heq1, heq2] at h
  have hcs2 : E (fun x => L1 x ^ 2 * R x ^ 2) ^ 2 ≤
      E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) := by
    have h := E_mul_sq_le (fun x => L1 x ^ 2) (fun x => R x ^ 2)
    have heq1 : (fun x => (L1 x ^ 2) ^ 2) = fun x => L1 x ^ 4 := by funext x; ring
    have heq2 : (fun x => (R x ^ 2) ^ 2) = fun x => R x ^ 4 := by funext x; ring
    rwa [heq1, heq2] at h
  have hE_nn1 : 0 ≤ E (fun x => |L1 x| * R x ^ 2) := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity
  have hrem_nn : 0 ≤ remEnergy f := remEnergy_nonneg f
  have hE_nnR2 : 0 ≤ E (fun x => R x ^ 2) := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
  have hpow4 : E (fun x => |L1 x| * R x ^ 2) ^ 4 ≤
      E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) * E (fun x => R x ^ 2) ^ 2 := by
    calc E (fun x => |L1 x| * R x ^ 2) ^ 4
        = (E (fun x => |L1 x| * R x ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ (E (fun x => L1 x ^ 2 * R x ^ 2) * E (fun x => R x ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcs1 2
      _ = E (fun x => L1 x ^ 2 * R x ^ 2) ^ 2 * E (fun x => R x ^ 2) ^ 2 := by ring
      _ ≤ (E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4)) * E (fun x => R x ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hcs2 (by positivity)
  have hR4' : E (fun x => R x ^ 4) ≤ (3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2 := hR4
  have hR2' : E (fun x => R x ^ 2) ≤ ρ ^ 4 * remEnergy f := hR2
  have hL4' : E (fun x => L1 x ^ 4) ≤ 3 * W1 f ^ 2 := hL4
  have hrhs4 : E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) * E (fun x => R x ^ 2) ^ 2 ≤
      (3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f) ^ 4 := by
    have h1 : E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) ≤
        (3 * W1 f ^ 2) * ((3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2) :=
      mul_le_mul hL4' hR4' (by rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity)
        (by positivity)
    have h2 : E (fun x => R x ^ 2) ^ 2 ≤ (ρ ^ 4 * remEnergy f) ^ 2 :=
      pow_le_pow_left₀ hE_nnR2 hR2' 2
    have h3 : (3 * W1 f ^ 2) * ((3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2) * (ρ ^ 4 * remEnergy f) ^ 2 =
        (3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f) ^ 4 := by
      have hss3 : Real.sqrt (Real.sqrt 3) ^ 4 = 3 := by
        calc Real.sqrt (Real.sqrt 3) ^ 4 = (Real.sqrt (Real.sqrt 3) ^ 2) ^ 2 := by ring
          _ = Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by positivity)]
          _ = 3 := Real.sq_sqrt (by norm_num)
      have hsqW : Real.sqrt (W1 f) ^ 4 = W1 f ^ 2 := by
        calc Real.sqrt (W1 f) ^ 4 = (Real.sqrt (W1 f) ^ 2) ^ 2 := by ring
          _ = W1 f ^ 2 := by rw [Real.sq_sqrt (W1_nonneg f)]
      calc (3 * W1 f ^ 2) * ((3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2) * (ρ ^ 4 * remEnergy f) ^ 2
          = 3 ^ 4 * 3 * ρ ^ 16 * W1 f ^ 2 * remEnergy f ^ 4 := by ring
        _ = 3 ^ 4 * Real.sqrt (Real.sqrt 3) ^ 4 * ρ ^ 16 * Real.sqrt (W1 f) ^ 4 * remEnergy f ^ 4 := by
            rw [hss3, hsqW]
        _ = (3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f) ^ 4 := by ring
    calc E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) * E (fun x => R x ^ 2) ^ 2
        ≤ (3 * W1 f ^ 2) * ((3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2) * (ρ ^ 4 * remEnergy f) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := h3
  have hbound1 : E (fun x => |L1 x| * R x ^ 2) ≤
      3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f := by
    by_contra hlt
    push Not at hlt
    have hlt4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
    linarith only [hlt4, hpow4, hrhs4]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc 3 * ρ * |E (fun x => L1 x * R x ^ 2)|
      ≤ 3 * ρ * E (fun x => |L1 x| * R x ^ 2) :=
        mul_le_mul_of_nonneg_left hE_abs (by positivity)
    _ ≤ 3 * ρ * (3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f) :=
        mul_le_mul_of_nonneg_left hbound1 (by positivity)
    _ = ρ ^ 2 * (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f) := by ring

private lemma E_T_sub_E_pow3_term3 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (f : (Fin n → Bool) → ℝ) :
    |E (fun x => T ρ (hiDegPart f) x ^ 3)| ≤
      ρ ^ 2 * (9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f))) := by
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have hrho3 : 3 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0, hρ1], by linarith only [hρ0, hρ1]⟩
  have hR4 := E_T_hiDegPart_pow4_le hrho3 f
  have hR2 := E_T_hiDegPart_sq_le hrho_abs f
  have hrem_nn : 0 ≤ remEnergy f := remEnergy_nonneg f
  have hE_abs : |E (fun x => R x ^ 3)| ≤ E (fun x => R x ^ 2 * |R x|) := by
    calc |E (fun x => R x ^ 3)|
        ≤ E (fun x => |R x ^ 3|) := E_abs_le_E_abs _
      _ = E (fun x => R x ^ 2 * |R x|) := by
          congr 1; funext x
          rw [abs_pow, show |R x| ^ 3 = |R x| ^ 2 * |R x| by ring, sq_abs]
  have hcs : E (fun x => R x ^ 2 * |R x|) ^ 2 ≤
      E (fun x => R x ^ 4) * E (fun x => R x ^ 2) := by
    have h := E_mul_sq_le (fun x => R x ^ 2) (fun x => |R x|)
    have heq1 : (fun x => (R x ^ 2) ^ 2) = fun x => R x ^ 4 := by funext x; ring
    have heq2 : (fun x => |R x| ^ 2) = fun x => R x ^ 2 := by funext x; rw [sq_abs]
    rwa [heq1, heq2] at h
  have hE_nnR2 : 0 ≤ E (fun x => R x ^ 2) := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
  have hrhs2 : E (fun x => R x ^ 4) * E (fun x => R x ^ 2) ≤
      (9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f))) ^ 2 := by
    have hprod := mul_le_mul hR4 hR2 hE_nnR2 (by positivity)
    have hsq : (3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2 * (ρ ^ 4 * remEnergy f) =
        (9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f))) ^ 2 := by
      have hs : Real.sqrt (remEnergy f) ^ 2 = remEnergy f := Real.sq_sqrt hrem_nn
      calc (3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2 * (ρ ^ 4 * remEnergy f)
          = 81 * ρ ^ 12 * remEnergy f ^ 2 * remEnergy f := by ring
        _ = 81 * ρ ^ 12 * remEnergy f ^ 2 * Real.sqrt (remEnergy f) ^ 2 := by rw [hs]
        _ = (9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f))) ^ 2 := by ring
    linarith only [hprod, hsq]
  have hbound : E (fun x => R x ^ 2 * |R x|) ≤
      9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f)) := by
    by_contra hlt
    push Not at hlt
    have hlt2 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
    linarith only [hlt2, hcs, hrhs2]
  calc |E (fun x => R x ^ 3)|
      ≤ E (fun x => R x ^ 2 * |R x|) := hE_abs
    _ ≤ 9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f)) := hbound
    _ = ρ ^ 2 * (9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f))) := by ring

private lemma E_T_sub_E_pow3_decomp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    E (fun x => (T ρ f x - E f) ^ 3) =
      3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x) +
        3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2) +
        E (fun x => T ρ (hiDegPart f) x ^ 3) := by
  have hdiff : ∀ x, T ρ f x - E f = ρ * deg1Part f x + T ρ (hiDegPart f) x := fun x => by
    have := T_decomp_fourier ρ f x
    linarith only [this]
  have hcube : (fun x => (T ρ f x - E f) ^ 3) =
      fun x => (ρ ^ 3) * (deg1Part f x ^ 3) +
        (3 * ρ ^ 2) * (deg1Part f x ^ 2 * T ρ (hiDegPart f) x) +
        (3 * ρ) * (deg1Part f x * T ρ (hiDegPart f) x ^ 2) +
        T ρ (hiDegPart f) x ^ 3 := by
    funext x; rw [hdiff x]; ring
  rw [hcube, E_add, E_add, E_add, E_smul, E_smul, E_smul,
    E_deg1Part_pow3_eq_zero f, mul_zero, zero_add]

private lemma E_mul_deg1Part {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    E (fun x => g x * deg1Part g x) = W1 g := by
  unfold deg1Part W1
  simp_rw [Finset.mul_sum, E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : (fun x => g x * (fc g {i} * sgn (x i))) =
      fun x => fc g {i} * (g x * chi {i} x) := by
    funext x; rw [chi_singleton]; ring
  rw [heq, E_smul]
  unfold fc
  ring

private lemma scale_cross {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x) =
      ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * hiDegPart f x) := by
  have aux (ρ : ℝ) :
      E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x) =
        ρ ^ 2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
          fc (fun x => deg1Part f x ^ 2) S * fc f S := by
    let L1 := deg1Part f
    let R := T ρ (hiDegPart f)
    change E (fun x => L1 x ^ 2 * R x) = _
    rw [plancherel]
    have hfcR : ∀ S : Finset (Fin n),
        fc R S = if 2 ≤ S.card then ρ ^ S.card * fc f S else 0 := fun S => by
      dsimp [R]; rw [fc_T, fc_hiDegPart]
      split_ifs <;> simp
    have hterm : ∀ S : Finset (Fin n),
        fc (fun x => L1 x ^ 2) S * fc R S =
          if S.card = 2 then ρ ^ 2 * (fc (fun x => L1 x ^ 2) S * fc f S) else 0 := by
      intro S
      rw [hfcR S]
      by_cases h2 : S.card = 2
      · rw [ite_eq_left (by omega), ite_eq_left h2, h2]
        ring
      · rw [ite_eq_right h2]
        by_cases hge2 : 2 ≤ S.card
        · rw [ite_eq_left hge2]
          have h3 : 3 ≤ S.card := by omega
          rw [fc_deg1Part_sq_of_three_le f h3, zero_mul]
        · rw [ite_eq_right hge2, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  have h := aux 1
  simp only [T_one, one_pow, one_mul] at h
  rw [aux ρ, h]

/-- Weighted square completion with a free tangent parameter k. -/
theorem cross_lower {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) (k : ℝ) :
    (2*k - E g) * W1 g - k^2 * E g ≤ E (fun x => deg1Part g x ^ 2 * hiDegPart g x) := by
  have h : 0 ≤ E (fun x => g x * (deg1Part g x - k)^2) := by
    rw [← E_const (ι := Fin n) 0]
    exact E_mono fun x => mul_nonneg (hg x) (sq_nonneg _)
  have he : (fun x => g x * (deg1Part g x - k)^2) =
      fun x => deg1Part g x ^ 2 * hiDegPart g x + E g * (deg1Part g x ^ 2) +
        deg1Part g x ^ 3 + (-2*k) * (g x * deg1Part g x) + k^2 * g x := by
    funext x
    have hd := T_decomp_fourier 1 g x
    rw [T_one, T_one, one_mul] at hd
    linear_combination (deg1Part g x)^2 * hd
  rw [he, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_mul_deg1Part,
    E_deg1Part_sq, E_deg1Part_pow3_eq_zero] at h
  linarith

theorem cubic_lower {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x)
    {ρ : ℝ} (hp : 0 < ρ) (hr : ρ ≤ 1 / 2) (k : ℝ) :
    ρ^2 * (3*ρ^2*((2*k - E g)*W1 g - k^2*E g) -
      9*Real.sqrt (Real.sqrt 3)*ρ^3*Real.sqrt (W1 g)*remEnergy g -
      9*ρ^4*(remEnergy g * Real.sqrt (remEnergy g))) ≤
      E (fun x => (T ρ g x - E g)^3) := by
  rw [E_T_sub_E_pow3_decomp, scale_cross]
  have h := mul_le_mul_of_nonneg_left (cross_lower hg k) (show 0 ≤ 3*ρ^4 by positivity)
  linarith only [h, (abs_le.mp (E_T_sub_E_pow3_term2 hp hr g)).1,
    (abs_le.mp (E_T_sub_E_pow3_term3 hp hr g)).1]

/-- After clearing denominators D, the quadratic gain absorbs replacing W
by its Bellman upper bound in the k = 1/4 signed cubic as well. -/
theorem transfer {c ρ W w A B V : ℝ} (hc : 533/10000 ≤ c) (hr : ρ^2 ≤ (1/8:ℝ)^2)
    (hw : W ≤ w) (hb : 0 ≤ B) (hab : 2*c*B ≤ A) :
    A*(W + ρ^2*(V-W)) + B*(3*ρ^2*(c/16 - (1/2-c)*W)) ≤
    A*(w + ρ^2*(V-w)) + B*(3*ρ^2*(c/16 - (1/2-c)*w)) := by
  have h : 0 ≤ 2*c*(1-ρ^2) - 3*ρ^2*(1/2-c) := by
    nlinarith [mul_nonneg (show 0 ≤ c by linarith) (sq_nonneg ρ)]
  have h' : 0 ≤ A*(1-ρ^2) - B*(3*ρ^2*(1/2-c)) := by
    nlinarith only [mul_nonneg hb h,
      mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1-ρ^2 by linarith)]
  linarith only [mul_nonneg (sub_nonneg.mpr hw) h']

/-- A single affine term of either sign plus a nonnegative increasing remainder
after factoring out ρ². Only the two endpoints need checking. -/
theorem endpoint {x X a b t T bound : ℝ} (hx : 0 ≤ x) (hx' : x ≤ X)
    (ht : t ≤ T) (h0 : a < bound) (hX : a + X*(b+T) < bound) :
    a + x*(b+t) < bound := by
  rcases le_total (b+T) 0 with h | h
  · have hn : b+t ≤ 0 := by linarith
    linarith only [h0, mul_nonpos_of_nonneg_of_nonpos hx hn]
  · have hp := mul_le_mul_of_nonneg_right hx' h
    linarith only [hX, hp, mul_le_mul_of_nonneg_left ht hx]

end Conj39CubicLower
