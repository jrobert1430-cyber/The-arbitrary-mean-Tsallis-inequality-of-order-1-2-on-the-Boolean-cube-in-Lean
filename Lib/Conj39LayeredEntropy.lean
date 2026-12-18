import Lib.Conj39Layered
import Lib.SmallRhoV2Zone2

namespace Conj39ThinTail
open SmallRhoV2HC QStab

variable {n : ℕ} {g : (Fin n → Bool) → ℝ} {ρ : ℝ}

/-- The normalized deviation is (mean - observation)/mean. The linear
term integrates to zero. Odd powers are signed, including the fifth. -/
noncomputable def higher (u : ℝ) : ℝ :=
  u^2/8 + u^3/16 + 5*u^4/128 + 7*u^5/256 + u^6/32

/-- Retain the signed cubic but charge orders five and six only
on the side where the noisy observation falls below its mean. -/
noncomputable def clipped (u : ℝ) : ℝ :=
  u^2/8 + u^3/16 + 5*u^4/128 + 7*(max u 0)^5/256 + (max u 0)^6/32

private lemma clipped_bound (u : ℝ) :
    residual u + higher u ≤ max 0 (residual u) + clipped u := by
  rcases le_total 0 u with h|h
  · unfold clipped higher
    rw [max_eq_left h]
    exact add_le_add_left (le_max_right _ _) _
  let t := Real.sqrt (1-u)
  have ht : 1 ≤ t := by
    unfold t
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have ht0 : 0 ≤ t := by linarith
  have hid : 128 * (u/2 + u^2/8 + u^3/16 + 5*u^4/128 - (1-t)) =
      (t-1)^5 * (5*t^3 + 25*t^2 + 47*t + 35) := by
    have ht2 : t^2 = 1-u := Real.sq_sqrt (by linarith)
    rw [show u = 1-t^2 by linarith]; ring
  have hpos : 0 ≤ (t-1)^5 * (5*t^3 + 25*t^2 + 47*t + 35) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr ht) _) (by positivity)
  have hm := le_max_left 0 (residual u)
  unfold clipped residual higher
  rw [max_eq_right h]
  unfold residual at hm
  unfold t at hid hpos
  linarith only [hm, hid, hpos]

private lemma sqrt_gap (f : ℝ → ℝ)
    (hf : ∀ u, residual u + higher u ≤ max 0 (residual u) + f u) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/9) (hg : IsZeroOne g) (hc : 0 < E g) :
    Real.sqrt (E g) - E (fun x => Real.sqrt (T ρ g x)) ≤
      Real.sqrt (E g) * E (fun x => f (1 - T ρ g x / E g)) +
      (228 / 100000000) / Real.sqrt (E g) := by
  let u := fun x => 1 - T ρ g x / E g
  have hz : E u = 0 := by
    have he : u = fun x => 1 + (-1 / E g) * T ρ g x := by funext x; unfold u; ring
    rw [he, E_add, E_const, E_smul, E_T]
    field_simp
    ring
  have he : (fun x => Real.sqrt (T ρ g x)) = fun x =>
      Real.sqrt (E g) + (-Real.sqrt (E g)) *
        (residual (u x) + (1/2)*u x + higher (u x)) := by
    funext x
    have hs : Real.sqrt (E g) * Real.sqrt (1-u x) = Real.sqrt (T ρ g x) := by
      rw [← Real.sqrt_mul hc.le]
      unfold u
      rw [sub_sub_cancel, mul_div_cancel₀ _ hc.ne']
    unfold residual higher
    linear_combination -hs
  have hcomp : E (fun x => residual (u x)) + E (fun x => higher (u x)) ≤
      E (fun x => max 0 (residual (u x))) + E (fun x => f (u x)) := by
    rw [← E_add, ← E_add]
    exact E_mono fun x => hf (u x)
  have hb : Real.sqrt (E g) * E (fun x => max 0 (residual (u x))) ≤
      (228 / 100000000) / Real.sqrt (E g) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hc), mul_right_comm, ← sq, Real.sq_sqrt hc.le]
    exact expected_positive_residual hr hr' hg hc
  rw [he, E_add, E_const, E_smul, E_add, E_add, E_smul, hz]
  change _ ≤ Real.sqrt (E g) * E (fun x => f (u x)) + _
  linarith only [hb, mul_le_mul_of_nonneg_left hcomp (Real.sqrt_nonneg (E g))]

private theorem gap (f : ℝ → ℝ)
    (hf : ∀ u, residual u + higher u ≤ max 0 (residual u) + f u) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/9) (hg : IsZeroOne g)
    (hc : 0 < E g) (hc' : E g < 1) :
    let c := E g
    let Z := fun x => T ρ g x - c
    SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) ≤
      Real.sqrt c * E (fun x => f (-Z x / c)) +
      Real.sqrt (1-c) * E (fun x => f (Z x / (1-c))) +
      (228 / 100000000) * (1 / Real.sqrt c + 1 / Real.sqrt (1-c)) := by
  let h := fun x => 1 - g x
  have hh : IsZeroOne h := by intro x; rcases hg x with hx|hx <;> simp [h,hx]
  have he : h = fun x => 1 + (-1:ℝ) * g x := by funext x; unfold h; ring
  have hm : E h = 1 - E g := by rw [he, E_add, E_const, E_smul]; ring
  have ht : T ρ h = fun x => 1 - T ρ g x := by
    funext x
    rw [he, T_add, T_const, T_smul]
    ring
  have ha := sqrt_gap f hf hr hr' hg hc
  have hb := sqrt_gap f hf hr hr' hh (by rw [hm]; linarith)
  rw [hm, ht] at hb
  have h1 : (fun x => f (1 - T ρ g x / E g)) =
      fun x => f (-(T ρ g x - E g) / E g) := by
    funext x; congr 1; field_simp; ring
  have h2 : (fun x => f (1 - (1 - T ρ g x) / (1 - E g))) =
      fun x => f ((T ρ g x - E g) / (1 - E g)) := by
    have hp : 0 < 1 - E g := by linarith
    funext x; congr 1; field_simp; ring
  rw [h1] at ha
  dsimp only at hb ⊢
  rw [h2] at hb
  unfold SmallRhoV2Zone2.s1
  simp only [sub_eq_add_neg, E_add, E_const, div_eq_mul_inv] at ha hb ⊢
  linarith only [ha,hb]

/-- A sixth-degree upper bound for the exact Zone 2 objective, with no
eighth moment. The error term is uniform, before dividing by ρ². -/
theorem s1_gap (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/9) (hg : IsZeroOne g)
    (hc : 0 < E g) (hc' : E g < 1) :
    let c := E g
    let Z := fun x => T ρ g x - c
    SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) ≤
      Real.sqrt c * E (fun x => higher (-Z x / c)) +
      Real.sqrt (1-c) * E (fun x => higher (Z x / (1-c))) +
      (228 / 100000000) * (1 / Real.sqrt c + 1 / Real.sqrt (1-c)) :=
  gap higher (fun _ => add_le_add_left (le_max_right _ _) _) hr hr' hg hc hc'

/-- One-sided version matching the half-moment estimates. -/
theorem s1_gap_clipped (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/9) (hg : IsZeroOne g)
    (hc : 0 < E g) (hc' : E g < 1) :
    let c := E g
    let Z := fun x => T ρ g x - c
    SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) ≤
      Real.sqrt c * E (fun x => clipped (-Z x / c)) +
      Real.sqrt (1-c) * E (fun x => clipped (Z x / (1-c))) +
      (228 / 100000000) * (1 / Real.sqrt c + 1 / Real.sqrt (1-c)) :=
  gap clipped clipped_bound hr hr' hg hc hc'

end Conj39ThinTail
