/-
  Level-1 Fourier weight (`W1`) bounds for Boolean functions on the hypercube:
  1. `W1_le_one_sub_mean`: antisymmetric projection bound `W1 f ≤ 1 - E f`
     (and `abs_fc_singleton_le_one_sub_mean`: `|fc f {i}| ≤ 1 - E f`).
  2. Exact Rademacher characteristic-function identity `E_cos_linSum`:
     `E (fun x => Real.cos (t * ∑ i, a i * sgn (x i))) = ∏ i, Real.cos (t * a i)`.
  3. Cosine-Gaussian domination `abs_cos_le_exp_neg_sq_div_two`:
     `|Real.cos v| ≤ Real.exp (-(v ^ 2) / 2)` for `|v| ≤ 174 / 100`.
  4. Ky Appendix E.2.1 characteristic-function bounds:
     `charfun_row`, `W1_le_charfun`, and `W1_le_of_charfun_poly`.
-/

import Lib.QStab.Fourier.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Conj39W1Bounds

open QStab Finset

noncomputable section

/-! ## 1. Antisymmetric Projection and `W1_le_one_sub_mean` -/

section Antisymmetric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The antisymmetric projection `u(x) = (f(x) - f(-x)) / 2`. -/
def antisym (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (f x - f (fun i => !x i)) / 2

omit [Fintype ι] [DecidableEq ι] in
lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

omit [Fintype ι] [DecidableEq ι] in
lemma abs_antisym_eq_sq {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (x : ι → Bool) :
    |antisym f x| = antisym f x ^ 2 := by
  unfold antisym
  rcases hf x with h1 | h1 <;> rcases hf (fun i => !x i) with h2 | h2 <;>
    rw [h1, h2] <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
lemma abs_antisym_le_one {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (x : ι → Bool) :
    |antisym f x| ≤ 1 := by
  unfold antisym
  rcases hf x with h1 | h1 <;> rcases hf (fun i => !x i) with h2 | h2 <;>
    rw [h1, h2] <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
lemma antisym_sq_le {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (x : ι → Bool) :
    antisym f x ^ 2 ≤ (1 - f x) / 2 + (1 - f (fun i => !x i)) / 2 := by
  unfold antisym
  rcases hf x with h1 | h1 <;> rcases hf (fun i => !x i) with h2 | h2 <;>
    rw [h1, h2] <;> norm_num

lemma E_antisym_sq_le {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    E (fun x => antisym f x ^ 2) ≤ 1 - E f := by
  have h1 : E (fun x => antisym f x ^ 2) ≤
      E (fun x => (1 - f x) / 2 + (1 - f (fun i => !x i)) / 2) :=
    E_mono (antisym_sq_le hf)
  have h2 : E (fun x => (1 - f x) / 2) = (1 - E f) / 2 := by
    have : (fun x => (1 - f x) / 2) = fun x => (1 / 2 : ℝ) * (1 + (-1 : ℝ) * f x) := by
      funext x; ring
    rw [this, E_smul, E_add, E_const, E_smul]
    ring
  have h3 : E (fun x => (1 - f (fun i => !x i)) / 2) = (1 - E f) / 2 := by
    rw [E_comp_not (fun x => (1 - f x) / 2), h2]
  rw [E_add, h2, h3] at h1
  linarith

lemma E_abs_antisym_le {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    E (fun x => |antisym f x|) ≤ 1 - E f := by
  have h : (fun x => |antisym f x|) = fun x => antisym f x ^ 2 :=
    funext (abs_antisym_eq_sq hf)
  rw [h]
  exact E_antisym_sq_le hf

lemma fc_antisym_singleton (f : (ι → Bool) → ℝ) (i : ι) :
    fc (antisym f) {i} = fc f {i} := by
  have h1 : (fun x => antisym f x * chi {i} x) =
      fun x => (1 / 2 : ℝ) * (f x * sgn (x i) + (-1 : ℝ) * (f (fun j => !x j) * sgn (x i))) := by
    funext x
    simp only [antisym, chi_singleton]
    ring
  have h2 : E (fun x => f (fun j => !x j) * sgn (x i)) = -fc f {i} := by
    have hcomp : E (fun x => f (fun j => !x j) * sgn (x i)) =
        E (fun x => f x * sgn (!x i)) := by
      rw [← E_comp_not (fun x => f x * sgn (!x i))]
      congr 1
      funext x
      simp only [Bool.not_not]
    rw [hcomp]
    have hneg : (fun x => f x * sgn (!x i)) = fun x => (-1 : ℝ) * (f x * chi {i} x) := by
      funext x
      rw [sgn_not, chi_singleton]
      ring
    rw [hneg, E_smul]
    change (-1 : ℝ) * fc f {i} = -fc f {i}
    ring
  change E (fun x => antisym f x * chi {i} x) = fc f {i}
  rw [h1, E_smul, E_add, E_smul, h2]
  have h3 : E (fun x => f x * sgn (x i)) = fc f {i} := by
    simp only [fc, chi_singleton]
  rw [h3]
  ring

lemma W1_le_E_sq (g : (ι → Bool) → ℝ) :
    W1 g ≤ E (fun x => g x ^ 2) := by
  have hparse : E (fun x => g x ^ 2) = ∑ S : Finset ι, fc g S ^ 2 := by
    simp only [sq]
    exact plancherel g g
  rw [hparse, W1]
  have hsum : ∑ i : ι, fc g {i} ^ 2 =
      ∑ S ∈ Finset.univ.image (fun i : ι => ({i} : Finset ι)), fc g S ^ 2 := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Finset.singleton_injective hab
  rw [hsum]
  exact Finset.sum_le_univ_sum_of_nonneg (fun S => sq_nonneg (fc g S))

/-- Antisymmetric projection bound: for any Boolean `f`, `W1 f ≤ 1 - E f`. -/
theorem W1_le_one_sub_mean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    W1 f ≤ 1 - E f := by
  have hW : W1 f = W1 (antisym f) := by
    unfold W1
    exact Finset.sum_congr rfl fun i _ => by rw [fc_antisym_singleton]
  rw [hW]
  exact (W1_le_E_sq (antisym f)).trans (E_antisym_sq_le hf)

/-- Degree-1 coefficient bound from antisymmetric projection: `|fc f {i}| ≤ 1 - E f`. -/
theorem abs_fc_singleton_le_one_sub_mean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (i : ι) :
    |fc f {i}| ≤ 1 - E f := by
  rw [← fc_antisym_singleton]
  have h1 : |fc (antisym f) {i}| ≤ E (fun x => |antisym f x|) := by
    unfold fc E
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ Fintype.card ι)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc |∑ x, antisym f x * chi {i} x|
        ≤ ∑ x, |antisym f x * chi {i} x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, |antisym f x| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, chi_singleton]
          rcases sgn_eq_or (x i) with hs | hs <;> (rw [hs]; simp)
  exact h1.trans (E_abs_antisym_le hf)

lemma E_le_one_of_isBoolean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) : E f ≤ 1 := by
  rw [← E_const (ι := ι) 1]
  refine E_mono fun x => ?_
  rcases hf x with h | h
  · rw [h]
  · rw [h]; norm_num

end Antisymmetric

/-! ## 2. Exact Rademacher Characteristic-Function Identity -/

section Rademacher

private def boolFinSuccEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cases p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv p := by rcases p with ⟨b, y⟩; rfl
  right_inv x := by funext i; cases i using Fin.cases <;> rfl

private lemma E_succ_eq_half_sum {n : ℕ} (H : (Fin (n + 1) → Bool) → ℝ) :
    E H = (E (fun y : Fin n → Bool => H (Fin.cases true y)) +
           E (fun y : Fin n → Bool => H (Fin.cases false y))) / 2 := by
  unfold E
  simp only [Fintype.card_fin]
  have hsum : ∑ x : Fin (n + 1) → Bool, H x =
      ∑ y : Fin n → Bool, (H (Fin.cases true y) + H (Fin.cases false y)) := by
    rw [← Fintype.sum_equiv (boolFinSuccEquiv n) (fun p => H (Fin.cases p.1 p.2)) H (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp
  rw [hsum, Finset.sum_add_distrib, add_div, pow_succ]
  ring

/-- Linear combination of Rademacher coordinates: `∑ i, a i * sgn (x i)`. -/
def linSum {n : ℕ} (a : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, a i * sgn (x i)

private lemma linSum_cases {n : ℕ} (a : Fin (n + 1) → ℝ) (b : Bool) (y : Fin n → Bool) :
    linSum a (Fin.cases b y) = a 0 * sgn b + linSum (fun i => a i.succ) y := by
  unfold linSum
  rw [Fin.sum_univ_succ]
  rfl

lemma E_linSum_sq {n : ℕ} (a : Fin n → ℝ) :
    E (fun x => linSum a x ^ 2) = ∑ i : Fin n, a i ^ 2 := by
  induction n with
  | zero =>
      simp [linSum, E]
  | succ n ih =>
      rw [E_succ_eq_half_sum]
      simp only [linSum_cases, sgn, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
      let a' : Fin n → ℝ := fun i => a i.succ
      have hhalf : ∀ y : Fin n → Bool,
          (a 0 + linSum a' y) ^ 2 + (-a 0 + linSum a' y) ^ 2 =
          2 * a 0 ^ 2 + 2 * linSum a' y ^ 2 := fun y => by ring
      have hsum :
          E (fun y => (a 0 + linSum a' y) ^ 2) + E (fun y => (-a 0 + linSum a' y) ^ 2) =
          2 * a 0 ^ 2 + 2 * E (fun y => linSum a' y ^ 2) := by
        rw [← E_add]
        simp_rw [hhalf, E_add, E_const, E_smul]
      rw [hsum, ih a', Fin.sum_univ_succ]
      dsimp [a']
      ring

/-- Exact Rademacher product identity:
`E[cos(t * ∑ i, a_i x_i)] = ∏ i, cos(t * a_i)`. -/
theorem E_cos_linSum {n : ℕ} (t : ℝ) (a : Fin n → ℝ) :
    E (fun x : Fin n → Bool => Real.cos (t * ∑ i : Fin n, a i * sgn (x i))) =
      ∏ i : Fin n, Real.cos (t * a i) := by
  induction n with
  | zero =>
      simp [E]
  | succ n ih =>
      change E (fun x => Real.cos (t * linSum a x)) = _
      rw [E_succ_eq_half_sum]
      simp only [linSum_cases, sgn, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
      let a' : Fin n → ℝ := fun i => a i.succ
      have hcos : ∀ y : Fin n → Bool,
          Real.cos (t * (a 0 + linSum a' y)) + Real.cos (t * (-a 0 + linSum a' y)) =
          (2 * Real.cos (t * a 0)) * Real.cos (t * linSum a' y) := by
        intro y
        have h1 : t * (a 0 + linSum a' y) = t * a 0 + t * linSum a' y := by ring
        have h2 : t * (-a 0 + linSum a' y) = -(t * a 0) + t * linSum a' y := by ring
        rw [h1, h2, Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]
        ring
      have hsum :
          E (fun y => Real.cos (t * (a 0 + linSum a' y))) +
          E (fun y => Real.cos (t * (-a 0 + linSum a' y))) =
          (2 * Real.cos (t * a 0)) * E (fun y => Real.cos (t * linSum a' y)) := by
        rw [← E_add]
        simp_rw [hcos, E_smul]
      have hih : E (fun y : Fin n → Bool => Real.cos (t * linSum a' y)) =
          ∏ i : Fin n, Real.cos (t * a' i) := ih a'
      rw [hsum, hih, Fin.prod_univ_succ]
      dsimp [a']
      ring

end Rademacher

/-! ## 3. Cosine–Gaussian Domination (`|cos v| ≤ exp(-v^2 / 2)` for `|v| ≤ 1.74`) -/

section CosExpBound

private lemma sin_sub_mul_cos_nonneg {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ Real.pi / 2) :
    0 ≤ Real.sin v - v * Real.cos v := by
  let h : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
  have hderiv : ∀ x, HasDerivAt h (x * Real.sin x) x := by
    intro x
    have h1 := Real.hasDerivAt_sin x
    have h2 := (hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn h (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    · exact (continuous_iff_continuousAt.mpr fun x =>
        (hderiv x).differentiableAt.continuousAt).continuousOn
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      have hx0 : 0 ≤ x := hx.1.le
      have hx1 : x ≤ Real.pi := by linarith [hx.2, Real.pi_pos]
      exact mul_nonneg hx0 (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hx1)
  have h0 : h 0 = 0 := by simp [h]
  rw [← h0]
  exact hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hv0, hv1⟩ hv0

private lemma cos_le_exp_neg_sq_div_two_of_Icc {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ Real.pi / 2) :
    Real.cos v ≤ Real.exp (-(v ^ 2) / 2) := by
  let g : ℝ → ℝ := fun x => Real.cos x * Real.exp (x ^ 2 / 2)
  have hderiv : ∀ x, HasDerivAt g (-(Real.sin x - x * Real.cos x) * Real.exp (x ^ 2 / 2)) x := by
    intro x
    have h1 := Real.hasDerivAt_cos x
    have h2 : HasDerivAt (fun t => t ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      convert this using 1
      ring
    have h3 := h2.exp
    convert h1.mul h3 using 1
    ring
  have hanti : AntitoneOn g (Set.Icc 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
    · exact (continuous_iff_continuousAt.mpr fun x =>
        (hderiv x).differentiableAt.continuousAt).continuousOn
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      have hpos : 0 ≤ Real.sin x - x * Real.cos x :=
        sin_sub_mul_cos_nonneg hx.1.le hx.2.le
      have hexp : 0 ≤ Real.exp (x ^ 2 / 2) := (Real.exp_pos _).le
      nlinarith
  have hg : g v ≤ g 0 := hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hv0, hv1⟩ hv0
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hg
  have hmul : Real.cos v * Real.exp (v ^ 2 / 2) * Real.exp (-(v ^ 2) / 2) ≤
      1 * Real.exp (-(v ^ 2) / 2) :=
    mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
  have hexp_cancel : Real.exp (v ^ 2 / 2) * Real.exp (-(v ^ 2) / 2) = 1 := by
    rw [← Real.exp_add]
    have : v ^ 2 / 2 + -(v ^ 2) / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  calc Real.cos v = Real.cos v * (Real.exp (v ^ 2 / 2) * Real.exp (-(v ^ 2) / 2)) := by
        rw [hexp_cancel, mul_one]
    _ = Real.cos v * Real.exp (v ^ 2 / 2) * Real.exp (-(v ^ 2) / 2) := by ring
    _ ≤ 1 * Real.exp (-(v ^ 2) / 2) := hmul
    _ = Real.exp (-(v ^ 2) / 2) := one_mul _

/-- Helper: if `f 0 = 0` and `∀ x ≥ 0, f' x ≥ 0`, then `∀ x ≥ 0, 0 ≤ f x`. -/
private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf0 : f 0 = 0)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ f v := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun x =>
        (hf x).differentiableAt.continuousAt).continuousOn
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hf x).deriv]
      exact hf' x (Set.mem_Ioi.mp hx).le
  rw [← hf0]
  exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv) hv

/-- Degree-6 Taylor lower bound for `cos` on `[0, ∞)`:
`1 - v^2/2 + v^4/24 - v^6/720 ≤ cos v`. -/
private lemma cos_taylor6_le {v : ℝ} (hv : 0 ≤ v) :
    1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 ≤ Real.cos v := by
  have h1 : ∀ x, 0 ≤ x → Real.sin x ≤ x := fun x hx => by
    have := nonneg_of_hasDerivAt_nonneg
      (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
      (fun t => (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t))
      (by simp) (fun t _ => by linarith [Real.cos_le_one t]) hx
    linarith
  have h2 : ∀ x, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := fun x hx => by
    have := nonneg_of_hasDerivAt_nonneg
      (f := fun t => Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - Real.sin t)
      (fun t => by
        convert (Real.hasDerivAt_cos t).sub
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)) using 1
        ring)
      (by norm_num) (fun t ht => by linarith [h1 t ht]) hx
    linarith
  have h3 : ∀ x, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x := fun x hx => by
    have := nonneg_of_hasDerivAt_nonneg
      (f := fun t => Real.sin t - (t - t ^ 3 / 6)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
      (fun t => by
        convert (Real.hasDerivAt_sin t).sub
          ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)) using 1
        ring)
      (by norm_num) (fun t ht => by linarith [h2 t ht]) hx
    linarith
  have h4 : ∀ x, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := fun x hx => by
    have := nonneg_of_hasDerivAt_nonneg
      (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
      (fun t => by
        convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t) using 1
        ring)
      (by norm_num) (fun t ht => by linarith [h3 t ht]) hx
    linarith
  have h5 : ∀ x, 0 ≤ x → Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := fun x hx => by
    have := nonneg_of_hasDerivAt_nonneg
      (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (fun t => by
        convert (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t) using 1
        ring)
      (by norm_num) (fun t ht => by linarith [h4 t ht]) hx
    linarith
  have h6 := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (fun t => by
      convert (Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)) using 1
      ring)
    (by norm_num) (fun t ht => by linarith [h5 t ht]) hv
  linarith

/-- Cosine–Gaussian domination (Ky Appendix E.2.1):
for all `|v| ≤ 1.74`, `|cos v| ≤ exp(-v^2 / 2)`. -/
theorem abs_cos_le_exp_neg_sq_div_two {v : ℝ} (hv : |v| ≤ 174 / 100) :
    |Real.cos v| ≤ Real.exp (-(v ^ 2) / 2) := by
  have hmain : ∀ w : ℝ, 0 ≤ w → w ≤ 174 / 100 → |Real.cos w| ≤ Real.exp (-(w ^ 2) / 2) := by
    intro w hw0 hw1
    by_cases hpi : w ≤ Real.pi / 2
    · rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩)]
      exact cos_le_exp_neg_sq_div_two_of_Icc hw0 hpi
    · replace hpi : Real.pi / 2 < w := not_le.mp hpi
      have hpi_ub : w ≤ Real.pi := by linarith [Real.two_le_pi]
      have hcos_nonpos : Real.cos w ≤ 0 := by
        have h1 : Real.cos w = -Real.sin (w - Real.pi / 2) := by
          rw [Real.sin_sub_pi_div_two]
          ring
        rw [h1]
        have hsin : 0 ≤ Real.sin (w - Real.pi / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        linarith
      rw [abs_of_nonpos hcos_nonpos]
      have hcos_mono : Real.cos (174 / 100) ≤ Real.cos w :=
        Real.strictAntiOn_cos.antitoneOn ⟨hw0, hpi_ub⟩
          ⟨by norm_num, by linarith [Real.two_le_pi]⟩ hw1
      have hexp_mono : Real.exp (-((174 / 100 : ℝ) ^ 2) / 2) ≤ Real.exp (-(w ^ 2) / 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have hcos_lb : (1 : ℝ) - (174 / 100 : ℝ) ^ 2 / 2 + (174 / 100 : ℝ) ^ 4 / 24 -
          (174 / 100 : ℝ) ^ 6 / 720 ≤ Real.cos (174 / 100) :=
        cos_taylor6_le (by norm_num)
      have hexp_lb : (1 - (174 / 100 : ℝ) ^ 2 / 16) ^ 8 ≤
          Real.exp (-((174 / 100 : ℝ) ^ 2) / 2) := by
        have hstep : 1 - (174 / 100 : ℝ) ^ 2 / 16 ≤ Real.exp (-((174 / 100 : ℝ) ^ 2) / 16) := by
          have := Real.add_one_le_exp (-((174 / 100 : ℝ) ^ 2) / 16)
          linarith
        calc (1 - (174 / 100 : ℝ) ^ 2 / 16) ^ 8
            ≤ (Real.exp (-((174 / 100 : ℝ) ^ 2) / 16)) ^ 8 :=
              pow_le_pow_left₀ (by norm_num) hstep 8
          _ = Real.exp (8 * (-((174 / 100 : ℝ) ^ 2) / 16)) := (Real.exp_nat_mul _ 8).symm
          _ = Real.exp (-((174 / 100 : ℝ) ^ 2) / 2) := by congr 1; ring
      have hnum : (0 : ℝ) ≤
          (1 - (174 / 100 : ℝ) ^ 2 / 2 + (174 / 100 : ℝ) ^ 4 / 24 -
            (174 / 100 : ℝ) ^ 6 / 720) +
          (1 - (174 / 100 : ℝ) ^ 2 / 16) ^ 8 := by
        norm_num
      linarith
  have := hmain |v| (abs_nonneg v) hv
  rw [sq_abs] at this
  by_cases hv0 : 0 ≤ v
  · rwa [abs_of_nonneg hv0] at this
  · rw [abs_of_neg (not_le.mp hv0), Real.cos_neg] at this
    exact this

end CosExpBound

/-! ## 4. Ky Appendix E.2.1 Characteristic-Function Bounds -/

section Charfun

/-- Per-term upper bound `d_j` in Ky Appendix E.2.1:
`0` if `c < 0` and `T * M ≤ 1.57 * k` (since `E[cos(T X)] > 0`),
otherwise `|c| * exp(-T^2 / 2)`. -/
def charfunTermBound (M k T c : ℝ) : ℝ :=
  if c < 0 ∧ T * M ≤ (157 / 100 : ℝ) * k then 0 else |c| * Real.exp (-(T ^ 2) / 2)

private lemma E_list_sum {n : ℕ} {α : Type*} (l : List α) (F : α → (Fin n → Bool) → ℝ) :
    E (fun x => (l.map (fun a => F a x)).sum) = (l.map (fun a => E (F a))).sum := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      exact E_const 0
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [E_add, ih]

private lemma list_sum_le_list_sum {α : Type*} (l : List α) {f g : α → ℝ}
    (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a List.mem_cons_self)
        (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma abs_E_cos_linSum_le_exp {n : ℕ} {T : ℝ} {a : Fin n → ℝ}
    (hsum : ∑ i : Fin n, a i ^ 2 = 1)
    (hbound : ∀ i : Fin n, |T * a i| ≤ 174 / 100) :
    |E (fun x : Fin n → Bool => Real.cos (T * linSum a x))| ≤ Real.exp (-(T ^ 2) / 2) := by
  rw [show (fun x : Fin n → Bool => Real.cos (T * linSum a x)) =
      fun x => Real.cos (T * ∑ i : Fin n, a i * sgn (x i)) from rfl, E_cos_linSum]
  rw [Finset.abs_prod]
  calc ∏ i : Fin n, |Real.cos (T * a i)|
      ≤ ∏ i : Fin n, Real.exp (-((T * a i) ^ 2) / 2) :=
        prod_le_prod_nonneg Finset.univ (fun i _ => abs_nonneg _)
          (fun i _ => abs_cos_le_exp_neg_sq_div_two (hbound i))
    _ = Real.exp (∑ i : Fin n, -((T * a i) ^ 2) / 2) := (Real.exp_sum Finset.univ _).symm
    _ = Real.exp (-(T ^ 2) / 2) := by
        congr 1
        have hrew : (∑ i : Fin n, -((T * a i) ^ 2) / 2) =
            (-(T ^ 2) / 2) * ∑ i : Fin n, a i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hrew, hsum, mul_one]

private lemma cos_pos_of_abs_le_157 {v : ℝ} (hv : |v| ≤ 157 / 100) : 0 < Real.cos v := by
  have ht : (7073 / 10000 : ℝ) ≤ Real.cos (157 / 200) := by
    have h6 := cos_taylor6_le (v := (157 / 200 : ℝ)) (by norm_num)
    have hnum : (7073 / 10000 : ℝ) ≤
        1 - (157 / 200 : ℝ) ^ 2 / 2 + (157 / 200 : ℝ) ^ 4 / 24 - (157 / 200 : ℝ) ^ 6 / 720 := by
      norm_num
    linarith
  have hcos157 : 0 < Real.cos (157 / 100) := by
    have h2 : Real.cos (157 / 100) = 2 * Real.cos (157 / 200) ^ 2 - 1 := by
      rw [show (157 / 100 : ℝ) = 2 * (157 / 200) by norm_num, Real.cos_two_mul]
    rw [h2]
    nlinarith
  have h157_lt : (157 / 100 : ℝ) < Real.pi / 2 := by
    by_contra hge
    have hle : Real.pi / 2 ≤ 157 / 100 := not_lt.mp hge
    have hanti : Real.cos (157 / 100) ≤ Real.cos (Real.pi / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by norm_num, by linarith [Real.two_le_pi]⟩ hle
    rw [Real.cos_pi_div_two] at hanti
    linarith
  have hv' := abs_le.mp hv
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

private lemma E_cos_linSum_pos {n : ℕ} {T : ℝ} {a : Fin n → ℝ}
    (hbound : ∀ i : Fin n, |T * a i| ≤ 157 / 100) :
    0 < E (fun x : Fin n → Bool => Real.cos (T * linSum a x)) := by
  rw [show (fun x : Fin n → Bool => Real.cos (T * linSum a x)) =
      fun x => Real.cos (T * ∑ i : Fin n, a i * sgn (x i)) from rfl, E_cos_linSum]
  exact Finset.prod_pos fun i _ => cos_pos_of_abs_le_157 (hbound i)

/-- Ky Appendix E.2.1 single-row characteristic-function bound on `W1 f`.
Given row parameters `M, k, y, l, z, b` and cosine terms `(T_j, c_j)` satisfying
the pointwise majorant (E.12) and expectation bound (E.13), every Boolean function `f`
satisfies `W1 f ≤ max(k * (1 - E f), y + l * (1 - E f))^2 / M^2`. -/
theorem charfun_row {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    {M k y l z b : ℝ} (hM : 0 < M) (hk : 0 < k) (hl : 0 ≤ l)
    (terms : List (ℝ × ℝ))
    (hT_nonneg : ∀ p ∈ terms, 0 ≤ p.1)
    (hT_cap : ∀ p ∈ terms, p.1 * M ≤ (174 / 100 : ℝ) * k)
    (hE12 : ∀ x : ℝ, 0 ≤ x →
      max 0 (M * x - l) ≤ z + b * x ^ 2 + (terms.map (fun p => p.2 * Real.cos (p.1 * x))).sum)
    (hE13 : z + b + (terms.map (fun p => charfunTermBound M k p.1 p.2)).sum ≤ y) :
    W1 f ≤ (max (k * (1 - E f)) (y + l * (1 - E f))) ^ 2 / M ^ 2 := by
  set τ : ℝ := 1 - E f
  have hτ : 0 ≤ τ := sub_nonneg.mpr (E_le_one_of_isBoolean hf)
  have hW1_nonneg : 0 ≤ W1 f := Finset.sum_nonneg fun i _ => sq_nonneg _
  set s : ℝ := Real.sqrt (W1 f)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = W1 f := Real.sq_sqrt hW1_nonneg
  suffices hsqrt : s ≤ max (k * τ) (y + l * τ) / M by
    rw [← hs_sq, ← div_pow]
    exact pow_le_pow_left₀ hs_nonneg hsqrt 2
  by_cases hsmall : s ≤ k * τ / M
  · exact hsmall.trans (div_le_div_of_nonneg_right (le_max_left _ _) hM.le)
  · replace hsmall : k * τ / M < s := not_le.mp hsmall
    have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hsmall
    have hW1_pos : 0 < W1 f := by rw [← hs_sq]; positivity
    let a : Fin n → ℝ := fun i => fc f {i} / s
    let X : (Fin n → Bool) → ℝ := linSum a
    have ha_sq : ∑ i : Fin n, a i ^ 2 = 1 := by
      have : ∑ i : Fin n, (fc f {i} / s) ^ 2 = (∑ i : Fin n, fc f {i} ^ 2) / s ^ 2 := by
        simp_rw [div_pow, ← Finset.sum_div]
      rw [this, show ∑ i : Fin n, fc f {i} ^ 2 = W1 f from rfl, hs_sq, div_self hW1_pos.ne']
    have hEX2 : E (fun x => X x ^ 2) = 1 := (E_linSum_sq a).trans ha_sq
    have ha_bound : ∀ i : Fin n, |a i| ≤ M / k := by
      intro i
      have hfc : |fc f {i}| ≤ τ := abs_fc_singleton_le_one_sub_mean hf i
      have hdiv : |a i| ≤ τ / s := by
        dsimp [a]
        rw [abs_div, abs_of_pos hs_pos]
        exact div_le_div_of_nonneg_right hfc hs_pos.le
      have hτs : τ / s ≤ M / k := by
        rw [div_le_div_iff₀ hs_pos hk]
        have : k * τ < M * s := by
          have := (div_lt_iff₀ hM).mp hsmall
          linarith
        linarith
      exact hdiv.trans hτs
    have hEuX : E (fun x => antisym f x * X x) = s := by
      have hrew : (fun x => antisym f x * X x) =
          fun x => ∑ i : Fin n, a i * (antisym f x * chi {i} x) := by
        funext x
        dsimp [X, linSum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [chi_singleton]
        ring
      rw [hrew, E_sum]
      have hterm : ∀ i : Fin n, E (fun x => a i * (antisym f x * chi {i} x)) =
          fc f {i} ^ 2 / s := by
        intro i
        rw [E_smul]
        change a i * fc (antisym f) {i} = fc f {i} ^ 2 / s
        rw [fc_antisym_singleton]
        dsimp [a]
        ring
      simp_rw [hterm, ← Finset.sum_div]
      change W1 f / s = s
      rw [← hs_sq, sq, mul_div_cancel_right₀ s hs_pos.ne']
    -- Linear functional bound (E.11) with λ = l / M ≥ 0
    have hE11_pt : ∀ x : Fin n → Bool,
        M * (antisym f x * X x) ≤ l * |antisym f x| + max 0 (M * |X x| - l) := by
      intro x
      have hu1 : |antisym f x| ≤ 1 := abs_antisym_le_one hf x
      have hu0 : 0 ≤ |antisym f x| := abs_nonneg _
      have hux : antisym f x * X x ≤ |antisym f x| * |X x| := by
        rw [← abs_mul]
        exact le_abs_self _
      have hM_ux : M * (antisym f x * X x) ≤ |antisym f x| * (M * |X x|) := by
        have := mul_le_mul_of_nonneg_left hux hM.le
        linarith
      by_cases hX : M * |X x| ≤ l
      · have h1 : |antisym f x| * (M * |X x|) ≤ |antisym f x| * l :=
          mul_le_mul_of_nonneg_left hX hu0
        have h2 : 0 ≤ max 0 (M * |X x| - l) := le_max_left _ _
        linarith
      · replace hX : l < M * |X x| := not_le.mp hX
        have h1 : |antisym f x| * (M * |X x| - l) ≤ 1 * (M * |X x| - l) :=
          mul_le_mul_of_nonneg_right hu1 (by linarith)
        have h2 : M * |X x| - l ≤ max 0 (M * |X x| - l) := le_max_right _ _
        linarith
    have hMs_le : M * s ≤ l * τ + E (fun x => max 0 (M * |X x| - l)) := by
      have hE := E_mono hE11_pt
      rw [E_smul, hEuX, E_add, E_smul] at hE
      have hτ_le := mul_le_mul_of_nonneg_left (E_abs_antisym_le hf) hl
      linarith
    -- Apply (E.12) at |X x| ≥ 0 and take expectations
    have hE12_E : E (fun x => max 0 (M * |X x| - l)) ≤
        z + b + (terms.map (fun p => p.2 * E (fun x => Real.cos (p.1 * X x)))).sum := by
      have hpt : ∀ x : Fin n → Bool,
          max 0 (M * |X x| - l) ≤
          z + b * X x ^ 2 + (terms.map (fun p => p.2 * Real.cos (p.1 * X x))).sum := by
        intro x
        have h := hE12 |X x| (abs_nonneg _)
        rw [sq_abs] at h
        have hcos_eq : (terms.map (fun p => p.2 * Real.cos (p.1 * |X x|))).sum =
            (terms.map (fun p => p.2 * Real.cos (p.1 * X x))).sum := by
          congr 1
          refine List.map_congr_left fun p _ => ?_
          by_cases hXx : 0 ≤ X x
          · rw [abs_of_nonneg hXx]
          · rw [abs_of_neg (not_le.mp hXx), mul_neg, Real.cos_neg]
        rwa [hcos_eq] at h
      have hE := E_mono hpt
      rw [E_add, E_add, E_const, E_smul, hEX2, mul_one, E_list_sum] at hE
      have hsmul : terms.map (fun p => E (fun x => p.2 * Real.cos (p.1 * X x))) =
          terms.map (fun p => p.2 * E (fun x => Real.cos (p.1 * X x))) := by
        refine List.map_congr_left fun p _ => E_smul p.2 _
      rwa [hsmul] at hE
    -- Bound each characteristic-function term by `charfunTermBound`
    have hterms_le :
        (terms.map (fun p => p.2 * E (fun x => Real.cos (p.1 * X x)))).sum ≤
        (terms.map (fun p => charfunTermBound M k p.1 p.2)).sum := by
      refine list_sum_le_list_sum terms fun p hp => ?_
      have hT0 : 0 ≤ p.1 := hT_nonneg p hp
      have hT174 : ∀ i : Fin n, |p.1 * a i| ≤ 174 / 100 := by
        intro i
        rw [abs_mul, abs_of_nonneg hT0]
        calc p.1 * |a i| ≤ p.1 * (M / k) := mul_le_mul_of_nonneg_left (ha_bound i) hT0
          _ = (p.1 * M) / k := by ring
          _ ≤ ((174 / 100 : ℝ) * k) / k := div_le_div_of_nonneg_right (hT_cap p hp) hk.le
          _ = 174 / 100 := mul_div_cancel_right₀ _ hk.ne'
      unfold charfunTermBound
      split_ifs with hcond
      · rcases hcond with ⟨hc_neg, hT157⟩
        have hpos : 0 < E (fun x => Real.cos (p.1 * X x)) := by
          refine E_cos_linSum_pos fun i => ?_
          rw [abs_mul, abs_of_nonneg hT0]
          calc p.1 * |a i| ≤ p.1 * (M / k) := mul_le_mul_of_nonneg_left (ha_bound i) hT0
            _ = (p.1 * M) / k := by ring
            _ ≤ ((157 / 100 : ℝ) * k) / k := div_le_div_of_nonneg_right hT157 hk.le
            _ = 157 / 100 := mul_div_cancel_right₀ _ hk.ne'
        nlinarith
      · have habs := abs_E_cos_linSum_le_exp ha_sq hT174
        calc p.2 * E (fun x => Real.cos (p.1 * X x))
            ≤ |p.2 * E (fun x => Real.cos (p.1 * X x))| := le_abs_self _
          _ = |p.2| * |E (fun x => Real.cos (p.1 * X x))| := abs_mul _ _
          _ ≤ |p.2| * Real.exp (-(p.1 ^ 2) / 2) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    have hMs_final : M * s ≤ y + l * τ := by linarith
    have hs_y : s ≤ (y + l * τ) / M := (le_div_iff₀ hM).mpr (by linarith)
    exact hs_y.trans (div_le_div_of_nonneg_right (le_max_right _ _) hM.le)

/-- Alias for `charfun_row` in Ky Appendix E.2.1 notation. -/
theorem W1_le_charfun {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    {M k y l z b : ℝ} (hM : 0 < M) (hk : 0 < k) (hl : 0 ≤ l)
    (terms : List (ℝ × ℝ))
    (hT_nonneg : ∀ p ∈ terms, 0 ≤ p.1)
    (hT_cap : ∀ p ∈ terms, p.1 * M ≤ (174 / 100 : ℝ) * k)
    (hE12 : ∀ x : ℝ, 0 ≤ x →
      max 0 (M * x - l) ≤ z + b * x ^ 2 + (terms.map (fun p => p.2 * Real.cos (p.1 * x))).sum)
    (hE13 : z + b + (terms.map (fun p => charfunTermBound M k p.1 p.2)).sum ≤ y) :
    W1 f ≤ (max (k * (1 - E f)) (y + l * (1 - E f))) ^ 2 / M ^ 2 :=
  charfun_row hf hM hk hl terms hT_nonneg hT_cap hE12 hE13

/-- Generic rational-coefficient characteristic-function bound on an interval `E f ∈ [ℓ, h]`:
given a finite list of rational `(t_j, c_j)` pairs (with frequency `T_j = (t_j : ℝ)`),
row parameters `M, k, y, l, z, b`, and an interval `[ℓ, h]` for `E f`,
certifies `W1 f ≤ A` whenever `(max (k * (1 - ℓ)) (y + l * (1 - ℓ)))^2 / M^2 ≤ A`. -/
theorem W1_le_of_charfun_poly {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    {ℓ h A : ℝ} (hmean : ℓ ≤ E f ∧ E f ≤ h)
    {M k y l z b : ℚ} (hM : (0 : ℚ) < M) (hk : (0 : ℚ) < k) (hl : (0 : ℚ) ≤ l)
    (terms : List (ℚ × ℚ))
    (hT_nonneg : ∀ p ∈ terms, (0 : ℚ) ≤ p.1)
    (hT_cap : ∀ p ∈ terms, p.1 * M ≤ (174 / 100 : ℚ) * k)
    (hE12 : ∀ x : ℝ, 0 ≤ x →
      max 0 ((M : ℝ) * x - (l : ℝ)) ≤
        (z : ℝ) + (b : ℝ) * x ^ 2 +
          (terms.map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum)
    (hE13 : (z : ℝ) + (b : ℝ) +
      (terms.map (fun p => charfunTermBound (M : ℝ) (k : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ (y : ℝ))
    (hA : (max ((k : ℝ) * (1 - ℓ)) ((y : ℝ) + (l : ℝ) * (1 - ℓ))) ^ 2 / (M : ℝ) ^ 2 ≤ A) :
    W1 f ≤ A := by
  let rterms : List (ℝ × ℝ) := terms.map (fun p => ((p.1 : ℝ), (p.2 : ℝ)))
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hl' : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hT_nonneg' : ∀ p ∈ rterms, (0 : ℝ) ≤ p.1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    dsimp only
    exact_mod_cast hT_nonneg q hq
  have hT_cap' : ∀ p ∈ rterms, p.1 * (M : ℝ) ≤ (174 / 100 : ℝ) * (k : ℝ) := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    dsimp only
    have hq' : ((q.1 * M : ℚ) : ℝ) ≤ (((174 / 100 : ℚ) * k : ℚ) : ℝ) :=
      Rat.cast_le.mpr (hT_cap q hq)
    push_cast at hq'
    exact hq'
  have hE12' : ∀ x : ℝ, 0 ≤ x →
      max 0 ((M : ℝ) * x - (l : ℝ)) ≤
        (z : ℝ) + (b : ℝ) * x ^ 2 + (rterms.map (fun p => p.2 * Real.cos (p.1 * x))).sum := by
    intro x hx
    have hmap : rterms.map (fun p => p.2 * Real.cos (p.1 * x)) =
        terms.map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x)) := by
      dsimp only [rterms]
      rw [List.map_map]
      rfl
    rw [hmap]
    exact hE12 x hx
  have hE13' : (z : ℝ) + (b : ℝ) +
      (rterms.map (fun p => charfunTermBound (M : ℝ) (k : ℝ) p.1 p.2)).sum ≤ (y : ℝ) := by
    have hmap : rterms.map (fun p => charfunTermBound (M : ℝ) (k : ℝ) p.1 p.2) =
        terms.map (fun p => charfunTermBound (M : ℝ) (k : ℝ) (p.1 : ℝ) (p.2 : ℝ)) := by
      dsimp only [rterms]
      rw [List.map_map]
      rfl
    rw [hmap]
    exact hE13
  have hrow := charfun_row hf hM' hk' hl' rterms hT_nonneg' hT_cap' hE12' hE13'
  have hτ_nonneg : 0 ≤ 1 - E f := sub_nonneg.mpr (E_le_one_of_isBoolean hf)
  have hτ_le : 1 - E f ≤ 1 - ℓ := by linarith [hmean.1]
  have hmax_nonneg : 0 ≤ max ((k : ℝ) * (1 - E f)) ((y : ℝ) + (l : ℝ) * (1 - E f)) :=
    le_trans (mul_nonneg hk'.le hτ_nonneg) (le_max_left _ _)
  have hmax_le :
      max ((k : ℝ) * (1 - E f)) ((y : ℝ) + (l : ℝ) * (1 - E f)) ≤
      max ((k : ℝ) * (1 - ℓ)) ((y : ℝ) + (l : ℝ) * (1 - ℓ)) :=
    max_le_max (mul_le_mul_of_nonneg_left hτ_le hk'.le)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hτ_le hl'))
  have hmono :
      (max ((k : ℝ) * (1 - E f)) ((y : ℝ) + (l : ℝ) * (1 - E f))) ^ 2 / (M : ℝ) ^ 2 ≤
      (max ((k : ℝ) * (1 - ℓ)) ((y : ℝ) + (l : ℝ) * (1 - ℓ))) ^ 2 / (M : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hmax_nonneg hmax_le 2) (sq_nonneg _)
  exact hrow.trans (hmono.trans hA)

end Charfun

end

end Conj39W1Bounds
