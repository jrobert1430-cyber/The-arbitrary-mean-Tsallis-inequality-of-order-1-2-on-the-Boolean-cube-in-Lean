/-
  Generic Lean 4 kernel verifier for `Conj39KyEnergy.Witness m b c α η`
  on strips `m ∈ [ℓ, h]` from exact rational/integer rectangle certificates
  (matching `tools/check_conj39_witness.py` and `scratch/conj39_wolfram/all.json`).

  Pure kernel reduction using only standard Lean foundations
  (`[propext, Classical.choice, Quot.sound]`).
-/
import Lib.Conj39WitnessCheck

namespace Conj39WitnessCert

open MflConj39 QStab Conj39KyChord Conj39KyEnergy

/-! ## Section 1: Exact `dev = (x - m)^2 * J(m, x)` and Separate Convexity of `J` -/

noncomputable def K (a b : ℝ) : ℝ :=
  1 / (4 * Real.sqrt a * (Real.sqrt a + Real.sqrt b) ^ 2)

noncomputable def J (m x : ℝ) : ℝ :=
  K (1 + m) (1 + x) + K (1 - m) (1 - x)

lemma spec_D_div_sqrt_two {t : ℝ} (ht : |t| ≤ 1) :
    Spec.D t / Real.sqrt 2 = (Real.sqrt (1 + t) + Real.sqrt (1 - t)) / 2 := by
  have ht' := abs_le.mp ht
  have h1p : 0 ≤ 1 + t := by linarith
  have h1m : 0 ≤ 1 - t := by linarith
  have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hmul : Real.sqrt (1 + t) * Real.sqrt (1 - t) = Real.sqrt (1 - t ^ 2) := by
    rw [← Real.sqrt_mul h1p]
    congr 1; ring
  have hsq : ((Real.sqrt (1 + t) + Real.sqrt (1 - t)) / 2) ^ 2 =
      (1 + Real.sqrt (1 - t ^ 2)) / 2 := by
    have hsp : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt h1p
    have hsm : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1m
    nlinarith [hmul, hsp, hsm]
  have hDsq : (Spec.D t / Real.sqrt 2) ^ 2 = (1 + Real.sqrt (1 - t ^ 2)) / 2 := by
    rw [div_pow, Spec.D, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
  have hnn1 : 0 ≤ Spec.D t / Real.sqrt 2 := by unfold Spec.D; positivity
  have hnn2 : 0 ≤ (Real.sqrt (1 + t) + Real.sqrt (1 - t)) / 2 := by positivity
  nlinarith [hsq, hDsq, hnn1, hnn2]

private lemma half_dev_id {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) / 2 + (b - a) / (4 * Real.sqrt a) =
      (a - b) ^ 2 * K a b := by
  set u := Real.sqrt a
  set v := Real.sqrt b
  have hu : 0 < u := Real.sqrt_pos.mpr ha
  have hv : 0 ≤ v := Real.sqrt_nonneg b
  have huv : 0 < u + v := by linarith
  have hu2 : u ^ 2 = a := Real.sq_sqrt ha.le
  have hv2 : v ^ 2 = b := Real.sq_sqrt hb
  unfold K
  change (u - v) / 2 + (b - a) / (4 * u) = (a - b) ^ 2 * (1 / (4 * u * (u + v) ^ 2))
  rw [← hu2, ← hv2]
  field_simp [hu.ne', huv.ne']
  ring

lemma dev_eq_sq_mul_J {m x : ℝ} (hm : |m| < 1) (hx : |x| ≤ 1) :
    dev m x = (x - m) ^ 2 * J m x := by
  have hm' := abs_lt.mp hm
  have hx' := abs_le.mp hx
  have hDm := spec_D_div_sqrt_two hm.le
  have hDx := spec_D_div_sqrt_two hx
  have hp := half_dev_id (a := 1 + m) (b := 1 + x) (by linarith) (by linarith)
  have hn := half_dev_id (a := 1 - m) (b := 1 - x) (by linarith) (by linarith)
  have hsqp : (1 + m - (1 + x)) ^ 2 = (x - m) ^ 2 := by ring
  have hsqn : (1 - m - (1 - x)) ^ 2 = (x - m) ^ 2 := by ring
  rw [hsqp] at hp
  rw [hsqn] at hn
  unfold dev force J
  have hsub : (Spec.D m - Spec.D x) / Real.sqrt 2 =
      Spec.D m / Real.sqrt 2 - Spec.D x / Real.sqrt 2 := sub_div _ _ _
  rw [hsub, hDm, hDx]
  linear_combination hp + hn

lemma K_nonneg {a b : ℝ} (ha : 0 < a) (_hb : 0 ≤ b) : 0 ≤ K a b := by
  unfold K
  have := Real.sqrt_pos.mpr ha
  have := Real.sqrt_nonneg b
  positivity

lemma J_nonneg {m x : ℝ} (hm : |m| < 1) (hx : |x| ≤ 1) : 0 ≤ J m x := by
  have hm' := abs_lt.mp hm
  have hx' := abs_le.mp hx
  exact add_nonneg (K_nonneg (by linarith) (by linarith)) (K_nonneg (by linarith) (by linarith))

private lemma sqrt_concave {x y w0 w1 : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hsum : w0 + w1 = 1) :
    w0 * Real.sqrt x + w1 * Real.sqrt y ≤ Real.sqrt (w0 * x + w1 * y) := by
  have hnn : 0 ≤ w0 * Real.sqrt x + w1 * Real.sqrt y := by positivity
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have h2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have h3 : 0 ≤ w0 * w1 * (Real.sqrt x - Real.sqrt y) ^ 2 := by positivity
  linear_combination h3 + w0*h1 + w1*h2 +
    (w0 * Real.sqrt x ^ 2 + w1 * Real.sqrt y ^ 2)*hsum

private lemma mix_pos {x y w0 w1 : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hsum : w0 + w1 = 1) :
    0 < w0 * x + w1 * y := by
  rcases hw0.eq_or_lt with h|h
  · rw [← h,zero_add] at hsum
    rw [hsum,← h,zero_mul,zero_add,one_mul];exact hy
  · positivity

private lemma inv_convex {x y w0 w1 : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hsum : w0 + w1 = 1) :
    1 / (w0 * x + w1 * y) ≤ w0 / x + w1 / y := by
  have hz : 0 < w0 * x + w1 * y := mix_pos hx hy hw0 hw1 hsum
  apply sub_nonneg.mp
  have hid : w0 / x + w1 / y - 1 / (w0 * x + w1 * y) =
      w0 * w1 * (x - y) ^ 2 / (x * y * (w0 * x + w1 * y)) := by
    field_simp [hx.ne', hy.ne', hz.ne']
    rw [show w1 = 1-w0 by linarith only [hsum]]; ring
  rw [hid]
  positivity

private lemma inv_sq_convex {x y w0 w1 : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hsum : w0 + w1 = 1) :
    1 / (w0 * x + w1 * y) ^ 2 ≤ w0 / x ^ 2 + w1 / y ^ 2 := by
  have hz : 0 < w0 * x + w1 * y := mix_pos hx hy hw0 hw1 hsum
  have h1 := inv_convex hx hy hw0 hw1 hsum
  have h2 : (1 / (w0 * x + w1 * y)) ^ 2 ≤ (w0 / x + w1 / y) ^ 2 := by
    nlinarith [h1, show 0 < 1 / (w0 * x + w1 * y) by positivity]
  have h3 : (w0 / x + w1 / y) ^ 2 ≤ w0 / x ^ 2 + w1 / y ^ 2 := by
    have h4 : 0 ≤ w0 * w1 * (1 / x - 1 / y) ^ 2 := by positivity
    have h5 : w0 / x ^ 2 + w1 / y ^ 2 - (w0 / x + w1 / y) ^ 2 =
        w0 * w1 * (1 / x - 1 / y) ^ 2 := by
      rw [show w1 = 1-w0 by linarith only [hsum]]; ring



    linarith
  calc 1 / (w0 * x + w1 * y) ^ 2 = (1 / (w0 * x + w1 * y)) ^ 2 := by rw [div_pow, one_pow]
    _ ≤ (w0 / x + w1 / y) ^ 2 := h2
    _ ≤ w0 / x ^ 2 + w1 / y ^ 2 := h3

lemma K_convex_b {a b₁ b₂ v0 v1 : ℝ} (ha : 0 < a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hsum : v0 + v1 = 1) :
    K a (v0 * b₁ + v1 * b₂) ≤ v0 * K a b₁ + v1 * K a b₂ := by
  set u := Real.sqrt a
  have hu : 0 < u := Real.sqrt_pos.mpr ha
  set s₁ := u + Real.sqrt b₁
  set s₂ := u + Real.sqrt b₂
  have hs₁ : 0 < s₁ := by linarith [Real.sqrt_nonneg b₁]
  have hs₂ : 0 < s₂ := by linarith [Real.sqrt_nonneg b₂]
  have hsc := sqrt_concave hb₁ hb₂ hv0 hv1 hsum
  have hle : v0 * s₁ + v1 * s₂ ≤ u + Real.sqrt (v0 * b₁ + v1 * b₂) := by
    dsimp only [s₁, s₂]; linear_combination hsc + u*hsum
  have hpos : 0 < v0 * s₁ + v1 * s₂ := mix_pos hs₁ hs₂ hv0 hv1 hsum
  have hmon : 1 / (u + Real.sqrt (v0 * b₁ + v1 * b₂)) ^ 2 ≤ 1 / (v0 * s₁ + v1 * s₂) ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hconv := inv_sq_convex hs₁ hs₂ hv0 hv1 hsum
  have hcomb : 1 / (u + Real.sqrt (v0 * b₁ + v1 * b₂)) ^ 2 ≤ v0 / s₁ ^ 2 + v1 / s₂ ^ 2 :=
    hmon.trans hconv
  unfold K
  have h4u : 0 < 4 * u := by positivity
  have hdiv := div_le_div_of_nonneg_right hcomb h4u.le
  calc 1 / (4 * u * (u + Real.sqrt (v0 * b₁ + v1 * b₂)) ^ 2)
      = (1 / (u + Real.sqrt (v0 * b₁ + v1 * b₂)) ^ 2) / (4 * u) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ (v0 / s₁ ^ 2 + v1 / s₂ ^ 2) / (4 * u) := hdiv
    _ = v0 * (1 / (4 * u * s₁ ^ 2)) + v1 * (1 / (4 * u * s₂ ^ 2)) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

lemma K_convex_a {a₁ a₂ b u0 u1 : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (_hb : 0 ≤ b)
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hsum : u0 + u1 = 1) :
    K (u0 * a₁ + u1 * a₂) b ≤ u0 * K a₁ b + u1 * K a₂ b := by
  set v := Real.sqrt b
  have hv : 0 ≤ v := Real.sqrt_nonneg b
  set t₁ := Real.sqrt a₁
  set t₂ := Real.sqrt a₂
  have ht₁ : 0 < t₁ := Real.sqrt_pos.mpr ha₁
  have ht₂ : 0 < t₂ := Real.sqrt_pos.mpr ha₂
  set w := u0 * t₁ + u1 * t₂
  have hw : 0 < w := mix_pos ht₁ ht₂ hu0 hu1 hsum
  have hsc : w ≤ Real.sqrt (u0 * a₁ + u1 * a₂) :=
    sqrt_concave ha₁.le ha₂.le hu0 hu1 hsum
  have hmon : 1 / (Real.sqrt (u0 * a₁ + u1 * a₂) * (Real.sqrt (u0 * a₁ + u1 * a₂) + v) ^ 2) ≤
      1 / (w * (w + v) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : w + v ≤ Real.sqrt (u0 * a₁ + u1 * a₂) + v := by linarith
    have h2 : (w + v) ^ 2 ≤ (Real.sqrt (u0 * a₁ + u1 * a₂) + v) ^ 2 := by nlinarith
    nlinarith
  have hinv1 : 1 / w ≤ u0 / t₁ + u1 / t₂ := inv_convex ht₁ ht₂ hu0 hu1 hsum
  have hinv2 : 1 / (w + v) ^ 2 ≤ u0 / (t₁ + v) ^ 2 + u1 / (t₂ + v) ^ 2 := by
    have hEq : w + v = u0 * (t₁ + v) + u1 * (t₂ + v) := by
      dsimp only [w]; linear_combination -v*hsum
    rw [hEq]
    exact inv_sq_convex (by linarith) (by linarith) hu0 hu1 hsum
  have hprod : 1 / (w * (w + v) ^ 2) ≤
      (u0 / t₁ + u1 / t₂) * (u0 / (t₁ + v) ^ 2 + u1 / (t₂ + v) ^ 2) := by
    calc 1 / (w * (w + v) ^ 2) = (1 / w) * (1 / (w + v) ^ 2) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ ≤ (u0 / t₁ + u1 / t₂) * (u0 / (t₁ + v) ^ 2 + u1 / (t₂ + v) ^ 2) :=
        mul_le_mul hinv1 hinv2 (by positivity) (by positivity)
  have hcheb : 0 ≤ (1 / t₁ - 1 / t₂) * (1 / (t₁ + v) ^ 2 - 1 / (t₂ + v) ^ 2) := by
    rcases le_or_gt t₁ t₂ with hle | hgt
    · exact mul_nonneg
        (sub_nonneg.mpr (one_div_le_one_div_of_le ht₁ hle))
        (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by nlinarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (one_div_le_one_div_of_le ht₂ hgt.le))
        (sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (by nlinarith)))
  have hcheb_id : u0 / (t₁ * (t₁ + v) ^ 2) + u1 / (t₂ * (t₂ + v) ^ 2) -
      (u0 / t₁ + u1 / t₂) * (u0 / (t₁ + v) ^ 2 + u1 / (t₂ + v) ^ 2) =
      u0 * u1 * ((1 / t₁ - 1 / t₂) * (1 / (t₁ + v) ^ 2 - 1 / (t₂ + v) ^ 2)) := by
    rw [show u1 = 1-u0 by linarith only [hsum]]; simp only [div_eq_mul_inv, mul_inv_rev]; ring



  have hcomb : 1 / (Real.sqrt (u0 * a₁ + u1 * a₂) * (Real.sqrt (u0 * a₁ + u1 * a₂) + v) ^ 2) ≤
      u0 / (t₁ * (t₁ + v) ^ 2) + u1 / (t₂ * (t₂ + v) ^ 2) := by
    have : 0 ≤ u0 * u1 * ((1 / t₁ - 1 / t₂) * (1 / (t₁ + v) ^ 2 - 1 / (t₂ + v) ^ 2)) :=
      mul_nonneg (mul_nonneg hu0 hu1) hcheb
    linarith [hmon, hprod, hcheb_id]
  unfold K
  have hdiv := div_le_div_of_nonneg_right hcomb (by norm_num : (0 : ℝ) ≤ 4)
  calc 1 / (4 * Real.sqrt (u0 * a₁ + u1 * a₂) * (Real.sqrt (u0 * a₁ + u1 * a₂) + v) ^ 2)
      = (1 / (Real.sqrt (u0 * a₁ + u1 * a₂) * (Real.sqrt (u0 * a₁ + u1 * a₂) + v) ^ 2)) / 4 := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ (u0 / (t₁ * (t₁ + v) ^ 2) + u1 / (t₂ * (t₂ + v) ^ 2)) / 4 := hdiv
    _ = u0 * (1 / (4 * t₁ * (t₁ + v) ^ 2)) + u1 * (1 / (4 * t₂ * (t₂ + v) ^ 2)) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

lemma K_bilinear {a₁ a₂ b₁ b₂ u0 u1 v0 v1 : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (husum : u0 + u1 = 1)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hvsum : v0 + v1 = 1) :
    K (u0 * a₁ + u1 * a₂) (v0 * b₁ + v1 * b₂) ≤
      u0 * v0 * K a₁ b₁ + u0 * v1 * K a₁ b₂ + u1 * v0 * K a₂ b₁ + u1 * v1 * K a₂ b₂ := by
  have hb : 0 ≤ v0 * b₁ + v1 * b₂ := by positivity
  have h1 := K_convex_a ha₁ ha₂ hb hu0 hu1 husum
  have h2 := K_convex_b ha₁ hb₁ hb₂ hv0 hv1 hvsum
  have h3 := K_convex_b ha₂ hb₁ hb₂ hv0 hv1 hvsum
  linear_combination h1 + u0*h2 + u1*h3

lemma J_bilinear {mL mR xL xR u0 u1 v0 v1 : ℝ}
    (hmL : |mL| < 1) (hmR : |mR| < 1) (hxL : |xL| ≤ 1) (hxR : |xR| ≤ 1)
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (husum : u0 + u1 = 1)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hvsum : v0 + v1 = 1) :
    J (u0 * mL + u1 * mR) (v0 * xL + v1 * xR) ≤
      u0 * v0 * J mL xL + u0 * v1 * J mL xR + u1 * v0 * J mR xL + u1 * v1 * J mR xR := by
  have hmL' := abs_lt.mp hmL
  have hmR' := abs_lt.mp hmR
  have hxL' := abs_le.mp hxL
  have hxR' := abs_le.mp hxR
  have hp1 : 1 + (u0 * mL + u1 * mR) = u0 * (1 + mL) + u1 * (1 + mR) := by linarith only [husum,hvsum]
  have hp2 : 1 + (v0 * xL + v1 * xR) = v0 * (1 + xL) + v1 * (1 + xR) := by linarith only [husum,hvsum]
  have hm1 : 1 - (u0 * mL + u1 * mR) = u0 * (1 - mL) + u1 * (1 - mR) := by linarith only [husum,hvsum]
  have hm2 : 1 - (v0 * xL + v1 * xR) = v0 * (1 - xL) + v1 * (1 - xR) := by linarith only [husum,hvsum]
  unfold J
  rw [hp1, hp2, hm1, hm2]
  have hK1 := K_bilinear (a₁ := 1 + mL) (a₂ := 1 + mR) (b₁ := 1 + xL) (b₂ := 1 + xR)
    (by linarith) (by linarith) (by linarith) (by linarith) hu0 hu1 husum hv0 hv1 hvsum
  have hK2 := K_bilinear (a₁ := 1 - mL) (a₂ := 1 - mR) (b₁ := 1 - xL) (b₂ := 1 - xR)
    (by linarith) (by linarith) (by linarith) (by linarith) hu0 hu1 husum hv0 hv1 hvsum
  linarith

lemma K_le_of_sqrt_lb {a b u v : ℝ} (_ha : 0 < a) (_hb : 0 ≤ b)
    (hu : 0 < u) (hv : 0 ≤ v) (hua : u ^ 2 ≤ a) (hvb : v ^ 2 ≤ b) :
    K a b ≤ 1 / (4 * u * (u + v) ^ 2) := by
  have hsu : u ≤ Real.sqrt a := by
    rw [← Real.sqrt_sq hu.le]; exact Real.sqrt_le_sqrt hua
  have hsv : v ≤ Real.sqrt b := by
    rw [← Real.sqrt_sq hv]; exact Real.sqrt_le_sqrt hvb
  unfold K
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : u + v ≤ Real.sqrt a + Real.sqrt b := by linarith
  have h2 : (u + v) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by nlinarith
  exact mul_le_mul (by linarith only [hsu]) h2 (by positivity) (by positivity)

/-! ## Section 2: Chord Slope Lower Bound -/

private lemma fourth_diff_id {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fourth a - fourth b) * ((Real.sqrt a + Real.sqrt b) * (fourth a + fourth b)) = a - b := by
  have hs : ∀ t : ℝ, fourth t ^ 2 = Real.sqrt t := fun t => Real.sq_sqrt (Real.sqrt_nonneg t)
  have h1 : (fourth a - fourth b) * (fourth a + fourth b) = Real.sqrt a - Real.sqrt b := by
    nlinarith [hs a, hs b]
  have h2 : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  calc (fourth a - fourth b) * ((Real.sqrt a + Real.sqrt b) * (fourth a + fourth b))
      = ((fourth a - fourth b) * (fourth a + fourth b)) * (Real.sqrt a + Real.sqrt b) := by ring
    _ = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by rw [h1]
    _ = a - b := h2

private lemma sqrt_le_of_sq {a s : ℝ} (hs : 0 ≤ s) (h : a ≤ s ^ 2) : Real.sqrt a ≤ s := by
  calc Real.sqrt a ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt h
    _ = s := Real.sqrt_sq hs

lemma slope_le_chord {p q pL pR qL qR s_ap f_ap s_bp f_bp s_am f_am s_bm f_bm sl : ℝ}
    (hp : |p| < 1) (hq : |q| < 1)
    (hpL : pL ≤ p) (hpR : p ≤ pR) (hqL : qL ≤ q) (hqR : q ≤ qR)
    (hs_ap : 0 < s_ap) (hf_ap : 0 < f_ap) (hs_bp : 0 < s_bp) (hf_bp : 0 < f_bp)
    (hs_am : 0 < s_am) (hf_am : 0 < f_am) (hs_bm : 0 < s_bm) (hf_bm : 0 < f_bm)
    (h1 : 1 + pR ≤ s_ap ^ 2) (h2 : s_ap ≤ f_ap ^ 2)
    (h3 : 1 + qR ≤ s_bp ^ 2) (h4 : s_bp ≤ f_bp ^ 2)
    (h5 : 1 - pL ≤ s_am ^ 2) (h6 : s_am ≤ f_am ^ 2)
    (h7 : 1 - qL ≤ s_bm ^ 2) (h8 : s_bm ≤ f_bm ^ 2)
    (hsl0 : 0 ≤ sl)
    (hsl : sl ^ 2 * ((s_ap + s_bp) * (f_ap + f_bp)) ^ 2 *
        ((s_am + s_bm) * (f_am + f_bm)) ^ 2 ≤
      2 * (((s_am + s_bm) * (f_am + f_bm)) ^ 2 + ((s_ap + s_bp) * (f_ap + f_bp)) ^ 2)) :
    sl * |q - p| ≤ chord q p := by
  have hp' := abs_lt.mp hp
  have hq' := abs_lt.mp hq
  have hap : 0 < 1 + p := by linarith
  have hbp : 0 < 1 + q := by linarith
  have ham : 0 < 1 - p := by linarith
  have hbm : 0 < 1 - q := by linarith
  set Dp := (s_ap + s_bp) * (f_ap + f_bp)
  set Dm := (s_am + s_bm) * (f_am + f_bm)
  have hDp : 0 < Dp := by positivity
  have hDm : 0 < Dm := by positivity
  have h_sap : Real.sqrt (1 + p) ≤ s_ap := sqrt_le_of_sq hs_ap.le (by linarith)
  have h_fap : fourth (1 + p) ≤ f_ap := sqrt_le_of_sq hf_ap.le (h_sap.trans h2)
  have h_sbp : Real.sqrt (1 + q) ≤ s_bp := sqrt_le_of_sq hs_bp.le (by linarith)
  have h_fbp : fourth (1 + q) ≤ f_bp := sqrt_le_of_sq hf_bp.le (h_sbp.trans h4)
  have h_sam : Real.sqrt (1 - p) ≤ s_am := sqrt_le_of_sq hs_am.le (by linarith)
  have h_fam : fourth (1 - p) ≤ f_am := sqrt_le_of_sq hf_am.le (h_sam.trans h6)
  have h_sbm : Real.sqrt (1 - q) ≤ s_bm := sqrt_le_of_sq hs_bm.le (by linarith)
  have h_fbm : fourth (1 - q) ≤ f_bm := sqrt_le_of_sq hf_bm.le (h_sbm.trans h8)
  set Dp_act := (Real.sqrt (1 + q) + Real.sqrt (1 + p)) * (fourth (1 + q) + fourth (1 + p))
  set Dm_act := (Real.sqrt (1 - q) + Real.sqrt (1 - p)) * (fourth (1 - q) + fourth (1 - p))
  have hDp_act_pos : 0 < Dp_act := by
    have := Real.sqrt_pos.mpr hap; have := Real.sqrt_pos.mpr hbp
    have : 0 < fourth (1 + p) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hap)
    have : 0 < fourth (1 + q) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hbp)
    positivity
  have hDm_act_pos : 0 < Dm_act := by
    have := Real.sqrt_pos.mpr ham; have := Real.sqrt_pos.mpr hbm
    have : 0 < fourth (1 - p) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ham)
    have : 0 < fourth (1 - q) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hbm)
    positivity
  have hDp_le : Dp_act ≤ Dp := by
    dsimp only [Dp_act, Dp]
    exact mul_le_mul (by linarith) (by linarith) (by unfold fourth; positivity) (by positivity)
  have hDm_le : Dm_act ≤ Dm := by
    dsimp only [Dm_act, Dm]
    exact mul_le_mul (by linarith) (by linarith) (by unfold fourth; positivity) (by positivity)
  have hidp : fourth (1 + q) - fourth (1 + p) = (q - p) / Dp_act := by
    rw [eq_div_iff hDp_act_pos.ne']
    unfold Dp_act
    linarith only [fourth_diff_id hbp hap]

  have hidm : fourth (1 - q) - fourth (1 - p) = (p - q) / Dm_act := by
    rw [eq_div_iff hDm_act_pos.ne']
    unfold Dm_act
    linarith only [fourth_diff_id hbm ham]

  have h1p : (q - p) ^ 2 / Dp ^ 2 ≤ (fourth (1 + q) - fourth (1 + p)) ^ 2 := by
    rw [hidp, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hDp_act_pos.le hDp_le 2)
  have h1m : (q - p) ^ 2 / Dm ^ 2 ≤ (fourth (1 - q) - fourth (1 - p)) ^ 2 := by
    rw [hidm, div_pow, show (p - q) ^ 2 = (q - p) ^ 2 by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hDm_act_pos.le hDm_le 2)
  have hsl_div : sl ^ 2 ≤ 2 / Dp ^ 2 + 2 / Dm ^ 2 := by
    have hD2 : 0 < Dp ^ 2 * Dm ^ 2 := by positivity
    rw [show 2 / Dp ^ 2 + 2 / Dm ^ 2 = 2 * (Dm ^ 2 + Dp ^ 2) / (Dp ^ 2 * Dm ^ 2) by
      field_simp [hDp.ne', hDm.ne']]
    rw [le_div_iff₀ hD2]
    rw [← mul_assoc]; exact hsl
  have hsq : (sl * |q - p|) ^ 2 ≤ chord q p ^ 2 := by
    rw [mul_pow, sq_abs, chord_sq]
    have hcomb : sl ^ 2 * (q - p) ^ 2 ≤
        2 * ((q - p) ^ 2 / Dp ^ 2) + 2 * ((q - p) ^ 2 / Dm ^ 2) := by
      have := mul_le_mul_of_nonneg_right hsl_div (sq_nonneg (q - p))
      convert this using 1; ring
    linarith only [h1p, h1m, hcomb]
  exact le_of_sq_le_sq hsq (chord_nonneg q p)

/-! ## Section 3: 2D Homogeneous Bernstein Positivity Engine -/

noncomputable def evalRow (v0 v1 : ℝ) : List Int → ℝ
  | [] => 0
  | [c] => (c : ℝ)
  | c :: d :: cs => (c : ℝ) * v0 ^ (cs.length + 1) + v1 * evalRow v0 v1 (d :: cs)

noncomputable def evalPoly (u0 u1 v0 v1 : ℝ) : List (List Int) → ℝ
  | [] => 0
  | [r] => evalRow v0 v1 r
  | r :: s :: rs => evalRow v0 v1 r * u0 ^ (rs.length + 1) + u1 * evalPoly u0 u1 v0 v1 (s :: rs)

lemma evalRow_zeroRow (v0 v1 : ℝ) : ∀ n, evalRow v0 v1 (zeroRow n) = 0
  | 0 => rfl
  | 1 => by simp [zeroRow, evalRow]
  | n + 2 => by
      have ih := evalRow_zeroRow v0 v1 (n + 1)
      simp only [zeroRow, List.replicate_succ, evalRow, Int.cast_zero, zero_mul, zero_add] at ih ⊢
      rw [ih, mul_zero]

lemma evalRow_scale (v0 v1 : ℝ) (c : Int) :
    ∀ r, evalRow v0 v1 (scaleRow c r) = (c : ℝ) * evalRow v0 v1 r
  | [] => by simp [scaleRow, evalRow]
  | [x] => by simp [scaleRow, evalRow]
  | x :: y :: xs => by
      have ih := evalRow_scale v0 v1 c (y :: xs)
      simp only [scaleRow, List.map_cons, evalRow, List.length_map, Int.cast_mul] at ih ⊢
      rw [ih]; ring

lemma length_addRow : ∀ r1 r2, r1.length = r2.length → (addRow r1 r2).length = r1.length
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by simp [addRow, length_addRow xs ys (by simpa using h)]

lemma evalRow_add (v0 v1 : ℝ) :
    ∀ r1 r2, r1.length = r2.length →
      evalRow v0 v1 (addRow r1 r2) = evalRow v0 v1 r1 + evalRow v0 v1 r2
  | [], [], _ => by simp [addRow, evalRow]
  | [x], [y], _ => by simp [addRow, evalRow]
  | x :: x' :: xs, y :: y' :: ys, hlen => by
      have hlen' : (x' :: xs).length = (y' :: ys).length := by simpa using hlen
      have ih := evalRow_add v0 v1 (x' :: xs) (y' :: ys) hlen'
      have hxlen : xs.length = ys.length := by simpa using hlen'
      have hadd_tail : (addRow xs ys).length = xs.length := length_addRow xs ys hxlen
      simp only [addRow, evalRow, Int.cast_add, hadd_tail, hxlen] at ih ⊢
      rw [ih]; ring

lemma evalRow_append_zero (v0 v1 : ℝ) :
    ∀ r, r ≠ [] → evalRow v0 v1 (r ++ [0]) = v0 * evalRow v0 v1 r
  | [], h => absurd rfl h
  | [x], _ => by simp [evalRow, mul_comm]
  | x :: y :: xs, _ => by
      have ih := evalRow_append_zero v0 v1 (y :: xs) (List.cons_ne_nil _ _)
      simp only [List.cons_append, evalRow, List.length_append, List.length_singleton] at ih ⊢
      rw [ih]; ring

lemma evalRow_cons_zero (v0 v1 : ℝ) :
    ∀ r, r ≠ [] → evalRow v0 v1 (0 :: r) = v1 * evalRow v0 v1 r
  | [], h => absurd rfl h
  | x :: xs, _ => by simp [evalRow]

lemma length_mulRow (c0 c1 : Int) (r : List Int) :
    (mulRow c0 c1 r).length = r.length + 1 := by
  unfold mulRow
  rw [length_addRow]
  · simp [scaleRow]
  · simp [scaleRow]

lemma evalRow_mulRow (v0 v1 : ℝ) (c0 c1 : Int) (r : List Int) (hr : r ≠ []) :
    evalRow v0 v1 (mulRow c0 c1 r) = ((c0 : ℝ) * v0 + (c1 : ℝ) * v1) * evalRow v0 v1 r := by
  unfold mulRow
  rw [evalRow_add v0 v1 _ _ (by simp [scaleRow])]
  rw [evalRow_append_zero v0 v1 _ (by simp [scaleRow, hr])]
  rw [evalRow_cons_zero v0 v1 _ (by simp [scaleRow, hr])]
  rw [evalRow_scale, evalRow_scale]
  ring

lemma evalRow_nonneg {v0 v1 : ℝ} (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) :
    ∀ r, r.all (fun c => decide (0 ≤ c)) = true → 0 ≤ evalRow v0 v1 r
  | [], _ => by simp [evalRow]
  | [x], h => by
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at h
      simp only [evalRow]; exact_mod_cast h
  | x :: y :: xs, h => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := evalRow_nonneg hv0 hv1 (y :: xs) (by simp [List.all_cons, h.2])
      simp only [evalRow]
      have hx : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h.1
      positivity

def RectShape (m n : Nat) (p : List (List Int)) : Prop :=
  p.length = m ∧ ∀ r ∈ p, r.length = n

lemma evalPoly_scale (u0 u1 v0 v1 : ℝ) (c : Int) :
    ∀ p, evalPoly u0 u1 v0 v1 (scalePoly c p) = (c : ℝ) * evalPoly u0 u1 v0 v1 p
  | [] => by simp [scalePoly, evalPoly]
  | [r] => by simp [scalePoly, evalPoly, evalRow_scale]
  | r :: s :: rs => by
      have ih := evalPoly_scale u0 u1 v0 v1 c (s :: rs)
      simp only [scalePoly, List.map_cons, evalPoly, List.length_map, evalRow_scale] at ih ⊢
      rw [ih]; ring

lemma length_addPoly : ∀ p1 p2, p1.length = p2.length → (addPoly p1 p2).length = p1.length
  | [], [], _ => rfl
  | r1 :: p1, r2 :: p2, h => by simp [addPoly, length_addPoly p1 p2 (by simpa using h)]

lemma evalPoly_add (u0 u1 v0 v1 : ℝ) :
    ∀ p q m n, RectShape m n p → RectShape m n q →
      evalPoly u0 u1 v0 v1 (addPoly p q) =
        evalPoly u0 u1 v0 v1 p + evalPoly u0 u1 v0 v1 q
  | [], [], _, _, _, _ => by simp [addPoly, evalPoly]
  | [r1], [r2], _, n, hp, hq => by
      have hr1 : r1.length = n := hp.2 r1 (by simp)
      have hr2 : r2.length = n := hq.2 r2 (by simp)
      simp [addPoly, evalPoly, evalRow_add v0 v1 r1 r2 (hr1.trans hr2.symm)]
  | r1 :: s1 :: p1, r2 :: s2 :: p2, m + 2, n, hp, hq => by
      have hr1 : r1.length = n := hp.2 r1 (by simp)
      have hr2 : r2.length = n := hq.2 r2 (by simp)
      have hp' : RectShape (m + 1) n (s1 :: p1) :=
        ⟨by simpa using hp.1, fun r hr => hp.2 r (List.mem_cons_of_mem _ hr)⟩
      have hq' : RectShape (m + 1) n (s2 :: p2) :=
        ⟨by simpa using hq.1, fun r hr => hq.2 r (List.mem_cons_of_mem _ hr)⟩
      have ih := evalPoly_add u0 u1 v0 v1 (s1 :: p1) (s2 :: p2) (m + 1) n hp' hq'
      have hlen_p1 : p1.length = m := by simpa using hp'.1
      have hlen_p2 : p2.length = m := by simpa using hq'.1
      have hlen_add : (addPoly p1 p2).length = m := by
        rw [length_addPoly p1 p2 (hlen_p1.trans hlen_p2.symm), hlen_p1]
      simp only [addPoly, evalPoly, hlen_add, hlen_p1, hlen_p2] at ih ⊢
      rw [evalRow_add v0 v1 r1 r2 (hr1.trans hr2.symm), ih]
      ring
  | [], _ :: _, _, _, hp, hq => by have := hp.1.trans hq.1.symm; simp at this
  | _ :: _, [], _, _, hp, hq => by have := hp.1.trans hq.1.symm; simp at this
  | [_], _ :: _ :: _, _, _, hp, hq => by have := hp.1.trans hq.1.symm; simp at this
  | _ :: _ :: _, [_], _, _, hp, hq => by have := hp.1.trans hq.1.symm; simp at this
  | _ :: _ :: _, _ :: _ :: _, 0, _, hp, _ => by simp [RectShape] at hp
  | _ :: _ :: _, _ :: _ :: _, 1, _, hp, _ => by simp [RectShape] at hp

lemma rectShape_addPoly {m n : Nat} :
    ∀ {p q}, RectShape m n p → RectShape m n q → RectShape m n (addPoly p q)
  | [], [], hp, _ => hp
  | r1 :: p1, r2 :: p2, hp, hq => by
      cases m with
      | zero => simp [RectShape] at hp
      | succ k =>
        have hr1 : r1.length = n := hp.2 r1 (by simp)
        have hr2 : r2.length = n := hq.2 r2 (by simp)
        have ih := rectShape_addPoly (m := k) (n := n)
          ⟨by simpa using hp.1, fun r hr => hp.2 r (List.mem_cons_of_mem _ hr)⟩
          ⟨by simpa using hq.1, fun r hr => hq.2 r (List.mem_cons_of_mem _ hr)⟩
        refine ⟨by simp [addPoly, ih.1], fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr'
        · rw [length_addRow r1 r2 (hr1.trans hr2.symm), hr1]
        · exact ih.2 r hr'
  | [], _ :: _, hp, hq => by have := hp.1.trans hq.1.symm; simp at this
  | _ :: _, [], hp, hq => by have := hp.1.trans hq.1.symm; simp at this

lemma rectShape_scalePoly {m n : Nat} {p} (c : Int) (hp : RectShape m n p) :
    RectShape m n (scalePoly c p) := by
  refine ⟨by simp [scalePoly, hp.1], fun r hr => ?_⟩
  rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
  simp [scaleRow, hp.2 r0 hr0]

lemma evalPoly_append_zero (u0 u1 v0 v1 : ℝ) (n : Nat) :
    ∀ p, p ≠ [] → evalPoly u0 u1 v0 v1 (p ++ [zeroRow n]) = u0 * evalPoly u0 u1 v0 v1 p
  | [], h => absurd rfl h
  | [r], _ => by simp [evalPoly, evalRow_zeroRow, mul_comm]
  | r :: s :: rs, _ => by
      have ih := evalPoly_append_zero u0 u1 v0 v1 n (s :: rs) (List.cons_ne_nil _ _)
      simp only [List.cons_append, evalPoly, List.length_append, List.length_singleton] at ih ⊢
      rw [ih]; ring

lemma evalPoly_cons_zero (u0 u1 v0 v1 : ℝ) (n : Nat) :
    ∀ p, p ≠ [] → evalPoly u0 u1 v0 v1 (zeroRow n :: p) = u1 * evalPoly u0 u1 v0 v1 p
  | [], h => absurd rfl h
  | r :: rs, _ => by simp [evalPoly, evalRow_zeroRow]

lemma evalPoly_map_mulRow (u0 u1 v0 v1 : ℝ) (c0 c1 : Int) :
    ∀ p, (∀ r ∈ p, r ≠ []) →
      evalPoly u0 u1 v0 v1 (p.map (mulRow c0 c1)) =
        ((c0 : ℝ) * v0 + (c1 : ℝ) * v1) * evalPoly u0 u1 v0 v1 p
  | [], _ => by simp [evalPoly]
  | [r], h => by
      simp [evalPoly, evalRow_mulRow v0 v1 c0 c1 r (h r (by simp))]
  | r :: s :: rs, h => by
      have ih := evalPoly_map_mulRow u0 u1 v0 v1 c0 c1 (s :: rs)
        (fun t ht => h t (List.mem_cons_of_mem _ ht))
      simp only [List.map_cons, evalPoly, List.length_map] at ih ⊢
      rw [evalRow_mulRow v0 v1 c0 c1 r (h r (by simp)), ih]
      ring

lemma rectShape_mulGrid {m n : Nat} (hm : 0 < m) (hn : 0 < n) (g : Int × Int × Int × Int)
    {p} (hp : RectShape m n p) :
    RectShape (m + 1) (n + 1) (mulGrid g p) := by
  obtain ⟨a00, a01, a10, a11⟩ := g
  cases p with
  | nil => simp [RectShape] at hp; omega
  | cons r0 rs =>
    have hr0 : r0.length = n := hp.2 r0 (by simp)
    unfold mulGrid
    simp only [hr0]
    refine rectShape_addPoly ?_ ?_
    · refine ⟨by simpa using hp.1, fun r hr => ?_⟩
      rcases List.mem_append.mp hr with hr1 | hr2
      · rcases List.mem_map.mp hr1 with ⟨t, ht, rfl⟩
        rw [length_mulRow, hp.2 t ht]
      · simp only [List.mem_singleton] at hr2; subst hr2; simp [zeroRow]
    · refine ⟨by simpa using hp.1, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr2
      · simp [zeroRow]
      · rcases List.mem_map.mp hr2 with ⟨t, ht, rfl⟩
        rw [length_mulRow, hp.2 t ht]

lemma evalPoly_mulGrid (u0 u1 v0 v1 : ℝ) {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (g : Int × Int × Int × Int) {p} (hp : RectShape m n p) :
    evalPoly u0 u1 v0 v1 (mulGrid g p) =
      ((g.1 : ℝ) * u0 * v0 + (g.2.1 : ℝ) * u0 * v1 +
       (g.2.2.1 : ℝ) * u1 * v0 + (g.2.2.2 : ℝ) * u1 * v1) *
        evalPoly u0 u1 v0 v1 p := by
  obtain ⟨a00, a01, a10, a11⟩ := g
  cases p with
  | nil => simp [RectShape] at hp; omega
  | cons r0 rs =>
    have hr0 : r0.length = n := hp.2 r0 (by simp)
    have hne : ∀ r ∈ (r0 :: rs), r ≠ [] := fun r hr hnil => by
      have := hp.2 r hr; subst hnil; simp at this; omega
    have hsh0 : RectShape (m + 1) (n + 1) ((r0 :: rs).map (mulRow a00 a01) ++ [zeroRow (n + 1)]) := by
      refine ⟨by simpa using hp.1, fun r hr => ?_⟩
      rcases List.mem_append.mp hr with hr1 | hr2
      · rcases List.mem_map.mp hr1 with ⟨t, ht, rfl⟩; rw [length_mulRow, hp.2 t ht]
      · simp only [List.mem_singleton] at hr2; subst hr2; simp [zeroRow]
    have hsh1 : RectShape (m + 1) (n + 1) (zeroRow (n + 1) :: (r0 :: rs).map (mulRow a10 a11)) := by
      refine ⟨by simpa using hp.1, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr2
      · simp [zeroRow]
      · rcases List.mem_map.mp hr2 with ⟨t, ht, rfl⟩; rw [length_mulRow, hp.2 t ht]
    unfold mulGrid
    simp only [hr0]
    rw [evalPoly_add u0 u1 v0 v1 _ _ (m + 1) (n + 1) hsh0 hsh1]
    rw [evalPoly_append_zero u0 u1 v0 v1 (n + 1) _ (by simp)]
    rw [evalPoly_cons_zero u0 u1 v0 v1 (n + 1) _ (by simp)]
    rw [evalPoly_map_mulRow u0 u1 v0 v1 a00 a01 _ hne]
    rw [evalPoly_map_mulRow u0 u1 v0 v1 a10 a11 _ hne]
    ring

lemma evalPoly_nonneg {u0 u1 v0 v1 : ℝ} (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) :
    ∀ p, allNonnegPoly p = true → 0 ≤ evalPoly u0 u1 v0 v1 p
  | [], _ => by simp [evalPoly]
  | [r], h => by
      simp only [allNonnegPoly, List.all_cons, List.all_nil, Bool.and_true] at h
      exact evalRow_nonneg hv0 hv1 r h
  | r :: s :: rs, h => by
      simp only [allNonnegPoly, List.all_cons, Bool.and_eq_true] at h
      have hr := evalRow_nonneg hv0 hv1 r h.1
      have ih := evalPoly_nonneg hu0 hu1 hv0 hv1 (s :: rs) (by
        simp [allNonnegPoly, List.all_cons, h.2])
      simp only [evalPoly]
      positivity

lemma rectShape_homog5 (g1 g2 g3 g4 g5 : Int × Int × Int × Int) :
    RectShape 6 6 (homog5 g1 g2 g3 g4 g5) := by
  have h0 : RectShape 1 1 [[1]] := ⟨rfl, fun r hr => by simp at hr; subst hr; rfl⟩
  have h1 := rectShape_mulGrid (by omega) (by omega) g1 h0
  have h2 := rectShape_mulGrid (by omega) (by omega) g2 h1
  have h3 := rectShape_mulGrid (by omega) (by omega) g3 h2
  have h4 := rectShape_mulGrid (by omega) (by omega) g4 h3
  exact rectShape_mulGrid (by omega) (by omega) g5 h4

noncomputable def evalGrid (u0 u1 v0 v1 : ℝ) (g : Int × Int × Int × Int) : ℝ :=
  (g.1 : ℝ) * u0 * v0 + (g.2.1 : ℝ) * u0 * v1 +
  (g.2.2.1 : ℝ) * u1 * v0 + (g.2.2.2 : ℝ) * u1 * v1

lemma evalGrid_one {u0 u1 v0 v1 : ℝ} (hu : u0 + u1 = 1) (hv : v0 + v1 = 1) :
    evalGrid u0 u1 v0 v1 oneGrid = 1 := by
  unfold evalGrid oneGrid
  simp only [Int.cast_one]
  nlinarith

lemma evalPoly_homog5 (u0 u1 v0 v1 : ℝ) (g1 g2 g3 g4 g5 : Int × Int × Int × Int) :
    evalPoly u0 u1 v0 v1 (homog5 g1 g2 g3 g4 g5) =
      evalGrid u0 u1 v0 v1 g1 * evalGrid u0 u1 v0 v1 g2 *
      evalGrid u0 u1 v0 v1 g3 * evalGrid u0 u1 v0 v1 g4 *
      evalGrid u0 u1 v0 v1 g5 := by
  have h0 : RectShape 1 1 [[1]] := ⟨rfl, fun r hr => by simp at hr; subst hr; rfl⟩
  have h1 := rectShape_mulGrid (by omega) (by omega) g1 h0
  have h2 := rectShape_mulGrid (by omega) (by omega) g2 h1
  have h3 := rectShape_mulGrid (by omega) (by omega) g3 h2
  have h4 := rectShape_mulGrid (by omega) (by omega) g4 h3
  unfold homog5
  rw [evalPoly_mulGrid u0 u1 v0 v1 (by omega) (by omega) g5 h4]
  rw [evalPoly_mulGrid u0 u1 v0 v1 (by omega) (by omega) g4 h3]
  rw [evalPoly_mulGrid u0 u1 v0 v1 (by omega) (by omega) g3 h2]
  rw [evalPoly_mulGrid u0 u1 v0 v1 (by omega) (by omega) g2 h1]
  rw [evalPoly_mulGrid u0 u1 v0 v1 (by omega) (by omega) g1 h0]
  have he0 : evalPoly u0 u1 v0 v1 [[1]] = 1 := by simp [evalPoly, evalRow]
  rw [he0]
  unfold evalGrid
  ring

/-! ## Section 5: Soundness Proofs Connecting `checkStrip` to `Conj39KyEnergy.Witness` -/

private lemma scaleQ_eq {D : Nat} {q : ℚ} (hdvd : q.den ∣ D) (_hD : 0 < D) :
    ((scaleQ D q : Int) : ℝ) = (q : ℝ) * (D : ℝ) := by
  have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (D / q.den : Nat) * q.den = D := Nat.div_mul_cancel hdvd
  have hmulR : ((D / q.den : Nat) : ℝ) * (q.den : ℝ) = (D : ℝ) := by exact_mod_cast hmul
  unfold scaleQ
  rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast]
  field_simp [hqden]
  rw [mul_assoc, mul_comm ((D / q.den : Nat) : ℝ) (q.den : ℝ), mul_comm (q.den : ℝ), hmulR]

private lemma upperRootPlus_sound {S : Nat} (hS : 0 < S) {q : ℚ} {s f : Nat}
    (h : checkUpperRootPlus S q s f = true) :
    0 < (s : ℝ) / (S : ℝ) ∧ 0 < (f : ℝ) / (S : ℝ) ∧
    1 + (q : ℝ) ≤ ((s : ℝ) / (S : ℝ)) ^ 2 ∧
    (s : ℝ) / (S : ℝ) ≤ ((f : ℝ) / (S : ℝ)) ^ 2 := by
  simp only [checkUpperRootPlus, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hf⟩, h1⟩, h2⟩ := h
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hfR : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf
  refine ⟨div_pos hsR hSR, div_pos hfR hSR, ?_, ?_⟩
  · rcases h1 with hle | hle
    · have hleR : (q.den : ℝ) + (q.num : ℝ) ≤ 0 := by exact_mod_cast hle
      have hqden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
      have : 1 + (q : ℝ) ≤ 0 := by
        rw [Rat.cast_def]
        have : 1 + (q.num : ℝ) / (q.den : ℝ) = ((q.den : ℝ) + (q.num : ℝ)) / (q.den : ℝ) := by
          field_simp [hqden.ne']
        rw [this]
        exact div_nonpos_of_nonpos_of_nonneg hleR hqden.le
      linarith [sq_nonneg ((s : ℝ) / (S : ℝ))]
    · have hleR : ((q.den : ℝ) + (q.num : ℝ)) * ((S : ℝ) * (S : ℝ)) ≤
          (s : ℝ) * (s : ℝ) * (q.den : ℝ) := by exact_mod_cast hle
      have hqden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
      rw [Rat.cast_def, div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (S : ℝ) ^ 2)]
      have h1' : (1 + (q.num : ℝ) / (q.den : ℝ)) * (S : ℝ) ^ 2 =
          ((q.den : ℝ) + (q.num : ℝ)) * ((S : ℝ) * (S : ℝ)) / (q.den : ℝ) := by
        field_simp [hqden.ne']
      rw [h1', div_le_iff₀ hqden]
      nlinarith
  · have h2R : (s : ℝ) * (S : ℝ) ≤ (f : ℝ) * (f : ℝ) := by exact_mod_cast h2
    rw [div_pow, div_le_div_iff₀ hSR (by positivity)]
    nlinarith

private lemma upperRootMinus_sound {S : Nat} (hS : 0 < S) {q : ℚ} {s f : Nat}
    (h : checkUpperRootMinus S q s f = true) :
    0 < (s : ℝ) / (S : ℝ) ∧ 0 < (f : ℝ) / (S : ℝ) ∧
    1 - (q : ℝ) ≤ ((s : ℝ) / (S : ℝ)) ^ 2 ∧
    (s : ℝ) / (S : ℝ) ≤ ((f : ℝ) / (S : ℝ)) ^ 2 := by
  simp only [checkUpperRootMinus, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hf⟩, h1⟩, h2⟩ := h
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hfR : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf
  refine ⟨div_pos hsR hSR, div_pos hfR hSR, ?_, ?_⟩
  · rcases h1 with hle | hle
    · have hleR : (q.den : ℝ) - (q.num : ℝ) ≤ 0 := by exact_mod_cast hle
      have hqden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
      have : 1 - (q : ℝ) ≤ 0 := by
        rw [Rat.cast_def]
        have : 1 - (q.num : ℝ) / (q.den : ℝ) = ((q.den : ℝ) - (q.num : ℝ)) / (q.den : ℝ) := by
          field_simp [hqden.ne']
        rw [this]
        exact div_nonpos_of_nonpos_of_nonneg hleR hqden.le
      linarith [sq_nonneg ((s : ℝ) / (S : ℝ))]
    · have hleR : ((q.den : ℝ) - (q.num : ℝ)) * ((S : ℝ) * (S : ℝ)) ≤
          (s : ℝ) * (s : ℝ) * (q.den : ℝ) := by exact_mod_cast hle
      have hqden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
      rw [Rat.cast_def, div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (S : ℝ) ^ 2)]
      have h1' : (1 - (q.num : ℝ) / (q.den : ℝ)) * (S : ℝ) ^ 2 =
          ((q.den : ℝ) - (q.num : ℝ)) * ((S : ℝ) * (S : ℝ)) / (q.den : ℝ) := by
        field_simp [hqden.ne']
      rw [h1', div_le_iff₀ hqden]
      nlinarith
  · have h2R : (s : ℝ) * (S : ℝ) ≤ (f : ℝ) * (f : ℝ) := by exact_mod_cast h2
    rw [div_pow, div_le_div_iff₀ hSR (by positivity)]
    nlinarith

private lemma checkSlope_sound {S : Nat} (hS : 0 < S) {pL pR qL qR : ℚ} {sc : SlopeCert}
    (h : checkSlope S pL pR qL qR sc = true)
    {p q : ℝ} (hp : |p| < 1) (hq : |q| < 1)
    (hpL : (pL : ℝ) ≤ p) (hpR : p ≤ (pR : ℝ))
    (hqL : (qL : ℝ) ≤ q) (hqR : q ≤ (qR : ℝ)) :
    ((sc.sl : ℝ) / (S : ℝ)) * |q - p| ≤ chord q p := by
  simp only [checkSlope, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨hsap, hfap, h1a, h1b⟩ := upperRootPlus_sound hS h1
  obtain ⟨hsbp, hfbp, h2a, h2b⟩ := upperRootPlus_sound hS h2
  obtain ⟨hsam, hfam, h3a, h3b⟩ := upperRootMinus_sound hS h3
  obtain ⟨hsbm, hfbm, h4a, h4b⟩ := upperRootMinus_sound hS h4
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have h5R : (sc.sl : ℝ) * (sc.sl : ℝ) *
      (((sc.s_ap : ℝ) + (sc.s_bp : ℝ)) * ((sc.f_ap : ℝ) + (sc.f_bp : ℝ)) *
       (((sc.s_ap : ℝ) + (sc.s_bp : ℝ)) * ((sc.f_ap : ℝ) + (sc.f_bp : ℝ)))) *
      (((sc.s_am : ℝ) + (sc.s_bm : ℝ)) * ((sc.f_am : ℝ) + (sc.f_bm : ℝ)) *
       (((sc.s_am : ℝ) + (sc.s_bm : ℝ)) * ((sc.f_am : ℝ) + (sc.f_bm : ℝ)))) ≤
    2 * (((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ))) *
      (((sc.s_am : ℝ) + (sc.s_bm : ℝ)) * ((sc.f_am : ℝ) + (sc.f_bm : ℝ)) *
       (((sc.s_am : ℝ) + (sc.s_bm : ℝ)) * ((sc.f_am : ℝ) + (sc.f_bm : ℝ))) +
       ((sc.s_ap : ℝ) + (sc.s_bp : ℝ)) * ((sc.f_ap : ℝ) + (sc.f_bp : ℝ)) *
       (((sc.s_ap : ℝ) + (sc.s_bp : ℝ)) * ((sc.f_ap : ℝ) + (sc.f_bp : ℝ)))) := by
    exact_mod_cast h5
  refine slope_le_chord hp hq hpL hpR hqL hqR
    hsap hfap hsbp hfbp hsam hfam hsbm hfbm
    h1a h1b h2a h2b h3a h3b h4a h4b (by positivity) ?_
  have hS10 : (0 : ℝ) < (S : ℝ) ^ 10 := by positivity
  rw [← mul_le_mul_iff_left₀ hS10]
  have hLHS :
      ((sc.sl : ℝ) / (S : ℝ)) ^ 2 *
        (((sc.s_ap : ℝ) / (S : ℝ) + (sc.s_bp : ℝ) / (S : ℝ)) *
         ((sc.f_ap : ℝ) / (S : ℝ) + (sc.f_bp : ℝ) / (S : ℝ))) ^ 2 *
        (((sc.s_am : ℝ) / (S : ℝ) + (sc.s_bm : ℝ) / (S : ℝ)) *
         ((sc.f_am : ℝ) / (S : ℝ) + (sc.f_bm : ℝ) / (S : ℝ))) ^ 2 * (S : ℝ) ^ 10 =
      (sc.sl : ℝ) * (sc.sl : ℝ) *
        (((sc.s_ap : ℝ) + (sc.s_bp : ℝ)) * ((sc.f_ap : ℝ) + (sc.f_bp : ℝ)) *
         (((sc.s_ap : ℝ) + (sc.s_bp : ℝ)) * ((sc.f_ap : ℝ) + (sc.f_bp : ℝ)))) *
        (((sc.s_am : ℝ) + (sc.s_bm : ℝ)) * ((sc.f_am : ℝ) + (sc.f_bm : ℝ)) *
         (((sc.s_am : ℝ) + (sc.s_bm : ℝ)) * ((sc.f_am : ℝ) + (sc.f_bm : ℝ)))) := by
    field_simp [hSR.ne']
  have hRHS :
      2 * ((((sc.s_am : ℝ) / (S : ℝ) + (sc.s_bm : ℝ) / (S : ℝ)) *
            ((sc.f_am : ℝ) / (S : ℝ) + (sc.f_bm : ℝ) / (S : ℝ))) ^ 2 +
           (((sc.s_ap : ℝ) / (S : ℝ) + (sc.s_bp : ℝ) / (S : ℝ)) *
            ((sc.f_ap : ℝ) / (S : ℝ) + (sc.f_bp : ℝ) / (S : ℝ))) ^ 2) * (S : ℝ) ^ 10 =
      2 * (((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ))) *
        (((sc.s_am : ℝ) + (sc.s_bm : ℝ)) * ((sc.f_am : ℝ) + (sc.f_bm : ℝ)) *
         (((sc.s_am : ℝ) + (sc.s_bm : ℝ)) * ((sc.f_am : ℝ) + (sc.f_bm : ℝ))) +
         ((sc.s_ap : ℝ) + (sc.s_bp : ℝ)) * ((sc.f_ap : ℝ) + (sc.f_bp : ℝ)) *
         (((sc.s_ap : ℝ) + (sc.s_bp : ℝ)) * ((sc.f_ap : ℝ) + (sc.f_bp : ℝ)))) := by
    field_simp [hSR.ne']
  rw [hLHS, hRHS]
  exact h5R

private lemma lowerRootPlus_sound {S : Nat} (hS : 0 < S) {q : ℚ} {u : Nat}
    (h : checkLowerRootPlus S q u = true) :
    ((u : ℝ) / (S : ℝ)) ^ 2 ≤ 1 + (q : ℝ) := by
  simp only [checkLowerRootPlus, decide_eq_true_eq] at h
  have hR : (u : ℝ) * (u : ℝ) * (q.den : ℝ) ≤ ((q.den : ℝ) + (q.num : ℝ)) * ((S : ℝ) * (S : ℝ)) := by
    exact_mod_cast h
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hqden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  rw [Rat.cast_def, div_pow, div_le_iff₀ (by positivity)]
  have : (1 + (q.num : ℝ) / (q.den : ℝ)) * (S : ℝ) ^ 2 =
      ((q.den : ℝ) + (q.num : ℝ)) * ((S : ℝ) * (S : ℝ)) / (q.den : ℝ) := by
    field_simp [hqden.ne']
  rw [this, le_div_iff₀ hqden]
  nlinarith

private lemma lowerRootMinus_sound {S : Nat} (hS : 0 < S) {q : ℚ} {u : Nat}
    (h : checkLowerRootMinus S q u = true) :
    ((u : ℝ) / (S : ℝ)) ^ 2 ≤ 1 - (q : ℝ) := by
  simp only [checkLowerRootMinus, decide_eq_true_eq] at h
  have hR : (u : ℝ) * (u : ℝ) * (q.den : ℝ) ≤ ((q.den : ℝ) - (q.num : ℝ)) * ((S : ℝ) * (S : ℝ)) := by
    exact_mod_cast h
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hqden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  rw [Rat.cast_def, div_pow, div_le_iff₀ (by positivity)]
  have : (1 - (q.num : ℝ) / (q.den : ℝ)) * (S : ℝ) ^ 2 =
      ((q.den : ℝ) - (q.num : ℝ)) * ((S : ℝ) * (S : ℝ)) / (q.den : ℝ) := by
    field_simp [hqden.ne']
  rw [this, le_div_iff₀ hqden]
  nlinarith

private lemma checkCornerJ_sound {S : Nat} (hS : 0 < S) {m x : ℚ}
    (hm : |(m : ℝ)| < 1) (hx : |(x : ℝ)| ≤ 1)
    {uP vP uM vM j : Nat}
    (hup : checkLowerRootPlus S m uP = true) (hum : checkLowerRootMinus S m uM = true)
    (hvp : checkLowerRootPlus S x vP = true) (hvm : checkLowerRootMinus S x vM = true)
    (hj : checkCornerJ S uP vP uM vM j = true) :
    J (m : ℝ) (x : ℝ) ≤ (j : ℝ) / (S : ℝ) := by
  simp only [checkCornerJ, Bool.and_eq_true, decide_eq_true_eq] at hj
  obtain ⟨⟨huP0, huM0⟩, hineq⟩ := hj
  have hm' := abs_lt.mp hm
  have hx' := abs_le.mp hx
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have huPR : (0 : ℝ) < (uP : ℝ) := Nat.cast_pos.mpr huP0
  have huMR : (0 : ℝ) < (uM : ℝ) := Nat.cast_pos.mpr huM0
  have hKp := K_le_of_sqrt_lb (by linarith) (by linarith) (div_pos huPR hSR) (by positivity)
    (lowerRootPlus_sound hS hup) (lowerRootPlus_sound hS hvp)
  have hKm := K_le_of_sqrt_lb (by linarith) (by linarith) (div_pos huMR hSR) (by positivity)
    (lowerRootMinus_sound hS hum) (lowerRootMinus_sound hS hvm)
  have hineqR :
      ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) *
        ((uM : ℝ) * (((uM : ℝ) + (vM : ℝ)) * ((uM : ℝ) + (vM : ℝ))) +
         (uP : ℝ) * (((uP : ℝ) + (vP : ℝ)) * ((uP : ℝ) + (vP : ℝ)))) ≤
      4 * (j : ℝ) *
        ((uP : ℝ) * (((uP : ℝ) + (vP : ℝ)) * ((uP : ℝ) + (vP : ℝ)))) *
        ((uM : ℝ) * (((uM : ℝ) + (vM : ℝ)) * ((uM : ℝ) + (vM : ℝ)))) := by
    exact_mod_cast hineq
  have hsum :
      1 / (4 * ((uP : ℝ) / (S : ℝ)) * ((uP : ℝ) / (S : ℝ) + (vP : ℝ) / (S : ℝ)) ^ 2) +
      1 / (4 * ((uM : ℝ) / (S : ℝ)) * ((uM : ℝ) / (S : ℝ) + (vM : ℝ) / (S : ℝ)) ^ 2) ≤
      (j : ℝ) / (S : ℝ) := by
    have hdP : (0 : ℝ) < (uP : ℝ) * ((uP : ℝ) + (vP : ℝ)) ^ 2 := by positivity
    have hdM : (0 : ℝ) < (uM : ℝ) * ((uM : ℝ) + (vM : ℝ)) ^ 2 := by positivity
    have hD : (0 : ℝ) < 4 * ((uP : ℝ) * ((uP : ℝ) + (vP : ℝ)) ^ 2) *
        ((uM : ℝ) * ((uM : ℝ) + (vM : ℝ)) ^ 2) * (S : ℝ) := by positivity
    rw [← mul_le_mul_iff_left₀ hD]
    have hL :
        (1 / (4 * ((uP : ℝ) / (S : ℝ)) * ((uP : ℝ) / (S : ℝ) + (vP : ℝ) / (S : ℝ)) ^ 2) +
         1 / (4 * ((uM : ℝ) / (S : ℝ)) * ((uM : ℝ) / (S : ℝ) + (vM : ℝ) / (S : ℝ)) ^ 2)) *
        (4 * ((uP : ℝ) * ((uP : ℝ) + (vP : ℝ)) ^ 2) *
         ((uM : ℝ) * ((uM : ℝ) + (vM : ℝ)) ^ 2) * (S : ℝ)) =
        ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) *
          ((uM : ℝ) * (((uM : ℝ) + (vM : ℝ)) * ((uM : ℝ) + (vM : ℝ))) +
           (uP : ℝ) * (((uP : ℝ) + (vP : ℝ)) * ((uP : ℝ) + (vP : ℝ)))) := by
      have hsp : (uP : ℝ) + (vP : ℝ) ≠ 0 := by positivity
      have hsm : (uM : ℝ) + (vM : ℝ) ≠ 0 := by positivity
      field_simp [hSR.ne', huPR.ne', huMR.ne', hsp, hsm]

    have hR' :
        ((j : ℝ) / (S : ℝ)) *
        (4 * ((uP : ℝ) * ((uP : ℝ) + (vP : ℝ)) ^ 2) *
         ((uM : ℝ) * ((uM : ℝ) + (vM : ℝ)) ^ 2) * (S : ℝ)) =
        4 * (j : ℝ) *
          ((uP : ℝ) * (((uP : ℝ) + (vP : ℝ)) * ((uP : ℝ) + (vP : ℝ)))) *
          ((uM : ℝ) * (((uM : ℝ) + (vM : ℝ)) * ((uM : ℝ) + (vM : ℝ)))) := by
      field_simp [hSR.ne']
    rw [hL, hR']
    exact hineqR
  unfold J
  linarith [hKp, hKm, hsum]

private lemma checkMidChain_sound {S : Nat} (hS : 0 < S) :
    ∀ (segs : List MidSegCert) (kStart kEnd : ℚ),
      checkMidChain S kStart kEnd segs = true →
      (kStart : ℝ) ≤ (kEnd : ℝ) ∧
      (-1 < (kStart : ℝ) → (kEnd : ℝ) < 1 →
        (kStart = kEnd ∧ sumMidContrib segs = 0) ∨
        ∃ t, Chain (kStart : ℝ) (kEnd : ℝ) t ∧
          (sumMidContrib segs : ℝ) / (S : ℝ) ≤ t)
  | [], kStart, kEnd, h => by
      simp only [checkMidChain, decide_eq_true_eq] at h
      subst h
      exact ⟨le_rfl, fun _ _ => Or.inl ⟨rfl, rfl⟩⟩
  | seg :: rest, kStart, kEnd, h => by
      simp only [checkMidChain, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hkL, hseg⟩, hrest⟩ := h
      subst hkL
      simp only [checkMidSeg, Bool.and_eq_true, decide_eq_true_eq] at hseg
      obtain ⟨⟨hlt, hsl⟩, hcontrib⟩ := hseg
      have hltR : (seg.kL : ℝ) < (seg.kR : ℝ) := by exact_mod_cast hlt
      obtain ⟨hle_rest, hchain_rest⟩ := checkMidChain_sound hS rest seg.kR kEnd hrest
      refine ⟨hltR.le.trans hle_rest, fun hlo hhi => Or.inr ?_⟩
      have hkL_abs : |(seg.kL : ℝ)| < 1 := abs_lt.mpr ⟨hlo, by linarith⟩
      have hkR_abs : |(seg.kR : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hchord := checkSlope_sound hS hsl hkL_abs hkR_abs le_rfl le_rfl le_rfl le_rfl
      rw [abs_of_pos (sub_pos.mpr hltR)] at hchord
      have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
      have hcb : (seg.contrib : ℝ) / (S : ℝ) ≤
          ((seg.slope.sl : ℝ) / (S : ℝ)) * ((seg.kR : ℝ) - (seg.kL : ℝ)) := by
        have hR : (seg.contrib : ℝ) * ((seg.kL.den : ℝ) * (seg.kR.den : ℝ)) ≤
            (seg.slope.sl : ℝ) *
              ((seg.kR.num : ℝ) * (seg.kL.den : ℝ) - (seg.kL.num : ℝ) * (seg.kR.den : ℝ)) := by
          exact_mod_cast hcontrib
        have hdl : (0 : ℝ) < (seg.kL.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero seg.kL.den_nz)
        have hdr : (0 : ℝ) < (seg.kR.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero seg.kR.den_nz)
        rw [Rat.cast_def, Rat.cast_def]
        have hdiff : (seg.kR.num : ℝ) / (seg.kR.den : ℝ) - (seg.kL.num : ℝ) / (seg.kL.den : ℝ) =
            ((seg.kR.num : ℝ) * (seg.kL.den : ℝ) - (seg.kL.num : ℝ) * (seg.kR.den : ℝ)) /
              ((seg.kL.den : ℝ) * (seg.kR.den : ℝ)) := by
          field_simp [hdl.ne', hdr.ne']
        rw [hdiff, mul_div_assoc', div_le_div_iff₀ hSR (by positivity)]
        convert hR using 1
        field_simp
      have h1 : Chain (seg.kL : ℝ) (seg.kR : ℝ) (chord (seg.kR : ℝ) (seg.kL : ℝ)) :=
        Chain.single hkL_abs hkR_abs hltR
      rcases hchain_rest (by linarith) hhi with ⟨heq, hsum0⟩ | ⟨t2, hch2, ht2⟩
      · subst heq
        refine ⟨chord (seg.kR : ℝ) (seg.kL : ℝ), h1, ?_⟩
        simp only [sumMidContrib, hsum0, Nat.add_zero]
        linarith
      · refine ⟨chord (seg.kR : ℝ) (seg.kL : ℝ) + t2, Chain.join h1 hch2, ?_⟩
        simp only [sumMidContrib, Nat.cast_add, add_div]
        linarith

private lemma bern_eval {u0 u1 v0 v1 : ℝ} (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (husum : u0 + u1 = 1) (hvsum : v0 + v1 = 1)
    {a d e : Int} {g w j : Int × Int × Int × Int}
    (h : allNonnegPoly (subPoly (subPoly
      (scalePoly a (homog5 g oneGrid oneGrid oneGrid oneGrid))
      (scalePoly d (homog5 w j oneGrid oneGrid oneGrid)))
      (scalePoly e (homog5 w w w j j))) = true) :
    0 ≤ (a : ℝ) * evalGrid u0 u1 v0 v1 g +
      -1 * ((d : ℝ) * (evalGrid u0 u1 v0 v1 w * evalGrid u0 u1 v0 v1 j)) +
      -1 * ((e : ℝ) * (evalGrid u0 u1 v0 v1 w * evalGrid u0 u1 v0 v1 w *
        evalGrid u0 u1 v0 v1 w * evalGrid u0 u1 v0 v1 j * evalGrid u0 u1 v0 v1 j)) := by
  have hp := evalPoly_nonneg hu0 hu1 hv0 hv1 _ h
  have h1 := rectShape_scalePoly a (rectShape_homog5 g oneGrid oneGrid oneGrid oneGrid)
  have h2 := rectShape_scalePoly d (rectShape_homog5 w j oneGrid oneGrid oneGrid)
  have h3 := rectShape_scalePoly e (rectShape_homog5 w w w j j)
  have h12 := rectShape_addPoly h1 (rectShape_scalePoly (-1) h2)
  simp only [subPoly] at hp
  rw [evalPoly_add u0 u1 v0 v1 _ _ 6 6 h12 (rectShape_scalePoly (-1) h3)] at hp
  rw [evalPoly_add u0 u1 v0 v1 _ _ 6 6 h1 (rectShape_scalePoly (-1) h2)] at hp
  simpa only [evalPoly_scale, evalPoly_homog5, evalGrid_one husum hvsum, mul_one,
    Int.cast_neg, Int.cast_one] using hp

set_option maxHeartbeats 12000000 in
lemma checkRect_sound {S : Nat} (hS : 0 < S) {b c alpha eta : ℚ}
    (hb : 0 ≤ (b : ℝ)) (halpha : 0 ≤ (alpha : ℝ)) (heta : 0 ≤ (eta : ℝ))
    {rc : RectCert} (hrc : checkRect S b c alpha eta rc = true)
    {m x : ℝ} (hmL : (rc.mL : ℝ) ≤ m) (hmR : m ≤ (rc.mR : ℝ))
    (hxL : (rc.xL : ℝ) ≤ x) (hxR : x ≤ (rc.xR : ℝ))
    (hx_abs : |x| < 1) (hxm : x ≠ m) :
    ∃ t, Chain (min x m) (max x m) t ∧
      (alpha : ℝ) * dev m x + (eta : ℝ) * dev m x ^ 2 ≤
        2 * (b : ℝ) * |x - m| * t + (c : ℝ) * (x - m) ^ 2 := by
  unfold checkRect at hrc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrc
  obtain ⟨⟨⟨⟨⟨⟨⟨hmL_gt, hm_lt⟩, hmR_lt⟩, hxL_ge⟩, hx_lt⟩, hxR_le⟩, hcorn⟩, hkind⟩ := hrc
  have hmL_gtR : (-1 : ℝ) < (rc.mL : ℝ) := by exact_mod_cast hmL_gt
  have hm_ltR : (rc.mL : ℝ) < (rc.mR : ℝ) := by exact_mod_cast hm_lt
  have hmR_ltR : (rc.mR : ℝ) < 1 := by exact_mod_cast hmR_lt
  have hxL_geR : (-1 : ℝ) ≤ (rc.xL : ℝ) := by exact_mod_cast hxL_ge
  have hx_ltR : (rc.xL : ℝ) < (rc.xR : ℝ) := by exact_mod_cast hx_lt
  have hxR_leR : (rc.xR : ℝ) ≤ 1 := by exact_mod_cast hxR_le
  have hmL_abs : |(rc.mL : ℝ)| < 1 := abs_lt.mpr ⟨hmL_gtR, by linarith⟩
  have hmR_abs : |(rc.mR : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, hmR_ltR⟩
  have hxL_abs : |(rc.xL : ℝ)| ≤ 1 := abs_le.mpr ⟨hxL_geR, by linarith⟩
  have hxR_abs : |(rc.xR : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, hxR_leR⟩
  have hm_abs : |m| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  simp only [checkCorners, Bool.and_eq_true] at hcorn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hupmL, hummL⟩, hupmR⟩, hummR⟩, hvpxL⟩, hvmxL⟩, hvpxR⟩, hvmxR⟩,
    hj00c⟩, hj01c⟩, hj10c⟩, hj11c⟩ := hcorn
  have hJ00 := checkCornerJ_sound hS hmL_abs hxL_abs hupmL hummL hvpxL hvmxL hj00c
  have hJ01 := checkCornerJ_sound hS hmL_abs hxR_abs hupmL hummL hvpxR hvmxR hj01c
  have hJ10 := checkCornerJ_sound hS hmR_abs hxL_abs hupmR hummR hvpxL hvmxL hj10c
  have hJ11 := checkCornerJ_sound hS hmR_abs hxR_abs hupmR hummR hvpxR hvmxR hj11c
  set u1 := (m - (rc.mL : ℝ)) / ((rc.mR : ℝ) - (rc.mL : ℝ))
  set u0 := 1 - u1
  set v1 := (x - (rc.xL : ℝ)) / ((rc.xR : ℝ) - (rc.xL : ℝ))
  set v0 := 1 - v1
  have hu1_nn : 0 ≤ u1 := div_nonneg (by linarith) (by linarith)
  have hu0_nn : 0 ≤ u0 := by
    have : u1 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hv1_nn : 0 ≤ v1 := div_nonneg (by linarith) (by linarith)
  have hv0_nn : 0 ≤ v0 := by
    have : v1 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have husum : u0 + u1 = 1 := by ring
  have hvsum : v0 + v1 = 1 := by ring
  have hm_eq : m = u0 * (rc.mL : ℝ) + u1 * (rc.mR : ℝ) := by
    dsimp only [u0, u1]; field_simp [(show (rc.mR : ℝ) - (rc.mL : ℝ) ≠ 0 by linarith)]; ring
  have hx_eq : x = v0 * (rc.xL : ℝ) + v1 * (rc.xR : ℝ) := by
    dsimp only [v0, v1]; field_simp [(show (rc.xR : ℝ) - (rc.xL : ℝ) ≠ 0 by linarith)]; ring
  have hJ_bilin : J m x ≤
      u0 * v0 * ((rc.corners.j00 : ℝ) / (S : ℝ)) +
      u0 * v1 * ((rc.corners.j01 : ℝ) / (S : ℝ)) +
      u1 * v0 * ((rc.corners.j10 : ℝ) / (S : ℝ)) +
      u1 * v1 * ((rc.corners.j11 : ℝ) / (S : ℝ)) := by
    have hJb := J_bilinear hmL_abs hmR_abs hxL_abs hxR_abs hu0_nn hu1_nn husum hv0_nn hv1_nn hvsum
    rw [← hm_eq, ← hx_eq] at hJb
    have h1 := mul_le_mul_of_nonneg_left hJ00 (mul_nonneg hu0_nn hv0_nn)
    have h2 := mul_le_mul_of_nonneg_left hJ01 (mul_nonneg hu0_nn hv1_nn)
    have h3 := mul_le_mul_of_nonneg_left hJ10 (mul_nonneg hu1_nn hv0_nn)
    have h4 := mul_le_mul_of_nonneg_left hJ11 (mul_nonneg hu1_nn hv1_nn)
    linarith only [hJb, h1, h2, h3, h4]
  have hdev := dev_eq_sq_mul_J hm_abs hx_abs.le
  have hJnn := J_nonneg hm_abs hx_abs.le
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  set Dp := lcm4 b.den c.den alpha.den eta.den
  have hDp_pos : 0 < Dp := by
    unfold Dp lcm4
    exact Nat.lcm_pos
      (Nat.lcm_pos (Nat.pos_of_ne_zero b.den_nz) (Nat.pos_of_ne_zero c.den_nz))
      (Nat.lcm_pos (Nat.pos_of_ne_zero alpha.den_nz) (Nat.pos_of_ne_zero eta.den_nz))
  have hDpR : (0 : ℝ) < (Dp : ℝ) := Nat.cast_pos.mpr hDp_pos
  have hb_sc : ((scaleQ Dp b : Int) : ℝ) = (b : ℝ) * (Dp : ℝ) :=
    scaleQ_eq ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)) hDp_pos
  have hc_sc : ((scaleQ Dp c : Int) : ℝ) = (c : ℝ) * (Dp : ℝ) :=
    scaleQ_eq ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)) hDp_pos
  have ha_sc : ((scaleQ Dp alpha : Int) : ℝ) = (alpha : ℝ) * (Dp : ℝ) :=
    scaleQ_eq ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)) hDp_pos
  have he_sc : ((scaleQ Dp eta : Int) : ℝ) = (eta : ℝ) * (Dp : ℝ) :=
    scaleQ_eq ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)) hDp_pos
  cases hkind_eq : rc.kind with
  | single slc =>
    rw [hkind_eq] at hkind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hkind
    obtain ⟨hsl_ok, hineq⟩ := hkind
    have hmin_lt : min x m < max x m := by
      rcases lt_or_gt_of_ne hxm with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
      · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact hgt
    have hmin_abs : |min x m| < 1 := by
      rcases le_total x m with h | h <;> simp [h, hx_abs, hm_abs]
    have hmax_abs : |max x m| < 1 := by
      rcases le_total x m with h | h <;> simp [h, hx_abs, hm_abs]
    refine ⟨chord (max x m) (min x m), Chain.single hmin_abs hmax_abs hmin_lt, ?_⟩
    have hch_lb : ((slc.sl : ℝ) / (S : ℝ)) * |x - m| ≤ chord (max x m) (min x m) := by
      rcases lt_or_gt_of_ne hxm with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        have := checkSlope_sound hS hsl_ok hm_abs hx_abs hmL hmR hxL hxR
        have hsym : chord m x = chord x m := by
          unfold chord; congr 1; ring
        rw [hsym]
        exact this
      · rw [min_eq_right hgt.le, max_eq_left hgt.le]
        exact checkSlope_sound hS hsl_ok hm_abs hx_abs hmL hmR hxL hxR
    set Dx := lcm4 rc.mL.den rc.mR.den rc.xL.den rc.xR.den
    have hDx_pos : 0 < Dx := by
      unfold Dx lcm4
      exact Nat.lcm_pos (Nat.lcm_pos (Nat.pos_of_ne_zero rc.mL.den_nz) (Nat.pos_of_ne_zero rc.mR.den_nz))
        (Nat.lcm_pos (Nat.pos_of_ne_zero rc.xL.den_nz) (Nat.pos_of_ne_zero rc.xR.den_nz))
    have hDxR : (0 : ℝ) < (Dx : ℝ) := Nat.cast_pos.mpr hDx_pos
    have hmL_sc : ((scaleQ Dx rc.mL : Int) : ℝ) = (rc.mL : ℝ) * (Dx : ℝ) :=
      scaleQ_eq ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)) hDx_pos
    have hmR_sc : ((scaleQ Dx rc.mR : Int) : ℝ) = (rc.mR : ℝ) * (Dx : ℝ) :=
      scaleQ_eq ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)) hDx_pos
    have hxL_sc : ((scaleQ Dx rc.xL : Int) : ℝ) = (rc.xL : ℝ) * (Dx : ℝ) :=
      scaleQ_eq ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)) hDx_pos
    have hxR_sc : ((scaleQ Dx rc.xR : Int) : ℝ) = (rc.xR : ℝ) * (Dx : ℝ) :=
      scaleQ_eq ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)) hDx_pos
    set wMaxI : Int := max (scaleQ Dx rc.xR - scaleQ Dx rc.mL) (scaleQ Dx rc.mR - scaleQ Dx rc.xL)
    set jMaxI : Int := max (max (rc.corners.j00 : Int) (rc.corners.j01 : Int))
      (max (rc.corners.j10 : Int) (rc.corners.j11 : Int))
    have hw_le : |x - m| ≤ (wMaxI : ℝ) / (Dx : ℝ) := by
      rw [le_div_iff₀ hDxR]
      have hw1 : (scaleQ Dx rc.xR - scaleQ Dx rc.mL : ℝ) ≤ (wMaxI : ℝ) := by
        exact_mod_cast le_max_left (scaleQ Dx rc.xR - scaleQ Dx rc.mL) (scaleQ Dx rc.mR - scaleQ Dx rc.xL)
      have hw2 : (scaleQ Dx rc.mR - scaleQ Dx rc.xL : ℝ) ≤ (wMaxI : ℝ) := by
        exact_mod_cast le_max_right (scaleQ Dx rc.xR - scaleQ Dx rc.mL) (scaleQ Dx rc.mR - scaleQ Dx rc.xL)
      rw [← abs_of_pos hDxR, ← abs_mul, abs_le]
      constructor
      · linarith only [hmR_sc, hxL_sc, hw2, mul_le_mul_of_nonneg_right (sub_le_sub hmR hxL) hDxR.le]
      · linarith only [hxR_sc, hmL_sc, hw1, mul_le_mul_of_nonneg_right (sub_le_sub hxR hmL) hDxR.le]
    have hJ_le : J m x ≤ (jMaxI : ℝ) / (S : ℝ) := by
      have h00 : (rc.corners.j00 : ℝ) ≤ (jMaxI : ℝ) := by
        exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
      have h01 : (rc.corners.j01 : ℝ) ≤ (jMaxI : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
      have h10 : (rc.corners.j10 : ℝ) ≤ (jMaxI : ℝ) := by
        exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
      have h11 : (rc.corners.j11 : ℝ) ≤ (jMaxI : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
      have hsum1 : u0 * v0 + u0 * v1 + u1 * v0 + u1 * v1 = 1 := by nlinarith only [husum,hvsum]
      have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h00 hSR.le) (mul_nonneg hu0_nn hv0_nn)
      have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h01 hSR.le) (mul_nonneg hu0_nn hv1_nn)
      have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h10 hSR.le) (mul_nonneg hu1_nn hv0_nn)
      have h4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h11 hSR.le) (mul_nonneg hu1_nn hv1_nn)
      linarith only [hJ_bilin, h1, h2, h3, h4, congrArg (fun z => z * ((jMaxI : ℝ) / (S : ℝ))) hsum1]
    have hineqR :
        ((scaleQ Dp alpha : Int) : ℝ) * (jMaxI : ℝ) * (S : ℝ) * ((Dx : ℝ) * (Dx : ℝ)) +
        ((scaleQ Dp eta : Int) : ℝ) * ((wMaxI : ℝ) * (wMaxI : ℝ)) * ((jMaxI : ℝ) * (jMaxI : ℝ)) ≤
        2 * ((scaleQ Dp b : Int) : ℝ) * (slc.sl : ℝ) * (S : ℝ) * ((Dx : ℝ) * (Dx : ℝ)) +
        ((scaleQ Dp c : Int) : ℝ) * ((S : ℝ) * (S : ℝ)) * ((Dx : ℝ) * (Dx : ℝ)) := by
      exact_mod_cast hineq
    have hscalar :
        (alpha : ℝ) * ((jMaxI : ℝ) / (S : ℝ)) +
        (eta : ℝ) * ((wMaxI : ℝ) / (Dx : ℝ)) ^ 2 * ((jMaxI : ℝ) / (S : ℝ)) ^ 2 ≤
        2 * (b : ℝ) * ((slc.sl : ℝ) / (S : ℝ)) + (c : ℝ) := by
      have hmul : (0 : ℝ) < (Dp : ℝ) * (S : ℝ) ^ 2 * (Dx : ℝ) ^ 2 := by positivity
      rw [← mul_le_mul_iff_left₀ hmul]
      have hL :
          ((alpha : ℝ) * ((jMaxI : ℝ) / (S : ℝ)) +
           (eta : ℝ) * ((wMaxI : ℝ) / (Dx : ℝ)) ^ 2 * ((jMaxI : ℝ) / (S : ℝ)) ^ 2) *
          ((Dp : ℝ) * (S : ℝ) ^ 2 * (Dx : ℝ) ^ 2) =
          ((scaleQ Dp alpha : Int) : ℝ) * (jMaxI : ℝ) * (S : ℝ) * ((Dx : ℝ) * (Dx : ℝ)) +
          ((scaleQ Dp eta : Int) : ℝ) * ((wMaxI : ℝ) * (wMaxI : ℝ)) * ((jMaxI : ℝ) * (jMaxI : ℝ)) := by
        rw [ha_sc, he_sc]; field_simp [hSR.ne', hDxR.ne']
      have hR' :
          (2 * (b : ℝ) * ((slc.sl : ℝ) / (S : ℝ)) + (c : ℝ)) *
          ((Dp : ℝ) * (S : ℝ) ^ 2 * (Dx : ℝ) ^ 2) =
          2 * ((scaleQ Dp b : Int) : ℝ) * (slc.sl : ℝ) * (S : ℝ) * ((Dx : ℝ) * (Dx : ℝ)) +
          ((scaleQ Dp c : Int) : ℝ) * ((S : ℝ) * (S : ℝ)) * ((Dx : ℝ) * (Dx : ℝ)) := by
        rw [hb_sc, hc_sc]; field_simp [hSR.ne']
      rw [hL, hR']
      exact hineqR
    have hw2_le : (x - m) ^ 2 ≤ ((wMaxI : ℝ) / (Dx : ℝ)) ^ 2 := by
      rw [← sq_abs (x - m)]
      exact pow_le_pow_left₀ (abs_nonneg _) hw_le 2
    have hJ2_le : J m x ^ 2 ≤ ((jMaxI : ℝ) / (S : ℝ)) ^ 2 := by
      exact pow_le_pow_left₀ hJnn hJ_le 2
    have hterm1 : (alpha : ℝ) * J m x ≤ (alpha : ℝ) * ((jMaxI : ℝ) / (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hJ_le halpha
    have hterm2 : (eta : ℝ) * (x - m) ^ 2 * J m x ^ 2 ≤
        (eta : ℝ) * ((wMaxI : ℝ) / (Dx : ℝ)) ^ 2 * ((jMaxI : ℝ) / (S : ℝ)) ^ 2 := by
      have hprod := mul_le_mul hw2_le hJ2_le (sq_nonneg _) (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hprod heta]
    have hmain : (alpha : ℝ) * J m x + (eta : ℝ) * (x - m) ^ 2 * J m x ^ 2 ≤
        2 * (b : ℝ) * ((slc.sl : ℝ) / (S : ℝ)) + (c : ℝ) := (add_le_add hterm1 hterm2).trans hscalar
    have hmul_w2 := mul_le_mul_of_nonneg_left hmain (sq_nonneg (x - m))
    have hch_mul : 2 * (b : ℝ) * ((slc.sl : ℝ) / (S : ℝ)) * (x - m) ^ 2 ≤
        2 * (b : ℝ) * |x - m| * chord (max x m) (min x m) := by
      have h1 := mul_le_mul_of_nonneg_left hch_lb (mul_nonneg (by positivity : 0 ≤ 2 * (b : ℝ)) (abs_nonneg (x - m)))
      have h2 : |x - m| * |x - m| = (x - m) ^ 2 := by rw [← sq, sq_abs]
      rw [← h2]; convert h1 using 1; ring
    rw [hdev]
    linarith only [hmul_w2, hch_mul]
  | chain mLtX kFirst kLast s0 s1 segs =>
    rw [hkind_eq] at hkind
    simp only [Bool.and_eq_true] at hkind
    obtain ⟨⟨hsep, hmid⟩, hbern⟩ := hkind
    obtain ⟨hk_le, hmid_chain⟩ := checkMidChain_sound hS segs kFirst kLast hmid
    set midR := (sumMidContrib segs : ℝ) / (S : ℝ)
    have hchain_and_T :
        ∃ t, Chain (min x m) (max x m) t ∧
          (if mLtX then
            ((s0.sl : ℝ) / (S : ℝ)) * ((kFirst : ℝ) - m) + midR +
              ((s1.sl : ℝ) / (S : ℝ)) * (x - (kLast : ℝ))
          else
            ((s0.sl : ℝ) / (S : ℝ)) * ((kFirst : ℝ) - x) + midR +
              ((s1.sl : ℝ) / (S : ℝ)) * (m - (kLast : ℝ))) ≤ t ∧
          (if mLtX then x - m else m - x) = |x - m| ∧ 0 < |x - m| := by
      cases mLtX
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hsep ⊢
        obtain ⟨⟨⟨hxR_lt, hkL_lt⟩, hs0_ok⟩, hs1_ok⟩ := hsep
        have hxR_ltR : (rc.xR : ℝ) < (kFirst : ℝ) := by exact_mod_cast hxR_lt
        have hkL_ltR : (kLast : ℝ) < (rc.mL : ℝ) := by exact_mod_cast hkL_lt
        have hlt_xm : x < m := by linarith
        have hkF_abs : |(kFirst : ℝ)| < 1 := abs_lt.mpr ⟨by linarith [(abs_lt.mp hx_abs).1], by linarith [(abs_lt.mp hm_abs).2]⟩
        have hkL_abs : |(kLast : ℝ)| < 1 := abs_lt.mpr ⟨by linarith [(abs_lt.mp hx_abs).1], by linarith [(abs_lt.mp hm_abs).2]⟩
        have hch0 : Chain x (kFirst : ℝ) (chord (kFirst : ℝ) x) :=
          Chain.single hx_abs hkF_abs (by linarith)
        have hch1 : Chain (kLast : ℝ) m (chord m (kLast : ℝ)) :=
          Chain.single hkL_abs hm_abs (by linarith)
        have hlb0 := checkSlope_sound hS hs0_ok hx_abs hkF_abs hxL hxR le_rfl le_rfl
        rw [abs_of_pos (by linarith : 0 < (kFirst : ℝ) - x)] at hlb0
        have hlb1 := checkSlope_sound hS hs1_ok hkL_abs hm_abs le_rfl le_rfl hmL hmR
        rw [abs_of_pos (by linarith : 0 < m - (kLast : ℝ))] at hlb1
        rw [min_eq_left hlt_xm.le, max_eq_right hlt_xm.le]
        have habs : m - x = |x - m| := by rw [abs_of_neg (sub_neg.mpr hlt_xm)]; ring
        rcases hmid_chain (by linarith [(abs_lt.mp hx_abs).1]) (by linarith [(abs_lt.mp hm_abs).2]) with
          ⟨heq, hsum0⟩ | ⟨tm, hchm, htm⟩
        · subst heq
          refine ⟨chord (kFirst : ℝ) x + chord m (kFirst : ℝ), Chain.join hch0 hch1, ?_, habs, by linarith⟩
          have : midR = 0 := by simp [midR, hsum0]
          linarith
        · refine ⟨chord (kFirst : ℝ) x + tm + chord m (kLast : ℝ),
            Chain.join (Chain.join hch0 hchm) hch1, ?_, habs, by linarith⟩
          linarith
      · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hsep ⊢
        obtain ⟨⟨⟨hmR_lt', hkL_lt'⟩, hs0_ok⟩, hs1_ok⟩ := hsep
        have hmR_ltR' : (rc.mR : ℝ) < (kFirst : ℝ) := by exact_mod_cast hmR_lt'
        have hkL_ltR' : (kLast : ℝ) < (rc.xL : ℝ) := by exact_mod_cast hkL_lt'
        have hlt_mx : m < x := by linarith
        have hkF_abs : |(kFirst : ℝ)| < 1 := abs_lt.mpr ⟨by linarith [(abs_lt.mp hm_abs).1], by linarith [(abs_lt.mp hx_abs).2]⟩
        have hkL_abs : |(kLast : ℝ)| < 1 := abs_lt.mpr ⟨by linarith [(abs_lt.mp hm_abs).1], by linarith [(abs_lt.mp hx_abs).2]⟩
        have hch0 : Chain m (kFirst : ℝ) (chord (kFirst : ℝ) m) :=
          Chain.single hm_abs hkF_abs (by linarith)
        have hch1 : Chain (kLast : ℝ) x (chord x (kLast : ℝ)) :=
          Chain.single hkL_abs hx_abs (by linarith)
        have hlb0 := checkSlope_sound hS hs0_ok hm_abs hkF_abs hmL hmR le_rfl le_rfl
        rw [abs_of_pos (by linarith : 0 < (kFirst : ℝ) - m)] at hlb0
        have hlb1 := checkSlope_sound hS hs1_ok hkL_abs hx_abs le_rfl le_rfl hxL hxR
        rw [abs_of_pos (by linarith : 0 < x - (kLast : ℝ))] at hlb1
        rw [min_eq_right hlt_mx.le, max_eq_left hlt_mx.le]
        have habs : x - m = |x - m| := (abs_of_pos (sub_pos.mpr hlt_mx)).symm
        rcases hmid_chain (by linarith [(abs_lt.mp hm_abs).1]) (by linarith [(abs_lt.mp hx_abs).2]) with
          ⟨heq, hsum0⟩ | ⟨tm, hchm, htm⟩
        · subst heq
          refine ⟨chord (kFirst : ℝ) m + chord x (kFirst : ℝ), Chain.join hch0 hch1, ?_, habs, by linarith⟩
          have : midR = 0 := by simp [midR, hsum0]
          linarith
        · refine ⟨chord (kFirst : ℝ) m + tm + chord x (kLast : ℝ),
            Chain.join (Chain.join hch0 hchm) hch1, ?_, habs, by linarith⟩
          linarith
    obtain ⟨t, hch, hT_le, hw_eq, hw_pos⟩ := hchain_and_T
    refine ⟨t, hch, ?_⟩
    set Dx := Nat.lcm (lcm4 rc.mL.den rc.mR.den rc.xL.den rc.xR.den) (Nat.lcm kFirst.den kLast.den)
    have hDx_pos : 0 < Dx := by
      unfold Dx lcm4
      exact Nat.lcm_pos
        (Nat.lcm_pos (Nat.lcm_pos (Nat.pos_of_ne_zero rc.mL.den_nz) (Nat.pos_of_ne_zero rc.mR.den_nz))
          (Nat.lcm_pos (Nat.pos_of_ne_zero rc.xL.den_nz) (Nat.pos_of_ne_zero rc.xR.den_nz)))
        (Nat.lcm_pos (Nat.pos_of_ne_zero kFirst.den_nz) (Nat.pos_of_ne_zero kLast.den_nz))
    have hDxR : (0 : ℝ) < (Dx : ℝ) := Nat.cast_pos.mpr hDx_pos
    have hmL_sc : ((scaleQ Dx rc.mL : Int) : ℝ) = (rc.mL : ℝ) * (Dx : ℝ) :=
      scaleQ_eq (((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)).trans (Nat.dvd_lcm_left _ _)) hDx_pos
    have hmR_sc : ((scaleQ Dx rc.mR : Int) : ℝ) = (rc.mR : ℝ) * (Dx : ℝ) :=
      scaleQ_eq (((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans (Nat.dvd_lcm_left _ _)) hDx_pos
    have hxL_sc : ((scaleQ Dx rc.xL : Int) : ℝ) = (rc.xL : ℝ) * (Dx : ℝ) :=
      scaleQ_eq (((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)).trans (Nat.dvd_lcm_left _ _)) hDx_pos
    have hxR_sc : ((scaleQ Dx rc.xR : Int) : ℝ) = (rc.xR : ℝ) * (Dx : ℝ) :=
      scaleQ_eq (((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)).trans (Nat.dvd_lcm_left _ _)) hDx_pos
    have hkF_sc : ((scaleQ Dx kFirst : Int) : ℝ) = (kFirst : ℝ) * (Dx : ℝ) :=
      scaleQ_eq ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)) hDx_pos
    have hkL_sc : ((scaleQ Dx kLast : Int) : ℝ) = (kLast : ℝ) * (Dx : ℝ) :=
      scaleQ_eq ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)) hDx_pos
    set wR := |x - m|
    set TR := if mLtX then
      ((s0.sl : ℝ) / (S : ℝ)) * ((kFirst : ℝ) - m) + midR + ((s1.sl : ℝ) / (S : ℝ)) * (x - (kLast : ℝ))
    else
      ((s0.sl : ℝ) / (S : ℝ)) * ((kFirst : ℝ) - x) + midR + ((s1.sl : ℝ) / (S : ℝ)) * (m - (kLast : ℝ))
    set JR :=
      u0 * v0 * ((rc.corners.j00 : ℝ) / (S : ℝ)) +
      u0 * v1 * ((rc.corners.j01 : ℝ) / (S : ℝ)) +
      u1 * v0 * ((rc.corners.j10 : ℝ) / (S : ℝ)) +
      u1 * v1 * ((rc.corners.j11 : ℝ) / (S : ℝ))
    have hPnn := bern_eval hu0_nn hu1_nn hv0_nn hv1_nn husum hvsum hbern
    have hevalJ :
        evalGrid u0 u1 v0 v1 (rc.corners.j00, rc.corners.j01, rc.corners.j10, rc.corners.j11) =
          JR * (S : ℝ) := by
      unfold evalGrid JR
      simp only [Int.cast_natCast]
      field_simp [hSR.ne'] <;> ring
    have hevalW :
        evalGrid u0 u1 v0 v1
          (if mLtX then scaleQ Dx rc.xL - scaleQ Dx rc.mL else scaleQ Dx rc.mL - scaleQ Dx rc.xL,
           if mLtX then scaleQ Dx rc.xR - scaleQ Dx rc.mL else scaleQ Dx rc.mL - scaleQ Dx rc.xR,
           if mLtX then scaleQ Dx rc.xL - scaleQ Dx rc.mR else scaleQ Dx rc.mR - scaleQ Dx rc.xL,
           if mLtX then scaleQ Dx rc.xR - scaleQ Dx rc.mR else scaleQ Dx rc.mR - scaleQ Dx rc.xR) =
          wR * (Dx : ℝ) := by
      unfold evalGrid
      cases mLtX <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub] at hw_eq ⊢
      · rw [hmL_sc, hmR_sc, hxL_sc, hxR_sc, ← hw_eq, hm_eq, hx_eq]; dsimp only [u0,v0]; ring
      · rw [hmL_sc, hmR_sc, hxL_sc, hxR_sc, ← hw_eq, hm_eq, hx_eq]; dsimp only [u0,v0]; ring
    have hevalLin :
        evalGrid u0 u1 v0 v1
          (2 * scaleQ Dp b *
              (if mLtX then (s0.sl : Int) * (scaleQ Dx kFirst - scaleQ Dx rc.mL) +
                (sumMidContrib segs : Int) * (Dx : Int) + (s1.sl : Int) * (scaleQ Dx rc.xL - scaleQ Dx kLast)
               else (s0.sl : Int) * (scaleQ Dx kFirst - scaleQ Dx rc.xL) +
                (sumMidContrib segs : Int) * (Dx : Int) + (s1.sl : Int) * (scaleQ Dx rc.mL - scaleQ Dx kLast)) +
            scaleQ Dp c * (S : Int) *
              (if mLtX then scaleQ Dx rc.xL - scaleQ Dx rc.mL else scaleQ Dx rc.mL - scaleQ Dx rc.xL),
           2 * scaleQ Dp b *
              (if mLtX then (s0.sl : Int) * (scaleQ Dx kFirst - scaleQ Dx rc.mL) +
                (sumMidContrib segs : Int) * (Dx : Int) + (s1.sl : Int) * (scaleQ Dx rc.xR - scaleQ Dx kLast)
               else (s0.sl : Int) * (scaleQ Dx kFirst - scaleQ Dx rc.xR) +
                (sumMidContrib segs : Int) * (Dx : Int) + (s1.sl : Int) * (scaleQ Dx rc.mL - scaleQ Dx kLast)) +
            scaleQ Dp c * (S : Int) *
              (if mLtX then scaleQ Dx rc.xR - scaleQ Dx rc.mL else scaleQ Dx rc.mL - scaleQ Dx rc.xR),
           2 * scaleQ Dp b *
              (if mLtX then (s0.sl : Int) * (scaleQ Dx kFirst - scaleQ Dx rc.mR) +
                (sumMidContrib segs : Int) * (Dx : Int) + (s1.sl : Int) * (scaleQ Dx rc.xL - scaleQ Dx kLast)
               else (s0.sl : Int) * (scaleQ Dx kFirst - scaleQ Dx rc.xL) +
                (sumMidContrib segs : Int) * (Dx : Int) + (s1.sl : Int) * (scaleQ Dx rc.mR - scaleQ Dx kLast)) +
            scaleQ Dp c * (S : Int) *
              (if mLtX then scaleQ Dx rc.xL - scaleQ Dx rc.mR else scaleQ Dx rc.mR - scaleQ Dx rc.xL),
           2 * scaleQ Dp b *
              (if mLtX then (s0.sl : Int) * (scaleQ Dx kFirst - scaleQ Dx rc.mR) +
                (sumMidContrib segs : Int) * (Dx : Int) + (s1.sl : Int) * (scaleQ Dx rc.xR - scaleQ Dx kLast)
               else (s0.sl : Int) * (scaleQ Dx kFirst - scaleQ Dx rc.xR) +
                (sumMidContrib segs : Int) * (Dx : Int) + (s1.sl : Int) * (scaleQ Dx rc.mR - scaleQ Dx kLast)) +
            scaleQ Dp c * (S : Int) *
              (if mLtX then scaleQ Dx rc.xR - scaleQ Dx rc.mR else scaleQ Dx rc.mR - scaleQ Dx rc.xR)) =
          (2 * (b : ℝ) * TR + (c : ℝ) * wR) * ((Dp : ℝ) * (S : ℝ) * (Dx : ℝ)) := by
      unfold evalGrid
      cases mLtX <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_sub,
          Int.cast_ofNat, Int.cast_natCast] at hw_eq ⊢
      · rw [hb_sc, hc_sc, hmL_sc, hmR_sc, hxL_sc, hxR_sc, hkF_sc, hkL_sc]
        have hT' : TR * ((S : ℝ) * (Dx : ℝ)) =
            (s0.sl : ℝ) * ((kFirst : ℝ) * (Dx : ℝ) - x * (Dx : ℝ)) +
            (sumMidContrib segs : ℝ) * (Dx : ℝ) +
            (s1.sl : ℝ) * (m * (Dx : ℝ) - (kLast : ℝ) * (Dx : ℝ)) := by
          simp only [TR, midR, Bool.false_eq_true, ↓reduceIte]; field_simp [hSR.ne'] <;> ring
        have h1 : (2 * (b : ℝ) * TR + (c : ℝ) * wR) * ((Dp : ℝ) * (S : ℝ) * (Dx : ℝ)) =
            2 * ((b : ℝ) * (Dp : ℝ)) * (TR * ((S : ℝ) * (Dx : ℝ))) +
            ((c : ℝ) * (Dp : ℝ)) * (S : ℝ) * ((m - x) * (Dx : ℝ)) := by
          rw [← hw_eq]; ring
        rw [h1, hT', hm_eq, hx_eq]
        dsimp only [u0,v0]; ring
      · rw [hb_sc, hc_sc, hmL_sc, hmR_sc, hxL_sc, hxR_sc, hkF_sc, hkL_sc]
        have hT' : TR * ((S : ℝ) * (Dx : ℝ)) =
            (s0.sl : ℝ) * ((kFirst : ℝ) * (Dx : ℝ) - m * (Dx : ℝ)) +
            (sumMidContrib segs : ℝ) * (Dx : ℝ) +
            (s1.sl : ℝ) * (x * (Dx : ℝ) - (kLast : ℝ) * (Dx : ℝ)) := by
          simp only [TR, midR, ↓reduceIte]; field_simp [hSR.ne'] <;> ring
        have h1 : (2 * (b : ℝ) * TR + (c : ℝ) * wR) * ((Dp : ℝ) * (S : ℝ) * (Dx : ℝ)) =
            2 * ((b : ℝ) * (Dp : ℝ)) * (TR * ((S : ℝ) * (Dx : ℝ))) +
            ((c : ℝ) * (Dp : ℝ)) * (S : ℝ) * ((x - m) * (Dx : ℝ)) := by
          rw [← hw_eq]; ring
        rw [h1, hT', hm_eq, hx_eq]
        dsimp only [u0,v0]; ring
    rw [hevalLin, hevalW, hevalJ] at hPnn
    simp only [Int.cast_mul, Int.cast_natCast] at hPnn
    rw [ha_sc, he_sc] at hPnn
    have hscale_pos : (0 : ℝ) < (Dp : ℝ) * (S : ℝ) ^ 2 * (Dx : ℝ) ^ 3 := by positivity
    have hbern_real :
        (alpha : ℝ) * wR * JR + (eta : ℝ) * wR ^ 3 * JR ^ 2 ≤
          2 * (b : ℝ) * TR + (c : ℝ) * wR := by
      have hfac :
          ((2 * (b : ℝ) * TR + (c : ℝ) * wR) -
           (alpha : ℝ) * wR * JR - (eta : ℝ) * wR ^ 3 * JR ^ 2) *
          ((Dp : ℝ) * (S : ℝ) ^ 2 * (Dx : ℝ) ^ 3) ≥ 0 := by
        linarith only [hPnn]
      linarith only [nonneg_of_mul_nonneg_left hfac hscale_pos]
    have hmul_w := mul_le_mul_of_nonneg_left hbern_real hw_pos.le
    have hJ2 : J m x ^ 2 ≤ JR ^ 2 := pow_le_pow_left₀ hJnn hJ_bilin 2
    have hdev_eq : dev m x = wR ^ 2 * J m x := by
      rw [hdev, show wR ^ 2 = (x - m) ^ 2 by exact sq_abs (x - m)]
    have hsq_wR : wR ^ 2 = (x - m) ^ 2 := sq_abs (x - m)
    have hch_step : 2 * (b : ℝ) * wR * TR ≤ 2 * (b : ℝ) * wR * t :=
      mul_le_mul_of_nonneg_left hT_le (by positivity)
    have ha_step : (alpha : ℝ) * (wR ^ 2 * J m x) ≤ (alpha : ℝ) * (wR ^ 2 * JR) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ_bilin (sq_nonneg _)) halpha
    have he_step : (eta : ℝ) * (wR ^ 2 * J m x) ^ 2 ≤ (eta : ℝ) * (wR ^ 4 * JR ^ 2) := by
      have : (wR ^ 2 * J m x) ^ 2 ≤ wR ^ 4 * JR ^ 2 := by
        rw [mul_pow, ← pow_mul]; exact mul_le_mul_of_nonneg_left hJ2 (by positivity)
      exact mul_le_mul_of_nonneg_left this heta
    rw [hdev_eq]
    rw [← hsq_wR]
    linarith only [hmul_w, hch_step, ha_step, he_step]

end Conj39WitnessCert
#print axioms Conj39WitnessCert.checkRect_sound
