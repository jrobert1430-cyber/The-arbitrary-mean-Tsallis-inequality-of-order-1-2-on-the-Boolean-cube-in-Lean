/-
  Quartic weighted-barrier downward continuation for Conjecture 39 (`ρ ∈ (25/256, 5/8)`).
  Reuses `Conj39Continuation`, `Conj39Production`, and `Conj39KyEnergy` verbatim.
-/
import Lib.Conj39KyEnergy

namespace Conj39WeightedContact

open Set Filter Topology
open MflConj39 MflConj39Bridge QStab Conj39KyEnergy Conj39Energy

noncomputable section

/-- Quartic weight `θ(r) = θ₀ * ((8/5) * r)^4`, normalized so `θ(5/8) = θ₀`. -/
def quarticTheta (θ₀ r : ℝ) : ℝ :=
  θ₀ * ((8 / 5 : ℝ) * r) ^ 4

/-- Weighted barrier `H(r) = δ(r) * (1 - θ(r))`. -/
def weightedBarrier (θ₀ r : ℝ) : ℝ :=
  delta r * (1 - quarticTheta θ₀ r)

/-- Weighted excess `I_{1/2}(g; r) - 2√2 * H(r)`. -/
def weightedExcess {n : ℕ} (θ₀ : ℝ) (g : (Fin n → Bool) → Bool) (r : ℝ) : ℝ :=
  tsallisHalfMI r g - 2 * Real.sqrt 2 * weightedBarrier θ₀ r

/-- Derivative of the weighted barrier `2√2 * H(r)` on `(0, 1)`:
    `d/dr (2√2 δ(r) (1 - θ(r))) = dictatorRate r * (1 - θ(r)) - 2√2 δ(r) θ'(r)`. -/
def weightedRate (θ₀ r : ℝ) : ℝ :=
  dictatorRate r * (1 - quarticTheta θ₀ r) -
    2 * Real.sqrt 2 * delta r * (4 * θ₀ * (8 / 5 : ℝ) ^ 4 * r ^ 3)

lemma quarticTheta_nonneg {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) (r : ℝ) :
    0 ≤ quarticTheta θ₀ r := by
  unfold quarticTheta
  positivity

lemma delta_nonneg (r : ℝ) : 0 ≤ delta r := by
  unfold delta QStab.Spec.D
  have h1 : Real.sqrt (1 - r ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith⟩
  have h2 : Real.sqrt (1 + Real.sqrt (1 - r ^ 2)) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by linarith)
  have hdiv : Real.sqrt (1 + Real.sqrt (1 - r ^ 2)) / Real.sqrt 2 ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr h2
  linarith

lemma delta_pos {r : ℝ} (hr : r ≠ 0) : 0 < delta r := by
  unfold delta QStab.Spec.D
  have h1 : Real.sqrt (1 - r ^ 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    have hsq : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    nlinarith
  have h2 : Real.sqrt (1 + Real.sqrt (1 - r ^ 2)) < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hdiv : Real.sqrt (1 + Real.sqrt (1 - r ^ 2)) / Real.sqrt 2 < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr h2
  linarith

lemma two_sqrt_two_mul_delta {r : ℝ} (hr : |r| ≤ 1) :
    2 * Real.sqrt 2 * delta r = bFun (1 / 2) - bFun ((1 - |r|) / 2) := by
  rw [bFun_half_eq, bFun_one_sub_abs_div_two hr, QStab.D_abs, delta]
  field_simp
  ring

lemma weightedExcess_eq_excess_add {n : ℕ} (θ₀ : ℝ) (g : (Fin n → Bool) → Bool)
    {r : ℝ} (hr : |r| ≤ 1) :
    weightedExcess θ₀ g r =
      excess g r + 2 * Real.sqrt 2 * delta r * quarticTheta θ₀ r := by
  unfold weightedExcess weightedBarrier excess
  rw [← two_sqrt_two_mul_delta hr]
  ring

lemma excess_le_weightedExcess {n : ℕ} {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (g : (Fin n → Bool) → Bool) {r : ℝ} (hr : |r| ≤ 1) :
    excess g r ≤ weightedExcess θ₀ g r := by
  rw [weightedExcess_eq_excess_add θ₀ g hr]
  have hnonneg : 0 ≤ 2 * Real.sqrt 2 * delta r * quarticTheta θ₀ r :=
    mul_nonneg (mul_nonneg (by positivity) (delta_nonneg r)) (quarticTheta_nonneg hθ₀ r)
  linarith

lemma continuous_delta : Continuous delta := by
  unfold delta QStab.Spec.D
  fun_prop

lemma continuous_weightedExcess {n : ℕ} (θ₀ : ℝ) (g : (Fin n → Bool) → Bool) :
    Continuous (weightedExcess θ₀ g) := by
  have hb : Continuous bFun := by unfold bFun s1; fun_prop
  have hmi : Continuous (fun r => tsallisHalfMI r g) := by
    have heq : (fun r => tsallisHalfMI r g) =
        fun r => excess g r + (bFun (1 / 2) - bFun ((1 - |r|) / 2)) := by
      ext r; unfold excess; ring
    rw [heq]
    have ha : Continuous (fun r : ℝ => (1 - |r|) / 2) := by fun_prop
    exact (continuous_excess g).add (continuous_const.sub (hb.comp ha))
  have hbar : Continuous (weightedBarrier θ₀) := by
    unfold weightedBarrier quarticTheta
    exact continuous_delta.mul (by fun_prop)
  unfold weightedExcess
  exact hmi.sub (continuous_const.mul hbar)

private lemma hasDerivAt_dictatorTarget {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun t : ℝ => bFun (1 / 2) - bFun ((1 - |t|) / 2)) (dictatorRate r) r := by
  unfold dictatorRate
  apply HasDerivAt.const_sub
  apply entropy_velocity (((hasDerivAt_abs_pos hr).const_sub 1).div_const 2)
  · change 0 < (1 - |r|) / 2; rw [abs_of_pos hr]; linarith
  · change (1 - |r|) / 2 < 1; rw [abs_of_pos hr]; linarith

lemma hasDerivAt_two_sqrt_two_mul_delta {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun t => 2 * Real.sqrt 2 * delta t) (dictatorRate r) r := by
  apply (hasDerivAt_dictatorTarget hr hr1).congr_of_eventuallyEq
  have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 r := Ioo_mem_nhds (by linarith) hr1
  filter_upwards [hmem] with t ht
  exact two_sqrt_two_mul_delta (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)

lemma hasDerivAt_quarticTheta (θ₀ r : ℝ) :
    HasDerivAt (quarticTheta θ₀) (4 * θ₀ * (8 / 5 : ℝ) ^ 4 * r ^ 3) r := by
  have hlin : HasDerivAt (fun t : ℝ => (8 / 5 : ℝ) * t) (8 / 5 : ℝ) r := by
    simpa using (hasDerivAt_id r).const_mul (8 / 5 : ℝ)
  have hpow : HasDerivAt (quarticTheta θ₀)
      (θ₀ * ((4 : ℕ) * ((8 / 5 : ℝ) * r) ^ (4 - 1) * (8 / 5 : ℝ))) r :=
    ((hlin.pow 4).const_mul θ₀).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  convert hpow using 1
  norm_num
  ring

theorem weightedExcess_velocity {n : ℕ} (θ₀ : ℝ) (g : (Fin n → Bool) → Bool)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt (weightedExcess θ₀ g) (production g r - weightedRate θ₀ r) r := by
  have hmi : HasDerivAt (fun t => tsallisHalfMI t g) (production g r) r := by
    have hsum := ((excess_velocity g hr hr1).add (hasDerivAt_dictatorTarget hr hr1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by change tsallisHalfMI t g = excess g t + _; unfold excess; ring)
    convert hsum using 1
    ring
  have hbar : HasDerivAt (fun t => 2 * Real.sqrt 2 * weightedBarrier θ₀ t)
      (weightedRate θ₀ r) r := by
    have hmul := ((hasDerivAt_two_sqrt_two_mul_delta hr hr1).mul
      ((hasDerivAt_quarticTheta θ₀ r).const_sub 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by
        change 2 * Real.sqrt 2 * weightedBarrier θ₀ t = (2 * Real.sqrt 2 * delta t) * (1 - quarticTheta θ₀ t)
        unfold weightedBarrier; ring)
    convert hmul using 1
    unfold weightedRate
    ring
  exact hmi.sub hbar

lemma r_mul_weightedRate_eq (θ₀ r : ℝ) :
    r * weightedRate θ₀ r =
      (1 - quarticTheta θ₀ r) * (r * dictatorRate r) -
        2 * Real.sqrt 2 * (4 * quarticTheta θ₀ r * delta r) := by
  unfold weightedRate quarticTheta
  ring

/-- If the quartic weighted barrier holds strictly at `r = 5/8` and the unweighted excess
    is nonnegative at some `r₀ ∈ (25/256, 5/8)`, then there is a descending weighted contact
    `r ∈ [r₀, 5/8)` where `weightedExcess θ₀ g r = 0` and `production g r ≤ weightedRate θ₀ r`. -/
theorem weighted_crossing_of_failure {n : ℕ} (g : (Fin n → Bool) → Bool)
    {θ₀ r₀ : ℝ} (hθ₀ : 0 ≤ θ₀) (hr₀_lo : 25 / 256 < r₀) (hr₀_hi : r₀ < 5 / 8)
    (hanchor : weightedExcess θ₀ g (5 / 8) < 0)
    (hfail : 0 ≤ excess g r₀) :
    ∃ r ∈ Ico r₀ (5 / 8),
      weightedExcess θ₀ g r = 0 ∧ production g r ≤ weightedRate θ₀ r := by
  have hr₀_abs : |r₀| ≤ 1 := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hwe0 : 0 ≤ weightedExcess θ₀ g r₀ :=
    hfail.trans (excess_le_weightedExcess hθ₀ g hr₀_abs)
  by_contra h
  push Not at h
  have hlt : weightedExcess θ₀ g r₀ < 0 :=
    strict_left_of_positive_contact (f := weightedExcess θ₀ g) (a := r₀) (b := 5 / 8)
      hr₀_hi.le (continuous_weightedExcess θ₀ g) hanchor (fun r hr hwe => by
        have hr_pos : 0 < r := by linarith [hr.1]
        have hr_lt1 : r < 1 := by linarith [hr.2]
        exact ⟨production g r - weightedRate θ₀ r,
          weightedExcess_velocity θ₀ g hr_pos hr_lt1,
          sub_pos.mpr (h r hr hwe)⟩)
  exact hlt.not_ge hwe0

lemma mass_weighted_contact {n : ℕ} (θ₀ : ℝ) (g : (Fin n → Bool) → Bool) {r : ℝ}
    (he : weightedExcess θ₀ g r = 0) :
    mass g r = weightedBarrier θ₀ r := by
  have ht : tsallisHalfMI r g = 2 * Real.sqrt 2 * weightedBarrier θ₀ r := sub_eq_zero.mp he
  rw [mass, ht]
  field_simp

/-- Sufficient scalar condition for excluding a descending quartic weighted contact.
    Combines `Conj39KyEnergy.production_central` (which calls `production_lower`) at
    `mass g r = weightedBarrier θ₀ r` with a chord-chain `Witness`. -/
theorem weighted_contact_rate {n : ℕ} (g : (Fin n → Bool) → Bool)
    {θ₀ r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hm0 : 0 ≤ E (boolToSigned g)) (hm1 : E (boolToSigned g) < 1)
    (he : weightedExcess θ₀ g r = 0)
    {b c ℓ A α η : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ b ^ 2 / 2 + c) (hη : 0 ≤ η)
    (hm : ℓ ^ 2 ≤ E (boolToSigned g) ^ 2) (hA : W1 (boolToSigned g) ≤ A)
    (h : Witness (E (boolToSigned g)) b c α η)
    (hs : r * weightedRate θ₀ r <
      2 * Real.sqrt 2 *
        (α * weightedBarrier θ₀ r + η * weightedBarrier θ₀ r ^ 2 - penalty (r ^ 2) b c ℓ A)) :
    weightedRate θ₀ r < production g r := by
  have hbound := production_central g hr hr1 hm0 hm1 hb hc hη hm hA h
  rw [mass_weighted_contact θ₀ g he] at hbound
  exact lt_of_mul_lt_mul_left (hs.trans_le hbound) hr.le

/-- Downward continuation from the weighted anchor at `r = 5/8` to all `r ∈ (25/256, 5/8)`:
    if the weighted anchor holds strictly at `5/8` and every weighted contact on `(25/256, 5/8)`
    has strictly positive derivative (`weightedRate θ₀ r < production g r`), then
    `excess g r < 0` strictly on all of `(25/256, 5/8)`. -/
theorem strict_of_weighted_barrier {n : ℕ} (g : (Fin n → Bool) → Bool)
    {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hanchor : weightedExcess θ₀ g (5 / 8) < 0)
    (hcontact : ∀ r : ℝ, 25 / 256 < r → r < 5 / 8 →
      weightedExcess θ₀ g r = 0 → weightedRate θ₀ r < production g r) :
    ∀ r : ℝ, 25 / 256 < r → r < 5 / 8 → excess g r < 0 := by
  intro r₀ hr₀_lo hr₀_hi
  by_contra! hge
  obtain ⟨r, hr, hwe, hprod⟩ :=
    weighted_crossing_of_failure g hθ₀ hr₀_lo hr₀_hi hanchor hge
  exact (hcontact r (hr₀_lo.trans_le hr.1) hr.2 hwe).not_ge hprod

end
end Conj39WeightedContact

#print axioms Conj39WeightedContact.weightedExcess_velocity
#print axioms Conj39WeightedContact.weighted_crossing_of_failure
#print axioms Conj39WeightedContact.weighted_contact_rate
#print axioms Conj39WeightedContact.strict_of_weighted_barrier
