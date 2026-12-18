import Lib.Conj39WeightedContact

/- Scalar rate comparison for the ordinary and quartically weighted barriers.
   The use of u = 1 - delta follows Ky, Appendix E.3. The identity below
   also accounts for the derivative of the quartic weight. -/
namespace Conj39RatePolynomial
open MflConj39 QStab Conj39KyEnergy Conj39Energy Conj39KyChord Conj39KyEdge
  Conj39WeightedContact
noncomputable section

def noiseSq (u : ℝ) := 4*u^2*(1-u^2)
def weight (θ u : ℝ) := θ*(8/5)^4*(noiseSq u)^2

def ratePoly (θ b c ℓ A α η u : ℝ) :=
  let z := weight θ u
  (2*u^2-1) * (α*(1-z) + η*(1-u)*(1-z)^2 + 4*z -
    4*u^2*(1+u)*((b^2+c)*A + noiseSq u*(b^2/2+c)*(1-ℓ^2-A))) -
    u*(1+u)*(1-z)

lemma normalized {r : ℝ} (hr : 0 < r) (hu : r ≤ 5/8) :
    let u := 1 - delta r
    1887/2000 ≤ u ∧ u < 1 ∧ 0 < 2*u^2-1 ∧ noiseSq u = r^2 ∧
    (2*u^2-1)*(r*dictatorRate r) = 2*Real.sqrt 2 * delta r * (u*(1+u)) := by
  intro u
  let x := Real.sqrt (1+r)
  let y := Real.sqrt (1-r)
  have hx : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hy : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hx2 : x^2 = 1+r := Real.sq_sqrt (by linarith)
  have hy2 : y^2 = 1-r := Real.sq_sqrt (by linarith)
  have hv : x*y = Real.sqrt (1-r^2) := by
    unfold x y
    rw [← Real.sqrt_mul (by linarith : 0 ≤ 1+r)]
    congr 1; ring
  have hud : u = Spec.D r / Real.sqrt 2 := by unfold u delta;ring
  have hu2 : 2*u^2 - 1 = x*y := by
    rw [hud,div_pow,Real.sq_sqrt (by norm_num),hv]
    unfold Spec.D
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hup : 0 ≤ u := by rw [hud]; unfold Spec.D; positivity
  have hv2 : (x*y)^2 = 1-r^2 := by rw [mul_pow,hx2,hy2];ring
  have hvlo : 0.7805 ≤ x*y := by
    nlinarith only [hv2,mul_pos hx hy,pow_le_pow_left₀ hr.le hu 2]
  have ulo : 1887/2000 ≤ u := by nlinarith only [hvlo,hup,hu2]
  have hult : u < 1 := by unfold u; linarith only [delta_pos hr.ne']
  have hp : 0 < 2*u^2-1 := by linarith only [hvlo,hu2]
  refine ⟨ulo,hult,hp,?_,?_⟩
  · unfold noiseSq
    rw [← hu2] at hv2
    linarith only [hv2]
  have hxy : x+y = 2*u := by
    have h : (x+y)^2 = (2*u)^2 := by linarith only [hx2,hy2,hu2]
    nlinarith only [h, hx, hy,hup]
  have hrate : dictatorRate r = 2*Real.sqrt 2 * (1/(4*y)-1/(4*x)) := by
    rw [dictatorRate,force_rate,abs_of_pos hr,show 2*((1-r)/2)-1 = -r by ring]
    unfold force x y
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  have he : (x-y)^2 = 4*(1-u^2) := by linarith only [hx2,hy2,hu2]
  have hd : (x-y)*u = r := by
    have h : (x-y)*(x+y) = 2*r := by linarith only [hx2,hy2]
    rw [hxy] at h
    linarith only [h]
  have hrel : r*(x-y) = 4*delta r*(u*(1+u)) := by
    rw [show delta r=1-u by unfold u;ring,← hd]
    linarith only [congrArg (fun a => a*u) he]
  rw [hu2,hrate,show x*y*(r*(2*Real.sqrt 2*(1/(4*y)-1/(4*x)))) =
    2*Real.sqrt 2*(r*(x-y))/4 by field_simp,hrel]
  ring

/-- Clearing positive factors gives exactly the polynomial above, including
    the derivative contribution of the quartic barrier. -/
theorem weighted_iff {r : ℝ} (hr : 0 < r) (hu : r ≤ 5/8) (θ b c ℓ A α η : ℝ) :
    r * weightedRate θ r < 2 * Real.sqrt 2 *
        (α * weightedBarrier θ r + η * weightedBarrier θ r ^ 2 - penalty (r^2) b c ℓ A) ↔
      0 < ratePoly θ b c ℓ A α η (1 - delta r) := by
  let u := 1-delta r
  obtain ⟨_,_,hU,hs,hR⟩ := normalized hr hu
  change 0 < 2*u^2-1 at hU
  change noiseSq u = r^2 at hs
  change (2*u^2-1)*(r*dictatorRate r) = 2*Real.sqrt 2 * delta r * (u*(1+u)) at hR
  have hw : weight θ u = quarticTheta θ r := by
    unfold weight quarticTheta
    rw [hs]; ring
  have hd : delta r*(4*u^2*(1+u)) = r^2 := by
    unfold noiseSq at hs
    rw [show delta r = 1-u by unfold u;ring]
    linarith only [hs]
  have hp : 0 < 2*Real.sqrt 2*delta r := by
    have := delta_pos hr.ne'
    positivity
  rw [← sub_pos, ← mul_pos_iff_of_pos_left hU]
  conv_rhs => rw [← mul_pos_iff_of_pos_left hp]
  change _ ↔ 0 < 2*Real.sqrt 2*delta r*ratePoly θ b c ℓ A α η u
  apply iff_of_eq
  apply congrArg (fun v : ℝ => 0 < v)
  rw [r_mul_weightedRate_eq]
  unfold ratePoly
  dsimp only
  rw [hw,hs,show 1-u = delta r by unfold u;ring]
  unfold weightedBarrier penalty
  linear_combination -(1-quarticTheta θ r)*hR +
    (2*Real.sqrt 2*(2*u^2-1)*((b^2+c)*A+r^2*(b^2/2+c)*(1-ℓ^2-A)))*hd

theorem unweighted_iff {r : ℝ} (hr : 0 < r) (hu : r ≤ 5/8) (b c ℓ A α η : ℝ) :
    r * dictatorRate r < 2 * Real.sqrt 2 *
        (α * delta r + η * delta r ^ 2 - penalty (r^2) b c ℓ A) ↔
      0 < ratePoly 0 b c ℓ A α η (1 - delta r) := by
  simpa only [weightedRate, weightedBarrier, quarticTheta, zero_mul, sub_zero,
    mul_one, mul_zero, mul_assoc] using weighted_iff hr hu 0 b c ℓ A α η

end
end Conj39RatePolynomial
#print axioms Conj39RatePolynomial.weighted_iff
#print axioms Conj39RatePolynomial.unweighted_iff
