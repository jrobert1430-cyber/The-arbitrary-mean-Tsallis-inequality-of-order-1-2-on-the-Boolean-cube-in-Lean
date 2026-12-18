import Lib.Conj39Near
import Lib.Conj39Energy

/- Necessary conditions on Fourier weight at a putative equality or violation. -/
namespace Conj39Spectral

open QStab SmallRhoV2HC Conj39Central

variable {n : ℕ}

lemma D_bounds {t : ℝ} (ht : |t| ≤ 1) :
    (0.1767+0.0441*t^2)*t^2 ≤ Real.sqrt 2 - Spec.D t ∧
    Real.sqrt 2 - Spec.D t ≤ 0.4143*t^2 := by
  let s := t^2
  have hs : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := by simpa [s] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  let a := Real.sqrt (1-s)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a^2 = 1-s := Real.sq_sqrt (by linarith)
  have ha1 : a ≤ 1 := by nlinarith
  let b := Spec.D t
  have hb : b^2 = 1+a := Real.sq_sqrt (by positivity)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb1 : 1 ≤ b := by nlinarith only [hb,ha,hb0]
  have hb2 : b ≤ Real.sqrt 2 := D_le_sqrt_two _
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h2u : Real.sqrt 2 ≤ 1.4143 := by nlinarith
  change (0.1767+0.0441*s)*s ≤ Real.sqrt 2 - b ∧ Real.sqrt 2 - b ≤ 0.4143*s
  constructor
  · have ht1 : s/2 ≤ 1-a := by nlinarith only [ha2, sq_nonneg (1-a)]
    have ht2 : s/2+s^2/8 ≤ 1-a := by
      linarith only [ha2, pow_le_pow_left₀ (by positivity : 0 ≤ s/2) ht1 2]
    have hgap : 1-a ≤ (2*1.4143)*(Real.sqrt 2-b) := by
      linarith only [h2,hb,mul_le_mul_of_nonneg_right
        (by linarith : Real.sqrt 2+b ≤ 2*1.4143) (sub_nonneg.mpr hb2)]
    linarith only [hs,sq_nonneg s,ht2,hgap]
  · have hlo : 1-a ≤ s := by nlinarith only [ha2, mul_nonneg ha (sub_nonneg.mpr ha1)]
    have hgap : (Real.sqrt 2-b)*(Real.sqrt 2+1) ≤ s := by
      linarith only [hlo,h2,hb,mul_le_mul_of_nonneg_left hb1 (sub_nonneg.mpr hb2)]
    have hgap' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ Real.sqrt 2-1 by
      linarith only [hb1,hb2])
    linarith only [hgap', congrArg (fun x => (Real.sqrt 2-b)*x) h2,
      mul_le_mul_of_nonneg_right h2u hs]

def lowerTest (m w s : ℝ) : Prop :=
  (0.1767+0.0441*m^2)*m^2 + (0.1767+0.0441*s)*s ≤
    0.4143 * (m^2 + s*(w+s*(1-m^2-w)))

lemma spectral_test {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) {r : ℝ}
    (hr : |r| ≤ 1) (h : gap r f ≤ 0) :
    lowerTest (E f) (W1 f) (r^2) := by
  have hb : IsBounded f := fun x => by rcases hf x with hx|hx <;> simp [hx]
  have hm : |E f| ≤ 1 := by
    obtain ⟨g,rfl⟩ := exists_bool hf
    exact MflConj39Bridge.abs_E_boolToSigned_le_one _
  have he := E_mono (fun x => (D_bounds (abs_T_le_one hr hb x)).2)
  have heq : (fun x => Real.sqrt 2 - Spec.D (T r f x)) =
      fun x => Real.sqrt 2 + (-1:ℝ)*Spec.D (T r f x) := by funext x; ring
  rw [heq,E_add,E_const,E_smul,E_smul] at he
  have hv := E_T_sub_E_sq_le hr f
  rw [← E_T r f,Conj39Energy.center_sq,Var,E_T,remEnergy_of_isBoolean hf] at hv
  unfold lowerTest
  unfold gap at h
  linarith only [he,hv,(D_bounds hm).1,(D_bounds hr).1,h]

theorem low_strict {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 5/8) (hm : |E f| ≤ r/4) (hw : W1 f ≤ 0.06) :
    0 < gap r f := by
  by_contra! h
  have hu : r^2 ≤ (5/8:ℝ)^2 := pow_le_pow_left₀ hr.le hr1 2
  have hs := spectral_test hf (by rw [abs_of_pos hr]; linarith : |r| ≤ 1) h
  unfold lowerTest at hs
  have hm' := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hm'
  have hp : 0 < r^2 := by positivity
  have hw' := mul_le_mul_of_nonneg_left hw (show 0 ≤ r^2*(1-r^2) by
    exact mul_nonneg hp.le (by linarith))
  linarith only [hs, hm', hw', mul_le_mul_of_nonneg_left hu hp.le,
    sq_nonneg ((E f)^2), mul_nonneg (sq_nonneg (r^2)) (sq_nonneg (E f)), hp]

private lemma poly (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    1 ≤ (1+u)*(0.1768+0.2375*(1-u^2))*(2.8284-(0.1768+0.2375*(1-u^2))*(1-u^2)) := by
  have h : 0 ≤ (1+u)*(0.1768+0.2375*(1-u^2))*(2.8284-(0.1768+0.2375*(1-u^2))*(1-u^2))-1 := by
    have heq : (1+u)*(0.1768+0.2375*(1-u^2))*(2.8284-(0.1768+0.2375*(1-u^2))*(1-u^2))-1 =
      0.00016163*(1-u)^7 + 1.00129304*u*(1-u)^6 + 5.701056*u^2*(1-u)^5 +
      13.18823344*u^3*(1-u)^4 + 15.50937876*u^4*(1-u)^3 + 9.14009552*u^5*(1-u)^2 +
      2.0627416*u^6*(1-u) + 0.00012224*u^7 := by ring
    rw [heq]
    have h' : 0 ≤ 1-u := by linarith
    positivity
  linarith

theorem D_quartic {t : ℝ} (ht : |t| ≤ 1) :
    Real.sqrt 2 - Spec.D t ≤ 0.1768*t^2 + 0.2375*t^4 := by
  let u := Real.sqrt (1-t^2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hs : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hu2 : u^2 = 1-t^2 := Real.sq_sqrt (by linarith)
  have hu1 : u ≤ 1 := by nlinarith only [hu2, sq_nonneg t]
  have hh := poly u hu hu1
  rw [show 1-u^2 = t^2 by linarith] at hh
  let p := 0.1768+0.2375*t^2
  have hp : 0 ≤ p := by unfold p; positivity
  have h : 1-u ≤ t^2 * p * (2 * Real.sqrt 2 - p*t^2) := by
    have h1 := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu1)
    have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have he : 2.8284 ≤ 2*Real.sqrt 2 := by nlinarith only [h2, Real.sqrt_nonneg 2]
    have hf : 1-u ≤ t^2*p*(2.8284-p*t^2) := by
      calc 1-u = (1-u)*1 := by ring
        _ ≤ (1-u)*((1+u)*p*(2.8284-p*t^2)) := h1
        _ = (1-u^2)*p*(2.8284-p*t^2) := by ring
        _ = t^2*p*(2.8284-p*t^2) := by rw [hu2]; ring
    exact hf.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hb : Spec.D t ^ 2 = 1+u := Real.sq_sqrt (by positivity)
  have hb' : 0 ≤ Spec.D t := Real.sqrt_nonneg _
  have hg : (Real.sqrt 2-t^2*p)^2 ≤ Spec.D t ^ 2 := by
    linarith only [hb,h,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hh' := (le_abs_self _).trans ((sq_le_sq.mp hg).trans (le_of_eq (abs_of_nonneg hb')))
  unfold p at hh'
  linarith only [hh']

lemma second {t : ℝ} (ht : |t| ≤ 1) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    E (fun x => T t f x ^ 2) ≤ E f ^ 2 + t^2*(W1 f + t^2*(1-E f^2-W1 f)) := by
  have hv := E_T_sub_E_sq_le ht f
  rw [← E_T t f,Conj39Energy.center_sq,Var,E_T,remEnergy_of_isBoolean hf] at hv
  linarith

lemma fourth {r : ℝ} (hr : 0 < r) (hr1 : 3*r^2 ≤ 1)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    E (fun x => T r f x ^ 4) ≤ (E f ^ 2 + 3*r^2)^2 := by
  let t := Real.sqrt 3 * r
  have ht : t^2 = 3*r^2 := by unfold t; rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have hta : |t| ≤ 1 := by rw [abs_of_pos (by unfold t; positivity)]; nlinarith
  have hu := second hta hf
  have hl : E (fun x => T t f x ^ 2) ≤ E f ^ 2 + 3*r^2 := by
    rw [ht] at hu
    have hw := remEnergy_nonneg f
    rw [remEnergy_of_isBoolean hf] at hw
    have h1 : W1 f + 3*r^2*(1-E f^2-W1 f) ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_right hr1 hw, sq_nonneg (E f)]
    linarith only [hu, mul_le_mul_of_nonneg_left h1 (sq_nonneg r)]
  have he : (1/Real.sqrt 3)^2 ≤ 1/3 := by rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have hh := hc_two_to_four he (T t f)
  have hs : 1/Real.sqrt 3 * t = r := by unfold t; field_simp
  simp_rw [SmallRhoV2HC.T_comp,hs] at hh
  exact hh.trans (pow_le_pow_left₀ (Conj39Near.nonneg_E_sq _) hl 2)

theorem low_rho_strict {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1/8) (hm : |E f| ≤ r/4) (hw : W1 f ≤ 0.8) :
    0 < gap r f := by
  have hr2 := pow_le_pow_left₀ hr.le hr1 2
  have hra : |r| ≤ 1 := by rw [abs_of_pos hr]; linarith
  have hp : 0 < r^2 := by positivity
  have hb : IsBounded f := fun x => by rcases hf x with hx|hx <;> simp [hx]
  have hm' := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hm'
  have hμ : |E f| ≤ 1 := by linarith
  have he := E_mono (fun x => D_quartic (abs_T_le_one hra hb x))
  have heq : (fun x => Real.sqrt 2 - Spec.D (T r f x)) =
      fun x => Real.sqrt 2 + (-1:ℝ)*Spec.D (T r f x) := by funext x; ring
  rw [heq, E_add,E_const,E_smul,E_add,E_smul,E_smul] at he
  have h4 := fourth hr (by linarith) hf
  have h4' := h4.trans (pow_le_pow_left₀ (by positivity)
    (by linarith only [hm'] : E f^2+3*r^2 ≤ (49/16)*r^2) 2)
  have hw' := mul_le_mul_of_nonneg_left hw (show 0 ≤ r^2*(1-r^2) from
    mul_nonneg hp.le (by linarith))
  unfold gap
  linarith only [he, h4', second hra hf,(D_bounds hμ).1,(D_bounds hra).1,hw',hm',hp,
    sq_nonneg ((E f)^2),mul_nonneg (sq_nonneg (r^2)) (sq_nonneg (E f)),
    mul_le_mul_of_nonneg_left hr2 hp.le]

end Conj39Spectral
