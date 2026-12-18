import Lib.Conj39Central
import Lib.SmallRhoV2FKN

/- A direct estimate near signed coordinates, uniform on the remaining interval. -/
namespace Conj39Near
open QStab SmallRhoV2HC SmallRhoV2FKN Conj39Central
noncomputable section

variable {n : ℕ}

lemma adj (r : ℝ) (f g : (Fin n → Bool) → ℝ) :
    E (fun x => T r f x * g x) = E (fun x => f x * T r g x) := by
  rw [plancherel, plancherel]
  apply Finset.sum_congr rfl
  intro S _
  rw [fc_T, fc_T]
  ring

lemma nonneg_E_sq (f : (Fin n → Bool) → ℝ) : 0 ≤ E (fun x => (f x)^2) := by
  rw [← E_const (ι := Fin n) 0]
  exact E_mono (fun _ => sq_nonneg _)

/-- Dual hypercontractivity, specialized to a sparse signed error. -/
lemma small_support (e : (Fin n → Bool) → ℝ) (he : ∀ x, |e x| = (e x)^2)
    {q : ℝ} (hq : E (fun x => (e x)^2) = q) (hsmall : q ≤ 0.0008)
    {t : ℝ} (ht : t^2 ≤ 1/3) :
    E (fun x => T t e x ^ 2) ≤ 0.029 * q := by
  let a := E (fun x => T t e x ^ 2)
  let v := T t (T t e)
  have hq0 : 0 ≤ q := hq ▸ nonneg_E_sq e
  have ha : 0 ≤ a := nonneg_E_sq _
  have he4 : ∀ x, ((e x)^2)^2 = (e x)^2 := by
    intro x
    rw [← he x, sq_abs, he x]
  have hh : a = E (fun x => e x * v x) := by
    unfold a v
    simp only [sq]
    exact adj _ _ _
  have hu : E (fun x => (e x)^2 * v x^2) ≤ 0.029 * a := by
    have h := E_mul_sq_le (fun x => (e x)^2) (fun x => v x^2)
    have h4 : ∀ x, (v x ^ 2)^2 = v x^4 := fun x => by ring
    simp_rw [he4, h4, hq] at h
    have hv : E (fun x => v x ^ 4) ≤ a^2 := hc_two_to_four ht (T t e)
    have hh' := h.trans (mul_le_mul_of_nonneg_left hv hq0)
    nlinarith only [hh', mul_le_mul_of_nonneg_right
      (by linarith : q ≤ 0.029^2) (sq_nonneg a), ha]
  have h := E_mul_sq_le (fun x => |e x|) (fun x => e x * v x)
  have hfix : ∀ x, |e x| * (e x * v x) = e x * v x := by
    intro x
    by_cases hz : e x = 0
    · simp [hz]
    · have h1 : |e x| = 1 := by
        have hs : |e x|^2 = |e x| := by rw [sq_abs, ← he x]
        nlinarith [abs_pos.mpr hz]
      rw [h1, one_mul]
  simp_rw [hfix,sq_abs,mul_pow,hq,← hh] at h
  have hin := h.trans (mul_le_mul_of_nonneg_left hu hq0)
  change a ≤ _
  rcases ha.eq_or_lt with ha0 | hap
  · rw [← ha0]; positivity
  apply le_of_mul_le_mul_right _ hap
  linarith only [hin]

lemma spectral_weight {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ (5/8:ℝ)^2) (k : ℕ) :
    s^k ≤ (if k = 0 then (1:ℝ) else 0) + 4.1*s*(1/3)^k + 0.010*s := by
  have h5 : s^5 ≤ 0.010 := le_trans (pow_le_pow_left₀ hs hs1 5) (by norm_num)
  by_cases h : 6 ≤ k
  · have hp := pow_le_pow_of_le_one hs (by linarith : s ≤ 1) h
    have hx := mul_le_mul_of_nonneg_left h5 hs
    rw [ite_eq_right (by omega : k ≠ 0)]
    linarith only [hp, hx, show 0 ≤ s*(1/3)^k by positivity]
  have h2 := pow_le_pow_left₀ hs hs1 2
  have h3 := pow_le_pow_left₀ hs hs1 3
  have h4 := pow_le_pow_left₀ hs hs1 4
  interval_cases k <;> norm_num <;> linarith only [hs, mul_le_mul_of_nonneg_left hs1 hs,
    mul_le_mul_of_nonneg_left h2 hs, mul_le_mul_of_nonneg_left h3 hs, mul_le_mul_of_nonneg_left h4 hs]

lemma walsh_sq (e : (Fin n → Bool) → ℝ) (r : ℝ) :
    E (fun x => T r e x ^ 2) =
      ∑ S : Finset (Fin n), (r^2)^S.card * fc e S ^ 2 := by
  simp only [sq]
  rw [plancherel]
  apply Finset.sum_congr rfl
  intro S _
  rw [fc_T, mul_pow]
  ring

theorem sparse_loss (e : (Fin n → Bool) → ℝ) (he : ∀ x, |e x| = (e x)^2)
    {q : ℝ} (hq : E (fun x => (e x)^2) = q) (hsmall : q ≤ 0.0008)
    {r : ℝ} (hr : 25/256 ≤ r) (hr1 : r ≤ 5/8) :
    E (fun x => T r e x ^ 2) ≤ (0.221*(1-r^2))*r^2*q := by
  have hq0 : 0 ≤ q := hq ▸ nonneg_E_sq e
  have h0 : E e ^ 2 ≤ q^2 := by
    apply (sq_le_sq).mpr
    rw [abs_of_nonneg hq0]
    apply abs_le.mpr
    constructor
    · have h := E_mono (f := fun x => (-1:ℝ) * e x ^ 2) (g := e)
        (fun x => by rw [← he x]; linarith only [neg_abs_le (e x)])
      rw [E_smul, hq] at h
      linarith
    · rw [← hq]
      exact E_mono (fun x => by rw [← he x]; exact le_abs_self _)
  let t := Real.sqrt (1/3)
  have ht : t^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have hc := small_support e he hq hsmall ht.le
  have hparse : ∑ S : Finset (Fin n), fc e S ^ 2 = q := by
    simp only [sq] at hq ⊢
    rwa [plancherel] at hq
  have hmono : E (fun x => T r e x ^ 2) ≤
      E e ^ 2 + 4.1*r^2*E (fun x => T t e x ^ 2) + 0.010*r^2*q := by
    have hh : E e ^ 2 = ∑ S : Finset (Fin n),
        if S.card = 0 then fc e S ^ 2 else 0 := by simp [Finset.card_eq_zero, fc_empty]
    rw [walsh_sq, walsh_sq e t, ht, hh, ← hparse, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have h := mul_le_mul_of_nonneg_right (spectral_weight (sq_nonneg r)
      (pow_le_pow_left₀ (by linarith : 0 ≤ r) hr1 2) S.card) (sq_nonneg (fc e S))
    split_ifs at h ⊢ <;> linarith
  -- Keep the noise dependence in the loss. The quadratic budget is concave.
  have lo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 25/256) hr 2
  have hi := pow_le_pow_left₀ (by linarith : 0 ≤ r) hr1 2
  have hq' : q ≤ (0.221*(1-r^2) - 4.1*0.029 - 0.010)*r^2 := by
    linarith only [hsmall, lo, mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  linarith only [hmono, h0, mul_le_mul_of_nonneg_right hq' hq0,
    mul_le_mul_of_nonneg_left hc (sq_nonneg r), mul_nonneg (sq_nonneg r) hq0]

lemma sqrt_loss {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    a + (x-a^2)/(2*a) - (x-a^2)^2/(2*a^3) ≤ Real.sqrt x := by
  let u := Real.sqrt x
  have hu : 0 ≤ u := Real.sqrt_nonneg x
  have he : u^2 = x := Real.sq_sqrt hx
  change _ ≤ u
  rw [← he]
  field_simp
  linarith only [mul_nonneg (sq_nonneg (u-a)) (show 0 ≤ u^2 + 2*u*a by positivity)]

def slope (a b : ℝ) : ℝ := 1/(4*b) - 1/(4*a)
def curvature (a b : ℝ) : ℝ := 1/(8*a^3) + 1/(8*b^3)

theorem D_lower {r t a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha2 : a^2 = (1+r)/2) (hb2 : b^2 = (1-r)/2) (ht : |t| ≤ 1) (hr : |r| ≤ 1) :
    Spec.D r + slope a b * (r-t) - curvature a b * (r-t)^2 ≤ Spec.D t := by
  have hp := sqrt_loss ha (show 0 ≤ (1+t)/2 by linarith [(abs_le.mp ht).1])
  have hm := sqrt_loss hb (show 0 ≤ (1-t)/2 by linarith [(abs_le.mp ht).2])
  rw [ha2] at hp
  rw [hb2] at hm
  rw [D_eq_add_sqrt hr, D_eq_add_sqrt ht, ← ha2, ← hb2, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le]
  apply le_trans _ (add_le_add hp hm)
  unfold slope curvature
  apply le_of_eq
  field_simp
  ring

lemma slope_margin {r a b : ℝ} (hr : 0 < r) (hr1 : r ≤ 5/8) (ha : 0 < a) (hb : 0 < b)
    (ha2 : a^2 = (1+r)/2) (hb2 : b^2 = (1-r)/2) :
    curvature a b * ((0.884*(1-r^2))*r) < 2*slope a b := by
  have hk : (0.884*(1-r^2)) * ((a+b)*(a^3+b^3)) < 4*(a*b)^2 := by
    have hid : (a+b)*(a^3+b^3) = (1+2*a*b)*(1-a*b) := by
      rw [show (a+b)*(a^3+b^3) = (a^2+b^2+2*a*b)*(a^2+b^2-a*b) by ring,
        show a^2+b^2=1 by linarith]
    have hm : 4*(a*b)^2 = 1-r^2 := by rw [mul_pow,ha2,hb2]; ring
    rw [hid, hm]
    have hp : 0 < 1-r^2 := by linarith only [pow_le_pow_left₀ hr.le hr1 2]
    linarith only [hp, mul_nonneg hp.le (sq_nonneg (2*a*b - 1/2))]
  have heq : (a+b)*(a-b) = r := by nlinarith only [ha2,hb2]
  have hap : 0 < a-b := pos_of_mul_pos_right (by rwa [heq] : 0 < (a+b)*(a-b)) (by positivity)
  unfold slope curvature
  rw [← heq] at hk ⊢
  field_simp
  linarith only [hk]

theorem sparse_strict {f d : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (hd : IsDictator d)
    (hne : ¬ IsDictator f) (hclose : 0.9984 ≤ E (fun x => d x * f x))
    {r : ℝ} (hr : 25/256 ≤ r) (hr1 : r ≤ 5/8) :
    Spec.D r < E (fun x => Spec.D (T r f x)) := by
  have hr0 : 0 < r := by linarith
  have hra : |r| ≤ 1 := by rw [abs_of_pos hr0]; linarith
  have hd' := hd.isBoolean_and_balanced.1
  have hd2 (x) : d x ^ 2 = 1 := by rcases hd' x with h | h <;> rw [h] <;> norm_num
  have hTd (x) : T r d x = r * d x := by
    obtain ⟨i,h|h⟩ := hd
    · rw [show d = fun y => sgn (y i) from funext h, T_sgn]
    · have hh : d = fun y => (-1:ℝ)*sgn (y i) := by funext y; rw [h y]; ring
      rw [hh,T_smul,T_sgn]; ring
  let e := fun x => (d x - f x)/2
  let q := E (fun x => e x ^ 2)
  have he (x) : |e x| = e x ^ 2 := by
    unfold e
    rcases hd' x with h|h <;> rcases hf x with k|k <;> rw [h,k] <;> norm_num
  have hq : q = 1/2 + (-1/2)*E (fun x => d x * f x) := by
    have hid : (fun x => e x ^ 2) = fun x => (1/2:ℝ) + (-1/2)*(d x * f x) := by
      funext x
      unfold e
      rcases hd' x with h|h <;> rcases hf x with k|k <;> rw [h,k] <;> norm_num
    unfold q
    rw [hid,E_add,E_const,E_smul]
  have hq0 : 0 < q := by
    have hex : ∃ x, d x ≠ f x := by
      by_contra! h
      exact hne ((funext h : d = f) ▸ hd)
    obtain ⟨x,hx⟩ := hex
    rw [← E_const (ι := Fin n) 0]
    exact E_lt_of_le_of_lt (fun y => sq_nonneg (e y)) x
      (sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hx) (by norm_num)))
  have hs := sparse_loss e he (q := q) rfl (by linarith) hr hr1
  let u := fun x => d x * T r f x
  have hu : E u = r * E (fun x => d x * f x) := by
    unfold u
    rw [← adj, ← E_smul]
    congr 1
    funext x; rw [hTd]; ring
  have hv (x) : (r-u x)^2 = 4 * T r e x ^ 2 := by
    have he' : e = fun y => (1/2:ℝ)*d y + (-1/2)*f y := by funext y; unfold e; ring
    unfold u
    rw [he', T_add, T_smul, T_smul, hTd]
    rcases hd' x with h|h <;> rw [h] <;> ring
  let a := Real.sqrt ((1+r)/2)
  let b := Real.sqrt ((1-r)/2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a^2 = (1+r)/2 := Real.sq_sqrt (by linarith)
  have hb2 : b^2 = (1-r)/2 := Real.sq_sqrt (by linarith)
  have hcurv : 0 ≤ curvature a b := by unfold curvature; positivity
  have hm := slope_margin hr0 hr1 ha hb ha2 hb2
  have hpt (x) : Spec.D r + slope a b*r + (-slope a b)*u x +
      (-4*curvature a b)*T r e x ^ 2 ≤ Spec.D (T r f x) := by
    have hft : |T r f x| ≤ 1 :=
      abs_T_le_one hra (fun y => by rcases hf y with h|h <;> simp [h]) x
    have hD : Spec.D (u x) = Spec.D (T r f x) := by
      rcases hd' x with h|h <;> simp [u,h,D_neg]
    have hut : |u x| ≤ 1 := by rcases hd' x with h|h <;> simpa [u,h] using hft
    have h := D_lower ha hb ha2 hb2 hut hra
    rw [hD,hv] at h
    linarith only [h]
  have h := E_mono hpt
  rw [E_add, E_add, E_const, E_smul, hu, E_smul] at h
  linarith only [h, mul_le_mul_of_nonneg_left hs hcurv,
    mul_lt_mul_of_pos_right hm (mul_pos hr0 hq0),
    congrArg (fun z => slope a b * r * z) hq]

/-- The high-degree tail is too small for a function with very high level-one
    weight to be far from a signed coordinate. -/
lemma high_weight_close (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    (hw : 0.997 ≤ W1 f) : 0.9984 ≤ maxFc1 f := by
  let a := maxFc1 f
  have ha : 0 ≤ a := maxFc1_nonneg _
  have hW : W1 f ≤ 1 := by linarith [(a_sq_le_W1 hf).2, sq_nonneg (E f)]
  have ha1 : a ≤ 1 := by nlinarith only [(a_sq_le_W1 hf).1, hW, show a = maxFc1 f from rfl]
  have hbig : 0.9 < a := by
    by_contra! h
    have hs : a^2 ≤ 0.81 := by nlinarith only [ha,h]
    have hlt : maxFc1 f^2 < W1 f := by change a^2 < _; linarith
    have hh := fkn_bulk_lb hn hf (by change a ≤ _; linarith) hlt
    change 1435/10000 * W1 f * (W1 f-a^2) ≤ 1-W1 f at hh
    have hmul := mul_le_mul hw (by linarith : 0.187 ≤ W1 f-a^2) (by norm_num)
      (W1_nonneg _)
    linarith only [hh,hw,hmul]
  have he : W1 f ≤ 1-a+a^2 := W1_le_one_sub_a_add_a_sq hn hf
  have hau : 1-a ≤ 0.0034 := by
    linarith only [he, hw, mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hbig.le)]
  have hu : Real.sqrt 3 * Real.sqrt (1-a) ≤ 0.101 := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hfkn : W1 f ≤ a^2 + Real.sqrt 3*(1-a)*Real.sqrt (1-a) :=
    W1_le_a_sq_add_sqrt3 hn hf
  change _ ≤ a
  linarith only [hw, hfkn, mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr ha1),
    mul_le_mul_of_nonneg_right hau (sub_nonneg.mpr ha1)]

theorem near_strict (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    (hnd : ¬ IsDictator f) (hw : 0.997 ≤ W1 f)
    {r : ℝ} (hr : 25/256 ≤ r) (hr1 : r ≤ 5/8) :
    Spec.D r < E (fun x => Spec.D (T r f x)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := high_weight_close hn hf hw
  obtain ⟨i,hi⟩ := exists_eq_maxFc1 f
  rw [hi, fc] at h
  simp_rw [chi_singleton] at h
  rcases le_total 0 (E (fun x => f x * sgn (x i))) with hp|hp
  · rw [abs_of_nonneg hp] at h
    apply sparse_strict (d := fun y => sgn (y i)) hf ⟨i,Or.inl (fun _ => rfl)⟩ hnd _ hr hr1
    simpa only [mul_comm] using h
  · rw [abs_of_nonpos hp] at h
    apply sparse_strict (d := fun y => -sgn (y i)) hf ⟨i,Or.inr (fun _ => rfl)⟩ hnd _ hr hr1
    have heq : (fun x => -sgn (x i) * f x) = fun x => (-1:ℝ)*(f x * sgn (x i)) := by
      funext x; ring
    rw [heq,E_smul,neg_one_mul]
    exact h

/-- The remaining monotone functions can also be restricted to W1 < 997/1000. -/
def Residual (n : ℕ) (r : ℝ) : Prop :=
  ∀ f : (Fin n → Bool) → ℝ, IsBoolean f → Monotone f →
    0 ≤ E f → E f < 9/10 → ¬ IsDictator f → W1 f < 0.997 → 0 < gap r f

theorem conj39At_iff_residual (hn : 1 ≤ n) {r : ℝ} (hr : 25/256 ≤ r) (hr1 : r ≤ 5/8) :
    MflConj39.Conj39At n r ↔ Residual n r := by
  rw [conj39At_iff_central hn (by linarith) (by linarith)]
  constructor
  · exact fun h f hb hm h0 h1 hd _ => h f hb hm h0 h1 hd
  intro h f hb hm h0 h1 hd
  rcases lt_or_ge (W1 f) 0.997 with hl | hw
  · exact h f hb hm h0 h1 hd hl
  · have hs := near_strict hn hb hd hw hr hr1
    unfold gap
    linarith only [hs,D_le_sqrt_two (E f)]

end
end Conj39Near
