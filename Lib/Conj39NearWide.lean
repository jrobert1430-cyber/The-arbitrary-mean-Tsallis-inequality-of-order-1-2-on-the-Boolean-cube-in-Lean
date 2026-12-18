import Lib.Conj39Spectral

/- Degree-one weight at least 37/40. The low-correlation estimate uses a
   fourth moment centered about a signed coordinate. For larger correlations
   we adapt the coordinate split of Ky (arXiv:2612.22557, Appendix E.4.2),
   using a Bellman bound and the two endpoint Taylor remainders. -/

/-! ### Selecting a coordinate -/

namespace Conj39LargeCoefficient
open QStab SmallRhoV2FKN

theorem large_coefficient {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hw : 0.925 ≤ W1 f) : 0.952 < maxFc1 f := by
  let a := maxFc1 f
  have ha : 0 ≤ a := maxFc1_nonneg _
  have hsmall : 0.1 < a := by
    by_contra! h
    have hs : a^2 ≤ 0.01 := by nlinarith only [ha,h]
    have hlt : maxFc1 f^2 < W1 f := by change a^2 < _; linarith
    have hh := fkn_bulk_lb hn hf (by change a ≤ _; linarith) hlt
    change 1435/10000 * W1 f * (W1 f-a^2) ≤ 1-W1 f at hh
    have hmul := mul_le_mul hw (by linarith : 0.915 ≤ W1 f-a^2) (by norm_num)
      (show 0 ≤ W1 f by linarith)
    linarith only [hh,hw,hmul]
  have he : W1 f ≤ 1-a+a^2 := W1_le_one_sub_a_add_a_sq hn hf
  have hbig : 0.9 < a := by
    by_contra! h
    linarith only [he, hw, mul_nonneg (sub_nonneg.mpr hsmall.le) (sub_nonneg.mpr h)]
  change 0.952 < a
  by_contra! h
  let x := 1-a
  have hx : 0.048 ≤ x := by unfold x; linarith
  have hy : x ≤ 0.1 := by unfold x; linarith
  have hx0 : 0 ≤ x := by linarith
  have hu : Real.sqrt 3 * Real.sqrt x ≤ 0.194 + 3.88*x := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, by
      linarith only [sq_nonneg (3.88*x - 0.194), hx0]⟩
  have hh : W1 f ≤ (1-x)^2 + Real.sqrt 3*x*Real.sqrt x := by
    rw [show 1-x = a by unfold x; ring]
    exact W1_le_a_sq_add_sqrt3 hn hf
  linarith only [hw, hh, mul_le_mul_of_nonneg_right hu hx0, hx,
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

end Conj39LargeCoefficient

/-! ### A quadratic bound in the squared posterior -/

namespace Conj39NearQuadratic
open QStab SmallRhoV2FKN SmallRhoV2HC Conj39Central Conj39Spectral
noncomputable section

def scale (r : ℝ) := 4 * Spec.D r * Real.sqrt (1-r^2)

lemma support {r : ℝ} (hr : 25/256 ≤ r) (hu : r ≤ 0.3) :
    0 < scale r ∧ 1 - 2*r^2 ≤ 0.1767*scale r ∧
    ∀ z : ℝ, |z| ≤ 1 →
      scale r * (Spec.D r - Spec.D z) ≤ z^2-r^2 + 1.5*(z^2-r^2)^2 := by
  let v := Real.sqrt (1-r^2)
  let b := Spec.D r
  have lo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 25/256) hr 2
  have hi := pow_le_pow_left₀ (by linarith : 0 ≤ r) hu 2
  have hv : v^2 = 1-r^2 := Real.sq_sqrt (by linarith)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv1 : v ≤ 1 := by nlinarith only [hv,sq_nonneg r]
  have hvl : 0.95 ≤ v := by nlinarith only [hv,hv0,hi]
  have hb : b^2 = 1+v := Real.sq_sqrt (by positivity)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hbl : 1.39 ≤ b := by nlinarith only [hb,hb0,hvl]
  change 0 < 4*b*v ∧ 1 - 2*r^2 ≤ 0.1767*(4*b*v) ∧ _
  refine ⟨by have : 0 < b := by linarith
             have : 0 < v := by linarith
             positivity, ?_, ?_⟩
  · have h1 : 1-r^2 ≤ v := by linarith only [hv,mul_nonneg hv0 (sub_nonneg.mpr hv1)]
    have h2 : 1.41-0.5*r^2 ≤ b := by
      nlinarith only [hb,hb0,h1,mul_le_mul_of_nonneg_right hi (sq_nonneg r),sq_nonneg r]
    linarith only [mul_le_mul h2 h1 (by linarith) hb0, sq_nonneg (r^2),lo]
  intro z hz
  let w := Real.sqrt (1-z^2)
  let c := Spec.D z
  have hs : z^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hw : w^2 = 1-z^2 := Real.sq_sqrt (by linarith)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hc : c^2 = 1+w := Real.sq_sqrt (by positivity)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcl : 1 ≤ c := by nlinarith only [hc,hc0,hw0]
  have hvw : (v-w)*(v+w) = z^2-r^2 := by linarith only [hv,hw]
  have hbc : (b-c)*(b+c) = v-w := by linarith only [hb,hc]
  have h1 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.95) (by linarith : 0.95 ≤ v+w) 2)
    (sq_nonneg (v-w))
  have h2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.39) (by linarith : 2.39 ≤ b+c) 2)
    (sq_nonneg (b-c))
  rw [← mul_pow,← mul_pow,hvw] at h1
  rw [← mul_pow,← mul_pow,hbc] at h2
  have hid : 4*b*v*(b-c) = z^2-r^2 + (v-w)^2 + 2*v*(b-c)^2 := by
    linarith only [hvw,congrArg (fun a => v*a) hbc]
  change 4*b*v*(b-c) ≤ _
  linarith only [hid,h1,h2,mul_le_mul_of_nonneg_right hv1 (sq_nonneg (b-c)),sq_nonneg (v-w)]

end
end Conj39NearQuadratic

/-! ### Second and fourth moments of the error -/

namespace Conj39NearQuadratic
open QStab SmallRhoV2FKN SmallRhoV2HC Conj39Central Conj39Spectral
variable {n : ℕ}

lemma choose_coordinate (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ} :
    ∃ d, IsDictator d ∧ E (fun x => d x * f x) = maxFc1 f := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i,hi⟩ := exists_eq_maxFc1 f
  rw [hi, fc]
  simp_rw [chi_singleton]
  rcases le_total 0 (E (fun x => f x * sgn (x i))) with hp|hp
  · rw [abs_of_nonneg hp]
    exact ⟨fun y => sgn (y i), ⟨i,Or.inl (fun _ => rfl)⟩, by simp [mul_comm]⟩
  · rw [abs_of_nonpos hp]
    refine ⟨fun y => -sgn (y i), ⟨i,Or.inr (fun _ => rfl)⟩, ?_⟩
    rw [show (fun x => -sgn (x i) * f x) = fun x => (-1:ℝ)*(f x * sgn (x i))
      by funext x; ring,E_smul,neg_one_mul]

lemma mismatch {f d : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (hd : IsDictator d)
    (hne : ¬ IsDictator f) {a : ℝ} (ha : E (fun x => d x * f x) = 1-a) :
    0 < a ∧ |E f| ≤ a := by
  obtain ⟨hb,he⟩ := hd.isBoolean_and_balanced
  have h (x : Fin n → Bool) : d x * f x ≤ 1 := by
    rcases hb x with h|h <;> rcases hf x with k|k <;> rw [h,k] <;> norm_num
  obtain ⟨x,hx⟩ : ∃ x, d x ≠ f x := by
    by_contra! hh
    exact hne ((funext hh : d = f) ▸ hd)
  have hp := E_lt_of_le_of_lt h x (by
    rcases hb x with u|u <;> rcases hf x with v|v <;> rw [u,v] at hx ⊢ <;> norm_num at *)
  rw [ha,E_const] at hp
  have hm (c : ℝ) (hc : c = 1 ∨ c = -1) : c * E f ≤ a := by
    have hh := E_mono (f := fun x => c*f x + (-c)*d x + d x*f x)
      (g := fun _ => (1:ℝ)) (fun x => by
        rcases hb x with u|u <;> rcases hf x with v|v <;>
          rcases hc with w|w <;> rw [u,v,w] <;> norm_num)
    rw [E_add,E_add,E_smul,E_smul,he,ha,E_const] at hh
    linarith
  exact ⟨by linarith, abs_le.mpr ⟨by linarith [hm (-1) (Or.inr rfl)],
    by linarith [hm 1 (Or.inl rfl)]⟩⟩

lemma defect (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    {a : ℝ} (ha : maxFc1 f = 1-a) (h0 : 0 ≤ a) (hu : a ≤ 0.05) :
    W1 f ≤ 1 - 1.56*a := by
  have h := W1_le_a_sq_add_sqrt3 hn hf
  dsimp only at h
  rw [ha,sub_sub_cancel] at h
  have hv : Real.sqrt 3 * Real.sqrt a ≤ 0.39 := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  linarith only [h,mul_le_mul_of_nonneg_right hv h0,mul_le_mul_of_nonneg_right hu h0]

lemma tcoord {d : (Fin n → Bool) → ℝ} (hd : IsDictator d) (t : ℝ) (x : Fin n → Bool) :
    T t d x = t * d x := by
  obtain ⟨i,h|h⟩ := hd
  · rw [show d = fun y => sgn (y i) from funext h, T_sgn]
  · rw [show d = fun y => (-1:ℝ)*sgn (y i) by funext y; rw [h y]; ring,T_smul,T_sgn]; ring

lemma err_second {f d : (Fin n → Bool) → ℝ} (hd : IsDictator d)
    {a : ℝ} (ha : E (fun x => d x * f x) = 1-a) (t : ℝ) :
    E (fun x => T t (fun y => f y + (-1:ℝ)*d y) x ^ 2) =
      E (fun x => T t f x ^ 2) - t^2 + 2*t^2*a := by
  have hu : E (fun x => d x * T t f x) = t * (1-a) := by
    rw [← Conj39Near.adj, ← ha, ← E_smul]
    congr 1
    funext x; rw [tcoord hd]; ring
  have hh : (fun x => T t (fun y => f y + (-1:ℝ)*d y) x ^ 2) =
      fun x => T t f x ^ 2 + (-2*t)*(d x*T t f x) + t^2 := by
    funext x
    rw [T_add,T_smul,tcoord hd]
    rcases hd.isBoolean_and_balanced.1 x with h|h <;> rw [h] <;> ring
  rw [hh,E_add,E_add,E_smul,hu,E_const]
  ring

lemma moment_drop {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    {a : ℝ} (hw : W1 f ≤ 1-1.56*a) (h0 : 0 ≤ a)
    {t j : ℝ} (ht : |t| ≤ 1) (hj : j ≤ 1.56*(1-t^2)) :
    E (fun x => T t f x ^ 2) ≤ E f^2 + t^2 - j*t^2*a := by
  have ht2 : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have h1 := mul_le_mul_of_nonneg_right hw
    (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht2))
  have h2 := mul_le_mul_of_nonneg_right hj (mul_nonneg (sq_nonneg t) h0)
  linarith only [second ht hf,h1,h2,mul_nonneg (sq_nonneg (t^2)) (sq_nonneg (E f))]

lemma err_fourth {f d : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (hd : IsDictator d)
    {a : ℝ} (ha : E (fun x => d x * f x) = 1-a)
    (hw : W1 f ≤ 1-1.56*a) (h0 : 0 ≤ a) (ha1 : a ≤ 0.05)
    (hm : E f^2 ≤ 0.05*a) {r : ℝ} (hr : 25/256 ≤ r) (hr1 : r ≤ 0.3) :
    E (fun x => T r (fun y => f y + (-1:ℝ)*d y) x ^ 4) ≤ 0.045*r^2*a := by
  let e := fun y => f y + (-1:ℝ)*d y
  have hr0 : 0 < r := by linarith
  have lo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 25/256) hr 2
  have hi := pow_le_pow_left₀ hr0.le hr1 2
  let t := Real.sqrt 3 * r
  have ht : t^2 = 3*r^2 := by unfold t; rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have hta : |t| ≤ 1 := by rw [abs_of_pos (by unfold t; positivity)]; nlinarith
  have hu := moment_drop hf hw h0 hta (by linarith : 1.137 ≤ 1.56*(1-t^2))
  have hl : E (fun x => T t e x ^ 2) ≤ (0.05+2.59*r^2)*a := by
    unfold e
    rw [err_second hd ha]
    rw [ht] at hu ⊢
    linarith only [hu,hm,mul_nonneg (sq_nonneg r) h0]
  have he : (1/Real.sqrt 3)^2 ≤ 1/3 := by rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have hh := hc_two_to_four he (T t e)
  have hs : 1/Real.sqrt 3 * t = r := by unfold t; field_simp
  simp_rw [SmallRhoV2HC.T_comp,hs] at hh
  have h3 : (0.05+2.59*r^2)^2 ≤ 0.9*r^2 := by
    linarith only [hi, mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  apply (hh.trans (pow_le_pow_left₀ (Conj39Near.nonneg_E_sq _) hl 2)).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right h3 (sq_nonneg a)).trans (by
    linarith only [mul_le_mul_of_nonneg_right ha1 (mul_nonneg (sq_nonneg r) h0)])

end Conj39NearQuadratic

/-! ### Strictness up to correlation 3/10 -/

namespace Conj39NearQuadratic
open QStab SmallRhoV2FKN SmallRhoV2HC Conj39Central Conj39Spectral
variable {n : ℕ}

lemma square_error {f d : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (hd : IsDictator d)
    {a : ℝ} (ha : E (fun x => d x * f x) = 1-a)
    (hw : W1 f ≤ 1-1.56*a) (h0 : 0 ≤ a) (ha1 : a ≤ 0.05)
    (hm : E f^2 ≤ 0.05*a) {r : ℝ} (hr : 25/256 ≤ r) (hr1 : r ≤ 0.3) :
    E (fun x => (T r f x ^ 2 - r^2)^2) ≤ 0.75*r^2*a := by
  let e := fun y => f y + (-1:ℝ)*d y
  have hr0 : 0 < r := by linarith
  have hi := pow_le_pow_left₀ hr0.le hr1 2
  have hra : |r| ≤ 1 := by rw [abs_of_pos hr0]; linarith
  have h2 : E (fun x => T r e x ^ 2) ≤ 0.104*a := by
    unfold e
    rw [err_second hd ha]
    linarith only [moment_drop hf hw h0 hra (by linarith : 1.41 ≤ 1.56*(1-r^2)),
      hm,mul_le_mul_of_nonneg_right hi h0,h0]
  have h4 := err_fourth hf hd ha hw h0 ha1 hm hr hr1
  have hp (x : Fin n → Bool) : (T r f x ^ 2 - r^2)^2 ≤
      (5.6*r^2)*(T r e x)^2 + 3.5*(T r e x)^4 := by
    have h : T r f x = T r e x + r*d x := by unfold e; rw [T_add,T_smul,tcoord hd]; ring
    rw [h]
    rcases hd.isBoolean_and_balanced.1 x with h|h
    · rw [h]
      linarith only [sq_nonneg (4*r*T r e x - 5*(T r e x)^2)]
    · rw [h]
      linarith only [sq_nonneg (4*r*T r e x + 5*(T r e x)^2)]
  have he := E_mono hp
  rw [E_add,E_smul,E_smul] at he
  change E (fun x => T r e x ^ 4) ≤ _ at h4
  linarith only [he, h4, mul_le_mul_of_nonneg_left h2 (sq_nonneg r),mul_nonneg (sq_nonneg r) h0]

theorem strict_close (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hne : ¬ IsDictator f) (hc : 0.95 ≤ maxFc1 f)
    {r : ℝ} (hr : 25/256 ≤ r) (hr1 : r ≤ 0.3) : 0 < gap r f := by
  obtain ⟨d,hd,had⟩ := choose_coordinate (f := f) hn
  let a := 1-maxFc1 f
  have ha : maxFc1 f = 1-a := by unfold a; ring
  rw [ha] at had
  obtain ⟨hp,hμ⟩ := mismatch hf hd hne had
  have hu : a ≤ 0.05 := by linarith
  have hm : E f ^ 2 ≤ 0.05*a := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hμ 2
    rw [sq_abs] at h
    linarith only [h,mul_le_mul_of_nonneg_right hu hp.le]
  have hw := defect hn hf ha hp.le hu
  have h4 := square_error hf hd had hw hp.le hu hm hr hr1
  have hr0 : 0 < r := by linarith
  have hi := pow_le_pow_left₀ hr0.le hr1 2
  have hra : |r| ≤ 1 := by rw [abs_of_pos hr0]; linarith
  have h2 := moment_drop hf hw hp.le hra (by linarith : 1.41 ≤ 1.56*(1-r^2))
  obtain ⟨hs,hscale,hbound⟩ := support hr hr1
  have hb : IsBounded f := fun x => by rcases hf x with hx|hx <;> simp [hx]
  have hpt (x : Fin n → Bool) :
      scale r * Spec.D r + (-scale r)*Spec.D (T r f x) ≤
      T r f x ^ 2 + (-(r^2)) + 1.5*(T r f x ^ 2 - r^2)^2 := by
    linarith only [hbound _ (abs_T_le_one hra hb x)]
  have hex := E_mono hpt
  rw [E_add,E_const,E_smul,E_add,E_add,E_const,E_smul] at hex
  have ht := (D_bounds (by linarith : |E f| ≤ 1)).1
  apply pos_of_mul_pos_right _ hs.le
  unfold gap
  linarith only [hex,h2,h4,mul_le_mul_of_nonneg_left ht hs.le,
    mul_le_mul_of_nonneg_right hscale (sq_nonneg (E f)),
    mul_le_mul_of_nonneg_left hm (sq_nonneg r),mul_pos (sq_pos_of_pos hr0) hp,
    mul_nonneg hs.le (sq_nonneg (E f ^ 2))]

theorem strict_high_weight (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hne : ¬ IsDictator f) (hw : 0.925 ≤ W1 f)
    {r : ℝ} (hr : 25/256 ≤ r) (hr1 : r ≤ 0.3) : 0 < gap r f :=
  strict_close hn hf hne (by linarith [Conj39LargeCoefficient.large_coefficient hn hf hw]) hr hr1

end Conj39NearQuadratic

/-! ### The small section and the Bellman estimate -/

namespace Conj39NearQuadratic
open QStab SmallRhoV2Bellman SmallRhoV2F2Bellman SmallRhoV2HC

lemma bellman_small {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 0.048) :
    psiAlg e ^ 2 ≤ 0.25 * e := by
  have h := pow_le_pow_left₀ (psiAlg_nonneg h0 (by linarith))
    (show psiAlg e ≤ psiAlg2 e from min_le_right _ _) 2
  apply h.trans
  have hp : 0 ≤ psiAlg2 e := (psiAlg_nonneg h0 (by linarith)).trans (min_le_right _ _)
  let x := (2*e)^((1:ℝ)/8)
  have hx : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hx8 : x^8 = 2*e := rpow_18_pow8 (by positivity)
  have hu : x ≤ 0.747 := by
    by_contra! he
    linarith only [hx8,h1,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.747) he.le 8]
  have hb : 1.85*x^3-0.72*x^8 ≤ 0.707 := by
    have hy : (0.747:ℝ)^8 - x^8 ≤ 8*0.747^7*(0.747-x) := by
      have hh : 0 ≤ (0.747-x)^2 * (x^6 + 2*0.747*x^5 + 3*0.747^2*x^4 +
        4*0.747^3*x^3 + 5*0.747^4*x^2 + 6*0.747^5*x + 7*0.747^6) := by positivity
      linarith only [hh]
    linarith only [hy,hu,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hu 2) hx]
  have hval : psiAlg2 e ≤ 0.3535*x^4 := by
    unfold psiAlg2
    rw [min_eq_left (by linarith : e ≤ 1-e),← hx8,f2Real_pow8 hx]
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ x^4 by positivity),
      show 0 ≤ x^16 by positivity]
  linarith only [pow_le_pow_left₀ hp hval 2,hx8,h0]

lemma support_second {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (h0 : 0 < E g) (h1 : E g ≤ 0.048) {r : ℝ} (hr : 0.3 ≤ r) (hr1 : r ≤ 5/8) :
    E (fun x => T r g x ^ 2) < (if r ≤ 0.4 then 0.86 else 0.79)*r^2*E g := by
  have hp : 0 < r := by linarith
  have lo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.3) hr 2
  have hi := pow_le_pow_left₀ hp.le hr1 2
  have h := E_T_sub_E_sq_le_v1 (by rw [abs_of_pos hp]; linarith : |r| ≤ 1) hg
  rw [← E_T r g,Conj39Energy.center_sq,Var,E_T] at h
  have h2 : E (fun x => T r g x ^ 2) ≤ (0.048+0.25*r^2+0.75*(r^2)^2)*E g := by
    have ht := mul_le_mul_of_nonneg_left (bellman_small h0.le h1)
      (mul_nonneg (sq_nonneg r) (show 0 ≤ 1-r^2 by linarith))
    linarith only [h,ht,mul_le_mul_of_nonneg_right h1 h0.le,sq_nonneg (r^2*E g)]
  apply lt_of_le_of_lt h2
  apply mul_lt_mul_of_pos_right _ h0
  split_ifs with hh
  · have hu := pow_le_pow_left₀ hp.le hh 2
    linarith only [lo,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hu)]
  · have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.4) (le_of_not_ge hh) 2
    linarith only [hl,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hi)]
end Conj39NearQuadratic

/-! ### Interpolation of a square root remainder -/

namespace Conj39NearQuadratic
open QStab
noncomputable section

lemma reciprocal {a b z t : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hm : (1-t)*a+t*b ≤ z) :
    (1/z)^2 ≤ (1-t)*(1/a)^2 + t*(1/b)^2 := by
  have hv : 0 ≤ 1-t := by linarith
  have hi : 1/z ≤ (1-t)*(1/a)+t*(1/b) := by
    apply (div_le_iff₀ hz).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity))
    field_simp
    linarith only [mul_nonneg (mul_nonneg hv ht) (sq_nonneg (a-b))]
  linarith only [pow_le_pow_left₀ (by positivity) hi 2,
    mul_nonneg (mul_nonneg hv ht) (sq_nonneg (1/a-1/b))]

def lin (p q : ℝ) := (q^2-p^2)/(2*p)
def initial (p q : ℝ) := (q^2-p^2)^2/(8*p^3)
def finalLoss (p q : ℝ) := (p-q)^2/(2*p)

lemma ray {p q t : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (ht : 0 ≤ t) (hu : t ≤ 1) :
    p + lin p q*t - ((1-t)*initial p q+t*finalLoss p q)*t^2 ≤
      Real.sqrt ((1-t)*p^2+t*q^2) := by
  have hv : 0 ≤ 1-t := by linarith
  let u := Real.sqrt ((1-t)*p^2+t*q^2)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2 = (1-t)*p^2+t*q^2 := Real.sq_sqrt (by positivity)
  have hc : (1-t)*(2*p)+t*(p+q) ≤ p+u := by
    have hh : ((1-t)*p+t*q)^2 ≤ u^2 := by
      linarith only [hu2,mul_nonneg (mul_nonneg hv ht) (sq_nonneg (p-q))]
    have hl := (le_abs_self _).trans (sq_le_sq.mp hh)
    rw [abs_of_nonneg hu0] at hl
    linarith
  have hi := reciprocal (by positivity) (by positivity) (by positivity) ht hu hc
  have hr := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ t^2*(q^2-p^2)^2/(2*p) by positivity)
  have heq : t^2*(q^2-p^2)^2/(2*p)*(1/(p+u))^2 = p + lin p q*t - u := by
    have hsq : t*(q^2-p^2) = (u-p)*(p+u) := by linarith only [hu2]
    rw [← mul_pow,hsq]
    unfold lin
    have hpu : 0 < p+u := by positivity
    field_simp
    linarith only [hu2]
  have heq' : t^2*(q^2-p^2)^2/(2*p)*((1-t)*(1/(2*p))^2 + t*(1/(p+q))^2) =
      ((1-t)*initial p q+t*finalLoss p q)*t^2 := by
    unfold initial finalLoss
    have hpq : 0 < p+q := by positivity
    field_simp
    ring
  rw [heq,heq'] at hr
  change _ ≤ u
  linarith only [hr]

end
end Conj39NearQuadratic

/-! ### Bounding the two endpoint coefficients -/

namespace Conj39NearQuadratic
open QStab
noncomputable section

def factor (p q : ℝ) := 4*p*q*(p+q)
def avg (F : ℝ → ℝ → ℝ) (p q : ℝ) := (F p 1+F p 0+F q 1+F q 0)/2
def budget (r : ℝ) : ℝ := if r ≤ 0.4 then 0.86 else 0.79

lemma scale_linear {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hp2 : p^2 = (1+r)/2) (hq2 : q^2 = (1-r)/2) :
    factor p q * avg lin p q = r^2 := by
  unfold factor avg lin
  rw [hp2,hq2]
  field_simp
  linarith only [congrArg (fun a => r*a) hp2,congrArg (fun a => r*a) hq2]

lemma scale_end {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hp2 : p^2 = (1+r)/2) (hq2 : q^2 = (1-r)/2) (hr : 0.3 ≤ r) :
    budget r * (factor p q * avg finalLoss p q) ≤ 1 := by
  have eq : avg finalLoss p q = p+q-1+avg lin p q := by
    unfold avg finalLoss lin
    field_simp
    ring
  have hv : 4*(p*q)^2 = 1-r^2 := by rw [mul_pow,hp2,hq2];ring
  have ht : (p+q)^2 = 1+2*p*q := by linarith only [hp2,hq2]
  have hh : 1 ≤ p+q := by nlinarith only [ht,hp,hq,mul_pos hp hq]
  have hu : p+q ≤ 1.4 := by
    have h1 : p*q ≤ 0.48 := by nlinarith only [hv,hr]
    nlinarith only [ht,h1]
  let x := p+q-1
  have hx : 0 ≤ x := by unfold x; linarith
  have hx1 : x ≤ 0.4 := by unfold x; linarith
  have he : factor p q * avg finalLoss p q = 1+2*x^3+x^4 := by
    rw [eq,mul_add,scale_linear hp hq hp2 hq2]
    unfold factor x
    rw [show 4*p*q = 2*((p+q)^2-1) by linarith only [ht]]
    have hs : ((p+q)^2-1)^2 = 1-r^2 := by rw [ht]; linarith only [hv]
    linarith only [hs]
  rw [he]
  unfold budget
  split <;> linarith only [pow_le_pow_left₀ hx hx1 3,pow_le_pow_left₀ hx hx1 4]

lemma scale_initial {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hp2 : p^2 = (1+r)/2) (hq2 : q^2 = (1-r)/2) (hr : 0.3 ≤ r) (hr1 : r ≤ 5/8) :
    budget r * (factor p q * avg initial p q) ≤ 1 := by
  have eq : avg initial p q = (1+r^2)/32*(1/p^3+1/q^3) := by
    unfold avg initial
    rw [hp2,hq2]
    field_simp
    ring
  have hv : 4*(p*q)^2 = 1-r^2 := by rw [mul_pow,hp2,hq2];ring
  have ht : (p+q)*(p^3+q^3) = (1+2*p*q)*(1-p*q) := by
    rw [show (p+q)*(p^3+q^3) = (p^2+q^2+2*p*q)*(p^2+q^2-p*q) by ring,
      show p^2+q^2=1 by linarith only [hp2,hq2]]
  have he : factor p q * avg initial p q =
      (1+r^2)*((1+2*p*q)*(1-p*q))/(8*(p*q)^2) := by
    rw [eq,← ht]
    unfold factor
    field_simp
    ring
  have hr0 : 0 ≤ r := by linarith
  have hi := pow_le_pow_left₀ hr0 hr1 2
  have hl : 0.39 ≤ p*q := by nlinarith only [hi,hv,mul_pos hp hq]
  have hk : (1+2*p*q)*(1-p*q) ≤ 1.09 := by
    linarith only [hl,sq_nonneg (p*q-0.39)]
  rw [he,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_left hk (show 0 ≤ 1+r^2 by positivity)
  unfold budget
  split_ifs with h
  · linarith only [hh,hv,pow_le_pow_left₀ hr0 h 2]
  · linarith only [hh,hv,hi]

end
end Conj39NearQuadratic

/-! ### Averaging over the selected coordinate -/

namespace Conj39NearQuadratic
open QStab QStab.Compression
noncomputable section

lemma pair_compare {r w h : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hw : 0 ≤ w)
    (hw1 : w ≤ 1) (hh : |h| ≤ w) :
    (Spec.D (w+r*(1-w))+Spec.D (w-r*(1-w)))/2 ≤
    (Spec.D (h+r*(1-w))+Spec.D (h-r*(1-w)))/2 := by
  have hx := mul_le_mul_of_nonneg_right hr1 (sub_nonneg.mpr hw1)
  have hy := mul_nonneg hr (sub_nonneg.mpr hw1)
  have h1 := two_point_le D_strictConcaveOn.concaveOn (c := r*(1-w)) hh
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  rw [add_comm (r*(1-w)) w,show r*(1-w)-w = -(w-r*(1-w)) by ring,D_neg,
    show r*(1-w)+h = h+r*(1-w) by ring,
    show r*(1-w)-h = -(h-r*(1-w)) by ring,D_neg] at h1
  linarith only [h1]

lemma pair_ray {p q r t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hp2 : p^2 = (1+r)/2) (hq2 : q^2 = (1-r)/2)
    (hr : 0.3 ≤ r) (hr1 : r ≤ 5/8) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Spec.D r + avg lin p q*t - ((1-t)*avg initial p q+t*avg finalLoss p q)*t^2 ≤
    (Spec.D (t+r*(1-t))+Spec.D (t-r*(1-t)))/2 := by
  have hx := mul_le_mul_of_nonneg_right (by linarith : r ≤ 1) (sub_nonneg.mpr hu)
  have hy := mul_nonneg (by linarith : 0 ≤ r) (sub_nonneg.mpr hu)
  rw [D_eq_add_sqrt (by rw [abs_of_pos (by linarith : 0 < r)]; linarith : |r| ≤ 1),
    D_eq_add_sqrt (abs_le.mpr ⟨by linarith,by linarith⟩ : |t+r*(1-t)| ≤ 1),
    D_eq_add_sqrt (abs_le.mpr ⟨by linarith,by linarith⟩ : |t-r*(1-t)| ≤ 1),
    ← hp2, ← hq2, Real.sqrt_sq hp.le, Real.sqrt_sq hq.le]
  have h1 := ray hp (by norm_num : (0:ℝ) ≤ 1) ht hu
  have h2 := ray hq (by norm_num : (0:ℝ) ≤ 0) ht hu
  have h3 := ray hq (by norm_num : (0:ℝ) ≤ 1) ht hu
  have h4 := ray hp (by norm_num : (0:ℝ) ≤ 0) ht hu
  rw [show (1-t)*p^2+t*1^2 = (1+(t+r*(1-t)))/2 by rw [hp2];ring] at h1
  rw [show (1-t)*q^2+t*0^2 = (1-(t+r*(1-t)))/2 by rw [hq2];ring] at h2
  rw [show (1-t)*q^2+t*1^2 = (1+(t-r*(1-t)))/2 by rw [hq2];ring] at h3
  rw [show (1-t)*p^2+t*0^2 = (1-(t-r*(1-t)))/2 by rw [hp2];ring] at h4
  unfold avg
  linarith only [h1,h2,h3,h4]

def normalizer (r : ℝ) := budget r * factor (Real.sqrt ((1+r)/2)) (Real.sqrt ((1-r)/2))

lemma pair_bound {r : ℝ} (hr : 0.3 ≤ r) (hr1 : r ≤ 5/8) :
    0 < normalizer r ∧ ∀ t h : ℝ, 0 ≤ t → t ≤ 1 → |h| ≤ t →
    normalizer r * Spec.D r + (budget r*r^2)*t + (-1)*t^2 ≤
      normalizer r * ((Spec.D (h+r*(1-t))+Spec.D (h-r*(1-t)))/2) := by
  let p := Real.sqrt ((1+r)/2)
  let q := Real.sqrt ((1-r)/2)
  have hp : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have hq : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have hp2 : p^2 = (1+r)/2 := Real.sq_sqrt (by linarith)
  have hq2 : q^2 = (1-r)/2 := Real.sq_sqrt (by linarith)
  have hc : 0 < budget r := by unfold budget; split <;> norm_num
  have hn : 0 < normalizer r := by change 0 < budget r * factor p q; unfold factor; positivity
  refine ⟨hn,?_⟩
  intro t h ht hu hh
  have h1 := (pair_ray hp hq hp2 hq2 hr hr1 ht hu).trans
    (pair_compare (by linarith : 0 ≤ r) (by linarith) ht hu hh)
  apply le_trans _ (mul_le_mul_of_nonneg_left h1 hn.le)
  change budget r * factor p q * _ + _ + _ ≤ budget r * factor p q * _
  linarith only [congrArg (fun x => budget r * t*x) (scale_linear hp hq hp2 hq2),
    mul_le_mul_of_nonneg_right (scale_initial hp hq hp2 hq2 hr hr1)
      (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg t)),
    mul_le_mul_of_nonneg_right (scale_end hp hq hp2 hq2 hr) (mul_nonneg ht (sq_nonneg t))]

end
end Conj39NearQuadratic

/-! ### The monotone case from 3/10 to 5/8 -/

namespace Conj39NearQuadratic
open QStab QStab.Compression SmallRhoV2FKN SmallRhoV2HC Conj39Central
variable {n : ℕ}

lemma monotone_sections {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    (hm : Monotone f) (i : Fin n) (x : Fin n → Bool) :
    (|secS i f x| = 0 ∨ |secS i f x| = 1) ∧
    secD i f x = 1 + (-1:ℝ)*|secS i f x| := by
  have h : f (Function.update x i false) ≤ f (Function.update x i true) := by
    apply hm
    intro j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj]
  unfold secS secD
  rcases hf (Function.update x i true) with u|u <;>
    rcases hf (Function.update x i false) with v|v <;>
    rw [u,v] at h ⊢ <;> norm_num at *

lemma section_mass {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (hm : Monotone f)
    (hne : ¬ IsDictator f) (i : Fin n) (hi : 0.952 ≤ |fc f {i}|) :
    0 < E (fun y => |secS i f y|) ∧ E (fun y => |secS i f y|) ≤ 0.048 := by
  let g := fun y => |secS i f y|
  have hd : E (secD i f) = fc f {i} := by
    unfold fc
    rw [← E_secS i (fun x => f x * chi {i} x)]
    congr 1
    funext x
    simp only [secS, secD, chi_singleton, Function.update_self, sgn, ite_true,
      Bool.false_eq_true, ite_false]
    ring
  have hn : 0 ≤ E (secD i f) := by
    rw [← E_const (ι := Fin n) 0]
    apply E_mono
    intro x
    obtain ⟨h,h'⟩ := monotone_sections hf hm i x
    rcases h with h|h <;> linarith
  rw [hd] at hn
  rw [abs_of_nonneg hn] at hi
  have eq : secD i f = fun y => 1 + (-1:ℝ)*g y :=
    funext fun x => (monotone_sections hf hm i x).2
  rw [eq,E_add,E_const,E_smul] at hd
  have hp : 0 ≤ E g := by
    rw [← E_const (ι := Fin n) 0]
    exact E_mono fun _ => abs_nonneg _
  have h1 : fc f {i} ≠ 1 := fun h =>
    hne ⟨i, Or.inl (eq_sgn_of_fc_singleton_eq_one hf h)⟩
  change 0 < E g ∧ E g ≤ 0.048
  constructor
  · by_contra! h
    exact h1 (by linarith)
  · linarith

theorem high_close (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hm : Monotone f) (hne : ¬ IsDictator f) (hc : 0.952 ≤ maxFc1 f)
    {r : ℝ} (hr : 0.3 ≤ r) (hr1 : r ≤ 5/8) :
    Spec.D r < E (fun x => Spec.D (T r f x)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,hi⟩ := exists_eq_maxFc1 f
  rw [hi] at hc
  let g := fun y => |secS i f y|
  have hg : IsZeroOne g := fun x => (monotone_sections hf hm i x).1
  have hd : secD i f = fun y => 1 + (-1:ℝ)*g y :=
    funext fun x => (monotone_sections hf hm i x).2
  obtain ⟨h0,h1⟩ := section_mass hf hm hne i hc
  have hs : E (fun x => T r g x ^ 2) < budget r*r^2*E g :=
    support_second hg h0 h1 hr hr1
  obtain ⟨hnorm,hpair⟩ := pair_bound hr hr1
  have hra : |r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : IsBounded g := fun x => by rcases hg x with u|u <;> simp [u]
  have hpt (x : Fin n → Bool) :
      normalizer r * Spec.D r + (budget r*r^2)*T r g x + (-1)*(T r g x)^2 ≤
      normalizer r * ((Spec.D (T r (secS i f) x+r*T r (secD i f) x)+
        Spec.D (T r (secS i f) x-r*T r (secD i f) x))/2) := by
    have hh : |T r (secS i f) x| ≤ T r g x :=
      abs_T_le_T_abs (by linarith) (by linarith) (secS i f) x
    have he : T r (secD i f) x = 1-T r g x := by
      rw [hd,T_add,T_const,T_smul]; ring
    rw [he]
    exact hpair _ _ ((abs_nonneg _).trans hh)
      ((le_abs_self _).trans (abs_T_le_one hra hb x)) hh
  have h := E_mono hpt
  rw [E_add,E_add,E_const,E_smul,E_T,E_smul,E_smul] at h
  rw [E_comp_T_eq Spec.D r i f]
  apply lt_of_mul_lt_mul_left _ hnorm.le
  linarith only [h,hs]

end Conj39NearQuadratic

namespace Conj39NearQuadratic
open QStab SmallRhoV2FKN Conj39Central

/-- A monotone non-coordinate with degree-one Fourier weight at least 37/40
    satisfies the strict Tsallis inequality throughout the middle interval. -/
theorem monotone_high_weight {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hm : Monotone f) (hne : ¬ IsDictator f) (hw : 0.925 ≤ W1 f)
    {r : ℝ} (hr : 25/256 ≤ r) (hr1 : r ≤ 5/8) : 0 < gap r f := by
  rcases le_total r 0.3 with h|h
  · exact strict_high_weight hn hf hne hw hr h
  have hs := high_close hn hf hm hne (Conj39LargeCoefficient.large_coefficient hn hf hw).le h hr1
  unfold gap
  linarith only [hs,D_le_sqrt_two (E f)]

def Remaining (n : ℕ) (r : ℝ) : Prop :=
  ∀ f : (Fin n → Bool) → ℝ, IsBoolean f → Monotone f →
    0 ≤ E f → E f < 9/10 → ¬ IsDictator f → W1 f < 0.925 → 0 < gap r f

theorem remaining_iff {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 25/256 ≤ r) (hr1 : r ≤ 5/8) :
    MflConj39.Conj39At n r ↔ Remaining n r := by
  rw [conj39At_iff_central hn (by linarith) (by linarith)]
  constructor
  · exact fun h f hb hm h0 h1 hd _ => h f hb hm h0 h1 hd
  intro h f hb hm h0 h1 hd
  rcases lt_or_ge (W1 f) 0.925 with hl|hw
  · exact h f hb hm h0 h1 hd hl
  · exact monotone_high_weight hn hb hm hd hw hr hr1

end Conj39NearQuadratic

#print axioms Conj39NearQuadratic.strict_high_weight
#print axioms Conj39NearQuadratic.monotone_high_weight
#print axioms Conj39NearQuadratic.remaining_iff
