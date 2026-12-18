/-
  Reduction of the rate estimate to scalar hypotheses, inspired by Ky,
  arXiv:2612.22557, Appendix E.3, in the normalization of MflConj39.
-/
import Lib.Conj39Energy
import Lib.Conj39KyInterior

namespace Conj39KyEnergy

open MflConj39 MflConj39Bridge QStab QStab.Compression Conj39KyChord Conj39KyEdge Conj39Energy
noncomputable section
variable {n : ℕ}

def dev (m x : ℝ) : ℝ :=
  (Spec.D m - Spec.D x) / Real.sqrt 2 - force m * (x-m)

def mass (g : (Fin n → Bool) → Bool) (r : ℝ) : ℝ :=
  tsallisHalfMI r g / (2 * Real.sqrt 2)

lemma z_eq (g : (Fin n → Bool) → Bool) (r : ℝ) (x : Fin n → Bool) :
    z g r x = T r (boolToSigned g) x := by
  rw [z, noiseOp_boolToReal_eq]; ring

lemma mean_dev (g : (Fin n → Bool) → Bool) {r : ℝ} (hr : |r| ≤ 1) :
    E (fun x => dev (E (boolToSigned g)) (z g r x)) = mass g r := by
  let f := boolToSigned g
  let m := E f
  have h : (fun x => dev m (z g r x)) = fun x =>
      Spec.D m / Real.sqrt 2 + (-1 / Real.sqrt 2) * Spec.D (T r f x) +
      (-force m) * T r f x + force m * m := by
    funext x
    rw [dev, z_eq]
    unfold f
    ring
  rw [h, E_add, E_add, E_add, E_const, E_smul, E_smul, E_const, E_T, mass, tsallisHalfMI_eq_D hr]
  unfold m f
  ring

lemma edge_exp (u : (Fin n → Bool) → ℝ) :
    boolExpect (fun x => ∑ i : Fin n, (u x - u (flipAt i x))^2) = 4 * edge u := by
  rw [← E_eq_boolExpect, E_sum _ (fun i x => (u x - u (flipAt i x))^2), edge, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← E_smul]
  congr 1
  funext x
  ring

/-- The comparison in (E.14) can be witnessed by any finite chain of chords.
    No diagonal convention or division by x-m is required. -/
def Witness (m b c α η : ℝ) : Prop :=
  ∀ x, |x| < 1 → x ≠ m → ∃ t, Chain (min x m) (max x m) t ∧
    α * dev m x + η * dev m x ^ 2 ≤ 2*b*|x-m| * t + c*(x-m)^2

lemma pointwise {m b c α η a x : ℝ} (h : Witness m b c α η) (hb : 0 ≤ b)
    (ha : |a| < 1) (hm : |m| < 1) (hx : |x| < 1) (ham : a < m) (hax : a < x) :
    α * dev m x + η * dev m x ^ 2 ≤
      2*b*(x-m)*(arc a x - arc a m) + c*(x-m)^2 := by
  rcases lt_trichotomy x m with hl | he | hr
  · obtain ⟨t, ht, hh⟩ := h x hx hl.ne
    rw [min_eq_left hl.le, max_eq_right hl.le] at ht
    rw [abs_of_neg (sub_neg.mpr hl)] at hh
    have hh' := (arc_bounds ha hx hm hax hl).1 t ht
    linarith only [hh, mul_le_mul_of_nonneg_left hh'
      (mul_nonneg (by positivity : 0 ≤ 2*b) (sub_nonneg.mpr hl.le))]
  · simp [he, dev]
  · obtain ⟨t, ht, hh⟩ := h x hx hr.ne'
    rw [min_eq_right hr.le, max_eq_left hr.le] at ht
    rw [abs_of_pos (sub_pos.mpr hr)] at hh
    exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      ((arc_bounds ha hm hx ham hr).1 t ht) (mul_nonneg (by positivity) (sub_nonneg.mpr hr.le))) _)

theorem production_lower (g : (Fin n → Bool) → Bool) {r : ℝ} (hr : |r| ≤ 1)
    {b c ℓ A α η a : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ b^2/2+c) (hη : 0 ≤ η)
    (hm : ℓ^2 ≤ E (boolToSigned g) ^ 2) (hA : W1 (boolToSigned g) ≤ A)
    (ha : |a| < 1) (habs : |E (boolToSigned g)| < 1) (ham : a < E (boolToSigned g))
    (hlo : ∀ x, a < z g r x) (hin : ∀ x, |z g r x| < 1)
    (h : Witness (E (boolToSigned g)) b c α η) :
    2 * Real.sqrt 2 * (α * mass g r + η * mass g r ^ 2 - penalty (r^2) b c ℓ A)
      ≤ r * production g r := by
  let u := fun x => arc a (z g r x)
  let v := fun x => dev (E (boolToSigned g)) (z g r x)
  have hv : E v = mass g r := mean_dev g hr
  have hl := energy_lower (isBoolean_boolToSigned g) hr hc hm hA hη u v
    (arc a (E (boolToSigned g))) (α := α) (fun x => by
      rw [← z_eq]
      exact pointwise h hb ha habs (hin x) ham (hlo x))
  rw [hv] at hl
  have he := energy_le g r a ha hlo hin
  rw [edge_exp u] at he
  linarith only [he, mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg 2)]

theorem production_central (g : (Fin n → Bool) → Bool) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hm0 : 0 ≤ E (boolToSigned g)) (hm1 : E (boolToSigned g) < 1)
    {b c ℓ A α η : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ b^2/2+c) (hη : 0 ≤ η)
    (hm : ℓ^2 ≤ E (boolToSigned g) ^ 2) (hA : W1 (boolToSigned g) ≤ A)
    (h : Witness (E (boolToSigned g)) b c α η) :
    2 * Real.sqrt 2 * (α * mass g r + η * mass g r ^ 2 - penalty (r^2) b c ℓ A)
      ≤ r * production g r := by
  have h0 : ¬ ∀ x, g x = false := by
    intro hx
    have he : boolToSigned g = fun _ => -1 := by funext x; simp [boolToSigned, hx, sgn]
    rw [he, E_const] at hm0
    norm_num at hm0
  have h1 : ¬ ∀ x, g x = true := by
    intro hx
    have he : boolToSigned g = fun _ => 1 := by funext x; simp [boolToSigned, hx, sgn]
    rw [he, E_const] at hm1
    exact (lt_irrefl _ hm1)
  have hin := z_inside hr hr1 h0 h1
  obtain ⟨ha,hneg,hlo⟩ := start_bounds hin
  exact production_lower g (by rw [abs_of_pos hr]; exact hr1.le) hb hc hη hm hA
    ha (by rwa [abs_of_nonneg hm0]) (hneg.trans_le hm0) hlo hin h

/-- In the normalization of (E.15) the ordinary dictator target is δ. -/
def delta (r : ℝ) : ℝ := 1 - Spec.D r / Real.sqrt 2

lemma mass_contact (g : (Fin n → Bool) → Bool) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (he : excess g r = 0) : mass g r = delta r := by
  have hra : |r| ≤ 1 := by rw [abs_of_pos hr]; exact hr1.le
  have ht := sub_eq_zero.mp he
  rw [mass, ht, bFun_half_eq, bFun_one_sub_abs_div_two hra, abs_of_pos hr, delta]
  field_simp
  ring

/-- Sufficient condition for excluding a descending unweighted contact.
    Its last hypothesis is an explicit scalar test, not an assumption on production. -/
theorem contact_rate (g : (Fin n → Bool) → Bool) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hm0 : 0 ≤ E (boolToSigned g)) (hm1 : E (boolToSigned g) < 1)
    (he : excess g r = 0)
    {b c ℓ A α η : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ b^2/2+c) (hη : 0 ≤ η)
    (hm : ℓ^2 ≤ E (boolToSigned g) ^ 2) (hA : W1 (boolToSigned g) ≤ A)
    (h : Witness (E (boolToSigned g)) b c α η)
    (hs : r * dictatorRate r <
      2 * Real.sqrt 2 * (α * delta r + η * delta r ^ 2 - penalty (r^2) b c ℓ A)) :
    dictatorRate r < production g r := by
  have hbound := production_central g hr hr1 hm0 hm1 hb hc hη hm hA h
  rw [mass_contact g hr hr1 he] at hbound
  exact lt_of_mul_lt_mul_left (hs.trans_le hbound) hr.le

end
end Conj39KyEnergy
