/-
  A two-weight Fourier lower bound for the entropy argument of
  Ky, arXiv:2612.22557, Appendix E.3. A pointwise comparison and a
  degree-one estimate remain hypotheses. No numerical assumptions are axioms.
-/
import Lib.SmallRhoV2HC

namespace Conj39Energy

open QStab QStab.Compression SmallRhoV2HC Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def edge (u : (ι → Bool) → ℝ) : ℝ :=
  ∑ i : ι, E (fun x => (u x - u (flipAt i x)) ^ 2 / 4)

omit [Fintype ι] in
lemma chi_flip (i : ι) (S : Finset ι) (x : ι → Bool) :
    chi S (flipAt i x) = (if i ∈ S then (-1:ℝ) else 1) * chi S x := by
  unfold chi
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, ← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase S
      (fun j => sgn (x j)) hi, flipAt_apply_self]
    have heq : ∏ j ∈ S.erase i, sgn (flipAt i x j) = ∏ j ∈ S.erase i, sgn (x j) := by
      apply prod_congr rfl
      intro j hj
      rw [flipAt_apply_of_ne (mem_erase.mp hj).1]
    rw [heq]
    cases x i <;> simp [sgn]
  · rw [ite_eq_right hi, one_mul]
    apply prod_congr rfl
    intro j hj
    rw [flipAt_apply_of_ne (show j ≠ i by rintro rfl; exact hi hj)]

lemma fc_flip (i : ι) (S : Finset ι) (u : (ι → Bool) → ℝ) :
    fc (fun x => u (flipAt i x)) S = (if i ∈ S then (-1:ℝ) else 1) * fc u S := by
  unfold fc
  rw [← E_comp_reflectMask (unitMask i) (fun x => u (flipAt i x) * chi S x)]
  change E (fun x => u (flipAt i (flipAt i x)) * chi S (flipAt i x)) = _
  simp_rw [flipAt_flipAt, chi_flip]
  rw [← E_smul]
  congr 1
  funext x
  ring

lemma edge_single (i : ι) (u : (ι → Bool) → ℝ) :
    E (fun x => (u x - u (flipAt i x)) ^ 2 / 4) =
      ∑ S : Finset ι, if i ∈ S then fc u S ^ 2 else 0 := by
  let d := fun x => (1/2 : ℝ) * u x + (-1/2 : ℝ) * u (flipAt i x)
  have heq : (fun x => (u x - u (flipAt i x))^2 / 4) = fun x => d x * d x := by
    funext x; unfold d; ring
  rw [heq, plancherel]
  apply sum_congr rfl
  intro S _
  have hd : fc d S = 1/2 * fc u S + (-1/2) * fc (fun x => u (flipAt i x)) S := by
    unfold fc
    rw [← E_smul, ← E_smul, ← E_add]
    congr 1
    funext x; unfold d; ring
  rw [hd, fc_flip]
  by_cases hi : i ∈ S <;> simp only [hi, ite_true, ite_false] <;> ring

theorem edge_eq (u : (ι → Bool) → ℝ) :
    edge u = ∑ S : Finset ι, (S.card : ℝ) * fc u S ^ 2 := by
  unfold edge
  simp_rw [edge_single]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter, show univ.filter (fun i => i ∈ S) = S by ext; simp]
  simp

/-- Complete the square with weight 1 on singletons and weight 2 above them. -/
theorem complete (b : ℝ) (z u : (ι → Bool) → ℝ) :
    2*b * (E (fun x => z x * u x) - E z * E u) ≤
      edge u + (b^2/2) * (Var z + W1 z) := by
  let nz := (univ : Finset (Finset ι)).erase ∅
  have he : E (fun x => z x * u x) - E z * E u = ∑ S ∈ nz, fc z S * fc u S := by
    rw [plancherel, ← sum_erase_add _ _ (mem_univ (∅ : Finset ι)), fc_empty, fc_empty,
      add_sub_cancel_right]
  have hv : Var z = ∑ S ∈ nz, fc z S ^ 2 := by
    unfold Var
    simp only [sq]
    rw [plancherel, ← sum_erase_add _ _ (mem_univ (∅ : Finset ι)), fc_empty, add_sub_cancel_right]
  have hw : W1 z = ∑ S ∈ nz, if S.card = 1 then fc z S ^ 2 else 0 := by
    rw [W1_eq_sum_card_one, sum_filter,
      ← sum_erase_add _ _ (mem_univ (∅ : Finset ι))]
    simp [nz]
  have hu : edge u = ∑ S ∈ nz, (S.card:ℝ) * fc u S ^ 2 := by
    rw [edge_eq, ← sum_erase_add _ _ (mem_univ (∅ : Finset ι))]
    simp [nz]
  rw [he, hv, hw, hu, mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  apply Finset.sum_le_sum
  intro S hS
  have hk : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)
  by_cases h : S.card = 1
  · rw [ite_eq_left h, h, Nat.cast_one]
    linarith only [sq_nonneg (fc u S - b * fc z S)]
  · rw [ite_eq_right h]
    have h2 : (2:ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
    linarith only [sq_nonneg (2*fc u S - b*fc z S),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg (fc u S))]

lemma center_sq (z : (ι → Bool) → ℝ) :
    E (fun x => (z x - E z)^2) = Var z := by
  have he : (fun x => (z x - E z)^2) =
      fun x => z x^2 + (-2 * E z) * z x + (E z)^2 := by funext x; ring
  rw [he, E_add, E_add, E_smul, E_const, Var]; ring

lemma noise_first (r : ℝ) (f : (ι → Bool) → ℝ) : W1 (T r f) = r^2 * W1 f := by
  unfold W1
  simp only [fc_T, card_singleton, pow_one, mul_pow, mul_sum]

noncomputable def penalty (s b c ℓ A : ℝ) : ℝ :=
  s * ((b^2+c)*A + s*(b^2/2+c)*(1-ℓ^2-A))

lemma two_level {f : (ι → Bool) → ℝ} (hf : IsBoolean f)
    {r : ℝ} (hr : |r| ≤ 1) {b c ℓ A : ℝ}
    (hc : 0 ≤ b^2/2+c) (hm : ℓ^2 ≤ E f ^ 2) (ha : W1 f ≤ A) :
    (b^2/2+c) * Var (T r f) + (b^2/2) * W1 (T r f) ≤ penalty (r^2) b c ℓ A := by
  have hs : r^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hv := E_T_sub_E_sq_le hr f
  rw [← E_T r f, center_sq, remEnergy_of_isBoolean hf] at hv
  have hk : 0 ≤ (b^2/2+c)*(1-r^2) + b^2/2 :=
    add_nonneg (mul_nonneg hc (sub_nonneg.mpr hs)) (by positivity)
  rw [noise_first, penalty]
  linarith only [mul_le_mul_of_nonneg_left hv hc,
    mul_le_mul_of_nonneg_left ha (mul_nonneg (sq_nonneg r) hk),
    mul_le_mul_of_nonneg_left hm (mul_nonneg (sq_nonneg (r^2)) hc)]

theorem mixed_bound {f : (ι → Bool) → ℝ} (hf : IsBoolean f)
    {r : ℝ} (hr : |r| ≤ 1) {b c ℓ A : ℝ}
    (hc : 0 ≤ b^2/2+c) (hm : ℓ^2 ≤ E f ^ 2) (ha : W1 f ≤ A)
    (u : (ι → Bool) → ℝ) (a : ℝ) :
    E (fun x => 2*b*(T r f x - E f)*(u x - a) + c*(T r f x - E f)^2) ≤
      edge u + penalty (r^2) b c ℓ A := by
  have he : (fun x => 2*b*(T r f x - E f)*(u x-a)) =
      fun x => 2*b*(T r f x * u x) + (-2*b*E f)*u x +
        (-2*b*a)*T r f x + 2*b*E f*a := by funext x; ring
  have hc' := complete b (T r f) u
  rw [E_T] at hc'
  have hv := center_sq (T r f)
  rw [E_T] at hv
  rw [E_add, he, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_const,
      E_smul, E_T, hv]
  linarith only [hc', two_level hf hr hc hm ha]

/-- Division-free form of Ky's pointwise comparison (E.14), after multiplying by
    the squared displacement. The inequality only needs to hold on the range. -/
theorem energy_lower {f : (ι → Bool) → ℝ} (hf : IsBoolean f)
    {r : ℝ} (hr : |r| ≤ 1) {b c ℓ A α η : ℝ}
    (hc : 0 ≤ b^2/2+c) (hm : ℓ^2 ≤ E f ^ 2) (ha : W1 f ≤ A)
    (hη : 0 ≤ η) (u v : (ι → Bool) → ℝ) (a : ℝ)
    (hp : ∀ x, α*v x + η*(v x)^2 ≤
      2*b*(T r f x - E f)*(u x - a) + c*(T r f x - E f)^2) :
    α*E v + η*(E v)^2 - penalty (r^2) b c ℓ A ≤ edge u := by
  have h := (E_mono hp).trans (mixed_bound hf hr hc hm ha u a)
  rw [E_add, E_smul, E_smul] at h
  have hv : E v ^ 2 ≤ E (fun x => v x ^ 2) := by
    rw [parseval_sq]
    linarith only [W1_nonneg v, remEnergy_nonneg v]
  linarith only [h, mul_le_mul_of_nonneg_left hv hη]

end Conj39Energy
