import Lib.Conj39Production
import Lib.Conj39KyChord

namespace Conj39KyEdge
open MflConj39 QStab QStab.Compression Conj39KyChord
noncomputable section
variable {n : ℕ}

theorem kernel_flip (x y : Fin n → Bool) (r : ℝ) :
    2*r * kernelVelocity r x y =
      ∑ i : Fin n, (noiseKernel r x y - noiseKernel r (flipAt i x) y) := by
  unfold kernelVelocity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let k (z : Fin n → Bool) (j : Fin n) := if z j = y j then (1+r)/2 else (1-r)/2
  have he (z : Fin n → Bool) :
      noiseKernel r z y = (∏ j ∈ Finset.univ.erase i, k z j) * k z i :=
    (Finset.prod_erase_mul _ (k z) (Finset.mem_univ i)).symm
  have hu : (∏ j ∈ Finset.univ.erase i, k (flipAt i x) j) =
      ∏ j ∈ Finset.univ.erase i, k x j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    dsimp only [k]
    rw [flipAt_apply_of_ne (Finset.mem_erase.mp hj).1]
  rw [he x, he (flipAt i x), hu]
  change 2*r*((∏ j ∈ Finset.univ.erase i, k x j) * _) = _
  have hi : k x i - k (flipAt i x) i = 2*r*(if x i = y i then (1:ℝ)/2 else -1/2) := by
    dsimp only [k]
    rw [flipAt_apply_self]
    cases x i <;> cases y i <;> norm_num <;> ring
  rw [← mul_sub, hi]
  ring

def z (g : (Fin n → Bool) → Bool) (r : ℝ) (x : Fin n → Bool) : ℝ :=
  2 * noiseOp r (boolToReal g) x - 1

theorem posterior_flip (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) (r : ℝ) :
    4*r * posteriorVelocity g r x =
      ∑ i : Fin n, (z g r x - z g r (flipAt i x)) := by
  have h : 2*r * posteriorVelocity g r x =
      ∑ i : Fin n, (noiseOp r (boolToReal g) x - noiseOp r (boolToReal g) (flipAt i x)) := by
    unfold posteriorVelocity noiseOp
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, kernel_flip, Finset.sum_mul, sub_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  rw [show 4*r = 2*(2*r) by ring, mul_assoc, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold z
  ring

theorem force_rate (p v : ℝ) :
    -entropyVelocity p v = 4 * Real.sqrt 2 * v * force (2*p-1) := by
  unfold entropyVelocity force
  rw [show 1 - (2*p-1) = 2*(1-p) by ring, show 1+(2*p-1) = 2*p by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have h : Real.sqrt 2 ≠ 0 := by positivity
  simp only [div_eq_mul_inv, mul_inv_rev]
  -- Square-root factors at p = 0 or 1 are allowed to vanish.
  have hu : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ h
  linear_combination (v * (Real.sqrt p)⁻¹ - v * (Real.sqrt (1-p))⁻¹) * hu

theorem by_flip (f : (Fin n → Bool) → ℝ) (i : Fin n) :
    2 * (∑ x, force (f x) * (f x - f (flipAt i x))) =
      ∑ x, (f x - f (flipAt i x)) * (force (f x) - force (f (flipAt i x))) := by
  let G (x : Fin n → Bool) := force (f x) * (f x - f (flipAt i x))
  have h : (∑ x, G (flipAt i x)) = ∑ x, G x :=
    sum_comp_reflectMask (unitMask i) G
  change 2 * (∑ x, G x) = _
  rw [two_mul]
  nth_rw 2 [← h]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [G]
  rw [flipAt_flipAt]
  ring

theorem edge_identity (g : (Fin n → Bool) → Bool) (r : ℝ) :
    2*r * production g r = Real.sqrt 2 *
      boolExpect (fun x => ∑ i : Fin n, (z g r x - z g r (flipAt i x)) *
        (force (z g r x) - force (z g r (flipAt i x)))) := by
  have he (x : Fin n → Bool) :
      r * -entropyVelocity (noiseOp r (boolToReal g) x) (posteriorVelocity g r x) =
      Real.sqrt 2 * ∑ i : Fin n, force (z g r x) * (z g r x - z g r (flipAt i x)) := by
    rw [force_rate, ← Finset.mul_sum, ← posterior_flip]
    unfold z
    ring
  unfold production boolExpect
  rw [← neg_div, ← Finset.sum_neg_distrib, ← mul_div_assoc, ← mul_div_assoc]
  congr 1
  rw [mul_assoc, Finset.mul_sum _ _ r]
  simp_rw [he]
  rw [← Finset.mul_sum, mul_left_comm]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (x : Fin n → Bool) (i : Fin n) => (z g r x - z g r (flipAt i x)) *
      (force (z g r x) - force (z g r (flipAt i x)))), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by_flip (z g r) i

theorem energy_le (g : (Fin n → Bool) → Bool) (r a : ℝ)
    (ha : |a| < 1) (hlo : ∀ x, a < z g r x) (hin : ∀ x, |z g r x| < 1) :
    Real.sqrt 2 * boolExpect (fun x => ∑ i : Fin n,
      (arc a (z g r x) - arc a (z g r (flipAt i x)))^2) ≤ 2*r * production g r := by
  rw [edge_identity]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  unfold boolExpect
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
  rcases lt_trichotomy (z g r (flipAt i x)) (z g r x) with h | h | h
  · exact (arc_bounds ha (hin _) (hin _) (hlo _) h).2
  · rw [h]
    simp
  · have H := (arc_bounds ha (hin x) (hin (flipAt i x)) (hlo x) h).2
    linarith only [H]

end
end Conj39KyEdge
#print axioms Conj39KyEdge.energy_le
