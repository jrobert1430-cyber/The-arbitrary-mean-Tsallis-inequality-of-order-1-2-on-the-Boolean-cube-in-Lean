import Lib.SmallRhoV2HC

/- The odd projection keeps every singleton coefficient. -/
namespace Conj39Antipode
open QStab SmallRhoV2HC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem weight_le {f : (ι → Bool) → ℝ} (hf : IsBoolean f) : W1 f ≤ 1 - |E f| := by
  let g := fun x : ι → Bool => f (fun i => !x i)
  let u := fun x => (f x - g x) / 2
  have hg : E g = E f := E_comp_not f
  have hw : W1 u = W1 f := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := E_comp_not (fun x => f x * chi {i} x)
    have hfc : fc u {i} = fc f {i} := by
      have ht : (fun x => u x * chi {i} x) =
          (fun x => (1/2:ℝ) * (f x * chi {i} x) +
            (1/2:ℝ) * (f (fun j => !x j) * chi {i} (fun j => !x j))) := by
        funext x
        simp only [u, g, chi_singleton]
        cases x i <;> simp [sgn] <;> ring
      unfold fc
      rw [ht, E_add, E_smul, E_smul, he]
      ring
    rw [hfc]
  have hu : W1 f ≤ E (fun x => u x ^ 2) := by
    rw [parseval_sq, hw]
    linarith only [sq_nonneg (E u), remEnergy_nonneg u]
  have hb : ∀ c : ℝ, c = 1 ∨ c = -1 → W1 f ≤ 1 + c * E f := by
    intro c hc
    have hh : E (fun x => u x ^ 2) ≤
        E (fun x => 1 + (c/2 * f x + c/2 * g x)) := by
      refine E_mono fun x => ?_
      have hx : g x = 1 ∨ g x = -1 := hf _
      unfold u
      rcases hc with rfl|rfl <;> rcases hf x with h|h <;> rcases hx with j|j <;> norm_num [h,j]
    rw [E_add, E_const, E_add, E_smul, E_smul, hg] at hh
    linarith only [hu,hh]
  rcases le_total 0 (E f) with h | h
  · rw [abs_of_nonneg h]
    linarith only [hb (-1) (Or.inr rfl)]
  · rw [abs_of_nonpos h]
    linarith only [hb 1 (Or.inl rfl)]

end Conj39Antipode

#print axioms Conj39Antipode.weight_le
