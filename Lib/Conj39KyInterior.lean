import Lib.Conj39KyEdge

namespace Conj39KyEdge
open MflConj39 QStab.Compression Conj39KyChord
noncomputable section
variable {n : ℕ} {g : (Fin n → Bool) → Bool} {r : ℝ}

/-- A canonical starting point strictly below all signed posteriors and zero. -/
def start (g : (Fin n → Bool) → Bool) (r : ℝ) : ℝ :=
  (min 0 (Finset.univ.inf' Finset.univ_nonempty (z g r)) - 1) / 2

theorem z_inside (hr : 0 < r) (hr1 : r < 1)
    (h0 : ¬ ∀ y, g y = false) (h1 : ¬ ∀ y, g y = true)
    (x : Fin n → Bool) : |z g r x| < 1 := by
  obtain ⟨y,hy⟩ := not_forall.mp h0
  obtain ⟨w,hw⟩ := not_forall.mp h1
  have hp (a : Fin n → Bool) : 0 < noiseKernel r x a := by
    unfold noiseKernel
    apply Finset.prod_pos
    intro i _
    split <;> linarith
  have hlo : 0 < noiseOp r (boolToReal g) x := by
    unfold noiseOp
    refine Finset.sum_pos' (fun a _ => mul_nonneg (hp a).le (boolToReal_nonneg g a))
      ⟨y,Finset.mem_univ y,?_⟩
    have he : g y = true := by cases e : g y; exact (hy e).elim; rfl
    simpa [boolToReal,he] using hp y
  have hhi : noiseOp r (boolToReal g) x < 1 := by
    unfold noiseOp
    rw [← noiseKernel_sum_one r x]
    refine Finset.sum_lt_sum (fun a _ => mul_le_of_le_one_right (hp a).le
      (boolToReal_le_one g a)) ⟨w,Finset.mem_univ w,?_⟩
    simpa [boolToReal,hw] using hp w
  unfold z
  rw [abs_lt]
  constructor <;> linarith

theorem start_bounds (hin : ∀ x, |z g r x| < 1) :
    |start g r| < 1 ∧ start g r < 0 ∧ ∀ x, start g r < z g r x := by
  let m := Finset.univ.inf' Finset.univ_nonempty (z g r)
  have hm : -1 < m := (Finset.lt_inf'_iff _).2 fun i _ => (abs_lt.mp (hin i)).1
  have hl : -1 < min 0 m := lt_min (by norm_num) hm
  have hu : min 0 m ≤ 0 := min_le_left _ _
  change |(min 0 m - 1)/2| < 1 ∧ (min 0 m - 1)/2 < 0 ∧ ∀ x, (min 0 m - 1)/2 < z g r x
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith, ?_⟩
  intro x
  have hx : min 0 m ≤ z g r x := (min_le_right _ m).trans (Finset.inf'_le _ (Finset.mem_univ x))
  linarith

theorem energy_nonconstant (hr : 0 < r) (hr1 : r < 1)
    (h0 : ¬ ∀ y, g y = false) (h1 : ¬ ∀ y, g y = true) :
    Real.sqrt 2 * boolExpect (fun x => ∑ i : Fin n,
      (arc (start g r) (z g r x) - arc (start g r) (z g r (flipAt i x)))^2)
      ≤ 2*r * production g r := by
  have hin := z_inside hr hr1 h0 h1
  obtain ⟨ha, _, hlo⟩ := start_bounds hin
  exact energy_le g r _ ha hlo hin

end
end Conj39KyEdge
#print axioms Conj39KyEdge.energy_nonconstant
