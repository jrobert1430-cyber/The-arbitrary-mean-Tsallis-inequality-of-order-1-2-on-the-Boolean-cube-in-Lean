import Lib.Conj39Continuation

/-! At any descending contact, the finite rate of information production is bounded
    above by the dictator rate. This lemma does not assert that contacts are impossible. -/

namespace MflConj39
noncomputable section

def kernelVelocity {n : ℕ} (r : ℝ) (x y : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i,
    if x j = y j then (1+r)/2 else (1-r)/2) * (if x i = y i then (1:ℝ)/2 else -1/2)

def posteriorVelocity {n : ℕ} (g : (Fin n → Bool) → Bool) (r : ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin n → Bool, kernelVelocity r x y * boolToReal g y

theorem kernel_velocity {n : ℕ} (x y : Fin n → Bool) (r : ℝ) :
    HasDerivAt (fun t => noiseKernel t x y) (kernelVelocity r x y) r := by
  let a (i : Fin n) (t : ℝ) := if x i = y i then (1+t)/2 else (1-t)/2
  let v (i : Fin n) := if x i = y i then (1:ℝ)/2 else -1/2
  have h (i : Fin n) : HasDerivAt (a i) (v i) r := by
    by_cases hi : x i = y i
    · simpa only [a,v,hi,ite_true] using ((hasDerivAt_id' r).const_add 1).div_const 2
    · simpa only [a,v,hi,ite_false] using ((hasDerivAt_id' r).const_sub 1).div_const 2
  simpa only [noiseKernel,kernelVelocity,a,v,smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (f := a) (f' := v) (fun i _ => h i))

theorem posterior_velocity {n : ℕ} (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) (r : ℝ) :
    HasDerivAt (fun t => noiseOp t (boolToReal g) x) (posteriorVelocity g r x) r := by
  unfold noiseOp posteriorVelocity
  exact HasDerivAt.fun_sum fun y _ => (kernel_velocity x y r).mul_const (boolToReal g y)

def entropyVelocity (p v : ℝ) : ℝ :=
  2 * (v / (2 * Real.sqrt p) + (-v) / (2 * Real.sqrt (1-p)))

theorem entropy_velocity {f : ℝ → ℝ} {r v : ℝ} (h : HasDerivAt f v r)
    (hp : 0 < f r) (hq : f r < 1) :
    HasDerivAt (fun t => bFun (f t)) (entropyVelocity (f r) v) r := by
  unfold bFun s1 entropyVelocity
  exact HasDerivAt.const_mul 2 (((h.sqrt hp.ne').add
    ((h.const_sub 1).sqrt (sub_pos.mpr hq).ne')).sub_const 1)

private theorem entropy_constant {f : ℝ → ℝ} {r v c : ℝ}
    (h : HasDerivAt f v r) (he : ∀ t, f t = c) :
    HasDerivAt (fun t => bFun (f t)) (entropyVelocity (f r) v) r := by
  have ef : f = fun _ => c := funext he
  rw [ef] at h ⊢
  have ev : v = 0 := h.unique (hasDerivAt_const r c)
  simpa only [ev, entropyVelocity, neg_zero, zero_div, zero_add, mul_zero] using
    (hasDerivAt_const r (bFun c))

theorem posterior_entropy_velocity {n : ℕ} (g : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun t => bFun (noiseOp t (boolToReal g) x))
      (entropyVelocity (noiseOp r (boolToReal g) x) (posteriorVelocity g r x)) r := by
  have h := posterior_velocity g x r
  by_cases h0 : ∀ y, g y = false
  · apply entropy_constant (c := 0) h
    intro t
    simp [noiseOp, boolToReal, h0]
  by_cases h1 : ∀ y, g y = true
  · apply entropy_constant (c := 1) h
    intro t
    simp [noiseOp, boolToReal, h1, noiseKernel_sum_one]
  obtain ⟨y,hy⟩ := not_forall.mp h0
  obtain ⟨z,hz⟩ := not_forall.mp h1
  have hp (a : Fin n → Bool) : 0 < noiseKernel r x a := by
    unfold noiseKernel
    apply Finset.prod_pos
    intro i _
    split <;> linarith
  apply entropy_velocity h
  · unfold noiseOp
    refine Finset.sum_pos' (fun a _ => mul_nonneg (hp a).le (boolToReal_nonneg g a))
      ⟨y,Finset.mem_univ y,?_⟩
    have he : g y = true := by cases e : g y; exact (hy e).elim; rfl
    simpa [boolToReal,he] using hp y
  · unfold noiseOp
    rw [← noiseKernel_sum_one r x]
    refine Finset.sum_lt_sum (fun a _ => mul_le_of_le_one_right (hp a).le
      (boolToReal_le_one g a)) ⟨z,Finset.mem_univ z,?_⟩
    simpa [boolToReal,hz] using hp z

def production {n : ℕ} (g : (Fin n → Bool) → Bool) (r : ℝ) : ℝ :=
  -boolExpect (fun x => entropyVelocity (noiseOp r (boolToReal g) x) (posteriorVelocity g r x))

def dictatorRate (r : ℝ) : ℝ := -entropyVelocity ((1-|r|)/2) (-1/2)

theorem excess_velocity {n : ℕ} (g : (Fin n → Bool) → Bool)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt (excess g) (production g r - dictatorRate r) r := by
  have hi : HasDerivAt (fun t => tsallisHalfMI t g) (production g r) r := by
    unfold tsallisHalfMI production boolExpect
    apply HasDerivAt.const_sub
    apply HasDerivAt.div_const
    exact HasDerivAt.fun_sum fun x _ => posterior_entropy_velocity g x hr hr1
  have hd : HasDerivAt (fun t : ℝ => bFun (1/2) - bFun ((1-|t|)/2)) (dictatorRate r) r := by
    unfold dictatorRate
    apply HasDerivAt.const_sub
    apply entropy_velocity (((hasDerivAt_abs_pos hr).const_sub 1).div_const 2)
    · change 0 < (1-|r|)/2; rw [abs_of_pos hr]; linarith
    · change (1-|r|)/2 < 1; rw [abs_of_pos hr]; linarith
  exact hi.sub hd

theorem production_at_crossing {n : ℕ} (g : (Fin n → Bool) → Bool)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    deriv (excess g) r ≤ 0 ↔ production g r ≤ dictatorRate r := by
  rw [(excess_velocity g hr hr1).deriv, sub_nonpos]

theorem production_crossing_of_failure (anchor : ∀ n : ℕ, 1 ≤ n → Conj39At n (5/8))
    (failure : ¬ ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 25/256 < r → r < 5/8 → Conj39At n r) :
    ∃ (n : ℕ) (g : (Fin n → Bool) → Bool) (r : ℝ), 1 ≤ n ∧
      ¬ (isDictator g ∨ isAntiDictator g) ∧ 25/256 < r ∧ r < 5/8 ∧
      excess g r = 0 ∧ production g r ≤ dictatorRate r := by
  obtain ⟨n,g,r,hn,hg,hlo,hhi,he,hd⟩ := crossing_of_failure anchor failure
  exact ⟨n,g,r,hn,hg,hlo,hhi,he,(production_at_crossing g (by linarith : 0 < r)
    (by linarith : r < 1)).mp hd⟩

end
end MflConj39
#print axioms MflConj39.excess_velocity
#print axioms MflConj39.production_crossing_of_failure
