import Lib.Conj39QStabBridge

/- Downward continuation in the sign convention "information minus target".
   The contact condition is an explicit open hypothesis. -/
open Set Filter Topology
namespace MflConj39

theorem strict_left_of_positive_contact {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : Continuous f) (hb : f b < 0)
    (contact : ∀ x ∈ Ico a b, f x = 0 → ∃ d : ℝ, HasDerivAt f d x ∧ 0 < d) :
    f a < 0 := by
  by_contra! ha
  have compact : IsCompact (Icc a b ∩ {x | 0 ≤ f x}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  obtain ⟨x, ⟨⟨hax,hxb⟩,hx⟩,hmax⟩ := compact.exists_isGreatest ⟨a, ⟨le_rfl,hab⟩,ha⟩
  change 0 ≤ f x at hx
  have hlt : x < b := lt_of_le_of_ne hxb (by intro e; subst x; exact hb.not_ge hx)
  have hright : ∀ᶠ y in 𝓝[>] x, 0 < f y := by
    rcases hx.eq_or_lt with he | hp
    · obtain ⟨d,hd,hdp⟩ := contact x ⟨hax,hlt⟩ he.symm
      have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
      filter_upwards [ht.eventually (lt_mem_nhds hdp), self_mem_nhdsWithin] with y hy hxy
      change 0 < slope f x y at hy
      change x < y at hxy
      rw [slope_def_field, ← he, sub_zero] at hy
      exact (div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hy
    · exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hp)
  obtain ⟨y,hy,hxy,hyb⟩ := (hright.and
    ((show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin).and
      (show ∀ᶠ y in 𝓝[>] x, y < b from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)))).exists
  exact hxy.not_ge (hmax (show y ∈ Icc a b ∩ {z | 0 ≤ f z} from
    ⟨⟨hax.trans hxy.le,hyb.le⟩,hy.le⟩))

noncomputable def excess {n : ℕ} (g : (Fin n → Bool) → Bool) (r : ℝ) : ℝ :=
  tsallisHalfMI r g - (bFun (1/2) - bFun ((1-|r|)/2))

theorem continuous_excess {n : ℕ} (g : (Fin n → Bool) → Bool) : Continuous (excess g) := by
  have hk (x y : Fin n → Bool) : Continuous (fun r : ℝ => noiseKernel r x y) := by
    unfold noiseKernel
    apply continuous_finsetProd
    intro i _
    by_cases h : x i = y i <;> simp only [h, ite_true, ite_false] <;> fun_prop
  have ht (x : Fin n → Bool) : Continuous (fun r : ℝ => noiseOp r (boolToReal g) x) := by
    unfold noiseOp
    exact continuous_finsetSum _ fun y _ => (hk x y).mul continuous_const
  have hb : Continuous bFun := by unfold bFun s1; fun_prop
  have e : Continuous (fun r => boolExpect (fun x => bFun (noiseOp r (boolToReal g) x))) := by
    unfold boolExpect
    exact (continuous_finsetSum _ fun x _ => hb.comp (ht x)).div_const _
  have ha : Continuous (fun r : ℝ => (1-|r|)/2) := by fun_prop
  exact (continuous_const.sub e).sub (continuous_const.sub (hb.comp ha))

open MflConj39Bridge QStab in
lemma dictator_attains_target {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → Bool} (hdict : isDictator g ∨ isAntiDictator g) :
    MflConj39.tsallisHalfMI ρ g = MflConj39.bFun (1 / 2) - MflConj39.bFun ((1 - |ρ|) / 2) := by
  have hf_dict : QStab.IsDictator (boolToSigned g) := (isDictator_iff_qstab g).mp hdict
  obtain ⟨_, hbal⟩ := hf_dict.isBoolean_and_balanced
  have hT : ∀ x, QStab.Spec.D (QStab.T ρ (boolToSigned g) x) = QStab.Spec.D ρ := by
    intro x
    obtain ⟨i, hi | hi⟩ := hf_dict
    · have hfe : boolToSigned g = fun y => QStab.sgn (y i) := funext hi
      rw [hfe, QStab.T_sgn]
      rcases QStab.sgn_eq_or (x i) with hxi | hxi <;> simp [hxi, QStab.D_neg]
    · have hfe : boolToSigned g = fun y => (-1 : ℝ) * QStab.sgn (y i) := by
        ext y; rw [hi y]; ring
      rw [hfe, QStab.T_smul, QStab.T_sgn]
      rcases QStab.sgn_eq_or (x i) with hxi | hxi <;> simp [hxi, QStab.D_neg]
  have hgap := conj39_gap_eq_deficit_of_balanced hρ hbal
  rw [spec_deficit_eq] at hgap
  have hED : QStab.E (fun x => QStab.Spec.D (QStab.T ρ (boolToSigned g) x)) = QStab.Spec.D ρ := by
    simp_rw [hT, QStab.E_const]
  rw [hED, QStab.D_abs, sub_self, mul_zero] at hgap
  linarith

/-- This is the remaining analytic condition. Neither Ky nor Le establishes
    this unweighted condition on the whole required domain by itself. -/
def PositiveContact : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ g : (Fin n → Bool) → Bool,
    ¬ (isDictator g ∨ isAntiDictator g) →
    ∀ x : ℝ, 25/256 < x → x < 5/8 → excess g x = 0 →
      ∃ d : ℝ, HasDerivAt (excess g) d x ∧ 0 < d

theorem open_middle_of_contact
    (anchor : ∀ n : ℕ, 1 ≤ n → Conj39At n (5/8)) (contact : PositiveContact) :
    ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 25/256 < r → r < 5/8 → Conj39At n r := by
  intro n hn r hlo hhi
  have hr : |r| ≤ 1 := by rw [abs_of_pos (by linarith : 0 < r)]; linarith
  have strict (g : (Fin n → Bool) → Bool) (hg : ¬ (isDictator g ∨ isAntiDictator g)) :
      tsallisHalfMI r g < bFun (1/2) - bFun ((1-|r|)/2) := by
    have ht := anchor n hn
    have ha : excess g (5/8) < 0 := by
      apply sub_neg.mpr
      exact lt_of_le_of_ne (ht.1 g) fun e =>
        hg ((ht.2 (by norm_num) (by norm_num) hn g).mp e)
    have hz : excess g r < 0 := strict_left_of_positive_contact (f := excess g) (a := r) (b := 5/8) hhi.le (continuous_excess g) ha
      (fun x hx => contact n hn g hg x (hlo.trans_le hx.1) hx.2)
    unfold excess at hz
    exact sub_neg.mp hz
  constructor
  · intro g
    by_cases hg : isDictator g ∨ isAntiDictator g
    · exact (dictator_attains_target hr hg).le
    · exact (strict g hg).le
  · intro _ _ _ g
    exact ⟨fun he => Classical.byContradiction fun hg => (strict g hg).ne he, dictator_attains_target hr⟩

end MflConj39
#print axioms MflConj39.strict_left_of_positive_contact
#print axioms MflConj39.open_middle_of_contact

namespace MflConj39

theorem differentiable_excess {n : ℕ} (g : (Fin n → Bool) → Bool)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : DifferentiableAt ℝ (excess g) r := by
  have hk (x y : Fin n → Bool) : DifferentiableAt ℝ (fun t : ℝ => noiseKernel t x y) r := by
    unfold noiseKernel
    apply DifferentiableAt.fun_finsetProd
    intro i _
    by_cases h : x i = y i <;> simp only [h, ite_true, ite_false] <;> fun_prop
  have hpos (x y : Fin n → Bool) : 0 < noiseKernel r x y := by
    unfold noiseKernel
    apply Finset.prod_pos
    intro i _
    split <;> linarith
  have hpost (x : Fin n → Bool) :
      DifferentiableAt ℝ (fun t => bFun (noiseOp t (boolToReal g) x)) r := by
    by_cases h0 : ∀ y, g y = false
    · simp only [noiseOp, boolToReal, h0, Bool.false_eq_true, ite_false, mul_zero, Finset.sum_const_zero]
      exact differentiableAt_const _
    by_cases h1 : ∀ y, g y = true
    · simp only [noiseOp, boolToReal, h1, ite_true, mul_one, noiseKernel_sum_one]
      exact differentiableAt_const _
    push Not at h0 h1
    obtain ⟨y,hy⟩ := h0
    obtain ⟨z,hz⟩ := h1
    have hp : 0 < noiseOp r (boolToReal g) x := by
      apply Finset.sum_pos'
      · exact fun a _ => mul_nonneg (hpos x a).le (boolToReal_nonneg g a)
      · refine ⟨y,Finset.mem_univ y,?_⟩
        have he : g y = true := by cases e : g y; exact (hy e).elim; rfl
        simpa [boolToReal,he] using hpos x y
    have hq : noiseOp r (boolToReal g) x < 1 := by
      rw [← noiseKernel_sum_one r x]
      refine Finset.sum_lt_sum (fun a _ => mul_le_of_le_one_right (hpos x a).le
        (boolToReal_le_one g a)) ⟨z, Finset.mem_univ z, ?_⟩
      simpa [boolToReal,hz] using hpos x z
    have ht : DifferentiableAt ℝ (fun t => noiseOp t (boolToReal g) x) r := by
      unfold noiseOp
      exact DifferentiableAt.fun_sum fun a _ => (hk x a).mul (differentiableAt_const _)
    unfold bFun s1
    exact ((ht.sqrt hp.ne').add ((ht.const_sub 1).sqrt (sub_pos.mpr hq).ne') |>.sub_const 1).const_mul 2
  have hmi : DifferentiableAt ℝ (fun t => tsallisHalfMI t g) r := by
    unfold tsallisHalfMI boolExpect
    exact ((DifferentiableAt.fun_sum fun x _ => hpost x).div_const _).const_sub _
  have ha : DifferentiableAt ℝ (fun t : ℝ => (1-|t|)/2) r :=
    ((differentiableAt_id.abs hr.ne').const_sub 1).div_const 2
  have hp : 0 < (1-|r|)/2 := by rw [abs_of_pos hr]; linarith
  have hq : 0 < 1 - (1-|r|)/2 := by rw [abs_of_pos hr]; linarith
  have hd : DifferentiableAt ℝ (fun t : ℝ => bFun ((1-|t|)/2)) r := by
    unfold bFun s1
    exact ((ha.sqrt hp.ne').add ((ha.const_sub 1).sqrt hq.ne') |>.sub_const 1).const_mul 2
  exact hmi.sub (hd.const_sub _)

theorem crossing_of_failure (anchor : ∀ n : ℕ, 1 ≤ n → Conj39At n (5/8))
    (failure : ¬ ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 25/256 < r → r < 5/8 → Conj39At n r) :
    ∃ (n : ℕ) (g : (Fin n → Bool) → Bool) (r : ℝ), 1 ≤ n ∧
      ¬ (isDictator g ∨ isAntiDictator g) ∧ 25/256 < r ∧ r < 5/8 ∧
      excess g r = 0 ∧ deriv (excess g) r ≤ 0 := by
  by_contra h
  apply failure
  apply open_middle_of_contact anchor
  intro n hn g hg r hr hr' he
  exact ⟨_, (differentiable_excess g (by linarith : 0 < r) (by linarith : r < 1)).hasDerivAt,
    lt_of_not_ge fun hle => h ⟨n,g,r,hn,hg,hr,hr',he,hle⟩⟩

end MflConj39
#print axioms MflConj39.crossing_of_failure
