import Lib.Conj39WeightedContact
import Lib.Conj39MidRhoFastShard

/- Keep the actual Bellman lower bound when using the pure-power splice.
   The ordinary Conj39At conclusion alone drops the strict margin. -/
namespace Conj39WeightedAnchor
open MflConj39 MflConj39Bridge QStab Conj39WeightedContact Conj39KyEnergy
open MflConj39MidRhoBase MflConj39PowerConvex MflConj39Splice
open MflConj39MidRhoFastShard MflConj39MidRhoEval MflConj39MidRho1D
open MflConj39MidRhoSound MflKernelCert

def Profile (U : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ n : ℕ, ∀ g : (Fin n → Bool) → ℝ, MflConj39MidRhoBase.IsZeroOne g →
    Monotone g → U (E g) ≤ E (fun x => Real.sqrt (T r g x))

theorem raw_profile {U : ℝ → ℝ} {r d q : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hd : 0 < d) (hd' : d ≤ 1/2)
    (hq : 1/(2-r^2) ≤ q) (hUd : 0 < U d)
    (hU1 : U 1 ≤ 1) (hh : U (1/2) = hRho r)
    (hl : ∀ c : ℝ, 0 ≤ c → c < d → U c ≤ U d * (c/d)^q)
    (hr : ∀ c : ℝ, d ≤ c → c ≤ 2*d → U d * (c/d)^q ≤ U c)
    (hout : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬(a = 0 ∧ b = 1) →
      d < (a+b)/2 → BellmanDualCert U r a b false) :
    Profile U r := by
  let P : ℝ → ℝ := fun c => U d*(c/d)^q
  let V : ℝ → ℝ := fun c => if c < d then P c else U c
  have up (c : ℝ) (hc : 0 ≤ c) : U c ≤ V c := by
    unfold V
    split
    · exact hl c hc (by assumption)
    · exact le_rfl
  have pu (c : ℝ) (hc : c ≤ 2*d) : P c ≤ V c := by
    unfold V
    split
    · exact le_rfl
    · exact hr c (by linarith) hc
  have same (c : ℝ) (hc : d ≤ c) : V c = U c := ite_eq_right (not_lt.mpr hc)
  have join : U d = P d := by simp [P,hd.ne']
  have hq0 : 0 < q := lt_of_lt_of_le (div_pos one_pos (by nlinarith)) hq
  have hv : Profile V r := by
    refine E_sqrt_T_ge_U_of_monotone hr0 hr1 ?_ ?_ ?_ ?_
    · simp [V,hd,P,Real.zero_rpow hq0.ne']
    · rw [same 1 (by linarith)]; exact hU1
    · rw [same _ hd']; exact hh
    intro a b ha hab hb hne
    by_cases h : (a+b)/2 ≤ d
    · obtain ⟨A,B,hA,hB,hpt,hgoal⟩ := purePower_bellman_exists hr0 hr1 hUd hd hq ha hab
      exact dual_transfer_A hA hB hpt hgoal (pu a (by linarith)) (pu b (by linarith))
        (by
          rcases h.lt_or_eq with hlt|heq
          · exact (ite_eq_left hlt).le
          · rw [heq, same d le_rfl, join])
    · exact dual_transfer (hout a b ha hab hb hne (lt_of_not_ge h)) (up a ha)
        (up b (by linarith)) (up _ (by linarith)) (up _ (by linarith))
        (same _ (lt_of_not_ge h).le).le
  intro n g hg hmon
  apply le_trans _ (hv n g hg hmon)
  apply up
  rw [← E_const (ι := Fin n) 0]
  exact E_mono fun x => (isZeroOne_bounds hg x).1

theorem from_coverage (B : MidRhoBasis) (lo hi d : ℚ)
    (hband : B.rhoLoR < B.rhoHiR) (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hrect : RectDualCoveredAbove B lo hi d 0 1 0 1)
    (slabs : List SpliceSlab) (hsplice : spliceSlabsChain_ok B d hi lo slabs = true)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hlo : (lo : ℝ) ≤ r) (hhi : r ≤ (hi : ℝ)) :
    Profile (evalUBasis B r) r := by
  have ha := abs_of_pos hr0
  obtain ⟨s,_,hs,hsl,hsh⟩ := spliceSlabsChain_sound B d hi slabs lo hsplice
    (ρ := r) (by rwa [ha]) (by rwa [ha])
  have hb := spliceSlab_sound B d s hband hq hs hsl hsh
  rw [ha] at hb
  obtain ⟨hd,hd',hq',hu,hl,hr⟩ := hb
  refine raw_profile hr0 hr1 hd hd' hq' hu (evalUBasis_one B r).le
    (evalUBasis_half B r) hl hr ?_
  intro a b h0 hab h1 hne hmid
  exact hrect hlo hhi (by norm_num; exact h0) (by norm_num; exact hab.le.trans h1)
    (by norm_num; exact h0.trans hab.le) (by norm_num; exact h1)
    h0 hab h1 hne (Or.inl hmid) false (by simp)


/-- The raw Bellman profile controls both labels, including in the spliced tail. -/
theorem pair_lower {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmon : Monotone f) {U : ℝ → ℝ} {r : ℝ}
    (hp : Profile U r) (hr : |r| ≤ 1) :
    U ((1-E f)/2) + U ((1+E f)/2) ≤ E (fun x => Spec.D (T r f x)) := by
  let g : (Fin n → Bool) → ℝ := fun x => (1+f x)/2
  have hz := isZeroOne_half_add hf
  have hm := monotone_half_add hmon
  have ht : g = fun x => (1/2:ℝ)+(1/2:ℝ)*f x := by funext x; unfold g; ring
  have he : E g = (1+E f)/2 := by rw [ht,E_add,E_const,E_smul]; ring
  have hD : (fun x => Spec.D (T r f x)) = fun x =>
      Real.sqrt (T r g x) + Real.sqrt (1-T r g x) := by
    funext x
    have hb : IsBounded f := fun y => by rcases hf y with hy|hy <;> simp [hy]
    rw [D_eq_add_sqrt (abs_T_le_one hr hb x),ht,T_add,T_const,T_smul]
    congr 2 <;> ring
  rw [hD,E_add,add_comm (U _),← he,show (1-E f)/2 = 1-E g by rw [he]; ring]
  refine add_le_add (hp n g hz hm) ?_
  rw [← E_sqrt_T_flipComp,← E_flipComp g]
  exact hp n _ (isZeroOne_flipComp hz) (monotone_flipComp hm)

/-- Only the one-dimensional scalar margin remains once coverage is known. -/
theorem weighted_anchor {n : ℕ} (g : (Fin n → Bool) → Bool)
    (hmon : Monotone (boolToSigned g)) {U : ℝ → ℝ}
    (hp : Profile U (5/8)) {θ : ℝ}
    (hslack : Spec.D (E (boolToSigned g)) -
        (Real.sqrt 2 - Spec.D (5/8)) * (1-θ) <
        U ((1-E (boolToSigned g))/2) + U ((1+E (boolToSigned g))/2)) :
    weightedExcess θ g (5/8) < 0 := by
  have hr : |(5/8:ℝ)| ≤ 1 := by norm_num
  have h := hslack.trans_le (pair_lower (isBoolean_boolToSigned g) hmon hp hr)
  have hδ : Real.sqrt 2 * delta (5/8) = Real.sqrt 2 - Spec.D (5/8) := by
    unfold delta
    field_simp
  have hθ : quarticTheta θ (5/8) = θ := by unfold quarticTheta; ring
  rw [weightedExcess, weightedBarrier, hθ, tsallisHalfMI_eq_D hr]
  rw [← hδ] at h
  linarith only [h]

end Conj39WeightedAnchor
#print axioms Conj39WeightedAnchor.from_coverage
#print axioms Conj39WeightedAnchor.pair_lower
#print axioms Conj39WeightedAnchor.weighted_anchor
