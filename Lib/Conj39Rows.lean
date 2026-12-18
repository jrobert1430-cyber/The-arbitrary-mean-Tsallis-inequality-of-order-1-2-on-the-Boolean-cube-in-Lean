import Lib.Conj39WeightedAnchor
import Lib.Conj39RatePolynomial
import Lib.Conj39NearWide
import Lib.Conj39Reduction

/- Common interface for weighted and ordinary scalar certificates.
   The final implication is conditional on the actual row cover. -/
namespace Conj39Rows

open MflConj39 MflConj39Bridge QStab Conj39Central Conj39KyEnergy
  Conj39WeightedContact Conj39WeightedAnchor Conj39RatePolynomial
  Conj39NearQuadratic

def Margin (U : ℝ → ℝ) (m θ : ℝ) : Prop :=
  Spec.D m - (Real.sqrt 2 - Spec.D (5/8)) * (1-θ) < U ((1-m)/2) + U ((1+m)/2)

def HasRow (U : ℝ → ℝ) (m w : ℝ) : Prop :=
  ∃ θ b c ℓ A α η : ℝ,
    0 ≤ θ ∧ (θ = 0 ∨ Margin U m θ) ∧
    0 ≤ b ∧ 0 ≤ b^2/2+c ∧ 0 ≤ η ∧ ℓ^2 ≤ m^2 ∧ w ≤ A ∧
    Witness m b c α η ∧
    ∀ u : ℝ, 1887/2000 ≤ u → u < 1 → 0 < ratePoly θ b c ℓ A α η u

def Cover (U : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ f : (Fin n → Bool) → ℝ,
    IsBoolean f → Monotone f → 0 ≤ E f → E f < 9/10 →
    W1 f < 0.925 → HasRow U (E f) (W1 f)

lemma zero_weight {n : ℕ} (g : (Fin n → Bool) → Bool) :
    weightedExcess 0 g (5/8) = excess g (5/8) := by
  have hr : |(5/8:ℝ)| ≤ 1 := by norm_num
  have hδ : Real.sqrt 2 * delta (5/8) = Real.sqrt 2 - Spec.D (5/8) := by
    unfold delta
    field_simp
  rw [weightedExcess, weightedBarrier, quarticTheta, zero_mul, sub_zero,
    excess, bFun_half_eq, bFun_one_sub_abs_div_two hr, abs_of_pos (by norm_num : (0:ℝ) < 5/8)]
  linarith only [hδ]

theorem middle_of_cover {U : ℝ → ℝ} (hp : Profile U (5/8))
    (anchor : ∀ n : ℕ, 1 ≤ n → Conj39At n (5/8)) (rows : Cover U) :
    ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 25/256 < r → r < 5/8 → Conj39At n r := by
  intro n hn r hlo hhi
  apply (remaining_iff hn hlo.le hhi.le).mpr
  intro f hf hmon h0 h9 hnd hw
  obtain ⟨g,rfl⟩ := exists_bool hf
  obtain ⟨θ,b,c,ℓ,A,α,η,hθ,hmarg,hb,hc,hη,hm,hA,hW,hpoly⟩ :=
    rows n hn _ hf hmon h0 h9 hw
  have ha : weightedExcess θ g (5/8) < 0 := by
    rcases hmarg with he|hs
    · rw [he,zero_weight,excess]
      have hh := (conj39At_iff_central hn (by norm_num : (0:ℝ)<5/8) (by norm_num)).mp
        (anchor n hn) _ hf hmon h0 h9 hnd
      linarith only [hh,bridge (by norm_num : (0:ℝ)<5/8) (by norm_num) g]
    · exact weighted_anchor g hmon hp hs
  have hs : excess g r < 0 := by
    refine strict_of_weighted_barrier g hθ ha ?_ r hlo hhi
    intro t ht ht' he
    have ht0 : 0 < t := by linarith
    have h1 : t < 1 := by linarith
    obtain ⟨hl,hu,_⟩ := normalized ht0 ht'.le
    exact weighted_contact_rate g ht0 h1 h0 (by linarith) he hb hc hη hm hA hW
      ((weighted_iff ht0 ht'.le θ b c ℓ A α η).mpr (hpoly _ hl hu))
  unfold excess at hs
  linarith only [hs,bridge (by linarith : 0 < r) (by linarith) g]

/-- The statement includes the complete equality clause. The profile and the upper
    band use existing certificates. The scalar cover must be provided separately. -/
theorem statement_of_cover {U : ℝ → ℝ} (hp : Profile U (5/8))
    (upper : ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 5/8 ≤ r → r ≤ 33/50 → Conj39At n r)
    (rows : Cover U) : Conj39Statement := by
  apply conj39_iff_open_middle.mpr
  intro n hn r hlo hhi
  rcases lt_or_ge r (5/8:ℝ) with hr|hr
  · exact middle_of_cover hp (fun k hk => upper k hk _ le_rfl (by norm_num)) rows n hn r hlo hr
  · exact upper n hn r hr hhi.le

end Conj39Rows

#print axioms Conj39Rows.middle_of_cover
#print axioms Conj39Rows.statement_of_cover
