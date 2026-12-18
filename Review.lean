import Lib.Conj39

/- An independent spelling of the theorem with no project-defined terms in its type.
   The equality characterization applies to interior nonzero correlations. -/
namespace TsallisReview

noncomputable def entropy (p : ℝ) : ℝ :=
  2 * (Real.sqrt p + Real.sqrt (1 - p) - 1)

noncomputable def information {n : ℕ} (r : ℝ) (g : (Fin n → Bool) → Bool) : ℝ :=
  entropy ((∑ x : Fin n → Bool, if g x then (1 : ℝ) else 0) / 2 ^ n) -
    (∑ x : Fin n → Bool, entropy
      (∑ y : Fin n → Bool,
        (∏ i : Fin n, if x i = y i then (1 + r) / 2 else (1 - r) / 2) *
        (if g y then (1 : ℝ) else 0))) / 2 ^ n

def target : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, |r| ≤ 1 → ∀ g : (Fin n → Bool) → Bool,
    information r g ≤ entropy (1/2) - entropy ((1 - |r|) / 2) ∧
    (0 < |r| → |r| < 1 →
      (information r g = entropy (1/2) - entropy ((1 - |r|) / 2) ↔
        (∃ i : Fin n, g = fun x => x i) ∨ (∃ i : Fin n, g = fun x => !(x i))))

theorem statement_equiv : MflConj39.Conj39Statement ↔ target := by
  constructor
  · intro h n hn r hr g
    exact ⟨(h n hn r hr).1 g, fun h0 h1 => (h n hn r hr).2 h0 h1 hn g⟩
  · intro h n hn r hr
    exact ⟨fun g => (h n hn r hr g).1, fun h0 h1 _ g => (h n hn r hr g).2 h0 h1⟩

#print axioms statement_equiv
theorem audited : target := statement_equiv.mp conj39

end TsallisReview
#print axioms conj39
#print axioms TsallisReview.audited
