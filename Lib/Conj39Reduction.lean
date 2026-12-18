import Lib.Conj39SmallRhoExt25_256
import Lib.Conj39RegimeIII
import Lib.Conj39HighRho

namespace MflConj39

/-- Only positive correlations strictly between the two certified endpoints remain.
This includes the equality characterization in every dimension. -/
theorem conj39_iff_open_middle :
    Conj39Statement ↔
      ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 25 / 256 < r → r < 33 / 50 → Conj39At n r := by
  constructor
  · intro h n hn r hlo hhi
    exact h n hn r (abs_le.mpr ⟨by linarith, by linarith⟩)
  intro h n hn ρ hhi
  by_cases hs : |ρ| ≤ 25 / 256
  · exact Conj39SmallRhoExt25_256.conj39At_le_25_256 hn hs
  by_cases ht : 33 / 50 ≤ |ρ|
  · rcases le_total |ρ| (9 / 10 : ℝ) with hu | hu
    · exact MflConj39RegimeIII.conj39At_regimeIII ht hu
    · exact MflConj39HighRho.conj39At_highRho n hn ρ hu hhi
  have hm := h n hn |ρ| (lt_of_not_ge hs) (lt_of_not_ge ht)
  rcases le_or_gt 0 ρ with hp | hp
  · rwa [abs_of_nonneg hp] at hm
  · rw [abs_of_neg hp] at hm
    exact (conj39At_neg_iff n ρ).mp hm

end MflConj39
