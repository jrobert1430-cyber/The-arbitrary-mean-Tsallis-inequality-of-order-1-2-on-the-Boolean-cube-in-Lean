import Lib.Conj39Rows

namespace Conj39Rows
open MflConj39 Conj39WeightedAnchor

/-- Turn the open, positive middle interval into a closed interval for both signs.
    The low endpoint comes from the small-noise theorem and the high endpoint
    from the band proof. Both carry the equality characterization. -/
theorem signed_band {U : ℝ → ℝ} (hp : Profile U (5/8))
    (anchor : ∀ n : ℕ, 1 ≤ n → Conj39At n (5/8)) (rows : Cover U)
    {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hlo : (25 / 256 : ℝ) ≤ |ρ|) (hhi : |ρ| ≤ (5 / 8 : ℝ)) : Conj39At n ρ := by
  rcases hlo.eq_or_lt with he | hl
  · exact Conj39SmallRhoExt25_256.conj39At_le_25_256 hn he.ge
  have h : Conj39At n |ρ| := by
    rcases hhi.eq_or_lt with he | hh
    · rw [he]
      exact anchor n hn
    exact middle_of_cover hp anchor rows n hn _ hl hh
  rcases le_or_gt 0 ρ with hpos | hneg
  · rwa [abs_of_nonneg hpos] at h
  · rw [abs_of_neg hneg] at h
    exact (conj39At_neg_iff n ρ).mp h

end Conj39Rows
#print axioms Conj39Rows.signed_band
