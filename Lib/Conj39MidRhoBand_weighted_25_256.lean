import Lib.Conj39InputChains
import Lib.Conj39InputMargins
import Lib.Conj39InputWeights
import Lib.Conj39B17cProfile
import Lib.Conj39MidRhoBand_b17c_5_8
import Lib.Conj39SignedRows

namespace MflConj39MidRhoBand_weighted_25_256
open MflConj39MidRhoEval MflConj39MidRhoBand_b17c_5_8_Base Conj39ScalarInputs

def rLoQ : ℚ := 25 / 256
def rHiQ : ℚ := 5 / 8

/-- The duplicated rational table must reduce to the identical Bellman basis. -/
theorem profile_agrees : Conj39AdaptiveMargin.U = evalUBasis bandBasis (5/8) := rfl

theorem inputs : Conj39RowAssembly.Inputs (evalUBasis bandBasis (5/8)) := by
  rw [← profile_agrees]
  exact assemble checkedChains checkedMargins checkedWeights

theorem conj39At_band {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ_lo : (rLoQ : ℝ) ≤ |ρ|) (hρ_hi : |ρ| ≤ (rHiQ : ℝ)) :
    MflConj39.Conj39At n ρ := by
  refine Conj39Rows.signed_band Conj39B17cProfile.profile ?_
    (Conj39RowAssembly.cover inputs) hn ?_ ?_
  · intro k hk
    apply MflConj39MidRhoBand_b17c_5_8.conj39At_band hk
    · norm_num [MflConj39MidRhoBand_b17c_5_8.rLoQ]
    · norm_num [MflConj39MidRhoBand_b17c_5_8.rHiQ]
  · simpa [rLoQ] using hρ_lo
  · simpa [rHiQ] using hρ_hi

end MflConj39MidRhoBand_weighted_25_256
#print axioms MflConj39MidRhoBand_weighted_25_256.inputs
#print axioms MflConj39MidRhoBand_weighted_25_256.conj39At_band
