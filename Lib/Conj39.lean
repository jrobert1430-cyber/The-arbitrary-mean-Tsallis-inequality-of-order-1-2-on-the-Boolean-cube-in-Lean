import Lib.Conj39Statement
import Lib.Conj39SmallRhoExt25_256
import Lib.Conj39MidRho
import Lib.Conj39RegimeIII
import Lib.Conj39HighRho

theorem conj39 : MflConj39.Conj39Statement := by
  intro n hn ρ hhi
  rcases le_total |ρ| (33 / 50 : ℝ) with h | h
  · rcases le_total |ρ| (25 / 256 : ℝ) with hs | hs
    · exact Conj39SmallRhoExt25_256.conj39At_le_25_256 hn hs
    · exact conj39_mid_rho n hn ρ hs h
  · rcases le_total |ρ| (9 / 10 : ℝ) with ht | ht
    · exact MflConj39RegimeIII.conj39At_regimeIII h ht
    · exact MflConj39HighRho.conj39At_highRho n hn ρ ht hhi

-- Expected dependencies: propext, Classical.choice, Quot.sound
#print axioms conj39_mid_rho
#print axioms conj39
