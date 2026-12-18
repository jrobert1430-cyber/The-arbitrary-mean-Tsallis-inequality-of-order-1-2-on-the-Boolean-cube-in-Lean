import Lib.Conj39Statement
import Lib.Conj39MidRhoBand_weighted_25_256
import Lib.Conj39MidRhoBand_b17c_5_8

private theorem midRho_0_1 (n : ℕ) (hn : 1 ≤ n) (ρ : ℝ)
    (hlo : (25 / 256 : ℝ) ≤ |ρ|) (hhi : |ρ| ≤ (5 / 8 : ℝ)) :
    MflConj39.Conj39At n ρ := by
  apply @MflConj39MidRhoBand_weighted_25_256.conj39At_band n hn ρ
  · exact le_trans (by norm_num [MflConj39MidRhoBand_weighted_25_256.rLoQ, MflConj39MidRhoBand_weighted_25_256.rHiQ]) hlo
  · exact le_trans hhi (by norm_num [MflConj39MidRhoBand_weighted_25_256.rLoQ, MflConj39MidRhoBand_weighted_25_256.rHiQ])

private theorem midRho_1_2 (n : ℕ) (hn : 1 ≤ n) (ρ : ℝ)
    (hlo : (5 / 8 : ℝ) ≤ |ρ|) (hhi : |ρ| ≤ (33 / 50 : ℝ)) :
    MflConj39.Conj39At n ρ := by
  apply @MflConj39MidRhoBand_b17c_5_8.conj39At_band n hn ρ
  · exact le_trans (by norm_num [MflConj39MidRhoBand_b17c_5_8.rLoQ, MflConj39MidRhoBand_b17c_5_8.rHiQ]) hlo
  · exact le_trans hhi (by norm_num [MflConj39MidRhoBand_b17c_5_8.rLoQ, MflConj39MidRhoBand_b17c_5_8.rHiQ])

theorem conj39_mid_rho (n : ℕ) (hn : 1 ≤ n) (ρ : ℝ)
    (hlo : (25 / 256 : ℝ) ≤ |ρ|) (hhi : |ρ| ≤ (33 / 50 : ℝ)) :
    MflConj39.Conj39At n ρ := by
  rcases le_total |ρ| (5 / 8 : ℝ) with h | h
  · exact midRho_0_1 n hn ρ hlo h
  · exact midRho_1_2 n hn ρ h hhi
