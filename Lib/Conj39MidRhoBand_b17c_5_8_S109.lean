import Lib.Conj39MidRhoQuadRay
/-
  Parallel Fast Shard S109 for b17c_5_8 (subband 0, [63/1024, 1/16] × [1/16, 33/512]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S109

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub0

def bankLoFeasTree : DualFeasBankTree := DualFeasBankTree.empty
theorem bankLoFeasTree_ok : dualFeasBankTree_ok rLoQ bankLoFeasTree = true := rfl

def bankHiFeasTree : DualFeasBankTree := DualFeasBankTree.empty
theorem bankHiFeasTree_ok : dualFeasBankTree_ok rHiQ bankHiFeasTree = true := rfl

private def cov_leaf_2_qtree_3 : List MflConj39QuadRay.Tile :=
  [
  ⟨(1 : ℚ) / 8, (267910655 : ℚ) / 268435456, (4294213715 : ℚ) / 4294967296, (536750517 : ℚ) / 536870912⟩,
  ⟨(1 : ℚ) / 4, (2109397173 : ℚ) / 2147483648, (4294220399 : ℚ) / 4294967296, (4294045843 : ℚ) / 4294967296⟩,
  ⟨(1 : ℚ) / 2, (1990770623 : ℚ) / 2147483648, (4294245591 : ℚ) / 4294967296, (4294102859 : ℚ) / 4294967296⟩,
  ⟨(9 : ℚ) / 16, (1819380589 : ℚ) / 2147483648, (4294287789 : ℚ) / 4294967296, (4294199103 : ℚ) / 4294967296⟩,
  ⟨(5 : ℚ) / 8, (3455943607 : ℚ) / 4294967296, (2147156859 : ℚ) / 2147483648, (33548723 : ℚ) / 33554432⟩,
  ⟨(21 : ℚ) / 32, (1648953691 : ℚ) / 2147483648, (4294338449 : ℚ) / 4294967296, (4294271987 : ℚ) / 4294967296⟩,
  ⟨(43 : ℚ) / 64, (1605624275 : ℚ) / 2147483648, (4294353043 : ℚ) / 4294967296, (1073572909 : ℚ) / 1073741824⟩,
  ⟨(11 : ℚ) / 16, (3150366277 : ℚ) / 4294967296, (4294363777 : ℚ) / 4294967296, (4294304823 : ℚ) / 4294967296⟩,
  ⟨(45 : ℚ) / 64, (1543412689 : ℚ) / 2147483648, (4294375431 : ℚ) / 4294967296, (134197465 : ℚ) / 134217728⟩,
  ⟨(23 : ℚ) / 32, (3020458069 : ℚ) / 4294967296, (2147194063 : ℚ) / 2147483648, (536791741 : ℚ) / 536870912⟩,
  ⟨(3 : ℚ) / 4, (2915183099 : ℚ) / 4294967296, (2147204725 : ℚ) / 2147483648, (1073589389 : ℚ) / 1073741824⟩,
  ⟨(13 : ℚ) / 16, (1340498509 : ℚ) / 2147483648, (4294462893 : ℚ) / 4294967296, (4294415455 : ℚ) / 4294967296⟩,
  ⟨(7 : ℚ) / 8, (2305265183 : ℚ) / 4294967296, (2147285661 : ℚ) / 2147483648, (1073633049 : ℚ) / 1073741824⟩,
  ⟨(15 : ℚ) / 16, (1815663771 : ℚ) / 4294967296, (4294779949 : ℚ) / 4294967296, (268421771 : ℚ) / 268435456⟩,
  ⟨(1 : ℚ) / 1, (532660095 : ℚ) / 2147483648, (1 : ℚ) / 1, (4294942395 : ℚ) / 4294967296⟩]

private theorem cov_leaf_2_qok_3 :
    MflConj39QuadRay.collarOK bandBasis rBox ({ loN := 127, loD := 2048, hiN := 257, hiD := 4096 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-20021) : ℚ) / 7867, a1 := (20021 : ℚ) / 7867, e0A := ((-63643) : ℚ) / 16268, e0B := 0, e1A := (63643 : ℚ) / 16268, e1B := 0 }) ({ b := ((-620145) : ℚ) / 3502336, a0 := ((-170761) : ℚ) / 14617, a1 := ((-170761) : ℚ) / 14617, e0A := ((-380029) : ℚ) / 15790, e0B := (401897 : ℚ) / 13250, e1A := ((-380029) : ℚ) / 15790, e1B := (401897 : ℚ) / 13250 }) cov_leaf_2_qtree_3 8 1 false = true := by
  decide +kernel

private theorem cov_leaf_2 :
    RectDualCovered bandBasis rLoQ rHiQ ((63 : ℚ) / 1024) ((127 : ℚ) / 2048) ((1 : ℚ) / 16) ((65 : ℚ) / 1024) := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc hc1 _ needStrict hns
  have hρ_mem := fastRatInterval_mem hrlo hrhi
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith [rLo_nn], by linarith [rHi_le1]⟩
  set m : ℝ := (c₀ + c₁) / 2
  set d : ℝ := (c₁ - c₀) / 2
  have hm_lo : (((127 : ℚ) / 2048 : ℚ) : ℝ) ≤ m := by push_cast; dsimp [m]; linarith
  have hm_hi : m ≤ (((257 : ℚ) / 4096 : ℚ) : ℝ) := by push_cast; dsimp [m]; linarith
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd_hi : d ≤ (((1 : ℚ) / 1024 : ℚ) : ℝ) := by push_cast; dsimp [d]; linarith
  have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
  have hm_add : m + d = c₁ := by dsimp [m, d]; ring
  have hns_false : needStrict = false := by
    cases needStrict
    · rfl
    · obtain ⟨hc1_eq, hc0_pos, hc0_half⟩ := hns rfl
      exfalso; exact (by decide +kernel : ¬(((63 : ℚ) / 1024) + ((1 : ℚ) / 16) ≤ 1 ∧ 1 ≤ ((127 : ℚ) / 2048) + ((65 : ℚ) / 1024) ∧ ((63 : ℚ) / 1024) < 1 / 2))
        ⟨by exact_mod_cast (by push_cast; linarith : ((((63 : ℚ) / 1024) + ((1 : ℚ) / 16) : ℚ) : ℝ) ≤ 1),
         by exact_mod_cast (by push_cast; linarith : (1 : ℝ) ≤ ((((127 : ℚ) / 2048) + ((65 : ℚ) / 1024) : ℚ) : ℝ)),
         by exact_mod_cast (by push_cast; linarith : (((63 : ℚ) / 1024 : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ))⟩
  have hm_qc := mem_of_ratInterval_bounds ({ loN := 127, loD := 2048, hiN := 257, hiD := 4096 }) ((127 : ℚ) / 2048) ((257 : ℚ) / 4096) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (le_trans (by exact_mod_cast (by decide +kernel : ((127 : ℚ) / 2048) ≤ ((127 : ℚ) / 2048))) hm_lo) (le_trans hm_hi (by exact_mod_cast (by decide +kernel : ((257 : ℚ) / 4096) ≤ ((257 : ℚ) / 4096))))
  have hcert := MflConj39QuadRay.collar_sound bandBasis rBox ({ loN := 127, loD := 2048, hiN := 257, hiD := 4096 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-20021) : ℚ) / 7867, a1 := (20021 : ℚ) / 7867, e0A := ((-63643) : ℚ) / 16268, e0B := 0, e1A := (63643 : ℚ) / 16268, e1B := 0 }) ({ b := ((-620145) : ℚ) / 3502336, a0 := ((-170761) : ℚ) / 14617, a1 := ((-170761) : ℚ) / 14617, e0A := ((-380029) : ℚ) / 15790, e0B := (401897 : ℚ) / 13250, e1A := ((-380029) : ℚ) / 15790, e1B := (401897 : ℚ) / 13250 }) cov_leaf_2_qtree_3 8 1 false cov_leaf_2_qok_3 bandBasis_rho_lt hρ_mem (le_trans rLo_nn hrlo) hrhi hm_qc hd0 (le_trans hd_hi (by exact_mod_cast (by decide +kernel : ((1 : ℚ) / 1024) ≤ ((1 : ℚ) / 1024))))
  rw [hm_sub, hm_add] at hcert
  exact bellmanDualCert_of_bool hcert needStrict (by simp [hns_false])

private theorem cov_leaf_5 :
    RectDualCovered bandBasis rLoQ rHiQ ((127 : ℚ) / 2048) ((1 : ℚ) / 16) ((1 : ℚ) / 16) ((129 : ℚ) / 2048) := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc hc1 _ needStrict hns
  have hρ_mem := fastRatInterval_mem hrlo hrhi
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith [rLo_nn], by linarith [rHi_le1]⟩
  set m : ℝ := (c₀ + c₁) / 2
  set d : ℝ := (c₁ - c₀) / 2
  have hm_lo : (((255 : ℚ) / 4096 : ℚ) : ℝ) ≤ m := by push_cast; dsimp [m]; linarith
  have hm_hi : m ≤ (((257 : ℚ) / 4096 : ℚ) : ℝ) := by push_cast; dsimp [m]; linarith
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd_hi : d ≤ (((1 : ℚ) / 2048 : ℚ) : ℝ) := by push_cast; dsimp [d]; linarith
  have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
  have hm_add : m + d = c₁ := by dsimp [m, d]; ring
  have hns_false : needStrict = false := by
    cases needStrict
    · rfl
    · obtain ⟨hc1_eq, hc0_pos, hc0_half⟩ := hns rfl
      exfalso; exact (by decide +kernel : ¬(((127 : ℚ) / 2048) + ((1 : ℚ) / 16) ≤ 1 ∧ 1 ≤ ((1 : ℚ) / 16) + ((129 : ℚ) / 2048) ∧ ((127 : ℚ) / 2048) < 1 / 2))
        ⟨by exact_mod_cast (by push_cast; linarith : ((((127 : ℚ) / 2048) + ((1 : ℚ) / 16) : ℚ) : ℝ) ≤ 1),
         by exact_mod_cast (by push_cast; linarith : (1 : ℝ) ≤ ((((1 : ℚ) / 16) + ((129 : ℚ) / 2048) : ℚ) : ℝ)),
         by exact_mod_cast (by push_cast; linarith : (((127 : ℚ) / 2048 : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ))⟩
  have hm_qc := mem_of_ratInterval_bounds ({ loN := 127, loD := 2048, hiN := 257, hiD := 4096 }) ((255 : ℚ) / 4096) ((257 : ℚ) / 4096) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (le_trans (by exact_mod_cast (by decide +kernel : ((255 : ℚ) / 4096) ≤ ((255 : ℚ) / 4096))) hm_lo) (le_trans hm_hi (by exact_mod_cast (by decide +kernel : ((257 : ℚ) / 4096) ≤ ((257 : ℚ) / 4096))))
  have hcert := MflConj39QuadRay.collar_sound bandBasis rBox ({ loN := 127, loD := 2048, hiN := 257, hiD := 4096 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-20021) : ℚ) / 7867, a1 := (20021 : ℚ) / 7867, e0A := ((-63643) : ℚ) / 16268, e0B := 0, e1A := (63643 : ℚ) / 16268, e1B := 0 }) ({ b := ((-620145) : ℚ) / 3502336, a0 := ((-170761) : ℚ) / 14617, a1 := ((-170761) : ℚ) / 14617, e0A := ((-380029) : ℚ) / 15790, e0B := (401897 : ℚ) / 13250, e1A := ((-380029) : ℚ) / 15790, e1B := (401897 : ℚ) / 13250 }) cov_leaf_2_qtree_3 8 1 false cov_leaf_2_qok_3 bandBasis_rho_lt hρ_mem (le_trans rLo_nn hrlo) hrhi hm_qc hd0 (le_trans hd_hi (by exact_mod_cast (by decide +kernel : ((1 : ℚ) / 2048) ≤ ((1 : ℚ) / 1024))))
  rw [hm_sub, hm_add] at hcert
  exact bellmanDualCert_of_bool hcert needStrict (by simp [hns_false])

private def cov_leaf_7_qtree_8 : List MflConj39QuadRay.Tile :=
  [
  ⟨(1 : ℚ) / 8, (267910655 : ℚ) / 268435456, (4294217359 : ℚ) / 4294967296, (1073501945 : ℚ) / 1073741824⟩,
  ⟨(1 : ℚ) / 4, (2109397173 : ℚ) / 2147483648, (536777987 : ℚ) / 536870912, (1073512335 : ℚ) / 1073741824⟩,
  ⟨(1 : ℚ) / 2, (1990770623 : ℚ) / 2147483648, (4294248533 : ℚ) / 4294967296, (4294105801 : ℚ) / 4294967296⟩,
  ⟨(9 : ℚ) / 16, (1819380589 : ℚ) / 2147483648, (2147144901 : ℚ) / 2147483648, (1073550279 : ℚ) / 1073741824⟩,
  ⟨(5 : ℚ) / 8, (3455943607 : ℚ) / 4294967296, (536789395 : ℚ) / 536870912, (2147118993 : ℚ) / 2147483648⟩,
  ⟨(21 : ℚ) / 32, (1648953691 : ℚ) / 2147483648, (2147169673 : ℚ) / 2147483648, (1073568221 : ℚ) / 1073741824⟩,
  ⟨(11 : ℚ) / 16, (3181130045 : ℚ) / 4294967296, (4294358761 : ℚ) / 4294967296, (4294297355 : ℚ) / 4294967296⟩,
  ⟨(45 : ℚ) / 64, (1543412689 : ℚ) / 2147483648, (4294375513 : ℚ) / 4294967296, (2147159481 : ℚ) / 2147483648⟩,
  ⟨(23 : ℚ) / 32, (3020458069 : ℚ) / 4294967296, (4294387929 : ℚ) / 4294967296, (4294333731 : ℚ) / 4294967296⟩,
  ⟨(3 : ℚ) / 4, (2915183099 : ℚ) / 4294967296, (4294408783 : ℚ) / 4294967296, (4294356889 : ℚ) / 4294967296⟩,
  ⟨(25 : ℚ) / 32, (1381448639 : ℚ) / 2147483648, (2147220881 : ℚ) / 2147483648, (1073598581 : ℚ) / 1073741824⟩,
  ⟨(13 : ℚ) / 16, (2594779653 : ℚ) / 4294967296, (2147241333 : ℚ) / 2147483648, (1073609871 : ℚ) / 1073741824⟩,
  ⟨(7 : ℚ) / 8, (2305265183 : ℚ) / 4294967296, (4294567089 : ℚ) / 4294967296, (4294527963 : ℚ) / 4294967296⟩,
  ⟨(15 : ℚ) / 16, (1815663771 : ℚ) / 4294967296, (4294771121 : ℚ) / 4294967296, (1073684877 : ℚ) / 1073741824⟩,
  ⟨(1 : ℚ) / 1, (532660095 : ℚ) / 2147483648, (1 : ℚ) / 1, (4294942395 : ℚ) / 4294967296⟩]

private theorem cov_leaf_7_qok_8 :
    MflConj39QuadRay.collarOK bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-20021) : ℚ) / 7867, a1 := (20021 : ℚ) / 7867, e0A := ((-63643) : ℚ) / 16268, e0B := 0, e1A := (63643 : ℚ) / 16268, e1B := 0 }) ({ b := ((-591027) : ℚ) / 3126016, a0 := ((-133687) : ℚ) / 11708, a1 := ((-133687) : ℚ) / 11708, e0A := ((-217093) : ℚ) / 9044, e0B := (417161 : ℚ) / 14063, e1A := ((-217093) : ℚ) / 9044, e1B := (417161 : ℚ) / 14063 }) cov_leaf_7_qtree_8 8 1 false = true := by
  decide +kernel

private theorem cov_leaf_7 :
    RectDualCovered bandBasis rLoQ rHiQ ((127 : ℚ) / 2048) ((1 : ℚ) / 16) ((129 : ℚ) / 2048) ((65 : ℚ) / 1024) := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc hc1 _ needStrict hns
  have hρ_mem := fastRatInterval_mem hrlo hrhi
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith [rLo_nn], by linarith [rHi_le1]⟩
  set m : ℝ := (c₀ + c₁) / 2
  set d : ℝ := (c₁ - c₀) / 2
  have hm_lo : (((1 : ℚ) / 16 : ℚ) : ℝ) ≤ m := by push_cast; dsimp [m]; linarith
  have hm_hi : m ≤ (((129 : ℚ) / 2048 : ℚ) : ℝ) := by push_cast; dsimp [m]; linarith
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd_hi : d ≤ (((3 : ℚ) / 4096 : ℚ) : ℝ) := by push_cast; dsimp [d]; linarith
  have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
  have hm_add : m + d = c₁ := by dsimp [m, d]; ring
  have hns_false : needStrict = false := by
    cases needStrict
    · rfl
    · obtain ⟨hc1_eq, hc0_pos, hc0_half⟩ := hns rfl
      exfalso; exact (by decide +kernel : ¬(((127 : ℚ) / 2048) + ((129 : ℚ) / 2048) ≤ 1 ∧ 1 ≤ ((1 : ℚ) / 16) + ((65 : ℚ) / 1024) ∧ ((127 : ℚ) / 2048) < 1 / 2))
        ⟨by exact_mod_cast (by push_cast; linarith : ((((127 : ℚ) / 2048) + ((129 : ℚ) / 2048) : ℚ) : ℝ) ≤ 1),
         by exact_mod_cast (by push_cast; linarith : (1 : ℝ) ≤ ((((1 : ℚ) / 16) + ((65 : ℚ) / 1024) : ℚ) : ℝ)),
         by exact_mod_cast (by push_cast; linarith : (((127 : ℚ) / 2048 : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ))⟩
  have hm_qc := mem_of_ratInterval_bounds ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 16) ((129 : ℚ) / 2048) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (le_trans (by exact_mod_cast (by decide +kernel : ((1 : ℚ) / 16) ≤ ((1 : ℚ) / 16))) hm_lo) (le_trans hm_hi (by exact_mod_cast (by decide +kernel : ((129 : ℚ) / 2048) ≤ ((129 : ℚ) / 2048))))
  have hcert := MflConj39QuadRay.collar_sound bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-20021) : ℚ) / 7867, a1 := (20021 : ℚ) / 7867, e0A := ((-63643) : ℚ) / 16268, e0B := 0, e1A := (63643 : ℚ) / 16268, e1B := 0 }) ({ b := ((-591027) : ℚ) / 3126016, a0 := ((-133687) : ℚ) / 11708, a1 := ((-133687) : ℚ) / 11708, e0A := ((-217093) : ℚ) / 9044, e0B := (417161 : ℚ) / 14063, e1A := ((-217093) : ℚ) / 9044, e1B := (417161 : ℚ) / 14063 }) cov_leaf_7_qtree_8 8 1 false cov_leaf_7_qok_8 bandBasis_rho_lt hρ_mem (le_trans rLo_nn hrlo) hrhi hm_qc hd0 (le_trans hd_hi (by exact_mod_cast (by decide +kernel : ((3 : ℚ) / 4096) ≤ ((1 : ℚ) / 1024))))
  rw [hm_sub, hm_add] at hcert
  exact bellmanDualCert_of_bool hcert needStrict (by simp [hns_false])

private theorem cov_split_4 :
    RectDualCovered bandBasis rLoQ rHiQ ((127 : ℚ) / 2048) ((1 : ℚ) / 16) ((1 : ℚ) / 16) ((65 : ℚ) / 1024) := by
  exact fastCover_split_c1 cov_leaf_5 cov_leaf_7

private theorem cov_split_1 :
    RectDualCovered bandBasis rLoQ rHiQ ((63 : ℚ) / 1024) ((1 : ℚ) / 16) ((1 : ℚ) / 16) ((65 : ℚ) / 1024) := by
  exact fastCover_split_c0 cov_leaf_2 cov_split_4

private def cov_leaf_9_qtree_10 : List MflConj39QuadRay.Tile :=
  [
  ⟨(1 : ℚ) / 8, (267910655 : ℚ) / 268435456, (1073427181 : ℚ) / 1073741824, (4293250059 : ℚ) / 4294967296⟩,
  ⟨(1 : ℚ) / 4, (2109397173 : ℚ) / 2147483648, (4293716011 : ℚ) / 4294967296, (1073327917 : ℚ) / 1073741824⟩,
  ⟨(1 : ℚ) / 2, (1990770623 : ℚ) / 2147483648, (4293743473 : ℚ) / 4294967296, (4293390029 : ℚ) / 4294967296⟩,
  ⟨(9 : ℚ) / 16, (1819380589 : ℚ) / 2147483648, (4293789475 : ℚ) / 4294967296, (4293527561 : ℚ) / 4294967296⟩,
  ⟨(5 : ℚ) / 8, (3455943607 : ℚ) / 4294967296, (1073454435 : ℚ) / 1073741824, (4293576569 : ℚ) / 4294967296⟩,
  ⟨(21 : ℚ) / 32, (1648953691 : ℚ) / 2147483648, (1073461175 : ℚ) / 1073741824, (4293623417 : ℚ) / 4294967296⟩,
  ⟨(11 : ℚ) / 16, (3181130045 : ℚ) / 4294967296, (2146933171 : ℚ) / 2147483648, (2146827341 : ℚ) / 2147483648⟩,
  ⟨(23 : ℚ) / 32, (3054006357 : ℚ) / 4294967296, (536736473 : ℚ) / 536870912, (2146844767 : ℚ) / 2147483648⟩,
  ⟨(3 : ℚ) / 4, (2915183099 : ℚ) / 4294967296, (4293922101 : ℚ) / 4294967296, (4293729047 : ℚ) / 4294967296⟩,
  ⟨(13 : ℚ) / 16, (1340498509 : ℚ) / 2147483648, (536747545 : ℚ) / 536870912, (4293796289 : ℚ) / 4294967296⟩,
  ⟨(7 : ℚ) / 8, (2305265183 : ℚ) / 4294967296, (2147049281 : ℚ) / 2147483648, (2146965907 : ℚ) / 2147483648⟩,
  ⟨(15 : ℚ) / 16, (1815663771 : ℚ) / 4294967296, (4294325993 : ℚ) / 4294967296, (1073543929 : ℚ) / 1073741824⟩,
  ⟨(1 : ℚ) / 1, (532660095 : ℚ) / 2147483648, (1 : ℚ) / 1, (2147416323 : ℚ) / 2147483648⟩]

private theorem cov_leaf_9_qok_10 :
    MflConj39QuadRay.collarOK bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 512) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-17202) : ℚ) / 7867, a1 := (17202 : ℚ) / 7867, e0A := ((-761) : ℚ) / 263, e0B := 0, e1A := (761 : ℚ) / 263, e1B := 0 }) ({ b := ((-77349) : ℚ) / 1451264, a0 := ((-58679) : ℚ) / 9423, a1 := ((-58679) : ℚ) / 9423, e0A := ((-194437) : ℚ) / 14304, e0B := (96808 : ℚ) / 11711, e1A := ((-194437) : ℚ) / 14304, e1B := (96808 : ℚ) / 11711 }) cov_leaf_9_qtree_10 8 1 true = true := by
  decide +kernel

private theorem cov_leaf_9 :
    RectDualCovered bandBasis rLoQ rHiQ ((63 : ℚ) / 1024) ((1 : ℚ) / 16) ((65 : ℚ) / 1024) ((33 : ℚ) / 512) := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc hc1 _ needStrict hns
  have hρ_mem := fastRatInterval_mem hrlo hrhi
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith [rLo_nn], by linarith [rHi_le1]⟩
  set m : ℝ := (c₀ + c₁) / 2
  set d : ℝ := (c₁ - c₀) / 2
  have hm_lo : (((1 : ℚ) / 16 : ℚ) : ℝ) ≤ m := by push_cast; dsimp [m]; linarith
  have hm_hi : m ≤ (((65 : ℚ) / 1024 : ℚ) : ℝ) := by push_cast; dsimp [m]; linarith
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd_hi : d ≤ (((3 : ℚ) / 2048 : ℚ) : ℝ) := by push_cast; dsimp [d]; linarith
  have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
  have hm_add : m + d = c₁ := by dsimp [m, d]; ring
  have hns_false : needStrict = false := by
    cases needStrict
    · rfl
    · obtain ⟨hc1_eq, hc0_pos, hc0_half⟩ := hns rfl
      exfalso; exact (by decide +kernel : ¬(((63 : ℚ) / 1024) + ((65 : ℚ) / 1024) ≤ 1 ∧ 1 ≤ ((1 : ℚ) / 16) + ((33 : ℚ) / 512) ∧ ((63 : ℚ) / 1024) < 1 / 2))
        ⟨by exact_mod_cast (by push_cast; linarith : ((((63 : ℚ) / 1024) + ((65 : ℚ) / 1024) : ℚ) : ℝ) ≤ 1),
         by exact_mod_cast (by push_cast; linarith : (1 : ℝ) ≤ ((((1 : ℚ) / 16) + ((33 : ℚ) / 512) : ℚ) : ℝ)),
         by exact_mod_cast (by push_cast; linarith : (((63 : ℚ) / 1024 : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ))⟩
  have hm_qc := mem_of_ratInterval_bounds ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 16) ((65 : ℚ) / 1024) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (le_trans (by exact_mod_cast (by decide +kernel : ((1 : ℚ) / 16) ≤ ((1 : ℚ) / 16))) hm_lo) (le_trans hm_hi (by exact_mod_cast (by decide +kernel : ((65 : ℚ) / 1024) ≤ ((65 : ℚ) / 1024))))
  have hcert := MflConj39QuadRay.collar_sound bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 512) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-17202) : ℚ) / 7867, a1 := (17202 : ℚ) / 7867, e0A := ((-761) : ℚ) / 263, e0B := 0, e1A := (761 : ℚ) / 263, e1B := 0 }) ({ b := ((-77349) : ℚ) / 1451264, a0 := ((-58679) : ℚ) / 9423, a1 := ((-58679) : ℚ) / 9423, e0A := ((-194437) : ℚ) / 14304, e0B := (96808 : ℚ) / 11711, e1A := ((-194437) : ℚ) / 14304, e1B := (96808 : ℚ) / 11711 }) cov_leaf_9_qtree_10 8 1 true cov_leaf_9_qok_10 bandBasis_rho_lt hρ_mem (le_trans rLo_nn hrlo) hrhi hm_qc hd0 (le_trans hd_hi (by exact_mod_cast (by decide +kernel : ((3 : ℚ) / 2048) ≤ ((1 : ℚ) / 512))))
  rw [hm_sub, hm_add] at hcert
  exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp)

private theorem cov_split_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((63 : ℚ) / 1024) ((1 : ℚ) / 16) ((1 : ℚ) / 16) ((33 : ℚ) / 512) := by
  exact fastCover_split_c1 cov_split_1 cov_leaf_9

def shard_109 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (63 : ℚ) / 1024
    c₀b := (1 : ℚ) / 16
    c₁a := (1 : ℚ) / 16
    c₁b := (33 : ℚ) / 512
    cov := cov_split_0 }

end MflConj39MidRhoBand_b17c_5_8_S109
