import Lib.Conj39MidRhoQuadRay
/-
  Parallel Fast Shard S564 for b17c_5_8 (subband 3, [63/1024, 1/16] × [1/16, 33/512]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S564

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub3

def bankLoFeasTree : DualFeasBankTree := DualFeasBankTree.empty
theorem bankLoFeasTree_ok : dualFeasBankTree_ok rLoQ bankLoFeasTree = true := rfl

def bankHiFeasTree : DualFeasBankTree := DualFeasBankTree.empty
theorem bankHiFeasTree_ok : dualFeasBankTree_ok rHiQ bankHiFeasTree = true := rfl

private def cov_leaf_2_qtree_3 : List MflConj39QuadRay.Tile :=
  [
  ⟨(1 : ℚ) / 8, (267910655 : ℚ) / 268435456, (4294145845 : ℚ) / 4294967296, (4293930251 : ℚ) / 4294967296⟩,
  ⟨(1 : ℚ) / 4, (2109397173 : ℚ) / 2147483648, (4294152843 : ℚ) / 4294967296, (536746669 : ℚ) / 536870912⟩,
  ⟨(1 : ℚ) / 2, (1990770623 : ℚ) / 2147483648, (2147089607 : ℚ) / 2147483648, (536754065 : ℚ) / 536870912⟩,
  ⟨(5 : ℚ) / 8, (3551067299 : ℚ) / 4294967296, (1073559015 : ℚ) / 1073741824, (2147072521 : ℚ) / 2147483648⟩,
  ⟨(21 : ℚ) / 32, (1648953691 : ℚ) / 2147483648, (1073569105 : ℚ) / 1073741824, (536776035 : ℚ) / 536870912⟩,
  ⟨(11 : ℚ) / 16, (3181130045 : ℚ) / 4294967296, (4294297203 : ℚ) / 4294967296, (4294234267 : ℚ) / 4294967296⟩,
  ⟨(45 : ℚ) / 64, (1543412689 : ℚ) / 2147483648, (2147157567 : ℚ) / 2147483648, (2147128597 : ℚ) / 2147483648⟩,
  ⟨(23 : ℚ) / 32, (3020458069 : ℚ) / 4294967296, (536791053 : ℚ) / 536870912, (4294272905 : ℚ) / 4294967296⟩,
  ⟨(47 : ℚ) / 64, (1475536833 : ℚ) / 2147483648, (4294342957 : ℚ) / 4294967296, (4294289807 : ℚ) / 4294967296⟩,
  ⟨(3 : ℚ) / 4, (1439226999 : ℚ) / 2147483648, (4294358919 : ℚ) / 4294967296, (4294308087 : ℚ) / 4294967296⟩,
  ⟨(25 : ℚ) / 32, (1381448639 : ℚ) / 2147483648, (33549891 : ℚ) / 33554432, (2147168741 : ℚ) / 2147483648⟩,
  ⟨(13 : ℚ) / 16, (2594779653 : ℚ) / 4294967296, (4294429831 : ℚ) / 4294967296, (4294385641 : ℚ) / 4294967296⟩,
  ⟨(7 : ℚ) / 8, (2305265183 : ℚ) / 4294967296, (2147260099 : ℚ) / 2147483648, (4294480179 : ℚ) / 4294967296⟩,
  ⟨(15 : ℚ) / 16, (1815663771 : ℚ) / 4294967296, (4294738595 : ℚ) / 4294967296, (4294706297 : ℚ) / 4294967296⟩,
  ⟨(1 : ℚ) / 1, (532660095 : ℚ) / 2147483648, (1 : ℚ) / 1, (1073735473 : ℚ) / 1073741824⟩]

private theorem cov_leaf_2_qok_3 :
    MflConj39QuadRay.collarOK bandBasis rBox ({ loN := 127, loD := 2048, hiN := 257, hiD := 4096 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-25798) : ℚ) / 10303, a1 := (25798 : ℚ) / 10303, e0A := ((-51681) : ℚ) / 13411, e0B := 0, e1A := (51681 : ℚ) / 13411, e1B := 0 }) ({ b := ((-159737) : ℚ) / 948480, a0 := ((-183243) : ℚ) / 16003, a1 := ((-183243) : ℚ) / 16003, e0A := ((-236317) : ℚ) / 9528, e0B := (343527 : ℚ) / 11470, e1A := ((-236317) : ℚ) / 9528, e1B := (343527 : ℚ) / 11470 }) cov_leaf_2_qtree_3 8 1 false = true := by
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
  have hcert := MflConj39QuadRay.collar_sound bandBasis rBox ({ loN := 127, loD := 2048, hiN := 257, hiD := 4096 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-25798) : ℚ) / 10303, a1 := (25798 : ℚ) / 10303, e0A := ((-51681) : ℚ) / 13411, e0B := 0, e1A := (51681 : ℚ) / 13411, e1B := 0 }) ({ b := ((-159737) : ℚ) / 948480, a0 := ((-183243) : ℚ) / 16003, a1 := ((-183243) : ℚ) / 16003, e0A := ((-236317) : ℚ) / 9528, e0B := (343527 : ℚ) / 11470, e1A := ((-236317) : ℚ) / 9528, e1B := (343527 : ℚ) / 11470 }) cov_leaf_2_qtree_3 8 1 false cov_leaf_2_qok_3 bandBasis_rho_lt hρ_mem (le_trans rLo_nn hrlo) hrhi hm_qc hd0 (le_trans hd_hi (by exact_mod_cast (by decide +kernel : ((1 : ℚ) / 1024) ≤ ((1 : ℚ) / 1024))))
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
  have hcert := MflConj39QuadRay.collar_sound bandBasis rBox ({ loN := 127, loD := 2048, hiN := 257, hiD := 4096 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-25798) : ℚ) / 10303, a1 := (25798 : ℚ) / 10303, e0A := ((-51681) : ℚ) / 13411, e0B := 0, e1A := (51681 : ℚ) / 13411, e1B := 0 }) ({ b := ((-159737) : ℚ) / 948480, a0 := ((-183243) : ℚ) / 16003, a1 := ((-183243) : ℚ) / 16003, e0A := ((-236317) : ℚ) / 9528, e0B := (343527 : ℚ) / 11470, e1A := ((-236317) : ℚ) / 9528, e1B := (343527 : ℚ) / 11470 }) cov_leaf_2_qtree_3 8 1 false cov_leaf_2_qok_3 bandBasis_rho_lt hρ_mem (le_trans rLo_nn hrlo) hrhi hm_qc hd0 (le_trans hd_hi (by exact_mod_cast (by decide +kernel : ((1 : ℚ) / 2048) ≤ ((1 : ℚ) / 1024))))
  rw [hm_sub, hm_add] at hcert
  exact bellmanDualCert_of_bool hcert needStrict (by simp [hns_false])

private def cov_leaf_7_qtree_8 : List MflConj39QuadRay.Tile :=
  [
  ⟨(1 : ℚ) / 8, (267910655 : ℚ) / 268435456, (268382779 : ℚ) / 268435456, (4293902269 : ℚ) / 4294967296⟩,
  ⟨(1 : ℚ) / 4, (2109397173 : ℚ) / 2147483648, (4294131591 : ℚ) / 4294967296, (134185829 : ℚ) / 134217728⟩,
  ⟨(1 : ℚ) / 2, (1990770623 : ℚ) / 2147483648, (4294158453 : ℚ) / 4294967296, (4294007129 : ℚ) / 4294967296⟩,
  ⟨(5 : ℚ) / 8, (3551067299 : ℚ) / 4294967296, (4294216355 : ℚ) / 4294967296, (4294122331 : ℚ) / 4294967296⟩,
  ⟨(21 : ℚ) / 32, (1648953691 : ℚ) / 2147483648, (2147128733 : ℚ) / 2147483648, (4294187003 : ℚ) / 4294967296⟩,
  ⟨(11 : ℚ) / 16, (3181130045 : ℚ) / 4294967296, (4294278635 : ℚ) / 4294967296, (1073553383 : ℚ) / 1073741824⟩,
  ⟨(45 : ℚ) / 64, (1543412689 : ℚ) / 2147483648, (4294296899 : ℚ) / 4294967296, (4294236945 : ℚ) / 4294967296⟩,
  ⟨(23 : ℚ) / 32, (3020458069 : ℚ) / 4294967296, (1073577609 : ℚ) / 1073741824, (268390811 : ℚ) / 268435456⟩,
  ⟨(47 : ℚ) / 64, (1475536833 : ℚ) / 2147483648, (4294325239 : ℚ) / 4294967296, (4294270221 : ℚ) / 4294967296⟩,
  ⟨(3 : ℚ) / 4, (1439226999 : ℚ) / 2147483648, (2147170749 : ℚ) / 2147483648, (4294288869 : ℚ) / 4294967296⟩,
  ⟨(25 : ℚ) / 32, (1381448639 : ℚ) / 2147483648, (4294369131 : ℚ) / 4294967296, (4294318837 : ℚ) / 4294967296⟩,
  ⟨(13 : ℚ) / 16, (2594779653 : ℚ) / 4294967296, (134200429 : ℚ) / 134217728, (4294367947 : ℚ) / 4294967296⟩,
  ⟨(7 : ℚ) / 8, (2305265183 : ℚ) / 4294967296, (2147252887 : ℚ) / 2147483648, (4294464293 : ℚ) / 4294967296⟩,
  ⟨(15 : ℚ) / 16, (1815663771 : ℚ) / 4294967296, (2147364115 : ℚ) / 2147483648, (2147347357 : ℚ) / 2147483648⟩,
  ⟨(1 : ℚ) / 1, (532660095 : ℚ) / 2147483648, (1 : ℚ) / 1, (4294940897 : ℚ) / 4294967296⟩]

private theorem cov_leaf_7_qok_8 :
    MflConj39QuadRay.collarOK bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-20021) : ℚ) / 7867, a1 := (20021 : ℚ) / 7867, e0A := ((-63643) : ℚ) / 16268, e0B := 0, e1A := (63643 : ℚ) / 16268, e1B := 0 }) ({ b := ((-507457) : ℚ) / 2769152, a0 := ((-136589) : ℚ) / 11671, a1 := ((-136589) : ℚ) / 11671, e0A := ((-280219) : ℚ) / 10983, e0B := (360833 : ℚ) / 11828, e1A := ((-280219) : ℚ) / 10983, e1B := (360833 : ℚ) / 11828 }) cov_leaf_7_qtree_8 8 1 false = true := by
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
  have hcert := MflConj39QuadRay.collar_sound bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-20021) : ℚ) / 7867, a1 := (20021 : ℚ) / 7867, e0A := ((-63643) : ℚ) / 16268, e0B := 0, e1A := (63643 : ℚ) / 16268, e1B := 0 }) ({ b := ((-507457) : ℚ) / 2769152, a0 := ((-136589) : ℚ) / 11671, a1 := ((-136589) : ℚ) / 11671, e0A := ((-280219) : ℚ) / 10983, e0B := (360833 : ℚ) / 11828, e1A := ((-280219) : ℚ) / 10983, e1B := (360833 : ℚ) / 11828 }) cov_leaf_7_qtree_8 8 1 false cov_leaf_7_qok_8 bandBasis_rho_lt hρ_mem (le_trans rLo_nn hrlo) hrhi hm_qc hd0 (le_trans hd_hi (by exact_mod_cast (by decide +kernel : ((3 : ℚ) / 4096) ≤ ((1 : ℚ) / 1024))))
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
  ⟨(1 : ℚ) / 8, (267910655 : ℚ) / 268435456, (4293555101 : ℚ) / 4294967296, (4293068819 : ℚ) / 4294967296⟩,
  ⟨(1 : ℚ) / 4, (2109397173 : ℚ) / 2147483648, (4293562911 : ℚ) / 4294967296, (4293134221 : ℚ) / 4294967296⟩,
  ⟨(1 : ℚ) / 2, (1990770623 : ℚ) / 2147483648, (4293592347 : ℚ) / 4294967296, (2146608811 : ℚ) / 2147483648⟩,
  ⟨(5 : ℚ) / 8, (3551067299 : ℚ) / 4294967296, (4293655799 : ℚ) / 4294967296, (1073344529 : ℚ) / 1073741824⟩,
  ⟨(21 : ℚ) / 32, (1648953691 : ℚ) / 2147483648, (4293700849 : ℚ) / 4294967296, (4293466243 : ℚ) / 4294967296⟩,
  ⟨(11 : ℚ) / 16, (3181130045 : ℚ) / 4294967296, (4293724047 : ℚ) / 4294967296, (1073374911 : ℚ) / 1073741824⟩,
  ⟨(23 : ℚ) / 32, (3054006357 : ℚ) / 4294967296, (1073437829 : ℚ) / 1073741824, (4293536889 : ℚ) / 4294967296⟩,
  ⟨(3 : ℚ) / 4, (2915183099 : ℚ) / 4294967296, (1073445953 : ℚ) / 1073741824, (4293579135 : ℚ) / 4294967296⟩,
  ⟨(13 : ℚ) / 16, (1340498509 : ℚ) / 2147483648, (2146923129 : ℚ) / 2147483648, (4293651105 : ℚ) / 4294967296⟩,
  ⟨(7 : ℚ) / 8, (2305265183 : ℚ) / 4294967296, (4293972955 : ℚ) / 4294967296, (536724521 : ℚ) / 536870912⟩,
  ⟨(15 : ℚ) / 16, (1815663771 : ℚ) / 4294967296, (2147108365 : ℚ) / 2147483648, (4294057407 : ℚ) / 4294967296⟩,
  ⟨(1 : ℚ) / 1, (532660095 : ℚ) / 2147483648, (1 : ℚ) / 1, (134213267 : ℚ) / 134217728⟩]

private theorem cov_leaf_9_qok_10 :
    MflConj39QuadRay.collarOK bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 512) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-17202) : ℚ) / 7867, a1 := (17202 : ℚ) / 7867, e0A := ((-761) : ℚ) / 263, e0B := 0, e1A := (761 : ℚ) / 263, e1B := 0 }) ({ b := ((-214571) : ℚ) / 4074240, a0 := ((-18289) : ℚ) / 2844, a1 := ((-18289) : ℚ) / 2844, e0A := ((-230839) : ℚ) / 16006, e0B := (75469 : ℚ) / 9030, e1A := ((-230839) : ℚ) / 16006, e1B := (75469 : ℚ) / 9030 }) cov_leaf_9_qtree_10 8 1 true = true := by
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
  have hcert := MflConj39QuadRay.collar_sound bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 512) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-17202) : ℚ) / 7867, a1 := (17202 : ℚ) / 7867, e0A := ((-761) : ℚ) / 263, e0B := 0, e1A := (761 : ℚ) / 263, e1B := 0 }) ({ b := ((-214571) : ℚ) / 4074240, a0 := ((-18289) : ℚ) / 2844, a1 := ((-18289) : ℚ) / 2844, e0A := ((-230839) : ℚ) / 16006, e0B := (75469 : ℚ) / 9030, e1A := ((-230839) : ℚ) / 16006, e1B := (75469 : ℚ) / 9030 }) cov_leaf_9_qtree_10 8 1 true cov_leaf_9_qok_10 bandBasis_rho_lt hρ_mem (le_trans rLo_nn hrlo) hrhi hm_qc hd0 (le_trans hd_hi (by exact_mod_cast (by decide +kernel : ((3 : ℚ) / 2048) ≤ ((1 : ℚ) / 512))))
  rw [hm_sub, hm_add] at hcert
  exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp)

private theorem cov_split_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((63 : ℚ) / 1024) ((1 : ℚ) / 16) ((1 : ℚ) / 16) ((33 : ℚ) / 512) := by
  exact fastCover_split_c1 cov_split_1 cov_leaf_9

def shard_564 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (63 : ℚ) / 1024
    c₀b := (1 : ℚ) / 16
    c₁a := (1 : ℚ) / 16
    c₁b := (33 : ℚ) / 512
    cov := cov_split_0 }

end MflConj39MidRhoBand_b17c_5_8_S564
