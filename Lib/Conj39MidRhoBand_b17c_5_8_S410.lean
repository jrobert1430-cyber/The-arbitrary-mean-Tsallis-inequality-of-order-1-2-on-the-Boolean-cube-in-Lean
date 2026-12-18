import Lib.Conj39MidRhoQuadRay
/-
  Parallel Fast Shard S410 for b17c_5_8 (subband 2, [63/1024, 1/16] × [1/16, 33/512]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S410

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub2

def bankLoFeasTree : DualFeasBankTree := DualFeasBankTree.empty
theorem bankLoFeasTree_ok : dualFeasBankTree_ok rLoQ bankLoFeasTree = true := rfl

def bankHiFeasTree : DualFeasBankTree := DualFeasBankTree.empty
theorem bankHiFeasTree_ok : dualFeasBankTree_ok rHiQ bankHiFeasTree = true := rfl

private def cov_leaf_2_qtree_3 : List MflConj39QuadRay.Tile :=
  [
  ⟨(1 : ℚ) / 8, (267910655 : ℚ) / 268435456, (67096547 : ℚ) / 67108864, (4293967711 : ℚ) / 4294967296⟩,
  ⟨(1 : ℚ) / 4, (2109397173 : ℚ) / 2147483648, (2147092891 : ℚ) / 2147483648, (1073502467 : ℚ) / 1073741824⟩,
  ⟨(1 : ℚ) / 2, (1990770623 : ℚ) / 2147483648, (4294211313 : ℚ) / 4294967296, (4294067543 : ℚ) / 4294967296⟩,
  ⟨(9 : ℚ) / 16, (1819380589 : ℚ) / 2147483648, (2147127039 : ℚ) / 2147483648, (2147082437 : ℚ) / 2147483648⟩,
  ⟨(5 : ℚ) / 8, (3455943607 : ℚ) / 4294967296, (4294280355 : ℚ) / 4294967296, (4294202767 : ℚ) / 4294967296⟩,
  ⟨(21 : ℚ) / 32, (1648953691 : ℚ) / 2147483648, (2147152709 : ℚ) / 2147483648, (1073559659 : ℚ) / 1073741824⟩,
  ⟨(11 : ℚ) / 16, (3181130045 : ℚ) / 4294967296, (2147162769 : ℚ) / 2147483648, (268391491 : ℚ) / 268435456⟩,
  ⟨(23 : ℚ) / 32, (3054006357 : ℚ) / 4294967296, (2147174595 : ℚ) / 2147483648, (4294292405 : ℚ) / 4294967296⟩,
  ⟨(47 : ℚ) / 64, (1475536833 : ℚ) / 2147483648, (4294369833 : ℚ) / 4294967296, (2147158871 : ℚ) / 2147483648⟩,
  ⟨(3 : ℚ) / 4, (1439226999 : ℚ) / 2147483648, (2147192643 : ℚ) / 2147483648, (4294335467 : ℚ) / 4294967296⟩,
  ⟨(25 : ℚ) / 32, (1381448639 : ℚ) / 2147483648, (4294411549 : ℚ) / 4294967296, (4294363951 : ℚ) / 4294967296⟩,
  ⟨(13 : ℚ) / 16, (2594779653 : ℚ) / 4294967296, (268403371 : ℚ) / 268435456, (4294410627 : ℚ) / 4294967296⟩,
  ⟨(7 : ℚ) / 8, (2305265183 : ℚ) / 4294967296, (1073635355 : ℚ) / 1073741824, (4294502199 : ℚ) / 4294967296⟩,
  ⟨(15 : ℚ) / 16, (1815663771 : ℚ) / 4294967296, (1073688213 : ℚ) / 1073741824, (2147360599 : ℚ) / 2147483648⟩,
  ⟨(1 : ℚ) / 1, (532660095 : ℚ) / 2147483648, (1 : ℚ) / 1, (2147471199 : ℚ) / 2147483648⟩]

private theorem cov_leaf_2_qok_3 :
    MflConj39QuadRay.collarOK bandBasis rBox ({ loN := 127, loD := 2048, hiN := 257, hiD := 4096 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-25798) : ℚ) / 10303, a1 := (25798 : ℚ) / 10303, e0A := ((-51681) : ℚ) / 13411, e0B := 0, e1A := (51681 : ℚ) / 13411, e1B := 0 }) ({ b := ((-284931) : ℚ) / 1639168, a0 := ((-147673) : ℚ) / 13039, a1 := ((-147673) : ℚ) / 13039, e0A := ((-256019) : ℚ) / 10549, e0B := (481246 : ℚ) / 16267, e1A := ((-256019) : ℚ) / 10549, e1B := (481246 : ℚ) / 16267 }) cov_leaf_2_qtree_3 8 1 false = true := by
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
  have hcert := MflConj39QuadRay.collar_sound bandBasis rBox ({ loN := 127, loD := 2048, hiN := 257, hiD := 4096 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-25798) : ℚ) / 10303, a1 := (25798 : ℚ) / 10303, e0A := ((-51681) : ℚ) / 13411, e0B := 0, e1A := (51681 : ℚ) / 13411, e1B := 0 }) ({ b := ((-284931) : ℚ) / 1639168, a0 := ((-147673) : ℚ) / 13039, a1 := ((-147673) : ℚ) / 13039, e0A := ((-256019) : ℚ) / 10549, e0B := (481246 : ℚ) / 16267, e1A := ((-256019) : ℚ) / 10549, e1B := (481246 : ℚ) / 16267 }) cov_leaf_2_qtree_3 8 1 false cov_leaf_2_qok_3 bandBasis_rho_lt hρ_mem (le_trans rLo_nn hrlo) hrhi hm_qc hd0 (le_trans hd_hi (by exact_mod_cast (by decide +kernel : ((1 : ℚ) / 1024) ≤ ((1 : ℚ) / 1024))))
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
  have hcert := MflConj39QuadRay.collar_sound bandBasis rBox ({ loN := 127, loD := 2048, hiN := 257, hiD := 4096 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-25798) : ℚ) / 10303, a1 := (25798 : ℚ) / 10303, e0A := ((-51681) : ℚ) / 13411, e0B := 0, e1A := (51681 : ℚ) / 13411, e1B := 0 }) ({ b := ((-284931) : ℚ) / 1639168, a0 := ((-147673) : ℚ) / 13039, a1 := ((-147673) : ℚ) / 13039, e0A := ((-256019) : ℚ) / 10549, e0B := (481246 : ℚ) / 16267, e1A := ((-256019) : ℚ) / 10549, e1B := (481246 : ℚ) / 16267 }) cov_leaf_2_qtree_3 8 1 false cov_leaf_2_qok_3 bandBasis_rho_lt hρ_mem (le_trans rLo_nn hrlo) hrhi hm_qc hd0 (le_trans hd_hi (by exact_mod_cast (by decide +kernel : ((1 : ℚ) / 2048) ≤ ((1 : ℚ) / 1024))))
  rw [hm_sub, hm_add] at hcert
  exact bellmanDualCert_of_bool hcert needStrict (by simp [hns_false])

private def cov_leaf_7_qtree_8 : List MflConj39QuadRay.Tile :=
  [
  ⟨(1 : ℚ) / 8, (267910655 : ℚ) / 268435456, (1073539027 : ℚ) / 1073741824, (2146969171 : ℚ) / 2147483648⟩,
  ⟨(1 : ℚ) / 4, (2109397173 : ℚ) / 2147483648, (1073540765 : ℚ) / 1073741824, (4293981685 : ℚ) / 4294967296⟩,
  ⟨(1 : ℚ) / 2, (1990770623 : ℚ) / 2147483648, (4294189257 : ℚ) / 4294967296, (4294040949 : ℚ) / 4294967296⟩,
  ⟨(9 : ℚ) / 16, (1819380589 : ℚ) / 2147483648, (4294233141 : ℚ) / 4294967296, (4294140991 : ℚ) / 4294967296⟩,
  ⟨(5 : ℚ) / 8, (3455943607 : ℚ) / 4294967296, (4294260105 : ℚ) / 4294967296, (1073544979 : ℚ) / 1073741824⟩,
  ⟨(21 : ℚ) / 32, (1648953691 : ℚ) / 2147483648, (4294285823 : ℚ) / 4294967296, (1073554191 : ℚ) / 1073741824⟩,
  ⟨(11 : ℚ) / 16, (3181130045 : ℚ) / 4294967296, (4294306469 : ℚ) / 4294967296, (536780333 : ℚ) / 536870912⟩,
  ⟨(23 : ℚ) / 32, (3054006357 : ℚ) / 4294967296, (2147165369 : ℚ) / 2147483648, (4294271979 : ℚ) / 4294967296⟩,
  ⟨(47 : ℚ) / 64, (1475536833 : ℚ) / 2147483648, (2147175961 : ℚ) / 2147483648, (268393625 : ℚ) / 268435456⟩,
  ⟨(3 : ℚ) / 4, (1439226999 : ℚ) / 2147483648, (2147183889 : ℚ) / 2147483648, (4294316197 : ℚ) / 4294967296⟩,
  ⟨(25 : ℚ) / 32, (1381448639 : ℚ) / 2147483648, (536799341 : ℚ) / 536870912, (4294345437 : ℚ) / 4294967296⟩,
  ⟨(13 : ℚ) / 16, (2594779653 : ℚ) / 4294967296, (4294438223 : ℚ) / 4294967296, (2147196677 : ℚ) / 2147483648⟩,
  ⟨(7 : ℚ) / 8, (2305265183 : ℚ) / 4294967296, (4294527995 : ℚ) / 4294967296, (4294487341 : ℚ) / 4294967296⟩,
  ⟨(15 : ℚ) / 16, (1815663771 : ℚ) / 4294967296, (4294744953 : ℚ) / 4294967296, (4294712105 : ℚ) / 4294967296⟩,
  ⟨(1 : ℚ) / 1, (532660095 : ℚ) / 2147483648, (1 : ℚ) / 1, (4294941423 : ℚ) / 4294967296⟩]

private theorem cov_leaf_7_qok_8 :
    MflConj39QuadRay.collarOK bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-20021) : ℚ) / 7867, a1 := (20021 : ℚ) / 7867, e0A := ((-63643) : ℚ) / 16268, e0B := 0, e1A := (63643 : ℚ) / 16268, e1B := 0 }) ({ b := ((-541539) : ℚ) / 3040000, a0 := ((-145725) : ℚ) / 12502, a1 := ((-145725) : ℚ) / 12502, e0A := ((-396403) : ℚ) / 15844, e0B := (487087 : ℚ) / 16045, e1A := ((-396403) : ℚ) / 15844, e1B := (487087 : ℚ) / 16045 }) cov_leaf_7_qtree_8 8 1 false = true := by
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
  have hcert := MflConj39QuadRay.collar_sound bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 1024) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-20021) : ℚ) / 7867, a1 := (20021 : ℚ) / 7867, e0A := ((-63643) : ℚ) / 16268, e0B := 0, e1A := (63643 : ℚ) / 16268, e1B := 0 }) ({ b := ((-541539) : ℚ) / 3040000, a0 := ((-145725) : ℚ) / 12502, a1 := ((-145725) : ℚ) / 12502, e0A := ((-396403) : ℚ) / 15844, e0B := (487087 : ℚ) / 16045, e1A := ((-396403) : ℚ) / 15844, e1B := (487087 : ℚ) / 16045 }) cov_leaf_7_qtree_8 8 1 false cov_leaf_7_qok_8 bandBasis_rho_lt hρ_mem (le_trans rLo_nn hrlo) hrhi hm_qc hd0 (le_trans hd_hi (by exact_mod_cast (by decide +kernel : ((3 : ℚ) / 4096) ≤ ((1 : ℚ) / 1024))))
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
  ⟨(1 : ℚ) / 8, (267910655 : ℚ) / 268435456, (536701597 : ℚ) / 536870912, (4293136189 : ℚ) / 4294967296⟩,
  ⟨(1 : ℚ) / 4, (2109397173 : ℚ) / 2147483648, (4293620241 : ℚ) / 4294967296, (2146600049 : ℚ) / 2147483648⟩,
  ⟨(1 : ℚ) / 2, (1990770623 : ℚ) / 2147483648, (2146824187 : ℚ) / 2147483648, (134165035 : ℚ) / 134217728⟩,
  ⟨(5 : ℚ) / 8, (3551067299 : ℚ) / 4294967296, (4293709017 : ℚ) / 4294967296, (2146718435 : ℚ) / 2147483648⟩,
  ⟨(21 : ℚ) / 32, (1648953691 : ℚ) / 2147483648, (2146876037 : ℚ) / 2147483648, (4293522145 : ℚ) / 4294967296⟩,
  ⟨(11 : ℚ) / 16, (3181130045 : ℚ) / 4294967296, (4293774245 : ℚ) / 4294967296, (4293554315 : ℚ) / 4294967296⟩,
  ⟨(23 : ℚ) / 32, (3054006357 : ℚ) / 4294967296, (1073450077 : ℚ) / 1073741824, (1073397539 : ℚ) / 1073741824⟩,
  ⟨(3 : ℚ) / 4, (2915183099 : ℚ) / 4294967296, (2146915683 : ℚ) / 2147483648, (4293630769 : ℚ) / 4294967296⟩,
  ⟨(13 : ℚ) / 16, (1340498509 : ℚ) / 2147483648, (536736381 : ℚ) / 536870912, (4293699785 : ℚ) / 4294967296⟩,
  ⟨(7 : ℚ) / 8, (2305265183 : ℚ) / 4294967296, (4294012137 : ℚ) / 4294967296, (2146919437 : ℚ) / 2147483648⟩,
  ⟨(15 : ℚ) / 16, (1815663771 : ℚ) / 4294967296, (1073561281 : ℚ) / 1073741824, (268380561 : ℚ) / 268435456⟩,
  ⟨(1 : ℚ) / 1, (532660095 : ℚ) / 2147483648, (1 : ℚ) / 1, (1073706847 : ℚ) / 1073741824⟩]

private theorem cov_leaf_9_qok_10 :
    MflConj39QuadRay.collarOK bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 512) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-17202) : ℚ) / 7867, a1 := (17202 : ℚ) / 7867, e0A := ((-761) : ℚ) / 263, e0B := 0, e1A := (761 : ℚ) / 263, e1B := 0 }) ({ b := ((-150945) : ℚ) / 2793728, a0 := ((-38873) : ℚ) / 6182, a1 := ((-38873) : ℚ) / 6182, e0A := ((-220028) : ℚ) / 15579, e0B := (105128 : ℚ) / 12899, e1A := ((-220028) : ℚ) / 15579, e1B := (105128 : ℚ) / 12899 }) cov_leaf_9_qtree_10 8 1 true = true := by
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
  have hcert := MflConj39QuadRay.collar_sound bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 512) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-17202) : ℚ) / 7867, a1 := (17202 : ℚ) / 7867, e0A := ((-761) : ℚ) / 263, e0B := 0, e1A := (761 : ℚ) / 263, e1B := 0 }) ({ b := ((-150945) : ℚ) / 2793728, a0 := ((-38873) : ℚ) / 6182, a1 := ((-38873) : ℚ) / 6182, e0A := ((-220028) : ℚ) / 15579, e0B := (105128 : ℚ) / 12899, e1A := ((-220028) : ℚ) / 15579, e1B := (105128 : ℚ) / 12899 }) cov_leaf_9_qtree_10 8 1 true cov_leaf_9_qok_10 bandBasis_rho_lt hρ_mem (le_trans rLo_nn hrlo) hrhi hm_qc hd0 (le_trans hd_hi (by exact_mod_cast (by decide +kernel : ((3 : ℚ) / 2048) ≤ ((1 : ℚ) / 512))))
  rw [hm_sub, hm_add] at hcert
  exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp)

private theorem cov_split_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((63 : ℚ) / 1024) ((1 : ℚ) / 16) ((1 : ℚ) / 16) ((33 : ℚ) / 512) := by
  exact fastCover_split_c1 cov_split_1 cov_leaf_9

def shard_410 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (63 : ℚ) / 1024
    c₀b := (1 : ℚ) / 16
    c₁a := (1 : ℚ) / 16
    c₁b := (33 : ℚ) / 512
    cov := cov_split_0 }

end MflConj39MidRhoBand_b17c_5_8_S410
