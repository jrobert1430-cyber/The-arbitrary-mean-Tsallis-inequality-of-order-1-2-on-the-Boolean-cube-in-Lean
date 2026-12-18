import Lib.Conj39MidRhoQuadRay
/-
  Parallel Fast Shard S107 for b17c_5_8 (subband 0, [251/4096, 63/1024] × [261/4096, 131/2048]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S107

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

private def cov_leaf_0_qtree_1 : List MflConj39QuadRay.Tile :=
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

private theorem cov_leaf_0_qok_1 :
    MflConj39QuadRay.collarOK bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 512) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-17202) : ℚ) / 7867, a1 := (17202 : ℚ) / 7867, e0A := ((-761) : ℚ) / 263, e0B := 0, e1A := (761 : ℚ) / 263, e1B := 0 }) ({ b := ((-77349) : ℚ) / 1451264, a0 := ((-58679) : ℚ) / 9423, a1 := ((-58679) : ℚ) / 9423, e0A := ((-194437) : ℚ) / 14304, e0B := (96808 : ℚ) / 11711, e1A := ((-194437) : ℚ) / 14304, e1B := (96808 : ℚ) / 11711 }) cov_leaf_0_qtree_1 8 1 true = true := by
  decide +kernel

private theorem cov_leaf_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((251 : ℚ) / 4096) ((63 : ℚ) / 1024) ((261 : ℚ) / 4096) ((131 : ℚ) / 2048) := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc hc1 _ needStrict hns
  have hρ_mem := fastRatInterval_mem hrlo hrhi
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith [rLo_nn], by linarith [rHi_le1]⟩
  set m : ℝ := (c₀ + c₁) / 2
  set d : ℝ := (c₁ - c₀) / 2
  have hm_lo : (((1 : ℚ) / 16 : ℚ) : ℝ) ≤ m := by push_cast; dsimp [m]; linarith
  have hm_hi : m ≤ (((257 : ℚ) / 4096 : ℚ) : ℝ) := by push_cast; dsimp [m]; linarith
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd_hi : d ≤ (((11 : ℚ) / 8192 : ℚ) : ℝ) := by push_cast; dsimp [d]; linarith
  have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
  have hm_add : m + d = c₁ := by dsimp [m, d]; ring
  have hns_false : needStrict = false := by
    cases needStrict
    · rfl
    · obtain ⟨hc1_eq, hc0_pos, hc0_half⟩ := hns rfl
      exfalso; exact (by decide +kernel : ¬(((251 : ℚ) / 4096) + ((261 : ℚ) / 4096) ≤ 1 ∧ 1 ≤ ((63 : ℚ) / 1024) + ((131 : ℚ) / 2048) ∧ ((251 : ℚ) / 4096) < 1 / 2))
        ⟨by exact_mod_cast (by push_cast; linarith : ((((251 : ℚ) / 4096) + ((261 : ℚ) / 4096) : ℚ) : ℝ) ≤ 1),
         by exact_mod_cast (by push_cast; linarith : (1 : ℝ) ≤ ((((63 : ℚ) / 1024) + ((131 : ℚ) / 2048) : ℚ) : ℝ)),
         by exact_mod_cast (by push_cast; linarith : (((251 : ℚ) / 4096 : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ))⟩
  have hm_qc := mem_of_ratInterval_bounds ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 16) ((257 : ℚ) / 4096) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (le_trans (by exact_mod_cast (by decide +kernel : ((1 : ℚ) / 16) ≤ ((1 : ℚ) / 16))) hm_lo) (le_trans hm_hi (by exact_mod_cast (by decide +kernel : ((257 : ℚ) / 4096) ≤ ((257 : ℚ) / 4096))))
  have hcert := MflConj39QuadRay.collar_sound bandBasis rBox ({ loN := 1, loD := 16, hiN := 33, hiD := 512 }) ((1 : ℚ) / 512) rHiQ ({ b := 0, a0 := (1 : ℚ) / 2, a1 := (1 : ℚ) / 2, e0A := (1 : ℚ) / 2, e0B := 0, e1A := (1 : ℚ) / 2, e1B := 0 }) ({ b := 0, a0 := ((-17202) : ℚ) / 7867, a1 := (17202 : ℚ) / 7867, e0A := ((-761) : ℚ) / 263, e0B := 0, e1A := (761 : ℚ) / 263, e1B := 0 }) ({ b := ((-77349) : ℚ) / 1451264, a0 := ((-58679) : ℚ) / 9423, a1 := ((-58679) : ℚ) / 9423, e0A := ((-194437) : ℚ) / 14304, e0B := (96808 : ℚ) / 11711, e1A := ((-194437) : ℚ) / 14304, e1B := (96808 : ℚ) / 11711 }) cov_leaf_0_qtree_1 8 1 true cov_leaf_0_qok_1 bandBasis_rho_lt hρ_mem (le_trans rLo_nn hrlo) hrhi hm_qc hd0 (le_trans hd_hi (by exact_mod_cast (by decide +kernel : ((11 : ℚ) / 8192) ≤ ((1 : ℚ) / 512))))
  rw [hm_sub, hm_add] at hcert
  exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp)

def shard_107 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (251 : ℚ) / 4096
    c₀b := (63 : ℚ) / 1024
    c₁a := (261 : ℚ) / 4096
    c₁b := (131 : ℚ) / 2048
    cov := cov_leaf_0 }

end MflConj39MidRhoBand_b17c_5_8_S107
