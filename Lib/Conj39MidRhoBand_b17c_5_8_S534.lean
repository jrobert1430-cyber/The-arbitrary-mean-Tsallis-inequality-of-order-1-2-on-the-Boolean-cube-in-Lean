import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S534 for b17c_5_8 (subband 3, [123/2048, 247/4096] × [265/4096, 133/2048]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S534

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub3



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-14141861) : ℚ) / 6204521709568, a0 := (91170231 : ℚ) / 184340339, a1 := (98887948 : ℚ) / 195696943, e0A := (129777538 : ℚ) / 264088079, e0B := 0, e1A := (86121853 : ℚ) / 169418300, e1B := (70029 : ℚ) / 226749907 } [
  ⟨(1 : ℚ) / 2, (115176499869955 : ℚ) / 140737488355328, (25536332361051 : ℚ) / 140737488355328, (5892159620369 : ℚ) / 35184372088832, (234291409346939 : ℚ) / 281474976710656, (273376632515677 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (28878845830607 : ℚ) / 35184372088832, (50421934282911 : ℚ) / 281474976710656, (47763255291639 : ℚ) / 281474976710656, (233690377327005 : ℚ) / 281474976710656, (224154373987825 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (231374117022139 : ℚ) / 281474976710656, (3130519695585 : ℚ) / 17592186044416, (48087854978287 : ℚ) / 281474976710656, (116687487022757 : ℚ) / 140737488355328, (171594347283715 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (231604741568431 : ℚ) / 281474976710656, (12465673353859 : ℚ) / 70368744177664, (48308807794601 : ℚ) / 281474976710656, (233158813188633 : ℚ) / 281474976710656, (110515753625195 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-110350475) : ℚ) / 42593336426496, a0 := (91170231 : ℚ) / 184340339, a1 := (98887948 : ℚ) / 195696943, e0A := (129777538 : ℚ) / 264088079, e0B := 0, e1A := (86121853 : ℚ) / 169418300, e1B := (70029 : ℚ) / 226749907 } [
  ⟨(1 : ℚ) / 2, (28947801426779 : ℚ) / 35184372088832, (24921101245329 : ℚ) / 140737488355328, (45907032075933 : ℚ) / 281474976710656, (235520769506583 : ℚ) / 281474976710656, (273392797995527 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (29018357255275 : ℚ) / 35184372088832, (24650728269231 : ℚ) / 140737488355328, (5803192525657 : ℚ) / 35184372088832, (117512009277289 : ℚ) / 140737488355328, (236455442575305 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (58093737693081 : ℚ) / 70368744177664, (24540436963219 : ℚ) / 140737488355328, (23319503190047 : ℚ) / 140737488355328, (58704394972699 : ℚ) / 70368744177664, (26224311834851 : ℚ) / 35184372088832, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (116302205697273 : ℚ) / 140737488355328, (48857743546869 : ℚ) / 281474976710656, (23428052455499 : ℚ) / 140737488355328, (117303234746753 : ℚ) / 140737488355328, (171744088992321 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (232835272213467 : ℚ) / 281474976710656, (24315997343587 : ℚ) / 140737488355328, (23538477695157 : ℚ) / 140737488355328, (117195254093835 : ℚ) / 140737488355328, (6922533423751 : ℚ) / 17592186044416, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((123 : ℚ) / 2048) ((247 : ℚ) / 4096) ((265 : ℚ) / 4096) ((133 : ℚ) / 2048) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((123 : ℚ) / 2048) ((247 : ℚ) / 4096) ((265 : ℚ) / 4096) ((133 : ℚ) / 2048) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((123 : ℚ) / 2048) ((247 : ℚ) / 4096) ((265 : ℚ) / 4096) ((133 : ℚ) / 2048) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((123 : ℚ) / 2048) ((247 : ℚ) / 4096) ((265 : ℚ) / 4096) ((133 : ℚ) / 2048) fastTree_0 fastTree_0_ok

def shard_534 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (123 : ℚ) / 2048
    c₀b := (247 : ℚ) / 4096
    c₁a := (265 : ℚ) / 4096
    c₁b := (133 : ℚ) / 2048
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S534
