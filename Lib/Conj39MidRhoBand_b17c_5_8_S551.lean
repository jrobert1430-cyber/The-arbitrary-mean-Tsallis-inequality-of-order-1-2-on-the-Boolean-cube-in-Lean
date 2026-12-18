import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S551 for b17c_5_8 (subband 3, [4017/65536, 2009/32768] × [2087/32768, 261/4096]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S551

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub3



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-393539317) : ℚ) / 771014229229568, a0 := (45344881 : ℚ) / 91261476, a1 := (133161265 : ℚ) / 264685609, e0A := (48430841 : ℚ) / 97733400, e0B := 0, e1A := (51198010 : ℚ) / 101504737, e1B := (19808 : ℚ) / 232573771 } [
  ⟨(1 : ℚ) / 2, (231305630913471 : ℚ) / 281474976710656, (50155077017721 : ℚ) / 281474976710656, (48022696686119 : ℚ) / 281474976710656, (233438491926565 : ℚ) / 281474976710656, (68250572070007 : ℚ) / 70368744177664, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (28948479087755 : ℚ) / 35184372088832, (49879277806097 : ℚ) / 281474976710656, (24146263512519 : ℚ) / 140737488355328, (233174781535871 : ℚ) / 281474976710656, (222414297211277 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (231729693878031 : ℚ) / 281474976710656, (6217491231877 : ℚ) / 35184372088832, (12107379975545 : ℚ) / 70368744177664, (58260053845431 : ℚ) / 70368744177664, (84542165316139 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (28978069304331 : ℚ) / 35184372088832, (24241447207 : ℚ) / 137438953472, (48521636533663 : ℚ) / 281474976710656, (232949472336311 : ℚ) / 281474976710656, (26809969411399 : ℚ) / 70368744177664, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-142058155) : ℚ) / 248389413371904, a0 := (45344881 : ℚ) / 91261476, a1 := (133161265 : ℚ) / 264685609, e0A := (48430841 : ℚ) / 97733400, e0B := 0, e1A := (113322104 : ℚ) / 224671609, e1B := (19808 : ℚ) / 232573771 } [
  ⟨(1 : ℚ) / 2, (116268257630375 : ℚ) / 140737488355328, (48923895567545 : ℚ) / 281474976710656, (46791618208271 : ℚ) / 281474976710656, (234669299692483 : ℚ) / 281474976710656, (273011465250637 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (232818839345867 : ℚ) / 281474976710656, (24324052864347 : ℚ) / 140737488355328, (11765288394221 : ℚ) / 70368744177664, (234406000534183 : ℚ) / 281474976710656, (111233931752053 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (116480384221951 : ℚ) / 140737488355328, (24254371069149 : ℚ) / 140737488355328, (47198048413507 : ℚ) / 281474976710656, (234271579937703 : ℚ) / 281474976710656, (42295944095853 : ℚ) / 70368744177664, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (233055676897997 : ℚ) / 281474976710656, (24207638941203 : ℚ) / 140737488355328, (23645059421707 : ℚ) / 140737488355328, (29272613804859 : ℚ) / 35184372088832, (107420340790829 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((4017 : ℚ) / 65536) ((2009 : ℚ) / 32768) ((2087 : ℚ) / 32768) ((261 : ℚ) / 4096) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((4017 : ℚ) / 65536) ((2009 : ℚ) / 32768) ((2087 : ℚ) / 32768) ((261 : ℚ) / 4096) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((4017 : ℚ) / 65536) ((2009 : ℚ) / 32768) ((2087 : ℚ) / 32768) ((261 : ℚ) / 4096) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((4017 : ℚ) / 65536) ((2009 : ℚ) / 32768) ((2087 : ℚ) / 32768) ((261 : ℚ) / 4096) fastTree_0 fastTree_0_ok

def shard_551 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (4017 : ℚ) / 65536
    c₀b := (2009 : ℚ) / 32768
    c₁a := (2087 : ℚ) / 32768
    c₁b := (261 : ℚ) / 4096
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S551
