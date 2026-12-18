import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S547 for b17c_5_8 (subband 3, [2007/32768, 251/4096] × [261/4096, 1045/16384]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S547

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub3



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-83634201) : ℚ) / 157273217302528, a0 := (132974529 : ℚ) / 267703280, a1 := (125214249 : ℚ) / 248818049, e0A := (131247864 : ℚ) / 264957863, e0B := 0, e1A := (106247791 : ℚ) / 210570509, e1B := (376 : ℚ) / 4497595 } [
  ⟨(1 : ℚ) / 2, (231257481022677 : ℚ) / 281474976710656, (25100974855157 : ℚ) / 140737488355328, (47977010206463 : ℚ) / 281474976710656, (58370741640147 : ℚ) / 70368744177664, (68255480579287 : ℚ) / 70368744177664, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (231548765413823 : ℚ) / 281474976710656, (24958784853703 : ℚ) / 140737488355328, (24127480095089 : ℚ) / 140737488355328, (116605801384641 : ℚ) / 140737488355328, (27817424984579 : ℚ) / 35184372088832, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (115847608841373 : ℚ) / 140737488355328, (49773839006225 : ℚ) / 281474976710656, (24198071409385 : ℚ) / 140737488355328, (233073043502283 : ℚ) / 281474976710656, (84666301077275 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (115896578945403 : ℚ) / 140737488355328, (12419358982121 : ℚ) / 70368744177664, (48491102523551 : ℚ) / 281474976710656, (232979574065237 : ℚ) / 281474976710656, (53858803906389 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-244021149) : ℚ) / 407772369780736, a0 := (132974529 : ℚ) / 267703280, a1 := (125214249 : ℚ) / 248818049, e0A := (131247864 : ℚ) / 264957863, e0B := 0, e1A := (112739548 : ℚ) / 223436591, e1B := (376 : ℚ) / 4497595 } [
  ⟨(1 : ℚ) / 2, (29061039502661 : ℚ) / 35184372088832, (48970790729427 : ℚ) / 281474976710656, (46745966448497 : ℚ) / 281474976710656, (234713716309179 : ℚ) / 281474976710656, (136515736609785 : ℚ) / 140737488355328, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (116365505887645 : ℚ) / 140737488355328, (24367051856019 : ℚ) / 140737488355328, (11744227820417 : ℚ) / 70368744177664, (234488487991641 : ℚ) / 281474976710656, (117521134066723 : ℚ) / 140737488355328, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (232828511827187 : ℚ) / 281474976710656, (24319311729941 : ℚ) / 140737488355328, (11767613273555 : ℚ) / 70368744177664, (234396883894811 : ℚ) / 281474976710656, (207919033054117 : ℚ) / 281474976710656, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (232926256405659 : ℚ) / 281474976710656, (48542674975393 : ℚ) / 281474976710656, (23582336849705 : ℚ) / 140737488355328, (234304394541775 : ℚ) / 281474976710656, (169436849996699 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (58256061981205 : ℚ) / 70368744177664, (48446252795085 : ℚ) / 281474976710656, (47259582508431 : ℚ) / 281474976710656, (117105502806227 : ℚ) / 140737488355328, (53953429308481 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((2007 : ℚ) / 32768) ((251 : ℚ) / 4096) ((261 : ℚ) / 4096) ((1045 : ℚ) / 16384) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((2007 : ℚ) / 32768) ((251 : ℚ) / 4096) ((261 : ℚ) / 4096) ((1045 : ℚ) / 16384) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((2007 : ℚ) / 32768) ((251 : ℚ) / 4096) ((261 : ℚ) / 4096) ((1045 : ℚ) / 16384) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((2007 : ℚ) / 32768) ((251 : ℚ) / 4096) ((261 : ℚ) / 4096) ((1045 : ℚ) / 16384) fastTree_0 fastTree_0_ok

def shard_547 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (2007 : ℚ) / 32768
    c₀b := (251 : ℚ) / 4096
    c₁a := (261 : ℚ) / 4096
    c₁b := (1045 : ℚ) / 16384
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S547
