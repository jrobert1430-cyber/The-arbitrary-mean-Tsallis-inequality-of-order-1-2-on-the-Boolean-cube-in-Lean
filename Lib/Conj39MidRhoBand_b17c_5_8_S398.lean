import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S398 for b17c_5_8 (subband 2, [2009/32768, 4019/65536] × [4173/65536, 2087/32768]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S398

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub2



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-1406489267) : ℚ) / 4456675817816064, a0 := (126697893 : ℚ) / 254966710, a1 := (109107481 : ℚ) / 216895666, e0A := (2690781 : ℚ) / 5429323, e0B := 0, e1A := (134993561 : ℚ) / 267667889, e1B := (2152 : ℚ) / 25450847 } [
  ⟨(1 : ℚ) / 2, (230091104549513 : ℚ) / 281474976710656, (25685149651013 : ℚ) / 140737488355328, (49269387893047 : ℚ) / 281474976710656, (29024056522027 : ℚ) / 35184372088832, (272986990981749 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (14398196239137 : ℚ) / 17592186044416, (12774099404713 : ℚ) / 70368744177664, (49537722802765 : ℚ) / 281474976710656, (115964996386315 : ℚ) / 140737488355328, (222318238993843 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (115255950303785 : ℚ) / 140737488355328, (50958037418793 : ℚ) / 281474976710656, (49673893450257 : ℚ) / 281474976710656, (231796144187515 : ℚ) / 281474976710656, (21111944573461 : ℚ) / 35184372088832, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (230606021019095 : ℚ) / 281474976710656, (50865264908315 : ℚ) / 281474976710656, (12441358295377 : ℚ) / 70368744177664, (115852957663613 : ℚ) / 140737488355328, (106878892484067 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-102251289) : ℚ) / 272932706189312, a0 := (126697893 : ℚ) / 254966710, a1 := (109107481 : ℚ) / 216895666, e0A := (2690781 : ℚ) / 5429323, e0B := 0, e1A := (78927488 : ℚ) / 156499087, e1B := (2152 : ℚ) / 25450847 } [
  ⟨(1 : ℚ) / 2, (57830507770755 : ℚ) / 70368744177664, (25069549818147 : ℚ) / 140737488355328, (48038281096529 : ℚ) / 281474976710656, (233423309274043 : ℚ) / 281474976710656, (272995582762573 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (231555351722131 : ℚ) / 281474976710656, (24955558316091 : ℚ) / 140737488355328, (48261288726457 : ℚ) / 281474976710656, (116602701125821 : ℚ) / 140737488355328, (117430857443819 : ℚ) / 140737488355328, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (57912266679277 : ℚ) / 70368744177664, (49819186893731 : ℚ) / 281474976710656, (3021971734299 : ℚ) / 17592186044416, (116558431288619 : ℚ) / 140737488355328, (51908873806079 : ℚ) / 70368744177664, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (57935751444907 : ℚ) / 70368744177664, (24863414680491 : ℚ) / 140737488355328, (6055302739379 : ℚ) / 35184372088832, (58256879566685 : ℚ) / 70368744177664, (168988179274351 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (115918585505489 : ℚ) / 140737488355328, (6204254913025 : ℚ) / 35184372088832, (48533919260997 : ℚ) / 281474976710656, (29117169632257 : ℚ) / 35184372088832, (107046947640445 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((2009 : ℚ) / 32768) ((4019 : ℚ) / 65536) ((4173 : ℚ) / 65536) ((2087 : ℚ) / 32768) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((2009 : ℚ) / 32768) ((4019 : ℚ) / 65536) ((4173 : ℚ) / 65536) ((2087 : ℚ) / 32768) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((2009 : ℚ) / 32768) ((4019 : ℚ) / 65536) ((4173 : ℚ) / 65536) ((2087 : ℚ) / 32768) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((2009 : ℚ) / 32768) ((4019 : ℚ) / 65536) ((4173 : ℚ) / 65536) ((2087 : ℚ) / 32768) fastTree_0 fastTree_0_ok

def shard_398 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (2009 : ℚ) / 32768
    c₀b := (4019 : ℚ) / 65536
    c₁a := (4173 : ℚ) / 65536
    c₁b := (2087 : ℚ) / 32768
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S398
