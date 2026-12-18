import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S249 for b17c_5_8 (subband 1, [2013/32768, 4027/65536] × [4165/65536, 2083/32768]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S249

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub1



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-127427471) : ℚ) / 484212717125632, a0 := (103010275 : ℚ) / 207166119, a1 := (96485824 : ℚ) / 191922925, e0A := (126773458 : ℚ) / 255583591, e0B := 0, e1A := (108142476 : ℚ) / 214597769, e1B := (16221 : ℚ) / 223168394 } [
  ⟨(1 : ℚ) / 2, (228965953963775 : ℚ) / 281474976710656, (26249095417555 : ℚ) / 140737488355328, (50601642135217 : ℚ) / 281474976710656, (115431403744181 : ℚ) / 140737488355328, (272936815455469 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (57306225415675 : ℚ) / 70368744177664, (26122126385409 : ℚ) / 140737488355328, (50851149711473 : ℚ) / 281474976710656, (57654531382839 : ℚ) / 70368744177664, (13875407039355 : ℚ) / 17592186044416, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (229355006470155 : ℚ) / 281474976710656, (52116089109127 : ℚ) / 281474976710656, (25488794493839 : ℚ) / 140737488355328, (115246786265655 : ℚ) / 140737488355328, (42071735373539 : ℚ) / 70368744177664, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (229441980310577 : ℚ) / 281474976710656, (52030196172171 : ℚ) / 281474976710656, (12765629840629 : ℚ) / 70368744177664, (28801212201155 : ℚ) / 35184372088832, (105717262082947 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-1016821005) : ℚ) / 3267151775399936, a0 := (103010275 : ℚ) / 207166119, a1 := (96485824 : ℚ) / 191922925, e0A := (126773458 : ℚ) / 255583591, e0B := 0, e1A := (115808272 : ℚ) / 229809887, e1B := (16221 : ℚ) / 223168394 } [
  ⟨(1 : ℚ) / 2, (115098498059609 : ℚ) / 140737488355328, (25633469133793 : ℚ) / 140737488355328, (24685228265073 : ℚ) / 140737488355328, (232093798721765 : ℚ) / 281474976710656, (272944226735599 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (115206373256589 : ℚ) / 140737488355328, (6381943541927 : ℚ) / 35184372088832, (49577882021255 : ℚ) / 281474976710656, (231890564602047 : ℚ) / 281474976710656, (58651803796783 : ℚ) / 70368744177664, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (115249687467235 : ℚ) / 140737488355328, (50970368128057 : ℚ) / 281474976710656, (12415435209637 : ℚ) / 70368744177664, (115904053821155 : ℚ) / 140737488355328, (207238777957861 : ℚ) / 281474976710656, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (230586193322239 : ℚ) / 281474976710656, (50884825865391 : ℚ) / 281474976710656, (12436529099623 : ℚ) / 70368744177664, (231724972244405 : ℚ) / 281474976710656, (168365448114019 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (57668300826237 : ℚ) / 70368744177664, (50798917896885 : ℚ) / 281474976710656, (49831014822667 : ℚ) / 281474976710656, (115820574516615 : ℚ) / 140737488355328, (3308111664645 : ℚ) / 8796093022208, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((2013 : ℚ) / 32768) ((4027 : ℚ) / 65536) ((4165 : ℚ) / 65536) ((2083 : ℚ) / 32768) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((2013 : ℚ) / 32768) ((4027 : ℚ) / 65536) ((4165 : ℚ) / 65536) ((2083 : ℚ) / 32768) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((2013 : ℚ) / 32768) ((4027 : ℚ) / 65536) ((4165 : ℚ) / 65536) ((2083 : ℚ) / 32768) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((2013 : ℚ) / 32768) ((4027 : ℚ) / 65536) ((4165 : ℚ) / 65536) ((2083 : ℚ) / 32768) fastTree_0 fastTree_0_ok

def shard_249 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (2013 : ℚ) / 32768
    c₀b := (4027 : ℚ) / 65536
    c₁a := (4165 : ℚ) / 65536
    c₁b := (2083 : ℚ) / 32768
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S249
