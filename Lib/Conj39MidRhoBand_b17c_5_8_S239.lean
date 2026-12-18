import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S239 for b17c_5_8 (subband 1, [501/8192, 1003/16384] × [1045/16384, 523/8192]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S239

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub1



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-146188283) : ℚ) / 256916332740608, a0 := (97090091 : ℚ) / 195570920, a1 := (85103124 : ℚ) / 169021303, e0A := (131620217 : ℚ) / 265956754, e0B := 0, e1A := (3027997 : ℚ) / 5995803, e1B := (15120 : ℚ) / 137862017 } [
  ⟨(1 : ℚ) / 2, (228687683768143 : ℚ) / 281474976710656, (52769397882049 : ℚ) / 281474976710656, (25168322261965 : ℚ) / 140737488355328, (57780270124831 : ℚ) / 70368744177664, (273046549689687 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (229017517777771 : ℚ) / 281474976710656, (52447745472955 : ℚ) / 281474976710656, (6331387561897 : ℚ) / 35184372088832, (57703605475205 : ℚ) / 70368744177664, (222648855588955 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (229183460105333 : ℚ) / 281474976710656, (52284994814227 : ℚ) / 281474976710656, (12702756976389 : ℚ) / 70368744177664, (230657570105861 : ℚ) / 281474976710656, (84741532530237 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (114647237774419 : ℚ) / 140737488355328, (6521970640875 : ℚ) / 35184372088832, (50918673029371 : ℚ) / 281474976710656, (57637914103305 : ℚ) / 70368744177664, (107899583135939 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-404894599) : ℚ) / 625127687454720, a0 := (97090091 : ℚ) / 195570920, a1 := (85103124 : ℚ) / 169021303, e0A := (131620217 : ℚ) / 265956754, e0B := 0, e1A := (70346858 : ℚ) / 139295473, e1B := (15120 : ℚ) / 137862017 } [
  ⟨(1 : ℚ) / 2, (114959230575627 : ℚ) / 140737488355328, (6442283867739 : ℚ) / 35184372088832, (49105634753337 : ℚ) / 281474976710656, (116175887270881 : ℚ) / 140737488355328, (8532997652069 : ℚ) / 8796093022208, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (230193257725379 : ℚ) / 281474976710656, (6408823960305 : ℚ) / 35184372088832, (24683440094623 : ℚ) / 140737488355328, (116048646883689 : ℚ) / 140737488355328, (58783869779679 : ℚ) / 70368744177664, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (115151854684307 : ℚ) / 140737488355328, (25581257839547 : ℚ) / 140737488355328, (49472798949359 : ℚ) / 281474976710656, (231993653040387 : ℚ) / 281474976710656, (26005112796645 : ℚ) / 35184372088832, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (230414470517729 : ℚ) / 281474976710656, (51053854850007 : ℚ) / 281474976710656, (49579547686879 : ℚ) / 281474976710656, (231888928422821 : ℚ) / 281474976710656, (5299481952945 : ℚ) / 8796093022208, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (57631386138591 : ℚ) / 70368744177664, (12736150420763 : ℚ) / 70368744177664, (24843569464877 : ℚ) / 140737488355328, (231783100838113 : ℚ) / 281474976710656, (108080018109303 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((501 : ℚ) / 8192) ((1003 : ℚ) / 16384) ((1045 : ℚ) / 16384) ((523 : ℚ) / 8192) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((501 : ℚ) / 8192) ((1003 : ℚ) / 16384) ((1045 : ℚ) / 16384) ((523 : ℚ) / 8192) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((501 : ℚ) / 8192) ((1003 : ℚ) / 16384) ((1045 : ℚ) / 16384) ((523 : ℚ) / 8192) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((501 : ℚ) / 8192) ((1003 : ℚ) / 16384) ((1045 : ℚ) / 16384) ((523 : ℚ) / 8192) fastTree_0 fastTree_0_ok

def shard_239 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (501 : ℚ) / 8192
    c₀b := (1003 : ℚ) / 16384
    c₁a := (1045 : ℚ) / 16384
    c₁b := (523 : ℚ) / 8192
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S239
