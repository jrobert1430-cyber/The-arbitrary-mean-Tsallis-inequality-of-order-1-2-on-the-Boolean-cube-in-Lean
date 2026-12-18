import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S404 for b17c_5_8 (subband 2, [4027/65536, 1007/16384] × [1041/16384, 2083/32768]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S404

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub2



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-594655647) : ℚ) / 2236104375795712, a0 := (10159091 : ℚ) / 20430785, a1 := (52904146 : ℚ) / 105235343, e0A := (82940794 : ℚ) / 167200863, e0B := 0, e1A := (124594267 : ℚ) / 247263888, e1B := (16764 : ℚ) / 229395269 } [
  ⟨(1 : ℚ) / 2, (115102035995463 : ℚ) / 140737488355328, (25630011182579 : ℚ) / 140737488355328, (24688613663073 : ℚ) / 140737488355328, (3626362203093 : ℚ) / 4398046511104, (34117669487045 : ℚ) / 35184372088832, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (230456688227183 : ℚ) / 281474976710656, (25506181497881 : ℚ) / 140737488355328, (49620377553863 : ℚ) / 281474976710656, (115924400271637 : ℚ) / 140737488355328, (222047104012185 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (115291800358327 : ℚ) / 140737488355328, (50887382912763 : ℚ) / 281474976710656, (49743591892773 : ℚ) / 281474976710656, (231727462125919 : ℚ) / 281474976710656, (168384029874195 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (115334218149417 : ℚ) / 140737488355328, (25401814564145 : ℚ) / 140737488355328, (49826354735947 : ℚ) / 281474976710656, (1809732457783 : ℚ) / 2199023255552, (105932409850567 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-103591759) : ℚ) / 330606433009664, a0 := (10159091 : ℚ) / 20430785, a1 := (52904146 : ℚ) / 105235343, e0A := (82940794 : ℚ) / 167200863, e0B := 0, e1A := (109412079 : ℚ) / 217134158, e1B := (16764 : ℚ) / 229395269 } [
  ⟨(1 : ℚ) / 2, (231435101798001 : ℚ) / 281474976710656, (50028774063553 : ℚ) / 281474976710656, (24073025635051 : ℚ) / 140737488355328, (233318155431651 : ℚ) / 281474976710656, (136474550209713 : ℚ) / 140737488355328, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (28955697649283 : ℚ) / 35184372088832, (24911304860773 : ℚ) / 140737488355328, (12087045914457 : ℚ) / 70368744177664, (58280041539349 : ℚ) / 70368744177664, (234639319905377 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (231730087567835 : ℚ) / 281474976710656, (12434885619437 : ℚ) / 70368744177664, (48429901353799 : ℚ) / 281474976710656, (116519920023205 : ℚ) / 140737488355328, (207295437847081 : ℚ) / 281474976710656, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (115907387989693 : ℚ) / 140737488355328, (6207015801923 : ℚ) / 35184372088832, (48512121861303 : ℚ) / 281474976710656, (232958854755505 : ℚ) / 281474976710656, (168466987402911 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (231899647968775 : ℚ) / 281474976710656, (24786179027563 : ℚ) / 140737488355328, (3037178194113 : ℚ) / 17592186044416, (116438600610469 : ℚ) / 140737488355328, (53041674053415 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((4027 : ℚ) / 65536) ((1007 : ℚ) / 16384) ((1041 : ℚ) / 16384) ((2083 : ℚ) / 32768) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((4027 : ℚ) / 65536) ((1007 : ℚ) / 16384) ((1041 : ℚ) / 16384) ((2083 : ℚ) / 32768) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((4027 : ℚ) / 65536) ((1007 : ℚ) / 16384) ((1041 : ℚ) / 16384) ((2083 : ℚ) / 32768) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((4027 : ℚ) / 65536) ((1007 : ℚ) / 16384) ((1041 : ℚ) / 16384) ((2083 : ℚ) / 32768) fastTree_0 fastTree_0_ok

def shard_404 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (4027 : ℚ) / 65536
    c₀b := (1007 : ℚ) / 16384
    c₁a := (1041 : ℚ) / 16384
    c₁b := (2083 : ℚ) / 32768
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S404
