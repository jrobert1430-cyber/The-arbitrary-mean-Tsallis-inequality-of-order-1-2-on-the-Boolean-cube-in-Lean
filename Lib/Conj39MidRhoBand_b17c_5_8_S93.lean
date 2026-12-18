import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S93 for b17c_5_8 (subband 0, [1003/16384, 4013/65536] × [4179/65536, 1045/16384]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S93

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub0



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-109231877) : ℚ) / 207463047495680, a0 := (92110116 : ℚ) / 185478115, a1 := (110975551 : ℚ) / 220477125, e0A := (121753492 : ℚ) / 245890413, e0B := 0, e1A := (50851507 : ℚ) / 100742076, e1B := (11953 : ℚ) / 114684422 } [
  ⟨(1 : ℚ) / 2, (227518886481615 : ℚ) / 281474976710656, (53940219767253 : ℚ) / 281474976710656, (51626548524697 : ℚ) / 281474976710656, (229833083972601 : ℚ) / 281474976710656, (68253443251329 : ℚ) / 70368744177664, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (14239259158561 : ℚ) / 17592186044416, (53638141613749 : ℚ) / 281474976710656, (51922481939685 : ℚ) / 281474976710656, (229544020780633 : ℚ) / 281474976710656, (222471389778541 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (28497958937589 : ℚ) / 35184372088832, (3342839232347 : ℚ) / 17592186044416, (52072778341577 : ℚ) / 281474976710656, (229396440653711 : ℚ) / 281474976710656, (21146890106397 : ℚ) / 35184372088832, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (228087692314015 : ℚ) / 281474976710656, (26691492440735 : ℚ) / 140737488355328, (26086930136815 : ℚ) / 140737488355328, (229296892028973 : ℚ) / 281474976710656, (107378522906585 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-594006259) : ℚ) / 996107014373376, a0 := (92110116 : ℚ) / 185478115, a1 := (110975551 : ℚ) / 220477125, e0A := (121753492 : ℚ) / 245890413, e0B := 0, e1A := (114725873 : ℚ) / 227283952, e1B := (11953 : ℚ) / 114684422 } [
  ⟨(1 : ℚ) / 2, (57187439354245 : ℚ) / 70368744177664, (52709049269629 : ℚ) / 281474976710656, (3149717504067 : ℚ) / 17592186044416, (231063879988925 : ℚ) / 281474976710656, (136511141016569 : ℚ) / 140737488355328, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (114529572973321 : ℚ) / 140737488355328, (52406976524029 : ℚ) / 281474976710656, (3168194401061 : ℚ) / 17592186044416, (57693809448017 : ℚ) / 70368744177664, (222520911902649 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (229214741720155 : ℚ) / 281474976710656, (52254244839353 : ℚ) / 281474976710656, (6355163318041 : ℚ) / 35184372088832, (28828475757337 : ℚ) / 35184372088832, (84633398281549 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (229318812290563 : ℚ) / 281474976710656, (26075891102301 : ℚ) / 140737488355328, (12735585377521 : ℚ) / 70368744177664, (115264166017575 : ℚ) / 140737488355328, (107544334604735 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((1003 : ℚ) / 16384) ((4013 : ℚ) / 65536) ((4179 : ℚ) / 65536) ((1045 : ℚ) / 16384) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((1003 : ℚ) / 16384) ((4013 : ℚ) / 65536) ((4179 : ℚ) / 65536) ((1045 : ℚ) / 16384) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((1003 : ℚ) / 16384) ((4013 : ℚ) / 65536) ((4179 : ℚ) / 65536) ((1045 : ℚ) / 16384) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((1003 : ℚ) / 16384) ((4013 : ℚ) / 65536) ((4179 : ℚ) / 65536) ((1045 : ℚ) / 16384) fastTree_0 fastTree_0_ok

def shard_93 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (1003 : ℚ) / 16384
    c₀b := (4013 : ℚ) / 65536
    c₁a := (4179 : ℚ) / 65536
    c₁b := (1045 : ℚ) / 16384
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S93
