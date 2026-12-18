import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S553 for b17c_5_8 (subband 3, [4019/65536, 1005/16384] × [1043/16384, 2087/32768]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S553

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub3



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-1362785075) : ℚ) / 4286391101947904, a0 := (104624441 : ℚ) / 210528286, a1 := (35960987 : ℚ) / 71492990, e0A := (93816241 : ℚ) / 189278448, e0B := 0, e1A := (128454387 : ℚ) / 254727248, e1B := (21839 : ℚ) / 263341963 } [
  ⟨(1 : ℚ) / 2, (231335469025931 : ℚ) / 281474976710656, (50126003476079 : ℚ) / 281474976710656, (24025529732959 : ℚ) / 140737488355328, (233410855911449 : ℚ) / 281474976710656, (272990081553965 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (231613837281349 : ℚ) / 281474976710656, (49853769463241 : ℚ) / 281474976710656, (48317570975625 : ℚ) / 281474976710656, (233150215488833 : ℚ) / 281474976710656, (222330760245489 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (231753761244321 : ℚ) / 281474976710656, (49716241633703 : ℚ) / 281474976710656, (12113213028965 : ℚ) / 70368744177664, (14563578170659 : ℚ) / 17592186044416, (168910374842599 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (231847322560879 : ℚ) / 281474976710656, (49624023391799 : ℚ) / 281474976710656, (48543807507053 : ℚ) / 281474976710656, (232927600931333 : ℚ) / 281474976710656, (53445655473437 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-19311743) : ℚ) / 51318399959040, a0 := (104624441 : ℚ) / 210528286, a1 := (35960987 : ℚ) / 71492990, e0A := (93816241 : ℚ) / 189278448, e0B := 0, e1A := (92157983 : ℚ) / 182750992, e1B := (21839 : ℚ) / 263341963 } [
  ⟨(1 : ℚ) / 2, (232566382343651 : ℚ) / 281474976710656, (48894809113851 : ℚ) / 281474976710656, (46819959641265 : ℚ) / 281474976710656, (58660424752687 : ℚ) / 70368744177664, (272999025746793 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (232798316871513 : ℚ) / 281474976710656, (48668217199543 : ℚ) / 281474976710656, (47041436841307 : ℚ) / 281474976710656, (234425322403583 : ℚ) / 281474976710656, (14679648940377 : ℚ) / 17592186044416, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (232891475909363 : ℚ) / 281474976710656, (24288421351799 : ℚ) / 140737488355328, (47131095936315 : ℚ) / 281474976710656, (58584345182669 : ℚ) / 70368744177664, (25956447546443 : ℚ) / 35184372088832, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (116492429079609 : ℚ) / 140737488355328, (48485039655305 : ℚ) / 281474976710656, (47221377486235 : ℚ) / 281474976710656, (29281078233619 : ℚ) / 35184372088832, (169006460846895 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (233078465728951 : ℚ) / 281474976710656, (48392803271669 : ℚ) / 281474976710656, (23656144872435 : ℚ) / 140737488355328, (117079522618135 : ℚ) / 140737488355328, (107065363564911 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((4019 : ℚ) / 65536) ((1005 : ℚ) / 16384) ((1043 : ℚ) / 16384) ((2087 : ℚ) / 32768) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((4019 : ℚ) / 65536) ((1005 : ℚ) / 16384) ((1043 : ℚ) / 16384) ((2087 : ℚ) / 32768) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((4019 : ℚ) / 65536) ((1005 : ℚ) / 16384) ((1043 : ℚ) / 16384) ((2087 : ℚ) / 32768) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((4019 : ℚ) / 65536) ((1005 : ℚ) / 16384) ((1043 : ℚ) / 16384) ((2087 : ℚ) / 32768) fastTree_0 fastTree_0_ok

def shard_553 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (4019 : ℚ) / 65536
    c₀b := (1005 : ℚ) / 16384
    c₁a := (1043 : ℚ) / 16384
    c₁b := (2087 : ℚ) / 32768
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S553
