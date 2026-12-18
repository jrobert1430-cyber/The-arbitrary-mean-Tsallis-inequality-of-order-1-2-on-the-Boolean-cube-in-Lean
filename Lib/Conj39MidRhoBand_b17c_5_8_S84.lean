import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S84 for b17c_5_8 (subband 0, [245/4096, 123/2048] × [133/2048, 67/1024]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S84

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub0



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-96860979) : ℚ) / 41642714202112, a0 := (15993 : ℚ) / 32392, a1 := (61720926 : ℚ) / 121951751, e0A := (108802977 : ℚ) / 222020035, e0B := 0, e1A := (81314594 : ℚ) / 159556101, e1B := (112903 : ℚ) / 262502105 } [
  ⟨(1 : ℚ) / 2, (56583245268303 : ℚ) / 70368744177664, (27539758379777 : ℚ) / 140737488355328, (50526447724479 : ℚ) / 281474976710656, (115445030632551 : ℚ) / 140737488355328, (136725442484327 : ℚ) / 140737488355328, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (226988827572299 : ℚ) / 281474976710656, (54453129175167 : ℚ) / 281474976710656, (51128177458403 : ℚ) / 281474976710656, (230315341243033 : ℚ) / 281474976710656, (236707682421289 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (227254200757369 : ℚ) / 281474976710656, (54197098164517 : ℚ) / 281474976710656, (6422038651883 : ℚ) / 35184372088832, (230075943402183 : ℚ) / 281474976710656, (210154420531563 : ℚ) / 281474976710656, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (227521374133937 : ℚ) / 281474976710656, (26968899133693 : ℚ) / 140737488355328, (25814456801731 : ℚ) / 140737488355328, (229830781786773 : ℚ) / 281474976710656, (172241567928563 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (227790394878207 : ℚ) / 281474976710656, (26837564851489 : ℚ) / 140737488355328, (25943074587103 : ℚ) / 140737488355328, (57394904669835 : ℚ) / 70368744177664, (111532641162809 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-270198013) : ℚ) / 103553000538112, a0 := (15993 : ℚ) / 32392, a1 := (61720926 : ℚ) / 121951751, e0A := (108802977 : ℚ) / 222020035, e0B := 0, e1A := (36891743 : ℚ) / 72389375, e1B := (112903 : ℚ) / 262502105 } [
  ⟨(1 : ℚ) / 2, (113781030326013 : ℚ) / 140737488355328, (53849225914955 : ℚ) / 281474976710656, (49296413079935 : ℚ) / 281474976710656, (232119091180205 : ℚ) / 281474976710656, (68366684168141 : ℚ) / 70368744177664, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (14263652724675 : ℚ) / 17592186044416, (53222859007819 : ℚ) / 281474976710656, (49896938807197 : ℚ) / 281474976710656, (115773003946033 : ℚ) / 140737488355328, (118389347623783 : ℚ) / 140737488355328, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (114242029115739 : ℚ) / 140737488355328, (52966767407725 : ℚ) / 281474976710656, (25072372936887 : ℚ) / 140737488355328, (57826771013685 : ℚ) / 70368744177664, (210257797134981 : ℚ) / 281474976710656, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (228751489839995 : ℚ) / 281474976710656, (26353681882353 : ℚ) / 140737488355328, (25198562193789 : ℚ) / 140737488355328, (115531140099271 : ℚ) / 140737488355328, (172388661801165 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (229020786657997 : ℚ) / 281474976710656, (26222272739093 : ℚ) / 140737488355328, (12663559915745 : ℚ) / 70368744177664, (57702837221257 : ℚ) / 70368744177664, (111771655011737 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.splitC1 ((267 : ℚ) / 4096) (FastCoverTree.box4Interp ((245 : ℚ) / 4096) ((123 : ℚ) / 2048) ((133 : ℚ) / 2048) ((267 : ℚ) / 4096) 0 0 false) (FastCoverTree.box4Interp ((245 : ℚ) / 4096) ((123 : ℚ) / 2048) ((267 : ℚ) / 4096) ((67 : ℚ) / 1024) 0 0 false))

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((245 : ℚ) / 4096) ((123 : ℚ) / 2048) ((133 : ℚ) / 2048) ((67 : ℚ) / 1024) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((245 : ℚ) / 4096) ((123 : ℚ) / 2048) ((133 : ℚ) / 2048) ((67 : ℚ) / 1024) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((245 : ℚ) / 4096) ((123 : ℚ) / 2048) ((133 : ℚ) / 2048) ((67 : ℚ) / 1024) fastTree_0 fastTree_0_ok

def shard_84 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (245 : ℚ) / 4096
    c₀b := (123 : ℚ) / 2048
    c₁a := (133 : ℚ) / 2048
    c₁b := (67 : ℚ) / 1024
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S84
