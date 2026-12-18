import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S379 for b17c_5_8 (subband 2, [245/4096, 123/2048] × [133/2048, 67/1024]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S379

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub2



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-48446141) : ℚ) / 20562890981376, a0 := (9099853 : ℚ) / 18426834, a1 := (132362868 : ℚ) / 261580741, e0A := (91369838 : ℚ) / 186387981, e0B := 0, e1A := (125418484 : ℚ) / 246172307, e1B := (69635 : ℚ) / 167233084 } [
  ⟨(1 : ℚ) / 2, (57207517662569 : ℚ) / 70368744177664, (52582016736473 : ℚ) / 281474976710656, (48101582252357 : ℚ) / 281474976710656, (233314736781221 : ℚ) / 281474976710656, (136734601153981 : ℚ) / 140737488355328, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (114738990338815 : ℚ) / 140737488355328, (51963806532495 : ℚ) / 281474976710656, (48693497236637 : ℚ) / 281474976710656, (3636717740371 : ℚ) / 4398046511104, (118393158864331 : ℚ) / 140737488355328, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (114870075147655 : ℚ) / 140737488355328, (51711052203261 : ℚ) / 281474976710656, (48937826595163 : ℚ) / 281474976710656, (116257189623987 : ℚ) / 140737488355328, (52566393000683 : ℚ) / 70368744177664, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (230004103688781 : ℚ) / 281474976710656, (12863757550413 : ℚ) / 70368744177664, (12296677201341 : ℚ) / 70368744177664, (116136487058165 : ℚ) / 140737488355328, (86196398755267 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (115134944092801 : ℚ) / 140737488355328, (51195639166273 : ℚ) / 281474976710656, (1545009674709 : ℚ) / 8796093022208, (232025472180597 : ℚ) / 281474976710656, (55880163248521 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-20411561) : ℚ) / 7727897116672, a0 := (9099853 : ℚ) / 18426834, a1 := (132362868 : ℚ) / 261580741, e0A := (91369838 : ℚ) / 186387981, e0B := 0, e1A := (72040789 : ℚ) / 141402439, e1B := (69635 : ℚ) / 167233084 } [
  ⟨(1 : ℚ) / 2, (1797335920439 : ℚ) / 2199023255552, (1604743344577 : ℚ) / 8796093022208, (5858953621735 : ℚ) / 35184372088832, (234543614582355 : ℚ) / 281474976710656, (136743223069225 : ℚ) / 140737488355328, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (230707472621803 : ℚ) / 281474976710656, (25366805803179 : ℚ) / 140737488355328, (23731130675953 : ℚ) / 140737488355328, (233980558560583 : ℚ) / 281474976710656, (29607949797375 : ℚ) / 35184372088832, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (115484949234821 : ℚ) / 140737488355328, (50480795786491 : ℚ) / 281474976710656, (47706245168567 : ℚ) / 281474976710656, (233745507987129 : ℚ) / 281474976710656, (210378056590109 : ℚ) / 281474976710656, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (115617063497077 : ℚ) / 140737488355328, (12556166249291 : ℚ) / 70368744177664, (47954887658563 : ℚ) / 281474976710656, (233504484049357 : ℚ) / 281474976710656, (86276379705833 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (115750103348965 : ℚ) / 140737488355328, (49965114756229 : ℚ) / 281474976710656, (48208362035865 : ℚ) / 281474976710656, (116628614096713 : ℚ) / 140737488355328, (112019743033405 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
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

def shard_379 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (245 : ℚ) / 4096
    c₀b := (123 : ℚ) / 2048
    c₁a := (133 : ℚ) / 2048
    c₁b := (67 : ℚ) / 1024
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S379
