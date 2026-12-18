import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S533 for b17c_5_8 (subband 3, [245/4096, 123/2048] × [133/2048, 67/1024]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S533

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub3



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-95777523) : ℚ) / 40781506150400, a0 := (128991143 : ℚ) / 261168618, a1 := (67790260 : ℚ) / 133983773, e0A := (48835348 : ℚ) / 99576129, e0B := 0, e1A := (36794538 : ℚ) / 72250619, e1B := (15721 : ℚ) / 41430457 } [
  ⟨(1 : ℚ) / 2, (115051265561497 : ℚ) / 140737488355328, (51310575177679 : ℚ) / 281474976710656, (23455372291415 : ℚ) / 140737488355328, (58626646211813 : ℚ) / 70368744177664, (273470347830483 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (230722554679653 : ℚ) / 281474976710656, (25359561875865 : ℚ) / 140737488355328, (47476204649617 : ℚ) / 281474976710656, (58491791150233 : ℚ) / 70368744177664, (236829319569325 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (230973334918469 : ℚ) / 281474976710656, (25238737434927 : ℚ) / 140737488355328, (23854729782659 : ℚ) / 140737488355328, (58435600414313 : ℚ) / 70368744177664, (105182323340491 : ℚ) / 140737488355328, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (115612878778921 : ℚ) / 140737488355328, (25116401233911 : ℚ) / 140737488355328, (47946965366607 : ℚ) / 281474976710656, (233512186768675 : ℚ) / 281474976710656, (172609544054993 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (115739932344317 : ℚ) / 140737488355328, (49985015722619 : ℚ) / 281474976710656, (48188872724553 : ℚ) / 281474976710656, (116638147475119 : ℚ) / 140737488355328, (56154288182911 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-612491849) : ℚ) / 231026904268800, a0 := (128991143 : ℚ) / 261168618, a1 := (67790260 : ℚ) / 133983773, e0A := (48835348 : ℚ) / 99576129, e0B := 0, e1A := (66026215 : ℚ) / 129650817, e1B := (15721 : ℚ) / 41430457 } [
  ⟨(1 : ℚ) / 2, (231331440811005 : ℚ) / 281474976710656, (12520085352465 : ℚ) / 70368744177664, (45680818639915 : ℚ) / 281474976710656, (235735418259339 : ℚ) / 281474976710656, (273488194168927 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (57988003372795 : ℚ) / 70368744177664, (49488936516075 : ℚ) / 281474976710656, (46245003203297 : ℚ) / 281474976710656, (29399716547919 : ℚ) / 35184372088832, (236909971276509 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (232203042983167 : ℚ) / 281474976710656, (49247233323957 : ℚ) / 281474976710656, (11619477070105 : ℚ) / 70368744177664, (117486739461501 : ℚ) / 140737488355328, (105241355728401 : ℚ) / 140737488355328, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (116227866630067 : ℚ) / 140737488355328, (12250615252027 : ℚ) / 70368744177664, (23357582670425 : ℚ) / 140737488355328, (234743654832739 : ℚ) / 281474976710656, (172778830802387 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (58177531875799 : ℚ) / 70368744177664, (24377262919539 : ℚ) / 140737488355328, (46956932049509 : ℚ) / 281474976710656, (117254012553539 : ℚ) / 140737488355328, (3518317713667 : ℚ) / 8796093022208, (12243643315297 : ℚ) / 35184372088832⟩]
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

def shard_533 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (245 : ℚ) / 4096
    c₀b := (123 : ℚ) / 2048
    c₁a := (133 : ℚ) / 2048
    c₁b := (67 : ℚ) / 1024
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S533
