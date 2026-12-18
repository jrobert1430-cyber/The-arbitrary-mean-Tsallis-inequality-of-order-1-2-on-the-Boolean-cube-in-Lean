import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S231 for b17c_5_8 (subband 1, [245/4096, 123/2048] × [133/2048, 67/1024]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S231

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub1



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-56714513) : ℚ) / 24285105094656, a0 := (125151553 : ℚ) / 253432994, a1 := (64133086 : ℚ) / 126738291, e0A := (47950269 : ℚ) / 97798144, e0B := 0, e1A := (39255384 : ℚ) / 77062019, e1B := (101779 : ℚ) / 257637630 } [
  ⟨(1 : ℚ) / 2, (227612719510793 : ℚ) / 281474976710656, (53801207276247 : ℚ) / 281474976710656, (49342172980137 : ℚ) / 281474976710656, (232075716169389 : ℚ) / 281474976710656, (136724300338377 : ℚ) / 140737488355328, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (228242406353407 : ℚ) / 281474976710656, (26599909086769 : ℚ) / 140737488355328, (6239897461771 : ℚ) / 35184372088832, (231524622682507 : ℚ) / 281474976710656, (236726028650359 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (228497094884635 : ℚ) / 281474976710656, (26477079290677 : ℚ) / 140737488355328, (50156981335649 : ℚ) / 281474976710656, (231295250126613 : ℚ) / 281474976710656, (210208620106671 : ℚ) / 281474976710656, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (228753450765935 : ℚ) / 281474976710656, (52705455864817 : ℚ) / 281474976710656, (25199492870935 : ℚ) / 140737488355328, (115530234588875 : ℚ) / 140737488355328, (86187901235357 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (229011516332285 : ℚ) / 281474976710656, (52453619822245 : ℚ) / 281474976710656, (50645338362255 : ℚ) / 281474976710656, (230820062005627 : ℚ) / 281474976710656, (111899024055535 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-68286199) : ℚ) / 25973536849920, a0 := (125151553 : ℚ) / 253432994, a1 := (64133086 : ℚ) / 126738291, e0A := (47950269 : ℚ) / 97798144, e0B := 0, e1A := (61049089 : ℚ) / 119845291, e1B := (101779 : ℚ) / 257637630 } [
  ⟨(1 : ℚ) / 2, (57210449626713 : ℚ) / 70368744177664, (26285453264325 : ℚ) / 140737488355328, (48112149336147 : ℚ) / 281474976710656, (233304726213857 : ℚ) / 281474976710656, (68366233885075 : ℚ) / 70368744177664, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (28684000899349 : ℚ) / 35184372088832, (51969547812221 : ℚ) / 281474976710656, (48687963119149 : ℚ) / 281474976710656, (116377627188643 : ℚ) / 140737488355328, (118399833936447 : ℚ) / 140737488355328, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (114863465437389 : ℚ) / 140737488355328, (25861916684249 : ℚ) / 140737488355328, (48925438734715 : ℚ) / 281474976710656, (232526356421505 : ℚ) / 281474976710656, (26289536220603 : ℚ) / 35184372088832, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (229983538333981 : ℚ) / 281474976710656, (25737516961477 : ℚ) / 140737488355328, (24583606061599 : ℚ) / 140737488355328, (116145969175407 : ℚ) / 140737488355328, (172529981942311 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (230241872900733 : ℚ) / 281474976710656, (51223056624837 : ℚ) / 281474976710656, (49413435104099 : ℚ) / 281474976710656, (232051773186531 : ℚ) / 281474976710656, (56075876592073 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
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

def shard_231 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (245 : ℚ) / 4096
    c₀b := (123 : ℚ) / 2048
    c₁a := (133 : ℚ) / 2048
    c₁b := (67 : ℚ) / 1024
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S231
