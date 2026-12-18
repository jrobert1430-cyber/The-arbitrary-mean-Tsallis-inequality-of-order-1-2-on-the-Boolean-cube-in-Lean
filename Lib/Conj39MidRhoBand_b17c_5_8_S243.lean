import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S243 for b17c_5_8 (subband 1, [1003/16384, 251/4096] × [1045/16384, 523/8192]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S243

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub1



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-479706017) : ℚ) / 938909517217792, a0 := (128523523 : ℚ) / 258720248, a1 := (132404227 : ℚ) / 263129264, e0A := (116125693 : ℚ) / 234408392, e0B := 0, e1A := (126813207 : ℚ) / 251349191, e1B := (17439 : ℚ) / 191425342 } [
  ⟨(1 : ℚ) / 2, (114404252384599 : ℚ) / 140737488355328, (52651855695151 : ℚ) / 281474976710656, (12612827237889 : ℚ) / 70368744177664, (57752381918927 : ℚ) / 70368744177664, (272999204035501 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (14318688391091 : ℚ) / 17592186044416, (26183947199949 : ℚ) / 140737488355328, (25364748699425 : ℚ) / 140737488355328, (115368803890317 : ℚ) / 140737488355328, (111198955973901 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (114622531669677 : ℚ) / 140737488355328, (52224417254845 : ℚ) / 281474976710656, (12717673957641 : ℚ) / 70368744177664, (230598895614245 : ℚ) / 281474976710656, (169056385218689 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (114671364344879 : ℚ) / 140737488355328, (52128200282373 : ℚ) / 281474976710656, (25482813009827 : ℚ) / 140737488355328, (230505373164281 : ℚ) / 281474976710656, (53596698701023 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-608761751) : ℚ) / 1057996033490944, a0 := (128523523 : ℚ) / 258720248, a1 := (132404227 : ℚ) / 263129264, e0A := (116125693 : ℚ) / 234408392, e0B := 0, e1A := (85685491 : ℚ) / 169832425, e1B := (17439 : ℚ) / 191425342 } [
  ⟨(1 : ℚ) / 2, (230039407695267 : ℚ) / 281474976710656, (51420668016311 : ℚ) / 281474976710656, (3076263761055 : ℚ) / 17592186044416, (29030044592435 : ℚ) / 35184372088832, (273007734559009 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (28791254565429 : ℚ) / 35184372088832, (12784178351235 : ℚ) / 70368744177664, (12374530958489 : ℚ) / 70368744177664, (57992208263203 : ℚ) / 70368744177664, (111223862806847 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (230476151469541 : ℚ) / 281474976710656, (12748305113919 : ℚ) / 70368744177664, (24819613700467 : ℚ) / 140737488355328, (231830261290727 : ℚ) / 281474976710656, (169148908647625 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (57643465781477 : ℚ) / 70368744177664, (25448492772999 : ℚ) / 140737488355328, (49734112750367 : ℚ) / 281474976710656, (231736809892841 : ℚ) / 281474976710656, (107361416707427 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((1003 : ℚ) / 16384) ((251 : ℚ) / 4096) ((1045 : ℚ) / 16384) ((523 : ℚ) / 8192) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((1003 : ℚ) / 16384) ((251 : ℚ) / 4096) ((1045 : ℚ) / 16384) ((523 : ℚ) / 8192) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((1003 : ℚ) / 16384) ((251 : ℚ) / 4096) ((1045 : ℚ) / 16384) ((523 : ℚ) / 8192) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((1003 : ℚ) / 16384) ((251 : ℚ) / 4096) ((1045 : ℚ) / 16384) ((523 : ℚ) / 8192) fastTree_0 fastTree_0_ok

def shard_243 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (1003 : ℚ) / 16384
    c₀b := (251 : ℚ) / 4096
    c₁a := (1045 : ℚ) / 16384
    c₁b := (523 : ℚ) / 8192
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S243
