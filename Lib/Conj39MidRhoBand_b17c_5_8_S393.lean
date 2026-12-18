import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S393 for b17c_5_8 (subband 2, [2007/32768, 251/4096] × [261/4096, 1045/16384]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S393

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub2



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-294600143) : ℚ) / 549547302453248, a0 := (40806301 : ℚ) / 82158084, a1 := (127991299 : ℚ) / 254316646, e0A := (108289305 : ℚ) / 218651731, e0B := 0, e1A := (47814755 : ℚ) / 94745732, e1B := (19712 : ℚ) / 207246357 } [
  ⟨(1 : ℚ) / 2, (230006440794673 : ℚ) / 281474976710656, (25726378158035 : ℚ) / 140737488355328, (49188925601031 : ℚ) / 281474976710656, (232270817286497 : ℚ) / 281474976710656, (273020917055225 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (230308550791859 : ℚ) / 281474976710656, (51157771976427 : ℚ) / 281474976710656, (24738726897525 : ℚ) / 140737488355328, (57997273037333 : ℚ) / 70368744177664, (111257605080965 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (115230235604971 : ℚ) / 140737488355328, (6376080379433 : ℚ) / 35184372088832, (24812020003131 : ℚ) / 140737488355328, (14490324944085 : ℚ) / 17592186044416, (42314920414383 : ℚ) / 70368744177664, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (230562077858913 : ℚ) / 281474976710656, (50908604510929 : ℚ) / 281474976710656, (49722645919741 : ℚ) / 281474976710656, (231748114915005 : ℚ) / 281474976710656, (53768697071581 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-678206507) : ℚ) / 1120570032783360, a0 := (40806301 : ℚ) / 82158084, a1 := (127991299 : ℚ) / 254316646, e0A := (108289305 : ℚ) / 218651731, e0B := 0, e1A := (5065531 : ℚ) / 10037442, e1B := (19712 : ℚ) / 207246357 } [
  ⟨(1 : ℚ) / 2, (57809320564127 : ℚ) / 70368744177664, (50221596766739 : ℚ) / 281474976710656, (47957875144395 : ℚ) / 281474976710656, (233501578967655 : ℚ) / 281474976710656, (273030135312707 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (115769762675023 : ℚ) / 140737488355328, (49926621140649 : ℚ) / 281474976710656, (12061521261295 : ℚ) / 70368744177664, (58305074183355 : ℚ) / 70368744177664, (111284459655593 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (115845759798169 : ℚ) / 140737488355328, (24888737298717 : ℚ) / 140737488355328, (48392565841467 : ℚ) / 281474976710656, (14567285001941 : ℚ) / 17592186044416, (169359169056395 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (231793178284199 : ℚ) / 281474976710656, (12419353957857 : ℚ) / 70368744177664, (24245561171005 : ℚ) / 140737488355328, (232979554534761 : ℚ) / 281474976710656, (13464662325089 : ℚ) / 35184372088832, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.splitC1 ((2089 : ℚ) / 32768) (FastCoverTree.box4Interp ((2007 : ℚ) / 32768) ((251 : ℚ) / 4096) ((261 : ℚ) / 4096) ((2089 : ℚ) / 32768) 0 0 false) (FastCoverTree.box4Interp ((2007 : ℚ) / 32768) ((251 : ℚ) / 4096) ((2089 : ℚ) / 32768) ((1045 : ℚ) / 16384) 0 0 false))

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((2007 : ℚ) / 32768) ((251 : ℚ) / 4096) ((261 : ℚ) / 4096) ((1045 : ℚ) / 16384) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((2007 : ℚ) / 32768) ((251 : ℚ) / 4096) ((261 : ℚ) / 4096) ((1045 : ℚ) / 16384) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((2007 : ℚ) / 32768) ((251 : ℚ) / 4096) ((261 : ℚ) / 4096) ((1045 : ℚ) / 16384) fastTree_0 fastTree_0_ok

def shard_393 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (2007 : ℚ) / 32768
    c₀b := (251 : ℚ) / 4096
    c₁a := (261 : ℚ) / 4096
    c₁b := (1045 : ℚ) / 16384
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S393
