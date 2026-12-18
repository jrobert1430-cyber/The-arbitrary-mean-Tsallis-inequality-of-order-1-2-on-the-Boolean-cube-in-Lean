import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S246 for b17c_5_8 (subband 1, [2009/32768, 1005/16384] × [1043/16384, 261/4096]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S246

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub1



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-763531089) : ℚ) / 2395351864573952, a0 := (99862313 : ℚ) / 200987775, a1 := (133236397 : ℚ) / 264830122, e0A := (34516797 : ℚ) / 69658411, e0B := 0, e1A := (58131957 : ℚ) / 115245737, e1B := (6819 : ℚ) / 77357905 } [
  ⟨(1 : ℚ) / 2, (114419312327363 : ℚ) / 140737488355328, (52622502627913 : ℚ) / 281474976710656, (50479987851201 : ℚ) / 281474976710656, (230981578906375 : ℚ) / 281474976710656, (34123416235265 : ℚ) / 35184372088832, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (229123832159759 : ℚ) / 281474976710656, (26171773861249 : ℚ) / 140737488355328, (50753427119715 : ℚ) / 281474976710656, (230714132419283 : ℚ) / 281474976710656, (222321113848587 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (229267201527301 : ℚ) / 281474976710656, (52202626509947 : ℚ) / 281474976710656, (25446089074623 : ℚ) / 140737488355328, (230577750444329 : ℚ) / 281474976710656, (42225568421021 : ℚ) / 70368744177664, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (229363069491335 : ℚ) / 281474976710656, (52108133617511 : ℚ) / 281474976710656, (3186590550291 : ℚ) / 17592186044416, (230485817533893 : ℚ) / 281474976710656, (106893488641045 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-1532307017) : ℚ) / 4034272595804160, a0 := (99862313 : ℚ) / 200987775, a1 := (133236397 : ℚ) / 264830122, e0A := (34516797 : ℚ) / 69658411, e0B := 0, e1A := (110090122 : ℚ) / 218252175, e1B := (6819 : ℚ) / 77357905 } [
  ⟨(1 : ℚ) / 2, (115034777749597 : ℚ) / 140737488355328, (401494547759 : ℚ) / 2199023255552, (6156109900347 : ℚ) / 35184372088832, (58053110249955 : ℚ) / 70368744177664, (68248912067733 : ℚ) / 70368744177664, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (28788397729851 : ℚ) / 35184372088832, (51159113352879 : ℚ) / 281474976710656, (49476137494905 : ℚ) / 281474976710656, (7249699435423 : ℚ) / 8796093022208, (234862607386855 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (230402630586897 : ℚ) / 281474976710656, (25532741898985 : ℚ) / 140737488355328, (49568111038271 : ℚ) / 281474976710656, (231900161275031 : ℚ) / 281474976710656, (207637359569179 : ℚ) / 281474976710656, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (115249155034503 : ℚ) / 140737488355328, (25485708125133 : ℚ) / 140737488355328, (49660708008745 : ℚ) / 281474976710656, (231809124232565 : ℚ) / 281474976710656, (168992003763153 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (115297111231089 : ℚ) / 140737488355328, (50876905849321 : ℚ) / 281474976710656, (24876968267951 : ℚ) / 140737488355328, (231717258390271 : ℚ) / 281474976710656, (107056328277583 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((2009 : ℚ) / 32768) ((1005 : ℚ) / 16384) ((1043 : ℚ) / 16384) ((261 : ℚ) / 4096) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((2009 : ℚ) / 32768) ((1005 : ℚ) / 16384) ((1043 : ℚ) / 16384) ((261 : ℚ) / 4096) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((2009 : ℚ) / 32768) ((1005 : ℚ) / 16384) ((1043 : ℚ) / 16384) ((261 : ℚ) / 4096) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((2009 : ℚ) / 32768) ((1005 : ℚ) / 16384) ((1043 : ℚ) / 16384) ((261 : ℚ) / 4096) fastTree_0 fastTree_0_ok

def shard_246 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (2009 : ℚ) / 32768
    c₀b := (1005 : ℚ) / 16384
    c₁a := (1043 : ℚ) / 16384
    c₁b := (261 : ℚ) / 4096
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S246
