import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S99 for b17c_5_8 (subband 0, [2009/32768, 1005/16384] × [1043/16384, 261/4096]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S99

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub0



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-372679727) : ℚ) / 1185978697908224, a0 := (111226387 : ℚ) / 223874928, a1 := (133977340 : ℚ) / 266285981, e0A := (46984015 : ℚ) / 94827306, e0B := 0, e1A := (102353422 : ℚ) / 202895725, e1B := (7301 : ℚ) / 78921047 } [
  ⟨(1 : ℚ) / 2, (113798045111353 : ℚ) / 140737488355328, (6733125745233 : ℚ) / 35184372088832, (51700063770531 : ℚ) / 281474976710656, (229761463557401 : ℚ) / 281474976710656, (136491955255267 : ℚ) / 140737488355328, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (227883750391087 : ℚ) / 281474976710656, (53583604733879 : ℚ) / 281474976710656, (51976102180199 : ℚ) / 281474976710656, (114745714719009 : ℚ) / 140737488355328, (111151266028103 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (114014177170667 : ℚ) / 140737488355328, (3340090780739 : ℚ) / 17592186044416, (13029035918291 : ℚ) / 70368744177664, (114676881032757 : ℚ) / 140737488355328, (84434927538241 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (228125048454743 : ℚ) / 281474976710656, (13336533998447 : ℚ) / 70368744177664, (26105135502815 : ℚ) / 140737488355328, (229260975708369 : ℚ) / 281474976710656, (106838112911787 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-1415839307) : ℚ) / 3769118528372736, a0 := (111226387 : ℚ) / 223874928, a1 := (133977340 : ℚ) / 266285981, e0A := (46984015 : ℚ) / 94827306, e0B := 0, e1A := (54218054 : ℚ) / 107476805, e1B := (7301 : ℚ) / 78921047 } [
  ⟨(1 : ℚ) / 2, (228827034209747 : ℚ) / 281474976710656, (52633800388225 : ℚ) / 281474976710656, (50468947465353 : ℚ) / 281474976710656, (230992340497899 : ℚ) / 281474976710656, (272991902561435 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (229066700958713 : ℚ) / 281474976710656, (3274973328401 : ℚ) / 17592186044416, (25349189782317 : ℚ) / 140737488355328, (230768114645245 : ℚ) / 281474976710656, (234845826439137 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (114581484980781 : ℚ) / 140737488355328, (26152562325017 : ℚ) / 140737488355328, (6348902165457 : ℚ) / 35184372088832, (230677032330215 : ℚ) / 281474976710656, (207612690928915 : ℚ) / 281474976710656, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (114629736029321 : ℚ) / 140737488355328, (52210235942571 : ℚ) / 281474976710656, (50884675290267 : ℚ) / 281474976710656, (115292568393241 : ℚ) / 140737488355328, (168956128074107 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (28669526180263 : ℚ) / 35184372088832, (52114902275005 : ℚ) / 281474976710656, (25489380732119 : ℚ) / 140737488355328, (115246207891741 : ℚ) / 140737488355328, (106994783122563 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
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

def shard_99 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (2009 : ℚ) / 32768
    c₀b := (1005 : ℚ) / 16384
    c₁a := (1043 : ℚ) / 16384
    c₁b := (261 : ℚ) / 4096
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S99
