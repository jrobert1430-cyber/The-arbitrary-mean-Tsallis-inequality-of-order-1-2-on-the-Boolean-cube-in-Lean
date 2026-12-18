import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S92 for b17c_5_8 (subband 0, [501/8192, 1003/16384] × [1045/16384, 523/8192]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S92

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub0



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-45493919) : ℚ) / 80864163659776, a0 := (59524860 : ℚ) / 119911241, a1 := (24985621 : ℚ) / 49619775, e0A := (19468538 : ℚ) / 39340251, e0B := 0, e1A := (69136166 : ℚ) / 136893013, e1B := (12371 : ℚ) / 114058007 } [
  ⟨(1 : ℚ) / 2, (227449077110249 : ℚ) / 281474976710656, (13502029422533 : ℚ) / 70368744177664, (25780139792701 : ℚ) / 140737488355328, (229897538428531 : ℚ) / 281474976710656, (273040620971615 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (227774636901601 : ℚ) / 281474976710656, (53690559606773 : ℚ) / 281474976710656, (51871000672385 : ℚ) / 281474976710656, (114797225898795 : ℚ) / 140737488355328, (6957283815383 : ℚ) / 8796093022208, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (227938408803753 : ℚ) / 281474976710656, (418202562571 : ℚ) / 2199023255552, (52028934527823 : ℚ) / 281474976710656, (57359886492219 : ℚ) / 70368744177664, (169482708329577 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (228047964534597 : ℚ) / 281474976710656, (53422138700527 : ℚ) / 281474976710656, (52135201815991 : ℚ) / 281474976710656, (229334991979995 : ℚ) / 281474976710656, (26987139047343 : ℚ) / 70368744177664, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-108463839) : ℚ) / 169057290551296, a0 := (59524860 : ℚ) / 119911241, a1 := (24985621 : ℚ) / 49619775, e0A := (19468538 : ℚ) / 39340251, e0B := 0, e1A := (65024463 : ℚ) / 128751748, e1B := (12371 : ℚ) / 114058007 } [
  ⟨(1 : ℚ) / 2, (28584984879383 : ℚ) / 35184372088832, (52776979678411 : ℚ) / 281474976710656, (25164629060059 : ℚ) / 140737488355328, (28891031989467 : ℚ) / 35184372088832, (273049592478787 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (57251395306591 : ℚ) / 70368744177664, (26229714219287 : ℚ) / 140737488355328, (12659910352961 : ℚ) / 70368744177664, (115412818771029 : ℚ) / 140737488355328, (55671362826239 : ℚ) / 70368744177664, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (114584715846303 : ℚ) / 140737488355328, (26149388787849 : ℚ) / 140737488355328, (50797462821287 : ℚ) / 281474976710656, (14416931103277 : ℚ) / 17592186044416, (169579787823501 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (28659880332923 : ℚ) / 35184372088832, (26095483306665 : ℚ) / 140737488355328, (50903677097721 : ℚ) / 281474976710656, (28820803437211 : ℚ) / 35184372088832, (108123899125353 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((501 : ℚ) / 8192) ((1003 : ℚ) / 16384) ((1045 : ℚ) / 16384) ((523 : ℚ) / 8192) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((501 : ℚ) / 8192) ((1003 : ℚ) / 16384) ((1045 : ℚ) / 16384) ((523 : ℚ) / 8192) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((501 : ℚ) / 8192) ((1003 : ℚ) / 16384) ((1045 : ℚ) / 16384) ((523 : ℚ) / 8192) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((501 : ℚ) / 8192) ((1003 : ℚ) / 16384) ((1045 : ℚ) / 16384) ((523 : ℚ) / 8192) fastTree_0 fastTree_0_ok

def shard_92 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (501 : ℚ) / 8192
    c₀b := (1003 : ℚ) / 16384
    c₁a := (1045 : ℚ) / 16384
    c₁b := (523 : ℚ) / 8192
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S92
