import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S96 for b17c_5_8 (subband 0, [1003/16384, 251/4096] × [1045/16384, 523/8192]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S96

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub0



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-444082973) : ℚ) / 877456571498496, a0 := (45560138 : ℚ) / 91718101, a1 := (67126142 : ℚ) / 133394695, e0A := (127655797 : ℚ) / 257707747, e0B := 0, e1A := (133227738 : ℚ) / 264038015, e1B := (18114 : ℚ) / 188992103 } [
  ⟨(1 : ℚ) / 2, (227566862234679 : ℚ) / 281474976710656, (26946747972231 : ℚ) / 140737488355328, (25836102030987 : ℚ) / 140737488355328, (114894309905679 : ℚ) / 140737488355328, (272995237119185 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (56965521906609 : ℚ) / 70368744177664, (26802429997499 : ℚ) / 140737488355328, (1623599910519 : ℚ) / 8796093022208, (114755970616263 : ℚ) / 140737488355328, (6949013105905 : ℚ) / 8796093022208, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (114005257779665 : ℚ) / 140737488355328, (13364753535891 : ℚ) / 70368744177664, (52098820950901 : ℚ) / 281474976710656, (28671351959385 : ℚ) / 35184372088832, (10561995029891 : ℚ) / 17592186044416, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (114054887355743 : ℚ) / 140737488355328, (26680603070879 : ℚ) / 140737488355328, (26097688381117 : ℚ) / 140737488355328, (28659458926925 : ℚ) / 35184372088832, (53529795147127 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-43220891) : ℚ) / 75728439738368, a0 := (45560138 : ℚ) / 91718101, a1 := (67126142 : ℚ) / 133394695, e0A := (127655797 : ℚ) / 257707747, e0B := 0, e1A := (87501646 : ℚ) / 173415669, e1B := (18114 : ℚ) / 188992103 } [
  ⟨(1 : ℚ) / 2, (228797779315595 : ℚ) / 281474976710656, (52662303208085 : ℚ) / 281474976710656, (6305138210807 : ℚ) / 35184372088832, (231019466532287 : ℚ) / 281474976710656, (34125428179721 : ℚ) / 35184372088832, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (114546561282179 : ℚ) / 140737488355328, (1636677255503 : ℚ) / 8796093022208, (25361910192969 : ℚ) / 140737488355328, (230743175027541 : ℚ) / 281474976710656, (111208058750949 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (229241615363519 : ℚ) / 281474976710656, (52227810109555 : ℚ) / 281474976710656, (6358418986637 : ℚ) / 35184372088832, (57650546523451 : ℚ) / 70368744177664, (42270087663903 : ℚ) / 70368744177664, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (28667615007457 : ℚ) / 35184372088832, (52129984077153 : ℚ) / 281474976710656, (50963864313633 : ℚ) / 281474976710656, (230507110679321 : ℚ) / 281474976710656, (107219999989011 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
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

def shard_96 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (1003 : ℚ) / 16384
    c₀b := (251 : ℚ) / 4096
    c₁a := (1045 : ℚ) / 16384
    c₁b := (523 : ℚ) / 8192
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S96
