import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S95 for b17c_5_8 (subband 0, [2007/32768, 251/4096] × [261/4096, 1045/16384]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S95

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub0





private def bankLoFeasTree_l0 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-109231877) : ℚ) / 207463047495680, a0 := (92110116 : ℚ) / 185478115, a1 := (110975551 : ℚ) / 220477125, e0A := (121753492 : ℚ) / 245890413, e0B := 0, e1A := (50851507 : ℚ) / 100742076, e1B := (11953 : ℚ) / 114684422 } [
  ⟨(1 : ℚ) / 2, (227518886481615 : ℚ) / 281474976710656, (53940219767253 : ℚ) / 281474976710656, (51626548524697 : ℚ) / 281474976710656, (229833083972601 : ℚ) / 281474976710656, (68253443251329 : ℚ) / 70368744177664, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (14239259158561 : ℚ) / 17592186044416, (53638141613749 : ℚ) / 281474976710656, (51922481939685 : ℚ) / 281474976710656, (229544020780633 : ℚ) / 281474976710656, (222471389778541 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (28497958937589 : ℚ) / 35184372088832, (3342839232347 : ℚ) / 17592186044416, (52072778341577 : ℚ) / 281474976710656, (229396440653711 : ℚ) / 281474976710656, (21146890106397 : ℚ) / 35184372088832, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (228087692314015 : ℚ) / 281474976710656, (26691492440735 : ℚ) / 140737488355328, (26086930136815 : ℚ) / 140737488355328, (229296892028973 : ℚ) / 281474976710656, (107378522906585 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankLoFeasTree_ok_l0 : MflConj39Ray.bankOK rLoQ bankLoFeasTree_l0 = true := by
  decide +kernel

private def bankLoFeasTree_l1 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-444082973) : ℚ) / 877456571498496, a0 := (45560138 : ℚ) / 91718101, a1 := (67126142 : ℚ) / 133394695, e0A := (127655797 : ℚ) / 257707747, e0B := 0, e1A := (133227738 : ℚ) / 264038015, e1B := (18114 : ℚ) / 188992103 } [
  ⟨(1 : ℚ) / 2, (227566862234679 : ℚ) / 281474976710656, (26946747972231 : ℚ) / 140737488355328, (25836102030987 : ℚ) / 140737488355328, (114894309905679 : ℚ) / 140737488355328, (272995237119185 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (56965521906609 : ℚ) / 70368744177664, (26802429997499 : ℚ) / 140737488355328, (1623599910519 : ℚ) / 8796093022208, (114755970616263 : ℚ) / 140737488355328, (6949013105905 : ℚ) / 8796093022208, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (114005257779665 : ℚ) / 140737488355328, (13364753535891 : ℚ) / 70368744177664, (52098820950901 : ℚ) / 281474976710656, (28671351959385 : ℚ) / 35184372088832, (10561995029891 : ℚ) / 17592186044416, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (114054887355743 : ℚ) / 140737488355328, (26680603070879 : ℚ) / 140737488355328, (26097688381117 : ℚ) / 140737488355328, (28659458926925 : ℚ) / 35184372088832, (53529795147127 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankLoFeasTree_ok_l1 : MflConj39Ray.bankOK rLoQ bankLoFeasTree_l1 = true := by
  decide +kernel

def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.node bankLoFeasTree_l0 bankLoFeasTree_l1
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  simp only [bankLoFeasTree, MflConj39Ray.bankOK, Bool.and_eq_true]
  exact ⟨bankLoFeasTree_ok_l0, bankLoFeasTree_ok_l1⟩





private def bankHiFeasTree_l0 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-594006259) : ℚ) / 996107014373376, a0 := (92110116 : ℚ) / 185478115, a1 := (110975551 : ℚ) / 220477125, e0A := (121753492 : ℚ) / 245890413, e0B := 0, e1A := (114725873 : ℚ) / 227283952, e1B := (11953 : ℚ) / 114684422 } [
  ⟨(1 : ℚ) / 2, (57187439354245 : ℚ) / 70368744177664, (52709049269629 : ℚ) / 281474976710656, (3149717504067 : ℚ) / 17592186044416, (231063879988925 : ℚ) / 281474976710656, (136511141016569 : ℚ) / 140737488355328, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (114529572973321 : ℚ) / 140737488355328, (52406976524029 : ℚ) / 281474976710656, (3168194401061 : ℚ) / 17592186044416, (57693809448017 : ℚ) / 70368744177664, (222520911902649 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (229214741720155 : ℚ) / 281474976710656, (52254244839353 : ℚ) / 281474976710656, (6355163318041 : ℚ) / 35184372088832, (28828475757337 : ℚ) / 35184372088832, (84633398281549 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (229318812290563 : ℚ) / 281474976710656, (26075891102301 : ℚ) / 140737488355328, (12735585377521 : ℚ) / 70368744177664, (115264166017575 : ℚ) / 140737488355328, (107544334604735 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankHiFeasTree_ok_l0 : MflConj39Ray.bankOK rHiQ bankHiFeasTree_l0 = true := by
  decide +kernel

private def bankHiFeasTree_l1 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-43220891) : ℚ) / 75728439738368, a0 := (45560138 : ℚ) / 91718101, a1 := (67126142 : ℚ) / 133394695, e0A := (127655797 : ℚ) / 257707747, e0B := 0, e1A := (87501646 : ℚ) / 173415669, e1B := (18114 : ℚ) / 188992103 } [
  ⟨(1 : ℚ) / 2, (228797779315595 : ℚ) / 281474976710656, (52662303208085 : ℚ) / 281474976710656, (6305138210807 : ℚ) / 35184372088832, (231019466532287 : ℚ) / 281474976710656, (34125428179721 : ℚ) / 35184372088832, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (114546561282179 : ℚ) / 140737488355328, (1636677255503 : ℚ) / 8796093022208, (25361910192969 : ℚ) / 140737488355328, (230743175027541 : ℚ) / 281474976710656, (111208058750949 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (229241615363519 : ℚ) / 281474976710656, (52227810109555 : ℚ) / 281474976710656, (6358418986637 : ℚ) / 35184372088832, (57650546523451 : ℚ) / 70368744177664, (42270087663903 : ℚ) / 70368744177664, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (28667615007457 : ℚ) / 35184372088832, (52129984077153 : ℚ) / 281474976710656, (50963864313633 : ℚ) / 281474976710656, (230507110679321 : ℚ) / 281474976710656, (107219999989011 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankHiFeasTree_ok_l1 : MflConj39Ray.bankOK rHiQ bankHiFeasTree_l1 = true := by
  decide +kernel

def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.node bankHiFeasTree_l0 bankHiFeasTree_l1
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  simp only [bankHiFeasTree, MflConj39Ray.bankOK, Bool.and_eq_true]
  exact ⟨bankHiFeasTree_ok_l0, bankHiFeasTree_ok_l1⟩

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.splitC1 ((2089 : ℚ) / 32768) (FastCoverTree.splitC0 ((4015 : ℚ) / 65536) (FastCoverTree.box4Interp ((2007 : ℚ) / 32768) ((4015 : ℚ) / 65536) ((261 : ℚ) / 4096) ((2089 : ℚ) / 32768) 0 0 false) (FastCoverTree.splitC1 ((4177 : ℚ) / 65536) (FastCoverTree.box4Interp ((4015 : ℚ) / 65536) ((251 : ℚ) / 4096) ((261 : ℚ) / 4096) ((4177 : ℚ) / 65536) 1 1 false) (FastCoverTree.box4Interp ((4015 : ℚ) / 65536) ((251 : ℚ) / 4096) ((4177 : ℚ) / 65536) ((2089 : ℚ) / 32768) 1 1 false))) (FastCoverTree.box4Interp ((2007 : ℚ) / 32768) ((251 : ℚ) / 4096) ((2089 : ℚ) / 32768) ((1045 : ℚ) / 16384) 1 1 false))

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 1 bankLoFeasTree.toDualBankTree 1 bankHiFeasTree.toDualBankTree ((2007 : ℚ) / 32768) ((251 : ℚ) / 4096) ((261 : ℚ) / 4096) ((1045 : ℚ) / 16384) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((2007 : ℚ) / 32768) ((251 : ℚ) / 4096) ((261 : ℚ) / 4096) ((1045 : ℚ) / 16384) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 1 bankLoFeasTree.toDualBankTree 1 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((2007 : ℚ) / 32768) ((251 : ℚ) / 4096) ((261 : ℚ) / 4096) ((1045 : ℚ) / 16384) fastTree_0 fastTree_0_ok

def shard_95 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (2007 : ℚ) / 32768
    c₀b := (251 : ℚ) / 4096
    c₁a := (261 : ℚ) / 4096
    c₁b := (1045 : ℚ) / 16384
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S95
