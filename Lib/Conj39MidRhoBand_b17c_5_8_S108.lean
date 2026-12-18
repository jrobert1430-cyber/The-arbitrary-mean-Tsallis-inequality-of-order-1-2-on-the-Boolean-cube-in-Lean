import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S108 for b17c_5_8 (subband 0, [125/2048, 63/1024] × [131/2048, 33/512]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S108

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub0







private def bankLoFeasTree_l0 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-218616073) : ℚ) / 186866548604928, a0 := (116204835 : ℚ) / 234174478, a1 := (8322131 : ℚ) / 16521463, e0A := (89622278 : ℚ) / 181404171, e0B := 0, e1A := (58052613 : ℚ) / 114763826, e1B := (1127 : ℚ) / 7988959 } [
  ⟨(1 : ℚ) / 4, (56786495980185 : ℚ) / 70368744177664, (13575421812145 : ℚ) / 70368744177664, (6409349117331 : ℚ) / 35184372088832, (57543514159359 : ℚ) / 70368744177664, (279418335043553 : ℚ) / 281474976710656, (279267295749035 : ℚ) / 281474976710656⟩,
  ⟨(1 : ℚ) / 2, (227454766165027 : ℚ) / 281474976710656, (27001294190833 : ℚ) / 140737488355328, (51565672847243 : ℚ) / 281474976710656, (114946148303623 : ℚ) / 140737488355328, (262111182230565 : ℚ) / 281474976710656, (260934287054607 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (113843953705713 : ℚ) / 140737488355328, (840240392521 : ℚ) / 4398046511104, (51787806448431 : ℚ) / 281474976710656, (28709477463071 : ℚ) / 35184372088832, (235149682872161 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (227844091596569 : ℚ) / 281474976710656, (1675703423581 : ℚ) / 8796093022208, (25968922606741 : ℚ) / 140737488355328, (229528959086547 : ℚ) / 281474976710656, (103950979680875 : ℚ) / 140737488355328, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (228000891762203 : ℚ) / 281474976710656, (26734242733387 : ℚ) / 140737488355328, (26044740522449 : ℚ) / 140737488355328, (57345001901261 : ℚ) / 70368744177664, (169057666137505 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (57039579331729 : ℚ) / 70368744177664, (13328323086889 : ℚ) / 70368744177664, (13060686766901 : ℚ) / 70368744177664, (114614457368065 : ℚ) / 140737488355328, (106353176142547 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankLoFeasTree_ok_l0 : MflConj39Ray.bankOK rLoQ bankLoFeasTree_l0 = true := by
  decide +kernel

private def bankLoFeasTree_l1 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-372679727) : ℚ) / 1185978697908224, a0 := (111226387 : ℚ) / 223874928, a1 := (133977340 : ℚ) / 266285981, e0A := (46984015 : ℚ) / 94827306, e0B := 0, e1A := (102353422 : ℚ) / 202895725, e1B := (7301 : ℚ) / 78921047 } [
  ⟨(1 : ℚ) / 2, (113798045111353 : ℚ) / 140737488355328, (6733125745233 : ℚ) / 35184372088832, (51700063770531 : ℚ) / 281474976710656, (229761463557401 : ℚ) / 281474976710656, (136491955255267 : ℚ) / 140737488355328, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (227883750391087 : ℚ) / 281474976710656, (53583604733879 : ℚ) / 281474976710656, (51976102180199 : ℚ) / 281474976710656, (114745714719009 : ℚ) / 140737488355328, (111151266028103 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (114014177170667 : ℚ) / 140737488355328, (3340090780739 : ℚ) / 17592186044416, (13029035918291 : ℚ) / 70368744177664, (114676881032757 : ℚ) / 140737488355328, (84434927538241 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (228125048454743 : ℚ) / 281474976710656, (13336533998447 : ℚ) / 70368744177664, (26105135502815 : ℚ) / 140737488355328, (229260975708369 : ℚ) / 281474976710656, (106838112911787 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankLoFeasTree_ok_l1 : MflConj39Ray.bankOK rLoQ bankLoFeasTree_l1 = true := by
  decide +kernel

private def bankLoFeasTree_n2 : MflConj39Ray.Bank := MflConj39Ray.Bank.node bankLoFeasTree_l0 bankLoFeasTree_l1
private theorem bankLoFeasTree_ok_n2 : MflConj39Ray.bankOK rLoQ bankLoFeasTree_n2 = true := by
  simp only [bankLoFeasTree_n2, MflConj39Ray.bankOK, Bool.and_eq_true]
  exact ⟨bankLoFeasTree_ok_l0, bankLoFeasTree_ok_l1⟩

private def bankLoFeasTree_l3 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-45493919) : ℚ) / 80864163659776, a0 := (59524860 : ℚ) / 119911241, a1 := (24985621 : ℚ) / 49619775, e0A := (19468538 : ℚ) / 39340251, e0B := 0, e1A := (69136166 : ℚ) / 136893013, e1B := (12371 : ℚ) / 114058007 } [
  ⟨(1 : ℚ) / 2, (227449077110249 : ℚ) / 281474976710656, (13502029422533 : ℚ) / 70368744177664, (25780139792701 : ℚ) / 140737488355328, (229897538428531 : ℚ) / 281474976710656, (273040620971615 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (227774636901601 : ℚ) / 281474976710656, (53690559606773 : ℚ) / 281474976710656, (51871000672385 : ℚ) / 281474976710656, (114797225898795 : ℚ) / 140737488355328, (6957283815383 : ℚ) / 8796093022208, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (227938408803753 : ℚ) / 281474976710656, (418202562571 : ℚ) / 2199023255552, (52028934527823 : ℚ) / 281474976710656, (57359886492219 : ℚ) / 70368744177664, (169482708329577 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (228047964534597 : ℚ) / 281474976710656, (53422138700527 : ℚ) / 281474976710656, (52135201815991 : ℚ) / 281474976710656, (229334991979995 : ℚ) / 281474976710656, (26987139047343 : ℚ) / 70368744177664, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankLoFeasTree_ok_l3 : MflConj39Ray.bankOK rLoQ bankLoFeasTree_l3 = true := by
  decide +kernel

private def bankLoFeasTree_e4 : MflConj39Ray.Bank := MflConj39Ray.Bank.empty
private theorem bankLoFeasTree_ok_e4 : MflConj39Ray.bankOK rLoQ bankLoFeasTree_e4 = true := rfl

private def bankLoFeasTree_n5 : MflConj39Ray.Bank := MflConj39Ray.Bank.node bankLoFeasTree_l3 bankLoFeasTree_e4
private theorem bankLoFeasTree_ok_n5 : MflConj39Ray.bankOK rLoQ bankLoFeasTree_n5 = true := by
  simp only [bankLoFeasTree_n5, MflConj39Ray.bankOK, Bool.and_eq_true]
  exact ⟨bankLoFeasTree_ok_l3, bankLoFeasTree_ok_e4⟩

def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.node bankLoFeasTree_n2 bankLoFeasTree_n5
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  simp only [bankLoFeasTree, MflConj39Ray.bankOK, Bool.and_eq_true]
  exact ⟨bankLoFeasTree_ok_n2, bankLoFeasTree_ok_n5⟩







private def bankHiFeasTree_l0 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-47451027) : ℚ) / 36296311439360, a0 := (116204835 : ℚ) / 234174478, a1 := (8322131 : ℚ) / 16521463, e0A := (89622278 : ℚ) / 181404171, e0B := 0, e1A := (58052613 : ℚ) / 114763826, e1B := (1127 : ℚ) / 7988959 } [
  ⟨(1 : ℚ) / 4, (114188256814351 : ℚ) / 140737488355328, (53070641018063 : ℚ) / 281474976710656, (12511017905661 : ℚ) / 70368744177664, (115702160960535 : ℚ) / 140737488355328, (279420999779729 : ℚ) / 281474976710656, (279267295749035 : ℚ) / 281474976710656⟩,
  ⟨(1 : ℚ) / 2, (57171361034443 : ℚ) / 70368744177664, (52771573676867 : ℚ) / 281474976710656, (50334524681149 : ℚ) / 281474976710656, (231123139920825 : ℚ) / 281474976710656, (262132239749573 : ℚ) / 281474976710656, (260934287054607 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (228918708275125 : ℚ) / 281474976710656, (52544359259783 : ℚ) / 281474976710656, (50556423320091 : ℚ) / 281474976710656, (230906995263145 : ℚ) / 281474976710656, (235193511399473 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (57268745068351 : ℚ) / 70368744177664, (52391458747949 : ℚ) / 281474976710656, (792286693357 : ℚ) / 4398046511104, (230760304462301 : ℚ) / 281474976710656, (25995683152891 : ℚ) / 35184372088832, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (229231873172729 : ℚ) / 281474976710656, (1632418596561 : ℚ) / 8796093022208, (50857906408445 : ℚ) / 281474976710656, (230611479156105 : ℚ) / 281474976710656, (169148010623873 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (14336837286493 : ℚ) / 17592186044416, (6510268402061 : ℚ) / 35184372088832, (51011131958513 : ℚ) / 281474976710656, (230460466737023 : ℚ) / 281474976710656, (26625833227375 : ℚ) / 70368744177664, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankHiFeasTree_ok_l0 : MflConj39Ray.bankOK rHiQ bankHiFeasTree_l0 = true := by
  decide +kernel

private def bankHiFeasTree_l1 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-1415839307) : ℚ) / 3769118528372736, a0 := (111226387 : ℚ) / 223874928, a1 := (133977340 : ℚ) / 266285981, e0A := (46984015 : ℚ) / 94827306, e0B := 0, e1A := (54218054 : ℚ) / 107476805, e1B := (7301 : ℚ) / 78921047 } [
  ⟨(1 : ℚ) / 2, (228827034209747 : ℚ) / 281474976710656, (52633800388225 : ℚ) / 281474976710656, (50468947465353 : ℚ) / 281474976710656, (230992340497899 : ℚ) / 281474976710656, (272991902561435 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (229066700958713 : ℚ) / 281474976710656, (3274973328401 : ℚ) / 17592186044416, (25349189782317 : ℚ) / 140737488355328, (230768114645245 : ℚ) / 281474976710656, (234845826439137 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (114581484980781 : ℚ) / 140737488355328, (26152562325017 : ℚ) / 140737488355328, (6348902165457 : ℚ) / 35184372088832, (230677032330215 : ℚ) / 281474976710656, (207612690928915 : ℚ) / 281474976710656, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (114629736029321 : ℚ) / 140737488355328, (52210235942571 : ℚ) / 281474976710656, (50884675290267 : ℚ) / 281474976710656, (115292568393241 : ℚ) / 140737488355328, (168956128074107 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (28669526180263 : ℚ) / 35184372088832, (52114902275005 : ℚ) / 281474976710656, (25489380732119 : ℚ) / 140737488355328, (115246207891741 : ℚ) / 140737488355328, (106994783122563 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankHiFeasTree_ok_l1 : MflConj39Ray.bankOK rHiQ bankHiFeasTree_l1 = true := by
  decide +kernel

private def bankHiFeasTree_n2 : MflConj39Ray.Bank := MflConj39Ray.Bank.node bankHiFeasTree_l0 bankHiFeasTree_l1
private theorem bankHiFeasTree_ok_n2 : MflConj39Ray.bankOK rHiQ bankHiFeasTree_n2 = true := by
  simp only [bankHiFeasTree_n2, MflConj39Ray.bankOK, Bool.and_eq_true]
  exact ⟨bankHiFeasTree_ok_l0, bankHiFeasTree_ok_l1⟩

private def bankHiFeasTree_l3 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-108463839) : ℚ) / 169057290551296, a0 := (59524860 : ℚ) / 119911241, a1 := (24985621 : ℚ) / 49619775, e0A := (19468538 : ℚ) / 39340251, e0B := 0, e1A := (65024463 : ℚ) / 128751748, e1B := (12371 : ℚ) / 114058007 } [
  ⟨(1 : ℚ) / 2, (28584984879383 : ℚ) / 35184372088832, (52776979678411 : ℚ) / 281474976710656, (25164629060059 : ℚ) / 140737488355328, (28891031989467 : ℚ) / 35184372088832, (273049592478787 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (57251395306591 : ℚ) / 70368744177664, (26229714219287 : ℚ) / 140737488355328, (12659910352961 : ℚ) / 70368744177664, (115412818771029 : ℚ) / 140737488355328, (55671362826239 : ℚ) / 70368744177664, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (114584715846303 : ℚ) / 140737488355328, (26149388787849 : ℚ) / 140737488355328, (50797462821287 : ℚ) / 281474976710656, (14416931103277 : ℚ) / 17592186044416, (169579787823501 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (28659880332923 : ℚ) / 35184372088832, (26095483306665 : ℚ) / 140737488355328, (50903677097721 : ℚ) / 281474976710656, (28820803437211 : ℚ) / 35184372088832, (108123899125353 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankHiFeasTree_ok_l3 : MflConj39Ray.bankOK rHiQ bankHiFeasTree_l3 = true := by
  decide +kernel

private def bankHiFeasTree_e4 : MflConj39Ray.Bank := MflConj39Ray.Bank.empty
private theorem bankHiFeasTree_ok_e4 : MflConj39Ray.bankOK rHiQ bankHiFeasTree_e4 = true := rfl

private def bankHiFeasTree_n5 : MflConj39Ray.Bank := MflConj39Ray.Bank.node bankHiFeasTree_l3 bankHiFeasTree_e4
private theorem bankHiFeasTree_ok_n5 : MflConj39Ray.bankOK rHiQ bankHiFeasTree_n5 = true := by
  simp only [bankHiFeasTree_n5, MflConj39Ray.bankOK, Bool.and_eq_true]
  exact ⟨bankHiFeasTree_ok_l3, bankHiFeasTree_ok_e4⟩

def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.node bankHiFeasTree_n2 bankHiFeasTree_n5
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  simp only [bankHiFeasTree, MflConj39Ray.bankOK, Bool.and_eq_true]
  exact ⟨bankHiFeasTree_ok_n2, bankHiFeasTree_ok_n5⟩

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.splitC0 ((251 : ℚ) / 4096) (FastCoverTree.splitC1 ((263 : ℚ) / 4096) (FastCoverTree.box4Interp ((125 : ℚ) / 2048) ((251 : ℚ) / 4096) ((131 : ℚ) / 2048) ((263 : ℚ) / 4096) 1 1 false) (FastCoverTree.box4Interp ((125 : ℚ) / 2048) ((251 : ℚ) / 4096) ((263 : ℚ) / 4096) ((33 : ℚ) / 512) 0 0 false)) (FastCoverTree.splitC1 ((263 : ℚ) / 4096) (FastCoverTree.box4Interp ((251 : ℚ) / 4096) ((63 : ℚ) / 1024) ((131 : ℚ) / 2048) ((263 : ℚ) / 4096) 2 2 false) (FastCoverTree.box4Interp ((251 : ℚ) / 4096) ((63 : ℚ) / 1024) ((263 : ℚ) / 4096) ((33 : ℚ) / 512) 1 1 false)))

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 2 bankLoFeasTree.toDualBankTree 2 bankHiFeasTree.toDualBankTree ((125 : ℚ) / 2048) ((63 : ℚ) / 1024) ((131 : ℚ) / 2048) ((33 : ℚ) / 512) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((125 : ℚ) / 2048) ((63 : ℚ) / 1024) ((131 : ℚ) / 2048) ((33 : ℚ) / 512) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 2 bankLoFeasTree.toDualBankTree 2 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((125 : ℚ) / 2048) ((63 : ℚ) / 1024) ((131 : ℚ) / 2048) ((33 : ℚ) / 512) fastTree_0 fastTree_0_ok

def shard_108 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (125 : ℚ) / 2048
    c₀b := (63 : ℚ) / 1024
    c₁a := (131 : ℚ) / 2048
    c₁b := (33 : ℚ) / 512
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S108
