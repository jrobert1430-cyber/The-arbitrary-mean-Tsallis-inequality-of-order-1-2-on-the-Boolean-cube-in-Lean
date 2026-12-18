import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S255 for b17c_5_8 (subband 1, [125/2048, 63/1024] × [131/2048, 33/512]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S255

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub1







private def bankLoFeasTree_l0 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-700724801) : ℚ) / 704845208092672, a0 := (45585217 : ℚ) / 91857279, a1 := (48777815 : ℚ) / 96841688, e0A := (118595991 : ℚ) / 240009143, e0B := 0, e1A := (27466431 : ℚ) / 54307265, e1B := (27925 : ℚ) / 197470648 } [
  ⟨(1 : ℚ) / 4, (114198561371569 : ℚ) / 140737488355328, (26525377463149 : ℚ) / 140737488355328, (25031664090191 : ℚ) / 140737488355328, (231385740934073 : ℚ) / 281474976710656, (279419081588475 : ℚ) / 281474976710656, (279267295749035 : ℚ) / 281474976710656⟩,
  ⟨(1 : ℚ) / 2, (228698354225565 : ℚ) / 281474976710656, (52759030036833 : ℚ) / 281474976710656, (50346747090731 : ℚ) / 281474976710656, (57777816109841 : ℚ) / 70368744177664, (131060217877143 : ℚ) / 140737488355328, (260934287054607 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (57231441627975 : ℚ) / 70368744177664, (13134366285777 : ℚ) / 70368744177664, (25281586414445 : ℚ) / 140737488355328, (230900402695789 : ℚ) / 281474976710656, (117588516413681 : ℚ) / 140737488355328, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (114539049550265 : ℚ) / 140737488355328, (26194200801149 : ℚ) / 140737488355328, (50709350984965 : ℚ) / 281474976710656, (14422335077201 : ℚ) / 17592186044416, (103976506617541 : ℚ) / 140737488355328, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (114615510620617 : ℚ) / 140737488355328, (26119116585391 : ℚ) / 140737488355328, (12714270154029 : ℚ) / 70368744177664, (115306145761369 : ℚ) / 140737488355328, (84576961771997 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (229384541820593 : ℚ) / 281474976710656, (26043470177455 : ℚ) / 140737488355328, (12751598421321 : ℚ) / 70368744177664, (115232572432039 : ℚ) / 140737488355328, (106575447736045 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankLoFeasTree_ok_l0 : MflConj39Ray.bankOK rLoQ bankLoFeasTree_l0 = true := by
  decide +kernel

private def bankLoFeasTree_l1 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-763531089) : ℚ) / 2395351864573952, a0 := (99862313 : ℚ) / 200987775, a1 := (133236397 : ℚ) / 264830122, e0A := (34516797 : ℚ) / 69658411, e0B := 0, e1A := (58131957 : ℚ) / 115245737, e1B := (6819 : ℚ) / 77357905 } [
  ⟨(1 : ℚ) / 2, (114419312327363 : ℚ) / 140737488355328, (52622502627913 : ℚ) / 281474976710656, (50479987851201 : ℚ) / 281474976710656, (230981578906375 : ℚ) / 281474976710656, (34123416235265 : ℚ) / 35184372088832, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (229123832159759 : ℚ) / 281474976710656, (26171773861249 : ℚ) / 140737488355328, (50753427119715 : ℚ) / 281474976710656, (230714132419283 : ℚ) / 281474976710656, (222321113848587 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (229267201527301 : ℚ) / 281474976710656, (52202626509947 : ℚ) / 281474976710656, (25446089074623 : ℚ) / 140737488355328, (230577750444329 : ℚ) / 281474976710656, (42225568421021 : ℚ) / 70368744177664, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (229363069491335 : ℚ) / 281474976710656, (52108133617511 : ℚ) / 281474976710656, (3186590550291 : ℚ) / 17592186044416, (230485817533893 : ℚ) / 281474976710656, (106893488641045 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankLoFeasTree_ok_l1 : MflConj39Ray.bankOK rLoQ bankLoFeasTree_l1 = true := by
  decide +kernel

private def bankLoFeasTree_n2 : MflConj39Ray.Bank := MflConj39Ray.Bank.node bankLoFeasTree_l0 bankLoFeasTree_l1
private theorem bankLoFeasTree_ok_n2 : MflConj39Ray.bankOK rLoQ bankLoFeasTree_n2 = true := by
  simp only [bankLoFeasTree_n2, MflConj39Ray.bankOK, Bool.and_eq_true]
  exact ⟨bankLoFeasTree_ok_l0, bankLoFeasTree_ok_l1⟩

private def bankLoFeasTree_l3 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-146188283) : ℚ) / 256916332740608, a0 := (97090091 : ℚ) / 195570920, a1 := (85103124 : ℚ) / 169021303, e0A := (131620217 : ℚ) / 265956754, e0B := 0, e1A := (3027997 : ℚ) / 5995803, e1B := (15120 : ℚ) / 137862017 } [
  ⟨(1 : ℚ) / 2, (228687683768143 : ℚ) / 281474976710656, (52769397882049 : ℚ) / 281474976710656, (25168322261965 : ℚ) / 140737488355328, (57780270124831 : ℚ) / 70368744177664, (273046549689687 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (229017517777771 : ℚ) / 281474976710656, (52447745472955 : ℚ) / 281474976710656, (6331387561897 : ℚ) / 35184372088832, (57703605475205 : ℚ) / 70368744177664, (222648855588955 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (229183460105333 : ℚ) / 281474976710656, (52284994814227 : ℚ) / 281474976710656, (12702756976389 : ℚ) / 70368744177664, (230657570105861 : ℚ) / 281474976710656, (84741532530237 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (114647237774419 : ℚ) / 140737488355328, (6521970640875 : ℚ) / 35184372088832, (50918673029371 : ℚ) / 281474976710656, (57637914103305 : ℚ) / 70368744177664, (107899583135939 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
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







private def bankHiFeasTree_l0 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-634706147) : ℚ) / 559884298878976, a0 := (45585217 : ℚ) / 91857279, a1 := (48777815 : ℚ) / 96841688, e0A := (118595991 : ℚ) / 240009143, e0B := 0, e1A := (27466431 : ℚ) / 54307265, e1B := (27925 : ℚ) / 197470648 } [
  ⟨(1 : ℚ) / 4, (229627635602241 : ℚ) / 281474976710656, (51819712533819 : ℚ) / 281474976710656, (48832621326779 : ℚ) / 281474976710656, (58153995164663 : ℚ) / 70368744177664, (279421847538723 : ℚ) / 281474976710656, (279267295749035 : ℚ) / 281474976710656⟩,
  ⟨(1 : ℚ) / 2, (114964507512447 : ℚ) / 140737488355328, (51528021984001 : ℚ) / 281474976710656, (49115608876855 : ℚ) / 281474976710656, (116171044292057 : ℚ) / 140737488355328, (131071176984157 : ℚ) / 140737488355328, (260934287054607 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (115078275117609 : ℚ) / 140737488355328, (6413305973985 : ℚ) / 35184372088832, (49331795901369 : ℚ) / 281474976710656, (232131564326577 : ℚ) / 281474976710656, (235222801368691 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (230308970787563 : ℚ) / 281474976710656, (51157360432591 : ℚ) / 281474976710656, (12369464413291 : ℚ) / 70368744177664, (57997174104585 : ℚ) / 70368744177664, (6500610617665 : ℚ) / 8796093022208, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (115230992956533 : ℚ) / 140737488355328, (51007153473299 : ℚ) / 281474976710656, (3101594164121 : ℚ) / 17592186044416, (231843756828557 : ℚ) / 281474976710656, (84624495195369 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (28826950586021 : ℚ) / 35184372088832, (25427903433447 : ℚ) / 140737488355328, (49774776183917 : ℚ) / 281474976710656, (231696694797609 : ℚ) / 281474976710656, (13341802774485 : ℚ) / 35184372088832, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankHiFeasTree_ok_l0 : MflConj39Ray.bankOK rHiQ bankHiFeasTree_l0 = true := by
  decide +kernel

private def bankHiFeasTree_l1 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-1532307017) : ℚ) / 4034272595804160, a0 := (99862313 : ℚ) / 200987775, a1 := (133236397 : ℚ) / 264830122, e0A := (34516797 : ℚ) / 69658411, e0B := 0, e1A := (110090122 : ℚ) / 218252175, e1B := (6819 : ℚ) / 77357905 } [
  ⟨(1 : ℚ) / 2, (115034777749597 : ℚ) / 140737488355328, (401494547759 : ℚ) / 2199023255552, (6156109900347 : ℚ) / 35184372088832, (58053110249955 : ℚ) / 70368744177664, (68248912067733 : ℚ) / 70368744177664, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (28788397729851 : ℚ) / 35184372088832, (51159113352879 : ℚ) / 281474976710656, (49476137494905 : ℚ) / 281474976710656, (7249699435423 : ℚ) / 8796093022208, (234862607386855 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (230402630586897 : ℚ) / 281474976710656, (25532741898985 : ℚ) / 140737488355328, (49568111038271 : ℚ) / 281474976710656, (231900161275031 : ℚ) / 281474976710656, (207637359569179 : ℚ) / 281474976710656, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (115249155034503 : ℚ) / 140737488355328, (25485708125133 : ℚ) / 140737488355328, (49660708008745 : ℚ) / 281474976710656, (231809124232565 : ℚ) / 281474976710656, (168992003763153 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (115297111231089 : ℚ) / 140737488355328, (50876905849321 : ℚ) / 281474976710656, (24876968267951 : ℚ) / 140737488355328, (231717258390271 : ℚ) / 281474976710656, (107056328277583 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankHiFeasTree_ok_l1 : MflConj39Ray.bankOK rHiQ bankHiFeasTree_l1 = true := by
  decide +kernel

private def bankHiFeasTree_n2 : MflConj39Ray.Bank := MflConj39Ray.Bank.node bankHiFeasTree_l0 bankHiFeasTree_l1
private theorem bankHiFeasTree_ok_n2 : MflConj39Ray.bankOK rHiQ bankHiFeasTree_n2 = true := by
  simp only [bankHiFeasTree_n2, MflConj39Ray.bankOK, Bool.and_eq_true]
  exact ⟨bankHiFeasTree_ok_l0, bankHiFeasTree_ok_l1⟩

private def bankHiFeasTree_l3 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-404894599) : ℚ) / 625127687454720, a0 := (97090091 : ℚ) / 195570920, a1 := (85103124 : ℚ) / 169021303, e0A := (131620217 : ℚ) / 265956754, e0B := 0, e1A := (70346858 : ℚ) / 139295473, e1B := (15120 : ℚ) / 137862017 } [
  ⟨(1 : ℚ) / 2, (114959230575627 : ℚ) / 140737488355328, (6442283867739 : ℚ) / 35184372088832, (49105634753337 : ℚ) / 281474976710656, (116175887270881 : ℚ) / 140737488355328, (8532997652069 : ℚ) / 8796093022208, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (230193257725379 : ℚ) / 281474976710656, (6408823960305 : ℚ) / 35184372088832, (24683440094623 : ℚ) / 140737488355328, (116048646883689 : ℚ) / 140737488355328, (58783869779679 : ℚ) / 70368744177664, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (115151854684307 : ℚ) / 140737488355328, (25581257839547 : ℚ) / 140737488355328, (49472798949359 : ℚ) / 281474976710656, (231993653040387 : ℚ) / 281474976710656, (26005112796645 : ℚ) / 35184372088832, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (230414470517729 : ℚ) / 281474976710656, (51053854850007 : ℚ) / 281474976710656, (49579547686879 : ℚ) / 281474976710656, (231888928422821 : ℚ) / 281474976710656, (5299481952945 : ℚ) / 8796093022208, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (57631386138591 : ℚ) / 70368744177664, (12736150420763 : ℚ) / 70368744177664, (24843569464877 : ℚ) / 140737488355328, (231783100838113 : ℚ) / 281474976710656, (108080018109303 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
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

def shard_255 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (125 : ℚ) / 2048
    c₀b := (63 : ℚ) / 1024
    c₁a := (131 : ℚ) / 2048
    c₁b := (33 : ℚ) / 512
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S255
