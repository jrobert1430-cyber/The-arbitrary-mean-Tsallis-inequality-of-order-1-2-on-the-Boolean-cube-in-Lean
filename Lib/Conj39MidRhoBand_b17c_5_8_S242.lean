import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S242 for b17c_5_8 (subband 1, [2007/32768, 251/4096] × [261/4096, 1045/16384]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S242

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub1





private def bankLoFeasTree_l0 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-539715523) : ℚ) / 1014685767827456, a0 := (71190541 : ℚ) / 143347748, a1 := (108230507 : ℚ) / 215030056, e0A := (43037821 : ℚ) / 86909095, e0B := 0, e1A := (70004447 : ℚ) / 138700131, e1B := (24215 : ℚ) / 257828648 } [
  ⟨(1 : ℚ) / 2, (57190036023255 : ℚ) / 70368744177664, (52698942890745 : ℚ) / 281474976710656, (50405340389133 : ℚ) / 281474976710656, (57763571439421 : ℚ) / 70368744177664, (68254552411751 : ℚ) / 70368744177664, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (229062596660293 : ℚ) / 281474976710656, (52403595278031 : ℚ) / 281474976710656, (12673607566197 : ℚ) / 70368744177664, (230771984777395 : ℚ) / 281474976710656, (111255141971481 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (57303671037517 : ℚ) / 70368744177664, (6531787681437 : ℚ) / 35184372088832, (6355156347721 : ℚ) / 35184372088832, (115313930446695 : ℚ) / 140737488355328, (169267195328483 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (14332275032943 : ℚ) / 17592186044416, (26077079755321 : ℚ) / 140737488355328, (198984354821 : ℚ) / 1099511627776, (230530645183545 : ℚ) / 281474976710656, (53789811444519 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankLoFeasTree_ok_l0 : MflConj39Ray.bankOK rLoQ bankLoFeasTree_l0 = true := by
  decide +kernel

private def bankLoFeasTree_l1 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-479706017) : ℚ) / 938909517217792, a0 := (128523523 : ℚ) / 258720248, a1 := (132404227 : ℚ) / 263129264, e0A := (116125693 : ℚ) / 234408392, e0B := 0, e1A := (126813207 : ℚ) / 251349191, e1B := (17439 : ℚ) / 191425342 } [
  ⟨(1 : ℚ) / 2, (114404252384599 : ℚ) / 140737488355328, (52651855695151 : ℚ) / 281474976710656, (12612827237889 : ℚ) / 70368744177664, (57752381918927 : ℚ) / 70368744177664, (272999204035501 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (14318688391091 : ℚ) / 17592186044416, (26183947199949 : ℚ) / 140737488355328, (25364748699425 : ℚ) / 140737488355328, (115368803890317 : ℚ) / 140737488355328, (111198955973901 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (114622531669677 : ℚ) / 140737488355328, (52224417254845 : ℚ) / 281474976710656, (12717673957641 : ℚ) / 70368744177664, (230598895614245 : ℚ) / 281474976710656, (169056385218689 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (114671364344879 : ℚ) / 140737488355328, (52128200282373 : ℚ) / 281474976710656, (25482813009827 : ℚ) / 140737488355328, (230505373164281 : ℚ) / 281474976710656, (53596698701023 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankLoFeasTree_ok_l1 : MflConj39Ray.bankOK rLoQ bankLoFeasTree_l1 = true := by
  decide +kernel

def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.node bankLoFeasTree_l0 bankLoFeasTree_l1
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  simp only [bankLoFeasTree, MflConj39Ray.bankOK, Bool.and_eq_true]
  exact ⟨bankLoFeasTree_ok_l0, bankLoFeasTree_ok_l1⟩





private def bankHiFeasTree_l0 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-667116631) : ℚ) / 1109240093605888, a0 := (71190541 : ℚ) / 143347748, a1 := (108230507 : ℚ) / 215030056, e0A := (43037821 : ℚ) / 86909095, e0B := 0, e1A := (107309374 : ℚ) / 212612723, e1B := (24215 : ℚ) / 257828648 } [
  ⟨(1 : ℚ) / 2, (114995499778777 : ℚ) / 140737488355328, (51467777568509 : ℚ) / 281474976710656, (49174283550777 : ℚ) / 281474976710656, (58071265272343 : ℚ) / 70368744177664, (273027079387899 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (230293581259767 : ℚ) / 281474976710656, (3198277350929 : ℚ) / 17592186044416, (49463064453697 : ℚ) / 281474976710656, (232003189375655 : ℚ) / 281474976710656, (111281073282447 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (230445740084335 : ℚ) / 281474976710656, (51023126876213 : ℚ) / 281474976710656, (49609781783935 : ℚ) / 281474976710656, (231859217981517 : ℚ) / 281474976710656, (169363554818841 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (230547506640277 : ℚ) / 281474976710656, (6365370703621 : ℚ) / 35184372088832, (12427119236157 : ℚ) / 70368744177664, (231762079589689 : ℚ) / 281474976710656, (107754340326035 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
private theorem bankHiFeasTree_ok_l0 : MflConj39Ray.bankOK rHiQ bankHiFeasTree_l0 = true := by
  decide +kernel

private def bankHiFeasTree_l1 : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-608761751) : ℚ) / 1057996033490944, a0 := (128523523 : ℚ) / 258720248, a1 := (132404227 : ℚ) / 263129264, e0A := (116125693 : ℚ) / 234408392, e0B := 0, e1A := (85685491 : ℚ) / 169832425, e1B := (17439 : ℚ) / 191425342 } [
  ⟨(1 : ℚ) / 2, (230039407695267 : ℚ) / 281474976710656, (51420668016311 : ℚ) / 281474976710656, (3076263761055 : ℚ) / 17592186044416, (29030044592435 : ℚ) / 35184372088832, (273007734559009 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (28791254565429 : ℚ) / 35184372088832, (12784178351235 : ℚ) / 70368744177664, (12374530958489 : ℚ) / 70368744177664, (57992208263203 : ℚ) / 70368744177664, (111223862806847 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (230476151469541 : ℚ) / 281474976710656, (12748305113919 : ℚ) / 70368744177664, (24819613700467 : ℚ) / 140737488355328, (231830261290727 : ℚ) / 281474976710656, (169148908647625 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (57643465781477 : ℚ) / 70368744177664, (25448492772999 : ℚ) / 140737488355328, (49734112750367 : ℚ) / 281474976710656, (231736809892841 : ℚ) / 281474976710656, (107361416707427 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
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

def shard_242 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (2007 : ℚ) / 32768
    c₀b := (251 : ℚ) / 4096
    c₁a := (261 : ℚ) / 4096
    c₁b := (1045 : ℚ) / 16384
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S242
