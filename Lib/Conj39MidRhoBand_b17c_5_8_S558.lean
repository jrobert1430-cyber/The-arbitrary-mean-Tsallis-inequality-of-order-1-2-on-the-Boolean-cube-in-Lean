import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S558 for b17c_5_8 (subband 3, [4027/65536, 1007/16384] × [1041/16384, 2083/32768]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S558

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub3



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-173775109) : ℚ) / 663662725431296, a0 := (29904731 : ℚ) / 60131541, a1 := (26460768 : ℚ) / 52642915, e0A := (37563650 : ℚ) / 75707177, e0B := 0, e1A := (99535479 : ℚ) / 197577863, e1B := (16509 : ℚ) / 238874663 } [
  ⟨(1 : ℚ) / 2, (57865777735995 : ℚ) / 70368744177664, (50001398962145 : ℚ) / 281474976710656, (48172835150245 : ℚ) / 281474976710656, (116645988928883 : ℚ) / 140737488355328, (34117189730733 : ℚ) / 35184372088832, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (231707732653377 : ℚ) / 281474976710656, (24880766564605 : ℚ) / 140737488355328, (24204126275103 : ℚ) / 140737488355328, (116530568046881 : ℚ) / 140737488355328, (111013679879445 : ℚ) / 140737488355328, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (7244706695947 : ℚ) / 8796093022208, (12410126782835 : ℚ) / 70368744177664, (48527535105433 : ℚ) / 281474976710656, (116471827320237 : ℚ) / 140737488355328, (42087832504829 : ℚ) / 70368744177664, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (115956374951043 : ℚ) / 140737488355328, (24779705570515 : ℚ) / 140737488355328, (12151912971927 : ℚ) / 70368744177664, (232864551894887 : ℚ) / 281474976710656, (52939757378305 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-614067505) : ℚ) / 1998831357001728, a0 := (29904731 : ℚ) / 60131541, a1 := (26460768 : ℚ) / 52642915, e0A := (37563650 : ℚ) / 75707177, e0B := 0, e1A := (91074925 : ℚ) / 180783771, e1B := (16509 : ℚ) / 238874663 } [
  ⟨(1 : ℚ) / 2, (116347072580233 : ℚ) / 140737488355328, (48770147497243 : ℚ) / 281474976710656, (46941655895907 : ℚ) / 281474976710656, (234522956513547 : ℚ) / 281474976710656, (272945452455855 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (232897967200255 : ℚ) / 281474976710656, (12142616997201 : ℚ) / 70368744177664, (2946084903241 : ℚ) / 17592186044416, (117165615341333 : ℚ) / 140737488355328, (458249659821 : ℚ) / 549755813888, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (232979793319167 : ℚ) / 281474976710656, (6061253030691 : ℚ) / 35184372088832, (47216470299633 : ℚ) / 281474976710656, (234253455303677 : ℚ) / 281474976710656, (103636710691303 : ℚ) / 140737488355328, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (29132723927215 : ℚ) / 35184372088832, (24204624455841 : ℚ) / 140737488355328, (47296065143693 : ℚ) / 281474976710656, (29271880916749 : ℚ) / 35184372088832, (42109117635301 : ℚ) / 70368744177664, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (233143962922273 : ℚ) / 281474976710656, (48328138735947 : ℚ) / 281474976710656, (47376148610575 : ℚ) / 281474976710656, (117047999086539 : ℚ) / 140737488355328, (53017295208529 : ℚ) / 140737488355328, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.splitC1 ((4165 : ℚ) / 65536) (FastCoverTree.box4Interp ((4027 : ℚ) / 65536) ((1007 : ℚ) / 16384) ((1041 : ℚ) / 16384) ((4165 : ℚ) / 65536) 0 0 false) (FastCoverTree.box4Interp ((4027 : ℚ) / 65536) ((1007 : ℚ) / 16384) ((4165 : ℚ) / 65536) ((2083 : ℚ) / 32768) 0 0 false))

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((4027 : ℚ) / 65536) ((1007 : ℚ) / 16384) ((1041 : ℚ) / 16384) ((2083 : ℚ) / 32768) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((4027 : ℚ) / 65536) ((1007 : ℚ) / 16384) ((1041 : ℚ) / 16384) ((2083 : ℚ) / 32768) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((4027 : ℚ) / 65536) ((1007 : ℚ) / 16384) ((1041 : ℚ) / 16384) ((2083 : ℚ) / 32768) fastTree_0 fastTree_0_ok

def shard_558 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (4027 : ℚ) / 65536
    c₀b := (1007 : ℚ) / 16384
    c₁a := (1041 : ℚ) / 16384
    c₁b := (2083 : ℚ) / 32768
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S558
