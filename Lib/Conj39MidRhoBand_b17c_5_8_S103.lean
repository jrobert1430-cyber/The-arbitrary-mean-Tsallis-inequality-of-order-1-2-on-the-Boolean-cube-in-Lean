import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S103 for b17c_5_8 (subband 0, [4027/65536, 1007/16384] × [1041/16384, 2083/32768]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S103

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub0



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-206965479) : ℚ) / 798292266975232, a0 := (74533681 : ℚ) / 149915307, a1 := (83470933 : ℚ) / 166013688, e0A := (109534071 : ℚ) / 220844197, e0B := 0, e1A := (78623313 : ℚ) / 156008620, e1B := (14360 : ℚ) / 206381741 } [
  ⟨(1 : ℚ) / 2, (113860283079379 : ℚ) / 140737488355328, (6717932854917 : ℚ) / 35184372088832, (51819098102123 : ℚ) / 281474976710656, (14352827105325 : ℚ) / 17592186044416, (272935381432279 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (3562089794277 : ℚ) / 4398046511104, (6686898642291 : ℚ) / 35184372088832, (6507894692537 : ℚ) / 35184372088832, (57351475801751 : ℚ) / 70368744177664, (222027405925753 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (57025234031157 : ℚ) / 70368744177664, (53369924507897 : ℚ) / 281474976710656, (13046690559655 : ℚ) / 70368744177664, (57321042191503 : ℚ) / 70368744177664, (84185261578999 : ℚ) / 140737488355328, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (114092977066075 : ℚ) / 140737488355328, (53285989743963 : ℚ) / 281474976710656, (26134880290455 : ℚ) / 140737488355328, (114601113942777 : ℚ) / 140737488355328, (105947676552139 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-1310747783) : ℚ) / 4257775144140800, a0 := (74533681 : ℚ) / 149915307, a1 := (83470933 : ℚ) / 166013688, e0A := (109534071 : ℚ) / 220844197, e0B := 0, e1A := (37312031 : ℚ) / 74036584, e1B := (14360 : ℚ) / 206381741 } [
  ⟨(1 : ℚ) / 2, (228951617800413 : ℚ) / 281474976710656, (52512205411843 : ℚ) / 281474976710656, (25293955571259 : ℚ) / 140737488355328, (230876230469759 : ℚ) / 281474976710656, (272942528732543 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(5 : ℚ) / 8, (14322660246261 : ℚ) / 17592186044416, (26152761717649 : ℚ) / 140737488355328, (50790824948527 : ℚ) / 281474976710656, (115338708856213 : ℚ) / 140737488355328, (234618150676785 : ℚ) / 281474976710656, (116361373228765 : ℚ) / 140737488355328⟩,
  ⟨(3 : ℚ) / 4, (229247253892531 : ℚ) / 281474976710656, (52222261579965 : ℚ) / 281474976710656, (50872820550747 : ℚ) / 281474976710656, (57649201181039 : ℚ) / 70368744177664, (207271884145381 : ℚ) / 281474976710656, (102201365360109 : ℚ) / 140737488355328⟩,
  ⟨(7 : ℚ) / 8, (229332124029589 : ℚ) / 281474976710656, (3258666140831 : ℚ) / 17592186044416, (25477649251285 : ℚ) / 140737488355328, (230515557825807 : ℚ) / 281474976710656, (21055991722773 : ℚ) / 35184372088832, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (57354293960451 : ℚ) / 70368744177664, (13013677534969 : ℚ) / 70368744177664, (51038264277267 : ℚ) / 281474976710656, (115216834314439 : ℚ) / 140737488355328, (26522300449625 : ℚ) / 70368744177664, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((4027 : ℚ) / 65536) ((1007 : ℚ) / 16384) ((1041 : ℚ) / 16384) ((2083 : ℚ) / 32768) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((4027 : ℚ) / 65536) ((1007 : ℚ) / 16384) ((1041 : ℚ) / 16384) ((2083 : ℚ) / 32768) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((4027 : ℚ) / 65536) ((1007 : ℚ) / 16384) ((1041 : ℚ) / 16384) ((2083 : ℚ) / 32768) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((4027 : ℚ) / 65536) ((1007 : ℚ) / 16384) ((1041 : ℚ) / 16384) ((2083 : ℚ) / 32768) fastTree_0 fastTree_0_ok

def shard_103 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (4027 : ℚ) / 65536
    c₀b := (1007 : ℚ) / 16384
    c₁a := (1041 : ℚ) / 16384
    c₁b := (2083 : ℚ) / 32768
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S103
