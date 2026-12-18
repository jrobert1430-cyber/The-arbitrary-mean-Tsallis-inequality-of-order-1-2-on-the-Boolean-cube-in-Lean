import Lib.Conj39MidRhoRay
/-
  Parallel Fast Shard S397 for b17c_5_8 (subband 2, [4017/65536, 2009/32768] × [2087/32768, 261/4096]).
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import Lib.Conj39MidRhoFastShard
import Lib.Conj39MidRhoBand_b17c_5_8_Base

namespace MflConj39MidRhoBand_b17c_5_8_S397

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39MidRhoFastShard
open MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice
open MflConj39MidRhoBand_b17c_5_8_Base hiding rLoQ rHiQ
open MflConj39MidRhoBand_b17c_5_8_Base.Sub2



def bankLoFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-521776549) : ℚ) / 1027405187645440, a0 := (46922264 : ℚ) / 94442215, a1 := (133173827 : ℚ) / 264694499, e0A := (42160578 : ℚ) / 85089049, e0B := 0, e1A := (88503299 : ℚ) / 175447671, e1B := (9265 : ℚ) / 104164012 } [
  ⟨(1 : ℚ) / 2, (230062380747047 : ℚ) / 281474976710656, (6424786581783 : ℚ) / 35184372088832, (1538814226305 : ℚ) / 8796093022208, (232219089756357 : ℚ) / 281474976710656, (272998527334225 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (230348873314489 : ℚ) / 281474976710656, (51118242356227 : ℚ) / 281474976710656, (49516262059271 : ℚ) / 281474976710656, (231951047005661 : ℚ) / 281474976710656, (222388447511135 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (115246448748729 : ℚ) / 140737488355328, (12744185827511 : ℚ) / 70368744177664, (775866547579 : ℚ) / 4398046511104, (14488393141831 : ℚ) / 17592186044416, (169030369766785 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (115294603355859 : ℚ) / 140737488355328, (25440926803833 : ℚ) / 140737488355328, (24874525505705 : ℚ) / 140737488355328, (57930519421991 : ℚ) / 70368744177664, (107131618133299 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankLoFeasTree_ok : MflConj39Ray.bankOK rLoQ bankLoFeasTree = true := by
  decide +kernel



def bankHiFeasTree : MflConj39Ray.Bank := MflConj39Ray.Bank.ray { b := ((-284756271) : ℚ) / 499463017725952, a0 := (46922264 : ℚ) / 94442215, a1 := (133173827 : ℚ) / 264694499, e0A := (42160578 : ℚ) / 85089049, e0B := 0, e1A := (55093745 : ℚ) / 109217131, e1B := (9265 : ℚ) / 104164012 } [
  ⟨(1 : ℚ) / 2, (231293279457273 : ℚ) / 281474976710656, (50167105952773 : ℚ) / 281474976710656, (48010967424449 : ℚ) / 281474976710656, (233449914913989 : ℚ) / 281474976710656, (273007332345909 : ℚ) / 281474976710656, (272536974293623 : ℚ) / 281474976710656⟩,
  ⟨(3 : ℚ) / 4, (115789946232307 : ℚ) / 140737488355328, (24943531676435 : ℚ) / 140737488355328, (48284886183971 : ℚ) / 281474976710656, (116591136759565 : ℚ) / 140737488355328, (222439762242973 : ℚ) / 281474976710656, (219726333269661 : ℚ) / 281474976710656⟩,
  ⟨(7 : ℚ) / 8, (3620687239857 : ℚ) / 4398046511104, (49745548404745 : ℚ) / 281474976710656, (24211993843227 : ℚ) / 140737488355328, (58261414623003 : ℚ) / 70368744177664, (169125528087307 : ℚ) / 281474976710656, (20511123451091 : ℚ) / 35184372088832⟩,
  ⟨(1 : ℚ) / 1, (231820339540155 : ℚ) / 281474976710656, (49650640467207 : ℚ) / 281474976710656, (48517534801077 : ℚ) / 281474976710656, (232953517327121 : ℚ) / 281474976710656, (107304208253045 : ℚ) / 281474976710656, (12243643315297 : ℚ) / 35184372088832⟩]
theorem bankHiFeasTree_ok : MflConj39Ray.bankOK rHiQ bankHiFeasTree = true := by
  decide +kernel

def fastTree_0 : FastCoverTree :=
  (FastCoverTree.box4Interp ((4017 : ℚ) / 65536) ((2009 : ℚ) / 32768) ((2087 : ℚ) / 32768) ((261 : ℚ) / 4096) 0 0 false)

theorem fastTree_0_ok :
    fastCoverTree_ok bandBasis bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree ((4017 : ℚ) / 65536) ((2009 : ℚ) / 32768) ((2087 : ℚ) / 32768) ((261 : ℚ) / 4096) fastTree_0 = true := by
  decide +kernel

private theorem cov_fast_0 :
    RectDualCovered bandBasis rLoQ rHiQ ((4017 : ℚ) / 65536) ((2009 : ℚ) / 32768) ((2087 : ℚ) / 32768) ((261 : ℚ) / 4096) := by
  exact fastCoverTree_sound bandBasis rLoQ rHiQ bandConst 0 bankLoFeasTree.toDualBankTree 0 bankHiFeasTree.toDualBankTree bandConst_ok concav_ok bandBasis_powers_pos (MflConj39Ray.bank_sound rLo_nn rLo_le1 bankLoFeasTree_ok) (MflConj39Ray.bank_sound rHi_nn rHi_le1 bankHiFeasTree_ok) ((4017 : ℚ) / 65536) ((2009 : ℚ) / 32768) ((2087 : ℚ) / 32768) ((261 : ℚ) / 4096) fastTree_0 fastTree_0_ok

def shard_397 : CertifiedShard bandBasis rLoQ rHiQ :=
  { c₀a := (4017 : ℚ) / 65536
    c₀b := (2009 : ℚ) / 32768
    c₁a := (2087 : ℚ) / 32768
    c₁b := (261 : ℚ) / 4096
    cov := cov_fast_0 }

end MflConj39MidRhoBand_b17c_5_8_S397
