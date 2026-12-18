/-
  Conjecture 3.9 Regime III — Bridge & Cell Assembly Soundness (`[33/50, 9/10]`).

  Contains:
    1. `mkRealCellIII`: exact rational-endpoint `CellIII` from `CellParams` and `[lo, hi]`.
    2. `cellBridgeOk` + soundness helpers (`cellSaneIII_of_ok`, `mkCP_sound_of_ok`,
       `mkCP2D_sound_of_ok`, `linkageCellIII_of_ok`, `bCoefsSound_of_ok`, `s4MonoSound_of_ok`).
    3. Standalone predicate bridges:
       - `lamPos_of_tree` (`predLamPos` + `verifySplitTree1D`)
       - `rootMonoIII_of_predS5` (`predS5` -> `RootMonoIII`)
       - `profilePosIII_of_tree` (`predS2` + `verifySplitTree1D` -> `ProfilePosIII`)
       - `conj39BridgeIII_of_tree` (`predConj39` + `verifySplitTree1D` -> `Conj39BridgeIII`)
       - `pairInequalityIII_of_cases` (Cases 1–3 -> `PairInequalityIII`)
    4. Cell assembly theorems for `Conj39RegimeIII.lean`:
       - `cellCondsIII_of_certs_2d`, `conj39At_interval_of_certs_2d` (Cells 0–5)
       - `cellCondsIII_of_certs_cell6`, `conj39At_interval_of_certs_cell6` (Cell 6: 3D Case 3)
       - `cellCondsIII_of_certs_cell7`, `conj39At_interval_of_certs_cell7` (Cell 7: 3D Cases 2 & 3)

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39RegimeIIIS1Case1Fast
import Lib.Conj39RegimeIIIS1Case2Fast
import Lib.Conj39RegimeIIIS1Case3Fast
import Lib.Conj39RegimeIIIS3
import Lib.Conj39RegimeIIIS4

namespace MflConj39RegimeIIIBridge

open MflConj39 (Conj39At)
open MflKernelCert MflConj39RegimeIII MflRegimeCertSound
open MflConj39RegimeIIIADSound MflConj39RegimeIIIFastHelpers MflConj39RegimeIIIStep1
open MflConj39RegimeIIIS1Case1 MflConj39RegimeIIIS1Case1Fast
open MflConj39RegimeIIIS1Case2Fast MflConj39RegimeIIIS1Case3Fast
open MflConj39RegimeIIIS3 MflConj39RegimeIIIS4
open QStab QStab.Sec9

universe u

/-! ### 1. Basic `Ball48` Helpers (`ofInt`, `centerVal`, `rOfRho`, `bROfRho`, `hornerBall`) -/

private lemma s48_pos_r : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
private lemma s48_ne_zero_r : (S48 : ℝ) ≠ 0 := ne_of_gt s48_pos_r

private lemma ofInt_ok_eq_true (n : Int) (h : n = 0 ∨ n = 1 ∨ n = 2) :
    (Ball48.ofInt n).ok = true := by
  rcases h with rfl | rfl | rfl <;> rfl

private lemma ofInt1_contains : (Ball48.ofInt 1).contains (1 : ℝ) := by
  simpa using Ball48.ofInt_sound 1 (by decide +kernel)

private lemma ofInt2_contains : (Ball48.ofInt 2).contains (2 : ℝ) := by
  simpa using Ball48.ofInt_sound 2 (by decide +kernel)

lemma contains_centerVal_of_ok {b : Ball48} (hok : b.ok = true) :
    b.contains b.centerVal := by
  rw [Ball48.contains_iff_abs]
  refine ⟨hok, ?_⟩
  have hEq : b.centerVal * (S48 : ℝ) - ((b.mid : ℝ) - (O48 : ℝ)) = 0 := by
    unfold Ball48.centerVal
    rw [div_mul_cancel₀ _ s48_ne_zero_r]
    ring
  rw [hEq, abs_zero]
  exact Nat.cast_nonneg _

private lemma centerVal_two_mul_of_nat_eq {g l : Ball48}
    (heq : Nat.beq (g.mid + O48) (2 * l.mid) = true) :
    g.centerVal = 2 * l.centerVal := by
  have hnat : g.mid + O48 = 2 * l.mid := Nat.eq_of_beq_eq_true heq
  have hr : (g.mid : ℝ) + (O48 : ℝ) = 2 * (l.mid : ℝ) := by exact_mod_cast hnat
  have hsub : (g.mid : ℝ) - (O48 : ℝ) = 2 * ((l.mid : ℝ) - (O48 : ℝ)) := by linarith
  unfold Ball48.centerVal
  rw [hsub]
  ring

lemma rOfRho_ok_rho {rho : Ball48} (hok : (rOfRho rho).ok = true) : rho.ok = true := by
  unfold rOfRho at hok
  have h1 := Ball48.ok_of_sqrt hok
  have h3 := (Ball48.ok_of_add h1).2
  have h4 := Ball48.ok_of_sqrt h3
  have h5 := (Ball48.ok_of_sub h4).2
  exact Ball48.ok_of_sq h5

lemma rOfRho_sound {rho : Ball48} {ρ : ℝ}
    (hrho : rho.contains ρ) (hok : (rOfRho rho).ok = true) :
    (rOfRho rho).contains (Spec.D ρ) := by
  unfold rOfRho at hok ⊢
  have h1 := Ball48.ok_of_sqrt hok
  have h3 := (Ball48.ok_of_add h1).2
  have h4 := Ball48.ok_of_sqrt h3
  have h5 := (Ball48.ok_of_sub h4).2
  have esq : (Ball48.sq rho).contains (ρ ^ 2) := by
    rw [sq]; exact Ball48.sq_sound hrho h5
  have esub := Ball48.sub_sound ofInt1_contains esq h4
  have esqrt2 := (Ball48.sqrt_sound esub h3).2
  have eadd := Ball48.add_sound ofInt1_contains esqrt2 h1
  exact (Ball48.sqrt_sound eadd hok).2

lemma psi0OfRho_sound {rho : Ball48} {ρ : ℝ}
    (hrho : rho.contains ρ) (hok : (psi0OfRho rho).ok = true) :
    (psi0OfRho rho).contains (psi ρ) := by
  unfold psi0OfRho at hok ⊢
  have h1 := (Ball48.ok_of_sub hok).1
  have hr := rOfRho_sound hrho h1
  unfold psi
  exact Ball48.sub_sound hr ofInt1_contains hok

lemma bROfRho_sound {rho : Ball48} {ρ : ℝ}
    (hrho : rho.contains ρ) (hok : (bROfRho rho).ok = true) :
    (bROfRho rho).contains (Spec.D ρ) := by
  unfold bROfRho at hok ⊢
  have hsqrt1 := bSqrt_ok hok
  have hadd1 := bAdd_ok hsqrt1
  have hsqrt2 := bSqrt_ok hadd1.2
  have hsub2 := bSub_ok hsqrt2
  have esq : (bSq rho).contains (ρ ^ 2) := by
    rw [sq]; exact bSq_sound hrho hsub2.2
  have esub := bSub_sound b1_contains esq hsqrt2
  have esqrt2 := (bSqrt_sound esub hadd1.2).2
  have eadd := bAdd_sound b1_contains esqrt2 hsqrt1
  exact (bSqrt_sound eadd hok).2

private lemma hornerBall_ok {cs : List Ball48} {x : Ball48}
    (hok : (hornerBall cs x).ok = true) : ∀ b ∈ cs, b.ok = true := by
  induction cs with
  | nil => intro _ hb; simp at hb
  | cons c cs ih =>
    simp only [hornerBall, List.foldr_cons] at hok ⊢
    have ⟨hmul, hc_ok⟩ := Ball48.ok_of_add hok
    have hacc := (Ball48.ok_of_mul hmul).1
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hc_ok
    · exact ih hacc b hb'

private lemma hornerBall_sound {cs : List Ball48} {rs : List ℝ} {xb : Ball48} {x : ℝ}
    (hcs : List.Forall₂ Ball48.contains cs rs) (hx : xb.contains x)
    (hok : (hornerBall cs xb).ok = true) :
    (hornerBall cs xb).contains (evalPolyL rs x) := by
  induction hcs with
  | nil => simpa [hornerBall, evalPolyL] using Ball48.ofInt_sound 0 (by decide +kernel)
  | cons hhead htail ih =>
    simp only [hornerBall, List.foldr_cons] at hok ⊢
    have hadd := (Ball48.ok_of_add hok).1
    have hmul := (Ball48.ok_of_mul hadd).1
    have hrec := Ball48.add_sound (Ball48.mul_sound (ih hmul) hx hadd) hhead hok
    simpa [hornerBall, evalPolyL, mul_comm, add_comm] using hrec

/-! ### 2. `Spec.D` Monotonicity and `InCellIII` / `mkRealCellIII` -/

lemma specD_antitone {ρ₁ ρ₂ : ℝ} (h0 : 0 ≤ ρ₁) (h12 : ρ₁ ≤ ρ₂) (_h2 : ρ₂ ≤ 1) :
    Spec.D ρ₂ ≤ Spec.D ρ₁ := by
  unfold Spec.D
  apply Real.sqrt_le_sqrt
  apply add_le_add_right
  apply Real.sqrt_le_sqrt
  nlinarith

lemma specD_strictAnti {ρ₁ ρ₂ : ℝ} (h0 : 0 ≤ ρ₁) (h12 : ρ₁ < ρ₂) (h2 : ρ₂ ≤ 1) :
    Spec.D ρ₂ < Spec.D ρ₁ := by
  unfold Spec.D
  apply Real.sqrt_lt_sqrt (by positivity)
  apply add_lt_add_right
  have hsq : ρ₁ ^ 2 < ρ₂ ^ 2 := by nlinarith
  have hnn : 0 ≤ 1 - ρ₂ ^ 2 := by nlinarith
  exact Real.sqrt_lt_sqrt hnn (by linarith)

lemma one_lt_specD {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : 1 < Spec.D ρ := by
  unfold Spec.D
  have hpos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hpos
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (1 + Real.sqrt (1 - ρ ^ 2)) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)

/-- Exact rational-endpoint `CellIII` built from `CellParams` and `[lo, hi]`. -/
noncomputable def mkRealCellIII (cell : CellParams) (lo hi : ℝ) : CellIII where
  rhoLo := lo
  rhoHi := hi
  r0    := Spec.D hi
  r1    := Spec.D lo
  d0    := (1 - hi) / 2
  d1    := (1 - lo) / 2
  LG    := cell.LG.centerVal
  UG    := cell.UG.centerVal
  VG    := cell.VG.centerVal
  g0    := cell.g0.centerVal
  alpha := cell.alpha.centerVal
  Lam   := cell.Lambda.centerVal
  mu    := cell.mu.centerVal
  coefs := fun j => (cell.coefs.getD j.val b0).centerVal

lemma inCellIII_mkRealCellIII {cell : CellParams} {lo hi ρ : ℝ}
    (h0 : 0 < lo) (h1 : hi < 1) (hlo : lo ≤ ρ) (hhi : ρ ≤ hi) :
    InCellIII (mkRealCellIII cell lo hi) ρ := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le h0 hlo
  have hρ1 : ρ < 1 := lt_of_le_of_lt hhi h1
  refine ⟨hρ0, hρ1, hlo, hhi, ?_, ?_⟩
  · exact specD_antitone hρ0.le hhi h1.le
  · exact specD_antitone h0.le hlo hρ1.le

lemma linkageCellIII_mkRealCellIII (cell : CellParams) (lo hi : ℝ) :
    LinkageCellIII (mkRealCellIII cell lo hi) := by
  intro ρ hρ
  change (1 - hi) / 2 ≤ (1 - ρ) / 2 ∧ (1 - ρ) / 2 ≤ (1 - lo) / 2
  have hlo : lo ≤ ρ := hρ.2.2.1
  have hhi : ρ ≤ hi := hρ.2.2.2.1
  constructor <;> linarith

/-! ### 3. Standalone Predicate Soundness (`predLamPos`, `predS5`, `predS2`, `predConj39`) -/

theorem lamPos_of_pred {cell : CellParams} {c : CellIII}
    (hLG : cell.LG.contains c.LG) (hUG : cell.UG.contains c.UG) (hVG : cell.VG.contains c.VG)
    {bh : Ball48} {h : ℝ} (hh : bh.contains h)
    (hp : predLamPos cell bh = true) :
    0 < lamIII c.LG c.UG c.VG h := by
  unfold predLamPos at hp
  have hAdd1 := Ball48.ok_of_isPos hp
  have hMul1 := (Ball48.ok_of_add hAdd1).2
  have hAdd2 := (Ball48.ok_of_mul hMul1).2
  have hMul2 := (Ball48.ok_of_add hAdd2).2
  have b1 := Ball48.mul_sound hh hVG hMul2
  have b2 := Ball48.add_sound hUG b1 hAdd2
  have b3 := Ball48.mul_sound hh b2 hMul1
  have b4 := Ball48.add_sound hLG b3 hAdd1
  exact Ball48.isPos_sound hp b4

theorem lamPos_of_tree {cell : CellParams} {c : CellIII}
    (hLG : cell.LG.contains c.LG) (hUG : cell.UG.contains c.UG) (hVG : cell.VG.contains c.VG)
    (t : SplitTree1D)
    (ht : verifySplitTree1D (predLamPos cell) 0 1 1 1 t = true) :
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 → 0 < lamIII c.LG c.UG c.VG h := by
  have hall := verifySplitTree1D_sound (predLamPos cell) (fun h => 0 < lamIII c.LG c.UG c.VG h)
    (fun bh hp h hh => lamPos_of_pred hLG hUG hVG hh hp) 0 1 1 1 t ht
  intro h hh0 hh1
  exact hall h (by norm_num; linarith) (by norm_num; linarith)

theorem rootMonoIII_of_predS5 {cell : CellParams} {c : CellIII}
    (hLG_pos : 0 < c.LG) (hLam_pos : 0 < c.Lam) (hmu_nn : 0 ≤ c.mu)
    (hrhoLo : cell.rhoLo.contains c.rhoLo)
    (hLG : cell.LG.contains c.LG) (halpha : cell.alpha.contains c.alpha)
    (hLam : cell.Lambda.contains c.Lam) (hmu : cell.mu.contains c.mu)
    (alphaGeHalf : Bool)
    (hα : if alphaGeHalf then 1 / 2 ≤ c.alpha else c.alpha ≤ 1 / 2)
    (hs5 : predS5 cell alphaGeHalf = true) :
    RootMonoIII c := by
  unfold predS5 at hs5
  dsimp only at hs5
  have hSubGap := Ball48.ok_of_isPos hs5
  have ⟨hMulLhs, hMulRhs⟩ := Ball48.ok_of_sub hSubGap
  have hSubLam := (Ball48.ok_of_mul hMulLhs).2
  have ⟨hSStar, hSqrtRhs⟩ := Ball48.ok_of_mul hMulRhs
  have hSqR := (Ball48.ok_of_sub hSStar).1
  have hROk := Ball48.ok_of_sq hSqR
  have hMulLm := Ball48.ok_of_sqrt hSqrtRhs
  have bR : (rOfRho cell.rhoLo).contains (Spec.D c.rhoLo) := rOfRho_sound hrhoLo hROk
  have bSqR : (Ball48.sq (rOfRho cell.rhoLo)).contains ((Spec.D c.rhoLo) ^ 2) := by
    rw [sq]; exact Ball48.sq_sound bR hSqR
  have bSStar : (Ball48.sub (Ball48.sq (rOfRho cell.rhoLo)) (Ball48.ofInt 1)).contains ((Spec.D c.rhoLo) ^ 2 - 1) :=
    Ball48.sub_sound bSqR ofInt1_contains hSStar
  have bAMax : (if alphaGeHalf then cell.alpha else Ball48.sub (Ball48.ofInt 1) cell.alpha).contains
      (max c.alpha (1 - c.alpha)) := by
    cases alphaGeHalf
    · simp only [Bool.false_eq_true, ↓reduceIte] at hSubLam hα ⊢
      rw [max_eq_right (by linarith)]
      exact Ball48.sub_sound ofInt1_contains halpha (Ball48.ok_of_sub hSubLam).2
    · simp only [↓reduceIte] at hα ⊢
      rw [max_eq_left (by linarith)]
      exact halpha
  have bSubLam := Ball48.sub_sound hLam bAMax hSubLam
  have bLhs := Ball48.mul_sound hLG bSubLam hMulLhs
  have bMulLm := Ball48.mul_sound hLam hmu hMulLm
  have bSqrtLm := (Ball48.sqrt_sound bMulLm hSqrtRhs).2
  have bRhs := Ball48.mul_sound bSStar bSqrtLm hMulRhs
  have bGap := Ball48.sub_sound bLhs bRhs hSubGap
  have hgap := Ball48.isPos_sound hs5 bGap
  exact rootMonoIII_of_sStar hLG_pos hLam_pos hmu_nn hgap

private lemma PhatIII_eq_evalPolyL_of_coefs {cell : CellParams} {c : CellIII}
    (_hlen : cell.coefs.length = 14)
    (_hcoefs : ∀ j : Fin 14, c.coefs j = (cell.coefs.getD j.val b0).centerVal)
    (m : ℝ) :
    evalPolyL (1 :: List.ofFn fun j : Fin 14 => c.coefs j) m = PhatIII c m := by
  simp only [evalPolyL, evalPolyL_eq_sum, List.length_ofFn]
  have hsum : ∑ k ∈ Finset.range 14,
      (List.ofFn fun j : Fin 14 => c.coefs j).getD k 0 * m ^ k =
      ∑ j : Fin 14, c.coefs j * m ^ j.val := by
    symm
    refine Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_range.mpr j.isLt)
      (fun a _ b _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => ?_)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some]
  rw [hsum, Finset.mul_sum, PhatIII]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ']
  ring

theorem profilePosIII_of_tree {cell : CellParams} {c : CellIII}
    (hlen : cell.coefs.length = 14)
    (hcoefs : ∀ j : Fin 14, c.coefs j = (cell.coefs.getD j.val b0).centerVal)
    (t : SplitTree1D)
    (ht : verifySplitTree1D (predS2 cell) (-1) 1 1 1 t = true) :
    ProfilePosIII c := by
  have hall := verifySplitTree1D_sound (predS2 cell) (fun m => 0 < PhatIII c m) ?_ (-1) 1 1 1 t ht
  · intro m hm0 hm1
    exact hall m (by norm_num; linarith) (by norm_num; linarith)
  · intro bm hp m hm
    unfold predS2 at hp
    have hok := Ball48.ok_of_isPos hp
    have hc_ok : ∀ b ∈ cell.coefs, b.ok = true :=
      fun b hb => hornerBall_ok hok b (List.mem_cons_of_mem _ hb)
    have hlist : List.Forall₂ Ball48.contains (Ball48.ofInt 1 :: cell.coefs)
        (1 :: List.ofFn fun j : Fin 14 => c.coefs j) := by
      refine List.Forall₂.cons ofInt1_contains ?_
      refine List.forall₂_iff_get.mpr ⟨by simp [hlen], fun i h1 h2 => ?_⟩
      have hi14 : i < 14 := by simpa [hlen] using h1
      have hget : cell.coefs.getD i b0 = cell.coefs[i]'(by rw [hlen]; exact hi14) := by
        simp [List.getD_eq_getElem?_getD, hlen, hi14]
      simp only [List.get_eq_getElem, List.getElem_ofFn, hcoefs ⟨i, hi14⟩, hget]
      exact contains_centerVal_of_ok (hc_ok _ (List.getElem_mem _))
    have hval := hornerBall_sound hlist hm hok
    rw [PhatIII_eq_evalPolyL_of_coefs hlen hcoefs m] at hval
    exact Ball48.isPos_sound hp hval

private lemma buildQCoefs_sound_14 {coefs : List Ball48} {c : CellIII}
    (hlen : coefs.length = 14)
    (hcoefs : ∀ j : Fin 14, c.coefs j = (coefs.getD j.val b0).centerVal)
    (hc_ok : ∀ b ∈ coefs, b.ok = true)
    (hq_ok : ∀ b ∈ buildQCoefs (evenCoefs coefs), b.ok = true) :
    List.Forall₂ Ball48.contains (buildQCoefs (evenCoefs coefs))
      (List.ofFn fun k : Fin 8 => qcoefIII c k) := by
  rcases coefs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  have ok1 : x1.ok = true := hc_ok x1 (by simp)
  have ok3 : x3.ok = true := hc_ok x3 (by simp)
  have ok5 : x5.ok = true := hc_ok x5 (by simp)
  have ok7 : x7.ok = true := hc_ok x7 (by simp)
  have ok9 : x9.ok = true := hc_ok x9 (by simp)
  have ok11 : x11.ok = true := hc_ok x11 (by simp)
  have ok13 : x13.ok = true := hc_ok x13 (by simp)
  have h1 : c.coefs ⟨1, by omega⟩ = x1.centerVal := by simpa using hcoefs ⟨1, by omega⟩
  have h3 : c.coefs ⟨3, by omega⟩ = x3.centerVal := by simpa using hcoefs ⟨3, by omega⟩
  have h5 : c.coefs ⟨5, by omega⟩ = x5.centerVal := by simpa using hcoefs ⟨5, by omega⟩
  have h7 : c.coefs ⟨7, by omega⟩ = x7.centerVal := by simpa using hcoefs ⟨7, by omega⟩
  have h9 : c.coefs ⟨9, by omega⟩ = x9.centerVal := by simpa using hcoefs ⟨9, by omega⟩
  have h11 : c.coefs ⟨11, by omega⟩ = x11.centerVal := by simpa using hcoefs ⟨11, by omega⟩
  have h13 : c.coefs ⟨13, by omega⟩ = x13.centerVal := by simpa using hcoefs ⟨13, by omega⟩
  simp only [evenCoefs, buildQCoefs, buildQCoefs.go] at hq_ok ⊢
  have q0ok : (Ball48.sub (Ball48.ofInt 1) x1).ok = true := hq_ok _ (by simp)
  have q1ok : (Ball48.sub x1 x3).ok = true := hq_ok _ (by simp)
  have q2ok : (Ball48.sub x3 x5).ok = true := hq_ok _ (by simp)
  have q3ok : (Ball48.sub x5 x7).ok = true := hq_ok _ (by simp)
  have q4ok : (Ball48.sub x7 x9).ok = true := hq_ok _ (by simp)
  have q5ok : (Ball48.sub x9 x11).ok = true := hq_ok _ (by simp)
  have q6ok : (Ball48.sub x11 x13).ok = true := hq_ok _ (by simp)
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [qcoefIII, Fin.val_zero, Fin.val_succ, h1, h3, h5, h7, h9, h11, h13]
  refine List.Forall₂.cons (Ball48.sub_sound ofInt1_contains (contains_centerVal_of_ok ok1) q0ok) ?_
  refine List.Forall₂.cons (Ball48.sub_sound (contains_centerVal_of_ok ok1) (contains_centerVal_of_ok ok3) q1ok) ?_
  refine List.Forall₂.cons (Ball48.sub_sound (contains_centerVal_of_ok ok3) (contains_centerVal_of_ok ok5) q2ok) ?_
  refine List.Forall₂.cons (Ball48.sub_sound (contains_centerVal_of_ok ok5) (contains_centerVal_of_ok ok7) q3ok) ?_
  refine List.Forall₂.cons (Ball48.sub_sound (contains_centerVal_of_ok ok7) (contains_centerVal_of_ok ok9) q4ok) ?_
  refine List.Forall₂.cons (Ball48.sub_sound (contains_centerVal_of_ok ok9) (contains_centerVal_of_ok ok11) q5ok) ?_
  refine List.Forall₂.cons (Ball48.sub_sound (contains_centerVal_of_ok ok11) (contains_centerVal_of_ok ok13) q6ok) ?_
  exact List.Forall₂.cons (contains_centerVal_of_ok ok13) List.Forall₂.nil

private lemma QPolyIII_eq_evalPolyL (c : CellIII) (u : ℝ) :
    evalPolyL (List.ofFn fun k : Fin 8 => qcoefIII c k) u = QPolyIII c u := by
  simp only [evalPolyL_eq_sum, List.length_ofFn, QPolyIII]
  symm
  refine Finset.sum_bij (fun k _ => k.val) (fun k _ => Finset.mem_range.mpr k.isLt)
    (fun a _ b _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
    (fun k _ => ?_)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, ↓reduceDIte,
    Option.getD_some]

theorem conj39BridgeIII_of_tree {cell : CellParams} {c : CellIII}
    (hlen : cell.coefs.length = 14)
    (hcoefs : ∀ j : Fin 14, c.coefs j = (cell.coefs.getD j.val b0).centerVal)
    (hc_ok : ∀ b ∈ cell.coefs, b.ok = true)
    (hρBox : ∀ ρ : ℝ, c.rhoLo ≤ ρ → ρ ≤ c.rhoHi → cell.rhoBox.contains ρ)
    (t : SplitTree1D)
    (ht : verifySplitTree1D (predConj39 cell) 0 1 1 1 t = true) :
    Conj39BridgeIII c := by
  have hall := verifySplitTree1D_sound (predConj39 cell)
    (fun w => ∀ ρ : ℝ, c.rhoLo ≤ ρ → ρ ≤ c.rhoHi →
      0 < 1 - psi ρ * QPolyIII c (1 - w ^ 2) * (1 + w) * (Real.sqrt 2 + Real.sqrt (1 + w)))
    ?_ 0 1 1 1 t ht
  · intro ρ w hρ0 hρ1 hw0 hw1
    exact hall w (by norm_num; linarith) (by norm_num; linarith) ρ hρ0 hρ1
  · intro bw hp w hw ρ hρ0 hρ1
    unfold predConj39 at hp
    dsimp only at hp
    have hSub1 := Ball48.ok_of_isPos hp
    have hMulAll := (Ball48.ok_of_sub hSub1).2
    have ⟨hMulPQ, hDenom⟩ := Ball48.ok_of_mul hMulAll
    have ⟨hPsi0, hQVal⟩ := Ball48.ok_of_mul hMulPQ
    have hU : (Ball48.sub (Ball48.ofInt 1) (Ball48.sq bw)).ok = true := by
      unfold hornerBall at hQVal
      rcases hqlist : buildQCoefs (evenCoefs cell.coefs) with _ | ⟨q0, qs⟩
      · exfalso
        rcases hcc : cell.coefs with _ | ⟨x0, _ | ⟨x1, _⟩⟩ <;> simp [hcc, evenCoefs, buildQCoefs] at hqlist hlen
      · simp only [hqlist, List.foldr_cons] at hQVal
        exact (Ball48.ok_of_mul (Ball48.ok_of_add hQVal).1).2
    have hSqW := (Ball48.ok_of_sub hU).2
    have ⟨hOpw, hSqrts⟩ := Ball48.ok_of_mul hDenom
    have ⟨hSqrt2, hSqrtOpw⟩ := Ball48.ok_of_add hSqrts
    have bPsi := psi0OfRho_sound (hρBox ρ hρ0 hρ1) hPsi0
    have bSqW : (Ball48.sq bw).contains (w ^ 2) := by
      rw [sq]; exact Ball48.sq_sound hw hSqW
    have bU := Ball48.sub_sound ofInt1_contains bSqW hU
    have bQCoefs := buildQCoefs_sound_14 hlen hcoefs hc_ok (hornerBall_ok hQVal)
    have bQVal := hornerBall_sound bQCoefs bU hQVal
    rw [QPolyIII_eq_evalPolyL] at bQVal
    have bOpw := Ball48.add_sound ofInt1_contains hw hOpw
    have bSqrt2 := (Ball48.sqrt_sound ofInt2_contains hSqrt2).2
    have bSqrtOpw := (Ball48.sqrt_sound bOpw hSqrtOpw).2
    have bSqrts := Ball48.add_sound bSqrt2 bSqrtOpw hSqrts
    have bDenom := Ball48.mul_sound bOpw bSqrts hDenom
    have bPQ := Ball48.mul_sound bPsi bQVal hMulPQ
    have bProd := Ball48.mul_sound bPQ bDenom hMulAll
    have bGap := Ball48.sub_sound ofInt1_contains bProd hSub1
    have hpos := Ball48.isPos_sound hp bGap
    linarith

/-! ### 4. `(S1)` Three-Case Coverage (`pairInequalityIII_of_cases`) -/

theorem pairInequalityIII_of_cases {c : CellIII}
    (hc1 : ∀ δ u v : ℝ, c.d0 ≤ δ → δ ≤ c.d1 → 0 ≤ u → u < 1 → 0 < v → v ≤ 13 / 16 →
      0 < pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2) ∧
        4 * δ * (1 - δ) * c.mu * pairWIII c (v ^ 2 * u ^ 2) (v ^ 2) ^ 2 <
          pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2) *
            (pairSIII c (v ^ 2 * u ^ 2) (v ^ 2) + c.Lam * pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2)))
    (hc2 : ∀ δ u v : ℝ, c.d0 ≤ δ → δ ≤ c.d1 → 0 ≤ u → u < 1 → 0 < v → v ≤ 13 / 16 →
      0 < pairDIII c δ (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) ∧
        4 * δ * (1 - δ) * c.mu * pairWIII c (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) ^ 2 <
          pairDIII c δ (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) *
            (pairSIII c (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) +
              c.Lam * pairDIII c δ (1 - v ^ 2) (1 - v ^ 2 * u ^ 2)))
    (hc3 : ∀ δ l u : ℝ, c.d0 ≤ δ → δ ≤ c.d1 → 0 ≤ l → l ≤ 19 / 32 → 0 ≤ u → u ≤ 19 / 32 →
      l ^ 2 + u ^ 2 < 1 →
      0 < pairDIII c δ (l ^ 2) (1 - u ^ 2) ∧
        4 * δ * (1 - δ) * c.mu * pairWIII c (l ^ 2) (1 - u ^ 2) ^ 2 <
          pairDIII c δ (l ^ 2) (1 - u ^ 2) *
            (pairSIII c (l ^ 2) (1 - u ^ 2) + c.Lam * pairDIII c δ (l ^ 2) (1 - u ^ 2))) :
    PairInequalityIII c := by
  intro δ p0 p1 hd0 hd1 hp0 hp01 hp1
  by_cases h1 : p1 ≤ 169 / 256
  · have hp1_pos : 0 < p1 := lt_of_le_of_lt hp0 hp01
    set v : ℝ := Real.sqrt p1
    set u : ℝ := Real.sqrt (p0 / p1)
    have hv0 : 0 < v := Real.sqrt_pos.mpr hp1_pos
    have hv13 : v ≤ 13 / 16 := by
      calc v = Real.sqrt p1 := rfl
        _ ≤ Real.sqrt ((13 / 16 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 13 / 16 := Real.sqrt_sq (by norm_num)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hu1 : u < 1 := by
      have hdiv : p0 / p1 < 1 := (div_lt_one hp1_pos).mpr hp01
      calc u = Real.sqrt (p0 / p1) := rfl
        _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg hp0 hp1_pos.le) hdiv
        _ = 1 := Real.sqrt_one
    have hv2 : v ^ 2 = p1 := Real.sq_sqrt hp1_pos.le
    have hvu2 : v ^ 2 * u ^ 2 = p0 := by
      rw [hv2, Real.sq_sqrt (div_nonneg hp0 hp1_pos.le)]
      field_simp [hp1_pos.ne']
    have hres := hc1 δ u v hd0 hd1 hu0 hu1 hv0 hv13
    rwa [hvu2, hv2] at hres
  · by_cases h2 : 87 / 256 ≤ p0
    · have h1mp0_pos : 0 < 1 - p0 := by linarith
      set v : ℝ := Real.sqrt (1 - p0)
      set u : ℝ := Real.sqrt ((1 - p1) / (1 - p0))
      have hv0 : 0 < v := Real.sqrt_pos.mpr h1mp0_pos
      have hv13 : v ≤ 13 / 16 := by
        calc v = Real.sqrt (1 - p0) := rfl
          _ ≤ Real.sqrt ((13 / 16 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 13 / 16 := Real.sqrt_sq (by norm_num)
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have hu1 : u < 1 := by
        have hdiv : (1 - p1) / (1 - p0) < 1 := (div_lt_one h1mp0_pos).mpr (by linarith)
        calc u = Real.sqrt ((1 - p1) / (1 - p0)) := rfl
          _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg (by linarith) h1mp0_pos.le) hdiv
          _ = 1 := Real.sqrt_one
      have hv2 : 1 - v ^ 2 = p0 := by rw [Real.sq_sqrt h1mp0_pos.le]; ring
      have hvu2 : 1 - v ^ 2 * u ^ 2 = p1 := by
        rw [Real.sq_sqrt h1mp0_pos.le, Real.sq_sqrt (div_nonneg (by linarith) h1mp0_pos.le)]
        field_simp [h1mp0_pos.ne']
        ring
      have hres := hc2 δ u v hd0 hd1 hu0 hu1 hv0 hv13
      rwa [hvu2, hv2] at hres
    · push Not at h1 h2
      set l : ℝ := Real.sqrt p0
      set u : ℝ := Real.sqrt (1 - p1)
      have hl0 : 0 ≤ l := Real.sqrt_nonneg _
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have hl19 : l ≤ 19 / 32 := by
        calc l = Real.sqrt p0 := rfl
          _ ≤ Real.sqrt ((19 / 32 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 19 / 32 := Real.sqrt_sq (by norm_num)
      have hu19 : u ≤ 19 / 32 := by
        calc u = Real.sqrt (1 - p1) := rfl
          _ ≤ Real.sqrt ((19 / 32 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 19 / 32 := Real.sqrt_sq (by norm_num)
      have hl2 : l ^ 2 = p0 := Real.sq_sqrt hp0
      have hu2 : 1 - u ^ 2 = p1 := by rw [Real.sq_sqrt (by linarith)]; ring
      have hlu : l ^ 2 + u ^ 2 < 1 := by linarith
      have hres := hc3 δ l u hd0 hd1 hl0 hl19 hu0 hu19 hlu
      rwa [hl2, hu2] at hres

/-! ### 5. Computable Cell Metadata & Parameter Sanity Checker (`cellBridgeOk`) -/

/-- Computable Boolean check verifying all `Ball48` `.ok`/`.isPos`/`g0 = 2 * LG`/rational
    endpoint/precomputed `CP`/`CP2D` invariants for a Regime III cell. -/
def cellBridgeOk (cell : CellParams) (dBall : Ball48) (alphaGeHalf : Bool)
    (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat)
    (d0n : Int) (d0d : Nat) (d1n : Int) (d1d : Nat) : Bool :=
  let cp := mkCP cell
  let cp2d := mkCP2D cp dBall
  (loDen != 0) && (hiDen != 0) &&
  decide (0 < loNum) &&
  decide (loNum * (hiDen : Int) < hiNum * (loDen : Int)) &&
  decide (hiNum < (hiDen : Int)) &&
  (d0d != 0) && (d1d != 0) &&
  decide (d0n * (2 * (hiDen : Int)) == ((hiDen : Int) - hiNum) * (d0d : Int)) &&
  decide (d1n * (2 * (loDen : Int)) == ((loDen : Int) - loNum) * (d1d : Int)) &&
  (cell.rhoLo == Ball48.ofRat loNum loDen) &&
  (cell.rhoHi == Ball48.ofRat hiNum hiDen) &&
  (cell.rhoBox == ballOfInterval loNum loDen hiNum hiDen) &&
  (dBall == bOfInterval d0n d0d d1n d1d) &&
  cell.rhoLo.ok && cell.rhoHi.ok && cell.rhoBox.ok && dBall.ok &&
  cell.LG.isPos && cell.Lambda.isPos && cell.mu.isPos &&
  cell.alpha.isPos && (Ball48.sub (Ball48.ofInt 1) cell.alpha).isPos &&
  (if alphaGeHalf then (Ball48.sub cell.alpha (Ball48.ofRat 1 2)).isNonneg
   else (Ball48.sub (Ball48.ofRat 1 2) cell.alpha).isNonneg) &&
  cell.UG.ok && cell.VG.ok && cell.g0.ok &&
  Nat.beq (cell.g0.mid + O48) (2 * cell.LG.mid) &&
  Nat.beq cell.coefs.length 14 &&
  cell.coefs.all (fun b => b.ok) &&
  cp.LGp1.ok && cp.invG0.ok && cp.omAlpha.ok && cp.twoAlphaM1.ok &&
  cp.lamM1.ok && cp.twoLG.ok && cp.fourLG.ok && cp.twoVG.ok &&
  cp.rLo.ok && cp.rHi.ok && cp2d.sRho2.ok && cp2d.inv8omD.ok &&
  cp.bCoefs.all (fun b => b.ok) &&
  cp.s4Mono.all (fun p => p.2.ok)

private structure CellBridgeFacts (cell : CellParams) (dBall : Ball48) (alphaGeHalf : Bool)
    (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat)
    (d0n : Int) (d0d : Nat) (d1n : Int) (d1d : Nat) : Prop where
  loDen_ne : loDen ≠ 0
  hiDen_ne : hiDen ≠ 0
  lo_pos : 0 < (loNum : ℝ) / (loDen : ℝ)
  lo_lt_hi : (loNum : ℝ) / (loDen : ℝ) < (hiNum : ℝ) / (hiDen : ℝ)
  hi_lt_one : (hiNum : ℝ) / (hiDen : ℝ) < 1
  d0d_ne : d0d ≠ 0
  d1d_ne : d1d ≠ 0
  d0_eq : (d0n : ℝ) / (d0d : ℝ) = (1 - (hiNum : ℝ) / (hiDen : ℝ)) / 2
  d1_eq : (d1n : ℝ) / (d1d : ℝ) = (1 - (loNum : ℝ) / (loDen : ℝ)) / 2
  rhoLo_eq : cell.rhoLo = Ball48.ofRat loNum loDen
  rhoHi_eq : cell.rhoHi = Ball48.ofRat hiNum hiDen
  rhoBox_eq : cell.rhoBox = ballOfInterval loNum loDen hiNum hiDen
  dBall_eq : dBall = bOfInterval d0n d0d d1n d1d
  rhoLo_ok : cell.rhoLo.ok = true
  rhoHi_ok : cell.rhoHi.ok = true
  rhoBox_ok : cell.rhoBox.ok = true
  dBall_ok : dBall.ok = true
  LG_pos : cell.LG.isPos = true
  Lam_pos : cell.Lambda.isPos = true
  mu_pos : cell.mu.isPos = true
  alpha_pos : cell.alpha.isPos = true
  omAlpha_pos : (Ball48.sub (Ball48.ofInt 1) cell.alpha).isPos = true
  alpha_half : (if alphaGeHalf then (Ball48.sub cell.alpha (Ball48.ofRat 1 2)).isNonneg
                else (Ball48.sub (Ball48.ofRat 1 2) cell.alpha).isNonneg) = true
  UG_ok : cell.UG.ok = true
  VG_ok : cell.VG.ok = true
  g0_ok : cell.g0.ok = true
  g0_eq : Nat.beq (cell.g0.mid + O48) (2 * cell.LG.mid) = true
  coefs_len : cell.coefs.length = 14
  coefs_ok : ∀ b ∈ cell.coefs, b.ok = true
  cp_ok : (mkCP cell).LGp1.ok = true ∧ (mkCP cell).invG0.ok = true ∧
    (mkCP cell).omAlpha.ok = true ∧ (mkCP cell).twoAlphaM1.ok = true ∧
    (mkCP cell).lamM1.ok = true ∧ (mkCP cell).twoLG.ok = true ∧
    (mkCP cell).fourLG.ok = true ∧ (mkCP cell).twoVG.ok = true
  rLo_ok : (mkCP cell).rLo.ok = true
  rHi_ok : (mkCP cell).rHi.ok = true
  sRho2_ok : (mkCP2D (mkCP cell) dBall).sRho2.ok = true
  inv8omD_ok : (mkCP2D (mkCP cell) dBall).inv8omD.ok = true
  bCoefs_ok : ∀ b ∈ (mkCP cell).bCoefs, b.ok = true
  s4Mono_ok : ∀ p ∈ (mkCP cell).s4Mono, p.2.ok = true

private lemma cellBridgeFacts_of_ok {cell : CellParams} {dBall : Ball48} {alphaGeHalf : Bool}
    {loNum : Int} {loDen : Nat} {hiNum : Int} {hiDen : Nat}
    {d0n : Int} {d0d : Nat} {d1n : Int} {d1d : Nat}
    (hok : cellBridgeOk cell dBall alphaGeHalf loNum loDen hiNum hiDen d0n d0d d1n d1d = true) :
    CellBridgeFacts cell dBall alphaGeHalf loNum loDen hiNum hiDen d0n d0d d1n d1d := by
  dsimp only [cellBridgeOk] at hok
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, and_assoc] at hok
  rcases hok with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43⟩
  have hloD : (0 : ℝ) < (loDen : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
  have hhiD : (0 : ℝ) < (hiDen : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2)
  have hd0D : (0 : ℝ) < (d0d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h6)
  have hd1D : (0 : ℝ) < (d1d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h7)
  refine
    { loDen_ne := h1
      hiDen_ne := h2
      lo_pos := div_pos (by exact_mod_cast h3) hloD
      lo_lt_hi := by
        rw [div_lt_div_iff₀ hloD hhiD]
        exact_mod_cast h4
      hi_lt_one := by
        rw [div_lt_one hhiD]
        exact_mod_cast h5
      d0d_ne := h6
      d1d_ne := h7
      d0_eq := by
        have h8r : (d0n : ℝ) * (2 * (hiDen : ℝ)) = ((hiDen : ℝ) - (hiNum : ℝ)) * (d0d : ℝ) := by
          exact_mod_cast h8
        field_simp [hd0D.ne', hhiD.ne']
        linarith
      d1_eq := by
        have h9r : (d1n : ℝ) * (2 * (loDen : ℝ)) = ((loDen : ℝ) - (loNum : ℝ)) * (d1d : ℝ) := by
          exact_mod_cast h9
        field_simp [hd1D.ne', hloD.ne']
        linarith
      rhoLo_eq := h10
      rhoHi_eq := h11
      rhoBox_eq := h12
      dBall_eq := h13
      rhoLo_ok := h14
      rhoHi_ok := h15
      rhoBox_ok := h16
      dBall_ok := h17
      LG_pos := h18
      Lam_pos := h19
      mu_pos := h20
      alpha_pos := h21
      omAlpha_pos := h22
      alpha_half := h23
      UG_ok := h24
      VG_ok := h25
      g0_ok := h26
      g0_eq := h27
      coefs_len := Nat.eq_of_beq_eq_true h28
      coefs_ok := h29
      cp_ok := ⟨h30, h31, h32, h33, h34, h35, h36, h37⟩
      rLo_ok := h38
      rHi_ok := h39
      sRho2_ok := h40
      inv8omD_ok := h41
      bCoefs_ok := h42
      s4Mono_ok := h43 }

private lemma s4MonoSound_mkRealCellIII {cell : CellParams} {lo hi : ℝ}
    (hlen : cell.coefs.length = 14)
    (hc_ok : ∀ b ∈ cell.coefs, b.ok = true)
    (hs4Ok : ∀ p ∈ (mkCP cell).s4Mono, p.2.ok = true) :
    S4MonoSound (mkCP cell).s4Mono (mkRealCellIII cell lo hi) := by
  intro v0 mn md hmem
  let mB := bOfRat mn md
  let bhat := bMul (bSub b1 (bSq mB)) (hornerB (b1 :: cell.coefs) mB)
  have hmemMap : (v0, bhat) ∈ (mkCP cell).s4Mono :=
    List.mem_map.mpr ⟨(v0, mn, md), hmem, rfl⟩
  refine ⟨bhat, hmemMap, ?_⟩
  have hok := hs4Ok (v0, bhat) hmemMap
  have hmul := bMul_ok (a := bSub b1 (bSq mB)) (b := hornerB (b1 :: cell.coefs) mB) hok
  have hsub := bSub_ok (a := b1) (b := bSq mB) hmul.1
  have hsq := bSq_ok (a := mB) hsub.2
  have hm := bOfRat_sound mn md hsq
  have hhornerOk : (hornerBList (b1 :: cell.coefs) mB).ok = true := hmul.2
  have hlist : List.Forall₂ Ball48.contains (b1 :: cell.coefs)
      (1 :: List.ofFn fun j : Fin 14 => (mkRealCellIII cell lo hi).coefs j) := by
    refine List.Forall₂.cons b1_contains ?_
    refine List.forall₂_iff_get.mpr ⟨by simp [hlen], fun i h1 h2 => ?_⟩
    have hi14 : i < 14 := by simpa [hlen] using h1
    have hget : cell.coefs.getD i b0 = cell.coefs[i]'(by rw [hlen]; exact hi14) := by
      simp [List.getD_eq_getElem?_getD, hlen, hi14]
    simp only [List.get_eq_getElem, List.getElem_ofFn, mkRealCellIII, hget]
    exact contains_centerVal_of_ok (hc_ok _ (List.getElem_mem _))
  have hphat : (hornerB (b1 :: cell.coefs) mB).contains
      (PhatIII (mkRealCellIII cell lo hi) ((mn : ℝ) / (md : ℝ))) := by
    rw [← PhatIII_eq_evalPolyL_of_coefs hlen (fun _ => rfl) ((mn : ℝ) / (md : ℝ))]
    exact hornerBList_sound hlist hm.2 hhornerOk
  have hmSq : (bSq mB).contains (((mn : ℝ) / (md : ℝ)) ^ 2) := by
    rw [sq]; exact bSq_sound hm.2 hsub.2
  have h1mSq : (bSub b1 (bSq mB)).contains (1 - ((mn : ℝ) / (md : ℝ)) ^ 2) :=
    bSub_sound b1_contains hmSq hmul.1
  unfold BhatIII
  exact bMul_sound h1mSq hphat hok

private lemma cellSane_and_cp_of_facts {cell : CellParams} {dBall : Ball48} {alphaGeHalf : Bool}
    {loNum : Int} {loDen : Nat} {hiNum : Int} {hiDen : Nat}
    {d0n : Int} {d0d : Nat} {d1n : Int} {d1d : Nat}
    (hf : CellBridgeFacts cell dBall alphaGeHalf loNum loDen hiNum hiDen d0n d0d d1n d1d)
    (tLam : SplitTree1D)
    (htLam : verifySplitTree1D (predLamPos cell) 0 1 1 1 tLam = true) :
    let c := mkRealCellIII cell ((loNum : ℝ) / (loDen : ℝ)) ((hiNum : ℝ) / (hiDen : ℝ))
    CellSaneIII c ∧ CPSound (mkCP cell) c ∧ CP2DSound (mkCP2D (mkCP cell) dBall) c := by
  intro c
  have hLG_ok : cell.LG.ok = true := Ball48.ok_of_isPos hf.LG_pos
  have hLam_ok : cell.Lambda.ok = true := Ball48.ok_of_isPos hf.Lam_pos
  have hmu_ok : cell.mu.ok = true := Ball48.ok_of_isPos hf.mu_pos
  have halpha_ok : cell.alpha.ok = true := Ball48.ok_of_isPos hf.alpha_pos
  have hLG_c := contains_centerVal_of_ok hLG_ok
  have hUG_c := contains_centerVal_of_ok hf.UG_ok
  have hVG_c := contains_centerVal_of_ok hf.VG_ok
  have hLam_c := contains_centerVal_of_ok hLam_ok
  have hmu_c := contains_centerVal_of_ok hmu_ok
  have halpha_c := contains_centerVal_of_ok halpha_ok
  have hLG_pos : 0 < c.LG := Ball48.isPos_sound hf.LG_pos hLG_c
  have hLam_pos : 0 < c.Lam := Ball48.isPos_sound hf.Lam_pos hLam_c
  have hmu_pos : 0 < c.mu := Ball48.isPos_sound hf.mu_pos hmu_c
  have halpha_pos : 0 < c.alpha := Ball48.isPos_sound hf.alpha_pos halpha_c
  have halpha_lt1 : c.alpha < 1 := by
    have hsub_ok := Ball48.ok_of_isPos hf.omAlpha_pos
    have hpos : 0 < 1 - c.alpha := Ball48.isPos_sound hf.omAlpha_pos (Ball48.sub_sound ofInt1_contains halpha_c hsub_ok)
    linarith
  have hg0_eq : c.g0 = 2 * c.LG := centerVal_two_mul_of_nat_eq hf.g0_eq
  have hr0_gt1 : 1 < c.r0 := one_lt_specD (le_trans hf.lo_pos.le hf.lo_lt_hi.le) hf.hi_lt_one
  have hr0_lt_r1 : c.r0 < c.r1 := specD_strictAnti hf.lo_pos.le hf.lo_lt_hi hf.hi_lt_one.le
  have hlamPos : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → 0 < lamIII c.LG c.UG c.VG h :=
    lamPos_of_tree hLG_c hUG_c hVG_c tLam htLam
  have hsane : CellSaneIII c := by
    refine ⟨hf.lo_pos, hf.lo_lt_hi, hf.hi_lt_one, hr0_gt1, hr0_lt_r1,
      hLG_pos, hg0_eq, halpha_pos, halpha_lt1, hLam_pos, hmu_pos, ?_, ?_, ?_, hlamPos⟩
    · change 0 < (1 - (hiNum : ℝ) / (hiDen : ℝ)) / 2; linarith [hf.hi_lt_one]
    · change (1 - (hiNum : ℝ) / (hiDen : ℝ)) / 2 < (1 - (loNum : ℝ) / (loDen : ℝ)) / 2
      linarith [hf.lo_lt_hi]
    · change (1 - (loNum : ℝ) / (loDen : ℝ)) / 2 < 1 / 2; linarith [hf.lo_pos]
  have hrhoLo_rat : cell.rhoLo.contains ((loNum : ℝ) / (loDen : ℝ)) := by
    rw [hf.rhoLo_eq]
    exact (Ball48.ofRat_sound loNum loDen (by rw [← hf.rhoLo_eq]; exact hf.rhoLo_ok)).2
  have hrhoHi_rat : cell.rhoHi.contains ((hiNum : ℝ) / (hiDen : ℝ)) := by
    rw [hf.rhoHi_eq]
    exact (Ball48.ofRat_sound hiNum hiDen (by rw [← hf.rhoHi_eq]; exact hf.rhoHi_ok)).2
  have hrLo : (mkCP cell).rLo.contains c.r0 := by
    change (bROfRho cell.rhoHi).contains (Spec.D ((hiNum : ℝ) / (hiDen : ℝ)))
    exact bROfRho_sound hrhoHi_rat hf.rLo_ok
  have hrHi : (mkCP cell).rHi.contains c.r1 := by
    change (bROfRho cell.rhoLo).contains (Spec.D ((loNum : ℝ) / (loDen : ℝ)))
    exact bROfRho_sound hrhoLo_rat hf.rHi_ok
  have hcp : CPSound (mkCP cell) c :=
    mkCP_sound hLG_c hUG_c hVG_c (contains_centerVal_of_ok hf.g0_ok) halpha_c hLam_c hmu_c
      hrLo hrHi hf.cp_ok
  have hdSound : ∀ δ : ℝ, c.d0 ≤ δ → δ ≤ c.d1 → dBall.contains δ := by
    intro δ hd0 hd1
    rw [hf.dBall_eq]
    apply bOfInterval_sound (by rw [← hf.dBall_eq]; exact hf.dBall_ok)
    · rw [hf.d0_eq]; exact hd0
    · rw [hf.d1_eq]; exact hd1
  have hc2 : CP2DSound (mkCP2D (mkCP cell) dBall) c :=
    mkCP2D_sound hcp hdSound hf.sRho2_ok hf.inv8omD_ok
  exact ⟨hsane, hcp, hc2⟩

private lemma rootMono_and_bridge_of_facts {cell : CellParams} {dBall : Ball48} {alphaGeHalf : Bool}
    {loNum : Int} {loDen : Nat} {hiNum : Int} {hiDen : Nat}
    {d0n : Int} {d0d : Nat} {d1n : Int} {d1d : Nat}
    (hf : CellBridgeFacts cell dBall alphaGeHalf loNum loDen hiNum hiDen d0n d0d d1n d1d)
    (hs5 : predS5 cell alphaGeHalf = true)
    (tS2 tConj39 : SplitTree1D)
    (htS2 : verifySplitTree1D (predS2 cell) (-1) 1 1 1 tS2 = true)
    (htConj39 : verifySplitTree1D (predConj39 cell) 0 1 1 1 tConj39 = true) :
    let c := mkRealCellIII cell ((loNum : ℝ) / (loDen : ℝ)) ((hiNum : ℝ) / (hiDen : ℝ))
    ProfilePosIII c ∧ RootMonoIII c ∧ Conj39BridgeIII c := by
  intro c
  have hLG_ok : cell.LG.ok = true := Ball48.ok_of_isPos hf.LG_pos
  have hLam_ok : cell.Lambda.ok = true := Ball48.ok_of_isPos hf.Lam_pos
  have hmu_ok : cell.mu.ok = true := Ball48.ok_of_isPos hf.mu_pos
  have halpha_ok : cell.alpha.ok = true := Ball48.ok_of_isPos hf.alpha_pos
  have hLG_c := contains_centerVal_of_ok hLG_ok
  have hLam_c := contains_centerVal_of_ok hLam_ok
  have hmu_c := contains_centerVal_of_ok hmu_ok
  have halpha_c := contains_centerVal_of_ok halpha_ok
  have hLG_pos : 0 < c.LG := Ball48.isPos_sound hf.LG_pos hLG_c
  have hLam_pos : 0 < c.Lam := Ball48.isPos_sound hf.Lam_pos hLam_c
  have hmu_pos : 0 < c.mu := Ball48.isPos_sound hf.mu_pos hmu_c
  have hrhoLo_rat : cell.rhoLo.contains ((loNum : ℝ) / (loDen : ℝ)) := by
    rw [hf.rhoLo_eq]
    exact (Ball48.ofRat_sound loNum loDen (by rw [← hf.rhoLo_eq]; exact hf.rhoLo_ok)).2
  have hα : if alphaGeHalf then 1 / 2 ≤ c.alpha else c.alpha ≤ 1 / 2 := by
    have hha := hf.alpha_half
    cases alphaGeHalf
    · simp only [Bool.false_eq_true, ↓reduceIte] at hha ⊢
      have hsub_ok := Ball48.ok_of_isNonneg hha
      have hrat := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_sub hsub_ok).1).2
      have hnn : 0 ≤ (1 : ℝ) / 2 - c.alpha := Ball48.isNonneg_sound hha (Ball48.sub_sound hrat halpha_c hsub_ok)
      linarith
    · simp only [↓reduceIte] at hha ⊢
      have hsub_ok := Ball48.ok_of_isNonneg hha
      have hrat := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_sub hsub_ok).2).2
      have hnn : 0 ≤ c.alpha - (1 : ℝ) / 2 := Ball48.isNonneg_sound hha (Ball48.sub_sound halpha_c hrat hsub_ok)
      linarith
  have hs2 : ProfilePosIII c :=
    profilePosIII_of_tree hf.coefs_len (fun _ => rfl) tS2 htS2
  have hs5' : RootMonoIII c :=
    rootMonoIII_of_predS5 hLG_pos hLam_pos hmu_pos.le hrhoLo_rat hLG_c halpha_c hLam_c hmu_c
      alphaGeHalf hα hs5
  have hrhoBox : ∀ ρ : ℝ, c.rhoLo ≤ ρ → ρ ≤ c.rhoHi → cell.rhoBox.contains ρ := by
    intro ρ h0 h1
    rw [hf.rhoBox_eq]
    exact regimeIII_ballOfInterval_sound (by rw [← hf.rhoBox_eq]; exact hf.rhoBox_ok) h0 h1
  have hbr : Conj39BridgeIII c :=
    conj39BridgeIII_of_tree hf.coefs_len (fun _ => rfl) hf.coefs_ok hrhoBox tConj39 htConj39
  exact ⟨hs2, hs5', hbr⟩

/-! ### 6. Final Cell Assembly Theorems (`Cells 0–5`, `Cell 6`, `Cell 7`) -/

private lemma bCoefsSound_of_cell {cell : CellParams} {lo hi : ℝ}
    (hlen : cell.coefs.length = 14)
    (hc_ok : ∀ b ∈ cell.coefs, b.ok = true)
    (hb_ok : ∀ b ∈ (mkCP cell).bCoefs, b.ok = true) :
    BCoefsSound (mkCP cell).bCoefs (mkRealCellIII cell lo hi) := by
  refine bCoefsSound_buildBCoefsList hlen (fun j => ?_) hb_ok
  have hget : cell.coefs.getD j.val b0 = cell.coefs[j.val]'(by rw [hlen]; exact j.isLt) := by
    simp [List.getD_eq_getElem?_getD, hlen, j.isLt]
  change (cell.coefs[j.val]'(by rw [hlen]; exact j.isLt)).contains (cell.coefs.getD j.val b0).centerVal
  rw [hget]
  exact contains_centerVal_of_ok (hc_ok _ (List.getElem_mem _))

/-- Assemble `CellCondsIII.{0} c ∧ Conj39BridgeIII c` for Cells 0–5 (all `(S1)` trees 2D). -/
theorem cellCondsIII_of_certs_2d
    (cell : CellParams) (dBall : Ball48) (alphaGeHalf : Bool)
    (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat)
    (d0n : Int) (d0d : Nat) (d1n : Int) (d1d : Nat)
    (B1 B2 B3 : Nat)
    (hok : cellBridgeOk cell dBall alphaGeHalf loNum loDen hiNum hiDen d0n d0d d1n d1d = true)
    (tLam : SplitTree1D)
    (htLam : verifySplitTree1D (predLamPos cell) 0 1 1 1 tLam = true)
    (hs5 : predS5 cell alphaGeHalf = true)
    (tS2 : SplitTree1D)
    (htS2 : verifySplitTree1D (predS2 cell) (-1) 1 1 1 tS2 = true)
    (tS4 : SplitTree1D)
    (htS4 : verifySplitTree1DFast (predS4Fast (mkCP cell)) loNum loDen hiNum hiDen tS4 = true)
    (tConj39 : SplitTree1D)
    (htConj39 : verifySplitTree1D (predConj39 cell) 0 1 1 1 tConj39 = true)
    (tS3_0 tS3_1 tS3_2 tS3_3 tS3_4 : SplitTree2DFast)
    (htS3_0 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 0 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 0 (mkCP cell).rLo (mkCP cell).rHi) (-1) 1 (-7) 8 0 1 1 1 tS3_0 = true)
    (hlS3_0 : treeLeafCheck2D (s3LeafOk (mkCP cell) 0 (mkCP cell).rLo (mkCP cell).rHi) (-1) 1 (-7) 8 0 1 1 1 tS3_0 = true)
    (htS3_1 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 1 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 1 (mkCP cell).rLo (mkCP cell).rHi) (-7) 8 (-3) 8 0 1 1 1 tS3_1 = true)
    (hlS3_1 : treeLeafCheck2D (s3LeafOk (mkCP cell) 1 (mkCP cell).rLo (mkCP cell).rHi) (-7) 8 (-3) 8 0 1 1 1 tS3_1 = true)
    (htS3_2 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 2 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 2 (mkCP cell).rLo (mkCP cell).rHi) (-3) 8 3 8 0 1 1 1 tS3_2 = true)
    (hlS3_2 : treeLeafCheck2D (s3LeafOk (mkCP cell) 2 (mkCP cell).rLo (mkCP cell).rHi) (-3) 8 3 8 0 1 1 1 tS3_2 = true)
    (htS3_3 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 3 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 3 (mkCP cell).rLo (mkCP cell).rHi) 3 8 7 8 0 1 1 1 tS3_3 = true)
    (hlS3_3 : treeLeafCheck2D (s3LeafOk (mkCP cell) 3 (mkCP cell).rLo (mkCP cell).rHi) 3 8 7 8 0 1 1 1 tS3_3 = true)
    (htS3_4 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 4 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 4 (mkCP cell).rLo (mkCP cell).rHi) 7 8 1 1 0 1 1 1 tS3_4 = true)
    (hlS3_4 : treeLeafCheck2D (s3LeafOk (mkCP cell) 4 (mkCP cell).rLo (mkCP cell).rHi) 7 8 1 1 0 1 1 1 tS3_4 = true)
    (tC1 : SplitTree2DFast)
    (htC1 : verifySplitTree2DFast (pred1Direct2D (mkCP2D (mkCP cell) dBall))
      (fun u v => pred1Fast3DV7 (mkCP cell) u v dBall) 0 1 1 1 0 1 13 16 tC1 = true)
    (hlC1 : treeLeafCheck2D (case1FastLeafPred (mkCP cell) dBall B1) 0 1 1 1 0 1 13 16 tC1 = true)
    (tC2 : SplitTree2DFast)
    (htC2 : verifySplitTree2DFast (pred2Direct2D (mkCP2D (mkCP cell) dBall))
      (fun u v => pred2Fast3DV7 (mkCP cell) u v dBall) 0 1 1 1 0 1 13 16 tC2 = true)
    (hlC2 : treeLeafCheck2D (fun u v => case2FastLeafPred (mkCP cell) B2 u v dBall) 0 1 1 1 0 1 13 16 tC2 = true)
    (tC3 : SplitTree2DFast)
    (htC3 : verifySplitTree2DFast (pred3Direct2D (mkCP2D (mkCP cell) dBall))
      (fun u v => pred3Fast3D (mkCP cell) u v dBall) 0 1 19 32 0 1 19 32 tC3 = true)
    (hlC3 : treeLeafCheck2D (fun u v => case3FastLeafPred (mkCP cell) B3 u v dBall) 0 1 19 32 0 1 19 32 tC3 = true) :
    let c := mkRealCellIII cell ((loNum : ℝ) / (loDen : ℝ)) ((hiNum : ℝ) / (hiDen : ℝ))
    CellCondsIII.{0} c ∧ Conj39BridgeIII c := by
  intro c
  have hf := cellBridgeFacts_of_ok hok
  obtain ⟨hsane, hcp, hc2⟩ := cellSane_and_cp_of_facts hf tLam htLam
  obtain ⟨hs2, hs5', hbr⟩ := rootMono_and_bridge_of_facts hf hs5 tS2 tConj39 htS2 htConj39
  have hbCoefs : BCoefsSound (mkCP cell).bCoefs c :=
    bCoefsSound_of_cell hf.coefs_len hf.coefs_ok hf.bCoefs_ok
  have hs3 : ClosureIII c :=
    closureIII_of_trees hsane hcp hbCoefs tS3_0 tS3_1 tS3_2 tS3_3 tS3_4
      htS3_0 hlS3_0 htS3_1 hlS3_1 htS3_2 hlS3_2 htS3_3 hlS3_3 htS3_4 hlS3_4
  have hs4 : BaseCaseIII.{0} c :=
    baseCaseIII_of_tree hsane hcp (s4MonoSound_mkRealCellIII hf.coefs_len hf.coefs_ok hf.s4Mono_ok)
      (le_refl _) (le_refl _) tS4 htS4
  have hs1 : PairInequalityIII c := by
    refine pairInequalityIII_of_cases ?_ ?_ ?_
    · intro δ u v hd0 hd1 hu0 hu1 hv0 hv13
      exact s1_case1_sound hc2 hsane hf.dBall_ok B1 0 1 1 1 0 1 13 16 tC1 htC1 hlC1
        hd0 hd1 hu0 hu1 hv0 (lt_of_le_of_lt hv13 (by norm_num))
        (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    · intro δ u v hd0 hd1 hu0 hu1 hv0 hv13
      exact s1_case2_sound hc2 hsane hf.dBall_ok B2 0 1 1 1 0 1 13 16 tC2 htC2 hlC2
        hd0 hd1 hu0 hu1 hv0 (lt_of_le_of_lt hv13 (by norm_num))
        (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    · intro δ l u hd0 hd1 hl0 hl19 hu0 hu19 hlu
      exact s1_case3_sound hc2 hsane hf.dBall_ok B3 0 1 19 32 0 1 19 32 tC3 htC3 hlC3
        hd0 hd1 hl0 hu0 hlu
        (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  exact ⟨⟨hsane, hs1, hs2, hs3, hs4, hs5', linkageCellIII_mkRealCellIII cell _ _⟩, hbr⟩

/-- Assemble `CellCondsIII.{0} c ∧ Conj39BridgeIII c` for Cell 6 (`S1` Case 3 is 3D). -/
theorem cellCondsIII_of_certs_cell6
    (cell : CellParams) (dBall : Ball48) (alphaGeHalf : Bool)
    (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat)
    (d0n : Int) (d0d : Nat) (d1n : Int) (d1d : Nat)
    (B1 B2 B3 : Nat)
    (hok : cellBridgeOk cell dBall alphaGeHalf loNum loDen hiNum hiDen d0n d0d d1n d1d = true)
    (tLam : SplitTree1D)
    (htLam : verifySplitTree1D (predLamPos cell) 0 1 1 1 tLam = true)
    (hs5 : predS5 cell alphaGeHalf = true)
    (tS2 : SplitTree1D)
    (htS2 : verifySplitTree1D (predS2 cell) (-1) 1 1 1 tS2 = true)
    (tS4 : SplitTree1D)
    (htS4 : verifySplitTree1DFast (predS4Fast (mkCP cell)) loNum loDen hiNum hiDen tS4 = true)
    (tConj39 : SplitTree1D)
    (htConj39 : verifySplitTree1D (predConj39 cell) 0 1 1 1 tConj39 = true)
    (tS3_0 tS3_1 tS3_2 tS3_3 tS3_4 : SplitTree2DFast)
    (htS3_0 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 0 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 0 (mkCP cell).rLo (mkCP cell).rHi) (-1) 1 (-7) 8 0 1 1 1 tS3_0 = true)
    (hlS3_0 : treeLeafCheck2D (s3LeafOk (mkCP cell) 0 (mkCP cell).rLo (mkCP cell).rHi) (-1) 1 (-7) 8 0 1 1 1 tS3_0 = true)
    (htS3_1 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 1 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 1 (mkCP cell).rLo (mkCP cell).rHi) (-7) 8 (-3) 8 0 1 1 1 tS3_1 = true)
    (hlS3_1 : treeLeafCheck2D (s3LeafOk (mkCP cell) 1 (mkCP cell).rLo (mkCP cell).rHi) (-7) 8 (-3) 8 0 1 1 1 tS3_1 = true)
    (htS3_2 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 2 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 2 (mkCP cell).rLo (mkCP cell).rHi) (-3) 8 3 8 0 1 1 1 tS3_2 = true)
    (hlS3_2 : treeLeafCheck2D (s3LeafOk (mkCP cell) 2 (mkCP cell).rLo (mkCP cell).rHi) (-3) 8 3 8 0 1 1 1 tS3_2 = true)
    (htS3_3 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 3 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 3 (mkCP cell).rLo (mkCP cell).rHi) 3 8 7 8 0 1 1 1 tS3_3 = true)
    (hlS3_3 : treeLeafCheck2D (s3LeafOk (mkCP cell) 3 (mkCP cell).rLo (mkCP cell).rHi) 3 8 7 8 0 1 1 1 tS3_3 = true)
    (htS3_4 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 4 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 4 (mkCP cell).rLo (mkCP cell).rHi) 7 8 1 1 0 1 1 1 tS3_4 = true)
    (hlS3_4 : treeLeafCheck2D (s3LeafOk (mkCP cell) 4 (mkCP cell).rLo (mkCP cell).rHi) 7 8 1 1 0 1 1 1 tS3_4 = true)
    (tC1 : SplitTree2DFast)
    (htC1 : verifySplitTree2DFast (pred1Direct2D (mkCP2D (mkCP cell) dBall))
      (fun u v => pred1Fast3DV7 (mkCP cell) u v dBall) 0 1 1 1 0 1 13 16 tC1 = true)
    (hlC1 : treeLeafCheck2D (case1FastLeafPred (mkCP cell) dBall B1) 0 1 1 1 0 1 13 16 tC1 = true)
    (tC2 : SplitTree2DFast)
    (htC2 : verifySplitTree2DFast (pred2Direct2D (mkCP2D (mkCP cell) dBall))
      (fun u v => pred2Fast3DV7 (mkCP cell) u v dBall) 0 1 1 1 0 1 13 16 tC2 = true)
    (hlC2 : treeLeafCheck2D (fun u v => case2FastLeafPred (mkCP cell) B2 u v dBall) 0 1 1 1 0 1 13 16 tC2 = true)
    (tC3 : SplitTree3DFast)
    (htC3 : verifySplitTree3DFast (pred3Direct3D (mkCP cell)) (pred3Fast3D (mkCP cell))
      0 1 19 32 0 1 19 32 d0n d0d d1n d1d tC3 = true)
    (hlC3 : treeLeafCheck3D (case3FastLeafPred (mkCP cell) B3)
      0 1 19 32 0 1 19 32 d0n d0d d1n d1d tC3 = true) :
    let c := mkRealCellIII cell ((loNum : ℝ) / (loDen : ℝ)) ((hiNum : ℝ) / (hiDen : ℝ))
    CellCondsIII.{0} c ∧ Conj39BridgeIII c := by
  intro c
  have hf := cellBridgeFacts_of_ok hok
  obtain ⟨hsane, hcp, hc2⟩ := cellSane_and_cp_of_facts hf tLam htLam
  obtain ⟨hs2, hs5', hbr⟩ := rootMono_and_bridge_of_facts hf hs5 tS2 tConj39 htS2 htConj39
  have hbCoefs : BCoefsSound (mkCP cell).bCoefs c :=
    bCoefsSound_of_cell hf.coefs_len hf.coefs_ok hf.bCoefs_ok
  have hs3 : ClosureIII c :=
    closureIII_of_trees hsane hcp hbCoefs tS3_0 tS3_1 tS3_2 tS3_3 tS3_4
      htS3_0 hlS3_0 htS3_1 hlS3_1 htS3_2 hlS3_2 htS3_3 hlS3_3 htS3_4 hlS3_4
  have hs4 : BaseCaseIII.{0} c :=
    baseCaseIII_of_tree hsane hcp (s4MonoSound_mkRealCellIII hf.coefs_len hf.coefs_ok hf.s4Mono_ok)
      (le_refl _) (le_refl _) tS4 htS4
  have hs1 : PairInequalityIII c := by
    refine pairInequalityIII_of_cases ?_ ?_ ?_
    · intro δ u v hd0 hd1 hu0 hu1 hv0 hv13
      exact s1_case1_sound hc2 hsane hf.dBall_ok B1 0 1 1 1 0 1 13 16 tC1 htC1 hlC1
        hd0 hd1 hu0 hu1 hv0 (lt_of_le_of_lt hv13 (by norm_num))
        (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    · intro δ u v hd0 hd1 hu0 hu1 hv0 hv13
      exact s1_case2_sound hc2 hsane hf.dBall_ok B2 0 1 1 1 0 1 13 16 tC2 htC2 hlC2
        hd0 hd1 hu0 hu1 hv0 (lt_of_le_of_lt hv13 (by norm_num))
        (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    · intro δ l u hd0 hd1 hl0 hl19 hu0 hu19 hlu
      exact s1_case3_sound_3d hcp hsane B3 0 1 19 32 0 1 19 32 d0n d0d d1n d1d tC3 htC3 hlC3
        hd0 hd1 hl0 hu0 hlu
        (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
        (by rw [hf.d0_eq]; exact hd0)
        (by rw [hf.d1_eq]; exact hd1)
  exact ⟨⟨hsane, hs1, hs2, hs3, hs4, hs5', linkageCellIII_mkRealCellIII cell _ _⟩, hbr⟩

/-- Assemble `CellCondsIII.{0} c ∧ Conj39BridgeIII c` for Cell 7 (`S1` Cases 2 & 3 are 3D). -/
theorem cellCondsIII_of_certs_cell7
    (cell : CellParams) (dBall : Ball48) (alphaGeHalf : Bool)
    (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat)
    (d0n : Int) (d0d : Nat) (d1n : Int) (d1d : Nat)
    (B1 B2 B3 : Nat)
    (hok : cellBridgeOk cell dBall alphaGeHalf loNum loDen hiNum hiDen d0n d0d d1n d1d = true)
    (tLam : SplitTree1D)
    (htLam : verifySplitTree1D (predLamPos cell) 0 1 1 1 tLam = true)
    (hs5 : predS5 cell alphaGeHalf = true)
    (tS2 : SplitTree1D)
    (htS2 : verifySplitTree1D (predS2 cell) (-1) 1 1 1 tS2 = true)
    (tS4 : SplitTree1D)
    (htS4 : verifySplitTree1DFast (predS4Fast (mkCP cell)) loNum loDen hiNum hiDen tS4 = true)
    (tConj39 : SplitTree1D)
    (htConj39 : verifySplitTree1D (predConj39 cell) 0 1 1 1 tConj39 = true)
    (tS3_0 tS3_1 tS3_2 tS3_3 tS3_4 : SplitTree2DFast)
    (htS3_0 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 0 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 0 (mkCP cell).rLo (mkCP cell).rHi) (-1) 1 (-7) 8 0 1 1 1 tS3_0 = true)
    (hlS3_0 : treeLeafCheck2D (s3LeafOk (mkCP cell) 0 (mkCP cell).rLo (mkCP cell).rHi) (-1) 1 (-7) 8 0 1 1 1 tS3_0 = true)
    (htS3_1 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 1 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 1 (mkCP cell).rLo (mkCP cell).rHi) (-7) 8 (-3) 8 0 1 1 1 tS3_1 = true)
    (hlS3_1 : treeLeafCheck2D (s3LeafOk (mkCP cell) 1 (mkCP cell).rLo (mkCP cell).rHi) (-7) 8 (-3) 8 0 1 1 1 tS3_1 = true)
    (htS3_2 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 2 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 2 (mkCP cell).rLo (mkCP cell).rHi) (-3) 8 3 8 0 1 1 1 tS3_2 = true)
    (hlS3_2 : treeLeafCheck2D (s3LeafOk (mkCP cell) 2 (mkCP cell).rLo (mkCP cell).rHi) (-3) 8 3 8 0 1 1 1 tS3_2 = true)
    (htS3_3 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 3 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 3 (mkCP cell).rLo (mkCP cell).rHi) 3 8 7 8 0 1 1 1 tS3_3 = true)
    (hlS3_3 : treeLeafCheck2D (s3LeafOk (mkCP cell) 3 (mkCP cell).rLo (mkCP cell).rHi) 3 8 7 8 0 1 1 1 tS3_3 = true)
    (htS3_4 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 4 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 4 (mkCP cell).rLo (mkCP cell).rHi) 7 8 1 1 0 1 1 1 tS3_4 = true)
    (hlS3_4 : treeLeafCheck2D (s3LeafOk (mkCP cell) 4 (mkCP cell).rLo (mkCP cell).rHi) 7 8 1 1 0 1 1 1 tS3_4 = true)
    (tC1 : SplitTree2DFast)
    (htC1 : verifySplitTree2DFast (pred1Direct2D (mkCP2D (mkCP cell) dBall))
      (fun u v => pred1Fast3DV7 (mkCP cell) u v dBall) 0 1 1 1 0 1 13 16 tC1 = true)
    (hlC1 : treeLeafCheck2D (case1FastLeafPred (mkCP cell) dBall B1) 0 1 1 1 0 1 13 16 tC1 = true)
    (tC2 : SplitTree3DFast)
    (htC2 : verifySplitTree3DFast (pred2Direct3D (mkCP cell)) (pred2Fast3DV7 (mkCP cell))
      0 1 1 1 0 1 13 16 d0n d0d d1n d1d tC2 = true)
    (hlC2 : treeLeafCheck3D (case2FastLeafPred (mkCP cell) B2)
      0 1 1 1 0 1 13 16 d0n d0d d1n d1d tC2 = true)
    (tC3 : SplitTree3DFast)
    (htC3 : verifySplitTree3DFast (pred3Direct3D (mkCP cell)) (pred3Fast3D (mkCP cell))
      0 1 19 32 0 1 19 32 d0n d0d d1n d1d tC3 = true)
    (hlC3 : treeLeafCheck3D (case3FastLeafPred (mkCP cell) B3)
      0 1 19 32 0 1 19 32 d0n d0d d1n d1d tC3 = true) :
    let c := mkRealCellIII cell ((loNum : ℝ) / (loDen : ℝ)) ((hiNum : ℝ) / (hiDen : ℝ))
    CellCondsIII.{0} c ∧ Conj39BridgeIII c := by
  intro c
  have hf := cellBridgeFacts_of_ok hok
  obtain ⟨hsane, hcp, hc2⟩ := cellSane_and_cp_of_facts hf tLam htLam
  obtain ⟨hs2, hs5', hbr⟩ := rootMono_and_bridge_of_facts hf hs5 tS2 tConj39 htS2 htConj39
  have hbCoefs : BCoefsSound (mkCP cell).bCoefs c :=
    bCoefsSound_of_cell hf.coefs_len hf.coefs_ok hf.bCoefs_ok
  have hs3 : ClosureIII c :=
    closureIII_of_trees hsane hcp hbCoefs tS3_0 tS3_1 tS3_2 tS3_3 tS3_4
      htS3_0 hlS3_0 htS3_1 hlS3_1 htS3_2 hlS3_2 htS3_3 hlS3_3 htS3_4 hlS3_4
  have hs4 : BaseCaseIII.{0} c :=
    baseCaseIII_of_tree hsane hcp (s4MonoSound_mkRealCellIII hf.coefs_len hf.coefs_ok hf.s4Mono_ok)
      (le_refl _) (le_refl _) tS4 htS4
  have hs1 : PairInequalityIII c := by
    refine pairInequalityIII_of_cases ?_ ?_ ?_
    · intro δ u v hd0 hd1 hu0 hu1 hv0 hv13
      exact s1_case1_sound hc2 hsane hf.dBall_ok B1 0 1 1 1 0 1 13 16 tC1 htC1 hlC1
        hd0 hd1 hu0 hu1 hv0 (lt_of_le_of_lt hv13 (by norm_num))
        (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    · intro δ u v hd0 hd1 hu0 hu1 hv0 hv13
      exact s1_case2_sound_3d hcp hsane B2 0 1 1 1 0 1 13 16 d0n d0d d1n d1d tC2 htC2 hlC2
        hd0 hd1 hu0 hu1 hv0 (lt_of_le_of_lt hv13 (by norm_num))
        (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
        (by rw [hf.d0_eq]; exact hd0)
        (by rw [hf.d1_eq]; exact hd1)
    · intro δ l u hd0 hd1 hl0 hl19 hu0 hu19 hlu
      exact s1_case3_sound_3d hcp hsane B3 0 1 19 32 0 1 19 32 d0n d0d d1n d1d tC3 htC3 hlC3
        hd0 hd1 hl0 hu0 hlu
        (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
        (by rw [hf.d0_eq]; exact hd0)
        (by rw [hf.d1_eq]; exact hd1)
  exact ⟨⟨hsane, hs1, hs2, hs3, hs4, hs5', linkageCellIII_mkRealCellIII cell _ _⟩, hbr⟩

/-- Derive `Conj39At n ρ ∧ Conj39At n (-ρ)` on `[(loNum : ℝ)/loDen, (hiNum : ℝ)/hiDen]` from `CellCondsIII` + `Conj39BridgeIII`. -/
theorem conj39At_both_of_cellCondsIII
    (cell : CellParams) (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat)
    (hlo_pos : 0 < (loNum : ℝ) / (loDen : ℝ)) (hhi_lt1 : (hiNum : ℝ) / (hiDen : ℝ) < 1)
    (hcell : CellCondsIII.{0} (mkRealCellIII cell ((loNum : ℝ) / (loDen : ℝ)) ((hiNum : ℝ) / (hiDen : ℝ))) ∧
      Conj39BridgeIII (mkRealCellIII cell ((loNum : ℝ) / (loDen : ℝ)) ((hiNum : ℝ) / (hiDen : ℝ))))
    {n : ℕ} {ρ : ℝ}
    (hlo : (loNum : ℝ) / (loDen : ℝ) ≤ ρ) (hhi : ρ ≤ (hiNum : ℝ) / (hiDen : ℝ)) :
    Conj39At n ρ ∧ Conj39At n (-ρ) := by
  have hρ := inCellIII_mkRealCellIII (cell := cell) hlo_pos hhi_lt1 hlo hhi
  exact ⟨conj39At_of_cellCondsIII hcell.1 hcell.2 hρ,
         conj39At_neg_of_cellCondsIII hcell.1 hcell.2 hρ⟩

end MflConj39RegimeIIIBridge
