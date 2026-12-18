/-
  Fast Sharded 2D Box Verifier & Parallel Stitching (`Conj39MidRhoFastShard`):
    1. `DualBankTree` + `DualFeasBankTree`:
       Balanced binary tree of `DualVec7` with `O(log B)` depth-indexed / bit-path
       lookup (zero `List.get?` / `Array` indexing in `decide +kernel`).
    2. `FastBandConst` + `fastBandConst_ok`:
       Precomputed band-level `Ball48` enclosures `(bThLo, bThHi, bt2Lo, bt2Hi, bDCoefs, bt2D)`
       plus `(bSagH, bRatioSq, isQuad)` verified ONCE per shard instead of per box.
    3. `FastCoverTree` + `fastCoverTree_ok` / `fastCoverTree_sound`:
       Zero-list-lookup BSP tree embedding `(c₀a, c₀b, c₁a, c₁b, dvLoIdx, dvHiIdx, strict)`
       directly on each `box4Interp` leaf, verifying 2D Bellman dual feasibility in `O(N log B)`.
    4. Parallel Shard Stitching (`RectDualCovered`, `fastCover_split_c0`, `fastCover_split_c1`,
       `CertifiedShard`, `FastStitchTree`, `conj39At_of_rectDualCovered`, `conj39At_of_fastShards`)
       plus `RectDualCovered` wrappers for all collar / small-origin / anti-corner public lemmas.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39MidRhoBandGlue
import Lib.Conj39PowerConvex
import Lib.Conj39LinearCurvature
import Lib.Conj39Splice

namespace MflConj39MidRhoFastShard

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open MflConj39MidRhoBandGlue MflConj39PowerConvex MflConj39LinearCurvature MflConj39Splice

/-! ### 0. Local `RatInterval`, `Ball48`, and `evalU` Helpers -/

section Helpers

/-- Construct a `RatInterval` directly from rational endpoints `[lo, hi]`. -/
def fastRatInterval (lo hi : ℚ) : RatInterval :=
  { loN := lo.num, loD := lo.den, hiN := hi.num, hiD := hi.den }

lemma fastRatInterval_mem {lo hi : ℚ} {x : ℝ}
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    (fastRatInterval lo hi).mem x := by
  unfold fastRatInterval RatInterval.mem
  dsimp only
  rw [← Rat.cast_def, ← Rat.cast_def]
  exact ⟨hlo, hhi⟩

private lemma ratInterval_cast_bounds' (I : RatInterval) {x : ℝ} (hx : I.mem x) :
    (((I.loN : ℚ) / (I.loD : ℚ) : ℚ) : ℝ) ≤ x ∧
    x ≤ (((I.hiN : ℚ) / (I.hiD : ℚ) : ℚ) : ℝ) := by
  unfold RatInterval.mem at hx
  push_cast
  exact hx

private lemma bIsPos_ok_imp' {a : Ball48} (h : bIsPos a = true) : a.ok = true := by
  unfold bIsPos at h
  exact ((Bool.and_eq_true _ _).mp h).1

private lemma bIsNonneg_ok_imp' {a : Ball48} (h : bIsNonneg a = true) : a.ok = true := by
  unfold bIsNonneg at h
  exact ((Bool.and_eq_true _ _).mp h).1

private lemma bIfStrict_ok_imp' {strict : Bool} {a : Ball48}
    (h : (if strict then bIsPos a else bIsNonneg a) = true) : a.ok = true := by
  cases strict
  · exact bIsNonneg_ok_imp' h
  · exact bIsPos_ok_imp' h

private lemma bClamp01_ok_imp'' {a : Ball48} (h : (bClamp01 a).ok = true) : a.ok = true := by
  unfold bClamp01 at h
  cases ha : a.ok
  · simp [ha] at h
  · rfl

private lemma bAbsMax_ok_imp' {a : Ball48} (hok : (bAbsMax a).ok = true) : a.ok = true := by
  unfold bAbsMax at hok
  split_ifs at hok with hbad
  have h1 : Bool.and a.ok (Nat.ble a.rad a.mid) = true := by simpa [Bool.not_eq_true'] using hbad
  exact ((Bool.and_eq_true _ _).mp h1).1

private lemma bEvalUT2_bH_ok' {powers : List (Nat × Nat)} {mMax : Nat}
    {bTh : List Ball48} {bH : Ball48}
    (h : (bEvalUT2 powers mMax bTh bH).ok = true) : bH.ok = true := by
  unfold bEvalUT2 at h
  exact (bSub_ok_imp (bMul_ok_imp (bSub_ok_imp h).1).2).1

private lemma list_all_getElem?' {α : Type*} {p : α → Bool} {xs : List α} {i : Nat} {x : α}
    (hall : xs.all p = true) (hget : xs[i]? = some x) : p x = true :=
  (List.all_eq_true.mp hall) x (List.mem_of_getElem? hget)

private lemma zip_sum_linear' {α : Type*} (l : List α) (g : α → ℝ) (a b : ℝ) :
    ∀ (th1 th2 : List ℝ), th1.length = th2.length →
      ((l.zip (List.zipWith (fun x y => a * x + b * y) th1 th2)).map (fun p => p.2 * g p.1)).sum =
        a * ((l.zip th1).map (fun p => p.2 * g p.1)).sum +
        b * ((l.zip th2).map (fun p => p.2 * g p.1)).sum := by
  induction l with
  | nil => intro th1 th2 _; simp
  | cons q qs ih =>
    intro th1 th2 hlen
    cases th1 with
    | nil =>
      have h2 : th2 = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst h2; simp
    | cons x xs =>
      cases th2 with
      | nil => simp at hlen
      | cons y ys =>
        have hlen' : xs.length = ys.length := by simpa using hlen
        simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
        rw [ih xs ys hlen']
        ring

private lemma list_drop_zipWith' (f : ℝ → ℝ → ℝ) :
    ∀ (n : ℕ) (xs ys : List ℝ),
      (List.zipWith f xs ys).drop n = List.zipWith f (xs.drop n) (ys.drop n)
  | 0, _, _ => rfl
  | _ + 1, [], _ => by simp
  | _ + 1, _ :: _, [] => by simp
  | n + 1, _ :: xs, _ :: ys => by
    simpa [List.zipWith_cons_cons, List.drop_succ_cons] using list_drop_zipWith' f n xs ys

private noncomputable def evalUTheta (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (c : ℝ) : ℝ :=
  evalU powers mMax theta (1 / 2) c - c

private lemma evalU_eq_hVal_add_evalUTheta' (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal c : ℝ) :
    evalU powers mMax theta hVal c =
      c + 4 * (hVal - 1 / 2) * (c * (1 - c)) + evalUTheta powers mMax theta c := by
  unfold evalUTheta evalU
  dsimp only
  ring

private lemma evalUTheta_zipWith_linear' (powers : List ℚ) (mMax : ℕ) (a b : ℝ)
    {th1 th2 : List ℝ} (hlen : th1.length = th2.length) (c : ℝ) :
    evalUTheta powers mMax (List.zipWith (fun x y => a * x + b * y) th1 th2) c =
      a * evalUTheta powers mMax th1 c + b * evalUTheta powers mMax th2 c := by
  unfold evalUTheta evalU
  dsimp only
  have h1 := zip_sum_linear' powers phiHalfPower a b th1 th2 hlen
  have h2 := zip_sum_linear' powers (fun q => phiBasisPower q c) a b th1 th2 hlen
  have hdrop_len : (th1.drop powers.length).length = (th2.drop powers.length).length := by
    simp [hlen]
  have h3 := zip_sum_linear' ((List.range mMax).map (· + 1)) phiHalfCheb a b
    (th1.drop powers.length) (th2.drop powers.length) hdrop_len
  have h4 := zip_sum_linear' ((List.range mMax).map (· + 1)) (fun m => phiBasisCheb m c) a b
    (th1.drop powers.length) (th2.drop powers.length) hdrop_len
  rw [list_drop_zipWith', h1, h2, h3, h4]
  ring

private lemma map_interpLin_eq' (a b rLo rHi ρ t : ℝ) (hden : b - a ≠ 0)
    (hρ_eq : ρ = (1 - t) * rLo + t * rHi) :
    ∀ thLo thHi : List (Int × Nat),
      (thLo.zip thHi).map (fun p => interpLin a b ρ (pairToReal p.1) (pairToReal p.2)) =
        List.zipWith (fun x y => (1 - t) * x + t * y)
          ((thLo.zip thHi).map (fun p => interpLin a b rLo (pairToReal p.1) (pairToReal p.2)))
          ((thLo.zip thHi).map (fun p => interpLin a b rHi (pairToReal p.1) (pairToReal p.2)))
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons]
    refine congrArg₂ List.cons ?_ (map_interpLin_eq' a b rLo rHi ρ t hden hρ_eq xs ys)
    unfold interpLin
    rw [hρ_eq]
    field_simp [hden]
    ring

private lemma thetaAt_lin_eq' (B : MidRhoBasis) (thLo thHi : List (Int × Nat))
    (hcoef : B.coefs = .lin thLo thHi) (hband : B.rhoLoR < B.rhoHiR)
    {rLo rHi ρ t : ℝ} (hρ_eq : ρ = (1 - t) * rLo + t * rHi) :
    B.thetaAt ρ = List.zipWith (fun x y => (1 - t) * x + t * y) (B.thetaAt rLo) (B.thetaAt rHi) := by
  unfold MidRhoBasis.thetaAt
  rw [hcoef]
  exact map_interpLin_eq' B.rhoLoR B.rhoHiR rLo rHi ρ t (sub_pos.mpr hband).ne' hρ_eq thLo thHi

private lemma thetaAt_quad_eq' (B : MidRhoBasis) (a b d : List (Int × Nat))
    (hcoef : B.coefs = .quad a b d) (hband : B.rhoLoR < B.rhoHiR)
    {rLo rHi ρ t : ℝ} (hρ_eq : ρ = (1 - t) * rLo + t * rHi) :
    let hw := (B.rhoHiR - B.rhoLoR) / 2
    let mid := (B.rhoLoR + B.rhoHiR) / 2
    let sLo := (rLo - mid) / hw
    let sHi := (rHi - mid) / hw
    let α := t * (1 - t) * (sHi - sLo) ^ 2
    let dUsed := (((a.zip b).zip d).map (fun p => pairToReal p.2))
    B.thetaAt ρ =
      List.zipWith (fun x y => x - α * y)
        (List.zipWith (fun x y => (1 - t) * x + t * y) (B.thetaAt rLo) (B.thetaAt rHi))
        dUsed := by
  intro hw mid sLo sHi α dUsed
  unfold MidRhoBasis.thetaAt
  rw [hcoef]
  dsimp only [dUsed]
  have hhw : hw ≠ 0 := by dsimp [hw]; linarith
  have hs_id :
      ((ρ - mid) / hw) ^ 2 =
        (1 - t) * sLo ^ 2 + t * sHi ^ 2 - α := by
    dsimp [α, sLo, sHi]
    rw [hρ_eq]
    field_simp [hw]
    ring
  have hs_lin : (ρ - mid) / hw = (1 - t) * sLo + t * sHi := by
    dsimp [sLo, sHi]
    rw [hρ_eq]
    field_simp [hw]
    ring
  induction ((a.zip b).zip d) with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.zipWith_cons_cons]
    refine congrArg₂ List.cons ?_ ih
    unfold interpQuad
    dsimp only
    change pairToReal hd.1.1 + pairToReal hd.1.2 * ((ρ - mid) / hw) +
        pairToReal hd.2 * ((ρ - mid) / hw) ^ 2 =
      ((1 - t) * (pairToReal hd.1.1 + pairToReal hd.1.2 * sLo + pairToReal hd.2 * sLo ^ 2) +
        t * (pairToReal hd.1.1 + pairToReal hd.1.2 * sHi + pairToReal hd.2 * sHi ^ 2)) -
        α * pairToReal hd.2
    rw [hs_id, hs_lin]
    ring

private lemma thetaAt_length_eq' (B : MidRhoBasis) (r₁ r₂ : ℝ) :
    (B.thetaAt r₁).length = (B.thetaAt r₂).length := by
  unfold MidRhoBasis.thetaAt
  cases B.coefs <;> simp

private lemma dualEval_interpolated_margin_identity'
    (U_ρ U_Lo U_Hi : ℝ → ℝ) (dvLo dvHi : DualVec7R) (t c₀ c₁ : ℝ) :
    let dv_t := (dvLo.smul (1 - t)).add (dvHi.smul t)
    let m := (c₀ + c₁) / 2
    let δU := fun c => U_ρ c - ((1 - t) * U_Lo c + t * U_Hi c)
    dualObjR U_ρ dv_t c₀ c₁ - U_ρ m =
      ((1 - t) * (dualObjR U_Lo dvLo c₀ c₁ - U_Lo m) +
        t * (dualObjR U_Hi dvHi c₀ c₁ - U_Hi m)) -
      t * (1 - t) *
        ((dvHi.e0A - dvLo.e0A) * (U_Hi c₀ - U_Lo c₀) +
         (dvHi.e0B - dvLo.e0B) * (U_Hi (1 - c₀) - U_Lo (1 - c₀)) +
         (dvHi.e1A - dvLo.e1A) * (U_Hi c₁ - U_Lo c₁) +
         (dvHi.e1B - dvLo.e1B) * (U_Hi (1 - c₁) - U_Lo (1 - c₁))) +
      (dv_t.e0A * δU c₀ + dv_t.e0B * δU (1 - c₀) +
       dv_t.e1A * δU c₁ + dv_t.e1B * δU (1 - c₁) - δU m) := by
  intro dv_t m δU
  dsimp [dv_t, m, δU]
  unfold dualObjR DualVec7R.add DualVec7R.smul
  ring

private lemma ch_centered_identity' (e₀ e₁ c₀ c₁ : ℝ) :
    let m := (c₀ + c₁) / 2
    let d := (c₁ - c₀) / 2
    e₀ * (c₀ * (1 - c₀)) + e₁ * (c₁ * (1 - c₁)) - m * (1 - m) =
      (e₀ + e₁ - 1) * (m * (1 - m)) + (e₁ - e₀) * (1 - 2 * m) * d - (e₀ + e₁) * (d * d) := by
  intro m d
  dsimp [m, d]
  ring

private lemma tangentRelaxedMargin_ge_four_corners'
    {U : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc 0 1) U)
    (dv : DualVec7R) (he0A : 0 ≤ dv.e0A) (he0B : 0 ≤ dv.e0B) (he1A : 0 ≤ dv.e1A) (he1B : 0 ≤ dv.e1B)
    {m₀ u0 u0' c0a c0b c1a c1b c0 c1 : ℝ}
    (hc0a_0 : 0 ≤ c0a) (hc0b_1 : c0b ≤ 1) (hc0_lo : c0a ≤ c0) (hc0_hi : c0 ≤ c0b)
    (hc1a_0 : 0 ≤ c1a) (hc1b_1 : c1b ≤ 1) (hc1_lo : c1a ≤ c1) (hc1_hi : c1 ≤ c1b) :
    let t0 := if c0a = c0b then 0 else (c0 - c0a) / (c0b - c0a)
    let t1 := if c1a = c1b then 0 else (c1 - c1a) / (c1b - c1a)
    (1 - t0) * (1 - t1) * tangentRelaxedMargin U dv m₀ u0 u0' c0a c1a +
      (1 - t0) * t1 * tangentRelaxedMargin U dv m₀ u0 u0' c0a c1b +
      t0 * (1 - t1) * tangentRelaxedMargin U dv m₀ u0 u0' c0b c1a +
      t0 * t1 * tangentRelaxedMargin U dv m₀ u0 u0' c0b c1b ≤
      tangentRelaxedMargin U dv m₀ u0 u0' c0 c1 := by
  intro t0 t1
  have ht0_bds : 0 ≤ t0 ∧ t0 ≤ 1 ∧ c0 = (1 - t0) * c0a + t0 * c0b := by
    by_cases h : c0a = c0b
    · subst h; have : c0 = c0a := le_antisymm hc0_hi hc0_lo; subst this
      simp [t0]
    · have hlt : c0a < c0b := lt_of_le_of_ne (le_trans hc0_lo hc0_hi) h
      have hden : 0 < c0b - c0a := sub_pos.mpr hlt
      have ht : t0 = (c0 - c0a) / (c0b - c0a) := by simp [t0, h]
      refine ⟨by rw [ht]; exact div_nonneg (sub_nonneg.mpr hc0_lo) hden.le,
        by rw [ht]; exact (div_le_one hden).mpr (by linarith),
        by rw [ht]; field_simp [hden.ne']; ring⟩
  have ht1_bds : 0 ≤ t1 ∧ t1 ≤ 1 ∧ c1 = (1 - t1) * c1a + t1 * c1b := by
    by_cases h : c1a = c1b
    · subst h; have : c1 = c1a := le_antisymm hc1_hi hc1_lo; subst this
      simp [t1]
    · have hlt : c1a < c1b := lt_of_le_of_ne (le_trans hc1_lo hc1_hi) h
      have hden : 0 < c1b - c1a := sub_pos.mpr hlt
      have ht : t1 = (c1 - c1a) / (c1b - c1a) := by simp [t1, h]
      refine ⟨by rw [ht]; exact div_nonneg (sub_nonneg.mpr hc1_lo) hden.le,
        by rw [ht]; exact (div_le_one hden).mpr (by linarith),
        by rw [ht]; field_simp [hden.ne']; ring⟩
  rcases ht0_bds with ⟨ht0_0, ht0_1, hc0_eq⟩
  rcases ht1_bds with ⟨ht1_0, ht1_1, hc1_eq⟩
  have h1t0 : 0 ≤ 1 - t0 := sub_nonneg.mpr ht0_1
  have h1t1 : 0 ≤ 1 - t1 := sub_nonneg.mpr ht1_1
  have hc0a_mem : c0a ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0a_0, le_trans (le_trans hc0_lo hc0_hi) hc0b_1⟩
  have hc0b_mem : c0b ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hc0a_0 (le_trans hc0_lo hc0_hi), hc0b_1⟩
  have hc1a_mem : c1a ∈ Set.Icc (0 : ℝ) 1 := ⟨hc1a_0, le_trans (le_trans hc1_lo hc1_hi) hc1b_1⟩
  have hc1b_mem : c1b ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hc1a_0 (le_trans hc1_lo hc1_hi), hc1b_1⟩
  have h1c0a_mem : 1 - c0a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc0a_mem.2], by linarith [hc0a_mem.1]⟩
  have h1c0b_mem : 1 - c0b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc0b_mem.2], by linarith [hc0b_mem.1]⟩
  have h1c1a_mem : 1 - c1a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc1a_mem.2], by linarith [hc1a_mem.1]⟩
  have h1c1b_mem : 1 - c1b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc1b_mem.2], by linarith [hc1b_mem.1]⟩
  have hU_c0 : (1 - t0) * U c0a + t0 * U c0b ≤ U c0 := by
    have h := hconc.2 hc0a_mem hc0b_mem h1t0 ht0_0 (by ring)
    simpa [smul_eq_mul, ← hc0_eq] using h
  have hU_1c0 : (1 - t0) * U (1 - c0a) + t0 * U (1 - c0b) ≤ U (1 - c0) := by
    have h := hconc.2 h1c0a_mem h1c0b_mem h1t0 ht0_0 (by ring)
    have hid : (1 - t0) * (1 - c0a) + t0 * (1 - c0b) = 1 - c0 := by rw [hc0_eq]; ring
    simpa [smul_eq_mul, hid] using h
  have hU_c1 : (1 - t1) * U c1a + t1 * U c1b ≤ U c1 := by
    have h := hconc.2 hc1a_mem hc1b_mem h1t1 ht1_0 (by ring)
    simpa [smul_eq_mul, ← hc1_eq] using h
  have hU_1c1 : (1 - t1) * U (1 - c1a) + t1 * U (1 - c1b) ≤ U (1 - c1) := by
    have h := hconc.2 h1c1a_mem h1c1b_mem h1t1 ht1_0 (by ring)
    have hid : (1 - t1) * (1 - c1a) + t1 * (1 - c1b) = 1 - c1 := by rw [hc1_eq]; ring
    simpa [smul_eq_mul, hid] using h
  have hw0A := mul_le_mul_of_nonneg_left hU_c0 he0A
  have hw0B := mul_le_mul_of_nonneg_left hU_1c0 he0B
  have hw1A := mul_le_mul_of_nonneg_left hU_c1 he1A
  have hw1B := mul_le_mul_of_nonneg_left hU_1c1 he1B
  have he0A_id : (1 - t0) * (1 - t1) * (U c0a - c0a) + (1 - t0) * t1 * (U c0a - c0a) +
      t0 * (1 - t1) * (U c0b - c0b) + t0 * t1 * (U c0b - c0b) =
      ((1 - t0) * U c0a + t0 * U c0b) - c0 := by rw [hc0_eq]; ring
  have he0B_id : (1 - t0) * (1 - t1) * (U (1 - c0a) - (1 - c0a)) + (1 - t0) * t1 * (U (1 - c0a) - (1 - c0a)) +
      t0 * (1 - t1) * (U (1 - c0b) - (1 - c0b)) + t0 * t1 * (U (1 - c0b) - (1 - c0b)) =
      ((1 - t0) * U (1 - c0a) + t0 * U (1 - c0b)) - (1 - c0) := by rw [hc0_eq]; ring
  have he1A_id : (1 - t0) * (1 - t1) * (U c1a - c1a) + (1 - t0) * t1 * (U c1b - c1b) +
      t0 * (1 - t1) * (U c1a - c1a) + t0 * t1 * (U c1b - c1b) =
      ((1 - t1) * U c1a + t1 * U c1b) - c1 := by rw [hc1_eq]; ring
  have he1B_id : (1 - t0) * (1 - t1) * (U (1 - c1a) - (1 - c1a)) + (1 - t0) * t1 * (U (1 - c1b) - (1 - c1b)) +
      t0 * (1 - t1) * (U (1 - c1a) - (1 - c1a)) + t0 * t1 * (U (1 - c1b) - (1 - c1b)) =
      ((1 - t1) * U (1 - c1a) + t1 * U (1 - c1b)) - (1 - c1) := by rw [hc1_eq]; ring
  have hlin_eq :
      (1 - t0) * (1 - t1) * tangentRelaxedMargin U dv m₀ u0 u0' c0a c1a +
        (1 - t0) * t1 * tangentRelaxedMargin U dv m₀ u0 u0' c0a c1b +
        t0 * (1 - t1) * tangentRelaxedMargin U dv m₀ u0 u0' c0b c1a +
        t0 * t1 * tangentRelaxedMargin U dv m₀ u0 u0' c0b c1b =
      dv.b + dv.a0 * c0 + dv.a1 * c1 +
        dv.e0A * (((1 - t0) * U c0a + t0 * U c0b) - c0) +
        dv.e0B * (((1 - t0) * U (1 - c0a) + t0 * U (1 - c0b)) - (1 - c0)) +
        dv.e1A * (((1 - t1) * U c1a + t1 * U c1b) - c1) +
        dv.e1B * (((1 - t1) * U (1 - c1a) + t1 * U (1 - c1b)) - (1 - c1)) -
        (u0 + u0' * ((c0 + c1) / 2 - m₀)) := by
    unfold tangentRelaxedMargin dualObjR
    rw [← he0A_id, ← he0B_id, ← he1A_id, ← he1B_id, hc0_eq, hc1_eq]
    ring
  rw [hlin_eq]
  unfold tangentRelaxedMargin dualObjR
  linarith [hw0A, hw0B, hw1A, hw1B]

end Helpers

/-! ### 1. `DualBankTree` (`O(log B)` Balanced Binary Tree, Zero `List.get?`) -/

section DualBankTree

/-- Balanced binary tree storing `DualVec7` certificates for `O(log B)` kernel lookup. -/
inductive DualBankTree where
  | empty
  | leaf (dv : DualVec7)
  | node (lo hi : DualBankTree)
  deriving Repr

/-- Depth-indexed `O(log B)` lookup into `DualBankTree` using low-bit branching (`p % 2`). -/
def DualBankTree.lookup : DualBankTree → Nat → Nat → Option DualVec7
  | .empty, _, _ => none
  | .leaf dv, 0, _ => some dv
  | .leaf _, _ + 1, _ => none
  | .node lo hi, d + 1, p =>
    if p % 2 == 0 then lo.lookup d (p / 2) else hi.lookup d (p / 2)
  | .node _ _, 0, _ => none

/-- Bit-path `O(log B)` lookup using an explicit `List Bool` path (`false` = `lo`, `true` = `hi`). -/
def DualBankTree.lookupPath : DualBankTree → List Bool → Option DualVec7
  | .leaf dv, [] => some dv
  | .node lo hi, b :: bs => if b then hi.lookupPath bs else lo.lookupPath bs
  | _, _ => none

/-- Universal boolean predicate over all leaves of a `DualBankTree`. -/
def DualBankTree.all (P : DualVec7 → Bool) : DualBankTree → Bool
  | .empty => true
  | .leaf dv => P dv
  | .node lo hi => lo.all P && hi.all P

/-- Universal `Prop` predicate over all leaves of a `DualBankTree`. -/
def DualBankTree.All (P : DualVec7 → Prop) : DualBankTree → Prop
  | .empty => True
  | .leaf dv => P dv
  | .node lo hi => lo.All P ∧ hi.All P

theorem DualBankTree.all_sound {t : DualBankTree} {P : DualVec7 → Bool} {Q : DualVec7 → Prop}
    (hPQ : ∀ dv, P dv = true → Q dv) (ht : t.all P = true) : t.All Q := by
  induction t with
  | empty => trivial
  | leaf dv => exact hPQ dv ht
  | node lo hi ihlo ihhi =>
    simp only [DualBankTree.all, Bool.and_eq_true] at ht
    exact ⟨ihlo ht.1, ihhi ht.2⟩

theorem DualBankTree.lookup_mem {t : DualBankTree} {d p : Nat} {dv : DualVec7}
    {P : DualVec7 → Prop} (ht : t.All P) (hl : t.lookup d p = some dv) : P dv := by
  induction t generalizing d p with
  | empty => simp [DualBankTree.lookup] at hl
  | leaf dv' =>
    cases d with
    | zero =>
      simp only [DualBankTree.lookup, Option.some.injEq] at hl
      subst hl; exact ht
    | succ d' => simp [DualBankTree.lookup] at hl
  | node lo hi ihlo ihhi =>
    cases d with
    | zero => simp [DualBankTree.lookup] at hl
    | succ d' =>
      simp only [DualBankTree.lookup] at hl
      rcases ht with ⟨htlo, hthi⟩
      split_ifs at hl with hmod
      · exact ihlo htlo hl
      · exact ihhi hthi hl

theorem DualBankTree.lookupPath_mem {t : DualBankTree} {bs : List Bool} {dv : DualVec7}
    {P : DualVec7 → Prop} (ht : t.All P) (hl : t.lookupPath bs = some dv) : P dv := by
  induction t generalizing bs with
  | empty => simp [DualBankTree.lookupPath] at hl
  | leaf dv' =>
    cases bs with
    | nil =>
      simp only [DualBankTree.lookupPath, Option.some.injEq] at hl
      subst hl; exact ht
    | cons _ _ => simp [DualBankTree.lookupPath] at hl
  | node lo hi ihlo ihhi =>
    cases bs with
    | nil => simp [DualBankTree.lookupPath] at hl
    | cons b bs' =>
      simp only [DualBankTree.lookupPath] at hl
      rcases ht with ⟨htlo, hthi⟩
      cases b
      · simp at hl; exact ihlo htlo hl
      · simp at hl; exact ihhi hthi hl

private def DualBankTree.ofEvenOdd : Nat → List DualVec7 → DualBankTree
  | 0, [] => .empty
  | 0, dv :: _ => .leaf dv
  | d + 1, xs =>
    let evens := (xs.zip (List.range xs.length)).filterMap fun p =>
      if p.2 % 2 == 0 then some p.1 else none
    let odds := (xs.zip (List.range xs.length)).filterMap fun p =>
      if p.2 % 2 == 0 then none else some p.1
    .node (DualBankTree.ofEvenOdd d evens) (DualBankTree.ofEvenOdd d odds)

private def minDepthForLen (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, _ => 0
    | k + 1, pow2 => if n ≤ pow2 then 0 else 1 + go k (2 * pow2)
  go n 1

/-- Convert a `List DualVec7` into `(depth, DualBankTree)` once at setup time. -/
def DualBankTree.ofList (xs : List DualVec7) : Nat × DualBankTree :=
  let d := minDepthForLen xs.length
  (d, DualBankTree.ofEvenOdd d xs)

private lemma DualBankTree.ofEvenOdd_all {P : DualVec7 → Prop} :
    ∀ (d : Nat) (xs : List DualVec7),
      (∀ x ∈ xs, P x) → (DualBankTree.ofEvenOdd d xs).All P
  | 0, [], _ => trivial
  | 0, x :: _, h => h x (by simp)
  | d + 1, xs, h => by
    unfold DualBankTree.ofEvenOdd DualBankTree.All
    constructor
    · refine DualBankTree.ofEvenOdd_all d _ (fun y hy => ?_)
      rw [List.mem_filterMap] at hy
      rcases hy with ⟨⟨z, idx⟩, hmem, hfm⟩
      split_ifs at hfm
      injection hfm with hzeq
      subst hzeq
      exact h z (List.of_mem_zip hmem).1
    · refine DualBankTree.ofEvenOdd_all d _ (fun y hy => ?_)
      rw [List.mem_filterMap] at hy
      rcases hy with ⟨⟨z, idx⟩, hmem, hfm⟩
      split_ifs at hfm
      injection hfm with hzeq
      subst hzeq
      exact h z (List.of_mem_zip hmem).1

theorem DualBankTree.ofList_all {xs : List DualVec7} {P : DualVec7 → Prop}
    (h : ∀ x ∈ xs, P x) : (DualBankTree.ofList xs).2.All P :=
  DualBankTree.ofEvenOdd_all _ xs h

/-- Binary tree of `DualFeasSpec` entries so bank feasibility itself can be checked without `List.all`. -/
inductive DualFeasBankTree where
  | empty
  | leaf (spec : DualFeasSpec)
  | node (lo hi : DualFeasBankTree)

/-- Project a `DualFeasBankTree` down to its `DualBankTree` of `DualVec7`s. -/
def DualFeasBankTree.toDualBankTree : DualFeasBankTree → DualBankTree
  | .empty => .empty
  | .leaf s => .leaf s.dv
  | .node lo hi => .node lo.toDualBankTree hi.toDualBankTree

/-- Computable verifier for all `DualFeasSpec` nodes in a `DualFeasBankTree`. -/
def dualFeasBankTree_ok (ρHi : ℚ) : DualFeasBankTree → Bool
  | .empty => true
  | .leaf e => dualFeasSmallOrigin_ok ρHi e.vCut e.vCutSqrtHi e.dv e.sBoxes e.tree
  | .node lo hi => dualFeasBankTree_ok ρHi lo && dualFeasBankTree_ok ρHi hi

theorem dualFeasBankTree_sound {ρHi : ℚ} (hρ0 : 0 ≤ (ρHi : ℝ)) (hρ1 : (ρHi : ℝ) ≤ 1)
    {t : DualFeasBankTree} (hok : dualFeasBankTree_ok ρHi t = true) :
    t.toDualBankTree.All (fun dv =>
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (ρHi : ℝ) → dualEval dv u v ≤ bellmanK ρ u v) := by
  induction t with
  | empty => trivial
  | leaf e => exact dualVec7_smallOrigin_feasible_of_tree hρ0 hρ1 hok
  | node lo hi ihlo ihhi =>
    simp only [dualFeasBankTree_ok, Bool.and_eq_true] at hok
    exact ⟨ihlo hok.1, ihhi hok.2⟩

/-- Preconverted `Ball48` dual vector eliminating repeated `bOfRatQ` calls across cover boxes. -/
structure DualVec7Ball where
  b : Ball48
  a0 : Ball48
  a1 : Ball48
  e0A : Ball48
  e0B : Ball48
  e1A : Ball48
  e1B : Ball48
  e0AB : Ball48
  e1AB : Ball48
  ok : Bool
  deriving Repr

/-- Precompute all 9 `Ball48` projections and `e ≥ 0` checks once per bank entry. -/
def dualVec7ToBall (dv : DualVec7) : DualVec7Ball :=
  let bb := bOfRatQ dv.b
  let ba0 := bOfRatQ dv.a0
  let ba1 := bOfRatQ dv.a1
  let be0A := bOfRatQ dv.e0A
  let be0B := bOfRatQ dv.e0B
  let be1A := bOfRatQ dv.e1A
  let be1B := bOfRatQ dv.e1B
  let be0AB := bOfRatQ (dv.e0A + dv.e0B)
  let be1AB := bOfRatQ (dv.e1A + dv.e1B)
  let ok := dualVec7_e_nonneg dv &&
    bb.ok && ba0.ok && ba1.ok && be0A.ok && be0B.ok && be1A.ok && be1B.ok && be0AB.ok && be1AB.ok
  { b := bb, a0 := ba0, a1 := ba1, e0A := be0A, e0B := be0B, e1A := be1A, e1B := be1B,
    e0AB := be0AB, e1AB := be1AB, ok := ok }

/-- Semantic enclosure predicate for `DualVec7Ball` over a rational `DualVec7`. -/
structure DualVec7Ball.Contains (dvB : DualVec7Ball) (dv : DualVec7) : Prop where
  e0A_nn : 0 ≤ (dv.e0A : ℝ)
  e0B_nn : 0 ≤ (dv.e0B : ℝ)
  e1A_nn : 0 ≤ (dv.e1A : ℝ)
  e1B_nn : 0 ≤ (dv.e1B : ℝ)
  b : dvB.b.contains (dv.b : ℝ)
  a0 : dvB.a0.contains (dv.a0 : ℝ)
  a1 : dvB.a1.contains (dv.a1 : ℝ)
  e0A : dvB.e0A.contains (dv.e0A : ℝ)
  e0B : dvB.e0B.contains (dv.e0B : ℝ)
  e1A : dvB.e1A.contains (dv.e1A : ℝ)
  e1B : dvB.e1B.contains (dv.e1B : ℝ)
  e0AB : dvB.e0AB.contains ((dv.e0A + dv.e0B : ℚ) : ℝ)
  e1AB : dvB.e1AB.contains ((dv.e1A + dv.e1B : ℚ) : ℝ)

theorem dualVec7ToBall_sound {dv : DualVec7} (hok : (dualVec7ToBall dv).ok = true) :
    (dualVec7ToBall dv).Contains dv := by
  unfold dualVec7ToBall at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnn, hb⟩, ha0⟩, ha1⟩, he0A⟩, he0B⟩, he1A⟩, he1B⟩, he0AB⟩, he1AB⟩
  have hnn' := dualVec7_e_nonneg_sound hnn
  exact ⟨hnn'.1, hnn'.2.1, hnn'.2.2.1, hnn'.2.2.2,
    bOfRatQ_sound hb, bOfRatQ_sound ha0, bOfRatQ_sound ha1,
    bOfRatQ_sound he0A, bOfRatQ_sound he0B, bOfRatQ_sound he1A, bOfRatQ_sound he1B,
    bOfRatQ_sound he0AB, bOfRatQ_sound he1AB⟩

/-- Balanced binary tree storing preconverted `DualVec7Ball` entries for `O(log B)` lookup. -/
inductive DualBankBallTree where
  | empty
  | leaf (dvB : DualVec7Ball)
  | node (lo hi : DualBankBallTree)
  deriving Repr

/-- Depth-indexed `O(log B)` lookup into `DualBankBallTree` using low-bit branching (`p % 2`). -/
def DualBankBallTree.lookup : DualBankBallTree → Nat → Nat → Option DualVec7Ball
  | .empty, _, _ => none
  | .leaf dvB, 0, _ => some dvB
  | .leaf _, _ + 1, _ => none
  | .node lo hi, d + 1, p =>
    if p % 2 == 0 then lo.lookup d (p / 2) else hi.lookup d (p / 2)
  | .node _ _, 0, _ => none

/-- Universal `Prop` predicate over all leaves of a `DualBankBallTree`. -/
def DualBankBallTree.All (P : DualVec7Ball → Prop) : DualBankBallTree → Prop
  | .empty => True
  | .leaf dvB => P dvB
  | .node lo hi => lo.All P ∧ hi.All P

theorem DualBankBallTree.lookup_mem {t : DualBankBallTree} {d p : Nat} {dvB : DualVec7Ball}
    {P : DualVec7Ball → Prop} (ht : t.All P) (hl : t.lookup d p = some dvB) : P dvB := by
  induction t generalizing d p with
  | empty => simp [DualBankBallTree.lookup] at hl
  | leaf dvB' =>
    cases d with
    | zero =>
      simp only [DualBankBallTree.lookup, Option.some.injEq] at hl
      subst hl; exact ht
    | succ d' => simp [DualBankBallTree.lookup] at hl
  | node lo hi ihlo ihhi =>
    cases d with
    | zero => simp [DualBankBallTree.lookup] at hl
    | succ d' =>
      simp only [DualBankBallTree.lookup] at hl
      rcases ht with ⟨htlo, hthi⟩
      split_ifs at hl with hmod
      · exact ihlo htlo hl
      · exact ihhi hthi hl

/-- Convert an entire `DualBankTree` into a `DualBankBallTree` ONCE before tree traversal. -/
def DualBankTree.toBallTree : DualBankTree → DualBankBallTree
  | .empty => .empty
  | .leaf dv => .leaf (dualVec7ToBall dv)
  | .node lo hi => .node lo.toBallTree hi.toBallTree

theorem DualBankTree.toBallTree_all {t : DualBankTree} {P : DualVec7 → Prop}
    (ht : t.All P) :
    t.toBallTree.All (fun dvB => dvB.ok = true → ∃ dv, dvB.Contains dv ∧ P dv) := by
  induction t with
  | empty => trivial
  | leaf dv =>
    intro hok
    exact ⟨dv, dualVec7ToBall_sound hok, ht⟩
  | node lo hi ihlo ihhi =>
    exact ⟨ihlo ht.1, ihhi ht.2⟩

end DualBankTree

/-! ### 2. `FastBandConst`: Precomputed Band-Level Enclosures -/

section FastBandConst

/-- Precomputed band-level `Ball48` data verified ONCE per shard (`fastBandConst_ok`). -/
structure FastBandConst where
  bThLo : List Ball48
  bThHi : List Ball48
  bt2Lo : Ball48
  bt2Hi : Ball48
  bDCoefs : List Ball48
  bt2D : Ball48
  bSagH : Ball48
  bRatioSq : Ball48
  isQuad : Bool
  deriving Repr, DecidableEq

/-- Canonical constructor of `FastBandConst` from `(B, rLo, rHi)`. -/
def FastBandConst.ofBasis (B : MidRhoBasis) (rLo rHi : ℚ) : FastBandConst :=
  let rBoxLo := fastRatInterval rLo rLo
  let rBoxHi := fastRatInterval rHi rHi
  let bThLo := B.thetaBall rBoxLo
  let bThHi := B.thetaBall rBoxHi
  let bt2Lo := bEvalUT2 B.powers B.mMax bThLo (bHRho rBoxLo.toBall)
  let bt2Hi := bEvalUT2 B.powers B.mMax bThHi (bHRho rBoxHi.toBall)
  let bpA := bOfRatQ ((1 + rLo) / 2)
  let bdB := bOfRatQ ((1 - rHi) / 2)
  let bSagH := bMul (bOfRatQ (((rHi - rLo) * (rHi - rLo)) / 256))
    (bAdd (bDiv b1 (bMul bpA (bSqrt bpA))) (bDiv b1 (bMul bdB (bSqrt bdB))))
  let ratio := (rHi - rLo) / (B.rhoHiQ - B.rhoLoQ)
  let bRatioSq := bOfRatQ (ratio * ratio)
  match B.coefs with
  | .lin _ _ =>
    { bThLo, bThHi, bt2Lo, bt2Hi, bDCoefs := [], bt2D := b0, bSagH, bRatioSq, isQuad := false }
  | .quad a b d =>
    let bDCoefs := ((a.zip b).zip d).map (fun p => bOfRat p.2.1 p.2.2)
    let bt2D := bEvalUT2 B.powers B.mMax bDCoefs (bOfRatQ (1 / 2))
    { bThLo, bThHi, bt2Lo, bt2Hi, bDCoefs, bt2D, bSagH, bRatioSq, isQuad := true }

/-- Verify a precomputed `FastBandConst` once per shard against `(B, rLo, rHi)`. -/
def fastBandConst_ok (B : MidRhoBasis) (rLo rHi : ℚ) (fc : FastBandConst) : Bool :=
  !(Nat.beq B.rhoLoD 0) && !(Nat.beq B.rhoHiD 0) &&
    decide (0 < rLo ∧ rLo ≤ rHi ∧ rHi < 1 ∧ B.rhoLoQ < B.rhoHiQ) &&
    (fc == FastBandConst.ofBasis B rLo rHi) &&
    fc.bThLo.all (·.ok) && fc.bThHi.all (·.ok) &&
    fc.bt2Lo.ok && fc.bt2Hi.ok &&
    fc.bDCoefs.all (·.ok) && (!fc.isQuad || fc.bt2D.ok) &&
    fc.bSagH.ok && fc.bRatioSq.ok

/-- Semantic soundness bundle extracted once from `fastBandConst_ok = true`. -/
structure FastBandConstSound (B : MidRhoBasis) (rLo rHi : ℚ) (fc : FastBandConst) : Prop where
  hrLo_pos : (0 : ℝ) < (rLo : ℝ)
  hrLoHi : (rLo : ℝ) ≤ (rHi : ℝ)
  hrHi_lt1 : (rHi : ℝ) < 1
  hband : B.rhoLoR < B.rhoHiR
  hbThLo : List.Forall₂ Ball48.contains fc.bThLo (B.thetaAt (rLo : ℝ))
  hbThHi : List.Forall₂ Ball48.contains fc.bThHi (B.thetaAt (rHi : ℝ))
  hbt2Lo : fc.bt2Lo.contains (evalUT2 B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (hRho (rLo : ℝ)))
  hbt2Hi : fc.bt2Hi.contains (evalUT2 B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (hRho (rHi : ℝ)))
  hbSagH_c : fc.bSagH.contains
    ((((rHi : ℝ) - (rLo : ℝ)) ^ 2 / 256) *
      (1 / (((1 + (rLo : ℝ)) / 2) * Real.sqrt ((1 + (rLo : ℝ)) / 2)) +
       1 / (((1 - (rHi : ℝ)) / 2) * Real.sqrt ((1 - (rHi : ℝ)) / 2))))
  hbSagH_nn : 0 ≤ (((rHi : ℝ) - (rLo : ℝ)) ^ 2 / 256) *
      (1 / (((1 + (rLo : ℝ)) / 2) * Real.sqrt ((1 + (rLo : ℝ)) / 2)) +
       1 / (((1 - (rHi : ℝ)) / 2) * Real.sqrt ((1 - (rHi : ℝ)) / 2)))
  hRatioSq_c : fc.bRatioSq.contains
    (((((rHi : ℝ) - (rLo : ℝ)) / (B.rhoHiR - B.rhoLoR)) *
      (((rHi : ℝ) - (rLo : ℝ)) / (B.rhoHiR - B.rhoLoR))))
  hquad : match B.coefs with
    | .lin _ _ => fc.isQuad = false
    | .quad a b d =>
      let dReal := (((a.zip b).zip d).map (fun p => pairToReal p.2))
      fc.isQuad = true ∧
      List.Forall₂ Ball48.contains fc.bDCoefs dReal ∧
      fc.bt2D.contains (evalUT2 B.powersQ B.mMax dReal (1 / 2))

theorem fastBandConst_sound {B : MidRhoBasis} {rLo rHi : ℚ} {fc : FastBandConst}
    (hok : fastBandConst_ok B rLo rHi fc = true) : FastBandConstSound B rLo rHi fc := by
  unfold fastBandConst_ok at hok
  have hp10 := (Bool.and_eq_true _ _).mp hok
  have hp9 := (Bool.and_eq_true _ _).mp hp10.1
  have hp8 := (Bool.and_eq_true _ _).mp hp9.1
  have hp7 := (Bool.and_eq_true _ _).mp hp8.1
  have hp6 := (Bool.and_eq_true _ _).mp hp7.1
  have hp5 := (Bool.and_eq_true _ _).mp hp6.1
  have hp4 := (Bool.and_eq_true _ _).mp hp5.1
  have hp3 := (Bool.and_eq_true _ _).mp hp4.1
  have hp2 := (Bool.and_eq_true _ _).mp hp3.1
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hbds := of_decide_eq_true hp1.2
  have hfc_eq : fc = FastBandConst.ofBasis B rLo rHi := beq_iff_eq.mp hp2.2
  have hrLo_pos : (0 : ℝ) < (rLo : ℝ) := by exact_mod_cast hbds.1
  have hrLoHi : (rLo : ℝ) ≤ (rHi : ℝ) := by exact_mod_cast hbds.2.1
  have hrHi_lt1 : (rHi : ℝ) < 1 := by exact_mod_cast hbds.2.2.1
  have hband : B.rhoLoR < B.rhoHiR := by
    have hqB : ((B.rhoLoQ : ℚ) : ℝ) < ((B.rhoHiQ : ℚ) : ℝ) := by exact_mod_cast hbds.2.2.2
    unfold MidRhoBasis.rhoLoQ MidRhoBasis.rhoHiQ at hqB
    unfold MidRhoBasis.rhoLoR MidRhoBasis.rhoHiR
    push_cast at hqB; exact hqB
  have hrLo_abs : |(rLo : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrHi_abs : |(rHi : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrLo_mem : (fastRatInterval rLo rLo).mem (rLo : ℝ) := fastRatInterval_mem le_rfl le_rfl
  have hrHi_mem : (fastRatInterval rHi rHi).mem (rHi : ℝ) := fastRatInterval_mem le_rfl le_rfl
  have hbThLo_eq : fc.bThLo = B.thetaBall (fastRatInterval rLo rLo) := by
    rw [hfc_eq]; unfold FastBandConst.ofBasis; cases B.coefs <;> rfl
  have hbThHi_eq : fc.bThHi = B.thetaBall (fastRatInterval rHi rHi) := by
    rw [hfc_eq]; unfold FastBandConst.ofBasis; cases B.coefs <;> rfl
  have hbt2Lo_eq : fc.bt2Lo = bEvalUT2 B.powers B.mMax fc.bThLo (bHRho (fastRatInterval rLo rLo).toBall) := by
    rw [hbThLo_eq, hfc_eq]; unfold FastBandConst.ofBasis; cases B.coefs <;> rfl
  have hbt2Hi_eq : fc.bt2Hi = bEvalUT2 B.powers B.mMax fc.bThHi (bHRho (fastRatInterval rHi rHi).toBall) := by
    rw [hbThHi_eq, hfc_eq]; unfold FastBandConst.ofBasis; cases B.coefs <;> rfl
  have hThLo : List.Forall₂ Ball48.contains fc.bThLo (B.thetaAt (rLo : ℝ)) := by
    rw [hbThLo_eq]
    exact thetaEnclosure_sound B (fastRatInterval rLo rLo) hrLo_mem hband (hbThLo_eq ▸ hp3.2)
  have hThHi : List.Forall₂ Ball48.contains fc.bThHi (B.thetaAt (rHi : ℝ)) := by
    rw [hbThHi_eq]
    exact thetaEnclosure_sound B (fastRatInterval rHi rHi) hrHi_mem hband (hbThHi_eq ▸ hp4.2)
  have hbHLo_ok : (bHRho (fastRatInterval rLo rLo).toBall).ok = true := by
    have h := hp5.2; rw [hbt2Lo_eq] at h; exact bEvalUT2_bH_ok' h
  have hbHHi_ok : (bHRho (fastRatInterval rHi rHi).toBall).ok = true := by
    have h := hp6.2; rw [hbt2Hi_eq] at h; exact bEvalUT2_bH_ok' h
  have hrLoBall_ok : (fastRatInterval rLo rLo).toBall.ok = true := by
    unfold bHRho at hbHLo_ok
    exact (bAdd_ok_imp (bDiv_ok_imp (bClamp01_ok_imp'' (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp hbHLo_ok).1).1))).1).2
  have hrHiBall_ok : (fastRatInterval rHi rHi).toBall.ok = true := by
    unfold bHRho at hbHHi_ok
    exact (bAdd_ok_imp (bDiv_ok_imp (bClamp01_ok_imp'' (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp hbHHi_ok).1).1))).1).2
  have ht2Lo : fc.bt2Lo.contains (evalUT2 B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (hRho (rLo : ℝ))) := by
    rw [hbt2Lo_eq]
    simpa [MidRhoBasis.powersQ] using bEvalUT2_sound B.powers B.mMax hThLo
      (bHRho_sound ((fastRatInterval rLo rLo).toBall_sound hrLo_mem hrLoBall_ok) hrLo_abs hbHLo_ok)
      (hbt2Lo_eq ▸ hp5.2)
  have ht2Hi : fc.bt2Hi.contains (evalUT2 B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (hRho (rHi : ℝ))) := by
    rw [hbt2Hi_eq]
    simpa [MidRhoBasis.powersQ] using bEvalUT2_sound B.powers B.mMax hThHi
      (bHRho_sound ((fastRatInterval rHi rHi).toBall_sound hrHi_mem hrHiBall_ok) hrHi_abs hbHHi_ok)
      (hbt2Hi_eq ▸ hp6.2)
  have hbSagH_eq : fc.bSagH =
      bMul (bOfRatQ (((rHi - rLo) * (rHi - rLo)) / 256))
        (bAdd (bDiv b1 (bMul (bOfRatQ ((1 + rLo) / 2)) (bSqrt (bOfRatQ ((1 + rLo) / 2)))))
              (bDiv b1 (bMul (bOfRatQ ((1 - rHi) / 2)) (bSqrt (bOfRatQ ((1 - rHi) / 2)))))) := by
    rw [hfc_eq]; unfold FastBandConst.ofBasis; cases B.coefs <;> rfl
  have hbSagH_ok := hp9.2
  rw [hbSagH_eq] at hbSagH_ok
  set pA : ℝ := (1 + (rLo : ℝ)) / 2
  set dB : ℝ := (1 - (rHi : ℝ)) / 2
  set sagH : ℝ := (((rHi : ℝ) - (rLo : ℝ)) ^ 2 / 256) * (1 / (pA * Real.sqrt pA) + 1 / (dB * Real.sqrt dB))
  have hSagH_mul := bMul_ok_imp hbSagH_ok
  have hSagH_add := bAdd_ok_imp hSagH_mul.2
  have hpA_div := bDiv_ok_imp hSagH_add.1
  have hdB_div := bDiv_ok_imp hSagH_add.2
  have hpA_mul := bMul_ok_imp hpA_div.2
  have hdB_mul := bMul_ok_imp hdB_div.2
  have hpA_c : (bOfRatQ ((1 + rLo) / 2)).contains pA := by simpa [pA] using bOfRatQ_sound hpA_mul.1
  have hdB_c : (bOfRatQ ((1 - rHi) / 2)).contains dB := by simpa [dB] using bOfRatQ_sound hdB_mul.1
  have hSagH_eq_r : ((((rHi - rLo) * (rHi - rLo)) / 256 : ℚ) : ℝ) *
      (1 / (pA * Real.sqrt pA) + 1 / (dB * Real.sqrt dB)) = sagH := by
    dsimp [sagH]; push_cast; ring
  have hbSagH_c : fc.bSagH.contains sagH := by
    rw [hbSagH_eq, ← hSagH_eq_r]
    exact bMul_sound (bOfRatQ_sound hSagH_mul.1)
      (bAdd_sound
        (bDiv_sound b1_sound (bMul_sound hpA_c (bSqrt_sound hpA_c hpA_mul.2).2 hpA_div.2) hSagH_add.1).2
        (bDiv_sound b1_sound (bMul_sound hdB_c (bSqrt_sound hdB_c hdB_mul.2).2 hdB_div.2) hSagH_add.2).2
        hSagH_mul.2)
      hbSagH_ok
  have hbSagH_nn : 0 ≤ sagH := by
    have hpA_pos : 0 < pA := by dsimp [pA]; linarith
    have hdB_pos : 0 < dB := by dsimp [dB]; linarith
    dsimp [sagH]; positivity
  have hbRatioSq_eq : fc.bRatioSq =
      bOfRatQ (((rHi - rLo) / (B.rhoHiQ - B.rhoLoQ)) * ((rHi - rLo) / (B.rhoHiQ - B.rhoLoQ))) := by
    rw [hfc_eq]; unfold FastBandConst.ofBasis; cases B.coefs <;> rfl
  have hRatioSq_c : fc.bRatioSq.contains
      ((((rHi : ℝ) - (rLo : ℝ)) / (B.rhoHiR - B.rhoLoR)) *
       (((rHi : ℝ) - (rLo : ℝ)) / (B.rhoHiR - B.rhoLoR))) := by
    have h := bOfRatQ_sound (hbRatioSq_eq ▸ hp10.2)
    have hratio : ((rHi : ℝ) - (rLo : ℝ)) / ((B.rhoHiQ : ℝ) - (B.rhoLoQ : ℝ)) =
        ((rHi : ℝ) - (rLo : ℝ)) / (B.rhoHiR - B.rhoLoR) := by
      unfold MidRhoBasis.rhoLoQ MidRhoBasis.rhoHiQ MidRhoBasis.rhoLoR MidRhoBasis.rhoHiR
      push_cast; rfl
    rw [hbRatioSq_eq]
    push_cast at h
    rwa [hratio] at h
  refine ⟨hrLo_pos, hrLoHi, hrHi_lt1, hband, hThLo, hThHi, ht2Lo, ht2Hi, hbSagH_c, hbSagH_nn, hRatioSq_c, ?_⟩
  cases hcoef : B.coefs with
  | lin thLo thHi =>
    rw [hfc_eq]; unfold FastBandConst.ofBasis; simp [hcoef]
  | quad a b d =>
    have hisq : fc.isQuad = true := by
      rw [hfc_eq]; unfold FastBandConst.ofBasis; simp [hcoef]
    have hbD_eq : fc.bDCoefs = ((a.zip b).zip d).map (fun p => bOfRat p.2.1 p.2.2) := by
      rw [hfc_eq]; unfold FastBandConst.ofBasis; simp [hcoef]
    have hbt2D_eq : fc.bt2D = bEvalUT2 B.powers B.mMax fc.bDCoefs (bOfRatQ (1 / 2)) := by
      rw [hbD_eq, hfc_eq]; unfold FastBandConst.ofBasis; simp [hcoef]
    have hD_all : (((a.zip b).zip d).map (fun p => bOfRat p.2.1 p.2.2)).all (·.ok) = true := by
      simpa [hbD_eq] using hp7.2
    have hD_f2 : List.Forall₂ Ball48.contains fc.bDCoefs (((a.zip b).zip d).map (fun p => pairToReal p.2)) := by
      rw [hbD_eq]
      clear hfc_eq hbThLo_eq hbThHi_eq hbt2Lo_eq hbt2Hi_eq hThLo hThHi hbHLo_ok hbHHi_ok
        hrLoBall_ok hrHiBall_ok ht2Lo ht2Hi hbSagH_eq hbSagH_ok hbSagH_c hbRatioSq_eq hRatioSq_c
      generalize ((a.zip b).zip d) = xs at hD_all ⊢
      revert hD_all
      induction xs with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hD_all
        simp only [List.map_cons, List.all_cons, Bool.and_eq_true, List.forall₂_cons] at hD_all ⊢
        exact ⟨(bOfRat_sound hd.2.1 hd.2.2 hD_all.1).2, ih hD_all.2⟩
    have hbt2D_ok : fc.bt2D.ok = true := by simpa [hisq] using hp8.2
    have hbt2D_ok' : (bEvalUT2 B.powers B.mMax fc.bDCoefs (bOfRatQ (1 / 2))).ok = true := hbt2D_eq ▸ hbt2D_ok
    have hbHalf_ok : (bOfRatQ (1 / 2)).ok = true := bEvalUT2_bH_ok' hbt2D_ok'
    have hbHalf_c : (bOfRatQ (1 / 2)).contains (1 / 2 : ℝ) := by simpa using bOfRatQ_sound hbHalf_ok
    have ht2D_c : fc.bt2D.contains
        (evalUT2 B.powersQ B.mMax (((a.zip b).zip d).map (fun p => pairToReal p.2)) (1 / 2)) := by
      rw [hbt2D_eq]
      simpa [MidRhoBasis.powersQ] using bEvalUT2_sound B.powers B.mMax hD_f2 hbHalf_c hbt2D_ok'
    exact ⟨hisq, hD_f2, ht2D_c⟩

end FastBandConst

/-! ### 3. Fast 4-Corner Interpolated Box Checker Using `FastBandConst` -/

section FastBox4Interp

private def fastBQuarter : Ball48 := bOfRatQ (1 / 4)

private def fastB4 : Ball48 := bOfRatQ 4

private lemma fastBQuarter_sound : fastBQuarter.contains ((1 / 4 : ℚ) : ℝ) := by
  refine bOfRatQ_sound ?_
  have hnum : (1 / 4 : ℚ).num = 1 := by norm_num
  have hden : (1 / 4 : ℚ).den = 4 := by norm_num
  simp only [bOfRatQ, hnum, hden]
  decide

private lemma fastB4_sound : fastB4.contains ((4 : ℚ) : ℝ) :=
  bOfRatQ_sound (by decide)

private def fastCrossErrBallB (powers : List (Nat × Nat)) (mMax : Nat)
    (fc : FastBandConst) (dvLoB dvHiB : DualVec7Ball)
    (bc0 bc1 b1mc0 b1mc1 : Ball48) : Ball48 :=
  let bDiffU := fun bx : Ball48 =>
    bSub (bEvalUOfT2 powers mMax fc.bThHi fc.bt2Hi bx)
         (bEvalUOfT2 powers mMax fc.bThLo fc.bt2Lo bx)
  let bCrossSum :=
    bAdd
      (bAdd (bMul (bSub dvHiB.e0A dvLoB.e0A) (bDiffU bc0))
            (bMul (bSub dvHiB.e0B dvLoB.e0B) (bDiffU b1mc0)))
      (bAdd (bMul (bSub dvHiB.e1A dvLoB.e1A) (bDiffU bc1))
            (bMul (bSub dvHiB.e1B dvLoB.e1B) (bDiffU b1mc1)))
  bMul fastBQuarter (bAbsMax bCrossSum)

private def fastHRhoErrBallB (fc : FastBandConst) (dvLoB dvHiB : DualVec7Ball)
    (bc0 bc1 : Ball48) : Ball48 :=
  let bE0 := bHull dvLoB.e0AB dvHiB.e0AB
  let bE1 := bHull dvLoB.e1AB dvHiB.e1AB
  let bM := bDiv (bAdd bc0 bc1) b2
  let bD := bDiv (bSub bc1 bc0) b2
  let bCh := bMul fastB4
    (bSub
      (bAdd (bMul (bSub (bAdd bE0 bE1) b1) (bMul bM (bSub b1 bM)))
            (bMul (bMul (bSub bE1 bE0) (bSub b1 (bMul b2 bM))) bD))
      (bMul (bAdd bE0 bE1) (bMul bD bD)))
  bMul (bAbsMax bCh) fc.bSagH

private def fastQuadErrBallB (powers : List (Nat × Nat)) (mMax : Nat)
    (fc : FastBandConst) (dvLoB dvHiB : DualVec7Ball)
    (bc0 bc1 b1mc0 b1mc1 : Ball48) : Ball48 :=
  if !fc.isQuad then b0
  else
    let bM := bDiv (bAdd bc0 bc1) b2
    let bPhiD := fun bx : Ball48 => bSub (bEvalUOfT2 powers mMax fc.bDCoefs fc.bt2D bx) bx
    let bE0A := bHull dvLoB.e0A dvHiB.e0A
    let bE0B := bHull dvLoB.e0B dvHiB.e0B
    let bE1A := bHull dvLoB.e1A dvHiB.e1A
    let bE1B := bHull dvLoB.e1B dvHiB.e1B
    let bPhiTerm := bSub
      (bAdd (bAdd (bMul bE0A (bPhiD bc0)) (bMul bE0B (bPhiD b1mc0)))
            (bAdd (bMul bE1A (bPhiD bc1)) (bMul bE1B (bPhiD b1mc1))))
      (bPhiD bM)
    bMul fc.bRatioSq (bAbsMax bPhiTerm)

private def fastInterpErrBallB (powers : List (Nat × Nat)) (mMax : Nat)
    (fc : FastBandConst) (dvLoB dvHiB : DualVec7Ball)
    (bc0 bc1 b1mc0 b1mc1 : Ball48) : Ball48 :=
  let bCross := fastCrossErrBallB powers mMax fc dvLoB dvHiB bc0 bc1 b1mc0 b1mc1
  let bHRho := fastHRhoErrBallB fc dvLoB dvHiB bc0 bc1
  let bQuad := fastQuadErrBallB powers mMax fc dvLoB dvHiB bc0 bc1 b1mc0 b1mc1
  bAdd bCross (bAdd bHRho bQuad)

@[inline] private def fastCornerMarginB_b (bu0 bu0' bErr : Ball48) (dvB : DualVec7Ball)
    (strict : Bool) (bc0 bc1 du0 du1m0 du1 du1m1 dMid : Ball48) : Bool :=
  let hlin := bAdd dvB.b (bAdd (bMul dvB.a0 bc0) (bMul dvB.a1 bc1))
  let he0 := bAdd (bMul dvB.e0A du0) (bMul dvB.e0B du1m0)
  let he1 := bAdd (bMul dvB.e1A du1) (bMul dvB.e1B du1m1)
  let hrhs := bAdd hlin (bAdd he0 he1)
  let htan := bAdd bu0 (bMul bu0' dMid)
  let margin := bSub (bSub hrhs htan) bErr
  if strict then bIsPos margin else bIsNonneg margin

private def fastCorners4SubB_ok (powers : List (Nat × Nat)) (mMax : Nat)
    (bTh : List Ball48) (bt2 bErr : Ball48) (dvB : DualVec7Ball) (strict : Bool)
    (bm0 bc0a b1mc0a bc0b b1mc0b bc1a b1mc1a bc1b b1mc1b d00 d01 d10 d11 : Ball48) : Bool :=
  let bu0 := bEvalUOfT2 powers mMax bTh bt2 bm0
  let bu0' := bEvalU'OfT2 powers mMax bTh bt2 bm0
  let du0a := bSub (bEvalUOfT2 powers mMax bTh bt2 bc0a) bc0a
  let du1m0a := bSub (bEvalUOfT2 powers mMax bTh bt2 b1mc0a) b1mc0a
  let du0b := bSub (bEvalUOfT2 powers mMax bTh bt2 bc0b) bc0b
  let du1m0b := bSub (bEvalUOfT2 powers mMax bTh bt2 b1mc0b) b1mc0b
  let du1a := bSub (bEvalUOfT2 powers mMax bTh bt2 bc1a) bc1a
  let du1m1a := bSub (bEvalUOfT2 powers mMax bTh bt2 b1mc1a) b1mc1a
  let du1b := bSub (bEvalUOfT2 powers mMax bTh bt2 bc1b) bc1b
  let du1m1b := bSub (bEvalUOfT2 powers mMax bTh bt2 b1mc1b) b1mc1b
  fastCornerMarginB_b bu0 bu0' bErr dvB strict bc0a bc1a du0a du1m0a du1a du1m1a d00 &&
    fastCornerMarginB_b bu0 bu0' bErr dvB strict bc0a bc1b du0a du1m0a du1b du1m1b d01 &&
    fastCornerMarginB_b bu0 bu0' bErr dvB strict bc0b bc1a du0b du1m0b du1a du1m1a d10 &&
    fastCornerMarginB_b bu0 bu0' bErr dvB strict bc0b bc1b du0b du1m0b du1b du1m1b d11

/-- Precomputed-constant 4-corner interpolated box checker using preconverted `DualVec7Ball`s
    and hoisting all `bOfRatQ` corner/midpoint conversions ONCE per box. -/
def fastBox4InterpB_ok (powers : List (Nat × Nat)) (mMax : Nat)
    (fc : FastBandConst) (dvLoB dvHiB : DualVec7Ball)
    (c₀a c₀b c₁a c₁b : ℚ) (strict : Bool) : Bool :=
  let m0 := ((c₀a + c₀b) / 2 + (c₁a + c₁b) / 2) / 2
  if !(dvLoB.ok && dvHiB.ok &&
      decide (0 ≤ c₀a ∧ c₀a ≤ c₀b ∧ c₀b ≤ 1 ∧
              0 ≤ c₁a ∧ c₁a ≤ c₁b ∧ c₁b ≤ 1 ∧ 0 < m0 ∧ m0 < 1))
  then false
  else
    let bc0 := (fastRatInterval c₀a c₀b).toBall
    let bc1 := (fastRatInterval c₁a c₁b).toBall
    let b1mc0 := bSub b1 bc0
    let b1mc1 := bSub b1 bc1
    let bErr := fastInterpErrBallB powers mMax fc dvLoB dvHiB bc0 bc1 b1mc0 b1mc1
    let bm0 := bOfRatQ m0
    let bc0a := bOfRatQ c₀a
    let b1mc0a := bOfRatQ (1 - c₀a)
    let bc0b := bOfRatQ c₀b
    let b1mc0b := bOfRatQ (1 - c₀b)
    let bc1a := bOfRatQ c₁a
    let b1mc1a := bOfRatQ (1 - c₁a)
    let bc1b := bOfRatQ c₁b
    let b1mc1b := bOfRatQ (1 - c₁b)
    let d00 := bOfRatQ ((c₀a + c₁a) / 2 - m0)
    let d01 := bOfRatQ ((c₀a + c₁b) / 2 - m0)
    let d10 := bOfRatQ ((c₀b + c₁a) / 2 - m0)
    let d11 := bOfRatQ ((c₀b + c₁b) / 2 - m0)
    bErr.ok &&
      fastCorners4SubB_ok powers mMax fc.bThLo fc.bt2Lo bErr dvLoB strict
        bm0 bc0a b1mc0a bc0b b1mc0b bc1a b1mc1a bc1b b1mc1b d00 d01 d10 d11 &&
      fastCorners4SubB_ok powers mMax fc.bThHi fc.bt2Hi bErr dvHiB strict
        bm0 bc0a b1mc0a bc0b b1mc0b bc1a b1mc1a bc1b b1mc1b d00 d01 d10 d11

/-- Precomputed-constant 4-corner interpolated box checker (`FastBandConst` reused across boxes). -/
def fastBox4Interp_ok (powers : List (Nat × Nat)) (mMax : Nat)
    (fc : FastBandConst) (dvLo dvHi : DualVec7)
    (c₀a c₀b c₁a c₁b : ℚ) (strict : Bool) : Bool :=
  fastBox4InterpB_ok powers mMax fc (dualVec7ToBall dvLo) (dualVec7ToBall dvHi) c₀a c₀b c₁a c₁b strict

private lemma fastCrossErrB_sound
    (B : MidRhoBasis) (rLo rHi : ℚ) (fc : FastBandConst)
    {dvLo dvHi : DualVec7} (dvLoB dvHiB : DualVec7Ball)
    (hdvLo : dvLoB.Contains dvLo) (hdvHi : dvHiB.Contains dvHi)
    {bc0 bc1 b1mc0 b1mc1 : Ball48} {t c₀ c₁ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc0_0 : 0 ≤ c₀) (hc0_1 : c₀ ≤ 1) (hc1_0 : 0 ≤ c₁) (hc1_1 : c₁ ≤ 1)
    (hThLo : List.Forall₂ Ball48.contains fc.bThLo (B.thetaAt (rLo : ℝ)))
    (hThHi : List.Forall₂ Ball48.contains fc.bThHi (B.thetaAt (rHi : ℝ)))
    (ht2Lo : fc.bt2Lo.contains (evalUT2 B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (hRho (rLo : ℝ))))
    (ht2Hi : fc.bt2Hi.contains (evalUT2 B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (hRho (rHi : ℝ))))
    (hbc0 : bc0.contains c₀) (hbc1 : bc1.contains c₁)
    (hb1mc0 : b1mc0.contains (1 - c₀)) (hb1mc1 : b1mc1.contains (1 - c₁))
    (hCross_ok : (fastCrossErrBallB B.powers B.mMax fc dvLoB dvHiB bc0 bc1 b1mc0 b1mc1).ok = true) :
    let S_cross : ℝ :=
      ((dvHi.e0A : ℝ) - (dvLo.e0A : ℝ)) * (evalUBasis B (rHi : ℝ) c₀ - evalUBasis B (rLo : ℝ) c₀) +
      ((dvHi.e0B : ℝ) - (dvLo.e0B : ℝ)) * (evalUBasis B (rHi : ℝ) (1 - c₀) - evalUBasis B (rLo : ℝ) (1 - c₀)) +
      ((dvHi.e1A : ℝ) - (dvLo.e1A : ℝ)) * (evalUBasis B (rHi : ℝ) c₁ - evalUBasis B (rLo : ℝ) c₁) +
      ((dvHi.e1B : ℝ) - (dvLo.e1B : ℝ)) * (evalUBasis B (rHi : ℝ) (1 - c₁) - evalUBasis B (rLo : ℝ) (1 - c₁))
    ∃ E_cross : ℝ,
      (fastCrossErrBallB B.powers B.mMax fc dvLoB dvHiB bc0 bc1 b1mc0 b1mc1).contains E_cross ∧
      t * (1 - t) * S_cross ≤ E_cross := by
  intro S_cross
  unfold fastCrossErrBallB at hCross_ok ⊢
  dsimp only at hCross_ok ⊢
  have hCross_mul := bMul_ok_imp hCross_ok
  have hCross_abs_ok := hCross_mul.2
  have hCrossSum_ok := bAbsMax_ok_imp' hCross_abs_ok
  have hcs1 := bAdd_ok_imp hCrossSum_ok
  have hcsL := bAdd_ok_imp hcs1.1
  have hcsR := bAdd_ok_imp hcs1.2
  have hdiff0A_ok := (bMul_ok_imp hcsL.1).2
  have hdiff0B_ok := (bMul_ok_imp hcsL.2).2
  have hdiff1A_ok := (bMul_ok_imp hcsR.1).2
  have hdiff1B_ok := (bMul_ok_imp hcsR.2).2
  have h0A := bSub_sound
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThHi ht2Hi hbc0 hc0_0 (bSub_ok_imp hdiff0A_ok).1)
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThLo ht2Lo hbc0 hc0_0 (bSub_ok_imp hdiff0A_ok).2)
    hdiff0A_ok
  have h0B := bSub_sound
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThHi ht2Hi hb1mc0 (by linarith) (bSub_ok_imp hdiff0B_ok).1)
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThLo ht2Lo hb1mc0 (by linarith) (bSub_ok_imp hdiff0B_ok).2)
    hdiff0B_ok
  have h1A := bSub_sound
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThHi ht2Hi hbc1 hc1_0 (bSub_ok_imp hdiff1A_ok).1)
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThLo ht2Lo hbc1 hc1_0 (bSub_ok_imp hdiff1A_ok).2)
    hdiff1A_ok
  have h1B := bSub_sound
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThHi ht2Hi hb1mc1 (by linarith) (bSub_ok_imp hdiff1B_ok).1)
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThLo ht2Lo hb1mc1 (by linarith) (bSub_ok_imp hdiff1B_ok).2)
    hdiff1B_ok
  have m0A := bMul_sound (bSub_sound hdvHi.e0A hdvLo.e0A (bMul_ok_imp hcsL.1).1) h0A hcsL.1
  have m0B := bMul_sound (bSub_sound hdvHi.e0B hdvLo.e0B (bMul_ok_imp hcsL.2).1) h0B hcsL.2
  have m1A := bMul_sound (bSub_sound hdvHi.e1A hdvLo.e1A (bMul_ok_imp hcsR.1).1) h1A hcsR.1
  have m1B := bMul_sound (bSub_sound hdvHi.e1B hdvLo.e1B (bMul_ok_imp hcsR.2).1) h1B hcsR.2
  have hCrossSum_c : (bAdd
      (bAdd (bMul (bSub dvHiB.e0A dvLoB.e0A)
              (bSub (bEvalUOfT2 B.powers B.mMax fc.bThHi fc.bt2Hi bc0)
                    (bEvalUOfT2 B.powers B.mMax fc.bThLo fc.bt2Lo bc0)))
            (bMul (bSub dvHiB.e0B dvLoB.e0B)
              (bSub (bEvalUOfT2 B.powers B.mMax fc.bThHi fc.bt2Hi b1mc0)
                    (bEvalUOfT2 B.powers B.mMax fc.bThLo fc.bt2Lo b1mc0))))
      (bAdd (bMul (bSub dvHiB.e1A dvLoB.e1A)
              (bSub (bEvalUOfT2 B.powers B.mMax fc.bThHi fc.bt2Hi bc1)
                    (bEvalUOfT2 B.powers B.mMax fc.bThLo fc.bt2Lo bc1)))
            (bMul (bSub dvHiB.e1B dvLoB.e1B)
              (bSub (bEvalUOfT2 B.powers B.mMax fc.bThHi fc.bt2Hi b1mc1)
                    (bEvalUOfT2 B.powers B.mMax fc.bThLo fc.bt2Lo b1mc1))))).contains S_cross := by
    have hres := bAdd_sound (bAdd_sound m0A m0B hcs1.1) (bAdd_sound m1A m1B hcs1.2) hCrossSum_ok
    dsimp [S_cross, evalUBasis, MidRhoBasis.powersQ]; convert hres using 1; ring
  obtain ⟨M_cross, hM_cross_c, hM_cross_ge⟩ := bAbsMax_sound hCrossSum_c hCross_abs_ok
  have hCrossErr_c : (bMul fastBQuarter (bAbsMax _)).contains ((1 / 4 : ℝ) * M_cross) :=
    bMul_sound (by simpa using fastBQuarter_sound) hM_cross_c hCross_ok
  have ht1t_le : t * (1 - t) ≤ 1 / 4 := by linarith [sq_nonneg (t - 1 / 2)]
  have ht1t_nn : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  refine ⟨(1 / 4 : ℝ) * M_cross, hCrossErr_c, ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (le_trans (le_abs_self S_cross) hM_cross_ge) ht1t_nn)
    (mul_le_mul_of_nonneg_right ht1t_le (le_trans (abs_nonneg S_cross) hM_cross_ge))

private lemma fastHRhoErrB_sound
    (rLo rHi : ℚ) (fc : FastBandConst) {dvLo dvHi : DualVec7} (dvLoB dvHiB : DualVec7Ball)
    (hdvLo : dvLoB.Contains dvLo) (hdvHi : dvHiB.Contains dvHi)
    {bc0 bc1 : Ball48} {ρ t c₀ c₁ : ℝ}
    (hrLo_pos : (0 : ℝ) < (rLo : ℝ)) (hrHi_lt1 : (rHi : ℝ) < 1)
    (hρ_lo : (rLo : ℝ) ≤ ρ) (hρ_hi : ρ ≤ (rHi : ℝ))
    (hρ_eq : ρ = (1 - t) * (rLo : ℝ) + t * (rHi : ℝ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hbc0 : bc0.contains c₀) (hbc1 : bc1.contains c₁)
    (hbSagH_c : fc.bSagH.contains
      ((((rHi : ℝ) - (rLo : ℝ)) ^ 2 / 256) *
        (1 / (((1 + (rLo : ℝ)) / 2) * Real.sqrt ((1 + (rLo : ℝ)) / 2)) +
         1 / (((1 - (rHi : ℝ)) / 2) * Real.sqrt ((1 - (rHi : ℝ)) / 2)))))
    (hbSagH_nn : 0 ≤ (((rHi : ℝ) - (rLo : ℝ)) ^ 2 / 256) *
      (1 / (((1 + (rLo : ℝ)) / 2) * Real.sqrt ((1 + (rLo : ℝ)) / 2)) +
       1 / (((1 - (rHi : ℝ)) / 2) * Real.sqrt ((1 - (rHi : ℝ)) / 2))))
    (hHRho_ok : (fastHRhoErrBallB fc dvLoB dvHiB bc0 bc1).ok = true) :
    let dv_t : DualVec7R := (dvLo.toR.smul (1 - t)).add (dvHi.toR.smul t)
    let e₀_t : ℝ := dv_t.e0A + dv_t.e0B
    let e₁_t : ℝ := dv_t.e1A + dv_t.e1B
    let m_c : ℝ := (c₀ + c₁) / 2
    let C_h : ℝ := e₀_t * (c₀ * (1 - c₀)) + e₁_t * (c₁ * (1 - c₁)) - m_c * (1 - m_c)
    let Δh : ℝ := hRho ρ - ((1 - t) * hRho (rLo : ℝ) + t * hRho (rHi : ℝ))
    ∃ E_h : ℝ,
      (fastHRhoErrBallB fc dvLoB dvHiB bc0 bc1).contains E_h ∧
      -(4 * Δh * C_h) ≤ E_h := by
  intro dv_t e₀_t e₁_t m_c C_h Δh
  unfold fastHRhoErrBallB at hHRho_ok ⊢
  dsimp only at hHRho_ok ⊢
  set d_c : ℝ := (c₁ - c₀) / 2
  have hHRho_mul := bMul_ok_imp hHRho_ok
  have hCh_abs_ok := hHRho_mul.1
  have hCh_ok := bAbsMax_ok_imp' hCh_abs_ok
  have hCh_mul := bMul_ok_imp hCh_ok
  have hCh_sub := bSub_ok_imp hCh_mul.2
  have hCh_add := bAdd_ok_imp hCh_sub.1
  have hCh_t1 := bMul_ok_imp hCh_add.1
  have hCh_t2 := bMul_ok_imp hCh_add.2
  have hCh_t3 := bMul_ok_imp hCh_sub.2
  have hE0_hull_ok := (bAdd_ok_imp (bSub_ok_imp hCh_t1.1).1).1
  have hE1_hull_ok := (bAdd_ok_imp (bSub_ok_imp hCh_t1.1).1).2
  have hE0_c : (bHull dvLoB.e0AB dvHiB.e0AB).contains e₀_t := by
    have heq : e₀_t = (1 - t) * ((dvLo.e0A + dvLo.e0B : ℚ) : ℝ) + t * ((dvHi.e0A + dvHi.e0B : ℚ) : ℝ) := by
      dsimp [e₀_t, dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]; push_cast; ring
    rw [heq]
    exact bHull_sound_convex hdvLo.e0AB hdvHi.e0AB ht0 ht1 hE0_hull_ok
  have hE1_c : (bHull dvLoB.e1AB dvHiB.e1AB).contains e₁_t := by
    have heq : e₁_t = (1 - t) * ((dvLo.e1A + dvLo.e1B : ℚ) : ℝ) + t * ((dvHi.e1A + dvHi.e1B : ℚ) : ℝ) := by
      dsimp [e₁_t, dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]; push_cast; ring
    rw [heq]
    exact bHull_sound_convex hdvLo.e1AB hdvHi.e1AB ht0 ht1 hE1_hull_ok
  have hM_ok := hCh_t1.2
  have hM_c : (bDiv (bAdd bc0 bc1) b2).contains m_c :=
    (bDiv_sound (bAdd_sound hbc0 hbc1 (bDiv_ok_imp (bMul_ok_imp hM_ok).1).1) b2_sound (bMul_ok_imp hM_ok).1).2
  have hD_ok := (bMul_ok_imp hCh_t3.2).1
  have hD_c : (bDiv (bSub bc1 bc0) b2).contains d_c :=
    (bDiv_sound (bSub_sound hbc1 hbc0 (bDiv_ok_imp hD_ok).1) b2_sound hD_ok).2
  have hCh_eq : ((4 : ℚ) : ℝ) * (
      ((e₀_t + e₁_t) - 1) * (m_c * (1 - m_c)) +
      ((e₁_t - e₀_t) * (1 - 2 * m_c)) * d_c -
      (e₀_t + e₁_t) * (d_c * d_c)) = 4 * C_h := by
    have hid := ch_centered_identity' e₀_t e₁_t c₀ c₁
    dsimp [C_h, m_c, d_c] at hid ⊢
    push_cast
    rw [hid]
  have hCh_c := hCh_eq ▸
    bMul_sound fastB4_sound
      (bSub_sound
        (bAdd_sound
          (bMul_sound (bSub_sound (bAdd_sound hE0_c hE1_c (bSub_ok_imp hCh_t1.1).1) b1_sound hCh_t1.1)
            (bMul_sound hM_c (bSub_sound b1_sound hM_c (bMul_ok_imp hCh_t1.2).2) hCh_t1.2) hCh_add.1)
          (bMul_sound
            (bMul_sound (bSub_sound hE1_c hE0_c (bMul_ok_imp hCh_t2.1).1)
              (bSub_sound b1_sound (bMul_sound b2_sound hM_c (bSub_ok_imp (bMul_ok_imp hCh_t2.1).2).2) (bMul_ok_imp hCh_t2.1).2)
              hCh_t2.1)
            hD_c hCh_add.2)
          hCh_sub.1)
        (bMul_sound (bAdd_sound hE0_c hE1_c hCh_t3.1) (bMul_sound hD_c hD_c hCh_t3.2) hCh_sub.2)
        hCh_mul.2)
      hCh_ok
  obtain ⟨M_h, hM_h_c, hM_h_ge⟩ := bAbsMax_sound hCh_c hCh_abs_ok
  set sagH : ℝ := (((rHi : ℝ) - (rLo : ℝ)) ^ 2 / 256) *
    (1 / (((1 + (rLo : ℝ)) / 2) * Real.sqrt ((1 + (rLo : ℝ)) / 2)) +
     1 / (((1 - (rHi : ℝ)) / 2) * Real.sqrt ((1 - (rHi : ℝ)) / 2)))
  have hHRhoErr_c : (bMul (bAbsMax _) fc.bSagH).contains (M_h * sagH) :=
    bMul_sound hM_h_c hbSagH_c hHRho_ok
  have hsag_bds := hRho_sag_bound (by linarith only [hrLo_pos] : (-1 : ℝ) < (rLo : ℝ)) hρ_lo hρ_hi hrHi_lt1
  have hsag_bds' : 0 ≤ Δh ∧ Δh ≤ sagH := by
    by_cases heq : (rLo : ℝ) = (rHi : ℝ)
    · have hρ_l : ρ = (rLo : ℝ) := le_antisymm (heq ▸ hρ_hi) hρ_lo
      dsimp [Δh]; rw [hρ_l, heq]; constructor <;> linarith
    · have hden : (rHi : ℝ) - (rLo : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      have ht_eq : (if (rLo : ℝ) = (rHi : ℝ) then (0 : ℝ) else (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ))) = t := by
        simp only [heq, ↓reduceIte, hρ_eq]; field_simp [hden]; ring
      simpa only [Δh, ht_eq, sagH] using hsag_bds
  refine ⟨M_h * sagH, hHRhoErr_c, ?_⟩
  have h1 : -(4 * Δh * C_h) ≤ Δh * |4 * C_h| := by
    have hneg : -(4 * C_h) ≤ |4 * C_h| := neg_le_abs _
    calc -(4 * Δh * C_h) = Δh * -(4 * C_h) := by ring
      _ ≤ Δh * |4 * C_h| := mul_le_mul_of_nonneg_left hneg hsag_bds'.1
  have h2 : Δh * |4 * C_h| ≤ sagH * M_h :=
    mul_le_mul hsag_bds'.2 hM_h_ge (abs_nonneg _) hbSagH_nn
  exact h1.trans (h2.trans_eq (mul_comm sagH M_h))

private lemma fastQuadErrB_sound
    (B : MidRhoBasis) (rLo rHi : ℚ) (fc : FastBandConst)
    {dvLo dvHi : DualVec7} (dvLoB dvHiB : DualVec7Ball)
    (hdvLo : dvLoB.Contains dvLo) (hdvHi : dvHiB.Contains dvHi)
    {bc0 bc1 b1mc0 b1mc1 : Ball48} {ρ t c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_eq : ρ = (1 - t) * (rLo : ℝ) + t * (rHi : ℝ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc0_0 : 0 ≤ c₀) (hc0_1 : c₀ ≤ 1) (hc1_0 : 0 ≤ c₁) (hc1_1 : c₁ ≤ 1)
    (hbc0 : bc0.contains c₀) (hbc1 : bc1.contains c₁)
    (hb1mc0 : b1mc0.contains (1 - c₀)) (hb1mc1 : b1mc1.contains (1 - c₁))
    (hRatioSq_c : fc.bRatioSq.contains
      (((((rHi : ℝ) - (rLo : ℝ)) / (B.rhoHiR - B.rhoLoR)) *
        (((rHi : ℝ) - (rLo : ℝ)) / (B.rhoHiR - B.rhoLoR)))))
    (hquad : match B.coefs with
      | .lin _ _ => fc.isQuad = false
      | .quad a b d =>
        let dReal := (((a.zip b).zip d).map (fun p => pairToReal p.2))
        fc.isQuad = true ∧
        List.Forall₂ Ball48.contains fc.bDCoefs dReal ∧
        fc.bt2D.contains (evalUT2 B.powersQ B.mMax dReal (1 / 2)))
    (hQuad_ok : (fastQuadErrBallB B.powers B.mMax fc dvLoB dvHiB bc0 bc1 b1mc0 b1mc1).ok = true) :
    let dv_t : DualVec7R := (dvLo.toR.smul (1 - t)).add (dvHi.toR.smul t)
    let m_c : ℝ := (c₀ + c₁) / 2
    ∃ E_quad : ℝ,
      (fastQuadErrBallB B.powers B.mMax fc dvLoB dvHiB bc0 bc1 b1mc0 b1mc1).contains E_quad ∧
      -(dv_t.e0A * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) c₀ -
          ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) c₀ +
            t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) c₀)) +
        dv_t.e0B * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) (1 - c₀) -
          ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (1 - c₀) +
            t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (1 - c₀))) +
        dv_t.e1A * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) c₁ -
          ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) c₁ +
            t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) c₁)) +
        dv_t.e1B * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) (1 - c₁) -
          ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (1 - c₁) +
            t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (1 - c₁))) -
        (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) m_c -
          ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) m_c +
            t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) m_c))) ≤ E_quad := by
  intro dv_t m_c
  unfold fastQuadErrBallB at hQuad_ok ⊢
  dsimp only at hQuad_ok ⊢
  cases hcoef : B.coefs with
  | lin thLo thHi =>
    simp only [hcoef] at hquad
    simp only [hquad, Bool.not_false, ↓reduceIte] at hQuad_ok ⊢
    refine ⟨0, b0_sound, ?_⟩
    have hth := thetaAt_lin_eq' B thLo thHi hcoef hband hρ_eq
    have hlen := thetaAt_length_eq' B (rLo : ℝ) (rHi : ℝ)
    have hlin : ∀ x, evalUTheta B.powersQ B.mMax (B.thetaAt ρ) x =
        (1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) x +
        t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) x := fun x => by
      rw [hth]; exact evalUTheta_zipWith_linear' B.powersQ B.mMax (1 - t) t hlen x
    simp [hlin]
  | quad a b d =>
    simp only [hcoef] at hquad
    rcases hquad with ⟨hisq, hD_f2, ht2D_c⟩
    simp only [hisq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hQuad_ok ⊢
    set dReal := ((a.zip b).zip d).map (fun p => pairToReal p.2)
    set bM := bDiv (bAdd bc0 bc1) b2
    have hq_mul := bMul_ok_imp hQuad_ok
    have hPhi_abs_ok := hq_mul.2
    have hPhiTerm_ok := bAbsMax_ok_imp' hPhi_abs_ok
    have hpt_sub := bSub_ok_imp hPhiTerm_ok
    have hpt_add := bAdd_ok_imp hpt_sub.1
    have hptL := bAdd_ok_imp hpt_add.1
    have hptR := bAdd_ok_imp hpt_add.2
    have hPhi_pt : ∀ {bx : Ball48} {x : ℝ}, bx.contains x → 0 ≤ x →
        (bSub (bEvalUOfT2 B.powers B.mMax fc.bDCoefs fc.bt2D bx) bx).ok = true →
        (bSub (bEvalUOfT2 B.powers B.mMax fc.bDCoefs fc.bt2D bx) bx).contains
          (evalUTheta B.powersQ B.mMax dReal x) := by
      intro bx x hbx hx0 hsub_ok
      have hu := bEvalUOfT2_sound B.powers B.mMax hD_f2 ht2D_c hbx hx0 (bSub_ok_imp hsub_ok).1
      have hs := bSub_sound hu hbx hsub_ok
      unfold evalUTheta
      simpa [dReal, MidRhoBasis.powersQ] using hs
    have hM_nn : 0 ≤ m_c := by dsimp [m_c]; linarith
    have hM_c' : bM.contains m_c := by
      have hbm_ok : bM.ok = true := (bSub_ok_imp hpt_sub.2).2
      exact (bDiv_sound (bAdd_sound hbc0 hbc1 (bDiv_ok_imp hbm_ok).1) b2_sound hbm_ok).2
    have hPhi_c0 := hPhi_pt hbc0 hc0_0 (bMul_ok_imp hptL.1).2
    have hPhi_1c0 := hPhi_pt hb1mc0 (sub_nonneg.mpr hc0_1) (bMul_ok_imp hptL.2).2
    have hPhi_c1 := hPhi_pt hbc1 hc1_0 (bMul_ok_imp hptR.1).2
    have hPhi_1c1 := hPhi_pt hb1mc1 (sub_nonneg.mpr hc1_1) (bMul_ok_imp hptR.2).2
    have hPhi_m := hPhi_pt hM_c' hM_nn hpt_sub.2
    have he0A_c : (bHull dvLoB.e0A dvHiB.e0A).contains dv_t.e0A := by
      have heq : dv_t.e0A = (1 - t) * (dvLo.e0A : ℝ) + t * (dvHi.e0A : ℝ) := by
        dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]
      rw [heq]
      exact bHull_sound_convex hdvLo.e0A hdvHi.e0A ht0 ht1 (bMul_ok_imp hptL.1).1
    have he0B_c : (bHull dvLoB.e0B dvHiB.e0B).contains dv_t.e0B := by
      have heq : dv_t.e0B = (1 - t) * (dvLo.e0B : ℝ) + t * (dvHi.e0B : ℝ) := by
        dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]
      rw [heq]
      exact bHull_sound_convex hdvLo.e0B hdvHi.e0B ht0 ht1 (bMul_ok_imp hptL.2).1
    have he1A_c : (bHull dvLoB.e1A dvHiB.e1A).contains dv_t.e1A := by
      have heq : dv_t.e1A = (1 - t) * (dvLo.e1A : ℝ) + t * (dvHi.e1A : ℝ) := by
        dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]
      rw [heq]
      exact bHull_sound_convex hdvLo.e1A hdvHi.e1A ht0 ht1 (bMul_ok_imp hptR.1).1
    have he1B_c : (bHull dvLoB.e1B dvHiB.e1B).contains dv_t.e1B := by
      have heq : dv_t.e1B = (1 - t) * (dvLo.e1B : ℝ) + t * (dvHi.e1B : ℝ) := by
        dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]
      rw [heq]
      exact bHull_sound_convex hdvLo.e1B hdvHi.e1B ht0 ht1 (bMul_ok_imp hptR.2).1
    set S_Phi : ℝ :=
      dv_t.e0A * evalUTheta B.powersQ B.mMax dReal c₀ +
      dv_t.e0B * evalUTheta B.powersQ B.mMax dReal (1 - c₀) +
      dv_t.e1A * evalUTheta B.powersQ B.mMax dReal c₁ +
      dv_t.e1B * evalUTheta B.powersQ B.mMax dReal (1 - c₁) -
      evalUTheta B.powersQ B.mMax dReal m_c
    have hPhiTerm_c : (bSub
        (bAdd (bAdd (bMul (bHull dvLoB.e0A dvHiB.e0A)
                      (bSub (bEvalUOfT2 B.powers B.mMax fc.bDCoefs fc.bt2D bc0) bc0))
                    (bMul (bHull dvLoB.e0B dvHiB.e0B)
                      (bSub (bEvalUOfT2 B.powers B.mMax fc.bDCoefs fc.bt2D b1mc0) b1mc0)))
              (bAdd (bMul (bHull dvLoB.e1A dvHiB.e1A)
                      (bSub (bEvalUOfT2 B.powers B.mMax fc.bDCoefs fc.bt2D bc1) bc1))
                    (bMul (bHull dvLoB.e1B dvHiB.e1B)
                      (bSub (bEvalUOfT2 B.powers B.mMax fc.bDCoefs fc.bt2D b1mc1) b1mc1))))
        (bSub (bEvalUOfT2 B.powers B.mMax fc.bDCoefs fc.bt2D bM) bM)).contains S_Phi := by
      have hL1 := bAdd_sound (bMul_sound he0A_c hPhi_c0 hptL.1) (bMul_sound he0B_c hPhi_1c0 hptL.2) hpt_add.1
      have hR1 := bAdd_sound (bMul_sound he1A_c hPhi_c1 hptR.1) (bMul_sound he1B_c hPhi_1c1 hptR.2) hpt_add.2
      convert bSub_sound (bAdd_sound hL1 hR1 hpt_sub.1) hPhi_m hPhiTerm_ok using 1; dsimp [S_Phi]; ring
    obtain ⟨M_Phi, hM_Phi_c, hM_Phi_ge⟩ := bAbsMax_sound hPhiTerm_c hPhi_abs_ok
    set ratioR : ℝ := ((rHi : ℝ) - (rLo : ℝ)) / (B.rhoHiR - B.rhoLoR)
    refine ⟨ratioR * ratioR * M_Phi, bMul_sound hRatioSq_c hM_Phi_c hQuad_ok, ?_⟩
    set hw := (B.rhoHiR - B.rhoLoR) / 2
    set mid := (B.rhoLoR + B.rhoHiR) / 2
    set sLo := ((rLo : ℝ) - mid) / hw
    set sHi := ((rHi : ℝ) - mid) / hw
    set α := t * (1 - t) * (sHi - sLo) ^ 2
    have hth_q := thetaAt_quad_eq' B a b d hcoef hband hρ_eq
    dsimp only at hth_q
    have hlen_th : (B.thetaAt (rLo : ℝ)).length = (B.thetaAt (rHi : ℝ)).length :=
      thetaAt_length_eq' B (rLo : ℝ) (rHi : ℝ)
    have hlen_d : (List.zipWith (fun x y => (1 - t) * x + t * y)
        (B.thetaAt (rLo : ℝ)) (B.thetaAt (rHi : ℝ))).length = dReal.length := by
      unfold MidRhoBasis.thetaAt; rw [hcoef]; simp [dReal]
    have hdiff_x : ∀ x,
        evalUTheta B.powersQ B.mMax (B.thetaAt ρ) x -
          ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) x +
            t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) x) =
          -α * evalUTheta B.powersQ B.mMax dReal x := by
      intro x
      rw [hth_q]
      have h1 := evalUTheta_zipWith_linear' B.powersQ B.mMax 1 (-α) hlen_d x
      have h2 : List.zipWith (fun x y => 1 * x + (-α) * y)
          (List.zipWith (fun x y => (1 - t) * x + t * y)
            (B.thetaAt (rLo : ℝ)) (B.thetaAt (rHi : ℝ))) dReal =
          List.zipWith (fun x y => x - α * y)
            (List.zipWith (fun x y => (1 - t) * x + t * y)
              (B.thetaAt (rLo : ℝ)) (B.thetaAt (rHi : ℝ))) dReal := by
        refine congrArg (fun f => List.zipWith f _ dReal) (funext fun p => funext fun q => by ring)
      rw [← h2, h1, evalUTheta_zipWith_linear' B.powersQ B.mMax (1 - t) t hlen_th x]
      ring
    rw [hdiff_x c₀, hdiff_x (1 - c₀), hdiff_x c₁, hdiff_x (1 - c₁), hdiff_x m_c]
    have hsimp_lhs :
        -(dv_t.e0A * (-α * evalUTheta B.powersQ B.mMax dReal c₀) +
          dv_t.e0B * (-α * evalUTheta B.powersQ B.mMax dReal (1 - c₀)) +
          dv_t.e1A * (-α * evalUTheta B.powersQ B.mMax dReal c₁) +
          dv_t.e1B * (-α * evalUTheta B.powersQ B.mMax dReal (1 - c₁)) -
          (-α * evalUTheta B.powersQ B.mMax dReal m_c)) = α * S_Phi := by
      dsimp [S_Phi]; ring
    rw [hsimp_lhs]
    have hhw_ne : B.rhoHiR - B.rhoLoR ≠ 0 := (sub_pos.mpr hband).ne'
    have hα_eq : α = 4 * (t * (1 - t)) * (ratioR * ratioR) := by
      dsimp [α, sLo, sHi, hw, ratioR]
      field_simp [hhw_ne]
      ring
    have hα_nn : 0 ≤ α := by
      rw [hα_eq]
      exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ht0 (sub_nonneg.mpr ht1))) (mul_self_nonneg _)
    have hα_le : α ≤ ratioR * ratioR := by
      rw [hα_eq]
      have hsq_nn : 0 ≤ ratioR * ratioR := mul_self_nonneg _
      have ht1t_le : t * (1 - t) ≤ 1 / 4 := by linarith [sq_nonneg (t - 1 / 2)]
      have h4 : 4 * (t * (1 - t)) ≤ 1 := by linarith only [ht1t_le]
      calc 4 * (t * (1 - t)) * (ratioR * ratioR)
          ≤ 1 * (ratioR * ratioR) := mul_le_mul_of_nonneg_right h4 hsq_nn
        _ = ratioR * ratioR := one_mul _
    exact le_trans
      (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hM_Phi_ge) hα_nn)
      (mul_le_mul_of_nonneg_right hα_le (le_trans (abs_nonneg _) hM_Phi_ge))

private lemma fastInterpErrBallB_sound
    (B : MidRhoBasis) (rLo rHi : ℚ) (fc : FastBandConst)
    (hfc : FastBandConstSound B rLo rHi fc)
    {dvLo dvHi : DualVec7} (dvLoB dvHiB : DualVec7Ball)
    (hdvLo : dvLoB.Contains dvLo) (hdvHi : dvHiB.Contains dvHi)
    (c₀a c₀b c₁a c₁b : ℚ)
    {ρ t c₀ c₁ : ℝ}
    (hρ_lo : (rLo : ℝ) ≤ ρ) (hρ_hi : ρ ≤ (rHi : ℝ))
    (hρ_eq : ρ = (1 - t) * (rLo : ℝ) + t * (rHi : ℝ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc0a0 : (0 : ℝ) ≤ (c₀a : ℝ)) (hc0b1 : (c₀b : ℝ) ≤ 1)
    (hc1a0 : (0 : ℝ) ≤ (c₁a : ℝ)) (hc1b1 : (c₁b : ℝ) ≤ 1)
    (hc₀_lo : (c₀a : ℝ) ≤ c₀) (hc₀_hi : c₀ ≤ (c₀b : ℝ))
    (hc₁_lo : (c₁a : ℝ) ≤ c₁) (hc₁_hi : c₁ ≤ (c₁b : ℝ))
    (hbErr_ok : (fastInterpErrBallB B.powers B.mMax fc dvLoB dvHiB
      (fastRatInterval c₀a c₀b).toBall (fastRatInterval c₁a c₁b).toBall
      (bSub b1 (fastRatInterval c₀a c₀b).toBall)
      (bSub b1 (fastRatInterval c₁a c₁b).toBall)).ok = true) :
    let bc0 := (fastRatInterval c₀a c₀b).toBall
    let bc1 := (fastRatInterval c₁a c₁b).toBall
    let bErr := fastInterpErrBallB B.powers B.mMax fc dvLoB dvHiB bc0 bc1 (bSub b1 bc0) (bSub b1 bc1)
    let dv_t : DualVec7R := (dvLo.toR.smul (1 - t)).add (dvHi.toR.smul t)
    let m_c : ℝ := (c₀ + c₁) / 2
    ∃ E_bound : ℝ,
      bErr.contains E_bound ∧
      (1 - t) * (dualObjR (evalUBasis B (rLo : ℝ)) dvLo.toR c₀ c₁ - evalUBasis B (rLo : ℝ) m_c) +
        t * (dualObjR (evalUBasis B (rHi : ℝ)) dvHi.toR c₀ c₁ - evalUBasis B (rHi : ℝ) m_c) - E_bound ≤
        dualObjR (evalUBasis B ρ) dv_t c₀ c₁ - evalUBasis B ρ m_c := by
  intro bc0 bc1 bErr dv_t m_c
  have hbErr_ok' := hbErr_ok
  unfold fastInterpErrBallB at hbErr_ok'
  dsimp only at hbErr_ok'
  have hErr_add1 := bAdd_ok_imp hbErr_ok'
  have hErr_add2 := bAdd_ok_imp hErr_add1.2
  have hCross_ok := hErr_add1.1
  have hHRho_ok := hErr_add2.1
  have hQuad_ok := hErr_add2.2
  set b1mc0 := bSub b1 bc0
  set b1mc1 := bSub b1 bc1
  have hCross_ok' := hCross_ok
  unfold fastCrossErrBallB at hCross_ok'
  dsimp only at hCross_ok'
  have hcs1 := bAdd_ok_imp (bAbsMax_ok_imp' (bMul_ok_imp hCross_ok').2)
  have hdiff0A_ok := (bMul_ok_imp (bAdd_ok_imp hcs1.1).1).2
  have hdiff1A_ok := (bMul_ok_imp (bAdd_ok_imp hcs1.2).1).2
  have hbc0_ok : bc0.ok = true := by
    have h := (bSub_ok_imp hdiff0A_ok).1; unfold bEvalUOfT2 at h
    exact (bAdd_ok_imp (bAdd_ok_imp h).1).1
  have hbc1_ok : bc1.ok = true := by
    have h := (bSub_ok_imp hdiff1A_ok).1; unfold bEvalUOfT2 at h
    exact (bAdd_ok_imp (bAdd_ok_imp h).1).1
  have hbc0 : bc0.contains c₀ := (fastRatInterval c₀a c₀b).toBall_sound (fastRatInterval_mem hc₀_lo hc₀_hi) hbc0_ok
  have hbc1 : bc1.contains c₁ := (fastRatInterval c₁a c₁b).toBall_sound (fastRatInterval_mem hc₁_lo hc₁_hi) hbc1_ok
  have hc0_0 : 0 ≤ c₀ := le_trans hc0a0 hc₀_lo
  have hc0_1 : c₀ ≤ 1 := le_trans hc₀_hi hc0b1
  have hc1_0 : 0 ≤ c₁ := le_trans hc1a0 hc₁_lo
  have hc1_1 : c₁ ≤ 1 := le_trans hc₁_hi hc1b1
  have hb1mc0 : b1mc0.contains (1 - c₀) := by
    have hdiff0B_ok := (bMul_ok_imp (bAdd_ok_imp hcs1.1).2).2
    have h := (bSub_ok_imp hdiff0B_ok).1; unfold bEvalUOfT2 at h
    exact bSub_sound b1_sound hbc0 (bAdd_ok_imp (bAdd_ok_imp h).1).1
  have hb1mc1 : b1mc1.contains (1 - c₁) := by
    have hdiff1B_ok := (bMul_ok_imp (bAdd_ok_imp hcs1.2).2).2
    have h := (bSub_ok_imp hdiff1B_ok).1; unfold bEvalUOfT2 at h
    exact bSub_sound b1_sound hbc1 (bAdd_ok_imp (bAdd_ok_imp h).1).1
  rcases fastCrossErrB_sound B rLo rHi fc dvLoB dvHiB hdvLo hdvHi ht0 ht1 hc0_0 hc0_1 hc1_0 hc1_1
      hfc.hbThLo hfc.hbThHi hfc.hbt2Lo hfc.hbt2Hi hbc0 hbc1 hb1mc0 hb1mc1 hCross_ok with
    ⟨E_cross, hCrossErr_c, hE_cross_ub⟩
  rcases fastHRhoErrB_sound rLo rHi fc dvLoB dvHiB hdvLo hdvHi hfc.hrLo_pos hfc.hrHi_lt1 hρ_lo hρ_hi hρ_eq ht0 ht1
      hbc0 hbc1 hfc.hbSagH_c hfc.hbSagH_nn hHRho_ok with
    ⟨E_h, hHRhoErr_c, hE_h_ub⟩
  rcases fastQuadErrB_sound B rLo rHi fc dvLoB dvHiB hdvLo hdvHi hfc.hband hρ_eq ht0 ht1
      hc0_0 hc0_1 hc1_0 hc1_1 hbc0 hbc1 hb1mc0 hb1mc1 hfc.hRatioSq_c hfc.hquad hQuad_ok with
    ⟨E_quad, hQuadErr_c, hE_quad_ub⟩
  set E_bound : ℝ := E_cross + (E_h + E_quad)
  have hbErr_c : bErr.contains E_bound := by
    dsimp only [bErr, fastInterpErrBallB]
    exact bAdd_sound hCrossErr_c (bAdd_sound hHRhoErr_c hQuadErr_c hErr_add1.2) hbErr_ok'
  refine ⟨E_bound, hbErr_c, ?_⟩
  set e₀_t : ℝ := dv_t.e0A + dv_t.e0B
  set e₁_t : ℝ := dv_t.e1A + dv_t.e1B
  set C_h : ℝ := e₀_t * (c₀ * (1 - c₀)) + e₁_t * (c₁ * (1 - c₁)) - m_c * (1 - m_c)
  set Δh : ℝ := hRho ρ - ((1 - t) * hRho (rLo : ℝ) + t * hRho (rHi : ℝ))
  have hδU_eq : ∀ x : ℝ,
      (evalUBasis B ρ x - ((1 - t) * evalUBasis B (rLo : ℝ) x + t * evalUBasis B (rHi : ℝ) x)) =
        4 * Δh * (x * (1 - x)) +
          (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) x -
            ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) x +
              t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) x)) := by
    intro x; unfold evalUBasis
    rw [evalU_eq_hVal_add_evalUTheta', evalU_eq_hVal_add_evalUTheta', evalU_eq_hVal_add_evalUTheta']
    dsimp [Δh]; ring
  have hid_M := dualEval_interpolated_margin_identity'
    (evalUBasis B ρ) (evalUBasis B (rLo : ℝ)) (evalUBasis B (rHi : ℝ)) dvLo.toR dvHi.toR t c₀ c₁
  dsimp only at hid_M
  have hδ_split :
      (dv_t.e0A * (evalUBasis B ρ c₀ - ((1 - t) * evalUBasis B (rLo : ℝ) c₀ + t * evalUBasis B (rHi : ℝ) c₀)) +
       dv_t.e0B * (evalUBasis B ρ (1 - c₀) - ((1 - t) * evalUBasis B (rLo : ℝ) (1 - c₀) + t * evalUBasis B (rHi : ℝ) (1 - c₀))) +
       dv_t.e1A * (evalUBasis B ρ c₁ - ((1 - t) * evalUBasis B (rLo : ℝ) c₁ + t * evalUBasis B (rHi : ℝ) c₁)) +
       dv_t.e1B * (evalUBasis B ρ (1 - c₁) - ((1 - t) * evalUBasis B (rLo : ℝ) (1 - c₁) + t * evalUBasis B (rHi : ℝ) (1 - c₁))) -
       (evalUBasis B ρ m_c - ((1 - t) * evalUBasis B (rLo : ℝ) m_c + t * evalUBasis B (rHi : ℝ) m_c))) =
      4 * Δh * C_h +
        (dv_t.e0A * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) c₀ -
            ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) c₀ +
              t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) c₀)) +
         dv_t.e0B * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) (1 - c₀) -
            ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (1 - c₀) +
              t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (1 - c₀))) +
         dv_t.e1A * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) c₁ -
            ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) c₁ +
              t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) c₁)) +
         dv_t.e1B * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) (1 - c₁) -
            ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (1 - c₁) +
              t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (1 - c₁))) -
         (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) m_c -
            ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) m_c +
              t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) m_c))) := by
    rw [hδU_eq c₀, hδU_eq (1 - c₀), hδU_eq c₁, hδU_eq (1 - c₁), hδU_eq m_c]
    dsimp [C_h, e₀_t, e₁_t]; ring
  have hCross_eq :
      ((dvHi.toR.e0A - dvLo.toR.e0A) * (evalUBasis B (rHi : ℝ) c₀ - evalUBasis B (rLo : ℝ) c₀) +
       (dvHi.toR.e0B - dvLo.toR.e0B) * (evalUBasis B (rHi : ℝ) (1 - c₀) - evalUBasis B (rLo : ℝ) (1 - c₀)) +
       (dvHi.toR.e1A - dvLo.toR.e1A) * (evalUBasis B (rHi : ℝ) c₁ - evalUBasis B (rLo : ℝ) c₁) +
       (dvHi.toR.e1B - dvLo.toR.e1B) * (evalUBasis B (rHi : ℝ) (1 - c₁) - evalUBasis B (rLo : ℝ) (1 - c₁))) =
      (((dvHi.e0A : ℝ) - (dvLo.e0A : ℝ)) * (evalUBasis B (rHi : ℝ) c₀ - evalUBasis B (rLo : ℝ) c₀) +
       ((dvHi.e0B : ℝ) - (dvLo.e0B : ℝ)) * (evalUBasis B (rHi : ℝ) (1 - c₀) - evalUBasis B (rLo : ℝ) (1 - c₀)) +
       ((dvHi.e1A : ℝ) - (dvLo.e1A : ℝ)) * (evalUBasis B (rHi : ℝ) c₁ - evalUBasis B (rLo : ℝ) c₁) +
       ((dvHi.e1B : ℝ) - (dvLo.e1B : ℝ)) * (evalUBasis B (rHi : ℝ) (1 - c₁) - evalUBasis B (rLo : ℝ) (1 - c₁))) := by
    dsimp [DualVec7.toR]
  have hsum := add_le_add (add_le_add hE_cross_ub hE_h_ub) hE_quad_ub
  rw [hid_M, hδ_split, hCross_eq]
  dsimp [E_bound]
  set A_base := (1 - t) * (dualObjR (evalUBasis B (rLo : ℝ)) dvLo.toR c₀ c₁ - evalUBasis B (rLo : ℝ) m_c) +
    t * (dualObjR (evalUBasis B (rHi : ℝ)) dvHi.toR c₀ c₁ - evalUBasis B (rHi : ℝ) m_c)
  set S_cross_term := t * (1 - t) *
    (((dvHi.e0A : ℝ) - (dvLo.e0A : ℝ)) * (evalUBasis B (rHi : ℝ) c₀ - evalUBasis B (rLo : ℝ) c₀) +
     ((dvHi.e0B : ℝ) - (dvLo.e0B : ℝ)) * (evalUBasis B (rHi : ℝ) (1 - c₀) - evalUBasis B (rLo : ℝ) (1 - c₀)) +
     ((dvHi.e1A : ℝ) - (dvLo.e1A : ℝ)) * (evalUBasis B (rHi : ℝ) c₁ - evalUBasis B (rLo : ℝ) c₁) +
     ((dvHi.e1B : ℝ) - (dvLo.e1B : ℝ)) * (evalUBasis B (rHi : ℝ) (1 - c₁) - evalUBasis B (rLo : ℝ) (1 - c₁)))
  set S_h_term := 4 * Δh * C_h
  set S_quad_term := dv_t.e0A * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) c₀ -
      ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) c₀ +
        t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) c₀)) +
    dv_t.e0B * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) (1 - c₀) -
      ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (1 - c₀) +
        t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (1 - c₀))) +
    dv_t.e1A * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) c₁ -
      ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) c₁ +
        t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) c₁)) +
    dv_t.e1B * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) (1 - c₁) -
      ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (1 - c₁) +
        t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (1 - c₁))) -
    (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) m_c -
      ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) m_c +
        t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) m_c))
  change S_cross_term + -S_h_term + -S_quad_term ≤ E_cross + E_h + E_quad at hsum
  change A_base - (E_cross + (E_h + E_quad)) ≤ A_base - S_cross_term + (S_h_term + S_quad_term)
  have h_arith : ∀ a b c d e f g : ℝ, b + -c + -d ≤ e + f + g → a - (e + (f + g)) ≤ a - b + (c + d) :=
    fun a b c d e f g h => by linarith
  exact h_arith A_base S_cross_term S_h_term S_quad_term E_cross E_h E_quad hsum

private lemma fastCornerMarginB_b_ok_args
    {bu0 bu0' bErr : Ball48} {dvB : DualVec7Ball} {strict : Bool}
    {bc0 bc1 du0 du1m0 du1 du1m1 dMid : Ball48}
    (hok : fastCornerMarginB_b bu0 bu0' bErr dvB strict bc0 bc1 du0 du1m0 du1 du1m1 dMid = true) :
    bc0.ok = true ∧ bc1.ok = true ∧ dMid.ok = true ∧ bu0.ok = true ∧
      du0.ok = true ∧ du1m0.ok = true ∧ du1.ok = true ∧ du1m1.ok = true := by
  unfold fastCornerMarginB_b at hok
  dsimp only at hok
  have hs := bSub_ok_imp (bSub_ok_imp (bIfStrict_ok_imp' hok)).1
  have hrhs := bAdd_ok_imp hs.1
  have ha := bAdd_ok_imp (bAdd_ok_imp hrhs.1).2
  have he01 := bAdd_ok_imp hrhs.2
  have he0 := bAdd_ok_imp he01.1
  have he1 := bAdd_ok_imp he01.2
  have htan := bAdd_ok_imp hs.2
  exact ⟨(bMul_ok_imp ha.1).2, (bMul_ok_imp ha.2).2, (bMul_ok_imp htan.2).2, htan.1,
    (bMul_ok_imp he0.1).2, (bMul_ok_imp he0.2).2, (bMul_ok_imp he1.1).2, (bMul_ok_imp he1.2).2⟩

private lemma fastCornerMarginB_b_sound
    {U : ℝ → ℝ} {bu0 bu0' bErr : Ball48} {m0 u0 u0' E : ℝ} {c0 c1 : ℚ}
    {bc0 bc1 du0 du1m0 du1 du1m1 dMid : Ball48}
    (hbu0 : bu0.contains u0) (hbu0' : bu0'.contains u0') (hbErr : bErr.contains E)
    (hbc0 : bc0.contains (c0 : ℝ)) (hbc1 : bc1.contains (c1 : ℝ))
    (hdu0 : du0.contains (U (c0 : ℝ) - (c0 : ℝ)))
    (hdu1m0 : du1m0.contains (U (1 - (c0 : ℝ)) - (1 - (c0 : ℝ))))
    (hdu1 : du1.contains (U (c1 : ℝ) - (c1 : ℝ)))
    (hdu1m1 : du1m1.contains (U (1 - (c1 : ℝ)) - (1 - (c1 : ℝ))))
    (hdMid : dMid.contains (((c0 : ℝ) + (c1 : ℝ)) / 2 - m0))
    {dv : DualVec7} (dvB : DualVec7Ball) (hdv : dvB.Contains dv) (strict : Bool)
    (hok : fastCornerMarginB_b bu0 bu0' bErr dvB strict bc0 bc1 du0 du1m0 du1 du1m1 dMid = true) :
    if strict then E < tangentRelaxedMargin U dv.toR m0 u0 u0' c0 c1
    else E ≤ tangentRelaxedMargin U dv.toR m0 u0 u0' c0 c1 := by
  unfold fastCornerMarginB_b at hok
  dsimp only at hok
  have hm_ok := bIfStrict_ok_imp' hok
  have hsub1 := bSub_ok_imp hm_ok
  have hmargin_ok := hsub1.1
  have hs := bSub_ok_imp hmargin_ok
  have hrhs := bAdd_ok_imp hs.1
  have hlin := bAdd_ok_imp hrhs.1
  have ha := bAdd_ok_imp hlin.2
  have he01 := bAdd_ok_imp hrhs.2
  have he0 := bAdd_ok_imp he01.1
  have he1 := bAdd_ok_imp he01.2
  have htan := bAdd_ok_imp hs.2
  have hlin_c := bAdd_sound hdv.b
    (bAdd_sound (bMul_sound hdv.a0 hbc0 ha.1) (bMul_sound hdv.a1 hbc1 ha.2) hlin.2) hrhs.1
  have he0_c := bAdd_sound
    (bMul_sound hdv.e0A hdu0 he0.1) (bMul_sound hdv.e0B hdu1m0 he0.2) he01.1
  have he1_c := bAdd_sound
    (bMul_sound hdv.e1A hdu1 he1.1) (bMul_sound hdv.e1B hdu1m1 he1.2) he01.2
  have hrhs_c := bAdd_sound hlin_c (bAdd_sound he0_c he1_c hrhs.2) hs.1
  have htan_c := bAdd_sound hbu0 (bMul_sound hbu0' hdMid htan.2) hs.2
  have hmargin_eq :
      (↑dv.b + (↑dv.a0 * ↑c0 + ↑dv.a1 * ↑c1) +
        (↑dv.e0A * (U ↑c0 - ↑c0) + ↑dv.e0B * (U (1 - ↑c0) - (1 - ↑c0)) +
          (↑dv.e1A * (U ↑c1 - ↑c1) + ↑dv.e1B * (U (1 - ↑c1) - (1 - ↑c1))))) -
      (u0 + u0' * ((↑c0 + ↑c1) / 2 - m0)) =
      tangentRelaxedMargin U dv.toR m0 u0 u0' ↑c0 ↑c1 := by
    unfold tangentRelaxedMargin dualObjR DualVec7.toR; ring
  have hmargin := hmargin_eq ▸ bSub_sound hrhs_c htan_c hmargin_ok
  have hsub := bSub_sound hmargin hbErr hm_ok
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
    linarith [bIsNonneg_sound hok hsub]
  · simp only [↓reduceIte] at hok ⊢
    linarith [bIsPos_sound hok hsub]

private lemma fastCorners4SubB_sound
    (B : MidRhoBasis) (rQ : ℚ) (bTh : List Ball48) (bt2 bErr : Ball48)
    (m0Q : ℚ) {dv : DualVec7} (dvB : DualVec7Ball) (hdv : dvB.Contains dv)
    (strict : Bool) (c₀a c₀b c₁a c₁b : ℚ) {E : ℝ}
    {bm0 bc0a b1mc0a bc0b b1mc0b bc1a b1mc1a bc1b b1mc1b d00 d01 d10 d11 : Ball48}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt (rQ : ℝ)))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt (rQ : ℝ)) (hRho (rQ : ℝ))))
    (hbErr : bErr.contains E)
    (hbm0 : bm0.contains (m0Q : ℝ))
    (hbc0a : bc0a.contains (c₀a : ℝ)) (hb1mc0a : b1mc0a.contains (1 - (c₀a : ℝ)))
    (hbc0b : bc0b.contains (c₀b : ℝ)) (hb1mc0b : b1mc0b.contains (1 - (c₀b : ℝ)))
    (hbc1a : bc1a.contains (c₁a : ℝ)) (hb1mc1a : b1mc1a.contains (1 - (c₁a : ℝ)))
    (hbc1b : bc1b.contains (c₁b : ℝ)) (hb1mc1b : b1mc1b.contains (1 - (c₁b : ℝ)))
    (hd00 : d00.contains (((c₀a : ℝ) + (c₁a : ℝ)) / 2 - (m0Q : ℝ)))
    (hd01 : d01.contains (((c₀a : ℝ) + (c₁b : ℝ)) / 2 - (m0Q : ℝ)))
    (hd10 : d10.contains (((c₀b : ℝ) + (c₁a : ℝ)) / 2 - (m0Q : ℝ)))
    (hd11 : d11.contains (((c₀b : ℝ) + (c₁b : ℝ)) / 2 - (m0Q : ℝ)))
    (hm0_nn : 0 ≤ (m0Q : ℝ))
    (hc0a0 : 0 ≤ (c₀a : ℝ)) (hc0b1 : (c₀b : ℝ) ≤ 1) (hc0ab : (c₀a : ℝ) ≤ (c₀b : ℝ))
    (hc1a0 : 0 ≤ (c₁a : ℝ)) (hc1b1 : (c₁b : ℝ) ≤ 1) (hc1ab : (c₁a : ℝ) ≤ (c₁b : ℝ))
    (hok : fastCorners4SubB_ok B.powers B.mMax bTh bt2 bErr dvB strict
      bm0 bc0a b1mc0a bc0b b1mc0b bc1a b1mc1a bc1b b1mc1b d00 d01 d10 d11 = true) :
    let u0 := evalUBasis B (rQ : ℝ) (m0Q : ℝ)
    let u0' := evalU' B.powersQ B.mMax (B.thetaAt (rQ : ℝ)) (hRho (rQ : ℝ)) (m0Q : ℝ)
    (if strict then E < tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀a c₁a
     else E ≤ tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀a c₁a) ∧
    (if strict then E < tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀a c₁b
     else E ≤ tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀a c₁b) ∧
    (if strict then E < tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀b c₁a
     else E ≤ tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀b c₁a) ∧
    (if strict then E < tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀b c₁b
     else E ≤ tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀b c₁b) := by
  unfold fastCorners4SubB_ok at hok
  dsimp only at hok
  have hp3 := (Bool.and_eq_true _ _).mp hok
  have hp2 := (Bool.and_eq_true _ _).mp hp3.1
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have h00_sub := bIfStrict_ok_imp' hp1.1
  have h00_m := (bSub_ok_imp h00_sub).1
  have hs00 := bSub_ok_imp h00_m
  have htan00 := bAdd_ok_imp hs00.2
  have hm_tan00 := bMul_ok_imp htan00.2
  have hargs00 := fastCornerMarginB_b_ok_args hp1.1
  have hargs11 := fastCornerMarginB_b_ok_args hp3.2
  have hbu0_c : (bEvalUOfT2 B.powers B.mMax bTh bt2 bm0).contains (evalUBasis B (rQ : ℝ) (m0Q : ℝ)) := by
    simpa [evalUBasis, MidRhoBasis.powersQ] using
      bEvalUOfT2_sound B.powers B.mMax hTh ht2 hbm0 hm0_nn htan00.1
  have hbu0'_c : (bEvalU'OfT2 B.powers B.mMax bTh bt2 bm0).contains
      (evalU' B.powersQ B.mMax (B.thetaAt (rQ : ℝ)) (hRho (rQ : ℝ)) (m0Q : ℝ)) := by
    simpa [MidRhoBasis.powersQ] using
      bEvalU'OfT2_sound B.powers B.mMax hTh ht2 hbm0 hm0_nn hm_tan00.1
  have eval_du : ∀ {bx : Ball48} {x : ℝ}, bx.contains x → 0 ≤ x →
      (bSub (bEvalUOfT2 B.powers B.mMax bTh bt2 bx) bx).ok = true →
      (bSub (bEvalUOfT2 B.powers B.mMax bTh bt2 bx) bx).contains (evalUBasis B (rQ : ℝ) x - x) := by
    intro bx x hbx hx0 hdu_ok
    have hu := bEvalUOfT2_sound B.powers B.mMax hTh ht2 hbx hx0 (bSub_ok_imp hdu_ok).1
    simpa [evalUBasis, MidRhoBasis.powersQ] using bSub_sound hu hbx hdu_ok
  have hc0b0 : 0 ≤ (c₀b : ℝ) := le_trans hc0a0 hc0ab
  have hc1b0 : 0 ≤ (c₁b : ℝ) := le_trans hc1a0 hc1ab
  have hdu0a := eval_du hbc0a hc0a0 hargs00.2.2.2.2.1
  have hdu1m0a := eval_du hb1mc0a (by linarith) hargs00.2.2.2.2.2.1
  have hdu0b := eval_du hbc0b hc0b0 hargs11.2.2.2.2.1
  have hdu1m0b := eval_du hb1mc0b (by linarith) hargs11.2.2.2.2.2.1
  have hdu1a := eval_du hbc1a hc1a0 hargs00.2.2.2.2.2.2.1
  have hdu1m1a := eval_du hb1mc1a (by linarith) hargs00.2.2.2.2.2.2.2
  have hdu1b := eval_du hbc1b hc1b0 hargs11.2.2.2.2.2.2.1
  have hdu1m1b := eval_du hb1mc1b (by linarith) hargs11.2.2.2.2.2.2.2
  exact ⟨
    fastCornerMarginB_b_sound hbu0_c hbu0'_c hbErr hbc0a hbc1a hdu0a hdu1m0a hdu1a hdu1m1a hd00 dvB hdv strict hp1.1,
    fastCornerMarginB_b_sound hbu0_c hbu0'_c hbErr hbc0a hbc1b hdu0a hdu1m0a hdu1b hdu1m1b hd01 dvB hdv strict hp1.2,
    fastCornerMarginB_b_sound hbu0_c hbu0'_c hbErr hbc0b hbc1a hdu0b hdu1m0b hdu1a hdu1m1a hd10 dvB hdv strict hp2.2,
    fastCornerMarginB_b_sound hbu0_c hbu0'_c hbErr hbc0b hbc1b hdu0b hdu1m0b hdu1b hdu1m1b hd11 dvB hdv strict hp3.2⟩

/-- Soundness of `fastBox4InterpB_ok` using preconverted `DualVec7Ball`s and precomputed `FastBandConst`. -/
theorem fastBox4InterpB_sound
    (B : MidRhoBasis) (rLo rHi : ℚ) (fc : FastBandConst)
    (hfc : FastBandConstSound B rLo rHi fc)
    (hconc_ok : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    {dvLo dvHi : DualVec7} (dvLoB dvHiB : DualVec7Ball)
    (hdvLo : dvLoB.Contains dvLo) (hdvHi : dvHiB.Contains dvHi)
    (c₀a c₀b c₁a c₁b : ℚ) (strict : Bool)
    {ρ c₀ c₁ : ℝ}
    (hρ_lo : (rLo : ℝ) ≤ ρ) (hρ_hi : ρ ≤ (rHi : ℝ))
    (hc₀_lo : (c₀a : ℝ) ≤ c₀) (hc₀_hi : c₀ ≤ (c₀b : ℝ))
    (hc₁_lo : (c₁a : ℝ) ≤ c₁) (hc₁_hi : c₁ ≤ (c₁b : ℝ))
    (hfeasLo : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dvLo u v ≤ bellmanK (rLo : ℝ) u v)
    (hfeasHi : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dvHi u v ≤ bellmanK (rHi : ℝ) u v)
    (hok : fastBox4InterpB_ok B.powers B.mMax fc dvLoB dvHiB c₀a c₀b c₁a c₁b strict = true) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold fastBox4InterpB_ok at hok
  dsimp only at hok
  set m0Q : ℚ := ((c₀a + c₀b) / 2 + (c₁a + c₁b) / 2) / 2
  set hdr := dvLoB.ok && dvHiB.ok &&
    decide (0 ≤ c₀a ∧ c₀a ≤ c₀b ∧ c₀b ≤ 1 ∧
            0 ≤ c₁a ∧ c₁a ≤ c₁b ∧ c₁b ≤ 1 ∧ 0 < m0Q ∧ m0Q < 1)
  cases hhdr : hdr
  · simp [hhdr] at hok
  · simp only [hdr, hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hd2 := (Bool.and_eq_true _ _).mp hhdr
    have hbds := of_decide_eq_true hd2.2
    have hc0a0 : (0 : ℝ) ≤ (c₀a : ℝ) := by exact_mod_cast hbds.1
    have hc0ab : (c₀a : ℝ) ≤ (c₀b : ℝ) := by exact_mod_cast hbds.2.1
    have hc0b1 : (c₀b : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.1
    have hc1a0 : (0 : ℝ) ≤ (c₁a : ℝ) := by exact_mod_cast hbds.2.2.2.1
    have hc1ab : (c₁a : ℝ) ≤ (c₁b : ℝ) := by exact_mod_cast hbds.2.2.2.2.1
    have hc1b1 : (c₁b : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.2.2.2.1
    have hm0_pos : (0 : ℝ) < (m0Q : ℝ) := by exact_mod_cast hbds.2.2.2.2.2.2.1
    have hm0_lt1 : (m0Q : ℝ) < 1 := by exact_mod_cast hbds.2.2.2.2.2.2.2
    have hp2 := (Bool.and_eq_true _ _).mp hok
    have hp1 := (Bool.and_eq_true _ _).mp hp2.1
    have hbErr_ok := hp1.1
    have hcLo_ok := hp1.2
    have hcHi_ok := hp2.2
    have hrLo_abs : |(rLo : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hfc.hrLo_pos], by linarith [hfc.hrLoHi, hfc.hrHi_lt1]⟩
    have hrHi_abs : |(rHi : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hfc.hrLo_pos, hfc.hrLoHi], hfc.hrHi_lt1.le⟩
    have hrLo_mem_band : (fastRatInterval rLo rHi).mem (rLo : ℝ) := fastRatInterval_mem le_rfl hfc.hrLoHi
    have hrHi_mem_band : (fastRatInterval rLo rHi).mem (rHi : ℝ) := fastRatInterval_mem hfc.hrLoHi le_rfl
    set bc0 := (fastRatInterval c₀a c₀b).toBall
    set bc1 := (fastRatInterval c₁a c₁b).toBall
    set bErr := fastInterpErrBallB B.powers B.mMax fc dvLoB dvHiB bc0 bc1 (bSub b1 bc0) (bSub b1 bc1)
    set bm0 := bOfRatQ m0Q
    set bc0a := bOfRatQ c₀a
    set b1mc0a := bOfRatQ (1 - c₀a)
    set bc0b := bOfRatQ c₀b
    set b1mc0b := bOfRatQ (1 - c₀b)
    set bc1a := bOfRatQ c₁a
    set b1mc1a := bOfRatQ (1 - c₁a)
    set bc1b := bOfRatQ c₁b
    set b1mc1b := bOfRatQ (1 - c₁b)
    set d00 := bOfRatQ ((c₀a + c₁a) / 2 - m0Q)
    set d01 := bOfRatQ ((c₀a + c₁b) / 2 - m0Q)
    set d10 := bOfRatQ ((c₀b + c₁a) / 2 - m0Q)
    set d11 := bOfRatQ ((c₀b + c₁b) / 2 - m0Q)
    have hclo_unfold : fastCorners4SubB_ok B.powers B.mMax fc.bThLo fc.bt2Lo bErr dvLoB strict
        bm0 bc0a b1mc0a bc0b b1mc0b bc1a b1mc1a bc1b b1mc1b d00 d01 d10 d11 = true := hcLo_ok
    unfold fastCorners4SubB_ok at hclo_unfold
    dsimp only at hclo_unfold
    have hcp3 := (Bool.and_eq_true _ _).mp hclo_unfold
    have hcp2 := (Bool.and_eq_true _ _).mp hcp3.1
    have hcp1 := (Bool.and_eq_true _ _).mp hcp2.1
    have ha00 := fastCornerMarginB_b_ok_args hcp1.1
    have ha01 := fastCornerMarginB_b_ok_args hcp1.2
    have ha10 := fastCornerMarginB_b_ok_args hcp2.2
    have ha11 := fastCornerMarginB_b_ok_args hcp3.2
    have hbm0_c : bm0.contains (m0Q : ℝ) := by
      have h : bm0.ok = true := by
        have hbu := ha00.2.2.2.1; unfold bEvalUOfT2 at hbu; exact (bAdd_ok_imp (bAdd_ok_imp hbu).1).1
      exact bOfRatQ_sound h
    have hbc0a_c : bc0a.contains (c₀a : ℝ) := bOfRatQ_sound ha00.1
    have hbc0b_c : bc0b.contains (c₀b : ℝ) := bOfRatQ_sound ha11.1
    have hbc1a_c : bc1a.contains (c₁a : ℝ) := bOfRatQ_sound ha00.2.1
    have hbc1b_c : bc1b.contains (c₁b : ℝ) := bOfRatQ_sound ha11.2.1
    have hb1mc0a_c : b1mc0a.contains (1 - (c₀a : ℝ)) := by
      simpa using bOfRatQ_sound (bSub_ok_imp ha00.2.2.2.2.2.1).2
    have hb1mc0b_c : b1mc0b.contains (1 - (c₀b : ℝ)) := by
      simpa using bOfRatQ_sound (bSub_ok_imp ha11.2.2.2.2.2.1).2
    have hb1mc1a_c : b1mc1a.contains (1 - (c₁a : ℝ)) := by
      simpa using bOfRatQ_sound (bSub_ok_imp ha00.2.2.2.2.2.2.2).2
    have hb1mc1b_c : b1mc1b.contains (1 - (c₁b : ℝ)) := by
      simpa using bOfRatQ_sound (bSub_ok_imp ha11.2.2.2.2.2.2.2).2
    have hd00_c : d00.contains (((c₀a : ℝ) + (c₁a : ℝ)) / 2 - (m0Q : ℝ)) := by
      simpa using bOfRatQ_sound ha00.2.2.1
    have hd01_c : d01.contains (((c₀a : ℝ) + (c₁b : ℝ)) / 2 - (m0Q : ℝ)) := by
      simpa using bOfRatQ_sound ha01.2.2.1
    have hd10_c : d10.contains (((c₀b : ℝ) + (c₁a : ℝ)) / 2 - (m0Q : ℝ)) := by
      simpa using bOfRatQ_sound ha10.2.2.1
    have hd11_c : d11.contains (((c₀b : ℝ) + (c₁b : ℝ)) / 2 - (m0Q : ℝ)) := by
      simpa using bOfRatQ_sound ha11.2.2.1
    set t : ℝ := if (rLo : ℝ) = (rHi : ℝ) then 0 else (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ))
    have ht_bds : 0 ≤ t ∧ t ≤ 1 ∧ ρ = (1 - t) * (rLo : ℝ) + t * (rHi : ℝ) := by
      by_cases heq : (rLo : ℝ) = (rHi : ℝ)
      · have hρeq : ρ = (rLo : ℝ) := le_antisymm (heq ▸ hρ_hi) hρ_lo
        simp [t, heq, hρeq]
      · have hlt : (rLo : ℝ) < (rHi : ℝ) := lt_of_le_of_ne hfc.hrLoHi heq
        have hden : 0 < (rHi : ℝ) - (rLo : ℝ) := sub_pos.mpr hlt
        have ht_eq : t = (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ)) := by simp [t, heq]
        refine ⟨by rw [ht_eq]; exact div_nonneg (sub_nonneg.mpr hρ_lo) hden.le,
          by rw [ht_eq]; exact (div_le_one hden).mpr (by linarith),
          by rw [ht_eq]; field_simp [hden.ne']; ring⟩
    rcases ht_bds with ⟨ht0, ht1, hρ_eq⟩
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    set dv_t : DualVec7R := (dvLo.toR.smul (1 - t)).add (dvHi.toR.smul t)
    set m_c : ℝ := (c₀ + c₁) / 2
    rcases fastInterpErrBallB_sound B rLo rHi fc hfc dvLoB dvHiB hdvLo hdvHi c₀a c₀b c₁a c₁b
        hρ_lo hρ_hi hρ_eq ht0 ht1 hc0a0 hc0b1 hc1a0 hc1b1 hc₀_lo hc₀_hi hc₁_lo hc₁_hi hbErr_ok with
      ⟨E_bound, hbErr_c, hdiff_ge⟩
    have h4Lo := fastCorners4SubB_sound B rLo fc.bThLo fc.bt2Lo bErr m0Q dvLoB hdvLo strict
      c₀a c₀b c₁a c₁b hfc.hbThLo hfc.hbt2Lo hbErr_c hbm0_c
      hbc0a_c hb1mc0a_c hbc0b_c hb1mc0b_c hbc1a_c hb1mc1a_c hbc1b_c hb1mc1b_c
      hd00_c hd01_c hd10_c hd11_c hm0_pos.le
      hc0a0 hc0b1 hc0ab hc1a0 hc1b1 hc1ab hcLo_ok
    have h4Hi := fastCorners4SubB_sound B rHi fc.bThHi fc.bt2Hi bErr m0Q dvHiB hdvHi strict
      c₀a c₀b c₁a c₁b hfc.hbThHi hfc.hbt2Hi hbErr_c hbm0_c
      hbc0a_c hb1mc0a_c hbc0b_c hb1mc0b_c hbc1a_c hb1mc1a_c hbc1b_c hb1mc1b_c
      hd00_c hd01_c hd10_c hd11_c hm0_pos.le
      hc0a0 hc0b1 hc0ab hc1a0 hc1b1 hc1ab hcHi_ok
    have hconcLo := (concav512_strictConcaveOn_Icc B (fastRatInterval rLo rHi)
      hconc_ok hq hfc.hband hrLo_mem_band hrLo_abs).concaveOn
    have hconcHi := (concav512_strictConcaveOn_Icc B (fastRatInterval rLo rHi)
      hconc_ok hq hfc.hband hrHi_mem_band hrHi_abs).concaveOn
    have hGLo := tangentRelaxedMargin_ge_four_corners' hconcLo dvLo.toR
      hdvLo.e0A_nn hdvLo.e0B_nn hdvLo.e1A_nn hdvLo.e1B_nn
      (m₀ := (m0Q : ℝ)) (u0 := evalUBasis B (rLo : ℝ) (m0Q : ℝ))
      (u0' := evalU' B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (hRho (rLo : ℝ)) (m0Q : ℝ))
      hc0a0 hc0b1 hc₀_lo hc₀_hi hc1a0 hc1b1 hc₁_lo hc₁_hi
    have hGHi := tangentRelaxedMargin_ge_four_corners' hconcHi dvHi.toR
      hdvHi.e0A_nn hdvHi.e0B_nn hdvHi.e1A_nn hdvHi.e1B_nn
      (m₀ := (m0Q : ℝ)) (u0 := evalUBasis B (rHi : ℝ) (m0Q : ℝ))
      (u0' := evalU' B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (hRho (rHi : ℝ)) (m0Q : ℝ))
      hc0a0 hc0b1 hc₀_lo hc₀_hi hc1a0 hc1b1 hc₁_lo hc₁_hi
    set t0 := if (c₀a : ℝ) = (c₀b : ℝ) then 0 else (c₀ - (c₀a : ℝ)) / ((c₀b : ℝ) - (c₀a : ℝ))
    set t1 := if (c₁a : ℝ) = (c₁b : ℝ) then 0 else (c₁ - (c₁a : ℝ)) / ((c₁b : ℝ) - (c₁a : ℝ))
    have ht0_0 : 0 ≤ t0 := by
      dsimp [t0]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr hc₀_lo) (sub_pos.mpr (lt_of_le_of_ne hc0ab h)).le
    have ht0_1 : t0 ≤ 1 := by
      dsimp [t0]; split_ifs with h
      · norm_num
      · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hc0ab h))).mpr (by linarith)
    have ht1_0 : 0 ≤ t1 := by
      dsimp [t1]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr hc₁_lo) (sub_pos.mpr (lt_of_le_of_ne hc1ab h)).le
    have ht1_1 : t1 ≤ 1 := by
      dsimp [t1]; split_ifs with h
      · norm_num
      · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hc1ab h))).mpr (by linarith)
    have hm_0 : 0 ≤ m_c := by dsimp [m_c]; linarith
    have hm_1 : m_c ≤ 1 := by dsimp [m_c]; linarith
    have htanLo := evalUBasis_tangent B (fastRatInterval rLo rHi) hconc_ok hq hfc.hband
      hrLo_mem_band hrLo_abs hm0_pos hm0_lt1 hm_0 hm_1
    have htanHi := evalUBasis_tangent B (fastRatInterval rLo rHi) hconc_ok hq hfc.hband
      hrHi_mem_band hrHi_abs hm0_pos hm0_lt1 hm_0 hm_1
    have hTRM_blend : ∀ {A00 A01 A10 A11 M : ℝ},
        (if strict then E_bound < A00 else E_bound ≤ A00) →
        (if strict then E_bound < A01 else E_bound ≤ A01) →
        (if strict then E_bound < A10 else E_bound ≤ A10) →
        (if strict then E_bound < A11 else E_bound ≤ A11) →
        (1 - t0) * (1 - t1) * A00 + (1 - t0) * t1 * A01 +
          t0 * (1 - t1) * A10 + t0 * t1 * A11 ≤ M →
        if strict then E_bound < M else E_bound ≤ M := by
      intro A00 A01 A10 A11 M h00 h01 h10 h11 hM
      have hw_sum : (1 - t0) * (1 - t1) + (1 - t0) * t1 + t0 * (1 - t1) + t0 * t1 = 1 := by ring
      have hw00 : 0 ≤ (1 - t0) * (1 - t1) := mul_nonneg (sub_nonneg.mpr ht0_1) (sub_nonneg.mpr ht1_1)
      have hw01 : 0 ≤ (1 - t0) * t1 := mul_nonneg (sub_nonneg.mpr ht0_1) ht1_0
      have hw10 : 0 ≤ t0 * (1 - t1) := mul_nonneg ht0_0 (sub_nonneg.mpr ht1_1)
      have hw11 : 0 ≤ t0 * t1 := mul_nonneg ht0_0 ht1_0
      cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h11 ⊢
        have hsum := add_le_add
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h00 hw00) (mul_le_mul_of_nonneg_left h01 hw01))
            (mul_le_mul_of_nonneg_left h10 hw10))
          (mul_le_mul_of_nonneg_left h11 hw11)
        have hE : (1 - t0) * (1 - t1) * E_bound + (1 - t0) * t1 * E_bound +
            t0 * (1 - t1) * E_bound + t0 * t1 * E_bound = E_bound := by
          calc _ = ((1 - t0) * (1 - t1) + (1 - t0) * t1 + t0 * (1 - t1) + t0 * t1) * E_bound := by ring
            _ = E_bound := by rw [hw_sum, one_mul]
        linarith only [hsum, hE, hM]
      · simp only [↓reduceIte] at h00 h01 h10 h11 ⊢
        set δ := min (min (A00 - E_bound) (A01 - E_bound)) (min (A10 - E_bound) (A11 - E_bound))
        have hmin : 0 < δ :=
          lt_min (lt_min (sub_pos.mpr h00) (sub_pos.mpr h01)) (lt_min (sub_pos.mpr h10) (sub_pos.mpr h11))
        have h00' : E_bound + δ ≤ A00 := by linarith only [min_le_left (min (A00 - E_bound) (A01 - E_bound)) (min (A10 - E_bound) (A11 - E_bound)), min_le_left (A00 - E_bound) (A01 - E_bound)]
        have h01' : E_bound + δ ≤ A01 := by linarith only [min_le_left (min (A00 - E_bound) (A01 - E_bound)) (min (A10 - E_bound) (A11 - E_bound)), min_le_right (A00 - E_bound) (A01 - E_bound)]
        have h10' : E_bound + δ ≤ A10 := by linarith only [min_le_right (min (A00 - E_bound) (A01 - E_bound)) (min (A10 - E_bound) (A11 - E_bound)), min_le_left (A10 - E_bound) (A11 - E_bound)]
        have h11' : E_bound + δ ≤ A11 := by linarith only [min_le_right (min (A00 - E_bound) (A01 - E_bound)) (min (A10 - E_bound) (A11 - E_bound)), min_le_right (A10 - E_bound) (A11 - E_bound)]
        have hsum := add_le_add
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h00' hw00) (mul_le_mul_of_nonneg_left h01' hw01))
            (mul_le_mul_of_nonneg_left h10' hw10))
          (mul_le_mul_of_nonneg_left h11' hw11)
        have hE : (1 - t0) * (1 - t1) * (E_bound + δ) + (1 - t0) * t1 * (E_bound + δ) +
            t0 * (1 - t1) * (E_bound + δ) + t0 * t1 * (E_bound + δ) = E_bound + δ := by
          calc _ = ((1 - t0) * (1 - t1) + (1 - t0) * t1 + t0 * (1 - t1) + t0 * t1) * (E_bound + δ) := by ring
            _ = E_bound + δ := by rw [hw_sum, one_mul]
        linarith only [hmin, hsum, hE, hM]
    have hG_Lo_le : tangentRelaxedMargin (evalUBasis B (rLo : ℝ)) dvLo.toR (m0Q : ℝ)
        (evalUBasis B (rLo : ℝ) (m0Q : ℝ))
        (evalU' B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (hRho (rLo : ℝ)) (m0Q : ℝ)) c₀ c₁ ≤
        dualObjR (evalUBasis B (rLo : ℝ)) dvLo.toR c₀ c₁ - evalUBasis B (rLo : ℝ) m_c := by
      unfold tangentRelaxedMargin; dsimp [m_c] at htanLo ⊢; linarith only [htanLo]
    have hG_Hi_le : tangentRelaxedMargin (evalUBasis B (rHi : ℝ)) dvHi.toR (m0Q : ℝ)
        (evalUBasis B (rHi : ℝ) (m0Q : ℝ))
        (evalU' B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (hRho (rHi : ℝ)) (m0Q : ℝ)) c₀ c₁ ≤
        dualObjR (evalUBasis B (rHi : ℝ)) dvHi.toR c₀ c₁ - evalUBasis B (rHi : ℝ) m_c := by
      unfold tangentRelaxedMargin; dsimp [m_c] at htanHi ⊢; linarith only [htanHi]
    have hM_Lo := hTRM_blend h4Lo.1 h4Lo.2.1 h4Lo.2.2.1 h4Lo.2.2.2 (le_trans hGLo hG_Lo_le)
    have hM_Hi := hTRM_blend h4Hi.1 h4Hi.2.1 h4Hi.2.2.1 h4Hi.2.2.2 (le_trans hGHi hG_Hi_le)
    have hM_interp : if strict then
          E_bound < (1 - t) * (dualObjR (evalUBasis B (rLo : ℝ)) dvLo.toR c₀ c₁ - evalUBasis B (rLo : ℝ) m_c) +
            t * (dualObjR (evalUBasis B (rHi : ℝ)) dvHi.toR c₀ c₁ - evalUBasis B (rHi : ℝ) m_c)
        else
          E_bound ≤ (1 - t) * (dualObjR (evalUBasis B (rLo : ℝ)) dvLo.toR c₀ c₁ - evalUBasis B (rLo : ℝ) m_c) +
            t * (dualObjR (evalUBasis B (rHi : ℝ)) dvHi.toR c₀ c₁ - evalUBasis B (rHi : ℝ) m_c) := by
      cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte] at hM_Lo hM_Hi ⊢
        linarith only [mul_le_mul_of_nonneg_left hM_Lo h1t, mul_le_mul_of_nonneg_left hM_Hi ht0]
      · simp only [↓reduceIte] at hM_Lo hM_Hi ⊢
        by_cases ht_zero : t = 0
        · rw [ht_zero]; simpa using hM_Lo
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
          have h1 : 0 ≤ (1 - t) * (dualObjR (evalUBasis B (rLo : ℝ)) dvLo.toR c₀ c₁ - evalUBasis B (rLo : ℝ) m_c - E_bound) :=
            mul_nonneg h1t (sub_pos.mpr hM_Lo).le
          have h2 : 0 < t * (dualObjR (evalUBasis B (rHi : ℝ)) dvHi.toR c₀ c₁ - evalUBasis B (rHi : ℝ) m_c - E_bound) :=
            mul_pos ht_pos (sub_pos.mpr hM_Hi)
          linarith only [h1, h2]
    have hM_final : if strict then
          evalUBasis B ρ ((c₀ + c₁) / 2) < dualObjR (evalUBasis B ρ) dv_t c₀ c₁
        else
          evalUBasis B ρ ((c₀ + c₁) / 2) ≤ dualObjR (evalUBasis B ρ) dv_t c₀ c₁ := by
      cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte] at hM_interp ⊢
        change evalUBasis B ρ m_c ≤ dualObjR (evalUBasis B ρ) dv_t c₀ c₁
        linarith only [hM_interp, hdiff_ge]
      · simp only [↓reduceIte] at hM_interp ⊢
        change evalUBasis B ρ m_c < dualObjR (evalUBasis B ρ) dv_t c₀ c₁
        linarith only [hM_interp, hdiff_ge]
    refine MflConj39MidRhoBandGlue.bellmanDualCert_of_dualVec7R dv_t
      (by dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]; exact add_nonneg (mul_nonneg h1t hdvLo.e0A_nn) (mul_nonneg ht0 hdvHi.e0A_nn))
      (by dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]; exact add_nonneg (mul_nonneg h1t hdvLo.e0B_nn) (mul_nonneg ht0 hdvHi.e0B_nn))
      (by dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]; exact add_nonneg (mul_nonneg h1t hdvLo.e1A_nn) (mul_nonneg ht0 hdvHi.e1A_nn))
      (by dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]; exact add_nonneg (mul_nonneg h1t hdvLo.e1B_nn) (mul_nonneg ht0 hdvHi.e1B_nn))
      ?_ hM_final
    intro u v hu0 huv hv1
    rw [hρ_eq]
    exact dualInterp_feasible_of_endpoints dvLo.toR dvHi.toR hrLo_abs hrHi_abs ht0 ht1
      (fun x y hx0 hxy hy1 => by simpa [dualEvalR_toR] using hfeasLo x y hx0 hxy hy1)
      (fun x y hx0 hxy hy1 => by simpa [dualEvalR_toR] using hfeasHi x y hx0 hxy hy1)
      hu0 huv hv1

/-- Soundness of `fastBox4Interp_ok` using precomputed `FastBandConst` once per shard. -/
theorem fastBox4Interp_sound
    (B : MidRhoBasis) (rLo rHi : ℚ) (fc : FastBandConst)
    (hfc : FastBandConstSound B rLo rHi fc)
    (hconc_ok : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (dvLo dvHi : DualVec7) (c₀a c₀b c₁a c₁b : ℚ) (strict : Bool)
    {ρ c₀ c₁ : ℝ}
    (hρ_lo : (rLo : ℝ) ≤ ρ) (hρ_hi : ρ ≤ (rHi : ℝ))
    (hc₀_lo : (c₀a : ℝ) ≤ c₀) (hc₀_hi : c₀ ≤ (c₀b : ℝ))
    (hc₁_lo : (c₁a : ℝ) ≤ c₁) (hc₁_hi : c₁ ≤ (c₁b : ℝ))
    (hfeasLo : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dvLo u v ≤ bellmanK (rLo : ℝ) u v)
    (hfeasHi : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dvHi u v ≤ bellmanK (rHi : ℝ) u v)
    (hok : fastBox4Interp_ok B.powers B.mMax fc dvLo dvHi c₀a c₀b c₁a c₁b strict = true) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold fastBox4Interp_ok at hok
  have hok_dv : (dualVec7ToBall dvLo).ok = true ∧ (dualVec7ToBall dvHi).ok = true := by
    unfold fastBox4InterpB_ok at hok
    dsimp only at hok
    split_ifs at hok with hbad
    have hhdr : ((dualVec7ToBall dvLo).ok && (dualVec7ToBall dvHi).ok &&
        decide (0 ≤ c₀a ∧ c₀a ≤ c₀b ∧ c₀b ≤ 1 ∧
                0 ≤ c₁a ∧ c₁a ≤ c₁b ∧ c₁b ≤ 1 ∧
                0 < ((c₀a + c₀b) / 2 + (c₁a + c₁b) / 2) / 2 ∧
                ((c₀a + c₀b) / 2 + (c₁a + c₁b) / 2) / 2 < 1)) = true := by
      simpa [Bool.not_eq_true'] using hbad
    exact (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hhdr).1
  exact fastBox4InterpB_sound B rLo rHi fc hfc hconc_ok hq (dualVec7ToBall dvLo) (dualVec7ToBall dvHi)
    (dualVec7ToBall_sound hok_dv.1) (dualVec7ToBall_sound hok_dv.2)
    c₀a c₀b c₁a c₁b strict hρ_lo hρ_hi hc₀_lo hc₀_hi hc₁_lo hc₁_hi hfeasLo hfeasHi hok

end FastBox4Interp

/-! ### 4. `FastCoverTree` & `RectDualCovered` -/

section FastCoverTree

/-- Rectangle-level Bellman dual coverage over `[rLo, rHi] × [c₀a, c₀b] × [c₁a, c₁b]`. -/
def RectDualCovered (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ) : Prop :=
  ∀ {ρ c₀ c₁ : ℝ},
    (rLo : ℝ) ≤ ρ → ρ ≤ (rHi : ℝ) →
    (c₀a : ℝ) ≤ c₀ → c₀ ≤ (c₀b : ℝ) →
    (c₁a : ℝ) ≤ c₁ → c₁ ≤ (c₁b : ℝ) →
    0 ≤ c₀ → c₀ < c₁ → c₁ ≤ 1 → ¬(c₀ = 0 ∧ c₁ = 1) →
    ∀ needStrict : Bool,
      (needStrict = true → c₁ = 1 - c₀ ∧ 0 < c₀ ∧ c₀ < 1 / 2) →
      BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ needStrict

theorem rectDualCovered_vacuous (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (hvac : c₁b ≤ c₀a) : RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ _ _ hc0a _ _ hc1b _ hcc _ _ _ _
  have hle : (c₁b : ℝ) ≤ (c₀a : ℝ) := by exact_mod_cast hvac
  linarith

theorem rectDualCovered_mono {B : MidRhoBasis} {rLo rHi c₀a c₀b c₁a c₁b c₀a' c₀b' c₁a' c₁b' : ℚ}
    (hc0a : c₀a' ≤ c₀a) (hc0b : c₀b ≤ c₀b') (hc1a : c₁a' ≤ c₁a) (hc1b : c₁b ≤ c₁b')
    (hcov : RectDualCovered B rLo rHi c₀a' c₀b' c₁a' c₁b') :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi h0a h0b h1a h1b
  exact hcov hrlo hrhi
    (le_trans (by exact_mod_cast hc0a) h0a) (le_trans h0b (by exact_mod_cast hc0b))
    (le_trans (by exact_mod_cast hc1a) h1a) (le_trans h1b (by exact_mod_cast hc1b))

/-- Split a `RectDualCovered` rectangle along `c₀ = mid` (parallel shard stitching). -/
theorem fastCover_split_c0 {B : MidRhoBasis} {rLo rHi c₀a mid c₀b c₁a c₁b : ℚ}
    (hlo : RectDualCovered B rLo rHi c₀a mid c₁a c₁b)
    (hhi : RectDualCovered B rLo rHi mid c₀b c₁a c₁b) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc hc1 hne needStrict hns
  by_cases hle : c₀ ≤ (mid : ℝ)
  · exact hlo hrlo hrhi hc0a hle hc1a hc1b hc0 hcc hc1 hne needStrict hns
  · exact hhi hrlo hrhi (by linarith) hc0b hc1a hc1b hc0 hcc hc1 hne needStrict hns

/-- Split a `RectDualCovered` rectangle along `c₁ = mid` (parallel shard stitching). -/
theorem fastCover_split_c1 {B : MidRhoBasis} {rLo rHi c₀a c₀b c₁a mid c₁b : ℚ}
    (hlo : RectDualCovered B rLo rHi c₀a c₀b c₁a mid)
    (hhi : RectDualCovered B rLo rHi c₀a c₀b mid c₁b) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc hc1 hne needStrict hns
  by_cases hle : c₁ ≤ (mid : ℝ)
  · exact hlo hrlo hrhi hc0a hc0b hc1a hle hc0 hcc hc1 hne needStrict hns
  · exact hhi hrlo hrhi hc0a hc0b (by linarith) hc1b hc0 hcc hc1 hne needStrict hns

/-- Standalone fast BSP cover tree embedding dual indices and box bounds directly on leaves. -/
inductive FastCoverTree where
  | vacuous
  | box4Interp (c₀a c₀b c₁a c₁b : ℚ) (dvLoIdx dvHiIdx : Nat) (strict : Bool)
  | splitC0 (mid : ℚ) (lo hi : FastCoverTree)
  | splitC1 (mid : ℚ) (lo hi : FastCoverTree)
  deriving Repr

private def fastNeedStrictAt (c₀a c₀b c₁a c₁b : ℚ) : Bool :=
  decide (c₀a + c₁a ≤ 1 ∧ 1 ≤ c₀b + c₁b ∧ c₀a < 1 / 2)

private lemma fastNeedStrictAt_of_antiDiag {c₀a c₀b c₁a c₁b c₀ : ℝ}
    (hc0_lo : c₀a ≤ c₀) (hc0_hi : c₀ ≤ c₀b)
    (hc1_lo : c₁a ≤ 1 - c₀) (hc1_hi : 1 - c₀ ≤ c₁b)
    (_hc0_pos : 0 < c₀) (hc0_lt : c₀ < 1 / 2) :
    c₀a + c₁a ≤ 1 ∧ 1 ≤ c₀b + c₁b ∧ c₀a < 1 / 2 :=
  ⟨by linarith, by linarith, by linarith⟩

/-- Pure `Bool` `O(N log B)` verifier for `FastCoverTree` over preconverted `DualBankBallTree`s. -/
def fastCoverTreeBall_ok (B : MidRhoBasis) (fc : FastBandConst)
    (depthLo : Nat) (bankLo : DualBankBallTree)
    (depthHi : Nat) (bankHi : DualBankBallTree) :
    ℚ → ℚ → ℚ → ℚ → FastCoverTree → Bool
  | c₀a, _, _, c₁b, .vacuous => decide (c₁b ≤ c₀a)
  | c₀a, c₀b, c₁a, c₁b, .box4Interp bc₀a bc₀b bc₁a bc₁b dvLoIdx dvHiIdx strict =>
    let ns := fastNeedStrictAt c₀a c₀b c₁a c₁b
    decide (bc₀a ≤ c₀a ∧ c₀b ≤ bc₀b ∧ bc₁a ≤ c₁a ∧ c₁b ≤ bc₁b) &&
      (!ns || strict) &&
      match bankLo.lookup depthLo dvLoIdx, bankHi.lookup depthHi dvHiIdx with
      | some dvLoB, some dvHiB =>
        fastBox4InterpB_ok B.powers B.mMax fc dvLoB dvHiB bc₀a bc₀b bc₁a bc₁b strict
      | _, _ => false
  | c₀a, c₀b, c₁a, c₁b, .splitC0 mid lo hi =>
    decide (c₀a ≤ mid ∧ mid ≤ c₀b) &&
      fastCoverTreeBall_ok B fc depthLo bankLo depthHi bankHi c₀a mid c₁a c₁b lo &&
      fastCoverTreeBall_ok B fc depthLo bankLo depthHi bankHi mid c₀b c₁a c₁b hi
  | c₀a, c₀b, c₁a, c₁b, .splitC1 mid lo hi =>
    decide (c₁a ≤ mid ∧ mid ≤ c₁b) &&
      fastCoverTreeBall_ok B fc depthLo bankLo depthHi bankHi c₀a c₀b c₁a mid lo &&
      fastCoverTreeBall_ok B fc depthLo bankLo depthHi bankHi c₀a c₀b mid c₁b hi

/-- Pure `Bool` `O(N log B)` verifier for `FastCoverTree` hoisting `DualBankTree.toBallTree` ONCE. -/
def fastCoverTree_ok (B : MidRhoBasis) (fc : FastBandConst)
    (depthLo : Nat) (bankLo : DualBankTree)
    (depthHi : Nat) (bankHi : DualBankTree)
    (c₀a c₀b c₁a c₁b : ℚ) (t : FastCoverTree) : Bool :=
  fastCoverTreeBall_ok B fc depthLo bankLo.toBallTree depthHi bankHi.toBallTree c₀a c₀b c₁a c₁b t

/-- Compose `fastCoverTree_ok` across `splitC0` nodes. -/
theorem fastCoverTree_ok_splitC0 (B : MidRhoBasis) (fc : FastBandConst)
    (depthLo : Nat) (bankLo : DualBankTree)
    (depthHi : Nat) (bankHi : DualBankTree)
    (c₀a c₀b c₁a c₁b mid : ℚ) (lo hi : FastCoverTree)
    (hmid : c₀a ≤ mid ∧ mid ≤ c₀b)
    (hlo : fastCoverTree_ok B fc depthLo bankLo depthHi bankHi c₀a mid c₁a c₁b lo = true)
    (hhi : fastCoverTree_ok B fc depthLo bankLo depthHi bankHi mid c₀b c₁a c₁b hi = true) :
    fastCoverTree_ok B fc depthLo bankLo depthHi bankHi c₀a c₀b c₁a c₁b (.splitC0 mid lo hi) = true := by
  simp only [fastCoverTree_ok] at hlo hhi ⊢
  simp only [fastCoverTreeBall_ok, Bool.and_eq_true]
  exact ⟨⟨decide_eq_true hmid, hlo⟩, hhi⟩

/-- Compose `fastCoverTree_ok` across `splitC1` nodes. -/
theorem fastCoverTree_ok_splitC1 (B : MidRhoBasis) (fc : FastBandConst)
    (depthLo : Nat) (bankLo : DualBankTree)
    (depthHi : Nat) (bankHi : DualBankTree)
    (c₀a c₀b c₁a c₁b mid : ℚ) (lo hi : FastCoverTree)
    (hmid : c₁a ≤ mid ∧ mid ≤ c₁b)
    (hlo : fastCoverTree_ok B fc depthLo bankLo depthHi bankHi c₀a c₀b c₁a mid lo = true)
    (hhi : fastCoverTree_ok B fc depthLo bankLo depthHi bankHi c₀a c₀b mid c₁b hi = true) :
    fastCoverTree_ok B fc depthLo bankLo depthHi bankHi c₀a c₀b c₁a c₁b (.splitC1 mid lo hi) = true := by
  simp only [fastCoverTree_ok] at hlo hhi ⊢
  simp only [fastCoverTreeBall_ok, Bool.and_eq_true]
  exact ⟨⟨decide_eq_true hmid, hlo⟩, hhi⟩

/-- Soundness of `fastCoverTreeBall_ok`: produces `RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b`. -/
theorem fastCoverTreeBall_sound
    (B : MidRhoBasis) (rLo rHi : ℚ) (fc : FastBandConst)
    (depthLo : Nat) (bankLo : DualBankBallTree)
    (depthHi : Nat) (bankHi : DualBankBallTree)
    (hfc_ok : fastBandConst_ok B rLo rHi fc = true)
    (hconc : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hbankLo : bankLo.All (fun dvB => dvB.ok = true →
      ∃ dv, dvB.Contains dv ∧
        ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK (rLo : ℝ) u v))
    (hbankHi : bankHi.All (fun dvB => dvB.ok = true →
      ∃ dv, dvB.Contains dv ∧
        ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK (rHi : ℝ) u v))
    (c₀a c₀b c₁a c₁b : ℚ) (t : FastCoverTree)
    (ht_ok : fastCoverTreeBall_ok B fc depthLo bankLo depthHi bankHi c₀a c₀b c₁a c₁b t = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  have hfc := fastBandConst_sound hfc_ok
  induction t generalizing c₀a c₀b c₁a c₁b with
  | vacuous =>
    unfold fastCoverTreeBall_ok at ht_ok
    intro ρ c₀ c₁
    exact rectDualCovered_vacuous B rLo rHi c₀a c₀b c₁a c₁b (of_decide_eq_true ht_ok)
  | splitC0 mid lo hi ihlo ihhi =>
    unfold fastCoverTreeBall_ok at ht_ok
    have hp2 := (Bool.and_eq_true _ _).mp ht_ok
    have hp1 := (Bool.and_eq_true _ _).mp hp2.1
    intro ρ c₀ c₁
    exact fastCover_split_c0 (ihlo c₀a mid c₁a c₁b hp1.2) (ihhi mid c₀b c₁a c₁b hp2.2)
  | splitC1 mid lo hi ihlo ihhi =>
    unfold fastCoverTreeBall_ok at ht_ok
    have hp2 := (Bool.and_eq_true _ _).mp ht_ok
    have hp1 := (Bool.and_eq_true _ _).mp hp2.1
    intro ρ c₀ c₁
    exact fastCover_split_c1 (ihlo c₀a c₀b c₁a mid hp1.2) (ihhi c₀a c₀b mid c₁b hp2.2)
  | box4Interp bc₀a bc₀b bc₁a bc₁b dvLoIdx dvHiIdx strict =>
    intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b _ _ _ _ needStrict hns
    unfold fastCoverTreeBall_ok at ht_ok
    dsimp only at ht_ok
    have hp2 := (Bool.and_eq_true _ _).mp ht_ok
    have hp1 := (Bool.and_eq_true _ _).mp hp2.1
    have hbds := of_decide_eq_true hp1.1
    have hns_imp : needStrict = true → fastNeedStrictAt c₀a c₀b c₁a c₁b = true := by
      intro hnt
      obtain ⟨hc1_eq, hc0_pos, hc0_half⟩ := hns hnt
      unfold fastNeedStrictAt
      have hR := fastNeedStrictAt_of_antiDiag hc0a hc0b (hc1_eq ▸ hc1a) (hc1_eq ▸ hc1b) hc0_pos hc0_half
      have hR3 : ((c₀a : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by push_cast; exact hR.2.2
      exact decide_eq_true ⟨by exact_mod_cast hR.1, by exact_mod_cast hR.2.1, by exact_mod_cast hR3⟩
    have hmatch := hp2.2
    cases hgetLo : bankLo.lookup depthLo dvLoIdx with
    | none => simp [hgetLo] at hmatch
    | some dvLoB =>
      cases hgetHi : bankHi.lookup depthHi dvHiIdx with
      | none => simp [hgetLo, hgetHi] at hmatch
      | some dvHiB =>
        simp only [hgetLo, hgetHi] at hmatch
        have hbox_hdr : dvLoB.ok = true ∧ dvHiB.ok = true := by
          unfold fastBox4InterpB_ok at hmatch
          dsimp only at hmatch
          split_ifs at hmatch with hbad
          have hhdr : (dvLoB.ok && dvHiB.ok &&
              decide (0 ≤ bc₀a ∧ bc₀a ≤ bc₀b ∧ bc₀b ≤ 1 ∧
                      0 ≤ bc₁a ∧ bc₁a ≤ bc₁b ∧ bc₁b ≤ 1 ∧
                      0 < ((bc₀a + bc₀b) / 2 + (bc₁a + bc₁b) / 2) / 2 ∧
                      ((bc₀a + bc₀b) / 2 + (bc₁a + bc₁b) / 2) / 2 < 1)) = true := by
            simpa [Bool.not_eq_true'] using hbad
          exact (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hhdr).1
        obtain ⟨dvLo, hdvLo_c, hfeasLo⟩ := DualBankBallTree.lookup_mem hbankLo hgetLo hbox_hdr.1
        obtain ⟨dvHi, hdvHi_c, hfeasHi⟩ := DualBankBallTree.lookup_mem hbankHi hgetHi hbox_hdr.2
        have hc0_lo' : (bc₀a : ℝ) ≤ c₀ := le_trans (by exact_mod_cast hbds.1) hc0a
        have hc0_hi' : c₀ ≤ (bc₀b : ℝ) := le_trans hc0b (by exact_mod_cast hbds.2.1)
        have hc1_lo' : (bc₁a : ℝ) ≤ c₁ := le_trans (by exact_mod_cast hbds.2.2.1) hc1a
        have hc1_hi' : c₁ ≤ (bc₁b : ℝ) := le_trans hc1b (by exact_mod_cast hbds.2.2.2)
        have hcert := fastBox4InterpB_sound B rLo rHi fc hfc hconc hq dvLoB dvHiB hdvLo_c hdvHi_c
          bc₀a bc₀b bc₁a bc₁b strict hrlo hrhi hc0_lo' hc0_hi' hc1_lo' hc1_hi'
          hfeasLo hfeasHi hmatch
        exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp_all)

/-- Soundness of `fastCoverTree_ok`: produces `RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b`. -/
theorem fastCoverTree_sound
    (B : MidRhoBasis) (rLo rHi : ℚ) (fc : FastBandConst)
    (depthLo : Nat) (bankLo : DualBankTree)
    (depthHi : Nat) (bankHi : DualBankTree)
    (hfc_ok : fastBandConst_ok B rLo rHi fc = true)
    (hconc : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hbankLo : bankLo.All (fun dv =>
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK (rLo : ℝ) u v))
    (hbankHi : bankHi.All (fun dv =>
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK (rHi : ℝ) u v))
    (c₀a c₀b c₁a c₁b : ℚ) (t : FastCoverTree)
    (ht_ok : fastCoverTree_ok B fc depthLo bankLo depthHi bankHi c₀a c₀b c₁a c₁b t = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b :=
  fastCoverTreeBall_sound B rLo rHi fc depthLo bankLo.toBallTree depthHi bankHi.toBallTree
    hfc_ok hconc hq
    (DualBankTree.toBallTree_all hbankLo)
    (DualBankTree.toBallTree_all hbankHi)
    c₀a c₀b c₁a c₁b t ht_ok

end FastCoverTree

/-! ### 5. Parallel Shard Stitching (`CertifiedShard`, `FastStitchTree`, `conj39At_of_fastShards`) -/

section ShardStitching

/-- A verified shard theorem covering `[c₀a, c₀b] × [c₁a, c₁b]` on band `[rLo, rHi]`. -/
structure CertifiedShard (B : MidRhoBasis) (rLo rHi : ℚ) where
  c₀a : ℚ
  c₀b : ℚ
  c₁a : ℚ
  c₁b : ℚ
  cov : RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b

/-- Outer BSP tree stitching parallel shards (`K ~ 20..100` leaves) in `< 10ms`. -/
inductive FastStitchTree where
  | vacuous
  | shard (idx : Nat)
  | splitC0 (mid : ℚ) (lo hi : FastStitchTree)
  | splitC1 (mid : ℚ) (lo hi : FastStitchTree)
  deriving Repr

/-- Computable verifier checking that `FastStitchTree` covers `[c₀a, c₀b] × [c₁a, c₁b]`. -/
def fastStitchTree_ok (rects : List (ℚ × ℚ × ℚ × ℚ)) :
    ℚ → ℚ → ℚ → ℚ → FastStitchTree → Bool
  | c₀a, _, _, c₁b, .vacuous => decide (c₁b ≤ c₀a)
  | c₀a, c₀b, c₁a, c₁b, .shard idx =>
    match rects[idx]? with
    | none => false
    | some (sc₀a, sc₀b, sc₁a, sc₁b) =>
      decide (sc₀a ≤ c₀a ∧ c₀b ≤ sc₀b ∧ sc₁a ≤ c₁a ∧ c₁b ≤ sc₁b)
  | c₀a, c₀b, c₁a, c₁b, .splitC0 mid lo hi =>
    decide (c₀a ≤ mid ∧ mid ≤ c₀b) &&
      fastStitchTree_ok rects c₀a mid c₁a c₁b lo &&
      fastStitchTree_ok rects mid c₀b c₁a c₁b hi
  | c₀a, c₀b, c₁a, c₁b, .splitC1 mid lo hi =>
    decide (c₁a ≤ mid ∧ mid ≤ c₁b) &&
      fastStitchTree_ok rects c₀a c₀b c₁a mid lo &&
      fastStitchTree_ok rects c₀a c₀b mid c₁b hi

private lemma fastStitchTree_sound {B : MidRhoBasis} {rLo rHi : ℚ}
    (shards : List (CertifiedShard B rLo rHi)) :
    ∀ (c₀a c₀b c₁a c₁b : ℚ) (t : FastStitchTree),
      fastStitchTree_ok (shards.map fun s => (s.c₀a, s.c₀b, s.c₁a, s.c₁b)) c₀a c₀b c₁a c₁b t = true →
      RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b
  | c₀a, c₀b, c₁a, c₁b, .vacuous, hok => by
    unfold fastStitchTree_ok at hok
    exact rectDualCovered_vacuous B rLo rHi c₀a c₀b c₁a c₁b (of_decide_eq_true hok)
  | c₀a, c₀b, c₁a, c₁b, .shard idx, hok => by
    unfold fastStitchTree_ok at hok
    simp only [List.getElem?_map] at hok
    cases hget : shards[idx]? with
    | none => simp [hget] at hok
    | some s =>
      simp only [hget, Option.map_some] at hok
      have hb := of_decide_eq_true hok
      exact rectDualCovered_mono hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 s.cov
  | c₀a, c₀b, c₁a, c₁b, .splitC0 mid lo hi, hok => by
    unfold fastStitchTree_ok at hok
    have hp2 := (Bool.and_eq_true _ _).mp hok
    have hp1 := (Bool.and_eq_true _ _).mp hp2.1
    exact fastCover_split_c0
      (fastStitchTree_sound shards c₀a mid c₁a c₁b lo hp1.2)
      (fastStitchTree_sound shards mid c₀b c₁a c₁b hi hp2.2)
  | c₀a, c₀b, c₁a, c₁b, .splitC1 mid lo hi, hok => by
    unfold fastStitchTree_ok at hok
    have hp2 := (Bool.and_eq_true _ _).mp hok
    have hp1 := (Bool.and_eq_true _ _).mp hp2.1
    exact fastCover_split_c1
      (fastStitchTree_sound shards c₀a c₀b c₁a mid lo hp1.2)
      (fastStitchTree_sound shards c₀a c₀b mid c₁b hi hp2.2)

/-- Top-level `MflConj39.Conj39At n ρ` theorem from a `RectDualCovered B rLo rHi 0 1 0 1` proof. -/
theorem conj39At_of_rectDualCovered
    (B : MidRhoBasis) (rLo rHi cCut1D : ℚ)
    (tree1D_1 tree1D_2 : SplitTree2DFast)
    (hbds : 0 < rLo ∧ rLo ≤ rHi ∧ rHi < 1 ∧ B.rhoLoQ < B.rhoHiQ)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (heval1d : eval1D_ok B (fastRatInterval rLo rHi) cCut1D tree1D_1 tree1D_2 = true)
    (hrect : RectDualCovered B rLo rHi 0 1 0 1)
    {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ_lo : (rLo : ℝ) ≤ |ρ|) (hρ_hi : |ρ| ≤ (rHi : ℝ)) :
    MflConj39.Conj39At n ρ := by
  have hrLo_pos : (0 : ℝ) < (rLo : ℝ) := by exact_mod_cast hbds.1
  have hrHi_lt1 : (rHi : ℝ) < 1 := by exact_mod_cast hbds.2.2.1
  have hρ_abs_pos : 0 < |ρ| := lt_of_lt_of_le hrLo_pos hρ_lo
  have hρ_abs_lt1 : |ρ| < 1 := lt_of_le_of_lt hρ_hi hrHi_lt1
  have hρ_mem : (fastRatInterval rLo rHi).mem |ρ| := fastRatInterval_mem hρ_lo hρ_hi
  have hρ_abs_abs : |(|ρ|)| ≤ 1 := by rw [abs_abs]; exact hρ_abs_lt1.le
  refine conj39At_of_bellmanDual_abs hρ_abs_pos hρ_abs_lt1
    (evalUBasis_zero B hq |ρ|).le
    (evalUBasis_one B |ρ|).le
    (evalUBasis_half B |ρ|)
    (fun c hc0 hc1 hhalf => eval1D_sound B (fastRatInterval rLo rHi)
      cCut1D tree1D_1 tree1D_2 heval1d hρ_mem hρ_abs_abs hc0 hc1 hhalf)
    ?_ ?_ hn
  · intro c₀ c₁ hc0 hcc hc1 hne
    exact hrect hρ_lo hρ_hi (by norm_num; exact hc0) (by norm_num; exact le_trans hcc.le hc1)
      (by norm_num; exact le_trans hc0 hcc.le) (by norm_num; exact hc1)
      hc0 hcc hc1 hne false (by simp)
  · intro c₀ hc0 hc_half
    exact hrect hρ_lo hρ_hi (by norm_num; exact hc0.le) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      hc0.le (by linarith) (by linarith) (fun ⟨h1, _⟩ => by linarith)
      true (fun _ => ⟨rfl, hc0, hc_half⟩)

/-- **Parallel Shard Stitching Theorem**:
    Combines `K` independently compiled `CertifiedShard`s (plus any collar shards)
    via a `FastStitchTree` into the exact `MflConj39.Conj39At n ρ` conclusion. -/
theorem conj39At_of_fastShards
    (B : MidRhoBasis) (rLo rHi cCut1D : ℚ)
    (tree1D_1 tree1D_2 : SplitTree2DFast)
    (hbds : 0 < rLo ∧ rLo ≤ rHi ∧ rHi < 1 ∧ B.rhoLoQ < B.rhoHiQ)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (heval1d : eval1D_ok B (fastRatInterval rLo rHi) cCut1D tree1D_1 tree1D_2 = true)
    (shards : List (CertifiedShard B rLo rHi))
    (stitch : FastStitchTree)
    (hstitch : fastStitchTree_ok (shards.map fun s => (s.c₀a, s.c₀b, s.c₁a, s.c₁b)) 0 1 0 1 stitch = true)
    {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ_lo : (rLo : ℝ) ≤ |ρ|) (hρ_hi : |ρ| ≤ (rHi : ℝ)) :
    MflConj39.Conj39At n ρ :=
  conj39At_of_rectDualCovered B rLo rHi cCut1D tree1D_1 tree1D_2 hbds hq heval1d
    (fastStitchTree_sound shards 0 1 0 1 stitch hstitch) hn hρ_lo hρ_hi

/-- Top-level `MflConj39.Conj39At n ρ` theorem from `RectDualCovered` using `eval1DCombined_ok`. -/
theorem conj39At_of_rectDualCovered_combined
    (B : MidRhoBasis) (rLo rHi cCut1D : ℚ)
    (tree1D_1 tree1D_2 : SplitTree2DFast)
    (hbds : 0 < rLo ∧ rLo ≤ rHi ∧ rHi < 1 ∧ B.rhoLoQ < B.rhoHiQ)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (heval1d : eval1DCombined_ok B (fastRatInterval rLo rHi) cCut1D tree1D_1 tree1D_2 = true)
    (hrect : RectDualCovered B rLo rHi 0 1 0 1)
    {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ_lo : (rLo : ℝ) ≤ |ρ|) (hρ_hi : |ρ| ≤ (rHi : ℝ)) :
    MflConj39.Conj39At n ρ := by
  have hrLo_pos : (0 : ℝ) < (rLo : ℝ) := by exact_mod_cast hbds.1
  have hrHi_lt1 : (rHi : ℝ) < 1 := by exact_mod_cast hbds.2.2.1
  have hρ_abs_pos : 0 < |ρ| := lt_of_lt_of_le hrLo_pos hρ_lo
  have hρ_abs_lt1 : |ρ| < 1 := lt_of_le_of_lt hρ_hi hrHi_lt1
  have hρ_mem : (fastRatInterval rLo rHi).mem |ρ| := fastRatInterval_mem hρ_lo hρ_hi
  have hρ_abs_abs : |(|ρ|)| ≤ 1 := by rw [abs_abs]; exact hρ_abs_lt1.le
  refine conj39At_of_bellmanDual_abs hρ_abs_pos hρ_abs_lt1
    (evalUBasis_zero B hq |ρ|).le
    (evalUBasis_one B |ρ|).le
    (evalUBasis_half B |ρ|)
    (fun c hc0 hc1 hhalf => eval1DCombined_sound B (fastRatInterval rLo rHi)
      cCut1D tree1D_1 tree1D_2 heval1d hρ_mem hρ_abs_abs hc0 hc1 hhalf)
    ?_ ?_ hn
  · intro c₀ c₁ hc0 hcc hc1 hne
    exact hrect hρ_lo hρ_hi (by norm_num; exact hc0) (by norm_num; exact le_trans hcc.le hc1)
      (by norm_num; exact le_trans hc0 hcc.le) (by norm_num; exact hc1)
      hc0 hcc hc1 hne false (by simp)
  · intro c₀ hc0 hc_half
    exact hrect hρ_lo hρ_hi (by norm_num; exact hc0.le) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      hc0.le (by linarith) (by linarith) (fun ⟨h1, _⟩ => by linarith)
      true (fun _ => ⟨rfl, hc0, hc_half⟩)

/-- **Parallel Shard Stitching Theorem (Combined 1D MVT)**:
    Combines `K` independently compiled `CertifiedShard`s using `eval1DCombined_ok`
    via a `FastStitchTree` into `MflConj39.Conj39At n ρ`. -/
theorem conj39At_of_fastShards_combined
    (B : MidRhoBasis) (rLo rHi cCut1D : ℚ)
    (tree1D_1 tree1D_2 : SplitTree2DFast)
    (hbds : 0 < rLo ∧ rLo ≤ rHi ∧ rHi < 1 ∧ B.rhoLoQ < B.rhoHiQ)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (heval1d : eval1DCombined_ok B (fastRatInterval rLo rHi) cCut1D tree1D_1 tree1D_2 = true)
    (shards : List (CertifiedShard B rLo rHi))
    (stitch : FastStitchTree)
    (hstitch : fastStitchTree_ok (shards.map fun s => (s.c₀a, s.c₀b, s.c₁a, s.c₁b)) 0 1 0 1 stitch = true)
    {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ_lo : (rLo : ℝ) ≤ |ρ|) (hρ_hi : |ρ| ≤ (rHi : ℝ)) :
    MflConj39.Conj39At n ρ :=
  conj39At_of_rectDualCovered_combined B rLo rHi cCut1D tree1D_1 tree1D_2 hbds hq heval1d
    (fastStitchTree_sound shards 0 1 0 1 stitch hstitch) hn hρ_lo hρ_hi

/-- Rectangle-level Bellman dual coverage restricted to pairs with midpoint above δ or at balance (where strictness is required). -/
def RectDualCoveredAbove (B : MidRhoBasis) (rLo rHi δ c₀a c₀b c₁a c₁b : ℚ) : Prop :=
  ∀ {ρ c₀ c₁ : ℝ},
    (rLo : ℝ) ≤ ρ → ρ ≤ (rHi : ℝ) →
    (c₀a : ℝ) ≤ c₀ → c₀ ≤ (c₀b : ℝ) →
    (c₁a : ℝ) ≤ c₁ → c₁ ≤ (c₁b : ℝ) →
    0 ≤ c₀ → c₀ < c₁ → c₁ ≤ 1 → ¬(c₀ = 0 ∧ c₁ = 1) →
    ((δ : ℝ) < (c₀ + c₁) / 2 ∨ (c₀ + c₁) / 2 = 1 / 2) →
    ∀ needStrict : Bool,
      (needStrict = true → c₁ = 1 - c₀ ∧ 0 < c₀ ∧ c₀ < 1 / 2) →
      BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ needStrict

private lemma rectDualCoveredAbove_of_full {B : MidRhoBasis} {rLo rHi δ c₀a c₀b c₁a c₁b : ℚ}
    (hcov : RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b) :
    RectDualCoveredAbove B rLo rHi δ c₀a c₀b c₁a c₁b :=
  fun hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc hc1 hne _ needStrict hns =>
    hcov hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc hc1 hne needStrict hns

private lemma rectDualCoveredAbove_vacuous (B : MidRhoBasis) (rLo rHi δ c₀a c₀b c₁a c₁b : ℚ)
    (hvac : c₁b ≤ c₀a ∨ (c₀b + c₁b ≤ 2 * δ ∧ c₀b + c₁b < 1)) :
    RectDualCoveredAbove B rLo rHi δ c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ _ _ _ hc0b _ hc1b _ hcc _ _ hmid _ _
  rcases hvac with hdiag | ⟨hsum, hbal⟩
  · exfalso
    have hle : (c₁b : ℝ) ≤ (c₀a : ℝ) := by exact_mod_cast hdiag
    linarith
  · have hsum' : (c₀b : ℝ) + (c₁b : ℝ) ≤ 2 * (δ : ℝ) := by exact_mod_cast hsum
    have hbal' : (c₀b : ℝ) + (c₁b : ℝ) < 1 := by exact_mod_cast hbal
    rcases hmid with h | h <;> linarith

private lemma rectDualCoveredAbove_mono {B : MidRhoBasis} {rLo rHi δ c₀a c₀b c₁a c₁b c₀a' c₀b' c₁a' c₁b' : ℚ}
    (hc0a : c₀a' ≤ c₀a) (hc0b : c₀b ≤ c₀b') (hc1a : c₁a' ≤ c₁a) (hc1b : c₁b ≤ c₁b')
    (hcov : RectDualCoveredAbove B rLo rHi δ c₀a' c₀b' c₁a' c₁b') :
    RectDualCoveredAbove B rLo rHi δ c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi h0a h0b h1a h1b
  exact hcov hrlo hrhi
    (le_trans (by exact_mod_cast hc0a) h0a) (le_trans h0b (by exact_mod_cast hc0b))
    (le_trans (by exact_mod_cast hc1a) h1a) (le_trans h1b (by exact_mod_cast hc1b))

private lemma fastCoverAbove_split_c0 {B : MidRhoBasis} {rLo rHi δ c₀a mid c₀b c₁a c₁b : ℚ}
    (hlo : RectDualCoveredAbove B rLo rHi δ c₀a mid c₁a c₁b)
    (hhi : RectDualCoveredAbove B rLo rHi δ mid c₀b c₁a c₁b) :
    RectDualCoveredAbove B rLo rHi δ c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc hc1 hne hmid needStrict hns
  by_cases hle : c₀ ≤ (mid : ℝ)
  · exact hlo hrlo hrhi hc0a hle hc1a hc1b hc0 hcc hc1 hne hmid needStrict hns
  · exact hhi hrlo hrhi (by linarith) hc0b hc1a hc1b hc0 hcc hc1 hne hmid needStrict hns

private lemma fastCoverAbove_split_c1 {B : MidRhoBasis} {rLo rHi δ c₀a c₀b c₁a mid c₁b : ℚ}
    (hlo : RectDualCoveredAbove B rLo rHi δ c₀a c₀b c₁a mid)
    (hhi : RectDualCoveredAbove B rLo rHi δ c₀a c₀b mid c₁b) :
    RectDualCoveredAbove B rLo rHi δ c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc hc1 hne hmid needStrict hns
  by_cases hle : c₁ ≤ (mid : ℝ)
  · exact hlo hrlo hrhi hc0a hc0b hc1a hle hc0 hcc hc1 hne hmid needStrict hns
  · exact hhi hrlo hrhi hc0a hc0b (by linarith) hc1b hc0 hcc hc1 hne hmid needStrict hns

/-- Splice-aware outer `FastStitchTree` verifier covering `{(c₀, c₁) | c₀ < c₁ ∧ (δ < (c₀ + c₁)/2 ∨ (c₀ + c₁)/2 = 1/2)}`. -/
def fastStitchTreeSplice_ok (δ : ℚ) (rects : List (ℚ × ℚ × ℚ × ℚ)) :
    ℚ → ℚ → ℚ → ℚ → FastStitchTree → Bool
  | c₀a, c₀b, c₁a, c₁b, .vacuous =>
    let _ := c₁a
    decide (c₁b ≤ c₀a ∨ (c₀b + c₁b ≤ 2 * δ ∧ c₀b + c₁b < 1))
  | c₀a, c₀b, c₁a, c₁b, .shard idx =>
    match rects[idx]? with
    | none => false
    | some (sc₀a, sc₀b, sc₁a, sc₁b) =>
      decide (sc₀a ≤ c₀a ∧ c₀b ≤ sc₀b ∧ sc₁a ≤ c₁a ∧ c₁b ≤ sc₁b)
  | c₀a, c₀b, c₁a, c₁b, .splitC0 mid lo hi =>
    decide (c₀a ≤ mid ∧ mid ≤ c₀b) &&
      fastStitchTreeSplice_ok δ rects c₀a mid c₁a c₁b lo &&
      fastStitchTreeSplice_ok δ rects mid c₀b c₁a c₁b hi
  | c₀a, c₀b, c₁a, c₁b, .splitC1 mid lo hi =>
    decide (c₁a ≤ mid ∧ mid ≤ c₁b) &&
      fastStitchTreeSplice_ok δ rects c₀a c₀b c₁a mid lo &&
      fastStitchTreeSplice_ok δ rects c₀a c₀b mid c₁b hi

theorem fastStitchTreeSplice_sound {B : MidRhoBasis} {rLo rHi δ : ℚ}
    (shards : List (CertifiedShard B rLo rHi)) :
    ∀ (c₀a c₀b c₁a c₁b : ℚ) (t : FastStitchTree),
      fastStitchTreeSplice_ok δ (shards.map fun s => (s.c₀a, s.c₀b, s.c₁a, s.c₁b)) c₀a c₀b c₁a c₁b t = true →
      RectDualCoveredAbove B rLo rHi δ c₀a c₀b c₁a c₁b
  | c₀a, c₀b, c₁a, c₁b, .vacuous, hok => by
    unfold fastStitchTreeSplice_ok at hok
    exact rectDualCoveredAbove_vacuous B rLo rHi δ c₀a c₀b c₁a c₁b (of_decide_eq_true hok)
  | c₀a, c₀b, c₁a, c₁b, .shard idx, hok => by
    unfold fastStitchTreeSplice_ok at hok
    simp only [List.getElem?_map] at hok
    cases hget : shards[idx]? with
    | none => simp [hget] at hok
    | some s =>
      simp only [hget, Option.map_some] at hok
      have hb := of_decide_eq_true hok
      exact rectDualCoveredAbove_of_full (rectDualCovered_mono hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 s.cov)
  | c₀a, c₀b, c₁a, c₁b, .splitC0 mid lo hi, hok => by
    unfold fastStitchTreeSplice_ok at hok
    have hp2 := (Bool.and_eq_true _ _).mp hok
    have hp1 := (Bool.and_eq_true _ _).mp hp2.1
    exact fastCoverAbove_split_c0
      (fastStitchTreeSplice_sound shards c₀a mid c₁a c₁b lo hp1.2)
      (fastStitchTreeSplice_sound shards mid c₀b c₁a c₁b hi hp2.2)
  | c₀a, c₀b, c₁a, c₁b, .splitC1 mid lo hi, hok => by
    unfold fastStitchTreeSplice_ok at hok
    have hp2 := (Bool.and_eq_true _ _).mp hok
    have hp1 := (Bool.and_eq_true _ _).mp hp2.1
    exact fastCoverAbove_split_c1
      (fastStitchTreeSplice_sound shards c₀a c₀b c₁a mid lo hp1.2)
      (fastStitchTreeSplice_sound shards c₀a c₀b mid c₁b hi hp2.2)

/-- **Parallel Shard Stitching + Pure-Power Splice Theorem** (`eval1D_ok` variant):
    combines outer `CertifiedShard`s covering `{(c₀, c₁) | (δ < (c₀ + c₁)/2 ∨ (c₀ + c₁)/2 = 1/2)}` via
    `fastStitchTreeSplice_ok` with inner pure-power `SpliceSlab`s verified by `spliceSlabsChain_ok`. -/
theorem conj39At_of_fastShards_splice
    (B : MidRhoBasis) (rLo rHi cCut1D δ : ℚ)
    (tree1D_1 tree1D_2 : SplitTree2DFast)
    (hbds : 0 < rLo ∧ rLo ≤ rHi ∧ rHi < 1 ∧ B.rhoLoQ < B.rhoHiQ)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (heval1d : eval1D_ok B (fastRatInterval rLo rHi) cCut1D tree1D_1 tree1D_2 = true)
    (shards : List (CertifiedShard B rLo rHi))
    (stitch : FastStitchTree)
    (hstitch : fastStitchTreeSplice_ok δ (shards.map fun s => (s.c₀a, s.c₀b, s.c₁a, s.c₁b)) 0 1 0 1 stitch = true)
    (slabs : List SpliceSlab)
    (hsplice : spliceSlabsChain_ok B δ rHi rLo slabs = true)
    {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ_lo : (rLo : ℝ) ≤ |ρ|) (hρ_hi : |ρ| ≤ (rHi : ℝ)) :
    MflConj39.Conj39At n ρ := by
  have hband : B.rhoLoR < B.rhoHiR := by
    have hR : (B.rhoLoQ : ℝ) < (B.rhoHiQ : ℝ) := by exact_mod_cast hbds.2.2.2
    unfold MidRhoBasis.rhoLoQ MidRhoBasis.rhoHiQ at hR
    unfold MidRhoBasis.rhoLoR MidRhoBasis.rhoHiR
    push_cast at hR; exact hR
  have hrLo_pos : (0 : ℝ) < (rLo : ℝ) := by exact_mod_cast hbds.1
  have hrHi_lt1 : (rHi : ℝ) < 1 := by exact_mod_cast hbds.2.2.1
  have hρ_abs_pos : 0 < |ρ| := lt_of_lt_of_le hrLo_pos hρ_lo
  have hρ_abs_lt1 : |ρ| < 1 := lt_of_le_of_lt hρ_hi hrHi_lt1
  have hρ_mem : (fastRatInterval rLo rHi).mem |ρ| := fastRatInterval_mem hρ_lo hρ_hi
  have hρ_abs_abs : |(|ρ|)| ≤ 1 := by rw [abs_abs]; exact hρ_abs_lt1.le
  obtain ⟨s, _, hs_ok, hs_lo, hs_hi⟩ := spliceSlabsChain_sound B δ rHi slabs rLo hsplice hρ_lo hρ_hi
  obtain ⟨hd_pos, hd_half, hq_ge, hUδ, hl, hr⟩ := spliceSlab_sound B δ s hband hq hs_ok hs_lo hs_hi
  have hrect : RectDualCoveredAbove B rLo rHi δ 0 1 0 1 :=
    fastStitchTreeSplice_sound shards 0 1 0 1 stitch hstitch
  refine conj39At_of_purePower_splice hρ_abs_pos hρ_abs_lt1 hd_pos hd_half hq_ge hUδ
    (evalUBasis_one B |ρ|).le (evalUBasis_half B |ρ|) hl hr
    (fun c hc0 hc1 hhalf => eval1D_sound B (fastRatInterval rLo rHi)
      cCut1D tree1D_1 tree1D_2 heval1d hρ_mem hρ_abs_abs hc0 hc1 hhalf)
    ?_ ?_ hn
  · intro c₀ c₁ hc0 hcc hc1 hne hmid
    exact hrect hρ_lo hρ_hi (by norm_num; exact hc0) (by norm_num; exact le_trans hcc.le hc1)
      (by norm_num; exact le_trans hc0 hcc.le) (by norm_num; exact hc1)
      hc0 hcc hc1 hne (Or.inl hmid) false (by simp)
  · intro c₀ hc0 hc_half
    exact hrect hρ_lo hρ_hi (by norm_num; exact hc0.le) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      hc0.le (by linarith) (by linarith) (fun ⟨h1, _⟩ => by linarith)
      (Or.inr (by ring)) true (fun _ => ⟨rfl, hc0, hc_half⟩)

/-- **Parallel Shard Stitching + Pure-Power Splice Theorem** (`eval1DCombined_ok` variant). -/
theorem conj39At_of_fastShards_splice_combined
    (B : MidRhoBasis) (rLo rHi cCut1D δ : ℚ)
    (tree1D_1 tree1D_2 : SplitTree2DFast)
    (hbds : 0 < rLo ∧ rLo ≤ rHi ∧ rHi < 1 ∧ B.rhoLoQ < B.rhoHiQ)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (heval1d : eval1DCombined_ok B (fastRatInterval rLo rHi) cCut1D tree1D_1 tree1D_2 = true)
    (shards : List (CertifiedShard B rLo rHi))
    (stitch : FastStitchTree)
    (hstitch : fastStitchTreeSplice_ok δ (shards.map fun s => (s.c₀a, s.c₀b, s.c₁a, s.c₁b)) 0 1 0 1 stitch = true)
    (slabs : List SpliceSlab)
    (hsplice : spliceSlabsChain_ok B δ rHi rLo slabs = true)
    {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ_lo : (rLo : ℝ) ≤ |ρ|) (hρ_hi : |ρ| ≤ (rHi : ℝ)) :
    MflConj39.Conj39At n ρ := by
  have hband : B.rhoLoR < B.rhoHiR := by
    have hR : (B.rhoLoQ : ℝ) < (B.rhoHiQ : ℝ) := by exact_mod_cast hbds.2.2.2
    unfold MidRhoBasis.rhoLoQ MidRhoBasis.rhoHiQ at hR
    unfold MidRhoBasis.rhoLoR MidRhoBasis.rhoHiR
    push_cast at hR; exact hR
  have hrLo_pos : (0 : ℝ) < (rLo : ℝ) := by exact_mod_cast hbds.1
  have hrHi_lt1 : (rHi : ℝ) < 1 := by exact_mod_cast hbds.2.2.1
  have hρ_abs_pos : 0 < |ρ| := lt_of_lt_of_le hrLo_pos hρ_lo
  have hρ_abs_lt1 : |ρ| < 1 := lt_of_le_of_lt hρ_hi hrHi_lt1
  have hρ_mem : (fastRatInterval rLo rHi).mem |ρ| := fastRatInterval_mem hρ_lo hρ_hi
  have hρ_abs_abs : |(|ρ|)| ≤ 1 := by rw [abs_abs]; exact hρ_abs_lt1.le
  obtain ⟨s, _, hs_ok, hs_lo, hs_hi⟩ := spliceSlabsChain_sound B δ rHi slabs rLo hsplice hρ_lo hρ_hi
  obtain ⟨hd_pos, hd_half, hq_ge, hUδ, hl, hr⟩ := spliceSlab_sound B δ s hband hq hs_ok hs_lo hs_hi
  have hrect : RectDualCoveredAbove B rLo rHi δ 0 1 0 1 :=
    fastStitchTreeSplice_sound shards 0 1 0 1 stitch hstitch
  refine conj39At_of_purePower_splice hρ_abs_pos hρ_abs_lt1 hd_pos hd_half hq_ge hUδ
    (evalUBasis_one B |ρ|).le (evalUBasis_half B |ρ|) hl hr
    (fun c hc0 hc1 hhalf => eval1DCombined_sound B (fastRatInterval rLo rHi)
      cCut1D tree1D_1 tree1D_2 heval1d hρ_mem hρ_abs_abs hc0 hc1 hhalf)
    ?_ ?_ hn
  · intro c₀ c₁ hc0 hcc hc1 hne hmid
    exact hrect hρ_lo hρ_hi (by norm_num; exact hc0) (by norm_num; exact le_trans hcc.le hc1)
      (by norm_num; exact le_trans hc0 hcc.le) (by norm_num; exact hc1)
      hc0 hcc hc1 hne (Or.inl hmid) false (by simp)
  · intro c₀ hc0 hc_half
    exact hrect hρ_lo hρ_hi (by norm_num; exact hc0.le) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      hc0.le (by linarith) (by linarith) (fun ⟨h1, _⟩ => by linarith)
      (Or.inr (by ring)) true (fun _ => ⟨rfl, hc0, hc_half⟩)

end ShardStitching

/-! ### 6. Collar & Small-Origin `RectDualCovered` Wrappers -/

section CollarWrappers

private lemma strict_of_ns {c₀a c₀b c₁a c₁b : ℚ} {c₀ c₁ : ℝ} {strict needStrict : Bool}
    (hns_ok : (!fastNeedStrictAt c₀a c₀b c₁a c₁b || strict) = true)
    (hc0a : (c₀a : ℝ) ≤ c₀) (hc0b : c₀ ≤ (c₀b : ℝ))
    (hc1a : (c₁a : ℝ) ≤ c₁) (hc1b : c₁ ≤ (c₁b : ℝ))
    (hns : needStrict = true → c₁ = 1 - c₀ ∧ 0 < c₀ ∧ c₀ < 1 / 2) :
    (!needStrict || strict) = true := by
  cases needStrict
  · simp
  · obtain ⟨hc1_eq, hc0_pos, hc0_half⟩ := hns rfl
    have hR := fastNeedStrictAt_of_antiDiag hc0a hc0b (hc1_eq ▸ hc1a) (hc1_eq ▸ hc1b) hc0_pos hc0_half
    have hR3 : ((c₀a : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by push_cast; exact hR.2.2
    have hns_true : fastNeedStrictAt c₀a c₀b c₁a c₁b = true :=
      decide_eq_true ⟨by exact_mod_cast hR.1, by exact_mod_cast hR.2.1, by exact_mod_cast hR3⟩
    simpa [hns_true] using hns_ok

private lemma intervalContainsQ_mem' {outer : RatInterval} {lo hi : ℚ} {x : ℝ}
    (hden0 : outer.loD ≠ 0) (hden1 : outer.hiD ≠ 0)
    (hlo_q : (outer.loN : ℚ) / (outer.loD : ℚ) ≤ lo)
    (hhi_q : hi ≤ (outer.hiN : ℚ) / (outer.hiD : ℚ))
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    outer.mem x := by
  have _ := hden0; have _ := hden1
  have h1 : (((outer.loN : ℚ) / (outer.loD : ℚ) : ℚ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo_q
  have h2 : (hi : ℝ) ≤ (((outer.hiN : ℚ) / (outer.hiD : ℚ) : ℚ) : ℝ) := by exact_mod_cast hhi_q
  push_cast at h1 h2
  exact ⟨le_trans h1 hlo, le_trans hhi h2⟩

/-- Wrap `dualCertBox_4corner_sound` as a `RectDualCovered` shard. -/
theorem rectDualCovered_of_box4Corner
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (c₀Box c₁Box : RatInterval) (dv : DualVec7) (strict : Bool)
    (hrLo_nn : 0 ≤ (rLo : ℝ)) (hrHi_le1 : (rHi : ℝ) ≤ 1)
    (hband : B.rhoLoR < B.rhoHiR)
    (hconc : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hc0_fit : c₀Box.loD ≠ 0 ∧ c₀Box.hiD ≠ 0 ∧
      (c₀Box.loN : ℚ) / (c₀Box.loD : ℚ) ≤ c₀a ∧ c₀b ≤ (c₀Box.hiN : ℚ) / (c₀Box.hiD : ℚ))
    (hc1_fit : c₁Box.loD ≠ 0 ∧ c₁Box.hiD ≠ 0 ∧
      (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ c₁a ∧ c₁b ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ))
    (hns_ok : (!fastNeedStrictAt c₀a c₀b c₁a c₁b || strict) = true)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (rHi : ℝ) → dualEval dv u v ≤ bellmanK ρ u v)
    (hok : dualCertBox_4corner_ok B (fastRatInterval rLo rHi) c₀Box c₁Box dv strict = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b _ _ _ _ needStrict hns
  have hρ_mem := fastRatInterval_mem hrlo hrhi
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcert := dualCertBox_4corner_sound B (fastRatInterval rLo rHi) c₀Box c₁Box dv strict
    hconc hq hband hρ_mem hρ_abs
    (intervalContainsQ_mem' hc0_fit.1 hc0_fit.2.1 hc0_fit.2.2.1 hc0_fit.2.2.2 hc0a hc0b)
    (intervalContainsQ_mem' hc1_fit.1 hc1_fit.2.1 hc1_fit.2.2.1 hc1_fit.2.2.2 hc1a hc1b)
    (fun u v hu0 huv hv1 => hfeas u v hu0 huv hv1 ρ (le_trans hrLo_nn hrlo) hrhi)
    hok
  exact bellmanDualCert_of_bool hcert needStrict (strict_of_ns hns_ok hc0a hc0b hc1a hc1b hns)

/-- Wrap `bellmanDualCert_of_dualBox` as a `RectDualCovered` shard. -/
theorem rectDualCovered_of_dualBox
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (c₀Box c₁Box : RatInterval) (dv : DualVec7) (strict : Bool)
    (hrLo_nn : 0 ≤ (rLo : ℝ)) (hrHi_le1 : (rHi : ℝ) ≤ 1)
    (hband : B.rhoLoR < B.rhoHiR)
    (hc0_fit : c₀Box.loD ≠ 0 ∧ c₀Box.hiD ≠ 0 ∧
      (c₀Box.loN : ℚ) / (c₀Box.loD : ℚ) ≤ c₀a ∧ c₀b ≤ (c₀Box.hiN : ℚ) / (c₀Box.hiD : ℚ))
    (hc1_fit : c₁Box.loD ≠ 0 ∧ c₁Box.hiD ≠ 0 ∧
      (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ c₁a ∧ c₁b ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ))
    (hns_ok : (!fastNeedStrictAt c₀a c₀b c₁a c₁b || strict) = true)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (rHi : ℝ) → dualEval dv u v ≤ bellmanK ρ u v)
    (hok : dualCertBox_ok B (fastRatInterval rLo rHi) c₀Box c₁Box dv strict = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc hc1 _ needStrict hns
  have hρ_mem := fastRatInterval_mem hrlo hrhi
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcert := bellmanDualCert_of_dualBox B (fastRatInterval rLo rHi) c₀Box c₁Box dv strict
    hband hρ_mem hρ_abs
    (intervalContainsQ_mem' hc0_fit.1 hc0_fit.2.1 hc0_fit.2.2.1 hc0_fit.2.2.2 hc0a hc0b)
    (intervalContainsQ_mem' hc1_fit.1 hc1_fit.2.1 hc1_fit.2.2.1 hc1_fit.2.2.2 hc1a hc1b)
    hc0 (le_trans hcc.le hc1) (le_trans hc0 hcc.le) hc1
    (fun u v hu0 huv hv1 => hfeas u v hu0 huv hv1 ρ (le_trans hrLo_nn hrlo) hrhi)
    hok
  exact bellmanDualCert_of_bool hcert needStrict (strict_of_ns hns_ok hc0a hc0b hc1a hc1b hns)

/-- Wrap `dualCertMDBox_4corner_sound` as a `RectDualCovered` shard. -/
theorem rectDualCovered_of_mdBox
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (mBox dBox : RatInterval) (dv : DualVec7) (strict : Bool)
    (hrLo_nn : 0 ≤ (rLo : ℝ)) (hrHi_le1 : (rHi : ℝ) ≤ 1)
    (hband : B.rhoLoR < B.rhoHiR)
    (hconc : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hm_fit : mBox.loD ≠ 0 ∧ mBox.hiD ≠ 0 ∧
      (mBox.loN : ℚ) / (mBox.loD : ℚ) ≤ (c₀a + c₁a) / 2 ∧
      (c₀b + c₁b) / 2 ≤ (mBox.hiN : ℚ) / (mBox.hiD : ℚ))
    (hd_fit : dBox.loD ≠ 0 ∧ dBox.hiD ≠ 0 ∧
      (dBox.loN : ℚ) / (dBox.loD : ℚ) ≤ (c₁a - c₀b) / 2 ∧
      (c₁b - c₀a) / 2 ≤ (dBox.hiN : ℚ) / (dBox.hiD : ℚ))
    (hns_ok : (!fastNeedStrictAt c₀a c₀b c₁a c₁b || strict) = true)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (rHi : ℝ) → dualEval dv u v ≤ bellmanK ρ u v)
    (hok : dualCertMDBox_4corner_ok B (fastRatInterval rLo rHi) mBox dBox dv strict = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b _ _ _ _ needStrict hns
  have hρ_mem := fastRatInterval_mem hrlo hrhi
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  set m : ℝ := (c₀ + c₁) / 2
  set d : ℝ := (c₁ - c₀) / 2
  have hm_lo : (((c₀a + c₁a) / 2 : ℚ) : ℝ) ≤ m := by push_cast; dsimp [m]; linarith
  have hm_hi : m ≤ (((c₀b + c₁b) / 2 : ℚ) : ℝ) := by push_cast; dsimp [m]; linarith
  have hd_lo : (((c₁a - c₀b) / 2 : ℚ) : ℝ) ≤ d := by push_cast; dsimp [d]; linarith
  have hd_hi : d ≤ (((c₁b - c₀a) / 2 : ℚ) : ℝ) := by push_cast; dsimp [d]; linarith
  have hcert := dualCertMDBox_4corner_sound B (fastRatInterval rLo rHi) mBox dBox dv strict
    hconc hq hband hρ_mem hρ_abs
    (intervalContainsQ_mem' hm_fit.1 hm_fit.2.1 hm_fit.2.2.1 hm_fit.2.2.2 hm_lo hm_hi)
    (intervalContainsQ_mem' hd_fit.1 hd_fit.2.1 hd_fit.2.2.1 hd_fit.2.2.2 hd_lo hd_hi)
    (fun u v hu0 huv hv1 => hfeas u v hu0 huv hv1 ρ (le_trans hrLo_nn hrlo) hrhi)
    hok
  have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
  have hm_add : m + d = c₁ := by dsimp [m, d]; ring
  rw [hm_sub, hm_add] at hcert
  exact bellmanDualCert_of_bool hcert needStrict (strict_of_ns hns_ok hc0a hc0b hc1a hc1b hns)

/-- Wrap `diagCollar_sound` as a `RectDualCovered` shard. -/
theorem rectDualCovered_of_diagCollar
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (cBox : RatInterval) (u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool)
    (hrLo_nn : 0 ≤ (rLo : ℝ)) (hband : B.rhoLoR < B.rhoHiR)
    (hc_fit : cBox.loD ≠ 0 ∧ cBox.hiD ≠ 0 ∧
      (cBox.loN : ℚ) / (cBox.loD : ℚ) ≤ c₀a ∧ c₁b ≤ (cBox.hiN : ℚ) / (cBox.hiD : ℚ))
    (hns_ok : (!fastNeedStrictAt c₀a c₀b c₁a c₁b || strict) = true)
    (hok : diagCollar_ok B (fastRatInterval rLo rHi) cBox rHi u2Lo u2Hi u1Lo u1Hi strict = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b _ hcc _ _ needStrict hns
  have hc₀_mem := intervalContainsQ_mem' hc_fit.1 hc_fit.2.1 hc_fit.2.2.1 hc_fit.2.2.2
    hc0a (le_trans hcc.le hc1b)
  have hc₁_mem := intervalContainsQ_mem' hc_fit.1 hc_fit.2.1 hc_fit.2.2.1 hc_fit.2.2.2
    (le_trans hc0a hcc.le) hc1b
  have hcert := diagCollar_sound B (fastRatInterval rLo rHi) cBox rHi u2Lo u2Hi u1Lo u1Hi strict
    hok hband (fastRatInterval_mem hrlo hrhi) (le_trans hrLo_nn hrlo) hrhi hc₀_mem hc₁_mem hcc
  exact bellmanDualCert_of_bool hcert needStrict (strict_of_ns hns_ok hc0a hc0b hc1a hc1b hns)

/-- Wrap `rToOneCollar_sound` as a `RectDualCovered` shard. -/
theorem rectDualCovered_of_rToOneCollar
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (cBox : RatInterval) (rMin cMin u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool)
    (hrLo_nn : 0 ≤ (rLo : ℝ)) (hband : B.rhoLoR < B.rhoHiR)
    (hbds : 0 < rMin ∧ 0 < cMin ∧ cMin ≤ c₁a ∧ rMin * c₁b ≤ c₀a)
    (hc_fit : cBox.loD ≠ 0 ∧ cBox.hiD ≠ 0 ∧
      (cBox.loN : ℚ) / (cBox.loD : ℚ) ≤ rMin * cMin ∧ 1 ≤ (cBox.hiN : ℚ) / (cBox.hiD : ℚ))
    (hns_ok : (!fastNeedStrictAt c₀a c₀b c₁a c₁b || strict) = true)
    (hok : diagCollar_ok B (fastRatInterval rLo rHi) cBox rHi u2Lo u2Hi u1Lo u1Hi strict = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b _ hcc hc1 _ needStrict hns
  have hrMin_pos : (0 : ℝ) < (rMin : ℝ) := by exact_mod_cast hbds.1
  have hcMin_pos : (0 : ℝ) < (cMin : ℝ) := by exact_mod_cast hbds.2.1
  have hcMin_le : (cMin : ℝ) ≤ c₁ := le_trans (by exact_mod_cast hbds.2.2.1) hc1a
  have hrMin_le_c0 : (rMin : ℝ) * c₁ ≤ c₀ := by
    have h1 : (rMin : ℝ) * c₁ ≤ (rMin : ℝ) * (c₁b : ℝ) := mul_le_mul_of_nonneg_left hc1b hrMin_pos.le
    have h2 : ((rMin * c₁b : ℚ) : ℝ) ≤ (c₀a : ℝ) := by exact_mod_cast hbds.2.2.2
    push_cast at h2; linarith
  have hcert := rToOneCollar_sound B (fastRatInterval rLo rHi) cBox rMin cMin rHi u2Lo u2Hi u1Lo u1Hi strict
    hbds.1 hbds.2.1 hc_fit.2.2.1 hc_fit.2.2.2 hok hband (fastRatInterval_mem hrlo hrhi)
    (le_trans hrLo_nn hrlo) hrhi hcMin_le hc1 hrMin_le_c0 hcc
  exact bellmanDualCert_of_bool hcert needStrict (strict_of_ns hns_ok hc0a hc0b hc1a hc1b hns)

/-- Wrap `diagQuadCollar_sound` as a `RectDualCovered` shard. -/
theorem rectDualCovered_of_diagQuadCollar
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (mBox : RatInterval) (dMax : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tree : SplitTree2DFast)
    (u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool)
    (hrLo_nn : 0 ≤ (rLo : ℝ)) (hband : B.rhoLoR < B.rhoHiR)
    (hm_fit : mBox.loD ≠ 0 ∧ mBox.hiD ≠ 0 ∧
      (mBox.loN : ℚ) / (mBox.loD : ℚ) ≤ (c₀a + c₁a) / 2 ∧
      (c₀b + c₁b) / 2 ≤ (mBox.hiN : ℚ) / (mBox.hiD : ℚ))
    (hd_fit : (c₁b - c₀a) / 2 ≤ dMax)
    (hns_ok : (!fastNeedStrictAt c₀a c₀b c₁a c₁b || strict) = true)
    (hok : diagQuadCollar_ok B (fastRatInterval rLo rHi) mBox dMax rHi dv₀ dv₁ dv₂ tree u2Lo u2Hi u1Lo u1Hi strict = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b _ hcc _ _ needStrict hns
  set m : ℝ := (c₀ + c₁) / 2
  set d : ℝ := (c₁ - c₀) / 2
  have hm_lo : (((c₀a + c₁a) / 2 : ℚ) : ℝ) ≤ m := by push_cast; dsimp [m]; linarith
  have hm_hi : m ≤ (((c₀b + c₁b) / 2 : ℚ) : ℝ) := by push_cast; dsimp [m]; linarith
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd_le : d ≤ (dMax : ℝ) := by
    have h1 : d ≤ (((c₁b - c₀a) / 2 : ℚ) : ℝ) := by push_cast; dsimp [d]; linarith
    have h2 : (((c₁b - c₀a) / 2 : ℚ) : ℝ) ≤ (dMax : ℝ) := by exact_mod_cast hd_fit
    exact le_trans h1 h2
  have hcert := diagQuadCollar_sound B (fastRatInterval rLo rHi) mBox dMax rHi dv₀ dv₁ dv₂ tree
    u2Lo u2Hi u1Lo u1Hi strict hok hband (fastRatInterval_mem hrlo hrhi)
    (le_trans hrLo_nn hrlo) hrhi
    (intervalContainsQ_mem' hm_fit.1 hm_fit.2.1 hm_fit.2.2.1 hm_fit.2.2.2 hm_lo hm_hi)
    hd0 hd_le
  have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
  have hm_add : m + d = c₁ := by dsimp [m, d]; ring
  rw [hm_sub, hm_add] at hcert
  exact bellmanDualCert_of_bool hcert needStrict (strict_of_ns hns_ok hc0a hc0b hc1a hc1b hns)

/-- Wrap `diagQuadCollarSymm_sound` as a `RectDualCovered` shard. -/
theorem rectDualCovered_of_diagQuadCollarSymm
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (mBox : RatInterval) (dMax : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tree : SplitTree2DFast)
    (nCSplit nMSplit : Nat) (strict : Bool)
    (hrLo_nn : 0 ≤ (rLo : ℝ)) (hband : B.rhoLoR < B.rhoHiR)
    (hm_fit : mBox.loD ≠ 0 ∧ mBox.hiD ≠ 0 ∧
      (mBox.loN : ℚ) / (mBox.loD : ℚ) ≤ (c₀a + c₁a) / 2 ∧
      (c₀b + c₁b) / 2 ≤ (mBox.hiN : ℚ) / (mBox.hiD : ℚ))
    (hd_fit : (c₁b - c₀a) / 2 ≤ dMax)
    (hns_ok : (!fastNeedStrictAt c₀a c₀b c₁a c₁b || strict) = true)
    (hok : diagQuadCollarSymm_ok B (fastRatInterval rLo rHi) mBox dMax rHi dv₀ dv₁ dv₂ tree nCSplit nMSplit strict = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b _ hcc _ _ needStrict hns
  set m : ℝ := (c₀ + c₁) / 2
  set d : ℝ := (c₁ - c₀) / 2
  have hm_lo : (((c₀a + c₁a) / 2 : ℚ) : ℝ) ≤ m := by push_cast; dsimp [m]; linarith
  have hm_hi : m ≤ (((c₀b + c₁b) / 2 : ℚ) : ℝ) := by push_cast; dsimp [m]; linarith
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd_le : d ≤ (dMax : ℝ) := by
    have h1 : d ≤ (((c₁b - c₀a) / 2 : ℚ) : ℝ) := by push_cast; dsimp [d]; linarith
    have h2 : (((c₁b - c₀a) / 2 : ℚ) : ℝ) ≤ (dMax : ℝ) := by exact_mod_cast hd_fit
    exact le_trans h1 h2
  have hcert := diagQuadCollarSymm_sound B (fastRatInterval rLo rHi) mBox dMax rHi dv₀ dv₁ dv₂ tree
    nCSplit nMSplit strict hok hband (fastRatInterval_mem hrlo hrhi)
    (le_trans hrLo_nn hrlo) hrhi
    (intervalContainsQ_mem' hm_fit.1 hm_fit.2.1 hm_fit.2.2.1 hm_fit.2.2.2 hm_lo hm_hi)
    hd0 hd_le
  have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
  have hm_add : m + d = c₁ := by dsimp [m, d]; ring
  rw [hm_sub, hm_add] at hcert
  exact bellmanDualCert_of_bool hcert needStrict (strict_of_ns hns_ok hc0a hc0b hc1a hc1b hns)

/-- Wrap `diagQuadCornerCollar_sound` as a `RectDualCovered` shard. -/
theorem rectDualCovered_of_diagQuadCornerCollar
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (cBox : RatInterval) (dMax : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tree : SplitTree2DFast)
    (u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool)
    (hrLo_nn : 0 ≤ (rLo : ℝ)) (hband : B.rhoLoR < B.rhoHiR)
    (hc_fit : cBox.loD ≠ 0 ∧ cBox.hiD ≠ 0 ∧
      (cBox.loN : ℚ) / (cBox.loD : ℚ) ≤ c₀a ∧ c₁b ≤ (cBox.hiN : ℚ) / (cBox.hiD : ℚ))
    (hns_ok : (!fastNeedStrictAt c₀a c₀b c₁a c₁b || strict) = true)
    (hok : diagQuadCornerCollar_ok B (fastRatInterval rLo rHi) cBox dMax rHi dv₀ dv₁ dv₂ tree u2Lo u2Hi u1Lo u1Hi strict = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b _ hcc _ _ needStrict hns
  have hc₀_mem := intervalContainsQ_mem' hc_fit.1 hc_fit.2.1 hc_fit.2.2.1 hc_fit.2.2.2
    hc0a (le_trans hcc.le hc1b)
  have hc₁_mem := intervalContainsQ_mem' hc_fit.1 hc_fit.2.1 hc_fit.2.2.1 hc_fit.2.2.2
    (le_trans hc0a hcc.le) hc1b
  have hcert := diagQuadCornerCollar_sound B (fastRatInterval rLo rHi) cBox dMax rHi dv₀ dv₁ dv₂ tree
    u2Lo u2Hi u1Lo u1Hi strict hok hband (fastRatInterval_mem hrlo hrhi)
    (le_trans hrLo_nn hrlo) hrhi hc₀_mem hc₁_mem hcc
  exact bellmanDualCert_of_bool hcert needStrict (strict_of_ns hns_ok hc0a hc0b hc1a hc1b hns)

/-- Wrap `diagQuadCornerCollarShared_sound` as a `RectDualCovered` shard
    (shared-correlation `U'(1)` lower bound + `U'' ≤ 0` monotonicity on `[cLo, 1]`). -/
theorem rectDualCovered_of_diagQuadCornerCollarShared
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (cBox : RatInterval) (dMax : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tree : SplitTree2DFast)
    (u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool)
    (hrLo_nn : 0 ≤ (rLo : ℝ)) (hband : B.rhoLoR < B.rhoHiR)
    (hc_fit : cBox.loD ≠ 0 ∧ cBox.hiD ≠ 0 ∧
      (cBox.loN : ℚ) / (cBox.loD : ℚ) ≤ c₀a ∧ c₁b ≤ (cBox.hiN : ℚ) / (cBox.hiD : ℚ))
    (hns_ok : (!fastNeedStrictAt c₀a c₀b c₁a c₁b || strict) = true)
    (hok : diagQuadCornerCollarShared_ok B (fastRatInterval rLo rHi) cBox dMax rHi dv₀ dv₁ dv₂ tree u2Lo u2Hi u1Lo u1Hi strict = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b _ hcc _ _ needStrict hns
  have hc₀_mem := intervalContainsQ_mem' hc_fit.1 hc_fit.2.1 hc_fit.2.2.1 hc_fit.2.2.2
    hc0a (le_trans hcc.le hc1b)
  have hc₁_mem := intervalContainsQ_mem' hc_fit.1 hc_fit.2.1 hc_fit.2.2.1 hc_fit.2.2.2
    (le_trans hc0a hcc.le) hc1b
  have hcert := diagQuadCornerCollarShared_sound B (fastRatInterval rLo rHi) cBox dMax rHi dv₀ dv₁ dv₂ tree
    u2Lo u2Hi u1Lo u1Hi strict hok hband (fastRatInterval_mem hrlo hrhi)
    (le_trans hrLo_nn hrlo) hrhi hc₀_mem hc₁_mem hcc
  exact bellmanDualCert_of_bool hcert needStrict (strict_of_ns hns_ok hc0a hc0b hc1a hc1b hns)

/-- Wrap `smallCPDivC_collar_sound` as a `RectDualCovered` shard. -/
theorem rectDualCovered_of_smallCPDivC
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (c₁Box : RatInterval) (δ₀ pMin u1Hi : ℚ) (dv : DualVec7) (strict : Bool)
    (hrLo_nn : 0 ≤ (rLo : ℝ)) (hrHi_le1 : (rHi : ℝ) ≤ 1)
    (hband : B.rhoLoR < B.rhoHiR)
    (hconc : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hc0_fit : c₀b ≤ δ₀)
    (hc1_fit : c₁Box.loD ≠ 0 ∧ c₁Box.hiD ≠ 0 ∧
      (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ c₁a ∧ c₁b ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ))
    (hns_ok : (!fastNeedStrictAt c₀a c₀b c₁a c₁b || strict) = true)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (rHi : ℝ) → dualEval dv u v ≤ bellmanK ρ u v)
    (hok : smallCPDivC_collar_ok B (fastRatInterval rLo rHi) c₁Box δ₀ pMin u1Hi dv strict = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 _ _ _ needStrict hns
  have hρ_mem := fastRatInterval_mem hrlo hrhi
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcert := smallCPDivC_collar_sound B (fastRatInterval rLo rHi) c₁Box δ₀ pMin u1Hi dv strict
    hconc hq hok hband hρ_mem hρ_abs hc0 (le_trans hc0b (by exact_mod_cast hc0_fit))
    (intervalContainsQ_mem' hc1_fit.1 hc1_fit.2.1 hc1_fit.2.2.1 hc1_fit.2.2.2 hc1a hc1b)
    (fun u v hu0 huv hv1 => hfeas u v hu0 huv hv1 ρ (le_trans hrLo_nn hrlo) hrhi)
  exact bellmanDualCert_of_bool hcert needStrict (strict_of_ns hns_ok hc0a hc0b hc1a hc1b hns)

/-- Wrap `antiCornerFTC_sound` as a `RectDualCovered` shard. -/
theorem rectDualCovered_of_antiCorner
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ) (ac : AntiCornerSpec)
    (hrLo_nn : 0 ≤ (rLo : ℝ)) (hrHi_le1 : (rHi : ℝ) ≤ 1)
    (hband : B.rhoLoR < B.rhoHiR)
    (hconc : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hbds : c₀b ≤ ac.δ₀ ∧ 1 - ac.δ₁ ≤ c₁a)
    (hfeas : ∀ ρ : ℝ, (fastRatInterval rLo rHi).mem ρ →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        dualEvalR
          { b := hRho ρ - (ac.a₁ : ℝ), a0 := ac.a₀, a1 := ac.a₁,
            e0A := 0, e0B := ac.e₀B, e1A := ac.e₁A, e1B := 0 } u v ≤ bellmanK ρ u v)
    (hok : antiCornerFTC_ok B (fastRatInterval rLo rHi) ac.δ₀ ac.δ₁ ac.a₀ ac.a₁ ac.e₀B ac.e₁A
      ac.uHalfLo ac.uHalfHi ac.u1mδ0Hi ac.u1mδ1Hi = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 _ hc1 hne needStrict _
  have hρ_mem := fastRatInterval_mem hrlo hrhi
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc0_hi : c₀ ≤ (ac.δ₀ : ℝ) := le_trans hc0b (by exact_mod_cast hbds.1)
  have hc1_lo : 1 - (ac.δ₁ : ℝ) ≤ c₁ := by
    have h' : ((1 - ac.δ₁ : ℚ) : ℝ) ≤ (c₁a : ℝ) := by exact_mod_cast hbds.2
    push_cast at h'; linarith
  have hcert := antiCornerFTC_sound B (fastRatInterval rLo rHi)
    ac.δ₀ ac.δ₁ ac.a₀ ac.a₁ ac.e₀B ac.e₁A ac.uHalfLo ac.uHalfHi ac.u1mδ0Hi ac.u1mδ1Hi
    hconc hq hok hband hρ_mem hρ_abs hc0 hc0_hi hc1_lo hc1 hne (hfeas ρ hρ_mem)
  cases needStrict
  · exact bellmanDualCert_weaken hcert
  · exact hcert

/-- Wrap `smallOriginPolar_sound` as a `RectDualCovered` shard (`c₁ < 1/2` polar sector slice). -/
theorem rectDualCovered_of_smallOriginPolar
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (rRatioBox c₁Box : RatInterval) (pRef : Nat × Nat) (u1Hi : ℚ) (dv : DualVec7) (strict : Bool)
    (hrLo_nn : 0 ≤ (rLo : ℝ)) (hrHi_le1 : (rHi : ℝ) ≤ 1)
    (hband : B.rhoLoR < B.rhoHiR)
    (hconc : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hc1_lt_half : c₁b < 1 / 2)
    (hc1_fit : c₁Box.loD ≠ 0 ∧ c₁Box.hiD ≠ 0 ∧
      (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ c₁a ∧ c₁b ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ))
    (hrRatio_fit : rRatioBox.loD ≠ 0 ∧ rRatioBox.hiD ≠ 0 ∧
      ((rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ)) * c₁b ≤ c₀a ∧
      c₀b ≤ ((rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ)) * c₁a)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (rHi : ℝ) → dualEval dv u v ≤ bellmanK ρ u v)
    (hok : smallOriginPolar_ok B (fastRatInterval rLo rHi) rRatioBox c₁Box pRef u1Hi dv strict = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc _ _ needStrict hns
  have hc1_lt : c₁ < 1 / 2 := by
    have h : (c₁b : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hc1_lt_half
    push_cast at h; linarith
  cases needStrict
  · have hρ_mem := fastRatInterval_mem hrlo hrhi
    have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hc1_pos : 0 < c₁ := lt_of_le_of_lt hc0 hcc
    have ⟨hrl_q, hrh_q⟩ :
        0 ≤ (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) ∧
        (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) ≤ (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) := by
      have hok' := hok
      unfold smallOriginPolar_ok at hok'
      cases hpow : B.powers with
      | nil => simp [hpow] at hok'
      | cons p0 prest =>
        simp only [hpow] at hok'
        by_cases h1 : (0 ≤ (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) ∧
            (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) ≤ (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) ∧
            (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) < 1 ∧
            0 ≤ (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ∧
            (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) ∧
            0 < (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) ∧
            (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) < 1)
        · exact ⟨h1.1, h1.2.1⟩
        · exfalso
          have hf : decide (0 ≤ (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) ∧
              (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) ≤ (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) ∧
              (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) < 1 ∧
              0 ≤ (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ∧
              (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) ∧
              0 < (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) ∧
              (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) < 1) = false := decide_eq_false h1
          simp [hf] at hok'
    have hrl_nn : 0 ≤ (rRatioBox.loN : ℝ) / (rRatioBox.loD : ℝ) := by
      have h : ((0 : ℚ) : ℝ) ≤ (((rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hrl_q
      push_cast at h; exact h
    have hrh_nn : 0 ≤ (rRatioBox.hiN : ℝ) / (rRatioBox.hiD : ℝ) := by
      have h : ((0 : ℚ) : ℝ) ≤ (((rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast le_trans hrl_q hrh_q
      push_cast at h; exact h
    have hrl_le : (((rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) : ℚ) : ℝ) * c₁ ≤ c₀ := by
      push_cast
      have h1 : ((rRatioBox.loN : ℝ) / (rRatioBox.loD : ℝ)) * c₁ ≤
          ((rRatioBox.loN : ℝ) / (rRatioBox.loD : ℝ)) * (c₁b : ℝ) :=
        mul_le_mul_of_nonneg_left hc1b hrl_nn
      have h2 : ((((rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ)) * c₁b : ℚ) : ℝ) ≤ (c₀a : ℝ) := by
        exact_mod_cast hrRatio_fit.2.2.1
      push_cast at h2; linarith
    have hrh_le : c₀ ≤ (((rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) : ℚ) : ℝ) * c₁ := by
      push_cast
      have h1 : ((rRatioBox.hiN : ℝ) / (rRatioBox.hiD : ℝ)) * (c₁a : ℝ) ≤
          ((rRatioBox.hiN : ℝ) / (rRatioBox.hiD : ℝ)) * c₁ :=
        mul_le_mul_of_nonneg_left hc1a hrh_nn
      have h2 : (c₀b : ℝ) ≤ ((((rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ)) * c₁a : ℚ) : ℝ) := by
        exact_mod_cast hrRatio_fit.2.2.2
      push_cast at h2; linarith
    have hcert := smallOriginPolar_sound B (fastRatInterval rLo rHi) rRatioBox c₁Box pRef u1Hi dv strict
      hconc hq hok hband hρ_mem hρ_abs
      (intervalContainsQ_mem' hc1_fit.1 hc1_fit.2.1 hc1_fit.2.2.1 hc1_fit.2.2.2 hc1a hc1b)
      hc1_pos hrl_le hrh_le
      (fun u v hu0 huv hv1 => hfeas u v hu0 huv hv1 ρ (le_trans hrLo_nn hrlo) hrhi)
    exact bellmanDualCert_of_bool hcert false (by simp)
  · obtain ⟨hc1_eq, hc0_pos, _⟩ := hns rfl
    exfalso; linarith

/-- Wrap `smallOriginRToOneSub_sound` as a `RectDualCovered` shard (`c₁ < 1/2` near-diagonal small-origin slice). -/
theorem rectDualCovered_of_smallOriginRToOneSub
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (c₁Box : RatInterval) (rCut A cDelta uppSc upSc uScMax : ℚ) (strict : Bool) (nRSplit : Nat := 32)
    (hrLo_nn : 0 ≤ (rLo : ℝ))
    (hband : B.rhoLoR < B.rhoHiR)
    (hconc : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hc1_lt_half : c₁b < 1 / 2)
    (hrCut_nn : 0 ≤ rCut)
    (hc1_fit : c₁Box.loD ≠ 0 ∧ c₁Box.hiD ≠ 0 ∧
      (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ c₁a ∧ c₁b ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ))
    (hrCut_fit : rCut * c₁b ≤ c₀a)
    (hok : smallOriginRToOneSub_ok B (fastRatInterval rLo rHi) c₁Box rCut rHi A cDelta uppSc upSc uScMax strict nRSplit = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc _ _ needStrict hns
  have hc1_lt : c₁ < 1 / 2 := by
    have h : (c₁b : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hc1_lt_half
    push_cast at h; linarith
  cases needStrict
  · have hc1_pos : 0 < c₁ := lt_of_le_of_lt hc0 hcc
    have hrCut_le : (rCut : ℝ) * c₁ ≤ c₀ := by
      have h1 : (rCut : ℝ) * c₁ ≤ (rCut : ℝ) * (c₁b : ℝ) :=
        mul_le_mul_of_nonneg_left hc1b (by exact_mod_cast hrCut_nn)
      have h2 : ((rCut * c₁b : ℚ) : ℝ) ≤ (c₀a : ℝ) := by exact_mod_cast hrCut_fit
      push_cast at h2; linarith
    have hcert := smallOriginRToOneSub_sound B (fastRatInterval rLo rHi) c₁Box
      rCut rHi A cDelta uppSc upSc uScMax strict nRSplit
      hconc hq hok hband (fastRatInterval_mem hrlo hrhi) (le_trans hrLo_nn hrlo) hrhi
      (intervalContainsQ_mem' hc1_fit.1 hc1_fit.2.1 hc1_fit.2.2.1 hc1_fit.2.2.2 hc1a hc1b)
      hc1_pos hrCut_le hcc
    exact bellmanDualCert_of_bool hcert false (by simp)
  · obtain ⟨hc1_eq, hc0_pos, _⟩ := hns rfl
    exfalso; linarith

/-- Wrap `smallOriginPolarMVT_sound` as a `RectDualCovered` shard (`c₁ < 1/2` polar sector slice). -/
theorem rectDualCovered_of_smallOriginPolarMVT
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (rRatioBox c₁Box : RatInterval) (pRef : Nat × Nat) (u1Hi : ℚ) (dv : DualVec7)
    (strict : Bool) (nRSplit : Nat := 32)
    (hrLo_nn : 0 ≤ (rLo : ℝ)) (hrHi_le1 : (rHi : ℝ) ≤ 1)
    (hband : B.rhoLoR < B.rhoHiR)
    (hconc : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hc1_lt_half : c₁b < 1 / 2)
    (hc1_fit : c₁Box.loD ≠ 0 ∧ c₁Box.hiD ≠ 0 ∧
      (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ c₁a ∧ c₁b ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ))
    (hrRatio_fit : rRatioBox.loD ≠ 0 ∧ rRatioBox.hiD ≠ 0 ∧
      ((rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ)) * c₁b ≤ c₀a ∧
      c₀b ≤ ((rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ)) * c₁a)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (rHi : ℝ) → dualEval dv u v ≤ bellmanK ρ u v)
    (hok : smallOriginPolarMVT_ok B (fastRatInterval rLo rHi) rRatioBox c₁Box pRef u1Hi dv strict nRSplit = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc _ _ needStrict hns
  have hc1_lt : c₁ < 1 / 2 := by
    have h : (c₁b : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hc1_lt_half
    push_cast at h; linarith
  cases needStrict
  · have hρ_mem := fastRatInterval_mem hrlo hrhi
    have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hc1_pos : 0 < c₁ := lt_of_le_of_lt hc0 hcc
    have ⟨hrl_q, hrh_q⟩ :
        0 ≤ (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) ∧
        (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) ≤ (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) := by
      have hok' := hok
      unfold smallOriginPolarMVT_ok at hok'
      cases hpow : B.powers with
      | nil => simp [hpow] at hok'
      | cons p0 prest =>
        simp only [hpow] at hok'
        by_cases h1 : (0 ≤ (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) ∧
            (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) ≤ (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) ∧
            (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) < 1 ∧
            0 ≤ (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ∧
            (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) ∧
            0 < (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) ∧
            (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) < 1)
        · exact ⟨h1.1, h1.2.1⟩
        · exfalso
          have hf : decide (0 ≤ (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) ∧
              (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) ≤ (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) ∧
              (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) < 1 ∧
              0 ≤ (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ∧
              (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) ∧
              0 < (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) ∧
              (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) < 1) = false := decide_eq_false h1
          simp [hf] at hok'
    have hrl_nn : 0 ≤ (rRatioBox.loN : ℝ) / (rRatioBox.loD : ℝ) := by
      have h : ((0 : ℚ) : ℝ) ≤ (((rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hrl_q
      push_cast at h; exact h
    have hrh_nn : 0 ≤ (rRatioBox.hiN : ℝ) / (rRatioBox.hiD : ℝ) := by
      have h : ((0 : ℚ) : ℝ) ≤ (((rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast le_trans hrl_q hrh_q
      push_cast at h; exact h
    have hrl_le : (((rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) : ℚ) : ℝ) * c₁ ≤ c₀ := by
      push_cast
      have h1 : ((rRatioBox.loN : ℝ) / (rRatioBox.loD : ℝ)) * c₁ ≤
          ((rRatioBox.loN : ℝ) / (rRatioBox.loD : ℝ)) * (c₁b : ℝ) :=
        mul_le_mul_of_nonneg_left hc1b hrl_nn
      have h2 : ((((rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ)) * c₁b : ℚ) : ℝ) ≤ (c₀a : ℝ) := by
        exact_mod_cast hrRatio_fit.2.2.1
      push_cast at h2; linarith
    have hrh_le : c₀ ≤ (((rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) : ℚ) : ℝ) * c₁ := by
      push_cast
      have h1 : ((rRatioBox.hiN : ℝ) / (rRatioBox.hiD : ℝ)) * (c₁a : ℝ) ≤
          ((rRatioBox.hiN : ℝ) / (rRatioBox.hiD : ℝ)) * c₁ :=
        mul_le_mul_of_nonneg_left hc1a hrh_nn
      have h2 : (c₀b : ℝ) ≤ ((((rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ)) * c₁a : ℚ) : ℝ) := by
        exact_mod_cast hrRatio_fit.2.2.2
      push_cast at h2; linarith
    have hcert := smallOriginPolarMVT_sound B (fastRatInterval rLo rHi) rRatioBox c₁Box pRef u1Hi dv
      strict nRSplit hconc hq hok hband hρ_mem hρ_abs
      (intervalContainsQ_mem' hc1_fit.1 hc1_fit.2.1 hc1_fit.2.2.1 hc1_fit.2.2.2 hc1a hc1b)
      hc1_pos hrl_le hrh_le
      (fun u v hu0 huv hv1 => hfeas u v hu0 huv hv1 ρ (le_trans hrLo_nn hrlo) hrhi)
    exact bellmanDualCert_of_bool hcert false (by simp)
  · obtain ⟨hc1_eq, hc0_pos, _⟩ := hns rfl
    exfalso; linarith

/-- Wrap `smallOriginRToOneSubV2_sound` as a `RectDualCovered` shard
    (`c₁ < 1/2` near-diagonal small-origin slice, per-`rSub_k` bounds & zero-lower monotone power). -/
theorem rectDualCovered_of_smallOriginRToOneSubV2
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (c₁Box : RatInterval) (rCut A cDelta : ℚ) (strict : Bool)
    (nRSplit : Nat := 32) (useSymmTaylor : Bool := false) (nCSplit : Nat := 1)
    (hrLo_nn : 0 ≤ (rLo : ℝ))
    (hband : B.rhoLoR < B.rhoHiR)
    (hconc : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hc1_lt_half : c₁b < 1 / 2)
    (hrCut_nn : 0 ≤ rCut)
    (hc1_fit : c₁Box.loD ≠ 0 ∧ c₁Box.hiD ≠ 0 ∧
      (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ c₁a ∧ c₁b ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ))
    (hrCut_fit : rCut * c₁b ≤ c₀a)
    (hok : smallOriginRToOneSubV2_ok B (fastRatInterval rLo rHi) c₁Box rCut rHi A cDelta
      strict nRSplit useSymmTaylor nCSplit = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi hc0a hc0b hc1a hc1b hc0 hcc _ _ needStrict hns
  have hc1_lt : c₁ < 1 / 2 := by
    have h : (c₁b : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hc1_lt_half
    push_cast at h; linarith
  cases needStrict
  · have hc1_pos : 0 < c₁ := lt_of_le_of_lt hc0 hcc
    have hrCut_le : (rCut : ℝ) * c₁ ≤ c₀ := by
      have h1 : (rCut : ℝ) * c₁ ≤ (rCut : ℝ) * (c₁b : ℝ) :=
        mul_le_mul_of_nonneg_left hc1b (by exact_mod_cast hrCut_nn)
      have h2 : ((rCut * c₁b : ℚ) : ℝ) ≤ (c₀a : ℝ) := by exact_mod_cast hrCut_fit
      push_cast at h2; linarith
    have hcert := smallOriginRToOneSubV2_sound B (fastRatInterval rLo rHi) c₁Box
      rCut rHi A cDelta strict nRSplit useSymmTaylor nCSplit
      hconc hq hok hband (fastRatInterval_mem hrlo hrhi) (le_trans hrLo_nn hrlo) hrhi
      (intervalContainsQ_mem' hc1_fit.1 hc1_fit.2.1 hc1_fit.2.2.1 hc1_fit.2.2.2 hc1a hc1b)
      hc1_pos hrCut_le hcc
    exact bellmanDualCert_of_bool hcert false (by simp)
  · obtain ⟨hc1_eq, hc0_pos, _⟩ := hns rfl
    exfalso; linarith

/-- Wrap `smallOriginRToOneSubSymm_sound` as a `RectDualCovered` shard
    (4th-order Symmetric-Taylor `r → 1` small-origin slice). -/
theorem rectDualCovered_of_smallOriginRToOneSubSymm
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (c₁Box : RatInterval) (rCut A cDelta : ℚ) (strict : Bool)
    (nRSplit : Nat := 32) (nCSplit : Nat := 1)
    (hrLo_nn : 0 ≤ (rLo : ℝ))
    (hband : B.rhoLoR < B.rhoHiR)
    (hconc : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hc1_lt_half : c₁b < 1 / 2)
    (hrCut_nn : 0 ≤ rCut)
    (hc1_fit : c₁Box.loD ≠ 0 ∧ c₁Box.hiD ≠ 0 ∧
      (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ c₁a ∧ c₁b ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ))
    (hrCut_fit : rCut * c₁b ≤ c₀a)
    (hok : smallOriginRToOneSubSymm_ok B (fastRatInterval rLo rHi) c₁Box rCut rHi A cDelta
      strict nRSplit nCSplit = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b :=
  rectDualCovered_of_smallOriginRToOneSubV2 B rLo rHi c₀a c₀b c₁a c₁b
    c₁Box rCut A cDelta strict nRSplit true nCSplit
    hrLo_nn hband hconc hq hc1_lt_half hrCut_nn hc1_fit hrCut_fit hok

/-- Wrap `powerConvexGrid_sound` as a `RectDualCovered` shard
    (origin square `[0, c₁b] × [0, c₁b]` with `c₁b < 1/2` via `U^s` power-convexity). -/
theorem rectDualCovered_of_powerConvexGrid
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (rects : List (RatInterval × RatInterval))
    (hband : B.rhoLoR < B.rhoHiR)
    (hconc : concav512_ok B (fastRatInterval rLo rHi) = true)
    (hc1_lt_half : c₁b < 1 / 2)
    (hok : powerConvexGrid_ok B rLo rHi c₁b rects = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  have hbndsQ : 0 < rLo ∧ rLo < rHi ∧ rHi < 1 ∧ 0 < c₁b ∧ c₁b ≤ 1 := by
    have hok' := hok
    unfold powerConvexGrid_ok at hok'
    have hp1 := (Bool.and_eq_true _ _).mp hok'
    have hp2 := (Bool.and_eq_true _ _).mp hp1.1
    have hbnds := (Bool.and_eq_true _ _).mp hp2.1
    have hbnds1 := (Bool.and_eq_true _ _).mp hbnds.1
    exact of_decide_eq_true hbnds1.1
  have hq : ∀ p ∈ B.powers, 0 < p.1 := by
    have hok' := hok
    unfold powerConvexGrid_ok at hok'
    have hp1 := (Bool.and_eq_true _ _).mp hok'
    have hp2 := (Bool.and_eq_true _ _).mp hp1.1
    have hbnds := (Bool.and_eq_true _ _).mp hp2.1
    exact fun p hp => of_decide_eq_true ((List.all_eq_true.mp hbnds.2) p hp)
  have hrLo_nn : (0 : ℝ) ≤ (rLo : ℝ) := by
    have h : ((0 : ℚ) : ℝ) ≤ (rLo : ℝ) := by exact_mod_cast hbndsQ.1.le
    simpa using h
  have hrHi_le1 : (rHi : ℝ) ≤ 1 := by
    have h : (rHi : ℝ) ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast hbndsQ.2.2.1.le
    simpa using h
  intro ρ c₀ c₁ hrlo hrhi _ _ _ hc1b hc0 hcc _ _ needStrict hns
  have hc1_lt : c₁ < 1 / 2 := by
    have h : (c₁b : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hc1_lt_half
    push_cast at h; linarith only [hc1b, h]
  cases needStrict
  · have hρ_mem := fastRatInterval_mem hrlo hrhi
    have hρ_abs : |ρ| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hrLo_nn, hrlo], le_trans hrhi hrHi_le1⟩
    have hconc_Icc := (concav512_strictConcaveOn_Icc B (fastRatInterval rLo rHi)
      hconc hq hband hρ_mem hρ_abs).concaveOn
    exact powerConvexGrid_sound B rLo rHi c₁b rects hok hrlo hrhi hconc_Icc hc0 hcc hc1b
  · obtain ⟨hc1_eq, _, hc0_lt_half⟩ := hns rfl
    exfalso; linarith only [hc1_lt, hc1_eq, hc0_lt_half]

/-- Wrap `linearCurvatureGrid_sound` as a `RectDualCovered` shard
    (origin square `[0, c₁b] × [0, c₁b]` with `c₁b < 1/2` via linear curvature + midpoint pin). -/
theorem rectDualCovered_of_linearCurvatureGrid
    (B : MidRhoBasis) (rLo rHi c₀a c₀b c₁a c₁b : ℚ)
    (q mLo mHi : ℚ) (cuts : List ℚ)
    (hc1_lt_half : c₁b < 1 / 2)
    (hok : linearCurvatureGrid_ok B rLo rHi c₁b q mLo mHi cuts = true) :
    RectDualCovered B rLo rHi c₀a c₀b c₁a c₁b := by
  intro ρ c₀ c₁ hrlo hrhi _ _ _ hc1b hc0 hcc _ _ needStrict hns
  have hc1_lt : c₁ < 1 / 2 := by
    have h : (c₁b : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hc1_lt_half
    push_cast at h; linarith only [hc1b, h]
  cases needStrict
  · exact linearCurvatureGrid_sound B rLo rHi c₁b q mLo mHi cuts hok hrlo hrhi hc0 hcc hc1b
  · obtain ⟨hc1_eq, _, hc0_lt_half⟩ := hns rfl
    exfalso; linarith only [hc1_lt, hc1_eq, hc0_lt_half]

end CollarWrappers

end MflConj39MidRhoFastShard
