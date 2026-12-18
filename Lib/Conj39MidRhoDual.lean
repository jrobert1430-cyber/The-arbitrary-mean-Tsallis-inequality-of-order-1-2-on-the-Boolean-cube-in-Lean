/-
  Regime II (`0 < |ρ| < 1`) Bellman 2-Point Dual Feasibility & Certificate Soundness
  (`Conj39MidRhoDual`).

  Provides:
    1. `bellmanK_antitone_rho`: antitone monotonicity of `bellmanK ρ u v` in `ρ ∈ [0, 1]`
       for `0 ≤ u ≤ v ≤ 1`.
    2. `DualVec7`, `dualVec7_e_nonneg`, `bBellmanK`, `bDualL`, `dualFeasPred2D`
       (direct interval check + interior centered-form MVT check), and
       `dualVec7_feasible_of_tree` via `verifySplitTree2DFast_sound`.
    3. `dualCertBox_ok` and `bellmanDualCert_of_dualBox` (plus `bellmanDualCert_of_dualBox_tree`)
       proving `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict` using `bEvalUMVTOfT2` / `bEvalUOfT2`.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39MidRhoU

namespace MflConj39MidRhoDual

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase MflConj39MidRhoEval

/-! ### 1. Antitonicity of `bellmanK` in `ρ` -/

/-- `bellmanK ρ u v` is antitone in `ρ ∈ [0, 1]` whenever `0 ≤ u ≤ v ≤ 1`. -/
theorem bellmanK_antitone_rho_nonneg {r₁ r₂ u v : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ 1)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (_hv1 : v ≤ 1) :
    bellmanK r₂ u v ≤ bellmanK r₁ u v := by
  unfold bellmanK
  set m : ℝ := (u + v) / 2
  set d₁ : ℝ := r₁ * (v - u) / 2
  set d₂ : ℝ := r₂ * (v - u) / 2
  have hm_nn : 0 ≤ m := by dsimp [m]; linarith
  have hvu_nn : 0 ≤ v - u := sub_nonneg.mpr huv
  have hd₁_nn : 0 ≤ d₁ := by dsimp [d₁]; positivity
  have hd₁₂ : d₁ ≤ d₂ := by
    dsimp [d₁, d₂]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr₁₂ hvu_nn) (by norm_num)
  have hd₂_le_m : d₂ ≤ m := by
    dsimp [d₂, m]
    have hmul : r₂ * (v - u) ≤ 1 * (v - u) := mul_le_mul_of_nonneg_right hr₂ hvu_nn
    linarith
  have hd₁_le_m : d₁ ≤ m := le_trans hd₁₂ hd₂_le_m
  have h1p : ((1 + r₁) / 2) * u + ((1 - r₁) / 2) * v = m - d₁ := by dsimp [m, d₁]; ring
  have h1m : ((1 - r₁) / 2) * u + ((1 + r₁) / 2) * v = m + d₁ := by dsimp [m, d₁]; ring
  have h2p : ((1 + r₂) / 2) * u + ((1 - r₂) / 2) * v = m - d₂ := by dsimp [m, d₂]; ring
  have h2m : ((1 - r₂) / 2) * u + ((1 + r₂) / 2) * v = m + d₂ := by dsimp [m, d₂]; ring
  rw [h1p, h1m, h2p, h2m]
  have hm_sub₁ : 0 ≤ m - d₁ := sub_nonneg.mpr hd₁_le_m
  have hm_add₁ : 0 ≤ m + d₁ := add_nonneg hm_nn hd₁_nn
  have hm_sub₂ : 0 ≤ m - d₂ := sub_nonneg.mpr hd₂_le_m
  have hm_add₂ : 0 ≤ m + d₂ := add_nonneg hm_nn (le_trans hd₁_nn hd₁₂)
  set S₁ : ℝ := Real.sqrt (m - d₁) + Real.sqrt (m + d₁)
  set S₂ : ℝ := Real.sqrt (m - d₂) + Real.sqrt (m + d₂)
  have hS₁_nn : 0 ≤ S₁ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hS₂_nn : 0 ≤ S₂ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq₁ : S₁ ^ 2 = 2 * m + 2 * Real.sqrt (m ^ 2 - d₁ ^ 2) := by
    dsimp [S₁]
    have hmul_sq : Real.sqrt (m - d₁) * Real.sqrt (m + d₁) = Real.sqrt (m ^ 2 - d₁ ^ 2) := by
      rw [← Real.sqrt_mul hm_sub₁]
      congr 1; ring
    calc (Real.sqrt (m - d₁) + Real.sqrt (m + d₁)) ^ 2
        = Real.sqrt (m - d₁) ^ 2 + Real.sqrt (m + d₁) ^ 2 +
            2 * (Real.sqrt (m - d₁) * Real.sqrt (m + d₁)) := by ring
      _ = (m - d₁) + (m + d₁) + 2 * Real.sqrt (m ^ 2 - d₁ ^ 2) := by
          rw [Real.sq_sqrt hm_sub₁, Real.sq_sqrt hm_add₁, hmul_sq]
      _ = 2 * m + 2 * Real.sqrt (m ^ 2 - d₁ ^ 2) := by ring
  have hsq₂ : S₂ ^ 2 = 2 * m + 2 * Real.sqrt (m ^ 2 - d₂ ^ 2) := by
    dsimp [S₂]
    have hmul_sq : Real.sqrt (m - d₂) * Real.sqrt (m + d₂) = Real.sqrt (m ^ 2 - d₂ ^ 2) := by
      rw [← Real.sqrt_mul hm_sub₂]
      congr 1; ring
    calc (Real.sqrt (m - d₂) + Real.sqrt (m + d₂)) ^ 2
        = Real.sqrt (m - d₂) ^ 2 + Real.sqrt (m + d₂) ^ 2 +
            2 * (Real.sqrt (m - d₂) * Real.sqrt (m + d₂)) := by ring
      _ = (m - d₂) + (m + d₂) + 2 * Real.sqrt (m ^ 2 - d₂ ^ 2) := by
          rw [Real.sq_sqrt hm_sub₂, Real.sq_sqrt hm_add₂, hmul_sq]
      _ = 2 * m + 2 * Real.sqrt (m ^ 2 - d₂ ^ 2) := by ring
  have hd_sq : d₁ ^ 2 ≤ d₂ ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (m ^ 2 - d₂ ^ 2) ≤ Real.sqrt (m ^ 2 - d₁ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hS_sq : S₂ ^ 2 ≤ S₁ ^ 2 := by linarith
  have hS_le : S₂ ≤ S₁ := by nlinarith
  exact div_le_div_of_nonneg_right hS_le (by norm_num)

/-- Strict-interior version of `bellmanK_antitone_rho_nonneg`. -/
theorem bellmanK_antitone_rho {r₁ r₂ u v : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    bellmanK r₂ u v ≤ bellmanK r₁ u v :=
  bellmanK_antitone_rho_nonneg hr₁.le hr₁₂ hr₂.le hu0 huv hv1

/-! ### 2. `DualVec7` & `Ball48` Bellman Dual Evaluators -/

/-- 7-parameter rational Bellman dual LP vector. -/
structure DualVec7 where
  b : ℚ
  a0 : ℚ
  a1 : ℚ
  e0A : ℚ
  e0B : ℚ
  e1A : ℚ
  e1B : ℚ
  deriving Repr

/-- Boolean check that the four concave-envelope multipliers are nonnegative. -/
def dualVec7_e_nonneg (dv : DualVec7) : Bool :=
  decide (0 ≤ dv.e0A ∧ 0 ≤ dv.e0B ∧ 0 ≤ dv.e1A ∧ 0 ≤ dv.e1B)

lemma dualVec7_e_nonneg_sound {dv : DualVec7} (h : dualVec7_e_nonneg dv = true) :
    0 ≤ (dv.e0A : ℝ) ∧ 0 ≤ (dv.e0B : ℝ) ∧ 0 ≤ (dv.e1A : ℝ) ∧ 0 ≤ (dv.e1B : ℝ) := by
  unfold dualVec7_e_nonneg at h
  have hq := of_decide_eq_true h
  exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2.1,
    by exact_mod_cast hq.2.2.1, by exact_mod_cast hq.2.2.2⟩

/-- Real dual lower-bounding function `L(u, v)`. -/
noncomputable def dualEval (dv : DualVec7) (u v : ℝ) : ℝ :=
  (dv.b : ℝ) + (dv.a0 : ℝ) * u + (dv.a1 : ℝ) * v +
    (dv.e0A : ℝ) * (Real.sqrt u - u) + (dv.e0B : ℝ) * (Real.sqrt (1 - u) - (1 - u)) +
    (dv.e1A : ℝ) * (Real.sqrt v - v) + (dv.e1B : ℝ) * (Real.sqrt (1 - v) - (1 - v))

/-- Real dual objective RHS at `(c₀, c₁)` for a curve `U`. -/
noncomputable def dualObj (U : ℝ → ℝ) (dv : DualVec7) (c₀ c₁ : ℝ) : ℝ :=
  (dv.b : ℝ) + (dv.a0 : ℝ) * c₀ + (dv.a1 : ℝ) * c₁ +
    (dv.e0A : ℝ) * (U c₀ - c₀) + (dv.e0B : ℝ) * (U (1 - c₀) - (1 - c₀)) +
    (dv.e1A : ℝ) * (U c₁ - c₁) + (dv.e1B : ℝ) * (U (1 - c₁) - (1 - c₁))

section BallDualHelpers

private lemma s48_pos : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num

@[inline] def bOfRatQ (q : ℚ) : Ball48 := bOfRat q.num q.den

lemma bOfRatQ_sound {q : ℚ} (hok : (bOfRatQ q).ok = true) :
    (bOfRatQ q).contains (q : ℝ) :=
  bOfRat_rat_sound q hok

private lemma bClamp01_ok_imp' {a : Ball48} (h : (bClamp01 a).ok = true) : a.ok = true := by
  unfold bClamp01 at h
  cases ha : a.ok
  · simp [ha] at h
  · rfl

private lemma bIsPos_ok_imp {a : Ball48} (h : bIsPos a = true) : a.ok = true := by
  unfold bIsPos at h
  exact ((Bool.and_eq_true _ _).mp h).1

private lemma bIsNonneg_ok_imp {a : Ball48} (h : bIsNonneg a = true) : a.ok = true := by
  unfold bIsNonneg at h
  exact ((Bool.and_eq_true _ _).mp h).1

/-- Centered deviation ball `[-rad/S48, rad/S48]` around `bCenter b`. -/
@[inline] def bDelta (b : Ball48) : Ball48 :=
  { mid := O48, rad := b.rad, ok := b.ok }

noncomputable def bCenterReal (b : Ball48) : ℝ :=
  ((b.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)

lemma bCenter_contains {b : Ball48} (hok : b.ok = true) :
    (bCenter b).contains (bCenterReal b) := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨hok, ?_, ?_⟩
  · change (b.mid : ℝ) - (O48 : ℝ) - (0 : ℝ) ≤ (((b.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)) * (S48 : ℝ)
    rw [div_mul_cancel₀ _ s48_pos.ne']
    linarith
  · change (((b.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)) * (S48 : ℝ) ≤ (b.mid : ℝ) - (O48 : ℝ) + (0 : ℝ)
    rw [div_mul_cancel₀ _ s48_pos.ne']
    linarith

lemma b_contains_centerReal {b : Ball48} (hok : b.ok = true) :
    b.contains (bCenterReal b) := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨hok, ?_, ?_⟩
  · rw [bCenterReal, div_mul_cancel₀ _ s48_pos.ne']
    have hr : (0 : ℝ) ≤ (b.rad : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [bCenterReal, div_mul_cancel₀ _ s48_pos.ne']
    have hr : (0 : ℝ) ≤ (b.rad : ℝ) := Nat.cast_nonneg _
    linarith

lemma bDelta_contains {b : Ball48} {x : ℝ} (hx : b.contains x) :
    (bDelta b).contains (x - bCenterReal b) := by
  rw [Ball48.contains_iff_scaled] at hx ⊢
  refine ⟨hx.1, ?_, ?_⟩
  · change (O48 : ℝ) - (O48 : ℝ) - (b.rad : ℝ) ≤ (x - bCenterReal b) * (S48 : ℝ)
    have hmul : (x - bCenterReal b) * (S48 : ℝ) = x * (S48 : ℝ) - ((b.mid : ℝ) - (O48 : ℝ)) := by
      dsimp [bCenterReal]; field_simp [s48_pos.ne']
    rw [hmul]; linarith [hx.2.1]
  · change (x - bCenterReal b) * (S48 : ℝ) ≤ (O48 : ℝ) - (O48 : ℝ) + (b.rad : ℝ)
    have hmul : (x - bCenterReal b) * (S48 : ℝ) = x * (S48 : ℝ) - ((b.mid : ℝ) - (O48 : ℝ)) := by
      dsimp [bCenterReal]; field_simp [s48_pos.ne']
    rw [hmul]; linarith [hx.2.2]

/-- `Ball48` enclosure of `bellmanK ρ u v` for `|ρ| ≤ 1` and `u, v ∈ [0, 1]`. -/
def bBellmanK (bρ bu bv : Ball48) : Ball48 :=
  let p := bClamp01 (bDiv (bAdd b1 bρ) b2)
  let d := bClamp01 (bDiv (bSub b1 bρ) b2)
  let s1 := bClamp01 (bAdd (bMul p bu) (bMul d bv))
  let s2 := bClamp01 (bAdd (bMul d bu) (bMul p bv))
  bDiv (bAdd (bSqrt s1) (bSqrt s2)) b2

private lemma bBellmanK_core_sound {c1 c2 bρ bu bv rp rd p d rs1 rs2 s1 s2 sq1 sq2 sSum res : Ball48}
    {ρ u v : ℝ}
    (hc1 : c1.contains 1) (hc2 : c2.contains 2)
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hu : bu.contains u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : bv.contains v) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hrp : rp = bDiv (bAdd c1 bρ) c2)
    (hrd : rd = bDiv (bSub c1 bρ) c2)
    (hp : p = bClamp01 rp)
    (hd : d = bClamp01 rd)
    (hrs1 : rs1 = bAdd (bMul p bu) (bMul d bv))
    (hrs2 : rs2 = bAdd (bMul d bu) (bMul p bv))
    (hs1 : s1 = bClamp01 rs1)
    (hs2 : s2 = bClamp01 rs2)
    (hsq1 : sq1 = bSqrt s1)
    (hsq2 : sq2 = bSqrt s2)
    (hsSum : sSum = bAdd sq1 sq2)
    (hres : res = bDiv sSum c2)
    (hok : res.ok = true) :
    res.contains (bellmanK ρ u v) := by
  subst hres hsSum hsq1 hsq2 hs1 hs2 hrs1 hrs2 hp hd hrp hrd
  have hdiv_ok := bDiv_ok_imp hok
  have hadd_ok := bAdd_ok_imp hdiv_ok.1
  have hsq1_ok := bSqrt_ok_imp hadd_ok.1
  have hsq2_ok := bSqrt_ok_imp hadd_ok.2
  have hrs1_ok := bClamp01_ok_imp' hsq1_ok
  have hrs2_ok := bClamp01_ok_imp' hsq2_ok
  have ha1 := bAdd_ok_imp hrs1_ok
  have ha2 := bAdd_ok_imp hrs2_ok
  have hm1p := bMul_ok_imp ha1.1
  have hm1d := bMul_ok_imp ha1.2
  have hrp_ok := bClamp01_ok_imp' hm1p.1
  have hrd_ok := bClamp01_ok_imp' hm1d.1
  have hp_raw := (bDiv_sound (bAdd_sound hc1 hρ (bDiv_ok_imp hrp_ok).1) hc2 hrp_ok).2
  have hd_raw := (bDiv_sound (bSub_sound hc1 hρ (bDiv_ok_imp hrd_ok).1) hc2 hrd_ok).2
  have hρ_b := abs_le.mp hρ1
  have hp_nn : 0 ≤ (1 + ρ) / 2 := by linarith
  have hp_le1 : (1 + ρ) / 2 ≤ 1 := by linarith
  have hd_nn : 0 ≤ (1 - ρ) / 2 := by linarith
  have hd_le1 : (1 - ρ) / 2 ≤ 1 := by linarith
  have hp_c := bClamp01_sound hp_raw hp_nn hp_le1
  have hd_c := bClamp01_sound hd_raw hd_nn hd_le1
  have hrs1_c := bAdd_sound (bMul_sound hp_c hu ha1.1) (bMul_sound hd_c hv ha1.2) hrs1_ok
  have hrs2_c := bAdd_sound (bMul_sound hd_c hu ha2.1) (bMul_sound hp_c hv ha2.2) hrs2_ok
  have hs1_nn : 0 ≤ ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v := by nlinarith
  have hs1_le1 : ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v ≤ 1 := by nlinarith
  have hs2_nn : 0 ≤ ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v := by nlinarith
  have hs2_le1 : ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v ≤ 1 := by nlinarith
  have hs1_c := bClamp01_sound hrs1_c hs1_nn hs1_le1
  have hs2_c := bClamp01_sound hrs2_c hs2_nn hs2_le1
  have hsq1_c := (bSqrt_sound hs1_c hadd_ok.1).2
  have hsq2_c := (bSqrt_sound hs2_c hadd_ok.2).2
  have hsSum_c := bAdd_sound hsq1_c hsq2_c hdiv_ok.1
  exact (bDiv_sound hsSum_c hc2 hok).2

theorem bBellmanK_sound {bρ bu bv : Ball48} {ρ u v : ℝ}
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hu : bu.contains u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : bv.contains v) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hok : (bBellmanK bρ bu bv).ok = true) :
    (bBellmanK bρ bu bv).contains (bellmanK ρ u v) :=
  bBellmanK_core_sound b1_sound b2_sound hρ hρ1 hu hu0 hu1 hv hv0 hv1
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hok

/-- `Ball48` enclosure of `dualEval dv u v` for `u, v ∈ [0, 1]`. -/
def bDualL (dv : DualVec7) (bu bv : Ball48) : Ball48 :=
  let bu1m := bClamp01 (bSub b1 bu)
  let bv1m := bClamp01 (bSub b1 bv)
  let lin := bAdd (bOfRatQ dv.b)
    (bAdd (bMul (bOfRatQ dv.a0) bu) (bMul (bOfRatQ dv.a1) bv))
  let e0 := bAdd (bMul (bOfRatQ dv.e0A) (bSub (bSqrt bu) bu))
    (bMul (bOfRatQ dv.e0B) (bSub (bSqrt bu1m) bu1m))
  let e1 := bAdd (bMul (bOfRatQ dv.e1A) (bSub (bSqrt bv) bv))
    (bMul (bOfRatQ dv.e1B) (bSub (bSqrt bv1m) bv1m))
  bAdd lin (bAdd e0 e1)

theorem bDualL_sound (dv : DualVec7) {bu bv : Ball48} {u v : ℝ}
    (hu : bu.contains u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : bv.contains v) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hok : (bDualL dv bu bv).ok = true) :
    (bDualL dv bu bv).contains (dualEval dv u v) := by
  unfold bDualL at hok ⊢
  dsimp only at hok ⊢
  have ha := bAdd_ok_imp hok
  have haL := bAdd_ok_imp ha.1
  have haLa := bAdd_ok_imp haL.2
  have hm0 := bMul_ok_imp haLa.1
  have hm1 := bMul_ok_imp haLa.2
  have haE := bAdd_ok_imp ha.2
  have haE0 := bAdd_ok_imp haE.1
  have haE1 := bAdd_ok_imp haE.2
  have hm0A := bMul_ok_imp haE0.1
  have hm0B := bMul_ok_imp haE0.2
  have hm1A := bMul_ok_imp haE1.1
  have hm1B := bMul_ok_imp haE1.2
  have hs0A := bSub_ok_imp hm0A.2
  have hs0B := bSub_ok_imp hm0B.2
  have hs1A := bSub_ok_imp hm1A.2
  have hs1B := bSub_ok_imp hm1B.2
  have hu1m_raw_ok := bClamp01_ok_imp' (bSqrt_ok_imp hs0B.1)
  have hv1m_raw_ok := bClamp01_ok_imp' (bSqrt_ok_imp hs1B.1)
  have hu1m_c := bClamp01_sound (bSub_sound b1_sound hu hu1m_raw_ok) (by linarith) (by linarith)
  have hv1m_c := bClamp01_sound (bSub_sound b1_sound hv hv1m_raw_ok) (by linarith) (by linarith)
  have hb_c := bOfRatQ_sound haL.1
  have ha0_c := bOfRatQ_sound hm0.1
  have ha1_c := bOfRatQ_sound hm1.1
  have he0A_c := bOfRatQ_sound hm0A.1
  have he0B_c := bOfRatQ_sound hm0B.1
  have he1A_c := bOfRatQ_sound hm1A.1
  have he1B_c := bOfRatQ_sound hm1B.1
  have hlin := bAdd_sound hb_c
    (bAdd_sound (bMul_sound ha0_c hu haLa.1) (bMul_sound ha1_c hv haLa.2) haL.2) ha.1
  have hsu := (bSqrt_sound hu hs0A.1).2
  have hsu1 := (bSqrt_sound hu1m_c hs0B.1).2
  have hsv := (bSqrt_sound hv hs1A.1).2
  have hsv1 := (bSqrt_sound hv1m_c hs1B.1).2
  have he0_c := bAdd_sound
    (bMul_sound he0A_c (bSub_sound hsu hu hm0A.2) haE0.1)
    (bMul_sound he0B_c (bSub_sound hsu1 hu1m_c hm0B.2) haE0.2) haE.1
  have he1_c := bAdd_sound
    (bMul_sound he1A_c (bSub_sound hsv hv hm1A.2) haE1.1)
    (bMul_sound he1B_c (bSub_sound hsv1 hv1m_c hm1B.2) haE1.2) haE.2
  have hres := bAdd_sound hlin (bAdd_sound he0_c he1_c ha.2) hok
  unfold dualEval
  convert hres using 1
  ring

end BallDualHelpers

/-! ### 3. 2D Feasibility Check (`SplitTree2DFast`) -/

section DualFeas2D

/-- Real partial derivative `∂/∂u (dualEval dv u v)`. -/
noncomputable def dualLDu (dv : DualVec7) (u : ℝ) : ℝ :=
  (dv.a0 : ℝ) +
    ((dv.e0A : ℝ) * (1 / (2 * Real.sqrt u) - 1) -
      (dv.e0B : ℝ) * (1 / (2 * Real.sqrt (1 - u)) - 1))

/-- Real partial derivative `∂/∂v (dualEval dv u v)`. -/
noncomputable def dualLDv (dv : DualVec7) (v : ℝ) : ℝ :=
  (dv.a1 : ℝ) +
    ((dv.e1A : ℝ) * (1 / (2 * Real.sqrt v) - 1) -
      (dv.e1B : ℝ) * (1 / (2 * Real.sqrt (1 - v)) - 1))

/-- Real partial derivative `∂/∂u (bellmanK ρ u v - dualEval dv u v)`. -/
noncomputable def dualDiffDu (ρ : ℝ) (dv : DualVec7) (u v : ℝ) : ℝ :=
  let p := (1 + ρ) / 2
  let d := (1 - ρ) / 2
  (p / Real.sqrt (p * u + d * v) + d / Real.sqrt (d * u + p * v)) / 4 - dualLDu dv u

/-- Real partial derivative `∂/∂v (bellmanK ρ u v - dualEval dv u v)`. -/
noncomputable def dualDiffDv (ρ : ℝ) (dv : DualVec7) (u v : ℝ) : ℝ :=
  let p := (1 + ρ) / 2
  let d := (1 - ρ) / 2
  (d / Real.sqrt (p * u + d * v) + p / Real.sqrt (d * u + p * v)) / 4 - dualLDv dv v

/-- `Ball48` enclosure of `dualLDu`. -/
def bDualLDu (dv : DualVec7) (bu : Ball48) : Ball48 :=
  let bu1m := bClamp01 (bSub b1 bu)
  let tA := bMul (bOfRatQ dv.e0A) (bSub (bDiv b1 (bMul b2 (bSqrt bu))) b1)
  let tB := bMul (bOfRatQ dv.e0B) (bSub (bDiv b1 (bMul b2 (bSqrt bu1m))) b1)
  bAdd (bOfRatQ dv.a0) (bSub tA tB)

/-- `Ball48` enclosure of `dualLDv`. -/
def bDualLDv (dv : DualVec7) (bv : Ball48) : Ball48 :=
  let bv1m := bClamp01 (bSub b1 bv)
  let tA := bMul (bOfRatQ dv.e1A) (bSub (bDiv b1 (bMul b2 (bSqrt bv))) b1)
  let tB := bMul (bOfRatQ dv.e1B) (bSub (bDiv b1 (bMul b2 (bSqrt bv1m))) b1)
  bAdd (bOfRatQ dv.a1) (bSub tA tB)

/-- `Ball48` enclosure of `dualDiffDu`. -/
def bDualDiffDu (bρ : Ball48) (dv : DualVec7) (bu bv : Ball48) : Ball48 :=
  let p := bClamp01 (bDiv (bAdd b1 bρ) b2)
  let d := bClamp01 (bDiv (bSub b1 bρ) b2)
  let s1 := bClamp01 (bAdd (bMul p bu) (bMul d bv))
  let s2 := bClamp01 (bAdd (bMul d bu) (bMul p bv))
  let dK := bDiv (bAdd (bDiv p (bSqrt s1)) (bDiv d (bSqrt s2))) b4
  bSub dK (bDualLDu dv bu)

/-- `Ball48` enclosure of `dualDiffDv`. -/
def bDualDiffDv (bρ : Ball48) (dv : DualVec7) (bu bv : Ball48) : Ball48 :=
  let p := bClamp01 (bDiv (bAdd b1 bρ) b2)
  let d := bClamp01 (bDiv (bSub b1 bρ) b2)
  let s1 := bClamp01 (bAdd (bMul p bu) (bMul d bv))
  let s2 := bClamp01 (bAdd (bMul d bu) (bMul p bv))
  let dK := bDiv (bAdd (bDiv d (bSqrt s1)) (bDiv p (bSqrt s2))) b4
  bSub dK (bDualLDv dv bv)

lemma mvt_interval_bound {f f' : ℝ → ℝ} {bF0 bFp bΔ : Ball48} {cLo cHi c0 c : ℝ}
    (hf0 : bF0.contains (f c0))
    (hfp : ∀ ξ, cLo ≤ ξ → ξ ≤ cHi → bFp.contains (f' ξ))
    (hΔ : bΔ.contains (c - c0))
    (hc0 : cLo ≤ c0 ∧ c0 ≤ cHi) (hc : cLo ≤ c ∧ c ≤ cHi)
    (hd : ∀ ξ, cLo ≤ ξ → ξ ≤ cHi → HasDerivAt f (f' ξ) ξ)
    (hok : (bAdd bF0 (bMul bFp bΔ)).ok = true) :
    (bAdd bF0 (bMul bFp bΔ)).contains (f c) := by
  have hm_ok := (bAdd_ok_imp hok).2
  rcases lt_trichotomy c0 c with hlt | heq | hgt
  · have hcont : ContinuousOn f (Set.Icc c0 c) := fun y hy =>
      (hd y (le_trans hc0.1 hy.1) (le_trans hy.2 hc.2)).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Set.Ioo c0 c, HasDerivAt f (f' y) y := fun y hy =>
      hd y (le_trans hc0.1 hy.1.le) (le_trans hy.2.le hc.2)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hval : f c = f c0 + f' ξ * (c - c0) := by
      have hne : c - c0 ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [hslope, div_mul_cancel₀ _ hne]; ring
    rw [hval]
    exact bAdd_sound hf0 (bMul_sound (hfp ξ (le_trans hc0.1 hξ.1.le) (le_trans hξ.2.le hc.2)) hΔ hm_ok) hok
  · subst heq
    have hval : f c0 = f c0 + f' c0 * (c0 - c0) := by ring
    rw [hval]
    exact bAdd_sound hf0 (bMul_sound (hfp c0 hc0.1 hc0.2) hΔ hm_ok) hok
  · have hcont : ContinuousOn f (Set.Icc c c0) := fun y hy =>
      (hd y (le_trans hc.1 hy.1) (le_trans hy.2 hc0.2)).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Set.Ioo c c0, HasDerivAt f (f' y) y := fun y hy =>
      hd y (le_trans hc.1 hy.1.le) (le_trans hy.2.le hc0.2)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont hderiv
    have hval : f c = f c0 + f' ξ * (c - c0) := by
      have hne : c0 - c ≠ 0 := sub_ne_zero.mpr hgt.ne'
      have hmul : f' ξ * (c0 - c) = f c0 - f c := by
        rw [hslope, div_mul_cancel₀ _ hne]
      linarith
    rw [hval]
    exact bAdd_sound hf0 (bMul_sound (hfp ξ (le_trans hc.1 hξ.1.le) (le_trans hξ.2.le hc0.2)) hΔ hm_ok) hok

lemma hasDerivAt_dualEval_u {u v : ℝ} (dv : DualVec7)
    (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun x => dualEval dv x v) (dualLDu dv u) u := by
  have h1mu : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u) using 1
    · ext x; simp only [Pi.sub_apply, id_eq]
    · ring
  have hlin : HasDerivAt (fun x => (dv.b : ℝ) + (dv.a0 : ℝ) * x + (dv.a1 : ℝ) * v) (dv.a0 : ℝ) u := by
    convert (((hasDerivAt_const u (dv.b : ℝ)).add ((hasDerivAt_id u).const_mul (dv.a0 : ℝ))).add_const
      ((dv.a1 : ℝ) * v)) using 1
    · ext x; simp only [Pi.add_apply, id_eq]
    · ring
  have heA : HasDerivAt (fun x => (dv.e0A : ℝ) * (Real.sqrt x - x))
      ((dv.e0A : ℝ) * (1 / (2 * Real.sqrt u) - 1)) u :=
    ((Real.hasDerivAt_sqrt hu0.ne').sub (hasDerivAt_id u)).const_mul (dv.e0A : ℝ)
  have h1mu_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne'
  have hsqrt_1mu : HasDerivAt (fun x => Real.sqrt (1 - x) - (1 - x))
      (-(1 / (2 * Real.sqrt (1 - u)) - 1)) u := by
    have hs := (Real.hasDerivAt_sqrt h1mu_ne).comp u h1mu
    have hd := hs.sub h1mu
    convert hd using 1
    · ext x; simp only [Pi.sub_apply, Function.comp_apply]
    · ring
  have heB : HasDerivAt (fun x => (dv.e0B : ℝ) * (Real.sqrt (1 - x) - (1 - x)))
      (-((dv.e0B : ℝ) * (1 / (2 * Real.sqrt (1 - u)) - 1))) u := by
    convert hsqrt_1mu.const_mul (dv.e0B : ℝ) using 1
    ring
  have htot := ((hlin.add (heA.add heB)).add_const
    ((dv.e1A : ℝ) * (Real.sqrt v - v) + (dv.e1B : ℝ) * (Real.sqrt (1 - v) - (1 - v))))
  convert htot using 1
  · ext x; unfold dualEval; simp only [Pi.add_apply]; ring
  · unfold dualLDu; ring

lemma hasDerivAt_dualEval_v {u v : ℝ} (dv : DualVec7)
    (hv0 : 0 < v) (hv1 : v < 1) :
    HasDerivAt (fun y => dualEval dv u y) (dualLDv dv v) v := by
  have h1mv : HasDerivAt (fun y : ℝ => 1 - y) (-1) v := by
    convert (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v) using 1
    · ext y; simp only [Pi.sub_apply, id_eq]
    · ring
  have hlin : HasDerivAt (fun y => (dv.b : ℝ) + (dv.a0 : ℝ) * u + (dv.a1 : ℝ) * y) (dv.a1 : ℝ) v := by
    convert (hasDerivAt_const v ((dv.b : ℝ) + (dv.a0 : ℝ) * u)).add ((hasDerivAt_id v).const_mul (dv.a1 : ℝ)) using 1
    · ext y; simp only [Pi.add_apply, id_eq]
    · ring
  have heA : HasDerivAt (fun y => (dv.e1A : ℝ) * (Real.sqrt y - y))
      ((dv.e1A : ℝ) * (1 / (2 * Real.sqrt v) - 1)) v :=
    ((Real.hasDerivAt_sqrt hv0.ne').sub (hasDerivAt_id v)).const_mul (dv.e1A : ℝ)
  have h1mv_ne : 1 - v ≠ 0 := sub_ne_zero.mpr hv1.ne'
  have hsqrt_1mv : HasDerivAt (fun y => Real.sqrt (1 - y) - (1 - y))
      (-(1 / (2 * Real.sqrt (1 - v)) - 1)) v := by
    have hs := (Real.hasDerivAt_sqrt h1mv_ne).comp v h1mv
    have hd := hs.sub h1mv
    convert hd using 1
    · ext y; simp only [Pi.sub_apply, Function.comp_apply]
    · ring
  have heB : HasDerivAt (fun y => (dv.e1B : ℝ) * (Real.sqrt (1 - y) - (1 - y)))
      (-((dv.e1B : ℝ) * (1 / (2 * Real.sqrt (1 - v)) - 1))) v := by
    convert hsqrt_1mv.const_mul (dv.e1B : ℝ) using 1
    ring
  have hconst := (hasDerivAt_const v
    ((dv.e0A : ℝ) * (Real.sqrt u - u) + (dv.e0B : ℝ) * (Real.sqrt (1 - u) - (1 - u))))
  have htot := (hlin.add hconst).add (heA.add heB)
  convert htot using 1
  · ext y; unfold dualEval; simp only [Pi.add_apply]; ring
  · unfold dualLDv; ring

lemma hasDerivAt_dualDiff_u {ρ u v : ℝ} (dv : DualVec7)
    (hu0 : 0 < u) (hu1 : u < 1)
    (hs1 : ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v ≠ 0)
    (hs2 : ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v ≠ 0) :
    HasDerivAt (fun x => bellmanK ρ x v - dualEval dv x v) (dualDiffDu ρ dv u v) u := by
  set p := (1 + ρ) / 2
  set d := (1 - ρ) / 2
  have hlin1 : HasDerivAt (fun x => p * x + d * v) p u := by
    convert ((hasDerivAt_id u).const_mul p).add_const (d * v) using 1
    · ext x; simp only [id_eq]
    · ring
  have hlin2 : HasDerivAt (fun x => d * x + p * v) d u := by
    convert ((hasDerivAt_id u).const_mul d).add_const (p * v) using 1
    · ext x; simp only [id_eq]
    · ring
  have hK : HasDerivAt (fun x => bellmanK ρ x v)
      ((p / Real.sqrt (p * u + d * v) + d / Real.sqrt (d * u + p * v)) / 4) u := by
    have h1 := (Real.hasDerivAt_sqrt hs1).comp u hlin1
    have h2 := (Real.hasDerivAt_sqrt hs2).comp u hlin2
    have hsum := (h1.add h2).div_const 2
    convert hsum using 1
    · ext x; unfold bellmanK; simp only [Pi.add_apply, Function.comp_apply]; ring
    · ring
  exact hK.sub (hasDerivAt_dualEval_u dv hu0 hu1)

lemma hasDerivAt_dualDiff_v {ρ u v : ℝ} (dv : DualVec7)
    (hv0 : 0 < v) (hv1 : v < 1)
    (hs1 : ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v ≠ 0)
    (hs2 : ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v ≠ 0) :
    HasDerivAt (fun y => bellmanK ρ u y - dualEval dv u y) (dualDiffDv ρ dv u v) v := by
  set p := (1 + ρ) / 2
  set d := (1 - ρ) / 2
  have hlin1 : HasDerivAt (fun y => p * u + d * y) d v := by
    convert (hasDerivAt_const v (p * u)).add ((hasDerivAt_id v).const_mul d) using 1
    · ext y; simp only [Pi.add_apply, id_eq]
    · ring
  have hlin2 : HasDerivAt (fun y => d * u + p * y) p v := by
    convert (hasDerivAt_const v (d * u)).add ((hasDerivAt_id v).const_mul p) using 1
    · ext y; simp only [Pi.add_apply, id_eq]
    · ring
  have hK : HasDerivAt (fun y => bellmanK ρ u y)
      ((d / Real.sqrt (p * u + d * v) + p / Real.sqrt (d * u + p * v)) / 4) v := by
    have h1 := (Real.hasDerivAt_sqrt hs1).comp v hlin1
    have h2 := (Real.hasDerivAt_sqrt hs2).comp v hlin2
    have hsum := (h1.add h2).div_const 2
    convert hsum using 1
    · ext y; unfold bellmanK; simp only [Pi.add_apply, Function.comp_apply]; ring
    · ring
  exact hK.sub (hasDerivAt_dualEval_v dv hv0 hv1)

lemma bDualLDu_sound {bu : Ball48} {u : ℝ} (dv : DualVec7)
    (hu : bu.contains u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hok : (bDualLDu dv bu).ok = true) :
    (bDualLDu dv bu).contains (dualLDu dv u) := by
  unfold bDualLDu at hok ⊢
  dsimp only at hok ⊢
  have hdL_a := bAdd_ok_imp hok
  have hdL_s := bSub_ok_imp hdL_a.2
  have htA_m := bMul_ok_imp hdL_s.1
  have htB_m := bMul_ok_imp hdL_s.2
  have htA_s := bSub_ok_imp htA_m.2
  have htB_s := bSub_ok_imp htB_m.2
  have htA_d := bDiv_ok_imp htA_s.1
  have htB_d := bDiv_ok_imp htB_s.1
  have hu1m_c := bClamp01_sound (bSub_sound b1_sound hu (bClamp01_ok_imp' (bSqrt_ok_imp (bMul_ok_imp htB_d.2).2)))
    (by linarith) (by linarith)
  have hsu := (bSqrt_sound hu (bMul_ok_imp htA_d.2).2).2
  have hsu1 := (bSqrt_sound hu1m_c (bMul_ok_imp htB_d.2).2).2
  have htA_c := bMul_sound (bOfRatQ_sound htA_m.1)
    (bSub_sound (bDiv_sound b1_sound (bMul_sound b2_sound hsu htA_d.2) htA_s.1).2 b1_sound htA_m.2)
    hdL_s.1
  have htB_c := bMul_sound (bOfRatQ_sound htB_m.1)
    (bSub_sound (bDiv_sound b1_sound (bMul_sound b2_sound hsu1 htB_d.2) htB_s.1).2 b1_sound htB_m.2)
    hdL_s.2
  exact bAdd_sound (bOfRatQ_sound hdL_a.1) (bSub_sound htA_c htB_c hdL_a.2) hok

lemma bDualLDv_sound {bv : Ball48} {v : ℝ} (dv : DualVec7)
    (hv : bv.contains v) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hok : (bDualLDv dv bv).ok = true) :
    (bDualLDv dv bv).contains (dualLDv dv v) := by
  unfold bDualLDv at hok ⊢
  dsimp only at hok ⊢
  have hdL_a := bAdd_ok_imp hok
  have hdL_s := bSub_ok_imp hdL_a.2
  have htA_m := bMul_ok_imp hdL_s.1
  have htB_m := bMul_ok_imp hdL_s.2
  have htA_s := bSub_ok_imp htA_m.2
  have htB_s := bSub_ok_imp htB_m.2
  have htA_d := bDiv_ok_imp htA_s.1
  have htB_d := bDiv_ok_imp htB_s.1
  have hv1m_c := bClamp01_sound (bSub_sound b1_sound hv (bClamp01_ok_imp' (bSqrt_ok_imp (bMul_ok_imp htB_d.2).2)))
    (by linarith) (by linarith)
  have hsv := (bSqrt_sound hv (bMul_ok_imp htA_d.2).2).2
  have hsv1 := (bSqrt_sound hv1m_c (bMul_ok_imp htB_d.2).2).2
  have htA_c := bMul_sound (bOfRatQ_sound htA_m.1)
    (bSub_sound (bDiv_sound b1_sound (bMul_sound b2_sound hsv htA_d.2) htA_s.1).2 b1_sound htA_m.2)
    hdL_s.1
  have htB_c := bMul_sound (bOfRatQ_sound htB_m.1)
    (bSub_sound (bDiv_sound b1_sound (bMul_sound b2_sound hsv1 htB_d.2) htB_s.1).2 b1_sound htB_m.2)
    hdL_s.2
  exact bAdd_sound (bOfRatQ_sound hdL_a.1) (bSub_sound htA_c htB_c hdL_a.2) hok

lemma bDualDiffDu_sound {bρ bu bv : Ball48} {ρ u v : ℝ} (dv : DualVec7)
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hu : bu.contains u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : bv.contains v) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hok : (bDualDiffDu bρ dv bu bv).ok = true) :
    (bDualDiffDu bρ dv bu bv).contains (dualDiffDu ρ dv u v) := by
  unfold bDualDiffDu at hok ⊢
  dsimp only at hok ⊢
  have hs := bSub_ok_imp hok
  have hdK_div := bDiv_ok_imp hs.1
  have hdK_add := bAdd_ok_imp hdK_div.1
  have hdK_d1 := bDiv_ok_imp hdK_add.1
  have hdK_d2 := bDiv_ok_imp hdK_add.2
  have hs1_raw_ok := bClamp01_ok_imp' (bSqrt_ok_imp hdK_d1.2)
  have hs2_raw_ok := bClamp01_ok_imp' (bSqrt_ok_imp hdK_d2.2)
  have hs1_a := bAdd_ok_imp hs1_raw_ok
  have hp_raw_ok := bClamp01_ok_imp' (bMul_ok_imp hs1_a.1).1
  have hd_raw_ok := bClamp01_ok_imp' (bMul_ok_imp hs1_a.2).1
  have hρ_b := abs_le.mp hρ1
  have hp_raw := (bDiv_sound (bAdd_sound b1_sound hρ (bDiv_ok_imp hp_raw_ok).1) b2_sound hp_raw_ok).2
  have hd_raw := (bDiv_sound (bSub_sound b1_sound hρ (bDiv_ok_imp hd_raw_ok).1) b2_sound hd_raw_ok).2
  have hp_c := bClamp01_sound hp_raw (by linarith) (by linarith)
  have hd_c := bClamp01_sound hd_raw (by linarith) (by linarith)
  have hs1_raw := bAdd_sound (bMul_sound hp_c hu hs1_a.1) (bMul_sound hd_c hv hs1_a.2) hs1_raw_ok
  have hs2_raw := bAdd_sound (bMul_sound hd_c hu (bAdd_ok_imp hs2_raw_ok).1)
    (bMul_sound hp_c hv (bAdd_ok_imp hs2_raw_ok).2) hs2_raw_ok
  have hp_nn : 0 ≤ (1 + ρ) / 2 := by linarith
  have hd_nn : 0 ≤ (1 - ρ) / 2 := by linarith
  have hs1_nn : 0 ≤ ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v :=
    add_nonneg (mul_nonneg hp_nn hu0) (mul_nonneg hd_nn hv0)
  have hs1_le1 : ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v ≤ 1 := by
    have h1 : ((1 + ρ) / 2) * u ≤ (1 + ρ) / 2 := mul_le_of_le_one_right hp_nn hu1
    have h2 : ((1 - ρ) / 2) * v ≤ (1 - ρ) / 2 := mul_le_of_le_one_right hd_nn hv1
    linarith
  have hs2_nn : 0 ≤ ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v :=
    add_nonneg (mul_nonneg hd_nn hu0) (mul_nonneg hp_nn hv0)
  have hs2_le1 : ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v ≤ 1 := by
    have h1 : ((1 - ρ) / 2) * u ≤ (1 - ρ) / 2 := mul_le_of_le_one_right hd_nn hu1
    have h2 : ((1 + ρ) / 2) * v ≤ (1 + ρ) / 2 := mul_le_of_le_one_right hp_nn hv1
    linarith
  have hs1_c := bClamp01_sound hs1_raw hs1_nn hs1_le1
  have hs2_c := bClamp01_sound hs2_raw hs2_nn hs2_le1
  have hsq1_c := (bSqrt_sound hs1_c hdK_d1.2).2
  have hsq2_c := (bSqrt_sound hs2_c hdK_d2.2).2
  have hdK_c := (bDiv_sound
    (bAdd_sound (bDiv_sound hp_c hsq1_c hdK_add.1).2 (bDiv_sound hd_c hsq2_c hdK_add.2).2 hdK_div.1)
    b4_sound hs.1).2
  exact bSub_sound hdK_c (bDualLDu_sound dv hu hu0 hu1 hs.2) hok

lemma bDualDiffDv_sound {bρ bu bv : Ball48} {ρ u v : ℝ} (dv : DualVec7)
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hu : bu.contains u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : bv.contains v) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hok : (bDualDiffDv bρ dv bu bv).ok = true) :
    (bDualDiffDv bρ dv bu bv).contains (dualDiffDv ρ dv u v) := by
  unfold bDualDiffDv at hok ⊢
  dsimp only at hok ⊢
  have hs := bSub_ok_imp hok
  have hdK_div := bDiv_ok_imp hs.1
  have hdK_add := bAdd_ok_imp hdK_div.1
  have hdK_d1 := bDiv_ok_imp hdK_add.1
  have hdK_d2 := bDiv_ok_imp hdK_add.2
  have hs1_raw_ok := bClamp01_ok_imp' (bSqrt_ok_imp hdK_d1.2)
  have hs2_raw_ok := bClamp01_ok_imp' (bSqrt_ok_imp hdK_d2.2)
  have hs1_a := bAdd_ok_imp hs1_raw_ok
  have hp_raw_ok := bClamp01_ok_imp' (bMul_ok_imp hs1_a.1).1
  have hd_raw_ok := bClamp01_ok_imp' (bMul_ok_imp hs1_a.2).1
  have hρ_b := abs_le.mp hρ1
  have hp_raw := (bDiv_sound (bAdd_sound b1_sound hρ (bDiv_ok_imp hp_raw_ok).1) b2_sound hp_raw_ok).2
  have hd_raw := (bDiv_sound (bSub_sound b1_sound hρ (bDiv_ok_imp hd_raw_ok).1) b2_sound hd_raw_ok).2
  have hp_c := bClamp01_sound hp_raw (by linarith) (by linarith)
  have hd_c := bClamp01_sound hd_raw (by linarith) (by linarith)
  have hs1_raw := bAdd_sound (bMul_sound hp_c hu hs1_a.1) (bMul_sound hd_c hv hs1_a.2) hs1_raw_ok
  have hs2_raw := bAdd_sound (bMul_sound hd_c hu (bAdd_ok_imp hs2_raw_ok).1)
    (bMul_sound hp_c hv (bAdd_ok_imp hs2_raw_ok).2) hs2_raw_ok
  have hp_nn : 0 ≤ (1 + ρ) / 2 := by linarith
  have hd_nn : 0 ≤ (1 - ρ) / 2 := by linarith
  have hs1_nn : 0 ≤ ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v :=
    add_nonneg (mul_nonneg hp_nn hu0) (mul_nonneg hd_nn hv0)
  have hs1_le1 : ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v ≤ 1 := by
    have h1 : ((1 + ρ) / 2) * u ≤ (1 + ρ) / 2 := mul_le_of_le_one_right hp_nn hu1
    have h2 : ((1 - ρ) / 2) * v ≤ (1 - ρ) / 2 := mul_le_of_le_one_right hd_nn hv1
    linarith
  have hs2_nn : 0 ≤ ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v :=
    add_nonneg (mul_nonneg hd_nn hu0) (mul_nonneg hp_nn hv0)
  have hs2_le1 : ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v ≤ 1 := by
    have h1 : ((1 - ρ) / 2) * u ≤ (1 - ρ) / 2 := mul_le_of_le_one_right hd_nn hu1
    have h2 : ((1 + ρ) / 2) * v ≤ (1 + ρ) / 2 := mul_le_of_le_one_right hp_nn hv1
    linarith
  have hs1_c := bClamp01_sound hs1_raw hs1_nn hs1_le1
  have hs2_c := bClamp01_sound hs2_raw hs2_nn hs2_le1
  have hsq1_c := (bSqrt_sound hs1_c hdK_d1.2).2
  have hsq2_c := (bSqrt_sound hs2_c hdK_d2.2).2
  have hdK_c := (bDiv_sound
    (bAdd_sound (bDiv_sound hd_c hsq1_c hdK_add.1).2 (bDiv_sound hp_c hsq2_c hdK_add.2).2 hdK_div.1)
    b4_sound hs.1).2
  exact bSub_sound hdK_c (bDualLDv_sound dv hv hv0 hv1 hs.2) hok

/-- Centered-form MVT enclosure of `dualEval dv u v` on interior `(bu', bv') ⊆ (0, 1)^2`. -/
def bDualLCentered (dv : DualVec7) (bu' bv' : Ball48) : Ball48 :=
  let buMid := bCenter bu'
  let bvMid := bCenter bv'
  let valMid := bDualL dv buMid bvMid
  let termV := bMul (bDualLDv dv bv') (bDelta bv')
  let termU := bMul (bDualLDu dv bu') (bDelta bu')
  bAdd (bAdd valMid termV) termU

lemma bDualLCentered_sound (dv : DualVec7) {bu' bv' : Ball48} {u v : ℝ}
    (hu : bu'.contains u) (hv : bv'.contains v)
    (hbu : ∀ x, bu'.contains x → 0 < x ∧ x < 1)
    (hbv : ∀ y, bv'.contains y → 0 < y ∧ y < 1)
    (hok : (bDualLCentered dv bu' bv').ok = true) :
    (bDualLCentered dv bu' bv').contains (dualEval dv u v) := by
  unfold bDualLCentered at hok ⊢
  dsimp only at hok ⊢
  have ha_out := bAdd_ok_imp hok
  have ha_in := bAdd_ok_imp ha_out.1
  have hval_ok := ha_in.1
  have hmV_ok := ha_in.2
  have hmU_ok := ha_out.2
  have hu'_ok : bu'.ok = true := (bMul_ok_imp hmU_ok).2
  have hv'_ok : bv'.ok = true := (bMul_ok_imp hmV_ok).2
  set uMid := bCenterReal bu'
  set vMid := bCenterReal bv'
  have huMid_c : (bCenter bu').contains uMid := bCenter_contains hu'_ok
  have hvMid_c : (bCenter bv').contains vMid := bCenter_contains hv'_ok
  have huMid_b : bu'.contains uMid := b_contains_centerReal hu'_ok
  have hvMid_b : bv'.contains vMid := b_contains_centerReal hv'_ok
  have huMid_bds := hbu uMid huMid_b
  have hvMid_bds := hbv vMid hvMid_b
  have hvalMid_c : (bDualL dv (bCenter bu') (bCenter bv')).contains (dualEval dv uMid vMid) :=
    bDualL_sound dv huMid_c huMid_bds.1.le huMid_bds.2.le hvMid_c hvMid_bds.1.le hvMid_bds.2.le hval_ok
  have hmin_v : bv'.contains (min v vMid) := by
    rcases min_choice v vMid with h | h <;> rw [h]
    · exact hv
    · exact hvMid_b
  have hmax_v : bv'.contains (max v vMid) := by
    rcases max_choice v vMid with h | h <;> rw [h]
    · exact hv
    · exact hvMid_b
  have hv_stage : (bAdd (bDualL dv (bCenter bu') (bCenter bv'))
      (bMul (bDualLDv dv bv') (bDelta bv'))).contains (dualEval dv uMid v) := by
    refine mvt_interval_bound (f := fun y => dualEval dv uMid y) (f' := fun y => dualLDv dv y)
      (cLo := min v vMid) (cHi := max v vMid)
      hvalMid_c ?_ (bDelta_contains hv) ⟨min_le_right _ _, le_max_right _ _⟩
      ⟨min_le_left _ _, le_max_left _ _⟩ ?_ ha_out.1
    · intro η hη1 hη2
      have hη_in : bv'.contains η := Ball48.contains_of_between hmin_v hmax_v hη1 hη2
      have hη_bds := hbv η hη_in
      exact bDualLDv_sound dv hη_in hη_bds.1.le hη_bds.2.le (bMul_ok_imp hmV_ok).1
    · intro η hη1 hη2
      have hη_in : bv'.contains η := Ball48.contains_of_between hmin_v hmax_v hη1 hη2
      have hη_bds := hbv η hη_in
      exact hasDerivAt_dualEval_v dv hη_bds.1 hη_bds.2
  have hmin_u : bu'.contains (min u uMid) := by
    rcases min_choice u uMid with h | h <;> rw [h]
    · exact hu
    · exact huMid_b
  have hmax_u : bu'.contains (max u uMid) := by
    rcases max_choice u uMid with h | h <;> rw [h]
    · exact hu
    · exact huMid_b
  refine mvt_interval_bound (f := fun x => dualEval dv x v) (f' := fun x => dualLDu dv x)
    (cLo := min u uMid) (cHi := max u uMid)
    hv_stage ?_ (bDelta_contains hu) ⟨min_le_right _ _, le_max_right _ _⟩
    ⟨min_le_left _ _, le_max_left _ _⟩ ?_ hok
  · intro ξ hξ1 hξ2
    have hξ_in : bu'.contains ξ := Ball48.contains_of_between hmin_u hmax_u hξ1 hξ2
    have hξ_bds := hbu ξ hξ_in
    exact bDualLDu_sound dv hξ_in hξ_bds.1.le hξ_bds.2.le (bMul_ok_imp hmU_ok).1
  · intro ξ hξ1 hξ2
    have hξ_in : bu'.contains ξ := Ball48.contains_of_between hmin_u hmax_u hξ1 hξ2
    have hξ_bds := hbu ξ hξ_in
    exact hasDerivAt_dualEval_u dv hξ_bds.1 hξ_bds.2

/-- Centered-form MVT enclosure of `bellmanK ρ u v - dualEval dv u v` on interior `(bu', bv')`. -/
def bDualDiffCentered (bρ : Ball48) (dv : DualVec7) (bu' bv' : Ball48) : Ball48 :=
  let buMid := bCenter bu'
  let bvMid := bCenter bv'
  let valMid := bSub (bBellmanK bρ buMid bvMid) (bDualL dv buMid bvMid)
  let termV := bMul (bDualDiffDv bρ dv buMid bv') (bDelta bv')
  let termU := bMul (bDualDiffDu bρ dv bu' bv') (bDelta bu')
  bAdd (bAdd valMid termV) termU

lemma bDualDiffCentered_sound {bρ bu' bv' : Ball48} {ρ u v : ℝ} (dv : DualVec7)
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hu : bu'.contains u) (hv : bv'.contains v)
    (hbu : ∀ x, bu'.contains x → 0 < x ∧ x < 1)
    (hbv : ∀ y, bv'.contains y → 0 < y ∧ y < 1)
    (hs_pos : ∀ x y, bu'.contains x → bv'.contains y →
      0 < ((1 + ρ) / 2) * x + ((1 - ρ) / 2) * y ∧
      0 < ((1 - ρ) / 2) * x + ((1 + ρ) / 2) * y)
    (hok : (bDualDiffCentered bρ dv bu' bv').ok = true) :
    (bDualDiffCentered bρ dv bu' bv').contains (bellmanK ρ u v - dualEval dv u v) := by
  unfold bDualDiffCentered at hok ⊢
  dsimp only at hok ⊢
  have ha_out := bAdd_ok_imp hok
  have ha_in := bAdd_ok_imp ha_out.1
  have hval_ok := ha_in.1
  have hmV_ok := ha_in.2
  have hmU_ok := ha_out.2
  have hu'_ok : bu'.ok = true := (bMul_ok_imp hmU_ok).2
  have hv'_ok : bv'.ok = true := (bMul_ok_imp hmV_ok).2
  set uMid := bCenterReal bu'
  set vMid := bCenterReal bv'
  have huMid_c : (bCenter bu').contains uMid := bCenter_contains hu'_ok
  have hvMid_c : (bCenter bv').contains vMid := bCenter_contains hv'_ok
  have huMid_b : bu'.contains uMid := b_contains_centerReal hu'_ok
  have hvMid_b : bv'.contains vMid := b_contains_centerReal hv'_ok
  have huMid_bds := hbu uMid huMid_b
  have hvMid_bds := hbv vMid hvMid_b
  have hval_s := bSub_ok_imp hval_ok
  have hvalMid_c : (bSub (bBellmanK bρ (bCenter bu') (bCenter bv'))
      (bDualL dv (bCenter bu') (bCenter bv'))).contains
      (bellmanK ρ uMid vMid - dualEval dv uMid vMid) :=
    bSub_sound
      (bBellmanK_sound hρ hρ1 huMid_c huMid_bds.1.le huMid_bds.2.le
        hvMid_c hvMid_bds.1.le hvMid_bds.2.le hval_s.1)
      (bDualL_sound dv huMid_c huMid_bds.1.le huMid_bds.2.le
        hvMid_c hvMid_bds.1.le hvMid_bds.2.le hval_s.2)
      hval_ok
  have hmin_v : bv'.contains (min v vMid) := by
    rcases min_choice v vMid with h | h <;> rw [h]
    · exact hv
    · exact hvMid_b
  have hmax_v : bv'.contains (max v vMid) := by
    rcases max_choice v vMid with h | h <;> rw [h]
    · exact hv
    · exact hvMid_b
  have hv_stage : (bAdd (bSub (bBellmanK bρ (bCenter bu') (bCenter bv'))
      (bDualL dv (bCenter bu') (bCenter bv')))
      (bMul (bDualDiffDv bρ dv (bCenter bu') bv') (bDelta bv'))).contains
      (bellmanK ρ uMid v - dualEval dv uMid v) := by
    refine mvt_interval_bound (f := fun y => bellmanK ρ uMid y - dualEval dv uMid y)
      (f' := fun y => dualDiffDv ρ dv uMid y)
      (cLo := min v vMid) (cHi := max v vMid)
      hvalMid_c ?_ (bDelta_contains hv) ⟨min_le_right _ _, le_max_right _ _⟩
      ⟨min_le_left _ _, le_max_left _ _⟩ ?_ ha_out.1
    · intro η hη1 hη2
      have hη_in : bv'.contains η := Ball48.contains_of_between hmin_v hmax_v hη1 hη2
      have hη_bds := hbv η hη_in
      exact bDualDiffDv_sound dv hρ hρ1 huMid_c huMid_bds.1.le huMid_bds.2.le
        hη_in hη_bds.1.le hη_bds.2.le (bMul_ok_imp hmV_ok).1
    · intro η hη1 hη2
      have hη_in : bv'.contains η := Ball48.contains_of_between hmin_v hmax_v hη1 hη2
      have hη_bds := hbv η hη_in
      have hs_p := hs_pos uMid η huMid_b hη_in
      exact hasDerivAt_dualDiff_v dv hη_bds.1 hη_bds.2 hs_p.1.ne' hs_p.2.ne'
  have hmin_u : bu'.contains (min u uMid) := by
    rcases min_choice u uMid with h | h <;> rw [h]
    · exact hu
    · exact huMid_b
  have hmax_u : bu'.contains (max u uMid) := by
    rcases max_choice u uMid with h | h <;> rw [h]
    · exact hu
    · exact huMid_b
  have hv_bds := hbv v hv
  refine mvt_interval_bound (f := fun x => bellmanK ρ x v - dualEval dv x v)
    (f' := fun x => dualDiffDu ρ dv x v)
    (cLo := min u uMid) (cHi := max u uMid)
    hv_stage ?_ (bDelta_contains hu) ⟨min_le_right _ _, le_max_right _ _⟩
    ⟨min_le_left _ _, le_max_left _ _⟩ ?_ hok
  · intro ξ hξ1 hξ2
    have hξ_in : bu'.contains ξ := Ball48.contains_of_between hmin_u hmax_u hξ1 hξ2
    have hξ_bds := hbu ξ hξ_in
    exact bDualDiffDu_sound dv hρ hρ1 hξ_in hξ_bds.1.le hξ_bds.2.le
      hv hv_bds.1.le hv_bds.2.le (bMul_ok_imp hmU_ok).1
  · intro ξ hξ1 hξ2
    have hξ_in : bu'.contains ξ := Ball48.contains_of_between hmin_u hmax_u hξ1 hξ2
    have hξ_bds := hbu ξ hξ_in
    have hs_p := hs_pos ξ v hξ_in hv
    exact hasDerivAt_dualDiff_u dv hξ_bds.1 hξ_bds.2 hs_p.1.ne' hs_p.2.ne'

/-- Direct `Ball48` feasibility check on `(bu, bv)`: returns `true` if `u > v` on the whole box
    or `bellmanK ρHi u v - dualEval dv u v ≥ 0` directly in interval arithmetic. -/
def dualFeasDirect2D (ρHi : ℚ) (dv : DualVec7) (bu bv : Ball48) : Bool :=
  if bIsPos (bSub bu bv) then true
  else
    let bu' := bClamp01 bu
    let bv' := bClamp01 bv
    let bρ := bOfRatQ ρHi
    bIsNonneg (bSub (bBellmanK bρ bu' bv') (bDualL dv bu' bv'))

/-- Interior centered-form MVT feasibility check on `(bu, bv)` when `0 < u, v < 1` and both
    radicands of `bellmanK` are strictly positive on the box. -/
def dualFeasCentered2D (ρHi : ℚ) (dv : DualVec7) (bu bv : Ball48) : Bool :=
  let bu' := bClamp01 bu
  let bv' := bClamp01 bv
  let bρ := bOfRatQ ρHi
  let p := bClamp01 (bDiv (bAdd b1 bρ) b2)
  let d := bClamp01 (bDiv (bSub b1 bρ) b2)
  let s1 := bAdd (bMul p bu') (bMul d bv')
  let s2 := bAdd (bMul d bu') (bMul p bv')
  if !(bIsPos bu' && bIsPos (bSub b1 bu') &&
      bIsPos bv' && bIsPos (bSub b1 bv') &&
      bIsPos s1 && bIsPos s2) then false
  else
    let buMid := bCenter bu'
    let bvMid := bCenter bv'
    let valMid := bSub (bBellmanK bρ buMid bvMid) (bDualL dv buMid bvMid)
    let termV := bMul (bDualDiffDv bρ dv buMid bv') (bDelta bv')
    let termU := bMul (bDualDiffDu bρ dv bu' bv') (bDelta bu')
    bIsNonneg (bAdd (bAdd valMid termV) termU)

/-- Combined 2D feasibility predicate for `SplitTree2DFast`: tries direct interval check first,
    then centered-form MVT check on tight interior boxes. -/
def dualFeasPred2D (ρHi : ℚ) (dv : DualVec7) (bu bv : Ball48) : Bool :=
  Bool.or (dualFeasDirect2D ρHi dv bu bv) (dualFeasCentered2D ρHi dv bu bv)

lemma dualFeasDirect2D_sound {ρHi : ℚ} (hρ1 : |(ρHi : ℝ)| ≤ 1)
    {dv : DualVec7} {bu bv : Ball48}
    (hok : dualFeasDirect2D ρHi dv bu bv = true)
    {u v : ℝ} (hu : bu.contains u) (hv : bv.contains v)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    dualEval dv u v ≤ bellmanK (ρHi : ℝ) u v := by
  unfold dualFeasDirect2D at hok
  cases hvac : bIsPos (bSub bu bv)
  · simp only [hvac, Bool.false_eq_true, ↓reduceIte] at hok
    have hdiff_ok : (bSub (bBellmanK (bOfRatQ ρHi) (bClamp01 bu) (bClamp01 bv))
        (bDualL dv (bClamp01 bu) (bClamp01 bv))).ok = true := bIsNonneg_ok_imp hok
    have hs_ok := bSub_ok_imp hdiff_ok
    have hu' := bClamp01_sound hu hu0 (le_trans huv hv1)
    have hv' := bClamp01_sound hv (le_trans hu0 huv) hv1
    have hbρ_raw_ok : (bOfRatQ ρHi).ok = true := by
      have h := hs_ok.1
      unfold bBellmanK at h
      exact (bAdd_ok_imp (bDiv_ok_imp (bClamp01_ok_imp' (bMul_ok_imp (bAdd_ok_imp
        (bClamp01_ok_imp' (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp h).1).1))).1).1)).1).2
    have hK := bBellmanK_sound (bOfRatQ_sound hbρ_raw_ok) hρ1 hu' hu0 (le_trans huv hv1)
      hv' (le_trans hu0 huv) hv1 hs_ok.1
    have hL := bDualL_sound dv hu' hu0 (le_trans huv hv1) hv' (le_trans hu0 huv) hv1 hs_ok.2
    have hdiff := bSub_sound hK hL hdiff_ok
    have hnn := bIsNonneg_sound hok hdiff
    linarith
  · have hsub_ok : (bSub bu bv).ok = true := bIsPos_ok_imp hvac
    have hlt := bIsPos_sound hvac (bSub_sound hu hv hsub_ok)
    linarith

lemma dualFeasCentered2D_sound {ρHi : ℚ} (hρ1 : |(ρHi : ℝ)| ≤ 1)
    {dv : DualVec7} {bu bv : Ball48}
    (hok : dualFeasCentered2D ρHi dv bu bv = true)
    {u v : ℝ} (hu : bu.contains u) (hv : bv.contains v)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    dualEval dv u v ≤ bellmanK (ρHi : ℝ) u v := by
  unfold dualFeasCentered2D at hok
  dsimp only at hok
  set bu' := bClamp01 bu
  set bv' := bClamp01 bv
  set bρ := bOfRatQ ρHi
  set p := bClamp01 (bDiv (bAdd b1 bρ) b2)
  set d := bClamp01 (bDiv (bSub b1 bρ) b2)
  set s1 := bAdd (bMul p bu') (bMul d bv')
  set s2 := bAdd (bMul d bu') (bMul p bv')
  set cond := bIsPos bu' && bIsPos (bSub b1 bu') &&
      bIsPos bv' && bIsPos (bSub b1 bv') &&
      bIsPos s1 && bIsPos s2
  cases hcond : cond
  · simp [cond, hcond] at hok
  · simp only [cond, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hc5 := (Bool.and_eq_true _ _).mp hcond
    have hc4 := (Bool.and_eq_true _ _).mp hc5.1
    have hc3 := (Bool.and_eq_true _ _).mp hc4.1
    have hc2 := (Bool.and_eq_true _ _).mp hc3.1
    have hc1 := (Bool.and_eq_true _ _).mp hc2.1
    have hpos_u : bIsPos bu' = true := hc1.1
    have hpos_1u : bIsPos (bSub b1 bu') = true := hc1.2
    have hpos_v : bIsPos bv' = true := hc2.2
    have hpos_1v : bIsPos (bSub b1 bv') = true := hc3.2
    have hpos_s1 : bIsPos s1 = true := hc4.2
    have hpos_s2 : bIsPos s2 = true := hc5.2
    have hres_ok := bIsNonneg_ok_imp hok
    have ha_out := bAdd_ok_imp hres_ok
    have ha_in := bAdd_ok_imp ha_out.1
    have hval_ok := ha_in.1
    have hmV_ok := ha_in.2
    have hmU_ok := ha_out.2
    have hu' : bu'.contains u := bClamp01_sound hu hu0 (le_trans huv hv1)
    have hv' : bv'.contains v := bClamp01_sound hv (le_trans hu0 huv) hv1
    have hu'_ok : bu'.ok = true := bIsPos_ok_imp hpos_u
    have hv'_ok : bv'.ok = true := bIsPos_ok_imp hpos_v
    set uMid := bCenterReal bu'
    set vMid := bCenterReal bv'
    have huMid_c : (bCenter bu').contains uMid := bCenter_contains hu'_ok
    have hvMid_c : (bCenter bv').contains vMid := bCenter_contains hv'_ok
    have huMid_b : bu'.contains uMid := b_contains_centerReal hu'_ok
    have hvMid_b : bv'.contains vMid := b_contains_centerReal hv'_ok
    have hbu_bounds : ∀ x, bu'.contains x → 0 < x ∧ x < 1 := fun x hx => by
      have hx0 : 0 < x := bIsPos_sound hpos_u hx
      have hx1 : 0 < 1 - x := bIsPos_sound hpos_1u (bSub_sound b1_sound hx (bIsPos_ok_imp hpos_1u))
      exact ⟨hx0, by linarith⟩
    have hbv_bounds : ∀ y, bv'.contains y → 0 < y ∧ y < 1 := fun y hy => by
      have hy0 : 0 < y := bIsPos_sound hpos_v hy
      have hy1 : 0 < 1 - y := bIsPos_sound hpos_1v (bSub_sound b1_sound hy (bIsPos_ok_imp hpos_1v))
      exact ⟨hy0, by linarith⟩
    have hs1_a := bAdd_ok_imp (bIsPos_ok_imp hpos_s1)
    have hp_raw_ok := bClamp01_ok_imp' (bMul_ok_imp hs1_a.1).1
    have hd_raw_ok := bClamp01_ok_imp' (bMul_ok_imp hs1_a.2).1
    have hbρ_ok : bρ.ok = true := (bAdd_ok_imp (bDiv_ok_imp hp_raw_ok).1).2
    have hρ_c : bρ.contains (ρHi : ℝ) := bOfRatQ_sound hbρ_ok
    have hρ_b := abs_le.mp hρ1
    have hp_c : p.contains ((1 + (ρHi : ℝ)) / 2) :=
      bClamp01_sound (bDiv_sound (bAdd_sound b1_sound hρ_c (bDiv_ok_imp hp_raw_ok).1) b2_sound hp_raw_ok).2
        (by linarith) (by linarith)
    have hd_c : d.contains ((1 - (ρHi : ℝ)) / 2) :=
      bClamp01_sound (bDiv_sound (bSub_sound b1_sound hρ_c (bDiv_ok_imp hd_raw_ok).1) b2_sound hd_raw_ok).2
        (by linarith) (by linarith)
    have hs_pos : ∀ x y, bu'.contains x → bv'.contains y →
        0 < ((1 + (ρHi : ℝ)) / 2) * x + ((1 - (ρHi : ℝ)) / 2) * y ∧
        0 < ((1 - (ρHi : ℝ)) / 2) * x + ((1 + (ρHi : ℝ)) / 2) * y := fun x y hx hy => by
      have hs1_c := bAdd_sound (bMul_sound hp_c hx hs1_a.1) (bMul_sound hd_c hy hs1_a.2) (bIsPos_ok_imp hpos_s1)
      have hs2_a := bAdd_ok_imp (bIsPos_ok_imp hpos_s2)
      have hs2_c := bAdd_sound (bMul_sound hd_c hx hs2_a.1) (bMul_sound hp_c hy hs2_a.2) (bIsPos_ok_imp hpos_s2)
      exact ⟨bIsPos_sound hpos_s1 hs1_c, bIsPos_sound hpos_s2 hs2_c⟩
    have huMid_bds := hbu_bounds uMid huMid_b
    have hvMid_bds := hbv_bounds vMid hvMid_b
    have hval_s := bSub_ok_imp hval_ok
    have hvalMid_c : (bSub (bBellmanK bρ (bCenter bu') (bCenter bv'))
        (bDualL dv (bCenter bu') (bCenter bv'))).contains
        (bellmanK (ρHi : ℝ) uMid vMid - dualEval dv uMid vMid) :=
      bSub_sound
        (bBellmanK_sound hρ_c hρ1 huMid_c huMid_bds.1.le huMid_bds.2.le
          hvMid_c hvMid_bds.1.le hvMid_bds.2.le hval_s.1)
        (bDualL_sound dv huMid_c huMid_bds.1.le huMid_bds.2.le
          hvMid_c hvMid_bds.1.le hvMid_bds.2.le hval_s.2)
        hval_ok
    have hmin_v : bv'.contains (min v vMid) := by
      rcases min_choice v vMid with h | h <;> rw [h]
      · exact hv'
      · exact hvMid_b
    have hmax_v : bv'.contains (max v vMid) := by
      rcases max_choice v vMid with h | h <;> rw [h]
      · exact hv'
      · exact hvMid_b
    have hv_stage : (bAdd (bSub (bBellmanK bρ (bCenter bu') (bCenter bv'))
        (bDualL dv (bCenter bu') (bCenter bv')))
        (bMul (bDualDiffDv bρ dv (bCenter bu') bv') (bDelta bv'))).contains
        (bellmanK (ρHi : ℝ) uMid v - dualEval dv uMid v) := by
      refine mvt_interval_bound (f := fun y => bellmanK (ρHi : ℝ) uMid y - dualEval dv uMid y)
        (f' := fun y => dualDiffDv (ρHi : ℝ) dv uMid y)
        (cLo := min v vMid) (cHi := max v vMid)
        hvalMid_c ?_ (bDelta_contains hv') ⟨min_le_right _ _, le_max_right _ _⟩
        ⟨min_le_left _ _, le_max_left _ _⟩ ?_ ha_out.1
      · intro η hη1 hη2
        have hη_in : bv'.contains η := Ball48.contains_of_between hmin_v hmax_v hη1 hη2
        have hη_bds := hbv_bounds η hη_in
        exact bDualDiffDv_sound dv hρ_c hρ1 huMid_c huMid_bds.1.le huMid_bds.2.le
          hη_in hη_bds.1.le hη_bds.2.le (bMul_ok_imp hmV_ok).1
      · intro η hη1 hη2
        have hη_in : bv'.contains η := Ball48.contains_of_between hmin_v hmax_v hη1 hη2
        have hη_bds := hbv_bounds η hη_in
        have hs_p := hs_pos uMid η huMid_b hη_in
        exact hasDerivAt_dualDiff_v dv hη_bds.1 hη_bds.2 hs_p.1.ne' hs_p.2.ne'
    have hmin_u : bu'.contains (min u uMid) := by
      rcases min_choice u uMid with h | h <;> rw [h]
      · exact hu'
      · exact huMid_b
    have hmax_u : bu'.contains (max u uMid) := by
      rcases max_choice u uMid with h | h <;> rw [h]
      · exact hu'
      · exact huMid_b
    have hu_stage : (bAdd (bAdd (bSub (bBellmanK bρ (bCenter bu') (bCenter bv'))
        (bDualL dv (bCenter bu') (bCenter bv')))
        (bMul (bDualDiffDv bρ dv (bCenter bu') bv') (bDelta bv')))
        (bMul (bDualDiffDu bρ dv bu' bv') (bDelta bu'))).contains
        (bellmanK (ρHi : ℝ) u v - dualEval dv u v) := by
      refine mvt_interval_bound (f := fun x => bellmanK (ρHi : ℝ) x v - dualEval dv x v)
        (f' := fun x => dualDiffDu (ρHi : ℝ) dv x v)
        (cLo := min u uMid) (cHi := max u uMid)
        hv_stage ?_ (bDelta_contains hu') ⟨min_le_right _ _, le_max_right _ _⟩
        ⟨min_le_left _ _, le_max_left _ _⟩ ?_ hres_ok
      · intro ξ hξ1 hξ2
        have hξ_in : bu'.contains ξ := Ball48.contains_of_between hmin_u hmax_u hξ1 hξ2
        have hξ_bds := hbu_bounds ξ hξ_in
        exact bDualDiffDu_sound dv hρ_c hρ1 hξ_in hξ_bds.1.le hξ_bds.2.le
          hv' (le_trans hu0 huv) hv1 (bMul_ok_imp hmU_ok).1
      · intro ξ hξ1 hξ2
        have hξ_in : bu'.contains ξ := Ball48.contains_of_between hmin_u hmax_u hξ1 hξ2
        have hξ_bds := hbu_bounds ξ hξ_in
        have hs_p := hs_pos ξ v hξ_in hv'
        exact hasDerivAt_dualDiff_u dv hξ_bds.1 hξ_bds.2 hs_p.1.ne' hs_p.2.ne'
    have hnn := bIsNonneg_sound hok hu_stage
    linarith

theorem dualFeasPred2D_sound {ρHi : ℚ} (hρ1 : |(ρHi : ℝ)| ≤ 1)
    {dv : DualVec7} {bu bv : Ball48}
    (hok : dualFeasPred2D ρHi dv bu bv = true)
    {u v : ℝ} (hu : bu.contains u) (hv : bv.contains v)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    dualEval dv u v ≤ bellmanK (ρHi : ℝ) u v := by
  unfold dualFeasPred2D at hok
  rcases (Bool.or_eq_true _ _).mp hok with hdir | hcent
  · exact dualFeasDirect2D_sound hρ1 hdir hu hv hu0 huv hv1
  · exact dualFeasCentered2D_sound hρ1 hcent hu hv hu0 huv hv1

/-- Global feasibility of `dv` on `0 ≤ u ≤ v ≤ 1` for all `0 ≤ ρ ≤ ρHi` from a verified `SplitTree2DFast`. -/
theorem dualVec7_feasible_of_tree
    {ρHi : ℚ} (hρ0 : 0 ≤ (ρHi : ℝ)) (hρ1 : (ρHi : ℝ) ≤ 1)
    {dv : DualVec7}
    {tree : SplitTree2DFast}
    (htree : verifySplitTree2DFast (dualFeasPred2D ρHi dv) (dualFeasPred2D ρHi dv)
      0 1 1 1 0 1 1 1 tree = true) :
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (ρHi : ℝ) →
        dualEval dv u v ≤ bellmanK ρ u v := by
  have hρ_abs : |(ρHi : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
  have hbox : ∀ u v : ℝ,
      (0 : Int) / (1 : Nat) ≤ u → u ≤ (1 : Int) / (1 : Nat) →
      (0 : Int) / (1 : Nat) ≤ v → v ≤ (1 : Int) / (1 : Nat) →
      (0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK (ρHi : ℝ) u v) :=
    verifySplitTree2DFast_sound (dualFeasPred2D ρHi dv) (dualFeasPred2D ρHi dv)
      (fun u v => 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK (ρHi : ℝ) u v)
      (fun bx by_ hpred x y hbx hby hx0 hxy hy1 =>
        dualFeasPred2D_sound hρ_abs hpred hbx hby hx0 hxy hy1)
      (fun bx by_ hpred x y hbx hby hx0 hxy hy1 =>
        dualFeasPred2D_sound hρ_abs hpred hbx hby hx0 hxy hy1)
      0 1 1 1 0 1 1 1 tree htree
  intro u v hu0 huv hv1 ρ hρ_nn hρ_le
  have hle_hi := hbox u v (by norm_num; exact hu0) (by norm_num; exact le_trans huv hv1)
    (by norm_num; exact le_trans hu0 huv) (by norm_num; exact hv1) hu0 huv hv1
  exact le_trans hle_hi (bellmanK_antitone_rho_nonneg hρ_nn hρ_le hρ1 hu0 huv hv1)

end DualFeas2D

/-! ### 4. `BellmanDualCert` Soundness on `(c₀, c₁, ρ)` Boxes -/

section DualBoxCert

/-- Complement interval `[1 - hi, 1 - lo]` for `1 - c`. -/
def comp01Interval (I : RatInterval) : RatInterval :=
  let loQ : ℚ := 1 - (I.hiN : ℚ) / (I.hiD : ℚ)
  let hiQ : ℚ := 1 - (I.loN : ℚ) / (I.loD : ℚ)
  { loN := loQ.num, loD := loQ.den, hiN := hiQ.num, hiD := hiQ.den }

lemma comp01Interval_mem {I : RatInterval} {c : ℝ}
    (hc : I.mem c) : (comp01Interval I).mem (1 - c) := by
  unfold comp01Interval RatInterval.mem at *
  dsimp only
  rw [← Rat.cast_def, ← Rat.cast_def]
  push_cast
  exact ⟨by linarith [hc.2], by linarith [hc.1]⟩

lemma comp01Interval_den_ne_zero (I : RatInterval) :
    (comp01Interval I).loD ≠ 0 ∧ (comp01Interval I).hiD ≠ 0 := by
  unfold comp01Interval
  exact ⟨Rat.den_nz _, Rat.den_nz _⟩

/-- Midpoint interval `[(lo₀ + lo₁)/2, (hi₀ + hi₁)/2]` for `(c₀ + c₁) / 2`. -/
def midAvgInterval (I₀ I₁ : RatInterval) : RatInterval :=
  let loQ : ℚ := ((I₀.loN : ℚ) / (I₀.loD : ℚ) + (I₁.loN : ℚ) / (I₁.loD : ℚ)) / 2
  let hiQ : ℚ := ((I₀.hiN : ℚ) / (I₀.hiD : ℚ) + (I₁.hiN : ℚ) / (I₁.hiD : ℚ)) / 2
  { loN := loQ.num, loD := loQ.den, hiN := hiQ.num, hiD := hiQ.den }

lemma midAvgInterval_mem {I₀ I₁ : RatInterval} {c₀ c₁ : ℝ}
    (hc₀ : I₀.mem c₀) (hc₁ : I₁.mem c₁) :
    (midAvgInterval I₀ I₁).mem ((c₀ + c₁) / 2) := by
  unfold midAvgInterval RatInterval.mem at *
  dsimp only
  rw [← Rat.cast_def, ← Rat.cast_def]
  push_cast
  exact ⟨by linarith [hc₀.1, hc₁.1], by linarith [hc₀.2, hc₁.2]⟩

lemma midAvgInterval_den_ne_zero (I₀ I₁ : RatInterval) :
    (midAvgInterval I₀ I₁).loD ≠ 0 ∧ (midAvgInterval I₀ I₁).hiD ≠ 0 := by
  unfold midAvgInterval
  exact ⟨Rat.den_nz _, Rat.den_nz _⟩

/-- Evaluate `evalU` over a `RatInterval` using `bEvalUMVTOfT2` on strictly positive intervals
    (`0 < cBox.loN`) and `bEvalUOfT2` on boundary intervals touching `0`. -/
def bEvalUBoxOfT2 (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48)
    (bt2 : Ball48) (cBox : RatInterval) : Ball48 :=
  if 0 < cBox.loN then
    let cLo : ℚ := (cBox.loN : ℚ) / (cBox.loD : ℚ)
    let cHi : ℚ := (cBox.hiN : ℚ) / (cBox.hiD : ℚ)
    let midQ : ℚ := (cLo + cHi) / 2
    let bc := cBox.toBall
    let bcMid := bOfRatQ midQ
    let bΔc := bSub bc bcMid
    bEvalUMVTOfT2 powers mMax bTh bt2 bcMid bΔc bc
  else
    bEvalUOfT2 powers mMax bTh bt2 (bClamp01 cBox.toBall)

private lemma bEvalUOfT2_bt2_ok {powers mMax bTh bt2 bc}
    (h : (bEvalUOfT2 powers mMax bTh bt2 bc).ok = true) : bt2.ok = true := by
  unfold bEvalUOfT2 at h
  exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp h).1).2).1

private lemma bEvalUBoxOfT2_bt2_ok {powers mMax bTh bt2 cBox}
    (h : (bEvalUBoxOfT2 powers mMax bTh bt2 cBox).ok = true) : bt2.ok = true := by
  unfold bEvalUBoxOfT2 at h
  split_ifs at h
  · unfold bEvalUMVTOfT2 at h
    exact bEvalUOfT2_bt2_ok (bAdd_ok_imp h).1
  · exact bEvalUOfT2_bt2_ok h

lemma bEvalUBoxOfT2_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bt2 : Ball48} {hVal : ℝ}
    (ht2 : bt2.contains (evalUT2 (powers.map dyadicToRat) mMax rTh hVal))
    {cBox : RatInterval} {c : ℝ}
    (hc : cBox.mem c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hd0 : cBox.loD ≠ 0) (hd1 : cBox.hiD ≠ 0)
    (hok : (bEvalUBoxOfT2 powers mMax bTh bt2 cBox).ok = true) :
    (bEvalUBoxOfT2 powers mMax bTh bt2 cBox).contains
      (evalU (powers.map dyadicToRat) mMax rTh hVal c) := by
  unfold bEvalUBoxOfT2 at hok ⊢
  by_cases hpos : 0 < cBox.loN
  · simp only [hpos, ↓reduceIte] at hok ⊢
    set cLo : ℚ := (cBox.loN : ℚ) / (cBox.loD : ℚ)
    set cHi : ℚ := (cBox.hiN : ℚ) / (cBox.hiD : ℚ)
    set midQ : ℚ := (cLo + cHi) / 2
    set bc := cBox.toBall
    set bcMid := bOfRatQ midQ
    set bΔc := bSub bc bcMid
    have ha := bAdd_ok_imp hok
    have hm := bMul_ok_imp ha.2
    have hΔ_s := bSub_ok_imp hm.2
    have hbc_ok : bc.ok = true := hΔ_s.1
    have hmid_ok : bcMid.ok = true := hΔ_s.2
    have hlo_den_pos : (0 : ℝ) < (cBox.loD : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hhi_den_pos : (0 : ℝ) < (cBox.hiD : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd1)
    have hlo_num_pos : (0 : ℝ) < (cBox.loN : ℝ) := by exact_mod_cast hpos
    have hcLo_pos : 0 < (cLo : ℝ) := by
      dsimp [cLo]; push_cast; exact div_pos hlo_num_pos hlo_den_pos
    have hcLo_mem : cBox.mem (cLo : ℝ) := by
      dsimp [cLo, RatInterval.mem]; push_cast
      exact ⟨le_rfl, le_trans hc.1 hc.2⟩
    have hcHi_mem : cBox.mem (cHi : ℝ) := by
      dsimp [cHi, RatInterval.mem]; push_cast
      exact ⟨le_trans hc.1 hc.2, le_rfl⟩
    have hcLo_b : bc.contains (cLo : ℝ) := cBox.toBall_sound hcLo_mem hbc_ok
    have hcHi_b : bc.contains (cHi : ℝ) := cBox.toBall_sound hcHi_mem hbc_ok
    have hc_b : bc.contains c := cBox.toBall_sound hc hbc_ok
    have hmid_b : bcMid.contains (midQ : ℝ) := bOfRatQ_sound hmid_ok
    have hΔ_b : bΔc.contains (c - (midQ : ℝ)) := bSub_sound hc_b hmid_b hm.2
    have hc_le : (cLo : ℝ) ≤ (cHi : ℝ) := by
      dsimp [cLo, cHi]; push_cast; exact le_trans hc.1 hc.2
    have hmid_mem : (cLo : ℝ) ≤ (midQ : ℝ) ∧ (midQ : ℝ) ≤ (cHi : ℝ) := by
      dsimp [midQ]; push_cast; exact ⟨by linarith, by linarith⟩
    have hc_bds : (cLo : ℝ) ≤ c ∧ c ≤ (cHi : ℝ) := by
      dsimp [cLo, cHi]; push_cast; exact hc
    exact bEvalUMVTOfT2_sound powers mMax hTh ht2 hmid_b hcLo_b hcHi_b hΔ_b
      hcLo_pos hmid_mem hc_bds hok
  · simp only [hpos, ↓reduceIte] at hok ⊢
    have hbc'_ok : (bClamp01 cBox.toBall).ok = true := by
      unfold bEvalUOfT2 at hok
      exact (bAdd_ok_imp (bAdd_ok_imp hok).1).1
    have hbc_ok : cBox.toBall.ok = true := bClamp01_ok_imp' hbc'_ok
    have hbc' := bClamp01_sound (cBox.toBall_sound hc hbc_ok) hc0 hc1
    exact bEvalUOfT2_sound powers mMax hTh ht2 hbc' hc0 hok

/-- Check `BellmanDualCert` objective on `(rBox, c₀Box, c₁Box)` for `dv`. -/
def dualCertBox_ok (B : MidRhoBasis) (rBox c₀Box c₁Box : RatInterval)
    (dv : DualVec7) (strict : Bool) : Bool :=
  if !(dualVec7_e_nonneg dv &&
      !(Nat.beq c₀Box.loD 0) && !(Nat.beq c₀Box.hiD 0) &&
      !(Nat.beq c₁Box.loD 0) && !(Nat.beq c₁Box.hiD 0)) then false
  else
    let bTh := B.thetaBall rBox
    if !(bTh.all (·.ok)) then false
    else
      let bH := bHRho rBox.toBall
      let bt2 := bEvalUT2 B.powers B.mMax bTh bH
      let c₀CompBox := comp01Interval c₀Box
      let c₁CompBox := comp01Interval c₁Box
      let cAvgBox := midAvgInterval c₀Box c₁Box
      let buAvg := bEvalUBoxOfT2 B.powers B.mMax bTh bt2 cAvgBox
      let bu0 := bEvalUBoxOfT2 B.powers B.mMax bTh bt2 c₀Box
      let bu0c := bEvalUBoxOfT2 B.powers B.mMax bTh bt2 c₀CompBox
      let bu1 := bEvalUBoxOfT2 B.powers B.mMax bTh bt2 c₁Box
      let bu1c := bEvalUBoxOfT2 B.powers B.mMax bTh bt2 c₁CompBox
      let bc₀ := bClamp01 c₀Box.toBall
      let bc₁ := bClamp01 c₁Box.toBall
      let b1mc₀ := bClamp01 c₀CompBox.toBall
      let b1mc₁ := bClamp01 c₁CompBox.toBall
      let lin := bAdd (bOfRatQ dv.b)
        (bAdd (bMul (bOfRatQ dv.a0) bc₀) (bMul (bOfRatQ dv.a1) bc₁))
      let e0 := bAdd (bMul (bOfRatQ dv.e0A) (bSub bu0 bc₀))
        (bMul (bOfRatQ dv.e0B) (bSub bu0c b1mc₀))
      let e1 := bAdd (bMul (bOfRatQ dv.e1A) (bSub bu1 bc₁))
        (bMul (bOfRatQ dv.e1B) (bSub bu1c b1mc₁))
      let rhs := bAdd lin (bAdd e0 e1)
      let margin := bSub rhs buAvg
      if strict then bIsPos margin else bIsNonneg margin

/-- Soundness of `dualCertBox_ok` producing `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict`. -/
theorem bellmanDualCert_of_dualBox
    (B : MidRhoBasis) (rBox c₀Box c₁Box : RatInterval)
    (dv : DualVec7) (strict : Bool)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hc₀_mem : c₀Box.mem c₀) (hc₁_mem : c₁Box.mem c₁)
    (hc₀_0 : 0 ≤ c₀) (hc₀_1 : c₀ ≤ 1)
    (hc₁_0 : 0 ≤ c₁) (hc₁_1 : c₁ ≤ 1)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK ρ u v)
    (hok : dualCertBox_ok B rBox c₀Box c₁Box dv strict = true) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold dualCertBox_ok at hok
  dsimp only at hok
  set hdr := dualVec7_e_nonneg dv &&
      !(Nat.beq c₀Box.loD 0) && !(Nat.beq c₀Box.hiD 0) &&
      !(Nat.beq c₁Box.loD 0) && !(Nat.beq c₁Box.hiD 0)
  cases hhdr : hdr
  · simp [hhdr] at hok
  · simp only [hdr, hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hd4 := (Bool.and_eq_true _ _).mp hhdr
    have hd3 := (Bool.and_eq_true _ _).mp hd4.1
    have hd2 := (Bool.and_eq_true _ _).mp hd3.1
    have hd1 := (Bool.and_eq_true _ _).mp hd2.1
    have he_bool : dualVec7_e_nonneg dv = true := hd1.1
    have hc₀_loD : c₀Box.loD ≠ 0 := by
      intro hz; have := hd1.2; simp [hz] at this
    have hc₀_hiD : c₀Box.hiD ≠ 0 := by
      intro hz; have := hd2.2; simp [hz] at this
    have hc₁_loD : c₁Box.loD ≠ 0 := by
      intro hz; have := hd3.2; simp [hz] at this
    have hc₁_hiD : c₁Box.hiD ≠ 0 := by
      intro hz; have := hd4.2; simp [hz] at this
    set bTh := B.thetaBall rBox
    cases hbTh : bTh.all (·.ok)
    · simp [bTh, hbTh] at hok
    · simp only [bTh, hbTh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hmargin_ok : (bSub
          (bAdd
            (bAdd (bOfRatQ dv.b)
              (bAdd (bMul (bOfRatQ dv.a0) (bClamp01 c₀Box.toBall))
                    (bMul (bOfRatQ dv.a1) (bClamp01 c₁Box.toBall))))
            (bAdd
              (bAdd (bMul (bOfRatQ dv.e0A) (bSub (bEvalUBoxOfT2 B.powers B.mMax bTh (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)) c₀Box) (bClamp01 c₀Box.toBall)))
                    (bMul (bOfRatQ dv.e0B) (bSub (bEvalUBoxOfT2 B.powers B.mMax bTh (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)) (comp01Interval c₀Box)) (bClamp01 (comp01Interval c₀Box).toBall))))
              (bAdd (bMul (bOfRatQ dv.e1A) (bSub (bEvalUBoxOfT2 B.powers B.mMax bTh (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)) c₁Box) (bClamp01 c₁Box.toBall)))
                    (bMul (bOfRatQ dv.e1B) (bSub (bEvalUBoxOfT2 B.powers B.mMax bTh (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)) (comp01Interval c₁Box)) (bClamp01 (comp01Interval c₁Box).toBall))))))
          (bEvalUBoxOfT2 B.powers B.mMax bTh (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)) (midAvgInterval c₀Box c₁Box))).ok = true := by
        cases strict
        · exact bIsNonneg_ok_imp hok
        · exact bIsPos_ok_imp hok
      have hsub_m := bSub_ok_imp hmargin_ok
      have hrhs_ok := hsub_m.1
      have hbuAvg_ok := hsub_m.2
      have ha_rhs := bAdd_ok_imp hrhs_ok
      have hlin_ok := ha_rhs.1
      have he01_ok := ha_rhs.2
      have ha_lin := bAdd_ok_imp hlin_ok
      have ha_a := bAdd_ok_imp ha_lin.2
      have hm_a0 := bMul_ok_imp ha_a.1
      have hm_a1 := bMul_ok_imp ha_a.2
      have ha_e01 := bAdd_ok_imp he01_ok
      have ha_e0 := bAdd_ok_imp ha_e01.1
      have ha_e1 := bAdd_ok_imp ha_e01.2
      have hm_e0A := bMul_ok_imp ha_e0.1
      have hm_e0B := bMul_ok_imp ha_e0.2
      have hm_e1A := bMul_ok_imp ha_e1.1
      have hm_e1B := bMul_ok_imp ha_e1.2
      have hs_e0A := bSub_ok_imp hm_e0A.2
      have hs_e0B := bSub_ok_imp hm_e0B.2
      have hs_e1A := bSub_ok_imp hm_e1A.2
      have hs_e1B := bSub_ok_imp hm_e1B.2
      have hbt2_ok : (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)).ok = true :=
        bEvalUBoxOfT2_bt2_ok hbuAvg_ok
      have hbH_ok : (bHRho rBox.toBall).ok = true := by
        unfold bEvalUT2 at hbt2_ok
        exact (bSub_ok_imp (bMul_ok_imp (bSub_ok_imp hbt2_ok).1).2).1
      have hrBox_ok : rBox.toBall.ok = true := by
        unfold bHRho at hbH_ok
        exact (bAdd_ok_imp (bDiv_ok_imp (bClamp01_ok_imp' (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp hbH_ok).1).1))).1).2
      have hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ) :=
        thetaEnclosure_sound B rBox hρ_mem hband hbTh
      have hH : (bHRho rBox.toBall).contains (hRho ρ) :=
        bHRho_sound (rBox.toBall_sound hρ_mem hrBox_ok) hρ_abs hbH_ok
      have ht2 : (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)).contains
          (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) :=
        bEvalUT2_sound B.powers B.mMax hTh hH hbt2_ok
      have hcAvg_dens := midAvgInterval_den_ne_zero c₀Box c₁Box
      have hc₀c_dens := comp01Interval_den_ne_zero c₀Box
      have hc₁c_dens := comp01Interval_den_ne_zero c₁Box
      have hbuAvg := bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2
        (midAvgInterval_mem hc₀_mem hc₁_mem) (by linarith) (by linarith)
        hcAvg_dens.1 hcAvg_dens.2 hbuAvg_ok
      have hbu0 := bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2
        hc₀_mem hc₀_0 hc₀_1 hc₀_loD hc₀_hiD hs_e0A.1
      have hbu0c := bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2
        (comp01Interval_mem hc₀_mem) (by linarith) (by linarith)
        hc₀c_dens.1 hc₀c_dens.2 hs_e0B.1
      have hbu1 := bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2
        hc₁_mem hc₁_0 hc₁_1 hc₁_loD hc₁_hiD hs_e1A.1
      have hbu1c := bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2
        (comp01Interval_mem hc₁_mem) (by linarith) (by linarith)
        hc₁c_dens.1 hc₁c_dens.2 hs_e1B.1
      have hbc₀ := bClamp01_sound (c₀Box.toBall_sound hc₀_mem (bClamp01_ok_imp' hm_a0.2)) hc₀_0 hc₀_1
      have hbc₁ := bClamp01_sound (c₁Box.toBall_sound hc₁_mem (bClamp01_ok_imp' hm_a1.2)) hc₁_0 hc₁_1
      have hb1mc₀ := bClamp01_sound
        ((comp01Interval c₀Box).toBall_sound (comp01Interval_mem hc₀_mem) (bClamp01_ok_imp' hs_e0B.2))
        (by linarith) (by linarith)
      have hb1mc₁ := bClamp01_sound
        ((comp01Interval c₁Box).toBall_sound (comp01Interval_mem hc₁_mem) (bClamp01_ok_imp' hs_e1B.2))
        (by linarith) (by linarith)
      have hlin_c := bAdd_sound (bOfRatQ_sound ha_lin.1)
        (bAdd_sound (bMul_sound (bOfRatQ_sound hm_a0.1) hbc₀ ha_a.1)
          (bMul_sound (bOfRatQ_sound hm_a1.1) hbc₁ ha_a.2) ha_lin.2) hlin_ok
      have he0_c := bAdd_sound
        (bMul_sound (bOfRatQ_sound hm_e0A.1) (bSub_sound hbu0 hbc₀ hm_e0A.2) ha_e0.1)
        (bMul_sound (bOfRatQ_sound hm_e0B.1) (bSub_sound hbu0c hb1mc₀ hm_e0B.2) ha_e0.2) ha_e01.1
      have he1_c := bAdd_sound
        (bMul_sound (bOfRatQ_sound hm_e1A.1) (bSub_sound hbu1 hbc₁ hm_e1A.2) ha_e1.1)
        (bMul_sound (bOfRatQ_sound hm_e1B.1) (bSub_sound hbu1c hb1mc₁ hm_e1B.2) ha_e1.2) ha_e01.2
      have hrhs_c := bAdd_sound hlin_c (bAdd_sound he0_c he1_c he01_ok) hrhs_ok
      have hmargin_c := bSub_sound hrhs_c hbuAvg hmargin_ok
      have he_nn := dualVec7_e_nonneg_sound he_bool
      refine ⟨dv.b, dv.a0, dv.a1, dv.e0A, dv.e0B, dv.e1A, dv.e1B,
        he_nn.1, he_nn.2.1, he_nn.2.2.1, he_nn.2.2.2, ?_, ?_⟩
      · intro u v hu0 huv hv1
        simpa [dualEval] using hfeas u v hu0 huv hv1
      · change if strict then
          evalUBasis B ρ ((c₀ + c₁) / 2) < dualObj (evalUBasis B ρ) dv c₀ c₁
        else
          evalUBasis B ρ ((c₀ + c₁) / 2) ≤ dualObj (evalUBasis B ρ) dv c₀ c₁
        have hmargin_eq :
            (dv.b : ℝ) + ((dv.a0 : ℝ) * c₀ + (dv.a1 : ℝ) * c₁) +
              ((dv.e0A : ℝ) * (evalUBasis B ρ c₀ - c₀) +
                (dv.e0B : ℝ) * (evalUBasis B ρ (1 - c₀) - (1 - c₀)) +
               ((dv.e1A : ℝ) * (evalUBasis B ρ c₁ - c₁) +
                (dv.e1B : ℝ) * (evalUBasis B ρ (1 - c₁) - (1 - c₁)))) -
              evalUBasis B ρ ((c₀ + c₁) / 2) =
            dualObj (evalUBasis B ρ) dv c₀ c₁ - evalUBasis B ρ ((c₀ + c₁) / 2) := by
          unfold dualObj; ring
        have hmargin_c' : _ := hmargin_c
        change _ at hmargin_c'
        have hEvalU : ∀ x, evalU (List.map dyadicToRat B.powers) B.mMax (B.thetaAt ρ) (hRho ρ) x =
            evalUBasis B ρ x :=
          fun _ => rfl
        rw [hEvalU ((c₀ + c₁) / 2), hEvalU c₀, hEvalU (1 - c₀), hEvalU c₁, hEvalU (1 - c₁),
          hmargin_eq] at hmargin_c'
        cases strict
        · simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
          have hnn := bIsNonneg_sound hok hmargin_c'
          linarith
        · simp only [↓reduceIte] at hok ⊢
          have hpos := bIsPos_sound hok hmargin_c'
          linarith

/-- Convenience wrapper combining `dualVec7_feasible_of_tree` and `bellmanDualCert_of_dualBox`. -/
theorem bellmanDualCert_of_dualBox_tree
    (B : MidRhoBasis) (rBox c₀Box c₁Box : RatInterval)
    (ρHi : ℚ) (dv : DualVec7) (tree : SplitTree2DFast) (strict : Bool)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hρHi_nn : 0 ≤ (ρHi : ℝ)) (hρHi_le1 : (ρHi : ℝ) ≤ 1)
    (hc₀_mem : c₀Box.mem c₀) (hc₁_mem : c₁Box.mem c₁)
    (hc₀_0 : 0 ≤ c₀) (hc₀_1 : c₀ ≤ 1)
    (hc₁_0 : 0 ≤ c₁) (hc₁_1 : c₁ ≤ 1)
    (htree : verifySplitTree2DFast (dualFeasPred2D ρHi dv) (dualFeasPred2D ρHi dv)
      0 1 1 1 0 1 1 1 tree = true)
    (hok : dualCertBox_ok B rBox c₀Box c₁Box dv strict = true) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, le_trans hρ_le hρHi_le1⟩
  have hfeas := dualVec7_feasible_of_tree hρHi_nn hρHi_le1 htree
  exact bellmanDualCert_of_dualBox B rBox c₀Box c₁Box dv strict
    hband hρ_mem hρ_abs hc₀_mem hc₁_mem hc₀_0 hc₀_1 hc₁_0 hc₁_1
    (fun u v hu0 huv hv1 => hfeas u v hu0 huv hv1 ρ hρ_nn hρ_le) hok

end DualBoxCert

end MflConj39MidRhoDual
