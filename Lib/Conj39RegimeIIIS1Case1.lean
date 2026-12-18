/-
  Conjecture 3.9 Regime III — `(S1)` Case 1 Soundness (`p₁ ≤ 169/256`).

  Contains:
    1. `toCellIII`, `CPSound`, `CP2DSound` bridging `MflConj39RegimeIII.{CellParams, CP, CP2D}`
       to `MflConj39RegimeIIIStep1.CellIII`.
    2. `GMid` endpoint factorizations (`NfunIII`, `MfunIII`, `RfunIII`) and Case 1 algebraic
       identities relating `(pairDIII, pairSIII, pairWIII)` to `(z1Real, e1Real)`.
    3. Shared `mvf3` `habs` helper (`mvf3_box_sound_of_bound`) and `A3Bound` derivative bounds.
    4. Soundness of `eval1B`, `pred1Direct2D`, `eval1A3V7`, `pred1Fast3DV7`, and
       `verifySplitTree2DFast` -> `s1_case1_sound`.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39RegimeIIIADSound
import Lib.Conj39RegimeIIIStep1

namespace MflConj39RegimeIIIS1Case1

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound
open MflConj39RegimeIIIADSound MflConj39RegimeIIIStep1
open QStab QStab.Sec9

/-! ### 1. `toCellIII`, `CPSound`, and `CP2DSound` -/

/-- Convert `CellParams` + rational bounds `(r0, r1, d0, d1)` into a real `CellIII`. -/
noncomputable def toCellIII (cell : CellParams) (r0 r1 d0 d1 : ℝ) : CellIII where
  rhoLo := cell.rhoLo.centerVal
  rhoHi := cell.rhoHi.centerVal
  r0    := r0
  r1    := r1
  d0    := d0
  d1    := d1
  LG    := cell.LG.centerVal
  UG    := cell.UG.centerVal
  VG    := cell.VG.centerVal
  g0    := cell.g0.centerVal
  alpha := cell.alpha.centerVal
  Lam   := cell.Lambda.centerVal
  mu    := cell.mu.centerVal
  coefs := fun j => (cell.coefs.getD j.val b0).centerVal

/-- Soundness invariant for `CP` relative to `c : CellIII`. -/
structure CPSound (cp : CP) (c : CellIII) : Prop where
  LG         : cp.LG.contains c.LG
  LGp1       : cp.LGp1.contains (c.LG + 1)
  UG         : cp.UG.contains c.UG
  VG         : cp.VG.contains c.VG
  g0         : cp.g0.contains c.g0
  invG0      : cp.invG0.contains c.g0⁻¹
  alpha      : cp.alpha.contains c.alpha
  omAlpha    : cp.omAlpha.contains (1 - c.alpha)
  twoAlphaM1 : cp.twoAlphaM1.contains (2 * c.alpha - 1)
  lamM1      : cp.lamM1.contains (c.Lam - 1)
  twoLG      : cp.twoLG.contains (2 * c.LG)
  fourLG     : cp.fourLG.contains (4 * c.LG)
  twoVG      : cp.twoVG.contains (2 * c.VG)
  Lambda     : cp.Lambda.contains c.Lam
  mu         : cp.mu.contains c.mu
  rLo        : cp.rLo.contains c.r0
  rHi        : cp.rHi.contains c.r1

/-- Soundness invariant for `CP2D` relative to `c : CellIII`. -/
structure CP2DSound (c2 : CP2D) (c : CellIII) : Prop where
  cpSound : CPSound c2.cell c
  dSound  : ∀ δ : ℝ, c.d0 ≤ δ → δ ≤ c.d1 → c2.d.contains δ
  sRho2   : ∀ δ : ℝ, c.d0 ≤ δ → δ ≤ c.d1 → c2.sRho2.contains (4 * δ * (1 - δ))
  inv8omD : ∀ δ : ℝ, c.d0 ≤ δ → δ ≤ c.d1 → c2.inv8omD.contains (8 * (1 - δ))⁻¹

private lemma mkCP_LG (cell : CellParams) : (mkCP cell).LG = cell.LG := by simp only [mkCP]
private lemma mkCP_LGp1 (cell : CellParams) : (mkCP cell).LGp1 = bAdd cell.LG b1 := by simp only [mkCP]
private lemma mkCP_UG (cell : CellParams) : (mkCP cell).UG = cell.UG := by simp only [mkCP]
private lemma mkCP_VG (cell : CellParams) : (mkCP cell).VG = cell.VG := by simp only [mkCP]
private lemma mkCP_g0 (cell : CellParams) : (mkCP cell).g0 = cell.g0 := by simp only [mkCP]
private lemma mkCP_invG0 (cell : CellParams) : (mkCP cell).invG0 = bInv cell.g0 := by simp only [mkCP]
private lemma mkCP_alpha (cell : CellParams) : (mkCP cell).alpha = cell.alpha := by simp only [mkCP]
private lemma mkCP_omAlpha (cell : CellParams) : (mkCP cell).omAlpha = bSub b1 cell.alpha := by simp only [mkCP]
private lemma mkCP_twoAlphaM1 (cell : CellParams) :
    (mkCP cell).twoAlphaM1 = bSub (bMul b2 cell.alpha) b1 := by simp only [mkCP]
private lemma mkCP_lamM1 (cell : CellParams) : (mkCP cell).lamM1 = bSub cell.Lambda b1 := by simp only [mkCP]
private lemma mkCP_twoLG (cell : CellParams) : (mkCP cell).twoLG = bMul b2 cell.LG := by simp only [mkCP]
private lemma mkCP_fourLG (cell : CellParams) : (mkCP cell).fourLG = bMul b4 cell.LG := by simp only [mkCP]
private lemma mkCP_twoVG (cell : CellParams) : (mkCP cell).twoVG = bMul b2 cell.VG := by simp only [mkCP]
private lemma mkCP_Lambda (cell : CellParams) : (mkCP cell).Lambda = cell.Lambda := by simp only [mkCP]
private lemma mkCP_mu (cell : CellParams) : (mkCP cell).mu = cell.mu := by simp only [mkCP]

/-- Build `CPSound (mkCP cell) c` from enclosure of `c`'s parameters in `cell` and `.ok` flags. -/
theorem mkCP_sound {cell : CellParams} {c : CellIII}
    (hLG : cell.LG.contains c.LG) (hUG : cell.UG.contains c.UG) (hVG : cell.VG.contains c.VG)
    (hg0 : cell.g0.contains c.g0) (halpha : cell.alpha.contains c.alpha)
    (hLam : cell.Lambda.contains c.Lam) (hmu : cell.mu.contains c.mu)
    (hrLo : (mkCP cell).rLo.contains c.r0) (hrHi : (mkCP cell).rHi.contains c.r1)
    (hok : (mkCP cell).LGp1.ok = true ∧ (mkCP cell).invG0.ok = true ∧
      (mkCP cell).omAlpha.ok = true ∧ (mkCP cell).twoAlphaM1.ok = true ∧
      (mkCP cell).lamM1.ok = true ∧ (mkCP cell).twoLG.ok = true ∧
      (mkCP cell).fourLG.ok = true ∧ (mkCP cell).twoVG.ok = true) :
    CPSound (mkCP cell) c where
  LG         := by rw [mkCP_LG]; exact hLG
  LGp1       := by
    have h := hok.1; rw [mkCP_LGp1] at h ⊢
    exact bAdd_sound hLG b1_contains h
  UG         := by rw [mkCP_UG]; exact hUG
  VG         := by rw [mkCP_VG]; exact hVG
  g0         := by rw [mkCP_g0]; exact hg0
  invG0      := by
    have h := hok.2.1; rw [mkCP_invG0] at h ⊢
    exact (bInv_sound hg0 h).2
  alpha      := by rw [mkCP_alpha]; exact halpha
  omAlpha    := by
    have h := hok.2.2.1; rw [mkCP_omAlpha] at h ⊢
    exact bSub_sound b1_contains halpha h
  twoAlphaM1 := by
    have h := hok.2.2.2.1; rw [mkCP_twoAlphaM1] at h ⊢
    exact bSub_sound (bMul_sound b2_contains halpha (bSub_ok h).1) b1_contains h
  lamM1      := by
    have h := hok.2.2.2.2.1; rw [mkCP_lamM1] at h ⊢
    exact bSub_sound hLam b1_contains h
  twoLG      := by
    have h := hok.2.2.2.2.2.1; rw [mkCP_twoLG] at h ⊢
    exact bMul_sound b2_contains hLG h
  fourLG     := by
    have h := hok.2.2.2.2.2.2.1; rw [mkCP_fourLG] at h ⊢
    exact bMul_sound b4_contains hLG h
  twoVG      := by
    have h := hok.2.2.2.2.2.2.2; rw [mkCP_twoVG] at h ⊢
    exact bMul_sound b2_contains hVG h
  Lambda     := by rw [mkCP_Lambda]; exact hLam
  mu         := by rw [mkCP_mu]; exact hmu
  rLo        := hrLo
  rHi        := hrHi

/-- Build `CP2DSound (mkCP2D cp dBall) c` from `CPSound cp c` and `dBall` enclosure of `[c.d0, c.d1]`. -/
theorem mkCP2D_sound {cp : CP} {dBall : Ball48} {c : CellIII}
    (hcp : CPSound cp c) (hd : ∀ δ : ℝ, c.d0 ≤ δ → δ ≤ c.d1 → dBall.contains δ)
    (hsok : (mkCP2D cp dBall).sRho2.ok = true)
    (hiok : (mkCP2D cp dBall).inv8omD.ok = true) :
    CP2DSound (mkCP2D cp dBall) c where
  cpSound := hcp
  dSound  := hd
  sRho2   := fun δ h0 h1 =>
    have h1m := bMul_ok hsok
    bMul_sound (bMul_sound b4_contains (hd δ h0 h1) h1m.1) (bSub_sound b1_contains (hd δ h0 h1) h1m.2) hsok
  inv8omD := fun δ h0 h1 =>
    have hi := bInv_ok hiok
    have h8 := bMul_ok hi
    (bInv_sound (bMul_sound b8_contains (bSub_sound b1_contains (hd δ h0 h1) h8.2) hi) hiok).2

/-! ### 2. `GMid` Factorizations (`NfunIII`, `MfunIII`, `RfunIII`) and Case 1 Algebra -/

noncomputable def etayIII (LG UG VG y : ℝ) : ℝ :=
  1 / (1 + hy y * lamIII LG UG VG (hy y))

noncomputable def NfunIII (LG UG VG y : ℝ) : ℝ :=
  2 * ay y * (y + cy y * lamIII LG UG VG (hy y)) * etayIII LG UG VG y

noncomputable def MfunIII (LG UG VG y : ℝ) : ℝ :=
  etayIII LG UG VG y *
    (-2 + 2 * LG * y / (1 + cy y) - 4 * cy y ^ 2 * (UG + 2 * VG * y * cy y) +
      2 * (y + cy y * lamIII LG UG VG (hy y)) / (1 + cy y) + 4 * LG * cy y * lamIII LG UG VG (hy y))

noncomputable def RfunIII (LG UG VG y : ℝ) : ℝ :=
  2 * cy y * ay y * (cy y + y * lamIII LG UG VG (hy y)) * etayIII LG UG VG y

private lemma hfun_sq_eq_hy' {y : ℝ} (hy0 : 0 ≤ y) : hfun (y ^ 2) = hy y := by
  unfold hfun hy cy
  rw [Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy0, mul_assoc]

private lemma psi_sq_eq' {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    psi (2 * y ^ 2 - 1) = y * ay y := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  rw [psi_two_mul_sub_one (sq_nonneg y) hy2, Real.sqrt_sq hy0]
  unfold ay
  have hc0 : 0 ≤ cy y := Real.sqrt_nonneg _
  have hc2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have h1c : 1 + cy y ≠ 0 := by positivity
  change y + cy y - 1 = y * (1 - y / (1 + cy y))
  field_simp [h1c]
  linear_combination hc2

theorem GMid_sq_eq_N {LG UG VG : ℝ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hd : 1 + hy y * lamIII LG UG VG (hy y) ≠ 0) :
    GMid LG UG VG (y ^ 2) = y ^ 2 * NfunIII LG UG VG y := by
  unfold GMid NfunIII etayIII
  rw [psi_sq_eq' hy0 hy1, hfun_sq_eq_hy' hy0]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hcy2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have hden : 1 + (2 * y ^ 2 - 1) / (1 + hy y * lamIII LG UG VG (hy y)) =
      (2 * y ^ 2 + hy y * lamIII LG UG VG (hy y)) / (1 + hy y * lamIII LG UG VG (hy y)) := by
    field_simp [hd]; ring
  rw [hden]
  unfold hy
  ring

theorem two_LG_sub_NIII_eq_M {LG UG VG : ℝ}
    (hlam : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → 0 < lamIII LG UG VG h)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    2 * LG - NfunIII LG UG VG y = y * MfunIII LG UG VG y := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hc0 : 0 ≤ cy y := Real.sqrt_nonneg _
  have hc2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have h1c : 1 + cy y ≠ 0 := by positivity
  have hden : 1 + hy y * lamIII LG UG VG (hy y) ≠ 0 := by
    rw [← hfun_sq_eq_hy' hy0]
    linarith [one_le_one_add_hfun_lamIII hlam (sq_nonneg y) hy2]
  have heta : (1 + hy y * lamIII LG UG VG (hy y)) * etayIII LG UG VG y = 1 :=
    mul_one_div_cancel hden
  have hcy : 1 - cy y = y ^ 2 / (1 + cy y) := by
    rw [eq_div_iff h1c]; linear_combination -hc2
  unfold NfunIII MfunIII ay lamIII hy
  unfold hy lamIII at heta
  linear_combination -(2 * LG) * heta + (2 * LG * etayIII LG UG VG y) * hcy

theorem GMid_sq_eq_M {LG UG VG g0 : ℝ}
    (hlam : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → 0 < lamIII LG UG VG h)
    (hg0 : g0 = 2 * LG)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    GMid LG UG VG (y ^ 2) = g0 * y ^ 2 - y ^ 3 * MfunIII LG UG VG y := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hden : 1 + hy y * lamIII LG UG VG (hy y) ≠ 0 := by
    rw [← hfun_sq_eq_hy' hy0]
    linarith [one_le_one_add_hfun_lamIII hlam (sq_nonneg y) hy2]
  rw [GMid_sq_eq_N hy0 hy1 hden, hg0]
  have h := two_LG_sub_NIII_eq_M hlam hy0 hy1
  linear_combination -y ^ 2 * h

theorem GMid_one_sub_sq_eq_R {LG UG VG : ℝ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hd : 1 + hy y * lamIII LG UG VG (hy y) ≠ 0) :
    GMid LG UG VG (1 - y ^ 2) = y * RfunIII LG UG VG y := by
  have hc2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
  have hpsi : psi (2 * (1 - y ^ 2) - 1) = y * ay y := by
    rw [show 2 * (1 - y ^ 2) - 1 = -(2 * y ^ 2 - 1) by ring, psi_neg, psi_sq_eq' hy0 hy1]
  have hh : hfun (1 - y ^ 2) = hy y := by rw [hfun_symm, hfun_sq_eq_hy' hy0]
  unfold GMid RfunIII etayIII
  rw [hpsi, hh]
  have hfrac : 1 + (2 * (1 - y ^ 2) - 1) / (1 + hy y * lamIII LG UG VG (hy y)) =
      (2 * cy y ^ 2 + hy y * lamIII LG UG VG (hy y)) / (1 + hy y * lamIII LG UG VG (hy y)) := by
    field_simp [hd]; linear_combination -2 * hc2
  rw [hfrac]
  unfold hy
  ring

/-- Algebraic formula matching `buildMidM3B` and `buildMidM3A3V7` at any `y` with `|y| < 1`. -/
noncomputable def midMReal (LG UG VG y : ℝ) : ℝ :=
  let g := Real.sqrt (1 - y ^ 2)
  let h := 2 * y * g
  let lam := LG + h * (UG + h * VG)
  let eta := (1 + h * lam)⁻¹
  let term := -2 + 2 * ((LG + 1) * y + g * lam) * (1 + g)⁻¹ -
    4 * g ^ 2 * (UG + 2 * VG * y * g) + 4 * LG * g * lam
  eta * term

lemma midMReal_eq_MfunIII {LG UG VG : ℝ} {y : ℝ} (hy0 : -1 < y) (hy1 : y < 1) :
    midMReal LG UG VG y = MfunIII LG UG VG y := by
  unfold midMReal MfunIII etayIII lamIII hy cy
  have hg : 0 ≤ Real.sqrt (1 - y ^ 2) := Real.sqrt_nonneg _
  have h1g : 1 + Real.sqrt (1 - y ^ 2) ≠ 0 := by positivity
  field_simp [h1g]
  ring

/-- Clean algebraic form of `(z1, e1)` on `0 ≤ u < 1`, `0 < v < 1`, `0 < d < 1/2`. -/
noncomputable def z1Real (LG UG VG u v d : ℝ) : ℝ :=
  let omU := 1 - u ^ 2
  let w := Real.sqrt (u ^ 2 + d * omU)
  let t := Real.sqrt (1 - d * omU)
  let phi : ℝ → ℝ := fun b => b * Real.sqrt b * midMReal LG UG VG (v * Real.sqrt b)
  (phi 1 + phi (u ^ 2) - phi (w ^ 2) - phi (t ^ 2)) / (8 * d * (1 - d) * omU ^ 2)

noncomputable def e1Real (LG UG VG g0 alpha Lam mu u v d : ℝ) : ℝ :=
  let omU := 1 - u ^ 2
  let s2 := 4 * d * (1 - d)
  let z1 := z1Real LG UG VG u v d
  let M0 := midMReal LG UG VG (v * u)
  let M2 := midMReal LG UG VG v
  let f1 := (M2 - u ^ 3 * M0) / omU
  let t1 := g0 - v * M2
  let t0 := u ^ 2 * (g0 - (v * u) * M0)
  let lamTerm := s2 * v * omU ^ 2 * z1
  let den := v * (f1 * g0⁻¹) ^ 2
  z1 * (alpha * t1 + (1 - alpha) * t0 + Lam * lamTerm) - mu * den

lemma pairDIII_case1_eq {c : CellIII} (hs : CellSaneIII c)
    {δ u v : ℝ} (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2) =
      v ^ 3 * (4 * δ * (1 - δ)) * (1 - u ^ 2) ^ 2 * z1Real c.LG c.UG c.VG u v δ := by
  rcases hs with ⟨_, _, _, _, _, _, hg0, _, _, _, _, hcd0, _, hcd1, hlam⟩
  have hδ0 : 0 < δ := lt_of_lt_of_le hcd0 hd0
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt hd1 hcd1
  have hδ_om : 0 < 1 - δ := by linarith
  have hom : 0 < 1 - u ^ 2 := by nlinarith
  set w2 := u ^ 2 + δ * (1 - u ^ 2)
  set t2 := 1 - δ * (1 - u ^ 2)
  have hw0 : 0 ≤ w2 := by nlinarith
  have hw1 : w2 ≤ 1 := by nlinarith
  have ht0 : 0 ≤ t2 := by nlinarith
  have ht1 : t2 ≤ 1 := by nlinarith
  set w := Real.sqrt w2
  set t := Real.sqrt t2
  have hw_sq : w ^ 2 = w2 := Real.sq_sqrt hw0
  have ht_sq : t ^ 2 = t2 := Real.sq_sqrt ht0
  have hw_le : w ≤ 1 := Real.sqrt_le_one.mpr hw1
  have ht_le : t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hvu0 : 0 ≤ v * u := by positivity
  have hvu1 : v * u < 1 := by nlinarith
  have hvw0 : 0 ≤ v * w := mul_nonneg hv0.le (Real.sqrt_nonneg _)
  have hvw1 : v * w < 1 := by nlinarith
  have hvt0 : 0 ≤ v * t := mul_nonneg hv0.le (Real.sqrt_nonneg _)
  have hvt1 : v * t < 1 := by nlinarith
  have hpδ : v ^ 2 * u ^ 2 + δ * (v ^ 2 - v ^ 2 * u ^ 2) = (v * w) ^ 2 := by
    rw [mul_pow, hw_sq]; simp only [w2]; ring
  have hp1δ : v ^ 2 * u ^ 2 + (1 - δ) * (v ^ 2 - v ^ 2 * u ^ 2) = (v * t) ^ 2 := by
    rw [mul_pow, ht_sq]; simp only [t2]; ring
  have hp0 : v ^ 2 * u ^ 2 = (v * u) ^ 2 := by ring
  unfold pairDIII
  rw [hpδ, hp1δ, hp0]
  rw [GMid_sq_eq_M hlam hg0 hvw0 hvw1.le,
      GMid_sq_eq_M hlam hg0 hvt0 hvt1.le,
      GMid_sq_eq_M hlam hg0 hvu0 hvu1.le,
      GMid_sq_eq_M hlam hg0 hv0.le hv1.le]
  rw [← midMReal_eq_MfunIII (by linarith) hvu1,
      ← midMReal_eq_MfunIII (by linarith) hv1,
      ← midMReal_eq_MfunIII (by linarith) hvw1,
      ← midMReal_eq_MfunIII (by linarith) hvt1]
  unfold z1Real
  have hs_ne : 8 * δ * (1 - δ) * (1 - u ^ 2) ^ 2 ≠ 0 := by positivity
  dsimp only
  have hw_z : Real.sqrt (u ^ 2 + δ * (1 - u ^ 2)) = w := rfl
  have ht_z : Real.sqrt (1 - δ * (1 - u ^ 2)) = t := rfl
  rw [Real.sqrt_sq hu0, Real.sqrt_one, Real.sqrt_sq (Real.sqrt_nonneg _),
      Real.sqrt_sq (Real.sqrt_nonneg _), hw_z, ht_z]
  have hw_cube : w ^ 3 = w * w2 := by rw [← hw_sq]; ring
  have ht_cube : t ^ 3 = t * t2 := by rw [← ht_sq]; ring
  have hw_cube' : (v * w) ^ 3 = v ^ 3 * (w * w2) := by rw [mul_pow, hw_cube]
  have ht_cube' : (v * t) ^ 3 = v ^ 3 * (t * t2) := by rw [mul_pow, ht_cube]
  rw [hw_cube', ht_cube']
  field_simp [hs_ne]
  rw [hw_cube, ht_cube]
  simp only [w2, t2]
  linear_combination 8 * c.g0 * hw_sq + 8 * c.g0 * ht_sq

lemma pairSIII_case1_eq {c : CellIII} (hs : CellSaneIII c)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    pairSIII c (v ^ 2 * u ^ 2) (v ^ 2) =
      v ^ 2 * (c.alpha * (c.g0 - v * midMReal c.LG c.UG c.VG v) +
        (1 - c.alpha) * u ^ 2 * (c.g0 - (v * u) * midMReal c.LG c.UG c.VG (v * u))) := by
  rcases hs with ⟨_, _, _, _, _, _, hg0, _, _, _, _, _, _, _, hlam⟩
  have hvu0 : 0 ≤ v * u := by positivity
  have hvu1 : v * u < 1 := by nlinarith
  unfold pairSIII
  rw [show v ^ 2 * u ^ 2 = (v * u) ^ 2 by ring,
      GMid_sq_eq_M hlam hg0 hvu0 hvu1.le,
      GMid_sq_eq_M hlam hg0 hv0.le hv1.le,
      ← midMReal_eq_MfunIII (by linarith) hvu1,
      ← midMReal_eq_MfunIII (by linarith) hv1]
  ring

lemma pairWIII_case1_eq {c : CellIII} (hs : CellSaneIII c)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    pairWIII c (v ^ 2 * u ^ 2) (v ^ 2) =
      v ^ 3 * (1 - u ^ 2) *
        (((midMReal c.LG c.UG c.VG v - u ^ 3 * midMReal c.LG c.UG c.VG (v * u)) / (1 - u ^ 2)) *
          c.g0⁻¹) := by
  rcases hs with ⟨_, _, _, _, _, hLG, hg0, _, _, _, _, _, _, _, hlam⟩
  have hg0_pos : 0 < c.g0 := by linarith
  have hom_ne : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hvu0 : 0 ≤ v * u := by positivity
  have hvu1 : v * u < 1 := by nlinarith
  unfold pairWIII
  rw [show v ^ 2 * u ^ 2 = (v * u) ^ 2 by ring,
      GMid_sq_eq_M hlam hg0 hvu0 hvu1.le,
      GMid_sq_eq_M hlam hg0 hv0.le hv1.le,
      ← midMReal_eq_MfunIII (by linarith) hvu1,
      ← midMReal_eq_MfunIII (by linarith) hv1]
  field_simp [hg0_pos.ne', hom_ne]
  ring

theorem pairIneqIII_case1_of_z1_e1 {c : CellIII} (hs : CellSaneIII c)
    {δ u v : ℝ} (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hz1 : 0 < z1Real c.LG c.UG c.VG u v δ)
    (he1 : 0 < e1Real c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v δ) :
    0 < pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2) ∧
      4 * δ * (1 - δ) * c.mu * pairWIII c (v ^ 2 * u ^ 2) (v ^ 2) ^ 2 <
        pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2) *
          (pairSIII c (v ^ 2 * u ^ 2) (v ^ 2) + c.Lam * pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2)) := by
  have hδ0 : 0 < δ := lt_of_lt_of_le hs.2.2.2.2.2.2.2.2.2.2.2.1 hd0
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt hd1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs2_pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have hom_pos : 0 < 1 - u ^ 2 := by nlinarith
  have hD := pairDIII_case1_eq hs hd0 hd1 hu0 hu1 hv0 hv1
  have hS := pairSIII_case1_eq hs hu0 hu1 hv0 hv1
  have hW := pairWIII_case1_eq hs hu0 hu1 hv0 hv1
  refine ⟨?_, ?_⟩
  · rw [hD]; positivity
  · rw [hD, hS, hW]
    have he1' : 0 < v ^ 5 * (4 * δ * (1 - δ)) * (1 - u ^ 2) ^ 2 *
        e1Real c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v δ := by positivity
    unfold e1Real at he1'
    linarith [he1']

/-! ### 3. Pure-ℝ Divided-Difference Reference Engine (`T3R`, `T4R`, `eval1R`) -/

structure T3R where
  c0  : ℝ
  c2  : ℝ
  c02 : ℝ

structure T4R where
  c1   : ℝ
  c01  : ℝ
  c12  : ℝ
  c012 : ℝ

noncomputable def T3R.addConst (a : T3R) (c : ℝ) : T3R := ⟨a.c0 + c, a.c2 + c, a.c02⟩
noncomputable def T3R.oneSub (a : T3R) : T3R := ⟨1 - a.c0, 1 - a.c2, -a.c02⟩
noncomputable def T3R.add (a b : T3R) : T3R := ⟨a.c0 + b.c0, a.c2 + b.c2, a.c02 + b.c02⟩
noncomputable def T3R.scale (a : T3R) (k : ℝ) : T3R := ⟨a.c0 * k, a.c2 * k, a.c02 * k⟩
noncomputable def T3R.mul (a b : T3R) : T3R :=
  ⟨a.c0 * b.c0, a.c2 * b.c2, a.c0 * b.c02 + a.c02 * b.c2⟩
noncomputable def T3R.sq (a : T3R) : T3R :=
  ⟨a.c0 * a.c0, a.c2 * a.c2, (a.c0 + a.c2) * a.c02⟩
noncomputable def T3R.inv (a : T3R) : T3R :=
  ⟨a.c0⁻¹, a.c2⁻¹, -a.c02 * a.c0⁻¹ * a.c2⁻¹⟩
noncomputable def T3R.sqrt (a : T3R) : T3R :=
  let s0 := Real.sqrt a.c0
  let s2 := Real.sqrt a.c2
  ⟨s0, s2, a.c02 * (s0 + s2)⁻¹⟩

noncomputable def T4R.addConst (a4 : T4R) (c : ℝ) : T4R := ⟨a4.c1 + c, a4.c01, a4.c12, a4.c012⟩
noncomputable def T4R.oneSub (a4 : T4R) : T4R := ⟨1 - a4.c1, -a4.c01, -a4.c12, -a4.c012⟩
noncomputable def T4R.add (a4 b4 : T4R) : T4R :=
  ⟨a4.c1 + b4.c1, a4.c01 + b4.c01, a4.c12 + b4.c12, a4.c012 + b4.c012⟩
noncomputable def T4R.scale (a4 : T4R) (k : ℝ) : T4R :=
  ⟨a4.c1 * k, a4.c01 * k, a4.c12 * k, a4.c012 * k⟩
noncomputable def T4R.mul (a3 : T3R) (a4 : T4R) (b3 : T3R) (b4 : T4R) : T4R :=
  ⟨a4.c1 * b4.c1, a3.c0 * b4.c01 + a4.c01 * b4.c1,
   a4.c1 * b4.c12 + a4.c12 * b3.c2,
   a3.c0 * b4.c012 + a4.c01 * b4.c12 + a4.c012 * b3.c2⟩
noncomputable def T4R.sq (a3 : T3R) (a4 : T4R) : T4R :=
  ⟨a4.c1 * a4.c1, (a3.c0 + a4.c1) * a4.c01, (a4.c1 + a3.c2) * a4.c12,
   (a3.c0 + a3.c2) * a4.c012 + a4.c01 * a4.c12⟩
noncomputable def T4R.inv (c4 : T4R) (i3 : T3R) : T4R :=
  let i1 := c4.c1⁻¹
  let i01 := -c4.c01 * i3.c0 * i1
  let i12 := -c4.c12 * i1 * i3.c2
  let i012 := -i3.c0 * (c4.c01 * i12 + c4.c012 * i3.c2)
  ⟨i1, i01, i12, i012⟩
noncomputable def T4R.sqrt (c4 : T4R) (s3 : T3R) (inv02 : ℝ) : T4R :=
  let s1 := Real.sqrt c4.c1
  let s01 := c4.c01 * (s3.c0 + s1)⁻¹
  let s12 := c4.c12 * (s1 + s3.c2)⁻¹
  let s012 := (c4.c012 - s01 * s12) * inv02
  ⟨s1, s01, s12, s012⟩
noncomputable def T4R.mulBot2C (a3 : T3R) (a4 : T4R) (b3c2 b4c12 b4c012 : ℝ) : ℝ × ℝ :=
  (a4.c1 * b4c12 + a4.c12 * b3c2,
   (a3.c0 * b4c012 + a4.c01 * b4c12) + a4.c012 * b3c2)
noncomputable def T4R.invBot2 (c4 : T4R) (i3 : T3R) : ℝ × ℝ :=
  let i1 := c4.c1⁻¹
  let i12 := (-c4.c12 * i1) * i3.c2
  let i012 := -i3.c0 * (c4.c01 * i12 + c4.c012 * i3.c2)
  (i12, i012)

structure MidM3R where
  y        : T3R
  gamma2   : T3R
  gamma    : T3R
  inv02Gam : ℝ
  inv1pg   : T3R
  h        : T3R
  lam      : T3R
  u2vyg    : T3R
  yGL      : T3R
  eta      : T3R
  term     : T3R
  midM     : T3R

noncomputable def buildMidM3R (y : T3R) (LG UG VG : ℝ) : MidM3R :=
  let gamma2 := T3R.oneSub (T3R.sq y)
  let gamma := T3R.sqrt gamma2
  let inv02Gam := (gamma.c0 + gamma.c2)⁻¹
  let inv1pg := T3R.inv (T3R.addConst gamma 1)
  let yg := T3R.mul y gamma
  let h := T3R.scale yg 2
  let h2 := T3R.sq h
  let lam := T3R.addConst (T3R.add (T3R.scale h UG) (T3R.scale h2 VG)) LG
  let eta := T3R.inv (T3R.addConst (T3R.mul h lam) 1)
  let gl := T3R.mul gamma lam
  let yGL := T3R.add (T3R.scale y (LG + 1)) gl
  let u2vyg := T3R.addConst (T3R.scale yg (2 * VG)) UG
  let term := T3R.addConst
    (T3R.add (T3R.scale (T3R.mul yGL inv1pg) 2)
      (T3R.add (T3R.scale (T3R.mul gamma2 u2vyg) (-4))
                (T3R.scale gl (4 * LG))))
    (-2)
  let midM := T3R.mul eta term
  { y, gamma2, gamma, inv02Gam, inv1pg, h, lam, u2vyg, yGL, eta, term, midM }

noncomputable def evalMidM4Bot2R (c3 : MidM3R) (y4 : T4R) (LG UG VG : ℝ) : ℝ × ℝ :=
  let gamma2 := T4R.oneSub (T4R.sq c3.y y4)
  let gamma := T4R.sqrt gamma2 c3.gamma c3.inv02Gam
  let (inv1pg12, inv1pg012) := T4R.invBot2 (T4R.addConst gamma 1) c3.inv1pg
  let yg := T4R.mul c3.y y4 c3.gamma gamma
  let h := T4R.scale yg 2
  let h2 := T4R.sq c3.h h
  let lam := T4R.addConst (T4R.add (T4R.scale h UG) (T4R.scale h2 VG)) LG
  let eta := T4R.inv (T4R.addConst (T4R.mul c3.h h c3.lam lam) 1) c3.eta
  let gl := T4R.mul c3.gamma gamma c3.lam lam
  let yGL := T4R.add (T4R.scale y4 (LG + 1)) gl
  let u2vyg := T4R.addConst (T4R.scale yg (2 * VG)) UG
  let (p1_12, p1_012) := T4R.mulBot2C c3.yGL yGL c3.inv1pg.c2 inv1pg12 inv1pg012
  let (p2_12, p2_012) := T4R.mulBot2C c3.gamma2 gamma2 c3.u2vyg.c2 u2vyg.c12 u2vyg.c012
  let term12 := (p1_12 * 2) + ((p2_12 * (-4)) + (gl.c12 * (4 * LG)))
  let term012 := (p1_012 * 2) + ((p2_012 * (-4)) + (gl.c012 * (4 * LG)))
  T4R.mulBot2C c3.eta eta c3.term.c2 term12 term012

noncomputable def eval1R (LG UG VG g0 alpha Lam mu u v d : ℝ) : ℝ × ℝ :=
  let sRho2 := (4 * d) * (1 - d)
  let u2 := u * u
  let omU := 1 - u2
  let dOmU := d * omU
  let w2 := u2 + dOmU
  let t2 := 1 - dOmU
  let sw := Real.sqrt w2
  let sw01 := (u + sw)⁻¹
  let sw02 := (u + 1)⁻¹
  let sw12 := (sw + 1)⁻¹
  let sw012 := -(sw01 * sw12) * sw02
  let st := Real.sqrt t2
  let st01 := (u + st)⁻¹
  let st12 := (st + 1)⁻¹
  let st012 := -(st01 * st12) * sw02
  let vu := v * u
  let y3 : T3R := { c0 := vu, c2 := v, c02 := sw02 * v }
  let m3 := buildMidM3R y3 LG UG VG
  let yw4 : T4R := { c1 := sw * v, c01 := sw01 * v, c12 := sw12 * v, c012 := sw012 * v }
  let yt4 : T4R := { c1 := st * v, c01 := st01 * v, c12 := st12 * v, c012 := st012 * v }
  let (mw12, mw012) := evalMidM4Bot2R m3 yw4 LG UG VG
  let (mt12, mt012) := evalMidM4Bot2R m3 yt4 LG UG VG
  let u3 := u2 * u
  let bsw02 := u2 * sw02 + 1
  let bsw01 := u2 * sw01 + sw
  let bsw012 := u2 * sw012 + sw12
  let bst01 := u2 * st01 + st
  let bst012 := u2 * st012 + st12
  let f1 := u3 * m3.midM.c02 + bsw02 * m3.midM.c2
  let phiW012 := (u3 * mw012 + bsw01 * mw12) + bsw012 * m3.midM.c2
  let phiT012 := (u3 * mt012 + bst01 * mt12) + bst012 * m3.midM.c2
  let z1 := (phiW012 + phiT012) * (1 / 8 : ℝ)
  let t1 := g0 - v * m3.midM.c2
  let t0 := u2 * (g0 - vu * m3.midM.c0)
  let lamTerm := ((sRho2 * v) * (omU * omU)) * z1
  let den := v * ((f1 * g0⁻¹) * (f1 * g0⁻¹))
  let e1 := z1 * ((t1 * alpha + t0 * (1 - alpha)) + lamTerm * Lam) - den * mu
  (z1, e1)

structure T3RSound (a : T3R) (Δ02 f0 f2 f02 : ℝ) : Prop where
  c0  : a.c0 = f0
  c2  : a.c2 = f2
  c02 : a.c02 = f02
  rel : f2 - f0 = f02 * Δ02

structure T4RSound (a : T4R) (Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 : ℝ) : Prop where
  c1   : a.c1 = f1
  c01  : a.c01 = f01
  c12  : a.c12 = f12
  c012 : a.c012 = f012
  r01  : f1 - f0 = f01 * Δ01
  r12  : f2 - f1 = f12 * Δ12
  r012 : f12 - f01 = f012 * Δ02

private lemma T3RSound.addConst {a : T3R} (c : ℝ) {Δ02 f0 f2 f02 : ℝ} (ha : T3RSound a Δ02 f0 f2 f02) :
    T3RSound (a.addConst c) Δ02 (f0 + c) (f2 + c) f02 :=
  ⟨by simp [T3R.addConst, ha.c0], by simp [T3R.addConst, ha.c2], ha.c02, by linarith [ha.rel]⟩

private lemma T3RSound.oneSub {a : T3R} {Δ02 f0 f2 f02 : ℝ} (ha : T3RSound a Δ02 f0 f2 f02) :
    T3RSound a.oneSub Δ02 (1 - f0) (1 - f2) (-f02) :=
  ⟨by simp [T3R.oneSub, ha.c0], by simp [T3R.oneSub, ha.c2], by simp [T3R.oneSub, ha.c02],
   by linarith [ha.rel]⟩

private lemma T3RSound.add {a b : T3R} {Δ02 f0 f2 f02 g0 g2 g02 : ℝ}
    (ha : T3RSound a Δ02 f0 f2 f02) (hb : T3RSound b Δ02 g0 g2 g02) :
    T3RSound (a.add b) Δ02 (f0 + g0) (f2 + g2) (f02 + g02) :=
  ⟨by simp [T3R.add, ha.c0, hb.c0], by simp [T3R.add, ha.c2, hb.c2],
   by simp [T3R.add, ha.c02, hb.c02], by linear_combination ha.rel + hb.rel⟩

private lemma T3RSound.scale {a : T3R} {k Δ02 f0 f2 f02 : ℝ} (ha : T3RSound a Δ02 f0 f2 f02) :
    T3RSound (a.scale k) Δ02 (f0 * k) (f2 * k) (f02 * k) :=
  ⟨by simp [T3R.scale, ha.c0], by simp [T3R.scale, ha.c2],
   by simp [T3R.scale, ha.c02], by linear_combination k * ha.rel⟩

private lemma T3RSound.mul {a b : T3R} {Δ02 f0 f2 f02 g0 g2 g02 : ℝ}
    (ha : T3RSound a Δ02 f0 f2 f02) (hb : T3RSound b Δ02 g0 g2 g02) :
    T3RSound (a.mul b) Δ02 (f0 * g0) (f2 * g2) (f0 * g02 + f02 * g2) :=
  ⟨by simp [T3R.mul, ha.c0, hb.c0], by simp [T3R.mul, ha.c2, hb.c2],
   by simp [T3R.mul, ha.c0, ha.c02, hb.c2, hb.c02],
   by linear_combination f0 * hb.rel + g2 * ha.rel⟩

private lemma T3RSound.sq {a : T3R} {Δ02 f0 f2 f02 : ℝ} (ha : T3RSound a Δ02 f0 f2 f02) :
    T3RSound a.sq Δ02 (f0 * f0) (f2 * f2) ((f0 + f2) * f02) :=
  ⟨by simp [T3R.sq, ha.c0], by simp [T3R.sq, ha.c2],
   by simp [T3R.sq, ha.c0, ha.c2, ha.c02], by linear_combination (f0 + f2) * ha.rel⟩

private lemma T3RSound.inv {a : T3R} {Δ02 f0 f2 f02 : ℝ} (ha : T3RSound a Δ02 f0 f2 f02)
    (hf0 : f0 ≠ 0) (hf2 : f2 ≠ 0) :
    T3RSound a.inv Δ02 f0⁻¹ f2⁻¹ (-f02 * f0⁻¹ * f2⁻¹) :=
  ⟨by simp [T3R.inv, ha.c0], by simp [T3R.inv, ha.c2],
   by simp [T3R.inv, ha.c0, ha.c2, ha.c02],
   by have h := ha.rel; field_simp [hf0, hf2]; linear_combination -h⟩

private lemma T3RSound.sqrt {a : T3R} {Δ02 f0 f2 f02 : ℝ} (ha : T3RSound a Δ02 f0 f2 f02)
    (hf0 : 0 ≤ f0) (hf2 : 0 ≤ f2) (hs : Real.sqrt f0 + Real.sqrt f2 ≠ 0) :
    T3RSound a.sqrt Δ02 (Real.sqrt f0) (Real.sqrt f2) (f02 * (Real.sqrt f0 + Real.sqrt f2)⁻¹) :=
  ⟨by simp [T3R.sqrt, ha.c0], by simp [T3R.sqrt, ha.c2],
   by simp [T3R.sqrt, ha.c0, ha.c2, ha.c02],
   by have h := ha.rel; have q0 := Real.mul_self_sqrt hf0; have q2 := Real.mul_self_sqrt hf2
      field_simp [hs]; linarith⟩

private lemma T4RSound.addConst {a : T4R} (c : ℝ) {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 : ℝ}
    (ha : T4RSound a Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012) :
    T4RSound (a.addConst c) Δ01 Δ12 Δ02 (f0 + c) (f2 + c) (f1 + c) f01 f12 f012 :=
  ⟨by simp [T4R.addConst, ha.c1], ha.c01, ha.c12, ha.c012,
   by linarith [ha.r01], by linarith [ha.r12], ha.r012⟩

private lemma T4RSound.oneSub {a : T4R} {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 : ℝ}
    (ha : T4RSound a Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012) :
    T4RSound a.oneSub Δ01 Δ12 Δ02 (1 - f0) (1 - f2) (1 - f1) (-f01) (-f12) (-f012) :=
  ⟨by simp [T4R.oneSub, ha.c1], by simp [T4R.oneSub, ha.c01],
   by simp [T4R.oneSub, ha.c12], by simp [T4R.oneSub, ha.c012],
   by linarith [ha.r01], by linarith [ha.r12], by linarith [ha.r012]⟩

private lemma T4RSound.add {a b : T4R} {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 g0 g2 g1 g01 g12 g012 : ℝ}
    (ha : T4RSound a Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hb : T4RSound b Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012) :
    T4RSound (a.add b) Δ01 Δ12 Δ02 (f0 + g0) (f2 + g2) (f1 + g1) (f01 + g01) (f12 + g12) (f012 + g012) :=
  ⟨by simp [T4R.add, ha.c1, hb.c1], by simp [T4R.add, ha.c01, hb.c01],
   by simp [T4R.add, ha.c12, hb.c12], by simp [T4R.add, ha.c012, hb.c012],
   by linear_combination ha.r01 + hb.r01, by linear_combination ha.r12 + hb.r12,
   by linear_combination ha.r012 + hb.r012⟩

private lemma T4RSound.scale {a : T4R} {k Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 : ℝ}
    (ha : T4RSound a Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012) :
    T4RSound (a.scale k) Δ01 Δ12 Δ02 (f0 * k) (f2 * k) (f1 * k) (f01 * k) (f12 * k) (f012 * k) :=
  ⟨by simp [T4R.scale, ha.c1], by simp [T4R.scale, ha.c01],
   by simp [T4R.scale, ha.c12], by simp [T4R.scale, ha.c012],
   by linear_combination k * ha.r01, by linear_combination k * ha.r12, by linear_combination k * ha.r012⟩

private lemma T4RSound.mul {a3 : T3R} {a4 : T4R} {b3 : T3R} {b4 : T4R}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 g0 g2 g02 g1 g01 g12 g012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12) (ha3 : T3RSound a3 Δ02 f0 f2 f02) (ha4 : T4RSound a4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hb3 : T3RSound b3 Δ02 g0 g2 g02) (hb4 : T4RSound b4 Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012) :
    T4RSound (T4R.mul a3 a4 b3 b4) Δ01 Δ12 Δ02 (f0 * g0) (f2 * g2) (f1 * g1)
      (f0 * g01 + f01 * g1) (f1 * g12 + f12 * g2) (f0 * g012 + f01 * g12 + f012 * g2) :=
  ⟨by simp [T4R.mul, ha4.c1, hb4.c1], by simp [T4R.mul, ha3.c0, ha4.c01, hb4.c1, hb4.c01],
   by simp [T4R.mul, ha4.c1, ha4.c12, hb3.c2, hb4.c12],
   by simp [T4R.mul, ha3.c0, ha4.c01, ha4.c012, hb3.c2, hb4.c12, hb4.c012],
   by linear_combination f0 * hb4.r01 + g1 * ha4.r01,
   by linear_combination f1 * hb4.r12 + g2 * ha4.r12,
   by have ha1 := ha4.r01; have ha3' := ha4.r012; have hb2 := hb4.r12; have hb3' := hb4.r012
      subst hΔ; linear_combination f0 * hb3' + g2 * ha3' + g12 * ha1 + f01 * hb2⟩

private lemma T4RSound.sq {a3 : T3R} {a4 : T4R}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12) (ha3 : T3RSound a3 Δ02 f0 f2 f02) (ha4 : T4RSound a4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012) :
    T4RSound (T4R.sq a3 a4) Δ01 Δ12 Δ02 (f0 * f0) (f2 * f2) (f1 * f1)
      ((f0 + f1) * f01) ((f1 + f2) * f12) ((f0 + f2) * f012 + f01 * f12) :=
  ⟨by simp [T4R.sq, ha4.c1], by simp [T4R.sq, ha3.c0, ha4.c1, ha4.c01],
   by simp [T4R.sq, ha4.c1, ha3.c2, ha4.c12],
   by simp [T4R.sq, ha3.c0, ha3.c2, ha4.c01, ha4.c12, ha4.c012],
   by linear_combination (f0 + f1) * ha4.r01,
   by linear_combination (f1 + f2) * ha4.r12,
   by have h1 := ha4.r01; have h2 := ha4.r12; have h3 := ha4.r012
      subst hΔ; linear_combination (f0 + f2) * h3 + f12 * h1 + f01 * h2⟩

private lemma T4RSound.inv {c4 : T4R} {i3 : T3R}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12) (hi3 : T3RSound i3 Δ02 f0⁻¹ f2⁻¹ (-f02 * f0⁻¹ * f2⁻¹))
    (hc4 : T4RSound c4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hf0 : f0 ≠ 0) (hf1 : f1 ≠ 0) (hf2 : f2 ≠ 0) :
    T4RSound (T4R.inv c4 i3) Δ01 Δ12 Δ02 f0⁻¹ f2⁻¹ f1⁻¹
      (-f01 * f0⁻¹ * f1⁻¹) (-f12 * f1⁻¹ * f2⁻¹)
      (-f0⁻¹ * (f01 * (-f12 * f1⁻¹ * f2⁻¹) + f012 * f2⁻¹)) :=
  ⟨by simp [T4R.inv, hc4.c1], by simp [T4R.inv, hc4.c01, hi3.c0, hc4.c1],
   by simp [T4R.inv, hc4.c12, hc4.c1, hi3.c2],
   by simp [T4R.inv, hi3.c0, hc4.c01, hc4.c12, hc4.c1, hi3.c2, hc4.c012],
   by have h := hc4.r01; field_simp [hf0, hf1]; linear_combination -h,
   by have h := hc4.r12; field_simp [hf1, hf2]; linear_combination -h,
   by have h1 := hc4.r01; have h2 := hc4.r12; have h3 := hc4.r012
      subst hΔ; field_simp [hf0, hf1, hf2]; linear_combination f12 * h1 + f01 * h2 - f1 * h3⟩

private lemma T4RSound.sqrt {c4 : T4R} {s3 : T3R} {inv02 : ℝ}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12)
    (hs3 : T3RSound s3 Δ02 (Real.sqrt f0) (Real.sqrt f2) (f02 * (Real.sqrt f0 + Real.sqrt f2)⁻¹))
    (hi02 : inv02 = (Real.sqrt f0 + Real.sqrt f2)⁻¹)
    (hc4 : T4RSound c4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hf0 : 0 ≤ f0) (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2)
    (hs01 : Real.sqrt f0 + Real.sqrt f1 ≠ 0) (hs12 : Real.sqrt f1 + Real.sqrt f2 ≠ 0)
    (hs02 : Real.sqrt f0 + Real.sqrt f2 ≠ 0) :
    T4RSound (T4R.sqrt c4 s3 inv02) Δ01 Δ12 Δ02
      (Real.sqrt f0) (Real.sqrt f2) (Real.sqrt f1)
      (f01 * (Real.sqrt f0 + Real.sqrt f1)⁻¹) (f12 * (Real.sqrt f1 + Real.sqrt f2)⁻¹)
      ((f012 - (f01 * (Real.sqrt f0 + Real.sqrt f1)⁻¹) * (f12 * (Real.sqrt f1 + Real.sqrt f2)⁻¹)) *
        (Real.sqrt f0 + Real.sqrt f2)⁻¹) :=
  ⟨by simp [T4R.sqrt, hc4.c1], by simp [T4R.sqrt, hc4.c01, hs3.c0, hc4.c1],
   by simp [T4R.sqrt, hc4.c12, hc4.c1, hs3.c2],
   by simp [T4R.sqrt, hc4.c012, hc4.c01, hc4.c12, hs3.c0, hs3.c2, hc4.c1, hi02],
   by have h := hc4.r01; have q0 := Real.mul_self_sqrt hf0; have q1 := Real.mul_self_sqrt hf1
      field_simp [hs01]; linarith,
   by have h := hc4.r12; have q1 := Real.mul_self_sqrt hf1; have q2 := Real.mul_self_sqrt hf2
      field_simp [hs12]; linarith,
   by have h1 := hc4.r01; have h2 := hc4.r12; have h3 := hc4.r012
      have q0 := Real.sq_sqrt hf0; have q1 := Real.sq_sqrt hf1; have q2 := Real.sq_sqrt hf2
      rw [← q0] at h1; rw [← q1] at h1 h2; rw [← q2] at h2
      subst hΔ; field_simp [hs01, hs12, hs02]
      linear_combination (Real.sqrt f0 + Real.sqrt f1) * (Real.sqrt f1 + Real.sqrt f2) * h3 -
        f12 * h1 - f01 * h2⟩

private lemma T4R.invBot2_sound {c4 : T4R} {i3 : T3R}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12) (hi3 : T3RSound i3 Δ02 f0⁻¹ f2⁻¹ (-f02 * f0⁻¹ * f2⁻¹))
    (hc4 : T4RSound c4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hf0 : f0 ≠ 0) (hf1 : f1 ≠ 0) (hf2 : f2 ≠ 0) :
    let i1 := f1⁻¹
    let i12 := (-f12 * i1) * f2⁻¹
    let i012 := -f0⁻¹ * (f01 * i12 + f012 * f2⁻¹)
    (T4R.invBot2 c4 i3).1 = i12 ∧ (T4R.invBot2 c4 i3).2 = i012 ∧
    f2⁻¹ - i1 = i12 * Δ12 ∧ i12 - (-f01 * f0⁻¹ * i1) = i012 * Δ02 := by
  refine ⟨by simp [T4R.invBot2, hc4.c12, hc4.c1, hi3.c2],
    by simp [T4R.invBot2, hi3.c0, hc4.c01, hc4.c12, hc4.c1, hi3.c2, hc4.c012], ?_, ?_⟩
  · have h := hc4.r12; field_simp [hf1, hf2]; linear_combination -h
  · have h1 := hc4.r01; have h2 := hc4.r12; have h3 := hc4.r012
    subst hΔ; field_simp [hf0, hf1, hf2]; linear_combination f12 * h1 + f01 * h2 - f1 * h3

private lemma T4R.mulBot2C_sound {a3 : T3R} {a4 : T4R} {b3c2 b4c12 b4c012 : ℝ}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 g0 g1 g01 g2 g12 g012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12) (ha3 : T3RSound a3 Δ02 f0 f2 f02)
    (ha4 : T4RSound a4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hb3 : b3c2 = g2) (hb12 : b4c12 = g12) (hb012 : b4c012 = g012)
    (hg12 : g2 - g1 = g12 * Δ12) (hg012 : g12 - g01 = g012 * Δ02) :
    (T4R.mulBot2C a3 a4 b3c2 b4c12 b4c012).1 = f1 * g12 + f12 * g2 ∧
    (T4R.mulBot2C a3 a4 b3c2 b4c12 b4c012).2 = (f0 * g012 + f01 * g12) + f012 * g2 ∧
    f2 * g2 - f1 * g1 = (f1 * g12 + f12 * g2) * Δ12 ∧
    (f1 * g12 + f12 * g2) - (f0 * g01 + f01 * g1) = ((f0 * g012 + f01 * g12) + f012 * g2) * Δ02 := by
  refine ⟨by simp [T4R.mulBot2C, ha4.c1, ha4.c12, hb3, hb12],
    by simp [T4R.mulBot2C, ha3.c0, ha4.c01, ha4.c012, hb3, hb12, hb012],
    by linear_combination f1 * hg12 + g2 * ha4.r12, ?_⟩
  have ha1 := ha4.r01; have ha3' := ha4.r012
  subst hΔ; linear_combination f0 * hg012 + g2 * ha3' + g12 * ha1 + f01 * hg12

private noncomputable def evalMidM4FullR (c3 : MidM3R) (y4 : T4R) (LG UG VG : ℝ) : T4R :=
  let gamma2 := T4R.oneSub (T4R.sq c3.y y4)
  let gamma := T4R.sqrt gamma2 c3.gamma c3.inv02Gam
  let inv1pg := T4R.inv (T4R.addConst gamma 1) c3.inv1pg
  let yg := T4R.mul c3.y y4 c3.gamma gamma
  let h := T4R.scale yg 2
  let h2 := T4R.sq c3.h h
  let lam := T4R.addConst (T4R.add (T4R.scale h UG) (T4R.scale h2 VG)) LG
  let eta := T4R.inv (T4R.addConst (T4R.mul c3.h h c3.lam lam) 1) c3.eta
  let gl := T4R.mul c3.gamma gamma c3.lam lam
  let yGL := T4R.add (T4R.scale y4 (LG + 1)) gl
  let u2vyg := T4R.addConst (T4R.scale yg (2 * VG)) UG
  let p1 := T4R.mul c3.yGL yGL c3.inv1pg inv1pg
  let p2 := T4R.mul c3.gamma2 gamma2 c3.u2vyg u2vyg
  let term := T4R.addConst
    (T4R.add (T4R.scale p1 2) (T4R.add (T4R.scale p2 (-4)) (T4R.scale gl (4 * LG)))) (-2)
  T4R.mul c3.eta eta c3.term term

private lemma evalMidM4Bot2R_eq (c3 : MidM3R) (y4 : T4R) (LG UG VG : ℝ) :
    evalMidM4Bot2R c3 y4 LG UG VG =
      ((evalMidM4FullR c3 y4 LG UG VG).c12, (evalMidM4FullR c3 y4 LG UG VG).c012) := by
  dsimp only [evalMidM4Bot2R, evalMidM4FullR]
  simp only [T4R.mul, T4R.mulBot2C, T4R.invBot2, T4R.inv, T4R.scale, T4R.add, T4R.addConst]

private lemma midM_dd_sound {c : CellIII} (hs : CellSaneIII c)
    {y3 : T3R} {y4 : T4R} {Δ01 Δ12 Δ02 y0 y2 y02 y1 y01 y12 y012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12)
    (hy3 : T3RSound y3 Δ02 y0 y2 y02)
    (hy4 : T4RSound y4 Δ01 Δ12 Δ02 y0 y2 y1 y01 y12 y012)
    (hy0a : 0 ≤ y0) (hy0b : y0 < 1) (hy1a : 0 ≤ y1) (hy1b : y1 < 1) (hy2a : 0 ≤ y2) (hy2b : y2 < 1) :
    let m3 := buildMidM3R y3 c.LG c.UG c.VG
    let (m12, m012) := evalMidM4Bot2R m3 y4 c.LG c.UG c.VG
    let M := midMReal c.LG c.UG c.VG
    ∃ (m01 : ℝ),
      m3.midM.c0 = M y0 ∧ m3.midM.c2 = M y2 ∧
      M y2 - M y0 = m3.midM.c02 * Δ02 ∧
      M y1 - M y0 = m01 * Δ01 ∧ M y2 - M y1 = m12 * Δ12 ∧ m12 - m01 = m012 * Δ02 := by
  have hlam := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hg : ∀ y : ℝ, 0 ≤ y → y < 1 →
      0 < 1 - y ^ 2 ∧ 0 < Real.sqrt (1 - y ^ 2) ∧ Real.sqrt (1 - y ^ 2) + 1 ≠ 0 ∧
      ((y * Real.sqrt (1 - y ^ 2)) * 2) *
        (((y * Real.sqrt (1 - y ^ 2)) * 2 * c.UG +
          ((y * Real.sqrt (1 - y ^ 2)) * 2 * ((y * Real.sqrt (1 - y ^ 2)) * 2)) * c.VG) + c.LG) + 1 ≠ 0 := by
    intro y hy_0 hy_1
    have h1y : 0 < 1 - y ^ 2 := by nlinarith
    have hsy : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr h1y
    have hhy0 : 0 ≤ 2 * y * Real.sqrt (1 - y ^ 2) := by positivity
    have hhy1 : 2 * y * Real.sqrt (1 - y ^ 2) ≤ 1 := by
      have : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt h1y.le
      nlinarith [sq_nonneg (y - Real.sqrt (1 - y ^ 2))]
    have hl := hlam _ hhy0 hhy1
    unfold lamIII at hl
    refine ⟨h1y, hsy, by positivity, ?_⟩
    have hl' : 0 ≤ (y * Real.sqrt (1 - y ^ 2) * 2) *
        ((y * Real.sqrt (1 - y ^ 2) * 2 * c.UG +
          y * Real.sqrt (1 - y ^ 2) * 2 * (y * Real.sqrt (1 - y ^ 2) * 2) * c.VG) + c.LG) := by
      have hl_eq : (y * Real.sqrt (1 - y ^ 2) * 2) *
          ((y * Real.sqrt (1 - y ^ 2) * 2 * c.UG +
            y * Real.sqrt (1 - y ^ 2) * 2 * (y * Real.sqrt (1 - y ^ 2) * 2) * c.VG) + c.LG) =
          (2 * y * Real.sqrt (1 - y ^ 2)) *
            (c.LG + (2 * y * Real.sqrt (1 - y ^ 2)) * (c.UG + (2 * y * Real.sqrt (1 - y ^ 2)) * c.VG)) := by
        ring
      rw [hl_eq]
      exact mul_nonneg (by positivity) hl.le
    linarith
  obtain ⟨h0a, h0b, h0c, h0d⟩ := hg y0 hy0a hy0b
  obtain ⟨h1a, h1b, h1c, h1d⟩ := hg y1 hy1a hy1b
  obtain ⟨h2a, h2b, h2c, h2d⟩ := hg y2 hy2a hy2b
  -- `T3RSound` for `buildMidM3R`:
  have s_g2 : T3RSound (T3R.oneSub (T3R.sq y3)) Δ02 (1 - y0 ^ 2) (1 - y2 ^ 2) (-((y0 + y2) * y02)) := by
    simpa [sq] using hy3.sq.oneSub
  have s_g := s_g2.sqrt h0a.le h2a.le (by positivity)
  have s_1g := (s_g.addConst 1).inv h0c h2c
  have s_yg := hy3.mul s_g
  have s_h := s_yg.scale (k := 2)
  have s_lam := (((s_h.scale (k := c.UG)).add (s_h.sq.scale (k := c.VG))).addConst c.LG)
  have s_eta := ((s_h.mul s_lam).addConst 1).inv h0d h2d
  have s_gl := s_g.mul s_lam
  have s_yGL := (hy3.scale (k := c.LG + 1)).add s_gl
  have s_u2 := ((s_yg.scale (k := 2 * c.VG)).addConst c.UG)
  have s_term := ((((s_yGL.mul s_1g).scale (k := 2)).add
    (((s_g2.mul s_u2).scale (k := -4)).add (s_gl.scale (k := 4 * c.LG)))).addConst (-2))
  have s_midM := s_eta.mul s_term
  -- `T4RSound` for `evalMidM4Bot2R`:
  have t_g2 : T4RSound (T4R.oneSub (T4R.sq y3 y4)) Δ01 Δ12 Δ02 (1 - y0 ^ 2) (1 - y2 ^ 2) (1 - y1 ^ 2)
      (-((y0 + y1) * y01)) (-((y1 + y2) * y12)) (-((y0 + y2) * y012 + y01 * y12)) := by
    simpa [sq] using (hy4.sq hΔ hy3).oneSub
  have h_inv02 : (T3R.sqrt (T3R.oneSub (T3R.sq y3))).c0 + (T3R.sqrt (T3R.oneSub (T3R.sq y3))).c2 =
      Real.sqrt (1 - y0 ^ 2) + Real.sqrt (1 - y2 ^ 2) := by
    rw [s_g.c0, s_g.c2]
  have t_g := T4RSound.sqrt hΔ s_g (congrArg Inv.inv h_inv02) t_g2 h0a.le h1a.le h2a.le
    (by positivity) (by positivity) (by positivity)
  have t_1g := T4RSound.inv hΔ s_1g (t_g.addConst 1) h0c h1c h2c
  have t_yg := T4RSound.mul hΔ hy3 hy4 s_g t_g
  have t_h := t_yg.scale (k := 2)
  have t_lam := (((t_h.scale (k := c.UG)).add ((t_h.sq hΔ s_h).scale (k := c.VG))).addConst c.LG)
  have t_eta := T4RSound.inv hΔ s_eta ((T4RSound.mul hΔ s_h t_h s_lam t_lam).addConst 1) h0d h1d h2d
  have t_gl := T4RSound.mul hΔ s_g t_g s_lam t_lam
  have t_yGL := (hy4.scale (k := c.LG + 1)).add t_gl
  have t_u2 := ((t_yg.scale (k := 2 * c.VG)).addConst c.UG)
  have t_p1 := T4RSound.mul hΔ s_yGL t_yGL s_1g t_1g
  have t_p2 := T4RSound.mul hΔ s_g2 t_g2 s_u2 t_u2
  have t_term := (((t_p1.scale (k := 2)).add ((t_p2.scale (k := -4)).add (t_gl.scale (k := 4 * c.LG)))).addConst (-2))
  have t_midM := T4RSound.mul hΔ s_eta t_eta s_term t_term
  have hm_eq0 : (buildMidM3R y3 c.LG c.UG c.VG).midM.c0 = midMReal c.LG c.UG c.VG y0 := by
    dsimp only [buildMidM3R]
    rw [s_midM.c0]; unfold midMReal; dsimp only
    rw [Real.sq_sqrt h0a.le]; ring
  have hm_eq2 : (buildMidM3R y3 c.LG c.UG c.VG).midM.c2 = midMReal c.LG c.UG c.VG y2 := by
    dsimp only [buildMidM3R]
    rw [s_midM.c2]; unfold midMReal; dsimp only
    rw [Real.sq_sqrt h2a.le]; ring
  have hm_eq1 : (evalMidM4FullR (buildMidM3R y3 c.LG c.UG c.VG) y4 c.LG c.UG c.VG).c1 =
      midMReal c.LG c.UG c.VG y1 := by
    dsimp only [evalMidM4FullR, buildMidM3R]
    rw [t_midM.c1]; unfold midMReal; dsimp only
    rw [Real.sq_sqrt h1a.le]; ring
  have hbot := evalMidM4Bot2R_eq (buildMidM3R y3 c.LG c.UG c.VG) y4 c.LG c.UG c.VG
  have hm_eq0' : (buildMidM3R y3 c.LG c.UG c.VG).midM.c0 = midMReal c.LG c.UG c.VG y0 := hm_eq0
  have hm_eq1' : (evalMidM4FullR (buildMidM3R y3 c.LG c.UG c.VG) y4 c.LG c.UG c.VG).c1 =
      midMReal c.LG c.UG c.VG y1 := hm_eq1
  have hm_eq2' : (buildMidM3R y3 c.LG c.UG c.VG).midM.c2 = midMReal c.LG c.UG c.VG y2 := hm_eq2
  dsimp only [evalMidM4FullR, buildMidM3R] at hm_eq0' hm_eq1' hm_eq2'
  have hm12_eq : (evalMidM4Bot2R (buildMidM3R y3 c.LG c.UG c.VG) y4 c.LG c.UG c.VG).1 =
      (evalMidM4FullR (buildMidM3R y3 c.LG c.UG c.VG) y4 c.LG c.UG c.VG).c12 :=
    congrArg Prod.fst hbot
  have hm012_eq : (evalMidM4Bot2R (buildMidM3R y3 c.LG c.UG c.VG) y4 c.LG c.UG c.VG).2 =
      (evalMidM4FullR (buildMidM3R y3 c.LG c.UG c.VG) y4 c.LG c.UG c.VG).c012 :=
    congrArg Prod.snd hbot
  dsimp only [evalMidM4FullR, buildMidM3R] at hm12_eq hm012_eq
  refine ⟨(evalMidM4FullR (buildMidM3R y3 c.LG c.UG c.VG) y4 c.LG c.UG c.VG).c01, hm_eq0, hm_eq2, ?_, ?_, ?_, ?_⟩
  · rw [← hm_eq0, ← hm_eq2]
    dsimp only [buildMidM3R]
    rw [s_midM.c0, s_midM.c2, s_midM.c02]
    exact s_midM.rel
  · dsimp only [evalMidM4FullR, buildMidM3R]
    have h1 := t_midM.r01
    rw [← t_midM.c1, hm_eq1', ← s_midM.c0, hm_eq0', ← t_midM.c01] at h1
    exact h1
  · have hr := t_midM.r12
    rw [← t_midM.c1, hm_eq1', ← s_midM.c2, hm_eq2', ← t_midM.c12, ← hm12_eq] at hr
    exact hr
  · dsimp only [evalMidM4FullR, buildMidM3R]
    have hr := t_midM.r012
    rw [← t_midM.c12, ← t_midM.c01, ← t_midM.c012, ← hm12_eq, ← hm012_eq] at hr
    exact hr

/-- Link `eval1R` to `(z1Real, e1Real)` on `0 ≤ u < 1`, `0 < v < 1`, `0 < d < 1/2`. -/
theorem eval1R_eq_real {c : CellIII} (hs : CellSaneIII c)
    {u v d : ℝ} (hd0 : c.d0 ≤ d) (hd1 : d ≤ c.d1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    eval1R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d =
      (z1Real c.LG c.UG c.VG u v d,
       e1Real c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d) := by
  have hd_pos : 0 < d := lt_of_lt_of_le hs.2.2.2.2.2.2.2.2.2.2.2.1 hd0
  have hd_lt : d < 1 / 2 := lt_of_le_of_lt hd1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd_om : 0 < 1 - d := by linarith
  set om := 1 - u ^ 2
  have hom : 0 < om := by nlinarith
  set w2 := u ^ 2 + d * om
  set t2 := 1 - d * om
  have hw0 : 0 ≤ w2 := by nlinarith
  have hw1 : w2 ≤ 1 := by nlinarith
  have ht0 : 0 ≤ t2 := by nlinarith
  have ht1 : t2 ≤ 1 := by nlinarith
  set sw := Real.sqrt w2
  set st := Real.sqrt t2
  have hsw_sq : sw ^ 2 = w2 := Real.sq_sqrt hw0
  have hst_sq : st ^ 2 = t2 := Real.sq_sqrt ht0
  have hsw_pos : 0 < sw := Real.sqrt_pos.mpr (by nlinarith)
  have hst_pos : 0 < st := Real.sqrt_pos.mpr (by nlinarith)
  have hsw_le : sw ≤ 1 := Real.sqrt_le_one.mpr hw1
  have hst_le : st ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hu1_ne : u + 1 ≠ 0 := by linarith
  have husw_ne : u + sw ≠ 0 := by linarith
  have hsw1_ne : sw + 1 ≠ 0 := by linarith
  have hust_ne : u + st ≠ 0 := by linarith
  have hst1_ne : st + 1 ≠ 0 := by linarith
  have hvu0 : 0 ≤ v * u := by positivity
  have hvu1 : v * u < 1 := by nlinarith
  have hvw0 : 0 ≤ sw * v := by positivity
  have hvw1 : sw * v < 1 := by nlinarith
  have hvt0 : 0 ≤ st * v := by positivity
  have hvt1 : st * v < 1 := by nlinarith
  let y3 : T3R := ⟨v * u, v, (u + 1)⁻¹ * v⟩
  let yw4 : T4R := ⟨sw * v, (u + sw)⁻¹ * v, (sw + 1)⁻¹ * v, (-((u + sw)⁻¹ * (sw + 1)⁻¹) * (u + 1)⁻¹) * v⟩
  let yt4 : T4R := ⟨st * v, (u + st)⁻¹ * v, (st + 1)⁻¹ * v, (-((u + st)⁻¹ * (st + 1)⁻¹) * (u + 1)⁻¹) * v⟩
  have hy3_s : T3RSound y3 om (v * u) v ((u + 1)⁻¹ * v) :=
    ⟨rfl, rfl, rfl, by field_simp [hu1_ne]; ring⟩
  have hsw_sq' : sw ^ 2 = u ^ 2 + d * (1 - u ^ 2) := hsw_sq
  have hst_sq' : st ^ 2 = 1 - d * (1 - u ^ 2) := hst_sq
  have hyw4_s : T4RSound yw4 (d * om) ((1 - d) * om) om (v * u) v
      (sw * v) ((u + sw)⁻¹ * v) ((sw + 1)⁻¹ * v) ((-((u + sw)⁻¹ * (sw + 1)⁻¹) * (u + 1)⁻¹) * v) :=
    ⟨rfl, rfl, rfl, rfl,
     by change sw * v - v * u = (u + sw)⁻¹ * v * (d * (1 - u ^ 2))
        field_simp [husw_ne]; linear_combination hsw_sq',
     by change v - sw * v = (sw + 1)⁻¹ * v * ((1 - d) * (1 - u ^ 2))
        field_simp [hsw1_ne]; linear_combination -hsw_sq',
     by field_simp [husw_ne, hsw1_ne, hu1_ne]; dsimp only [om]; ring⟩
  have hyt4_s : T4RSound yt4 ((1 - d) * om) (d * om) om (v * u) v
      (st * v) ((u + st)⁻¹ * v) ((st + 1)⁻¹ * v) ((-((u + st)⁻¹ * (st + 1)⁻¹) * (u + 1)⁻¹) * v) :=
    ⟨rfl, rfl, rfl, rfl,
     by change st * v - v * u = (u + st)⁻¹ * v * ((1 - d) * (1 - u ^ 2))
        field_simp [hust_ne]; linear_combination hst_sq',
     by change v - st * v = (st + 1)⁻¹ * v * (d * (1 - u ^ 2))
        field_simp [hst1_ne]; linear_combination -hst_sq',
     by field_simp [hust_ne, hst1_ne, hu1_ne]; dsimp only [om]; ring⟩
  obtain ⟨mw01, hmw0, hmw2, hmw02, hmw_r01, hmw_r12, hmw_r012⟩ :=
    midM_dd_sound hs (by ring) hy3_s hyw4_s hvu0 hvu1 hvw0 hvw1 hv0.le hv1
  obtain ⟨mt01, _, _, _, hmt_r01, hmt_r12, hmt_r012⟩ :=
    midM_dd_sound hs (by ring) hy3_s hyt4_s hvu0 hvu1 hvt0 hvt1 hv0.le hv1
  set M := midMReal c.LG c.UG c.VG
  set m3 := buildMidM3R y3 c.LG c.UG c.VG
  set mw := evalMidM4Bot2R m3 yw4 c.LG c.UG c.VG
  set mt := evalMidM4Bot2R m3 yt4 c.LG c.UG c.VG
  have hbw_mul : ∀ (w' sw' mw01' mw12' mw012' d01' d12' : ℝ),
      d01' + d12' = om →
      sw' ^ 2 = w' →
      w' - u ^ 2 = d01' →
      1 - w' = d12' →
      u + sw' ≠ 0 →
      sw' + 1 ≠ 0 →
      M (sw' * v) - M (v * u) = mw01' * d01' →
      M v - M (sw' * v) = mw12' * d12' →
      mw12' - mw01' = mw012' * om →
      let sw01' := (u + sw')⁻¹
      let sw12' := (sw' + 1)⁻¹
      let sw012' := -(sw01' * sw12') * (u + 1)⁻¹
      om * ((u * u * u) * mw012' + (u * u * sw01' + sw') * mw12' + (u * u * sw012' + sw12') * M v) *
        (d01' * d12') =
        d01' * (M v - w' * sw' * M (sw' * v)) - d12' * (w' * sw' * M (sw' * v) - u ^ 3 * M (v * u)) := by
    intro w' sw' mw01' mw12' mw012' d01' d12' hsum hsw2' h01' h12' h01ne h12ne hm01 hm12 hm012
    dsimp only
    have h01s : (sw' - u) = (u + sw')⁻¹ * d01' := by
      field_simp [h01ne]; linear_combination hsw2' + h01'
    have h12s : (1 - sw') = (sw' + 1)⁻¹ * d12' := by
      field_simp [h12ne]; linear_combination -hsw2' + h12'
    have h012s : (sw' + 1)⁻¹ - (u + sw')⁻¹ = (-( (u + sw')⁻¹ * (sw' + 1)⁻¹ ) * (u + 1)⁻¹) * om := by
      field_simp [h01ne, h12ne, hu1_ne]; dsimp only [om]; ring
    have b_id3 : T3RSound ⟨u * u, 1, 1⟩ om (u * u) 1 1 := ⟨rfl, rfl, rfl, by dsimp only [om]; ring⟩
    have b_id4 : T4RSound ⟨w', 1, 1, 0⟩ d01' d12' om (u * u) 1 w' 1 1 0 :=
      ⟨rfl, rfl, rfl, rfl, by linear_combination h01', by linear_combination h12', by ring⟩
    have s_3 : T3RSound ⟨u, 1, (u + 1)⁻¹⟩ om u 1 (u + 1)⁻¹ :=
      ⟨rfl, rfl, rfl, by field_simp [hu1_ne]; dsimp only [om]; ring⟩
    have s_4 : T4RSound ⟨sw', (u + sw')⁻¹, (sw' + 1)⁻¹, -((u + sw')⁻¹ * (sw' + 1)⁻¹) * (u + 1)⁻¹⟩
        d01' d12' om u 1 sw' (u + sw')⁻¹ (sw' + 1)⁻¹ (-((u + sw')⁻¹ * (sw' + 1)⁻¹) * (u + 1)⁻¹) :=
      ⟨rfl, rfl, rfl, rfl, h01s, h12s, h012s⟩
    have bs_4 := T4RSound.mul hsum.symm b_id3 b_id4 s_3 s_4
    have hM12 : M v - M (sw' * v) = mw12' * d12' := hm12
    have hM01 : M (sw' * v) - M (v * u) = mw01' * d01' := hm01
    have hM012 : mw12' - mw01' = mw012' * om := hm012
    have hr12' : 1 - w' * sw' = (w' * (sw' + 1)⁻¹ + 1) * d12' := by
      simpa [mul_assoc, one_mul, mul_one] using bs_4.r12
    have hr01' : w' * sw' - u ^ 3 = (u * u * (u + sw')⁻¹ + sw') * d01' := by
      have h := bs_4.r01
      linear_combination h
    have hr012' : (w' * (sw' + 1)⁻¹ + 1) - (u * u * (u + sw')⁻¹ + sw') =
        (u * u * (-((u + sw')⁻¹ * (sw' + 1)⁻¹) * (u + 1)⁻¹) + (sw' + 1)⁻¹) * om := by
      simpa [mul_assoc, one_mul, mul_one] using bs_4.r012
    have h1 : (M v - w' * sw' * M (sw' * v)) =
        (w' * sw' * mw12' + (w' * (sw' + 1)⁻¹ + 1) * M v) * d12' := by
      linear_combination w' * sw' * hM12 + M v * hr12'
    have h0 : (w' * sw' * M (sw' * v) - u ^ 3 * M (v * u)) =
        (u * u * u * mw01' + (u * u * (u + sw')⁻¹ + sw') * M (sw' * v)) * d01' := by
      linear_combination u * u * u * hM01 + M (sw' * v) * hr01'
    rw [h1, h0]
    linear_combination d01' * d12' * (-(u * u * u) * hM012 - (u * u * (u + sw')⁻¹ + sw') * hM12 -
      M v * hr012' - mw12' * hr01' - (u * u * (u + sw')⁻¹ + sw') * mw12' * hsum)
  have hbw_w := hbw_mul w2 sw mw01 mw.1 mw.2 (d * om) ((1 - d) * om) (by ring) hsw_sq
    (by dsimp only [w2]; ring) (by dsimp only [w2]; ring) husw_ne hsw1_ne hmw_r01 hmw_r12 hmw_r012
  have hbw_t := hbw_mul t2 st mt01 mt.1 mt.2 ((1 - d) * om) (d * om) (by ring) hst_sq
    (by dsimp only [t2]; ring) (by dsimp only [t2]; ring) hust_ne hst1_ne hmt_r01 hmt_r12 hmt_r012
  have h_sw' : Real.sqrt (u * u + d * (1 - u * u)) = sw := by simp only [← sq]; rfl
  have h_st' : Real.sqrt (1 - d * (1 - u * u)) = st := by simp only [← sq]; rfl
  have h_z1 : (eval1R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d).1 = z1Real c.LG c.UG c.VG u v d := by
    dsimp only [eval1R, z1Real]
    rw [h_sw', h_st']
    have h_m3' : buildMidM3R ⟨v * u, v, (u + 1)⁻¹ * v⟩ c.LG c.UG c.VG = m3 := rfl
    have h_mw' : evalMidM4Bot2R m3 ⟨sw * v, (u + sw)⁻¹ * v, (sw + 1)⁻¹ * v,
        -((u + sw)⁻¹ * (sw + 1)⁻¹) * (u + 1)⁻¹ * v⟩ c.LG c.UG c.VG = mw := rfl
    have h_mt' : evalMidM4Bot2R m3 ⟨st * v, (u + st)⁻¹ * v, (st + 1)⁻¹ * v,
        -((u + st)⁻¹ * (st + 1)⁻¹) * (u + 1)⁻¹ * v⟩ c.LG c.UG c.VG = mt := rfl
    rw [h_m3', h_mw', h_mt']
    have hw_z : Real.sqrt (u ^ 2 + d * (1 - u ^ 2)) = sw := rfl
    have ht_z : Real.sqrt (1 - d * (1 - u ^ 2)) = st := rfl
    rw [Real.sqrt_sq hu0, Real.sqrt_one, Real.sqrt_sq (Real.sqrt_nonneg _),
        Real.sqrt_sq (Real.sqrt_nonneg _), hw_z, ht_z]
    have hden : 8 * d * (1 - d) * om ^ 2 ≠ 0 := by positivity
    rw [hmw2]
    have hsum_wt : om * (((u * u * u * mw.2 + (u * u * (u + sw)⁻¹ + sw) * mw.1 +
        (u * u * (-((u + sw)⁻¹ * (sw + 1)⁻¹) * (u + 1)⁻¹) + (sw + 1)⁻¹) * M v) +
      (u * u * u * mt.2 + (u * u * (u + st)⁻¹ + st) * mt.1 +
        (u * u * (-((u + st)⁻¹ * (st + 1)⁻¹) * (u + 1)⁻¹) + (st + 1)⁻¹) * M v)) *
        (d * om * ((1 - d) * om))) =
        om * (M v + u ^ 3 * M (v * u) - w2 * sw * M (sw * v) - t2 * st * M (st * v)) := by
      linear_combination hbw_w + hbw_t
    have hsum_wt' := mul_left_cancel₀ hom.ne' hsum_wt
    have hsw_c : sw ^ 2 * sw = w2 * sw := by rw [hsw_sq]
    have hst_c : st ^ 2 * st = t2 * st := by rw [hst_sq]
    dsimp only [M] at hsum_wt' ⊢
    simp only [mul_one]
    rw [mul_comm v sw, mul_comm v st,
        show (Real.sqrt (u ^ 2 + d * (1 - u ^ 2))) ^ 2 = sw ^ 2 from rfl,
        show (Real.sqrt (1 - d * (1 - u ^ 2))) ^ 2 = st ^ 2 from rfl,
        hsw_c, hst_c, show 1 - u ^ 2 = om from rfl]
    rw [eq_div_iff hden]
    generalize midMReal c.LG c.UG c.VG v = Mv at hsum_wt' ⊢
    linear_combination hsum_wt'
  have hf1_eq : let f1 := (u * u * u) * m3.midM.c02 + (u * u * (u + 1)⁻¹ + 1) * m3.midM.c2
      f1 * om = M v - u ^ 3 * M (v * u) := by
    dsimp only
    rw [hmw2]
    have h_sw02 : 1 - u = (u + 1)⁻¹ * om := by field_simp [hu1_ne]; dsimp only [om]; ring
    dsimp only [om] at hmw02 h_sw02 ⊢
    linear_combination -u * u * u * hmw02 - u * u * M v * h_sw02
  have h_e1 : (eval1R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d).2 =
      e1Real c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d := by
    have hz1' := h_z1
    dsimp only [eval1R] at hz1' ⊢
    dsimp only [e1Real]
    rw [h_sw', h_st'] at hz1' ⊢
    have h_m3' : buildMidM3R { c0 := v * u, c2 := v, c02 := (u + 1)⁻¹ * v } c.LG c.UG c.VG = m3 := rfl
    rw [h_m3'] at hz1' ⊢
    have hf1' : (u * u * u * m3.midM.c02 + (u * u * (u + 1)⁻¹ + 1) * m3.midM.c2) =
        (M v - u ^ 3 * M (v * u)) / om := by
      rw [eq_div_iff hom.ne']; exact hf1_eq
    have hf1'' : (u * u * u * m3.midM.c02 + (u * u * (u + 1)⁻¹ + 1) * m3.midM.c2) =
        (M v - u ^ 3 * M (v * u)) / (1 - u ^ 2) := hf1'
    have hu2_sq : u * u = u ^ 2 := (sq u).symm
    rw [hu2_sq] at hf1'' ⊢
    have hf1_0 : ((u ^ 2 * u) * m3.midM.c02 + (u ^ 2 * (u + 1)⁻¹ + 1) * m3.midM.c2) =
        (M v - u ^ 3 * M (v * u)) / (1 - u ^ 2) := by
      simpa [sq] using hf1''
    rw [← hz1', hmw0, hf1_0, hmw2]
    ring
  exact Prod.ext h_z1 h_e1

/-! ### 4. Soundness of `eval1B` and `pred1Direct2D` -/

end MflConj39RegimeIIIS1Case1

namespace MflConj39RegimeIII

open MflKernelCert MflRegimeCertSound MflConj39RegimeIIIADSound MflConj39RegimeIIIS1Case1

private def T3B.Ok (a : T3B) : Prop := a.c0.ok = true ∧ a.c2.ok = true ∧ a.c02.ok = true
private def T4B.Ok (a : T4B) : Prop := a.c1.ok = true ∧ a.c01.ok = true ∧ a.c12.ok = true ∧ a.c012.ok = true
private def T4B.Bot2Ok (a : T4B) : Prop := a.c12.ok = true ∧ a.c012.ok = true
private lemma T4B.Ok.bot2 {a : T4B} (h : a.Ok) : a.Bot2Ok := ⟨h.2.2.1, h.2.2.2⟩

private lemma T3B.ok_addConst {a : T3B} {c : Ball48} (h : (a.addConst c).Ok) : a.Ok :=
  ⟨(bAdd_ok h.1).1, (bAdd_ok h.2.1).1, h.2.2⟩
private lemma T3B.ok_oneSub {a : T3B} (h : a.oneSub.Ok) : a.Ok :=
  ⟨(bSub_ok h.1).2, (bSub_ok h.2.1).2, bNeg_ok h.2.2⟩
private lemma T3B.ok_add {a b : T3B} (h : (a.add b).Ok) : a.Ok ∧ b.Ok :=
  ⟨⟨(bAdd_ok h.1).1, (bAdd_ok h.2.1).1, (bAdd_ok h.2.2).1⟩,
   ⟨(bAdd_ok h.1).2, (bAdd_ok h.2.1).2, (bAdd_ok h.2.2).2⟩⟩
private lemma T3B.ok_scale {a : T3B} {c : Ball48} (h : (a.scale c).Ok) : a.Ok :=
  ⟨(bMul_ok h.1).1, (bMul_ok h.2.1).1, (bMul_ok h.2.2).1⟩
private lemma T3B.ok_mul {a b : T3B} (h : (a.mul b).Ok) : a.Ok ∧ b.Ok :=
  ⟨⟨(bMul_ok h.1).1, (bMul_ok h.2.1).1, (bMul_ok (bAdd_ok h.2.2).2).1⟩,
   ⟨(bMul_ok h.1).2, (bMul_ok h.2.1).2, (bMul_ok (bAdd_ok h.2.2).1).2⟩⟩
private lemma T3B.ok_sq {a : T3B} (h : a.sq.Ok) : a.Ok :=
  ⟨bSq_ok h.1, bSq_ok h.2.1, (bMul_ok h.2.2).2⟩
private lemma T3B.ok_inv {a : T3B} (h : a.inv.Ok) : a.Ok :=
  ⟨bInv_ok h.1, bInv_ok h.2.1, bNeg_ok (bMul_ok (bMul_ok h.2.2).1).1⟩
private lemma T3B.ok_sqrt {a : T3B} (h : a.sqrt.1.Ok) : a.Ok :=
  ⟨bSqrt_ok h.1, bSqrt_ok h.2.1, (bMul_ok h.2.2).1⟩

private lemma T4B.ok_addConst {a : T4B} {c : Ball48} (h : (a.addConst c).Ok) : a.Ok :=
  ⟨(bAdd_ok h.1).1, h.2.1, h.2.2.1, h.2.2.2⟩
private lemma T4B.ok_oneSub {a : T4B} (h : a.oneSub.Ok) : a.Ok :=
  ⟨(bSub_ok h.1).2, bNeg_ok h.2.1, bNeg_ok h.2.2.1, bNeg_ok h.2.2.2⟩
private lemma T4B.ok_add {a b : T4B} (h : (a.add b).Ok) : a.Ok ∧ b.Ok :=
  ⟨⟨(bAdd_ok h.1).1, (bAdd_ok h.2.1).1, (bAdd_ok h.2.2.1).1, (bAdd_ok h.2.2.2).1⟩,
   ⟨(bAdd_ok h.1).2, (bAdd_ok h.2.1).2, (bAdd_ok h.2.2.1).2, (bAdd_ok h.2.2.2).2⟩⟩
private lemma T4B.ok_scale {a : T4B} {c : Ball48} (h : (a.scale c).Ok) : a.Ok :=
  ⟨(bMul_ok h.1).1, (bMul_ok h.2.1).1, (bMul_ok h.2.2.1).1, (bMul_ok h.2.2.2).1⟩
private lemma T4B.ok_mul {a3 : T3B} {a4 : T4B} {b3 : T3B} {b4 : T4B} (h : (T4B.mul a3 a4 b3 b4).Ok) :
    a4.Ok ∧ b4.Ok :=
  ⟨⟨(bMul_ok h.1).1, (bMul_ok (bAdd_ok h.2.1).2).1, (bMul_ok (bAdd_ok h.2.2.1).2).1,
    (bMul_ok (bAdd_ok h.2.2.2).2).1⟩,
   ⟨(bMul_ok h.1).2, (bMul_ok (bAdd_ok h.2.1).1).2, (bMul_ok (bAdd_ok h.2.2.1).1).2,
    (bMul_ok (bAdd_ok (bAdd_ok h.2.2.2).1).1).2⟩⟩
private lemma T4B.ok_sq {a3 : T3B} {a4 : T4B} (h : (T4B.sq a3 a4).Ok) : a4.Ok :=
  ⟨bSq_ok h.1, (bMul_ok h.2.1).2, (bMul_ok h.2.2.1).2, (bMul_ok (bAdd_ok h.2.2.2).1).2⟩
private lemma T4B.ok_inv {c4 : T4B} {i3 : T3B} (h : (T4B.inv c4 i3).Ok) : c4.Ok :=
  ⟨bInv_ok h.1, bNeg_ok (bMul_ok (bMul_ok h.2.1).1).1, bNeg_ok (bMul_ok (bMul_ok h.2.2.1).1).1,
   (bMul_ok (bAdd_ok (bMul_ok h.2.2.2).2).2).1⟩
private lemma T4B.ok_sqrt {c4 : T4B} {s3 : T3B} {inv02 : Ball48} (h : (T4B.sqrt c4 s3 inv02).Ok) : c4.Ok :=
  ⟨bSqrt_ok h.1, (bMul_ok h.2.1).1, (bMul_ok h.2.2.1).1, (bAdd_ok (bMul_ok h.2.2.2).1).1⟩
private lemma T4B.ok_addConst_bot2 {a : T4B} {c : Ball48} (h : (a.addConst c).Bot2Ok) : a.Bot2Ok := h
private lemma T4B.ok_add_bot2 {a b : T4B} (h : (a.add b).Bot2Ok) : a.Bot2Ok ∧ b.Bot2Ok :=
  ⟨⟨(bAdd_ok h.1).1, (bAdd_ok h.2).1⟩, ⟨(bAdd_ok h.1).2, (bAdd_ok h.2).2⟩⟩
private lemma T4B.ok_scale_bot2 {a : T4B} {c : Ball48} (h : (a.scale c).Bot2Ok) : a.Bot2Ok :=
  ⟨(bMul_ok h.1).1, (bMul_ok h.2).1⟩
private lemma T4B.ok_mul_bot2 {a3 : T3B} {a4 : T4B} {b3 : T3B} {b4 : T4B}
    (h : (T4B.mul a3 a4 b3 b4).Bot2Ok) : a4.Ok ∧ b4.Bot2Ok :=
  have ha1 := bAdd_ok h.1; have ha2 := bAdd_ok h.2; have ha2a := bAdd_ok ha2.1
  ⟨⟨(bMul_ok ha1.1).1, (bMul_ok ha2a.2).1, (bMul_ok ha1.2).1, (bMul_ok ha2.2).1⟩,
   ⟨(bMul_ok ha1.1).2, (bMul_ok ha2a.1).2⟩⟩
private lemma T4B.ok_inv_bot2 {c4 : T4B} {i3 : T3B} (h : (T4B.inv c4 i3).Bot2Ok) : c4.Ok :=
  ⟨bInv_ok (bMul_ok (bMul_ok h.1).1).2,
   (bMul_ok (bAdd_ok (bMul_ok h.2).2).1).1,
   bNeg_ok (bMul_ok (bMul_ok h.1).1).1,
   (bMul_ok (bAdd_ok (bMul_ok h.2).2).2).1⟩
private lemma T4B.ok_mulBot2 {a3 : T3B} {a4 : T4B} {b3 : T3B} {b4 : T4B}
    (h1 : (T4B.mulBot2 a3 a4 b3 b4).1.ok = true) (h2 : (T4B.mulBot2 a3 a4 b3 b4).2.ok = true) :
    a4.Ok ∧ b4.Bot2Ok ∧ a3.c0.ok = true ∧ b3.c2.ok = true := by
  have ha1 := bAdd_ok h1; have ha2 := bAdd_ok h2; have ha2a := bAdd_ok ha2.1
  exact ⟨⟨(bMul_ok ha1.1).1, (bMul_ok ha2a.2).1, (bMul_ok ha1.2).1, (bMul_ok ha2.2).1⟩,
   ⟨(bMul_ok ha1.1).2, (bMul_ok ha2a.1).2⟩,
   (bMul_ok ha2a.1).1, (bMul_ok ha1.2).2⟩

private def T3B.Contains (a : T3B) (r : T3R) : Prop :=
  a.c0.contains r.c0 ∧ a.c2.contains r.c2 ∧ a.c02.contains r.c02

private def T4B.Contains (a : T4B) (r : T4R) : Prop :=
  a.c1.contains r.c1 ∧ a.c01.contains r.c01 ∧ a.c12.contains r.c12 ∧ a.c012.contains r.c012

private def T4B.Bot2Contains (a : T4B) (r : T4R) : Prop :=
  a.c12.contains r.c12 ∧ a.c012.contains r.c012

private lemma T4B.Contains.bot2 {a : T4B} {r : T4R} (h : a.Contains r) : a.Bot2Contains r :=
  ⟨h.2.2.1, h.2.2.2⟩

private lemma T3B.Contains.addConst {a : T3B} {c : Ball48} {r : T3R} {k : ℝ}
    (ha : a.Contains r) (hc : c.contains k) (hok : (a.addConst c).Ok) :
    (a.addConst c).Contains (r.addConst k) :=
  ⟨bAdd_sound ha.1 hc hok.1, bAdd_sound ha.2.1 hc hok.2.1, ha.2.2⟩

private lemma T3B.Contains.oneSub {a : T3B} {r : T3R}
    (ha : a.Contains r) (hok : a.oneSub.Ok) : a.oneSub.Contains r.oneSub :=
  ⟨bSub_sound b1_contains ha.1 hok.1, bSub_sound b1_contains ha.2.1 hok.2.1,
   bNeg_sound ha.2.2 hok.2.2⟩

private lemma T3B.Contains.add {a b : T3B} {r s : T3R}
    (ha : a.Contains r) (hb : b.Contains s) (hok : (a.add b).Ok) :
    (a.add b).Contains (r.add s) :=
  ⟨bAdd_sound ha.1 hb.1 hok.1, bAdd_sound ha.2.1 hb.2.1 hok.2.1,
   bAdd_sound ha.2.2 hb.2.2 hok.2.2⟩

private lemma T3B.Contains.scale {a : T3B} {c : Ball48} {r : T3R} {k : ℝ}
    (ha : a.Contains r) (hc : c.contains k) (hok : (a.scale c).Ok) :
    (a.scale c).Contains (r.scale k) :=
  ⟨bMul_sound ha.1 hc hok.1, bMul_sound ha.2.1 hc hok.2.1, bMul_sound ha.2.2 hc hok.2.2⟩

private lemma T3B.Contains.mul {a b : T3B} {r s : T3R}
    (ha : a.Contains r) (hb : b.Contains s) (hok : (a.mul b).Ok) :
    (a.mul b).Contains (r.mul s) :=
  have h := bAdd_ok hok.2.2
  ⟨bMul_sound ha.1 hb.1 hok.1, bMul_sound ha.2.1 hb.2.1 hok.2.1,
   bAdd_sound (bMul_sound ha.1 hb.2.2 h.1) (bMul_sound ha.2.2 hb.2.1 h.2) hok.2.2⟩

private lemma T3B.Contains.sq {a : T3B} {r : T3R}
    (ha : a.Contains r) (hok : a.sq.Ok) : a.sq.Contains r.sq :=
  have h := bMul_ok hok.2.2
  ⟨bSq_sound ha.1 hok.1, bSq_sound ha.2.1 hok.2.1,
   bMul_sound (bAdd_sound ha.1 ha.2.1 h.1) ha.2.2 hok.2.2⟩

private lemma T3B.Contains.inv {a : T3B} {r : T3R}
    (ha : a.Contains r) (hok : a.inv.Ok) : a.inv.Contains r.inv :=
  have hi0 := bInv_sound ha.1 hok.1
  have hi2 := bInv_sound ha.2.1 hok.2.1
  have h1 := bMul_ok hok.2.2
  have h2 := bMul_ok h1.1
  ⟨hi0.2, hi2.2,
   bMul_sound (bMul_sound (bNeg_sound ha.2.2 h2.1) hi0.2 h1.1) hi2.2 hok.2.2⟩

private lemma T3B.Contains.sqrt {a : T3B} {r : T3R}
    (ha : a.Contains r) (hok : a.sqrt.1.Ok) :
    a.sqrt.1.Contains r.sqrt ∧ a.sqrt.2.contains (Real.sqrt r.c0 + Real.sqrt r.c2)⁻¹ :=
  have h1 := bMul_ok hok.2.2
  have hinv := h1.2
  have hsum := bInv_ok hinv
  have hsum_ok := bAdd_ok hsum
  have hs0 := bSqrt_sound ha.1 hsum_ok.1
  have hs2 := bSqrt_sound ha.2.1 hsum_ok.2
  have hinv_s := bInv_sound (bAdd_sound hs0.2 hs2.2 hsum) hinv
  ⟨⟨hs0.2, hs2.2, bMul_sound ha.2.2 hinv_s.2 hok.2.2⟩, hinv_s.2⟩

private lemma T4B.Contains.addConst {a : T4B} {c : Ball48} {r : T4R} {k : ℝ}
    (ha : a.Contains r) (hc : c.contains k) (hok : (a.addConst c).Ok) :
    (a.addConst c).Contains (r.addConst k) :=
  ⟨bAdd_sound ha.1 hc hok.1, ha.2.1, ha.2.2.1, ha.2.2.2⟩

private lemma T4B.Contains.add {a b : T4B} {r s : T4R}
    (ha : a.Contains r) (hb : b.Contains s) (hok : (a.add b).Ok) :
    (a.add b).Contains (r.add s) :=
  ⟨bAdd_sound ha.1 hb.1 hok.1, bAdd_sound ha.2.1 hb.2.1 hok.2.1,
   bAdd_sound ha.2.2.1 hb.2.2.1 hok.2.2.1, bAdd_sound ha.2.2.2 hb.2.2.2 hok.2.2.2⟩

private lemma T4B.Contains.oneSub {a : T4B} {r : T4R}
    (ha : a.Contains r) (hok : a.oneSub.Ok) : a.oneSub.Contains r.oneSub :=
  ⟨bSub_sound b1_contains ha.1 hok.1, bNeg_sound ha.2.1 hok.2.1,
   bNeg_sound ha.2.2.1 hok.2.2.1, bNeg_sound ha.2.2.2 hok.2.2.2⟩

private lemma T4B.Contains.scale {a : T4B} {c : Ball48} {r : T4R} {k : ℝ}
    (ha : a.Contains r) (hc : c.contains k) (hok : (a.scale c).Ok) :
    (a.scale c).Contains (r.scale k) :=
  ⟨bMul_sound ha.1 hc hok.1, bMul_sound ha.2.1 hc hok.2.1,
   bMul_sound ha.2.2.1 hc hok.2.2.1, bMul_sound ha.2.2.2 hc hok.2.2.2⟩

private lemma T4B.Contains.mul {a3 : T3B} {a4 : T4B} {b3 : T3B} {b4 : T4B}
    {r3 : T3R} {r4 : T4R} {s3 : T3R} {s4 : T4R}
    (ha3 : a3.c0.contains r3.c0) (ha4 : a4.Contains r4)
    (hb3 : b3.c2.contains s3.c2) (hb4 : b4.Contains s4)
    (hok : (T4B.mul a3 a4 b3 b4).Ok) :
    (T4B.mul a3 a4 b3 b4).Contains (T4R.mul r3 r4 s3 s4) :=
  have h01 := bAdd_ok hok.2.1
  have h12 := bAdd_ok hok.2.2.1
  have h012 := bAdd_ok hok.2.2.2
  have h012a := bAdd_ok h012.1
  ⟨bMul_sound ha4.1 hb4.1 hok.1,
   bAdd_sound (bMul_sound ha3 hb4.2.1 h01.1) (bMul_sound ha4.2.1 hb4.1 h01.2) hok.2.1,
   bAdd_sound (bMul_sound ha4.1 hb4.2.2.1 h12.1) (bMul_sound ha4.2.2.1 hb3 h12.2) hok.2.2.1,
   bAdd_sound (bAdd_sound (bMul_sound ha3 hb4.2.2.2 h012a.1) (bMul_sound ha4.2.1 hb4.2.2.1 h012a.2) h012.1)
     (bMul_sound ha4.2.2.2 hb3 h012.2) hok.2.2.2⟩

private lemma T4B.Contains.sq {a3 : T3B} {a4 : T4B} {r3 : T3R} {r4 : T4R}
    (ha3 : a3.c0.contains r3.c0 ∧ a3.c2.contains r3.c2) (ha4 : a4.Contains r4)
    (hok : (T4B.sq a3 a4).Ok) :
    (T4B.sq a3 a4).Contains (T4R.sq r3 r4) :=
  have h01 := bMul_ok hok.2.1
  have h12 := bMul_ok hok.2.2.1
  have h012 := bAdd_ok hok.2.2.2
  have h012a := bMul_ok h012.1
  ⟨bSq_sound ha4.1 hok.1,
   bMul_sound (bAdd_sound ha3.1 ha4.1 h01.1) ha4.2.1 hok.2.1,
   bMul_sound (bAdd_sound ha4.1 ha3.2 h12.1) ha4.2.2.1 hok.2.2.1,
   bAdd_sound (bMul_sound (bAdd_sound ha3.1 ha3.2 h012a.1) ha4.2.2.2 h012.1)
     (bMul_sound ha4.2.1 ha4.2.2.1 h012.2) hok.2.2.2⟩

private lemma T4B.Contains.inv {c4 : T4B} {i3 : T3B} {r4 : T4R} {i3R : T3R}
    (hc4 : c4.Contains r4) (hi3 : i3.c0.contains i3R.c0 ∧ i3.c2.contains i3R.c2)
    (hok : (T4B.inv c4 i3).Ok) :
    (T4B.inv c4 i3).Contains (T4R.inv r4 i3R) :=
  have hi1 := bInv_sound hc4.1 hok.1
  have h01 := bMul_ok hok.2.1
  have h01a := bMul_ok h01.1
  have h12 := bMul_ok hok.2.2.1
  have h12a := bMul_ok h12.1
  have h012 := bMul_ok hok.2.2.2
  have h012b := bAdd_ok h012.2
  have hc12 := bMul_sound (bMul_sound (bNeg_sound hc4.2.2.1 h12a.1) hi1.2 h12.1) hi3.2 hok.2.2.1
  ⟨hi1.2,
   bMul_sound (bMul_sound (bNeg_sound hc4.2.1 h01a.1) hi3.1 h01.1) hi1.2 hok.2.1,
   hc12,
   bMul_sound (bNeg_sound hi3.1 h012.1)
     (bAdd_sound (bMul_sound hc4.2.1 hc12 h012b.1) (bMul_sound hc4.2.2.2 hi3.2 h012b.2) h012.2) hok.2.2.2⟩

private lemma T4B.Contains.sqrt {c4 : T4B} {s3 : T3B} {inv02 : Ball48}
    {r4 : T4R} {s3R : T3R} {inv02R : ℝ}
    (hc4 : c4.Contains r4) (hs3 : s3.c0.contains s3R.c0 ∧ s3.c2.contains s3R.c2)
    (hinv02 : inv02.contains inv02R) (hok : (T4B.sqrt c4 s3 inv02).Ok) :
    (T4B.sqrt c4 s3 inv02).Contains (T4R.sqrt r4 s3R inv02R) := by
  have hs1 := bSqrt_sound hc4.1 hok.1
  have h01d := bDiv_ok hok.2.1
  have hs01 := bDiv_sound hc4.2.1 (bAdd_sound hs3.1 hs1.2 (bInv_ok h01d.2.1)) hok.2.1
  have h12d := bDiv_ok hok.2.2.1
  have hs12 := bDiv_sound hc4.2.2.1 (bAdd_sound hs1.2 hs3.2 (bInv_ok h12d.2.1)) hok.2.2.1
  have h012m := bMul_ok hok.2.2.2
  have h012s := bSub_ok h012m.1
  have hs012 := bMul_sound (bSub_sound hc4.2.2.2 (bMul_sound hs01.2 hs12.2 h012s.2) h012m.1) hinv02 hok.2.2.2
  refine ⟨hs1.2, ?_, ?_, ?_⟩
  · simpa [T4B.sqrt, T4R.sqrt, div_eq_mul_inv] using hs01.2
  · simpa [T4B.sqrt, T4R.sqrt, div_eq_mul_inv] using hs12.2
  · simpa [T4B.sqrt, T4R.sqrt, div_eq_mul_inv] using hs012

private lemma T4B.Bot2Contains.addConst {a : T4B} {c : Ball48} {r : T4R} {k : ℝ}
    (ha : a.Bot2Contains r) : (a.addConst c).Bot2Contains (r.addConst k) := ha

private lemma T4B.Bot2Contains.add {a b : T4B} {r s : T4R}
    (ha : a.Bot2Contains r) (hb : b.Bot2Contains s) (hok : (a.add b).Bot2Ok) :
    (a.add b).Bot2Contains (r.add s) :=
  ⟨bAdd_sound ha.1 hb.1 hok.1, bAdd_sound ha.2 hb.2 hok.2⟩

private lemma T4B.Bot2Contains.scale {a : T4B} {c : Ball48} {r : T4R} {k : ℝ}
    (ha : a.Bot2Contains r) (hc : c.contains k) (hok : (a.scale c).Bot2Ok) :
    (a.scale c).Bot2Contains (r.scale k) :=
  ⟨bMul_sound ha.1 hc hok.1, bMul_sound ha.2 hc hok.2⟩

private lemma T4B.Contains.mul_bot2 {a3 : T3B} {a4 : T4B} {b3 : T3B} {b4 : T4B}
    {r3 : T3R} {r4 : T4R} {s3 : T3R} {s4 : T4R}
    (ha3 : a3.c0.contains r3.c0) (ha4 : a4.Contains r4)
    (hb3 : b3.c2.contains s3.c2) (hb4 : b4.Bot2Contains s4)
    (hok : (T4B.mul a3 a4 b3 b4).Bot2Ok) :
    (T4B.mul a3 a4 b3 b4).Bot2Contains (T4R.mul r3 r4 s3 s4) :=
  have h12 := bAdd_ok hok.1
  have h012 := bAdd_ok hok.2
  have h012a := bAdd_ok h012.1
  ⟨bAdd_sound (bMul_sound ha4.1 hb4.1 h12.1) (bMul_sound ha4.2.2.1 hb3 h12.2) hok.1,
   bAdd_sound (bAdd_sound (bMul_sound ha3 hb4.2 h012a.1) (bMul_sound ha4.2.1 hb4.1 h012a.2) h012.1)
     (bMul_sound ha4.2.2.2 hb3 h012.2) hok.2⟩

private lemma T4B.Contains.inv_bot2 {c4 : T4B} {i3 : T3B} {r4 : T4R} {i3R : T3R}
    (hc4 : c4.Contains r4) (hi3 : i3.c0.contains i3R.c0 ∧ i3.c2.contains i3R.c2)
    (hok : (T4B.inv c4 i3).Bot2Ok) :
    (T4B.inv c4 i3).Bot2Contains (T4R.inv r4 i3R) :=
  have h12 := bMul_ok hok.1
  have h12a := bMul_ok h12.1
  have hi1 := bInv_sound hc4.1 h12a.2
  have h012 := bMul_ok hok.2
  have h012b := bAdd_ok h012.2
  have hc12 := bMul_sound (bMul_sound (bNeg_sound hc4.2.2.1 h12a.1) hi1.2 h12.1) hi3.2 hok.1
  ⟨hc12,
   bMul_sound (bNeg_sound hi3.1 h012.1)
     (bAdd_sound (bMul_sound hc4.2.1 hc12 h012b.1) (bMul_sound hc4.2.2.2 hi3.2 h012b.2) h012.2) hok.2⟩

private lemma T4B.Contains.mulBot2 {a3 : T3B} {a4 : T4B} {b3 : T3B} {b4 : T4B}
    {r3 : T3R} {r4 : T4R} {s3 : T3R} {s4 : T4R}
    (ha3 : a3.c0.contains r3.c0) (ha4 : a4.Contains r4)
    (hb3 : b3.c2.contains s3.c2) (hb4 : b4.Bot2Contains s4)
    (h1 : (T4B.mulBot2 a3 a4 b3 b4).1.ok = true)
    (h2 : (T4B.mulBot2 a3 a4 b3 b4).2.ok = true) :
    (T4B.mulBot2 a3 a4 b3 b4).1.contains (T4R.mul r3 r4 s3 s4).c12 ∧
    (T4B.mulBot2 a3 a4 b3 b4).2.contains (T4R.mul r3 r4 s3 s4).c012 :=
  have h12 := bAdd_ok h1
  have h012 := bAdd_ok h2
  have h012a := bAdd_ok h012.1
  ⟨bAdd_sound (bMul_sound ha4.1 hb4.1 h12.1) (bMul_sound ha4.2.2.1 hb3 h12.2) h1,
   bAdd_sound (bAdd_sound (bMul_sound ha3 hb4.2 h012a.1) (bMul_sound ha4.2.1 hb4.1 h012a.2) h012.1)
     (bMul_sound ha4.2.2.2 hb3 h012.2) h2⟩

end MflConj39RegimeIII

namespace MflConj39RegimeIIIS1Case1

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound
open MflConj39RegimeIIIADSound MflConj39RegimeIIIStep1
open QStab QStab.Sec9

private structure MidM3BSound (m3 : MidM3B) (m3R : MidM3R) (LG : ℝ) : Prop where
  y        : m3.y.Contains m3R.y
  gamma2   : m3.gamma2.Contains m3R.gamma2
  gamma    : m3.gamma.Contains m3R.gamma
  inv02Gam : m3.inv02Gam.contains m3R.inv02Gam
  inv1pg   : m3.inv1pg.Contains m3R.inv1pg
  h        : m3.h.Contains m3R.h
  lam      : m3.lam.Contains m3R.lam
  u2vyg    : m3.u2vyg.Contains m3R.u2vyg
  yGlam    : m3.yGlam.Contains (T3R.add m3R.y (T3R.mul m3R.gamma m3R.lam))
  yGL_eq   : m3R.yGL = T3R.add (T3R.scale m3R.y (LG + 1)) (T3R.mul m3R.gamma m3R.lam)
  eta      : m3.eta.Contains m3R.eta
  term     : m3.term.Contains m3R.term
  midM     : m3.midM.Contains m3R.midM

private lemma midM_term_eq (y g inv1pg lam u2vyg g2 : T3R) (LG : ℝ) :
    T3R.addConst (T3R.add (T3R.scale (T3R.mul y inv1pg) (2 * LG))
      (T3R.add (T3R.scale (T3R.mul g2 u2vyg) (-4))
        (T3R.add (T3R.scale (T3R.mul (T3R.add y (T3R.mul g lam)) inv1pg) 2)
                  (T3R.scale (T3R.mul g lam) (4 * LG))))) (-2) =
    T3R.addConst (T3R.add (T3R.scale (T3R.mul (T3R.add (T3R.scale y (LG + 1)) (T3R.mul g lam)) inv1pg) 2)
      (T3R.add (T3R.scale (T3R.mul g2 u2vyg) (-4)) (T3R.scale (T3R.mul g lam) (4 * LG)))) (-2) := by
  simp only [T3R.addConst, T3R.add, T3R.scale, T3R.mul]; congr 1 <;> ring

private lemma buildMidM3B_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {y3 : T3B} {y3R : T3R} (hy3 : y3.Contains y3R)
    (hok : (buildMidM3B y3 cp).midM.Ok) :
    MidM3BSound (buildMidM3B y3 cp) (buildMidM3R y3R c.LG c.UG c.VG) c.LG := by
  dsimp only [buildMidM3B, buildMidM3R]
  have hm3_eta_ok := (T3B.ok_mul hok).1
  have hm3_term_ok := (T3B.ok_mul hok).2
  have hm3_t1 := (T3B.ok_add (T3B.ok_addConst hm3_term_ok)).1
  have hm3_t2 := (T3B.ok_add (T3B.ok_addConst hm3_term_ok)).2
  have hm3_t3 := (T3B.ok_add hm3_t2).1
  have hm3_t4 := (T3B.ok_add hm3_t2).2
  have hm3_t4a := (T3B.ok_add hm3_t4).1
  have hm3_t4b := (T3B.ok_add hm3_t4).2
  have hm3_yinv := T3B.ok_mul (T3B.ok_scale hm3_t1)
  have hm3_yg_inv := T3B.ok_mul (T3B.ok_scale hm3_t4a)
  have hm3_inv1pg_ok := hm3_yg_inv.2
  have hm3_yGlam_ok := hm3_yg_inv.1
  have hm3_glam_ok := (T3B.ok_add hm3_yGlam_ok).2
  have hm3_gam_ok := (T3B.ok_mul hm3_glam_ok).1
  have hm3_lam_ok := (T3B.ok_mul hm3_glam_ok).2
  have hm3_gam2_ok := T3B.ok_sqrt hm3_gam_ok
  have hm3_u2vyg_ok := (T3B.ok_mul (T3B.ok_scale hm3_t3)).2
  have hm3_lam_a := T3B.ok_add (T3B.ok_addConst hm3_lam_ok)
  have hm3_h_ok := T3B.ok_scale hm3_lam_a.1
  have hm3_h2_ok := T3B.ok_scale hm3_lam_a.2
  have hm3_yg_ok := T3B.ok_scale hm3_h_ok
  have hm3_eta_hl := T3B.ok_addConst (T3B.ok_inv hm3_eta_ok)
  have sg2 := (hy3.sq (T3B.ok_oneSub hm3_gam2_ok)).oneSub hm3_gam2_ok
  have sg := sg2.sqrt hm3_gam_ok
  have s1g := (sg.1.addConst b1_contains (T3B.ok_inv hm3_inv1pg_ok)).inv hm3_inv1pg_ok
  have syg := hy3.mul sg.1 hm3_yg_ok
  have sh := syg.scale b2_contains hm3_h_ok
  have slam := ((sh.scale hcp.UG hm3_lam_a.1).add ((sh.sq hm3_h2_ok).scale hcp.VG hm3_lam_a.2)
    (T3B.ok_addConst hm3_lam_ok)).addConst hcp.LG hm3_lam_ok
  have seta := ((sh.mul slam hm3_eta_hl).addConst b1_contains (T3B.ok_inv hm3_eta_ok)).inv hm3_eta_ok
  have sgl := sg.1.mul slam hm3_glam_ok
  have syGlam := hy3.add sgl hm3_yGlam_ok
  have su2 := (syg.scale hcp.twoVG (T3B.ok_addConst hm3_u2vyg_ok)).addConst hcp.UG hm3_u2vyg_ok
  have sterm_B := (((hy3.mul s1g (T3B.ok_scale hm3_t1)).scale hcp.twoLG hm3_t1).add
      (((sg2.mul su2 (T3B.ok_scale hm3_t3)).scale bm4_contains hm3_t3).add
        (((syGlam.mul s1g (T3B.ok_scale hm3_t4a)).scale b2_contains hm3_t4a).add
          (sgl.scale hcp.fourLG hm3_t4b) hm3_t4) hm3_t2) (T3B.ok_addConst hm3_term_ok)).addConst bm2_contains hm3_term_ok
  have sterm : _ := (midM_term_eq _ _ _ _ _ _ c.LG) ▸ sterm_B
  exact ⟨hy3, sg2, sg.1, sg.2, s1g, sh, slam, su2, syGlam, rfl, seta, sterm, seta.mul sterm hok⟩

private lemma midM4_bot2_eq
    (m3y m3g m3lam m3g2 m3u2 m3inv m3eta m3term : T3R)
    (y4 g4 lam4 g24 u24 : T4R) (LG : ℝ) :
    let t1g := T4R.inv (g4.addConst 1) m3inv
    let b1g := T4R.invBot2 (g4.addConst 1) m3inv
    let gl := T4R.mul m3g g4 m3lam lam4
    let yGlam3 := T3R.add m3y (T3R.mul m3g m3lam)
    let yGlam4 := T4R.add y4 gl
    let yGL3 := T3R.add (T3R.scale m3y (LG + 1)) (T3R.mul m3g m3lam)
    let yGL4 := T4R.add (y4.scale (LG + 1)) gl
    let h4 := ((y4.scale (LG + 1)).add gl)
    let p1 := T4R.mulBot2C yGL3 yGL4 m3inv.c2 b1g.1 b1g.2
    let p2 := T4R.mulBot2C m3g2 g24 m3u2.c2 u24.c12 u24.c012
    let term12 := p1.1 * 2 + (p2.1 * (-4) + gl.c12 * (4 * LG))
    let term012 := p1.2 * 2 + (p2.2 * (-4) + gl.c012 * (4 * LG))
    let bot := T4R.mulBot2C m3eta h4 m3term.c2 term12 term012
    ∀ (eta4 : T4R),
    let term4 := T4R.addConst (T4R.add (T4R.scale (T4R.mul m3y y4 m3inv t1g) (2 * LG))
      (T4R.add (T4R.scale (T4R.mul m3g2 g24 m3u2 u24) (-4))
        (T4R.add (T4R.scale (T4R.mul yGlam3 yGlam4 m3inv t1g) 2) (T4R.scale gl (4 * LG))))) (-2)
    (T4R.mul m3eta eta4 m3term term4).c12 =
      (T4R.mulBot2C m3eta eta4 m3term.c2 term12 term012).1 ∧
    (T4R.mul m3eta eta4 m3term term4).c012 =
      (T4R.mulBot2C m3eta eta4 m3term.c2 term12 term012).2 := by
  intro t1g b1g gl yGlam3 yGlam4 yGL3 yGL4 h4 p1 p2 term12 term012 bot eta4 term4
  dsimp only [t1g, b1g, gl, yGlam3, yGlam4, yGL3, yGL4, p1, p2, term12, term012, term4]
  simp only [T4R.mul, T4R.mulBot2C, T4R.invBot2, T4R.inv, T4R.scale, T4R.add, T4R.addConst,
    T3R.add, T3R.scale, T3R.mul]
  exact ⟨by ring, by ring⟩

private lemma evalMidM4Bot2B_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {m3 : MidM3B} {m3R : MidM3R} (hm3 : MidM3BSound m3 m3R c.LG)
    {y4 : T4B} {y4R : T4R} (hy4 : y4.Contains y4R)
    (h1 : (evalMidM4Bot2B m3 y4 cp).1.ok = true)
    (h2 : (evalMidM4Bot2B m3 y4 cp).2.ok = true) :
    (evalMidM4Bot2B m3 y4 cp).1.contains (evalMidM4Bot2R m3R y4R c.LG c.UG c.VG).1 ∧
    (evalMidM4Bot2B m3 y4 cp).2.contains (evalMidM4Bot2R m3R y4R c.LG c.UG c.VG).2 := by
  dsimp only [evalMidM4Bot2B, evalMidM4Bot2R] at h1 h2 ⊢
  have hb := T4B.ok_mulBot2 h1 h2
  have heta_ok := hb.1
  have hterm_ok := hb.2.1
  have ht1 := (T4B.ok_add_bot2 (T4B.ok_addConst_bot2 hterm_ok)).1
  have ht2 := (T4B.ok_add_bot2 (T4B.ok_addConst_bot2 hterm_ok)).2
  have ht3 := (T4B.ok_add_bot2 ht2).1
  have ht4 := (T4B.ok_add_bot2 ht2).2
  have ht4a := (T4B.ok_add_bot2 ht4).1
  have ht4b := (T4B.ok_add_bot2 ht4).2
  have hyinv := T4B.ok_mul_bot2 (T4B.ok_scale_bot2 ht1)
  have hyg_inv := T4B.ok_mul_bot2 (T4B.ok_scale_bot2 ht4a)
  have hinv1pg_ok := hyg_inv.2
  have hyGlam_ok := hyg_inv.1
  have hglam_ok := (T4B.ok_add hyGlam_ok).2
  have hgam_ok := (T4B.ok_mul hglam_ok).1
  have hlam_ok := (T4B.ok_mul hglam_ok).2
  have hgam2_ok := T4B.ok_sqrt hgam_ok
  have hu2vyg_ok := (T4B.ok_mul_bot2 (T4B.ok_scale_bot2 ht3)).2
  have hlam_a := T4B.ok_add (T4B.ok_addConst hlam_ok)
  have hh_ok := T4B.ok_scale hlam_a.1
  have hh2_ok := T4B.ok_scale hlam_a.2
  have hyg_ok := T4B.ok_scale hh_ok
  have heta_hl := T4B.ok_addConst (T4B.ok_inv heta_ok)
  have tg2 := (hy4.sq ⟨hm3.y.1, hm3.y.2.1⟩ (T4B.ok_oneSub hgam2_ok)).oneSub hgam2_ok
  have tg := tg2.sqrt ⟨hm3.gamma.1, hm3.gamma.2.1⟩ hm3.inv02Gam hgam_ok
  have t1g := (tg.addConst b1_contains (T4B.ok_inv_bot2 hinv1pg_ok)).inv_bot2 ⟨hm3.inv1pg.1, hm3.inv1pg.2.1⟩ hinv1pg_ok
  have tyg := T4B.Contains.mul hm3.y.1 hy4 hm3.gamma.2.1 tg hyg_ok
  have th := tyg.scale b2_contains hh_ok
  have tlam := ((th.scale hcp.UG hlam_a.1).add
    ((th.sq ⟨hm3.h.1, hm3.h.2.1⟩ hh2_ok).scale hcp.VG hlam_a.2)
    (T4B.ok_addConst hlam_ok)).addConst hcp.LG hlam_ok
  have teta := ((T4B.Contains.mul hm3.h.1 th hm3.lam.2.1 tlam heta_hl).addConst b1_contains (T4B.ok_inv heta_ok)).inv
    ⟨hm3.eta.1, hm3.eta.2.1⟩ heta_ok
  have tgl := T4B.Contains.mul hm3.gamma.1 tg hm3.lam.2.1 tlam hglam_ok
  have tyGlam := hy4.add tgl hyGlam_ok
  have tu2 := (tyg.bot2.scale hcp.twoVG (T4B.ok_addConst_bot2 hu2vyg_ok)).addConst (c := cp.UG) (k := c.UG)
  have tp1 := T4B.Contains.mul_bot2 hm3.y.1 hy4 hm3.inv1pg.2.1 t1g (T4B.ok_scale_bot2 ht1)
  have tp2 := T4B.Contains.mul_bot2 hm3.gamma2.1 tg2 hm3.u2vyg.2.1 tu2 (T4B.ok_scale_bot2 ht3)
  have tp3 := T4B.Contains.mul_bot2 hm3.yGlam.1 tyGlam hm3.inv1pg.2.1 t1g (T4B.ok_scale_bot2 ht4a)
  have tterm := ((tp1.scale hcp.twoLG ht1).add
    (((tp2.scale bm4_contains ht3).add
      ((tp3.scale b2_contains ht4a).add (tgl.bot2.scale hcp.fourLG ht4b) ht4) ht2))
    (T4B.ok_addConst_bot2 hterm_ok)).addConst (c := bm2) (k := -2)
  have hmul := T4B.Contains.mulBot2 hm3.eta.1 teta hm3.term.2.1 tterm h1 h2
  let g24R := T4R.oneSub (T4R.sq m3R.y y4R)
  let g4R := T4R.sqrt g24R m3R.gamma m3R.inv02Gam
  let yg4R := T4R.mul m3R.y y4R m3R.gamma g4R
  let h4R := T4R.scale yg4R 2
  let lam4R := T4R.addConst (T4R.add (T4R.scale h4R c.UG) (T4R.scale (T4R.sq m3R.h h4R) c.VG)) c.LG
  let u24R := T4R.addConst (T4R.scale yg4R (2 * c.VG)) c.UG
  let eta4R := T4R.inv (T4R.addConst (T4R.mul m3R.h h4R m3R.lam lam4R) 1) m3R.eta
  have heq := midM4_bot2_eq m3R.y m3R.gamma m3R.lam m3R.gamma2 m3R.u2vyg m3R.inv1pg m3R.eta m3R.term
    y4R g4R lam4R g24R u24R c.LG eta4R
  rw [hm3.yGL_eq, ← heq.1, ← heq.2]
  exact hmul

private lemma buildMidM3B_y_ok {y3 : T3B} {cp : CP} (h : (buildMidM3B y3 cp).midM.Ok) : y3.Ok :=
  (T3B.ok_mul (T3B.ok_scale (T3B.ok_add (T3B.ok_addConst (T3B.ok_mul h).2)).1)).1

private lemma evalMidM4Bot2B_y4_ok {m3 : MidM3B} {y4 : T4B} {cp : CP}
    (h1 : (evalMidM4Bot2B m3 y4 cp).1.ok = true)
    (h2 : (evalMidM4Bot2B m3 y4 cp).2.ok = true) : y4.Ok := by
  dsimp only [evalMidM4Bot2B] at h1 h2
  have hb := T4B.ok_mulBot2 h1 h2
  have h_h := (T4B.ok_mul (T4B.ok_addConst (T4B.ok_inv hb.1))).1
  have h_yg := T4B.ok_scale h_h
  exact (T4B.ok_mul h_yg).1

private structure Eval1RootsSound (bu bv bd : Ball48) (u v d : ℝ) : Prop where
  u2    : (bSq bu).contains (u * u)
  omU   : (bSub b1 (bSq bu)).contains (1 - u * u)
  dOmU  : (bMul bd (bSub b1 (bSq bu))).contains (d * (1 - u * u))
  sw    : (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))).contains (Real.sqrt (u * u + d * (1 - u * u)))
  st    : (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))).contains (Real.sqrt (1 - d * (1 - u * u)))
  sw01  : (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))))).contains ((u + Real.sqrt (u * u + d * (1 - u * u)))⁻¹)
  sw02  : (bInv (bAdd bu b1)).contains ((u + 1)⁻¹)
  sw12  : (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)).contains ((Real.sqrt (u * u + d * (1 - u * u)) + 1)⁻¹)
  sw012 : (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu)))))))
            (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1))))
            (bInv (bAdd bu b1))).contains
            (-((u + Real.sqrt (u * u + d * (1 - u * u)))⁻¹ * (Real.sqrt (u * u + d * (1 - u * u)) + 1)⁻¹) * (u + 1)⁻¹)
  st01  : (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))))).contains ((u + Real.sqrt (1 - d * (1 - u * u)))⁻¹)
  st12  : (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1)).contains ((Real.sqrt (1 - d * (1 - u * u)) + 1)⁻¹)
  st012 : (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu)))))))
            (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1))))
            (bInv (bAdd bu b1))).contains
            (-((u + Real.sqrt (1 - d * (1 - u * u)))⁻¹ * (Real.sqrt (1 - d * (1 - u * u)) + 1)⁻¹) * (u + 1)⁻¹)
  vu    : (bMul bv bu).contains (v * u)

private lemma eval1B_roots_sound {bu bv bd : Ball48} {u v d : ℝ}
    (hu : bu.contains u) (hv : bv.contains v) (hd : bd.contains d)
    (hsw012_ok : (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu)))))))
      (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))).ok = true)
    (hst012_ok : (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu)))))))
      (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))).ok = true)
    (hvu_ok : (bMul bv bu).ok = true) :
    Eval1RootsSound bu bv bd u v d := by
  have hsw012_m1 := bMul_ok hsw012_ok
  have hsw02_ok := hsw012_m1.2
  have hsw0112 := bMul_ok (bNeg_ok hsw012_m1.1)
  have hsw01_ok := hsw0112.1
  have hsw12_ok := hsw0112.2
  have hsw_ok := (bAdd_ok (bInv_ok hsw01_ok)).2
  have hw2_add := bAdd_ok (bSqrt_ok hsw_ok)
  have hu2_ok := hw2_add.1
  have hdOmU_ok := hw2_add.2
  have homU_ok := (bMul_ok hdOmU_ok).2
  have hst012_m1 := bMul_ok hst012_ok
  have hst0112 := bMul_ok (bNeg_ok hst012_m1.1)
  have hst01_ok := hst0112.1
  have hst12_ok := hst0112.2
  have hst_ok := (bAdd_ok (bInv_ok hst01_ok)).2
  have su2 := bSq_sound hu hu2_ok
  have somU := bSub_sound b1_contains su2 homU_ok
  have sdOmU := bMul_sound hd somU hdOmU_ok
  have sw2 := bAdd_sound su2 sdOmU (bSqrt_ok hsw_ok)
  have st2 := bSub_sound b1_contains sdOmU (bSqrt_ok hst_ok)
  have ssw := (bSqrt_sound sw2 hsw_ok).2
  have sst := (bSqrt_sound st2 hst_ok).2
  have ssw01 := (bInv_sound (bAdd_sound hu ssw (bInv_ok hsw01_ok)) hsw01_ok).2
  have ssw02 := (bInv_sound (bAdd_sound hu b1_contains (bInv_ok hsw02_ok)) hsw02_ok).2
  have ssw12 := (bInv_sound (bAdd_sound ssw b1_contains (bInv_ok hsw12_ok)) hsw12_ok).2
  have ssw012 := bMul_sound (bNeg_sound (bMul_sound ssw01 ssw12 (bNeg_ok hsw012_m1.1)) hsw012_m1.1) ssw02 hsw012_ok
  have sst01 := (bInv_sound (bAdd_sound hu sst (bInv_ok hst01_ok)) hst01_ok).2
  have sst12 := (bInv_sound (bAdd_sound sst b1_contains (bInv_ok hst12_ok)) hst12_ok).2
  have sst012 := bMul_sound (bNeg_sound (bMul_sound sst01 sst12 (bNeg_ok hst012_m1.1)) hst012_m1.1) ssw02 hst012_ok
  have svu := bMul_sound hv hu hvu_ok
  exact ⟨su2, somU, sdOmU, ssw, sst, ssw01, ssw02, ssw12, ssw012, sst01, sst12, sst012, svu⟩

private lemma eval1B_mid_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {bu bv bd : Ball48} {u v d : ℝ}
    (hv : bv.contains v) (hr : Eval1RootsSound bu bv bd u v d)
    (hm3_ok : (buildMidM3B { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv } cp).midM.Ok)
    (hmw_ok1 : (evalMidM4Bot2B (buildMidM3B { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv } cp)
      { c1 := bMul (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) bv
      , c01 := bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))))) bv
      , c12 := bMul (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)) bv
      , c012 := bMul (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu)))))))
          (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))) bv } cp).1.ok = true)
    (hmw_ok2 : (evalMidM4Bot2B (buildMidM3B { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv } cp)
      { c1 := bMul (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) bv
      , c01 := bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))))) bv
      , c12 := bMul (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)) bv
      , c012 := bMul (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu)))))))
          (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))) bv } cp).2.ok = true)
    (hmt_ok1 : (evalMidM4Bot2B (buildMidM3B { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv } cp)
      { c1 := bMul (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) bv
      , c01 := bMul (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))))) bv
      , c12 := bMul (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1)) bv
      , c012 := bMul (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu)))))))
          (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))) bv } cp).1.ok = true)
    (hmt_ok2 : (evalMidM4Bot2B (buildMidM3B { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv } cp)
      { c1 := bMul (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) bv
      , c01 := bMul (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))))) bv
      , c12 := bMul (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1)) bv
      , c012 := bMul (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu)))))))
          (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))) bv } cp).2.ok = true) :
    let sw := Real.sqrt (u * u + d * (1 - u * u))
    let sw01 := (u + sw)⁻¹
    let sw02 := (u + 1)⁻¹
    let sw12 := (sw + 1)⁻¹
    let sw012 := -(sw01 * sw12) * sw02
    let st := Real.sqrt (1 - d * (1 - u * u))
    let st01 := (u + st)⁻¹
    let st12 := (st + 1)⁻¹
    let st012 := -(st01 * st12) * sw02
    let y3R : T3R := { c0 := v * u, c2 := v, c02 := sw02 * v }
    let m3R := buildMidM3R y3R c.LG c.UG c.VG
    let yw4R : T4R := { c1 := sw * v, c01 := sw01 * v, c12 := sw12 * v, c012 := sw012 * v }
    let yt4R : T4R := { c1 := st * v, c01 := st01 * v, c12 := st12 * v, c012 := st012 * v }
    let y3B : T3B := { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv }
    let m3B := buildMidM3B y3B cp
    let yw4B : T4B :=
      { c1 := bMul (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) bv
      , c01 := bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))))) bv
      , c12 := bMul (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)) bv
      , c012 := bMul (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu)))))))
          (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))) bv }
    let yt4B : T4B :=
      { c1 := bMul (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) bv
      , c01 := bMul (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))))) bv
      , c12 := bMul (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1)) bv
      , c012 := bMul (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu)))))))
          (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))) bv }
    MidM3BSound m3B m3R c.LG ∧
    ((evalMidM4Bot2B m3B yw4B cp).1.contains (evalMidM4Bot2R m3R yw4R c.LG c.UG c.VG).1 ∧
     (evalMidM4Bot2B m3B yw4B cp).2.contains (evalMidM4Bot2R m3R yw4R c.LG c.UG c.VG).2) ∧
    ((evalMidM4Bot2B m3B yt4B cp).1.contains (evalMidM4Bot2R m3R yt4R c.LG c.UG c.VG).1 ∧
     (evalMidM4Bot2B m3B yt4B cp).2.contains (evalMidM4Bot2R m3R yt4R c.LG c.UG c.VG).2) := by
  have hy3_ok := buildMidM3B_y_ok hm3_ok
  have hy3_ok02 : (bMul (bInv (bAdd bu b1)) bv).ok = true := hy3_ok.2.2
  have hc02_s : (bMul (bInv (bAdd bu b1)) bv).contains ((u + 1)⁻¹ * v) :=
    bMul_sound hr.sw02 hv hy3_ok02
  have hyw4_ok := evalMidM4Bot2B_y4_ok hmw_ok1 hmw_ok2
  have hyt4_ok := evalMidM4Bot2B_y4_ok hmt_ok1 hmt_ok2
  have hy3_s : T3B.Contains { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv }
      { c0 := v * u, c2 := v, c02 := (u + 1)⁻¹ * v } :=
    ⟨hr.vu, hv, hc02_s⟩
  have hm3_s := buildMidM3B_sound hcp hy3_s hm3_ok
  let yw4B : T4B :=
    { c1 := bMul (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) bv
    , c01 := bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))))) bv
    , c12 := bMul (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)) bv
    , c012 := bMul (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu)))))))
        (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))) bv }
  let yt4B : T4B :=
    { c1 := bMul (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) bv
    , c01 := bMul (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))))) bv
    , c12 := bMul (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1)) bv
    , c012 := bMul (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu)))))))
        (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))) bv }
  have hw1_ok : yw4B.c1.ok = true := hyw4_ok.1
  have hw01_ok : yw4B.c01.ok = true := hyw4_ok.2.1
  have hw12_ok : yw4B.c12.ok = true := hyw4_ok.2.2.1
  have hw012_ok : yw4B.c012.ok = true := hyw4_ok.2.2.2
  have hw1_s := bMul_sound hr.sw hv hw1_ok
  have hw01_s := bMul_sound hr.sw01 hv hw01_ok
  have hw12_s := bMul_sound hr.sw12 hv hw12_ok
  have hw012_s := bMul_sound hr.sw012 hv hw012_ok
  have hyw4_s : T4B.Contains yw4B
      { c1 := Real.sqrt (u * u + d * (1 - u * u)) * v
      , c01 := (u + Real.sqrt (u * u + d * (1 - u * u)))⁻¹ * v
      , c12 := (Real.sqrt (u * u + d * (1 - u * u)) + 1)⁻¹ * v
      , c012 := (-((u + Real.sqrt (u * u + d * (1 - u * u)))⁻¹ *
          (Real.sqrt (u * u + d * (1 - u * u)) + 1)⁻¹) * (u + 1)⁻¹) * v } :=
    ⟨hw1_s, hw01_s, hw12_s, hw012_s⟩
  have ht1_ok : yt4B.c1.ok = true := hyt4_ok.1
  have ht01_ok : yt4B.c01.ok = true := hyt4_ok.2.1
  have ht12_ok : yt4B.c12.ok = true := hyt4_ok.2.2.1
  have ht012_ok : yt4B.c012.ok = true := hyt4_ok.2.2.2
  have ht1_s := bMul_sound hr.st hv ht1_ok
  have ht01_s := bMul_sound hr.st01 hv ht01_ok
  have ht12_s := bMul_sound hr.st12 hv ht12_ok
  have ht012_s := bMul_sound hr.st012 hv ht012_ok
  have hyt4_s : T4B.Contains yt4B
      { c1 := Real.sqrt (1 - d * (1 - u * u)) * v
      , c01 := (u + Real.sqrt (1 - d * (1 - u * u)))⁻¹ * v
      , c12 := (Real.sqrt (1 - d * (1 - u * u)) + 1)⁻¹ * v
      , c012 := (-((u + Real.sqrt (1 - d * (1 - u * u)))⁻¹ *
          (Real.sqrt (1 - d * (1 - u * u)) + 1)⁻¹) * (u + 1)⁻¹) * v } :=
    ⟨ht1_s, ht01_s, ht12_s, ht012_s⟩
  exact ⟨hm3_s, evalMidM4Bot2B_sound hcp hm3_s hyw4_s hmw_ok1 hmw_ok2,
    evalMidM4Bot2B_sound hcp hm3_s hyt4_s hmt_ok1 hmt_ok2⟩

lemma eval1B_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {bu bv bd bsRho2 : Ball48} {u v d : ℝ}
    (hu : bu.contains u) (hv : bv.contains v) (hd : bd.contains d)
    (hsRho2 : bsRho2.contains (4 * d * (1 - d)))
    (hzOk : (eval1B cp bsRho2 bu bv bd).1.ok = true)
    (heOk : (eval1B cp bsRho2 bu bv bd).2.ok = true) :
    (eval1B cp bsRho2 bu bv bd).1.contains (eval1R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d).1 ∧
    (eval1B cp bsRho2 bu bv bd).2.contains (eval1R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d).2 := by
  dsimp only [eval1B, eval1R] at hzOk heOk ⊢
  have he1 := bSub_ok heOk
  have hmul_mu := bMul_ok he1.2
  have hden := bMul_ok hmul_mu.2
  have hf1_inv := bSq_ok hden.2
  have hf1_mul := bMul_ok hf1_inv
  have hf1_add := bAdd_ok hf1_mul.1
  have hu3_m3 := bMul_ok hf1_add.1
  have hbsw02_m3 := bMul_ok hf1_add.2
  have hmidM02_ok := hu3_m3.2
  have hmul_z1 := bMul_ok he1.1
  have hadd_sig_lam := bAdd_ok hmul_z1.2
  have hlamT := (bMul_ok hadd_sig_lam.2).2
  have hlamT_a := bMul_ok hlamT
  have hlamT_b := bMul_ok hlamT_a.1
  have hlamT_c := bMul_ok hlamT_b.1
  have homU_sq_ok := hlamT_b.2
  have hsig := bAdd_ok hadd_sig_lam.1
  have ht1 := (bMul_ok hsig.1).2
  have ht0 := (bMul_ok hsig.2).2
  have ht0_sub := bMul_ok ht0
  have hvu_m0 := bMul_ok (bSub_ok ht0_sub.2).2
  have hmidM2_ok := (bMul_ok (bSub_ok ht1).2).2
  have hmidM0_ok := hvu_m0.2
  have hvu_ok := hvu_m0.1
  have hz_mul := bMul_ok hzOk
  have hz_add := bAdd_ok hz_mul.2
  have hphiW := bAdd_ok hz_add.1
  have hphiWa := bAdd_ok hphiW.1
  have hmw_ok1 := (bMul_ok hphiWa.2).2
  have hmw_ok2 := (bMul_ok hphiWa.1).2
  have hphiT := bAdd_ok hz_add.2
  have hphiTa := bAdd_ok hphiT.1
  have hmt_ok1 := (bMul_ok hphiTa.2).2
  have hmt_ok2 := (bMul_ok hphiTa.1).2
  have hbsw02_add := bAdd_ok hbsw02_m3.1
  have hbsw02_mul := bMul_ok hbsw02_add.1
  have hsw012_ok := (bMul_ok (bAdd_ok (bMul_ok hphiW.2).1).1).2
  have hst012_ok := (bMul_ok (bAdd_ok (bMul_ok hphiT.2).1).1).2
  have hr := eval1B_roots_sound hu hv hd hsw012_ok hst012_ok hvu_ok
  have hmid := eval1B_mid_sound hcp hv hr ⟨hmidM0_ok, hmidM2_ok, hmidM02_ok⟩ hmw_ok1 hmw_ok2 hmt_ok1 hmt_ok2
  have hm3_s := hmid.1
  have hmw_s := hmid.2.1
  have hmt_s := hmid.2.2
  have su3 := bMul_sound hr.u2 hu hu3_m3.1
  have sbsw02 := bAdd_sound (bMul_sound hr.u2 hr.sw02 hbsw02_add.1) b1_contains hbsw02_m3.1
  have hbsw01_m := bMul_ok hphiWa.2
  have hbsw01_a := bAdd_ok hbsw01_m.1
  have sbsw01 := bAdd_sound (bMul_sound hr.u2 hr.sw01 hbsw01_a.1) hr.sw hbsw01_m.1
  have hbsw012_m := bMul_ok hphiW.2
  have hbsw012_a := bAdd_ok hbsw012_m.1
  have sbsw012 := bAdd_sound (bMul_sound hr.u2 hr.sw012 hbsw012_a.1) hr.sw12 hbsw012_m.1
  have hbst01_m := bMul_ok hphiTa.2
  have hbst01_a := bAdd_ok hbst01_m.1
  have sbst01 := bAdd_sound (bMul_sound hr.u2 hr.st01 hbst01_a.1) hr.st hbst01_m.1
  have hbst012_m := bMul_ok hphiT.2
  have hbst012_a := bAdd_ok hbst012_m.1
  have sbst012 := bAdd_sound (bMul_sound hr.u2 hr.st012 hbst012_a.1) hr.st12 hbst012_m.1
  have sf1 := bAdd_sound (bMul_sound su3 hm3_s.midM.2.2 hf1_add.1)
    (bMul_sound sbsw02 hm3_s.midM.2.1 hf1_add.2) hf1_mul.1
  have sphiW012 := bAdd_sound
    (bAdd_sound (bMul_sound su3 hmw_s.2 hphiWa.1)
      (bMul_sound sbsw01 hmw_s.1 hphiWa.2) hphiW.1)
    (bMul_sound sbsw012 hm3_s.midM.2.1 hphiW.2) hz_add.1
  have sphiT012 := bAdd_sound
    (bAdd_sound (bMul_sound su3 hmt_s.2 hphiTa.1)
      (bMul_sound sbst01 hmt_s.1 hphiTa.2) hphiT.1)
    (bMul_sound sbst012 hm3_s.midM.2.1 hphiT.2) hz_add.2
  have sz1 := (mul_comm (1 / 8 : ℝ) _) ▸
    bMul_sound b1_8_contains (bAdd_sound sphiW012 sphiT012 hz_mul.2) hzOk
  have st1 := bSub_sound hcp.g0 (bMul_sound hv hm3_s.midM.2.1 (bSub_ok ht1).2) ht1
  have st0 := bMul_sound hr.u2 (bSub_sound hcp.g0 (bMul_sound hr.vu hm3_s.midM.1 (bSub_ok ht0_sub.2).2) ht0_sub.2) ht0
  have slamTerm := bMul_sound
    (bMul_sound (bMul_sound hsRho2 hv hlamT_b.1) (bSq_sound hr.omU homU_sq_ok) hlamT_a.1) sz1 hlamT
  have sden := bMul_sound hv (bSq_sound (bMul_sound sf1 hcp.invG0 hf1_inv) hden.2) hmul_mu.2
  have s_at1 := (mul_comm c.alpha _) ▸ bMul_sound hcp.alpha st1 hsig.1
  have s_at0 := (mul_comm (1 - c.alpha) _) ▸ bMul_sound hcp.omAlpha st0 hsig.2
  have s_lam := (mul_comm c.Lam _) ▸ bMul_sound hcp.Lambda slamTerm hadd_sig_lam.2
  have s_mu := (mul_comm c.mu _) ▸ bMul_sound hcp.mu sden he1.2
  have se1 := bSub_sound
    (bMul_sound sz1 (bAdd_sound (bAdd_sound s_at1 s_at0 hadd_sig_lam.1) s_lam hmul_z1.2) he1.1)
    s_mu heOk
  exact ⟨sz1, se1⟩

/-- Soundness of `pred1Direct2D` on `(δ, u, v) ∈ [c.d0, c.d1] × [0, 1) × (0, 1)`. -/
theorem pred1Direct2D_sound {c2 : CP2D} {c : CellIII}
    (hc2 : CP2DSound c2 c) (hs : CellSaneIII c)
    {bu bv : Ball48} {δ u v : ℝ}
    (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hu : bu.contains u) (hv : bv.contains v)
    (hpred : pred1Direct2D c2 bu bv = true) :
    0 < pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2) ∧
      4 * δ * (1 - δ) * c.mu * pairWIII c (v ^ 2 * u ^ 2) (v ^ 2) ^ 2 <
        pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2) *
          (pairSIII c (v ^ 2 * u ^ 2) (v ^ 2) + c.Lam * pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2)) := by
  dsimp only [pred1Direct2D] at hpred
  rcases Bool.and_eq_true_iff.mp hpred with ⟨hzPos, hePos⟩
  have h1 := eval1B_sound hc2.cpSound hu hv (hc2.dSound δ hd0 hd1) (hc2.sRho2 δ hd0 hd1)
    (bIsPos_ok hzPos) (bIsPos_ok hePos)
  have hzR := bIsPos_sound hzPos h1.1
  have heR := bIsPos_sound hePos h1.2
  rw [eval1R_eq_real hs hd0 hd1 hu0 hu1 hv0 hv1] at hzR heR
  exact pairIneqIII_case1_of_z1_e1 hs hd0 hd1 hu0 hu1 hv0 hv1 hzR heR

end MflConj39RegimeIIIS1Case1


