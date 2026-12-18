/-
  Milestone 3c: Proof of Conjecture 3.9 (`MflConj39.Conj39At n ρ`) in the High-Correlation
  Regime `9/10 ≤ |ρ| ≤ 1`.

  Exports:
    1. `profile_to_deficit_highRho`: for `c ∈ [0, 1]` and `d ∈ (0, 1/20]`,
       `s₁(d) * (1 - S_iso(c)) ≤ s₁(1/2) - s₁(c)` with strict `<` when `c ≠ 1/2`.
    2. `conj39At_highRho`: for `1 ≤ n` and `9/10 ≤ |ρ| ≤ 1`, `MflConj39.Conj39At n ρ`.
-/

import Lib.Conj39Statement
import Lib.Conj39QStabBridge
import Lib.YuHalf.Induction.Main
import Lib.YuHalf.Duality.CSReduction
import Lib.YuHalf.Profile.IsoProfile
import Lib.YuHalf.Profile.IsoHelpers
import Lib.QStab.Stage1.Compression
import Lib.QStab.Fourier.Basic

namespace MflConj39HighRho

set_option maxRecDepth 4096

open MflConj39 MflConj39Bridge
open YuHalf.Profile YuHalf.Profile.IsoHelpers YuHalf.Cert YuHalf.Cert.ProfileEval

/-! ### 1. Numerical Ball96 Bounds (`g_Y(a₁) > 0` and `s₁(1/20) * ρ_iso < √2 / (2π)`) -/

private lemma four_mul_a1_lt_Y_iso_a1 :
    4 * a1_iso * (1 - a1_iso) < Y_iso a1_iso := by
  have heq : (4 : ℝ) * a1_iso * (1 - a1_iso) = (255 : ℝ) / 16384 := by
    unfold a1_iso; norm_num
  rw [heq]
  have hlt : B.lt (B.ofRat 255 16384) fastCY1 = true := by decide +kernel
  have hl : Bmem (B.ofRat 255 16384) ((255 : ℝ) / 16384) := by
    simpa using Bmem_ofRat 255 16384
  have hr : Bmem fastCY1 (Y_iso a1_iso) := fastCY1_eq.symm ▸ Bmem_cY1
  exact B.lt_sound hlt hl hr

private lemma s1_one_twentieth_mul_rho_iso_lt :
    s1 (1 / 20) * rho_iso_real < Real.sqrt 2 / (2 * Real.pi) := by
  let s1_20_b : B := B.sub (B.add (B.sqrt (B.ofRat 1 20)) (B.sqrt (B.ofRat 19 20))) B.one
  let lhs_b : B := B.mul s1_20_b fastRhoIso
  let rhs_b : B := B.div (B.sqrt B.two) (B.mul B.two B.fastPi)
  have hlt : B.lt lhs_b rhs_b = true := by decide +kernel
  have h1_20 : Bmem (B.ofRat 1 20) ((1 : ℝ) / 20) := by
    simpa using Bmem_ofRat 1 20
  have h19_20 : Bmem (B.ofRat 19 20) ((19 : ℝ) / 20) := by
    simpa using Bmem_ofRat 19 20
  have hs1_mem : Bmem s1_20_b (s1 (1 / 20)) := by
    have hsub : (1 : ℝ) - 1 / 20 = 19 / 20 := by norm_num
    unfold s1
    rw [hsub]
    exact Bmem_sub (Bmem_add (Bmem_sqrt h1_20) (Bmem_sqrt h19_20)) Bmem_one
  have hrho_mem : Bmem fastRhoIso rho_iso_real := fastRhoIso_eq.symm ▸ Bmem_rhoIso
  have hpi_mem : Bmem B.fastPi Real.pi := B.fastPi_eq.symm ▸ Bmem_pi
  have hlhs_mem : Bmem lhs_b (s1 (1 / 20) * rho_iso_real) := Bmem_mul hs1_mem hrho_mem
  have hrhs_mem : Bmem rhs_b (Real.sqrt 2 / (2 * Real.pi)) :=
    Bmem_div (Bmem_sqrt Bmem_two) (Bmem_mul Bmem_two hpi_mem)
  exact B.lt_sound hlt hlhs_mem hrhs_mem

/-! ### 2. Positivity of `g_Y c = Y_iso c - 4 c (1 - c)` on `[a1_iso, 1/2)` -/

private noncomputable def gY (c : ℝ) : ℝ := Y_ext c - 4 * c * (1 - c)
private noncomputable def gY' (c : ℝ) : ℝ := Y_ext_deriv c - (4 - 8 * c)
private noncomputable def gY'' (c : ℝ) : ℝ := -(2 * Real.pi) / Y_ext c + 8

private lemma Y_ext_half_eq : Y_ext (1 / 2) = 1 := by
  have h := S_iso_eq_Y_ext_mid (c := 1 / 2) (by unfold a2_iso; norm_num) (by norm_num)
  rw [← h, S_iso_half]

private lemma Y_ext_deriv_half_eq : Y_ext_deriv (1 / 2) = 0 := by
  have hS : S_iso_deriv (1 / 2) = 0 := by
    have hsym := S_iso_deriv_symm (1 / 2)
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h1] at hsym
    linarith
  have h := S_iso_deriv_eq_Y_ext_deriv_mid (c := 1 / 2) (by unfold a2_iso; norm_num) (by norm_num)
  linarith

private lemma gY_half : gY (1 / 2) = 0 := by
  unfold gY; rw [Y_ext_half_eq]; norm_num

private lemma gY'_half : gY' (1 / 2) = 0 := by
  unfold gY'; rw [Y_ext_deriv_half_eq]; norm_num

private lemma gY_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt gY (gY' c) c := by
  unfold gY gY'
  have hp : HasDerivAt (fun x : ℝ => 4 * x * (1 - x)) (4 - 8 * c) c := by
    have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 c := by
      simpa using (hasDerivAt_id c).const_mul 4
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) c :=
      ((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  exact (Y_ext_hasDerivAt hc0 hc1).sub hp

private lemma gY'_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt gY' (gY'' c) c := by
  unfold gY' gY''
  have hp : HasDerivAt (fun x : ℝ => 4 - 8 * x) (-8) c := by
    have h1 := (hasDerivAt_id c).const_mul 8
    exact ((hasDerivAt_const c (4 : ℝ)).sub h1).congr_deriv (by ring)
  exact ((Y_ext_deriv_hasDerivAt hc0 hc1).sub hp).congr_deriv (by ring)

private lemma gY_continuousOn_Icc {a b : ℝ} (ha : 3 / 1024 < a) (hb : b < 1021 / 1024) :
    ContinuousOn gY (Set.Icc a b) := by
  intro x hx
  exact (gY_hasDerivAt (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 hb)).continuousAt.continuousWithinAt

private lemma gY'_continuousOn_Icc {a b : ℝ} (ha : 3 / 1024 < a) (hb : b < 1021 / 1024) :
    ContinuousOn gY' (Set.Icc a b) := by
  intro x hx
  exact (gY'_hasDerivAt (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 hb)).continuousAt.continuousWithinAt

private lemma gY''_strictMonoOn : StrictMonoOn gY'' (Set.Icc (3 / 1024) (1 / 2)) := by
  intro x hx y hy hxy
  unfold gY''
  have hY_lt : Y_ext x < Y_ext y := Y_ext_strictMonoOn_left hx hy hxy
  have hYx : 0 < Y_ext x := by unfold Y_ext; positivity
  have hdiv : (2 * Real.pi) / Y_ext y < (2 * Real.pi) / Y_ext x :=
    div_lt_div_of_pos_left (by positivity) hYx hY_lt
  rw [neg_div, neg_div]
  linarith

private lemma gY'_lt_of_gY''_pos {u v : ℝ} (hu : 3 / 1024 < u) (hv : v ≤ 1 / 2)
    (huv : u < v) (hpos : ∀ x ∈ Set.Ioo u v, 0 < gY'' x) : gY' u < gY' v := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope gY' gY'' huv
    (gY'_continuousOn_Icc hu (lt_of_le_of_lt hv (by norm_num)))
    (fun x hx => gY'_hasDerivAt (lt_trans hu hx.1) (lt_trans (lt_of_lt_of_le hx.2 hv) (by norm_num)))
  have hξ_pos : 0 < gY'' ξ := hpos ξ hξ
  rw [hslope, lt_div_iff₀ (sub_pos.mpr huv), zero_mul] at hξ_pos
  linarith

private lemma gY'_lt_of_gY''_neg {u v : ℝ} (hu : 3 / 1024 < u) (hv : v ≤ 1 / 2)
    (huv : u < v) (hneg : ∀ x ∈ Set.Ioo u v, gY'' x < 0) : gY' v < gY' u := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope gY' gY'' huv
    (gY'_continuousOn_Icc hu (lt_of_le_of_lt hv (by norm_num)))
    (fun x hx => gY'_hasDerivAt (lt_trans hu hx.1) (lt_trans (lt_of_lt_of_le hx.2 hv) (by norm_num)))
  have hξ_neg : gY'' ξ < 0 := hneg ξ hξ
  rw [hslope, div_lt_iff₀ (sub_pos.mpr huv), zero_mul] at hξ_neg
  linarith

private lemma four_mul_lt_Y_iso {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c < 1 / 2) :
    4 * c * (1 - c) < Y_iso c := by
  rw [Y_iso_eq_Y_ext hc0 hc1.le]
  by_contra hle
  push Not at hle
  have hc_le : gY c ≤ 0 := sub_nonpos.mpr hle
  have ha1_gt : 0 < gY a1_iso := by
    unfold gY
    rw [← Y_iso_eq_Y_ext le_rfl (by unfold a1_iso; norm_num)]
    linarith [four_mul_a1_lt_Y_iso_a1]
  have ha1_lt_c : a1_iso < c := by
    rcases hc0.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  have hc_lo3 : (3 / 1024 : ℝ) < c := by unfold a1_iso at ha1_lt_c; linarith
  have ha1_lo3 : (3 / 1024 : ℝ) < a1_iso := by unfold a1_iso; norm_num
  have hgYc_neg : gY' c < 0 := by
    by_cases h0 : 0 ≤ gY'' c
    · have hpos : ∀ x ∈ Set.Ioo c (1 / 2), 0 < gY'' x := fun x hx =>
        lt_of_le_of_lt h0 (gY''_strictMonoOn ⟨hc_lo3.le, hc1.le⟩ ⟨by linarith [hx.1], hx.2.le⟩ hx.1)
      have hlt := gY'_lt_of_gY''_pos hc_lo3 le_rfl hc1 hpos
      rwa [gY'_half] at hlt
    · push Not at h0
      have hneg : ∀ x ∈ Set.Ioo a1_iso c, gY'' x < 0 := fun x hx =>
        lt_trans (gY''_strictMonoOn ⟨(lt_trans ha1_lo3 hx.1).le, (lt_trans hx.2 hc1).le⟩
          ⟨hc_lo3.le, hc1.le⟩ hx.2) h0
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope gY gY' ha1_lt_c
        (gY_continuousOn_Icc ha1_lo3 (lt_trans hc1 (by norm_num)))
        (fun x hx => gY_hasDerivAt (lt_trans ha1_lo3 hx.1) (lt_trans (lt_trans hx.2 hc1) (by norm_num)))
      have hgYξ_neg : gY' ξ < 0 := by
        rw [hslope]
        exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ha1_lt_c)
      have hlt := gY'_lt_of_gY''_neg (lt_trans ha1_lo3 hξ.1) hc1.le hξ.2
        (fun x hx => hneg x ⟨lt_trans hξ.1 hx.1, hx.2⟩)
      linarith
  have hgYx_neg : ∀ x ∈ Set.Ioo c (1 / 2), gY' x < 0 := by
    intro x hx
    by_cases hx0 : gY'' x ≤ 0
    · have hneg : ∀ z ∈ Set.Ioo c x, gY'' z < 0 := fun z hz =>
        lt_of_lt_of_le (gY''_strictMonoOn ⟨by linarith [hz.1], by linarith [hz.2, hx.2]⟩
          ⟨by linarith [hx.1], hx.2.le⟩ hz.2) hx0
      have hlt := gY'_lt_of_gY''_neg hc_lo3 hx.2.le hx.1 hneg
      linarith
    · push Not at hx0
      have hpos : ∀ z ∈ Set.Ioo x (1 / 2), 0 < gY'' z := fun z hz =>
        lt_trans hx0 (gY''_strictMonoOn ⟨by linarith [hc_lo3, hx.1], hx.2.le⟩
          ⟨by linarith [hc_lo3, hx.1, hz.1], hz.2.le⟩ hz.1)
      have hlt := gY'_lt_of_gY''_pos (lt_trans hc_lo3 hx.1) le_rfl hx.2 hpos
      rwa [gY'_half] at hlt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope gY gY' hc1
    (gY_continuousOn_Icc hc_lo3 (by norm_num))
    (fun x hx => gY_hasDerivAt (lt_trans hc_lo3 hx.1) (lt_trans hx.2 (by norm_num)))
  have hξ_neg : gY' ξ < 0 := hgYx_neg ξ hξ
  rw [hslope, div_lt_iff₀ (sub_pos.mpr hc1), zero_mul, gY_half] at hξ_neg
  linarith

/-! ### 3. Second-Derivative Comparison for `H_def` on `(0, 1/2)` -/

private noncomputable def s1_deriv (c : ℝ) : ℝ :=
  1 / (2 * Real.sqrt c) - 1 / (2 * Real.sqrt (1 - c))

private noncomputable def s1_deriv2 (c : ℝ) : ℝ :=
  -(1 / (4 * c * Real.sqrt c) + 1 / (4 * (1 - c) * Real.sqrt (1 - c)))

private lemma s1_hasDerivAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt s1 (s1_deriv c) c := by
  unfold s1 s1_deriv
  have h1mc0 : 0 < 1 - c := sub_pos.mpr hc1
  have hsq1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt c)) c := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_sqrt hc0.ne')
  have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) c :=
    ((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring)
  have hsq2 : HasDerivAt (fun x => Real.sqrt (1 - x)) (-(1 / (2 * Real.sqrt (1 - c)))) c := by
    have h := (Real.hasDerivAt_sqrt h1mc0.ne').comp c hlin
    refine h.congr_deriv ?_
    ring
  exact ((hsq1.add hsq2).sub (hasDerivAt_const c (1 : ℝ))).congr_deriv (by ring)

private lemma hasDerivAt_inv_two_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => 1 / (2 * Real.sqrt t)) (-(1 / (4 * x * Real.sqrt x))) x := by
  have hsq : HasDerivAt (fun t => 2 * Real.sqrt t) (2 * (1 / (2 * Real.sqrt x))) x :=
    ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).congr_deriv (by ring)
  have hne : 2 * Real.sqrt x ≠ 0 := by positivity
  have hinv := hsq.inv hne
  have hfn : (fun t => 1 / (2 * Real.sqrt t)) = fun t => (2 * Real.sqrt t)⁻¹ := by
    ext t; exact one_div _
  rw [hfn]
  refine hinv.congr_deriv ?_
  have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  field_simp [hne, hsqx]
  nlinarith [hsqx]

private lemma s1_deriv_hasDerivAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt s1_deriv (s1_deriv2 c) c := by
  unfold s1_deriv s1_deriv2
  have h1mc0 : 0 < 1 - c := sub_pos.mpr hc1
  have h1 := hasDerivAt_inv_two_sqrt hc0
  have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) c :=
    ((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring)
  have h2 := (hasDerivAt_inv_two_sqrt h1mc0).comp c hlin
  exact (h1.sub h2).congr_deriv (by ring)

private lemma neg_s1_deriv2_gt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    Real.sqrt 2 / (4 * c * (1 - c)) < -s1_deriv2 c := by
  have h1mc0 : 0 < 1 - c := by linarith
  let a := Real.sqrt c
  let b := Real.sqrt (1 - c)
  have ha0 : 0 < a := Real.sqrt_pos.mpr hc0
  have hb0 : 0 < b := Real.sqrt_pos.mpr h1mc0
  have ha2 : a ^ 2 = c := Real.sq_sqrt hc0.le
  have hb2 : b ^ 2 = 1 - c := Real.sq_sqrt h1mc0.le
  let u := a * b
  have hu0 : 0 < u := mul_pos ha0 hb0
  have hu_lt : u < 1 / 2 := by
    have hne : a ≠ b := by
      intro h
      have hsq : a ^ 2 = b ^ 2 := congrArg (· ^ 2) h
      linarith [ha2, hb2]
    have hsq_pos : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith [ha2, hb2]
  have hpoly : 2 * u ^ 2 < (1 + 2 * u) * (1 - u) ^ 2 := by
    have hfac : (1 + 2 * u) * (1 - u) ^ 2 - 2 * u ^ 2 = (1 - 2 * u) * (1 + 2 * u - u ^ 2) := by
      ring
    have hpos : 0 < (1 - 2 * u) * (1 + 2 * u - u ^ 2) :=
      mul_pos (by linarith) (by nlinarith)
    linarith
  have hsum_sq : (a + b) ^ 2 = 1 + 2 * u := by
    dsimp [u]; nlinarith [ha2, hb2]
  have hcub_sq : 2 * u ^ 2 < ((a + b) * (1 - u)) ^ 2 := by
    calc 2 * u ^ 2 < (1 + 2 * u) * (1 - u) ^ 2 := hpoly
      _ = (a + b) ^ 2 * (1 - u) ^ 2 := by rw [hsum_sq]
      _ = ((a + b) * (1 - u)) ^ 2 := by ring
  have hsqrt2_lt : Real.sqrt 2 * u < (a + b) * (1 - u) := by
    have hrhs_nn : 0 ≤ (a + b) * (1 - u) := mul_nonneg (by positivity) (by linarith)
    have h1 : Real.sqrt (2 * u ^ 2) < Real.sqrt (((a + b) * (1 - u)) ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) hcub_sq
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hu0.le, Real.sqrt_sq hrhs_nn] at h1
    exact h1
  have hid1 : a ^ 3 + b ^ 3 = (a + b) * (1 - u) := by
    have hab : a ^ 2 + b ^ 2 = 1 := by linarith [ha2, hb2]
    calc a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 - a * b + b ^ 2) := by ring
      _ = (a + b) * (1 - u) := by dsimp [u]; rw [← hab]; ring
  have hid2 : -s1_deriv2 c = (a ^ 3 + b ^ 3) / (4 * c * (1 - c) * u) := by
    unfold s1_deriv2
    have hne_c : c ≠ 0 := hc0.ne'
    have hne_1mc : 1 - c ≠ 0 := h1mc0.ne'
    have hne_a : a ≠ 0 := ha0.ne'
    have hne_b : b ≠ 0 := hb0.ne'
    change -(-(1 / (4 * c * a) + 1 / (4 * (1 - c) * b))) = (a ^ 3 + b ^ 3) / (4 * c * (1 - c) * (a * b))
    field_simp [hne_c, hne_1mc, hne_a, hne_b]
    nlinarith [ha2, hb2]
  rw [hid2]
  have hden_pos : 0 < 4 * c * (1 - c) * u := by positivity
  rw [show Real.sqrt 2 / (4 * c * (1 - c)) = (Real.sqrt 2 * u) / (4 * c * (1 - c) * u) by
    field_simp [hu0.ne']]
  exact div_lt_div_of_pos_right (by linarith [hid1, hsqrt2_lt]) hden_pos

private noncomputable def H_def (c : ℝ) : ℝ :=
  s1 (1 / 2) - s1 c - s1 (1 / 20) * (1 - S_iso c)

private noncomputable def H_def' (c : ℝ) : ℝ :=
  -s1_deriv c + s1 (1 / 20) * S_iso_deriv c

private noncomputable def H_def'' (c : ℝ) : ℝ :=
  -s1_deriv2 c + s1 (1 / 20) * S_iso_deriv2 c

private lemma H_def_half : H_def (1 / 2) = 0 := by
  unfold H_def; rw [S_iso_half]; ring

private lemma H_def'_half : H_def' (1 / 2) = 0 := by
  have hs1d : s1_deriv (1 / 2) = 0 := by
    unfold s1_deriv
    have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h, sub_self]
  have hSd : S_iso_deriv (1 / 2) = 0 := by
    have hsym := S_iso_deriv_symm (1 / 2)
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h1] at hsym
    linarith
  unfold H_def'
  rw [hs1d, hSd]; ring

private lemma H_def_hasDerivAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt H_def (H_def' c) c := by
  unfold H_def H_def'
  have hs1 := s1_hasDerivAt hc0 hc1
  have hS := S_iso_hasDerivAt hc0 hc1
  have h1 : HasDerivAt (fun x => s1 (1 / 2) - s1 x) (-s1_deriv c) c :=
    ((hasDerivAt_const c (s1 (1 / 2))).sub hs1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x => s1 (1 / 20) * (1 - S_iso x)) (s1 (1 / 20) * (-S_iso_deriv c)) c :=
    ((hasDerivAt_const c (1 : ℝ)).sub hS).const_mul (s1 (1 / 20)) |>.congr_deriv (by ring)
  exact (h1.sub h2).congr_deriv (by ring)

private lemma H_def'_hasDerivAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hne1 : c ≠ a1_iso) (hne2 : c ≠ a2_iso) :
    HasDerivAt H_def' (H_def'' c) c := by
  have hknot : ¬IsIsoKnot c := by
    unfold IsIsoKnot a1_iso a2_iso at *
    rintro (h | h | h | h)
    · exact hne1 h
    · exact hne2 h
    · linarith
    · linarith
  have hs1d := s1_deriv_hasDerivAt hc0 (by linarith)
  have hSd := S_iso_deriv_hasDerivAt hc0 (by linarith) hknot
  unfold H_def' H_def''
  exact hs1d.neg.add (hSd.const_mul (s1 (1 / 20)))

private lemma H_def_continuousOn : ContinuousOn H_def (Set.Icc 0 (1 / 2)) := by
  unfold H_def
  have hs1_cont : ContinuousOn s1 (Set.Icc 0 (1 / 2)) := by
    unfold s1
    exact ((continuous_id.sqrt.add (continuous_const.sub continuous_id).sqrt).sub
      continuous_const).continuousOn
  have hS_cont : ContinuousOn S_iso (Set.Icc 0 (1 / 2)) :=
    S_iso_continuousOn.mono (Set.Icc_subset_Icc_right (by norm_num))
  exact ((continuousOn_const.sub hs1_cont).sub
    (continuousOn_const.mul (continuousOn_const.sub hS_cont)))

private lemma H_def'_continuousOn {a : ℝ} (ha0 : 0 < a) :
    ContinuousOn H_def' (Set.Icc a (1 / 2)) := by
  unfold H_def'
  have hs1d_cont : ContinuousOn s1_deriv (Set.Icc a (1 / 2)) := by
    intro x hx
    exact (s1_deriv_hasDerivAt (lt_of_lt_of_le ha0 hx.1)
      (lt_of_le_of_lt hx.2 (by norm_num))).continuousAt.continuousWithinAt
  have hSd_cont : ContinuousOn S_iso_deriv (Set.Icc a (1 / 2)) :=
    S_iso_deriv_continuousOn.mono (Set.Icc_subset_Icc ha0.le (by norm_num))
  exact hs1d_cont.neg.add (continuousOn_const.mul hSd_cont)

private lemma H_def''_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hne1 : c ≠ a1_iso) (hne2 : c ≠ a2_iso) : 0 < H_def'' c := by
  unfold H_def''
  have hs1_20_pos : 0 < s1 (1 / 20) := by
    have hs := YuHalf.Kernel.s_real_pos (d := 1 / 20) (by norm_num) (by norm_num)
    change 0 < 2 * s1 (1 / 20) at hs
    linarith
  have h1mc0 : 0 < 1 - c := by linarith
  have hbase := neg_s1_deriv2_gt hc0 hc1
  rcases lt_trichotomy c a1_iso with hlt1 | rfl | hgt1
  · have hsd2 : S_iso_deriv2 c = 0 := by
      unfold S_iso_deriv2 S_iso_deriv2_left
      rw [if_pos hc1.le, if_pos hlt1]
    rw [hsd2, mul_zero, add_zero]
    have hpos : 0 < Real.sqrt 2 / (4 * c * (1 - c)) := by positivity
    linarith
  · exact absurd rfl hne1
  · have hY_gt : 4 * c * (1 - c) < Y_iso c := four_mul_lt_Y_iso hgt1.le hc1
    have hY_pos : 0 < Y_iso c := Y_iso_pos c
    have hrho_gt1 : 1 < rho_iso_real := rho_iso_gt_one_aux
    have hsd2_ge : -(2 * Real.pi * rho_iso_real) / Y_iso c ≤ S_iso_deriv2 c := by
      unfold S_iso_deriv2 S_iso_deriv2_left
      rw [if_pos hc1.le, if_neg (not_lt.mpr hgt1.le)]
      rcases lt_trichotomy c a2_iso with hlt2 | rfl | hgt2
      · rw [if_pos hlt2]
      · exact absurd rfl hne2
      · rw [if_neg (not_lt.mpr hgt2.le)]
        exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hY_pos.le
    have hneg_sd2_le : -S_iso_deriv2 c ≤ (2 * Real.pi * rho_iso_real) / Y_iso c := by
      have : -(-(2 * Real.pi * rho_iso_real) / Y_iso c) = (2 * Real.pi * rho_iso_real) / Y_iso c := by
        ring
      linarith
    have h1 : (2 * Real.pi * rho_iso_real) / Y_iso c < (2 * Real.pi * rho_iso_real) / (4 * c * (1 - c)) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) hY_gt
    have h2 : s1 (1 / 20) * ((2 * Real.pi * rho_iso_real) / (4 * c * (1 - c))) =
        (2 * Real.pi * (s1 (1 / 20) * rho_iso_real)) / (4 * c * (1 - c)) := by ring
    have h3 : 2 * Real.pi * (s1 (1 / 20) * rho_iso_real) < Real.sqrt 2 := by
      have hmul := mul_lt_mul_of_pos_left s1_one_twentieth_mul_rho_iso_lt (by positivity : 0 < 2 * Real.pi)
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      rwa [mul_div_cancel₀ _ hpi_ne] at hmul
    have h4 : (2 * Real.pi * (s1 (1 / 20) * rho_iso_real)) / (4 * c * (1 - c)) <
        Real.sqrt 2 / (4 * c * (1 - c)) :=
      div_lt_div_of_pos_right h3 (by positivity)
    have h5 : s1 (1 / 20) * (-S_iso_deriv2 c) ≤ s1 (1 / 20) * ((2 * Real.pi * rho_iso_real) / Y_iso c) :=
      mul_le_mul_of_nonneg_left hneg_sd2_le hs1_20_pos.le
    have h6 : s1 (1 / 20) * ((2 * Real.pi * rho_iso_real) / Y_iso c) <
        s1 (1 / 20) * ((2 * Real.pi * rho_iso_real) / (4 * c * (1 - c))) :=
      mul_lt_mul_of_pos_left h1 hs1_20_pos
    linarith

private lemma H_def'_neg {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) : H_def' c < 0 := by
  let v : ℝ := if c < a1_iso then a1_iso else if c < a2_iso then a2_iso else 1 / 2
  have hcv : c < v := by
    dsimp [v]
    split_ifs with h1 h2
    · exact h1
    · exact h2
    · exact hc1
  have hv_le : v ≤ 1 / 2 := by
    dsimp [v]
    split_ifs
    · unfold a1_iso; norm_num
    · unfold a2_iso; norm_num
    · exact le_rfl
  have hno_knot : ∀ x ∈ Set.Ioo c v, x ≠ a1_iso ∧ x ≠ a2_iso := by
    intro x hx
    dsimp [v] at hx
    split_ifs at hx with h1 h2
    · exact ⟨hx.2.ne, fun h => by unfold a1_iso a2_iso at *; linarith [hx.2]⟩
    · exact ⟨fun h => by linarith [hx.1, not_lt.mp h1], hx.2.ne⟩
    · exact ⟨fun h => by unfold a1_iso a2_iso at *; linarith [hx.1, not_lt.mp h2],
             fun h => by linarith [hx.1, not_lt.mp h2]⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H_def' H_def'' hcv
    ((H_def'_continuousOn hc0).mono (Set.Icc_subset_Icc_right hv_le))
    (fun x hx => H_def'_hasDerivAt (lt_trans hc0 hx.1) (lt_of_lt_of_le hx.2 hv_le)
      (hno_knot x hx).1 (hno_knot x hx).2)
  have hξ_pos : 0 < H_def'' ξ :=
    H_def''_pos (lt_trans hc0 hξ.1) (lt_of_lt_of_le hξ.2 hv_le)
      (hno_knot ξ hξ).1 (hno_knot ξ hξ).2
  have hcv_lt : H_def' c < H_def' v := by
    rw [hslope, lt_div_iff₀ (sub_pos.mpr hcv), zero_mul] at hξ_pos
    linarith
  have hv0 : 0 < v := lt_trans hc0 hcv
  have hv_half : H_def' v ≤ H_def' (1 / 2) := by
    refine le_of_hasDerivAt_nonneg_off_finset {a1_iso, a2_iso} hv_le (H_def'_continuousOn hv0) ?_
    intro x hx hxK
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxK
    exact ⟨H_def'' x, H_def'_hasDerivAt (lt_trans hv0 hx.1) hx.2 hxK.1 hxK.2,
      (H_def''_pos (lt_trans hv0 hx.1) hx.2 hxK.1 hxK.2).le⟩
  linarith [H_def'_half]

private lemma H_def_pos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1 / 2) : 0 < H_def c := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H_def H_def' hc1
    (H_def_continuousOn.mono (Set.Icc_subset_Icc_left hc0))
    (fun x hx => H_def_hasDerivAt (lt_of_le_of_lt hc0 hx.1) (lt_trans hx.2 (by norm_num)))
  have hξ_neg : H_def' ξ < 0 := H_def'_neg (lt_of_le_of_lt hc0 hξ.1) hξ.2
  rw [hslope, div_lt_iff₀ (sub_pos.mpr hc1), zero_mul, H_def_half] at hξ_neg
  linarith

private lemma S_iso_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : S_iso c ≤ 1 := by
  by_cases hhalf : c ≤ 1 / 2
  · rw [← S_iso_half]
    exact S_iso_strictMonoOn_left.monotoneOn ⟨hc0, hhalf⟩ ⟨by norm_num, le_rfl⟩ hhalf
  · calc S_iso c = S_iso (1 - c) := (S_iso_symm c).symm
      _ ≤ S_iso (1 / 2) :=
        S_iso_strictMonoOn_left.monotoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩
          (by linarith)
      _ = 1 := S_iso_half

/-- Profile-to-deficit inequality in the high-correlation regime `d ∈ (0, 1/20]`. -/
theorem profile_to_deficit_highRho {c d : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 < d) (hd1 : d ≤ 1 / 20) :
    s1 d * (1 - S_iso c) ≤ s1 (1 / 2) - s1 c ∧
    (c ≠ 1 / 2 → s1 d * (1 - S_iso c) < s1 (1 / 2) - s1 c) := by
  have h1mS_nn : 0 ≤ 1 - S_iso c := sub_nonneg.mpr (S_iso_le_one hc0 hc1)
  have hs1_le : s1 d ≤ s1 (1 / 20) := by
    have hm := YuHalf.Kernel.s_real_strictMonoOn.monotoneOn
      ⟨hd0.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hd1
    change 2 * s1 d ≤ 2 * s1 (1 / 20) at hm
    linarith
  have hmul_le : s1 d * (1 - S_iso c) ≤ s1 (1 / 20) * (1 - S_iso c) :=
    mul_le_mul_of_nonneg_right hs1_le h1mS_nn
  have hstrict : c ≠ 1 / 2 → s1 (1 / 20) * (1 - S_iso c) < s1 (1 / 2) - s1 c := by
    intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp := H_def_pos hc0 hlt
      unfold H_def at hp
      linarith
    · have hp := H_def_pos (by linarith : 0 ≤ 1 - c) (by linarith : 1 - c < 1 / 2)
      unfold H_def at hp
      rw [s1_symm, S_iso_symm] at hp
      linarith
  by_cases hhalf : c = 1 / 2
  · subst hhalf
    rw [S_iso_half, sub_self, mul_zero, sub_self]
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  · exact ⟨(lt_of_le_of_lt hmul_le (hstrict hhalf)).le, fun _ => lt_of_le_of_lt hmul_le (hstrict hhalf)⟩

/-! ### 4. Main High-Correlation Theorem `conj39At_highRho` (`9/10 ≤ |ρ| ≤ 1`) -/

private lemma isDictator_of_reflectMask {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → Bool) → ℝ} {m : ι → Bool}
    (hm : ∀ x, g x = f (QStab.reflectMask m x))
    (hd : QStab.IsDictator g) : QStab.IsDictator f := by
  have hfx : ∀ x, f x = g (QStab.reflectMask m x) := fun x => by
    have := hm (QStab.reflectMask m x)
    rw [QStab.reflectMask_reflectMask] at this
    exact this.symm
  have hsgn_xor : ∀ a b : Bool, QStab.sgn (xor a b) = if b then -QStab.sgn a else QStab.sgn a := by
    intro a b; cases a <;> cases b <;> simp [QStab.sgn]
  rcases hd with ⟨i, hi | hi⟩
  · refine ⟨i, ?_⟩
    cases hmi : m i
    · exact Or.inl fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp
    · exact Or.inr fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp
  · refine ⟨i, ?_⟩
    cases hmi : m i
    · exact Or.inr fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp
    · exact Or.inl fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp

private lemma specD_E_sub_sqrt2 {n : ℕ} (g : (Fin n → Bool) → Bool) :
    QStab.Spec.D (QStab.E (boolToSigned g)) - Real.sqrt 2 =
      s1 ((1 + QStab.E (boolToSigned g)) / 2) - s1 (1 / 2) := by
  have hb := bFun_one_add_div_two (abs_E_boolToSigned_le_one g)
  have hhalf := bFun_half_eq
  unfold bFun at hb hhalf
  linarith

private lemma conj39At_highRho_pos {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (h90 : 9 / 10 ≤ ρ) (hlt1 : ρ < 1) :
    MflConj39.Conj39At n ρ := by
  have hρ0 : 0 < ρ := by linarith
  have habs_ρ : |ρ| = ρ := abs_of_pos hρ0
  have hρ_abs_le : |ρ| ≤ 1 := by rw [habs_ρ]; exact hlt1.le
  set d : ℝ := (1 - ρ) / 2
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd1 : d ≤ 1 / 20 := by dsimp [d]; linarith
  have hρ_eq : 1 - 2 * d = ρ := by dsimp [d]; ring
  have hs_eq : YuHalf.Kernel.s_real d = 2 * s1 d := rfl
  have hs_pos : 0 < YuHalf.Kernel.s_real d := YuHalf.Kernel.s_real_pos hd0 (by linarith)
  have hs1d_pos : 0 < s1 d := by linarith
  have hmain : ∀ g : (Fin n → Bool) → Bool,
      MflConj39.tsallisHalfMI ρ g ≤ MflConj39.bFun (1 / 2) - MflConj39.bFun ((1 - |ρ|) / 2) ∧
      (MflConj39.tsallisHalfMI ρ g = MflConj39.bFun (1 / 2) - MflConj39.bFun ((1 - |ρ|) / 2) →
        MflConj39.isDictator g ∨ MflConj39.isAntiDictator g) := by
    intro g
    let f : (Fin n → Bool) → ℝ := boolToSigned g
    have hfB : QStab.IsBoolean f := isBoolean_boolToSigned g
    have hEf_abs : |QStab.E f| ≤ 1 := abs_E_boolToSigned_le_one g
    set c : ℝ := (1 + QStab.E f) / 2
    have hc0 : 0 ≤ c := by dsimp [c]; linarith [(abs_le.mp hEf_abs).1]
    have hc1 : c ≤ 1 := by dsimp [c]; linarith [(abs_le.mp hEf_abs).2]
    obtain ⟨h, hhB, hhM, hhE, hhle, hheq⟩ := QStab.compression_main hfB hρ0.le hlt1.le
    obtain ⟨hgm_le, hgm_eq⟩ := YuHalf.Induction.gm_invariant_monotone hd0 hd1 hhB hhM
    have hc_h : (1 + QStab.E h) / 2 = c := by rw [hhE]
    rw [hc_h] at hgm_le hgm_eq
    have havg_ge : Real.sqrt (YuHalf.Duality.y_gm d h * YuHalf.Duality.z_gm d h) ≤
        (YuHalf.Duality.y_gm d h + YuHalf.Duality.z_gm d h) / 2 :=
      YuHalf.Duality.sqrt_yz_le_avg
        (YuHalf.Duality.y_gm_nonneg hd0 hd1 hhB)
        (YuHalf.Duality.z_gm_nonneg hd0 hd1 hhB)
    have hyzD := YuHalf.Duality.yz_avg_eq_D hd0 hd1 hhB
    rw [hρ_eq] at hyzD
    obtain ⟨hprof_le, hprof_lt⟩ := profile_to_deficit_highRho hc0 hc1 hd0 hd1
    have hS_yz : (YuHalf.Kernel.s_real d / 2) * (S_iso c - 1) ≤
        QStab.E (fun x => QStab.Spec.D (QStab.T ρ h x)) - QStab.Spec.D ρ := by
      rw [hyzD]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hD_gap_h : QStab.Spec.D (QStab.E f) - Real.sqrt 2 ≤
        QStab.E (fun x => QStab.Spec.D (QStab.T ρ h x)) - QStab.Spec.D ρ := by
      have h1 : QStab.Spec.D (QStab.E f) - Real.sqrt 2 = -(s1 (1 / 2) - s1 c) := by
        linarith [specD_E_sub_sqrt2 g]
      have h2 : (YuHalf.Kernel.s_real d / 2) * (S_iso c - 1) = -(s1 d * (1 - S_iso c)) := by
        rw [hs_eq]; ring
      linarith
    have hgap := conj39_gap_eq_D hρ_abs_le g
    rw [habs_ρ] at hgap
    have hineq : MflConj39.tsallisHalfMI ρ g ≤
        MflConj39.bFun (1 / 2) - MflConj39.bFun ((1 - |ρ|) / 2) := by
      rw [habs_ρ]; linarith
    refine ⟨hineq, fun heq_ts => ?_⟩
    rw [habs_ρ] at heq_ts
    have hgap0 : (QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) - QStab.Spec.D ρ) -
        (QStab.Spec.D (QStab.E f) - Real.sqrt 2) = 0 := by linarith
    have heq_comp : QStab.E (fun x => QStab.Spec.D (QStab.T ρ h x)) =
        QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) := by linarith
    have hprof_eq : s1 d * (1 - S_iso c) = s1 (1 / 2) - s1 c := by
      have h1 : QStab.Spec.D (QStab.E f) - Real.sqrt 2 = -(s1 (1 / 2) - s1 c) := by
        linarith [specD_E_sub_sqrt2 g]
      have h2 : (YuHalf.Kernel.s_real d / 2) * (S_iso c - 1) = -(s1 d * (1 - S_iso c)) := by
        rw [hs_eq]; ring
      linarith
    have hc_half : c = 1 / 2 := by
      by_contra hne
      exact (hprof_lt hne).ne hprof_eq
    have hEh0 : QStab.E h = 0 := by
      have : (1 + QStab.E h) / 2 = 1 / 2 := by rw [hc_h, hc_half]
      linarith
    have hsqrt_eq : Real.sqrt (YuHalf.Duality.y_gm d h * YuHalf.Duality.z_gm d h) = S_iso c := by
      have hSc1 : S_iso c = 1 := by rw [hc_half, S_iso_half]
      have hDEf0 : QStab.Spec.D (QStab.E f) - Real.sqrt 2 = 0 := by
        have hsd := specD_E_sub_sqrt2 g
        change QStab.Spec.D (QStab.E f) - Real.sqrt 2 = s1 c - s1 (1 / 2) at hsd
        rw [hc_half, sub_self] at hsd
        exact hsd
      have havg_eq : (YuHalf.Duality.y_gm d h + YuHalf.Duality.z_gm d h) / 2 = S_iso c := by
        have hmul0 : (YuHalf.Kernel.s_real d / 2) *
            ((YuHalf.Duality.y_gm d h + YuHalf.Duality.z_gm d h) / 2 - 1) = 0 := by
          linarith [hyzD, hgap0, heq_comp, hDEf0]
        have hdiv_pos : 0 < YuHalf.Kernel.s_real d / 2 := by positivity
        rcases mul_eq_zero.mp hmul0 with hzero | hzero
        · exact absurd hzero hdiv_pos.ne'
        · linarith
      linarith
    have hnot_const : ¬QStab.Sec9.IsConst h := by
      intro hc
      let x0 : Fin n → Bool := fun _ => false
      have hhc : h = fun _ => h x0 := funext fun x => hc x x0
      have hEh_val : QStab.E h = h x0 := by rw [hhc, QStab.E_const]
      rcases hhB x0 with h1 | h1 <;> linarith
    have hh_dict : QStab.IsDictator h := (hgm_eq hsqrt_eq).resolve_left hnot_const
    obtain ⟨m, hm⟩ := hheq hρ0 hlt1 heq_comp
    have hf_dict : QStab.IsDictator f := isDictator_of_reflectMask hm hh_dict
    exact (isDictator_iff_qstab g).mpr hf_dict
  refine ⟨fun g => (hmain g).1, fun _ _ _ g => ⟨(hmain g).2, fun hdict => ?_⟩⟩
  have hf_dict : QStab.IsDictator (boolToSigned g) := (isDictator_iff_qstab g).mp hdict
  obtain ⟨_, hbal⟩ := hf_dict.isBoolean_and_balanced
  have hT : ∀ x, QStab.Spec.D (QStab.T ρ (boolToSigned g) x) = QStab.Spec.D ρ := by
    intro x
    obtain ⟨i, hi | hi⟩ := hf_dict
    · have hfe : boolToSigned g = fun y => QStab.sgn (y i) := funext hi
      rw [hfe, QStab.T_sgn]
      rcases QStab.sgn_eq_or (x i) with hxi | hxi <;> simp [hxi, QStab.D_neg]
    · have hfe : boolToSigned g = fun y => (-1 : ℝ) * QStab.sgn (y i) := by
        ext y; rw [hi y]; ring
      rw [hfe, QStab.T_smul, QStab.T_sgn]
      rcases QStab.sgn_eq_or (x i) with hxi | hxi <;> simp [hxi, QStab.D_neg]
  have hET : QStab.E (fun x => QStab.Spec.D (QStab.T ρ (boolToSigned g) x)) = QStab.Spec.D ρ := by
    simp_rw [hT]; exact QStab.E_const _
  have hgap := conj39_gap_eq_D hρ_abs_le g
  rw [hET, hbal, QStab.D_zero, habs_ρ] at hgap
  rw [habs_ρ]
  linarith

/-- Conjecture 3.9 (`MflConj39.Conj39At n ρ`) for `1 ≤ n` and `9/10 ≤ |ρ| ≤ 1`. -/
theorem conj39At_highRho (n : ℕ) (hn : 1 ≤ n) (ρ : ℝ) (hlo : 9 / 10 ≤ |ρ|) (hhi : |ρ| ≤ 1) :
    MflConj39.Conj39At n ρ := by
  suffices hpos : ∀ r : ℝ, 9 / 10 ≤ r → r ≤ 1 → MflConj39.Conj39At n r by
    rcases le_or_gt 0 ρ with h0 | h0
    · rw [abs_of_nonneg h0] at hlo hhi
      exact hpos ρ hlo hhi
    · rw [abs_of_neg h0] at hlo hhi
      exact (MflConj39.conj39At_neg_iff n ρ).mp (hpos (-ρ) hlo hhi)
  intro r hr_lo hr_hi
  rcases hr_hi.eq_or_lt with rfl | hr_lt1
  · exact MflConj39.conj39At_one n
  · exact conj39At_highRho_pos hn hr_lo hr_lt1

end MflConj39HighRho
