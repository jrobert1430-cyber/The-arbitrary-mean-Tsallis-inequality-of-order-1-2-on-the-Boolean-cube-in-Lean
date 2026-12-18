/-
  Conjecture 3.9 Regime III — `(S1)` Case 3 Soundness (`0 ≤ p₀ < p₁ ≤ 1`, `l = √p₀`, `u = √(1 - p₁)`).

  Contains:
    1. Case 3 `GMid` identity (`midNReal`, `midNReal_eq_NfunIII`) and algebraic reductions
       relating `(pairDIII, pairSIII, pairWIII)` at `(l², 1 - u²)` to `(y3Real, e3Real)`
       (`pairIneqIII_case3_of_z3_e3`).
    2. Pure-ℝ 2-point divided-difference reference engine (`BT3R`, `bt3RMidNFast`,
       `bt3RMidRFast`, `eval3R`, `eval3R_eq_real`).
    3. Soundness of `bt3BMidNFast`, `bt3BMidRFast`, `eval3B`, `pred3Direct2D`, and
       `pred3Direct3D` (`BT3BContains`, `bt3BMidNFast_sound`, `bt3BMidRFast_sound`,
       `eval3B_sound`, `pred3Direct2D_sound`, `pred3Direct3D_sound`).

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39RegimeIIIS1Case2

namespace MflConj39RegimeIIIS1Case3

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound
open MflConj39RegimeIIIADSound MflConj39RegimeIIIStep1
open MflConj39RegimeIIIS1Case1 MflConj39RegimeIIIS1Case2
open QStab QStab.Sec9

/-! ### 1. Case 3 `GMid` Identity and Algebraic Reduction -/

/-- Algebraic formula matching `bt3BMidNFast` and `bt3A*MidNFast` at any `y` with `|y| < 1`. -/
noncomputable def midNReal (LG UG VG y : ℝ) : ℝ :=
  let g := Real.sqrt (1 - y ^ 2)
  let inv1pg := (1 + g)⁻¹
  let ay := 1 - y * inv1pg
  let h := 2 * y * g
  let lam := LG + h * (UG + h * VG)
  let eta := (1 + h * lam)⁻¹
  let yGlam := y + g * lam
  let prod1 := ay * (yGlam * eta)
  2 * prod1

lemma midNReal_eq_NfunIII {LG UG VG : ℝ} {y : ℝ} (_hy0 : -1 < y) (_hy1 : y < 1) :
    midNReal LG UG VG y = NfunIII LG UG VG y := by
  unfold midNReal NfunIII etayIII lamIII hy ay cy
  have hg : 0 ≤ Real.sqrt (1 - y ^ 2) := Real.sqrt_nonneg _
  have h1g : 1 + Real.sqrt (1 - y ^ 2) ≠ 0 := by positivity
  field_simp [h1g]

/-- Clean algebraic form of `(y3, e3)` on `0 ≤ l`, `0 ≤ u`, `l² + u² < 1`, `0 < d < 1/2`. -/
noncomputable def y3Real (LG UG VG l u d : ℝ) : ℝ :=
  let z3 := 1 - l ^ 2 - u ^ 2
  let lp := Real.sqrt (l ^ 2 + d * z3)
  let up := Real.sqrt (u ^ 2 + d * z3)
  ((lp ^ 2 * midNReal LG UG VG lp - l ^ 2 * midNReal LG UG VG l) +
   (up * midRReal LG UG VG up - u * midRReal LG UG VG u)) / (d * z3)

noncomputable def e3Real (LG UG VG g0 alpha Lam mu l u d : ℝ) : ℝ :=
  let z3 := 1 - l ^ 2 - u ^ 2
  let y3 := y3Real LG UG VG l u d
  let k3 := y3 * (8 * (1 - d))⁻¹ * z3⁻¹
  let t1 := u * midRReal LG UG VG u
  let t0 := l ^ 2 * midNReal LG UG VG l
  let lamTerm := 4 * d * (1 - d) * z3 ^ 2 * k3
  let theta := 1 - (t1 - t0) * g0⁻¹ * z3⁻¹
  k3 * (alpha * t1 + (1 - alpha) * t0 + Lam * lamTerm) - mu * theta ^ 2

private lemma one_add_hy_lam_ne_zero {c : CellIII} (hs : CellSaneIII c)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    1 + hy y * lamIII c.LG c.UG c.VG (hy y) ≠ 0 := by
  have hlam := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hhy0 : 0 ≤ hy y := by unfold hy cy; positivity
  have hhy1 : hy y ≤ 1 := by
    have hcy2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
    unfold hy
    nlinarith only [hcy2, sq_nonneg (y - cy y)]
  have hl := hlam (hy y) hhy0 hhy1
  have hl_prod : 0 ≤ hy y * lamIII c.LG c.UG c.VG (hy y) := mul_nonneg hhy0 hl.le
  linarith only [hl_prod]

lemma pairDIII_case3_eq {c : CellIII} (hs : CellSaneIII c)
    {δ l u : ℝ} (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hlu : l ^ 2 + u ^ 2 < 1) :
    pairDIII c δ (l ^ 2) (1 - u ^ 2) =
      δ * (1 - l ^ 2 - u ^ 2) * y3Real c.LG c.UG c.VG l u δ / 2 := by
  have hδ0 : 0 < δ := lt_of_lt_of_le hs.2.2.2.2.2.2.2.2.2.2.2.1 hd0
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt hd1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz3_pos : 0 < 1 - l ^ 2 - u ^ 2 := by linarith
  have hl1 : l < 1 := by nlinarith
  have hu1 : u < 1 := by nlinarith
  set lp2 := l ^ 2 + δ * (1 - l ^ 2 - u ^ 2)
  set up2 := u ^ 2 + δ * (1 - l ^ 2 - u ^ 2)
  have hlp0 : 0 ≤ lp2 := by positivity
  have hlp1 : lp2 < 1 := by nlinarith
  have hup0 : 0 ≤ up2 := by positivity
  have hup1 : up2 < 1 := by nlinarith
  set lp := Real.sqrt lp2
  set up := Real.sqrt up2
  have hlp_sq : lp ^ 2 = lp2 := Real.sq_sqrt hlp0
  have hup_sq : up ^ 2 = up2 := Real.sq_sqrt hup0
  have hlp_nn : 0 ≤ lp := Real.sqrt_nonneg _
  have hup_nn : 0 ≤ up := Real.sqrt_nonneg _
  have hlp_lt : lp < 1 := by nlinarith
  have hup_lt : up < 1 := by nlinarith
  have hpδ : l ^ 2 + δ * ((1 - u ^ 2) - l ^ 2) = lp ^ 2 := by
    rw [hlp_sq]; simp only [lp2]; ring
  have hp1δ : l ^ 2 + (1 - δ) * ((1 - u ^ 2) - l ^ 2) = 1 - up ^ 2 := by
    rw [hup_sq]; simp only [up2]; ring
  unfold pairDIII
  rw [hpδ, hp1δ]
  rw [GMid_sq_eq_N hlp_nn hlp_lt.le (one_add_hy_lam_ne_zero hs hlp_nn hlp_lt),
      GMid_one_sub_sq_eq_R hup_nn hup_lt.le (one_add_hy_lam_ne_zero hs hup_nn hup_lt),
      GMid_sq_eq_N hl0 hl1.le (one_add_hy_lam_ne_zero hs hl0 hl1),
      GMid_one_sub_sq_eq_R hu0 hu1.le (one_add_hy_lam_ne_zero hs hu0 hu1)]
  rw [← midNReal_eq_NfunIII (by linarith) hlp_lt,
      ← midRReal_eq_RfunIII (by linarith) hup_lt,
      ← midNReal_eq_NfunIII (by linarith) hl1,
      ← midRReal_eq_RfunIII (by linarith) hu1]
  unfold y3Real
  have hden : δ * (1 - l ^ 2 - u ^ 2) ≠ 0 := by positivity
  dsimp only
  have hlp_z : Real.sqrt (l ^ 2 + δ * (1 - l ^ 2 - u ^ 2)) = lp := rfl
  have hup_z : Real.sqrt (u ^ 2 + δ * (1 - l ^ 2 - u ^ 2)) = up := rfl
  rw [hlp_z, hup_z]
  field_simp [hden]
  ring

lemma pairSIII_case3_eq {c : CellIII} (hs : CellSaneIII c)
    {l u : ℝ} (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hlu : l ^ 2 + u ^ 2 < 1) :
    pairSIII c (l ^ 2) (1 - u ^ 2) =
      c.alpha * (u * midRReal c.LG c.UG c.VG u) +
        (1 - c.alpha) * (l ^ 2 * midNReal c.LG c.UG c.VG l) := by
  have hl1 : l < 1 := by nlinarith
  have hu1 : u < 1 := by nlinarith
  unfold pairSIII
  rw [GMid_one_sub_sq_eq_R hu0 hu1.le (one_add_hy_lam_ne_zero hs hu0 hu1),
      GMid_sq_eq_N hl0 hl1.le (one_add_hy_lam_ne_zero hs hl0 hl1),
      ← midRReal_eq_RfunIII (by linarith) hu1,
      ← midNReal_eq_NfunIII (by linarith) hl1]

lemma pairWIII_case3_eq {c : CellIII} (hs : CellSaneIII c)
    {l u : ℝ} (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hlu : l ^ 2 + u ^ 2 < 1) :
    pairWIII c (l ^ 2) (1 - u ^ 2) =
      (1 - l ^ 2 - u ^ 2) *
        (1 - (u * midRReal c.LG c.UG c.VG u - l ^ 2 * midNReal c.LG c.UG c.VG l) *
          c.g0⁻¹ * (1 - l ^ 2 - u ^ 2)⁻¹) := by
  have hLG := hs.2.2.2.2.2.1
  have hg0 := hs.2.2.2.2.2.2.1
  have hg0_pos : 0 < c.g0 := by linarith
  have hl1 : l < 1 := by nlinarith
  have hu1 : u < 1 := by nlinarith
  have hz3_ne : 1 - l ^ 2 - u ^ 2 ≠ 0 := by linarith
  unfold pairWIII
  rw [GMid_one_sub_sq_eq_R hu0 hu1.le (one_add_hy_lam_ne_zero hs hu0 hu1),
      GMid_sq_eq_N hl0 hl1.le (one_add_hy_lam_ne_zero hs hl0 hl1),
      ← midRReal_eq_RfunIII (by linarith) hu1,
      ← midNReal_eq_NfunIII (by linarith) hl1]
  field_simp [hg0_pos.ne', hz3_ne]
  ring

theorem pairIneqIII_case3_of_z3_e3 {c : CellIII} (hs : CellSaneIII c)
    {δ l u : ℝ} (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hlu : l ^ 2 + u ^ 2 < 1)
    (hy3 : 0 < y3Real c.LG c.UG c.VG l u δ)
    (he3 : 0 < e3Real c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu l u δ) :
    0 < pairDIII c δ (l ^ 2) (1 - u ^ 2) ∧
      4 * δ * (1 - δ) * c.mu * pairWIII c (l ^ 2) (1 - u ^ 2) ^ 2 <
        pairDIII c δ (l ^ 2) (1 - u ^ 2) *
          (pairSIII c (l ^ 2) (1 - u ^ 2) +
            c.Lam * pairDIII c δ (l ^ 2) (1 - u ^ 2)) := by
  have hδ0 : 0 < δ := lt_of_lt_of_le hs.2.2.2.2.2.2.2.2.2.2.2.1 hd0
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt hd1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ_om : 0 < 1 - δ := by linarith
  have hz3_pos : 0 < 1 - l ^ 2 - u ^ 2 := by linarith
  have hD := pairDIII_case3_eq hs hd0 hd1 hl0 hu0 hlu
  have hS := pairSIII_case3_eq hs hl0 hu0 hlu
  have hW := pairWIII_case3_eq hs hl0 hu0 hlu
  refine ⟨?_, ?_⟩
  · rw [hD]; positivity
  · rw [hD, hS, hW]
    have he3' : 0 < (4 * δ * (1 - δ) * (1 - l ^ 2 - u ^ 2) ^ 2) *
        e3Real c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu l u δ := by positivity
    unfold e3Real at he3'
    dsimp only at he3'
    have hs_eq : (4 * δ * (1 - δ) * (1 - l ^ 2 - u ^ 2) ^ 2) *
        (y3Real c.LG c.UG c.VG l u δ * (8 * (1 - δ))⁻¹ * (1 - l ^ 2 - u ^ 2)⁻¹ *
          (c.alpha * (u * midRReal c.LG c.UG c.VG u) +
            (1 - c.alpha) * (l ^ 2 * midNReal c.LG c.UG c.VG l) +
            c.Lam * (4 * δ * (1 - δ) * (1 - l ^ 2 - u ^ 2) ^ 2 *
              (y3Real c.LG c.UG c.VG l u δ * (8 * (1 - δ))⁻¹ * (1 - l ^ 2 - u ^ 2)⁻¹))) -
          c.mu * (1 - (u * midRReal c.LG c.UG c.VG u - l ^ 2 * midNReal c.LG c.UG c.VG l) *
            c.g0⁻¹ * (1 - l ^ 2 - u ^ 2)⁻¹) ^ 2) =
        (δ * (1 - l ^ 2 - u ^ 2) * y3Real c.LG c.UG c.VG l u δ / 2) *
          (c.alpha * (u * midRReal c.LG c.UG c.VG u) +
            (1 - c.alpha) * (l ^ 2 * midNReal c.LG c.UG c.VG l) +
            c.Lam * (δ * (1 - l ^ 2 - u ^ 2) * y3Real c.LG c.UG c.VG l u δ / 2)) -
          4 * δ * (1 - δ) * c.mu *
            ((1 - l ^ 2 - u ^ 2) * (1 - (u * midRReal c.LG c.UG c.VG u -
              l ^ 2 * midNReal c.LG c.UG c.VG l) * c.g0⁻¹ * (1 - l ^ 2 - u ^ 2)⁻¹)) ^ 2 := by
      field_simp [hδ_om.ne', hz3_pos.ne']
      ring
    rw [hs_eq] at he3'
    linarith only [he3']

/-! ### 2. Pure-ℝ 2-Point Divided-Difference Reference Engine (`BT3R`, `eval3R`) -/

structure BT3R where
  c0  : ℝ
  c1  : ℝ
  c01 : ℝ

noncomputable def bt3RMidNFast (LG UG VG l lp : ℝ) : BT3R :=
  let g20 := 1 - l * l
  let g21 := 1 - lp * lp
  let g0 := Real.sqrt g20; let g1 := Real.sqrt g21
  let gam01 := -(l + lp) / (g0 + g1)
  let inv1pg0 := (1 + g0)⁻¹; let inv1pg1 := (1 + g1)⁻¹
  let inv1pg01 := (-gam01 * inv1pg0) * inv1pg1
  let ay0 := 1 - l * inv1pg0
  let ay1 := 1 - lp * inv1pg1
  let ay01 := -(l * inv1pg01 + inv1pg1)
  let lg0 := l * g0; let lg1 := lp * g1
  let lg01 := l * gam01 + g1
  let h0 := 2 * lg0; let h1 := 2 * lg1; let h01 := 2 * lg01
  let h20 := h0 * h0; let h21 := h1 * h1; let h201 := (h0 + h1) * h01
  let lam0 := LG + (h0 * UG + h20 * VG)
  let lam1 := LG + (h1 * UG + h21 * VG)
  let lam01 := h01 * UG + h201 * VG
  let d0 := 1 + h0 * lam0; let d1 := 1 + h1 * lam1
  let d01 := h0 * lam01 + h01 * lam1
  let eta0 := d0⁻¹; let eta1 := d1⁻¹
  let eta01 := (-d01 * eta0) * eta1
  let num0 := l + g0 * lam0; let num1 := lp + g1 * lam1
  let num01 := 1 + (g0 * lam01 + gam01 * lam1)
  let ne0 := num0 * eta0; let ne1 := num1 * eta1
  let ne01 := num0 * eta01 + num01 * eta1
  { c0 := (ay0 * ne0) * 2
   , c1 := (ay1 * ne1) * 2
   , c01 := (ay0 * ne01 + ay01 * ne1) * 2 }

noncomputable def bt3RMidRFast (LG UG VG u up : ℝ) : BT3R :=
  let g20 := 1 - u * u
  let g21 := 1 - up * up
  let g0 := Real.sqrt g20; let g1 := Real.sqrt g21
  let gam01 := -(u + up) / (g0 + g1)
  let inv1pg0 := (1 + g0)⁻¹; let inv1pg1 := (1 + g1)⁻¹
  let inv1pg01 := (-gam01 * inv1pg0) * inv1pg1
  let ay0 := 1 - u * inv1pg0
  let ay1 := 1 - up * inv1pg1
  let ay01 := -(u * inv1pg01 + inv1pg1)
  let lg0 := u * g0; let lg1 := up * g1
  let lg01 := u * gam01 + g1
  let h0 := 2 * lg0; let h1 := 2 * lg1; let h01 := 2 * lg01
  let h20 := h0 * h0; let h21 := h1 * h1; let h201 := (h0 + h1) * h01
  let lam0 := LG + (h0 * UG + h20 * VG)
  let lam1 := LG + (h1 * UG + h21 * VG)
  let lam01 := h01 * UG + h201 * VG
  let d0 := 1 + h0 * lam0; let d1 := 1 + h1 * lam1
  let d01 := h0 * lam01 + h01 * lam1
  let eta0 := d0⁻¹; let eta1 := d1⁻¹
  let eta01 := (-d01 * eta0) * eta1
  let num0 := g0 + u * lam0; let num1 := g1 + up * lam1
  let num01 := gam01 + (u * lam01 + lam1)
  let ne0 := num0 * eta0; let ne1 := num1 * eta1
  let ne01 := num0 * eta01 + num01 * eta1
  let ga0 := g0 * ay0; let ga1 := g1 * ay1
  let ga01 := g0 * ay01 + gam01 * ay1
  { c0 := (ga0 * ne0) * 2
   , c1 := (ga1 * ne1) * 2
   , c01 := (ga0 * ne01 + ga01 * ne1) * 2 }

noncomputable def eval3R (LG UG VG g0 alpha Lam mu l u d : ℝ) : ℝ × ℝ :=
  let sRho2 := (4 * d) * (1 - d)
  let inv8omD := (8 * (1 - d))⁻¹
  let l2 := l * l; let u2 := u * u
  let z3 := (1 - l2) - u2
  let dz := d * z3
  let lp := Real.sqrt (l2 + dz)
  let up := Real.sqrt (u2 + dz)
  let nTup := bt3RMidNFast LG UG VG l lp
  let rTup := bt3RMidRFast LG UG VG u up
  let y3 := (nTup.c1 + (l2 * nTup.c01) / (l + lp)) +
            (rTup.c1 + u * rTup.c01) / (u + up)
  let invZ3 := z3⁻¹
  let k3 := (y3 * inv8omD) * invZ3
  let t1 := u * rTup.c0
  let t0 := l2 * nTup.c0
  let lamTerm := (sRho2 * (z3 * z3)) * k3
  let theta := 1 - ((t1 - t0) * g0⁻¹) * invZ3
  let e3 := k3 * ((alpha * t1 + (1 - alpha) * t0) + Lam * lamTerm) - mu * (theta * theta)
  (y3, e3)

private lemma bt3_common_dd {c : CellIII} (hs : CellSaneIII c) {y0 y1 : ℝ}
    (hy0a : 0 ≤ y0) (hy0b : y0 < 1) (hy1a : 0 ≤ y1) (hy1b : y1 < 1) :
    let g0 := Real.sqrt (1 - y0 * y0)
    let g1 := Real.sqrt (1 - y1 * y1)
    let gam01 := -(y0 + y1) / (g0 + g1)
    let inv1pg0 := (1 + g0)⁻¹; let inv1pg1 := (1 + g1)⁻¹
    let inv1pg01 := (-gam01 * inv1pg0) * inv1pg1
    let ay0 := 1 - y0 * inv1pg0; let ay1 := 1 - y1 * inv1pg1
    let ay01 := -(y0 * inv1pg01 + inv1pg1)
    let lg0 := y0 * g0; let lg1 := y1 * g1; let lg01 := y0 * gam01 + g1
    let h0 := 2 * lg0; let h1 := 2 * lg1; let h01 := 2 * lg01
    let h20 := h0 * h0; let h21 := h1 * h1; let h201 := (h0 + h1) * h01
    let lam0 := c.LG + (h0 * c.UG + h20 * c.VG)
    let lam1 := c.LG + (h1 * c.UG + h21 * c.VG)
    let lam01 := h01 * c.UG + h201 * c.VG
    let d0 := 1 + h0 * lam0; let d1 := 1 + h1 * lam1
    let d01 := h0 * lam01 + h01 * lam1
    let eta0 := d0⁻¹; let eta1 := d1⁻¹; let eta01 := (-d01 * eta0) * eta1
    let Δ := y1 - y0
    g1 - g0 = gam01 * Δ ∧
    inv1pg1 - inv1pg0 = inv1pg01 * Δ ∧
    ay1 - ay0 = ay01 * Δ ∧
    lam1 - lam0 = lam01 * Δ ∧
    eta1 - eta0 = eta01 * Δ := by
  have hlam := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hg : ∀ y : ℝ, 0 ≤ y → y < 1 →
      0 < 1 - y ^ 2 ∧ 0 < Real.sqrt (1 - y ^ 2) ∧ 1 + Real.sqrt (1 - y ^ 2) ≠ 0 ∧
      1 + (2 * (y * Real.sqrt (1 - y ^ 2))) *
        (c.LG + (2 * (y * Real.sqrt (1 - y ^ 2)) * c.UG +
          (2 * (y * Real.sqrt (1 - y ^ 2)) * (2 * (y * Real.sqrt (1 - y ^ 2)))) * c.VG)) ≠ 0 := by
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
    have hl_eq : 2 * (y * Real.sqrt (1 - y ^ 2)) *
        (c.LG + (2 * (y * Real.sqrt (1 - y ^ 2)) * c.UG +
          (2 * (y * Real.sqrt (1 - y ^ 2)) * (2 * (y * Real.sqrt (1 - y ^ 2)))) * c.VG)) =
        (2 * y * Real.sqrt (1 - y ^ 2)) *
          (c.LG + (2 * y * Real.sqrt (1 - y ^ 2)) * (c.UG + (2 * y * Real.sqrt (1 - y ^ 2)) * c.VG)) := by
      ring
    rw [hl_eq]
    have hp := mul_nonneg hhy0 hl.le
    linarith only [hp]
  obtain ⟨h0a, h0b, h0c, h0d⟩ := hg y0 hy0a hy0b
  obtain ⟨h1a, h1b, h1c, h1d⟩ := hg y1 hy1a hy1b
  dsimp only
  set g0 := Real.sqrt (1 - y0 * y0)
  set g1 := Real.sqrt (1 - y1 * y1)
  have hg0_sq : g0 ^ 2 = 1 - y0 ^ 2 := by
    calc g0 ^ 2 = 1 - y0 * y0 := Real.sq_sqrt (by nlinarith)
      _ = 1 - y0 ^ 2 := by ring
  have hg1_sq : g1 ^ 2 = 1 - y1 ^ 2 := by
    calc g1 ^ 2 = 1 - y1 * y1 := Real.sq_sqrt (by nlinarith)
      _ = 1 - y1 ^ 2 := by ring
  have hg0_pos : 0 < g0 := Real.sqrt_pos.mpr (by nlinarith)
  have hg1_pos : 0 < g1 := Real.sqrt_pos.mpr (by nlinarith)
  have hgs_ne : g0 + g1 ≠ 0 := by positivity
  have h1g0_ne : 1 + g0 ≠ 0 := by positivity
  have h1g1_ne : 1 + g1 ≠ 0 := by positivity
  have hd0_ne : 1 + 2 * (y0 * g0) * (c.LG + (2 * (y0 * g0) * c.UG + (2 * (y0 * g0) * (2 * (y0 * g0))) * c.VG)) ≠ 0 := by
    simpa only [sq] using h0d
  have hd1_ne : 1 + 2 * (y1 * g1) * (c.LG + (2 * (y1 * g1) * c.UG + (2 * (y1 * g1) * (2 * (y1 * g1))) * c.VG)) ≠ 0 := by
    simpa only [sq] using h1d
  have hgam : g1 - g0 = -(y0 + y1) / (g0 + g1) * (y1 - y0) := by
    rw [div_mul_eq_mul_div, eq_div_iff hgs_ne]
    linear_combination hg1_sq - hg0_sq
  have hinv1pg' : (1 + g1)⁻¹ - (1 + g0)⁻¹ = -(g1 - g0) * (1 + g0)⁻¹ * (1 + g1)⁻¹ := by
    field_simp [h1g0_ne, h1g1_ne]; ring
  have hinv1pg : (1 + g1)⁻¹ - (1 + g0)⁻¹ =
      (-(-(y0 + y1) / (g0 + g1)) * (1 + g0)⁻¹) * (1 + g1)⁻¹ * (y1 - y0) := by
    rw [hinv1pg', hgam]; ring
  have hay : (1 - y1 * (1 + g1)⁻¹) - (1 - y0 * (1 + g0)⁻¹) =
      -(y0 * ((-(-(y0 + y1) / (g0 + g1)) * (1 + g0)⁻¹) * (1 + g1)⁻¹) + (1 + g1)⁻¹) * (y1 - y0) := by
    linear_combination -y0 * hinv1pg
  have hlg : y1 * g1 - y0 * g0 = (y0 * (-(y0 + y1) / (g0 + g1)) + g1) * (y1 - y0) := by
    linear_combination y0 * hgam
  have hh : 2 * (y1 * g1) - 2 * (y0 * g0) = 2 * (y0 * (-(y0 + y1) / (g0 + g1)) + g1) * (y1 - y0) := by
    linear_combination 2 * hlg
  have hh2 : (2 * (y1 * g1)) * (2 * (y1 * g1)) - (2 * (y0 * g0)) * (2 * (y0 * g0)) =
      (2 * (y0 * g0) + 2 * (y1 * g1)) * (2 * (y0 * (-(y0 + y1) / (g0 + g1)) + g1)) * (y1 - y0) := by
    linear_combination (2 * (y0 * g0) + 2 * (y1 * g1)) * hh
  have hlam' : (c.LG + (2 * (y1 * g1) * c.UG + 2 * (y1 * g1) * (2 * (y1 * g1)) * c.VG)) -
      (c.LG + (2 * (y0 * g0) * c.UG + 2 * (y0 * g0) * (2 * (y0 * g0)) * c.VG)) =
      (2 * (y0 * (-(y0 + y1) / (g0 + g1)) + g1) * c.UG +
        (2 * (y0 * g0) + 2 * (y1 * g1)) * (2 * (y0 * (-(y0 + y1) / (g0 + g1)) + g1)) * c.VG) * (y1 - y0) := by
    linear_combination c.UG * hh + c.VG * hh2
  have hd_diff : (1 + 2 * (y1 * g1) * (c.LG + (2 * (y1 * g1) * c.UG + 2 * (y1 * g1) * (2 * (y1 * g1)) * c.VG))) -
      (1 + 2 * (y0 * g0) * (c.LG + (2 * (y0 * g0) * c.UG + 2 * (y0 * g0) * (2 * (y0 * g0)) * c.VG))) =
      (2 * (y0 * g0) * (2 * (y0 * (-(y0 + y1) / (g0 + g1)) + g1) * c.UG +
          (2 * (y0 * g0) + 2 * (y1 * g1)) * (2 * (y0 * (-(y0 + y1) / (g0 + g1)) + g1)) * c.VG) +
        2 * (y0 * (-(y0 + y1) / (g0 + g1)) + g1) *
          (c.LG + (2 * (y1 * g1) * c.UG + 2 * (y1 * g1) * (2 * (y1 * g1)) * c.VG))) * (y1 - y0) := by
    linear_combination (2 * (y0 * g0)) * hlam' +
      (c.LG + (2 * (y1 * g1) * c.UG + 2 * (y1 * g1) * (2 * (y1 * g1)) * c.VG)) * hh
  have heta' : (1 + 2 * (y1 * g1) * (c.LG + (2 * (y1 * g1) * c.UG + 2 * (y1 * g1) * (2 * (y1 * g1)) * c.VG)))⁻¹ -
      (1 + 2 * (y0 * g0) * (c.LG + (2 * (y0 * g0) * c.UG + 2 * (y0 * g0) * (2 * (y0 * g0)) * c.VG)))⁻¹ =
      -((1 + 2 * (y1 * g1) * (c.LG + (2 * (y1 * g1) * c.UG + 2 * (y1 * g1) * (2 * (y1 * g1)) * c.VG))) -
        (1 + 2 * (y0 * g0) * (c.LG + (2 * (y0 * g0) * c.UG + 2 * (y0 * g0) * (2 * (y0 * g0)) * c.VG)))) *
        (1 + 2 * (y0 * g0) * (c.LG + (2 * (y0 * g0) * c.UG + 2 * (y0 * g0) * (2 * (y0 * g0)) * c.VG)))⁻¹ *
        (1 + 2 * (y1 * g1) * (c.LG + (2 * (y1 * g1) * c.UG + 2 * (y1 * g1) * (2 * (y1 * g1)) * c.VG)))⁻¹ := by
    have hinv_sub : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → b⁻¹ - a⁻¹ = -(b - a) * a⁻¹ * b⁻¹ := by
      intro a b ha hb; field_simp [ha, hb]; ring
    exact hinv_sub _ _ hd0_ne hd1_ne
  have heta : (1 + 2 * (y1 * g1) * (c.LG + (2 * (y1 * g1) * c.UG + 2 * (y1 * g1) * (2 * (y1 * g1)) * c.VG)))⁻¹ -
      (1 + 2 * (y0 * g0) * (c.LG + (2 * (y0 * g0) * c.UG + 2 * (y0 * g0) * (2 * (y0 * g0)) * c.VG)))⁻¹ =
      (-(2 * (y0 * g0) * (2 * (y0 * (-(y0 + y1) / (g0 + g1)) + g1) * c.UG +
          (2 * (y0 * g0) + 2 * (y1 * g1)) * (2 * (y0 * (-(y0 + y1) / (g0 + g1)) + g1)) * c.VG) +
        2 * (y0 * (-(y0 + y1) / (g0 + g1)) + g1) *
          (c.LG + (2 * (y1 * g1) * c.UG + 2 * (y1 * g1) * (2 * (y1 * g1)) * c.VG))) *
        (1 + 2 * (y0 * g0) * (c.LG + (2 * (y0 * g0) * c.UG + 2 * (y0 * g0) * (2 * (y0 * g0)) * c.VG)))⁻¹) *
        (1 + 2 * (y1 * g1) * (c.LG + (2 * (y1 * g1) * c.UG + 2 * (y1 * g1) * (2 * (y1 * g1)) * c.VG)))⁻¹ *
        (y1 - y0) := by
    rw [heta', hd_diff]; ring
  exact ⟨hgam, hinv1pg, hay, hlam', heta⟩

private lemma bt3RMidNFast_dd {c : CellIII} (hs : CellSaneIII c) {l lp : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l < 1) (hlp0 : 0 ≤ lp) (hlp1 : lp < 1) :
    let n := bt3RMidNFast c.LG c.UG c.VG l lp
    n.c0 = midNReal c.LG c.UG c.VG l ∧
    n.c1 = midNReal c.LG c.UG c.VG lp ∧
    n.c1 - n.c0 = n.c01 * (lp - l) := by
  obtain ⟨hgam, _, hay, hlam, heta⟩ := bt3_common_dd hs hl0 hl1 hlp0 hlp1
  dsimp only [bt3RMidNFast]
  refine ⟨?_, ?_, ?_⟩
  · unfold midNReal; dsimp only; ring_nf
  · unfold midNReal; dsimp only; ring_nf
  · set g0 := Real.sqrt (1 - l * l)
    set g1 := Real.sqrt (1 - lp * lp)
    set gam01 := -(l + lp) / (g0 + g1)
    set inv1pg0 := (1 + g0)⁻¹
    set inv1pg1 := (1 + g1)⁻¹
    set inv1pg01 := (-gam01 * inv1pg0) * inv1pg1
    set ay0 := 1 - l * inv1pg0
    set ay1 := 1 - lp * inv1pg1
    set ay01 := -(l * inv1pg01 + inv1pg1)
    set lg0 := l * g0; set lg1 := lp * g1; set lg01 := l * gam01 + g1
    set h0 := 2 * lg0; set h1 := 2 * lg1; set h01 := 2 * lg01
    set h20 := h0 * h0; set h21 := h1 * h1; set h201 := (h0 + h1) * h01
    set lam0 := c.LG + (h0 * c.UG + h20 * c.VG)
    set lam1 := c.LG + (h1 * c.UG + h21 * c.VG)
    set lam01 := h01 * c.UG + h201 * c.VG
    set d0 := 1 + h0 * lam0; set d1 := 1 + h1 * lam1
    set d01 := h0 * lam01 + h01 * lam1
    set eta0 := d0⁻¹; set eta1 := d1⁻¹; set eta01 := (-d01 * eta0) * eta1
    set num0 := l + g0 * lam0; set num1 := lp + g1 * lam1
    set num01 := 1 + (g0 * lam01 + gam01 * lam1)
    set ne0 := num0 * eta0; set ne1 := num1 * eta1
    set ne01 := num0 * eta01 + num01 * eta1
    have hnum : num1 - num0 = num01 * (lp - l) := by
      dsimp only [num0, num1, num01]
      linear_combination g0 * hlam + lam1 * hgam
    have hne : ne1 - ne0 = ne01 * (lp - l) := by
      dsimp only [ne0, ne1, ne01]
      linear_combination num0 * heta + eta1 * hnum
    linear_combination (2 * ay0) * hne + (2 * ne1) * hay

private lemma bt3RMidRFast_dd {c : CellIII} (hs : CellSaneIII c) {u up : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hup0 : 0 ≤ up) (hup1 : up < 1) :
    let r := bt3RMidRFast c.LG c.UG c.VG u up
    r.c0 = midRReal c.LG c.UG c.VG u ∧
    r.c1 = midRReal c.LG c.UG c.VG up ∧
    r.c1 - r.c0 = r.c01 * (up - u) := by
  obtain ⟨hgam, _, hay, hlam, heta⟩ := bt3_common_dd hs hu0 hu1 hup0 hup1
  dsimp only [bt3RMidRFast]
  refine ⟨?_, ?_, ?_⟩
  · unfold midRReal; dsimp only; simp only [← sq]; rw [add_comm 1 (Real.sqrt (1 - u ^ 2))]; ring
  · unfold midRReal; dsimp only; simp only [← sq]; rw [add_comm 1 (Real.sqrt (1 - up ^ 2))]; ring
  · set g0 := Real.sqrt (1 - u * u)
    set g1 := Real.sqrt (1 - up * up)
    set gam01 := -(u + up) / (g0 + g1)
    set inv1pg0 := (1 + g0)⁻¹
    set inv1pg1 := (1 + g1)⁻¹
    set inv1pg01 := (-gam01 * inv1pg0) * inv1pg1
    set ay0 := 1 - u * inv1pg0
    set ay1 := 1 - up * inv1pg1
    set ay01 := -(u * inv1pg01 + inv1pg1)
    set lg0 := u * g0; set lg1 := up * g1; set lg01 := u * gam01 + g1
    set h0 := 2 * lg0; set h1 := 2 * lg1; set h01 := 2 * lg01
    set h20 := h0 * h0; set h21 := h1 * h1; set h201 := (h0 + h1) * h01
    set lam0 := c.LG + (h0 * c.UG + h20 * c.VG)
    set lam1 := c.LG + (h1 * c.UG + h21 * c.VG)
    set lam01 := h01 * c.UG + h201 * c.VG
    set d0 := 1 + h0 * lam0; set d1 := 1 + h1 * lam1
    set d01 := h0 * lam01 + h01 * lam1
    set eta0 := d0⁻¹; set eta1 := d1⁻¹; set eta01 := (-d01 * eta0) * eta1
    set num0 := g0 + u * lam0; set num1 := g1 + up * lam1
    set num01 := gam01 + (u * lam01 + lam1)
    set ne0 := num0 * eta0; set ne1 := num1 * eta1
    set ne01 := num0 * eta01 + num01 * eta1
    set ga0 := g0 * ay0; set ga1 := g1 * ay1
    set ga01 := g0 * ay01 + gam01 * ay1
    have hnum : num1 - num0 = num01 * (up - u) := by
      dsimp only [num0, num1, num01]
      linear_combination hgam + u * hlam
    have hne : ne1 - ne0 = ne01 * (up - u) := by
      dsimp only [ne0, ne1, ne01]
      linear_combination num0 * heta + eta1 * hnum
    have hga : ga1 - ga0 = ga01 * (up - u) := by
      dsimp only [ga0, ga1, ga01]
      linear_combination g0 * hay + ay1 * hgam
    linear_combination (2 * ga0) * hne + (2 * ne1) * hga

/-- Link `eval3R` to `(y3Real, e3Real)` on `0 ≤ l`, `0 ≤ u`, `l² + u² < 1`, `c.d0 ≤ d ≤ c.d1`. -/
theorem eval3R_eq_real {c : CellIII} (hs : CellSaneIII c)
    {l u d : ℝ} (hd0 : c.d0 ≤ d) (hd1 : d ≤ c.d1)
    (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hlu : l ^ 2 + u ^ 2 < 1) :
    eval3R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu l u d =
      (y3Real c.LG c.UG c.VG l u d,
       e3Real c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu l u d) := by
  have hd_pos : 0 < d := lt_of_lt_of_le hs.2.2.2.2.2.2.2.2.2.2.2.1 hd0
  have hd_lt : d < 1 / 2 := lt_of_le_of_lt hd1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz3_pos : 0 < 1 - l ^ 2 - u ^ 2 := by linarith
  have hl1 : l < 1 := by nlinarith
  have hu1 : u < 1 := by nlinarith
  set z3 := 1 - l ^ 2 - u ^ 2
  set lp2 := l ^ 2 + d * z3
  set up2 := u ^ 2 + d * z3
  have hlp0 : 0 ≤ lp2 := by positivity
  have hlp1 : lp2 < 1 := by nlinarith
  have hup0 : 0 ≤ up2 := by positivity
  have hup1 : up2 < 1 := by nlinarith
  set lp := Real.sqrt lp2
  set up := Real.sqrt up2
  have hlp_sq : lp ^ 2 = lp2 := Real.sq_sqrt hlp0
  have hup_sq : up ^ 2 = up2 := Real.sq_sqrt hup0
  have hlp_pos : 0 < lp := Real.sqrt_pos.mpr (by positivity)
  have hup_pos : 0 < up := Real.sqrt_pos.mpr (by positivity)
  have hlp_lt : lp < 1 := by nlinarith
  have hup_lt : up < 1 := by nlinarith
  have hl_lp_ne : l + lp ≠ 0 := by linarith
  have hu_up_ne : u + up ≠ 0 := by linarith
  have hdz_ne : d * z3 ≠ 0 := by positivity
  obtain ⟨hn0, hn1, hn_dd⟩ := bt3RMidNFast_dd hs hl0 hl1 hlp_pos.le hlp_lt
  obtain ⟨hr0, hr1, hr_dd⟩ := bt3RMidRFast_dd hs hu0 hu1 hup_pos.le hup_lt
  set nT := bt3RMidNFast c.LG c.UG c.VG l lp
  set rT := bt3RMidRFast c.LG c.UG c.VG u up
  have hy3_eq : (nT.c1 + (l * l * nT.c01) / (l + lp)) + (rT.c1 + u * rT.c01) / (u + up) =
      y3Real c.LG c.UG c.VG l u d := by
    have hn_part : d * z3 * (nT.c1 + (l * l * nT.c01) / (l + lp)) =
        lp ^ 2 * midNReal c.LG c.UG c.VG lp - l ^ 2 * midNReal c.LG c.UG c.VG l := by
      have hdiff : lp ^ 2 - l ^ 2 = d * z3 := by rw [hlp_sq]; simp only [lp2]; ring
      have hfrac : (d * z3) / (l + lp) = lp - l := by
        rw [div_eq_iff hl_lp_ne]; linear_combination -hdiff
      rw [← hn0, ← hn1]
      have h1 : d * z3 * (nT.c1 + (l * l * nT.c01) / (l + lp)) =
          (d * z3) * nT.c1 + l * l * (nT.c01 * ((d * z3) / (l + lp))) := by ring
      rw [h1, hfrac, ← hn_dd]
      linear_combination -nT.c1 * hdiff
    have hr_part : d * z3 * ((rT.c1 + u * rT.c01) / (u + up)) =
        up * midRReal c.LG c.UG c.VG up - u * midRReal c.LG c.UG c.VG u := by
      have hdiff : up ^ 2 - u ^ 2 = d * z3 := by rw [hup_sq]; simp only [up2]; ring
      have hfrac : (d * z3) / (u + up) = up - u := by
        rw [div_eq_iff hu_up_ne]; linear_combination -hdiff
      rw [← hr0, ← hr1]
      have h1 : d * z3 * ((rT.c1 + u * rT.c01) / (u + up)) =
          (rT.c1 + u * rT.c01) * ((d * z3) / (u + up)) := by ring
      rw [h1, hfrac]
      linear_combination -u * hr_dd
    unfold y3Real
    dsimp only
    have hlp_r : Real.sqrt (l ^ 2 + d * (1 - l ^ 2 - u ^ 2)) = lp := rfl
    have hup_r : Real.sqrt (u ^ 2 + d * (1 - l ^ 2 - u ^ 2)) = up := rfl
    rw [hlp_r, hup_r, eq_div_iff hdz_ne]
    linear_combination hn_part + hr_part
  have hlp_e : Real.sqrt (l * l + d * (1 - l * l - u * u)) = lp := by simp only [← sq]; rfl
  have hup_e : Real.sqrt (u * u + d * (1 - l * l - u * u)) = up := by simp only [← sq]; rfl
  dsimp only [eval3R]
  rw [hlp_e, hup_e]
  have hy3_eq' : (nT.c1 + l * l * nT.c01 / (l + lp)) + (rT.c1 + u * rT.c01) / (u + up) =
      y3Real c.LG c.UG c.VG l u d := hy3_eq
  have hn0' : (bt3RMidNFast c.LG c.UG c.VG l lp).c0 = midNReal c.LG c.UG c.VG l := hn0
  have hr0' : (bt3RMidRFast c.LG c.UG c.VG u up).c0 = midRReal c.LG c.UG c.VG u := hr0
  refine Prod.ext hy3_eq' ?_
  rw [hy3_eq', hn0', hr0']
  unfold e3Real
  dsimp only
  ring_nf

/-! ### 3. Soundness of `eval3B`, `pred3Direct2D`, and `pred3Direct3D` -/

structure BT3BContains (a : BT3FastB) (r : BT3R) : Prop where
  c0  : a.c0.contains r.c0
  c1  : a.c1.contains r.c1
  c01 : a.c01.contains r.c01

private structure BT3MidStage1B where
  g0    : Ball48
  g1    : Ball48
  gam01 : Ball48
  ay0   : Ball48
  ay1   : Ball48
  ay01  : Ball48
  h0    : Ball48
  h1    : Ball48
  h01   : Ball48
  lam0  : Ball48
  lam1  : Ball48
  lam01 : Ball48

private structure BT3MidStage1R where
  g0    : ℝ
  g1    : ℝ
  gam01 : ℝ
  ay0   : ℝ
  ay1   : ℝ
  ay01  : ℝ
  h0    : ℝ
  h1    : ℝ
  h01   : ℝ
  lam0  : ℝ
  lam1  : ℝ
  lam01 : ℝ

private structure BT3MidStage1Contains (b : BT3MidStage1B) (r : BT3MidStage1R) : Prop where
  g0    : b.g0.contains r.g0
  g1    : b.g1.contains r.g1
  gam01 : b.gam01.contains r.gam01
  ay0   : b.ay0.contains r.ay0
  ay1   : b.ay1.contains r.ay1
  ay01  : b.ay01.contains r.ay01
  h0    : b.h0.contains r.h0
  h1    : b.h1.contains r.h1
  h01   : b.h01.contains r.h01
  lam0  : b.lam0.contains r.lam0
  lam1  : b.lam1.contains r.lam1
  lam01 : b.lam01.contains r.lam01

private def bt3BMidStage1 (cp : CP) (bx bxp : Ball48) : BT3MidStage1B :=
  let g20 := bSub b1 (bSq bx)
  let g21 := bSub b1 (bSq bxp)
  let g0 := bSqrt g20; let g1 := bSqrt g21
  let gam01 := bDiv (bNeg (bAdd bx bxp)) (bAdd g0 g1)
  let inv1pg0 := bInv (bAdd b1 g0); let inv1pg1 := bInv (bAdd b1 g1)
  let inv1pg01 := bMul (bMul (bNeg gam01) inv1pg0) inv1pg1
  let ay0 := bSub b1 (bMul bx inv1pg0)
  let ay1 := bSub b1 (bMul bxp inv1pg1)
  let ay01 := bNeg (bAdd (bMul bx inv1pg01) inv1pg1)
  let lg0 := bMul bx g0; let lg1 := bMul bxp g1
  let lg01 := bAdd (bMul bx gam01) g1
  let h0 := bMul b2 lg0; let h1 := bMul b2 lg1; let h01 := bMul b2 lg01
  let h20 := bSq h0; let h21 := bSq h1; let h201 := bMul (bAdd h0 h1) h01
  let lam0 := bAdd cp.LG (bAdd (bMul h0 cp.UG) (bMul h20 cp.VG))
  let lam1 := bAdd cp.LG (bAdd (bMul h1 cp.UG) (bMul h21 cp.VG))
  let lam01 := bAdd (bMul h01 cp.UG) (bMul h201 cp.VG)
  { g0 := g0, g1 := g1, gam01 := gam01
    ay0 := ay0, ay1 := ay1, ay01 := ay01
    h0 := h0, h1 := h1, h01 := h01
    lam0 := lam0, lam1 := lam1, lam01 := lam01 }

private noncomputable def bt3RMidStage1 (LG UG VG x xp : ℝ) : BT3MidStage1R :=
  let g20 := 1 - x * x
  let g21 := 1 - xp * xp
  let g0 := Real.sqrt g20; let g1 := Real.sqrt g21
  let gam01 := -(x + xp) / (g0 + g1)
  let inv1pg0 := (1 + g0)⁻¹; let inv1pg1 := (1 + g1)⁻¹
  let inv1pg01 := (-gam01 * inv1pg0) * inv1pg1
  let ay0 := 1 - x * inv1pg0
  let ay1 := 1 - xp * inv1pg1
  let ay01 := -(x * inv1pg01 + inv1pg1)
  let lg0 := x * g0; let lg1 := xp * g1
  let lg01 := x * gam01 + g1
  let h0 := 2 * lg0; let h1 := 2 * lg1; let h01 := 2 * lg01
  let h20 := h0 * h0; let h21 := h1 * h1; let h201 := (h0 + h1) * h01
  let lam0 := LG + (h0 * UG + h20 * VG)
  let lam1 := LG + (h1 * UG + h21 * VG)
  let lam01 := h01 * UG + h201 * VG
  { g0 := g0, g1 := g1, gam01 := gam01
    ay0 := ay0, ay1 := ay1, ay01 := ay01
    h0 := h0, h1 := h1, h01 := h01
    lam0 := lam0, lam1 := lam1, lam01 := lam01 }

private structure BT3MidStage1AB where
  g0    : Ball48
  g1    : Ball48
  gam01 : Ball48
  ay0   : Ball48
  ay1   : Ball48
  ay01  : Ball48

private structure BT3MidStage1AR where
  g0    : ℝ
  g1    : ℝ
  gam01 : ℝ
  ay0   : ℝ
  ay1   : ℝ
  ay01  : ℝ

private structure BT3MidStage1AContains (b : BT3MidStage1AB) (r : BT3MidStage1AR) : Prop where
  g0    : b.g0.contains r.g0
  g1    : b.g1.contains r.g1
  gam01 : b.gam01.contains r.gam01
  ay0   : b.ay0.contains r.ay0
  ay1   : b.ay1.contains r.ay1
  ay01  : b.ay01.contains r.ay01

private def bt3BMidStage1A (bx bxp : Ball48) : BT3MidStage1AB :=
  let g20 := bSub b1 (bSq bx)
  let g21 := bSub b1 (bSq bxp)
  let g0 := bSqrt g20; let g1 := bSqrt g21
  let gam01 := bDiv (bNeg (bAdd bx bxp)) (bAdd g0 g1)
  let inv1pg0 := bInv (bAdd b1 g0); let inv1pg1 := bInv (bAdd b1 g1)
  let inv1pg01 := bMul (bMul (bNeg gam01) inv1pg0) inv1pg1
  let ay0 := bSub b1 (bMul bx inv1pg0)
  let ay1 := bSub b1 (bMul bxp inv1pg1)
  let ay01 := bNeg (bAdd (bMul bx inv1pg01) inv1pg1)
  { g0 := g0, g1 := g1, gam01 := gam01, ay0 := ay0, ay1 := ay1, ay01 := ay01 }

private noncomputable def bt3RMidStage1A (x xp : ℝ) : BT3MidStage1AR :=
  let g20 := 1 - x * x
  let g21 := 1 - xp * xp
  let g0 := Real.sqrt g20; let g1 := Real.sqrt g21
  let gam01 := -(x + xp) / (g0 + g1)
  let inv1pg0 := (1 + g0)⁻¹; let inv1pg1 := (1 + g1)⁻¹
  let inv1pg01 := (-gam01 * inv1pg0) * inv1pg1
  let ay0 := 1 - x * inv1pg0
  let ay1 := 1 - xp * inv1pg1
  let ay01 := -(x * inv1pg01 + inv1pg1)
  { g0 := g0, g1 := g1, gam01 := gam01, ay0 := ay0, ay1 := ay1, ay01 := ay01 }

private structure BT3MidStage1GB where
  g0    : Ball48
  g1    : Ball48
  gam01 : Ball48

private structure BT3MidStage1GR where
  g0    : ℝ
  g1    : ℝ
  gam01 : ℝ

private def bt3BMidStage1G (bx bxp : Ball48) : BT3MidStage1GB :=
  let g20 := bSub b1 (bSq bx)
  let g21 := bSub b1 (bSq bxp)
  let g0 := bSqrt g20; let g1 := bSqrt g21
  let gam01 := bDiv (bNeg (bAdd bx bxp)) (bAdd g0 g1)
  { g0 := g0, g1 := g1, gam01 := gam01 }

private noncomputable def bt3RMidStage1G (x xp : ℝ) : BT3MidStage1GR :=
  let g20 := 1 - x * x
  let g21 := 1 - xp * xp
  let g0 := Real.sqrt g20; let g1 := Real.sqrt g21
  let gam01 := -(x + xp) / (g0 + g1)
  { g0 := g0, g1 := g1, gam01 := gam01 }

private lemma bt3BMidStage1G_g_sound {bx : Ball48} {x : ℝ}
    (hx : bx.contains x)
    (hg_ok : (bSqrt (bSub b1 (bSq bx))).ok = true) :
    (bSqrt (bSub b1 (bSq bx))).contains (Real.sqrt (1 - x * x)) := by
  have hg2_ok := bSqrt_ok hg_ok
  have hsq_ok := (bSub_ok hg2_ok).2
  have sg2 : (bSub b1 (bSq bx)).contains (1 - x * x) :=
    bSub_sound b1_contains (bSq_sound hx hsq_ok) hg2_ok
  exact (bSqrt_sound sg2 hg_ok).2

private lemma bt3BMidStage1G_gam_sound {bx bxp g0 g1 : Ball48} {x xp rg0 rg1 : ℝ}
    (hx : bx.contains x) (hxp : bxp.contains xp)
    (sg0 : g0.contains rg0) (sg1 : g1.contains rg1)
    (hgam_ok : (bDiv (bNeg (bAdd bx bxp)) (bAdd g0 g1)).ok = true) :
    (bDiv (bNeg (bAdd bx bxp)) (bAdd g0 g1)).contains (-(x + xp) / (rg0 + rg1)) := by
  have hd := bDiv_ok hgam_ok
  have hneg_ok := hd.1
  have hadd_ok := bNeg_ok hneg_ok
  have hden_ok := bInv_ok hd.2.1
  exact (bDiv_sound (bNeg_sound (bAdd_sound hx hxp hadd_ok) hneg_ok)
    (bAdd_sound sg0 sg1 hden_ok) hgam_ok).2

private lemma bt3BMidStage1G_sound {bx bxp : Ball48} {x xp : ℝ}
    (hx : bx.contains x) (hxp : bxp.contains xp)
    (hg0_ok : (bt3BMidStage1G bx bxp).g0.ok = true)
    (hg1_ok : (bt3BMidStage1G bx bxp).g1.ok = true)
    (hgam01_ok : (bt3BMidStage1G bx bxp).gam01.ok = true) :
    (bt3BMidStage1G bx bxp).g0.contains (bt3RMidStage1G x xp).g0 ∧
    (bt3BMidStage1G bx bxp).g1.contains (bt3RMidStage1G x xp).g1 ∧
    (bt3BMidStage1G bx bxp).gam01.contains (bt3RMidStage1G x xp).gam01 := by
  dsimp only [bt3BMidStage1G, bt3RMidStage1G] at hg0_ok hg1_ok hgam01_ok ⊢
  have sg0 := bt3BMidStage1G_g_sound hx hg0_ok
  have sg1 := bt3BMidStage1G_g_sound hxp hg1_ok
  have sgam01 := bt3BMidStage1G_gam_sound hx hxp sg0 sg1 hgam01_ok
  exact ⟨sg0, sg1, sgam01⟩

private def bt3BMidStage1Ay (bx bxp g0 g1 gam01 : Ball48) : Ball48 × Ball48 × Ball48 :=
  let inv1pg0 := bInv (bAdd b1 g0); let inv1pg1 := bInv (bAdd b1 g1)
  let inv1pg01 := bMul (bMul (bNeg gam01) inv1pg0) inv1pg1
  let ay0 := bSub b1 (bMul bx inv1pg0)
  let ay1 := bSub b1 (bMul bxp inv1pg1)
  let ay01 := bNeg (bAdd (bMul bx inv1pg01) inv1pg1)
  (ay0, ay1, ay01)

private noncomputable def bt3RMidStage1Ay (x xp rg0 rg1 rgam01 : ℝ) : ℝ × ℝ × ℝ :=
  let inv1pg0 := (1 + rg0)⁻¹; let inv1pg1 := (1 + rg1)⁻¹
  let inv1pg01 := (-rgam01 * inv1pg0) * inv1pg1
  let ay0 := 1 - x * inv1pg0
  let ay1 := 1 - xp * inv1pg1
  let ay01 := -(x * inv1pg01 + inv1pg1)
  (ay0, ay1, ay01)

private lemma bt3BMidStage1Ay_sound {bx bxp g0 g1 gam01 : Ball48} {x xp rg0 rg1 rgam01 : ℝ}
    (hx : bx.contains x) (hxp : bxp.contains xp)
    (sg0 : g0.contains rg0) (sg1 : g1.contains rg1) (sgam01 : gam01.contains rgam01)
    (hay0_ok : (bt3BMidStage1Ay bx bxp g0 g1 gam01).1.ok = true)
    (hay1_ok : (bt3BMidStage1Ay bx bxp g0 g1 gam01).2.1.ok = true)
    (hay01_ok : (bt3BMidStage1Ay bx bxp g0 g1 gam01).2.2.ok = true) :
    (bt3BMidStage1Ay bx bxp g0 g1 gam01).1.contains (bt3RMidStage1Ay x xp rg0 rg1 rgam01).1 ∧
    (bt3BMidStage1Ay bx bxp g0 g1 gam01).2.1.contains (bt3RMidStage1Ay x xp rg0 rg1 rgam01).2.1 ∧
    (bt3BMidStage1Ay bx bxp g0 g1 gam01).2.2.contains (bt3RMidStage1Ay x xp rg0 rg1 rgam01).2.2 := by
  dsimp only [bt3BMidStage1Ay, bt3RMidStage1Ay] at hay0_ok hay1_ok hay01_ok ⊢
  revert hay0_ok hay1_ok hay01_ok
  set inv1pg0 := bInv (bAdd b1 g0)
  set inv1pg1 := bInv (bAdd b1 g1)
  set inv1pg01 := bMul (bMul (bNeg gam01) inv1pg0) inv1pg1
  set ay0 := bSub b1 (bMul bx inv1pg0)
  set ay1 := bSub b1 (bMul bxp inv1pg1)
  set ay01 := bNeg (bAdd (bMul bx inv1pg01) inv1pg1)
  intro hay0_ok hay1_ok hay01_ok
  have hay01_a := bAdd_ok (bNeg_ok hay01_ok)
  have hinv1pg01_a := bMul_ok (bMul_ok hay01_a.1).2
  have hinv1pg0_ok := (bMul_ok hinv1pg01_a.1).2
  have hinv1pg1_ok := hinv1pg01_a.2
  have sinv1pg0 : inv1pg0.contains (1 + rg0)⁻¹ :=
    (bInv_sound (bAdd_sound b1_contains sg0 (bInv_ok hinv1pg0_ok)) hinv1pg0_ok).2
  have sinv1pg1 : inv1pg1.contains (1 + rg1)⁻¹ :=
    (bInv_sound (bAdd_sound b1_contains sg1 (bInv_ok hinv1pg1_ok)) hinv1pg1_ok).2
  have sinv1pg01 : inv1pg01.contains ((-rgam01 * (1 + rg0)⁻¹) * (1 + rg1)⁻¹) := bMul_sound
    (bMul_sound (bNeg_sound sgam01 (bMul_ok hinv1pg01_a.1).1) sinv1pg0 hinv1pg01_a.1)
    sinv1pg1 (bMul_ok hay01_a.1).2
  have say0 : ay0.contains (1 - x * (1 + rg0)⁻¹) :=
    bSub_sound b1_contains (bMul_sound hx sinv1pg0 (bSub_ok hay0_ok).2) hay0_ok
  have say1 : ay1.contains (1 - xp * (1 + rg1)⁻¹) :=
    bSub_sound b1_contains (bMul_sound hxp sinv1pg1 (bSub_ok hay1_ok).2) hay1_ok
  have say01 : ay01.contains (-(x * ((-rgam01 * (1 + rg0)⁻¹) * (1 + rg1)⁻¹) + (1 + rg1)⁻¹)) :=
    bNeg_sound (bAdd_sound (bMul_sound hx sinv1pg01 hay01_a.1) sinv1pg1 (bNeg_ok hay01_ok)) hay01_ok
  exact ⟨say0, say1, say01⟩

private lemma bt3BMidStage1A_sound {bx bxp : Ball48} {x xp : ℝ}
    (hx : bx.contains x) (hxp : bxp.contains xp)
    (hg0_ok : (bt3BMidStage1A bx bxp).g0.ok = true)
    (hg1_ok : (bt3BMidStage1A bx bxp).g1.ok = true)
    (hay0_ok : (bt3BMidStage1A bx bxp).ay0.ok = true)
    (hay1_ok : (bt3BMidStage1A bx bxp).ay1.ok = true)
    (hay01_ok : (bt3BMidStage1A bx bxp).ay01.ok = true) :
    BT3MidStage1AContains (bt3BMidStage1A bx bxp) (bt3RMidStage1A x xp) := by
  have hgam01_ok : (bt3BMidStage1G bx bxp).gam01.ok = true := by
    dsimp only [bt3BMidStage1A] at hay01_ok
    have hay01_a := bAdd_ok (bNeg_ok hay01_ok)
    have hinv1pg01_a := bMul_ok (bMul_ok hay01_a.1).2
    exact bNeg_ok (bMul_ok hinv1pg01_a.1).1
  have sg := bt3BMidStage1G_sound hx hxp hg0_ok hg1_ok hgam01_ok
  have say := bt3BMidStage1Ay_sound hx hxp sg.1 sg.2.1 sg.2.2 hay0_ok hay1_ok hay01_ok
  exact ⟨sg.1, sg.2.1, sg.2.2, say.1, say.2.1, say.2.2⟩

private structure BT3MidStage1BB where
  h0    : Ball48
  h1    : Ball48
  h01   : Ball48
  lam0  : Ball48
  lam1  : Ball48
  lam01 : Ball48

private structure BT3MidStage1BR where
  h0    : ℝ
  h1    : ℝ
  h01   : ℝ
  lam0  : ℝ
  lam1  : ℝ
  lam01 : ℝ

private structure BT3MidStage1BContains (b : BT3MidStage1BB) (r : BT3MidStage1BR) : Prop where
  h0    : b.h0.contains r.h0
  h1    : b.h1.contains r.h1
  h01   : b.h01.contains r.h01
  lam0  : b.lam0.contains r.lam0
  lam1  : b.lam1.contains r.lam1
  lam01 : b.lam01.contains r.lam01

private def bt3BMidStage1B (cp : CP) (bx bxp g0 g1 gam01 : Ball48) : BT3MidStage1BB :=
  let lg0 := bMul bx g0; let lg1 := bMul bxp g1
  let lg01 := bAdd (bMul bx gam01) g1
  let h0 := bMul b2 lg0; let h1 := bMul b2 lg1; let h01 := bMul b2 lg01
  let h20 := bSq h0; let h21 := bSq h1; let h201 := bMul (bAdd h0 h1) h01
  let lam0 := bAdd cp.LG (bAdd (bMul h0 cp.UG) (bMul h20 cp.VG))
  let lam1 := bAdd cp.LG (bAdd (bMul h1 cp.UG) (bMul h21 cp.VG))
  let lam01 := bAdd (bMul h01 cp.UG) (bMul h201 cp.VG)
  { h0 := h0, h1 := h1, h01 := h01, lam0 := lam0, lam1 := lam1, lam01 := lam01 }

private noncomputable def bt3RMidStage1B (LG UG VG x xp rg0 rg1 rgam01 : ℝ) : BT3MidStage1BR :=
  let lg0 := x * rg0; let lg1 := xp * rg1
  let lg01 := x * rgam01 + rg1
  let h0 := 2 * lg0; let h1 := 2 * lg1; let h01 := 2 * lg01
  let h20 := h0 * h0; let h21 := h1 * h1; let h201 := (h0 + h1) * h01
  let lam0 := LG + (h0 * UG + h20 * VG)
  let lam1 := LG + (h1 * UG + h21 * VG)
  let lam01 := h01 * UG + h201 * VG
  { h0 := h0, h1 := h1, h01 := h01, lam0 := lam0, lam1 := lam1, lam01 := lam01 }

private lemma bt3BMidStage1B_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {bx bxp g0 g1 gam01 : Ball48} {x xp rg0 rg1 rgam01 : ℝ}
    (hx : bx.contains x) (hxp : bxp.contains xp)
    (sg0 : g0.contains rg0) (sg1 : g1.contains rg1) (sgam01 : gam01.contains rgam01)
    (hh0_ok : (bt3BMidStage1B cp bx bxp g0 g1 gam01).h0.ok = true)
    (hh1_ok : (bt3BMidStage1B cp bx bxp g0 g1 gam01).h1.ok = true)
    (hh01_ok : (bt3BMidStage1B cp bx bxp g0 g1 gam01).h01.ok = true)
    (hlam0_ok : (bt3BMidStage1B cp bx bxp g0 g1 gam01).lam0.ok = true)
    (hlam1_ok : (bt3BMidStage1B cp bx bxp g0 g1 gam01).lam1.ok = true)
    (hlam01_ok : (bt3BMidStage1B cp bx bxp g0 g1 gam01).lam01.ok = true) :
    BT3MidStage1BContains (bt3BMidStage1B cp bx bxp g0 g1 gam01)
      (bt3RMidStage1B c.LG c.UG c.VG x xp rg0 rg1 rgam01) := by
  dsimp only [bt3BMidStage1B, bt3RMidStage1B] at hh0_ok hh1_ok hh01_ok hlam0_ok hlam1_ok hlam01_ok ⊢
  revert hh0_ok hh1_ok hh01_ok hlam0_ok hlam1_ok hlam01_ok
  set lg0 := bMul bx g0
  set lg1 := bMul bxp g1
  set lg01 := bAdd (bMul bx gam01) g1
  set h0b := bMul b2 lg0
  set h1b := bMul b2 lg1
  set h01b := bMul b2 lg01
  set h20 := bSq h0b
  set h21 := bSq h1b
  set h201 := bMul (bAdd h0b h1b) h01b
  set lam0 := bAdd cp.LG (bAdd (bMul h0b cp.UG) (bMul h20 cp.VG))
  set lam1 := bAdd cp.LG (bAdd (bMul h1b cp.UG) (bMul h21 cp.VG))
  set lam01 := bAdd (bMul h01b cp.UG) (bMul h201 cp.VG)
  intro hh0_ok hh1_ok hh01_ok hlam0_ok hlam1_ok hlam01_ok
  set rlg0 := x * rg0
  set rlg1 := xp * rg1
  set rlg01 := x * rgam01 + rg1
  set rh0 := 2 * rlg0
  set rh1 := 2 * rlg1
  set rh01 := 2 * rlg01
  set rh20 := rh0 * rh0
  set rh21 := rh1 * rh1
  set rh201 := (rh0 + rh1) * rh01
  set rlam0 := c.LG + (rh0 * c.UG + rh20 * c.VG)
  set rlam1 := c.LG + (rh1 * c.UG + rh21 * c.VG)
  set rlam01 := rh01 * c.UG + rh201 * c.VG
  have hlam0_a := bAdd_ok hlam0_ok
  have hlam0_b := bAdd_ok hlam0_a.2
  have hh20_ok := (bMul_ok hlam0_b.2).1
  have hlam1_a := bAdd_ok hlam1_ok
  have hlam1_b := bAdd_ok hlam1_a.2
  have hh21_ok := (bMul_ok hlam1_b.2).1
  have hlam01_a := bAdd_ok hlam01_ok
  have hh201_ok := (bMul_ok hlam01_a.2).1
  have hh201_m := bMul_ok hh201_ok
  have slg0 : lg0.contains rlg0 := bMul_sound hx sg0 (bMul_ok hh0_ok).2
  have slg1 : lg1.contains rlg1 := bMul_sound hxp sg1 (bMul_ok hh1_ok).2
  have slg01 : lg01.contains rlg01 := bAdd_sound (bMul_sound hx sgam01 (bAdd_ok (bMul_ok hh01_ok).2).1) sg1
    (bMul_ok hh01_ok).2
  have sh0 : h0b.contains rh0 := bMul_sound b2_contains slg0 hh0_ok
  have sh1 : h1b.contains rh1 := bMul_sound b2_contains slg1 hh1_ok
  have sh01 : h01b.contains rh01 := bMul_sound b2_contains slg01 hh01_ok
  have sh20 : h20.contains rh20 := bSq_sound sh0 hh20_ok
  have sh21 : h21.contains rh21 := bSq_sound sh1 hh21_ok
  have sh201 : h201.contains rh201 := bMul_sound (bAdd_sound sh0 sh1 hh201_m.1) sh01 hh201_ok
  have slam0 : lam0.contains rlam0 := bAdd_sound hcp.LG (bAdd_sound (bMul_sound sh0 hcp.UG hlam0_b.1)
    (bMul_sound sh20 hcp.VG hlam0_b.2) hlam0_a.2) hlam0_ok
  have slam1 : lam1.contains rlam1 := bAdd_sound hcp.LG (bAdd_sound (bMul_sound sh1 hcp.UG hlam1_b.1)
    (bMul_sound sh21 hcp.VG hlam1_b.2) hlam1_a.2) hlam1_ok
  have slam01 : lam01.contains rlam01 := bAdd_sound (bMul_sound sh01 hcp.UG hlam01_a.1)
    (bMul_sound sh201 hcp.VG hlam01_a.2) hlam01_ok
  constructor
  · dsimp only; exact sh0
  · dsimp only; exact sh1
  · dsimp only; exact sh01
  · dsimp only; exact slam0
  · dsimp only; exact slam1
  · dsimp only; exact slam01

private lemma bt3BMidStage1_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {bx bxp : Ball48} {x xp : ℝ} (hx : bx.contains x) (hxp : bxp.contains xp)
    (hay0_ok : (bt3BMidStage1 cp bx bxp).ay0.ok = true)
    (hay1_ok : (bt3BMidStage1 cp bx bxp).ay1.ok = true)
    (hay01_ok : (bt3BMidStage1 cp bx bxp).ay01.ok = true)
    (hh0_ok : (bt3BMidStage1 cp bx bxp).h0.ok = true)
    (hh1_ok : (bt3BMidStage1 cp bx bxp).h1.ok = true)
    (hh01_ok : (bt3BMidStage1 cp bx bxp).h01.ok = true)
    (hlam0_ok : (bt3BMidStage1 cp bx bxp).lam0.ok = true)
    (hlam1_ok : (bt3BMidStage1 cp bx bxp).lam1.ok = true)
    (hlam01_ok : (bt3BMidStage1 cp bx bxp).lam01.ok = true) :
    BT3MidStage1Contains (bt3BMidStage1 cp bx bxp) (bt3RMidStage1 c.LG c.UG c.VG x xp) := by
  have hg0_ok : (bt3BMidStage1A bx bxp).g0.ok = true := by
    dsimp only [bt3BMidStage1] at hh0_ok
    exact (bMul_ok (bMul_ok hh0_ok).2).2
  have hg1_ok : (bt3BMidStage1A bx bxp).g1.ok = true := by
    dsimp only [bt3BMidStage1] at hh1_ok
    exact (bMul_ok (bMul_ok hh1_ok).2).2
  have ha := bt3BMidStage1A_sound hx hxp hg0_ok hg1_ok hay0_ok hay1_ok hay01_ok
  have hb := bt3BMidStage1B_sound hcp hx hxp ha.g0 ha.g1 ha.gam01
    hh0_ok hh1_ok hh01_ok hlam0_ok hlam1_ok hlam01_ok
  exact ⟨ha.g0, ha.g1, ha.gam01, ha.ay0, ha.ay1, ha.ay01,
    hb.h0, hb.h1, hb.h01, hb.lam0, hb.lam1, hb.lam01⟩

private def bt3BMidNStage2 (bl blp : Ball48) (s : BT3MidStage1B) : BT3FastB :=
  let d0 := bAdd b1 (bMul s.h0 s.lam0)
  let d1 := bAdd b1 (bMul s.h1 s.lam1)
  let d01 := bAdd (bMul s.h0 s.lam01) (bMul s.h01 s.lam1)
  let eta0 := bInv d0
  let eta1 := bInv d1
  let eta01 := bMul (bMul (bNeg d01) eta0) eta1
  let num0 := bAdd bl (bMul s.g0 s.lam0)
  let num1 := bAdd blp (bMul s.g1 s.lam1)
  let num01 := bAdd b1 (bAdd (bMul s.g0 s.lam01) (bMul s.gam01 s.lam1))
  let ne0 := bMul num0 eta0
  let ne1 := bMul num1 eta1
  let ne01 := bAdd (bMul num0 eta01) (bMul num01 eta1)
  { c0 := bMul (bMul s.ay0 ne0) b2
   , c1 := bMul (bMul s.ay1 ne1) b2
   , c01 := bMul (bAdd (bMul s.ay0 ne01) (bMul s.ay01 ne1)) b2 }

private noncomputable def bt3RMidNStage2 (l lp : ℝ) (s : BT3MidStage1R) : BT3R :=
  let rd0 := 1 + s.h0 * s.lam0
  let rd1 := 1 + s.h1 * s.lam1
  let rd01 := s.h0 * s.lam01 + s.h01 * s.lam1
  let reta0 := rd0⁻¹
  let reta1 := rd1⁻¹
  let reta01 := (-rd01 * reta0) * reta1
  let rnum0 := l + s.g0 * s.lam0
  let rnum1 := lp + s.g1 * s.lam1
  let rnum01 := 1 + (s.g0 * s.lam01 + s.gam01 * s.lam1)
  let rne0 := rnum0 * reta0
  let rne1 := rnum1 * reta1
  let rne01 := rnum0 * reta01 + rnum01 * reta1
  { c0 := (s.ay0 * rne0) * 2
   , c1 := (s.ay1 * rne1) * 2
   , c01 := (s.ay0 * rne01 + s.ay01 * rne1) * 2 }

private lemma bt3BMidNFast_eq (cp : CP) (bl blp : Ball48) :
    bt3BMidNFast cp bl blp = bt3BMidNStage2 bl blp (bt3BMidStage1 cp bl blp) := by
  dsimp only [bt3BMidNFast, bt3BMidNStage2, bt3BMidStage1]

private lemma bt3RMidNFast_eq (LG UG VG l lp : ℝ) :
    bt3RMidNFast LG UG VG l lp = bt3RMidNStage2 l lp (bt3RMidStage1 LG UG VG l lp) := by
  dsimp only [bt3RMidNFast, bt3RMidNStage2, bt3RMidStage1]

private lemma bt3BMidNStage2_sound {bl blp : Ball48} {l lp : ℝ}
    {sb : BT3MidStage1B} {sr : BT3MidStage1R}
    (hl : bl.contains l) (hlp : blp.contains lp)
    (hs : BT3MidStage1Contains sb sr)
    (h0 : (bt3BMidNStage2 bl blp sb).c0.ok = true)
    (h1 : (bt3BMidNStage2 bl blp sb).c1.ok = true)
    (h01 : (bt3BMidNStage2 bl blp sb).c01.ok = true) :
    BT3BContains (bt3BMidNStage2 bl blp sb) (bt3RMidNStage2 l lp sr) := by
  dsimp only [bt3BMidNStage2, bt3RMidNStage2] at h0 h1 h01 ⊢
  revert h0 h1 h01
  set d0 := bAdd b1 (bMul sb.h0 sb.lam0)
  set d1 := bAdd b1 (bMul sb.h1 sb.lam1)
  set d01 := bAdd (bMul sb.h0 sb.lam01) (bMul sb.h01 sb.lam1)
  set eta0 := bInv d0
  set eta1 := bInv d1
  set eta01 := bMul (bMul (bNeg d01) eta0) eta1
  set num0 := bAdd bl (bMul sb.g0 sb.lam0)
  set num1 := bAdd blp (bMul sb.g1 sb.lam1)
  set num01 := bAdd b1 (bAdd (bMul sb.g0 sb.lam01) (bMul sb.gam01 sb.lam1))
  set ne0 := bMul num0 eta0
  set ne1 := bMul num1 eta1
  set ne01 := bAdd (bMul num0 eta01) (bMul num01 eta1)
  intro h0 h1 h01
  set rd0 := 1 + sr.h0 * sr.lam0
  set rd1 := 1 + sr.h1 * sr.lam1
  set rd01 := sr.h0 * sr.lam01 + sr.h01 * sr.lam1
  set reta0 := rd0⁻¹
  set reta1 := rd1⁻¹
  set reta01 := (-rd01 * reta0) * reta1
  set rnum0 := l + sr.g0 * sr.lam0
  set rnum1 := lp + sr.g1 * sr.lam1
  set rnum01 := 1 + (sr.g0 * sr.lam01 + sr.gam01 * sr.lam1)
  set rne0 := rnum0 * reta0
  set rne1 := rnum1 * reta1
  set rne01 := rnum0 * reta01 + rnum01 * reta1
  have hc0_m := bMul_ok h0
  have hc1_m := bMul_ok h1
  have hc01_m := bMul_ok h01
  have hc01_add := bAdd_ok hc01_m.1
  have hne01_ok := (bMul_ok hc01_add.1).2
  have hne01_add := bAdd_ok hne01_ok
  have heta01_a := bMul_ok (bMul_ok hne01_add.1).2
  have hd01_add := bAdd_ok (bNeg_ok (bMul_ok heta01_a.1).1)
  have hd0_ok := bInv_ok (bMul_ok heta01_a.1).2
  have hd1_ok := bInv_ok heta01_a.2
  have hnum0_ok := (bMul_ok hne01_add.1).1
  have hnum1_ok := (bMul_ok (bMul_ok hc1_m.1).2).1
  have hnum01_ok := (bMul_ok hne01_add.2).1
  have hnum01_a := bAdd_ok (bAdd_ok hnum01_ok).2
  have sd0 : d0.contains rd0 := bAdd_sound b1_contains (bMul_sound hs.h0 hs.lam0 (bAdd_ok hd0_ok).2) hd0_ok
  have sd1 : d1.contains rd1 := bAdd_sound b1_contains (bMul_sound hs.h1 hs.lam1 (bAdd_ok hd1_ok).2) hd1_ok
  have sd01 : d01.contains rd01 := bAdd_sound (bMul_sound hs.h0 hs.lam01 hd01_add.1)
    (bMul_sound hs.h01 hs.lam1 hd01_add.2) (bNeg_ok (bMul_ok heta01_a.1).1)
  have seta0 : eta0.contains reta0 := (bInv_sound sd0 (bMul_ok heta01_a.1).2).2
  have seta1 : eta1.contains reta1 := (bInv_sound sd1 heta01_a.2).2
  have seta01 : eta01.contains reta01 := bMul_sound (bMul_sound (bNeg_sound sd01 (bMul_ok heta01_a.1).1)
    seta0 heta01_a.1) seta1 (bMul_ok hne01_add.1).2
  have snum0 : num0.contains rnum0 := bAdd_sound hl (bMul_sound hs.g0 hs.lam0 (bAdd_ok hnum0_ok).2) hnum0_ok
  have snum1 : num1.contains rnum1 := bAdd_sound hlp (bMul_sound hs.g1 hs.lam1 (bAdd_ok hnum1_ok).2) hnum1_ok
  have snum01 : num01.contains rnum01 := bAdd_sound b1_contains
    (bAdd_sound (bMul_sound hs.g0 hs.lam01 hnum01_a.1) (bMul_sound hs.gam01 hs.lam1 hnum01_a.2)
      (bAdd_ok hnum01_ok).2) hnum01_ok
  have sne0 : ne0.contains rne0 := bMul_sound snum0 seta0 (bMul_ok hc0_m.1).2
  have sne1 : ne1.contains rne1 := bMul_sound snum1 seta1 (bMul_ok hc1_m.1).2
  have sne01 : ne01.contains rne01 := bAdd_sound (bMul_sound snum0 seta01 hne01_add.1)
    (bMul_sound snum01 seta1 hne01_add.2) hne01_ok
  constructor
  · dsimp only; exact bMul_sound (bMul_sound hs.ay0 sne0 hc0_m.1) b2_contains h0
  · dsimp only; exact bMul_sound (bMul_sound hs.ay1 sne1 hc1_m.1) b2_contains h1
  · dsimp only; exact bMul_sound (bAdd_sound (bMul_sound hs.ay0 sne01 hc01_add.1)
      (bMul_sound hs.ay01 sne1 hc01_add.2) hc01_m.1) b2_contains h01

private lemma bt3BMidNStage2_ok {bl blp : Ball48} {s : BT3MidStage1B}
    (h0 : (bt3BMidNStage2 bl blp s).c0.ok = true)
    (h1 : (bt3BMidNStage2 bl blp s).c1.ok = true)
    (h01 : (bt3BMidNStage2 bl blp s).c01.ok = true) :
    s.ay0.ok = true ∧ s.ay1.ok = true ∧ s.ay01.ok = true ∧
    s.h0.ok = true ∧ s.h1.ok = true ∧ s.h01.ok = true ∧
    s.lam0.ok = true ∧ s.lam1.ok = true ∧ s.lam01.ok = true := by
  dsimp only [bt3BMidNStage2] at h0 h1 h01
  have hc0_a := bMul_ok (bMul_ok h0).1
  have hc1_a := bMul_ok (bMul_ok h1).1
  have hc01_add := bAdd_ok (bMul_ok h01).1
  have hne01_add := bAdd_ok (bMul_ok hc01_add.1).2
  have heta01_a := bMul_ok (bMul_ok hne01_add.1).2
  have hd01_add := bAdd_ok (bNeg_ok (bMul_ok heta01_a.1).1)
  have hd0_m := bMul_ok (bAdd_ok (bInv_ok (bMul_ok heta01_a.1).2)).2
  have hd1_m := bMul_ok (bAdd_ok (bInv_ok heta01_a.2)).2
  exact ⟨hc0_a.1, hc1_a.1, (bMul_ok hc01_add.2).1,
    hd0_m.1, hd1_m.1, (bMul_ok hd01_add.2).1,
    hd0_m.2, (bMul_ok hd01_add.2).2, (bMul_ok hd01_add.1).2⟩

lemma bt3BMidNFast_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {bl blp : Ball48} {l lp : ℝ} (hl : bl.contains l) (hlp : blp.contains lp)
    (h0 : (bt3BMidNFast cp bl blp).c0.ok = true)
    (h1 : (bt3BMidNFast cp bl blp).c1.ok = true)
    (h01 : (bt3BMidNFast cp bl blp).c01.ok = true) :
    BT3BContains (bt3BMidNFast cp bl blp) (bt3RMidNFast c.LG c.UG c.VG l lp) := by
  rw [bt3BMidNFast_eq] at h0 h1 h01 ⊢
  rw [bt3RMidNFast_eq]
  have hok := bt3BMidNStage2_ok h0 h1 h01
  have hs1 := bt3BMidStage1_sound hcp hl hlp
    hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2.1
    hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2
  exact bt3BMidNStage2_sound hl hlp hs1 h0 h1 h01

private def bt3BMidRStage2 (bu bup : Ball48) (s : BT3MidStage1B) : BT3FastB :=
  let d0 := bAdd b1 (bMul s.h0 s.lam0)
  let d1 := bAdd b1 (bMul s.h1 s.lam1)
  let d01 := bAdd (bMul s.h0 s.lam01) (bMul s.h01 s.lam1)
  let eta0 := bInv d0
  let eta1 := bInv d1
  let eta01 := bMul (bMul (bNeg d01) eta0) eta1
  let num0 := bAdd s.g0 (bMul bu s.lam0)
  let num1 := bAdd s.g1 (bMul bup s.lam1)
  let num01 := bAdd s.gam01 (bAdd (bMul bu s.lam01) s.lam1)
  let ne0 := bMul num0 eta0
  let ne1 := bMul num1 eta1
  let ne01 := bAdd (bMul num0 eta01) (bMul num01 eta1)
  let ga0 := bMul s.g0 s.ay0
  let ga1 := bMul s.g1 s.ay1
  let ga01 := bAdd (bMul s.g0 s.ay01) (bMul s.gam01 s.ay1)
  { c0 := bMul (bMul ga0 ne0) b2
   , c1 := bMul (bMul ga1 ne1) b2
   , c01 := bMul (bAdd (bMul ga0 ne01) (bMul ga01 ne1)) b2 }

private noncomputable def bt3RMidRStage2 (u up : ℝ) (s : BT3MidStage1R) : BT3R :=
  let rd0 := 1 + s.h0 * s.lam0
  let rd1 := 1 + s.h1 * s.lam1
  let rd01 := s.h0 * s.lam01 + s.h01 * s.lam1
  let reta0 := rd0⁻¹
  let reta1 := rd1⁻¹
  let reta01 := (-rd01 * reta0) * reta1
  let rnum0 := s.g0 + u * s.lam0
  let rnum1 := s.g1 + up * s.lam1
  let rnum01 := s.gam01 + (u * s.lam01 + s.lam1)
  let rne0 := rnum0 * reta0
  let rne1 := rnum1 * reta1
  let rne01 := rnum0 * reta01 + rnum01 * reta1
  let rga0 := s.g0 * s.ay0
  let rga1 := s.g1 * s.ay1
  let rga01 := s.g0 * s.ay01 + s.gam01 * s.ay1
  { c0 := (rga0 * rne0) * 2
   , c1 := (rga1 * rne1) * 2
   , c01 := (rga0 * rne01 + rga01 * rne1) * 2 }

private lemma bt3BMidRFast_eq (cp : CP) (bu bup : Ball48) :
    bt3BMidRFast cp bu bup = bt3BMidRStage2 bu bup (bt3BMidStage1 cp bu bup) := by
  dsimp only [bt3BMidRFast, bt3BMidRStage2, bt3BMidStage1]

private lemma bt3RMidRFast_eq (LG UG VG u up : ℝ) :
    bt3RMidRFast LG UG VG u up = bt3RMidRStage2 u up (bt3RMidStage1 LG UG VG u up) := by
  dsimp only [bt3RMidRFast, bt3RMidRStage2, bt3RMidStage1]

private lemma bt3BMidRStage2_sound {bu bup : Ball48} {u up : ℝ}
    {sb : BT3MidStage1B} {sr : BT3MidStage1R}
    (hu : bu.contains u) (hup : bup.contains up)
    (hs : BT3MidStage1Contains sb sr)
    (h0 : (bt3BMidRStage2 bu bup sb).c0.ok = true)
    (h1 : (bt3BMidRStage2 bu bup sb).c1.ok = true)
    (h01 : (bt3BMidRStage2 bu bup sb).c01.ok = true) :
    BT3BContains (bt3BMidRStage2 bu bup sb) (bt3RMidRStage2 u up sr) := by
  dsimp only [bt3BMidRStage2, bt3RMidRStage2] at h0 h1 h01 ⊢
  revert h0 h1 h01
  set d0 := bAdd b1 (bMul sb.h0 sb.lam0)
  set d1 := bAdd b1 (bMul sb.h1 sb.lam1)
  set d01 := bAdd (bMul sb.h0 sb.lam01) (bMul sb.h01 sb.lam1)
  set eta0 := bInv d0
  set eta1 := bInv d1
  set eta01 := bMul (bMul (bNeg d01) eta0) eta1
  set num0 := bAdd sb.g0 (bMul bu sb.lam0)
  set num1 := bAdd sb.g1 (bMul bup sb.lam1)
  set num01 := bAdd sb.gam01 (bAdd (bMul bu sb.lam01) sb.lam1)
  set ne0 := bMul num0 eta0
  set ne1 := bMul num1 eta1
  set ne01 := bAdd (bMul num0 eta01) (bMul num01 eta1)
  set ga0 := bMul sb.g0 sb.ay0
  set ga1 := bMul sb.g1 sb.ay1
  set ga01 := bAdd (bMul sb.g0 sb.ay01) (bMul sb.gam01 sb.ay1)
  intro h0 h1 h01
  set rd0 := 1 + sr.h0 * sr.lam0
  set rd1 := 1 + sr.h1 * sr.lam1
  set rd01 := sr.h0 * sr.lam01 + sr.h01 * sr.lam1
  set reta0 := rd0⁻¹
  set reta1 := rd1⁻¹
  set reta01 := (-rd01 * reta0) * reta1
  set rnum0 := sr.g0 + u * sr.lam0
  set rnum1 := sr.g1 + up * sr.lam1
  set rnum01 := sr.gam01 + (u * sr.lam01 + sr.lam1)
  set rne0 := rnum0 * reta0
  set rne1 := rnum1 * reta1
  set rne01 := rnum0 * reta01 + rnum01 * reta1
  set rga0 := sr.g0 * sr.ay0
  set rga1 := sr.g1 * sr.ay1
  set rga01 := sr.g0 * sr.ay01 + sr.gam01 * sr.ay1
  have hc0_m := bMul_ok h0
  have hc1_m := bMul_ok h1
  have hc01_m := bMul_ok h01
  have hc01_add := bAdd_ok hc01_m.1
  have hga01_add := bAdd_ok (bMul_ok hc01_add.2).1
  have hne01_ok := (bMul_ok hc01_add.1).2
  have hne01_add := bAdd_ok hne01_ok
  have heta01_a := bMul_ok (bMul_ok hne01_add.1).2
  have hd01_add := bAdd_ok (bNeg_ok (bMul_ok heta01_a.1).1)
  have hd0_ok := bInv_ok (bMul_ok heta01_a.1).2
  have hd1_ok := bInv_ok heta01_a.2
  have hnum0_ok := (bMul_ok hne01_add.1).1
  have hnum1_ok := (bMul_ok (bMul_ok hc1_m.1).2).1
  have hnum01_ok := (bMul_ok hne01_add.2).1
  have hnum01_a := bAdd_ok (bAdd_ok hnum01_ok).2
  have sd0 : d0.contains rd0 := bAdd_sound b1_contains (bMul_sound hs.h0 hs.lam0 (bAdd_ok hd0_ok).2) hd0_ok
  have sd1 : d1.contains rd1 := bAdd_sound b1_contains (bMul_sound hs.h1 hs.lam1 (bAdd_ok hd1_ok).2) hd1_ok
  have sd01 : d01.contains rd01 := bAdd_sound (bMul_sound hs.h0 hs.lam01 hd01_add.1)
    (bMul_sound hs.h01 hs.lam1 hd01_add.2) (bNeg_ok (bMul_ok heta01_a.1).1)
  have seta0 : eta0.contains reta0 := (bInv_sound sd0 (bMul_ok heta01_a.1).2).2
  have seta1 : eta1.contains reta1 := (bInv_sound sd1 heta01_a.2).2
  have seta01 : eta01.contains reta01 := bMul_sound (bMul_sound (bNeg_sound sd01 (bMul_ok heta01_a.1).1)
    seta0 heta01_a.1) seta1 (bMul_ok hne01_add.1).2
  have snum0 : num0.contains rnum0 := bAdd_sound hs.g0 (bMul_sound hu hs.lam0 (bAdd_ok hnum0_ok).2) hnum0_ok
  have snum1 : num1.contains rnum1 := bAdd_sound hs.g1 (bMul_sound hup hs.lam1 (bAdd_ok hnum1_ok).2) hnum1_ok
  have snum01 : num01.contains rnum01 := bAdd_sound hs.gam01
    (bAdd_sound (bMul_sound hu hs.lam01 hnum01_a.1) hs.lam1 (bAdd_ok hnum01_ok).2) hnum01_ok
  have sne0 : ne0.contains rne0 := bMul_sound snum0 seta0 (bMul_ok hc0_m.1).2
  have sne1 : ne1.contains rne1 := bMul_sound snum1 seta1 (bMul_ok hc1_m.1).2
  have sne01 : ne01.contains rne01 := bAdd_sound (bMul_sound snum0 seta01 hne01_add.1)
    (bMul_sound snum01 seta1 hne01_add.2) hne01_ok
  have sga0 : ga0.contains rga0 := bMul_sound hs.g0 hs.ay0 (bMul_ok hc0_m.1).1
  have sga1 : ga1.contains rga1 := bMul_sound hs.g1 hs.ay1 (bMul_ok hc1_m.1).1
  have sga01 : ga01.contains rga01 := bAdd_sound (bMul_sound hs.g0 hs.ay01 hga01_add.1)
    (bMul_sound hs.gam01 hs.ay1 hga01_add.2) (bMul_ok hc01_add.2).1
  constructor
  · dsimp only; exact bMul_sound (bMul_sound sga0 sne0 hc0_m.1) b2_contains h0
  · dsimp only; exact bMul_sound (bMul_sound sga1 sne1 hc1_m.1) b2_contains h1
  · dsimp only; exact bMul_sound (bAdd_sound (bMul_sound sga0 sne01 hc01_add.1)
      (bMul_sound sga01 sne1 hc01_add.2) hc01_m.1) b2_contains h01

private lemma bt3BMidRStage2_ok {bu bup : Ball48} {s : BT3MidStage1B}
    (h0 : (bt3BMidRStage2 bu bup s).c0.ok = true)
    (h1 : (bt3BMidRStage2 bu bup s).c1.ok = true)
    (h01 : (bt3BMidRStage2 bu bup s).c01.ok = true) :
    s.ay0.ok = true ∧ s.ay1.ok = true ∧ s.ay01.ok = true ∧
    s.h0.ok = true ∧ s.h1.ok = true ∧ s.h01.ok = true ∧
    s.lam0.ok = true ∧ s.lam1.ok = true ∧ s.lam01.ok = true := by
  dsimp only [bt3BMidRStage2] at h0 h1 h01
  have hc0_a := bMul_ok (bMul_ok h0).1
  have hc1_a := bMul_ok (bMul_ok h1).1
  have hc01_add := bAdd_ok (bMul_ok h01).1
  have hga01_add := bAdd_ok (bMul_ok hc01_add.2).1
  have hne01_add := bAdd_ok (bMul_ok hc01_add.1).2
  have heta01_a := bMul_ok (bMul_ok hne01_add.1).2
  have hd01_add := bAdd_ok (bNeg_ok (bMul_ok heta01_a.1).1)
  have hd0_m := bMul_ok (bAdd_ok (bInv_ok (bMul_ok heta01_a.1).2)).2
  have hd1_m := bMul_ok (bAdd_ok (bInv_ok heta01_a.2)).2
  exact ⟨(bMul_ok hc0_a.1).2, (bMul_ok hc1_a.1).2, (bMul_ok hga01_add.1).2,
    hd0_m.1, hd1_m.1, (bMul_ok hd01_add.2).1,
    hd0_m.2, (bMul_ok hd01_add.2).2, (bMul_ok hd01_add.1).2⟩

lemma bt3BMidRFast_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {bu bup : Ball48} {u up : ℝ} (hu : bu.contains u) (hup : bup.contains up)
    (h0 : (bt3BMidRFast cp bu bup).c0.ok = true)
    (h1 : (bt3BMidRFast cp bu bup).c1.ok = true)
    (h01 : (bt3BMidRFast cp bu bup).c01.ok = true) :
    BT3BContains (bt3BMidRFast cp bu bup) (bt3RMidRFast c.LG c.UG c.VG u up) := by
  rw [bt3BMidRFast_eq] at h0 h1 h01 ⊢
  rw [bt3RMidRFast_eq]
  have hok := bt3BMidRStage2_ok h0 h1 h01
  have hs1 := bt3BMidStage1_sound hcp hu hup
    hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2.1
    hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2
  exact bt3BMidRStage2_sound hu hup hs1 h0 h1 h01

lemma eval3B_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {bsRho2 binv8omD bl bu bd : Ball48} {l u d : ℝ}
    (hsRho2 : bsRho2.contains (4 * d * (1 - d)))
    (hinv8omD : binv8omD.contains (8 * (1 - d))⁻¹)
    (hl : bl.contains l) (hu : bu.contains u) (hd : bd.contains d)
    (hyOk : (eval3B cp bsRho2 binv8omD bl bu bd).1.ok = true)
    (heOk : (eval3B cp bsRho2 binv8omD bl bu bd).2.ok = true) :
    (eval3B cp bsRho2 binv8omD bl bu bd).1.contains
      (eval3R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu l u d).1 ∧
    (eval3B cp bsRho2 binv8omD bl bu bd).2.contains
      (eval3R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu l u d).2 := by
  dsimp only [eval3B, eval3R] at hyOk heOk ⊢
  revert hyOk heOk
  set l2 := bSq bl
  set u2 := bSq bu
  set z3 := bSub (bSub b1 l2) u2
  set dz := bMul bd z3
  set blp := bSqrt (bAdd l2 dz)
  set bup := bSqrt (bAdd u2 dz)
  set nTup := bt3BMidNFast cp bl blp
  set rTup := bt3BMidRFast cp bu bup
  set y3 := bAdd (bAdd nTup.c1 (bDiv (bMul l2 nTup.c01) (bAdd bl blp)))
                 (bDiv (bAdd rTup.c1 (bMul bu rTup.c01)) (bAdd bu bup))
  set invZ3 := bInv z3
  set k3 := bMul (bMul y3 binv8omD) invZ3
  set t1 := bMul bu rTup.c0
  set t0 := bMul l2 nTup.c0
  set lamTerm := bMul (bMul bsRho2 (bSq z3)) k3
  set theta := bSub b1 (bMul (bMul (bSub t1 t0) cp.invG0) invZ3)
  intro hyOk heOk
  set rl2 := l * l
  set ru2 := u * u
  set rz3 := (1 - rl2) - ru2
  set rdz := d * rz3
  set rlp := Real.sqrt (rl2 + rdz)
  set rup := Real.sqrt (ru2 + rdz)
  set rnTup := bt3RMidNFast c.LG c.UG c.VG l rlp
  set rrTup := bt3RMidRFast c.LG c.UG c.VG u rup
  set ry3 := (rnTup.c1 + (rl2 * rnTup.c01) / (l + rlp)) +
             (rrTup.c1 + u * rrTup.c01) / (u + rup)
  set rinvZ3 := rz3⁻¹
  set rk3 := (ry3 * (8 * (1 - d))⁻¹) * rinvZ3
  set rt1 := u * rrTup.c0
  set rt0 := rl2 * rnTup.c0
  set rlamTerm := ((4 * d) * (1 - d) * (rz3 * rz3)) * rk3
  set rtheta := 1 - ((rt1 - rt0) * c.g0⁻¹) * rinvZ3
  have he3 := bSub_ok heOk
  have hk3_m := bMul_ok he3.1
  have hk3_ok := hk3_m.1
  have hsig_lam := bAdd_ok hk3_m.2
  have hsig := bAdd_ok hsig_lam.1
  have ht1_ok := (bMul_ok hsig.1).2
  have ht0_ok := (bMul_ok hsig.2).2
  have hr0_ok := (bMul_ok ht1_ok).2
  have hn0_ok := (bMul_ok ht0_ok).2
  have hlamTerm_ok := (bMul_ok hsig_lam.2).2
  have hlamT_a := bMul_ok hlamTerm_ok
  have hlamT_b := bMul_ok hlamT_a.1
  have hz3sq_ok := hlamT_b.2
  have htheta_ok := bSq_ok (bMul_ok he3.2).2
  have htheta_sub := bSub_ok htheta_ok
  have htheta_m := bMul_ok htheta_sub.2
  have hinvZ3_ok := htheta_m.2
  have hy3_add := bAdd_ok hyOk
  have hy3_n := bAdd_ok hy3_add.1
  have hn1_ok := hy3_n.1
  have hnDiv_ok := hy3_n.2
  have hnDiv_d := bDiv_ok hnDiv_ok
  have hn01_ok := (bMul_ok hnDiv_d.1).2
  have hlp_ok := (bAdd_ok (bInv_ok hnDiv_d.2.1)).2
  have hrDiv_ok := hy3_add.2
  have hrDiv_d := bDiv_ok hrDiv_ok
  have hrDiv_add := bAdd_ok hrDiv_d.1
  have hr1_ok := hrDiv_add.1
  have hr01_ok := (bMul_ok hrDiv_add.2).2
  have hup_ok := (bAdd_ok (bInv_ok hrDiv_d.2.1)).2
  have hlp_add := bAdd_ok (bSqrt_ok hlp_ok)
  have hl2_ok := hlp_add.1
  have hdz_ok := hlp_add.2
  have hup_add := bAdd_ok (bSqrt_ok hup_ok)
  have hz3_ok := bInv_ok hinvZ3_ok
  have hz3_a := bSub_ok hz3_ok
  have sl2 : l2.contains rl2 := bSq_sound hl hl2_ok
  have su2 : u2.contains ru2 := bSq_sound hu (bSub_ok hz3_ok).2
  have sz3 : z3.contains rz3 := bSub_sound (bSub_sound b1_contains sl2 hz3_a.1) su2 hz3_ok
  have sdz : dz.contains rdz := bMul_sound hd sz3 hdz_ok
  have slp : blp.contains rlp := (bSqrt_sound (bAdd_sound sl2 sdz (bSqrt_ok hlp_ok)) hlp_ok).2
  have sup : bup.contains rup := (bSqrt_sound (bAdd_sound su2 sdz (bSqrt_ok hup_ok)) hup_ok).2
  have snT : BT3BContains nTup rnTup := bt3BMidNFast_sound hcp hl slp hn0_ok hn1_ok hn01_ok
  have srT : BT3BContains rTup rrTup := bt3BMidRFast_sound hcp hu sup hr0_ok hr1_ok hr01_ok
  have sy3 : y3.contains ry3 := bAdd_sound
    (bAdd_sound snT.c1 (bDiv_sound (bMul_sound sl2 snT.c01 hnDiv_d.1)
      (bAdd_sound hl slp (bInv_ok hnDiv_d.2.1)) hnDiv_ok).2 hy3_add.1)
    (bDiv_sound (bAdd_sound srT.c1 (bMul_sound hu srT.c01 hrDiv_add.2) hrDiv_d.1)
      (bAdd_sound hu sup (bInv_ok hrDiv_d.2.1)) hrDiv_ok).2 hyOk
  have sinvZ3 : invZ3.contains rinvZ3 := (bInv_sound sz3 hinvZ3_ok).2
  have sk3 : k3.contains rk3 := bMul_sound (bMul_sound sy3 hinv8omD (bMul_ok hk3_ok).1) sinvZ3 hk3_ok
  have st1 : t1.contains rt1 := bMul_sound hu srT.c0 ht1_ok
  have st0 : t0.contains rt0 := bMul_sound sl2 snT.c0 ht0_ok
  have slamTerm : lamTerm.contains rlamTerm := bMul_sound
    (bMul_sound hsRho2 (bSq_sound sz3 hz3sq_ok) hlamT_a.1) sk3 hlamTerm_ok
  have stheta : theta.contains rtheta := bSub_sound b1_contains
    (bMul_sound (bMul_sound (bSub_sound st1 st0 (bMul_ok htheta_m.1).1) hcp.invG0 htheta_m.1)
      sinvZ3 htheta_sub.2) htheta_ok
  have se3 := bSub_sound
    (bMul_sound sk3
      (bAdd_sound
        (bAdd_sound (bMul_sound hcp.alpha st1 hsig.1)
          (bMul_sound hcp.omAlpha st0 hsig.2) hsig_lam.1)
        (bMul_sound hcp.Lambda slamTerm hsig_lam.2) hk3_m.2) he3.1)
    (bMul_sound hcp.mu (bSq_sound stheta (bMul_ok he3.2).2) he3.2) heOk
  exact ⟨sy3, se3⟩

/-- Soundness of `pred3Direct2D` on `(δ, l, u)` with `c.d0 ≤ δ ≤ c.d1`, `0 ≤ l`, `0 ≤ u`, `l² + u² < 1`. -/
theorem pred3Direct2D_sound {c2 : CP2D} {c : CellIII}
    (hc2 : CP2DSound c2 c) (hs : CellSaneIII c)
    {bl bu : Ball48} {δ l u : ℝ}
    (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hlu : l ^ 2 + u ^ 2 < 1)
    (hl : bl.contains l) (hu : bu.contains u)
    (hpred : pred3Direct2D c2 bl bu = true) :
    0 < pairDIII c δ (l ^ 2) (1 - u ^ 2) ∧
      4 * δ * (1 - δ) * c.mu * pairWIII c (l ^ 2) (1 - u ^ 2) ^ 2 <
        pairDIII c δ (l ^ 2) (1 - u ^ 2) *
          (pairSIII c (l ^ 2) (1 - u ^ 2) +
            c.Lam * pairDIII c δ (l ^ 2) (1 - u ^ 2)) := by
  dsimp only [pred3Direct2D] at hpred
  rcases Bool.and_eq_true_iff.mp hpred with ⟨hyPos, hePos⟩
  have h3 := eval3B_sound hc2.cpSound (hc2.sRho2 δ hd0 hd1) (hc2.inv8omD δ hd0 hd1)
    hl hu (hc2.dSound δ hd0 hd1) (bIsPos_ok hyPos) (bIsPos_ok hePos)
  have hyR := bIsPos_sound hyPos h3.1
  have heR := bIsPos_sound hePos h3.2
  rw [eval3R_eq_real hs hd0 hd1 hl0 hu0 hlu] at hyR heR
  exact pairIneqIII_case3_of_z3_e3 hs hd0 hd1 hl0 hu0 hlu hyR heR

/-- Soundness of `pred3Direct3D` on `(l, u, d)` with `c.d0 ≤ d ≤ c.d1`, `0 ≤ l`, `0 ≤ u`, `l² + u² < 1`. -/
theorem pred3Direct3D_sound {cp : CP} {c : CellIII}
    (hcp : CPSound cp c) (hs : CellSaneIII c)
    {bl bu bd : Ball48} {l u d : ℝ}
    (hd0 : c.d0 ≤ d) (hd1 : d ≤ c.d1)
    (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hlu : l ^ 2 + u ^ 2 < 1)
    (hl : bl.contains l) (hu : bu.contains u) (hd : bd.contains d)
    (hpred : pred3Direct3D cp bl bu bd = true) :
    0 < pairDIII c d (l ^ 2) (1 - u ^ 2) ∧
      4 * d * (1 - d) * c.mu * pairWIII c (l ^ 2) (1 - u ^ 2) ^ 2 <
        pairDIII c d (l ^ 2) (1 - u ^ 2) *
          (pairSIII c (l ^ 2) (1 - u ^ 2) +
            c.Lam * pairDIII c d (l ^ 2) (1 - u ^ 2)) := by
  dsimp only [pred3Direct3D] at hpred
  rcases Bool.and_eq_true_iff.mp hpred with ⟨hyPos, hePos⟩
  have heOk := bIsPos_ok hePos
  dsimp only [eval3B] at heOk
  have hlamT_ok := (bMul_ok (bAdd_ok (bMul_ok (bSub_ok heOk).1).2).2).2
  have hsRho2_ok := (bMul_ok (bMul_ok hlamT_ok).1).1
  have hsRho2_m := bMul_ok hsRho2_ok
  have hsRho2_s : (bMul (bMul b4 bd) (bSub b1 bd)).contains (4 * d * (1 - d)) :=
    bMul_sound (bMul_sound b4_contains hd hsRho2_m.1) (bSub_sound b1_contains hd hsRho2_m.2) hsRho2_ok
  have hk3_ok := (bMul_ok (bSub_ok heOk).1).1
  have hinv8_ok := (bMul_ok (bMul_ok hk3_ok).1).2
  have hinv8_s : (bInv (bMul b8 (bSub b1 bd))).contains (8 * (1 - d))⁻¹ :=
    (bInv_sound (bMul_sound b8_contains (bSub_sound b1_contains hd (bMul_ok (bInv_ok hinv8_ok)).2)
      (bInv_ok hinv8_ok)) hinv8_ok).2
  have h3 := eval3B_sound hcp hsRho2_s hinv8_s hl hu hd (bIsPos_ok hyPos) (bIsPos_ok hePos)
  have hyR := bIsPos_sound hyPos h3.1
  have heR := bIsPos_sound hePos h3.2
  rw [eval3R_eq_real hs hd0 hd1 hl0 hu0 hlu] at hyR heR
  exact pairIneqIII_case3_of_z3_e3 hs hd0 hd1 hl0 hu0 hlu hyR heR

end MflConj39RegimeIIIS1Case3
