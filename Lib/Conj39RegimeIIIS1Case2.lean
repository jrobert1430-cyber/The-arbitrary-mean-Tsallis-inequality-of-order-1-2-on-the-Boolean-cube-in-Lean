/-
  Conjecture 3.9 Regime III — `(S1)` Case 2 Soundness (`p₀ ≥ 1 - 169/256`).

  Contains:
    1. Case 2 `GMid` identity (`midRReal`, `midRReal_eq_RfunIII`) and Case 2 algebraic
       identities relating `(pairDIII, pairSIII, pairWIII)` at `(1 - v², 1 - v² u²)`
       to `(z2Real, e2Real)`.
    2. Pure-ℝ divided-difference reference engine (`MidR3R`, `buildMidR3R`, `evalMidR4Bot2R`,
       `eval2R`, `eval2R_eq_real`).
    3. Soundness of `buildMidR3B`, `evalMidR4Bot2B`, `eval2B`, `pred2Direct2D`, and
       `pred2Direct3D` (`MidR3BSound`, `buildMidR3B_sound`, `evalMidR4Bot2B_sound`,
       `eval2B_sound`, `pred2Direct2D_sound`, `pred2Direct3D_sound`).

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39RegimeIIIS1Case1

namespace MflConj39RegimeIIIS1Case2

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound
open MflConj39RegimeIIIADSound MflConj39RegimeIIIStep1 MflConj39RegimeIIIS1Case1
open QStab QStab.Sec9

/-! ### 1. Case 2 `GMid` Identity and Algebraic Reduction -/

/-- Algebraic formula matching `buildMidR3B` and `buildMidR3A*` at any `y` with `|y| < 1`. -/
noncomputable def midRReal (LG UG VG y : ℝ) : ℝ :=
  let g := Real.sqrt (1 - y ^ 2)
  let inv1pg := (g + 1)⁻¹
  let ay := 1 - y * inv1pg
  let h := 2 * y * g
  let lam := LG + h * (UG + h * VG)
  let eta := (1 + h * lam)⁻¹
  let gamYlam := g + y * lam
  let prod1 := g * (ay * gamYlam)
  2 * (prod1 * eta)

lemma midRReal_eq_RfunIII {LG UG VG : ℝ} {y : ℝ} (hy0 : -1 < y) (hy1 : y < 1) :
    midRReal LG UG VG y = RfunIII LG UG VG y := by
  unfold midRReal RfunIII etayIII lamIII
  unfold hy ay
  unfold cy
  have hg : 0 ≤ Real.sqrt (1 - y ^ 2) := Real.sqrt_nonneg _
  have h1g : 1 + Real.sqrt (1 - y ^ 2) ≠ 0 := by positivity
  have hg1 : Real.sqrt (1 - y ^ 2) + 1 ≠ 0 := by positivity
  field_simp [h1g, hg1]
  ring

/-- Clean algebraic form of `(z2, e2)` on `0 ≤ u < 1`, `0 < v < 1`, `0 < d < 1/2`. -/
noncomputable def z2Real (LG UG VG u v d : ℝ) : ℝ :=
  let omU := 1 - u ^ 2
  let w := Real.sqrt (u ^ 2 + d * omU)
  let t := Real.sqrt (1 - d * omU)
  let chi : ℝ → ℝ := fun b => Real.sqrt b * midRReal LG UG VG (v * Real.sqrt b)
  (chi (w ^ 2) + chi (t ^ 2) - chi 1 - chi (u ^ 2)) / (8 * d * (1 - d) * omU ^ 2)

noncomputable def e2Real (LG UG VG g0 alpha Lam mu u v d : ℝ) : ℝ :=
  let omU := 1 - u ^ 2
  let s2 := 4 * d * (1 - d)
  let z2 := z2Real LG UG VG u v d
  let R0 := midRReal LG UG VG (v * u)
  let R2 := midRReal LG UG VG v
  let f2 := (R2 - u * R0) / omU
  let t1 := u * R0
  let t0 := R2
  let lamTerm := s2 * omU ^ 2 * z2
  let den := (v + f2 * g0⁻¹) ^ 2
  z2 * (alpha * t1 + (1 - alpha) * t0 + Lam * lamTerm) - mu * den

lemma pairDIII_case2_eq {c : CellIII} (hs : CellSaneIII c)
    {δ u v : ℝ} (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    pairDIII c δ (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) =
      v * (4 * δ * (1 - δ)) * (1 - u ^ 2) ^ 2 * z2Real c.LG c.UG c.VG u v δ := by
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, hcd0, _, hcd1, hlam⟩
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
  have hden_fn : ∀ y : ℝ, 0 ≤ y → y < 1 →
      1 + hy y * lamIII c.LG c.UG c.VG (hy y) ≠ 0 := by
    intro y hy_0 hy_1
    have hhy0 : 0 ≤ hy y := by unfold hy cy; positivity
    have hhy1 : hy y ≤ 1 := by
      have hcy2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
      unfold hy
      nlinarith only [hcy2, sq_nonneg (y - cy y)]
    have hl := hlam (hy y) hhy0 hhy1
    have hl_prod : 0 ≤ hy y * lamIII c.LG c.UG c.VG (hy y) := mul_nonneg hhy0 hl.le
    linarith only [hl_prod]
  have hpδ : 1 - v ^ 2 + δ * ((1 - v ^ 2 * u ^ 2) - (1 - v ^ 2)) = 1 - (v * t) ^ 2 := by
    rw [mul_pow, ht_sq]; simp only [t2]; ring
  have hp1δ : 1 - v ^ 2 + (1 - δ) * ((1 - v ^ 2 * u ^ 2) - (1 - v ^ 2)) = 1 - (v * w) ^ 2 := by
    rw [mul_pow, hw_sq]; simp only [w2]; ring
  have hp0 : 1 - v ^ 2 * u ^ 2 = 1 - (v * u) ^ 2 := by ring
  unfold pairDIII
  rw [hpδ, hp1δ, hp0]
  rw [GMid_one_sub_sq_eq_R hvt0 hvt1.le (hden_fn _ hvt0 hvt1),
      GMid_one_sub_sq_eq_R hvw0 hvw1.le (hden_fn _ hvw0 hvw1),
      GMid_one_sub_sq_eq_R hv0.le hv1.le (hden_fn _ hv0.le hv1),
      GMid_one_sub_sq_eq_R hvu0 hvu1.le (hden_fn _ hvu0 hvu1)]
  rw [← midRReal_eq_RfunIII (by linarith) hvu1,
      ← midRReal_eq_RfunIII (by linarith) hv1,
      ← midRReal_eq_RfunIII (by linarith) hvw1,
      ← midRReal_eq_RfunIII (by linarith) hvt1]
  unfold z2Real
  have hs_ne : 8 * δ * (1 - δ) * (1 - u ^ 2) ^ 2 ≠ 0 := by positivity
  dsimp only
  have hw_z : Real.sqrt (u ^ 2 + δ * (1 - u ^ 2)) = w := rfl
  have ht_z : Real.sqrt (1 - δ * (1 - u ^ 2)) = t := rfl
  rw [Real.sqrt_sq hu0, Real.sqrt_one, Real.sqrt_sq (Real.sqrt_nonneg _),
      Real.sqrt_sq (Real.sqrt_nonneg _), hw_z, ht_z]
  field_simp [hs_ne]
  ring

lemma pairSIII_case2_eq {c : CellIII} (hs : CellSaneIII c)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    pairSIII c (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) =
      v * (c.alpha * (u * midRReal c.LG c.UG c.VG (v * u)) +
        (1 - c.alpha) * midRReal c.LG c.UG c.VG v) := by
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlam⟩
  have hvu0 : 0 ≤ v * u := by positivity
  have hvu1 : v * u < 1 := by nlinarith
  have hden_fn : ∀ y : ℝ, 0 ≤ y → y < 1 →
      1 + hy y * lamIII c.LG c.UG c.VG (hy y) ≠ 0 := by
    intro y hy_0 hy_1
    have hhy0 : 0 ≤ hy y := by unfold hy cy; positivity
    have hhy1 : hy y ≤ 1 := by
      have hcy2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
      unfold hy
      nlinarith only [hcy2, sq_nonneg (y - cy y)]
    have hl := hlam (hy y) hhy0 hhy1
    have hl_prod : 0 ≤ hy y * lamIII c.LG c.UG c.VG (hy y) := mul_nonneg hhy0 hl.le
    linarith only [hl_prod]
  unfold pairSIII
  rw [show 1 - v ^ 2 * u ^ 2 = 1 - (v * u) ^ 2 by ring,
      GMid_one_sub_sq_eq_R hvu0 hvu1.le (hden_fn _ hvu0 hvu1),
      GMid_one_sub_sq_eq_R hv0.le hv1.le (hden_fn _ hv0.le hv1),
      ← midRReal_eq_RfunIII (by linarith) hvu1,
      ← midRReal_eq_RfunIII (by linarith) hv1]
  ring

lemma pairWIII_case2_eq {c : CellIII} (hs : CellSaneIII c)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    pairWIII c (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) =
      v * (1 - u ^ 2) *
        (v + ((midRReal c.LG c.UG c.VG v - u * midRReal c.LG c.UG c.VG (v * u)) / (1 - u ^ 2)) *
          c.g0⁻¹) := by
  rcases hs with ⟨_, _, _, _, _, hLG, hg0, _, _, _, _, _, _, _, hlam⟩
  have hg0_pos : 0 < c.g0 := by linarith
  have hom_ne : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hvu0 : 0 ≤ v * u := by positivity
  have hvu1 : v * u < 1 := by nlinarith
  have hden_fn : ∀ y : ℝ, 0 ≤ y → y < 1 →
      1 + hy y * lamIII c.LG c.UG c.VG (hy y) ≠ 0 := by
    intro y hy_0 hy_1
    have hhy0 : 0 ≤ hy y := by unfold hy cy; positivity
    have hhy1 : hy y ≤ 1 := by
      have hcy2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
      unfold hy
      nlinarith only [hcy2, sq_nonneg (y - cy y)]
    have hl := hlam (hy y) hhy0 hhy1
    have hl_prod : 0 ≤ hy y * lamIII c.LG c.UG c.VG (hy y) := mul_nonneg hhy0 hl.le
    linarith only [hl_prod]
  unfold pairWIII
  rw [show 1 - v ^ 2 * u ^ 2 = 1 - (v * u) ^ 2 by ring,
      GMid_one_sub_sq_eq_R hvu0 hvu1.le (hden_fn _ hvu0 hvu1),
      GMid_one_sub_sq_eq_R hv0.le hv1.le (hden_fn _ hv0.le hv1),
      ← midRReal_eq_RfunIII (by linarith) hvu1,
      ← midRReal_eq_RfunIII (by linarith) hv1]
  field_simp [hg0_pos.ne', hom_ne]
  ring

theorem pairIneqIII_case2_of_z2_e2 {c : CellIII} (hs : CellSaneIII c)
    {δ u v : ℝ} (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hz2 : 0 < z2Real c.LG c.UG c.VG u v δ)
    (he2 : 0 < e2Real c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v δ) :
    0 < pairDIII c δ (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) ∧
      4 * δ * (1 - δ) * c.mu * pairWIII c (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) ^ 2 <
        pairDIII c δ (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) *
          (pairSIII c (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) +
            c.Lam * pairDIII c δ (1 - v ^ 2) (1 - v ^ 2 * u ^ 2)) := by
  have hδ0 : 0 < δ := lt_of_lt_of_le hs.2.2.2.2.2.2.2.2.2.2.2.1 hd0
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt hd1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs2_pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have hom_pos : 0 < 1 - u ^ 2 := by nlinarith
  have hD := pairDIII_case2_eq hs hd0 hd1 hu0 hu1 hv0 hv1
  have hS := pairSIII_case2_eq hs hu0 hu1 hv0 hv1
  have hW := pairWIII_case2_eq hs hu0 hu1 hv0 hv1
  refine ⟨?_, ?_⟩
  · rw [hD]; positivity
  · rw [hD, hS, hW]
    have he2' : 0 < v ^ 2 * (4 * δ * (1 - δ)) * (1 - u ^ 2) ^ 2 *
        e2Real c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v δ := by positivity
    unfold e2Real at he2'
    linarith [he2']

/-! ### 2. Pure-ℝ Divided-Difference Reference Engine (`MidR3R`, `eval2R`) -/

structure MidR3R where
  y        : T3R
  gamma    : T3R
  inv02Gam : ℝ
  inv1pg   : T3R
  ay       : T3R
  h        : T3R
  lam      : T3R
  eta      : T3R
  gamYlam  : T3R
  prod1    : T3R
  midR     : T3R

noncomputable def buildMidR3R (y : T3R) (LG UG VG : ℝ) : MidR3R :=
  let gamma2 := T3R.oneSub (T3R.sq y)
  let gamma := T3R.sqrt gamma2
  let inv02Gam := (gamma.c0 + gamma.c2)⁻¹
  let inv1pg := T3R.inv (T3R.addConst gamma 1)
  let ay := T3R.oneSub (T3R.mul y inv1pg)
  let h := T3R.scale (T3R.mul y gamma) 2
  let lam := T3R.addConst (T3R.add (T3R.scale h UG) (T3R.scale (T3R.sq h) VG)) LG
  let eta := T3R.inv (T3R.addConst (T3R.mul h lam) 1)
  let gamYlam := T3R.add gamma (T3R.mul y lam)
  let prod1 := T3R.mul gamma (T3R.mul ay gamYlam)
  let midR := T3R.scale (T3R.mul prod1 eta) 2
  { y, gamma, inv02Gam, inv1pg, ay, h, lam, eta, gamYlam, prod1, midR }

noncomputable def evalMidR4FullR (c3 : MidR3R) (y4 : T4R) (LG UG VG : ℝ) : T4R :=
  let gamma2 := T4R.oneSub (T4R.sq c3.y y4)
  let gamma := T4R.sqrt gamma2 c3.gamma c3.inv02Gam
  let inv1pg := T4R.inv (T4R.addConst gamma 1) c3.inv1pg
  let ay := T4R.oneSub (T4R.mul c3.y y4 c3.inv1pg inv1pg)
  let h := T4R.scale (T4R.mul c3.y y4 c3.gamma gamma) 2
  let lam := T4R.addConst (T4R.add (T4R.scale h UG) (T4R.scale (T4R.sq c3.h h) VG)) LG
  let eta := T4R.inv (T4R.addConst (T4R.mul c3.h h c3.lam lam) 1) c3.eta
  let gamYlam := T4R.add gamma (T4R.mul c3.y y4 c3.lam lam)
  let ayG := T4R.mul c3.ay ay c3.gamYlam gamYlam
  let ayG3 := T3R.mul c3.ay c3.gamYlam
  let prod1 := T4R.mul c3.gamma gamma ayG3 ayG
  T4R.scale (T4R.mul c3.prod1 prod1 c3.eta eta) 2

noncomputable def evalMidR4Bot2R (c3 : MidR3R) (y4 : T4R) (LG UG VG : ℝ) : ℝ × ℝ :=
  let full := evalMidR4FullR c3 y4 LG UG VG
  (full.c12, full.c012)

noncomputable def eval2R (LG UG VG g0 alpha Lam mu u v d : ℝ) : ℝ × ℝ :=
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
  let m3 := buildMidR3R y3 LG UG VG
  let yw4 : T4R := { c1 := sw * v, c01 := sw01 * v, c12 := sw12 * v, c012 := sw012 * v }
  let yt4 : T4R := { c1 := st * v, c01 := st01 * v, c12 := st12 * v, c012 := st012 * v }
  let (mw12, mw012) := evalMidR4Bot2R m3 yw4 LG UG VG
  let (mt12, mt012) := evalMidR4Bot2R m3 yt4 LG UG VG
  let f2 := u * m3.midR.c02 + sw02 * m3.midR.c2
  let chiW012 := (u * mw012 + sw01 * mw12) + sw012 * m3.midR.c2
  let chiT012 := (u * mt012 + st01 * mt12) + st012 * m3.midR.c2
  let z2 := (-1 / 8 : ℝ) * (chiW012 + chiT012)
  let t1 := u * m3.midR.c0
  let t0 := m3.midR.c2
  let lamTerm := (sRho2 * (omU * omU)) * z2
  let den := (v + f2 * g0⁻¹) * (v + f2 * g0⁻¹)
  let e2 := z2 * ((t1 * alpha + t0 * (1 - alpha)) + lamTerm * Lam) - den * mu
  (z2, e2)

private lemma t3r_addConst {a : T3R} (c : ℝ) {Δ02 f0 f2 f02 : ℝ} (ha : T3RSound a Δ02 f0 f2 f02) :
    T3RSound (a.addConst c) Δ02 (f0 + c) (f2 + c) f02 :=
  ⟨by simp [T3R.addConst, ha.c0], by simp [T3R.addConst, ha.c2], ha.c02, by linarith [ha.rel]⟩

private lemma t3r_oneSub {a : T3R} {Δ02 f0 f2 f02 : ℝ} (ha : T3RSound a Δ02 f0 f2 f02) :
    T3RSound a.oneSub Δ02 (1 - f0) (1 - f2) (-f02) :=
  ⟨by simp [T3R.oneSub, ha.c0], by simp [T3R.oneSub, ha.c2], by simp [T3R.oneSub, ha.c02],
   by linarith [ha.rel]⟩

private lemma t3r_add {a b : T3R} {Δ02 f0 f2 f02 g0 g2 g02 : ℝ}
    (ha : T3RSound a Δ02 f0 f2 f02) (hb : T3RSound b Δ02 g0 g2 g02) :
    T3RSound (a.add b) Δ02 (f0 + g0) (f2 + g2) (f02 + g02) :=
  ⟨by simp [T3R.add, ha.c0, hb.c0], by simp [T3R.add, ha.c2, hb.c2],
   by simp [T3R.add, ha.c02, hb.c02], by linear_combination ha.rel + hb.rel⟩

private lemma t3r_scale {a : T3R} {k Δ02 f0 f2 f02 : ℝ} (ha : T3RSound a Δ02 f0 f2 f02) :
    T3RSound (a.scale k) Δ02 (f0 * k) (f2 * k) (f02 * k) :=
  ⟨by simp [T3R.scale, ha.c0], by simp [T3R.scale, ha.c2],
   by simp [T3R.scale, ha.c02], by linear_combination k * ha.rel⟩

private lemma t3r_mul {a b : T3R} {Δ02 f0 f2 f02 g0 g2 g02 : ℝ}
    (ha : T3RSound a Δ02 f0 f2 f02) (hb : T3RSound b Δ02 g0 g2 g02) :
    T3RSound (a.mul b) Δ02 (f0 * g0) (f2 * g2) (f0 * g02 + f02 * g2) :=
  ⟨by simp [T3R.mul, ha.c0, hb.c0], by simp [T3R.mul, ha.c2, hb.c2],
   by simp [T3R.mul, ha.c0, ha.c02, hb.c2, hb.c02],
   by linear_combination f0 * hb.rel + g2 * ha.rel⟩

private lemma t3r_sq {a : T3R} {Δ02 f0 f2 f02 : ℝ} (ha : T3RSound a Δ02 f0 f2 f02) :
    T3RSound a.sq Δ02 (f0 * f0) (f2 * f2) ((f0 + f2) * f02) :=
  ⟨by simp [T3R.sq, ha.c0], by simp [T3R.sq, ha.c2],
   by simp [T3R.sq, ha.c0, ha.c2, ha.c02], by linear_combination (f0 + f2) * ha.rel⟩

private lemma t3r_inv {a : T3R} {Δ02 f0 f2 f02 : ℝ} (ha : T3RSound a Δ02 f0 f2 f02)
    (hf0 : f0 ≠ 0) (hf2 : f2 ≠ 0) :
    T3RSound a.inv Δ02 f0⁻¹ f2⁻¹ (-f02 * f0⁻¹ * f2⁻¹) :=
  ⟨by simp [T3R.inv, ha.c0], by simp [T3R.inv, ha.c2],
   by simp [T3R.inv, ha.c0, ha.c2, ha.c02],
   by have h := ha.rel; field_simp [hf0, hf2]; linear_combination -h⟩

private lemma t3r_sqrt {a : T3R} {Δ02 f0 f2 f02 : ℝ} (ha : T3RSound a Δ02 f0 f2 f02)
    (hf0 : 0 ≤ f0) (hf2 : 0 ≤ f2) (hs : Real.sqrt f0 + Real.sqrt f2 ≠ 0) :
    T3RSound a.sqrt Δ02 (Real.sqrt f0) (Real.sqrt f2) (f02 * (Real.sqrt f0 + Real.sqrt f2)⁻¹) :=
  ⟨by simp [T3R.sqrt, ha.c0], by simp [T3R.sqrt, ha.c2],
   by simp [T3R.sqrt, ha.c0, ha.c2, ha.c02],
   by have h := ha.rel; have q0 := Real.mul_self_sqrt hf0; have q2 := Real.mul_self_sqrt hf2
      field_simp [hs]; linarith⟩

private lemma t4r_addConst {a : T4R} (c : ℝ) {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 : ℝ}
    (ha : T4RSound a Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012) :
    T4RSound (a.addConst c) Δ01 Δ12 Δ02 (f0 + c) (f2 + c) (f1 + c) f01 f12 f012 :=
  ⟨by simp [T4R.addConst, ha.c1], ha.c01, ha.c12, ha.c012,
   by linarith [ha.r01], by linarith [ha.r12], ha.r012⟩

private lemma t4r_oneSub {a : T4R} {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 : ℝ}
    (ha : T4RSound a Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012) :
    T4RSound a.oneSub Δ01 Δ12 Δ02 (1 - f0) (1 - f2) (1 - f1) (-f01) (-f12) (-f012) :=
  ⟨by simp [T4R.oneSub, ha.c1], by simp [T4R.oneSub, ha.c01],
   by simp [T4R.oneSub, ha.c12], by simp [T4R.oneSub, ha.c012],
   by linarith [ha.r01], by linarith [ha.r12], by linarith [ha.r012]⟩

private lemma t4r_add {a b : T4R} {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 g0 g2 g1 g01 g12 g012 : ℝ}
    (ha : T4RSound a Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hb : T4RSound b Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012) :
    T4RSound (a.add b) Δ01 Δ12 Δ02 (f0 + g0) (f2 + g2) (f1 + g1) (f01 + g01) (f12 + g12) (f012 + g012) :=
  ⟨by simp [T4R.add, ha.c1, hb.c1], by simp [T4R.add, ha.c01, hb.c01],
   by simp [T4R.add, ha.c12, hb.c12], by simp [T4R.add, ha.c012, hb.c012],
   by linear_combination ha.r01 + hb.r01, by linear_combination ha.r12 + hb.r12,
   by linear_combination ha.r012 + hb.r012⟩

private lemma t4r_scale {a : T4R} {k Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 : ℝ}
    (ha : T4RSound a Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012) :
    T4RSound (a.scale k) Δ01 Δ12 Δ02 (f0 * k) (f2 * k) (f1 * k) (f01 * k) (f12 * k) (f012 * k) :=
  ⟨by simp [T4R.scale, ha.c1], by simp [T4R.scale, ha.c01],
   by simp [T4R.scale, ha.c12], by simp [T4R.scale, ha.c012],
   by linear_combination k * ha.r01, by linear_combination k * ha.r12, by linear_combination k * ha.r012⟩

private lemma t4r_mul {a3 : T3R} {a4 : T4R} {b3 : T3R} {b4 : T4R}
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

private lemma t4r_sq {a3 : T3R} {a4 : T4R}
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

private lemma t4r_inv {c4 : T4R} {i3 : T3R}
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

private lemma t4r_sqrt {c4 : T4R} {s3 : T3R} {inv02 : ℝ}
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

private lemma midR_dd_sound {c : CellIII} (hs : CellSaneIII c)
    {y3 : T3R} {y4 : T4R} {Δ01 Δ12 Δ02 y0 y2 y02 y1 y01 y12 y012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12)
    (hy3 : T3RSound y3 Δ02 y0 y2 y02)
    (hy4 : T4RSound y4 Δ01 Δ12 Δ02 y0 y2 y1 y01 y12 y012)
    (hy0a : 0 ≤ y0) (hy0b : y0 < 1) (hy1a : 0 ≤ y1) (hy1b : y1 < 1) (hy2a : 0 ≤ y2) (hy2b : y2 < 1) :
    let m3 := buildMidR3R y3 c.LG c.UG c.VG
    let (r12, r012) := evalMidR4Bot2R m3 y4 c.LG c.UG c.VG
    let R := midRReal c.LG c.UG c.VG
    ∃ (r01 : ℝ),
      m3.midR.c0 = R y0 ∧ m3.midR.c2 = R y2 ∧
      R y2 - R y0 = m3.midR.c02 * Δ02 ∧
      R y1 - R y0 = r01 * Δ01 ∧ R y2 - R y1 = r12 * Δ12 ∧ r12 - r01 = r012 * Δ02 := by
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
  -- `T3RSound` for `buildMidR3R`:
  have s_g2 : T3RSound (T3R.oneSub (T3R.sq y3)) Δ02 (1 - y0 ^ 2) (1 - y2 ^ 2) (-((y0 + y2) * y02)) := by
    simpa [sq] using t3r_oneSub (t3r_sq hy3)
  have s_g := t3r_sqrt s_g2 h0a.le h2a.le (by positivity)
  have s_1g := t3r_inv (t3r_addConst 1 s_g) h0c h2c
  have s_ay := t3r_oneSub (t3r_mul hy3 s_1g)
  have s_yg := t3r_mul hy3 s_g
  have s_h := t3r_scale (k := 2) s_yg
  have s_lam := t3r_addConst c.LG (t3r_add (t3r_scale (k := c.UG) s_h) (t3r_scale (k := c.VG) (t3r_sq s_h)))
  have s_eta := t3r_inv (t3r_addConst 1 (t3r_mul s_h s_lam)) h0d h2d
  have s_gamYlam := t3r_add s_g (t3r_mul hy3 s_lam)
  have s_ayG := t3r_mul s_ay s_gamYlam
  have s_prod1 := t3r_mul s_g s_ayG
  have s_midR := t3r_scale (k := 2) (t3r_mul s_prod1 s_eta)
  -- `T4RSound` for `evalMidR4FullR`:
  have t_g2 : T4RSound (T4R.oneSub (T4R.sq y3 y4)) Δ01 Δ12 Δ02 (1 - y0 ^ 2) (1 - y2 ^ 2) (1 - y1 ^ 2)
      (-((y0 + y1) * y01)) (-((y1 + y2) * y12)) (-((y0 + y2) * y012 + y01 * y12)) := by
    simpa [sq] using t4r_oneSub (t4r_sq hΔ hy3 hy4)
  have h_inv02 : (T3R.sqrt (T3R.oneSub (T3R.sq y3))).c0 + (T3R.sqrt (T3R.oneSub (T3R.sq y3))).c2 =
      Real.sqrt (1 - y0 ^ 2) + Real.sqrt (1 - y2 ^ 2) := by
    rw [s_g.c0, s_g.c2]
  have t_g := t4r_sqrt hΔ s_g (congrArg Inv.inv h_inv02) t_g2 h0a.le h1a.le h2a.le
    (by positivity) (by positivity) (by positivity)
  have t_1g := t4r_inv hΔ s_1g (t4r_addConst 1 t_g) h0c h1c h2c
  have t_ay := t4r_oneSub (t4r_mul hΔ hy3 hy4 s_1g t_1g)
  have t_yg := t4r_mul hΔ hy3 hy4 s_g t_g
  have t_h := t4r_scale (k := 2) t_yg
  have t_lam := t4r_addConst c.LG
    (t4r_add (t4r_scale (k := c.UG) t_h) (t4r_scale (k := c.VG) (t4r_sq hΔ s_h t_h)))
  have t_eta := t4r_inv hΔ s_eta (t4r_addConst 1 (t4r_mul hΔ s_h t_h s_lam t_lam)) h0d h1d h2d
  have t_gamYlam := t4r_add t_g (t4r_mul hΔ hy3 hy4 s_lam t_lam)
  have t_ayG := t4r_mul hΔ s_ay t_ay s_gamYlam t_gamYlam
  have t_prod1 := t4r_mul hΔ s_g t_g s_ayG t_ayG
  have t_midR := t4r_scale (k := 2) (t4r_mul hΔ s_prod1 t_prod1 s_eta t_eta)
  have hr_eq0 : (buildMidR3R y3 c.LG c.UG c.VG).midR.c0 = midRReal c.LG c.UG c.VG y0 := by
    dsimp only [buildMidR3R]
    rw [s_midR.c0]; unfold midRReal; dsimp only
    ring
  have hr_eq2 : (buildMidR3R y3 c.LG c.UG c.VG).midR.c2 = midRReal c.LG c.UG c.VG y2 := by
    dsimp only [buildMidR3R]
    rw [s_midR.c2]; unfold midRReal; dsimp only
    ring
  have hr_eq1 : (evalMidR4FullR (buildMidR3R y3 c.LG c.UG c.VG) y4 c.LG c.UG c.VG).c1 =
      midRReal c.LG c.UG c.VG y1 := by
    dsimp only [evalMidR4FullR, buildMidR3R]
    rw [t_midR.c1]; unfold midRReal; dsimp only
    ring
  have hr_eq0' : (buildMidR3R y3 c.LG c.UG c.VG).midR.c0 = midRReal c.LG c.UG c.VG y0 := hr_eq0
  have hr_eq1' : (evalMidR4FullR (buildMidR3R y3 c.LG c.UG c.VG) y4 c.LG c.UG c.VG).c1 =
      midRReal c.LG c.UG c.VG y1 := hr_eq1
  have hr_eq2' : (buildMidR3R y3 c.LG c.UG c.VG).midR.c2 = midRReal c.LG c.UG c.VG y2 := hr_eq2
  dsimp only [evalMidR4FullR, buildMidR3R] at hr_eq0' hr_eq1' hr_eq2'
  refine ⟨(evalMidR4FullR (buildMidR3R y3 c.LG c.UG c.VG) y4 c.LG c.UG c.VG).c01,
    hr_eq0, hr_eq2, ?_, ?_, ?_, ?_⟩
  · rw [← hr_eq0, ← hr_eq2]
    dsimp only [buildMidR3R]
    rw [s_midR.c0, s_midR.c2, s_midR.c02]
    exact s_midR.rel
  · dsimp only [evalMidR4FullR, buildMidR3R]
    have h1 := t_midR.r01
    rw [← t_midR.c1, hr_eq1', ← s_midR.c0, hr_eq0', ← t_midR.c01] at h1
    exact h1
  · dsimp only [evalMidR4Bot2R, evalMidR4FullR, buildMidR3R]
    have hr := t_midR.r12
    rw [← t_midR.c1, hr_eq1', ← s_midR.c2, hr_eq2', ← t_midR.c12] at hr
    exact hr
  · dsimp only [evalMidR4Bot2R, evalMidR4FullR, buildMidR3R]
    have hr := t_midR.r012
    rw [← t_midR.c12, ← t_midR.c01, ← t_midR.c012] at hr
    exact hr

/-- Link `eval2R` to `(z2Real, e2Real)` on `0 ≤ u < 1`, `0 < v < 1`, `0 < d < 1/2`. -/
theorem eval2R_eq_real {c : CellIII} (hs : CellSaneIII c)
    {u v d : ℝ} (hd0 : c.d0 ≤ d) (hd1 : d ≤ c.d1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    eval2R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d =
      (z2Real c.LG c.UG c.VG u v d,
       e2Real c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d) := by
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
    midR_dd_sound hs (by ring) hy3_s hyw4_s hvu0 hvu1 hvw0 hvw1 hv0.le hv1
  obtain ⟨mt01, _, _, _, hmt_r01, hmt_r12, hmt_r012⟩ :=
    midR_dd_sound hs (by ring) hy3_s hyt4_s hvu0 hvu1 hvt0 hvt1 hv0.le hv1
  set R := midRReal c.LG c.UG c.VG
  set m3 := buildMidR3R y3 c.LG c.UG c.VG
  set mw := evalMidR4Bot2R m3 yw4 c.LG c.UG c.VG
  set mt := evalMidR4Bot2R m3 yt4 c.LG c.UG c.VG
  have hbw_mul : ∀ (w' sw' mw01' mw12' mw012' d01' d12' : ℝ),
      d01' + d12' = om →
      sw' ^ 2 = w' →
      w' - u ^ 2 = d01' →
      1 - w' = d12' →
      u + sw' ≠ 0 →
      sw' + 1 ≠ 0 →
      R (sw' * v) - R (v * u) = mw01' * d01' →
      R v - R (sw' * v) = mw12' * d12' →
      mw12' - mw01' = mw012' * om →
      let sw01' := (u + sw')⁻¹
      let sw12' := (sw' + 1)⁻¹
      let sw012' := -(sw01' * sw12') * (u + 1)⁻¹
      om * (u * mw012' + sw01' * mw12' + sw012' * R v) * (d01' * d12') =
        d01' * (R v - sw' * R (sw' * v)) - d12' * (sw' * R (sw' * v) - u * R (v * u)) := by
    intro w' sw' mw01' mw12' mw012' d01' d12' hsum hsw2' h01' h12' h01ne h12ne hm01 hm12 hm012
    dsimp only
    have h01s : sw' - u = (u + sw')⁻¹ * d01' := by
      field_simp [h01ne]; linear_combination hsw2' + h01'
    have h12s : 1 - sw' = (sw' + 1)⁻¹ * d12' := by
      field_simp [h12ne]; linear_combination -hsw2' + h12'
    have h012s : (sw' + 1)⁻¹ - (u + sw')⁻¹ = (-((u + sw')⁻¹ * (sw' + 1)⁻¹) * (u + 1)⁻¹) * om := by
      field_simp [h01ne, h12ne, hu1_ne]; dsimp only [om]; ring
    have h1 : R v - sw' * R (sw' * v) = (sw' * mw12' + (sw' + 1)⁻¹ * R v) * d12' := by
      linear_combination sw' * hm12 + R v * h12s
    have h0 : sw' * R (sw' * v) - u * R (v * u) = (u * mw01' + (u + sw')⁻¹ * R (sw' * v)) * d01' := by
      linear_combination u * hm01 + R (sw' * v) * h01s
    rw [h1, h0]
    linear_combination d01' * d12' * (-u * hm012 - (u + sw')⁻¹ * hm12 -
      R v * h012s - mw12' * h01s - (u + sw')⁻¹ * mw12' * hsum)
  have hbw_w := hbw_mul w2 sw mw01 mw.1 mw.2 (d * om) ((1 - d) * om) (by ring) hsw_sq
    (by dsimp only [w2]; ring) (by dsimp only [w2]; ring) husw_ne hsw1_ne hmw_r01 hmw_r12 hmw_r012
  have hbw_t := hbw_mul t2 st mt01 mt.1 mt.2 ((1 - d) * om) (d * om) (by ring) hst_sq
    (by dsimp only [t2]; ring) (by dsimp only [t2]; ring) hust_ne hst1_ne hmt_r01 hmt_r12 hmt_r012
  have h_sw' : Real.sqrt (u * u + d * (1 - u * u)) = sw := by simp only [← sq]; rfl
  have h_st' : Real.sqrt (1 - d * (1 - u * u)) = st := by simp only [← sq]; rfl
  have h_z2 : (eval2R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d).1 = z2Real c.LG c.UG c.VG u v d := by
    dsimp only [eval2R, z2Real]
    rw [h_sw', h_st']
    have h_m3' : buildMidR3R ⟨v * u, v, (u + 1)⁻¹ * v⟩ c.LG c.UG c.VG = m3 := rfl
    have h_mw' : evalMidR4Bot2R m3 ⟨sw * v, (u + sw)⁻¹ * v, (sw + 1)⁻¹ * v,
        -((u + sw)⁻¹ * (sw + 1)⁻¹) * (u + 1)⁻¹ * v⟩ c.LG c.UG c.VG = mw := rfl
    have h_mt' : evalMidR4Bot2R m3 ⟨st * v, (u + st)⁻¹ * v, (st + 1)⁻¹ * v,
        -((u + st)⁻¹ * (st + 1)⁻¹) * (u + 1)⁻¹ * v⟩ c.LG c.UG c.VG = mt := rfl
    rw [h_m3', h_mw', h_mt']
    have hw_z : Real.sqrt (u ^ 2 + d * (1 - u ^ 2)) = sw := rfl
    have ht_z : Real.sqrt (1 - d * (1 - u ^ 2)) = st := rfl
    rw [Real.sqrt_sq hu0, Real.sqrt_one, Real.sqrt_sq (Real.sqrt_nonneg _),
        Real.sqrt_sq (Real.sqrt_nonneg _), hw_z, ht_z]
    have hden : 8 * d * (1 - d) * om ^ 2 ≠ 0 := by positivity
    rw [hmw2]
    have hsum_wt : om * (((u * mw.2 + (u + sw)⁻¹ * mw.1 +
        (-((u + sw)⁻¹ * (sw + 1)⁻¹) * (u + 1)⁻¹) * R v) +
      (u * mt.2 + (u + st)⁻¹ * mt.1 +
        (-((u + st)⁻¹ * (st + 1)⁻¹) * (u + 1)⁻¹) * R v)) *
        (d * om * ((1 - d) * om))) =
        om * (R v + u * R (v * u) - sw * R (sw * v) - st * R (st * v)) := by
      linear_combination hbw_w + hbw_t
    have hsum_wt' := mul_left_cancel₀ hom.ne' hsum_wt
    dsimp only [R] at hsum_wt' ⊢
    rw [mul_comm v sw, mul_comm v st, mul_one, one_mul,
        show 1 - u ^ 2 = om from rfl]
    rw [eq_div_iff hden]
    generalize midRReal c.LG c.UG c.VG v = Rv at hsum_wt' ⊢
    linear_combination -hsum_wt'
  have hf2_eq : let f2 := u * m3.midR.c02 + (u + 1)⁻¹ * m3.midR.c2
      f2 * om = R v - u * R (v * u) := by
    dsimp only
    rw [hmw2]
    have h_sw02 : 1 - u = (u + 1)⁻¹ * om := by field_simp [hu1_ne]; dsimp only [om]; ring
    dsimp only [om] at hmw02 h_sw02 ⊢
    linear_combination -u * hmw02 - R v * h_sw02
  have h_e2 : (eval2R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d).2 =
      e2Real c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d := by
    have hz2' := h_z2
    dsimp only [eval2R] at hz2' ⊢
    dsimp only [e2Real]
    rw [h_sw', h_st'] at hz2' ⊢
    have h_m3' : buildMidR3R { c0 := v * u, c2 := v, c02 := (u + 1)⁻¹ * v } c.LG c.UG c.VG = m3 := rfl
    rw [h_m3'] at hz2' ⊢
    have hf2' : (u * m3.midR.c02 + (u + 1)⁻¹ * m3.midR.c2) =
        (R v - u * R (v * u)) / (1 - u ^ 2) := by
      rw [eq_div_iff hom.ne']; exact hf2_eq
    rw [← hz2', hmw0, hf2', hmw2]
    ring
  exact Prod.ext h_z2 h_e2

/-! ### 3. Soundness of `eval2B`, `pred2Direct2D`, and `pred2Direct3D` -/

def T3BOk (a : T3B) : Prop := a.c0.ok = true ∧ a.c2.ok = true ∧ a.c02.ok = true
def T4BOk (a : T4B) : Prop := a.c1.ok = true ∧ a.c01.ok = true ∧ a.c12.ok = true ∧ a.c012.ok = true
def T4BBot2Ok (a : T4B) : Prop := a.c12.ok = true ∧ a.c012.ok = true

private lemma t3b_ok_addConst {a : T3B} {c : Ball48} (h : T3BOk (a.addConst c)) : T3BOk a :=
  ⟨(bAdd_ok h.1).1, (bAdd_ok h.2.1).1, h.2.2⟩
private lemma t3b_ok_oneSub {a : T3B} (h : T3BOk a.oneSub) : T3BOk a :=
  ⟨(bSub_ok h.1).2, (bSub_ok h.2.1).2, bNeg_ok h.2.2⟩
private lemma t3b_ok_add {a b : T3B} (h : T3BOk (a.add b)) : T3BOk a ∧ T3BOk b :=
  ⟨⟨(bAdd_ok h.1).1, (bAdd_ok h.2.1).1, (bAdd_ok h.2.2).1⟩,
   ⟨(bAdd_ok h.1).2, (bAdd_ok h.2.1).2, (bAdd_ok h.2.2).2⟩⟩
private lemma t3b_ok_scale {a : T3B} {c : Ball48} (h : T3BOk (a.scale c)) : T3BOk a :=
  ⟨(bMul_ok h.1).1, (bMul_ok h.2.1).1, (bMul_ok h.2.2).1⟩
private lemma t3b_ok_mul {a b : T3B} (h : T3BOk (a.mul b)) : T3BOk a ∧ T3BOk b :=
  ⟨⟨(bMul_ok h.1).1, (bMul_ok h.2.1).1, (bMul_ok (bAdd_ok h.2.2).2).1⟩,
   ⟨(bMul_ok h.1).2, (bMul_ok h.2.1).2, (bMul_ok (bAdd_ok h.2.2).1).2⟩⟩
private lemma t3b_ok_sq {a : T3B} (h : T3BOk a.sq) : T3BOk a :=
  ⟨bSq_ok h.1, bSq_ok h.2.1, (bMul_ok h.2.2).2⟩
private lemma t3b_ok_inv {a : T3B} (h : T3BOk a.inv) : T3BOk a :=
  ⟨bInv_ok h.1, bInv_ok h.2.1, bNeg_ok (bMul_ok (bMul_ok h.2.2).1).1⟩
private lemma t3b_ok_sqrt {a : T3B} (h : T3BOk a.sqrt.1) : T3BOk a :=
  ⟨bSqrt_ok h.1, bSqrt_ok h.2.1, (bMul_ok h.2.2).1⟩

private lemma t4b_ok_addConst {a : T4B} {c : Ball48} (h : T4BOk (a.addConst c)) : T4BOk a :=
  ⟨(bAdd_ok h.1).1, h.2.1, h.2.2.1, h.2.2.2⟩
private lemma t4b_ok_oneSub {a : T4B} (h : T4BOk a.oneSub) : T4BOk a :=
  ⟨(bSub_ok h.1).2, bNeg_ok h.2.1, bNeg_ok h.2.2.1, bNeg_ok h.2.2.2⟩
private lemma t4b_ok_add {a b : T4B} (h : T4BOk (a.add b)) : T4BOk a ∧ T4BOk b :=
  ⟨⟨(bAdd_ok h.1).1, (bAdd_ok h.2.1).1, (bAdd_ok h.2.2.1).1, (bAdd_ok h.2.2.2).1⟩,
   ⟨(bAdd_ok h.1).2, (bAdd_ok h.2.1).2, (bAdd_ok h.2.2.1).2, (bAdd_ok h.2.2.2).2⟩⟩
private lemma t4b_ok_scale {a : T4B} {c : Ball48} (h : T4BOk (a.scale c)) : T4BOk a :=
  ⟨(bMul_ok h.1).1, (bMul_ok h.2.1).1, (bMul_ok h.2.2.1).1, (bMul_ok h.2.2.2).1⟩
private lemma t4b_ok_mul {a3 : T3B} {a4 : T4B} {b3 : T3B} {b4 : T4B} (h : T4BOk (T4B.mul a3 a4 b3 b4)) :
    T4BOk a4 ∧ T4BOk b4 ∧ b3.c2.ok = true :=
  ⟨⟨(bMul_ok h.1).1, (bMul_ok (bAdd_ok h.2.1).2).1, (bMul_ok (bAdd_ok h.2.2.1).2).1,
    (bMul_ok (bAdd_ok h.2.2.2).2).1⟩,
   ⟨(bMul_ok h.1).2, (bMul_ok (bAdd_ok h.2.1).1).2, (bMul_ok (bAdd_ok h.2.2.1).1).2,
    (bMul_ok (bAdd_ok (bAdd_ok h.2.2.2).1).1).2⟩,
   (bMul_ok (bAdd_ok h.2.2.1).2).2⟩
private lemma t4b_ok_sq {a3 : T3B} {a4 : T4B} (h : T4BOk (T4B.sq a3 a4)) : T4BOk a4 :=
  ⟨bSq_ok h.1, (bMul_ok h.2.1).2, (bMul_ok h.2.2.1).2, (bMul_ok (bAdd_ok h.2.2.2).1).2⟩
private lemma t4b_ok_inv {c4 : T4B} {i3 : T3B} (h : T4BOk (T4B.inv c4 i3)) : T4BOk c4 :=
  ⟨bInv_ok h.1, bNeg_ok (bMul_ok (bMul_ok h.2.1).1).1, bNeg_ok (bMul_ok (bMul_ok h.2.2.1).1).1,
   (bMul_ok (bAdd_ok (bMul_ok h.2.2.2).2).2).1⟩
private lemma t4b_ok_sqrt {c4 : T4B} {s3 : T3B} {inv02 : Ball48} (h : T4BOk (T4B.sqrt c4 s3 inv02)) : T4BOk c4 :=
  ⟨bSqrt_ok h.1, (bMul_ok h.2.1).1, (bMul_ok h.2.2.1).1, (bAdd_ok (bMul_ok h.2.2.2).1).1⟩
private lemma t4b_ok_inv_bot2 {c4 : T4B} {i3 : T3B} (h : T4BBot2Ok (T4B.inv c4 i3)) : T4BOk c4 :=
  ⟨bInv_ok (bMul_ok (bMul_ok h.1).1).2,
   (bMul_ok (bAdd_ok (bMul_ok h.2).2).1).1,
   bNeg_ok (bMul_ok (bMul_ok h.1).1).1,
   (bMul_ok (bAdd_ok (bMul_ok h.2).2).2).1⟩
private lemma t4b_ok_mulBot2 {a3 : T3B} {a4 : T4B} {b3 : T3B} {b4 : T4B}
    (h1 : (T4B.mulBot2 a3 a4 b3 b4).1.ok = true) (h2 : (T4B.mulBot2 a3 a4 b3 b4).2.ok = true) :
    T4BOk a4 ∧ T4BBot2Ok b4 := by
  have ha1 := bAdd_ok h1; have ha2 := bAdd_ok h2; have ha2a := bAdd_ok ha2.1
  exact ⟨⟨(bMul_ok ha1.1).1, (bMul_ok ha2a.2).1, (bMul_ok ha1.2).1, (bMul_ok ha2.2).1⟩,
   ⟨(bMul_ok ha1.1).2, (bMul_ok ha2a.1).2⟩⟩

def T3BContains (a : T3B) (r : T3R) : Prop :=
  a.c0.contains r.c0 ∧ a.c2.contains r.c2 ∧ a.c02.contains r.c02

def T4BContains (a : T4B) (r : T4R) : Prop :=
  a.c1.contains r.c1 ∧ a.c01.contains r.c01 ∧ a.c12.contains r.c12 ∧ a.c012.contains r.c012

def T4BBot2Contains (a : T4B) (r : T4R) : Prop :=
  a.c12.contains r.c12 ∧ a.c012.contains r.c012

private lemma t3b_contains_addConst {a : T3B} {c : Ball48} {r : T3R} {k : ℝ}
    (ha : T3BContains a r) (hc : c.contains k) (hok : T3BOk (a.addConst c)) :
    T3BContains (a.addConst c) (r.addConst k) :=
  ⟨bAdd_sound ha.1 hc hok.1, bAdd_sound ha.2.1 hc hok.2.1, ha.2.2⟩

private lemma t3b_contains_oneSub {a : T3B} {r : T3R}
    (ha : T3BContains a r) (hok : T3BOk a.oneSub) : T3BContains a.oneSub r.oneSub :=
  ⟨bSub_sound b1_contains ha.1 hok.1, bSub_sound b1_contains ha.2.1 hok.2.1,
   bNeg_sound ha.2.2 hok.2.2⟩

private lemma t3b_contains_add {a b : T3B} {r s : T3R}
    (ha : T3BContains a r) (hb : T3BContains b s) (hok : T3BOk (a.add b)) :
    T3BContains (a.add b) (r.add s) :=
  ⟨bAdd_sound ha.1 hb.1 hok.1, bAdd_sound ha.2.1 hb.2.1 hok.2.1,
   bAdd_sound ha.2.2 hb.2.2 hok.2.2⟩

private lemma t3b_contains_scale {a : T3B} {c : Ball48} {r : T3R} {k : ℝ}
    (ha : T3BContains a r) (hc : c.contains k) (hok : T3BOk (a.scale c)) :
    T3BContains (a.scale c) (r.scale k) :=
  ⟨bMul_sound ha.1 hc hok.1, bMul_sound ha.2.1 hc hok.2.1, bMul_sound ha.2.2 hc hok.2.2⟩

private lemma t3b_contains_mul {a b : T3B} {r s : T3R}
    (ha : T3BContains a r) (hb : T3BContains b s) (hok : T3BOk (a.mul b)) :
    T3BContains (a.mul b) (r.mul s) :=
  have h := bAdd_ok hok.2.2
  ⟨bMul_sound ha.1 hb.1 hok.1, bMul_sound ha.2.1 hb.2.1 hok.2.1,
   bAdd_sound (bMul_sound ha.1 hb.2.2 h.1) (bMul_sound ha.2.2 hb.2.1 h.2) hok.2.2⟩

private lemma t3b_contains_sq {a : T3B} {r : T3R}
    (ha : T3BContains a r) (hok : T3BOk a.sq) : T3BContains a.sq r.sq :=
  have h := bMul_ok hok.2.2
  ⟨bSq_sound ha.1 hok.1, bSq_sound ha.2.1 hok.2.1,
   bMul_sound (bAdd_sound ha.1 ha.2.1 h.1) ha.2.2 hok.2.2⟩

private lemma t3b_contains_inv {a : T3B} {r : T3R}
    (ha : T3BContains a r) (hok : T3BOk a.inv) : T3BContains a.inv r.inv :=
  have hi0 := bInv_sound ha.1 hok.1
  have hi2 := bInv_sound ha.2.1 hok.2.1
  have h1 := bMul_ok hok.2.2
  have h2 := bMul_ok h1.1
  ⟨hi0.2, hi2.2,
   bMul_sound (bMul_sound (bNeg_sound ha.2.2 h2.1) hi0.2 h1.1) hi2.2 hok.2.2⟩

private lemma t3b_contains_sqrt {a : T3B} {r : T3R}
    (ha : T3BContains a r) (hok : T3BOk a.sqrt.1) :
    T3BContains a.sqrt.1 r.sqrt ∧ a.sqrt.2.contains (Real.sqrt r.c0 + Real.sqrt r.c2)⁻¹ :=
  have h1 := bMul_ok hok.2.2
  have hinv := h1.2
  have hsum := bInv_ok hinv
  have hsum_ok := bAdd_ok hsum
  have hs0 := bSqrt_sound ha.1 hsum_ok.1
  have hs2 := bSqrt_sound ha.2.1 hsum_ok.2
  have hinv_s := bInv_sound (bAdd_sound hs0.2 hs2.2 hsum) hinv
  ⟨⟨hs0.2, hs2.2, bMul_sound ha.2.2 hinv_s.2 hok.2.2⟩, hinv_s.2⟩

private lemma t4b_contains_addConst {a : T4B} {c : Ball48} {r : T4R} {k : ℝ}
    (ha : T4BContains a r) (hc : c.contains k) (hok : T4BOk (a.addConst c)) :
    T4BContains (a.addConst c) (r.addConst k) :=
  ⟨bAdd_sound ha.1 hc hok.1, ha.2.1, ha.2.2.1, ha.2.2.2⟩

private lemma t4b_contains_add {a b : T4B} {r s : T4R}
    (ha : T4BContains a r) (hb : T4BContains b s) (hok : T4BOk (a.add b)) :
    T4BContains (a.add b) (r.add s) :=
  ⟨bAdd_sound ha.1 hb.1 hok.1, bAdd_sound ha.2.1 hb.2.1 hok.2.1,
   bAdd_sound ha.2.2.1 hb.2.2.1 hok.2.2.1, bAdd_sound ha.2.2.2 hb.2.2.2 hok.2.2.2⟩

private lemma t4b_contains_oneSub {a : T4B} {r : T4R}
    (ha : T4BContains a r) (hok : T4BOk a.oneSub) : T4BContains a.oneSub r.oneSub :=
  ⟨bSub_sound b1_contains ha.1 hok.1, bNeg_sound ha.2.1 hok.2.1,
   bNeg_sound ha.2.2.1 hok.2.2.1, bNeg_sound ha.2.2.2 hok.2.2.2⟩

private lemma t4b_contains_scale {a : T4B} {c : Ball48} {r : T4R} {k : ℝ}
    (ha : T4BContains a r) (hc : c.contains k) (hok : T4BOk (a.scale c)) :
    T4BContains (a.scale c) (r.scale k) :=
  ⟨bMul_sound ha.1 hc hok.1, bMul_sound ha.2.1 hc hok.2.1,
   bMul_sound ha.2.2.1 hc hok.2.2.1, bMul_sound ha.2.2.2 hc hok.2.2.2⟩

private lemma t4b_contains_mul {a3 : T3B} {a4 : T4B} {b3 : T3B} {b4 : T4B}
    {r3 : T3R} {r4 : T4R} {s3 : T3R} {s4 : T4R}
    (ha3 : a3.c0.contains r3.c0) (ha4 : T4BContains a4 r4)
    (hb3 : b3.c2.contains s3.c2) (hb4 : T4BContains b4 s4)
    (hok : T4BOk (T4B.mul a3 a4 b3 b4)) :
    T4BContains (T4B.mul a3 a4 b3 b4) (T4R.mul r3 r4 s3 s4) :=
  have h01 := bAdd_ok hok.2.1
  have h12 := bAdd_ok hok.2.2.1
  have h012 := bAdd_ok hok.2.2.2
  have h012a := bAdd_ok h012.1
  ⟨bMul_sound ha4.1 hb4.1 hok.1,
   bAdd_sound (bMul_sound ha3 hb4.2.1 h01.1) (bMul_sound ha4.2.1 hb4.1 h01.2) hok.2.1,
   bAdd_sound (bMul_sound ha4.1 hb4.2.2.1 h12.1) (bMul_sound ha4.2.2.1 hb3 h12.2) hok.2.2.1,
   bAdd_sound (bAdd_sound (bMul_sound ha3 hb4.2.2.2 h012a.1) (bMul_sound ha4.2.1 hb4.2.2.1 h012a.2) h012.1)
     (bMul_sound ha4.2.2.2 hb3 h012.2) hok.2.2.2⟩

private lemma t4b_contains_sq {a3 : T3B} {a4 : T4B} {r3 : T3R} {r4 : T4R}
    (ha3 : a3.c0.contains r3.c0 ∧ a3.c2.contains r3.c2) (ha4 : T4BContains a4 r4)
    (hok : T4BOk (T4B.sq a3 a4)) :
    T4BContains (T4B.sq a3 a4) (T4R.sq r3 r4) :=
  have h01 := bMul_ok hok.2.1
  have h12 := bMul_ok hok.2.2.1
  have h012 := bAdd_ok hok.2.2.2
  have h012a := bMul_ok h012.1
  ⟨bSq_sound ha4.1 hok.1,
   bMul_sound (bAdd_sound ha3.1 ha4.1 h01.1) ha4.2.1 hok.2.1,
   bMul_sound (bAdd_sound ha4.1 ha3.2 h12.1) ha4.2.2.1 hok.2.2.1,
   bAdd_sound (bMul_sound (bAdd_sound ha3.1 ha3.2 h012a.1) ha4.2.2.2 h012.1)
     (bMul_sound ha4.2.1 ha4.2.2.1 h012.2) hok.2.2.2⟩

private lemma t4b_contains_inv {c4 : T4B} {i3 : T3B} {r4 : T4R} {i3R : T3R}
    (hc4 : T4BContains c4 r4) (hi3 : i3.c0.contains i3R.c0 ∧ i3.c2.contains i3R.c2)
    (hok : T4BOk (T4B.inv c4 i3)) :
    T4BContains (T4B.inv c4 i3) (T4R.inv r4 i3R) :=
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

private lemma t4b_contains_sqrt {c4 : T4B} {s3 : T3B} {inv02 : Ball48}
    {r4 : T4R} {s3R : T3R} {inv02R : ℝ}
    (hc4 : T4BContains c4 r4) (hs3 : s3.c0.contains s3R.c0 ∧ s3.c2.contains s3R.c2)
    (hinv02 : inv02.contains inv02R) (hok : T4BOk (T4B.sqrt c4 s3 inv02)) :
    T4BContains (T4B.sqrt c4 s3 inv02) (T4R.sqrt r4 s3R inv02R) := by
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

private lemma t4b_contains_inv_bot2 {c4 : T4B} {i3 : T3B} {r4 : T4R} {i3R : T3R}
    (hc4 : T4BContains c4 r4) (hi3 : i3.c0.contains i3R.c0 ∧ i3.c2.contains i3R.c2)
    (hok : T4BBot2Ok (T4B.inv c4 i3)) :
    T4BBot2Contains (T4B.inv c4 i3) (T4R.inv r4 i3R) :=
  have h12 := bMul_ok hok.1
  have h12a := bMul_ok h12.1
  have hi1 := bInv_sound hc4.1 h12a.2
  have h012 := bMul_ok hok.2
  have h012b := bAdd_ok h012.2
  have hc12 := bMul_sound (bMul_sound (bNeg_sound hc4.2.2.1 h12a.1) hi1.2 h12.1) hi3.2 hok.1
  ⟨hc12,
   bMul_sound (bNeg_sound hi3.1 h012.1)
     (bAdd_sound (bMul_sound hc4.2.1 hc12 h012b.1) (bMul_sound hc4.2.2.2 hi3.2 h012b.2) h012.2) hok.2⟩

private lemma t4b_contains_mulBot2 {a3 : T3B} {a4 : T4B} {b3 : T3B} {b4 : T4B}
    {r3 : T3R} {r4 : T4R} {s3 : T3R} {s4 : T4R}
    (ha3 : a3.c0.contains r3.c0) (ha4 : T4BContains a4 r4)
    (hb3 : b3.c2.contains s3.c2) (hb4 : T4BBot2Contains b4 s4)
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

structure MidR3BSound (m3 : MidR3B) (m3R : MidR3R) : Prop where
  y        : T3BContains m3.y m3R.y
  gamma    : T3BContains m3.gamma m3R.gamma
  inv02Gam : m3.inv02Gam.contains m3R.inv02Gam
  inv1pg   : T3BContains m3.inv1pg m3R.inv1pg
  ay       : T3BContains m3.ay m3R.ay
  h        : T3BContains m3.h m3R.h
  lam      : T3BContains m3.lam m3R.lam
  eta      : T3BContains m3.eta m3R.eta
  gamYlam  : T3BContains m3.gamYlam m3R.gamYlam
  prod1    : T3BContains m3.prod1 m3R.prod1
  midR     : T3BContains m3.midR m3R.midR

lemma buildMidR3B_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {y3 : T3B} {y3R : T3R} (hy3 : T3BContains y3 y3R)
    (hok : T3BOk (buildMidR3B y3 cp).midR) :
    MidR3BSound (buildMidR3B y3 cp) (buildMidR3R y3R c.LG c.UG c.VG) := by
  dsimp only [buildMidR3B, buildMidR3R]
  have hm3_mul := t3b_ok_mul (t3b_ok_scale hok)
  have hm3_prod1_ok := hm3_mul.1
  have hm3_eta_ok := hm3_mul.2
  have hm3_prod1_m := t3b_ok_mul hm3_prod1_ok
  have hm3_gam_ok := hm3_prod1_m.1
  have hm3_ayG_m := t3b_ok_mul hm3_prod1_m.2
  have hm3_ay_ok := hm3_ayG_m.1
  have hm3_gamYlam_ok := hm3_ayG_m.2
  have hm3_gam2_ok := t3b_ok_sqrt hm3_gam_ok
  have hm3_inv1pg_ok := (t3b_ok_mul (t3b_ok_oneSub hm3_ay_ok)).2
  have hm3_lam_ok := (t3b_ok_mul (t3b_ok_add hm3_gamYlam_ok).2).2
  have hm3_lam_a := t3b_ok_add (t3b_ok_addConst hm3_lam_ok)
  have hm3_h_ok := t3b_ok_scale hm3_lam_a.1
  have hm3_h2_ok := t3b_ok_scale hm3_lam_a.2
  have hm3_yg_ok := t3b_ok_scale hm3_h_ok
  have hm3_eta_hl := t3b_ok_addConst (t3b_ok_inv hm3_eta_ok)
  have sg2 := t3b_contains_oneSub (t3b_contains_sq hy3 (t3b_ok_oneSub hm3_gam2_ok)) hm3_gam2_ok
  have sg := t3b_contains_sqrt sg2 hm3_gam_ok
  have s1g := t3b_contains_inv (t3b_contains_addConst sg.1 b1_contains (t3b_ok_inv hm3_inv1pg_ok)) hm3_inv1pg_ok
  have say := t3b_contains_oneSub (t3b_contains_mul hy3 s1g (t3b_ok_oneSub hm3_ay_ok)) hm3_ay_ok
  have sh := t3b_contains_scale (t3b_contains_mul hy3 sg.1 hm3_yg_ok) b2_contains hm3_h_ok
  have slam := t3b_contains_addConst
    (t3b_contains_add (t3b_contains_scale sh hcp.UG hm3_lam_a.1)
      (t3b_contains_scale (t3b_contains_sq sh hm3_h2_ok) hcp.VG hm3_lam_a.2)
      (t3b_ok_addConst hm3_lam_ok))
    hcp.LG hm3_lam_ok
  have seta := t3b_contains_inv
    (t3b_contains_addConst (t3b_contains_mul sh slam hm3_eta_hl) b1_contains (t3b_ok_inv hm3_eta_ok))
    hm3_eta_ok
  have sgamYlam := t3b_contains_add sg.1 (t3b_contains_mul hy3 slam (t3b_ok_add hm3_gamYlam_ok).2) hm3_gamYlam_ok
  have sprod1 := t3b_contains_mul sg.1 (t3b_contains_mul say sgamYlam hm3_prod1_m.2) hm3_prod1_ok
  have smidR := t3b_contains_scale (t3b_contains_mul sprod1 seta (t3b_ok_scale hok)) b2_contains hok
  exact ⟨hy3, sg.1, sg.2, s1g, say, sh, slam, seta, sgamYlam, sprod1, smidR⟩

lemma evalMidR4Bot2B_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {m3 : MidR3B} {m3R : MidR3R} (hm3 : MidR3BSound m3 m3R)
    {y4 : T4B} {y4R : T4R} (hy4 : T4BContains y4 y4R)
    (h1 : (evalMidR4Bot2B m3 y4 cp).1.ok = true)
    (h2 : (evalMidR4Bot2B m3 y4 cp).2.ok = true) :
    (evalMidR4Bot2B m3 y4 cp).1.contains (evalMidR4Bot2R m3R y4R c.LG c.UG c.VG).1 ∧
    (evalMidR4Bot2B m3 y4 cp).2.contains (evalMidR4Bot2R m3R y4R c.LG c.UG c.VG).2 := by
  dsimp only [evalMidR4Bot2B, evalMidR4Bot2R, evalMidR4FullR] at h1 h2 ⊢
  have hm1 := bMul_ok h1
  have hm2 := bMul_ok h2
  have hb := t4b_ok_mulBot2 hm1.1 hm2.1
  have hprod1_ok := hb.1
  have heta_ok := hb.2
  have hprod1_m := t4b_ok_mul hprod1_ok
  have hgam_ok := hprod1_m.1
  have hayG_ok := hprod1_m.2.1
  have hayG3_c2_ok := hprod1_m.2.2
  have hayG_m := t4b_ok_mul hayG_ok
  have hay_ok := hayG_m.1
  have hgamYlam_ok := hayG_m.2.1
  have hyinv_ok := t4b_ok_mul (t4b_ok_oneSub hay_ok)
  have hinv1pg_ok := hyinv_ok.2.1
  have hgam2_ok := t4b_ok_sqrt hgam_ok
  have heta_hl := t4b_ok_addConst (t4b_ok_inv_bot2 heta_ok)
  have heta_m := t4b_ok_mul heta_hl
  have hh_ok := heta_m.1
  have hlam_ok := heta_m.2.1
  have hlam_a := t4b_ok_add (t4b_ok_addConst hlam_ok)
  have hh2_ok := t4b_ok_scale hlam_a.2
  have hyg_ok := t4b_ok_scale hh_ok
  have tg2 := t4b_contains_oneSub
    (t4b_contains_sq ⟨hm3.y.1, hm3.y.2.1⟩ hy4 (t4b_ok_oneSub hgam2_ok)) hgam2_ok
  have tg := t4b_contains_sqrt tg2 ⟨hm3.gamma.1, hm3.gamma.2.1⟩ hm3.inv02Gam hgam_ok
  have t1g := t4b_contains_inv (t4b_contains_addConst tg b1_contains (t4b_ok_inv hinv1pg_ok))
    ⟨hm3.inv1pg.1, hm3.inv1pg.2.1⟩ hinv1pg_ok
  have tay := t4b_contains_oneSub
    (t4b_contains_mul hm3.y.1 hy4 hm3.inv1pg.2.1 t1g (t4b_ok_oneSub hay_ok)) hay_ok
  have th := t4b_contains_scale (t4b_contains_mul hm3.y.1 hy4 hm3.gamma.2.1 tg hyg_ok)
    b2_contains hh_ok
  have tlam := t4b_contains_addConst
    (t4b_contains_add (t4b_contains_scale th hcp.UG hlam_a.1)
      (t4b_contains_scale (t4b_contains_sq ⟨hm3.h.1, hm3.h.2.1⟩ th hh2_ok) hcp.VG hlam_a.2)
      (t4b_ok_addConst hlam_ok))
    hcp.LG hlam_ok
  have teta := t4b_contains_inv_bot2
    (t4b_contains_addConst (t4b_contains_mul hm3.h.1 th hm3.lam.2.1 tlam heta_hl)
      b1_contains (t4b_ok_inv_bot2 heta_ok))
    ⟨hm3.eta.1, hm3.eta.2.1⟩ heta_ok
  have tgamYlam := t4b_contains_add tg
    (t4b_contains_mul hm3.y.1 hy4 hm3.lam.2.1 tlam (t4b_ok_add hgamYlam_ok).2) hgamYlam_ok
  have tayG := t4b_contains_mul hm3.ay.1 tay hm3.gamYlam.2.1 tgamYlam hayG_ok
  have hayG3_c2 : (m3.ay.mul m3.gamYlam).c2.contains (m3R.ay.mul m3R.gamYlam).c2 :=
    bMul_sound hm3.ay.2.1 hm3.gamYlam.2.1 hayG3_c2_ok
  have tprod1 := t4b_contains_mul hm3.gamma.1 tg hayG3_c2 tayG hprod1_ok
  have hmul := t4b_contains_mulBot2 hm3.prod1.1 tprod1 hm3.eta.2.1 teta hm1.1 hm2.1
  exact ⟨bMul_sound hmul.1 b2_contains h1, bMul_sound hmul.2 b2_contains h2⟩

private lemma buildMidR3B_y_ok {y3 : T3B} {cp : CP} (h : T3BOk (buildMidR3B y3 cp).midR) : T3BOk y3 :=
  have hp := (t3b_ok_mul (t3b_ok_scale h)).1
  have hgamYlam := (t3b_ok_mul (t3b_ok_mul hp).2).2
  (t3b_ok_mul (t3b_ok_add hgamYlam).2).1

private lemma evalMidR4Bot2B_y4_ok {m3 : MidR3B} {y4 : T4B} {cp : CP}
    (h1 : (evalMidR4Bot2B m3 y4 cp).1.ok = true)
    (h2 : (evalMidR4Bot2B m3 y4 cp).2.ok = true) : T4BOk y4 := by
  dsimp only [evalMidR4Bot2B] at h1 h2
  have hb := t4b_ok_mulBot2 (bMul_ok h1).1 (bMul_ok h2).1
  have hay := (t4b_ok_mul (t4b_ok_mul hb.1).2.1).1
  exact (t4b_ok_mul (t4b_ok_oneSub hay)).1

private structure Eval2RootsSound (bu bv bd : Ball48) (u v d : ℝ) : Prop where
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

private lemma eval2B_roots_sound {bu bv bd : Ball48} {u v d : ℝ}
    (hu : bu.contains u) (hv : bv.contains v) (hd : bd.contains d)
    (hsw012_ok : (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu)))))))
      (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))).ok = true)
    (hst012_ok : (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu)))))))
      (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))).ok = true)
    (hvu_ok : (bMul bv bu).ok = true) :
    Eval2RootsSound bu bv bd u v d := by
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

private lemma eval2B_mid_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {bu bv bd : Ball48} {u v d : ℝ}
    (hv : bv.contains v) (hr : Eval2RootsSound bu bv bd u v d)
    (hm3_ok : T3BOk (buildMidR3B { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv } cp).midR)
    (hmw_ok1 : (evalMidR4Bot2B (buildMidR3B { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv } cp)
      { c1 := bMul (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) bv
      , c01 := bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))))) bv
      , c12 := bMul (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)) bv
      , c012 := bMul (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu)))))))
          (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))) bv } cp).1.ok = true)
    (hmw_ok2 : (evalMidR4Bot2B (buildMidR3B { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv } cp)
      { c1 := bMul (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) bv
      , c01 := bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))))) bv
      , c12 := bMul (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)) bv
      , c012 := bMul (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu)))))))
          (bInv (bAdd (bSqrt (bAdd (bSq bu) (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))) bv } cp).2.ok = true)
    (hmt_ok1 : (evalMidR4Bot2B (buildMidR3B { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv } cp)
      { c1 := bMul (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) bv
      , c01 := bMul (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))))) bv
      , c12 := bMul (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1)) bv
      , c012 := bMul (bMul (bNeg (bMul (bInv (bAdd bu (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu)))))))
          (bInv (bAdd (bSqrt (bSub b1 (bMul bd (bSub b1 (bSq bu))))) b1)))) (bInv (bAdd bu b1))) bv } cp).1.ok = true)
    (hmt_ok2 : (evalMidR4Bot2B (buildMidR3B { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv } cp)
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
    let m3R := buildMidR3R y3R c.LG c.UG c.VG
    let yw4R : T4R := { c1 := sw * v, c01 := sw01 * v, c12 := sw12 * v, c012 := sw012 * v }
    let yt4R : T4R := { c1 := st * v, c01 := st01 * v, c12 := st12 * v, c012 := st012 * v }
    let y3B : T3B := { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv }
    let m3B := buildMidR3B y3B cp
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
    MidR3BSound m3B m3R ∧
    ((evalMidR4Bot2B m3B yw4B cp).1.contains (evalMidR4Bot2R m3R yw4R c.LG c.UG c.VG).1 ∧
     (evalMidR4Bot2B m3B yw4B cp).2.contains (evalMidR4Bot2R m3R yw4R c.LG c.UG c.VG).2) ∧
    ((evalMidR4Bot2B m3B yt4B cp).1.contains (evalMidR4Bot2R m3R yt4R c.LG c.UG c.VG).1 ∧
     (evalMidR4Bot2B m3B yt4B cp).2.contains (evalMidR4Bot2R m3R yt4R c.LG c.UG c.VG).2) := by
  have hy3_ok := buildMidR3B_y_ok hm3_ok
  have hc02_s := bMul_sound hr.sw02 hv hy3_ok.2.2
  have hyw4_ok := evalMidR4Bot2B_y4_ok hmw_ok1 hmw_ok2
  have hyt4_ok := evalMidR4Bot2B_y4_ok hmt_ok1 hmt_ok2
  have hy3_s : T3BContains { c0 := bMul bv bu, c2 := bv, c02 := bMul (bInv (bAdd bu b1)) bv }
      { c0 := v * u, c2 := v, c02 := (u + 1)⁻¹ * v } :=
    ⟨hr.vu, hv, hc02_s⟩
  have hm3_s := buildMidR3B_sound hcp hy3_s hm3_ok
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
  have hyw4_s : T4BContains yw4B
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
  have hyt4_s : T4BContains yt4B
      { c1 := Real.sqrt (1 - d * (1 - u * u)) * v
      , c01 := (u + Real.sqrt (1 - d * (1 - u * u)))⁻¹ * v
      , c12 := (Real.sqrt (1 - d * (1 - u * u)) + 1)⁻¹ * v
      , c012 := (-((u + Real.sqrt (1 - d * (1 - u * u)))⁻¹ *
          (Real.sqrt (1 - d * (1 - u * u)) + 1)⁻¹) * (u + 1)⁻¹) * v } :=
    ⟨ht1_s, ht01_s, ht12_s, ht012_s⟩
  exact ⟨hm3_s, evalMidR4Bot2B_sound hcp hm3_s hyw4_s hmw_ok1 hmw_ok2,
    evalMidR4Bot2B_sound hcp hm3_s hyt4_s hmt_ok1 hmt_ok2⟩

lemma eval2B_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {bu bv bd bsRho2 : Ball48} {u v d : ℝ}
    (hu : bu.contains u) (hv : bv.contains v) (hd : bd.contains d)
    (hsRho2 : bsRho2.contains (4 * d * (1 - d)))
    (hzOk : (eval2B cp bsRho2 bu bv bd).1.ok = true)
    (heOk : (eval2B cp bsRho2 bu bv bd).2.ok = true) :
    (eval2B cp bsRho2 bu bv bd).1.contains (eval2R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d).1 ∧
    (eval2B cp bsRho2 bu bv bd).2.contains (eval2R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v d).2 := by
  dsimp only [eval2B, eval2R] at hzOk heOk ⊢
  have he2 := bSub_ok heOk
  have hmul_mu := bMul_ok he2.2
  have hden_sq := bSq_ok hmul_mu.2
  have hden_add := bAdd_ok hden_sq
  have hf2_inv := bMul_ok hden_add.2
  have hf2_add := bAdd_ok hf2_inv.1
  have hu_m02 := bMul_ok hf2_add.1
  have hsw02_m2 := bMul_ok hf2_add.2
  have hmidR02_ok := hu_m02.2
  have hmidR2_ok := hsw02_m2.2
  have hmul_z2 := bMul_ok he2.1
  have hadd_sig_lam := bAdd_ok hmul_z2.2
  have hlamT := (bMul_ok hadd_sig_lam.2).2
  have hlamT_a := bMul_ok hlamT
  have hlamT_b := bMul_ok hlamT_a.1
  have homU_sq_ok := hlamT_b.2
  have hsig := bAdd_ok hadd_sig_lam.1
  have ht1 := (bMul_ok hsig.1).2
  have hmidR0_ok := (bMul_ok ht1).2
  have hz_mul := bMul_ok hzOk
  have hz_add := bAdd_ok hz_mul.2
  have hchiW := bAdd_ok hz_add.1
  have hchiWa := bAdd_ok hchiW.1
  have hmw_ok2 := (bMul_ok hchiWa.1).2
  have hmw_ok1 := (bMul_ok hchiWa.2).2
  have hchiT := bAdd_ok hz_add.2
  have hchiTa := bAdd_ok hchiT.1
  have hmt_ok2 := (bMul_ok hchiTa.1).2
  have hmt_ok1 := (bMul_ok hchiTa.2).2
  have hsw012_ok := (bMul_ok hchiW.2).1
  have hst012_ok := (bMul_ok hchiT.2).1
  have hvu_ok := (buildMidR3B_y_ok ⟨hmidR0_ok, hmidR2_ok, hmidR02_ok⟩).1
  have hr := eval2B_roots_sound hu hv hd hsw012_ok hst012_ok hvu_ok
  have hmid := eval2B_mid_sound hcp hv hr ⟨hmidR0_ok, hmidR2_ok, hmidR02_ok⟩ hmw_ok1 hmw_ok2 hmt_ok1 hmt_ok2
  have hm3_s := hmid.1
  have hmw_s := hmid.2.1
  have hmt_s := hmid.2.2
  have sf2 := bAdd_sound (bMul_sound hu hm3_s.midR.2.2 hf2_add.1)
    (bMul_sound hr.sw02 hm3_s.midR.2.1 hf2_add.2) hf2_inv.1
  have schiW012 := bAdd_sound
    (bAdd_sound (bMul_sound hu hmw_s.2 hchiWa.1)
      (bMul_sound hr.sw01 hmw_s.1 hchiWa.2) hchiW.1)
    (bMul_sound hr.sw012 hm3_s.midR.2.1 hchiW.2) hz_add.1
  have schiT012 := bAdd_sound
    (bAdd_sound (bMul_sound hu hmt_s.2 hchiTa.1)
      (bMul_sound hr.st01 hmt_s.1 hchiTa.2) hchiT.1)
    (bMul_sound hr.st012 hm3_s.midR.2.1 hchiT.2) hz_add.2
  have sz2 := bMul_sound bm1_8_contains (bAdd_sound schiW012 schiT012 hz_mul.2) hzOk
  have st1 := bMul_sound hu hm3_s.midR.1 ht1
  have st0 := hm3_s.midR.2.1
  have slamTerm := bMul_sound
    (bMul_sound hsRho2 (bSq_sound hr.omU homU_sq_ok) hlamT_a.1) sz2 hlamT
  have sden := bSq_sound (bAdd_sound hv (bMul_sound sf2 hcp.invG0 hden_add.2) hden_sq) hmul_mu.2
  have s_at1 := (mul_comm c.alpha _) ▸ bMul_sound hcp.alpha st1 hsig.1
  have s_at0 := (mul_comm (1 - c.alpha) _) ▸ bMul_sound hcp.omAlpha st0 hsig.2
  have s_lam := (mul_comm c.Lam _) ▸ bMul_sound hcp.Lambda slamTerm hadd_sig_lam.2
  have s_mu := (mul_comm c.mu _) ▸ bMul_sound hcp.mu sden he2.2
  have se2 := bSub_sound
    (bMul_sound sz2 (bAdd_sound (bAdd_sound s_at1 s_at0 hadd_sig_lam.1) s_lam hmul_z2.2) he2.1)
    s_mu heOk
  exact ⟨sz2, se2⟩

/-- Soundness of `pred2Direct2D` on `(δ, u, v) ∈ [c.d0, c.d1] × [0, 1) × (0, 1)`. -/
theorem pred2Direct2D_sound {c2 : CP2D} {c : CellIII}
    (hc2 : CP2DSound c2 c) (hs : CellSaneIII c)
    {bu bv : Ball48} {δ u v : ℝ}
    (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hu : bu.contains u) (hv : bv.contains v)
    (hpred : pred2Direct2D c2 bu bv = true) :
    0 < pairDIII c δ (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) ∧
      4 * δ * (1 - δ) * c.mu * pairWIII c (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) ^ 2 <
        pairDIII c δ (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) *
          (pairSIII c (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) +
            c.Lam * pairDIII c δ (1 - v ^ 2) (1 - v ^ 2 * u ^ 2)) := by
  dsimp only [pred2Direct2D] at hpred
  rcases Bool.and_eq_true_iff.mp hpred with ⟨hzPos, hePos⟩
  have h2 := eval2B_sound hc2.cpSound hu hv (hc2.dSound δ hd0 hd1) (hc2.sRho2 δ hd0 hd1)
    (bIsPos_ok hzPos) (bIsPos_ok hePos)
  have hzR := bIsPos_sound hzPos h2.1
  have heR := bIsPos_sound hePos h2.2
  rw [eval2R_eq_real hs hd0 hd1 hu0 hu1 hv0 hv1] at hzR heR
  exact pairIneqIII_case2_of_z2_e2 hs hd0 hd1 hu0 hu1 hv0 hv1 hzR heR

/-- Soundness of `pred2Direct3D` on `(u, v, d) ∈ [0, 1) × (0, 1) × [c.d0, c.d1]`. -/
theorem pred2Direct3D_sound {cp : CP} {c : CellIII}
    (hcp : CPSound cp c) (hs : CellSaneIII c)
    {bu bv bd : Ball48} {u v d : ℝ}
    (hd0 : c.d0 ≤ d) (hd1 : d ≤ c.d1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hu : bu.contains u) (hv : bv.contains v) (hd : bd.contains d)
    (hpred : pred2Direct3D cp bu bv bd = true) :
    0 < pairDIII c d (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) ∧
      4 * d * (1 - d) * c.mu * pairWIII c (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) ^ 2 <
        pairDIII c d (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) *
          (pairSIII c (1 - v ^ 2) (1 - v ^ 2 * u ^ 2) +
            c.Lam * pairDIII c d (1 - v ^ 2) (1 - v ^ 2 * u ^ 2)) := by
  dsimp only [pred2Direct3D] at hpred
  rcases Bool.and_eq_true_iff.mp hpred with ⟨hzPos, hePos⟩
  have heOk := bIsPos_ok hePos
  dsimp only [eval2B] at heOk
  have hsRho2_ok := (bMul_ok (bMul_ok (bMul_ok (bAdd_ok (bMul_ok (bSub_ok heOk).1).2).2).2).1).1
  have hsRho2_m := bMul_ok hsRho2_ok
  have hsRho2_s : (bMul (bMul b4 bd) (bSub b1 bd)).contains (4 * d * (1 - d)) :=
    bMul_sound (bMul_sound b4_contains hd hsRho2_m.1) (bSub_sound b1_contains hd hsRho2_m.2) hsRho2_ok
  have h2 := eval2B_sound hcp hu hv hd hsRho2_s (bIsPos_ok hzPos) (bIsPos_ok hePos)
  have hzR := bIsPos_sound hzPos h2.1
  have heR := bIsPos_sound hePos h2.2
  rw [eval2R_eq_real hs hd0 hd1 hu0 hu1 hv0 hv1] at hzR heR
  exact pairIneqIII_case2_of_z2_e2 hs hd0 hd1 hu0 hu1 hv0 hv1 hzR heR

end MflConj39RegimeIIIS1Case2
