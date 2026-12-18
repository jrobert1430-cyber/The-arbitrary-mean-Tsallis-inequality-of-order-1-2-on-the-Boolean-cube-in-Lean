/-
  Regime II (`0 < |ρ| < 1`) Continuous Soundness Core (`Conj39MidRhoSound`):
    (A) `bellmanK_diag_lower_bound`: elementary algebraic lower bound
        `bellmanK ρ u v ≥ (√u + √v)/2 + ((1 - ρ^2)/8) * (√v - √u)^2`
        on `0 ≤ ρ ≤ 1`, `0 ≤ u ≤ v ≤ 1` (and general `|ρ| ≤ 1`, `u, v ∈ [0, 1]`).
    (B) `diagSimpleDual_feasible` & `diagQuadDual_feasible` (+ `diagQuadDual_convex_feasible_of_endpoint`):
        parametric diagonal `DualVec7` feasibility on `[0, 1]^2` for all `δ ∈ (0, δ_max]`.
    (C) `evalUBasis_tangent`, `dualCertBox_4corner_ok` / `dualCertBox_4corner_sound`,
        and `dualCertMDBox_4corner_ok` / `dualCertMDBox_4corner_sound`:
        4-corner concavity box certification of `BellmanDualCert` via `concav512_strictConcaveOn_Icc`.
    (D) `bellmanK_concave_rho`, `dualInterp_feasible_of_endpoints`,
        `evalUBasis_midpoint_sub_avg_ge_of_deriv2`, analytic `m → 1` (`mToOneCollar_sound`)
        and `r → 1` (`rToOneCollar_sound`) diagonal collar theorems,
        `antiCornerFTC_ok` / `antiCornerFTC_sound`, and `smallCPDivC_collar_ok` / `smallCPDivC_collar_sound`.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39MidRhoBase
import Lib.Conj39MidRhoEval
import Lib.Conj39MidRhoU
import Lib.Conj39MidRhoDual
import Lib.Conj39MidRho1D

namespace MflConj39MidRhoSound

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D

/-! ### (A) Global Diagonal Lower Bound for `bellmanK` -/

section DiagLowerBound

private lemma sqrt_convex_comb_gap {p d u v : ℝ}
    (hp : 0 ≤ p) (hd : 0 ≤ d) (hpd : p + d = 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ((p * d) / 2) * (Real.sqrt v - Real.sqrt u) ^ 2 ≤
      Real.sqrt (p * u + d * v) - (p * Real.sqrt u + d * Real.sqrt v) := by
  set a := Real.sqrt u
  set b := Real.sqrt v
  set X := Real.sqrt (p * u + d * v)
  set L := p * a + d * b
  have ha0 : 0 ≤ a := Real.sqrt_nonneg u
  have hb0 : 0 ≤ b := Real.sqrt_nonneg v
  have ha1 : a ≤ 1 := Real.sqrt_le_one.mpr hu1
  have hb1 : b ≤ 1 := Real.sqrt_le_one.mpr hv1
  have ha2 : a ^ 2 = u := Real.sq_sqrt hu0
  have hb2 : b ^ 2 = v := Real.sq_sqrt hv0
  have hpu_nn : 0 ≤ p * u + d * v := by positivity
  have hpu_le1 : p * u + d * v ≤ 1 := by nlinarith
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hX1 : X ≤ 1 := Real.sqrt_le_one.mpr hpu_le1
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hL1 : L ≤ 1 := by dsimp [L]; nlinarith
  have hdiff_sq : X ^ 2 - L ^ 2 = p * d * (b - a) ^ 2 := by
    dsimp [X, L]
    rw [Real.sq_sqrt hpu_nn]
    rw [← ha2, ← hb2]
    have hp1 : 1 - p = d := by linarith
    have hd1 : 1 - d = p := by linarith
    calc p * a ^ 2 + d * b ^ 2 - (p * a + d * b) ^ 2
        = p * (1 - p) * a ^ 2 - 2 * (p * d) * a * b + d * (1 - d) * b ^ 2 := by ring
      _ = p * d * a ^ 2 - 2 * (p * d) * a * b + d * p * b ^ 2 := by rw [hp1, hd1]
      _ = p * d * (b - a) ^ 2 := by ring
  have hL_le_X : L ≤ X := by
    have hsq : L ^ 2 ≤ X ^ 2 := by
      have hpd_nn : 0 ≤ p * d * (b - a) ^ 2 := by positivity
      linarith
    have hsq' := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hL0, Real.sqrt_sq hX0] at hsq'
    exact hsq'
  have hXL_nn : 0 ≤ X - L := sub_nonneg.mpr hL_le_X
  have hXL_sum : X + L ≤ 2 := by linarith
  have hmul : (X - L) * (X + L) ≤ (X - L) * 2 :=
    mul_le_mul_of_nonneg_left hXL_sum hXL_nn
  have hsq_fac : (X - L) * (X + L) = X ^ 2 - L ^ 2 := by ring
  linarith

/-- General diagonal lower bound for `bellmanK` across `|ρ| ≤ 1` and `u, v ∈ [0, 1]`. -/
theorem bellmanK_diag_lower_bound_general {ρ u v : ℝ}
    (hρ : |ρ| ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (Real.sqrt u + Real.sqrt v) / 2 + ((1 - ρ ^ 2) / 8) * (Real.sqrt v - Real.sqrt u) ^ 2 ≤
      bellmanK ρ u v := by
  have hρb := abs_le.mp hρ
  set p := (1 + ρ) / 2
  set d := (1 - ρ) / 2
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hpd : p + d = 1 := by dsimp [p, d]; ring
  have hdp : d + p = 1 := by dsimp [p, d]; ring
  have h1 := sqrt_convex_comb_gap hp hd hpd hu0 hu1 hv0 hv1
  have h2 := sqrt_convex_comb_gap hd hp hdp hu0 hu1 hv0 hv1
  have hpd_val : p * d = (1 - ρ ^ 2) / 4 := by dsimp [p, d]; ring
  have hdp_val : d * p = (1 - ρ ^ 2) / 4 := by dsimp [p, d]; ring
  rw [hpd_val] at h1
  rw [hdp_val] at h2
  rw [show (1 - ρ ^ 2) / 4 / 2 = (1 - ρ ^ 2) / 8 by ring] at h1 h2
  have hsum : (p * Real.sqrt u + d * Real.sqrt v) + (d * Real.sqrt u + p * Real.sqrt v) =
      Real.sqrt u + Real.sqrt v := by
    dsimp [p, d]; ring
  unfold bellmanK
  change _ ≤ (Real.sqrt (p * u + d * v) + Real.sqrt (d * u + p * v)) / 2
  linarith

/-- **(A) Global Diagonal Lower Bound**:
    For all `0 ≤ ρ ≤ 1` and `0 ≤ u ≤ v ≤ 1`,
    `bellmanK ρ u v ≥ (√u + √v)/2 + ((1 - ρ^2)/8) * (√v - √u)^2`. -/
theorem bellmanK_diag_lower_bound {ρ u v : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    (Real.sqrt u + Real.sqrt v) / 2 + ((1 - ρ ^ 2) / 8) * (Real.sqrt v - Real.sqrt u) ^ 2 ≤
      bellmanK ρ u v :=
  bellmanK_diag_lower_bound_general (abs_le.mpr ⟨by linarith, hρ1⟩)
    hu0 (le_trans huv hv1) (le_trans hu0 huv) hv1

end DiagLowerBound

/-! ### (B) Parametric Diagonal `DualVec7` Feasibility -/

section DiagDualFeasibility

/-- Real-valued 7-parameter Bellman dual vector (supporting continuous `δ` and `ρ`). -/
structure DualVec7R where
  b : ℝ
  a0 : ℝ
  a1 : ℝ
  e0A : ℝ
  e0B : ℝ
  e1A : ℝ
  e1B : ℝ

/-- Coercion from rational `DualVec7` to real `DualVec7R`. -/
def _root_.MflConj39MidRhoDual.DualVec7.toR (dv : DualVec7) : DualVec7R :=
  { b := dv.b, a0 := dv.a0, a1 := dv.a1,
    e0A := dv.e0A, e0B := dv.e0B, e1A := dv.e1A, e1B := dv.e1B }

/-- Real dual lower-bounding function `L(u, v)` for `DualVec7R`. -/
noncomputable def dualEvalR (dv : DualVec7R) (u v : ℝ) : ℝ :=
  dv.b + dv.a0 * u + dv.a1 * v +
    dv.e0A * (Real.sqrt u - u) + dv.e0B * (Real.sqrt (1 - u) - (1 - u)) +
    dv.e1A * (Real.sqrt v - v) + dv.e1B * (Real.sqrt (1 - v) - (1 - v))

/-- Real dual objective RHS at `(c₀, c₁)` for `DualVec7R`. -/
noncomputable def dualObjR (U : ℝ → ℝ) (dv : DualVec7R) (c₀ c₁ : ℝ) : ℝ :=
  dv.b + dv.a0 * c₀ + dv.a1 * c₁ +
    dv.e0A * (U c₀ - c₀) + dv.e0B * (U (1 - c₀) - (1 - c₀)) +
    dv.e1A * (U c₁ - c₁) + dv.e1B * (U (1 - c₁) - (1 - c₁))

lemma dualEvalR_toR (dv : DualVec7) (u v : ℝ) :
    dualEvalR dv.toR u v = dualEval dv u v := rfl

lemma dualObjR_toR (U : ℝ → ℝ) (dv : DualVec7) (c₀ c₁ : ℝ) :
    dualObjR U dv.toR c₀ c₁ = dualObj U dv c₀ c₁ := rfl

/-- Vector addition on `DualVec7R`. -/
def DualVec7R.add (x y : DualVec7R) : DualVec7R :=
  { b := x.b + y.b, a0 := x.a0 + y.a0, a1 := x.a1 + y.a1,
    e0A := x.e0A + y.e0A, e0B := x.e0B + y.e0B, e1A := x.e1A + y.e1A, e1B := x.e1B + y.e1B }

/-- Scalar multiplication on `DualVec7R`. -/
def DualVec7R.smul (c : ℝ) (x : DualVec7R) : DualVec7R :=
  { b := c * x.b, a0 := c * x.a0, a1 := c * x.a1,
    e0A := c * x.e0A, e0B := c * x.e0B, e1A := c * x.e1A, e1B := c * x.e1B }

lemma dualEvalR_add (x y : DualVec7R) (u v : ℝ) :
    dualEvalR (x.add y) u v = dualEvalR x u v + dualEvalR y u v := by
  unfold dualEvalR DualVec7R.add; ring

lemma dualEvalR_smul (c : ℝ) (x : DualVec7R) (u v : ℝ) :
    dualEvalR (x.smul c) u v = c * dualEvalR x u v := by
  unfold dualEvalR DualVec7R.smul; ring

lemma dualObjR_add (U : ℝ → ℝ) (x y : DualVec7R) (c₀ c₁ : ℝ) :
    dualObjR U (x.add y) c₀ c₁ = dualObjR U x c₀ c₁ + dualObjR U y c₀ c₁ := by
  unfold dualObjR DualVec7R.add; ring

lemma dualObjR_smul (U : ℝ → ℝ) (c : ℝ) (x : DualVec7R) (c₀ c₁ : ℝ) :
    dualObjR U (x.smul c) c₀ c₁ = c * dualObjR U x c₀ c₁ := by
  unfold dualObjR DualVec7R.smul; ring

/-- Build a `BellmanDualCert` from a `DualVec7R`. -/
lemma bellmanDualCert_of_dualVec7R {U : ℝ → ℝ} {ρ c₀ c₁ : ℝ} {strict : Bool}
    (dv : DualVec7R)
    (he0A : 0 ≤ dv.e0A) (he0B : 0 ≤ dv.e0B) (he1A : 0 ≤ dv.e1A) (he1B : 0 ≤ dv.e1B)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEvalR dv u v ≤ bellmanK ρ u v)
    (hobj : if strict then U ((c₀ + c₁) / 2) < dualObjR U dv c₀ c₁
            else U ((c₀ + c₁) / 2) ≤ dualObjR U dv c₀ c₁) :
    BellmanDualCert U ρ c₀ c₁ strict :=
  ⟨dv.b, dv.a0, dv.a1, dv.e0A, dv.e0B, dv.e1A, dv.e1B,
    he0A, he0B, he1A, he1B, hfeas, hobj⟩

/-- Canonical diagonal base dual vector `dv₀ = (0, 1/2, 1/2, 1/2, 0, 1/2, 0)`. -/
noncomputable def diagBaseDual : DualVec7R :=
  { b := 0, a0 := 1 / 2, a1 := 1 / 2, e0A := 1 / 2, e0B := 0, e1A := 1 / 2, e1B := 0 }

lemma dualEvalR_diagBase (u v : ℝ) :
    dualEvalR diagBaseDual u v = (Real.sqrt u + Real.sqrt v) / 2 := by
  unfold dualEvalR diagBaseDual; ring

lemma dualObjR_diagBase (U : ℝ → ℝ) (c₀ c₁ : ℝ) :
    dualObjR U diagBaseDual c₀ c₁ = (U c₀ + U c₁) / 2 := by
  unfold dualObjR diagBaseDual; ring

/-- Core algebraic feasibility of the closed-form diagonal dual family via `sq_nonneg`. -/
lemma diagSimpleDual_general_feasible {ρ s a₀ a₁ u v : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1)
    (ha0 : a₀ ≤ 1 / 2 - 2 * ((1 - ρ ^ 2) / 8) * s)
    (ha1 : a₁ ≤ 1 / 2 + 2 * ((1 - ρ ^ 2) / 8) * s) :
    let K := (1 - ρ ^ 2) / 8
    let dv : DualVec7R :=
      { b := -K * s ^ 2, a0 := a₀, a1 := a₁,
        e0A := 1 / 2 - 2 * K * s, e0B := 0,
        e1A := 1 / 2 + 2 * K * s, e1B := 0 }
    dualEvalR dv u v ≤ bellmanK ρ u v := by
  intro K dv
  have hK : 0 ≤ K := by dsimp [K]; nlinarith
  have hlb := bellmanK_diag_lower_bound hρ0 hρ1 hu0 huv hv1
  have hsq : 0 ≤ K * ((Real.sqrt v - Real.sqrt u) - s) ^ 2 := mul_nonneg hK (sq_nonneg _)
  have hv0 : 0 ≤ v := le_trans hu0 huv
  have hau : 0 ≤ (1 / 2 - 2 * K * s - a₀) * u := mul_nonneg (by dsimp [K]; linarith) hu0
  have hav : 0 ≤ (1 / 2 + 2 * K * s - a₁) * v := mul_nonneg (by dsimp [K]; linarith) hv0
  have hid : dualEvalR dv u v =
      (Real.sqrt u + Real.sqrt v) / 2 + K * (Real.sqrt v - Real.sqrt u) ^ 2 -
        K * ((Real.sqrt v - Real.sqrt u) - s) ^ 2 -
        (1 / 2 - 2 * K * s - a₀) * u - (1 / 2 + 2 * K * s - a₁) * v := by
    unfold dualEvalR; dsimp [dv]; ring
  dsimp [K] at hsq hau hav hid
  linarith

/-- **(B1) Zero-LP Closed-Form Diagonal Dual Feasibility (zero-`a` form)**:
    `dv(s) = (-K_ρ s^2, 0, 0, 1/2 - 2 K_ρ s, 0, 1/2 + 2 K_ρ s, 0)` is feasible for `bellmanK ρ`
    whenever `0 ≤ 1/2 - 2 K_ρ s` and `0 ≤ 1/2 + 2 K_ρ s`. -/
theorem diagSimpleDual_zeroA_feasible {ρ s u v : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (he0 : 0 ≤ 1 / 2 - 2 * ((1 - ρ ^ 2) / 8) * s)
    (he1 : 0 ≤ 1 / 2 + 2 * ((1 - ρ ^ 2) / 8) * s)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    let K := (1 - ρ ^ 2) / 8
    let dv : DualVec7R :=
      { b := -K * s ^ 2, a0 := 0, a1 := 0,
        e0A := 1 / 2 - 2 * K * s, e0B := 0,
        e1A := 1 / 2 + 2 * K * s, e1B := 0 }
    dualEvalR dv u v ≤ bellmanK ρ u v :=
  diagSimpleDual_general_feasible hρ0 hρ1 hu0 huv hv1 he0 he1

/-- **(B1') Tight Closed-Form Diagonal Dual Vector & Feasibility**:
    `dv(s) = (-K_ρ s^2, 1/2 - 2 K_ρ s, 1/2 + 2 K_ρ s, 1/2 - 2 K_ρ s, 0, 1/2 + 2 K_ρ s, 0)`
    is feasible for `bellmanK ρ` and satisfies
    `dualObjR U dv c₀ c₁ = (U c₀ + U c₁)/2 + 2 K_ρ s (U c₁ - U c₀) - K_ρ s^2`. -/
noncomputable def diagSimpleDual (ρ s : ℝ) : DualVec7R :=
  let K := (1 - ρ ^ 2) / 8
  { b := -K * s ^ 2,
    a0 := 1 / 2 - 2 * K * s, a1 := 1 / 2 + 2 * K * s,
    e0A := 1 / 2 - 2 * K * s, e0B := 0,
    e1A := 1 / 2 + 2 * K * s, e1B := 0 }

lemma dualObjR_diagSimpleDual (U : ℝ → ℝ) (ρ s c₀ c₁ : ℝ) :
    dualObjR U (diagSimpleDual ρ s) c₀ c₁ =
      (U c₀ + U c₁) / 2 + 2 * ((1 - ρ ^ 2) / 8) * s * (U c₁ - U c₀) -
        ((1 - ρ ^ 2) / 8) * s ^ 2 := by
  unfold dualObjR diagSimpleDual; ring

theorem diagSimpleDual_feasible {ρ s u v : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    dualEvalR (diagSimpleDual ρ s) u v ≤ bellmanK ρ u v :=
  diagSimpleDual_general_feasible hρ0 hρ1 hu0 huv hv1 le_rfl le_rfl

/-- Quadratic-in-`δ` parametric dual family `dv₀ + δ • dv₁ + δ² • dv₂`. -/
def diagQuadDual (dv₀ dv₁ dv₂ : DualVec7R) (δ : ℝ) : DualVec7R :=
  (dv₀.add (dv₁.smul δ)).add (dv₂.smul (δ ^ 2))

/-- **(B2) Parametric Quadratic Diagonal `DualVec7` Feasibility (Completing-the-Square)**:
    If `dv₀` matches `(√u + √v)/2` (e.g. `diagBaseDual`), `dualEvalR dv₁ u v ≤ α * (√v - √u)`,
    `dualEvalR dv₂ u v ≤ -C₂` on `0 ≤ u ≤ v ≤ 1`, and `α^2 ≤ 4 * ((1 - ρ^2)/8) * C₂`,
    then `dv(δ) = dv₀ + δ • dv₁ + δ² • dv₂` is feasible for `bellmanK ρ` for ALL `δ ∈ (0, δ_max]`. -/
theorem diagQuadDual_feasible {ρ α C₂ δMax : ℝ}
    (dv₀ dv₁ dv₂ : DualVec7R)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hdv0 : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      dualEvalR dv₀ u v ≤ (Real.sqrt u + Real.sqrt v) / 2)
    (hdv1 : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      dualEvalR dv₁ u v ≤ α * (Real.sqrt v - Real.sqrt u))
    (hdv2 : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      dualEvalR dv₂ u v ≤ -C₂)
    (hdisc : α ^ 2 ≤ 4 * ((1 - ρ ^ 2) / 8) * C₂)
    (hC2 : 0 ≤ C₂)
    {δ : ℝ} (hδ0 : 0 < δ) (_hδMax : δ ≤ δMax)
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    dualEvalR (diagQuadDual dv₀ dv₁ dv₂ δ) u v ≤ bellmanK ρ u v := by
  set K := (1 - ρ ^ 2) / 8
  have hK : 0 ≤ K := by dsimp [K]; nlinarith
  have hlb := bellmanK_diag_lower_bound hρ0 hρ1 hu0 huv hv1
  have h0 := hdv0 u v hu0 huv hv1
  have h1 := hdv1 u v hu0 huv hv1
  have h2 := hdv2 u v hu0 huv hv1
  have heval : dualEvalR (diagQuadDual dv₀ dv₁ dv₂ δ) u v =
      dualEvalR dv₀ u v + δ * dualEvalR dv₁ u v + δ ^ 2 * dualEvalR dv₂ u v := by
    unfold diagQuadDual
    rw [dualEvalR_add, dualEvalR_add, dualEvalR_smul, dualEvalR_smul]
  rw [heval]
  have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hlin_ub : δ * dualEvalR dv₁ u v + δ ^ 2 * dualEvalR dv₂ u v ≤
      δ * (α * (Real.sqrt v - Real.sqrt u)) + δ ^ 2 * (-C₂) := by
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hδ0.le) (mul_le_mul_of_nonneg_left h2 hδ2)
  have hquad_nn : 0 ≤ K * (Real.sqrt v - Real.sqrt u) ^ 2 -
      (δ * (α * (Real.sqrt v - Real.sqrt u)) + δ ^ 2 * (-C₂)) := by
    rcases eq_or_lt_of_le hK with hK0 | hKpos
    · have hK0' : K = 0 := hK0.symm
      rw [hK0'] at hdisc ⊢
      have hα0 : α = 0 := by
        have hsq : α ^ 2 ≤ 0 := by linarith
        nlinarith [sq_nonneg α]
      rw [hα0]
      have : 0 ≤ δ ^ 2 * C₂ := mul_nonneg hδ2 hC2
      linarith
    · have hid : 4 * K * (K * (Real.sqrt v - Real.sqrt u) ^ 2 -
          (δ * (α * (Real.sqrt v - Real.sqrt u)) + δ ^ 2 * (-C₂))) =
          (2 * K * (Real.sqrt v - Real.sqrt u) - δ * α) ^ 2 +
            δ ^ 2 * (4 * K * C₂ - α ^ 2) := by ring
      have hrhs : 0 ≤ (2 * K * (Real.sqrt v - Real.sqrt u) - δ * α) ^ 2 +
          δ ^ 2 * (4 * K * C₂ - α ^ 2) :=
        add_nonneg (sq_nonneg _) (mul_nonneg hδ2 (sub_nonneg.mpr hdisc))
      nlinarith
  dsimp [K] at hquad_nn
  linarith

/-- **(B3) Endpoint-Convex Quadratic Diagonal Feasibility (bridge to `dualFeasPred2D`)**:
    When `dualEvalR dv₂ u v ≥ 0` on `[0, 1]^2` (so `δ ↦ dualEvalR (diagQuadDual dv₀ dv₁ dv₂ δ) u v`
    is convex in `δ`) and `diagQuadDual dv₀ dv₁ dv₂ δMax` is feasible for `bellmanK ρ`
    (e.g. certified by `dualVec7_feasible_of_tree`), then `diagQuadDual dv₀ dv₁ dv₂ δ`
    is feasible for ALL `δ ∈ (0, δMax]`. -/
theorem diagQuadDual_convex_feasible_of_endpoint {ρ δMax : ℝ}
    (dv₀ dv₁ dv₂ : DualVec7R)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hdv0 : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      dualEvalR dv₀ u v ≤ (Real.sqrt u + Real.sqrt v) / 2)
    (hdv2_nn : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → 0 ≤ dualEvalR dv₂ u v)
    (hδMax_pos : 0 < δMax)
    (hend : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      dualEvalR (diagQuadDual dv₀ dv₁ dv₂ δMax) u v ≤ bellmanK ρ u v)
    {δ : ℝ} (hδ0 : 0 < δ) (hδMax : δ ≤ δMax)
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    dualEvalR (diagQuadDual dv₀ dv₁ dv₂ δ) u v ≤ bellmanK ρ u v := by
  set t := δ / δMax
  have ht0 : 0 ≤ t := div_nonneg hδ0.le hδMax_pos.le
  have ht1 : t ≤ 1 := (div_le_one hδMax_pos).mpr hδMax
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hK_diag : dualEvalR dv₀ u v ≤ bellmanK ρ u v := by
    have hlb := bellmanK_diag_lower_bound hρ0 hρ1 hu0 huv hv1
    have hK_nn : 0 ≤ ((1 - ρ ^ 2) / 8) * (Real.sqrt v - Real.sqrt u) ^ 2 := by
      have : 0 ≤ (1 - ρ ^ 2) / 8 := by nlinarith
      exact mul_nonneg this (sq_nonneg _)
    linarith [hdv0 u v hu0 huv hv1]
  have h0 : dualEvalR (diagQuadDual dv₀ dv₁ dv₂ δ) u v =
      dualEvalR dv₀ u v + δ * dualEvalR dv₁ u v + δ ^ 2 * dualEvalR dv₂ u v := by
    unfold diagQuadDual
    rw [dualEvalR_add, dualEvalR_add, dualEvalR_smul, dualEvalR_smul]
  have hEnd : dualEvalR dv₀ u v + δMax * dualEvalR dv₁ u v + δMax ^ 2 * dualEvalR dv₂ u v ≤
      bellmanK ρ u v := by
    have := hend u v hu0 huv hv1
    unfold diagQuadDual at this
    rw [dualEvalR_add, dualEvalR_add, dualEvalR_smul, dualEvalR_smul] at this
    exact this
  have hδ_eq : δ = t * δMax := by dsimp [t]; field_simp [hδMax_pos.ne']
  have hδ2_le : δ ^ 2 ≤ t * δMax ^ 2 := by
    rw [hδ_eq, mul_pow]
    have ht_sq : t ^ 2 ≤ t := by nlinarith
    exact mul_le_mul_of_nonneg_right ht_sq (sq_nonneg δMax)
  have h2_nn := hdv2_nn u v hu0 huv hv1
  have hstep : dualEvalR (diagQuadDual dv₀ dv₁ dv₂ δ) u v ≤
      (1 - t) * dualEvalR dv₀ u v +
        t * (dualEvalR dv₀ u v + δMax * dualEvalR dv₁ u v + δMax ^ 2 * dualEvalR dv₂ u v) := by
    rw [h0]
    have h1 : δ * dualEvalR dv₁ u v = t * (δMax * dualEvalR dv₁ u v) := by
      rw [hδ_eq]; ring
    have hm : δ ^ 2 * dualEvalR dv₂ u v ≤ t * (δMax ^ 2 * dualEvalR dv₂ u v) := by
      calc δ ^ 2 * dualEvalR dv₂ u v ≤ (t * δMax ^ 2) * dualEvalR dv₂ u v :=
            mul_le_mul_of_nonneg_right hδ2_le h2_nn
        _ = t * (δMax ^ 2 * dualEvalR dv₂ u v) := by ring
    linarith
  calc dualEvalR (diagQuadDual dv₀ dv₁ dv₂ δ) u v
      ≤ (1 - t) * dualEvalR dv₀ u v +
          t * (dualEvalR dv₀ u v + δMax * dualEvalR dv₁ u v + δMax ^ 2 * dualEvalR dv₂ u v) := hstep
    _ ≤ (1 - t) * bellmanK ρ u v + t * bellmanK ρ u v :=
        add_le_add (mul_le_mul_of_nonneg_left hK_diag h1t) (mul_le_mul_of_nonneg_left hEnd ht0)
    _ = bellmanK ρ u v := by ring

end DiagDualFeasibility

/-! ### (C) 4-Corner Concavity Box Certification -/

section FourCornerBox

/-- Tangent upper bound for `evalUBasis B ρ` on `[0, 1]` from `concav512_ok`:
    for `m₀ ∈ (0, 1)` and `m ∈ [0, 1]`,
    `evalUBasis B ρ m ≤ evalUBasis B ρ m₀ + evalU' ... m₀ * (m - m₀)`. -/
theorem evalUBasis_tangent
    (B : MidRhoBasis) (rBox : RatInterval)
    (hok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    {ρ m₀ m : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hm₀_pos : 0 < m₀) (hm₀_lt1 : m₀ < 1) (hm_0 : 0 ≤ m) (hm_1 : m ≤ 1) :
    evalUBasis B ρ m ≤
      evalUBasis B ρ m₀ + evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m₀ * (m - m₀) := by
  have hcont : ContinuousOn (evalUBasis B ρ) (Set.Icc 0 1) := by
    apply continuousOn_evalU
    intro q hqm
    unfold MidRhoBasis.powersQ at hqm
    rw [List.mem_map] at hqm
    rcases hqm with ⟨p, hp, rfl⟩
    rw [dyadicToRat_cast]
    unfold dyadicToReal
    exact div_pos (by exact_mod_cast hq p hp) (by positivity)
  rcases lt_trichotomy m m₀ with hlt | rfl | hgt
  · have hsub : Set.Icc m m₀ ⊆ Set.Icc 0 1 := fun y hy => ⟨le_trans hm_0 hy.1, le_trans hy.2 hm₀_lt1.le⟩
    have hderiv1 : ∀ y ∈ Set.Ioo m m₀,
        HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) y) y := fun y hy =>
      hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_of_le_of_lt hm_0 hy.1)
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
        hlt (hcont.mono hsub) hderiv1
    have hξ_pos : 0 < ξ := lt_of_le_of_lt hm_0 hξ.1
    have hcont2 : ContinuousOn (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) (Set.Icc ξ m₀) := fun y hy =>
      (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_of_lt_of_le hξ_pos hy.1)).continuousAt.continuousWithinAt
    have hderiv2 : ∀ y ∈ Set.Ioo ξ m₀,
        HasDerivAt (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
          (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) y) y := fun y hy =>
      hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hξ_pos hy.1)
    obtain ⟨η, hη, hslope2⟩ :=
      exists_hasDerivAt_eq_slope (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
        (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) hξ.2 hcont2 hderiv2
    have hη_neg : evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) η < 0 :=
      concav512_deriv2_neg B rBox hok hband hρ_mem hρ_abs
        (lt_trans hξ_pos hη.1) (lt_trans hη.2 hm₀_lt1)
    have hden2 : 0 < m₀ - ξ := sub_pos.mpr hξ.2
    have hU'_le : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m₀ ≤
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ := by
      have heq : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m₀ -
          evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ =
          evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) η * (m₀ - ξ) := by
        rw [hslope2, div_mul_cancel₀ _ hden2.ne']
      nlinarith
    have hden1 : 0 < m₀ - m := sub_pos.mpr hlt
    have heq1 : evalUBasis B ρ m₀ - evalUBasis B ρ m =
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ * (m₀ - m) := by
      rw [hslope, div_mul_cancel₀ _ hden1.ne']
    nlinarith
  · linarith
  · have hsub : Set.Icc m₀ m ⊆ Set.Icc 0 1 := fun y hy => ⟨le_trans hm₀_pos.le hy.1, le_trans hy.2 hm_1⟩
    have hderiv1 : ∀ y ∈ Set.Ioo m₀ m,
        HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) y) y := fun y hy =>
      hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hm₀_pos hy.1)
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
        hgt (hcont.mono hsub) hderiv1
    have hξ_lt1 : ξ < 1 := lt_of_lt_of_le hξ.2 hm_1
    have hcont2 : ContinuousOn (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) (Set.Icc m₀ ξ) := fun y hy =>
      (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_of_lt_of_le hm₀_pos hy.1)).continuousAt.continuousWithinAt
    have hderiv2 : ∀ y ∈ Set.Ioo m₀ ξ,
        HasDerivAt (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
          (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) y) y := fun y hy =>
      hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hm₀_pos hy.1)
    obtain ⟨η, hη, hslope2⟩ :=
      exists_hasDerivAt_eq_slope (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
        (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) hξ.1 hcont2 hderiv2
    have hη_neg : evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) η < 0 :=
      concav512_deriv2_neg B rBox hok hband hρ_mem hρ_abs
        (lt_trans hm₀_pos hη.1) (lt_trans hη.2 hξ_lt1)
    have hden2 : 0 < ξ - m₀ := sub_pos.mpr hξ.1
    have hU'_le : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ ≤
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m₀ := by
      have heq : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ -
          evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m₀ =
          evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) η * (ξ - m₀) := by
        rw [hslope2, div_mul_cancel₀ _ hden2.ne']
      nlinarith
    have hden1 : 0 < m - m₀ := sub_pos.mpr hgt
    have heq1 : evalUBasis B ρ m - evalUBasis B ρ m₀ =
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ * (m - m₀) := by
      rw [hslope, div_mul_cancel₀ _ hden1.ne']
    nlinarith

/-- Tangent-relaxed dual margin `G(c₀, c₁)` around midpoint `m₀`:
    `G(c₀, c₁) ≤ dualObjR U dv c₀ c₁ - U ((c₀ + c₁)/2)` whenever `U(m) ≤ U(m₀) + U'(m₀)(m - m₀)`,
    and `G` is concave in `(c₀, c₁)` (and in `(m, d)`) whenever `U` is concave on `[0, 1]`. -/
noncomputable def tangentRelaxedMargin (U : ℝ → ℝ) (dv : DualVec7R) (m₀ u0 u0' c₀ c₁ : ℝ) : ℝ :=
  dualObjR U dv c₀ c₁ - (u0 + u0' * ((c₀ + c₁) / 2 - m₀))

private lemma tangentRelaxedMargin_ge_four_corners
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
  have hlin_id : ∀ A B C D : ℝ,
      (1 - t0) * (1 - t1) * A + (1 - t0) * t1 * B + t0 * (1 - t1) * C + t0 * t1 * D =
      (1 - t0) * ((1 - t1) * A + t1 * B) + t0 * ((1 - t1) * C + t1 * D) := fun _ _ _ _ => by ring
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

private lemma bEvalU_point_sound (B : MidRhoBasis) {bTh : List Ball48} {bt2 : Ball48}
    {ρ : ℝ} (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    {q : ℚ} (hq0 : 0 ≤ (q : ℝ))
    (hok : (bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ q)).ok = true) :
    (bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ q)).contains (evalUBasis B ρ (q : ℝ)) := by
  have hb_ok : (bOfRatQ q).ok = true := by
    unfold bEvalUOfT2 at hok
    exact (bAdd_ok_imp (bAdd_ok_imp hok).1).1
  exact bEvalUOfT2_sound B.powers B.mMax hTh ht2 (bOfRatQ_sound hb_ok) hq0 hok

private lemma bEvalU'_point_sound (B : MidRhoBasis) {bTh : List Ball48} {bt2 : Ball48}
    {ρ : ℝ} (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    {q : ℚ} (hq0 : 0 ≤ (q : ℝ))
    (hok : (bEvalU'OfT2 B.powers B.mMax bTh bt2 (bOfRatQ q)).ok = true) :
    (bEvalU'OfT2 B.powers B.mMax bTh bt2 (bOfRatQ q)).contains
      (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (q : ℝ)) := by
  have hb_ok : (bOfRatQ q).ok = true := by
    unfold bEvalU'OfT2 at hok
    exact (bMul_ok_imp (bSub_ok_imp (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp hok).1).2).2).2).2
  exact bEvalU'OfT2_sound B.powers B.mMax hTh ht2 (bOfRatQ_sound hb_ok) hq0 hok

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

/-- Single-point `Ball48` check for `tangentRelaxedMargin` at `(c₀, c₁) : ℚ × ℚ`. -/
def dualCornerMargin_b (B : MidRhoBasis) (bTh : List Ball48) (bt2 bu0 bu0' : Ball48)
    (m0 : ℚ) (dv : DualVec7) (c0 c1 : ℚ) : Ball48 :=
  let bc0 := bOfRatQ c0
  let bc1 := bOfRatQ c1
  let b1mc0 := bOfRatQ (1 - c0)
  let b1mc1 := bOfRatQ (1 - c1)
  let bu0A := bEvalUOfT2 B.powers B.mMax bTh bt2 bc0
  let bu0B := bEvalUOfT2 B.powers B.mMax bTh bt2 b1mc0
  let bu1A := bEvalUOfT2 B.powers B.mMax bTh bt2 bc1
  let bu1B := bEvalUOfT2 B.powers B.mMax bTh bt2 b1mc1
  let lin := bAdd (bOfRatQ dv.b) (bAdd (bMul (bOfRatQ dv.a0) bc0) (bMul (bOfRatQ dv.a1) bc1))
  let e0 := bAdd (bMul (bOfRatQ dv.e0A) (bSub bu0A bc0)) (bMul (bOfRatQ dv.e0B) (bSub bu0B b1mc0))
  let e1 := bAdd (bMul (bOfRatQ dv.e1A) (bSub bu1A bc1)) (bMul (bOfRatQ dv.e1B) (bSub bu1B b1mc1))
  let rhs := bAdd lin (bAdd e0 e1)
  let mQ := (c0 + c1) / 2
  let lhsTan := bAdd bu0 (bMul bu0' (bOfRatQ (mQ - m0)))
  bSub rhs lhsTan

private lemma dualCornerMargin_b_sound (B : MidRhoBasis) {bTh : List Ball48} {bt2 bu0 bu0' : Ball48}
    {ρ m0 u0 u0' : ℝ} {m0Q c0 c1 : ℚ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hbu0 : bu0.contains u0) (hbu0' : bu0'.contains u0')
    (hm0_eq : (m0Q : ℝ) = m0)
    (hc0_0 : 0 ≤ (c0 : ℝ)) (hc0_1 : (c0 : ℝ) ≤ 1)
    (hc1_0 : 0 ≤ (c1 : ℝ)) (hc1_1 : (c1 : ℝ) ≤ 1)
    (dv : DualVec7)
    (hok : (dualCornerMargin_b B bTh bt2 bu0 bu0' m0Q dv c0 c1).ok = true) :
    (dualCornerMargin_b B bTh bt2 bu0 bu0' m0Q dv c0 c1).contains
      (tangentRelaxedMargin (evalUBasis B ρ) dv.toR m0 u0 u0' c0 c1) := by
  unfold dualCornerMargin_b at hok ⊢
  dsimp only at hok ⊢
  have hs := bSub_ok_imp hok
  have hrhs := bAdd_ok_imp hs.1
  have hlin := bAdd_ok_imp hrhs.1
  have ha := bAdd_ok_imp hlin.2
  have hm_a0 := bMul_ok_imp ha.1
  have hm_a1 := bMul_ok_imp ha.2
  have he01 := bAdd_ok_imp hrhs.2
  have he0 := bAdd_ok_imp he01.1
  have he1 := bAdd_ok_imp he01.2
  have hm_e0A := bMul_ok_imp he0.1
  have hm_e0B := bMul_ok_imp he0.2
  have hm_e1A := bMul_ok_imp he1.1
  have hm_e1B := bMul_ok_imp he1.2
  have hs_e0A := bSub_ok_imp hm_e0A.2
  have hs_e0B := bSub_ok_imp hm_e0B.2
  have hs_e1A := bSub_ok_imp hm_e1A.2
  have hs_e1B := bSub_ok_imp hm_e1B.2
  have htan := bAdd_ok_imp hs.2
  have hm_tan := bMul_ok_imp htan.2
  have hc0_c := bOfRatQ_sound hm_a0.2
  have hc1_c := bOfRatQ_sound hm_a1.2
  have h1c0_c : (bOfRatQ (1 - c0)).contains (1 - (c0 : ℝ)) := by
    simpa using bOfRatQ_sound hs_e0B.2
  have h1c1_c : (bOfRatQ (1 - c1)).contains (1 - (c1 : ℝ)) := by
    simpa using bOfRatQ_sound hs_e1B.2
  have hu0A := bEvalU_point_sound B hTh ht2 hc0_0 hs_e0A.1
  have hu0B : (bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ (1 - c0))).contains
      (evalUBasis B ρ (1 - (c0 : ℝ))) := by
    simpa using bEvalU_point_sound B hTh ht2 (by push_cast; linarith) hs_e0B.1
  have hu1A := bEvalU_point_sound B hTh ht2 hc1_0 hs_e1A.1
  have hu1B : (bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ (1 - c1))).contains
      (evalUBasis B ρ (1 - (c1 : ℝ))) := by
    simpa using bEvalU_point_sound B hTh ht2 (by push_cast; linarith) hs_e1B.1
  have hlin_c := bAdd_sound (bOfRatQ_sound hlin.1)
    (bAdd_sound (bMul_sound (bOfRatQ_sound hm_a0.1) hc0_c ha.1)
      (bMul_sound (bOfRatQ_sound hm_a1.1) hc1_c ha.2) hlin.2) hrhs.1
  have he0_c := bAdd_sound
    (bMul_sound (bOfRatQ_sound hm_e0A.1) (bSub_sound hu0A hc0_c hm_e0A.2) he0.1)
    (bMul_sound (bOfRatQ_sound hm_e0B.1) (bSub_sound hu0B h1c0_c hm_e0B.2) he0.2) he01.1
  have he1_c := bAdd_sound
    (bMul_sound (bOfRatQ_sound hm_e1A.1) (bSub_sound hu1A hc1_c hm_e1A.2) he1.1)
    (bMul_sound (bOfRatQ_sound hm_e1B.1) (bSub_sound hu1B h1c1_c hm_e1B.2) he1.2) he01.2
  have hrhs_c := bAdd_sound hlin_c (bAdd_sound he0_c he1_c hrhs.2) hs.1
  have hmDiff_c : (bOfRatQ ((c0 + c1) / 2 - m0Q)).contains (((c0 : ℝ) + (c1 : ℝ)) / 2 - m0) := by
    have h := bOfRatQ_sound hm_tan.2
    push_cast at h
    rwa [hm0_eq] at h
  have htan_c := bAdd_sound hbu0 (bMul_sound hbu0' hmDiff_c htan.2) hs.2
  have hsub_c := bSub_sound hrhs_c htan_c hok
  unfold tangentRelaxedMargin dualObjR DualVec7.toR
  convert hsub_c using 1
  ring

def dualCornerCheck (B : MidRhoBasis) (bTh : List Ball48) (bt2 bu0 bu0' : Ball48)
    (m0 : ℚ) (dv : DualVec7) (strict : Bool) (c0 c1 : ℚ) : Bool :=
  let m := dualCornerMargin_b B bTh bt2 bu0 bu0' m0 dv c0 c1
  if strict then bIsPos m else bIsNonneg m

private def dualCorners4Check (B : MidRhoBasis) (bTh : List Ball48) (bt2 bu0 bu0' : Ball48)
    (m0 : ℚ) (dv : DualVec7) (strict : Bool)
    (x00 y00 x01 y01 x10 y10 x11 y11 : ℚ) : Bool :=
  dualCornerCheck B bTh bt2 bu0 bu0' m0 dv strict x00 y00 &&
    dualCornerCheck B bTh bt2 bu0 bu0' m0 dv strict x01 y01 &&
    dualCornerCheck B bTh bt2 bu0 bu0' m0 dv strict x10 y10 &&
    dualCornerCheck B bTh bt2 bu0 bu0' m0 dv strict x11 y11

private def dualCorners4Check_at (B : MidRhoBasis) (rBox : RatInterval) (bTh : List Ball48)
    (m0 : ℚ) (dv : DualVec7) (strict : Bool)
    (x00 y00 x01 y01 x10 y10 x11 y11 : ℚ) : Bool :=
  let bt2 := bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)
  let bm0 := bOfRatQ m0
  let bu0 := bEvalUOfT2 B.powers B.mMax bTh bt2 bm0
  let bu0' := bEvalU'OfT2 B.powers B.mMax bTh bt2 bm0
  dualCorners4Check B bTh bt2 bu0 bu0' m0 dv strict x00 y00 x01 y01 x10 y10 x11 y11

private lemma dualCornerCheck_ok_imp {B : MidRhoBasis} {bTh : List Ball48} {bt2 bu0 bu0' : Ball48}
    {m0 : ℚ} {dv : DualVec7} {strict : Bool} {c0 c1 : ℚ}
    (h : dualCornerCheck B bTh bt2 bu0 bu0' m0 dv strict c0 c1 = true) :
    (dualCornerMargin_b B bTh bt2 bu0 bu0' m0 dv c0 c1).ok = true := by
  unfold dualCornerCheck at h
  cases strict
  · exact bIsNonneg_ok_imp h
  · exact bIsPos_ok_imp h

private lemma dualCornerMargin_b_ok_parts {B : MidRhoBasis} {bTh : List Ball48} {bt2 bu0 bu0' : Ball48}
    {m0 : ℚ} {dv : DualVec7} {c0 c1 : ℚ}
    (h : (dualCornerMargin_b B bTh bt2 bu0 bu0' m0 dv c0 c1).ok = true) :
    bu0.ok = true ∧ bu0'.ok = true := by
  unfold dualCornerMargin_b at h
  exact ⟨(bAdd_ok_imp (bSub_ok_imp h).2).1, (bMul_ok_imp (bAdd_ok_imp (bSub_ok_imp h).2).2).1⟩

private lemma bEvalUOfT2_bt2_ok {powers : List (ℕ × ℕ)} {mMax : ℕ}
    {bTh : List Ball48} {bt2 bm : Ball48}
    (h : (bEvalUOfT2 powers mMax bTh bt2 bm).ok = true) : bt2.ok = true := by
  unfold bEvalUOfT2 at h
  exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp h).1).2).1

private lemma bEvalUT2_bH_ok {powers : List (ℕ × ℕ)} {mMax : ℕ}
    {bTh : List Ball48} {bH : Ball48}
    (h : (bEvalUT2 powers mMax bTh bH).ok = true) : bH.ok = true := by
  unfold bEvalUT2 at h
  exact (bSub_ok_imp (bMul_ok_imp (bSub_ok_imp h).1).2).1

private lemma bHRho_r_ok {r : Ball48} (h : (bHRho r).ok = true) : r.ok = true := by
  unfold bHRho at h
  exact (bAdd_ok_imp (bDiv_ok_imp (bClamp01_ok_imp' (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp h).1).1))).1).2

private lemma dualCornerCheck_sound (B : MidRhoBasis) {bTh : List Ball48} {bt2 bu0 bu0' : Ball48}
    {ρ m0 u0 u0' : ℝ} {m0Q c0 c1 : ℚ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hbu0 : bu0.contains u0) (hbu0' : bu0'.contains u0')
    (hm0_eq : (m0Q : ℝ) = m0)
    (hc0_0 : 0 ≤ (c0 : ℝ)) (hc0_1 : (c0 : ℝ) ≤ 1)
    (hc1_0 : 0 ≤ (c1 : ℝ)) (hc1_1 : (c1 : ℝ) ≤ 1)
    (dv : DualVec7) (strict : Bool)
    (hm : dualCornerCheck B bTh bt2 bu0 bu0' m0Q dv strict c0 c1 = true) :
    if strict then 0 < tangentRelaxedMargin (evalUBasis B ρ) dv.toR m0 u0 u0' c0 c1
    else 0 ≤ tangentRelaxedMargin (evalUBasis B ρ) dv.toR m0 u0 u0' c0 c1 := by
  have hc := dualCornerMargin_b_sound B hTh ht2 hbu0 hbu0' hm0_eq hc0_0 hc0_1 hc1_0 hc1_1 dv
    (dualCornerCheck_ok_imp hm)
  unfold dualCornerCheck at hm
  dsimp only at hm
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
    exact bIsNonneg_sound hm hc
  · simp only [↓reduceIte] at hm ⊢
    exact bIsPos_sound hm hc

private lemma dualCorners4Check_sound
    (B : MidRhoBasis) (rBox : RatInterval) (bTh : List Ball48) (bt2 bu0 bu0' : Ball48)
    (m0Q : ℚ) (dv : DualVec7) (strict : Bool)
    (x00 y00 x01 y01 x10 y10 x11 y11 : ℚ)
    (hbt2_eq : bt2 = bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall))
    (hbu0_eq : bu0 = bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ m0Q))
    (hbu0'_eq : bu0' = bEvalU'OfT2 B.powers B.mMax bTh bt2 (bOfRatQ m0Q))
    {ρ : ℝ} (hband : B.rhoLoR < B.rhoHiR) (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hbTh : bTh.all (·.ok) = true) (hbTh_eq : bTh = B.thetaBall rBox)
    (hm0_nn : 0 ≤ (m0Q : ℝ))
    (hx00_0 : 0 ≤ (x00 : ℝ)) (hx00_1 : (x00 : ℝ) ≤ 1) (hy00_0 : 0 ≤ (y00 : ℝ)) (hy00_1 : (y00 : ℝ) ≤ 1)
    (hx01_0 : 0 ≤ (x01 : ℝ)) (hx01_1 : (x01 : ℝ) ≤ 1) (hy01_0 : 0 ≤ (y01 : ℝ)) (hy01_1 : (y01 : ℝ) ≤ 1)
    (hx10_0 : 0 ≤ (x10 : ℝ)) (hx10_1 : (x10 : ℝ) ≤ 1) (hy10_0 : 0 ≤ (y10 : ℝ)) (hy10_1 : (y10 : ℝ) ≤ 1)
    (hx11_0 : 0 ≤ (x11 : ℝ)) (hx11_1 : (x11 : ℝ) ≤ 1) (hy11_0 : 0 ≤ (y11 : ℝ)) (hy11_1 : (y11 : ℝ) ≤ 1)
    (hok : dualCorners4Check B bTh bt2 bu0 bu0' m0Q dv strict x00 y00 x01 y01 x10 y10 x11 y11 = true) :
    let u0 := evalUBasis B ρ (m0Q : ℝ)
    let u0' := evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (m0Q : ℝ)
    (if strict then 0 < tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x00 y00
     else 0 ≤ tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x00 y00) ∧
    (if strict then 0 < tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x01 y01
     else 0 ≤ tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x01 y01) ∧
    (if strict then 0 < tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x10 y10
     else 0 ≤ tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x10 y10) ∧
    (if strict then 0 < tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x11 y11
     else 0 ≤ tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x11 y11) := by
  unfold dualCorners4Check at hok
  have hc3 := (Bool.and_eq_true _ _).mp hok
  have hc2 := (Bool.and_eq_true _ _).mp hc3.1
  have hc1 := (Bool.and_eq_true _ _).mp hc2.1
  have h00_ok := dualCornerCheck_ok_imp hc1.1
  have hparts := dualCornerMargin_b_ok_parts h00_ok
  have hbu0_ok : (bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ m0Q)).ok = true := hbu0_eq ▸ hparts.1
  have hbu0'_ok : (bEvalU'OfT2 B.powers B.mMax bTh bt2 (bOfRatQ m0Q)).ok = true := hbu0'_eq ▸ hparts.2
  have hbt2_ok : (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)).ok = true :=
    hbt2_eq ▸ bEvalUOfT2_bt2_ok hbu0_ok
  have hbH_ok : (bHRho rBox.toBall).ok = true := bEvalUT2_bH_ok hbt2_ok
  have hr_ok : rBox.toBall.ok = true := bHRho_r_ok hbH_ok
  have hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ) :=
    hbTh_eq ▸ thetaEnclosure_sound B rBox hρ_mem hband (hbTh_eq ▸ hbTh)
  have hH : (bHRho rBox.toBall).contains (hRho ρ) :=
    bHRho_sound (rBox.toBall_sound hρ_mem hr_ok) hρ_abs hbH_ok
  have ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) := by
    rw [hbt2_eq]; exact bEvalUT2_sound B.powers B.mMax hTh hH hbt2_ok
  have hbu0 : bu0.contains (evalUBasis B ρ (m0Q : ℝ)) := by
    rw [hbu0_eq]; exact bEvalU_point_sound B hTh ht2 hm0_nn hbu0_ok
  have hbu0' : bu0'.contains (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (m0Q : ℝ)) := by
    rw [hbu0'_eq]; exact bEvalU'_point_sound B hTh ht2 hm0_nn hbu0'_ok
  exact ⟨dualCornerCheck_sound B hTh ht2 hbu0 hbu0' rfl hx00_0 hx00_1 hy00_0 hy00_1 dv strict hc1.1,
    dualCornerCheck_sound B hTh ht2 hbu0 hbu0' rfl hx01_0 hx01_1 hy01_0 hy01_1 dv strict hc1.2,
    dualCornerCheck_sound B hTh ht2 hbu0 hbu0' rfl hx10_0 hx10_1 hy10_0 hy10_1 dv strict hc2.2,
    dualCornerCheck_sound B hTh ht2 hbu0 hbu0' rfl hx11_0 hx11_1 hy11_0 hy11_1 dv strict hc3.2⟩

private lemma dualCorners4Check_at_sound
    (B : MidRhoBasis) (rBox : RatInterval) (bTh : List Ball48)
    (m0Q : ℚ) (dv : DualVec7) (strict : Bool)
    (x00 y00 x01 y01 x10 y10 x11 y11 : ℚ)
    {ρ : ℝ} (hband : B.rhoLoR < B.rhoHiR) (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hbTh : bTh.all (·.ok) = true) (hbTh_eq : bTh = B.thetaBall rBox)
    (hm0_nn : 0 ≤ (m0Q : ℝ))
    (hx00_0 : 0 ≤ (x00 : ℝ)) (hx00_1 : (x00 : ℝ) ≤ 1) (hy00_0 : 0 ≤ (y00 : ℝ)) (hy00_1 : (y00 : ℝ) ≤ 1)
    (hx01_0 : 0 ≤ (x01 : ℝ)) (hx01_1 : (x01 : ℝ) ≤ 1) (hy01_0 : 0 ≤ (y01 : ℝ)) (hy01_1 : (y01 : ℝ) ≤ 1)
    (hx10_0 : 0 ≤ (x10 : ℝ)) (hx10_1 : (x10 : ℝ) ≤ 1) (hy10_0 : 0 ≤ (y10 : ℝ)) (hy10_1 : (y10 : ℝ) ≤ 1)
    (hx11_0 : 0 ≤ (x11 : ℝ)) (hx11_1 : (x11 : ℝ) ≤ 1) (hy11_0 : 0 ≤ (y11 : ℝ)) (hy11_1 : (y11 : ℝ) ≤ 1)
    (hok : dualCorners4Check_at B rBox bTh m0Q dv strict x00 y00 x01 y01 x10 y10 x11 y11 = true) :
    let u0 := evalUBasis B ρ (m0Q : ℝ)
    let u0' := evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (m0Q : ℝ)
    (if strict then 0 < tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x00 y00
     else 0 ≤ tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x00 y00) ∧
    (if strict then 0 < tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x01 y01
     else 0 ≤ tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x01 y01) ∧
    (if strict then 0 < tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x10 y10
     else 0 ≤ tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x10 y10) ∧
    (if strict then 0 < tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x11 y11
     else 0 ≤ tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' x11 y11) := by
  unfold dualCorners4Check_at at hok
  exact dualCorners4Check_sound B rBox bTh _ _ _ m0Q dv strict x00 y00 x01 y01 x10 y10 x11 y11
    rfl rfl rfl hband hρ_mem hρ_abs hbTh hbTh_eq hm0_nn
    hx00_0 hx00_1 hy00_0 hy00_1 hx01_0 hx01_1 hy01_0 hy01_1
    hx10_0 hx10_1 hy10_0 hy10_1 hx11_0 hx11_1 hy11_0 hy11_1 hok

private lemma margin_blend_four_corners
    {U_mid obj G00 G01 G10 G11 G t0 t1 : ℝ}
    (ht0_0 : 0 ≤ t0) (ht0_1 : t0 ≤ 1) (ht1_0 : 0 ≤ t1) (ht1_1 : t1 ≤ 1)
    (hG : (1 - t0) * (1 - t1) * G00 + (1 - t0) * t1 * G01 +
      t0 * (1 - t1) * G10 + t0 * t1 * G11 ≤ G)
    (hG_le : G ≤ obj - U_mid)
    (strict : Bool)
    (h00 : if strict then 0 < G00 else 0 ≤ G00)
    (h01 : if strict then 0 < G01 else 0 ≤ G01)
    (h10 : if strict then 0 < G10 else 0 ≤ G10)
    (h11 : if strict then 0 < G11 else 0 ≤ G11) :
    if strict then U_mid < obj else U_mid ≤ obj := by
  have w00 : 0 ≤ (1 - t0) * (1 - t1) := mul_nonneg (sub_nonneg.mpr ht0_1) (sub_nonneg.mpr ht1_1)
  have w01 : 0 ≤ (1 - t0) * t1 := mul_nonneg (sub_nonneg.mpr ht0_1) ht1_0
  have w10 : 0 ≤ t0 * (1 - t1) := mul_nonneg ht0_0 (sub_nonneg.mpr ht1_1)
  have w11 : 0 ≤ t0 * t1 := mul_nonneg ht0_0 ht1_0
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h11 ⊢
    have hs := add_nonneg (add_nonneg (mul_nonneg w00 h00) (mul_nonneg w01 h01))
      (add_nonneg (mul_nonneg w10 h10) (mul_nonneg w11 h11))
    linarith only [hs, hG, hG_le]
  · simp only [↓reduceIte] at h00 h01 h10 h11 ⊢
    set Kmin := min (min G00 G01) (min G10 G11)
    have hKmin : 0 < Kmin := lt_min (lt_min h00 h01) (lt_min h10 h11)
    have h1 : (1 - t0) * (1 - t1) * Kmin ≤ (1 - t0) * (1 - t1) * G00 :=
      mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (min_le_left G00 G01)) w00
    have h2 : (1 - t0) * t1 * Kmin ≤ (1 - t0) * t1 * G01 :=
      mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (min_le_right G00 G01)) w01
    have h3 : t0 * (1 - t1) * Kmin ≤ t0 * (1 - t1) * G10 :=
      mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left G10 G11)) w10
    have h4 : t0 * t1 * Kmin ≤ t0 * t1 * G11 :=
      mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right G10 G11)) w11
    have hw_sum : (1 - t0) * (1 - t1) + (1 - t0) * t1 + t0 * (1 - t1) + t0 * t1 = 1 := by ring
    have hK_sum : (1 - t0) * (1 - t1) * Kmin + (1 - t0) * t1 * Kmin +
        t0 * (1 - t1) * Kmin + t0 * t1 * Kmin = Kmin := by
      calc (1 - t0) * (1 - t1) * Kmin + (1 - t0) * t1 * Kmin +
          t0 * (1 - t1) * Kmin + t0 * t1 * Kmin
          = ((1 - t0) * (1 - t1) + (1 - t0) * t1 + t0 * (1 - t1) + t0 * t1) * Kmin := by ring
        _ = Kmin := by rw [hw_sum, one_mul]
    linarith only [h1, h2, h3, h4, hG, hG_le, hKmin, hK_sum]

/-- **(C1) 4-Corner Concavity Box Check**:
    Certifies `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict` across the entire
    rectangle `(c₀, c₁) ∈ c₀Box × c₁Box` and `ρ ∈ rBox` by checking only the 4 corners
    of the midpoint-tangent-relaxed concave margin. -/
def dualCertBox_4corner_ok (B : MidRhoBasis) (rBox c₀Box c₁Box : RatInterval)
    (dv : DualVec7) (strict : Bool) : Bool :=
  let c0a := (c₀Box.loN : ℚ) / (c₀Box.loD : ℚ)
  let c0b := (c₀Box.hiN : ℚ) / (c₀Box.hiD : ℚ)
  let c1a := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
  let c1b := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
  let m0 := ((c0a + c0b) / 2 + (c1a + c1b) / 2) / 2
  if !(dualVec7_e_nonneg dv &&
      !(Nat.beq c₀Box.loD 0) && !(Nat.beq c₀Box.hiD 0) &&
      !(Nat.beq c₁Box.loD 0) && !(Nat.beq c₁Box.hiD 0) &&
      decide (0 ≤ c0a ∧ c0a ≤ c0b ∧ c0b ≤ 1 ∧ 0 ≤ c1a ∧ c1a ≤ c1b ∧ c1b ≤ 1 ∧ 0 < m0 ∧ m0 < 1))
  then false
  else
    let bTh := B.thetaBall rBox
    if !(bTh.all (·.ok)) then false
    else dualCorners4Check_at B rBox bTh m0 dv strict c0a c1a c0a c1b c0b c1a c0b c1b

/-- **(C1') Soundness of `dualCertBox_4corner_ok`** producing `BellmanDualCert`
    continuously on the entire box `c₀Box × c₁Box` for all `ρ ∈ rBox`. -/
theorem dualCertBox_4corner_sound
    (B : MidRhoBasis) (rBox c₀Box c₁Box : RatInterval)
    (dv : DualVec7) (strict : Bool)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hc₀_mem : c₀Box.mem c₀) (hc₁_mem : c₁Box.mem c₁)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK ρ u v)
    (hok : dualCertBox_4corner_ok B rBox c₀Box c₁Box dv strict = true) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold dualCertBox_4corner_ok at hok
  dsimp only at hok
  set c0aQ : ℚ := (c₀Box.loN : ℚ) / (c₀Box.loD : ℚ)
  set c0bQ : ℚ := (c₀Box.hiN : ℚ) / (c₀Box.hiD : ℚ)
  set c1aQ : ℚ := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
  set c1bQ : ℚ := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
  set m0Q : ℚ := ((c0aQ + c0bQ) / 2 + (c1aQ + c1bQ) / 2) / 2
  set hdr := dualVec7_e_nonneg dv &&
      !(Nat.beq c₀Box.loD 0) && !(Nat.beq c₀Box.hiD 0) &&
      !(Nat.beq c₁Box.loD 0) && !(Nat.beq c₁Box.hiD 0) &&
      decide (0 ≤ c0aQ ∧ c0aQ ≤ c0bQ ∧ c0bQ ≤ 1 ∧ 0 ≤ c1aQ ∧ c1aQ ≤ c1bQ ∧ c1bQ ≤ 1 ∧ 0 < m0Q ∧ m0Q < 1)
  cases hhdr : hdr
  · simp [hhdr] at hok
  · simp only [hdr, hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hd5 := (Bool.and_eq_true _ _).mp hhdr
    have hd4 := (Bool.and_eq_true _ _).mp hd5.1
    have hd3 := (Bool.and_eq_true _ _).mp hd4.1
    have hd2 := (Bool.and_eq_true _ _).mp hd3.1
    have hd1 := (Bool.and_eq_true _ _).mp hd2.1
    have he_nn := dualVec7_e_nonneg_sound hd1.1
    have hbds := of_decide_eq_true hd5.2
    have hc0a0 : (0 : ℝ) ≤ (c0aQ : ℝ) := by exact_mod_cast hbds.1
    have hc0ab : (c0aQ : ℝ) ≤ (c0bQ : ℝ) := by exact_mod_cast hbds.2.1
    have hc0b1 : (c0bQ : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.1
    have hc1a0 : (0 : ℝ) ≤ (c1aQ : ℝ) := by exact_mod_cast hbds.2.2.2.1
    have hc1ab : (c1aQ : ℝ) ≤ (c1bQ : ℝ) := by exact_mod_cast hbds.2.2.2.2.1
    have hc1b1 : (c1bQ : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.2.2.2.1
    have hm0_pos : (0 : ℝ) < (m0Q : ℝ) := by exact_mod_cast hbds.2.2.2.2.2.2.1
    have hm0_lt1 : (m0Q : ℝ) < 1 := by exact_mod_cast hbds.2.2.2.2.2.2.2
    set bTh := B.thetaBall rBox
    cases hbTh : bTh.all (·.ok)
    · simp [bTh, hbTh] at hok
    · simp only [bTh, hbTh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hc0a1 : (c0aQ : ℝ) ≤ 1 := le_trans hc0ab hc0b1
      have hc0b0 : (0 : ℝ) ≤ (c0bQ : ℝ) := le_trans hc0a0 hc0ab
      have hc1a1 : (c1aQ : ℝ) ≤ 1 := le_trans hc1ab hc1b1
      have hc1b0 : (0 : ℝ) ≤ (c1bQ : ℝ) := le_trans hc1a0 hc1ab
      rcases dualCorners4Check_at_sound B rBox bTh m0Q dv strict
          c0aQ c1aQ c0aQ c1bQ c0bQ c1aQ c0bQ c1bQ
          hband hρ_mem hρ_abs hbTh rfl hm0_pos.le
          hc0a0 hc0a1 hc1a0 hc1a1 hc0a0 hc0a1 hc1b0 hc1b1
          hc0b0 hc0b1 hc1a0 hc1a1 hc0b0 hc0b1 hc1b0 hc1b1 hok with
        ⟨haa, hab, hba, hbb⟩
      have hconc := (concav512_strictConcaveOn_Icc B rBox hconc_ok hq hband hρ_mem hρ_abs).concaveOn
      have hc0_bds : (c0aQ : ℝ) ≤ c₀ ∧ c₀ ≤ (c0bQ : ℝ) := by
        unfold RatInterval.mem at hc₀_mem
        dsimp [c0aQ, c0bQ]; push_cast; exact hc₀_mem
      have hc1_bds : (c1aQ : ℝ) ≤ c₁ ∧ c₁ ≤ (c1bQ : ℝ) := by
        unfold RatInterval.mem at hc₁_mem
        dsimp [c1aQ, c1bQ]; push_cast; exact hc₁_mem
      set u0 := evalUBasis B ρ (m0Q : ℝ)
      set u0' := evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (m0Q : ℝ)
      have hG := tangentRelaxedMargin_ge_four_corners hconc dv.toR
        he_nn.1 he_nn.2.1 he_nn.2.2.1 he_nn.2.2.2
        (m₀ := (m0Q : ℝ)) (u0 := u0) (u0' := u0')
        hc0a0 hc0b1 hc0_bds.1 hc0_bds.2 hc1a0 hc1b1 hc1_bds.1 hc1_bds.2
      dsimp only at hG
      set t0 := if (c0aQ : ℝ) = (c0bQ : ℝ) then 0 else (c₀ - (c0aQ : ℝ)) / ((c0bQ : ℝ) - (c0aQ : ℝ))
      set t1 := if (c1aQ : ℝ) = (c1bQ : ℝ) then 0 else (c₁ - (c1aQ : ℝ)) / ((c1bQ : ℝ) - (c1aQ : ℝ))
      have ht0_0 : 0 ≤ t0 := by
        dsimp [t0]; split_ifs with h
        · exact le_rfl
        · exact div_nonneg (sub_nonneg.mpr hc0_bds.1) (sub_pos.mpr (lt_of_le_of_ne hc0ab h)).le
      have ht0_1 : t0 ≤ 1 := by
        dsimp [t0]; split_ifs with h
        · norm_num
        · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hc0ab h))).mpr (by linarith only [hc0_bds.2])
      have ht1_0 : 0 ≤ t1 := by
        dsimp [t1]; split_ifs with h
        · exact le_rfl
        · exact div_nonneg (sub_nonneg.mpr hc1_bds.1) (sub_pos.mpr (lt_of_le_of_ne hc1ab h)).le
      have ht1_1 : t1 ≤ 1 := by
        dsimp [t1]; split_ifs with h
        · norm_num
        · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hc1ab h))).mpr (by linarith only [hc1_bds.2])
      have hm_0 : 0 ≤ (c₀ + c₁) / 2 := by linarith only [hc0a0, hc0_bds.1, hc1a0, hc1_bds.1]
      have hm_1 : (c₀ + c₁) / 2 ≤ 1 := by linarith only [hc0b1, hc0_bds.2, hc1b1, hc1_bds.2]
      have htan := evalUBasis_tangent B rBox hconc_ok hq hband hρ_mem hρ_abs hm0_pos hm0_lt1 hm_0 hm_1
      have hG_le : tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' c₀ c₁ ≤
          dualObjR (evalUBasis B ρ) dv.toR c₀ c₁ - evalUBasis B ρ ((c₀ + c₁) / 2) := by
        unfold tangentRelaxedMargin
        dsimp [u0, u0']
        linarith only [htan]
      refine bellmanDualCert_of_dualVec7R dv.toR he_nn.1 he_nn.2.1 he_nn.2.2.1 he_nn.2.2.2
        (fun u v hu0 huv hv1 => by simpa [dualEvalR_toR] using hfeas u v hu0 huv hv1) ?_
      exact margin_blend_four_corners ht0_0 ht0_1 ht1_0 ht1_1 hG hG_le strict haa hab hba hbb

/-- **(C2) 4-Corner Concavity Check on `(m, d)` Box**:
    Certifies `BellmanDualCert (evalUBasis B ρ) ρ (m - d) (m + d) strict` across
    `(m, d) ∈ mBox × dBox` (`c₀ = m - d`, `c₁ = m + d`) by checking only the 4 corners
    `(ml - dl, ml + dl), (ml - dh, ml + dh), (mh - dl, mh + dl), (mh - dh, mh + dh)`. -/
def dualCertMDBox_4corner_ok (B : MidRhoBasis) (rBox mBox dBox : RatInterval)
    (dv : DualVec7) (strict : Bool) : Bool :=
  let ml := (mBox.loN : ℚ) / (mBox.loD : ℚ)
  let mh := (mBox.hiN : ℚ) / (mBox.hiD : ℚ)
  let dl := (dBox.loN : ℚ) / (dBox.loD : ℚ)
  let dh := (dBox.hiN : ℚ) / (dBox.hiD : ℚ)
  let m0 := (ml + mh) / 2
  if !(dualVec7_e_nonneg dv &&
      !(Nat.beq mBox.loD 0) && !(Nat.beq mBox.hiD 0) &&
      !(Nat.beq dBox.loD 0) && !(Nat.beq dBox.hiD 0) &&
      decide (0 ≤ dl ∧ ml ≤ mh ∧ dl ≤ dh ∧ 0 ≤ ml - dh ∧ mh + dh ≤ 1 ∧ 0 < m0 ∧ m0 < 1))
  then false
  else
    let bTh := B.thetaBall rBox
    if !(bTh.all (·.ok)) then false
    else dualCorners4Check_at B rBox bTh m0 dv strict
      (ml - dl) (ml + dl) (ml - dh) (ml + dh) (mh - dl) (mh + dl) (mh - dh) (mh + dh)

private lemma tangentRelaxedMargin_md_ge_four_corners
    {U : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc 0 1) U)
    (dv : DualVec7R) (he0A : 0 ≤ dv.e0A) (he0B : 0 ≤ dv.e0B) (he1A : 0 ≤ dv.e1A) (he1B : 0 ≤ dv.e1B)
    {m0 u0 u0' ml mh dl dh m d : ℝ}
    (hdl_0 : 0 ≤ dl) (hmlh : ml ≤ mh) (hdlh : dl ≤ dh) (hlo_0 : 0 ≤ ml - dh) (hhi_1 : mh + dh ≤ 1)
    (hm_lo : ml ≤ m) (hm_hi : m ≤ mh) (hd_lo : dl ≤ d) (hd_hi : d ≤ dh) :
    let tm := if ml = mh then 0 else (m - ml) / (mh - ml)
    let td := if dl = dh then 0 else (d - dl) / (dh - dl)
    (1 - tm) * (1 - td) * tangentRelaxedMargin U dv m0 u0 u0' (ml - dl) (ml + dl) +
      (1 - tm) * td * tangentRelaxedMargin U dv m0 u0 u0' (ml - dh) (ml + dh) +
      tm * (1 - td) * tangentRelaxedMargin U dv m0 u0 u0' (mh - dl) (mh + dl) +
      tm * td * tangentRelaxedMargin U dv m0 u0 u0' (mh - dh) (mh + dh) ≤
      tangentRelaxedMargin U dv m0 u0 u0' (m - d) (m + d) := by
  intro tm td
  have htm : 0 ≤ tm ∧ tm ≤ 1 ∧ m = (1 - tm) * ml + tm * mh := by
    by_cases h : ml = mh
    · subst h; have : m = ml := le_antisymm hm_hi hm_lo; subst this; simp [tm]
    · have hlt : ml < mh := lt_of_le_of_ne hmlh h
      have hden : 0 < mh - ml := sub_pos.mpr hlt
      have ht : tm = (m - ml) / (mh - ml) := by simp [tm, h]
      exact ⟨by rw [ht]; exact div_nonneg (sub_nonneg.mpr hm_lo) hden.le,
        by rw [ht]; exact (div_le_one hden).mpr (by linarith),
        by rw [ht]; field_simp [hden.ne']; ring⟩
  have htd : 0 ≤ td ∧ td ≤ 1 ∧ d = (1 - td) * dl + td * dh := by
    by_cases h : dl = dh
    · subst h; have : d = dl := le_antisymm hd_hi hd_lo; subst this; simp [td]
    · have hlt : dl < dh := lt_of_le_of_ne hdlh h
      have hden : 0 < dh - dl := sub_pos.mpr hlt
      have ht : td = (d - dl) / (dh - dl) := by simp [td, h]
      exact ⟨by rw [ht]; exact div_nonneg (sub_nonneg.mpr hd_lo) hden.le,
        by rw [ht]; exact (div_le_one hden).mpr (by linarith),
        by rw [ht]; field_simp [hden.ne']; ring⟩
  rcases htm with ⟨htm0, htm1, hm_eq⟩
  rcases htd with ⟨htd0, htd1, hd_eq⟩
  have h1tm : 0 ≤ 1 - tm := sub_nonneg.mpr htm1
  have h1td : 0 ≤ 1 - td := sub_nonneg.mpr htd1
  set w00 := (1 - tm) * (1 - td)
  set w01 := (1 - tm) * td
  set w10 := tm * (1 - td)
  set w11 := tm * td
  have hw00 : 0 ≤ w00 := mul_nonneg h1tm h1td
  have hw01 : 0 ≤ w01 := mul_nonneg h1tm htd0
  have hw10 : 0 ≤ w10 := mul_nonneg htm0 h1td
  have hw11 : 0 ≤ w11 := mul_nonneg htm0 htd0
  have hstep : ∀ {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc 0 1) f)
      {a00 a01 a10 a11 : ℝ},
      a00 ∈ Set.Icc (0 : ℝ) 1 → a01 ∈ Set.Icc (0 : ℝ) 1 →
      a10 ∈ Set.Icc (0 : ℝ) 1 → a11 ∈ Set.Icc (0 : ℝ) 1 →
      w00 * f a00 + w01 * f a01 + w10 * f a10 + w11 * f a11 ≤
        f (w00 * a00 + w01 * a01 + w10 * a10 + w11 * a11) := by
    intro f hf a00 a01 a10 a11 h00 h01 h10 h11
    have hL : (1 - td) * f a00 + td * f a01 ≤ f ((1 - td) * a00 + td * a01) :=
      hf.2 h00 h01 h1td htd0 (by ring)
    have hR : (1 - td) * f a10 + td * f a11 ≤ f ((1 - td) * a10 + td * a11) :=
      hf.2 h10 h11 h1td htd0 (by ring)
    have hmL : (1 - td) * a00 + td * a01 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [h00.1, h01.1], by nlinarith [h00.2, h01.2]⟩
    have hmR : (1 - td) * a10 + td * a11 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [h10.1, h11.1], by nlinarith [h10.2, h11.2]⟩
    have hM : (1 - tm) * f ((1 - td) * a00 + td * a01) +
        tm * f ((1 - td) * a10 + td * a11) ≤
        f ((1 - tm) * ((1 - td) * a00 + td * a01) + tm * ((1 - td) * a10 + td * a11)) :=
      hf.2 hmL hmR h1tm htm0 (by ring)
    have hid1 : (1 - tm) * ((1 - td) * a00 + td * a01) + tm * ((1 - td) * a10 + td * a11) =
        w00 * a00 + w01 * a01 + w10 * a10 + w11 * a11 := by
      dsimp [w00, w01, w10, w11]; ring
    have hid2 : w00 * f a00 + w01 * f a01 + w10 * f a10 + w11 * f a11 =
        (1 - tm) * ((1 - td) * f a00 + td * f a01) + tm * ((1 - td) * f a10 + td * f a11) := by
      dsimp [w00, w01, w10, w11]; ring
    rw [hid2]; rw [hid1] at hM
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hL h1tm) (mul_le_mul_of_nonneg_left hR htm0)) hM
  have in01 : ∀ x y : ℝ, ml ≤ x → x ≤ mh → dl ≤ y → y ≤ dh →
      (x - y) ∈ Set.Icc (0 : ℝ) 1 ∧ (x + y) ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - (x - y)) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - (x + y)) ∈ Set.Icc (0 : ℝ) 1 := by
    intro x y hx1 hx2 hy1 hy2
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hll := in01 ml dl le_rfl hmlh le_rfl hdlh
  have hlh := in01 ml dh le_rfl hmlh hdlh le_rfl
  have hhl := in01 mh dl hmlh le_rfl le_rfl hdlh
  have hhh := in01 mh dh hmlh le_rfl hdlh le_rfl
  have h0A := hstep hconc hll.1 hlh.1 hhl.1 hhh.1
  have h0B := hstep hconc hll.2.2.1 hlh.2.2.1 hhl.2.2.1 hhh.2.2.1
  have h1A := hstep hconc hll.2.1 hlh.2.1 hhl.2.1 hhh.2.1
  have h1B := hstep hconc hll.2.2.2 hlh.2.2.2 hhl.2.2.2 hhh.2.2.2
  have hs_sub : w00 * (ml - dl) + w01 * (ml - dh) + w10 * (mh - dl) + w11 * (mh - dh) = m - d := by
    dsimp [w00, w01, w10, w11]; rw [hm_eq, hd_eq]; ring
  have hs_add : w00 * (ml + dl) + w01 * (ml + dh) + w10 * (mh + dl) + w11 * (mh + dh) = m + d := by
    dsimp [w00, w01, w10, w11]; rw [hm_eq, hd_eq]; ring
  have hs_1sub : w00 * (1 - (ml - dl)) + w01 * (1 - (ml - dh)) +
      w10 * (1 - (mh - dl)) + w11 * (1 - (mh - dh)) = 1 - (m - d) := by
    dsimp [w00, w01, w10, w11]; rw [hm_eq, hd_eq]; ring
  have hs_1add : w00 * (1 - (ml + dl)) + w01 * (1 - (ml + dh)) +
      w10 * (1 - (mh + dl)) + w11 * (1 - (mh + dh)) = 1 - (m + d) := by
    dsimp [w00, w01, w10, w11]; rw [hm_eq, hd_eq]; ring
  rw [hs_sub] at h0A; rw [hs_1sub] at h0B; rw [hs_add] at h1A; rw [hs_1add] at h1B
  have hw0A := mul_le_mul_of_nonneg_left h0A he0A
  have hw0B := mul_le_mul_of_nonneg_left h0B he0B
  have hw1A := mul_le_mul_of_nonneg_left h1A he1A
  have hw1B := mul_le_mul_of_nonneg_left h1B he1B
  have hlin_b : (w00 + w01 + w10 + w11) * dv.b = dv.b := by
    have : w00 + w01 + w10 + w11 = 1 := by dsimp [w00, w01, w10, w11]; ring
    rw [this, one_mul]
  have hlin_c : w00 * ((ml - dl) + (ml + dl)) + w01 * ((ml - dh) + (ml + dh)) +
      w10 * ((mh - dl) + (mh + dl)) + w11 * ((mh - dh) + (mh + dh)) = (m - d) + (m + d) := by
    dsimp [w00, w01, w10, w11]; rw [hm_eq]; ring
  have hw_sum : w00 + w01 + w10 + w11 = 1 := by dsimp [w00, w01, w10, w11]; ring
  have hcomb :
      (1 - tm) * (1 - td) * tangentRelaxedMargin U dv m0 u0 u0' (ml - dl) (ml + dl) +
        (1 - tm) * td * tangentRelaxedMargin U dv m0 u0 u0' (ml - dh) (ml + dh) +
        tm * (1 - td) * tangentRelaxedMargin U dv m0 u0 u0' (mh - dl) (mh + dl) +
        tm * td * tangentRelaxedMargin U dv m0 u0 u0' (mh - dh) (mh + dh) =
      dv.b + dv.a0 * (m - d) + dv.a1 * (m + d) +
        dv.e0A * ((w00 * U (ml - dl) + w01 * U (ml - dh) + w10 * U (mh - dl) + w11 * U (mh - dh)) - (m - d)) +
        dv.e0B * ((w00 * U (1 - (ml - dl)) + w01 * U (1 - (ml - dh)) +
          w10 * U (1 - (mh - dl)) + w11 * U (1 - (mh - dh))) - (1 - (m - d))) +
        dv.e1A * ((w00 * U (ml + dl) + w01 * U (ml + dh) + w10 * U (mh + dl) + w11 * U (mh + dh)) - (m + d)) +
        dv.e1B * ((w00 * U (1 - (ml + dl)) + w01 * U (1 - (ml + dh)) +
          w10 * U (1 - (mh + dl)) + w11 * U (1 - (mh + dh))) - (1 - (m + d))) -
        (u0 + u0' * (((m - d) + (m + d)) / 2 - m0)) := by
    unfold tangentRelaxedMargin dualObjR
    change w00 * _ + w01 * _ + w10 * _ + w11 * _ = _
    rw [← hs_1sub, ← hs_1add, ← hs_sub, ← hs_add]
    have h1 : (w00 + w01 + w10 + w11) * (u0 - u0' * m0) = u0 - u0' * m0 := by rw [hw_sum, one_mul]
    have h2 : w00 * ((ml - dl + (ml + dl)) / 2) + w01 * ((ml - dh + (ml + dh)) / 2) +
        w10 * ((mh - dl + (mh + dl)) / 2) + w11 * ((mh - dh + (mh + dh)) / 2) =
        ((m - d) + (m + d)) / 2 := by
      calc _ = (w00 * ((ml - dl) + (ml + dl)) + w01 * ((ml - dh) + (ml + dh)) +
              w10 * ((mh - dl) + (mh + dl)) + w11 * ((mh - dh) + (mh + dh))) / 2 := by ring
        _ = ((m - d) + (m + d)) / 2 := by rw [hlin_c]
    linarith [hlin_b, h1, h2]
  rw [hcomb]
  unfold tangentRelaxedMargin dualObjR
  linarith [hw0A, hw0B, hw1A, hw1B]

/-- **(C2') Soundness of `dualCertMDBox_4corner_ok`** producing `BellmanDualCert`
    across `(m, d) ∈ mBox × dBox` for all `ρ ∈ rBox`. -/
theorem dualCertMDBox_4corner_sound
    (B : MidRhoBasis) (rBox mBox dBox : RatInterval)
    (dv : DualVec7) (strict : Bool)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    {ρ m d : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hm_mem : mBox.mem m) (hd_mem : dBox.mem d)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK ρ u v)
    (hok : dualCertMDBox_4corner_ok B rBox mBox dBox dv strict = true) :
    BellmanDualCert (evalUBasis B ρ) ρ (m - d) (m + d) strict := by
  unfold dualCertMDBox_4corner_ok at hok
  dsimp only at hok
  set mlQ : ℚ := (mBox.loN : ℚ) / (mBox.loD : ℚ)
  set mhQ : ℚ := (mBox.hiN : ℚ) / (mBox.hiD : ℚ)
  set dlQ : ℚ := (dBox.loN : ℚ) / (dBox.loD : ℚ)
  set dhQ : ℚ := (dBox.hiN : ℚ) / (dBox.hiD : ℚ)
  set m0Q : ℚ := (mlQ + mhQ) / 2
  set hdr := dualVec7_e_nonneg dv &&
      !(Nat.beq mBox.loD 0) && !(Nat.beq mBox.hiD 0) &&
      !(Nat.beq dBox.loD 0) && !(Nat.beq dBox.hiD 0) &&
      decide (0 ≤ dlQ ∧ mlQ ≤ mhQ ∧ dlQ ≤ dhQ ∧ 0 ≤ mlQ - dhQ ∧ mhQ + dhQ ≤ 1 ∧ 0 < m0Q ∧ m0Q < 1)
  cases hhdr : hdr
  · simp [hhdr] at hok
  · simp only [hdr, hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hd5 := (Bool.and_eq_true _ _).mp hhdr
    have hd4 := (Bool.and_eq_true _ _).mp hd5.1
    have hd3 := (Bool.and_eq_true _ _).mp hd4.1
    have hd2 := (Bool.and_eq_true _ _).mp hd3.1
    have hd1 := (Bool.and_eq_true _ _).mp hd2.1
    have he_nn := dualVec7_e_nonneg_sound hd1.1
    have hbds := of_decide_eq_true hd5.2
    have hdl0 : (0 : ℝ) ≤ (dlQ : ℝ) := by exact_mod_cast hbds.1
    have hmlh : (mlQ : ℝ) ≤ (mhQ : ℝ) := by exact_mod_cast hbds.2.1
    have hdlh : (dlQ : ℝ) ≤ (dhQ : ℝ) := by exact_mod_cast hbds.2.2.1
    have hlo_0 : (0 : ℝ) ≤ (mlQ : ℝ) - (dhQ : ℝ) := by exact_mod_cast hbds.2.2.2.1
    have hhi_1 : (mhQ : ℝ) + (dhQ : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.2.2.1
    have hm0_pos : (0 : ℝ) < (m0Q : ℝ) := by exact_mod_cast hbds.2.2.2.2.2.1
    have hm0_lt1 : (m0Q : ℝ) < 1 := by exact_mod_cast hbds.2.2.2.2.2.2
    set bTh := B.thetaBall rBox
    cases hbTh : bTh.all (·.ok)
    · simp [bTh, hbTh] at hok
    · simp only [bTh, hbTh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have in01 : ∀ x y : ℚ, (mlQ : ℝ) ≤ x → (x : ℝ) ≤ (mhQ : ℝ) → (dlQ : ℝ) ≤ y → (y : ℝ) ≤ (dhQ : ℝ) →
          0 ≤ ((x - y : ℚ) : ℝ) ∧ ((x - y : ℚ) : ℝ) ≤ 1 ∧
          0 ≤ ((x + y : ℚ) : ℝ) ∧ ((x + y : ℚ) : ℝ) ≤ 1 := by
        intro x y hx1 hx2 hy1 hy2
        push_cast
        exact ⟨by linarith only [hlo_0, hx1, hy2], by linarith only [hhi_1, hx2, hy1, hdl0, hdlh],
          by linarith only [hlo_0, hx1, hy1, hdl0, hdlh], by linarith only [hhi_1, hx2, hy2]⟩
      have hll_b := in01 mlQ dlQ le_rfl hmlh le_rfl hdlh
      have hlh_b := in01 mlQ dhQ le_rfl hmlh hdlh le_rfl
      have hhl_b := in01 mhQ dlQ hmlh le_rfl le_rfl hdlh
      have hhh_b := in01 mhQ dhQ hmlh le_rfl hdlh le_rfl
      rcases dualCorners4Check_at_sound B rBox bTh m0Q dv strict
          (mlQ - dlQ) (mlQ + dlQ) (mlQ - dhQ) (mlQ + dhQ)
          (mhQ - dlQ) (mhQ + dlQ) (mhQ - dhQ) (mhQ + dhQ)
          hband hρ_mem hρ_abs hbTh rfl hm0_pos.le
          hll_b.1 hll_b.2.1 hll_b.2.2.1 hll_b.2.2.2
          hlh_b.1 hlh_b.2.1 hlh_b.2.2.1 hlh_b.2.2.2
          hhl_b.1 hhl_b.2.1 hhl_b.2.2.1 hhl_b.2.2.2
          hhh_b.1 hhh_b.2.1 hhh_b.2.2.1 hhh_b.2.2.2 hok with
        ⟨hll, hlh, hhl, hhh⟩
      push_cast at hll hlh hhl hhh
      have hconc := (concav512_strictConcaveOn_Icc B rBox hconc_ok hq hband hρ_mem hρ_abs).concaveOn
      have hm_bds : (mlQ : ℝ) ≤ m ∧ m ≤ (mhQ : ℝ) := by
        unfold RatInterval.mem at hm_mem
        dsimp [mlQ, mhQ]; push_cast; exact hm_mem
      have hd_bds : (dlQ : ℝ) ≤ d ∧ d ≤ (dhQ : ℝ) := by
        unfold RatInterval.mem at hd_mem
        dsimp [dlQ, dhQ]; push_cast; exact hd_mem
      set u0 := evalUBasis B ρ (m0Q : ℝ)
      set u0' := evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (m0Q : ℝ)
      have hG := tangentRelaxedMargin_md_ge_four_corners hconc dv.toR
        he_nn.1 he_nn.2.1 he_nn.2.2.1 he_nn.2.2.2
        (m0 := (m0Q : ℝ)) (u0 := u0) (u0' := u0')
        hdl0 hmlh hdlh hlo_0 hhi_1 hm_bds.1 hm_bds.2 hd_bds.1 hd_bds.2
      dsimp only at hG
      set tm := if (mlQ : ℝ) = (mhQ : ℝ) then 0 else (m - (mlQ : ℝ)) / ((mhQ : ℝ) - (mlQ : ℝ))
      set td := if (dlQ : ℝ) = (dhQ : ℝ) then 0 else (d - (dlQ : ℝ)) / ((dhQ : ℝ) - (dlQ : ℝ))
      have htm0 : 0 ≤ tm := by
        dsimp [tm]; split_ifs with h
        · exact le_rfl
        · exact div_nonneg (sub_nonneg.mpr hm_bds.1) (sub_pos.mpr (lt_of_le_of_ne hmlh h)).le
      have htm1 : tm ≤ 1 := by
        dsimp [tm]; split_ifs with h
        · norm_num
        · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hmlh h))).mpr (by linarith only [hm_bds.2])
      have htd0 : 0 ≤ td := by
        dsimp [td]; split_ifs with h
        · exact le_rfl
        · exact div_nonneg (sub_nonneg.mpr hd_bds.1) (sub_pos.mpr (lt_of_le_of_ne hdlh h)).le
      have htd1 : td ≤ 1 := by
        dsimp [td]; split_ifs with h
        · norm_num
        · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hdlh h))).mpr (by linarith only [hd_bds.2])
      have hm_0 : 0 ≤ ((m - d) + (m + d)) / 2 := by linarith only [hlo_0, hm_bds.1, hdl0, hdlh]
      have hm_1 : ((m - d) + (m + d)) / 2 ≤ 1 := by linarith only [hhi_1, hm_bds.2, hdl0, hdlh]
      have htan := evalUBasis_tangent B rBox hconc_ok hq hband hρ_mem hρ_abs hm0_pos hm0_lt1 hm_0 hm_1
      have hG_le : tangentRelaxedMargin (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0' (m - d) (m + d) ≤
          dualObjR (evalUBasis B ρ) dv.toR (m - d) (m + d) - evalUBasis B ρ (((m - d) + (m + d)) / 2) := by
        unfold tangentRelaxedMargin
        dsimp [u0, u0']
        linarith only [htan]
      refine bellmanDualCert_of_dualVec7R dv.toR he_nn.1 he_nn.2.1 he_nn.2.2.1 he_nn.2.2.2
        (fun u v hu0 huv hv1 => by simpa [dualEvalR_toR] using hfeas u v hu0 huv hv1) ?_
      exact margin_blend_four_corners htm0 htm1 htd0 htd1 hG hG_le strict hll hlh hhl hhh

end FourCornerBox

/-! ### (D) Analytic `r → 1` and `m → 1` Collar Theorems & `antiCornerFTC_ok` -/

section AnalyticCollarsAndAntiCorner

/-- **(D1) Concavity of `bellmanK` in `ρ` (`ρ ∈ [-1, 1]`)**:
    for fixed `u, v ≥ 0`, `ρ ↦ bellmanK ρ u v` is concave on `[-1, 1]`. -/
theorem bellmanK_concave_rho {ρ₁ ρ₂ t u v : ℝ}
    (hρ₁ : |ρ₁| ≤ 1) (hρ₂ : |ρ₂| ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) :
    (1 - t) * bellmanK ρ₁ u v + t * bellmanK ρ₂ u v ≤
      bellmanK ((1 - t) * ρ₁ + t * ρ₂) u v := by
  have hsqrt_conc : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (1 - t) * Real.sqrt a + t * Real.sqrt b ≤ Real.sqrt ((1 - t) * a + t * b) := by
    intro a b ha hb
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    set L := (1 - t) * Real.sqrt a + t * Real.sqrt b
    have hL0 : 0 ≤ L := add_nonneg (mul_nonneg h1t (Real.sqrt_nonneg _)) (mul_nonneg ht0 (Real.sqrt_nonneg _))
    have hdiff : ((1 - t) * a + t * b) - L ^ 2 = t * (1 - t) * (Real.sqrt b - Real.sqrt a) ^ 2 := by
      dsimp [L]
      calc (1 - t) * a + t * b - ((1 - t) * Real.sqrt a + t * Real.sqrt b) ^ 2
          = (1 - t) * Real.sqrt a ^ 2 + t * Real.sqrt b ^ 2 -
              ((1 - t) * Real.sqrt a + t * Real.sqrt b) ^ 2 := by
            rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
        _ = t * (1 - t) * (Real.sqrt b - Real.sqrt a) ^ 2 := by ring
    have hsq_le : L ^ 2 ≤ (1 - t) * a + t * b := by
      have : 0 ≤ t * (1 - t) * (Real.sqrt b - Real.sqrt a) ^ 2 := by positivity
      linarith
    have h := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq hL0] at h
  have h1 := abs_le.mp hρ₁
  have h2 := abs_le.mp hρ₂
  have ha1 : 0 ≤ ((1 + ρ₁) / 2) * u + ((1 - ρ₁) / 2) * v := by nlinarith
  have ha2 : 0 ≤ ((1 + ρ₂) / 2) * u + ((1 - ρ₂) / 2) * v := by nlinarith
  have hb1 : 0 ≤ ((1 - ρ₁) / 2) * u + ((1 + ρ₁) / 2) * v := by nlinarith
  have hb2 : 0 ≤ ((1 - ρ₂) / 2) * u + ((1 + ρ₂) / 2) * v := by nlinarith
  have hs1 := hsqrt_conc _ _ ha1 ha2
  have hs2 := hsqrt_conc _ _ hb1 hb2
  have hid1 : (1 - t) * (((1 + ρ₁) / 2) * u + ((1 - ρ₁) / 2) * v) +
      t * (((1 + ρ₂) / 2) * u + ((1 - ρ₂) / 2) * v) =
      ((1 + ((1 - t) * ρ₁ + t * ρ₂)) / 2) * u + ((1 - ((1 - t) * ρ₁ + t * ρ₂)) / 2) * v := by ring
  have hid2 : (1 - t) * (((1 - ρ₁) / 2) * u + ((1 + ρ₁) / 2) * v) +
      t * (((1 - ρ₂) / 2) * u + ((1 + ρ₂) / 2) * v) =
      ((1 - ((1 - t) * ρ₁ + t * ρ₂)) / 2) * u + ((1 + ((1 - t) * ρ₁ + t * ρ₂)) / 2) * v := by ring
  rw [hid1] at hs1
  rw [hid2] at hs2
  unfold bellmanK
  linarith

/-- Endpoint-interpolated dual vector `dv(t) = (1 - t) • dvLo + t • dvHi`
    is feasible for `bellmanK ((1 - t)*ρLo + t*ρHi)` on `[0, 1]^2` by concavity of `bellmanK` in `ρ`. -/
theorem dualInterp_feasible_of_endpoints {ρLo ρHi t : ℝ}
    (dvLo dvHi : DualVec7R)
    (hρLo : |ρLo| ≤ 1) (hρHi : |ρHi| ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hLo : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEvalR dvLo u v ≤ bellmanK ρLo u v)
    (hHi : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEvalR dvHi u v ≤ bellmanK ρHi u v)
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    dualEvalR ((dvLo.smul (1 - t)).add (dvHi.smul t)) u v ≤
      bellmanK ((1 - t) * ρLo + t * ρHi) u v := by
  rw [dualEvalR_add, dualEvalR_smul, dualEvalR_smul]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hv0 : 0 ≤ v := le_trans hu0 huv
  have hconc := bellmanK_concave_rho hρLo hρHi ht0 ht1 hu0 hv0
  have hle := add_le_add
    (mul_le_mul_of_nonneg_left (hLo u v hu0 huv hv1) h1t)
    (mul_le_mul_of_nonneg_left (hHi u v hu0 huv hv1) ht0)
  exact le_trans hle hconc

/-- Second-derivative midpoint inequality:
    if `lo ≤ f''(ξ)` on `(c₀, c₁)` with `0 < c₀ < c₁`, then
    `(lo / 8) * (c₁ - c₀)^2 ≤ (f c₀ + f c₁) / 2 - f ((c₀ + c₁) / 2)`. -/
lemma midpoint_sub_avg_ge_of_deriv2_ge {f f' f'' : ℝ → ℝ} {c₀ c₁ lo : ℝ}
    (_hc₀ : 0 < c₀) (hcc : c₀ < c₁)
    (hcont_f : ContinuousOn f (Set.Icc c₀ c₁))
    (hderiv_f : ∀ x ∈ Set.Ioo c₀ c₁, HasDerivAt f (f' x) x)
    (hcont_f' : ContinuousOn f' (Set.Icc c₀ c₁))
    (hderiv_f' : ∀ x ∈ Set.Ioo c₀ c₁, HasDerivAt f' (f'' x) x)
    (hlo : ∀ x ∈ Set.Ioo c₀ c₁, lo ≤ f'' x) :
    (lo / 8) * (c₁ - c₀) ^ 2 ≤ (f c₀ + f c₁) / 2 - f ((c₀ + c₁) / 2) := by
  set m := (c₀ + c₁) / 2
  set d := (c₁ - c₀) / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
  have hm_add : m + d = c₁ := by dsimp [m, d]; ring
  set g : ℝ → ℝ := fun t => (f (m - t) + f (m + t)) / 2 - f m - (lo / 2) * t ^ 2
  set g' : ℝ → ℝ := fun t => (f' (m + t) - f' (m - t)) / 2 - lo * t
  have hcont_g : ContinuousOn g (Set.Icc 0 d) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_const)
      (continuousOn_const.mul (continuous_pow 2).continuousOn)
    refine ContinuousOn.div_const (ContinuousOn.add ?_ ?_) 2
    · exact hcont_f.comp (continuous_const.sub continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.2, hm_sub], by linarith [ht.1, hm_add, hd_pos]⟩)
    · exact hcont_f.comp (continuous_const.add continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.1, hm_sub, hd_pos], by linarith [ht.2, hm_add]⟩)
  have hderiv_g : ∀ t ∈ Set.Ioo 0 d, HasDerivAt g (g' t) t := fun t ht => by
    have hmt_in : m - t ∈ Set.Ioo c₀ c₁ := ⟨by linarith [ht.2, hm_sub], by linarith [ht.1, hm_add, hd_pos]⟩
    have hpt_in : m + t ∈ Set.Ioo c₀ c₁ := ⟨by linarith [ht.1, hm_sub, hd_pos], by linarith [ht.2, hm_add]⟩
    have hd1 := (hderiv_f (m - t) hmt_in).comp t ((hasDerivAt_const t m).fun_sub (hasDerivAt_id' t))
    have hd2 := (hderiv_f (m + t) hpt_in).comp t ((hasDerivAt_const t m).fun_add (hasDerivAt_id' t))
    have havg := ((hd1.fun_add hd2).div_const 2).fun_sub (hasDerivAt_const t (f m))
    have hsq : HasDerivAt (fun s : ℝ => (lo / 2) * s ^ 2) (lo * t) t := by
      have h := ((hasDerivAt_pow 2 t).const_mul (lo / 2))
      exact h.congr_deriv (by ring)
    exact (havg.fun_sub hsq).congr_deriv (by dsimp [g']; ring)
  obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hd_pos hcont_g hderiv_g
  have hτ_lt : τ < d := hτ.2
  have hm_sub_lt : m - τ < m + τ := by linarith [hτ.1]
  have hsub_f' : Set.Icc (m - τ) (m + τ) ⊆ Set.Icc c₀ c₁ := fun x hx =>
    ⟨by linarith [hx.1, hm_sub, hτ_lt], by linarith [hx.2, hm_add, hτ_lt]⟩
  have hderiv_f'_sub : ∀ x ∈ Set.Ioo (m - τ) (m + τ), HasDerivAt f' (f'' x) x := fun x hx =>
    hderiv_f' x ⟨by linarith [hx.1, hm_sub, hτ_lt], by linarith [hx.2, hm_add, hτ_lt]⟩
  obtain ⟨ξ, hξ, hslope2⟩ := exists_hasDerivAt_eq_slope f' f'' hm_sub_lt (hcont_f'.mono hsub_f') hderiv_f'_sub
  have hξ_in : ξ ∈ Set.Ioo c₀ c₁ := ⟨by linarith [hξ.1, hm_sub, hτ_lt], by linarith [hξ.2, hm_add, hτ_lt]⟩
  have hden2 : 0 < (m + τ) - (m - τ) := by linarith [hτ.1]
  have hg'_nn : 0 ≤ g' τ := by
    have heq : f' (m + τ) - f' (m - τ) = f'' ξ * (2 * τ) := by
      have h2t : (m + τ) - (m - τ) = 2 * τ := by ring
      rw [hslope2, ← h2t, div_mul_cancel₀ _ hden2.ne']
    have hlo_ξ := hlo ξ hξ_in
    dsimp [g']
    nlinarith
  have hg0 : g 0 = 0 := by dsimp [g]; ring
  have hgd : g d = (f c₀ + f c₁) / 2 - f m - (lo / 8) * (c₁ - c₀) ^ 2 := by
    dsimp [g]; rw [hm_sub, hm_add]; dsimp [d]; ring
  have hgd_nn : 0 ≤ g d := by
    have heq : g d - g 0 = g' τ * (d - 0) := by
      rw [hslope, div_mul_cancel₀ _ (by linarith : d - 0 ≠ 0)]
    rw [hg0] at heq
    have := mul_nonneg hg'_nn hd_pos.le
    linarith
  linarith

/-- Specialization of `midpoint_sub_avg_ge_of_deriv2_ge` to `evalUBasis B ρ` using `evalU''Bounds_sound`. -/
theorem evalUBasis_midpoint_sub_avg_ge_of_deriv2
    (B : MidRhoBasis) (rBox cBox : RatInterval) (lo hi : ℚ)
    (hok : evalU''Bounds_ok B rBox cBox lo hi = true)
    {ρ c₀ c₁ : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hc₀_mem : cBox.mem c₀) (hc₁_mem : cBox.mem c₁)
    (hc₀_pos : 0 < c₀) (hcc : c₀ < c₁) :
    ((lo : ℝ) / 8) * (c₁ - c₀) ^ 2 ≤
      (evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 - evalUBasis B ρ ((c₀ + c₁) / 2) := by
  have hcont_U : ContinuousOn (evalUBasis B ρ) (Set.Icc c₀ c₁) := fun x hx =>
    (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
      (lt_of_lt_of_le hc₀_pos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U : ∀ x ∈ Set.Ioo c₀ c₁,
      HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x) x := fun x hx =>
    hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hc₀_pos hx.1)
  have hcont_U' : ContinuousOn (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) (Set.Icc c₀ c₁) := fun x hx =>
    (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
      (lt_of_lt_of_le hc₀_pos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U' : ∀ x ∈ Set.Ioo c₀ c₁,
      HasDerivAt (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
        (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x) x := fun x hx =>
    hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hc₀_pos hx.1)
  have hlo : ∀ x ∈ Set.Ioo c₀ c₁,
      (lo : ℝ) ≤ evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x := fun x hx => by
    have hx_mem : cBox.mem x := ⟨le_trans hc₀_mem.1 hx.1.le, le_trans hx.2.le hc₁_mem.2⟩
    exact (evalU''Bounds_sound B rBox cBox lo hi hok hband hρ_mem hρ_abs hx_mem
      (lt_trans hc₀_pos hx.1).le).1.le
  exact midpoint_sub_avg_ge_of_deriv2_ge hc₀_pos hcc hcont_U hderiv_U hcont_U' hderiv_U' hlo

/-- Checked rational lower/upper bound on `evalU'` across `(rBox, cBox)`. -/
def evalU'Bounds_ok (B : MidRhoBasis) (rBox cBox : RatInterval) (lo hi : ℚ) : Bool :=
  let bTh := B.thetaBall rBox
  if !(bTh.all (·.ok) && rBox.toBall.ok && cBox.toBall.ok && decide (0 ≤ cBox.loN)) then false
  else
    let res := bEvalU' B.powers B.mMax bTh (bHRho rBox.toBall) cBox.toBall
    bIsPos (bSub res (bOfRatQ lo)) && bIsPos (bSub (bOfRatQ hi) res)

lemma evalU'Bounds_sound
    (B : MidRhoBasis) (rBox cBox : RatInterval) (lo hi : ℚ)
    (hok : evalU'Bounds_ok B rBox cBox lo hi = true)
    {ρ c : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hc_mem : cBox.mem c) (hc_nn : 0 ≤ c) :
    (lo : ℝ) < evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c ∧
      evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c < (hi : ℝ) := by
  unfold evalU'Bounds_ok at hok
  dsimp only at hok
  set hdr := (B.thetaBall rBox).all (·.ok) && rBox.toBall.ok && cBox.toBall.ok && decide (0 ≤ cBox.loN)
  cases hhdr : hdr
  · simp [hhdr] at hok
  · simp only [hdr, hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hd3 := (Bool.and_eq_true _ _).mp hhdr
    have hd2 := (Bool.and_eq_true _ _).mp hd3.1
    have hd1 := (Bool.and_eq_true _ _).mp hd2.1
    have hb_pair := (Bool.and_eq_true _ _).mp hok
    have hs1_ok := bIsPos_ok_imp hb_pair.1
    have hs2_ok := bIsPos_ok_imp hb_pair.2
    have hres_ok := (bSub_ok_imp hs1_ok).1
    have hlo_ok := (bSub_ok_imp hs1_ok).2
    have hhi_ok := (bSub_ok_imp hs2_ok).1
    have hbH_ok : (bHRho rBox.toBall).ok = true := by
      unfold bEvalU' at hres_ok
      have hbt2_ok : (bEvalUT2 B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall)).ok = true := by
        unfold bEvalU'OfT2 at hres_ok
        exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp hres_ok).1).2).1
      unfold bEvalUT2 at hbt2_ok
      exact (bSub_ok_imp (bMul_ok_imp (bSub_ok_imp hbt2_ok).1).2).1
    have hTh := thetaEnclosure_sound B rBox hρ_mem hband hd1.1
    have hH := bHRho_sound (rBox.toBall_sound hρ_mem hd1.2) hρ_abs hbH_ok
    have hc := cBox.toBall_sound hc_mem hd2.2
    have hres_c := bEvalU'_sound B.powers B.mMax hTh hH hc hc_nn hres_ok
    have hpos1 := bIsPos_sound hb_pair.1 (bSub_sound hres_c (bOfRatQ_sound hlo_ok) hs1_ok)
    have hpos2 := bIsPos_sound hb_pair.2 (bSub_sound (bOfRatQ_sound hhi_ok) hres_c hs2_ok)
    unfold MidRhoBasis.powersQ
    exact ⟨by linarith [hpos1], by linarith [hpos2]⟩

/-- **(D2) Analytic Diagonal / `m → 1` Collar Check (`diagCollar_ok`)**:
    Checks on `cBox ⊆ (0, 1]` and `rBox ⊆ [0, ρHi]`:
    `evalU'' ∈ (u2Lo, u2Hi)`, `evalU' ∈ (u1Lo, u1Hi)` with `0 ≤ u1Lo`, `u1Hi * (cHi - cLo) ≤ 2`,
    and `K_ρHi * u1Lo^2 + u2Lo / 8 > 0` (or `≥ 0`), certifying `BellmanDualCert`
    for ALL `c₀ < c₁` in `cBox`! Covers both the `m → 1` corner `[1 - δ_m, 1]`
    and the `r = c₀ / c₁ → 1` diagonal ratio collar away from `0`. -/
def diagCollar_ok (B : MidRhoBasis) (rBox cBox : RatInterval)
    (ρHi u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool) : Bool :=
  let cLo := (cBox.loN : ℚ) / (cBox.loD : ℚ)
  let cHi := (cBox.hiN : ℚ) / (cBox.hiD : ℚ)
  let K : ℚ := (1 - ρHi * ρHi) / 8
  decide (0 < cLo ∧ cLo ≤ cHi ∧ cHi ≤ 1 ∧ 0 ≤ ρHi ∧ ρHi < 1 ∧
      0 ≤ u1Lo ∧ u1Lo ≤ u1Hi ∧ u1Hi * (cHi - cLo) ≤ 2) &&
    evalU''Bounds_ok B rBox cBox u2Lo u2Hi &&
    evalU'Bounds_ok B rBox cBox u1Lo u1Hi &&
    (if strict then decide (0 < K * u1Lo * u1Lo + u2Lo / 8)
     else decide (0 ≤ K * u1Lo * u1Lo + u2Lo / 8))

/-- **(D2') Soundness of `diagCollar_ok` (Diagonal & `m → 1` Collar Theorem)**:
    Produces `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict` for ALL `c₀, c₁ ∈ cBox`
    with `c₀ < c₁` and all `ρ ∈ rBox` with `0 ≤ ρ ≤ ρHi`. -/
theorem diagCollar_sound
    (B : MidRhoBasis) (rBox cBox : RatInterval)
    (ρHi u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool)
    (hok : diagCollar_ok B rBox cBox ρHi u2Lo u2Hi u1Lo u1Hi strict = true)
    {ρ c₀ c₁ : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hc₀_mem : cBox.mem c₀) (hc₁_mem : cBox.mem c₁) (hcc : c₀ < c₁) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold diagCollar_ok at hok
  dsimp only at hok
  have hp3 := (Bool.and_eq_true _ _).mp hok
  have hp2 := (Bool.and_eq_true _ _).mp hp3.1
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hbds := of_decide_eq_true hp1.1
  have hcLo_pos : (0 : ℝ) < ((cBox.loN : ℚ) / (cBox.loD : ℚ) : ℚ) := by exact_mod_cast hbds.1
  have hcHi_le1 : (((cBox.hiN : ℚ) / (cBox.hiD : ℚ) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.1
  have hρHi0 : (0 : ℝ) ≤ (ρHi : ℝ) := by exact_mod_cast hbds.2.2.2.1
  have hρHi1 : (ρHi : ℝ) < 1 := by exact_mod_cast hbds.2.2.2.2.1
  have hu1Lo_nn : (0 : ℝ) ≤ (u1Lo : ℝ) := by exact_mod_cast hbds.2.2.2.2.2.1
  have hu1Hi_cap : (u1Hi : ℝ) * ((((cBox.hiN : ℚ) / (cBox.hiD : ℚ) : ℚ) : ℝ) -
      (((cBox.loN : ℚ) / (cBox.loD : ℚ) : ℚ) : ℝ)) ≤ 2 := by exact_mod_cast hbds.2.2.2.2.2.2.2
  have hρ1 : ρ ≤ 1 := le_trans hρ_le hρHi1.le
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
  have hc₀_pos : 0 < c₀ := by
    have h1 := hc₀_mem.1
    have hcLo_eq : (((cBox.loN : ℚ) / (cBox.loD : ℚ) : ℚ) : ℝ) = (cBox.loN : ℝ) / (cBox.loD : ℝ) := by
      push_cast; rfl
    linarith
  have hmid_ge := evalUBasis_midpoint_sub_avg_ge_of_deriv2 B rBox cBox u2Lo u2Hi hp1.2
    hband hρ_mem hρ_abs hc₀_mem hc₁_mem hc₀_pos hcc
  have hcont_U : ContinuousOn (evalUBasis B ρ) (Set.Icc c₀ c₁) := fun x hx =>
    (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
      (lt_of_lt_of_le hc₀_pos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U : ∀ x ∈ Set.Ioo c₀ c₁,
      HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x) x := fun x hx =>
    hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hc₀_pos hx.1)
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
      hcc hcont_U hderiv_U
  have hξ_mem : cBox.mem ξ := ⟨le_trans hc₀_mem.1 hξ.1.le, le_trans hξ.2.le hc₁_mem.2⟩
  have hu1_bds := evalU'Bounds_sound B rBox cBox u1Lo u1Hi hp2.2 hband hρ_mem hρ_abs hξ_mem
    (lt_trans hc₀_pos hξ.1).le
  have hden : 0 < c₁ - c₀ := sub_pos.mpr hcc
  have hU_diff_eq : evalUBasis B ρ c₁ - evalUBasis B ρ c₀ =
      evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ * (c₁ - c₀) := by
    rw [hslope, div_mul_cancel₀ _ hden.ne']
  have hU_diff : (u1Lo : ℝ) * (c₁ - c₀) ≤ evalUBasis B ρ c₁ - evalUBasis B ρ c₀ := by
    nlinarith [hu1_bds.1]
  have hU_diff_ub : evalUBasis B ρ c₁ - evalUBasis B ρ c₀ ≤ (u1Hi : ℝ) * (c₁ - c₀) := by
    nlinarith [hu1_bds.2]
  set s := evalUBasis B ρ c₁ - evalUBasis B ρ c₀
  have hs_nn : 0 ≤ s := le_trans (mul_nonneg hu1Lo_nn hden.le) hU_diff
  have hs_le2 : s ≤ 2 := by
    have hwidth : c₁ - c₀ ≤ (((cBox.hiN : ℚ) / (cBox.hiD : ℚ) : ℚ) : ℝ) -
        (((cBox.loN : ℚ) / (cBox.loD : ℚ) : ℚ) : ℝ) := by
      have h1 := hc₀_mem.1
      have h2 := hc₁_mem.2
      push_cast; linarith
    have hu1Hi_nn : 0 ≤ (u1Hi : ℝ) := by exact_mod_cast (le_trans hbds.2.2.2.2.2.1 hbds.2.2.2.2.2.2.1)
    exact le_trans hU_diff_ub (le_trans (mul_le_mul_of_nonneg_left hwidth hu1Hi_nn) hu1Hi_cap)
  set K := (1 - ρ ^ 2) / 8
  set KHi := (1 - (ρHi : ℝ) ^ 2) / 8
  have hKHi_le : KHi ≤ K := by
    dsimp [KHi, K]
    have hsq : ρ ^ 2 ≤ (ρHi : ℝ) ^ 2 := by nlinarith
    linarith
  have hKHi_nn : 0 ≤ KHi := by dsimp [KHi]; nlinarith
  have hK_nn : 0 ≤ K := le_trans hKHi_nn hKHi_le
  have hK_le : K ≤ 1 / 8 := by dsimp [K]; nlinarith
  have he0A_nn : 0 ≤ (diagSimpleDual ρ s).e0A := by
    dsimp [diagSimpleDual]
    change 0 ≤ 1 / 2 - 2 * K * s
    have hmul : 2 * K * s ≤ 2 * (1 / 8) * 2 := by nlinarith
    linarith
  have he1A_nn : 0 ≤ (diagSimpleDual ρ s).e1A := by
    dsimp [diagSimpleDual]
    change 0 ≤ 1 / 2 + 2 * K * s
    have hmul : 0 ≤ 2 * K * s := by positivity
    linarith
  have hobj_eq : dualObjR (evalUBasis B ρ) (diagSimpleDual ρ s) c₀ c₁ -
      evalUBasis B ρ ((c₀ + c₁) / 2) =
      ((evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 - evalUBasis B ρ ((c₀ + c₁) / 2)) +
        K * s ^ 2 := by
    rw [dualObjR_diagSimpleDual]
    dsimp [s, K]; ring
  have hs_sq_ge : (u1Lo : ℝ) ^ 2 * (c₁ - c₀) ^ 2 ≤ s ^ 2 := by
    have h1 : 0 ≤ (u1Lo : ℝ) * (c₁ - c₀) := mul_nonneg hu1Lo_nn hden.le
    have hmul : ((u1Lo : ℝ) * (c₁ - c₀)) * ((u1Lo : ℝ) * (c₁ - c₀)) ≤ s * s :=
      mul_le_mul hU_diff hU_diff h1 hs_nn
    linarith [show (u1Lo : ℝ) ^ 2 * (c₁ - c₀) ^ 2 = ((u1Lo : ℝ) * (c₁ - c₀)) * ((u1Lo : ℝ) * (c₁ - c₀)) by ring,
      show s ^ 2 = s * s by ring]
  have hmargin_ge : (KHi * (u1Lo : ℝ) ^ 2 + (u2Lo : ℝ) / 8) * (c₁ - c₀) ^ 2 ≤
      dualObjR (evalUBasis B ρ) (diagSimpleDual ρ s) c₀ c₁ -
        evalUBasis B ρ ((c₀ + c₁) / 2) := by
    rw [hobj_eq]
    have h1 : KHi * ((u1Lo : ℝ) ^ 2 * (c₁ - c₀) ^ 2) ≤ K * s ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hs_sq_ge hKHi_nn)
        (mul_le_mul_of_nonneg_right hKHi_le (sq_nonneg s))
    linarith
  refine bellmanDualCert_of_dualVec7R (diagSimpleDual ρ s) he0A_nn le_rfl he1A_nn le_rfl
    (fun u v hu0 huv hv1 => diagSimpleDual_feasible hρ0 hρ1 hu0 huv hv1) ?_
  have hd_sq_pos : 0 < (c₁ - c₀) ^ 2 := sq_pos_of_pos hden
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hp3 ⊢
    have hq_nn : 0 ≤ KHi * (u1Lo : ℝ) ^ 2 + (u2Lo : ℝ) / 8 := by
      have hrat := of_decide_eq_true hp3.2
      have hR : (0 : ℝ) ≤ (((1 - ρHi * ρHi) / 8 * u1Lo * u1Lo + u2Lo / 8 : ℚ) : ℝ) := by
        exact_mod_cast hrat
      push_cast at hR
      have hEq : KHi * (u1Lo : ℝ) ^ 2 + (u2Lo : ℝ) / 8 =
          (1 - (ρHi : ℝ) * (ρHi : ℝ)) / 8 * (u1Lo : ℝ) * (u1Lo : ℝ) + (u2Lo : ℝ) / 8 := by
        dsimp [KHi]; ring
      linarith only [hR, hEq]
    have hmul := mul_nonneg hq_nn hd_sq_pos.le
    linarith only [hmargin_ge, hmul]
  · simp only [↓reduceIte] at hp3 ⊢
    have hq_pos : 0 < KHi * (u1Lo : ℝ) ^ 2 + (u2Lo : ℝ) / 8 := by
      have hrat := of_decide_eq_true hp3.2
      have hR : (0 : ℝ) < (((1 - ρHi * ρHi) / 8 * u1Lo * u1Lo + u2Lo / 8 : ℚ) : ℝ) := by
        exact_mod_cast hrat
      push_cast at hR
      have hEq : KHi * (u1Lo : ℝ) ^ 2 + (u2Lo : ℝ) / 8 =
          (1 - (ρHi : ℝ) * (ρHi : ℝ)) / 8 * (u1Lo : ℝ) * (u1Lo : ℝ) + (u2Lo : ℝ) / 8 := by
        dsimp [KHi]; ring
      linarith only [hR, hEq]
    have hmul := mul_pos hq_pos hd_sq_pos
    linarith only [hmargin_ge, hmul]

/-- **(D2a) Analytic `m → 1` Collar Theorem**:
    For any `cMin = 1 - δ_m ∈ (0, 1]` with `cBox = [cMin, 1]`, `diagCollar_ok` certifies
    `BellmanDualCert` for ALL `(c₀, c₁)` with `cMin ≤ c₀ < c₁ ≤ 1` (`m = (c₀ + c₁)/2 → 1`). -/
theorem mToOneCollar_sound
    (B : MidRhoBasis) (rBox cBox : RatInterval)
    (cMin ρHi u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool)
    (hcBox_lo : (cBox.loN : ℚ) / (cBox.loD : ℚ) ≤ cMin)
    (hcBox_hi : 1 ≤ (cBox.hiN : ℚ) / (cBox.hiD : ℚ))
    (hok : diagCollar_ok B rBox cBox ρHi u2Lo u2Hi u1Lo u1Hi strict = true)
    {ρ c₀ c₁ : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hc₀_ge : (cMin : ℝ) ≤ c₀) (hcc : c₀ < c₁) (hc₁_le : c₁ ≤ 1) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  have hc₀_mem : cBox.mem c₀ := by
    refine ⟨?_, ?_⟩
    · have hlo : ((cBox.loN : ℚ) / (cBox.loD : ℚ) : ℝ) ≤ (cMin : ℝ) := by exact_mod_cast hcBox_lo
      push_cast at hlo; linarith
    · have hhi : (1 : ℝ) ≤ ((cBox.hiN : ℚ) / (cBox.hiD : ℚ) : ℝ) := by exact_mod_cast hcBox_hi
      push_cast at hhi; linarith
  have hc₁_mem : cBox.mem c₁ := by
    refine ⟨?_, ?_⟩
    · have hlo : ((cBox.loN : ℚ) / (cBox.loD : ℚ) : ℝ) ≤ (cMin : ℝ) := by exact_mod_cast hcBox_lo
      push_cast at hlo; linarith
    · have hhi : (1 : ℝ) ≤ ((cBox.hiN : ℚ) / (cBox.hiD : ℚ) : ℝ) := by exact_mod_cast hcBox_hi
      push_cast at hhi; linarith
  exact diagCollar_sound B rBox cBox ρHi u2Lo u2Hi u1Lo u1Hi strict hok
    hband hρ_mem hρ0 hρ_le hc₀_mem hc₁_mem hcc

/-- **(D2b) Analytic `r = c₀ / c₁ → 1` Diagonal Ratio Collar Theorem**:
    For `c₁ ∈ [cMin, 1]` and `r = c₀ / c₁ ∈ [rMin, 1)` (`rMin * cMin > 0`),
    `diagCollar_ok` on `cBox = [rMin * cMin, 1]` certifies `BellmanDualCert`
    across the entire `r → 1` diagonal collar `rMin * c₁ ≤ c₀ < c₁ ≤ 1`. -/
theorem rToOneCollar_sound
    (B : MidRhoBasis) (rBox cBox : RatInterval)
    (rMin cMin ρHi u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool)
    (hrMin_pos : 0 < rMin) (hcMin_pos : 0 < cMin)
    (hcBox_lo : (cBox.loN : ℚ) / (cBox.loD : ℚ) ≤ rMin * cMin)
    (hcBox_hi : 1 ≤ (cBox.hiN : ℚ) / (cBox.hiD : ℚ))
    (hok : diagCollar_ok B rBox cBox ρHi u2Lo u2Hi u1Lo u1Hi strict = true)
    {ρ c₀ c₁ : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hc₁_ge : (cMin : ℝ) ≤ c₁) (hc₁_le : c₁ ≤ 1)
    (hc₀_ge : (rMin : ℝ) * c₁ ≤ c₀) (hcc : c₀ < c₁) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  have hr_nn : (0 : ℝ) ≤ (rMin : ℝ) := by exact_mod_cast hrMin_pos.le
  have hc₀_ge_min : (rMin : ℝ) * (cMin : ℝ) ≤ c₀ :=
    le_trans (mul_le_mul_of_nonneg_left hc₁_ge hr_nn) hc₀_ge
  have hc₀_mem : cBox.mem c₀ := by
    refine ⟨?_, ?_⟩
    · have hlo : ((cBox.loN : ℚ) / (cBox.loD : ℚ) : ℝ) ≤ (rMin : ℝ) * (cMin : ℝ) := by
        exact_mod_cast hcBox_lo
      push_cast at hlo; linarith
    · have hhi : (1 : ℝ) ≤ ((cBox.hiN : ℚ) / (cBox.hiD : ℚ) : ℝ) := by exact_mod_cast hcBox_hi
      push_cast at hhi; linarith
  have hc₁_mem : cBox.mem c₁ := by
    refine ⟨?_, ?_⟩
    · have hlo : ((cBox.loN : ℚ) / (cBox.loD : ℚ) : ℝ) ≤ (rMin : ℝ) * (cMin : ℝ) := by
        exact_mod_cast hcBox_lo
      push_cast at hlo
      have hc_pos : (0 : ℝ) < (cMin : ℝ) := by exact_mod_cast hcMin_pos
      linarith
    · have hhi : (1 : ℝ) ≤ ((cBox.hiN : ℚ) / (cBox.hiD : ℚ) : ℝ) := by exact_mod_cast hcBox_hi
      push_cast at hhi; linarith
  exact diagCollar_sound B rBox cBox ρHi u2Lo u2Hi u1Lo u1Hi strict hok
    hband hρ_mem hρ0 hρ_le hc₀_mem hc₁_mem hcc

private lemma evalU'_antitone_on_Ioo
    (B : MidRhoBasis) (rBox : RatInterval) (hconc_ok : concav512_ok B rBox = true)
    {ρ x y : ℝ} (hband : B.rhoLoR < B.rhoHiR) (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) y ≤
      evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) (Set.Icc x y) := fun z hz =>
      (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
        (lt_of_lt_of_le hx0 hz.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Set.Ioo x y,
        HasDerivAt (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
          (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) z) z := fun z hz =>
      hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hx0 hz.1)
    obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope
      (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
      (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) hlt hcont hderiv
    have hη_neg : evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) η < 0 :=
      concav512_deriv2_neg B rBox hconc_ok hband hρ_mem hρ_abs (lt_trans hx0 hη.1) (lt_trans hη.2 hy1)
    have hden : 0 < y - x := sub_pos.mpr hlt
    have heq : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) y -
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x =
        evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) η * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ hden.ne']
    nlinarith

private lemma evalUBasis_one_sub_ge_of_deriv_ub
    (B : MidRhoBasis) (rBox : RatInterval)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    {ρ δ t u1Hi : ℝ}
    (hband : B.rhoLoR < B.rhoHiR) (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht0 : 0 ≤ t) (htδ : t ≤ δ)
    (hu1 : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - δ) ≤ u1Hi) :
    1 - u1Hi * t ≤ evalUBasis B ρ (1 - t) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [evalUBasis_one]
  · have h1t_lt1 : 1 - t < 1 := by linarith
    have h1t_pos : 0 < 1 - t := by linarith
    have hcont : ContinuousOn (evalUBasis B ρ) (Set.Icc (1 - t) 1) := by
      refine (continuousOn_evalU _ _ _ _ ?_).mono (fun z hz => ⟨by linarith [hz.1], hz.2⟩)
      intro q hqm
      unfold MidRhoBasis.powersQ at hqm
      rw [List.mem_map] at hqm
      rcases hqm with ⟨p, hp, rfl⟩
      rw [dyadicToRat_cast]; unfold dyadicToReal
      exact div_pos (by exact_mod_cast hq p hp) (by positivity)
    have hderiv : ∀ z ∈ Set.Ioo (1 - t) 1,
        HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) z) z := fun z hz =>
      hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans h1t_pos hz.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (evalUBasis B ρ)
      (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) h1t_lt1 hcont hderiv
    have h1δ_pos : 0 < 1 - δ := by linarith
    have h1δ_le_ξ : 1 - δ ≤ ξ := by linarith [hξ.1]
    have hU'_le : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ ≤ u1Hi :=
      le_trans (evalU'_antitone_on_Ioo B rBox hconc_ok hband hρ_mem hρ_abs h1δ_pos h1δ_le_ξ hξ.2) hu1
    have heq : 1 - evalUBasis B ρ (1 - t) =
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ * t := by
      have h1 : 1 - (1 - t) = t := by ring
      have hU1 : evalUBasis B ρ 1 = 1 := evalUBasis_one B ρ
      rw [hslope, h1, div_mul_cancel₀ _ ht_pos.ne', hU1]
    nlinarith

private def subRatInterval (lo hi : ℚ) (n i : Nat) : RatInterval :=
  let a := lo + (hi - lo) * (i : ℚ) / (n : ℚ)
  let b := lo + (hi - lo) * ((i + 1 : ℕ) : ℚ) / (n : ℚ)
  { loN := a.num, loD := a.den, hiN := b.num, hiD := b.den }

private lemma subRatInterval_den_ne_zero (lo hi : ℚ) (n i : Nat) :
    (subRatInterval lo hi n i).loD ≠ 0 ∧ (subRatInterval lo hi n i).hiD ≠ 0 := by
  unfold subRatInterval
  exact ⟨Rat.den_nz _, Rat.den_nz _⟩

private lemma subRatInterval_covers {lo hi : ℚ} {n : Nat} (hn : 0 < n) (hle : lo ≤ hi)
    {x : ℝ} (hx_lo : (lo : ℝ) ≤ x) (hx_hi : x ≤ (hi : ℝ)) :
    ∃ i ∈ List.range n, (subRatInterval lo hi n i).mem x := by
  by_cases hlt : lo = hi
  · refine ⟨0, List.mem_range.mpr hn, ?_⟩
    subst hlt
    unfold subRatInterval RatInterval.mem
    dsimp only
    rw [← Rat.cast_def, ← Rat.cast_def]
    have h0 : lo + (lo - lo) * ((0 : ℕ) : ℚ) / (n : ℚ) = lo := by ring
    have h1 : lo + (lo - lo) * ((0 + 1 : ℕ) : ℚ) / (n : ℚ) = lo := by ring
    rw [h0, h1]
    exact ⟨hx_lo, hx_hi⟩
  · have hlt_q : lo < hi := lt_of_le_of_ne hle hlt
    have hlt_r : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlt_q
    have hdiff_pos : (0 : ℝ) < (hi : ℝ) - (lo : ℝ) := sub_pos.mpr hlt_r
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set t : ℝ := (x - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ)) * (n : ℝ)
    have ht_nn : 0 ≤ t := by dsimp [t]; positivity
    have ht_le : t ≤ (n : ℝ) := by
      dsimp [t]
      have h1 : (x - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ)) ≤ 1 :=
        (div_le_one hdiff_pos).mpr (by linarith)
      nlinarith
    set k : Nat := Nat.floor t
    set i : Nat := min (n - 1) k
    have hi_lt : i < n := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn (by norm_num))
    refine ⟨i, List.mem_range.mpr hi_lt, ?_⟩
    unfold subRatInterval RatInterval.mem
    dsimp only
    rw [← Rat.cast_def, ← Rat.cast_def]
    push_cast
    have hx_eq : x = (lo : ℝ) + ((hi : ℝ) - (lo : ℝ)) * t / (n : ℝ) := by
      dsimp [t]
      field_simp [hdiff_pos.ne', hn_pos.ne']
      ring
    have h_bounds : (i : ℝ) ≤ t ∧ t ≤ ((i + 1 : ℕ) : ℝ) := by
      by_cases hk : k < n
      · have hik : i = k := min_eq_right (Nat.le_pred_of_lt hk)
        rw [hik]
        exact ⟨Nat.floor_le ht_nn, (Nat.lt_floor_add_one t).le.trans (by push_cast; rfl)⟩
      · have hk_ge : n ≤ k := Nat.le_of_not_lt hk
        have hik : i = n - 1 := min_eq_left (by omega)
        have hn_eq : ((i + 1 : ℕ) : ℝ) = (n : ℝ) := by
          rw [hik, Nat.sub_add_cancel hn]
        have hn_le_t : (n : ℝ) ≤ t := by
          have h1 : ((n : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
          exact h1.trans (Nat.floor_le ht_nn)
        have ht_eq : t = (n : ℝ) := le_antisymm ht_le hn_le_t
        rw [hn_eq, ht_eq]
        have him1 : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi_lt.le
        exact ⟨him1, le_rfl⟩
    rw [hx_eq]
    constructor
    · have := h_bounds.1
      nlinarith [div_pos hdiff_pos hn_pos, show (lo : ℝ) + ((hi : ℝ) - (lo : ℝ)) * (i : ℝ) / (n : ℝ) =
        (lo : ℝ) + (((hi : ℝ) - (lo : ℝ)) / (n : ℝ)) * (i : ℝ) from by ring,
        show (lo : ℝ) + ((hi : ℝ) - (lo : ℝ)) * t / (n : ℝ) =
        (lo : ℝ) + (((hi : ℝ) - (lo : ℝ)) / (n : ℝ)) * t from by ring]
    · have := h_bounds.2
      have hi1 : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      nlinarith [div_pos hdiff_pos hn_pos, show (lo : ℝ) + ((hi : ℝ) - (lo : ℝ)) * t / (n : ℝ) =
        (lo : ℝ) + (((hi : ℝ) - (lo : ℝ)) / (n : ℝ)) * t from by ring,
        show (lo : ℝ) + ((hi : ℝ) - (lo : ℝ)) * ((i : ℝ) + 1) / (n : ℝ) =
        (lo : ℝ) + (((hi : ℝ) - (lo : ℝ)) / (n : ℝ)) * ((i : ℝ) + 1) from by ring]

private lemma bEvalU'OfT2_ok_imp {powers : List (ℕ × ℕ)} {mMax : ℕ}
    {bTh : List Ball48} {bt2 bc : Ball48}
    (h : (bEvalU'OfT2 powers mMax bTh bt2 bc).ok = true) :
    bt2.ok = true ∧ bc.ok = true := by
  unfold bEvalU'OfT2 at h
  have hm := (bAdd_ok_imp (bAdd_ok_imp h).1).2
  exact ⟨(bMul_ok_imp hm).1, (bMul_ok_imp (bSub_ok_imp (bMul_ok_imp hm).2).2).2⟩

private def antiCornerMarginX (B : MidRhoBasis) (bTh : List Ball48) (bt2 : Ball48)
    (δ₀ a₀ e₀B : ℚ) : Ball48 :=
  let bHalf := bOfRatQ (1 / 2)
  let buHalf := bEvalU'OfT2 B.powers B.mMax bTh bt2 bHalf
  let bu1m0 := bEvalU'OfT2 B.powers B.mMax bTh bt2 (bOfRatQ (1 - δ₀))
  bSub (bAdd (bOfRatQ a₀) (bMul (bOfRatQ e₀B) (bSub b1 bu1m0))) (bMul bHalf buHalf)

private def antiCornerMarginY (B : MidRhoBasis) (bTh : List Ball48) (bt2 : Ball48)
    (δ₁ a₁ e₁A : ℚ) : Ball48 :=
  let bHalf := bOfRatQ (1 / 2)
  let buHalf := bEvalU'OfT2 B.powers B.mMax bTh bt2 bHalf
  let bu1m1 := bEvalU'OfT2 B.powers B.mMax bTh bt2 (bOfRatQ (1 - δ₁))
  bAdd (bAdd (bOfRatQ (-a₁)) (bMul (bOfRatQ e₁A) (bSub b1 bu1m1))) (bMul bHalf buHalf)

private lemma antiCornerMarginX_sound (B : MidRhoBasis) {bTh : List Ball48} {bt2 : Ball48}
    {δ₀ a₀ e₀B : ℚ} {ρ : ℝ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hδ0_lt : (δ₀ : ℝ) < 1 / 2)
    (hok : bIsPos (antiCornerMarginX B bTh bt2 δ₀ a₀ e₀B) = true) :
    0 < (a₀ : ℝ) + (e₀B : ℝ) * (1 - evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - (δ₀ : ℝ))) -
      evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 / 2) / 2 := by
  unfold antiCornerMarginX at hok
  have hx_ok := bIsPos_ok_imp hok
  have ha0_ok := (bAdd_ok_imp (bSub_ok_imp hx_ok).1).1
  have he0B_mul_ok := (bAdd_ok_imp (bSub_ok_imp hx_ok).1).2
  have he0B_ok := (bMul_ok_imp he0B_mul_ok).1
  have h1m0_sub_ok := (bMul_ok_imp he0B_mul_ok).2
  have hbu1m0_ok := (bSub_ok_imp h1m0_sub_ok).2
  have hhalf_mul_ok := (bSub_ok_imp hx_ok).2
  have hbHalf_ok := (bMul_ok_imp hhalf_mul_ok).1
  have hbuHalf_ok := (bMul_ok_imp hhalf_mul_ok).2
  have hb1mδ0_ok : (bOfRatQ (1 - δ₀)).ok = true := (bEvalU'OfT2_ok_imp hbu1m0_ok).2
  have hcHalf : (bOfRatQ (1 / 2)).contains (1 / 2 : ℝ) := by
    have h := bOfRatQ_sound hbHalf_ok
    push_cast at h; exact h
  have hc1m0 : (bOfRatQ (1 - δ₀)).contains (1 - (δ₀ : ℝ)) := by
    have h := bOfRatQ_sound hb1mδ0_ok
    push_cast at h; exact h
  have huHalf_c := bEvalU'OfT2_sound B.powers B.mMax hTh ht2 hcHalf (by norm_num) hbuHalf_ok
  have hu1m0_c := bEvalU'OfT2_sound B.powers B.mMax hTh ht2 hc1m0 (by linarith) hbu1m0_ok
  have hmX_c := bSub_sound
    (bAdd_sound (bOfRatQ_sound ha0_ok)
      (bMul_sound (bOfRatQ_sound he0B_ok) (bSub_sound b1_sound hu1m0_c h1m0_sub_ok) he0B_mul_ok)
      (bSub_ok_imp hx_ok).1)
    (bMul_sound hcHalf huHalf_c hhalf_mul_ok) hx_ok
  have hpx := bIsPos_sound hok hmX_c
  unfold MidRhoBasis.powersQ
  linarith only [hpx]

private lemma antiCornerMarginY_sound (B : MidRhoBasis) {bTh : List Ball48} {bt2 : Ball48}
    {δ₁ a₁ e₁A : ℚ} {ρ : ℝ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hδ1_lt : (δ₁ : ℝ) < 1 / 2)
    (hok : bIsPos (antiCornerMarginY B bTh bt2 δ₁ a₁ e₁A) = true) :
    0 < -(a₁ : ℝ) + (e₁A : ℝ) * (1 - evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - (δ₁ : ℝ))) +
      evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 / 2) / 2 := by
  unfold antiCornerMarginY at hok
  have hy_ok := bIsPos_ok_imp hok
  have hna1_ok := (bAdd_ok_imp (bAdd_ok_imp hy_ok).1).1
  have he1A_mul_ok := (bAdd_ok_imp (bAdd_ok_imp hy_ok).1).2
  have he1A_ok := (bMul_ok_imp he1A_mul_ok).1
  have h1m1_sub_ok := (bMul_ok_imp he1A_mul_ok).2
  have hbu1m1_ok := (bSub_ok_imp h1m1_sub_ok).2
  have hhalf_mul_ok := (bAdd_ok_imp hy_ok).2
  have hbHalf_ok := (bMul_ok_imp hhalf_mul_ok).1
  have hbuHalf_ok := (bMul_ok_imp hhalf_mul_ok).2
  have hb1mδ1_ok : (bOfRatQ (1 - δ₁)).ok = true := (bEvalU'OfT2_ok_imp hbu1m1_ok).2
  have hcHalf : (bOfRatQ (1 / 2)).contains (1 / 2 : ℝ) := by
    have h := bOfRatQ_sound hbHalf_ok
    push_cast at h; exact h
  have hc1m1 : (bOfRatQ (1 - δ₁)).contains (1 - (δ₁ : ℝ)) := by
    have h := bOfRatQ_sound hb1mδ1_ok
    push_cast at h; exact h
  have huHalf_c := bEvalU'OfT2_sound B.powers B.mMax hTh ht2 hcHalf (by norm_num) hbuHalf_ok
  have hu1m1_c := bEvalU'OfT2_sound B.powers B.mMax hTh ht2 hc1m1 (by linarith) hbu1m1_ok
  have hmY_c := bAdd_sound
    (bAdd_sound (by simpa using bOfRatQ_sound hna1_ok)
      (bMul_sound (bOfRatQ_sound he1A_ok) (bSub_sound b1_sound hu1m1_c h1m1_sub_ok) he1A_mul_ok)
      (bAdd_ok_imp hy_ok).1)
    (bMul_sound hcHalf huHalf_c hhalf_mul_ok) hy_ok
  have hpy := bIsPos_sound hok hmY_c
  unfold MidRhoBasis.powersQ
  linarith only [hpy]

private def antiCornerFTC_sub_ok (B : MidRhoBasis) (rSub : RatInterval)
    (δ₀ δ₁ a₀ a₁ e₀B e₁A : ℚ) : Bool :=
  let bTh := B.thetaBall rSub
  if !(bTh.all (·.ok) && rSub.toBall.ok) then false
  else
    let bt2 := bEvalUT2 B.powers B.mMax bTh (bHRho rSub.toBall)
    bIsPos (antiCornerMarginX B bTh bt2 δ₀ a₀ e₀B) &&
      bIsPos (antiCornerMarginY B bTh bt2 δ₁ a₁ e₁A)

private lemma antiCornerFTC_sub_sound
    (B : MidRhoBasis) (rSub : RatInterval) (δ₀ δ₁ a₀ a₁ e₀B e₁A : ℚ)
    (hok : antiCornerFTC_sub_ok B rSub δ₀ δ₁ a₀ a₁ e₀B e₁A = true)
    {ρ : ℝ} (hband : B.rhoLoR < B.rhoHiR) (hρ_sub : rSub.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hδ0_lt : (δ₀ : ℝ) < 1 / 2) (hδ1_lt : (δ₁ : ℝ) < 1 / 2) :
    (0 < (a₀ : ℝ) + (e₀B : ℝ) * (1 - evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - (δ₀ : ℝ))) -
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 / 2) / 2) ∧
    (0 < -(a₁ : ℝ) + (e₁A : ℝ) * (1 - evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - (δ₁ : ℝ))) +
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 / 2) / 2) := by
  unfold antiCornerFTC_sub_ok at hok
  dsimp only at hok
  set hdr := (B.thetaBall rSub).all (·.ok) && rSub.toBall.ok
  cases hhdr : hdr
  · simp [hhdr] at hok
  · simp only [hdr, hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hd := (Bool.and_eq_true _ _).mp hhdr
    have hbTh_ok : (B.thetaBall rSub).all (·.ok) = true := hd.1
    have hrSub_ok : rSub.toBall.ok = true := hd.2
    have hpos_pair := (Bool.and_eq_true _ _).mp hok
    have hbuHalf_ok :
        (bEvalU'OfT2 B.powers B.mMax (B.thetaBall rSub)
          (bEvalUT2 B.powers B.mMax (B.thetaBall rSub) (bHRho rSub.toBall)) (bOfRatQ (1 / 2))).ok = true := by
      have hx := bIsPos_ok_imp hpos_pair.1
      unfold antiCornerMarginX at hx
      exact (bMul_ok_imp (bSub_ok_imp hx).2).2
    have hbt2_ok : (bEvalUT2 B.powers B.mMax (B.thetaBall rSub) (bHRho rSub.toBall)).ok = true :=
      (bEvalU'OfT2_ok_imp hbuHalf_ok).1
    have hbH_ok : (bHRho rSub.toBall).ok = true := bEvalUT2_bH_ok hbt2_ok
    have hTh := thetaEnclosure_sound B rSub hρ_sub hband hbTh_ok
    have hH := bHRho_sound (rSub.toBall_sound hρ_sub hrSub_ok) hρ_abs hbH_ok
    have ht2 := bEvalUT2_sound B.powers B.mMax hTh hH hbt2_ok
    exact ⟨antiCornerMarginX_sound B hTh ht2 hδ0_lt hpos_pair.1,
           antiCornerMarginY_sound B hTh ht2 hδ1_lt hpos_pair.2⟩

/-- **(D3) Anti-Diagonal Corner FTC/Concavity Check (`antiCornerFTC_ok`)**:
    Splits `rBox` into `32` sub-intervals `rSub_k` and checks directly via `bEvalU'`
    on `[0, δ₀] × [1 - δ₁, 1]` around `(0, 1)` for `a₀, a₁, e₀B, e₁A`:
    - `0 < a₀ + e₀B * (1 - U'(1 - δ₀)) - U'(1/2) / 2`
    - `0 < -a₁ + e₁A * (1 - U'(1 - δ₁)) + U'(1/2) / 2`.
    (Unused `uHalfLo, uHalfHi, u1mδ0Hi, u1mδ1Hi` retained for `AntiCornerSpec` compatibility.) -/
def antiCornerFTC_ok (B : MidRhoBasis) (rBox : RatInterval)
    (δ₀ δ₁ a₀ a₁ e₀B e₁A _uHalfLo _uHalfHi _u1mδ0Hi _u1mδ1Hi : ℚ) : Bool :=
  let rLo := (rBox.loN : ℚ) / (rBox.loD : ℚ)
  let rHi := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
  !(Nat.beq rBox.loD 0) && !(Nat.beq rBox.hiD 0) &&
    decide (rLo ≤ rHi ∧ 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ 0 < δ₁ ∧ δ₁ < 1 / 2 ∧ 0 ≤ e₀B ∧ 0 ≤ e₁A) &&
    (List.range 32).all (fun k =>
      antiCornerFTC_sub_ok B (subRatInterval rLo rHi 32 k) δ₀ δ₁ a₀ a₁ e₀B e₁A)

/-- **(D3') Soundness of `antiCornerFTC_ok` on `[0, δ₀] × [1 - δ₁, 1] \ {(0, 1)}`**:
    Given any `ρ`-indexed dual family `dv` with `dv.b + dv.a1 = hRho ρ`, `dv.e0A = 0`, `dv.e1B = 0`,
    `dv.a0 = a₀`, `dv.a1 = a₁`, `dv.e0B = e₀B`, `dv.e1A = e₁A` that is feasible for `bellmanK ρ`
    (e.g. via `bellmanK_concave_rho` / `dualInterp_feasible_of_endpoints` or `bellmanK_antitone_rho`),
    `antiCornerFTC_ok` certifies `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ true` for ALL
    `(c₀, c₁) ∈ [0, δ₀] × [1 - δ₁, 1]` with `¬(c₀ = 0 ∧ c₁ = 1)` (including the balanced
    anti-diagonal `c₁ = 1 - c₀`, `0 < c₀ ≤ min δ₀ δ₁`)! -/
theorem antiCornerFTC_sound
    (B : MidRhoBasis) (rBox : RatInterval)
    (δ₀ δ₁ a₀ a₁ e₀B e₁A uHalfLo uHalfHi u1mδ0Hi u1mδ1Hi : ℚ)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hok : antiCornerFTC_ok B rBox δ₀ δ₁ a₀ a₁ e₀B e₁A uHalfLo uHalfHi u1mδ0Hi u1mδ1Hi = true)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hc₀_0 : 0 ≤ c₀) (hc₀_hi : c₀ ≤ (δ₀ : ℝ))
    (hc₁_lo : 1 - (δ₁ : ℝ) ≤ c₁) (hc₁_1 : c₁ ≤ 1)
    (hne : ¬(c₀ = 0 ∧ c₁ = 1))
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      dualEvalR { b := hRho ρ - (a₁ : ℝ), a0 := a₀, a1 := a₁, e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 } u v ≤
        bellmanK ρ u v) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ true := by
  unfold antiCornerFTC_ok at hok
  dsimp only at hok
  have hp3 := (Bool.and_eq_true _ _).mp hok
  have hp2 := (Bool.and_eq_true _ _).mp hp3.1
  have hbds := of_decide_eq_true hp2.2
  have hr_le : (rBox.loN : ℚ) / (rBox.loD : ℚ) ≤ (rBox.hiN : ℚ) / (rBox.hiD : ℚ) := hbds.1
  have hδ0_pos : (0 : ℝ) < (δ₀ : ℝ) := by exact_mod_cast hbds.2.1
  have hδ0_lt : (δ₀ : ℝ) < 1 / 2 := by
    have h : ((δ₀ : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hbds.2.2.1
    push_cast at h; exact h
  have hδ1_pos : (0 : ℝ) < (δ₁ : ℝ) := by exact_mod_cast hbds.2.2.2.1
  have hδ1_lt : (δ₁ : ℝ) < 1 / 2 := by
    have h : ((δ₁ : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hbds.2.2.2.2.1
    push_cast at h; exact h
  have he0B_nn : (0 : ℝ) ≤ (e₀B : ℝ) := by exact_mod_cast hbds.2.2.2.2.2.1
  have he1A_nn : (0 : ℝ) ≤ (e₁A : ℝ) := by exact_mod_cast hbds.2.2.2.2.2.2
  have hρ_lo : (((rBox.loN : ℚ) / (rBox.loD : ℚ) : ℚ) : ℝ) ≤ ρ := by
    push_cast; exact hρ_mem.1
  have hρ_hi : ρ ≤ (((rBox.hiN : ℚ) / (rBox.hiD : ℚ) : ℚ) : ℝ) := by
    push_cast; exact hρ_mem.2
  obtain ⟨k, hk_mem, hρ_sub⟩ := subRatInterval_covers (by norm_num : 0 < 32) hr_le hρ_lo hρ_hi
  have hok_k := List.all_eq_true.mp hp3.2 k hk_mem
  obtain ⟨hcx_pos, hcy_pos⟩ := antiCornerFTC_sub_sound B
    (subRatInterval ((rBox.loN : ℚ) / (rBox.loD : ℚ)) ((rBox.hiN : ℚ) / (rBox.hiD : ℚ)) 32 k)
    δ₀ δ₁ a₀ a₁ e₀B e₁A hok_k hband hρ_sub hρ_abs hδ0_lt hδ1_lt
  set x := c₀
  set y := 1 - c₁
  have hx0 : 0 ≤ x := hc₀_0
  have hy0 : 0 ≤ y := by linarith
  have hxy_pos : 0 < x ∨ 0 < y := by
    by_contra h
    push Not at h
    have hx_eq : c₀ = 0 := le_antisymm h.1 hc₀_0
    have hy_eq : c₁ = 1 := by linarith [h.2, hc₁_1]
    exact hne ⟨hx_eq, hy_eq⟩
  have hU1c0 := evalUBasis_one_sub_ge_of_deriv_ub B rBox hconc_ok hq hband hρ_mem hρ_abs
    hδ0_pos (by linarith) hc₀_0 hc₀_hi le_rfl
  have hUc1 := evalUBasis_one_sub_ge_of_deriv_ub B rBox hconc_ok hq hband hρ_mem hρ_abs
    hδ1_pos (by linarith) hy0 (by linarith) le_rfl
  have h1y_eq : 1 - y = c₁ := by dsimp [y]; ring
  rw [h1y_eq] at hUc1
  have hm_0 : 0 ≤ (c₀ + c₁) / 2 := by linarith
  have hm_1 : (c₀ + c₁) / 2 ≤ 1 := by linarith
  have htan := evalUBasis_tangent B rBox hconc_ok hq hband hρ_mem hρ_abs
    (m₀ := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hm_0 hm_1
  rw [evalUBasis_half] at htan
  set dv : DualVec7R :=
    { b := hRho ρ - (a₁ : ℝ), a0 := a₀, a1 := a₁,
      e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 }
  have hdv_obj : dualObjR (evalUBasis B ρ) dv c₀ c₁ =
      hRho ρ + (a₀ : ℝ) * x - (a₁ : ℝ) * y +
        (e₀B : ℝ) * (evalUBasis B ρ (1 - x) - (1 - x)) +
        (e₁A : ℝ) * (evalUBasis B ρ c₁ - c₁) := by
    unfold dualObjR; dsimp [dv, x, y]; ring
  have htan' : evalUBasis B ρ ((c₀ + c₁) / 2) ≤
      hRho ρ + evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 / 2) * ((x - y) / 2) := by
    have heq : (c₀ + c₁) / 2 - 1 / 2 = (x - y) / 2 := by dsimp [x, y]; ring
    rwa [heq] at htan
  have he0B_lb : (e₀B : ℝ) * (1 - evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - (δ₀ : ℝ))) * x ≤
      (e₀B : ℝ) * (evalUBasis B ρ (1 - x) - (1 - x)) := by
    have h1 : (1 - evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - (δ₀ : ℝ))) * x ≤
        evalUBasis B ρ (1 - x) - (1 - x) := by linarith
    have := mul_le_mul_of_nonneg_left h1 he0B_nn
    linarith
  have he1A_lb : (e₁A : ℝ) * (1 - evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - (δ₁ : ℝ))) * y ≤
      (e₁A : ℝ) * (evalUBasis B ρ c₁ - c₁) := by
    have h1 : (1 - evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - (δ₁ : ℝ))) * y ≤
        evalUBasis B ρ c₁ - c₁ := by dsimp [y]; linarith
    have := mul_le_mul_of_nonneg_left h1 he1A_nn
    linarith
  have hmargin_lb :
      ((a₀ : ℝ) + (e₀B : ℝ) * (1 - evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - (δ₀ : ℝ))) -
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 / 2) / 2) * x +
      (-(a₁ : ℝ) + (e₁A : ℝ) * (1 - evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - (δ₁ : ℝ))) +
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 / 2) / 2) * y ≤
      dualObjR (evalUBasis B ρ) dv c₀ c₁ - evalUBasis B ρ ((c₀ + c₁) / 2) := by
    linarith
  have hstrict_pos : 0 < dualObjR (evalUBasis B ρ) dv c₀ c₁ - evalUBasis B ρ ((c₀ + c₁) / 2) := by
    rcases hxy_pos with hxp | hyp
    · have h1 := mul_pos hcx_pos hxp
      have h2 := mul_nonneg hcy_pos.le hy0
      linarith
    · have h1 := mul_nonneg hcx_pos.le hx0
      have h2 := mul_pos hcy_pos hyp
      linarith
  exact bellmanDualCert_of_dualVec7R dv le_rfl he0B_nn he1A_nn le_rfl hfeas (by simpa using by linarith)

def smallCPDivC_cornerMargin_b (B : MidRhoBasis) (bTh : List Ball48) (bt2 bu0 bu0' : Ball48)
    (m0 pMin u1Hi : ℚ) (dv : DualVec7) (c0 c1 : ℚ) : Ball48 :=
  let bc0 := bOfRatQ c0
  let bc1 := bOfRatQ c1
  let b1mc1 := bOfRatQ (1 - c1)
  let bu1A := bEvalUOfT2 B.powers B.mMax bTh bt2 bc1
  let bu1B := bEvalUOfT2 B.powers B.mMax bTh bt2 b1mc1
  let lin := bAdd (bOfRatQ dv.b) (bAdd (bMul (bOfRatQ dv.a0) bc0) (bMul (bOfRatQ dv.a1) bc1))
  let e0 := bAdd (bMul (bOfRatQ dv.e0A) (bMul bc0 (bOfRatQ (pMin - 1))))
    (bMul (bOfRatQ dv.e0B) (bMul bc0 (bOfRatQ (1 - u1Hi))))
  let e1 := bAdd (bMul (bOfRatQ dv.e1A) (bSub bu1A bc1))
    (bMul (bOfRatQ dv.e1B) (bSub bu1B b1mc1))
  let rhs := bAdd lin (bAdd e0 e1)
  let lhsTan := bAdd bu0 (bMul bu0' (bOfRatQ ((c0 + c1) / 2 - m0)))
  bSub rhs lhsTan

private def smallCPDivC_cornerCheck (B : MidRhoBasis) (bTh : List Ball48) (bt2 bu0 bu0' : Ball48)
    (m0 pMin u1Hi : ℚ) (dv : DualVec7) (strict : Bool) (c0 c1 : ℚ) : Bool :=
  let margin := smallCPDivC_cornerMargin_b B bTh bt2 bu0 bu0' m0 pMin u1Hi dv c0 c1
  if strict then bIsPos margin else bIsNonneg margin

private def smallCPDivC_corners4Check (B : MidRhoBasis) (bTh : List Ball48) (bt2 bu0 bu0' : Ball48)
    (m0 pMin u1Hi δ₀ c1a c1b : ℚ) (dv : DualVec7) (strict : Bool) : Bool :=
  smallCPDivC_cornerCheck B bTh bt2 bu0 bu0' m0 pMin u1Hi dv strict 0 c1a &&
    smallCPDivC_cornerCheck B bTh bt2 bu0 bu0' m0 pMin u1Hi dv strict 0 c1b &&
    smallCPDivC_cornerCheck B bTh bt2 bu0 bu0' m0 pMin u1Hi dv strict δ₀ c1a &&
    smallCPDivC_cornerCheck B bTh bt2 bu0 bu0' m0 pMin u1Hi dv strict δ₀ c1b

private def smallCPDivC_corners4Check_at (B : MidRhoBasis) (rBox : RatInterval) (bTh : List Ball48)
    (m0 pMin u1Hi δ₀ c1a c1b : ℚ) (dv : DualVec7) (strict : Bool) : Bool :=
  let bt2 := bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)
  let bm0 := bOfRatQ m0
  let bu0 := bEvalUOfT2 B.powers B.mMax bTh bt2 bm0
  let bu0' := bEvalU'OfT2 B.powers B.mMax bTh bt2 bm0
  smallCPDivC_corners4Check B bTh bt2 bu0 bu0' m0 pMin u1Hi δ₀ c1a c1b dv strict

private noncomputable def smallCPDivCMarginR (U : ℝ → ℝ) (dv : DualVec7R)
    (m0 u0 u0' pMin u1Hi x y : ℝ) : ℝ :=
  dv.b + dv.a0 * x + dv.a1 * y +
    dv.e0A * (x * (pMin - 1)) + dv.e0B * (x * (1 - u1Hi)) +
    dv.e1A * (U y - y) + dv.e1B * (U (1 - y) - (1 - y)) -
    (u0 + u0' * ((x + y) / 2 - m0))

private noncomputable def smallCPDivCMargin (B : MidRhoBasis) (ρ m0 pMin u1Hi : ℝ)
    (dv : DualVec7) (x y : ℝ) : ℝ :=
  smallCPDivCMarginR (evalUBasis B ρ) dv.toR m0
    (evalUBasis B ρ m0) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m0) pMin u1Hi x y

private lemma smallCPDivC_cornerMargin_b_sound
    (B : MidRhoBasis) {bTh : List Ball48} {bt2 bu0 bu0' : Ball48}
    {ρ : ℝ} {m0Q pMin u1Hi c0 c1 : ℚ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hbu0 : bu0.contains (evalUBasis B ρ (m0Q : ℝ)))
    (hbu0' : bu0'.contains (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (m0Q : ℝ)))
    (hc1_0 : 0 ≤ (c1 : ℝ)) (hc1_1 : (c1 : ℝ) ≤ 1)
    (dv : DualVec7)
    (hm_ok : (smallCPDivC_cornerMargin_b B bTh bt2 bu0 bu0' m0Q pMin u1Hi dv c0 c1).ok = true) :
    (smallCPDivC_cornerMargin_b B bTh bt2 bu0 bu0' m0Q pMin u1Hi dv c0 c1).contains
      (smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv (c0 : ℝ) (c1 : ℝ)) := by
  unfold smallCPDivC_cornerMargin_b at hm_ok ⊢
  dsimp only at hm_ok ⊢
  have hs := bSub_ok_imp hm_ok
  have hrhs := bAdd_ok_imp hs.1
  have hlin := bAdd_ok_imp hrhs.1
  have ha := bAdd_ok_imp hlin.2
  have hm_a0 := bMul_ok_imp ha.1
  have hm_a1 := bMul_ok_imp ha.2
  have he01 := bAdd_ok_imp hrhs.2
  have he0 := bAdd_ok_imp he01.1
  have he1 := bAdd_ok_imp he01.2
  have hm_e0A := bMul_ok_imp he0.1
  have hm_e0B := bMul_ok_imp he0.2
  have hm_e0A2 := bMul_ok_imp hm_e0A.2
  have hm_e0B2 := bMul_ok_imp hm_e0B.2
  have hm_e1A := bMul_ok_imp he1.1
  have hm_e1B := bMul_ok_imp he1.2
  have hs_e1A := bSub_ok_imp hm_e1A.2
  have hs_e1B := bSub_ok_imp hm_e1B.2
  have htan := bAdd_ok_imp hs.2
  have hm_tan := bMul_ok_imp htan.2
  have hc0_c := bOfRatQ_sound hm_a0.2
  have hc1_c := bOfRatQ_sound hm_a1.2
  have h1c1_c : (bOfRatQ (1 - c1)).contains (1 - (c1 : ℝ)) := by
    simpa using bOfRatQ_sound hs_e1B.2
  have hu1A := bEvalU_point_sound B hTh ht2 hc1_0 hs_e1A.1
  have hu1B : (bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ (1 - c1))).contains
      (evalUBasis B ρ (1 - (c1 : ℝ))) := by
    simpa using bEvalU_point_sound B hTh ht2 (by push_cast; linarith) hs_e1B.1
  have hlin_c := bAdd_sound (bOfRatQ_sound hlin.1)
    (bAdd_sound (bMul_sound (bOfRatQ_sound hm_a0.1) hc0_c ha.1)
      (bMul_sound (bOfRatQ_sound hm_a1.1) hc1_c ha.2) hlin.2) hrhs.1
  have hp_c : (bOfRatQ (pMin - 1)).contains ((pMin : ℝ) - 1) := by
    simpa using bOfRatQ_sound hm_e0A2.2
  have hu1Hi_c : (bOfRatQ (1 - u1Hi)).contains (1 - (u1Hi : ℝ)) := by
    simpa using bOfRatQ_sound hm_e0B2.2
  have he0_c := bAdd_sound
    (bMul_sound (bOfRatQ_sound hm_e0A.1) (bMul_sound hc0_c hp_c hm_e0A.2) he0.1)
    (bMul_sound (bOfRatQ_sound hm_e0B.1) (bMul_sound hc0_c hu1Hi_c hm_e0B.2) he0.2) he01.1
  have he1_c := bAdd_sound
    (bMul_sound (bOfRatQ_sound hm_e1A.1) (bSub_sound hu1A hc1_c hm_e1A.2) he1.1)
    (bMul_sound (bOfRatQ_sound hm_e1B.1) (bSub_sound hu1B h1c1_c hm_e1B.2) he1.2) he01.2
  have hrhs_c := bAdd_sound hlin_c (bAdd_sound he0_c he1_c hrhs.2) hs.1
  have hmDiff_c : (bOfRatQ ((c0 + c1) / 2 - m0Q)).contains (((c0 : ℝ) + (c1 : ℝ)) / 2 - (m0Q : ℝ)) := by
    simpa using bOfRatQ_sound hm_tan.2
  have htan_c := bAdd_sound hbu0 (bMul_sound hbu0' hmDiff_c htan.2) hs.2
  have hsub_c := bSub_sound hrhs_c htan_c hm_ok
  unfold smallCPDivCMargin smallCPDivCMarginR DualVec7.toR
  convert hsub_c using 1
  ring

private lemma smallCPDivC_cornerCheck_ok_imp
    {B : MidRhoBasis} {bTh : List Ball48} {bt2 bu0 bu0' : Ball48}
    {m0 pMin u1Hi : ℚ} {dv : DualVec7} {strict : Bool} {c0 c1 : ℚ}
    (h : smallCPDivC_cornerCheck B bTh bt2 bu0 bu0' m0 pMin u1Hi dv strict c0 c1 = true) :
    (smallCPDivC_cornerMargin_b B bTh bt2 bu0 bu0' m0 pMin u1Hi dv c0 c1).ok = true := by
  unfold smallCPDivC_cornerCheck at h
  cases strict
  · exact bIsNonneg_ok_imp h
  · exact bIsPos_ok_imp h

private lemma smallCPDivC_cornerCheck_sound
    (B : MidRhoBasis) {bTh : List Ball48} {bt2 bu0 bu0' : Ball48}
    {ρ : ℝ} {m0Q pMin u1Hi c0 c1 : ℚ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hbu0 : bu0.contains (evalUBasis B ρ (m0Q : ℝ)))
    (hbu0' : bu0'.contains (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (m0Q : ℝ)))
    (hc1_0 : 0 ≤ (c1 : ℝ)) (hc1_1 : (c1 : ℝ) ≤ 1)
    (dv : DualVec7) (strict : Bool)
    (hm : smallCPDivC_cornerCheck B bTh bt2 bu0 bu0' m0Q pMin u1Hi dv strict c0 c1 = true) :
    if strict then 0 < smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv (c0 : ℝ) (c1 : ℝ)
    else 0 ≤ smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv (c0 : ℝ) (c1 : ℝ) := by
  have hc := smallCPDivC_cornerMargin_b_sound B hTh ht2 hbu0 hbu0' hc1_0 hc1_1 dv
    (smallCPDivC_cornerCheck_ok_imp hm)
  unfold smallCPDivC_cornerCheck at hm
  dsimp only at hm
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
    exact bIsNonneg_sound hm hc
  · simp only [↓reduceIte] at hm ⊢
    exact bIsPos_sound hm hc

private lemma smallCPDivC_corners4Check_sound
    (B : MidRhoBasis) (bTh : List Ball48) (bt2 bu0 bu0' : Ball48)
    (m0Q pMin u1Hi δ₀ c1aQ c1bQ : ℚ) (dv : DualVec7) (strict : Bool)
    {ρ : ℝ} (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hbu0_eq : bu0 = bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ m0Q))
    (hbu0'_eq : bu0' = bEvalU'OfT2 B.powers B.mMax bTh bt2 (bOfRatQ m0Q))
    (hm0_nn : 0 ≤ (m0Q : ℝ))
    (hc1a0 : 0 ≤ (c1aQ : ℝ)) (hc1a1 : (c1aQ : ℝ) ≤ 1)
    (hc1b0 : 0 ≤ (c1bQ : ℝ)) (hc1b1 : (c1bQ : ℝ) ≤ 1)
    (hok : smallCPDivC_corners4Check B bTh bt2 bu0 bu0' m0Q pMin u1Hi δ₀ c1aQ c1bQ dv strict = true) :
    (if strict then 0 < smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv 0 (c1aQ : ℝ)
     else 0 ≤ smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv 0 (c1aQ : ℝ)) ∧
    (if strict then 0 < smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv 0 (c1bQ : ℝ)
     else 0 ≤ smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv 0 (c1bQ : ℝ)) ∧
    (if strict then 0 < smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv (δ₀ : ℝ) (c1aQ : ℝ)
     else 0 ≤ smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv (δ₀ : ℝ) (c1aQ : ℝ)) ∧
    (if strict then 0 < smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv (δ₀ : ℝ) (c1bQ : ℝ)
     else 0 ≤ smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv (δ₀ : ℝ) (c1bQ : ℝ)) := by
  unfold smallCPDivC_corners4Check at hok
  have hc3 := (Bool.and_eq_true _ _).mp hok
  have hc2 := (Bool.and_eq_true _ _).mp hc3.1
  have hc1 := (Bool.and_eq_true _ _).mp hc2.1
  have hm0_ok := smallCPDivC_cornerCheck_ok_imp hc1.1
  have hbu0_ok : (bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ m0Q)).ok = true := by
    unfold smallCPDivC_cornerMargin_b at hm0_ok
    exact hbu0_eq ▸ (bAdd_ok_imp (bSub_ok_imp hm0_ok).2).1
  have hbu0'_ok : (bEvalU'OfT2 B.powers B.mMax bTh bt2 (bOfRatQ m0Q)).ok = true := by
    unfold smallCPDivC_cornerMargin_b at hm0_ok
    exact hbu0'_eq ▸ (bMul_ok_imp (bAdd_ok_imp (bSub_ok_imp hm0_ok).2).2).1
  have hbu0 : bu0.contains (evalUBasis B ρ (m0Q : ℝ)) := by
    rw [hbu0_eq]; exact bEvalU_point_sound B hTh ht2 hm0_nn hbu0_ok
  have hbu0' : bu0'.contains (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (m0Q : ℝ)) := by
    rw [hbu0'_eq]; exact bEvalU'_point_sound B hTh ht2 hm0_nn hbu0'_ok
  have h0a := smallCPDivC_cornerCheck_sound B hTh ht2 hbu0 hbu0' hc1a0 hc1a1 dv strict hc1.1
  have h0b := smallCPDivC_cornerCheck_sound B hTh ht2 hbu0 hbu0' hc1b0 hc1b1 dv strict hc1.2
  have hda := smallCPDivC_cornerCheck_sound B hTh ht2 hbu0 hbu0' hc1a0 hc1a1 dv strict hc2.2
  have hdb := smallCPDivC_cornerCheck_sound B hTh ht2 hbu0 hbu0' hc1b0 hc1b1 dv strict hc3.2
  push_cast at h0a h0b hda hdb
  exact ⟨h0a, h0b, hda, hdb⟩

private lemma smallCPDivC_corners4Check_at_sound
    (B : MidRhoBasis) (rBox : RatInterval) (bTh : List Ball48)
    (m0Q pMin u1Hi δ₀ c1aQ c1bQ : ℚ) (dv : DualVec7) (strict : Bool)
    {ρ : ℝ} (hband : B.rhoLoR < B.rhoHiR) (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hbTh : bTh.all (·.ok) = true) (hbTh_eq : bTh = B.thetaBall rBox)
    (hm0_nn : 0 ≤ (m0Q : ℝ))
    (hc1a0 : 0 ≤ (c1aQ : ℝ)) (hc1a1 : (c1aQ : ℝ) ≤ 1)
    (hc1b0 : 0 ≤ (c1bQ : ℝ)) (hc1b1 : (c1bQ : ℝ) ≤ 1)
    (hok : smallCPDivC_corners4Check_at B rBox bTh m0Q pMin u1Hi δ₀ c1aQ c1bQ dv strict = true) :
    (if strict then 0 < smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv 0 (c1aQ : ℝ)
     else 0 ≤ smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv 0 (c1aQ : ℝ)) ∧
    (if strict then 0 < smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv 0 (c1bQ : ℝ)
     else 0 ≤ smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv 0 (c1bQ : ℝ)) ∧
    (if strict then 0 < smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv (δ₀ : ℝ) (c1aQ : ℝ)
     else 0 ≤ smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv (δ₀ : ℝ) (c1aQ : ℝ)) ∧
    (if strict then 0 < smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv (δ₀ : ℝ) (c1bQ : ℝ)
     else 0 ≤ smallCPDivCMargin B ρ (m0Q : ℝ) (pMin : ℝ) (u1Hi : ℝ) dv (δ₀ : ℝ) (c1bQ : ℝ)) := by
  unfold smallCPDivC_corners4Check_at at hok
  have hm0_ok := smallCPDivC_cornerCheck_ok_imp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hok).1).1).1
  have hbu0_ok : (bEvalUOfT2 B.powers B.mMax bTh
      (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)) (bOfRatQ m0Q)).ok = true := by
    unfold smallCPDivC_cornerMargin_b at hm0_ok
    exact (bAdd_ok_imp (bSub_ok_imp hm0_ok).2).1
  have hbt2_ok : (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)).ok = true :=
    bEvalUOfT2_bt2_ok hbu0_ok
  have hbH_ok : (bHRho rBox.toBall).ok = true := bEvalUT2_bH_ok hbt2_ok
  have hr_ok : rBox.toBall.ok = true := bHRho_r_ok hbH_ok
  have hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ) :=
    hbTh_eq ▸ thetaEnclosure_sound B rBox hρ_mem hband (hbTh_eq ▸ hbTh)
  have hH : (bHRho rBox.toBall).contains (hRho ρ) :=
    bHRho_sound (rBox.toBall_sound hρ_mem hr_ok) hρ_abs hbH_ok
  have ht2 : (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)).contains
      (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) :=
    bEvalUT2_sound B.powers B.mMax hTh hH hbt2_ok
  exact smallCPDivC_corners4Check_sound B bTh _ _ _ m0Q pMin u1Hi δ₀ c1aQ c1bQ dv strict
    hTh ht2 rfl rfl hm0_nn hc1a0 hc1a1 hc1b0 hc1b1 hok

private lemma bPDivC_bH_ok {powers : List (ℕ × ℕ)} {mMax : ℕ}
    {bTh : List Ball48} {bH bc : Ball48}
    (h : (bPDivC powers mMax bTh bH bc).ok = true) : bH.ok = true := by
  unfold bPDivC bPDivCOfT2 at h
  exact bEvalUT2_bH_ok (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp h).1).2).1

private lemma smallCPDivCMargin_ge_four_corners
    {U : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc 0 1) U)
    (dv : DualVec7R) (he1A : 0 ≤ dv.e1A) (he1B : 0 ≤ dv.e1B)
    {m0 u0 u0' pMin u1Hi δ₀ c1a c1b c0 c1 : ℝ}
    (hδ0_pos : 0 < δ₀) (hc1a0 : 0 ≤ c1a) (hc1ab : c1a ≤ c1b) (hc1b1 : c1b ≤ 1)
    (_hc0_0 : 0 ≤ c0) (_hc0_hi : c0 ≤ δ₀) (hc1_lo : c1a ≤ c1) (hc1_hi : c1 ≤ c1b) :
    let t0 := c0 / δ₀
    let t1 := if c1a = c1b then 0 else (c1 - c1a) / (c1b - c1a)
    (1 - t0) * (1 - t1) * smallCPDivCMarginR U dv m0 u0 u0' pMin u1Hi 0 c1a +
      (1 - t0) * t1 * smallCPDivCMarginR U dv m0 u0 u0' pMin u1Hi 0 c1b +
      t0 * (1 - t1) * smallCPDivCMarginR U dv m0 u0 u0' pMin u1Hi δ₀ c1a +
      t0 * t1 * smallCPDivCMarginR U dv m0 u0 u0' pMin u1Hi δ₀ c1b ≤
      smallCPDivCMarginR U dv m0 u0 u0' pMin u1Hi c0 c1 := by
  intro t0 t1
  have hc0_eq : c0 = (1 - t0) * 0 + t0 * δ₀ := by
    dsimp [t0]; field_simp [hδ0_pos.ne']; ring
  have ht1 : 0 ≤ t1 ∧ t1 ≤ 1 ∧ c1 = (1 - t1) * c1a + t1 * c1b := by
    by_cases h : c1a = c1b
    · subst h; have : c1 = c1a := le_antisymm hc1_hi hc1_lo; subst this; simp [t1]
    · have hlt : c1a < c1b := lt_of_le_of_ne hc1ab h
      have hden : 0 < c1b - c1a := sub_pos.mpr hlt
      have ht : t1 = (c1 - c1a) / (c1b - c1a) := by simp [t1, h]
      exact ⟨by rw [ht]; exact div_nonneg (sub_nonneg.mpr hc1_lo) hden.le,
        by rw [ht]; exact (div_le_one hden).mpr (by linarith),
        by rw [ht]; field_simp [hden.ne']; ring⟩
  have h1t1 : 0 ≤ 1 - t1 := sub_nonneg.mpr ht1.2.1
  have hc1a_mem : c1a ∈ Set.Icc (0 : ℝ) 1 := ⟨hc1a0, le_trans hc1ab hc1b1⟩
  have hc1b_mem : c1b ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hc1a0 hc1ab, hc1b1⟩
  have h1c1a_mem : 1 - c1a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc1a_mem.2], by linarith [hc1a_mem.1]⟩
  have h1c1b_mem : 1 - c1b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc1b_mem.2], by linarith [hc1b_mem.1]⟩
  have hU_c1 : (1 - t1) * U c1a + t1 * U c1b ≤ U c1 := by
    have h := hconc.2 hc1a_mem hc1b_mem h1t1 ht1.1 (by ring)
    simpa [smul_eq_mul, ← ht1.2.2] using h
  have hU_1c1 : (1 - t1) * U (1 - c1a) + t1 * U (1 - c1b) ≤ U (1 - c1) := by
    have h := hconc.2 h1c1a_mem h1c1b_mem h1t1 ht1.1 (by ring)
    have hid : (1 - t1) * (1 - c1a) + t1 * (1 - c1b) = 1 - c1 := by rw [ht1.2.2]; ring
    simpa [smul_eq_mul, hid] using h
  unfold smallCPDivCMarginR
  have hw1A := mul_le_mul_of_nonneg_left hU_c1 he1A
  have hw1B := mul_le_mul_of_nonneg_left hU_1c1 he1B
  have hlin :
      (1 - t0) * (1 - t1) * (dv.b + dv.a0 * 0 + dv.a1 * c1a +
        dv.e0A * (0 * (pMin - 1)) + dv.e0B * (0 * (1 - u1Hi)) +
        dv.e1A * (U c1a - c1a) + dv.e1B * (U (1 - c1a) - (1 - c1a)) -
        (u0 + u0' * ((0 + c1a) / 2 - m0))) +
      (1 - t0) * t1 * (dv.b + dv.a0 * 0 + dv.a1 * c1b +
        dv.e0A * (0 * (pMin - 1)) + dv.e0B * (0 * (1 - u1Hi)) +
        dv.e1A * (U c1b - c1b) + dv.e1B * (U (1 - c1b) - (1 - c1b)) -
        (u0 + u0' * ((0 + c1b) / 2 - m0))) +
      t0 * (1 - t1) * (dv.b + dv.a0 * δ₀ + dv.a1 * c1a +
        dv.e0A * (δ₀ * (pMin - 1)) + dv.e0B * (δ₀ * (1 - u1Hi)) +
        dv.e1A * (U c1a - c1a) + dv.e1B * (U (1 - c1a) - (1 - c1a)) -
        (u0 + u0' * ((δ₀ + c1a) / 2 - m0))) +
      t0 * t1 * (dv.b + dv.a0 * δ₀ + dv.a1 * c1b +
        dv.e0A * (δ₀ * (pMin - 1)) + dv.e0B * (δ₀ * (1 - u1Hi)) +
        dv.e1A * (U c1b - c1b) + dv.e1B * (U (1 - c1b) - (1 - c1b)) -
        (u0 + u0' * ((δ₀ + c1b) / 2 - m0))) =
      dv.b + dv.a0 * c0 + dv.a1 * c1 +
      dv.e0A * (c0 * (pMin - 1)) + dv.e0B * (c0 * (1 - u1Hi)) +
      dv.e1A * (((1 - t1) * U c1a + t1 * U c1b) - c1) +
      dv.e1B * (((1 - t1) * U (1 - c1a) + t1 * U (1 - c1b)) - (1 - c1)) -
      (u0 + u0' * ((c0 + c1) / 2 - m0)) := by
    rw [hc0_eq, ht1.2.2]; ring
  rw [hlin]
  linarith only [hw1A, hw1B]

/-- **(D4) Small-`c₀` `pDivC` Collar Check (`smallCPDivC_collar_ok`)**:
    Certifies `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict` on `[0, δ₀] × [c₁a, c₁b]`
    (touching `c₀ = 0`!) using `bPDivC_div_sound` (`U(c₀) - c₀ ≥ c₀ * (pMin - 1)`)
    plus `U(1 - c₀) ≥ 1 - u1Hi * c₀` and tangent-relaxed concavity in `c₁`. -/
def smallCPDivC_collar_ok (B : MidRhoBasis) (rBox c₁Box : RatInterval)
    (δ₀ pMin u1Hi : ℚ) (dv : DualVec7) (strict : Bool) : Bool :=
  let c0Box : RatInterval := { loN := 0, loD := 1, hiN := δ₀.num, hiD := δ₀.den }
  let c1mδ0 : RatInterval := { loN := (1 - δ₀).num, loD := (1 - δ₀).den, hiN := (1 - δ₀).num, hiD := (1 - δ₀).den }
  let c1a := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
  let c1b := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
  let m0 := (δ₀ / 2 + (c1a + c1b) / 2) / 2
  if !(dualVec7_e_nonneg dv &&
      !(Nat.beq c₁Box.loD 0) && !(Nat.beq c₁Box.hiD 0) &&
      decide (0 < δ₀ ∧ δ₀ < 1 ∧ 0 ≤ c1a ∧ c1a ≤ c1b ∧ c1b ≤ 1 ∧ 0 < m0 ∧ m0 < 1))
  then false
  else
    let bTh := B.thetaBall rBox
    if !(bTh.all (·.ok) && rBox.toBall.ok && c0Box.toBall.ok) then false
    else
      let bH := bHRho rBox.toBall
      let bp := bPDivC B.powers B.mMax bTh bH c0Box.toBall
      bIsPos (bSub bp (bOfRatQ pMin)) &&
        evalU'Bounds_ok B rBox c1mδ0 (-1000) u1Hi &&
        smallCPDivC_corners4Check_at B rBox bTh m0 pMin u1Hi δ₀ c1a c1b dv strict

/-- **(D4') Soundness of `smallCPDivC_collar_ok` via `bPDivC_div_sound`**. -/
theorem smallCPDivC_collar_sound
    (B : MidRhoBasis) (rBox c₁Box : RatInterval)
    (δ₀ pMin u1Hi : ℚ) (dv : DualVec7) (strict : Bool)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hok : smallCPDivC_collar_ok B rBox c₁Box δ₀ pMin u1Hi dv strict = true)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hc₀_0 : 0 ≤ c₀) (hc₀_hi : c₀ ≤ (δ₀ : ℝ))
    (hc₁_mem : c₁Box.mem c₁)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK ρ u v) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold smallCPDivC_collar_ok at hok
  dsimp only at hok
  set c0Box : RatInterval := { loN := 0, loD := 1, hiN := δ₀.num, hiD := δ₀.den }
  set c1mδ0 : RatInterval := { loN := (1 - δ₀).num, loD := (1 - δ₀).den, hiN := (1 - δ₀).num, hiD := (1 - δ₀).den }
  set c1aQ : ℚ := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
  set c1bQ : ℚ := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
  set m0Q : ℚ := (δ₀ / 2 + (c1aQ + c1bQ) / 2) / 2
  set hdr := dualVec7_e_nonneg dv &&
      !(Nat.beq c₁Box.loD 0) && !(Nat.beq c₁Box.hiD 0) &&
      decide (0 < δ₀ ∧ δ₀ < 1 ∧ 0 ≤ c1aQ ∧ c1aQ ≤ c1bQ ∧ c1bQ ≤ 1 ∧ 0 < m0Q ∧ m0Q < 1)
  cases hhdr : hdr
  · simp [hhdr] at hok
  · simp only [hdr, hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hd3 := (Bool.and_eq_true _ _).mp hhdr
    have hd2 := (Bool.and_eq_true _ _).mp hd3.1
    have hd1 := (Bool.and_eq_true _ _).mp hd2.1
    have he_nn := dualVec7_e_nonneg_sound hd1.1
    have hbds := of_decide_eq_true hd3.2
    have hδ0_pos : (0 : ℝ) < (δ₀ : ℝ) := by exact_mod_cast hbds.1
    have hδ0_lt1 : (δ₀ : ℝ) < 1 := by exact_mod_cast hbds.2.1
    have hc1a0 : (0 : ℝ) ≤ (c1aQ : ℝ) := by exact_mod_cast hbds.2.2.1
    have hc1ab : (c1aQ : ℝ) ≤ (c1bQ : ℝ) := by exact_mod_cast hbds.2.2.2.1
    have hc1b1 : (c1bQ : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.2.2.1
    have hm0_pos : (0 : ℝ) < (m0Q : ℝ) := by exact_mod_cast hbds.2.2.2.2.2.1
    have hm0_lt1 : (m0Q : ℝ) < 1 := by exact_mod_cast hbds.2.2.2.2.2.2
    set bTh := B.thetaBall rBox
    set cond2 := bTh.all (·.ok) && rBox.toBall.ok && c0Box.toBall.ok
    cases hcond2 : cond2
    · simp [cond2, hcond2] at hok
    · simp only [cond2, hcond2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hc2 := (Bool.and_eq_true _ _).mp hok
      have hc1 := (Bool.and_eq_true _ _).mp hc2.1
      have hcond2_1 := (Bool.and_eq_true _ _).mp hcond2
      have hcond2_0 := (Bool.and_eq_true _ _).mp hcond2_1.1
      have hbTh_ok : bTh.all (·.ok) = true := hcond2_0.1
      have hr_ok : rBox.toBall.ok = true := hcond2_0.2
      have hc0_ok : c0Box.toBall.ok = true := hcond2_1.2
      have hbp_sub_ok : (bSub (bPDivC B.powers B.mMax bTh (bHRho rBox.toBall) c0Box.toBall) (bOfRatQ pMin)).ok = true :=
        bIsPos_ok_imp hc1.1
      have hbp_ok := (bSub_ok_imp hbp_sub_ok).1
      have hbH_ok : (bHRho rBox.toBall).ok = true := bPDivC_bH_ok hbp_ok
      have hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ) :=
        thetaEnclosure_sound B rBox hρ_mem hband hbTh_ok
      have hH : (bHRho rBox.toBall).contains (hRho ρ) :=
        bHRho_sound (rBox.toBall_sound hρ_mem hr_ok) hρ_abs hbH_ok
      have hc0_mem : c0Box.mem c₀ := by
        unfold RatInterval.mem; dsimp [c0Box]; rw [← Rat.cast_def]; push_cast
        exact ⟨by linarith only [hc₀_0], hc₀_hi⟩
      have hU_c0_lb : c₀ * ((pMin : ℝ) - 1) ≤ evalUBasis B ρ c₀ - c₀ := by
        rcases eq_or_lt_of_le hc₀_0 with rfl | hc0_pos
        · simp [evalUBasis_zero B hq ρ]
        · have hc0_b := c0Box.toBall_sound hc0_mem hc0_ok
          have hdiv_c := bPDivC_div_sound B.powers B.mMax hTh hH hc0_b hc0_pos hbp_ok
          have hpos := bIsPos_sound hc1.1 (bSub_sound hdiv_c (bOfRatQ_sound (bSub_ok_imp hbp_sub_ok).2) hbp_sub_ok)
          change 0 < evalUBasis B ρ c₀ / c₀ - ↑pMin at hpos
          have heq : evalUBasis B ρ c₀ - c₀ = c₀ * (evalUBasis B ρ c₀ / c₀ - 1) := by
            field_simp [hc0_pos.ne']
          rw [heq]
          exact mul_le_mul_of_nonneg_left (by linarith only [hpos]) hc₀_0
      have h1m0_mem : c1mδ0.mem (1 - (δ₀ : ℝ)) := by
        unfold RatInterval.mem; dsimp [c1mδ0]; rw [← Rat.cast_def]; push_cast; exact ⟨le_rfl, le_rfl⟩
      have hu1m0 := evalU'Bounds_sound B rBox c1mδ0 (-1000) u1Hi hc1.2 hband hρ_mem hρ_abs
        h1m0_mem (by linarith only [hδ0_lt1])
      have hU_1c0_lb : c₀ * (1 - (u1Hi : ℝ)) ≤ evalUBasis B ρ (1 - c₀) - (1 - c₀) := by
        have h := evalUBasis_one_sub_ge_of_deriv_ub B rBox hconc_ok hq hband hρ_mem hρ_abs
          hδ0_pos hδ0_lt1 hc₀_0 hc₀_hi hu1m0.2.le
        linarith only [h]
      rcases smallCPDivC_corners4Check_at_sound B rBox bTh m0Q pMin u1Hi δ₀ c1aQ c1bQ dv strict
          hband hρ_mem hρ_abs hbTh_ok rfl hm0_pos.le hc1a0 (le_trans hc1ab hc1b1)
          (le_trans hc1a0 hc1ab) hc1b1 hc2.2 with
        ⟨h0a, h0b, hda, hdb⟩
      have hconc := (concav512_strictConcaveOn_Icc B rBox hconc_ok hq hband hρ_mem hρ_abs).concaveOn
      have hc1_bds : (c1aQ : ℝ) ≤ c₁ ∧ c₁ ≤ (c1bQ : ℝ) := by
        unfold RatInterval.mem at hc₁_mem
        dsimp [c1aQ, c1bQ]; push_cast; exact hc₁_mem
      set u0 := evalUBasis B ρ (m0Q : ℝ)
      set u0' := evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (m0Q : ℝ)
      have hM_comb := smallCPDivCMargin_ge_four_corners hconc dv.toR he_nn.2.2.1 he_nn.2.2.2
        (m0 := (m0Q : ℝ)) (u0 := u0) (u0' := u0') (pMin := (pMin : ℝ)) (u1Hi := (u1Hi : ℝ))
        hδ0_pos hc1a0 hc1ab hc1b1 hc₀_0 hc₀_hi hc1_bds.1 hc1_bds.2
      dsimp only at hM_comb
      set t0 := c₀ / (δ₀ : ℝ)
      have ht0_0 : 0 ≤ t0 := div_nonneg hc₀_0 hδ0_pos.le
      have ht0_1 : t0 ≤ 1 := (div_le_one hδ0_pos).mpr hc₀_hi
      set t1 := if (c1aQ : ℝ) = (c1bQ : ℝ) then 0 else (c₁ - (c1aQ : ℝ)) / ((c1bQ : ℝ) - (c1aQ : ℝ))
      have ht1_0 : 0 ≤ t1 := by
        dsimp [t1]; split_ifs with h
        · exact le_rfl
        · exact div_nonneg (sub_nonneg.mpr hc1_bds.1) (sub_pos.mpr (lt_of_le_of_ne hc1ab h)).le
      have ht1_1 : t1 ≤ 1 := by
        dsimp [t1]; split_ifs with h
        · norm_num
        · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hc1ab h))).mpr (by linarith only [hc1_bds.2])
      have hM_le_obj : smallCPDivCMarginR (evalUBasis B ρ) dv.toR (m0Q : ℝ) u0 u0'
          (pMin : ℝ) (u1Hi : ℝ) c₀ c₁ ≤
          dualObjR (evalUBasis B ρ) dv.toR c₀ c₁ - evalUBasis B ρ ((c₀ + c₁) / 2) := by
        have h0A := mul_le_mul_of_nonneg_left hU_c0_lb he_nn.1
        have h0B := mul_le_mul_of_nonneg_left hU_1c0_lb he_nn.2.1
        have hm_0 : 0 ≤ (c₀ + c₁) / 2 := by linarith only [hc₀_0, hc1a0, hc1_bds.1]
        have hm_1 : (c₀ + c₁) / 2 ≤ 1 := by linarith only [hc₀_hi, hδ0_lt1, hc1b1, hc1_bds.2]
        have htan := evalUBasis_tangent B rBox hconc_ok hq hband hρ_mem hρ_abs hm0_pos hm0_lt1 hm_0 hm_1
        unfold dualObjR smallCPDivCMarginR DualVec7.toR
        dsimp [u0, u0']
        linarith only [h0A, h0B, htan]
      refine bellmanDualCert_of_dualVec7R dv.toR he_nn.1 he_nn.2.1 he_nn.2.2.1 he_nn.2.2.2
        (fun u v hu0 huv hv1 => by simpa [dualEvalR_toR] using hfeas u v hu0 huv hv1) ?_
      exact margin_blend_four_corners ht0_0 ht0_1 ht1_0 ht1_1 hM_comb hM_le_obj strict h0a h0b hda hdb

end AnalyticCollarsAndAntiCorner

/-! ### (E) Quadratic Diagonal Collar (`diagQuadCollar_ok`) -/

section DiagQuadCollar

private def bMaxZero (b : Ball48) : Ball48 :=
  if bIsNonneg b then b
  else if bIsNonneg (bNeg b) then b0
  else bHull b0 b

private lemma bMaxZero_ok_imp {b : Ball48} (h : (bMaxZero b).ok = true) : b.ok = true := by
  unfold bMaxZero at h
  split_ifs at h with h1 h2
  · exact bIsNonneg_ok_imp h1
  · exact bNeg_ok_imp (bIsNonneg_ok_imp h2)
  · exact (bHull_ok_imp h).2.1

private lemma bMaxZero_sound {b : Ball48} {x : ℝ}
    (hx : b.contains x) (hok : (bMaxZero b).ok = true) :
    (bMaxZero b).contains (max 0 x) := by
  unfold bMaxZero at hok ⊢
  split_ifs at hok ⊢ with h1 h2
  · rwa [max_eq_right (bIsNonneg_sound h1 hx)]
  · have hneg : 0 ≤ -x := bIsNonneg_sound h2 (bNeg_sound hx (bIsNonneg_ok_imp h2))
    rw [max_eq_left (by linarith only [hneg])]
    exact b0_sound
  · rcases le_or_gt 0 x with hnn | hlt
    · rw [max_eq_right hnn]
      exact bHull_sound_right hx hok
    · rw [max_eq_left hlt.le]
      exact bHull_sound_left b0_sound hok

private def dualVec7ScaleAdd (dv₀ dv₁ dv₂ : DualVec7) (d : ℚ) : DualVec7 :=
  { b := dv₀.b + d * dv₁.b + d * d * dv₂.b,
    a0 := dv₀.a0 + d * dv₁.a0 + d * d * dv₂.a0,
    a1 := dv₀.a1 + d * dv₁.a1 + d * d * dv₂.a1,
    e0A := dv₀.e0A + d * dv₁.e0A + d * d * dv₂.e0A,
    e0B := dv₀.e0B + d * dv₁.e0B + d * d * dv₂.e0B,
    e1A := dv₀.e1A + d * dv₁.e1A + d * d * dv₂.e1A,
    e1B := dv₀.e1B + d * dv₁.e1B + d * d * dv₂.e1B }

private lemma dualVec7ScaleAdd_toR (dv₀ dv₁ dv₂ : DualVec7) (d : ℚ) :
    (dualVec7ScaleAdd dv₀ dv₁ dv₂ d).toR =
      diagQuadDual dv₀.toR dv₁.toR dv₂.toR (d : ℝ) := by
  unfold dualVec7ScaleAdd diagQuadDual DualVec7R.add DualVec7R.smul DualVec7.toR
  congr 1 <;> push_cast <;> ring

private def dv0DiagBaseCheck (dv₀ : DualVec7) : Bool :=
  decide (dv₀.b = 0 ∧ dv₀.e0B = 0 ∧ dv₀.e1B = 0 ∧
    dv₀.a0 = 1 / 2 ∧ dv₀.a1 = 1 / 2 ∧ dv₀.e0A = 1 / 2 ∧ dv₀.e1A = 1 / 2)

private lemma dv0DiagBaseCheck_sound {dv₀ : DualVec7} (hok : dv0DiagBaseCheck dv₀ = true)
    {u v : ℝ} (_hu0 : 0 ≤ u) (_huv : u ≤ v) (_hv1 : v ≤ 1) :
    dualEval dv₀ u v ≤ (Real.sqrt u + Real.sqrt v) / 2 := by
  have hq := of_decide_eq_true hok
  have hb : (dv₀.b : ℝ) = 0 := by exact_mod_cast hq.1
  have he0B : (dv₀.e0B : ℝ) = 0 := by exact_mod_cast hq.2.1
  have he1B : (dv₀.e1B : ℝ) = 0 := by exact_mod_cast hq.2.2.1
  have ha0 : (dv₀.a0 : ℝ) = 1 / 2 := by
    have h : ((dv₀.a0 : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq.2.2.2.1
    push_cast at h; exact h
  have ha1 : (dv₀.a1 : ℝ) = 1 / 2 := by
    have h : ((dv₀.a1 : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq.2.2.2.2.1
    push_cast at h; exact h
  have he0A : (dv₀.e0A : ℝ) = 1 / 2 := by
    have h : ((dv₀.e0A : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq.2.2.2.2.2.1
    push_cast at h; exact h
  have he1A : (dv₀.e1A : ℝ) = 1 / 2 := by
    have h : ((dv₀.e1A : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq.2.2.2.2.2.2
    push_cast at h; exact h
  unfold dualEval
  rw [hb, he0B, he1B, ha0, ha1, he0A, he1A]
  linarith

private def dv1DiagSkewCheck (dv₁ : DualVec7) : Bool :=
  decide (dv₁.b = 0 ∧ dv₁.e0B = 0 ∧ dv₁.e1B = 0 ∧
    dv₁.a0 + dv₁.a1 = 0 ∧ dv₁.e0A + dv₁.e1A = 0)

private lemma dv1DiagSkewCheck_sound {dv₁ : DualVec7} (hok : dv1DiagSkewCheck dv₁ = true)
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (_hv1 : v ≤ 1) :
    dualEval dv₁ u v ≤
      ((dv₁.e1A : ℝ) + ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) * (Real.sqrt u + Real.sqrt v)) *
        (Real.sqrt v - Real.sqrt u) := by
  have hq := of_decide_eq_true hok
  have hb : (dv₁.b : ℝ) = 0 := by exact_mod_cast hq.1
  have he0B : (dv₁.e0B : ℝ) = 0 := by exact_mod_cast hq.2.1
  have he1B : (dv₁.e1B : ℝ) = 0 := by exact_mod_cast hq.2.2.1
  have ha : (dv₁.a0 : ℝ) = -(dv₁.a1 : ℝ) := by
    have h : ((dv₁.a0 + dv₁.a1 : ℚ) : ℝ) = 0 := by exact_mod_cast hq.2.2.2.1
    push_cast at h; linarith
  have he : (dv₁.e0A : ℝ) = -(dv₁.e1A : ℝ) := by
    have h : ((dv₁.e0A + dv₁.e1A : ℚ) : ℝ) = 0 := by exact_mod_cast hq.2.2.2.2
    push_cast at h; linarith
  have hv0 : 0 ≤ v := le_trans hu0 huv
  have hvu_sq : v - u = (Real.sqrt v - Real.sqrt u) * (Real.sqrt u + Real.sqrt v) := by
    have h1 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0
    have h2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0
    linarith [show Real.sqrt v ^ 2 - Real.sqrt u ^ 2 =
      (Real.sqrt v - Real.sqrt u) * (Real.sqrt u + Real.sqrt v) by ring]
  have hid : (dv₁.a0 : ℝ) * u + (dv₁.a1 : ℝ) * v +
      (dv₁.e0A : ℝ) * (Real.sqrt u - u) + (dv₁.e1A : ℝ) * (Real.sqrt v - v) =
      ((dv₁.e1A : ℝ) + ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) * (Real.sqrt u + Real.sqrt v)) *
        (Real.sqrt v - Real.sqrt u) := by
    rw [ha, he]
    calc -(dv₁.a1 : ℝ) * u + (dv₁.a1 : ℝ) * v +
          -(dv₁.e1A : ℝ) * (Real.sqrt u - u) + (dv₁.e1A : ℝ) * (Real.sqrt v - v)
        = (dv₁.e1A : ℝ) * (Real.sqrt v - Real.sqrt u) +
            ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) * (v - u) := by ring
      _ = ((dv₁.e1A : ℝ) + ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) * (Real.sqrt u + Real.sqrt v)) *
            (Real.sqrt v - Real.sqrt u) := by rw [hvu_sq]; ring
  unfold dualEval
  rw [hb, he0B, he1B]
  linarith

private def dv2OriginCheck (dv₂ : DualVec7) : Bool :=
  decide (dv₂.b ≤ 0 ∧ dv₂.a0 = dv₂.a1 ∧ dv₂.e0A = dv₂.e1A ∧
    dv₂.e0B = dv₂.e1B ∧ 0 ≤ dv₂.e1B)

private def dvSymmCheck (dv : DualVec7) : Bool :=
  decide (dv.a0 = dv.a1 ∧ dv.e0A = dv.e1A ∧ dv.e0B = dv.e1B)

private def bDualLSymmQuad (dv : DualVec7) (bu bv : Ball48) : Ball48 :=
  let c0 := bOfRatQ (dv.b + 2 * dv.a1)
  let c1 := bOfRatQ (2 * dv.a1 - dv.e1A)
  let c2 := bOfRatQ (dv.e1A - dv.a1)
  let b1mx := bSub b1 (bSqrt bu)
  let b1my := bSub b1 (bSqrt bv)
  let b1mu := bClamp01 (bSub b1 bu)
  let b1mv := bClamp01 (bSub b1 bv)
  let bB := bMul (bOfRatQ dv.e1B)
    (bAdd (bSub (bSqrt b1mu) b1mu) (bSub (bSqrt b1mv) b1mv))
  bAdd (bSub (bSub c0 (bMul c1 (bAdd b1mx b1my)))
    (bMul c2 (bAdd (bSq b1mx) (bSq b1my)))) bB

private lemma bDualLSymmQuad_sound (dv : DualVec7)
    (hsym : dvSymmCheck dv = true)
    {bu bv : Ball48} {u v : ℝ}
    (hu : bu.contains u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : bv.contains v) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hok : (bDualLSymmQuad dv bu bv).ok = true) :
    (bDualLSymmQuad dv bu bv).contains (dualEval dv u v) := by
  have hq := of_decide_eq_true hsym
  have ha_eq : (dv.a0 : ℝ) = (dv.a1 : ℝ) := by exact_mod_cast hq.1
  have heA_eq : (dv.e0A : ℝ) = (dv.e1A : ℝ) := by exact_mod_cast hq.2.1
  have heB_eq : (dv.e0B : ℝ) = (dv.e1B : ℝ) := by exact_mod_cast hq.2.2
  unfold bDualLSymmQuad at hok ⊢
  dsimp only at hok ⊢
  have ha := bAdd_ok_imp hok
  have hs2 := bSub_ok_imp ha.1
  have hs1 := bSub_ok_imp hs2.1
  have hm1 := bMul_ok_imp hs1.2
  have h12 := bAdd_ok_imp hm1.2
  have h1x := bSub_ok_imp h12.1
  have h1y := bSub_ok_imp h12.2
  have hm2 := bMul_ok_imp hs2.2
  have hsq := bAdd_ok_imp hm2.2
  have hmB := bMul_ok_imp ha.2
  have hBa := bAdd_ok_imp hmB.2
  have hBu := bSub_ok_imp hBa.1
  have hBv := bSub_ok_imp hBa.2
  have hc0_c : (bOfRatQ (dv.b + 2 * dv.a1)).contains ((dv.b : ℝ) + 2 * (dv.a1 : ℝ)) := by
    simpa using bOfRatQ_sound hs1.1
  have hc1_c : (bOfRatQ (2 * dv.a1 - dv.e1A)).contains (2 * (dv.a1 : ℝ) - (dv.e1A : ℝ)) := by
    simpa using bOfRatQ_sound hm1.1
  have hc2_c : (bOfRatQ (dv.e1A - dv.a1)).contains ((dv.e1A : ℝ) - (dv.a1 : ℝ)) := by
    simpa using bOfRatQ_sound hm2.1
  have h1mx_c := bSub_sound b1_sound (bSqrt_sound hu h1x.2).2 h12.1
  have h1my_c := bSub_sound b1_sound (bSqrt_sound hv h1y.2).2 h12.2
  have h1mu_c := bClamp01_sound (bSub_sound b1_sound hu (bClamp01_ok_imp' hBu.2))
    (by linarith only [hu1]) (by linarith only [hu0])
  have h1mv_c := bClamp01_sound (bSub_sound b1_sound hv (bClamp01_ok_imp' hBv.2))
    (by linarith only [hv1]) (by linarith only [hv0])
  have hB_c := bMul_sound (bOfRatQ_sound hmB.1)
    (bAdd_sound (bSub_sound (bSqrt_sound h1mu_c hBu.1).2 h1mu_c hBa.1)
      (bSub_sound (bSqrt_sound h1mv_c hBv.1).2 h1mv_c hBa.2) hmB.2) ha.2
  have hres := bAdd_sound
    (bSub_sound
      (bSub_sound hc0_c (bMul_sound hc1_c (bAdd_sound h1mx_c h1my_c hm1.2) hs1.2) hs2.1)
      (bMul_sound hc2_c (bAdd_sound (bSq_sound h1mx_c hsq.1) (bSq_sound h1my_c hsq.2) hm2.2) hs2.2)
      ha.1)
    hB_c hok
  have hx2 : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu0
  have hy2 : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv0
  have h1 : (dv.a1 : ℝ) * u + (dv.e1A : ℝ) * (Real.sqrt u - u) =
      (dv.a1 : ℝ) - (2 * (dv.a1 : ℝ) - (dv.e1A : ℝ)) * (1 - Real.sqrt u) -
        ((dv.e1A : ℝ) - (dv.a1 : ℝ)) * ((1 - Real.sqrt u) * (1 - Real.sqrt u)) := by
    linear_combination ((dv.e1A : ℝ) - (dv.a1 : ℝ)) * hx2
  have h2 : (dv.a1 : ℝ) * v + (dv.e1A : ℝ) * (Real.sqrt v - v) =
      (dv.a1 : ℝ) - (2 * (dv.a1 : ℝ) - (dv.e1A : ℝ)) * (1 - Real.sqrt v) -
        ((dv.e1A : ℝ) - (dv.a1 : ℝ)) * ((1 - Real.sqrt v) * (1 - Real.sqrt v)) := by
    linear_combination ((dv.e1A : ℝ) - (dv.a1 : ℝ)) * hy2
  have heq : dualEval dv u v =
      (((dv.b : ℝ) + 2 * (dv.a1 : ℝ)) -
        (2 * (dv.a1 : ℝ) - (dv.e1A : ℝ)) * ((1 - Real.sqrt u) + (1 - Real.sqrt v)) -
        ((dv.e1A : ℝ) - (dv.a1 : ℝ)) * ((1 - Real.sqrt u) * (1 - Real.sqrt u) +
          (1 - Real.sqrt v) * (1 - Real.sqrt v))) +
      (dv.e1B : ℝ) * ((Real.sqrt (1 - u) - (1 - u)) + (Real.sqrt (1 - v) - (1 - v))) := by
    unfold dualEval
    rw [ha_eq, heA_eq, heB_eq]
    linarith only [h1, h2]
  rw [heq]
  exact hres

private def bUpperClamped01 (b : Ball48) : Ball48 :=
  { mid := Nat.min (O48 + S48) (b.mid + b.rad), rad := 0, ok := b.ok }

private lemma bUpperClamped01_sound {b : Ball48} {v : ℝ}
    (hv : b.contains v) (_hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let v_hi := (((Nat.min (O48 + S48) (b.mid + b.rad) : Nat) : ℝ) - (O48 : ℝ)) / (S48 : ℝ)
    (bUpperClamped01 b).contains v_hi ∧ v ≤ v_hi ∧ v_hi ≤ 1 := by
  have hvS := (Ball48.contains_iff_scaled b v).mp hv
  have hS_pos : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  have hv_le1 : v * (S48 : ℝ) + (O48 : ℝ) ≤ ((O48 + S48 : Nat) : ℝ) := by
    push_cast; nlinarith only [hv1, hS_pos]
  have hv_le2 : v * (S48 : ℝ) + (O48 : ℝ) ≤ ((b.mid + b.rad : Nat) : ℝ) := by
    push_cast; linarith only [hvS.2.2]
  have hv_le_min : v * (S48 : ℝ) + (O48 : ℝ) ≤
      ((Nat.min (O48 + S48) (b.mid + b.rad) : Nat) : ℝ) := by
    rw [Nat.cast_min]; exact le_min hv_le1 hv_le2
  have hmin_le : ((Nat.min (O48 + S48) (b.mid + b.rad) : Nat) : ℝ) ≤
      (O48 : ℝ) + (S48 : ℝ) := by
    have hR : ((Nat.min (O48 + S48) (b.mid + b.rad) : Nat) : ℝ) ≤ ((O48 + S48 : Nat) : ℝ) :=
      Nat.cast_le.mpr (Nat.min_le_left _ _)
    rw [Nat.cast_add] at hR
    exact hR
  dsimp only
  set v_hi := (((Nat.min (O48 + S48) (b.mid + b.rad) : Nat) : ℝ) - (O48 : ℝ)) / (S48 : ℝ)
  have hv_hi_eq : v_hi * (S48 : ℝ) =
      ((Nat.min (O48 + S48) (b.mid + b.rad) : Nat) : ℝ) - (O48 : ℝ) := by
    dsimp [v_hi]; field_simp [hS_pos.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [Ball48.contains_iff_scaled]
    refine ⟨hvS.1, ?_, ?_⟩
    · change ((Nat.min (O48 + S48) (b.mid + b.rad) : Nat) : ℝ) - (O48 : ℝ) - (0 : ℝ) ≤
        v_hi * (S48 : ℝ)
      linarith only [hv_hi_eq]
    · change v_hi * (S48 : ℝ) ≤
        ((Nat.min (O48 + S48) (b.mid + b.rad) : Nat) : ℝ) - (O48 : ℝ) + (0 : ℝ)
      linarith only [hv_hi_eq]
  · have hmul : v * (S48 : ℝ) ≤ v_hi * (S48 : ℝ) := by linarith only [hv_le_min, hv_hi_eq]
    exact le_of_mul_le_mul_right hmul hS_pos
  · have hmul : v_hi * (S48 : ℝ) ≤ 1 * (S48 : ℝ) := by linarith only [hmin_le, hv_hi_eq]
    exact le_of_mul_le_mul_right hmul hS_pos

private lemma bBellmanK_bρ_ok_imp {bρ bu bv : Ball48} (h : (bBellmanK bρ bu bv).ok = true) :
    bρ.ok = true := by
  unfold bBellmanK at h
  exact (bAdd_ok_imp (bDiv_ok_imp (bClamp01_ok_imp' (bMul_ok_imp (bAdd_ok_imp
    (bClamp01_ok_imp' (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp h).1).1))).1).1)).1).2

private lemma bM_diag_sound {dv₁ : DualVec7} {bu' bv' : Ball48} {u v : ℝ}
    (hok : (bAdd (bOfRatQ dv₁.e1A)
      (bMul (bOfRatQ (dv₁.a1 - dv₁.e1A)) (bAdd (bSqrt bu') (bSqrt bv')))).ok = true)
    (hu' : bu'.contains u) (hv' : bv'.contains v) :
    (bAdd (bOfRatQ dv₁.e1A)
      (bMul (bOfRatQ (dv₁.a1 - dv₁.e1A)) (bAdd (bSqrt bu') (bSqrt bv')))).contains
      ((dv₁.e1A : ℝ) + ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) * (Real.sqrt u + Real.sqrt v)) := by
  have hMa_ok := bAdd_ok_imp hok
  have hMm_ok := bMul_ok_imp hMa_ok.2
  have hMsum_ok := bAdd_ok_imp hMm_ok.2
  have ha_c := bOfRatQ_sound hMa_ok.1
  have hda_c : (bOfRatQ (dv₁.a1 - dv₁.e1A)).contains ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) := by
    simpa using bOfRatQ_sound hMm_ok.1
  have hsu := (bSqrt_sound hu' hMsum_ok.1).2
  have hsv := (bSqrt_sound hv' hMsum_ok.2).2
  exact bAdd_sound ha_c (bMul_sound hda_c (bAdd_sound hsu hsv hMm_ok.2) hMa_ok.2) hok

private lemma quad_disc_nonneg {c M Δ d L2 : ℝ}
    (hc : 0 ≤ c) (hL2n : 0 ≤ -L2) (hdisc : M ^ 2 ≤ 4 * c * (-L2)) :
    0 ≤ c * Δ ^ 2 - (d * (M * Δ) + d ^ 2 * L2) := by
  rcases eq_or_lt_of_le hc with h0 | hc_pos
  · have h0' : c = 0 := h0.symm
    rw [h0'] at hdisc ⊢
    have hM0 : M = 0 := by nlinarith only [hdisc, sq_nonneg M]
    rw [hM0]
    have : 0 ≤ d ^ 2 * (-L2) := mul_nonneg (sq_nonneg d) hL2n
    linarith only [this]
  · have hid : 4 * c * (c * Δ ^ 2 - (d * (M * Δ) + d ^ 2 * L2)) =
        (2 * c * Δ - d * M) ^ 2 + d ^ 2 * (4 * c * (-L2) - M ^ 2) := by ring
    have hrhs : 0 ≤ (2 * c * Δ - d * M) ^ 2 + d ^ 2 * (4 * c * (-L2) - M ^ 2) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hdisc))
    nlinarith only [hid, hrhs, hc_pos]

private lemma monotone_Q_rho_bound {ρ u v : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv_pos : 0 < v) (hv1 : v ≤ 1) :
    ((1 - ρ ^ 2) / (4 * (bellmanK ρ u v + (Real.sqrt u + Real.sqrt v) / 2))) *
        (Real.sqrt v - Real.sqrt u) ^ 2 ≤
      bellmanK ρ u v - (Real.sqrt u + Real.sqrt v) / 2 := by
  set x := Real.sqrt u
  set y := Real.sqrt v
  have hx0 : 0 ≤ x := Real.sqrt_nonneg u
  have hy_pos : 0 < y := Real.sqrt_pos.mpr hv_pos
  have hxy_pos : 0 < x + y := by linarith only [hx0, hy_pos]
  have hlb := bellmanK_diag_lower_bound hρ0 hρ1 hu0 huv hv1
  have hK_ge : (x + y) / 2 ≤ bellmanK ρ u v := by
    have hKnn : 0 ≤ (1 - ρ ^ 2) / 8 * (y - x) ^ 2 := mul_nonneg (by nlinarith only [hρ0, hρ1]) (sq_nonneg _)
    linarith only [hlb, hKnn]
  have hden_pos : 0 < bellmanK ρ u v + (x + y) / 2 := by linarith only [hK_ge, hxy_pos]
  rcases eq_or_lt_of_le hρ1 with hρ_eq1 | hρ_lt1
  · subst hρ_eq1
    norm_num
    linarith only [hK_ge]
  · set p := (1 + ρ) / 2
    set q := (1 - ρ) / 2
    have hp_pos : 0 < p := by dsimp [p]; linarith only [hρ0]
    have hq_pos : 0 < q := by dsimp [q]; linarith only [hρ_lt1]
    have hpu_pos : 0 < p * u + q * v := by nlinarith only [hp_pos, hq_pos, hu0, hv_pos]
    have hqu_pos : 0 < q * u + p * v := by nlinarith only [hp_pos, hq_pos, hu0, hv_pos]
    set A := Real.sqrt (p * u + q * v)
    set B := Real.sqrt (q * u + p * v)
    have hA_pos : 0 < A := Real.sqrt_pos.mpr hpu_pos
    have hB_pos : 0 < B := Real.sqrt_pos.mpr hqu_pos
    have hAB_xy_pos : 0 < A * B + x * y := by positivity
    have hA2 : A ^ 2 = p * u + q * v := Real.sq_sqrt hpu_pos.le
    have hB2 : B ^ 2 = q * u + p * v := Real.sq_sqrt hqu_pos.le
    have hx2 : x ^ 2 = u := Real.sq_sqrt hu0
    have hy2 : y ^ 2 = v := Real.sq_sqrt hv_pos.le
    have hAB2_eq : (A * B) ^ 2 - (x * y) ^ 2 = ((1 - ρ ^ 2) / 4) * (y - x) ^ 2 * (x + y) ^ 2 := by
      calc (A * B) ^ 2 - (x * y) ^ 2
          = A ^ 2 * B ^ 2 - x ^ 2 * y ^ 2 := by ring
        _ = (p * u + q * v) * (q * u + p * v) - u * v := by rw [hA2, hB2, hx2, hy2]
        _ = ((1 - ρ ^ 2) / 4) * (v - u) ^ 2 := by dsimp [p, q]; ring
        _ = ((1 - ρ ^ 2) / 4) * (y ^ 2 - x ^ 2) ^ 2 := by rw [hx2, hy2]
        _ = ((1 - ρ ^ 2) / 4) * (y - x) ^ 2 * (x + y) ^ 2 := by ring
    have hAB_amgm : A * B ≤ (u + v) / 2 := by
      have hsq : 0 ≤ (A - B) ^ 2 := sq_nonneg _
      have hsum : A ^ 2 + B ^ 2 = u + v := by rw [hA2, hB2]; dsimp [p, q]; ring
      linarith only [hsq, hsum]
    have hAB_xy_le : A * B + x * y ≤ (x + y) ^ 2 / 2 := by
      have huv_xy : u + v = x ^ 2 + y ^ 2 := by rw [hx2, hy2]
      linarith only [hAB_amgm, huv_xy]
    have hAB_sub_ge : ((1 - ρ ^ 2) / 2) * (y - x) ^ 2 ≤ A * B - x * y := by
      have h1_nn : 0 ≤ ((1 - ρ ^ 2) / 2) * (y - x) ^ 2 :=
        mul_nonneg (by nlinarith only [hρ0, hρ1]) (sq_nonneg _)
      have hmul_le : ((1 - ρ ^ 2) / 2) * (y - x) ^ 2 * (A * B + x * y) ≤
          (A * B - x * y) * (A * B + x * y) := by
        calc ((1 - ρ ^ 2) / 2) * (y - x) ^ 2 * (A * B + x * y)
            ≤ ((1 - ρ ^ 2) / 2) * (y - x) ^ 2 * ((x + y) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left hAB_xy_le h1_nn
          _ = ((1 - ρ ^ 2) / 4) * (y - x) ^ 2 * (x + y) ^ 2 := by ring
          _ = (A * B) ^ 2 - (x * y) ^ 2 := hAB2_eq.symm
          _ = (A * B - x * y) * (A * B + x * y) := by ring
      exact le_of_mul_le_mul_right hmul_le hAB_xy_pos
    have hK_eq : bellmanK ρ u v = (A + B) / 2 := by unfold bellmanK; rfl
    have hprod : (bellmanK ρ u v - (x + y) / 2) * (4 * (bellmanK ρ u v + (x + y) / 2)) =
        2 * (A * B - x * y) := by
      rw [hK_eq]
      have hsumA2 : A ^ 2 + B ^ 2 = x ^ 2 + y ^ 2 := by
        rw [hA2, hB2, hx2, hy2]; dsimp [p, q]; ring
      linarith only [hsumA2, show ((A + B) / 2 - (x + y) / 2) * (4 * ((A + B) / 2 + (x + y) / 2)) =
        (A ^ 2 + B ^ 2 - x ^ 2 - y ^ 2) + 2 * (A * B - x * y) by ring]
    have hnum_le : (1 - ρ ^ 2) * (y - x) ^ 2 ≤
        (bellmanK ρ u v - (x + y) / 2) * (4 * (bellmanK ρ u v + (x + y) / 2)) := by
      linarith only [hAB_sub_ge, hprod]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hden_pos])]
    exact hnum_le

private lemma origin_yhi_diag_quad_bound {ρ dMax y_hi : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hdMax_pos : 0 < dMax)
    {dv₀ dv₁ dv₂ : DualVec7}
    (hdv0_ok : dv0DiagBaseCheck dv₀ = true)
    (hdv1_ok : dv1DiagSkewCheck dv₁ = true)
    (hdv2_ok : dv2OriginCheck dv₂ = true)
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1)
    (hy_le : Real.sqrt v ≤ y_hi) (_hyhi1 : y_hi ≤ 1)
    {d : ℝ} (hd0 : 0 < d) (hd_le : d ≤ dMax)
    (hAhi_nn : 0 ≤ -(dv₂.b : ℝ) + y_hi *
      (2 * (-(dv₂.e1A : ℝ)) -
        (2 * max 0 (-(dv₂.e1A : ℝ)) + 2 * max 0 (dv₂.a1 : ℝ) + (dv₂.e1B : ℝ)) * y_hi))
    (hdisc_pos : y_hi * (((dv₁.e1A : ℝ) + ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) *
      (Real.sqrt u + Real.sqrt v)) + dMax * max 0 (-(dv₂.e1A : ℝ))) ^ 2 ≤
      4 * ((1 - ρ ^ 2) / 8) * (-(dv₂.b : ℝ) + y_hi *
        (2 * (-(dv₂.e1A : ℝ)) -
          (2 * max 0 (-(dv₂.e1A : ℝ)) + 2 * max 0 (dv₂.a1 : ℝ) + (dv₂.e1B : ℝ)) * y_hi)))
    (hdisc_neg : y_hi * (-((dv₁.e1A : ℝ) + ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) *
      (Real.sqrt u + Real.sqrt v)) + dMax * max 0 (-(dv₂.e1A : ℝ))) ^ 2 ≤
      4 * ((1 - ρ ^ 2) / 8) * (-(dv₂.b : ℝ) + y_hi *
        (2 * (-(dv₂.e1A : ℝ)) -
          (2 * max 0 (-(dv₂.e1A : ℝ)) + 2 * max 0 (dv₂.a1 : ℝ) + (dv₂.e1B : ℝ)) * y_hi))) :
    dualEval dv₀ u v + d * dualEval dv₁ u v + d ^ 2 * dualEval dv₂ u v ≤ bellmanK ρ u v := by
  have hq := of_decide_eq_true hdv2_ok
  have hb2_le : (dv₂.b : ℝ) ≤ 0 := by exact_mod_cast hq.1
  have ha2_eq : (dv₂.a0 : ℝ) = (dv₂.a1 : ℝ) := by exact_mod_cast hq.2.1
  have heA_eq : (dv₂.e0A : ℝ) = (dv₂.e1A : ℝ) := by exact_mod_cast hq.2.2.1
  have heB_eq : (dv₂.e0B : ℝ) = (dv₂.e1B : ℝ) := by exact_mod_cast hq.2.2.2.1
  have heB_nn : 0 ≤ (dv₂.e1B : ℝ) := by exact_mod_cast hq.2.2.2.2
  have hdv0_le := dv0DiagBaseCheck_sound hdv0_ok hu0 huv hv1
  have hdv1_le := dv1DiagSkewCheck_sound hdv1_ok hu0 huv hv1
  have hv0 : 0 ≤ v := le_trans hu0 huv
  have hu1 : u ≤ 1 := le_trans huv hv1
  set x := Real.sqrt u
  set y := Real.sqrt v
  rcases eq_or_lt_of_le (Real.sqrt_nonneg v) with hy0 | hy_pos
  · have hy0' : Real.sqrt v = 0 := hy0.symm
    have hv_zero : v = 0 := by rw [← Real.sq_sqrt hv0, hy0']; norm_num
    have hu_zero : u = 0 := by linarith only [hu0, huv, hv_zero]
    have hK0 : bellmanK ρ 0 0 = 0 := by unfold bellmanK; simp
    have hL2_0 : dualEval dv₂ 0 0 = (dv₂.b : ℝ) := by unfold dualEval; simp
    rw [hu_zero, hv_zero, hK0, hL2_0]
    have h0 : dualEval dv₀ 0 0 ≤ 0 := by
      dsimp [x, y] at hdv0_le
      rw [hu_zero, hv_zero, Real.sqrt_zero] at hdv0_le
      linarith only [hdv0_le]
    have h1 : dualEval dv₁ 0 0 ≤ 0 := by
      dsimp [x, y] at hdv1_le
      rw [hu_zero, hv_zero, Real.sqrt_zero] at hdv1_le
      linarith only [hdv1_le]
    have hd1 : d * dualEval dv₁ 0 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0.le h1
    have hd2 : d ^ 2 * (dv₂.b : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hb2_le
    linarith only [h0, hd1, hd2]
  · have hv_pos : 0 < v := by rw [← Real.sq_sqrt hv0]; positivity
    have hyhi_pos : 0 < y_hi := lt_of_lt_of_le hy_pos hy_le
    set KHi := (1 - ρ ^ 2) / 8
    have hKHi_nn : 0 ≤ KHi := by dsimp [KHi]; nlinarith only [hρ0, hρ1]
    have hxy_le : x ≤ y := Real.sqrt_le_sqrt huv
    have hK_le_y : bellmanK ρ u v ≤ y := by
      unfold bellmanK
      have h1 : ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v ≤ v := by nlinarith only [hρ0, hρ1, huv]
      have h2 : ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v ≤ v := by nlinarith only [hρ0, hρ1, huv]
      linarith only [Real.sqrt_le_sqrt h1, Real.sqrt_le_sqrt h2]
    have hQ_bound := monotone_Q_rho_bound hρ0 hρ1 hu0 huv hv_pos hv1
    have hK_den_pos : 0 < bellmanK ρ u v + (x + y) / 2 := by
      have hlb := bellmanK_diag_lower_bound hρ0 hρ1 hu0 huv hv1
      have hKnn : 0 ≤ (1 - ρ ^ 2) / 8 * (y - x) ^ 2 := mul_nonneg hKHi_nn (sq_nonneg _)
      have hx0 : 0 ≤ x := Real.sqrt_nonneg u
      linarith only [hlb, hKnn, hx0, hy_pos]
    have hK_den_le : bellmanK ρ u v + (x + y) / 2 ≤ 2 * y := by linarith only [hK_le_y, hxy_le]
    have hK_div_le : KHi / y ≤ (1 - ρ ^ 2) / (4 * (bellmanK ρ u v + (x + y) / 2)) := by
      have h1 : KHi / y = (1 - ρ ^ 2) / (4 * (2 * y)) := by dsimp [KHi]; ring
      rw [h1]
      exact div_le_div_of_nonneg_left (by nlinarith only [hρ0, hρ1])
        (by positivity) (by linarith only [hK_den_le])
    have hF0_lb : (KHi / y) * (y - x) ^ 2 ≤ bellmanK ρ u v - (x + y) / 2 :=
      le_trans (mul_le_mul_of_nonneg_right hK_div_le (sq_nonneg _)) hQ_bound
    have hsqrt1m_le : ∀ t : ℝ, t ≤ 1 → Real.sqrt (1 - t) - (1 - t) ≤ t / 2 := by
      intro t ht1
      have h1 : Real.sqrt (1 - t) ≤ 1 - t / 2 := by
        rw [← Real.sqrt_sq (by linarith only [ht1] : 0 ≤ 1 - t / 2)]
        exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg t])
      linarith only [h1]
    have hu_sq : u = x ^ 2 := (Real.sq_sqrt hu0).symm
    have hv_sq : v = y ^ 2 := (Real.sq_sqrt hv0).symm
    have hxu_yv_le : u + v ≤ 2 * y ^ 2 := by
      rw [hu_sq, hv_sq]
      nlinarith only [hxy_le, Real.sqrt_nonneg u]
    have heB_bound : (dv₂.e1B : ℝ) * ((Real.sqrt (1 - u) - (1 - u)) +
        (Real.sqrt (1 - v) - (1 - v))) ≤ (dv₂.e1B : ℝ) * y ^ 2 := by
      have h1 := hsqrt1m_le u hu1
      have h2 := hsqrt1m_le v hv1
      exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2, hxu_yv_le]) heB_nn
    have ha2_bound : (dv₂.a1 : ℝ) * (u + v) ≤ 2 * max 0 (dv₂.a1 : ℝ) * y ^ 2 := by
      have h1 : (dv₂.a1 : ℝ) * (u + v) ≤ max 0 (dv₂.a1 : ℝ) * (u + v) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hu0, hv0])
      have h2 : max 0 (dv₂.a1 : ℝ) * (u + v) ≤ max 0 (dv₂.a1 : ℝ) * (2 * y ^ 2) :=
        mul_le_mul_of_nonneg_left hxu_yv_le (le_max_left _ _)
      linarith only [h1, h2]
    set eA_neg := max 0 (-(dv₂.e1A : ℝ))
    have heA_neg_nn : 0 ≤ eA_neg := le_max_left 0 _
    have heA_bound : y * (2 * (-(dv₂.e1A : ℝ)) - 2 * eA_neg * y) - eA_neg * (y - x) ≤
        (-(dv₂.e1A : ℝ)) * ((x - u) + (y - v)) := by
      set eA_pos := max 0 (dv₂.e1A : ℝ)
      have heA_pos_nn : 0 ≤ eA_pos := le_max_left 0 _
      have heA_split : -(dv₂.e1A : ℝ) = eA_neg - eA_pos := by
        dsimp [eA_neg, eA_pos]
        rcases le_total (dv₂.e1A : ℝ) 0 with hle | hge
        · rw [max_eq_right (by linarith only [hle]), max_eq_left hle]; ring
        · rw [max_eq_left (by linarith only [hge]), max_eq_right hge]; ring
      have h1 : 2 * y - 2 * y ^ 2 - (y - x) ≤ (x - u) + (y - v) := by
        linarith only [hxu_yv_le]
      have h2 : (x - u) + (y - v) ≤ 2 * y := by
        linarith only [hu0, hv0, hxy_le]
      have hneg := mul_le_mul_of_nonneg_left h1 heA_neg_nn
      have hpos := mul_le_mul_of_nonneg_left h2 heA_pos_nn
      rw [heA_split]
      nlinarith only [hneg, hpos]
    set C_hi := 2 * (-(dv₂.e1A : ℝ)) -
      (2 * eA_neg + 2 * max 0 (dv₂.a1 : ℝ) + (dv₂.e1B : ℝ)) * y_hi
    set A_hi := -(dv₂.b : ℝ) + y_hi * C_hi
    have hL2_neg_lb : (y / y_hi) * A_hi - eA_neg * (y - x) ≤ -dualEval dv₂ u v := by
      have hdual2 : -dualEval dv₂ u v = -(dv₂.b : ℝ) - (dv₂.a1 : ℝ) * (u + v) +
          (-(dv₂.e1A : ℝ)) * ((x - u) + (y - v)) -
          (dv₂.e1B : ℝ) * ((Real.sqrt (1 - u) - (1 - u)) + (Real.sqrt (1 - v) - (1 - v))) := by
        unfold dualEval
        rw [ha2_eq, heA_eq, heB_eq]
        dsimp [x, y]; ring
      have hCy_ge : C_hi ≤ 2 * (-(dv₂.e1A : ℝ)) -
          (2 * eA_neg + 2 * max 0 (dv₂.a1 : ℝ) + (dv₂.e1B : ℝ)) * y := by
        have hcoef_nn : 0 ≤ 2 * eA_neg + 2 * max 0 (dv₂.a1 : ℝ) + (dv₂.e1B : ℝ) := by
          have := le_max_left (0 : ℝ) (dv₂.a1 : ℝ)
          linarith only [heA_neg_nn, heB_nn, this]
        dsimp [C_hi]
        nlinarith only [hcoef_nn, hy_le]
      have hy_C : y * C_hi ≤ y * (2 * (-(dv₂.e1A : ℝ)) -
          (2 * eA_neg + 2 * max 0 (dv₂.a1 : ℝ) + (dv₂.e1B : ℝ)) * y) :=
        mul_le_mul_of_nonneg_left hCy_ge hy_pos.le
      have hA_scale : (y / y_hi) * A_hi ≤ -(dv₂.b : ℝ) + y * C_hi := by
        have h1 : (y / y_hi) * A_hi = (y / y_hi) * (-(dv₂.b : ℝ)) + y * C_hi := by
          dsimp [A_hi]; rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hyhi_pos.ne']
        have h2 : (y / y_hi) ≤ 1 := (div_le_one hyhi_pos).mpr hy_le
        have h3 : (y / y_hi) * (-(dv₂.b : ℝ)) ≤ -(dv₂.b : ℝ) := by
          nlinarith only [h2, hb2_le]
        linarith only [h1, h3]
      linarith only [hdual2, heB_bound, ha2_bound, heA_bound, hy_C, hA_scale]
    set M := (dv₁.e1A : ℝ) + ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) * (x + y)
    set Z := M + d * eA_neg
    have hZ_sq : y_hi * Z ^ 2 ≤ 4 * KHi * A_hi := by
      rcases le_or_gt 0 Z with hZ_nn | hZ_neg
      · have hZ_le : Z ≤ M + dMax * eA_neg := by
          dsimp [Z]; nlinarith only [hd_le, heA_neg_nn]
        have hsq_le : Z ^ 2 ≤ (M + dMax * eA_neg) ^ 2 := by
          nlinarith only [hZ_nn, hZ_le]
        exact le_trans (mul_le_mul_of_nonneg_left hsq_le hyhi_pos.le) hdisc_pos
      · have hZ_neg_nn : 0 ≤ -Z := by linarith only [hZ_neg]
        have hZ_neg_le : -Z ≤ -M + dMax * eA_neg := by
          dsimp [Z]; nlinarith only [hd0, hdMax_pos, heA_neg_nn]
        have hsq_le : Z ^ 2 ≤ (-M + dMax * eA_neg) ^ 2 := by
          nlinarith only [hZ_neg_nn, hZ_neg_le]
        exact le_trans (mul_le_mul_of_nonneg_left hsq_le hyhi_pos.le) hdisc_neg
    have hquad_nn : 0 ≤ (KHi / y) * (y - x) ^ 2 - d * Z * (y - x) + d ^ 2 * ((y / y_hi) * A_hi) := by
      rcases eq_or_lt_of_le hKHi_nn with hK0 | hK_pos
      · have hK0' : KHi = 0 := hK0.symm
        rw [hK0'] at hZ_sq ⊢
        have hZ_sq0 : y_hi * Z ^ 2 ≤ 0 := by linarith only [hZ_sq]
        have hZ2_le : Z ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hZ_sq0 hyhi_pos
        have hZ0 : Z = 0 := sq_eq_zero_iff.mp (le_antisymm hZ2_le (sq_nonneg Z))
        rw [hZ0]
        have hAhi_nn' : 0 ≤ A_hi := hAhi_nn
        have hterm : 0 ≤ d ^ 2 * ((y / y_hi) * A_hi) := by positivity
        have hz : (0 : ℝ) / y * (y - x) ^ 2 - d * 0 * (y - x) = 0 := by ring
        linarith only [hterm, hz]
      · have hKy_pos : 0 < KHi / y := div_pos hK_pos hy_pos
        have hmul : 4 * (KHi / y) * ((KHi / y) * (y - x) ^ 2 - d * Z * (y - x) + d ^ 2 * ((y / y_hi) * A_hi)) =
            4 * (KHi / y) * ((KHi / y) * (y - x) ^ 2 - d * Z * (y - x)) +
              4 * (KHi / y) * (d ^ 2 * ((y / y_hi) * A_hi)) := by ring
        have h1 : 4 * (KHi / y) * ((KHi / y) * (y - x) ^ 2 - d * Z * (y - x)) =
            (2 * (KHi / y) * (y - x) - d * Z) ^ 2 - d ^ 2 * Z ^ 2 := by ring
        have h2 : 4 * (KHi / y) * (d ^ 2 * ((y / y_hi) * A_hi)) =
            d ^ 2 * (4 * KHi * A_hi / y_hi) := by
          calc 4 * (KHi / y) * (d ^ 2 * ((y / y_hi) * A_hi))
              = d ^ 2 * (4 * ((KHi / y) * y) * A_hi / y_hi) := by ring
            _ = d ^ 2 * (4 * KHi * A_hi / y_hi) := by rw [div_mul_cancel₀ _ hy_pos.ne']
        have hid : 4 * (KHi / y) * ((KHi / y) * (y - x) ^ 2 - d * Z * (y - x) + d ^ 2 * ((y / y_hi) * A_hi)) =
            (2 * (KHi / y) * (y - x) - d * Z) ^ 2 + d ^ 2 * ((4 * KHi * A_hi - y_hi * Z ^ 2) / y_hi) := by
          have h3 : (4 * KHi * A_hi - y_hi * Z ^ 2) / y_hi = 4 * KHi * A_hi / y_hi - Z ^ 2 := by
            rw [sub_div, mul_div_cancel_left₀ _ hyhi_pos.ne']
          have h4 : d ^ 2 * ((4 * KHi * A_hi - y_hi * Z ^ 2) / y_hi) =
              d ^ 2 * (4 * KHi * A_hi / y_hi) - d ^ 2 * Z ^ 2 := by rw [h3, mul_sub]
          linarith only [hmul, h1, h2, h4]
        have hrhs : 0 ≤ (2 * (KHi / y) * (y - x) - d * Z) ^ 2 +
            d ^ 2 * ((4 * KHi * A_hi - y_hi * Z ^ 2) / y_hi) :=
          add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg d) (div_nonneg (sub_nonneg.mpr hZ_sq) hyhi_pos.le))
        nlinarith only [hid, hrhs, hKy_pos]
    have hd1 := mul_le_mul_of_nonneg_left hdv1_le hd0.le
    have hcomb : dualEval dv₀ u v + d * dualEval dv₁ u v + d ^ 2 * dualEval dv₂ u v - bellmanK ρ u v ≤
        -((KHi / y) * (y - x) ^ 2 - d * Z * (y - x) + d ^ 2 * ((y / y_hi) * A_hi)) := by
      have hd2_le : d ^ 2 * dualEval dv₂ u v ≤ d ^ 2 * (-( (y / y_hi) * A_hi - eA_neg * (y - x))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hL2_neg_lb]) (sq_nonneg d)
      have hZ_id : d * (M * (y - x)) + d ^ 2 * (eA_neg * (y - x)) = d * Z * (y - x) := by
        dsimp [Z]; ring
      linarith only [hdv0_le, hd1, hF0_lb, hd2_le, hZ_id]
    linarith only [hquad_nn, hcomb]

private def diagQuadBranches123 (ρHi dMax : ℚ) (dv₀ dv₁ dv₂ : DualVec7)
    (bu bv bF0 bL1 bL2 : Ball48) : Bool :=
  let bu' := bClamp01 bu
  let bv' := bClamp01 bv
  let bρ := bOfRatQ ρHi
  let bdMax := bOfRatQ dMax
  let dvEnd := dualVec7ScaleAdd dv₀ dv₁ dv₂ dMax
  let s := dv₁.a1
  let α := dv₁.e1A
  let bKHi := bOfRatQ ((1 - ρHi * ρHi) / 8)
  let b_xu := bSqrt bu'
  let b_yv := bSqrt bv'
  let bM := bAdd (bOfRatQ α) (bMul (bOfRatQ (s - α)) (bAdd b_xu b_yv))
  let bQ := bDiv (bOfRatQ (1 - ρHi * ρHi))
    (bMul b4 (bAdd (bBellmanK bρ bu' bv') (bDiv (bAdd b_xu b_yv) b2)))
  let b1 := bIsNonneg bL2 && dualFeasPred2D ρHi dvEnd bu bv
  let b2 := bIsNonneg (bNeg bL2) &&
    ((bIsNonneg (bSub (bMul b4 (bMul bKHi (bNeg bL2))) (bSq bM)) ||
      (bIsPos bv' && bIsNonneg (bSub (bMul b4 (bMul bQ (bNeg bL2))) (bSq bM)))) ||
     (bIsNonneg bF0 &&
      (bIsNonneg (bSub bF0 (bMul bdMax (bMaxZero bL1))) ||
       bIsNonneg (bSub (bMul b4 (bMul bF0 (bNeg bL2))) (bSq bL1)))))
  let b3 := bIsNonneg (bSub bF0 (bAdd (bMul bdMax (bMaxZero bL1)) (bMul (bSq bdMax) (bMaxZero bL2))))
  b1 || b2 || b3

private lemma diagQuadBranches123_sound {ρHi dMax : ℚ}
    (hρ0 : 0 ≤ (ρHi : ℝ)) (hρ1 : (ρHi : ℝ) ≤ 1) (hdMax_pos : 0 < (dMax : ℝ))
    {dv₀ dv₁ dv₂ : DualVec7}
    (hdv0_ok : dv0DiagBaseCheck dv₀ = true)
    (hdv1_ok : dv1DiagSkewCheck dv₁ = true)
    {bu bv bF0 bL1 bL2 : Ball48}
    (hok : diagQuadBranches123 ρHi dMax dv₀ dv₁ dv₂ bu bv bF0 bL1 bL2 = true)
    {u v : ℝ} (hu : bu.contains u) (hv : bv.contains v)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1)
    (hF0 : bF0.ok = true → bF0.contains (bellmanK (ρHi : ℝ) u v - dualEval dv₀ u v))
    (hL1 : bL1.ok = true → bL1.contains (dualEval dv₁ u v))
    (hL2 : bL2.ok = true → bL2.contains (dualEval dv₂ u v))
    {d : ℝ} (hd0 : 0 < d) (hd_le : d ≤ (dMax : ℝ)) :
    dualEvalR (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) u v ≤ bellmanK (ρHi : ℝ) u v := by
  unfold diagQuadBranches123 at hok
  dsimp only at hok
  have hu1 : u ≤ 1 := le_trans huv hv1
  have hv0 : 0 ≤ v := le_trans hu0 huv
  have hu' := bClamp01_sound hu hu0 hu1
  have hv' := bClamp01_sound hv hv0 hv1
  have heval_eq : dualEvalR (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) u v =
      dualEval dv₀ u v + d * dualEval dv₁ u v + d ^ 2 * dualEval dv₂ u v := by
    unfold diagQuadDual
    rw [dualEvalR_add, dualEvalR_add, dualEvalR_smul, dualEvalR_smul,
      dualEvalR_toR, dualEvalR_toR, dualEvalR_toR]
  have hρ_abs : |(ρHi : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
  rcases (Bool.or_eq_true _ _).mp hok with h12 | hb3
  · rcases (Bool.or_eq_true _ _).mp h12 with hb1 | hb2
    · have hp := (Bool.and_eq_true _ _).mp hb1
      have hL2_ok : bL2.ok = true := bIsNonneg_ok_imp hp.1
      have hL2_nn : 0 ≤ dualEval dv₂ u v :=
        bIsNonneg_sound hp.1 (hL2 hL2_ok)
      have hEnd := dualFeasPred2D_sound hρ_abs hp.2 hu hv hu0 huv hv1
      rw [← dualEvalR_toR, dualVec7ScaleAdd_toR] at hEnd
      have hL0_le : dualEvalR dv₀.toR u v ≤ (Real.sqrt u + Real.sqrt v) / 2 := by
        rw [dualEvalR_toR]; exact dv0DiagBaseCheck_sound hdv0_ok hu0 huv hv1
      have h0_le : dualEvalR dv₀.toR u v ≤ bellmanK (ρHi : ℝ) u v := by
        have hlb := bellmanK_diag_lower_bound hρ0 hρ1 hu0 huv hv1
        have hK_nn : 0 ≤ ((1 - (ρHi : ℝ) ^ 2) / 8) * (Real.sqrt v - Real.sqrt u) ^ 2 := by
          have hKnn : 0 ≤ (1 - (ρHi : ℝ) ^ 2) / 8 := by nlinarith only [hρ0, hρ1]
          exact mul_nonneg hKnn (sq_nonneg _)
        linarith only [hL0_le, hlb, hK_nn]
      set t := d / (dMax : ℝ)
      have ht0 : 0 ≤ t := div_nonneg hd0.le hdMax_pos.le
      have ht1 : t ≤ 1 := (div_le_one hdMax_pos).mpr hd_le
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hd_eq : d = t * (dMax : ℝ) := by dsimp [t]; field_simp [hdMax_pos.ne']
      have hd2_le : d ^ 2 ≤ t * (dMax : ℝ) ^ 2 := by
        rw [hd_eq, mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [ht0, ht1]) (sq_nonneg _)
      have hEnd' : dualEval dv₀ u v + (dMax : ℝ) * dualEval dv₁ u v + (dMax : ℝ) ^ 2 * dualEval dv₂ u v ≤
          bellmanK (ρHi : ℝ) u v := by
        unfold diagQuadDual at hEnd
        rw [dualEvalR_add, dualEvalR_add, dualEvalR_smul, dualEvalR_smul,
          dualEvalR_toR, dualEvalR_toR, dualEvalR_toR] at hEnd
        exact hEnd
      rw [heval_eq]
      have h1 : d * dualEval dv₁ u v = t * ((dMax : ℝ) * dualEval dv₁ u v) := by rw [hd_eq]; ring
      have hm : d ^ 2 * dualEval dv₂ u v ≤ t * ((dMax : ℝ) ^ 2 * dualEval dv₂ u v) := by
        calc d ^ 2 * dualEval dv₂ u v ≤ (t * (dMax : ℝ) ^ 2) * dualEval dv₂ u v :=
              mul_le_mul_of_nonneg_right hd2_le hL2_nn
          _ = t * ((dMax : ℝ) ^ 2 * dualEval dv₂ u v) := by ring
      calc dualEval dv₀ u v + d * dualEval dv₁ u v + d ^ 2 * dualEval dv₂ u v
          ≤ (1 - t) * dualEval dv₀ u v +
              t * (dualEval dv₀ u v + (dMax : ℝ) * dualEval dv₁ u v + (dMax : ℝ) ^ 2 * dualEval dv₂ u v) := by
            linarith only [h1, hm]
        _ ≤ (1 - t) * bellmanK (ρHi : ℝ) u v + t * bellmanK (ρHi : ℝ) u v := by
            rw [dualEvalR_toR] at h0_le
            exact add_le_add (mul_le_mul_of_nonneg_left h0_le h1t) (mul_le_mul_of_nonneg_left hEnd' ht0)
        _ = bellmanK (ρHi : ℝ) u v := by ring
    · have hp := (Bool.and_eq_true _ _).mp hb2
      have hnegL2_ok := bIsNonneg_ok_imp hp.1
      have hL2_ok := bNeg_ok_imp hnegL2_ok
      have hL2_c := hL2 hL2_ok
      have hnegL2_nn : 0 ≤ -dualEval dv₂ u v :=
        bIsNonneg_sound hp.1 (bNeg_sound hL2_c hnegL2_ok)
      rcases (Bool.or_eq_true _ _).mp hp.2 with h2aQ | h2b
      · rcases (Bool.or_eq_true _ _).mp h2aQ with h2a | hQ
        · have hs_ok := bIsNonneg_ok_imp h2a
          have hsub_ok := bSub_ok_imp hs_ok
          have hm1_ok := bMul_ok_imp hsub_ok.1
          have hm2_ok := bMul_ok_imp hm1_ok.2
          have hK_c := bOfRatQ_sound hm2_ok.1
          have hM_c := bM_diag_sound (bSq_ok_imp hsub_ok.2) hu' hv'
          have hLHS_c := bMul_sound b4_sound (bMul_sound hK_c (bNeg_sound hL2_c hnegL2_ok) hm1_ok.2) hsub_ok.1
          have hdiff_nn := bIsNonneg_sound h2a (bSub_sound hLHS_c (bSq_sound hM_c hsub_ok.2) hs_ok)
          set KHi := (1 - (ρHi : ℝ) ^ 2) / 8
          set M := (dv₁.e1A : ℝ) + ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) * (Real.sqrt u + Real.sqrt v)
          have hdisc : M ^ 2 ≤ 4 * KHi * (-dualEval dv₂ u v) := by
            have hKeq : (((1 - ρHi * ρHi) / 8 : ℚ) : ℝ) = KHi := by push_cast; dsimp [KHi]; ring
            rw [← hKeq]
            nlinarith only [hdiff_nn]
          have hdv0_le := dv0DiagBaseCheck_sound hdv0_ok hu0 huv hv1
          have hdv1_le := dv1DiagSkewCheck_sound hdv1_ok hu0 huv hv1
          have hlb := bellmanK_diag_lower_bound hρ0 hρ1 hu0 huv hv1
          have hKHi_nn : 0 ≤ KHi := by dsimp [KHi]; nlinarith only [hρ0, hρ1]
          have hquad_nn := quad_disc_nonneg hKHi_nn hnegL2_nn hdisc (Δ := Real.sqrt v - Real.sqrt u) (d := d)
          rw [heval_eq]
          dsimp [KHi, M] at hquad_nn
          have hd1 := mul_le_mul_of_nonneg_left hdv1_le hd0.le
          linarith only [hdv0_le, hd1, hlb, hquad_nn]
        · have hp_Q := (Bool.and_eq_true _ _).mp hQ
          have hv_pos : 0 < v := bIsPos_sound hp_Q.1 hv'
          have hs_ok := bIsNonneg_ok_imp hp_Q.2
          have hsub_ok := bSub_ok_imp hs_ok
          have hm1_ok := bMul_ok_imp hsub_ok.1
          have hm2_ok := bMul_ok_imp hm1_ok.2
          have hQ_ok := hm2_ok.1
          have hQ_div := bDiv_ok_imp hQ_ok
          have hQ_den_mul := bMul_ok_imp hQ_div.2
          have hQ_den_add := bAdd_ok_imp hQ_den_mul.2
          have hQ_xy_div := bDiv_ok_imp hQ_den_add.2
          have hQ_xy_add := bAdd_ok_imp hQ_xy_div.1
          have hbρ_ok : (bOfRatQ ρHi).ok = true := bBellmanK_bρ_ok_imp hQ_den_add.1
          have hK_c := bBellmanK_sound (bOfRatQ_sound hbρ_ok) hρ_abs hu' hu0 hu1 hv' hv0 hv1 hQ_den_add.1
          have hsu := (bSqrt_sound hu' hQ_xy_add.1).2
          have hsv := (bSqrt_sound hv' hQ_xy_add.2).2
          have hxy2_c := (bDiv_sound (bAdd_sound hsu hsv hQ_xy_div.1) b2_sound hQ_den_add.2).2
          have hQ_den_c := bMul_sound b4_sound (bAdd_sound hK_c hxy2_c hQ_den_mul.2) hQ_div.2
          have hQ_num_c : (bOfRatQ (1 - ρHi * ρHi)).contains (1 - (ρHi : ℝ) ^ 2) := by
            have h := bOfRatQ_sound hQ_div.1
            push_cast at h
            simpa [sq] using h
          have hQ_c := (bDiv_sound hQ_num_c hQ_den_c hQ_ok).2
          have hM_c := bM_diag_sound (bSq_ok_imp hsub_ok.2) hu' hv'
          have hLHS_c := bMul_sound b4_sound (bMul_sound hQ_c (bNeg_sound hL2_c hnegL2_ok) hm1_ok.2) hsub_ok.1
          have hdiff_nn := bIsNonneg_sound hp_Q.2 (bSub_sound hLHS_c (bSq_sound hM_c hsub_ok.2) hs_ok)
          set Qρ := (1 - (ρHi : ℝ) ^ 2) / (4 * (bellmanK (ρHi : ℝ) u v + (Real.sqrt u + Real.sqrt v) / 2))
          set M := (dv₁.e1A : ℝ) + ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) * (Real.sqrt u + Real.sqrt v)
          have hdisc : M ^ 2 ≤ 4 * Qρ * (-dualEval dv₂ u v) := by linarith only [hdiff_nn]
          have hQ_nn : 0 ≤ Qρ := by
            have hnum : 0 ≤ 1 - (ρHi : ℝ) ^ 2 := by nlinarith only [hρ0, hρ1]
            have hden : 0 < bellmanK (ρHi : ℝ) u v + (Real.sqrt u + Real.sqrt v) / 2 := by
              have hlb := bellmanK_diag_lower_bound hρ0 hρ1 hu0 huv hv1
              have hKnn : 0 ≤ ((1 - (ρHi : ℝ) ^ 2) / 8) * (Real.sqrt v - Real.sqrt u) ^ 2 :=
                mul_nonneg (by nlinarith only [hρ0, hρ1]) (sq_nonneg _)
              have hsq_pos : 0 < Real.sqrt u + Real.sqrt v :=
                add_pos_of_nonneg_of_pos (Real.sqrt_nonneg u) (Real.sqrt_pos.mpr hv_pos)
              linarith only [hlb, hKnn, hsq_pos]
            dsimp [Qρ]; positivity
          have hQ_bound := monotone_Q_rho_bound hρ0 hρ1 hu0 huv hv_pos hv1
          have hquad_nn := quad_disc_nonneg hQ_nn hnegL2_nn hdisc (Δ := Real.sqrt v - Real.sqrt u) (d := d)
          have hdv0_le := dv0DiagBaseCheck_sound hdv0_ok hu0 huv hv1
          have hdv1_le := dv1DiagSkewCheck_sound hdv1_ok hu0 huv hv1
          rw [heval_eq]
          dsimp [Qρ, M] at hquad_nn
          have hd1 := mul_le_mul_of_nonneg_left hdv1_le hd0.le
          linarith only [hdv0_le, hd1, hQ_bound, hquad_nn]
      · have hp2 := (Bool.and_eq_true _ _).mp h2b
        have hF0_ok := bIsNonneg_ok_imp hp2.1
        have hF0_c := hF0 hF0_ok
        have hF0_nn : 0 ≤ bellmanK (ρHi : ℝ) u v - dualEval dv₀ u v :=
          bIsNonneg_sound hp2.1 hF0_c
        rw [heval_eq]
        rcases (Bool.or_eq_true _ _).mp hp2.2 with hlin | hdisc
        · have hs_ok := bIsNonneg_ok_imp hlin
          have hsub_ok := bSub_ok_imp hs_ok
          have hm_ok := bMul_ok_imp hsub_ok.2
          have hL1_ok : bL1.ok = true := bMaxZero_ok_imp hm_ok.2
          have hL1_c := hL1 hL1_ok
          have hmL1_c := bMul_sound (bOfRatQ_sound hm_ok.1) (bMaxZero_sound hL1_c hm_ok.2) hsub_ok.2
          have hdiff := bIsNonneg_sound hlin (bSub_sound hF0_c hmL1_c hs_ok)
          have h1 : d * dualEval dv₁ u v ≤ (dMax : ℝ) * max 0 (dualEval dv₁ u v) := by
            calc d * dualEval dv₁ u v ≤ d * max 0 (dualEval dv₁ u v) :=
                  mul_le_mul_of_nonneg_left (le_max_right _ _) hd0.le
              _ ≤ (dMax : ℝ) * max 0 (dualEval dv₁ u v) :=
                  mul_le_mul_of_nonneg_right hd_le (le_max_left _ _)
          have h2 : d ^ 2 * dualEval dv₂ u v ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) (by linarith only [hnegL2_nn])
          linarith only [hdiff, h1, h2]
        · have hs_ok := bIsNonneg_ok_imp hdisc
          have hsub_ok := bSub_ok_imp hs_ok
          have hm1_ok := bMul_ok_imp hsub_ok.1
          have hm2_ok := bMul_ok_imp hm1_ok.2
          have hL1_ok := bSq_ok_imp hsub_ok.2
          have hL1_c := hL1 hL1_ok
          have hLHS_c := bMul_sound b4_sound (bMul_sound hF0_c (bNeg_sound hL2_c hnegL2_ok) hm1_ok.2) hsub_ok.1
          have hdiff := bIsNonneg_sound hdisc (bSub_sound hLHS_c (bSq_sound hL1_c hsub_ok.2) hs_ok)
          set F0 := bellmanK (ρHi : ℝ) u v - dualEval dv₀ u v
          set L1 := dualEval dv₁ u v
          set L2n := -dualEval dv₂ u v
          have hquad : 0 ≤ F0 - d * L1 + d ^ 2 * L2n := by
            rcases eq_or_lt_of_le hnegL2_nn with h0 | hpos
            · have h0' : L2n = 0 := h0.symm
              rw [h0'] at hdiff ⊢
              have hL1_0 : L1 = 0 := by nlinarith only [hdiff, sq_nonneg L1]
              rw [hL1_0]
              linarith only [hF0_nn]
            · have hid : 4 * L2n * (F0 - d * L1 + d ^ 2 * L2n) =
                  (2 * L2n * d - L1) ^ 2 + (4 * F0 * L2n - L1 ^ 2) := by ring
              have hrhs : 0 ≤ (2 * L2n * d - L1) ^ 2 + (4 * F0 * L2n - L1 ^ 2) :=
                add_nonneg (sq_nonneg _) (by linarith only [hdiff])
              nlinarith only [hid, hrhs, hpos]
          dsimp [F0, L1, L2n] at hquad
          linarith only [hquad]
  · have hs_ok := bIsNonneg_ok_imp hb3
    have hsub_ok := bSub_ok_imp hs_ok
    have hF0_ok := hsub_ok.1
    have hF0_c := hF0 hF0_ok
    have ha_ok := bAdd_ok_imp hsub_ok.2
    have hm1_ok := bMul_ok_imp ha_ok.1
    have hm2_ok := bMul_ok_imp ha_ok.2
    have hL1_ok : bL1.ok = true := bMaxZero_ok_imp hm1_ok.2
    have hL2_ok : bL2.ok = true := bMaxZero_ok_imp hm2_ok.2
    have hm1_c := bMul_sound (bOfRatQ_sound hm1_ok.1)
      (bMaxZero_sound (hL1 hL1_ok) hm1_ok.2) ha_ok.1
    have hm2_c := bMul_sound (bSq_sound (bOfRatQ_sound (bSq_ok_imp hm2_ok.1)) hm2_ok.1)
      (bMaxZero_sound (hL2 hL2_ok) hm2_ok.2) ha_ok.2
    have hdiff := bIsNonneg_sound hb3 (bSub_sound hF0_c (bAdd_sound hm1_c hm2_c hsub_ok.2) hs_ok)
    have h1 : d * dualEval dv₁ u v ≤ (dMax : ℝ) * max 0 (dualEval dv₁ u v) :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hd0.le)
        (mul_le_mul_of_nonneg_right hd_le (le_max_left _ _))
    have h2 : d ^ 2 * dualEval dv₂ u v ≤ (dMax : ℝ) * (dMax : ℝ) * max 0 (dualEval dv₂ u v) :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg d))
        (mul_le_mul_of_nonneg_right (by nlinarith only [hd0, hd_le]) (le_max_left _ _))
    rw [heval_eq]
    linarith only [hdiff, h1, h2]

/-- 5-branch 2D quadratic feasibility predicate for `diagQuadDual dv₀ dv₁ dv₂ d`
    across ALL `0 < d ≤ dMax` on `(bu, bv) ⊆ [0, 1]^2`. -/
def diagQuadFeasPred2D (ρHi dMax : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (bu bv : Ball48) : Bool :=
  if bIsPos (bSub bu bv) then true
  else
    let bu' := bClamp01 bu
    let bv' := bClamp01 bv
    let bρ := bOfRatQ ρHi
    let bdMax := bOfRatQ dMax
    let bL1 := bDualL dv₁ bu' bv'
    let bL2 := if dvSymmCheck dv₂ && decide (0 < dv₂.e1A) then
      bDualLSymmQuad dv₂ bu' bv' else bDualL dv₂ bu' bv'
    let bF0 := bSub (bBellmanK bρ bu' bv') (bDualL dv₀ bu' bv')
    let s := dv₁.a1
    let α := dv₁.e1A
    let bKHi := bOfRatQ ((1 - ρHi * ρHi) / 8)
    let b_xu := bSqrt bu'
    let b_yv := bSqrt bv'
    let bM := bAdd (bOfRatQ α) (bMul (bOfRatQ (s - α)) (bAdd b_xu b_yv))
    let byHi := bSqrt (bUpperClamped01 bv')
    let bNeg_eA2 := bOfRatQ (-dv₂.e1A)
    let bMaxNeg_eA2 := bOfRatQ (max 0 (-dv₂.e1A))
    let bMaxZero_a2 := bMaxZero (bOfRatQ dv₂.a1)
    let bC := bSub (bMul b2 bNeg_eA2)
      (bMul (bAdd (bMul b2 bMaxNeg_eA2)
        (bAdd (bMul b2 bMaxZero_a2) (bOfRatQ dv₂.e1B))) byHi)
    let bAhi := bAdd (bOfRatQ (-dv₂.b)) (bMul byHi bC)
    let bLHS_origin := bMul b4 (bMul bKHi bAhi)
    let bRHS_origin_pos := bMul byHi (bSq (bAdd bM (bMul bdMax bMaxNeg_eA2)))
    let bRHS_origin_neg := bMul byHi (bSq (bAdd (bNeg bM) (bMul bdMax bMaxNeg_eA2)))
    let b4_origin := dv2OriginCheck dv₂ &&
      bIsNonneg bAhi &&
      bIsNonneg (bSub bLHS_origin bRHS_origin_pos) &&
      bIsNonneg (bSub bLHS_origin bRHS_origin_neg)
    diagQuadBranches123 ρHi dMax dv₀ dv₁ dv₂ bu bv bF0 bL1 bL2 || b4_origin

theorem diagQuadFeasPred2D_sound {ρHi dMax : ℚ}
    (hρ0 : 0 ≤ (ρHi : ℝ)) (hρ1 : (ρHi : ℝ) ≤ 1) (hdMax_pos : 0 < (dMax : ℝ))
    {dv₀ dv₁ dv₂ : DualVec7}
    (hdv0_ok : dv0DiagBaseCheck dv₀ = true)
    (hdv1_ok : dv1DiagSkewCheck dv₁ = true)
    {bu bv : Ball48}
    (hok : diagQuadFeasPred2D ρHi dMax dv₀ dv₁ dv₂ bu bv = true)
    {u v : ℝ} (hu : bu.contains u) (hv : bv.contains v)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1)
    {d : ℝ} (hd0 : 0 < d) (hd_le : d ≤ (dMax : ℝ)) :
    dualEvalR (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) u v ≤ bellmanK (ρHi : ℝ) u v := by
  unfold diagQuadFeasPred2D at hok
  dsimp only at hok
  cases hvac : bIsPos (bSub bu bv)
  · simp only [hvac, Bool.false_eq_true, ↓reduceIte] at hok
    have hu1 : u ≤ 1 := le_trans huv hv1
    have hv0 : 0 ≤ v := le_trans hu0 huv
    have hu' := bClamp01_sound hu hu0 hu1
    have hv' := bClamp01_sound hv hv0 hv1
    have heval_eq : dualEvalR (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) u v =
        dualEval dv₀ u v + d * dualEval dv₁ u v + d ^ 2 * dualEval dv₂ u v := by
      unfold diagQuadDual
      rw [dualEvalR_add, dualEvalR_add, dualEvalR_smul, dualEvalR_smul,
        dualEvalR_toR, dualEvalR_toR, dualEvalR_toR]
    have hρ_abs : |(ρHi : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
    rcases (Bool.or_eq_true _ _).mp hok with h123 | hb4
    · refine diagQuadBranches123_sound hρ0 hρ1 hdMax_pos hdv0_ok hdv1_ok h123
        hu hv hu0 huv hv1 ?_ ?_ ?_ hd0 hd_le
      · intro hF0_ok
        have hF0_sub := bSub_ok_imp hF0_ok
        have hbρ_ok : (bOfRatQ ρHi).ok = true := bBellmanK_bρ_ok_imp hF0_sub.1
        exact bSub_sound
          (bBellmanK_sound (bOfRatQ_sound hbρ_ok) hρ_abs hu' hu0 hu1 hv' hv0 hv1 hF0_sub.1)
          (bDualL_sound dv₀ hu' hu0 hu1 hv' hv0 hv1 hF0_sub.2) hF0_ok
      · intro hL1_ok
        exact bDualL_sound dv₁ hu' hu0 hu1 hv' hv0 hv1 hL1_ok
      · intro hL2_ok
        cases hsym : (dvSymmCheck dv₂ && decide (0 < dv₂.e1A))
        · simp only [hsym, Bool.false_eq_true, ↓reduceIte] at hL2_ok ⊢
          exact bDualL_sound dv₂ hu' hu0 hu1 hv' hv0 hv1 hL2_ok
        · simp only [hsym, ↓reduceIte] at hL2_ok ⊢
          exact bDualLSymmQuad_sound dv₂ ((Bool.and_eq_true _ _).mp hsym).1
            hu' hu0 hu1 hv' hv0 hv1 hL2_ok
    · have hb4_1 := (Bool.and_eq_true _ _).mp hb4
      have hb4_2 := (Bool.and_eq_true _ _).mp hb4_1.1
      have hb4_3 := (Bool.and_eq_true _ _).mp hb4_2.1
      have hdv2_ok : dv2OriginCheck dv₂ = true := hb4_3.1
      have hAhi_check := hb4_3.2
      have hpos_check := hb4_2.2
      have hneg_check := hb4_1.2
      have hAhi_ok := bIsNonneg_ok_imp hAhi_check
      have hAhi_add := bAdd_ok_imp hAhi_ok
      have hAhi_mul := bMul_ok_imp hAhi_add.2
      have hC_sub := bSub_ok_imp hAhi_mul.2
      have hC_mul1 := bMul_ok_imp hC_sub.1
      have hC_mul2 := bMul_ok_imp hC_sub.2
      have hC_add1 := bAdd_ok_imp hC_mul2.1
      have hC_mul2a := bMul_ok_imp hC_add1.1
      have hC_add2 := bAdd_ok_imp hC_add1.2
      have hC_mul2b := bMul_ok_imp hC_add2.1
      have hvhi := bUpperClamped01_sound hv' hv0 hv1
      have hyhi_c := (bSqrt_sound hvhi.1 hAhi_mul.1).2
      have hNeg_b2_c : (bOfRatQ (-dv₂.b)).contains (-(dv₂.b : ℝ)) := by
        simpa using bOfRatQ_sound hAhi_add.1
      have hNeg_eA2_c : (bOfRatQ (-dv₂.e1A)).contains (-(dv₂.e1A : ℝ)) := by
        simpa using bOfRatQ_sound hC_mul1.2
      have hMaxNeg_eA2_c : (bOfRatQ (max 0 (-dv₂.e1A))).contains (max 0 (-(dv₂.e1A : ℝ))) := by
        have h := bOfRatQ_sound hC_mul2a.2
        have hcast : ((max (0 : ℚ) (-dv₂.e1A) : ℚ) : ℝ) = max (0 : ℝ) (-(dv₂.e1A : ℝ)) := by
          by_cases hle : (0 : ℚ) ≤ -dv₂.e1A
          · rw [max_eq_right hle, max_eq_right (by exact_mod_cast hle)]; push_cast; rfl
          · have hlt : -dv₂.e1A ≤ 0 := le_of_not_ge hle
            rw [max_eq_left hlt, max_eq_left (by exact_mod_cast hlt)]; push_cast; rfl
        rwa [hcast] at h
      have ha2_ok : (bOfRatQ dv₂.a1).ok = true := bMaxZero_ok_imp hC_mul2b.2
      have hMaxZero_a2_c := bMaxZero_sound (bOfRatQ_sound ha2_ok) hC_mul2b.2
      have heB2_c := bOfRatQ_sound hC_add2.2
      have hC_c := bSub_sound (bMul_sound b2_sound hNeg_eA2_c hC_sub.1)
        (bMul_sound (bAdd_sound (bMul_sound b2_sound hMaxNeg_eA2_c hC_add1.1)
          (bAdd_sound (bMul_sound b2_sound hMaxZero_a2_c hC_add2.1) heB2_c hC_add1.2)
          hC_mul2.1) hyhi_c hC_sub.2) hAhi_mul.2
      have hAhi_c := bAdd_sound hNeg_b2_c (bMul_sound hyhi_c hC_c hAhi_add.2) hAhi_ok
      have hAhi_nn := bIsNonneg_sound hAhi_check hAhi_c
      have hpos_ok := bIsNonneg_ok_imp hpos_check
      have hpos_sub := bSub_ok_imp hpos_ok
      have hLHS_mul1 := bMul_ok_imp hpos_sub.1
      have hLHS_mul2 := bMul_ok_imp hLHS_mul1.2
      have hK_c : (bOfRatQ ((1 - ρHi * ρHi) / 8)).contains ((1 - (ρHi : ℝ) ^ 2) / 8) := by
        have h := bOfRatQ_sound hLHS_mul2.1
        push_cast at h
        simpa [sq] using h
      have hLHS_c := bMul_sound b4_sound (bMul_sound hK_c hAhi_c hLHS_mul1.2) hpos_sub.1
      have hRHS_pos_mul := bMul_ok_imp hpos_sub.2
      have hRHS_pos_add := bAdd_ok_imp (bSq_ok_imp hRHS_pos_mul.2)
      have hRHS_pos_m2 := bMul_ok_imp hRHS_pos_add.2
      have hM_c := bM_diag_sound hRHS_pos_add.1 hu' hv'
      have hdMax_c := bOfRatQ_sound hRHS_pos_m2.1
      have hRHS_pos_c := bMul_sound hyhi_c
        (bSq_sound (bAdd_sound hM_c (bMul_sound hdMax_c hMaxNeg_eA2_c hRHS_pos_add.2)
          (bSq_ok_imp hRHS_pos_mul.2)) hRHS_pos_mul.2)
        hpos_sub.2
      have hdisc_pos_diff := bIsNonneg_sound hpos_check (bSub_sound hLHS_c hRHS_pos_c hpos_ok)
      have hneg_ok := bIsNonneg_ok_imp hneg_check
      have hneg_sub := bSub_ok_imp hneg_ok
      have hRHS_neg_mul := bMul_ok_imp hneg_sub.2
      have hRHS_neg_add := bAdd_ok_imp (bSq_ok_imp hRHS_neg_mul.2)
      have hRHS_neg_m2 := bMul_ok_imp hRHS_neg_add.2
      have hRHS_neg_c := bMul_sound hyhi_c
        (bSq_sound (bAdd_sound (bNeg_sound hM_c hRHS_neg_add.1)
          (bMul_sound hdMax_c hMaxNeg_eA2_c hRHS_neg_add.2)
          (bSq_ok_imp hRHS_neg_mul.2)) hRHS_neg_mul.2)
        hneg_sub.2
      have hdisc_neg_diff := bIsNonneg_sound hneg_check (bSub_sound hLHS_c hRHS_neg_c hneg_ok)
      have hy_le : Real.sqrt v ≤ Real.sqrt ((((Nat.min (O48 + S48) ((bClamp01 bv).mid + (bClamp01 bv).rad) : Nat) : ℝ) - (O48 : ℝ)) / (S48 : ℝ)) :=
        Real.sqrt_le_sqrt hvhi.2.1
      have hyhi1 : Real.sqrt ((((Nat.min (O48 + S48) ((bClamp01 bv).mid + (bClamp01 bv).rad) : Nat) : ℝ) - (O48 : ℝ)) / (S48 : ℝ)) ≤ 1 :=
        Real.sqrt_le_one.mpr hvhi.2.2
      rw [heval_eq]
      exact origin_yhi_diag_quad_bound hρ0 hρ1 hdMax_pos hdv0_ok hdv1_ok hdv2_ok
        hu0 huv hv1 hy_le hyhi1 hd0 hd_le (by linarith only [hAhi_nn])
        (by linarith only [hdisc_pos_diff]) (by linarith only [hdisc_neg_diff])
  · have hsub_ok := bIsPos_ok_imp hvac
    have hlt := bIsPos_sound hvac (bSub_sound hu hv hsub_ok)
    linarith only [hlt, huv]

/-- Centered-form 2D quadratic feasibility predicate for `diagQuadDual dv₀ dv₁ dv₂ d`
    across ALL `0 < d ≤ dMax` on `(bu, bv) ⊆ [0, 1]^2`: tries `diagQuadFeasPred2D` first,
    then centered-form MVT bounds for `F₀`, `L₁`, `L₂` on interior boxes. -/
def diagQuadFeasPred2DCentered (ρHi dMax : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (bu bv : Ball48) : Bool :=
  if diagQuadFeasPred2D ρHi dMax dv₀ dv₁ dv₂ bu bv then true
  else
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
      let bL1 := bDualLCentered dv₁ bu' bv'
      let bL2 := bDualLCentered dv₂ bu' bv'
      let bF0 := bDualDiffCentered bρ dv₀ bu' bv'
      diagQuadBranches123 ρHi dMax dv₀ dv₁ dv₂ bu bv bF0 bL1 bL2

theorem diagQuadFeasPred2DCentered_sound {ρHi dMax : ℚ}
    (hρ0 : 0 ≤ (ρHi : ℝ)) (hρ1 : (ρHi : ℝ) ≤ 1) (hdMax_pos : 0 < (dMax : ℝ))
    {dv₀ dv₁ dv₂ : DualVec7}
    (hdv0_ok : dv0DiagBaseCheck dv₀ = true)
    (hdv1_ok : dv1DiagSkewCheck dv₁ = true)
    {bu bv : Ball48}
    (hok : diagQuadFeasPred2DCentered ρHi dMax dv₀ dv₁ dv₂ bu bv = true)
    {u v : ℝ} (hu : bu.contains u) (hv : bv.contains v)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1)
    {d : ℝ} (hd0 : 0 < d) (hd_le : d ≤ (dMax : ℝ)) :
    dualEvalR (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) u v ≤ bellmanK (ρHi : ℝ) u v := by
  unfold diagQuadFeasPred2DCentered at hok
  dsimp only at hok
  cases hdirect : diagQuadFeasPred2D ρHi dMax dv₀ dv₁ dv₂ bu bv
  · simp only [hdirect, Bool.false_eq_true, ↓reduceIte] at hok
    set bu' := bClamp01 bu
    set bv' := bClamp01 bv
    set bρ := bOfRatQ ρHi
    set p := bClamp01 (bDiv (bAdd b1 bρ) b2)
    set dp := bClamp01 (bDiv (bSub b1 bρ) b2)
    set s1 := bAdd (bMul p bu') (bMul dp bv')
    set s2 := bAdd (bMul dp bu') (bMul p bv')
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
      have hu' : bu'.contains u := bClamp01_sound hu hu0 (le_trans huv hv1)
      have hv' : bv'.contains v := bClamp01_sound hv (le_trans hu0 huv) hv1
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
      have hρ_abs : |(ρHi : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
      have hρ_b := abs_le.mp hρ_abs
      have hp_c : p.contains ((1 + (ρHi : ℝ)) / 2) :=
        bClamp01_sound (bDiv_sound (bAdd_sound b1_sound hρ_c (bDiv_ok_imp hp_raw_ok).1) b2_sound hp_raw_ok).2
          (by linarith) (by linarith)
      have hd_c : dp.contains ((1 - (ρHi : ℝ)) / 2) :=
        bClamp01_sound (bDiv_sound (bSub_sound b1_sound hρ_c (bDiv_ok_imp hd_raw_ok).1) b2_sound hd_raw_ok).2
          (by linarith) (by linarith)
      have hs_pos : ∀ x y, bu'.contains x → bv'.contains y →
          0 < ((1 + (ρHi : ℝ)) / 2) * x + ((1 - (ρHi : ℝ)) / 2) * y ∧
          0 < ((1 - (ρHi : ℝ)) / 2) * x + ((1 + (ρHi : ℝ)) / 2) * y := fun x y hx hy => by
        have hs1_c := bAdd_sound (bMul_sound hp_c hx hs1_a.1) (bMul_sound hd_c hy hs1_a.2) (bIsPos_ok_imp hpos_s1)
        have hs2_a := bAdd_ok_imp (bIsPos_ok_imp hpos_s2)
        have hs2_c := bAdd_sound (bMul_sound hd_c hx hs2_a.1) (bMul_sound hp_c hy hs2_a.2) (bIsPos_ok_imp hpos_s2)
        exact ⟨bIsPos_sound hpos_s1 hs1_c, bIsPos_sound hpos_s2 hs2_c⟩
      refine diagQuadBranches123_sound hρ0 hρ1 hdMax_pos hdv0_ok hdv1_ok hok
        hu hv hu0 huv hv1 ?_ ?_ ?_ hd0 hd_le
      · intro hF0_ok
        exact bDualDiffCentered_sound dv₀ hρ_c hρ_abs hu' hv' hbu_bounds hbv_bounds hs_pos hF0_ok
      · intro hL1_ok
        exact bDualLCentered_sound dv₁ hu' hv' hbu_bounds hbv_bounds hL1_ok
      · intro hL2_ok
        exact bDualLCentered_sound dv₂ hu' hv' hbu_bounds hbv_bounds hL2_ok
  · exact diagQuadFeasPred2D_sound hρ0 hρ1 hdMax_pos hdv0_ok hdv1_ok hdirect hu hv hu0 huv hv1 hd0 hd_le

private def quadNonnegOnInterval (c0 c1 c2 dMax : ℚ) : Bool :=
  if c2 ≤ 0 then
    decide (0 ≤ c0 ∧ 0 ≤ c0 + dMax * c1 + dMax * dMax * c2)
  else
    decide (0 ≤ c0 ∧ 0 ≤ c0 + dMax * c1 + dMax * dMax * c2 ∧
      (0 ≤ c1 ∨ 2 * c2 * dMax ≤ -c1 ∨ c1 * c1 ≤ 4 * c0 * c2))

private lemma quadNonnegOnInterval_sound {c0 c1 c2 dMax : ℚ}
    (hok : quadNonnegOnInterval c0 c1 c2 dMax = true)
    {d : ℝ} (hd0 : 0 ≤ d) (hdMax : d ≤ (dMax : ℝ)) (hdMax_pos : 0 < (dMax : ℝ)) :
    0 ≤ (c0 : ℝ) + d * (c1 : ℝ) + d ^ 2 * (c2 : ℝ) := by
  unfold quadNonnegOnInterval at hok
  by_cases hc2_le : c2 ≤ 0
  · simp only [hc2_le, ↓reduceIte] at hok
    have hq := of_decide_eq_true hok
    have hc0 : (0 : ℝ) ≤ (c0 : ℝ) := by exact_mod_cast hq.1
    have hend : (0 : ℝ) ≤ (c0 : ℝ) + (dMax : ℝ) * (c1 : ℝ) + (dMax : ℝ) ^ 2 * (c2 : ℝ) := by
      have h : (0 : ℝ) ≤ ((c0 + dMax * c1 + dMax * dMax * c2 : ℚ) : ℝ) := by exact_mod_cast hq.2
      push_cast at h; linarith
    have hc2 : (c2 : ℝ) ≤ 0 := by exact_mod_cast hc2_le
    set t := d / (dMax : ℝ)
    have ht0 : 0 ≤ t := div_nonneg hd0 hdMax_pos.le
    have ht1 : t ≤ 1 := (div_le_one hdMax_pos).mpr hdMax
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hdt : d = t * (dMax : ℝ) := by dsimp [t]; field_simp [hdMax_pos.ne']
    have hid : (c0 : ℝ) + d * (c1 : ℝ) + d ^ 2 * (c2 : ℝ) =
        (1 - t) * (c0 : ℝ) + t * ((c0 : ℝ) + (dMax : ℝ) * (c1 : ℝ) + (dMax : ℝ) ^ 2 * (c2 : ℝ)) +
          d * ((dMax : ℝ) - d) * (-(c2 : ℝ)) := by
      rw [hdt]; ring
    rw [hid]
    have h3 : 0 ≤ d * ((dMax : ℝ) - d) * (-(c2 : ℝ)) :=
      mul_nonneg (mul_nonneg hd0 (sub_nonneg.mpr hdMax)) (neg_nonneg.mpr hc2)
    linarith [mul_nonneg h1t hc0, mul_nonneg ht0 hend]
  · simp only [hc2_le, ↓reduceIte] at hok
    have hc2_pos : (0 : ℝ) < (c2 : ℝ) := by exact_mod_cast (lt_of_not_ge hc2_le)
    have hq := of_decide_eq_true hok
    have hc0 : (0 : ℝ) ≤ (c0 : ℝ) := by exact_mod_cast hq.1
    have hend : (0 : ℝ) ≤ (c0 : ℝ) + (dMax : ℝ) * (c1 : ℝ) + (dMax : ℝ) ^ 2 * (c2 : ℝ) := by
      have h : (0 : ℝ) ≤ ((c0 + dMax * c1 + dMax * dMax * c2 : ℚ) : ℝ) := by exact_mod_cast hq.2.1
      push_cast at h; linarith
    rcases hq.2.2 with hc1_nn | hslope | hdisc
    · have hc1 : (0 : ℝ) ≤ (c1 : ℝ) := by exact_mod_cast hc1_nn
      positivity
    · have hsl : 2 * (c2 : ℝ) * (dMax : ℝ) ≤ -(c1 : ℝ) := by
        have h : ((2 * c2 * dMax : ℚ) : ℝ) ≤ ((-c1 : ℚ) : ℝ) := by exact_mod_cast hslope
        push_cast at h; linarith
      have hdd : d + (dMax : ℝ) ≤ 2 * (dMax : ℝ) := by linarith
      have hfac : (c0 : ℝ) + d * (c1 : ℝ) + d ^ 2 * (c2 : ℝ) =
          ((c0 : ℝ) + (dMax : ℝ) * (c1 : ℝ) + (dMax : ℝ) ^ 2 * (c2 : ℝ)) +
            ((dMax : ℝ) - d) * (-(c1 : ℝ) - (c2 : ℝ) * (d + (dMax : ℝ))) := by ring
      have hterm : 0 ≤ -(c1 : ℝ) - (c2 : ℝ) * (d + (dMax : ℝ)) := by nlinarith
      rw [hfac]
      exact add_nonneg hend (mul_nonneg (sub_nonneg.mpr hdMax) hterm)
    · have hds : (c1 : ℝ) ^ 2 ≤ 4 * (c0 : ℝ) * (c2 : ℝ) := by
        have h : ((c1 * c1 : ℚ) : ℝ) ≤ ((4 * c0 * c2 : ℚ) : ℝ) := by exact_mod_cast hdisc
        push_cast at h; linarith
      have hid : 4 * (c2 : ℝ) * ((c0 : ℝ) + d * (c1 : ℝ) + d ^ 2 * (c2 : ℝ)) =
          (2 * (c2 : ℝ) * d + (c1 : ℝ)) ^ 2 + (4 * (c0 : ℝ) * (c2 : ℝ) - (c1 : ℝ) ^ 2) := by ring
      have hrhs : 0 ≤ (2 * (c2 : ℝ) * d + (c1 : ℝ)) ^ 2 +
          (4 * (c0 : ℝ) * (c2 : ℝ) - (c1 : ℝ) ^ 2) :=
        add_nonneg (sq_nonneg _) (sub_nonneg.mpr hds)
      nlinarith

private def bDualObjOnBox (B : MidRhoBasis) (bTh : List Ball48) (bt2 : Ball48)
    (cBox : RatInterval) (dv : DualVec7) : Ball48 :=
  let cCompBox := comp01Interval cBox
  let bu := bEvalUBoxOfT2 B.powers B.mMax bTh bt2 cBox
  let buComp := bEvalUBoxOfT2 B.powers B.mMax bTh bt2 cCompBox
  let bc := bClamp01 cBox.toBall
  let bcComp := bClamp01 cCompBox.toBall
  let lin := bAdd (bOfRatQ dv.b)
    (bAdd (bMul (bOfRatQ dv.a0) bc) (bMul (bOfRatQ dv.a1) bc))
  let e := bAdd
    (bAdd (bMul (bOfRatQ dv.e0A) (bSub bu bc)) (bMul (bOfRatQ dv.e0B) (bSub buComp bcComp)))
    (bAdd (bMul (bOfRatQ dv.e1A) (bSub bu bc)) (bMul (bOfRatQ dv.e1B) (bSub buComp bcComp)))
  bAdd lin e

private lemma bDualObjOnBox_sound
    (B : MidRhoBasis) {bTh : List Ball48} {bt2 : Ball48} {cBox : RatInterval} {dv : DualVec7}
    {ρ c₀ c₁ : ℝ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hc₀_mem : cBox.mem c₀) (hc₀_0 : 0 ≤ c₀) (hc₀_1 : c₀ ≤ 1)
    (hc₁_mem : cBox.mem c₁) (hc₁_0 : 0 ≤ c₁) (hc₁_1 : c₁ ≤ 1)
    (hd0 : cBox.loD ≠ 0) (hd1 : cBox.hiD ≠ 0)
    (hok : (bDualObjOnBox B bTh bt2 cBox dv).ok = true) :
    (bDualObjOnBox B bTh bt2 cBox dv).contains (dualObjR (evalUBasis B ρ) dv.toR c₀ c₁) := by
  unfold bDualObjOnBox at hok ⊢
  dsimp only at hok ⊢
  have ha := bAdd_ok_imp hok
  have hlin := bAdd_ok_imp ha.1
  have ha01 := bAdd_ok_imp hlin.2
  have hm_a0 := bMul_ok_imp ha01.1
  have hm_a1 := bMul_ok_imp ha01.2
  have he := bAdd_ok_imp ha.2
  have he0 := bAdd_ok_imp he.1
  have he1 := bAdd_ok_imp he.2
  have hm_e0A := bMul_ok_imp he0.1
  have hm_e0B := bMul_ok_imp he0.2
  have hm_e1A := bMul_ok_imp he1.1
  have hm_e1B := bMul_ok_imp he1.2
  have hs_e0A := bSub_ok_imp hm_e0A.2
  have hs_e0B := bSub_ok_imp hm_e0B.2
  have hbc_ok : cBox.toBall.ok = true := bClamp01_ok_imp' hs_e0A.2
  have hbcComp_ok : (comp01Interval cBox).toBall.ok = true := bClamp01_ok_imp' hs_e0B.2
  have hbc0 := bClamp01_sound (cBox.toBall_sound hc₀_mem hbc_ok) hc₀_0 hc₀_1
  have hbc1 := bClamp01_sound (cBox.toBall_sound hc₁_mem hbc_ok) hc₁_0 hc₁_1
  have h1c₀_mem := comp01Interval_mem hc₀_mem
  have h1c₁_mem := comp01Interval_mem hc₁_mem
  have hbcComp0 := bClamp01_sound ((comp01Interval cBox).toBall_sound h1c₀_mem hbcComp_ok)
    (by linarith) (by linarith)
  have hbcComp1 := bClamp01_sound ((comp01Interval cBox).toBall_sound h1c₁_mem hbcComp_ok)
    (by linarith) (by linarith)
  have hbu0 : (bEvalUBoxOfT2 B.powers B.mMax bTh bt2 cBox).contains (evalUBasis B ρ c₀) := by
    simpa [evalUBasis, MidRhoBasis.powersQ] using
      bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2 hc₀_mem hc₀_0 hc₀_1 hd0 hd1 hs_e0A.1
  have hbu1 : (bEvalUBoxOfT2 B.powers B.mMax bTh bt2 cBox).contains (evalUBasis B ρ c₁) := by
    simpa [evalUBasis, MidRhoBasis.powersQ] using
      bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2 hc₁_mem hc₁_0 hc₁_1 hd0 hd1 hs_e0A.1
  have hcomp_dens : (comp01Interval cBox).loD ≠ 0 ∧ (comp01Interval cBox).hiD ≠ 0 := by
    unfold comp01Interval; exact ⟨Rat.den_nz _, Rat.den_nz _⟩
  have hbuComp0 : (bEvalUBoxOfT2 B.powers B.mMax bTh bt2 (comp01Interval cBox)).contains
      (evalUBasis B ρ (1 - c₀)) := by
    simpa [evalUBasis, MidRhoBasis.powersQ] using
      bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2 h1c₀_mem (by linarith) (by linarith)
        hcomp_dens.1 hcomp_dens.2 hs_e0B.1
  have hbuComp1 : (bEvalUBoxOfT2 B.powers B.mMax bTh bt2 (comp01Interval cBox)).contains
      (evalUBasis B ρ (1 - c₁)) := by
    simpa [evalUBasis, MidRhoBasis.powersQ] using
      bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2 h1c₁_mem (by linarith) (by linarith)
        hcomp_dens.1 hcomp_dens.2 hs_e0B.1
  have hlin_c := bAdd_sound (bOfRatQ_sound hlin.1)
    (bAdd_sound (bMul_sound (bOfRatQ_sound hm_a0.1) hbc0 ha01.1)
      (bMul_sound (bOfRatQ_sound hm_a1.1) hbc1 ha01.2) hlin.2) ha.1
  have he_c := bAdd_sound
    (bAdd_sound
      (bMul_sound (bOfRatQ_sound hm_e0A.1) (bSub_sound hbu0 hbc0 hm_e0A.2) he0.1)
      (bMul_sound (bOfRatQ_sound hm_e0B.1) (bSub_sound hbuComp0 hbcComp0 hm_e0B.2) he0.2) he.1)
    (bAdd_sound
      (bMul_sound (bOfRatQ_sound hm_e1A.1) (bSub_sound hbu1 hbc1 hm_e1A.2) he1.1)
      (bMul_sound (bOfRatQ_sound hm_e1B.1) (bSub_sound hbuComp1 hbcComp1 hm_e1B.2) he1.2) he.2) ha.2
  have hres := bAdd_sound hlin_c he_c hok
  unfold dualObjR DualVec7.toR
  convert hres using 1
  ring

private lemma symm_diff2_eq_deriv2 {f f' f'' : ℝ → ℝ} {m d : ℝ}
    (hd_pos : 0 < d)
    (hcont_f : ContinuousOn f (Set.Icc (m - d) (m + d)))
    (hderiv_f : ∀ x ∈ Set.Ioo (m - d) (m + d), HasDerivAt f (f' x) x)
    (hcont_f' : ContinuousOn f' (Set.Icc (m - d) (m + d)))
    (hderiv_f' : ∀ x ∈ Set.Ioo (m - d) (m + d), HasDerivAt f' (f'' x) x) :
    ∃ ξ ∈ Set.Ioo (m - d) (m + d),
      f (m - d) + f (m + d) - 2 * f m = d ^ 2 * f'' ξ := by
  set g : ℝ → ℝ := fun t => (f (m - t) + f (m + t)) / 2 - f m
  set g' : ℝ → ℝ := fun t => (f' (m + t) - f' (m - t)) / 2
  set h : ℝ → ℝ := fun t => t ^ 2 / 2
  set h' : ℝ → ℝ := fun t => t
  have hcont_g : ContinuousOn g (Set.Icc 0 d) := by
    refine ContinuousOn.sub (ContinuousOn.div_const (ContinuousOn.add ?_ ?_) 2) continuousOn_const
    · exact hcont_f.comp (continuous_const.sub continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1, hd_pos]⟩)
    · exact hcont_f.comp (continuous_const.add continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.1, hd_pos], by linarith [ht.2]⟩)
  have hderiv_g : ∀ t ∈ Set.Ioo 0 d, HasDerivAt g (g' t) t := fun t ht => by
    have hmt_in : m - t ∈ Set.Ioo (m - d) (m + d) := ⟨by linarith [ht.2], by linarith [ht.1, hd_pos]⟩
    have hpt_in : m + t ∈ Set.Ioo (m - d) (m + d) := ⟨by linarith [ht.1, hd_pos], by linarith [ht.2]⟩
    have hd1 := (hderiv_f (m - t) hmt_in).comp t ((hasDerivAt_const t m).fun_sub (hasDerivAt_id' t))
    have hd2 := (hderiv_f (m + t) hpt_in).comp t ((hasDerivAt_const t m).fun_add (hasDerivAt_id' t))
    exact (((hd1.fun_add hd2).div_const 2).fun_sub (hasDerivAt_const t (f m))).congr_deriv
      (by dsimp [g']; ring)
  have hcont_h : ContinuousOn h (Set.Icc 0 d) :=
    ((continuous_pow 2).div_const 2).continuousOn
  have hderiv_h : ∀ t ∈ Set.Ioo 0 d, HasDerivAt h (h' t) t := fun t _ => by
    simpa [h, h'] using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
  obtain ⟨τ, hτ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' hd_pos hcont_g hderiv_g h h' hcont_h hderiv_h
  have hm_sub_lt : m - τ < m + τ := by linarith [hτ.1]
  have hsub_f' : Set.Icc (m - τ) (m + τ) ⊆ Set.Icc (m - d) (m + d) := fun x hx =>
    ⟨by linarith [hx.1, hτ.2], by linarith [hx.2, hτ.2]⟩
  have hderiv_f'_sub : ∀ x ∈ Set.Ioo (m - τ) (m + τ), HasDerivAt f' (f'' x) x := fun x hx =>
    hderiv_f' x ⟨by linarith [hx.1, hτ.2], by linarith [hx.2, hτ.2]⟩
  obtain ⟨ξ, hξ, hslope2⟩ := exists_hasDerivAt_eq_slope f' f'' hm_sub_lt (hcont_f'.mono hsub_f') hderiv_f'_sub
  have hξ_in : ξ ∈ Set.Ioo (m - d) (m + d) := ⟨by linarith [hξ.1, hτ.2], by linarith [hξ.2, hτ.2]⟩
  have hden2 : 0 < (m + τ) - (m - τ) := by linarith [hτ.1]
  have heq2 : f' (m + τ) - f' (m - τ) = f'' ξ * (2 * τ) := by
    have h2t : (m + τ) - (m - τ) = 2 * τ := by ring
    rw [hslope2, ← h2t, div_mul_cancel₀ _ hden2.ne']
  have hg0 : g 0 = 0 := by dsimp [g]; ring
  have hh0 : h 0 = 0 := by dsimp [h]; ring
  have hτ_ne : τ ≠ 0 := hτ.1.ne'
  have hmain : (d ^ 2 / 2) * (f'' ξ * τ) = ((f (m - d) + f (m + d)) / 2 - f m) * τ := by
    have hr := hratio
    dsimp [g, g', h, h'] at hr
    rw [show (f (m - 0) + f (m + 0)) / 2 - f m = 0 by ring, show (0 : ℝ) ^ 2 / 2 = 0 by ring,
      sub_zero, sub_zero, heq2] at hr
    calc (d ^ 2 / 2) * (f'' ξ * τ)
        = (d ^ 2 / 2) * ((f'' ξ * (2 * τ)) / 2) := by ring
      _ = ((f (m - d) + f (m + d)) / 2 - f m) * τ := hr
  have hdiv : (d ^ 2 / 2) * f'' ξ = (f (m - d) + f (m + d)) / 2 - f m := by
    exact mul_right_cancel₀ hτ_ne (by linarith only [hmain])
  exact ⟨ξ, hξ_in, by linarith only [hdiv]⟩

private lemma evalUBasis_symm_diff2_eq_deriv2
    (B : MidRhoBasis) {ρ m d : ℝ} (hpos : 0 < m - d) (hd0 : 0 < d) :
    ∃ ξ ∈ Set.Ioo (m - d) (m + d),
      evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d) - 2 * evalUBasis B ρ m =
        d ^ 2 * evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ := by
  have hcont_U : ContinuousOn (evalUBasis B ρ) (Set.Icc (m - d) (m + d)) := fun x hx =>
    (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
      (lt_of_lt_of_le hpos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U : ∀ x ∈ Set.Ioo (m - d) (m + d),
      HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x) x := fun x hx =>
    hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hpos hx.1)
  have hcont_U' : ContinuousOn (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) (Set.Icc (m - d) (m + d)) :=
    fun x hx => (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
      (lt_of_lt_of_le hpos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U' : ∀ x ∈ Set.Ioo (m - d) (m + d),
      HasDerivAt (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
        (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x) x := fun x hx =>
    hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hpos hx.1)
  exact symm_diff2_eq_deriv2 hd0 hcont_U hderiv_U hcont_U' hderiv_U'

private def dv2SymmSignCheck (dv₂ : DualVec7) : Bool :=
  decide (dv₂.a0 = dv₂.a1 ∧ dv₂.e0A = dv₂.e1A ∧ dv₂.e0B = dv₂.e1B ∧
    dv₂.e1A ≤ 0 ∧ 0 ≤ dv₂.e1B)

private def dv2SymmSignCheckAny (dv₂ : DualVec7) : Bool :=
  decide (dv₂.a0 = dv₂.a1 ∧ dv₂.e0A = dv₂.e1A ∧ dv₂.e0B = dv₂.e1B ∧
    0 ≤ dv₂.e1B)

private def bDualObjOnBoxCentered (B : MidRhoBasis) (bTh : List Ball48) (bt2 : Ball48)
    (mBox cBox : RatInterval) (dMax : ℚ) (dv₂ : DualVec7) : Ball48 :=
  let mCompBox := comp01Interval mBox
  let cCompBox := comp01Interval cBox
  if !cCompBox.toBall.ok then cCompBox.toBall
  else
    let buM := bEvalUBoxOfT2 B.powers B.mMax bTh bt2 mBox
    let buCompM := bEvalUBoxOfT2 B.powers B.mMax bTh bt2 mCompBox
    let bm := bClamp01 mBox.toBall
    let bmComp := bClamp01 mCompBox.toBall
    let bu2Comp := bEvalU''OfT2 B.powers B.mMax bTh bt2 cCompBox.toBall
    let bu2CompNeg := bNeg (bMaxZero (bNeg bu2Comp))
    let bdMaxSq := bSq (bOfRatQ dMax)
    let bCompTerm := bAdd (bMul b2 (bSub buCompM bmComp)) (bMul bdMaxSq bu2CompNeg)
    bAdd
      (bAdd (bOfRatQ dv₂.b) (bMul (bMul b2 (bOfRatQ dv₂.a1)) bm))
      (bAdd (bMul (bMul b2 (bOfRatQ dv₂.e1A)) (bSub buM bm))
        (bMul (bOfRatQ dv₂.e1B) bCompTerm))

private lemma bDualObjOnBoxCentered_sound
    (B : MidRhoBasis) {rBox mBox cBox : RatInterval} {bTh : List Ball48} {bt2 : Ball48}
    {dMax u2Lo u2Hi : ℚ} {dv₂ : DualVec7} {ρ m d : ℝ}
    (hsym : dv2SymmSignCheck dv₂ = true)
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hm_mem : mBox.mem m) (hm_dens : mBox.loD ≠ 0 ∧ mBox.hiD ≠ 0)
    (hc₀_mem : cBox.mem (m - d)) (hc₁_mem : cBox.mem (m + d))
    (hc₀_pos : 0 < m - d) (hc₁_lt1 : m + d < 1)
    (hd0 : 0 < d) (hd_le : d ≤ (dMax : ℝ))
    (hu2_ok : evalU''Bounds_ok B rBox cBox u2Lo u2Hi = true)
    (hu2Hi_le0 : u2Hi ≤ 0)
    (hok : (bDualObjOnBoxCentered B bTh bt2 mBox cBox dMax dv₂).ok = true) :
    ∃ v : ℝ, (bDualObjOnBoxCentered B bTh bt2 mBox cBox dMax dv₂).contains v ∧
      v ≤ dualObjR (evalUBasis B ρ) dv₂.toR (m - d) (m + d) := by
  unfold bDualObjOnBoxCentered at hok ⊢
  dsimp only at hok ⊢
  have hcb_split : (comp01Interval cBox).toBall.ok = true ∧
      (bAdd
        (bAdd (bOfRatQ dv₂.b) (bMul (bMul b2 (bOfRatQ dv₂.a1)) (bClamp01 mBox.toBall)))
        (bAdd (bMul (bMul b2 (bOfRatQ dv₂.e1A))
            (bSub (bEvalUBoxOfT2 B.powers B.mMax bTh bt2 mBox) (bClamp01 mBox.toBall)))
          (bMul (bOfRatQ dv₂.e1B)
            (bAdd (bMul b2 (bSub (bEvalUBoxOfT2 B.powers B.mMax bTh bt2 (comp01Interval mBox))
                (bClamp01 (comp01Interval mBox).toBall)))
              (bMul (bSq (bOfRatQ dMax))
                (bNeg (bMaxZero (bNeg (bEvalU''OfT2 B.powers B.mMax bTh bt2 (comp01Interval cBox).toBall))))))))).ok = true := by
    by_cases hcc : (comp01Interval cBox).toBall.ok = true
    · simp only [hcc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      exact ⟨hcc, hok⟩
    · simp [hcc] at hok
  rcases hcb_split with ⟨hcComp_ok, hok⟩
  have hcc_if : (!(comp01Interval cBox).toBall.ok) = false := by simp [hcComp_ok]
  simp only [hcc_if, Bool.false_eq_true, ↓reduceIte]
  have ha := bAdd_ok_imp hok
  have hlin := bAdd_ok_imp ha.1
  have hm_a := bMul_ok_imp hlin.2
  have hm_2a := bMul_ok_imp hm_a.1
  have he := bAdd_ok_imp ha.2
  have hm_eA := bMul_ok_imp he.1
  have hm_2eA := bMul_ok_imp hm_eA.1
  have hs_eA := bSub_ok_imp hm_eA.2
  have hm_eB := bMul_ok_imp he.2
  have ha_comp := bAdd_ok_imp hm_eB.2
  have hm_2c := bMul_ok_imp ha_comp.1
  have hs_comp := bSub_ok_imp hm_2c.2
  have hm_d2 := bMul_ok_imp ha_comp.2
  have hbm_ok : mBox.toBall.ok = true := bClamp01_ok_imp' hs_eA.2
  have hbmComp_ok : (comp01Interval mBox).toBall.ok = true := bClamp01_ok_imp' hs_comp.2
  have hm_0 : 0 ≤ m := by linarith only [hc₀_pos, hd0]
  have hm_1 : m ≤ 1 := by linarith only [hc₁_lt1, hd0]
  have hbm := bClamp01_sound (mBox.toBall_sound hm_mem hbm_ok) hm_0 hm_1
  have h1m_mem := comp01Interval_mem hm_mem
  have hbmComp := bClamp01_sound ((comp01Interval mBox).toBall_sound h1m_mem hbmComp_ok)
    (by linarith only [hm_1]) (by linarith only [hm_0])
  have hbuM : (bEvalUBoxOfT2 B.powers B.mMax bTh bt2 mBox).contains (evalUBasis B ρ m) := by
    simpa [evalUBasis, MidRhoBasis.powersQ] using
      bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2 hm_mem hm_0 hm_1 hm_dens.1 hm_dens.2 hs_eA.1
  have hmComp_dens : (comp01Interval mBox).loD ≠ 0 ∧ (comp01Interval mBox).hiD ≠ 0 :=
    comp01Interval_den_ne_zero mBox
  have hbuCompM : (bEvalUBoxOfT2 B.powers B.mMax bTh bt2 (comp01Interval mBox)).contains
      (evalUBasis B ρ (1 - m)) := by
    simpa [evalUBasis, MidRhoBasis.powersQ] using
      bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2 h1m_mem (by linarith only [hm_1])
        (by linarith only [hm_0]) hmComp_dens.1 hmComp_dens.2 hs_comp.1
  have h1m_pos : 0 < (1 - m) - d := by linarith only [hc₁_lt1]
  obtain ⟨ξc, hξc, hdiff_comp⟩ := evalUBasis_symm_diff2_eq_deriv2 B (ρ := ρ) h1m_pos hd0
  have hξc_orig_mem : cBox.mem (1 - ξc) := by
    have hlo : m - d < 1 - ξc := by linarith only [hξc.2]
    have hhi : 1 - ξc < m + d := by linarith only [hξc.1]
    exact ⟨le_trans hc₀_mem.1 hlo.le, le_trans hhi.le hc₁_mem.2⟩
  have hξc_mem : (comp01Interval cBox).mem ξc := by
    simpa [sub_sub_cancel] using comp01Interval_mem hξc_orig_mem
  have hξc_nn : 0 ≤ ξc := le_trans h1m_pos.le hξc.1.le
  have hneg_max_ok := bNeg_ok_imp hm_d2.2
  have hmax_ok := bMaxZero_ok_imp hneg_max_ok
  have hbu2Comp_ok : (bEvalU''OfT2 B.powers B.mMax bTh bt2 (comp01Interval cBox).toBall).ok = true :=
    bNeg_ok_imp hmax_ok
  have hbu2Comp_c : (bEvalU''OfT2 B.powers B.mMax bTh bt2 (comp01Interval cBox).toBall).contains
      (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξc) := by
    simpa [MidRhoBasis.powersQ] using
      bEvalU''OfT2_sound B.powers B.mMax hTh ht2
        ((comp01Interval cBox).toBall_sound hξc_mem hcComp_ok) hξc_nn hbu2Comp_ok
  set u2c := evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξc
  have hbu2CompNeg_c :
      (bNeg (bMaxZero (bNeg (bEvalU''OfT2 B.powers B.mMax bTh bt2 (comp01Interval cBox).toBall)))).contains
        (min 0 u2c) := by
    have hmax := bMaxZero_sound (bNeg_sound hbu2Comp_c hmax_ok) hneg_max_ok
    have hneg := bNeg_sound hmax hm_d2.2
    have heq : min 0 u2c = -max 0 (-u2c) := by
      rcases le_or_gt 0 u2c with h | h
      · rw [min_eq_left h, max_eq_left (by linarith), neg_zero]
      · rw [min_eq_right h.le, max_eq_right (by linarith), neg_neg]
    rwa [heq]
  have hlin_c := bAdd_sound (bOfRatQ_sound hlin.1)
    (bMul_sound (bMul_sound b2_sound (bOfRatQ_sound hm_2a.2) hm_a.1) hbm hlin.2) ha.1
  have heA_c := bMul_sound (bMul_sound b2_sound (bOfRatQ_sound hm_2eA.2) hm_eA.1)
    (bSub_sound hbuM hbm hm_eA.2) he.1
  have hcomp_c := bAdd_sound
    (bMul_sound b2_sound (bSub_sound hbuCompM hbmComp hm_2c.2) ha_comp.1)
    (bMul_sound (bSq_sound (bOfRatQ_sound (bSq_ok_imp hm_d2.1)) hm_d2.1) hbu2CompNeg_c ha_comp.2)
    hm_eB.2
  have heB_c := bMul_sound (bOfRatQ_sound hm_eB.1) hcomp_c he.2
  have hres := bAdd_sound hlin_c (bAdd_sound heA_c heB_c ha.2) hok
  set v : ℝ := ((dv₂.b : ℝ) + 2 * (dv₂.a1 : ℝ) * m) +
    (2 * (dv₂.e1A : ℝ) * (evalUBasis B ρ m - m) +
      (dv₂.e1B : ℝ) * (2 * (evalUBasis B ρ (1 - m) - (1 - m)) + ((dMax : ℝ) * (dMax : ℝ)) * min 0 u2c))
  refine ⟨v, hres, ?_⟩
  have hq := of_decide_eq_true hsym
  have ha01 : (dv₂.a0 : ℝ) = (dv₂.a1 : ℝ) := by exact_mod_cast hq.1
  have he01A : (dv₂.e0A : ℝ) = (dv₂.e1A : ℝ) := by exact_mod_cast hq.2.1
  have he01B : (dv₂.e0B : ℝ) = (dv₂.e1B : ℝ) := by exact_mod_cast hq.2.2.1
  have heA_le0 : (dv₂.e1A : ℝ) ≤ 0 := by exact_mod_cast hq.2.2.2.1
  have heB_nn : 0 ≤ (dv₂.e1B : ℝ) := by exact_mod_cast hq.2.2.2.2
  obtain ⟨ξm, hξm, hdiff_m⟩ := evalUBasis_symm_diff2_eq_deriv2 B (ρ := ρ) hc₀_pos hd0
  have hξm_mem : cBox.mem ξm :=
    ⟨le_trans hc₀_mem.1 hξm.1.le, le_trans hξm.2.le hc₁_mem.2⟩
  have hu2m_lt : evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξm < (u2Hi : ℝ) :=
    (evalU''Bounds_sound B rBox cBox u2Lo u2Hi hu2_ok hband hρ_mem hρ_abs hξm_mem
      (lt_trans hc₀_pos hξm.1).le).2
  have hu2Hi_r : (u2Hi : ℝ) ≤ 0 := by exact_mod_cast hu2Hi_le0
  have hU_conc : evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d) ≤ 2 * evalUBasis B ρ m := by
    have hd2_nn : 0 ≤ d ^ 2 := sq_nonneg d
    have hmul : d ^ 2 * evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξm ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd2_nn (le_trans hu2m_lt.le hu2Hi_r)
    linarith only [hdiff_m, hmul]
  have htermA : 2 * (dv₂.e1A : ℝ) * (evalUBasis B ρ m - m) ≤
      (dv₂.e1A : ℝ) * (evalUBasis B ρ (m - d) - (m - d)) +
        (dv₂.e1A : ℝ) * (evalUBasis B ρ (m + d) - (m + d)) := by
    have hle : (dv₂.e1A : ℝ) * (evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d) - 2 * m) ≥
        (dv₂.e1A : ℝ) * (2 * evalUBasis B ρ m - 2 * m) :=
      mul_le_mul_of_nonpos_left (by linarith only [hU_conc]) heA_le0
    linarith only [hle]
  have hmin_le1 : min 0 u2c ≤ 0 := min_le_left 0 u2c
  have hmin_le2 : min 0 u2c ≤ u2c := min_le_right 0 u2c
  have hd2_le : d ^ 2 ≤ (dMax : ℝ) ^ 2 := by nlinarith only [hd0, hd_le]
  have hd2_min : (dMax : ℝ) ^ 2 * min 0 u2c ≤ d ^ 2 * u2c := by
    have h1 : (dMax : ℝ) ^ 2 * min 0 u2c ≤ d ^ 2 * min 0 u2c := by nlinarith only [hd2_le, hmin_le1]
    have h2 : d ^ 2 * min 0 u2c ≤ d ^ 2 * u2c := mul_le_mul_of_nonneg_left hmin_le2 (sq_nonneg d)
    linarith only [h1, h2]
  have hcomp_sum : evalUBasis B ρ (1 - (m - d)) + evalUBasis B ρ (1 - (m + d)) =
      evalUBasis B ρ ((1 - m) - d) + evalUBasis B ρ ((1 - m) + d) := by
    rw [show (1 : ℝ) - (m - d) = (1 - m) + d by ring,
      show (1 : ℝ) - (m + d) = (1 - m) - d by ring]
    ring
  have htermB_inner : 2 * (evalUBasis B ρ (1 - m) - (1 - m)) + (dMax : ℝ) ^ 2 * min 0 u2c ≤
      (evalUBasis B ρ (1 - (m - d)) - (1 - (m - d))) +
        (evalUBasis B ρ (1 - (m + d)) - (1 - (m + d))) := by
    linarith only [hd2_min, hdiff_comp, hcomp_sum]
  have htermB : (dv₂.e1B : ℝ) * (2 * (evalUBasis B ρ (1 - m) - (1 - m)) + ((dMax : ℝ) * (dMax : ℝ)) * min 0 u2c) ≤
      (dv₂.e1B : ℝ) * (evalUBasis B ρ (1 - (m - d)) - (1 - (m - d))) +
        (dv₂.e1B : ℝ) * (evalUBasis B ρ (1 - (m + d)) - (1 - (m + d))) := by
    have hinner : 2 * (evalUBasis B ρ (1 - m) - (1 - m)) + ((dMax : ℝ) * (dMax : ℝ)) * min 0 u2c ≤
        (evalUBasis B ρ (1 - (m - d)) - (1 - (m - d))) +
          (evalUBasis B ρ (1 - (m + d)) - (1 - (m + d))) := by
      have hsq : (dMax : ℝ) * (dMax : ℝ) = (dMax : ℝ) ^ 2 := by ring
      linarith only [htermB_inner, hsq]
    have hmul := mul_le_mul_of_nonneg_left hinner heB_nn
    linarith only [hmul]
  unfold dualObjR DualVec7.toR
  rw [ha01, he01A, he01B]
  dsimp [v]
  linarith only [htermA, htermB]

/-- **(E) Quadratic Diagonal Collar Check (`diagQuadCollar_ok`)**:
    Certifies `BellmanDualCert (evalUBasis B ρ) ρ (m - d) (m + d) strict` for ALL
    `m ∈ mBox`, `d ∈ (0, dMax]`, and `ρ ∈ rBox` (`0 ≤ ρ ≤ ρHi`) using a single
    3-branch `SplitTree2DFast` certificate for `diagQuadFeasPred2D`. -/
def diagQuadCollar_ok (B : MidRhoBasis) (rBox mBox : RatInterval)
    (dMax ρHi : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tree : SplitTree2DFast)
    (u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool) : Bool :=
  let ml := (mBox.loN : ℚ) / (mBox.loD : ℚ)
  let mh := (mBox.hiN : ℚ) / (mBox.hiD : ℚ)
  let cLo := ml - dMax
  let cHi := mh + dMax
  let cBox : RatInterval := { loN := cLo.num, loD := cLo.den, hiN := cHi.num, hiD := cHi.den }
  if !(dv0DiagBaseCheck dv₀ && dv1DiagSkewCheck dv₁ &&
      !(Nat.beq mBox.loD 0) && !(Nat.beq mBox.hiD 0) &&
      decide (0 < dMax ∧ ml ≤ mh ∧ 0 < cLo ∧ cHi ≤ 1 ∧ 0 ≤ ρHi ∧ ρHi ≤ 1) &&
      quadNonnegOnInterval dv₀.e0A dv₁.e0A dv₂.e0A dMax &&
      quadNonnegOnInterval dv₀.e0B dv₁.e0B dv₂.e0B dMax &&
      quadNonnegOnInterval dv₀.e1A dv₁.e1A dv₂.e1A dMax &&
      quadNonnegOnInterval dv₀.e1B dv₁.e1B dv₂.e1B dMax) then false
  else
    let bTh := B.thetaBall rBox
    let bH := bHRho rBox.toBall
    let bt2 := bEvalUT2 B.powers B.mMax bTh bH
    if !(bTh.all (·.ok) && rBox.toBall.ok && bH.ok && bt2.ok) then false
    else
      let s := dv₁.a1
      let α := dv₁.e1A
      let lin1Lo : ℚ := 2 * (min (α * u1Lo) (α * u1Hi) + (s - α))
      let useCentered := dv2SymmSignCheck dv₂ && decide (u2Hi ≤ 0 ∧ cHi < 1)
      let bObj2 := if useCentered then bDualObjOnBoxCentered B bTh bt2 mBox cBox dMax dv₂
                   else bDualObjOnBox B bTh bt2 cBox dv₂
      let bCoeff := bAdd (bOfRatQ (u2Lo / 2 + lin1Lo)) bObj2
      verifySplitTree2DFast (diagQuadFeasPred2DCentered ρHi dMax dv₀ dv₁ dv₂)
        (diagQuadFeasPred2DCentered ρHi dMax dv₀ dv₁ dv₂) 0 1 1 1 0 1 1 1 tree &&
        evalU''Bounds_ok B rBox cBox u2Lo u2Hi &&
        evalU'Bounds_ok B rBox cBox u1Lo u1Hi &&
        (if strict then bIsPos bCoeff else bIsNonneg bCoeff)

private lemma bool_if_not_false {c b : Bool} (h : (if !c then false else b) = true) :
    c = true ∧ b = true := by
  cases c <;> simp_all

private lemma diagQuadCollar_feas
    {dMax ρHi : ℚ} {dv₀ dv₁ dv₂ : DualVec7} {tree : SplitTree2DFast}
    {d ρ : ℝ} (hd0 : 0 < d) (hd_le : d ≤ (dMax : ℝ)) (hdMax_pos : 0 < (dMax : ℝ))
    (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ)) (hρHi0 : 0 ≤ (ρHi : ℝ)) (hρHi1 : (ρHi : ℝ) ≤ 1)
    (hdv0 : dv0DiagBaseCheck dv₀ = true)
    (hdv1 : dv1DiagSkewCheck dv₁ = true)
    (hq0A : quadNonnegOnInterval dv₀.e0A dv₁.e0A dv₂.e0A dMax = true)
    (hq0B : quadNonnegOnInterval dv₀.e0B dv₁.e0B dv₂.e0B dMax = true)
    (hq1A : quadNonnegOnInterval dv₀.e1A dv₁.e1A dv₂.e1A dMax = true)
    (hq1B : quadNonnegOnInterval dv₀.e1B dv₁.e1B dv₂.e1B dMax = true)
    (htree : verifySplitTree2DFast (diagQuadFeasPred2DCentered ρHi dMax dv₀ dv₁ dv₂)
      (diagQuadFeasPred2DCentered ρHi dMax dv₀ dv₁ dv₂) 0 1 1 1 0 1 1 1 tree = true) :
    let dv := diagQuadDual dv₀.toR dv₁.toR dv₂.toR d
    0 ≤ dv.e0A ∧ 0 ≤ dv.e0B ∧ 0 ≤ dv.e1A ∧ 0 ≤ dv.e1B ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEvalR dv u v ≤ bellmanK ρ u v) := by
  intro dv
  have he0A_nn : 0 ≤ dv.e0A := by
    simpa [dv, diagQuadDual, DualVec7R.add, DualVec7R.smul, DualVec7.toR] using
      quadNonnegOnInterval_sound hq0A hd0.le hd_le hdMax_pos
  have he0B_nn : 0 ≤ dv.e0B := by
    simpa [dv, diagQuadDual, DualVec7R.add, DualVec7R.smul, DualVec7.toR] using
      quadNonnegOnInterval_sound hq0B hd0.le hd_le hdMax_pos
  have he1A_nn : 0 ≤ dv.e1A := by
    simpa [dv, diagQuadDual, DualVec7R.add, DualVec7R.smul, DualVec7.toR] using
      quadNonnegOnInterval_sound hq1A hd0.le hd_le hdMax_pos
  have he1B_nn : 0 ≤ dv.e1B := by
    simpa [dv, diagQuadDual, DualVec7R.add, DualVec7R.smul, DualVec7.toR] using
      quadNonnegOnInterval_sound hq1B hd0.le hd_le hdMax_pos
  have hfeas_tree : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      dualEvalR dv u v ≤ bellmanK ρ u v := by
    have hbox := verifySplitTree2DFast_sound (diagQuadFeasPred2DCentered ρHi dMax dv₀ dv₁ dv₂)
      (diagQuadFeasPred2DCentered ρHi dMax dv₀ dv₁ dv₂)
      (fun u v => 0 ≤ u → u ≤ v → v ≤ 1 → dualEvalR dv u v ≤ bellmanK (ρHi : ℝ) u v)
      (fun _ _ hp u v hbu hbv hu0 huv hv1 =>
        diagQuadFeasPred2DCentered_sound hρHi0 hρHi1 hdMax_pos hdv0 hdv1 hp hbu hbv hu0 huv hv1 hd0 hd_le)
      (fun _ _ hp u v hbu hbv hu0 huv hv1 =>
        diagQuadFeasPred2DCentered_sound hρHi0 hρHi1 hdMax_pos hdv0 hdv1 hp hbu hbv hu0 huv hv1 hd0 hd_le)
      0 1 1 1 0 1 1 1 tree htree
    intro u v hu0 huv hv1
    have hle_hi := hbox u v (by norm_num; exact hu0) (by norm_num; exact le_trans huv hv1)
      (by norm_num; exact le_trans hu0 huv) (by norm_num; exact hv1) hu0 huv hv1
    exact le_trans hle_hi (bellmanK_antitone_rho_nonneg hρ0 hρ_le hρHi1 hu0 huv hv1)
  exact ⟨he0A_nn, he0B_nn, he1A_nn, he1B_nn, hfeas_tree⟩

private lemma diagQuadCollar_margin
    (B : MidRhoBasis) (rBox mBox cBox : RatInterval)
    (dMax : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool)
    (bTh : List Ball48) (bt2 : Ball48)
    (hdv0 : dv0DiagBaseCheck dv₀ = true)
    (hdv1 : dv1DiagSkewCheck dv₁ = true)
    (hu2_ok : evalU''Bounds_ok B rBox cBox u2Lo u2Hi = true)
    (hu1_ok : evalU'Bounds_ok B rBox cBox u1Lo u1Hi = true)
    (hcoeff_ok : (let lin1Lo : ℚ := 2 * (min (dv₁.e1A * u1Lo) (dv₁.e1A * u1Hi) + (dv₁.a1 - dv₁.e1A));
      let useCentered := dv2SymmSignCheck dv₂ && decide (u2Hi ≤ 0 ∧ (cBox.hiN : ℚ) / (cBox.hiD : ℚ) < 1);
      let bObj2 := if useCentered then bDualObjOnBoxCentered B bTh bt2 mBox cBox dMax dv₂
                   else bDualObjOnBox B bTh bt2 cBox dv₂;
      let bCoeff := bAdd (bOfRatQ (u2Lo / 2 + lin1Lo)) bObj2;
      if strict then bIsPos bCoeff else bIsNonneg bCoeff) = true)
    {ρ m d : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hm_mem : mBox.mem m) (hmBox_dens : mBox.loD ≠ 0 ∧ mBox.hiD ≠ 0)
    (hc₀_mem : cBox.mem (m - d)) (hc₁_mem : cBox.mem (m + d))
    (hc₀_pos : 0 < m - d) (hc₁_le1 : m + d ≤ 1)
    (hcBox_dens : cBox.loD ≠ 0 ∧ cBox.hiD ≠ 0) (hd0 : 0 < d) (hd_le : d ≤ (dMax : ℝ)) :
    if strict then
      evalUBasis B ρ m < dualObjR (evalUBasis B ρ) (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) (m - d) (m + d)
    else
      evalUBasis B ρ m ≤ dualObjR (evalUBasis B ρ) (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) (m - d) (m + d) := by
  have hcc : m - d < m + d := by linarith only [hd0]
  have hmid_ge := evalUBasis_midpoint_sub_avg_ge_of_deriv2 B rBox cBox u2Lo u2Hi hu2_ok
    hband hρ_mem hρ_abs hc₀_mem hc₁_mem hc₀_pos hcc
  have havg_eq : ((m - d) + (m + d)) / 2 = m := by ring
  have hdiff_eq : (m + d) - (m - d) = 2 * d := by ring
  rw [havg_eq, hdiff_eq] at hmid_ge
  have hcont_U : ContinuousOn (evalUBasis B ρ) (Set.Icc (m - d) (m + d)) := fun x hx =>
    (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
      (lt_of_lt_of_le hc₀_pos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U : ∀ x ∈ Set.Ioo (m - d) (m + d),
      HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x) x := fun x hx =>
    hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hc₀_pos hx.1)
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
      hcc hcont_U hderiv_U
  have hξ_mem : cBox.mem ξ := ⟨le_trans hc₀_mem.1 hξ.1.le, le_trans hξ.2.le hc₁_mem.2⟩
  have hu1_bds := evalU'Bounds_sound B rBox cBox u1Lo u1Hi hu1_ok hband hρ_mem hρ_abs hξ_mem
    (lt_trans hc₀_pos hξ.1).le
  have hU_diff_eq : evalUBasis B ρ (m + d) - evalUBasis B ρ (m - d) =
      evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ * (2 * d) := by
    rw [hslope, hdiff_eq, div_mul_cancel₀ _ (by linarith only [hd0])]
  have hdv0_obj : dualObjR (evalUBasis B ρ) dv₀.toR (m - d) (m + d) - evalUBasis B ρ m =
      (evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d)) / 2 - evalUBasis B ρ m := by
    have hq0 := of_decide_eq_true hdv0
    have hb : (dv₀.b : ℝ) = 0 := by exact_mod_cast hq0.1
    have he0B : (dv₀.e0B : ℝ) = 0 := by exact_mod_cast hq0.2.1
    have he1B : (dv₀.e1B : ℝ) = 0 := by exact_mod_cast hq0.2.2.1
    have ha0 : (dv₀.a0 : ℝ) = 1 / 2 := by
      have h : ((dv₀.a0 : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq0.2.2.2.1
      push_cast at h; exact h
    have ha1 : (dv₀.a1 : ℝ) = 1 / 2 := by
      have h : ((dv₀.a1 : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq0.2.2.2.2.1
      push_cast at h; exact h
    have he0A : (dv₀.e0A : ℝ) = 1 / 2 := by
      have h : ((dv₀.e0A : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq0.2.2.2.2.2.1
      push_cast at h; exact h
    have he1A : (dv₀.e1A : ℝ) = 1 / 2 := by
      have h : ((dv₀.e1A : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq0.2.2.2.2.2.2
      push_cast at h; exact h
    unfold dualObjR DualVec7.toR
    rw [hb, he0B, he1B, ha0, ha1, he0A, he1A]
    ring
  have hdv1_obj : dualObjR (evalUBasis B ρ) dv₁.toR (m - d) (m + d) =
      (dv₁.e1A : ℝ) * (evalUBasis B ρ (m + d) - evalUBasis B ρ (m - d)) +
        ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) * (2 * d) := by
    have hq1 := of_decide_eq_true hdv1
    have hb : (dv₁.b : ℝ) = 0 := by exact_mod_cast hq1.1
    have he0B : (dv₁.e0B : ℝ) = 0 := by exact_mod_cast hq1.2.1
    have he1B : (dv₁.e1B : ℝ) = 0 := by exact_mod_cast hq1.2.2.1
    have ha : (dv₁.a0 : ℝ) = -(dv₁.a1 : ℝ) := by
      have h : ((dv₁.a0 + dv₁.a1 : ℚ) : ℝ) = 0 := by exact_mod_cast hq1.2.2.2.1
      push_cast at h; linarith only [h]
    have he : (dv₁.e0A : ℝ) = -(dv₁.e1A : ℝ) := by
      have h : ((dv₁.e0A + dv₁.e1A : ℚ) : ℝ) = 0 := by exact_mod_cast hq1.2.2.2.2
      push_cast at h; linarith only [h]
    unfold dualObjR DualVec7.toR
    rw [hb, he0B, he1B, ha, he]
    ring
  have hdv1_lb : 2 * (min ((dv₁.e1A : ℝ) * (u1Lo : ℝ)) ((dv₁.e1A : ℝ) * (u1Hi : ℝ)) +
        ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ))) * d ≤
      dualObjR (evalUBasis B ρ) dv₁.toR (m - d) (m + d) := by
    rw [hdv1_obj, hU_diff_eq]
    set u1 := evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ
    have hu1_mul : min ((dv₁.e1A : ℝ) * (u1Lo : ℝ)) ((dv₁.e1A : ℝ) * (u1Hi : ℝ)) ≤
        (dv₁.e1A : ℝ) * u1 := by
      rcases le_or_gt 0 (dv₁.e1A : ℝ) with hα_nn | hα_neg
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hu1_bds.1.le hα_nn)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hu1_bds.2.le hα_neg.le)
    nlinarith only [hu1_mul, hd0]
  set lin1LoQ : ℚ := 2 * (min (dv₁.e1A * u1Lo) (dv₁.e1A * u1Hi) + (dv₁.a1 - dv₁.e1A))
  set useCentered : Bool := dv2SymmSignCheck dv₂ && decide (u2Hi ≤ 0 ∧ (cBox.hiN : ℚ) / (cBox.hiD : ℚ) < 1)
  set bObj2 := if useCentered then bDualObjOnBoxCentered B bTh bt2 mBox cBox dMax dv₂
               else bDualObjOnBox B bTh bt2 cBox dv₂
  set bCoeff := bAdd (bOfRatQ (u2Lo / 2 + lin1LoQ)) bObj2
  change (if strict then bIsPos bCoeff else bIsNonneg bCoeff) = true at hcoeff_ok
  have hbCoeff_ok : bCoeff.ok = true := by
    cases strict
    · exact bIsNonneg_ok_imp hcoeff_ok
    · exact bIsPos_ok_imp hcoeff_ok
  have hbc_add := bAdd_ok_imp hbCoeff_ok
  have hobj2_lb : ∃ v₂ : ℝ, bObj2.contains v₂ ∧
      v₂ ≤ dualObjR (evalUBasis B ρ) dv₂.toR (m - d) (m + d) := by
    by_cases huc : useCentered = true
    · have hc_pair := (Bool.and_eq_true _ _).mp huc
      have hc_dec := of_decide_eq_true hc_pair.2
      have hcHi_lt1_r : (((cBox.hiN : ℚ) / (cBox.hiD : ℚ)) : ℝ) < 1 := by exact_mod_cast hc_dec.2
      have hc₁_lt1 : m + d < 1 := by
        have hm2 := hc₁_mem.2
        have hhi_eq : (((cBox.hiN : ℚ) / (cBox.hiD : ℚ)) : ℝ) = (cBox.hiN : ℝ) / (cBox.hiD : ℝ) := by
          push_cast; rfl
        linarith only [hm2, hhi_eq, hcHi_lt1_r]
      have hok_cent : (bDualObjOnBoxCentered B bTh bt2 mBox cBox dMax dv₂).ok = true := by
        simpa [bObj2, huc] using hbc_add.2
      obtain ⟨v₂, hv₂_c, hv₂_le⟩ := bDualObjOnBoxCentered_sound B hc_pair.1 hband hρ_mem hρ_abs
        hTh ht2 hm_mem hmBox_dens hc₀_mem hc₁_mem hc₀_pos hc₁_lt1 hd0 hd_le hu2_ok hc_dec.1 hok_cent
      refine ⟨v₂, ?_, hv₂_le⟩
      simpa [bObj2, huc] using hv₂_c
    · have hok_box : (bDualObjOnBox B bTh bt2 cBox dv₂).ok = true := by
        simpa [bObj2, huc] using hbc_add.2
      refine ⟨dualObjR (evalUBasis B ρ) dv₂.toR (m - d) (m + d), ?_, le_rfl⟩
      simpa [bObj2, huc] using
        bDualObjOnBox_sound B hTh ht2 hc₀_mem hc₀_pos.le (by linarith only [hc₁_le1, hd0])
          hc₁_mem (by linarith only [hc₀_pos, hd0]) hc₁_le1 hcBox_dens.1 hcBox_dens.2 hok_box
  rcases hobj2_lb with ⟨v₂, hobj2_c, hv₂_le⟩
  have hlin1_cast : (lin1LoQ : ℝ) =
      2 * (min ((dv₁.e1A : ℝ) * (u1Lo : ℝ)) ((dv₁.e1A : ℝ) * (u1Hi : ℝ)) +
        ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ))) := by
    dsimp [lin1LoQ]
    push_cast [Rat.cast_min]
    rfl
  have hcoeff_c : bCoeff.contains ((u2Lo : ℝ) / 2 + (lin1LoQ : ℝ) + v₂) := by
    have hq_c : (bOfRatQ (u2Lo / 2 + lin1LoQ)).contains ((u2Lo : ℝ) / 2 + (lin1LoQ : ℝ)) := by
      simpa using bOfRatQ_sound hbc_add.1
    exact bAdd_sound hq_c hobj2_c hbCoeff_ok
  have hobj_expand : dualObjR (evalUBasis B ρ) (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) (m - d) (m + d) -
        evalUBasis B ρ m =
      (dualObjR (evalUBasis B ρ) dv₀.toR (m - d) (m + d) - evalUBasis B ρ m) +
        d * dualObjR (evalUBasis B ρ) dv₁.toR (m - d) (m + d) +
        d ^ 2 * dualObjR (evalUBasis B ρ) dv₂.toR (m - d) (m + d) := by
    unfold diagQuadDual
    rw [dualObjR_add, dualObjR_add, dualObjR_smul, dualObjR_smul]
    ring
  have hmargin_ge : ((u2Lo : ℝ) / 2 + (lin1LoQ : ℝ) + v₂) * d ^ 2 ≤
      dualObjR (evalUBasis B ρ) (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) (m - d) (m + d) -
        evalUBasis B ρ m := by
    rw [hobj_expand, hdv0_obj]
    have h0_ge : ((u2Lo : ℝ) / 2) * d ^ 2 ≤
        (evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d)) / 2 - evalUBasis B ρ m := by
      nlinarith only [hmid_ge]
    have h1_ge : (lin1LoQ : ℝ) * d ^ 2 ≤ d * dualObjR (evalUBasis B ρ) dv₁.toR (m - d) (m + d) := by
      rw [hlin1_cast]
      nlinarith only [hdv1_lb, hd0]
    have h2_ge : v₂ * d ^ 2 ≤ d ^ 2 * dualObjR (evalUBasis B ρ) dv₂.toR (m - d) (m + d) := by
      nlinarith only [hv₂_le, sq_nonneg d]
    linarith only [h0_ge, h1_ge, h2_ge]
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd0
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcoeff_ok ⊢
    have hnn := bIsNonneg_sound hcoeff_ok hcoeff_c
    nlinarith only [hmargin_ge, hnn, hd2_pos]
  · simp only [↓reduceIte] at hcoeff_ok ⊢
    have hpos := bIsPos_sound hcoeff_ok hcoeff_c
    nlinarith only [hmargin_ge, hpos, hd2_pos]

/-- **(E') Soundness of `diagQuadCollar_ok`**:
    Produces `BellmanDualCert (evalUBasis B ρ) ρ (m - d) (m + d) strict` across ALL
    `m ∈ mBox`, `d ∈ (0, dMax]`, and `ρ ∈ rBox` with `0 ≤ ρ ≤ ρHi`. -/
theorem diagQuadCollar_sound
    (B : MidRhoBasis) (rBox mBox : RatInterval)
    (dMax ρHi : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tree : SplitTree2DFast)
    (u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool)
    (hok : diagQuadCollar_ok B rBox mBox dMax ρHi dv₀ dv₁ dv₂ tree u2Lo u2Hi u1Lo u1Hi strict = true)
    {ρ m d : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hm_mem : mBox.mem m) (hd0 : 0 < d) (hd_le : d ≤ (dMax : ℝ)) :
    BellmanDualCert (evalUBasis B ρ) ρ (m - d) (m + d) strict := by
  unfold diagQuadCollar_ok at hok
  dsimp only at hok
  obtain ⟨hhdr, hok⟩ := bool_if_not_false hok
  obtain ⟨hcond2, hok⟩ := bool_if_not_false hok
  have hd8 := (Bool.and_eq_true _ _).mp hhdr
  have hd7 := (Bool.and_eq_true _ _).mp hd8.1
  have hd6 := (Bool.and_eq_true _ _).mp hd7.1
  have hd5 := (Bool.and_eq_true _ _).mp hd6.1
  have hd4 := (Bool.and_eq_true _ _).mp hd5.1
  have hd3 := (Bool.and_eq_true _ _).mp hd4.1
  have hd2 := (Bool.and_eq_true _ _).mp hd3.1
  have hd1 := (Bool.and_eq_true _ _).mp hd2.1
  have hbds := of_decide_eq_true hd4.2
  have hdMax_pos : (0 : ℝ) < (dMax : ℝ) := by exact_mod_cast hbds.1
  have hcLo_pos : (0 : ℝ) < (((mBox.loN : ℚ) / (mBox.loD : ℚ) - dMax : ℚ) : ℝ) := by
    exact_mod_cast hbds.2.2.1
  have hcHi_le1 : (((mBox.hiN : ℚ) / (mBox.hiD : ℚ) + dMax : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast hbds.2.2.2.1
  have hρHi0 : (0 : ℝ) ≤ (ρHi : ℝ) := by exact_mod_cast hbds.2.2.2.2.1
  have hρHi1 : (ρHi : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.2.2.2
  have hρ1 : ρ ≤ 1 := le_trans hρ_le hρHi1
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0], hρ1⟩
  have hct3 := (Bool.and_eq_true _ _).mp hcond2
  have hct2 := (Bool.and_eq_true _ _).mp hct3.1
  have hct1 := (Bool.and_eq_true _ _).mp hct2.1
  have hp3 := (Bool.and_eq_true _ _).mp hok
  have hp2 := (Bool.and_eq_true _ _).mp hp3.1
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hTh : List.Forall₂ Ball48.contains (B.thetaBall rBox) (B.thetaAt ρ) :=
    thetaEnclosure_sound B rBox hρ_mem hband hct1.1
  have hH : (bHRho rBox.toBall).contains (hRho ρ) :=
    bHRho_sound (rBox.toBall_sound hρ_mem hct1.2) hρ_abs hct2.2
  have ht2 : (bEvalUT2 B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall)).contains
      (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) := by
    simpa [MidRhoBasis.powersQ] using bEvalUT2_sound B.powers B.mMax hTh hH hct3.2
  set cLoQ : ℚ := (mBox.loN : ℚ) / (mBox.loD : ℚ) - dMax
  set cHiQ : ℚ := (mBox.hiN : ℚ) / (mBox.hiD : ℚ) + dMax
  set cBox : RatInterval := { loN := cLoQ.num, loD := cLoQ.den, hiN := cHiQ.num, hiD := cHiQ.den }
  have hc₀_mem : cBox.mem (m - d) := by
    unfold RatInterval.mem at hm_mem ⊢
    dsimp [cBox, cLoQ, cHiQ]; rw [← Rat.cast_def, ← Rat.cast_def]; push_cast
    exact ⟨by linarith only [hm_mem.1, hd_le], by linarith only [hm_mem.2, hd0, hd_le, hdMax_pos]⟩
  have hc₁_mem : cBox.mem (m + d) := by
    unfold RatInterval.mem at hm_mem ⊢
    dsimp [cBox, cLoQ, cHiQ]; rw [← Rat.cast_def, ← Rat.cast_def]; push_cast
    exact ⟨by linarith only [hm_mem.1, hd0, hd_le, hdMax_pos], by linarith only [hm_mem.2, hd_le]⟩
  have hc₀_pos : 0 < m - d := by
    unfold RatInterval.mem at hm_mem
    have hlo : (cLoQ : ℝ) = ((mBox.loN : ℚ) / (mBox.loD : ℚ) : ℝ) - (dMax : ℝ) := by
      dsimp [cLoQ]; push_cast; rfl
    have hm1 : ((mBox.loN : ℚ) / (mBox.loD : ℚ) : ℝ) ≤ m := by push_cast; exact hm_mem.1
    linarith only [hcLo_pos, hlo, hm1, hd_le]
  have hc₁_le1 : m + d ≤ 1 := by
    unfold RatInterval.mem at hm_mem
    have hhi : (cHiQ : ℝ) = ((mBox.hiN : ℚ) / (mBox.hiD : ℚ) : ℝ) + (dMax : ℝ) := by
      dsimp [cHiQ]; push_cast; rfl
    have hm2 : m ≤ ((mBox.hiN : ℚ) / (mBox.hiD : ℚ) : ℝ) := by push_cast; exact hm_mem.2
    linarith only [hcHi_le1, hhi, hm2, hd_le]
  have hcBox_dens : cBox.loD ≠ 0 ∧ cBox.hiD ≠ 0 := by
    dsimp [cBox]; exact ⟨Rat.den_nz _, Rat.den_nz _⟩
  have hmBox_dens : mBox.loD ≠ 0 ∧ mBox.hiD ≠ 0 := by
    refine ⟨?_, ?_⟩
    · intro h; simp [h] at hd2
    · intro h; simp [h] at hd3
  have hcBox_hi_eq : (cBox.hiN : ℚ) / (cBox.hiD : ℚ) = cHiQ := by
    dsimp [cBox]
    exact Rat.num_div_den cHiQ
  have hcoeff_ok' : (let lin1Lo : ℚ := 2 * (min (dv₁.e1A * u1Lo) (dv₁.e1A * u1Hi) + (dv₁.a1 - dv₁.e1A));
      let useCentered := dv2SymmSignCheck dv₂ && decide (u2Hi ≤ 0 ∧ (cBox.hiN : ℚ) / (cBox.hiD : ℚ) < 1);
      let bObj2 := if useCentered then bDualObjOnBoxCentered B
          (B.thetaBall rBox) (bEvalUT2 B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall)) mBox cBox dMax dv₂
        else bDualObjOnBox B
          (B.thetaBall rBox) (bEvalUT2 B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall)) cBox dv₂;
      let bCoeff := bAdd (bOfRatQ (u2Lo / 2 + lin1Lo)) bObj2;
      if strict then bIsPos bCoeff else bIsNonneg bCoeff) = true := by
    simpa [hcBox_hi_eq, cHiQ] using hp3.2
  have ⟨he0A_nn, he0B_nn, he1A_nn, he1B_nn, hfeas_tree⟩ :=
    diagQuadCollar_feas hd0 hd_le hdMax_pos hρ0 hρ_le hρHi0 hρHi1
      hd1.1 hd1.2 hd5.2 hd6.2 hd7.2 hd8.2 hp1.1
  have hmargin := diagQuadCollar_margin B rBox mBox cBox dMax dv₀ dv₁ dv₂ u2Lo u2Hi u1Lo u1Hi strict
    (B.thetaBall rBox) (bEvalUT2 B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall))
    hd1.1 hd1.2 hp1.2 hp2.2 hcoeff_ok' hband hρ_mem hρ_abs hTh ht2
    hm_mem hmBox_dens hc₀_mem hc₁_mem hc₀_pos hc₁_le1 hcBox_dens hd0 hd_le
  refine bellmanDualCert_of_dualVec7R (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d)
    he0A_nn he0B_nn he1A_nn he1B_nn hfeas_tree ?_
  rw [show ((m - d) + (m + d)) / 2 = m by ring]
  exact hmargin

private def dv2SymmNoBCheck (dv₂ : DualVec7) : Bool :=
  decide (dv₂.a0 = dv₂.a1 ∧ dv₂.e0A = dv₂.e1A ∧ dv₂.e1A ≤ 0 ∧
    dv₂.e0B = 0 ∧ dv₂.e1B = 0)

private def bDualObjOnBoxCenteredNoB (B : MidRhoBasis) (bTh : List Ball48) (bt2 : Ball48)
    (cBox : RatInterval) (dv₂ : DualVec7) : Ball48 :=
  let buM := bEvalUBoxOfT2 B.powers B.mMax bTh bt2 cBox
  let bm := bClamp01 cBox.toBall
  bAdd
    (bAdd (bOfRatQ dv₂.b) (bMul (bMul b2 (bOfRatQ dv₂.a1)) bm))
    (bMul (bMul b2 (bOfRatQ dv₂.e1A)) (bSub buM bm))

private lemma bDualObjOnBoxCenteredNoB_sound
    (B : MidRhoBasis) {rBox cBox : RatInterval} {bTh : List Ball48} {bt2 : Ball48}
    {u2Lo u2Hi : ℚ} {dv₂ : DualVec7} {ρ m d : ℝ}
    (hsym : dv2SymmNoBCheck dv₂ = true)
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hcBox_dens : cBox.loD ≠ 0 ∧ cBox.hiD ≠ 0)
    (hc₀_mem : cBox.mem (m - d)) (hc₁_mem : cBox.mem (m + d))
    (hc₀_pos : 0 < m - d) (hc₁_le1 : m + d ≤ 1) (hd0 : 0 < d)
    (hu2_ok : evalU''Bounds_ok B rBox cBox u2Lo u2Hi = true)
    (hu2Hi_le0 : u2Hi ≤ 0)
    (hok : (bDualObjOnBoxCenteredNoB B bTh bt2 cBox dv₂).ok = true) :
    ∃ v : ℝ, (bDualObjOnBoxCenteredNoB B bTh bt2 cBox dv₂).contains v ∧
      v ≤ dualObjR (evalUBasis B ρ) dv₂.toR (m - d) (m + d) := by
  unfold bDualObjOnBoxCenteredNoB at hok ⊢
  dsimp only at hok ⊢
  have ha := bAdd_ok_imp hok
  have hlin := bAdd_ok_imp ha.1
  have hm_a := bMul_ok_imp hlin.2
  have hm_2a := bMul_ok_imp hm_a.1
  have hm_eA := bMul_ok_imp ha.2
  have hm_2eA := bMul_ok_imp hm_eA.1
  have hs_eA := bSub_ok_imp hm_eA.2
  have hbm_ok : cBox.toBall.ok = true := bClamp01_ok_imp' hs_eA.2
  have hm_mem : cBox.mem m :=
    ⟨le_trans hc₀_mem.1 (by linarith only [hd0]), le_trans (by linarith only [hd0]) hc₁_mem.2⟩
  have hm_0 : 0 ≤ m := by linarith only [hc₀_pos, hd0]
  have hm_1 : m ≤ 1 := by linarith only [hc₁_le1, hd0]
  have hbm := bClamp01_sound (cBox.toBall_sound hm_mem hbm_ok) hm_0 hm_1
  have hbuM : (bEvalUBoxOfT2 B.powers B.mMax bTh bt2 cBox).contains (evalUBasis B ρ m) := by
    simpa [evalUBasis, MidRhoBasis.powersQ] using
      bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2 hm_mem hm_0 hm_1 hcBox_dens.1 hcBox_dens.2 hs_eA.1
  have hlin_c := bAdd_sound (bOfRatQ_sound hlin.1)
    (bMul_sound (bMul_sound b2_sound (bOfRatQ_sound hm_2a.2) hm_a.1) hbm hlin.2) ha.1
  have heA_c := bMul_sound (bMul_sound b2_sound (bOfRatQ_sound hm_2eA.2) hm_eA.1)
    (bSub_sound hbuM hbm hm_eA.2) ha.2
  have hres := bAdd_sound hlin_c heA_c hok
  set v : ℝ := ((dv₂.b : ℝ) + 2 * (dv₂.a1 : ℝ) * m) +
    2 * (dv₂.e1A : ℝ) * (evalUBasis B ρ m - m)
  refine ⟨v, hres, ?_⟩
  have hq := of_decide_eq_true hsym
  have ha01 : (dv₂.a0 : ℝ) = (dv₂.a1 : ℝ) := by exact_mod_cast hq.1
  have he01A : (dv₂.e0A : ℝ) = (dv₂.e1A : ℝ) := by exact_mod_cast hq.2.1
  have heA_le0 : (dv₂.e1A : ℝ) ≤ 0 := by exact_mod_cast hq.2.2.1
  have he0B0 : (dv₂.e0B : ℝ) = 0 := by exact_mod_cast hq.2.2.2.1
  have he1B0 : (dv₂.e1B : ℝ) = 0 := by exact_mod_cast hq.2.2.2.2
  obtain ⟨ξm, hξm, hdiff_m⟩ := evalUBasis_symm_diff2_eq_deriv2 B (ρ := ρ) hc₀_pos hd0
  have hξm_mem : cBox.mem ξm :=
    ⟨le_trans hc₀_mem.1 hξm.1.le, le_trans hξm.2.le hc₁_mem.2⟩
  have hu2m_lt : evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξm < (u2Hi : ℝ) :=
    (evalU''Bounds_sound B rBox cBox u2Lo u2Hi hu2_ok hband hρ_mem hρ_abs hξm_mem
      (lt_trans hc₀_pos hξm.1).le).2
  have hu2Hi_r : (u2Hi : ℝ) ≤ 0 := by exact_mod_cast hu2Hi_le0
  have hU_conc : evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d) ≤ 2 * evalUBasis B ρ m := by
    have hd2_nn : 0 ≤ d ^ 2 := sq_nonneg d
    have hmul : d ^ 2 * evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξm ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd2_nn (le_trans hu2m_lt.le hu2Hi_r)
    linarith only [hdiff_m, hmul]
  have htermA : 2 * (dv₂.e1A : ℝ) * (evalUBasis B ρ m - m) ≤
      (dv₂.e1A : ℝ) * (evalUBasis B ρ (m - d) - (m - d)) +
        (dv₂.e1A : ℝ) * (evalUBasis B ρ (m + d) - (m + d)) := by
    have hle : (dv₂.e1A : ℝ) * (evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d) - 2 * m) ≥
        (dv₂.e1A : ℝ) * (2 * evalUBasis B ρ m - 2 * m) :=
      mul_le_mul_of_nonpos_left (by linarith only [hU_conc]) heA_le0
    linarith only [hle]
  unfold dualObjR DualVec7.toR
  rw [ha01, he01A, he0B0, he1B0]
  dsimp [v]
  linarith only [htermA]

/-- **(E2) Quadratic Diagonal `c → 1` Corner Collar Check (`diagQuadCornerCollar_ok`)**:
    Certifies `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict` for ALL `c₀, c₁ ∈ cBox ⊆ (0, 1]`
    with `c₀ < c₁` (in particular `[cMin, 1]`, where `K * U'(1)^2 + U''(1)/8 < 0`) and `ρ ∈ rBox`
    with `0 ≤ ρ ≤ ρHi`, using `dv₂.e0B = dv₂.e1B = 0` so no `cHi < 1` or `comp01Interval` is needed. -/
def diagQuadCornerCollar_ok (B : MidRhoBasis) (rBox cBox : RatInterval)
    (dMax ρHi : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tree : SplitTree2DFast)
    (u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool) : Bool :=
  let cLo := (cBox.loN : ℚ) / (cBox.loD : ℚ)
  let cHi := (cBox.hiN : ℚ) / (cBox.hiD : ℚ)
  if !(dv0DiagBaseCheck dv₀ && dv1DiagSkewCheck dv₁ && dv2SymmNoBCheck dv₂ &&
      !(Nat.beq cBox.loD 0) && !(Nat.beq cBox.hiD 0) &&
      decide (0 < dMax ∧ 0 < cLo ∧ cLo ≤ cHi ∧ cHi ≤ 1 ∧ (cHi - cLo) / 2 ≤ dMax ∧
        0 ≤ ρHi ∧ ρHi ≤ 1 ∧ u2Hi ≤ 0) &&
      quadNonnegOnInterval dv₀.e0A dv₁.e0A dv₂.e0A dMax &&
      quadNonnegOnInterval dv₀.e0B dv₁.e0B dv₂.e0B dMax &&
      quadNonnegOnInterval dv₀.e1A dv₁.e1A dv₂.e1A dMax &&
      quadNonnegOnInterval dv₀.e1B dv₁.e1B dv₂.e1B dMax) then false
  else
    let bTh := B.thetaBall rBox
    let bH := bHRho rBox.toBall
    let bt2 := bEvalUT2 B.powers B.mMax bTh bH
    if !(bTh.all (·.ok) && rBox.toBall.ok && bH.ok && bt2.ok) then false
    else
      let s := dv₁.a1
      let α := dv₁.e1A
      let lin1Lo : ℚ := 2 * (min (α * u1Lo) (α * u1Hi) + (s - α))
      let bObj2 := bDualObjOnBoxCenteredNoB B bTh bt2 cBox dv₂
      let bCoeff := bAdd (bOfRatQ (u2Lo / 2 + lin1Lo)) bObj2
      verifySplitTree2DFast (diagQuadFeasPred2DCentered ρHi dMax dv₀ dv₁ dv₂)
        (diagQuadFeasPred2DCentered ρHi dMax dv₀ dv₁ dv₂) 0 1 1 1 0 1 1 1 tree &&
        evalU''Bounds_ok B rBox cBox u2Lo u2Hi &&
        evalU'Bounds_ok B rBox cBox u1Lo u1Hi &&
        (if strict then bIsPos bCoeff else bIsNonneg bCoeff)

private lemma diagQuadCornerCollar_margin
    (B : MidRhoBasis) (rBox cBox : RatInterval)
    (dv₀ dv₁ dv₂ : DualVec7) (u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool)
    (bTh : List Ball48) (bt2 : Ball48)
    (hdv0 : dv0DiagBaseCheck dv₀ = true)
    (hdv1 : dv1DiagSkewCheck dv₁ = true)
    (hdv2 : dv2SymmNoBCheck dv₂ = true)
    (hu2_ok : evalU''Bounds_ok B rBox cBox u2Lo u2Hi = true)
    (hu2Hi_le0 : u2Hi ≤ 0)
    (hcoeff_ok : (let lin1Lo : ℚ := 2 * (min (dv₁.e1A * u1Lo) (dv₁.e1A * u1Hi) + (dv₁.a1 - dv₁.e1A));
      let bObj2 := bDualObjOnBoxCenteredNoB B bTh bt2 cBox dv₂;
      let bCoeff := bAdd (bOfRatQ (u2Lo / 2 + lin1Lo)) bObj2;
      if strict then bIsPos bCoeff else bIsNonneg bCoeff) = true)
    {ρ m d : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hc₀_mem : cBox.mem (m - d)) (hc₁_mem : cBox.mem (m + d))
    (hc₀_pos : 0 < m - d) (hc₁_le1 : m + d ≤ 1)
    (hcBox_dens : cBox.loD ≠ 0 ∧ cBox.hiD ≠ 0) (hd0 : 0 < d)
    (hu1_point : ∀ ξ : ℝ, cBox.mem ξ → 0 ≤ ξ →
      min ((dv₁.e1A : ℝ) * (u1Lo : ℝ)) ((dv₁.e1A : ℝ) * (u1Hi : ℝ)) ≤
        (dv₁.e1A : ℝ) * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ) :
    if strict then
      evalUBasis B ρ m < dualObjR (evalUBasis B ρ) (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) (m - d) (m + d)
    else
      evalUBasis B ρ m ≤ dualObjR (evalUBasis B ρ) (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) (m - d) (m + d) := by
  have hcc : m - d < m + d := by linarith only [hd0]
  have hmid_ge := evalUBasis_midpoint_sub_avg_ge_of_deriv2 B rBox cBox u2Lo u2Hi hu2_ok
    hband hρ_mem hρ_abs hc₀_mem hc₁_mem hc₀_pos hcc
  have havg_eq : ((m - d) + (m + d)) / 2 = m := by ring
  have hdiff_eq : (m + d) - (m - d) = 2 * d := by ring
  rw [havg_eq, hdiff_eq] at hmid_ge
  have hcont_U : ContinuousOn (evalUBasis B ρ) (Set.Icc (m - d) (m + d)) := fun x hx =>
    (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
      (lt_of_lt_of_le hc₀_pos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U : ∀ x ∈ Set.Ioo (m - d) (m + d),
      HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x) x := fun x hx =>
    hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hc₀_pos hx.1)
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
      hcc hcont_U hderiv_U
  have hξ_mem : cBox.mem ξ := ⟨le_trans hc₀_mem.1 hξ.1.le, le_trans hξ.2.le hc₁_mem.2⟩
  have hu1_mul := hu1_point ξ hξ_mem (lt_trans hc₀_pos hξ.1).le
  have hU_diff_eq : evalUBasis B ρ (m + d) - evalUBasis B ρ (m - d) =
      evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ * (2 * d) := by
    rw [hslope, hdiff_eq, div_mul_cancel₀ _ (by linarith only [hd0])]
  have hdv0_obj : dualObjR (evalUBasis B ρ) dv₀.toR (m - d) (m + d) - evalUBasis B ρ m =
      (evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d)) / 2 - evalUBasis B ρ m := by
    have hq0 := of_decide_eq_true hdv0
    have hb : (dv₀.b : ℝ) = 0 := by exact_mod_cast hq0.1
    have he0B : (dv₀.e0B : ℝ) = 0 := by exact_mod_cast hq0.2.1
    have he1B : (dv₀.e1B : ℝ) = 0 := by exact_mod_cast hq0.2.2.1
    have ha0 : (dv₀.a0 : ℝ) = 1 / 2 := by
      have h : ((dv₀.a0 : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq0.2.2.2.1
      push_cast at h; exact h
    have ha1 : (dv₀.a1 : ℝ) = 1 / 2 := by
      have h : ((dv₀.a1 : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq0.2.2.2.2.1
      push_cast at h; exact h
    have he0A : (dv₀.e0A : ℝ) = 1 / 2 := by
      have h : ((dv₀.e0A : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq0.2.2.2.2.2.1
      push_cast at h; exact h
    have he1A : (dv₀.e1A : ℝ) = 1 / 2 := by
      have h : ((dv₀.e1A : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq0.2.2.2.2.2.2
      push_cast at h; exact h
    unfold dualObjR DualVec7.toR
    rw [hb, he0B, he1B, ha0, ha1, he0A, he1A]
    ring
  have hdv1_obj : dualObjR (evalUBasis B ρ) dv₁.toR (m - d) (m + d) =
      (dv₁.e1A : ℝ) * (evalUBasis B ρ (m + d) - evalUBasis B ρ (m - d)) +
        ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) * (2 * d) := by
    have hq1 := of_decide_eq_true hdv1
    have hb : (dv₁.b : ℝ) = 0 := by exact_mod_cast hq1.1
    have he0B : (dv₁.e0B : ℝ) = 0 := by exact_mod_cast hq1.2.1
    have he1B : (dv₁.e1B : ℝ) = 0 := by exact_mod_cast hq1.2.2.1
    have ha : (dv₁.a0 : ℝ) = -(dv₁.a1 : ℝ) := by
      have h : ((dv₁.a0 + dv₁.a1 : ℚ) : ℝ) = 0 := by exact_mod_cast hq1.2.2.2.1
      push_cast at h; linarith only [h]
    have he : (dv₁.e0A : ℝ) = -(dv₁.e1A : ℝ) := by
      have h : ((dv₁.e0A + dv₁.e1A : ℚ) : ℝ) = 0 := by exact_mod_cast hq1.2.2.2.2
      push_cast at h; linarith only [h]
    unfold dualObjR DualVec7.toR
    rw [hb, he0B, he1B, ha, he]
    ring
  have hdv1_lb : 2 * (min ((dv₁.e1A : ℝ) * (u1Lo : ℝ)) ((dv₁.e1A : ℝ) * (u1Hi : ℝ)) +
        ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ))) * d ≤
      dualObjR (evalUBasis B ρ) dv₁.toR (m - d) (m + d) := by
    rw [hdv1_obj, hU_diff_eq]
    nlinarith only [hu1_mul, hd0]
  set lin1LoQ : ℚ := 2 * (min (dv₁.e1A * u1Lo) (dv₁.e1A * u1Hi) + (dv₁.a1 - dv₁.e1A))
  set bObj2 := bDualObjOnBoxCenteredNoB B bTh bt2 cBox dv₂
  set bCoeff := bAdd (bOfRatQ (u2Lo / 2 + lin1LoQ)) bObj2
  change (if strict then bIsPos bCoeff else bIsNonneg bCoeff) = true at hcoeff_ok
  have hbCoeff_ok : bCoeff.ok = true := by
    cases strict
    · exact bIsNonneg_ok_imp hcoeff_ok
    · exact bIsPos_ok_imp hcoeff_ok
  have hbc_add := bAdd_ok_imp hbCoeff_ok
  obtain ⟨v₂, hobj2_c, hv₂_le⟩ := bDualObjOnBoxCenteredNoB_sound B hdv2 hband hρ_mem hρ_abs
    hTh ht2 hcBox_dens hc₀_mem hc₁_mem hc₀_pos hc₁_le1 hd0 hu2_ok hu2Hi_le0 hbc_add.2
  have hlin1_cast : (lin1LoQ : ℝ) =
      2 * (min ((dv₁.e1A : ℝ) * (u1Lo : ℝ)) ((dv₁.e1A : ℝ) * (u1Hi : ℝ)) +
        ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ))) := by
    dsimp [lin1LoQ]
    push_cast [Rat.cast_min]
    rfl
  have hcoeff_c : bCoeff.contains ((u2Lo : ℝ) / 2 + (lin1LoQ : ℝ) + v₂) := by
    have hq_c : (bOfRatQ (u2Lo / 2 + lin1LoQ)).contains ((u2Lo : ℝ) / 2 + (lin1LoQ : ℝ)) := by
      simpa using bOfRatQ_sound hbc_add.1
    exact bAdd_sound hq_c hobj2_c hbCoeff_ok
  have hobj_expand : dualObjR (evalUBasis B ρ) (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) (m - d) (m + d) -
        evalUBasis B ρ m =
      (dualObjR (evalUBasis B ρ) dv₀.toR (m - d) (m + d) - evalUBasis B ρ m) +
        d * dualObjR (evalUBasis B ρ) dv₁.toR (m - d) (m + d) +
        d ^ 2 * dualObjR (evalUBasis B ρ) dv₂.toR (m - d) (m + d) := by
    unfold diagQuadDual
    rw [dualObjR_add, dualObjR_add, dualObjR_smul, dualObjR_smul]
    ring
  have hmargin_ge : ((u2Lo : ℝ) / 2 + (lin1LoQ : ℝ) + v₂) * d ^ 2 ≤
      dualObjR (evalUBasis B ρ) (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) (m - d) (m + d) -
        evalUBasis B ρ m := by
    rw [hobj_expand, hdv0_obj]
    have h0_ge : ((u2Lo : ℝ) / 2) * d ^ 2 ≤
        (evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d)) / 2 - evalUBasis B ρ m := by
      nlinarith only [hmid_ge]
    have h1_ge : (lin1LoQ : ℝ) * d ^ 2 ≤ d * dualObjR (evalUBasis B ρ) dv₁.toR (m - d) (m + d) := by
      rw [hlin1_cast]
      nlinarith only [hdv1_lb, hd0]
    have h2_ge : v₂ * d ^ 2 ≤ d ^ 2 * dualObjR (evalUBasis B ρ) dv₂.toR (m - d) (m + d) := by
      nlinarith only [hv₂_le, sq_nonneg d]
    linarith only [h0_ge, h1_ge, h2_ge]
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd0
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcoeff_ok ⊢
    have hnn := bIsNonneg_sound hcoeff_ok hcoeff_c
    nlinarith only [hmargin_ge, hnn, hd2_pos]
  · simp only [↓reduceIte] at hcoeff_ok ⊢
    have hpos := bIsPos_sound hcoeff_ok hcoeff_c
    nlinarith only [hmargin_ge, hpos, hd2_pos]

/-- **(E2') Soundness of `diagQuadCornerCollar_ok`**:
    Produces `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict` for ALL `c₀, c₁ ∈ cBox`
    with `c₀ < c₁` and all `ρ ∈ rBox` with `0 ≤ ρ ≤ ρHi`. -/
theorem diagQuadCornerCollar_sound
    (B : MidRhoBasis) (rBox cBox : RatInterval)
    (dMax ρHi : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tree : SplitTree2DFast)
    (u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool)
    (hok : diagQuadCornerCollar_ok B rBox cBox dMax ρHi dv₀ dv₁ dv₂ tree u2Lo u2Hi u1Lo u1Hi strict = true)
    {ρ c₀ c₁ : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hc₀_mem : cBox.mem c₀) (hc₁_mem : cBox.mem c₁) (hcc : c₀ < c₁) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold diagQuadCornerCollar_ok at hok
  dsimp only at hok
  obtain ⟨hhdr, hok⟩ := bool_if_not_false hok
  obtain ⟨hcond2, hok⟩ := bool_if_not_false hok
  have hd9 := (Bool.and_eq_true _ _).mp hhdr
  have hd8 := (Bool.and_eq_true _ _).mp hd9.1
  have hd7 := (Bool.and_eq_true _ _).mp hd8.1
  have hd6 := (Bool.and_eq_true _ _).mp hd7.1
  have hd5 := (Bool.and_eq_true _ _).mp hd6.1
  have hd4 := (Bool.and_eq_true _ _).mp hd5.1
  have hd3 := (Bool.and_eq_true _ _).mp hd4.1
  have hd2 := (Bool.and_eq_true _ _).mp hd3.1
  have hd1 := (Bool.and_eq_true _ _).mp hd2.1
  have hbds := of_decide_eq_true hd5.2
  have hdMax_pos : (0 : ℝ) < (dMax : ℝ) := by exact_mod_cast hbds.1
  have hcLo_pos : (0 : ℝ) < (((cBox.loN : ℚ) / (cBox.loD : ℚ) : ℚ) : ℝ) := by exact_mod_cast hbds.2.1
  have hcHi_le1 : (((cBox.hiN : ℚ) / (cBox.hiD : ℚ) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.2.1
  have hdMax_ge : ((((cBox.hiN : ℚ) / (cBox.hiD : ℚ) - (cBox.loN : ℚ) / (cBox.loD : ℚ)) / 2 : ℚ) : ℝ) ≤ (dMax : ℝ) := by
    exact_mod_cast hbds.2.2.2.2.1
  have hρHi0 : (0 : ℝ) ≤ (ρHi : ℝ) := by exact_mod_cast hbds.2.2.2.2.2.1
  have hρHi1 : (ρHi : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.2.2.2.2.1
  have hu2Hi_le0 : u2Hi ≤ 0 := hbds.2.2.2.2.2.2.2
  have hρ1 : ρ ≤ 1 := le_trans hρ_le hρHi1
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0], hρ1⟩
  have hct3 := (Bool.and_eq_true _ _).mp hcond2
  have hct2 := (Bool.and_eq_true _ _).mp hct3.1
  have hct1 := (Bool.and_eq_true _ _).mp hct2.1
  have hp3 := (Bool.and_eq_true _ _).mp hok
  have hp2 := (Bool.and_eq_true _ _).mp hp3.1
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hTh : List.Forall₂ Ball48.contains (B.thetaBall rBox) (B.thetaAt ρ) :=
    thetaEnclosure_sound B rBox hρ_mem hband hct1.1
  have hH : (bHRho rBox.toBall).contains (hRho ρ) :=
    bHRho_sound (rBox.toBall_sound hρ_mem hct1.2) hρ_abs hct2.2
  have ht2 : (bEvalUT2 B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall)).contains
      (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) := by
    simpa [MidRhoBasis.powersQ] using bEvalUT2_sound B.powers B.mMax hTh hH hct3.2
  set m := (c₀ + c₁) / 2
  set d := (c₁ - c₀) / 2
  have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
  have hm_add : m + d = c₁ := by dsimp [m, d]; ring
  have hd0 : 0 < d := by dsimp [d]; linarith only [hcc]
  have hd_le : d ≤ (dMax : ℝ) := by
    have hc0_lo := hc₀_mem.1
    have hc1_hi := hc₁_mem.2
    push_cast at hdMax_ge
    dsimp [d]
    linarith only [hc0_lo, hc1_hi, hdMax_ge]
  have hc₀_pos : 0 < m - d := by
    rw [hm_sub]
    have h1 := hc₀_mem.1
    push_cast at hcLo_pos
    linarith only [hcLo_pos, h1]
  have hc₁_le1 : m + d ≤ 1 := by
    rw [hm_add]
    have h2 := hc₁_mem.2
    push_cast at hcHi_le1
    linarith only [hcHi_le1, h2]
  have hcBox_dens : cBox.loD ≠ 0 ∧ cBox.hiD ≠ 0 := by
    refine ⟨?_, ?_⟩
    · intro h; simp [h] at hd3
    · intro h; simp [h] at hd4
  have ⟨he0A_nn, he0B_nn, he1A_nn, he1B_nn, hfeas_tree⟩ :=
    diagQuadCollar_feas hd0 hd_le hdMax_pos hρ0 hρ_le hρHi0 hρHi1
      hd1.1 hd1.2 hd6.2 hd7.2 hd8.2 hd9.2 hp1.1
  have hmargin := diagQuadCornerCollar_margin B rBox cBox dv₀ dv₁ dv₂ u2Lo u2Hi u1Lo u1Hi strict
    (B.thetaBall rBox) (bEvalUT2 B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall))
    hd1.1 hd1.2 hd2.2 hp1.2 hu2Hi_le0 hp3.2 hband hρ_mem hρ_abs hTh ht2
    (hm_sub.symm ▸ hc₀_mem) (hm_add.symm ▸ hc₁_mem) hc₀_pos hc₁_le1 hcBox_dens hd0
    (fun ξ hξ_mem hξ_nn => by
      have hu1_bds := evalU'Bounds_sound B rBox cBox u1Lo u1Hi hp2.2 hband hρ_mem hρ_abs hξ_mem hξ_nn
      rcases le_or_gt 0 (dv₁.e1A : ℝ) with hα_nn | hα_neg
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hu1_bds.1.le hα_nn)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hu1_bds.2.le hα_neg.le))
  rw [hm_sub, hm_add] at hmargin
  refine bellmanDualCert_of_dualVec7R (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d)
    he0A_nn he0B_nn he1A_nn he1B_nn hfeas_tree ?_
  exact hmargin

/-! #### Shared-Correlation `U'(1)` Endpoint Lower Bound & `diagQuadCornerCollarShared_ok` -/

private def bUnit : Ball48 := { mid := O48, rad := S48, ok := true }
private def bUnitSq : Ball48 := { mid := O48 + S48 / 2, rad := S48 / 2, ok := true }

private lemma bUnit_sound {s : ℝ} (hs : |s| ≤ 1) : bUnit.contains s := by
  have hs48 : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩
  · have h := (abs_le.mp hs).1
    change (O48 : ℝ) - (O48 : ℝ) - (S48 : ℝ) ≤ s * (S48 : ℝ)
    nlinarith [hs48]
  · have h := (abs_le.mp hs).2
    change s * (S48 : ℝ) ≤ (O48 : ℝ) - (O48 : ℝ) + (S48 : ℝ)
    nlinarith [hs48]

private lemma bUnitSq_sound {s : ℝ} (hs : |s| ≤ 1) : bUnitSq.contains (s * s) := by
  have hs48 : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩
  · have hss0 : 0 ≤ s * s := mul_self_nonneg s
    change ((O48 + S48 / 2 : Nat) : ℝ) - (O48 : ℝ) - ((S48 / 2 : Nat) : ℝ) ≤ (s * s) * (S48 : ℝ)
    push_cast
    nlinarith [hs48]
  · have h1 := abs_le.mp hs
    have hss1 : s * s ≤ 1 := by nlinarith [h1.1, h1.2]
    have hS_eq : ((S48 / 2 : Nat) : ℝ) * 2 = (S48 : ℝ) := by norm_num [S48]
    change (s * s) * (S48 : ℝ) ≤ ((O48 + S48 / 2 : Nat) : ℝ) - (O48 : ℝ) + ((S48 / 2 : Nat) : ℝ)
    push_cast
    nlinarith [hs48, hS_eq]

private lemma bListSum_foldl_ok_mem : ∀ (l : List Ball48) (z : Ball48),
    (l.foldl bAdd z).ok = true → z.ok = true ∧ ∀ x ∈ l, x.ok = true
  | [], _z, h => ⟨h, fun _ hx => by simp at hx⟩
  | hd :: tl, z, h => by
    have ⟨hz1, htl⟩ := bListSum_foldl_ok_mem tl (bAdd z hd) h
    have hz := bAdd_ok_imp hz1
    exact ⟨hz.1, fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hz.2
      · exact htl x hx⟩

private lemma bListSum_ok_mem {l : List Ball48} (h : (bListSum l).ok = true) :
    ∀ x ∈ l, x.ok = true :=
  (bListSum_foldl_ok_mem l b0 h).2

/-- Exact integer values of `chebT m 0`. -/
def chebTZeroInt : ℕ → Int
  | 0 => 1
  | 1 => 0
  | m + 2 => -chebTZeroInt m

lemma chebT_zero_eq (m : ℕ) : chebT m 0 = (chebTZeroInt m : ℝ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [chebT, chebTZeroInt]
    | 1 => simp [chebT, chebTZeroInt]
    | k + 2 =>
      have hk := ih k (by omega)
      simp only [chebT, chebTZeroInt, mul_zero, zero_mul, zero_sub, Int.cast_neg]
      linarith

lemma chebT_neg_one_eq (m : ℕ) : chebT m (-1) = (-1 : ℝ) ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [chebT]
    | 1 => simp [chebT]
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk := ih k (by omega)
      simp only [chebT]
      rw [hk1, hk]
      ring

private lemma sum_pw_one (l : List (ℚ × ℝ)) :
    4 * (l.map (fun p => p.2 * phiHalfPower p.1)).sum +
      (l.map (fun p => p.2 * ((p.1 : ℝ) * (1 : ℝ) ^ ((p.1 : ℝ) - 1) - 1))).sum =
    (l.map (fun p => p.2 * ((p.1 : ℝ) - 1 + 4 * phiHalfPower p.1))).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hterm :
        4 * (hd.2 * phiHalfPower hd.1) + hd.2 * ((hd.1 : ℝ) * (1 : ℝ) ^ ((hd.1 : ℝ) - 1) - 1) =
        hd.2 * ((hd.1 : ℝ) - 1 + 4 * phiHalfPower hd.1) := by
      rw [Real.one_rpow]
      ring
    linarith [ih, hterm]

private lemma sum_ch_one (l : List (ℕ × ℝ)) :
    4 * (l.map (fun p => p.2 * ((1 / 4 : ℝ) * chebT p.1 0))).sum +
      (l.map (fun p => p.2 * ((1 - 2 * 1) * chebT p.1 (1 - 2 * 1) -
        2 * (1 * (1 - 1)) * chebTp p.1 (1 - 2 * 1)))).sum =
    (l.map (fun p => p.2 * ((chebTZeroInt p.1 - (-1 : Int) ^ p.1 : Int) : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h0 := chebT_zero_eq hd.1
    have h1 : chebT hd.1 (1 - 2 * (1 : ℝ)) = (-1 : ℝ) ^ hd.1 := by
      rw [show (1 - 2 * (1 : ℝ)) = -1 by ring, chebT_neg_one_eq]
    have hterm :
        4 * (hd.2 * ((1 / 4 : ℝ) * chebT hd.1 0)) +
          hd.2 * ((1 - 2 * 1) * chebT hd.1 (1 - 2 * 1) -
            2 * (1 * (1 - 1)) * chebTp hd.1 (1 - 2 * 1)) =
        hd.2 * ((chebTZeroInt hd.1 - (-1 : Int) ^ hd.1 : Int) : ℝ) := by
      rw [h0, h1]
      push_cast
      ring
    linarith [ih, hterm]

lemma evalU'_one_eq (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal : ℝ) :
    evalU' powers mMax theta hVal 1 =
      3 - 4 * hVal +
        ((powers.zip theta).map (fun p => p.2 * ((p.1 : ℝ) - 1 + 4 * phiHalfPower p.1))).sum +
        ((((List.range mMax).map (· + 1)).zip (theta.drop powers.length)).map
          (fun p => p.2 * ((chebTZeroInt p.1 - (-1 : Int) ^ p.1 : Int) : ℝ))).sum := by
  unfold evalU' evalUT2 phiHalfCheb
  dsimp only
  linarith [sum_pw_one (powers.zip theta),
    sum_ch_one (((List.range mMax).map (· + 1)).zip (theta.drop powers.length))]

private lemma two_mul_sqrt_le_tangent {z y : ℝ} (hz : 0 ≤ z) (hy : 0 < y) :
    2 * Real.sqrt z ≤ z / y + y := by
  have hsq : 0 ≤ (Real.sqrt z - y) ^ 2 := sq_nonneg _
  have hsz : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz
  have hle : 2 * y * Real.sqrt z ≤ z + y ^ 2 := by nlinarith [hsq, hsz]
  have hmul : (2 * Real.sqrt z) * y ≤ (z / y + y) * y := by
    rw [add_mul, div_mul_cancel₀ z hy.ne']
    linarith only [hle, show y * y = y ^ 2 by ring]
  exact le_of_mul_le_mul_right hmul hy

/-- Positive rational `2^-24` approximation to `√z`. -/
def approxSqrtRat (z : ℚ) : ℚ :=
  let s : Nat := Nat.sqrt ((z.num.toNat * S48) / z.den)
  ((max 1 s : Nat) : ℚ) / (16777216 : ℚ)

private lemma approxSqrtRat_pos (z : ℚ) : (0 : ℝ) < (approxSqrtRat z : ℝ) := by
  unfold approxSqrtRat
  have h1 : (1 : ℝ) ≤ ((max 1 (Nat.sqrt ((z.num.toNat * S48) / z.den)) : Nat) : ℝ) := by
    exact_mod_cast le_max_left 1 _
  push_cast
  positivity

/-- Quadratic coefficients `(a_i, b_i, c_i)` of `θ_i(rMid + rHw * s)` on `s ∈ [-1, 1]`. -/
def normQuadCoefs (B : MidRhoBasis) (rBox : RatInterval) : List (ℚ × ℚ × ℚ) :=
  let rLo : ℚ := (rBox.loN : ℚ) / (rBox.loD : ℚ)
  let rHi : ℚ := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
  let rMid : ℚ := (rLo + rHi) / 2
  let rHw : ℚ := (rHi - rLo) / 2
  let bLo : ℚ := B.rhoLoQ
  let bHi : ℚ := B.rhoHiQ
  match B.coefs with
  | .lin thLo thHi =>
    let tMid := (rMid - bLo) / (bHi - bLo)
    let tHw := rHw / (bHi - bLo)
    (thLo.zip thHi).map fun p =>
      let aq := pairToRat p.1
      let bq := pairToRat p.2
      ((1 - tMid) * aq + tMid * bq, tHw * (bq - aq), 0)
  | .quad a b d =>
    let bMid := (bLo + bHi) / 2
    let bHw := (bHi - bLo) / 2
    let u0 := (rMid - bMid) / bHw
    let u1 := rHw / bHw
    ((a.zip b).zip d).map fun p =>
      let aq := pairToRat p.1.1
      let bq := pairToRat p.1.2
      let dq := pairToRat p.2
      (aq + bq * u0 + dq * (u0 * u0),
       bq * u1 + 2 * dq * u0 * u1,
       dq * (u1 * u1))

lemma thetaAt_eq_normQuadCoefs (B : MidRhoBasis) (rBox : RatInterval)
    (hband : B.rhoLoR < B.rhoHiR) (s : ℝ) :
    let rLo : ℚ := (rBox.loN : ℚ) / (rBox.loD : ℚ)
    let rHi : ℚ := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
    let rMid : ℚ := (rLo + rHi) / 2
    let rHw : ℚ := (rHi - rLo) / 2
    B.thetaAt ((rMid : ℝ) + (rHw : ℝ) * s) =
      (normQuadCoefs B rBox).map (fun t => (t.1 : ℝ) + (t.2.1 : ℝ) * s + (t.2.2 : ℝ) * (s * s)) := by
  intro rLo rHi rMid rHw
  unfold MidRhoBasis.thetaAt normQuadCoefs
  have hden : B.rhoHiR - B.rhoLoR ≠ 0 := (sub_pos.mpr hband).ne'
  have hbLo_cast : (B.rhoLoQ : ℝ) = B.rhoLoR := by
    unfold MidRhoBasis.rhoLoQ MidRhoBasis.rhoLoR; push_cast; rfl
  have hbHi_cast : (B.rhoHiQ : ℝ) = B.rhoHiR := by
    unfold MidRhoBasis.rhoHiQ MidRhoBasis.rhoHiR; push_cast; rfl
  have hrMid_eq : (rMid : ℝ) = (((rBox.loN : ℝ) / (rBox.loD : ℝ)) + ((rBox.hiN : ℝ) / (rBox.hiD : ℝ))) / 2 := by
    dsimp [rMid, rLo, rHi]; push_cast; rfl
  have hrHw_eq : (rHw : ℝ) = (((rBox.hiN : ℝ) / (rBox.hiD : ℝ)) - ((rBox.loN : ℝ) / (rBox.loD : ℝ))) / 2 := by
    dsimp [rHw, rLo, rHi]; push_cast; rfl
  cases hc : B.coefs with
  | lin thLo thHi =>
    simp only [List.map_map]
    congr 1
    ext p
    simp only [Function.comp_def]
    unfold interpLin
    rw [hrMid_eq, hrHw_eq]
    push_cast
    simp only [pairToRat_cast, hbLo_cast, hbHi_cast]
    generalize ((rBox.loN : ℝ) / (rBox.loD : ℝ)) = xLo
    generalize ((rBox.hiN : ℝ) / (rBox.hiD : ℝ)) = xHi
    field_simp [hden]
    ring
  | quad a b d =>
    simp only [List.map_map]
    congr 1
    ext p
    simp only [Function.comp_def]
    unfold interpQuad
    rw [hrMid_eq, hrHw_eq]
    push_cast
    simp only [pairToRat_cast, hbLo_cast, hbHi_cast]
    generalize ((rBox.loN : ℝ) / (rBox.loD : ℝ)) = xLo
    generalize ((rBox.hiN : ℝ) / (rBox.hiD : ℝ)) = xHi
    field_simp [hden]
    ring

private def pwWeightB (p : Nat × Nat) : Ball48 :=
  bAdd (bSub (bOfRatQ (dyadicToRat p)) b1) (bMul b4 (bSub (bPowDyadic b1_2 p.1 p.2) b1_2))

private noncomputable def pwWeightR (p : Nat × Nat) : ℝ :=
  dyadicToReal p - 1 + 4 * phiHalfPower (dyadicToRat p)

private lemma pwWeightB_sound (p : Nat × Nat) (hok : (pwWeightB p).ok = true) :
    (pwWeightB p).contains (pwWeightR p) := by
  unfold pwWeightB at hok
  unfold pwWeightB pwWeightR
  have ha := bAdd_ok_imp hok
  have hs1 := bSub_ok_imp ha.1
  have hm := bMul_ok_imp ha.2
  have hs2 := bSub_ok_imp hm.2
  have hq := bOfRatQ_sound hs1.1
  have hpow := bPowDyadic_sound p.1 p.2 b1_2_sound (by norm_num) hs2.1
  have hres := bAdd_sound (bSub_sound hq b1_sound ha.1)
    (bMul_sound b4_sound (bSub_sound hpow b1_2_sound hm.2) ha.2) hok
  have hpow_eq : (1 / 2 : ℝ) ^ ((p.1 : ℝ) / (2 : ℝ) ^ p.2) =
      (1 / 2 : ℝ) ^ (dyadicToReal p) := by
    unfold dyadicToReal; push_cast; rfl
  have heq : ((dyadicToRat p : ℚ) : ℝ) - 1 +
        4 * ((1 / 2 : ℝ) ^ ((p.1 : ℝ) / (2 : ℝ) ^ p.2) - 1 / 2) =
      dyadicToReal p - 1 + 4 * phiHalfPower (dyadicToRat p) := by
    unfold phiHalfPower
    rw [hpow_eq, dyadicToRat_cast]
  exact heq ▸ hres

private def chWeightB (m : ℕ) : Ball48 :=
  bOfRatQ ((chebTZeroInt m - (-1 : Int) ^ m : Int) : ℚ)

private noncomputable def chWeightR (m : ℕ) : ℝ :=
  ((chebTZeroInt m - (-1 : Int) ^ m : Int) : ℝ)

private lemma chWeightB_sound (m : ℕ) (hok : (chWeightB m).ok = true) :
    (chWeightB m).contains (chWeightR m) := by
  unfold chWeightB at hok
  unfold chWeightB chWeightR
  simpa only [Rat.cast_intCast] using bOfRatQ_sound hok

private def bEvalU'At1Terms (B : MidRhoBasis) (rBox : RatInterval) : List (Ball48 × ℚ × ℚ × ℚ) :=
  let coefs := normQuadCoefs B rBox
  let pwTerms := (B.powers.zip coefs).map fun pc => (pwWeightB pc.1, pc.2)
  let chTerms := (((List.range B.mMax).map (· + 1)).zip (coefs.drop B.powers.length)).map
    fun mc => (chWeightB mc.1, mc.2)
  pwTerms ++ chTerms

private noncomputable def evalU'At1Terms (B : MidRhoBasis) (rBox : RatInterval) :
    List (ℝ × ℚ × ℚ × ℚ) :=
  let coefs := normQuadCoefs B rBox
  let pwTerms := (B.powers.zip coefs).map fun pc => (pwWeightR pc.1, pc.2)
  let chTerms := (((List.range B.mMax).map (· + 1)).zip (coefs.drop B.powers.length)).map
    fun mc => (chWeightR mc.1, mc.2)
  pwTerms ++ chTerms

/-- Shared-correlation `Ball48` enclosure `(bA, bB, bC)` for `U'(1)` as `A + B * s + C * s^2`
    over `s ∈ [-1, 1]` (`ρ = rMid + rHw * s`). -/
def bEvalU'At1Quad (B : MidRhoBasis) (rBox : RatInterval) : Ball48 × Ball48 × Ball48 :=
  let rLo : ℚ := (rBox.loN : ℚ) / (rBox.loD : ℚ)
  let rHi : ℚ := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
  let rMid : ℚ := (rLo + rHi) / 2
  let rHw : ℚ := (rHi - rLo) / 2
  let zP : ℚ := (1 + rMid) / 2
  let zM : ℚ := (1 - rMid) / 2
  let yP : ℚ := approxSqrtRat zP
  let yM : ℚ := approxSqrtRat zM
  let aH : ℚ := 3 - (zP / yP + yP + zM / yM + yM)
  let bH : ℚ := rHw / (2 * yM) - rHw / (2 * yP)
  let terms := bEvalU'At1Terms B rBox
  let bA := bAdd (bOfRatQ aH) (bListSum (terms.map fun t => bMul t.1 (bOfRatQ t.2.1)))
  let bB := bAdd (bOfRatQ bH) (bListSum (terms.map fun t => bMul t.1 (bOfRatQ t.2.2.1)))
  let bC := bListSum (terms.map fun t => if t.2.2.2 == 0 then b0 else bMul t.1 (bOfRatQ t.2.2.2))
  (bA, bB, bC)

/-- Shared-correlation rational lower bound check `(u1Lo : ℝ) < evalU' ... 1` across `rBox`. -/
def evalU'At1SharedLower_ok (B : MidRhoBasis) (rBox : RatInterval) (u1Lo : ℚ) : Bool :=
  let rLo : ℚ := (rBox.loN : ℚ) / (rBox.loD : ℚ)
  let rHi : ℚ := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
  if !(decide (rLo ≤ rHi)) then false
  else
    let (bA, bB, bC) := bEvalU'At1Quad B rBox
    let bRes := bAdd bA (bAdd (bMul bB bUnit) (bMul bC bUnitSq))
    bIsPos (bSub bRes (bOfRatQ u1Lo))

private lemma pwTerms_forall2 (l : List ((Nat × Nat) × ℚ × ℚ × ℚ))
    (hok : ∀ pc ∈ l, (pwWeightB pc.1).ok = true) :
    List.Forall₂ (fun (b : Ball48 × ℚ × ℚ × ℚ) (r : ℝ × ℚ × ℚ × ℚ) =>
        b.1.contains r.1 ∧ b.2 = r.2)
      (l.map fun pc => (pwWeightB pc.1, pc.2)) (l.map fun pc => (pwWeightR pc.1, pc.2)) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.forall₂_cons]
    exact ⟨⟨pwWeightB_sound hd.1 (hok hd (by simp)), trivial⟩,
      ih (fun x hx => hok x (by simp [hx]))⟩

private lemma chTerms_forall2 (l : List (Nat × ℚ × ℚ × ℚ))
    (hok : ∀ mc ∈ l, (chWeightB mc.1).ok = true) :
    List.Forall₂ (fun (b : Ball48 × ℚ × ℚ × ℚ) (r : ℝ × ℚ × ℚ × ℚ) =>
        b.1.contains r.1 ∧ b.2 = r.2)
      (l.map fun mc => (chWeightB mc.1, mc.2)) (l.map fun mc => (chWeightR mc.1, mc.2)) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.forall₂_cons]
    exact ⟨⟨chWeightB_sound hd.1 (hok hd (by simp)), trivial⟩,
      ih (fun x hx => hok x (by simp [hx]))⟩

private lemma forall2_append' {α β : Type*} {R : α → β → Prop}
    {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h1 : List.Forall₂ R a₁ b₁) (h2 : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h1 with
  | nil => simpa using h2
  | cons ha _ ih => exact List.Forall₂.cons ha ih

private lemma bEvalU'At1Terms_forall2 (B : MidRhoBasis) (rBox : RatInterval)
    (hok : ∀ t ∈ bEvalU'At1Terms B rBox, t.1.ok = true) :
    List.Forall₂ (fun (b : Ball48 × ℚ × ℚ × ℚ) (r : ℝ × ℚ × ℚ × ℚ) =>
        b.1.contains r.1 ∧ b.2 = r.2)
      (bEvalU'At1Terms B rBox) (evalU'At1Terms B rBox) := by
  unfold bEvalU'At1Terms evalU'At1Terms
  apply forall2_append'
  · apply pwTerms_forall2
    intro pc hpc
    exact hok (pwWeightB pc.1, pc.2) (List.mem_append_left _ (List.mem_map_of_mem hpc))
  · apply chTerms_forall2
    intro mc hmc
    exact hok (chWeightB mc.1, mc.2) (List.mem_append_right _ (List.mem_map_of_mem hmc))

private lemma evalU'At1Terms_sum_eq (B : MidRhoBasis) (rBox : RatInterval)
    (hband : B.rhoLoR < B.rhoHiR) (s : ℝ) :
    let rLo : ℚ := (rBox.loN : ℚ) / (rBox.loD : ℚ)
    let rHi : ℚ := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
    let rMid : ℚ := (rLo + rHi) / 2
    let rHw : ℚ := (rHi - rLo) / 2
    let θ := B.thetaAt ((rMid : ℝ) + (rHw : ℝ) * s)
    ((evalU'At1Terms B rBox).map (fun t => t.1 * (t.2.1 : ℝ))).sum +
      ((evalU'At1Terms B rBox).map (fun t => t.1 * (t.2.2.1 : ℝ))).sum * s +
      ((evalU'At1Terms B rBox).map (fun t => t.1 * (t.2.2.2 : ℝ))).sum * (s * s) =
      ((B.powersQ.zip θ).map (fun p => p.2 * ((p.1 : ℝ) - 1 + 4 * phiHalfPower p.1))).sum +
        ((((List.range B.mMax).map (· + 1)).zip (θ.drop B.powersQ.length)).map
          (fun p => p.2 * ((chebTZeroInt p.1 - (-1 : Int) ^ p.1 : Int) : ℝ))).sum := by
  intro rLo rHi rMid rHw θ
  have hθ : θ = (normQuadCoefs B rBox).map
      (fun t => (t.1 : ℝ) + (t.2.1 : ℝ) * s + (t.2.2 : ℝ) * (s * s)) :=
    thetaAt_eq_normQuadCoefs B rBox hband s
  have hsum_split : ∀ (l : List (ℝ × ℚ × ℚ × ℚ)),
      (l.map (fun t => t.1 * (t.2.1 : ℝ))).sum +
        (l.map (fun t => t.1 * (t.2.2.1 : ℝ))).sum * s +
        (l.map (fun t => t.1 * (t.2.2.2 : ℝ))).sum * (s * s) =
      (l.map (fun t => t.1 * ((t.2.1 : ℝ) + (t.2.2.1 : ℝ) * s + (t.2.2.2 : ℝ) * (s * s)))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith [ih, show hd.1 * (hd.2.1 : ℝ) + (hd.1 * (hd.2.2.1 : ℝ)) * s +
        (hd.1 * (hd.2.2.2 : ℝ)) * (s * s) =
        hd.1 * ((hd.2.1 : ℝ) + (hd.2.2.1 : ℝ) * s + (hd.2.2.2 : ℝ) * (s * s)) by ring]
  rw [hsum_split]
  unfold evalU'At1Terms
  rw [List.map_append, List.sum_append]
  have hpw_eq :
      (((B.powers.zip (normQuadCoefs B rBox)).map fun pc => (pwWeightR pc.1, pc.2)).map
          fun t => t.1 * ((t.2.1 : ℝ) + (t.2.2.1 : ℝ) * s + (t.2.2.2 : ℝ) * (s * s))).sum =
      ((B.powersQ.zip θ).map (fun p => p.2 * ((p.1 : ℝ) - 1 + 4 * phiHalfPower p.1))).sum := by
    rw [hθ]
    unfold MidRhoBasis.powersQ pwWeightR
    clear hsum_split hθ θ
    generalize B.powers = pws
    generalize normQuadCoefs B rBox = nqs
    induction pws generalizing nqs with
    | nil => simp
    | cons phd ptl ih =>
      cases nqs with
      | nil => simp
      | cons chd ctl =>
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
        have hterm :
            (dyadicToReal phd - 1 + 4 * phiHalfPower (dyadicToRat phd)) *
              ((chd.1 : ℝ) + (chd.2.1 : ℝ) * s + (chd.2.2 : ℝ) * (s * s)) =
            ((chd.1 : ℝ) + (chd.2.1 : ℝ) * s + (chd.2.2 : ℝ) * (s * s)) *
              (((dyadicToRat phd : ℚ) : ℝ) - 1 + 4 * phiHalfPower (dyadicToRat phd)) := by
          rw [dyadicToRat_cast]
          ring
        linarith [ih ctl, hterm]
  have hch_eq :
      ((((List.range B.mMax).map (· + 1)).zip ((normQuadCoefs B rBox).drop B.powers.length)).map
          (fun mc => (chWeightR mc.1, mc.2)) |>.map
          (fun t => t.1 * ((t.2.1 : ℝ) + (t.2.2.1 : ℝ) * s + (t.2.2.2 : ℝ) * (s * s)))).sum =
      ((((List.range B.mMax).map (· + 1)).zip (θ.drop B.powersQ.length)).map
          (fun p => p.2 * ((chebTZeroInt p.1 - (-1 : Int) ^ p.1 : Int) : ℝ))).sum := by
    rw [hθ]
    have hlen : B.powersQ.length = B.powers.length := by simp [MidRhoBasis.powersQ]
    rw [hlen, ← List.map_drop]
    unfold chWeightR
    clear hpw_eq hsum_split hθ θ hlen
    generalize (List.range B.mMax).map (· + 1) = l1
    generalize (normQuadCoefs B rBox).drop B.powers.length = l2
    induction l1 generalizing l2 with
    | nil => simp
    | cons mhd mtl ih =>
      cases l2 with
      | nil => simp
      | cons chd ctl =>
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
        linarith [ih ctl, show ((chebTZeroInt mhd - (-1 : Int) ^ mhd : Int) : ℝ) *
          ((chd.1 : ℝ) + (chd.2.1 : ℝ) * s + (chd.2.2 : ℝ) * (s * s)) =
          ((chd.1 : ℝ) + (chd.2.1 : ℝ) * s + (chd.2.2 : ℝ) * (s * s)) *
            ((chebTZeroInt mhd - (-1 : Int) ^ mhd : Int) : ℝ) by ring]
  rw [hpw_eq, hch_eq]

private lemma forall2_mul_rat_of_all
    (bs : List (Ball48 × ℚ × ℚ × ℚ)) (rs : List (ℝ × ℚ × ℚ × ℚ))
    (hfa : List.Forall₂ (fun b r => b.1.contains r.1 ∧ b.2 = r.2) bs rs)
    (sel : ℚ × ℚ × ℚ → ℚ)
    (hok : ∀ b ∈ bs, (bMul b.1 (bOfRatQ (sel b.2))).ok = true) :
    List.Forall₂ Ball48.contains
      (bs.map fun t => bMul t.1 (bOfRatQ (sel t.2)))
      (rs.map fun t => t.1 * (sel t.2 : ℝ)) := by
  induction hfa with
  | nil => simp
  | @cons b r bs' rs' h _ ih =>
    simp only [List.map_cons, List.forall₂_cons]
    have hm_ok := hok b (by simp)
    have hq_c := bOfRatQ_sound (bMul_ok_imp hm_ok).2
    refine ⟨?_, ih (fun x hx => hok x (by simp [hx]))⟩
    rw [← h.2]
    exact bMul_sound h.1 hq_c hm_ok

private lemma forall2_mul_rat_nz_of_all
    (bs : List (Ball48 × ℚ × ℚ × ℚ)) (rs : List (ℝ × ℚ × ℚ × ℚ))
    (hfa : List.Forall₂ (fun b r => b.1.contains r.1 ∧ b.2 = r.2) bs rs)
    (hok : ∀ b ∈ bs, (if b.2.2.2 == 0 then b0 else bMul b.1 (bOfRatQ b.2.2.2)).ok = true) :
    List.Forall₂ Ball48.contains
      (bs.map fun t => if t.2.2.2 == 0 then b0 else bMul t.1 (bOfRatQ t.2.2.2))
      (rs.map fun t => t.1 * (t.2.2.2 : ℝ)) := by
  induction hfa with
  | nil => simp
  | @cons b r bs' rs' h _ ih =>
    simp only [List.map_cons, List.forall₂_cons]
    have hm_ok := hok b (by simp)
    refine ⟨?_, ih (fun x hx => hok x (by simp [hx]))⟩
    by_cases hz : b.2.2.2 = 0
    · have hzB : (b.2.2.2 == 0) = true := beq_iff_eq.mpr hz
      simp only [hzB, ↓reduceIte]
      rw [← h.2, hz]
      simpa using b0_sound
    · have hzB : (b.2.2.2 == 0) = false := beq_false_of_ne hz
      simp only [hzB, Bool.false_eq_true, ↓reduceIte] at hm_ok ⊢
      have hq_c := bOfRatQ_sound (bMul_ok_imp hm_ok).2
      rw [← h.2]
      exact bMul_sound h.1 hq_c hm_ok

private lemma bQuadUnit_lower_sound {bA bB bC : Ball48} {A B C s : ℝ} {u1Lo : ℚ}
    (hA : bA.contains A) (hB : bB.contains B) (hC : bC.contains C) (hs : |s| ≤ 1)
    (hok : bIsPos (bSub (bAdd bA (bAdd (bMul bB bUnit) (bMul bC bUnitSq))) (bOfRatQ u1Lo)) = true) :
    (u1Lo : ℝ) < A + B * s + C * (s * s) := by
  have hsub_ok := bIsPos_ok_imp hok
  have hres_ok := (bSub_ok_imp hsub_ok).1
  have hu1Lo_ok := (bSub_ok_imp hsub_ok).2
  have hres_add := bAdd_ok_imp hres_ok
  have hbc_add := bAdd_ok_imp hres_add.2
  have hRes_c := bAdd_sound hA
    (bAdd_sound (bMul_sound hB (bUnit_sound hs) hbc_add.1)
      (bMul_sound hC (bUnitSq_sound hs) hbc_add.2) hres_add.2) hres_ok
  have hpos := bIsPos_sound hok (bSub_sound hRes_c (bOfRatQ_sound hu1Lo_ok) hsub_ok)
  linarith only [hpos]

private lemma evalU'At1Quad_aux_sound
    (B : MidRhoBasis) (rBox : RatInterval) (aH bH u1Lo : ℚ) {s : ℝ} (hs : |s| ≤ 1)
    (hok : bIsPos (bSub (bAdd
      (bAdd (bOfRatQ aH) (bListSum ((bEvalU'At1Terms B rBox).map fun t => bMul t.1 (bOfRatQ t.2.1))))
      (bAdd (bMul (bAdd (bOfRatQ bH) (bListSum ((bEvalU'At1Terms B rBox).map fun t => bMul t.1 (bOfRatQ t.2.2.1)))) bUnit)
        (bMul (bListSum ((bEvalU'At1Terms B rBox).map fun t => if t.2.2.2 == 0 then b0 else bMul t.1 (bOfRatQ t.2.2.2))) bUnitSq)))
      (bOfRatQ u1Lo)) = true) :
    (u1Lo : ℝ) <
      ((aH : ℝ) + ((evalU'At1Terms B rBox).map (fun t => t.1 * (t.2.1 : ℝ))).sum) +
        (((bH : ℝ) + ((evalU'At1Terms B rBox).map (fun t => t.1 * (t.2.2.1 : ℝ))).sum) * s +
          ((evalU'At1Terms B rBox).map (fun t => t.1 * (t.2.2.2 : ℝ))).sum * (s * s)) := by
  have hsub_ok := bIsPos_ok_imp hok
  have hres_add := bAdd_ok_imp (bSub_ok_imp hsub_ok).1
  have hbc_add := bAdd_ok_imp hres_add.2
  have hbA_add := bAdd_ok_imp hres_add.1
  have hbB_add := bAdd_ok_imp (bMul_ok_imp hbc_add.1).1
  have hbC_ok := (bMul_ok_imp hbc_add.2).1
  have hterms_ok : ∀ t ∈ bEvalU'At1Terms B rBox, t.1.ok = true := by
    intro t ht
    exact (bMul_ok_imp (bListSum_ok_mem hbA_add.2 _ (List.mem_map_of_mem ht))).1
  have hfa := bEvalU'At1Terms_forall2 B rBox hterms_ok
  have hfaA := forall2_mul_rat_of_all (bEvalU'At1Terms B rBox) (evalU'At1Terms B rBox) hfa (fun x => x.1)
    (fun b hb => bListSum_ok_mem hbA_add.2 _ (List.mem_map_of_mem hb))
  have hfaB := forall2_mul_rat_of_all (bEvalU'At1Terms B rBox) (evalU'At1Terms B rBox) hfa (fun x => x.2.1)
    (fun b hb => bListSum_ok_mem hbB_add.2 _ (List.mem_map_of_mem hb))
  have hfaC := forall2_mul_rat_nz_of_all (bEvalU'At1Terms B rBox) (evalU'At1Terms B rBox) hfa
    (fun b hb => bListSum_ok_mem hbC_ok _ (List.mem_map_of_mem hb))
  have hA_c := bAdd_sound (bOfRatQ_sound hbA_add.1) (bListSum_sound hfaA hbA_add.2) hres_add.1
  have hB_c := bAdd_sound (bOfRatQ_sound hbB_add.1) (bListSum_sound hfaB hbB_add.2) (bMul_ok_imp hbc_add.1).1
  have hC_c := bListSum_sound hfaC hbC_ok
  linarith only [bQuadUnit_lower_sound hA_c hB_c hC_c hs hok]

/-- Soundness of `evalU'At1SharedLower_ok`: certifies `(u1Lo : ℝ) < evalU' ... 1` across `rBox`. -/
theorem evalU'At1SharedLower_sound
    (B : MidRhoBasis) (rBox : RatInterval) (u1Lo : ℚ)
    (hok : evalU'At1SharedLower_ok B rBox u1Lo = true)
    {ρ : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1) :
    (u1Lo : ℝ) < evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) 1 := by
  unfold evalU'At1SharedLower_ok bEvalU'At1Quad at hok
  dsimp only at hok
  obtain ⟨hle_b, hok⟩ := bool_if_not_false hok
  have hle : (rBox.loN : ℚ) / (rBox.loD : ℚ) ≤ (rBox.hiN : ℚ) / (rBox.hiD : ℚ) := of_decide_eq_true hle_b
  set rLo : ℚ := (rBox.loN : ℚ) / (rBox.loD : ℚ)
  set rHi : ℚ := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
  set rMid : ℚ := (rLo + rHi) / 2
  set rHw : ℚ := (rHi - rLo) / 2
  set zP : ℚ := (1 + rMid) / 2
  set zM : ℚ := (1 - rMid) / 2
  set yP : ℚ := approxSqrtRat zP
  set yM : ℚ := approxSqrtRat zM
  set aH : ℚ := 3 - (zP / yP + yP + zM / yM + yM)
  set bH : ℚ := rHw / (2 * yM) - rHw / (2 * yP)
  have hrLo_cast : (rLo : ℝ) = (rBox.loN : ℝ) / (rBox.loD : ℝ) := by dsimp [rLo]; push_cast; rfl
  have hrHi_cast : (rHi : ℝ) = (rBox.hiN : ℝ) / (rBox.hiD : ℝ) := by dsimp [rHi]; push_cast; rfl
  have hρ_lo : (rLo : ℝ) ≤ ρ := hrLo_cast ▸ hρ_mem.1
  have hρ_hi : ρ ≤ (rHi : ℝ) := hrHi_cast ▸ hρ_mem.2
  let s : ℝ := if (rLo : ℝ) = (rHi : ℝ) then 0 else (ρ - (rMid : ℝ)) / (rHw : ℝ)
  have hs_abs : |s| ≤ 1 := by
    by_cases hrr : (rLo : ℝ) = (rHi : ℝ)
    · simp [s, hrr]
    · have hrlt : (rLo : ℝ) < (rHi : ℝ) := lt_of_le_of_ne (le_trans hρ_lo hρ_hi) hrr
      have hrHw_pos : 0 < (rHw : ℝ) := by dsimp [rHw]; push_cast; linarith
      have hMid_eq : (rMid : ℝ) = ((rLo : ℝ) + (rHi : ℝ)) / 2 := by dsimp [rMid]; push_cast; rfl
      have hHw_eq : (rHw : ℝ) = ((rHi : ℝ) - (rLo : ℝ)) / 2 := by dsimp [rHw]; push_cast; rfl
      dsimp [s]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hrr), abs_le]
      constructor
      · rw [le_div_iff₀ hrHw_pos]; linarith
      · rw [div_le_iff₀ hrHw_pos]; linarith
  have hρ_eq : ρ = (rMid : ℝ) + (rHw : ℝ) * s := by
    have hMid_eq : (rMid : ℝ) = ((rLo : ℝ) + (rHi : ℝ)) / 2 := by dsimp [rMid]; push_cast; rfl
    have hHw_eq : (rHw : ℝ) = ((rHi : ℝ) - (rLo : ℝ)) / 2 := by dsimp [rHw]; push_cast; rfl
    by_cases hrr : (rLo : ℝ) = (rHi : ℝ)
    · have hρ_eq' : ρ = (rLo : ℝ) := by linarith
      simp [s, hrr, hMid_eq, hρ_eq']
    · have hrlt : (rLo : ℝ) < (rHi : ℝ) := lt_of_le_of_ne (le_trans hρ_lo hρ_hi) hrr
      have hrHw_ne : (rHw : ℝ) ≠ 0 := by rw [hHw_eq]; linarith
      dsimp [s]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hrr), mul_div_cancel₀ _ hrHw_ne]
      ring
  have hlt_val := evalU'At1Quad_aux_sound B rBox aH bH u1Lo hs_abs hok
  have h1p : 0 ≤ (1 + ρ) / 2 := by have := abs_le.mp hρ_abs; linarith
  have h1m : 0 ≤ (1 - ρ) / 2 := by have := abs_le.mp hρ_abs; linarith
  have hyP_pos : 0 < (yP : ℝ) := approxSqrtRat_pos zP
  have hyM_pos : 0 < (yM : ℝ) := approxSqrtRat_pos zM
  have htP := two_mul_sqrt_le_tangent h1p hyP_pos
  have htM := two_mul_sqrt_le_tangent h1m hyM_pos
  have hhRho : 4 * hRho ρ ≤
      ((1 + ρ) / 2 / (yP : ℝ) + (yP : ℝ)) + ((1 - ρ) / 2 / (yM : ℝ) + (yM : ℝ)) := by
    unfold hRho
    linarith only [htP, htM]
  have haHbH_eq : (aH : ℝ) + (bH : ℝ) * s =
      3 - (((1 + ρ) / 2 / (yP : ℝ) + (yP : ℝ)) + ((1 - ρ) / 2 / (yM : ℝ) + (yM : ℝ))) := by
    rw [hρ_eq]
    dsimp [aH, bH, zP, zM]
    push_cast
    have hp_ne : (yP : ℝ) ≠ 0 := hyP_pos.ne'
    have hm_ne : (yM : ℝ) ≠ 0 := hyM_pos.ne'
    field_simp
    ring
  have hH_le : (aH : ℝ) + (bH : ℝ) * s ≤ 3 - 4 * hRho ρ := by linarith only [hhRho, haHbH_eq]
  have hsum_eq := evalU'At1Terms_sum_eq B rBox hband s
  dsimp only at hsum_eq
  rw [← hρ_eq] at hsum_eq
  have hU1 := evalU'_one_eq B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
  linarith only [hlt_val, hH_le, hsum_eq, hU1]

/-- Checked non-positivity `evalU'' ≤ 0` across `(rBox, cBox)`. -/
def evalU''Nonpos_ok (B : MidRhoBasis) (rBox cBox : RatInterval) : Bool :=
  let bTh := B.thetaBall rBox
  let bH := bHRho rBox.toBall
  let bt2 := bEvalUT2 B.powers B.mMax bTh bH
  if !(bTh.all (·.ok) && rBox.toBall.ok && bH.ok && bt2.ok &&
      cBox.toBall.ok && decide (0 ≤ cBox.loN)) then false
  else
    bIsNonneg (bNeg (bEvalU''OfT2 B.powers B.mMax bTh bt2 cBox.toBall))

lemma evalU''Nonpos_sound
    (B : MidRhoBasis) (rBox cBox : RatInterval)
    (hok : evalU''Nonpos_ok B rBox cBox = true)
    {ρ c : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hc_mem : cBox.mem c) (hc_nn : 0 ≤ c) :
    evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c ≤ 0 := by
  unfold evalU''Nonpos_ok at hok
  dsimp only at hok
  obtain ⟨hcond, hok⟩ := bool_if_not_false hok
  have hd5 := (Bool.and_eq_true _ _).mp hcond
  have hd4 := (Bool.and_eq_true _ _).mp hd5.1
  have hd3 := (Bool.and_eq_true _ _).mp hd4.1
  have hd2 := (Bool.and_eq_true _ _).mp hd3.1
  have hd1 := (Bool.and_eq_true _ _).mp hd2.1
  have hTh := thetaEnclosure_sound B rBox hρ_mem hband hd1.1
  have hH := bHRho_sound (rBox.toBall_sound hρ_mem hd1.2) hρ_abs hd2.2
  have ht2 : (bEvalUT2 B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall)).contains
      (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) := by
    simpa [MidRhoBasis.powersQ] using bEvalUT2_sound B.powers B.mMax hTh hH hd3.2
  have hc := cBox.toBall_sound hc_mem hd4.2
  have hneg_ok : (bNeg (bEvalU''OfT2 B.powers B.mMax (B.thetaBall rBox)
      (bEvalUT2 B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall)) cBox.toBall)).ok = true :=
    bIsNonneg_ok_imp hok
  have hu2_ok := bNeg_ok_imp hneg_ok
  have hu2_c := bEvalU''OfT2_sound B.powers B.mMax hTh ht2 hc hc_nn hu2_ok
  have hnn := bIsNonneg_sound hok (bNeg_sound hu2_c hneg_ok)
  unfold MidRhoBasis.powersQ
  linarith only [hnn]

/-- **(E2-Shared) Quadratic Diagonal `c → 1` Corner Collar Check with Shared-Correlation `U'(1)`**:
    Like `diagQuadCornerCollar_ok`, but discharges the `u1Lo` lower bound via
    `evalU'At1SharedLower_ok` + `evalU'' ≤ 0` monotonicity on `[cLo, 1]` instead of
    decoupled `evalU'Bounds_ok`, avoiding interval-dependency straddling around `U'(1) = 1/2`. -/
def diagQuadCornerCollarShared_ok (B : MidRhoBasis) (rBox cBox : RatInterval)
    (dMax ρHi : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tree : SplitTree2DFast)
    (u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool) : Bool :=
  let cLo := (cBox.loN : ℚ) / (cBox.loD : ℚ)
  let cHi := (cBox.hiN : ℚ) / (cBox.hiD : ℚ)
  if !(dv0DiagBaseCheck dv₀ && dv1DiagSkewCheck dv₁ && dv2SymmNoBCheck dv₂ &&
      !(Nat.beq cBox.loD 0) && !(Nat.beq cBox.hiD 0) &&
      decide (0 < dMax ∧ 0 < cLo ∧ cLo ≤ cHi ∧ cHi ≤ 1 ∧ (cHi - cLo) / 2 ≤ dMax ∧
        0 ≤ ρHi ∧ ρHi ≤ 1 ∧ u2Hi ≤ 0) &&
      quadNonnegOnInterval dv₀.e0A dv₁.e0A dv₂.e0A dMax &&
      quadNonnegOnInterval dv₀.e0B dv₁.e0B dv₂.e0B dMax &&
      quadNonnegOnInterval dv₀.e1A dv₁.e1A dv₂.e1A dMax &&
      quadNonnegOnInterval dv₀.e1B dv₁.e1B dv₂.e1B dMax) then false
  else
    let bTh := B.thetaBall rBox
    let bH := bHRho rBox.toBall
    let bt2 := bEvalUT2 B.powers B.mMax bTh bH
    if !(bTh.all (·.ok) && rBox.toBall.ok && bH.ok && bt2.ok) then false
    else
      let s := dv₁.a1
      let α := dv₁.e1A
      let lin1Lo : ℚ := 2 * (min (α * u1Lo) (α * u1Hi) + (s - α))
      let bObj2 := bDualObjOnBoxCenteredNoB B bTh bt2 cBox dv₂
      let bCoeff := bAdd (bOfRatQ (u2Lo / 2 + lin1Lo)) bObj2
      verifySplitTree2DFast (diagQuadFeasPred2DCentered ρHi dMax dv₀ dv₁ dv₂)
        (diagQuadFeasPred2DCentered ρHi dMax dv₀ dv₁ dv₂) 0 1 1 1 0 1 1 1 tree &&
        evalU''Bounds_ok B rBox cBox u2Lo u2Hi &&
        (if cHi < 1 then
          evalU''Nonpos_ok B rBox { loN := cBox.hiN, loD := cBox.hiD, hiN := 1, hiD := 1 }
         else true) &&
        evalU'At1SharedLower_ok B rBox u1Lo &&
        (if dv₁.e1A < 0 then evalU'Bounds_ok B rBox cBox (-1000000) u1Hi else true) &&
        (if strict then bIsPos bCoeff else bIsNonneg bCoeff)

/-- **(E2-Shared') Soundness of `diagQuadCornerCollarShared_ok`**:
    Produces `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict` for ALL `c₀, c₁ ∈ cBox`
    with `c₀ < c₁` and all `ρ ∈ rBox` with `0 ≤ ρ ≤ ρHi`. -/
theorem diagQuadCornerCollarShared_sound
    (B : MidRhoBasis) (rBox cBox : RatInterval)
    (dMax ρHi : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tree : SplitTree2DFast)
    (u2Lo u2Hi u1Lo u1Hi : ℚ) (strict : Bool)
    (hok : diagQuadCornerCollarShared_ok B rBox cBox dMax ρHi dv₀ dv₁ dv₂ tree u2Lo u2Hi u1Lo u1Hi strict = true)
    {ρ c₀ c₁ : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hc₀_mem : cBox.mem c₀) (hc₁_mem : cBox.mem c₁) (hcc : c₀ < c₁) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold diagQuadCornerCollarShared_ok at hok
  dsimp only at hok
  obtain ⟨hhdr, hok⟩ := bool_if_not_false hok
  obtain ⟨hcond2, hok⟩ := bool_if_not_false hok
  have hd9 := (Bool.and_eq_true _ _).mp hhdr
  have hd8 := (Bool.and_eq_true _ _).mp hd9.1
  have hd7 := (Bool.and_eq_true _ _).mp hd8.1
  have hd6 := (Bool.and_eq_true _ _).mp hd7.1
  have hd5 := (Bool.and_eq_true _ _).mp hd6.1
  have hd4 := (Bool.and_eq_true _ _).mp hd5.1
  have hd3 := (Bool.and_eq_true _ _).mp hd4.1
  have hd2 := (Bool.and_eq_true _ _).mp hd3.1
  have hd1 := (Bool.and_eq_true _ _).mp hd2.1
  have hbds := of_decide_eq_true hd5.2
  have hdMax_pos : (0 : ℝ) < (dMax : ℝ) := by exact_mod_cast hbds.1
  have hcLo_pos : (0 : ℝ) < (((cBox.loN : ℚ) / (cBox.loD : ℚ) : ℚ) : ℝ) := by exact_mod_cast hbds.2.1
  have hcHi_le1 : (((cBox.hiN : ℚ) / (cBox.hiD : ℚ) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.2.1
  have hdMax_ge : ((((cBox.hiN : ℚ) / (cBox.hiD : ℚ) - (cBox.loN : ℚ) / (cBox.loD : ℚ)) / 2 : ℚ) : ℝ) ≤ (dMax : ℝ) := by
    exact_mod_cast hbds.2.2.2.2.1
  have hρHi0 : (0 : ℝ) ≤ (ρHi : ℝ) := by exact_mod_cast hbds.2.2.2.2.2.1
  have hρHi1 : (ρHi : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.2.2.2.2.1
  have hu2Hi_le0 : u2Hi ≤ 0 := hbds.2.2.2.2.2.2.2
  have hρ1 : ρ ≤ 1 := le_trans hρ_le hρHi1
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0], hρ1⟩
  have hct3 := (Bool.and_eq_true _ _).mp hcond2
  have hct2 := (Bool.and_eq_true _ _).mp hct3.1
  have hct1 := (Bool.and_eq_true _ _).mp hct2.1
  have hp5 := (Bool.and_eq_true _ _).mp hok
  have hp4 := (Bool.and_eq_true _ _).mp hp5.1
  have hp3 := (Bool.and_eq_true _ _).mp hp4.1
  have hp2 := (Bool.and_eq_true _ _).mp hp3.1
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hTh : List.Forall₂ Ball48.contains (B.thetaBall rBox) (B.thetaAt ρ) :=
    thetaEnclosure_sound B rBox hρ_mem hband hct1.1
  have hH : (bHRho rBox.toBall).contains (hRho ρ) :=
    bHRho_sound (rBox.toBall_sound hρ_mem hct1.2) hρ_abs hct2.2
  have ht2 : (bEvalUT2 B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall)).contains
      (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) := by
    simpa [MidRhoBasis.powersQ] using bEvalUT2_sound B.powers B.mMax hTh hH hct3.2
  set m := (c₀ + c₁) / 2
  set d := (c₁ - c₀) / 2
  have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
  have hm_add : m + d = c₁ := by dsimp [m, d]; ring
  have hd0 : 0 < d := by dsimp [d]; linarith only [hcc]
  have hd_le : d ≤ (dMax : ℝ) := by
    have hc0_lo := hc₀_mem.1
    have hc1_hi := hc₁_mem.2
    push_cast at hdMax_ge
    dsimp [d]
    linarith only [hc0_lo, hc1_hi, hdMax_ge]
  have hc₀_pos : 0 < m - d := by
    rw [hm_sub]
    have h1 := hc₀_mem.1
    push_cast at hcLo_pos
    linarith only [hcLo_pos, h1]
  have hc₁_le1 : m + d ≤ 1 := by
    rw [hm_add]
    have h2 := hc₁_mem.2
    push_cast at hcHi_le1
    linarith only [hcHi_le1, h2]
  have hcBox_dens : cBox.loD ≠ 0 ∧ cBox.hiD ≠ 0 := by
    refine ⟨?_, ?_⟩
    · intro h; simp [h] at hd3
    · intro h; simp [h] at hd4
  have ⟨he0A_nn, he0B_nn, he1A_nn, he1B_nn, hfeas_tree⟩ :=
    diagQuadCollar_feas hd0 hd_le hdMax_pos hρ0 hρ_le hρHi0 hρHi1
      hd1.1 hd1.2 hd6.2 hd7.2 hd8.2 hd9.2 hp1.1
  have hu1_point : ∀ ξ : ℝ, cBox.mem ξ → 0 ≤ ξ →
      min ((dv₁.e1A : ℝ) * (u1Lo : ℝ)) ((dv₁.e1A : ℝ) * (u1Hi : ℝ)) ≤
        (dv₁.e1A : ℝ) * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ := by
    intro ξ hξ_mem hξ_nn
    rcases le_or_gt 0 (dv₁.e1A : ℝ) with hα_nn | hα_neg
    · have hu1_1 : (u1Lo : ℝ) < evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) 1 :=
        evalU'At1SharedLower_sound B rBox u1Lo hp3.2 hband hρ_mem hρ_abs
      have hξ_pos : 0 < ξ := by
        have h1 := hξ_mem.1
        push_cast at hcLo_pos
        linarith only [hcLo_pos, h1]
      have hξ_le1 : ξ ≤ 1 := by
        have h2 := hξ_mem.2
        push_cast at hcHi_le1
        linarith only [hcHi_le1, h2]
      have hu1_le : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) 1 ≤
          evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ := by
        rcases eq_or_lt_of_le hξ_le1 with rfl | hξ_lt1
        · exact le_rfl
        · have hcont : ContinuousOn (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) (Set.Icc ξ 1) :=
            fun x hx => (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
              (lt_of_lt_of_le hξ_pos hx.1)).continuousAt.continuousWithinAt
          have hderiv : ∀ x ∈ Set.Ioo ξ 1,
              HasDerivAt (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
                (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x) x := fun x hx =>
            hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hξ_pos hx.1)
          obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope
            (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
            (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) hξ_lt1 hcont hderiv
          have hη_nonpos : evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) η ≤ 0 := by
            by_cases hη_c : η ≤ (cBox.hiN : ℝ) / (cBox.hiD : ℝ)
            · have hη_mem : cBox.mem η := ⟨le_trans hξ_mem.1 hη.1.le, hη_c⟩
              have hu2_lt := (evalU''Bounds_sound B rBox cBox u2Lo u2Hi hp1.2
                hband hρ_mem hρ_abs hη_mem (lt_trans hξ_pos hη.1).le).2
              exact le_trans hu2_lt.le (by exact_mod_cast hu2Hi_le0)
            · have hcHi_lt1 : (cBox.hiN : ℚ) / (cBox.hiD : ℚ) < 1 := by
                have hη_lt1 : η < 1 := hη.2
                have hcHi_r : ((cBox.hiN : ℝ) / (cBox.hiD : ℝ)) < 1 := by linarith only [hη_c, hη_lt1]
                exact_mod_cast hcHi_r
              have htail_ok := hp2.2
              simp only [hcHi_lt1, ↓reduceIte] at htail_ok
              have hη_tail : ({ loN := cBox.hiN, loD := cBox.hiD, hiN := 1, hiD := 1 } : RatInterval).mem η :=
                ⟨le_of_not_ge hη_c, by simpa using hη.2.le⟩
              exact evalU''Nonpos_sound B rBox _ htail_ok hband hρ_mem hρ_abs hη_tail
                (lt_trans hξ_pos hη.1).le
          have hdiff_nonpos : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) 1 -
              evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ ≤ 0 := by
            have h1mξ : 0 < 1 - ξ := sub_pos.mpr hξ_lt1
            have heq : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) 1 -
                evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ =
                evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) η * (1 - ξ) := by
              rw [hslope, div_mul_cancel₀ _ h1mξ.ne']
            rw [heq]
            exact mul_nonpos_of_nonpos_of_nonneg hη_nonpos h1mξ.le
          linarith only [hdiff_nonpos]
      exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left (le_trans hu1_1.le hu1_le) hα_nn)
    · have hα_q_neg : dv₁.e1A < 0 := by exact_mod_cast hα_neg
      have hu1_ok := hp4.2
      simp only [hα_q_neg, ↓reduceIte] at hu1_ok
      have hu1_ub := (evalU'Bounds_sound B rBox cBox (-1000000) u1Hi hu1_ok
        hband hρ_mem hρ_abs hξ_mem hξ_nn).2
      exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hu1_ub.le hα_neg.le)
  have hmargin := diagQuadCornerCollar_margin B rBox cBox dv₀ dv₁ dv₂ u2Lo u2Hi u1Lo u1Hi strict
    (B.thetaBall rBox) (bEvalUT2 B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall))
    hd1.1 hd1.2 hd2.2 hp1.2 hu2Hi_le0 hp5.2 hband hρ_mem hρ_abs hTh ht2
    (hm_sub.symm ▸ hc₀_mem) (hm_add.symm ▸ hc₁_mem) hc₀_pos hc₁_le1 hcBox_dens hd0 hu1_point
  rw [hm_sub, hm_add] at hmargin
  refine bellmanDualCert_of_dualVec7R (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d)
    he0A_nn he0B_nn he1A_nn he1B_nn hfeas_tree ?_
  exact hmargin

end DiagQuadCollar

/-! ### (E3) Symmetric MVT `(m - d, m + d)` Diagonal Collar (`diagQuadCollarSymm_ok`) -/

section DiagQuadCollarSymm

noncomputable def evalU4 (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (c : ℝ) : ℝ :=
  let pwIdx := powers.zip theta
  let chIdx := ((List.range mMax).map (· + 1)).zip (theta.drop powers.length)
  (pwIdx.map (fun p => p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * ((p.1 : ℝ) - 2) * ((p.1 : ℝ) - 3) * c ^ ((p.1 : ℝ) - 4)))).sum +
    (chIdx.map (fun p => p.2 * (-48 * chebTpp p.1 (1 - 2 * c) -
      32 * (1 - 2 * c) * chebTp3 p.1 (1 - 2 * c) +
      16 * (c * (1 - c)) * chebTp4 p.1 (1 - 2 * c)))).sum

lemma hasDerivAt_evalU3 (powers : List ℚ) (mMax : ℕ) (theta : List ℝ)
    {c : ℝ} (hc : 0 < c) :
    HasDerivAt (evalU3 powers mMax theta) (evalU4 powers mMax theta c) c := by
  have hfun : evalU3 powers mMax theta = fun y =>
      (((powers.zip theta).map (fun p =>
        p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * ((p.1 : ℝ) - 2) * y ^ ((p.1 : ℝ) - 3)))).sum +
       ((((List.range mMax).map (· + 1)).zip (theta.drop powers.length)).map
         (fun p => p.2 * (12 * chebTp p.1 (1 - 2 * y) +
           12 * (1 - 2 * y) * chebTpp p.1 (1 - 2 * y) -
           8 * (y * (1 - y)) * chebTp3 p.1 (1 - 2 * y)))).sum) := by
    ext y; unfold evalU3; ring
  rw [hfun]
  have hpw := hasDerivAt_list_sum' (powers.zip theta)
    (fun p y => p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * ((p.1 : ℝ) - 2) * y ^ ((p.1 : ℝ) - 3)))
    (fun p y => p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * ((p.1 : ℝ) - 2) * ((p.1 : ℝ) - 3) * y ^ ((p.1 : ℝ) - 4)))
    c fun p _ => by
      have hr : HasDerivAt (fun y : ℝ => y ^ ((p.1 : ℝ) - 3))
          (((p.1 : ℝ) - 3) * c ^ (((p.1 : ℝ) - 3) - 1)) c :=
        Real.hasDerivAt_rpow_const (Or.inl hc.ne')
      have hs := (hr.const_mul ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * ((p.1 : ℝ) - 2))).const_mul p.2
      exact hs.congr_deriv (by
        have hexp : ((p.1 : ℝ) - 3) - 1 = (p.1 : ℝ) - 4 := by ring
        rw [hexp]; ring)
  have h12 : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) c :=
    ((hasDerivAt_const c (1 : ℝ)).fun_sub ((hasDerivAt_id' c).const_mul 2)).congr_deriv (by ring)
  have h12y : HasDerivAt (fun y : ℝ => 12 * (1 - 2 * y)) (-24) c :=
    (h12.const_mul 12).congr_deriv (by ring)
  have hphi8 : HasDerivAt (fun y : ℝ => 8 * (y * (1 - y))) (8 * (1 - 2 * c)) c := by
    have h := ((hasDerivAt_id' c).fun_mul ((hasDerivAt_const c (1 : ℝ)).fun_sub (hasDerivAt_id' c))).const_mul 8
    exact h.congr_deriv (by ring)
  have hch := hasDerivAt_list_sum' (((List.range mMax).map (· + 1)).zip (theta.drop powers.length))
    (fun p y => p.2 * (12 * chebTp p.1 (1 - 2 * y) + 12 * (1 - 2 * y) * chebTpp p.1 (1 - 2 * y) -
      8 * (y * (1 - y)) * chebTp3 p.1 (1 - 2 * y)))
    (fun p y => p.2 * (-48 * chebTpp p.1 (1 - 2 * y) - 32 * (1 - 2 * y) * chebTp3 p.1 (1 - 2 * y) +
      16 * (y * (1 - y)) * chebTp4 p.1 (1 - 2 * y))) c fun p _ => by
      have hd0 := (hasDerivAt_chebTp_comp' p.1 c).const_mul 12
      have hd1 := h12y.fun_mul (hasDerivAt_chebTpp_comp p.1 c)
      have hd2 := hphi8.fun_mul (hasDerivAt_chebTp3_comp p.1 c)
      have hall := ((hd0.fun_add hd1).fun_sub hd2).const_mul p.2
      exact hall.congr_deriv (by ring)
  exact (hpw.fun_add hch).congr_deriv (by unfold evalU4; ring)

def bEvalU4OfT2 (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48) (bc : Ball48) : Ball48 :=
  let bc1m := bSub b1 bc
  let bcc := bMul bc bc1m
  let b1m2c := bSub b1 (bMul b2 bc)
  let b2x := bMul b2 b1m2c
  let pwSum := bListSum ((powers.zip bTh).map fun pt =>
    let bq := bOfDyadic pt.1
    bMul pt.2 (bMul (bMul (bMul bq (bSub bq b1)) (bMul (bSub bq b2) (bSub bq (bOfRatQ 3))))
      (bPowDyadicDiff bc pt.1 (4, 0))))
  let chTh := (bTh.drop powers.length).take mMax
  let chSum := bChebDeriv34Sum b2x b0 (bNeg (bOfRatQ 48))
    (bNeg (bMul (bOfRatQ 32) b1m2c)) (bMul (bOfRatQ 16) bcc) chTh b1 b1m2c b0 b1 b0 b0 b0 b0 b0 b0 b0
  bAdd pwSum chSum

lemma bEvalU4OfT2_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bEvalU4OfT2 powers mMax bTh bc).ok = true) :
    (bEvalU4OfT2 powers mMax bTh bc).contains
      (evalU4 (powers.map dyadicToRat) mMax rTh c) := by
  unfold bEvalU4OfT2 at hok ⊢
  dsimp only at hok ⊢
  have ha := bAdd_ok_imp hok
  have hpw_fa : List.Forall₂ Ball48.contains
      ((powers.zip bTh).map fun pt =>
        let bq := bOfDyadic pt.1
        bMul pt.2 (bMul (bMul (bMul bq (bSub bq b1)) (bMul (bSub bq b2) (bSub bq (bOfRatQ 3))))
          (bPowDyadicDiff bc pt.1 (4, 0))))
      ((powers.zip rTh).map fun pt =>
        pt.2 * ((dyadicToRat pt.1 : ℝ) * ((dyadicToRat pt.1 : ℝ) - 1) *
          ((dyadicToRat pt.1 : ℝ) - 2) * ((dyadicToRat pt.1 : ℝ) - 3) * c ^ ((dyadicToRat pt.1 : ℝ) - 4))) := by
    have hall := bListSum_ok_forall' _ ha.1
    clear ha hok
    induction powers generalizing bTh rTh with
    | nil => simp
    | cons p ps ih =>
      match bTh, rTh, hTh with
      | [], [], _ => simp
      | b :: bs, r :: rs, List.Forall₂.cons hbr hrs =>
        simp only [List.zip_cons_cons, List.map_cons, List.forall₂_cons]
        refine ⟨?_, ih hrs (fun x hx => hall x (by simp [hx]))⟩
        have hpok : (bMul b (bMul (bMul (bMul (bOfDyadic p) (bSub (bOfDyadic p) b1))
            (bMul (bSub (bOfDyadic p) b2) (bSub (bOfDyadic p) (bOfRatQ 3))))
            (bPowDyadicDiff bc p (4, 0)))).ok = true := hall _ (by simp)
        have hm := bMul_ok_imp hpok
        have hm1 := bMul_ok_imp hm.2
        have hm2 := bMul_ok_imp hm1.1
        have hm2a := bMul_ok_imp hm2.1
        have hm2b := bMul_ok_imp hm2.2
        have hs1 := bSub_ok_imp hm2a.2
        have hs2 := bSub_ok_imp hm2b.1
        have hs3 := bSub_ok_imp hm2b.2
        have hq := bOfDyadic_sound p hm2a.1
        have hq1 := bSub_sound (bOfDyadic_sound p hs1.1) b1_sound hm2a.2
        have hq2 := bSub_sound (bOfDyadic_sound p hs2.1) b2_sound hm2b.1
        have h3 : (bOfRatQ 3).contains (3 : ℝ) := by simpa using bOfRatQ_sound hs3.2
        have hq3 := bSub_sound (bOfDyadic_sound p hs3.1) h3 hm2b.2
        have hp := bPowDyadicDiff_sound p (4, 0) hc hc_nn hm1.2
        have hres := bMul_sound hbr
          (bMul_sound (bMul_sound (bMul_sound hq hq1 hm2.1) (bMul_sound hq2 hq3 hm2.2) hm1.1) hp hm.2)
          hpok
        have hdy4 : dyadicToReal (4, 0) = (4 : ℝ) := by unfold dyadicToReal; norm_num
        simpa [dyadicToRat_cast, hdy4, mul_assoc] using hres
  have hpw := bListSum_sound hpw_fa ha.1
  have hch_fa : List.Forall₂ Ball48.contains
      ((bTh.drop powers.length).take mMax) ((rTh.drop powers.length).take mMax) :=
    forall₂_take' mMax (forall₂_drop' powers.length hTh)
  have h1m2c : (bSub b1 (bMul b2 bc)).ok = true →
      (bSub b1 (bMul b2 bc)).contains (1 - 2 * c) := fun hx =>
    bSub_sound b1_sound (bMul_sound b2_sound hc (bSub_ok_imp hx).2) hx
  have hb2x : (bMul b2 (bSub b1 (bMul b2 bc))).ok = true →
      (bMul b2 (bSub b1 (bMul b2 bc))).contains (2 * (1 - 2 * c)) := fun hx =>
    bMul_sound b2_sound (h1m2c (bMul_ok_imp hx).2) hx
  have hbc2 : (bNeg (bOfRatQ 48)).ok = true → (bNeg (bOfRatQ 48)).contains (-48 : ℝ) := fun hx => by
    have h48 : (bOfRatQ 48).contains (48 : ℝ) := by simpa using bOfRatQ_sound (bNeg_ok_imp hx)
    exact bNeg_sound h48 hx
  have hbc3 : (bNeg (bMul (bOfRatQ 32) (bSub b1 (bMul b2 bc)))).ok = true →
      (bNeg (bMul (bOfRatQ 32) (bSub b1 (bMul b2 bc)))).contains (-(32 * (1 - 2 * c))) := fun hx => by
    have hn := bNeg_ok_imp hx
    have hm := bMul_ok_imp hn
    have h32 : (bOfRatQ 32).contains (32 : ℝ) := by simpa using bOfRatQ_sound hm.1
    exact bNeg_sound (bMul_sound h32 (h1m2c hm.2) hn) hx
  have hbc4 : (bMul (bOfRatQ 16) (bMul bc (bSub b1 bc))).ok = true →
      (bMul (bOfRatQ 16) (bMul bc (bSub b1 bc))).contains (16 * (c * (1 - c))) := fun hx => by
    have hm := bMul_ok_imp hx
    have h16 : (bOfRatQ 16).contains (16 : ℝ) := by simpa using bOfRatQ_sound hm.1
    exact bMul_sound h16 (bMul_sound hc (bSub_sound b1_sound hc (bMul_ok_imp hm.2).2) hm.2) hx
  have hch := bChebDeriv34Sum_sound hb2x (fun _ => b0_sound) hbc2 hbc3 hbc4
    ((bTh.drop powers.length).take mMax) ((rTh.drop powers.length).take mMax) hch_fa 0
    b1 (bSub b1 (bMul b2 bc)) b0 b1 b0 b0 b0 b0 b0 b0 b0 0
    (fun _ => by simpa [chebT] using b1_sound)
    (fun hx => by simpa [chebT] using h1m2c hx)
    (fun _ => by simpa [chebTp] using b0_sound)
    (fun _ => by simpa [chebTp] using b1_sound)
    (fun _ => by simpa [chebTpp] using b0_sound)
    (fun _ => by simpa [chebTpp] using b0_sound)
    (fun _ => by simpa [chebTp3] using b0_sound)
    (fun _ => by simpa [chebTp3] using b0_sound)
    (fun _ => by simpa [chebTp4] using b0_sound)
    (fun _ => by simpa [chebTp4] using b0_sound)
    b0_sound ha.2
  have hch_eq :
      0 + (((List.range ((bTh.drop powers.length).take mMax).length).map (· + 1)).zip
        ((rTh.drop powers.length).take mMax) |>.map
        (fun p => p.2 * (0 * chebTp p.1 (1 - 2 * c) +
          (-48 : ℝ) * chebTpp p.1 (1 - 2 * c) +
          -(32 * (1 - 2 * c)) * chebTp3 p.1 (1 - 2 * c) +
          (16 * (c * (1 - c))) * chebTp4 p.1 (1 - 2 * c)))).sum =
      ((((List.range mMax).map (· + 1)).zip (rTh.drop (powers.map dyadicToRat).length)).map
        (fun p => p.2 * (-48 * chebTpp p.1 (1 - 2 * c) -
          32 * (1 - 2 * c) * chebTp3 p.1 (1 - 2 * c) +
          16 * (c * (1 - c)) * chebTp4 p.1 (1 - 2 * c)))).sum := by
    rw [hch_fa.length_eq, List.length_map, ← zip_range_shift_take' mMax 1]
    simp only [zero_add, zero_mul]
    congr 1; apply List.map_congr_left; intro p _; ring
  rw [hch_eq] at hch
  have hpw_eq :
      ((powers.zip rTh).map fun pt =>
        pt.2 * ((dyadicToRat pt.1 : ℝ) * ((dyadicToRat pt.1 : ℝ) - 1) *
          ((dyadicToRat pt.1 : ℝ) - 2) * ((dyadicToRat pt.1 : ℝ) - 3) * c ^ ((dyadicToRat pt.1 : ℝ) - 4))).sum =
      (((powers.map dyadicToRat).zip rTh).map fun p =>
        p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * ((p.1 : ℝ) - 2) * ((p.1 : ℝ) - 3) * c ^ ((p.1 : ℝ) - 4))).sum := by
    congr 1
    clear hpw_fa hpw hch_fa hch hch_eq ha hok hTh hc
    induction powers generalizing rTh with
    | nil => simp
    | cons p ps ih =>
      cases rTh with
      | nil => simp
      | cons r rs => simp [ih (rTh := rs)]
  rw [hpw_eq] at hpw
  exact bAdd_sound hpw hch hok

private lemma symm_diff1_eq_linear_plus_deriv3 {f f' f'' f''' : ℝ → ℝ} {m d : ℝ}
    (hd_pos : 0 < d)
    (hcont_f : ContinuousOn f (Set.Icc (m - d) (m + d)))
    (hderiv_f : ∀ x ∈ Set.Ioo (m - d) (m + d), HasDerivAt f (f' x) x)
    (hcont_f' : ContinuousOn f' (Set.Icc (m - d) (m + d)))
    (hderiv_f' : ∀ x ∈ Set.Ioo (m - d) (m + d), HasDerivAt f' (f'' x) x)
    (hcont_f'' : ContinuousOn f'' (Set.Icc (m - d) (m + d)))
    (hderiv_f'' : ∀ x ∈ Set.Ioo (m - d) (m + d), HasDerivAt f'' (f''' x) x) :
    ∃ ξ ∈ Set.Ioo (m - d) (m + d),
      f (m + d) - f (m - d) - 2 * d * f' m = (d ^ 3 / 3) * f''' ξ := by
  set g : ℝ → ℝ := fun t => f (m + t) - f (m - t) - 2 * t * f' m
  set g' : ℝ → ℝ := fun t => f' (m + t) + f' (m - t) - 2 * f' m
  set h : ℝ → ℝ := fun t => t ^ 3 / 3
  set h' : ℝ → ℝ := fun t => t ^ 2
  have hcont_g : ContinuousOn g (Set.Icc 0 d) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) (ContinuousOn.mul (continuous_const.mul continuous_id).continuousOn continuousOn_const)
    · exact hcont_f.comp (continuous_const.add continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.1, hd_pos], by linarith [ht.2]⟩)
    · exact hcont_f.comp (continuous_const.sub continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1, hd_pos]⟩)
  have hderiv_g : ∀ t ∈ Set.Ioo 0 d, HasDerivAt g (g' t) t := fun t ht => by
    have hmt_in : m - t ∈ Set.Ioo (m - d) (m + d) := ⟨by linarith [ht.2], by linarith [ht.1, hd_pos]⟩
    have hpt_in : m + t ∈ Set.Ioo (m - d) (m + d) := ⟨by linarith [ht.1, hd_pos], by linarith [ht.2]⟩
    have hd1 := (hderiv_f (m + t) hpt_in).comp t ((hasDerivAt_const t m).fun_add (hasDerivAt_id' t))
    have hd2 := (hderiv_f (m - t) hmt_in).comp t ((hasDerivAt_const t m).fun_sub (hasDerivAt_id' t))
    have hd3 : HasDerivAt (fun s => 2 * s * f' m) (2 * f' m) t := by
      simpa using ((hasDerivAt_id' t).const_mul 2).mul_const (f' m)
    exact ((hd1.fun_sub hd2).fun_sub hd3).congr_deriv (by dsimp [g']; ring)
  have hcont_h : ContinuousOn h (Set.Icc 0 d) := ((continuous_pow 3).div_const 3).continuousOn
  have hderiv_h : ∀ t ∈ Set.Ioo 0 d, HasDerivAt h (h' t) t := fun t _ => by
    simpa [h, h'] using ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
  obtain ⟨τ, hτ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' hd_pos hcont_g hderiv_g h h' hcont_h hderiv_h
  have hsub : Set.Icc (m - τ) (m + τ) ⊆ Set.Icc (m - d) (m + d) := fun x hx =>
    ⟨by linarith [hx.1, hτ.2], by linarith [hx.2, hτ.2]⟩
  have hsub_oo : ∀ x ∈ Set.Ioo (m - τ) (m + τ), x ∈ Set.Ioo (m - d) (m + d) := fun x hx =>
    ⟨by linarith [hx.1, hτ.2], by linarith [hx.2, hτ.2]⟩
  obtain ⟨ξ, hξ, h2⟩ := symm_diff2_eq_deriv2 hτ.1 (hcont_f'.mono hsub)
    (fun x hx => hderiv_f' x (hsub_oo x hx)) (hcont_f''.mono hsub)
    (fun x hx => hderiv_f'' x (hsub_oo x hx))
  have hξ_in : ξ ∈ Set.Ioo (m - d) (m + d) := hsub_oo ξ hξ
  have hτ2_ne : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.1.ne'
  have hr : (d ^ 3 / 3) * (τ ^ 2 * f''' ξ) = (f (m + d) - f (m - d) - 2 * d * f' m) * τ ^ 2 := by
    dsimp [g, g', h, h'] at hratio
    rw [show f (m + 0) - f (m - 0) - 2 * 0 * f' m = 0 by ring,
      show (0 : ℝ) ^ 3 / 3 = 0 by ring, sub_zero, sub_zero] at hratio
    have hg_eq : f' (m + τ) + f' (m - τ) - 2 * f' m = τ ^ 2 * f''' ξ := by linarith only [h2]
    rw [hg_eq] at hratio
    exact hratio
  have hdiv : (d ^ 3 / 3) * f''' ξ = f (m + d) - f (m - d) - 2 * d * f' m :=
    mul_right_cancel₀ hτ2_ne (by linarith only [hr])
  exact ⟨ξ, hξ_in, hdiv.symm⟩

private lemma symm_diff2_eq_quad_plus_deriv4 {f f' f'' f''' f'''' : ℝ → ℝ} {m d : ℝ}
    (hd_pos : 0 < d)
    (hcont_f : ContinuousOn f (Set.Icc (m - d) (m + d)))
    (hderiv_f : ∀ x ∈ Set.Ioo (m - d) (m + d), HasDerivAt f (f' x) x)
    (hcont_f' : ContinuousOn f' (Set.Icc (m - d) (m + d)))
    (hderiv_f' : ∀ x ∈ Set.Ioo (m - d) (m + d), HasDerivAt f' (f'' x) x)
    (hcont_f'' : ContinuousOn f'' (Set.Icc (m - d) (m + d)))
    (hderiv_f'' : ∀ x ∈ Set.Ioo (m - d) (m + d), HasDerivAt f'' (f''' x) x)
    (hcont_f''' : ContinuousOn f''' (Set.Icc (m - d) (m + d)))
    (hderiv_f''' : ∀ x ∈ Set.Ioo (m - d) (m + d), HasDerivAt f''' (f'''' x) x) :
    ∃ ξ ∈ Set.Ioo (m - d) (m + d),
      (f (m - d) + f (m + d)) / 2 - f m - (d ^ 2 / 2) * f'' m = (d ^ 4 / 24) * f'''' ξ := by
  set g : ℝ → ℝ := fun t => (f (m - t) + f (m + t)) / 2 - f m - (t ^ 2 / 2) * f'' m
  set g' : ℝ → ℝ := fun t => (f' (m + t) - f' (m - t) - 2 * t * f'' m) / 2
  set h : ℝ → ℝ := fun t => t ^ 4 / 24
  set h' : ℝ → ℝ := fun t => t ^ 3 / 6
  have hcont_g : ContinuousOn g (Set.Icc 0 d) := by
    refine ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.div_const (ContinuousOn.add ?_ ?_) 2) continuousOn_const)
      (ContinuousOn.mul ((continuous_pow 2).div_const 2).continuousOn continuousOn_const)
    · exact hcont_f.comp (continuous_const.sub continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1, hd_pos]⟩)
    · exact hcont_f.comp (continuous_const.add continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.1, hd_pos], by linarith [ht.2]⟩)
  have hderiv_g : ∀ t ∈ Set.Ioo 0 d, HasDerivAt g (g' t) t := fun t ht => by
    have hmt_in : m - t ∈ Set.Ioo (m - d) (m + d) := ⟨by linarith [ht.2], by linarith [ht.1, hd_pos]⟩
    have hpt_in : m + t ∈ Set.Ioo (m - d) (m + d) := ⟨by linarith [ht.1, hd_pos], by linarith [ht.2]⟩
    have hd1 := (hderiv_f (m - t) hmt_in).comp t ((hasDerivAt_const t m).fun_sub (hasDerivAt_id' t))
    have hd2 := (hderiv_f (m + t) hpt_in).comp t ((hasDerivAt_const t m).fun_add (hasDerivAt_id' t))
    have hd3 : HasDerivAt (fun s => (s ^ 2 / 2) * f'' m) (t * f'' m) t := by
      simpa using (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)).mul_const (f'' m)
    exact ((((hd1.fun_add hd2).div_const 2).fun_sub (hasDerivAt_const t (f m))).fun_sub hd3).congr_deriv
      (by dsimp [g']; ring)
  have hcont_h : ContinuousOn h (Set.Icc 0 d) := ((continuous_pow 4).div_const 24).continuousOn
  have hderiv_h : ∀ t ∈ Set.Ioo 0 d, HasDerivAt h (h' t) t := fun t _ => by
    simpa [h, h'] using ((hasDerivAt_pow 4 t).div_const 24).congr_deriv (by ring)
  obtain ⟨τ, hτ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' hd_pos hcont_g hderiv_g h h' hcont_h hderiv_h
  have hsub : Set.Icc (m - τ) (m + τ) ⊆ Set.Icc (m - d) (m + d) := fun x hx =>
    ⟨by linarith [hx.1, hτ.2], by linarith [hx.2, hτ.2]⟩
  have hsub_oo : ∀ x ∈ Set.Ioo (m - τ) (m + τ), x ∈ Set.Ioo (m - d) (m + d) := fun x hx =>
    ⟨by linarith [hx.1, hτ.2], by linarith [hx.2, hτ.2]⟩
  obtain ⟨ξ, hξ, h3⟩ := symm_diff1_eq_linear_plus_deriv3 hτ.1 (hcont_f'.mono hsub)
    (fun x hx => hderiv_f' x (hsub_oo x hx)) (hcont_f''.mono hsub)
    (fun x hx => hderiv_f'' x (hsub_oo x hx)) (hcont_f'''.mono hsub)
    (fun x hx => hderiv_f''' x (hsub_oo x hx))
  have hξ_in : ξ ∈ Set.Ioo (m - d) (m + d) := hsub_oo ξ hξ
  have hτ3_ne : τ ^ 3 / 6 ≠ 0 := div_ne_zero (pow_ne_zero 3 hτ.1.ne') (by norm_num)
  have hr : (d ^ 4 / 24) * f'''' ξ * (τ ^ 3 / 6) = g d * (τ ^ 3 / 6) := by
    dsimp [g, g', h, h'] at hratio ⊢
    rw [show (f (m - 0) + f (m + 0)) / 2 - f m - (0 : ℝ) ^ 2 / 2 * f'' m = 0 by ring,
      show (0 : ℝ) ^ 4 / 24 = 0 by ring, sub_zero, sub_zero, h3] at hratio
    linarith only [hratio]
  exact ⟨ξ, hξ_in, (mul_right_cancel₀ hτ3_ne hr).symm⟩

lemma evalUBasis_symm_diff1_eq_deriv3
    (B : MidRhoBasis) {ρ m d : ℝ} (hpos : 0 < m - d) (hd0 : 0 < d) :
    ∃ ξ ∈ Set.Ioo (m - d) (m + d),
      evalUBasis B ρ (m + d) - evalUBasis B ρ (m - d) -
          2 * d * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m =
        (d ^ 3 / 3) * evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ := by
  have hcont_U : ContinuousOn (evalUBasis B ρ) (Set.Icc (m - d) (m + d)) := fun x hx =>
    (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
      (lt_of_lt_of_le hpos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U : ∀ x ∈ Set.Ioo (m - d) (m + d),
      HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x) x := fun x hx =>
    hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hpos hx.1)
  have hcont_U' : ContinuousOn (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) (Set.Icc (m - d) (m + d)) :=
    fun x hx => (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
      (lt_of_lt_of_le hpos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U' : ∀ x ∈ Set.Ioo (m - d) (m + d),
      HasDerivAt (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
        (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x) x := fun x hx =>
    hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hpos hx.1)
  have hcont_U'' : ContinuousOn (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) (Set.Icc (m - d) (m + d)) :=
    fun x hx => (hasDerivAt_evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
      (lt_of_lt_of_le hpos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U'' : ∀ x ∈ Set.Ioo (m - d) (m + d),
      HasDerivAt (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
        (evalU3 B.powersQ B.mMax (B.thetaAt ρ) x) x := fun x hx =>
    hasDerivAt_evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hpos hx.1)
  exact symm_diff1_eq_linear_plus_deriv3 hd0 hcont_U hderiv_U hcont_U' hderiv_U' hcont_U'' hderiv_U''

lemma evalUBasis_symm_diff2_eq_deriv4
    (B : MidRhoBasis) {ρ m d : ℝ} (hpos : 0 < m - d) (hd0 : 0 < d) :
    ∃ ξ ∈ Set.Ioo (m - d) (m + d),
      (evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d)) / 2 - evalUBasis B ρ m -
          (d ^ 2 / 2) * evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m =
        (d ^ 4 / 24) * evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ := by
  have hcont_U : ContinuousOn (evalUBasis B ρ) (Set.Icc (m - d) (m + d)) := fun x hx =>
    (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
      (lt_of_lt_of_le hpos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U : ∀ x ∈ Set.Ioo (m - d) (m + d),
      HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x) x := fun x hx =>
    hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hpos hx.1)
  have hcont_U' : ContinuousOn (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) (Set.Icc (m - d) (m + d)) :=
    fun x hx => (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
      (lt_of_lt_of_le hpos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U' : ∀ x ∈ Set.Ioo (m - d) (m + d),
      HasDerivAt (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
        (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x) x := fun x hx =>
    hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hpos hx.1)
  have hcont_U'' : ContinuousOn (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) (Set.Icc (m - d) (m + d)) :=
    fun x hx => (hasDerivAt_evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
      (lt_of_lt_of_le hpos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U'' : ∀ x ∈ Set.Ioo (m - d) (m + d),
      HasDerivAt (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
        (evalU3 B.powersQ B.mMax (B.thetaAt ρ) x) x := fun x hx =>
    hasDerivAt_evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hpos hx.1)
  have hcont_U3 : ContinuousOn (evalU3 B.powersQ B.mMax (B.thetaAt ρ)) (Set.Icc (m - d) (m + d)) :=
    fun x hx => (hasDerivAt_evalU3 B.powersQ B.mMax (B.thetaAt ρ)
      (lt_of_lt_of_le hpos hx.1)).continuousAt.continuousWithinAt
  have hderiv_U3 : ∀ x ∈ Set.Ioo (m - d) (m + d),
      HasDerivAt (evalU3 B.powersQ B.mMax (B.thetaAt ρ))
        (evalU4 B.powersQ B.mMax (B.thetaAt ρ) x) x := fun x hx =>
    hasDerivAt_evalU3 B.powersQ B.mMax (B.thetaAt ρ) (lt_trans hpos hx.1)
  exact symm_diff2_eq_quad_plus_deriv4 hd0 hcont_U hderiv_U hcont_U' hderiv_U'
    hcont_U'' hderiv_U'' hcont_U3 hderiv_U3

def bMinZero (b : Ball48) : Ball48 :=
  bNeg (bMaxZero (bNeg b))

lemma bMinZero_ok_imp {b : Ball48} (h : (bMinZero b).ok = true) : b.ok = true :=
  bNeg_ok_imp (bMaxZero_ok_imp (bNeg_ok_imp h))

lemma bMinZero_sound {b : Ball48} {x : ℝ}
    (hx : b.contains x) (hok : (bMinZero b).ok = true) :
    (bMinZero b).contains (min 0 x) := by
  unfold bMinZero at hok ⊢
  have hneg := bNeg_sound hx (bMaxZero_ok_imp (bNeg_ok_imp hok))
  have hmax := bMaxZero_sound hneg (bNeg_ok_imp hok)
  have hres := bNeg_sound hmax hok
  have heq : min 0 x = -max 0 (-x) := by
    rcases le_or_gt 0 x with h | h
    · rw [min_eq_left h, max_eq_left (by linarith), neg_zero]
    · rw [min_eq_right h.le, max_eq_right (by linarith), neg_neg]
  rwa [heq]

private def bHullList : List Ball48 → Ball48
  | [] => b0
  | b :: bs => bs.foldl bHull b

private lemma bHull_foldl_ok_imp_acc : ∀ (l : List Ball48) (z : Ball48),
    (l.foldl bHull z).ok = true → z.ok = true
  | [], _, h => h
  | hd :: tl, z, h => (bHull_ok_imp (bHull_foldl_ok_imp_acc tl (bHull z hd) h)).1

private lemma bHull_foldl_contains_acc : ∀ (l : List Ball48) (z : Ball48) {x : ℝ},
    z.contains x → (l.foldl bHull z).ok = true → (l.foldl bHull z).contains x
  | [], _, _, hz, _ => hz
  | hd :: tl, z, _, hz, hok =>
    bHull_foldl_contains_acc tl (bHull z hd)
      (bHull_sound_left hz (bHull_foldl_ok_imp_acc tl (bHull z hd) hok)) hok

private lemma bHull_foldl_contains_mem : ∀ (l : List Ball48) (z b : Ball48) {x : ℝ},
    b ∈ l → b.contains x → (l.foldl bHull z).ok = true → (l.foldl bHull z).contains x
  | hd :: tl, z, b, _, hmem, hb, hok => by
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact bHull_foldl_contains_acc tl (bHull z b)
        (bHull_sound_right hb (bHull_foldl_ok_imp_acc tl (bHull z b) hok)) hok
    · exact bHull_foldl_contains_mem tl (bHull z hd) b htl hb hok

private lemma bHullList_contains_of_mem {bs : List Ball48} {b : Ball48} {x : ℝ}
    (hmem : b ∈ bs) (hb : b.contains x) (hok : (bHullList bs).ok = true) :
    (bHullList bs).contains x := by
  cases bs with
  | nil => cases hmem
  | cons hd tl =>
    unfold bHullList at hok ⊢
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact bHull_foldl_contains_acc tl b hb hok
    · exact bHull_foldl_contains_mem tl hd b htl hb hok

private def ptRatInterval (q : ℚ) : RatInterval :=
  { loN := q.num, loD := q.den, hiN := q.num, hiD := q.den }

private lemma ptRatInterval_mem (q : ℚ) : (ptRatInterval q).mem (q : ℝ) := by
  unfold ptRatInterval RatInterval.mem
  dsimp only
  rw [← Rat.cast_def]
  exact ⟨le_rfl, le_rfl⟩

private lemma ptRatInterval_den_ne_zero (q : ℚ) :
    (ptRatInterval q).loD ≠ 0 ∧ (ptRatInterval q).hiD ≠ 0 :=
  ⟨Rat.den_nz _, Rat.den_nz _⟩

private noncomputable def symmF (B : MidRhoBasis) (ρ : ℝ) (dv₁ dv₂ : DualVec7) (m : ℝ) : ℝ :=
  let U := evalUBasis B ρ
  let U' := evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
  let U'' := evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
  U'' m / 2 + 2 * (dv₁.e1A : ℝ) * U' m +
    (2 * ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) + (dv₂.b : ℝ)) + 2 * (dv₂.a1 : ℝ) * m +
    2 * (dv₂.e1A : ℝ) * (U m - m) + 2 * (dv₂.e1B : ℝ) * (U (1 - m) - (1 - m))

private noncomputable def symmFp (B : MidRhoBasis) (ρ : ℝ) (dv₁ dv₂ : DualVec7) (m : ℝ) : ℝ :=
  let U' := evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
  let U'' := evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
  let U''' := evalU3 B.powersQ B.mMax (B.thetaAt ρ)
  U''' m / 2 + 2 * (dv₁.e1A : ℝ) * U'' m + 2 * (dv₂.a1 : ℝ) +
    (2 * (dv₂.e1A : ℝ) * (U' m - 1) - 2 * (dv₂.e1B : ℝ) * (U' (1 - m) - 1))

private lemma hasDerivAt_symmF (B : MidRhoBasis) (ρ : ℝ) (dv₁ dv₂ : DualVec7)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    HasDerivAt (symmF B ρ dv₁ dv₂) (symmFp B ρ dv₁ dv₂ m) m := by
  have h1m0 : 0 < 1 - m := by linarith
  have hdU := hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hm0
  have hdU' := hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hm0
  have hdU'' := hasDerivAt_evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hm0
  have hdU_comp : HasDerivAt (fun y => evalUBasis B ρ (1 - y))
      (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - m) * (-1)) m :=
    (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) h1m0).comp m
      (((hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id' m)).congr_deriv (by ring))
  have ht1 := hdU''.div_const 2
  have ht2 := hdU'.const_mul (2 * (dv₁.e1A : ℝ))
  have ht3 := (hasDerivAt_const m (2 * ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) + (dv₂.b : ℝ))).fun_add
    ((hasDerivAt_id' m).const_mul (2 * (dv₂.a1 : ℝ)))
  have ht4 := (hdU.fun_sub (hasDerivAt_id' m)).const_mul (2 * (dv₂.e1A : ℝ))
  have ht5 := (hdU_comp.fun_sub ((hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id' m))).const_mul
    (2 * (dv₂.e1B : ℝ))
  have hall := ((ht1.fun_add ht2).fun_add ht3).fun_add (ht4.fun_add ht5)
  have hfun :
      (fun i =>
        evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) i / 2 +
          2 * (dv₁.e1A : ℝ) * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) i +
          (2 * ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) + (dv₂.b : ℝ) + 2 * (dv₂.a1 : ℝ) * i) +
          (2 * (dv₂.e1A : ℝ) * (evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) i - i) +
            2 * (dv₂.e1B : ℝ) * (evalUBasis B ρ (1 - i) - (1 - i)))) =
      symmF B ρ dv₁ dv₂ := by
    funext i
    unfold symmF evalUBasis
    ring
  rw [← hfun]
  refine hall.congr_deriv ?_
  unfold symmFp
  ring

private def bSymmEvalF (B : MidRhoBasis) (bTh : List Ball48) (bt2 : Ball48)
    (dv₁ dv₂ : DualVec7) (mIv : RatInterval) : Ball48 :=
  let mComp := comp01Interval mIv
  let bm := bClamp01 mIv.toBall
  let bmComp := bClamp01 mComp.toBall
  let buM := bEvalUBoxOfT2 B.powers B.mMax bTh bt2 mIv
  let buCompM := bEvalUBoxOfT2 B.powers B.mMax bTh bt2 mComp
  let bUp := bEvalU'OfT2 B.powers B.mMax bTh bt2 bm
  let bUpp := bEvalU''OfT2 B.powers B.mMax bTh bt2 bm
  let tU2 := bDiv bUpp b2
  let tU1 := bMul (bMul b2 (bOfRatQ dv₁.e1A)) bUp
  let bConst := bOfRatQ (2 * (dv₁.a1 - dv₁.e1A) + dv₂.b)
  let tLin := bAdd bConst (bMul (bMul b2 (bOfRatQ dv₂.a1)) bm)
  let tEA := bMul (bMul b2 (bOfRatQ dv₂.e1A)) (bSub buM bm)
  let tEB := bMul (bMul b2 (bOfRatQ dv₂.e1B)) (bSub buCompM bmComp)
  bAdd (bAdd tU2 tU1) (bAdd tLin (bAdd tEA tEB))

private lemma bSymmEvalF_sound (B : MidRhoBasis) {bTh : List Ball48} {bt2 : Ball48}
    (dv₁ dv₂ : DualVec7) {mIv : RatInterval} {ρ m : ℝ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hm_mem : mIv.mem m) (hm_dens : mIv.loD ≠ 0 ∧ mIv.hiD ≠ 0)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hok : (bSymmEvalF B bTh bt2 dv₁ dv₂ mIv).ok = true) :
    (bSymmEvalF B bTh bt2 dv₁ dv₂ mIv).contains (symmF B ρ dv₁ dv₂ m) := by
  unfold bSymmEvalF at hok ⊢
  dsimp only at hok ⊢
  have ha := bAdd_ok_imp hok
  have haL := bAdd_ok_imp ha.1
  have haR := bAdd_ok_imp ha.2
  have haE := bAdd_ok_imp haR.2
  have hdU2 := bDiv_ok_imp haL.1
  have hmU1 := bMul_ok_imp haL.2
  have hm2al := bMul_ok_imp hmU1.1
  have haLin := bAdd_ok_imp haR.1
  have hmLin := bMul_ok_imp haLin.2
  have hm2a2 := bMul_ok_imp hmLin.1
  have hmEA := bMul_ok_imp haE.1
  have hm2eA := bMul_ok_imp hmEA.1
  have hsEA := bSub_ok_imp hmEA.2
  have hmEB := bMul_ok_imp haE.2
  have hm2eB := bMul_ok_imp hmEB.1
  have hsEB := bSub_ok_imp hmEB.2
  have hbm_ok : mIv.toBall.ok = true := bClamp01_ok_imp' hsEA.2
  have hbmComp_ok : (comp01Interval mIv).toBall.ok = true := bClamp01_ok_imp' hsEB.2
  have hbm := bClamp01_sound (mIv.toBall_sound hm_mem hbm_ok) hm0 hm1
  have h1m_mem := comp01Interval_mem hm_mem
  have hbmComp := bClamp01_sound ((comp01Interval mIv).toBall_sound h1m_mem hbmComp_ok)
    (by linarith) (by linarith)
  have hbuM : (bEvalUBoxOfT2 B.powers B.mMax bTh bt2 mIv).contains (evalUBasis B ρ m) := by
    simpa [evalUBasis, MidRhoBasis.powersQ] using
      bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2 hm_mem hm0 hm1 hm_dens.1 hm_dens.2 hsEA.1
  have hmComp_dens := comp01Interval_den_ne_zero mIv
  have hbuCompM : (bEvalUBoxOfT2 B.powers B.mMax bTh bt2 (comp01Interval mIv)).contains
      (evalUBasis B ρ (1 - m)) := by
    simpa [evalUBasis, MidRhoBasis.powersQ] using
      bEvalUBoxOfT2_sound B.powers B.mMax hTh ht2 h1m_mem (by linarith) (by linarith)
        hmComp_dens.1 hmComp_dens.2 hsEB.1
  have hbUp : (bEvalU'OfT2 B.powers B.mMax bTh bt2 (bClamp01 mIv.toBall)).contains
      (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m) := by
    simpa [MidRhoBasis.powersQ] using
      bEvalU'OfT2_sound B.powers B.mMax hTh ht2 hbm hm0 hmU1.2
  have hbUpp : (bEvalU''OfT2 B.powers B.mMax bTh bt2 (bClamp01 mIv.toBall)).contains
      (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m) := by
    simpa [MidRhoBasis.powersQ] using
      bEvalU''OfT2_sound B.powers B.mMax hTh ht2 hbm hm0 hdU2.1
  have htU2 := (bDiv_sound hbUpp b2_sound haL.1).2
  have htU1 := bMul_sound (bMul_sound b2_sound (bOfRatQ_sound hm2al.2) hmU1.1) hbUp haL.2
  have hconst_c : (bOfRatQ (2 * (dv₁.a1 - dv₁.e1A) + dv₂.b)).contains
      (2 * ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) + (dv₂.b : ℝ)) := by
    have h := bOfRatQ_sound haLin.1
    push_cast at h
    exact h
  have htLin := bAdd_sound hconst_c
    (bMul_sound (bMul_sound b2_sound (bOfRatQ_sound hm2a2.2) hmLin.1) hbm haLin.2) haR.1
  have htEA := bMul_sound (bMul_sound b2_sound (bOfRatQ_sound hm2eA.2) hmEA.1)
    (bSub_sound hbuM hbm hmEA.2) haE.1
  have htEB := bMul_sound (bMul_sound b2_sound (bOfRatQ_sound hm2eB.2) hmEB.1)
    (bSub_sound hbuCompM hbmComp hmEB.2) haE.2
  have hres := bAdd_sound (bAdd_sound htU2 htU1 ha.1)
    (bAdd_sound htLin (bAdd_sound htEA htEB haR.2) ha.2) hok
  unfold symmF
  convert hres using 1
  ring

private def bSymmEvalFp (B : MidRhoBasis) (bTh : List Ball48) (bt2 : Ball48)
    (dv₁ dv₂ : DualVec7) (mIv : RatInterval) : Ball48 :=
  let mComp := comp01Interval mIv
  let bm := bClamp01 mIv.toBall
  let bmComp := bClamp01 mComp.toBall
  let bUp := bEvalU'OfT2 B.powers B.mMax bTh bt2 bm
  let bUpComp := bEvalU'OfT2 B.powers B.mMax bTh bt2 bmComp
  let bUpp := bEvalU''OfT2 B.powers B.mMax bTh bt2 bm
  let bU3 := bEvalU3OfT2 B.powers B.mMax bTh bm
  let tU3 := bDiv bU3 b2
  let tU2 := bMul (bMul b2 (bOfRatQ dv₁.e1A)) bUpp
  let t2a2 := bMul b2 (bOfRatQ dv₂.a1)
  let tEA := bMul (bMul b2 (bOfRatQ dv₂.e1A)) (bSub bUp b1)
  let tEB := bMul (bMul b2 (bOfRatQ dv₂.e1B)) (bSub bUpComp b1)
  bAdd (bAdd tU3 tU2) (bAdd t2a2 (bSub tEA tEB))

private lemma bSymmEvalFp_sound (B : MidRhoBasis) {bTh : List Ball48} {bt2 : Ball48}
    (dv₁ dv₂ : DualVec7) {mIv : RatInterval} {ρ m : ℝ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hm_mem : mIv.mem m) (_hm_dens : mIv.loD ≠ 0 ∧ mIv.hiD ≠ 0)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hm_ok : mIv.toBall.ok = true) (hmComp_ok : (comp01Interval mIv).toBall.ok = true)
    (hok : (bSymmEvalFp B bTh bt2 dv₁ dv₂ mIv).ok = true) :
    (bSymmEvalFp B bTh bt2 dv₁ dv₂ mIv).contains (symmFp B ρ dv₁ dv₂ m) := by
  unfold bSymmEvalFp at hok ⊢
  dsimp only at hok ⊢
  have ha := bAdd_ok_imp hok
  have haL := bAdd_ok_imp ha.1
  have haR := bAdd_ok_imp ha.2
  have hsE := bSub_ok_imp haR.2
  have hdU3 := bDiv_ok_imp haL.1
  have hmU2 := bMul_ok_imp haL.2
  have hm2al := bMul_ok_imp hmU2.1
  have hm2a2 := bMul_ok_imp haR.1
  have hmEA := bMul_ok_imp hsE.1
  have hm2eA := bMul_ok_imp hmEA.1
  have hsEA := bSub_ok_imp hmEA.2
  have hmEB := bMul_ok_imp hsE.2
  have hm2eB := bMul_ok_imp hmEB.1
  have hsEB := bSub_ok_imp hmEB.2
  have hbm := bClamp01_sound (mIv.toBall_sound hm_mem hm_ok) hm0 hm1
  have h1m_mem := comp01Interval_mem hm_mem
  have hbmComp := bClamp01_sound ((comp01Interval mIv).toBall_sound h1m_mem hmComp_ok)
    (by linarith) (by linarith)
  have hbU3 : (bEvalU3OfT2 B.powers B.mMax bTh (bClamp01 mIv.toBall)).contains
      (evalU3 B.powersQ B.mMax (B.thetaAt ρ) m) := by
    simpa [MidRhoBasis.powersQ] using
      bEvalU3OfT2_sound B.powers B.mMax hTh hbm hm0 hdU3.1
  have hbUpp : (bEvalU''OfT2 B.powers B.mMax bTh bt2 (bClamp01 mIv.toBall)).contains
      (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m) := by
    simpa [MidRhoBasis.powersQ] using
      bEvalU''OfT2_sound B.powers B.mMax hTh ht2 hbm hm0 hmU2.2
  have hbUp : (bEvalU'OfT2 B.powers B.mMax bTh bt2 (bClamp01 mIv.toBall)).contains
      (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m) := by
    simpa [MidRhoBasis.powersQ] using
      bEvalU'OfT2_sound B.powers B.mMax hTh ht2 hbm hm0 hsEA.1
  have hbUpComp : (bEvalU'OfT2 B.powers B.mMax bTh bt2 (bClamp01 (comp01Interval mIv).toBall)).contains
      (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - m)) := by
    simpa [MidRhoBasis.powersQ] using
      bEvalU'OfT2_sound B.powers B.mMax hTh ht2 hbmComp (by linarith) hsEB.1
  have htU3 := (bDiv_sound hbU3 b2_sound haL.1).2
  have htU2 := bMul_sound (bMul_sound b2_sound (bOfRatQ_sound hm2al.2) hmU2.1) hbUpp haL.2
  have ht2a2 := bMul_sound b2_sound (bOfRatQ_sound hm2a2.2) haR.1
  have htEA := bMul_sound (bMul_sound b2_sound (bOfRatQ_sound hm2eA.2) hmEA.1)
    (bSub_sound hbUp b1_sound hmEA.2) hsE.1
  have htEB := bMul_sound (bMul_sound b2_sound (bOfRatQ_sound hm2eB.2) hmEB.1)
    (bSub_sound hbUpComp b1_sound hmEB.2) hsE.2
  have hres := bAdd_sound (bAdd_sound htU3 htU2 ha.1)
    (bAdd_sound ht2a2 (bSub_sound htEA htEB haR.2) ha.2) hok
  unfold symmFp
  convert hres using 1
  ring

private def bSymmCollarRem (B : MidRhoBasis) (bTh : List Ball48) (bt2 : Ball48)
    (cLo cHi dMax : ℚ) (dv₁ dv₂ : DualVec7) (nCSplit : Nat) : Ball48 :=
  let cIvs := (List.range nCSplit).map (subRatInterval cLo cHi nCSplit)
  let bu2_c := bHullList (cIvs.map fun cIv => bEvalU''OfT2 B.powers B.mMax bTh bt2 cIv.toBall)
  let bu3_c := bHullList (cIvs.map fun cIv => bEvalU3OfT2 B.powers B.mMax bTh cIv.toBall)
  let bu4_c := bHullList (cIvs.map fun cIv => bEvalU4OfT2 B.powers B.mMax bTh cIv.toBall)
  let bu2Comp_c := bHullList (cIvs.map fun cIv =>
    bEvalU''OfT2 B.powers B.mMax bTh bt2 (comp01Interval cIv).toBall)
  let bdSq := bSq (bOfRatQ dMax)
  let rem0 := bMul (bDiv bdSq (bOfRatQ 24)) (bMinZero bu4_c)
  let rem1 := bMul (bOfRatQ dv₁.e1A) (bMul (bDiv bdSq (bOfRatQ 3)) (bHull b0 bu3_c))
  let rem2A :=
    if dv₂.e1A ≤ 0 then bMul (bOfRatQ dv₂.e1A) (bMul bdSq (bMaxZero bu2_c))
    else bMul (bOfRatQ dv₂.e1A) (bMul bdSq (bMinZero bu2_c))
  let rem2B := bMul (bOfRatQ dv₂.e1B) (bMul bdSq (bMinZero bu2Comp_c))
  bAdd (bAdd rem0 rem1) (bAdd rem2A rem2B)

private lemma bSymmCollarRem_sound (B : MidRhoBasis) {bTh : List Ball48} {bt2 : Ball48}
    {cLo cHi dMax : ℚ} {dv₀ dv₁ dv₂ : DualVec7} {nCSplit : Nat} {ρ m d : ℝ}
    (hdv0 : dv0DiagBaseCheck dv₀ = true)
    (hdv1 : dv1DiagSkewCheck dv₁ = true)
    (hdv2 : dv2SymmSignCheckAny dv₂ = true)
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hnC : 0 < nCSplit) (hcLo_pos : 0 < (cLo : ℝ)) (hcLo_le_hi : cLo ≤ cHi)
    (hcHi_lt1 : (cHi : ℝ) < 1) (hd0 : 0 < d) (hd_le : d ≤ (dMax : ℝ))
    (hm_lo : (cLo : ℝ) ≤ m - d) (hm_hi : m + d ≤ (cHi : ℝ))
    (hcIvs_ok : ((List.range nCSplit).map (subRatInterval cLo cHi nCSplit)).all
      (fun cIv => cIv.toBall.ok && (comp01Interval cIv).toBall.ok) = true)
    (hok : (bSymmCollarRem B bTh bt2 cLo cHi dMax dv₁ dv₂ nCSplit).ok = true) :
    ∃ r : ℝ, (bSymmCollarRem B bTh bt2 cLo cHi dMax dv₁ dv₂ nCSplit).contains r ∧
      d ^ 2 * (symmF B ρ dv₁ dv₂ m + r) ≤
        dualObjR (evalUBasis B ρ) (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) (m - d) (m + d) -
          evalUBasis B ρ m := by
  unfold bSymmCollarRem at hok ⊢
  dsimp only at hok ⊢
  have hc₀_pos : 0 < m - d := lt_of_lt_of_le hcLo_pos hm_lo
  have hc₁_lt1 : m + d < 1 := lt_of_le_of_lt hm_hi hcHi_lt1
  have h1m_pos : 0 < (1 - m) - d := by linarith
  obtain ⟨ξ₄, hξ₄, hdiff4⟩ := evalUBasis_symm_diff2_eq_deriv4 B (ρ := ρ) hc₀_pos hd0
  obtain ⟨ξ₃, hξ₃, hdiff3⟩ := evalUBasis_symm_diff1_eq_deriv3 B (ρ := ρ) hc₀_pos hd0
  obtain ⟨ξ₂, hξ₂, hdiff2⟩ := evalUBasis_symm_diff2_eq_deriv2 B (ρ := ρ) hc₀_pos hd0
  obtain ⟨ξc, hξc, hdiff_comp⟩ := evalUBasis_symm_diff2_eq_deriv2 B (ρ := ρ) h1m_pos hd0
  have hcIvs_all := List.all_eq_true.mp hcIvs_ok
  have ha := bAdd_ok_imp hok
  have ha01 := bAdd_ok_imp ha.1
  have ha2AB := bAdd_ok_imp ha.2
  have hm0 := bMul_ok_imp ha01.1
  have hd24 := bDiv_ok_imp hm0.1
  have hmin4_ok := bMinZero_ok_imp hm0.2
  have hm1 := bMul_ok_imp ha01.2
  have hm1R := bMul_ok_imp hm1.2
  have hd3 := bDiv_ok_imp hm1R.1
  have hhull3_ok := bHull_ok_imp hm1R.2
  have hbu2_ok : (bHullList (((List.range nCSplit).map (subRatInterval cLo cHi nCSplit)).map
      fun cIv => bEvalU''OfT2 B.powers B.mMax bTh bt2 cIv.toBall)).ok = true := by
    by_cases heA : dv₂.e1A ≤ 0
    · have h1 := ha2AB.1
      simp only [heA, ↓reduceIte] at h1
      exact bMaxZero_ok_imp (bMul_ok_imp (bMul_ok_imp h1).2).2
    · have h1 := ha2AB.1
      simp only [heA, ↓reduceIte] at h1
      exact bMinZero_ok_imp (bMul_ok_imp (bMul_ok_imp h1).2).2
  have hm2B := bMul_ok_imp ha2AB.2
  have hm2BR := bMul_ok_imp hm2B.2
  have hmin2c_ok := bMinZero_ok_imp hm2BR.2
  -- Containment in cIvs for ξ₄, ξ₃, ξ₂, 1 - ξc
  obtain ⟨i₄, hi₄_mem, hξ₄_mem⟩ := subRatInterval_covers hnC hcLo_le_hi
    (le_trans hm_lo hξ₄.1.le) (le_trans hξ₄.2.le hm_hi)
  obtain ⟨i₃, hi₃_mem, hξ₃_mem⟩ := subRatInterval_covers hnC hcLo_le_hi
    (le_trans hm_lo hξ₃.1.le) (le_trans hξ₃.2.le hm_hi)
  obtain ⟨i₂, hi₂_mem, hξ₂_mem⟩ := subRatInterval_covers hnC hcLo_le_hi
    (le_trans hm_lo hξ₂.1.le) (le_trans hξ₂.2.le hm_hi)
  have h1ξc_lo : (cLo : ℝ) ≤ 1 - ξc := by linarith [hm_lo, hξc.2]
  have h1ξc_hi : 1 - ξc ≤ (cHi : ℝ) := by linarith [hm_hi, hξc.1]
  obtain ⟨ic, hic_mem, h1ξc_mem⟩ := subRatInterval_covers hnC hcLo_le_hi h1ξc_lo h1ξc_hi
  have hcIv_ok : ∀ i ∈ List.range nCSplit,
      (subRatInterval cLo cHi nCSplit i).toBall.ok = true ∧
      (comp01Interval (subRatInterval cLo cHi nCSplit i)).toBall.ok = true := fun i hi => by
    have h := hcIvs_all (subRatInterval cLo cHi nCSplit i) (List.mem_map_of_mem hi)
    exact (Bool.and_eq_true _ _).mp h
  have hξ₄_nn : 0 ≤ ξ₄ := le_trans hc₀_pos.le hξ₄.1.le
  have hξ₃_nn : 0 ≤ ξ₃ := le_trans hc₀_pos.le hξ₃.1.le
  have hξ₂_nn : 0 ≤ ξ₂ := le_trans hc₀_pos.le hξ₂.1.le
  have hξc_nn : 0 ≤ ξc := le_trans h1m_pos.le hξc.1.le
  -- Recover sub-ball .ok from bHullList
  have h_foldl_mem_ok : ∀ (f : RatInterval → Ball48) (b0' : Ball48) (l : List RatInterval),
      (l.foldl (fun acc x => bHull acc (f x)) b0').ok = true → ∀ x ∈ l, (f x).ok = true := by
    intro f b0' l hl x hx
    induction l generalizing b0' with
    | nil => cases hx
    | cons hd tl ih =>
      have himp : ∀ (ys : List RatInterval) (w : Ball48),
          (ys.foldl (fun acc y => bHull acc (f y)) w).ok = true → w.ok = true := by
        intro ys
        induction ys with
        | nil => intro w hw; exact hw
        | cons a as iha => intro w hw; exact (bHull_ok_imp (iha (bHull w (f a)) hw)).1
      rcases List.mem_cons.mp hx with rfl | htl
      · exact (bHull_ok_imp (himp tl (bHull b0' (f x)) hl)).2.1
      · exact ih (bHull b0' (f hd)) hl htl
  have h_hullList_mem_ok : ∀ (f : RatInterval → Ball48) (l : List RatInterval), l ≠ [] →
      (bHullList (l.map f)).ok = true → ∀ x ∈ l, (f x).ok = true := by
    intro f l hne hok_l x hx
    cases l with
    | nil => exact absurd rfl hne
    | cons hd tl =>
      unfold bHullList at hok_l
      simp only [List.map_cons, List.foldl_map] at hok_l
      rcases List.mem_cons.mp hx with rfl | htl
      · exact h_foldl_mem_ok f (f x) tl hok_l |> fun _ => by
          have himp : ∀ (ys : List RatInterval) (w : Ball48),
              (ys.foldl (fun acc y => bHull acc (f y)) w).ok = true → w.ok = true := by
            intro ys
            induction ys with
            | nil => intro w hw; exact hw
            | cons a as iha => intro w hw; exact (bHull_ok_imp (iha (bHull w (f a)) hw)).1
          exact himp tl (f x) hok_l
      · exact h_foldl_mem_ok f (f hd) tl hok_l x htl
  have hrange_ne : List.range nCSplit ≠ [] := by
    intro h; have := List.mem_range.mpr hnC; rw [h] at this; cases this
  have hb4_ok := h_hullList_mem_ok
    (fun cIv => bEvalU4OfT2 B.powers B.mMax bTh cIv.toBall)
    ((List.range nCSplit).map (subRatInterval cLo cHi nCSplit))
    (by simp [hrange_ne]) hmin4_ok _ (List.mem_map_of_mem hi₄_mem)
  have hb3_ok := h_hullList_mem_ok
    (fun cIv => bEvalU3OfT2 B.powers B.mMax bTh cIv.toBall)
    ((List.range nCSplit).map (subRatInterval cLo cHi nCSplit))
    (by simp [hrange_ne]) hhull3_ok.2.1 _ (List.mem_map_of_mem hi₃_mem)
  have hb2_ok := h_hullList_mem_ok
    (fun cIv => bEvalU''OfT2 B.powers B.mMax bTh bt2 cIv.toBall)
    ((List.range nCSplit).map (subRatInterval cLo cHi nCSplit))
    (by simp [hrange_ne]) hbu2_ok _ (List.mem_map_of_mem hi₂_mem)
  have hb2c_ok := h_hullList_mem_ok
    (fun cIv => bEvalU''OfT2 B.powers B.mMax bTh bt2 (comp01Interval cIv).toBall)
    ((List.range nCSplit).map (subRatInterval cLo cHi nCSplit))
    (by simp [hrange_ne]) hmin2c_ok _ (List.mem_map_of_mem hic_mem)
  have hu4_b := bEvalU4OfT2_sound B.powers B.mMax hTh
    ((subRatInterval cLo cHi nCSplit i₄).toBall_sound hξ₄_mem (hcIv_ok i₄ hi₄_mem).1) hξ₄_nn hb4_ok
  have hu3_b := bEvalU3OfT2_sound B.powers B.mMax hTh
    ((subRatInterval cLo cHi nCSplit i₃).toBall_sound hξ₃_mem (hcIv_ok i₃ hi₃_mem).1) hξ₃_nn hb3_ok
  have hu2_b := bEvalU''OfT2_sound B.powers B.mMax hTh ht2
    ((subRatInterval cLo cHi nCSplit i₂).toBall_sound hξ₂_mem (hcIv_ok i₂ hi₂_mem).1) hξ₂_nn hb2_ok
  have hξc_mem : (comp01Interval (subRatInterval cLo cHi nCSplit ic)).mem ξc := by
    simpa [sub_sub_cancel] using comp01Interval_mem h1ξc_mem
  have hu2c_b := bEvalU''OfT2_sound B.powers B.mMax hTh ht2
    ((comp01Interval (subRatInterval cLo cHi nCSplit ic)).toBall_sound hξc_mem (hcIv_ok ic hic_mem).2)
    hξc_nn hb2c_ok
  rw [← MidRhoBasis.powersQ] at hu4_b hu3_b hu2_b hu2c_b
  set u4 := evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄
  set u3 := evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃
  set u2 := evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ₂
  set u2c := evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξc
  have hbu4_c : (bHullList (((List.range nCSplit).map (subRatInterval cLo cHi nCSplit)).map
      fun cIv => bEvalU4OfT2 B.powers B.mMax bTh cIv.toBall)).contains u4 :=
    bHullList_contains_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hi₄_mem)) hu4_b hmin4_ok
  have hbu3_c : (bHullList (((List.range nCSplit).map (subRatInterval cLo cHi nCSplit)).map
      fun cIv => bEvalU3OfT2 B.powers B.mMax bTh cIv.toBall)).contains u3 :=
    bHullList_contains_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hi₃_mem)) hu3_b hhull3_ok.2.1
  have hbu2_c : (bHullList (((List.range nCSplit).map (subRatInterval cLo cHi nCSplit)).map
      fun cIv => bEvalU''OfT2 B.powers B.mMax bTh bt2 cIv.toBall)).contains u2 :=
    bHullList_contains_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hi₂_mem)) hu2_b hbu2_ok
  have hbu2c_c : (bHullList (((List.range nCSplit).map (subRatInterval cLo cHi nCSplit)).map
      fun cIv => bEvalU''OfT2 B.powers B.mMax bTh bt2 (comp01Interval cIv).toBall)).contains u2c :=
    bHullList_contains_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hic_mem)) hu2c_b hmin2c_ok
  have hdMax_pos : (0 : ℝ) < (dMax : ℝ) := lt_of_lt_of_le hd0 hd_le
  set θ : ℝ := (d / (dMax : ℝ)) ^ 2
  have hθ0 : 0 ≤ θ := sq_nonneg _
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    rw [sq_le_one_iff_abs_le_one, abs_of_pos (div_pos hd0 hdMax_pos)]
    exact (div_le_one hdMax_pos).mpr hd_le
  have hhull3_c : (bHull b0 (bHullList (((List.range nCSplit).map (subRatInterval cLo cHi nCSplit)).map
      fun cIv => bEvalU3OfT2 B.powers B.mMax bTh cIv.toBall))).contains (θ * u3) := by
    simpa using bHull_sound_convex b0_sound hbu3_c hθ0 hθ1 hm1R.2
  have hbdSq_c : (bSq (bOfRatQ dMax)).contains ((dMax : ℝ) * (dMax : ℝ)) :=
    bSq_sound (bOfRatQ_sound (bSq_ok_imp hd24.1)) hd24.1
  have hrem0_c := bMul_sound
    (bDiv_sound hbdSq_c (by simpa using bOfRatQ_sound hd24.2) hm0.1).2
    (bMinZero_sound hbu4_c hm0.2) ha01.1
  have hrem1_c := bMul_sound (bOfRatQ_sound hm1.1)
    (bMul_sound (bDiv_sound hbdSq_c (by simpa using bOfRatQ_sound hd3.2) hm1R.1).2 hhull3_c hm1.2)
    ha01.2
  have hd2_le : d ^ 2 ≤ (dMax : ℝ) * (dMax : ℝ) := by nlinarith only [hd0, hd_le]
  have hrem2A_ex : ∃ r2A : ℝ,
      (if dv₂.e1A ≤ 0 then bMul (bOfRatQ dv₂.e1A) (bMul (bSq (bOfRatQ dMax))
        (bMaxZero (bHullList (((List.range nCSplit).map (subRatInterval cLo cHi nCSplit)).map
          fun cIv => bEvalU''OfT2 B.powers B.mMax bTh bt2 cIv.toBall))))
       else bMul (bOfRatQ dv₂.e1A) (bMul (bSq (bOfRatQ dMax))
        (bMinZero (bHullList (((List.range nCSplit).map (subRatInterval cLo cHi nCSplit)).map
          fun cIv => bEvalU''OfT2 B.powers B.mMax bTh bt2 cIv.toBall))))).contains r2A ∧
      r2A ≤ (dv₂.e1A : ℝ) * (d ^ 2 * u2) := by
    by_cases heA : dv₂.e1A ≤ 0
    · simp only [heA, ↓reduceIte]
      have h1 := ha2AB.1
      simp only [heA, ↓reduceIte] at h1
      have hm2A := bMul_ok_imp h1
      have hm2AR := bMul_ok_imp hm2A.2
      refine ⟨(dv₂.e1A : ℝ) * ((dMax : ℝ) * (dMax : ℝ) * max 0 u2),
        bMul_sound (bOfRatQ_sound hm2A.1)
          (bMul_sound hbdSq_c (bMaxZero_sound hbu2_c hm2AR.2) hm2A.2) h1, ?_⟩
      have heA_r : (dv₂.e1A : ℝ) ≤ 0 := by exact_mod_cast heA
      have hmax2_1 : 0 ≤ max 0 u2 := le_max_left 0 u2
      have hmax2_2 : u2 ≤ max 0 u2 := le_max_right 0 u2
      have ha1 : d ^ 2 * u2 ≤ d ^ 2 * max 0 u2 := mul_le_mul_of_nonneg_left hmax2_2 (sq_nonneg d)
      have ha2 : d ^ 2 * max 0 u2 ≤ (dMax : ℝ) * (dMax : ℝ) * max 0 u2 := by
        nlinarith only [hd2_le, hmax2_1]
      exact mul_le_mul_of_nonpos_left (le_trans ha1 ha2) heA_r
    · simp only [heA, ↓reduceIte]
      have h1 := ha2AB.1
      simp only [heA, ↓reduceIte] at h1
      have hm2A := bMul_ok_imp h1
      have hm2AR := bMul_ok_imp hm2A.2
      refine ⟨(dv₂.e1A : ℝ) * ((dMax : ℝ) * (dMax : ℝ) * min 0 u2),
        bMul_sound (bOfRatQ_sound hm2A.1)
          (bMul_sound hbdSq_c (bMinZero_sound hbu2_c hm2AR.2) hm2A.2) h1, ?_⟩
      have heA_r : 0 ≤ (dv₂.e1A : ℝ) := by
        have hlt : (0 : ℚ) < dv₂.e1A := lt_of_not_ge heA
        exact le_of_lt (by exact_mod_cast hlt)
      have hmin2_1 : min 0 u2 ≤ 0 := min_le_left 0 u2
      have hmin2_2 : min 0 u2 ≤ u2 := min_le_right 0 u2
      have ha1 : (dMax : ℝ) * (dMax : ℝ) * min 0 u2 ≤ d ^ 2 * min 0 u2 := by
        nlinarith only [hd2_le, hmin2_1]
      have ha2 : d ^ 2 * min 0 u2 ≤ d ^ 2 * u2 := mul_le_mul_of_nonneg_left hmin2_2 (sq_nonneg d)
      exact mul_le_mul_of_nonneg_left (le_trans ha1 ha2) heA_r
  obtain ⟨r2A, hrem2A_c, hrem2A_le⟩ := hrem2A_ex
  have hrem2B_c := bMul_sound (bOfRatQ_sound hm2B.1)
    (bMul_sound hbdSq_c (bMinZero_sound hbu2c_c hm2BR.2) hm2B.2) ha2AB.2
  have hrem_c := bAdd_sound (bAdd_sound hrem0_c hrem1_c ha.1) (bAdd_sound hrem2A_c hrem2B_c ha.2) hok
  set r : ℝ :=
    ((dMax : ℝ) * (dMax : ℝ)) / (24 : ℚ) * min 0 u4 +
      (dv₁.e1A : ℝ) * (((dMax : ℝ) * (dMax : ℝ)) / (3 : ℚ) * (θ * u3)) +
      (r2A + (dv₂.e1B : ℝ) * ((dMax : ℝ) * (dMax : ℝ) * min 0 u2c))
  refine ⟨r, hrem_c, ?_⟩
  -- Algebraic & sign inequalities for the 3 dual components
  have hdv0_obj : dualObjR (evalUBasis B ρ) dv₀.toR (m - d) (m + d) - evalUBasis B ρ m =
      (evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d)) / 2 - evalUBasis B ρ m := by
    have hq0 := of_decide_eq_true hdv0
    have hb : (dv₀.b : ℝ) = 0 := by exact_mod_cast hq0.1
    have he0B : (dv₀.e0B : ℝ) = 0 := by exact_mod_cast hq0.2.1
    have he1B : (dv₀.e1B : ℝ) = 0 := by exact_mod_cast hq0.2.2.1
    have ha0 : (dv₀.a0 : ℝ) = 1 / 2 := by
      have h : ((dv₀.a0 : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq0.2.2.2.1
      push_cast at h; exact h
    have ha1 : (dv₀.a1 : ℝ) = 1 / 2 := by
      have h : ((dv₀.a1 : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq0.2.2.2.2.1
      push_cast at h; exact h
    have he0A : (dv₀.e0A : ℝ) = 1 / 2 := by
      have h : ((dv₀.e0A : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq0.2.2.2.2.2.1
      push_cast at h; exact h
    have he1A : (dv₀.e1A : ℝ) = 1 / 2 := by
      have h : ((dv₀.e1A : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq0.2.2.2.2.2.2
      push_cast at h; exact h
    unfold dualObjR DualVec7.toR
    rw [hb, he0B, he1B, ha0, ha1, he0A, he1A]
    ring
  have hdv1_obj : dualObjR (evalUBasis B ρ) dv₁.toR (m - d) (m + d) =
      (dv₁.e1A : ℝ) * (evalUBasis B ρ (m + d) - evalUBasis B ρ (m - d)) +
        ((dv₁.a1 : ℝ) - (dv₁.e1A : ℝ)) * (2 * d) := by
    have hq1 := of_decide_eq_true hdv1
    have hb : (dv₁.b : ℝ) = 0 := by exact_mod_cast hq1.1
    have he0B : (dv₁.e0B : ℝ) = 0 := by exact_mod_cast hq1.2.1
    have he1B : (dv₁.e1B : ℝ) = 0 := by exact_mod_cast hq1.2.2.1
    have ha : (dv₁.a0 : ℝ) = -(dv₁.a1 : ℝ) := by
      have h : ((dv₁.a0 + dv₁.a1 : ℚ) : ℝ) = 0 := by exact_mod_cast hq1.2.2.2.1
      push_cast at h; linarith only [h]
    have he : (dv₁.e0A : ℝ) = -(dv₁.e1A : ℝ) := by
      have h : ((dv₁.e0A + dv₁.e1A : ℚ) : ℝ) = 0 := by exact_mod_cast hq1.2.2.2.2
      push_cast at h; linarith only [h]
    unfold dualObjR DualVec7.toR
    rw [hb, he0B, he1B, ha, he]
    ring
  have hq2 := of_decide_eq_true hdv2
  have ha01 : (dv₂.a0 : ℝ) = (dv₂.a1 : ℝ) := by exact_mod_cast hq2.1
  have he01A : (dv₂.e0A : ℝ) = (dv₂.e1A : ℝ) := by exact_mod_cast hq2.2.1
  have he01B : (dv₂.e0B : ℝ) = (dv₂.e1B : ℝ) := by exact_mod_cast hq2.2.2.1
  have heB_nn : 0 ≤ (dv₂.e1B : ℝ) := by exact_mod_cast hq2.2.2.2
  have hdv2_obj : dualObjR (evalUBasis B ρ) dv₂.toR (m - d) (m + d) =
      (dv₂.b : ℝ) + 2 * (dv₂.a1 : ℝ) * m +
        (dv₂.e1A : ℝ) * (2 * (evalUBasis B ρ m - m) + d ^ 2 * u2) +
        (dv₂.e1B : ℝ) * (2 * (evalUBasis B ρ (1 - m) - (1 - m)) + d ^ 2 * u2c) := by
    have hcomp_sum : evalUBasis B ρ (1 - (m - d)) + evalUBasis B ρ (1 - (m + d)) =
        evalUBasis B ρ ((1 - m) - d) + evalUBasis B ρ ((1 - m) + d) := by
      rw [show (1 : ℝ) - (m - d) = (1 - m) + d by ring,
        show (1 : ℝ) - (m + d) = (1 - m) - d by ring]
      ring
    unfold dualObjR DualVec7.toR
    rw [ha01, he01A, he01B]
    have h2A : evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d) = 2 * evalUBasis B ρ m + d ^ 2 * u2 := by
      linarith only [hdiff2]
    have h2B : evalUBasis B ρ (1 - (m - d)) + evalUBasis B ρ (1 - (m + d)) =
        2 * evalUBasis B ρ (1 - m) + d ^ 2 * u2c := by
      linarith only [hdiff_comp, hcomp_sum]
    calc (dv₂.b : ℝ) + (dv₂.a1 : ℝ) * (m - d) + (dv₂.a1 : ℝ) * (m + d) +
          (dv₂.e1A : ℝ) * (evalUBasis B ρ (m - d) - (m - d)) +
          (dv₂.e1B : ℝ) * (evalUBasis B ρ (1 - (m - d)) - (1 - (m - d))) +
          (dv₂.e1A : ℝ) * (evalUBasis B ρ (m + d) - (m + d)) +
          (dv₂.e1B : ℝ) * (evalUBasis B ρ (1 - (m + d)) - (1 - (m + d)))
        = (dv₂.b : ℝ) + 2 * (dv₂.a1 : ℝ) * m +
            (dv₂.e1A : ℝ) * (evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d) - 2 * m) +
            (dv₂.e1B : ℝ) * (evalUBasis B ρ (1 - (m - d)) + evalUBasis B ρ (1 - (m + d)) - 2 * (1 - m)) := by ring
      _ = (dv₂.b : ℝ) + 2 * (dv₂.a1 : ℝ) * m +
            (dv₂.e1A : ℝ) * (2 * (evalUBasis B ρ m - m) + d ^ 2 * u2) +
            (dv₂.e1B : ℝ) * (2 * (evalUBasis B ρ (1 - m) - (1 - m)) + d ^ 2 * u2c) := by
          rw [h2A, h2B]; ring
  have hmin4_1 : min 0 u4 ≤ 0 := min_le_left 0 u4
  have hmin4_2 : min 0 u4 ≤ u4 := min_le_right 0 u4
  have hrem0_le : d ^ 2 * (((dMax : ℝ) * (dMax : ℝ)) / (24 : ℚ) * min 0 u4) ≤ (d ^ 4 / 24) * u4 := by
    have hq24 : ((24 : ℚ) : ℝ) = 24 := by norm_num
    rw [hq24]
    have h1 : ((dMax : ℝ) * (dMax : ℝ)) * min 0 u4 ≤ d ^ 2 * min 0 u4 := by nlinarith only [hd2_le, hmin4_1]
    have h2 : d ^ 2 * min 0 u4 ≤ d ^ 2 * u4 := mul_le_mul_of_nonneg_left hmin4_2 (sq_nonneg d)
    have h3 : ((dMax : ℝ) * (dMax : ℝ)) * min 0 u4 ≤ d ^ 2 * u4 := le_trans h1 h2
    have hd2_nn : 0 ≤ d ^ 2 / 24 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 hd2_nn
    linarith only [h4]
  have hrem1_eq : d ^ 2 * ((dv₁.e1A : ℝ) * (((dMax : ℝ) * (dMax : ℝ)) / (3 : ℚ) * (θ * u3))) =
      d * ((dv₁.e1A : ℝ) * ((d ^ 3 / 3) * u3)) := by
    have hq3 : ((3 : ℚ) : ℝ) = 3 := by norm_num
    rw [hq3]
    dsimp [θ]
    field_simp [hdMax_pos.ne']
  have hmin2c_1 : min 0 u2c ≤ 0 := min_le_left 0 u2c
  have hmin2c_2 : min 0 u2c ≤ u2c := min_le_right 0 u2c
  have hrem2B_le : (dv₂.e1B : ℝ) * ((dMax : ℝ) * (dMax : ℝ) * min 0 u2c) ≤ (dv₂.e1B : ℝ) * (d ^ 2 * u2c) := by
    have h1 : (dMax : ℝ) * (dMax : ℝ) * min 0 u2c ≤ d ^ 2 * min 0 u2c := by nlinarith only [hd2_le, hmin2c_1]
    have h2 : d ^ 2 * min 0 u2c ≤ d ^ 2 * u2c := mul_le_mul_of_nonneg_left hmin2c_2 (sq_nonneg d)
    exact mul_le_mul_of_nonneg_left (le_trans h1 h2) heB_nn
  have hobj_expand : dualObjR (evalUBasis B ρ) (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d) (m - d) (m + d) -
        evalUBasis B ρ m =
      (dualObjR (evalUBasis B ρ) dv₀.toR (m - d) (m + d) - evalUBasis B ρ m) +
        d * dualObjR (evalUBasis B ρ) dv₁.toR (m - d) (m + d) +
        d ^ 2 * dualObjR (evalUBasis B ρ) dv₂.toR (m - d) (m + d) := by
    unfold diagQuadDual
    rw [dualObjR_add, dualObjR_add, dualObjR_smul, dualObjR_smul]
    ring
  rw [hobj_expand, hdv0_obj, hdv1_obj, hdv2_obj]
  have h0_eq : (evalUBasis B ρ (m - d) + evalUBasis B ρ (m + d)) / 2 - evalUBasis B ρ m =
      d ^ 2 * (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m / 2) + (d ^ 4 / 24) * u4 := by
    linarith only [hdiff4]
  have h1_eq : evalUBasis B ρ (m + d) - evalUBasis B ρ (m - d) =
      2 * d * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m + (d ^ 3 / 3) * u3 := by
    linarith only [hdiff3]
  rw [h0_eq, h1_eq]
  have hd2_nn : 0 ≤ d ^ 2 := sq_nonneg d
  have h2_le : d ^ 2 * (r2A +
        (dv₂.e1B : ℝ) * ((dMax : ℝ) * (dMax : ℝ) * min 0 u2c)) ≤
      d ^ 2 * ((dv₂.e1A : ℝ) * (d ^ 2 * u2) + (dv₂.e1B : ℝ) * (d ^ 2 * u2c)) :=
    mul_le_mul_of_nonneg_left (add_le_add hrem2A_le hrem2B_le) hd2_nn
  dsimp [symmF, r]
  linarith only [hrem0_le, hrem1_eq, h2_le]

private def diagQuadCollarSymm_rSlice_ok (B : MidRhoBasis) (rIv : RatInterval)
    (ml mh cLo cHi dMax : ℚ) (dv₁ dv₂ : DualVec7)
    (nCSplit nMSplit : Nat) (strict : Bool) : Bool :=
  let bTh := B.thetaBall rIv
  let bH := bHRho rIv.toBall
  let bt2 := bEvalUT2 B.powers B.mMax bTh bH
  let cIvs := (List.range nCSplit).map (subRatInterval cLo cHi nCSplit)
  if !(bTh.all (·.ok) && rIv.toBall.ok && bH.ok && bt2.ok &&
      cIvs.all (fun cIv => cIv.toBall.ok && (comp01Interval cIv).toBall.ok)) then false
  else
    let bRem := bSymmCollarRem B bTh bt2 cLo cHi dMax dv₁ dv₂ nCSplit
    (List.range nMSplit).all (fun j =>
      let mIv := subRatInterval ml mh nMSplit j
      let ma := (mIv.loN : ℚ) / (mIv.loD : ℚ)
      let mb := (mIv.hiN : ℚ) / (mIv.hiD : ℚ)
      let mm := (ma + mb) / 2
      let mmIv := ptRatInterval mm
      let bDir := bAdd (bSymmEvalF B bTh bt2 dv₁ dv₂ mIv) bRem
      let bMvt := bAdd (bAdd (bSymmEvalF B bTh bt2 dv₁ dv₂ mmIv)
        (bMul (bSymmEvalFp B bTh bt2 dv₁ dv₂ mIv) (bSub mIv.toBall (bOfRatQ mm)))) bRem
      mIv.toBall.ok && (comp01Interval mIv).toBall.ok &&
        (if strict then bIsPos bDir || bIsPos bMvt else bIsNonneg bDir || bIsNonneg bMvt))

private def diagQuadCollarSymm_checkR (B : MidRhoBasis) (rBox : RatInterval)
    (ml mh cLo cHi dMax : ℚ) (dv₁ dv₂ : DualVec7)
    (nCSplit nMSplit : Nat) (strict : Bool) : Nat → Bool
  | 0 => diagQuadCollarSymm_rSlice_ok B rBox ml mh cLo cHi dMax dv₁ dv₂ nCSplit nMSplit strict
  | depth + 1 =>
    if diagQuadCollarSymm_rSlice_ok B rBox ml mh cLo cHi dMax dv₁ dv₂ nCSplit nMSplit strict then
      true
    else
      let rl := (rBox.loN : ℚ) / (rBox.loD : ℚ)
      let rh := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
      !(Nat.beq rBox.loD 0) && !(Nat.beq rBox.hiD 0) && decide (rl ≤ rh) &&
        diagQuadCollarSymm_checkR B (subRatInterval rl rh 2 0) ml mh cLo cHi dMax dv₁ dv₂
          nCSplit nMSplit strict depth &&
        diagQuadCollarSymm_checkR B (subRatInterval rl rh 2 1) ml mh cLo cHi dMax dv₁ dv₂
          nCSplit nMSplit strict depth

private lemma diagQuadCollarSymm_checkR_extract {B : MidRhoBasis}
    {ml mh cLo cHi dMax : ℚ} {dv₁ dv₂ : DualVec7}
    {nCSplit nMSplit : Nat} {strict : Bool} {ρ : ℝ} :
    ∀ (depth : Nat) {rBox : RatInterval}, rBox.mem ρ →
    diagQuadCollarSymm_checkR B rBox ml mh cLo cHi dMax dv₁ dv₂
      nCSplit nMSplit strict depth = true →
    ∃ rIv : RatInterval, rIv.mem ρ ∧
      diagQuadCollarSymm_rSlice_ok B rIv ml mh cLo cHi dMax dv₁ dv₂
        nCSplit nMSplit strict = true
  | 0, rBox, hρ_mem, hok => ⟨rBox, hρ_mem, hok⟩
  | depth + 1, rBox, hρ_mem, hok => by
    unfold diagQuadCollarSymm_checkR at hok
    by_cases hdir : diagQuadCollarSymm_rSlice_ok B rBox ml mh cLo cHi dMax dv₁ dv₂
        nCSplit nMSplit strict = true
    · exact ⟨rBox, hρ_mem, hdir⟩
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hok
      have h1 := (Bool.and_eq_true _ _).mp hok
      have h2 := (Bool.and_eq_true _ _).mp h1.1
      have h3 := (Bool.and_eq_true _ _).mp h2.1
      have hrl_le_rh : ((rBox.loN : ℚ) / (rBox.loD : ℚ)) ≤ ((rBox.hiN : ℚ) / (rBox.hiD : ℚ)) :=
        of_decide_eq_true h3.2
      have hρ_lo : ((((rBox.loN : ℚ) / (rBox.loD : ℚ) : ℚ) : ℝ)) ≤ ρ := by
        push_cast; exact hρ_mem.1
      have hρ_hi : ρ ≤ ((((rBox.hiN : ℚ) / (rBox.hiD : ℚ) : ℚ) : ℝ)) := by
        push_cast; exact hρ_mem.2
      obtain ⟨k, hk_mem, hρ_sub⟩ :=
        subRatInterval_covers (by norm_num : 0 < 2) hrl_le_rh hρ_lo hρ_hi
      have hk_lt : k < 2 := List.mem_range.mp hk_mem
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact diagQuadCollarSymm_checkR_extract depth hρ_sub h2.2
      · exact diagQuadCollarSymm_checkR_extract depth hρ_sub h1.2

/-- **(E3) Symmetric MVT `(m - d, m + d)` Diagonal Collar Check (`diagQuadCollarSymm_ok`)**:
    Certifies `BellmanDualCert (evalUBasis B ρ) ρ (m - d) (m + d) strict` for ALL
    `m ∈ mBox`, `d ∈ (0, dMax]`, and `ρ ∈ rBox` (`0 ≤ ρ ≤ ρHi`) using 3rd/4th-order
    symmetric Taylor cancellation in `(m - d, m + d)` and direct/MVT evaluation on `m`-subintervals.
    Checks the 2D feasibility tree once on `ρHi`, then adaptively halves `rBox` up to `depth = 8`
    (trying direct `rBox` first with zero overhead when `nR = 1` passes). -/
def diagQuadCollarSymm_ok (B : MidRhoBasis) (rBox mBox : RatInterval)
    (dMax ρHi : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tree : SplitTree2DFast)
    (nCSplit nMSplit : Nat) (strict : Bool) : Bool :=
  let ml := (mBox.loN : ℚ) / (mBox.loD : ℚ)
  let mh := (mBox.hiN : ℚ) / (mBox.hiD : ℚ)
  let cLo := ml - dMax
  let cHi := mh + dMax
  if !(dv0DiagBaseCheck dv₀ && dv1DiagSkewCheck dv₁ && dv2SymmSignCheckAny dv₂ &&
      !(Nat.beq mBox.loD 0) && !(Nat.beq mBox.hiD 0) &&
      decide (0 < dMax ∧ ml ≤ mh ∧ 0 < cLo ∧ cHi < 1 ∧ 0 ≤ ρHi ∧ ρHi ≤ 1 ∧
        0 < nCSplit ∧ 0 < nMSplit) &&
      quadNonnegOnInterval dv₀.e0A dv₁.e0A dv₂.e0A dMax &&
      quadNonnegOnInterval dv₀.e0B dv₁.e0B dv₂.e0B dMax &&
      quadNonnegOnInterval dv₀.e1A dv₁.e1A dv₂.e1A dMax &&
      quadNonnegOnInterval dv₀.e1B dv₁.e1B dv₂.e1B dMax) then false
  else
    verifySplitTree2DFast (diagQuadFeasPred2DCentered ρHi dMax dv₀ dv₁ dv₂)
      (diagQuadFeasPred2DCentered ρHi dMax dv₀ dv₁ dv₂) 0 1 1 1 0 1 1 1 tree &&
    diagQuadCollarSymm_checkR B rBox ml mh cLo cHi dMax dv₁ dv₂ nCSplit nMSplit strict 8

private lemma diagQuadCollarSymm_margin
    (B : MidRhoBasis) (dv₁ dv₂ : DualVec7)
    (bTh : List Ball48) (bt2 bRem : Ball48) (mIv : RatInterval) (strict : Bool)
    {ρ m r : ℝ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hr_c : bRem.contains r)
    (hmIv_mem : mIv.mem m) (hmIv_dens : mIv.loD ≠ 0 ∧ mIv.hiD ≠ 0)
    (hm0 : 0 < m) (hm1 : m < 1)
    (hmIv_lo_pos : (0 : ℝ) < (((mIv.loN : ℚ) / (mIv.loD : ℚ) : ℚ) : ℝ))
    (hmIv_hi_lt1 : (((mIv.hiN : ℚ) / (mIv.hiD : ℚ) : ℚ) : ℝ) < 1)
    (hms1 : mIv.toBall.ok = true ∧ (comp01Interval mIv).toBall.ok = true)
    (hor : (if strict then
        bIsPos (bAdd (bSymmEvalF B bTh bt2 dv₁ dv₂ mIv) bRem) ||
          bIsPos (bAdd (bAdd (bSymmEvalF B bTh bt2 dv₁ dv₂
            (ptRatInterval (((mIv.loN : ℚ) / (mIv.loD : ℚ) + (mIv.hiN : ℚ) / (mIv.hiD : ℚ)) / 2)))
            (bMul (bSymmEvalFp B bTh bt2 dv₁ dv₂ mIv)
              (bSub mIv.toBall (bOfRatQ (((mIv.loN : ℚ) / (mIv.loD : ℚ) + (mIv.hiN : ℚ) / (mIv.hiD : ℚ)) / 2))))) bRem)
      else
        bIsNonneg (bAdd (bSymmEvalF B bTh bt2 dv₁ dv₂ mIv) bRem) ||
          bIsNonneg (bAdd (bAdd (bSymmEvalF B bTh bt2 dv₁ dv₂
            (ptRatInterval (((mIv.loN : ℚ) / (mIv.loD : ℚ) + (mIv.hiN : ℚ) / (mIv.hiD : ℚ)) / 2)))
            (bMul (bSymmEvalFp B bTh bt2 dv₁ dv₂ mIv)
              (bSub mIv.toBall (bOfRatQ (((mIv.loN : ℚ) / (mIv.loD : ℚ) + (mIv.hiN : ℚ) / (mIv.hiD : ℚ)) / 2))))) bRem)) = true) :
    if strict then 0 < symmF B ρ dv₁ dv₂ m + r else 0 ≤ symmF B ρ dv₁ dv₂ m + r := by
  set ma : ℚ := (mIv.loN : ℚ) / (mIv.loD : ℚ)
  set mb : ℚ := (mIv.hiN : ℚ) / (mIv.hiD : ℚ)
  set mm : ℚ := (ma + mb) / 2
  set mmIv := ptRatInterval mm
  set bDir := bAdd (bSymmEvalF B bTh bt2 dv₁ dv₂ mIv) bRem
  set bMvt := bAdd (bAdd (bSymmEvalF B bTh bt2 dv₁ dv₂ mmIv)
    (bMul (bSymmEvalFp B bTh bt2 dv₁ dv₂ mIv) (bSub mIv.toBall (bOfRatQ mm)))) bRem
  have hma_eq : (ma : ℝ) = (mIv.loN : ℝ) / (mIv.loD : ℝ) := by dsimp [ma]; push_cast; rfl
  have hmb_eq : (mb : ℝ) = (mIv.hiN : ℝ) / (mIv.hiD : ℝ) := by dsimp [mb]; push_cast; rfl
  have hma_le_mb : (ma : ℝ) ≤ (mb : ℝ) := by
    have hm1 := hmIv_mem.1
    have hm2 := hmIv_mem.2
    linarith only [hm1, hm2, hma_eq, hmb_eq]
  have hmm_mem : mIv.mem (mm : ℝ) := by
    unfold RatInterval.mem
    have hmm_eq : (mm : ℝ) = ((ma : ℝ) + (mb : ℝ)) / 2 := by dsimp [mm]; push_cast; ring
    rw [hmm_eq, ← hma_eq, ← hmb_eq]
    exact ⟨by linarith only [hma_le_mb], by linarith only [hma_le_mb]⟩
  have hmm0 : 0 < (mm : ℝ) := by
    have h1 := hmm_mem.1
    linarith only [hmIv_lo_pos, h1, hma_eq]
  have hmm1 : (mm : ℝ) < 1 := by
    have h2 := hmm_mem.2
    linarith only [hmIv_hi_lt1, h2, hmb_eq]
  have hcoeff_c : ∃ bOut : Ball48, bOut.contains (symmF B ρ dv₁ dv₂ m + r) ∧
      (if strict then bIsPos bOut else bIsNonneg bOut) = true := by
    have hsplit : (if strict then bIsPos bDir else bIsNonneg bDir) = true ∨
        (if strict then bIsPos bMvt else bIsNonneg bMvt) = true := by
      cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hor ⊢; exact hor
      · simp only [↓reduceIte, Bool.or_eq_true] at hor ⊢; exact hor
    rcases hsplit with hdir | hmvt
    · have hbDir_ok : bDir.ok = true := by
        cases strict
        · exact bIsNonneg_ok_imp hdir
        · exact bIsPos_ok_imp hdir
      have haDir := bAdd_ok_imp hbDir_ok
      have hF_c := bSymmEvalF_sound B dv₁ dv₂ hTh ht2 hmIv_mem hmIv_dens hm0.le hm1.le haDir.1
      exact ⟨bDir, bAdd_sound hF_c hr_c hbDir_ok, hdir⟩
    · have hbMvt_ok : bMvt.ok = true := by
        cases strict
        · exact bIsNonneg_ok_imp hmvt
        · exact bIsPos_ok_imp hmvt
      have haMvt := bAdd_ok_imp hbMvt_ok
      have haMvtL := bAdd_ok_imp haMvt.1
      have hmMvt := bMul_ok_imp haMvtL.2
      have hsMvt := bSub_ok_imp hmMvt.2
      have hFmm_c := bSymmEvalF_sound B dv₁ dv₂ hTh ht2 (ptRatInterval_mem mm)
        (ptRatInterval_den_ne_zero mm) hmm0.le hmm1.le haMvtL.1
      have h_eta : ∃ η : ℝ, mIv.mem η ∧ 0 < η ∧ η < 1 ∧
          symmF B ρ dv₁ dv₂ m = symmF B ρ dv₁ dv₂ (mm : ℝ) + symmFp B ρ dv₁ dv₂ η * (m - (mm : ℝ)) := by
        rcases lt_trichotomy (mm : ℝ) m with hlt | heq | hgt
        · have hcont : ContinuousOn (symmF B ρ dv₁ dv₂) (Set.Icc (mm : ℝ) m) := fun x hx =>
            (hasDerivAt_symmF B ρ dv₁ dv₂ (lt_of_lt_of_le hmm0 hx.1)
              (lt_of_le_of_lt hx.2 hm1)).continuousAt.continuousWithinAt
          have hderiv : ∀ x ∈ Set.Ioo (mm : ℝ) m,
              HasDerivAt (symmF B ρ dv₁ dv₂) (symmFp B ρ dv₁ dv₂ x) x := fun x hx =>
            hasDerivAt_symmF B ρ dv₁ dv₂ (lt_trans hmm0 hx.1) (lt_trans hx.2 hm1)
          obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (symmF B ρ dv₁ dv₂)
            (symmFp B ρ dv₁ dv₂) hlt hcont hderiv
          refine ⟨η, ⟨le_trans hmm_mem.1 hη.1.le, le_trans hη.2.le hmIv_mem.2⟩,
            lt_trans hmm0 hη.1, lt_trans hη.2 hm1, ?_⟩
          have hne : m - (mm : ℝ) ≠ 0 := by linarith
          rw [hslope, div_mul_cancel₀ _ hne]; ring
        · refine ⟨mm, hmm_mem, hmm0, hmm1, ?_⟩
          rw [heq]; ring
        · have hcont : ContinuousOn (symmF B ρ dv₁ dv₂) (Set.Icc m (mm : ℝ)) := fun x hx =>
            (hasDerivAt_symmF B ρ dv₁ dv₂ (lt_of_lt_of_le hm0 hx.1)
              (lt_of_le_of_lt hx.2 hmm1)).continuousAt.continuousWithinAt
          have hderiv : ∀ x ∈ Set.Ioo m (mm : ℝ),
              HasDerivAt (symmF B ρ dv₁ dv₂) (symmFp B ρ dv₁ dv₂ x) x := fun x hx =>
            hasDerivAt_symmF B ρ dv₁ dv₂ (lt_trans hm0 hx.1) (lt_trans hx.2 hmm1)
          obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (symmF B ρ dv₁ dv₂)
            (symmFp B ρ dv₁ dv₂) hgt hcont hderiv
          refine ⟨η, ⟨le_trans hmIv_mem.1 hη.1.le, le_trans hη.2.le hmm_mem.2⟩,
            lt_trans hm0 hη.1, lt_trans hη.2 hmm1, ?_⟩
          have hne : (mm : ℝ) - m ≠ 0 := by linarith
          have h1 : symmF B ρ dv₁ dv₂ (mm : ℝ) - symmF B ρ dv₁ dv₂ m =
              symmFp B ρ dv₁ dv₂ η * ((mm : ℝ) - m) := by
            rw [hslope, div_mul_cancel₀ _ hne]
          linarith only [h1]
      rcases h_eta with ⟨η, hη_mem, hη0, hη1, hF_eq⟩
      have hFp_c := bSymmEvalFp_sound B dv₁ dv₂ hTh ht2 hη_mem hmIv_dens hη0.le hη1.le
        hms1.1 hms1.2 hmMvt.1
      have hdm_c := bSub_sound (mIv.toBall_sound hmIv_mem hsMvt.1) (bOfRatQ_sound hsMvt.2) hmMvt.2
      have hMvt_c := bAdd_sound (bAdd_sound hFmm_c (bMul_sound hFp_c hdm_c haMvtL.2) haMvt.1)
        hr_c hbMvt_ok
      rw [← hF_eq] at hMvt_c
      exact ⟨bMvt, hMvt_c, hmvt⟩
  rcases hcoeff_c with ⟨bOut, hbOut_c, hbOut_ok⟩
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbOut_ok ⊢
    exact bIsNonneg_sound hbOut_ok hbOut_c
  · simp only [↓reduceIte] at hbOut_ok ⊢
    exact bIsPos_sound hbOut_ok hbOut_c

/-- **(E3') Soundness of `diagQuadCollarSymm_ok`**:
    Produces `BellmanDualCert (evalUBasis B ρ) ρ (m - d) (m + d) strict` across ALL
    `m ∈ mBox`, `d ∈ (0, dMax]`, and `ρ ∈ rBox` with `0 ≤ ρ ≤ ρHi`. -/
theorem diagQuadCollarSymm_sound
    (B : MidRhoBasis) (rBox mBox : RatInterval)
    (dMax ρHi : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tree : SplitTree2DFast)
    (nCSplit nMSplit : Nat) (strict : Bool)
    (hok : diagQuadCollarSymm_ok B rBox mBox dMax ρHi dv₀ dv₁ dv₂ tree nCSplit nMSplit strict = true)
    {ρ m d : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hm_mem : mBox.mem m) (hd0 : 0 < d) (hd_le : d ≤ (dMax : ℝ)) :
    BellmanDualCert (evalUBasis B ρ) ρ (m - d) (m + d) strict := by
  unfold diagQuadCollarSymm_ok at hok
  dsimp only at hok
  obtain ⟨hhdr, hok⟩ := bool_if_not_false hok
  have hd9 := (Bool.and_eq_true _ _).mp hhdr
  have hd8 := (Bool.and_eq_true _ _).mp hd9.1
  have hd7 := (Bool.and_eq_true _ _).mp hd8.1
  have hd6 := (Bool.and_eq_true _ _).mp hd7.1
  have hd5 := (Bool.and_eq_true _ _).mp hd6.1
  have hd4 := (Bool.and_eq_true _ _).mp hd5.1
  have hd3 := (Bool.and_eq_true _ _).mp hd4.1
  have hd2 := (Bool.and_eq_true _ _).mp hd3.1
  have hd1 := (Bool.and_eq_true _ _).mp hd2.1
  have hbds := of_decide_eq_true hd5.2
  have hdMax_pos : (0 : ℝ) < (dMax : ℝ) := by exact_mod_cast hbds.1
  have hml_le_mh : ((mBox.loN : ℚ) / (mBox.loD : ℚ)) ≤ ((mBox.hiN : ℚ) / (mBox.hiD : ℚ)) :=
    hbds.2.1
  have hcLo_pos : (0 : ℝ) < (((mBox.loN : ℚ) / (mBox.loD : ℚ) - dMax : ℚ) : ℝ) := by
    exact_mod_cast hbds.2.2.1
  have hcHi_lt1 : (((mBox.hiN : ℚ) / (mBox.hiD : ℚ) + dMax : ℚ) : ℝ) < 1 := by
    exact_mod_cast hbds.2.2.2.1
  have hρHi0 : (0 : ℝ) ≤ (ρHi : ℝ) := by exact_mod_cast hbds.2.2.2.2.1
  have hρHi1 : (ρHi : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.2.2.2.1
  have hnC : 0 < nCSplit := hbds.2.2.2.2.2.2.1
  have hnM : 0 < nMSplit := hbds.2.2.2.2.2.2.2
  have hρ1 : ρ ≤ 1 := le_trans hρ_le hρHi1
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0], hρ1⟩
  have hp := (Bool.and_eq_true _ _).mp hok
  have ⟨he0A_nn, he0B_nn, he1A_nn, he1B_nn, hfeas_tree⟩ :=
    diagQuadCollar_feas hd0 hd_le hdMax_pos hρ0 hρ_le hρHi0 hρHi1
      hd1.1 hd1.2 hd6.2 hd7.2 hd8.2 hd9.2 hp.1
  set ml : ℚ := (mBox.loN : ℚ) / (mBox.loD : ℚ)
  set mh : ℚ := (mBox.hiN : ℚ) / (mBox.hiD : ℚ)
  set cLo : ℚ := ml - dMax
  set cHi : ℚ := mh + dMax
  have hrSlice_ex : ∃ rIv : RatInterval, rIv.mem ρ ∧
      diagQuadCollarSymm_rSlice_ok B rIv ml mh cLo cHi dMax dv₁ dv₂
        nCSplit nMSplit strict = true :=
    diagQuadCollarSymm_checkR_extract 8 hρ_mem hp.2
  obtain ⟨rIv, hrIv_mem, hrIv_ok⟩ := hrSlice_ex
  unfold diagQuadCollarSymm_rSlice_ok at hrIv_ok
  dsimp only at hrIv_ok
  obtain ⟨hcond2, hmAll_ok⟩ := bool_if_not_false hrIv_ok
  have hct4 := (Bool.and_eq_true _ _).mp hcond2
  have hct3 := (Bool.and_eq_true _ _).mp hct4.1
  have hct2 := (Bool.and_eq_true _ _).mp hct3.1
  have hct1 := (Bool.and_eq_true _ _).mp hct2.1
  have hTh : List.Forall₂ Ball48.contains (B.thetaBall rIv) (B.thetaAt ρ) :=
    thetaEnclosure_sound B rIv hrIv_mem hband hct1.1
  have hH : (bHRho rIv.toBall).contains (hRho ρ) :=
    bHRho_sound (rIv.toBall_sound hrIv_mem hct1.2) hρ_abs hct2.2
  have ht2 : (bEvalUT2 B.powers B.mMax (B.thetaBall rIv) (bHRho rIv.toBall)).contains
      (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) := by
    simpa [MidRhoBasis.powersQ] using bEvalUT2_sound B.powers B.mMax hTh hH hct3.2
  have hcLo_le_hi : cLo ≤ cHi := by dsimp [cLo, cHi]; linarith [hbds.1, hml_le_mh]
  have hm_lo_c : (cLo : ℝ) ≤ m - d := by
    unfold RatInterval.mem at hm_mem
    have h1 : (cLo : ℝ) = (ml : ℝ) - (dMax : ℝ) := by dsimp [cLo]; push_cast; rfl
    have h2 : (ml : ℝ) ≤ m := by dsimp [ml]; push_cast; exact hm_mem.1
    linarith only [h1, h2, hd_le]
  have hm_hi_c : m + d ≤ (cHi : ℝ) := by
    unfold RatInterval.mem at hm_mem
    have h1 : (cHi : ℝ) = (mh : ℝ) + (dMax : ℝ) := by dsimp [cHi]; push_cast; rfl
    have h2 : m ≤ (mh : ℝ) := by dsimp [mh]; push_cast; exact hm_mem.2
    linarith only [h1, h2, hd_le]
  have hm_lo_r : (ml : ℝ) ≤ m := by unfold RatInterval.mem at hm_mem; dsimp [ml]; push_cast; exact hm_mem.1
  have hm_hi_r : m ≤ (mh : ℝ) := by unfold RatInterval.mem at hm_mem; dsimp [mh]; push_cast; exact hm_mem.2
  obtain ⟨j, hj_mem, hmIv_mem⟩ := subRatInterval_covers hnM hml_le_mh hm_lo_r hm_hi_r
  have hm_sub_ok := List.all_eq_true.mp hmAll_ok j hj_mem
  have hms2 := (Bool.and_eq_true _ _).mp hm_sub_ok
  have hms1 := (Bool.and_eq_true _ _).mp hms2.1
  set bTh := B.thetaBall rIv
  set bt2 := bEvalUT2 B.powers B.mMax bTh (bHRho rIv.toBall)
  set bRem := bSymmCollarRem B bTh bt2 cLo cHi dMax dv₁ dv₂ nCSplit
  set mIv := subRatInterval ml mh nMSplit j
  set ma : ℚ := (mIv.loN : ℚ) / (mIv.loD : ℚ)
  set mb : ℚ := (mIv.hiN : ℚ) / (mIv.hiD : ℚ)
  set mm : ℚ := (ma + mb) / 2
  set mmIv := ptRatInterval mm
  set bDir := bAdd (bSymmEvalF B bTh bt2 dv₁ dv₂ mIv) bRem
  set bMvt := bAdd (bAdd (bSymmEvalF B bTh bt2 dv₁ dv₂ mmIv)
    (bMul (bSymmEvalFp B bTh bt2 dv₁ dv₂ mIv) (bSub mIv.toBall (bOfRatQ mm)))) bRem
  have hmIv_dens := subRatInterval_den_ne_zero ml mh nMSplit j
  have hc₀_pos : 0 < m - d := lt_of_lt_of_le hcLo_pos hm_lo_c
  have hc₁_lt1 : m + d < 1 := lt_of_le_of_lt hm_hi_c hcHi_lt1
  have hm0 : 0 < m := by linarith only [hc₀_pos, hd0]
  have hm1 : m < 1 := by linarith only [hc₁_lt1, hd0]
  have hmIv_lo_pos : (0 : ℝ) < (((mIv.loN : ℚ) / (mIv.loD : ℚ) : ℚ) : ℝ) := by
    have hma_ge : cLo ≤ ma := by
      dsimp [ma, mIv, subRatInterval]
      rw [Rat.num_div_den]
      have h0 : 0 ≤ (j : ℚ) / (nMSplit : ℚ) := by positivity
      have h1 : 0 ≤ (mh - ml) * (j : ℚ) / (nMSplit : ℚ) := by
        have := sub_nonneg.mpr hml_le_mh
        positivity
      dsimp [cLo]; linarith [hbds.1]
    have hma_r : (cLo : ℝ) ≤ (ma : ℝ) := by exact_mod_cast hma_ge
    linarith only [hcLo_pos, hma_r]
  have hmIv_hi_lt1 : (((mIv.hiN : ℚ) / (mIv.hiD : ℚ) : ℚ) : ℝ) < 1 := by
    have hmb_le : mb ≤ cHi := by
      dsimp [mb, mIv, subRatInterval]
      rw [Rat.num_div_den]
      have hj1 : ((j + 1 : ℕ) : ℚ) / (nMSplit : ℚ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hnM)]
        exact_mod_cast Nat.succ_le_of_lt (List.mem_range.mp hj_mem)
      have h1 : (mh - ml) * ((j + 1 : ℕ) : ℚ) / (nMSplit : ℚ) ≤ mh - ml := by
        have hdiff : 0 ≤ mh - ml := sub_nonneg.mpr hml_le_mh
        rw [mul_div_assoc]
        exact mul_le_of_le_one_right hdiff hj1
      dsimp [cHi]; linarith [hbds.1]
    have hmb_r : (mb : ℝ) ≤ (cHi : ℝ) := by exact_mod_cast hmb_le
    linarith only [hcHi_lt1, hmb_r]
  have hor : (if strict then bIsPos bDir || bIsPos bMvt else bIsNonneg bDir || bIsNonneg bMvt) = true := hms2.2
  have hbRem_ok : bRem.ok = true := by
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hor
      rcases hor with h | h
      · exact (bAdd_ok_imp (bIsNonneg_ok_imp h)).2
      · exact (bAdd_ok_imp (bIsNonneg_ok_imp h)).2
    · simp only [↓reduceIte, Bool.or_eq_true] at hor
      rcases hor with h | h
      · exact (bAdd_ok_imp (bIsPos_ok_imp h)).2
      · exact (bAdd_ok_imp (bIsPos_ok_imp h)).2
  obtain ⟨r, hr_c, hr_le⟩ := bSymmCollarRem_sound B hd1.1 hd1.2 hd2.2 hTh ht2
    hnC hcLo_pos hcLo_le_hi hcHi_lt1 hd0 hd_le hm_lo_c hm_hi_c hct4.2 hbRem_ok
  have hmargin := diagQuadCollarSymm_margin B dv₁ dv₂ bTh bt2 bRem mIv strict
    hTh ht2 hr_c hmIv_mem hmIv_dens hm0 hm1 hmIv_lo_pos hmIv_hi_lt1 hms1 hor
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd0
  refine bellmanDualCert_of_dualVec7R (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d)
    he0A_nn he0B_nn he1A_nn he1B_nn hfeas_tree ?_
  rw [show ((m - d) + (m + d)) / 2 = m by ring]
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmargin ⊢
    nlinarith only [hr_le, hmargin, hd2_pos]
  · simp only [↓reduceIte] at hmargin ⊢
    nlinarith only [hr_le, hmargin, hd2_pos]

end DiagQuadCollarSymm

end MflConj39MidRhoSound

