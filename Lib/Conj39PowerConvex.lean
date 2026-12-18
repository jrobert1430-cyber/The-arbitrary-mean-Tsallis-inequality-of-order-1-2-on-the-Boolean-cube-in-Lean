/-
  Power-Convexity Shortcut for Conj39 Regime II (`0 < ρ < 1`):
    1. Kernel Power-Mean Bound (`bellmanK_ge_powerMean`):
       `((x^s + y^s) / 2)^(1/s) ≤ bellmanK ρ (x^2) (y^2)` for `s = 2 - ρ^2`, `x, y ≥ 0`.
    2. Power-Convexity & 7-Variable `BellmanDualCert` (`powerConvex_dualCert_exists`,
       `powerConvex_midpoint_le_bellmanK`, `powerConvex_conj39At`):
       `U^s` convexity on `[0, b]` from `U * U'' + (1 - ρ^2) * (U')^2 ≥ 0` on `(0, b)`
       with explicit `(b, a₀, a₁, e₀A, e₀B, e₁A, e₁B) = (0, A, B, A, 0, B, 0)`.
    3. Decidable Scaled-Curvature Checker & Soundness (`powerConvexRect_ok`,
       `powerConvexGrid_ok`, `powerConvexGrid_sound_of_pos`, `powerConvexGrid_sound`):
       exact `Ball48` interval certification of `c^(2 - 2q₀) * (U U'' + (1 - ρ^2) U'²)`
       over rational rectangle grids `[rMin, rMax] × [0, cMax]`.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39MidRhoBase
import Lib.Conj39MidRhoEval
import Lib.Conj39MidRhoU

namespace MflConj39PowerConvex

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval

/-! ### 1. Kernel Power-Mean Bound (`bellmanK_ge_powerMean`) -/

section KernelPowerMean

private lemma sinh_mul_le_mul_sinh {k u : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hu : 0 ≤ u) :
    Real.sinh (k * u) ≤ k * Real.sinh u := by
  let g : ℝ → ℝ := fun x => k * Real.sinh x - Real.sinh (k * x)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ x : ℝ, HasDerivAt g (k * Real.cosh x - k * Real.cosh (k * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => k * Real.sinh y) (k * Real.cosh x) x :=
      (Real.hasDerivAt_sinh x).const_mul k
    have hkx : HasDerivAt (fun y : ℝ => k * y) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have h2 : HasDerivAt (fun y : ℝ => Real.sinh (k * y)) (Real.cosh (k * x) * k) x :=
      (Real.hasDerivAt_sinh (k * x)).comp x hkx
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    change 0 < x at hx
    rw [(hderiv x).deriv]
    have hle_abs : |k * x| ≤ |x| := by
      rw [abs_of_nonneg (mul_nonneg hk0 hx.le), abs_of_nonneg hx.le]
      nlinarith
    have hcosh : Real.cosh (k * x) ≤ Real.cosh x := Real.cosh_le_cosh.mpr hle_abs
    nlinarith
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp [g] at hle
  linarith

private lemma cosh_sq_sub_cosh_sq (a b : ℝ) :
    (Real.cosh a) ^ 2 - (Real.cosh b) ^ 2 = Real.sinh (a + b) * Real.sinh (a - b) := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
  have ha : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have hb : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
  have h2a : Real.exp (a + b) * Real.exp (a - b) = Real.exp a * Real.exp a := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2b : Real.exp (-(a + b)) * Real.exp (a - b) = Real.exp (-b) * Real.exp (-b) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2c : Real.exp (a + b) * Real.exp (-(a - b)) = Real.exp b * Real.exp b := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2d : Real.exp (-(a + b)) * Real.exp (-(a - b)) = Real.exp (-a) * Real.exp (-a) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc ((Real.exp a + Real.exp (-a)) / 2) ^ 2 - ((Real.exp b + Real.exp (-b)) / 2) ^ 2
      = ((Real.exp a * Real.exp a + Real.exp (-a) * Real.exp (-a) + 2 * (Real.exp a * Real.exp (-a))) -
          (Real.exp b * Real.exp b + Real.exp (-b) * Real.exp (-b) + 2 * (Real.exp b * Real.exp (-b)))) / 4 := by
        ring
    _ = ((Real.exp a * Real.exp a + Real.exp (-a) * Real.exp (-a)) -
          (Real.exp b * Real.exp b + Real.exp (-b) * Real.exp (-b))) / 4 := by
        rw [ha, hb]; ring
    _ = ((Real.exp (a + b) * Real.exp (a - b) + Real.exp (-(a + b)) * Real.exp (-(a - b))) -
          (Real.exp (a + b) * Real.exp (-(a - b)) + Real.exp (-(a + b)) * Real.exp (a - b))) / 4 := by
        rw [h2a, h2b, h2c, h2d]
    _ = ((Real.exp (a + b) - Real.exp (-(a + b))) / 2) *
          ((Real.exp (a - b) - Real.exp (-(a - b))) / 2) := by ring

private lemma sqrt_one_add_k_sinh_mul_cosh_ge {k t : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (ht : 0 ≤ t) :
    Real.cosh ((1 + k) * t) ≤
      Real.sqrt (1 + k * (Real.sinh (2 * t)) ^ 2) * Real.cosh ((1 - k) * t) := by
  set S : ℝ := Real.sinh (2 * t)
  set R : ℝ := Real.sqrt (1 + k * S ^ 2)
  have hS_nn : 0 ≤ S := Real.sinh_nonneg_iff.mpr (by linarith)
  have hR_arg : 0 ≤ 1 + k * S ^ 2 := by positivity
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hcosh_nn : 0 ≤ Real.cosh ((1 - k) * t) := (Real.cosh_pos _).le
  have hcosh_ge1 : 1 ≤ Real.cosh ((1 - k) * t) := Real.one_le_cosh _
  have hcosh_sq_ge1 : 1 ≤ (Real.cosh ((1 - k) * t)) ^ 2 := by nlinarith
  have hdiff : (Real.cosh ((1 + k) * t)) ^ 2 - (Real.cosh ((1 - k) * t)) ^ 2 =
      S * Real.sinh (k * (2 * t)) := by
    rw [cosh_sq_sub_cosh_sq]
    have h1 : (1 + k) * t + (1 - k) * t = 2 * t := by ring
    have h2 : (1 + k) * t - (1 - k) * t = k * (2 * t) := by ring
    rw [h1, h2]
  have hsinh_le : Real.sinh (k * (2 * t)) ≤ k * S := sinh_mul_le_mul_sinh hk0 hk1 (by linarith)
  have hbound1 : S * Real.sinh (k * (2 * t)) ≤ k * S ^ 2 := by
    calc S * Real.sinh (k * (2 * t)) ≤ S * (k * S) := mul_le_mul_of_nonneg_left hsinh_le hS_nn
      _ = k * S ^ 2 := by ring
  have hbound2 : k * S ^ 2 ≤ k * S ^ 2 * (Real.cosh ((1 - k) * t)) ^ 2 := by
    have hkS : 0 ≤ k * S ^ 2 := by positivity
    nlinarith
  have hsq : (Real.cosh ((1 + k) * t)) ^ 2 ≤ (R * Real.cosh ((1 - k) * t)) ^ 2 := by
    have hRsq : R ^ 2 = 1 + k * S ^ 2 := Real.sq_sqrt hR_arg
    calc (Real.cosh ((1 + k) * t)) ^ 2
        = (Real.cosh ((1 - k) * t)) ^ 2 + S * Real.sinh (k * (2 * t)) := by linarith [hdiff]
      _ ≤ (Real.cosh ((1 - k) * t)) ^ 2 + k * S ^ 2 * (Real.cosh ((1 - k) * t)) ^ 2 := by linarith
      _ = (1 + k * S ^ 2) * (Real.cosh ((1 - k) * t)) ^ 2 := by ring
      _ = (R * Real.cosh ((1 - k) * t)) ^ 2 := by rw [mul_pow, hRsq]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (Real.cosh_pos _).le, Real.sqrt_sq (mul_nonneg hR_nn hcosh_nn)] at hsqrt
  exact hsqrt

private lemma bellmanK_exp_sq {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let K := bellmanK ρ (Real.exp (-2 * t)) (Real.exp (2 * t))
    0 < K ∧
      K ^ 2 = (Real.cosh (2 * t) + Real.sqrt (1 + (1 - ρ ^ 2) * (Real.sinh (2 * t)) ^ 2)) / 2 := by
  intro K
  set C := Real.cosh (2 * t)
  set S := Real.sinh (2 * t)
  set A := C - ρ * S
  set B := C + ρ * S
  have hCS : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (2 * t)
  have hk_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hAB_eq : A * B = 1 + (1 - ρ ^ 2) * S ^ 2 := by
    dsimp [A, B]; nlinarith [hCS]
  have hAB_pos : 0 < A * B := by rw [hAB_eq]; positivity
  have hA_pos : 0 < A := by
    by_contra hle
    push_neg at hle
    have hB_pos : 0 < B := by
      have hC_pos : 0 < C := Real.cosh_pos _
      dsimp [A, B] at hle ⊢; linarith
    have hneg : A * B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hB_pos.le
    linarith
  have hB_pos : 0 < B := by
    by_contra hle
    push_neg at hle
    have hneg : A * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA_pos.le hle
    linarith
  have hA_eq : ((1 + ρ) / 2) * Real.exp (-2 * t) + ((1 - ρ) / 2) * Real.exp (2 * t) = A := by
    dsimp [A, C, S]
    rw [Real.cosh_eq, Real.sinh_eq, show (-2 * t : ℝ) = -(2 * t) by ring]
    ring
  have hB_eq : ((1 - ρ) / 2) * Real.exp (-2 * t) + ((1 + ρ) / 2) * Real.exp (2 * t) = B := by
    dsimp [B, C, S]
    rw [Real.cosh_eq, Real.sinh_eq, show (-2 * t : ℝ) = -(2 * t) by ring]
    ring
  have hK_eq : K = (Real.sqrt A + Real.sqrt B) / 2 := by
    dsimp [K]
    unfold bellmanK
    rw [hA_eq, hB_eq]
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  refine ⟨by rw [hK_eq]; positivity, ?_⟩
  rw [hK_eq]
  have hsqA : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA_pos.le
  have hsqB : (Real.sqrt B) ^ 2 = B := Real.sq_sqrt hB_pos.le
  have hmul_sqrt : Real.sqrt A * Real.sqrt B = Real.sqrt (1 + (1 - ρ ^ 2) * S ^ 2) := by
    rw [← Real.sqrt_mul hA_pos.le, hAB_eq]
  calc ((Real.sqrt A + Real.sqrt B) / 2) ^ 2
      = ((Real.sqrt A) ^ 2 + (Real.sqrt B) ^ 2 + 2 * (Real.sqrt A * Real.sqrt B)) / 4 := by ring
    _ = (A + B + 2 * Real.sqrt (1 + (1 - ρ ^ 2) * S ^ 2)) / 4 := by rw [hsqA, hsqB, hmul_sqrt]
    _ = (C + Real.sqrt (1 + (1 - ρ ^ 2) * S ^ 2)) / 2 := by dsimp [A, B]; ring

private lemma cosh_rpow_le_bellmanK_exp {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 ≤ t) :
    (Real.cosh ((2 - ρ ^ 2) * t)) ^ (1 / (2 - ρ ^ 2)) ≤
      bellmanK ρ (Real.exp (-2 * t)) (Real.exp (2 * t)) := by
  set k : ℝ := 1 - ρ ^ 2
  set s : ℝ := 1 + k
  have hs_eq : s = 2 - ρ ^ 2 := by dsimp [s, k]; ring
  rw [← hs_eq]
  have hk0 : 0 < k := by dsimp [k]; nlinarith
  have hk1 : k < 1 := by dsimp [k]; nlinarith
  have hs_pos : 0 < s := by dsimp [s]; linarith
  let R : ℝ → ℝ := fun x => Real.sqrt (1 + k * (Real.sinh (2 * x)) ^ 2)
  let G : ℝ → ℝ := fun x => (Real.cosh (2 * x) + R x) / 2
  let F : ℝ → ℝ := fun x => (1 / 2) * Real.log (G x) - (1 / s) * Real.log (Real.cosh (s * x))
  have hR_pos : ∀ x : ℝ, 0 < R x := fun x => by
    dsimp [R]; exact Real.sqrt_pos.mpr (by positivity)
  have hG_pos : ∀ x : ℝ, 0 < G x := fun x => by
    dsimp [G]; have := Real.cosh_pos (2 * x); have := hR_pos x; positivity
  have hR_deriv : ∀ x : ℝ,
      HasDerivAt R (2 * k * Real.sinh (2 * x) * Real.cosh (2 * x) / R x) x := by
    intro x
    have h2x : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hS : HasDerivAt (fun y : ℝ => Real.sinh (2 * y)) (Real.cosh (2 * x) * 2) x :=
      (Real.hasDerivAt_sinh (2 * x)).comp x h2x
    have hS2 : HasDerivAt (fun y : ℝ => (Real.sinh (2 * y)) ^ 2)
        (2 * Real.sinh (2 * x) * (Real.cosh (2 * x) * 2)) x := by
      convert (hasDerivAt_pow 2 (Real.sinh (2 * x))).comp x hS using 1
      · rfl
      · norm_num
    have harg : HasDerivAt (fun y : ℝ => 1 + k * (Real.sinh (2 * y)) ^ 2)
        (k * (2 * Real.sinh (2 * x) * (Real.cosh (2 * x) * 2))) x :=
      (hS2.const_mul k).const_add 1
    have harg_pos : 1 + k * (Real.sinh (2 * x)) ^ 2 ≠ 0 := by positivity
    have hsq := harg.sqrt harg_pos
    refine hsq.congr_deriv ?_
    dsimp [R]
    have hRne : Real.sqrt (1 + k * (Real.sinh (2 * x)) ^ 2) ≠ 0 := (hR_pos x).ne'
    field_simp [hRne]
  have hF_deriv : ∀ x : ℝ,
      HasDerivAt F
        ((Real.sinh (2 * x) + k * Real.sinh (2 * x) * Real.cosh (2 * x) / R x) /
            (Real.cosh (2 * x) + R x) -
          Real.sinh (s * x) / Real.cosh (s * x))
        x := by
    intro x
    have h2x : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hC : HasDerivAt (fun y : ℝ => Real.cosh (2 * y)) (Real.sinh (2 * x) * 2) x :=
      (Real.hasDerivAt_cosh (2 * x)).comp x h2x
    have hG : HasDerivAt G
        ((Real.sinh (2 * x) * 2 + 2 * k * Real.sinh (2 * x) * Real.cosh (2 * x) / R x) / 2) x :=
      (hC.add (hR_deriv x)).div_const 2
    have hlogG := (hG.log (hG_pos x).ne').const_mul (1 / 2)
    have hsx : HasDerivAt (fun y : ℝ => s * y) s x := by
      simpa using (hasDerivAt_id x).const_mul s
    have hCs : HasDerivAt (fun y : ℝ => Real.cosh (s * y)) (Real.sinh (s * x) * s) x :=
      (Real.hasDerivAt_cosh (s * x)).comp x hsx
    have hlogC := (hCs.log (Real.cosh_pos (s * x)).ne').const_mul (1 / s)
    refine (hlogG.sub hlogC).congr_deriv ?_
    have hsne : s ≠ 0 := hs_pos.ne'
    have hCRne : Real.cosh (2 * x) + R x ≠ 0 := by
      have := Real.cosh_pos (2 * x); have := hR_pos x; linarith
    have hCne : Real.cosh (s * x) ≠ 0 := (Real.cosh_pos (s * x)).ne'
    dsimp [G]
    field_simp [hsne, hCRne, hCne]
  have hF_mono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hF_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hF_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    change 0 < x at hx
    rw [(hF_deriv x).deriv]
    set C := Real.cosh (2 * x)
    set S := Real.sinh (2 * x)
    have hS_pos : 0 < S := Real.sinh_pos_iff.mpr (by linarith)
    have hRx_pos : 0 < R x := hR_pos x
    have hCR_pos : 0 < C + R x := by have := Real.cosh_pos (2 * x); linarith
    have hCs_pos : 0 < Real.cosh (s * x) := Real.cosh_pos _
    have hRsq : (R x) ^ 2 = 1 + k * S ^ 2 := Real.sq_sqrt (by positivity)
    have hCS : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (2 * x)
    have hlog_id : (S + k * S * C / R x) / (C + R x) = (C - 1 / R x) / S := by
      have hS2 : S ^ 2 = C ^ 2 - 1 := by linarith [hCS]
      have hid : (S * R x + k * S * C) * S = (C * R x - 1) * (C + R x) := by
        calc (S * R x + k * S * C) * S
            = S ^ 2 * R x + k * C * S ^ 2 := by ring
          _ = (C ^ 2 - 1) * R x + k * C * S ^ 2 := by rw [hS2]
          _ = C ^ 2 * R x - R x + (1 + k * S ^ 2) * C - C := by ring
          _ = C ^ 2 * R x - R x + (R x) ^ 2 * C - C := by rw [hRsq]
          _ = (C * R x - 1) * (C + R x) := by ring
      field_simp [hRx_pos.ne', hCR_pos.ne', hS_pos.ne']
      linarith [hid]
    rw [hlog_id]
    have hsub_cosh : C * Real.cosh (s * x) - S * Real.sinh (s * x) = Real.cosh ((1 - k) * x) := by
      have heq : Real.cosh ((1 - k) * x) = Real.cosh (2 * x - s * x) := by
        congr 1; dsimp [s]; ring
      rw [heq, Real.cosh_sub]
    have hnum_ge : 0 ≤ R x * Real.cosh ((1 - k) * x) - Real.cosh (s * x) := by
      have hge := sqrt_one_add_k_sinh_mul_cosh_ge hk0.le hk1.le hx.le
      dsimp [s, R, S] at hge ⊢
      linarith
    have hquot :
        (C - 1 / R x) / S - Real.sinh (s * x) / Real.cosh (s * x) =
          (R x * Real.cosh ((1 - k) * x) - Real.cosh (s * x)) / (R x * S * Real.cosh (s * x)) := by
      rw [← hsub_cosh]
      field_simp [hRx_pos.ne', hS_pos.ne', hCs_pos.ne']
      ring
    rw [hquot]
    exact div_nonneg hnum_ge (by positivity)
  have hF0 : F 0 = 0 := by
    dsimp [F, G, R]
    norm_num
  have hFt : 0 ≤ F t := by
    have := hF_mono (Set.mem_Ici.mpr le_rfl) ht ht
    linarith [hF0]
  obtain ⟨hK_pos, hK_sq⟩ := bellmanK_exp_sq (t := t) hρ0 hρ1
  have hGt : G t = (bellmanK ρ (Real.exp (-2 * t)) (Real.exp (2 * t))) ^ 2 := by
    dsimp [G, R, k]; exact hK_sq.symm
  have hlog_lhs : Real.log ((Real.cosh (s * t)) ^ (1 / s)) = (1 / s) * Real.log (Real.cosh (s * t)) :=
    Real.log_rpow (Real.cosh_pos _) (1 / s)
  have hlog_rhs : Real.log (bellmanK ρ (Real.exp (-2 * t)) (Real.exp (2 * t))) = (1 / 2) * Real.log (G t) := by
    rw [hGt, Real.log_pow]
    ring
  have hlog_le : Real.log ((Real.cosh (s * t)) ^ (1 / s)) ≤
      Real.log (bellmanK ρ (Real.exp (-2 * t)) (Real.exp (2 * t))) := by
    rw [hlog_lhs, hlog_rhs]
    dsimp [F] at hFt
    linarith
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos (Real.cosh_pos _) _) hK_pos).mp hlog_le

private lemma bellmanK_symm (ρ u v : ℝ) : bellmanK ρ u v = bellmanK ρ v u := by
  unfold bellmanK
  ring_nf

private lemma bellmanK_scale (ρ : ℝ) {m u v : ℝ} (hm : 0 ≤ m) :
    bellmanK ρ (m ^ 2 * u) (m ^ 2 * v) = m * bellmanK ρ u v := by
  unfold bellmanK
  have h1 : ((1 + ρ) / 2) * (m ^ 2 * u) + ((1 - ρ) / 2) * (m ^ 2 * v) =
      m ^ 2 * (((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v) := by ring
  have h2 : ((1 - ρ) / 2) * (m ^ 2 * u) + ((1 + ρ) / 2) * (m ^ 2 * v) =
      m ^ 2 * (((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v) := by ring
  rw [h1, h2, Real.sqrt_mul (sq_nonneg m), Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm]
  ring

private lemma bellmanK_ge_powerMean_pos {ρ x y : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hx : 0 < x) (hy : 0 < y) :
    ((x ^ (2 - ρ ^ 2) + y ^ (2 - ρ ^ 2)) / 2) ^ (1 / (2 - ρ ^ 2)) ≤
      bellmanK ρ (x ^ 2) (y ^ 2) := by
  set s : ℝ := 2 - ρ ^ 2
  have hs_pos : 0 < s := by dsimp [s]; nlinarith
  suffices h : ∀ a b : ℝ, 0 < a → a ≤ b →
      ((a ^ s + b ^ s) / 2) ^ (1 / s) ≤ bellmanK ρ (a ^ 2) (b ^ 2) by
    rcases le_total x y with hxy | hyx
    · exact h x y hx hxy
    · rw [add_comm (x ^ s) (y ^ s), bellmanK_symm]
      exact h y x hy hyx
  intro a b ha hab
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set m : ℝ := Real.sqrt (a * b)
  set t : ℝ := (1 / 2) * Real.log (b / a)
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hba_ge1 : 1 ≤ b / a := (one_le_div ha).mpr hab
  have ht_nn : 0 ≤ t := mul_nonneg (by norm_num) (Real.log_nonneg hba_ge1)
  have hexp_t : Real.exp t = Real.sqrt (b / a) := by
    dsimp [t]
    rw [← Real.log_rpow (div_pos hb ha), Real.exp_log (by positivity), Real.sqrt_eq_rpow]
  have hexp_mt : Real.exp (-t) = Real.sqrt (a / b) := by
    rw [Real.exp_neg, hexp_t, ← Real.sqrt_inv, inv_div]
  have ha_eq : a = m * Real.exp (-t) := by
    rw [hexp_mt]
    dsimp [m]
    rw [← Real.sqrt_mul (mul_pos ha hb).le]
    have hmul : a * b * (a / b) = a ^ 2 := by field_simp [hb.ne']
    rw [hmul, Real.sqrt_sq ha.le]
  have hb_eq : b = m * Real.exp t := by
    rw [hexp_t]
    dsimp [m]
    rw [← Real.sqrt_mul (mul_pos ha hb).le]
    have hmul : a * b * (b / a) = b ^ 2 := by field_simp [ha.ne']
    rw [hmul, Real.sqrt_sq hb.le]
  have hexp_st : (Real.exp t) ^ s = Real.exp (s * t) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]; ring_nf
  have hexp_mst : (Real.exp (-t)) ^ s = Real.exp (-(s * t)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos (-t)), Real.log_exp]; ring_nf
  have ha_s : a ^ s = m ^ s * Real.exp (-(s * t)) := by
    rw [ha_eq, Real.mul_rpow hm_pos.le (Real.exp_pos _).le, hexp_mst]
  have hb_s : b ^ s = m ^ s * Real.exp (s * t) := by
    rw [hb_eq, Real.mul_rpow hm_pos.le (Real.exp_pos _).le, hexp_st]
  have hlhs : ((a ^ s + b ^ s) / 2) ^ (1 / s) = m * (Real.cosh (s * t)) ^ (1 / s) := by
    rw [ha_s, hb_s]
    have hsum : (m ^ s * Real.exp (-(s * t)) + m ^ s * Real.exp (s * t)) / 2 =
        m ^ s * Real.cosh (s * t) := by
      rw [Real.cosh_eq]; ring
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg hm_pos.le s) (Real.cosh_pos _).le,
      ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  have ha_2 : a ^ 2 = m ^ 2 * Real.exp (-2 * t) := by
    rw [ha_eq, mul_pow, ← Real.exp_nat_mul]
    congr 1; congr 1; ring
  have hb_2 : b ^ 2 = m ^ 2 * Real.exp (2 * t) := by
    rw [hb_eq, mul_pow, ← Real.exp_nat_mul]
    congr 1
  have hrhs : bellmanK ρ (a ^ 2) (b ^ 2) =
      m * bellmanK ρ (Real.exp (-2 * t)) (Real.exp (2 * t)) := by
    rw [ha_2, hb_2, bellmanK_scale ρ hm_pos.le]
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left (cosh_rpow_le_bellmanK_exp hρ0 hρ1 ht_nn) hm_pos.le

/-- **Kernel Power-Mean Bound**: for `0 < ρ < 1`, `s = 2 - ρ^2`, and `x, y ≥ 0`,
    `((x^s + y^s) / 2)^(1/s) ≤ bellmanK ρ (x^2) (y^2)`. -/
theorem bellmanK_ge_powerMean {ρ x y : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x ^ (2 - ρ ^ 2) + y ^ (2 - ρ ^ 2)) / 2) ^ (1 / (2 - ρ ^ 2)) ≤
      bellmanK ρ (x ^ 2) (y ^ 2) := by
  set s : ℝ := 2 - ρ ^ 2
  have hs_pos : 0 < s := by dsimp [s]; nlinarith
  have hs_inv_pos : 0 < 1 / s := div_pos one_pos hs_pos
  let f : ℝ × ℝ → ℝ := fun p => ((max p.1 0 ^ s + max p.2 0 ^ s) / 2) ^ (1 / s)
  let g : ℝ × ℝ → ℝ := fun p => bellmanK ρ (p.1 ^ 2) (p.2 ^ 2)
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun p : ℝ × ℝ => max p.1 0 ^ s) :=
      (continuous_fst.max continuous_const).rpow_const (fun _ => Or.inr hs_pos.le)
    have h2 : Continuous (fun p : ℝ × ℝ => max p.2 0 ^ s) :=
      (continuous_snd.max continuous_const).rpow_const (fun _ => Or.inr hs_pos.le)
    exact ((h1.add h2).div_const 2).rpow_const (fun _ => Or.inr hs_inv_pos.le)
  have hg_cont : Continuous g := by
    unfold g bellmanK
    fun_prop
  let seq : ℕ → ℝ × ℝ := fun n => (x + 1 / ((n : ℝ) + 1), y + 1 / ((n : ℝ) + 1))
  have hlim_inv : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_seq : Filter.Tendsto seq Filter.atTop (nhds (x, y)) := by
    refine Filter.Tendsto.prodMk_nhds ?_ ?_
    · simpa using tendsto_const_nhds.add hlim_inv
    · simpa using tendsto_const_nhds.add hlim_inv
  have hle_seq : ∀ n : ℕ, f (seq n) ≤ g (seq n) := by
    intro n
    have hn1 : 0 < x + 1 / ((n : ℝ) + 1) := by positivity
    have hn2 : 0 < y + 1 / ((n : ℝ) + 1) := by positivity
    dsimp [f, g, seq]
    rw [max_eq_left hn1.le, max_eq_left hn2.le]
    exact bellmanK_ge_powerMean_pos hρ0 hρ1 hn1 hn2
  have hle_lim := le_of_tendsto_of_tendsto'
    (hf_cont.continuousAt.tendsto.comp hlim_seq)
    (hg_cont.continuousAt.tendsto.comp hlim_seq)
    hle_seq
  dsimp [f, g] at hle_lim
  rwa [max_eq_left hx, max_eq_left hy] at hle_lim

end KernelPowerMean

/-! ### 2. Power-Convexity & Explicit 7-Variable `BellmanDualCert` -/

section PowerConvexCert

/-- Power-convexity criterion using explicit `HasDerivAt` first and second derivatives on `(0, b)`. -/
theorem rpow_convexOn_of_hasDerivAt2 {U U' U'' : ℝ → ℝ} {ρ b : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 < b)
    (hcont : ContinuousOn U (Set.Icc 0 b))
    (hU_pos : ∀ c ∈ Set.Ioo 0 b, 0 < U c)
    (hU1 : ∀ c ∈ Set.Ioo 0 b, HasDerivAt U (U' c) c)
    (hU2 : ∀ c ∈ Set.Ioo 0 b, HasDerivAt U' (U'' c) c)
    (hcurv : ∀ c ∈ Set.Ioo 0 b, 0 ≤ U c * U'' c + (1 - ρ ^ 2) * (U' c) ^ 2) :
    ConvexOn ℝ (Set.Icc 0 b) (fun c => (U c) ^ (2 - ρ ^ 2)) := by
  set s : ℝ := 2 - ρ ^ 2
  have hs_gt1 : 1 < s := by dsimp [s]; nlinarith
  have hs_pos : 0 < s := by linarith
  let V : ℝ → ℝ := fun c => (U c) ^ s
  let V' : ℝ → ℝ := fun c => s * (U c) ^ (s - 1) * U' c
  let V'' : ℝ → ℝ := fun c =>
    s * ((U c) ^ (s - 2) * (U c * U'' c + (s - 1) * (U' c) ^ 2))
  have hV_cont : ContinuousOn V (Set.Icc 0 b) :=
    hcont.rpow_const fun _ _ => Or.inr hs_pos.le
  have hV1 : ∀ c ∈ interior (Set.Icc 0 b),
      HasDerivWithinAt V (V' c) (interior (Set.Icc 0 b)) c := by
    intro c hc
    rw [interior_Icc] at hc
    have hUc : U c ≠ 0 := (hU_pos c hc).ne'
    have hr := (Real.hasDerivAt_rpow_const (p := s) (Or.inl hUc)).comp c (hU1 c hc)
    exact (hr.congr_deriv (by dsimp [V'])).hasDerivWithinAt
  have hV2 : ∀ c ∈ interior (Set.Icc 0 b),
      HasDerivWithinAt V' (V'' c) (interior (Set.Icc 0 b)) c := by
    intro c hc
    rw [interior_Icc] at hc
    have hUc_pos : 0 < U c := hU_pos c hc
    have hr := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hUc_pos.ne')).comp c (hU1 c hc)
    have hsm := hr.const_mul s
    have hprod := hsm.mul (hU2 c hc)
    refine (hprod.congr_deriv ?_).hasDerivWithinAt
    dsimp [V'']
    have hexp_eq : (s - 1 : ℝ) - 1 = s - 2 := by ring
    have hUrpow : (U c) ^ (s - 1) = (U c) ^ (s - 2) * U c := by
      calc (U c) ^ (s - 1)
          = (U c) ^ ((s - 2) + 1) := by ring_nf
        _ = (U c) ^ (s - 2) * (U c) ^ (1 : ℝ) := Real.rpow_add hUc_pos (s - 2) 1
        _ = (U c) ^ (s - 2) * U c := by rw [Real.rpow_one]
    rw [hexp_eq, hUrpow]
    ring
  have hV2_nn : ∀ c ∈ interior (Set.Icc 0 b), 0 ≤ V'' c := by
    intro c hc
    rw [interior_Icc] at hc
    have hUc_pos : 0 < U c := hU_pos c hc
    have hcurv_c := hcurv c hc
    have hs1 : s - 1 = 1 - ρ ^ 2 := by dsimp [s]; ring
    dsimp [V'']
    rw [hs1]
    exact mul_nonneg hs_pos.le (mul_nonneg (Real.rpow_nonneg hUc_pos.le _) hcurv_c)
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 b) hV_cont hV1 hV2 hV2_nn

/-- Power-convexity of `U^(2 - ρ^2)` on `[0, b]` from `U * U'' + (1 - ρ^2) * (U')^2 ≥ 0`. -/
theorem rpow_convexOn_of_curvature_nonneg {U : ℝ → ℝ} {ρ b : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 < b)
    (hcont : ContinuousOn U (Set.Icc 0 b))
    (hU_pos : ∀ c ∈ Set.Ioo 0 b, 0 < U c)
    (hdiff1 : ∀ c ∈ Set.Ioo 0 b, DifferentiableAt ℝ U c)
    (hdiff2 : ∀ c ∈ Set.Ioo 0 b, DifferentiableAt ℝ (deriv U) c)
    (hcurv : ∀ c ∈ Set.Ioo 0 b, 0 ≤ U c * deriv (deriv U) c + (1 - ρ ^ 2) * (deriv U c) ^ 2) :
    ConvexOn ℝ (Set.Icc 0 b) (fun c => (U c) ^ (2 - ρ ^ 2)) :=
  rpow_convexOn_of_hasDerivAt2 hρ0 hρ1 hb hcont hU_pos
    (fun c hc => (hdiff1 c hc).hasDerivAt)
    (fun c hc => (hdiff2 c hc).hasDerivAt)
    hcurv

/-- Midpoint power-mean bound `U ((c₀ + c₁)/2) ≤ ((U c₀^s + U c₁^s)/2)^(1/s)` from convexity of `U^s`. -/
lemma midpoint_le_powerMean_of_convex {U : ℝ → ℝ} {ρ b c₀ c₁ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hconv : ConvexOn ℝ (Set.Icc 0 b) (fun c => (U c) ^ (2 - ρ ^ 2)))
    (hU_mid_nn : 0 ≤ U ((c₀ + c₁) / 2))
    (hc0_0 : 0 ≤ c₀) (hc01 : c₀ ≤ c₁) (hc1_b : c₁ ≤ b) :
    U ((c₀ + c₁) / 2) ≤
      (((U c₀) ^ (2 - ρ ^ 2) + (U c₁) ^ (2 - ρ ^ 2)) / 2) ^ (1 / (2 - ρ ^ 2)) := by
  set s : ℝ := 2 - ρ ^ 2
  have hs_pos : 0 < s := by dsimp [s]; nlinarith
  have hc0_mem : c₀ ∈ Set.Icc 0 b := ⟨hc0_0, le_trans hc01 hc1_b⟩
  have hc1_mem : c₁ ∈ Set.Icc 0 b := ⟨le_trans hc0_0 hc01, hc1_b⟩
  have hcv := hconv.2 hc0_mem hc1_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • c₀ + (1 / 2 : ℝ) • c₁ = (c₀ + c₁) / 2 := by
    simp only [smul_eq_mul]; ring
  have hrhs_eq : (1 / 2 : ℝ) • (U c₀) ^ s + (1 / 2 : ℝ) • (U c₁) ^ s =
      ((U c₀) ^ s + (U c₁) ^ s) / 2 := by
    simp only [smul_eq_mul]; ring
  rw [hmid_eq, hrhs_eq] at hcv
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hU_mid_nn s) hcv (by positivity : 0 ≤ 1 / s)
  rwa [← Real.rpow_mul hU_mid_nn, mul_one_div_cancel hs_pos.ne', Real.rpow_one] at hrpow

/-- Hölder 2-point bound: for `s > 1`, `X ≥ 0`, `Y > 0`, `M = ((X^s + Y^s)/2)^(1/s)`,
    `A = X^(s-1)/(2*M^(s-1))`, `B = Y^(s-1)/(2*M^(s-1))` satisfy
    `A*x + B*y ≤ ((x^s + y^s)/2)^(1/s)` for all `x, y ≥ 0` and `A*X + B*Y = M`. -/
lemma holder_two_point_bound {s X Y : ℝ} (hs : 1 < s) (hX : 0 ≤ X) (hY : 0 < Y) :
    let M := ((X ^ s + Y ^ s) / 2) ^ (1 / s)
    let A := X ^ (s - 1) / (2 * M ^ (s - 1))
    let B := Y ^ (s - 1) / (2 * M ^ (s - 1))
    0 ≤ A ∧ 0 ≤ B ∧ A * X + B * Y = M ∧
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → A * x + B * y ≤ ((x ^ s + y ^ s) / 2) ^ (1 / s)) := by
  intro M A B
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  have hXY_pos : 0 < (X ^ s + Y ^ s) / 2 := by
    have h1 : 0 ≤ X ^ s := Real.rpow_nonneg hX s
    have h2 : 0 < Y ^ s := Real.rpow_pos_of_pos hY s
    linarith
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hXY_pos (1 / s)
  have hMs : M ^ s = (X ^ s + Y ^ s) / 2 := by
    dsimp [M]
    rw [← Real.rpow_mul hXY_pos.le, one_div_mul_cancel hs_pos.ne', Real.rpow_one]
  have hMs1_pos : 0 < M ^ (s - 1) := Real.rpow_pos_of_pos hM_pos (s - 1)
  have hA_nn : 0 ≤ A := div_nonneg (Real.rpow_nonneg hX (s - 1)) (by positivity)
  have hB_nn : 0 ≤ B := div_nonneg (Real.rpow_nonneg hY.le (s - 1)) (by positivity)
  have hAX_BY : A * X + B * Y = M := by
    have hXs : X ^ (s - 1) * X = X ^ s := by
      rcases eq_or_lt_of_le hX with rfl | hXp
      · rw [mul_zero, Real.zero_rpow hs_pos.ne']
      · calc X ^ (s - 1) * X = X ^ (s - 1) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = X ^ ((s - 1) + 1) := (Real.rpow_add hXp (s - 1) 1).symm
          _ = X ^ s := by ring_nf
    have hYs : Y ^ (s - 1) * Y = Y ^ s := by
      calc Y ^ (s - 1) * Y = Y ^ (s - 1) * Y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = Y ^ ((s - 1) + 1) := (Real.rpow_add hY (s - 1) 1).symm
        _ = Y ^ s := by ring_nf
    have hM_eq : M ^ s = M ^ (s - 1) * M := by
      calc M ^ s = M ^ ((s - 1) + 1) := by ring_nf
        _ = M ^ (s - 1) * M ^ (1 : ℝ) := Real.rpow_add hM_pos (s - 1) 1
        _ = M ^ (s - 1) * M := by rw [Real.rpow_one]
    dsimp [A, B]
    calc X ^ (s - 1) / (2 * M ^ (s - 1)) * X + Y ^ (s - 1) / (2 * M ^ (s - 1)) * Y
        = (X ^ (s - 1) * X + Y ^ (s - 1) * Y) / (2 * M ^ (s - 1)) := by ring
      _ = ((X ^ s + Y ^ s) / 2) / M ^ (s - 1) := by rw [hXs, hYs]; ring
      _ = M ^ s / M ^ (s - 1) := by rw [hMs]
      _ = M := by rw [hM_eq, mul_div_cancel_left₀ _ hMs1_pos.ne']
  refine ⟨hA_nn, hB_nn, hAX_BY, ?_⟩
  intro x y hx hy
  set N : ℝ := ((x ^ s + y ^ s) / 2) ^ (1 / s)
  rcases eq_or_lt_of_le (show 0 ≤ (x ^ s + y ^ s) / 2 by
      have := Real.rpow_nonneg hx s; have := Real.rpow_nonneg hy s; linarith) with h0 | hN_arg
  · have hx_s0 : x ^ s = 0 := by
      have h1 := Real.rpow_nonneg hx s; have h2 := Real.rpow_nonneg hy s; linarith
    have hy_s0 : y ^ s = 0 := by
      have h1 := Real.rpow_nonneg hx s; have h2 := Real.rpow_nonneg hy s; linarith
    have hx0 : x = 0 := by
      by_contra hne
      exact absurd hx_s0 (Real.rpow_pos_of_pos (lt_of_le_of_ne hx (Ne.symm hne)) s).ne'
    have hy0 : y = 0 := by
      by_contra hne
      exact absurd hy_s0 (Real.rpow_pos_of_pos (lt_of_le_of_ne hy (Ne.symm hne)) s).ne'
    subst hx0 hy0
    dsimp [N]
    rw [mul_zero, mul_zero, add_zero]
    exact Real.rpow_nonneg (by positivity) _
  · have hN_pos : 0 < N := Real.rpow_pos_of_pos hN_arg (1 / s)
    have hNs : N ^ s = (x ^ s + y ^ s) / 2 := by
      dsimp [N]
      rw [← Real.rpow_mul hN_arg.le, one_div_mul_cancel hs_pos.ne', Real.rpow_one]
    set q : ℝ := s / (s - 1)
    have hconj : s.HolderConjugate q := by
      refine Real.holderConjugate_iff.mpr ⟨hs, ?_⟩
      dsimp [q]
      field_simp [hs_pos.ne', hs1_pos.ne']
      ring
    have hy1 := Real.young_inequality_of_nonneg (div_nonneg hx hN_pos.le)
      (div_nonneg (Real.rpow_nonneg hX (s - 1)) hMs1_pos.le) hconj
    have hy2 := Real.young_inequality_of_nonneg (div_nonneg hy hN_pos.le)
      (div_nonneg (Real.rpow_nonneg hY.le (s - 1)) hMs1_pos.le) hconj
    have hq_exp : ∀ z : ℝ, 0 ≤ z → (z ^ (s - 1) / M ^ (s - 1)) ^ q = z ^ s / M ^ s := by
      intro z hz
      rw [Real.div_rpow (Real.rpow_nonneg hz (s - 1)) hMs1_pos.le,
        ← Real.rpow_mul hz, ← Real.rpow_mul hM_pos.le]
      have hsq : (s - 1) * q = s := by dsimp [q]; field_simp [hs1_pos.ne']
      rw [hsq]
    rw [hq_exp X hX] at hy1
    rw [hq_exp Y hY.le] at hy2
    rw [Real.div_rpow hx hN_pos.le] at hy1
    rw [Real.div_rpow hy hN_pos.le] at hy2
    have havg : (A * x + B * y) / N =
        ((x / N) * (X ^ (s - 1) / M ^ (s - 1)) + (y / N) * (Y ^ (s - 1) / M ^ (s - 1))) / 2 := by
      dsimp [A, B]; ring
    have hsum_le : (A * x + B * y) / N ≤
        ((x ^ s + y ^ s) / (2 * N ^ s)) / s + ((X ^ s + Y ^ s) / (2 * M ^ s)) / q := by
      rw [havg]
      have hadd := add_le_add hy1 hy2
      calc ((x / N) * (X ^ (s - 1) / M ^ (s - 1)) + (y / N) * (Y ^ (s - 1) / M ^ (s - 1))) / 2
          ≤ ((x ^ s / N ^ s / s + X ^ s / M ^ s / q) + (y ^ s / N ^ s / s + Y ^ s / M ^ s / q)) / 2 := by
            linarith
        _ = ((x ^ s + y ^ s) / (2 * N ^ s)) / s + ((X ^ s + Y ^ s) / (2 * M ^ s)) / q := by ring
    have hr1 : (x ^ s + y ^ s) / (2 * N ^ s) = 1 := by
      have hsum_ne : x ^ s + y ^ s ≠ 0 := by linarith
      rw [hNs]; field_simp [hsum_ne]
    have hr2 : (X ^ s + Y ^ s) / (2 * M ^ s) = 1 := by
      rw [hMs]; field_simp [hXY_pos.ne']
    rw [hr1, hr2, one_div, one_div, hconj.inv_add_inv_eq_one] at hsum_le
    exact (div_le_one hN_pos).mp hsum_le

/-- Construct `BellmanDualCert` from `HasDerivAt` curvature hypothesis on `(0, b)`. -/
theorem powerConvex_dualCert_of_hasDerivAt2 {U U' U'' : ℝ → ℝ} {ρ b c₀ c₁ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 < b)
    (hcont : ContinuousOn U (Set.Icc 0 b))
    (hU_nn : ∀ c ∈ Set.Icc 0 b, 0 ≤ U c)
    (hU_pos : ∀ c ∈ Set.Ioo 0 b, 0 < U c)
    (hUb : 0 < U b)
    (hU1 : ∀ c ∈ Set.Ioo 0 b, HasDerivAt U (U' c) c)
    (hU2 : ∀ c ∈ Set.Ioo 0 b, HasDerivAt U' (U'' c) c)
    (hcurv : ∀ c ∈ Set.Ioo 0 b, 0 ≤ U c * U'' c + (1 - ρ ^ 2) * (U' c) ^ 2)
    (hc0_0 : 0 ≤ c₀) (hc01 : c₀ < c₁) (hc1_b : c₁ ≤ b) :
    BellmanDualCert U ρ c₀ c₁ false := by
  set s : ℝ := 2 - ρ ^ 2
  have hs_gt1 : 1 < s := by dsimp [s]; nlinarith
  have hconv := rpow_convexOn_of_hasDerivAt2 hρ0 hρ1 hb hcont hU_pos hU1 hU2 hcurv
  have hc_mid_mem : (c₀ + c₁) / 2 ∈ Set.Ioo 0 b := ⟨by linarith, by linarith⟩
  have hU_mid_le := midpoint_le_powerMean_of_convex hρ0 hρ1 hconv
    (hU_pos _ hc_mid_mem).le hc0_0 hc01.le hc1_b
  have hX_nn : 0 ≤ U c₀ := hU_nn c₀ ⟨hc0_0, le_trans hc01.le hc1_b⟩
  have hY_pos : 0 < U c₁ := by
    rcases eq_or_lt_of_le hc1_b with rfl | hc1_lt
    · exact hUb
    · exact hU_pos c₁ ⟨lt_of_le_of_lt hc0_0 hc01, hc1_lt⟩
  set M : ℝ := ((U c₀ ^ s + U c₁ ^ s) / 2) ^ (1 / s)
  set A : ℝ := U c₀ ^ (s - 1) / (2 * M ^ (s - 1))
  set B : ℝ := U c₁ ^ (s - 1) / (2 * M ^ (s - 1))
  obtain ⟨hA_nn, hB_nn, hAX_BY, hholder⟩ := holder_two_point_bound hs_gt1 hX_nn hY_pos
  refine ⟨0, A, B, A, 0, B, 0, hA_nn, le_rfl, hB_nn, le_rfl, ?_, ?_⟩
  · intro u v hu0 huv hv1
    have hv0 : 0 ≤ v := le_trans hu0 huv
    have hleft : 0 + A * u + B * v +
        A * (Real.sqrt u - u) + 0 * (Real.sqrt (1 - u) - (1 - u)) +
        B * (Real.sqrt v - v) + 0 * (Real.sqrt (1 - v) - (1 - v)) =
        A * Real.sqrt u + B * Real.sqrt v := by ring
    rw [hleft]
    have h1 := hholder (Real.sqrt u) (Real.sqrt v) (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)
    have h2 := bellmanK_ge_powerMean hρ0 hρ1 (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)
    rw [Real.sq_sqrt hu0, Real.sq_sqrt hv0] at h2
    exact le_trans h1 h2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hright : 0 + A * c₀ + B * c₁ +
        A * (U c₀ - c₀) + 0 * (U (1 - c₀) - (1 - c₀)) +
        B * (U c₁ - c₁) + 0 * (U (1 - c₁) - (1 - c₁)) =
        A * U c₀ + B * U c₁ := by ring
    rw [hright, hAX_BY]
    exact hU_mid_le

/-- **Exact 7-Variable `BellmanDualCert` Witness** from power-convexity curvature `U U'' + (1-ρ²) U'² ≥ 0`. -/
theorem powerConvex_dualCert_exists {U : ℝ → ℝ} {ρ b c₀ c₁ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 < b)
    (hcont : ContinuousOn U (Set.Icc 0 b))
    (hU0 : U 0 = 0)
    (hUb : 0 < U b)
    (hU_pos : ∀ c ∈ Set.Ioo 0 b, 0 < U c)
    (hdiff1 : ∀ c ∈ Set.Ioo 0 b, DifferentiableAt ℝ U c)
    (hdiff2 : ∀ c ∈ Set.Ioo 0 b, DifferentiableAt ℝ (deriv U) c)
    (hcurv : ∀ c ∈ Set.Ioo 0 b, 0 ≤ U c * deriv (deriv U) c + (1 - ρ ^ 2) * (deriv U c) ^ 2)
    (hc0_0 : 0 ≤ c₀) (hc01 : c₀ < c₁) (hc1_b : c₁ ≤ b) :
    BellmanDualCert U ρ c₀ c₁ false := by
  have hU_nn : ∀ c ∈ Set.Icc 0 b, 0 ≤ U c := by
    intro c hc
    rcases eq_or_lt_of_le hc.1 with rfl | hc0
    · linarith [hU0]
    · rcases eq_or_lt_of_le hc.2 with rfl | hcb
      · exact hUb.le
      · exact (hU_pos c ⟨hc0, hcb⟩).le
  exact powerConvex_dualCert_of_hasDerivAt2 hρ0 hρ1 hb hcont hU_nn hU_pos hUb
    (fun c hc => (hdiff1 c hc).hasDerivAt)
    (fun c hc => (hdiff2 c hc).hasDerivAt)
    hcurv hc0_0 hc01 hc1_b

/-- Unpackaged pure-power 2-point Bellman certificate from convexity of `U^(2 - ρ^2)` on `[0, b]`. -/
theorem powerConvex_purePower_of_convexOn {U : ℝ → ℝ} {ρ b c₀ c₁ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hconv : ConvexOn ℝ (Set.Icc 0 b) (fun c => (U c) ^ (2 - ρ ^ 2)))
    (hU_mid_nn : 0 ≤ U ((c₀ + c₁) / 2))
    (hX_nn : 0 ≤ U c₀) (hY_pos : 0 < U c₁)
    (hc0_0 : 0 ≤ c₀) (hc01 : c₀ < c₁) (hc1_b : c₁ ≤ b) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        A * Real.sqrt u + B * Real.sqrt v ≤ bellmanK ρ u v) ∧
      U ((c₀ + c₁) / 2) ≤ A * U c₀ + B * U c₁ := by
  set s : ℝ := 2 - ρ ^ 2
  have hs_gt1 : 1 < s := by dsimp [s]; nlinarith
  have hU_mid_le := midpoint_le_powerMean_of_convex hρ0 hρ1 hconv hU_mid_nn hc0_0 hc01.le hc1_b
  set M : ℝ := ((U c₀ ^ s + U c₁ ^ s) / 2) ^ (1 / s)
  set A : ℝ := U c₀ ^ (s - 1) / (2 * M ^ (s - 1))
  set B : ℝ := U c₁ ^ (s - 1) / (2 * M ^ (s - 1))
  obtain ⟨hA_nn, hB_nn, hAX_BY, hholder⟩ := holder_two_point_bound hs_gt1 hX_nn hY_pos
  refine ⟨A, B, hA_nn, hB_nn, ?_, ?_⟩
  · intro u v hu0 huv _
    have h1 := hholder (Real.sqrt u) (Real.sqrt v) (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)
    have h2 := bellmanK_ge_powerMean hρ0 hρ1 (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)
    rw [Real.sq_sqrt hu0, Real.sq_sqrt (le_trans hu0 huv)] at h2
    exact le_trans h1 h2
  · rw [hAX_BY]
    exact hU_mid_le

/-- Unpackaged pure-power 2-point Bellman certificate from curvature `U U'' + (1-ρ²) U'² ≥ 0`. -/
theorem powerConvex_purePower_exists {U : ℝ → ℝ} {ρ b c₀ c₁ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 < b)
    (hcont : ContinuousOn U (Set.Icc 0 b))
    (hU0 : U 0 = 0)
    (hUb : 0 < U b)
    (hU_pos : ∀ c ∈ Set.Ioo 0 b, 0 < U c)
    (hdiff1 : ∀ c ∈ Set.Ioo 0 b, DifferentiableAt ℝ U c)
    (hdiff2 : ∀ c ∈ Set.Ioo 0 b, DifferentiableAt ℝ (deriv U) c)
    (hcurv : ∀ c ∈ Set.Ioo 0 b, 0 ≤ U c * deriv (deriv U) c + (1 - ρ ^ 2) * (deriv U c) ^ 2)
    (hc0_0 : 0 ≤ c₀) (hc01 : c₀ < c₁) (hc1_b : c₁ ≤ b) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        A * Real.sqrt u + B * Real.sqrt v ≤ bellmanK ρ u v) ∧
      U ((c₀ + c₁) / 2) ≤ A * U c₀ + B * U c₁ := by
  have hconv := rpow_convexOn_of_curvature_nonneg hρ0 hρ1 hb hcont hU_pos hdiff1 hdiff2 hcurv
  have hc_mid_mem : (c₀ + c₁) / 2 ∈ Set.Ioo 0 b := ⟨by linarith, by linarith⟩
  have hX_nn : 0 ≤ U c₀ := by
    rcases eq_or_lt_of_le hc0_0 with rfl | hc0_pos
    · linarith [hU0]
    · exact (hU_pos c₀ ⟨hc0_pos, lt_of_lt_of_le hc01 hc1_b⟩).le
  have hY_pos : 0 < U c₁ := by
    rcases eq_or_lt_of_le hc1_b with rfl | hc1_lt
    · exact hUb
    · exact hU_pos c₁ ⟨lt_of_le_of_lt hc0_0 hc01, hc1_lt⟩
  exact powerConvex_purePower_of_convexOn hρ0 hρ1 hconv
    (hU_pos _ hc_mid_mem).le hX_nn hY_pos hc0_0 hc01 hc1_b

/-- Specialized pure-power 2-point Bellman certificate for `P(c) = K * (c / δ) ^ q`
    with `K > 0`, `δ > 0`, `q ≥ 1 / (2 - ρ^2)`. -/
theorem purePower_bellman_exists {ρ K δ q c₀ c₁ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hK : 0 < K) (hδ : 0 < δ) (hq : 1 / (2 - ρ ^ 2) ≤ q)
    (hc0 : 0 ≤ c₀) (hc01 : c₀ < c₁) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        A * Real.sqrt u + B * Real.sqrt v ≤ bellmanK ρ u v) ∧
      K * (((c₀ + c₁) / 2) / δ) ^ q ≤
        A * (K * (c₀ / δ) ^ q) + B * (K * (c₁ / δ) ^ q) := by
  let P : ℝ → ℝ := fun c => K * (c / δ) ^ q
  set s : ℝ := 2 - ρ ^ 2
  have hs_pos : 0 < s := by dsimp [s]; nlinarith
  have hqs : 1 ≤ q * s := by
    have h1 := (div_le_iff₀ hs_pos).mp hq
    linarith
  have hpow_eq : ∀ c : ℝ, 0 ≤ c → (P c) ^ s = K ^ s * (c / δ) ^ (q * s) := fun c hc => by
    have hcd : 0 ≤ c / δ := div_nonneg hc hδ.le
    dsimp [P]
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg hcd q), ← Real.rpow_mul hcd]
  have hconv_base := convexOn_rpow hqs
  have hconv : ConvexOn ℝ (Set.Icc 0 c₁) (fun c => (P c) ^ s) := by
    refine ⟨convex_Icc 0 c₁, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx0 : 0 ≤ x := hx.1
    have hy0 : 0 ≤ y := hy.1
    have hxy0 : 0 ≤ a • x + b • y := by
      simp only [smul_eq_mul]
      nlinarith
    dsimp only
    rw [hpow_eq x hx0, hpow_eq y hy0, hpow_eq (a • x + b • y) hxy0]
    have hpt := hconv_base.2 (show x / δ ∈ Set.Ici 0 from div_nonneg hx0 hδ.le)
      (show y / δ ∈ Set.Ici 0 from div_nonneg hy0 hδ.le) ha hb hab
    have hsmul : a • (x / δ) + b • (y / δ) = (a • x + b • y) / δ := by
      simp only [smul_eq_mul]; ring
    rw [hsmul] at hpt
    have hmul := mul_le_mul_of_nonneg_left hpt (Real.rpow_nonneg hK.le s)
    calc K ^ s * ((a • x + b • y) / δ) ^ (q * s)
        ≤ K ^ s * (a • (x / δ) ^ (q * s) + b • (y / δ) ^ (q * s)) := hmul
      _ = a • (K ^ s * (x / δ) ^ (q * s)) + b • (K ^ s * (y / δ) ^ (q * s)) := by
          simp only [smul_eq_mul]; ring
  have hP_nn : ∀ c : ℝ, 0 ≤ c → 0 ≤ P c := fun c hc =>
    mul_nonneg hK.le (Real.rpow_nonneg (div_nonneg hc hδ.le) q)
  have hc1_pos : 0 < c₁ := lt_of_le_of_lt hc0 hc01
  have hP_c1 : 0 < P c₁ :=
    mul_pos hK (Real.rpow_pos_of_pos (div_pos hc1_pos hδ) q)
  exact powerConvex_purePower_of_convexOn (U := P) hρ0 hρ1 hconv
    (hP_nn _ (by linarith)) (hP_nn _ hc0) hP_c1 hc0 hc01 le_rfl

/-- Direct pointwise midpoint bound `U ((c₀ + c₁)/2) ≤ bellmanK ρ ((U c₀)^2) ((U c₁)^2)`. -/
theorem powerConvex_midpoint_le_bellmanK {U : ℝ → ℝ} {ρ b c₀ c₁ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 < b)
    (hcont : ContinuousOn U (Set.Icc 0 b))
    (hU0 : U 0 = 0)
    (hUb : 0 < U b)
    (hU_pos : ∀ c ∈ Set.Ioo 0 b, 0 < U c)
    (hdiff1 : ∀ c ∈ Set.Ioo 0 b, DifferentiableAt ℝ U c)
    (hdiff2 : ∀ c ∈ Set.Ioo 0 b, DifferentiableAt ℝ (deriv U) c)
    (hcurv : ∀ c ∈ Set.Ioo 0 b, 0 ≤ U c * deriv (deriv U) c + (1 - ρ ^ 2) * (deriv U c) ^ 2)
    (hc0_0 : 0 ≤ c₀) (hc01 : c₀ < c₁) (hc1_b : c₁ ≤ b) :
    U ((c₀ + c₁) / 2) ≤ bellmanK ρ (U c₀ ^ 2) (U c₁ ^ 2) := by
  have hconv := rpow_convexOn_of_curvature_nonneg hρ0 hρ1 hb hcont hU_pos hdiff1 hdiff2 hcurv
  have hc_mid_mem : (c₀ + c₁) / 2 ∈ Set.Ioo 0 b := ⟨by linarith, by linarith⟩
  have hmid := midpoint_le_powerMean_of_convex hρ0 hρ1 hconv (hU_pos _ hc_mid_mem).le hc0_0 hc01.le hc1_b
  have hX_nn : 0 ≤ U c₀ := by
    rcases eq_or_lt_of_le hc0_0 with rfl | hc0_pos
    · linarith [hU0]
    · exact (hU_pos c₀ ⟨hc0_pos, lt_of_lt_of_le hc01 hc1_b⟩).le
  have hY_nn : 0 ≤ U c₁ := by
    rcases eq_or_lt_of_le hc1_b with rfl | hc1_lt
    · exact hUb.le
    · exact (hU_pos c₁ ⟨lt_of_le_of_lt hc0_0 hc01, hc1_lt⟩).le
  exact le_trans hmid (bellmanK_ge_powerMean hρ0 hρ1 hX_nn hY_nn)

/-- Full `Conj39At n ρ` assembly combining power-convexity on `[0, b]` with outer `BellmanDualCert`s. -/
theorem powerConvex_conj39At {U : ℝ → ℝ} {ρ b : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 < b)
    (hU0 : U 0 = 0) (hU1 : U 1 ≤ 1) (hU_half : U (1 / 2) = hRho ρ)
    (hU_1d : ∀ c : ℝ, 0 < c → c < 1 → c ≠ 1 / 2 →
      Real.sqrt c + Real.sqrt (1 - c) - Real.sqrt 2 + (2 * hRho ρ - 1) <
        U c + U (1 - c) - 1)
    (hcont : ContinuousOn U (Set.Icc 0 b))
    (hUb : 0 < U b)
    (hU_pos : ∀ c ∈ Set.Ioo 0 b, 0 < U c)
    (hdiff1 : ∀ c ∈ Set.Ioo 0 b, DifferentiableAt ℝ U c)
    (hdiff2 : ∀ c ∈ Set.Ioo 0 b, DifferentiableAt ℝ (deriv U) c)
    (hcurv : ∀ c ∈ Set.Ioo 0 b, 0 ≤ U c * deriv (deriv U) c + (1 - ρ ^ 2) * (deriv U c) ^ 2)
    (hOuter : ∀ c₀ c₁ : ℝ, 0 ≤ c₀ → c₀ < c₁ → c₁ ≤ 1 → ¬(c₀ = 0 ∧ c₁ = 1) → b < c₁ →
      BellmanDualCert U ρ c₀ c₁ false)
    (hBellman_bal : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 / 2 →
      BellmanDualCert U ρ c₀ (1 - c₀) true)
    {n : ℕ} (hn : 1 ≤ n) :
    MflConj39.Conj39At n ρ := by
  refine conj39At_of_bellmanDual hρ0 hρ1 (le_of_eq hU0) hU1 hU_half hU_1d ?_ hBellman_bal hn
  intro c₀ c₁ hc0_0 hc01 hc1_1 hne
  rcases le_or_gt c₁ b with hc1_b | hb_c1
  · exact powerConvex_dualCert_exists hρ0 hρ1 hb hcont hU0 hUb hU_pos hdiff1 hdiff2 hcurv
      hc0_0 hc01 hc1_b
  · exact hOuter c₀ c₁ hc0_0 hc01 hc1_1 hne hb_c1

end PowerConvexCert

/-! ### 3. Decidable Scaled-Curvature Checker & Soundness -/

section ScaledCurvatureChecker

@[inline] private def bOfRatQ' (q : ℚ) : Ball48 := bOfRat q.num q.den

private lemma bOfRatQ'_sound {q : ℚ} (hok : (bOfRatQ' q).ok = true) :
    (bOfRatQ' q).contains (q : ℝ) :=
  bOfRat_rat_sound q hok

/-- Polynomial helpers in `Int` (coefficient list `[a₀, a₁, ...] = ∑ a_k c^k`). -/
def polyAddInt : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAddInt xs ys

def polySubInt : List Int → List Int → List Int
  | [], ys => ys.map (-·)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: polySubInt xs ys

def polyScaleInt (k : Int) : List Int → List Int := List.map (k * ·)

def polyShiftInt (xs : List Int) : List Int := 0 :: xs

noncomputable def evalPolyInt : List Int → ℝ → ℝ
  | [], _ => 0
  | a :: rest, c => (a : ℝ) + c * evalPolyInt rest c

private lemma evalPolyInt_map_neg (ys : List Int) (c : ℝ) :
    evalPolyInt (ys.map (-·)) c = -evalPolyInt ys c := by
  induction ys with
  | nil => simp [evalPolyInt]
  | cons y ys ih =>
    simp only [List.map_cons, evalPolyInt, Int.cast_neg, ih]
    ring

private lemma evalPolyInt_polySub (xs ys : List Int) (c : ℝ) :
    evalPolyInt (polySubInt xs ys) c = evalPolyInt xs c - evalPolyInt ys c := by
  induction xs generalizing ys with
  | nil => simp [polySubInt, evalPolyInt, evalPolyInt_map_neg]
  | cons x xs ih =>
    cases ys with
    | nil => simp [polySubInt, evalPolyInt]
    | cons y ys =>
      simp only [polySubInt, evalPolyInt, Int.cast_sub, ih]
      ring

private lemma evalPolyInt_polyScale (k : Int) (xs : List Int) (c : ℝ) :
    evalPolyInt (polyScaleInt k xs) c = (k : ℝ) * evalPolyInt xs c := by
  induction xs with
  | nil => simp [polyScaleInt, evalPolyInt]
  | cons x xs ih =>
    unfold polyScaleInt at *
    simp only [List.map_cons, evalPolyInt, Int.cast_mul]
    rw [ih]
    ring

/-- Polynomial coefficients of `(T_m(1 - 2c), T_{m+1}(1 - 2c))` in powers of `c`. -/
def chebShiftPair : Nat → List Int × List Int
  | 0 => ([1], [1, -2])
  | n + 1 =>
    let (prev, cur) := chebShiftPair n
    let next := polySubInt (polySubInt (polyScaleInt 2 cur) (polyShiftInt (polyScaleInt 4 cur))) prev
    (cur, next)

def chebShiftPoly (m : Nat) : List Int := (chebShiftPair m).1

private lemma evalPolyInt_chebShiftPair (n : Nat) (c : ℝ) :
    evalPolyInt (chebShiftPair n).1 c = chebT n (1 - 2 * c) ∧
      evalPolyInt (chebShiftPair n).2 c = chebT (n + 1) (1 - 2 * c) := by
  induction n with
  | zero =>
    simp only [chebShiftPair, evalPolyInt, chebT]
    constructor <;> ring
  | succ n ih =>
    dsimp only [chebShiftPair]
    refine ⟨ih.2, ?_⟩
    rw [evalPolyInt_polySub, evalPolyInt_polySub, evalPolyInt_polyScale]
    change (2 : ℝ) * evalPolyInt (chebShiftPair n).2 c -
        ((0 : Int) + c * evalPolyInt (polyScaleInt 4 (chebShiftPair n).2) c) -
        evalPolyInt (chebShiftPair n).1 c =
      chebT (n + 2) (1 - 2 * c)
    rw [evalPolyInt_polyScale, ih.1, ih.2]
    change (2 : ℝ) * chebT (n + 1) (1 - 2 * c) -
        ((0 : ℝ) + c * (4 * chebT (n + 1) (1 - 2 * c))) - chebT n (1 - 2 * c) =
      2 * (1 - 2 * c) * chebT (n + 1) (1 - 2 * c) - chebT n (1 - 2 * c)
    ring

private lemma evalPolyInt_chebShiftPoly (m : Nat) (c : ℝ) :
    evalPolyInt (chebShiftPoly m) c = chebT m (1 - 2 * c) :=
  (evalPolyInt_chebShiftPair m c).1

private lemma evalPolyInt_eq_degSum (cs : List Int) (k0 : Nat) (c : ℝ) :
    c ^ k0 * evalPolyInt cs c =
      ((((List.range cs.length).map (· + k0)).zip cs).map (fun p : Nat × Int => (p.2 : ℝ) * c ^ p.1)).sum := by
  induction cs generalizing k0 with
  | nil => simp [evalPolyInt]
  | cons a rest ih =>
    simp only [evalPolyInt, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, Nat.zero_add, List.zip_cons_cons, List.sum_cons]
    have hshift : ((List.range rest.length).map ((fun x => x + k0) ∘ Nat.succ)) =
        (List.range rest.length).map (· + (k0 + 1)) := by
      apply List.map_congr_left
      intro x _; simp [Function.comp]; omega
    rw [hshift, ← ih (k0 + 1), mul_add, ← mul_assoc, ← pow_succ]
    ring

/-- Add `(n, b)` into a list of `(expNum, coeff)` terms, merging matching exponents. -/
def addScaledBallTerm (n : Nat) (b : Ball48) : List (Nat × Ball48) → List (Nat × Ball48)
  | [] => [(n, b)]
  | (m, c) :: rest => if m == n then (m, bAdd c b) :: rest else (m, c) :: addScaledBallTerm n b rest

def addScaledRealTerm (n : Nat) (a : ℝ) : List (Nat × ℝ) → List (Nat × ℝ)
  | [] => [(n, a)]
  | (m, c) :: rest => if m == n then (m, c + a) :: rest else (m, c) :: addScaledRealTerm n a rest

def TermsContains (bTerms : List (Nat × Ball48)) (rTerms : List (Nat × ℝ)) : Prop :=
  List.Forall₂ (fun pb pr => pb.1 = pr.1 ∧ pb.2.contains pr.2) bTerms rTerms

noncomputable def evalScaledTerms (D : Nat) (terms : List (Nat × ℝ)) (c : ℝ) : ℝ :=
  (terms.map fun p => p.2 * c ^ ((p.1 : ℝ) / (2 : ℝ) ^ D)).sum

noncomputable def evalScaledTerms' (D : Nat) (terms : List (Nat × ℝ)) (c : ℝ) : ℝ :=
  (terms.map fun p => p.2 * ((p.1 : ℝ) / (2 : ℝ) ^ D) * c ^ ((p.1 : ℝ) / (2 : ℝ) ^ D - 1)).sum

noncomputable def evalScaledTerms'' (D : Nat) (terms : List (Nat × ℝ)) (c : ℝ) : ℝ :=
  (terms.map fun p => p.2 * (((p.1 : ℝ) / (2 : ℝ) ^ D) * ((p.1 : ℝ) / (2 : ℝ) ^ D - 1)) *
    c ^ ((p.1 : ℝ) / (2 : ℝ) ^ D - 2)).sum

private lemma addScaledBallTerm_ok_imp {n : Nat} {b : Ball48} {l : List (Nat × Ball48)}
    (hok : (addScaledBallTerm n b l).all (·.2.ok) = true) :
    b.ok = true ∧ l.all (·.2.ok) = true := by
  induction l with
  | nil =>
    simp [addScaledBallTerm] at hok
    exact ⟨hok, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    unfold addScaledBallTerm at hok
    by_cases hmn : (m == n) = true
    · simp only [hmn, ↓reduceIte, List.all_cons, Bool.and_eq_true] at hok ⊢
      have hadd := bAdd_ok_imp hok.1
      exact ⟨hadd.2, ⟨hadd.1, hok.2⟩⟩
    · have hmnf : (m == n) = false := Bool.eq_false_iff.mpr hmn
      simp only [hmnf, Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.and_eq_true] at hok ⊢
      have iht := ih hok.2
      exact ⟨iht.1, ⟨hok.1, iht.2⟩⟩

private lemma addScaledBallTerm_sound {n : Nat} {b : Ball48} {a : ℝ}
    (hb : b.contains a) {bTerms : List (Nat × Ball48)} {rTerms : List (Nat × ℝ)}
    (ht : TermsContains bTerms rTerms)
    (hok : (addScaledBallTerm n b bTerms).all (·.2.ok) = true) :
    TermsContains (addScaledBallTerm n b bTerms) (addScaledRealTerm n a rTerms) := by
  induction ht with
  | nil =>
    simp only [addScaledBallTerm, addScaledRealTerm]
    exact List.Forall₂.cons ⟨rfl, hb⟩ List.Forall₂.nil
  | @cons pb pr btl rtl hhd htl ih =>
    rcases pb with ⟨m, c⟩
    rcases pr with ⟨m', c'⟩
    dsimp only at hhd
    rcases hhd with ⟨rfl, hc⟩
    unfold addScaledBallTerm at hok ⊢
    unfold addScaledRealTerm
    by_cases hmn : (m == n) = true
    · simp only [hmn, ↓reduceIte, List.all_cons, Bool.and_eq_true] at hok ⊢
      exact List.Forall₂.cons ⟨rfl, bAdd_sound hc hb hok.1⟩ htl
    · have hmnf : (m == n) = false := Bool.eq_false_iff.mpr hmn
      simp only [hmnf, Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.and_eq_true] at hok ⊢
      exact List.Forall₂.cons ⟨rfl, hc⟩ (ih hok.2)

private lemma evalScaledTerms_add (D n : Nat) (a : ℝ) (terms : List (Nat × ℝ)) (c : ℝ) :
    evalScaledTerms D (addScaledRealTerm n a terms) c =
      evalScaledTerms D terms c + a * c ^ ((n : ℝ) / (2 : ℝ) ^ D) := by
  induction terms with
  | nil => simp [evalScaledTerms, addScaledRealTerm]
  | cons hd tl ih =>
    rcases hd with ⟨m, b⟩
    unfold addScaledRealTerm
    by_cases hmn : (m == n) = true
    · have heq : m = n := beq_iff_eq.mp hmn
      subst heq
      simp only [hmn, ↓reduceIte, evalScaledTerms, List.map_cons, List.sum_cons]
      ring
    · have hmnf : (m == n) = false := Bool.eq_false_iff.mpr hmn
      simp only [hmnf, Bool.false_eq_true, ↓reduceIte, evalScaledTerms, List.map_cons, List.sum_cons] at ih ⊢
      linarith

/-- Build scaled `Ball48` power expansion `(D, uTerms)` of `evalU` given `bTh`, `bt2`. -/
def uScaledBallTerms (powers : List (Nat × Nat)) (mMax : Nat)
    (bTh : List Ball48) (bt2 : Ball48) : Nat × List (Nat × Ball48) :=
  let D := powers.foldl (fun acc p => Nat.max acc p.2) 0
  let pow2D := 2 ^ D
  let t0 : List (Nat × Ball48) := [(pow2D, bAdd b1 bt2), (2 * pow2D, bNeg bt2)]
  let t1 := (powers.zip bTh).foldl (fun acc pt =>
    let n := pt.1.1 * (2 ^ (D - pt.1.2))
    addScaledBallTerm pow2D (bNeg pt.2) (addScaledBallTerm n pt.2 acc)) t0
  let chIdx := ((List.range mMax).map (· + 1)).zip (bTh.drop powers.length)
  let t2 := chIdx.foldl (fun acc mt =>
    let cs := chebShiftPoly mt.1
    ((List.range cs.length).zip cs).foldl (fun acc2 ka =>
      let coeff := bMul mt.2 (bOfRatQ' (ka.2 : ℚ))
      let e1 := (ka.1 + 1) * pow2D
      let e2 := (ka.1 + 2) * pow2D
      addScaledBallTerm e2 (bNeg coeff) (addScaledBallTerm e1 coeff acc2)) acc) t1
  (D, t2)

noncomputable def uScaledRealTerms (powers : List (Nat × Nat)) (mMax : Nat)
    (rTh : List ℝ) (t2Val : ℝ) : Nat × List (Nat × ℝ) :=
  let D := powers.foldl (fun acc p => Nat.max acc p.2) 0
  let pow2D := 2 ^ D
  let t0 : List (Nat × ℝ) := [(pow2D, 1 + t2Val), (2 * pow2D, -t2Val)]
  let t1 := (powers.zip rTh).foldl (fun acc pt =>
    let n := pt.1.1 * (2 ^ (D - pt.1.2))
    addScaledRealTerm pow2D (-pt.2) (addScaledRealTerm n pt.2 acc)) t0
  let chIdx := ((List.range mMax).map (· + 1)).zip (rTh.drop powers.length)
  let t2 := chIdx.foldl (fun acc mt =>
    let cs := chebShiftPoly mt.1
    ((List.range cs.length).zip cs).foldl (fun acc2 ka =>
      let coeff := mt.2 * (ka.2 : ℝ)
      let e1 := (ka.1 + 1) * pow2D
      let e2 := (ka.1 + 2) * pow2D
      addScaledRealTerm e2 (-coeff) (addScaledRealTerm e1 coeff acc2)) acc) t1
  (D, t2)

private lemma foldl_max_ge (l : List (Nat × Nat)) (acc : Nat) :
    acc ≤ l.foldl (fun a p => Nat.max a p.2) acc ∧
      ∀ p ∈ l, p.2 ≤ l.foldl (fun a p => Nat.max a p.2) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    have ih' := ih (Nat.max acc hd.2)
    refine ⟨le_trans (Nat.le_max_left _ _) ih'.1, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · exact le_trans (Nat.le_max_right _ _) ih'.1
    · exact ih'.2 p htl

private lemma uScaledTerms_evalU_eq (powers : List (Nat × Nat)) (mMax : Nat)
    (rTh : List ℝ) (hVal : ℝ) {c : ℝ} (hc : 0 < c) :
    evalScaledTerms (uScaledRealTerms powers mMax rTh (evalUT2 (powers.map dyadicToRat) mMax rTh hVal)).1
      (uScaledRealTerms powers mMax rTh (evalUT2 (powers.map dyadicToRat) mMax rTh hVal)).2 c =
      evalU (powers.map dyadicToRat) mMax rTh hVal c := by
  set D := powers.foldl (fun acc p => Nat.max acc p.2) 0
  set pow2D := 2 ^ D
  set t2Val := evalUT2 (powers.map dyadicToRat) mMax rTh hVal
  have hD_le : ∀ p ∈ powers, p.2 ≤ D := fun p hp => (foldl_max_ge powers 0).2 p hp
  have hpow2D_pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have hc_pow1 : c ^ ((pow2D : ℝ) / (2 : ℝ) ^ D) = c := by
    have hdiv : ((pow2D : ℝ) / (2 : ℝ) ^ D) = 1 := by
      dsimp [pow2D]; push_cast; exact div_self hpow2D_pos.ne'
    rw [hdiv, Real.rpow_one]
  have hc_pow2 : c ^ (((2 * pow2D : Nat) : ℝ) / (2 : ℝ) ^ D) = c ^ 2 := by
    have hdiv : (((2 * pow2D : Nat) : ℝ) / (2 : ℝ) ^ D) = 2 := by
      dsimp [pow2D]; push_cast; field_simp [hpow2D_pos.ne']
    rw [hdiv, Real.rpow_two]
  have hc_powN : ∀ k : Nat, c ^ (((k * pow2D : Nat) : ℝ) / (2 : ℝ) ^ D) = c ^ k := by
    intro k
    have hdiv : (((k * pow2D : Nat) : ℝ) / (2 : ℝ) ^ D) = (k : ℝ) := by
      dsimp [pow2D]; push_cast; field_simp [hpow2D_pos.ne']
    rw [hdiv, Real.rpow_natCast]
  have ht0_eq : evalScaledTerms D [(pow2D, 1 + t2Val), (2 * pow2D, -t2Val)] c =
      c + t2Val * (c * (1 - c)) := by
    simp only [evalScaledTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hc_pow1, hc_pow2]
    ring
  have hfold_pw : ∀ (l : List ((Nat × Nat) × ℝ)) (acc : List (Nat × ℝ)),
      (∀ pt ∈ l, pt.1.2 ≤ D) →
      evalScaledTerms D (l.foldl (fun a pt =>
        addScaledRealTerm pow2D (-pt.2) (addScaledRealTerm (pt.1.1 * 2 ^ (D - pt.1.2)) pt.2 a)) acc) c =
      evalScaledTerms D acc c + (l.map (fun pt => pt.2 * phiBasisPower (dyadicToRat pt.1) c)).sum := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons hd tl ih =>
      intro acc hle
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _ (fun pt hpt => hle pt (by simp [hpt]))]
      rw [evalScaledTerms_add, evalScaledTerms_add, hc_pow1]
      have hhd_le : hd.1.2 ≤ D := hle hd (by simp)
      have hexp : (((hd.1.1 * 2 ^ (D - hd.1.2) : Nat) : ℝ) / (2 : ℝ) ^ D) = (dyadicToRat hd.1 : ℝ) := by
        rw [dyadicToRat_cast]; unfold dyadicToReal
        have hpow : (2 : ℝ) ^ D = (2 : ℝ) ^ hd.1.2 * (2 : ℝ) ^ (D - hd.1.2) := by
          rw [← pow_add, Nat.add_sub_of_le hhd_le]
        push_cast; rw [hpow]
        have h2 : (2 : ℝ) ^ (D - hd.1.2) ≠ 0 := by positivity
        field_simp
      rw [hexp]
      unfold phiBasisPower
      ring
  have hfold_inner : ∀ (cs : List (Nat × Int)) (th : ℝ) (acc : List (Nat × ℝ)),
      evalScaledTerms D (cs.foldl (fun a ka =>
        addScaledRealTerm ((ka.1 + 2) * pow2D) (-(th * (ka.2 : ℝ)))
          (addScaledRealTerm ((ka.1 + 1) * pow2D) (th * (ka.2 : ℝ)) a)) acc) c =
      evalScaledTerms D acc c +
        th * (c * (1 - c)) * (cs.map (fun ka => (ka.2 : ℝ) * c ^ ka.1)).sum := by
    intro cs th
    induction cs with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _, evalScaledTerms_add, evalScaledTerms_add, hc_powN (hd.1 + 1), hc_powN (hd.1 + 2)]
      rw [pow_succ, pow_succ, pow_succ]
      ring
  have hfold_ch : ∀ (l : List (Nat × ℝ)) (acc : List (Nat × ℝ)),
      evalScaledTerms D (l.foldl (fun a mt =>
        let cs := chebShiftPoly mt.1
        ((List.range cs.length).zip cs).foldl (fun a2 ka =>
          addScaledRealTerm ((ka.1 + 2) * pow2D) (-(mt.2 * (ka.2 : ℝ)))
            (addScaledRealTerm ((ka.1 + 1) * pow2D) (mt.2 * (ka.2 : ℝ)) a2)) a) acc) c =
      evalScaledTerms D acc c + (l.map (fun mt => mt.2 * phiBasisCheb mt.1 c)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _, hfold_inner]
      have hpoly : (((List.range (chebShiftPoly hd.1).length).zip (chebShiftPoly hd.1)).map
          (fun ka => (ka.2 : ℝ) * c ^ ka.1)).sum = chebT hd.1 (1 - 2 * c) := by
        have h1 := evalPolyInt_eq_degSum (chebShiftPoly hd.1) 0 c
        simp only [pow_zero, one_mul] at h1
        have hmap : (List.range (chebShiftPoly hd.1).length).map (· + 0) =
            List.range (chebShiftPoly hd.1).length := by
          apply List.map_id'
        rw [hmap] at h1
        rw [← h1, evalPolyInt_chebShiftPoly]
      rw [hpoly]
      unfold phiBasisCheb
      ring
  have hzip_pw : ∀ (l1 : List (Nat × Nat)) (l2 : List ℝ),
      ((l1.map dyadicToRat).zip l2).map (fun p => p.2 * phiBasisPower p.1 c) =
        (l1.zip l2).map (fun pt => pt.2 * phiBasisPower (dyadicToRat pt.1) c) := by
    intro l1
    induction l1 with
    | nil => intro l2; simp
    | cons p ps ih =>
      intro l2
      cases l2 with
      | nil => simp
      | cons r rs => simp only [List.map_cons, List.zip_cons_cons, ih]
  have hlen_map : (powers.map dyadicToRat).length = powers.length := List.length_map _
  dsimp only [uScaledRealTerms]
  rw [hfold_ch, hfold_pw _ _ (fun pt hpt => hD_le pt.1 (List.of_mem_zip hpt).1), ht0_eq]
  rw [evalU_eq_evalUT2, hzip_pw powers rTh, hlen_map]

private lemma uScaledBallTerms_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bt2 : Ball48} {t2Val : ℝ} (ht2 : bt2.contains t2Val)
    (hok : (uScaledBallTerms powers mMax bTh bt2).2.all (·.2.ok) = true) :
    TermsContains (uScaledBallTerms powers mMax bTh bt2).2
      (uScaledRealTerms powers mMax rTh t2Val).2 := by
  set D := powers.foldl (fun acc p => Nat.max acc p.2) 0
  set pow2D := 2 ^ D
  have hdrop : List.Forall₂ Ball48.contains (bTh.drop powers.length) (rTh.drop powers.length) := by
    clear hok
    have aux : ∀ (n : Nat) {l1 : List Ball48} {l2 : List ℝ},
        List.Forall₂ Ball48.contains l1 l2 → List.Forall₂ Ball48.contains (l1.drop n) (l2.drop n) := by
      intro n
      induction n with
      | zero => intro _ _ h; simpa using h
      | succ n ihn =>
        intro l1 l2 h
        cases h with
        | nil => simp
        | cons _ htl => exact ihn htl
    exact aux powers.length hTh
  have hfold_ch_ok : ∀ (l : List (Nat × Ball48)) (acc : List (Nat × Ball48)),
      (l.foldl (fun a mt =>
        let cs := chebShiftPoly mt.1
        ((List.range cs.length).zip cs).foldl (fun a2 ka =>
          addScaledBallTerm ((ka.1 + 2) * pow2D) (bNeg (bMul mt.2 (bOfRatQ' (ka.2 : ℚ))))
            (addScaledBallTerm ((ka.1 + 1) * pow2D) (bMul mt.2 (bOfRatQ' (ka.2 : ℚ))) a2)) a) acc).all
        (·.2.ok) = true →
      acc.all (·.2.ok) = true := by
    have hinner_ok : ∀ (cs : List (Nat × Int)) (b : Ball48) (acc : List (Nat × Ball48)),
        (cs.foldl (fun a2 ka =>
          addScaledBallTerm ((ka.1 + 2) * pow2D) (bNeg (bMul b (bOfRatQ' (ka.2 : ℚ))))
            (addScaledBallTerm ((ka.1 + 1) * pow2D) (bMul b (bOfRatQ' (ka.2 : ℚ))) a2)) acc).all
          (·.2.ok) = true →
        acc.all (·.2.ok) = true := by
      intro cs b
      induction cs with
      | nil => intro acc h; exact h
      | cons hd tl ih =>
        intro acc h
        have h1 := ih _ h
        exact (addScaledBallTerm_ok_imp (addScaledBallTerm_ok_imp h1).2).2
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons hd tl ih =>
      intro acc h
      exact hinner_ok _ _ _ (ih _ h)
  have hfold_pw_ok : ∀ (l : List ((Nat × Nat) × Ball48)) (acc : List (Nat × Ball48)),
      (l.foldl (fun a pt =>
        addScaledBallTerm pow2D (bNeg pt.2) (addScaledBallTerm (pt.1.1 * 2 ^ (D - pt.1.2)) pt.2 a)) acc).all
        (·.2.ok) = true →
      acc.all (·.2.ok) = true := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons hd tl ih =>
      intro acc h
      exact (addScaledBallTerm_ok_imp (addScaledBallTerm_ok_imp (ih _ h)).2).2
  have hch_sound : ∀ (bl : List (Nat × Ball48)) (rl : List (Nat × ℝ)),
      List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.contains y.2) bl rl →
      ∀ (ba : List (Nat × Ball48)) (ra : List (Nat × ℝ)),
        TermsContains ba ra →
        (bl.foldl (fun a mt =>
          let cs := chebShiftPoly mt.1
          ((List.range cs.length).zip cs).foldl (fun a2 ka =>
            addScaledBallTerm ((ka.1 + 2) * pow2D) (bNeg (bMul mt.2 (bOfRatQ' (ka.2 : ℚ))))
              (addScaledBallTerm ((ka.1 + 1) * pow2D) (bMul mt.2 (bOfRatQ' (ka.2 : ℚ))) a2)) a) ba).all
          (·.2.ok) = true →
        TermsContains
          (bl.foldl (fun a mt =>
            let cs := chebShiftPoly mt.1
            ((List.range cs.length).zip cs).foldl (fun a2 ka =>
              addScaledBallTerm ((ka.1 + 2) * pow2D) (bNeg (bMul mt.2 (bOfRatQ' (ka.2 : ℚ))))
                (addScaledBallTerm ((ka.1 + 1) * pow2D) (bMul mt.2 (bOfRatQ' (ka.2 : ℚ))) a2)) a) ba)
          (rl.foldl (fun a mt =>
            let cs := chebShiftPoly mt.1
            ((List.range cs.length).zip cs).foldl (fun a2 ka =>
              addScaledRealTerm ((ka.1 + 2) * pow2D) (-(mt.2 * (ka.2 : ℝ)))
                (addScaledRealTerm ((ka.1 + 1) * pow2D) (mt.2 * (ka.2 : ℝ)) a2)) a) ra) := by
    have hinner : ∀ (cs : List (Nat × Int)) {b : Ball48} {r : ℝ} (hb : b.contains r)
        (ba : List (Nat × Ball48)) (ra : List (Nat × ℝ)),
        TermsContains ba ra →
        (cs.foldl (fun a2 ka =>
          addScaledBallTerm ((ka.1 + 2) * pow2D) (bNeg (bMul b (bOfRatQ' (ka.2 : ℚ))))
            (addScaledBallTerm ((ka.1 + 1) * pow2D) (bMul b (bOfRatQ' (ka.2 : ℚ))) a2)) ba).all
          (·.2.ok) = true →
        TermsContains
          (cs.foldl (fun a2 ka =>
            addScaledBallTerm ((ka.1 + 2) * pow2D) (bNeg (bMul b (bOfRatQ' (ka.2 : ℚ))))
              (addScaledBallTerm ((ka.1 + 1) * pow2D) (bMul b (bOfRatQ' (ka.2 : ℚ))) a2)) ba)
          (cs.foldl (fun a2 ka =>
            addScaledRealTerm ((ka.1 + 2) * pow2D) (-(r * (ka.2 : ℝ)))
              (addScaledRealTerm ((ka.1 + 1) * pow2D) (r * (ka.2 : ℝ)) a2)) ra) := by
      intro cs b r hb
      induction cs with
      | nil => intro ba ra htc _; exact htc
      | cons hd tl ih =>
        intro ba ra htc hok'
        have hstep_ok : (addScaledBallTerm ((hd.1 + 2) * pow2D) (bNeg (bMul b (bOfRatQ' (hd.2 : ℚ))))
            (addScaledBallTerm ((hd.1 + 1) * pow2D) (bMul b (bOfRatQ' (hd.2 : ℚ))) ba)).all
            (·.2.ok) = true := by
          clear ih
          have aux : ∀ (l : List (Nat × Int)) (acc : List (Nat × Ball48)),
              (l.foldl (fun a2 ka =>
                addScaledBallTerm ((ka.1 + 2) * pow2D) (bNeg (bMul b (bOfRatQ' (ka.2 : ℚ))))
                  (addScaledBallTerm ((ka.1 + 1) * pow2D) (bMul b (bOfRatQ' (ka.2 : ℚ))) a2)) acc).all
                (·.2.ok) = true →
              acc.all (·.2.ok) = true := by
            intro l
            induction l with
            | nil => intro a h; exact h
            | cons x xs ihl =>
              intro a h
              exact (addScaledBallTerm_ok_imp (addScaledBallTerm_ok_imp (ihl _ h)).2).2
          exact aux tl _ hok'
        have hneg_ok := (addScaledBallTerm_ok_imp hstep_ok).1
        have hmul_ok := bNeg_ok_imp hneg_ok
        have hrat_ok := (bMul_ok_imp hmul_ok).2
        have hmul_c : (bMul b (bOfRatQ' (hd.2 : ℚ))).contains (r * (hd.2 : ℝ)) := by
          have hr_c := bOfRatQ'_sound hrat_ok
          push_cast at hr_c
          exact bMul_sound hb hr_c hmul_ok
        have htc1 := addScaledBallTerm_sound hmul_c htc (addScaledBallTerm_ok_imp hstep_ok).2
        have htc2 := addScaledBallTerm_sound (bNeg_sound hmul_c hneg_ok) htc1 hstep_ok
        exact ih _ _ htc2 hok'
    intro bl rl hrl
    induction hrl with
    | nil => intro ba ra htc _; exact htc
    | @cons bm rm btl rtl hhd htl ih =>
      intro ba ra htc hok'
      rcases bm with ⟨m, b⟩
      rcases rm with ⟨m', r⟩
      dsimp only at hhd
      rcases hhd with ⟨rfl, hbr⟩
      have hmid_ok : (((List.range (chebShiftPoly m).length).zip (chebShiftPoly m)).foldl (fun a2 ka =>
          addScaledBallTerm ((ka.1 + 2) * pow2D) (bNeg (bMul b (bOfRatQ' (ka.2 : ℚ))))
            (addScaledBallTerm ((ka.1 + 1) * pow2D) (bMul b (bOfRatQ' (ka.2 : ℚ))) a2)) ba).all
          (·.2.ok) = true :=
        hfold_ch_ok btl _ hok'
      exact ih _ _ (hinner _ hbr ba ra htc hmid_ok) hok'
  have hpw_sound : ∀ (bl : List ((Nat × Nat) × Ball48)) (rl : List ((Nat × Nat) × ℝ)),
      List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.contains y.2) bl rl →
      ∀ (ba : List (Nat × Ball48)) (ra : List (Nat × ℝ)),
        TermsContains ba ra →
        (bl.foldl (fun a pt =>
          addScaledBallTerm pow2D (bNeg pt.2) (addScaledBallTerm (pt.1.1 * 2 ^ (D - pt.1.2)) pt.2 a)) ba).all
          (·.2.ok) = true →
        TermsContains
          (bl.foldl (fun a pt =>
            addScaledBallTerm pow2D (bNeg pt.2) (addScaledBallTerm (pt.1.1 * 2 ^ (D - pt.1.2)) pt.2 a)) ba)
          (rl.foldl (fun a pt =>
            addScaledRealTerm pow2D (-pt.2) (addScaledRealTerm (pt.1.1 * 2 ^ (D - pt.1.2)) pt.2 a)) ra) := by
    intro bl rl hrl
    induction hrl with
    | nil => intro ba ra htc _; exact htc
    | @cons bp rp btl rtl hhd htl ih =>
      intro ba ra htc hok'
      rcases bp with ⟨p, b⟩
      rcases rp with ⟨p', r⟩
      dsimp only at hhd
      rcases hhd with ⟨rfl, hbr⟩
      have hstep_ok := hfold_pw_ok btl _ hok'
      have hneg_ok := (addScaledBallTerm_ok_imp hstep_ok).1
      have htc1 := addScaledBallTerm_sound hbr htc (addScaledBallTerm_ok_imp hstep_ok).2
      have htc2 := addScaledBallTerm_sound (bNeg_sound hbr hneg_ok) htc1 hstep_ok
      exact ih _ _ htc2 hok'
  have ht1_ok : ((powers.zip bTh).foldl (fun acc pt =>
      addScaledBallTerm pow2D (bNeg pt.2) (addScaledBallTerm (pt.1.1 * 2 ^ (D - pt.1.2)) pt.2 acc))
      [(pow2D, bAdd b1 bt2), (2 * pow2D, bNeg bt2)]).all (·.2.ok) = true :=
    hfold_ch_ok _ _ hok
  have ht0_ok : ([(pow2D, bAdd b1 bt2), (2 * pow2D, bNeg bt2)] : List (Nat × Ball48)).all (·.2.ok) = true :=
    hfold_pw_ok _ _ ht1_ok
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ht0_ok
  have ht0_tc : TermsContains [(pow2D, bAdd b1 bt2), (2 * pow2D, bNeg bt2)]
      [(pow2D, 1 + t2Val), (2 * pow2D, -t2Val)] :=
    List.Forall₂.cons ⟨rfl, bAdd_sound b1_sound ht2 ht0_ok.1⟩
      (List.Forall₂.cons ⟨rfl, bNeg_sound ht2 ht0_ok.2⟩ List.Forall₂.nil)
  have hzip_fa : ∀ {α : Type} (ls : List α) {bs : List Ball48} {rs : List ℝ},
      List.Forall₂ Ball48.contains bs rs →
      List.Forall₂ (fun x y : α × _ => x.1 = y.1 ∧ x.2.contains y.2) (ls.zip bs) (ls.zip rs) := by
    intro α ls
    induction ls with
    | nil => intro bs rs _; simp
    | cons l ls' ih =>
      intro bs rs hbr
      cases hbr with
      | nil => simp
      | cons hb htl => exact List.Forall₂.cons ⟨rfl, hb⟩ (ih htl)
  have hpw_fa : List.Forall₂ (fun x y : (Nat × Nat) × _ => x.1 = y.1 ∧ x.2.contains y.2)
      (powers.zip bTh) (powers.zip rTh) := hzip_fa powers hTh
  have hch_fa : List.Forall₂ (fun x y : Nat × _ => x.1 = y.1 ∧ x.2.contains y.2)
      (((List.range mMax).map (· + 1)).zip (bTh.drop powers.length))
      (((List.range mMax).map (· + 1)).zip (rTh.drop powers.length)) :=
    hzip_fa ((List.range mMax).map (· + 1)) hdrop
  exact hch_sound _ _ hch_fa _ _ (hpw_sound _ _ hpw_fa _ _ ht0_tc ht1_ok) hok

/-- Symmetrized double sum over ordered pairs `(diag, off)`. -/
def symmFold {α β : Type*} (l : List α) (diag : α → β → β) (off : α → α → β → β) (init : β) : β :=
  match l with
  | [] => init
  | x :: xs =>
    let b1 := diag x init
    let b2 := xs.foldl (fun acc y => off x y acc) b1
    symmFold xs diag off b2

/-- Build scaled `Ball48` power expansion of `c^(2 - 2*q₀) * (U U'' + (1 - ρ^2) U'²)`
    relative to leading numerator `q0Num = toScaledNum p0`. -/
def curvScaledBallTerms (D q0Num : Nat) (bρSq : Ball48) (uTerms : List (Nat × Ball48)) :
    List (Nat × Ball48) :=
  symmFold uTerms
    (fun pa acc =>
      let pq : ℚ := (pa.1 : ℚ) / ((2 ^ D : Nat) : ℚ)
      let cRat : ℚ := pq * (2 * pq - 1)
      let cRho : ℚ := pq * pq
      let w := bSub (bOfRatQ' cRat) (bMul bρSq (bOfRatQ' cRho))
      let coeff := bMul (bSq pa.2) w
      let exp := 2 * pa.1 - 2 * q0Num
      addScaledBallTerm exp coeff acc)
    (fun pa zb acc =>
      let pq : ℚ := (pa.1 : ℚ) / ((2 ^ D : Nat) : ℚ)
      let zq : ℚ := (zb.1 : ℚ) / ((2 ^ D : Nat) : ℚ)
      let cRat : ℚ := pq * (pq - 1) + zq * (zq - 1) + 2 * pq * zq
      let cRho : ℚ := 2 * pq * zq
      let w := bSub (bOfRatQ' cRat) (bMul bρSq (bOfRatQ' cRho))
      let coeff := bMul (bMul pa.2 zb.2) w
      let exp := pa.1 + zb.1 - 2 * q0Num
      addScaledBallTerm exp coeff acc)
    []

noncomputable def curvScaledRealTerms (D q0Num : Nat) (ρSq : ℝ) (uTerms : List (Nat × ℝ)) :
    List (Nat × ℝ) :=
  symmFold uTerms
    (fun pa acc =>
      let pq : ℝ := (pa.1 : ℝ) / ((2 ^ D : Nat) : ℝ)
      let w := pq * (2 * pq - 1) - ρSq * (pq * pq)
      let coeff := (pa.2 * pa.2) * w
      let exp := 2 * pa.1 - 2 * q0Num
      addScaledRealTerm exp coeff acc)
    (fun pa zb acc =>
      let pq : ℝ := (pa.1 : ℝ) / ((2 ^ D : Nat) : ℝ)
      let zq : ℝ := (zb.1 : ℝ) / ((2 ^ D : Nat) : ℝ)
      let w := (pq * (pq - 1) + zq * (zq - 1) + 2 * pq * zq) - ρSq * (2 * pq * zq)
      let coeff := (pa.2 * zb.2) * w
      let exp := pa.1 + zb.1 - 2 * q0Num
      addScaledRealTerm exp coeff acc)
    []

private lemma symmFold_add_eq {α : Type*} (l : List α)
    (diag : α → ℝ) (off : α → α → ℝ) (f : α → α → ℝ)
    (hdiag : ∀ x, diag x = f x x)
    (hoff : ∀ x y, off x y = f x y + f y x) :
    symmFold l (fun x acc => acc + diag x) (fun x y acc => acc + off x y) 0 =
      (l.map (fun x => (l.map (fun y => f x y)).sum)).sum := by
  suffices h : ∀ (init : ℝ),
      symmFold l (fun x acc => acc + diag x) (fun x y acc => acc + off x y) init =
        init + (l.map (fun x => (l.map (fun y => f x y)).sum)).sum by
    simpa using h 0
  induction l with
  | nil => intro init; simp [symmFold]
  | cons x xs ih =>
    intro init
    dsimp only [symmFold]
    rw [ih]
    have hfold : ∀ (ys : List α) (s : ℝ),
        ys.foldl (fun acc y => acc + off x y) s = s + (ys.map (fun y => off x y)).sum := by
      intro ys
      induction ys with
      | nil => intro s; simp
      | cons y ys ihy =>
        intro s
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ihy]
        ring
    rw [hfold]
    have hsum_add : (xs.map (fun y => off x y)).sum =
        (xs.map (fun y => f x y)).sum + (xs.map (fun y => f y x)).sum := by
      clear ih hfold
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons, hoff x y]
        linarith
    simp only [List.map_cons, List.sum_cons, hdiag x, hsum_add]
    have hswap : (xs.map (fun z => f z x + (xs.map (fun y => f z y)).sum)).sum =
        (xs.map (fun z => f z x)).sum + (xs.map (fun z => (xs.map (fun y => f z y)).sum)).sum := by
      clear ih hfold hsum_add
      have hmap_add : ∀ (l : List α) (g1 g2 : α → ℝ),
          (l.map (fun w => g1 w + g2 w)).sum = (l.map g1).sum + (l.map g2).sum := by
        intro l g1 g2
        induction l with
        | nil => simp
        | cons w ws ihw => simp only [List.map_cons, List.sum_cons]; linarith [ihw]
      exact hmap_add xs (fun z => f z x) (fun z => (xs.map (fun y => f z y)).sum)
    rw [hswap]
    ring

private lemma curvScaledTerms_eq (D q0Num : Nat) (ρ : ℝ) (uTerms : List (Nat × ℝ))
    (hmin : ∀ pa ∈ uTerms, q0Num ≤ pa.1) {c : ℝ} (hc : 0 < c) :
    evalScaledTerms D (curvScaledRealTerms D q0Num (ρ ^ 2) uTerms) c =
      c ^ (2 - 2 * ((q0Num : ℝ) / (2 : ℝ) ^ D)) *
        (evalScaledTerms D uTerms c * evalScaledTerms'' D uTerms c +
          (1 - ρ ^ 2) * (evalScaledTerms' D uTerms c) ^ 2) := by
  set q0R : ℝ := (q0Num : ℝ) / (2 : ℝ) ^ D
  let f : (Nat × ℝ) → (Nat × ℝ) → ℝ := fun pa zb =>
    let pq : ℝ := (pa.1 : ℝ) / (2 : ℝ) ^ D
    let zq : ℝ := (zb.1 : ℝ) / (2 : ℝ) ^ D
    (pa.2 * zb.2 * (zq * (zq - 1) + (1 - ρ ^ 2) * (pq * zq))) * c ^ (pq + zq - 2 * q0R)
  have hfold_eval : ∀ (l : List (Nat × ℝ)) (acc : List (Nat × ℝ)),
      (∀ pa ∈ l, q0Num ≤ pa.1) →
      evalScaledTerms D (symmFold l
        (fun pa acc =>
          let pq : ℝ := (pa.1 : ℝ) / ((2 ^ D : Nat) : ℝ)
          let w := pq * (2 * pq - 1) - ρ ^ 2 * (pq * pq)
          addScaledRealTerm (2 * pa.1 - 2 * q0Num) ((pa.2 * pa.2) * w) acc)
        (fun pa zb acc =>
          let pq : ℝ := (pa.1 : ℝ) / ((2 ^ D : Nat) : ℝ)
          let zq : ℝ := (zb.1 : ℝ) / ((2 ^ D : Nat) : ℝ)
          let w := (pq * (pq - 1) + zq * (zq - 1) + 2 * pq * zq) - ρ ^ 2 * (2 * pq * zq)
          addScaledRealTerm (pa.1 + zb.1 - 2 * q0Num) ((pa.2 * zb.2) * w) acc)
        acc) c =
      evalScaledTerms D acc c +
        symmFold l
          (fun pa acc => acc + f pa pa)
          (fun pa zb acc => acc + (f pa zb + f zb pa)) 0 := by
    intro l
    induction l with
    | nil => intro acc _; simp [symmFold]
    | cons pa rest ih =>
      intro acc hle
      have hpa_ge : q0Num ≤ pa.1 := hle pa (by simp)
      have hrest_ge : ∀ zb ∈ rest, q0Num ≤ zb.1 := fun zb hz => hle zb (by simp [hz])
      have hinner : ∀ (ys : List (Nat × ℝ)) (acc0 : List (Nat × ℝ)) (s0 : ℝ),
          (∀ zb ∈ ys, q0Num ≤ zb.1) →
          evalScaledTerms D (ys.foldl (fun a zb =>
            let pq : ℝ := (pa.1 : ℝ) / ((2 ^ D : Nat) : ℝ)
            let zq : ℝ := (zb.1 : ℝ) / ((2 ^ D : Nat) : ℝ)
            let w := (pq * (pq - 1) + zq * (zq - 1) + 2 * pq * zq) - ρ ^ 2 * (2 * pq * zq)
            addScaledRealTerm (pa.1 + zb.1 - 2 * q0Num) ((pa.2 * zb.2) * w) a) acc0) c =
          evalScaledTerms D acc0 c - s0 +
            ys.foldl (fun a zb => a + (f pa zb + f zb pa)) s0 := by
        intro ys
        induction ys with
        | nil => intro acc0 s0 _; simp
        | cons zb zs ihy =>
          intro acc0 s0 hzs
          have hzb_ge : q0Num ≤ zb.1 := hzs zb (by simp)
          simp only [List.foldl_cons]
          rw [ihy _ (s0 + (f pa zb + f zb pa)) (fun u hu => hzs u (by simp [hu])), evalScaledTerms_add]
          have hexp : (((pa.1 + zb.1 - 2 * q0Num : Nat) : ℝ) / (2 : ℝ) ^ D) =
              ((pa.1 : ℝ) / (2 : ℝ) ^ D) + ((zb.1 : ℝ) / (2 : ℝ) ^ D) - 2 * q0R := by
            have hle2 : 2 * q0Num ≤ pa.1 + zb.1 := by omega
            rw [Nat.cast_sub hle2]
            dsimp [q0R]
            push_cast
            ring
          have hadd_f : f pa zb + f zb pa =
              (pa.2 * zb.2) *
                ((((pa.1 : ℝ) / ((2 ^ D : Nat) : ℝ)) * (((pa.1 : ℝ) / ((2 ^ D : Nat) : ℝ)) - 1) +
                  ((zb.1 : ℝ) / ((2 ^ D : Nat) : ℝ)) * (((zb.1 : ℝ) / ((2 ^ D : Nat) : ℝ)) - 1) +
                  2 * ((pa.1 : ℝ) / ((2 ^ D : Nat) : ℝ)) * ((zb.1 : ℝ) / ((2 ^ D : Nat) : ℝ))) -
                ρ ^ 2 * (2 * ((pa.1 : ℝ) / ((2 ^ D : Nat) : ℝ)) * ((zb.1 : ℝ) / ((2 ^ D : Nat) : ℝ)))) *
                c ^ (((pa.1 + zb.1 - 2 * q0Num : Nat) : ℝ) / (2 : ℝ) ^ D) := by
            dsimp [f]
            rw [hexp, add_comm ((zb.1 : ℝ) / (2 : ℝ) ^ D) ((pa.1 : ℝ) / (2 : ℝ) ^ D)]
            push_cast
            ring
          rw [← hadd_f]
          ring
      dsimp only [symmFold]
      rw [ih _ hrest_ge]
      rw [hinner rest _ (f pa pa) hrest_ge, evalScaledTerms_add]
      have hexp_d : (((2 * pa.1 - 2 * q0Num : Nat) : ℝ) / (2 : ℝ) ^ D) =
          ((pa.1 : ℝ) / (2 : ℝ) ^ D) + ((pa.1 : ℝ) / (2 : ℝ) ^ D) - 2 * q0R := by
        have hle2 : 2 * q0Num ≤ 2 * pa.1 := by omega
        rw [Nat.cast_sub hle2]
        dsimp [q0R]
        push_cast
        ring
      have hf_diag : f pa pa =
          (pa.2 * pa.2) *
            (((pa.1 : ℝ) / ((2 ^ D : Nat) : ℝ)) * (2 * ((pa.1 : ℝ) / ((2 ^ D : Nat) : ℝ)) - 1) -
              ρ ^ 2 * (((pa.1 : ℝ) / ((2 ^ D : Nat) : ℝ)) * ((pa.1 : ℝ) / ((2 ^ D : Nat) : ℝ)))) *
            c ^ (((2 * pa.1 - 2 * q0Num : Nat) : ℝ) / (2 : ℝ) ^ D) := by
        dsimp [f]; rw [hexp_d]; push_cast; ring
      rw [← hf_diag]
      have hsym_shift : ∀ (ys : List (Nat × ℝ)) (s0 : ℝ),
          symmFold ys (fun x a => a + f x x) (fun x y a => a + (f x y + f y x)) s0 =
            s0 + symmFold ys (fun x a => a + f x x) (fun x y a => a + (f x y + f y x)) 0 := by
        intro ys
        induction ys with
        | nil => intro s0; simp [symmFold]
        | cons y ys' ihy =>
          intro s0
          dsimp only [symmFold]
          have hfl : ∀ (zs : List (Nat × ℝ)) (a0 : ℝ),
              zs.foldl (fun a z => a + (f y z + f z y)) a0 =
                a0 + zs.foldl (fun a z => a + (f y z + f z y)) 0 := by
            intro zs
            induction zs with
            | nil => intro a0; simp
            | cons z zs' ihz =>
              intro a0
              simp only [List.foldl_cons]
              rw [ihz, ihz (0 + (f y z + f z y))]
              ring
          rw [hfl ys' (s0 + f y y), hfl ys' (0 + f y y)]
          rw [ihy ((s0 + f y y) + _), ihy ((0 + f y y) + _)]
          ring
      have hfl_shift : ∀ (zs : List (Nat × ℝ)) (a0 : ℝ),
          zs.foldl (fun a z => a + (f pa z + f z pa)) a0 =
            a0 + zs.foldl (fun a z => a + (f pa z + f z pa)) 0 := by
        intro zs
        induction zs with
        | nil => intro a0; simp
        | cons z zs' ihz =>
          intro a0
          simp only [List.foldl_cons]
          rw [ihz, ihz (0 + (f pa z + f z pa))]
          ring
      rw [hfl_shift rest (f pa pa), hfl_shift rest (0 + f pa pa), hsym_shift rest (0 + f pa pa + _)]
      ring
  dsimp only [curvScaledRealTerms]
  rw [hfold_eval uTerms [] hmin]
  simp only [evalScaledTerms, List.map_nil, List.sum_nil, zero_add]
  rw [symmFold_add_eq uTerms (fun x => f x x) (fun x y => f x y + f y x) f (fun _ => rfl) (fun _ _ => rfl)]
  have hrhs :
      c ^ (2 - 2 * q0R) *
          (evalScaledTerms D uTerms c * evalScaledTerms'' D uTerms c +
            (1 - ρ ^ 2) * (evalScaledTerms' D uTerms c) ^ 2) =
        (uTerms.map (fun pa => (uTerms.map (fun zb => f pa zb)).sum)).sum := by
    have hmul_sum : ∀ (l1 l2 : List (Nat × ℝ)) (g1 g2 : (Nat × ℝ) → ℝ),
        (l1.map g1).sum * (l2.map g2).sum =
          (l1.map (fun x => (l2.map (fun y => g1 x * g2 y)).sum)).sum := by
      intro l1 l2 g1 g2
      induction l1 with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, add_mul, ih]
        congr 1
        clear ih
        induction l2 with
        | nil => simp
        | cons y ys ihy => simp only [List.map_cons, List.sum_cons, mul_add, ihy]
    have hconst_sum : ∀ (l1 : List (Nat × ℝ)) (k : ℝ) (g : (Nat × ℝ) → ℝ),
        k * (l1.map g).sum = (l1.map (fun x => k * g x)).sum := by
      intro l1 k g
      induction l1 with
      | nil => simp
      | cons x xs ih => simp [ih, mul_add]
    have hadd_sum : ∀ (l1 : List (Nat × ℝ)) (g1 g2 : (Nat × ℝ) → ℝ),
        (l1.map g1).sum + (l1.map g2).sum = (l1.map (fun x => g1 x + g2 x)).sum := by
      intro l1 g1 g2
      induction l1 with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linarith
    unfold evalScaledTerms evalScaledTerms' evalScaledTerms''
    rw [sq (List.map _ uTerms).sum, hmul_sum, hmul_sum]
    rw [hconst_sum uTerms (1 - ρ ^ 2), hadd_sum]
    simp_rw [hconst_sum uTerms (1 - ρ ^ 2), hadd_sum]
    rw [hconst_sum uTerms (c ^ (2 - 2 * q0R))]
    congr 1
    apply List.map_congr_left
    intro pa _
    rw [hconst_sum uTerms (c ^ (2 - 2 * q0R))]
    congr 1
    apply List.map_congr_left
    intro zb _
    dsimp [f]
    set pq : ℝ := (pa.1 : ℝ) / (2 : ℝ) ^ D
    set zq : ℝ := (zb.1 : ℝ) / (2 : ℝ) ^ D
    have hpow1 : c ^ (2 - 2 * q0R) * (c ^ pq * c ^ (zq - 2)) = c ^ (pq + zq - 2 * q0R) := by
      rw [← Real.rpow_add hc, ← Real.rpow_add hc]
      congr 1; ring
    have hpow2 : c ^ (2 - 2 * q0R) * (c ^ (pq - 1) * c ^ (zq - 1)) = c ^ (pq + zq - 2 * q0R) := by
      rw [← Real.rpow_add hc, ← Real.rpow_add hc]
      congr 1; ring
    calc c ^ (2 - 2 * q0R) *
          (pa.2 * c ^ pq * (zb.2 * (zq * (zq - 1)) * c ^ (zq - 2)) +
            (1 - ρ ^ 2) * (pa.2 * pq * c ^ (pq - 1) * (zb.2 * zq * c ^ (zq - 1))))
        = pa.2 * zb.2 * (zq * (zq - 1)) * (c ^ (2 - 2 * q0R) * (c ^ pq * c ^ (zq - 2))) +
          pa.2 * zb.2 * ((1 - ρ ^ 2) * (pq * zq)) *
            (c ^ (2 - 2 * q0R) * (c ^ (pq - 1) * c ^ (zq - 1))) := by ring
      _ = pa.2 * zb.2 * (zq * (zq - 1) + (1 - ρ ^ 2) * (pq * zq)) * c ^ (pq + zq - 2 * q0R) := by
          rw [hpow1, hpow2]; ring
  exact hrhs.symm

private lemma curvScaledBallTerms_sound (D q0Num : Nat)
    {bρSq : Ball48} {ρ : ℝ} (hρSq : bρSq.contains (ρ ^ 2))
    {bU : List (Nat × Ball48)} {rU : List (Nat × ℝ)} (hU : TermsContains bU rU)
    (hok : (curvScaledBallTerms D q0Num bρSq bU).all (·.2.ok) = true) :
    TermsContains (curvScaledBallTerms D q0Num bρSq bU)
      (curvScaledRealTerms D q0Num (ρ ^ 2) rU) := by
  have aux_fold : ∀ (bl : List (Nat × Ball48)) (rl : List (Nat × ℝ))
      (diagB : (Nat × Ball48) → List (Nat × Ball48) → List (Nat × Ball48))
      (offB : (Nat × Ball48) → (Nat × Ball48) → List (Nat × Ball48) → List (Nat × Ball48))
      (diagR : (Nat × ℝ) → List (Nat × ℝ) → List (Nat × ℝ))
      (offR : (Nat × ℝ) → (Nat × ℝ) → List (Nat × ℝ) → List (Nat × ℝ)),
      (∀ (x : Nat × Ball48) (acc : List (Nat × Ball48)),
        (diagB x acc).all (·.2.ok) = true → acc.all (·.2.ok) = true) →
      (∀ (x y : Nat × Ball48) (acc : List (Nat × Ball48)),
        (offB x y acc).all (·.2.ok) = true → acc.all (·.2.ok) = true) →
      (∀ {pb : Nat × Ball48} {pr : Nat × ℝ} {ba : List (Nat × Ball48)} {ra : List (Nat × ℝ)},
        pb.1 = pr.1 → pb.2.contains pr.2 → TermsContains ba ra →
        (diagB pb ba).all (·.2.ok) = true → TermsContains (diagB pb ba) (diagR pr ra)) →
      (∀ {pb qb : Nat × Ball48} {pr qr : Nat × ℝ} {ba : List (Nat × Ball48)} {ra : List (Nat × ℝ)},
        pb.1 = pr.1 → pb.2.contains pr.2 → qb.1 = qr.1 → qb.2.contains qr.2 →
        TermsContains ba ra →
        (offB pb qb ba).all (·.2.ok) = true → TermsContains (offB pb qb ba) (offR pr qr ra)) →
      List.Forall₂ (fun x y : Nat × _ => x.1 = y.1 ∧ x.2.contains y.2) bl rl →
      ∀ (ba : List (Nat × Ball48)) (ra : List (Nat × ℝ)),
        TermsContains ba ra →
        (symmFold bl diagB offB ba).all (·.2.ok) = true →
        TermsContains (symmFold bl diagB offB ba) (symmFold rl diagR offR ra) := by
    intro bl rl diagB offB diagR offR hdiag_ok hoff_ok hdiag_s hoff_s hrl
    have hsym_ok : ∀ (l : List (Nat × Ball48)) (acc : List (Nat × Ball48)),
        (symmFold l diagB offB acc).all (·.2.ok) = true → acc.all (·.2.ok) = true := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons x xs ih =>
        intro acc h
        have h1 := ih _ h
        have hfl_ok : ∀ (ys : List (Nat × Ball48)) (a : List (Nat × Ball48)),
            (ys.foldl (fun a y => offB x y a) a).all (·.2.ok) = true → a.all (·.2.ok) = true := by
          intro ys
          induction ys with
          | nil => intro a h'; exact h'
          | cons y ys' ihy => intro a h'; exact hoff_ok x y a (ihy _ h')
        exact hdiag_ok x acc (hfl_ok xs (diagB x acc) h1)
    induction hrl with
    | nil => intro ba ra htc _; exact htc
    | @cons pb pr btl rtl hhd htl ih =>
      intro ba ra htc hok'
      dsimp only [symmFold] at hok' ⊢
      have hb2_ok : (btl.foldl (fun a y => offB pb y a) (diagB pb ba)).all (·.2.ok) = true :=
        hsym_ok btl _ hok'
      have hb1_ok : (diagB pb ba).all (·.2.ok) = true := by
        clear ih hsym_ok hok' htl
        induction btl generalizing ba with
        | nil => exact hb2_ok
        | cons y ys ihy =>
          have hfl_ok : ∀ (zs : List (Nat × Ball48)) (a : List (Nat × Ball48)),
              (zs.foldl (fun a z => offB pb z a) a).all (·.2.ok) = true → a.all (·.2.ok) = true := by
            intro zs
            induction zs with
            | nil => intro a h'; exact h'
            | cons z zs' ihz => intro a h'; exact hoff_ok pb z a (ihz _ h')
          exact hoff_ok pb y _ (hfl_ok ys _ hb2_ok)
      have htc1 := hdiag_s hhd.1 hhd.2 htc hb1_ok
      have htc2 : TermsContains (btl.foldl (fun a y => offB pb y a) (diagB pb ba))
          (rtl.foldl (fun a y => offR pr y a) (diagR pr ra)) := by
        clear ih hsym_ok hok'
        induction htl generalizing ba ra hb1_ok htc1 with
        | nil => exact htc1
        | @cons qb qr btl2 rtl2 hq htl2 ih2 =>
          simp only [List.foldl_cons] at hb2_ok ⊢
          have hstep_ok : (offB pb qb (diagB pb ba)).all (·.2.ok) = true := by
            clear ih2
            induction btl2 with
            | nil => exact hb2_ok
            | cons z zs ihz =>
              have hfl_ok : ∀ (ws : List (Nat × Ball48)) (a : List (Nat × Ball48)),
                  (ws.foldl (fun a w => offB pb w a) a).all (·.2.ok) = true → a.all (·.2.ok) = true := by
                intro ws
                induction ws with
                | nil => intro a h'; exact h'
                | cons w ws' ihw => intro a h'; exact hoff_ok pb w a (ihw _ h')
              exact hoff_ok pb z _ (hfl_ok zs _ hb2_ok)
          have htc_step := hoff_s hhd.1 hhd.2 hq.1 hq.2 htc1 hstep_ok
          have hfold_step : ∀ (bl2 : List (Nat × Ball48)) (rl2 : List (Nat × ℝ))
              (ba' : List (Nat × Ball48)) (ra' : List (Nat × ℝ)),
              List.Forall₂ (fun x y : Nat × _ => x.1 = y.1 ∧ x.2.contains y.2) bl2 rl2 →
              TermsContains ba' ra' →
              (bl2.foldl (fun a y => offB pb y a) ba').all (·.2.ok) = true →
              TermsContains (bl2.foldl (fun a y => offB pb y a) ba')
                (rl2.foldl (fun a y => offR pr y a) ra') := by
            intro bl2 rl2 ba' ra' hrl2
            induction hrl2 generalizing ba' ra' with
            | nil => intro h _; exact h
            | @cons wb wr btl3 rtl3 hw htl3 ih3 =>
              intro hba' hok3
              simp only [List.foldl_cons] at hok3 ⊢
              have hst : (offB pb wb ba').all (·.2.ok) = true := by
                clear ih3
                have hfl_ok : ∀ (ws : List (Nat × Ball48)) (a : List (Nat × Ball48)),
                    (ws.foldl (fun a w => offB pb w a) a).all (·.2.ok) = true → a.all (·.2.ok) = true := by
                  intro ws
                  induction ws with
                  | nil => intro a h'; exact h'
                  | cons w ws' ihw => intro a h'; exact hoff_ok pb w a (ihw _ h')
                exact hfl_ok btl3 _ hok3
              exact ih3 _ _ (hoff_s hhd.1 hhd.2 hw.1 hw.2 hba' hst) hok3
          exact hfold_step btl2 rtl2 _ _ htl2 htc_step hb2_ok
      exact ih _ _ htc2 hok'
  refine aux_fold bU rU _ _ _ _
    (fun _ _ h => (addScaledBallTerm_ok_imp h).2)
    (fun _ _ _ h => (addScaledBallTerm_ok_imp h).2)
    ?_ ?_ hU [] [] List.Forall₂.nil hok
  · intro pb pr ba ra hp1 hp2 hba hstep_ok
    have hcoeff_ok := (addScaledBallTerm_ok_imp hstep_ok).1
    have hmul_c := bMul_ok_imp hcoeff_ok
    have hw_sub := bSub_ok_imp hmul_c.2
    have hw_mul := bMul_ok_imp hw_sub.2
    have hcRat_c := bOfRatQ'_sound hw_sub.1
    have hcRho_c := bOfRatQ'_sound hw_mul.2
    have hw_c := bSub_sound hcRat_c (bMul_sound hρSq hcRho_c hw_sub.2) hmul_c.2
    have hsq_c := bSq_sound hp2 hmul_c.1
    have hcoeff_c := bMul_sound hsq_c hw_c hcoeff_ok
    let pq : ℚ := (pb.1 : ℚ) / ((2 ^ D : Nat) : ℚ)
    have hpq_cast : (pq : ℝ) = (pr.1 : ℝ) / ((2 ^ D : Nat) : ℝ) := by
      dsimp [pq]
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, hp1]
    have hval_eq :
        (pr.2 * pr.2) * (((pq * (2 * pq - 1) : ℚ) : ℝ) - ρ ^ 2 * ((pq * pq : ℚ) : ℝ)) =
          (pr.2 * pr.2) * ((pr.1 : ℝ) / ((2 ^ D : Nat) : ℝ) *
              (2 * ((pr.1 : ℝ) / ((2 ^ D : Nat) : ℝ)) - 1) -
            ρ ^ 2 * ((pr.1 : ℝ) / ((2 ^ D : Nat) : ℝ) * ((pr.1 : ℝ) / ((2 ^ D : Nat) : ℝ)))) := by
      simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, hpq_cast]
    rw [hval_eq] at hcoeff_c
    have hres := addScaledBallTerm_sound hcoeff_c hba hstep_ok
    dsimp only
    rw [show 2 * pr.1 - 2 * q0Num = 2 * pb.1 - 2 * q0Num from by rw [hp1]]
    exact hres
  · intro pb qb pr qr ba ra hp1 hp2 hq1 hq2 hba hstep_ok
    have hcoeff_ok := (addScaledBallTerm_ok_imp hstep_ok).1
    have hmul_c := bMul_ok_imp hcoeff_ok
    have hw_sub := bSub_ok_imp hmul_c.2
    have hw_mul := bMul_ok_imp hw_sub.2
    have hcRat_c := bOfRatQ'_sound hw_sub.1
    have hcRho_c := bOfRatQ'_sound hw_mul.2
    have hw_c := bSub_sound hcRat_c (bMul_sound hρSq hcRho_c hw_sub.2) hmul_c.2
    have hpq_c := bMul_sound hp2 hq2 hmul_c.1
    have hcoeff_c := bMul_sound hpq_c hw_c hcoeff_ok
    let pq : ℚ := (pb.1 : ℚ) / ((2 ^ D : Nat) : ℚ)
    let zq : ℚ := (qb.1 : ℚ) / ((2 ^ D : Nat) : ℚ)
    have hpq_cast : (pq : ℝ) = (pr.1 : ℝ) / ((2 ^ D : Nat) : ℝ) := by
      dsimp [pq]
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, hp1]
    have hzq_cast : (zq : ℝ) = (qr.1 : ℝ) / ((2 ^ D : Nat) : ℝ) := by
      dsimp [zq]
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, hq1]
    have hval_eq :
        (pr.2 * qr.2) * (((pq * (pq - 1) + zq * (zq - 1) + 2 * pq * zq : ℚ) : ℝ) -
            ρ ^ 2 * ((2 * pq * zq : ℚ) : ℝ)) =
          (pr.2 * qr.2) * (((pr.1 : ℝ) / ((2 ^ D : Nat) : ℝ) * ((pr.1 : ℝ) / ((2 ^ D : Nat) : ℝ) - 1) +
              (qr.1 : ℝ) / ((2 ^ D : Nat) : ℝ) * ((qr.1 : ℝ) / ((2 ^ D : Nat) : ℝ) - 1) +
              2 * ((pr.1 : ℝ) / ((2 ^ D : Nat) : ℝ)) * ((qr.1 : ℝ) / ((2 ^ D : Nat) : ℝ))) -
            ρ ^ 2 * (2 * ((pr.1 : ℝ) / ((2 ^ D : Nat) : ℝ)) * ((qr.1 : ℝ) / ((2 ^ D : Nat) : ℝ)))) := by
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, hpq_cast, hzq_cast]
    rw [hval_eq] at hcoeff_c
    have hres := addScaledBallTerm_sound hcoeff_c hba hstep_ok
    dsimp only
    rw [show pr.1 + qr.1 - 2 * q0Num = pb.1 + qb.1 - 2 * q0Num from by rw [hp1, hq1]]
    exact hres

/-- Precompute `(D, dTerms)` on `rBox` for fast evaluation across multiple `cBox`es. -/
def powerConvexRBoxTerms (B : MidRhoBasis) (rBox : RatInterval) :
    Option (Nat × List (Nat × Ball48)) :=
  match B.powers with
  | [] => none
  | p0 :: _ =>
    let q0 := dyadicToRat p0
    if !(decide (0 < q0 ∧ q0 ≤ 1) && B.powers.all (fun p => decide (q0 ≤ dyadicToRat p))) then
      none
    else
      let bTh := B.thetaBall rBox
      if !(bTh.all (·.ok)) then none
      else
        let br := rBox.toBall
        let bρSq := bSq br
        let bH := bHRho br
        let bt2 := bEvalUT2 B.powers B.mMax bTh bH
        if !(br.ok && bρSq.ok && bH.ok && bt2.ok) then none
        else
          let (D, uTerms) := uScaledBallTerms B.powers B.mMax bTh bt2
          if !(uTerms.all (·.2.ok)) then none
          else
            let q0Num := p0.1 * 2 ^ (D - p0.2)
            let dTerms := curvScaledBallTerms D q0Num bρSq uTerms
            if !(dTerms.all (·.2.ok)) then none
            else some (D, dTerms)

/-- Precompute `(D, q0Num, uTerms)` on `rBox` for splice and scaled-term checkers. -/
def uScaledRBoxTerms (B : MidRhoBasis) (rBox : RatInterval) :
    Option (Nat × Nat × List (Nat × Ball48)) :=
  match B.powers with
  | [] => none
  | p0 :: _ =>
    let q0 := dyadicToRat p0
    if !(decide (0 < q0 ∧ q0 ≤ 1) && B.powers.all (fun p => decide (q0 ≤ dyadicToRat p))) then
      none
    else
      let bTh := B.thetaBall rBox
      if !(bTh.all (·.ok)) then none
      else
        let br := rBox.toBall
        let bH := bHRho br
        let bt2 := bEvalUT2 B.powers B.mMax bTh bH
        if !(br.ok && bH.ok && bt2.ok) then none
        else
          let (D, uTerms) := uScaledBallTerms B.powers B.mMax bTh bt2
          if !(uTerms.all (·.2.ok)) then none
          else
            let q0Num := p0.1 * 2 ^ (D - p0.2)
            some (D, q0Num, uTerms)

/-- Evaluate `powerConvexRect_ok` on a single `cBox` given precomputed `(D, dTerms)`. -/
def powerConvexCBox_ok (D : Nat) (dTerms : List (Nat × Ball48)) (cBox : RatInterval) : Bool :=
  !(Nat.beq cBox.loD 0) && !(Nat.beq cBox.hiD 0) && decide (0 ≤ cBox.loN) &&
    let bc := cBox.toBall
    bc.ok &&
      bIsPos (bListSum (dTerms.map fun (kNum, bCoeff) =>
        bMul bCoeff (bPowDyadicDiffIv cBox bc (kNum, D) (0, 0))))

/-- Decidable `Bool` checker for scaled curvature `c^(2 - 2q₀) * (U U'' + (1 - ρ^2) U'²) > 0`
    on a single rational rectangle `rBox × cBox`. -/
def powerConvexRect_ok (B : MidRhoBasis) (rBox cBox : RatInterval) : Bool :=
  match powerConvexRBoxTerms B rBox with
  | none => false
  | some (D, dTerms) => powerConvexCBox_ok D dTerms cBox

private lemma evalUBasis_derivs_of_uTerms (B : MidRhoBasis) (ρ : ℝ) {c : ℝ} (hc : 0 < c) :
    let uR := uScaledRealTerms B.powers B.mMax (B.thetaAt ρ) (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
    evalUBasis B ρ c = evalScaledTerms uR.1 uR.2 c ∧
      evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c = evalScaledTerms' uR.1 uR.2 c ∧
      evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c = evalScaledTerms'' uR.1 uR.2 c := by
  intro uR
  have heq : ∀ y : ℝ, 0 < y → evalUBasis B ρ y = evalScaledTerms uR.1 uR.2 y := fun y hy => by
    unfold evalUBasis MidRhoBasis.powersQ
    exact (uScaledTerms_evalU_eq B.powers B.mMax (B.thetaAt ρ) (hRho ρ) hy).symm
  have hd_terms : ∀ y : ℝ, 0 < y →
      HasDerivAt (evalScaledTerms uR.1 uR.2) (evalScaledTerms' uR.1 uR.2 y) y := by
    intro y hy
    unfold evalScaledTerms evalScaledTerms'
    clear heq
    induction uR.2 with
    | nil => simpa using hasDerivAt_const y (0 : ℝ)
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : HasDerivAt (fun c : ℝ => hd.2 * c ^ ((hd.1 : ℝ) / (2 : ℝ) ^ uR.1))
          (hd.2 * ((hd.1 : ℝ) / (2 : ℝ) ^ uR.1) * y ^ ((hd.1 : ℝ) / (2 : ℝ) ^ uR.1 - 1)) y := by
        have h := (Real.hasDerivAt_rpow_const (p := (hd.1 : ℝ) / (2 : ℝ) ^ uR.1) (Or.inl hy.ne')).const_mul hd.2
        exact h.congr_deriv (by ring)
      exact h1.add ih
  have hd2_terms : ∀ y : ℝ, 0 < y →
      HasDerivAt (evalScaledTerms' uR.1 uR.2) (evalScaledTerms'' uR.1 uR.2 y) y := by
    intro y hy
    unfold evalScaledTerms' evalScaledTerms''
    clear heq hd_terms
    induction uR.2 with
    | nil => simpa using hasDerivAt_const y (0 : ℝ)
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : HasDerivAt (fun c : ℝ => hd.2 * ((hd.1 : ℝ) / (2 : ℝ) ^ uR.1) * c ^ ((hd.1 : ℝ) / (2 : ℝ) ^ uR.1 - 1))
          (hd.2 * (((hd.1 : ℝ) / (2 : ℝ) ^ uR.1) * ((hd.1 : ℝ) / (2 : ℝ) ^ uR.1 - 1)) *
            y ^ ((hd.1 : ℝ) / (2 : ℝ) ^ uR.1 - 2)) y := by
        have h := (Real.hasDerivAt_rpow_const (p := (hd.1 : ℝ) / (2 : ℝ) ^ uR.1 - 1) (Or.inl hy.ne')).const_mul
          (hd.2 * ((hd.1 : ℝ) / (2 : ℝ) ^ uR.1))
        refine h.congr_deriv ?_
        have hexp : ((hd.1 : ℝ) / (2 : ℝ) ^ uR.1 - 1) - 1 = (hd.1 : ℝ) / (2 : ℝ) ^ uR.1 - 2 := by ring
        rw [hexp]
        ring
      exact h1.add ih
  have hmem : Set.Ioi (0 : ℝ) ∈ nhds c := isOpen_Ioi.mem_nhds hc
  have hev1 : evalUBasis B ρ =ᶠ[nhds c] evalScaledTerms uR.1 uR.2 :=
    Filter.eventually_of_mem hmem fun y hy => heq y hy
  have hU_deriv : HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c) c :=
    hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc
  have hS_deriv : HasDerivAt (evalScaledTerms uR.1 uR.2) (evalScaledTerms' uR.1 uR.2 c) c :=
    hd_terms c hc
  have h1_eq : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c = evalScaledTerms' uR.1 uR.2 c :=
    (hU_deriv.congr_of_eventuallyEq hev1.symm).unique hS_deriv
  have hev2 : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) =ᶠ[nhds c] evalScaledTerms' uR.1 uR.2 := by
    filter_upwards [hmem] with y hy
    have hev_y : evalUBasis B ρ =ᶠ[nhds y] evalScaledTerms uR.1 uR.2 :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy) fun z hz => heq z hz
    exact ((hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hy).congr_of_eventuallyEq
      hev_y.symm).unique (hd_terms y hy)
  have hU'_deriv : HasDerivAt (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
      (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c) c :=
    hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc
  have h2_eq : evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c = evalScaledTerms'' uR.1 uR.2 c :=
    (hU'_deriv.congr_of_eventuallyEq hev2.symm).unique (hd2_terms c hc)
  exact ⟨heq c hc, h1_eq, h2_eq⟩

private lemma uScaledRealTerms_min_exp (powers : List (Nat × Nat)) (mMax : Nat)
    (rTh : List ℝ) (t2Val : ℝ) (p0 : Nat × Nat) (hmem : p0 ∈ powers)
    (hmin : ∀ p ∈ powers, dyadicToRat p0 ≤ dyadicToRat p)
    (hq0_le1 : dyadicToRat p0 ≤ 1) :
    let D := powers.foldl (fun acc p => Nat.max acc p.2) 0
    let q0Num := p0.1 * 2 ^ (D - p0.2)
    ∀ pa ∈ (uScaledRealTerms powers mMax rTh t2Val).2, q0Num ≤ pa.1 := by
  intro D q0Num
  set pow2D := 2 ^ D
  have hD_le : ∀ p ∈ powers, p.2 ≤ D := fun p hp => (foldl_max_ge powers 0).2 p hp
  have hpow2D_pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have hq0_le_1n : q0Num ≤ pow2D := by
    have hqR : (dyadicToRat p0 : ℝ) ≤ 1 := by exact_mod_cast hq0_le1
    have hp0_eq : (dyadicToRat p0 : ℝ) = (q0Num : ℝ) / (2 : ℝ) ^ D := by
      rw [dyadicToRat_cast]; unfold dyadicToReal
      have hpow : (2 : ℝ) ^ D = (2 : ℝ) ^ p0.2 * (2 : ℝ) ^ (D - p0.2) := by
        rw [← pow_add, Nat.add_sub_of_le (hD_le p0 hmem)]
      dsimp [q0Num]; push_cast; rw [hpow]
      have h2 : (2 : ℝ) ^ (D - p0.2) ≠ 0 := by positivity
      field_simp
    have hleR : (q0Num : ℝ) ≤ (pow2D : ℝ) := by
      rw [hp0_eq] at hqR
      have : (q0Num : ℝ) ≤ (2 : ℝ) ^ D := (div_le_one hpow2D_pos).mp hqR
      dsimp [pow2D]; exact_mod_cast this
    exact_mod_cast hleR
  have hadd_min : ∀ (n : Nat) (a : ℝ) (acc : List (Nat × ℝ)),
      q0Num ≤ n → (∀ x ∈ acc, q0Num ≤ x.1) →
      ∀ x ∈ addScaledRealTerm n a acc, q0Num ≤ x.1 := by
    intro n a acc hn hacc
    induction acc with
    | nil =>
      intro x hx
      simp [addScaledRealTerm] at hx
      rcases hx with ⟨rfl, _⟩
      exact hn
    | cons hd tl ih =>
      intro x hx
      unfold addScaledRealTerm at hx
      by_cases hmn : (hd.1 == n) = true
      · simp only [hmn, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | htl
        · exact hacc hd (by simp)
        · exact hacc x (by simp [htl])
      · have hmnf : (hd.1 == n) = false := Bool.eq_false_iff.mpr hmn
        simp only [hmnf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | htl
        · exact hacc hd (by simp)
        · exact ih (fun y hy => hacc y (by simp [hy])) x htl
  have hfold_ch_min : ∀ (l : List (Nat × ℝ)) (acc : List (Nat × ℝ)),
      (∀ x ∈ acc, q0Num ≤ x.1) →
      ∀ x ∈ l.foldl (fun a mt =>
        let cs := chebShiftPoly mt.1
        ((List.range cs.length).zip cs).foldl (fun a2 ka =>
          addScaledRealTerm ((ka.1 + 2) * pow2D) (-(mt.2 * (ka.2 : ℝ)))
            (addScaledRealTerm ((ka.1 + 1) * pow2D) (mt.2 * (ka.2 : ℝ)) a2)) a) acc,
        q0Num ≤ x.1 := by
    have hinner : ∀ (cs : List (Nat × Int)) (r : ℝ) (acc : List (Nat × ℝ)),
        (∀ x ∈ acc, q0Num ≤ x.1) →
        ∀ x ∈ cs.foldl (fun a2 ka =>
          addScaledRealTerm ((ka.1 + 2) * pow2D) (-(r * (ka.2 : ℝ)))
            (addScaledRealTerm ((ka.1 + 1) * pow2D) (r * (ka.2 : ℝ)) a2)) acc,
          q0Num ≤ x.1 := by
      intro cs r
      induction cs with
      | nil => intro acc h; exact h
      | cons hd tl ih =>
        intro acc h
        apply ih
        apply hadd_min _ _ _ (le_trans hq0_le_1n (Nat.le_mul_of_pos_left pow2D (by omega)))
        exact hadd_min _ _ _ (le_trans hq0_le_1n (Nat.le_mul_of_pos_left pow2D (by omega))) h
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons hd tl ih =>
      intro acc h
      exact ih _ (hinner _ _ acc h)
  have hfold_pw_min : ∀ (l : List ((Nat × Nat) × ℝ)) (acc : List (Nat × ℝ)),
      (∀ pt ∈ l, pt.1 ∈ powers) →
      (∀ x ∈ acc, q0Num ≤ x.1) →
      ∀ x ∈ l.foldl (fun a pt =>
        addScaledRealTerm pow2D (-pt.2) (addScaledRealTerm (pt.1.1 * 2 ^ (D - pt.1.2)) pt.2 a)) acc,
        q0Num ≤ x.1 := by
    intro l
    induction l with
    | nil => intro acc _ h; exact h
    | cons hd tl ih =>
      intro acc hl hacc
      apply ih _ (fun pt hpt => hl pt (by simp [hpt]))
      apply hadd_min _ _ _ hq0_le_1n
      apply hadd_min _ _ _ _ hacc
      have hhd_mem : hd.1 ∈ powers := hl hd (by simp)
      have hle_rat := hmin hd.1 hhd_mem
      have hleR : (dyadicToRat p0 : ℝ) ≤ (dyadicToRat hd.1 : ℝ) := by exact_mod_cast hle_rat
      have hp0_eq : (dyadicToRat p0 : ℝ) = (q0Num : ℝ) / (2 : ℝ) ^ D := by
        rw [dyadicToRat_cast]; unfold dyadicToReal
        have hpow : (2 : ℝ) ^ D = (2 : ℝ) ^ p0.2 * (2 : ℝ) ^ (D - p0.2) := by
          rw [← pow_add, Nat.add_sub_of_le (hD_le p0 hmem)]
        dsimp [q0Num]; push_cast; rw [hpow]
        have h2 : (2 : ℝ) ^ (D - p0.2) ≠ 0 := by positivity
        field_simp
      have hhd_eq : (dyadicToRat hd.1 : ℝ) = ((hd.1.1 * 2 ^ (D - hd.1.2) : Nat) : ℝ) / (2 : ℝ) ^ D := by
        rw [dyadicToRat_cast]; unfold dyadicToReal
        have hpow : (2 : ℝ) ^ D = (2 : ℝ) ^ hd.1.2 * (2 : ℝ) ^ (D - hd.1.2) := by
          rw [← pow_add, Nat.add_sub_of_le (hD_le hd.1 hhd_mem)]
        push_cast; rw [hpow]
        have h2 : (2 : ℝ) ^ (D - hd.1.2) ≠ 0 := by positivity
        field_simp
      rw [hp0_eq, hhd_eq] at hleR
      have hleR' : (q0Num : ℝ) ≤ ((hd.1.1 * 2 ^ (D - hd.1.2) : Nat) : ℝ) :=
        (div_le_div_iff_of_pos_right hpow2D_pos).mp hleR
      exact_mod_cast hleR'
  apply hfold_ch_min
  apply hfold_pw_min _ _ (fun pt hpt => (List.of_mem_zip hpt).1)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · exact hq0_le_1n
  · change q0Num ≤ 2 * pow2D
    omega

private lemma uScaledBallTerms_fst (powers : List (Nat × Nat)) (mMax : Nat)
    (bTh : List Ball48) (bt2 : Ball48) :
    (uScaledBallTerms powers mMax bTh bt2).1 = powers.foldl (fun acc p => Nat.max acc p.2) 0 :=
  rfl

private lemma uScaledRealTerms_fst (powers : List (Nat × Nat)) (mMax : Nat)
    (rTh : List ℝ) (t2Val : ℝ) :
    (uScaledRealTerms powers mMax rTh t2Val).1 = powers.foldl (fun acc p => Nat.max acc p.2) 0 :=
  rfl

private lemma powerConvexRBoxTerms_sound (B : MidRhoBasis) (rBox : RatInterval)
    {D : Nat} {dTerms : List (Nat × Ball48)}
    (hband : B.rhoLoR < B.rhoHiR)
    (hok : powerConvexRBoxTerms B rBox = some (D, dTerms))
    {ρ : ℝ} (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1) :
    ∃ (p0 : Nat × Nat) (prest : List (Nat × Nat)),
      B.powers = p0 :: prest ∧
      0 < dyadicToRat p0 ∧ dyadicToRat p0 ≤ 1 ∧
      (∀ p ∈ p0 :: prest, dyadicToRat p0 ≤ dyadicToRat p) ∧
      D = (uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt ρ)
        (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))).1 ∧
      TermsContains dTerms (curvScaledRealTerms D (p0.1 * 2 ^ (D - p0.2)) (ρ ^ 2)
        (uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt ρ)
          (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))).2) := by
  unfold powerConvexRBoxTerms at hok
  cases hpow : B.powers with
  | nil => simp [hpow] at hok
  | cons p0 prest =>
    simp only [hpow] at hok
    generalize hq0_def : dyadicToRat p0 = q0 at hok
    generalize hcondQ_def : (decide (0 < q0 ∧ q0 ≤ 1) && (p0 :: prest).all (fun p => decide (q0 ≤ dyadicToRat p))) = condQ at hok
    cases hcondQ : condQ
    · simp [hcondQ] at hok
    · simp only [hcondQ, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      generalize hbTh_def : B.thetaBall rBox = bTh at hok
      cases hth_ok : bTh.all (·.ok)
      · simp [hth_ok] at hok
      · simp only [hth_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        generalize hbr_def : rBox.toBall = br at hok
        generalize hbρSq_def : bSq br = bρSq at hok
        generalize hbH_def : bHRho br = bH at hok
        generalize hbt2_def : bEvalUT2 (p0 :: prest) B.mMax bTh bH = bt2 at hok
        generalize hcondB_def : (br.ok && bρSq.ok && bH.ok && bt2.ok) = condB at hok
        cases hcondB : condB
        · simp [hcondB] at hok
        · simp only [hcondB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          generalize huPair_def : uScaledBallTerms (p0 :: prest) B.mMax bTh bt2 = uPair at hok
          cases hu_ok : uPair.2.all (·.2.ok)
          · simp [hu_ok] at hok
          · simp only [hu_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
            generalize hq0Num_def : p0.1 * 2 ^ (uPair.1 - p0.2) = q0Num at hok
            generalize hdT_def : curvScaledBallTerms uPair.1 q0Num bρSq uPair.2 = dT at hok
            cases hd_ok : dT.all (·.2.ok)
            · simp [hd_ok] at hok
            · simp only [hd_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hok
              rcases hok with ⟨hD_eq', hd_eq'⟩
              subst hcondQ_def hcondB_def hq0_def
              have hq_pair := (Bool.and_eq_true _ _).mp hcondQ
              have hq0_bds := of_decide_eq_true hq_pair.1
              have hq_min : ∀ p ∈ p0 :: prest, dyadicToRat p0 ≤ dyadicToRat p := fun p hp =>
                of_decide_eq_true ((List.all_eq_true.mp hq_pair.2) p hp)
              have hb1 := (Bool.and_eq_true _ _).mp hcondB
              have hb2 := (Bool.and_eq_true _ _).mp hb1.1
              have hb3 := (Bool.and_eq_true _ _).mp hb2.1
              have hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ) := by
                rw [← hbTh_def]
                exact thetaEnclosure_sound B rBox hρ_mem hband (by rw [hbTh_def]; exact hth_ok)
              have hbr_c : br.contains ρ := by
                rw [← hbr_def]
                exact rBox.toBall_sound hρ_mem (by rw [hbr_def]; exact hb3.1)
              have hρSq_c : bρSq.contains (ρ ^ 2) := by
                rw [← hbρSq_def]
                have hsq := bSq_sound hbr_c (by rw [hbρSq_def]; exact hb3.2)
                simpa [sq] using hsq
              have hH_c : bH.contains (hRho ρ) := by
                rw [← hbH_def]
                exact bHRho_sound hbr_c hρ_abs (by rw [hbH_def]; exact hb2.2)
              have ht2_c : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ)) := by
                rw [← hbt2_def]
                exact bEvalUT2_sound (p0 :: prest) B.mMax hTh hH_c (by rw [hbt2_def]; exact hb1.2)
              have hu_tc : TermsContains uPair.2 (uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt ρ)
                  (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))).2 := by
                rw [← huPair_def]
                exact uScaledBallTerms_sound (p0 :: prest) B.mMax hTh ht2_c (by rw [huPair_def]; exact hu_ok)
              have hd_tc : TermsContains dT (curvScaledRealTerms uPair.1 q0Num (ρ ^ 2)
                  (uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt ρ)
                    (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))).2) := by
                rw [← hdT_def]
                exact curvScaledBallTerms_sound uPair.1 q0Num hρSq_c hu_tc (by rw [hdT_def]; exact hd_ok)
              have hD_u : uPair.1 = (uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt ρ)
                  (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))).1 := by
                rw [← huPair_def, uScaledBallTerms_fst, uScaledRealTerms_fst]
              have hD_r : D = (uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt ρ)
                  (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))).1 :=
                hD_eq'.symm.trans hD_u
              refine ⟨p0, prest, rfl, hq0_bds.1, hq0_bds.2, hq_min, hD_r, ?_⟩
              rw [← hd_eq', ← hD_eq']
              rw [← hq0Num_def] at hd_tc
              exact hd_tc

theorem uScaledRBoxTerms_sound (B : MidRhoBasis) (rBox : RatInterval)
    {D q0Num : Nat} {uTerms : List (Nat × Ball48)}
    (hband : B.rhoLoR < B.rhoHiR)
    (hok : uScaledRBoxTerms B rBox = some (D, q0Num, uTerms))
    {ρ : ℝ} (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1) :
    ∃ (p0 : Nat × Nat) (prest : List (Nat × Nat)),
      B.powers = p0 :: prest ∧
      0 < dyadicToRat p0 ∧ dyadicToRat p0 ≤ 1 ∧
      q0Num = p0.1 * 2 ^ (D - p0.2) ∧
      (∀ p ∈ p0 :: prest, dyadicToRat p0 ≤ dyadicToRat p) ∧
      (∀ c : ℝ, 0 < c →
        evalUBasis B ρ c = evalScaledTerms D
          (uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt ρ)
            (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))).2 c) ∧
      (∀ pa ∈ (uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt ρ)
        (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))).2,
        q0Num ≤ pa.1) ∧
      TermsContains uTerms
        (uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt ρ)
          (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))).2 := by
  unfold uScaledRBoxTerms at hok
  cases hpow : B.powers with
  | nil => simp [hpow] at hok
  | cons p0 prest =>
    simp only [hpow] at hok
    generalize hq0_def : dyadicToRat p0 = q0 at hok
    generalize hcondQ_def : (decide (0 < q0 ∧ q0 ≤ 1) && (p0 :: prest).all (fun p => decide (q0 ≤ dyadicToRat p))) = condQ at hok
    cases hcondQ : condQ
    · simp [hcondQ] at hok
    · simp only [hcondQ, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      generalize hbTh_def : B.thetaBall rBox = bTh at hok
      cases hth_ok : bTh.all (·.ok)
      · simp [hth_ok] at hok
      · simp only [hth_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        generalize hbr_def : rBox.toBall = br at hok
        generalize hbH_def : bHRho br = bH at hok
        generalize hbt2_def : bEvalUT2 (p0 :: prest) B.mMax bTh bH = bt2 at hok
        generalize hcondB_def : (br.ok && bH.ok && bt2.ok) = condB at hok
        cases hcondB : condB
        · simp [hcondB] at hok
        · simp only [hcondB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          generalize huPair_def : uScaledBallTerms (p0 :: prest) B.mMax bTh bt2 = uPair at hok
          cases hu_ok : uPair.2.all (·.2.ok)
          · simp [hu_ok] at hok
          · simp only [hu_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hok
            rcases hok with ⟨hD_eq', hq0Num_eq', hu_eq'⟩
            subst hcondQ_def hcondB_def hq0_def
            have hq_pair := (Bool.and_eq_true _ _).mp hcondQ
            have hq0_bds := of_decide_eq_true hq_pair.1
            have hq_min : ∀ p ∈ p0 :: prest, dyadicToRat p0 ≤ dyadicToRat p := fun p hp =>
              of_decide_eq_true ((List.all_eq_true.mp hq_pair.2) p hp)
            have hb1 := (Bool.and_eq_true _ _).mp hcondB
            have hb2 := (Bool.and_eq_true _ _).mp hb1.1
            have hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ) := by
              rw [← hbTh_def]
              exact thetaEnclosure_sound B rBox hρ_mem hband (by rw [hbTh_def]; exact hth_ok)
            have hbr_c : br.contains ρ := by
              rw [← hbr_def]
              exact rBox.toBall_sound hρ_mem (by rw [hbr_def]; exact hb2.1)
            have hH_c : bH.contains (hRho ρ) := by
              rw [← hbH_def]
              exact bHRho_sound hbr_c hρ_abs (by rw [hbH_def]; exact hb2.2)
            have ht2_c : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ)) := by
              rw [← hbt2_def]
              exact bEvalUT2_sound (p0 :: prest) B.mMax hTh hH_c (by rw [hbt2_def]; exact hb1.2)
            have hu_tc : TermsContains uPair.2 (uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt ρ)
                (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))).2 := by
              rw [← huPair_def]
              exact uScaledBallTerms_sound (p0 :: prest) B.mMax hTh ht2_c (by rw [huPair_def]; exact hu_ok)
            have hD_u : uPair.1 = (uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt ρ)
                (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))).1 := by
              rw [← huPair_def, uScaledBallTerms_fst, uScaledRealTerms_fst]
            have hD_r : D = (uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt ρ)
                (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))).1 :=
              hD_eq'.symm.trans hD_u
            refine ⟨p0, prest, rfl, hq0_bds.1, hq0_bds.2, hq0Num_eq'.symm.trans (by rw [hD_eq']), hq_min, ?_, ?_, ?_⟩
            · intro c hc
              have heq := uScaledTerms_evalU_eq (p0 :: prest) B.mMax (B.thetaAt ρ) (hRho ρ) hc
              rw [← hD_r] at heq
              unfold evalUBasis MidRhoBasis.powersQ
              rw [hpow]
              exact heq.symm
            · simpa [← hq0Num_eq', ← hD_eq', ← huPair_def, uScaledBallTerms_fst] using
                uScaledRealTerms_min_exp (p0 :: prest) B.mMax (B.thetaAt ρ)
                  (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))
                  p0 (by simp) hq_min hq0_bds.2
            · rw [← hu_eq']
              exact hu_tc

theorem powerConvexRect_sound (B : MidRhoBasis) (rBox cBox : RatInterval)
    (hband : B.rhoLoR < B.rhoHiR)
    (hok : powerConvexRect_ok B rBox cBox = true)
    {ρ c : ℝ} (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hc_mem : cBox.mem c) (hc_pos : 0 < c) :
    0 < evalUBasis B ρ c * evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c +
      (1 - ρ ^ 2) * (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c) ^ 2 := by
  unfold powerConvexRect_ok at hok
  cases hrb : powerConvexRBoxTerms B rBox with
  | none => simp [hrb] at hok
  | some val =>
    rcases val with ⟨D, dTerms⟩
    simp only [hrb] at hok
    obtain ⟨p0, prest, hpow, hq0_pos, hq0_le1, hq_min, hD_eq, hd_tc⟩ :=
      powerConvexRBoxTerms_sound B rBox hband hrb hρ_mem hρ_abs
    unfold powerConvexCBox_ok at hok
    dsimp only at hok
    have hcb1 := (Bool.and_eq_true _ _).mp hok
    have hcb2 := (Bool.and_eq_true _ _).mp hcb1.1
    have hcb3 := (Bool.and_eq_true _ _).mp hcb2.1
    have hbc_ok : cBox.toBall.ok = true := ((Bool.and_eq_true _ _).mp hcb1.2).1
    have hsum_pos : bIsPos (bListSum (dTerms.map fun x =>
        bMul x.2 (bPowDyadicDiffIv cBox cBox.toBall (x.1, D) (0, 0)))) = true :=
      ((Bool.and_eq_true _ _).mp hcb1.2).2
    have hsum_ok : (bListSum (dTerms.map fun x =>
        bMul x.2 (bPowDyadicDiffIv cBox cBox.toBall (x.1, D) (0, 0)))).ok = true :=
      ((Bool.and_eq_true _ _).mp hsum_pos).1
    have hbc_c : cBox.toBall.contains c := cBox.toBall_sound hc_mem hbc_ok
    set q0Num := p0.1 * 2 ^ (D - p0.2)
    set rU := uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt ρ)
      (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))
    set rD := curvScaledRealTerms D q0Num (ρ ^ 2) rU.2
    have hfa_eval_aux : ∀ (bD : List (Nat × Ball48)) (rD' : List (Nat × ℝ)),
        TermsContains bD rD' →
        (∀ p ∈ bD.map (fun x =>
            bMul x.2 (bPowDyadicDiffIv cBox cBox.toBall (x.1, D) (0, 0))), p.ok = true) →
        List.Forall₂ Ball48.contains
          (bD.map fun x => bMul x.2 (bPowDyadicDiffIv cBox cBox.toBall (x.1, D) (0, 0)))
          (rD'.map fun x => x.2 * c ^ ((x.1 : ℝ) / (2 : ℝ) ^ D)) := by
      intro bD rD' htc hall
      induction htc with
      | nil => simp
      | @cons pb pr btl rtl hhd htl ih =>
        simp only [List.map_cons]
        have hmul_ok : (bMul pb.2 (bPowDyadicDiffIv cBox cBox.toBall (pb.1, D) (0, 0))).ok = true :=
          hall _ (by simp)
        have hm_parts := bMul_ok_imp hmul_ok
        have hpow_c := bPowDyadicDiffIv_sound cBox (pb.1, D) (0, 0) hc_mem hbc_c hc_pos.le hm_parts.2
        have hdy0 : dyadicToReal (0, 0) = 0 := by unfold dyadicToReal; norm_num
        have hdy1 : dyadicToReal (pb.1, D) = (pb.1 : ℝ) / (2 : ℝ) ^ D := by
          unfold dyadicToReal; push_cast; rfl
        rw [hdy1, hdy0, sub_zero] at hpow_c
        have hpow_c' : (bPowDyadicDiffIv cBox cBox.toBall (pb.1, D) (0, 0)).contains
            (c ^ ((pr.1 : ℝ) / (2 : ℝ) ^ D)) := by
          rw [← hhd.1]; exact hpow_c
        exact List.Forall₂.cons (bMul_sound hhd.2 hpow_c' hmul_ok)
          (ih (fun p hp => hall p (by simp [hp])))
    have hfa_eval : List.Forall₂ Ball48.contains
        (dTerms.map fun x => bMul x.2 (bPowDyadicDiffIv cBox cBox.toBall (x.1, D) (0, 0)))
        (rD.map fun x => x.2 * c ^ ((x.1 : ℝ) / (2 : ℝ) ^ D)) := by
      apply hfa_eval_aux dTerms rD hd_tc
      have aux_foldl : ∀ (l : List Ball48) (z : Ball48),
          (l.foldl bAdd z).ok = true → ∀ x ∈ l, x.ok = true := by
        intro l
        induction l with
        | nil => intro _ _ x hx; simp at hx
        | cons hd tl ih =>
          intro z h x hx
          have h1 : ∀ (l' : List Ball48) (z' : Ball48),
              (l'.foldl bAdd z').ok = true → z'.ok = true := by
            intro l'
            induction l' with
            | nil => intro z' h'; exact h'
            | cons hd' tl' ih' =>
              intro z' h'; exact (bAdd_ok_imp (ih' _ h')).1
          rcases List.mem_cons.mp hx with hxeq | htl
          · rw [hxeq]; exact (bAdd_ok_imp (h1 tl (bAdd z hd) h)).2
          · exact ih _ h x htl
      exact aux_foldl _ b0 hsum_ok
    have hsum_c := bListSum_sound hfa_eval hsum_ok
    have hscaled_pos : 0 < evalScaledTerms D rD c :=
      bIsPos_sound hsum_pos hsum_c
    have hmin_rU : ∀ pa ∈ rU.2, q0Num ≤ pa.1 := by
      have hmin' := uScaledRealTerms_min_exp (p0 :: prest) B.mMax (B.thetaAt ρ)
        (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt ρ) (hRho ρ))
        p0 (by simp) hq_min hq0_le1
      have hD_fold : (p0 :: prest).foldl (fun acc p => Nat.max acc p.2) 0 = D := by
        rw [hD_eq]; rfl
      simpa [q0Num, rU, hD_fold] using hmin'
    have hcurv_eq := curvScaledTerms_eq D q0Num ρ rU.2 hmin_rU hc_pos
    have hderivs := evalUBasis_derivs_of_uTerms B ρ hc_pos
    have hpows_eq : B.powersQ = (p0 :: prest).map dyadicToRat := by
      unfold MidRhoBasis.powersQ; rw [hpow]
    have hu1_eq : (uScaledRealTerms B.powers B.mMax (B.thetaAt ρ)
        (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))).1 = D := by
      rw [hpow]; exact hD_eq.symm
    have hu2_eq : (uScaledRealTerms B.powers B.mMax (B.thetaAt ρ)
        (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))).2 = rU.2 := by
      dsimp [rU]; rw [hpow, hpows_eq]
    have hev_u : evalUBasis B ρ c = evalScaledTerms D rU.2 c := by
      rw [← hu1_eq, ← hu2_eq]; exact hderivs.1
    have hev_u' : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c =
        evalScaledTerms' D rU.2 c := by
      rw [← hu1_eq, ← hu2_eq]; exact hderivs.2.1
    have hev_u'' : evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c =
        evalScaledTerms'' D rU.2 c := by
      rw [← hu1_eq, ← hu2_eq]; exact hderivs.2.2
    rw [hev_u, hev_u', hev_u'']
    have hscaled_eq : c ^ (2 - 2 * ((q0Num : ℝ) / (2 : ℝ) ^ D)) *
        (evalScaledTerms D rU.2 c * evalScaledTerms'' D rU.2 c +
          (1 - ρ ^ 2) * (evalScaledTerms' D rU.2 c) ^ 2) > 0 := by
      rw [← hcurv_eq]; exact hscaled_pos
    exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hc_pos _)).mp hscaled_eq

/-- Insert a rational into a sorted deduplicated list. -/
def insertSortedQ (x : ℚ) : List ℚ → List ℚ
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSortedQ x ys

def adjacentPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: adjacentPairs (b :: rest)

def isChainLeQ : List ℚ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isChainLeQ (b :: rest)

private lemma exists_pair_mem_of_chain {x : ℝ} {lo hi : ℚ} {pts : List ℚ}
    (hlt : lo < hi) (hhead : pts.head? = some lo) (hlast : pts.getLast? = some hi)
    (hchain : isChainLeQ pts = true)
    (hx_lo : (lo : ℝ) ≤ x) (hx_hi : x ≤ (hi : ℝ)) :
    ∃ p ∈ adjacentPairs pts, (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ) := by
  induction pts generalizing lo with
  | nil => simp at hhead
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd (hhead.symm.trans hlast) hlt.ne
    | cons b rest' =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      unfold isChainLeQ at hchain
      have hc := (Bool.and_eq_true _ _).mp hchain
      by_cases hxb : x ≤ (b : ℝ)
      · exact ⟨(a, b), by simp [adjacentPairs], hx_lo, hxb⟩
      · have hbx : (b : ℝ) < x := lt_of_not_ge hxb
        have hb_lt_hi : b < hi := by
          have : (b : ℝ) < (hi : ℝ) := lt_of_lt_of_le hbx hx_hi
          exact_mod_cast this
        have hlast' : (b :: rest').getLast? = some hi := by
          simpa using hlast
        obtain ⟨p, hp_mem, hp1, hp2⟩ := ih hb_lt_hi rfl hlast' hc.2 hbx.le
        exact ⟨p, by simp [adjacentPairs, hp_mem], hp1, hp2⟩

/-- Decidable grid checker verifying that `rects` covers `[rMin, rMax] × [0, cMax]` and
    `powerConvexRect_ok` holds on every rectangle (grouping `rBox` precomputation by `rBox`). -/
def powerConvexGrid_ok (B : MidRhoBasis) (rMin rMax cMax : ℚ)
    (rects : List (RatInterval × RatInterval)) : Bool :=
  let bndsOk :=
    decide (0 < rMin ∧ rMin < rMax ∧ rMax < 1 ∧ 0 < cMax ∧ cMax ≤ 1) &&
    decide (B.rhoLoQ < B.rhoHiQ) &&
    B.powers.all (fun p => decide (0 < p.1))
  let rectsOk := rects.all (fun rc =>
    !(Nat.beq rc.1.loD 0) && !(Nat.beq rc.1.hiD 0) &&
    powerConvexRect_ok B rc.1 rc.2)
  let rPtsRaw := rects.foldl (fun acc rc =>
    let r1 := (rc.1.loN : ℚ) / (rc.1.loD : ℚ)
    let r2 := (rc.1.hiN : ℚ) / (rc.1.hiD : ℚ)
    let acc1 := if rMin ≤ r1 && r1 ≤ rMax then insertSortedQ r1 acc else acc
    if rMin ≤ r2 && r2 ≤ rMax then insertSortedQ r2 acc1 else acc1)
    (insertSortedQ rMax [rMin])
  let cPtsRaw := rects.foldl (fun acc rc =>
    let c1 := (rc.2.loN : ℚ) / (rc.2.loD : ℚ)
    let c2 := (rc.2.hiN : ℚ) / (rc.2.hiD : ℚ)
    let acc1 := if 0 ≤ c1 && c1 ≤ cMax then insertSortedQ c1 acc else acc
    if 0 ≤ c2 && c2 ≤ cMax then insertSortedQ c2 acc1 else acc1)
    (insertSortedQ cMax [0])
  let gridOk :=
    (rPtsRaw.head? == some rMin) && (rPtsRaw.getLast? == some rMax) && isChainLeQ rPtsRaw &&
    (cPtsRaw.head? == some 0) && (cPtsRaw.getLast? == some cMax) && isChainLeQ cPtsRaw &&
    (adjacentPairs rPtsRaw).all (fun rp =>
      (adjacentPairs cPtsRaw).all (fun cp =>
        rects.any (fun rc =>
          let rLo := (rc.1.loN : ℚ) / (rc.1.loD : ℚ)
          let rHi := (rc.1.hiN : ℚ) / (rc.1.hiD : ℚ)
          let cLo := (rc.2.loN : ℚ) / (rc.2.loD : ℚ)
          let cHi := (rc.2.hiN : ℚ) / (rc.2.hiD : ℚ)
          decide (rLo ≤ rp.1 ∧ rp.2 ≤ rHi ∧ cLo ≤ cp.1 ∧ cp.2 ≤ cHi))))
  bndsOk && rectsOk && gridOk

/-- Soundness of `powerConvexGrid_ok` given positivity of `evalUBasis B ρ` on `(0, cMax]`. -/
theorem powerConvexGrid_sound_of_pos
    (B : MidRhoBasis) (rMin rMax cMax : ℚ) (rects : List (RatInterval × RatInterval))
    (hok : powerConvexGrid_ok B rMin rMax cMax rects = true)
    {ρ : ℝ} (hρ_lo : (rMin : ℝ) ≤ ρ) (hρ_hi : ρ ≤ (rMax : ℝ))
    (hpos : ∀ c : ℝ, 0 < c → c ≤ (cMax : ℝ) → 0 < evalUBasis B ρ c)
    {c₀ c₁ : ℝ} (hc0_0 : 0 ≤ c₀) (hc01 : c₀ < c₁) (hc1_max : c₁ ≤ (cMax : ℝ)) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ false := by
  unfold powerConvexGrid_ok at hok
  dsimp only at hok
  have hp1 := (Bool.and_eq_true _ _).mp hok
  have hp2 := (Bool.and_eq_true _ _).mp hp1.1
  have hbnds := (Bool.and_eq_true _ _).mp hp2.1
  have hbnds1 := (Bool.and_eq_true _ _).mp hbnds.1
  have hQ := of_decide_eq_true hbnds1.1
  have hbandQ : B.rhoLoQ < B.rhoHiQ := of_decide_eq_true hbnds1.2
  have hq_pos : ∀ p ∈ B.powers, 0 < p.1 := fun p hp =>
    of_decide_eq_true ((List.all_eq_true.mp hbnds.2) p hp)
  have hrects_all : ∀ rc ∈ rects, !(Nat.beq rc.1.loD 0) && !(Nat.beq rc.1.hiD 0) &&
      powerConvexRect_ok B rc.1 rc.2 = true := fun rc hrc =>
    (List.all_eq_true.mp hp2.2) rc hrc
  have hg1 := (Bool.and_eq_true _ _).mp hp1.2
  have hg2 := (Bool.and_eq_true _ _).mp hg1.1
  have hg3 := (Bool.and_eq_true _ _).mp hg2.1
  have hg4 := (Bool.and_eq_true _ _).mp hg3.1
  have hg5 := (Bool.and_eq_true _ _).mp hg4.1
  have hg6 := (Bool.and_eq_true _ _).mp hg5.1
  have hr_head : (rects.foldl (fun acc rc =>
      let r1 := (rc.1.loN : ℚ) / (rc.1.loD : ℚ)
      let r2 := (rc.1.hiN : ℚ) / (rc.1.hiD : ℚ)
      let acc1 := if rMin ≤ r1 && r1 ≤ rMax then insertSortedQ r1 acc else acc
      if rMin ≤ r2 && r2 ≤ rMax then insertSortedQ r2 acc1 else acc1)
      (insertSortedQ rMax [rMin])).head? = some rMin := beq_iff_eq.mp hg6.1
  have hr_last : (rects.foldl (fun acc rc =>
      let r1 := (rc.1.loN : ℚ) / (rc.1.loD : ℚ)
      let r2 := (rc.1.hiN : ℚ) / (rc.1.hiD : ℚ)
      let acc1 := if rMin ≤ r1 && r1 ≤ rMax then insertSortedQ r1 acc else acc
      if rMin ≤ r2 && r2 ≤ rMax then insertSortedQ r2 acc1 else acc1)
      (insertSortedQ rMax [rMin])).getLast? = some rMax := beq_iff_eq.mp hg6.2
  have hr_chain := hg5.2
  have hc_head : (rects.foldl (fun acc rc =>
      let c1 := (rc.2.loN : ℚ) / (rc.2.loD : ℚ)
      let c2 := (rc.2.hiN : ℚ) / (rc.2.hiD : ℚ)
      let acc1 := if 0 ≤ c1 && c1 ≤ cMax then insertSortedQ c1 acc else acc
      if 0 ≤ c2 && c2 ≤ cMax then insertSortedQ c2 acc1 else acc1)
      (insertSortedQ cMax [0])).head? = some 0 := beq_iff_eq.mp hg4.2
  have hc_last : (rects.foldl (fun acc rc =>
      let c1 := (rc.2.loN : ℚ) / (rc.2.loD : ℚ)
      let c2 := (rc.2.hiN : ℚ) / (rc.2.hiD : ℚ)
      let acc1 := if 0 ≤ c1 && c1 ≤ cMax then insertSortedQ c1 acc else acc
      if 0 ≤ c2 && c2 ≤ cMax then insertSortedQ c2 acc1 else acc1)
      (insertSortedQ cMax [0])).getLast? = some cMax := beq_iff_eq.mp hg3.2
  have hc_chain := hg2.2
  have hcov := hg1.2
  obtain ⟨rp, hrp_mem, hrp1, hrp2⟩ := exists_pair_mem_of_chain hQ.2.1 hr_head hr_last hr_chain hρ_lo hρ_hi
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by exact_mod_cast hQ.1) hρ_lo
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρ_hi (by exact_mod_cast hQ.2.2.1)
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  have hband : B.rhoLoR < B.rhoHiR := by
    have hR : (B.rhoLoQ : ℝ) < (B.rhoHiQ : ℝ) := by exact_mod_cast hbandQ
    unfold MidRhoBasis.rhoLoQ MidRhoBasis.rhoHiQ at hR
    unfold MidRhoBasis.rhoLoR MidRhoBasis.rhoHiR
    push_cast at hR
    exact hR
  have hcmax_pos : (0 : ℝ) < (cMax : ℝ) := by exact_mod_cast hQ.2.2.2.1
  have hcont : ContinuousOn (evalUBasis B ρ) (Set.Icc 0 (cMax : ℝ)) := by
    refine (continuousOn_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ?_).mono ?_
    · intro q hqm
      unfold MidRhoBasis.powersQ at hqm
      rw [List.mem_map] at hqm
      rcases hqm with ⟨p, hp, rfl⟩
      rw [dyadicToRat_cast]; unfold dyadicToReal
      exact div_pos (by exact_mod_cast hq_pos p hp) (by positivity)
    · intro x hx
      exact ⟨hx.1, le_trans hx.2 (by exact_mod_cast hQ.2.2.2.2)⟩
  have hU0 : evalUBasis B ρ 0 = 0 := evalUBasis_zero B hq_pos ρ
  have hUb : 0 < evalUBasis B ρ (cMax : ℝ) := hpos (cMax : ℝ) hcmax_pos le_rfl
  have hU_pos : ∀ c ∈ Set.Ioo 0 (cMax : ℝ), 0 < evalUBasis B ρ c :=
    fun c hc => hpos c hc.1 hc.2.le
  have hdiff1 : ∀ c ∈ Set.Ioo 0 (cMax : ℝ), DifferentiableAt ℝ (evalUBasis B ρ) c :=
    fun c hc => (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc.1).differentiableAt
  have hdiff2 : ∀ c ∈ Set.Ioo 0 (cMax : ℝ),
      DifferentiableAt ℝ (deriv (evalUBasis B ρ)) c := by
    intro c hc
    have hev : deriv (evalUBasis B ρ) =ᶠ[nhds c] evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) := by
      filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hc.1] with y hy
      exact (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hy).deriv
    exact ((hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc.1).differentiableAt).congr_of_eventuallyEq hev
  have hcurv : ∀ c ∈ Set.Ioo 0 (cMax : ℝ),
      0 ≤ evalUBasis B ρ c * deriv (deriv (evalUBasis B ρ)) c +
        (1 - ρ ^ 2) * (deriv (evalUBasis B ρ) c) ^ 2 := by
    intro c hc
    obtain ⟨cp, hcp_mem, hcp1, hcp2⟩ := exists_pair_mem_of_chain hQ.2.2.2.1 hc_head hc_last hc_chain
      hc.1.le hc.2.le
    have hall_cp := (List.all_eq_true.mp hcov) rp hrp_mem
    have hrc_ex := List.any_eq_true.mp ((List.all_eq_true.mp hall_cp) cp hcp_mem)
    rcases hrc_ex with ⟨rc, hrc_mem, hrc_bds⟩
    have hrc_dec := of_decide_eq_true hrc_bds
    have hrc_ok := hrects_all rc hrc_mem
    have hrc_p := (Bool.and_eq_true _ _).mp hrc_ok
    have hρ_rc : rc.1.mem ρ := by
      unfold RatInterval.mem
      have h1 : ((rc.1.loN : ℚ) / (rc.1.loD : ℚ) : ℝ) ≤ (rp.1 : ℝ) := by exact_mod_cast hrc_dec.1
      have h2 : (rp.2 : ℝ) ≤ ((rc.1.hiN : ℚ) / (rc.1.hiD : ℚ) : ℝ) := by exact_mod_cast hrc_dec.2.1
      push_cast at h1 h2
      exact ⟨le_trans h1 hrp1, le_trans hrp2 h2⟩
    have hc_rc : rc.2.mem c := by
      unfold RatInterval.mem
      have h1 : ((rc.2.loN : ℚ) / (rc.2.loD : ℚ) : ℝ) ≤ (cp.1 : ℝ) := by exact_mod_cast hrc_dec.2.2.1
      have h2 : (cp.2 : ℝ) ≤ ((rc.2.hiN : ℚ) / (rc.2.hiD : ℚ) : ℝ) := by exact_mod_cast hrc_dec.2.2.2
      push_cast at h1 h2
      exact ⟨le_trans h1 hcp1, le_trans hcp2 h2⟩
    have hrect_pos := powerConvexRect_sound B rc.1 rc.2 hband hrc_p.2 hρ_rc hρ_abs hc_rc hc.1
    have hd1 : deriv (evalUBasis B ρ) c = evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c :=
      (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc.1).deriv
    have hd2 : deriv (deriv (evalUBasis B ρ)) c =
        evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c := by
      have hev : deriv (evalUBasis B ρ) =ᶠ[nhds c] evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) := by
        filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hc.1] with y hy
        exact (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hy).deriv
      rw [hev.deriv_eq]
      exact (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc.1).deriv
    rw [hd1, hd2]
    exact hrect_pos.le
  exact powerConvex_dualCert_exists hρ0 hρ1 hcmax_pos hcont hU0 hUb hU_pos hdiff1 hdiff2 hcurv
    hc0_0 hc01 hc1_max

/-- Soundness of `powerConvexGrid_ok` when `evalUBasis B ρ` is concave on `[0, 1]`
    (automatically implying `evalUBasis B ρ c ≥ c > 0` on `(0, 1]`). -/
theorem powerConvexGrid_sound
    (B : MidRhoBasis) (rMin rMax cMax : ℚ) (rects : List (RatInterval × RatInterval))
    (hok : powerConvexGrid_ok B rMin rMax cMax rects = true)
    {ρ : ℝ} (hρ_lo : (rMin : ℝ) ≤ ρ) (hρ_hi : ρ ≤ (rMax : ℝ))
    (hconc : ConcaveOn ℝ (Set.Icc 0 1) (evalUBasis B ρ))
    {c₀ c₁ : ℝ} (hc0_0 : 0 ≤ c₀) (hc01 : c₀ < c₁) (hc1_max : c₁ ≤ (cMax : ℝ)) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ false := by
  have hcMax_le1 : (cMax : ℝ) ≤ 1 := by
    unfold powerConvexGrid_ok at hok
    have hp1 := (Bool.and_eq_true _ _).mp hok
    have hp2 := (Bool.and_eq_true _ _).mp hp1.1
    have hbnds := (Bool.and_eq_true _ _).mp hp2.1
    have hbnds1 := (Bool.and_eq_true _ _).mp hbnds.1
    have hQ := of_decide_eq_true hbnds1.1
    exact_mod_cast hQ.2.2.2.2
  have hq_pos : ∀ p ∈ B.powers, 0 < p.1 := by
    unfold powerConvexGrid_ok at hok
    have hp1 := (Bool.and_eq_true _ _).mp hok
    have hp2 := (Bool.and_eq_true _ _).mp hp1.1
    have hbnds := (Bool.and_eq_true _ _).mp hp2.1
    exact fun p hp => of_decide_eq_true ((List.all_eq_true.mp hbnds.2) p hp)
  have hpos : ∀ c : ℝ, 0 < c → c ≤ (cMax : ℝ) → 0 < evalUBasis B ρ c := by
    intro c hc0 hc_le
    have hc1 : c ≤ 1 := le_trans hc_le hcMax_le1
    have hcv := hconc.2 (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
      (by linarith : 0 ≤ 1 - c) hc0.le (by ring)
    have hU0 : evalUBasis B ρ 0 = 0 := evalUBasis_zero B hq_pos ρ
    have hU1 : evalUBasis B ρ 1 = 1 := evalUBasis_one B ρ
    have hid : (1 - c) • (0 : ℝ) + c • (1 : ℝ) = c := by simp [smul_eq_mul]
    rw [hid, hU0, hU1] at hcv
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hcv
    linarith
  exact powerConvexGrid_sound_of_pos B rMin rMax cMax rects hok hρ_lo hρ_hi hpos hc0_0 hc01 hc1_max

end ScaledCurvatureChecker

end MflConj39PowerConvex
