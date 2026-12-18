/-
  Milestone C1: Independent Analytical Slab Extension (`1/16 ≤ |ρ| ≤ 19/256`)
  for Conjecture 3.9 (`MflConj39.Conj39At n ρ`).

  Design:
  - Standalone module; does NOT modify any `SmallRhoV2*.lean` or `Conj39SmallRhoV2*.lean`.
  - Proves the analytical foundations and generalized moment bounds needed for
    `1/16 ≤ ρ ≤ 19/256`:
    1. Exact signed-cubic algebraic identity and pointwise `s₁` majorant (`zone2a_s1_signed_majorant`)
       retaining the signed cubic `-(1/16)*(c^(-5/2)-(1-c)^(-5/2))*Z^3` and full quartic
       `(5/128)*(c^(-7/2)+(1-c)^(-7/2))*Z^4` (eliminating `Zn^3` and `Zn^4` half-moments).
    2. Empty Zone 3a collar & `|μ| ≤ 3/32` dispatch (`zone3_collar_empty_dispatch`) and
       `QStab.omega` second-difference lower bound on `[1/16, 19/256]` (`omega_second_diff_lb_ext`).
    3. Quartic RHS deficit lower bound (`rhs_deficit_quartic_lb_ext` & `rhs_deficit_quartic_slab_lb`)
       with `ρ^2 ≥ 1/256` for Zone 2b.
    4. Generalized moment bounds for `0 < ρ ≤ 19/256` (`E_Z_sq_le_zone2V1_ext`,
       `E_T_sub_E_pow4_le_ext`, `E_T_sub_E_pow3_le_ext`, `E_Z_pow3_signed_le_ext`,
       `near_dictator_delta_and_varU2_ext`).
-/

import Lib.Conj39Statement
import Lib.SmallRhoV2Core
import Lib.SmallRhoV2Ext19_256

namespace Conj39SmallRhoExt

open QStab SmallRhoV2HC SmallRhoV2FKN SmallRhoV2Bellman SmallRhoV2Zone2 SmallRhoV2Zone3
  SmallRhoV2Cross SmallRhoV2Core SmallRhoV2Ext19_256 Finset

/-! ## 1. Signed-Cubic Algebraic Identity and Zone 2a Pointwise Majorant -/

/-- Exact pointwise polynomial identity for `t = √(1 - u)`:
    `128 * (u/2 + u^2/8 + u^3/16 + 5*u^4/128 - (1 - √(1-u))) = (t-1)^5 * (5*t^3 + 25*t^2 + 47*t + 35)`. -/
theorem one_sub_sqrt_quartic_poly_id {u : ℝ} (hu : u ≤ 1) :
    let t := Real.sqrt (1 - u)
    128 * (u / 2 + u ^ 2 / 8 + u ^ 3 / 16 + 5 * u ^ 4 / 128 - (1 - t)) =
      (t - 1) ^ 5 * (5 * t ^ 3 + 25 * t ^ 2 + 47 * t + 35) :=
  SmallRhoV2Ext19_256.one_sub_sqrt_quartic_poly_id hu

/-- For `u ≤ 0`, `t = √(1 - u) ≥ 1`, so `1 - √(1 - u) ≤ u/2 + u^2/8 + u^3/16 + 5*u^4/128`. -/
theorem one_sub_sqrt_le_quartic_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    1 - Real.sqrt (1 - u) ≤ u / 2 + u ^ 2 / 8 + u ^ 3 / 16 + 5 * u ^ 4 / 128 :=
  SmallRhoV2Ext19_256.one_sub_sqrt_le_quartic_of_nonpos hu

private lemma rpow_neg_half_odd_ext {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x ^ (-(2 * (k : ℝ) + 1) / 2) = 1 / (x ^ k * Real.sqrt x) := by
  rw [show -(2 * (k : ℝ) + 1) / 2 = -((k : ℝ) + 1 / 2) by ring,
    Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_natCast, ← Real.sqrt_eq_rpow, one_div]

/-- Zone 2a signed-cubic + full-quartic pointwise majorant for `s₁`:
    for `0 < c ≤ 1/2` and `-c ≤ Z ≤ 1 - c` (with `Zn = max (-Z) 0`, `Zp = max Z 0`),
    the cubic term carries the exact signed `- (1/16) * (c^(-5/2) - (1-c)^(-5/2)) * Z^3`
    and the quartic term carries the full `(5/128) * (c^(-7/2) + (1-c)^(-7/2)) * Z^4`,
    eliminating half-third and half-fourth moments (`Zn^3`, `Zn^4`). -/
theorem zone2a_s1_signed_majorant {c Z : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    (hZ0 : -c ≤ Z) (hZ1 : Z ≤ 1 - c) :
    let Zn := max (-Z) 0
    let Zp := max Z 0
    s1 c - s1 (c + Z) + s1Deriv c * Z ≤
      zone2A2 c * Z ^ 2 -
      (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) * Z ^ 3 +
      (5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) + (1 - c) ^ (-(7 : ℝ) / 2)) * Z ^ 4 +
      (7 / 256 : ℝ) * (c ^ (-(9 : ℝ) / 2) * Zn ^ 5 + (1 - c) ^ (-(9 : ℝ) / 2) * Zp ^ 5) +
      (1 / 40 : ℝ) * (c ^ (-(11 : ℝ) / 2) * Zn ^ 6 + (1 - c) ^ (-(11 : ℝ) / 2) * Zp ^ 6) +
      (283 / 1280 : ℝ) * (c ^ (-(15 : ℝ) / 2) * Zn ^ 8 + (1 - c) ^ (-(15 : ℝ) / 2) * Zp ^ 8) := by
  intro Zn Zp
  have homc_pos : 0 < 1 - c := by linarith
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hs1c_pos : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr homc_pos
  have hcZ_nn : 0 ≤ c + Z := by linarith
  have h1cZ_nn : 0 ≤ 1 - (c + Z) := by linarith
  have hrt1 : Real.sqrt c * Real.sqrt (1 - (-Z / c)) = Real.sqrt (c + Z) := by
    rw [← Real.sqrt_mul hc0.le]
    congr 1
    field_simp [hc0.ne']
    ring
  have hrt2 : Real.sqrt (1 - c) * Real.sqrt (1 - Z / (1 - c)) = Real.sqrt (1 - (c + Z)) := by
    rw [← Real.sqrt_mul homc_pos.le]
    congr 1
    field_simp [homc_pos.ne']
    ring
  have hsplit : s1 c - s1 (c + Z) + s1Deriv c * Z =
      Real.sqrt c * (1 - Real.sqrt (1 - (-Z / c)) - (-Z / c) / 2) +
      Real.sqrt (1 - c) * (1 - Real.sqrt (1 - Z / (1 - c)) - (Z / (1 - c)) / 2) := by
    have hl1 : Real.sqrt c * (1 - Real.sqrt (1 - (-Z / c)) - (-Z / c) / 2) =
        Real.sqrt c - Real.sqrt (c + Z) + Z / (2 * Real.sqrt c) := by
      rw [mul_sub, mul_sub, mul_one, hrt1]
      field_simp [hc0.ne', hsc_pos.ne']
      ring_nf
      rw [Real.sq_sqrt hc0.le]
    have hl2 : Real.sqrt (1 - c) * (1 - Real.sqrt (1 - Z / (1 - c)) - (Z / (1 - c)) / 2) =
        Real.sqrt (1 - c) - Real.sqrt (1 - (c + Z)) - Z / (2 * Real.sqrt (1 - c)) := by
      rw [mul_sub, mul_sub, mul_one, hrt2]
      field_simp [homc_pos.ne', hs1c_pos.ne']
      ring_nf
      rw [Real.sq_sqrt homc_pos.le]
      ring
    unfold s1 s1Deriv
    rw [hl1, hl2]
    ring
  have hc32 : c ^ (-(3 : ℝ) / 2) = 1 / (c * Real.sqrt c) := by
    rw [show (-(3 : ℝ) / 2) = -(2 * ((1 : ℕ) : ℝ) + 1) / 2 by norm_num,
      rpow_neg_half_odd_ext hc0 1, pow_one]
  have hc52 : c ^ (-(5 : ℝ) / 2) = 1 / (c ^ 2 * Real.sqrt c) := by
    rw [show (-(5 : ℝ) / 2) = -(2 * ((2 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd_ext hc0 2]
  have hc72 : c ^ (-(7 : ℝ) / 2) = 1 / (c ^ 3 * Real.sqrt c) := by
    rw [show (-(7 : ℝ) / 2) = -(2 * ((3 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd_ext hc0 3]
  have hc92 : c ^ (-(9 : ℝ) / 2) = 1 / (c ^ 4 * Real.sqrt c) := by
    rw [show (-(9 : ℝ) / 2) = -(2 * ((4 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd_ext hc0 4]
  have hc112 : c ^ (-(11 : ℝ) / 2) = 1 / (c ^ 5 * Real.sqrt c) := by
    rw [show (-(11 : ℝ) / 2) = -(2 * ((5 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd_ext hc0 5]
  have hc152 : c ^ (-(15 : ℝ) / 2) = 1 / (c ^ 7 * Real.sqrt c) := by
    rw [show (-(15 : ℝ) / 2) = -(2 * ((7 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd_ext hc0 7]
  have h1c32 : (1 - c) ^ (-(3 : ℝ) / 2) = 1 / ((1 - c) * Real.sqrt (1 - c)) := by
    rw [show (-(3 : ℝ) / 2) = -(2 * ((1 : ℕ) : ℝ) + 1) / 2 by norm_num,
      rpow_neg_half_odd_ext homc_pos 1, pow_one]
  have h1c52 : (1 - c) ^ (-(5 : ℝ) / 2) = 1 / ((1 - c) ^ 2 * Real.sqrt (1 - c)) := by
    rw [show (-(5 : ℝ) / 2) = -(2 * ((2 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd_ext homc_pos 2]
  have h1c72 : (1 - c) ^ (-(7 : ℝ) / 2) = 1 / ((1 - c) ^ 3 * Real.sqrt (1 - c)) := by
    rw [show (-(7 : ℝ) / 2) = -(2 * ((3 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd_ext homc_pos 3]
  have h1c92 : (1 - c) ^ (-(9 : ℝ) / 2) = 1 / ((1 - c) ^ 4 * Real.sqrt (1 - c)) := by
    rw [show (-(9 : ℝ) / 2) = -(2 * ((4 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd_ext homc_pos 4]
  have h1c112 : (1 - c) ^ (-(11 : ℝ) / 2) = 1 / ((1 - c) ^ 5 * Real.sqrt (1 - c)) := by
    rw [show (-(11 : ℝ) / 2) = -(2 * ((5 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd_ext homc_pos 5]
  have h1c152 : (1 - c) ^ (-(15 : ℝ) / 2) = 1 / ((1 - c) ^ 7 * Real.sqrt (1 - c)) := by
    rw [show (-(15 : ℝ) / 2) = -(2 * ((7 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd_ext homc_pos 7]
  rw [hsplit]
  unfold zone2A2
  rw [hc32, hc52, hc72, hc92, hc112, hc152,
    h1c32, h1c52, h1c72, h1c92, h1c112, h1c152]
  have hsc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
  have hs1c_sq : Real.sqrt (1 - c) ^ 2 = 1 - c := Real.sq_sqrt homc_pos.le
  rcases le_total Z 0 with hZ_le | hZ_ge
  · have hZn : Zn = -Z := max_eq_left (by linarith)
    have hZp : Zp = 0 := max_eq_right hZ_le
    have hu1_0 : 0 ≤ -Z / c := div_nonneg (by linarith) hc0.le
    have hu1_1 : -Z / c ≤ 1 := (div_le_one hc0).mpr (by linarith)
    have hu2_0 : Z / (1 - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hZ_le homc_pos.le
    have hm1 := zone2a_u8_majorant_nonneg hu1_0 hu1_1
    have hm2 := one_sub_sqrt_le_quartic_of_nonpos hu2_0
    have hm1' : Real.sqrt c * (1 - Real.sqrt (1 - (-Z / c)) - (-Z / c) / 2) ≤
        Real.sqrt c * ((-Z / c) ^ 2 / 8 + (-Z / c) ^ 3 / 16 + 5 * (-Z / c) ^ 4 / 128 +
          7 * (-Z / c) ^ 5 / 256 + (-Z / c) ^ 6 / 40 + 283 * (-Z / c) ^ 8 / 1280) := by
      apply mul_le_mul_of_nonneg_left _ hsc_pos.le
      linarith
    have hm2' : Real.sqrt (1 - c) * (1 - Real.sqrt (1 - Z / (1 - c)) - (Z / (1 - c)) / 2) ≤
        Real.sqrt (1 - c) * ((Z / (1 - c)) ^ 2 / 8 + (Z / (1 - c)) ^ 3 / 16 +
          5 * (Z / (1 - c)) ^ 4 / 128) := by
      apply mul_le_mul_of_nonneg_left _ hs1c_pos.le
      linarith
    have hcomb := add_le_add hm1' hm2'
    have hrhs_eq :
        Real.sqrt c * ((-Z / c) ^ 2 / 8 + (-Z / c) ^ 3 / 16 + 5 * (-Z / c) ^ 4 / 128 +
          7 * (-Z / c) ^ 5 / 256 + (-Z / c) ^ 6 / 40 + 283 * (-Z / c) ^ 8 / 1280) +
        Real.sqrt (1 - c) * ((Z / (1 - c)) ^ 2 / 8 + (Z / (1 - c)) ^ 3 / 16 +
          5 * (Z / (1 - c)) ^ 4 / 128) =
        1 / 8 * (1 / (c * Real.sqrt c) + 1 / ((1 - c) * Real.sqrt (1 - c))) * Z ^ 2 -
        1 / 16 * (1 / (c ^ 2 * Real.sqrt c) - 1 / ((1 - c) ^ 2 * Real.sqrt (1 - c))) * Z ^ 3 +
        5 / 128 * (1 / (c ^ 3 * Real.sqrt c) + 1 / ((1 - c) ^ 3 * Real.sqrt (1 - c))) * Z ^ 4 +
        7 / 256 * (1 / (c ^ 4 * Real.sqrt c) * Zn ^ 5 + 1 / ((1 - c) ^ 4 * Real.sqrt (1 - c)) * Zp ^ 5) +
        1 / 40 * (1 / (c ^ 5 * Real.sqrt c) * Zn ^ 6 + 1 / ((1 - c) ^ 5 * Real.sqrt (1 - c)) * Zp ^ 6) +
        283 / 1280 * (1 / (c ^ 7 * Real.sqrt c) * Zn ^ 8 + 1 / ((1 - c) ^ 7 * Real.sqrt (1 - c)) * Zp ^ 8) := by
      rw [hZn, hZp]
      have ha : Real.sqrt c * ((-Z / c) ^ 2 / 8 + (-Z / c) ^ 3 / 16 + 5 * (-Z / c) ^ 4 / 128 +
            7 * (-Z / c) ^ 5 / 256 + (-Z / c) ^ 6 / 40 + 283 * (-Z / c) ^ 8 / 1280) =
          1 / 8 * (1 / (c * Real.sqrt c)) * Z ^ 2 -
          1 / 16 * (1 / (c ^ 2 * Real.sqrt c)) * Z ^ 3 +
          5 / 128 * (1 / (c ^ 3 * Real.sqrt c)) * Z ^ 4 +
          7 / 256 * (1 / (c ^ 4 * Real.sqrt c) * (-Z) ^ 5) +
          1 / 40 * (1 / (c ^ 5 * Real.sqrt c) * (-Z) ^ 6) +
          283 / 1280 * (1 / (c ^ 7 * Real.sqrt c) * (-Z) ^ 8) := by
        field_simp [hc0.ne', hsc_pos.ne']
        ring_nf
        rw [hsc_sq]
        ring
      have hb : Real.sqrt (1 - c) * ((Z / (1 - c)) ^ 2 / 8 + (Z / (1 - c)) ^ 3 / 16 +
            5 * (Z / (1 - c)) ^ 4 / 128) =
          1 / 8 * (1 / ((1 - c) * Real.sqrt (1 - c))) * Z ^ 2 +
          1 / 16 * (1 / ((1 - c) ^ 2 * Real.sqrt (1 - c))) * Z ^ 3 +
          5 / 128 * (1 / ((1 - c) ^ 3 * Real.sqrt (1 - c))) * Z ^ 4 := by
        field_simp [homc_pos.ne', hs1c_pos.ne']
        ring_nf
        rw [hs1c_sq]
        ring
      rw [ha, hb]
      ring
    linarith
  · have hZn : Zn = 0 := max_eq_right (by linarith)
    have hZp : Zp = Z := max_eq_left hZ_ge
    have hu1_0 : -Z / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc0.le
    have hu2_0 : 0 ≤ Z / (1 - c) := div_nonneg hZ_ge homc_pos.le
    have hu2_1 : Z / (1 - c) ≤ 1 := (div_le_one homc_pos).mpr hZ1
    have hm1 := one_sub_sqrt_le_quartic_of_nonpos hu1_0
    have hm2 := zone2a_u8_majorant_nonneg hu2_0 hu2_1
    have hm1' : Real.sqrt c * (1 - Real.sqrt (1 - (-Z / c)) - (-Z / c) / 2) ≤
        Real.sqrt c * ((-Z / c) ^ 2 / 8 + (-Z / c) ^ 3 / 16 + 5 * (-Z / c) ^ 4 / 128) := by
      apply mul_le_mul_of_nonneg_left _ hsc_pos.le
      linarith
    have hm2' : Real.sqrt (1 - c) * (1 - Real.sqrt (1 - Z / (1 - c)) - (Z / (1 - c)) / 2) ≤
        Real.sqrt (1 - c) * ((Z / (1 - c)) ^ 2 / 8 + (Z / (1 - c)) ^ 3 / 16 +
          5 * (Z / (1 - c)) ^ 4 / 128 + 7 * (Z / (1 - c)) ^ 5 / 256 +
          (Z / (1 - c)) ^ 6 / 40 + 283 * (Z / (1 - c)) ^ 8 / 1280) := by
      apply mul_le_mul_of_nonneg_left _ hs1c_pos.le
      linarith
    have hcomb := add_le_add hm1' hm2'
    have hrhs_eq :
        Real.sqrt c * ((-Z / c) ^ 2 / 8 + (-Z / c) ^ 3 / 16 + 5 * (-Z / c) ^ 4 / 128) +
        Real.sqrt (1 - c) * ((Z / (1 - c)) ^ 2 / 8 + (Z / (1 - c)) ^ 3 / 16 +
          5 * (Z / (1 - c)) ^ 4 / 128 + 7 * (Z / (1 - c)) ^ 5 / 256 +
          (Z / (1 - c)) ^ 6 / 40 + 283 * (Z / (1 - c)) ^ 8 / 1280) =
        1 / 8 * (1 / (c * Real.sqrt c) + 1 / ((1 - c) * Real.sqrt (1 - c))) * Z ^ 2 -
        1 / 16 * (1 / (c ^ 2 * Real.sqrt c) - 1 / ((1 - c) ^ 2 * Real.sqrt (1 - c))) * Z ^ 3 +
        5 / 128 * (1 / (c ^ 3 * Real.sqrt c) + 1 / ((1 - c) ^ 3 * Real.sqrt (1 - c))) * Z ^ 4 +
        7 / 256 * (1 / (c ^ 4 * Real.sqrt c) * Zn ^ 5 + 1 / ((1 - c) ^ 4 * Real.sqrt (1 - c)) * Zp ^ 5) +
        1 / 40 * (1 / (c ^ 5 * Real.sqrt c) * Zn ^ 6 + 1 / ((1 - c) ^ 5 * Real.sqrt (1 - c)) * Zp ^ 6) +
        283 / 1280 * (1 / (c ^ 7 * Real.sqrt c) * Zn ^ 8 + 1 / ((1 - c) ^ 7 * Real.sqrt (1 - c)) * Zp ^ 8) := by
      rw [hZn, hZp]
      have ha : Real.sqrt c * ((-Z / c) ^ 2 / 8 + (-Z / c) ^ 3 / 16 + 5 * (-Z / c) ^ 4 / 128) =
          1 / 8 * (1 / (c * Real.sqrt c)) * Z ^ 2 -
          1 / 16 * (1 / (c ^ 2 * Real.sqrt c)) * Z ^ 3 +
          5 / 128 * (1 / (c ^ 3 * Real.sqrt c)) * Z ^ 4 := by
        field_simp [hc0.ne', hsc_pos.ne']
        ring_nf
        rw [hsc_sq]
        ring
      have hb : Real.sqrt (1 - c) * ((Z / (1 - c)) ^ 2 / 8 + (Z / (1 - c)) ^ 3 / 16 +
            5 * (Z / (1 - c)) ^ 4 / 128 + 7 * (Z / (1 - c)) ^ 5 / 256 +
            (Z / (1 - c)) ^ 6 / 40 + 283 * (Z / (1 - c)) ^ 8 / 1280) =
          1 / 8 * (1 / ((1 - c) * Real.sqrt (1 - c))) * Z ^ 2 +
          1 / 16 * (1 / ((1 - c) ^ 2 * Real.sqrt (1 - c))) * Z ^ 3 +
          5 / 128 * (1 / ((1 - c) ^ 3 * Real.sqrt (1 - c))) * Z ^ 4 +
          7 / 256 * (1 / ((1 - c) ^ 4 * Real.sqrt (1 - c)) * Z ^ 5) +
          1 / 40 * (1 / ((1 - c) ^ 5 * Real.sqrt (1 - c)) * Z ^ 6) +
          283 / 1280 * (1 / ((1 - c) ^ 7 * Real.sqrt (1 - c)) * Z ^ 8) := by
        field_simp [homc_pos.ne', hs1c_pos.ne']
        ring_nf
        rw [hs1c_sq]
        ring
      rw [ha, hb]
      ring
    linarith

/-! ## 2. Empty Zone 3a Collar & `QStab.omega` Second Difference on `[1/16, 19/256]` -/

/-- For `1/16 ≤ ρ` and `29/64 ≤ c ≤ 1/2`, the Zone 3a collar `(29/64, 1/2 - 12*ρ^2)` is empty,
    and `|2*c - 1| ≤ min (3/32) (24 * ρ^2)` holds uniformly across Zone 3. -/
theorem zone3_collar_empty_dispatch {ρ c : ℝ}
    (hρ : (1 / 16 : ℝ) ≤ ρ) (hc0 : 29 / 64 ≤ c) (hc1 : c ≤ 1 / 2) :
    1 / 2 - 12 * ρ ^ 2 ≤ c ∧ |2 * c - 1| ≤ 3 / 32 ∧ |2 * c - 1| ≤ 24 * ρ ^ 2 :=
  SmallRhoV2Ext19_256.zone3_collar_empty_of_ge_one_sixteenth hρ hc0 hc1

/-- On the extension slab `ρ ≤ 19/256` with `|μ| ≤ 3/32` (automatic from empty Zone 3a collar),
    `μ^2 + ρ^2 ≤ (3/32)^2 + (19/256)^2 ≤ 1/16`, so `SmallRhoV2Zone3.omega_second_diff_lb`
    applies verbatim without reproving calculus bounds. -/
theorem omega_second_diff_lb_ext {ρ μ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 19 / 256) (hμ : |μ| ≤ 3 / 32) :
    -(1 / 5 : ℝ) * μ ^ 2 * ρ ^ 2 ≤
      (QStab.omega (μ ^ 2 + ρ ^ 2) - QStab.omega (ρ ^ 2)) + (Real.sqrt 2 - QStab.omega (μ ^ 2)) := by
  have hμ2 : μ ^ 2 ≤ (3 / 32 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg μ) hμ 2
  have hρ2 : ρ ^ 2 ≤ (19 / 256 : ℝ) ^ 2 := pow_le_pow_left₀ hρ0 hρ1 2
  have hsum : μ ^ 2 + ρ ^ 2 ≤ 1 / 16 := by linarith
  exact SmallRhoV2Zone3.omega_second_diff_lb (sq_nonneg μ) (sq_nonneg ρ) hsum

/-! ## 3. Quartic RHS Deficit Lower Bound (`Zone 2b`) -/

/-- Exact quartic lower bound on the RHS deficit for all `0 ≤ ρ ≤ 1`:
    `((1/8) * √2 + (5/128) * √2 * ρ^2) * ρ^2 ≤ √2 - (√((1-ρ)/2) + √((1+ρ)/2))`. -/
theorem rhs_deficit_quartic_lb_ext {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ((1 / 8 : ℝ) * Real.sqrt 2 + (5 / 128 : ℝ) * Real.sqrt 2 * ρ ^ 2) * ρ ^ 2 ≤
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set u := ρ ^ 2
  have hu0 : 0 ≤ u := sq_nonneg ρ
  have hu1 : u ≤ 1 := by nlinarith
  set q := (2 : ℝ) - u / 4 - 5 * u ^ 2 / 64
  have hq0 : 0 ≤ q := by dsimp [q]; nlinarith
  set p1 := q ^ 2 - 2
  have hp1_eq : p1 = 2 - u - u ^ 2 / 4 + 5 * u ^ 3 / 128 + 25 * u ^ 4 / 4096 := by
    dsimp [p1, q]; ring
  have hp1_nn : 0 ≤ p1 := by
    rw [hp1_eq]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    have hu4 : 0 ≤ u ^ 4 := pow_nonneg hu0 4
    nlinarith
  have hp2 : 4 * (1 - u) ≤ p1 ^ 2 := by
    have hdiff : p1 ^ 2 - 4 * (1 - u) =
        u ^ 3 * (21 / 32 + 9 / 1024 * u - 65 / 2048 * u ^ 2 - 25 / 16384 * u ^ 3 +
          125 / 262144 * u ^ 4 + 625 / 16777216 * u ^ 5) := by
      rw [hp1_eq]; ring
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    have hu4 : 0 ≤ u ^ 4 := pow_nonneg hu0 4
    have hu5 : 0 ≤ u ^ 5 := pow_nonneg hu0 5
    have hfac : 0 ≤ 21 / 32 + 9 / 1024 * u - 65 / 2048 * u ^ 2 - 25 / 16384 * u ^ 3 +
        125 / 262144 * u ^ 4 + 625 / 16777216 * u ^ 5 := by
      have hle3 : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
      nlinarith
    linarith [mul_nonneg hu3 hfac]
  have hsqrt4 : 2 * Real.sqrt (1 - u) ≤ p1 := by
    have h1mu : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hsq : (2 * Real.sqrt (1 - u)) ^ 2 = 4 * (1 - u) := by
      rw [mul_pow, Real.sq_sqrt h1mu]; norm_num
    apply le_of_pow_le_pow (k := 2) (by norm_num) (by positivity) hp1_nn
    rw [hsq]; exact hp2
  have hsum_sq : (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) ^ 2 =
      1 + Real.sqrt (1 - u) := by
    have h1m : 0 ≤ (1 - ρ) / 2 := by linarith
    have h1p : 0 ≤ (1 + ρ) / 2 := by linarith
    have hmul : Real.sqrt ((1 - ρ) / 2) * Real.sqrt ((1 + ρ) / 2) =
        Real.sqrt (1 - u) / 2 := by
      rw [← Real.sqrt_mul h1m, show ((1 - ρ) / 2) * ((1 + ρ) / 2) = (1 - u) / 4 by dsimp [u]; ring,
        Real.sqrt_div (sub_nonneg.mpr hu1), show Real.sqrt 4 = 2 by norm_num]
    calc (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) ^ 2
        = Real.sqrt ((1 - ρ) / 2) ^ 2 + Real.sqrt ((1 + ρ) / 2) ^ 2 +
          2 * (Real.sqrt ((1 - ρ) / 2) * Real.sqrt ((1 + ρ) / 2)) := by ring
      _ = (1 - ρ) / 2 + (1 + ρ) / 2 + 2 * (Real.sqrt (1 - u) / 2) := by
          rw [Real.sq_sqrt h1m, Real.sq_sqrt h1p, hmul]
      _ = 1 + Real.sqrt (1 - u) := by ring
  have hsum_le_q : Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2) ≤
      (1 / Real.sqrt 2) * q := by
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq_le : (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) ^ 2 ≤
        ((1 / Real.sqrt 2) * q) ^ 2 := by
      rw [hsum_sq, mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num)]
      have : p1 = q ^ 2 - 2 := rfl
      linarith
    exact le_of_pow_le_pow (k := 2) (by norm_num) (by positivity) (by positivity) hsq_le
  have hs2_inv : 1 / Real.sqrt 2 = (1 / 2 : ℝ) * Real.sqrt 2 := by
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hs2_pos.ne']
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs2_inv] at hsum_le_q
  have hq_eq : Real.sqrt 2 - (1 / 2 : ℝ) * Real.sqrt 2 * q =
      ((1 / 8 : ℝ) * Real.sqrt 2 + (5 / 128 : ℝ) * Real.sqrt 2 * u) * u := by
    dsimp [q]; ring
  dsimp [u] at hq_eq
  linarith

/-- On the extension slab `1/16 ≤ ρ ≤ 1`, `ρ^2 ≥ 1/256` yields the uniform quartic-improved
    RHS deficit lower bound for Zone 2b:
    `((1/8) + 5/(128*256)) * √2 * ρ^2 ≤ √2 - (√((1-ρ)/2) + √((1+ρ)/2))`. -/
theorem rhs_deficit_quartic_slab_lb {ρ : ℝ} (hρ0 : (1 / 16 : ℝ) ≤ ρ) (hρ1 : ρ ≤ 1) :
    ((1 / 8 : ℝ) + 5 / (128 * 256)) * Real.sqrt 2 * ρ ^ 2 ≤
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  have hq := rhs_deficit_quartic_lb_ext (by linarith) hρ1
  have hr2 : (1 / 256 : ℝ) ≤ ρ ^ 2 := by nlinarith
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hmono : ((1 / 8 : ℝ) + 5 / (128 * 256)) * Real.sqrt 2 * ρ ^ 2 ≤
      ((1 / 8 : ℝ) * Real.sqrt 2 + (5 / 128 : ℝ) * Real.sqrt 2 * ρ ^ 2) * ρ ^ 2 := by
    have hcoeff : (1 / 8 : ℝ) * Real.sqrt 2 + (5 / (128 * 256) : ℝ) * Real.sqrt 2 ≤
        (1 / 8 : ℝ) * Real.sqrt 2 + (5 / 128 : ℝ) * Real.sqrt 2 * ρ ^ 2 := by
      have : (5 / 128 : ℝ) * Real.sqrt 2 * (1 / 256 : ℝ) ≤
          (5 / 128 : ℝ) * Real.sqrt 2 * ρ ^ 2 :=
        mul_le_mul_of_nonneg_left hr2 (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ρ)
    linarith
  exact le_trans hmono hq

/-! ## 4. Generalized Moment Bounds for `0 < ρ ≤ 19/256` -/

/-- Zone 2 variance upper bound `E[(T_ρ g - E g)^2] ≤ zone2V1 ρ (E g)` holds for ALL `|ρ| ≤ 1`. -/
theorem E_Z_sq_le_zone2V1_ext {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) :
    E (fun x => (T ρ g x - E g) ^ 2) ≤ zone2V1 ρ (E g) := by
  have h1 := E_T_sub_E_sq_le_v1 hρ hg
  have hW := W1_le_psiAlg_sq (isUnitInterval_of_isZeroOne hg)
  have hrem_le : E g * (1 - E g) - (psiAlg (E g)) ^ 2 ≤ zone2Rem (E g) := le_max_right _ _
  have hstep : (1 - ρ ^ 2) * (psiAlg (E g)) ^ 2 + ρ ^ 2 * E g * (1 - E g) ≤
      (psiAlg (E g)) ^ 2 + ρ ^ 2 * zone2Rem (E g) := by
    have hr2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    nlinarith
  unfold zone2V1
  exact le_trans h1 (mul_le_mul_of_nonneg_left hstep (sq_nonneg ρ))

/-- Generalized 4th-moment bound `E[(T_ρ f - μ)^4] ≤ ρ^2 * zone3Eu4R2 ρ a W |μ|`
    valid for all `0 < ρ ≤ 19/256` (in fact `0 < ρ ≤ 1/√3`). -/
theorem E_T_sub_E_pow4_le_ext {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 19 / 256)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let μ := E f
    let W := W1 f
    let a := maxFc1 f
    E (fun x => (T ρ f x - μ) ^ 4) ≤ ρ ^ 2 * zone3Eu4R2 ρ a W |μ| := by
  intro μ W a
  set L1 : (Fin n → Bool) → ℝ := deg1Part f
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  set del := remEnergy f
  set ell2 := Real.sqrt (Real.sqrt 3) * Real.sqrt W
  set rk2 := 3 * ρ * Real.sqrt del
  have hdiff : ∀ x, T ρ f x - μ = ρ * L1 x + R x := fun x => by
    have := T_decomp_fourier ρ f x
    dsimp [μ, L1, R]; linarith only [this]
  have hexp : E (fun x => (T ρ f x - μ) ^ 4) =
      ρ ^ 4 * E (fun x => L1 x ^ 4) +
        4 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x) +
        6 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 2) +
        4 * ρ * E (fun x => L1 x * R x ^ 3) +
        E (fun x => R x ^ 4) := by
    have hfun : (fun x => (T ρ f x - μ) ^ 4) =
        fun x => ρ ^ 4 * L1 x ^ 4 + 4 * ρ ^ 3 * (L1 x ^ 3 * R x) +
          6 * ρ ^ 2 * (L1 x ^ 2 * R x ^ 2) + 4 * ρ * (L1 x * R x ^ 3) + R x ^ 4 := by
      funext x; rw [hdiff x]; ring
    rw [hfun, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul]
  have hrho3 : 3 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hW_nn : 0 ≤ W := W1_nonneg f
  have hdel_nn : 0 ≤ del := remEnergy_nonneg f
  have hL4 : E (fun x => |L1 x| ^ 4) ≤ ell2 ^ 4 := by
    have h4 := (E_deg1Part_pow4_le f).2.2
    have heq : (fun x => |L1 x| ^ 4) = fun x => L1 x ^ 4 := by
      funext x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hell2 : ell2 ^ 4 = 3 * W ^ 2 := by
      dsimp [ell2]
      rw [mul_pow, show Real.sqrt (Real.sqrt 3) ^ 4 = (Real.sqrt (Real.sqrt 3) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
          show Real.sqrt W ^ 4 = (Real.sqrt W ^ 2) ^ 2 by ring, Real.sq_sqrt hW_nn]
    rw [heq, hell2]; exact h4
  have hR4 : E (fun x => |R x| ^ 4) ≤ (ρ * rk2) ^ 4 := by
    have h4 := E_T_hiDegPart_pow4_le hrho3 f
    have heq : (fun x => |R x| ^ 4) = fun x => R x ^ 4 := by
      funext x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hrk2 : (ρ * rk2) ^ 4 = (3 * ρ ^ 2) ^ 4 * del ^ 2 := by
      dsimp [rk2]
      rw [show ρ * (3 * ρ * Real.sqrt del) = (3 * ρ ^ 2) * Real.sqrt del by ring,
          mul_pow, show Real.sqrt del ^ 4 = (Real.sqrt del ^ 2) ^ 2 by ring,
          Real.sq_sqrt hdel_nn]
    rw [heq, hrk2]; exact h4
  have ⟨h22, _, h13⟩ := E_pow4_cross_le (fun x => abs_nonneg (L1 x)) (fun x => abs_nonneg (R x))
    (by positivity) (by positivity) hL4 hR4
  have hL2R2 : E (fun x => L1 x ^ 2 * R x ^ 2) ≤ ρ ^ 2 * ell2 ^ 2 * rk2 ^ 2 := by
    have heq : (fun x => L1 x ^ 2 * R x ^ 2) = fun x => |L1 x| ^ 2 * |R x| ^ 2 := by
      funext x; rw [sq_abs, sq_abs]
    rw [heq]
    calc E (fun x => |L1 x| ^ 2 * |R x| ^ 2) ≤ ell2 ^ 2 * (ρ * rk2) ^ 2 := h22
      _ = ρ ^ 2 * ell2 ^ 2 * rk2 ^ 2 := by ring
  have hL1R3 : |E (fun x => L1 x * R x ^ 3)| ≤ ρ ^ 3 * ell2 * rk2 ^ 3 := by
    calc |E (fun x => L1 x * R x ^ 3)|
        ≤ E (fun x => |L1 x * R x ^ 3|) := E_abs_le_E_abs _
      _ = E (fun x => |L1 x| * |R x| ^ 3) := by
          congr 1; funext x; rw [abs_mul, abs_pow]
      _ ≤ ell2 * (ρ * rk2) ^ 3 := h13
      _ = ρ ^ 3 * ell2 * rk2 ^ 3 := by ring
  have hL3R : |E (fun x => L1 x ^ 3 * R x)| ≤
      ρ ^ 3 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) := by
    have h := E_deg1Part_cube_mul_T_hiDegPart_le ρ f
    rwa [abs_of_pos hρ0] at h
  have hR4_bound : E (fun x => R x ^ 4) ≤ ρ ^ 4 * rk2 ^ 4 := by
    have heq : (fun x => |R x| ^ 4) = fun x => R x ^ 4 := by
      funext x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [← heq]
    linarith [hR4, show (ρ * rk2) ^ 4 = ρ ^ 4 * rk2 ^ 4 by ring]
  have h2_b : 4 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x) ≤
      4 * ρ ^ 6 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) := by
    have hle := le_trans (le_abs_self _) hL3R
    calc 4 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x)
        ≤ 4 * ρ ^ 3 * (ρ ^ 3 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 4 * ρ ^ 6 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) := by ring
  have h4_b : 4 * ρ * E (fun x => L1 x * R x ^ 3) ≤ 4 * ρ ^ 4 * ell2 * rk2 ^ 3 := by
    have hle := le_trans (le_abs_self _) hL1R3
    calc 4 * ρ * E (fun x => L1 x * R x ^ 3)
        ≤ 4 * ρ * (ρ ^ 3 * ell2 * rk2 ^ 3) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 4 * ρ ^ 4 * ell2 * rk2 ^ 3 := by ring
  have hL4_deg1 := (E_deg1Part_pow4_le f).2.1
  have hdel : zone3DeltaRem W |μ| = del := by
    unfold zone3DeltaRem
    rw [sq_abs, ← remEnergy_of_isBoolean hf]
    exact max_eq_right hdel_nn
  unfold zone3Eu4R2 zone3P2
  dsimp only
  rw [hdel]
  have hgen : E (fun x => (T ρ f x - μ) ^ 4) ≤
      ρ ^ 4 * (E (fun x => L1 x ^ 4) +
        4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
        6 * ell2 ^ 2 * rk2 ^ 2 +
        4 * ell2 * rk2 ^ 3 +
        rk2 ^ 4) := by
    rw [hexp]
    linarith [h2_b, hL2R2, h4_b, hR4_bound,
      show 6 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 2) ≤ 6 * ρ ^ 4 * ell2 ^ 2 * rk2 ^ 2 by
        nlinarith [sq_nonneg ρ],
      show ρ ^ 4 * (E (fun x => L1 x ^ 4) +
          4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
          6 * ell2 ^ 2 * rk2 ^ 2 + 4 * ell2 * rk2 ^ 3 + rk2 ^ 4) =
        ρ ^ 4 * E (fun x => L1 x ^ 4) +
          4 * ρ ^ 6 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
          6 * ρ ^ 4 * ell2 ^ 2 * rk2 ^ 2 + 4 * ρ ^ 4 * ell2 * rk2 ^ 3 + ρ ^ 4 * rk2 ^ 4 by ring]
  have hstep : E (fun x => (T ρ f x - μ) ^ 4) ≤
      ρ ^ 4 * (zone3E2 a W +
        4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
        6 * ell2 ^ 2 * rk2 ^ 2 + 4 * ell2 * rk2 ^ 3 + rk2 ^ 4) := by
    have hL4_add : E (fun x => L1 x ^ 4) +
          (4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
            6 * ell2 ^ 2 * rk2 ^ 2 + 4 * ell2 * rk2 ^ 3 + rk2 ^ 4) ≤
        zone3E2 a W +
          (4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
            6 * ell2 ^ 2 * rk2 ^ 2 + 4 * ell2 * rk2 ^ 3 + rk2 ^ 4) :=
      add_le_add hL4_deg1 le_rfl
    have hgen' : E (fun x => (T ρ f x - μ) ^ 4) ≤
        ρ ^ 4 * (E (fun x => L1 x ^ 4) +
          (4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
            6 * ell2 ^ 2 * rk2 ^ 2 + 4 * ell2 * rk2 ^ 3 + rk2 ^ 4)) := by
      simpa only [add_assoc] using hgen
    have hstep' := le_trans hgen' (mul_le_mul_of_nonneg_left hL4_add (pow_nonneg hρ0.le 4))
    simpa only [add_assoc] using hstep'
  calc E (fun x => (T ρ f x - μ) ^ 4)
      ≤ ρ ^ 4 * (zone3E2 a W +
          4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
          6 * ell2 ^ 2 * rk2 ^ 2 + 4 * ell2 * rk2 ^ 3 + rk2 ^ 4) := hstep
    _ = ρ ^ 2 * (ρ ^ 2 * (zone3E2 a W +
          4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
          6 * ell2 ^ 2 * rk2 ^ 2 + 4 * ell2 * rk2 ^ 3 + rk2 ^ 4)) := by ring

/-- Signed cubic bound `|E[(T_ρ f - μ)^3]| ≤ ρ^2 * zone3Eu3R2 ρ a W μ`
    valid for all `0 < ρ ≤ 19/256` (in fact `0 < ρ ≤ 1/√3`). -/
theorem E_T_sub_E_pow3_le_ext {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 19 / 256)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let μ := E f
    let W := W1 f
    let a := maxFc1 f
    |E (fun x => (T ρ f x - μ) ^ 3)| ≤ ρ ^ 2 * zone3Eu3R2 ρ a W μ := by
  intro μ W a
  dsimp only [μ, W, a]
  set L1 : (Fin n → Bool) → ℝ := deg1Part f
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have hrho3 : 3 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrem : remEnergy f = 1 - E f ^ 2 - W1 f := remEnergy_of_isBoolean hf
  have hrem_nn : 0 ≤ remEnergy f := remEnergy_nonneg f
  have hdel_eq : zone3DeltaRem (W1 f) (E f) = remEnergy f := by
    unfold zone3DeltaRem; rw [← hrem]; exact max_eq_right hrem_nn
  have hdiff : ∀ x, T ρ f x - E f = ρ * L1 x + R x := fun x => by
    have := T_decomp_fourier ρ f x; dsimp [L1, R]; linarith only [this]
  have hL1_cube : E (fun x => L1 x ^ 3) = 0 := by
    have hflip := E_comp_not (fun x => L1 x ^ 3)
    have hneg : (fun x => L1 (fun i => !x i) ^ 3) = fun x => (-1 : ℝ) * L1 x ^ 3 := by
      funext x
      have hd : L1 (fun i => !x i) = -L1 x := deg1Part_comp_not f x
      rw [hd]
      ring
    rw [hneg, E_smul] at hflip
    linarith
  have hdecomp : E (fun x => (T ρ f x - E f) ^ 3) =
      3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
        3 * ρ * E (fun x => L1 x * R x ^ 2) +
        E (fun x => R x ^ 3) := by
    have hcube : (fun x => (T ρ f x - E f) ^ 3) =
        fun x => (ρ ^ 3) * (L1 x ^ 3) +
          (3 * ρ ^ 2) * (L1 x ^ 2 * R x) +
          (3 * ρ) * (L1 x * R x ^ 2) +
          R x ^ 3 := by
      funext x; rw [hdiff x]; ring
    rw [hcube, E_add, E_add, E_add, E_smul, E_smul, E_smul,
      hL1_cube, mul_zero, zero_add]
  have hR4 := E_T_hiDegPart_pow4_le hrho3 f
  have hR2 := E_T_hiDegPart_sq_le hrho_abs f
  have hL4 := (E_deg1Part_pow4_le f).2.2
  have ha2_le_W : maxFc1 f ^ 2 ≤ W1 f := (a_sq_le_W1 hf).1
  have hW2_sub_a4 : 0 ≤ W1 f ^ 2 - maxFc1 f ^ 4 := by
    have ha4_le : maxFc1 f ^ 4 ≤ W1 f ^ 2 := by
      calc maxFc1 f ^ 4 = (maxFc1 f ^ 2) ^ 2 := by ring
        _ ≤ W1 f ^ 2 := pow_le_pow_left₀ (sq_nonneg _) ha2_le_W 2
    exact sub_nonneg.mpr ha4_le
  -- Term 1: `|3 * ρ^2 * E[L1^2 * R]|`
  have hterm1 : |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x)| ≤
      ρ ^ 2 * (3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f))) := by
    have hfcR : ∀ S : Finset (Fin n),
        fc R S = if 2 ≤ S.card then ρ ^ S.card * fc f S else 0 := fun S => by
      dsimp [R]; rw [fc_T, fc_hiDegPart]; split_ifs <;> simp
    have hE_eq : E (fun x => L1 x ^ 2 * R x) =
        ρ ^ 2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
          fc (fun x => L1 x ^ 2) S * fc f S := by
      rw [plancherel]
      have hterm : ∀ S : Finset (Fin n),
          fc (fun x => L1 x ^ 2) S * fc R S =
            if S.card = 2 then ρ ^ 2 * (fc (fun x => L1 x ^ 2) S * fc f S) else 0 := by
        intro S
        rw [hfcR S]
        by_cases h2 : S.card = 2
        · rw [if_pos (by omega), if_pos h2, h2]; ring
        · rw [if_neg h2]
          by_cases hge2 : 2 ≤ S.card
          · rw [if_pos hge2]
            have h3 : 3 ≤ S.card := by omega
            have h0 : fc (fun x => L1 x ^ 2) S = 0 := by
              -- degree-1 polynomial squared has no Fourier coefficients of weight ≥ 3
              have hdeg : ∀ T : Finset (Fin n), 3 ≤ T.card → fc (fun x => L1 x ^ 2) T = 0 := by
                intro T hT
                have hL1_eq : L1 = fun x => ∑ i : Fin n, fc f {i} * chi {i} x := by
                  funext x; simp [L1, deg1Part, chi_singleton]
                have hsq_eq : (fun x => L1 x ^ 2) =
                    fun x => ∑ i : Fin n, ∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x) := by
                  funext x; rw [hL1_eq, sq, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
                unfold fc
                rw [hsq_eq]
                have hzero_pair : ∀ i j : Fin n,
                    E (fun x => (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x) * chi T x) = 0 := by
                  intro i j
                  have hfun_eq : (fun x => (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x) * chi T x) =
                      fun x => (fc f {i} * fc f {j}) * ((chi {i} x * chi {j} x) * chi T x) := by
                    funext x; ring
                  rw [hfun_eq, E_smul]
                  suffices h0 : E (fun x => (chi {i} x * chi {j} x) * chi T x) = 0 by rw [h0, mul_zero]
                  by_cases hij : i = j
                  · subst hij
                    have hchi1 : ∀ x, chi {i} x * chi {i} x = chi ∅ x := fun x => by
                      rw [chi_singleton, chi_empty]
                      rcases sgn_eq_or (x i) with h | h <;> rw [h] <;> norm_num
                    have hfun' : (fun x => (chi {i} x * chi {i} x) * chi T x) =
                        fun x => chi ∅ x * chi T x := by
                      funext x; rw [hchi1 x]
                    rw [hfun', E_chi_mul_chi]
                    have hne : (∅ : Finset (Fin n)) ≠ T := by
                      intro h; subst h; simp at hT
                    simp [hne]
                  · have hchi2 : ∀ x, chi {i} x * chi {j} x = chi {i, j} x := fun x => by
                      rw [chi_singleton, chi_singleton, chi, Finset.prod_pair hij]
                    have hfun' : (fun x => (chi {i} x * chi {j} x) * chi T x) =
                        fun x => chi {i, j} x * chi T x := by
                      funext x; rw [hchi2 x]
                    rw [hfun', E_chi_mul_chi]
                    have hne : ({i, j} : Finset (Fin n)) ≠ T := by
                      intro h
                      have hcard : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hij
                      have hc := congrArg Finset.card h
                      rw [hcard] at hc
                      omega
                    simp [hne]
                have hE_sum : ∀ (g : Fin n → (Fin n → Bool) → ℝ),
                    E (fun x => ∑ a : Fin n, g a x) = ∑ a : Fin n, E (g a) := by
                  intro g
                  unfold E
                  rw [Finset.sum_comm, Finset.sum_div]
                have hinner : ∀ i : Fin n,
                    E (fun x => (∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x)) * chi T x) = 0 := by
                  intro i
                  have hfun : (fun x => (∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x)) * chi T x) =
                      fun x => ∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x) * chi T x := by
                    funext x; rw [Finset.sum_mul]
                  rw [hfun, hE_sum (fun j x => (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x) * chi T x)]
                  exact Finset.sum_eq_zero fun j _ => hzero_pair i j
                have houter :
                    E (fun x => (∑ i : Fin n, ∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x)) * chi T x) = 0 := by
                  have hfun : (fun x => (∑ i : Fin n, ∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x)) * chi T x) =
                      fun x => ∑ i : Fin n, (∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x)) * chi T x := by
                    funext x; rw [Finset.sum_mul]
                  rw [hfun, hE_sum (fun i x => (∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x)) * chi T x)]
                  exact Finset.sum_eq_zero fun i _ => hinner i
                exact houter
              exact hdeg S h3
            rw [h0, zero_mul]
          · rw [if_neg hge2, mul_zero]
      simp_rw [hterm]
      rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [hE_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2))
      (fun S => fc (fun x => L1 x ^ 2) S) (fun S => fc f S)
    have hsum1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
        fc (fun x => L1 x ^ 2) S ^ 2 ≤ 2 * (W1 f ^ 2 - maxFc1 f ^ 4) := by
      have hp := parseval_sq (fun x => L1 x ^ 2)
      have hL14_eq : E (fun x => (L1 x ^ 2) ^ 2) = E (fun x => L1 x ^ 4) := by
        congr 1; funext x; ring
      have hEL12 : E (fun x => L1 x ^ 2) = W1 f := E_deg1Part_sq f
      have hEL14 := (E_deg1Part_pow4_le f).1
      rw [hL14_eq, hEL12] at hp
      have hsub : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
          fc (fun x => L1 x ^ 2) S ^ 2 ≤ remEnergy (fun x => L1 x ^ 2) := by
        unfold remEnergy
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        omega
      have hW1_nn : 0 ≤ W1 (fun x => L1 x ^ 2) := W1_nonneg _
      linarith only [hp, hEL14, hsub, hW1_nn]
    have hsum2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
        fc f S ^ 2 ≤ remEnergy f := by
      unfold remEnergy
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      omega
    have hsum1_nn : 0 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
        fc (fun x => L1 x ^ 2) S ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum2_nn : 0 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
        fc f S ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs_sq : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
        fc (fun x => L1 x ^ 2) S * fc f S) ^ 2 ≤ 2 * (W1 f ^ 2 - maxFc1 f ^ 4) * remEnergy f :=
      le_trans hcs (mul_le_mul hsum1 hsum2 hsum2_nn (by positivity))
    have habs_sum : |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
        fc (fun x => L1 x ^ 2) S * fc f S| ≤
        Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f) := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
            fc (fun x => L1 x ^ 2) S * fc f S) ^ 2)
          ≤ Real.sqrt (2 * (W1 f ^ 2 - maxFc1 f ^ 4) * remEnergy f) := Real.sqrt_le_sqrt hcs_sq
        _ = Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    have hcoeff_nn : 0 ≤ 3 * ρ ^ 2 * ρ ^ 2 := by positivity
    calc |3 * ρ ^ 2 * (ρ ^ 2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
          fc (fun x => L1 x ^ 2) S * fc f S)|
        = (3 * ρ ^ 2 * ρ ^ 2) * |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
          fc (fun x => L1 x ^ 2) S * fc f S| := by
            rw [show 3 * ρ ^ 2 * (ρ ^ 2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
              fc (fun x => L1 x ^ 2) S * fc f S) =
              (3 * ρ ^ 2 * ρ ^ 2) * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
              fc (fun x => L1 x ^ 2) S * fc f S by ring, abs_mul, abs_of_nonneg hcoeff_nn]
      _ ≤ (3 * ρ ^ 2 * ρ ^ 2) * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f)) := by
          gcongr
      _ = ρ ^ 2 * (3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f))) := by
          ring
  -- Term 2: `|3 * ρ * E[L1 * R^2]|`
  have hterm2 : |3 * ρ * E (fun x => L1 x * R x ^ 2)| ≤
      ρ ^ 2 * (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f) := by
    have hE_abs : |E (fun x => L1 x * R x ^ 2)| ≤ E (fun x => |L1 x| * R x ^ 2) := by
      calc |E (fun x => L1 x * R x ^ 2)|
          ≤ E (fun x => |L1 x * R x ^ 2|) := E_abs_le_E_abs _
        _ = E (fun x => |L1 x| * R x ^ 2) := by
            congr 1; funext x; rw [abs_mul, abs_sq]
    have hcs1 : E (fun x => |L1 x| * R x ^ 2) ^ 2 ≤
        E (fun x => L1 x ^ 2 * R x ^ 2) * E (fun x => R x ^ 2) := by
      have h := E_mul_sq_le (fun x => |L1 x| * R x) R
      have heq1 : (fun x => (|L1 x| * R x) * R x) = fun x => |L1 x| * R x ^ 2 := by
        funext x; ring
      have heq2 : (fun x => (|L1 x| * R x) ^ 2) = fun x => L1 x ^ 2 * R x ^ 2 := by
        funext x; rw [mul_pow, sq_abs]
      rwa [heq1, heq2] at h
    have hcs2 : E (fun x => L1 x ^ 2 * R x ^ 2) ^ 2 ≤
        E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) := by
      have h := E_mul_sq_le (fun x => L1 x ^ 2) (fun x => R x ^ 2)
      have heq1 : (fun x => (L1 x ^ 2) ^ 2) = fun x => L1 x ^ 4 := by funext x; ring
      have heq2 : (fun x => (R x ^ 2) ^ 2) = fun x => R x ^ 4 := by funext x; ring
      rwa [heq1, heq2] at h
    have hE_nnR2 : 0 ≤ E (fun x => R x ^ 2) := by
      rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
    have hpow4 : E (fun x => |L1 x| * R x ^ 2) ^ 4 ≤
        E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) * E (fun x => R x ^ 2) ^ 2 := by
      calc E (fun x => |L1 x| * R x ^ 2) ^ 4
          = (E (fun x => |L1 x| * R x ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ (E (fun x => L1 x ^ 2 * R x ^ 2) * E (fun x => R x ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hcs1 2
        _ = E (fun x => L1 x ^ 2 * R x ^ 2) ^ 2 * E (fun x => R x ^ 2) ^ 2 := by ring
        _ ≤ (E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4)) * E (fun x => R x ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hcs2 (by positivity)
    have hrhs4 : E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) * E (fun x => R x ^ 2) ^ 2 ≤
        (3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f) ^ 4 := by
      have h1 : E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) ≤
          (3 * W1 f ^ 2) * ((3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2) :=
        mul_le_mul hL4 hR4 (by rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity)
          (by positivity)
      have h2 : E (fun x => R x ^ 2) ^ 2 ≤ (ρ ^ 4 * remEnergy f) ^ 2 :=
        pow_le_pow_left₀ hE_nnR2 hR2 2
      have h3 : (3 * W1 f ^ 2) * ((3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2) * (ρ ^ 4 * remEnergy f) ^ 2 =
          (3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f) ^ 4 := by
        have hss3 : Real.sqrt (Real.sqrt 3) ^ 4 = 3 := by
          calc Real.sqrt (Real.sqrt 3) ^ 4 = (Real.sqrt (Real.sqrt 3) ^ 2) ^ 2 := by ring
            _ = Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by positivity)]
            _ = 3 := Real.sq_sqrt (by norm_num)
        have hsqW : Real.sqrt (W1 f) ^ 4 = W1 f ^ 2 := by
          calc Real.sqrt (W1 f) ^ 4 = (Real.sqrt (W1 f) ^ 2) ^ 2 := by ring
            _ = W1 f ^ 2 := by rw [Real.sq_sqrt (W1_nonneg f)]
        calc (3 * W1 f ^ 2) * ((3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2) * (ρ ^ 4 * remEnergy f) ^ 2
            = 3 ^ 4 * 3 * ρ ^ 16 * W1 f ^ 2 * remEnergy f ^ 4 := by ring
          _ = 3 ^ 4 * Real.sqrt (Real.sqrt 3) ^ 4 * ρ ^ 16 * Real.sqrt (W1 f) ^ 4 * remEnergy f ^ 4 := by
              rw [hss3, hsqW]
          _ = (3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f) ^ 4 := by ring
      calc E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) * E (fun x => R x ^ 2) ^ 2
          ≤ (3 * W1 f ^ 2) * ((3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2) * (ρ ^ 4 * remEnergy f) ^ 2 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = _ := h3
    have hbound1 : E (fun x => |L1 x| * R x ^ 2) ≤
        3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f := by
      by_contra hlt
      push_neg at hlt
      have hlt4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
      linarith only [hlt4, hpow4, hrhs4]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc 3 * ρ * |E (fun x => L1 x * R x ^ 2)|
        ≤ 3 * ρ * E (fun x => |L1 x| * R x ^ 2) :=
          mul_le_mul_of_nonneg_left hE_abs (by positivity)
      _ ≤ 3 * ρ * (3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f) :=
          mul_le_mul_of_nonneg_left hbound1 (by positivity)
      _ = ρ ^ 2 * (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f) := by ring
  -- Term 3: `|E[R^3]|`
  have hterm3 : |E (fun x => R x ^ 3)| ≤
      ρ ^ 2 * (9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f))) := by
    have hE_abs : |E (fun x => R x ^ 3)| ≤ E (fun x => R x ^ 2 * |R x|) := by
      calc |E (fun x => R x ^ 3)|
          ≤ E (fun x => |R x ^ 3|) := E_abs_le_E_abs _
        _ = E (fun x => R x ^ 2 * |R x|) := by
            congr 1; funext x
            rw [abs_pow, show |R x| ^ 3 = |R x| ^ 2 * |R x| by ring, sq_abs]
    have hcs : E (fun x => R x ^ 2 * |R x|) ^ 2 ≤
        E (fun x => R x ^ 4) * E (fun x => R x ^ 2) := by
      have h := E_mul_sq_le (fun x => R x ^ 2) (fun x => |R x|)
      have heq1 : (fun x => (R x ^ 2) ^ 2) = fun x => R x ^ 4 := by funext x; ring
      have heq2 : (fun x => |R x| ^ 2) = fun x => R x ^ 2 := by funext x; rw [sq_abs]
      rwa [heq1, heq2] at h
    have hE_nnR2 : 0 ≤ E (fun x => R x ^ 2) := by
      rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
    have hrhs2 : E (fun x => R x ^ 4) * E (fun x => R x ^ 2) ≤
        (9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f))) ^ 2 := by
      have hprod := mul_le_mul hR4 hR2 hE_nnR2 (by positivity)
      have hsq : (3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2 * (ρ ^ 4 * remEnergy f) =
          (9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f))) ^ 2 := by
        have hs : Real.sqrt (remEnergy f) ^ 2 = remEnergy f := Real.sq_sqrt hrem_nn
        calc (3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2 * (ρ ^ 4 * remEnergy f)
            = 81 * ρ ^ 12 * remEnergy f ^ 2 * remEnergy f := by ring
          _ = 81 * ρ ^ 12 * remEnergy f ^ 2 * Real.sqrt (remEnergy f) ^ 2 := by rw [hs]
          _ = (9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f))) ^ 2 := by ring
      linarith only [hprod, hsq]
    have hbound : E (fun x => R x ^ 2 * |R x|) ≤
        9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f)) := by
      by_contra hlt
      push_neg at hlt
      have hlt2 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
      linarith only [hlt2, hcs, hrhs2]
    calc |E (fun x => R x ^ 3)|
        ≤ E (fun x => R x ^ 2 * |R x|) := hE_abs
      _ ≤ 9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f)) := hbound
      _ = ρ ^ 2 * (9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f))) := by ring
  have hEu3 : zone3Eu3R2 ρ (maxFc1 f) (W1 f) (E f) =
      3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f)) +
        9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f +
        9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f)) := by
    unfold zone3Eu3R2
    dsimp only
    rw [hdel_eq]
  have htri1 :
      |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
          3 * ρ * E (fun x => L1 x * R x ^ 2) +
          E (fun x => R x ^ 3)| ≤
        |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
            3 * ρ * E (fun x => L1 x * R x ^ 2)| +
          |E (fun x => R x ^ 3)| :=
    abs_add_le _ _
  have htri2 :
      |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
          3 * ρ * E (fun x => L1 x * R x ^ 2)| ≤
        |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x)| +
          |3 * ρ * E (fun x => L1 x * R x ^ 2)| :=
    abs_add_le _ _
  have htri2' :
      |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
          3 * ρ * E (fun x => L1 x * R x ^ 2)| +
          |E (fun x => R x ^ 3)| ≤
        (|3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x)| +
          |3 * ρ * E (fun x => L1 x * R x ^ 2)|) +
          |E (fun x => R x ^ 3)| :=
    add_le_add htri2 le_rfl
  rw [hdecomp, hEu3]
  calc
    |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
        3 * ρ * E (fun x => L1 x * R x ^ 2) +
        E (fun x => R x ^ 3)|
      ≤ |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
          3 * ρ * E (fun x => L1 x * R x ^ 2)| +
          |E (fun x => R x ^ 3)| := htri1
    _ ≤ (|3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x)| +
          |3 * ρ * E (fun x => L1 x * R x ^ 2)|) +
          |E (fun x => R x ^ 3)| := htri2'
    _ ≤ (ρ ^ 2 * (3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f))) +
          ρ ^ 2 * (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f)) +
          ρ ^ 2 * (9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f))) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = ρ ^ 2 * (3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f)) +
          9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f +
          9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f))) := by
        rw [← mul_add, ← mul_add]

/-- Signed cubic moment bound directly for `{0,1}`-valued functions `g`:
    obtained by applying `E_T_sub_E_pow3_le_ext` to `2*g - 1` and dividing by `8`.
    Valid for all `0 < ρ ≤ 19/256`. -/
theorem E_Z_pow3_signed_le_ext {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 19 / 256)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) :
    let W := W1 g
    let a := maxFc1 g
    let rem := remEnergy g
    |E (fun x => (T ρ g x - E g) ^ 3)| ≤
      ρ ^ 2 * (3 * Real.sqrt 2 * ρ ^ 2 * Real.sqrt (W ^ 2 - a ^ 4) * Real.sqrt rem +
        9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt W * rem +
        9 * ρ ^ 4 * (rem * Real.sqrt rem)) := by
  intro W a rem
  set f : (Fin n → Bool) → ℝ := fun y => 2 * g y - 1
  have hf : IsBoolean f := isBoolean_two_mul_sub_one hg
  have hf_eq : f = fun y => 2 * g y + (-1 : ℝ) * 1 := by funext y; dsimp [f]; ring
  have hfc : ∀ S : Finset (Fin n), S ≠ ∅ → fc f S = 2 * fc g S := by
    intro S hS
    unfold fc
    have hfun : (fun y => f y * chi S y) =
        fun y => 2 * (g y * chi S y) + (-1 : ℝ) * (chi S y * chi ∅ y) := by
      funext y; dsimp [f]; rw [chi_empty]; ring
    rw [hfun, E_add, E_smul, E_smul, E_chi_mul_chi, if_neg hS]
    ring
  have hW_eq : W1 f = 4 * W := by
    unfold W1
    calc ∑ i : Fin n, fc f {i} ^ 2
        = ∑ i : Fin n, (2 * fc g {i}) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hfc {i} (Finset.singleton_ne_empty i)]
      _ = ∑ i : Fin n, 4 * fc g {i} ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = 4 * W := by rw [← Finset.mul_sum]; rfl
  have ha_eq : maxFc1 f = 2 * a := by
    by_cases hn : 0 < n
    · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨i, hi⟩ := exists_eq_maxFc1 f
      obtain ⟨j, hj⟩ := exists_eq_maxFc1 g
      have h1 : maxFc1 f ≤ 2 * a := by
        rw [hi, hfc {i} (Finset.singleton_ne_empty i), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_fc_singleton_le_maxFc1 g i
        dsimp [a]; linarith
      have h2 : 2 * a ≤ maxFc1 f := by
        have hg_j : a = |fc g {j}| := hj
        have hfj := abs_fc_singleton_le_maxFc1 f j
        rw [hfc {j} (Finset.singleton_ne_empty j), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hfj
        linarith
      linarith
    · have hn0 : n = 0 := by omega
      subst hn0
      have hf0 : maxFc1 f = 0 := by unfold maxFc1; simp
      have hg0 : a = 0 := by dsimp [a]; unfold maxFc1; simp
      linarith
  have hrem_eq : remEnergy f = 4 * rem := by
    unfold remEnergy
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card), fc f S ^ 2
        = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card), (2 * fc g S) ^ 2 := by
            refine Finset.sum_congr rfl fun S hS => ?_
            have hcard := (Finset.mem_filter.mp hS).2
            have hne : S ≠ ∅ := by intro h; simp [h] at hcard
            rw [hfc S hne]
      _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card), 4 * fc g S ^ 2 := by
            refine Finset.sum_congr rfl fun S _ => by ring
      _ = 4 * rem := by rw [← Finset.mul_sum]; rfl
  have hZ_rel : (fun x => (T ρ f x - E f) ^ 3) = fun x => 8 * (T ρ g x - E g) ^ 3 := by
    have hT : ∀ x, T ρ f x = 2 * T ρ g x - 1 := fun x => by
      have h1 : f = fun y => 2 * g y + (-1 : ℝ) := funext fun y => by dsimp [f]; ring
      rw [h1, T_add, T_smul, T_const]; ring
    have hE : E f = 2 * E g - 1 := by
      have h1 : f = fun y => 2 * g y + (-1 : ℝ) := funext fun y => by dsimp [f]; ring
      rw [h1, E_add, E_smul, E_const]; ring
    funext x; rw [hT x, hE]; ring
  have hE_rel : |E (fun x => (T ρ g x - E g) ^ 3)| =
      (1 / 8 : ℝ) * |E (fun x => (T ρ f x - E f) ^ 3)| := by
    rw [hZ_rel, E_smul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    ring
  have hmain := E_T_sub_E_pow3_le_ext hρ0 hρ1 hf
  dsimp only at hmain
  have hdel_f : zone3DeltaRem (W1 f) (E f) = remEnergy f := by
    unfold zone3DeltaRem
    rw [← remEnergy_of_isBoolean hf]
    exact max_eq_right (remEnergy_nonneg f)
  unfold zone3Eu3R2 at hmain
  dsimp only at hmain
  rw [hdel_f, hW_eq, ha_eq, hrem_eq] at hmain
  have hW_nn : 0 ≤ W := W1_nonneg g
  have hrem_nn : 0 ≤ rem := remEnergy_nonneg g
  have ha2_le_W : a ^ 2 ≤ W := by
    by_cases hn : 0 < n
    · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨i₀, hi₀⟩ := exists_eq_maxFc1 g
      have ha2 : a ^ 2 = fc g {i₀} ^ 2 := by dsimp [a]; rw [hi₀, sq_abs]
      rw [ha2]
      exact Finset.single_le_sum (f := fun j => fc g {j} ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i₀)
    · have hn0 : n = 0 := by omega
      subst hn0
      have ha0 : a = 0 := by dsimp [a]; unfold maxFc1; simp
      rw [ha0]; simp [hW_nn]
  have hW2_sub_a4 : 0 ≤ W ^ 2 - a ^ 4 := by
    have : a ^ 4 ≤ W ^ 2 := by
      calc a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ ≤ W ^ 2 := pow_le_pow_left₀ (sq_nonneg _) ha2_le_W 2
    linarith
  have hsq1 : Real.sqrt ((4 * W) ^ 2 - (2 * a) ^ 4) = 4 * Real.sqrt (W ^ 2 - a ^ 4) := by
    rw [show (4 * W) ^ 2 - (2 * a) ^ 4 = 4 ^ 2 * (W ^ 2 - a ^ 4) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (4 * rem) = 2 * Real.sqrt rem := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have hsq3 : Real.sqrt (4 * W) = 2 * Real.sqrt W := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  rw [hsq1, hsq2, hsq3] at hmain
  rw [hE_rel]
  linarith only [hmain]

/-! ## 5. Composition Interface for `[0, 1/16] ∪ [1/16, 19/256]` -/

/-- Composition theorem: given a slab proof of `Conj39At n r` for `1/16 ≤ r ≤ 19/256`,
    combining with `SmallRhoV2Core.conj39At_smallRhoV2` covers all `|ρ| ≤ 19/256`. -/
theorem conj39At_le_19_256_of_slab
    (hslab : ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 1 / 16 ≤ r → r ≤ 19 / 256 → MflConj39.Conj39At n r)
    {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : |ρ| ≤ 19 / 256) :
    MflConj39.Conj39At n ρ :=
  SmallRhoV2Ext19_256.conj39At_le_19_256_of_slab hslab hn hρ

end Conj39SmallRhoExt

