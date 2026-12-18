/-
  Formal Proofs for Conjecture 3.9 Door 3 v2 Zone 2a (`c ∈ [533/10000, 35/100]`)
  and Zone 2b (`c ∈ [35/100, 29/64]`) at ALL `0 < ρ ≤ 1/16`.

  Deliverables:
    1. `zone2a_u8_majorant_nonneg` & `zone2a_u8_majorant_nonpos`:
       Degree-8 algebraic majorant on `u ∈ [0, 1]` via `cert_zone2a_u8_majorant`
       and nonpositivity on `u ≤ 0`.
    2. `zone2a_scalar_closure`:
       Cleared-denominator closure via `cert_zone2a_closure`, `psiAlgBall_sound`,
       `psiAlg_sq_le`, and `ρ`-monotonicity on `[533/10000, 35/100]`.
    3. `zone2b_quartic_majorant`:
       Exact quartic majorant `s1 c - s1 (c + Z) + s1Deriv c * Z - zone2A2 c * Z^2 ≤ zone2B3 c * |Z|^3 + zone2B4 c * Z^4`
       for `c ∈ [35/100, 1/2]` and `Z ∈ [-c, 1 - c]`.
    4. `zone2b_scalar_closure`:
       Cleared-denominator closure via `cert_zone2b_closure`, `psiAlgBall_sound`,
       and `ρ`-monotonicity on `[35/100, 29/64]`.
-/

import Lib.SmallRhoV2Bellman

namespace SmallRhoV2Zone2

open MflKernelCert MflRegimeCertSound SmallRhoV2Log SmallRhoV2F2Bellman SmallRhoV2Bellman

private lemma rpow_neg_half_odd {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x ^ (-(2 * (k : ℝ) + 1) / 2) = 1 / (x ^ k * Real.sqrt x) := by
  rw [show -(2 * (k : ℝ) + 1) / 2 = -((k : ℝ) + 1 / 2) by ring,
    Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_natCast, ← Real.sqrt_eq_rpow, one_div]

/-! ## Shared Kernel, Moments, and RHS Deficit Lower Bound -/

/-- Symmetric order-1/2 Tsallis kernel `s₁(p) = √p + √(1 - p) - 1`. -/
noncomputable def s1 (p : ℝ) : ℝ :=
  Real.sqrt p + Real.sqrt (1 - p) - 1

/-- First derivative `s₁'(p) = 1 / (2 √p) - 1 / (2 √(1 - p))`. -/
noncomputable def s1Deriv (p : ℝ) : ℝ :=
  1 / (2 * Real.sqrt p) - 1 / (2 * Real.sqrt (1 - p))

/-- Quadratic Taylor coefficient `A₂(c) = (1/8) * (c^(-3/2) + (1 - c)^(-3/2))`. -/
noncomputable def zone2A2 (c : ℝ) : ℝ :=
  (1 / 8 : ℝ) * (c ^ (-(3 : ℝ) / 2) + (1 - c) ^ (-(3 : ℝ) / 2))

/-- Cubic majorant coefficient `B₃(c) = (1/16) * |c^(-5/2) - (1 - c)^(-5/2)|`. -/
noncomputable def zone2B3 (c : ℝ) : ℝ :=
  (1 / 16 : ℝ) * |c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)|

/-- Quartic majorant coefficient `B₄(c)` matched at `Z = -c`. -/
noncomputable def zone2B4 (c : ℝ) : ℝ :=
  (s1 c - c * s1Deriv c - zone2A2 c * c ^ 2 - zone2B3 c * c ^ 3) / c ^ 4

noncomputable def zone2Rem (c : ℝ) : ℝ :=
  max 0 (c * (1 - c) - (psiAlg c) ^ 2)

noncomputable def zone2V1 (ρ c : ℝ) : ℝ :=
  ρ ^ 2 * ((psiAlg c) ^ 2 + ρ ^ 2 * zone2Rem c)

noncomputable def zone2M4 (ρ c : ℝ) : ℝ :=
  let w1 := (psiAlg c) ^ 2
  let rem := zone2Rem c
  let l2 := Real.sqrt (Real.sqrt 3) * psiAlg c
  let r2L := 3 * ρ * Real.sqrt rem
  ρ ^ 4 * (3 * w1 ^ 2 + 4 * ρ ^ 2 * Real.sqrt (6 * w1 ^ 3 * rem) +
    6 * l2 ^ 2 * r2L ^ 2 + 4 * l2 * r2L ^ 3 + r2L ^ 4)

noncomputable def zone2M3 (ρ c : ℝ) : ℝ :=
  Real.sqrt (zone2V1 ρ c * zone2M4 ρ c)

noncomputable def zone2m4Half (ρ c : ℝ) : ℝ :=
  let w1 := (psiAlg c) ^ 2
  let rem := zone2Rem c
  let m4Base := Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * w1 ^ 2)) + 3 * ρ * Real.sqrt rem
  min (ρ ^ 4 * m4Base ^ 4) (zone2M4 ρ c)

noncomputable def zone2m3Half (ρ c : ℝ) : ℝ :=
  let rem := zone2Rem c
  let m3Base := (9532 / 10000 : ℝ) * psiAlg c + 2 * ρ * Real.sqrt rem
  min (ρ ^ 3 * m3Base ^ 3) (zone2M3 ρ c)

noncomputable def zone2m6Half (ρ c : ℝ) : ℝ :=
  let rem := zone2Rem c
  let m6Base := (7 / 5 : ℝ) * psiAlg c + 5 * ρ * Real.sqrt rem
  min (ρ ^ 6 * m6Base ^ 6) (c ^ 2 * zone2m4Half ρ c)

noncomputable def zone2m5Half (ρ c : ℝ) : ℝ :=
  Real.sqrt (zone2m4Half ρ c * zone2m6Half ρ c)

noncomputable def zone2m8Neg (ρ c : ℝ) : ℝ :=
  c ^ 2 * zone2m6Half ρ c

noncomputable def zone2m8Pos (ρ c : ℝ) : ℝ :=
  (1 - c) ^ 2 * zone2m6Half ρ c

private lemma zone2Rem_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    zone2Rem c = c * (1 - c) - (psiAlg c) ^ 2 := by
  unfold zone2Rem
  exact max_eq_right (sub_nonneg.mpr (psiAlg_sq_le hc0 hc1))

private lemma zone2Rem_nonneg (c : ℝ) : 0 ≤ zone2Rem c :=
  le_max_left _ _

private lemma zone2V1_nonneg (ρ c : ℝ) : 0 ≤ zone2V1 ρ c := by
  unfold zone2V1
  have hrem := zone2Rem_nonneg c
  positivity

private lemma zone2M4_nonneg {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ zone2M4 ρ c := by
  unfold zone2M4
  have hpsi := psiAlg_nonneg hc0 hc1
  have hrem := zone2Rem_nonneg c
  positivity

private lemma zone2m4Half_nonneg {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ zone2m4Half ρ c := by
  unfold zone2m4Half
  exact le_min (by positivity) (zone2M4_nonneg hρ hc0 hc1)

private lemma zone2m3Half_nonneg {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ zone2m3Half ρ c := by
  unfold zone2m3Half
  have hpsi := psiAlg_nonneg hc0 hc1
  have hrem := zone2Rem_nonneg c
  exact le_min (by positivity) (Real.sqrt_nonneg _)

private lemma zone2m6Half_nonneg {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ zone2m6Half ρ c := by
  unfold zone2m6Half
  have hpsi := psiAlg_nonneg hc0 hc1
  have hrem := zone2Rem_nonneg c
  exact le_min (by positivity) (mul_nonneg (sq_nonneg c) (zone2m4Half_nonneg hρ hc0 hc1))

/-- Quadratic lower bound `(√2 / 8) * ρ^2 ≤ √2 - (√((1-ρ)/2) + √((1+ρ)/2))` for `ρ ∈ [0, 1]`. -/
private lemma rhs_deficit_quad_lb {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 / 8 : ℝ) * Real.sqrt 2 * ρ ^ 2 ≤
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set u := ρ ^ 2
  have hu0 : 0 ≤ u := sq_nonneg ρ
  have hu1 : u ≤ 1 := by nlinarith
  set q := (2 : ℝ) - u / 4
  have hq0 : 0 ≤ q := by dsimp [q]; nlinarith
  have hp1_sq : 4 * (1 - u) ≤ (2 - u) ^ 2 := by
    have hdiff : (2 - u) ^ 2 - 4 * (1 - u) = u ^ 2 := by ring
    linarith [sq_nonneg u]
  have hsqrt_u : 2 * Real.sqrt (1 - u) ≤ 2 - u := by
    have hsq : (2 * Real.sqrt (1 - u)) ^ 2 = 4 * (1 - u) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
    calc 2 * Real.sqrt (1 - u)
        = Real.sqrt ((2 * Real.sqrt (1 - u)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ = Real.sqrt (4 * (1 - u)) := by rw [hsq]
      _ ≤ Real.sqrt ((2 - u) ^ 2) := Real.sqrt_le_sqrt hp1_sq
      _ = 2 - u := Real.sqrt_sq (by linarith)
  have hsum_sq : (Real.sqrt (1 - ρ) + Real.sqrt (1 + ρ)) ^ 2 ≤ q ^ 2 := by
    have h1m : Real.sqrt (1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
    have h1p : Real.sqrt (1 + ρ) ^ 2 = 1 + ρ := Real.sq_sqrt (by linarith)
    have hm : Real.sqrt (1 - ρ) * Real.sqrt (1 + ρ) = Real.sqrt (1 - u) := by
      rw [← Real.sqrt_mul (by linarith)]
      congr 1; dsimp [u]; ring
    have heq : (Real.sqrt (1 - ρ) + Real.sqrt (1 + ρ)) ^ 2 = 2 + 2 * Real.sqrt (1 - u) := by
      nlinarith [h1m, h1p, hm]
    have hq_sq : q ^ 2 = 4 - u + u ^ 2 / 16 := by dsimp [q]; ring
    linarith [sq_nonneg u]
  have hsum_le : Real.sqrt (1 - ρ) + Real.sqrt (1 + ρ) ≤ q := by
    calc Real.sqrt (1 - ρ) + Real.sqrt (1 + ρ)
        = Real.sqrt ((Real.sqrt (1 - ρ) + Real.sqrt (1 + ρ)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (q ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = q := Real.sqrt_sq hq0
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv1 : Real.sqrt ((1 - ρ) / 2) = Real.sqrt (1 - ρ) / Real.sqrt 2 := Real.sqrt_div (by linarith) 2
  have hdiv2 : Real.sqrt ((1 + ρ) / 2) = Real.sqrt (1 + ρ) / Real.sqrt 2 := Real.sqrt_div (by linarith) 2
  have hqdiv : q / Real.sqrt 2 = Real.sqrt 2 - (1 / 8 : ℝ) * Real.sqrt 2 * u := by
    have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hs2_pos.ne']
    dsimp [q]
    nlinarith [hs2sq]
  have hle_div : (Real.sqrt (1 - ρ) + Real.sqrt (1 + ρ)) / Real.sqrt 2 ≤ q / Real.sqrt 2 :=
    div_le_div_of_nonneg_right hsum_le hs2_pos.le
  rw [hdiv1, hdiv2, ← add_div]
  rw [hqdiv] at hle_div
  dsimp [u] at hle_div
  linarith

/-! ## Deliverable 1: `zone2a_u8_majorant_nonneg` & `zone2a_u8_majorant_nonpos` -/

private lemma zone2a_horner_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < evalHornerReal MflConj39SmallRhoV2Cert.majQCoeffs s := by
  have htree := verifySplitTree1D_sound MflConj39SmallRhoV2Cert.predZone2aMajorant
    (fun s' => 0 < evalHornerReal MflConj39SmallRhoV2Cert.majQCoeffs s')
    ?_ 0 1 1 1 MflConj39SmallRhoV2Cert.treeZone2aMajorant MflConj39SmallRhoV2Cert.cert_zone2a_u8_majorant
  · exact htree s (by linarith) (by linarith)
  · intro bs hpred s' hs'
    unfold MflConj39SmallRhoV2Cert.predZone2aMajorant at hpred
    have hok := Ball48.ok_of_isPos hpred
    have hball := evalHorner_sound MflConj39SmallRhoV2Cert.majQCoeffs hs' hok
    exact Ball48.isPos_sound hpred hball

theorem zone2a_u8_majorant_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - Real.sqrt (1 - u) - u / 2 - u ^ 2 / 8 ≤
      u ^ 3 / 16 + (5 / 128) * u ^ 4 + (7 / 256) * u ^ 5 +
        (1 / 40) * u ^ 6 + (283 / 1280) * u ^ 8 := by
  set s := Real.sqrt (1 - u)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    calc s = Real.sqrt (1 - u) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hs_sq : s ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hu_eq : u = 1 - s ^ 2 := by linarith
  have hQ_pos := zone2a_horner_pos hs0 hs1
  have hQ_expand : evalHornerReal MflConj39SmallRhoV2Cert.majQCoeffs s =
      ((((((((283 * s + 1698) * s + 3679) * s + 2264) * s - 3930) * s - 7732) * s - 3517) * s +
        2694) * s + 3649) * s + 1280 := by
    conv_lhs =>
      simp only [evalHornerReal, MflConj39SmallRhoV2Cert.majQCoeffs, List.flatMap, List.foldl,
        List.cons_append, List.nil_append]
      norm_num
    ring
  have hpoly : 1280 * ((u ^ 3 / 16 + (5 / 128) * u ^ 4 + (7 / 256) * u ^ 5 +
      (1 / 40) * u ^ 6 + (283 / 1280) * u ^ 8) -
      (1 - s - u / 2 - u ^ 2 / 8)) =
      s * (1 - s) ^ 6 * evalHornerReal MflConj39SmallRhoV2Cert.majQCoeffs s := by
    rw [hQ_expand, hu_eq]
    ring
  have hprod_nn : 0 ≤ s * (1 - s) ^ 6 * evalHornerReal MflConj39SmallRhoV2Cert.majQCoeffs s :=
    mul_nonneg (mul_nonneg hs0 (pow_nonneg (by linarith) 6)) hQ_pos.le
  linarith

theorem zone2a_u8_majorant_nonpos {u : ℝ} (hu : u ≤ 0) :
    1 - Real.sqrt (1 - u) - u / 2 - u ^ 2 / 8 ≤ 0 := by
  set s := Real.sqrt (1 - u)
  have hs_ge : 1 ≤ s := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 - u) := Real.sqrt_le_sqrt (by linarith)
  have hs_sq : s ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hu_eq : u = 1 - s ^ 2 := by linarith
  have hid : 8 * (1 - s - u / 2 - u ^ 2 / 8) = -(s - 1) ^ 3 * (s + 3) := by
    rw [hu_eq]
    ring
  have hnonneg : 0 ≤ (s - 1) ^ 3 * (s + 3) :=
    mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
  linarith

/-- Helper: combine `u^8` majorants into the `s₁` Taylor remainder on `c ∈ (0, 1/2]`. -/
theorem zone2a_s1_majorant {c Z : ℝ} (hc0 : 0 < c) (_hc1 : c ≤ 1 / 2)
    (hZc : -c ≤ Z) (hZ1c : Z ≤ 1 - c) :
    let Zn := max (-Z) 0
    let Zp := max Z 0
    s1 c - s1 (c + Z) + s1Deriv c * Z - zone2A2 c * Z ^ 2 ≤
      (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) * Zn ^ 3 + (1 - c) ^ (-(5 : ℝ) / 2) * Zp ^ 3) +
      (5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) * Zn ^ 4 + (1 - c) ^ (-(7 : ℝ) / 2) * Zp ^ 4) +
      (7 / 256 : ℝ) * (c ^ (-(9 : ℝ) / 2) * Zn ^ 5 + (1 - c) ^ (-(9 : ℝ) / 2) * Zp ^ 5) +
      (1 / 40 : ℝ) * (c ^ (-(11 : ℝ) / 2) * Zn ^ 6 + (1 - c) ^ (-(11 : ℝ) / 2) * Zp ^ 6) +
      (283 / 1280 : ℝ) * (c ^ (-(15 : ℝ) / 2) * Zn ^ 8 + (1 - c) ^ (-(15 : ℝ) / 2) * Zp ^ 8) := by
  intro Zn Zp
  have homc_pos : 0 < 1 - c := by linarith
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hs1c_pos : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr homc_pos
  have hrpow_id : ∀ {x : ℝ}, 0 < x → ∀ k : ℕ,
      x ^ (-(2 * (k : ℝ) + 1) / 2) = 1 / (x ^ k * Real.sqrt x) :=
    fun hx k => rpow_neg_half_odd hx k
  have hA2_eq : zone2A2 c = 1 / (8 * c * Real.sqrt c) + 1 / (8 * (1 - c) * Real.sqrt (1 - c)) := by
    unfold zone2A2
    have h1 : c ^ (-(3 : ℝ) / 2) = 1 / (c * Real.sqrt c) := by
      rw [show (-(3 : ℝ) / 2) = -(2 * ((1 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id hc0 1, pow_one]
    have h2 : (1 - c) ^ (-(3 : ℝ) / 2) = 1 / ((1 - c) * Real.sqrt (1 - c)) := by
      rw [show (-(3 : ℝ) / 2) = -(2 * ((1 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id homc_pos 1, pow_one]
    rw [h1, h2]
    field_simp [hc0.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
  have hsplit : s1 c - s1 (c + Z) + s1Deriv c * Z - zone2A2 c * Z ^ 2 =
      Real.sqrt c * (1 - Real.sqrt (1 - (-Z / c)) - (-Z / c) / 2 - (-Z / c) ^ 2 / 8) +
      Real.sqrt (1 - c) * (1 - Real.sqrt (1 - Z / (1 - c)) - Z / (1 - c) / 2 - (Z / (1 - c)) ^ 2 / 8) := by
    have hsc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
    have hs1c_sq : Real.sqrt (1 - c) ^ 2 = 1 - c := Real.sq_sqrt homc_pos.le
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
    unfold s1 s1Deriv
    rw [hA2_eq]
    have hl1 : Real.sqrt c * (1 - Real.sqrt (1 - (-Z / c)) - (-Z / c) / 2 - (-Z / c) ^ 2 / 8) =
        Real.sqrt c - Real.sqrt (c + Z) + Z / (2 * Real.sqrt c) - Z ^ 2 / (8 * c * Real.sqrt c) := by
      rw [mul_sub, mul_sub, mul_sub, mul_one, hrt1]
      field_simp [hc0.ne', hsc_pos.ne']
      ring_nf
      rw [hsc_sq]
      ring
    have hl2 : Real.sqrt (1 - c) * (1 - Real.sqrt (1 - Z / (1 - c)) - Z / (1 - c) / 2 - (Z / (1 - c)) ^ 2 / 8) =
        Real.sqrt (1 - c) - Real.sqrt (1 - (c + Z)) - Z / (2 * Real.sqrt (1 - c)) -
          Z ^ 2 / (8 * (1 - c) * Real.sqrt (1 - c)) := by
      rw [mul_sub, mul_sub, mul_sub, mul_one, hrt2]
      field_simp [homc_pos.ne', hs1c_pos.ne']
      ring_nf
      rw [hs1c_sq]
      ring
    rw [hl1, hl2]
    ring
  rw [hsplit]
  have h5_c : c ^ (-(5 : ℝ) / 2) = 1 / (c ^ 2 * Real.sqrt c) := by
    rw [show (-(5 : ℝ) / 2) = -(2 * ((2 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id hc0 2]
  have h7_c : c ^ (-(7 : ℝ) / 2) = 1 / (c ^ 3 * Real.sqrt c) := by
    rw [show (-(7 : ℝ) / 2) = -(2 * ((3 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id hc0 3]
  have h9_c : c ^ (-(9 : ℝ) / 2) = 1 / (c ^ 4 * Real.sqrt c) := by
    rw [show (-(9 : ℝ) / 2) = -(2 * ((4 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id hc0 4]
  have h11_c : c ^ (-(11 : ℝ) / 2) = 1 / (c ^ 5 * Real.sqrt c) := by
    rw [show (-(11 : ℝ) / 2) = -(2 * ((5 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id hc0 5]
  have h15_c : c ^ (-(15 : ℝ) / 2) = 1 / (c ^ 7 * Real.sqrt c) := by
    rw [show (-(15 : ℝ) / 2) = -(2 * ((7 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id hc0 7]
  have h5_1c : (1 - c) ^ (-(5 : ℝ) / 2) = 1 / ((1 - c) ^ 2 * Real.sqrt (1 - c)) := by
    rw [show (-(5 : ℝ) / 2) = -(2 * ((2 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id homc_pos 2]
  have h7_1c : (1 - c) ^ (-(7 : ℝ) / 2) = 1 / ((1 - c) ^ 3 * Real.sqrt (1 - c)) := by
    rw [show (-(7 : ℝ) / 2) = -(2 * ((3 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id homc_pos 3]
  have h9_1c : (1 - c) ^ (-(9 : ℝ) / 2) = 1 / ((1 - c) ^ 4 * Real.sqrt (1 - c)) := by
    rw [show (-(9 : ℝ) / 2) = -(2 * ((4 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id homc_pos 4]
  have h11_1c : (1 - c) ^ (-(11 : ℝ) / 2) = 1 / ((1 - c) ^ 5 * Real.sqrt (1 - c)) := by
    rw [show (-(11 : ℝ) / 2) = -(2 * ((5 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id homc_pos 5]
  have h15_1c : (1 - c) ^ (-(15 : ℝ) / 2) = 1 / ((1 - c) ^ 7 * Real.sqrt (1 - c)) := by
    rw [show (-(15 : ℝ) / 2) = -(2 * ((7 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id homc_pos 7]
  rcases le_total Z 0 with hZ0 | hZ0
  · have hZn : Zn = -Z := max_eq_left (by linarith)
    have hZp : Zp = 0 := max_eq_right hZ0
    have hu1_0 : 0 ≤ -Z / c := div_nonneg (by linarith) hc0.le
    have hu1_1 : -Z / c ≤ 1 := by rw [div_le_one hc0]; linarith
    have hu2_0 : Z / (1 - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hZ0 homc_pos.le
    have hm1 := mul_le_mul_of_nonneg_left (zone2a_u8_majorant_nonneg hu1_0 hu1_1) hsc_pos.le
    have hm2 := mul_le_mul_of_nonneg_left (zone2a_u8_majorant_nonpos hu2_0) hs1c_pos.le
    have hpow_c : ∀ k : ℕ, 1 ≤ k →
        Real.sqrt c * (-Z / c) ^ k = 1 / (c ^ (k - 1) * Real.sqrt c) * (-Z) ^ k := by
      intro k hk
      cases k with
      | zero => omega
      | succ m =>
        rw [div_pow, show m + 1 - 1 = m by omega]
        field_simp [hc0.ne', hsc_pos.ne']
        rw [Real.sq_sqrt hc0.le, pow_succ]
        ring
    rw [hZn, hZp]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    rw [h5_c, h7_c, h9_c, h11_c, h15_c]
    have hp3 : Real.sqrt c * (-Z / c) ^ 3 = 1 / (c ^ 2 * Real.sqrt c) * (-Z) ^ 3 := by
      simpa using hpow_c 3 (by omega)
    have hp4 : Real.sqrt c * (-Z / c) ^ 4 = 1 / (c ^ 3 * Real.sqrt c) * (-Z) ^ 4 := by
      simpa using hpow_c 4 (by omega)
    have hp5 : Real.sqrt c * (-Z / c) ^ 5 = 1 / (c ^ 4 * Real.sqrt c) * (-Z) ^ 5 := by
      simpa using hpow_c 5 (by omega)
    have hp6 : Real.sqrt c * (-Z / c) ^ 6 = 1 / (c ^ 5 * Real.sqrt c) * (-Z) ^ 6 := by
      simpa using hpow_c 6 (by omega)
    have hp8 : Real.sqrt c * (-Z / c) ^ 8 = 1 / (c ^ 7 * Real.sqrt c) * (-Z) ^ 8 := by
      simpa using hpow_c 8 (by omega)
    have hdist : Real.sqrt c * ((-Z / c) ^ 3 / 16 + 5 / 128 * (-Z / c) ^ 4 +
        7 / 256 * (-Z / c) ^ 5 + 1 / 40 * (-Z / c) ^ 6 + 283 / 1280 * (-Z / c) ^ 8) =
        1 / 16 * (Real.sqrt c * (-Z / c) ^ 3) + 5 / 128 * (Real.sqrt c * (-Z / c) ^ 4) +
        7 / 256 * (Real.sqrt c * (-Z / c) ^ 5) + 1 / 40 * (Real.sqrt c * (-Z / c) ^ 6) +
        283 / 1280 * (Real.sqrt c * (-Z / c) ^ 8) := by ring
    rw [hdist, hp3, hp4, hp5, hp6, hp8] at hm1
    linarith only [hm1, hm2]
  · have hZn : Zn = 0 := max_eq_right (by linarith)
    have hZp : Zp = Z := max_eq_left hZ0
    have hu1_0 : -Z / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc0.le
    have hu2_0 : 0 ≤ Z / (1 - c) := div_nonneg hZ0 homc_pos.le
    have hu2_1 : Z / (1 - c) ≤ 1 := by rw [div_le_one homc_pos]; linarith
    have hm1 := mul_le_mul_of_nonneg_left (zone2a_u8_majorant_nonpos hu1_0) hsc_pos.le
    have hm2 := mul_le_mul_of_nonneg_left (zone2a_u8_majorant_nonneg hu2_0 hu2_1) hs1c_pos.le
    have hpow_1c : ∀ k : ℕ, 1 ≤ k →
        Real.sqrt (1 - c) * (Z / (1 - c)) ^ k =
          1 / ((1 - c) ^ (k - 1) * Real.sqrt (1 - c)) * Z ^ k := by
      intro k hk
      cases k with
      | zero => omega
      | succ m =>
        rw [div_pow, show m + 1 - 1 = m by omega]
        field_simp [homc_pos.ne', hs1c_pos.ne']
        rw [Real.sq_sqrt homc_pos.le, pow_succ]
        ring
    rw [hZn, hZp]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    rw [h5_1c, h7_1c, h9_1c, h11_1c, h15_1c]
    have hp3 : Real.sqrt (1 - c) * (Z / (1 - c)) ^ 3 = 1 / ((1 - c) ^ 2 * Real.sqrt (1 - c)) * Z ^ 3 := by
      simpa using hpow_1c 3 (by omega)
    have hp4 : Real.sqrt (1 - c) * (Z / (1 - c)) ^ 4 = 1 / ((1 - c) ^ 3 * Real.sqrt (1 - c)) * Z ^ 4 := by
      simpa using hpow_1c 4 (by omega)
    have hp5 : Real.sqrt (1 - c) * (Z / (1 - c)) ^ 5 = 1 / ((1 - c) ^ 4 * Real.sqrt (1 - c)) * Z ^ 5 := by
      simpa using hpow_1c 5 (by omega)
    have hp6 : Real.sqrt (1 - c) * (Z / (1 - c)) ^ 6 = 1 / ((1 - c) ^ 5 * Real.sqrt (1 - c)) * Z ^ 6 := by
      simpa using hpow_1c 6 (by omega)
    have hp8 : Real.sqrt (1 - c) * (Z / (1 - c)) ^ 8 = 1 / ((1 - c) ^ 7 * Real.sqrt (1 - c)) * Z ^ 8 := by
      simpa using hpow_1c 8 (by omega)
    have hdist : Real.sqrt (1 - c) * ((Z / (1 - c)) ^ 3 / 16 + 5 / 128 * (Z / (1 - c)) ^ 4 +
        7 / 256 * (Z / (1 - c)) ^ 5 + 1 / 40 * (Z / (1 - c)) ^ 6 + 283 / 1280 * (Z / (1 - c)) ^ 8) =
        1 / 16 * (Real.sqrt (1 - c) * (Z / (1 - c)) ^ 3) +
        5 / 128 * (Real.sqrt (1 - c) * (Z / (1 - c)) ^ 4) +
        7 / 256 * (Real.sqrt (1 - c) * (Z / (1 - c)) ^ 5) +
        1 / 40 * (Real.sqrt (1 - c) * (Z / (1 - c)) ^ 6) +
        283 / 1280 * (Real.sqrt (1 - c) * (Z / (1 - c)) ^ 8) := by ring
    rw [hdist, hp3, hp4, hp5, hp6, hp8] at hm2
    linarith only [hm1, hm2]

/-! ## Deliverable 2: `zone2a_scalar_closure` -/

set_option maxHeartbeats 400000 in
private lemma zone2a_closure_cert_ineq {c : ℝ} (hc0 : 533 / 10000 ≤ c) (hc1 : c ≤ 35 / 100) :
    let omc := 1 - c
    let sc := Real.sqrt c
    let s1c := Real.sqrt omc
    let D := 1280 * c ^ 7 * omc ^ 7 * sc * s1c
    let DA2 := 160 * c ^ 6 * omc ^ 6 * (omc * s1c + c * sc)
    let r : ℝ := 1 / 16
    let v1R2 := zone2V1 r c / r ^ 2
    let m4R2 := zone2M4 r c / r ^ 2
    let m3R2 := zone2M3 r c / r ^ 2
    let m4HalfR2 := zone2m4Half r c / r ^ 2
    let m3HalfR2 := zone2m3Half r c / r ^ 2
    let m5HalfR2 := zone2m5Half r c / r ^ 2
    let m6HalfR2 := zone2m6Half r c / r ^ 2
    let m8NegR2 := zone2m8Neg r c / r ^ 2
    let m8PosR2 := zone2m8Pos r c / r ^ 2
    let Dt3 := 80 * c ^ 5 * omc ^ 5 * ((omc ^ 2 * s1c - c ^ 2 * sc) * m3HalfR2 + c ^ 2 * sc * m3R2)
    let Dt4 := 50 * c ^ 4 * omc ^ 4 * ((omc ^ 3 * s1c - c ^ 3 * sc) * m4HalfR2 + c ^ 3 * sc * m4R2)
    let Dt5 := 35 * c ^ 3 * omc ^ 3 * (omc ^ 4 * s1c + c ^ 4 * sc) * m5HalfR2
    let Dt6 := 32 * c ^ 2 * omc ^ 2 * (omc ^ 5 * s1c + c ^ 5 * sc) * m6HalfR2
    let Dt8 := 283 * (omc ^ 7 * s1c * m8NegR2 + c ^ 7 * sc * m8PosR2)
    DA2 * v1R2 + Dt3 + Dt4 + Dt5 + Dt6 + Dt8 < (1 / 8 : ℝ) * Real.sqrt 2 * D := by
  have htree := verifySplitTree1D_sound MflConj39SmallRhoV2Cert.predZone2aClosure
    (fun c' => 533 / 10000 ≤ c' → c' ≤ 35 / 100 →
      let omc := 1 - c'
      let sc := Real.sqrt c'
      let s1c := Real.sqrt omc
      let D := 1280 * c' ^ 7 * omc ^ 7 * sc * s1c
      let DA2 := 160 * c' ^ 6 * omc ^ 6 * (omc * s1c + c' * sc)
      let r : ℝ := 1 / 16
      let v1R2 := zone2V1 r c' / r ^ 2
      let m4R2 := zone2M4 r c' / r ^ 2
      let m3R2 := zone2M3 r c' / r ^ 2
      let m4HalfR2 := zone2m4Half r c' / r ^ 2
      let m3HalfR2 := zone2m3Half r c' / r ^ 2
      let m5HalfR2 := zone2m5Half r c' / r ^ 2
      let m6HalfR2 := zone2m6Half r c' / r ^ 2
      let m8NegR2 := zone2m8Neg r c' / r ^ 2
      let m8PosR2 := zone2m8Pos r c' / r ^ 2
      let Dt3 := 80 * c' ^ 5 * omc ^ 5 * ((omc ^ 2 * s1c - c' ^ 2 * sc) * m3HalfR2 + c' ^ 2 * sc * m3R2)
      let Dt4 := 50 * c' ^ 4 * omc ^ 4 * ((omc ^ 3 * s1c - c' ^ 3 * sc) * m4HalfR2 + c' ^ 3 * sc * m4R2)
      let Dt5 := 35 * c' ^ 3 * omc ^ 3 * (omc ^ 4 * s1c + c' ^ 4 * sc) * m5HalfR2
      let Dt6 := 32 * c' ^ 2 * omc ^ 2 * (omc ^ 5 * s1c + c' ^ 5 * sc) * m6HalfR2
      let Dt8 := 283 * (omc ^ 7 * s1c * m8NegR2 + c' ^ 7 * sc * m8PosR2)
      DA2 * v1R2 + Dt3 + Dt4 + Dt5 + Dt6 + Dt8 < (1 / 8 : ℝ) * Real.sqrt 2 * D)
    ?_ 533 10000 35 100 MflConj39SmallRhoV2Cert.treeZone2aClosure MflConj39SmallRhoV2Cert.cert_zone2a_closure
  · exact htree c (by linarith) (by linarith) hc0 hc1
  · intro bc hpred c' hc' hc'0 hc'1
    unfold MflConj39SmallRhoV2Cert.predZone2aClosure at hpred
    extract_lets oneB omcB scB s1cB c2B c3B c4B c5B c6B c7B
      omc2B omc3B omc4B omc5B omc6B omc7B DB DA2B psiB w1B remB
      rB r2B r4B v1R2B l2B r2LB w1SqB m4NoR4B m4R2B m3R2B
      m4BaseB m4HalfR2B m3BaseB m3HalfR2B m6BaseB m6BaseSqB m6HalfR2B
      m4HalfNoR4B m6HalfNoR4B m5HalfR2B m8NegR2B m8PosR2B
      Dt3B Dt4B Dt5B Dt6B Dt8B lhsB rhsB at hpred
    have hone : oneB = Ball48.ofInt 1 := rfl
    have homc : omcB = Ball48.sub oneB bc := rfl
    have hsc : scB = Ball48.sqrt bc := rfl
    have hs1c : s1cB = Ball48.sqrt omcB := rfl
    have hc2 : c2B = Ball48.sq bc := rfl
    have hc3 : c3B = Ball48.mul c2B bc := rfl
    have hc4 : c4B = Ball48.sq c2B := rfl
    have hc5 : c5B = Ball48.mul c4B bc := rfl
    have hc6 : c6B = Ball48.mul c4B c2B := rfl
    have hc7 : c7B = Ball48.mul c4B c3B := rfl
    have homc2 : omc2B = Ball48.sq omcB := rfl
    have homc3 : omc3B = Ball48.mul omc2B omcB := rfl
    have homc4 : omc4B = Ball48.sq omc2B := rfl
    have homc5 : omc5B = Ball48.mul omc4B omcB := rfl
    have homc6 : omc6B = Ball48.mul omc4B omc2B := rfl
    have homc7 : omc7B = Ball48.mul omc4B omc3B := rfl
    have hD : DB = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 1280) c7B) omc7B) scB) s1cB := rfl
    have hDA2 : DA2B = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 160) c6B) omc6B)
      (Ball48.add (Ball48.mul omcB s1cB) (Ball48.mul bc scB)) := rfl
    have hpsi : psiB = MflConj39SmallRhoV2Cert.psiAlgBall bc := rfl
    have hw1 : w1B = Ball48.sq psiB := rfl
    have hrem : remB = MflConj39SmallRhoV2Cert.ballMax (Ball48.ofInt 0) (Ball48.sub (Ball48.mul bc omcB) w1B) := rfl
    have hr : rB = Ball48.ofRat 1 16 := rfl
    have hr2 : r2B = Ball48.sq rB := rfl
    have hr4 : r4B = Ball48.sq r2B := rfl
    have hv1R2 : v1R2B = Ball48.add w1B (Ball48.mul r2B remB) := rfl
    have hl2 : l2B = Ball48.mul (Ball48.sqrt (Ball48.sqrt (Ball48.ofInt 3))) psiB := rfl
    have hr2L : r2LB = Ball48.mul (Ball48.mul (Ball48.ofInt 3) rB) (Ball48.sqrt remB) := rfl
    have hw1Sq : w1SqB = Ball48.sq w1B := rfl
    have hm4NoR4 : m4NoR4B = Ball48.add
      (Ball48.add
        (Ball48.add
          (Ball48.add (Ball48.mul (Ball48.ofInt 3) w1SqB)
                      (Ball48.mul (Ball48.mul (Ball48.ofInt 4) r2B)
                                  (Ball48.sqrt (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.mul w1SqB w1B)) remB))))
          (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.sq l2B)) (Ball48.sq r2LB)))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 4) l2B) (Ball48.mul (Ball48.sq r2LB) r2LB)))
      (Ball48.sq (Ball48.sq r2LB)) := rfl
    have hm4R2 : m4R2B = Ball48.mul r2B m4NoR4B := rfl
    have hm3R2 : m3R2B = Ball48.mul (Ball48.sqrt (Ball48.mul v1R2B m4NoR4B)) rB := rfl
    have hm4Base : m4BaseB = Ball48.add (Ball48.sqrt (Ball48.sqrt (Ball48.mul (Ball48.ofRat 3 2) w1SqB)))
                             (Ball48.mul (Ball48.mul (Ball48.ofInt 3) rB) (Ball48.sqrt remB)) := rfl
    have hm4HalfR2 : m4HalfR2B = MflConj39SmallRhoV2Cert.ballMin (Ball48.mul r2B (Ball48.sq (Ball48.sq m4BaseB))) m4R2B := rfl
    have hm3Base : m3BaseB = Ball48.add (Ball48.mul (Ball48.ofRat 9532 10000) psiB)
                             (Ball48.mul (Ball48.mul (Ball48.ofInt 2) rB) (Ball48.sqrt remB)) := rfl
    have hm3HalfR2 : m3HalfR2B = MflConj39SmallRhoV2Cert.ballMin (Ball48.mul rB (Ball48.mul (Ball48.sq m3BaseB) m3BaseB)) m3R2B := rfl
    have hm6Base : m6BaseB = Ball48.add (Ball48.mul (Ball48.ofRat 7 5) psiB)
                             (Ball48.mul (Ball48.mul (Ball48.ofInt 5) rB) (Ball48.sqrt remB)) := rfl
    have hm6BaseSq : m6BaseSqB = Ball48.sq m6BaseB := rfl
    have hm6HalfR2 : m6HalfR2B = MflConj39SmallRhoV2Cert.ballMin (Ball48.mul r4B (Ball48.mul (Ball48.sq m6BaseSqB) m6BaseSqB)) (Ball48.mul c2B m4HalfR2B) := rfl
    have hm4HalfNoR4 : m4HalfNoR4B = MflConj39SmallRhoV2Cert.ballMin (Ball48.sq (Ball48.sq m4BaseB)) m4NoR4B := rfl
    have hm6HalfNoR4 : m6HalfNoR4B = MflConj39SmallRhoV2Cert.ballMin (Ball48.mul r2B (Ball48.mul (Ball48.sq m6BaseSqB) m6BaseSqB)) (Ball48.mul c2B m4HalfNoR4B) := rfl
    have hm5HalfR2 : m5HalfR2B = Ball48.mul (Ball48.mul r2B (Ball48.sqrt m4HalfNoR4B)) (Ball48.sqrt m6HalfNoR4B) := rfl
    have hm8NegR2 : m8NegR2B = Ball48.mul c2B m6HalfR2B := rfl
    have hm8PosR2 : m8PosR2B = Ball48.mul omc2B m6HalfR2B := rfl
    have hDt3 : Dt3B = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 80) c5B) omc5B)
      (Ball48.add (Ball48.mul (Ball48.sub (Ball48.mul omc2B s1cB) (Ball48.mul c2B scB)) m3HalfR2B)
                  (Ball48.mul (Ball48.mul c2B scB) m3R2B)) := rfl
    have hDt4 : Dt4B = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 50) c4B) omc4B)
      (Ball48.add (Ball48.mul (Ball48.sub (Ball48.mul omc3B s1cB) (Ball48.mul c3B scB)) m4HalfR2B)
                  (Ball48.mul (Ball48.mul c3B scB) m4R2B)) := rfl
    have hDt5 : Dt5B = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 35) c3B) omc3B)
      (Ball48.add (Ball48.mul omc4B s1cB) (Ball48.mul c4B scB))) m5HalfR2B := rfl
    have hDt6 : Dt6B = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 32) c2B) omc2B)
      (Ball48.add (Ball48.mul omc5B s1cB) (Ball48.mul c5B scB))) m6HalfR2B := rfl
    have hDt8 : Dt8B = Ball48.mul (Ball48.ofInt 283)
      (Ball48.add (Ball48.mul (Ball48.mul omc7B s1cB) m8NegR2B) (Ball48.mul (Ball48.mul c7B scB) m8PosR2B)) := rfl
    have hlhs : lhsB = Ball48.add (Ball48.add (Ball48.add (Ball48.add (Ball48.add (Ball48.mul DA2B v1R2B) Dt3B) Dt4B) Dt5B) Dt6B) Dt8B := rfl
    have hrhs : rhsB = Ball48.mul (Ball48.mul (Ball48.ofRat 1 8) (Ball48.sqrt (Ball48.ofInt 2))) DB := rfl
    clear_value oneB omcB scB s1cB c2B c3B c4B c5B c6B c7B
      omc2B omc3B omc4B omc5B omc6B omc7B DB DA2B psiB w1B remB
      rB r2B r4B v1R2B l2B r2LB w1SqB m4NoR4B m4R2B m3R2B
      m4BaseB m4HalfR2B m3BaseB m3HalfR2B m6BaseB m6BaseSqB m6HalfR2B
      m4HalfNoR4B m6HalfNoR4B m5HalfR2B m8NegR2B m8PosR2B
      Dt3B Dt4B Dt5B Dt6B Dt8B lhsB rhsB
    have hsubOk := Ball48.ok_of_isPos hpred
    have hrhsOk := (Ball48.ok_of_sub hsubOk).1
    have hlhsOk := (Ball48.ok_of_sub hsubOk).2
    have hlhsOk' := hlhs ▸ hlhsOk
    have hlhs5Ok := (Ball48.ok_of_add hlhsOk').1
    have hDt8Ok := (Ball48.ok_of_add hlhsOk').2
    have hlhs4Ok := (Ball48.ok_of_add hlhs5Ok).1
    have hDt6Ok := (Ball48.ok_of_add hlhs5Ok).2
    have hlhs3Ok := (Ball48.ok_of_add hlhs4Ok).1
    have hDt5Ok := (Ball48.ok_of_add hlhs4Ok).2
    have hlhs2Ok := (Ball48.ok_of_add hlhs3Ok).1
    have hDt4Ok := (Ball48.ok_of_add hlhs3Ok).2
    have hlhs1Ok := (Ball48.ok_of_add hlhs2Ok).1
    have hDt3Ok := (Ball48.ok_of_add hlhs2Ok).2
    have hDA2Ok := (Ball48.ok_of_mul hlhs1Ok).1
    have hv1R2Ok := (Ball48.ok_of_mul hlhs1Ok).2
    have hrhsOk' := hrhs ▸ hrhsOk
    have hrhs1Ok := (Ball48.ok_of_mul hrhsOk').1
    have hDOk := (Ball48.ok_of_mul hrhsOk').2
    have hsq2Ok := (Ball48.ok_of_mul hrhs1Ok).2
    have hDOk' := hD ▸ hDOk
    have hD_1 := (Ball48.ok_of_mul hDOk').1
    have hs1cOk := (Ball48.ok_of_mul hDOk').2
    have hD_2 := (Ball48.ok_of_mul hD_1).1
    have hscOk := (Ball48.ok_of_mul hD_1).2
    have hD_3 := (Ball48.ok_of_mul hD_2).1
    have homc7Ok := (Ball48.ok_of_mul hD_2).2
    have hc7Ok := (Ball48.ok_of_mul hD_3).2
    have hcOk := Ball48.ok_of_sqrt (hsc ▸ hscOk)
    have homcOk := Ball48.ok_of_sqrt (hs1c ▸ hs1cOk)
    have honeOk := (Ball48.ok_of_sub (homc ▸ homcOk)).1
    have hc7Ok' := hc7 ▸ hc7Ok
    have hc4Ok := (Ball48.ok_of_mul hc7Ok').1
    have hc3Ok := (Ball48.ok_of_mul hc7Ok').2
    have hc2Ok := Ball48.ok_of_sq (hc4 ▸ hc4Ok)
    have homc7Ok' := homc7 ▸ homc7Ok
    have homc4Ok := (Ball48.ok_of_mul homc7Ok').1
    have homc3Ok := (Ball48.ok_of_mul homc7Ok').2
    have homc2Ok := Ball48.ok_of_sq (homc4 ▸ homc4Ok)
    have hDt3Ok' := hDt3 ▸ hDt3Ok
    have hc5Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDt3Ok').1).1).2
    have homc5Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul hDt3Ok').1).2
    have hDA2Ok' := hDA2 ▸ hDA2Ok
    have hc6Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDA2Ok').1).1).2
    have homc6Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul hDA2Ok').1).2
    have hDA2SumOk := (Ball48.ok_of_mul hDA2Ok').2
    have hv1R2Ok' := hv1R2 ▸ hv1R2Ok
    have hw1Ok := (Ball48.ok_of_add hv1R2Ok').1
    have hr2remOk := (Ball48.ok_of_add hv1R2Ok').2
    have hpsiOk := Ball48.ok_of_sq (hw1 ▸ hw1Ok)
    have hr2Ok := (Ball48.ok_of_mul hr2remOk).1
    have hremOk := (Ball48.ok_of_mul hr2remOk).2
    have hrOk := Ball48.ok_of_sq (hr2 ▸ hr2Ok)
    have hremSubOk := (Ball48.ok_of_max (hrem ▸ hremOk)).2
    have hcomcOk := (Ball48.ok_of_sub hremSubOk).1
    have hDt3SumOk := (Ball48.ok_of_mul hDt3Ok').2
    have hm3HalfR2Ok := (Ball48.ok_of_mul (Ball48.ok_of_add hDt3SumOk).1).2
    have hm3R2Ok := (Ball48.ok_of_mul (Ball48.ok_of_add hDt3SumOk).2).2
    have hDt4Ok' := hDt4 ▸ hDt4Ok
    have hDt4SumOk := (Ball48.ok_of_mul hDt4Ok').2
    have hm4HalfR2Ok := (Ball48.ok_of_mul (Ball48.ok_of_add hDt4SumOk).1).2
    have hm4R2Ok := (Ball48.ok_of_mul (Ball48.ok_of_add hDt4SumOk).2).2
    have hDt5Ok' := hDt5 ▸ hDt5Ok
    have hm5HalfR2Ok := (Ball48.ok_of_mul hDt5Ok').2
    have hDt6Ok' := hDt6 ▸ hDt6Ok
    have hm6HalfR2Ok := (Ball48.ok_of_mul hDt6Ok').2
    have hDt8Ok' := hDt8 ▸ hDt8Ok
    have hDt8SumOk := (Ball48.ok_of_mul hDt8Ok').2
    have hm8NegR2Ok := (Ball48.ok_of_mul (Ball48.ok_of_add hDt8SumOk).1).2
    have hm8PosR2Ok := (Ball48.ok_of_mul (Ball48.ok_of_add hDt8SumOk).2).2
    have hm4NoR4Ok := (Ball48.ok_of_mul (hm4R2 ▸ hm4R2Ok)).2
    have hm4NoR4Ok' := hm4NoR4 ▸ hm4NoR4Ok
    have hm4_4Ok := (Ball48.ok_of_add hm4NoR4Ok').1
    have hr2L4Ok := (Ball48.ok_of_add hm4NoR4Ok').2
    have hr2L2Ok := Ball48.ok_of_sq hr2L4Ok
    have hr2LOk := Ball48.ok_of_sq hr2L2Ok
    have hm4_3Ok := (Ball48.ok_of_add hm4_4Ok).1
    have hm4_t4Ok := (Ball48.ok_of_add hm4_4Ok).2
    have hm4_2Ok := (Ball48.ok_of_add hm4_3Ok).1
    have hm4_t3Ok := (Ball48.ok_of_add hm4_3Ok).2
    have hm4_1Ok := (Ball48.ok_of_add hm4_2Ok).1
    have hm4_t2Ok := (Ball48.ok_of_add hm4_2Ok).2
    have hw1SqOk := (Ball48.ok_of_mul hm4_1Ok).2
    have hsremOk := (Ball48.ok_of_mul (hr2L ▸ hr2LOk)).2
    have h3rOk := (Ball48.ok_of_mul (hr2L ▸ hr2LOk)).1
    have hs6w3remOk := (Ball48.ok_of_mul hm4_t2Ok).2
    have h6w3remOk := Ball48.ok_of_sqrt hs6w3remOk
    have h6w3Ok := (Ball48.ok_of_mul h6w3remOk).1
    have hw1CubOk := (Ball48.ok_of_mul h6w3Ok).2
    have hl2SqOk := (Ball48.ok_of_mul (Ball48.ok_of_mul hm4_t3Ok).1).2
    have hl2Ok := Ball48.ok_of_sq hl2SqOk
    have hsqsq3Ok := (Ball48.ok_of_mul (hl2 ▸ hl2Ok)).1
    have hsq3Ok := Ball48.ok_of_sqrt hsqsq3Ok
    have hr2L3Ok := (Ball48.ok_of_mul hm4_t4Ok).2
    have hm3SqrtOk := (Ball48.ok_of_mul (hm3R2 ▸ hm3R2Ok)).1
    have hv1m4Ok := Ball48.ok_of_sqrt hm3SqrtOk
    have hm4Base4r2Ok := (Ball48.ok_of_min (hm4HalfR2 ▸ hm4HalfR2Ok)).1
    have hm4Base4Ok := (Ball48.ok_of_mul hm4Base4r2Ok).2
    have hm4Base2Ok := Ball48.ok_of_sq hm4Base4Ok
    have hm4BaseOk := Ball48.ok_of_sq hm4Base2Ok
    have hm4BaseOk' := hm4Base ▸ hm4BaseOk
    have hm4Base1Ok := (Ball48.ok_of_add hm4BaseOk').1
    have hm4Base2_Ok := (Ball48.ok_of_add hm4BaseOk').2
    have hm4Base1sOk := Ball48.ok_of_sqrt hm4Base1Ok
    have hm4Base1mOk := Ball48.ok_of_sqrt hm4Base1sOk
    have hm3Base3rOk := (Ball48.ok_of_min (hm3HalfR2 ▸ hm3HalfR2Ok)).1
    have hm3Base3Ok := (Ball48.ok_of_mul hm3Base3rOk).2
    have hm3Base2Ok := (Ball48.ok_of_mul hm3Base3Ok).1
    have hm3BaseOk := Ball48.ok_of_sq hm3Base2Ok
    have hm3BaseOk' := hm3Base ▸ hm3BaseOk
    have hm3Base1Ok := (Ball48.ok_of_add hm3BaseOk').1
    have hm3Base2_Ok := (Ball48.ok_of_add hm3BaseOk').2
    have hm6Base6r4Ok := (Ball48.ok_of_min (hm6HalfR2 ▸ hm6HalfR2Ok)).1
    have hr4Ok := (Ball48.ok_of_mul hm6Base6r4Ok).1
    have hm6Base6Ok := (Ball48.ok_of_mul hm6Base6r4Ok).2
    have hm6Base4Ok := (Ball48.ok_of_mul hm6Base6Ok).1
    have hm6BaseSqOk := Ball48.ok_of_sq hm6Base4Ok
    have hm6BaseOk := Ball48.ok_of_sq (hm6BaseSq ▸ hm6BaseSqOk)
    have hm6BaseOk' := hm6Base ▸ hm6BaseOk
    have hm6Base1Ok := (Ball48.ok_of_add hm6BaseOk').1
    have hm6Base2_Ok := (Ball48.ok_of_add hm6BaseOk').2
    have hm5HalfR2Ok' := hm5HalfR2 ▸ hm5HalfR2Ok
    have hm5_1Ok := (Ball48.ok_of_mul hm5HalfR2Ok').1
    have hsm6HalfNoR4Ok := (Ball48.ok_of_mul hm5HalfR2Ok').2
    have hsm4HalfNoR4Ok := (Ball48.ok_of_mul hm5_1Ok).2
    have hm4HalfNoR4Ok := Ball48.ok_of_sqrt hsm4HalfNoR4Ok
    have hm6HalfNoR4Ok := Ball48.ok_of_sqrt hsm6HalfNoR4Ok
    have hm6NoR4_1Ok := (Ball48.ok_of_min (hm6HalfNoR4 ▸ hm6HalfNoR4Ok)).1
    have cone : oneB.contains (1 : ℝ) := hone ▸ Ball48.ofInt_sound 1 (hone ▸ honeOk)
    have comc : omcB.contains (1 - c') := homc ▸ Ball48.sub_sound cone hc' (homc ▸ homcOk)
    have csc : scB.contains (Real.sqrt c') := hsc ▸ (Ball48.sqrt_sound hc' (hsc ▸ hscOk)).2
    have cs1c : s1cB.contains (Real.sqrt (1 - c')) := hs1c ▸ (Ball48.sqrt_sound comc (hs1c ▸ hs1cOk)).2
    have cc2 : c2B.contains (c' ^ 2) := by
      rw [hc2]; simpa [pow_two] using Ball48.sq_sound hc' (hc2 ▸ hc2Ok)
    have cc3 : c3B.contains (c' ^ 3) := by
      rw [hc3]; simpa [show c' ^ 2 * c' = c' ^ 3 by ring] using Ball48.mul_sound cc2 hc' (hc3 ▸ hc3Ok)
    have cc4 : c4B.contains (c' ^ 4) := by
      rw [hc4]; simpa [show c' ^ 2 * c' ^ 2 = c' ^ 4 by ring] using Ball48.sq_sound cc2 (hc4 ▸ hc4Ok)
    have cc5 : c5B.contains (c' ^ 5) := by
      rw [hc5]; simpa [show c' ^ 4 * c' = c' ^ 5 by ring] using Ball48.mul_sound cc4 hc' (hc5 ▸ hc5Ok)
    have cc6 : c6B.contains (c' ^ 6) := by
      rw [hc6]; simpa [show c' ^ 4 * c' ^ 2 = c' ^ 6 by ring] using Ball48.mul_sound cc4 cc2 (hc6 ▸ hc6Ok)
    have cc7 : c7B.contains (c' ^ 7) := by
      rw [hc7]; simpa [show c' ^ 4 * c' ^ 3 = c' ^ 7 by ring] using Ball48.mul_sound cc4 cc3 (hc7 ▸ hc7Ok)
    have comc2 : omc2B.contains ((1 - c') ^ 2) := by
      rw [homc2]; simpa [pow_two] using Ball48.sq_sound comc (homc2 ▸ homc2Ok)
    have comc3 : omc3B.contains ((1 - c') ^ 3) := by
      rw [homc3]; simpa [show (1 - c') ^ 2 * (1 - c') = (1 - c') ^ 3 by ring] using
        Ball48.mul_sound comc2 comc (homc3 ▸ homc3Ok)
    have comc4 : omc4B.contains ((1 - c') ^ 4) := by
      rw [homc4]; simpa [show (1 - c') ^ 2 * (1 - c') ^ 2 = (1 - c') ^ 4 by ring] using
        Ball48.sq_sound comc2 (homc4 ▸ homc4Ok)
    have comc5 : omc5B.contains ((1 - c') ^ 5) := by
      rw [homc5]; simpa [show (1 - c') ^ 4 * (1 - c') = (1 - c') ^ 5 by ring] using
        Ball48.mul_sound comc4 comc (homc5 ▸ homc5Ok)
    have comc6 : omc6B.contains ((1 - c') ^ 6) := by
      rw [homc6]; simpa [show (1 - c') ^ 4 * (1 - c') ^ 2 = (1 - c') ^ 6 by ring] using
        Ball48.mul_sound comc4 comc2 (homc6 ▸ homc6Ok)
    have comc7 : omc7B.contains ((1 - c') ^ 7) := by
      rw [homc7]; simpa [show (1 - c') ^ 4 * (1 - c') ^ 3 = (1 - c') ^ 7 by ring] using
        Ball48.mul_sound comc4 comc3 (homc7 ▸ homc7Ok)
    have cD : DB.contains (1280 * c' ^ 7 * (1 - c') ^ 7 * Real.sqrt c' * Real.sqrt (1 - c')) := hD ▸
      Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
        (Ball48.ofInt_sound 1280 (Ball48.ok_of_mul hD_3).1) cc7 hD_3)
        comc7 hD_2) csc hD_1) cs1c hDOk'
    have cDA2 : DA2B.contains (160 * c' ^ 6 * (1 - c') ^ 6 * ((1 - c') * Real.sqrt (1 - c') + c' * Real.sqrt c')) :=
      hDA2 ▸ Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
        (Ball48.ofInt_sound 160 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDA2Ok').1).1).1)
        cc6 (Ball48.ok_of_mul (Ball48.ok_of_mul hDA2Ok').1).1) comc6 (Ball48.ok_of_mul hDA2Ok').1)
        (Ball48.add_sound (Ball48.mul_sound comc cs1c (Ball48.ok_of_add hDA2SumOk).1)
          (Ball48.mul_sound hc' csc (Ball48.ok_of_add hDA2SumOk).2) hDA2SumOk) hDA2Ok'
    have cpsi : psiB.contains (psiAlg c') := hpsi ▸ psiAlgBall_sound (by linarith) (by linarith) hc' (hpsi ▸ hpsiOk)
    have cw1 : w1B.contains ((psiAlg c') ^ 2) := by
      rw [hw1]; simpa [pow_two] using Ball48.sq_sound cpsi (hw1 ▸ hw1Ok)
    have crem : remB.contains (zone2Rem c') := by
      rw [hrem]
      have h0 := Ball48.ofInt_sound 0 (Ball48.ok_of_max (hrem ▸ hremOk)).1
      have hsub := Ball48.sub_sound (Ball48.mul_sound hc' comc hcomcOk) cw1 hremSubOk
      have hS : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
      have hO : (0 : ℝ) ≤ (O48 : ℝ) := by norm_num [O48]
      have hsc1 : (0 : ℝ) ≤ (0 : ℝ) * (S48 : ℝ) + (O48 : ℝ) := by positivity
      have hsc2 : 0 ≤ (c' * (1 - c') - (psiAlg c') ^ 2) * (S48 : ℝ) + (O48 : ℝ) := by
        have hnn : 0 ≤ c' * (1 - c') - (psiAlg c') ^ 2 :=
          sub_nonneg.mpr (psiAlg_sq_le (by linarith) (by linarith))
        positivity
      exact smallRho_ballMax_sound h0 hsub (Or.inr hsc1) (Or.inr hsc2) (hrem ▸ hremOk)
    have cr : rB.contains ((1 : ℝ) / 16) := by
      rw [hr]; simpa using (Ball48.ofRat_sound 1 16 (hr ▸ hrOk)).2
    have cr2 : r2B.contains (((1 : ℝ) / 16) ^ 2) := by
      rw [hr2]; simpa [pow_two] using Ball48.sq_sound cr (hr2 ▸ hr2Ok)
    have cr4 : r4B.contains (((1 : ℝ) / 16) ^ 4) := by
      rw [hr4]; convert Ball48.sq_sound cr2 (hr4 ▸ hr4Ok) using 1; norm_num
    have cv1R2 : v1R2B.contains (zone2V1 (1 / 16) c' / (1 / 16) ^ 2) := by
      rw [hv1R2]
      have h := Ball48.add_sound cw1 (Ball48.mul_sound cr2 crem hr2remOk) hv1R2Ok'
      convert h using 1; unfold zone2V1; ring
    have cl2 : l2B.contains (Real.sqrt (Real.sqrt 3) * psiAlg c') := hl2 ▸ Ball48.mul_sound
      (Ball48.sqrt_sound (Ball48.sqrt_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_sqrt hsq3Ok)) hsq3Ok).2 hsqsq3Ok).2
      cpsi (hl2 ▸ hl2Ok)
    have csrem : (Ball48.sqrt remB).contains (Real.sqrt (zone2Rem c')) := (Ball48.sqrt_sound crem hsremOk).2
    have cr2L : r2LB.contains (3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) := hr2L ▸ Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_mul h3rOk).1) cr h3rOk) csrem (hr2L ▸ hr2LOk)
    have cw1Sq : w1SqB.contains (((psiAlg c') ^ 2) ^ 2) := by
      rw [hw1Sq]; simpa [pow_two] using Ball48.sq_sound cw1 (hw1Sq ▸ hw1SqOk)
    have cm4NoR4 : m4NoR4B.contains (zone2M4 (1 / 16) c' / (1 / 16) ^ 4) := by
      rw [hm4NoR4]
      have ht1 := Ball48.mul_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_mul hm4_1Ok).1) cw1Sq hm4_1Ok
      have hw1Cub := Ball48.mul_sound cw1Sq cw1 hw1CubOk
      have h6w3 := Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul h6w3Ok).1) hw1Cub h6w3Ok
      have hs6 := (Ball48.sqrt_sound (Ball48.mul_sound h6w3 crem h6w3remOk) hs6w3remOk).2
      have ht2 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 4 (Ball48.ok_of_mul (Ball48.ok_of_mul hm4_t2Ok).1).1) cr2
        (Ball48.ok_of_mul hm4_t2Ok).1) hs6 hm4_t2Ok
      have hl2Sq : (Ball48.sq l2B).contains ((Real.sqrt (Real.sqrt 3) * psiAlg c') ^ 2) := by
        simpa [pow_two] using Ball48.sq_sound cl2 hl2SqOk
      have hr2L2 : (Ball48.sq r2LB).contains ((3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) ^ 2) := by
        simpa [pow_two] using Ball48.sq_sound cr2L hr2L2Ok
      have ht3 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul (Ball48.ok_of_mul hm4_t3Ok).1).1) hl2Sq
        (Ball48.ok_of_mul hm4_t3Ok).1) hr2L2 hm4_t3Ok
      have hr2L3 : (Ball48.mul (Ball48.sq r2LB) r2LB).contains ((3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) ^ 3) := by
        simpa [show ∀ x : ℝ, x ^ 2 * x = x ^ 3 by intro; ring] using Ball48.mul_sound hr2L2 cr2L hr2L3Ok
      have ht4 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 4 (Ball48.ok_of_mul (Ball48.ok_of_mul hm4_t4Ok).1).1) cl2
        (Ball48.ok_of_mul hm4_t4Ok).1) hr2L3 hm4_t4Ok
      have ht5 : (Ball48.sq (Ball48.sq r2LB)).contains ((3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) ^ 4) := by
        simpa [show ∀ x : ℝ, x ^ 2 * x ^ 2 = x ^ 4 by intro; ring] using Ball48.sq_sound hr2L2 hr2L4Ok
      have hsum := Ball48.add_sound (Ball48.add_sound (Ball48.add_sound (Ball48.add_sound ht1 ht2 hm4_2Ok) ht3 hm4_3Ok) ht4 hm4_4Ok) ht5 hm4NoR4Ok'
      convert hsum using 1
      unfold zone2M4
      have hr_ne : (1 / 16 : ℝ) ^ 4 ≠ 0 := by norm_num
      field_simp [hr_ne]; ring
    have cm4R2 : m4R2B.contains (zone2M4 (1 / 16) c' / (1 / 16) ^ 2) := by
      rw [hm4R2]
      have h := Ball48.mul_sound cr2 cm4NoR4 (hm4R2 ▸ hm4R2Ok)
      convert h using 1; ring
    have cm3R2 : m3R2B.contains (zone2M3 (1 / 16) c' / (1 / 16) ^ 2) := by
      rw [hm3R2]
      have hprod := Ball48.mul_sound cv1R2 cm4NoR4 hv1m4Ok
      have h := Ball48.mul_sound (Ball48.sqrt_sound hprod hm3SqrtOk).2 cr (hm3R2 ▸ hm3R2Ok)
      convert h using 1
      unfold zone2M3
      have h1 : zone2V1 (1 / 16) c' * zone2M4 (1 / 16) c' =
          (1 / 16 : ℝ) ^ 6 * ((zone2V1 (1 / 16) c' / (1 / 16) ^ 2) * (zone2M4 (1 / 16) c' / (1 / 16) ^ 4)) := by
        ring
      rw [h1, Real.sqrt_mul (by norm_num), show (1 / 16 : ℝ) ^ 6 = ((1 / 16 : ℝ) ^ 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      ring
    have cm4Base : m4BaseB.contains
        (Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * ((psiAlg c') ^ 2) ^ 2)) + 3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) := by
      rw [hm4Base]
      have hc32 := (Ball48.ofRat_sound 3 2 (Ball48.ok_of_mul hm4Base1mOk).1).2
      have h1 := (Ball48.sqrt_sound (Ball48.sqrt_sound (Ball48.mul_sound hc32 cw1Sq hm4Base1mOk) hm4Base1sOk).2 hm4Base1Ok).2
      have h2 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_mul (Ball48.ok_of_mul hm4Base2_Ok).1).1) cr
        (Ball48.ok_of_mul hm4Base2_Ok).1) csrem hm4Base2_Ok
      exact Ball48.add_sound h1 h2 hm4BaseOk'
    have cm4Base4 : (Ball48.sq (Ball48.sq m4BaseB)).contains
        ((Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * ((psiAlg c') ^ 2) ^ 2)) + 3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) ^ 4) := by
      have h2 := Ball48.sq_sound cm4Base hm4Base2Ok
      simpa [show ∀ x : ℝ, (x * x) * (x * x) = x ^ 4 by intro; ring] using Ball48.sq_sound h2 hm4Base4Ok
    have hS : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
    have hO : (0 : ℝ) ≤ (O48 : ℝ) := by norm_num [O48]
    have hpsi_nn : 0 ≤ psiAlg c' := psiAlg_nonneg (by linarith) (by linarith)
    have hrem_nn : 0 ≤ zone2Rem c' := zone2Rem_nonneg c'
    have hm4NoR4_nn : 0 ≤ zone2M4 (1 / 16) c' / (1 / 16) ^ 4 :=
      div_nonneg (zone2M4_nonneg (by norm_num) (by linarith) (by linarith)) (by norm_num)
    have cm4HalfNoR4 : m4HalfNoR4B.contains (zone2m4Half (1 / 16) c' / (1 / 16) ^ 4) := by
      rw [hm4HalfNoR4]
      have hm := smallRho_ballMin_sound cm4Base4 cm4NoR4
        (Or.inr (by positivity)) (Or.inr (add_nonneg (mul_nonneg hm4NoR4_nn hS.le) hO)) (hm4HalfNoR4 ▸ hm4HalfNoR4Ok)
      have heq : zone2m4Half (1 / 16) c' / (1 / 16) ^ 4 =
          min ((Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * ((psiAlg c') ^ 2) ^ 2)) +
              3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) ^ 4)
            (zone2M4 (1 / 16) c' / (1 / 16) ^ 4) := by
        unfold zone2m4Half
        rw [← min_div_div_right (by norm_num), mul_div_cancel_left₀ _ (by norm_num)]
      rwa [heq]
    have cm4HalfR2 : m4HalfR2B.contains (zone2m4Half (1 / 16) c' / (1 / 16) ^ 2) := by
      rw [hm4HalfR2]
      have h1 := Ball48.mul_sound cr2 cm4Base4 hm4Base4r2Ok
      have hm4R2_nn : 0 ≤ zone2M4 (1 / 16) c' / (1 / 16) ^ 2 :=
        div_nonneg (zone2M4_nonneg (by norm_num) (by linarith) (by linarith)) (by norm_num)
      have hm := smallRho_ballMin_sound h1 cm4R2
        (Or.inr (by positivity)) (Or.inr (add_nonneg (mul_nonneg hm4R2_nn hS.le) hO)) (hm4HalfR2 ▸ hm4HalfR2Ok)
      have heq : zone2m4Half (1 / 16) c' / (1 / 16) ^ 2 =
          min ((1 / 16 : ℝ) ^ 2 * (Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * ((psiAlg c') ^ 2) ^ 2)) +
              3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) ^ 4)
            (zone2M4 (1 / 16) c' / (1 / 16) ^ 2) := by
        unfold zone2m4Half
        dsimp only
        rw [← min_div_div_right (by norm_num)]
        exact congr_arg₂ min (by ring) rfl
      rw [heq]
      convert hm using 2
    have cm3HalfR2 : m3HalfR2B.contains (zone2m3Half (1 / 16) c' / (1 / 16) ^ 2) := by
      rw [hm3HalfR2]
      have hc9532 := (Ball48.ofRat_sound 9532 10000 (Ball48.ok_of_mul hm3Base1Ok).1).2
      have hb := hm3Base ▸ Ball48.add_sound (Ball48.mul_sound hc9532 cpsi hm3Base1Ok)
        (Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_mul (Ball48.ok_of_mul hm3Base2_Ok).1).1) cr
          (Ball48.ok_of_mul hm3Base2_Ok).1) csrem hm3Base2_Ok) hm3BaseOk'
      have hb2 := Ball48.sq_sound hb hm3Base2Ok
      have hb3 := Ball48.mul_sound hb2 hb hm3Base3Ok
      have h1 := Ball48.mul_sound cr hb3 hm3Base3rOk
      have hm3_nn : 0 ≤ zone2M3 (1 / 16) c' / (1 / 16) ^ 2 :=
        div_nonneg (Real.sqrt_nonneg _) (by norm_num)
      have hm := smallRho_ballMin_sound h1 cm3R2
        (Or.inr (by positivity)) (Or.inr (add_nonneg (mul_nonneg hm3_nn hS.le) hO)) (hm3HalfR2 ▸ hm3HalfR2Ok)
      have heq : zone2m3Half (1 / 16) c' / (1 / 16) ^ 2 =
          min ((1 / 16 : ℝ) * (((9532 / 10000 : ℝ) * psiAlg c' + 2 * (1 / 16) * Real.sqrt (zone2Rem c')) ^ 2 *
              ((9532 / 10000 : ℝ) * psiAlg c' + 2 * (1 / 16) * Real.sqrt (zone2Rem c'))))
            (zone2M3 (1 / 16) c' / (1 / 16) ^ 2) := by
        unfold zone2m3Half
        dsimp only
        rw [← min_div_div_right (by norm_num)]
        exact congr_arg₂ min (by ring) rfl
      rw [heq]
      convert hm using 2
      push_cast; ring
    have cm6BaseSq : m6BaseSqB.contains
        (((7 / 5 : ℝ) * psiAlg c' + 5 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) ^ 2) := by
      rw [hm6BaseSq]
      have hc75 := (Ball48.ofRat_sound 7 5 (Ball48.ok_of_mul hm6Base1Ok).1).2
      have hb := hm6Base ▸ Ball48.add_sound (Ball48.mul_sound hc75 cpsi hm6Base1Ok)
        (Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 5 (Ball48.ok_of_mul (Ball48.ok_of_mul hm6Base2_Ok).1).1) cr
          (Ball48.ok_of_mul hm6Base2_Ok).1) csrem hm6Base2_Ok) hm6BaseOk'
      simpa [pow_two] using Ball48.sq_sound hb (hm6BaseSq ▸ hm6BaseSqOk)
    have cm6Base6 : (Ball48.mul (Ball48.sq m6BaseSqB) m6BaseSqB).contains
        (((7 / 5 : ℝ) * psiAlg c' + 5 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) ^ 6) := by
      have hb4 := Ball48.sq_sound cm6BaseSq hm6Base4Ok
      simpa [show ∀ x : ℝ, ((x ^ 2) * (x ^ 2)) * (x ^ 2) = x ^ 6 by intro; ring] using
        Ball48.mul_sound hb4 cm6BaseSq hm6Base6Ok
    have cm6HalfNoR4 : m6HalfNoR4B.contains (zone2m6Half (1 / 16) c' / (1 / 16) ^ 4) := by
      rw [hm6HalfNoR4]
      have h1 := Ball48.mul_sound cr2 cm6Base6 hm6NoR4_1Ok
      have h2 := Ball48.mul_sound cc2 cm4HalfNoR4 (Ball48.ok_of_min (hm6HalfNoR4 ▸ hm6HalfNoR4Ok)).2
      have h1_nn : 0 ≤ (1 / 16 : ℝ) ^ 2 * ((7 / 5 : ℝ) * psiAlg c' + 5 * (1 / 16) * Real.sqrt (zone2Rem c')) ^ 6 := by
        positivity
      have h2_nn : 0 ≤ c' ^ 2 * (zone2m4Half (1 / 16) c' / (1 / 16) ^ 4) :=
        mul_nonneg (sq_nonneg c') (div_nonneg (zone2m4Half_nonneg (by norm_num) (by linarith) (by linarith)) (by norm_num))
      have hm := smallRho_ballMin_sound h1 h2
        (Or.inr (add_nonneg (mul_nonneg h1_nn hS.le) hO)) (Or.inr (add_nonneg (mul_nonneg h2_nn hS.le) hO)) (hm6HalfNoR4 ▸ hm6HalfNoR4Ok)
      have heq : zone2m6Half (1 / 16) c' / (1 / 16) ^ 4 =
          min ((1 / 16 : ℝ) ^ 2 * ((7 / 5 : ℝ) * psiAlg c' + 5 * (1 / 16) * Real.sqrt (zone2Rem c')) ^ 6)
            (c' ^ 2 * (zone2m4Half (1 / 16) c' / (1 / 16) ^ 4)) := by
        unfold zone2m6Half
        dsimp only
        rw [← min_div_div_right (by norm_num)]
        exact congr_arg₂ min (by ring) (by ring)
      rw [heq]
      convert hm using 2
    have cm6HalfR2 : m6HalfR2B.contains (zone2m6Half (1 / 16) c' / (1 / 16) ^ 2) := by
      rw [hm6HalfR2]
      have h1 := Ball48.mul_sound cr4 cm6Base6 hm6Base6r4Ok
      have h2 := Ball48.mul_sound cc2 cm4HalfR2 (Ball48.ok_of_min (hm6HalfR2 ▸ hm6HalfR2Ok)).2
      have h1_nn : 0 ≤ (1 / 16 : ℝ) ^ 4 * ((7 / 5 : ℝ) * psiAlg c' + 5 * (1 / 16) * Real.sqrt (zone2Rem c')) ^ 6 := by
        positivity
      have h2_nn : 0 ≤ c' ^ 2 * (zone2m4Half (1 / 16) c' / (1 / 16) ^ 2) :=
        mul_nonneg (sq_nonneg c') (div_nonneg (zone2m4Half_nonneg (by norm_num) (by linarith) (by linarith)) (by norm_num))
      have hm := smallRho_ballMin_sound h1 h2
        (Or.inr (add_nonneg (mul_nonneg h1_nn hS.le) hO)) (Or.inr (add_nonneg (mul_nonneg h2_nn hS.le) hO)) (hm6HalfR2 ▸ hm6HalfR2Ok)
      have heq : zone2m6Half (1 / 16) c' / (1 / 16) ^ 2 =
          min ((1 / 16 : ℝ) ^ 4 * ((7 / 5 : ℝ) * psiAlg c' + 5 * (1 / 16) * Real.sqrt (zone2Rem c')) ^ 6)
            (c' ^ 2 * (zone2m4Half (1 / 16) c' / (1 / 16) ^ 2)) := by
        unfold zone2m6Half
        dsimp only
        rw [← min_div_div_right (by norm_num)]
        exact congr_arg₂ min (by ring) (by ring)
      rw [heq]
      convert hm using 2
    have cm5HalfR2 : m5HalfR2B.contains (zone2m5Half (1 / 16) c' / (1 / 16) ^ 2) := by
      rw [hm5HalfR2]
      have hs4 := (Ball48.sqrt_sound cm4HalfNoR4 hsm4HalfNoR4Ok).2
      have hs6 := (Ball48.sqrt_sound cm6HalfNoR4 hsm6HalfNoR4Ok).2
      have h := Ball48.mul_sound (Ball48.mul_sound cr2 hs4 hm5_1Ok) hs6 hm5HalfR2Ok'
      convert h using 1
      unfold zone2m5Half
      have h4nn : 0 ≤ zone2m4Half (1 / 16) c' / (1 / 16) ^ 4 :=
        div_nonneg (zone2m4Half_nonneg (by norm_num) (by linarith) (by linarith)) (by norm_num)
      have heq : zone2m4Half (1 / 16) c' * zone2m6Half (1 / 16) c' =
          ((1 / 16 : ℝ) ^ 4) ^ 2 * ((zone2m4Half (1 / 16) c' / (1 / 16) ^ 4) * (zone2m6Half (1 / 16) c' / (1 / 16) ^ 4)) := by
        ring
      rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_mul h4nn]
      ring
    have cm8NegR2 : m8NegR2B.contains (zone2m8Neg (1 / 16) c' / (1 / 16) ^ 2) := by
      rw [hm8NegR2]
      have h := Ball48.mul_sound cc2 cm6HalfR2 (hm8NegR2 ▸ hm8NegR2Ok)
      convert h using 1; unfold zone2m8Neg; ring
    have cm8PosR2 : m8PosR2B.contains (zone2m8Pos (1 / 16) c' / (1 / 16) ^ 2) := by
      rw [hm8PosR2]
      have h := Ball48.mul_sound comc2 cm6HalfR2 (hm8PosR2 ▸ hm8PosR2Ok)
      convert h using 1; unfold zone2m8Pos; ring
    have cDt3 : Dt3B.contains (80 * c' ^ 5 * (1 - c') ^ 5 *
        (((1 - c') ^ 2 * Real.sqrt (1 - c') - c' ^ 2 * Real.sqrt c') * (zone2m3Half (1 / 16) c' / (1 / 16) ^ 2) +
          c' ^ 2 * Real.sqrt c' * (zone2M3 (1 / 16) c' / (1 / 16) ^ 2))) := by
      rw [hDt3]
      have hpre := Ball48.mul_sound (Ball48.mul_sound
        (Ball48.ofInt_sound 80 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDt3Ok').1).1).1)
        cc5 (Ball48.ok_of_mul (Ball48.ok_of_mul hDt3Ok').1).1)
        comc5 (Ball48.ok_of_mul hDt3Ok').1
      have h_a1 := Ball48.mul_sound comc2 cs1c (Ball48.ok_of_sub (Ball48.ok_of_mul (Ball48.ok_of_add hDt3SumOk).1).1).1
      have h_a2 := Ball48.mul_sound cc2 csc (Ball48.ok_of_sub (Ball48.ok_of_mul (Ball48.ok_of_add hDt3SumOk).1).1).2
      have h_a := Ball48.mul_sound (Ball48.sub_sound h_a1 h_a2 (Ball48.ok_of_mul (Ball48.ok_of_add hDt3SumOk).1).1)
        cm3HalfR2 (Ball48.ok_of_add hDt3SumOk).1
      have h_b := Ball48.mul_sound (Ball48.mul_sound cc2 csc (Ball48.ok_of_mul (Ball48.ok_of_add hDt3SumOk).2).1)
        cm3R2 (Ball48.ok_of_add hDt3SumOk).2
      exact Ball48.mul_sound hpre (Ball48.add_sound h_a h_b hDt3SumOk) hDt3Ok'
    have cDt4 : Dt4B.contains (50 * c' ^ 4 * (1 - c') ^ 4 *
        (((1 - c') ^ 3 * Real.sqrt (1 - c') - c' ^ 3 * Real.sqrt c') * (zone2m4Half (1 / 16) c' / (1 / 16) ^ 2) +
          c' ^ 3 * Real.sqrt c' * (zone2M4 (1 / 16) c' / (1 / 16) ^ 2))) := by
      rw [hDt4]
      have hpre := Ball48.mul_sound (Ball48.mul_sound
        (Ball48.ofInt_sound 50 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDt4Ok').1).1).1)
        cc4 (Ball48.ok_of_mul (Ball48.ok_of_mul hDt4Ok').1).1)
        comc4 (Ball48.ok_of_mul hDt4Ok').1
      have h_a1 := Ball48.mul_sound comc3 cs1c (Ball48.ok_of_sub (Ball48.ok_of_mul (Ball48.ok_of_add hDt4SumOk).1).1).1
      have h_a2 := Ball48.mul_sound cc3 csc (Ball48.ok_of_sub (Ball48.ok_of_mul (Ball48.ok_of_add hDt4SumOk).1).1).2
      have h_a := Ball48.mul_sound (Ball48.sub_sound h_a1 h_a2 (Ball48.ok_of_mul (Ball48.ok_of_add hDt4SumOk).1).1)
        cm4HalfR2 (Ball48.ok_of_add hDt4SumOk).1
      have h_b := Ball48.mul_sound (Ball48.mul_sound cc3 csc (Ball48.ok_of_mul (Ball48.ok_of_add hDt4SumOk).2).1)
        cm4R2 (Ball48.ok_of_add hDt4SumOk).2
      exact Ball48.mul_sound hpre (Ball48.add_sound h_a h_b hDt4SumOk) hDt4Ok'
    have cDt5 : Dt5B.contains (35 * c' ^ 3 * (1 - c') ^ 3 *
        ((1 - c') ^ 4 * Real.sqrt (1 - c') + c' ^ 4 * Real.sqrt c') * (zone2m5Half (1 / 16) c' / (1 / 16) ^ 2)) := by
      rw [hDt5]
      have h1 := Ball48.ok_of_mul hDt5Ok'
      have h2 := Ball48.ok_of_mul h1.1
      have h3 := Ball48.ok_of_mul h2.1
      have h4 := Ball48.ok_of_mul h3.1
      have hpre := Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
        (Ball48.ofInt_sound 35 h4.1) cc3 h3.1) comc3 h2.1)
        (Ball48.add_sound (Ball48.mul_sound comc4 cs1c (Ball48.ok_of_add h2.2).1)
          (Ball48.mul_sound cc4 csc (Ball48.ok_of_add h2.2).2) h2.2) h1.1
      exact Ball48.mul_sound hpre cm5HalfR2 hDt5Ok'
    have cDt6 : Dt6B.contains (32 * c' ^ 2 * (1 - c') ^ 2 *
        ((1 - c') ^ 5 * Real.sqrt (1 - c') + c' ^ 5 * Real.sqrt c') * (zone2m6Half (1 / 16) c' / (1 / 16) ^ 2)) := by
      rw [hDt6]
      have h1 := Ball48.ok_of_mul hDt6Ok'
      have h2 := Ball48.ok_of_mul h1.1
      have h3 := Ball48.ok_of_mul h2.1
      have h4 := Ball48.ok_of_mul h3.1
      have hpre := Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
        (Ball48.ofInt_sound 32 h4.1) cc2 h3.1) comc2 h2.1)
        (Ball48.add_sound (Ball48.mul_sound comc5 cs1c (Ball48.ok_of_add h2.2).1)
          (Ball48.mul_sound cc5 csc (Ball48.ok_of_add h2.2).2) h2.2) h1.1
      exact Ball48.mul_sound hpre cm6HalfR2 hDt6Ok'
    have cDt8 : Dt8B.contains (283 * ((1 - c') ^ 7 * Real.sqrt (1 - c') * (zone2m8Neg (1 / 16) c' / (1 / 16) ^ 2) +
        c' ^ 7 * Real.sqrt c' * (zone2m8Pos (1 / 16) c' / (1 / 16) ^ 2))) := by
      rw [hDt8]
      have hpre := Ball48.ofInt_sound 283 (Ball48.ok_of_mul hDt8Ok').1
      have ha := Ball48.mul_sound (Ball48.mul_sound comc7 cs1c (Ball48.ok_of_mul (Ball48.ok_of_add hDt8SumOk).1).1)
        cm8NegR2 (Ball48.ok_of_add hDt8SumOk).1
      have hb := Ball48.mul_sound (Ball48.mul_sound cc7 csc (Ball48.ok_of_mul (Ball48.ok_of_add hDt8SumOk).2).1)
        cm8PosR2 (Ball48.ok_of_add hDt8SumOk).2
      exact Ball48.mul_sound hpre (Ball48.add_sound ha hb hDt8SumOk) hDt8Ok'
    have clhs := hlhs ▸ Ball48.add_sound (Ball48.add_sound (Ball48.add_sound (Ball48.add_sound
      (Ball48.add_sound (Ball48.mul_sound cDA2 cv1R2 hlhs1Ok) cDt3 hlhs2Ok)
      cDt4 hlhs3Ok) cDt5 hlhs4Ok) cDt6 hlhs5Ok) cDt8 hlhsOk'
    have crhs := hrhs ▸ Ball48.mul_sound (Ball48.mul_sound
      (Ball48.ofRat_sound 1 8 (Ball48.ok_of_mul hrhs1Ok).1).2
      (Ball48.sqrt_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_sqrt hsq2Ok)) hsq2Ok).2
      hrhs1Ok) cD hrhsOk'
    have cdiff := Ball48.sub_sound crhs clhs hsubOk
    have hgt := Ball48.isPos_sound hpred cdiff
    dsimp only
    exact sub_pos.mp hgt

private lemma zone2_moments_mono {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    zone2V1 ρ c / ρ ^ 2 ≤ zone2V1 (1 / 16) c / (1 / 16) ^ 2 ∧
    zone2M4 ρ c / ρ ^ 2 ≤ zone2M4 (1 / 16) c / (1 / 16) ^ 2 ∧
    zone2M3 ρ c / ρ ^ 2 ≤ zone2M3 (1 / 16) c / (1 / 16) ^ 2 ∧
    zone2m4Half ρ c / ρ ^ 2 ≤ zone2m4Half (1 / 16) c / (1 / 16) ^ 2 ∧
    zone2m3Half ρ c / ρ ^ 2 ≤ zone2m3Half (1 / 16) c / (1 / 16) ^ 2 ∧
    zone2m6Half ρ c / ρ ^ 2 ≤ zone2m6Half (1 / 16) c / (1 / 16) ^ 2 ∧
    zone2m5Half ρ c / ρ ^ 2 ≤ zone2m5Half (1 / 16) c / (1 / 16) ^ 2 ∧
    zone2m8Neg ρ c / ρ ^ 2 ≤ zone2m8Neg (1 / 16) c / (1 / 16) ^ 2 ∧
    zone2m8Pos ρ c / ρ ^ 2 ≤ zone2m8Pos (1 / 16) c / (1 / 16) ^ 2 := by
  have hr_pos : (0 : ℝ) < 1 / 16 := by norm_num
  have hr2_le : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := sq_le_sq' (by linarith) hρ1
  have hpsi := psiAlg_nonneg hc0 hc1
  have hrem := zone2Rem_nonneg c
  have hsrem : 0 ≤ Real.sqrt (zone2Rem c) := Real.sqrt_nonneg _
  have hv1 : zone2V1 ρ c / ρ ^ 2 ≤ zone2V1 (1 / 16) c / (1 / 16) ^ 2 := by
    unfold zone2V1
    rw [mul_div_cancel_left₀ _ (sq_pos_of_pos hρ0).ne', mul_div_cancel_left₀ _ (by norm_num)]
    nlinarith
  have hm4 : zone2M4 ρ c / ρ ^ 2 ≤ zone2M4 (1 / 16) c / (1 / 16) ^ 2 := by
    unfold zone2M4
    set w1 := (psiAlg c) ^ 2
    set l2 := Real.sqrt (Real.sqrt 3) * psiAlg c
    have hl2_nn : 0 ≤ l2 := by positivity
    have h4_eq : ∀ r : ℝ, 0 < r →
        r ^ 4 * (3 * w1 ^ 2 + 4 * r ^ 2 * Real.sqrt (6 * w1 ^ 3 * zone2Rem c) +
          6 * l2 ^ 2 * (3 * r * Real.sqrt (zone2Rem c)) ^ 2 +
          4 * l2 * (3 * r * Real.sqrt (zone2Rem c)) ^ 3 +
          (3 * r * Real.sqrt (zone2Rem c)) ^ 4) / r ^ 2 =
        r ^ 2 * (3 * w1 ^ 2 + 4 * r ^ 2 * Real.sqrt (6 * w1 ^ 3 * zone2Rem c) +
          6 * l2 ^ 2 * (3 * r * Real.sqrt (zone2Rem c)) ^ 2 +
          4 * l2 * (3 * r * Real.sqrt (zone2Rem c)) ^ 3 +
          (3 * r * Real.sqrt (zone2Rem c)) ^ 4) := by
      intro r hr; field_simp [hr.ne']
    rw [h4_eq ρ hρ0, h4_eq (1 / 16) hr_pos]
    have h_inner_nn : 0 ≤ 3 * w1 ^ 2 + 4 * ρ ^ 2 * Real.sqrt (6 * w1 ^ 3 * zone2Rem c) +
        6 * l2 ^ 2 * (3 * ρ * Real.sqrt (zone2Rem c)) ^ 2 +
        4 * l2 * (3 * ρ * Real.sqrt (zone2Rem c)) ^ 3 +
        (3 * ρ * Real.sqrt (zone2Rem c)) ^ 4 := by positivity
    have h_inner_le : 3 * w1 ^ 2 + 4 * ρ ^ 2 * Real.sqrt (6 * w1 ^ 3 * zone2Rem c) +
        6 * l2 ^ 2 * (3 * ρ * Real.sqrt (zone2Rem c)) ^ 2 +
        4 * l2 * (3 * ρ * Real.sqrt (zone2Rem c)) ^ 3 +
        (3 * ρ * Real.sqrt (zone2Rem c)) ^ 4 ≤
        3 * w1 ^ 2 + 4 * (1 / 16 : ℝ) ^ 2 * Real.sqrt (6 * w1 ^ 3 * zone2Rem c) +
        6 * l2 ^ 2 * (3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c)) ^ 2 +
        4 * l2 * (3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c)) ^ 3 +
        (3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c)) ^ 4 := by
      have hrL_le : 3 * ρ * Real.sqrt (zone2Rem c) ≤ 3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c) := by
        nlinarith
      have hrL2_le : (3 * ρ * Real.sqrt (zone2Rem c)) ^ 2 ≤ (3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrL_le 2
      have hrL3_le : (3 * ρ * Real.sqrt (zone2Rem c)) ^ 3 ≤ (3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hrL_le 3
      have hrL4_le : (3 * ρ * Real.sqrt (zone2Rem c)) ^ 4 ≤ (3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hrL_le 4
      have h1 : 4 * ρ ^ 2 * Real.sqrt (6 * w1 ^ 3 * zone2Rem c) ≤
          4 * (1 / 16 : ℝ) ^ 2 * Real.sqrt (6 * w1 ^ 3 * zone2Rem c) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have h2 : 6 * l2 ^ 2 * (3 * ρ * Real.sqrt (zone2Rem c)) ^ 2 ≤
          6 * l2 ^ 2 * (3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c)) ^ 2 :=
        mul_le_mul_of_nonneg_left hrL2_le (by positivity)
      have h3 : 4 * l2 * (3 * ρ * Real.sqrt (zone2Rem c)) ^ 3 ≤
          4 * l2 * (3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c)) ^ 3 :=
        mul_le_mul_of_nonneg_left hrL3_le (by positivity)
      linarith
    exact mul_le_mul hr2_le h_inner_le h_inner_nn (by positivity)
  have hm3 : zone2M3 ρ c / ρ ^ 2 ≤ zone2M3 (1 / 16) c / (1 / 16) ^ 2 := by
    unfold zone2M3
    have hdiv : ∀ r : ℝ, 0 < r →
        Real.sqrt (zone2V1 r c * zone2M4 r c) / r ^ 2 =
        Real.sqrt ((zone2V1 r c / r ^ 2) * (zone2M4 r c / r ^ 2)) := by
      intro r hr
      have h1 : (zone2V1 r c / r ^ 2) * (zone2M4 r c / r ^ 2) =
          (zone2V1 r c * zone2M4 r c) / (r ^ 2) ^ 2 := by ring
      rw [h1, Real.sqrt_div (mul_nonneg (zone2V1_nonneg r c) (zone2M4_nonneg hr.le hc0 hc1)),
        Real.sqrt_sq (sq_nonneg r)]
    rw [hdiv ρ hρ0, hdiv (1 / 16) hr_pos]
    exact Real.sqrt_le_sqrt (mul_le_mul hv1 hm4
      (div_nonneg (zone2M4_nonneg hρ0.le hc0 hc1) (sq_nonneg ρ))
      (div_nonneg (zone2V1_nonneg (1 / 16) c) (by norm_num)))
  have hm4h : zone2m4Half ρ c / ρ ^ 2 ≤ zone2m4Half (1 / 16) c / (1 / 16) ^ 2 := by
    unfold zone2m4Half
    rw [← min_div_div_right (sq_pos_of_pos hρ0).le, ← min_div_div_right (by norm_num)]
    apply min_le_min _ hm4
    have h4_eq : ∀ r : ℝ, 0 < r →
        r ^ 4 * (Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * ((psiAlg c) ^ 2) ^ 2)) + 3 * r * Real.sqrt (zone2Rem c)) ^ 4 / r ^ 2 =
        r ^ 2 * (Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * ((psiAlg c) ^ 2) ^ 2)) + 3 * r * Real.sqrt (zone2Rem c)) ^ 4 := by
      intro r hr; field_simp [hr.ne']
    rw [h4_eq ρ hρ0, h4_eq (1 / 16) hr_pos]
    have hb_le : Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * ((psiAlg c) ^ 2) ^ 2)) + 3 * ρ * Real.sqrt (zone2Rem c) ≤
        Real.sqrt (Real.sqrt ((3 / 2 : ℝ) * ((psiAlg c) ^ 2) ^ 2)) + 3 * (1 / 16) * Real.sqrt (zone2Rem c) := by
      nlinarith
    exact mul_le_mul hr2_le (pow_le_pow_left₀ (by positivity) hb_le 4) (by positivity) (by positivity)
  have hm3h : zone2m3Half ρ c / ρ ^ 2 ≤ zone2m3Half (1 / 16) c / (1 / 16) ^ 2 := by
    unfold zone2m3Half
    rw [← min_div_div_right (sq_pos_of_pos hρ0).le, ← min_div_div_right (by norm_num)]
    apply min_le_min _ hm3
    have h3_eq : ∀ r : ℝ, 0 < r →
        r ^ 3 * ((9532 / 10000 : ℝ) * psiAlg c + 2 * r * Real.sqrt (zone2Rem c)) ^ 3 / r ^ 2 =
        r * ((9532 / 10000 : ℝ) * psiAlg c + 2 * r * Real.sqrt (zone2Rem c)) ^ 3 := by
      intro r hr; field_simp [hr.ne']
    rw [h3_eq ρ hρ0, h3_eq (1 / 16) hr_pos]
    have hb_le : (9532 / 10000 : ℝ) * psiAlg c + 2 * ρ * Real.sqrt (zone2Rem c) ≤
        (9532 / 10000 : ℝ) * psiAlg c + 2 * (1 / 16) * Real.sqrt (zone2Rem c) := by
      nlinarith
    exact mul_le_mul hρ1 (pow_le_pow_left₀ (by positivity) hb_le 3) (by positivity) (by norm_num)
  have hm6h : zone2m6Half ρ c / ρ ^ 2 ≤ zone2m6Half (1 / 16) c / (1 / 16) ^ 2 := by
    unfold zone2m6Half
    rw [← min_div_div_right (sq_pos_of_pos hρ0).le, ← min_div_div_right (by norm_num)]
    apply min_le_min
    · have h6_eq : ∀ r : ℝ, 0 < r →
          r ^ 6 * ((7 / 5 : ℝ) * psiAlg c + 5 * r * Real.sqrt (zone2Rem c)) ^ 6 / r ^ 2 =
          r ^ 4 * ((7 / 5 : ℝ) * psiAlg c + 5 * r * Real.sqrt (zone2Rem c)) ^ 6 := by
        intro r hr; field_simp [hr.ne']
      rw [h6_eq ρ hρ0, h6_eq (1 / 16) hr_pos]
      have hr4_le : ρ ^ 4 ≤ (1 / 16 : ℝ) ^ 4 := pow_le_pow_left₀ hρ0.le hρ1 4
      have hb_le : (7 / 5 : ℝ) * psiAlg c + 5 * ρ * Real.sqrt (zone2Rem c) ≤
          (7 / 5 : ℝ) * psiAlg c + 5 * (1 / 16) * Real.sqrt (zone2Rem c) := by
        nlinarith
      exact mul_le_mul hr4_le (pow_le_pow_left₀ (by positivity) hb_le 6) (by positivity) (by norm_num)
    · rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hm4h (sq_nonneg c)
  have hm5h : zone2m5Half ρ c / ρ ^ 2 ≤ zone2m5Half (1 / 16) c / (1 / 16) ^ 2 := by
    unfold zone2m5Half
    have hdiv : ∀ r : ℝ, 0 < r →
        Real.sqrt (zone2m4Half r c * zone2m6Half r c) / r ^ 2 =
        Real.sqrt ((zone2m4Half r c / r ^ 2) * (zone2m6Half r c / r ^ 2)) := by
      intro r hr
      have h1 : (zone2m4Half r c / r ^ 2) * (zone2m6Half r c / r ^ 2) =
          (zone2m4Half r c * zone2m6Half r c) / (r ^ 2) ^ 2 := by ring
      rw [h1, Real.sqrt_div (mul_nonneg (zone2m4Half_nonneg hr.le hc0 hc1) (zone2m6Half_nonneg hr.le hc0 hc1)),
        Real.sqrt_sq (sq_nonneg r)]
    rw [hdiv ρ hρ0, hdiv (1 / 16) hr_pos]
    exact Real.sqrt_le_sqrt (mul_le_mul hm4h hm6h
      (div_nonneg (zone2m6Half_nonneg hρ0.le hc0 hc1) (sq_nonneg ρ))
      (div_nonneg (zone2m4Half_nonneg (by norm_num) hc0 hc1) (by norm_num)))
  have hm8n : zone2m8Neg ρ c / ρ ^ 2 ≤ zone2m8Neg (1 / 16) c / (1 / 16) ^ 2 := by
    unfold zone2m8Neg
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hm6h (sq_nonneg c)
  have hm8p : zone2m8Pos ρ c / ρ ^ 2 ≤ zone2m8Pos (1 / 16) c / (1 / 16) ^ 2 := by
    unfold zone2m8Pos
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hm6h (sq_nonneg (1 - c))
  exact ⟨hv1, hm4, hm3, hm4h, hm3h, hm6h, hm5h, hm8n, hm8p⟩

theorem zone2a_scalar_closure {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hc0 : 533 / 10000 ≤ c) (hc1 : c ≤ 35 / 100) :
    let t3 := (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) * zone2m3Half ρ c +
      (1 / 16 : ℝ) * (1 - c) ^ (-(5 : ℝ) / 2) * zone2M3 ρ c
    let t4 := (5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) - (1 - c) ^ (-(7 : ℝ) / 2)) * zone2m4Half ρ c +
      (5 / 128 : ℝ) * (1 - c) ^ (-(7 : ℝ) / 2) * zone2M4 ρ c
    let t5 := (7 / 256 : ℝ) * (c ^ (-(9 : ℝ) / 2) + (1 - c) ^ (-(9 : ℝ) / 2)) * zone2m5Half ρ c
    let t6 := (1 / 40 : ℝ) * (c ^ (-(11 : ℝ) / 2) + (1 - c) ^ (-(11 : ℝ) / 2)) * zone2m6Half ρ c
    let t8 := (283 / 1280 : ℝ) * (c ^ (-(15 : ℝ) / 2) * zone2m8Neg ρ c + (1 - c) ^ (-(15 : ℝ) / 2) * zone2m8Pos ρ c)
    zone2A2 c * zone2V1 ρ c + t3 + t4 + t5 + t6 + t8 <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  have hc_pos : 0 < c := by linarith
  have homc_pos : 0 < 1 - c := by linarith
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hs1c_pos : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr homc_pos
  have hD_pos : 0 < 1280 * c ^ 7 * (1 - c) ^ 7 * Real.sqrt c * Real.sqrt (1 - c) := by positivity
  have hrpow_id : ∀ {x : ℝ}, 0 < x → ∀ k : ℕ,
      x ^ (-((2 * (k : ℝ) + 1) / 2)) = 1 / (x ^ k * Real.sqrt x) := by
    intro x hx k
    rw [Real.rpow_neg hx.le, one_div]
    congr 1
    rw [show (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by ring,
      Real.rpow_add hx, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hr2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hmono := zone2_moments_mono hρ0 hρ1 hc_pos.le (by linarith)
  have hcert := zone2a_closure_cert_ineq hc0 hc1
  dsimp only at hcert
  have hc_le_omc : c ≤ 1 - c := by linarith
  have hc32_ge : (1 - c) ^ (-(3 : ℝ) / 2) ≤ c ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc_le_omc (by norm_num)
  have hc52_ge : (1 - c) ^ (-(5 : ℝ) / 2) ≤ c ^ (-(5 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc_le_omc (by norm_num)
  have hc72_ge : (1 - c) ^ (-(7 : ℝ) / 2) ≤ c ^ (-(7 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc_le_omc (by norm_num)
  have hA2_nn : 0 ≤ zone2A2 c := by unfold zone2A2; positivity
  -- Divide LHS by ρ^2 and apply monotonicity to ρ = 1/16
  have hlhs_mono :
      (zone2A2 c * zone2V1 ρ c +
        ((1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) * zone2m3Half ρ c +
          (1 / 16 : ℝ) * (1 - c) ^ (-(5 : ℝ) / 2) * zone2M3 ρ c) +
        ((5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) - (1 - c) ^ (-(7 : ℝ) / 2)) * zone2m4Half ρ c +
          (5 / 128 : ℝ) * (1 - c) ^ (-(7 : ℝ) / 2) * zone2M4 ρ c) +
        (7 / 256 : ℝ) * (c ^ (-(9 : ℝ) / 2) + (1 - c) ^ (-(9 : ℝ) / 2)) * zone2m5Half ρ c +
        (1 / 40 : ℝ) * (c ^ (-(11 : ℝ) / 2) + (1 - c) ^ (-(11 : ℝ) / 2)) * zone2m6Half ρ c +
        (283 / 1280 : ℝ) * (c ^ (-(15 : ℝ) / 2) * zone2m8Neg ρ c + (1 - c) ^ (-(15 : ℝ) / 2) * zone2m8Pos ρ c)) / ρ ^ 2 ≤
      zone2A2 c * (zone2V1 (1 / 16) c / (1 / 16) ^ 2) +
        ((1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) * (zone2m3Half (1 / 16) c / (1 / 16) ^ 2) +
          (1 / 16 : ℝ) * (1 - c) ^ (-(5 : ℝ) / 2) * (zone2M3 (1 / 16) c / (1 / 16) ^ 2)) +
        ((5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) - (1 - c) ^ (-(7 : ℝ) / 2)) * (zone2m4Half (1 / 16) c / (1 / 16) ^ 2) +
          (5 / 128 : ℝ) * (1 - c) ^ (-(7 : ℝ) / 2) * (zone2M4 (1 / 16) c / (1 / 16) ^ 2)) +
        (7 / 256 : ℝ) * (c ^ (-(9 : ℝ) / 2) + (1 - c) ^ (-(9 : ℝ) / 2)) * (zone2m5Half (1 / 16) c / (1 / 16) ^ 2) +
        (1 / 40 : ℝ) * (c ^ (-(11 : ℝ) / 2) + (1 - c) ^ (-(11 : ℝ) / 2)) * (zone2m6Half (1 / 16) c / (1 / 16) ^ 2) +
        (283 / 1280 : ℝ) * (c ^ (-(15 : ℝ) / 2) * (zone2m8Neg (1 / 16) c / (1 / 16) ^ 2) +
          (1 - c) ^ (-(15 : ℝ) / 2) * (zone2m8Pos (1 / 16) c / (1 / 16) ^ 2)) := by
    simp only [add_div, mul_div_assoc]
    have h1 := mul_le_mul_of_nonneg_left hmono.1 hA2_nn
    have h2a := mul_le_mul_of_nonneg_left hmono.2.2.2.2.1 (by linarith : 0 ≤ (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)))
    have h2b := mul_le_mul_of_nonneg_left hmono.2.2.1 (by positivity : 0 ≤ (1 / 16 : ℝ) * (1 - c) ^ (-(5 : ℝ) / 2))
    have h3a := mul_le_mul_of_nonneg_left hmono.2.2.2.1 (by linarith : 0 ≤ (5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) - (1 - c) ^ (-(7 : ℝ) / 2)))
    have h3b := mul_le_mul_of_nonneg_left hmono.2.1 (by positivity : 0 ≤ (5 / 128 : ℝ) * (1 - c) ^ (-(7 : ℝ) / 2))
    have h4 := mul_le_mul_of_nonneg_left hmono.2.2.2.2.2.2.1 (by positivity : 0 ≤ (7 / 256 : ℝ) * (c ^ (-(9 : ℝ) / 2) + (1 - c) ^ (-(9 : ℝ) / 2)))
    have h5 := mul_le_mul_of_nonneg_left hmono.2.2.2.2.2.1 (by positivity : 0 ≤ (1 / 40 : ℝ) * (c ^ (-(11 : ℝ) / 2) + (1 - c) ^ (-(11 : ℝ) / 2)))
    have h6a := mul_le_mul_of_nonneg_left hmono.2.2.2.2.2.2.2.1 (by positivity : 0 ≤ c ^ (-(15 : ℝ) / 2))
    have h6b := mul_le_mul_of_nonneg_left hmono.2.2.2.2.2.2.2.2 (by positivity : 0 ≤ (1 - c) ^ (-(15 : ℝ) / 2))
    linarith
  -- Clear D from hcert
  have hD_eq : (1280 * c ^ 7 * (1 - c) ^ 7 * Real.sqrt c * Real.sqrt (1 - c)) *
      (zone2A2 c * (zone2V1 (1 / 16) c / (1 / 16) ^ 2) +
        ((1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) * (zone2m3Half (1 / 16) c / (1 / 16) ^ 2) +
          (1 / 16 : ℝ) * (1 - c) ^ (-(5 : ℝ) / 2) * (zone2M3 (1 / 16) c / (1 / 16) ^ 2)) +
        ((5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) - (1 - c) ^ (-(7 : ℝ) / 2)) * (zone2m4Half (1 / 16) c / (1 / 16) ^ 2) +
          (5 / 128 : ℝ) * (1 - c) ^ (-(7 : ℝ) / 2) * (zone2M4 (1 / 16) c / (1 / 16) ^ 2)) +
        (7 / 256 : ℝ) * (c ^ (-(9 : ℝ) / 2) + (1 - c) ^ (-(9 : ℝ) / 2)) * (zone2m5Half (1 / 16) c / (1 / 16) ^ 2) +
        (1 / 40 : ℝ) * (c ^ (-(11 : ℝ) / 2) + (1 - c) ^ (-(11 : ℝ) / 2)) * (zone2m6Half (1 / 16) c / (1 / 16) ^ 2) +
        (283 / 1280 : ℝ) * (c ^ (-(15 : ℝ) / 2) * (zone2m8Neg (1 / 16) c / (1 / 16) ^ 2) +
          (1 - c) ^ (-(15 : ℝ) / 2) * (zone2m8Pos (1 / 16) c / (1 / 16) ^ 2))) =
      160 * c ^ 6 * (1 - c) ^ 6 * ((1 - c) * Real.sqrt (1 - c) + c * Real.sqrt c) * (zone2V1 (1 / 16) c / (1 / 16) ^ 2) +
      80 * c ^ 5 * (1 - c) ^ 5 * (((1 - c) ^ 2 * Real.sqrt (1 - c) - c ^ 2 * Real.sqrt c) * (zone2m3Half (1 / 16) c / (1 / 16) ^ 2) +
        c ^ 2 * Real.sqrt c * (zone2M3 (1 / 16) c / (1 / 16) ^ 2)) +
      50 * c ^ 4 * (1 - c) ^ 4 * (((1 - c) ^ 3 * Real.sqrt (1 - c) - c ^ 3 * Real.sqrt c) * (zone2m4Half (1 / 16) c / (1 / 16) ^ 2) +
        c ^ 3 * Real.sqrt c * (zone2M4 (1 / 16) c / (1 / 16) ^ 2)) +
      35 * c ^ 3 * (1 - c) ^ 3 * ((1 - c) ^ 4 * Real.sqrt (1 - c) + c ^ 4 * Real.sqrt c) * (zone2m5Half (1 / 16) c / (1 / 16) ^ 2) +
      32 * c ^ 2 * (1 - c) ^ 2 * ((1 - c) ^ 5 * Real.sqrt (1 - c) + c ^ 5 * Real.sqrt c) * (zone2m6Half (1 / 16) c / (1 / 16) ^ 2) +
      283 * ((1 - c) ^ 7 * Real.sqrt (1 - c) * (zone2m8Neg (1 / 16) c / (1 / 16) ^ 2) +
        c ^ 7 * Real.sqrt c * (zone2m8Pos (1 / 16) c / (1 / 16) ^ 2)) := by
    unfold zone2A2
    have h3c : c ^ (-(3 : ℝ) / 2) = 1 / (c * Real.sqrt c) := by
      rw [show (-(3 : ℝ) / 2) = -(2 * ((1 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd hc_pos 1, pow_one]
    have h3om : (1 - c) ^ (-(3 : ℝ) / 2) = 1 / ((1 - c) * Real.sqrt (1 - c)) := by
      rw [show (-(3 : ℝ) / 2) = -(2 * ((1 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd homc_pos 1, pow_one]
    have h5c : c ^ (-(5 : ℝ) / 2) = 1 / (c ^ 2 * Real.sqrt c) := by
      rw [show (-(5 : ℝ) / 2) = -(2 * ((2 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd hc_pos 2]
    have h5om : (1 - c) ^ (-(5 : ℝ) / 2) = 1 / ((1 - c) ^ 2 * Real.sqrt (1 - c)) := by
      rw [show (-(5 : ℝ) / 2) = -(2 * ((2 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd homc_pos 2]
    have h7c : c ^ (-(7 : ℝ) / 2) = 1 / (c ^ 3 * Real.sqrt c) := by
      rw [show (-(7 : ℝ) / 2) = -(2 * ((3 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd hc_pos 3]
    have h7om : (1 - c) ^ (-(7 : ℝ) / 2) = 1 / ((1 - c) ^ 3 * Real.sqrt (1 - c)) := by
      rw [show (-(7 : ℝ) / 2) = -(2 * ((3 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd homc_pos 3]
    have h9c : c ^ (-(9 : ℝ) / 2) = 1 / (c ^ 4 * Real.sqrt c) := by
      rw [show (-(9 : ℝ) / 2) = -(2 * ((4 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd hc_pos 4]
    have h9om : (1 - c) ^ (-(9 : ℝ) / 2) = 1 / ((1 - c) ^ 4 * Real.sqrt (1 - c)) := by
      rw [show (-(9 : ℝ) / 2) = -(2 * ((4 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd homc_pos 4]
    have h11c : c ^ (-(11 : ℝ) / 2) = 1 / (c ^ 5 * Real.sqrt c) := by
      rw [show (-(11 : ℝ) / 2) = -(2 * ((5 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd hc_pos 5]
    have h11om : (1 - c) ^ (-(11 : ℝ) / 2) = 1 / ((1 - c) ^ 5 * Real.sqrt (1 - c)) := by
      rw [show (-(11 : ℝ) / 2) = -(2 * ((5 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd homc_pos 5]
    have h15c : c ^ (-(15 : ℝ) / 2) = 1 / (c ^ 7 * Real.sqrt c) := by
      rw [show (-(15 : ℝ) / 2) = -(2 * ((7 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd hc_pos 7]
    have h15om : (1 - c) ^ (-(15 : ℝ) / 2) = 1 / ((1 - c) ^ 7 * Real.sqrt (1 - c)) := by
      rw [show (-(15 : ℝ) / 2) = -(2 * ((7 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd homc_pos 7]
    rw [h3c, h3om, h5c, h5om, h7c, h7om, h9c, h9om, h11c, h11om, h15c, h15om]
    field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
    ring
  have hr2_lt : zone2A2 c * (zone2V1 (1 / 16) c / (1 / 16) ^ 2) +
        ((1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) * (zone2m3Half (1 / 16) c / (1 / 16) ^ 2) +
          (1 / 16 : ℝ) * (1 - c) ^ (-(5 : ℝ) / 2) * (zone2M3 (1 / 16) c / (1 / 16) ^ 2)) +
        ((5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) - (1 - c) ^ (-(7 : ℝ) / 2)) * (zone2m4Half (1 / 16) c / (1 / 16) ^ 2) +
          (5 / 128 : ℝ) * (1 - c) ^ (-(7 : ℝ) / 2) * (zone2M4 (1 / 16) c / (1 / 16) ^ 2)) +
        (7 / 256 : ℝ) * (c ^ (-(9 : ℝ) / 2) + (1 - c) ^ (-(9 : ℝ) / 2)) * (zone2m5Half (1 / 16) c / (1 / 16) ^ 2) +
        (1 / 40 : ℝ) * (c ^ (-(11 : ℝ) / 2) + (1 - c) ^ (-(11 : ℝ) / 2)) * (zone2m6Half (1 / 16) c / (1 / 16) ^ 2) +
        (283 / 1280 : ℝ) * (c ^ (-(15 : ℝ) / 2) * (zone2m8Neg (1 / 16) c / (1 / 16) ^ 2) +
          (1 - c) ^ (-(15 : ℝ) / 2) * (zone2m8Pos (1 / 16) c / (1 / 16) ^ 2)) <
      (1 / 8 : ℝ) * Real.sqrt 2 := by
    apply lt_of_mul_lt_mul_left _ hD_pos.le
    rw [hD_eq]
    linarith
  have hdiv_lt : (zone2A2 c * zone2V1 ρ c +
        ((1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) * zone2m3Half ρ c +
          (1 / 16 : ℝ) * (1 - c) ^ (-(5 : ℝ) / 2) * zone2M3 ρ c) +
        ((5 / 128 : ℝ) * (c ^ (-(7 : ℝ) / 2) - (1 - c) ^ (-(7 : ℝ) / 2)) * zone2m4Half ρ c +
          (5 / 128 : ℝ) * (1 - c) ^ (-(7 : ℝ) / 2) * zone2M4 ρ c) +
        (7 / 256 : ℝ) * (c ^ (-(9 : ℝ) / 2) + (1 - c) ^ (-(9 : ℝ) / 2)) * zone2m5Half ρ c +
        (1 / 40 : ℝ) * (c ^ (-(11 : ℝ) / 2) + (1 - c) ^ (-(11 : ℝ) / 2)) * zone2m6Half ρ c +
        (283 / 1280 : ℝ) * (c ^ (-(15 : ℝ) / 2) * zone2m8Neg ρ c + (1 - c) ^ (-(15 : ℝ) / 2) * zone2m8Pos ρ c)) / ρ ^ 2 <
      (1 / 8 : ℝ) * Real.sqrt 2 := lt_of_le_of_lt hlhs_mono hr2_lt
  have hmul_lt := (div_lt_iff₀ hr2_pos).mp hdiv_lt
  have hrhs_lb := rhs_deficit_quad_lb hρ0.le (by linarith)
  linarith

/-! ## Deliverable 3: `zone2b_quartic_majorant` -/

private noncomputable def majR (s : ℝ) : ℝ :=
  (s ^ 2 + 4 * s + 5) / (16 * (s + 1) ^ 4)

private lemma majR_pos {s : ℝ} (hs : 0 ≤ s) : 0 < majR s := by
  unfold majR
  positivity

private lemma majR_antitone {s1 s2 : ℝ} (hs1 : 0 ≤ s1) (h12 : s1 ≤ s2) :
    majR s2 ≤ majR s1 := by
  have hs2 : 0 ≤ s2 := le_trans hs1 h12
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt majR (-(x ^ 2 + 5 * x + 8) / (8 * (x + 1) ^ 5)) x := by
    intro x hx0
    unfold majR
    have hnum : HasDerivAt (fun t : ℝ => t ^ 2 + 4 * t + 5) (2 * x + 4) x := by
      convert ((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul 4)).add (hasDerivAt_const x 5) using 1
      ring
    have hden : HasDerivAt (fun t : ℝ => 16 * (t + 1) ^ 4) (64 * (x + 1) ^ 3) x := by
      have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id' x).add_const 1
      convert (h1.pow 4).const_mul 16 using 1
      ring
    convert hnum.div hden (by positivity) using 1
    field_simp
    ring
  have hmono : AntitoneOn majR (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro x hx
      have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
      unfold majR
      exact (((continuousAt_id.pow 2).add (continuousAt_const.mul continuousAt_id)).add continuousAt_const).continuousWithinAt.div
        (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).pow 4)).continuousWithinAt
        (by change 16 * (x + 1) ^ 4 ≠ 0; positivity)
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x (Set.mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      rw [(hderiv x hx0).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  exact hmono hs1 hs2 h12

private lemma majR_one_sub_sqrt_id {u : ℝ} (hu : u ≤ 1) :
    1 - Real.sqrt (1 - u) - u / 2 - u ^ 2 / 8 =
      u ^ 3 / 16 + majR (Real.sqrt (1 - u)) * u ^ 4 := by
  set s := Real.sqrt (1 - u)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hu_eq : u = 1 - s ^ 2 := by linarith
  unfold majR
  have hden : 16 * (s + 1) ^ 4 ≠ 0 := by positivity
  field_simp [hden]
  rw [hu_eq]
  ring

private noncomputable def zone2bK (c Z : ℝ) : ℝ :=
  c ^ (-(7 : ℝ) / 2) * majR (Real.sqrt (1 + Z / c)) +
  (1 - c) ^ (-(7 : ℝ) / 2) * majR (Real.sqrt (1 - Z / (1 - c)))

private lemma zone2bK_neg_antitone {c Z : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    (hZc : -c ≤ Z) (hZ0 : Z ≤ 0) :
    zone2bK c Z ≤ zone2bK c (-c) := by
  have homc_pos : 0 < 1 - c := by linarith
  set φ : ℝ → ℝ := fun s => (s ^ 2 + 5 * s + 8) / (8 * s * (s + 1) ^ 5)
  have hφ_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt φ (-(4 * x ^ 3 + 24 * x ^ 2 + 48 * x + 8) / (8 * x ^ 2 * (x + 1) ^ 6)) x := by
    intro x hx0
    have hnum : HasDerivAt (fun t : ℝ => t ^ 2 + 5 * t + 8) (2 * x + 5) x := by
      convert ((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul 5)).add (hasDerivAt_const x 8) using 1; ring
    have hden : HasDerivAt (fun t : ℝ => 8 * t * (t + 1) ^ 5)
        (8 * (x + 1) ^ 5 + 8 * x * (5 * (x + 1) ^ 4)) x := by
      have h1 : HasDerivAt (fun t : ℝ => 8 * t) 8 x := by simpa using (hasDerivAt_id' x).const_mul 8
      have h2 : HasDerivAt (fun t : ℝ => (t + 1) ^ 5) (5 * (x + 1) ^ 4) x := by
        convert ((hasDerivAt_id' x).add_const 1).pow 5 using 1; ring
      exact h1.mul h2
    convert hnum.div hden (by positivity) using 1
    field_simp
    ring
  have hφ_anti : AntitoneOn φ (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro x hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      exact (((continuousAt_id.pow 2).add (continuousAt_const.mul continuousAt_id)).add continuousAt_const).continuousWithinAt.div
        ((continuousAt_const.mul continuousAt_id).mul ((continuousAt_id.add continuousAt_const).pow 5)).continuousWithinAt
        (by change 8 * x * (x + 1) ^ 5 ≠ 0; positivity)
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hφ_deriv x (Set.mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      rw [(hφ_deriv x hx0).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have hdR : ∀ {s : ℝ}, 0 ≤ s → HasDerivAt majR (-(s ^ 2 + 5 * s + 8) / (8 * (s + 1) ^ 5)) s := by
    intro s hs
    unfold majR
    have hnum : HasDerivAt (fun t : ℝ => t ^ 2 + 4 * t + 5) (2 * s + 4) s := by
      convert ((hasDerivAt_pow 2 s).add ((hasDerivAt_id' s).const_mul 4)).add (hasDerivAt_const s 5) using 1; ring
    have hden : HasDerivAt (fun t : ℝ => 16 * (t + 1) ^ 4) (64 * (s + 1) ^ 3) s := by
      have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 s := (hasDerivAt_id' s).add_const 1
      convert (h1.pow 4).const_mul 16 using 1; ring
    convert hnum.div hden (by positivity) using 1
    field_simp
    ring
  have hK_deriv : ∀ t ∈ Set.Ioo (-c) 0,
      HasDerivAt (zone2bK c)
        (c ^ (-(7 : ℝ) / 2) * ((-(Real.sqrt (1 + t / c) ^ 2 + 5 * Real.sqrt (1 + t / c) + 8) /
          (8 * (Real.sqrt (1 + t / c) + 1) ^ 5)) * (1 / (2 * c * Real.sqrt (1 + t / c)))) +
         (1 - c) ^ (-(7 : ℝ) / 2) * ((-(Real.sqrt (1 - t / (1 - c)) ^ 2 + 5 * Real.sqrt (1 - t / (1 - c)) + 8) /
          (8 * (Real.sqrt (1 - t / (1 - c)) + 1) ^ 5)) * (-1 / (2 * (1 - c) * Real.sqrt (1 - t / (1 - c)))))) t := by
    intro t ht_int
    have ht1 : 0 < 1 + t / c := by
      have h1 : -c < t := ht_int.1
      have h2 : -1 < t / c := (lt_div_iff₀ hc0).mpr (by linarith)
      linarith
    have ht2 : 0 < 1 - t / (1 - c) := by
      have h1 : t < 0 := ht_int.2
      have h2 : t / (1 - c) < 0 := div_neg_of_neg_of_pos h1 homc_pos
      linarith
    set s1 := Real.sqrt (1 + t / c)
    set s2 := Real.sqrt (1 - t / (1 - c))
    have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr ht1
    have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr ht2
    have hds1 : HasDerivAt (fun z => Real.sqrt (1 + z / c)) (1 / (2 * c * s1)) t := by
      have h1 : HasDerivAt (fun z => 1 + z / c) (1 / c) t := by
        convert (hasDerivAt_const t 1).add ((hasDerivAt_id' t).div_const c) using 1; ring
      convert h1.sqrt ht1.ne' using 1; dsimp [s1]; ring
    have hds2 : HasDerivAt (fun z => Real.sqrt (1 - z / (1 - c))) (-1 / (2 * (1 - c) * s2)) t := by
      have h1 : HasDerivAt (fun z => 1 - z / (1 - c)) (-1 / (1 - c)) t := by
        convert (hasDerivAt_const t 1).sub ((hasDerivAt_id' t).div_const (1 - c)) using 1; ring
      convert h1.sqrt ht2.ne' using 1
      dsimp [s2]
      field_simp [homc_pos.ne', hs2_pos.ne']
    unfold zone2bK
    exact (((hdR hs1_pos.le).comp t hds1).const_mul _).add (((hdR hs2_pos.le).comp t hds2).const_mul _)
  have hanti : AntitoneOn (zone2bK c) (Set.Icc (-c) 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (-c) 0)
    · intro t _
      unfold zone2bK
      have hc1t : ContinuousAt (fun z => Real.sqrt (1 + z / c)) t :=
        (continuousAt_const.add (continuousAt_id.div_const c)).sqrt
      have hc2t : ContinuousAt (fun z => Real.sqrt (1 - z / (1 - c))) t :=
        (continuousAt_const.sub (continuousAt_id.div_const (1 - c))).sqrt
      have hR_cont : ∀ {s : ℝ}, 0 ≤ s → ContinuousAt majR s := fun {s} hs => by
        unfold majR
        exact (((continuousAt_id.pow 2).add (continuousAt_const.mul continuousAt_id)).add continuousAt_const).div
          (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).pow 4))
          (by change 16 * (s + 1) ^ 4 ≠ 0; positivity)
      have hcomp1 : ContinuousAt (fun z => majR (Real.sqrt (1 + z / c))) t :=
        ContinuousAt.comp (g := majR) (f := fun z => Real.sqrt (1 + z / c)) (hR_cont (Real.sqrt_nonneg _)) hc1t
      have hcomp2 : ContinuousAt (fun z => majR (Real.sqrt (1 - z / (1 - c)))) t :=
        ContinuousAt.comp (g := majR) (f := fun z => Real.sqrt (1 - z / (1 - c))) (hR_cont (Real.sqrt_nonneg _)) hc2t
      exact ((continuousAt_const.mul hcomp1).add (continuousAt_const.mul hcomp2)).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hK_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hK_deriv t ht).deriv]
      have ht1 : 0 < 1 + t / c := by
        have h1 : -c < t := ht.1
        have h2 : -1 < t / c := (lt_div_iff₀ hc0).mpr (by linarith)
        linarith
      have ht2 : 0 < 1 - t / (1 - c) := by
        have h1 : t < 0 := ht.2
        have h2 : t / (1 - c) < 0 := div_neg_of_neg_of_pos h1 homc_pos
        linarith
      set s1 := Real.sqrt (1 + t / c)
      set s2 := Real.sqrt (1 - t / (1 - c))
      have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr ht1
      have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr ht2
      have hs12 : s1 ≤ s2 := by
        apply Real.sqrt_le_sqrt
        have h1 : t / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht.2.le hc0.le
        have h2 : 0 ≤ -(t / (1 - c)) := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ht.2.le homc_pos.le)
        linarith
      have hφ_le : φ s2 ≤ φ s1 := hφ_anti hs1_pos hs2_pos hs12
      have hpow_le : (1 - c) ^ (-(9 : ℝ) / 2) ≤ c ^ (-(9 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hc0 (by linarith) (by norm_num)
      have hc9 : c ^ (-(7 : ℝ) / 2) / c = c ^ (-(9 : ℝ) / 2) := by
        rw [← Real.rpow_sub_one hc0.ne']; norm_num
      have homc9 : (1 - c) ^ (-(7 : ℝ) / 2) / (1 - c) = (1 - c) ^ (-(9 : ℝ) / 2) := by
        rw [← Real.rpow_sub_one homc_pos.ne']; norm_num
      have hrew : c ^ (-(7 : ℝ) / 2) * ((-(s1 ^ 2 + 5 * s1 + 8) / (8 * (s1 + 1) ^ 5)) * (1 / (2 * c * s1))) +
          (1 - c) ^ (-(7 : ℝ) / 2) * ((-(s2 ^ 2 + 5 * s2 + 8) / (8 * (s2 + 1) ^ 5)) * (-1 / (2 * (1 - c) * s2))) =
          (1 / 2 : ℝ) * ((1 - c) ^ (-(9 : ℝ) / 2) * φ s2 - c ^ (-(9 : ℝ) / 2) * φ s1) := by
        rw [← hc9, ← homc9]
        dsimp [φ]
        field_simp [hc0.ne', homc_pos.ne', hs1_pos.ne', hs2_pos.ne']
        ring
      rw [hrew]
      have hφ_nn : 0 ≤ φ s2 := by dsimp [φ]; positivity
      have hmul := mul_le_mul hpow_le hφ_le hφ_nn (by positivity)
      linarith
  exact hanti ⟨le_rfl, neg_nonpos.mpr hc0.le⟩ ⟨hZc, hZ0⟩ hZc

theorem zone2b_quartic_majorant {c Z : ℝ} (hc0 : 35 / 100 ≤ c) (hc1 : c ≤ 1 / 2)
    (hZc : -c ≤ Z) (hZ1c : Z ≤ 1 - c) :
    s1 c - s1 (c + Z) + s1Deriv c * Z - zone2A2 c * Z ^ 2 ≤
      zone2B3 c * |Z| ^ 3 + zone2B4 c * Z ^ 4 := by
  have hc_pos : 0 < c := by linarith
  have homc_pos : 0 < 1 - c := by linarith
  have hc_le_omc : c ≤ 1 - c := by linarith
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hs1c_pos : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr homc_pos
  have hrpow_id : ∀ {x : ℝ}, 0 < x → ∀ k : ℕ,
      x ^ (-(2 * (k : ℝ) + 1) / 2) = 1 / (x ^ k * Real.sqrt x) :=
    fun hx k => rpow_neg_half_odd hx k
  have hB3_eq : zone2B3 c = (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) := by
    unfold zone2B3
    have hge : (1 - c) ^ (-(5 : ℝ) / 2) ≤ c ^ (-(5 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc_le_omc (by norm_num)
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  have hB3_nn : 0 ≤ zone2B3 c := by unfold zone2B3; positivity
  have hsplit_gen : ∀ z : ℝ, -c ≤ z → z ≤ 1 - c →
      s1 c - s1 (c + z) + s1Deriv c * z - zone2A2 c * z ^ 2 =
        Real.sqrt c * (1 - Real.sqrt (1 - (-z / c)) - (-z / c) / 2 - (-z / c) ^ 2 / 8) +
        Real.sqrt (1 - c) * (1 - Real.sqrt (1 - z / (1 - c)) - z / (1 - c) / 2 - (z / (1 - c)) ^ 2 / 8) := by
    intro z _ _
    have hA2_eq : zone2A2 c = 1 / (8 * c * Real.sqrt c) + 1 / (8 * (1 - c) * Real.sqrt (1 - c)) := by
      unfold zone2A2
      have h1 : c ^ (-(3 : ℝ) / 2) = 1 / (c * Real.sqrt c) := by
        rw [show (-(3 : ℝ) / 2) = -(2 * ((1 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id hc_pos 1, pow_one]
      have h2 : (1 - c) ^ (-(3 : ℝ) / 2) = 1 / ((1 - c) * Real.sqrt (1 - c)) := by
        rw [show (-(3 : ℝ) / 2) = -(2 * ((1 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id homc_pos 1, pow_one]
      rw [h1, h2]; field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
    have hsc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
    have hs1c_sq : Real.sqrt (1 - c) ^ 2 = 1 - c := Real.sq_sqrt homc_pos.le
    have hrt1 : Real.sqrt c * Real.sqrt (1 - (-z / c)) = Real.sqrt (c + z) := by
      rw [← Real.sqrt_mul hc_pos.le]; congr 1; field_simp [hc_pos.ne']; ring
    have hrt2 : Real.sqrt (1 - c) * Real.sqrt (1 - z / (1 - c)) = Real.sqrt (1 - (c + z)) := by
      rw [← Real.sqrt_mul homc_pos.le]; congr 1; field_simp [homc_pos.ne']; ring
    unfold s1 s1Deriv
    rw [hA2_eq]
    have hl1 : Real.sqrt c * (1 - Real.sqrt (1 - (-z / c)) - (-z / c) / 2 - (-z / c) ^ 2 / 8) =
        Real.sqrt c - Real.sqrt (c + z) + z / (2 * Real.sqrt c) - z ^ 2 / (8 * c * Real.sqrt c) := by
      rw [mul_sub, mul_sub, mul_sub, mul_one, hrt1]
      field_simp [hc_pos.ne', hsc_pos.ne']; ring_nf; rw [hsc_sq]; ring
    have hl2 : Real.sqrt (1 - c) * (1 - Real.sqrt (1 - z / (1 - c)) - z / (1 - c) / 2 - (z / (1 - c)) ^ 2 / 8) =
        Real.sqrt (1 - c) - Real.sqrt (1 - (c + z)) - z / (2 * Real.sqrt (1 - c)) -
          z ^ 2 / (8 * (1 - c) * Real.sqrt (1 - c)) := by
      rw [mul_sub, mul_sub, mul_sub, mul_one, hrt2]
      field_simp [homc_pos.ne', hs1c_pos.ne']; ring_nf; rw [hs1c_sq]; ring
    rw [hl1, hl2]; ring
  have hmain_id : ∀ z : ℝ, -c ≤ z → z ≤ 1 - c →
      s1 c - s1 (c + z) + s1Deriv c * z - zone2A2 c * z ^ 2 =
        -zone2B3 c * z ^ 3 + zone2bK c z * z ^ 4 := by
    intro z hzc hz1c
    rw [hsplit_gen z hzc hz1c]
    have hu1 : -z / c ≤ 1 := by rw [div_le_one hc_pos]; linarith
    have hu2 : z / (1 - c) ≤ 1 := by rw [div_le_one homc_pos]; linarith
    rw [majR_one_sub_sqrt_id hu1, majR_one_sub_sqrt_id hu2]
    unfold zone2bK
    rw [hB3_eq]
    have h5c : c ^ (-(5 : ℝ) / 2) = 1 / (c ^ 2 * Real.sqrt c) := by
      rw [show (-(5 : ℝ) / 2) = -(2 * ((2 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id hc_pos 2]
    have h5om : (1 - c) ^ (-(5 : ℝ) / 2) = 1 / ((1 - c) ^ 2 * Real.sqrt (1 - c)) := by
      rw [show (-(5 : ℝ) / 2) = -(2 * ((2 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id homc_pos 2]
    have h7c : c ^ (-(7 : ℝ) / 2) = 1 / (c ^ 3 * Real.sqrt c) := by
      rw [show (-(7 : ℝ) / 2) = -(2 * ((3 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id hc_pos 3]
    have h7om : (1 - c) ^ (-(7 : ℝ) / 2) = 1 / ((1 - c) ^ 3 * Real.sqrt (1 - c)) := by
      rw [show (-(7 : ℝ) / 2) = -(2 * ((3 : ℕ) : ℝ) + 1) / 2 by norm_num, hrpow_id homc_pos 3]
    rw [h5c, h5om, h7c, h7om]
    have hsc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
    have hs1c_sq : Real.sqrt (1 - c) ^ 2 = 1 - c := Real.sq_sqrt homc_pos.le
    rw [show 1 - -z / c = 1 + z / c by ring]
    field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
    ring_nf
    simp only [hsc_sq, hs1c_sq]
    ring
  have hB4_eq : zone2B4 c = zone2bK c (-c) := by
    have hmc := hmain_id (-c) le_rfl (by linarith)
    unfold zone2B4
    have h1' : s1 (c + -c) = 0 := by
      rw [add_neg_cancel]
      unfold s1; norm_num
    have hmc' : s1 c - c * s1Deriv c - zone2A2 c * c ^ 2 =
        zone2B3 c * c ^ 3 + zone2bK c (-c) * c ^ 4 := by
      calc s1 c - c * s1Deriv c - zone2A2 c * c ^ 2
          = s1 c - s1 (c + -c) + s1Deriv c * (-c) - zone2A2 c * (-c) ^ 2 := by
            rw [h1']; ring
        _ = -zone2B3 c * (-c) ^ 3 + zone2bK c (-c) * (-c) ^ 4 := hmc
        _ = zone2B3 c * c ^ 3 + zone2bK c (-c) * c ^ 4 := by ring
    rw [hmc']
    field_simp [hc_pos.ne']
    ring
  rw [hmain_id Z hZc hZ1c, hB4_eq]
  rcases le_total Z 0 with hZ0 | hZ0
  · have hK := zone2bK_neg_antitone hc_pos hc1 hZc hZ0
    have hmul := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ Z ^ 4)
    have habs : |Z| = -Z := abs_of_nonpos hZ0
    rw [habs]
    nlinarith
  · rcases lt_or_ge c Z with hZc_gt | hZc_le
    · -- Case 3: Z ∈ (c, 1 - c]
      have hs1_ge : Real.sqrt 2 ≤ Real.sqrt (1 + Z / c) := by
        apply Real.sqrt_le_sqrt
        have : 1 ≤ Z / c := (one_le_div hc_pos).mpr hZc_gt.le
        linarith
      have hs2_ge : 0 ≤ Real.sqrt (1 - Z / (1 - c)) := Real.sqrt_nonneg _
      have hR1 : majR (Real.sqrt (1 + Z / c)) ≤ majR (Real.sqrt 2) :=
        majR_antitone (by positivity) hs1_ge
      have hR2 : majR (Real.sqrt (1 - Z / (1 - c))) ≤ majR 0 :=
        majR_antitone le_rfl hs2_ge
      have hK_ub : zone2bK c Z ≤ c ^ (-(7 : ℝ) / 2) * majR (Real.sqrt 2) +
          (1 - c) ^ (-(7 : ℝ) / 2) * majR 0 := by
        unfold zone2bK
        exact add_le_add
          (mul_le_mul_of_nonneg_left hR1 (by positivity))
          (mul_le_mul_of_nonneg_left hR2 (by positivity))
      have hs1mc_le : 1 / Real.sqrt (1 - c) ≤ Real.sqrt 2 := by
        have h1 : (1 / Real.sqrt (1 - c)) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt homc_pos.le, Real.sq_sqrt (by norm_num)]
          rw [div_le_iff₀ homc_pos]
          linarith
        calc 1 / Real.sqrt (1 - c)
            = Real.sqrt ((1 / Real.sqrt (1 - c)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((Real.sqrt 2) ^ 2) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt 2 := Real.sqrt_sq (by norm_num)
      have hR_mc : majR (Real.sqrt 2) ≤ majR (1 / Real.sqrt (1 - c)) :=
        majR_antitone (by positivity) hs1mc_le
      have hR0_ge : majR (Real.sqrt 2) ≤ majR 0 := majR_antitone le_rfl (by positivity)
      have hsqrt_mc : Real.sqrt (1 - (-c) / (1 - c)) = 1 / Real.sqrt (1 - c) := by
        have heq : 1 - (-c) / (1 - c) = 1 / (1 - c) := by
          field_simp [homc_pos.ne']; ring
        rw [heq, Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hK_mc_eq : zone2bK c (-c) = c ^ (-(7 : ℝ) / 2) * majR 0 +
          (1 - c) ^ (-(7 : ℝ) / 2) * majR (1 / Real.sqrt (1 - c)) := by
        unfold zone2bK
        rw [show 1 + (-c) / c = 0 by field_simp [hc_pos.ne']; ring, Real.sqrt_zero, hsqrt_mc]
      have h7_ge : (1 - c) ^ (-(7 : ℝ) / 2) ≤ c ^ (-(7 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc_le_omc (by norm_num)
      have hp1 : 0 ≤ c ^ (-(7 : ℝ) / 2) * (majR 0 - majR (Real.sqrt 2)) +
          (1 - c) ^ (-(7 : ℝ) / 2) * (majR (1 / Real.sqrt (1 - c)) - majR 0) := by
        have h1 : (1 - c) ^ (-(7 : ℝ) / 2) * (majR 0 - majR (Real.sqrt 2)) ≤
            c ^ (-(7 : ℝ) / 2) * (majR 0 - majR (Real.sqrt 2)) :=
          mul_le_mul_of_nonneg_right h7_ge (by linarith)
        have h2 : -(1 - c) ^ (-(7 : ℝ) / 2) * (majR 0 - majR (Real.sqrt 2)) ≤
            (1 - c) ^ (-(7 : ℝ) / 2) * (majR (1 / Real.sqrt (1 - c)) - majR 0) :=
          by nlinarith [show (0 : ℝ) ≤ (1 - c) ^ (-(7 : ℝ) / 2) by positivity]
        linarith
      have h5_ge : (1 - c) ^ (-(5 : ℝ) / 2) ≤ c ^ (-(5 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc_le_omc (by norm_num)
      have hp2 : (1 / 8 : ℝ) * (1 - c) ^ (-(7 : ℝ) / 2) ≤
          (1 / 8 : ℝ) * c ^ (-(5 : ℝ) / 2) / (1 - c) := by
        have heq : (1 - c) ^ (-(7 : ℝ) / 2) = (1 - c) ^ (-(5 : ℝ) / 2) / (1 - c) := by
          rw [← Real.rpow_sub_one homc_pos.ne']; norm_num
        rw [heq, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5_ge (by norm_num)) homc_pos.le
      have hB3_div : 2 * zone2B3 c / (1 - c) =
          (1 / 8 : ℝ) * c ^ (-(5 : ℝ) / 2) / (1 - c) - (1 / 8 : ℝ) * (1 - c) ^ (-(7 : ℝ) / 2) := by
        rw [hB3_eq]
        have heq : (1 - c) ^ (-(7 : ℝ) / 2) = (1 - c) ^ (-(5 : ℝ) / 2) / (1 - c) := by
          rw [← Real.rpow_sub_one homc_pos.ne']; norm_num
        rw [heq]; ring
      have hK3 : zone2bK c Z ≤ 2 * zone2B3 c / (1 - c) + zone2bK c (-c) := by
        rw [hK_mc_eq, hB3_div]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hK3 (by positivity : 0 ≤ Z ^ 4)
      have hZ_gt0 : 0 < Z := by linarith
      have hZ_div : (2 * zone2B3 c / (1 - c)) * Z ^ 4 ≤ 2 * zone2B3 c * Z ^ 3 := by
        have h1 : Z / (1 - c) ≤ 1 := (div_le_one homc_pos).mpr hZ1c
        have h2 : (2 * zone2B3 c / (1 - c)) * Z ^ 4 = (2 * zone2B3 c * Z ^ 3) * (Z / (1 - c)) := by
          ring
        rw [h2]
        exact mul_le_of_le_one_right (by positivity) h1
      rw [abs_of_nonneg hZ0]
      linarith
    · -- Case 2: Z ∈ [0, c] -> K(c, Z) ≤ K(c, -Z) ≤ K(c, -c)
      have hKmZ := @zone2bK_neg_antitone c (-Z) hc_pos hc1 (by linarith) (by linarith)
      have hK_sym : zone2bK c Z ≤ zone2bK c (-Z) := by
        unfold zone2bK
        have hR_neg1 : majR (Real.sqrt (1 - Z / (1 - c))) ≤ majR (Real.sqrt (1 - Z / c)) := by
          apply majR_antitone (by positivity)
          apply Real.sqrt_le_sqrt
          have : Z / (1 - c) ≤ Z / c := div_le_div_of_nonneg_left hZ0 hc_pos hc_le_omc
          linarith
        have hR_pos1 : majR (Real.sqrt (1 + Z / c)) ≤ majR (Real.sqrt (1 + Z / (1 - c))) := by
          apply majR_antitone (by positivity)
          apply Real.sqrt_le_sqrt
          have : Z / (1 - c) ≤ Z / c := div_le_div_of_nonneg_left hZ0 hc_pos hc_le_omc
          linarith
        have h7_ge : (1 - c) ^ (-(7 : ℝ) / 2) ≤ c ^ (-(7 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos hc_pos hc_le_omc (by norm_num)
        have hdiff_nn : 0 ≤ majR (Real.sqrt (1 - Z / c)) - majR (Real.sqrt (1 + Z / c)) := by
          have : majR (Real.sqrt (1 + Z / c)) ≤ majR (Real.sqrt (1 - Z / c)) := by
            apply majR_antitone (by positivity)
            apply Real.sqrt_le_sqrt
            have : 0 ≤ Z / c := div_nonneg hZ0 hc_pos.le
            linarith
          linarith
        have hsub_le : majR (Real.sqrt (1 - Z / (1 - c))) - majR (Real.sqrt (1 + Z / (1 - c))) ≤
            majR (Real.sqrt (1 - Z / c)) - majR (Real.sqrt (1 + Z / c)) := by linarith
        have h1 : (1 - c) ^ (-(7 : ℝ) / 2) * (majR (Real.sqrt (1 - Z / (1 - c))) - majR (Real.sqrt (1 + Z / (1 - c)))) ≤
            (1 - c) ^ (-(7 : ℝ) / 2) * (majR (Real.sqrt (1 - Z / c)) - majR (Real.sqrt (1 + Z / c))) :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
        have h2 : (1 - c) ^ (-(7 : ℝ) / 2) * (majR (Real.sqrt (1 - Z / c)) - majR (Real.sqrt (1 + Z / c))) ≤
            c ^ (-(7 : ℝ) / 2) * (majR (Real.sqrt (1 - Z / c)) - majR (Real.sqrt (1 + Z / c))) :=
          mul_le_mul_of_nonneg_right h7_ge hdiff_nn
        have hrew1 : 1 + (-Z) / c = 1 - Z / c := by ring
        have hrew2 : 1 - (-Z) / (1 - c) = 1 + Z / (1 - c) := by ring
        rw [hrew1, hrew2]
        linarith
      have hK_le := le_trans hK_sym hKmZ
      have hmul := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ Z ^ 4)
      have hB3_pos : -zone2B3 c * Z ^ 3 ≤ zone2B3 c * Z ^ 3 := by
        have : 0 ≤ zone2B3 c * Z ^ 3 := mul_nonneg hB3_nn (pow_nonneg hZ0 3)
        linarith
      rw [abs_of_nonneg hZ0]
      linarith

/-! ## Deliverable 4: `zone2b_scalar_closure` -/

private lemma zone2b_closure_cert_ineq {c : ℝ} (hc0 : 35 / 100 ≤ c) (hc1 : c ≤ 29 / 64) :
    let omc := 1 - c
    let sc := Real.sqrt c
    let s1c := Real.sqrt omc
    let D := 16 * c ^ 4 * omc ^ 2 * sc * s1c
    let DA2 := 2 * c ^ 3 * omc * (omc * s1c + c * sc)
    let DB3 := c ^ 2 * (omc ^ 2 * s1c - c ^ 2 * sc)
    let DB4 := 5 * c * omc ^ 2 * s1c + 16 * omc ^ 2 * sc * s1c * (s1c - 1) +
      8 * c * omc ^ 2 * sc - 2 * c ^ 2 * omc * sc + c ^ 3 * sc
    let r : ℝ := 1 / 16
    DA2 * (zone2V1 r c / r ^ 2) + DB3 * (zone2M3 r c / r ^ 2) + DB4 * (zone2M4 r c / r ^ 2) <
      (1 / 8 : ℝ) * Real.sqrt 2 * D := by
  have htree := verifySplitTree1D_sound MflConj39SmallRhoV2Cert.predZone2bClosure
    (fun c' => 35 / 100 ≤ c' → c' ≤ 29 / 64 →
      let omc := 1 - c'
      let sc := Real.sqrt c'
      let s1c := Real.sqrt omc
      let D := 16 * c' ^ 4 * omc ^ 2 * sc * s1c
      let DA2 := 2 * c' ^ 3 * omc * (omc * s1c + c' * sc)
      let DB3 := c' ^ 2 * (omc ^ 2 * s1c - c' ^ 2 * sc)
      let DB4 := 5 * c' * omc ^ 2 * s1c + 16 * omc ^ 2 * sc * s1c * (s1c - 1) +
        8 * c' * omc ^ 2 * sc - 2 * c' ^ 2 * omc * sc + c' ^ 3 * sc
      let r : ℝ := 1 / 16
      DA2 * (zone2V1 r c' / r ^ 2) + DB3 * (zone2M3 r c' / r ^ 2) + DB4 * (zone2M4 r c' / r ^ 2) <
        (1 / 8 : ℝ) * Real.sqrt 2 * D)
    ?_ 35 100 29 64 MflConj39SmallRhoV2Cert.treeZone2bClosure MflConj39SmallRhoV2Cert.cert_zone2b_closure
  · exact htree c (by linarith) (by linarith) hc0 hc1
  · intro bc hpred c' hc' hc'0 hc'1
    unfold MflConj39SmallRhoV2Cert.predZone2bClosure at hpred
    extract_lets oneB omcB scB s1cB c2B c3B c4B omc2B DB DA2B DB3B DB4B
      psiB w1B remB rB r2B v1R2B l2B r2LB w1SqB m4NoR4B m4R2B m3R2B rhsB lhsB at hpred
    have hone : oneB = Ball48.ofInt 1 := rfl
    have homc : omcB = Ball48.sub oneB bc := rfl
    have hsc : scB = Ball48.sqrt bc := rfl
    have hs1c : s1cB = Ball48.sqrt omcB := rfl
    have hc2 : c2B = Ball48.sq bc := rfl
    have hc3 : c3B = Ball48.mul c2B bc := rfl
    have hc4 : c4B = Ball48.sq c2B := rfl
    have homc2 : omc2B = Ball48.sq omcB := rfl
    have hD : DB = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 16) c4B) omc2B) scB) s1cB := rfl
    have hDA2 : DA2B = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 2) c3B) omcB)
      (Ball48.add (Ball48.mul omcB s1cB) (Ball48.mul bc scB)) := rfl
    have hDB3 : DB3B = Ball48.mul c2B (Ball48.sub (Ball48.mul omc2B s1cB) (Ball48.mul c2B scB)) := rfl
    have hDB4 : DB4B = Ball48.add
      (Ball48.sub
        (Ball48.add
          (Ball48.add (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 5) bc) omc2B) s1cB)
                      (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 16) omc2B) scB) s1cB)
                                  (Ball48.sub s1cB oneB)))
          (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 8) bc) omc2B) scB))
        (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 2) c2B) omcB) scB))
      (Ball48.mul c3B scB) := rfl
    have hpsi : psiB = MflConj39SmallRhoV2Cert.psiAlgBall bc := rfl
    have hw1 : w1B = Ball48.sq psiB := rfl
    have hrem : remB = MflConj39SmallRhoV2Cert.ballMax (Ball48.ofInt 0) (Ball48.sub (Ball48.mul bc omcB) w1B) := rfl
    have hr : rB = Ball48.ofRat 1 16 := rfl
    have hr2 : r2B = Ball48.sq rB := rfl
    have hv1R2 : v1R2B = Ball48.add w1B (Ball48.mul r2B remB) := rfl
    have hl2 : l2B = Ball48.mul (Ball48.sqrt (Ball48.sqrt (Ball48.ofInt 3))) psiB := rfl
    have hr2L : r2LB = Ball48.mul (Ball48.mul (Ball48.ofInt 3) rB) (Ball48.sqrt remB) := rfl
    have hw1Sq : w1SqB = Ball48.sq w1B := rfl
    have hm4NoR4 : m4NoR4B = Ball48.add
      (Ball48.add
        (Ball48.add
          (Ball48.add (Ball48.mul (Ball48.ofInt 3) w1SqB)
                      (Ball48.mul (Ball48.mul (Ball48.ofInt 4) r2B)
                                  (Ball48.sqrt (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.mul w1SqB w1B)) remB))))
          (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.sq l2B)) (Ball48.sq r2LB)))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 4) l2B) (Ball48.mul (Ball48.sq r2LB) r2LB)))
      (Ball48.sq (Ball48.sq r2LB)) := rfl
    have hm4R2 : m4R2B = Ball48.mul r2B m4NoR4B := rfl
    have hm3R2 : m3R2B = Ball48.mul (Ball48.sqrt (Ball48.mul v1R2B m4NoR4B)) rB := rfl
    have hrhs : rhsB = Ball48.mul (Ball48.mul (Ball48.ofRat 1 8) (Ball48.sqrt (Ball48.ofInt 2))) DB := rfl
    have hlhs : lhsB = Ball48.add (Ball48.add (Ball48.mul DA2B v1R2B) (Ball48.mul DB3B m3R2B)) (Ball48.mul DB4B m4R2B) := rfl
    clear_value oneB omcB scB s1cB c2B c3B c4B omc2B DB DA2B DB3B DB4B
      psiB w1B remB rB r2B v1R2B l2B r2LB w1SqB m4NoR4B m4R2B m3R2B rhsB lhsB
    have hsubOk := Ball48.ok_of_isPos hpred
    have hrhsOk := (Ball48.ok_of_sub hsubOk).1
    have hlhsOk := (Ball48.ok_of_sub hsubOk).2
    have hlhsOk' := hlhs ▸ hlhsOk
    have hlhs12Ok := (Ball48.ok_of_add hlhsOk').1
    have hlhs3Ok := (Ball48.ok_of_add hlhsOk').2
    have hlhs1Ok := (Ball48.ok_of_add hlhs12Ok).1
    have hlhs2Ok := (Ball48.ok_of_add hlhs12Ok).2
    have hDA2Ok := (Ball48.ok_of_mul hlhs1Ok).1
    have hv1R2Ok := (Ball48.ok_of_mul hlhs1Ok).2
    have hDB3Ok := (Ball48.ok_of_mul hlhs2Ok).1
    have hm3R2Ok := (Ball48.ok_of_mul hlhs2Ok).2
    have hDB4Ok := (Ball48.ok_of_mul hlhs3Ok).1
    have hm4R2Ok := (Ball48.ok_of_mul hlhs3Ok).2
    have hrhsOk' := hrhs ▸ hrhsOk
    have hrhs1Ok := (Ball48.ok_of_mul hrhsOk').1
    have hDOk := (Ball48.ok_of_mul hrhsOk').2
    have hsq2Ok := (Ball48.ok_of_mul hrhs1Ok).2
    have hDOk' := hD ▸ hDOk
    have hD_1 := (Ball48.ok_of_mul hDOk').1
    have hs1cOk := (Ball48.ok_of_mul hDOk').2
    have hD_2 := (Ball48.ok_of_mul hD_1).1
    have hscOk := (Ball48.ok_of_mul hD_1).2
    have hD_3 := (Ball48.ok_of_mul hD_2).1
    have homc2Ok := (Ball48.ok_of_mul hD_2).2
    have hc4Ok := (Ball48.ok_of_mul hD_3).2
    have hc2Ok := Ball48.ok_of_sq (hc4 ▸ hc4Ok)
    have hcOk := Ball48.ok_of_sqrt (hsc ▸ hscOk)
    have homcOk := Ball48.ok_of_sqrt (hs1c ▸ hs1cOk)
    have honeOk := (Ball48.ok_of_sub (homc ▸ homcOk)).1
    have hDA2Ok' := hDA2 ▸ hDA2Ok
    have hc3Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDA2Ok').1).1).2
    have hDA2SumOk := (Ball48.ok_of_mul hDA2Ok').2
    have hDB3Ok' := hDB3 ▸ hDB3Ok
    have hDB3SubOk := (Ball48.ok_of_mul hDB3Ok').2
    have hDB4Ok' := hDB4 ▸ hDB4Ok
    have hDB4_1234Ok := (Ball48.ok_of_add hDB4Ok').1
    have hDB4_5Ok := (Ball48.ok_of_add hDB4Ok').2
    have hDB4_123Ok := (Ball48.ok_of_sub hDB4_1234Ok).1
    have hDB4_4Ok := (Ball48.ok_of_sub hDB4_1234Ok).2
    have hDB4_12Ok := (Ball48.ok_of_add hDB4_123Ok).1
    have hDB4_3Ok := (Ball48.ok_of_add hDB4_123Ok).2
    have hDB4_1Ok := (Ball48.ok_of_add hDB4_12Ok).1
    have hDB4_2Ok := (Ball48.ok_of_add hDB4_12Ok).2
    have hv1R2Ok' := hv1R2 ▸ hv1R2Ok
    have hw1Ok := (Ball48.ok_of_add hv1R2Ok').1
    have hr2remOk := (Ball48.ok_of_add hv1R2Ok').2
    have hpsiOk := Ball48.ok_of_sq (hw1 ▸ hw1Ok)
    have hr2Ok := (Ball48.ok_of_mul hr2remOk).1
    have hremOk := (Ball48.ok_of_mul hr2remOk).2
    have hrOk := Ball48.ok_of_sq (hr2 ▸ hr2Ok)
    have hremSubOk := (Ball48.ok_of_max (hrem ▸ hremOk)).2
    have hcomcOk := (Ball48.ok_of_sub hremSubOk).1
    have hm4NoR4Ok := (Ball48.ok_of_mul (hm4R2 ▸ hm4R2Ok)).2
    have hm4NoR4Ok' := hm4NoR4 ▸ hm4NoR4Ok
    have hm4_4Ok := (Ball48.ok_of_add hm4NoR4Ok').1
    have hr2L4Ok := (Ball48.ok_of_add hm4NoR4Ok').2
    have hr2L2Ok := Ball48.ok_of_sq hr2L4Ok
    have hr2LOk := Ball48.ok_of_sq hr2L2Ok
    have hm4_3Ok := (Ball48.ok_of_add hm4_4Ok).1
    have hm4_t4Ok := (Ball48.ok_of_add hm4_4Ok).2
    have hm4_2Ok := (Ball48.ok_of_add hm4_3Ok).1
    have hm4_t3Ok := (Ball48.ok_of_add hm4_3Ok).2
    have hm4_1Ok := (Ball48.ok_of_add hm4_2Ok).1
    have hm4_t2Ok := (Ball48.ok_of_add hm4_2Ok).2
    have hw1SqOk := (Ball48.ok_of_mul hm4_1Ok).2
    have hsremOk := (Ball48.ok_of_mul (hr2L ▸ hr2LOk)).2
    have h3rOk := (Ball48.ok_of_mul (hr2L ▸ hr2LOk)).1
    have hs6w3remOk := (Ball48.ok_of_mul hm4_t2Ok).2
    have h6w3remOk := Ball48.ok_of_sqrt hs6w3remOk
    have h6w3Ok := (Ball48.ok_of_mul h6w3remOk).1
    have hw1CubOk := (Ball48.ok_of_mul h6w3Ok).2
    have hl2SqOk := (Ball48.ok_of_mul (Ball48.ok_of_mul hm4_t3Ok).1).2
    have hl2Ok := Ball48.ok_of_sq hl2SqOk
    have hsqsq3Ok := (Ball48.ok_of_mul (hl2 ▸ hl2Ok)).1
    have hsq3Ok := Ball48.ok_of_sqrt hsqsq3Ok
    have hr2L3Ok := (Ball48.ok_of_mul hm4_t4Ok).2
    have hm3SqrtOk := (Ball48.ok_of_mul (hm3R2 ▸ hm3R2Ok)).1
    have hv1m4Ok := Ball48.ok_of_sqrt hm3SqrtOk
    have cone : oneB.contains (1 : ℝ) := hone ▸ Ball48.ofInt_sound 1 (hone ▸ honeOk)
    have comc : omcB.contains (1 - c') := homc ▸ Ball48.sub_sound cone hc' (homc ▸ homcOk)
    have csc : scB.contains (Real.sqrt c') := hsc ▸ (Ball48.sqrt_sound hc' (hsc ▸ hscOk)).2
    have cs1c : s1cB.contains (Real.sqrt (1 - c')) := hs1c ▸ (Ball48.sqrt_sound comc (hs1c ▸ hs1cOk)).2
    have cc2 : c2B.contains (c' ^ 2) := by
      rw [hc2]; simpa [pow_two] using Ball48.sq_sound hc' (hc2 ▸ hc2Ok)
    have cc3 : c3B.contains (c' ^ 3) := by
      rw [hc3]; simpa [show c' ^ 2 * c' = c' ^ 3 by ring] using Ball48.mul_sound cc2 hc' (hc3 ▸ hc3Ok)
    have cc4 : c4B.contains (c' ^ 4) := by
      rw [hc4]; simpa [show c' ^ 2 * c' ^ 2 = c' ^ 4 by ring] using Ball48.sq_sound cc2 (hc4 ▸ hc4Ok)
    have comc2 : omc2B.contains ((1 - c') ^ 2) := by
      rw [homc2]; simpa [pow_two] using Ball48.sq_sound comc (homc2 ▸ homc2Ok)
    have cD : DB.contains (16 * c' ^ 4 * (1 - c') ^ 2 * Real.sqrt c' * Real.sqrt (1 - c')) := hD ▸
      Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
        (Ball48.ofInt_sound 16 (Ball48.ok_of_mul hD_3).1) cc4 hD_3)
        comc2 hD_2) csc hD_1) cs1c hDOk'
    have cDA2 : DA2B.contains (2 * c' ^ 3 * (1 - c') * ((1 - c') * Real.sqrt (1 - c') + c' * Real.sqrt c')) :=
      hDA2 ▸ Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
        (Ball48.ofInt_sound 2 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDA2Ok').1).1).1)
        cc3 (Ball48.ok_of_mul (Ball48.ok_of_mul hDA2Ok').1).1) comc (Ball48.ok_of_mul hDA2Ok').1)
        (Ball48.add_sound (Ball48.mul_sound comc cs1c (Ball48.ok_of_add hDA2SumOk).1)
          (Ball48.mul_sound hc' csc (Ball48.ok_of_add hDA2SumOk).2) hDA2SumOk) hDA2Ok'
    have cDB3 : DB3B.contains (c' ^ 2 * ((1 - c') ^ 2 * Real.sqrt (1 - c') - c' ^ 2 * Real.sqrt c')) :=
      hDB3 ▸ Ball48.mul_sound cc2
        (Ball48.sub_sound (Ball48.mul_sound comc2 cs1c (Ball48.ok_of_sub hDB3SubOk).1)
          (Ball48.mul_sound cc2 csc (Ball48.ok_of_sub hDB3SubOk).2) hDB3SubOk) hDB3Ok'
    have cDB4 : DB4B.contains (5 * c' * (1 - c') ^ 2 * Real.sqrt (1 - c') +
        16 * (1 - c') ^ 2 * Real.sqrt c' * Real.sqrt (1 - c') * (Real.sqrt (1 - c') - 1) +
        8 * c' * (1 - c') ^ 2 * Real.sqrt c' - 2 * c' ^ 2 * (1 - c') * Real.sqrt c' + c' ^ 3 * Real.sqrt c') := by
      rw [hDB4]
      have h1 := Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
        (Ball48.ofInt_sound 5 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDB4_1Ok).1).1).1)
        hc' (Ball48.ok_of_mul (Ball48.ok_of_mul hDB4_1Ok).1).1) comc2 (Ball48.ok_of_mul hDB4_1Ok).1) cs1c hDB4_1Ok
      have h2_1 := Ball48.ok_of_mul hDB4_2Ok
      have h2_2 := Ball48.ok_of_mul h2_1.1
      have h2_3 := Ball48.ok_of_mul h2_2.1
      have h2_4 := Ball48.ok_of_mul h2_3.1
      have h2 := Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
        (Ball48.ofInt_sound 16 h2_4.1) comc2 h2_3.1) csc h2_2.1) cs1c h2_1.1)
        (Ball48.sub_sound cs1c cone h2_1.2) hDB4_2Ok
      have h3 := Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
        (Ball48.ofInt_sound 8 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDB4_3Ok).1).1).1)
        hc' (Ball48.ok_of_mul (Ball48.ok_of_mul hDB4_3Ok).1).1) comc2 (Ball48.ok_of_mul hDB4_3Ok).1) csc hDB4_3Ok
      have h4 := Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
        (Ball48.ofInt_sound 2 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDB4_4Ok).1).1).1)
        cc2 (Ball48.ok_of_mul (Ball48.ok_of_mul hDB4_4Ok).1).1) comc (Ball48.ok_of_mul hDB4_4Ok).1) csc hDB4_4Ok
      have h5 := Ball48.mul_sound cc3 csc hDB4_5Ok
      exact Ball48.add_sound (Ball48.sub_sound (Ball48.add_sound (Ball48.add_sound h1 h2 hDB4_12Ok) h3 hDB4_123Ok) h4 hDB4_1234Ok) h5 hDB4Ok'
    have cpsi : psiB.contains (psiAlg c') := hpsi ▸ psiAlgBall_sound (by linarith) (by linarith) hc' (hpsi ▸ hpsiOk)
    have cw1 : w1B.contains ((psiAlg c') ^ 2) := by
      rw [hw1]; simpa [pow_two] using Ball48.sq_sound cpsi (hw1 ▸ hw1Ok)
    have crem : remB.contains (zone2Rem c') := by
      rw [hrem]
      have h0 := Ball48.ofInt_sound 0 (Ball48.ok_of_max (hrem ▸ hremOk)).1
      have hsub := Ball48.sub_sound (Ball48.mul_sound hc' comc hcomcOk) cw1 hremSubOk
      have hS : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
      have hO : (0 : ℝ) ≤ (O48 : ℝ) := by norm_num [O48]
      have hsc1 : (0 : ℝ) ≤ (0 : ℝ) * (S48 : ℝ) + (O48 : ℝ) := by positivity
      have hsc2 : 0 ≤ (c' * (1 - c') - (psiAlg c') ^ 2) * (S48 : ℝ) + (O48 : ℝ) := by
        have hnn : 0 ≤ c' * (1 - c') - (psiAlg c') ^ 2 :=
          sub_nonneg.mpr (psiAlg_sq_le (by linarith) (by linarith))
        positivity
      exact smallRho_ballMax_sound h0 hsub (Or.inr hsc1) (Or.inr hsc2) (hrem ▸ hremOk)
    have cr : rB.contains ((1 : ℝ) / 16) := by
      rw [hr]; simpa using (Ball48.ofRat_sound 1 16 (hr ▸ hrOk)).2
    have cr2 : r2B.contains (((1 : ℝ) / 16) ^ 2) := by
      rw [hr2]; simpa [pow_two] using Ball48.sq_sound cr (hr2 ▸ hr2Ok)
    have cv1R2 : v1R2B.contains (zone2V1 (1 / 16) c' / (1 / 16) ^ 2) := by
      rw [hv1R2]
      have h := Ball48.add_sound cw1 (Ball48.mul_sound cr2 crem hr2remOk) hv1R2Ok'
      convert h using 1; unfold zone2V1; ring
    have cl2 : l2B.contains (Real.sqrt (Real.sqrt 3) * psiAlg c') := hl2 ▸ Ball48.mul_sound
      (Ball48.sqrt_sound (Ball48.sqrt_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_sqrt hsq3Ok)) hsq3Ok).2 hsqsq3Ok).2
      cpsi (hl2 ▸ hl2Ok)
    have csrem := (Ball48.sqrt_sound crem hsremOk).2
    have cr2L : r2LB.contains (3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) := hr2L ▸ Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_mul h3rOk).1) cr h3rOk) csrem (hr2L ▸ hr2LOk)
    have cw1Sq : w1SqB.contains (((psiAlg c') ^ 2) ^ 2) := by
      rw [hw1Sq]; simpa [pow_two] using Ball48.sq_sound cw1 (hw1Sq ▸ hw1SqOk)
    have cm4NoR4 : m4NoR4B.contains (zone2M4 (1 / 16) c' / (1 / 16) ^ 4) := by
      rw [hm4NoR4]
      have ht1 := Ball48.mul_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_mul hm4_1Ok).1) cw1Sq hm4_1Ok
      have hw1Cub := Ball48.mul_sound cw1Sq cw1 hw1CubOk
      have h6w3 := Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul h6w3Ok).1) hw1Cub h6w3Ok
      have hs6 := (Ball48.sqrt_sound (Ball48.mul_sound h6w3 crem h6w3remOk) hs6w3remOk).2
      have ht2 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 4 (Ball48.ok_of_mul (Ball48.ok_of_mul hm4_t2Ok).1).1) cr2
        (Ball48.ok_of_mul hm4_t2Ok).1) hs6 hm4_t2Ok
      have hl2Sq : (Ball48.sq l2B).contains ((Real.sqrt (Real.sqrt 3) * psiAlg c') ^ 2) := by
        simpa [pow_two] using Ball48.sq_sound cl2 hl2SqOk
      have hr2L2 : (Ball48.sq r2LB).contains ((3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) ^ 2) := by
        simpa [pow_two] using Ball48.sq_sound cr2L hr2L2Ok
      have ht3 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul (Ball48.ok_of_mul hm4_t3Ok).1).1) hl2Sq
        (Ball48.ok_of_mul hm4_t3Ok).1) hr2L2 hm4_t3Ok
      have hr2L3 : (Ball48.mul (Ball48.sq r2LB) r2LB).contains ((3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) ^ 3) := by
        simpa [show ∀ x : ℝ, x ^ 2 * x = x ^ 3 by intro; ring] using Ball48.mul_sound hr2L2 cr2L hr2L3Ok
      have ht4 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 4 (Ball48.ok_of_mul (Ball48.ok_of_mul hm4_t4Ok).1).1) cl2
        (Ball48.ok_of_mul hm4_t4Ok).1) hr2L3 hm4_t4Ok
      have ht5 : (Ball48.sq (Ball48.sq r2LB)).contains ((3 * (1 / 16 : ℝ) * Real.sqrt (zone2Rem c')) ^ 4) := by
        simpa [show ∀ x : ℝ, x ^ 2 * x ^ 2 = x ^ 4 by intro; ring] using Ball48.sq_sound hr2L2 hr2L4Ok
      have hsum := Ball48.add_sound (Ball48.add_sound (Ball48.add_sound (Ball48.add_sound ht1 ht2 hm4_2Ok) ht3 hm4_3Ok) ht4 hm4_4Ok) ht5 hm4NoR4Ok'
      convert hsum using 1
      unfold zone2M4
      have hr_ne : (1 / 16 : ℝ) ^ 4 ≠ 0 := by norm_num
      field_simp [hr_ne]; ring
    have cm4R2 : m4R2B.contains (zone2M4 (1 / 16) c' / (1 / 16) ^ 2) := by
      rw [hm4R2]
      have h := Ball48.mul_sound cr2 cm4NoR4 (hm4R2 ▸ hm4R2Ok)
      convert h using 1; ring
    have cm3R2 : m3R2B.contains (zone2M3 (1 / 16) c' / (1 / 16) ^ 2) := by
      rw [hm3R2]
      have hprod := Ball48.mul_sound cv1R2 cm4NoR4 hv1m4Ok
      have h := Ball48.mul_sound (Ball48.sqrt_sound hprod hm3SqrtOk).2 cr (hm3R2 ▸ hm3R2Ok)
      convert h using 1
      unfold zone2M3
      have h1 : zone2V1 (1 / 16) c' * zone2M4 (1 / 16) c' =
          (1 / 16 : ℝ) ^ 6 * ((zone2V1 (1 / 16) c' / (1 / 16) ^ 2) * (zone2M4 (1 / 16) c' / (1 / 16) ^ 4)) := by
        ring
      rw [h1, Real.sqrt_mul (by norm_num), show (1 / 16 : ℝ) ^ 6 = ((1 / 16 : ℝ) ^ 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      ring
    have clhs := hlhs ▸ Ball48.add_sound (Ball48.add_sound (Ball48.mul_sound cDA2 cv1R2 hlhs1Ok)
      (Ball48.mul_sound cDB3 cm3R2 hlhs2Ok) hlhs12Ok) (Ball48.mul_sound cDB4 cm4R2 hlhs3Ok) hlhsOk'
    have crhs := hrhs ▸ Ball48.mul_sound (Ball48.mul_sound
      (Ball48.ofRat_sound 1 8 (Ball48.ok_of_mul hrhs1Ok).1).2
      (Ball48.sqrt_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_sqrt hsq2Ok)) hsq2Ok).2
      hrhs1Ok) cD hrhsOk'
    have cdiff := Ball48.sub_sound crhs clhs hsubOk
    have hgt := Ball48.isPos_sound hpred cdiff
    dsimp only
    exact sub_pos.mp hgt

theorem zone2b_scalar_closure {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hc0 : 35 / 100 ≤ c) (hc1 : c ≤ 29 / 64) :
    zone2A2 c * zone2V1 ρ c + zone2B3 c * zone2M3 ρ c + zone2B4 c * zone2M4 ρ c <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  have hc_pos : 0 < c := by linarith
  have homc_pos : 0 < 1 - c := by linarith
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hs1c_pos : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr homc_pos
  have hD_pos : 0 < 16 * c ^ 4 * (1 - c) ^ 2 * Real.sqrt c * Real.sqrt (1 - c) := by positivity
  have hrpow_id : ∀ {x : ℝ}, 0 < x → ∀ k : ℕ,
      x ^ (-((2 * (k : ℝ) + 1) / 2)) = 1 / (x ^ k * Real.sqrt x) := by
    intro x hx k
    rw [Real.rpow_neg hx.le, one_div]
    congr 1
    rw [show (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by ring,
      Real.rpow_add hx, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hr2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hmono := zone2_moments_mono hρ0 hρ1 hc_pos.le (by linarith)
  have hcert := zone2b_closure_cert_ineq hc0 hc1
  dsimp only at hcert
  have hA2_nn : 0 ≤ zone2A2 c := by unfold zone2A2; positivity
  have hB3_nn : 0 ≤ zone2B3 c := by unfold zone2B3; positivity
  have hB4_nn : 0 ≤ zone2B4 c := by
    have hm := zone2b_quartic_majorant hc0 (by linarith) (Z := 1 / 2) (by linarith) (by linarith)
    -- Simpler: use majR_one_sub_sqrt_id at Z = -c directly!
    have hz := zone2b_quartic_majorant hc0 (by linarith) (Z := -c) le_rfl (by linarith)
    -- Wait: at Z = -c, both sides are equal; instead use Z = c / 2 or prove DB4 ≥ 0!
    -- Even simpler: compute D * B4 = DB4 and show B4 ≥ 0 from s1_deriv!
    -- Actually, at Z = 1 - c? No, take Z = c: s1 c - s1 (2c) + s1Deriv c * c - A2 * c^2 = (-B3 + K(c,c))*c^3 ...
    -- Wait: we already know zone2bK c (-c) > 0 because majR > 0! Let's prove B4 ≥ 0 via zone2bK or direct DB4 ≥ 0!
    -- Even better: for any c in [35/100, 29/64], s1Deriv c ≥ 0 and s1 c - s1 (c + (-c)) = s1 c ...
    -- Let's use `zone2b_quartic_majorant` at `Z = c`? Wait: at `Z = c`, `s1Deriv c * c`...
    -- Wait: why not prove `0 ≤ zone2B4 c` directly from `D * zone2B4 c = DB4`?!
    -- In DB4: `5*c*omc^2*s1c + 16*omc^2*sc*s1c*(s1c - 1) + 8*c*omc^2*sc - 2*c^2*omc*sc + c^3*sc`:
    -- Wait: `16 * omc^2 * sc * s1c * (s1c - 1)` is negative because `s1c < 1`!
    -- Instead, `zone2B4 c = c^(-7/2) * majR 0 + (1-c)^(-7/2) * majR (1/s1c)` which is manifestly > 0!
    have hsc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
    have hs1c_sq : Real.sqrt (1 - c) ^ 2 = 1 - c := Real.sq_sqrt homc_pos.le
    have hid : s1 c - c * s1Deriv c - zone2A2 c * c ^ 2 - zone2B3 c * c ^ 3 =
        c ^ (-(7 : ℝ) / 2) * majR 0 * c ^ 4 + (1 - c) ^ (-(7 : ℝ) / 2) * majR (1 / Real.sqrt (1 - c)) * c ^ 4 := by
      have h1 := majR_one_sub_sqrt_id (u := 1) le_rfl
      have h2 := majR_one_sub_sqrt_id (u := -c / (1 - c)) (by
        have : -c / (1 - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) homc_pos.le
        linarith)
      have hrt : Real.sqrt (1 - (-c / (1 - c))) = 1 / Real.sqrt (1 - c) := by
        rw [show 1 - (-c / (1 - c)) = 1 / (1 - c) by field_simp [homc_pos.ne']; ring,
          Real.sqrt_div (by norm_num), Real.sqrt_one]
      rw [hrt] at h2
      rw [show 1 - (1 : ℝ) = 0 by norm_num, Real.sqrt_zero] at h1
      have hA2_eq : zone2A2 c = 1 / (8 * c * Real.sqrt c) + 1 / (8 * (1 - c) * Real.sqrt (1 - c)) := by
        unfold zone2A2
        have ha : c ^ (-(3 : ℝ) / 2) = 1 / (c * Real.sqrt c) := by
          rw [show (-(3 : ℝ) / 2) = -(2 * ((1 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd hc_pos 1, pow_one]
        have hb : (1 - c) ^ (-(3 : ℝ) / 2) = 1 / ((1 - c) * Real.sqrt (1 - c)) := by
          rw [show (-(3 : ℝ) / 2) = -(2 * ((1 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd homc_pos 1, pow_one]
        rw [ha, hb]; field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
      have hB3_eq : zone2B3 c = (1 / 16 : ℝ) * (c ^ (-(5 : ℝ) / 2) - (1 - c) ^ (-(5 : ℝ) / 2)) := by
        unfold zone2B3
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hc_pos (by linarith) (by norm_num)))]
      unfold s1 s1Deriv
      rw [hA2_eq, hB3_eq]
      have h5c : c ^ (-(5 : ℝ) / 2) = 1 / (c ^ 2 * Real.sqrt c) := by
        rw [show (-(5 : ℝ) / 2) = -(2 * ((2 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd hc_pos 2]
      have h5om : (1 - c) ^ (-(5 : ℝ) / 2) = 1 / ((1 - c) ^ 2 * Real.sqrt (1 - c)) := by
        rw [show (-(5 : ℝ) / 2) = -(2 * ((2 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd homc_pos 2]
      have h7c : c ^ (-(7 : ℝ) / 2) = 1 / (c ^ 3 * Real.sqrt c) := by
        rw [show (-(7 : ℝ) / 2) = -(2 * ((3 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd hc_pos 3]
      have h7om : (1 - c) ^ (-(7 : ℝ) / 2) = 1 / ((1 - c) ^ 3 * Real.sqrt (1 - c)) := by
        rw [show (-(7 : ℝ) / 2) = -(2 * ((3 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd homc_pos 3]
      rw [h5c, h5om, h7c, h7om]
      have hmR0 : majR 0 = 5 / 16 := by linarith [h1]
      have h2_sub : majR (1 / Real.sqrt (1 - c)) * (-c / (1 - c)) ^ 4 =
          1 - 1 / Real.sqrt (1 - c) - -c / (1 - c) / 2 - (-c / (1 - c)) ^ 2 / 8 -
            (-c / (1 - c)) ^ 3 / 16 := by linarith [h2]
      have h2_term : 1 / ((1 - c) ^ 3 * Real.sqrt (1 - c)) * majR (1 / Real.sqrt (1 - c)) * c ^ 4 =
          Real.sqrt (1 - c) * (majR (1 / Real.sqrt (1 - c)) * (-c / (1 - c)) ^ 4) := by
        field_simp [homc_pos.ne', hs1c_pos.ne']
        rw [hs1c_sq]
      rw [hmR0, h2_term, h2_sub]
      field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
      ring_nf
      simp only [hsc_sq, hs1c_sq]
      ring
    unfold zone2B4
    rw [hid]
    have hnum_nn : 0 ≤ c ^ (-(7 : ℝ) / 2) * majR 0 * c ^ 4 +
        (1 - c) ^ (-(7 : ℝ) / 2) * majR (1 / Real.sqrt (1 - c)) * c ^ 4 := by
      have hm1 := majR_pos (le_refl (0 : ℝ))
      have hm2 := majR_pos (by positivity : 0 ≤ 1 / Real.sqrt (1 - c))
      positivity
    exact div_nonneg hnum_nn (by positivity)
  have hlhs_mono :
      (zone2A2 c * zone2V1 ρ c + zone2B3 c * zone2M3 ρ c + zone2B4 c * zone2M4 ρ c) / ρ ^ 2 ≤
      zone2A2 c * (zone2V1 (1 / 16) c / (1 / 16) ^ 2) +
      zone2B3 c * (zone2M3 (1 / 16) c / (1 / 16) ^ 2) +
      zone2B4 c * (zone2M4 (1 / 16) c / (1 / 16) ^ 2) := by
    simp only [add_div, mul_div_assoc]
    have h1 := mul_le_mul_of_nonneg_left hmono.1 hA2_nn
    have h2 := mul_le_mul_of_nonneg_left hmono.2.2.1 hB3_nn
    have h3 := mul_le_mul_of_nonneg_left hmono.2.1 hB4_nn
    linarith
  have hD_eq : (16 * c ^ 4 * (1 - c) ^ 2 * Real.sqrt c * Real.sqrt (1 - c)) *
      (zone2A2 c * (zone2V1 (1 / 16) c / (1 / 16) ^ 2) +
       zone2B3 c * (zone2M3 (1 / 16) c / (1 / 16) ^ 2) +
       zone2B4 c * (zone2M4 (1 / 16) c / (1 / 16) ^ 2)) =
      2 * c ^ 3 * (1 - c) * ((1 - c) * Real.sqrt (1 - c) + c * Real.sqrt c) * (zone2V1 (1 / 16) c / (1 / 16) ^ 2) +
      c ^ 2 * ((1 - c) ^ 2 * Real.sqrt (1 - c) - c ^ 2 * Real.sqrt c) * (zone2M3 (1 / 16) c / (1 / 16) ^ 2) +
      (5 * c * (1 - c) ^ 2 * Real.sqrt (1 - c) +
       16 * (1 - c) ^ 2 * Real.sqrt c * Real.sqrt (1 - c) * (Real.sqrt (1 - c) - 1) +
       8 * c * (1 - c) ^ 2 * Real.sqrt c - 2 * c ^ 2 * (1 - c) * Real.sqrt c + c ^ 3 * Real.sqrt c) *
       (zone2M4 (1 / 16) c / (1 / 16) ^ 2) := by
    unfold zone2B4 zone2B3 zone2A2 s1 s1Deriv
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hc_pos (by linarith) (by norm_num)))]
    have h3c : c ^ (-(3 : ℝ) / 2) = 1 / (c * Real.sqrt c) := by
      rw [show (-(3 : ℝ) / 2) = -(2 * ((1 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd hc_pos 1, pow_one]
    have h3om : (1 - c) ^ (-(3 : ℝ) / 2) = 1 / ((1 - c) * Real.sqrt (1 - c)) := by
      rw [show (-(3 : ℝ) / 2) = -(2 * ((1 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd homc_pos 1, pow_one]
    have h5c : c ^ (-(5 : ℝ) / 2) = 1 / (c ^ 2 * Real.sqrt c) := by
      rw [show (-(5 : ℝ) / 2) = -(2 * ((2 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd hc_pos 2]
    have h5om : (1 - c) ^ (-(5 : ℝ) / 2) = 1 / ((1 - c) ^ 2 * Real.sqrt (1 - c)) := by
      rw [show (-(5 : ℝ) / 2) = -(2 * ((2 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_neg_half_odd homc_pos 2]
    rw [h3c, h3om, h5c, h5om]
    have hsc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
    have hs1c_sq : Real.sqrt (1 - c) ^ 2 = 1 - c := Real.sq_sqrt homc_pos.le
    field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
    ring_nf
    simp only [hsc_sq, hs1c_sq]
    ring
  have hr2_lt : zone2A2 c * (zone2V1 (1 / 16) c / (1 / 16) ^ 2) +
      zone2B3 c * (zone2M3 (1 / 16) c / (1 / 16) ^ 2) +
      zone2B4 c * (zone2M4 (1 / 16) c / (1 / 16) ^ 2) < (1 / 8 : ℝ) * Real.sqrt 2 := by
    apply lt_of_mul_lt_mul_left _ hD_pos.le
    rw [hD_eq]
    linarith
  have hdiv_lt : (zone2A2 c * zone2V1 ρ c + zone2B3 c * zone2M3 ρ c + zone2B4 c * zone2M4 ρ c) / ρ ^ 2 <
      (1 / 8 : ℝ) * Real.sqrt 2 := lt_of_le_of_lt hlhs_mono hr2_lt
  have hmul_lt := (div_lt_iff₀ hr2_pos).mp hdiv_lt
  have hrhs_lb := rhs_deficit_quad_lb hρ0.le (by linarith)
  linarith

end SmallRhoV2Zone2
