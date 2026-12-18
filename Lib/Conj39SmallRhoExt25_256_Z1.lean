/-
  Milestone C6-Z1: Zone 1 (`0 < c ≤ 533/10000`) Extension for `0 < ρ ≤ 25/256`.

  Mirrors `Conj39SmallRhoExt5_64_Z1` on `0 < ρ ≤ 25/256` (`ρ^2 ≤ 625/65536`)
  using the pre-built `decide +kernel` certificates in `Lib.Conj39SmallRhoExt25_256Cert`.
-/

import Lib.SmallRhoV2Core
import Lib.Conj39SmallRhoExt25_256Cert

namespace Conj39SmallRhoExt25_256_Z1

open QStab MflKernelCert MflRegimeCertSound SmallRhoV2Log SmallRhoV2F2Bellman
  SmallRhoV2Bellman SmallRhoV2HC SmallRhoV2Zone2

/-! ## 0. Bridges to `MflConj39SmallRhoExt25_256Cert` -/

private lemma ext_ballOfInterval_sound {loNum : Int} {loDen : Nat} {hiNum : Int} {hiDen : Nat}
    {x : ℝ} (hok : (MflConj39SmallRhoExt25_256Cert.ballOfInterval loNum loDen hiNum hiDen).ok = true)
    (hxlo : (loNum : ℝ) / (loDen : ℝ) ≤ x) (hxhi : x ≤ (hiNum : ℝ) / (hiDen : ℝ)) :
    (MflConj39SmallRhoExt25_256Cert.ballOfInterval loNum loDen hiNum hiDen).contains x := by
  change (MflConj39SmallRhoV2Cert.ballOfInterval loNum loDen hiNum hiDen).ok = true at hok
  exact smallRho_ballOfInterval_sound hok hxlo hxhi

private lemma ext_psiAlgBall_sound {b : Ball48} {c : ℝ}
    (hc0 : 0 ≤ c) (hc12 : c ≤ 1 / 2) (hc : b.contains c)
    (hok : (MflConj39SmallRhoExt25_256Cert.psiAlgBall b).ok = true) :
    (MflConj39SmallRhoExt25_256Cert.psiAlgBall b).contains (psiAlg c) := by
  change (MflConj39SmallRhoV2Cert.psiAlgBall b).ok = true at hok
  exact psiAlgBall_sound hc0 hc12 hc hok

/-! ## 1. General Calculus & Power Helpers -/

private lemma nonneg_on_Ico_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hf0 : 0 ≤ f a)
    (hd : ∀ x ∈ Set.Ico a b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Ico a b, 0 ≤ f' x) :
    ∀ x ∈ Set.Ico a b, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Icc a x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a x)
    · intro t ht
      exact (hd t ⟨ht.1, lt_of_le_of_lt ht.2 hx.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      have hti := interior_subset ht
      exact (hd t ⟨hti.1, lt_of_le_of_lt hti.2 hx.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      have hti := interior_subset ht
      rw [(hd t ⟨hti.1, lt_of_le_of_lt hti.2 hx.2⟩).deriv]
      exact hnonneg t ⟨hti.1, lt_of_le_of_lt hti.2 hx.2⟩
  have hax := hmono (Set.left_mem_Icc.mpr hx.1) (Set.right_mem_Icc.mpr hx.1) hx.1
  linarith

private lemma nonpos_on_Ico_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf0 : f a ≤ 0)
    (hd : ∀ x ∈ Set.Ico a b, HasDerivAt f (f' x) x)
    (hnonpos : ∀ x ∈ Set.Ico a b, f' x ≤ 0) :
    ∀ x ∈ Set.Ico a b, f x ≤ 0 := by
  have h := nonneg_on_Ico_of_deriv_nonneg hab (f := fun x => -f x) (f' := fun x => -f' x)
    (by linarith) (fun x hx => (hd x hx).neg) (fun x hx => by linarith [hnonpos x hx])
  intro x hx
  linarith [h x hx]

private lemma nonneg_on_Icc_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hf0 : 0 ≤ f a)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) :
    ∀ x ∈ Set.Icc a b, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Icc a x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a x)
    · intro t ht
      exact (hd t ⟨ht.1, le_trans ht.2 hx.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      have hti := interior_subset ht
      exact (hd t ⟨hti.1, le_trans hti.2 hx.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      have hti := interior_subset ht
      rw [(hd t ⟨hti.1, le_trans hti.2 hx.2⟩).deriv]
      exact hnonneg t ⟨hti.1, le_trans hti.2 hx.2⟩
  have hax := hmono (Set.left_mem_Icc.mpr hx.1) (Set.right_mem_Icc.mpr hx.1) hx.1
  linarith

private lemma nonneg_on_Ici_of_deriv_nonneg {f f' : ℝ → ℝ} {a : ℝ}
    (hf0 : 0 ≤ f a)
    (hd : ∀ x ∈ Set.Ici a, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Ici a, 0 ≤ f' x) :
    ∀ x ∈ Set.Ici a, 0 ≤ f x := by
  intro x hx
  exact nonneg_on_Icc_of_deriv_nonneg hx hf0
    (fun t ht => hd t ht.1) (fun t ht => hnonneg t ht.1) x ⟨hx, le_rfl⟩

private lemma hd_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x :=
  ((hasDerivAt_id' x).neg.exp).congr_deriv (by dsimp; ring)

private lemma hd_const_add_id (c x : ℝ) :
    HasDerivAt (fun t : ℝ => c + t) 1 x :=
  (hasDerivAt_id' x).const_add c

private lemma hd_one_add_rpow {a x : ℝ} (hx : 1 + x ≠ 0) :
    HasDerivAt (fun y : ℝ => (1 + y) ^ a) (a * (1 + x) ^ (a - 1)) x :=
  (((hasDerivAt_id' x).const_add 1).rpow_const (Or.inl hx)).congr_deriv (by ring)

private lemma hd_one_sub_rpow {a x : ℝ} (hx : 1 - x ≠ 0) :
    HasDerivAt (fun y : ℝ => (1 - y) ^ a) (-a * (1 - x) ^ (a - 1)) x := by
  have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
    ((hasDerivAt_id' x).const_sub (1 : ℝ)).congr_deriv (by ring)
  exact (hb.rpow_const (Or.inl hx)).congr_deriv (by ring)

private lemma one_sub_exp_neg_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    1 - Real.exp (-u) ≤ u - u ^ 2 / 2 + u ^ 3 / 6 := by
  let g3 : ℝ → ℝ := fun x => 1 - Real.exp (-x)
  let g2 : ℝ → ℝ := fun x => -1 + x + Real.exp (-x)
  let g1 : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  let g0 : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 6 - (1 - Real.exp (-x))
  have hg3 : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g3 x := by
    intro x hx
    dsimp [g3]
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    linarith
  have hd2 : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g2 (g3 x) x := by
    intro x _
    exact ((hd_const_add_id (-1 : ℝ) x).add (hd_exp_neg x)).congr_deriv (by dsimp [g3]; ring)
  have hg2 : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g2 x :=
    nonneg_on_Ici_of_deriv_nonneg (by dsimp [g2]; norm_num) hd2 hg3
  have hd1 : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g1 (g2 x) x := by
    intro x _
    have hexp := hd_exp_neg x
    have hpoly : HasDerivAt (fun t => 1 - t + t ^ 2 / 2) (-1 + x) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
        ((hasDerivAt_id' x).const_sub (1 : ℝ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (2 * x / 2) x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
      exact (h1.add h2).congr_deriv (by ring)
    exact (hpoly.sub hexp).congr_deriv (by dsimp [g2]; ring)
  have hg1 : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g1 x :=
    nonneg_on_Ici_of_deriv_nonneg (by dsimp [g1]; norm_num) hd1 hg2
  have hd0 : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g0 (g1 x) x := by
    intro x _
    have hexp := hd_exp_neg x
    have hpoly : HasDerivAt (fun t => t - t ^ 2 / 2 + t ^ 3 / 6) (1 - x + x ^ 2 / 2) x := by
      have h1 := (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)
      have h2 := (hasDerivAt_pow 3 x).div_const 6
      exact (h1.add h2).congr_deriv (by ring)
    have hrhs : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-x)) x :=
      (hexp.const_sub (1 : ℝ)).congr_deriv (by ring)
    exact (hpoly.sub hrhs).congr_deriv (by dsimp [g1])
  have hg0 := nonneg_on_Ici_of_deriv_nonneg (by dsimp [g0]; norm_num) hd0 hg1 u hu
  dsimp [g0] at hg0
  linarith

private lemma rhs_deficit_quartic_lb {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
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
  have hsqrt_u : 2 * Real.sqrt (1 - u) ≤ p1 := by
    have hsq : (2 * Real.sqrt (1 - u)) ^ 2 = 4 * (1 - u) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
    calc 2 * Real.sqrt (1 - u)
        = Real.sqrt ((2 * Real.sqrt (1 - u)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ = Real.sqrt (4 * (1 - u)) := by rw [hsq]
      _ ≤ Real.sqrt (p1 ^ 2) := Real.sqrt_le_sqrt hp2
      _ = p1 := Real.sqrt_sq hp1_nn
  have hsum_sq : (Real.sqrt (1 - ρ) + Real.sqrt (1 + ρ)) ^ 2 ≤ q ^ 2 := by
    have h1m : Real.sqrt (1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
    have h1p : Real.sqrt (1 + ρ) ^ 2 = 1 + ρ := Real.sq_sqrt (by linarith)
    have hm : Real.sqrt (1 - ρ) * Real.sqrt (1 + ρ) = Real.sqrt (1 - u) := by
      rw [← Real.sqrt_mul (by linarith)]
      congr 1; dsimp [u]; ring
    have heq : (Real.sqrt (1 - ρ) + Real.sqrt (1 + ρ)) ^ 2 = 2 + 2 * Real.sqrt (1 - u) := by
      nlinarith [h1m, h1p, hm]
    rw [heq]
    dsimp [p1] at hsqrt_u
    linarith
  have hsum_le : Real.sqrt (1 - ρ) + Real.sqrt (1 + ρ) ≤ q := by
    calc Real.sqrt (1 - ρ) + Real.sqrt (1 + ρ)
        = Real.sqrt ((Real.sqrt (1 - ρ) + Real.sqrt (1 + ρ)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (q ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = q := Real.sqrt_sq hq0
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv1 : Real.sqrt ((1 - ρ) / 2) = Real.sqrt (1 - ρ) / Real.sqrt 2 := by
    rw [Real.sqrt_div (by linarith)]
  have hdiv2 : Real.sqrt ((1 + ρ) / 2) = Real.sqrt (1 + ρ) / Real.sqrt 2 := by
    rw [Real.sqrt_div (by linarith)]
  have hqdiv : q / Real.sqrt 2 =
      Real.sqrt 2 - ((1 / 8 : ℝ) * Real.sqrt 2 + (5 / 128 : ℝ) * Real.sqrt 2 * u) * u := by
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

/-! ## 2. Borell Two-Point & n-Cube RHC (`0 < ρ ≤ 25/256`) -/

private lemma zone1_borell_ball_ineq_ext {z r : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 625 / 65536) (hr0 : 0 ≤ r) (hr1 : r ≤ 625 / 65536) :
    12 * (1 - r / 2) * r + 6 * r ^ 2 <
      (1 - r / 2) * (2 - (1 - r / 2)) * (3 - (1 - r / 2)) * (1 + Real.sqrt (1 - z)) ^ 2 := by
  have hpos := MflConj39SmallRhoExt25_256Cert.cert_zone1_borell_uniform
  unfold MflConj39SmallRhoExt25_256Cert.predZone1BorellUniform at hpos
  dsimp only at hpos
  set bz := MflConj39SmallRhoExt25_256Cert.ballOfInterval 0 1 625 65536
  set br := MflConj39SmallRhoExt25_256Cert.ballOfInterval 0 1 625 65536
  set one := Ball48.ofInt 1
  set half := Ball48.ofRat 1 2
  set halfR := Ball48.mul half br
  set pB := Ball48.sub one halfR
  set oneMinusZ := Ball48.sub one bz
  set sqOneMinusZ := Ball48.sqrt oneMinusZ
  set denom := Ball48.add one sqOneMinusZ
  set denomSq := Ball48.sq denom
  set twoSubP := Ball48.sub (Ball48.ofInt 2) pB
  set threeSubP := Ball48.sub (Ball48.ofInt 3) pB
  set lhs1 := Ball48.mul pB twoSubP
  set lhs2 := Ball48.mul lhs1 threeSubP
  set lhs := Ball48.mul lhs2 denomSq
  set r12 := Ball48.mul (Ball48.ofInt 12) pB
  set r12r := Ball48.mul r12 br
  set rSq := Ball48.sq br
  set r6 := Ball48.mul (Ball48.ofInt 6) rSq
  set rhs := Ball48.add r12r r6
  set diff := Ball48.sub lhs rhs
  have hdiffOk := Ball48.ok_of_isPos hpos
  have hlhsOk := (Ball48.ok_of_sub hdiffOk).1
  have hrhsOk := (Ball48.ok_of_sub hdiffOk).2
  have hlhs2Ok := (Ball48.ok_of_mul hlhsOk).1
  have hdenomSqOk := (Ball48.ok_of_mul hlhsOk).2
  have hlhs1Ok := (Ball48.ok_of_mul hlhs2Ok).1
  have h3pOk := (Ball48.ok_of_mul hlhs2Ok).2
  have hpOk := (Ball48.ok_of_mul hlhs1Ok).1
  have h2pOk := (Ball48.ok_of_mul hlhs1Ok).2
  have h1Ok := (Ball48.ok_of_sub hpOk).1
  have hhalfROk := (Ball48.ok_of_sub hpOk).2
  have hhalfOk := (Ball48.ok_of_mul hhalfROk).1
  have hbrOk := (Ball48.ok_of_mul hhalfROk).2
  have hdenomOk := Ball48.ok_of_sq hdenomSqOk
  have hsqOneMinusZOk := (Ball48.ok_of_add hdenomOk).2
  have honeMinusZOk := Ball48.ok_of_sqrt hsqOneMinusZOk
  have hbzOk := (Ball48.ok_of_sub honeMinusZOk).2
  have hr12rOk := (Ball48.ok_of_add hrhsOk).1
  have hr6Ok := (Ball48.ok_of_add hrhsOk).2
  have hr12Ok := (Ball48.ok_of_mul hr12rOk).1
  have hrSqOk := (Ball48.ok_of_mul hr6Ok).2
  have cbz : bz.contains z :=
    ext_ballOfInterval_sound hbzOk (by linarith) (by linarith)
  have cbr : br.contains r :=
    ext_ballOfInterval_sound hbrOk (by linarith) (by linarith)
  have c1 := Ball48.ofInt_sound 1 h1Ok
  have c2 := Ball48.ofInt_sound 2 (Ball48.ok_of_sub h2pOk).1
  have c3 := Ball48.ofInt_sound 3 (Ball48.ok_of_sub h3pOk).1
  have c6 := Ball48.ofInt_sound 6 (Ball48.ok_of_mul hr6Ok).1
  have c12 := Ball48.ofInt_sound 12 (Ball48.ok_of_mul hr12Ok).1
  have chalf : half.contains ((1 : ℝ) / 2) := by
    simpa using (Ball48.ofRat_sound 1 2 hhalfOk).2
  have cp : pB.contains (1 - r / 2) := by
    rw [show (1 : ℝ) - r / 2 = 1 - ((1 : ℝ) / 2) * r by ring]
    exact Ball48.sub_sound c1 (Ball48.mul_sound chalf cbr hhalfROk) hpOk
  have cdenomSq : denomSq.contains ((1 + Real.sqrt (1 - z)) ^ 2) := by
    have h1mz := Ball48.sub_sound c1 cbz honeMinusZOk
    have hsq := (Ball48.sqrt_sound h1mz hsqOneMinusZOk).2
    have hden := Ball48.add_sound c1 hsq hdenomOk
    simpa [pow_two] using Ball48.sq_sound hden hdenomSqOk
  have clhs : lhs.contains
      ((1 - r / 2) * (2 - (1 - r / 2)) * (3 - (1 - r / 2)) * (1 + Real.sqrt (1 - z)) ^ 2) :=
    Ball48.mul_sound
      (Ball48.mul_sound (Ball48.mul_sound cp (Ball48.sub_sound c2 cp h2pOk) hlhs1Ok)
        (Ball48.sub_sound c3 cp h3pOk) hlhs2Ok)
      cdenomSq hlhsOk
  have crhs : rhs.contains (12 * (1 - r / 2) * r + 6 * r ^ 2) := by
    have h12pr := Ball48.mul_sound (Ball48.mul_sound c12 cp hr12Ok) cbr hr12rOk
    have hr2 : rSq.contains (r ^ 2) := by
      rw [pow_two]
      exact Ball48.sq_sound cbr hrSqOk
    have h6r2 : r6.contains (6 * r ^ 2) := by
      rw [show (6 : ℝ) * r ^ 2 = ((6 : ℤ) : ℝ) * r ^ 2 by norm_num]
      exact Ball48.mul_sound c6 hr2 hr6Ok
    exact Ball48.add_sound h12pr h6r2 hrhsOk
  have cdiff := Ball48.sub_sound clhs crhs hdiffOk
  have hgt := Ball48.isPos_sound hpos cdiff
  linarith

private lemma inv_rpow_symm_sum_ge_two {a : ℝ} (ha : 0 < a) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 ≤ (1 + t) ^ (-a) + (1 - t) ^ (-a) := by
  let k : ℝ → ℝ := fun x => (1 + x) ^ (-a) + (1 - x) ^ (-a)
  let k' : ℝ → ℝ := fun x => (-a) * (1 + x) ^ (-a - 1) + a * (1 - x) ^ (-a - 1)
  have hk0 : 0 ≤ k 0 - 2 := by dsimp [k]; norm_num
  have hd : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt (fun y => k y - 2) (k' x) x := by
    intro x hx
    have h1 := hd_one_add_rpow (a := -a) (x := x) (by linarith [hx.1])
    have h2 : HasDerivAt (fun y => (1 - y) ^ (-a)) (a * (1 - x) ^ (-a - 1)) x :=
      (hd_one_sub_rpow (a := -a) (x := x) (by linarith [hx.2])).congr_deriv (by ring)
    exact ((h1.add h2).sub (hasDerivAt_const x (2 : ℝ))).congr_deriv (by dsimp [k']; ring)
  have hnonneg : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ k' x := by
    intro x hx
    dsimp [k']
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have hle : 1 - x ≤ 1 + x := by linarith [hx.1]
    have hrpow : (1 + x) ^ (-a - 1) ≤ (1 - x) ^ (-a - 1) :=
      Real.rpow_le_rpow_of_nonpos h1mx hle (by linarith)
    nlinarith
  have hres := nonneg_on_Ico_of_deriv_nonneg (a := (0 : ℝ)) (b := 1)
    (by norm_num) hk0 hd hnonneg t ⟨ht0, ht1⟩
  dsimp [k] at hres
  linarith

private lemma borell_lhs_ub_ext {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 625 / 65536)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ((1 - t) ^ (1 - r / 2) + (1 + t) ^ (1 - r / 2)) / 2 ≤
      1 - ((1 - r / 2) * r / 4) * t ^ 2 -
        ((1 - r / 2) * (2 - (1 - r / 2)) * (3 - (1 - r / 2)) * r / 48) * t ^ 4 := by
  set p := 1 - r / 2
  set K := p * (2 - p) * (3 - p) * r / 48
  let f : ℝ → ℝ := fun x => ((1 - x) ^ p + (1 + x) ^ p) / 2
  let poly : ℝ → ℝ := fun x => 1 - (p * r / 4) * x ^ 2 - K * x ^ 4
  let φ : ℝ → ℝ := fun x => f x - poly x
  let φ1 : ℝ → ℝ := fun x =>
    (p / 2) * ((1 + x) ^ (p - 1) - (1 - x) ^ (p - 1)) + (p * r / 2) * x + 4 * K * x ^ 3
  let φ2 : ℝ → ℝ := fun x =>
    (p * (p - 1) / 2) * ((1 + x) ^ (p - 2) + (1 - x) ^ (p - 2)) + p * r / 2 + 12 * K * x ^ 2
  let φ3 : ℝ → ℝ := fun x =>
    (p * (p - 1) * (p - 2) / 2) * ((1 + x) ^ (p - 3) - (1 - x) ^ (p - 3)) + 24 * K * x
  let φ4 : ℝ → ℝ := fun x =>
    (p * (p - 1) * (p - 2) * (p - 3) / 2) * ((1 + x) ^ (p - 4) + (1 - x) ^ (p - 4)) + 24 * K
  have hφ4 : ∀ x ∈ Set.Ico (0 : ℝ) 1, φ4 x ≤ 0 := by
    intro x hx
    dsimp [φ4]
    have hp_pos : 0 < p := by dsimp [p]; linarith
    have h2p_pos : 0 < 2 - p := by dsimp [p]; linarith
    have h3p_pos : 0 < 3 - p := by dsimp [p]; linarith
    have ha_pos : 0 < 4 - p := by dsimp [p]; linarith
    have hsum2 : 2 ≤ (1 + x) ^ (p - 4) + (1 - x) ^ (p - 4) := by
      have h := inv_rpow_symm_sum_ge_two ha_pos hx.1 hx.2
      rwa [show -(4 - p) = p - 4 by ring] at h
    have hcoeff : p * (p - 1) * (p - 2) * (p - 3) / 2 =
        -(p * (2 - p) * (3 - p) * r / 4) := by
      dsimp [p]; ring
    have hK24 : 24 * K = p * (2 - p) * (3 - p) * r / 2 := by
      dsimp [K]; ring
    rw [hcoeff, hK24]
    have hfac_nn : 0 ≤ p * (2 - p) * (3 - p) * r / 4 := by positivity
    nlinarith
  have hd3 : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt φ3 (φ4 x) x := by
    intro x hx
    have h1 := (hd_one_add_rpow (a := p - 3) (x := x) (by linarith [hx.1])).congr_deriv
      (by rw [show p - 3 - 1 = p - 4 by ring])
    have h2 := (hd_one_sub_rpow (a := p - 3) (x := x) (by linarith [hx.2])).congr_deriv
      (by rw [show p - 3 - 1 = p - 4 by ring])
    have hlin : HasDerivAt (fun y => 24 * K * y) (24 * K) x :=
      ((hasDerivAt_id' x).const_mul (24 * K)).congr_deriv (by ring)
    exact (((h1.sub h2).const_mul _).add hlin).congr_deriv (by dsimp [φ4]; ring)
  have hφ3 : ∀ x ∈ Set.Ico (0 : ℝ) 1, φ3 x ≤ 0 :=
    nonpos_on_Ico_of_deriv_nonpos (by norm_num) (by dsimp [φ3]; norm_num) hd3 hφ4
  have hd2 : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt φ2 (φ3 x) x := by
    intro x hx
    have h1 := (hd_one_add_rpow (a := p - 2) (x := x) (by linarith [hx.1])).congr_deriv
      (by rw [show p - 2 - 1 = p - 3 by ring])
    have h2 := (hd_one_sub_rpow (a := p - 2) (x := x) (by linarith [hx.2])).congr_deriv
      (by rw [show p - 2 - 1 = p - 3 by ring])
    have hbase := ((h1.add h2).const_mul (p * (p - 1) / 2)).add (hasDerivAt_const x (p * r / 2))
    have hquad := (hasDerivAt_pow 2 x).const_mul (12 * K)
    exact (hbase.add hquad).congr_deriv (by dsimp [φ3]; ring)
  have hφ2 : ∀ x ∈ Set.Ico (0 : ℝ) 1, φ2 x ≤ 0 := by
    apply nonpos_on_Ico_of_deriv_nonpos (by norm_num) _ hd2 hφ3
    dsimp [φ2, p]; norm_num; ring_nf; norm_num
  have hd1 : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt φ1 (φ2 x) x := by
    intro x hx
    have h1 := (hd_one_add_rpow (a := p - 1) (x := x) (by linarith [hx.1])).congr_deriv
      (by rw [show p - 1 - 1 = p - 2 by ring])
    have h2 := (hd_one_sub_rpow (a := p - 1) (x := x) (by linarith [hx.2])).congr_deriv
      (by rw [show p - 1 - 1 = p - 2 by ring])
    have hbase := ((h1.sub h2).const_mul (p / 2)).add ((hasDerivAt_id' x).const_mul (p * r / 2))
    have hcub := (hasDerivAt_pow 3 x).const_mul (4 * K)
    exact (hbase.add hcub).congr_deriv (by dsimp [φ2]; ring)
  have hφ1 : ∀ x ∈ Set.Ico (0 : ℝ) 1, φ1 x ≤ 0 :=
    nonpos_on_Ico_of_deriv_nonpos (by norm_num) (by dsimp [φ1]; norm_num) hd1 hφ2
  have hd0 : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt φ (φ1 x) x := by
    intro x hx
    have h1 := hd_one_add_rpow (a := p) (x := x) (by linarith [hx.1])
    have h2 := hd_one_sub_rpow (a := p) (x := x) (by linarith [hx.2])
    have hf' : HasDerivAt f ((p / 2) * ((1 + x) ^ (p - 1) - (1 - x) ^ (p - 1))) x :=
      (((h2.add h1).div_const 2)).congr_deriv (by ring)
    have hpoly' : HasDerivAt poly (-(p * r / 2) * x - 4 * K * x ^ 3) x := by
      have hp2 := (hasDerivAt_pow 2 x).const_mul (p * r / 4)
      have hp4 := (hasDerivAt_pow 4 x).const_mul K
      exact (((hasDerivAt_const x (1 : ℝ)).sub hp2).sub hp4).congr_deriv (by ring)
    exact (hf'.sub hpoly').congr_deriv (by dsimp [φ1]; ring)
  have hφ : ∀ x ∈ Set.Ico (0 : ℝ) 1, φ x ≤ 0 :=
    nonpos_on_Ico_of_deriv_nonpos (by norm_num) (by dsimp [φ, f, poly]; norm_num) hd0 hφ1
  have ht := hφ t ⟨ht0, ht1⟩
  dsimp [φ, f, poly] at ht
  linarith

private lemma borell_rhs_lb_ext {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 625 / 65536)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    1 - (1 - r / 2) * x - (r / 2) * x ^ 2 ≤ (1 - x) ^ (1 - r / 2) := by
  set p := 1 - r / 2
  let ψ : ℝ → ℝ := fun u => (1 - u) ^ p - (1 - p * u - (r / 2) * u ^ 2)
  let ψ1 : ℝ → ℝ := fun u => -p * (1 - u) ^ (p - 1) + p + r * u
  let ψ2 : ℝ → ℝ := fun u => p * (p - 1) * (1 - u) ^ (p - 2) + r
  have hψ2 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ ψ2 u := by
    intro u hu
    dsimp [ψ2]
    have h1mu : 3 / 4 ≤ 1 - u := by linarith [hu.2]
    have h1mu_pos : 0 < 1 - u := by linarith
    have hp_le : p ≤ 1 := by dsimp [p]; linarith
    have hp_nn : 0 ≤ p := by dsimp [p]; linarith
    have hpow_ge : (1 / 2 : ℝ) ≤ (1 - u) ^ (2 - p) := by
      have h1 : (3 / 4 : ℝ) ^ (2 : ℝ) ≤ (1 - u) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) h1mu (by norm_num)
      have h2 : (1 - u) ^ (2 : ℝ) ≤ (1 - u) ^ (2 - p) :=
        Real.rpow_le_rpow_of_exponent_ge h1mu_pos (by linarith [hu.1]) (by linarith)
      have h3 : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ (2 : ℝ) := by norm_num
      linarith
    have hpow_le : (1 - u) ^ (p - 2) ≤ 2 := by
      have hinv : (1 - u) ^ (p - 2) = ((1 - u) ^ (2 - p))⁻¹ := by
        rw [← Real.rpow_neg h1mu_pos.le]
        congr 1; ring
      rw [hinv, inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    have hp_prod : p * (1 - p) = p * (r / 2) := by dsimp [p]; ring
    have hbound : p * (1 - p) * (1 - u) ^ (p - 2) ≤ r := by
      rw [hp_prod]
      have hpr : p * (r / 2) ≤ r / 2 := by nlinarith
      calc p * (r / 2) * (1 - u) ^ (p - 2)
          ≤ (r / 2) * 2 := mul_le_mul hpr hpow_le (by positivity) (by linarith)
        _ = r := by ring
    linarith [show p * (p - 1) * (1 - u) ^ (p - 2) = -(p * (1 - p) * (1 - u) ^ (p - 2)) by ring]
  have hd1 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt ψ1 (ψ2 u) u := by
    intro u hu
    have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
    have h1 := hd_one_sub_rpow (a := p - 1) (x := u) h1mu_pos.ne'
    have hadd := ((h1.const_mul (-p)).add (hasDerivAt_const u p)).add
      ((hasDerivAt_id' u).const_mul r)
    exact hadd.congr_deriv (by dsimp [ψ2]; ring)
  have hψ1 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ ψ1 u :=
    nonneg_on_Icc_of_deriv_nonneg (by norm_num) (by dsimp [ψ1]; norm_num) hd1 hψ2
  have hd0 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt ψ (ψ1 u) u := by
    intro u hu
    have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
    have h1 := hd_one_sub_rpow (a := p) (x := u) h1mu_pos.ne'
    have hpoly : HasDerivAt (fun y => 1 - p * y - (r / 2) * y ^ 2) (-p - r * u) u := by
      have hlin := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).const_mul p)
      have hsq := (hasDerivAt_pow 2 u).const_mul (r / 2)
      exact (hlin.sub hsq).congr_deriv (by ring)
    exact (h1.sub hpoly).congr_deriv (by dsimp [ψ1]; ring)
  have hψ := nonneg_on_Icc_of_deriv_nonneg (by norm_num) (by dsimp [ψ]; norm_num) hd0 hψ1 x ⟨hx0, hx1⟩
  dsimp [ψ] at hψ
  linarith

private lemma zone1_borell_two_point_half_open_ext {ρ t : ℝ} (_hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ((1 - t) ^ (1 - ρ ^ 2 / 2) + (1 + t) ^ (1 - ρ ^ 2 / 2)) / 2 ≤
      ((1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2) ^ (1 - ρ ^ 2 / 2) := by
  set r := ρ ^ 2
  have hr0 : 0 ≤ r := sq_nonneg ρ
  have hr1 : r ≤ 625 / 65536 := by dsimp [r]; nlinarith
  set z := r * t ^ 2
  have hz0 : 0 ≤ z := by positivity
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith
  have hz1 : z ≤ 625 / 65536 := by dsimp [z]; nlinarith
  have h1mz : 0 < 1 - z := by linarith
  set denom := 1 + Real.sqrt (1 - z)
  have hdenom_ge : 1 < denom := by
    dsimp [denom]
    have : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1mz
    linarith
  have hdenom_pos : 0 < denom := by linarith
  set x := z / (2 * denom)
  have hx_eq : 1 - x = (1 + Real.sqrt (1 - z)) / 2 := by
    have hsq : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt h1mz.le
    dsimp [x, denom]
    field_simp [hdenom_pos.ne']
    nlinarith [hsq]
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 / 4 := by
    dsimp [x]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hdenom_ge, hz1]
  have hub := borell_lhs_ub_ext hr0 hr1 ht0 ht1
  have hlb := borell_rhs_lb_ext hr0 hr1 hx0 hx1
  rw [hx_eq] at hlb
  set p := 1 - r / 2
  have hpx_diff : p * x - p * r / 4 * t ^ 2 = p * r ^ 2 * t ^ 4 / (4 * denom ^ 2) := by
    have hsq : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt h1mz.le
    have hsub : 1 / (2 * denom) - 1 / 4 = z / (4 * denom ^ 2) := by
      field_simp [hdenom_pos.ne']
      nlinarith [hsq, show denom = 1 + Real.sqrt (1 - z) by rfl]
    calc p * x - p * r / 4 * t ^ 2
        = p * z * (1 / (2 * denom) - 1 / 4) := by dsimp [x, z]; ring
      _ = p * z * (z / (4 * denom ^ 2)) := by rw [hsub]
      _ = p * r ^ 2 * t ^ 4 / (4 * denom ^ 2) := by dsimp [z]; ring
  have hrx2 : (r / 2) * x ^ 2 = r ^ 3 * t ^ 4 / (8 * denom ^ 2) := by
    dsimp [x, z]; ring
  have hball := zone1_borell_ball_ineq_ext hz0 hz1 hr0 hr1
  have hdiff_lb : 0 ≤ ((1 - p * x - (r / 2) * x ^ 2) -
      (1 - (p * r / 4) * t ^ 2 - (p * (2 - p) * (3 - p) * r / 48) * t ^ 4)) := by
    have heq : (1 - p * x - (r / 2) * x ^ 2) -
        (1 - (p * r / 4) * t ^ 2 - (p * (2 - p) * (3 - p) * r / 48) * t ^ 4) =
        (r * t ^ 4 / (48 * denom ^ 2)) *
          (p * (2 - p) * (3 - p) * denom ^ 2 - (12 * p * r + 6 * r ^ 2)) := by
      have h1 : (p * r / 4) * t ^ 2 - p * x = -(p * r ^ 2 * t ^ 4 / (4 * denom ^ 2)) := by
        linarith [hpx_diff]
      rw [show (1 - p * x - (r / 2) * x ^ 2) -
          (1 - (p * r / 4) * t ^ 2 - (p * (2 - p) * (3 - p) * r / 48) * t ^ 4) =
          ((p * r / 4) * t ^ 2 - p * x) - (r / 2) * x ^ 2 +
            (p * (2 - p) * (3 - p) * r / 48) * t ^ 4 by ring]
      rw [h1, hrx2]
      field_simp [hdenom_pos.ne']
      ring
    rw [heq]
    have hfac1 : 0 ≤ r * t ^ 4 / (48 * denom ^ 2) := by positivity
    have hfac2 : 0 ≤ p * (2 - p) * (3 - p) * denom ^ 2 - (12 * p * r + 6 * r ^ 2) := by
      dsimp [p, denom] at hball ⊢
      linarith
    exact mul_nonneg hfac1 hfac2
  dsimp [p, r, z] at hub hlb hdiff_lb ⊢
  linarith

theorem zone1_borell_two_point_ext {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) ^ (1 - ρ ^ 2 / 2) + (1 + t) ^ (1 - ρ ^ 2 / 2)) / 2 ≤
      ((1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2) ^ (1 - ρ ^ 2 / 2) := by
  suffices hnonneg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ((1 - s) ^ (1 - ρ ^ 2 / 2) + (1 + s) ^ (1 - ρ ^ 2 / 2)) / 2 ≤
        ((1 + Real.sqrt (1 - ρ ^ 2 * s ^ 2)) / 2) ^ (1 - ρ ^ 2 / 2) by
    rcases le_total 0 t with ht_nn | ht_np
    · exact hnonneg t ht_nn ht1
    · have h := hnonneg (-t) (by linarith) (by linarith)
      have h1 : 1 - (-t) = 1 + t := by ring
      have h2 : 1 + (-t) = 1 - t := by ring
      have h3 : (-t) ^ 2 = t ^ 2 := by ring
      rw [h1, h2, h3] at h
      linarith
  intro s hs0 hs1
  rcases lt_or_eq_of_le hs1 with hs_lt | rfl
  · exact zone1_borell_two_point_half_open_ext hρ0 hρ1 hs0 hs_lt
  · have hp0 : 0 ≤ 1 - ρ ^ 2 / 2 := by nlinarith
    let f : ℝ → ℝ := fun u => ((1 - u) ^ (1 - ρ ^ 2 / 2) + (1 + u) ^ (1 - ρ ^ 2 / 2)) / 2
    let g : ℝ → ℝ := fun u => ((1 + Real.sqrt (1 - ρ ^ 2 * u ^ 2)) / 2) ^ (1 - ρ ^ 2 / 2)
    have hf_cont : Continuous f := by
      apply Continuous.div_const
      exact ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hp0)).add
        ((continuous_const.add continuous_id).rpow_const (fun _ => Or.inr hp0))
    have hg_cont : Continuous g := by
      apply Continuous.rpow_const _ (fun _ => Or.inr hp0)
      apply Continuous.div_const
      exact continuous_const.add
        ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).sqrt)
    let seq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds (1 : ℝ)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [seq] using tendsto_const_nhds.sub h0
    have hseq_le : ∀ n : ℕ, f (seq n) ≤ g (seq n) := by
      intro n
      have hn0 : 0 ≤ seq n := by
        dsimp [seq]
        have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      have hn1 : seq n < 1 := by
        dsimp [seq]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      exact zone1_borell_two_point_half_open_ext hρ0 hρ1 hn0 hn1
    exact le_of_tendsto_of_tendsto' (hf_cont.continuousAt.tendsto.comp hseq_tendsto)
      (hg_cont.continuousAt.tendsto.comp hseq_tendsto) hseq_le

theorem borell_two_point_unnorm_ext {ρ u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let p := 1 - ρ ^ 2 / 2
    let a := ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v
    let b := ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v
    ((u ^ p + v ^ p) / 2) ^ (1 / (2 * p)) ≤ (Real.sqrt a + Real.sqrt b) / 2 := by
  intro p a b
  have hp0 : 0 < p := by dsimp [p]; nlinarith
  have h2p0 : 0 < 2 * p := by linarith
  have ha0 : 0 ≤ a := by dsimp [a]; nlinarith
  have hb0 : 0 ≤ b := by dsimp [b]; nlinarith
  by_cases hm0 : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst hu0; subst hv0
    simp only [Real.zero_rpow hp0.ne', add_zero, zero_div, Real.zero_rpow (one_div_pos.mpr h2p0).ne']
    positivity
  · have huv_pos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm hm0)
    set m : ℝ := (u + v) / 2
    have hm_pos : 0 < m := by positivity
    set t : ℝ := (v - u) / (u + v)
    have ht0 : -1 ≤ t := by
      dsimp [t]
      rw [le_div_iff₀ huv_pos]
      linarith
    have ht1 : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one huv_pos]
      linarith
    have hu_eq : u = m * (1 - t) := by
      dsimp [m, t]; field_simp [huv_pos.ne']; ring
    have hv_eq : v = m * (1 + t) := by
      dsimp [m, t]; field_simp [huv_pos.ne']; ring
    have htwo := zone1_borell_two_point_ext hρ0 hρ1 ht0 ht1
    change ((1 - t) ^ p + (1 + t) ^ p) / 2 ≤ ((1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2) ^ p at htwo
    have hmul := mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hm_pos.le p)
    have hLHS :
        m ^ p * (((1 - t) ^ p + (1 + t) ^ p) / 2) = (u ^ p + v ^ p) / 2 := by
      rw [hu_eq, hv_eq, Real.mul_rpow hm_pos.le (by linarith),
        Real.mul_rpow hm_pos.le (by linarith)]
      ring
    have hab_eq : (Real.sqrt a + Real.sqrt b) / 2 =
        Real.sqrt (m * (1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2) := by
      have hab_prod : a * b = m ^ 2 * (1 - ρ ^ 2 * t ^ 2) := by
        dsimp [a, b, m, t]
        field_simp [huv_pos.ne']
        ring
      have hsum_ab : a + b = 2 * m := by
        dsimp [a, b, m]; ring
      have hrt : Real.sqrt (a * b) = m * Real.sqrt (1 - ρ ^ 2 * t ^ 2) := by
        rw [hab_prod, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm_pos.le]
      have h1mr : 0 ≤ 1 - ρ ^ 2 * t ^ 2 := by
        have ht2 : t ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ⟨ht0, ht1⟩) 2
          simpa [sq_abs] using this
        nlinarith
      have hsq_rhs :
          ((Real.sqrt a + Real.sqrt b) / 2) ^ 2 =
            m * (1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2 := by
        have : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * Real.sqrt (a * b) := by
          rw [add_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb0, mul_assoc, ← Real.sqrt_mul ha0]
          ring
        calc ((Real.sqrt a + Real.sqrt b) / 2) ^ 2
            = (Real.sqrt a + Real.sqrt b) ^ 2 / 4 := by ring
          _ = (2 * m + 2 * (m * Real.sqrt (1 - ρ ^ 2 * t ^ 2))) / 4 := by
            rw [this, hsum_ab, hrt]
          _ = m * (1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2 := by ring
      rw [← hsq_rhs, Real.sqrt_sq (by positivity)]
    have hRHS :
        m ^ p * ((1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2) ^ p =
          ((Real.sqrt a + Real.sqrt b) / 2) ^ (2 * p) := by
      rw [← Real.mul_rpow hm_pos.le (by positivity)]
      have hm_eq : m * ((1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2) =
          ((Real.sqrt a + Real.sqrt b) / 2) ^ 2 := by
        rw [hab_eq, Real.sq_sqrt (by positivity)]; ring
      rw [hm_eq, ← Real.rpow_natCast ((Real.sqrt a + Real.sqrt b) / 2) 2,
        ← Real.rpow_mul (by positivity)]
      congr 1
    rw [hLHS, hRHS] at hmul
    have hrpow := Real.rpow_le_rpow (by positivity) hmul (one_div_nonneg.mpr h2p0.le)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h2p0.ne', Real.rpow_one] at hrpow
    exact hrpow

theorem borell_rhc_rpow_ext {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {h : (Fin n → Bool) → ℝ} (hh : ∀ x, 0 ≤ h x) :
    (E (fun x => h x ^ (1 - ρ ^ 2 / 2))) ^ (1 / (2 - ρ ^ 2)) ≤
      E (fun x => Real.sqrt (T ρ h x)) := by
  set p : ℝ := 1 - ρ ^ 2 / 2
  have hp_eq : 2 * p = 2 - ρ ^ 2 := by dsimp [p]; ring
  have h2p_ge1 : 1 ≤ 2 - ρ ^ 2 := by nlinarith
  have hp0 : 0 < p := by dsimp [p]; nlinarith
  have h2p0 : 0 < 2 * p := by linarith
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  induction n with
  | zero =>
      let c := h (fun _ => false)
      have hc : 0 ≤ c := hh _
      have hE1 : E (fun x => h x ^ p) = c ^ p := by
        have : (fun x => h x ^ p) = fun _ => c ^ p := by
          funext x; congr 1; exact congrArg h (Subsingleton.elim _ _)
        rw [this, E_const]
      have hE2 : E (fun x => Real.sqrt (T ρ h x)) = Real.sqrt c := by
        have hconst : h = fun _ => c := funext fun x => congrArg h (Subsingleton.elim _ _)
        have hT : (fun x => Real.sqrt (T ρ h x)) = fun _ => Real.sqrt c := by
          funext x; rw [hconst, T_const]
        rw [hT, E_const]
      rw [hE1, hE2, ← hp_eq, ← Real.rpow_mul hc, Real.sqrt_eq_rpow]
      apply le_of_eq
      congr 1
      field_simp [hp0.ne']
  | succ n ih =>
      have hhT : ∀ x, 0 ≤ sliceT h x := fun x => hh (Fin.cons true x)
      have hhF : ∀ x, 0 ≤ sliceF h x := fun x => hh (Fin.cons false x)
      have hTT : ∀ x, 0 ≤ T ρ (sliceT h) x := by
        intro x
        unfold T
        exact Finset.sum_nonneg fun y _ => mul_nonneg
          (Finset.prod_nonneg fun _ _ => Compression.kfac_nonneg (by linarith) (by linarith) _ _) (hhT y)
      have hTF : ∀ x, 0 ≤ T ρ (sliceF h) x := by
        intro x
        unfold T
        exact Finset.sum_nonneg fun y _ => mul_nonneg
          (Finset.prod_nonneg fun _ _ => Compression.kfac_nonneg (by linarith) (by linarith) _ _) (hhF y)
      have ihT := ih hhT
      have ihF := ih hhF
      let a : (Fin n → Bool) → ℝ := fun x => Real.sqrt (T ρ (sliceT h) x)
      let b : (Fin n → Bool) → ℝ := fun x => Real.sqrt (T ρ (sliceF h) x)
      have ha_nn : ∀ x, 0 ≤ a x := fun _ => Real.sqrt_nonneg _
      have hb_nn : ∀ x, 0 ≤ b x := fun _ => Real.sqrt_nonneg _
      have hsplit_RHS :
          E (fun x => Real.sqrt (T ρ h x)) =
            E (fun x =>
              (Real.sqrt (((1 + ρ) / 2) * T ρ (sliceT h) x + ((1 - ρ) / 2) * T ρ (sliceF h) x) +
               Real.sqrt (((1 - ρ) / 2) * T ρ (sliceT h) x + ((1 + ρ) / 2) * T ρ (sliceF h) x)) / 2) := by
        rw [E_eq_half_slices]
        have h1 : sliceT (fun y => Real.sqrt (T ρ h y)) =
            fun x => Real.sqrt (((1 + ρ) / 2) * T ρ (sliceT h) x + ((1 - ρ) / 2) * T ρ (sliceF h) x) := by
          funext x; unfold sliceT; dsimp only; rw [T_cons_eq]; simp [kfac]; rfl
        have h2 : sliceF (fun y => Real.sqrt (T ρ h y)) =
            fun x => Real.sqrt (((1 - ρ) / 2) * T ρ (sliceT h) x + ((1 + ρ) / 2) * T ρ (sliceF h) x) := by
          funext x; unfold sliceF; dsimp only; rw [T_cons_eq]; simp [kfac]; rfl
        rw [h1, h2]
        have havg :
            ∀ u v : (Fin n → Bool) → ℝ,
              (E u + E v) / 2 = E (fun x => (u x + v x) / 2) := by
          intro u v
          have : (fun x => (u x + v x) / 2) = fun x => (1 / 2 : ℝ) * u x + (1 / 2 : ℝ) * v x := by
            funext x; ring
          rw [this, E_add, E_smul, E_smul]; ring
        rw [havg]
      have hpt :
          ∀ x,
            ((a x ^ (2 * p) + b x ^ (2 * p)) / 2) ^ (1 / (2 * p)) ≤
              (Real.sqrt (((1 + ρ) / 2) * T ρ (sliceT h) x + ((1 - ρ) / 2) * T ρ (sliceF h) x) +
               Real.sqrt (((1 - ρ) / 2) * T ρ (sliceT h) x + ((1 + ρ) / 2) * T ρ (sliceF h) x)) / 2 := by
        intro x
        have ha_pow : a x ^ (2 * p) = (T ρ (sliceT h) x) ^ p := by
          dsimp [a]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hTT x)]
          congr 1; ring
        have hb_pow : b x ^ (2 * p) = (T ρ (sliceF h) x) ^ p := by
          dsimp [b]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hTF x)]
          congr 1; ring
        rw [ha_pow, hb_pow]
        exact borell_two_point_unnorm_ext hρ0 hρ1 (hTT x) (hTF x)
      have h2p_ge1' : 1 ≤ 2 * p := hp_eq ▸ h2p_ge1
      have hmink := minkowski_pair_expect h2p_ge1' ha_nn hb_nn
      have hET_nn : 0 ≤ E (fun x => sliceT h x ^ p) := by
        rw [← E_const (ι := Fin n) 0]
        exact E_mono fun x => Real.rpow_nonneg (hhT x) p
      have hEF_nn : 0 ≤ E (fun x => sliceF h x ^ p) := by
        rw [← E_const (ι := Fin n) 0]
        exact E_mono fun x => Real.rpow_nonneg (hhF x) p
      have hEa_pow : E (fun x => sliceT h x ^ p) ≤ E a ^ (2 * p) := by
        rw [← hp_eq] at ihT
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hET_nn _) ihT h2p0.le
        rwa [← Real.rpow_mul hET_nn, one_div_mul_cancel h2p0.ne', Real.rpow_one] at hpow
      have hEb_pow : E (fun x => sliceF h x ^ p) ≤ E b ^ (2 * p) := by
        rw [← hp_eq] at ihF
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hEF_nn _) ihF h2p0.le
        rwa [← Real.rpow_mul hEF_nn, one_div_mul_cancel h2p0.ne', Real.rpow_one] at hpow
      have hLHS_eq :
          E (fun x => h x ^ p) =
            (E (fun x => sliceT h x ^ p) + E (fun x => sliceF h x ^ p)) / 2 :=
        E_eq_half_slices (fun x => h x ^ p)
      have hpow_le :
          ((E (fun x => sliceT h x ^ p) + E (fun x => sliceF h x ^ p)) / 2) ^ (1 / (2 * p)) ≤
            ((E a ^ (2 * p) + E b ^ (2 * p)) / 2) ^ (1 / (2 * p)) := by
        apply Real.rpow_le_rpow (by positivity) _ (one_div_nonneg.mpr h2p0.le)
        linarith
      rw [hsplit_RHS, ← hp_eq, hLHS_eq]
      exact hpow_le.trans (hmink.trans (E_mono hpt))

theorem borell_rhc_sqrt_zeroOne_ext {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) :
    (E g) ^ (1 / (2 - ρ ^ 2)) ≤ E (fun x => Real.sqrt (T ρ g x)) := by
  have hg_nn : ∀ x, 0 ≤ g x := fun x => (isUnitInterval_of_isZeroOne hg x).1
  have h := borell_rhc_rpow_ext hρ0 hρ1 hg_nn
  have heq : (fun x => g x ^ (1 - ρ ^ 2 / 2)) = g := by
    funext x
    have hp0 : 0 < 1 - ρ ^ 2 / 2 := by nlinarith
    rcases hg x with hx | hx
    · rw [hx, Real.zero_rpow hp0.ne']
    · rw [hx, Real.one_rpow]
  rwa [heq] at h

theorem borell_rhc_sqrt_deficit_ext {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (hc0 : 0 < E g) :
    Real.sqrt (E g) - E (fun x => Real.sqrt (T ρ g x)) ≤
      Real.sqrt (E g) * (1 - (E g) ^ (ρ ^ 2 / (2 * (2 - ρ ^ 2)))) := by
  have hrhc := borell_rhc_sqrt_zeroOne_ext hρ0 hρ1 hg
  have hexp : 1 / (2 - ρ ^ 2) = (1 / 2 : ℝ) + ρ ^ 2 / (2 * (2 - ρ ^ 2)) := by
    have hden : 2 - ρ ^ 2 ≠ 0 := by nlinarith
    field_simp [hden]
    ring
  have hfac :
      (E g) ^ (1 / (2 - ρ ^ 2)) =
        Real.sqrt (E g) * (E g) ^ (ρ ^ 2 / (2 * (2 - ρ ^ 2))) := by
    rw [hexp, Real.rpow_add hc0, ← Real.sqrt_eq_rpow]
  rw [hfac] at hrhc
  linarith

/-! ## 3. Log and Monotonicity Helpers for Zone 1 Closures -/

private lemma real_log_10000_533_lt : Real.log (10000 / 533) < 2931819 / 1000000 := by
  have hb2 := (logSeriesDiff_bounds 9 (y := (1 : ℝ) / 3) (by norm_num) (by norm_num)).2
  have harg2 : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  have hsum2 : 2 * ∑ k ∈ Finset.range 9, ((1 : ℝ) / 3) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) =
      ((((((((((2 : ℝ) / 3 + (2 : ℝ) / 81) + (2 : ℝ) / 1215) + (2 : ℝ) / 15309) +
        (2 : ℝ) / 177147) + (2 : ℝ) / 1948617) + (2 : ℝ) / 20726199) +
        (2 : ℝ) / 215233605) + (2 : ℝ) / 2195382771)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  unfold logSeriesDiff at hb2
  rw [harg2, hsum2] at hb2
  have hln2_ub : Real.log 2 ≤
      ((((((((((2 : ℝ) / 3 + (2 : ℝ) / 81) + (2 : ℝ) / 1215) + (2 : ℝ) / 15309) +
        (2 : ℝ) / 177147) + (2 : ℝ) / 1948617) + (2 : ℝ) / 20726199) +
        (2 : ℝ) / 215233605) + (2 : ℝ) / 2195382771)) +
        2 * ((1 : ℝ) / 3) ^ 19 / (19 * (1 - ((1 : ℝ) / 3) ^ 2)) := by
    have hpow : (2 * 9 + 1 : ℕ) = 19 := rfl
    have hcast : ((2 * 9 + 1 : ℕ) : ℝ) = 19 := by norm_num
    rw [hpow, hcast] at hb2
    linarith
  set y : ℝ := ((10000 : ℝ) - 8528) / ((10000 : ℝ) + 8528)
  have hy0 : 0 ≤ y := by dsimp [y]; norm_num
  have hy1 : y < 1 := by dsimp [y]; norm_num
  have hb5 := (logSeriesDiff_bounds 5 hy0 hy1).2
  have harg5 : (1 + y) / (1 - y) = (10000 : ℝ) / 8528 := by dsimp [y]; norm_num
  have hsum5 : 2 * ∑ k ∈ Finset.range 5, y ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) =
      2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7 + y ^ 9 / 9) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  unfold logSeriesDiff at hb5
  rw [harg5, hsum5] at hb5
  have hln5_ub : Real.log ((10000 : ℝ) / 8528) ≤
      2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7 + y ^ 9 / 9) +
        2 * y ^ 11 / (11 * (1 - y ^ 2)) := by
    have hpow : (2 * 5 + 1 : ℕ) = 11 := rfl
    have hcast : ((2 * 5 + 1 : ℕ) : ℝ) = 11 := by norm_num
    rw [hpow, hcast] at hb5
    linarith
  have hsplit : Real.log ((10000 : ℝ) / 533) = 4 * Real.log 2 + Real.log (10000 / 8528) := by
    have hmul : (10000 : ℝ) / 533 = (2 : ℝ) ^ 4 * (10000 / 8528) := by norm_num
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hrat : 4 * (((((((((((2 : ℝ) / 3 + (2 : ℝ) / 81) + (2 : ℝ) / 1215) + (2 : ℝ) / 15309) +
      (2 : ℝ) / 177147) + (2 : ℝ) / 1948617) + (2 : ℝ) / 20726199) +
      (2 : ℝ) / 215233605) + (2 : ℝ) / 2195382771)) +
      2 * ((1 : ℝ) / 3) ^ 19 / (19 * (1 - ((1 : ℝ) / 3) ^ 2))) +
      (2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7 + y ^ 9 / 9) +
        2 * y ^ 11 / (11 * (1 - y ^ 2))) < (2931819 : ℝ) / 1000000 := by
    dsimp [y]
    norm_num
  linarith

private lemma sqrt_mul_log_inv_mono {c1 c2 : ℝ}
    (hc1 : 0 < c1) (h12 : c1 ≤ c2) (hc2 : c2 ≤ 533 / 10000) :
    Real.sqrt c1 * Real.log (1 / c1) ≤ Real.sqrt c2 * Real.log (1 / c2) := by
  let h : ℝ → ℝ := fun x => Real.sqrt x * Real.log (1 / x)
  let h' : ℝ → ℝ := fun x => (Real.log (1 / x) - 2) / (2 * Real.sqrt x)
  have hh0 : 0 ≤ h c2 - h c1 := by
    have hd : ∀ x ∈ Set.Icc c1 c2, HasDerivAt h (h' x) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hc1 hx.1
      have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
        Real.hasDerivAt_sqrt hx_pos.ne'
      have hlog : HasDerivAt (fun y => Real.log (1 / y)) (-1 / x) x := by
        have hinv : HasDerivAt (fun y : ℝ => 1 / y) (-(1 / x ^ 2)) x := by
          simpa using (hasDerivAt_inv hx_pos.ne').congr_deriv (by ring)
        have hcomp := (Real.hasDerivAt_log (by positivity : (1 / x) ≠ 0)).comp x hinv
        exact hcomp.congr_deriv (by field_simp [hx_pos.ne'])
      exact (hsq.mul hlog).congr_deriv (by
        dsimp [h']
        have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
        field_simp [hx_pos.ne', (Real.sqrt_pos.mpr hx_pos).ne']
        nlinarith [hsq2])
    have hnonneg : ∀ x ∈ Set.Icc c1 c2, 0 ≤ h' x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hc1 hx.1
      have hlog_ge : 2 ≤ Real.log (1 / x) := by
        have hx_le : x ≤ 533 / 10000 := le_trans hx.2 hc2
        have hinv_le : (10000 : ℝ) / 533 ≤ 1 / x := by
          rw [le_div_iff₀ hx_pos]; nlinarith
        have hlog_mono : Real.log ((10000 : ℝ) / 533) ≤ Real.log (1 / x) :=
          Real.log_le_log (by norm_num) hinv_le
        linarith [real_log_10000_533_gt]
      dsimp [h']
      have hsq_pos : 0 < 2 * Real.sqrt x := by positivity
      exact div_nonneg (by linarith) hsq_pos.le
    have hmono : MonotoneOn h (Set.Icc c1 c2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc c1 c2)
      · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
      · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hd t (interior_subset ht)).deriv]
        exact hnonneg t (interior_subset ht)
    have hle := hmono (Set.left_mem_Icc.mpr h12) (Set.right_mem_Icc.mpr h12) h12
    linarith
  dsimp [h] at hh0
  linarith

private lemma sqrt_mul_log_inv_sq_anti {c1 c2 : ℝ}
    (hc1 : 52 / 1000 ≤ c1) (h12 : c1 ≤ c2) (hc2 : c2 ≤ 533 / 10000) :
    Real.sqrt c2 * (Real.log (1 / c2)) ^ 2 ≤ Real.sqrt c1 * (Real.log (1 / c1)) ^ 2 := by
  let h : ℝ → ℝ := fun x => -(Real.sqrt x * (Real.log (1 / x)) ^ 2)
  let h' : ℝ → ℝ := fun x =>
    Real.log (1 / x) * (4 - Real.log (1 / x)) / (2 * Real.sqrt x)
  have hd : ∀ x ∈ Set.Icc c1 c2, HasDerivAt h (h' x) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hc1, hx.1]
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
      Real.hasDerivAt_sqrt hx_pos.ne'
    have hlog : HasDerivAt (fun y => Real.log (1 / y)) (-1 / x) x := by
      have hinv : HasDerivAt (fun y : ℝ => 1 / y) (-(1 / x ^ 2)) x := by
        simpa using (hasDerivAt_inv hx_pos.ne').congr_deriv (by ring)
      have hcomp := (Real.hasDerivAt_log (by positivity : (1 / x) ≠ 0)).comp x hinv
      exact hcomp.congr_deriv (by field_simp [hx_pos.ne'])
    exact ((hsq.mul (hlog.pow 2)).neg).congr_deriv (by
      dsimp [h']
      have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
      field_simp [hx_pos.ne', (Real.sqrt_pos.mpr hx_pos).ne']
      rw [hsq2]
      ring)
  have hnonneg : ∀ x ∈ Set.Icc c1 c2, 0 ≤ h' x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hc1, hx.1]
    have h1x_ge : 1 ≤ 1 / x := by
      rw [le_div_iff₀ hx_pos]; linarith [hx.2, hc2]
    have hlog_nn : 0 ≤ Real.log (1 / x) := Real.log_nonneg h1x_ge
    have hlog_ub : Real.log (1 / x) ≤ 4 := by
      have hinv_le : 1 / x ≤ (1000 : ℝ) / 52 := by
        rw [div_le_div_iff₀ hx_pos (by norm_num)]; linarith [hc1, hx.1]
      have hlog_mono : Real.log (1 / x) ≤ Real.log ((1000 : ℝ) / 52) :=
        Real.log_le_log (by positivity) hinv_le
      linarith [real_log_1000_52_lt]
    dsimp [h']
    have hsq_pos : 0 < 2 * Real.sqrt x := by positivity
    exact div_nonneg (mul_nonneg hlog_nn (by linarith)) hsq_pos.le
  have hmono : MonotoneOn h (Set.Icc c1 c2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc c1 c2)
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact hnonneg t (interior_subset ht)
  have hle := hmono (Set.left_mem_Icc.mpr h12) (Set.right_mem_Icc.mpr h12) h12
  dsimp [h] at hle
  linarith

private lemma psiAlg_mono_zone1 {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (h12 : c1 ≤ c2) (hc2 : c2 ≤ 533 / 10000) :
    psiAlg c1 ≤ psiAlg c2 := by
  have h1_mono : f1Real (2 * c1) ≤ f1Real (2 * c2) := by
    rcases eq_or_lt_of_le hc1 with rfl | hc1_pos
    · rw [mul_zero, f1Real_zero]
      exact f1Real_nonneg (by linarith) (by linarith)
    · have hmono : MonotoneOn f1Real (Set.Icc (2 * c1) (2 * c2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (2 * c1) (2 * c2))
        · intro t ht
          exact (hasDerivAt_f1Real (by linarith [hc1_pos, ht.1])).continuousAt.continuousWithinAt
        · intro t ht
          exact (hasDerivAt_f1Real (by linarith [hc1_pos, (interior_subset ht).1])).differentiableAt.differentiableWithinAt
        · intro t ht
          have hti := interior_subset ht
          have ht_pos : 0 < t := by linarith [hc1_pos, hti.1]
          have ht_le : t ≤ 1 := by linarith [hti.2, hc2]
          rw [(hasDerivAt_f1Real ht_pos).deriv]
          unfold f1Deriv
          have hm14 : 1 ≤ t ^ (-(1 : ℝ) / 4) := by
            rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg ht_pos.le,
              one_le_inv₀ (Real.rpow_pos_of_pos ht_pos _)]
            exact Real.rpow_le_one ht_pos.le ht_le (by norm_num)
          nlinarith
      exact hmono (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  have h2_mono : f2Real (2 * c1) ≤ f2Real (2 * c2) := by
    rcases eq_or_lt_of_le hc1 with rfl | hc1_pos
    · rw [mul_zero, f2Real_zero]
      exact f2Real_nonneg (by linarith) (by linarith)
    · have hmono : MonotoneOn f2Real (Set.Icc (2 * c1) (2 * c2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (2 * c1) (2 * c2))
        · intro t ht
          exact (hasDerivAt_f2Real (by linarith [hc1_pos, ht.1])).continuousAt.continuousWithinAt
        · intro t ht
          exact (hasDerivAt_f2Real (by linarith [hc1_pos, (interior_subset ht).1])).differentiableAt.differentiableWithinAt
        · intro t ht
          have hti := interior_subset ht
          have ht_pos : 0 < t := by linarith [hc1_pos, hti.1]
          have ht_le : t ≤ 1 := by linarith [hti.2, hc2]
          rw [(hasDerivAt_f2Real ht_pos).deriv]
          unfold f2Deriv
          have hm18 : 1 ≤ t ^ (-(1 : ℝ) / 8) := by
            rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring, Real.rpow_neg ht_pos.le,
              one_le_inv₀ (Real.rpow_pos_of_pos ht_pos _)]
            exact Real.rpow_le_one ht_pos.le ht_le (by norm_num)
          have h12_le : t ^ ((1 : ℝ) / 2) ≤ 1 :=
            Real.rpow_le_one ht_pos.le ht_le (by norm_num)
          nlinarith
      exact hmono (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  have hp1 : psiAlg1 c1 ≤ psiAlg1 c2 := by
    unfold psiAlg1
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    linarith
  have hp2 : psiAlg2 c1 ≤ psiAlg2 c2 := by
    unfold psiAlg2
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    linarith
  exact le_min (le_trans (min_le_left _ _) hp1) (le_trans (min_le_right _ _) hp2)

/-! ## 4. Zone 1 Low-`c` and High-`c` Closures (`0 < ρ ≤ 25/256`) -/

private lemma zone1_low_c_cert_ineq_ext :
    let c : ℝ := 52 / 1000
    let lHi : ℝ := 2956512 / 1000000
    let r2Max : ℝ := 625 / 65536
    let denR2 : ℝ := 2 - r2Max
    let t1R2 : ℝ := Real.sqrt c * lHi * (1 / 2)
    let v1R2 : ℝ := (1 - r2Max) * (psiAlg c) ^ 2 + r2Max * c * (1 - c)
    let sOmc : ℝ := (1 - c) * Real.sqrt (1 - c)
    2 * sOmc * t1R2 + denR2 * v1R2 <
      2 * sOmc * denR2 * ((1 / 8) * Real.sqrt 2) := by
  have hpos := MflConj39SmallRhoExt25_256Cert.cert_zone1_low_c
  unfold MflConj39SmallRhoExt25_256Cert.zone1LowCGap at hpos
  dsimp only at hpos
  set cB := Ball48.ofRat 52 1000
  set lHiB := Ball48.ofRat 2956512 1000000
  set r2MaxB := Ball48.ofRat 625 65536
  set scB := Ball48.sqrt cB
  set omcB := Ball48.sub (Ball48.ofInt 1) cB
  set w1B := Ball48.sq (MflConj39SmallRhoExt25_256Cert.psiAlgBall cB)
  set denR2B := Ball48.sub (Ball48.ofInt 2) r2MaxB
  set t1R2B := Ball48.mul (Ball48.mul scB lHiB) (Ball48.ofRat 1 2)
  set v1R2B := Ball48.add (Ball48.mul (Ball48.sub (Ball48.ofInt 1) r2MaxB) w1B)
    (Ball48.mul (Ball48.mul r2MaxB cB) omcB)
  set sOmcB := Ball48.mul omcB (Ball48.sqrt omcB)
  set lhsB := Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 2) sOmcB) t1R2B)
    (Ball48.mul denR2B v1R2B)
  set rhsB := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 2) sOmcB) denR2B)
    (Ball48.mul (Ball48.ofRat 1 8) (Ball48.sqrt (Ball48.ofInt 2)))
  have hsubOk := Ball48.ok_of_isPos hpos
  have hrhsOk := (Ball48.ok_of_sub hsubOk).1
  have hlhsOk := (Ball48.ok_of_sub hsubOk).2
  have hlhs1Ok := (Ball48.ok_of_add hlhsOk).1
  have hlhs2Ok := (Ball48.ok_of_add hlhsOk).2
  have h2sOmcOk := (Ball48.ok_of_mul hlhs1Ok).1
  have ht1R2Ok := (Ball48.ok_of_mul hlhs1Ok).2
  have hdenR2Ok := (Ball48.ok_of_mul hlhs2Ok).1
  have hv1R2Ok := (Ball48.ok_of_mul hlhs2Ok).2
  have hsOmcOk := (Ball48.ok_of_mul h2sOmcOk).2
  have homcOk := (Ball48.ok_of_mul hsOmcOk).1
  have hsomcOk := (Ball48.ok_of_mul hsOmcOk).2
  have hscLhiOk := (Ball48.ok_of_mul ht1R2Ok).1
  have hscOk := (Ball48.ok_of_mul hscLhiOk).1
  have hlHiOk := (Ball48.ok_of_mul hscLhiOk).2
  have hcOk := Ball48.ok_of_sqrt hscOk
  have hv1aOk := (Ball48.ok_of_add hv1R2Ok).1
  have hv1bOk := (Ball48.ok_of_add hv1R2Ok).2
  have h1mr2Ok := (Ball48.ok_of_mul hv1aOk).1
  have hw1Ok := (Ball48.ok_of_mul hv1aOk).2
  have hpsiOk := Ball48.ok_of_sq hw1Ok
  have hr2cOk := (Ball48.ok_of_mul hv1bOk).1
  have hr2MaxOk := (Ball48.ok_of_mul hr2cOk).1
  have hrhs1Ok := (Ball48.ok_of_mul hrhsOk).1
  have hrhs2Ok := (Ball48.ok_of_mul hrhsOk).2
  have hsq2Ok := (Ball48.ok_of_mul hrhs2Ok).2
  have cc : cB.contains ((52 : ℝ) / 1000) := by
    simpa using (Ball48.ofRat_sound 52 1000 hcOk).2
  have clHi : lHiB.contains ((2956512 : ℝ) / 1000000) := by
    simpa using (Ball48.ofRat_sound 2956512 1000000 hlHiOk).2
  have cr2 : r2MaxB.contains ((625 : ℝ) / 65536) := by
    simpa using (Ball48.ofRat_sound 625 65536 hr2MaxOk).2
  have csc := (Ball48.sqrt_sound cc hscOk).2
  have comc := Ball48.sub_sound (Ball48.ofInt_sound 1 (Ball48.ok_of_sub homcOk).1) cc homcOk
  have csomc := (Ball48.sqrt_sound comc hsomcOk).2
  have cSOmc := Ball48.mul_sound comc csomc hsOmcOk
  have cpsi := ext_psiAlgBall_sound (c := 52 / 1000) (by norm_num) (by norm_num) cc hpsiOk
  have cw1 : w1B.contains ((psiAlg (52 / 1000)) ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound cpsi hw1Ok
  have cdenR2 := Ball48.sub_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_sub hdenR2Ok).1) cr2 hdenR2Ok
  have ct1R2 := Ball48.mul_sound (Ball48.mul_sound csc clHi hscLhiOk)
    (by simpa using (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul ht1R2Ok).2).2) ht1R2Ok
  have cv1a := Ball48.mul_sound
    (Ball48.sub_sound (Ball48.ofInt_sound 1 (Ball48.ok_of_sub h1mr2Ok).1) cr2 h1mr2Ok) cw1 hv1aOk
  have cv1b := Ball48.mul_sound (Ball48.mul_sound cr2 cc hr2cOk) comc hv1bOk
  have cv1R2 := Ball48.add_sound cv1a cv1b hv1R2Ok
  have c2sOmc := Ball48.mul_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_mul h2sOmcOk).1) cSOmc h2sOmcOk
  have clhs := Ball48.add_sound (Ball48.mul_sound c2sOmc ct1R2 hlhs1Ok)
    (Ball48.mul_sound cdenR2 cv1R2 hlhs2Ok) hlhsOk
  have csq2 := (Ball48.sqrt_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_sqrt hsq2Ok)) hsq2Ok).2
  have crhs2 := Ball48.mul_sound
    (by simpa using (Ball48.ofRat_sound 1 8 (Ball48.ok_of_mul hrhs2Ok).1).2) csq2 hrhs2Ok
  have crhs := Ball48.mul_sound (Ball48.mul_sound c2sOmc cdenR2 hrhs1Ok) crhs2 hrhsOk
  have cdiff := Ball48.sub_sound crhs clhs hsubOk
  have hgt := Ball48.isPos_sound hpos cdiff
  linarith

theorem zone1_low_c_closure_ext {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    (hc0 : 0 < c) (hc1 : c ≤ 52 / 1000) :
    Real.sqrt c * (1 - c ^ (ρ ^ 2 / (2 * (2 - ρ ^ 2)))) +
      (ρ ^ 2 * ((1 - ρ ^ 2) * (psiAlg c) ^ 2 + ρ ^ 2 * c * (1 - c))) /
        (2 * (1 - c) ^ ((3 : ℝ) / 2)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set r2 := ρ ^ 2
  have hr2_pos : 0 < r2 := sq_pos_of_pos hρ0
  have hr2_le : r2 ≤ 625 / 65536 := by dsimp [r2]; nlinarith
  have hden_ge : (2 : ℝ) - 625 / 65536 ≤ 2 - r2 := by linarith
  have hden_pos : (0 : ℝ) < 2 - 625 / 65536 := by norm_num
  have hcpow : c ^ (r2 / (2 * (2 - r2))) =
      Real.exp (-(r2 / (2 * (2 - r2)) * Real.log (1 / c))) := by
    rw [Real.rpow_def_of_pos hc0]
    congr 1
    rw [Real.log_div one_ne_zero hc0.ne', Real.log_one, zero_sub]
    ring
  have h1mexp : 1 - c ^ (r2 / (2 * (2 - r2))) ≤
      (r2 / (2 * (2 - r2))) * Real.log (1 / c) := by
    rw [hcpow]
    have h := Real.add_one_le_exp (-(r2 / (2 * (2 - r2)) * Real.log (1 / c)))
    linarith
  have hsc_nn : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hterm1 : Real.sqrt c * (1 - c ^ (r2 / (2 * (2 - r2)))) ≤
      r2 * ((Real.sqrt (52 / 1000) * (2956512 / 1000000) * (1 / 2)) / (2 - 625 / 65536)) := by
    have hmul : Real.sqrt c * (1 - c ^ (r2 / (2 * (2 - r2)))) ≤
        r2 * ((Real.sqrt c * Real.log (1 / c) * (1 / 2)) / (2 - r2)) := by
      have h1 := mul_le_mul_of_nonneg_left h1mexp hsc_nn
      have h2mr2 : 2 - r2 ≠ 0 := by linarith
      linarith [show Real.sqrt c * (r2 / (2 * (2 - r2)) * Real.log (1 / c)) =
        r2 * ((Real.sqrt c * Real.log (1 / c) * (1 / 2)) / (2 - r2)) by
        field_simp [h2mr2]]
    have hmono : Real.sqrt c * Real.log (1 / c) ≤
        Real.sqrt (52 / 1000) * Real.log (1 / (52 / 1000)) :=
      sqrt_mul_log_inv_mono hc0 hc1 (by norm_num)
    have hlog_ub : Real.log (1 / ((52 : ℝ) / 1000)) ≤ 2956512 / 1000000 := by
      have heq : (1 : ℝ) / (52 / 1000) = 1000 / 52 := by norm_num
      rw [heq]
      exact real_log_1000_52_lt.le
    have hnum_le : Real.sqrt c * Real.log (1 / c) * (1 / 2) ≤
        Real.sqrt (52 / 1000) * (2956512 / 1000000) * (1 / 2) := by
      have h1 : Real.sqrt (52 / 1000) * Real.log (1 / (52 / 1000)) ≤
          Real.sqrt (52 / 1000) * (2956512 / 1000000) :=
        mul_le_mul_of_nonneg_left hlog_ub (Real.sqrt_nonneg _)
      linarith
    have hnum_nn : 0 ≤ Real.sqrt c * Real.log (1 / c) * (1 / 2) := by
      have h1c : 1 ≤ 1 / c := by rw [le_div_iff₀ hc0]; linarith
      have hln : 0 ≤ Real.log (1 / c) := Real.log_nonneg h1c
      positivity
    have hdiv_le : (Real.sqrt c * Real.log (1 / c) * (1 / 2)) / (2 - r2) ≤
        (Real.sqrt (52 / 1000) * (2956512 / 1000000) * (1 / 2)) / (2 - 625 / 65536) :=
      div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    exact le_trans hmul (mul_le_mul_of_nonneg_left hdiv_le hr2_pos.le)
  have hpsi_le : psiAlg c ≤ psiAlg (52 / 1000) :=
    psiAlg_mono_zone1 hc0.le hc1 (by norm_num)
  have hpsi_nn : 0 ≤ psiAlg c := psiAlg_nonneg hc0.le (by linarith)
  have hw1_le : (psiAlg c) ^ 2 ≤ (psiAlg (52 / 1000)) ^ 2 :=
    pow_le_pow_left₀ hpsi_nn hpsi_le 2
  have hc1mc : c * (1 - c) ≤ (52 / 1000 : ℝ) * (1 - 52 / 1000) := by
    have hdiff : (52 / 1000 : ℝ) * (1 - 52 / 1000) - c * (1 - c) =
        (52 / 1000 - c) * (1 - 52 / 1000 - c) := by ring
    have h1 : 0 ≤ 52 / 1000 - c := by linarith
    have h2 : 0 ≤ 1 - 52 / 1000 - c := by linarith
    linarith [mul_nonneg h1 h2]
  have hv1_r2 : (1 - r2) * (psiAlg c) ^ 2 + r2 * c * (1 - c) ≤
      (1 - (625 / 65536 : ℝ)) * (psiAlg (52 / 1000)) ^ 2 + (625 / 65536) * (52 / 1000) * (1 - 52 / 1000) := by
    have hbell : (psiAlg c) ^ 2 ≤ c * (1 - c) := psiAlg_sq_le hc0.le (by linarith)
    have hstep1 : (1 - r2) * (psiAlg c) ^ 2 + r2 * c * (1 - c) ≤
        (1 - (625 / 65536 : ℝ)) * (psiAlg c) ^ 2 + (625 / 65536) * c * (1 - c) := by
      have hdiff : ((1 - (625 / 65536 : ℝ)) * (psiAlg c) ^ 2 + (625 / 65536) * c * (1 - c)) -
          ((1 - r2) * (psiAlg c) ^ 2 + r2 * c * (1 - c)) =
          ((625 / 65536 : ℝ) - r2) * (c * (1 - c) - (psiAlg c) ^ 2) := by ring
      have h1 : 0 ≤ (625 / 65536 : ℝ) - r2 := by linarith
      have h2 : 0 ≤ c * (1 - c) - (psiAlg c) ^ 2 := by linarith
      linarith [mul_nonneg h1 h2]
    have hstep2 : (1 - (625 / 65536 : ℝ)) * (psiAlg c) ^ 2 + (625 / 65536) * c * (1 - c) ≤
        (1 - (625 / 65536 : ℝ)) * (psiAlg (52 / 1000)) ^ 2 +
          (625 / 65536) * (52 / 1000) * (1 - 52 / 1000) := by
      nlinarith [hw1_le, hc1mc]
    exact le_trans hstep1 hstep2
  have homc_eq : (1 - c) ^ ((3 : ℝ) / 2) = (1 - c) * Real.sqrt (1 - c) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have homc_ge : (1 - (52 / 1000 : ℝ)) * Real.sqrt (1 - 52 / 1000) ≤ (1 - c) * Real.sqrt (1 - c) :=
    mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (by linarith)
  have hsomc_pos : 0 < (1 - (52 / 1000 : ℝ)) * Real.sqrt (1 - 52 / 1000) := by positivity
  have hterm2 : (r2 * ((1 - r2) * (psiAlg c) ^ 2 + r2 * c * (1 - c))) /
        (2 * (1 - c) ^ ((3 : ℝ) / 2)) ≤
      r2 * (((1 - (625 / 65536 : ℝ)) * (psiAlg (52 / 1000)) ^ 2 +
          (625 / 65536) * (52 / 1000) * (1 - 52 / 1000)) /
        (2 * ((1 - (52 / 1000 : ℝ)) * Real.sqrt (1 - 52 / 1000)))) := by
    rw [homc_eq, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hr2_pos.le
    have h1mr2 : 0 ≤ 1 - r2 := by linarith
    exact div_le_div₀ (by positivity) hv1_r2 (by positivity) (by linarith)
  have hcert := zone1_low_c_cert_ineq_ext
  dsimp only at hcert
  have hcomb : (Real.sqrt (52 / 1000) * (2956512 / 1000000) * (1 / 2)) / (2 - 625 / 65536) +
      ((1 - (625 / 65536 : ℝ)) * (psiAlg (52 / 1000)) ^ 2 +
        (625 / 65536) * (52 / 1000) * (1 - 52 / 1000)) /
        (2 * ((1 - (52 / 1000 : ℝ)) * Real.sqrt (1 - 52 / 1000))) <
      (1 / 8 : ℝ) * Real.sqrt 2 := by
    rw [div_add_div _ _ hden_pos.ne' (by positivity), div_lt_iff₀ (by positivity)]
    linarith
  have hlt_r2 : r2 * ((Real.sqrt (52 / 1000) * (2956512 / 1000000) * (1 / 2)) / (2 - 625 / 65536) +
      ((1 - (625 / 65536 : ℝ)) * (psiAlg (52 / 1000)) ^ 2 +
        (625 / 65536) * (52 / 1000) * (1 - 52 / 1000)) /
        (2 * ((1 - (52 / 1000 : ℝ)) * Real.sqrt (1 - 52 / 1000)))) <
      ((1 / 8 : ℝ) * Real.sqrt 2) * r2 := by
    have h := mul_lt_mul_of_pos_left hcomb hr2_pos
    linarith
  have hrhs_lb := rhs_deficit_quartic_lb hρ0.le (by linarith)
  have hrhs_simple : ((1 / 8 : ℝ) * Real.sqrt 2) * r2 ≤
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
    have h5nn : 0 ≤ (5 / 128 : ℝ) * Real.sqrt 2 * ρ ^ 2 * ρ ^ 2 := by positivity
    dsimp [r2]
    linarith
  dsimp [r2] at hterm1 hterm2 hlt_r2
  linarith

private lemma zone1_high_c_cert_ineq_ext {r2 : ℝ} (hr0 : 0 ≤ r2) (hr1 : r2 ≤ 625 / 65536) :
    let cLo : ℝ := 52 / 1000
    let cHi : ℝ := 533 / 10000
    let lLo : ℝ := 2931819 / 1000000
    let lHi : ℝ := 2956512 / 1000000
    let scLo := Real.sqrt cLo
    let scHi := Real.sqrt cHi
    let omcHi : ℝ := 1 - cHi
    let w1Hi := (psiAlg cHi) ^ 2
    let den := 2 - r2
    let den2 := den ^ 2
    let den3 := den2 * den
    let t1Num := (1 / 2 * den2 * scHi * lLo - 1 / 8 * den * r2 * scLo * lLo ^ 2) +
      1 / 48 * r2 ^ 2 * scHi * (lHi ^ 2 * lHi)
    let v1R2 := (1 - r2) * w1Hi + r2 * cHi * omcHi
    let sOmc := omcHi * Real.sqrt omcHi
    2 * sOmc * t1Num + den3 * v1R2 <
      2 * sOmc * den3 * ((1 / 8) * Real.sqrt 2 + (5 / 128) * Real.sqrt 2 * r2) := by
  have htree := verifySplitTree1D_sound MflConj39SmallRhoExt25_256Cert.predZone1HighR2
    (fun r2' =>
      let cLo : ℝ := 52 / 1000
      let cHi : ℝ := 533 / 10000
      let lLo : ℝ := 2931819 / 1000000
      let lHi : ℝ := 2956512 / 1000000
      let scLo := Real.sqrt cLo
      let scHi := Real.sqrt cHi
      let omcHi : ℝ := 1 - cHi
      let w1Hi := (psiAlg cHi) ^ 2
      let den := 2 - r2'
      let den2 := den ^ 2
      let den3 := den2 * den
      let t1Num := (1 / 2 * den2 * scHi * lLo - 1 / 8 * den * r2' * scLo * lLo ^ 2) +
        1 / 48 * r2' ^ 2 * scHi * (lHi ^ 2 * lHi)
      let v1R2 := (1 - r2') * w1Hi + r2' * cHi * omcHi
      let sOmc := omcHi * Real.sqrt omcHi
      2 * sOmc * t1Num + den3 * v1R2 <
        2 * sOmc * den3 * ((1 / 8) * Real.sqrt 2 + (5 / 128) * Real.sqrt 2 * r2'))
    ?_ 0 1 625 65536 MflConj39SmallRhoExt25_256Cert.treeZone1High MflConj39SmallRhoExt25_256Cert.cert_zone1_high_c
  · exact htree r2 (by linarith) (by linarith)
  · intro br2 hpred r2' hr2'
    unfold MflConj39SmallRhoExt25_256Cert.predZone1HighR2 at hpred
    dsimp only at hpred
    set cLoB := Ball48.ofRat 52 1000
    set cHiB := Ball48.ofRat 533 10000
    set lLoB := Ball48.ofRat 2931819 1000000
    set lHiB := Ball48.ofRat 2956512 1000000
    set scLoB := Ball48.sqrt cLoB
    set scHiB := Ball48.sqrt cHiB
    set omcHiB := Ball48.sub (Ball48.ofInt 1) cHiB
    set w1HiB := Ball48.sq (MflConj39SmallRhoExt25_256Cert.psiAlgBall cHiB)
    set denB := Ball48.sub (Ball48.ofInt 2) br2
    set den2B := Ball48.sq denB
    set den3B := Ball48.mul den2B denB
    set t1a1 := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofRat 1 2) den2B) scHiB) lLoB
    set t1a2 := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofRat 1 8) denB) br2) scLoB)
      (Ball48.sq lLoB)
    set t1a := Ball48.sub t1a1 t1a2
    set t1b := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofRat 1 48) (Ball48.sq br2)) scHiB)
      (Ball48.mul (Ball48.sq lHiB) lHiB)
    set t1NumB := Ball48.add t1a t1b
    set v1R2B := Ball48.add (Ball48.mul (Ball48.sub (Ball48.ofInt 1) br2) w1HiB)
      (Ball48.mul (Ball48.mul br2 cHiB) omcHiB)
    set sOmcB := Ball48.mul omcHiB (Ball48.sqrt omcHiB)
    set lhsB := Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 2) sOmcB) t1NumB)
      (Ball48.mul den3B v1R2B)
    set sq2B := Ball48.sqrt (Ball48.ofInt 2)
    set rhsR2B := Ball48.add (Ball48.mul (Ball48.ofRat 1 8) sq2B)
      (Ball48.mul (Ball48.mul (Ball48.ofRat 5 128) sq2B) br2)
    set rhsB := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 2) sOmcB) den3B) rhsR2B
    have hsubOk := Ball48.ok_of_isPos hpred
    have hrhsOk := (Ball48.ok_of_sub hsubOk).1
    have hlhsOk := (Ball48.ok_of_sub hsubOk).2
    have hlhs1Ok := (Ball48.ok_of_add hlhsOk).1
    have hlhs2Ok := (Ball48.ok_of_add hlhsOk).2
    have h2sOmcOk := (Ball48.ok_of_mul hlhs1Ok).1
    have ht1NumOk := (Ball48.ok_of_mul hlhs1Ok).2
    have hsOmcOk := (Ball48.ok_of_mul h2sOmcOk).2
    have homcHiOk := (Ball48.ok_of_mul hsOmcOk).1
    have hsomcHiOk := (Ball48.ok_of_mul hsOmcOk).2
    have hden3Ok := (Ball48.ok_of_mul hlhs2Ok).1
    have hv1R2Ok := (Ball48.ok_of_mul hlhs2Ok).2
    have hden2Ok := (Ball48.ok_of_mul hden3Ok).1
    have hdenOk := Ball48.ok_of_sq hden2Ok
    have ht1aOk := (Ball48.ok_of_add ht1NumOk).1
    have ht1bOk := (Ball48.ok_of_add ht1NumOk).2
    have ht1a1Ok := (Ball48.ok_of_sub ht1aOk).1
    have ht1a2Ok := (Ball48.ok_of_sub ht1aOk).2
    have ht1a1_1Ok := (Ball48.ok_of_mul ht1a1Ok).1
    have hlLoOk := (Ball48.ok_of_mul ht1a1Ok).2
    have hscHiOk := (Ball48.ok_of_mul ht1a1_1Ok).2
    have hcHiOk := Ball48.ok_of_sqrt hscHiOk
    have ht1a2_1Ok := (Ball48.ok_of_mul ht1a2Ok).1
    have hlLoSqOk := (Ball48.ok_of_mul ht1a2Ok).2
    have hscLoOk := (Ball48.ok_of_mul ht1a2_1Ok).2
    have hcLoOk := Ball48.ok_of_sqrt hscLoOk
    have ht1b_1Ok := (Ball48.ok_of_mul ht1bOk).1
    have hlHi3Ok := (Ball48.ok_of_mul ht1bOk).2
    have hlHiSqOk := (Ball48.ok_of_mul hlHi3Ok).1
    have hlHiOk := Ball48.ok_of_sq hlHiSqOk
    have ht1b_2Ok := (Ball48.ok_of_mul ht1b_1Ok).1
    have hbr2SqOk := (Ball48.ok_of_mul ht1b_2Ok).2
    have hv1aOk := (Ball48.ok_of_add hv1R2Ok).1
    have hv1bOk := (Ball48.ok_of_add hv1R2Ok).2
    have h1mr2Ok := (Ball48.ok_of_mul hv1aOk).1
    have hw1HiOk := (Ball48.ok_of_mul hv1aOk).2
    have hpsiHiOk := Ball48.ok_of_sq hw1HiOk
    have hbr2cHiOk := (Ball48.ok_of_mul hv1bOk).1
    have hrhs1Ok := (Ball48.ok_of_mul hrhsOk).1
    have hrhsR2Ok := (Ball48.ok_of_mul hrhsOk).2
    have hrhsR2aOk := (Ball48.ok_of_add hrhsR2Ok).1
    have hrhsR2bOk := (Ball48.ok_of_add hrhsR2Ok).2
    have hsq2Ok := (Ball48.ok_of_mul hrhsR2aOk).2
    have hrhsR2b1Ok := (Ball48.ok_of_mul hrhsR2bOk).1
    have ccLo : cLoB.contains ((52 : ℝ) / 1000) := by
      simpa using (Ball48.ofRat_sound 52 1000 hcLoOk).2
    have ccHi : cHiB.contains ((533 : ℝ) / 10000) := by
      simpa using (Ball48.ofRat_sound 533 10000 hcHiOk).2
    have clLo : lLoB.contains ((2931819 : ℝ) / 1000000) := by
      simpa using (Ball48.ofRat_sound 2931819 1000000 hlLoOk).2
    have clHi : lHiB.contains ((2956512 : ℝ) / 1000000) := by
      simpa using (Ball48.ofRat_sound 2956512 1000000 hlHiOk).2
    have cscLo := (Ball48.sqrt_sound ccLo hscLoOk).2
    have cscHi := (Ball48.sqrt_sound ccHi hscHiOk).2
    have comcHi := Ball48.sub_sound (Ball48.ofInt_sound 1 (Ball48.ok_of_sub homcHiOk).1) ccHi homcHiOk
    have csomcHi := (Ball48.sqrt_sound comcHi hsomcHiOk).2
    have cSOmc := Ball48.mul_sound comcHi csomcHi hsOmcOk
    have cpsiHi := ext_psiAlgBall_sound (c := 533 / 10000) (by norm_num) (by norm_num) ccHi hpsiHiOk
    have cw1Hi : w1HiB.contains ((psiAlg (533 / 10000)) ^ 2) := by
      simpa [pow_two] using Ball48.sq_sound cpsiHi hw1HiOk
    have cden := Ball48.sub_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_sub hdenOk).1) hr2' hdenOk
    have cden2 : den2B.contains ((2 - r2') ^ 2) := by
      simpa [pow_two] using Ball48.sq_sound cden hden2Ok
    have cden3 := Ball48.mul_sound cden2 cden hden3Ok
    have ct1a1 := Ball48.mul_sound
      (Ball48.mul_sound
        (Ball48.mul_sound (by simpa using (Ball48.ofRat_sound 1 2
          (Ball48.ok_of_mul (Ball48.ok_of_mul ht1a1_1Ok).1).1).2) cden2
          (Ball48.ok_of_mul ht1a1_1Ok).1)
        cscHi ht1a1_1Ok)
      clLo ht1a1Ok
    have clLoSq : (Ball48.sq lLoB).contains (((2931819 : ℝ) / 1000000) ^ 2) := by
      simpa [pow_two] using Ball48.sq_sound clLo hlLoSqOk
    have ct1a2 := Ball48.mul_sound
      (Ball48.mul_sound
        (Ball48.mul_sound
          (Ball48.mul_sound (by simpa using (Ball48.ofRat_sound 1 8
            (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul ht1a2_1Ok).1).1).1).2)
            cden (Ball48.ok_of_mul (Ball48.ok_of_mul ht1a2_1Ok).1).1)
          hr2' (Ball48.ok_of_mul ht1a2_1Ok).1)
        cscLo ht1a2_1Ok)
      clLoSq ht1a2Ok
    have ct1a := Ball48.sub_sound ct1a1 ct1a2 ht1aOk
    have cbr2Sq : (Ball48.sq br2).contains (r2' ^ 2) := by
      simpa [pow_two] using Ball48.sq_sound hr2' hbr2SqOk
    have clHiSq : (Ball48.sq lHiB).contains (((2956512 : ℝ) / 1000000) ^ 2) := by
      simpa [pow_two] using Ball48.sq_sound clHi hlHiSqOk
    have clHi3 := Ball48.mul_sound clHiSq clHi hlHi3Ok
    have ct1b := Ball48.mul_sound
      (Ball48.mul_sound
        (Ball48.mul_sound (by simpa using (Ball48.ofRat_sound 1 48
          (Ball48.ok_of_mul ht1b_2Ok).1).2) cbr2Sq ht1b_2Ok)
        cscHi ht1b_1Ok)
      clHi3 ht1bOk
    have ct1Num := Ball48.add_sound ct1a ct1b ht1NumOk
    have cv1a := Ball48.mul_sound
      (Ball48.sub_sound (Ball48.ofInt_sound 1 (Ball48.ok_of_sub h1mr2Ok).1) hr2' h1mr2Ok)
      cw1Hi hv1aOk
    have cv1b := Ball48.mul_sound (Ball48.mul_sound hr2' ccHi hbr2cHiOk) comcHi hv1bOk
    have cv1R2 := Ball48.add_sound cv1a cv1b hv1R2Ok
    have c2sOmc := Ball48.mul_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_mul h2sOmcOk).1) cSOmc h2sOmcOk
    have clhs := Ball48.add_sound (Ball48.mul_sound c2sOmc ct1Num hlhs1Ok)
      (Ball48.mul_sound cden3 cv1R2 hlhs2Ok) hlhsOk
    have csq2 := (Ball48.sqrt_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_sqrt hsq2Ok)) hsq2Ok).2
    have crhsR2a := Ball48.mul_sound
      (by simpa using (Ball48.ofRat_sound 1 8 (Ball48.ok_of_mul hrhsR2aOk).1).2) csq2 hrhsR2aOk
    have crhsR2b := Ball48.mul_sound
      (Ball48.mul_sound (by simpa using (Ball48.ofRat_sound 5 128
        (Ball48.ok_of_mul hrhsR2b1Ok).1).2) csq2 hrhsR2b1Ok)
      hr2' hrhsR2bOk
    have crhsR2 := Ball48.add_sound crhsR2a crhsR2b hrhsR2Ok
    have crhs := Ball48.mul_sound (Ball48.mul_sound c2sOmc cden3 hrhs1Ok) crhsR2 hrhsOk
    have cdiff := Ball48.sub_sound crhs clhs hsubOk
    have hgt := Ball48.isPos_sound hpred cdiff
    dsimp only
    linarith

theorem zone1_high_c_closure_ext {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    (hc0 : 52 / 1000 ≤ c) (hc1 : c ≤ 533 / 10000) :
    Real.sqrt c * (1 - c ^ (ρ ^ 2 / (2 * (2 - ρ ^ 2)))) +
      (ρ ^ 2 * ((1 - ρ ^ 2) * (psiAlg c) ^ 2 + ρ ^ 2 * c * (1 - c))) /
        (2 * (1 - c) ^ ((3 : ℝ) / 2)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set r2 := ρ ^ 2
  have hr2_pos : 0 < r2 := sq_pos_of_pos hρ0
  have hr2_le : r2 ≤ 625 / 65536 := by dsimp [r2]; nlinarith
  have hc_pos : 0 < c := by linarith
  set L := Real.log (1 / c)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hc_pos]; linarith)
  set den := 2 - r2
  have hden_pos : 0 < den := by dsimp [den]; linarith
  set u := r2 / (2 * den) * L
  have hu_nn : 0 ≤ u := by positivity
  have hcpow : c ^ (r2 / (2 * den)) = Real.exp (-u) := by
    rw [Real.rpow_def_of_pos hc_pos]
    congr 1
    dsimp [u, L]
    rw [Real.log_div one_ne_zero hc_pos.ne', Real.log_one, zero_sub]
    ring
  have h1mexp : 1 - c ^ (r2 / (2 * den)) ≤ u - u ^ 2 / 2 + u ^ 3 / 6 := by
    rw [hcpow]
    exact one_sub_exp_neg_le_cubic hu_nn
  have hsc_nn : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hu_expand : Real.sqrt c * (u - u ^ 2 / 2 + u ^ 3 / 6) =
      r2 * (((1 / 2 * den ^ 2 * (Real.sqrt c * L) -
          1 / 8 * den * r2 * (Real.sqrt c * L ^ 2)) +
        1 / 48 * r2 ^ 2 * (Real.sqrt c * L ^ 3)) / (den ^ 2 * den)) := by
    dsimp [u]
    field_simp [hden_pos.ne']
    ring
  have hterm_lin : Real.sqrt c * L ≤ Real.sqrt (533 / 10000) * (2931819 / 1000000) := by
    have h1 : Real.sqrt c * L ≤ Real.sqrt (533 / 10000) * Real.log (1 / (533 / 10000)) :=
      sqrt_mul_log_inv_mono hc_pos hc1 le_rfl
    have h2 : Real.log (1 / ((533 : ℝ) / 10000)) ≤ 2931819 / 1000000 := by
      have heq : (1 : ℝ) / (533 / 10000) = 10000 / 533 := by norm_num
      rw [heq]
      exact real_log_10000_533_lt.le
    have h3 : Real.sqrt (533 / 10000) * Real.log (1 / (533 / 10000)) ≤
        Real.sqrt (533 / 10000) * (2931819 / 1000000) :=
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    exact le_trans h1 h3
  have hterm_quad : Real.sqrt (52 / 1000) * ((2931819 : ℝ) / 1000000) ^ 2 ≤
      Real.sqrt c * L ^ 2 := by
    have h1 : Real.sqrt (533 / 10000) * (Real.log (1 / (533 / 10000))) ^ 2 ≤
        Real.sqrt c * L ^ 2 :=
      sqrt_mul_log_inv_sq_anti hc0 hc1 le_rfl
    have hlog_gt : (2931818 : ℝ) / 1000000 < Real.log (1 / (533 / 10000)) := by
      have heq : (1 : ℝ) / (533 / 10000) = 10000 / 533 := by norm_num
      rw [heq]
      exact real_log_10000_533_gt
    have h2 : Real.sqrt (533 / 10000) * ((2931818 : ℝ) / 1000000) ^ 2 ≤
        Real.sqrt (533 / 10000) * (Real.log (1 / (533 / 10000))) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hlog_gt.le 2) (Real.sqrt_nonneg _)
    have h3 : Real.sqrt (52 / 1000) * ((2931819 : ℝ) / 1000000) ^ 2 ≤
        Real.sqrt (533 / 10000) * ((2931818 : ℝ) / 1000000) ^ 2 := by
      have hsq_lt : (52 / 1000 : ℝ) * ((2931819 : ℝ) / 1000000) ^ 4 ≤
          (533 / 10000 : ℝ) * ((2931818 : ℝ) / 1000000) ^ 4 := by norm_num
      have hsq_eq1 : (Real.sqrt (52 / 1000) * ((2931819 : ℝ) / 1000000) ^ 2) ^ 2 =
          (52 / 1000 : ℝ) * ((2931819 : ℝ) / 1000000) ^ 4 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      have hsq_eq2 : (Real.sqrt (533 / 10000) * ((2931818 : ℝ) / 1000000) ^ 2) ^ 2 =
          (533 / 10000 : ℝ) * ((2931818 : ℝ) / 1000000) ^ 4 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      calc Real.sqrt (52 / 1000) * ((2931819 : ℝ) / 1000000) ^ 2
          = Real.sqrt ((Real.sqrt (52 / 1000) * ((2931819 : ℝ) / 1000000) ^ 2) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((Real.sqrt (533 / 10000) * ((2931818 : ℝ) / 1000000) ^ 2) ^ 2) := by
            rw [hsq_eq1, hsq_eq2]; exact Real.sqrt_le_sqrt hsq_lt
        _ = Real.sqrt (533 / 10000) * ((2931818 : ℝ) / 1000000) ^ 2 := Real.sqrt_sq (by positivity)
    exact le_trans h3 (le_trans h2 h1)
  have hterm_cub : Real.sqrt c * L ^ 3 ≤
      Real.sqrt (533 / 10000) * ((2956512 / 1000000) ^ 2 * (2956512 / 1000000)) := by
    have hsc_le : Real.sqrt c ≤ Real.sqrt (533 / 10000) := Real.sqrt_le_sqrt hc1
    have hL_le : L ≤ 2956512 / 1000000 := by
      have h1 : L ≤ Real.log (1 / (52 / 1000)) := by
        apply Real.log_le_log (by positivity)
        rw [div_le_div_iff₀ hc_pos (by norm_num)]
        linarith
      have heq : (1 : ℝ) / (52 / 1000) = 1000 / 52 := by norm_num
      rw [heq] at h1
      linarith [real_log_1000_52_lt]
    have hL3_le : L ^ 3 ≤ (2956512 / 1000000 : ℝ) ^ 2 * (2956512 / 1000000) := by
      have h := pow_le_pow_left₀ hL_nn hL_le 3
      linarith [show (2956512 / 1000000 : ℝ) ^ 3 =
        (2956512 / 1000000 : ℝ) ^ 2 * (2956512 / 1000000) by ring]
    exact mul_le_mul hsc_le hL3_le (by positivity) (Real.sqrt_nonneg _)
  have ht1Num_le : (1 / 2 * den ^ 2 * (Real.sqrt c * L) -
        1 / 8 * den * r2 * (Real.sqrt c * L ^ 2)) +
      1 / 48 * r2 ^ 2 * (Real.sqrt c * L ^ 3) ≤
      (1 / 2 * den ^ 2 * Real.sqrt (533 / 10000) * (2931819 / 1000000) -
        1 / 8 * den * r2 * Real.sqrt (52 / 1000) * (2931819 / 1000000) ^ 2) +
      1 / 48 * r2 ^ 2 * Real.sqrt (533 / 10000) *
        ((2956512 / 1000000) ^ 2 * (2956512 / 1000000)) := by
    have h1 := mul_le_mul_of_nonneg_left hterm_lin (by positivity : 0 ≤ (1 / 2 : ℝ) * den ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hterm_quad (by positivity : 0 ≤ (1 / 8 : ℝ) * den * r2)
    have h3 := mul_le_mul_of_nonneg_left hterm_cub (by positivity : 0 ≤ (1 / 48 : ℝ) * r2 ^ 2)
    linarith
  have hterm1 : Real.sqrt c * (1 - c ^ (r2 / (2 * den))) ≤
      r2 * (((1 / 2 * den ^ 2 * Real.sqrt (533 / 10000) * (2931819 / 1000000) -
          1 / 8 * den * r2 * Real.sqrt (52 / 1000) * (2931819 / 1000000) ^ 2) +
        1 / 48 * r2 ^ 2 * Real.sqrt (533 / 10000) *
          ((2956512 / 1000000) ^ 2 * (2956512 / 1000000))) / (den ^ 2 * den)) := by
    have h1 := mul_le_mul_of_nonneg_left h1mexp hsc_nn
    rw [hu_expand] at h1
    have h2 := div_le_div_of_nonneg_right ht1Num_le (by positivity : 0 ≤ den ^ 2 * den)
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hr2_pos.le)
  have hpsi_le : psiAlg c ≤ psiAlg (533 / 10000) :=
    psiAlg_mono_zone1 hc_pos.le hc1 le_rfl
  have hpsi_nn : 0 ≤ psiAlg c := psiAlg_nonneg hc_pos.le (by linarith)
  have hw1_le : (psiAlg c) ^ 2 ≤ (psiAlg (533 / 10000)) ^ 2 :=
    pow_le_pow_left₀ hpsi_nn hpsi_le 2
  have hc1mc : c * (1 - c) ≤ (533 / 10000 : ℝ) * (1 - 533 / 10000) := by
    have hdiff : (533 / 10000 : ℝ) * (1 - 533 / 10000) - c * (1 - c) =
        (533 / 10000 - c) * (1 - 533 / 10000 - c) := by ring
    have h1 : 0 ≤ 533 / 10000 - c := by linarith
    have h2 : 0 ≤ 1 - 533 / 10000 - c := by linarith
    linarith [mul_nonneg h1 h2]
  have hv1_r2 : (1 - r2) * (psiAlg c) ^ 2 + r2 * c * (1 - c) ≤
      (1 - r2) * (psiAlg (533 / 10000)) ^ 2 + r2 * (533 / 10000) * (1 - 533 / 10000) := by
    nlinarith [hw1_le, hc1mc, hr2_pos, hr2_le]
  have homc_eq : (1 - c) ^ ((3 : ℝ) / 2) = (1 - c) * Real.sqrt (1 - c) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have homc_ge : (1 - (533 / 10000 : ℝ)) * Real.sqrt (1 - 533 / 10000) ≤
      (1 - c) * Real.sqrt (1 - c) :=
    mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (by linarith)
  have hsomc_pos : 0 < (1 - (533 / 10000 : ℝ)) * Real.sqrt (1 - 533 / 10000) := by positivity
  have hterm2 : (r2 * ((1 - r2) * (psiAlg c) ^ 2 + r2 * c * (1 - c))) /
        (2 * (1 - c) ^ ((3 : ℝ) / 2)) ≤
      r2 * (((1 - r2) * (psiAlg (533 / 10000)) ^ 2 + r2 * (533 / 10000) * (1 - 533 / 10000)) /
        (2 * ((1 - (533 / 10000 : ℝ)) * Real.sqrt (1 - 533 / 10000)))) := by
    rw [homc_eq, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hr2_pos.le
    have h1mr2 : 0 ≤ 1 - r2 := by linarith
    exact div_le_div₀ (by positivity) hv1_r2 (by positivity) (by linarith)
  have hcert := zone1_high_c_cert_ineq_ext hr2_pos.le hr2_le
  dsimp only at hcert
  have hden3_pos : 0 < den ^ 2 * den := by positivity
  have hcomb : ((1 / 2 * den ^ 2 * Real.sqrt (533 / 10000) * (2931819 / 1000000) -
        1 / 8 * den * r2 * Real.sqrt (52 / 1000) * (2931819 / 1000000) ^ 2) +
      1 / 48 * r2 ^ 2 * Real.sqrt (533 / 10000) *
        ((2956512 / 1000000) ^ 2 * (2956512 / 1000000))) / (den ^ 2 * den) +
      ((1 - r2) * (psiAlg (533 / 10000)) ^ 2 + r2 * (533 / 10000) * (1 - 533 / 10000)) /
        (2 * ((1 - (533 / 10000 : ℝ)) * Real.sqrt (1 - 533 / 10000))) <
      (1 / 8 : ℝ) * Real.sqrt 2 + (5 / 128 : ℝ) * Real.sqrt 2 * r2 := by
    rw [div_add_div _ _ hden3_pos.ne' (by positivity), div_lt_iff₀ (by positivity)]
    dsimp [den] at hcert ⊢
    linarith
  have hlt_r2 := mul_lt_mul_of_pos_left hcomb hr2_pos
  have hrhs_lb := rhs_deficit_quartic_lb hρ0.le (by linarith)
  dsimp [r2, den] at hterm1 hterm2 hlt_r2
  linarith

theorem zone1_scalar_closure_ext {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    (hc0 : 0 < c) (hc1 : c ≤ 533 / 10000) :
    let v1 := ρ ^ 2 * ((1 - ρ ^ 2) * (psiAlg c) ^ 2 + ρ ^ 2 * c * (1 - c))
    Real.sqrt c * (1 - c ^ (ρ ^ 2 / (2 * (2 - ρ ^ 2)))) +
      v1 / (2 * (1 - c) ^ ((3 : ℝ) / 2)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  rcases le_total c (52 / 1000) with hc_low | hc_high
  · exact zone1_low_c_closure_ext hρ0 hρ1 hc0 hc_low
  · exact zone1_high_c_closure_ext hρ0 hρ1 hc_high hc1

/-! ## 5. Cube-Level Zone 1 Core Theorems (`0 < ρ ≤ 25/256`, `0 < E g ≤ 533/10000`) -/

private lemma T_zeroOne_eq_half_signed {n : ℕ} (ρ : ℝ) (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    T ρ g x = (1 + T ρ (fun y => 2 * g y - 1) x) / 2 := by
  have hfun : g = fun y => (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (2 * g y - 1) := by
    funext y; ring
  conv_lhs => rw [hfun, T_add, T_smul, T_smul, T_const]
  ring

private lemma T_zeroOne_bounds {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (x : Fin n → Bool) :
    0 ≤ T ρ g x ∧ T ρ g x ≤ 1 := by
  have hf : IsBoolean (fun y => 2 * g y - 1) := isBoolean_two_mul_sub_one hg
  have hfb : IsBounded (fun y => 2 * g y - 1) := fun y => by
    rcases hf y with h | h <;> simp [h]
  have hT := abs_le.mp (abs_T_le_one hρ hfb x)
  rw [T_zeroOne_eq_half_signed]
  exact ⟨by linarith, by linarith⟩

private lemma E_T_sub_E_zero {n : ℕ} (ρ : ℝ) (h : (Fin n → Bool) → ℝ) :
    E (fun x => T ρ h x - E h) = 0 := by
  have hfun : (fun x => T ρ h x - E h) = fun x => T ρ h x + (-E h) * 1 := by
    funext x; ring
  rw [hfun, E_add, E_smul, E_const, E_T]
  ring

private lemma sqrt_one_sub_taylor_ub {c u : ℝ} (hc1 : c < 1) (hu1 : u ≤ 1) :
    Real.sqrt (1 - c) - Real.sqrt (1 - u) - (u - c) / (2 * Real.sqrt (1 - c)) ≤
      (u - c) ^ 2 / (2 * (1 - c) ^ ((3 : ℝ) / 2)) := by
  have homc_pos : 0 < 1 - c := sub_pos.mpr hc1
  have homu_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  set r := Real.sqrt (1 - c)
  set s := Real.sqrt (1 - u)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr homc_pos
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - c := Real.sq_sqrt homc_pos.le
  have hs2 : s ^ 2 = 1 - u := Real.sq_sqrt homu_nn
  have huc : u - c = r ^ 2 - s ^ 2 := by linarith
  have hlhs : r - s - (u - c) / (2 * r) = (r - s) ^ 2 / (2 * r) := by
    rw [huc]
    field_simp [hr_pos.ne']
    ring
  have hsq_le : (r - s) ^ 2 ≤ (u - c) ^ 2 / (1 - c) := by
    have heq : (r - s) ^ 2 * (r + s) ^ 2 = (u - c) ^ 2 := by
      rw [huc]; ring
    have hden : 1 - c ≤ (r + s) ^ 2 := by
      nlinarith [sq_nonneg s, mul_nonneg hr_pos.le hs_nn]
    rw [le_div_iff₀ homc_pos]
    calc (r - s) ^ 2 * (1 - c) ≤ (r - s) ^ 2 * (r + s) ^ 2 :=
          mul_le_mul_of_nonneg_left hden (sq_nonneg _)
      _ = (u - c) ^ 2 := heq
  have hrpow : (1 - c) ^ ((3 : ℝ) / 2) = (1 - c) * r := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add homc_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hlhs, hrpow]
  calc (r - s) ^ 2 / (2 * r)
      ≤ ((u - c) ^ 2 / (1 - c)) / (2 * r) :=
        div_le_div_of_nonneg_right hsq_le (by positivity)
    _ = (u - c) ^ 2 / (2 * ((1 - c) * r)) := by rw [div_div]; ring

/-- Zone 1 strict inequality for `{0, 1}`-valued functions with `0 < E g ≤ 533/10000`
    and `0 < ρ ≤ 25/256`. -/
theorem zone1_core_ext_25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 0 < E g) (hc1 : E g ≤ 533 / 10000) :
    SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set c := E g
  have hc_lt1 : c < 1 := by linarith
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrhc := borell_rhc_sqrt_deficit_ext hρ0 hρ1 hg hc0
  have hv1 := E_T_sub_E_sq_le_v1 hrho_abs hg
  set v1 := ρ ^ 2 * ((1 - ρ ^ 2) * (psiAlg c) ^ 2 + ρ ^ 2 * c * (1 - c))
  have hpt : ∀ x, Real.sqrt (1 - c) - Real.sqrt (1 - T ρ g x) -
      (T ρ g x - c) / (2 * Real.sqrt (1 - c)) ≤
      (T ρ g x - c) ^ 2 / (2 * (1 - c) ^ ((3 : ℝ) / 2)) := by
    intro x
    exact sqrt_one_sub_taylor_ub hc_lt1 (T_zeroOne_bounds hrho_abs hg x).2
  have hE_pt := E_mono hpt
  have hEZ : E (fun x => T ρ g x - c) = 0 := E_T_sub_E_zero ρ g
  have hE_lhs : E (fun x => Real.sqrt (1 - c) - Real.sqrt (1 - T ρ g x) -
      (T ρ g x - c) / (2 * Real.sqrt (1 - c))) =
      Real.sqrt (1 - c) - E (fun x => Real.sqrt (1 - T ρ g x)) := by
    have hfun : (fun x => Real.sqrt (1 - c) - Real.sqrt (1 - T ρ g x) -
        (T ρ g x - c) / (2 * Real.sqrt (1 - c))) =
        fun x => Real.sqrt (1 - c) + (-1 : ℝ) * Real.sqrt (1 - T ρ g x) +
          (-(1 / (2 * Real.sqrt (1 - c)))) * (T ρ g x - c) := by
      funext x; ring
    rw [hfun, E_add, E_add, E_const, E_smul, E_smul, hEZ]
    ring
  have hE_rhs : E (fun x => (T ρ g x - c) ^ 2 / (2 * (1 - c) ^ ((3 : ℝ) / 2))) =
      E (fun x => (T ρ g x - c) ^ 2) / (2 * (1 - c) ^ ((3 : ℝ) / 2)) := by
    have hfun : (fun x => (T ρ g x - c) ^ 2 / (2 * (1 - c) ^ ((3 : ℝ) / 2))) =
        fun x => (1 / (2 * (1 - c) ^ ((3 : ℝ) / 2))) * (T ρ g x - c) ^ 2 := by
      funext x; ring
    rw [hfun, E_smul]; ring
  rw [hE_lhs, hE_rhs] at hE_pt
  have hden_pos : 0 < 2 * (1 - c) ^ ((3 : ℝ) / 2) := by
    have : 0 < 1 - c := sub_pos.mpr hc_lt1
    positivity
  have homc_le : Real.sqrt (1 - c) - E (fun x => Real.sqrt (1 - T ρ g x)) ≤
      v1 / (2 * (1 - c) ^ ((3 : ℝ) / 2)) :=
    le_trans hE_pt (div_le_div_of_nonneg_right hv1 hden_pos.le)
  have hs1_split : SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
      (Real.sqrt c - E (fun x => Real.sqrt (T ρ g x))) +
        (Real.sqrt (1 - c) - E (fun x => Real.sqrt (1 - T ρ g x))) := by
    have hfun : (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
        fun x => Real.sqrt (T ρ g x) + Real.sqrt (1 - T ρ g x) + (-1 : ℝ) * 1 := by
      funext x; unfold SmallRhoV2Zone2.s1; ring
    rw [hfun, E_add, E_add, E_smul, E_const]
    unfold SmallRhoV2Zone2.s1
    ring
  have hclose := zone1_scalar_closure_ext hρ0 hρ1 hc0 hc1
  dsimp only at hclose
  linarith

/-- Zone 1 core inequality + dictator equality wrapper matching `SmallRhoV2Core.smallRhoV2_zeroOne_core`,
    for `0 < ρ ≤ 25/256` and `0 < E g ≤ 533/10000`. -/
theorem zone1_zeroOne_ext_25_256 {n : ℕ}
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 0 < E g) (hc1 : E g ≤ 533 / 10000) :
    (SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) ≤
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2))) ∧
    (SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) ↔
      IsDictator (fun y => 2 * g y - 1)) := by
  have hlt := zone1_core_ext_25_256 hρ0 hρ1 hg hc0 hc1
  refine ⟨hlt.le, ⟨fun heq => absurd heq hlt.ne, fun hdict => ?_⟩⟩
  have hbal := hdict.isBoolean_and_balanced.2
  have hEf : E (fun y => 2 * g y - 1) = 2 * E g - 1 := by
    have hfun : (fun y => 2 * g y - 1) = fun y => 2 * g y + (-1) * 1 := by funext y; ring
    rw [hfun, E_add, E_smul, E_const]; ring
  linarith

end Conj39SmallRhoExt25_256_Z1
