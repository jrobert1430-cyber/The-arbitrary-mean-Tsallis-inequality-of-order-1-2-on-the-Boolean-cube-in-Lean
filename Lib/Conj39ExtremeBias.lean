/-
  Extreme bias for all nontrivial correlations, including both signs and constants.
  The induction and Taylor remainder adapt Lib.Conj39SmallRhoExt25_256_Z1.
  The two-point step comes from the exact power mean in Lib.Conj39PowerConvex.
  No interval search or new numerical certificates are needed.
-/
import Lib.Conj39PowerConvex
import Lib.SmallRhoV2HC

namespace Conj39ExtremeBias
open QStab SmallRhoV2Bellman SmallRhoV2HC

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

/-- The global rational upper bound for 1 - exp(-x) is tangent to order two at zero. -/
private lemma exp_bound (x : ℝ) (hx : 0 ≤ x) :
    (1 - Real.exp (-x)) * (1 + x/2) ≤ x := by
  let f : ℝ → ℝ := fun t => (2+t)*Real.exp (-t)-(2-t)
  let d : ℝ → ℝ := fun t => 1-(1+t)*Real.exp (-t)
  have hd (t : ℝ) (_ : t ∈ Set.Ici (0 : ℝ)) : HasDerivAt f (d t) t := by
    convert (((hasDerivAt_id' t).const_add 2).mul (hd_exp_neg t)).sub
      ((hasDerivAt_id' t).const_sub 2) using 1
    dsimp [d, f]
    ring
  have hn (t : ℝ) (_ : t ∈ Set.Ici (0 : ℝ)) : 0 ≤ d t := by
    unfold d
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact sub_nonneg.mpr ((div_le_one (Real.exp_pos _)).mpr
      (by linarith only [Real.add_one_le_exp t]))
  have h := nonneg_on_Ici_of_deriv_nonneg (a := (0 : ℝ)) (f := f) (f' := d)
    (by norm_num [f]) hd hn x hx
  dsimp [f] at h
  linarith

private lemma log_moment {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1/20) :
    Real.sqrt c ≤ 0.224 ∧ Real.sqrt c * (-Real.log c) ≤ 0.672 := by
  have h20 : Real.log 20 ≤ 3 := by
    apply (Real.log_le_iff_le_exp (by norm_num : 0 < (20:ℝ))).mpr
    rw [show (3:ℝ) = ↑(3:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num : (20:ℝ) ≤ (2.7182818283:ℝ)^3)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3)
  let z := Real.sqrt c
  let a := Real.sqrt (1/20)
  have hz : 0 < z := Real.sqrt_pos.mpr hc
  have ha : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have hza : z ≤ a := Real.sqrt_le_sqrt hc1
  have hab : a ≤ 0.224 := by
    unfold a
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hai : Real.log a = -(Real.log 20)/2 := by
    rw [show a = Real.sqrt (1/20) from rfl, Real.log_sqrt (by norm_num), one_div, Real.log_inv]
  have hzi : Real.log z = Real.log c/2 := Real.log_sqrt hc.le
  have h := Real.log_le_sub_one_of_pos (div_pos ha hz)
  rw [Real.log_div ha.ne' hz.ne', hai, hzi] at h
  have hh := mul_le_mul_of_nonneg_left h hz.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hz.ne', mul_one] at hh
  exact ⟨hza.trans hab, by
    change z * (-Real.log c) ≤ 0.672
    linarith only [hh, mul_le_mul_of_nonneg_left h20 hz.le, hza, hab]⟩

private lemma small_root_loss {s c : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1/20) :
    Real.sqrt c * (1 - c ^ (s / (2*(2-s)))) ≤ (0.168 + 0.024*s) * s := by
  let L := -Real.log c
  have hl : 0 ≤ L := neg_nonneg.mpr (Real.log_nonpos hc.le (by linarith))
  have hd : 0 < 2*(2-s) := by linarith
  let x := L*s/(2*(2-s))
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hl hs.le) hd.le
  have heq : c ^ (s / (2*(2-s))) = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos hc]
    congr 1
    dsimp [x,L]
    ring
  rw [heq]
  obtain ⟨h1,h2⟩ := log_moment hc hc1
  change Real.sqrt c * L ≤ 0.672 at h2
  have h3 : Real.sqrt c * L * (4 - s/2) ≤ 0.672 * (2*(2-s) + L*s/2) := by
    linarith only [mul_le_mul_of_nonneg_right h2 hd.le,
      mul_le_mul_of_nonneg_right h1 (mul_nonneg hl hs.le)]
  have h4 : Real.sqrt c * x * (4-s/2) ≤ 0.672*s*(1+x/2) := by
    have hx' : x * (2*(2-s)) = L*s := div_mul_cancel₀ _ hd.ne'
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_right h3 hs.le,
      congrArg (fun u => Real.sqrt c * u * (4-s/2)) hx',
      congrArg (fun u => 0.672*s*u/2) hx']
  have h5 : 0.672 ≤ (0.168 + 0.024*s) * (4-s/2) := by
    nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have h6 : 0 < 4-s/2 := by linarith
  have h7 := mul_le_mul_of_nonneg_left (exp_bound x hx) (Real.sqrt_nonneg c)
  apply le_of_mul_le_mul_right _ (show 0 < (1+x/2)*(4-s/2) by positivity)
  linarith only [mul_le_mul_of_nonneg_right h7 h6.le, h4,
    mul_le_mul_of_nonneg_right h5 (show 0 ≤ s*(1+x/2) by positivity)]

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

private lemma psi_small {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1/20) :
    (psiAlg c)^2 ≤ 1/64 := by
  have hn : 0 ≤ psiAlg c := psiAlg_nonneg hc.le (by linarith)
  have hmax : psiAlg c ≤ 1/8 := by
    apply le_trans (min_le_left (psiAlg1 c) (psiAlg2 c))
    unfold psiAlg1 f1Real
    rw [min_eq_left (by linarith : c ≤ 1-c)]
    have hb : (2*c) ^ ((3:ℝ)/4) ≤ 5/28 := by
      have h2c : 0 ≤ 2*c := by positivity
      apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg h2c _) (by norm_num : (0:ℝ) ≤ 5/28)
        (by norm_num : (4:ℕ) ≠ 0)).mp
      rw [← Real.rpow_mul_natCast h2c, show ((3:ℝ)/4) * ↑(4:ℕ) = ↑(3:ℕ) by norm_num,
        Real.rpow_natCast]
      exact le_trans (pow_le_pow_left₀ h2c (by linarith : 2*c ≤ 1/10) 3) (by norm_num)
    linarith only [hb, sq_nonneg (2*c)]
  exact le_trans (pow_le_pow_left₀ hn hmax 2) (by norm_num)

private lemma large_root_loss {s c : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1/20) :
    s * ((1-s) * (psiAlg c)^2 + s*c*(1-c)) / (2*(1-c)^((3:ℝ)/2)) ≤
      (0.0085 + 0.019*s) * s := by
  have hp : 0 < 1-c := by linarith
  have hd : 1.84 ≤ 2*(1-c)^((3:ℝ)/2) := by
    have h : 0.97 ≤ Real.sqrt (1-c) :=
      (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hp, Real.rpow_one, ← Real.sqrt_eq_rpow]
    linarith only [mul_le_mul (by linarith : (0.95:ℝ) ≤ 1-c) h (by norm_num) hp.le]
  apply (div_le_iff₀ (by linarith : 0 < 2*(1-c)^((3:ℝ)/2))).mpr
  have hv : c*(1-c) ≤ 1/20 := by nlinarith only [hc1, sq_nonneg c]
  have hb : (1-s) * (psiAlg c)^2 + s*c*(1-c) ≤ (0.0085 + 0.019*s)*1.84 := by
    linarith only [mul_le_mul_of_nonneg_left (psi_small hc hc1) (sub_nonneg.mpr hs1),
      mul_le_mul_of_nonneg_left hv hs.le, hs]
  linarith only [mul_le_mul_of_nonneg_left hb hs.le,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ (0.0085 + 0.019*s)*s by positivity)]

theorem scalar_gap {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : 0 < c) (hc1 : c ≤ 1/20) :
    let v1 := ρ ^ 2 * ((1 - ρ ^ 2) * (psiAlg c) ^ 2 + ρ ^ 2 * c * (1 - c))
    Real.sqrt c * (1 - c ^ (ρ ^ 2 / (2 * (2 - ρ ^ 2)))) +
      v1 / (2 * (1 - c) ^ ((3 : ℝ) / 2)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  dsimp only
  have hs : 0 < ρ ^ 2 := by positivity
  have hs1 : ρ ^ 2 ≤ 1 := by nlinarith
  apply lt_of_le_of_lt (add_le_add (small_root_loss hs hs1 hc hc1)
    (large_root_loss hs hs1 hc hc1))
  apply lt_of_lt_of_le _ (rhs_deficit_quartic_lb hρ0.le hρ1.le)
  rw [← add_mul]
  apply mul_lt_mul_of_pos_right _ hs
  have hsq : 1.414 ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith only [hsq, mul_le_mul_of_nonneg_right hsq hs.le, hs]

theorem borell_pair {ρ u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let p := 1 - ρ ^ 2 / 2
    let a := ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v
    let b := ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v
    ((u ^ p + v ^ p) / 2) ^ (1 / (2 * p)) ≤ (Real.sqrt a + Real.sqrt b) / 2 := by
  intro p a b
  have hp : 2*p = 2-ρ^2 := by unfold p; ring
  have hi (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ (2-ρ^2) = x ^ p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx, show (1:ℝ)/2*(2-ρ^2) = p by linarith]
  have h := MflConj39PowerConvex.bellmanK_ge_powerMean hρ0 hρ1
    (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)
  rw [hi u hu, hi v hv, Real.sq_sqrt hu, Real.sq_sqrt hv] at h
  rw [hp]
  exact h

theorem borell_rhc_rpow {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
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
        exact borell_pair hρ0 hρ1 (hTT x) (hTF x)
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

theorem borell_rhc_sqrt_zeroOne {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) :
    (E g) ^ (1 / (2 - ρ ^ 2)) ≤ E (fun x => Real.sqrt (T ρ g x)) := by
  have hg_nn : ∀ x, 0 ≤ g x := fun x => (isUnitInterval_of_isZeroOne hg x).1
  have h := borell_rhc_rpow hρ0 hρ1 hg_nn
  have heq : (fun x => g x ^ (1 - ρ ^ 2 / 2)) = g := by
    funext x
    have hp0 : 0 < 1 - ρ ^ 2 / 2 := by nlinarith
    rcases hg x with hx | hx
    · rw [hx, Real.zero_rpow hp0.ne']
    · rw [hx, Real.one_rpow]
  rwa [heq] at h

theorem borell_rhc_sqrt_deficit {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (hc0 : 0 < E g) :
    Real.sqrt (E g) - E (fun x => Real.sqrt (T ρ g x)) ≤
      Real.sqrt (E g) * (1 - (E g) ^ (ρ ^ 2 / (2 * (2 - ρ ^ 2)))) := by
  have hrhc := borell_rhc_sqrt_zeroOne hρ0 hρ1 hg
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

theorem strict_small_mean {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 0 < E g) (hc1 : E g ≤ 1 / 20) :
    MflConj39.s1 (E g) - E (fun x => MflConj39.s1 (T ρ g x)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set c := E g
  have hc_lt1 : c < 1 := by linarith
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrhc := borell_rhc_sqrt_deficit hρ0 hρ1 hg hc0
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
  have hs1_split : MflConj39.s1 c - E (fun x => MflConj39.s1 (T ρ g x)) =
      (Real.sqrt c - E (fun x => Real.sqrt (T ρ g x))) +
        (Real.sqrt (1 - c) - E (fun x => Real.sqrt (1 - T ρ g x))) := by
    have hfun : (fun x => MflConj39.s1 (T ρ g x)) =
        fun x => Real.sqrt (T ρ g x) + Real.sqrt (1 - T ρ g x) + (-1 : ℝ) * 1 := by
      funext x; unfold MflConj39.s1; ring
    rw [hfun, E_add, E_add, E_smul, E_const]
    unfold MflConj39.s1
    ring
  have hclose := scalar_gap hρ0 hρ1 hc0 hc1
  dsimp only at hclose
  linarith


open MflConj39 MflConj39Bridge

private theorem strict_positive {n : ℕ} (g : (Fin n → Bool) → Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : min (boolExpect (boolToReal g)) (1 - boolExpect (boolToReal g)) ≤ 1/20) :
    tsallisHalfMI ρ g < bFun (1 / 2) - bFun ((1 - |ρ|) / 2) := by
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_ρ : |ρ| = ρ := abs_of_pos hρ0
  have hrhs_pos : 0 < bFun (1 / 2) - bFun ((1 - |ρ|) / 2) := by
    rw [bFun_half_eq, bFun_one_sub_abs_div_two hρ_abs, habs_ρ]
    have hlt := D_lt_sqrt_two (t := ρ) (by rw [habs_ρ]; exact hρ0) hρ_abs
    linarith
  set gr : (Fin n → Bool) → ℝ := MflConj39.boolToReal g
  have hgr_zo : IsZeroOne gr := fun x => MflConj39.boolToReal_zero_or_one g x
  have hgr_nn : 0 ≤ E gr := by
    rw [← E_const (ι := Fin n) 0]
    exact E_mono fun x => (isUnitInterval_of_isZeroOne hgr_zo x).1
  have hgr_le1 : E gr ≤ 1 := by
    rw [← E_const (ι := Fin n) 1]
    exact E_mono fun x => (isUnitInterval_of_isZeroOne hgr_zo x).2
  have hmi_eq : tsallisHalfMI ρ g =
      2 * (MflConj39.s1 (E gr) - E (fun x => MflConj39.s1 (T ρ gr x))) := by
    unfold tsallisHalfMI
    simp_rw [← E_eq_boolExpect, ← T_eq_noiseOp]
    have hsub1 : bFun (E gr) = 2 * MflConj39.s1 (E gr) := rfl
    have hsub2 : E (fun x => bFun (T ρ gr x)) = 2 * E (fun x => MflConj39.s1 (T ρ gr x)) := by
      have hfun : (fun x => bFun (T ρ gr x)) = fun x => 2 * MflConj39.s1 (T ρ gr x) := rfl
      rw [hfun, E_smul]
    rw [hsub1, hsub2]
    ring
  have hrhs_eq : bFun (1 / 2) - bFun ((1 - |ρ|) / 2) =
      2 * (Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2))) := by
    rw [bFun_half_eq, bFun_one_sub_abs_div_two hρ_abs, habs_ρ, D_eq_add_sqrt hρ_abs]
    ring

  rw [← E_eq_boolExpect] at hc
  change min (E gr) (1 - E gr) ≤ 1/20 at hc
  by_cases h01 : E gr = 0 ∨ E gr = 1
  · have hmi0 : tsallisHalfMI ρ g = 0 := by
      rw [hmi_eq]
      rcases h01 with h0 | h1
      · have hz : ∀ y, gr y = 0 := fun y => by
          rcases hgr_zo y with hy | hy
          · exact hy
          · exfalso
            have hlt := E_lt_of_le_of_lt (f := fun _ => (0 : ℝ)) (g := gr)
              (fun z => (isUnitInterval_of_isZeroOne hgr_zo z).1) y (by linarith)
            rw [E_const] at hlt
            linarith
        have hT0 : ∀ x, T ρ gr x = 0 := fun x => by
          have heq : gr = fun _ => (0 : ℝ) := funext hz
          rw [heq, T_const]
        simp [h0, hT0, MflConj39.s1, E_const]
      · have ho : ∀ y, gr y = 1 := fun y => by
          rcases hgr_zo y with hy | hy
          · exfalso
            have hlt := E_lt_of_le_of_lt (f := gr) (g := fun _ => (1 : ℝ))
              (fun z => (isUnitInterval_of_isZeroOne hgr_zo z).2) y (by linarith)
            rw [E_const] at hlt
            linarith
          · exact hy
        have hT1 : ∀ x, T ρ gr x = 1 := fun x => by
          have heq : gr = fun _ => (1 : ℝ) := funext ho
          rw [heq, T_const]
        simp [h1, hT1, MflConj39.s1, E_const]
    rw [hmi0]
    exact hrhs_pos
  have hpos0 : 0 < E gr := lt_of_le_of_ne hgr_nn (fun h => h01 (Or.inl h.symm))
  have hlt1 : E gr < 1 := lt_of_le_of_ne hgr_le1 (fun h => h01 (Or.inr h))
  rw [hmi_eq, hrhs_eq]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  rcases (min_le_iff.mp hc) with hsmall | hlarge
  · exact strict_small_mean hρ0 hρ1 hgr_zo hpos0 hsmall
  · have hs1_symm : ∀ p : ℝ, MflConj39.s1 (1 - p) = MflConj39.s1 p := by
      intro p; unfold MflConj39.s1; rw [sub_sub_cancel]; ring
    set gr' : (Fin n → Bool) → ℝ := fun x => 1 - gr x
    have hgr'_zo : IsZeroOne gr' := fun x => by
      rcases hgr_zo x with h | h <;> [right; left] <;> dsimp [gr'] <;> linarith
    have hE_gr' : E gr' = 1 - E gr := by
      have hfun : gr' = fun x => (1 : ℝ) + (-1 : ℝ) * gr x := by
        funext x; dsimp [gr']; ring
      rw [hfun, E_add, E_const, E_smul]; ring
    have hpos' : 0 < E gr' := by linarith
    have hT_gr' : ∀ x, T ρ gr' x = 1 - T ρ gr x := by
      intro x
      have hfun : gr' = fun y => (1 : ℝ) + (-1 : ℝ) * gr y := by
        funext y; dsimp [gr']; ring
      rw [hfun, T_add, T_const, T_smul]; ring
    have hdiff_symm : MflConj39.s1 (E gr) - E (fun x => MflConj39.s1 (T ρ gr x)) =
        MflConj39.s1 (E gr') - E (fun x => MflConj39.s1 (T ρ gr' x)) := by
      rw [← hs1_symm (E gr), ← hE_gr']
      congr 2
      funext x
      rw [hT_gr' x, hs1_symm]
    rw [hdiff_symm]
    exact strict_small_mean hρ0 hρ1 hgr'_zo hpos' (by rw [hE_gr']; exact hlarge)

/-- Strict for either label of mass at most 1/20. This covers absolute signed bias ≥ 9/10. -/
theorem strict_extreme {n : ℕ} (g : (Fin n → Bool) → Bool)
    {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1)
    (hc : min (boolExpect (boolToReal g)) (1 - boolExpect (boolToReal g)) ≤ 1/20) :
    tsallisHalfMI ρ g < bFun (1 / 2) - bFun ((1 - |ρ|) / 2) := by
  rcases lt_or_ge ρ 0 with hr | hr
  · have hh : min (boolExpect (boolToReal (fun x => g (hypercubeFlip x))))
        (1 - boolExpect (boolToReal (fun x => g (hypercubeFlip x)))) ≤ 1/20 := by
      rw [boolToReal_comp_flip, boolExpect_flip]
      exact hc
    have hn : -ρ < 1 := by rwa [abs_of_neg hr] at hρ1
    have h := strict_positive _ (neg_pos.mpr hr) hn hh
    rwa [tsallisHalfMI_neg_flip, abs_neg] at h
  · rw [abs_of_nonneg hr] at hρ0 hρ1
    exact strict_positive g hρ0 hρ1 hc

end Conj39ExtremeBias
